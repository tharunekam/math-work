import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2383 := AffineClosure.negative t2139 l2139
def l2383 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2787 := AffineClosure.negative t2383 l2383
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2788 := AffineClosure.positive t2787 l2787
def l2788 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2789 := AffineClosure.positive t2788 l2788
def l2789 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2975 := AffineClosure.negative t2789 l2789
def l2975 : Linear 13 := ![-1,1,-1,1,-1,-1,1,1,1,-1,1,1,-1]
def t2993 := AffineClosure.negative t2975 l2975
def l2993 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3033 := AffineClosure.negative t2993 l2993
def l3033 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3067 := AffineClosure.negative t3033 l3033
def l3067 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3068 := AffineClosure.positive t3067 l3067
def l3068 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t3070 := AffineClosure.negative t3068 l3068
def l3070 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3071 := AffineClosure.positive t3070 l3070
def l3071 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3072 := AffineClosure.positive t3071 l3071
def t3073 := AffineClosure.negative t3071 l3071
def l3073 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3074 := AffineClosure.positive t3073 l3073
def l3074 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3075 := AffineClosure.positive t3074 l3074
def l3075 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3076 := AffineClosure.positive t3075 l3075
def l3076 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3077 := AffineClosure.positive t3076 l3076
def t3078 := AffineClosure.negative t3076 l3076
def l3078 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t3079 := AffineClosure.positive t3078 l3078
def t3080 := AffineClosure.negative t3078 l3078
def l3080 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3081 := AffineClosure.positive t3080 l3080
def t3082 := AffineClosure.negative t3080 l3080
def t3083 := AffineClosure.negative t3075 l3075
def l3083 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3084 := AffineClosure.positive t3083 l3083
def t3085 := AffineClosure.negative t3083 l3083
def l3085 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3086 := AffineClosure.positive t3085 l3085
def t3087 := AffineClosure.negative t3085 l3085
def l3087 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3088 := AffineClosure.positive t3087 l3087
def l3088 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3089 := AffineClosure.positive t3088 l3088
def t3090 := AffineClosure.negative t3088 l3088
def l3090 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3092 := AffineClosure.positive t3091 l3091
def t3093 := AffineClosure.negative t3091 l3091
def l3093 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3094 := AffineClosure.positive t3093 l3093
def t3095 := AffineClosure.negative t3093 l3093
def t3096 := AffineClosure.negative t3090 l3090
def t3097 := AffineClosure.negative t3087 l3087
def l3097 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3098 := AffineClosure.positive t3097 l3097
def t3099 := AffineClosure.negative t3097 l3097
def t3100 := AffineClosure.negative t3074 l3074
def l3100 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3101 := AffineClosure.positive t3100 l3100
def t3102 := AffineClosure.negative t3100 l3100
def t3103 := AffineClosure.negative t3073 l3073
def l3103 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3104 := AffineClosure.positive t3103 l3103
def t3105 := AffineClosure.negative t3103 l3103
def l3105 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t3106 := AffineClosure.positive t3105 l3105
def l3106 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3107 := AffineClosure.positive t3106 l3106
def l3107 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3108 := AffineClosure.positive t3107 l3107
def t3109 := AffineClosure.negative t3107 l3107
def l3109 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3110 := AffineClosure.positive t3109 l3109
def t3111 := AffineClosure.negative t3109 l3109
def t3112 := AffineClosure.negative t3106 l3106
def l3112 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3113 := AffineClosure.positive t3112 l3112
def t3114 := AffineClosure.negative t3112 l3112
def t3115 := AffineClosure.negative t3105 l3105
end W113Vega13.C08

namespace W113Vega13.C08.N3072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d628,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,64521,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,6091,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1b4b6,0x1200100111110,[.raw 2 0x1fdf557 8 0x133020104013002]⟩,⟨2,83600,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,36951,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x2ae31,0x1010010200101,[.raw 2 0x1df7fdd 13 0x1939012b012a1907012c020104]⟩,⟨2,0x34929,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e3a19381933192d022b0126322402210c191618020f6e17012f02]⟩,⟨2,54943,0x1000120111110,[.raw 2 0x1fdf557 25 0x19381933192d012b322402210c191618021064015015013002]⟩,⟨2,44819,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,8317,0x111201010001,[.raw 2 0x357ddfd 21 0x19361930022b02261e1d0a140a12640f013a020104]⟩,⟨2,5770,0x111001210011,[.raw 2 0x357ddf5 25 0x322f012902842328203e1d141a141614130a0d01cd13013a02]⟩,⟨2,6291,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3072.length) := [(7638,0,0),(12249,0,1),(13039,0,2),(13225,0,3),(14117,0,4),(12971,0,5),(13118,0,6),(12793,0,7),(13041,0,8),(12738,0,9),(12935,0,10),(13491,0,11),(13532,0,12),(6849,1,1),(13701,1,2),(13505,1,3),(12316,1,4),(13517,1,5),(13487,1,6),(13487,1,7),(13523,1,8),(13489,1,9),(13463,1,10),(13505,1,11),(13468,1,12),(45707,1,16),(7208,2,2),(13455,2,3),(11824,2,4),(13216,2,5),(13499,2,6),(13122,2,7),(13364,2,8),(13121,2,9),(13382,2,10),(14128,2,11),(13627,2,12),(0x10f2c7,2,45),(0x90f8d,2,46),(0x4d493,3,3),(13212,3,4),(13199,3,5),(13265,3,6),(13210,3,7),(13230,3,8),(13236,3,9),(13280,3,10),(0x630f8,3,11),(13193,3,12),(0x164ff7,3,13),(0x17995d,3,36),(0x11de04,3,46),(0x1c4155,3,47),(0x19ea90,3,48),(7494,4,4),(13392,4,5),(13021,4,6),(13500,4,7),(13144,4,8),(13449,4,9),(13136,4,10),(12652,4,11),(13041,4,12),(6654,5,5),(13179,5,6),(13417,5,7),(13231,5,8),(13409,5,9),(13290,5,10),(13134,5,11),(13046,5,12),(6858,6,6),(12847,6,7),(13455,6,8),(13048,6,9),(13423,6,10),(12939,6,11),(13694,6,12),(6900,7,7),(13163,7,8),(13617,7,9),(13166,7,10),(13346,7,11),(12683,7,12),(6662,8,8),(13259,8,9),(13388,8,10),(13100,8,11),(13338,8,12),(6761,9,9),(13283,9,10),(13141,9,11),(12914,9,12),(6671,10,10),(13092,10,11),(13379,10,12),(7054,11,11),(13059,11,12),(6847,12,12),(54299,12,43),(0xf1285,13,35),(0x6bde6,14,45),(7610,15,43),(0x40694,15,45),(0x5e79c,15,58),(96545,16,45),(51048,17,51),(20023,18,43),(0x6408e,19,58),(13644,20,43),(83758,21,57),(0x2c253,21,58),(5137,22,43),(99364,22,45),(0xcbba4,24,58),(8188,25,25),(48909,26,45),(79746,26,57),(0xc80ca,26,58),(30304,27,58),(3421,28,43),(0x6c9e6,28,58),(0xa0633,29,35),(0x181421,29,39),(84823,29,43),(0x10e8a5,29,52),(0x4e8d6,29,54),(0x3d820,29,55),(0x1bc1cb,29,56),(0xbb1bd,30,58),(0xd5b4a,31,45),(0x3717b,31,57),(0x40735,32,45),(0x2586e,32,57),(0x62cc4,32,58),(49081,33,57),(0xc7237,33,58),(18471,34,43),(0x15bc3e,35,36),(0xe92b8,35,46),(0x519d7,35,56),(94885,36,43),(0x290be,39,46),(0xd69bb,39,48),(0x29afad,39,57),(0x406b0,39,58),(3829,40,43),(1397,43,43),(19657,43,45),(92542,43,57),(0x169a3d,44,44),(0x8ea77,44,51),(0x28a0c5,45,52),(13327,46,52),(0xb4d60,46,55),(0x8dd54,48,48),(0x11dcd2,48,49),(0x135438,48,54),(0x6c372,49,54),(31374,51,51),(0xcd5f5,51,55),(75348,54,54),(63641,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23390,![2,0,1,0,-3,1,-2,-2,2,3,2,-4,-4]),(571,![38,0,40,0,-31,-15,9,-27,-3,-24,-3,26,20]),(4286,![1,0,1,0,-1,0,-4,3,-1,1,-1,4,-3]),(223,![5,0,14,0,-5,3,-36,29,-14,10,-14,40,-32])]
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
theorem conclusion : AffineWireTree.Solves t3072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3072

namespace W113Vega13.C08.N3077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6930bd66f9830588,0x110101020011,[.raw 2 0x35ddff5 35 0x2d3d4b3b23370a36192d032b01f024062114200a1e581d0a1302b119013e0137012c06]⟩,⟨2,0x1af396548f56473e,0x120101010011,[.raw 2 0x37dddf5 33 0x2d3d4b3b23370a36192d032b01f024062114200a1e581d0a1302b1190139020904]⟩,⟨2,0x71afe550b0c15426,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13e020104012c02]⟩,⟨2,0x434a880f5f7893a2,0x1010010001211,[.raw 2 0x1df7f75 12 0x13e02010401370136012c06]⟩,⟨2,0x369e32d02fc7798,0x110101021001,[.raw 2 0x35ddf7d 30 0x2ac3e01e13d4b3602ac2c032b0528032603c22414215a1d04bf15013702]⟩,⟨2,0x5887f61f72a9aa2,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x37af795595600eae,0x110101000211,[.raw 2 0x35ddff5 12 0x136020104013e0137012c06]⟩,⟨2,0x7ae0afa105abdd84,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x9b918de1c0a023c,0x110021010011,[.raw 2 0x35fddf5 12 0x13d01370130022408013502]⟩,⟨2,0x35c6d8bd9b9f20f4,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x2afe98baa630518,0x1001010210011,[.raw 2 0x1f77df5 12 0x13c0222040136012d012c06]⟩,⟨2,0x1cfe1efb46003544,0x1001010121100,[.raw 2 0x1f7775f 35 0x13e0137012c062d3d4b3b23370a36192d032b01f024062114200a1e581d0a1302b119]⟩,⟨2,0x23f8fd4b9e536bb4,0x1001010111002,[.raw 2 0x1f7757f 14 0x13e013c012c0222080136020104]⟩,⟨2,0x1fcfb65073b81568,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0xdfa4364cc5aa15a,0x1001010111200,[.raw 2 0x1f7757f 12 0x13e0137012c060136020104]⟩,⟨2,0x1cbe8362a1bc52ec,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x43ca311388a62168,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013b0134012c06]⟩,⟨2,0x891c43c4bb18a50,0x1000110121100,[.raw 2 0x1fd775f 26 0x373932383733022b6e240221021f18192e18020f01aa15013a02]⟩,⟨2,0x119a776add23634c,0x1001010110012,[.raw 2 0x1f775f7 10 0x13c0222040136020304]⟩,⟨2,0x12c1bcc851bfa62c,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0x1bf41f5e47b61db6,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0x1e98534683b770f4,0x1000120111100,[.raw 2 0x1fdf55f 26 0x373932383733022b6e240221021f18192e18020f01aa15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3077.length) := [(0xe20abdf9b1efb48c,1,14),(0x6219863d6bf5c774,1,21),(0x13c98852b156dede,13,61),(0x7b5b982d8735a38,14,50),(0x32179e66b4756d1a,14,56),(0xab0af545847796ae,14,59),(0x73eff42b7fa53324,14,62),(0x8630afeb8b4ca1ca,16,57),(0x4b623e30ef577dce,16,62),(0x29b26f7fc4626d82,17,53),(0x81228bf63025b3d0,17,54),(0xf0e605e710781a98,17,59),(0xfd379a496ec7916,17,60),(0x7b56b7396a0e5a38,18,44),(0x170443abf0eb5dad4,18,57),(0xbf85edeff2531a4,18,59),(0x6e60aca39d439b28,18,60),(0xf100ea073d18e2c,24,53),(0x21f6db3c1c549b00,24,62),(0x12f187544e429030,25,29),(0xa8f3612877dde6ac,25,46),(0x1850421c37ead04ba,25,51),(0x2a85caf21d5c968c,26,59),(0x6e57355eaf4a28a2,26,62),(0x238a44419ebadc0,29,31),(0x6337a7e4395e4ce0,29,36),(0x3554be1eb6ad5239e,29,39),(0x672f5bbde69f5aec,29,48),(0x15288efc4fc3280c4,29,54),(0x13e31c7a2960311c,29,60),(0xbff5e3d302ef645a,29,61),(0x48bd51e6460bfa16,30,46),(0x45e519de3de03066,30,53),(0xc0998c6ebc4e644,31,46),(0x1400e9819b113bb4c,31,57),(0x10fc24d61a1003eda,31,59),(0x8daf0a617595c54,31,62),(0x64d9df247d289d2a,34,43),(0x1a1f09cfe50051994,36,57),(0x3160113578b89e24,38,44),(0x1d1195452044123f0,39,45),(0x54f5d9dae5abfd1a2,39,57),(0xe6ad8acfbe20ee1,40,44),(0xa7ee7590674a5a9,41,61),(0x504348069486e911,43,44),(0x3b34141bed9e1e93,43,46),(0x9df2cf3ca80f1f5,43,51),(0x3f26e56a14a20dc2,43,59),(0x729c5bc28e0b77a,43,61),(0x3251b24d4b622135,43,62),(0x68b7158c11bcf8db,44,44),(0x1fb619bf4d70f31bc,45,50),(0x201de68a22ea99e1a,47,47),(0x20f9d470767ffd845,48,53),(0x8a2b9eac05bb74ab,48,56),(0x91d573a51524220b,48,62),(0x259f3782e2cba74e,50,50),(0x6ebd7828d3eb30c5,50,51),(0x88c3546e0915171b,50,55),(0x2bc76acd6ae31da2d,50,59),(0x2f0bb147062834c90,51,51),(0x73da94617eee4c66,51,62),(0x1ad5abf7482680b95,52,60),(0x10e4e6edc72f60c82,53,55),(0x263bd70fa0865b72e,53,57),(0x8333779e2ffbf19d,56,56),(0x25357276e6db75fcf,59,61),(0x1fe484db2c5e1bb9,60,60),(0x9ab60f3b17626fdf,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3077

namespace W113Vega13.C08.N3079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x45c473a65f4bdcd5d6d5a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x63adf5cb86f07142ceac6,0x111021000011,[.raw 2 0x357dff5 30 0x12f02323c32393733052d022b6e240220041f121e04192e18020f01aa19]⟩,⟨2,0x2c627bb8e6b9af08b97be,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x45d088420f3e022ba3592,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x54b184bd4eff2689d7c3c,0x110101000201,[.raw 2 0x35ddffd 10 0x13602013d0137013506]⟩,⟨2,0x5ca4c03c4be037d137c7a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xa2cc040bbd98e8d47bc8,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x42770289b431d8719b5d6,0x121101010001,[.raw 2 0x375ddfd 21 0x19361930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x108514ddd30fb775c8352,0x110001021011,[.raw 2 0x35fdf75 27 0x13d02053f053e053b053923372336053001290a24021d1e184617]⟩,⟨2,0x49b6b447af9b720315ae2,0x1001012010011,[.raw 2 0x1f77df5 10 0x13c020136012d012c06]⟩,⟨2,0x41b3c9abcc299129aee90,0x120101010011,[.raw 2 0x37dddf5 29 0xa3e193b0a2d012b322406210620161d02190210501501390131012c06]⟩,⟨2,0x176a2ecc110e1d79aa5d4,0x110021010011,[.raw 2 0x35fddf5 29 0x193e0a3d193b143919380a370f30022b0527021d0218020d2d19013502]⟩,⟨2,0x3e1e90f0d03e1e02a36ac,0x110201010011,[.raw 2 0x35fddf5 25 0xa3e193b0a2d012b322406210620161d021902105015013502]⟩,⟨2,0x20da0749393142a3be4a4,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0xd2488265a02aa4618c72,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xec358724726ef51e4e3aa,0x1001010110002,[.raw 2 0x1f775ff 40 0x2c53f7d3932357d3303c2300c2b02290196246419018218321004f117013f013d0138013601350a]⟩,⟨2,0x33cfac8e0b24b98fb93e8,0x1001010111002,[.raw 2 0x1f7757f 38 0x643f01963d323b323901c8356430322c062b01280a1a14192818141001e11b013f0138013606]⟩,⟨2,0x36d9282f884906677bd3c,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x40a9c2081c2483d44d8ac,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x4df790c20f4a8be9d2cc,0x1001001210001,[.raw 2 0x1f7ddfd 18 0x13f013c01390136012c0a0133012f012706]⟩,⟨2,0x94e1f495c9e519739a9e,0x11011200011,[.raw 2 0x3d75ff5 21 0x13f013c01360130012e012c022702230211013302]⟩,⟨2,0x2ea97dcea1f1f3c0659fe,0x110110201100,[.raw 2 0x35d7f5f 12 0x1330130012706013f020604]⟩,⟨2,0x298a91f51b2d3a306154,0x110110201110,[.raw 2 0x35d7f57 18 0x133012f012706013f013c01390136012c0a]⟩,⟨2,0x9ea0709fac71d8da8d74,0x1001020110001,[.raw 2 0x1f7f5fd 32 0x2c53f7d3932357d3303c2300c2b02290196246419018218321004f117013802]⟩,⟨2,0x1232f3eca0e5959368ec2,0x1201000110001,[.raw 2 0x1f7f5fd 10 0x13f0133013006013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3079.length) := [(0x50e57eb174db33b2c1bd2,3,43),(0x8d78bc6bd706bf804d6ce,13,61),(0x35dbd145506a388b0dcc4,14,14),(0xcd864ce055cc137b121a6,14,59),(0x46b027bd57f9dc2722156,14,61),(0x102d54e95ae484fff4ad0,15,61),(0x8cf1cc608e94029175870,15,63),(0x10a3254bdb4833d723f232,16,57),(0x198207244b98a9abe5b028,16,59),(0x698fe657a81e40d4d6228,17,54),(0x18c5c1e19cd38134570a1a,17,60),(0xcc2680aca06a468145716,17,61),(0x431b6a3dc32ec81f2c4d6,17,63),(0xd94601381d8e5d61f1630,18,60),(0xe5630a56beaa9ac4ce1ea,18,61),(0xd0bf77d404f8030d51614,22,57),(0xf10af46106bc20c4c0db0,22,60),(0x190f6d63bd04b3d6e836f0,23,57),(0x107dbd79b6d28f6aae5d6a,24,48),(0x1f9b199e0688722cf3961c,24,53),(0xcfd2cb76d81cc16228d5c,25,29),(0xabf784216cb6d80b50d98,25,46),(0xf3d8dd33bde5583856d26,25,48),(0x26f2a26d86776d58d59e8,25,53),(0x158232e011c28c05f18140,25,63),(0x1d6c4e98a66dcb436c1ec8,26,53),(0x5ba16fd1776be836dfefe,26,57),(0x19c0928f674807b2ceb444,26,59),(0xf789b2a693a6dad0ea950,26,61),(0x13f9f72098b24ef50c7310,29,31),(0xcf743448fae819ae7416,29,43),(0x3167bfd35c109dd7c568a,29,54),(0x121a5e51965c6d1a2ca622,30,48),(0xb97a9c33c928f42bda654,30,53),(0x1635d8b6658a7b58b308aa,30,57),(0x2475f73b84b04ff6718b2e,31,49),(0x16db1b086913d64e197f6,31,57),(0x15acbc6f0eabef2f55fc1e,31,59),(0x18156f6abc964f3b756fe,32,54),(0xd4a43e112b9ce002c17aa,33,54),(0x1c206f5d0aec2d19a35f2,33,61),(0x30f2a05210f89453060a2,36,43),(0x5bb8a65deba73fc054e2d,38,54),(0x5ad026425ae82989142eb,38,63),(0x4ff7b58e6029a9ad82b,40,44),(0x1d0f0a9d38747ba1548dc,41,44),(0x1d09325f782ad6bb97c2b,41,57),(0x4ca66c30d12567aa225f,42,57),(0x353042e14f316c12e419c,42,63),(0x26b4409c50a218c38439,43,44),(0x2a7971016091b287694f5,43,48),(0x19d2a20259a1897668700,43,51),(0x6975bf9be9e5277ce070,43,54),(0x2cbe8bbd0dbfcbfe02814,43,57),(0x2827ff9a4d53aed1443b2,43,59),(0x752466539531dc1b024b,43,61),(0x6bae024ae7b2632424b43,43,63),(0x30b2650fdab1c5b24cf507,44,44),(0x148cf2d797e8d0f76abc4c,46,60),(0x289835e96e76383aa144f6,48,48),(0x1cedc40ff5089b9d3a8c6,50,51),(0xc7c272cd591761b3e9c4b,50,59),(0x2cc394cae69134bcbd92f1,51,51),(0x4338079abd08b82dbe230,51,59),(0x1cba879fa2689f384fea30,53,55),(0x2e22af7a9a9f5add278eb7,54,60),(0x397ba70e95418e6275640d,55,63)]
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
theorem conclusion : AffineWireTree.Solves t3079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3079

namespace W113Vega13.C08.N3081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2127acbd7d21811a2aeb8c,0x120101010011,[.raw 2 0x37dddf5 29 0xa3e193b0a2d012b322406210620161d02190210501501390131012c06]⟩,⟨2,0x1076a18a34b1dcc95cdf06,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x216c536a0fb7d2dd9ff7e,0x1010010201101,[.raw 2 0x1df7f5d 26 0x8b3391d2b0e2a01961f0196160a150196120a0f08cc11013e02]⟩,⟨2,0x663930169f92e52508ef2,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x128d401b878f8043fc430e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x9545a0f4b4bb64e4a1d86,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x60c54a22fd427855ad218,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x14b235b0aab40637ca8c82,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x4de43558561ca7dec82d6,0x110021010011,[.raw 2 0x35fddf5 29 0x323f323e2d3d4b3b0f392d371e30042b2327041d0418040d7319013502]⟩,⟨2,0x203f04af9d8c5134d25c86,0x110010001112,[.raw 2 0x35f7f57 12 0x140020134012e012c022408]⟩,⟨2,0x2857209b55ef7bff48660,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12e020540053905330a220420041d02180f0f]⟩,⟨2,0x1602dd25e2188789b9e820,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x6e57f7463ea772b1afd36,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x9512d18c7a362db89f20c,0x1001020110011,[.raw 2 0x1f7f5f5 8 0x13c022204013f02]⟩,⟨2,0x9c6ba2ff1858a856c96b8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0x3a69309b3b8a46793c64c,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0x6410d75c8e23d3754ff22,0x1020110101100,[.raw 2 0x1fd775f 23 0x73392d360128018c240a1808172414080f01cd11013a02]⟩,⟨2,0x131e1c0d0200e9cbc6dc8,0x1001010111012,[.raw 2 0x1f77577 10 0x13c0222020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3081.length) := [(0x231fc14143bd9a84f142c,14,50),(0x62a15e948a37a76fa65a2,14,61),(0xeeeeb250aaa440d371400,14,64),(0x3f30b108d40f9ba7ecafe,16,54),(0x11406594a9f18d10625ae6,16,61),(0xa8007b93fa0c5647613da,17,51),(0x633fcc17ed5ea60c0b7888,17,59),(0x506a993e5700c1d5d436b4,17,64),(0x31c6cee37da4f02c309758,18,44),(0xcffedc44623a7d66a9d10,18,48),(0x3cc91564776e018430757e,19,57),(0x1321351ec24d6f833f2264,19,62),(0xf45cc172f987bcb78cb9c,20,48),(0x46a0aabb49fcc4056747b2,20,57),(0x21ddcd2735a1b353ed0be4,22,57),(0x2915400fd8c227e197676,23,48),(0x254710ea608f3a94585c02,23,57),(0x13d9a98fa5270dcc0443e,24,43),(0x22679abef862a43f831514,25,29),(0x3af30f7f8648bfb0023342,25,46),(0x22136d514828f1ce110a92,25,57),(0x29f531124c8432bdb5811e,25,59),(0x17db3f31c8c5bb7bdcd466,25,62),(0x51d25c7a8847d15aae634,29,43),(0x2ed51fe4b54a08ed1472ee,29,54),(0x3672787c06c070895e2d02,29,62),(0x1adcb2eb6a309c761c6a18,30,46),(0x8deec93de6892a8bc5bd0,30,54),(0x3729de47549c3f9697486e,31,57),(0xde78ec73c8a2263b03942,31,63),(0x1a6d1d1d08686028e99ebc,32,36),(0x1ca0d06c56c1ab08d4804e,32,54),(0x1644a4731f0be105a5b8,33,59),(0x363ecfb125f34ab7a043c,36,41),(0x2309825fa03377fd769e8,36,43),(0xd25ca1b6a14266a8dc28,38,54),(0x1455092c3de831b6a9b3dc,39,39),(0x67daa392fecaef798babdb,39,48),(0x4a2c87f4f940b386aeacb0,39,57),(0x8f3c0fd823b912a88d66,42,54),(0x26027f1ba4f9e5c5982a9,42,57),(0x9f4eaeffd5ce5e7410a0,43,43),(0x1537953bb7b1e8f26a6e4c,43,44),(0x1a3cddf95cefb6e0327be,43,46),(0x2808e0877506c8f934d74,43,48),(0x2256f793d7a950a9b2b7c,43,51),(0x1256166910439550de105a,43,57),(0xf750b9a4b1044b0cd8de8,43,59),(0x2ea7cfdcdb824591aa318,43,60),(0x1f5be07b41e38e54a0251,43,62),(0x7de882a09fe199372e4ec0,44,44),(0x14cb480cc38663ad2090f1,44,48),(0x4504f02bef199b661188a,44,53),(0x17d61305d4de716441e4e0,45,64),(0xf5a6d69a75dced28c3a214,46,48),(0x188d280cddad0ad1d053b3,46,55),(0xb25f17f90a454419f5544,48,53),(0x254f01ef3ea2294a452c84,48,54),(0x80848fdd2ec79be594ad47,48,61),(0x608c88ef0561b9471dd22,49,60),(0x92b094cd6b93ecbb7db9d5,49,64),(0x1e84632f23c41cd02fa8,50,55),(0x437065990a7bfed268d2fb,51,51),(0x2e0e6d87c74f0af0e9becd,52,52),(0xd9705cdad3aa9c619393c6,52,59),(0x45bcb9011d5c212eea118d,52,60),(0x16f0b0a394884ba3707300,53,63),(0x34783c22bd8eb6562c36d4,54,59),(0xe09deb3fad2425a6f7750,56,64),(0x1065defb1d8f5f463117d35,59,61),(0x1a4229fbc3277c895cb3ff,60,60),(0x25298b1a2db91902a7c9ed,61,63),(0x3271d4c2d324def0a241af,61,64),(0x7107825bcc2dac41d39b0c,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3081

namespace W113Vega13.C08.N3082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x2a6444e4d5adde73552f98a,0x110101020001,[.raw 2 0x35ddffd 33 0x19400f3f053e0f3d0a3b1e390f3619332330022b46240220181d5f1b0137020304]⟩,⟨2,0x2263693a6a75c564d94c63c,0x1121001010001,[.raw 2 0x177ddfd 14 0x140013d0133013101300a012702]⟩,⟨2,0x66546c7d6e42fc8ab0d96b0,0x110101021001,[.raw 2 0x35ddf7d 29 0xa400f3f0f3d143905360a330f30012b28240e1d041246033719013702]⟩,⟨2,0x3a63463a2578e80472d6c98,0x101101210011,[.raw 2 0x375ddf5 23 0x2ac3e7d32062b012a3c1f3c1c0a1a3c1303c211013902]⟩,⟨2,0x1d944a5033596b35ac507ff0,0x120101010001,[.raw 2 0x37dddfd 35 0x19400f3f053e0f3d0a3b1e390f3619332330022b46240220181d5f1b0131012d012c06]⟩,⟨2,0x1216ec6c32e4790d89b701bc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x9f74a85a73edae602294f30,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x55e91d4a2030927fe05ead0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1e0e963202541c32d36ef74,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1915961d698e23be195f3e1a,0x110012001111,[.raw 2 0x35f7f55 10 0x13f013d013206014002]⟩,⟨2,0x154c665ed2cfb0bfd0737832,0x121001010011,[.raw 2 0x377ddf5 23 0x13a0273392d360128018c240a1808172414080f01cd11]⟩,⟨2,0xac067314d12abae641d69a2,0x1001010120110,[.raw 2 0x1f777d7 29 0x137020a400f3f0f3d143905360a330f30012b28240e1d041246033719]⟩,⟨2,0x9addba8f30eeb8abb1518c2,0x1001010121110,[.raw 2 0x1f77757 33 0x13702030419400f3f053e0f3d0a3b1e390f3619332330022b46240220181d5f1b]⟩,⟨2,0x71c9fb5052cf58a6db8e4b6,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x253fe97da37ba5c8515001e,0x110101001102,[.raw 2 0x35ddf5f 10 0x136020304013c022204]⟩,⟨2,0x21fccafbb9abf4509d20aada,0x1000120111100,[.raw 2 0x1fdf55f 30 0x2d3f053c05393733322d022b6e240220041f16192e18020f01aa19012f02]⟩,⟨2,0x621b4f020b44a692f80056e,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x77ac778a2501f4fc3ed2204,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013b0134012c06]⟩,⟨2,0x10bd167beace1fa4b012b4ce,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x140013d01320601330130012706]⟩,⟨2,0x593a4def42dfcf622e78192,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x11cc1050e3284a10d2383480,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x7d21e5a2bf170f3e4ed32e,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0x8360c620deb249491fbcee0,0x110110201100,[.raw 2 0x35d7f5f 14 0x13301300127060140013d013206]⟩,⟨2,0x12256432795014cca702fd8,0x11011200011,[.raw 2 0x3d75ff5 14 0x140013d0132013001270a013302]⟩,⟨2,0x6d63fc1f42a36e7911eb372,0x110010201111,[.raw 2 0x35f7f55 14 0x13d01330132013001270a014002]⟩,⟨2,0xb6606c7bfbab66a08d4dd74,0x1001020110011,[.raw 2 0x1f7f5f5 8 0x13c022204013f02]⟩,⟨2,0x11d0073f89f6f65f8be9b8,0x1001010110012,[.raw 2 0x1f775f7 10 0x13c0222040136020304]⟩,⟨2,0x7a66625971d3a10608aeb96,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3082.length) := [(0x24080819b43198dc4cb18c54,3,24),(0x874a66674930d0348f4dcd46,14,50),(0x1b0bb18913184599e2a01632,14,59),(0xa8bbbeeb8cf3604e10122480,14,61),(0x21107468f821665589f696c8,16,36),(0x1ea4f36218920006716118,16,51),(0x8bed97f61ae0520bc0eb2b72,16,57),(0xfe398dd718939e598142b40,16,63),(0x525720c5f955c08af862c32a,17,59),(0x3ec23a4e12ad85c6b530ca,18,43),(0x5da971a66d0904ea1c445016,18,44),(0x17495281bda07e4339c425d8,18,48),(0x949f9e06c8d77e5e90714f8,18,57),(0x7a71d48b05f2c68ffe71bbc,18,60),(0xab7b2837a4b596e2b759940,18,61),(0x3490827c24886cc15e172648,19,51),(0x15358e97207f9192bc64c792,19,64),(0x529be7a607d7acc73ce27a0,22,48),(0x2dc72057d675cbe3f2272e4,22,57),(0x12c71a53b449da47c41cd546,23,48),(0x7cae0522fb724c36f2d7f60,24,43),(0x3fdc498bd1a5803d66866668,24,61),(0xb67269d1c3839d35521cfe,26,53),(0x7966a827fea712a88952914,26,59),(0x1551e7c4be4dde58060353b6,28,48),(0x4d953ea48d6e283d8ce0d9c8,29,36),(0x136e69e974fa23f2b57c8dc2,29,62),(0x46499abf877792a743351fe,31,48),(0x1326186576feaa83f5fcac24,31,49),(0xe0ab5fe8a850478e1c57b6,31,57),(0xb0c4b51757aba322f2ab52e,31,63),(0x1dcbadcb53011ff4bc96a672,32,54),(0x18dc96128f146410ed7dc1f4,33,51),(0x138632855d628c4e7de1b4e6,33,59),(0x18db6b456d15d5a794210c26,34,43),(0x4c58b5462627d31a737b521,38,53),(0x2734a3ffc0e6d0bccbcaa292,39,57),(0x8406e0d40385cd1f4d939,40,43),(0x7c8272269f3668b734fb5a6,40,57),(0x842465c8710772de8077189,40,61),(0x2a006691b35709336e2886,43,43),(0x68cb4bdd5616518a7fba11,43,44),(0xc059ead14e8e610b48ce87a,43,48),(0xb33eac3e0c0d78cade989af,43,51),(0x6181eedb111d9b982f1756d,43,57),(0xd3c6648a6ce396bd63a4bf0,43,59),(0x166c30f3ac9af9c15a4e028d,43,61),(0x18bbab7c8092c6891ab8b88d,43,64),(0xf0451822c4a4a6ab8ec43cd,44,44),(0x16dde34aeea65f3099ed6e59,44,64),(0x29fa41e66f23433a09e62e12,48,48),(0xb186832cd32a1c43e9bb1b9,48,61),(0x1bbcb514d14d6857886fc4d6,50,52),(0xdc5ac37ef8c64e48ed2f4e2e,50,60),(0xc4bc28de3261bfaf451836b3,51,51),(0x555d2277e32c0662e292e071,52,59),(0x13bf0aa933dcdadb99bca6a97,53,55),(0xb4baaceaa3928a63a9285684,53,57),(0x7f52d98759b262be7f277303,54,57),(0x14e6ed48ef20c3cac8c228ef,58,59),(0xdf1a9bfb363e3d00e950645,60,60),(0x6269223c530daac579563ee7,60,61),(0x50570347821686f833c9e31,62,64),(0xe61fa525a90559210e6ed851,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3082

namespace W113Vega13.C08.N3084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x18f31767988dd4c137fdce,0x1001010210001,[.raw 2 0x1f77dfd 36 0x643e323d193964336430192c062b0128322364223c191e180293190136012d012c020108]⟩,⟨2,0x85328a1da3ff93afa4de18,0x1001010210011,[.raw 2 0x1f77df5 28 0x643e32373232642c062b01290a1a2819281001e1130136012d012c06]⟩,⟨2,0x436352c272c93558f26d1a,0x1001010110002,[.raw 2 0x1f775ff 34 0x643e323d193964336430192c062b0128322364223c191e1802931901360203020106]⟩,⟨2,0xe0d24581930badbb047784,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x144621175620a7a67a239c,0x211011000001,[.raw 2 0x3d75ffd 8 0x130020133020104]⟩,⟨2,0x64023d85e7b48cdea940e4,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0xceadf76524bb461b754e94,0x1001012010011,[.raw 2 0x1f77df5 10 0x13c020136012d012c06]⟩,⟨2,0x32075bbc2df440f47fa2f8,0x120101010011,[.raw 2 0x37dddf5 29 0x193b0533052d012b322402210820021e181d02191e0150170139020904]⟩,⟨2,0x5a3ae604fc5c168e4b1f86,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0x1c36211acf5580bbd6bfa2,0x1010010020101,[.raw 2 0x1df7fdd 29 0xa3e0f3c1e390a380a370f360f330530012b061d02181917012c020104]⟩,⟨2,0xcb16cabf930eba9d232d8,0x1010010200101,[.raw 2 0x1df7fdd 13 0x1939012b012a1907012c020104]⟩,⟨2,0x4d05f30e5648fce3c159c,0x1121001010001,[.raw 2 0x177ddfd 18 0x13e013c013a013901360133012c0e012702]⟩,⟨2,0x8d7afc6a19e36535d495f2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xe897f70bcf56acc06bdfb6,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,0x1c7121e4523f98dd133e0e,0x110101001102,[.raw 2 0x35ddf5f 26 0x136020304643e32373232642c062b01290a1a2819281001e113]⟩,⟨2,0x91d44ebef282540c30ae1e,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x643e323d193964336430192c062b0128322364223c191e18029319013802]⟩,⟨2,0xf8c579a75225c50931800,0x100121111100,[.raw 2 0x37dd55f 27 0xa3d053919380a3305300a2c012b0a23021e041902111417013e02]⟩,⟨2,0x301af4321ee2fa13db1c0,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x3e0d7695dabb7db220bb1a,0x10211000111,[.raw 2 0x3df5fd5 14 0x13c0136012706013e0133012c06]⟩,⟨2,0x156d65a529fb75a29665b6,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013c0136012d06]⟩,⟨2,0x884a9388b7dcb494c603f0,0x110201000101,[.raw 2 0x35fdfdd 25 0x13602283e193c142d412c012b2824101802140a1050014115]⟩,⟨2,0x78ed482a17cadb82a224b6,0x2011010000011,[.raw 2 0x3d77ff5 8 0x13e020133020604]⟩,⟨2,0x10f699077643cf9c9b543da,0x1011020000011,[.raw 2 0x1d7fff5 27 0x13e020a3d053919380a3305300a2c012b0a23021e041902111417]⟩,⟨2,0x4191696a9f21d2a0c92d6,0x1000110121100,[.raw 2 0x1fd775f 26 0x373932383733022b6e240221021f18192e18020f01aa15013a02]⟩,⟨2,0xaf7c4a238889571ac17eca,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x13e0134012c022408013802]⟩,⟨2,0x3bc59ea64e9c0fbeac9320,0x10210101110,[.raw 2 0x3df7757 14 0x12702013e013c01360133012c0a]⟩,⟨2,0x3d29505a2314ab05adcb06,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1340224020306012f02]⟩,⟨2,0x2639fc9b3bba6dcb77b92,0x1010020101100,[.raw 2 0x1dff75f 31 0x139020a3e323d283c233823333c2f322c032b1424061f061d021046014b1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3084.length) := [(0x19bcf77e8848ea6b9e66ac,13,43),(0xdea1837256b7ad58afc212,13,50),(0x584b6aeb1ceadbdc6637d0,14,14),(0x1702ed006c60f149becc24,14,26),(0x157bb6e84a29663016ae22,14,43),(0x7580504700eaae279c6532,14,51),(0x10d096f56b7f78e55ad9eb6,14,59),(0x33175a0a12f814bbd14f32,15,51),(0x179276d261337649f5c4292,16,51),(0xa263aff17a2173f413befa,16,57),(0xaf64751d3895ca4b62aacc,17,17),(0x5bf84783f615cd3785309c,17,18),(0x43f1e3b43792996de67820,17,19),(0x27933f29e0631a2c709d2c,17,43),(0x20a53a1c0da1a0fc7b60d22,17,51),(0x41e52a6741026d0d8ab200,18,43),(0x1e30aedc4c472ee4a127ed0,18,44),(0xd33a36cb9b87f0ac1948a,18,48),(0x1ca27b316dd08a47c1aa40a,18,59),(0x27c232fb06b73b711494084,18,60),(0x13a6f394094d5d2119a5e62,19,60),(0xad84a8c6c824a290056bfa,20,45),(0x2d2c6243ce88824d267386,20,57),(0x7580504700eaae279c6532,21,62),(0x2ce35faa7936c5cc7759c8,23,57),(0x946b3f8ddd93d04ff28f60,24,50),(0x6677e3f75743c00167ec72,24,51),(0x6e9665edfee2385fbb0fe0,24,52),(0xce0d1a3400f18f71463aee,24,61),(0x1cb82b5ef3561c65a6ade0,25,25),(0x53e9537a743860afb894cc,25,29),(0xfe174297f1bb385d78bd0,26,26),(0x3d3490b1ca9e84ddf72eabe,26,51),(0x59314a22f504bea68a81a20,26,62),(0x4ca80d23ac0690008b0ac,29,29),(0xe591e0e0fce3273428cb0,29,30),(0x3f553d50bdda3adf5afaa8,29,54),(0x9b46a47f4e47f1767002e8,31,31),(0x1fba4ba9d7b182cb35213e6,31,48),(0x32a75b17af93e13d5448726,31,62),(0x1888170d8c1bd06a6698996,32,39),(0x4a3623cf3a232cf843490a,32,43),(0x26f7dac753f0c535a80c500,32,54),(0x68f9003a01526d0141954,33,43),(0x5ec42eec140c6f8941e220,33,54),(0x80da0d10bd1c519bee4668,33,62),(0x2bf445723f795e2e88de76,35,38),(0x13cec6111a735b52388642,38,50),(0x5c957e252b899220bf9c6f,38,62),(0xbe6a0253ee201e864a24c8,39,39),(0x2c51f1074cb497f734c847,40,44),(0x1b8bd363faf22ea4786ba,40,59),(0x5a4f7f990faaa45bf770c,41,54),(0x11254826f8d450e3f3d26f,41,57),(0xd182bd7297820ffaacf4b,42,51),(0x5285f3d8b8a9e34408c33c,42,62),(0x3da18d5dd1ed29aee7673,43,43),(0xef7b8a3a7cd6d34f22f8c,43,46),(0x21914613698f93b766b3fe,43,54),(0x4b93d299b2554c5d8c4167,43,57),(0x291ed6480fa5f7370ee31e,43,59),(0x10e5ab98e078e13650db7c1,43,62),(0x2036621dbf835bf3b7e7561,44,44),(0x2fe71ef784d23b03b90a92,50,55)]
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
theorem conclusion : AffineWireTree.Solves t3084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3084

namespace W113Vega13.C08.N3086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa8bf6da979ae5c824e4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x13208c220bee7abeb8a8,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x213891db41473be9c67a,0x120101010011,[.raw 2 0x37dddf5 29 0x143e193b142d012b3224022102201e1d02190210501501390131012c06]⟩,⟨2,0x833b94621a3bdf0d232,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x7ef2c8f31a2b3072b56,0x110020001111,[.raw 2 0x35fff55 35 0x13f0202c53d02de3c323b02de39193702de2c012b062603f4241420781d4619048d19]⟩,⟨2,0x13065896e9cdd04d79d8,0x110010001112,[.raw 2 0x35f7f57 12 0x13f020134012e012c022408]⟩,⟨2,0xa4eb44966042756c8d2,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x657ba79b11bd999188,0x120100111100,[.raw 2 0x37df55f 19 0x53f053905330a220420041d02180f0f012e02]⟩,⟨2,0xd3b97a5481cf044d9cc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xa934a03a6a802112b2e,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x44bbb97c578092b8484,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x7b52cfdcefaf2f5ad4c,0x1001021010011,[.raw 2 0x1f7ddf5 31 0x13c02193f193d0f39053619301e2c012b0f270a240820021d02181010411b]⟩,⟨2,0x36a24163e5f36a06440,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0x8d2aa6c2c6c7f3998e2,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013b0134012c06]⟩,⟨2,0x93e3a020de04fd9fa76,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x50580973997dfb92596,0x1020110101100,[.raw 2 0x1fd775f 23 0x73392d360128018c240a1808172414080f01cd11013a02]⟩,⟨2,0xb833c99578ff46f54ae,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x477e2cc5b2107687100,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x2fd4dc612988f3217d2,0x1001010110012,[.raw 2 0x1f775f7 10 0x13c0222040136020304]⟩,⟨2,0x3409f0cb39d50cbd936,0x1001010111012,[.raw 2 0x1f77577 10 0x13c0222020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3086.length) := [(0x8bfcf6aef714853b9588,1,63),(0xba6e2758030b0c3c4c0,3,13),(0x2751eacfcc595cea7544,3,24),(0x802a06e2e5efcd401b4,3,38),(0x17a27c432c5b4febc8e60,3,48),(0x4e47cd3c07f74cf79334,3,51),(0x6ab35c9af375f86420a4,3,59),(0x477d1e020a630a9628b2,3,60),(0x1b7682c30592891c8f6a,14,63),(0x19ded6d931629d779c44,17,59),(0x1aa6c88f84519d63b97e,17,63),(0x327ba7558dd2d4492246,18,57),(0x15e4c3656d587dc7d6dc,18,59),(0x1aceb1cdf7a886a85fa4,19,35),(0x7b9e25f98aaabc0fc50,19,57),(0x34fd3fcb594aca1dcfb2,22,57),(0x27381a49ace45adda2b2,23,57),(0x36ec634939ba2db9ae,25,43),(0x6010a9e8db6d1a0b846e,25,46),(0x5bebf38578590edcdbba,29,39),(0x3d6be71d3ca3ef14034,29,43),(0x25c3120dee2f97871028,29,48),(0x18012ba28c13faa2c340,29,54),(0x71558568c35daaabc7c,29,56),(0x1da976c6008f1152c4a8,29,60),(0x7883c8077657fc531e2,29,62),(0x29c81545ebdde1bb71f8,30,46),(0x5cb8def2bbef644776,30,54),(0x4a558c77f4c01798ca9a,31,57),(0x26dcca6e12580edbfcb8,32,36),(0x7c5fc52266e2169e016,32,54),(0x1bf81097b54a53364d04,33,59),(0x79550bd2583d3e8fbbc,34,43),(0x16716baf5d25681d8246,35,50),(0x6ccd0ed15dfacac1ba0,36,43),(0x981c31d3a0268c6acb62,36,44),(0x386870d24903f808a90c,36,57),(0xd388ecb4f3abcd2b645,39,39),(0x16977cafe0023ac1b712,39,48),(0xfdbd37bd228dcf1bd016,39,57),(0x7ae9e695369f74fa7410,39,61),(0x9a7fba5f7552975945,43,43),(0x19d3a5788fd9784de0b7,43,44),(0xa103621d3b97b474b61,43,46),(0x31764f0430b4dfb5071,43,51),(0xb250427690579330570,43,57),(0xbb178e858cc8931e387,43,59),(0x12fba12b7209e14cddc,43,60),(0x23672b063492f303306,43,61),(0x106e205daff6657cf22ae,44,44),(0x37672848254242050d0d,44,53),(0x40412274e787ca6f92b0,44,54),(0x464222b74446e00723a8,44,61),(0x23f4bef4252b25fa7963,45,63),(0x79b3a3952cd4dc57fda7,46,48),(0x58d8fbf2ee28813c9f02,46,55),(0x1e57d136a168d0a2d3b8,46,57),(0xa90f6ba04fab3f96420,49,63),(0x1e40de6268a626396f,50,57),(0x77e22babd7617c79483e,51,51),(0xd0515ee5a0997ac899a,51,52),(0x3311f6742ee1e2e81221,51,60),(0x7cca21d15de907715899,52,59),(0x622cc986b927511242fe,52,61),(0xfac2159a0e6c50a086f,53,57),(0x3a16e88c49b16b6b58ce,54,56),(0x42b6e55ba585765dd046,54,59),(0x138295a90d09ead38d5,56,56),(0x54a3af4bcdf9ad0acb3,58,60),(0x2280b89acb6484770524,59,62),(0x56a3f81951b1f1f515d,60,63),(0x830d988fe4e25d99e84a,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3086

namespace W113Vega13.C08.N3089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xfa23304f3f7f7aa36f14e,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193e193c19390533052d012b3c24021f021918180810020f5a19012f02]⟩,⟨2,0x3b816ca36811eac67ea6e,0x1001010111210,[.raw 2 0x1f77577 10 0x1400139013706013602]⟩,⟨2,0xa1d288c157b6ea1fc0df8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0x95234c6f36f9509753d42,0x120101010011,[.raw 2 0x37dddf5 29 0x53f0f3e143b0f2d012b1e240221021e161d02103c15013a0139013506]⟩,⟨2,0x7be268c306485b5483e78,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x619e84cec675ee0369ede,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x47a30e29156071764907e,0x1001012010011,[.raw 2 0x1f77df5 10 0x13c020136012d012c06]⟩,⟨2,0x16fa37e91ac143d7bb9e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x315e3fefe045c12c25020,0x110201010011,[.raw 2 0x35fddf5 25 0x53f0f3e143b0f2d012b1e240221021e161d02103c15013502]⟩,⟨2,0xa3ef94e8b31dd3f6a8eec,0x121001010011,[.raw 2 0x377ddf5 23 0x13a0273392d360128018c240a1808172414080f01cd11]⟩,⟨2,0x9c9307484c277dd55f29c,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x2e399cbb98af09d77996c,0x111021000011,[.raw 2 0x357dff5 29 0x12f02193e193c19390533052d012b3c24021f021918180810020f5a19]⟩,⟨2,0xbc7252a3a444e06e90742,0x110101000201,[.raw 2 0x35ddffd 10 0x1360201400139013706]⟩,⟨2,0x6afba52e747caae1d1218,0x100102111100,[.raw 2 0x37df55f 6 0x13e02012e02]⟩,⟨2,0x19e3c55799056a9c8aa98,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1b205ea1c2b640e9cc300,0x121101010001,[.raw 2 0x375ddfd 19 0x19361930022b02261e1d0a140a12640f012d02]⟩,⟨2,0x1000e2638e7d1fd726c6e,0x101101210011,[.raw 2 0x375ddf5 23 0x7d3201962c062b012a3c1e3c1d0a1a3c1302ac11013902]⟩,⟨2,0x826dbf7d1287cc4d19282,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x7efe2b338e3eeeb90b966,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x18c025c3e77ed79c70d48,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x15d157de4a2de09076a210,0x1001010110002,[.raw 2 0x1f775ff 33 0xa41053f0a3d053b053905370f30052c012b021902180410191901400136012d06]⟩,⟨2,0x80be49aaf97c2305961a8,0x1001010111002,[.raw 2 0x1f7757f 34 0x6441323b32390f355530322c042b061f081a0619281808170e1001aa1b0136020104]⟩,⟨2,0x6905751e360a0b8718852,0x110101001112,[.raw 2 0x35ddf57 33 0x1400136012d060a41053f0a3d053b053905370f30052c012b0219021804101919]⟩,⟨2,0x4dc0c34ab97019040376a,0x1002110100100,[.raw 2 0x1fd77df 10 0x13d020140013a013906]⟩,⟨2,0x435675a29932e00753d6,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x731ac8e20e5c83c903c14,0x1001210101100,[.raw 2 0x1f7775f 25 0x13502053f0f3e143b0f2d012b1e240221021e161d02103c15]⟩,⟨2,0x4056682ed5e2e833c8258,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12e02013e02]⟩,⟨2,0xb5d21ecea6045f48ec65e,0x110110201100,[.raw 2 0x35d7f5f 21 0x13301300127060141013f013c013602230201020d]⟩,⟨2,0x1c2ff9f3fec436fec9d88,0x1001020110001,[.raw 2 0x1f7f5fd 29 0xa41053f0a3d053b053905370f30052c012b0219021804101919013802]⟩,⟨2,0x90faabdcdd1931974fe4c,0x1001200110001,[.raw 2 0x1f7f5fd 30 0x6941283f643d2839143619332d30032b5a24201d06120610018c19013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3089.length) := [(0x405c8f8b260471ab921a4,3,43),(0x18cd99b6bb0fbb9dc44d0c,13,54),(0x469e49032ee0284e53591a,13,65),(0x66aeb4d66fe6bc523a2f4,14,14),(0x3730b99571011130a9bf4a,14,59),(0xf5383448ac04d9ecd940a,14,60),(0x118c920e1a7fef13f1c70c,15,57),(0x5492659a8c23a7e740aee,15,65),(0x6b9cac39a7acaec23954c,16,16),(0x2825fe34265c2ef4fa9e5e,16,57),(0xc87074509ad22e7b10e22,18,51),(0x30f54083d0de579010bea,21,61),(0xca3ac077f8500f3b5eaf8,22,59),(0x1de98dad9d16b0dee574ac,22,61),(0x26ea22dbd690809f46096,23,57),(0x156b644c970a3af9c1db24,24,48),(0x23437079299cd2e45a8f7a,24,54),(0x4c59d890406e0e9587c06,24,57),(0x35952eee91fb7ff6724c,24,61),(0x1576a42a6fa9ce8adbbc54,25,48),(0x24a46241d33c620a8a551e,25,63),(0x379e84b4db74dc0e562e86,25,65),(0x9fa79156e6d835710d468,26,57),(0x109edde44c4f7069436a7a,26,59),(0xa604b4d1c5aa739cc8756,26,61),(0x464229f9224c5ae3f646c4,26,65),(0x186abd1b208ac4d822c03c,29,30),(0x2df7341c10162975308cc,29,31),(0x4ec2e7f794df3aafe3168,29,43),(0x2081447ea35d79260e48e0,29,62),(0xc73e99518d66026b113f8,30,48),(0x4afc90cfce89999c7958de,30,57),(0x259b1bcdeaa211dce30e52,31,57),(0xdadb6c8b97002707cf3fe,31,65),(0x25c3dce3429ea8f5bb7596,32,63),(0x4cf25914232a4685f2554c,33,54),(0x1a0484bf2b2eda5d4cbd3e,33,59),(0x1693359605e8ab0ac0a6fc,33,64),(0x243ee6c643fe2582dc74a,33,65),(0x6dfd2f5e9524f8bb84884,36,43),(0xca3f8bad727442da3f30,38,61),(0x982cb84d6a389a87fcf99,38,65),(0x3a46980d4a8d1488601d6,40,57),(0x25be50a4c0d89c32d2d5a,41,48),(0x244628f57226ab538c9dd,42,57),(0x207abd18f4c163fd7e286,42,61),(0x7da688ace1a4ef4a538,43,43),(0x6b3e90f595c248796bc3c,43,48),(0x710a3a1c72a4b77e71ce5,43,51),(0xe53e30165dbba43ea1a8b,43,57),(0x4e7cd90d22f14c7452cca,43,59),(0x6c167906989dab355524e,43,63),(0x8d34b62aaa062aa169e3a,43,65),(0x3fe8e5f72fdac5bc9f9c68,44,44),(0x1c0c700665d5f22ca959ef,46,60),(0x671f273b33b13a1a17bd2c,48,48),(0x2e0b6c937672ed5fdbea6,48,55),(0x859d3befcd3f95b9f95cc7,51,51),(0x112cbe7d8a41a1c959d76e,54,55),(0x308cbf77730a3ce8f625c5,54,60),(0x50f1d73c26064667611bb2,55,61),(0x43622176dd817f0821c2f7,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3089

namespace W113Vega13.C08.N3092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x6ee4ab800e5baface18,0x110101020001,[.raw 2 0x35ddffd 46 0x1964302ac4101963f03c23b05d53902ac3601963303a92c242b012804d8240a2003a41d0adf1b01400139013706]⟩,⟨2,0x335ece72c0a1db99a2e,0x110101021001,[.raw 2 0x35ddf7d 29 0x2ac4301963b03c23901962c062b012802ac244621781d03db13013702]⟩,⟨2,0x1424ceb8c6752136d4c0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5f3eedf698718f4d418,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x25df7a45aeffc7d8117e,0x120101010001,[.raw 2 0x37dddfd 46 0x1964302ac4101963f03c23b05d53902ac3601963303a92c242b012804d8240a2003a41d0adf1b0131012d012c06]⟩,⟨2,0x23bd0811be924918ef2,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1420140013906012f02]⟩,⟨2,0x24090c7fbeca3d3165a,0x1101201010001,[.raw 2 0x177ddfd 10 0x1430142013b06012702]⟩,⟨2,0x467a61d92f0acbe67a6,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x13a593199affed512552,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x299944b872c6acdb756,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193e193c19390533052d012b3c24021f021918180810020f5a19012f02]⟩,⟨2,0x308f5bdf43184213944,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x710770a3df5940a6e62,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0xccd5c07c0ff520b63f0,0x110101000211,[.raw 2 0x35ddff5 12 0x13602010401430139013706]⟩,⟨2,0x89db5c73714e1f8d4c,0x110101001102,[.raw 2 0x35ddf5f 12 0x1400139013606013c022204]⟩,⟨2,0x8a517e2ce342603c80a,0x1001010121100,[.raw 2 0x1f7775f 29 0x1430139013706053f0f3e143b0f2d012b1e240221021e161d02103c15]⟩,⟨2,0xc324f5a9f1f71591a6,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x739c59f719ac442854e,0x1010010200101,[.raw 2 0x1df7fdd 13 0x1939012b012a1907012c020104]⟩,⟨2,0xa54f0df2ea7425d18d8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x237d706b4b57a746386,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0xaadbe489d9979ed3dde,0x20110101110,[.raw 2 0x3fd7757 14 0x1270201430142013b013a01390a]⟩,⟨2,0x4a040a2a4a3b97dbe1e,0x10210101110,[.raw 2 0x3df7757 10 0x1270201430142013b06]⟩,⟨2,0x1d05f0c0e897d953b6c,0x1001020110011,[.raw 2 0x1f7f5f5 15 0x13c02220401430141013901380209]⟩,⟨2,0xae009d42334c16d8ec,0x1001010110012,[.raw 2 0x1f775f7 12 0x13c02220401400139013606]⟩,⟨2,0xc54813a2bb7b5f6e5f8,0x1001010111002,[.raw 2 0x1f7757f 14 0x143013c01390222080136020104]⟩,⟨2,0xb473512408fdec5315c,0x1001010111200,[.raw 2 0x1f7757f 12 0x14301390137060136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3092.length) := [(0x1bf47c201e606d7a8968,3,43),(0xbb952387ae4a6def30,13,59),(0x15945e9f75d9012a2248,13,67),(0x24effbfcaaa9167be87e,14,50),(0x402ef45d0715034b2744,14,59),(0x226005146a36d25a74e0,14,64),(0x47facfb10b71273a338,16,35),(0x173027714a43b0a008d4,16,48),(0x2d84cc801bb6404a6df0,16,57),(0x3ad510aee1cef440618,17,17),(0xc76d7384241d7e95776,17,54),(0x17b6b9759503a1f8800e,17,59),(0x50a7b98ab7a55347594,17,61),(0xe094e9db5b344e73f8c,17,67),(0xb55d2a3c2ce339a7aa4,18,35),(0x2a64d0bd755e2e1865c2,18,57),(0x235fa752b4b915853fe,18,60),(0x1a568897c1eee5312eba,19,60),(0x24e0590fd170486d1904,22,57),(0x2637c344436c75af0a66,23,57),(0x1291cdc767a69069ab5e,25,51),(0x5a95263f684587fd05e,25,64),(0x10192c8ce515aec82716,26,57),(0x4f10d53a96c909eeed86,26,59),(0x3ed4debd2c538ab787c,29,29),(0x12a6aa79b9c221760d84,29,54),(0x27fce4228c9ca54f33b0,29,65),(0x241b9f1f5b4660b2c88e,31,45),(0x2f9bf0d92b472f2f07f6,31,57),(0xbe4d5aaf3b478a8c29e,31,59),(0x7fdd2e2a50f242130ca,32,63),(0x486e356831b31845fce4,33,59),(0x127fd58a649437457302,34,43),(0x396f4df108dae044e39a,35,53),(0x2a0b9a30f7dbe49bc3c,38,67),(0x2037d628d809b7bab90f,39,48),(0x1026a32a4f535227378,40,57),(0x52ca8d34ca254807050,42,45),(0x478de78c9a0cf7f5337,42,57),(0x2bb7b123372d4827dd,43,43),(0xbb8da6db7f9c396ea2,43,44),(0x4ab3235c0b77e0c5986,43,57),(0xab018d50a4b7b8c7340,43,58),(0xd76269c6b5640be74f2,43,59),(0x8314c2c3ed71b084f9d,43,63),(0x507e23c022866c19174,43,67),(0xaf6de530abc88c9fc1b5,44,44),(0x38e5af3823025d04f190,44,65),(0x146a9678a896f36c8787,45,50),(0x47ec09353191728b763d,48,48),(0x18f8c7a3be1a49dda6e6,49,50),(0x8ec50645a988eb07473,50,55),(0xb882455b6b92e41762a4,51,51),(0x3e178ba930df10450a38,51,60),(0x196eb274258d9338b6cb,51,62),(0x4edeed6613a75d479b5b,52,60),(0x942e5198320a5e40d183,53,55),(0xc3992e3c1e7be19fad1,53,57),(0x1bfe93f82d20be290038,54,58),(0x4191b9b82f18a18d534b,54,65),(0x5afb735d625f1a1f902,55,64),(0x1570a54e2c37b0f2bd17,58,61),(0x1f88610e9bd22dee309c,58,63),(0x28366bcf351bb8537d19,59,59),(0x54597ebff77f726487e8,59,60),(0x17ce608f581c618829ed,62,63),(0x1a24f27cc261c7d90b36,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3092

namespace W113Vega13.C08.N3094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23f62,0x110101020011,[.raw 2 0x35ddff5 27 0x53f143b0533052d012b1e2402210420041e121d14013c17014402]⟩,⟨2,0x20487,0x120101010011,[.raw 2 0x37dddf5 31 0x53f143b0533052d012b1e2402210420041e121d14013c17013a0139013506]⟩,⟨2,13800,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x20843,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,4308,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,11640,0x121101011001,[.raw 2 0x375dd7d 19 0x5400a3905300221041d021802120a0f014302]⟩,⟨2,238,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,52640,0x1001010121100,[.raw 2 0x1f7775f 27 0x14402053f143b0533052d012b1e2402210420041e121d14013c17]⟩,⟨2,23174,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,59819,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104014402]⟩,⟨2,0x1a1ba,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,11283,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x25058,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,65934,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,8885,0x1001010111012,[.raw 2 0x1f77577 12 0x140013c0139022208013602]⟩,⟨2,76986,0x1001010111200,[.raw 2 0x1f7757f 8 0x144020136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3094.length) := [(4434,0,0),(7978,0,1),(9378,0,2),(8995,0,3),(8142,0,4),(7803,0,5),(8354,0,6),(10115,0,7),(8830,0,8),(9539,0,9),(8648,0,10),(8921,0,11),(8557,0,12),(5377,1,1),(9228,1,2),(8717,1,3),(7956,1,4),(9777,1,5),(8550,1,6),(8215,1,7),(9498,1,8),(8245,1,9),(9034,1,10),(9585,1,11),(8397,1,12),(0x7cd0a,1,58),(3839,2,2),(8717,2,3),(9416,2,4),(9045,2,5),(6892,2,6),(10163,2,7),(8586,2,8),(8921,2,9),(8638,2,10),(9001,2,11),(7827,2,12),(4353,3,3),(9025,3,4),(8708,3,5),(8751,3,6),(8718,3,7),(8733,3,8),(8708,3,9),(8711,3,10),(8736,3,11),(8722,3,12),(0x2b1af,3,43),(0x9645d,3,48),(0x163181,3,59),(0xbbade,3,62),(0x2a716,3,64),(4162,4,4),(8573,4,5),(9860,4,6),(8401,4,7),(9018,4,8),(8697,4,9),(8600,4,10),(8961,4,11),(9645,4,12),(4919,5,5),(9035,5,6),(8110,5,7),(9637,5,8),(7736,5,9),(8233,5,10),(10072,5,11),(9348,5,12),(4130,6,6),(9389,6,7),(9324,6,8),(7959,6,9),(9392,6,10),(8331,6,11),(8345,6,12),(4069,7,7),(7373,7,8),(10066,7,9),(8333,7,10),(8246,7,11),(9234,7,12),(4091,8,8),(8629,8,9),(9206,8,10),(8251,8,11),(8987,8,12),(4779,9,9),(8705,9,10),(8588,9,11),(8042,9,12),(5014,10,10),(7691,10,11),(7969,10,12),(4957,11,11),(9610,11,12),(4676,12,12),(920,14,64),(0x2cc63,16,57),(0x28013,17,64),(73989,18,57),(55006,19,57),(0x48344,24,57),(0x1d49a,25,51),(81424,25,59),(49816,26,57),(0x49f20,26,59),(0x1f6bc,29,31),(0x4ce9a,29,36),(0x2583b,29,39),(7906,29,43),(0x59bca,29,48),(0x1e1af,29,67),(58209,30,57),(0xa1ba0,31,57),(0xccf74,33,59),(43078,34,43),(0x1bc2b1,34,57),(0x684e8,35,49),(0xb96c0,35,59),(0xefe4b,35,64),(0x4f81d,36,44),(0x183166,36,48),(0x12c309,36,57),(0xfe76e,36,58),(603,43,43),(38685,43,51),(53271,43,58),(24289,43,59),(15822,43,60),(58075,43,63),(0x5ce72,44,44),(0xb473e,44,63),(0x37a42,45,54),(0x377b5,45,59),(0x5bdce,46,47),(0x14db2b,46,67),(0xf1630,48,48),(0x34e59,48,60),(0x55511,48,63),(0x178a4f,50,57),(0x78484,50,58),(0x2b7f9,50,59),(0xa7a93,50,60),(0x62752,51,57),(0x887b8,51,59),(35763,51,60),(0x11e22c,51,61),(0x3b388,51,62),(0x2ab6a,51,63),(0xab66d,52,59),(0x111449,53,60),(18775,53,62),(0x4efb1,54,64),(0x13ad07,54,67),(0x396b5,58,64),(0x81d4f,59,59),(0x7ab49,59,60),(0xba2d5,59,64),(0x4a7d8,60,61),(0x25b90,61,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(374,![7,-1,40,0,-19,-4,36,-38,-16,13,-4,-6,20]),(780,![15,-5,15,0,0,8,-21,16,-16,11,-40,34,19]),(774,![22,14,-22,0,18,27,-12,-18,-40,11,5,-20,2]),(903,![6,40,24,0,-29,0,-23,7,0,19,13,1,-30]),(623,![28,-35,5,0,3,-40,-3,23,-15,27,5,-25,-13])]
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
theorem conclusion : AffineWireTree.Solves t3094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3094

namespace W113Vega13.C08.N3095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x348dc03ed9a31e29cb7016,0x112011000001,[.raw 2 0x35f5ffd 10 0x1300201420140012d06]⟩,⟨2,0x30a6608daae2335559385c,0x111021000001,[.raw 2 0x357dffd 10 0x13002013c0133012706]⟩,⟨2,0xdbecbb1b4f70e78facad38,0x110211000011,[.raw 2 0x35f5ff5 33 0x2ac4419417d386430322f062b01280a1f3c193c183c1002c51701420140013906]⟩,⟨2,0x12f19010ccd08e37a30fc2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xb117dbb3f30a031e6b3f9c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1420140013906012f02]⟩,⟨2,0x26634dc8396b43979240ae,0x1001200110100,[.raw 2 0x1f7f5df 35 0x1420202ac4403db4003db3b02ac3901963001962c062b012802c527461f7818058a17]⟩,⟨2,0x20bd26241cfff8d4938fa2,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0xde3aec115e5c816cb85668,0x210101000011,[.raw 2 0x3dddff5 14 0x14402014001390137013301300a]⟩,⟨2,0x91dd76d7fa8662662de8be,0x121001010011,[.raw 2 0x377ddf5 23 0x13a0273392d360128018c240a1808172414080f01cd11]⟩,⟨2,0x267c77a5d1e544e02a2fe6,0x110201010001,[.raw 2 0x35fddfd 20 0x1944012b012619070144014001370235012d020b]⟩,⟨2,0x5fc9cabf4e7362cae7320c,0x110101011002,[.raw 2 0x35ddd7f 15 0x194419401939012b0126190b013202]⟩,⟨2,0x2eb27a6b31409a9ac739fa,0x110101020001,[.raw 2 0x35ddffd 15 0x1944012b0126190701400139013706]⟩,⟨2,0x25011c4182dc4cdc2fc3d8,0x2110011000011,[.raw 2 0x35f5ff5 10 0x13b0201420140013906]⟩,⟨2,0x837c1fcef1bcf3c5bb494,0x1010012000011,[.raw 2 0x1df7ff5 14 0x144013c01390601380134012c06]⟩,⟨2,0x685ea32cbed2afa0028a5a,0x100102111100,[.raw 2 0x37df55f 6 0x13e02012e02]⟩,⟨2,0x184afae44fabd4029c36,0x1101201010001,[.raw 2 0x177ddfd 18 0x14401420140013c0139013301300e012702]⟩,⟨2,0x11602054be4369d8fdaf9e2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1a58a68a5bd10a30ea0974,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0xa67a9eada1040a6f6a90a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3da7d6beadb096724e584a,0x100101111200,[.raw 2 0x37dd57f 6 0x13e02013102]⟩,⟨2,0x6b3ee5a13fdeff0a63ab6a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0x2f644ac553a555ecb18508,0x1001010100112,[.raw 2 0x1f777d7 15 0x13202194419401939012b0126190b]⟩,⟨2,0x26634dc8396b43979240ae,0x1001010120110,[.raw 2 0x1f777d7 15 0x13702194419401939012b0126190b]⟩,⟨2,0x164591281384656a439d20,0x1001010121110,[.raw 2 0x1f77757 15 0x14001390137061944012b01261907]⟩,⟨2,0x21df433d214b32899d4da2,0x1001010110102,[.raw 2 0x1f775df 15 0x1932012b0126190701440140013906]⟩,⟨2,0x3daa3d3a760217020c8b4,0x1001010110120,[.raw 2 0x1f775df 10 0x1370201440140013906]⟩,⟨2,0x23854a85036128b9600d6a,0x1001010111102,[.raw 2 0x1f7755f 33 0x3a93903a93503a9303a2b0c2a2426781f05bc1a7816781201aa1110ff17014402]⟩,⟨2,0x16e13a016cc4f8d481ad8,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x9172c1d4499f6c084a34de,0x110101200100,[.raw 2 0x35ddfdf 16 0x1430136012c060140013c0139022208]⟩,⟨2,0x83d32f6e5822e3af70436c,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x144013c01390134012c0a0127020b04]⟩,⟨2,0xbfedfa9b2848d34eb5578,0x110110200100,[.raw 2 0x35d7fdf 23 0x14102220401440340013f013c02390134012d02230211]⟩,⟨2,0x39eaf4fd39829d0172cec,0x10210101110,[.raw 2 0x3df7757 18 0x12702014401420140013c0139013301300e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3095.length) := [(0x28e394d96e23ad4b460aa,3,40),(0x3618943e2c2671741082be,3,41),(0xf89e9c95f2c88876a83e8,13,14),(0x52d1c2cfc45442efafb8b8,13,26),(0x2547c49bfd6434d385aa,13,43),(0xde5a12eb684ad8d9e32460,14,14),(0x3eda5ef29c4e9c7e8abb30,14,16),(0x1baab9479191ceb708f99c,14,26),(0x14e76cd73929bfa7402d50,14,43),(0x646ab9a6b3a194f3345244,14,59),(0x2524a12e26958dae4ec52,15,43),(0xf0dd1a8a7775a470cef390,15,57),(0xdbbfc83030bd16f05fcefc,16,16),(0x2daa043dedd53e3c04a8ec,16,26),(0x6e0656890bf9c1a21ca6c,16,31),(0x11a1ed2ced9bd7a4f11c16,16,43),(0xcea09e2d6a04946db317a2,16,51),(0x1f0148feac028c811f295fc,17,17),(0xbcd1de738991559074ace,17,43),(0x1945954199f7b0185b9124,18,43),(0x7ae57101795377393ef80a,19,60),(0x42e9bb4383a90ffa5526b8,20,30),(0xd103666748f9f0a7a23dde,20,57),(0x660c3e67814443c9ab49d4,20,65),(0x9f551915d99520e4f4904,21,43),(0x9725445addae68ff2ce57a,23,44),(0x16305611b255114009bebf8,24,24),(0x269352b590b06868640540,24,32),(0xc7ae84f8cf1a948719cdd8,24,67),(0x85dee503454d9e006bb894,25,25),(0x6c9dfad998b3d747fe5318,25,29),(0x277f742d2022e7f217f2a4,26,26),(0x1b85f0e8ca18e5f6bc480d4,26,67),(0x233c92817abdc0d5441c08,27,32),(0x1eaa4d57a1d0cf2248bbdea,29,65),(0x1eaa4d57a1d0cf2248bbdea,31,57),(0x4d74aaa56a81105dd9d94,32,43),(0x528325200af0e46f338b4,32,61),(0x11869696fd2f255ead7548,33,43),(0x13d39a26483d2f0d0f03354,33,59),(0x1dfe2691e8553f6ff806900,33,68),(0x6a116c95669de088ee6610,38,57),(0x99cb3ae664eb63530c4ee,38,61),(0x2ce825297128eee3a6287f,38,67),(0xc8563d125827aefde4d686,38,68),(0x46c6f25f947e9bcd8e593,40,43),(0xb17dd1ced8ed5e6c91364,40,44),(0x1b1be67cee1270e18e78ed,40,64),(0x1472c18b008a26ac7ffbcb,41,44),(0x7001711b409ce56d6693b9,41,48),(0x110826495d02811b54f3a6,41,60),(0x5225870dca1feab480253d,41,64),(0x5325b91412ec0aeee020cf,42,57),(0x10927926794302184c27d2,42,58),(0x95b6f091ed81acca17a146,42,67),(0x348d2a062298f055366823,42,68),(0x3282f468d979b94fec4839,43,57),(0x15104dd99c8e9efb479ccd,43,59),(0x534b95ce512efeeafcb2de,43,67),(0x19ba2ad18f8c219351f0b76,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3095

namespace W113Vega13.C08.N3096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x902d0e1f4035b542a0232,0x110101020001,[.raw 2 0x35ddffd 41 0x2934201af4102933f01c83901af3601c8331930122b0328322401be1d1e10058a1901400139013706]⟩,⟨2,0x2b30399d33f3cd212afbd52,0x2110010001111,[.raw 2 0x35f7f55 10 0x1420133013106013f02]⟩,⟨2,0x28e5dc86dc04fd4aa7acf84,0x110201010001,[.raw 2 0x35fddfd 39 0x2934201af4102933f01c83901af3601c8331930122b0328322401be1d1e10058a190135020104]⟩,⟨2,0x78363795c145c9118810474,0x120101010001,[.raw 2 0x37dddfd 41 0x2934201af4102933f01c83901af3601c8331930122b0328322401be1d1e10058a19013a0135012d06]⟩,⟨2,0x509b62db1effaf6c91ebd5c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x23b933ece1784744fed610,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x17756b96c7fe0dbebeef076,0x110012001111,[.raw 2 0x35f7f55 10 0x142013e013106013f02]⟩,⟨2,0x10c119e6f422fd0384557bc,0x110012000111,[.raw 2 0x35f7fd5 14 0x14201370136060140013f013906]⟩,⟨2,0x2002e13fd74d76b299fb16e,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x55d944ae27e72c89164d664,0x121001010011,[.raw 2 0x377ddf5 23 0x13a0273392d360128018c240a1808172414080f01cd11]⟩,⟨2,0xf9f08862cf46ff74401694,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x504e3f663b19bdf5049560,0x1011010000211,[.raw 2 0x1d77ff5 6 0x13102013e02]⟩,⟨2,0x56897f682917a7c38ccb778,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1e7516214575e4dc2e957ca,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12e02013e02]⟩,⟨2,0x1ce570e7555d11e37fb3e8a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1fba36439b0905291584432,0x210011001011,[.raw 2 0x3df5f75 10 0x14202013d013a013306]⟩,⟨2,0x2ec4cfca29005dc66607332,0x110101001102,[.raw 2 0x35ddf5f 12 0x1400139013606013c022204]⟩,⟨2,0x13fb35012076df9f0b34e70,0x110101000201,[.raw 2 0x35ddffd 10 0x1360201400139013706]⟩,⟨2,0x2fef052510096031b7507f2,0x1000120111100,[.raw 2 0x1fdf55f 29 0x193e193c19390533052d012b3c24021f021918180810020f5a19012f02]⟩,⟨2,0x115d010d9cd68d40d08dec6,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x342fb98f6767188d10ee76,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x33ef5bfdd0c2f7d7ca64a28,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x142013f013402010801330130012706]⟩,⟨2,0xfa750417ba62362e93cd46,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13c0201330130012706]⟩,⟨2,0x329a8b705715fe77f7a70a,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133013006012702]⟩,⟨2,0x17756c57dc408d296e7fb4c,0x1001010100112,[.raw 2 0x1f777d7 30 0x132027d424b41029340643f02f7394b366433072b022832245a1d02ac17]⟩,⟨2,0x487f28f1f12414094f63ec,0x1001010101102,[.raw 2 0x1f7775f 29 0x1420135013406053f143b012b1e2402210620021e101d02101e013c15]⟩,⟨2,0xa6ce386b8b2005148d5760,0x1001010101112,[.raw 2 0x1f77757 41 0x140013901320602934201af4102933f01c83901af3601c8331930122b0328322401be1d1e10058a19]⟩,⟨2,0x137c4c8875560e7f00e52dc,0x1001010121110,[.raw 2 0x1f77757 41 0x140013901370602934201af4102933f01c83901af3601c8331930122b0328322401be1d1e10058a19]⟩,⟨2,0xcd1bc8d88b837b6bc12f0c,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x2d9e7ab23694d3eff86a948,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013b0134012c06]⟩,⟨2,0x329ff643c1c37b530cdbf6c,0x100102111100,[.raw 2 0x37df55f 6 0x13e02012e02]⟩,⟨2,0x62bbee594329d2fbeb40c8,0x1020010101100,[.raw 2 0x1ff775f 26 0x13902012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0xaf9eb768c63385ccd9c802,0x1010020101100,[.raw 2 0x1dff75f 19 0x13902194219413240193d1937012b0129320f]⟩,⟨2,0x178021de37ebf096e1fa72,0x1010010201100,[.raw 2 0x1df7f5f 23 0x139027d3201962c062b012a3c1e3c1d0a1a3c1302ac11]⟩,⟨2,0x14abe97e838fe2e885c9cb6,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x13c02220401410140013906]⟩,⟨2,0x1063e881abe005708c5320c,0x1001010200101,[.raw 2 0x1f77fdd 31 0x142013d01340619420540193f1e2d192c012b0c200c1d02190c1028013717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3096.length) := [(0x31b079c9e063de48578da3a,1,42),(0xa319914529d6b6f8fea694,13,43),(0xcb481de9f0de36d6b295ec,13,50),(0xf44e908d8fbe4166967ad94,13,64),(0x31d3003518c1ec66a014afc,14,14),(0xb63f044165e4136f5ac83cc,14,50),(0x10476c30ace40440b729eb64,14,59),(0x1324fd2d8f4032d7e100b4,15,43),(0x6d8ad29ee425ab0e1873d9e,16,45),(0x1380624b17308ad38d202f32,16,51),(0x10fff43582228ca1e851f5e0,16,57),(0xe9dcbb9f076def19a1d8f4,17,19),(0x1f4eeba11c2671a04b2c5a2a,17,51),(0x62e8b16f2f2fb14e2967590,18,44),(0x1a060b41ea54d71634386da,18,63),(0x5e1a940ce23e9b8c96b0100,19,60),(0x854294f7c8565d1d265bc8e,20,57),(0x741e1dca47258ea779cdc44,20,61),(0xb5fdfa738470aea2fc7bd76,20,65),(0x3926e48f922b767d788b9a4,22,57),(0x5ad5d8f1e3bb18e1e356c02,22,66),(0x26ff37dba90e2aa3f630dda,24,44),(0x64e399112cd2ffd20a22528,25,52),(0xcb123454441443ca7aae2c6,25,63),(0x1a1b0d61f62b5cfad9d2dd8,26,50),(0x3bac513ce278f8955ea95e8,29,29),(0x1c1abb026426529e129fb24,29,30),(0x5477564443e9170ab9003d4,29,31),(0x579379c70946c1755480a00,29,65),(0xf6203b4098b3735e40371b8,31,45),(0xf70d950c93cdeee3fbad170,32,54),(0xa20aa756a4b512d1eea55a0,32,61),(0x46d429473064a805892ef98,33,65),(0x63c40e11a027c142bf72704,33,66),(0x88343fb916acaba8e9d00a,35,40),(0x6551a423cebc3bce7c9de,38,43),(0x1ae3c397825461ec707fef6,38,61),(0x48093799bf80a477a59ad57,38,66),(0xc034975c05ab663eeca368,39,65),(0xe3d3d36cbb8b2b1a24dc8,40,43),(0xdd4f13cde42186dddd7d36,40,66),(0x13f7197ae106ceeb9fd0aa,41,43),(0xb396d96933fdb8c4d2a08c,41,66),(0x19bcd083da5f9a6cddd7f25,42,45),(0x27bb210d3cb3f089124776,42,58),(0x1bfa700143b363f7295ac0,42,66),(0x129c96cf91d4a2bb6946ab,43,43),(0x1bac7065afd32b2f2cfed29,43,44),(0x10b6c15837a033cad9b925e,43,48),(0x2d22c55dff42f9eb6c7da35,43,51),(0x2af285dce4fb15e03650537,43,57),(0x2a00f44e7102f6fc97adc84,43,59),(0x34517dd560b068e5c5e71a,43,63),(0x10c01ff32246a685a8eea1ad,44,44),(0x1e6160e92b5f2553dc2537f9,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3096

namespace W113Vega13.C08.N3098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xdd306a21085014f1f84c4a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xb8a764e16bf617551a7dcc8,0x110201010011,[.raw 2 0x35fddf5 22 0x1964101963b062b01290a213c20781d02c50f013502]⟩,⟨2,0x404a234dfa919a5055b1068,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xd535591ae68ff2d21df028,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x583ce8402b800643753dc70,0x120101010011,[.raw 2 0x37dddf5 26 0x1964101963b062b01290a213c20781d02c50f013a0139013506]⟩,⟨2,0xa8c87be90e331a0726dbbc8,0x111021000011,[.raw 2 0x357dff5 11 0x12f021941012b01261907]⟩,⟨2,0x9d3a9da9e9aa25d73a1b450,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x70c6181e9e510e77a22e1f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xd9b667211f7a5044caad40,0x121001010011,[.raw 2 0x377ddf5 26 0x13a0264410293397d36042b0528042602ac240a186414048d13]⟩,⟨2,0x31888338d46210a53f31e10,0x100102111100,[.raw 2 0x37df55f 6 0x13e02012e02]⟩,⟨2,0x2d68a352f73413e01681350,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0xceddb46006c68176fd25830,0x1001010100102,[.raw 2 0x1f777df 35 0x1410134013006194101963b01962d01962c062b012801fa244621781d04a60303c215]⟩,⟨2,0x36ab44d08b54a73f3782f88,0x1001010101102,[.raw 2 0x1f7775f 28 0x1410134013002030801964101963b062b01290a213c20781d02c50f]⟩,⟨2,0x4647cb5e69cee921965e178,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5f981c1c5044a4bafb702b8,0x100101111200,[.raw 2 0x37dd57f 6 0x13e02013102]⟩,⟨2,0x303f8960bb2f687a1983ca8,0x1000120101110,[.raw 2 0x1fdf757 11 0x14102192f012b01261907]⟩,⟨2,0x4168894b1dfa278a0052e48,0x1001210100100,[.raw 2 0x1f777df 31 0x13d02194101963b01962d01962c062b012801fa244621781d04a60303c215]⟩,⟨2,0x2e81251e6c96d806ed13930,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x79c0889cd02325f6b1f048,0x1001010200101,[.raw 2 0x1f77fdd 38 0x141013401300603904103903b06d22d06d22c102b0128142101aa2002d41d1419141006eb17]⟩,⟨2,0x23c432c0446f48b303d2ae0,0x1001010110012,[.raw 2 0x1f775f7 10 0x13c0222040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3098.length) := [(0x617c2003b4c23b28fcdb7f8,3,40),(0x456b3919113d4dc85c55848,3,41),(0x38a5abe1ad6a0a0d4727420,13,59),(0x5f62011c503cfb2d8d70a90,14,14),(0x2b0ef659b74d5b0e7414a318,14,59),(0x134bd975ee7a77dea3fb19c,15,43),(0x1684c884fa41e5b23c33c220,15,65),(0xdb193308e1d6f5a68568e6,16,43),(0x44c6feba46217dc1ebacce0,16,45),(0x1e0c138b63a365c57d05c8c8,17,51),(0xc8cc3a661205abf6472c2b8,17,64),(0x205418d55ec140d56c899e0,18,35),(0x49491cc7837b783bc0aa020,18,55),(0x10220089dda58eea0e50fef8,18,58),(0x33ff367377b59d01fa7eb00,18,60),(0xeba12e0884141c82fb85470,19,60),(0xcdafb8fa4cd914d020024c,20,43),(0x701141fcb56cac1d9da8a40,20,48),(0x1406c4b162107912b8964960,20,64),(0xbdd7b8a0559a86b4e6b738,21,48),(0x9d2306a616ad783603bec70,21,64),(0x4dc3b64eb6463ba8ed27be8,22,50),(0x155b062dcec77c8dab9c0028,22,57),(0xd400301fe950b3b86d0fb80,22,64),(0x346f24a396dbfc3b01448240,22,65),(0x3ca74a0c5ece9d9f53c54c,24,43),(0x9a019d2dff0efc46e0b2ff0,24,64),(0x1477e2881251fa94ed0523f0,25,52),(0x11d69c690103de6d1e9d4a70,26,48),(0xb3bcbaaed0d738f9095cb8,26,59),(0x68de7adf302d9de24692d40,27,48),(0x73d50cc8aa6eb8448a34aa8,28,48),(0x821d205a6ea52e2d5efa0e0,29,29),(0x111976e19d1ab0af789a8c20,29,30),(0x3508bd83c2e4756d19daaf8,29,39),(0xfd47c4fdb085561b2c7b94,29,43),(0x2994a7f3b42d2d09bb559920,29,48),(0x690a7a3c2adfefbefcf6038,30,54),(0x170fb9d8228fad31dd5d30,31,45),(0x6155288930c303115663d50,32,54),(0xa12ba0a277ae6b6899d32e0,32,64),(0x9d959f1e77414741e4e9e0,32,65),(0xfc7feab920aecd1c153680,33,54),(0x69906454fcf06a323c1c100,33,57),(0x20ff269dc2a7859b78b5a418,33,59),(0x8ae9d285364717e062c2a70,33,65),(0x48dc370c23ab4394a8fa8e,36,43),(0x7c02c0b0dc23667d79e38e4,38,48),(0x495057221f3b85e6af4f4c8,38,64),(0xc12d390962c9292d38bc7c8,38,65),(0x15088e5dcd5bff1f49e47c9,39,43),(0x439f665bf0171904d91471,40,43),(0x423d6135ecfc79e9de138fc,40,44),(0x2b2314fcb1fe123f3ea8c24,40,58),(0x258990ecb7fd594f7f05e,41,43),(0x91ff1ee192fdabaa0341e8,41,48),(0x40a7f0131cb0d1e15233914,41,65),(0x14fea56b166f1c55fa191fc,42,57),(0x4a41953e3bc92b39e850f94,42,64),(0x2699c13e443a8611bd36180,42,65),(0x12788f68dbe8b6b919117d,43,43),(0x5e34cd1d657c53c99046435,43,59),(0x1722d788d83deb3b493c369,43,63),(0x45a7fe988c7ed1b26b5de29,43,64),(0x43994edc16a3acb471fedd70,44,63),(0xa4ada6405861f875a04ea0,50,50),(0x231a81aebecf61a1a93fd1a0,51,51),(0x715871a0811f3fda270c48c,51,59),(0x14a9d86bb9db2959f0fdabb4,52,52),(0x5338dcb7a0f985359fcd7ac,55,61),(0x7c6de8687c7c33d3e3289a0,59,59),(0x198884bffd3466485c28b568,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3098

namespace W113Vega13.C08.N3099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1857a7a105c311c21e,0x110101020001,[.raw 2 0x35ddffd 10 0x1410224040137020304]⟩,⟨2,0x23acb173663e26b694,0x110101021001,[.raw 2 0x35ddf7d 10 0x1410224020306013702]⟩,⟨2,0x9efcfad8b7efadea7a,0x120101010001,[.raw 2 0x37dddfd 12 0x141022404013a0135012d06]⟩,⟨2,0x1110ced6a5c90e6674,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x6b24dd9beff78202fe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x4b909cbe7e4c253eaa,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0136012d06012c02]⟩,⟨2,0x317a1c21a32a2e6886,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x20dd76d9c45c4ae02,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013c0136012d06]⟩,⟨2,0x4032dcc98fe2ca2506,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x130ecd6531961439b0,0x1121001010001,[.raw 2 0x177ddfd 8 0x141020c04012702]⟩,⟨2,0x23bc9b588a6c992ff2,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x25d741368838927ece,0x1001010120110,[.raw 2 0x1f777d7 10 0x1370201410224020306]⟩,⟨2,0x101b07f14a5f3026e,0x101101210011,[.raw 2 0x375ddf5 23 0x7d3201962c062b012a3c1e3c1d0a1a3c1302ac11013902]⟩,⟨2,0x337c5461344ee18628,0x20110101110,[.raw 2 0x3fd7757 8 0x127020141020c04]⟩,⟨2,0x2984267407ea9872c6,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x46b80ed1e37335038e,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x2cbd2c57740da4640c,0x1001010110012,[.raw 2 0x1f775f7 10 0x13c0222040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3099.length) := [(0x3753aae1fa7b618310,1,49),(0x143a018dfd9d75e3b28,3,14),(0x13eb4754b0e9360e68,3,16),(0x375b1222aa79f6c800,3,40),(0x75f23c40e6cbd6fd2,3,42),(0x48c85b7145d6fd6e8a,3,43),(0xbcf53d8500a84ad7ce,3,48),(0x6c79f816f82f5e3018,14,50),(0xc570d83c858a8f4d36,14,59),(0x104057912978560574,14,60),(0x4da9ef1861f4a086c4,17,54),(0x154efeeb191d326b678,17,59),(0x10340c6506b7f6130a,17,61),(0x14d7d87b7ac9e4687b8,18,57),(0xf05862531da9976164,18,64),(0x96983f1c769e9baec0,25,59),(0xaa68b881e10f1df978,26,59),(0x1a0f46039d168552d8,29,31),(0xdf879b46aa4f04b080,29,36),(0x6576b29b1a5dc05084,29,48),(0x7dafdd4e7ef80a5908,31,45),(0x2be45448166f65fe28,31,59),(0xc4a7d3291c97d22a4,31,64),(0x3d9db4071250f72ec2,34,43),(0x4a1224c466dbd54e18,34,48),(0x1bae0d243442978963a,34,57),(0xc5cbaf7ddda8a6064,35,43),(0x38d0808dca09081be66,35,53),(0x1303ded3fadfe44afd2,36,44),(0xbdaebb3e54eeb1890c,36,56),(0xef6084f4c4c681577,38,59),(0x1b7fec605aadecea69b,39,48),(0x47c6a957d8125c11c1e,39,64),(0x139ab61239f020d32,43,43),(0x4b16185eee2ba9d98f,43,44),(0x7a6095f347d1ba1d5,43,51),(0x17ed989dd930a345cc,43,57),(0x587d784c6b1600da3e,43,59),(0x27e3fa2bc8d5db0c84,43,63),(0x2c8e7283da6b5befdb,43,65),(0x4e4924ff39db13703da,44,44),(0x106a0c3a1a99ab2f740,44,48),(0xc218623f30a655c7a3,44,51),(0x1902e835b9d4a09ea85,44,53),(0x16a4553560c6da4190f,44,61),(0x23f1348afc41b74b595,44,63),(0x1a04ce0c62101aec7e,45,48),(0x1aa4402c8d94e66340a,45,61),(0xc10ec9544c4a628043,47,47),(0x1107d87b049ba6b6c1c,47,48),(0x1353c8fdb3b42dc2539,48,59),(0x147371f8f8829725058,49,60),(0x178879ae32239ddb03c,50,51),(0x7e55691bb1cfd05140,50,52),(0x17ff8ed24325d4bd578,50,57),(0x82013295549ec1499d,50,60),(0x23be32bc1682d0a2b2c,51,51),(0x1caa8a908ca350562db,51,60),(0x679100e05378dbfaa1,51,62),(0x1bfe56e92de04c5dbbf,52,60),(0xc57e46a2a9fe827cf3,53,55),(0x551e1dbb81ef8ec16,53,62),(0xdc3286ab1233dc19bf,54,56),(0xbef26b9e2bb0ebc796,54,57),(0x2d3cb37d3976febef8e,54,64),(0xf52da95b9f77dcac6e,54,65),(0x1c7af22781f48802558,55,61),(0x149da949eea129cdc68,57,57),(0x3f9cb7e6a60dde74bf,58,61),(0x6c98cecb6aae200a40,59,59),(0x4e9442b8ed6993c765,59,60),(0x1c129a6326dabae880e,59,62),(0x102797b83d582a6f229,60,61),(0x56d64c617b9b1a0413,62,63),(0x641796c27a592f3859,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3099

namespace W113Vega13.C08.N3101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x75e61121c47d762de46,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x6cf71c7e3ebab5fd1db4,0x210010000111,[.raw 2 0x3df7fd5 10 0x13d020133012e012c06]⟩,⟨2,0x216cf53b9ad20fbc224a,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x55b09966b13fce7edae,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12e021e3c193a012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x6e00c9e1b38cbd53a47c,0x120101010011,[.raw 2 0x37dddf5 31 0x193b0533052d012b322402210820021e181d02191e015017013a0139013506]⟩,⟨2,0xd003a9c55b1e8fa4532,0x1000120111100,[.raw 2 0x1fdf55f 26 0x373932383733022b6e240221021f18192e18020f01aa15012f02]⟩,⟨2,0x291a71459314aee1970e,0x120100111100,[.raw 2 0x37df55f 23 0x1e3c193a012b0c20021d021a0a180a10020f3c13012e02]⟩,⟨2,0x2a2be2b7298156225a1a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1e5a9f89783cb03fe3b2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x19d6eec13cfce3e9cb00,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,0x5c814c3a36c073a4dc,0x111021000001,[.raw 2 0x357dffd 25 0x1300219381933192d012b322402210c191618021064015015]⟩,⟨2,0x1af1317e4d8349b87ba0,0x110010000112,[.raw 2 0x35f7fd7 14 0x13d020134012e012c022402030a]⟩,⟨2,0x5f8d2610545f7c02fdc,0x110010001112,[.raw 2 0x35f7f57 14 0x13d0203040134012e012c022408]⟩,⟨2,0x14177d3ffc80c2890152,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x15cd816ed42933975154,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x3f796258c6441dd1ac18,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x414a5e4d1f2852bab0a,0x121001010011,[.raw 2 0x377ddf5 23 0x13a0273392d360128018c240a1808172414080f01cd11]⟩,⟨2,0xab250afd3fa9fdf1df0,0x110201010011,[.raw 2 0x35fddf5 27 0x193b0533052d012b322402210820021e181d02191e015017013502]⟩,⟨2,0x1f5674c2787b162491d4,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x253e0cf5870bb800d060,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013b0134012c06]⟩,⟨2,0x35be65350d12a07a28,0x1021011010001,[.raw 2 0x1f75dfd 13 0x192e012b01261907013c020104]⟩,⟨2,0x3479b91bebb9fd0773a,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013c02]⟩,⟨2,0x53fcab4c2f27775a18e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe51a2eb8a1f3df63bbc,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3101.length) := [(0x1905aa8ae97c665bff6d8,1,14),(0x1e0c1c8cd41911278e28,3,13),(0x1aab46bee9842d81cc28,3,14),(0x26cb31e3acc312d85d40,3,18),(0x2761855aa87eaa1248d4,3,22),(0x2b79565d373be19c6542,3,40),(0x729a42acbabad6716590,13,61),(0x28bfe6db5d9b3bb890b4,14,59),(0x954740c31889bb7c0f4,14,61),(0x12bf484fce534f530d056,17,44),(0x8a7cfbfe4be80f611f12,17,51),(0x3b30e12989deea130cf8,17,59),(0xd7c98dbf74ec6c92b0a,18,45),(0x184c59816c9e09746b40,18,57),(0xb80631aec6d901c5a022,18,59),(0x7125b3638ba74d7fbaa,20,43),(0x1cbf3818976510e1411c,20,57),(0x23d9fcb18d9da033d034,21,44),(0x1d2c9663b5385ee326b6,21,46),(0x969b3230058118234474,22,45),(0x47186188754dea281c06,22,57),(0x351f128e170bb8d65c3e,22,59),(0x24bdf6eef145c91ae6a4,23,57),(0x167bb0d20893a3b03aa2,23,60),(0xf309e7116add8b8f038,24,24),(0x645a857fec51c57fb5e,24,43),(0x2d910582f2e335ae05ae,24,55),(0x27773684c572431e328,25,29),(0x88877150f233a74ad3f6,25,46),(0x469d7ecd640f1b9c207a,25,48),(0x378d9e8cffec5d08af18,25,53),(0x2433c4186dd6b430296,25,60),(0x76a6e5b8934514da9be,26,61),(0x5a81c2c703a675953532,28,44),(0x4c909808f391f945bd0,29,43),(0x153bef9a8613478da980,29,48),(0x7aa1f63b7b979db66f8,29,54),(0x44acb91436be51005398,31,46),(0x497a7df9c65a58673004,31,48),(0xfece3e8d4ca579299640,31,57),(0x1a4224ffcaaa8dab2e958,32,36),(0x1e04e135cc6b4fc868e,32,44),(0x12d398c961e61b223944,32,60),(0x1080a0c65347712daa952,33,59),(0x2454d33e2af119e6c9da,34,43),(0xc26a4561d142b3ce5ae,36,43),(0xc90881652c3768e020c,38,60),(0xf4757b0f0074d64b762b,39,39),(0x11724131271a5c0eaee47,39,48),(0xa61d8ab9d37a50071f06,39,54),(0x3ece77a2e7bbaa10584,41,60),(0x9dec40cfcef3252907c,42,44),(0x56f316ef9867d1fff1a,42,46),(0x15eb6f63a470ff717fa8,42,57),(0x257d6634716be09eeee,43,43),(0x5aa1bc4a91be8d58eef0,43,44),(0x29f000c5edd61bf342,43,45),(0x5093e936621bfe418ef,43,46),(0x207d1175b3db7fd02414,43,57),(0x3b9dc4443d216775edf9,43,59),(0x13912814e8087d53a0eb8,46,48),(0x72e936ba9dd2abcf182c,47,47),(0x116f289617a7bf6d321bf,52,59),(0x3709d0a038e96e9a51bd,53,55),(0x45da829dc7e81dc7a7f,54,56),(0x4aa645bcc1ea98e2563e,56,56),(0xd9d4d850b496a66107fa,56,61),(0xf469ab5691d4e122bda9,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3101

namespace W113Vega13.C08.N3102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8f70afe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x47ee838,0x1000120111100,[.raw 2 0x1fdf55f 26 0x373932383733022b6e240221021f18192e18020f01aa15012f02]⟩,⟨2,0xa7f50d9,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x674ef6a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x3ab57cf,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x489a200,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x7a67eed,0x120101010011,[.raw 2 0x37dddf5 31 0x193b0533052d012b322402210820021e181d02191e015017013a0139013506]⟩,⟨2,0x3e6c2d1,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013b0134012c06]⟩,⟨2,0x363ba2a,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013c02]⟩,⟨2,0xec764d,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b0134012c06012702]⟩,⟨2,0x51e2a82,0x110010200111,[.raw 2 0x35f7fd5 29 0x1c83c4b3b643764327d2f0b2b012a3223321e14100a0e01fa17013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3102.length) := [(0x21ba7,0,0),(0x44575,0,1),(0x43f33,0,2),(0x44104,0,3),(0x43fec,0,4),(0x43de4,0,5),(0x43b73,0,6),(0x445b3,0,7),(0x441c8,0,8),(0x43756,0,9),(0x4437e,0,10),(0x43927,0,11),(0x440a1,0,12),(0x21b29,1,1),(0x44300,1,2),(0x43df1,1,3),(0x43a57,1,4),(0x44377,1,5),(0x4415e,1,6),(0x4398a,1,7),(0x4352f,1,8),(0x43ca9,1,9),(0x43bf9,1,10),(0x4414e,1,11),(0x44a5c,1,12),(0x7c883b3d,1,48),(0x192297a3,1,49),(0x9c1d99b3,1,51),(0x17ccb769,1,54),(0x945aa59,1,56),(0xc3e250fd,1,57),(0x21fe0,2,2),(0x441eb,2,3),(0x44037,2,4),(0x43dee,2,5),(0x43a08,2,6),(0x4423e,2,7),(0x43a64,2,8),(0x43905,2,9),(0x4423d,2,10),(0x43d4c,2,11),(0x4412c,2,12),(0xb8dc913c,2,59),(0x21da3,3,3),(0x43d62,3,4),(0x43e21,3,5),(0x4411b,3,6),(0x43cc9,3,7),(0x4401f,3,8),(0x43e48,3,9),(0x43dfc,3,10),(0x43d7d,3,11),(0x43e1f,3,12),(0x5b993bd,3,43),(0x31bd1fa1,3,44),(0x8d7b092a,3,48),(0x64ec0d22,3,55),(0x2a7fab55,3,56),(0x182e737d,3,58),(0x9e732660,3,59),(0x21b53,4,4),(0x4414c,4,5),(0x44429,4,6),(0x43ad5,4,7),(0x43dfa,4,8),(0x44812,4,9),(0x43c14,4,10),(0x44555,4,11),(0x43f33,4,12),(0x21e6e,5,5),(0x43aad,5,6),(0x4414e,5,7),(0x440bf,5,8),(0x43f8e,5,9),(0x44080,5,10),(0x43e03,5,11),(0x439f6,5,12),(0x220c0,6,6),(0x440fc,6,7),(0x446d1,6,8),(0x43ee5,6,9),(0x43fbd,6,10),(0x43c88,6,11),(0x4365e,6,12),(0x21c9a,7,7),(0x438de,7,8),(0x440c9,7,9),(0x43bf5,7,10),(0x4421c,7,11),(0x443ce,7,12),(0x21f8b,8,8),(0x4478e,8,9),(0x4396c,8,10),(0x44581,8,11),(0x43d94,8,12),(0x21fc8,9,9),(0x43bae,9,10),(0x43b5f,9,11),(0x43bc5,9,12),(0x21f34,10,10),(0x43ecf,10,11),(0x4450f,10,12),(0x21c91,11,11),(0x43c7e,11,12),(0x4f0a2e67,11,60),(0x21c56,12,12),(0x29955663,17,60),(0x68b204,18,43),(0x5a7e3d3,24,60),(0x185e7f0,25,29),(0x585e25f,25,51),(0x6221a9f,25,60),(0x77c442,28,43),(0x4564fc,29,31),(0xae4c8d7,29,35),(0xd668f7,29,45),(0x1c0c3165,29,57),(0x170ffa72,30,60),(0x55411f7,31,60),(0x121eb1f,32,43),(0x108776c3,32,60),(0x8b12b7,35,43),(0x78b93a87,35,46),(0xa470b06,35,53),(0x3fd9feb5,35,59),(0x1a980c56,36,54),(0x174ec458,36,57),(0x4b09f5ab,36,58),(0x107083,40,43),(0x8dc2e,43,43),(0x1e36d0b,43,48),(0x43c3f56,43,57),(0x164cb3,43,58),(0x576d2fc,43,59),(0x5903d67,43,60),(0x26fd1e9,43,61),(0x2805c144,44,53),(0x169d0bde,44,54),(0x1804913c,44,61),(0xc2a1c60,45,59),(0x11522767,46,48),(0x796e2a32,46,56),(0x278cc8bd,46,57),(0xf9d6c8,47,48),(0x1cb6e7b9,48,50),(0x45892302,48,59),(0xe51efc,48,60),(0x2d7b4ce,53,55),(0xbd1272c7,53,57),(0x19d23ccd,53,58),(0x166f7c57,54,59),(0x6189b7,55,60),(0x21c44ed2,56,59),(0x6562d5ef,56,60),(0x26b5e633,56,61),(0xe8e8785,57,59),(0x9782d6c2,57,60),(0x105adb0c,57,61),(0x154261d5,58,59),(0x3e12b3b3,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53616,![9,-40,14,-22,-16,9,35,-18,1,-11,-12,-8,25]),(0x44756ba,![1,-2,-2,0,-1,-2,3,1,2,1,1,0,-4]),(0xa5892d,![4,3,2,3,-2,-2,1,-2,-2,2,-1,3,-1]),(0x1c3551,![8,-25,-6,-8,-11,-4,40,-18,18,0,-3,-5,-2]),(0x4498239,![1,-2,0,-3,-3,-1,-1,2,-1,3,3,0,-4]),(0x5b341,![37,-27,20,-15,-36,8,31,-40,-15,28,-18,23,10]),(0x100a66a,![1,2,4,-2,-2,1,-4,0,-3,-2,2,-3,3]),(0x3e7bea,![16,27,8,-10,-15,-21,-7,6,2,15,15,8,-40]),(0x43944,![15,-3,16,6,-12,-17,40,-10,6,-12,-1,-2,-11]),(0x5b00d,![21,-29,-11,20,-16,12,8,-12,-40,21,-6,36,18]),(0x119449,![20,24,28,0,-21,-4,-22,9,-37,-40,25,-13,28])]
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
theorem conclusion : AffineWireTree.Solves t3102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3102

namespace W113Vega13.C08.N3104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,31052,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,38597,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,4587,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e02053c053b053905330a220420041d020f1411]⟩,⟨2,0x1d91f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3cbdb,0x20110101100,[.raw 2 0x3fd775f 19 0x13b0139013001270224020b013a0133012e06]⟩,⟨2,37097,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f02013b0133012e06]⟩,⟨2,0x3c286,0x110010001112,[.raw 2 0x35f7f57 12 0x13c020134012e012c022408]⟩,⟨2,13880,0x1001210101100,[.raw 2 0x1f7775f 8 0x13502013a022404]⟩,⟨2,0x1ca51,0x120101010011,[.raw 2 0x37dddf5 10 0x13a0224040139020904]⟩,⟨2,28191,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,1372,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,32435,0x110201010011,[.raw 2 0x35fddf5 8 0x13a022404013502]⟩,⟨2,79141,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3104.length) := [(7606,0,0),(14835,0,1),(15037,0,2),(15287,0,3),(15346,0,4),(14713,0,5),(13925,0,6),(14778,0,7),(13984,0,8),(15169,0,9),(14331,0,10),(14884,0,11),(14541,0,12),(7382,1,1),(14797,1,2),(14913,1,3),(14904,1,4),(14817,1,5),(14643,1,6),(14785,1,7),(14626,1,8),(14873,1,9),(14684,1,10),(14796,1,11),(14649,1,12),(0x59db9,1,17),(0x21b8d,1,53),(0x200f46,1,56),(0x116657,1,60),(7002,2,2),(15417,2,3),(15621,2,4),(14572,2,5),(14161,2,6),(14898,2,7),(14376,2,8),(14772,2,9),(15081,2,10),(14482,2,11),(14549,2,12),(7627,3,3),(14877,3,4),(15321,3,5),(14063,3,6),(14960,3,7),(13864,3,8),(15369,3,9),(14005,3,10),(14944,3,11),(13603,3,12),(0xe736f,3,13),(11683,3,36),(54711,3,43),(0x14b5d7,3,44),(0x40ab89,3,48),(0x3ad9a3,3,51),(0x14dfa5,3,55),(0x1f3871,3,56),(0x2f66b5,3,57),(0xaf4b3,3,60),(7259,4,4),(15605,4,5),(14051,4,6),(14870,4,7),(14062,4,8),(15309,4,9),(13821,4,10),(14960,4,11),(13675,4,12),(6921,5,5),(14522,5,6),(14679,5,7),(14546,5,8),(14771,5,9),(15060,5,10),(14887,5,11),(15578,5,12),(8159,6,6),(14741,6,7),(16056,6,8),(14134,6,9),(15811,6,10),(14622,6,11),(15580,6,12),(0x155677,6,60),(7426,7,7),(14539,7,8),(14955,7,9),(14714,7,10),(14853,7,11),(14667,7,12),(8147,8,8),(13976,8,9),(15583,8,10),(14668,8,11),(16048,8,12),(7593,9,9),(14516,9,10),(14745,9,11),(14200,9,12),(7430,10,10),(14907,10,11),(14983,10,12),(7332,11,11),(14452,11,12),(7479,12,12),(0x5b926,16,54),(30614,16,59),(44684,18,36),(34955,18,57),(68658,22,57),(39701,23,57),(0x82782,24,35),(94782,25,25),(0x1f1e3,25,29),(0x751b7,25,34),(0x1c360,25,35),(0x2b376,25,44),(0x2ecdf,25,46),(55069,25,47),(0x2154e,25,48),(0x737cd,25,57),(0x70a9e,31,57),(75349,33,60),(0x645f4,34,57),(0x654e0d,35,36),(0x45dbd,35,44),(0xed142,35,56),(0x1f2aa5,35,57),(0x270f16,36,36),(0x1e2ee,36,43),(0x233ef1,36,44),(0x12c05c,36,46),(0x93309,36,54),(0x1a477e,36,57),(0x443d22,36,59),(20764,39,59),(48,43,43),(26265,43,44),(43175,43,46),(4446,43,48),(1069,43,56),(0x45f85,44,44),(0x6a67a,44,53),(0xf65c7,44,54),(0x12c4f0,44,59),(0x3b9d5,45,50),(0x1a6e19,45,53),(0x38f13,45,54),(0x1632a1,45,59),(0xe7a83,45,60),(0x9b158,46,48),(0x105d55,46,56),(0x8cc49,47,54),(0xb2ee1,47,59),(0x7c42d,48,57),(0x182720,48,59),(0x436c2,51,51),(0xc857a,53,59),(0x23e6c,54,56),(0x124868,54,60),(0x24f0c,55,59),(0x48e21,56,60),(0x741a3,58,60),(6563,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(630,![6,0,28,-24,-38,40,7,1,7,5,-25,3,-31]),(462,![8,-1,-40,-1,4,23,-8,7,7,-10,16,-23,-27]),(357,![21,-1,0,-21,9,13,-40,-20,18,-16,-19,-6,32]),(1549,![21,4,12,27,24,3,-38,4,-40,20,-22,4,-28])]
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
theorem conclusion : AffineWireTree.Solves t3104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3104

namespace W113Vega13.C08.N3108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xce32311d0dddc0210b69c72,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5e1e7fa80e11f7b64fbb50a,0x1000120111100,[.raw 2 0x1fdf55f 30 0x323e32393733052d022b6e240220041f121e04192e18020f01aa19012f02]⟩,⟨2,0x2ed97dfc6109ae10ae8d0a90,0x1001010111200,[.raw 2 0x1f7757f 12 0x13d013b012d060136020104]⟩,⟨2,0xaca7b0af143e4d3fe0f5fe,0x20110101100,[.raw 2 0x3fd775f 17 0x13b0139013001270224020b013a020c04]⟩,⟨2,0x520257468e47a0c0df0f42a,0x10110201100,[.raw 2 0x3dd7f5f 30 0x13b0139013001270224020b013f013d013c01360133012f022304010211]⟩,⟨2,0xa01f4f3a4dc0b6dec36ad1e,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702013f013d013c01360133012f0223020f]⟩,⟨2,0x3216ec53c69ef04a54cbc50,0x110110201100,[.raw 2 0x35d7f5f 38 0x193b0a39053605332330052c012b0a24081e021812103217013f013e013c013602230201020d]⟩,⟨2,0xb7f3c20fbb4dcc3a314421e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1bc6fb18eaecfe3179adf94a,0x1100100111200,[.raw 2 0x17df57f 14 0x13302013e013b0136012f012d0a]⟩,⟨2,0x1f21556c3717a6b726a2a650,0x1001011020011,[.raw 2 0x1f75ff5 27 0x13e02323b193a143919331930022b16200a1d02161e10020f6917]⟩,⟨2,0xf50b7c4d48c656199fd11b2,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013b020c04]⟩,⟨2,0xf2fdf9b5d221e773792d078,0x120100111100,[.raw 2 0x37df55f 27 0x323b193a143919331930022b16200a1d02161e10020f6917012e02]⟩,⟨2,0x18950e376cb6bccf30ae0240,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13e0136012d06012c02]⟩,⟨2,0x424015036caa2f4ce9d7106,0x1001001210011,[.raw 2 0x1f7ddf5 38 0x13f013e013c013602230201020d193b0a39053605332330052c012b0a24081e021812103217]⟩,⟨2,0xf4c6b4d30e387b7c6b83318,0x1001010110012,[.raw 2 0x1f775f7 10 0x13e0222040136020304]⟩,⟨2,0x2923156b9ca481238e1f54a0,0x1001010111002,[.raw 2 0x1f7757f 33 0x193f053e053d0f39053514300a2c012b021f0219061802170610281b0136020104]⟩,⟨2,0x1a6fad727097b630fcf43cb6,0x1101001210001,[.raw 2 0x177ddfd 19 0x13f013d013c01360133012f0223020f012702]⟩,⟨2,0x171f1ba6b2ed4cad75167378,0x1121001010011,[.raw 2 0x177ddf5 17 0x13a020c04013b0139013001270224020b]⟩,⟨2,0x95703f5407a037817ccdc28,0x1110011020011,[.raw 2 0x15f5ff5 12 0x13d013a012d022408013b02]⟩,⟨2,0xce93c7e225ba3c3ffb29734,0x120101010011,[.raw 2 0x37dddf5 25 0x13a022404053f053b053a14390a30021804140211020e1913]⟩,⟨2,0x3ff272d212609ae638f9774,0x110101020011,[.raw 2 0x35ddff5 12 0x13a022404013d013b012d06]⟩,⟨2,0x85e09e7f17a931da02670d6,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x76ff258d4f4ebd3c0b1fc90,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12e02013b0133012f06]⟩,⟨2,0x1068e555957bdc705a48d32c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13d013b012d06013a022404]⟩,⟨2,0x1cff479b4e1bfa55dbd3ac18,0x1020110101100,[.raw 2 0x1fd775f 23 0x73392d360128018c240a1808172414080f01cd11013a02]⟩,⟨2,0x9d81b0c936dafd535b9496a,0x110101001102,[.raw 2 0x35ddf5f 10 0x136020304013e022204]⟩,⟨2,0xd97756312ac8c9ab992c76,0x101101010211,[.raw 2 0x375ddf5 12 0x13d013b0136040108013902]⟩,⟨2,0x61de4e5876a4d52aa1bbac8,0x101121010011,[.raw 2 0x375ddf5 14 0x13d013b012f022402010a013902]⟩,⟨2,0x109da05bdba72e3a799e12e0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x193d1a81857b4536f4d3463c,0x110010201111,[.raw 2 0x35f7f55 32 0x193f323b0a361e330a321930412f1e2d032b0182231e1f2010020e6e1b013c02]⟩,⟨2,0xd755c62f5e2b16b4ae72a08,0x1001000110201,[.raw 2 0x1f7f5fd 6 0x13402013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3108.length) := [(0xb9e5b50adb14bc901c7377c,3,40),(0x71a6e387d7d07586c7bb4a,3,43),(0x8ec924d757205416742335ac,13,63),(0x1ac9633d762a44a52bcd3158,14,14),(0x472ff8384ede18214f4a7d58,14,61),(0x19c416e34fa1049571a908fc,14,62),(0x6324e0e7df815b934dd9fa2e,15,63),(0x2401ffd83e5cc4bc896b30fc,16,16),(0xbc19e7bfffd7b9acc229c4,16,43),(0x8d7746ee3c374c6bcb40b0ba,17,51),(0x204f9f021e50d7ea51e02890,17,61),(0x3a796005fd6246b8de38c48,18,43),(0x272c13615996a1d0c8b7bea,18,44),(0x3f38637451de5b957d9fb80a,18,56),(0x25f77111ecae71df10f09154,19,62),(0x4156315abc0e86feb08533fa,20,57),(0xcf928fec8954180d5bb6bd3a,24,57),(0x36bbd2528bd65aca9371d5ae,25,48),(0x31427e835ea5be8e5d852856,25,53),(0x3769cff5860ca0eb0dca267c,25,60),(0xc9643d4307ab9adb9f63f5b6,25,63),(0x3aed1d86329e34f862d880f2,26,57),(0x7cf2294739e61679e787a3bc,26,63),(0x48849f3c3a1d39c293c9bd7a,27,48),(0x5168086fa89ccd3736f0b20,29,43),(0x740fcc0bfbd2d3ee41cad04,29,62),(0x44832e4760160b33ea8997b6,30,48),(0x476e9e37a3c558460ec27116,30,54),(0x789aafeb00a95d425ef36a6e,30,57),(0x1c4988310dea7a4e248a0fb2,30,63),(0x558c013787ace712e02b5a1a,31,63),(0x17dd26fa367077b4bc5e3e4,32,44),(0x2f452ce990600fa2d6133d6,32,60),(0x57c3d7fe1c9bb5aa53228dc,33,36),(0x29813bd285178c585f36ffda,33,54),(0x1d72e81f9cfcd63a4fc74c,33,60),(0xac270acfe3570dd5e2e982d,38,48),(0x3618864917fa99c32a24317,38,54),(0x1ccc42589649aaa45959aa9,38,57),(0x13a033f0b32437a7ca69992b,38,63),(0xb900c591011244c33d06630,40,57),(0x2215055c8db4277e72fe577,40,59),(0x310cb051865c67b4852f256,40,63),(0x9b11ecc7e554d77e780595a,41,48),(0x52a1894577c202b84efb7a1,41,59),(0x7a5ed58c8da85deaffce50e,42,62),(0x9f283351671e66c9d345bcf,43,44),(0x12e90784849d668d34f51a8c,43,46),(0x25461e2a5ce272d1a727ca84,43,48),(0x39744a04de130c02cff3369b,43,51),(0x8542e8ad59dcf76935904ef,43,57),(0x156a9ffa3f2685e175136a8,43,60),(0x11dde5abe3dd94633a1f89ec,43,63),(0x17b9888a6bb100de4706fdeee,44,44),(0x170bdcc21d268c40b3d135f,49,49),(0x2d0b9ecbe271c4063de6c180,50,50),(0x11aa76063d9e9d70b55ed1e8a,50,53),(0x378325196699115c917427da,51,51),(0x6bbb6f0605337b3c769fbfc0,53,55),(0x21b1f6b52df20b0cc765588cf,59,60),(0x82fe07f4b36e582804f1e4e1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3108

namespace W113Vega13.C08.N3110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16a076c,0x1100100111200,[.raw 2 0x17df57f 10 0x1330201400137013606]⟩,⟨2,0x674bb90,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xa2702c6,0x20110101100,[.raw 2 0x3fd775f 17 0x13b0139013001270224020b013a020c04]⟩,⟨2,0x1685b49,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x44a6a65,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x64a32f9,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13e0136012d06012c02]⟩,⟨2,0x1c8bbef,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xd0ed5d,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013e0136012d06]⟩,⟨2,0x2458b95,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x20cd00c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13d013b012d06013a022404]⟩,⟨2,0xabd79a7,0x110101020011,[.raw 2 0x35ddff5 12 0x13a022404013d013b012d06]⟩,⟨2,0x2dcb9e0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1133a92,0x1101021010011,[.raw 2 0x177ddf5 17 0x13e020b04013b0139013001270224020b]⟩,⟨2,0x3f84d5b,0x1001010111200,[.raw 2 0x1f7757f 12 0x13d013b012d060136020104]⟩,⟨2,0xedb234,0x1001010110012,[.raw 2 0x1f775f7 10 0x13e0222040136020304]⟩,⟨2,0x3189902,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x13e022204013f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3110.length) := [(0x3feec,0,0),(0x7fa03,0,1),(0x7fced,0,2),(0x7fb5f,0,3),(0x7fbb7,0,4),(0x7f995,0,5),(0x7f886,0,6),(0x7fb6e,0,7),(0x7f7b3,0,8),(0x7fc0d,0,9),(0x7f677,0,10),(0x7fb11,0,11),(0x7fc62,0,12),(0x3ff33,1,1),(0x7f9c5,1,2),(0x7fabb,1,3),(0x7f936,1,4),(0x7fdf6,1,5),(0x7f9ab,1,6),(0x7fab4,1,7),(0x7fe10,1,8),(0x7fb16,1,9),(0x7f78b,1,10),(0x7f3b7,1,11),(0xa4e8252c,1,12),(0x35228ad9,1,16),(0x1cf6c6bb,1,46),(0x93c7d5,1,48),(0x918b4a14,1,54),(0x5b25f189,1,64),(0x3ffd0,2,2),(0x7fba0,2,3),(0x7f752,2,4),(0x7f77b,2,5),(0x7faf1,2,6),(0x7fc69,2,7),(0x7f8bd,2,8),(0x7fe7a,2,9),(0x7f648,2,10),(0x7fe10,2,11),(0x7fe0b,2,12),(0x3fe39,3,3),(0x7fb82,3,4),(0x7f95d,3,5),(0x7fa09,3,6),(0x7f9ab,3,7),(0x7f9f5,3,8),(0x7f94e,3,9),(0x7f9fa,3,10),(0x7fc56,3,11),(0x7fc37,3,12),(0x3061934,3,43),(0x3fb49014,3,60),(0x40042,4,4),(0x7fd18,4,5),(0x7f85f,4,6),(0x7f79d,4,7),(0x7f92c,4,8),(0x7f840,4,9),(0x7fa20,4,10),(0x7f6ba,4,11),(0x7f98b,4,12),(0x3fdfe,5,5),(0x7f747,5,6),(0x7fb46,5,7),(0x7fa49,5,8),(0x7f73d,5,9),(0x7fc4d,5,10),(0x7fa1b,5,11),(0x7f948,5,12),(0x3ffcf,6,6),(0x7f82a,6,7),(0x7fb6b,6,8),(0x7f9ad,6,9),(0x7fea5,6,10),(0x7fb2d,6,11),(0x7fc30,6,12),(0x3ff68,7,7),(0x7fa6e,7,8),(0x7fe75,7,9),(0x7f5a3,7,10),(0x7fbf1,7,11),(0x7f9c4,7,12),(0x3fea7,8,8),(0x7f689,8,9),(0x7fed3,8,10),(0x7fabf,8,11),(0x7f92a,8,12),(0x3ff6e,9,9),(0x7f726,9,10),(0x7feea,9,11),(0x7fe5f,9,12),(0x4008b,10,10),(0x7f746,10,11),(0x7f5d5,10,12),(0x40004,11,11),(0x7f793,11,12),(0x55b913bc,11,64),(0x4002f,12,12),(0x27c3cff,12,45),(0xa7112f6,12,62),(0x3718b5e,14,57),(0xc47d93b,16,35),(0x781b42,16,43),(0x11995b02,16,45),(0x120b181b,16,54),(0x3907202,16,64),(0x1105f02,18,43),(0x64518f6,18,63),(0x689fa40,19,63),(0x9c3d449,19,64),(0x26b472f,23,57),(0x1b902e6d,24,57),(0x217658ff,25,51),(0x13a4c3d,25,57),(0x7117880,26,57),(0x1905342d,31,57),(0x2c7b951f,35,36),(0x4c856bca,35,53),(0x214c5aa0,35,59),(0x204f7257,36,45),(0xbfe951e4,36,51),(0x1cec4748,36,54),(0x8c49a09b,36,57),(0x5e74e80d,36,58),(0x14a13364,36,59),(0x4ed348d6,36,64),(0x443b5f,43,44),(0x449c73,43,45),(0x4141a55,43,46),(0x36d6f18,43,47),(0xac01eb,43,58),(0x15a55c3,43,64),(0x304bf7a1,45,48),(0x161ae1da,45,50),(0x56f02567,45,64),(0xd0e14fe,46,54),(0x25ca53a8,46,62),(0x1e07c483,46,63),(0xe28b882,46,64),(0x4c71412e,47,64),(0x142269f1,48,59),(0x2a2a17cd,48,63),(0xcef2459,50,51),(0x2940da10,50,57),(0x4d5d618f,50,62),(0x1a5ede1e,50,63),(0x32bd1031,52,57),(0x10fccae,54,62),(0xb3a1799,54,63),(0x13df62ac,54,64),(0x117d69b0,58,64),(0x140f1923,59,60),(0xc9a3f2b,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21f38,![6,0,20,9,5,-33,24,-26,-20,-4,17,14,40]),(0x19071,![20,0,36,-1,-23,-9,-19,32,-16,34,-40,31,8]),(3544,![30,19,1,16,4,-3,-33,-2,-6,-40,20,36,-22]),(0x6c269,![10,40,3,7,10,5,-13,1,3,-9,-18,-29,25]),(0x94649,![20,-6,28,9,-6,-35,15,6,-19,7,-13,23,40]),(0xa4cbbd2,![2,3,2,-4,-1,-1,-2,0,-1,-2,2,-1,0]),(0x56ae6cd,![2,-1,-1,-1,4,1,-2,0,-3,0,-2,-2,1]),(0x7d0fd,![21,-12,-11,-8,40,10,-24,-3,-33,5,-17,-17,9]),(0xf8bf9,![9,29,13,-3,10,-40,2,2,-28,-22,21,34,40]),(0xca5dd,![2,-5,9,11,4,2,-12,20,-20,40,-39,13,20]),(0x98742,![17,-28,0,37,40,11,-30,-17,-3,-32,-10,34,-21])]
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
theorem conclusion : AffineWireTree.Solves t3110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3110

namespace W113Vega13.C08.N3111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9e6e490,0x20110101100,[.raw 2 0x3fd775f 17 0x13b0139013001270224020b013a020c04]⟩,⟨2,0x6b596d8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x579053,0x1002100111100,[.raw 2 0x1fdf55f 15 0x13c013b013301310203020b012f02]⟩,⟨2,0x31f8cb0,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013e0136012d06]⟩,⟨2,0x759a06,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x18507a1,0x1001010121100,[.raw 2 0x1f7775f 12 0x13d013b012d06013a022404]⟩,⟨2,0x139cd3e,0x120101010011,[.raw 2 0x37dddf5 12 0x13a02240401390131012c06]⟩,⟨2,0xa4eec77,0x110101020011,[.raw 2 0x35ddff5 12 0x13a022404013d013b012d06]⟩,⟨2,0x4f6d907,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x766afa9,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x25c447,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13e0136012d06012c02]⟩,⟨2,0x6e50b1,0x110101001211,[.raw 2 0x35ddf75 21 0x13602030201060140013e013b013901370130020d]⟩,⟨2,0x32e4bdf,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x13e022204013f020304]⟩,⟨2,0x120f016,0x1101021010011,[.raw 2 0x177ddf5 17 0x13e020b04013b0139013001270224020b]⟩,⟨2,0x283508b,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1493d42,0x1001010110012,[.raw 2 0x1f775f7 10 0x13e0222040136020304]⟩,⟨2,0x4f66ecf,0x1001010111200,[.raw 2 0x1f7757f 12 0x13d013b012d060136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3111.length) := [(0x100388,0,0),(0x200c90,0,1),(0x200993,0,2),(0x2006be,0,3),(0x20061c,0,4),(0x2005ec,0,5),(0x200657,0,6),(0x200658,0,7),(0x2009be,0,8),(0x20032a,0,9),(0x2007cb,0,10),(0x20094b,0,11),(0x2008c2,0,12),(0x540ff83d,0,57),(0x100087,1,1),(0x20052f,1,2),(0x1f0d01c2,1,3),(0x200594,1,4),(0x200248,1,5),(0x200997,1,6),(0x200bea,1,7),(0x1ffd84,1,8),(0x200bf2,1,9),(0x2009ab,1,10),(0x200af5,1,11),(0x200484,1,12),(0xc939be85,1,46),(0x72df5076,1,48),(0x100332,2,2),(0x2007a1,2,3),(0x20064f,2,4),(0x2004c3,2,5),(0x200830,2,6),(0x200915,2,7),(0x2002e5,2,8),(0x200973,2,9),(0x200882,2,10),(0x20076a,2,11),(0x200647,2,12),(0x1002d5,3,3),(0x200724,3,4),(0x2007a0,3,5),(0x20063d,3,6),(0x2007cc,3,7),(0x200679,3,8),(0x2007b3,3,9),(0x200615,3,10),(0x20072b,3,11),(0x2008b4,3,12),(0x251b31ba,3,25),(0x5be9e86a,3,35),(0x9c5e7191,3,36),(0x624b5c54,3,44),(0x12a3fd9b,3,47),(0x6435e43d,3,51),(0x5010079,3,61),(0x4bfd2bcd,3,64),(0x10036c,4,4),(0x2007a6,4,5),(0x200835,4,6),(0x20073a,4,7),(0x20081e,4,8),(0x2006e0,4,9),(0x200697,4,10),(0x20097d,4,11),(0x200714,4,12),(0x100460,5,5),(0x200873,5,6),(0x2006f4,5,7),(0x200739,5,8),(0x2008dd,5,9),(0x20066d,5,10),(0x2006c5,5,11),(0x200634,5,12),(0x1002c7,6,6),(0x2005df,6,7),(0x2008d1,6,8),(0x200675,6,9),(0x2005fe,6,10),(0x2004fe,6,11),(0x20075b,6,12),(0x10028b,7,7),(0x200aca,7,8),(0x2002c0,7,9),(0x2007bd,7,10),(0x2006f9,7,11),(0x200864,7,12),(0xfff32,8,8),(0x200ff5,8,9),(0x200653,8,10),(0x2005ad,8,11),(0x2003c2,8,12),(0x100025,9,9),(0x2007db,9,10),(0x200699,9,11),(0x2007b2,9,12),(0x100375,10,10),(0x2005ae,10,11),(0x200845,10,12),(0x100253,11,11),(0x2009b3,11,12),(0x100232,12,12),(0x4563cd9,12,43),(0x4c7ed33b,12,62),(0x177b39d5,16,54),(0xcfb1814,16,57),(0xdfafb,18,43),(0x3f98117,18,62),(0x7481928,18,63),(0x5d8a5d,19,43),(0x90643bc,19,57),(0xa20d74,23,57),(0x4cf2ec2,24,35),(0x21e67576,24,57),(0xcfe3f1,26,57),(0x531c7b,29,43),(0x11d6f992,31,57),(0x195244f3,34,57),(0xf216789,34,62),(0xa1381277,35,36),(0xa3a230,35,43),(0x36d61eaa,35,53),(0x11b80bcd,35,59),(0x24bb8213,35,63),(0x2745b90a,36,51),(0x1db01698,36,58),(0x1fb8122f,36,59),(0x2fb7dc,41,57),(0x35b3167,43,46),(0x2d36e57,43,48),(0x104a3f,43,57),(0x10f6d4,43,64),(0x46093ca,45,48),(0x1e8d29e1,45,50),(0x39fc313,46,58),(0x348fe2c6,46,63),(0x250ae07,47,48),(0x19c53149,48,56),(0x4458217,48,58),(0x17c42f9d,48,59),(0x175ec1bb,48,62),(0x2d7f9a77,50,57),(0x33ef463a,50,62),(0xa317f35,50,63),(0x441a83d4,51,62),(0x7b9c853,54,62),(0x7bdec5c,54,63),(0x132ef37,54,64),(0x5fac7b2,57,64),(0x2370d2b6,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x451c7,![32,0,-19,23,26,1,-20,7,-40,-4,-1,12,-8]),(0x3c402,![6,36,6,-35,19,6,-23,-4,-14,7,-9,-40,27]),(0xb0124,![24,-40,-25,15,15,-12,12,9,-39,24,0,-5,5]),(88901,![26,31,-9,22,40,11,-35,-12,-15,-23,-6,-23,-5]),(28249,![8,-2,-19,0,-2,-4,1,-9,-10,-5,40,-10,-28]),(0xec804,![10,19,12,1,14,1,-22,-12,8,-40,3,15,0]),(0x1a1d092,![2,-1,-2,0,4,0,-1,-1,-2,0,-1,-2,2]),(0x212c1d,![22,40,18,-2,-18,-32,-2,12,-15,-12,21,9,6]),(0xbf962,![0,1,-13,16,7,3,0,-27,20,-40,37,-1,-29]),(0x186b0,![18,-27,-17,6,2,-4,0,14,-40,14,15,18,-31]),(0x1c2829,![5,7,11,1,11,-15,3,2,-8,-2,-17,5,40]),(0x28faae,![20,23,-10,1,-27,-37,22,17,-17,0,40,-9,2]),(0x12813e,![18,-22,-13,-1,10,3,-6,17,-40,34,-12,-8,-7]),(0xd29e8,![22,40,-8,38,22,9,-29,-9,-10,-13,1,-12,-10])]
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
theorem conclusion : AffineWireTree.Solves t3111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3111

namespace W113Vega13.C08.N3113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xcf9ab5227385bf7c144,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xc92b28b33390738dff8,0x1001010111002,[.raw 2 0x1f7757f 25 0xf3f0a350f300f2d012b021a0419021714031e130136020104]⟩,⟨2,0x19b0c1c077fad7bce36,0x1001010111012,[.raw 2 0x1f77577 29 0x2d3f0f35192f0a2e192d022b0a27041f081a0e1932031e014619013602]⟩,⟨2,0xba8ab900d6bcd40ab0,0x1200100111110,[.raw 2 0x1fdf557 8 0x133020104013002]⟩,⟨2,0x56c088ad2d4f3b07dc6,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1113ff7b95e77982c32,0x1000120111100,[.raw 2 0x1fdf55f 26 0x373932383733022b6e240221021f18192e18020f01aa15012f02]⟩,⟨2,0x4543059e30185cd1098,0x1001101210000,[.raw 2 0x1f5ddff 27 0x13c02463e462f032b018c231c1f021e021c1e1a1e10020e019115]⟩,⟨2,0x6d5bde69ce9b01ed8c4,0x20110101100,[.raw 2 0x3fd775f 17 0x13b0139013001270224020b013a020c04]⟩,⟨2,0x3cce0bbe96f52f7c1d2,0x1020110101100,[.raw 2 0x1fd775f 23 0x73392d360128018c240a1808172414080f01cd11013a02]⟩,⟨2,0x447658b33e711db41de,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x14f12e9495d519f1a1a,0x110101000112,[.raw 2 0x35ddfd7 25 0x1360201040f3f0a350f300f2d012b021a0419021714031e13]⟩,⟨2,0x450ed67e922f45cd630,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x4b42af75511c7ae2856,0x110101000211,[.raw 2 0x35ddff5 12 0x136020104013d013b012d06]⟩,⟨2,0x48ffd6b6f27b2e2a1da,0x110101020011,[.raw 2 0x35ddff5 12 0x13a022404013d013b012d06]⟩,⟨2,0x138d28e21a84c30d2c0,0x1010010200101,[.raw 2 0x1df7fdd 13 0x1939012b012a1907012c020104]⟩,⟨2,0x8ead1c5147222cf304,0x1101021010001,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x251745f060bb741a43a,0x1101021010011,[.raw 2 0x177ddf5 17 0x13d020104013b0139013001270224020b]⟩,⟨2,0xbee304c3443ad87096,0x110010201101,[.raw 2 0x35f7f5d 37 0x1e63e73394633233202ac300b2b01d223381f241e4e1a12122e10040e039f1b013c020104]⟩,⟨2,0xf759f3632ebacb1ff4,0x110010201111,[.raw 2 0x35f7f55 27 0x463e462f032b018c231c1f021e021c1e1a1e10020e019115013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3113.length) := [(0x3afb0b7f512be1645c8,1,38),(0x13be334838283bcbc02,1,40),(0x2154e8fcc96ca7b93640,3,13),(0x2622dea8f02907c91224,3,15),(0x23adf3bc7ece910eff0,3,16),(0x37b97da452814c57dcd4,3,25),(0x5bed3e5c24ed54c07fc,3,30),(0x2c3d922d68fc38966be,3,40),(0x2db84e5e6a1864e011c,3,43),(0x23ce37ca9f2bc8313cc,14,14),(0x33bfbdcae9fa99033be,14,51),(0xb279cd232528a2eba34,14,63),(0x5b33dd042e447dd85d0,15,62),(0x197405e5b05706f79618,17,63),(0x17721c4468eedcdabb28,18,45),(0x6470039c457e86babbc,18,56),(0x27eee3c45771816c70b0,18,57),(0x32e7c2f1806e08d30a2,20,45),(0x9aa7029f28607648d40,22,57),(0xdecf40ae9d761091f2,23,57),(0x515e8e38fc04b7470cc8,24,62),(0x131a33244d412f3e3cc,25,25),(0xfb1e9c652a7af2b3c14,25,36),(0x399cce5409b0128388c,25,39),(0x2c80d49c0505201d2d9a,25,53),(0x25ec3bf63f6994c32cac,25,57),(0xe7cecf6e9fe00d4f006,25,59),(0x47d61f963670e42dc08,26,63),(0x1456f09e05a30fe7a14,29,29),(0x82b7bc70b86d1f8682e,29,58),(0x84d3812ed7af519f976,29,62),(0xa510dbeabc773488a6,30,60),(0x5d183d5ec4927199028,32,36),(0x18d07d3522e41298f6f2,32,46),(0x2b1c0c1fee7bf1513dc,33,63),(0xb28278e175ff5da981f4,35,36),(0x9de5223f4772bd91760,35,43),(0x59f3b397c530f0d18de4,35,63),(0xb642e1bfa18384ab1be,36,43),(0x62c4b925caa3af74f5e4,36,44),(0x12e3d890bdc498d2b84a,36,59),(0x159635423b5d935af99d,39,57),(0xb1934a1269a84e1e4b3,39,59),(0x5f9ce9ac57419e8f93e5,39,62),(0xfdaabc05b5736efb6,43,43),(0x268352dc2d0ef055ee2,43,44),(0x893bdad0352a5bdd506,43,46),(0x12661fa82186ad54d36,43,58),(0x5ee213bd3585b14a55,43,60),(0x118df10d7774a2f805d,43,62),(0x6d84bbc738256fe85a2,43,63),(0x5042c7fae562699001f3,44,44),(0x1281892169f1b7142368,45,45),(0x19a77df85479bff5ce35,45,57),(0x286a1d04f20e1a2f5750,46,55),(0x3aafd8a554f815983549,46,56),(0x24de3d4c3bee087aa44f,48,48),(0x35143fd405968d3108fe,48,59),(0x1a6d594b7f6c143ee555,50,55),(0x391f4208e4ddb6c52ae9,51,51),(0x18b4490687565c6f87d,53,53),(0x1251442a9a5444194506,53,57),(0x3173f78562eb081af9,53,59),(0x423e7a56ebe1045471bc,54,54),(0x19adc0453b8e2b97948,55,62),(0x1caee0f54dc7f7801a2f,56,60),(0x2e90340dc310418f0c40,56,62),(0x4c9079968bdc0616d0e,56,63),(0x1f4221328673da36af63,57,57),(0x34b2efdb891cb21f5abc,57,63),(0x1ece4d02b79b86e995b0,59,60),(0x14cf208815741b1f6397,59,63),(0x407328bd07500c3ab928,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3113

namespace W113Vega13.C08.N3114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3953a6b3f5673cc0068c4,0x20110101100,[.raw 2 0x3fd775f 17 0x13b0139013001270224020b013a020c04]⟩,⟨2,0x255cb6eae528b33631cd4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1816fd498e27a5a1765d0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020c04012f02]⟩,⟨2,0x1e6d203f911c1849362dc,0x1000120111100,[.raw 2 0x1fdf55f 26 0x373932383733022b6e240221021f18192e18020f01aa15012f02]⟩,⟨2,0x10879e7959e384f572a80,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x38c08b76bf2732af40dd0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13c02013f0133012f020308]⟩,⟨2,0x2a1cfcb3a711b8b3c355c,0x1020110101100,[.raw 2 0x1fd775f 23 0x73392d360128018c240a1808172414080f01cd11013a02]⟩,⟨2,0x258667b4161f615c5fb1c,0x120101010011,[.raw 2 0x37dddf5 12 0x13a02240401390131012c06]⟩,⟨2,0x18e214d03942c912544c,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x27a449ed929f20e751dc8,0x110101020011,[.raw 2 0x35ddff5 12 0x13a022404013d013b012d06]⟩,⟨2,0xff448352a8234388cb3c,0x1001010111200,[.raw 2 0x1f7757f 12 0x13d013b012d060136020104]⟩,⟨2,0x1d0354b940a22d9461c24,0x110012000111,[.raw 2 0x35f7fd5 12 0x13f0133012f06013c020304]⟩,⟨2,0x6eb4a5a4c744979aff90,0x101101210011,[.raw 2 0x375ddf5 23 0x7d3201962c062b012a3c1e3c1d0a1a3c1302ac11013902]⟩,⟨2,0x129ba269c2ff9dc35ea64,0x110012001111,[.raw 2 0x35f7f55 12 0x13f0133012f020308013c02]⟩,⟨2,0x1f036404c85c5d858220c,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xdeba58cb09ab980ed9bc,0x1010010200101,[.raw 2 0x1df7fdd 13 0x1939012b012a1907012c020104]⟩,⟨2,0x168c04d11918629b2400c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x14c524ce99ddb56c3ae88,0x110101000211,[.raw 2 0x35ddff5 12 0x136020104013d013b012d06]⟩,⟨2,0x175b57e00d63757ddb20,0x110010201111,[.raw 2 0x35f7f55 27 0x463e462f032b018c231c1f021e021c1e1a1e10020e019115013c02]⟩,⟨2,0xe9a013c4a7c4439516ec,0x1001011210001,[.raw 2 0x1f75dfd 23 0x19391930022b012a01261e190a170a116411013e020104]⟩,⟨2,0x10c1372377f318bd66c98,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13d02013e020104]⟩,⟨2,0x2190cceba7c20de0d0d50,0x1101021010001,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x713fc632b34d337d0f4,0x1101021010011,[.raw 2 0x177ddf5 17 0x13d020104013b0139013001270224020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3114.length) := [(0x29bd3fc86d2a0c14e0c80,1,14),(0xab227bfa0808ace3d85b0,3,13),(0x16eb5f749d5b65b9d398,3,17),(0xc590b460ffae33a855910,3,33),(0x21f65b3dea7faba1d637c,3,38),(0x496413208d032283f7dc,3,40),(0x38e7240d481064d34b00,13,43),(0x44c0173f08dc7ee7cfc0,14,45),(0x8aff9538e7587cb2c8650,14,61),(0x6c47eb925e6923cefafa,16,43),(0xe1068de81fe458ae1c34,16,45),(0xaf99072d9410a197d883c,16,57),(0x3701f44511715bfdcab7c,16,63),(0x28ecfe16b155f5464750,18,43),(0x146842d7e0227189bd580,18,57),(0x5e1e0a873af6f9bcf9d44,19,45),(0x8f3633159141d52738bc,19,57),(0x2a50479c567f0ccea558c,23,57),(0x44660f6886b672bf8d5cc,24,62),(0x16a8f27f104803de37fd0,25,25),(0x1c0d827f653bc4272db588,25,36),(0x52957d97038701b53618,25,43),(0xebe706176205866199594,25,53),(0x288fd63d3b10fa6ba472c,27,62),(0x36688334822defe25568,29,29),(0x2db3d1f11b36de8ab2fc,29,43),(0x148e4aa42e5628e1099dc,29,60),(0x14bfcf75acbfd89919620,29,62),(0x8894ea308f276ad14c77c,29,63),(0x37d868374c5fe760fd18,30,62),(0x49f30b8841defbe0b4884,31,62),(0x66514ed8b78114520507c,31,63),(0x1b09d8d95b70f201174670,35,53),(0x14b016f70397af30b2e88,36,43),(0x1f31d88b66d76b727269f8,36,59),(0x64757986731ddb5f5a6f4,36,60),(0x45b4f4a1329011582d0368,36,62),(0x2e0f72517cb2e8b2a97fec,39,62),(0x558079e4b80759b82a570,39,63),(0x10ac493ea47e90d4400d,40,43),(0x118110bea341dbbfcdc8,41,62),(0x49543a81b270c58b477c,42,57),(0xa2a6c684312b33d4a0d,43,43),(0x878f90a6b13bcc5ffedf,43,44),(0x1a3125139ec4464ff8157,43,45),(0x141c36faee4a02f619675,43,46),(0x8dcc332480bf9a0999fd,43,57),(0x72508eafd25c767ca618,43,60),(0xdc7f4cd1edf0fe93fcc24,44,44),(0x209162fbc2d3cd2f1d8,44,48),(0x678adf86a3c140490be18,44,60),(0x2ce39f6c5104eaba58557c,45,46),(0xcda62291e02f20fb8be30,45,50),(0xe355f849e15ee16db784e,45,53),(0x9f70f39921ccf7d5db6c4,47,63),(0xbee25571e5470e64f4eb8,48,48),(0x1032cea2f57610863ef9a2,48,59),(0x204a60db3118a26cbfbcc,48,63),(0x4483b96bcaada49256ab2,50,50),(0x1b85b94f2102949372b74,50,51),(0x2ee65b33cb4d38388b9c,50,55),(0x79153168587db01cdf9ce,50,57),(0x1d092e29ff7bd14cf9aab2,51,51),(0x1efe68affde25102c40fae,53,57),(0x11824009fe8d2987f6b598,53,59),(0x57d92a044e05309f2aee0,56,63),(0x1e1f95143ee26dcc3a1a14,60,60),(0x22ca59bf51354ed5089520,60,62),(0xd620829446d501dd0312,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3114

namespace W113Vega13.C08.N3115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,49774,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0133012e06012f02]⟩,⟨2,0x381c9,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,49835,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f02013b0133012e06]⟩,⟨2,0x34c34,0x20110101100,[.raw 2 0x3fd775f 35 0x48d3d0293391936048d300b2b0128322703f4246e1e01dc1806d215013a0133012e06]⟩,⟨2,57828,0x1001101210000,[.raw 2 0x1f5ddff 27 0x13c02143d19331430192f012b2823081f021e081a021608102d17]⟩,⟨2,14223,0x110111001210,[.raw 2 0x35d5f77 6 0x13802013402]⟩,⟨2,47497,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x1cd98,0x110211000011,[.raw 2 0x35f5ff5 12 0x12f022404013b0133012e06]⟩,⟨2,62326,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,88685,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,20197,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,45520,0x1001011210011,[.raw 2 0x1f75df5 27 0x1290521051e0a1a2019051705150511050d6913013d0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3115.length) := [(5092,0,0),(8947,0,1),(9612,0,2),(9873,0,3),(7967,0,4),(10364,0,5),(9283,0,6),(10057,0,7),(10187,0,8),(10464,0,9),(9130,0,10),(9853,0,11),(9979,0,12),(4638,1,1),(9665,1,2),(9562,1,3),(9300,1,4),(9875,1,5),(9516,1,6),(9650,1,7),(9593,1,8),(10028,1,9),(9451,1,10),(8768,1,11),(9776,1,12),(0x50d59,1,31),(0x1d0b2f,1,36),(0x28c2e9,1,45),(0x3ec25c,1,47),(5021,2,2),(9579,2,3),(8720,2,4),(9765,2,5),(9339,2,6),(9547,2,7),(9692,2,8),(9860,2,9),(9294,2,10),(9631,2,11),(9700,2,12),(4703,3,3),(9912,3,4),(9398,3,5),(9377,3,6),(9351,3,7),(9388,3,8),(9410,3,9),(9394,3,10),(9443,3,11),(9388,3,12),(0x4aaf5,3,13),(0x54586,3,15),(0x34942,3,17),(0x44517,3,24),(52405,3,26),(0x17def4,3,44),(0x1ce620,3,51),(26024,3,52),(0x2f35e,3,55),(0xaef87,3,57),(0x15f07a,3,58),(4967,4,4),(9620,4,5),(10536,4,6),(10019,4,7),(9727,4,8),(9477,4,9),(10548,4,10),(9551,4,11),(9849,4,12),(4648,5,5),(9209,5,6),(9368,5,7),(9443,5,8),(9240,5,9),(9305,5,10),(10066,5,11),(9225,5,12),(4930,6,6),(9198,6,7),(9236,6,8),(9269,6,9),(9755,6,10),(8854,6,11),(9580,6,12),(4740,7,7),(9332,7,8),(9328,7,9),(9399,7,10),(9528,7,11),(9237,7,12),(4701,8,8),(9494,8,9),(9234,8,10),(9533,8,11),(9423,8,12),(4577,9,9),(9324,9,10),(10339,9,11),(9200,9,12),(4895,10,10),(8835,10,11),(9482,10,12),(4153,11,11),(9647,11,12),(0x36975,11,61),(4719,12,12),(0x2a9f7,16,31),(4331,16,43),(0x226d8,16,56),(0x445f1,16,57),(0x24c2a,17,36),(18888,18,43),(0x619e0,18,56),(2491,23,43),(0x2782f,23,61),(0x82223,24,61),(0x646e3,25,36),(9968,25,43),(83425,25,48),(0x47fbc,25,53),(35546,25,57),(0x561ff,27,61),(0x62b04,30,61),(6231,31,43),(0x229e7,31,46),(23706,31,53),(80907,31,61),(0x20c0c,32,61),(0x20c9f1,34,57),(0x3daee3,35,36),(0x19a9e,35,48),(0x25a0f7,35,53),(0x286f4,36,43),(0xb7bce,36,50),(0xc095f,36,51),(0x14169b,36,56),(0xdcc30,36,59),(0x1812c6,36,61),(2751,40,43),(5108,40,61),(563,43,43),(80999,43,45),(16675,43,46),(0x2503e,43,47),(973,43,48),(28650,43,61),(0x8a6e9,44,48),(0x518cc,44,51),(0xcac0a,44,60),(0x15ef37,44,61),(0xfb03b,46,56),(0xe63dc,46,57),(94485,47,47),(0x917af,48,48),(0x1ecc67,48,56),(0xa67a0,48,59),(0x7ba77,50,57),(0xa9fee,51,51),(0x5e4a3,51,57),(0x326e9,51,59),(0x8407c,51,60),(0x322d5,53,57),(0x2b55f,54,61),(0x427e6,57,57),(99298,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(925,![18,0,21,0,-13,-14,38,-40,3,-8,0,-20,35]),(494,![40,-3,17,0,-36,12,-24,1,9,15,-25,14,-1]),(597,![11,25,4,0,-1,-16,8,-3,-1,-23,10,40,-9]),(1343,![3,40,10,0,6,-5,-23,10,-30,10,5,-14,27])]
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
theorem conclusion : AffineWireTree.Solves t3115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3115

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3115 : AffineWireTree.Solves t3115 goal := N3115.conclusion
theorem solve3114 : AffineWireTree.Solves t3114 goal := N3114.conclusion
theorem solve3113 : AffineWireTree.Solves t3113 goal := N3113.conclusion
theorem solve3112 : AffineWireTree.Solves t3112 goal := AffineWireTree.combine t3112 l3112 goal solve3113 solve3114
theorem solve3111 : AffineWireTree.Solves t3111 goal := N3111.conclusion
theorem solve3110 : AffineWireTree.Solves t3110 goal := N3110.conclusion
theorem solve3109 : AffineWireTree.Solves t3109 goal := AffineWireTree.combine t3109 l3109 goal solve3110 solve3111
theorem solve3108 : AffineWireTree.Solves t3108 goal := N3108.conclusion
theorem solve3107 : AffineWireTree.Solves t3107 goal := AffineWireTree.combine t3107 l3107 goal solve3108 solve3109
theorem solve3106 : AffineWireTree.Solves t3106 goal := AffineWireTree.combine t3106 l3106 goal solve3107 solve3112
theorem solve3105 : AffineWireTree.Solves t3105 goal := AffineWireTree.combine t3105 l3105 goal solve3106 solve3115
theorem solve3104 : AffineWireTree.Solves t3104 goal := N3104.conclusion
theorem solve3103 : AffineWireTree.Solves t3103 goal := AffineWireTree.combine t3103 l3103 goal solve3104 solve3105
theorem solve3102 : AffineWireTree.Solves t3102 goal := N3102.conclusion
theorem solve3101 : AffineWireTree.Solves t3101 goal := N3101.conclusion
theorem solve3100 : AffineWireTree.Solves t3100 goal := AffineWireTree.combine t3100 l3100 goal solve3101 solve3102
theorem solve3099 : AffineWireTree.Solves t3099 goal := N3099.conclusion
theorem solve3098 : AffineWireTree.Solves t3098 goal := N3098.conclusion
theorem solve3097 : AffineWireTree.Solves t3097 goal := AffineWireTree.combine t3097 l3097 goal solve3098 solve3099
theorem solve3096 : AffineWireTree.Solves t3096 goal := N3096.conclusion
theorem solve3095 : AffineWireTree.Solves t3095 goal := N3095.conclusion
theorem solve3094 : AffineWireTree.Solves t3094 goal := N3094.conclusion
theorem solve3093 : AffineWireTree.Solves t3093 goal := AffineWireTree.combine t3093 l3093 goal solve3094 solve3095
theorem solve3092 : AffineWireTree.Solves t3092 goal := N3092.conclusion
theorem solve3091 : AffineWireTree.Solves t3091 goal := AffineWireTree.combine t3091 l3091 goal solve3092 solve3093
theorem solve3090 : AffineWireTree.Solves t3090 goal := AffineWireTree.combine t3090 l3090 goal solve3091 solve3096
theorem solve3089 : AffineWireTree.Solves t3089 goal := N3089.conclusion
theorem solve3088 : AffineWireTree.Solves t3088 goal := AffineWireTree.combine t3088 l3088 goal solve3089 solve3090
theorem solve3087 : AffineWireTree.Solves t3087 goal := AffineWireTree.combine t3087 l3087 goal solve3088 solve3097
theorem solve3086 : AffineWireTree.Solves t3086 goal := N3086.conclusion
theorem solve3085 : AffineWireTree.Solves t3085 goal := AffineWireTree.combine t3085 l3085 goal solve3086 solve3087
theorem solve3084 : AffineWireTree.Solves t3084 goal := N3084.conclusion
theorem solve3083 : AffineWireTree.Solves t3083 goal := AffineWireTree.combine t3083 l3083 goal solve3084 solve3085
theorem solve3082 : AffineWireTree.Solves t3082 goal := N3082.conclusion
theorem solve3081 : AffineWireTree.Solves t3081 goal := N3081.conclusion
theorem solve3080 : AffineWireTree.Solves t3080 goal := AffineWireTree.combine t3080 l3080 goal solve3081 solve3082
theorem solve3079 : AffineWireTree.Solves t3079 goal := N3079.conclusion
theorem solve3078 : AffineWireTree.Solves t3078 goal := AffineWireTree.combine t3078 l3078 goal solve3079 solve3080
theorem solve3077 : AffineWireTree.Solves t3077 goal := N3077.conclusion
theorem solve3076 : AffineWireTree.Solves t3076 goal := AffineWireTree.combine t3076 l3076 goal solve3077 solve3078
theorem solve3075 : AffineWireTree.Solves t3075 goal := AffineWireTree.combine t3075 l3075 goal solve3076 solve3083
theorem solve3074 : AffineWireTree.Solves t3074 goal := AffineWireTree.combine t3074 l3074 goal solve3075 solve3100
theorem solve3073 : AffineWireTree.Solves t3073 goal := AffineWireTree.combine t3073 l3073 goal solve3074 solve3103
theorem solve3072 : AffineWireTree.Solves t3072 goal := N3072.conclusion
theorem solve3071 : AffineWireTree.Solves t3071 goal := AffineWireTree.combine t3071 l3071 goal solve3072 solve3073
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2383 : Valid t2383 x := by
      refine push_valid 38 t2139 ⟨negLinear l2139, true⟩ x v2139 ?_
      change 0 < evalLinear (negLinear l2139) x
      rw [evalLinear_neg, e2139]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2383 : evalLinear l2383 x = signedMass w 4414 := eval_mask w 4414 l2383 (by decide +kernel)
    have v2787 : Valid t2787 x := by
      refine push_valid 38 t2383 ⟨negLinear l2383, true⟩ x v2383 ?_
      change 0 < evalLinear (negLinear l2383) x
      rw [evalLinear_neg, e2383]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e2787 : evalLinear l2787 x = signedMass w 5767 := eval_mask w 5767 l2787 (by decide +kernel)
    have v2788 : Valid t2788 x := by
      refine push_valid 38 t2787 ⟨l2787, false⟩ x v2787 ?_
      change 0 ≤ evalLinear l2787 x
      rw [e2787]
      exact hpos 5767 (by decide)
    have e2788 : evalLinear l2788 x = signedMass w 4775 := eval_mask w 4775 l2788 (by decide +kernel)
    have v2789 : Valid t2789 x := by
      refine push_valid 38 t2788 ⟨l2788, false⟩ x v2788 ?_
      change 0 ≤ evalLinear l2788 x
      rw [e2788]
      exact hpos 4775 (by decide)
    have e2789 : evalLinear l2789 x = signedMass w 1731 := eval_mask w 1731 l2789 (by decide +kernel)
    have v2975 : Valid t2975 x := by
      refine push_valid 38 t2789 ⟨negLinear l2789, true⟩ x v2789 ?_
      change 0 < evalLinear (negLinear l2789) x
      rw [evalLinear_neg, e2789]
      exact neg_pos.mpr (hneg 1731 (by decide))
    have e2975 : evalLinear l2975 x = signedMass w 3530 := eval_mask w 3530 l2975 (by decide +kernel)
    have v2993 : Valid t2993 x := by
      refine push_valid 38 t2975 ⟨negLinear l2975, true⟩ x v2975 ?_
      change 0 < evalLinear (negLinear l2975) x
      rw [evalLinear_neg, e2975]
      exact neg_pos.mpr (hneg 3530 (by decide))
    have e2993 : evalLinear l2993 x = signedMass w 3155 := eval_mask w 3155 l2993 (by decide +kernel)
    have v3033 : Valid t3033 x := by
      refine push_valid 38 t2993 ⟨negLinear l2993, true⟩ x v2993 ?_
      change 0 < evalLinear (negLinear l2993) x
      rw [evalLinear_neg, e2993]
      exact neg_pos.mpr (hneg 3155 (by decide))
    have e3033 : evalLinear l3033 x = signedMass w 4794 := eval_mask w 4794 l3033 (by decide +kernel)
    have v3067 : Valid t3067 x := by
      refine push_valid 38 t3033 ⟨negLinear l3033, true⟩ x v3033 ?_
      change 0 < evalLinear (negLinear l3033) x
      rw [evalLinear_neg, e3033]
      exact neg_pos.mpr (hneg 4794 (by decide))
    have e3067 : evalLinear l3067 x = signedMass w 4790 := eval_mask w 4790 l3067 (by decide +kernel)
    have v3068 : Valid t3068 x := by
      refine push_valid 38 t3067 ⟨l3067, false⟩ x v3067 ?_
      change 0 ≤ evalLinear l3067 x
      rw [e3067]
      exact hpos 4790 (by decide)
    have e3068 : evalLinear l3068 x = signedMass w 4657 := eval_mask w 4657 l3068 (by decide +kernel)
    have v3070 : Valid t3070 x := by
      refine push_valid 38 t3068 ⟨negLinear l3068, true⟩ x v3068 ?_
      change 0 < evalLinear (negLinear l3068) x
      rw [evalLinear_neg, e3068]
      exact neg_pos.mpr (hneg 4657 (by decide))
    have e3070 : evalLinear l3070 x = signedMass w 5292 := eval_mask w 5292 l3070 (by decide +kernel)
    have v3071 : Valid t3071 x := by
      refine push_valid 38 t3070 ⟨l3070, false⟩ x v3070 ?_
      change 0 ≤ evalLinear l3070 x
      rw [e3070]
      exact hpos 5292 (by decide)
    exact solve3071 x (fun j => hw.nonneg _) (weights_mass w hw) v3071
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
