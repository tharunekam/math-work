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
def t3116 := AffineClosure.negative t3070 l3070
def l3116 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t3117 := AffineClosure.positive t3116 l3116
def l3117 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t3118 := AffineClosure.positive t3117 l3117
def l3118 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3119 := AffineClosure.positive t3118 l3118
def l3119 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3120 := AffineClosure.positive t3119 l3119
def t3121 := AffineClosure.negative t3119 l3119
def t3122 := AffineClosure.negative t3118 l3118
def l3122 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3123 := AffineClosure.positive t3122 l3122
def t3124 := AffineClosure.negative t3122 l3122
def l3124 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3125 := AffineClosure.positive t3124 l3124
def t3126 := AffineClosure.negative t3124 l3124
def l3126 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3127 := AffineClosure.positive t3126 l3126
def t3128 := AffineClosure.negative t3126 l3126
def l3128 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t3129 := AffineClosure.positive t3128 l3128
def l3129 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3130 := AffineClosure.positive t3129 l3129
def t3131 := AffineClosure.negative t3129 l3129
def t3132 := AffineClosure.negative t3128 l3128
def t3133 := AffineClosure.negative t3117 l3117
def l3133 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3134 := AffineClosure.positive t3133 l3133
def t3135 := AffineClosure.negative t3133 l3133
def l3135 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3136 := AffineClosure.positive t3135 l3135
def l3136 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3137 := AffineClosure.positive t3136 l3136
def t3138 := AffineClosure.negative t3136 l3136
def t3139 := AffineClosure.negative t3135 l3135
def l3139 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3140 := AffineClosure.positive t3139 l3139
def l3140 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3141 := AffineClosure.positive t3140 l3140
def t3142 := AffineClosure.negative t3140 l3140
def l3142 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3143 := AffineClosure.positive t3142 l3142
def t3144 := AffineClosure.negative t3142 l3142
def t3145 := AffineClosure.negative t3139 l3139
def l3145 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3146 := AffineClosure.positive t3145 l3145
def t3147 := AffineClosure.negative t3145 l3145
def t3148 := AffineClosure.negative t3116 l3116
def l3148 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3149 := AffineClosure.positive t3148 l3148
def l3149 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3150 := AffineClosure.positive t3149 l3149
def l3150 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3151 := AffineClosure.positive t3150 l3150
def t3152 := AffineClosure.negative t3150 l3150
def l3152 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3153 := AffineClosure.positive t3152 l3152
def t3154 := AffineClosure.negative t3152 l3152
def l3154 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3155 := AffineClosure.positive t3154 l3154
def t3156 := AffineClosure.negative t3154 l3154
def l3156 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3157 := AffineClosure.positive t3156 l3156
def t3158 := AffineClosure.negative t3156 l3156
def t3159 := AffineClosure.negative t3149 l3149
def l3159 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3160 := AffineClosure.positive t3159 l3159
def l3160 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3161 := AffineClosure.positive t3160 l3160
def t3162 := AffineClosure.negative t3160 l3160
def l3162 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3163 := AffineClosure.positive t3162 l3162
def l3163 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3164 := AffineClosure.positive t3163 l3163
def t3165 := AffineClosure.negative t3163 l3163
def l3165 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3166 := AffineClosure.positive t3165 l3165
def t3167 := AffineClosure.negative t3165 l3165
def l3167 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3168 := AffineClosure.positive t3167 l3167
def t3169 := AffineClosure.negative t3167 l3167
def t3170 := AffineClosure.negative t3162 l3162
def t3171 := AffineClosure.negative t3159 l3159
def l3171 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3172 := AffineClosure.positive t3171 l3171
def l3172 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t3173 := AffineClosure.positive t3172 l3172
def l3173 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3174 := AffineClosure.positive t3173 l3173
def t3175 := AffineClosure.negative t3173 l3173
def l3175 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3176 := AffineClosure.positive t3175 l3175
def t3177 := AffineClosure.negative t3175 l3175
def l3177 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3178 := AffineClosure.positive t3177 l3177
def l3178 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t3179 := AffineClosure.positive t3178 l3178
def t3180 := AffineClosure.negative t3178 l3178
def l3180 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t3181 := AffineClosure.positive t3180 l3180
def t3182 := AffineClosure.negative t3180 l3180
def t3183 := AffineClosure.negative t3177 l3177
def t3184 := AffineClosure.negative t3172 l3172
def t3185 := AffineClosure.negative t3171 l3171
def t3186 := AffineClosure.negative t3148 l3148
def l3186 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3187 := AffineClosure.positive t3186 l3186
def l3187 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3188 := AffineClosure.positive t3187 l3187
def t3189 := AffineClosure.negative t3187 l3187
def l3189 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3190 := AffineClosure.positive t3189 l3189
def l3190 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3191 := AffineClosure.positive t3190 l3190
def t3192 := AffineClosure.negative t3190 l3190
def l3192 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3193 := AffineClosure.positive t3192 l3192
def t3194 := AffineClosure.negative t3192 l3192
def t3195 := AffineClosure.negative t3189 l3189
def t3196 := AffineClosure.negative t3186 l3186
def l3196 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3197 := AffineClosure.positive t3196 l3196
def l3197 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t3198 := AffineClosure.positive t3197 l3197
def t3199 := AffineClosure.negative t3197 l3197
def l3199 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t3200 := AffineClosure.positive t3199 l3199
def t3201 := AffineClosure.negative t3199 l3199
def t3202 := AffineClosure.negative t3196 l3196
end W113Vega13.C08

namespace W113Vega13.C08.N3120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x8997d5be642054859318bb2,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13d0201330130012706]⟩,⟨2,0x1af259db3af8d2d64ba6ab7a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x11e41774e7b35028c8468616,0x1101001010012,[.raw 2 0x177ddf7 26 0x13d024b364b353230322d062b01287d270a1e0a161412019615]⟩,⟨2,0xe536250c744616863a7d2ec,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c020133012e012c06]⟩,⟨2,0x12669aa8f68da5941d0a74c6,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,0x37dec23f1986adf97f556d4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x3285813e40ad093e0e4b73e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x103da1a0e6042636a8699572,0x1101001210001,[.raw 2 0x177ddfd 21 0x13d013401330130012e012c022402230211012702]⟩,⟨2,0x3b6759d7cfd54843e5db6ba,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0xcfcfe176ff2d49d126ef324,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xeb2aea35a4e1a9008eb47fe,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x30a6761a145298771869a8c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0133012e06012c02]⟩,⟨2,0x77a1d4c1cfdc643fa3d3f6a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x9e7400b5a9268f72434e0f6,0x110010000112,[.raw 2 0x35f7fd7 14 0x13c020134012e012c022402030a]⟩,⟨2,0x129cd2dcb601c8e0a10ce3e,0x110010001112,[.raw 2 0x35f7f57 14 0x13c0203040134012e012c022408]⟩,⟨2,0xac640aa935e3e9d0e5c219a,0x100100111102,[.raw 2 0x37df55f 27 0x233b283614330532192c032b1e270a240a22041214033c17012e02]⟩,⟨2,0x102a5bfb8e3cb51fc050d9ca,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0xe8eb7224a304711f8db91a,0x1011011000012,[.raw 2 0x1d75ff7 27 0x12e02233b283614330532192c032b1e270a240a22041214033c17]⟩,⟨2,0xac591ebfedbb097eb1abc54,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x46c8471fbb4913f6c2a55fe,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x18f59214389fe6925608dc,0x1010020101110,[.raw 2 0x1dff757 34 0x12d0204d83902933802ac3306eb300c2b0129012604a624141f781901f018078417]⟩,⟨2,0x6488d9fe0c2e84dda25ab40,0x1000120111110,[.raw 2 0x1fdf557 25 0x19381933192d012b322402210c191618021064015015013002]⟩,⟨2,0x210dcb64f62bf3f7cd90daa,0x1001000110201,[.raw 2 0x1f7f5fd 6 0x13402013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3120.length) := [(0xd293511d1f4fb1622e9920c,3,40),(0x2ad1b8b1fb05b0355dbe83e,14,43),(0x1411407848e76c416ee4d6c4,15,45),(0x2081e64d4e2b665684d64fe4,16,36),(0x1ad1ac6706792a923101ad8e,16,39),(0x13b33cb44af48244d0a95cc,16,43),(0x80f4567bc71b7f7321b8a7c,16,45),(0x39472eaff4ace115994e2f4c,18,36),(0x29edfd656d1eb2ac0a41cac,18,43),(0x3128e94287fb41f604f26f80,18,44),(0x3c1d0eb5c7b1e0c5d7ccafc8,19,36),(0x195814578bde68e869113c56,19,61),(0x6bb24fa06697233a236e7a8,20,24),(0x2136d2b9ae9c4b73c15af5be,20,45),(0x2f4ffa62dd65044f2c905436,20,46),(0x561bc66217299fff658c3a4,22,32),(0x2345743a346062beee428798,22,36),(0x1a80db304bf78428fc5b5ef8,22,45),(0x3debc47e92070b67e10234ba,22,46),(0x17c65047cfe570808a3dc6e6,23,44),(0x1a4ecfc09ef324089915dd5c,24,24),(0x29d2951a88db753fa1a0526,24,45),(0x1a644ea6105fdf7bf84c1bb6,24,55),(0xae1e8d40ca1d341d758374,25,25),(0x1248c6d4792742de3b5278ec,25,29),(0x6f9f1432382821ffd3f398,25,43),(0x1b1ca3904fc1be671e0721f8,25,44),(0x6a2b78c4ef6f3742b24d793a,25,48),(0x15eb39f5acb2213f33c8410,25,52),(0x10b2af39c86f061eb0eae6f2,26,58),(0x7ada4743433379fb864228c,27,48),(0x4b31561d50bb78b07d8f8110,29,46),(0x8edcc1d6a782213c391329e,29,52),(0xfce08fe379e0fefa9b205a8,29,53),(0x2ca36c5c82baa3aca19ec60a,29,54),(0x828dd9b1c02faa615d4a660,30,31),(0x30d1c91a49469232cfd71e8c,30,44),(0x3a3cb8bf5de6b97cffcb613c,30,54),(0xad54a35820a46828802d040,31,32),(0x1efd03f97ec184d0bdbccfc,31,45),(0x41bcaf0ae9f9adeb99ffc0c0,31,48),(0x2661cc24015aa6e335ab6d94,31,58),(0x46b4b13baf3026a258102e1a,31,60),(0x1fb4e93832fdb0ae5af1caf4,32,44),(0x33e45a0227a3ffabf30a4e96,32,48),(0xad1389968831a6fdb78a024,32,54),(0x47b77652c53054165a2f4e0,32,59),(0x1b842861be50c87bd769a42,35,38),(0x19dd8dd9c0bf0e3486914f9,38,48),(0x14e74817c0077c0f1d5e085,38,52),(0x194e6ade247aec3a9678cbe,39,40),(0xddbe3445989e49af7229c0,40,43),(0x6b9aa064a98a5d86c26843,40,54),(0x464cfd3f9c69f7fef1c5da,41,50),(0x1badcfb999f274cd42db9cb,41,53),(0x3f15083b41755a4e589a40d,41,54),(0x6b73e75213a5cf0c0e2f97,41,61),(0x3061ef85ca45f290ad8800,42,43),(0x12727ebcc43f675cf40b820,42,44),(0xbb79f344409f80d2f2df5d7,42,45),(0x749473eda51a83da4bc3716,43,45),(0x10c9d2c7fb73e73e9db521e,43,51),(0x22058c6713447e57f959415,43,52),(0xc8ef91450e8f600ac34b4be,43,58),(0x65b179b0aaf425160cd778,43,59),(0x19c593aa5ad3fbbd2ffa625,43,61),(0x4ede15c71989309dae873a4c,46,46),(0x152b0c898af8fe5bd88f728,48,48),(0x782522832ce49b0f3b694e45,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3120

namespace W113Vega13.C08.N3121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,39007,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x282fa,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,54655,0x1121001010011,[.raw 2 0x177ddf5 25 0x53b0f3a05340530052e052d061d021802110a031415013d02]⟩,⟨2,0x22935,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3d82b,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c020133012e012c06]⟩,⟨2,42165,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,51947,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0133012e06012c02]⟩,⟨2,68106,0x20110101100,[.raw 2 0x3fd775f 25 0x13d02053b0f3a05340530052e052d061d021802110a031415]⟩,⟨2,0x196a5,0x1101001210011,[.raw 2 0x177ddf5 29 0xf3b193a143905343c23021d061902160a1304120411020e4b19013d02]⟩,⟨2,13912,0x100100111102,[.raw 2 0x37df55f 27 0x233b283614330532192c032b1e270a240a22041214033c17012e02]⟩,⟨2,67938,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3121.length) := [(11049,0,0),(21841,0,1),(20846,0,2),(21147,0,3),(21427,0,4),(20721,0,5),(21124,0,6),(21390,0,7),(20559,0,8),(21314,0,9),(21261,0,10),(21055,0,11),(21045,0,12),(11345,1,1),(20535,1,2),(21423,1,3),(21200,1,4),(20951,1,5),(21637,1,6),(21397,1,7),(20341,1,8),(21855,1,9),(21048,1,10),(21476,1,11),(21142,1,12),(0x8e9d5,1,35),(0x150bc2,1,44),(0x23600,1,46),(0x7de8c,1,48),(0x2bf22c,1,54),(0x269038,1,58),(0x334855,1,59),(10833,2,2),(21137,2,3),(21029,2,4),(21190,2,5),(21070,2,6),(21009,2,7),(21551,2,8),(20819,2,9),(21272,2,10),(21244,2,11),(21492,2,12),(10624,3,3),(21108,3,4),(21231,3,5),(21296,3,6),(21208,3,7),(21140,3,8),(21296,3,9),(21154,3,10),(21285,3,11),(21204,3,12),(42773,3,18),(0xdefed,3,29),(0x12d421,3,34),(0xd58e2,3,36),(4644,3,40),(12357,3,41),(20403,3,43),(0x75fb67,3,44),(0x216537,3,46),(0x6add6,3,47),(0x1c43bf,3,57),(0x355d96,3,58),(10775,4,4),(21252,4,5),(21111,4,6),(21103,4,7),(21072,4,8),(21211,4,9),(20948,4,10),(21170,4,11),(21062,4,12),(10805,5,5),(21231,5,6),(21093,5,7),(21516,5,8),(21228,5,9),(21019,5,10),(21209,5,11),(21044,5,12),(10688,6,6),(21196,6,7),(21007,6,8),(21438,6,9),(21105,6,10),(21363,6,11),(21285,6,12),(0x98be8,6,46),(0x1e0466,6,48),(10682,7,7),(21109,7,8),(21269,7,9),(21340,7,10),(21052,7,11),(20993,7,12),(10905,8,8),(20887,8,9),(21260,8,10),(21076,8,11),(21138,8,12),(10793,9,9),(21041,9,10),(21325,9,11),(21098,9,12),(10749,10,10),(21006,10,11),(21149,10,12),(10755,11,11),(21465,11,12),(10861,12,12),(11287,16,45),(4705,18,43),(0x7fcbb,18,45),(0x3cf27,18,58),(59078,22,45),(0x2333d,25,29),(79105,25,44),(0x32b39,25,45),(18153,25,48),(0x18cf3,26,45),(0x1e2e0,29,35),(0x42a91,29,36),(0x3ca3b,29,54),(0x8b8c0,31,45),(0x27b2b,31,60),(0x5dc6a,33,46),(15386,34,43),(0x200e0,34,58),(0x27745c,35,36),(0xaa31e,35,58),(0x40420,36,43),(0x29813c,36,45),(0x1e83b2,36,54),(0x26f9ab,36,57),(37362,39,46),(0x21e7b,39,48),(3153,43,43),(40484,43,44),(29447,43,46),(94103,43,48),(55215,43,58),(0x1b9a7,43,59),(0xfa811,44,50),(0x2f7af8,44,54),(0x11182e,44,57),(0xd9d4c,46,46),(0x42a81,46,52),(0x4823b,46,54),(0xd218d,46,57),(0x12c3ea,46,60),(0x66fd4,47,57),(97380,48,57),(0xdd8ea,48,60),(0xa92dd,50,58),(52717,52,58),(0x1af4c,53,56),(21348,54,57),(0x9e307,54,58),(6780,55,59),(0x1293b6,56,60),(0x2ea6e,56,61),(0xcd445,57,57),(0x10b674,57,58),(0x47e78,60,60),(0x1fdcb,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19910,![3,1,-4,0,-3,3,-2,-4,2,-2,2,1,1]),(1680,![4,-3,-22,0,0,12,-9,20,9,7,12,-29,-40]),(167,![21,40,-18,5,2,-8,10,6,-24,17,-4,6,-2]),(1082,![33,-7,14,-4,-20,-40,-14,14,-10,-19,34,-18,13])]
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
theorem conclusion : AffineWireTree.Solves t3121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3121

namespace W113Vega13.C08.N3123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24df2fc815c421c492548,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13d0201330130012706]⟩,⟨2,0x3a53d79f2227b180ddc7c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0xf34ab9c7c56413c6f398,0x1101001020011,[.raw 2 0x177dff5 11 0x13d02012b192701261907]⟩,⟨2,0x2c69b8f17a120b165c06a,0x1101001010012,[.raw 2 0x177ddf7 26 0x13d024b364b353230322d062b01287d270a1e0a161412019615]⟩,⟨2,0x366759b13f440ebf13a52,0x1101001210001,[.raw 2 0x177ddfd 27 0xa3d0a3c053a05360a34143319301e230419041302122d17012702]⟩,⟨2,0xff61c2eed4400051d74,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x449ae036c5bb766c3f02,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1bed14b641431cd7baf3a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x24f983b24b7b63354fd86,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,0x12b587f76f28ebac37826,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x1b91692401d3e8c7a5e78,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x1f01c97b1d946cfded5ea,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5f5f93c960996ef45da6,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x325852af80dde5a927d06,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x1e4db6fe9d4a0dbe93772,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xa003d70d66285036bdfe,0x100100111102,[.raw 2 0x37df55f 27 0x233b283614330532192c032b1e270a240a22041214033c17012e02]⟩,⟨2,0xa0532ecff38486984fa4,0x1001000110201,[.raw 2 0x1f7f5fd 6 0x13402013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3123.length) := [(0x1313b102669d049e52ca8,14,43),(0x448ae3e829ebd24e62a8,15,45),(0xe605661ff23139937d48,16,30),(0xdf7cca1b57224075167bc,16,36),(0x46a262ec9abd0c90e4ca,16,39),(0x463ef1762ea95696bbac,16,43),(0xa222f0f363bffb2245782,16,45),(0x263ced61ac2b80c870f26,17,60),(0x8357bd523351de611888,18,25),(0x96ce37ecc66c1e0d0004,18,30),(0xb3b88a1a104445433958,18,43),(0x8216eb1d792808e4bad9e,20,45),(0x3fba58477ef67447a441e,20,46),(0x1ffd3a788bc6cb2980392,20,60),(0x290b505f03b109832697e,21,54),(0x157066111dca9501d3b0a,21,60),(0xef35c8afd381c38efb32,22,45),(0xb49f853c7186a3559a0c2,22,46),(0x64224be98fe43fe2b28c,22,54),(0x4423e6fadce9819e9cb82,22,60),(0x2767745bae66436d3b816,23,61),(0x4c20402ec84ff4095bf54,24,24),(0x499fe2d28ebbe56038a16,24,45),(0x30846115a4c6d95d069f0,24,52),(0x25a0ad7fbf74b16083bec,24,55),(0x34535242b913efd3986a0,25,29),(0x11a1cc247fe32b7264470,25,44),(0x9dda3e17f1eb276bfa986,25,48),(0xff032df5d3bf9b80e08,25,52),(0x2468f00ed8de8bec110f6,25,61),(0x14e49f50ceb422b070ca8,26,58),(0x1f749bc8bdeb1760de2a6,28,60),(0xa927c97e7260acc7ec26a,29,46),(0xf453add608d2499408e,29,53),(0x504e5823d1a87b7aebe3a,29,54),(0x68cc67fc53347b594da9e,29,60),(0x173fe724de8c58ccf0e68,30,31),(0x1450e5abcdc2cf48ab38,30,43),(0xbab8eb0acb5d5f92d4fb0,30,44),(0x10983bc06cb3da34a635b4,30,48),(0xd1dfbc036469b83faf8c0,30,54),(0x7395071884fe6bf6a9296,30,59),(0x966403b47adf3119e644,31,35),(0x11ffebd51e4b39de2914,31,43),(0x1b280fcc91aa13a800a84,31,45),(0x6d8ead68a50c2cc7802e8,31,48),(0x76e4a0a9ec89d1198b1ee,31,58),(0x25ccf3e5885497784cb4,32,32),(0x9ff6d95355e3faf25d634,32,35),(0x5421bc0ea0bb969c2ac8,32,43),(0x185d8853e63f3c45bb848,32,44),(0x509e8ddd32af402b24ade,33,48),(0x72b73dffd2019a8f430d4,33,54),(0x664a3e2c78b27f9d6dd4,35,38),(0x17439029ac4b0b568324e,35,43),(0x13281032c424aa99edc47,38,48),(0xbdcd2f7589628d5b0cc1,38,60),(0x208658c71b63c973a8b2,40,43),(0x147e6d094a5c1b56061,40,44),(0x5398ef810e32f23f4888,41,53),(0xb6e011e736f1608e411c,41,54),(0x9db778f1202e8c30292,41,61),(0x1562d0d49d9ab93fe8514,42,45),(0x10e74848b2e9ad80c348,42,54),(0x85ab5134a45d9a9d2b7a,42,61),(0xa3a422bb096ae8e2c0ca,43,45),(0x8da8d4ff9dd2d72a32f5,43,48),(0xdea897740163b4b0e134,43,51),(0x18bc60ce506e1c149733b,43,58),(0x8b2420b5921c1df0667,43,59),(0x2cee2dba9a6a17168a07c,44,44),(0x44ec78e4c6c3ab217103a,46,52),(0xb15557a10af12f0436e6e,49,49),(0x9424857330810d143cc1,52,55),(0x1c8a9044ff6ed31ac00e59,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3123

namespace W113Vega13.C08.N3125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,15696,0x1101021010011,[.raw 2 0x177ddf5 12 0x13e01370130022408013d02]⟩,⟨2,0x27e42,0x1121001010011,[.raw 2 0x177ddf5 28 0x233e193b553a23340a30192e0a2d0226221d06160414019117013d02]⟩,⟨2,0x21c4e,0x1101001210011,[.raw 2 0x177ddf5 33 0x233e1e3b193a0534012b01aa2304200a1d0c19321308110c0e020d01d21b013d02]⟩,⟨2,81077,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,93093,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,60283,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,5783,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,13119,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,69259,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,90438,0x10110201100,[.raw 2 0x3dd7f5f 33 0x13d02233e1e3b193a0534012b01aa2304200a1d0c19321308110c0e020d01d21b]⟩,⟨2,0x26639,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1b53e,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,365,0x100100111102,[.raw 2 0x37df55f 27 0x233b283614330532192c032b1e270a240a22041214033c17012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3125.length) := [(710,0,0),(2143,0,1),(1572,0,2),(824,0,3),(1154,0,4),(546,0,5),(736,0,6),(1393,0,7),(1105,0,8),(748,0,9),(1489,0,10),(1392,0,11),(1412,0,12),(1339,1,1),(1731,1,2),(1051,1,3),(711,1,4),(415,1,5),(835,1,6),(834,1,7),(1261,1,8),(486,1,9),(1976,1,10),(1091,1,11),(1017,1,12),(0x37d5ff,1,36),(0x1b17f8,1,46),(0x396394,1,54),(0x1d2cf7,1,62),(628,2,2),(1578,2,3),(1042,2,4),(1805,2,5),(1418,2,6),(676,2,7),(1348,2,8),(254,2,9),(1088,2,10),(1211,2,11),(1031,2,12),(644,3,3),(1670,3,4),(1197,3,5),(652,3,6),(1308,3,7),(1238,3,8),(718,3,9),(630,3,10),(1695,3,11),(1651,3,12),(642,4,4),(1730,4,5),(1354,4,6),(983,4,7),(1109,4,8),(1308,4,9),(1027,4,10),(778,4,11),(1184,4,12),(0x1551df,4,62),(529,5,5),(562,5,6),(997,5,7),(1602,5,8),(1846,5,9),(456,5,10),(1247,5,11),(1890,5,12),(562,6,6),(1205,6,7),(1477,6,8),(2004,6,9),(1183,6,10),(1206,6,11),(1698,6,12),(0x3a8a46,6,48),(866,7,7),(721,7,8),(1793,7,9),(1481,7,10),(1254,7,11),(387,7,12),(0x18ee2,7,62),(808,8,8),(967,8,9),(906,8,10),(1207,8,11),(1342,8,12),(765,9,9),(819,9,10),(1494,9,11),(818,9,12),(1001,10,10),(1013,10,11),(1406,10,12),(946,11,11),(221,11,12),(754,12,12),(85393,12,43),(0x8910d,12,45),(0x640e3,14,62),(28267,16,43),(47620,17,62),(1924,18,43),(5654,19,43),(0x73a34,19,62),(0x2ed71,25,29),(0x2bb10,25,52),(86711,25,57),(0x25b07,25,60),(39800,25,62),(5281,29,43),(0x4011f,30,62),(0x88ff0,32,36),(43440,33,46),(25535,34,43),(0x35a6f,34,45),(0x6adff,34,54),(0xc1cb4,34,56),(0x65a0c,35,46),(0x54784,35,54),(0x175615,36,44),(0x3f620,36,45),(0x1141d6,36,52),(0x39e2e,36,54),(0x6a778,39,46),(0x2554f,43,48),(18417,43,51),(10446,43,52),(85508,43,54),(68202,43,58),(0x1e6e8,43,60),(49817,43,62),(38072,45,45),(0xf1389,45,46),(0x35d74,45,49),(0x19ce9,45,53),(0x146c12,45,54),(0x48dd1,46,49),(0x95fcd,46,52),(0x2784f,46,54),(89788,46,55),(12389,48,55),(0xe962b,48,56),(0x8a86b,48,57),(25202,48,60),(0x1cca1,50,55),(0x7e90f,52,55),(0xd5267,53,58),(0x5229f,53,60),(0xb0030,54,54),(0x1efbe,54,58),(0x1c7d9,55,58),(0x553af,55,59),(0x6c280,56,58),(0x5cb0c,57,62),(0x3aec7,58,59),(0x6e904,58,62),(0xcbc1f,59,60),(95370,59,62),(0xa0c89,60,60),(0x4340c,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(660,![11,9,-26,14,-10,40,26,7,-11,-35,-9,22,-34]),(273,![22,-16,-19,27,-26,-6,18,-10,-13,36,40,-40,-29]),(161,![12,28,-5,-40,-12,-12,4,10,6,20,-1,10,-23]),(861,![5,-13,-17,-9,-7,-26,10,5,-14,36,39,-40,4]),(229,![12,6,-17,10,-16,-4,3,25,-20,-3,11,24,-40]),(378,![20,40,16,-2,-10,-19,-10,-10,1,-27,23,-8,7]),(3163,![12,-4,-2,12,30,10,-40,18,-33,-9,-8,-23,5])]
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
theorem conclusion : AffineWireTree.Solves t3125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3125

namespace W113Vega13.C08.N3127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4ff7d9c17cca3fd082,0x1121001010011,[.raw 2 0x177ddf5 27 0x193c193b373a19311930192d012b161d02160c11020d5517013d02]⟩,⟨2,0xc53c26badafb20ba22,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x54f5a1c90574f89a98,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,0x6a2a61eb3beb73eba2,0x1101001210011,[.raw 2 0x177ddf5 29 0xf3b193a143905343c23021d061902160a1304120411020e4b19013d02]⟩,⟨2,0x1de03d9f901b3d7870,0x1001010111210,[.raw 2 0x1f77577 10 0x13f013c013706013602]⟩,⟨2,0x295e4f5295d27b0f14,0x110101000201,[.raw 2 0x35ddffd 10 0x13602013f013c013706]⟩,⟨2,0x84997f11ec1aa1ed60,0x110010001211,[.raw 2 0x35f7f75 10 0x13f02013c0137013606]⟩,⟨2,0x315ef2e15bfe320874,0x110010001112,[.raw 2 0x35f7f57 11 0x13f02193c012b012a1907]⟩,⟨2,0x2fe7a63807948af838,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x1976479f3984d1f66a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2d39fc17edda8d378,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13d020f3b193a143905343c23021d061902160a1304120411020e4b19]⟩,⟨2,0x61bb613fbf0a0f896,0x1101001211001,[.raw 2 0x177dd7d 31 0x233f413c283b193a0f3619300a2e022b4623121208115f17013e0139012d06]⟩,⟨2,0x7ae7a1d23ca79084e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5f5bb1e3b6767bf34,0x1010210101100,[.raw 2 0x1df775f 8 0x13d020c04013902]⟩,⟨2,0xd6ddc462308d457de,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3127.length) := [(0x2660f0afaf930b54bbc,3,48),(0x259b1fdb925903f90f6,3,58),(0x60e353471aad213198,6,48),(0x185c4b804a69f5cf212,12,45),(0xdc7ddac9e21904fede,13,60),(0x6975959ba18fa046aa,14,45),(0x4725b131f2c460a73c,14,57),(0x8cc931b14faacc49ca,14,63),(0xe36ac88aac915c6234,15,60),(0x3e5b8522c20b964cce,16,43),(0x243a8163a0c56587c1c,16,45),(0x5761af4c09f8840cea,17,59),(0x1d9ea36c857c6738042,18,45),(0x1bb9015c999f546deec,19,57),(0xa5d88f965021d81cf4,19,58),(0x233b5c96916b4e60,24,24),(0x9fc8eb14d1e3dab6a,24,55),(0x151697b3448b16e484,25,32),(0x2e785169509bdf5fa,25,43),(0x1b1bc1f0c5f4ca9650,25,56),(0x3c5722fff80b52e842,25,63),(0x363783e18be9952ca0,29,36),(0x8298311cf7fa993fe4,29,46),(0x1f267853ce6ddde80,29,50),(0xc99c36230eacf63504,29,63),(0x9ae6fe79ff3019a5bc,30,57),(0x178019ef7084fe09ee,31,44),(0x2f41e1f19cb10e521c,31,57),(0x82ad8866b738cb7794,31,63),(0x191e86d8493d9f8421c,33,48),(0xacfb517239ab04384,34,43),(0x23aeba864546451b6f0,34,54),(0x4722c62b402697f49d0,35,36),(0x19ba2e7307178c11542,35,54),(0x3a51f831f366cacb4,36,43),(0x45285a4a43c88f6278e,36,54),(0x1d3bdba2ec2cbfb25b,38,60),(0x21b9acff15a747721,40,60),(0xfed93afb592c47f79,42,45),(0xfcdb6e8170cc1a13d,42,57),(0x60dec617503633ab0,43,43),(0x1c08268aee7062b766,43,46),(0x65d6176c34ba82018c,43,48),(0x46f9068a749832c29,43,57),(0x696ead2d90f412a9bb,43,58),(0x3212ed5efa80432897,43,59),(0x65d012c1364a3e2dd0,43,60),(0x275e8682397c22d7cec,44,44),(0x9352919fcdc572178f,44,48),(0x18b2124e40a510b45e8,44,54),(0x197b164617d956ecfb7,45,51),(0x9a85fa81b354c2625e,45,54),(0x4ca7207fe5e7bc5249f,45,58),(0x1d26a357a3c6eff551c,46,46),(0x1bb63a1c9598b220ecd,46,47),(0x4f9e4052d38ae5c0de,46,48),(0x3afaed1f696e5362d78,46,55),(0xc797cbff4c70957166,46,63),(0x11660ebd49ebd20e7c2,47,63),(0x79729a9cf873651c67,48,48),(0xec6c9c40c6db14fa36,48,56),(0xb7c0fe4914242c2989,48,63),(0x24b60c2814eac4a3ed,50,58),(0x19b393b87c0dcf7851,51,51),(0x1aadecfa72f7b7cde20,51,59),(0x1e615acc56162b6a52a,52,59),(0x1316cf643a80ae7e317,54,57),(0x6f695d588c94451638d,54,58),(0x103aac7d6147b832453,54,63),(0x1de4325a1df25ffcc35,56,63),(0x82860140eef7378549,57,57),(0x4a5e354b10941c74ce0,57,58),(0x3f56b513d77d697df6,58,58),(0x6a25edf44f508f5537e,58,59),(0x381abcdb2c6ed4d6a33,58,60),(0x197f34f451b3c91ce27,61,62),(0x1ecd1db82fb5beaef0,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3127

namespace W113Vega13.C08.N3130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,79906,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,98103,0x1121001010011,[.raw 2 0x177ddf5 26 0x3c41233c1e3b5a3a05333c31053001260c1d0a12019615013d02]⟩,⟨2,2478,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x34e6a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,64282,0x1101001210011,[.raw 2 0x177ddf5 32 0x1e412d40373b1e3a012b1e230221081e04191c1302120211020e01871b013d02]⟩,⟨2,57484,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020c04013d02]⟩,⟨2,8783,0x1101201011011,[.raw 2 0x177dd75 10 0x139020c020306013e02]⟩,⟨2,63481,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,2030,0x1001101210000,[.raw 2 0x1f5ddff 29 0x13f020541143b0f300f2d012b2823462204210220121f021602103c19]⟩,⟨2,30238,0x1001210101100,[.raw 2 0x1f7775f 22 0x1350201963a062b012902ac240a213c1e781d03db0f]⟩,⟨2,95945,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,16296,0x101201010011,[.raw 2 0x377ddf5 8 0x13902013d020c04]⟩,⟨2,3878,0x110010021111,[.raw 2 0x35f7f55 31 0xf41053d0f3b19380a3305310a300f2d022b021d021802100a031e1b013f02]⟩,⟨2,0x22c9f,0x110010201111,[.raw 2 0x35f7f55 29 0x541143b0f300f2d012b2823462204210220121f021602103c19013f02]⟩,⟨2,13859,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,63171,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x14002013802]⟩,⟨2,40888,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x14002413d4b3b032b0a271e1e1c1d021c021b1e10020f019b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3130.length) := [(906,0,0),(1654,0,1),(1722,0,2),(2018,0,3),(1887,0,4),(1926,0,5),(2114,0,6),(2333,0,7),(1682,0,8),(2385,0,9),(1908,0,10),(2050,0,11),(1580,0,12),(569,1,1),(1708,1,2),(1936,1,3),(2013,1,4),(2164,1,5),(2062,1,6),(1653,1,7),(2090,1,8),(2431,1,9),(1628,1,10),(2586,1,11),(1854,1,12),(0x270b5c,1,48),(0xdf997,1,54),(0x747ba,1,58),(1011,2,2),(1903,2,3),(2105,2,4),(2310,2,5),(1862,2,6),(2167,2,7),(1912,2,8),(1451,2,9),(1784,2,10),(2054,2,11),(1270,2,12),(954,3,3),(1996,3,4),(1901,3,5),(1964,3,6),(1906,3,7),(1921,3,8),(1927,3,9),(1915,3,10),(1911,3,11),(1889,3,12),(0xaa70b,3,15),(0x6b69a,3,16),(0x41f44,3,25),(0x2bb19e,3,44),(0x2c27a,3,45),(0x16280e,3,48),(0x716ed,3,55),(0x152488,3,56),(0x3a7f43,3,58),(0x859d5,3,62),(986,4,4),(2055,4,5),(1847,4,6),(1488,4,7),(2243,4,8),(1746,4,9),(1769,4,10),(1991,4,11),(2435,4,12),(1110,5,5),(1602,5,6),(1595,5,7),(2250,5,8),(1035,5,9),(1884,5,10),(1866,5,11),(2062,5,12),(1037,6,6),(1429,6,7),(2372,6,8),(2557,6,9),(1670,6,10),(2130,6,11),(2606,6,12),(1205,7,7),(1637,7,8),(1934,7,9),(2571,7,10),(1761,7,11),(1637,7,12),(1276,8,8),(1809,8,9),(980,8,10),(2628,8,11),(1406,8,12),(1667,9,9),(1983,9,10),(1687,9,11),(2643,9,12),(1454,10,10),(1202,10,11),(2040,10,12),(1897,11,11),(22,11,12),(2171,12,12),(0x333ec,12,43),(21018,13,43),(26774,18,43),(0x21669,18,59),(0x1a3f3,19,59),(17167,20,59),(0x195e6,24,46),(0x319d8,24,59),(82960,24,64),(0x28658,26,59),(13491,29,43),(0x63e38,29,59),(33171,33,46),(0x491f9,33,48),(48501,34,43),(0x3a4d9,34,56),(0xad8b0,35,58),(0xbd2fb,36,45),(0x149589,36,65),(0x2e28d,39,58),(1775,40,43),(22780,43,46),(9238,43,58),(655,43,59),(43732,43,60),(5590,43,64),(29516,43,65),(0x72777,45,48),(0x65925,45,49),(0x12b288,45,51),(0x9d43e,45,53),(0x6369b,46,49),(0x18e10,46,56),(0x34f29,46,59),(0x183332,46,65),(0x9d01c,48,56),(0x24ebe,48,65),(0xec85d,49,59),(36315,50,58),(0xb3440,52,58),(0x863d8,52,59),(46697,54,57),(0xbbe1e,54,58),(0x1b3c6,56,57),(0x23870,56,64),(85681,57,57),(0xc07a2,57,58),(0x1fa933,58,59),(0x6f924,59,59),(0x18970b,59,60),(0xc516d,60,63),(0x7c836,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![10,40,4,0,-2,-15,-7,-5,12,-3,6,-12,10]),(50,![18,-16,23,0,-20,-9,-40,-23,13,-14,24,8,26]),(3597,![18,40,8,0,-10,-18,3,1,1,-5,7,7,-15]),(0x20c67,![1,2,1,0,0,0,-2,-2,0,-4,2,3,0]),(706,![4,12,-8,0,0,-8,-2,-8,-20,5,27,-23,40]),(2834,![6,10,9,0,-8,-3,-13,5,-2,-17,12,31,-40]),(1916,![12,40,2,0,-3,-14,0,-10,-9,-15,21,-4,23]),(878,![18,-4,-10,0,-17,-30,5,31,-23,40,20,-11,-12]),(913,![8,32,-19,0,10,-19,35,-24,22,38,-34,40,-7])]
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
theorem conclusion : AffineWireTree.Solves t3130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3130

namespace W113Vega13.C08.N3131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x145ab9b58f0550ce4c3980e0,0x1001010120110,[.raw 2 0x1f777d7 28 0x1370202ac4101963a019630062b01280a213c20781d04d80302c513]⟩,⟨2,0x4f1f87528f73e3de13028e26,0x1001010101112,[.raw 2 0x1f77757 32 0x13202030403f44102933a19360293300c2b0128012664246e2001dc1d04f115]⟩,⟨2,0x2c45e0bc880c791cde9dd254,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x2093cae9584990e7d315dd02,0x1001010101102,[.raw 2 0x1f7775f 31 0x1410134013201300403020b01963a062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x5bf4770842d73bb1bcdf0c3a,0x110201010011,[.raw 2 0x35fddf5 22 0x1963a062b012902ac240a213c1e781d03db0f013502]⟩,⟨2,0x225e1cb56e2099d13b18c4e6,0x110201011001,[.raw 2 0x35fdd7d 41 0x2ac4101963a019630062b01280a213c20781d04d80302c5130141013f013e013b02390131012d020f]⟩,⟨2,0x9b443e477a59c759c2db8e,0x1101021010011,[.raw 2 0x177ddf5 16 0x141013a01390137013002030c013d02]⟩,⟨2,0xab68358d797e0b4c70798d8,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x47be1f7313a34186263027c,0x1001010110002,[.raw 2 0x1f775ff 35 0x23412d3f233b2d30142e0f2d042b5022021d04190818080d5f1901390136012d020308]⟩,⟨2,0x352379fcf8b67a2a881aa058,0x1000120111100,[.raw 2 0x1fdf55f 21 0x1e41193a012b02210a1e02191618020f3c11012f02]⟩,⟨2,0x9f7d1edf29b1fe0b02f194e,0x1001010100102,[.raw 2 0x1f777df 32 0x1410134013201300209053c283a142c012b14271e240a1f101d02106e035015]⟩,⟨2,0x144a46427ac3d0dc98bc21a2,0x1001010210001,[.raw 2 0x1f77dfd 35 0x23412d3f233b2d30142e0f2d042b5022021d04190818080d5f1901390136022d012c08]⟩,⟨2,0x531b5117102f9c760a76736,0x1001010210011,[.raw 2 0x1f77df5 33 0x32410a3f323b0a300f2e232d032b3c221e1d16190618060d5f190136012d012c06]⟩,⟨2,0x379e390319bd82020d3116ca,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x19a0b573a8faf3589fc6c74,0x110210001111,[.raw 2 0x35f7f55 31 0xf41053d0f3b0538053605310530052d012b041f0a1d04101403191b013f02]⟩,⟨2,0x3b3bd8129ae38b221e53f1a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x7ebfb480bedcb3d20182b04,0x111021000001,[.raw 2 0x357dffd 27 0x130021941193c193919381937192d022b0421041904180e103c17]⟩,⟨2,0xb685a1ef1e4fc0922014a24,0x120101010001,[.raw 2 0x37dddfd 32 0x3f44102933a19360293300c2b0128012664246e2001dc1d04f115012d020904]⟩,⟨2,0xedc32b3a87c13ff5f5f60e6,0x111011000002,[.raw 2 0x3575fff 29 0x1300219410a3c1e39053605340a33232d012b0621021d061604132319]⟩,⟨2,0x4088897e384d9e3864c2c90,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0xa9dfb28574d1fe8e63ecfba,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x14e3de6b3d71c65a8a92db72,0x111001210011,[.raw 2 0x357ddf5 34 0x643b042b01290488233c20141e019a1d141c14192816141514131e0d03b31b014102]⟩,⟨2,0xe5cdbd79e825a44138eabc,0x20110101100,[.raw 2 0x3fd775f 27 0x13d02193c193b373a19311930192d012b161d02160c11020d5517]⟩,⟨2,0x5ac6217d866e2763a8b07754,0x1000210101100,[.raw 2 0x1ff775f 26 0x14102012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2ea13c7500c28c20f0cd094c,0x110101001102,[.raw 2 0x35ddf5f 31 0x13602030432410a3f323b0a300f2e232d032b3c221e1d16190618060d5f19]⟩,⟨2,0xcec7060f7f55c8d3cedb29a,0x1011011000012,[.raw 2 0x1d75ff7 25 0x12e020541193b19360a330f2c022b14270a22022104122815]⟩,⟨2,0x56fed2ac8b2f44d1f5e566e,0x100100111102,[.raw 2 0x37df55f 25 0x541193b19360a330f2c022b14270a22022104122815012e02]⟩,⟨2,0x527531593668bf35e35e794,0x110010200111,[.raw 2 0x35f7fd5 32 0x373e4b3b0a3a053937361e32372f192d062b6e23101e101d1a10018c1b013c02]⟩,⟨2,0x313d0f8c4347ca15cdf07ee4,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13102013d013a012c06]⟩,⟨2,0xdc1439ed167441acf579dc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xf3b238c91f09ad07d9ec126,0x1110021000001,[.raw 2 0x15fdffd 16 0x141013a013006013d01390137020308]⟩,⟨2,0x8ea1d0564bf1ff244325930,0x2100101111000,[.raw 2 0x37dd57f 10 0x141013a012c06013102]⟩,⟨2,0xae599904575b54f0a3b2f5c,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x23412d3f233b2d30142e0f2d042b5022021d04190818080d5f19013802]⟩,⟨2,0xa7444f8954b4207e43668dc,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x1400139012d060f3e5a3d283b28334130192c022b0a20061f061d041b1e10019b19]⟩,⟨2,0x21ee2bd60ea03e8067081466,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x14002413d4b3b032b0a271e1e1c1d021c021b1e10020f019b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3131.length) := [(0xad233bc1ca2c292831c931e,3,38),(0x2bb99d972383fb9dc3f7f83c,3,40),(0x4399eef45984cb9893bf3344,13,59),(0x3b0d95228846047b6c6b9170,14,14),(0x188fc63fa7610cbe1362005e,14,45),(0x823bff7048bf68ef5999d4ae,14,58),(0x65b7410df516a106f1b89f0,16,33),(0x54fc6a96e17521e3d07bdfe,16,43),(0xc72498f08a4eb5e36e145ea,16,51),(0x2a0c83b34a1a2f7c0cb42394,17,19),(0xd545e248098cf06bd88026,18,43),(0x4fff1faa2b6dbbd033008c70,18,58),(0x14b8585455a65700547b39ac,20,62),(0x1899049a9ef422b93484bc16,20,65),(0x2fbbd0f81b9fcd6631ab642,21,46),(0x5e6e5ae2333190d897816e8c,21,48),(0xf4e8d53e0ae05b7825cc16ce,22,45),(0x7bec08a97ef8040d046bee22,24,63),(0x23a40335922a54cd7d0e90fa,25,48),(0x2d56bc115cac3d42ecf1905c,25,52),(0x2519fc843c9e37ff7257c63e,25,59),(0x10404acefae96e4baed013858,25,64),(0x59535cc71a091921811c8126,26,58),(0xf14bb7be2be0a3c4a82a7cce,26,59),(0xe4ff0e0e4f7dd045082aaa94,26,65),(0x1beb80af566c709da948185c,29,29),(0x14d1334ebb4fdbcd2c8ec798,29,32),(0x915861e29c3153592882479c,29,44),(0x16e393d4d2cdea1c456aee43a,29,48),(0x65af7f9c3f8d566ac68f4500,29,62),(0xd0a3fa1de6915c6234856ac2,29,63),(0x1f1110850cb0f0b8ced8d1f0,31,32),(0x229ab00b44bb08e8e9087ef8,31,45),(0xd48c1abb43e8436e8f0ba,31,56),(0x253775f661f7cfeb45e95dd6,31,58),(0x782e7892d42fe6cbc54685e2,33,58),(0x160ebc5511bc10376821b034,34,43),(0x485451204a91ef08f252aa6a,35,38),(0xc8098d5f504774ead2a2e6c,35,40),(0x17f828766787f86d0422003,38,57),(0x967d21f50b83d2d6dc0b7f8,38,59),(0x4b34e4b3d2dbc86ecd8657b,38,64),(0x75774feade9361088cc28b59,38,65),(0x1a71546723fec7e546e2295,40,43),(0x6582e3f19db7a6ac7b5f802,40,44),(0x12dc8407c2b7a0364c25e93d,40,48),(0xe3b6735bcb25de5888960fe,40,59),(0xae1c7785a79476a4efe523b,41,57),(0x1af18b6e429949f4fb3bc10,41,59),(0x27fb19ae6155a65d3dde53d1,42,45),(0x1002893fe57bf58fba78e9d,43,43),(0x4dd36d66be26645f0bec0b0,43,45),(0x153bf7666668e3bb1c16f858,43,46),(0x1578421de19e010f984acc2d,43,58),(0xa289ba7248b14f8416a428a,43,60),(0x1381c0d4d4c3cad206d2c222,43,65),(0xcb8c71b0cc92e537f221e415,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3131

namespace W113Vega13.C08.N3132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xa1c3a7ff004be1e85c2bf78,0x110210001111,[.raw 2 0x35f7f55 23 0x29340082b032a281f0a1b281628120a1002ac11013f02]⟩,⟨2,0x234532d62ea37bcd4b83ee10,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1721db3357c0f1e2b7ef8558,0x110210000111,[.raw 2 0x35f7fd5 11 0x1940012b012a1907013c02]⟩,⟨2,0x84c44ec37598508dc79ea98,0x112010000111,[.raw 2 0x35f7fd5 10 0x1400134012f06013c02]⟩,⟨2,0x9017a72e6d7520dd3ee8d90,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x60b0684180c86be4aa52680,0x110210001101,[.raw 2 0x35f7f5d 32 0x64404b364b3519334b30062b01280a1f0a161410640301af17013f0139012d06]⟩,⟨2,0x6634785154580dfa6927fd8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x147ec657766e210bcd972270,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13f02029340082b032a281f0a1b281628120a1002ac11]⟩,⟨2,0x50161e1f6fd766ae5c208a8,0x1001101120000,[.raw 2 0x1f5d7ff 28 0x13f026440323b2330232d062b0e211a20061f141a06161a0d019617]⟩,⟨2,0x2022b092586258cf2f3397e8,0x120101010001,[.raw 2 0x37dddfd 40 0x1964001963f643d193c01c83a0196367d30642c0b2b01286424141d0a1003901b0131012d012c06]⟩,⟨2,0x4bc87a47c948c13c0685f98,0x110101001112,[.raw 2 0x35ddf57 33 0x1390136012d0203080540193f0f3b0a351430052e0a2d022b0a22021904101e17]⟩,⟨2,0x1c0c16409d9c0e741103d878,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x540193f0f3b0a351430052e0a2d022b0a22021904101e17013802]⟩,⟨2,0xbd2147e6029e4ecaa1d9ef0,0x1121001010011,[.raw 2 0x177ddf5 27 0x193c193b373a19311930192d012b161d02160c11020d5517013d02]⟩,⟨2,0xfca2a3ca53577c696144228,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xc8985fc5219f0aea8fa88d8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x129f23cae4d17d792be5c388,0x120100111100,[.raw 2 0x37df55f 29 0x14400a3d0f34233314301e2d0f2c012b0a220c200c1d04143c19012e02]⟩,⟨2,0xa18abbfccc6abb03ca49570,0x1001010101112,[.raw 2 0x1f77757 38 0x13202030401964001963f643d193c01c83a0196367d30642c0b2b01286424141d0a1003901b]⟩,⟨2,0xc3d6c6ae42af98528d778b0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x140013c013406012f02]⟩,⟨2,0x1dc184d95cddb394c4441e0,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f020140013c013406]⟩,⟨2,0x7988d083018c2196545d5f8,0x1201001110001,[.raw 2 0x1f7d5fd 31 0x323f323b233a19360a340a332d30022b4623041904130e120411731b014002]⟩,⟨2,0x26620dc80e708655d817c78,0x1001010210001,[.raw 2 0x1f77dfd 33 0x540193f0f3b0a351430052e0a2d022b0a22021904101e1701390136022d012c08]⟩,⟨2,0xc57e2e66550647955fa2998,0x110101001102,[.raw 2 0x35ddf5f 26 0x1360203043240323f4b3b322e062b012964221e190a14019613]⟩,⟨2,0x596e921cbbbdcbe7d9161e8,0x1101001210001,[.raw 2 0x177ddfd 31 0x323f323b233a19360a340a332d30022b4623041904130e120411731b012702]⟩,⟨2,0x2298c731aee132c85b9f8b8,0x110101201100,[.raw 2 0x35ddf5f 28 0x136012d012c063240323f4b3b322e062b012964221e190a14019613]⟩,⟨2,0xdd26d4108bd022342abd9a0,0x20110101100,[.raw 2 0x3fd775f 27 0x13d02193c193b373a19311930192d012b161d02160c11020d5517]⟩,⟨2,0x3cd6fc7616edf48e50590c0,0x110101211000,[.raw 2 0x35ddd7f 10 0x13d013a012c06013202]⟩,⟨2,0x23e9b73a9cfafa352c6cfc8,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0x27fecd847a966ec2f2f87c0,0x1001010210011,[.raw 2 0x1f77df5 28 0x3240323f4b3b322e062b012964221e190a140196130136012d012c06]⟩,⟨2,0xa90dffce1a48d094aaedf38,0x1010010201101,[.raw 2 0x1df7f5d 39 0x643b05a33603db3503db300d8b2d2e2b06282817281601aa12141109b0170140013f0139022308]⟩,⟨2,0x47240e5c20e8bedaffe6bb8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x4cb33c0f9df3a985c883c0,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩,⟨2,0x5d00c46a95b39a169fdf3b0,0x1010210100100,[.raw 2 0x1df77df 12 0x13e013a0135060139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3132.length) := [(0xb2dc5f82956f055a2cc1de8,3,40),(0x3b7b2b5a0449cbf972d38da,13,43),(0x24b81f3716e3ddaae1a1a3c8,13,59),(0x659f4c74c96d90f9113205a8,14,46),(0x4172f0692ca7aecf886997e8,14,49),(0x22ddf3aae36fba521aa72858,14,50),(0x32bec50c89cd42e074699720,14,58),(0xec48841d861d5a8936bfa56,16,43),(0x2a424fe0324ae853c97c1090,16,45),(0x40ce7320d177cafe48fe8910,16,59),(0xd8a01af33c9c09e5841bfc0,17,19),(0x58ab97013502fc0787296008,17,51),(0x133f13bff1525fc8bb3d5458,17,63),(0x28e7f70d5d5b908f6c5d1060,19,59),(0x13a5ccd5e9ff2d79d84c9928,20,45),(0x25875ab18cea00484397a8e0,21,62),(0x343d20d94a9c2046ea77f12,22,43),(0x8325e12d0393a327ac899840,22,45),(0x13a664863ee05e4c3b10f578,22,48),(0x75fe9c588fc220c5cc883d8,22,58),(0x294f4b0f0aa0d9fe5b6521e0,22,64),(0x19b7e7ed4f30217cd5743580,24,35),(0x563cd9731227f3dcd45d7528,24,45),(0x9256c8f810eb310e4278f00,25,29),(0x1b9dee00de656f9fedb19020,25,48),(0x2828f94ac430dd6449a6080,26,58),(0x8f916127c80ca9392f571f8,27,48),(0x42e0c0a57b4e4f8147f32030,28,48),(0x422f44d398b12d8cca2a8048,28,63),(0x1b50b5929d7462bb3168780,29,29),(0x186f4c893346f688c5ffd220,30,62),(0x6a15d41d8ef03a9efc25b9c8,30,64),(0x2a474fd11ac9a6ba21ab4a2,31,43),(0x6c6c3ec7f0c57be8e2606d28,31,45),(0x61af427e6392b799148067b8,31,48),(0x23337ddf3447e522e5ffb9b0,32,64),(0xae7d1c657c3d792be028428,33,54),(0x28069dfa9c5a82cb97001e70,33,58),(0xc9a27ab62205056b044f5f18,33,64),(0x6962a8fb9bb9f3588ef5e60,35,41),(0x234c61486dce44174da9f774,39,62),(0x613ad567af06295d75c06c,40,43),(0x301a842d201d6289934c8e8,40,45),(0x8023249c3c1b83577ca268,40,48),(0x7b63d64f7a4b94d63abc898,40,64),(0xa44edd767aec2a8814e695,41,43),(0x2e86af2a5711bd96fbd76a8,41,57),(0xdb33e0c28bec34df02bbff8,42,45),(0x1698bccbdd9fe0ed7c58d18,42,55),(0x2d5d8abf09386df68d60894,42,58),(0x4b623ff1edbc2c670395a18,42,63),(0x1a1ddea8168001d71885c988,42,64),(0xf42a11cbb8680f88adf047,43,43),(0x1a5e195e8efe82171a15384,43,45),(0x46f08abf2a61d10e08e0f7f,43,46),(0x81f4ec864f7a01656324dbf,43,47),(0x266bc9d831e1168a4f00280,43,58),(0x24003777ddf995ff0bff9880,51,51),(0x18f2ea73634e774aadfdd038,62,62),(0x67141634db5646a655754038,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3132

namespace W113Vega13.C08.N3134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x391638c3f8fe504058,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2163e7dd40711e2654,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x65a08aa1a0ad5a194,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12e02013c0134012c06]⟩,⟨2,0xab9600cb4b352d608,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x454b69d66c36330de8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xf72acbb756bc9596,0x102100111100,[.raw 2 0x37df55f 10 0x13c0134012c06012e02]⟩,⟨2,0x164cfd90a3abda706,0x120100111100,[.raw 2 0x37df55f 29 0x193c053b0f341e331430192d0f2c012b14220e20081d06143c19012e02]⟩,⟨2,0x1326f980d95b433d60,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3606474a97318ce6b2,0x110101020001,[.raw 2 0x35ddffd 25 0x193c323b193a193619331930192c012b012964130137020304]⟩,⟨2,0x1d1f3b5392d610d014,0x1121001010011,[.raw 2 0x177ddf5 14 0x13a020904013c013b0135022308]⟩,⟨2,0x3ccfa26b344264c80,0x1101001210011,[.raw 2 0x177ddf5 16 0x13a0132012c06013c013b0135022308]⟩,⟨2,0x1820bd57bd299c63c,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13c013b0135022308013a0132012c06]⟩,⟨2,0x163f85f91ba0c2d4e,0x110101021001,[.raw 2 0x35ddf7d 31 0x2ac3c02ac3b01963a019630062b01280a213c20781204d80304f115013702]⟩,⟨2,0x17fc666e41d08217a8,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x184d1107520989f89e,0x110120001110,[.raw 2 0x35dff57 21 0x13c02193619351930192d022b022628190a126411]⟩,⟨2,0xb5a9a4ce9e5efbab8,0x10210101100,[.raw 2 0x3df775f 16 0x13c013b013502230801390133012e06]⟩,⟨2,0x9a6d0f017aa2e02e8,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x144f0214eedbcd15e2,0x1001021110001,[.raw 2 0x1f7d5fd 21 0x193619351930192d022b022628190a126411013c02]⟩,⟨2,0xadafde92eeb34e7f6,0x1001201110001,[.raw 2 0x1f7d5fd 28 0x5f3b28351e34052e012a0a2316190a14101316120c11019b17013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3134.length) := [(0x246b6c9e8fc16768378,1,58),(0x62ace8201bb159f6c0,3,16),(0x63b5089744df1daed4,3,18),(0xa1409afb94d9957040,3,25),(0x5ded3774b6491c3350,3,36),(0x30e236cc5b5bdcfc90,3,43),(0x21120ac0c36e27d936c,3,48),(0x664d36f5dd39eac576,3,51),(0xe49f0cd99a107354a,14,45),(0x1084df47534669db4fc,14,46),(0x1eef90b4834735cb04,14,60),(0xc8412369769d1418d8,16,45),(0x2354192053a835256c,16,60),(0x30cc7d3ec72daa546c,17,36),(0x544803fba1ed0ef1c,17,51),(0x6f7d3a560062972e8c,17,58),(0x2fe450ac3a171d1aca,22,45),(0x1f5bc4f142e0456b78,22,60),(0x1ccf42cc742c58e134,24,25),(0x877e6bb0cbbc0800,25,29),(0x2d49628cefe9b139a,25,43),(0x382f853342cfc10386,25,44),(0x53bd319aa335d6ba4,25,52),(0x10b1fbfeadc2666ef8,29,50),(0x1113dd9bd6c305be36,29,54),(0x40a44edd6f67c9489c,29,57),(0x72d10d59c8c8e47d66,29,60),(0x38d0928f273fe43cc0,30,60),(0x8a26472c9822df9132,31,45),(0x8bc2913aa2ac4c8ce,31,48),(0x2451469740061ae3fe,31,60),(0x447dd1dcfd7b87168c,32,60),(0x6afa51c3e5d1573f5a,33,46),(0x3533c54774e5972492,33,48),(0x12bb194dcc459c3ec0,33,58),(0x22aeda3461842e39b4,34,43),(0x129143b63ea9bcaab08,34,59),(0x2150dfe0b2d6951cb6e,35,48),(0x2ff6279d6ddb58d9af8,35,59),(0x729f1b394acb7f676,36,43),(0x11ccce576a12a3810b4,36,52),(0x19fbd861e05252d0b4,39,48),(0x813e32479edf46e5cb,39,59),(0x104c608412318ef7a5,42,45),(0x151b46fd638c07e456,42,60),(0x8f18a1b3879e154,43,43),(0x141e8565fae40c49bd,43,45),(0x3e475d181aa2b5d477,43,46),(0x17dfe94bf14a41f3b2,43,48),(0x26e7fd53a4be02a50e,43,51),(0x19c9d243fc73709d5b,43,58),(0x213e9a83bf0d8037e0,43,60),(0xc66b5eb29253e49dc2,45,46),(0x7cf694f0aa9ae2142a,45,49),(0x7b72dd711b04233136,45,54),(0x15fda3774c075bc0c6,46,46),(0x7412d75f01d027aaa3,46,49),(0x9eed42d570027c2317,47,48),(0x1b01f8429c6dd68afe2,47,59),(0x22555cc6af7bce5c55,48,54),(0xc0b77c3e2ceb0151cb,48,57),(0x6420cad2655eb7a73d,48,59),(0x10e9e01dca7739193d9,48,60),(0x4fabf3dba27ecab66,49,54),(0xc968a75d0aa4f06eec,50,52),(0xcb3f9f02a68a7ccbca,50,55),(0x15d261e1d8ef84568e7,50,58),(0x568920f27b2e32d3c6,51,51),(0xc681bf44017df2c3f6,51,58),(0xb350753726fcac23a7,54,54),(0xf5dbfb56a7a557352,57,58),(0x1b2bd270a96a6acc2f6,59,59),(0xdcb1a9df37fda616eb,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3134

namespace W113Vega13.C08.N3137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x16040a53725e2ccf22f30,0x1101002010011,[.raw 2 0x177fdf5 12 0x13e02013b01380135022308]⟩,⟨2,0x2a0774784ec790a60c268,0x1101001010021,[.raw 2 0x177ddfd 6 0x13e02012702]⟩,⟨2,0x1460dd4f3601f2a4e6ded8,0x1101001010012,[.raw 2 0x177ddf7 26 0x13e024b364b353230322d062b01287d270a1e0a161412019615]⟩,⟨2,0x89e3428a51942d5c7afcc,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13d0201330130012706]⟩,⟨2,0x2f962921a3c5082ca744c,0x110101020001,[.raw 2 0x35ddffd 33 0x2c53b01963a02c53303c230062b012904a6243c200a1f781d079d150137020304]⟩,⟨2,0x592b6daf058a5d320918,0x1001010121110,[.raw 2 0x1f77757 33 0x13702030402c53b01963a02c53303c230062b012904a6243c200a1f781d079d15]⟩,⟨2,0x7998ffcefc9d55747f914,0x120101010001,[.raw 2 0x37dddfd 33 0x2c53b01963a02c53303c230062b012904a6243c200a1f781d079d15012d020904]⟩,⟨2,0x9a6413769a487862391e8,0x1001010210011,[.raw 2 0x1f77df5 12 0x13d0222040136012d012c06]⟩,⟨2,0x9443db816e9499e267110,0x110201010001,[.raw 2 0x35fddfd 35 0x2c53b01963a02c53303c230062b012904a6243c200a1f781d079d1501390135012d06]⟩,⟨2,0x2016db5478d5880bebbc0,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13c020133012f012706]⟩,⟨2,0xd43ae8236c84fbfb44a8,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x24c89d871b8a3cf431ce8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x76446ebe77ad1c0c4b6c4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3889035d83adb515b2200,0x101201010011,[.raw 2 0x377ddf5 24 0x139023c3b1936553505330530552d01280c100a0f018c13]⟩,⟨2,0x2d25121f91faa4e903e50,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13c02013802]⟩,⟨2,0x514ba3295519c6215b7b0,0x1001010101112,[.raw 2 0x1f77757 33 0x13202030402c53b01963a02c53303c230062b012904a6243c200a1f781d079d15]⟩,⟨2,0x3e78a7f8d0fc57a4ef94,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0xd9dd26ea40e40f79f110,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x39d3465572e5feedf8028,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x2a1c273d5106130114dc8,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x13e013b0135022208013802]⟩,⟨2,0xe3da9db7cec34150fdc18,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0xebf45f5d729fb174c1a4,0x110101000102,[.raw 2 0x35ddfdf 10 0x13602013d0222020306]⟩,⟨2,0x4c7438a855e3c889ba180,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13d0136012d06012c02]⟩,⟨2,0x86f00993b8665397c3a14,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x45cce7a693fbcb6ebd2e4,0x11011020011,[.raw 2 0x3d75ff5 12 0x13b0137012f020308013302]⟩,⟨2,0x35fada99e55f67c0d0338,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x47111c25dc062c7c55850,0x110101001102,[.raw 2 0x35ddf5f 10 0x136020304013d022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3137.length) := [(0xf467a5c1de1911720f02,14,43),(0x11e73953c7403efb255d10,14,49),(0x60f3cf51fb8162ec6c948,15,45),(0x113af9dd7e5545cbd2bf38,16,16),(0xf48bf056501ec06a9950,16,32),(0x1a2dc88eac33a779c0978,16,43),(0x5055c55f1b5ed19889dd8,16,51),(0x754bdc55fc0daf316db4,18,43),(0x1705d4138a9570fbd8012c,18,44),(0x26fcee5b50c08b9721f88,20,20),(0x11c84679cfbe7d34ecc78,20,24),(0x4b9a9b89bf54073f9f6b8,21,59),(0xece331c6af7d819c78424,22,45),(0x24324545543377de3cd3f4,22,46),(0x1359ea5f1cbe4e0937c88,22,49),(0x209e17d38cd41f5382e10,23,29),(0x4b9a9b89bf54073f9f6b8,23,62),(0x2f0e3d4358e4fcba5c03c,24,45),(0x594e908193a075f05e818,24,55),(0x146f8cd40484b0ee18a238,25,29),(0x4bb29d55c0aca58ea720,25,60),(0x10d8c0c936feb8089a00b0,27,48),(0x13026bd98dbcd94380ae00,28,48),(0xe711024194c898c64df50,29,31),(0x52a8b113746b5f829b4fc,29,46),(0x28949ff800062a336ee7b4,29,59),(0x362a621d0ae84741dbcbfc,30,48),(0x7773bdebc2b32f6c924e0,31,31),(0x17e36549ccca424d14750,31,33),(0x1b0331904bb33f6b97519c,31,48),(0xc46a8c27d189b425f1140,31,58),(0xaf4fe69402a5255590ac8,32,51),(0x16d1e1c4e667c4efd776d4,32,54),(0x4818bedb4ce10d357e91c,33,48),(0x7f6158db90cc801d48c50,33,54),(0xd1a933c1f52d8bffbbac,35,40),(0x7c529b601c509823ce5c,38,45),(0x507b4626d34f2f724d484,38,53),(0x1b98d5b477bd51e331b84,38,54),(0x394f53736b92abc792958,38,59),(0x3f03e31ba436bb56b605,40,43),(0x221cf519b9fcfd323a046,40,44),(0x6ca1161607da701ab14ee,40,45),(0x97fa52268f08ac5cbe86,40,59),(0x1d4a1bdf79d797d3aa19e,40,62),(0x25355bfed2c18519768a8,41,44),(0x4e7187b869bf74f20704a,41,48),(0x5f45b3a7b45100d514754,41,53),(0x29d0d6f73018da7ca08b2,41,54),(0x1fa2d932b9f3efcbf5a14,41,57),(0x38cad2fa4cbfaae739c0,41,59),(0x2497808d0359a1860c1e0,41,62),(0xa9fcd9d9cdd34044ce308,42,45),(0x15cc308cc9ecc4d4f85f4,42,55),(0x3463d288c385f1d4f4530,42,59),(0x4639d3725febb1c1ef5e0,42,62),(0x41bce9e2c8cada894e10,43,43),(0x5ddba343aad8999ac39e2,43,45),(0xb484664bd1f0d56ec5acf,43,46),(0xb25656699c140373e6885,43,48),(0xf32dd05d2d3f2e12b96f3,43,51),(0x222e85c5cec9e76801f7a,43,58),(0x421eff298c348490728bc,43,60),(0x6b712ef4d1aa5b3d1f08,43,62),(0x202be5034252ea398f47f0,49,49)]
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
theorem conclusion : AffineWireTree.Solves t3137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3137

namespace W113Vega13.C08.N3138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4dd46dc,0x1101201010011,[.raw 2 0x177ddf5 10 0x1390133012e06013e02]⟩,⟨2,0xab6308,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x65b494,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x83b7dd,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x72fe2bc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x120eb5f,0x1101001210011,[.raw 2 0x177ddf5 10 0x13a0132012c06013e02]⟩,⟨2,0x3b5d60e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x8b5af33,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13d0136012d06012c02]⟩,⟨2,0x1467a0f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x326a048,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x3d8c8e9,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d0133012f06013e02]⟩,⟨2,0xa6dfd1c,0x110101020001,[.raw 2 0x35ddffd 33 0x2c53b01963a02c53303c230062b012904a6243c200a1f781d079d150137020304]⟩,⟨2,0x24c958,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x546fb7f,0x20110101100,[.raw 2 0x3fd775f 8 0x13e02013a020904]⟩,⟨2,0x6128bc,0x110101001102,[.raw 2 0x35ddf5f 10 0x136020304013d022204]⟩,⟨2,0x260a9d,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x2d01784,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13c020133012f012706]⟩,⟨2,0x1abcdd,0x1001010110012,[.raw 2 0x1f775f7 10 0x13d0222040136020304]⟩,⟨2,0x4dab360,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3138.length) := [(0xd417a,0,0),(0x1a847d,0,1),(0x1a8580,0,2),(0x1a84be,0,3),(0x1a8231,0,4),(0x1a82a0,0,5),(0x1a8174,0,6),(0x1a8627,0,7),(0x1a810a,0,8),(0x1a80f6,0,9),(0x1a82f2,0,10),(0x1a832f,0,11),(0x1a83f4,0,12),(0xd4068,1,1),(0x1a8567,1,2),(0x1a8093,1,3),(0x1a821a,1,4),(0x1a856b,1,5),(0x1a835d,1,6),(0x1a827a,1,7),(0x1a7e11,1,8),(0x1a861b,1,9),(0x1a8105,1,10),(0x1a8086,1,11),(0x1a872b,1,12),(0x4ba3dbee,1,48),(0x3b1c15a6,1,58),(0x21c97fd3,1,61),(0xd42a0,2,2),(0x1a7f2e,2,3),(0x1a824b,2,4),(0x1a8058,2,5),(0x1a839c,2,6),(0x1a81b3,2,7),(0x1a842a,2,8),(0x1a8306,2,9),(0x1a82d0,2,10),(0x1a8433,2,11),(0x1a8284,2,12),(0xd3ff1,3,3),(0x1a85a9,3,4),(0x1a84ff,3,5),(0x1a84d0,3,6),(0x1a7f87,3,7),(0x1a82f7,3,8),(0x1a898a,3,9),(0x1a7f3a,3,10),(0x1a823a,3,11),(0x1a83c7,3,12),(0xbb3ab,3,16),(0x1136d92f,3,18),(0xe86b32e,3,25),(0x23d20dc8,3,34),(0x32b334f4,3,36),(0x10936564,3,44),(0xc089dfc,3,46),(0x1cd36ee1,3,48),(0x9a05a821,3,57),(0x49c606b6,3,58),(0x5368ba69,3,61),(0xd4241,4,4),(0x1a8551,4,5),(0x1a81d3,4,6),(0x1a84c6,4,7),(0x1a80a3,4,8),(0x1a82cd,4,9),(0x1a815b,4,10),(0x1a82f6,4,11),(0x1a84f5,4,12),(0xd40bd,5,5),(0x1a82a6,5,6),(0x1a842f,5,7),(0x1a85a8,5,8),(0x1a82b2,5,9),(0x1a81e4,5,10),(0x1a85d1,5,11),(0x1a809c,5,12),(0xd4172,6,6),(0x1a842d,6,7),(0x1a83ce,6,8),(0x1a80e6,6,9),(0x1a8542,6,10),(0x1a82d3,6,11),(0x1a8252,6,12),(0xd4181,7,7),(0x1a7f4b,7,8),(0x1a8b23,7,9),(0x1a7ccb,7,10),(0x1a81e2,7,11),(0x1a8519,7,12),(0xd41e8,8,8),(0x1a7fd6,8,9),(0x1a889e,8,10),(0x1a7fad,8,11),(0x1a8374,8,12),(0xd40ed,9,9),(0x1a8220,9,10),(0x1a83d5,9,11),(0x1a82ae,9,12),(0xd43bc,10,10),(0x1a822d,10,11),(0x1a8080,10,12),(0xd40c9,11,11),(0x1a869d,11,12),(0xd4166,12,12),(0xcbdbb8d,12,43),(0x37fc714,14,46),(0x492ac4e,14,61),(0x139a57,16,43),(0x4d32c0f,17,61),(0xa0347,29,43),(0x24d8ae9,29,48),(0x145cab03,31,58),(0x37f2abd,33,46),(0x3cffc60,34,43),(0x1418a082,35,53),(0x527972c0,36,45),(0x72b352c,36,52),(0x184aa689,36,55),(0x1ea9c89,43,44),(0x2f4e1b9,43,45),(0x453a59c,43,48),(0x217bca3,43,51),(0x16794ca,43,58),(0x1ac6c4c,43,59),(0xdbda1e,43,60),(0xb17452c,44,59),(0x149c2a8d,45,45),(0xd44264c,45,48),(0x3de95eec,45,49),(0x1737d1de,45,51),(0x57aad80a,45,53),(0x55b0f5de,45,54),(0xb0e1f9a,46,49),(0x188ce284,46,52),(0x158001fd,46,55),(0x7d477d6,46,57),(0xf7cf398,46,58),(0x3bc74ab,47,58),(0x3b6c8d8,48,51),(0x1bcce4b0,48,54),(0x26ed4501,48,56),(0x328e085f,48,59),(0x12657c8c,49,58),(0x38ffed74,49,61),(0x10de201b,50,61),(0x1f86b386,52,61),(0x4c4846a,54,58),(0xa22f25b,57,58),(0x73e117d,57,61),(0x44309e4,58,58),(0x5b81bf,58,59),(0x108750ea,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1368e56,![1,1,4,0,-1,-3,1,0,-1,1,-2,3,4]),(0x23058,![4,-40,-3,-11,3,35,5,-17,-33,30,-14,-28,28]),(0xdb821,![19,35,40,-24,-18,-31,-5,10,-2,-19,4,13,2]),(0x1cf981,![1,-13,4,-10,-11,-7,2,-7,25,0,20,-19,-40]),(39153,![5,11,-8,-7,-12,-9,14,23,-11,40,-11,-15,-6]),(0xccbbb,![10,-10,9,40,-19,9,-32,37,-37,-17,28,-24,-8]),(0x9a2e1,![12,8,40,-32,-15,-17,-20,-3,0,-4,-1,4,38]),(0xf46a5,![9,2,-3,7,16,13,-10,24,-36,27,-40,0,17]),(0x70f699e,![2,1,-1,-2,-3,-3,1,4,-3,2,3,1,-3]),(0xa6ed7,![18,4,-18,-40,11,-11,19,-30,23,40,-22,7,-9])]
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
theorem conclusion : AffineWireTree.Solves t3138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3138

namespace W113Vega13.C08.N3141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x489d71d20c924cf0f69e7a2,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13f0137013606012c02]⟩,⟨2,0x44b1c1a5ea3334a8b8f94c8,0x110101020001,[.raw 2 0x35ddffd 39 0x193f193e02f73b01963a3239193602c53303db30072b022904a62450206e1d08811b0137020304]⟩,⟨2,0x28f5d39c581b7f61d5aa204,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040137020304]⟩,⟨2,0x1cfdaec61d4d77b1ff54478,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x638b6dfe9d1fecc10abc7c8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3192bfb939a31f02629bfec,0x110201000111,[.raw 2 0x35fdfd5 18 0x1390136012d06013f013b01370135012c0a]⟩,⟨2,0x53365d0c09222c4a6179f70,0x1021011000011,[.raw 2 0x1f75ff5 24 0x12e02193f503d1937012b2020161d0c1a0a180c0f018713]⟩,⟨2,0x26a7516155cecf70a2f6e30,0x1001010121110,[.raw 2 0x1f77757 39 0x137020304193f193e02f73b01963a3239193602c53303db30072b022904a62450206e1d08811b]⟩,⟨2,0x16d376653fa1505bde65a20,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x1dc51750f981a581a64a7c0,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x64e4e05c4a853fbe9eb6b1c,0x110101001102,[.raw 2 0x35ddf5f 33 0x13602030402ac3f019637019632062b012904d822781d0a1a01f0197818079d15]⟩,⟨2,0x29bb9f4858d960e609b1a02,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x355626d6a752d84cccd5340,0x120100111100,[.raw 2 0x37df55f 24 0x193f503d1937012b2020161d0c1a0a180c0f018713012e02]⟩,⟨2,0x17b16d2b9a2eabef918c38,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0xdf62980ba4db8363422944,0x110201010001,[.raw 2 0x35fddfd 41 0x193f193e02f73b01963a3239193602c53303db30072b022904a62450206e1d08811b01390135012d06]⟩,⟨2,0x7fa4d25eb16cc1db9fa9f0,0x1000120111110,[.raw 2 0x1fdf557 27 0x53e323919381e334b2d012b0527322402210e1916185517013002]⟩,⟨2,0x22db79ddfa0e6261a86f268,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x72a00fa2854de2e444da36c,0x1001010210011,[.raw 2 0x1f77df5 35 0x2ac3f019637019632062b012904d822781d0a1a01f0197818079d150136012d012c06]⟩,⟨2,0xdc5473d09e3b2cf1c46648,0x1001210111000,[.raw 2 0x1f7757f 18 0x13f013b01370135012c0a01390136012d06]⟩,⟨2,0x1850923270192787acc3810,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x43034fc19be9c6caa52b10,0x1021011010001,[.raw 2 0x1f75dfd 15 0x192e012b01261907013d0139012d06]⟩,⟨2,0x4a8bd9a918062e05a717f8,0x1000100111102,[.raw 2 0x1fdf55f 31 0xf3f0f3d373c0a3b2d39143650352333462d032b1e240e210a035a1b012f02]⟩,⟨2,0x53b0dfe54dce7ac7e839e8,0x100100111102,[.raw 2 0x37df55f 22 0x4b3d4b3332324b2c062b012a1e1f0a1a019611012e02]⟩,⟨2,0x54da917f04359976aa6130,0x1001010120110,[.raw 2 0x1f777d7 37 0x1370204d83f01963d05ee3b01963003c22c0c2b0b28062601e6213c1f781102ac030bc319]⟩,⟨2,0x2a7bfd1faf0e41ca909928,0x1101001210001,[.raw 2 0x177ddfd 27 0x53f0f3c053a053905340f33143014230219041304112817012702]⟩,⟨2,0x106d7013066a1a1dc73cd08,0x110110201100,[.raw 2 0x35d7f5f 35 0x3a93d039030102b012801aa1e0a1b0a1a01a01801a0100a0f06d215013c0139012d06]⟩,⟨2,0x4d198cfdc2ca860d1837a0,0x110110201110,[.raw 2 0x35d7f57 29 0xa3f233d0a390a37192f012b0a27141e061d061a0a1810105519013c02]⟩,⟨2,0xf72507e8a1adc3df5f87c4,0x1001200110001,[.raw 2 0x1f7f5fd 18 0x13f013d013c013b0139013701350e013802]⟩,⟨2,0x10db14068d533f709d42bac,0x1110010001012,[.raw 2 0x15f7f77 14 0x13f02013b013801340132012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3141.length) := [(0x1a5a8ffa49c7221d363e718,3,38),(0x6a88c551fa287698805054,3,40),(0x77f80351d3615222c2191c,3,41),(0xc76e1edd6e609a0022d098,13,25),(0xacabc26839bafa6f4a26e8,14,14),(0xa39a009a3974e9623e9c854,14,46),(0xdfc47fd1eeeb144c99e2214,14,63),(0x2af2370ddc3340acaec6a90,15,63),(0xf6484b292c40b6603d5238,17,17),(0x35da418aa83fd24c2c6f6a8,17,19),(0x76b5c1063e63d7b547823b0,18,58),(0x3402867eb492dd49907df8,24,25),(0x2d049d22df164d0953370f0,24,26),(0x2d4a77d02029746d18e7eac,24,45),(0x5ad9434b92567aa915ea0d0,24,50),(0xbeae55ac7ac5c0ca2c33c4,24,55),(0x29bf580fcef0db6bda26088,25,29),(0x1dd1dda298dc2e08a76cc0,25,40),(0xb528174df12506953e0e67c,25,60),(0x313ca51dee407219e6fc0ae,26,55),(0x16bf009e4269d783ec550b50,26,63),(0x5115e34bca8824b838d1a80,27,48),(0x76c3652e115952a37a8b288,28,44),(0x166fe3966d189f9747501b8,29,30),(0x45726b6e122bd07d5e6d380,29,31),(0x87fa434b89ee9462ad56f58,29,47),(0x58a37c99191e64a45be5e7c,29,48),(0xc03357c0333dd465bc48a94,29,57),(0x1ceb20025e6bc4d2f686bbcc,30,61),(0x356401994515a4f89f26478,31,48),(0x5a77088f9bb7da7d6b4bc00,31,63),(0x25763a08e8a49672867ce20,32,44),(0x1322d28bdb410ee1ddf975a8,32,59),(0x71d8049288dc7636b90c24,32,61),(0xc650f66adab97805fdd202c,33,54),(0x6b5eaa60f931a798068c4c4,33,61),(0xb59a560d8f84d1cfa6e4da8,33,63),(0xdd4309237b247cfe663785,38,44),(0x1483874d8d8abe36177f4e4,38,53),(0x77abb2a9ac79d79c812906,38,57),(0x6224f2942b07bfda1cb836,38,60),(0x4cd1bfd15002c02a32e5d6c,38,61),(0xc37ae2a3d4f544e22ee8c6,38,63),(0x4b33e31c5a0453982bda0e,40,45),(0x84807d445fd2365e660fa0,40,48),(0x16e222dd78d9e94600db6b6,40,59),(0xe63027c738ac9406916d66,40,63),(0x8e12a2a7606b5b938ab8d2,41,60),(0x16f4ef713add1dafbd6e864,42,45),(0x919162661eaf15185b20ae,42,49),(0x682bd0df27e73f616f3f15,42,55),(0x33b0e127eb7f446aae6ca2a,43,44),(0x1b3c82267d5289b38a59962,43,46),(0x6b8fdea3c7870b045adad4,43,48),(0x3529dc5cf547f88dde07902,43,55),(0x483df601c248459122117c,43,58),(0x13f58c0fff89a49b8ef2bb2,43,59),(0x375258186d9c138d51302ac,43,60),(0x5e7af27164e043218755c92,43,61),(0x41dfd65995d8f9970dde2b2,43,63),(0x83531c6f6ec27031a152473,44,44),(0x2fc7f61d7b40eca506208b9,50,55),(0x173a457517682935a8c7843a,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3141

namespace W113Vega13.C08.N3143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5e46bc75e5f4d503a2b2,0x110101020001,[.raw 2 0x35ddffd 29 0x19402d3b053628332830052c012b28240820121d020f73170137020304]⟩,⟨2,0x830e22be236d94b3414,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x370bd95628df755ef846,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xc7bbe24f6b3cf6bd6ca,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x16b021ac8d995afa49e0,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0xc572a0578fc03afe7ba,0x110101021001,[.raw 2 0x35ddf7d 34 0x783e3c3d01b43b5a3a5a30782c062b01280a210c20181f181202e80303811b013702]⟩,⟨2,0x23b08c40805a44ed0472,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2a3f82029f159268134,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e02193e6e3d1937192d192c032b01261820181d0e1a0e0f01aa17]⟩,⟨2,0x276cd317d059bd82bb96,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x594d5a76dcb659d9d70,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x8009096e3ded0f1bc76,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x11668323c2ff6d7c0526,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0xd63370e29c994d8585c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x962ac9b72aac35a7fd6,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013d02]⟩,⟨2,0x73f1fcb3954a1de730e,0x110112001110,[.raw 2 0x35d7f57 6 0x13802013c02]⟩,⟨2,0x5bf672a8f2b184dfd82,0x110110001112,[.raw 2 0x35d7f57 29 0x1e3e193d0f390f35192f022b05270e1f041a0216021404104119013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3143.length) := [(0x299172cee1faf7c652e8,3,18),(0xdf79866869e4f21a55c,3,19),(0x2c295d73c5610dd448e,3,41),(0x191b8c267f7ab9191666,3,43),(0x35856df575a1b74ce46e,3,51),(0x7e5a77de990485d980b2,3,58),(0x30ca672eaba360783026,14,54),(0x85aa53f55f98538eb524,14,57),(0x7e4e22aef50aa0f76fa0,17,64),(0x17fad929232878f6211e,18,45),(0xaf2047f5a4f359038e6,20,45),(0x941bfd1d683cecf01c,20,59),(0x52941509b6bc9bdc1298,22,64),(0x23a16100c76167d9a1c,24,43),(0x38521dfaa5fcc0d5e4c6,25,58),(0x3674eb167d1648921c82,25,59),(0x21b238893404f948194,25,62),(0x1238c12dd14b44e9b19c,29,47),(0x4027ca7aa724bbfac3ee,29,57),(0x8e92ec620047a67ed066,29,59),(0x4048657ecdb81ccd2c6a,29,61),(0x4421209d0a770e6a42,30,46),(0x30879a461c74191b3a04,30,59),(0x1a428cc7fc9f3369b42,30,61),(0x2f24d9c3bf2d7ef11ce0,30,62),(0xc464322b29cb73414b16,31,45),(0x3f0e4f7a89be2555eaae,31,48),(0x1d5c8ae9ff6ef516e78c,31,61),(0x930a50c401b4489aaaaa,32,61),(0x3c893243538f9c81ba9a,33,64),(0x1832f3f468455b064b2c,34,43),(0x100b03126865ed34fc150,36,58),(0x38bdb18505cdf44eb499,37,59),(0x7022f00f23f0c318f15,38,61),(0xeaca145ad283dec487a,38,64),(0x12561080718be46f9bca4,39,48),(0x597313cb518969cdfa5,40,61),(0x1a56d138ec7d4a8c7d53,42,45),(0x155ca93fa61f2149cc,43,43),(0x17ffffe461b0e9084a1,43,44),(0x14d600b7402f969538e3,43,45),(0x114e75ae22e0adb059cb,43,46),(0x1a5f8cef9121ab3de123,43,48),(0xdc1de777418ef671d11,43,58),(0x442967a87837741ea13,43,62),(0x1168fb4fb63f8dbfcbc2,43,64),(0xafac2bdb09113aeb45da,44,44),(0x4d2b02b8ade70dc50ea1,44,59),(0x9affdf5f0e073a0ccd25,45,46),(0xc6f3bbf36accb6e3fe74,45,49),(0x9513cf0e2e12c565098c,45,54),(0x3909ceae6c4b0bef21a3,45,62),(0x19c1af590b5bb3147b9f,46,47),(0x23a1ec49f38b5979d30b1,46,48),(0x1d51be94fada25ca5e434,46,56),(0x2a640fb10093a264cb9,46,59),(0xb0d25cf7a43e64a04a5,47,48),(0xe3a391b7b6903ac6159,47,49),(0xb5b9e7c6fbb293494ca0,48,48),(0x3f9be7a104d7e76fd06a,48,53),(0x195b9499aa26650ac06dd,48,57),(0x13d447ea46ade9785551c,48,61),(0xd770c11e892f0a2b3b4f,49,64),(0xad957a08457bbae18a3e,50,58),(0x1da5232ebac9359da57ab,53,55),(0x6082dbd3f3c4fbc311b6,54,54),(0x135aa47cbd780bee40a6a,55,57),(0x1067b80377cfa25114ef6,56,57),(0x6575321d7e848f4e2aa2,56,61),(0x4740d7471b6b9189373f,58,60),(0xab6f6cb9b9121fcc7efb,58,64),(0x7c8aac8a98a931afdf46,59,59),(0x110e36e7fdc18b84e1458,59,61),(0x40e60a14abfdaae395e2,59,63),(0xdba73f5854d713d6aa9c,60,60),(0xac96bc8ed680ee40a74d,61,64)]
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
theorem conclusion : AffineWireTree.Solves t3143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3143

namespace W113Vega13.C08.N3144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5bd86da8edd927da5f0,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x10e5bc438ce8bd387718,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1464d2ea284b3fc2ffc2,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f020140013a013506]⟩,⟨2,0xc3c4a57794b4cddce6c,0x110112001110,[.raw 2 0x35d7f57 6 0x13802013c02]⟩,⟨2,0xe80b284ede20ec0aac2,0x110110001112,[.raw 2 0x35d7f57 29 0x1e3e193d0f390f35192f022b05270e1f041a0216021404104119013c02]⟩,⟨2,0xf911ac2984a031473f6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x140013a013506012f02]⟩,⟨2,0x4c33010cb3b7311db68,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x24e4d6b8cd67271bedc,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x9d9cc51ddf0f6018b3e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xac924fb0e99a4fe3a90,0x20110101100,[.raw 2 0x3fd775f 16 0x1400130012d022408013a0131012c06]⟩,⟨2,0x1b276bf2729efa6742f4,0x110101020001,[.raw 2 0x35ddffd 33 0x2c53b01963a02c53303c230062b012904a6243c200a1f781d079d150137020304]⟩,⟨2,0x72a680c844c5452489a,0x110101021001,[.raw 2 0x35ddf7d 34 0x783e3c3d01b43b5a3a5a30782c062b01280a210c20181f181202e80303811b013702]⟩,⟨2,0x9ef2d953fb044b5c184,0x1121001010011,[.raw 2 0x177ddf5 16 0x13a0131012c0601400130012d022408]⟩,⟨2,0xa2cabde7db23c1e186,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x113c07d7dd9e069e97c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x2beda3a28e57e7ea1aa,0x1101001210011,[.raw 2 0x177ddf5 16 0x13a0132012c0601400130012d022408]⟩,⟨2,0xc095023b2174a5e0ba4,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x13c027d407d2f052b361e021d021c021b041a6810020f028915]⟩,⟨2,0x3392e09c7762acfb38c,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13c020304013d0137012f022408]⟩,⟨2,0x9ee655ede829916fb8c,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3144.length) := [(0x54e283b0219aef06f04c,3,14),(0x64a490df4411aaef2b48,3,17),(0x2543eafadc9117df1aa0,3,31),(0x1318efce164d68bf95fe,3,38),(0x1eae94aeda4de6a8bc30,3,43),(0xca59c836c36a16e0c128,3,62),(0x22f61e196a6d6204c600,14,46),(0x7e96c4e06cd18f4376e,14,50),(0x34f82a8f9a2109c25f0,14,54),(0x37c4ebeeb65442da1fd2,14,57),(0x13d96c28d6672e53f6e,15,45),(0x2b4cc86cf6dd7079584,16,43),(0x593445ca681e66d9258,16,45),(0x47c2dbdb789b8f4fd48,16,48),(0x426197dee9b98cc48d54,16,58),(0x176e2e584668c004ba3e,16,59),(0x1868d77393d93cf058aa,17,57),(0xc7b3b04a1b9bb7fb4c,18,43),(0x421581da137f1de5bdc6,19,58),(0x45be2a7fac7cb2362ac,24,45),(0x4cbe9d24a243c82f24,25,43),(0x3ec452f01cfc5f805d4,25,59),(0x9f3983d7921f2f47364,25,64),(0x22be0fd3c2240fb43278,29,48),(0x7d50cbeb27ad3dde9e72,31,45),(0x78fbce45514a96d0862,31,62),(0x13e0999a9370687727fe,32,61),(0x10508822f2704bbe7b70,33,62),(0x3d26ea36250bcdec5fe,34,43),(0x3ce297ac33922e9993ee,36,58),(0x31307e940c20fdc430990,36,64),(0x2606e57d7f830b682f2,39,48),(0x3811f24e152de3c79fb,40,45),(0x439b0bda50ee572ab29,40,61),(0x6da61ae6172abcf696f,42,45),(0x20211126609736a559,43,43),(0x1bdc9c146f2f1f3b428,43,45),(0x7a954325ba9020c2405,43,46),(0x74be36dfa21fd1b03dd,43,48),(0x91e7bbe9dc8f41ea0ed,43,58),(0xbf5525f486a50f287c,43,62),(0x4de3e6c29b4dcc07662,44,44),(0x6ca2eca4b9be62f3c237,44,59),(0xee38d37452b8ff61100,44,61),(0xaf38412c4a4935f1fa5e,45,48),(0x8611bbad38f6c8ebbd35,45,49),(0x591a163f8c9f342661ea,45,59),(0xfd1a0c15f6911a8e1cb,45,62),(0x119a28b74d373880f203,46,55),(0x45baf7bb125ea377733e,46,56),(0x753aa5b73534cbd6a0c3,46,58),(0x4d8932c479df26b4e1c6,46,64),(0xb24e8b445e2e9e065c15,47,48),(0x4dd43a12fbae9ba6594b,47,59),(0xb708789406146b48b249,48,57),(0xbe7acce610c316f348d8,48,59),(0x1924acfdb873bf2cbea0,48,61),(0x263e2ad130431cbeca0e,50,54),(0x6dceeccf923357e81415,50,64),(0xfaa6bc2214114723f18,51,60),(0x4bff6a49307c620ef68d,53,64),(0x7b4b06879bd37e4d8ad6,54,54),(0x4f38cf5d8160b7d414d2,54,58),(0x46d9970cac3403121860,54,62),(0x81cb7dcf503b161f8fe7,56,57),(0xa7ef8336e41a9effab2e,56,61),(0x8aff835b39e574fbbad3,57,58),(0xfaa85dc575d80b95dc45,57,64),(0xb37e67fbbddf8db2c03,58,61),(0x522ef66372e62950e30,58,62),(0x892299bf74fe7d1a22eb,59,59),(0x7ec7e25be1802b08df56,60,60),(0x4c7bdb93049e3279567e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3144

namespace W113Vega13.C08.N3146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x828e16b704b8a9bedf2302a6,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x93172ab6299c1a162d27b9c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x7212dc1c7ff443194b2e2130,0x1110001020011,[.raw 2 0x15fdff5 32 0x13a02053f373e373d0f3941380f37322f0a2c022b1927061d0a1a461801911b]⟩,⟨2,0x9488dafd928d865be8c16188,0x110021010011,[.raw 2 0x35fddf5 31 0x503f193b143a0538553714332d30052c012b3c2406200a1d02105a1b013502]⟩,⟨2,0xbab2652c2a5af8c11363b90,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩,⟨2,0x8e5d0e2119fb25d633f518d8,0x110101020001,[.raw 2 0x35ddffd 38 0x193f02f73b01963a1938193602f73303db30072b022904a6243c2001821d0881190137020304]⟩,⟨2,0xcc1f6eb0b3fa6ea12201be4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x406e9cf7e29ddc45d749fa26,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5c32dd59a92bd9bd12ad8f38,0x100102111100,[.raw 2 0x37df55f 10 0x13e0138013306012e02]⟩,⟨2,0x47e27a5161846f2093cc09c6,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040137020304]⟩,⟨2,0x3778ba3710b025072647a55e,0x110021010001,[.raw 2 0x35fddfd 18 0x13f013b0137013301300a01390135012d06]⟩,⟨2,0x122c64a46924e41b1c73d6466,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3f053b053705360a33052d0a24021908181413012f02]⟩,⟨2,0x67685d9f2ec42c3d39e38e8a,0x1110010001112,[.raw 2 0x15f7f57 31 0x13f01330131063c3e053d1e3b1e390535012a19270a180217021308125a17]⟩,⟨2,0xa7836497cb175643fbd150c0,0x1100100121100,[.raw 2 0x17df75f 29 0x133024b3f323e193b193832371931192e192d012b01261e1d14186419]⟩,⟨2,0xd4de06a85eb1e8809d93e788,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,0xd0077c1b99053c54e19be224,0x20110101100,[.raw 2 0x3fd775f 18 0x13f013d013b013701350a013a0131012c06]⟩,⟨2,0xca2a0e25dee79a86e4ff33b4,0x120011001011,[.raw 2 0x37f5f75 34 0x13f0201c83d7d3b5f3a0182375a341e314b2e01261e25261d361822141a1101fa1b]⟩,⟨2,0x12b0603a9b76192cef644b308,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x288cadaf77150653b9a216fe,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13102013e0138013306]⟩,⟨2,0x7fa97551eaf9b0c902be921c,0x1121001010011,[.raw 2 0x177ddf5 18 0x13a0131012c06013f013d013b013701350a]⟩,⟨2,0x4e2bdd114e35ecb6d481b6a4,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x90df149b50ce48d8be76a682,0x101201010011,[.raw 2 0x377ddf5 24 0x139023c3b1936553505330530552d01280c100a0f018c13]⟩,⟨2,0x39f8f6a33c1495160d0cb4,0x1001010121110,[.raw 2 0x1f77757 38 0x137020304193f02f73b01963a1938193602f73303db30072b022904a6243c2001821d088119]⟩,⟨2,0x2b7e5ac024eb1d7ea2147554,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x8c1f58359776efb84978bd4,0x1001011210001,[.raw 2 0x1f75dfd 38 0x1fa3f02933c323602ac3519333230192d162b092a01281626028e19079d19013d0139012d06]⟩,⟨2,0x1371e59d52ec2c88e9e8dc22,0x110112001110,[.raw 2 0x35d7f57 6 0x13802013c02]⟩,⟨2,0x4182a299b89264fbc6876ef6,0x10110201110,[.raw 2 0x3dd7f57 17 0x12702013c013a013301320130012c020d]⟩,⟨2,0x482f2ed1f9cf7cbda71fdec,0x110110201100,[.raw 2 0x35d7f5f 35 0x3a93d039030102b012801aa1e0a1b0a1a01a01801a0100a0f06d215013c0139012d06]⟩,⟨2,0x24a064634b75b30d1880d06,0x110110001112,[.raw 2 0x35d7f57 36 0x18c3f01913d018739018c310530062b421f081d061a3c1802124010020e02b11b013c02]⟩,⟨2,0x4607ace36d1dfa838365fe7c,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13c02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3146.length) := [(0x606a6aacfc156948d0007802,1,42),(0xd4724713bf470ca0807ca58,13,43),(0x3f77b41b342de823a56644da4,13,63),(0x401aa739c1876e3bc07611c0,14,14),(0x391d72d4ac1b5e036e20095e2,14,49),(0x11c0be0acd6b3ef4bcd4ca88a,14,58),(0x11dc7d32c988ec80534006090,14,63),(0x2787606bfddc99916cb0bf2,15,43),(0x505b71a53c216dc772087ca4,16,24),(0xb115a1a25dd402f8e2d79e0,16,43),(0x3c4cf78d40140e96dd8946d5c,16,45),(0x6133e577a10710ac399c2b98,17,19),(0x3729288dd49a57fb253bc1208,17,51),(0x1faf32c4a184a432f92c6546c,17,58),(0x1053ddcd14187504fce782296,18,55),(0x28ff880cd77bef8b709cdfd48,19,57),(0xfe5265654d96342b80923e68,20,24),(0x59bdd4775549ddb44cab5a3c,21,63),(0x368fbeb9811e2415ae77307e,22,63),(0x3629b3a4b79f9bc1b377f18,24,43),(0x2b7fe1603243e574ea785c6,26,43),(0xc41dd60bf771fabc1fc49e2,26,48),(0x24712494785b3205aa06a3156,27,57),(0x556caeb69fb86a9bb3073670,27,62),(0xfb1b5685830aff7f718f348e,27,63),(0x28c26669f07348e803a8d84e,28,62),(0x264f82db4cbccee2a23770824,28,63),(0x545f7056abeb03b1f1feee54,29,53),(0x2a96b2c87270b0b49ba338068,30,61),(0x21e5b4b3cc82ddf5ec13cac0,30,62),(0xb0fbe02fe4376932d84c07a0,30,63),(0x4d4566bcfd3ff820e58bd3fae,31,61),(0x5c42d338cf4df06bc8ad5a6f0,32,36),(0x274518df7d0f6d2b777e0e7c,32,59),(0x180d90f505ec7768aa6d24d0c,33,48),(0x1b621000a2f2eb55da0db5a76,33,54),(0x31dc2ff247db602e50e7cedb4,33,58),(0x24e348112fd0f17176fe7f32,35,43),(0x2d28ff76ac075b1ee9046da6,36,38),(0x1f0578546a8105d5de796be3,38,53),(0x1253b82ff5ce81e7fbecef88,38,59),(0x2c46151a8ec587d82e15f827,38,61),(0x94a878f517314ee1bc236a0,38,62),(0x278920a6323790d50fd5d9c2,38,63),(0x465991986044e580127a65a,40,43),(0x54ff2a6196fd2f5a47358122,40,62),(0x33997ad6d6e779b832a19ea1,41,57),(0x3ec9780d2f9221a316dc08b4,41,59),(0xcd25ceb2c289c0ab559401b,41,62),(0xc7a9f7993074b926a6f696b7,42,45),(0x45977e6c556624f61dbdfa45,42,54),(0xc371e13fd1839cab793c13c,42,56),(0x17149af7b75f3d261232ae6b,42,59),(0x13ae772d24240f85a40d7455,42,61),(0x676e4fc8b7ddd041c3c884ef,42,62),(0x8a03aa44a0a2da39498790,43,43),(0x8af066358e9edc905b3aa59a,43,45),(0xd3d690b7256736d879fea8f,43,48),(0x887d1d8d3e66a6263c6c2092,43,51),(0x150663c108c86761095e97d6,43,63),(0x1792ed3ccc29fdef99be6d7e9,59,59),(0x3f112d8983fcc091bde8c7b7,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3146

namespace W113Vega13.C08.N3147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x151e7f6,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x900b971,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013f020304]⟩,⟨2,0x6ef12d,0x112011001011,[.raw 2 0x35f5f75 8 0x12f020304013f02]⟩,⟨2,0x175c3de,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x4f7a9ac,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x306ee,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013d02]⟩,⟨2,0x1a47714,0x20110101110,[.raw 2 0x3fd7757 12 0x12702013f013a0130020308]⟩,⟨2,0x3f15f01,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13f020304012f02]⟩,⟨2,0xf19c1a0,0x110101020001,[.raw 2 0x35ddffd 33 0x2c53b01963a02c53303c230062b012904a6243c200a1f781d079d150137020304]⟩,⟨2,0x7d4d136,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x12a2136,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x185626b,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x48c6e0c,0x110110201100,[.raw 2 0x35d7f5f 35 0x3a93d039030102b012801aa1e0a1b0a1a01a01801a0100a0f06d215013c0139012d06]⟩,⟨2,0x19982c8,0x110112001110,[.raw 2 0x35d7f57 6 0x13802013c02]⟩,⟨2,0x39d0e2d,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0xe099b9,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x274a0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x8ec910,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13c02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3147.length) := [(0x921d8,0,0),(0x1242aa,0,1),(0x124188,0,2),(0x1242ec,0,3),(0x12435d,0,4),(0x1241fe,0,5),(0x124099,0,6),(0x1244c3,0,7),(0x124233,0,8),(0x124275,0,9),(0x1243ea,0,10),(0x12442d,0,11),(0x124142,0,12),(0x9221f,1,1),(0x1242f4,1,2),(0x1242a5,1,3),(0x12439f,1,4),(0x1243ee,1,5),(0x124239,1,6),(0x1241f3,1,7),(0x12428b,1,8),(0x1242e9,1,9),(0x124236,1,10),(0x12420d,1,11),(0x1242f0,1,12),(0x6f690c07,1,48),(0x91f64,2,2),(0x1242cf,2,3),(0x1244b1,2,4),(0x12440c,2,5),(0x124087,2,6),(0x124455,2,7),(0x1242fd,2,8),(0x1242ad,2,9),(0x124462,2,10),(0x12427d,2,11),(0x124180,2,12),(0x9215d,3,3),(0x12430b,3,4),(0x124309,3,5),(0x1242d4,3,6),(0x1242ce,3,7),(0x1242dd,3,8),(0x1242dc,3,9),(0x12429b,3,10),(0x12429c,3,11),(0x1242d4,3,12),(0x9bec64a,3,25),(0x27729dcb,3,30),(0x2b283695b,3,36),(0x137508d,3,40),(0x19e2ae3,3,41),(0xa6daf00,3,43),(0x8e53a1f3,3,44),(0x37694c49,3,45),(0xd2559383,3,51),(0x506a6a41,3,62),(0x92144,4,4),(0x12429f,4,5),(0x1242f2,4,6),(0x124194,4,7),(0x1242ae,4,8),(0x1242b4,4,9),(0x124225,4,10),(0x124308,4,11),(0x12433b,4,12),(0x921f9,5,5),(0x12437f,5,6),(0x12413f,5,7),(0x124329,5,8),(0x1242f5,5,9),(0x1241fc,5,10),(0x1241ef,5,11),(0x1243b4,5,12),(0x92264,6,6),(0x12425c,6,7),(0x12442c,6,8),(0x124366,6,9),(0x1243bf,6,10),(0x124196,6,11),(0x1243df,6,12),(0x9222f,7,7),(0x1241de,7,8),(0x1242b0,7,9),(0x1242a5,7,10),(0x124430,7,11),(0x124237,7,12),(0x921ac,8,8),(0x124302,8,9),(0x124291,8,10),(0x124214,8,11),(0x1243a9,8,12),(0x92185,9,9),(0x1242d7,9,10),(0x124296,9,11),(0x12431f,9,12),(0x9210e,10,10),(0x12430d,10,11),(0x124318,10,12),(0x921e1,11,11),(0x12419f,11,12),(0x921f0,12,12),(0xe4b82a8,12,62),(0x9d2d865,16,59),(0x6a5ad7,17,57),(0xad9c8e4,18,58),(0x4d32bc2,20,62),(0x10f7669b,24,46),(0x227738f,24,57),(0xb2be67,25,43),(0x160ac7a,29,48),(0x7175332,29,58),(0x183070e,31,58),(0xad662d5,32,46),(0x1b28fd3e,32,61),(0x1b3c3a,34,43),(0x10134ba9c,36,55),(0x119e2fae,36,56),(0x7560a1c4,36,58),(0xd85377fb,36,59),(0x14a4c3203,36,61),(0x28203079,36,62),(0x885e213a,36,63),(0x6b25d50,43,45),(0xc34651,43,46),(0x56078d3,43,48),(0xff4815,43,58),(0xf59270,43,61),(0x2a26751,43,62),(0x1f2974f1,44,61),(0x83b51e6e,45,46),(0x6706aca,45,48),(0x3490b9be,45,50),(0x1cf58f16,45,53),(0x2f31cf1d,45,54),(0x4862d430,45,61),(0x4ed34fdf,46,48),(0x2a59d15,46,55),(0x6800b9de,46,56),(0x16e65f9b,46,58),(0xa59cdfb,46,59),(0x47dfc6e5,46,62),(0x2f7be005,47,48),(0x15ff1e2b,47,58),(0x14346cd4,48,58),(0x5066380a,48,59),(0xaf7f8997,48,61),(0x2916daf,49,62),(0x207df3c8,53,62),(0x240988a5,54,58),(0x2424e03c,56,57),(0x3447c7cc,56,61),(0x31228c6,57,58),(0x2754ba4d,57,59),(0x281a161e,57,62),(0x1de4df1e,58,58),(0x18bd46b9,58,61),(0x8403534,59,61),(0x75fffa7,59,62),(0x63c8db59,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x107643,![15,5,40,0,-13,-7,13,-15,-5,0,-18,2,9]),(0x35960,![33,2,10,0,4,-13,-40,24,-22,-7,-2,24,-29]),(0x66d37,![13,-30,25,0,-10,-7,8,-18,3,-3,-8,-13,40]),(0x45711,![6,-40,-19,0,-18,-29,12,37,3,1,20,19,-5])]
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
theorem conclusion : AffineWireTree.Solves t3147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3147

namespace W113Vega13.C08.N3151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd7543c48d56773b007c1c,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x17681980d39e8b4f3e8d0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x25be62420816c8f8283e4,0x1021011000011,[.raw 2 0x1f75ff5 31 0x12e020a3d2d3a05375a3305312830052f4b2d022b0a221c20221d0410691b]⟩,⟨2,0x2cb55150d4c43252108e6,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b0209973a0997302e2b012a03d6200a1f0a1e141c0a1b141a07ac101e0f12f919]⟩,⟨2,0x2780717e30333602a8524,0x1001011020011,[.raw 2 0x1f75ff5 31 0x13b020a3d2d3a05375a3305312830052f4b2d022b0a221c20221d0410691b]⟩,⟨2,0x64be0da941ae13925d4c0,0x1101021010001,[.raw 2 0x177ddfd 10 0x13c0133012f06012702]⟩,⟨2,0x5e94d414ae38c92c3166,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xc431e07f900db12916782,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xb39ee4b73a6365cbcf54a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2eea8fad17d68ea20559e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x25dcab56be51a3aae3dc0,0x120100111100,[.raw 2 0x37df55f 31 0xa3d2d3a05375a3305312830052f4b2d022b0a221c20221d0410691b012e02]⟩,⟨2,0xe280535a079a43a203b36,0x1001010110002,[.raw 2 0x1f775ff 12 0x13c02220401360203020106]⟩,⟨2,0x17fda6af31d6299058b24,0x1100100121100,[.raw 2 0x17df75f 29 0x13302053d143c193b143a0537192f052e232d012b05270c20101d3219]⟩,⟨2,0x64168157d5e68401f49b2,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩,⟨2,0x5a107cffb08f6432527ac,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c022204013802]⟩,⟨2,0x28dd8e54faf8de62fb978,0x1010010121100,[.raw 2 0x1df775f 11 0x192d012b01261907013902]⟩,⟨2,0x629916e393fe1f0e7fc50,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x6ffd3ba460976eadfa3d2,0x1210010101100,[.raw 2 0x1df775f 10 0x1330130012d06013902]⟩,⟨2,0x723d1886155c51626269c,0x110121001110,[.raw 2 0x35ddf57 8 0x13802013c022204]⟩,⟨2,0x27f7a7f3a001b157c4b84,0x121101010001,[.raw 2 0x375ddfd 32 0x323d233a01873632342330062b04280a2601a81d061c0c1b1412049719012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3151.length) := [(0x16c7418c4a67323156066,1,38),(0xa60c4dc834b29773902e4,13,61),(0x5207479782f191718c578,14,14),(0x39366e11a0aa3b193d0d90,14,57),(0x476d6a5214660f734fa6,14,59),(0x2a453f4a568f38a2cafd0,16,31),(0x11f1d4779bccf84d7e2860,16,47),(0x2242185acf5adc9bd56e6,16,48),(0x4fc25daef6cf57d933944,16,58),(0x393760fd931c48ad08ad8,17,25),(0x6ee909727fb9827c02ba0,17,36),(0xcdcc98c30117ae233860e,17,57),(0x17e9e34b32b7d2d49c770c,17,59),(0x68c3e6be66a7b5997a830,18,36),(0xd4e373c8ff835b22581ba,18,60),(0xa5ad70672eb10832f1ec4,19,51),(0x13eb6df4de336bb9764128,19,60),(0x18f936fb595e0a7be84500,20,57),(0x87dc93afd4bc7d4bf6110,20,58),(0x15715bede36060aa062204,21,45),(0x3cfdb2adfb883448bab5d0,22,45),(0x24d9a2b1268c88714390a0,22,60),(0x3d64d4d50e46a0244e7950,24,35),(0x1ab6ff8255b4b66098ac,24,43),(0x116e677c2b59b50efb1c6e,24,54),(0x17333b4d1a1782e2cd0456,24,58),(0x2759f4968ef307014b12ac,24,61),(0xa14e079007dcdf557ed1a,25,44),(0xa370c2d60ba75c094d420,25,60),(0x24b353d5bc85b2821d42be,26,61),(0xd560d12444812c1217cac,27,54),(0x41cebf37184be8871d51c,27,58),(0xa2087870db19d4e14d82,27,61),(0x2eb7fb9098cb9aee31348,28,60),(0x1718fab91843a9658b8fe,29,43),(0x10eb0ffc05dc755c104abc,29,57),(0x25f04beaaf8e6a811f421e,29,59),(0x142ede9895ff1a130ec6e,29,61),(0x10e2af8f628ef44e49b6a8,30,61),(0xa65ff7266c376430098a6,31,48),(0x2dc7e9c4c9d52ed707244a,31,51),(0x70098bd3bc8855a930242,31,54),(0x31a1cdfcb4bad94cbc9368,31,61),(0x15b0112f05228ab7cc402,32,43),(0x102b5813fb707b2a7c52a,33,46),(0x210cde02eb86ed6c379864,33,54),(0xac4708c2e2b2f3dc192d8,34,43),(0xda3b2dda366cb0319f18,35,38),(0x4a1bed98244674b308cfcc,35,60),(0x5616df7fb8a68b8b7ea8,36,43),(0x38e6965154042755fd1ca,37,43),(0x5478a30e5db198e2e8ddd,38,45),(0x1df84a8029c21567add3d,38,54),(0x181bce2d1b7d27966adbc,38,58),(0x32be02e6d89d46c6a1e39,38,61),(0x31dfd82a82fd60452dfc,40,58),(0x1fe74aa622554a584e90f,41,45),(0x3353fbf6284e32e0cda98,41,58),(0x77bc236132a9ac5d0ff7f,42,45),(0x974b9a12f6a000a75b8,42,56),(0x3d419a1bd3401155cdc27,42,58),(0x366169fb1ad5071c0ade7,43,45),(0xa1915cee2d62a3518e5a,43,52),(0x202b05da6f3843c6d95c1,43,60),(0x63f389d990f570bb9d8c9,43,61),(0x4c873f3765e6dc683eb206,44,44),(0x21c126aa529bcdb3f3a8a4,48,48),(0xb4f454660245b02cab48ec,51,51),(0x2e53bed1d4e489b88bb2e5,52,59),(0x320951e2584ba26c094efe,54,56),(0x35cc24474fbebf97c0f297,56,61),(0xa6bfac0d0ede2288d82b3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3151

namespace W113Vega13.C08.N3153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 39 → CachedRows.Data := ![⟨2,0x26c91a3b17ed8e43dd911b4,0x1101001010012,[.raw 2 0x177ddf7 36 0x13e0202933a02ac3601fa2d132b032a0b280293271e1f0a1e0a1732161e120a1004bf1b]⟩,⟨2,0x190302d5064df7e5114674,0x1201001010011,[.raw 2 0x1f7ddf5 34 0x13e0209973a0997302e2b012a03d6200a1f0a1e141c0a1b141a07ac101e0f12f919]⟩,⟨2,0x6fbd2cb7718a5d82abd3e8,0x110101010021,[.raw 2 0x35dddfd 29 0x283e0f300a2e1e2d022b6e240a200a1e201d04106915013e013a012d06]⟩,⟨2,0xd9d028274c4633846effac,0x112101010001,[.raw 2 0x35dddfd 25 0x19361930022b012801261e1d0a140a116411013e013a012d06]⟩,⟨2,0x30e376ff24bc50d28c79c28,0x1001010101210,[.raw 2 0x1f77777 35 0x13e013a012d06193d03c2370af836192d262b10292526322402de21141d0a0d0ed317]⟩,⟨2,0x1299df39875c1d89e53da10,0x1001010201110,[.raw 2 0x1f77f57 34 0x13e013a012d067d36042b0729022801fa2401fa2332223220141d1e1c0a1902de17]⟩,⟨2,0xcd35a74c5c826266312830,0x1001010101120,[.raw 2 0x1f7775f 29 0x13e013a012d06283e0f300a2e1e2d022b6e240a200a1e201d04106915]⟩,⟨2,0xe3ce3e7fe1bcae0f76bf84,0x110201010011,[.raw 2 0x35fddf5 25 0x283e0f300a2e1e2d022b6e240a200a1e201d04106915013502]⟩,⟨2,0xce1dff0c454367aa413358,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e02013d020304]⟩,⟨2,0x2801a9bf7eceb9750afe38,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x9dc98e9f741e3d403272ec,0x210110101100,[.raw 2 0x3dd775f 34 0x9973a0997302e2b012a03d6200a1f0a1e141c0a1b141a07ac101e0f12f919013e02]⟩,⟨2,0x7e9067e5192946f73f22f8,0x110101010201,[.raw 2 0x35dddfd 35 0x193d03c2370af836192d262b10292526322402de21141d0a0d0ed317013e013a012d06]⟩,⟨2,0x10d75ca81ea50ddb51e0430,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219361930022b012801261e1d0a140a116411]⟩,⟨2,0x63e03c933288013de5b264,0x1010020101110,[.raw 2 0x1dff757 29 0x12d02193d323c143a503914383730022b0128021f021e0e1814106919]⟩,⟨2,0xd91cdd5f18094087f97c7c,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b0209973a0997302e2b012a03d6200a1f0a1e141c0a1b141a07ac101e0f12f919]⟩,⟨2,0x1cf56cc09776c5d10f77e4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102013d020304]⟩,⟨2,0xa2fc36cb927a70b5365f40,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x7723533e4596446ab8a6e4,0x111001020011,[.raw 2 0x357dff5 43 0x373e193a1e30372d012b0c20181d021a3c11323c3733372d022b6e240220041f121e04192e18020f01aa17]⟩,⟨2,0xedef1ab161353f4c134cc,0x111001010201,[.raw 2 0x357ddfd 31 0x5a3e2d3a5f313230022b3a20021d021a0211020e6415013e013a012d022408]⟩,⟨2,0x4ff084162a73649ebc5f2c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x474d6f573cf43b433a3da0,0x1010011000211,[.raw 2 0x1df5ff5 27 0x13b0136012d06373e553a3c331e30372d012b0c20181d021a3c13]⟩,⟨2,0xdc9eabbcb71c45f6aeb48,0x121101010001,[.raw 2 0x375ddfd 21 0x19361930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x15d832c9a49b73993075e74,0x1000110121100,[.raw 2 0x1fd775f 43 0x323c3733372d022b6e240220041f121e04192e18020f01aa17373e193a1e30372d012b0c20181d021a3c11]⟩,⟨2,0x1c2e1ad977c60074d7896e8,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13c02220401390136022d012c08]⟩,⟨2,0x10f993b431ed54afe1d1ae0,0x1100100111200,[.raw 2 0x17df57f 31 0x133022d3e283b463a05372d361430052f0a2e552d012b02210a20101d321b]⟩,⟨2,0x7723533e4596446ab8a6e4,0x1100100211100,[.raw 2 0x17dfd5f 33 0x13302323a1e360530192f692e192c012b4127282401d223161d0e190212018c1b]⟩,⟨2,0xa464de68c20dc97ff6414,0x120100111100,[.raw 2 0x37df55f 30 0x4b3a0196334b3001912d032b22203e1d021a02160210020f01a017012e02]⟩,⟨2,0x786113c42317b15c458ae0,0x1001011020001,[.raw 2 0x1f75ffd 21 0x13c02193e193a192d012b0c200c1d021a0c101e11]⟩,⟨2,0x18317a215411d8d5642ce4,0x1001012010001,[.raw 2 0x1f77dfd 12 0x13c0201390136022d012c08]⟩,⟨2,0x2a03b74e0e752dc6a5cd00,0x110101000211,[.raw 2 0x35ddff5 19 0x1390136012d06193e193a192d012b0126190b]⟩,⟨2,0x6d9cfe4bf4b7dcce7e4c60,0x110101001112,[.raw 2 0x35ddf57 14 0x1390136012d020308013c022204]⟩,⟨2,0x197405fded21f6a1f14b030,0x110101000112,[.raw 2 0x35ddfd7 19 0x1390136012d06193e193a192d012b0128190b]⟩,⟨2,0x58fb09ecf30a0c7bad7634,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c022204013802]⟩,⟨2,0x265bb9937224e507b7d9bac,0x1110011000012,[.raw 2 0x15f5ff7 33 0x13e0130012d022408283a19340a2d052c012b05270a21061d0216021408123217]⟩,⟨2,0x533f1c2b45f803b344cd38,0x101100111200,[.raw 2 0x375f57f 27 0x373e553a3c331e30372d012b0c20181d021a3c13013b0136012d06]⟩,⟨2,0x41101f4c912827357d8048,0x110120101100,[.raw 2 0x35df75f 34 0x9973a0997302e2b012a03d6200a1f0a1e141c0a1b141a07ac101e0f12f919013b02]⟩,⟨2,0xcba02fef690fb50f8a5818,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x13b7dba9afe09af9eac8b8,0x1001010100102,[.raw 2 0x1f777df 42 0x13e013a01340130012d02240c01963e323001962d062b01280390241e200a1f1e1e781d05bc0302f717]⟩,⟨2,0x19f1c6204d6a8e1304ef70,0x111000210011,[.raw 2 0x357fdf5 47 0x413e413a0537503346300a2f018c2d052c032b0196230196225a1d0416019b1b013e013c013a0136022d012c02240e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3153.length) := [(0xbd6a4a74fa64a79ac0965c,3,40),(0x928297d92933ccd7e038,3,42),(0x80eaf02bab25bbea5c4280,14,31),(0x2468253772079d71418978,14,43),(0x81b8dea18314c65f18ad30,14,48),(0x363333ad6488a1875e89da,15,43),(0x435225e41efea5de6f39de0,16,16),(0x12e704efdf77b3343af2000,16,31),(0xd15a65b18d553e266abec4,16,43),(0x58b5be6e16cb8c2010e838,17,18),(0x1dfd406cc69e5cb251751b0,17,19),(0x2b685be5b710ef3fcd84b4,18,38),(0x657d2e25c1ff77728556b0,18,43),(0x1384fdba794b0193802a1f0,20,25),(0x10384143e73c4119fa88c2,21,43),(0x3183407fe75cd1b994f3d1c,22,45),(0x9ce9ef5a6cc16215ae84c40,22,60),(0x7e6b50475145a9cea1cf8,23,43),(0x74bcb7119b67525a9e63c2,25,43),(0x6059b50b9929475b3cab0d8,26,45),(0x26d15dd712a8218e9bf4a00,28,30),(0x3228bd44befa31032aa720,28,31),(0xb91957d58a676fc970398,29,29),(0x79d3be61291f73683f5ef8,29,41),(0x2fe03dfe48cf1801207aba0,30,54),(0x103ceb91afb83572a81eaa0,31,33),(0x1b11b696e4df57355e14ea,31,43),(0x133937c2dfec5e3177dea5c,31,48),(0xe1aed3a015428b9011b160,32,32),(0xe6bc5e5528e006a82ae98ac,33,54),(0x13e8c2183476c46e0daa674,34,38),(0x362b9c244b1ba619709424c,36,38),(0x682c199d65922cface5288,38,44),(0x527c5406f900047a9ed1e8,38,45),(0x959cca3aa8e795c55ff47e,38,58),(0x19b81de3c9ddfcd9025c1f,40,43),(0x1053ba9d4ded2eba8eebce4,40,44),(0x21329735114110501adaa60,40,45),(0xc94b58f7dbb3632d5d0086,40,48),(0x9e94c7ecfa19aa17293994,40,58),(0x2d817191c4d63c31b7eac0,41,44),(0x15e88685acecad946e491de,41,46),(0x1ce27c90219892ed9308424,41,54),(0x13aa3c0f34186069ec7a970,41,58),(0x193c912e9f2b8029a441f7c,41,62),(0x4b5857758031602b374cf,42,43),(0x6315fc64af162c3fffe0,42,44),(0x213b423e2a7bd662b416a92,42,45),(0x118851e7ebedc03f89222a,42,48),(0x16e2c6a29bef4a00be5da42,42,58),(0xa101b9e6a9e3d7c933e38,43,43),(0x9c4a19ca9174fb4963bdc3,43,51),(0x5cc71cea5d4cd046f61a17,43,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3153

namespace W113Vega13.C08.N3155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4da8c21d61002674,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020c04013e02]⟩,⟨2,0x49588208e586c8242c,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x5e5a37f99b3e4a06d4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x411fe27863967d7d0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x540f9c19b68da93274,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13e0201390223020c06]⟩,⟨2,0x56217abd68f5fb8cce,0x10210101100,[.raw 2 0x3df775f 8 0x13e020139020c04]⟩,⟨2,0x51c914180432e889a2,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12e02193f1e3d053c143a05330a2d0a24021f021206112d15]⟩,⟨2,0x1f3b6ab28712cf0efe,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩,⟨2,0x435aa41399b68ed1ba,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x26efdc3bf8f68e5476,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1f124727c10e3fa894,0x1100100121100,[.raw 2 0x17df75f 35 0x1330201e13f01e13c7d3a01e1374b30322f01fa2e062b01e127012632205a1d03db19]⟩,⟨2,0x5dc36a50a7a1dfd84,0x1100100112100,[.raw 2 0x17df5df 10 0x13302013f013a012e06]⟩,⟨2,0x517087e2c79f1ce7e4,0x1100100111200,[.raw 2 0x17df57f 14 0x13302013f013d013a0131012e0a]⟩,⟨2,0x13f43a995eb52a0bf4,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0136012d06012c02]⟩,⟨2,0x1ff06d9b392d611644,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1cbf72c344ba76d1e0,0x1011010000211,[.raw 2 0x1d77ff5 25 0x13102193f1e3d053c143a05330a2d0a24021f021206112d15]⟩,⟨2,0x187fe25c1e13fc78a2,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x161a2c0b6598d3774,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xd7dd19b7d25de4fd4,0x110101000201,[.raw 2 0x35ddffd 10 0x13602013f0137013506]⟩,⟨2,0x4643f5380781c03b22,0x110201010011,[.raw 2 0x35fddf5 28 0x1963f01963d01962e062b012902ac240a21781d3c1003db13013502]⟩,⟨2,0x3cde48423b84c193b0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c022204013802]⟩,⟨2,0xee0bec4caea7ecfe,0x1001010110002,[.raw 2 0x1f775ff 16 0x13c022204013f013901360135012d0a]⟩,⟨2,0x5275df74790fdf4440,0x1001010111002,[.raw 2 0x1f7757f 16 0x13f013c013502220801390136012d06]⟩,⟨2,0x1dd247313faa21aecc,0x1001010111210,[.raw 2 0x1f77577 10 0x13f0137013506013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3155.length) := [(0x3592ee4901151a18c8,14,14),(0x3802ea59203aba52c0,14,31),(0x3eb8c5106e32b52f94,14,49),(0x78ddd228e389914434,14,59),(0x69e4c3cf05b09d3072,15,51),(0x238436f1efa6776258,16,16),(0x27db8cd75a0fb1b2c,16,43),(0xae777cd0da576a5dba,16,48),(0x764372ebe4224457e0,16,56),(0xa0398d54dc1a10714,17,17),(0x3ba129ecfda5728878,17,51),(0x9faa1a276e7237d9dc,17,57),(0x1190b088a790554548,17,63),(0x1155cb8c3d80bfa348,18,35),(0x3108a5b7ada4ec2050,18,45),(0x183bb214df947bbb972,18,51),(0xaaa0c7414c0c2a4d18,18,59),(0x17e283ad0d2cf69e6f0,18,60),(0xf829c549c25d4fee84,18,61),(0x45ee7ca4a7a02f6d48,18,63),(0xf34f0d7c81bbe6abe0,19,57),(0x1aea03832c26880d258,20,45),(0x2976eae58457aed8e,20,63),(0xcf7f9acdb9c3a3c336,22,45),(0x950aee7843c6e7e06c,22,58),(0x1ff65f92c7243466972,22,60),(0x4375180971bd578f24,26,51),(0x1be6068e2b928404c3a,26,63),(0x7e80b48f5a6f325764,27,63),(0xc0b0ea51acfc55fa76,28,58),(0x147fcde0cf91fd985e8,29,36),(0x12574d2b0ef5a2e1ca,29,43),(0x8d4cd5597cca6a4a1e,29,54),(0x2c634c01ffcf05b4b2,29,57),(0x4f0e771a73a1835eb0,29,63),(0x1a199a3b2da5d16f6,30,51),(0x1579c0615423adfe58,31,45),(0x90b91c2e0bfd8ab900,31,48),(0x4412021cb9bf1ba38,31,49),(0x809c5fb1338b286242,31,51),(0x60cd72965269627e40,32,36),(0x5218e139dc720ff0c6,33,63),(0x20a9fe49b76681d5bc2,35,53),(0xdb9b776586a40a8fa,36,38),(0x1e23fb9ef772a91c67,38,58),(0x11819cb5d8cb02a06a,40,45),(0x38100291d6761943ab,40,58),(0x16ad0eff30ec37d877,40,60),(0x5374ca7cec8bd9a880,40,63),(0xe0aa1f17c917a716e,41,58),(0x1e28643d2a73f5cbe1,41,60),(0xf70b4d516acaf2c3f,42,58),(0xdc36af0f387e1ea5a,42,60),(0x144e4eb5e69a7a97ad,42,63),(0x2c113a37f2ca91a14c,43,45),(0x33ca4589cf908dd349,43,48),(0x422a0ddfdb59c7f969,43,51),(0x430bca46aee2211b1e,48,58),(0x86002aa3e9029ebfcf,48,60),(0x78b6bec8f8eebb1077,49,54),(0xcbec39a728565ef692,50,50),(0x6e1ad8157429a511cb,52,52),(0x107098c1b7346191302,52,58),(0x22d61cb7626a7a25562,52,59),(0x18b40a2cbea5ef98722,53,55),(0xd4f40d2ce8c3ae38b9,53,61),(0xf25c015d6c7b253312,54,54),(0x1c5f3ef427f5b045b10,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3155

namespace W113Vega13.C08.N3157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3e95f0eb272e06d41ac8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e02013d020304]⟩,⟨2,0x919aa4ebc4bc5514166,0x1010210101100,[.raw 2 0x1df775f 8 0x13e020c04013902]⟩,⟨2,0x71d84ba94a83b76ab3a4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x453f0afcbd957f50ac86,0x100102111100,[.raw 2 0x37df55f 8 0x13d020304012e02]⟩,⟨2,0x9844dc3e7b3e65811c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13e02013b020b04]⟩,⟨2,0xa414ab2fed56b4b46dd8,0x10210101100,[.raw 2 0x3df775f 8 0x13e020139020c04]⟩,⟨2,0x97230007caae973a7dc0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5487c4eaae2ae46cc5c0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1174d850cf3481bab876,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102013d020304]⟩,⟨2,0x46b971ad62da224c24f2,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0xff9216f0be31ab8f96e,0x101101010201,[.raw 2 0x375ddfd 32 0x1940283d193c5f3a373937360a31062b0621161d02183011280e01cd1b012d02]⟩,⟨2,0xe2e5684d2b3a3e6cb84,0x121101010001,[.raw 2 0x375ddfd 21 0x19361930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x111803deff49145e22f8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13e0201390223020c06]⟩,⟨2,0x47b4c107b609a91ba6c4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c022204013802]⟩,⟨2,0x9e1bccb32bf92cca40,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013e02]⟩,⟨2,0x5d6f074b0bac74924,0x1000120111100,[.raw 2 0x1fdf55f 28 0x323c3733372d022b6e240220041f121e04192e18020f01aa17012f02]⟩,⟨2,0x68cc0066b4c9d2a0888,0x100102110100,[.raw 2 0x37df5df 8 0x13d02012e020304]⟩,⟨2,0x411a87ba8b1067448d7e,0x110210001110,[.raw 2 0x35f7f57 12 0x140020134012e012c022408]⟩,⟨2,0xcc9875f4b42f653a886,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x134012e012c022408014002]⟩,⟨2,0x546ecbaa404a13bd8900,0x1001010110002,[.raw 2 0x1f775ff 14 0x13c02220401390136012d020308]⟩,⟨2,0x346dba30d423158eb86a,0x1001010111200,[.raw 2 0x1f7757f 18 0x140013c0134012d012c0a01390136012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3157.length) := [(0x1eb6b175570809f740ea0,3,14),(0x22e9139099d43e8873e30,3,16),(0x2c4fa9a5a351e58ec59fc,3,18),(0x41869be08ec3060ae276,3,43),(0x1a09a6e74aa848958be98,3,51),(0xb7f36d5ab5113eaa2c74,14,46),(0xa92296cda6a09685e05e,14,64),(0x6291613febe5d5f64e7e,16,64),(0x1c107dfaf6efc7af050e8,18,57),(0x140b3bf5714975f8fadf6,18,60),(0x6e2663014ad336b733e,20,43),(0x1f5f4ac8beccf05b7242,20,45),(0x14002f15e4215aaaf68e8,22,45),(0x687973815d55294300dc,22,59),(0x21505d2b90995693f1384,22,60),(0x1c3b570cdd2da6ee43eda,22,64),(0xa9c677da49eb3cc9ae44,24,35),(0x3bcf3f7b7053c9aeb41c,25,44),(0x1a4ee8fbe41a6ee648ca,25,58),(0x1a245d31043d1500eb276,26,45),(0x18522016638fde95ad518,27,45),(0x205a259dd4902b9e85fe,27,64),(0x1f19e81cf209602ae808,29,29),(0x23bd0c1de7a64ca4b002,29,43),(0x7b5eadd16f25b3488a22,29,46),(0x24eb2e267c0aab33b59e,29,54),(0x8dc4740367a75cca2d3c,29,57),(0x14286997bdcbced6d2ad4,29,59),(0x1417a53eabe23f34b05de,29,64),(0x6ce90952b7a87775e926,31,51),(0x12dbcfdda105148d914fe,31,64),(0x13b4392e1d08ba9f3896a,32,64),(0xdd618777f7d28df8d702,33,46),(0x2d35148b75ec20b81256,33,54),(0x1bc1a5cc5e4d982d79c,34,43),(0x7d61f63b3ec5f478cda,38,45),(0x147f884d9633c8730d1a,38,58),(0x2339a8288783be37320,40,43),(0x1cabd0ce97a1be30abe2,40,45),(0x9d642b9400d9e6f8048,40,60),(0x8da7d0b3386c68edd2,41,45),(0x16b9dfd7c2901409e49b,41,58),(0x2647013f0747fd3d6cd4,42,45),(0xaa8c3e31b25e4175ce,43,43),(0x8f2c2c5b98ad18a319b,43,44),(0x5fe3f1345a8af0154e21,43,45),(0x295b1aad76c2e5ef07cf,43,48),(0xc64879fe667a755feb9,43,51),(0x13156429a4900ebbb284,43,62),(0x442baa663e7339b91fc,43,64),(0x156fa69684f124003e614,44,44),(0x1a0557bb1dab895c8323,44,48),(0x2804b34e5ea4c50ad956b,44,58),(0x1c2108643ad9e38b162f6,46,61),(0x788d9df40854dcef7f19,48,58),(0x7f2c776ab0e126dee1e9,48,59),(0x184d1439083d3cce6cc66,48,60),(0x1e7428ce61e8c82e0b68d,48,64),(0x1847998f334580664451a,49,49),(0x129cdcfc5c57a0ae23a92,49,54),(0x98bb2b700cf61e396136,49,57),(0x83a75f93208744160724,50,51),(0x462bb6a2159c760ee4e2a,51,51),(0x8e385d0b2ad31a6e48e3,51,54),(0x539dddb1c067920498325,51,57),(0x1490702fc3c27f050338c,52,52),(0x398f62c08fa3687a5b336,52,57),(0x4c785e5383967aa1225e,52,59),(0x154d8a7ce27f2a5779705,54,54),(0x15c366ac264063e4b592e,58,62),(0x35e8d482fbe87cdfb31d,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3157

namespace W113Vega13.C08.N3158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9dbf1b,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x3e1fd61,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x7a907c3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x20a2e11,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xe54c4e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e02013d020304]⟩,⟨2,0x11271cb,0x1100100121100,[.raw 2 0x17df75f 28 0x1330201e13b7d3a4b30322f192e01e12d062b012632205a1d01fa15]⟩,⟨2,0x39de014,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1d9b938,0x10210101100,[.raw 2 0x3df775f 8 0x13e020139020c04]⟩,⟨2,0xcfd79f,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013e02]⟩,⟨2,0x13ce46,0x1000120111100,[.raw 2 0x1fdf55f 28 0x323c3733372d022b6e240220041f121e04192e18020f01aa17012f02]⟩,⟨2,0x57c8252,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13e0201400139012d020b08]⟩,⟨2,0x833d833,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xb5738e,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x14002053d323a0a37282f142d0f2c022b14230a210420081e0a1d2c106e1b]⟩,⟨2,0x3d1ad7e,0x121101010001,[.raw 2 0x375ddfd 21 0x19361930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x59fbaa8,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020c04013e02]⟩,⟨2,0x249a33f,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x4786915,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x67b97d8,0x1001010110002,[.raw 2 0x1f775ff 14 0x13c02220401390136012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3158.length) := [(0x6ef12,0,0),(0xde041,0,1),(0xddc3d,0,2),(0xddac0,0,3),(0xddff1,0,4),(0xddcb9,0,5),(0xddd71,0,6),(0xdda64,0,7),(0xddb76,0,8),(0xddc5a,0,9),(0xddbaf,0,10),(0xdd9af,0,11),(0xddf23,0,12),(0x6ef17,1,1),(0xddc7a,1,2),(0xddaf3,1,3),(0xddec0,1,4),(0xddd2e,1,5),(0xddb72,1,6),(0xddbf9,1,7),(0xdd9a9,1,8),(0xddcad,1,9),(0xdd9f2,1,10),(0xddc92,1,11),(0x23057d62,1,12),(0x4cc75a7d,1,46),(0x54e8d2eb,1,48),(0x81732e01,1,49),(0x16955ea6,1,54),(0x6ed65,2,2),(0xdddc8,2,3),(0xdde16,2,4),(0xddc52,2,5),(0xdddf4,2,6),(0xddbf5,2,7),(0xddc7d,2,8),(0xddaf3,2,9),(0xddfb4,2,10),(0xddb4a,2,11),(0xdd9c2,2,12),(0x6ed39,3,3),(0xddb53,3,4),(0xddd45,3,5),(0xddc97,3,6),(0xddd28,3,7),(0xdddeb,3,8),(0xddede,3,9),(0xddc4a,3,10),(0x6ab7b7ba,3,11),(0xddd05,3,12),(0x939d290,3,13),(0x159bf4c5,3,25),(0x125cd6cc,3,35),(0x315e6bc2,3,36),(0x6d2db77,3,44),(0x8bfcce6e,3,51),(0xaf6a6885,3,59),(0xa2d1f309,3,60),(0x6edd8,4,4),(0xddc34,4,5),(0xddb7e,4,6),(0xddcfb,4,7),(0xdda89,4,8),(0xdddf3,4,9),(0xdd9fa,4,10),(0xddea6,4,11),(0xde046,4,12),(0x6eea5,5,5),(0xddcde,5,6),(0xddbc7,5,7),(0xddb4e,5,8),(0xddece,5,9),(0xddbe0,5,10),(0xdde08,5,11),(0xddf68,5,12),(0x6ed95,6,6),(0xdde4d,6,7),(0xddd37,6,8),(0xddbff,6,9),(0xddb1a,6,10),(0xddeb4,6,11),(0xddc42,6,12),(0x6ede6,7,7),(0xdde84,7,8),(0xddc78,7,9),(0xddf8b,7,10),(0xdda5d,7,11),(0xddab5,7,12),(0x6ef00,8,8),(0xddaef,8,9),(0xde08b,8,10),(0xddd41,8,11),(0xdd825,8,12),(0x6eedd,9,9),(0xddb27,9,10),(0xdded7,9,11),(0xddd97,9,12),(0x6ed63,10,10),(0xddf22,10,11),(0xdda9e,10,12),(0x6ea65,11,11),(0xddc88,11,12),(0x6efa5,12,12),(0xaf56072,12,43),(0x6ad9ce91,12,57),(0xaaded5f,14,46),(0x80d7136,16,35),(0xe44842,16,43),(0x55e160,18,43),(0x893550a,22,45),(0x1e1b19a,29,43),(0x211cd882,29,58),(0x16088164,29,60),(0x10c7137,29,61),(0x8b974d4,33,46),(0x1289f33,33,48),(0x5633bc5,34,43),(0x5a1ee716,34,45),(0xea6b030,34,59),(0x7353ae81,34,60),(0x240541,35,36),(0x48d6a8,35,43),(0x411b792f,35,51),(0xdccbc8d,35,58),(0x78634ae,35,60),(0xe01a06,43,44),(0x3eefb49,43,45),(0x7b29c1,43,46),(0xc95ff5,43,48),(0xad2e64,43,64),(0x3a3a4f52,44,58),(0x1e9af97c,45,45),(0x3af49dc4,45,46),(0x21379b8b,45,48),(0x3f5401e,45,49),(0x8f95008b,45,53),(0x398fd10f,45,54),(0x15468117,45,62),(0x178d981f,46,55),(0x1b2c21d2,46,61),(0x41afacd,48,56),(0x1f78da0a,48,58),(0x567d2490,48,59),(0x19a737e2,51,58),(0x4aef400,52,57),(0x11d7cdf2,52,59),(0x1888f28e,52,60),(0x291a069,54,59),(0x1b7671a9,58,60),(0x13fc0128,58,64),(0x469e6319,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30321,![11,-10,11,0,-18,-35,9,9,14,-31,40,1,-30]),(0x99495,![26,5,18,0,-17,-10,-16,16,-6,-6,-24,40,17]),(0xbce4a,![12,-10,6,-1,-25,-40,0,26,2,5,34,-6,-28]),(0x3ba547,![16,40,-9,-1,4,-15,14,-8,-13,12,7,-6,13]),(0x3a74b93,![1,-3,0,0,-1,0,0,2,-2,4,-2,-4,3]),(0x797f0,![30,14,40,-5,-22,-37,-10,-7,17,1,-12,7,30]),(0x403ff0,![22,-9,-3,1,-20,-25,5,13,-12,-11,40,0,-32]),(0x29832,![8,-36,9,-40,1,4,-17,14,-12,8,-6,-37,7]),(80399,![1,-4,-27,36,30,40,-21,7,-19,-22,-24,34,-26]),(0x92b1b,![13,-1,-6,21,0,-31,13,-5,-5,-30,40,17,-9]),(0x29719,![40,31,7,-10,9,-11,-7,-5,-22,-8,-19,12,32])]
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
theorem conclusion : AffineWireTree.Solves t3158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3158

namespace W113Vega13.C08.N3161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x15a4e142e7e5c89f910820,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x181dc3ce772a169f1dc062,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1a8f2af14f8c1f72cd18a0,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x29d075c6caf62645285f6,0x1100100111200,[.raw 2 0x17df57f 10 0x13302013d0137013606]⟩,⟨2,0x1a6d52764748fae68970a8,0x110010000112,[.raw 2 0x35f7fd7 14 0x13e020134012e012c022402030a]⟩,⟨2,0x353cc571e5888bf722bac4,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020133012e012c06]⟩,⟨2,0x2e2b39e5594ff66fdb4f2,0x110020000111,[.raw 2 0x35fffd5 29 0x13e02323b19304b2e4b2d7d2c012b01260196241e180a170a11019617]⟩,⟨2,0x1b85cc545042b83f5f9e06,0x1100100121100,[.raw 2 0x17df75f 29 0x133020a3d283b0a3a0a371930052e1e2d012b0a270a20101d02183719]⟩,⟨2,0x32a8da5b5ea1b2700ccb8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x4978177625e9d5d3336,0x1010020101110,[.raw 2 0x1dff757 36 0x12d0202933b04d83902ac3306eb300c2b0129012604a624141f6e1e0a1901f018078419]⟩,⟨2,0xc43a370efdd3824ba5a30,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219361930022b012801261e1d0a140a116411]⟩,⟨2,0x27994379cced9c95849134,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xf2702a8de9d14f32fe1ac,0x1001021010011,[.raw 2 0x1f7ddf5 19 0x13b02193e323a1930012b012814201e10640f]⟩,⟨2,0x1c9d31391ead41b289a7d6,0x1101021010001,[.raw 2 0x177ddfd 10 0x13b0133013006012702]⟩,⟨2,0x8a4fa33ce73b31748645c,0x1000120111100,[.raw 2 0x1fdf55f 19 0x193b193a1933192d012b01263224320f012f02]⟩,⟨2,0x218dfed8b496a77b4d2c,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040136012d012c06]⟩,⟨2,0xe8b363903ad680724478e,0x11011001012,[.raw 2 0x3d75f77 11 0x13d021933012b012a1907]⟩,⟨2,0x387dbced45909ec57ab9e,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b0222040136020304]⟩,⟨2,0xbbefbd4c5e467edd6159c,0x1001010111012,[.raw 2 0x1f77577 10 0x13b0222020306013602]⟩,⟨2,0x1cfd7bde1aea13bcf48c1c,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3161.length) := [(0x22187cd941b657508aaf4,13,43),(0x10ae9e9754082ae274fe9c,13,54),(0x1f3cbfaf495e5ac221000e,13,59),(0x206665639e60fce989bb8,14,51),(0x4ddc0d5246dc22017bf50,14,56),(0x14589131d94e651aea2be,14,59),(0x28f67092a6ee527edea624,14,62),(0x79a38493a78c5a161d1d0,16,24),(0x545257abfc8007ed8a61c,16,43),(0xa853a41f7ddebb865aa74,16,45),(0x3fd6e0e624a3ecc31ee5aa,16,51),(0x2c63560443e6269690798e,16,62),(0x228cc16f8525ef9ff4ad48,17,17),(0x42cc9adeca6a40d095280,17,18),(0x174fd652c405b48b16082a,17,51),(0x2deb3cdf1d8e74a74a225a,17,59),(0x163429bafed6b44a0a444,18,18),(0x43172608ca249ae51b871a,18,44),(0x2c1f2ce520842a90505390,18,51),(0x29e5ecea07da2650c477c0,18,59),(0x27e228b2f59f3cdcfd064,19,59),(0xa138a38e59bcac1c59fbb0,20,36),(0x2875c3afc752ac5ddd5bb4,20,45),(0x2a8a4179f15d8b27d1ad78,20,58),(0x35a9c81195cd535ae422c,20,59),(0x9a7d9f60849d9536d2efa,20,61),(0xb62c120643901267846be,21,61),(0x262429a22e097f40cccce0,22,36),(0x816adcfb9e1f7d350243bc,22,45),(0x70adf693a2a5d9b96957c4,22,59),(0x1d8c18b7304366eef8259a,22,61),(0x718d7b3fb5efc8993ee4c,23,61),(0x38592d5d7fab4ce74b2dc,24,43),(0x43dface0fd3c2383d9e220,24,62),(0x2979ae39d43fcb8900f3b8,25,46),(0x4f8dbc8ca625ccf94fdf9a,25,52),(0x451d47edadfeae28caac4,26,59),(0x9f1847417405f6347f3ac,29,32),(0x163ec1d9369cd5f5063bd0,29,36),(0xe35a1bd43272e6fcc7f9a,29,54),(0x436c4b5c2d6190b313eb36,29,56),(0xc46cdd46d2902591ed3054,29,59),(0x2ee8164426684998905ea2,30,46),(0x157aeb4dfb8d67f5a0eba,30,61),(0x4eaa2a4beec0d149164c82,31,62),(0x5d7f7b02d3678049dedd2,32,54),(0x3f1825ab8dc97d5cdee49c,32,60),(0xed1eda138b2960e6869de,33,48),(0xd7046bbc3d396b08d834a,36,41),(0x11fc6ca133b465dc0ac7ba,36,43),(0x133374665fdbd57f4fd83,38,57),(0x180d297ae79cfb9fc4138,38,60),(0x3a8bb18519b8f1af6f9e4,38,61),(0xcc04318c9c293d7dcae8,40,43),(0x72f9d541e6bcc7164ee8a,40,45),(0x439849fdf6767f6ce3eeb,40,60),(0x11b05dc9f9c613c79d4ac0,40,61),(0x300f54c970f99c8bac6e,41,43),(0x22d79c43586a21dd7ebda,41,57),(0xd77f1a3e9e94956b6ba38,41,58),(0x56f419a2cf0bfe5256df,43,43),(0x12109bb6fda70ab0f83840,43,44),(0xa8678003cc59a455db8d1,43,48),(0xe7b094434aa298c2222af,43,51),(0x3a844d2f44e5b63b443ef8,44,52),(0xae5206d2970c26325a0205,44,54),(0x1f2ea228efe3a2752ef50a,47,54),(0x52014acc813eb6b95ed766,49,56),(0x729ac1eeb51192f2c27dc4,49,62),(0xd23fbc5fde8464feb84de1,58,58),(0x3782ecd3678092d4726180,61,61),(0x32f3ce4def8adee8e40a0f,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3161

namespace W113Vega13.C08.N3164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1831f4d8c8b56a61d356ff6,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1ed5873383017b28d8c2e2,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x71d4a707c0218818beb2e4,0x1100100121100,[.raw 2 0x17df75f 29 0x133020a3d283b0a3a0a371930052e1e2d012b0a270a20101d02183719]⟩,⟨2,0x19df02ccb0612c7ef8abc2,0x1100100111200,[.raw 2 0x17df57f 10 0x13302013d0137013606]⟩,⟨2,0x8fc00506c6ba9a4de44b06,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x5a77f1437a341bc2fa8d5c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x35c578f350f071abe7b3f8,0x111021000011,[.raw 2 0x357dff5 19 0x12f02193b193a1933192d012b01263224320f]⟩,⟨2,0x1580eb3b44bbce82968d6e0,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0xa01df3ee413cdc79c467dc,0x1101021010001,[.raw 2 0x177ddfd 10 0x13b0133013006012702]⟩,⟨2,0x84f0314145ab13b7677200,0x1000120111100,[.raw 2 0x1fdf55f 19 0x193b193a1933192d012b01263224320f012f02]⟩,⟨2,0x1100028f4a09a059321e0b0,0x110120101100,[.raw 2 0x35df75f 34 0x193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819013b02]⟩,⟨2,0x1567a9e799b66cd90df4ae0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x14002012c02]⟩,⟨2,0x1a7139f85c412d0b30ee8e,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x29925005be16958f7abede,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1581d6adf86d38ea1db67c6,0x1010010001211,[.raw 2 0x1df7f75 10 0x1400201370136012c06]⟩,⟨2,0x110ffb6d8fa6d5a9105128,0x10120101110,[.raw 2 0x3ddf757 10 0x12702013b0133013006]⟩,⟨2,0xd11a858a99f5ac9d477ec8,0x1000110121100,[.raw 2 0x1fd775f 19 0x193b193a1933192d012b01263224320f013f02]⟩,⟨2,0x85ee1dbc7ccbf547feece,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040136012d012c06]⟩,⟨2,0x9bb186890f971494542e94,0x1110010001102,[.raw 2 0x15f7f5f 33 0x1400133013006233e053d2d3c0a3b143a19391e360a34012b14270a1d1c194b19]⟩,⟨2,0xcbe2d01de57ec9579f0d4,0x1010020001111,[.raw 2 0x1dfff55 12 0x1400201370130012c022408]⟩,⟨2,0x272a9e0440bde1e3042d26,0x110201010011,[.raw 2 0x35fddf5 8 0x13f022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3164.length) := [(0x5c9dfbb69d8c76437aa982,13,48),(0x16aa742b2729848eb01de74,13,61),(0x33724d7b87dd848c79a8e7c,14,64),(0x495fb00e273894f7642afa,16,43),(0x7fc4175f3200871f5c101e,16,58),(0x15b36042b39fa506536ad0c,16,64),(0x6622ffc1229999854e7e2c,17,51),(0x1f8f2b4802f3839b9dbb844,17,62),(0x14adca6eb105a41a93694ac,19,45),(0x2772ac943ca26afe592fb9e,19,59),(0x23047b4ea99e72591a0af4,20,25),(0x52b11f0756358c60b5ec2cc,20,36),(0x2933ad09f2254129a3e5388,20,45),(0x454e7061456cb1c5f1531f8,20,58),(0x16c0703ddc583873cca2828,20,61),(0x42052b5f81cee8f47639ce4,22,36),(0x40683d66e9ada7775efb296,22,64),(0x181c8f7f23f6d1b5cd00c28,24,35),(0x28a0c55cf87d942fc86da54,24,48),(0x100be773acc62a49b47161c,25,45),(0xa393e9b4f94ec2d0b3aa16c,25,46),(0x54a0d85cf1777faf8e1c4c,25,49),(0x13189767f9fddefe48cc784,25,52),(0x580eff872a312d5c16aee,25,55),(0x1cbb50b44d581f331992fb6,25,62),(0x1f6776af6bba02db974d4d4,26,64),(0x12f97784a3344d67a6987c,29,43),(0x4a59f1f736d903274878c2,29,48),(0x380f73033d128f052901296,29,61),(0x4bb77ab635d2781b7d5eaea,30,46),(0x38cb4fbf6d81b27132f2d2,30,64),(0x1d36d3a353b72642b56b672,31,64),(0x3e542102cc9bd1c504de256,32,62),(0xd8f59b53559c4dedbf104a,34,43),(0x143e2d66fbf2c47de9f6d0,36,41),(0x390ca68c0d9516e1dbdd60,36,42),(0x1b63b03955a193887bb8424,36,43),(0x1df0f2d66d6dfb7c75dc2da,36,55),(0x2f58cbcba21cfa0f332c734,36,60),(0x3bf7a5533095093b8a98c9,38,57),(0x45cb79ba632899fc3eb66c,38,61),(0x5ca8b7e668d88c06eec993,39,58),(0x18c01a09c867ea56ba2350,39,60),(0x511ac56312ffbc5ceaea6,40,48),(0x2d3ca5c7d3a7f42f6a863e,40,58),(0x1d06353826a1cb0b83156f,40,61),(0x43eeb5345c18149364f883,40,64),(0x44f9df94c1c60d004920c,41,43),(0x2eb5310f425f96a7083555,41,57),(0x59a32c910d7bc7169513fe,41,58),(0x88fbe6e091d7be8979493f,41,60),(0xcfae89d6320dab0e267e1,42,45),(0x3269bb059cca23a34b1c18,42,58),(0x80ec7449b13eb0acd78c9b,42,60),(0x4c62c2bb347d73c8b8f35,43,43),(0x67de09a200bd7ae81a898a,43,45),(0x6fe669bb0668475ab5d19c,43,46),(0x82399b2d7b7f82cedaad2e,43,48),(0x2ff825fee35b560921ba1b,43,61),(0xb230875c0199a5641f851d,43,62),(0x55688aadff2903bba679304,45,58),(0x6806e43c297613d1131bf04,46,57),(0x38e48dc7499f177769dd952,48,48),(0x2889f4eef32de39d69cc4c9,48,61),(0x70d38e4a13447d3ea5a157e,51,51),(0x229deaf101bfc96787dfd20,52,54),(0xf1541e6fefdbd8835a87847,52,59),(0x2b6577efa7e5d831f742d47,54,57),(0x78f2dfb5e584c1b8d92f223,54,60),(0x2f7d4f94419af1d16ccc320,55,62),(0x3e36286998ec9d615ead93d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3164

namespace W113Vega13.C08.N3166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x25bec912262c768081ad40,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x162a4c888ed142e1dd3850,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193c012b01261907]⟩,⟨2,0x54327c24b5f1d3fe11ce60,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1d7585e21cb0de7cdf89a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x25bf4cb22a0b04f75f7840,0x210010001111,[.raw 2 0x3df7f55 8 0x141020140020c04]⟩,⟨2,0x781dbc516daf9d83727fe0,0x110010002111,[.raw 2 0x35f7fd5 6 0x14102013e02]⟩,⟨2,0xae8aa15325dd867b29b110,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x3666c12b342d422893a580,0x110020001111,[.raw 2 0x35fff55 35 0x1410202ac40193e4b3b1936323001c82e642d012b062603c2243c196418320c03c21b]⟩,⟨2,0x6f36ce7f9dd91f7d24da80,0x1100100121100,[.raw 2 0x17df75f 29 0x133020a3d283b0a3a0a371930052e1e2d012b0a270a20101d02183719]⟩,⟨2,0x7f8c1ae146b9f074925640,0x110012000111,[.raw 2 0x35f7fd5 14 0x1410140013b0136012d0a013e02]⟩,⟨2,0x516142697f6647d164200,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13e0201410140013106]⟩,⟨2,0x1bb4c1e7b32d1f5e8a2c80,0x1000120111100,[.raw 2 0x1fdf55f 19 0x193b193a1933192d012b01263224320f012f02]⟩,⟨2,0x723cd7b904e0409d8b08f0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x13ea2c1e88aadce63e2800,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3301acc7372ad1e8a4960,0x1012010001111,[.raw 2 0x1df7f55 10 0x13d0133013106014002]⟩,⟨2,0x1dae06822c66d7e27fcf0,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13e02014101400131022408]⟩,⟨2,0xf4ca9e54573d5023bd00,0x1000110121100,[.raw 2 0x1fd775f 19 0x193b193a1933192d012b01263224320f013f02]⟩,⟨2,0x5f405056b3462b3878cd70,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013f02]⟩,⟨2,0x50e5b807614910bb165b40,0x1001021010011,[.raw 2 0x1f7ddf5 31 0x13b021941193c02c53a02ac300c2b012a012878200a1e01e610140f05a317]⟩,⟨2,0x5ed6225586ce4a5a6702e0,0x1101021010001,[.raw 2 0x177ddfd 10 0x13b0133013006012702]⟩,⟨2,0x14274d4abb597dcb493eb0,0x1001010110012,[.raw 2 0x1f775f7 12 0x13b022204013d0136013306]⟩,⟨2,0x1e61746e73127bc871c380,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11014002]⟩,⟨2,0xd3c7e78919af241346430,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040136012d012c06]⟩,⟨2,0x1b4763f170ac0339c0b140,0x1001012010011,[.raw 2 0x1f77df5 10 0x13b020136012d012c06]⟩,⟨2,0x215ff8fcffe2ee7c76ed40,0x110101001102,[.raw 2 0x35ddf5f 12 0x13d0136013306013b022204]⟩,⟨2,0x64299102df4738e4c8df10,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x82be43fa319e275a41390,0x1210010101100,[.raw 2 0x1df775f 10 0x1330130012d06013902]⟩,⟨2,0x103115a9af86be6d922450,0x201101010011,[.raw 2 0x3f5ddf5 10 0x1390201330130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3166.length) := [(0x34e5ae2c056e1677365b00,14,57),(0x11c62dac289c449c61461f0,14,59),(0x307add923b92df8375b5790,14,65),(0x5a6eb60af95e278fc2b0fc,16,43),(0x1c40e8bd1340c42e15abc80,16,65),(0x19ece44be1dc1819446d460,17,51),(0x9584c2c549939001595720,17,64),(0x32d5452bd1c8c89dbe1e40,19,59),(0x39fa6f103b4c746674069c0,20,36),(0x1adaf1423ec7b42032ec0a0,20,45),(0xcb72a7ce0f044ae884eae0,20,65),(0x15b3285f93887c095f61110,22,45),(0xaf46bb2de626d93fa28230,22,59),(0xf64252c068bbafc118c,24,43),(0xc0ca3babebcc8c6907bbd0,24,58),(0xaa74f1f352dd1a62e90640,24,65),(0x623ae12cf4bfaa9b655e0,25,25),(0xc0aca9650b58ce6b264f4,25,43),(0xed81b5955704a93d972a50,25,46),(0x76a8e9d4322fcc8f8e3960,25,52),(0xfdf207846dd1ad8f433a20,27,36),(0x17ee5f947da75c8ff43c0,29,36),(0x40ad54d8ae79286831640,29,54),(0x5609d9a2b5981e2ede5c30,29,57),(0xb1f50eaaccdbac25233fe0,29,59),(0x8770815f49a2e3d8ef9760,30,36),(0x99505984f892172085a56,30,43),(0x3b250e8d5ae136257b9420,30,54),(0x1fb868052af844dc10384c0,30,60),(0x4915a6bfe1ddd281b46b70,31,57),(0x4b5f10c31faf39fafca1d0,31,60),(0x246119e5a912cae4e0caa0,31,65),(0x4a70748f8bd522f3bcb5c0,33,36),(0x179f9a7e2ee4a88f9832920,33,48),(0x340432d9c67b1a57dab40,36,42),(0x1f4b8d9ead16219cbe317a,36,43),(0xd6ef675aa8d987374668,38,58),(0xfb1d3c89b429b2d9c2030,38,60),(0x19d7ef3d0626cea87d5ac0,38,61),(0x1fa2963f7f41a39ca0d848,38,62),(0x228a95a845d48d96e127028,39,58),(0x1dcf73a09352df3e32e1f,40,43),(0xc2c78069476aa8596ba80,40,45),(0x12a36bbd598384d99163f0,40,58),(0x33d3e50695f415367eff40,40,61),(0x51911eea922a282274cc8,41,54),(0x7cbeaa20be8109546308,41,58),(0xada83a35564a0138eac0,41,60),(0x26550caf5c856cb5c84e8,41,61),(0x260b8cc0262ba7603327a0,42,45),(0xf2d72eb8237acaa579468,42,57),(0x25f2b88e71b52838258cd0,42,58),(0x4ea6e74ad7fbb50db5a28,42,60),(0xdb71570f69308e2091018,42,64),(0x6b2dc746656f3bd8a578a,43,43),(0x66adef808c7dae50272765,43,44),(0xb3e0bda3b3064811069dd,43,45),(0x1d2ceda5d49c29680f1dcb,43,48),(0x74c8a3b77516d81e5e4a,43,56),(0xffaa4a2d8d0f63a519b14,43,61),(0x1d8af580920f97e26d2ca4,43,64),(0x2632915bb671ddcb85d75e0,44,62),(0x3d56b574d4350b9139b4350,51,51),(0x10b61404ae670a91cf0dbf0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3166

namespace W113Vega13.C08.N3168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x26c545a83c042571db1a54,0x110012001111,[.raw 2 0x35f7f55 16 0x142013d013b0136013302230c014102]⟩,⟨2,0x222a4c0c0263b447d78c9a,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11014002]⟩,⟨2,0x6e775d425b63428c9086da,0x1100100121100,[.raw 2 0x17df75f 32 0x133024b421941643d193b64373230642e062b1927012628201e1d141901e11b]⟩,⟨2,0x1016cf8145603ba4775c84,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f020142013e013406]⟩,⟨2,0x47b2b876845fc99d1e30ec,0x1002100111100,[.raw 2 0x1fdf55f 10 0x142013e013406012f02]⟩,⟨2,0x528ef15f6693f550f7af86,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x5275a5311b68a3c5dd51e,0x101101210000,[.raw 2 0x375ddff 23 0x1400202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x2f229ec9bf192295e9224,0x1001100111200,[.raw 2 0x1f5f57f 16 0x142013e0134060142013b0136022308]⟩,⟨2,0x77b808f182ced757328066,0x110012000111,[.raw 2 0x35f7fd5 12 0x142013b0136022308013e02]⟩,⟨2,0xa7127fe250c716b357b22,0x110011000211,[.raw 2 0x35f5ff5 16 0x142013b01360223080142013e013406]⟩,⟨2,0x664abb66df7d2fafa39e4,0x112010000111,[.raw 2 0x35f7fd5 15 0x242013f013401320130020b013e02]⟩,⟨2,0x5661c8d6dc3438c79f47d8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xe77f1bf561d780235bd42,0x10110201100,[.raw 2 0x3dd7f5f 45 0x1eb420298412d3d5a3c02ca3a01913601b93003d62d0f2b04280a2701b4242620048d1b01390133012e022308]⟩,⟨2,0x8bbab2ed43654a59db35c,0x20110101100,[.raw 2 0x3fd775f 43 0x1eb420298412d3d5a3c02ca3a01913601b93003d62d0f2b04280a2701b4242620048d1b013f0133012e06]⟩,⟨2,0x22af4e7942d9e78344f0a4,0x110120001110,[.raw 2 0x35dff57 21 0x14202193619351930192d022b022628190a126411]⟩,⟨2,0x1d24d6b8d8f176d970ddac,0x120110001110,[.raw 2 0x37d7f57 33 0x142027341503f283655341e305a2e01962d032b02280a231220101c0e1201cd1b]⟩,⟨2,0x5b2627b9a3a571ce6ce8a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x11fcfbeab2d49f3bc41f92,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219361930022b012801261e1d0a140a116411]⟩,⟨2,0x2a8287f77391ea472d4d86,0x1010020101110,[.raw 2 0x1dff757 36 0x12d0202ac4002ac3b02ac3901af3304d8300c2b022901fa24018c1f01be183210068717]⟩,⟨2,0x16364add21c15b554fc38,0x1101021010011,[.raw 2 0x177ddf5 41 0x13b020b0401eb420298412d3d5a3c02ca3a01913601b93003d62d0f2b04280a2701b4242620048d1b]⟩,⟨2,0x597d4ce0680e7fe2850c0,0x121001010011,[.raw 2 0x377ddf5 19 0x13f021942194119361935322d012b0128320f]⟩,⟨2,0x1c86bd9111b13fed2461c0,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0x12c6efa4d3405fde5e0104,0x1001012010011,[.raw 2 0x1f77df5 10 0x13b020136012d012c06]⟩,⟨2,0x21afa212d04ce2cd3e460,0x1001021110001,[.raw 2 0x1f7d5fd 21 0x193619351930192d022b022628190a126411014202]⟩,⟨2,0x36fbcf5623a81433fac36c,0x1001001110201,[.raw 2 0x1f7d5fd 21 0x53d053b0a360f34052d0220041904111411014202]⟩,⟨2,0x1a4c25d1d732ad0dfb398,0x1101011020001,[.raw 2 0x1775ffd 35 0x13b013301300623423c41143e0a3d373c283a193705346e2d042b12210a20181d781b]⟩,⟨2,0x2d836679651f7c6d40c8fc,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x19d3e81a8396864cc875b2,0x101101010201,[.raw 2 0x375ddfd 32 0x1e420f40053f1e3b463a28390f374b36052b04200a1d28111a0e019b1b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3168.length) := [(0x1ff97818c3e117da32bff4,13,14),(0x3243fd350cfda3bfae9500,13,61),(0x8790b80283db3e60c30520,14,14),(0x201125fcc226b6eebfb292,14,59),(0x54464e4f7cc9c5517ff40,15,43),(0x2f8218e6b4e9ee7d23d924,15,51),(0x3b778c908d52e4d8fa241e,15,60),(0xd36d01b5ff210ee9819546,15,66),(0xa81ea7fbeea4fa49fa072,16,43),(0x91dcbb18162d1662042d08,17,18),(0x9e4bf0c3a977d7f434fbca,17,51),(0x344e76f9988718af9a4004,18,65),(0x3a142dcb198a69684d4d8,19,19),(0x25ae01617cf05004a1110,19,43),(0xcc3edcf1e0e59c3fd3776a,22,45),(0x89935c864a10f5b71e0f34,24,45),(0x194ea0a1faa2496de6a5ac,25,25),(0x4d4c2f746f862a901ce24a,25,46),(0xae801de1bc758b9a7df164,25,65),(0xdfcc42981bef13c38f4c6,26,43),(0xac21f932818ca70cb7c418,26,45),(0x86963a1d9c5803ea7650a,27,43),(0x7386c0d4d3fd83504a58,28,43),(0x98fb1b71aa372bb26094b6,28,65),(0x3d62f9092cf157b1edad4,29,29),(0xafdff3998adb2bb378d68,29,47),(0x4ab0abc101823ccc277de8,29,57),(0x62f34be6b3ca9251d0030,29,63),(0x4b04efca209667c391b0c2,29,64),(0x4c97b3440c921fb7e91d2,30,43),(0x61ceca8629a9e85c8739a,30,49),(0x6089d34ff66ca47274d326,30,54),(0x2e8b89deb585930651e2ca,30,58),(0x1623710a74e57cb5aaac30,30,66),(0x716ebfff5c03a67bdf8dd0,31,45),(0x63d83e5f66c0bb2bebc5c0,31,60),(0x773f5ba2ad873657c74a8a,31,63),(0x506fa9ee5c79c8fa105120,31,66),(0x62418d7be26437269dab06,32,66),(0x4c398f7a823318f34542e,33,43),(0x11d6b65e118b7a85460e08,35,41),(0xdaf15deea1bdcb3c36a6,38,43),(0x181ca9c77173fa7fe51212,38,45),(0xc4a62d3b4c50d8daed4e4,38,58),(0x1342f798edfd13103a02bf,38,60),(0x9e5021209bc15bd22c45f,38,66),(0x59d62bd3b9d7f5ddd30e93,39,58),(0x383183b04111ce3f90e49,40,43),(0x17abe127ca24f1749b22d,40,58),(0x3e1edd73a6d1cb11bad5f3,40,61),(0xdc6dbbf8557d62e5eb5d6,40,65),(0x1373935e460cdacd84796,41,43),(0x2dce57c04835be3ac05b4,41,54),(0xffc28fff5304e4dc08ec4,41,57),(0x58649df3ce8b7093f8172,41,60),(0xca58aab3393d6b22d3277,41,61),(0x10724834e7fe387f68792,42,43),(0x38cdc8e34fc91cfa90cf1c,42,45),(0xa3c334b1eb4d6e2fa69d6,42,54),(0x15fad15cd77179797d6fe3,42,58),(0x124d6139403c2f298d508f,42,65),(0x2e91959831144617966546,42,66),(0x39a6180040a80d81586e06,58,58),(0x1d246e5bcaea7dda390a931,64,65)]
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
theorem conclusion : AffineWireTree.Solves t3168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3168

namespace W113Vega13.C08.N3169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,92725,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x21d3a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,79170,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x280b0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,15746,0x1000120111100,[.raw 2 0x1fdf55f 19 0x193b193a1933192d012b01263224320f012f02]⟩,⟨2,4342,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013b0136012d06]⟩,⟨2,76604,0x1010012001111,[.raw 2 0x1df7f55 14 0x13d013b01360133012d0a014002]⟩,⟨2,11670,0x1012010001111,[.raw 2 0x1df7f55 10 0x13d0133013106014002]⟩,⟨2,93949,0x1101001210001,[.raw 2 0x177ddfd 8 0x142020b04012702]⟩,⟨2,15434,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,53141,0x1001010110012,[.raw 2 0x1f775f7 12 0x13b022204013d0136013306]⟩,⟨2,97292,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020142020b04]⟩,⟨2,8961,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,70080,0x121101010001,[.raw 2 0x375ddfd 21 0x19361930022b012801261e1d0a140a116411012d02]⟩,⟨2,78315,0x110010201111,[.raw 2 0x35f7f55 27 0x463c4630032b018c231c1f021e021c1e1a1e10020e019115014102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3169.length) := [(2638,0,0),(3741,0,1),(5771,0,2),(4381,0,3),(3227,0,4),(3912,0,5),(4360,0,6),(3881,0,7),(3935,0,8),(4729,0,9),(4193,0,10),(4647,0,11),(4952,0,12),(2912,1,1),(3422,1,2),(3662,1,3),(4882,1,4),(5717,1,5),(4433,1,6),(3526,1,7),(4422,1,8),(5582,1,9),(3388,1,10),(3396,1,11),(3705,1,12),(0x1462d2,1,48),(3082,2,2),(4218,2,3),(3224,2,4),(2959,2,5),(4121,2,6),(4132,2,7),(3917,2,8),(4319,2,9),(4642,2,10),(5210,2,11),(4841,2,12),(0x1fae91,3,3),(4382,3,4),(4507,3,5),(4517,3,6),(4368,3,7),(3775,3,8),(4013,3,9),(4344,3,10),(4278,3,11),(5137,3,12),(0x2b766c,3,48),(0x132680,3,51),(0xca5b3,3,54),(0x36c426,3,59),(2537,4,4),(4963,4,5),(4297,4,6),(4822,4,7),(4711,4,8),(3959,4,9),(4258,4,10),(3996,4,11),(3861,4,12),(3127,5,5),(5606,5,6),(2121,5,7),(3798,5,8),(5718,5,9),(3423,5,10),(3479,5,11),(4900,5,12),(2379,6,6),(3281,6,7),(3965,6,8),(5381,6,9),(3521,6,10),(3045,6,11),(4688,6,12),(3490,7,7),(5073,7,8),(1929,7,9),(5836,7,10),(6064,7,11),(3509,7,12),(2499,8,8),(3554,8,9),(4820,8,10),(4286,8,11),(3498,8,12),(3243,9,9),(3184,9,10),(4186,9,11),(5128,9,12),(2488,10,10),(4220,10,11),(3773,10,12),(2374,11,11),(3857,11,12),(2676,12,12),(0x317735,12,45),(0x9d9f2,12,54),(0xc3ba0,12,58),(13645,13,43),(87105,14,61),(0x446bc,15,61),(59202,16,43),(0x90bce,16,45),(0x65ed3,16,58),(0x222bd,16,60),(3578,19,43),(4029,22,43),(0x4ad9b,24,36),(0x1a4f6,24,58),(0x46aaf,24,60),(0x36bf8,24,61),(21322,28,43),(0x5a9bd,29,58),(0x38fea,29,60),(4497,31,43),(0x24767,31,48),(0x2ae7b,31,49),(0x2393e,32,61),(96,33,43),(0x3b6d2,33,61),(0x106eaa,35,49),(50412,35,51),(0x55d44,35,62),(2210,36,43),(0xb0848,36,49),(0x2e984d,36,51),(0xa8338,36,58),(0x2ea3ec,36,63),(0xcaff2,36,65),(46659,38,61),(1615,41,43),(70601,43,45),(23160,43,46),(7448,43,54),(39534,43,61),(0x1aa83,45,45),(0x16f405,45,46),(82701,45,48),(0x1532ee,45,53),(0x1eeaa9,45,60),(0x4de7d,45,62),(0x278a1d,46,56),(0x296c8,46,58),(34065,48,56),(0x7606b,48,60),(0x14b6dc,49,59),(0x25c321,51,51),(0x53665,51,54),(0x891e3,51,59),(0x78aa8,52,61),(9314,54,54),(71604,54,66),(0x2aef2a,56,60),(0x45148,57,63),(0x98905,58,62),(0x34d27,58,65),(0x64dc3,59,62),(0x53d1c,59,63),(0x83350,65,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(443,![27,4,32,0,-21,6,10,-40,-14,24,-11,-9,18]),(408,![22,-40,36,0,-25,-40,-11,23,3,-21,20,16,4]),(1206,![4,19,-14,0,8,-19,27,-26,-2,-18,22,40,14]),(1267,![20,-1,21,0,-10,-13,-15,12,-22,26,-18,40,8]),(639,![8,1,-7,5,-4,31,23,-40,-16,34,-21,-17,21]),(420,![2,-25,-2,40,5,1,4,8,-16,-19,5,1,26])]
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
theorem conclusion : AffineWireTree.Solves t3169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3169

namespace W113Vega13.C08.N3170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x15d455150b2506f146ac7cd48,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e3f193b012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x847c540d4fcd76d5077258b2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xaa6790c5867ae54d47fd8cf0,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0xac7a7e4ed9fab1b14dc401ca,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193c012b01261907]⟩,⟨2,0x2dbbfc652efae7b720ff0a4e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xa4003d6b763ed20d687e2d0,0x111021000011,[.raw 2 0x357dff5 23 0x12f021e3f193b012b02210a2002190c180a10020f3c13]⟩,⟨2,0x90bb213ec518ebd07f6657e0,0x1100100121100,[.raw 2 0x17df75f 29 0x133020a3f143d1e3b14371930052e142d012b0a270a20101d02183719]⟩,⟨2,0x38e62791d5cce2ac48bf4a44,0x1000210101100,[.raw 2 0x1ff775f 23 0x13f0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1adf6be7895f96c5a83d5960,0x1000210101110,[.raw 2 0x1ff7757 25 0x13f0139012d0619361930022b012801261e1d0a140a116411]⟩,⟨2,0x30768cf45a9425f073a67ec6,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0136012d06012c02]⟩,⟨2,0x15ccaadfe313ebc0fd775b61e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x597dc915bd11c8ffb528b7d6,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13f02323c322f012903cc232820661d141c281a141514131e0d02e317]⟩,⟨2,0xcec4a56a84267c02a3758544,0x10210101100,[.raw 2 0x3df775f 25 0x2d3f143a1930282d012b05270a20101d021432130139020c04]⟩,⟨2,0x3176a2da73d9357295f7229a,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x5382b629555fe25d0ccf73e2,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x64ffaf1b6d0a7d520ebb9ee4,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x292ea19e6c0b8a3c1529b4b4,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040136012d012c06]⟩,⟨2,0x50c1ac0e236af70105a77e68,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b0222040136020304]⟩,⟨2,0xd62c5e5846bba260db48935c,0x111201010001,[.raw 2 0x357ddfd 25 0x19361930022b012801261e1d0a140a116411013f0139012d06]⟩,⟨2,0xe965f91c932fd708bae73e8,0x111001210011,[.raw 2 0x357ddf5 29 0x323c322f012903cc232820661d141c281a141514131e0d02e317013f02]⟩,⟨2,0x25e52d790929b117d729fa16,0x110010200111,[.raw 2 0x35f7fd5 27 0x53f0a3c0a370a36053205300f2f012b1423021e06101917013e02]⟩,⟨2,0x568389e84ef20112a598a01c,0x11021001011,[.raw 2 0x3d7df75 12 0x13d02013701330130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3170.length) := [(0x140065858556c7ffecaaaab92,13,48),(0x2eed0d683614f33f463fa2bc2,13,51),(0x199e70ecd0dc237c4dcedcf90,14,14),(0x37a465fef6b512a2edce531c,14,45),(0x30e9f66fc5e208791371ebd00,14,46),(0xc33e93694281dada112685f2,14,49),(0x2ae49879b0223960b4d1d1dd0,15,45),(0x817b18f4c5739904844a1b62,16,43),(0xb78d76904e7b6516dc084c06,16,45),(0xd3493db360183c493504ace0,16,51),(0x8ab79498e108d6bb75fa7d8a,16,56),(0xb1f74d180d398612417d4d74,17,18),(0x9a6654b2233078203fd583a,17,62),(0x1dee2291f2e191c26871f06,18,43),(0x15da026193ebba0c4d4e705b4,18,51),(0x1e23101dacf88e8ca808a500c,18,57),(0x158af139804ab338771834074,19,55),(0x1af47e8b4ce115993c78b568,20,43),(0x6699521627f9c8aab6aa683e,21,52),(0x2b44193889d243d3eacdeeba,21,54),(0x46d7e61af99d1309355fe80,22,43),(0x1d339fd46c6e553923c21f734,22,45),(0x2ef25b1335eb82af35f323008,22,59),(0x15798025ded2eea4006be3096,22,63),(0x11bca4d8c28978beb7384a4c,24,43),(0xde304bc049ef7f97cbf67cf0,25,29),(0x1531397a42c67fe71247e73f6,25,52),(0x19ac2573358723e8b3ac8561a,25,62),(0x1a9bf2075dd6290723a58578c,26,63),(0x18a7730e93c3e029cf901e91c,27,61),(0x10f7d5598797d8e060d97fcc,28,43),(0x5a56311d365db3e48c7bae00,29,29),(0xc28144543af4ec646674b198,29,32),(0x17a3b89f045e4c98c3a3b4098,29,54),(0x4035f495dbac451d1bb19c92,29,55),(0x2700645b5fdd3e75151b22882,29,58),(0xb3cad3dfc88b49bb3159243e,30,60),(0xf1dc239365631477b9b23caa,30,63),(0x2f75f0819746198b48c938cf6,31,45),(0x4598375843a9aba5755ab82b0,31,60),(0x2021d01bf966f531dc7b9364,32,43),(0x1caea929d089aa894f251627e,32,62),(0x11fa47d86017416e781dde466,33,46),(0x1b3573bd246d73cc9107e4b6,33,63),(0x29bd849b538ca0194e649440,35,38),(0x9b604fd35ee9a3b54de1a560,35,40),(0x28497699bc2ce3330e78845f,38,48),(0xb6aca8435346c856733732ca,38,60),(0x3533b20df39e5697db694fe,38,61),(0x13b22130f78cdd54db62e279b,38,63),(0x7ad1fef9f258568fd0cee2e,40,43),(0x1ff7594aa4402728a96d4d07,40,56),(0x3e9a4fd139252a31a884e53e,40,57),(0x23f02144135897fe7286eba4,40,59),(0x6f63dce5ae1c1d4e95740011,40,61),(0x399d94cbbbcbbb87df2fbac5,41,58),(0x5431cf582314b634b5981bd,41,60),(0x24b4c9a456410bb8e5118bc,42,43),(0x3a875e422ebd0cf1a9a66a21,42,45),(0x914a38a86979c460c4aaa5cb,42,60),(0x275ccd2b46c9ad9af20ca022,42,61),(0x7dfcb95fb2c3bc15565cc6b9,42,63),(0x41a8e9255e6a191779575a2,43,43),(0x442059386487dd96a4bc618c,43,54),(0x1005b4f5cf7e02f2ec26a003,43,63),(0x51c6baed2d30fad6ea3a0fbd5,48,48),(0x1b9ef69cc5ca91162a3b07c2,52,52),(0x2f331b2f75d0051230d12bc53,54,54),(0x2e51f0f6c8315a24365c4011,55,62),(0x1dfab6342b0383c4880db7e0d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3170

namespace W113Vega13.C08.N3174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x71245094b60e9e7fc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1b109a2d9c840269a,0x211011001011,[.raw 2 0x3d75f75 8 0x12f020304013d02]⟩,⟨2,0xef5d31486b231d3e2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x7c17457193addd500,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xc5f3d3465bce5f026,0x1210010000111,[.raw 2 0x1df7fd5 10 0x140013d012f06012c02]⟩,⟨2,0xc5b389c8daaf1e98e,0x1010010001112,[.raw 2 0x1df7f57 11 0x14002192c012b012a1907]⟩,⟨2,0x681bdf347be104148,0x1010020001111,[.raw 2 0x1dfff55 31 0x140023c3f193d143b1e3a0f372d300f2d642c022b101d1c1906181a106e1b]⟩,⟨2,0x4aa43dbe3e7fb098a,0x1100100111200,[.raw 2 0x17df57f 14 0x13302013e013b013a0136012d0a]⟩,⟨2,0x453d89325b0ab8b6,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013e02]⟩,⟨2,0x547f93d8a2aa63a7c,0x1001210101100,[.raw 2 0x1f7775f 8 0x13502013e022404]⟩,⟨2,0x3fb4b3fe8cd70b13e,0x1000110121100,[.raw 2 0x1fd775f 27 0xf3f0f3b053a19331e2d052c012b1e24021e0c1804173c17013e02]⟩,⟨2,0xd00aaa4830a825a1e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3b954094a0664cbb8,0x110120101100,[.raw 2 0x35df75f 34 0x193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819013b02]⟩,⟨2,0x136a8108b044916e02,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0x85c9bee2131904e82,0x1101021010001,[.raw 2 0x177ddfd 10 0x13b0133013006012702]⟩,⟨2,0x2abdd63a5029417c2,0x10120101110,[.raw 2 0x3ddf757 10 0x12702013b0133013006]⟩,⟨2,0x1607872ddb1250ffa,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040136012d012c06]⟩,⟨2,0xb9f97d474b27a4576,0x110201010011,[.raw 2 0x35fddf5 8 0x13e022404013502]⟩,⟨2,0x4ac7ea43f066ff94,0x110201011011,[.raw 2 0x35fdd75 14 0x13e0224020306013d013a012e06]⟩,⟨2,0x988d9c91efb0b5844,0x110121001100,[.raw 2 0x35ddf5f 10 0x13f020304013b022204]⟩,⟨2,0x257203b60347874ec,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x13b022204013f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3174.length) := [(0x11a1a8d8879b7c1b71e,1,46),(0x77c123b8691f2b640,3,14),(0x87524050732934a96,3,43),(0x9f7daf803daf5459e,13,48),(0x11124da35e8eaeea56,13,57),(0x182fa26c66a9881416,13,64),(0x39477c19f344d9c152,14,64),(0x5f558617bbd1c5bd4c,15,64),(0x2ef28d94383e1422b0,16,35),(0x39e1742733a3b91f30,16,48),(0x1598a79112867988c4,16,57),(0x20dae1e15390f2afba,16,58),(0x11ac85b2b72b93b6d2,16,60),(0x16436a46b03a280880,16,64),(0xf20c9317fa391b854,17,44),(0x2b178eca7f17ceeb7c,17,59),(0x142b21ea17c816cc74,18,36),(0x45990980e7870aea,18,43),(0x2a9b27a3797a2ef7c8,18,44),(0xc2cf4a80e3760bc40,18,45),(0x11eb2d5cc3b46acf26,18,59),(0x19a5370c0a9fd09ac,19,36),(0x86b45bac736094f7c,20,45),(0x4578b1ae89b1903c8e,20,58),(0xe3ead02920ff49e4c,24,35),(0x1f38707765162d0086,24,48),(0x376ce858a6a56a1f4,25,44),(0x3f576d70e18d93138e,25,46),(0x2da84f85cb3208680,25,51),(0x407c53bd40f829be66,25,61),(0x326d1ed6f02daa2ba4,29,35),(0xfb0b290f687bca03a,29,47),(0x389ebe6fb311e8cbe,29,54),(0x110229976032d13420,29,57),(0x1509e33f0a634c4178,29,58),(0x1ba3fb3fae668ec344,29,60),(0xdc2e34748065100c4,29,63),(0x30b7103396e8075e90,30,46),(0x723249810e335b044,30,60),(0x1c7d2afb7b89622040,32,44),(0x2f82c3ae6c5d5f964e,33,46),(0xc7be49747272561a2,34,43),(0xf562907ff1c181e4a,36,43),(0x1e3d942ce620c5ae0e,36,52),(0x10ffd948f8963d5aefc,36,60),(0x4cf0d96e6318d042f,40,58),(0x4538de3fa9be6b10,41,64),(0x3c1d4de286c0a39e,43,43),(0xb04be33aa512fa662,43,44),(0xea66d9766565480d7,43,46),(0x47ec8b60a1b7910b8,43,48),(0x617de587597d78aaff,44,48),(0x3b8c53dd32398cd9f3,44,54),(0x3cf8892957124b112,45,46),(0x2f4dbfdb91b4ed09fa,45,52),(0x56123059ab120dfdd1,45,58),(0x374875dd4717437089,46,58),(0xc9c1e8984934be809,46,59),(0x3f6ebc345ddce5ca17,48,48),(0x25993a7fb26d42ce9c,48,57),(0x18e13cb5e973044522,48,58),(0x87bb29b5a82505a209,51,51),(0x5055f36ba4b038e9dd,51,61),(0x3d6cb7e65491355425,52,59),(0x400ce4ba1b7c57ce47,54,60),(0x3b55b5cfa61e5bb8cf,54,63),(0x92dd5f2a0c153bcfc,57,61),(0x43f555e87e67af6c95,57,63),(0x28894a3d78e1e1db0e,58,61),(0x20b25a1a48f2b5cecb,58,63),(0x1a61e9a2f39dd40ff5,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3174

namespace W113Vega13.C08.N3176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x14bce8a812bcdcdaf9c7ffe6,0x1001010210001,[.raw 2 0x1f77dfd 38 0x2c541644003903d01af3a4b3402ac3001af2d102b0628642201b419321805ee19013c020604]⟩,⟨2,0xb4c3429d7910b926b1ed2150,0x1001010110002,[.raw 2 0x1f775ff 42 0x2c541644003903d01af3a4b3402ac3001af2d102b0628642201b419321805ee19013c013b0136020308]⟩,⟨2,0x1971a1059e89016631eda430,0x1012010001111,[.raw 2 0x1df7f55 25 0x3741193a1931192d012b0c21021802160a110c0e5515014002]⟩,⟨2,0xe00be409b5bd6ab70087520c,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x97814b2a430800204496e0cc,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0x245936df8904cd53577bfc52,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0xb6c8885179b73836d3434bae,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x9251ca789db075fe3be6bda4,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11014002]⟩,⟨2,0x20eee3ea03c6b436b3633422,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193c012b01261907]⟩,⟨2,0x401893b84a08cc7211ccef1a,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0136012d06012c02]⟩,⟨2,0x40c7047122565b12ae32aaa2,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x11d724c61fc9da08776d04ae,0x1010010201101,[.raw 2 0x1df7f5d 40 0x6eb3606eb3505a33013ab2d462b0828022601c823281f281602b612280e0e88190140013c013b06]⟩,⟨2,0x202a76e7ca94764d4fe3810c,0x10120101100,[.raw 2 0x3ddf75f 42 0x5ee4105ee4003a93f06d23a03a93609c92d222b0428642705ee2401aa2014140adf19013b0133012f06]⟩,⟨2,0x56493821f72722ec70c6daee,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3613602da50bf674e988cd9a,0x1011020001011,[.raw 2 0x1d7ff75 32 0x141023c40783f0f3d32330530032b021f201e181a1a1904180411020d01871b]⟩,⟨2,0xff42772069eee8e127f9005a,0x1001020110001,[.raw 2 0x1f7f5fd 36 0x2c541644003903d01af3a4b3402ac3001af2d102b0628642201b419321805ee19013802]⟩,⟨2,0x22355aa3c10544bd7146d3ba,0x10210101100,[.raw 2 0x3df775f 40 0x5ee4105ee4003a93f06d23a03a93609c92d222b0428642705ee2401aa2014140adf190139020c04]⟩,⟨2,0xd30cc204d5c04aff79c65a6a,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x801159e5c6dc70ee652df4e0,0x1100100121100,[.raw 2 0x17df75f 34 0x133027d417d3f01af3e01963b7d3a192e642d062b322701263220281d321902ac1b]⟩,⟨2,0x7629573edff3d3a2083f7730,0x1001010101102,[.raw 2 0x1f7775f 18 0x141013b013a0136013302230c013e022404]⟩,⟨2,0x2ae0113298aa087059258394,0x120101010011,[.raw 2 0x37dddf5 27 0x13e02240419410a400a3f053a0f340a30192d0420021804111e15]⟩,⟨2,0x51051dffc61d73f994766340,0x110201000101,[.raw 2 0x35fdfdd 29 0x1360232412d40193b32394b2d1e2c012b3224021d021916180c105019]⟩,⟨2,0x109ded5530b73620c23aa9ca,0x110201001101,[.raw 2 0x35fdf5d 14 0x136020304014101400137022408]⟩,⟨2,0xa4c9f0f476d3622411ba1e82,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x666b910e5b35173505cd6dda,0x110101001102,[.raw 2 0x35ddf5f 26 0x1360203046441644032373232062b01290a1a2819281001e113]⟩,⟨2,0x12a841357ef380d91a03d262,0x110101001112,[.raw 2 0x35ddf57 42 0x13c013b013602030802c541644003903d01af3a4b3402ac3001af2d102b0628642201b419321805ee19]⟩,⟨2,0x17a72ff8b6b0b1bd4a636e80,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3f0a3b053a053819331e2d052c012b1e2402190c1804173c19012f02]⟩,⟨2,0x2624767cdd021e1ddc19ac8c,0x1010020101110,[.raw 2 0x1dff757 29 0x12d02323f233b0a3a41394130192c032b061f061916180a1214107319]⟩,⟨2,0x7e1651c70700003a5bd2600,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩,⟨2,0x5cce7baa14aeb5172d834a6a,0x1010210101100,[.raw 2 0x1df775f 34 0x64414b40193f193d64364b35192e01c82d022b022801962414201e1801e11b013902]⟩,⟨2,0x26e4df1013232347b7675c16,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x14101400134022408013802]⟩,⟨2,0xe14a2ce19f37c4e1dad522c,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3176.length) := [(0x2536d2d227566149beba2cc5c,13,65),(0xbb5a22927aa2262b5b7d7d98,14,14),(0xffe2a29c875f731ca551a1d8,14,16),(0xf3d2d2c72dc56a731ea9f60,14,50),(0x277feaa85bccc7632643b6ac,14,65),(0xf01757b2f9e995dac4f1955c,15,61),(0x24ef736e7b483a81325d6b8,16,31),(0x1dfe9cad9fc53d58f28b2e81c,16,51),(0x83c3dadfafc32f822bafefcc,17,17),(0x1e450fda66497b23d6fe16ba4,17,61),(0x3298e34b2579235fa4f56a486,19,59),(0x2d55a3c4b4457bdfb0cf56d68,20,45),(0xaae1ff9713213fb9782f599e,21,45),(0x8e83d9f8871d58ca057301fc,22,45),(0x1165b174c7e1053a649d1c2a0,22,59),(0x2169cfbe1cc21ba28c6ba0c28,24,35),(0x19b13d03ed9141ed24f479018,24,60),(0x57b48fdb359aa3233f7d880c,25,25),(0x499a4d94827b52f6d1784b44,25,52),(0xe4a2c648795a80f54e048484,25,62),(0x1e084dda93a4475cb655885a0,25,64),(0x47ee885d478c904efe4920c08,26,61),(0x48aab9f005118c3f45c9be300,26,65),(0x29f4c1a600efb885099354,27,60),(0x70b9d65110d5fc079e26474e,27,65),(0x7df43e540be26b37677adcec,29,29),(0xebb87cecac198d067cc0bf64,29,57),(0x9c0ad3ca73aa8bba040bf3a8,31,48),(0x490970dd5abe037b831b5a42,31,63),(0x5a3170708b56f3dccf0938ab6,31,65),(0x4325c7046ed11bdf8a565a00,32,32),(0x2d41cb9a294b7b8792d59d1c,32,43),(0x3c7290da3b38441b012c87f9a,33,54),(0x19a113b0c7186be3e369627,38,43),(0x158fb2c6deb4df4be2944516,38,51),(0x4694149b0af3ffb3feff3ad0,38,58),(0x1feb55203a15bf551a0ecb1d,38,60),(0x84d4311ff34d5df3876bd933,38,65),(0x27349dfcc65c434dbca3d21,40,43),(0x2f2037494453d4ad6a1118dc,40,44),(0x317e6a1fc2076223f0930d4,40,58),(0xa1d6d976b0dd2605cbf077,41,43),(0x23ec216da6859c98756fc672,41,58),(0x2573c160a67b6380ed5ef165,42,45),(0x22ccfa0e9668e248bcc858dc,42,58),(0x7f70104218d7c367db9edca,42,59),(0xc8a6b180c3b24d04487a295,42,60),(0x1354dc87b705e80367095f11,42,61),(0x784cc05ee7b8c10e5ca66cf0,42,63),(0x61bb430c7fc7a74e6b6e5969,42,65),(0x21960594ac1427e646d49fa,43,43),(0x64f523ca283dd70cde5ad8fc,43,45),(0x79bb5c3addf7c4d7c4935172,43,46),(0x54a2729338418fc0e026af50,43,48),(0xbd9fbea7d4fe2d35af5fe764,43,61),(0x1a4c2420185cf918d0b364d1,43,64),(0xba9dff8d1bec3f6a6352ad8c,43,65),(0x1fddcb724e8bea9627a95bfb,50,55),(0xc30d88bd10952ea8850ef092,58,58),(0x1ddff1881ede0c04cc4cde6ff,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3176

namespace W113Vega13.C08.N3179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1b4a6c769c27658919c882,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193c012b01261907]⟩,⟨2,0x27965f6319886730b6c132,0x2100100110100,[.raw 2 0x37df5df 8 0x13d02012e020304]⟩,⟨2,0xbcacc82168ddf88a92bcc,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13d02012f020304]⟩,⟨2,0xdcb4d3c4d2a6e2f973b77c,0x1000120111100,[.raw 2 0x1fdf55f 39 0x2ac43644202ac3f643b01e13803a933048d2d642c1d2b042801d2185a1701960308fe1b012f02]⟩,⟨2,0xe62a9344968cc86e170488,0x100102111100,[.raw 2 0x37df55f 8 0x141020304012e02]⟩,⟨2,0x2f8abf8badcef060901140,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x163a7d2a64b3c8ac7ee61a,0x100102110100,[.raw 2 0x37df5df 8 0x14102012e020304]⟩,⟨2,0xab344d5606b61b5f93210e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x39f083e5144ca94f1dcf76,0x111021000011,[.raw 2 0x357dff5 39 0x12f0202ac43644202ac3f643b01e13803a933048d2d642c1d2b042801d2185a1701960308fe1b]⟩,⟨2,0x11225357fe7b5e60a23566,0x1100100110200,[.raw 2 0x17df5ff 16 0x13d02013e013b013a0136012d02030c]⟩,⟨2,0xc9d027e9d1b39fa14c62ac,0x1001210100100,[.raw 2 0x1f777df 14 0x13d013a012e06013e0224020306]⟩,⟨2,0x6ef3a3a2d77676c277e2f2,0x120100110100,[.raw 2 0x37df5df 36 0x3240323f01963d4b3c323a19344b3001af2d072b022614203c1d0a1401e11b012e020304]⟩,⟨2,0x52e13b517ede77cdfbcb7a,0x101101210000,[.raw 2 0x375ddff 23 0x1400202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x13d3959ff4c7b397c77b30e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xeceac4815569fa6449750,0x1000210100110,[.raw 2 0x1ff77d7 24 0x1430219361930022b012801261e1d0a140a1101c8036413]⟩,⟨2,0x4d91c45d92225133fb9f34,0x1000120101110,[.raw 2 0x1fdf757 13 0x143020304192f012b01261907]⟩,⟨2,0x262ae556de99ee57f71ff2,0x1200110100100,[.raw 2 0x1fd77df 12 0x1430133013006013e020304]⟩,⟨2,0x3089bb95a88ab905e04230,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x14307c63877958e8bf92ce,0x110201011011,[.raw 2 0x35fdd75 14 0x13e0224020306013d013a012e06]⟩,⟨2,0x12358a15f20909466db0b4,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0x4954b8fb882c413272d10,0x111001010201,[.raw 2 0x357ddfd 14 0x13f013e01340203080143020304]⟩,⟨2,0x601f9992592e16ada98cbe,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0x35bc10bd247ee1de6b9ce8,0x1001021011011,[.raw 2 0x1f7dd75 10 0x13b020304013f022204]⟩,⟨2,0xc7d9766d823018f70fd0a,0x1001010111012,[.raw 2 0x1f77577 10 0x13b0222020306013602]⟩,⟨2,0x49242a575e356d962df628,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219361930022b012801261e1d0a140a116411]⟩,⟨2,0x8e64aa18446aaec9bfbee,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩,⟨2,0xc8192452ce64cca1ab60c2,0x110210000111,[.raw 2 0x35f7fd5 28 0x28433c3f3c3c143a503950313c30072b101f061b361001c317014202]⟩,⟨2,0x15283fa3b04fcafb89f18e,0x110120100100,[.raw 2 0x35df7df 10 0x13f022204013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3179.length) := [(0x91e4e53d8b20ca138098fa,3,38),(0x14dd84ddf789ee408a6beec,13,48),(0x60b5c973677e85436402b0,14,14),(0x111b14f8d1d771424a904c6,14,48),(0x459626e06102dd46e4f010,14,59),(0x187cf33b58c61de809f1ca6,15,60),(0x50e68d416d336d98b75cf8,16,43),(0xcf16e007167fc88d47e884,17,51),(0x23f8e859dcbe4a6da0d9f6,18,64),(0xf956e14172d2782159699a,19,57),(0xb3d58f27202bc8c75311c,20,43),(0x39aded5ad102ccc02ebdd58,20,45),(0xd1e6c1c856994e0bbc9422,20,58),(0x1c7f986332b9360016c3abc,20,67),(0x18664fcac34074e945d152,22,43),(0x1bb51286612b5eaec6c818,22,45),(0x922c5aac6b9fc29487f7bc,22,48),(0x482ea4af0d4209107730c,23,43),(0x8bdc9e4385ce5e531d8a94,24,35),(0x1741a79b3e18f7762f1ce,24,43),(0x1706e454c08678fd3f9eb8,25,43),(0x48e11b1dbc2c8df0ca2e6a,26,48),(0x20c0c93bcb847aef81684c6,26,67),(0x2c90d18fb34951cab8965f6,27,48),(0x21a1070516821422619930a,27,67),(0x362931a9e8187c7ee6484,28,43),(0xada0614042403237c8aca4,28,58),(0x3cc3196a2f1f837c0bc83c,29,29),(0x17802c634699c1b71ca6936,29,63),(0x3c529e3e46658aae41c1cbe,30,60),(0x663b20a273afc435ab7bc,31,31),(0x58fdaee0888b2d9437fbde,31,45),(0x5ac1e0b71d087f576b584,31,47),(0x2b51dd6fbdadacd9db2067e,31,60),(0x42c03fd562ec72124de31a,32,43),(0x16729cf830301142e895956,32,54),(0x1e26bd6960cc2aab823c82,32,58),(0x118804663551f45f4a2217c,32,60),(0x2d5e4d4061744fd98d45236,32,66),(0xd0b3b86b87c3aa3935f994,32,67),(0xe8bdc14dd5b2938dae8134,33,54),(0xae6c5b6ef6ff84e6b1f462,33,67),(0x81254ae163ea622b156bee,38,45),(0x4d2aeffaf0f442992f507f,38,48),(0xb7986c65a4837463e374d,38,66),(0xa18a2fddd330ae6e803950,38,67),(0x84d2ef20b110b434c9a380,39,43),(0x36dd08093c80faf2610d8,40,43),(0x6adbdee2249d4f240b14d,40,48),(0x39ec85132a50919480dea5,40,58),(0x646a939308b0aa605354d,40,62),(0x4867fb760dedbfcec3cf0,41,43),(0x14e8285b99fa8269f65af3,41,58),(0x7bf9f03f16e0f7412400ec,42,45),(0x12f86b3eef15a282b23a70,42,58),(0x21aef5aeafcab30193998e,42,60),(0x5fa77108c9a6997bfcfafc,42,67),(0x20b2ef8b07f295b8ec476,43,43),(0x18c45faf7dc56b85200a06,43,67),(0x63aabfb1a66f99e9dba28ec,51,51),(0x30d35234615439ae4817870,58,58),(0x126058b17ab8acce2f1e7df,64,64),(0x994eaba1aebfb359292edd1,64,66),(0x3a56985638124b20e95270,66,66)]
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
theorem conclusion : AffineWireTree.Solves t3179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3179

namespace W113Vega13.C08.N3181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,20060,0x1100100110200,[.raw 2 0x17df5ff 29 0x13d0219440a430a3b193a0a36142d081f021a02190211060e1e032819]⟩,⟨2,36058,0x1100100111200,[.raw 2 0x17df57f 32 0x1330201a5441941193f193b018c3a0f36412d022b1e1f06190e15380e01f019]⟩,⟨2,65966,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,17587,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13d02012f020304]⟩,⟨2,73592,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,23871,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1440143013d023a0130022d0424020f01390133012e022308]⟩,⟨2,0x222ec,0x20110101100,[.raw 2 0x3fd775f 23 0x1440143013d023a0130022d0424020f013e0133012e06]⟩,⟨2,75279,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304014002]⟩,⟨2,31976,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0136012d06012c02]⟩,⟨2,23655,0x1010012001111,[.raw 2 0x1df7f55 12 0x13b0136012d020308014002]⟩,⟨2,61518,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,11370,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1440135013306012f02]⟩,⟨2,0x29aa8,0x1101001210011,[.raw 2 0x177ddf5 25 0x1390133012e02230801440143013d023a0130022d0424020f]⟩,⟨2,17754,0x102101110000,[.raw 2 0x37dd5ff 8 0x140020131020304]⟩,⟨2,43118,0x110101020001,[.raw 2 0x35ddffd 17 0x1440143013d01300424020b0137020304]⟩,⟨2,49507,0x110101021001,[.raw 2 0x35ddf7d 8 0x143022404013702]⟩,⟨2,52854,0x1001010111012,[.raw 2 0x1f77577 10 0x13b0222020306013602]⟩,⟨2,85158,0x1001101211000,[.raw 2 0x1f5dd7f 32 0x142024b417d3c193764327d304b2f4b2d0b2b012a3223141e32100a0e01fa1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3181.length) := [(5793,0,0),(12753,0,1),(13060,0,2),(12176,0,3),(11169,0,4),(12074,0,5),(12098,0,6),(11974,0,7),(12219,0,8),(12424,0,9),(11837,0,10),(12239,0,11),(12405,0,12),(6046,1,1),(12323,1,2),(12021,1,3),(12394,1,4),(11881,1,5),(11863,1,6),(11805,1,7),(11992,1,8),(12151,1,9),(11778,1,10),(12008,1,11),(12152,1,12),(0xe6fbe,1,48),(6318,2,2),(11970,2,3),(12275,2,4),(11764,2,5),(11840,2,6),(11626,2,7),(11947,2,8),(12344,2,9),(11529,2,10),(12107,2,11),(12331,2,12),(6040,3,3),(12139,3,4),(12065,3,5),(12094,3,6),(12089,3,7),(12073,3,8),(12087,3,9),(12133,3,10),(12113,3,11),(12050,3,12),(0x19097c,3,13),(0x36431,3,33),(0xbffa9,3,51),(0x8393e,3,56),(0x191c9f,3,59),(0x3d3d9,3,61),(0x36335,3,66),(5722,4,4),(12265,4,5),(12273,4,6),(12321,4,7),(12196,4,8),(12099,4,9),(12274,4,10),(12152,4,11),(12094,4,12),(6069,5,5),(12120,5,6),(12188,5,7),(12075,5,8),(11978,5,9),(12235,5,10),(12055,5,11),(12003,5,12),(6036,6,6),(12160,6,7),(12099,6,8),(11984,6,9),(12185,6,10),(12019,6,11),(12013,6,12),(6102,7,7),(12123,7,8),(11922,7,9),(12309,7,10),(12055,7,11),(11877,7,12),(6032,8,8),(12059,8,9),(12106,8,10),(12104,8,11),(12068,8,12),(6112,9,9),(11875,9,10),(12123,9,11),(12245,9,12),(6212,10,10),(12044,10,11),(11876,10,12),(6040,11,11),(12140,11,12),(6120,12,12),(8243,20,43),(14516,24,43),(0x1b90b,24,54),(95815,25,61),(0x4bef9,29,54),(39362,34,43),(0x1b8786,35,57),(0x9cc30,35,59),(0x84a90,35,61),(0x42dec,35,66),(0x212fa1,36,51),(0x1c9eb7,36,58),(0xdd220,36,60),(0xd113d,36,61),(0x37671,36,67),(0x2b225e,36,68),(2173,40,43),(1030,43,43),(0x1ccd3,43,45),(76168,43,48),(41142,43,53),(54178,43,60),(16433,43,61),(38351,43,66),(16759,43,67),(0x7a0d5,45,45),(0x1c8c0a,45,46),(0x2ec5c,45,48),(0x236ad,45,52),(0x30555c,45,53),(0x857f8,45,54),(0x1589ca,45,58),(0x22f203,45,60),(0x36e8b,45,66),(0x102bc2,45,67),(54347,45,68),(56006,46,54),(0x55642,46,58),(0x7ba1c,46,63),(0x74ad6,46,65),(0x1704af,46,68),(0x34ad7,47,60),(0x48cba,48,54),(0x4a1a5,48,56),(0x2859f6,48,58),(0x4281a,48,59),(0x7cbac,48,68),(0x17ddb7,50,59),(0x200ba,54,58),(64439,54,59),(0x89bba,54,68),(0x13938a,57,57),(0x106270,58,58),(0x1c304d,58,60),(0x179228,58,61),(0x272b64,58,66),(0xba999,58,68),(10719,59,60),(90054,60,63),(0x39390,60,64),(0x2263f,60,68),(0x70001,66,66),(0xf1b3b,66,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1465,![25,21,40,0,-13,-11,-8,-18,-1,18,-25,5,19]),(0x1d3dc,![1,-1,1,0,-1,-4,0,1,-1,1,3,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t3181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3181

namespace W113Vega13.C08.N3182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4489c7d7b0397b03912,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x34658b9d5b251d1c63c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x89e5d1186fec0b6c14,0x100102111100,[.raw 2 0x37df55f 8 0x141020304012e02]⟩,⟨2,0x5979712ee4dc01cbdec,0x1020110101100,[.raw 2 0x1fd775f 21 0x1430142013d013a01310130022d04240211013e02]⟩,⟨2,0x32e0c0eaec722e61728,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x8b715e66c67aa80e96,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304014002]⟩,⟨2,0x107b7cc9649cfaeda6c,0x1001010121100,[.raw 2 0x1f7775f 16 0x143013d013b013a012d0a013e022404]⟩,⟨2,0xbb047c785fe4b9fe58,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b0222040136020304]⟩,⟨2,0x274400f3c193d26e910,0x1001010111200,[.raw 2 0x1f7757f 18 0x143013d013b013a012d0a01390136012d06]⟩,⟨2,0x17f003a23a2ca02044,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x4f7437e3dc084661968,0x110101020011,[.raw 2 0x35ddff5 16 0x13e0224040143013d013b013a012d0a]⟩,⟨2,0x4c13cdfb59a21da0a4,0x110101021001,[.raw 2 0x35ddf7d 8 0x143022404013702]⟩,⟨2,0x13de83aff019ec0a2dc,0x1001021010011,[.raw 2 0x1f7ddf5 36 0x13b0219444b3c06a03a06a0301f2b012a02a2200a1f1e1e0a1c0a1604c4103c0f0da41b]⟩,⟨2,0x61da854833add1b24f0,0x110210000111,[.raw 2 0x35f7fd5 32 0x28444b3f463c193a463905325f31462f0f2d062b5a24021f1a1001af1b014202]⟩,⟨2,0xd4cdbe139a8368e966,0x1001201111000,[.raw 2 0x1f7d57f 32 0x1420228444b3f463c193a463905325f31462f0f2d062b5a24021f1a1001af1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3182.length) := [(0x15ff90acbbcc11b47364,3,13),(0x7ed5e8a8e017c33d4f4,3,16),(0x2a40c79704977875200,3,43),(0xbe755d54e21721c0d04,3,56),(0xa990f3eceb0e444654c,3,67),(0x326380626ef8710626,13,60),(0x75b0f28401b97618faa,14,59),(0x65add025ffdcff257d4,16,35),(0x120010c520e6f5c0064,16,43),(0x4b5377c416a2689be00,16,60),(0xfbc575ea8711d0cdf06,17,68),(0x4fc2f1c92a38e03ca58,20,45),(0x4cd703a50fc75426424,20,48),(0x90a49f9c1ad05b915d4,22,45),(0x2024b395bb467d7b892,22,68),(0x136377007745cb188424,23,45),(0x96950257e38e6d4d412,23,48),(0x3c901674cfe1a1341f2,24,60),(0xb29e630548d1d47a78,25,43),(0x28e9af6b8d26be9f30e,25,45),(0x182bf52f2cb1773abc,25,49),(0x2243b6fafa608b6c7b6,25,58),(0x86f2f8a7af8eb0578f6,26,68),(0xcc81b98f9277e20328,27,48),(0x10d7071ca0ed5605b884,29,48),(0x1063afc118c97be1b788,29,60),(0xc016d2dab6cc55fc3c,31,31),(0xf9a7af0f8b747eeb602,31,45),(0xc500960ddde1da77872,31,47),(0x4d0340fc32a61170734,31,48),(0x139bf6e2cc6fea807546,31,60),(0x2bf528ef4f600034ce0,32,68),(0x1b5d768b8a5f7315112,33,60),(0x182acc176812a453e068,35,36),(0x1b424d869bb53c616796,35,49),(0x12bcaf69c97b40778c98,35,68),(0x20116c18e8b21730a4e,36,43),(0x12a80576f86cd3b8acf8,36,54),(0x22da0e1b8ae64877ec3e,36,60),(0x1bd29fe28bc4245127d4,36,65),(0x4fb622555c9228fae6c,36,67),(0x13ed192dcce9a41088,40,43),(0x4608ca31a360dd43b8,40,60),(0xa1f0b6598353f6e7f2,41,58),(0x1114666ae8c0111764b,41,60),(0x1c763577e65d5a02aac,42,45),(0x7ba67d711e575ee62f,42,58),(0x10e266661422f51fd5,43,43),(0x1192b5c67644767f0a7,43,44),(0x24fd409bbf3d0bb6ec6,43,46),(0x13019073682495b4f5c,43,47),(0xa327fe5d6cdd326231,43,57),(0x1139f21032e2a0ad7ed,43,58),(0xad69bdf091db6735d,43,59),(0x181bb00fb269de8cc1e6,45,46),(0x889f63c292c1646708c,45,50),(0x15ffb0bbaec64732373,46,47),(0x11e338731a58cf30e5c,46,48),(0x16c5ca8217a38c5b5011,46,63),(0x16645b76ac409500baa3,46,65),(0xf5de068cbf6a8a08f09,47,57),(0x234a00c0c2c3a5a46aa0,47,59),(0x11918b5bbc25500490aa,48,53),(0x2620dd54ed6950c74a0,51,68),(0x4563f3088cd91b0a33b,52,68),(0x620ce21f9e15b1f1821,54,59),(0x22e25c290eb4cc00a3b,54,63),(0x7a99fee2ed678d165e8,57,57),(0xa798ae350619504d70e,58,58),(0x9e8713a0b205e7cd2de,58,63),(0xe6202e8b10117620690,58,64),(0x40dfb1ee96e4c9a3f88,58,66),(0x3af849df9cc31ff5a1f,60,61),(0xed6610bfcce99a27158,61,66),(0xf93edc5bcbd5d8ac117,64,66),(0x2f1b4a618d440efc55eb,66,66),(0x12f5f482789f8bc4aecd,68,68)]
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
theorem conclusion : AffineWireTree.Solves t3182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3182

namespace W113Vega13.C08.N3183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1dcabf613425ad65bef1ac,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193c012b01261907]⟩,⟨2,0x22971af9ffff4c33bc28a,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219361930022b012801261e1d0a140a116411]⟩,⟨2,0x4bb65e6b684b87d2e1c466,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2f3ea09e078fba1c209be8,0x110010000112,[.raw 2 0x35f7fd7 14 0x142020134012e012c022402030a]⟩,⟨2,0x111de0e31b4132199ac42e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x14ce3a79b78c400bde0a0a,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x411717eb989ca9e2c4c198,0x210010000111,[.raw 2 0x3df7fd5 10 0x142020133012e012c06]⟩,⟨2,0xe801b882fa0f837f9dba2,0x210010001111,[.raw 2 0x3df7f55 12 0x14202030401400133012e06]⟩,⟨2,0xcbc53013efe9a18ad46ea,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x20bc9e3011dfc4680a69c2,0x1100100110200,[.raw 2 0x17df5ff 16 0x13d02013e013b013a0136012d02030c]⟩,⟨2,0x311cecdba36c5adec521a,0x2100100110100,[.raw 2 0x37df5df 8 0x13d02012e020304]⟩,⟨2,0xb457e2bb23aae58294d0,0x100120110100,[.raw 2 0x37df5df 31 0x23423240193f0f3b0f3a19330f2d022b041e041908180a103c19012e020304]⟩,⟨2,0x12b088bda981c958f75f48,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013e02]⟩,⟨2,0x10ada21c829ad703a246ca,0x1001021010011,[.raw 2 0x1f7ddf5 19 0x13b021942323a1930012b012814201e10640f]⟩,⟨2,0x1271cd94f4e4631a1ae0ea,0x1001021011011,[.raw 2 0x1f7dd75 12 0x13b020304013d0130012706]⟩,⟨2,0x2ffa797ff4019aee29728,0x1101021010001,[.raw 2 0x177ddfd 10 0x13b0133013006012702]⟩,⟨2,0xc05ec8c625ca186e60e94,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x85abc7102f6ca77fbda8,0x1001011021011,[.raw 2 0x1f75f75 27 0x13b02030405420540283d0f3a1430232d012b0a200e1d04142d15]⟩,⟨2,0x14897731e598a2c797f750,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x1ab4c9a67867aeadc52b2,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3f0f3b053a19331e2d052c012b1e24021e0c1804173c17012f02]⟩,⟨2,0xacc63c5ef680062fcf4bc,0x110101001102,[.raw 2 0x35ddf5f 10 0x136020304013b022204]⟩,⟨2,0x54683f9949780b7dee81a,0x1001010110210,[.raw 2 0x1f775f7 8 0x137020136020304]⟩,⟨2,0xaea56d2cd1b46c225b15a,0x1001010111012,[.raw 2 0x1f77577 10 0x13b0222020306013602]⟩,⟨2,0x209a455713e85c95ee5a8,0x201101010011,[.raw 2 0x3f5ddf5 10 0x1390201330130012d06]⟩,⟨2,0x19d4e313de412f6033453e,0x110201010011,[.raw 2 0x35fddf5 8 0x13e022404013502]⟩,⟨2,0x7b7cef996096c772ac942,0x1001020111011,[.raw 2 0x1f7f575 10 0x13b0222020306013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3183.length) := [(0x18d4978e8b636059d08caa,3,38),(0x2513bd0e527c24716c123c,3,40),(0x94c5d9904938bbe135b07c,14,59),(0xb29ae52a954e59becf860,16,43),(0x1c77aa00aa7c440bfc79e8,16,54),(0x51d0076f6ec69e792bb3b8,16,60),(0x6ffe7d930cccde7824176,16,66),(0x1ecd4a03424c1940109e8,17,44),(0x76fdecb8c69ab93baf4c8e,17,64),(0x16914e91f39d089ffd17f2,18,44),(0x196a3842eede16d29c0298,19,57),(0x254fc15e4dde301560fa94,19,59),(0x2c2e549c4c3757abf199a2,20,45),(0x7131ae0eb94a4c9b241814,20,59),(0xc86355fe141735800491e,21,45),(0x51260cb8451e0c0e96a4b0,22,45),(0xcc17fe5b12b775b74fbc,24,25),(0x3d5f7e2ce3272293c9f0b0,24,45),(0x7db36733f5f202265eb1e,24,58),(0x26925592947bf17de0784,25,43),(0x1a9607ac7b72d6b8450f9c,25,58),(0x3158eaf194925decb87d92,25,64),(0x1e6669a3917204b10bdb14,29,36),(0x544862c408cbc6ad4abee,29,48),(0x35deeda54970b27e67e5c,29,54),(0x33988ee857524453cf3166,29,59),(0x2ca2d9ab2c9a31e83b3f28,29,63),(0x320ac378ece891611f0b94,30,45),(0x86ea1e78fbcc178c186bee,30,46),(0x8232ebf23b024947ca2374,30,60),(0x28a8fdeea9136c37cdf56e,31,45),(0x1d304ee6a1031a98ce7e10,31,46),(0x136cddf062aadc17fd7470,31,63),(0x3f1c6dbbea944da6bd115c,31,66),(0x566c11f220aa2ac061c7d2,33,63),(0x58b6986b0567f28dcb5c0,36,42),(0x38e164e872274fcd7006a2,36,43),(0x84a17c331ad773907f6db,38,45),(0x1a4ed4854a41f25a80a34,38,58),(0x2dcafc6e83646bbd88b20,38,66),(0x5606c2a79ab1e9948eb2ff,39,58),(0x8e140912abd13d9f2fac,40,43),(0x8fa7ed4362d38e52de5f1,40,46),(0xc7d7050034016e2a71f53,40,58),(0x58fddabeba8e22138fdd6,40,60),(0x40e5321b916e642281372,41,46),(0xa8800291a9e4a6a55b355,41,58),(0x2a009e86928b0166734e5,42,45),(0x5ea229f7e71525be7797c,42,59),(0x12c7c9393fcdb28369943,43,43),(0x22c4dfb3f2aa74083c71d6,43,44),(0x1ccdc4c24f5da1a592b782,43,45),(0x1d220f9a7d966e7d91cb4b,43,48),(0x552c5a5fba3142816aea6,43,51),(0x10578fb050b8c421a32d3e,43,59),(0xd2ff2c8b1eef0a8235104,43,64),(0x40ea029e1421fbb6e55a84,44,52),(0x1e0332c11d2dddb2c5b8db1,44,54),(0x213a845b659cf8bdeae5d4c,49,66),(0x1082e019281b046b4f3d1c4,51,51),(0xb9c93ce3d261a058cb941,52,64),(0xc3c1da8e2b36d65587f60,54,64),(0xba4ccef11268dc6f59135f,58,58),(0x1949dbd17b7c574e7e3a08a,58,63),(0xe0b0ebf692d8fd69cea9ae,60,63),(0xdc92fe5c077178c541b0d7,63,66)]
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
theorem conclusion : AffineWireTree.Solves t3183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3183

namespace W113Vega13.C08.N3184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2507ab49489950da8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xb07448d7182db220,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0x15502bb4dc9dbbbe8,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193c012b01261907]⟩,⟨2,0xbbd71cd78fb157b8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x164fcb6b05df4e198,0x1100100111200,[.raw 2 0x17df57f 14 0x13302013e013b013a0136012d0a]⟩,⟨2,0x13a798b9505692470,0x10110201110,[.raw 2 0x3dd7f57 21 0x12702013f013d013b01360130012c0223020c0211]⟩,⟨2,0x6085eb83e681a770,0x1000120111100,[.raw 2 0x1fdf55f 19 0x193b193a1933192d012b01263224320f012f02]⟩,⟨2,0x11f88c6f74d4f9020,0x1001010110002,[.raw 2 0x1f775ff 35 0x143f1e3d0a3b0f3a23300f2e192d0a2c012b1424021d02190418231b013f0138013606]⟩,⟨2,0x20e5f12003f8cc928,0x1001010111002,[.raw 2 0x1f7757f 25 0x193f193b193a19331930192d012b0128321101390136012d06]⟩,⟨2,0xb296137c0ff4f860,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x647bf90d1a7651a0,0x110101001112,[.raw 2 0x35ddf57 35 0x13f0138013606143f1e3d0a3b0f3a23300f2e192d0a2c012b1424021d02190418231b]⟩,⟨2,0xea2e67940ea6ac98,0x110201010011,[.raw 2 0x35fddf5 8 0x13e022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3184.length) := [(0x10fa949db20e3dd30,3,16),(0xa1813f4a71418e3f0,3,31),(0xdb1b95c13c37df310,3,36),(0x5292945f36873138,14,46),(0xef21f3d9d752df12,14,63),(0x4d7abd99b4e1a1918,16,45),(0xc4f0947b85f173c70,16,48),(0x390e56f67c0425908,17,54),(0x20b050e4e8585e690,17,59),(0x1b4c7b2f44a271e78,17,61),(0xb1c14f89cf69a0e80,20,45),(0x55f7bb5f98910a090,20,58),(0x2db416b3765462fe,23,63),(0x4b3a2ea52b2123370,24,36),(0x523a8ca5f1d066360,24,48),(0x3ef5573a8ed265898,24,54),(0x2f297928b8439d30,24,58),(0x36e915606f6c88150,24,63),(0x316d8edbf25e7c4e8,25,44),(0x66f58cf8936daddf8,25,46),(0x3620d3df014a582c8,25,58),(0x2880dc5c27cd0f6c8,25,61),(0x286ea92ca99dfd59e,25,63),(0xca99237fc7dacc66,26,63),(0x139d420716eea35670,29,36),(0x58c7398cd12c772c0,29,48),(0x382d2d5118dafc2c0,29,54),(0x1861d6b134170760,29,58),(0x5bbf61bbcc6dca518,29,59),(0x53bd09430de2a6ed0,30,46),(0x118d4ac0c7b8127f8,31,48),(0x1fae49d4c54b78cd8,31,49),(0x49f6001cc65a3dd6,31,63),(0x62cb3fa3e0430e8,32,43),(0x543ae98ee462e5f8,32,46),(0x78a902fb4c4ccab8,32,54),(0xda1a0bf3d0ca6cb8,33,46),(0x4565a25cb8b87f38,33,54),(0x4459d6d5c6beaa670,35,46),(0x10533b72e74cce0b8,36,38),(0x2a80b0ac7546ea780,36,43),(0x14f8b29bb8c388c4f8,36,51),(0x6c175e8ae1b56794,37,58),(0x523ccfc05386631c,38,54),(0x10c68bd7131b05be5,38,63),(0xaeee4ec5c31beed4,40,45),(0x8ac1361d6a7bb866,40,63),(0x7162550ddf64c40c,41,58),(0xdcd0f324753b875c,43,44),(0x1732737b137a66ab4,43,45),(0x1784a4b0e6f2a79c0,43,48),(0x7eb853f84ff63f60,43,54),(0xcb849ddf32f5ded0,43,60),(0x74281121cb5348d8,43,61),(0x13f7f7371a4432506,43,63),(0x101a9b105cf2dd8568,44,44),(0x2c5e32a56e6476db0,45,45),(0x56a37b5929bb84bf8,45,54),(0x93feb8497c1aecf9c,45,61),(0x5be32519382386b31,45,63),(0xb5df7820eb9c85a14,46,54),(0x36d6768464bce233c,46,58),(0x931de5042e66266e0,46,62),(0x43b1af8151b1f6490,47,49),(0xca7541de1664fdb94,48,48),(0x1099366f87405f35cc,48,58),(0x119bd8e288c0eed46c,48,59),(0x2153a4ffe0bcefbb2,48,63),(0x6a811a4357b5fa1f8,49,54),(0x1197771eb1ae40abc0,49,57),(0xdb32a7bb3460223d4,49,59),(0x555f6ea82668b3849,51,63),(0xa6cbfc2eacf835f0,54,59),(0xb6150200224064674,57,60),(0x1bc69b0c7620aa4f4,58,58),(0x26cd20c2725c9153c,58,61),(0x108a9999c881633cc0,59,60),(0x4eae558cac300bd68,59,61),(0x1df243c0caf881e83b,59,63),(0x1450f0e8a321866ac0,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3184

namespace W113Vega13.C08.N3185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf7fb0302da9f200dd10b0,0x120100111100,[.raw 2 0x37df55f 11 0x193c012b01261907012e02]⟩,⟨2,0x3ae193bff48ea1cfd9c56,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13d02012f020304]⟩,⟨2,0x25286431be98b34407670,0x2100100110100,[.raw 2 0x37df5df 8 0x13d02012e020304]⟩,⟨2,0x9a630cd41873644de9b8a,0x1000210101100,[.raw 2 0x1ff775f 23 0x13e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x2668a8af3eb3ca0b49ddc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x942a0148b4842a3012ebc,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e3e193b012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x66275cffd3e4bf6bb2bce,0x111021000011,[.raw 2 0x357dff5 23 0x12f021e3e193b012b02210a2002190c180a10020f3c13]⟩,⟨2,0x638b6c69d0388ccbef5b2,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x9a15cf270e0cdbc4e08ba,0x10210101100,[.raw 2 0x3df775f 27 0x2d3e143a1930282d012b05270a20101d0214321301390133012e06]⟩,⟨2,0x1629fed8c6bdf9be5fbba4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x322a2c9aeac23ccf8b06a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x14d8717210a50858fcd00,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x88381c65f4d213a72d90,0x1010210100100,[.raw 2 0x1df77df 29 0x2d3e323d143a1930322e282d012b05270a20101d021432170139020304]⟩,⟨2,0x3aa2f8c08348bfabd837e,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b0222040136020304]⟩,⟨2,0x248730cb8940eb1f32254,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13b02193c012b01261907]⟩,⟨2,0x28bb36011110ad4431500,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b0222040136012d012c06]⟩,⟨2,0x2a9863cbe509c177244f4,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13b02193c05a33a05a3301a2b012a0284200a1f0a1e0a1c0a1a0488101e0f0af819]⟩,⟨2,0x5c90146bb7583c84127e,0x1001021011011,[.raw 2 0x1f7dd75 12 0x13b020304013d0130012706]⟩,⟨2,0x4a4bfa8250e8636b545fe,0x111201010001,[.raw 2 0x357ddfd 25 0x19361930022b012801261e1d0a140a116411013e0139012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3185.length) := [(0x9b5d60a8eb359f1e42d48,3,14),(0x35506331f232f930a7a9f4,3,16),(0x20d654b443e3a0ecc33f70,3,31),(0x6931a0040193b7109651e,3,40),(0x850868b60fdbb67f29e00,14,14),(0xaf75fbbb67a12b7ac78c2,14,45),(0xcd592c5952aba320091fa,14,46),(0xfe4915c7235be9f396362,14,49),(0x22345824b8570c609d5fe,16,43),(0x1628ca9432ee500fe6028,18,51),(0x2aac566610fb8189fb0e1e,18,57),(0x21b27b4cf2809fddba38ee,18,59),(0x35de07b1da9a71b90ce1e,19,61),(0x2e918be96b1adcc4dd908,20,43),(0x17455010f9d1307fbf353c,20,45),(0x207cb2b5c1ff349026c4de,20,58),(0x946d7180917eb4127c374,21,62),(0x1251b939e77b21f7790e,22,43),(0x44466f2a19b585da0014c,22,45),(0x1027d3c0101972f275c628,22,59),(0x1b367ef39db561ca393f8,22,62),(0x38ebbad8c12cef0d8ce86,23,62),(0x12dd122df5fd4d68d22ea8,24,35),(0x3a2a02c85b19e26fa8b74,25,29),(0xd4a7627dc073da1569c,25,43),(0x1172a4c322c0ea78ea25f4,25,44),(0x13d2d8724a80449ae6fcb4,25,52),(0xb09279e7d735e1db49b96,26,45),(0x1b40d8802568b3e9faf35e,26,62),(0x1a83aead44e32229c8b3b6,27,46),(0x5f0bfbd851476c94e8ef8,28,62),(0x1615fceabb723f9336150,29,29),(0x3a9aaf02cb987ac2e8148,29,32),(0x164aece4b41de39d56b6d6,29,54),(0xdf9e6bbe78475a0f392a2,29,55),(0x1870fbcc3e914df950cb94,29,58),(0x19e2d02e93b31c08fe3538,30,62),(0x1a4e2aa49fbe27cbd05c54,31,45),(0x103f4fc750c5a4ec275d4a,31,48),(0x12ca84a21b04443847849e,31,60),(0x23146450ea67293799540,32,43),(0x6cd2d420d4e1932d617aa,32,46),(0x26193de0e0836a1967ab3e,33,46),(0x833ecf3e47c34a1c311be,33,49),(0x2e2775f64a86db631cb66,33,52),(0x25b00688c1047139f5eb30,33,60),(0xd0ac0c89279b86462aa6,34,43),(0x42363cd0562d1ce40a5be,35,40),(0x31904d25645abd317bc41,38,45),(0x5f03fde555907df8664c,38,48),(0x4d877d3d9ecbd002d6c23,38,60),(0x8289dc7e333df55789f47,38,62),(0x19249435f4b2ece52b53a,39,43),(0xc33e5cf3b43f250286b0b,39,58),(0x59003e7e23cc3e06cfce,40,43),(0x185a1ff2e8298958dc21c,40,59),(0x19a091f9f361186c3b1ef,40,62),(0x544fd30ce8e9a5ea3f0,41,43),(0x1f429950f80f222d8c4b8,41,58),(0x2e73ebde924444dbdb20a,41,60),(0x4403e5d44472616f3842b,42,45),(0x3b15a5e3c376ee8a9ffb4,42,60),(0x4d0d5296bb4aabd23c524,42,62),(0x3097248011847fa52de7,43,43),(0xce8101df235e622e8a00,43,45),(0x2021f5be07cf919f1dee5,43,60),(0x117bdda6f65b2143059cf,43,62),(0x5b099b150d298aea826250,44,44),(0x8aa75a9beabf8245015f0,46,55),(0x40dc25b3816bc8e8656f0a,48,48),(0x42d3a53d6a4aba26ad0d89,51,51),(0x28054f493a30a9290d14e,52,59),(0x184528bc7c89c072d63be0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3185

namespace W113Vega13.C08.N3188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xaad02b22f3d2d94b54b046,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x3065629515ae1882154fa00,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12e02503b1937192d192c022b01260a2102200c1d021a0c0f6e17]⟩,⟨2,0xd1f5fa1be3fd088461af02a,0x210011000011,[.raw 2 0x3df5ff5 10 0x13d0201330131012c06]⟩,⟨2,0x22d639a2a0a5a5965134de8,0x110021000011,[.raw 2 0x35fdff5 24 0x13d02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x81530045db189cb82049024,0x110201010011,[.raw 2 0x35fddf5 30 0x2d3d2833142e192d012b64240a210a202e1d08190213020d019119013502]⟩,⟨2,0x3a099f23b0889488970a020,0x1001210101100,[.raw 2 0x1f7775f 30 0x135022d3d2833142e192d012b64240a210a202e1d08190213020d019119]⟩,⟨2,0x48028249aacb11049c97c78,0x120100111100,[.raw 2 0x37df55f 27 0x503b1937192d192c022b01260a2102200c1d021a0c0f6e17012e02]⟩,⟨2,0x1ffe5ee08cc667c7dce506c,0x1100100112100,[.raw 2 0x17df5df 6 0x13302013c02]⟩,⟨2,0x11013841dd1a0ed80389c84,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x6e3b4166499fb016e25f26,0x1120101100,[.raw 2 0x3f5f75f 25 0x13a02323d3233192e192d012b012632240a210a191e0d6415]⟩,⟨2,0x8ea543c847e1d9655cf460,0x10110201110,[.raw 2 0x3dd7f57 14 0x12702013d01340133012e012c0a]⟩,⟨2,0x594776e043dce82db5f7768,0x1110010000112,[.raw 2 0x15f7fd7 16 0x13d0133013106013c0134012c022408]⟩,⟨2,0x3c2797b9dfd6c5dcb528e6,0x1020010101110,[.raw 2 0x1ff7757 36 0x12d02323c323b03c236323401af3101e130122b0b281b2604b01d321c5a185a120e881b]⟩,⟨2,0x175ec406d1e9c95a21b7e58,0x1010020101110,[.raw 2 0x1dff757 31 0x12d0207cf3d06b939019636029330102b052a1026321f03f4186e1208cc15]⟩,⟨2,0x4c8a1d8bf33515a0519c86a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1ab000d901c4d97a852fc26,0x1001010101102,[.raw 2 0x1f7775f 38 0x13d013c0135013401330a2d3d2833142e192d012b64240a210a202e1d08190213020d019119]⟩,⟨2,0xdde66bfd5a021f5a048f2c,0x1001010111210,[.raw 2 0x1f77577 10 0x13c0137013306013602]⟩,⟨2,0xe81bb7f114e68040e473d4,0x100100111102,[.raw 2 0x37df55f 32 0x1e3d5a3b1e3a1e393c330532062b012a0c1f0c1e161a0c120c1101961b012e02]⟩,⟨2,0x9660b0bf59954172f80b1a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1612736565d6ff9b6c07c66,0x101121010001,[.raw 2 0x375ddfd 31 0x7cf3d06b939019636029330102b052a1026321f03f4186e1208cc15012d02]⟩,⟨2,0x22294157d2068ee0190ac54,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩,⟨2,0x25f5de7efd47f78aa579c3a,0x1010010200101,[.raw 2 0x1df7fdd 14 0x1340130012d022408012c020104]⟩,⟨2,0x215004209af4ad42e69375a,0x1001010100102,[.raw 2 0x1f777df 33 0x13d0135013406193d373c4b33142e1e2d192c012b3c240c21161d0212020d5519]⟩,⟨2,0x123fce0fcc98d1c2909098e,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x193b1935192e192d012b01263224320f0139022304]⟩,⟨2,0xc2028ec4100ce320151174,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x606b96ec26b1cfe2343e4a,0x1101111002,[.raw 2 0x3f5d57f 16 0x13c0134012c022408013d0133013106]⟩,⟨2,0x2734f1781fa45929e9a2d0,0x1021100111100,[.raw 2 0x1f5f55f 23 0x643b642e642d062b0126281d1e18141432117d13013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3188.length) := [(0x617e89de1710480bea4c7e,1,42),(0x5f814e4f8f557b2bc53d6b0,14,14),(0x148ea72f7e38dc020f3d112,15,43),(0x10f604209dc6960bd606b14,16,24),(0xd9725e153264da433e5cdc,16,43),(0xb3496ebdf66c331ba25fb90,17,18),(0xe3b47b2fcc862de5b2941a4,17,19),(0x12c0946f394c416023a3d88,17,32),(0x2354197ab6e33e6442cfe88,17,54),(0x969895e472fb17bbd6b34e,17,59),(0xd0214021b902c5f30d3284,18,43),(0x5ad540564ce833c6a59088,19,33),(0x4af4b99394b624dee70b956,21,52),(0xc496bb4528508c7fa2f748,21,60),(0x384afc74566e54ec1684d22,22,58),(0x22f0cec5d9eacadeb125946,22,60),(0x395e163fbd9665bf284c4c6,23,45),(0x18e4e2d707eb09cab7e1858,25,29),(0x32c24436d2e27849428b96,25,43),(0x2917a1c699acdb1f9047a16,25,46),(0x74fa696676bcbc20975cd0,26,43),(0x207210a70682b8469823cbb0,26,45),(0x2094c7e44921b1caa325850,26,54),(0xea355a8bb9a136abf45e366,26,61),(0x182b0987f0f389a9137a590,27,49),(0x2c93a52e967693efad0c5e0,27,61),(0xe3350830fa331eab7ad368,29,30),(0x12cc5f6a15f31dd4f89cc7e,29,58),(0x69c9d6413da7f733b783546,29,61),(0x1f2d9da46714ce6274e54c,30,43),(0x15cb102cb314516d68b9655c,30,59),(0xb9ddc4b77b3687ee2fc0baa,31,45),(0x1a400fe57d7cbdb6f7090aa,31,49),(0x753d7a6ccd629de8788ccda,32,59),(0x6d11c0e7d7d83307736caf4,33,33),(0x2bf66fb9c5b2dd1b68491ea,33,51),(0xde39d69fc8c314a418ba0e,33,54),(0x1f026ff47dd93c8a859969e2,33,61),(0x5138f4250a0a96c7ca4336,36,38),(0x4edfbd300b27c701370372,36,40),(0x21d21f4599e776aeafb1a68,36,41),(0x1bf2aa78e04831d986144d8,38,45),(0x155533c05e6488aa2ef30f2,38,53),(0x2c3770c026885413a154c8f,38,58),(0x13a39139be1d19d6d27ada3,38,59),(0xdbf4303544ec61be5988e,40,43),(0x98ccb9637b66c2462e8566,40,45),(0x15322b6c0b8c4807999835,40,58),(0x28cf6231933d3cbb9468cde,40,60),(0x110db7ba046126ceda3a258,40,61),(0x20f618492fefef26f0fe71f,41,57),(0x2d29c91bd76eadb34c45685,41,58),(0xc82e9d1cd4b3f55890ba3c,41,60),(0x216d13a316de66d36b33d58,41,61),(0x21dc98e364d671fd08d8c3,42,43),(0x34c7c3ea935d8e1f0edf389,42,45),(0xc5c70562313ad77d322ca,42,52),(0x8739038b8e40e072099982,42,54),(0x2eb5aa01428cd4850c7868,42,59),(0x3b84af23799606f279e217,42,60),(0xbb83ab29dbee8ca47a1ce0,42,61),(0x20fb177394fbce7cc3b996,43,43),(0x32a58a573aeac45b5d60bb5,43,44),(0xf023509081dc0fab9b8652,43,48),(0x11d0a43f76e8c0dbd7d8d7b,43,58)]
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
theorem conclusion : AffineWireTree.Solves t3188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3188

namespace W113Vega13.C08.N3191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd5c7d7d3532560f0b18e2,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x4119209048f57dd8c38c92,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1da772e41242669327de4e,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013d02]⟩,⟨2,0x206437ca5f377a5d60bc84,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e02193e6e3b1937192d192c032b01261820181d0e1a0e0f01aa17]⟩,⟨2,0x3c20fb68c88fcf83516e6,0x110010001112,[.raw 2 0x35f7f57 14 0x13f0203040134012e012c022408]⟩,⟨2,0xe88c599040ed8689fcf10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1a8db260e6a1ad0d121bc0,0x120100111100,[.raw 2 0x37df55f 28 0x193e6e3b1937192d192c032b01261820181d0e1a0e0f01aa17012e02]⟩,⟨2,0x11900c6eee1a42bf260c92,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x6bbfabcff0db6ec5daca58,0x1100100111200,[.raw 2 0x17df57f 10 0x13302013c0137013606]⟩,⟨2,0x5afe312e820d59a8a6a15e,0x210010000111,[.raw 2 0x3df7fd5 8 0x13f02012c020c04]⟩,⟨2,0x2557c8c1e25ce5f075393e,0x110010000112,[.raw 2 0x35f7fd7 32 0x13f0201b43d733c0f3b3236412e192d022b01b42414202e1904145612029819]⟩,⟨2,0x555bf8c42f545bf116512c,0x110010000211,[.raw 2 0x35f7ff5 8 0x13f02013d020604]⟩,⟨2,0x2d100707b47a5b6030ecd4,0x1001011210001,[.raw 2 0x1f75dfd 27 0x193619351930192d022b0128012628190a116413013b0139012d06]⟩,⟨2,0x40a7784c27db5a8086d6e,0x1110120001110,[.raw 2 0x15dff57 34 0x13e0208cc3a08cc30302b032603a4201e1e141c0a1b0a1a0784190a150a1111e319]⟩,⟨2,0x18adc4e97426741addf52,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,0x37c13ccb076ea2e693c736,0x1020010101110,[.raw 2 0x1ff7757 25 0x12d02143d14360f30012b012801261a1d021c021b020e5a15]⟩,⟨2,0x852a58a95941d6972a3e0,0x1200100111110,[.raw 2 0x1fdf557 10 0x1390133012d06013002]⟩,⟨2,0x3df7504716320a48c3016,0x1002100111110,[.raw 2 0x1fdf557 10 0x13d0139012d06013002]⟩,⟨2,0x4c96b84ca3fa70f43142,0x1210010101100,[.raw 2 0x1df775f 10 0x1330130012d06013902]⟩,⟨2,0x389e0295bf365ca55ffd46,0x1010020101110,[.raw 2 0x1dff757 34 0x12d0204d83902933802ac3306eb300c2b0129012604a624141f781901f018078417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3191.length) := [(0x18bfacbc7a1efef22a7300,1,38),(0x1c0c18cd43126028f993ea,1,41),(0x1478ede190bcc2b30c3328,13,29),(0xad145f5103485116880c0a,13,57),(0xce7bb0f54d5e076b479f0,13,62),(0x477bf166ee53193783a1dc,14,57),(0x22c4e8956d480147939230,14,60),(0x302109b6f78a4a751f6ce4,16,43),(0x428b6a9aeb2653cc22d79c,17,57),(0x82b31c195bcab8d2a12468,19,44),(0x3c5bc43518b0d9b39bcee4,20,36),(0x8bd142fec3112d825ccb82,20,62),(0x6f54d1ec2f9585571bf62e,20,63),(0x32d12c4dcd15f69129d1a8,21,36),(0x6bce188f098b72459df962,21,60),(0x23d9672101696a9e10455c,22,62),(0x965e4339bcc66fdd3be3f8,23,45),(0x454fbaad94eee337ba2fc,24,43),(0x1f25537173b61083526298,24,45),(0x630bb2b36d29d75e21adee,24,58),(0x27b24e91b17a0bec98c154,25,29),(0x11db88c826f6ffac0c4fd6c,25,45),(0xbe6324205539fea94fcc1e,25,46),(0x1075662010caf8a928e2890,25,52),(0x665ad1e1a8e653aff6122c,25,54),(0x9be20f026f89f80ff85274,25,60),(0x14e797ff2a0e78444760dcc,25,61),(0x25ba03d35627cf22cd55fc,26,36),(0x141851d3f7458166b334e2a,26,62),(0x403a0015d0e68b1f516f2,29,43),(0x89db2aff2ff8e80926b82c,29,44),(0x564f3cf01c06b6f36e0d6c,29,48),(0x1a34fcc78edba95fbd2555a,29,56),(0x8b34211cdcb05275fe5ea,29,62),(0x8977dfa5aa2247535a0684,30,45),(0x1b476b80350eff431e76f0,30,57),(0x38621016ec77ca6678fcac,30,58),(0x64d3e0bc6a964a013ec674,31,58),(0xdcd989d7b23dfe003e6dc0,31,60),(0xf1a3817ade3b7b86c8d2fc,32,36),(0x42d522fc103bfb9775f04c,36,41),(0x99577a7fed864db5354a,36,42),(0x12626e0221505fab564882,36,43),(0x21e40075614a9cac5a1601a,36,55),(0x18e6580276becb278f4545,38,45),(0xfecbfdcf5303a38ebaec,38,58),(0x169c1e8e678cee3de1081e,38,59),(0x11f15803f713fe87e75c5d,38,60),(0x2f44d5fc372ceffd69987,38,62),(0x75fa32a3ca333bb2ebf2fd,39,58),(0x3fa3a75b6fa940f22da1,40,43),(0x212e65f367fb72860c0e40,40,60),(0x11dc9206bbc800299c7c0,41,43),(0x6453942ca94d7c29209a8,41,45),(0x1c9a527b46352b84c81b7b,41,58),(0xabadd674ed2fe9b27da3d,42,58),(0x17ae1585d95306bef852fd,42,60),(0x136bd3d5b44dd2ce4037f3,42,63),(0x382d976c7454ea4874565,43,43),(0x311ae6d8b1ce4009afd5a5,43,44),(0x216e651e82cbe358ae6585,43,48),(0xdee0deb864a53e6e1d656,43,58),(0x524cbe945a8da54257c3,43,59),(0x238daf82f41a36ab2f095d,43,60),(0x358ba89ba09effba72aa1ba,44,61),(0x658293cd69e34d57a04228,49,62),(0x642945c12c8dbe8982682e,49,63),(0x10ea3244de70daa2ff314c3,51,51),(0x28643c5f9ee66b26a2f6ea5,56,59),(0x1006039022a9201534db2e8,58,58),(0x57ba73c9e72fb72bcffebf,62,62),(0x99800afdad5dd478b29317,62,63)]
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
theorem conclusion : AffineWireTree.Solves t3191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3191

namespace W113Vega13.C08.N3193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2a30d659a1e561a5d1c4c8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x295ef275f5fe405e182350,0x102100111100,[.raw 2 0x37df55f 10 0x1400134012c06012e02]⟩,⟨2,0xcbfad50a51f46f623a03f4,0x120100111100,[.raw 2 0x37df55f 31 0x194001a03b19371933322d192c042b022622202c1d181a180f028e19012e02]⟩,⟨2,0x24057361102d91737fc3b8,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x2603d71cc5eab875d890b8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5ffad80990fcdd451101c4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13d02012f02]⟩,⟨2,0x70e07b583b635aacec39f0,0x110210000111,[.raw 2 0x35f7fd5 11 0x1940012b012a1907013f02]⟩,⟨2,0x1883ed9588d1900167bbe0,0x11011002011,[.raw 2 0x3d75ff5 6 0x13c02013302]⟩,⟨2,0x71a8d448ce332ea2d6b14,0x112010000111,[.raw 2 0x35f7fd5 10 0x1400134012f06013f02]⟩,⟨2,0xa9bfb7f532fab3afde52cc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xfed2cd7d485b015d7c1cc,0x110100201100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x4f13dab22f2fdfe9045840,0x110210000101,[.raw 2 0x35f7fdd 16 0x14001340130022408013f0139012d06]⟩,⟨2,0x278ada1adf4e989b3db978,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x1a6d9d9519fc017aeb61c0,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013b02]⟩,⟨2,0x135ccec9266bec9546f214,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x9b70a1c79b66416cd2f080,0x120110001110,[.raw 2 0x37d7f57 38 0x1400204f13f04d83b05bc340aad2e322d192b0c290328058a23029820141d0a13780d0ac61b]⟩,⟨2,0x13466584f46c24c62343a0,0x1021001110001,[.raw 2 0x1f7d5fd 38 0x4f13f04d83b05bc340aad2e322d192b0c290328058a23029820141d0a13780d0ac61b014002]⟩,⟨2,0x1922d7762fe8a22a1744ae,0x1010020101110,[.raw 2 0x1dff757 33 0x12d02194002f7397d3801af33048d30072b022602de24141f5019018c1804a617]⟩,⟨2,0x147ad162a3f22c0b8b5a20,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x20288b42fe1a6490b89e66,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013902]⟩,⟨2,0x6ec11a4b3acfa7da8b8a4,0x101201010011,[.raw 2 0x377ddf5 34 0x13902193f01e13b01af36323001c82e03902d012b062803c22401a018320c04d817]⟩,⟨2,0x1071f07592eafb39373418,0x101101010021,[.raw 2 0x375ddfd 6 0x13902012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3193.length) := [(0x1513a52114e21f668f7367c,13,57),(0x1fa44bb31f47330d6325be4,14,46),(0x245c66fb17e3c56ef314b8,14,50),(0x320183640efa1f72979d60,14,57),(0x1a01647d89db661da1e6f28,14,62),(0x150fb519067fad0e484a8e,15,43),(0x14d8d4ad797d69e76d22130,15,45),(0x172eb634994b1df5649844,15,59),(0x674dbf9030c995dd132e4c,15,64),(0xe04a8d9de6a8adc115da6,16,43),(0x82f44800503bd0700c09b8,17,51),(0x2b235d492a6a449d681ef68,18,51),(0x72d29d0356d7583fcb6d84,19,57),(0x355f27a32e1993f08a6da0,20,35),(0x1921df25403c4053aae7d20,21,45),(0xfa0e40a06811d640e5d38,22,43),(0xce1494e3b14c81a139c3a4,22,64),(0xb109c4f9e472bb3086452c,23,58),(0xe27be2847a979501952cc,23,60),(0xca50b8d95494377bf354,24,43),(0xad9938145bf287cd8d86f0,24,45),(0xe205d43705e76812c6f38,24,58),(0xc959165196aed44984bfdc,24,59),(0x2ccec075f40b9956c92130,25,25),(0xd38722b75b2a5d9e403f60,25,29),(0xbf0ccda0008cfc8fc9ab0,25,43),(0x6c15f64f8c63b28a2380d0,25,46),(0x11332f00410ad743d6d0024,25,52),(0xa3901df73ce1958d9450cc,25,60),(0x788339a79c514841500358,25,63),(0xd4a91304acaf10bcb066c0,26,45),(0xeff1e9ed1a2f49264c1e50,29,64),(0x10cd23ec921a8a5053910,30,43),(0x197081e04a472dd643105da,30,45),(0x1bc7e8c3265a747266384c,30,58),(0x1c8b086540a8da4ef64380,30,59),(0xdb73790973a03230d891c,31,43),(0x7975a00825ea4b8250329e,31,45),(0x5e8ff3a6c29ccd4a0c3294,31,46),(0x832b00e6b53dd5a92cfff8,31,49),(0x20a087104f844edc24339c,31,60),(0x23fa5c9b624d3ee729caae8,32,36),(0x147405cb4d029e86e455250,32,57),(0x228ce1875d15b826c3771f0,33,59),(0x16ba83f4cd2461c1c706e2,38,45),(0xc66afd82d10c5ce63850e,38,58),(0x2b897e94fdda20bfd5d4b6,38,59),(0xdd0e7874130d3dd346a,38,60),(0x227a577cf4155755b3bcfe,38,63),(0x76129f3d1562279e8c03a,38,64),(0x1b4111c092c910315c10f4,39,43),(0x1b166b649564d4f3022462e,39,58),(0x38c4e911919a1e4a90fc7,40,43),(0x29a0b9552bb3f55effcc72,40,60),(0x1fd05ea499e407a47bf46,41,43),(0x9ed4d1224d7b01a39414a,41,58),(0x28ecaa813b85919dfd44e6,41,59),(0x4f7dba16290dc50f19e4e,41,64),(0x148570cf0a09894bde53cf,42,45),(0x1a1cadef0ae758658d8e06,42,54),(0x23ff190ca40607f2a6411c,42,58),(0xb05c43c8a2a6296151ee0,42,64),(0xf8e4a4dd471adf741e42c,43,48),(0x4310fab24136ad4c294ab,43,60),(0x1e41ddf11f922fb439bf79,43,64),(0xb662f8361d945c811e0a5a,44,63),(0x231a933850a3e7d65118a3a,48,60),(0x7378c45141b34bc34c0d0a,50,54),(0x15eef25b109b6129d1c7ae2,54,60),(0x1bbf257f9c4b877ced8506c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3193

namespace W113Vega13.C08.N3194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f0b3,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,19089,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e02193e6e3b1937192d192c032b01261820181d0e1a0e0f01aa17]⟩,⟨2,91229,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x2beb8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,29057,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13d02012f02]⟩,⟨2,86661,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,14124,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,28385,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013d02]⟩,⟨2,92398,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,99291,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020140020b04]⟩,⟨2,34036,0x110110201100,[.raw 2 0x35d7f5f 36 0x3a93b03903a039030102b012801aa1e0a1b0a1a01a01001aa0f09e21501400139012d06]⟩,⟨2,0x1d6bf,0x110110001112,[.raw 2 0x35d7f57 31 0x323e193b193a0f39192f032b161f041d021b041a081602120c10691b014002]⟩,⟨2,24710,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013702]⟩,⟨2,53456,0x101201010011,[.raw 2 0x377ddf5 36 0x139021940193f193e01e13b01af36323001c82e03902d012b062803c22401a01804d819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3194.length) := [(2746,0,0),(4503,0,1),(5081,0,2),(6039,0,3),(5282,0,4),(5834,0,5),(5247,0,6),(5386,0,7),(5344,0,8),(5792,0,9),(4968,0,10),(5251,0,11),(5673,0,12),(2150,1,1),(5039,1,2),(6611,1,3),(5224,1,4),(6584,1,5),(5129,1,6),(5367,1,7),(5078,1,8),(6739,1,9),(4422,1,10),(4509,1,11),(5354,1,12),(66225,1,32),(0x1973d,1,54),(0xc6a9c,1,55),(2750,2,2),(5970,2,3),(4943,2,4),(5799,2,5),(5188,2,6),(5347,2,7),(5127,2,8),(6139,2,9),(4707,2,10),(5138,2,11),(5372,2,12),(2068,3,3),(5065,3,4),(4075,3,5),(5414,3,6),(5207,3,7),(5453,3,8),(4193,3,9),(5883,3,10),(6156,3,11),(5256,3,12),(0x21f9de,3,51),(74355,3,54),(2724,4,4),(5160,4,5),(5269,4,6),(5658,4,7),(5602,4,8),(5064,4,9),(5842,4,10),(5611,4,11),(5343,4,12),(2061,5,5),(5529,5,6),(5228,5,7),(5510,5,8),(4040,5,9),(6092,5,10),(6049,5,11),(5225,5,12),(3082,6,6),(4871,6,7),(5269,6,8),(4757,6,9),(5453,6,10),(4880,6,11),(5616,6,12),(0x1221c9,6,59),(2681,7,7),(5218,7,8),(5544,7,9),(5116,7,10),(5251,7,11),(5041,7,12),(0x757fb,7,60),(2561,8,8),(5512,8,9),(5058,8,10),(4939,8,11),(5209,8,12),(2306,9,9),(5810,9,10),(6349,9,11),(5001,9,12),(2462,10,10),(4409,10,11),(5215,10,12),(0x29df25,10,45),(2340,11,11),(5154,11,12),(2695,12,12),(3251,13,43),(40046,13,60),(4004,15,43),(60206,15,45),(0x52c20,15,60),(19740,16,43),(0x4d2aa,17,36),(2973,17,50),(0x34da6,21,45),(0x9d3d6,24,45),(11159,24,58),(8760,24,59),(71968,24,60),(0x68eb8,27,60),(11488,29,43),(40817,29,57),(0x50ce4,29,58),(0x58ae4,32,36),(10533,32,43),(37623,32,46),(14355,32,50),(0x57491,32,57),(0x213c3,32,59),(0x1bf6a,32,62),(0x5f864,35,46),(0x644e8,35,62),(78860,36,43),(28159,36,52),(0x3b0e81,36,59),(0x64845,36,60),(0x27c246,36,61),(22732,39,43),(2493,40,43),(728,41,45),(52237,43,45),(6811,43,46),(72013,43,48),(51666,43,60),(16846,43,62),(0x37fcc,44,46),(0xb3a78,45,45),(0x7f39d,45,48),(0x30d88,45,54),(0x887fc,45,59),(0x2276aa,46,56),(0x84834,48,58),(0xfb367,48,59),(0x1e40a,48,60),(0x5f29e,48,62),(0xc0f15,48,63),(0xa4b40,50,54),(0x15a1ca,51,51),(0x76bb8,51,59),(0x4bae2,54,59),(0x5ca06,55,57),(0xbc7be,55,58),(74386,55,60),(0x4913c,55,62),(0x290bd0,56,59),(0x1151ce,56,60),(0xcd133,56,62),(0x9fa65,57,60),(0x7ef02,58,59),(0x671a7,58,62),(0x2fac0,59,63),(39365,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(434,![40,-2,31,21,-29,-1,14,-19,-9,-2,-29,11,22]),(1162,![4,11,14,0,-1,-8,-40,16,-3,29,-15,16,-14]),(2173,![13,40,18,-38,-9,-38,2,2,10,-37,27,30,-1])]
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
theorem conclusion : AffineWireTree.Solves t3194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3194

namespace W113Vega13.C08.N3195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c2d3,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x2d44c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,10848,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013d02]⟩,⟨2,0x2129f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,69384,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13d02012f02]⟩,⟨2,16716,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x1fed3,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013e0233012f012e08]⟩,⟨2,71671,0x1001010111210,[.raw 2 0x1f77577 10 0x13c0137013306013602]⟩,⟨2,56975,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013d02]⟩,⟨2,97933,0x101201010011,[.raw 2 0x377ddf5 19 0x13902193b1935192e192d012b01263224320f]⟩,⟨2,97902,0x110112001110,[.raw 2 0x35d7f57 10 0x13802013e0133012e06]⟩,⟨2,11130,0x1101001210001,[.raw 2 0x177ddfd 12 0x13e0233012f012e08012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3195.length) := [(5953,0,0),(11919,0,1),(11544,0,2),(12251,0,3),(12778,0,4),(12041,0,5),(12199,0,6),(12166,0,7),(12445,0,8),(12193,0,9),(12154,0,10),(11490,0,11),(11801,0,12),(6555,1,1),(11847,1,2),(11752,1,3),(12609,1,4),(12366,1,5),(12384,1,6),(11885,1,7),(11938,1,8),(12106,1,9),(11983,1,10),(12061,1,11),(12254,1,12),(0xd36d1,1,48),(5773,2,2),(12155,2,3),(12416,2,4),(12049,2,5),(12161,2,6),(12474,2,7),(12489,2,8),(11861,2,9),(12588,2,10),(11906,2,11),(12185,2,12),(5955,3,3),(11725,3,4),(11766,3,5),(12266,3,6),(12363,3,7),(12166,3,8),(11502,3,9),(12781,3,10),(12657,3,11),(12368,3,12),(5985,4,4),(11955,4,5),(12381,4,6),(11886,4,7),(11750,4,8),(12046,4,9),(12076,4,10),(12588,4,11),(12085,4,12),(5925,5,5),(12010,5,6),(12593,5,7),(12073,5,8),(11701,5,9),(12513,5,10),(12839,5,11),(12314,5,12),(5327,6,6),(13251,6,7),(12047,6,8),(12943,6,9),(11301,6,10),(12919,6,11),(11642,6,12),(0x595e6,6,59),(5498,7,7),(12155,7,8),(11979,7,9),(12312,7,10),(11258,7,11),(12549,7,12),(52796,7,43),(0x108343,7,45),(0x1bf12,7,60),(6010,8,8),(12116,8,9),(12154,8,10),(12506,8,11),(12206,8,12),(5470,9,9),(13156,9,10),(12398,9,11),(12596,9,12),(5627,10,10),(11970,10,11),(11825,10,12),(5381,11,11),(12281,11,12),(6024,12,12),(0x29ca64,12,51),(0xd7dcd,12,54),(0x477d77,12,62),(0x4e8bd,13,45),(0x2bd9e,13,60),(0x7ebd8,14,36),(0xba069,14,57),(1233,15,43),(0x2d155,15,45),(0x692fe,15,60),(22544,16,43),(0x1b251,16,45),(73554,16,54),(9301,16,56),(0x81398,17,36),(0x98633,17,60),(59139,23,60),(0x1cb6d,24,60),(0x4907e,25,59),(0x4181d,27,60),(0xe3bff,29,36),(5118,29,43),(20984,30,43),(0x29bdb,31,60),(0x295f5,32,36),(97892,32,60),(0x198fb,33,36),(59508,34,54),(65361,36,43),(0xc8ff0,36,45),(0x2da905,36,59),(0x15150c,36,61),(4468,39,43),(0x58b06,39,45),(659,40,43),(1046,41,43),(1622,43,43),(17902,43,44),(16706,43,48),(76216,43,60),(0x37e77,44,60),(0xa0c95,45,45),(0xf672f,45,46),(0x623ee,45,48),(0xabe97,45,49),(0xa4864,45,54),(0x150175,45,56),(0x26bd42,46,56),(0xfabe2,46,62),(0x4a1c7,48,59),(0x27a02b,51,51),(0x34817,51,53),(0x326dd,51,54),(0xc6749,51,59),(0x4fb1f,51,61),(0x449b2,52,62),(68625,53,62),(0x46d83,55,57),(0x6b369,55,58),(0x19907f,56,57),(0x345a4,56,58),(0x36d239,56,59),(0x2e2ff,57,60),(0x19f743,57,62),(0x2eef4,58,58),(0x827b9,58,59),(0x20cc63,59,62),(0x47eec,61,62),(0x25510,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(195,![21,2,18,-4,-17,-12,-34,26,-12,11,-13,40,-8]),(453,![9,-11,-4,-20,-12,-22,17,4,-1,-40,35,20,12]),(971,![24,0,29,1,-20,11,30,-40,-13,-2,-3,-10,12]),(0x1c397,![2,2,3,0,-1,-2,-2,1,-1,0,-1,4,0]),(1656,![12,-40,8,8,-17,-15,-5,9,7,-13,16,5,0])]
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
theorem conclusion : AffineWireTree.Solves t3195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3195

namespace W113Vega13.C08.N3198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x40d27,0x110101020001,[.raw 2 0x35ddffd 10 0x13d0224040137020304]⟩,⟨2,32043,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,53971,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12e02503b1937192d192c022b01260a2102200c1d021a0c0f6e17]⟩,⟨2,0x2905a,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,59582,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,10790,0x110201010011,[.raw 2 0x35fddf5 12 0x13d0139012d022408013502]⟩,⟨2,16279,0x20110101100,[.raw 2 0x3fd775f 20 0x13d013a012d022408013d01390133012e012d0a]⟩,⟨2,0x26fc5,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,89567,0x10110201100,[.raw 2 0x3dd7f5f 18 0x13d013a012d02240801390133012e022308]⟩,⟨2,12508,0x1001011210001,[.raw 2 0x1f75dfd 30 0x193c193619344b30322d022b02263c191e170a1101c815013b0139012d06]⟩,⟨2,17773,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,13610,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013b02]⟩,⟨2,0x18930,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3198.length) := [(11332,0,0),(23285,0,1),(22912,0,2),(22750,0,3),(22724,0,4),(22788,0,5),(22745,0,6),(22931,0,7),(22707,0,8),(22755,0,9),(22928,0,10),(22645,0,11),(22872,0,12),(11153,1,1),(22571,1,2),(22841,1,3),(23331,1,4),(22855,1,5),(22744,1,6),(22624,1,7),(22818,1,8),(22552,1,9),(22941,1,10),(22900,1,11),(22707,1,12),(0x52b13,1,45),(0xfde00,1,56),(0x10ba48,1,60),(0x9d1fb,1,62),(10916,2,2),(22911,2,3),(23434,2,4),(22948,2,5),(22749,2,6),(22847,2,7),(23145,2,8),(22675,2,9),(23240,2,10),(22469,2,11),(22600,2,12),(11362,3,3),(22648,3,4),(22880,3,5),(22939,3,6),(23053,3,7),(23056,3,8),(22809,3,9),(22907,3,10),(22930,3,11),(22798,3,12),(0x1dd34f,3,25),(0x44b456,3,36),(0x1377d2,3,58),(0xb5c7a,3,60),(0x4c17a0,3,62),(11224,4,4),(22680,4,5),(22749,4,6),(22925,4,7),(22607,4,8),(22869,4,9),(22790,4,10),(22819,4,11),(22884,4,12),(11429,5,5),(22953,5,6),(22911,5,7),(22927,5,8),(23027,5,9),(22920,5,10),(22931,5,11),(22854,5,12),(11479,6,6),(22880,6,7),(22976,6,8),(22906,6,9),(23013,6,10),(22910,6,11),(22857,6,12),(0x268a1,6,46),(11344,7,7),(22832,7,8),(22950,7,9),(22903,7,10),(22968,7,11),(22901,7,12),(11417,8,8),(23072,8,9),(22797,8,10),(23106,8,11),(23031,8,12),(11293,9,9),(22963,9,10),(22998,9,11),(22845,9,12),(11205,10,10),(23133,10,11),(23148,10,12),(12558,10,43),(11356,11,11),(22767,11,12),(0x29d085,11,58),(0xaa46e,11,62),(11324,12,12),(1574,13,43),(876,14,45),(0x199c4,17,25),(18678,17,57),(76959,17,58),(0x4e0b4,24,57),(0x3720f,24,58),(4908,24,62),(0x1d4cc,25,25),(55631,25,51),(94612,25,57),(1171,28,43),(4755,29,43),(0x49570,32,36),(2159,32,43),(19076,32,46),(0x92712,32,59),(0x733b6,35,36),(40862,35,43),(0x1469ce,35,46),(90064,35,58),(33518,36,54),(0x162f1d,36,59),(0x161a91,36,61),(1174,40,43),(98417,43,45),(25505,43,46),(40657,43,48),(49597,43,59),(15837,43,61),(23447,43,62),(0xa8ad0,44,58),(0xfc583,45,45),(0x2dad94,45,46),(0x19262,45,49),(0x8f4e3,45,53),(0x1abdec,45,54),(0x28d539,45,58),(0x11b7bd,45,60),(0x135c78,46,48),(0x10cc94,46,54),(0x152626,46,56),(0x22f55,48,54),(0x317cb,48,58),(0xd8519,48,59),(0x8a3eb,51,58),(0xfa0cb,51,60),(0x14d650,51,62),(0x200f4,54,54),(0x46969,55,57),(0x641a2,55,58),(0x1756b2,55,62),(0x5a91a,56,57),(0x19d48c,56,59),(0xc5c01,56,62),(40832,58,58),(0xb928e,58,61),(0xa56c9,59,62),(0x15fb0a,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(99837,![1,1,4,0,-1,-1,0,0,-2,1,-3,2,1]),(353,![14,6,40,-2,-6,-6,3,-4,-16,7,-27,16,12]),(39361,![2,-1,0,0,-2,2,4,-2,1,-1,0,-4,1]),(983,![9,9,14,-40,-19,-14,-2,21,12,-17,9,-6,-24]),(300,![12,-7,13,10,-16,-18,-8,-26,-19,30,40,-8,-22]),(83,![1,40,-9,-2,7,-9,4,9,0,31,-11,-24,1])]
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
theorem conclusion : AffineWireTree.Solves t3198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3198

namespace W113Vega13.C08.N3200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1dacacba15d4cb83c0,0x20110101100,[.raw 2 0x3fd775f 18 0x13d013a012d022408013d0139012d020c08]⟩,⟨2,0x185b5acf25038440,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13d013a012d02240801390223020c06]⟩,⟨2,0x16bec6e454a69e180,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x658b109a0af90a00,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f02013e020c020306]⟩,⟨2,0x2d36b7a88f010ff00,0x2100100110100,[.raw 2 0x37df5df 8 0x13c02012e020304]⟩,⟨2,0x5c16580145c20e3c0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5341b270c0d231900,0x1100100110200,[.raw 2 0x17df5ff 25 0x13c020f3f053d0a3a052e052d041d021a0211020e28031415]⟩,⟨2,0x6983c35ce98863e60,0x1100100111200,[.raw 2 0x17df57f 23 0x133020f3f053d0a3a052e052d041d021a0211020e1413]⟩,⟨2,0xb9633f09083114580,0x110011000211,[.raw 2 0x35f5ff5 14 0x13f0133012f06013e020c020306]⟩,⟨2,0x15a1ce50e8363abc0,0x110011001211,[.raw 2 0x35f5f75 14 0x13f0133012f020308013e020c04]⟩,⟨2,0x4fcc0fad564137860,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e020c020306012f02]⟩,⟨2,0x56f712c1d819f56e0,0x110101020001,[.raw 2 0x35ddffd 10 0x13d0224040137020304]⟩,⟨2,0x74af3f0b7ecfd4de0,0x110101021001,[.raw 2 0x35ddf7d 10 0x13d0224020306013702]⟩,⟨2,0x551de41469003fac0,0x120101010001,[.raw 2 0x37dddfd 12 0x13d0224040131012d012c06]⟩,⟨2,0x107838e4665042460,0x110201010001,[.raw 2 0x35fddfd 12 0x13d02240401390135012d06]⟩,⟨2,0x1b4992d462710f740,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x368b0c9015985c520,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x9a7d8aeec85ada40,0x1001011210001,[.raw 2 0x1f75dfd 30 0x193c193619344b30322d022b02263c191e170a1101c815013b0139012d06]⟩,⟨2,0x6f27e7d76b8fb2f40,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5efc7f6cd3bf429e0,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x407f090f53e35d20,0x1101201010011,[.raw 2 0x177ddf5 14 0x139020c04013d013a012d022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3200.length) := [(0x45da2cf90706f3b80,3,13),(0xd4c7e9d4daa0f3440,3,14),(0x3201eec96fa00efdc0,3,15),(0x37d10a5412faf85b00,3,31),(0xa3fd5f7d2fddac160,3,41),(0x4e8d69132f2d26d7a,3,43),(0xc4b415b81ca86ce8,13,43),(0xb383c0044c5e40,13,57),(0x207bd5d22135d43420,14,57),(0x15fdf47ee4b4bff00,16,43),(0x28f9f4949d4dfdcc30,16,45),(0x22a88de6c335b7a920,16,63),(0x34cf71f13605ccae,18,43),(0x1bba52713b0ba65d80,18,63),(0x30fdaf6608ff862760,19,63),(0x23957343e0c05efd60,23,45),(0x38eada69a2470cca0,23,59),(0x2b00de0774bae6d080,24,57),(0x1548e108e780a73410,24,59),(0x5af63ab20c12fef00,25,25),(0x706c36e32708761080,25,36),(0x1fa995b79c7b62e90,25,43),(0x9dc1af01b8781b3f0,25,45),(0x404ae38fa98ff19780,25,58),(0x9202f814394d1c3e0,25,60),(0x261b6936e9a4dc500,29,29),(0x4c7d24e1cdf8e09980,29,36),(0xbcc8d5197a11f7260,29,46),(0x26491b287265046e30,29,59),(0xa5ad45049b1202e,30,43),(0xe5c5f4880927748,31,43),(0x2a3f949521d4007830,31,45),(0x18b7c88a7e2b5932c0,31,57),(0xeef8ab2facf6d1950,31,59),(0x3124bea5306474c680,32,36),(0xb36c8d9c7479917c0,32,59),(0xbef2c8bffba46c93c0,35,36),(0x13b6d9b09cb1402f2,35,43),(0xdb4c9ff1ab865542e0,35,58),(0x98016bde5ffa39d12,36,43),(0x6cc1abbb7156a64de0,36,44),(0xdcb456f832d787a3d0,36,59),(0xc74a0926eb5a5f82a0,36,62),(0x20d6c25bfa3f7afb30,39,59),(0x20a50d476b163b6f0,40,59),(0x14b585aeb036cf4d0,42,45),(0x27a56a93978be0ab,43,43),(0x6025088a5f99e2293,43,45),(0x3665f58f3ddf43efc,43,47),(0x3d87719da72a6d4c0,43,48),(0x2330229421e88ac870,44,44),(0x308fd2b6dc2f04a330,45,50),(0x6762a691659db7bb28,45,53),(0xadc4f28d96b4e33c60,45,63),(0xb0eb79a39bfc45f40,46,62),(0x36bc8c24a33f7b3780,46,63),(0x284cca4c1761d59b8,47,48),(0x133b58883a295b5080,47,63),(0x27c3b7a4b0361f2628,48,48),(0x2f98a52d5b1199708,48,57),(0x69491097260a392300,48,63),(0x3e2da401cba9b4010,50,63),(0x44089387d8501fb860,51,51),(0x60d71a93ac03f5b550,54,63),(0x1b31e186e059a560b0,56,57),(0x4830566e89fe57358,56,59),(0x2164dd5f44f4136180,57,57),(0x19969f3950ae5c1570,58,58),(0x8b47a18dd8be3176f0,58,59),(0x392b90a18d9099cd70,58,62),(0x183c9884cf780338b0,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3200

namespace W113Vega13.C08.N3201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1d72efee1d3f4cd366,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xc1799a6aab74fa52a,0x2100100110100,[.raw 2 0x37df5df 8 0x13c02012e020304]⟩,⟨2,0x177a1b70f163fc44b2,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e02193f6e3b19381937192d032b01261820181d0e1a0e0f01aa17]⟩,⟨2,0x1bc3273bdb9a7adf72,0x1001010110002,[.raw 2 0x1f775ff 46 0x2f73f323e02933c01af3a01c835323203db3001e12e03a92d222b042901aa19141807841b01390136012d020308]⟩,⟨2,0x14a10323ef6d627722,0x1001010111002,[.raw 2 0x1f7757f 27 0xf3f0a350f300f2d012b021a0419021714031e1301390136012d06]⟩,⟨2,0x7fc46aa9e8eeddfa6,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f02013e020c020306]⟩,⟨2,0x135d1d92dd1c8220d6,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13d013a012d02240801390223020c06]⟩,⟨2,0x630b145e37cc20a4a,0x110101001112,[.raw 2 0x35ddf57 46 0x1390136012d02030802f73f323e02933c01af3a01c835323203db3001e12e03a92d222b042901aa19141807841b]⟩,⟨2,0x645c43daf99039da4,0x20110101100,[.raw 2 0x3fd775f 18 0x13d013a012d022408013d0139012d020c08]⟩,⟨2,0x58ce4aa60f232d6,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x1177ac0161baab9846,0x110121001110,[.raw 2 0x35ddf57 40 0x1380202f73f323e02933c01af3a01c835323203db3001e12e03a92d222b042901aa19141807841b]⟩,⟨2,0xdc4e2f598f78a685c,0x120101010001,[.raw 2 0x37dddfd 12 0x13d0224040131012d012c06]⟩,⟨2,0xf38f09596223acf00,0x110101000201,[.raw 2 0x35ddffd 8 0x136020137020304]⟩,⟨2,0x71d36a4fa31cad22a,0x110101020001,[.raw 2 0x35ddffd 10 0x13d0224040137020304]⟩,⟨2,0x4cd315be89fedb852,0x110101021001,[.raw 2 0x35ddf7d 10 0x13d0224020306013702]⟩,⟨2,0x554c226766380564,0x10211000111,[.raw 2 0x3df5fd5 25 0x2d3e193814362d2e142d012b3224121f081902154615013f02]⟩,⟨2,0x1aa757aa623380446,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xb49b6c18fc20d0c6e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x505cc637d8d7b7c70,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x5cd38345e4509bd56,0x110201010011,[.raw 2 0x35fddf5 12 0x13d0139012d022408013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3201.length) := [(0xb5dd6461ffff70c73c,3,13),(0x2ee3c65f4c881da288,3,14),(0x9760e1a0485cbfddc,3,15),(0xabe78d32152552f84,3,16),(0x7753817e7b8987e60,3,40),(0x42a629014f4e4d23e,3,43),(0x4dc8e0c9ef02fa6e70,3,51),(0x4e90d4d161f1666aec,3,63),(0xd79410b2f30f4e3e0,14,14),(0x1bf537e9a13b6bb11a,14,49),(0x1080d9f7a64d8dd0e6,15,45),(0x51bbb5752ab10fc648,16,45),(0x11cb323aef54b3e88,17,58),(0xffcfb7ac849db76e6,18,63),(0x23c0ce3b6874bfe3d2,24,46),(0x1c70f39cb29b865d1a,24,57),(0x2a974212cba592ffae,24,59),(0x14e9aded3c4e1abfa8,25,25),(0x87b9ec1350dee78d6,25,45),(0x149d4584ae699a1af8,25,46),(0x63a77f442d5fa8dd64,25,62),(0x7d4f8860e0fe3aa95e,25,63),(0x1cc191d61c41b079aa,26,45),(0xa8662f441f5c3bdf0,29,36),(0x2890105d2000ba4032,30,45),(0x465e57bc6101b0228,31,63),(0xc547a33233763697a0,32,36),(0x3ce7d9eafbc97af400,32,46),(0x405726ded9ab532ab0,33,46),(0x59f7a0fadd885bdda,35,43),(0x352a3722c96ba2a592,35,45),(0x5e318bdf86374fdd56,35,63),(0x24897f3166d9622fe8,36,44),(0x16fe800abfc46393bd4,36,61),(0x2bde6d753b34cec8a2,36,62),(0x5bbc1900ca61e9659,38,46),(0x10be07e1ddb10b761e,38,59),(0x703d7f74ae74ebc8e,40,45),(0x8ed297b90ae67ef1,43,43),(0xa5965f2827735bc85,43,44),(0xa986c51138110fa6e,43,45),(0x77a36d146a215b31b,43,46),(0x79347d7f0112f8a21,43,47),(0x28f9c11c1b8259c75,43,48),(0x1527eb74f7a5b70879,43,59),(0x3eaa1afaa7afe2f81,43,63),(0x953572d25c5d20a372,44,44),(0x8929443e20209c6eb1,45,48),(0x30f5543810b673bf5d,45,50),(0x84650887f6353caa32,45,58),(0x2baba5ea02682518e1,46,46),(0x531270924daacda2f2,46,54),(0x4208c13308bb1ae615,46,56),(0x96229dc034db9f40a3,46,62),(0x7985ceb071985e6cb1,47,48),(0x313fdde8c3a8f326ce,48,48),(0x31aab726a403e95ef1,48,58),(0x645430edad88c3b1eb,49,57),(0x2c90d520aa4b2c125a,50,60),(0xcd63b874f9095cf4a2,51,51),(0xe3fcef178845cd7ac,55,58),(0x23187a0171a52a98bcd,56,57),(0x1ee7779cf5bb0b050d3,56,59),(0x113736d4feb630bcd07,57,60),(0x11147fd0231715c9b1b,57,61),(0x48b13d4da909599f2,57,63),(0x2cb50a86f136ed21b5,58,58),(0xbd06670b51d02beb9,58,62),(0x7c742f11999bad7a71,58,63),(0x41c2e0b6edb8011b06,59,61),(0x10ec33e90878e13c81c,59,62),(0x2120ca60200d4bb92f,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3201

namespace W113Vega13.C08.N3202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x53bc2aaf710b5a3ec0c2,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1305d7c0ad03d74c6236,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x15883e71d904a0b8cc0e,0x111021000011,[.raw 2 0x357dff5 11 0x12f02193d012b01261907]⟩,⟨2,0x83a945ba318eec45f90a,0x120100111100,[.raw 2 0x37df55f 27 0x503b1937192d192c022b01260a2102200c1d021a0c0f6e17012e02]⟩,⟨2,0x6b1da9951897f6519834,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193d012b01261907012f02]⟩,⟨2,0xa2c44b353576ff2a05d8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2fa889cb5090af3e2462,0x1000210101110,[.raw 2 0x1ff7757 19 0x13d0219361930022b02261e1d0a140a12640f]⟩,⟨2,0x1c646ee4b15a5ab45c78,0x1001010111210,[.raw 2 0x1f77577 8 0x137020304013602]⟩,⟨2,0x26bc3c16d1a52085f2e2,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x1c2476d259d02c19b2ae,0x1010210101100,[.raw 2 0x1df775f 19 0x193b1935192e192d012b01263224320f013902]⟩,⟨2,0x185a93c062a8f975d08e,0x1000110201110,[.raw 2 0x1fd7f57 27 0x13d0201e13401e1300429012805bc235a20641d501c280d05a313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3202.length) := [(0x905a38b37b633faacb30,3,13),(0x3990849487c290780cb30,3,14),(0x9553d77b3e475e892888,3,18),(0xb27d79ca798a5162c1a8,3,25),(0xb27d79ca798a5162c1a8,3,31),(0x2c4c6613e034093de8e2,3,40),(0x8c41f723b4fa66679efa,3,48),(0x88e136f4c82bc149ae62,13,47),(0x3a8b0fd8327039bcd1ec,13,57),(0x120ae7fa01af362a2160,14,14),(0x633c9445a1b18d9d50b2,14,46),(0x51e7b5a40bd6527752a,15,43),(0x97794790b5ae1aa12662,15,45),(0x6aef9eb02d745aaa0474,17,25),(0x955d75acf23132f4676,20,43),(0x35c0b8b3b86e8d65c932,20,45),(0x5df25334c15bdf9dd080,20,58),(0x65a48e890b6367139faa,21,46),(0x3672b43f5f24714a6d20,21,59),(0x4c1c1e8c40472f15526a,22,45),(0x16fcb8da6846b93bb870,23,44),(0xa1154c86e4755aec1b3c,24,59),(0x237cf8b3f21a0a13f98,24,60),(0x27121dc84fe7b190134,25,29),(0x6107d279b3b46ca2808,26,45),(0x12f15547e61d7f0c3874,26,48),(0x21c317f28c4a9047bf7dc,26,61),(0x4d1fdd369a347ff87b26,27,45),(0x2a31a77aa1454354f798,27,59),(0xc81a85c11215e83eeec,28,43),(0xb91830b219b5f1d27f9c,28,61),(0x581ad091906b42f3aea4,29,32),(0xd9a53fb973a5958cd9e,29,43),(0x325e4fb54a86176caf7a,29,54),(0x2709058edea10dec445a,29,55),(0x5720672b7707c3889cfc,29,56),(0x75e0ae5e39a913c6a936,29,58),(0x18703c8ed5892067afd86,30,46),(0x192a8f738eb6e734f664c,30,59),(0x63e3defec6b6f6f3eb22,30,61),(0x1604a430ffb6bae9b3c,32,32),(0x4bbeaff626f4f104d04,32,43),(0x1c26ae49bf61d196cba2,32,44),(0x1340a597d9140144b04a,32,46),(0xc6fae19f6e161822ca2e,32,59),(0xb35ec64f8096b9de5c80,32,61),(0xe15e697cdbd54d4c5fc0,33,46),(0x15b047b9a1eeabb182b4,33,54),(0x129d40091b1db3687e214,33,61),(0x82b29738b49f6bbe94d8,35,46),(0xb3ed7a8eff0b3ab7f666,36,44),(0x1284bed98c67ee092b1,38,43),(0x2f9d7fbe4fbeb6aa5580,38,45),(0x1c2023e2fafeb86a52c6,38,59),(0x191c609d9f39219b89f3,38,61),(0x111ae5eeba4d6630be7f,39,43),(0x45f95f52c76d70f72fc9,39,58),(0x1d711a0a5e774008c6f,40,43),(0x161ffb9b4c5907b2659b,40,44),(0x111c1963de500e819a5,41,43),(0xf3b3b8fc05b5fcf225,41,57),(0x157c627438e0f6a5beaf,41,58),(0x1b57bf58b47183e1c3da,41,61),(0xd3078472dd2b9a0fd46,42,45),(0x1fda66d40da72c375da,43,43),(0x37be75605a8519520bd8,43,44),(0x54680a6546e78b52890c,43,45),(0x1f7a842e63b37158850c,43,59),(0x4419de03d841dec95172d,44,44),(0x43f12b0ffd5b87e36f3e,46,52),(0x2d1b18477c7850cc9f73b,46,58),(0xc9d1f090af8cf18ec71d,47,48),(0x1401fce14d922ab054a6b,47,49),(0x12386b349b5d414f56522,48,48),(0xfb947df83b1284a9f785,48,49),(0x16e344d650df2b0135db0,51,51),(0x1d11f45982fa44ceb730b,52,54),(0xa7638e647f7339b3e14a,54,54),(0x2ff476649069f33e8d2e,55,59),(0x247363df547a375ff369d,56,59),(0x162f2cde73cfcc3bc7b64,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3202

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3202 : AffineWireTree.Solves t3202 goal := N3202.conclusion
theorem solve3201 : AffineWireTree.Solves t3201 goal := N3201.conclusion
theorem solve3200 : AffineWireTree.Solves t3200 goal := N3200.conclusion
theorem solve3199 : AffineWireTree.Solves t3199 goal := AffineWireTree.combine t3199 l3199 goal solve3200 solve3201
theorem solve3198 : AffineWireTree.Solves t3198 goal := N3198.conclusion
theorem solve3197 : AffineWireTree.Solves t3197 goal := AffineWireTree.combine t3197 l3197 goal solve3198 solve3199
theorem solve3196 : AffineWireTree.Solves t3196 goal := AffineWireTree.combine t3196 l3196 goal solve3197 solve3202
theorem solve3195 : AffineWireTree.Solves t3195 goal := N3195.conclusion
theorem solve3194 : AffineWireTree.Solves t3194 goal := N3194.conclusion
theorem solve3193 : AffineWireTree.Solves t3193 goal := N3193.conclusion
theorem solve3192 : AffineWireTree.Solves t3192 goal := AffineWireTree.combine t3192 l3192 goal solve3193 solve3194
theorem solve3191 : AffineWireTree.Solves t3191 goal := N3191.conclusion
theorem solve3190 : AffineWireTree.Solves t3190 goal := AffineWireTree.combine t3190 l3190 goal solve3191 solve3192
theorem solve3189 : AffineWireTree.Solves t3189 goal := AffineWireTree.combine t3189 l3189 goal solve3190 solve3195
theorem solve3188 : AffineWireTree.Solves t3188 goal := N3188.conclusion
theorem solve3187 : AffineWireTree.Solves t3187 goal := AffineWireTree.combine t3187 l3187 goal solve3188 solve3189
theorem solve3186 : AffineWireTree.Solves t3186 goal := AffineWireTree.combine t3186 l3186 goal solve3187 solve3196
theorem solve3185 : AffineWireTree.Solves t3185 goal := N3185.conclusion
theorem solve3184 : AffineWireTree.Solves t3184 goal := N3184.conclusion
theorem solve3183 : AffineWireTree.Solves t3183 goal := N3183.conclusion
theorem solve3182 : AffineWireTree.Solves t3182 goal := N3182.conclusion
theorem solve3181 : AffineWireTree.Solves t3181 goal := N3181.conclusion
theorem solve3180 : AffineWireTree.Solves t3180 goal := AffineWireTree.combine t3180 l3180 goal solve3181 solve3182
theorem solve3179 : AffineWireTree.Solves t3179 goal := N3179.conclusion
theorem solve3178 : AffineWireTree.Solves t3178 goal := AffineWireTree.combine t3178 l3178 goal solve3179 solve3180
theorem solve3177 : AffineWireTree.Solves t3177 goal := AffineWireTree.combine t3177 l3177 goal solve3178 solve3183
theorem solve3176 : AffineWireTree.Solves t3176 goal := N3176.conclusion
theorem solve3175 : AffineWireTree.Solves t3175 goal := AffineWireTree.combine t3175 l3175 goal solve3176 solve3177
theorem solve3174 : AffineWireTree.Solves t3174 goal := N3174.conclusion
theorem solve3173 : AffineWireTree.Solves t3173 goal := AffineWireTree.combine t3173 l3173 goal solve3174 solve3175
theorem solve3172 : AffineWireTree.Solves t3172 goal := AffineWireTree.combine t3172 l3172 goal solve3173 solve3184
theorem solve3171 : AffineWireTree.Solves t3171 goal := AffineWireTree.combine t3171 l3171 goal solve3172 solve3185
theorem solve3170 : AffineWireTree.Solves t3170 goal := N3170.conclusion
theorem solve3169 : AffineWireTree.Solves t3169 goal := N3169.conclusion
theorem solve3168 : AffineWireTree.Solves t3168 goal := N3168.conclusion
theorem solve3167 : AffineWireTree.Solves t3167 goal := AffineWireTree.combine t3167 l3167 goal solve3168 solve3169
theorem solve3166 : AffineWireTree.Solves t3166 goal := N3166.conclusion
theorem solve3165 : AffineWireTree.Solves t3165 goal := AffineWireTree.combine t3165 l3165 goal solve3166 solve3167
theorem solve3164 : AffineWireTree.Solves t3164 goal := N3164.conclusion
theorem solve3163 : AffineWireTree.Solves t3163 goal := AffineWireTree.combine t3163 l3163 goal solve3164 solve3165
theorem solve3162 : AffineWireTree.Solves t3162 goal := AffineWireTree.combine t3162 l3162 goal solve3163 solve3170
theorem solve3161 : AffineWireTree.Solves t3161 goal := N3161.conclusion
theorem solve3160 : AffineWireTree.Solves t3160 goal := AffineWireTree.combine t3160 l3160 goal solve3161 solve3162
theorem solve3159 : AffineWireTree.Solves t3159 goal := AffineWireTree.combine t3159 l3159 goal solve3160 solve3171
theorem solve3158 : AffineWireTree.Solves t3158 goal := N3158.conclusion
theorem solve3157 : AffineWireTree.Solves t3157 goal := N3157.conclusion
theorem solve3156 : AffineWireTree.Solves t3156 goal := AffineWireTree.combine t3156 l3156 goal solve3157 solve3158
theorem solve3155 : AffineWireTree.Solves t3155 goal := N3155.conclusion
theorem solve3154 : AffineWireTree.Solves t3154 goal := AffineWireTree.combine t3154 l3154 goal solve3155 solve3156
theorem solve3153 : AffineWireTree.Solves t3153 goal := N3153.conclusion
theorem solve3152 : AffineWireTree.Solves t3152 goal := AffineWireTree.combine t3152 l3152 goal solve3153 solve3154
theorem solve3151 : AffineWireTree.Solves t3151 goal := N3151.conclusion
theorem solve3150 : AffineWireTree.Solves t3150 goal := AffineWireTree.combine t3150 l3150 goal solve3151 solve3152
theorem solve3149 : AffineWireTree.Solves t3149 goal := AffineWireTree.combine t3149 l3149 goal solve3150 solve3159
theorem solve3148 : AffineWireTree.Solves t3148 goal := AffineWireTree.combine t3148 l3148 goal solve3149 solve3186
theorem solve3147 : AffineWireTree.Solves t3147 goal := N3147.conclusion
theorem solve3146 : AffineWireTree.Solves t3146 goal := N3146.conclusion
theorem solve3145 : AffineWireTree.Solves t3145 goal := AffineWireTree.combine t3145 l3145 goal solve3146 solve3147
theorem solve3144 : AffineWireTree.Solves t3144 goal := N3144.conclusion
theorem solve3143 : AffineWireTree.Solves t3143 goal := N3143.conclusion
theorem solve3142 : AffineWireTree.Solves t3142 goal := AffineWireTree.combine t3142 l3142 goal solve3143 solve3144
theorem solve3141 : AffineWireTree.Solves t3141 goal := N3141.conclusion
theorem solve3140 : AffineWireTree.Solves t3140 goal := AffineWireTree.combine t3140 l3140 goal solve3141 solve3142
theorem solve3139 : AffineWireTree.Solves t3139 goal := AffineWireTree.combine t3139 l3139 goal solve3140 solve3145
theorem solve3138 : AffineWireTree.Solves t3138 goal := N3138.conclusion
theorem solve3137 : AffineWireTree.Solves t3137 goal := N3137.conclusion
theorem solve3136 : AffineWireTree.Solves t3136 goal := AffineWireTree.combine t3136 l3136 goal solve3137 solve3138
theorem solve3135 : AffineWireTree.Solves t3135 goal := AffineWireTree.combine t3135 l3135 goal solve3136 solve3139
theorem solve3134 : AffineWireTree.Solves t3134 goal := N3134.conclusion
theorem solve3133 : AffineWireTree.Solves t3133 goal := AffineWireTree.combine t3133 l3133 goal solve3134 solve3135
theorem solve3132 : AffineWireTree.Solves t3132 goal := N3132.conclusion
theorem solve3131 : AffineWireTree.Solves t3131 goal := N3131.conclusion
theorem solve3130 : AffineWireTree.Solves t3130 goal := N3130.conclusion
theorem solve3129 : AffineWireTree.Solves t3129 goal := AffineWireTree.combine t3129 l3129 goal solve3130 solve3131
theorem solve3128 : AffineWireTree.Solves t3128 goal := AffineWireTree.combine t3128 l3128 goal solve3129 solve3132
theorem solve3127 : AffineWireTree.Solves t3127 goal := N3127.conclusion
theorem solve3126 : AffineWireTree.Solves t3126 goal := AffineWireTree.combine t3126 l3126 goal solve3127 solve3128
theorem solve3125 : AffineWireTree.Solves t3125 goal := N3125.conclusion
theorem solve3124 : AffineWireTree.Solves t3124 goal := AffineWireTree.combine t3124 l3124 goal solve3125 solve3126
theorem solve3123 : AffineWireTree.Solves t3123 goal := N3123.conclusion
theorem solve3122 : AffineWireTree.Solves t3122 goal := AffineWireTree.combine t3122 l3122 goal solve3123 solve3124
theorem solve3121 : AffineWireTree.Solves t3121 goal := N3121.conclusion
theorem solve3120 : AffineWireTree.Solves t3120 goal := N3120.conclusion
theorem solve3119 : AffineWireTree.Solves t3119 goal := AffineWireTree.combine t3119 l3119 goal solve3120 solve3121
theorem solve3118 : AffineWireTree.Solves t3118 goal := AffineWireTree.combine t3118 l3118 goal solve3119 solve3122
theorem solve3117 : AffineWireTree.Solves t3117 goal := AffineWireTree.combine t3117 l3117 goal solve3118 solve3133
theorem solve3116 : AffineWireTree.Solves t3116 goal := AffineWireTree.combine t3116 l3116 goal solve3117 solve3148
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
    have v3116 : Valid t3116 x := by
      refine push_valid 38 t3070 ⟨negLinear l3070, true⟩ x v3070 ?_
      change 0 < evalLinear (negLinear l3070) x
      rw [evalLinear_neg, e3070]
      exact neg_pos.mpr (hneg 5292 (by decide))
    exact solve3116 x (fun j => hw.nonneg _) (weights_mass w hw) v3116
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
