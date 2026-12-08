import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15751 := AffineClosure.positive t15750 l15750
def l15751 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16023 := AffineClosure.negative t15751 l15751
def l16023 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t16145 := AffineClosure.negative t16023 l16023
def l16145 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16153 := AffineClosure.negative t16145 l16145
def l16153 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16154 := AffineClosure.positive t16153 l16153
def l16154 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t16155 := AffineClosure.positive t16154 l16154
def l16155 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,1]
def t16156 := AffineClosure.positive t16155 l16155
def l16156 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t16157 := AffineClosure.positive t16156 l16156
def l16157 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t16158 := AffineClosure.positive t16157 l16157
def t16159 := AffineClosure.negative t16157 l16157
def t16160 := AffineClosure.negative t16156 l16156
def l16160 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t16161 := AffineClosure.positive t16160 l16160
def t16162 := AffineClosure.negative t16160 l16160
def l16162 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16163 := AffineClosure.positive t16162 l16162
def t16164 := AffineClosure.negative t16162 l16162
def t16165 := AffineClosure.negative t16155 l16155
def l16165 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,-1,1,1]
def t16166 := AffineClosure.positive t16165 l16165
def l16166 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16167 := AffineClosure.positive t16166 l16166
def l16167 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16168 := AffineClosure.positive t16167 l16167
def l16168 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16169 := AffineClosure.positive t16168 l16168
def t16170 := AffineClosure.negative t16168 l16168
def t16171 := AffineClosure.negative t16167 l16167
def l16171 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t16172 := AffineClosure.positive t16171 l16171
def t16173 := AffineClosure.negative t16171 l16171
def t16174 := AffineClosure.negative t16166 l16166
def t16175 := AffineClosure.negative t16165 l16165
def l16175 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t16176 := AffineClosure.positive t16175 l16175
def l16176 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16177 := AffineClosure.positive t16176 l16176
def l16177 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t16178 := AffineClosure.positive t16177 l16177
def t16179 := AffineClosure.negative t16177 l16177
def t16180 := AffineClosure.negative t16176 l16176
def t16181 := AffineClosure.negative t16175 l16175
def l16181 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16182 := AffineClosure.positive t16181 l16181
def t16183 := AffineClosure.negative t16181 l16181
def l16183 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16184 := AffineClosure.positive t16183 l16183
def l16184 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16185 := AffineClosure.positive t16184 l16184
def l16185 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16186 := AffineClosure.positive t16185 l16185
def t16187 := AffineClosure.negative t16185 l16185
def t16188 := AffineClosure.negative t16184 l16184
def t16189 := AffineClosure.negative t16183 l16183
def l16189 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t16190 := AffineClosure.positive t16189 l16189
def t16191 := AffineClosure.negative t16189 l16189
def t16192 := AffineClosure.negative t16154 l16154
def l16192 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t16193 := AffineClosure.positive t16192 l16192
def l16193 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,1,-1]
def t16194 := AffineClosure.positive t16193 l16193
def l16194 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t16195 := AffineClosure.positive t16194 l16194
def l16195 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16196 := AffineClosure.positive t16195 l16195
def t16197 := AffineClosure.negative t16195 l16195
def t16198 := AffineClosure.negative t16194 l16194
def l16198 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16199 := AffineClosure.positive t16198 l16198
def l16199 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16200 := AffineClosure.positive t16199 l16199
def l16200 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t16201 := AffineClosure.positive t16200 l16200
def l16201 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t16202 := AffineClosure.positive t16201 l16201
def l16202 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16203 := AffineClosure.positive t16202 l16202
def t16204 := AffineClosure.negative t16202 l16202
def t16205 := AffineClosure.negative t16201 l16201
def l16205 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t16206 := AffineClosure.positive t16205 l16205
def t16207 := AffineClosure.negative t16205 l16205
def t16208 := AffineClosure.negative t16200 l16200
def t16209 := AffineClosure.negative t16199 l16199
def l16209 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t16210 := AffineClosure.positive t16209 l16209
def t16211 := AffineClosure.negative t16209 l16209
def l16211 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16212 := AffineClosure.positive t16211 l16211
def t16213 := AffineClosure.negative t16211 l16211
def t16214 := AffineClosure.negative t16198 l16198
def l16214 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t16215 := AffineClosure.positive t16214 l16214
def t16216 := AffineClosure.negative t16214 l16214
def t16217 := AffineClosure.negative t16193 l16193
def l16217 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16218 := AffineClosure.positive t16217 l16217
def l16218 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16219 := AffineClosure.positive t16218 l16218
def l16219 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16220 := AffineClosure.positive t16219 l16219
def l16220 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16221 := AffineClosure.positive t16220 l16220
def l16221 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16222 := AffineClosure.positive t16221 l16221
def t16223 := AffineClosure.negative t16221 l16221
def t16224 := AffineClosure.negative t16220 l16220
def t16225 := AffineClosure.negative t16219 l16219
def t16226 := AffineClosure.negative t16218 l16218
def t16227 := AffineClosure.negative t16217 l16217
def l16227 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16228 := AffineClosure.positive t16227 l16227
def l16228 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16229 := AffineClosure.positive t16228 l16228
def t16230 := AffineClosure.negative t16228 l16228
def t16231 := AffineClosure.negative t16227 l16227
def t16232 := AffineClosure.negative t16192 l16192
def l16232 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16233 := AffineClosure.positive t16232 l16232
def t16234 := AffineClosure.negative t16232 l16232
def l16234 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16235 := AffineClosure.positive t16234 l16234
def l16235 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16236 := AffineClosure.positive t16235 l16235
def t16237 := AffineClosure.negative t16235 l16235
def t16238 := AffineClosure.negative t16234 l16234
def l16238 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16239 := AffineClosure.positive t16238 l16238
def t16240 := AffineClosure.negative t16238 l16238
end W113Vega13.C00

namespace W113Vega13.C00.N16158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f7b989,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x5e4d4b9,0x2110010000111,[.raw 2 0x35f7fd5 14 0x137013601310601330132013106]⟩,⟨2,0x4cb04ec,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370136013106013302]⟩,⟨2,0x3f1b58c,0x1110010001112,[.raw 2 0x15f7f57 16 0x131020b04013301320131012f012e0a]⟩,⟨2,0x1516b07,0x2001001011011,[.raw 2 0x3f7dd75 8 0x138020137020704]⟩,⟨2,0x2c98a03,0x1110010000112,[.raw 2 0x15f7fd7 18 0x1370136013106023301320231012f012e0a]⟩,⟨2,0x1f998b3,0x1010010001112,[.raw 2 0x1df7f57 25 0x13102053705360a3305320f2f412e322c0228141d18127d15]⟩,⟨2,0x1048d4,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x677f58f,0x1001100111200,[.raw 2 0x1f5f57f 21 0xa380a3705330531052e0220021d06180f11012d02]⟩,⟨2,0xa916a70,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020139020904]⟩,⟨2,0x5a2371,0x110201010001,[.raw 2 0x35fddfd 23 0x12f020f380531142e01271424041d0a18021206102313]⟩,⟨2,0x18dfe6d,0x101101210001,[.raw 2 0x375ddfd 25 0x53705360a3305320f2f412e322c0228141d18127d15013902]⟩,⟨2,0x314b735,0x1010010201110,[.raw 2 0x1df7f57 25 0x13902053705360a3305320f2f412e322c0228141d18127d15]⟩,⟨2,0x3154ec2,0x1001010121110,[.raw 2 0x1f77757 23 0xf39053805360535052e0220021d06180a0b0f13012f02]⟩,⟨2,0xac122e0,0x2001011010011,[.raw 2 0x3f75df5 14 0x136013201310601370133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16158.length) := [(0xae3cc,0,0),(0x15bd51,0,1),(0x15c07b,0,2),(0x15c400,0,3),(0x15c69f,0,4),(0x15c19e,0,5),(0x15b92f,0,6),(0x15bd92,0,7),(0x15bb64,0,8),(0x15bc53,0,9),(0x15bec2,0,10),(0x15c528,0,11),(0x15c732,0,12),(0xae0bb,1,1),(0x15bed4,1,2),(0x15bd79,1,3),(0x15bfb0,1,4),(0x15c0c1,1,5),(0x15c2d2,1,6),(0x15c26d,1,7),(0x15c5b1,1,8),(0x15c3b4,1,9),(0x15beef,1,10),(0x15bd47,1,11),(0x15c095,1,12),(0xae077,2,2),(0x15c283,2,3),(0x15c236,2,4),(0x15c0a1,2,5),(0x15c2f4,2,6),(0x15bf19,2,7),(0x15c106,2,8),(0x15bf89,2,9),(0x15c2e7,2,10),(0x15c187,2,11),(0x15bb31,2,12),(0xae1de,3,3),(0x15c4db,3,4),(0x15c220,3,5),(0x15bd17,3,6),(0x15bcee,3,7),(0x15bc53,3,8),(0x15bdca,3,9),(0x15c0ca,3,10),(0x15c5d0,3,11),(0x15c028,3,12),(0xae161,4,4),(0x15bf93,4,5),(0x15bf1a,4,6),(0x15bc73,4,7),(0x15b934,4,8),(0x15bad7,4,9),(0x15c467,4,10),(0x15c52d,4,11),(0x15c211,4,12),(0xae136,5,5),(0x15bf8d,5,6),(0x15c2be,5,7),(0x15bf57,5,8),(0x15c2aa,5,9),(0x15c094,5,10),(0x15bf1c,5,11),(0x15be5c,5,12),(0xae234,6,6),(0x15c023,6,7),(0x15c4f7,6,8),(0x15c35c,6,9),(0x15bf65,6,10),(0x15c0db,6,11),(0x15c10b,6,12),(0xae3d7,7,7),(0x15c5a9,7,8),(0x15c632,7,9),(0x15bd9c,7,10),(0x15bc2e,7,11),(0x15c01a,7,12),(0xae2c0,8,8),(0x15c4c3,8,9),(0x15c15a,8,10),(0x15bcea,8,11),(0x15bfe9,8,12),(0xae3c9,9,9),(0x15bf77,9,10),(0x15ba91,9,11),(0x15bd1e,9,12),(0xadf36,10,10),(0x15c4ca,10,11),(0x15c292,10,12),(0xae243,11,11),(0x15bd5c,11,12),(0xae27d,12,12),(0x5c51314,14,36),(0x310cb5c,14,54),(0x12801b9e,14,57),(0x186b7ca,17,54),(0x340650f,24,36),(0x194f80e7,24,54),(0xadf2955,24,56),(0x14c4455c,24,57),(0xa7f0d5,29,39),(0x4b74af0,29,44),(0x11e4ad2,29,45),(0x968567c,29,55),(0x261f246,30,47),(0x7f95f28,31,54),(0xb4524a,31,55),(0x32c6fcb4,31,57),(0x18755e3e,32,55),(0x19b201a,34,40),(0x69b219b,34,45),(0x59b40b0,34,51),(0xd21071c,34,52),(0x3a9193e2,34,55),(0x27114cf9,35,47),(0x6507622f,35,56),(0x4c446c,36,39),(0xcc58968,36,43),(0x541b82a,36,47),(0x2c8bb332,36,55),(0x483056cd,36,56),(0x375b804,39,46),(0x6ade184,39,54),(0x25fdeaf,39,56),(0x1c0453d,39,57),(0x1953771,40,46),(0x4e3e61,40,56),(0x60490d,40,57),(0x1dc245c,43,46),(0x10bb79f0,44,51),(0x2ea84591,44,56),(0x24d25c3f,46,47),(0x244c2388,46,50),(0x7891c20,46,51),(0x125ff7e64,46,54),(0x64f8a551,46,55),(0x91b0be7d,46,57),(0x2e016b9b,47,47),(0x3d2e68e8,47,51),(0x13cce8ae8,47,54),(0xe74d2b9,47,55),(0x35ef97ac,47,57),(0x1ed09d69,49,53),(0x69857dbe,49,54),(0x123ab307,49,55),(0x5c3d0243,51,54),(0x1154546f,51,55),(0x127d3ae9,51,57),(0x18185827,52,54),(0x38472f5e,52,56),(0x5b66cddd,54,55),(0xaa08e949,54,56),(0x127ef97b,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xea602,![17,37,16,9,-33,-30,-12,25,-36,-15,25,4,40]),(0x93206,![6,3,-19,-39,-18,14,11,7,-8,15,-8,-33,40]),(77353,![0,26,5,-4,-29,-23,40,-11,1,-19,24,1,-4]),(0x22c7e,![40,-8,-15,11,22,-9,-6,-32,-29,-29,11,7,32]),(0xb5ee8d,![0,2,-1,-2,0,0,0,2,3,-1,-4,-3,4]),(10627,![40,6,-15,5,-13,-8,3,7,12,-21,18,-30,-26]),(0x2c458,![6,-21,-11,10,14,40,-24,9,-4,35,-25,-24,-27]),(0xf032d,![2,6,10,18,-17,-4,8,-22,-4,-5,31,29,-40]),(0xd3c8c1,![4,-1,-1,2,1,0,-4,1,-2,-1,1,1,1]),(0x72ab4,![38,-11,-6,18,7,4,-40,13,-21,-15,6,15,8]),(0x1a0e47,![23,-6,-23,10,7,-4,15,5,4,-5,11,-40,-23]),(0x39042,![2,-25,26,29,37,2,-7,-32,-22,-26,4,40,-23]),(0x211912,![4,0,-2,1,-2,0,-1,0,-2,-1,4,0,-2]),(0xa1614,![39,4,-20,9,-23,-3,-5,5,-16,-12,40,1,-19]),(0x67f34,![13,-21,-11,13,13,40,-40,14,-31,34,-16,-19,1])]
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
theorem conclusion : AffineWireTree.Solves t16158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16158

namespace W113Vega13.C00.N16159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x90abc5739cf2389902,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x1961977cc72dd0d07a6,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a391938192e01271424021f0c18061402130a103715]⟩,⟨2,0xe27fde66a1d10c1cd0,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a383c31412e02270a23101a0418161202100a0b7315]⟩,⟨2,0xdd7f68cfa91f29a056,0x201011010011,[.raw 2 0x3f75df5 10 0x1360201370133013106]⟩,⟨2,0x20e2390f80b2c424a08,0x2001011010011,[.raw 2 0x3f75df5 14 0x136013201310601370133013106]⟩,⟨2,0x3a9805dfda46dee8c4,0x101201010001,[.raw 2 0x377ddfd 17 0x1390205310a2402200219041402100f0d]⟩,⟨2,0x3d0b6ab4c8f83c9fd4,0x1001100111200,[.raw 2 0x1f5f57f 21 0xa380a3705330531052e0220021d06180f11012d02]⟩,⟨2,0x44111755d89ec623ec,0x1110010000112,[.raw 2 0x15f7fd7 18 0x1370136013106023301320231012f012e0a]⟩,⟨2,0x9d9f1071142c14da66,0x1001010101112,[.raw 2 0x1f77757 25 0xa383c31412e02270a23101a0418161202100a0b7315012f02]⟩,⟨2,0x2eb362cd2b174596b6,0x100102111100,[.raw 2 0x37df55f 10 0x1330131012c06012b02]⟩,⟨2,0x4e85db40a0d8c37238,0x1001001011012,[.raw 2 0x1f7dd77 16 0x13802013701330131012f012e02070c]⟩,⟨2,0x5628af0fa4d9f35cd0,0x2001001011011,[.raw 2 0x3f7dd75 8 0x138020137020704]⟩,⟨2,0x9f72bbcb955b105b2a,0x2110010000111,[.raw 2 0x35f7fd5 14 0x137013601310601330132013106]⟩,⟨2,0x66be10f65866a4a58e,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370136013106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16159.length) := [(0x1095257b5f27e2721dc,1,39),(0x103f9de94b9d70fa0a52,1,57),(0x33f7c0f66d04716ceec5,4,57),(0x9ce2d40a4f619c66de0,11,49),(0x628495225435a0f3804,13,46),(0x3b105ba036905969390,13,49),(0x15fd0ce950d958f048e,13,56),(0x2bc4fe0015aad6d5f27,13,57),(0x2d54a6500529220f816,14,35),(0x504a37bdb8cd8dc0622,15,55),(0xfd35a6d0860de0a54a,15,56),(0x1592dc061c318f6d69d,15,57),(0x215684e2ccb5a80f730,16,35),(0x4a644a0c4aac5a180aa,16,49),(0x240f131844d8f4d43f8,16,55),(0x202b4b3b250ebffe5c8,18,35),(0x7124b306196bf4ab9a,18,54),(0x217ecec387e22f28ac,19,35),(0xeaeb4f2b8f096a76da,22,49),(0x5d0bd5ffdf39749624,24,24),(0x17cd095e059ca5885c,24,39),(0x1048b151eef00ca6d32,24,53),(0x502138d0d8ec0b62de,24,54),(0x37fc0a009c21282b60,24,56),(0x866652a556f8d19906,25,56),(0x3b4c8476e1f99e0a5d,25,57),(0x59fa9da9e4fdb63cc8c,26,35),(0x49ec33e0e05c3e07132,28,35),(0x1ce66a7ba8fd274a37e,28,49),(0xf1304ee8c9489a35182,29,35),(0x98d0605e935efaab74c,29,36),(0x9a928c2f0d9fce442c,29,39),(0x8f13836b8534883312,29,44),(0x49999445fb5c0e86c4,29,46),(0x62e8f1bab442d0725f0,29,49),(0x9df3cc0e1e2b0f037e,29,55),(0xc0e1bd19538f647a58d,29,57),(0x261a3f0ba964e5dd99a,31,35),(0x3fd82b4335e4747694,32,32),(0xc4b5bc3d3ed16aa8e,32,39),(0x26344e78d2e1ba8eb9e,32,44),(0x27026ecbd3bf5e8837e,32,46),(0x1a1e2b40194ecfead50,32,55),(0x2dbd270ea9be46d5f2e,33,35),(0x1d5a204b9538284f21c,33,49),(0x64330559754d728c52,34,40),(0x64f67aa69307df68d8e,34,57),(0x5d2ce598b944842dc28,35,53),(0x42b1c51990dd694cdc9,35,54),(0x31f413196945f296192,36,43),(0x457d03808cfd9de5948,36,48),(0x530526e8f9c61a0cbb,38,56),(0x53f0dab99541b01cec,39,44),(0x499d6100b88f10e4e3,39,49),(0x3100b74ec353187af1,39,50),(0xadde6fa6464cd6bd34,39,54),(0x2f390c82afe87514ed,40,54),(0x6851385c8fbb646edef,43,43),(0x28be3b283031b1cc279,43,50),(0x6266556ed559d9d9635,44,46),(0x46866ea3d05c52150f,44,48),(0x2921c8bceb6754a52f9,44,55),(0x13534d97f3bc1b1e9bed,44,56),(0x587f39a1c824dac1618,45,46),(0xdc0e63ad42e0a2f412,46,48),(0x6f4df9682cea16f7971,46,50),(0xc8b6bd2ed7c198c33fa,47,47),(0x97d4f056627419b9133,47,56),(0x550887c3fbfb70ce71e,47,57),(0x50d232e2f2ee67a2095,49,53),(0x9e8dbbbb259198dc2ce,49,54),(0xeac5d896929041686d,52,54),(0x804c935e2f4af865d2,52,56),(0x4daca0f65355354640,53,53),(0x78379258ea6cfbf3f6e,53,55),(0x526ce485651cc4986ce,54,55),(0x9eab3cc9c5f38532511,54,57),(0xb18a2212308d3cd6848,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16159

namespace W113Vega13.C00.N16161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3862a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x2f2c8,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053505340a332831232e0127081a02180a1202103c15]⟩,⟨2,49045,0x1001010101112,[.raw 2 0x1f77757 25 0x53505340a332831232e0127081a02180a1202103c15012f02]⟩,⟨2,0x19aff,0x2110010000111,[.raw 2 0x35f7fd5 14 0x137013601310601330132013106]⟩,⟨2,48140,0x2010110101100,[.raw 2 0x3dd775f 25 0xf3905380a3705330531052f052e0220061802141415013502]⟩,⟨2,13830,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x2d820,0x2101001010011,[.raw 2 0x377ddf5 25 0x135020f3905380a3705330531052f052e0220061802141415]⟩,⟨2,33647,0x2010010001111,[.raw 2 0x3df7f55 33 0x1310202933701963602c53501c83302de327d2c02290828052732181e1006a017]⟩,⟨2,86486,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,40152,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x136013201310601380133013106]⟩,⟨2,12906,0x110110201110,[.raw 2 0x35d7f57 12 0x13801330131020108013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16161.length) := [(1923,0,0),(4225,0,1),(3929,0,2),(4157,0,3),(3545,0,4),(4268,0,5),(3827,0,6),(3712,0,7),(3515,0,8),(4007,0,9),(3757,0,10),(4075,0,11),(3732,0,12),(1544,1,1),(3784,1,2),(3723,1,3),(4965,1,4),(2930,1,5),(3932,1,6),(3937,1,7),(4525,1,8),(3334,1,9),(4140,1,10),(3480,1,11),(3927,1,12),(0x985b3,1,14),(0x11de22,1,31),(0x194da5,1,46),(0x8639f,1,47),(0x16d556,1,51),(0x122f11,1,53),(1946,2,2),(3830,2,3),(3985,2,4),(3719,2,5),(3837,2,6),(3931,2,7),(3956,2,8),(3795,2,9),(3922,2,10),(3786,2,11),(3916,2,12),(2215,3,3),(4297,3,4),(3904,3,5),(3782,3,6),(3597,3,7),(3760,3,8),(3637,3,9),(3740,3,10),(4000,3,11),(3596,3,12),(0x4616b,3,49),(0x6c0ac,3,54),(1264,4,4),(5135,4,5),(3788,4,6),(3690,4,7),(2879,4,8),(4526,4,9),(3522,4,10),(4424,4,11),(3728,4,12),(1467,5,5),(3919,5,6),(3882,5,7),(4594,5,8),(3228,5,9),(4117,5,10),(3545,5,11),(3878,5,12),(1953,6,6),(3900,6,7),(3872,6,8),(3943,6,9),(3884,6,10),(3890,6,11),(3902,6,12),(1991,7,7),(3961,7,8),(3994,7,9),(3873,7,10),(3831,7,11),(3965,7,12),(0x1a8268,7,49),(1707,8,8),(4411,8,9),(3696,8,10),(4114,8,11),(3962,8,12),(1781,9,9),(4094,9,10),(3596,9,11),(3994,9,12),(41103,9,54),(1913,10,10),(3932,10,11),(3895,10,12),(1880,11,11),(3835,11,12),(0x2433fc,11,49),(0x117491,11,54),(1980,12,12),(0x91d97,13,46),(0x3143d,13,49),(82633,13,54),(92265,14,34),(0x22b1a,14,49),(631,14,54),(10331,15,49),(2038,16,53),(40425,17,49),(62774,18,54),(0x2829b,22,54),(0x33f27,24,24),(0x3e888,24,29),(0x146edb,24,34),(0x44d73,24,43),(0x10b757,24,46),(0x35855,24,47),(0x5fd88,24,49),(0x42df2,24,50),(91825,24,53),(0xfe8b7,24,57),(0x219cd,25,53),(0x2135a,28,54),(0x3d609,29,31),(95443,29,44),(0xba34f,29,46),(0x5f3bc,29,47),(72181,29,55),(0x9f40c,29,56),(0x9b1df,29,57),(0xd79fb,31,35),(79121,31,50),(0x4817f,32,51),(0x1a7be8,34,47),(0x5e50b,34,53),(0x39bd4f,34,55),(0x4589b5,34,57),(0x475edd,35,46),(0x1e8fc7,35,49),(0xac178,35,51),(8333,36,38),(0x36ed3,36,47),(0x2557fd,36,48),(98642,36,53),(41660,38,54),(12530,39,46),(63366,39,49),(10774,39,50),(3089,40,49),(43100,40,54),(0x140dc0,43,57),(93344,44,51),(24727,46,53),(0x12589d,46,57),(0x1b4a96,47,57),(0x5f6e3,49,57),(0x144dc4,50,51),(0xd7b96,50,53),(22502,50,57),(0x1397b6,53,53),(0xdd488,53,54),(0x86720,53,57),(0xd747d,54,55),(0x3987a,55,57),(0xcb73c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75123,![2,0,-4,0,0,1,-3,1,1,0,0,1,1]),(1357,![16,-2,-1,40,17,10,-6,-18,-15,-12,-9,11,-18]),(570,![12,-30,-4,-4,40,-33,2,2,24,-20,9,-13,2])]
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
theorem conclusion : AffineWireTree.Solves t16161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16161

namespace W113Vega13.C00.N16163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x215a1,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,54228,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1350201380133013106]⟩,⟨2,78029,0x2101001010011,[.raw 2 0x377ddf5 12 0x13502013801330132023108]⟩,⟨2,68683,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x136013201310601380133013106]⟩,⟨2,93427,0x1020110101100,[.raw 2 0x1fd775f 12 0x13801330132023108013a02]⟩,⟨2,0x295a5,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a350f3305325031462e02270a23101a0418161202107817]⟩,⟨2,16225,0x110101011002,[.raw 2 0x35ddd7f 32 0x1330131012f066437643501963101fa2e032a02270a1a28192818141202f715]⟩,⟨2,29586,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13402013801330131020108]⟩,⟨2,74233,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013901330132023108]⟩,⟨2,87467,0x110110201110,[.raw 2 0x35d7f57 12 0x13801330131020108013402]⟩,⟨2,38892,0x2010010001111,[.raw 2 0x3df7f55 32 0x131020196387d3703db3501c83302de327d2c02290828052732181e1006a017]⟩,⟨2,56670,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,96568,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1380135013106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16163.length) := [(687,0,0),(2247,0,1),(2491,0,2),(1934,0,3),(2219,0,4),(1483,0,5),(1593,0,6),(1619,0,7),(1952,0,8),(2116,0,9),(1820,0,10),(2330,0,11),(1898,0,12),(650,1,1),(1338,1,2),(1914,1,3),(2071,1,4),(1961,1,5),(2096,1,6),(2262,1,7),(1910,1,8),(2283,1,9),(2151,1,10),(1185,1,11),(1775,1,12),(0x762e9,1,14),(0xa7d2a,1,31),(44700,1,39),(45363,1,55),(0x14311e,1,56),(531,2,2),(1955,2,3),(1502,2,4),(2512,2,5),(2457,2,6),(2218,2,7),(1772,2,8),(1713,2,9),(2113,2,10),(1517,2,11),(1907,2,12),(906,3,3),(1801,3,4),(1989,3,5),(1848,3,6),(2039,3,7),(1929,3,8),(1744,3,9),(1972,3,10),(2112,3,11),(1722,3,12),(0xc60f4,3,35),(6459,3,39),(768,4,4),(2036,4,5),(2339,4,6),(2040,4,7),(2352,4,8),(1431,4,9),(1851,4,10),(1485,4,11),(1651,4,12),(790,5,5),(1747,5,6),(1892,5,7),(1658,5,8),(2297,5,9),(2195,5,10),(2205,5,11),(1573,5,12),(478,6,6),(1787,6,7),(1628,6,8),(1956,6,9),(1753,6,10),(2771,6,11),(2216,6,12),(646,7,7),(1748,7,8),(1927,7,9),(1457,7,10),(2265,7,11),(2619,7,12),(0x188cab,7,49),(1034,8,8),(2339,8,9),(1498,8,10),(1318,8,11),(2639,8,12),(526,9,9),(1548,9,10),(2142,9,11),(1960,9,12),(810,10,10),(2688,10,11),(2466,10,12),(608,11,11),(1182,11,12),(0x2e8833,11,49),(291,12,12),(0x4333e,13,46),(0x3f042,14,36),(18425,14,54),(0x1c8f8,16,46),(0x28915,24,34),(66529,24,35),(0x8e995,24,49),(0x5a7cc,24,50),(0x3d544,24,54),(84099,24,58),(90262,25,47),(0xad2a7,25,49),(0x2f39c,25,53),(1645,29,39),(12254,29,44),(96587,29,56),(69946,30,51),(0x325e0,31,35),(0x106f61,31,58),(0x3b3b5,32,46),(0x3b902,32,51),(5508,34,39),(0x3a633,34,49),(0x394e6,34,56),(0x1df098,35,46),(17538,35,53),(0xad9d7,35,54),(27399,36,39),(0xa245b,36,46),(0x201ceb,36,47),(0x249a1,36,56),(0x21000,36,57),(0x72e82,37,49),(10873,38,46),(12101,39,46),(10611,39,49),(2704,39,53),(2392,39,57),(9323,40,49),(7700,40,54),(32905,43,44),(9649,43,47),(98664,43,54),(0x53b71,44,51),(21693,45,51),(48800,46,47),(0xd7ec1,46,49),(0xed9b3,46,50),(0x11e8c1,48,54),(0xeef27,49,49),(0x21ceb,49,54),(0xa0f84,49,55),(0x7be06,50,52),(0xa21fe,50,53),(0x1d4b0,51,53),(0x513ad,51,54),(0xa4512,51,57),(0x7abeb,51,58),(0x139167,52,54),(0x50075,53,53),(0x64627,53,54),(0x26e87,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71427,![2,0,-4,0,-1,2,-2,1,1,0,0,1,1]),(843,![16,-16,-22,8,-16,8,40,4,-3,4,14,-40,-13]),(59,![1,4,7,3,-28,24,19,-5,-24,-28,12,40,-18]),(509,![29,-26,-40,-3,-1,22,-4,18,-2,-7,0,-14,18]),(167,![6,14,-2,-3,-30,24,17,-4,0,-40,-3,28,-10]),(1468,![1,-7,0,-7,-8,-6,3,26,15,0,20,-11,-40]),(91636,![2,-1,-1,4,2,-2,2,-2,0,-1,1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t16163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16163

namespace W113Vega13.C00.N16164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x15564a6dca82f6cb378554f2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xbab0b5d06a579a4e343c0f2,0x2000110101100,[.raw 2 0x3fd775f 34 0x13a02643704d835643203db3104280b2604a623322001e61d0a162814320d06a019]⟩,⟨2,0xf8c0454e85db01d04f83d40,0x1011012000011,[.raw 2 0x1d77ff5 19 0x12b020f3a05360a350533052e02210820140f]⟩,⟨2,0x126c557646d1c6ea7998fea8,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053a053505331e311e2e01270a1a02160a123c13]⟩,⟨2,0xff77943fbcd0d6e3cf6c102,0x110201010001,[.raw 2 0x35fddfd 27 0x12f021e3a053505330531052e01270a1d081a021802140a012317]⟩,⟨2,0x7fce430e1b8d520e51e490e,0x1001010100112,[.raw 2 0x1f777d7 27 0x1e3a0f371e350f302d2e012a0a1a06190616641301330131012f06]⟩,⟨2,0xece63756a88b0e63a588f2,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x136013201310601380133013106]⟩,⟨2,0x4e3a53ba33a79aaed9a7b54,0x110011001211,[.raw 2 0x35f5f75 14 0x1330131012d0601390132013106]⟩,⟨2,0xd2cb89958bef8e95735dae,0x1011010000211,[.raw 2 0x1d77ff5 19 0x130020f3a05360a350533052e02210820140f]⟩,⟨2,0x6d5df5a0210b1fe7b80d4c4,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330131013006012c02]⟩,⟨2,0x2f3bacef2ec3779b09c7a6e,0x1101001010012,[.raw 2 0x177ddf7 29 0x135020f3a053814331e311e2f142e052b0a230220021c021804141919]⟩,⟨2,0x3fe2637c1bec4474e5b6988,0x210110100100,[.raw 2 0x3dd77df 10 0x1380201350133013106]⟩,⟨2,0xdf7c85528568ff7f3655be,0x210110101100,[.raw 2 0x3dd775f 10 0x1380133013106013502]⟩,⟨2,0x886dad9473a8fc9df622282,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1350201380133013106]⟩,⟨2,0x31ad87f879ba443883cc162,0x2101001010011,[.raw 2 0x377ddf5 8 0x13502013a020a04]⟩,⟨2,0x803fd340912edd014b4d7e8,0x100102111100,[.raw 2 0x37df55f 19 0xf3a05360a350533052e02210820140f012b02]⟩,⟨2,0x13f86b1747bcadc5ee04412,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x139013201310601330131012d06]⟩,⟨2,0x142d2bd05d0e0188f1e3c50,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201330131013006]⟩,⟨2,0xaf2842d48c7cbb1fb44e52a,0x1011010200011,[.raw 2 0x1d77ff5 21 0x12b0222040f3a05360a350533052e02210820140f]⟩,⟨2,0x24bd14fcb5d2a1ed020ab9c,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13402013801330131020108]⟩,⟨2,0x2d436e3ecce5c7cb30fbe80,0x2010010001111,[.raw 2 0x3df7f55 35 0x1310201c83a4b39323801c837048d3502c53302c5324b2c0b2903280327082607e819]⟩,⟨2,0x44ad2be8a2fb9c793688c48,0x110120101100,[.raw 2 0x35df75f 14 0x138013301310601360132013106]⟩,⟨2,0x9f9b877fdacbea62155fb4,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16164.length) := [(0x506e8b97f4a050cb542bce0,1,39),(0x198d18b46cfaa6c96afed34,3,40),(0x19fa40e7e09eeaadaf859c52,13,54),(0x4255d125e5900c120f6c5fc,14,16),(0x202fb376716143d1ca07a18,14,25),(0x36c1a05b9bcc003bc408b090,14,49),(0x1f77d24f2c0b7b1bd27851f0,14,54),(0x1c65ec4ddb11f10d1990df6,15,53),(0x16058123ad5bf899f53a33dc,15,58),(0x294705b38ac57ef40586fc62,16,49),(0x37a96f5ae75d789a3c0b4b6,16,55),(0x261a087b203daf3a55eedb2,17,51),(0x4228ec095a9204a754d1519e,17,53),(0xae23528be237d17dae39e14,19,57),(0x25a9e4c32def642267c97c,20,39),(0x128e9f8146e20f9617dd7e7e,20,46),(0x14f1d2a4c04886b20a5baad0,20,58),(0x103f258291ac6bcfbad7e5bc,21,46),(0x48429bdd2d6d6c1b3bb60e2,21,54),(0x331d0f4cc382964a49451fc,22,46),(0x10c8fc26d76c28e49236c678,22,49),(0x21f1716d450bad419f94ba12,22,54),(0x8b421b289a7e2b35813688,24,39),(0xfc2aed62214ab4f049b83ea,24,51),(0x486728d05ad56f172d70d6e,24,53),(0x76f5d4886df5697434c9f24,25,52),(0x504e2b0f7c9ff55d77f9f96,25,53),(0x71c18ac825c455ecc27c4b4,26,26),(0x937f33b8f882c8b0f350284,26,35),(0x1a067804c92d07615973636,26,46),(0xe86eec8669b0c6b5a6deca8,26,53),(0xa93cc148c7f87dc90d20e22,26,54),(0x290039073a218b59802b924,27,29),(0x5f932d7054723a1abe093c0,28,29),(0xbfdeac4b859c737c7302be0,28,51),(0x4fa715b0d668abd703c0936,29,39),(0x1f039c8b769d5838048ee6e,29,40),(0x61f919c72512c02367a70bc0,29,47),(0x5705250f2677f4ed7717164,29,50),(0x2dc169beacf025080109e06,29,51),(0x8b9f07e62864bf1e93ea33c,30,32),(0xcd87e66ee7acac0bf2174a,30,46),(0x1923bfce157cc3c637116908,31,32),(0xda3a05fae542c7cd904f728,31,35),(0x958ce7d848fd48cc4e3dba8,32,32),(0x2d62cc01d43204f199c73168,32,46),(0xe2e4e37d3e45b6d76fcf83c,33,46),(0x113eadaeb8d9a81c5815c830,33,57),(0x69021be2e24da943ba2c06,34,38),(0xb0d9ee363ebd9943d2931f6,35,38),(0x983e2e599e6e50b9723b38e,35,40),(0x7ca8b5e76cee617367cf1de,35,42),(0x12ad1b2046a78511096af8a,38,46),(0x6237caab7d825bfeb054c02,38,51),(0x145ff9611cfa6ce906713bc,38,53),(0x24eb34a0226cc812306864a,38,54),(0x11a60ea5eabc0e5df52e55df,38,58),(0x109258be460513f84c88c9,39,39),(0xa48bc8fcdf0d299fe17e53,39,49),(0x6d896e4ecdbff6d9f99996,39,50),(0x1a1f584ae6f324592ff5669,39,57),(0x4a1bd86a726c3d2966d8488,40,47),(0xafdb5110d2a3b0af49d3b41,40,49),(0x274eef96aa94b7b419197fb,40,54),(0x557b4145b9de3461b53e0c2,41,46),(0x68e5a0a07201763eb7be987,41,58),(0x34060a44a049da2e0642a0f,42,49),(0x39591d678bf3e16668d7c8b3,43,43),(0x94a4063d753163b0f4f501f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16164

namespace W113Vega13.C00.N16169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe7aa8a071edd6bb86b1b5ee,0x2101001010001,[.raw 2 0x377ddfd 17 0x13b0205310a2402200219041402100f0d]⟩,⟨2,0x69a8f60c4a11b2e7107948a,0x1101002010001,[.raw 2 0x177fdfd 23 0x13b02053705320531052e052b0a240420041e02140f13]⟩,⟨2,0x19ccf25d6b62638f2807a0c,0x110201010001,[.raw 2 0x35fddfd 23 0x12f020f380531142e01271424041d0a18061402122313]⟩,⟨2,0xc6eb23e44fc3e4536c9c8de,0x1001210101110,[.raw 2 0x1f77757 23 0xf380531142e01271424041d0a18061402122313012f02]⟩,⟨2,0xf764cfc7f65035881a4c564,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x128dc976b828318513054c74,0x110101010002,[.raw 2 0x35dddff 21 0x12f02053819311e2e0127081a021802160a123711]⟩,⟨2,0x3ae39a863b99ffc026dc1a4,0x110102010001,[.raw 2 0x35dfdfd 37 0x12f024b3901963801af3701af3401fa3101e12e642c1b2703263c200a1a1e193c1803f41b]⟩,⟨2,0x2caa2bbe06e2b697264c87e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0xf0e1b564677df75eee2ffaa,0x1101001010002,[.raw 2 0x177ddff 39 0x13b0201a53704ba315a2f04d32e032908f42401e62214214c20421e01ac1c018e14140f079d1b]⟩,⟨2,0x10ceb74da80d340749f9c4,0x1001010100112,[.raw 2 0x1f777d7 29 0x53b0a3a0f390a380f3405312d2e012a0a18041608104617012f020304]⟩,⟨2,0xacff4e991af301d0fa8812a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020132020304]⟩,⟨2,0x536e8bf5af7ac5ca5ad51ee,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16169.length) := [(0x154bbdadd4a6ce287b48be8,13,31),(0x201083037336f2c9b89810fe,13,46),(0x765afdc5dcd8504fe27531a,13,54),(0x11ec7e52352dda9c5ac5f1cc,14,54),(0x159fe9d3235e603a1f510254,15,16),(0x205917238d6fb9daef3f7c0,15,26),(0x6dd9e95fe958e5a89f80ccc,15,49),(0xbf7bba2437f85a5066fc41c,15,56),(0x3ec634e3e0ee6cb755f3e88,16,32),(0x1620456519e13f27c193b3d2,17,44),(0x2aee537e3308e3fa3ec5042,17,54),(0x280364c1961c6b5b6fc738c,18,24),(0x3364372b9cfb38a20e2b6f6c,18,35),(0x8dc7d5ea1580c4412090dae,19,57),(0xfb5af4e85b87095b248f44,20,20),(0x221dcd9b61337a03345827f0,20,24),(0x6394f6329b4e42c7d522e8,21,46),(0x2ca3f32e7d6ebcdcf54e08,22,24),(0x2921535e8dbd2cb294a1b70,22,25),(0x3cf5dcec58a7e975c76c0c,22,30),(0x10a5fc82995142a4c215eb12,22,46),(0x24d2b80cc4b926457f37bc64,22,49),(0x1b18c01a36848ab73c15184,22,55),(0x5ff3055653b51692e345fd0,23,24),(0x14aea93fa5d234cbcba3ed38,24,25),(0x8b1fccc0bf77f9b84d1260,24,39),(0x64f6f00c33588a44215412,24,40),(0x2dee4aac44e65cfbc3f6b12,24,56),(0x21d1963eded64ea6eaf1c6b2,24,57),(0x91ec3d08bd211f0327a4218,25,29),(0x45c60b60d1fc2adc5693fbe,25,59),(0x861ab8253d42614fc629700,26,46),(0x23809cabeb02209d2e8d46c,26,49),(0x31e3b6063d8a229a9ecda592,26,55),(0x1e34ffa85668084b8937ad0c,26,56),(0x5eb23b104c859a1f692fe26,27,57),(0x3ac7f299320c0fd1b314a1c,28,32),(0x4479647d2ae43f92c876f0e,28,44),(0x939a247cf415722cbecd1b4,29,30),(0x4f87d6f0373c8dfdf594e74,29,31),(0x8f406db0182d549bcbafad40,29,36),(0xc85425b680e4816406b732,29,39),(0x444ac9705da4095e3bad08,29,41),(0xa618d597d5388224192a4e6,29,44),(0x9ae70465210103016a30cec,29,50),(0xef1a2e697343cd000d3c2e8,29,57),(0xa1b2c6998d6bd2fdacb2f7c,30,34),(0x2207445e2c30bdc8b676a786,30,46),(0x17a1c6ff815bd96ac3021c78,31,32),(0xcb38e6fb93da2249044b6e4,31,49),(0xed026a79273b9391e78adfc,32,32),(0x3c732afe2d87301e2399ccfe,32,46),(0x197a3b52dbf2395e8e3ceba8,32,51),(0x19c6104926f1b56ae8398ad2,33,54),(0xd42ace2486d889490067dbc,34,42),(0x2bf432e8c7c6fea9de64978,35,40),(0x8f05bb95e4a35f16804a0ce,36,38),(0x6154a3153c85d07a05c0,38,39),(0x504df993879d99032275d5f,38,46),(0x3a73bd8c949486104041c1,38,55),(0x7fd1d668c50d4625a5de471,39,43),(0x12e56b9e21986a6af0e052f,39,47),(0x184ffcd0baa922ac92a83f9,39,50),(0x27805542812aab5839d7901,39,54),(0x1cdb7f16989b3da2fc11910,39,55),(0x15bc4cfc9e196ebff465329,40,43),(0x7f540aeb5dbd7236cea02d3,40,47),(0x6040487ee58b286e6241ce,40,50),(0x33ad68073bedcf098b7fcc8,40,55),(0x4bc4f9c83b091da6616f8ba,41,46),(0x1ac62e58b6dd9728c0e4215,41,48),(0x3ea76612daf0983c069c91e,41,49),(0x1f0a91d59961c09154a723d,41,55),(0x20d14ad0b3997be1a815ee,41,57),(0xf7812bd482e8ddaf79e623,41,59),(0x3fa66edd47aeaaa38f59cda,42,49),(0x2ced569701c242abe345eaf,42,55),(0x18d89bde84be8eea7df3408,42,57),(0x11993eda5b5bad55f01b4149,44,59),(0x32c4dd82409e1a76e224041,54,56)]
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
theorem conclusion : AffineWireTree.Solves t16169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16169

namespace W113Vega13.C00.N16170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2ec9a3a6b8732e7048b4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5285817a3b29d9dfcc50,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502013b02]⟩,⟨2,0x131e37132943a453bdc06,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x13902013b020b04]⟩,⟨2,0x107e748a1f2b80dc47966,0x110201010001,[.raw 2 0x35fddfd 23 0x12f020f380531142e01271424041d0a18061402122313]⟩,⟨2,0x3af80618aa78c9fc8ee,0x110101010002,[.raw 2 0x35dddff 21 0x12f02053819311e2e0127081a021802160a123711]⟩,⟨2,0x57bb8384bcfc9342de9e,0x1001210101110,[.raw 2 0x1f77757 23 0xf380531142e01271424041d0a18061402122313012f02]⟩,⟨2,0x5d3c2f3b052b8647355a,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13a020132012f012e040308]⟩,⟨2,0x1a33606169bcab5ad896,0x1001010101112,[.raw 2 0x1f77757 21 0x53819311e2e0127081a021802160a123711012f02]⟩,⟨2,0x8dc68e85e333ecdbdd34,0x1101001210001,[.raw 2 0x177ddfd 8 0x134020b04013b02]⟩,⟨2,0x1f0d8a7babae16ac6be0,0x1110010001112,[.raw 2 0x15f7f57 14 0x13a0203040132012f012e020308]⟩,⟨2,0x5877db04b3418d8748c6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013302]⟩,⟨2,0x11390ec82bdbef075c84,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13402013b020b04]⟩,⟨2,0x8cbefde11717225f6718,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x446d8bece74d936a74f6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020132020304]⟩,⟨2,0x6a24965f14aaa7502f04,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x4d366c0022b2798f0fa,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,0x6c91ffba3461c5da15e2,0x1110010000121,[.raw 2 0x15f7fdd 10 0x13a02013b0139013306]⟩,⟨2,0x4b6fb7a1e1408e63a82,0x110110201110,[.raw 2 0x35d7f57 8 0x13b020b04013402]⟩,⟨2,0x4d21091cb7038c4e1e40,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16170.length) := [(0xe404f069583b912db8e8,13,31),(0x3eb039d9f894bf6f88f7c,13,46),(0x12e887f069f733476e7b8,13,49),(0xe25306dcf61b1eac5352,13,57),(0x644a2fc73a9b05ff2c76,13,58),(0x432dca03b3be9e865fc,14,56),(0x3c388fc4527639dc2920,14,58),(0x14a79a6e896259562f9d0,15,24),(0x4d64c7e61170f3591278,15,31),(0x6dae74f5079601f3640a,15,46),(0x553d72b5e46d75524400,15,49),(0xd2160e188e7f3eaa05a4,16,24),(0x3f4dc574ee0d8dad3c98,16,48),(0xc28bcf7918df1bc049a0,16,49),(0x74023a08870d0ba3504,17,24),(0x1efd81570f1302adab060,17,54),(0x1e3529d9c4b212901a99e,17,56),(0x54bae7545ba3d12581f4c,18,34),(0x8114bcd2adf77aeb9340,20,24),(0x5ef6834753ff482df44a,20,46),(0x247e0d2545497ad5f1dc,21,24),(0xca09947b74aa88937c96,21,55),(0x46e9f87ccaeedb89b12,22,54),(0x7ba1bbbc30a0e192584,23,24),(0xcbff92341ac005987c3c,23,55),(0x6d18285661eb68b45730,24,24),(0x8da94d9661ca81cbab4c,24,25),(0x2c76711766157abe30d6,24,39),(0x79d0d4ef17257814c58,24,40),(0x76d92e91ad8e35d150b6a,24,57),(0x2db0be3ba60d46959c88,26,56),(0x1446f145680ac74d18f38,28,47),(0xf57fba46355cde3588c4,28,54),(0x12adcc79d8bea2fca4f28,29,36),(0x1c8d316b3eed88559cae,29,39),(0x2a1d07f86883cc66d96,29,40),(0x4a07080e837fdc24b16,29,42),(0xc02d698f534582654080,29,43),(0xc971ca221dcf9ae852ec,29,54),(0x47116ef8696f573fb4ee,29,56),(0x4616c053af05381a61ae,29,57),(0x6da03b5e4642b7af446,31,38),(0x6c97a75a2a3560847cca,31,59),(0x72629135ef7955d97e5c,32,44),(0x12115f00c45967881f6ae,32,45),(0x121087cafe8310e7cbaae,32,46),(0x233750493487c366b62e0,32,51),(0xd23a7aee75bc2a5867f4,33,56),(0x1fa9ef9864baf4421b06,34,39),(0x4e856b392a63e76224fe,34,40),(0x2bb19a0fe6d816dc3b40,34,42),(0x1835848bbb3aa3b7f399,38,44),(0x21ef10220f11bf04b4fb,38,46),(0x13dc5b96e3a0b39dbb69,38,47),(0x463c38bed3bfb247d41,38,58),(0x2b2533d826d2ee5c867,39,39),(0x1bdb589f8458410b6c2b,39,46),(0xe6b17b218c91253ada4,39,54),(0x53e5e3fa032f172eda7c,39,59),(0xc02062d57353655b9f,40,40),(0x1f1c4410645b92d14f0c,40,43),(0x32f6177a557a5fd92ee,40,46),(0x372801cc2fd8cd1adf21,40,47),(0x3da3e1a6f572523b0ee7,40,55),(0x1a25ba4e10305e0ced29,41,46),(0x27c8c9feec4f3420690c,41,47),(0x214972bd477a54b885fc,41,49),(0x5e250a461663c8369b36,41,57),(0x467929cfeb6e41546111d,46,59),(0x12b78b6a2f09f6b3369dc,53,56),(0x108edd35d56b29eaef8ce,53,58),(0x646e6460f56c7fe2e5dd8,54,57),(0x727af49700f6ea5ea7c1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16170

namespace W113Vega13.C00.N16172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb8341ea576ec56a4f82884,0x111012000011,[.raw 2 0x3577ff5 23 0x13b020f3a053814322831192c02200217041102102313]⟩,⟨2,0x398b380d6d73c7c4a422a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3b8032086c1a4321dd3700,0x110201010001,[.raw 2 0x35fddfd 23 0x12f020f380531142e01271424041d0a18061402122313]⟩,⟨2,0xb785d17c99e8a2066af0ac,0x110101010002,[.raw 2 0x35dddff 21 0x12f02053819311e2e0127081a021802160a123711]⟩,⟨2,0x9b2471dcdaf78fe52c9bbe,0x1000102111100,[.raw 2 0x1fdf55f 23 0xf3a053814322831192c02200217041102102313013b02]⟩,⟨2,0x278bf79442f44458d8a1f86,0x1001001020011,[.raw 2 0x1f7dff5 21 0x13902053b05360531052f0a220420041802100a11]⟩,⟨2,0x5f70f88910cd2b25492f5c,0x1110012000111,[.raw 2 0x15f7fd5 25 0x538053405310a2d052c052b0a240210020f060e1915013a02]⟩,⟨2,0x1b06fc00dbee0314641d38,0x1001102111000,[.raw 2 0x1f5f57f 32 0x1af3a19394b380196326431192f0328022732220a1814141e1102c519012d02]⟩,⟨2,0x11ca5b1f8a7cf49ac589532,0x1110010002111,[.raw 2 0x15f7fd5 8 0x131020b04013a02]⟩,⟨2,0xed6a7d7e43b664ad858bc,0x102101111000,[.raw 2 0x37dd57f 6 0x13302013002]⟩,⟨2,0x167d0a6f5c5132be503376,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x554a93407c25434aa8814c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x7e1b267d52dc7615cc879a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16172.length) := [(0x1abc928180b94e67360a6c,13,31),(0x14164fd209d4b20e5142cc,13,36),(0x4a412504aa5ac320251596,13,46),(0x8261176a429f13ddb7bf8c,15,18),(0x575cd6c7e7c125eff19540e,15,49),(0x94361107aefbaefbdc6008,16,17),(0xb35a5229bda2de290f1544,16,18),(0x32b3720612ed9f5aaa246a,16,42),(0x18d518faa613fbc3c2d13b6,16,52),(0x195c2baa311cc90fdfc8e00,17,34),(0x463e96a6049987d704dc56,17,44),(0x29a3be6373ee04fd665f758,17,56),(0x52028b51450a0e6e3dbc7fc,18,34),(0xecbf28d71547eeabf01420,19,24),(0x3c3857cc6ef72c0ce896288,19,57),(0xd4324c792a141713f3f54,20,24),(0xb135ce474c9432e582294,20,31),(0x40c109afd9f48b3e3b7efc,20,45),(0xe1e11576fabbbda622bcc,21,24),(0x1a1d028e731d7176adeb3b4,21,46),(0x1fc17533300289ca327200,22,44),(0x2fe1baf3a8b4dd871187f8,24,24),(0x111b8759d8ead49bc68e8c,24,25),(0x503cf2d222bec342718678,24,38),(0xe0b597ba8724198c85f06,24,39),(0x2d3927190119a61357bfc,24,40),(0xa0e1d9291aaa92c2d5e1a,24,41),(0x714dfaa302941e36746948,25,29),(0x16874cbb3b10c2f7984053a,25,46),(0x42afef2ae5ac1115da30846,26,49),(0x1f3fabad8c21e09d487da38,26,56),(0x176c8ecb71e6ae6768280d2,26,57),(0xacf0c58d38f8736a0ab72,27,57),(0x71511ff00976bad52aecba,27,58),(0x11fa05852cb3a525c041fa8,28,44),(0x1626148cef1e4a8a84324d0,29,31),(0x40785fe64258afa08784,29,39),(0x25a5cafbc16f90b3699e3a,29,42),(0x2588d7499db9929c6b7a10,29,44),(0xa8cf7baf67ad469daa7322,29,46),(0x5ab17ece8e21fe70fecde2,29,54),(0x253c470aa15f920d6065c26,29,56),(0x16ac3cccac9f1a95a9696f6,30,49),(0xa3648e798d140f0169075a,30,59),(0x98d5629f0f0808d2893c3c,31,32),(0x8592901a00e891558e0e8,31,35),(0x15c5932c73c95e38ac986aa,31,43),(0xb53e9cd212a082f9a1931a,31,49),(0x3186d970fd41f7a8f4b19a,31,59),(0x7a689636af9e512e63d3a0,32,32),(0x389c0dbbce4d6b35d35c8,32,38),(0x20609e7780e55ac226b5c6,32,39),(0x1bae8dcd7cba0bbfee9ac0,32,40),(0x2604c14e4694b0dbc6095e8,32,44),(0x11e2f7be8afe5a72dcd865c,33,46),(0xa92c160716a60d413b1d5e,34,40),(0x6c7d62c1a3dfe5ee184ad2,34,42),(0xfb39b6053a6722a1fb04e,35,39),(0x2a99ca60c1cf554e0a12b,38,39),(0xc422e4bd7c06d4296cf723,38,46),(0xbaf24e254662cdb3267b2c,38,47),(0x27b63bf1b2f21ff6ba372e,38,58),(0xfdd3df5f8e5b4aeec5ba,39,39),(0x8a0635fe7bded4839549e,39,46),(0x51833a0a590698ec78efd,39,54),(0x68982acbdd7d7ee0021c85,39,57),(0x22b55669b97873dad0cd8a,39,58),(0x598857e8f3e21b364bfa06,40,47),(0x14b300e965defac5fae699,40,49),(0x5c7eba17a2ab1fa6ffb336,40,55),(0x258648e11920fe39fe38ea,40,58),(0x24f761389a99d1ffde7405,40,59),(0x390cc0055c485c237256bc,41,46),(0x4e275bb0b1484c42b06332,41,47),(0x311b7f5bf554b707a9931a,41,49),(0x811a4bbdc4a5e17cfc57f7,42,49),(0x4b53c2abdd096f828da0c8,42,54),(0x3e14be729f31f569670b147,43,55),(0xc327fa5405ad06e27e8ca6,54,58)]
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
theorem conclusion : AffineWireTree.Solves t16172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16172

namespace W113Vega13.C00.N16173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2f8a9022071530337154c6,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013b020b04]⟩,⟨2,0x63fbe957fc92ec4b415f42,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13b0201330130012d06]⟩,⟨2,0x29c776f0c9837f399dff04,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013b02]⟩,⟨2,0xe7e3c3f768c289c77d696,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13b020136020a04]⟩,⟨2,0x870e7e2036bded022a612,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1e2e27c293a8930f4093da,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x8042061c91cf66d927ac,0x2100100111100,[.raw 2 0x37df55f 8 0x13b020b04012b02]⟩,⟨2,0x2a4264e62dec35b7935a44,0x110201010001,[.raw 2 0x35fddfd 23 0x12f020f380531142e01271424041d0a18061402122313]⟩,⟨2,0x1599fde8fe06eb28e7f672,0x110101010002,[.raw 2 0x35dddff 21 0x12f02053819311e2e0127081a021802160a123711]⟩,⟨2,0xeb2c43aae02e5fc37cea6,0x1001102111000,[.raw 2 0x1f5f57f 31 0x2933b02de3a02de394b384b320e280b271e201e173c141e1106d217012d02]⟩,⟨2,0x1b07c21cae82841b1bf9be,0x1110010002111,[.raw 2 0x15f7fd5 8 0x131020b04013a02]⟩,⟨2,0x37a20e64983b784937a82,0x1100100111200,[.raw 2 0x17df57f 12 0x13b020b04013a0130012d06]⟩,⟨2,0x4a9610f7fd686626a2ae,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x2eb2f68a057b6c0d9c3568,0x1110010001112,[.raw 2 0x15f7f57 31 0x131020b04643b01c83a19394b3401c82f01c82e042a01281e1d1e1702f715]⟩,⟨2,0x2dcf86fac1ea184d654dbc,0x101011020011,[.raw 2 0x3775ff5 8 0x13602013b020a04]⟩,⟨2,0x2d8e9faa0d2f858751ae38,0x1001010101112,[.raw 2 0x1f77757 21 0x53819311e2e0127081a021802160a123711012f02]⟩,⟨2,0x93d88d631d5535600ab1c,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xd49e85652decff87d60ec,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16173.length) := [(0xbf9b2f6e4ff1227322c6ec,13,43),(0x21de116a9e4103328c88d2,13,56),(0x1b9b112b2079ed70661eea,14,39),(0x4adeb272cbc5fa2037cfee,14,56),(0x2d93cc21bc717f08b42a62,15,46),(0xe592dfb13b31493f9ed7a8,15,56),(0x43b5e81178acbe19ba1c0c,16,16),(0x3e48bf1121fd7e839cf1f8,16,24),(0x9990145c0ebf7f1a81478,16,26),(0x94a5495a271711dde4358,16,31),(0x1a1e8e50429b77fb8cbd98,16,55),(0xd7fa78c9317c62055ee1a4,17,56),(0x194f1a73b157aa9c44561f0,18,35),(0xc6e552c515f6bde9ac968,18,45),(0x76e7c5dd0bbeb01edd3912,20,54),(0x22093be14758a74d9a748c,20,55),(0x3719d5240818ceb401bdda,20,56),(0xf5e5d78465bbc57db90874,21,49),(0x6a45479e8e2dab80d0ab60,22,46),(0x6a6153b9a0dbae305c2928,24,24),(0x3c7287b608b6c54c524988,24,50),(0x345827561d69e2e6a90650,24,58),(0x2e52f0484367014091c5c6,24,59),(0x1a158c4d30bd21ffa0da30,25,29),(0x610de4ed472e9abeafe5b4,25,57),(0x5cb033ae4a0997e993e63a,26,56),(0x45e996e8cbc4474543fd7a,27,46),(0xf4f64f6086825b3412de8,29,30),(0x2bc6a5034f8022f2a498e44,29,36),(0xae70b0090e264cafcfd1e,29,39),(0x6fa12d018556f298de728,29,40),(0x6d826eaf5937d8a177a86c,29,45),(0x4af50c82a9b1cc06510c00,29,46),(0x13836cca023ebc674e2f26c,29,47),(0x170597e38acb2b8c4686ba,29,54),(0x90d65c9f6e1454be65fede,29,56),(0x339d39d8eea151a20d70c,30,34),(0x317117a7c8c378c916a4,30,40),(0x12d72f799396c568475c4d6,30,49),(0xc9ce463455acc3e21ffca,30,58),(0x49cb5cd4912573ebd7c470,31,34),(0xec1e2f751ba1630115ee2,32,39),(0xb9ebf7e33e28b3d9252072,33,46),(0x63d7de619cdff9215652da,34,38),(0x1f3b868a3e27b7bed54d68,34,41),(0xac15d4779e3868aa23eb8,35,40),(0x1c19db02176be2ac3d6baa,35,42),(0x1de998eeca53020b46d200,36,38),(0x10873e0e65bfd7c9c829ae,36,41),(0x14427b20b9e429c55227d,38,39),(0x111891f17e9e9f232dbef0,38,43),(0x110a5b27aebc3a0dc41bb1,38,46),(0x23b92b2ffefafbb1131e0e,38,47),(0xd05f2662b6fd7fac1010a,38,49),(0x396788b573e69647c5857,38,56),(0x26e48a63563c2ae6424257,38,58),(0x1cbf3cbcb01aaf9965bb4b,39,46),(0xfd52e1d959764caec7f8e,39,47),(0x33add1ccf60282e8a3609,39,48),(0x11d83528f49e64e7ec6a4,39,55),(0x389d1740a7e0b26c08d0c,39,57),(0x2b19022b1b81c41d3d9795,39,58),(0x2710e5ed91a4a352fba3b,40,43),(0x9561632abe4f88c1ebb68,40,45),(0x1484814771d838ce3e5e47,40,47),(0x24701b7dc163661835d0dd,40,49),(0x713331ba66c0889f7680b,40,55),(0xb7eb51be09c6712b19b9d,40,58),(0x288df0ad6f996df28c25ae,41,46),(0xb984f97535fba689a1c7,41,47),(0x5b1f5bbc99f6cdf22156e,41,54),(0x1cd0b7e2a1831756bb4a3a,41,58),(0xf698c792c8c1a449c28f,42,47),(0x48b659cdc95f510a17ac82,53,57)]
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
theorem conclusion : AffineWireTree.Solves t16173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16173

namespace W113Vega13.C00.N16174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11a768a74d935fc6ce0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x12e34b5ec89daa95ec0,0x110201010001,[.raw 2 0x35fddfd 23 0x12f020f380531142e01271424041d0a18061402122313]⟩,⟨2,0x58caca87a8622d6980,0x110101010002,[.raw 2 0x35dddff 21 0x12f02053819311e2e0127081a021802160a123711]⟩,⟨2,0x861615e67c1483e924,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013902]⟩,⟨2,0x9f3da9e8023ce3f9e0,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201390132013106]⟩,⟨2,0x3d4a2b230add5511e0,0x100102111100,[.raw 2 0x37df55f 10 0x1330131012c06012b02]⟩,⟨2,0x7b75b0ae34a7d92b68,0x1110010001112,[.raw 2 0x15f7f57 16 0x131020b04013301320131012f012e0a]⟩,⟨2,0x7217a08348244942b8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,0x9dbd53677d2584fe9c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x5d1403669c087c6044,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1360132013106013902]⟩,⟨2,0x31657efce0dadea4f8,0x110110201110,[.raw 2 0x35d7f57 17 0x5390537052e0220021d06100f0d013402]⟩,⟨2,0x13c3bdf13bf4ad6290,0x1001210101110,[.raw 2 0x1f77757 23 0xf380531142e01271424041d0a18061402122313012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16174.length) := [(0x12a80408095e1d7b98,1,39),(0xc4262143f96a9845dc,1,46),(0x88a58f361736552e464,4,46),(0x674cc96c8feea068c28,13,46),(0x56b4ad52c4b3da65e4c,13,47),(0x46b0f38a4599c02bf02,13,56),(0x5a8b7d7316974e9768,15,49),(0xa27b11d5f9d1fcbeb8,16,24),(0x23c93fa1be70b604cc,16,39),(0xd72c8df80f92b1bdb4,16,46),(0x1b5251c1ae4ef84fddc,16,49),(0xeaadddda6f08251354,17,44),(0x758b4442f6f1dcdb68,17,54),(0x5eae27517571743dfc,17,56),(0x2bfafd7b5e5fe69134,18,49),(0x180c0d06de99c5b21e0,18,54),(0x76e088419656484a7e,18,56),(0x1c5b75b430db4f021f8,22,56),(0x116baee179c9b82f130,24,24),(0x31bd0250a4f6cab0f58,24,29),(0x1bed44606668204e150,24,34),(0x2a60b75100b38d27cc0,24,36),(0x716f154f58d6b90f608,24,43),(0x6a1d37a5ae08e0d436,24,48),(0xc28300bedf8f1abe1a,24,49),(0x55635b03ff222d5b492,24,53),(0x247b7eaa8c43257f93c,24,54),(0x5437e6a4abef1dbdd0,26,56),(0x35f102463b2ebbcf6e0,27,49),(0xb5844cd978e71a56a8,29,39),(0x182b379065fc0c48304,29,43),(0x167ab2749d144d5ab5c,29,45),(0xba63eb2eee014c05f40,29,46),(0xeb70bef587693410348,29,47),(0x1bf0dc891639a939484,29,49),(0x862989e8686c5ff717a,29,56),(0xe2162f62ddf4a571cc,29,57),(0x7a27473f337f19a7000,31,35),(0x1e54d470762df1df870,31,44),(0x1ffed2ba3952184645c,31,49),(0x142cc9db7dce4f298c,32,44),(0x2bd5878de55847a708,32,45),(0x196e975df8857fa7e70,34,36),(0x2cd96a1d1e76b769e8,34,39),(0x7e75dc37253c9aae6c,34,40),(0x3db818a570cc15856c8,34,43),(0x248ba70ba0dbc32d79c,34,46),(0x13ba1c2af890a376d2fc,34,47),(0x10756c0f83560e7d6354,35,46),(0x28ba127cb94219b2e4,36,40),(0x18aa9869ee5a86c6298,36,48),(0x234da36955dce1ae6a,38,55),(0x19ac02d7a0f47c7c72,39,44),(0x6a1fe03e08038f904,39,50),(0x835d0f860a31f977d2,39,54),(0x6c7444d8464a547e8,40,43),(0xb05230a4b643d116,40,47),(0xcdb202061d1cb12c13c,43,43),(0x423f2f5fa450f8a9d69,43,56),(0x32b90e971ba141d306,44,44),(0x1a1bc471b1f80d34b3e,46,49),(0x4f49676e0cebaaac8d0,46,50),(0x86b08198b99e61b5ea4,47,47),(0x9ebd5284592880e7e16,47,55),(0x419c834f01ace299bd8,48,49),(0x5d51937f3ae7d97c656,48,54),(0x18cd0242f1e8b2e3956,49,53),(0x262577ee48a4cab99ba,49,54),(0x7a31909bb780ed082c0,49,57),(0x18df49b1c31f1dc77a2,50,53),(0xbb3a9413cb1804a7aa,50,57),(0x98b759d6e15a86e946,51,54),(0x2f545c979d029818f1a,51,55),(0xb3c0879ff391945c34,52,54),(0xf773ee691af8dc238d,52,56),(0x63995007b97ca300c7f,53,56),(0x1ba538ac060f587a2ca,55,55),(0xabcb21605aa03ebb44,55,56),(0x4f7897407482df7cf8a,55,57),(0xfc6fb9b7fd1cbff435,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16174

namespace W113Vega13.C00.N16178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17b1b687096c1d570d5760e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18c22064b5dce2d0a51b42c,0x111012000011,[.raw 2 0x3577ff5 12 0x13b0201320131012c020308]⟩,⟨2,0x1fc2c2e75b0cc3da48767de,0x1102001010011,[.raw 2 0x17fddf5 8 0x135020138020304]⟩,⟨2,0x41a4fec756a44c7f9cbc10,0x1001010101112,[.raw 2 0x1f77757 30 0x5390f3505347331782e04270a230a22201a06182812320301dc19012f02]⟩,⟨2,0x103219fbfab9bdec92b740,0x1001210101110,[.raw 2 0x1f77757 27 0x1e390f350531142e0127021f061d0c180814041250034117012f02]⟩,⟨2,0xef4ecb448fe40250197c1e,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b040132012f012e020308]⟩,⟨2,0x26a2db9947bb9a75f86eec,0x110101011002,[.raw 2 0x35ddd7f 27 0x12f0203040a390535053405310f2e0a22021802160212040e1e15]⟩,⟨2,0x7e9089eac5c81065fea9c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xeeaf44720a93eb813f036c,0x110201010001,[.raw 2 0x35fddfd 27 0x12f021e390f350531142e0127021f061d0c180814041250034117]⟩,⟨2,0x320871a772be97bab5012c,0x1001010100112,[.raw 2 0x1f777d7 27 0xa390535053405310f2e0a22021802160212040e1e15012f020304]⟩,⟨2,0x9caf0666adc2b32924f2e2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x7e83628dcb925aec794f4a,0x1010010001211,[.raw 2 0x1df7f75 19 0x13102053a0a380536052e0f2c021d08111e0f]⟩,⟨2,0x581ae86d6053f72681c758,0x1010010001121,[.raw 2 0x1df7f5d 10 0x13102013a0139013306]⟩,⟨2,0x12de81ba3a190f852d98b6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16178.length) := [(0x46efb0389bf83c403e6ea28,13,46),(0xfced190242c0cf9629bb10,13,49),(0xd9dd21eb1710a8d3ef5aca,13,55),(0x2692698b7e6e47fb2dbfd8c,14,34),(0x2e3a23ca915989d7d3fa32c,14,57),(0x1ee72a2aa5050eefd2895a,15,46),(0x34bc1c9e99b06c4f4c7046a,15,49),(0x110c5e820f048c757142d04,16,44),(0x4268800012fdba658e3572,16,45),(0x24186a86c5dc99b93e18b9e,16,46),(0x707c6b7522af92109edb52,16,52),(0x239c2e1de6dd178aed1748,16,57),(0xd24b22b26122f100effbb0,17,51),(0x1362e6ee24ad098c894b708,18,34),(0x8e1cb96b7f07020050f48,18,35),(0xe68e876dca7b1bf9a638ce,18,53),(0xcce24de2b20d42e4af5fde,18,57),(0x2913e1f6927f216fa121d50,20,49),(0x956ddbdaae898676a3f090,20,55),(0x37a19e42dd28e74c06a4408,20,57),(0x99b46788d94fef2fcbbdfe,22,49),(0x1aaf781e6e967d43848ff7a,22,55),(0x19ff906f0ee1a397c03dd7e,22,57),(0x3d10f496144fd70eaa5934,24,24),(0x2e68fbda8e4a07d251836c8,24,50),(0x774c0ddcffe4995c31e57e,24,53),(0xc3c017b33ec585f385f166,24,55),(0x1845e03f2f6e31649901280,24,57),(0x2857d639f05b5c8133153dc,25,46),(0x1efd4fc1536f3d019d9a486,27,55),(0x15d33fd118a36d3de1d4836,27,57),(0xe8151ace97fed39d26c20,29,31),(0x32442440e3ddb11a6b4d62,29,40),(0x5196dcd44efd73df2aa135c,29,44),(0xe819459d25bcce3a10f43a,29,45),(0x1343a89cee39b8f911253e6,29,47),(0xda69bd75db78af435ed94a,29,52),(0x49d90c1d5897588254776bc,29,57),(0x13dd784c0190a58c46b140,31,39),(0x45f32adffd217a7bff7ccc4,31,49),(0x711eb91486122b9569925d4,31,58),(0x1ac6aa724d2d0c546dfae10,32,32),(0xfd763abbe7d973d0695530,32,45),(0x5daffcaa5f1b53cf30db2d6,32,46),(0x34cdc6cf9d8da18d5482e,32,59),(0xeec6befc07c350a9b85a20,34,40),(0x574f0eae579f9d36c9f51c,34,42),(0x36fd092de8091ec56e900f2,34,44),(0x4620a78d914b94fa6663a6,35,40),(0x4c005f842db9ab8caaa402,35,42),(0x4ec18c58e2ae978c68286,36,39),(0x60467e3a8b20b32b7bed16,38,49),(0x50c7b07aa853172a18a4e,38,55),(0x62203418e506b5d6d7a8,39,39),(0x486b0d4714d0b6a011a2f8,39,47),(0x46a968e7fb378ead9e0ec1,39,50),(0x8b8cd9f3a2011967761c6d,39,51),(0x2b7d8aa6f89d4f724a4ea8,39,55),(0x7184ce949fb8c33acb764,39,56),(0xc29a96006875bda3d5676c,40,47),(0x666c4707f5d6cf5ae38d49,40,49),(0x49e227a89d91b30399b83a,40,50),(0xd10b8b005f3069c94ab697,40,55),(0x4129877defd3b9310a1356,40,57),(0x47fee229162631a25b10,40,58),(0x392650ba0692930288e9b3,41,47),(0xf7f5d4928630b9e3e97b0,41,49),(0x2ab88ecb6960e9c494d085,41,59),(0x71e5e0c78ea3df47a73277,42,49),(0x2e176993588e6924db5eeb,42,57),(0x119370ca4d6b6ed298d244d,43,55),(0x843f6b22908389b18e6edaf,43,56),(0x194d77fff2eb0ea43c48773,44,58),(0x38ac22d2b3600cf1f2ac2ea,46,50),(0x76cbf5b3b5c975d9ba7dc10,48,55),(0x94050ff36331d951e46a964,53,53),(0x4bd1120bd77a3fed941016e,55,56),(0x2b8ede8b5f27461f89aafcf,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16178

namespace W113Vega13.C00.N16179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x208cd8a6eb3f18594461b22,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013b020b04]⟩,⟨2,0x3e4fb3a5ff62a4d34141cb4,0x1000100121100,[.raw 2 0x1fdf75f 35 0x13b0202de3a7d3801c83701963619314b2e642d01290428281e1e1d500f6e0d05ee1b]⟩,⟨2,0x60398413c350b66078bd3e2,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13b02053a05380536052e0220021f060e0a031411]⟩,⟨2,0x23e80e6180c3efd461bfbea,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013b02]⟩,⟨2,0xd9f82de40fe6a33e911740,0x111011020011,[.raw 2 0x3575ff5 35 0x2de3a7d3801c83701963619314b2e642d01290428281e1e1d500f6e0d05ee1b013b02]⟩,⟨2,0x79281e854cf93a3b2494c1c,0x1102001010011,[.raw 2 0x17fddf5 8 0x135020138020304]⟩,⟨2,0x133aa6f7cd93a1adbe3f420,0x111001020011,[.raw 2 0x357dff5 8 0x13a02013b020704]⟩,⟨2,0x4b733e6a8822968a5ba9810,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b040132012f012e020308]⟩,⟨2,0x3f9a18b1e04e01a8c7b42c8,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02053b0f39053705350a310f2e0127061d08180214041202101e03281b]⟩,⟨2,0x18e8dabcb61df039fc5e716,0x1001010121110,[.raw 2 0x1f77757 31 0x373b413a0f391437233605352831052e022746230a221c180610501b012f02]⟩,⟨2,0x3d8b62b24cc3d8ac5af77c4,0x1001010101112,[.raw 2 0x1f77757 30 0x53b05370a355531552e03270a230a22161a04181e120a03019b19012f02]⟩,⟨2,0x18b7d492066673c985f29de,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,0x629f3f9af0e95bee1fddb6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x1ab90598f5c8d29e5ce13b8,0x1101110002,[.raw 2 0x3f5d5ff 14 0x132012f012e0203080131020b04]⟩,⟨2,0x623756ccdfd19f35fc560a,0x1001010100112,[.raw 2 0x1f777d7 27 0xa390535053405310f2e0a22021802160212040e1e15012f020304]⟩,⟨2,0x90f1d4eeeefd940015820a,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x412b45456c757e9824ea2e,0x1010010001121,[.raw 2 0x1df7f5d 10 0x13102013a0139013306]⟩,⟨2,0x1f119e299b3c72325590e24,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x2596092759498e905f9364,0x101011020011,[.raw 2 0x3775ff5 8 0x13602013b020a04]⟩,⟨2,0x17b3d619a21d5ba975de568,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b012d012b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16179.length) := [(0xbb054cc0bcf1945538ca136,3,38),(0x2cf6445bb673d96242237c,14,39),(0xd43b4ff5e050001e65ac9b8,15,35),(0x85e16cb00290ec1accef3b8,15,49),(0x37451c3541bb68964afffdc,16,18),(0x15e485acfa7d77a506057e0,16,31),(0x623302b6bab35ff6a5cf270,16,45),(0xc3b80750df66528a2c4088,16,46),(0x8ff7518e9d74fb0bb634a80,17,35),(0x555b96ce44b4e9d79b9e8b0,17,57),(0x76bf5901cbe81ebab9a7ecc,18,34),(0xca0f521f333d167f916ba34,18,35),(0x51f7297cb8f51eff638c59a,18,54),(0xff798652781ee0d40e7bc94,20,35),(0xb27c103d357689fd7ee898,20,46),(0xe3043812e1d1255ab625c94,20,55),(0x94bd4cb21e86aaf5813dc94,20,57),(0x72adca64d9fd7401f9fde80,21,55),(0x12886e49ca7649ea33380900,22,49),(0x7aca7ef23f520a606b6e4d8,22,55),(0x234f5103e871e24b28a2e5a,22,57),(0x108b6f3269dc4c884748b490,24,35),(0x15be89fc7d34cf7a05264584,24,57),(0x117a06d353164f3efa7e468e,24,59),(0x4bba431737459267f3f3866,26,57),(0x95932e8a8740d382cf1e56c,27,55),(0x935ccecb4d3304eb5be726a,27,57),(0x3226f18e7dc9cebc94c0e14,29,35),(0x1a1b8a1d2c29e6e8c186412,29,39),(0x46af3584fcdcc3ea717088,29,40),(0xc318c46934bd80799506a32,29,46),(0x28b4afcf1dd53146c9520bda,29,47),(0x33c6b48ee2ee0dcced511f4,29,55),(0x15a41e43cebf6c684f161322,29,57),(0x85c3535ae915a884eca018,30,31),(0xd4286f697a88ce59fd9606a,30,47),(0x6dec8f4e6ea87368e40a3ce,30,49),(0x3d8084ccfaef5dad1cd996,30,56),(0x6b826e474d8767849e8f96e,31,49),(0xc5ba31e84aec60b70177ee,32,39),(0xb6451ef1a86be993396f168,32,46),(0x21b84a0cff23810db764c64,32,56),(0x43a10e5ea5070817c5a8e8e,33,46),(0x31cee4fade966663c365c9c,34,40),(0x3b9de64a6c77a1aa36f562,35,40),(0x4b547db8839612c6e4fc834,35,42),(0x81e48382f181c05ef6f7a3,38,49),(0x20812032c065ab63954ecf,38,55),(0x170f9a067caf87bdc5de20d,38,57),(0x15ccd00b191bcc2930871f,39,39),(0x672614e3c45f35167d3c2e,39,43),(0x29bcf166b4a875f4f5a3786,39,46),(0xbfbd1c1223a6f300c5ad7d,39,47),(0x576edfcf86783db1a34770,39,52),(0x3b078499896cb91367a589,39,56),(0x59323309ecccd966bbf84d,40,43),(0x2fccfeea1b71f445658e4fb,40,47),(0x18d1fc0f138d5d1dea8c798,40,50),(0x30e08071d60778aed548197,40,55),(0x10560f169b1bab34f7ab201,40,56),(0x1557b2660405db381223244,40,58),(0x141dfcfa13460c799878d89,40,59),(0x2025f19892486dd60c68d2b,41,46),(0x1e42b16a462b1f1a7e11265,42,49),(0x1b2eb6c50ae7747c328e5,42,57),(0x76d4e2f028b6d321840f2b3,43,43),(0x194ece09a97c2d3e4111d4e4,43,56),(0x7d9e91b854b16f28994199a,47,56),(0x16d3d2bf44b077f495c29746,50,56),(0x197e477a96eb07d403f2d1f8,53,53),(0x159373a32e43b3561bb436,55,55),(0xe9be0b40d5a1f554ebc1957,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16179

namespace W113Vega13.C00.N16180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x530d1467ee9f7d93f1ac806,0x1001010101112,[.raw 2 0x1f77757 23 0x53a053505331e311e2e01270a1a02160a123c13012f02]⟩,⟨2,0x291c304d1cf4af73a35bbe,0x1011010000211,[.raw 2 0x1d77ff5 19 0x130020f3a05360a350533052e02210820140f]⟩,⟨2,0x189ae5a1687c87751bb2b61e,0x110201010001,[.raw 2 0x35fddfd 29 0x12f02283a05370f3505330a2e012702210a1d081a0218081402103219]⟩,⟨2,0x192cd11a0b1ec11dc812e4e8,0x1011012000011,[.raw 2 0x1d77ff5 19 0x12b020f3a05360a350533052e02210820140f]⟩,⟨2,0x5f01c0b4ecc3fdff5569b2a,0x1001010100112,[.raw 2 0x1f777d7 29 0x1e3a0f392d350f340f303c2e012a041a0c16060f731501330131012f06]⟩,⟨2,0x19e6bccd454c0e6fa3431fb0,0x1101001010012,[.raw 2 0x177ddf7 37 0x1350202ac3a018738373702de3101dc2f01f02e012864243c222020161e761c0a0f03e51b]⟩,⟨2,0x122dd88279c45a9b6ca016ea,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330131013006012c02]⟩,⟨2,0x177b3405d0e2b153854dd3d4,0x2000110101100,[.raw 2 0x3fd775f 8 0x13a020135020a04]⟩,⟨2,0x1923db6b006b0546b7b10ee4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1fa12a8c72c24e6dd10a3f4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x19ea86bfede81ffdc449130,0x1110010001112,[.raw 2 0x15f7f57 25 0x131020b040f3a05370a340532052f0a2e0220061d021c1413]⟩,⟨2,0x2291eb847983c0f81688e46,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x620980ae7873aef6a1cfbc,0x1010010001112,[.raw 2 0x1df7f57 27 0x131021938193532334b2f01af2e7d2c01290428281d461202de15]⟩,⟨2,0x8c064092df1e8bbac1094,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x202f7bf6abddba5e7fab5fc,0x10112101100,[.raw 2 0x3dd775f 32 0x7d3a233837371431282f232e642b01270a233e200c1e021d061c019b1b013502]⟩,⟨2,0x39d71c6ab782bcbb44ec9d0,0x1100210101100,[.raw 2 0x17f775f 23 0x13a020b0405370a320a31052f052e0220061d02140f11]⟩,⟨2,0x18aa821f3dfa71e1eac5d0c,0x100102110100,[.raw 2 0x37df5df 10 0x12c0201330131012b06]⟩,⟨2,0x40a372485ca6b305e1616c,0x100102111100,[.raw 2 0x37df55f 19 0xf3a05360a350533052e02210820140f012b02]⟩,⟨2,0x6a62747eb0a749942b45562,0x1011010200011,[.raw 2 0x1d77ff5 21 0x12b0222040f3a05360a350533052e02210820140f]⟩,⟨2,0x147649aa94ce50dbccc9ec,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0xac2f2095af39d5124a25ec0,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201330131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16180.length) := [(0x1e40c6a074434bca842d2ffe,13,45),(0xd914d766c2747c962cdb356,13,46),(0x1331ceb5dbfedf4e9516492,13,54),(0x7ba09c32fb73b437dadc7a,13,58),(0x15cb0e2778c102f9b56d108,14,16),(0x134259c7b1bd28bfefea11a0,14,49),(0x1abc0838daee97000c4bdfa0,14,55),(0x1aa0a0c3f98d219070b9aaf0,15,49),(0x78edd8734190303638e3238,16,45),(0x34ed78aba82cad862309ecc4,16,49),(0x5f14bc2a36bb87cf0dfa4c8,17,24),(0xa75262d6a9d51d1d2e57f88,17,53),(0x1d057fca373fcccfd47b7f38,17,57),(0xd5830f404623252c7b41a94,18,24),(0xbfc1e80eb7ab9e1c831b278,19,51),(0x21f5ce5bd2825dd4ad590fb2,20,46),(0x7d7f84c05e641573258b62,20,56),(0x53dc4f384365b8a56f54f460,20,58),(0x1135204e1c404307e458434c,21,46),(0x2067223d3009ee5f6e7cf024,22,46),(0x151d99cde6b70382c653b4e6,22,49),(0x2365a207c31efc855d61cf08,22,55),(0x15018c083a8e474577c4cc6,24,39),(0x215f27071a193db8266eb4c,24,50),(0x1755c0d1f27d17aea2c7c89c,24,52),(0x9a642c6e827400480ca1114,25,53),(0xfd38f5e0c9cc98d7716628,26,26),(0x4fae33093e1ac44f6f7ede0,26,35),(0x95814f817af45f47c5c2c72,26,54),(0x1646f0f34e3fa62014efbdbc,28,29),(0xfe4a99c874d9e609b05b0,28,32),(0x13baca41d8fba12e2294020,28,51),(0x34f08edcf8c22bca48f4ae4,29,31),(0x7c0ab3074a0a7d3b8d37b14,29,32),(0x527b8479f51ab4053f76668,29,39),(0x1604dc8f59240ab22788f58,29,40),(0x3d6755b614d5334d5fb954b8,29,47),(0x2287897486066492bc302144,29,50),(0x112dbed03c640564c30e3d1e,29,56),(0xc1914031ecaa522c41bd134,30,32),(0x12e577bb340395063ebbd550,31,32),(0x2247db9e3529adb1d7e03458,32,32),(0xfe981acf65d83ad5a945604,32,46),(0x5f718c6c7c46511e5b52e48,32,51),(0x47187d922948d0b1595140b6,33,46),(0x35e5eea56d1e62f36684d6c,33,54),(0x8ae3d5f8b8c1541a1bffc3a,34,38),(0xda76b7ece98b2fb7c466a0,34,40),(0x3f575e0942e9f2428b180de,34,42),(0xfe2fe9a7eeec520ff6d14fe,35,38),(0xa54fad1fc6b743379248efc,35,40),(0x5d2fa41fdc4f2f31e6b60d0,35,41),(0x705f07df89d7bb51ee09088,35,42),(0xe00db8e0ee6e28860e5234,38,53),(0x83231bf9a33b0a6c272873e,38,54),(0x4825a62293a22066c719621,38,55),(0x141f7321888311db8dbf4cc3,38,58),(0x3358be3e85904d639167f4,39,39),(0x104e273048e193ea942d850,39,50),(0x17f6bc3186e8fa9c548981c,39,55),(0x142c35def07b03a8cefe269,39,56),(0x166737f5d99c6a2235823f,40,40),(0x519b3c596f2e5ce7d6c7c14,40,47),(0xce62059761e86cdea2ace5d,40,49),(0x2f1899213716e804a6da3bc,40,55),(0x183aabb10950f52349b97b,40,56),(0x92a4c7848ce5fcd9a2f2a98,41,46),(0x6b79c4cdb5642a27ca8ed75,41,58),(0x702c500507609ef1b5865ac,42,49),(0x6d7367aab82d107f7b1e85,42,55)]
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
theorem conclusion : AffineWireTree.Solves t16180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16180

namespace W113Vega13.C00.N16182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x80f5acb3c977f9b9dc6128,0x1101001020011,[.raw 2 0x177dff5 21 0x135020a3a0537052e0a24022002180410020f0a11]⟩,⟨2,0x3eac8ef0814553000ddd7c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x483a0df718de444bbaab90,0x1102001010011,[.raw 2 0x17fddf5 10 0x1350201380133013106]⟩,⟨2,0x4834939ee19910c58eb11a,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a350f3305325031462e02270a23101a0418161202107817]⟩,⟨2,0x262106e0853b4aa805ec4a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x145b22e6d68cf72794b42a,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1c48b26581baab6637f3a0,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x2ffb58830db9159d84ae88,0x1110010001112,[.raw 2 0x15f7f57 27 0x131020b04143a0a331432052f1e2e28240221021c021704122d15]⟩,⟨2,0x2f5a6d1d1caf7b08d3df0c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x352af4a86c4322c4a161a,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16182.length) := [(0x4753c05b76838faaa74b4,3,40),(0x11064c8fa40f14caa4b11a0,11,32),(0x1abc84f24bbecceae27bde8,13,46),(0x8415e54ab8a9e1d4ea4fec,13,49),(0xcc953ca9cd22637d805cf0,14,16),(0x1012092a377a534cbbf2438,14,55),(0x5fbcb8345b018bea66eed8,16,18),(0x12127fc7667090d6f633ec8,16,31),(0x126376cd36ed0b503e9d5e,16,40),(0xa7860cc3bfb74f22aa0dfc,16,44),(0xe3067bd09b5da09effbd10,18,34),(0x1a26906d6f5f5a2a6d3bde,18,50),(0x1240ec4c446b5e555d2cffa,18,55),(0x60ed6b54d66a9884ab042a,20,46),(0x9d76ecb38458750faba57a,20,49),(0xadabe9eab0f21b5a45bee6,21,46),(0x20ee542680736caa16ae4c,21,58),(0x2bf9adcebedbfe794c3268,22,49),(0x16a299428bc2786f5f23bc,23,24),(0x2ad54c4f4ec9eecb501086,23,49),(0xa2a973ceb70f9c0f7c4132,23,58),(0x102bba760da5225a9b3e1c,24,24),(0x64bb0e8fe735c15e86c374,24,25),(0x1b0313f787959682c37d3d4,24,36),(0xddc971b6fc4e30f893b98,24,38),(0x3d716da7353df5fdeba24,24,39),(0x16b85f0fb2e4b9cfec51e,24,40),(0x142ac597f4019201e09f4,24,42),(0x6974985506c7747dcd52e,24,45),(0x12dbe7db9a62ef241df6132,24,49),(0x69268992feb9e359349ca6,25,46),(0x501552e92a99c582872dfc,27,36),(0x4b2e5c6062e747bbbb6fce,27,54),(0xef2dd828706d44b8daaefa,27,58),(0x109cc1e316ac4a168758b54,29,36),(0x53658708b91908178c214,29,39),(0x1ac17c9c8f0223c8d405a4,29,44),(0x367a94a246982ca0d9e5c0,29,45),(0x6fe08fefc014678b365bf4,29,52),(0x662e31d36c7ff236f007e,29,53),(0x993b526e03a3bd4c267d66,30,57),(0x14f5cb5dae37f3d579d8b74,31,44),(0xafd4c0cc6ca67ced5ae314,31,49),(0xa7984691309a0fda2d08bc,31,54),(0x648ade150bf54b15fb97e6,31,55),(0x1e11e51a92ffebd9e363734,31,58),(0x26c32004fcf89f8522adac,32,44),(0x625043fe3b36c83c045f4a,32,46),(0x310d382e496e91d3b52d2e,32,57),(0x380e66ff3736b0d831e2e8,33,46),(0x42171178f2fe386a84b6ac,34,39),(0x3da83c33bd7140a20b5830,34,40),(0x181fd60f7f8a2226f1cecd2,34,52),(0x4444f5f48b4ee757cef874,35,57),(0x220693fc2e2b40b3124ca,36,38),(0x3e2b5bd06d5f794415d766,36,39),(0x3cf26c8adfcd2125beb49a,36,40),(0x2afaf75c3640c2e1582174,36,41),(0x3594167a5456ad1e7e48e0,36,42),(0x4b82ace206abdb32c3e89,38,49),(0x2718f34008e1b101eb0adb,38,58),(0x1b24f3a2a9d6a7ef35366,39,39),(0xfe633170e470630c731e5,39,46),(0xd6a9fc303d413ab709600,39,50),(0x26954b480b49fea45256b,39,51),(0x26b633edd0a78f96951b5d,39,55),(0x1b162b8bfa9f9720f1f542,39,58),(0x40146df28a300f628b601,40,49),(0x1f2d4bae4253867adaf980,40,55),(0x35a2dc2f1293335142e83f,40,58),(0xab76cb4f7ec352f9c0ee7,41,53),(0x382257f49ceebd7b22d2e,41,58),(0x665df9c913406b5ddfe73,42,58),(0x25b8d61dee4e7b4499f759,43,48),(0x13eb51191db68fa5d38d10d,43,53),(0x1baa8459fc58a5adf50d894,44,51),(0x5ce73952a2b3234b8bbf20,44,54),(0x1500dfdc81fada10c60da2f,44,56),(0x13095c6b04cba4db890d323,44,57),(0x7f23bdfc5a3a2dcb8570bf,47,54),(0x151e3ffad9649c248abe874,47,55),(0x18e6314347241472d1c2d44,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16182

namespace W113Vega13.C00.N16186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa311b1bcb9212904b53eea78b88,0x110101010002,[.raw 2 0x35dddff 28 0x12f02053a0a350a3455315a2e03270a22181a04181c12280301a517]⟩,⟨2,0xad4ab0005571b0786fd5bc52d78,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x21fe3e9d1fab174ac8d00409b1a,0x1001010101112,[.raw 2 0x1f77757 28 0x53a0a350a3455315a2e03270a22181a04181c12280301a517012f02]⟩,⟨2,0x1608a9fd4d4a3aa3bf161b0619e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x4b7624d7778d2cbf69f36e6c196,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b0401390132012e022408]⟩,⟨2,0x371d91c41dec0088d329aa568,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0xc336fe4e43e80740b670b3d3406,0x1102001010011,[.raw 2 0x17fddf5 8 0x135020138020304]⟩,⟨2,0x68d0067a600980e6f4d33a6e626,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,0xc11bc8b576ea104769fa3afbd0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16186.length) := [(0xf00c4f75a32db08f4a1f8a8f115c,3,35),(0x963abebdce38c1f4fab231dac48,11,54),(0x6eab1844ce938bc2654861cbe086,11,55),(0xd1fe54c357b21eb8073d0b6131e,13,46),(0x14ec86074684235afd4ed342f6c0,15,36),(0x158e6506f7c9c682238bae70ce9e,15,49),(0x207f3ed4e5d03c9f427839b78ac,16,17),(0x3d4b9680fb5608627df06417044,16,18),(0x896e2566c8b58d9f6495f5d2ce8,16,29),(0x53f952f74c10592144da06c3f6,16,39),(0x2fac21d43f4002b1b696cba21f5c,16,46),(0xc0d37fd14586bd91f6e6fd071c,16,47),(0xdd8b011c7466f3ba8e4d771dd04,16,48),(0x722ad2def99ce9c3cda65d86f88,16,50),(0x3ac6e9e69b2bb229d970e6bc54f8,18,34),(0x10d22c66bbda8af914765d4ae58e,18,55),(0x166acb9cf30819ccadb9ff97e97e,20,59),(0x192f6b82b8ac0752cd27046a965c,24,34),(0x1c26e99a78baa4c226a812bfd078,24,35),(0xe9dc92775b472e99ac8156d8f08,24,46),(0x26216a248d46769b76f34f4c12e,24,57),(0x88068fccf4381e1fb6220ef940c,24,59),(0x2c4c2ece2e8bc77d215f5e49018,25,46),(0x16b55a18c2a4d2d56c2273563448,29,35),(0x2888ddb0c1f0b460cadf07935874,29,36),(0x1f5a7c2a5d5562821a6e9235a8fe,29,59),(0x145587eae0630caa1f5e5eccaf94,30,36),(0x3d539ebee242d16d5b3930a82c,30,49),(0x3b2b61a9803b0acffe8b82dda18,30,56),(0x444d1fbbbf4ab3efb86239aae1a,31,44),(0x1547bb3b3bd85043d41a392d2cce,31,61),(0x67f8dbe2b235c0e4d4d5e843518,32,34),(0x891b72bac0339a2e3c412566306,32,56),(0x583c8cbfd026fc5fa052508a00a,34,39),(0x3f8bd642625c57ddc62c091236,34,40),(0x36326c3f52e3a0fafd20feee37e,34,52),(0x933eeac39e8468739b49e81fd3c4,34,59),(0x2cbb3f2c1a75b4c10d9105f1a7aa,35,46),(0x21452a75dad786051f19a0c39336,35,49),(0x177075396a40abe197655545bb7a,35,56),(0x78ba568327d1aeadc0e57566c6,36,38),(0x86021020fbde293eb51bfc5bb2,36,41),(0x33161abfeb0c5fc671edba7bce50,36,47),(0x795f592c17aa2b9d1fe7d627c72c,36,56),(0x4d389a45e28fcd065382fc74fa,38,49),(0x37990000e1a80f633c92d44319,39,46),(0x13d704ae6ab68fc8a7f2448ea49,39,54),(0x335b1de673ecbb59ca20acdc941,39,55),(0xa309f98fbea17bc93dc5d1b35d,40,49),(0xde0dccf1f5a67249eed927b45a,40,55),(0x48aef9d4c1dbf5c63531ed76cbc6,44,46),(0x4946b789b46d96406ede0c4e9ff3,44,51),(0x8864da60ee0a7f9f846951ee181,44,54),(0x3ad3e50ee51697f6a1c304d70e79,44,57),(0xdb94102acf724505fdaa63eb454,44,58),(0x11e8528818b5f8791dfd8e283548,45,49),(0x3b21c6353afc1c7f079f64bd30f4,46,49),(0x87af5edd01fe99a10708a2ba954,46,53),(0x1626af8eca0b32d253663d45caee,46,54),(0x254e7c7dbe646f7ec293114f4fda,46,59),(0x78a37cba07f47817cc91ab8f56e0,46,61),(0x5d8800f2110a8344f55cd761f67b,47,54),(0xc2634822b8e9f1c3566853148bb,47,55),(0xd0dfbc725a060b632ce4f7d7895,47,61),(0x54f0500b067f008c5c8dce5b1c22,49,55),(0x2eb2c6d2560238ecbf9babee044,49,58),(0x196255accac8953949b4318a728,49,59),(0x4d0fcf04e8c96b518a4e860b489e,51,61),(0xec80fc27b2337be0adf30753571,53,59),(0x3941f9d80f8ffcf67578a38f15c1,55,56),(0x2704acfae95a161320d49ba5e88c,55,57),(0x29844fb09ded94d44bc9cf4417b8,55,58),(0xeae6ff694a94978154759e97171,55,59),(0x50ee1fb8fa886cf9b864962dbfe,58,61),(0x33ffc4607655dd7dee27f2a8137a,59,59),(0x1ddc546321be0159fc25f2ad7969,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb2eeb6748620c1c9658756992e0,![1,2,0,-2,-1,-1,0,-1,-1,0,1,4,-1]),(0xd079bdc54c1ef59840fa2b1068,![2,0,-1,3,2,2,-2,-4,-1,-2,2,1,-2]),(0xf343ff00171ee2862eb9d50d8d4,![0,0,1,-1,-2,1,-1,-1,1,-1,4,1,-3]),(0x12d433b7e650d39ac1fdfdd784,![8,-8,-40,3,-2,24,-9,1,-1,-1,18,-17,11]),(0x3e4bf65cfd5bb2ff6df418b9394,![3,2,-1,2,3,1,-2,-2,-2,-2,-4,4,2]),(0x14001171998bb01ee692e0311c,![14,12,3,-38,-18,15,-7,17,-40,39,-12,-1,-6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16186

namespace W113Vega13.C00.N16187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xebd2c7a9b036a6845c6ca4,0x1102001010011,[.raw 2 0x17fddf5 8 0x135020138020304]⟩,⟨2,0xbb1ff7009002c53ca56150,0x1001010101112,[.raw 2 0x1f77757 28 0x53a0a350a3455315a2e03270a22181a04181c12280301a517012f02]⟩,⟨2,0x1df51d97b9c6e5e3d372fc0,0x110101010002,[.raw 2 0x35dddff 28 0x12f02053a0a350a3455315a2e03270a22181a04181c12280301a517]⟩,⟨2,0xe78868d422034f9cf35854,0x1101001010012,[.raw 2 0x177ddf7 23 0x13502013d0339033801340231022e0a24022304030413]⟩,⟨2,0x13e8132b327babcff77a80e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2a62988442e1e7a8c7ed50,0x1200110101100,[.raw 2 0x1fd775f 6 0x13d02013c02]⟩,⟨2,0x3617456c78a7cc95734f02,0x2100110101100,[.raw 2 0x37d775f 10 0x13d02013c0132013106]⟩,⟨2,0x3fe0dfbf3d2888268c2c0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x267331c03675b604cb9d86,0x1011010001211,[.raw 2 0x1d77f75 29 0x5f39233501fa3141303c2e0527021f261d341810160c1202a217012c02]⟩,⟨2,0x5c615cd60475609fc9f45e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x886541ef9ca1965cd2136,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16187.length) := [(0xf551eb737e4a2f5cd6ce0a,1,39),(0x39937e40849313df48774d2,13,46),(0xb183451eece48225b3df28,13,49),(0x141e33c0ba9a98ee46c7486,13,59),(0x1d818203e23ea045fd0ff72,13,61),(0x2078358b00bf4ed89f76266,14,55),(0x226b0851b88cca9b282a5c,15,46),(0x59a6e64648ae2ec345fec8,15,49),(0x3767d2df369c57a3b41ba2,15,59),(0x20702f6845ba5c203ce00ca,15,61),(0xcfc7f8de89756ff54aafb4,16,18),(0x12937e1d6ead506aee7268,16,31),(0xafa67399eb0af5838a76fe,16,46),(0x3a57e5e689eed647333d6e4,16,49),(0x215ff7248fdd3ebf2cc3d64,16,59),(0x154d8a9c23411807df2e346,16,61),(0x78e2379656c70516b58e40,17,44),(0x182f54b70a25d6089f29602,17,55),(0x43ec24fd3b427eab3b8ca48,18,35),(0x3676026afd30aee2a7a93a,18,44),(0x1550d0a803f2abbc5a03128,20,36),(0x3178b5de2dab52ea3dfed8,20,46),(0x2171b8853f0dea1c16eb48a,20,59),(0xad9f144f842ff12bee4950,21,46),(0x2b77e05d87cc64eefd7a87e,21,49),(0x102f0f614e4b41074e8dfd8,22,49),(0x22c1dbf62bc69e2623cfb8a,24,50),(0x1c6fbf3dd3dfebd268e1272,24,52),(0x2a6ca30efe9ce6b69fee266,25,46),(0xbcd82da0f41ce5cf952642,25,49),(0x227a86bd05a7253c2dd2c,25,56),(0x1a0991e2a14b797758c67fa,25,57),(0x2f006b45452f00b37a0422c,26,46),(0x4f395ca06cfd1664e5a76c,26,55),(0x8fe1215cc7638f22cf173e,26,61),(0x3703d69d4c5f405b1f7f02,27,55),(0x793df1e8363d1b3f1a1ab5c,29,36),(0x398849db31dd42fff4d7c0,29,39),(0x3bf43c0bef3333c5dbfa9fa,29,47),(0x3972dad68eeb38e63a1b72,29,54),(0xe1ddd5f9d42767cbdea9b8,29,59),(0x2041935aeeaf6a10b5a20d0,29,61),(0xab22ba4b3e23c8217dab0,30,39),(0x2141cc8b3194a8042ba50c,30,46),(0x51714002227413ec07ba3e,30,49),(0xc9b0fe85cf2f14d13d12a4,31,32),(0x40547c80d13af42e9b9040,31,55),(0x10bbd8ac8c0b429a5bc5398,32,32),(0x54daaf9d73beb6efd7d0962,32,46),(0xffd021d26c16001c876488,32,57),(0x9981a74fdb4307254b75fa,32,61),(0xc96a372787d4ccc2cf183a,33,46),(0xfe1b163b475873a3e48a50,33,55),(0x221cf4c6cd7b2f838cf316,34,39),(0x26474e545be5dbd7e6fa50,34,42),(0xd88b7ea637fc9c7fddc6c2,35,39),(0x385eca2ffea59f5f907db8,35,40),(0x43a008bdd349a29fc75c,35,42),(0xa518c9c54a0205c848b586,36,38),(0x44457afe3ffafd633adb00,36,39),(0x1b9f6caced35a11c7e3dcb,38,49),(0xc5c7e20267552ed2b4444,38,55),(0x60d4048d8f28419ea733,39,39),(0x1c6ab111075220289cdf52,39,46),(0x193cea9692199c6ac480d6,39,50),(0x470dd09c70a3f105724dbe,39,56),(0x2ea44f7498980cccafca94,40,49),(0x29e0c84937853f7e7fd10e,40,50),(0x698a8db6dae4b23b008102,40,55),(0xd08477b0d62db327d646e,40,56),(0xfe8c7425a5e255fbc1d96,41,46),(0x725d7b0d52ab31f65b4be4,41,47),(0x86c1e79695293b96d7409,41,49),(0x2b232161a9834b21feb9f,41,56),(0x69af3f18685c1e05e5aad,41,59),(0xaaa3fbf56795aded46d1,42,56),(0x3370c91017c4da55ad41cf3,43,56),(0x38fd18e93bb7fc41c42378e,53,53),(0xdb5e859e392d3cada06429,53,54),(0x46588e0a6ca2247a6f7c2a,55,57),(0x120f17175d5f98655753c9e,60,61)]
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
theorem conclusion : AffineWireTree.Solves t16187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16187

namespace W113Vega13.C00.N16188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5f1a398b745acd8b8cd0b45a,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020f3c053a053905370a350533052e0a2c022108201e15]⟩,⟨2,0x780d5215dab985be726ae522,0x1101001010012,[.raw 2 0x177ddf7 37 0x1350202ac3c018738373702de3101dc2f01f02e012864243c222020161e761c0a0f03e51b]⟩,⟨2,0xb5d8436dd546838f2bef7ba0,0x110201010001,[.raw 2 0x35fddfd 21 0x12f020a3c053a05370535052e021d061402111411]⟩,⟨2,0xa942ff872755dd734ccfb84e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x7bdffee83894e18b43fe4d52,0x2000110101100,[.raw 2 0x3fd775f 27 0x13c020a39143505340a320a310a300a230420061d0610040d2317]⟩,⟨2,0x14076ed12945af6ea8cd6ce4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13c02052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1c7d20fc52090dab63506152,0x10112101100,[.raw 2 0x3dd775f 29 0x3c3c05390f38143705310a2f0f2e322b1c20081e021d021c4619013502]⟩,⟨2,0x216819fa334bd78fa16c42a4,0x1011010200011,[.raw 2 0x1d77ff5 27 0x12b0222040f3c053a053905370a350533052e0a2c022108201e15]⟩,⟨2,0x38964588b2b6ffb0efd1b8ec,0x1001010100102,[.raw 2 0x1f777df 40 0x33c0139013802350130012f012e022302110539053705350a330f311e240a230220061d02101415]⟩,⟨2,0x42fdcb5a65c6f529f7ad234e,0x1001010100112,[.raw 2 0x1f777d7 23 0x1e3c1e351e341e303c2e012a0a1a0c1073110139022404]⟩,⟨2,0x9667e1591dfc23f76088738,0x1110010001112,[.raw 2 0x15f7f57 25 0x131020b040f3c05370a340532052f0a2e0220061d021c1413]⟩,⟨2,0xd2db34174b5a0409a80b608,0x100101111200,[.raw 2 0x37dd57f 25 0xf3c053a053905370a350533052e0a2c022108201e15013002]⟩,⟨2,0x352bbd5b7783d8562ea29b04,0x1011010000211,[.raw 2 0x1d77ff5 25 0x130020f3c053a053905370a350533052e0a2c022108201e15]⟩,⟨2,0xba57cdd17bcc07b1ee8f3c6,0x100101110200,[.raw 2 0x37dd5ff 29 0x12c025f39233501ff313c303c2e0527261d021b341810160c1202a217]⟩,⟨2,0x3f0bf7ac5313f38abbc4ce,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x2898bc26181131460d58acb8,0x1001011010002,[.raw 2 0x1f75dff 23 0x13b020f3c053905350531052e0a230220061d02100513]⟩,⟨2,0xc9ed3584f441487ac623a4c,0x1100110201100,[.raw 2 0x17d7f5f 27 0x13c020b0405380a3714321431052e0a243c2304200e1d02161e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16188.length) := [(0x5768dd4621a475ebaf7e6ca0,1,39),(0x869e0e241adf93b5ce02634,13,13),(0x1e811ad8ad622ec82f403904,13,14),(0x3de2ce5c11da322e24f3fc26,13,45),(0x39d8549d54fe4a7dcf40c8b2,13,54),(0x8337e03fd00078cf3a02250,14,25),(0xd458e02f155625bd6f1d21bc,14,49),(0x19135ef31646a9305cfed588,14,55),(0x1794a15a2a400218dfc8d384,15,45),(0x28ac010e404a5e0d0309821a,15,49),(0x167c4886372cc44c5a8a03b0,16,16),(0x9a33f741f64e4d65ba72c04,16,25),(0x11573ad87ff00abb9b21b54,16,26),(0x73a72f65484f3eb1f64c940,16,30),(0x39e6de559090f59a7112ce0c,16,45),(0x9041f906a5619af8ce5abbfe,16,49),(0x3c9ddd66fc5e4fbd4b336b30,17,24),(0x7e09a49b98b7ba26ca738f34,17,44),(0x44264dc03816e28b675e2e4,17,50),(0x1b89da8e083e8f6d6d33c7d2,19,44),(0x455762a88b83b99aeda7376,20,39),(0x17153f5b753f426a0513da36e,20,60),(0xa83d8fb8ee9eff2a028b3c3c,21,46),(0x4a8540fa3246aa7c7de0f5b0,22,49),(0xa8a9d87821244227f90604fe,22,55),(0xe6253cfa39adb37889be25e,24,39),(0x13c86c6a9b0a914126c0811c,24,52),(0x169ad75322760ea8ab9a11f0,25,48),(0x61f649d5b477d8037166d848,26,26),(0x41742ff5133f88e43ad2f15c,27,32),(0x4276605fcbf1dcca61151780,28,32),(0xd30add58d714320f7d6c692,28,55),(0xb6e62719e380197eb05be188,29,29),(0x3727d6e2165ae241a6bc3ccc,29,32),(0x1a6c36ded9c40e9dcffb3266,29,39),(0x17f31f45c53168da297d3b90,29,40),(0xf6ff87a360f51ce66846eb62,29,50),(0x4e2396b3f8cb6dfe2f0acf5a,29,56),(0x1cefab7b066306237ccb8f58,30,32),(0x43c76f08ad8dde95e905977e,30,46),(0x80d0e8baeba0bfacbbad2a38,30,57),(0x4dc9bbcd15dc80977c067fbc,31,32),(0x242728ad810b33756b3767ea,31,45),(0x40240da42b9d825acc2ec060,32,33),(0xfc8055a0701512a8d177bfa2,33,46),(0xb2369f5e7b82e5c2796a534,34,40),(0x1ab46555503d0c60a93f70a,34,41),(0x13079c711255833cc1c28754,34,42),(0xae181db8f4c9167560a7a9a8,35,38),(0x436d09fb14c0eae71cfe611c,35,41),(0x490d44249f3300923d3397ec,35,42),(0xd5fc3e1e7e0af3e23840328,38,46),(0x2b669e0caed7af2c46800ae,38,53),(0x157e171a49efb359035b3c91,38,54),(0x80a90177083dc5d13b21975,38,55),(0x7b58ea2a020aea6ce1a807f4,38,60),(0xca0209cd8d22fd25dc3f8c,39,39),(0xb2ba64c6dd93b3c2944d0c,39,50),(0xfebe8a8e2f0bf37a3e1546f,39,55),(0x114d847cb6c6c33a911b604,39,56),(0x24b1e7d2c16bf8e17628de8,40,47),(0x3b2d575563ffb5d6035dee7e,40,49),(0x63ff9a810149f5e2c69511e,40,54),(0x4c641c32a33b4d8005c79d3,40,55),(0x13d0bc37a02f530e26ada875,40,57),(0x305b442aa5dba246507652d2,41,46),(0x1ebc5a196957fd8b1b94f30,41,47),(0x12d7c51cd6fd4f8e4b9be3f7,41,53),(0x32c9ee3d423049ef4f28250d,41,57),(0x6beb9f6cf173e1aca53ffe60,41,60),(0x1ec797590c588eeae80ab5ed,42,49),(0xfe7b0351bdf568e3eea600f,42,56),(0x5088eeb6b4404562b7ed30d2,50,50),(0x885fedb6e74497964898bb36,55,57),(0x518b62dcfeea4f986c059f1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16188

namespace W113Vega13.C00.N16190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xf6e918559e1f6bc2d5316,0x1101001010021,[.raw 2 0x177ddfd 19 0x13502013c013b01380137013301310224020f]⟩,⟨2,0xb68412429d9e25147784c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x6138b01b179719614a016,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b0401390132012e022408]⟩,⟨2,0x4b14f37a5cee46836f91c,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xaf04cf01574343e3b22c,0x1020010001111,[.raw 2 0x1ff7f55 40 0x1310201af3c01af3802c53301af3202ac2f192c02280727152605bc2302de220a2002ac1d08b31b]⟩,⟨2,0x70f8c04a61eeab0ceda2,0x1010010001211,[.raw 2 0x1df7f75 27 0x131021939193819357d2e01af2c01270426321d0a18321102ac15]⟩,⟨2,0x418adbf60b64e28e11814,0x1010010001121,[.raw 2 0x1df7f5d 10 0x13102013b0136013206]⟩,⟨2,0x27cdbf0766a443a30b452,0x1010010001112,[.raw 2 0x1df7f57 25 0x13102053805350a330f2f232e192c0128081d02130c124615]⟩,⟨2,0x209217cdaa04071b01e50,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x2c86a53a6d6cea0316b30,0x1101001210001,[.raw 2 0x177ddfd 21 0x134020b04013c013b01380137013301310224020f]⟩,⟨2,0x455248bd3523c4ee236a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x453d1c8067db5c0363b76,0x120101010001,[.raw 2 0x37dddfd 25 0x12f021e3c053b1939053705350127061a0418041608143715]⟩,⟨2,0x10cdbb40f14252e756ec6,0x110101020001,[.raw 2 0x35ddffd 34 0x12f0201e13c01963b323901af37193601c835032702261420461a6e180a0f039019]⟩,⟨2,0x4891e09e2deb06df5c468,0x110101010002,[.raw 2 0x35dddff 34 0x12f02143b053a14371e350a3401e13101d22e072728230a22301a14184c1203811b]⟩,⟨2,0x1e27c04b0964fdaac6802,0x110102010001,[.raw 2 0x35dfdfd 27 0x12f020a3705350534053305321431052e0a2c01270a2302181417]⟩,⟨2,0x30dbc0fc88c1288b94ff8,0x1102001010011,[.raw 2 0x17fddf5 10 0x1350201380133013106]⟩,⟨2,0x7795c88e555784e78cce4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x37586e634d88aaee73ed2,0x1001010121110,[.raw 2 0x1f77757 34 0x1e13c01963b323901af37193601c835032702261420461a6e180a0f039019012f02]⟩,⟨2,0x3658444361f90e3d856fa,0x110110201110,[.raw 2 0x35d7f57 23 0xa3b0538053705360a22021f021e0410020f1913013402]⟩,⟨2,0x105f8c94004fd5d2db296,0x10110121100,[.raw 2 0x3dd775f 23 0x53c05380a3705310a2f0a220420041802100f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16190.length) := [(0x14f133c66d9f7cf1ab6f8c,13,46),(0x65b0692fec7c0a66982f4,14,24),(0xc1833002addc56a98db56,14,54),(0x2b519831d052ffa27bea92,14,55),(0x91385964e31e4ff3d60f2,14,59),(0x1bd22175a4a922233df0,14,60),(0x1ac5bb1243fa15b0c56c76,15,49),(0x15581e835d6bc17fed18ea,16,49),(0x10d0a5a527ea9efea56c8,16,53),(0x1b6fb34f48faa4e4c5e4,16,58),(0x7a2c799b3475fc4842cd8,17,24),(0xf466adc373218cf144ee6,18,60),(0x132d1cfa64bcca3f753ad2,20,49),(0x2215b4f735cbd9ed1ee9a,21,46),(0x4466e678bd2a5a65f3596,22,46),(0x487c3ddddbae8183ff2d0,24,24),(0xdc01aa151a0314fe4409c,24,25),(0x4ed9238ae542f932d3d64,24,33),(0x8eb44d7f40d3814e23994,24,50),(0x12fca4926eee5231a0752c,24,53),(0x5cfbb647e848dc066ac6,24,55),(0x81cd05157b5abec4bf7e4,25,46),(0xd3bc0dfbe129cd17bdacc,27,47),(0x3014394ad4d85256d75a64,27,60),(0x2d019a2fae5455a47d7f68,29,36),(0xb919895b57fd77ac0806c,29,44),(0x3584fc9379efb5983a5a0,29,45),(0x1734fb2c875ce4304fa120,29,46),(0x19c3955af6d9310dea4684,29,47),(0x674d62b6955a974f78150,29,54),(0x189dceb363ccb2f5720c4,31,32),(0x7356a1926fef8e89c9c0,31,47),(0x7ad036a3f5ac8820a616,31,49),(0xc07430785a43e6966fb0a,31,56),(0x1af8143bafaf749b8844a2,31,57),(0x6da03a40514c93408ddca,32,46),(0x18e264cc04dff8b794b4fa,32,57),(0x2171c2df9481a0f61b610a,33,54),(0x9b7233868ab2e60df5c1e,34,40),(0x44151cb55d081e23c34cc,36,39),(0x220a38ed2b4c699370ed6,36,41),(0x7ccd05e387f79ddabd5b,38,46),(0x13bed46673d98c6fc80d4,38,47),(0xac1e8df3a62c7b3d041a,38,54),(0xaa0133d4c4e01e732c97,38,55),(0xe888ecdf0ac1f239b2e2,39,47),(0x2d9b1d8f61eca91f934ae,39,55),(0x4fb269800b14a2f64426a,39,56),(0x410b91a51b83c4c37972f,39,59),(0x32dd6e27a37b0f6e5c37e,40,47),(0x26537e842f5e516bf2fbe,40,50),(0x46f47afa1997d63bce6aa,40,55),(0x258c3f2ce8ef0c2cb7e31,41,46),(0xb6117c583dff2c2f4078,41,47),(0x2533bff01109c57243147,41,53),(0xdcd1dc43f04e20b6a4ed,42,55),(0x56db6757948381f725b2,42,60),(0xb6860ec0e90497883c4e1,43,43),(0x9888e5641201b02b5d052,43,55),(0x1c41690f93ea26ddbba50f,44,44),(0x23b9eac679a225ced65dd2,44,54),(0x1709f238bc2b38ad258ba9,44,57),(0x65dd27c0cc71fb17b06f45,44,59),(0xc27bf1013d53fa7eaad4e,46,52),(0x1f95099ec103fb6c496d74,46,60),(0x4c833f7a8813ce9c4290b,49,49),(0x108da59f799c706c3fe99c,50,50),(0x4b1c93295074b9c5ad1ac,52,55),(0x3ebe8af94d502b49176f5e,53,53),(0x4454682fb576ba0a87d7c,53,58),(0xc88939b55f3a0eeaba5d0,53,60),(0x11155f2723d85186aea689,55,56)]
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
theorem conclusion : AffineWireTree.Solves t16190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16190

namespace W113Vega13.C00.N16191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x38899,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x3b3ee,0x1102001010011,[.raw 2 0x17fddf5 10 0x1350201380133013106]⟩,⟨2,0x292a1,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f3c0a3b143a0a370f3514321431192e012714240a180c144619]⟩,⟨2,0x25129,0x1110010001112,[.raw 2 0x15f7f57 25 0x131020b04013c013b0138013702340132012f012e02240313]⟩,⟨2,0x19bc0,0x1001011010021,[.raw 2 0x1f75dfd 10 0x1360132013106013b02]⟩,⟨2,16797,0x1001011210001,[.raw 2 0x1f75dfd 8 0x134020704013b02]⟩,⟨2,17125,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,15131,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x134020a3b0538053705360a22021f021e0410020f1913]⟩,⟨2,37082,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,13752,0x1010010001112,[.raw 2 0x1df7f57 25 0x13102053805350a330f2f232e192c0128081d02130c124615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16191.length) := [(8993,0,0),(17856,0,1),(18470,0,2),(18530,0,3),(18180,0,4),(18112,0,5),(18416,0,6),(18149,0,7),(18045,0,8),(18140,0,9),(18185,0,10),(17855,0,11),(17834,0,12),(9151,1,1),(18190,1,2),(17918,1,3),(17936,1,4),(18192,1,5),(18720,1,6),(18375,1,7),(17935,1,8),(18042,1,9),(18305,1,10),(18077,1,11),(17978,1,12),(0x1772ba,1,46),(8601,2,2),(17400,2,3),(18344,2,4),(18096,2,5),(17424,2,6),(18647,2,7),(18549,2,8),(18344,2,9),(17981,2,10),(18195,2,11),(19142,2,12),(8892,3,3),(18548,3,4),(17954,3,5),(17440,3,6),(18531,3,7),(18585,3,8),(18442,3,9),(17941,3,10),(17979,3,11),(18886,3,12),(9111,4,4),(18186,4,5),(17874,4,6),(17945,4,7),(18215,4,8),(18186,4,9),(18015,4,10),(18095,4,11),(18108,4,12),(0x984c9,4,60),(9013,5,5),(18380,5,6),(18315,5,7),(18075,5,8),(18146,5,9),(18173,5,10),(17973,5,11),(18054,5,12),(8624,6,6),(18073,6,7),(18471,6,8),(18144,6,9),(18097,6,10),(18971,6,11),(19082,6,12),(8702,7,7),(17952,7,8),(17905,7,9),(18166,7,10),(18648,7,11),(17719,7,12),(0xa3852,7,47),(9000,8,8),(18123,8,9),(18166,8,10),(17952,8,11),(17637,8,12),(9057,9,9),(18115,9,10),(18197,9,11),(17932,9,12),(9102,10,10),(18336,10,11),(18267,10,12),(8800,11,11),(17827,11,12),(0x1d53a9,11,55),(8484,12,12),(0xf38e2,13,46),(0xb36c3,13,49),(43938,15,49),(0x2eec6,16,46),(0x49673,23,49),(0x211d2,24,43),(53499,24,49),(0x6c968,29,36),(12877,29,39),(24466,29,40),(0x46c87,29,44),(0x41c60,29,45),(0xb3b2a,29,60),(0x19e84,30,46),(57184,30,47),(0x8416d,31,49),(0x352cc,32,46),(0x1e7bd0,34,36),(91510,34,39),(16168,34,40),(0xf8011,34,44),(0x17feb5,34,49),(0x208cde,34,52),(24223,34,60),(0x131974,35,46),(0x386fb0,35,47),(0xaad2d,35,56),(0x10641f,35,57),(0x274d23,35,60),(0x10a57b,36,46),(0x121278,36,47),(0x132a4d,36,48),(0x1d9769,36,50),(0xd4627,36,56),(0x10fc79,36,57),(26461,39,47),(76341,39,55),(52056,39,59),(14519,40,49),(32671,40,55),(6512,40,56),(0x8d58f,43,50),(0xa63d3,43,56),(0x9d90d,44,46),(0xf793a,44,57),(0x7d9bc,44,59),(0x44d8c,44,60),(0x2627d,45,47),(77658,45,57),(0x15a6bc,45,59),(0xee116,46,49),(0x8193b,46,50),(0x4466d,46,55),(0x9f443,46,56),(0x132540,47,47),(0x45e07,47,49),(0x7d81f,47,54),(0xa9403,47,55),(3134,47,56),(0x4f136,49,49),(0x94c11,49,54),(0x31d95,49,55),(0xdbc06,49,57),(0x11e17a,52,54),(0x33aea,52,55),(0x4b66e,53,53),(0xb1036,53,54),(40317,53,58),(0x85d81,54,60),(0xd0be5,55,56),(51366,55,60),(0x2dcb3,56,56),(92338,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76258,![1,0,-4,2,-1,4,0,-1,-1,-1,2,-2,-1]),(1341,![13,7,-35,-27,3,1,-33,13,17,7,-5,11,40]),(801,![8,14,14,15,-10,14,-29,-40,0,-10,-4,38,-2]),(996,![17,-40,4,38,32,-10,-30,-8,16,13,-15,-23,1])]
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
theorem conclusion : AffineWireTree.Solves t16191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16191

namespace W113Vega13.C00.N16196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x362ec2129a0ed16e2e14,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13a020136020b020706]⟩,⟨2,0x4a1941af26198c99cdd2,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x13a0201360133012d020708]⟩,⟨2,0x195d916be0c208b2b3b6,0x1001012010011,[.raw 2 0x1f77df5 12 0x13a02070401360133012d06]⟩,⟨2,0x3cadd50a36f546c5c646,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0xea4fd607013d6479954,0x1001001010012,[.raw 2 0x1f7ddf7 29 0x13a0214390538143605310f2f142e1423021f0610020f0a0b1e071919]⟩,⟨2,0x45895dbe1612a5c64036,0x121011010011,[.raw 2 0x3775df5 8 0x138020104013602]⟩,⟨2,0x133fc16964087147c4a2,0x110201010001,[.raw 2 0x35fddfd 25 0x12f02143928370f350f2e0127021b041a0818101402135515]⟩,⟨2,0x2a979468a722fc43c4c2,0x2110110101100,[.raw 2 0x35d775f 10 0x136020b020706013a02]⟩,⟨2,0x2f9125fb91236e870870,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x19d83e21d834d6195cbe,0x1001100111200,[.raw 2 0x1f5f57f 21 0xa360a3505330531052e0220021d06180f11012d02]⟩,⟨2,0x4fc0ea35909ee3323ec4,0x110101011002,[.raw 2 0x35ddd7f 31 0x1330131012f06053705360f350a340a31052f1e2e052504180410020e2317]⟩,⟨2,0x2449c1788c2dd413bb82,0x110112101100,[.raw 2 0x35d775f 12 0x1360133012d020708013a02]⟩,⟨2,0x19478d9b3a0438d6757c,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020a360a3505330531052e0220021d06180f11]⟩,⟨2,0x171d07bd9e1d580b650,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x77c386330b1e6bfddfc,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16196.length) := [(0x46f802a1d8bb0ae7972c,1,39),(0x31ec6194c9a70e6338ee,1,40),(0x100fedd6624e3cf4bdfd6,1,54),(0x1ad8022975b2790f10d0,3,40),(0x1077238ec0405ee82b30,4,40),(0x14ab17a1bbfa7e7fe83a,4,52),(0x5e5d6fbc65e5859b36548,4,54),(0x1f7e82ba048e1f4a70c20,11,15),(0x9ada088dad33f2ae2eee,13,46),(0x16be5e9a46f48598493a,13,49),(0x2c3391bfa3007d607e90,13,57),(0xd6953611865405fcdb70,14,34),(0x5b35d288176ed3d4586,14,46),(0xfe02ee1d4b715b4d6442,14,49),(0x82956f443369b39f62fa,14,58),(0xf50b98d50718db4fb8d8,15,46),(0x71c2a912b0c75083e2e0,15,49),(0xe4fddeaaccd058af2852,15,54),(0xa8aaee048c2ec2c4daba,15,57),(0x27e62d204fec98178e2a,16,46),(0xd3bcbdd753f82dc7feda,16,49),(0x14936209b033c28e5530,17,35),(0x8598fe4383e393d0c040,18,34),(0x10a123d7f469050f62fce,21,46),(0x414ff561ed2c265a2ad0,22,44),(0x7d9f168eeedc79f3780,23,35),(0x402561caf2833049feac,24,24),(0x2ba463f3e0171f8aee0c,24,29),(0x4a9e3974436a4339bfe8,24,34),(0xf9f39d4e5321f036227c,24,56),(0x60d83c0852ecaa9d65fe,24,58),(0x737eb19cc937d7ac22c2,25,46),(0xe646c0307d70445530a2,25,56),(0x1e8a647113cfdd2f13e2,25,57),(0x28c5a4f6d09343baf5aa,25,58),(0x32d4225e6bedcecf6296,26,46),(0x17ba8c0db1eef92027abc,26,57),(0x9f764d7c9678e2242ec,29,39),(0xb639ace95a16b1b4d60,29,40),(0x1a89a61d5e6e5afa9e78,29,44),(0x24befe1cb33fc9c6acdc4,29,45),(0x10a5fc82f373bcc855ca4,29,54),(0x9db8a0c2e5fb992e0af6,29,55),(0x277c575cd7def1bbd9470,29,57),(0x69c0a6bb4695e36b4f8,30,39),(0x12d0cfeffad7ebc0525ea,30,46),(0x10277464042b91764c7ec,30,54),(0xdfb9569eeaf464754c70,30,57),(0x13433e26159c102c02334,31,35),(0x1936e5f6e0e9ab294ba2,31,49),(0x23e54214abc5a8be09be,31,56),(0x31410f0f69b02b6f36c,32,40),(0xd3587c5cd12e53a941a8,32,44),(0xb8e4d083e706b7aa13aa,32,45),(0x3a135d153ca83c856e3a,32,46),(0x1625fdc3e260b971aa5a8,32,57),(0x9fa8892a29e9d06295e6,33,45),(0x1abb166728cb2e1df356,33,46),(0x4fbc29d88ec0fcdb9566,33,57),(0xf5ecb7d7bcb600092fa,34,40),(0x1e80cc34d3e06e1ced114,34,44),(0x82133d80f3a8fa36ca32,35,44),(0x16361ba81c6c953c4,38,47),(0x16e9483973f9f6b14a9b,38,56),(0x8cb9bbb53261d5b24fa,39,47),(0x976aeed7179189fc78d,39,51),(0x91ad34d3e49ca87e2ae,39,58),(0xdbee752854af63fce98,40,47),(0x1fc8d196ba851211ce91,40,49),(0x67a9da308e8476bee3d,41,47),(0x977f90e725c772d8e6b,42,58),(0x1e031f5dcc92477f5979f,44,53),(0x797f9e9bd18fecd96e18,50,58),(0xaa9fb6db1a48660eb280,51,54),(0x1645f477778d40332b80a,52,58),(0x2c1c34e4ab1bc07010b22,53,53),(0x11e816c878c0811e7072c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t16196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16196

namespace W113Vega13.C00.N16197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x20e8f,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013a02]⟩,⟨2,28882,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x134020104013a02]⟩,⟨2,0x29ae8,0x210110101100,[.raw 2 0x3dd775f 6 0x13a02013502]⟩,⟨2,0x26f03,0x110201010001,[.raw 2 0x35fddfd 25 0x12f02143928370f350f2e0127021b041a0818101402135515]⟩,⟨2,31773,0x110101010002,[.raw 2 0x35dddff 27 0x12f0205370a350a334631412e02270a23101a0418021616127817]⟩,⟨2,90959,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020704013502]⟩,⟨2,0x1e158,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,32604,0x110101011002,[.raw 2 0x35ddd7f 31 0x1330131012f06053705360f350a340a31052f1e2e052504180410020e2317]⟩,⟨2,21737,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13402013a020104]⟩,⟨2,62505,0x1001010101112,[.raw 2 0x1f77757 27 0x5370a350a334631412e02270a23101a0418021616127817012f02]⟩,⟨2,16115,0x110110201110,[.raw 2 0x35d7f57 8 0x13a020104013402]⟩,⟨2,0x1f0ce,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020a360a3505330531052e0220021d06180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16197.length) := [(1610,0,0),(3445,0,1),(2693,0,2),(2117,0,3),(3000,0,4),(2387,0,5),(3432,0,6),(2733,0,7),(2799,0,8),(3116,0,9),(2865,0,10),(2612,0,11),(3181,0,12),(1018,1,1),(2721,1,2),(2793,1,3),(2684,1,4),(3503,1,5),(2961,1,6),(3683,1,7),(3021,1,8),(2136,1,9),(3762,1,10),(2851,1,11),(1519,1,12),(0x83a1b,1,24),(0x247c8,1,39),(0x680b3,1,52),(0x295494,1,54),(0x163348,1,57),(1397,2,2),(3262,2,3),(2737,2,4),(3048,2,5),(3319,2,6),(3172,2,7),(2595,2,8),(3324,2,9),(3016,2,10),(2723,2,11),(2874,2,12),(1781,3,3),(3223,3,4),(2768,3,5),(2445,3,6),(3102,3,7),(3137,3,8),(3546,3,9),(2436,3,10),(2841,3,11),(3620,3,12),(0x447c8,3,24),(0x328da8,3,45),(0x16edf9,3,46),(0x2e022,3,55),(0xd395f,3,57),(1612,4,4),(3211,4,5),(3420,4,6),(3147,4,7),(1884,4,8),(3457,4,9),(2677,4,10),(2538,4,11),(3151,4,12),(31803,4,24),(1119,5,5),(2913,5,6),(2730,5,7),(3107,5,8),(3722,5,9),(2266,5,10),(2567,5,11),(4016,5,12),(714,6,6),(1753,6,7),(3393,6,8),(1946,6,9),(2675,6,10),(3734,6,11),(3275,6,12),(720,7,7),(3365,7,8),(2760,7,9),(2068,7,10),(3689,7,11),(4192,7,12),(0x18d6ba,7,46),(0x2d7dad,7,49),(1806,8,8),(2413,8,9),(3706,8,10),(3093,8,11),(1779,8,12),(1237,9,9),(2611,9,10),(3328,9,11),(2830,9,12),(1424,10,10),(3431,10,11),(3276,10,12),(1229,11,11),(2537,11,12),(0x204eaa,11,49),(931,12,12),(23696,13,49),(78443,13,57),(0x2eeba,14,49),(0x3a932,23,49),(52073,24,29),(0x597d7,24,51),(0x1f2d5,24,53),(77928,24,56),(58717,25,45),(0x3b760,25,46),(68229,25,49),(30572,25,56),(3094,29,39),(0xd9f0f,29,45),(76118,29,52),(0x65b79,29,55),(0xa4248,29,57),(55833,29,58),(0x9e8a4,32,45),(8391,32,47),(0x9e891,32,55),(0xb0ee6,32,57),(0x215d7,32,58),(0x1b2a0,34,44),(0x1083b1,35,44),(0x2550e6,35,45),(0x47332,35,46),(0xc0a65,35,55),(0x2e147c,35,57),(0x30fe5,36,46),(0x98e62,36,49),(22696,38,46),(2728,40,49),(0x756b8,43,45),(0x46651,43,56),(0x72eac,43,57),(0x67db3,44,46),(99062,44,53),(0x30505,44,54),(0xc7d15,45,46),(0x5ec70,45,47),(9745,45,50),(0x248a3,45,56),(0x1eb34,46,49),(0xb90b0,46,53),(0x83624,46,55),(58614,47,54),(0x11b657,47,57),(0x90faa,49,49),(0xb5f08,49,53),(38812,49,55),(0x4b7a4,50,56),(86580,50,57),(0x163265,53,53),(0x11b58f,53,57),(0x582c7,54,57),(0x9d55a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(404,![20,-11,-40,13,-8,31,9,21,-6,-23,15,-6,-20]),(392,![17,40,-14,-28,-28,-7,9,-29,23,-20,2,5,-7]),(516,![6,3,-37,3,-24,7,40,12,-16,16,19,-22,-4]),(1332,![5,-40,1,14,4,21,-13,27,-1,-17,22,3,-32]),(82,![9,12,2,-4,3,2,-35,-40,14,-19,-10,22,18]),(117,![21,3,-12,19,-18,40,12,-8,-25,-26,0,13,-28]),(423,![19,10,-5,-14,19,3,14,-14,-40,15,-25,-16,25]),(2228,![23,5,-9,-40,-1,-26,19,-9,0,-15,29,8,-13])]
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
theorem conclusion : AffineWireTree.Solves t16197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16197

namespace W113Vega13.C00.N16203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x38ba61ac8e2279bc557016,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13e020a360a3505330531052e0220061e021d0f11]⟩,⟨2,0x5eb8da211792f177495716,0x1001010110002,[.raw 2 0x1f775ff 23 0x13e020f360a350a330531052e052d0221061f021d1413]⟩,⟨2,0x3901e5461a28fa14214988,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0131012c06012b02]⟩,⟨2,0x5f949c6283e028a324928,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x3db8f29c9f9efef6190492,0x1001010110200,[.raw 2 0x1f775ff 23 0x13b020f360a350a330531052e052d0221061f021d1413]⟩,⟨2,0x17f46c8fba9ada1b07e0e2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02012f020104]⟩,⟨2,0x1fc8cd7c4443f44cc7b258,0x1001010101112,[.raw 2 0x1f77757 28 0x53d053a0537053505340a335f315a2e03271a1a1e1201a517012f02]⟩,⟨2,0x3a6c45185f8c4702e1879e,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x13402013c013903330231012f012e0c]⟩,⟨2,0x1758c5799bc8dd8655223e,0x120101010001,[.raw 2 0x37dddfd 32 0x12f020a3d4b3a463905380f3650336431142e0a2b03271423201d0e16018c1b]⟩,⟨2,0x2dd66674bda71f9bdbffd4,0x120101011001,[.raw 2 0x37ddd7d 36 0x1330131012f060a3d283b233a5a3905380f361430142e0a2b03271423201d0e1601a01b]⟩,⟨2,0x2bb350f97c2ba66d47b870,0x110101001112,[.raw 2 0x35ddf57 23 0xf360a350a330531052e052d0221061f021d1413013e02]⟩,⟨2,0xe8905cfbffc0e0379d990,0x110101010002,[.raw 2 0x35dddff 28 0x12f02053d053a0537053505340a335f315a2e03271a1a1e1201a517]⟩,⟨2,0xf3c04548e5ddbcc2288b8,0x110101011002,[.raw 2 0x35ddd7f 25 0x1330131012f061e3e1e371e361e353c2e012a0a1a0c0e7311]⟩,⟨2,0x3b863de5d0255e1716db4,0x110201010001,[.raw 2 0x35fddfd 28 0x12f0241370f350f332831282e0327141d041a1a1806140a12018217]⟩,⟨2,0xc8f6b8f90124fa6d37a82,0x110201011001,[.raw 2 0x35fdd7d 40 0x1330131012f06323d03f43c04a63701af3504a632643006872e072a0d276e1d01b41832140bdc19]⟩,⟨2,0x9528f47127977af2ac986,0x2110010001111,[.raw 2 0x35f7f55 10 0x13d0131012d06013202]⟩,⟨2,0x1f31524dd13fa90d55b966,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53a0f360a350533052e0221021d06181411012d02]⟩,⟨2,0x23ef7a8a0e598ae72e9c70,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x51c671491d3c730b4bd5c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x51034abdcefd681def1722,0x1101001010012,[.raw 2 0x177ddf7 16 0x135020138013601330131012e02240c]⟩,⟨2,0x12b8ef8ce302eb1b5251aa,0x1000210101110,[.raw 2 0x1ff7757 8 0x13702012f020904]⟩,⟨2,0x26d9f3527c7d46e23e8d2a,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d02053a0f360a350533052e0221021d06181411]⟩,⟨2,0xebb8a3e62dfeb2032d44,0x110110201110,[.raw 2 0x35d7f57 16 0x13c013903330231012f012e0c013402]⟩,⟨2,0x8e276e04d0c9661285850,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,0xd7e4dd3aaf51b49560160,0x1020100101100,[.raw 2 0x1fdf75f 8 0x136020138020104]⟩,⟨2,0x7d7e67429f8df8cc96332,0x110101201110,[.raw 2 0x35ddf57 21 0xa360a3505330531052e0220061e021d0f11013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16203.length) := [(0x1904e72bc1b59bdbe46730,3,38),(0x24f90937192bd53a018cec,7,39),(0x49b62390659cf8eccdabb8,13,46),(0xea9db17cd39fd128d77502,13,54),(0x4f8e243df3f380f0140a3a,14,49),(0x18913f24871dd39f2d411c,14,57),(0x3529c9144dc7a8b3252ce2,15,49),(0x1603bc43188ba54b5e49fa,15,53),(0xc716337905ed1d90e7cffe,15,61),(0x189c9fadaa72072ca39fc4,17,60),(0x38e914c6c77a98cf0b6ab0,18,57),(0xab72ad7e6f9edbdd255d20,19,59),(0x9fa8d2b9fc780bac212cb0,22,49),(0x4d64c15fedc446cc0593e2,22,57),(0x9e9cf5868884bd8a00ecce,22,59),(0x3d7d71aab877e59bff50d6,23,56),(0x9bd33a74611c04042aae6,23,58),(0xe24d3a499f29d4bc98e0,24,24),(0x46aa49897d74409fcc02a,24,39),(0x1552501579477c5332fc7ee,24,54),(0x2130e5c724a71513ea6148,25,43),(0xa912fc43468759b9323f48,25,46),(0x1228f54454d2199623c0bfc,25,52),(0x8545acccdd9bfbbbd29c52,25,54),(0x700eb2b894501e184393f6,25,56),(0x33299f633f2fc28e051e4a,25,62),(0x8d9be3edf8d4712d6b26c,26,59),(0xee4c3ea33ec0d12c8bc012,26,61),(0x725850a2b589d7d4ffc06,29,39),(0x5e6df6b9dcab8ce0d6fe6,29,40),(0x220b674717301f2901157e,29,44),(0xa73c6345ca02e678e407d8,29,50),(0x594184289eabeb8e7421f4,29,51),(0x140b9b11fe4e107c0ff94c,29,52),(0xf4ec7f2736211d27860,29,54),(0x2711f81a9027f9121c2820,30,46),(0x575fff03606896601564d0,30,54),(0x90da4430588ec6f68cb930,31,45),(0x3069bfb0a3378959827572,31,60),(0x75a5505812a4186a9786d0,32,47),(0xcbeb88ce4da21985b07bc2,32,54),(0x2c4c792276c580c4f1b9a,33,44),(0xca838cab4db4e3ffaf64a2,33,53),(0x3f7c281d27f72185a3426c,33,60),(0x2c12877e35afb725da4944,33,61),(0x16899bca322000618fa426,38,46),(0x26d8bf9bf7f9d85d0739ce,38,51),(0x1070a0d2203a10c731e8b5,39,46),(0x10644fb2aca9ac1c135fed,39,51),(0x13d9bede24b3eaff621d8d,39,55),(0x1ff73eadd3ab9db9ab8b94,39,57),(0x168955a95ca4aa36790123,40,49),(0x884900b77ddbb3f4ed095,40,56),(0x93bdb239c1b166951e125,41,51),(0x8279f8d110103f013842e,41,61),(0xcef2614473de6f9464173,42,49),(0xa958e768bd6c71306a478,42,56),(0x693d26d27c4bc6a41f383,42,57),(0x107d382c86a40774cbe2a13,43,43),(0x2d5b0d4ba276bc3f4bfaf,43,56),(0x2ecc83127d9bd272c6f5d6,46,56),(0x6ada3f8db246c20eea4d23,46,59),(0xc0955a707649f3cb16c4b6,52,56),(0x49150b00fce28e479228d0,53,53),(0x1df3e56a1b259efda3a893,55,58),(0x11216a6154755fc578e12a2,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16203

namespace W113Vega13.C00.N16204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x449f8f56e96abb2aa79375a,0x110102001110,[.raw 2 0x35dff57 10 0x13e0201380137013406]⟩,⟨2,0x1284703cd9607ff8bba1566,0x110201001110,[.raw 2 0x35fdf57 40 0x13e0204a63d01fa3c7d3601fa3106a02f05a32e01af2b03290728642401aa1901dc185017079d1b]⟩,⟨2,0xc2c93beebfcaae5e5a945e,0x1001010110201,[.raw 2 0x1f775fd 25 0xa3b053405310a2f0a2e021a02180212020f020e1415013e02]⟩,⟨2,0x4342ae7f7051275a0608d66,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380137013406013e02]⟩,⟨2,0x7cfd99697194b519b736b0,0x1000110111200,[.raw 2 0x1fd757f 16 0x13a022404013e013801360135012e0a]⟩,⟨2,0x48f969b4d05b3adb5b8890c,0x1001010111200,[.raw 2 0x1f7757f 28 0x13a024b3e1e362d351e314b2f3c2e0f2c022a1e240821061b018c17]⟩,⟨2,0x1ab94ae1afd5d03040fa944,0x120100111100,[.raw 2 0x37df55f 12 0x13e013a012f022208012b02]⟩,⟨2,0x5aaa906e5c9a4d0db9e470,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380137013606013502]⟩,⟨2,0xe76267ecc0c6cb38db0e78,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x18009068efbf752e45c4848,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x2919e1f75ceadecffc26e94,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0131012c06012b02]⟩,⟨2,0x145802a31469c2d9b1294f4,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013a020104]⟩,⟨2,0x2843f8216f9e437b69b3ae0,0x120101010001,[.raw 2 0x37dddfd 32 0x12f020a3d4b3a463905380f3650336431142e0a2b03271423201d0e16018c1b]⟩,⟨2,0x11fb460c40f58d76cb22910,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02053e053d143705350a310f2e0127061d021a08180217021402122d1b]⟩,⟨2,0x3e83cf7648f359f939fd11c,0x110101010002,[.raw 2 0x35dddff 28 0x12f02053d053a0537053505340a335f315a2e03271a1a1e1201a517]⟩,⟨2,0x1ecc6383c4d1638c3acfc28,0x1101001010012,[.raw 2 0x177ddf7 16 0x135020138013601330131012e02240c]⟩,⟨2,0x1acc5b52d069fa3acf1a5a8,0x1021010101110,[.raw 2 0x1f77757 32 0xa3d4b3a463905380f3650336431142e0a2b03271423201d0e16018c1b012f02]⟩,⟨2,0x4a5f06a1223ddcddcfcc354,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13402013e01380137022208]⟩,⟨2,0x25e6d1f70213ef8c8706d80,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x13402013e0138013706]⟩,⟨2,0x3a1ffdaf157c78291a13c0,0x1001010100112,[.raw 2 0x1f777d7 27 0xa3d0a3b0a370a350a3414311e2e012a021a371301330131012f06]⟩,⟨2,0xf19d90ecee39c48db52138,0x1000210111100,[.raw 2 0x1ff755f 16 0x13a022404013e013d012f012e012b0a]⟩,⟨2,0x14ef5b3db0dc12b42dcf864,0x2010010001111,[.raw 2 0x3df7f55 15 0x13102013d01350132012c0125030b]⟩,⟨2,0x2c5514406c4d55f8ec4afa4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0xf4fbb955bc92ceab9a634c,0x1020100101100,[.raw 2 0x1fdf75f 8 0x136020138020104]⟩,⟨2,0x25d2aa2a66d934440b62aa8,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d02053a0f360a350533052e0221021d06181411]⟩,⟨2,0x1e6e6188f7249bec83735c,0x1100100111200,[.raw 2 0x17df57f 18 0x13d0131012c06013e013801320131012e0a]⟩,⟨2,0xadddabb933089db56dfc48,0x10110101102,[.raw 2 0x3dd775f 16 0x138013601330131012e02240c013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16204.length) := [(0x3461b8c6f9fd72ad1a4d34,3,38),(0xb8875ffc1e79ea874d9b4a8,13,46),(0xedda684995a941c3c7edb80,14,49),(0x69fa848259ae3c63ac619e4,15,49),(0x163991d865c9cc83f7e05890,15,61),(0x70aed708bc1d78913671a84,17,61),(0x5e3684ba9097b575a0a39cc,18,56),(0x1d6a3ca14185c0d43b395ec,20,57),(0x1d6f08f8fbce3b52aa40624,20,59),(0x9c08039d51ae328d4a6cd8c,22,49),(0x3f44a20b72c9d9f27287cd8,22,57),(0x1baa1edcb6eef62585c0640,22,59),(0x5bc802b1d616356518fb76c,23,56),(0x1b9a7bb4443bea641fa4cbc,23,57),(0x49d36f311279dfbb30e49c0,23,59),(0x64b9adc63b60addb65fb7f8,23,61),(0x77c55ea468796b0e48e968,24,39),(0x291131818a32ea7b1e47c0,24,40),(0x1855f54fd69245082bfb10,24,46),(0x328c720dd16e8d21b1ee53c,24,54),(0x86a9180d56700e08e69268,25,40),(0x4248895579627f2232b81f0,25,46),(0x120cccb05df92aeadf6ef3c4,25,52),(0x3645da40f38ddec4609a1c,25,54),(0x229d31de4148105a82c48ec,25,61),(0xd2c359a0bc5ca7e2ec548f0,26,35),(0x5d872d12450f349be3c67c4,26,49),(0x78f3d3efdaabc6686dd91a4,26,59),(0x1222d8643df8d71692bc2474,26,61),(0x69154378aa75c2a199c28c,29,39),(0x2e1562b27bb1b19e3c77cb0,29,51),(0x1335a3eec7bc15ed8a98930,30,61),(0x3a902a9f9ac1580c0bd108c,31,49),(0x4533ce085b3c842801db7ec,31,53),(0x8bccff7c6efbb42c120f640,31,56),(0x5c13422cc7023108358b11c,32,62),(0xd4cf14b057cc90de4acc7b2,33,47),(0x772554ced4858d5d3640c,35,41),(0x1b65edbb956a4a2c8826628,38,46),(0x2f33b46efe479398f2c2fc,38,47),(0x83250fd54d4a0be5141caa,38,49),(0x4ee355edcbd8e0ad4090d6,38,54),(0x122743455db87c97d7e56a0,38,61),(0x1a0c648797d40fd3f56915c,39,46),(0x268aafef50765001951cd1,39,47),(0xd20a7e4bef2dbc694b5372,39,51),(0xcf2663e2168b5d3e0c66be,39,56),(0xa0121dfdcc915cd12a0878,39,57),(0x14706cf1fc8b4b996fc40ad,39,62),(0x4ea0936875bb0e6c28316,40,40),(0x1a2f2d410cf51db2b67b6f2,40,43),(0x13cff9887fbb0a8ee084426,40,47),(0x6e655d86b54f90560c7e04,40,49),(0x29aec92dc421bb5cda18e,40,56),(0x90517069e323c6815c43c8,41,46),(0x3a042f28e19d4281733fba,41,47),(0x1ea9edd8292c04840f56b6e,41,59),(0xef381b210e7e964a3251b4,41,61),(0x89df51e2970a87eef032b8,42,49),(0xc7146429eb121620a7833c,42,57),(0x39a45a703c55c6abb6b0a0,42,59),(0xaac1c52ed6ac5c3196db33c,43,43),(0x18ad306cf06fd2cada532ce,44,60),(0x1070cdfbfe8b12cecb39554,44,61),(0x1ea8439c9ea75bad563ebb50,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16204

namespace W113Vega13.C00.N16206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,3438,0x1001010101112,[.raw 2 0x1f77757 25 0x53a0537053505332331232e0127081a02160c124115012f02]⟩,⟨2,29015,0x1001010100112,[.raw 2 0x1f777d7 31 0x1e3e053c0537233437310530412e012a0a180a1302127d1701330131012f06]⟩,⟨2,0x1f890,0x1001010111200,[.raw 2 0x1f7757f 23 0x13a02053e053d0f360a35052f052e052c061f041d1413]⟩,⟨2,52187,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02012f020104]⟩,⟨2,42549,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02193a0f39053614331e31052e052b01270a230a220a1d02162819]⟩,⟨2,23844,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053a0537053505332331232e0127081a02160c124115]⟩,⟨2,360,0x110101011002,[.raw 2 0x35ddd7f 31 0x1330131012f061e3e053c0537233437310530412e012a0a180a1302127d17]⟩,⟨2,44451,0x1001010120100,[.raw 2 0x1f777df 12 0x13b0201330131012f020108]⟩,⟨2,0x34363,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x1cf6b,0x110112000110,[.raw 2 0x35d7fd7 14 0x13d013c01330601340133013106]⟩,⟨2,23937,0x110112001110,[.raw 2 0x35d7f57 12 0x13d013c0233013108013402]⟩,⟨2,48196,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380137013606013502]⟩,⟨2,48362,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53a0f360a350533052e0221021d06181411012d02]⟩,⟨2,14127,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,19488,0x1110010001112,[.raw 2 0x15f7f57 16 0x131020b04013301320131012f012e0a]⟩,⟨2,34944,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,29927,0x1020010001111,[.raw 2 0x1ff7f55 35 0x131024b3e4b3b01c8397d387d3601fa334b32322f4b2e07280327462001961d03f41b]⟩,⟨2,6118,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,49921,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13e0131012f06013302]⟩,⟨2,10121,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13402013d013c0233013102220a]⟩,⟨2,57353,0x110110201110,[.raw 2 0x35d7f57 14 0x13d013c0233013102220a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16206.length) := [(1807,0,0),(3824,0,1),(4257,0,2),(4064,0,3),(4195,0,4),(4120,0,5),(3338,0,6),(3943,0,7),(4218,0,8),(4078,0,9),(3936,0,10),(4147,0,11),(4751,0,12),(1769,1,1),(4493,1,2),(4076,1,3),(4089,1,4),(4224,1,5),(3494,1,6),(4397,1,7),(4176,1,8),(3774,1,9),(4374,1,10),(4145,1,11),(3727,1,12),(0x293402,1,54),(0x2bd80e,1,62),(2188,2,2),(4069,2,3),(3812,2,4),(4184,2,5),(4501,2,6),(4314,2,7),(3666,2,8),(3791,2,9),(3693,2,10),(4192,2,11),(3350,2,12),(2016,3,3),(4093,3,4),(3999,3,5),(4042,3,6),(4019,3,7),(4061,3,8),(3994,3,9),(4050,3,10),(4049,3,11),(3969,3,12),(0x1c818a,3,34),(98792,3,40),(0xad833,3,49),(0x180f33,3,56),(0x4450dd,3,57),(0x525b8,3,61),(2096,4,4),(3743,4,5),(4225,4,6),(3710,4,7),(4109,4,8),(3851,4,9),(4107,4,10),(4228,4,11),(4318,4,12),(1890,5,5),(4832,5,6),(4340,5,7),(4059,5,8),(3930,5,9),(4448,5,10),(3968,5,11),(2951,5,12),(1315,6,6),(4247,6,7),(4128,6,8),(4322,6,9),(3636,6,10),(4131,6,11),(4905,6,12),(2186,7,7),(3822,7,8),(4219,7,9),(3749,7,10),(3928,7,11),(3532,7,12),(0x4c9f6,7,49),(0x15471e,7,53),(0x91ea3,7,54),(1974,8,8),(4272,8,9),(3786,8,10),(3932,8,11),(4483,8,12),(2091,9,9),(4750,9,10),(3633,9,11),(3399,9,12),(1548,10,10),(3729,10,11),(5319,10,12),(2311,11,11),(4190,11,12),(0xd580d,11,35),(1738,12,12),(0x2fc3e,16,49),(0x91253,24,35),(0x1be35,24,49),(0x4c74e,24,58),(0x2fcc9,24,59),(0x1ca01,25,54),(4728,29,39),(26295,29,40),(0x2119c,29,56),(0x484c6,30,49),(0x3f5cb,31,35),(86798,31,49),(0x2b829,32,51),(0x25a799,34,51),(0x12b808,34,54),(0x1b441f,34,61),(0xb6342,35,47),(0x5a132,35,51),(0x246bde,35,53),(0x1516e1,35,56),(0x6513c,35,60),(0x24b092,36,54),(0x76574,36,56),(0x15aa83,36,62),(2583,39,56),(33,39,59),(41339,40,46),(15436,40,49),(17938,40,53),(17905,40,58),(22693,43,56),(0x10b5e6,43,59),(3565,43,61),(13026,46,55),(0x1b9e68,46,57),(0x3c7a7,46,60),(0x545d2,46,62),(93365,47,62),(0x591f9,49,49),(22337,51,52),(0x2f99e,53,53),(59739,53,55),(39743,53,61),(0xc5d23,54,55),(0x128fe9,54,57),(0x118b8e,55,56),(0x16b8c6,56,57),(0x34c13,56,61),(0x75430,57,62),(76628,58,58),(0xfaf30,60,61),(0x36229,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1187,![1,-13,-25,0,-4,-1,-4,-1,10,28,18,-40,10]),(1421,![1,20,0,0,-14,-16,40,9,-2,6,2,-12,-30]),(1997,![25,-22,-24,0,7,13,-5,7,-3,13,2,-40,-3]),(2286,![34,38,-24,0,-7,-4,40,-17,-22,-2,-23,4,0]),(994,![15,-14,-20,0,23,-17,-14,-30,8,-16,10,16,40]),(1102,![15,-13,-7,0,-1,-20,22,0,12,-23,40,7,-38])]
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
theorem conclusion : AffineWireTree.Solves t16206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16206

namespace W113Vega13.C00.N16207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x28eb9490129e889bdbe,0x1101001010021,[.raw 2 0x177ddfd 16 0x13502013e013c013902330131012e0c]⟩,⟨2,0x1eff7475e018e958c10,0x1101001020011,[.raw 2 0x177dff5 21 0x13502033e023c023a01390233012e012d02220211]⟩,⟨2,0x15872876a70c3aee1f8,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x1b4e8e0505aee2aa118,0x1001010111200,[.raw 2 0x1f7757f 27 0x13a02053d053c14360f350533052f0a2e052d052c061f041d1917]⟩,⟨2,0x88ec09fafb83b806be,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013a02]⟩,⟨2,0x5c22d3d84c1a66a568,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02012f020104]⟩,⟨2,0x12d8155e2078656b3c0,0x1110010001112,[.raw 2 0x15f7f57 25 0x131020b043c3e053341320a2f5f2e192c01280a1d0c127d13]⟩,⟨2,0x14f81e2eae47b6dce7a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x1e2bce2f212e517a70,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380137013606013502]⟩,⟨2,0x2efc033bac9e0df381a,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13402013e023c013904330231012e012d02220211]⟩,⟨2,0x3651edbb47a6d04d778,0x10110101120,[.raw 2 0x3dd775f 16 0x13e013c013902330131012e0c013502]⟩,⟨2,0x27dad50f35cb7b9d234,0x1001010120100,[.raw 2 0x1f777df 12 0x13b0201330131012f020108]⟩,⟨2,0x26d6262db0cd7e53758,0x110101000211,[.raw 2 0x35ddff5 27 0x53d053c14360f350533052f0a2e052d052c061f041d1917013a02]⟩,⟨2,0x1459de67fba3bba7418,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013a020104]⟩,⟨2,0x32d44012b9f0034ac06,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053a0537053505332331232e0127081a02160c124115]⟩,⟨2,0x24dd8ec6396ef5ec4ca,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53a0f360a350533052e0221021d06181411012d02]⟩,⟨2,0xe1d03e8aeb63925e7c,0x2010010001111,[.raw 2 0x3df7f55 10 0x13102013c0134013306]⟩,⟨2,0x10693c08cb873a589fa,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x11c0d13c6113774b9ae,0x1010012000111,[.raw 2 0x1df7fd5 30 0x1e13d193c4b36643532347d310127042601c8241e191e0e02c517013302]⟩,⟨2,0x11f815956bc81f7f428,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0xbf74d334edd4fbc30e,0x110112000110,[.raw 2 0x35d7fd7 14 0x13d013c01330601340133013106]⟩,⟨2,0x40fed21e246d2f85ba,0x10110201110,[.raw 2 0x3dd7f57 18 0x13e013c013902330131012e0c0134020b04]⟩,⟨2,0xce5d3f557efe78b470,0x110110201110,[.raw 2 0x35d7f57 21 0x13e023c013904330231012e012d02220211013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16207.length) := [(0x1504f042fa8baac0ff0,3,40),(0xfb709a395cd6b24954a,7,54),(0x34cf3259ebf0c781b94,11,15),(0x5bf51123a6c4726bb58,11,16),(0x45dc512142c7080d0f24,11,35),(0x2fbe34acd04aabdf54a4,11,57),(0x4a52168cfd0cec3a27e,13,49),(0x4fbc5ec8b6521b5fb16,14,49),(0x3721f673107c1d27d00,14,57),(0xfc7a1ad74b70ac0254,14,62),(0xab148ab177085dec800,15,49),(0x58bb6d467b03b1e78e,16,49),(0x24be4b54a055d0bdf3a,16,51),(0x70e6554a01d158ae57a,18,57),(0x80a7802045596803910,20,56),(0x5d8ca2be20786ba29dc,24,35),(0x218aee3e62f2365bf40,24,54),(0x2476892771c8e433940,24,56),(0x5f07604254ceb221280,24,57),(0x1211a902e5eb07eafd42,24,59),(0xa88d91e7ee3ee5b249a,25,53),(0x2277617fe01b2b0980c,26,49),(0x39b7db3939c5af546b4,29,54),(0x1e4def9e892a50d4b22,30,51),(0xf0d6c88b35a0075a7f0,31,35),(0xd424788d198cbb0aa4,31,61),(0x654ca31369159a7bfa8,32,51),(0x8dc1e88ea0f1985626,34,40),(0xe05a6d963cbc72e8116,35,46),(0x152d3449d963aa4cfa66,35,49),(0x2629f21561c7656de6d,39,46),(0x19512bed4b128be622e,39,51),(0x1319da8cefba5279bb7,39,57),(0x2b300bcacb196a8d02,39,59),(0x1bdae772bf6b3a1f53a,39,60),(0x2a038e268381ed421ed,39,62),(0x1db261cca1c0dc9bf58,40,46),(0x11b963b6cb8db95fa5c,40,51),(0x82c98d5b7659b1b9da,40,56),(0x68a795011e69a221c8,40,57),(0x7ba0fe4d3a9dd724ef,40,58),(0x1b30051b31ba3243e5b,40,62),(0x7fbd34c9766c708c7e2,43,43),(0x37bda4bbd19330af16e,43,56),(0x35ef5182f474b34fe23,43,62),(0x6b66bd90a8dad52281b,44,46),(0xae33d2ed4bbe09563cd,44,51),(0x1500f68fcac6e6fd3581,45,45),(0x12c54c9814c62cef6951,46,52),(0x33f61b71b09bb82b7fd,46,55),(0x319fd3bbd592c78ffcba,46,57),(0x1a34c3ad3f4674d0e3,46,61),(0x191b5194d21d73ce2c19,46,62),(0x23b01457537bb33627c7,47,47),(0x974d6eb7f2d5530c5e,47,53),(0x2c54d07ef6fcab80c13,49,49),(0xde4ada08ad061bf2e6a,50,56),(0xabf676ce6a054bb8b99,51,54),(0xef3f210c9035cde82fc,52,53),(0xfa8288b6dde775d58ac,52,62),(0x34710e096c48abe6330,53,53),(0xc746134ae8607302ae9,53,59),(0x24a948b2aca487e5a5aa,54,55),(0x1613b68718997e23455f,54,57),(0x138acc46940bf93be9f4,54,60),(0x27f5e3865a64bf87c76e,54,62),(0xd69b33574edf02b18eb,55,56),(0x2fcb932917058b74ee6,56,60),(0x87629e8478c35a96165,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16207

namespace W113Vega13.C00.N16208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x52d25,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x2d0d9,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53a0f360a350533052e0221021d06181411012d02]⟩,⟨2,0x23bf2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02012f020104]⟩,⟨2,0x1f2e9,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020704013502]⟩,⟨2,0x2678a,0x110101001211,[.raw 2 0x35ddf75 23 0xf360a350a330531052e052d0221061f021d1413013b02]⟩,⟨2,7582,0x1010012000111,[.raw 2 0x1df7fd5 10 0x131012c012b06013302]⟩,⟨2,36928,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d02053a0f360a350533052e0221021d06181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16208.length) := [(819,0,0),(1843,0,1),(1608,0,2),(663,0,3),(1424,0,4),(1568,0,5),(1696,0,6),(1358,0,7),(2060,0,8),(1750,0,9),(1523,0,10),(764,0,11),(1191,0,12),(0x7ccba,0,60),(1188,1,1),(1783,1,2),(1630,1,3),(921,1,4),(1391,1,5),(2395,1,6),(1215,1,7),(1701,1,8),(1305,1,9),(1458,1,10),(0x151aa5,1,11),(1044,1,12),(0x21a35,1,39),(88132,1,40),(0x5583ac,1,54),(677,2,2),(1007,2,3),(1704,2,4),(1485,2,5),(1561,2,6),(1462,2,7),(1528,2,8),(1860,2,9),(1459,2,10),(1268,2,11),(1937,2,12),(306,3,3),(2079,3,4),(1346,3,5),(1834,3,6),(1341,3,7),(1963,3,8),(2487,3,9),(1370,3,10),(1017,3,11),(2418,3,12),(0x131c3b,3,46),(0xfe383,3,54),(0x105d89,3,55),(0x4ec329,3,59),(986,4,4),(1897,4,5),(1131,4,6),(1898,4,7),(1544,4,8),(1608,4,9),(1601,4,10),(2260,4,11),(1691,4,12),(674,5,5),(1361,5,6),(1669,5,7),(1321,5,8),(1763,5,9),(1825,5,10),(1146,5,11),(2156,5,12),(1256,6,6),(1211,6,7),(1641,6,8),(1359,6,9),(1385,6,10),(1874,6,11),(1256,6,12),(0x15cece,6,46),(948,7,7),(1532,7,8),(2028,7,9),(1669,7,10),(1558,7,11),(1813,7,12),(0xdb379,7,46),(0x147f12,7,54),(599,8,8),(1082,8,9),(1931,8,10),(1408,8,11),(1883,8,12),(712,9,9),(1707,9,10),(2540,9,11),(1525,9,12),(777,10,10),(1469,10,11),(1396,10,12),(734,11,11),(2571,11,12),(0x812ca,11,44),(0x65bc6,11,45),(0x493e77,11,47),(0x114e33,11,49),(0x51f662,11,55),(0x244f5b,11,59),(0x215ea0,11,60),(599,12,12),(0x3a621,13,60),(0x5cc13,14,57),(89340,14,60),(0x279a0,15,60),(0x79f08,16,47),(0x214cc,18,57),(0x77eea,18,60),(0x32a69,24,34),(0x9342c,24,57),(9338,24,59),(0x24944,27,60),(31489,29,40),(0x65362,29,60),(67910,31,34),(0xc4ed0,31,47),(53744,31,60),(6110,33,40),(9546,34,39),(0x2e6809,35,47),(0x8ccf7,35,49),(59621,36,46),(0x3b9cc,36,47),(0x61978,36,49),(0x1fdc8e,36,60),(0x1945d,39,47),(13738,39,57),(318,39,59),(56288,40,49),(19067,40,57),(25082,40,58),(22341,40,59),(0x63013,43,46),(0x6f7aa,44,49),(0x85844,45,46),(0xa2cd1,45,49),(0x19dbd7,45,53),(0x40fba,46,51),(0x5f88d,46,53),(67775,46,55),(0x208820,46,57),(0x122292,47,47),(0x12a2b0,47,53),(0x4257e,47,54),(0x4e370,47,60),(0x3026d,48,60),(0xbb986,49,54),(0xadd1c,49,55),(0x100601,51,52),(0x11e82a,51,59),(0xafec0,53,53),(0xa4689,53,56),(0xfd30f,53,57),(0x53a08,53,60),(0x25963,54,56),(0x6e5ff,54,57),(0xf0f6a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(642,![11,0,13,36,-14,6,-7,-16,18,-40,6,-22,-7]),(3863,![16,26,-6,15,-9,0,13,0,-20,-7,-12,40,1]),(2295,![7,37,-18,13,-22,-13,40,12,-23,10,0,34,-9]),(1393,![7,-15,4,40,-30,5,2,23,7,-24,39,-23,-33]),(824,![35,22,7,-40,-16,-2,-7,1,-9,2,-1,-27,-22]),(1222,![16,-7,-6,5,13,-27,-3,9,-40,-3,25,-18,38]),(2352,![7,40,1,2,-19,-6,32,-22,3,-12,-17,11,-11]),(328,![10,-13,16,40,-10,9,-5,9,-2,-23,10,19,-20]),(174,![6,-3,2,-6,-11,1,-2,-8,22,-17,13,-40,-17])]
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
theorem conclusion : AffineWireTree.Solves t16208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16208

namespace W113Vega13.C00.N16210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x189b62a04ebfd4638,0x1000110111200,[.raw 2 0x1fd757f 10 0x13a022404013c020904]⟩,⟨2,0xf353b1486390a340,0x1001010111200,[.raw 2 0x1f7757f 23 0x13a02233c053b0a361e240221021d081b041804133213]⟩,⟨2,0x84b2b30cea068ee8,0x110101000211,[.raw 2 0x35ddff5 23 0x233c053b0a361e240221021d081b041804133213013a02]⟩,⟨2,0x1b34c451e5feee8f0,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013a02]⟩,⟨2,0x243aee396e6170818,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053a0537053505332331232e0127081a02160c124115]⟩,⟨2,0x7e9ba2b263ce220,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104012f02]⟩,⟨2,0x42613f1408b18c40,0x1021010101110,[.raw 2 0x1f77757 29 0x193a0a3905360f331e31052e052b012714230a220a1d02142819012f02]⟩,⟨2,0x39e8eccd4f1dd65a8,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0xd1aa9df3fd383ec8,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020704013502]⟩,⟨2,0x35df3bec918a65e60,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d02053c0a3605350533021d021a06180f0f]⟩,⟨2,0xbeece0b0b573580,0x1001010100112,[.raw 2 0x1f777d7 38 0x32393237323601963519344b3101fa2e032a02281e180a120a0f0a0e02c51b01330131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16210.length) := [(0x65aeb3f83b65aad0,1,39),(0x2eadd24f43448978,1,40),(0x74e2a1d56fb973e90,11,35),(0x2e743ad623afc51080,11,47),(0x4ce0cc582f4379fe90,11,58),(0xc85f304fad2b69ef8,13,60),(0x3fccb1795ee35f838,15,59),(0x109f3474f7e0cb62,16,59),(0x4e4b5afe7e561cee0,16,60),(0x63a139aa99cb63760,18,51),(0x997529ffec03cc88,18,60),(0x168ef7b8769d5109a,21,59),(0x1207293fcf6385480,22,49),(0x805bc7a321f439e88,23,56),(0xc96d2f9e5eac517d8,24,57),(0x110062031e36e6f8,25,39),(0xee055c2ba700a190,25,53),(0x4808588daca42f620,25,59),(0x56cb8c000d71906a0,25,60),(0x2c205f6c8f4bcc310,26,35),(0x977c41c0ee3110d0,29,39),(0x69d44a871738fbd8,29,40),(0x14307463b3e132468,29,54),(0x22db4af0346ee9b70,30,46),(0x3c9eefdbda7ce757e,30,59),(0x34634a30b8ba7a500,30,60),(0xf223b924f05117f30,31,35),(0x37c769da3372effea,31,59),(0xeed93dd12bba7018,32,59),(0x2ef31a8fd52da0f40,32,60),(0x64f245f28365fb608,34,44),(0x151e33147436dc98b0,34,47),(0x64f245f28365fb608,34,49),(0x151ca8f4de74dc1dc0,35,35),(0x2dcb895ae6a7ecd68,35,44),(0x1cc44539f8057fdf98,35,46),(0x48f9e16e27a2bae418,35,53),(0x2aaa29d3159290f3e8,35,55),(0x44d04a60ea1525c0,39,46),(0x2a23edba2adbffa4,39,49),(0xb41bf1830260ddc,39,53),(0x78a1ca354f518588,39,57),(0x49484145482a41d4,39,58),(0x561aaf1ccaed8904,39,60),(0x1698b44522387780,40,49),(0xa725dedf5b50fbcc,40,53),(0x3a4d839bc3bc9b60,40,56),(0x28ab058ab71f117e4,40,57),(0x2570fdbf685646b4c,40,58),(0x2776de7c7253ea8d0,40,59),(0x35fb7f5778557a78,40,60),(0xb7ecd258fc2a70c,41,60),(0xd8c2fdf0ee835927,42,59),(0x42697edc2e067638c,43,46),(0x21c143a805ed0f520,45,46),(0xbfe48775424a7e38c,45,53),(0x1524daa49292f4a64,46,46),(0x56f1b83da9e23e95c,46,49),(0x7b70f7c33ee72a4f4,46,54),(0x10af0195d9e3a04a60,46,56),(0xf68210562244767b4,46,57),(0xa45e7c6350ce1e92c,47,47),(0xb043ae368cb6d4f0,47,56),(0x6b59590110e01245c,49,49),(0x60937b4968612f03f,49,59),(0x2d961c7970b08cc10,51,53),(0xa23027419852781c4,51,54),(0x10f95f48f6cf0f9d8,51,55),(0x14348517fea710bfb8,52,56),(0x2530d666d218193e8,52,57),(0xe5a35db5b1d3639bc,53,53),(0x181972635a8aed434c,53,55),(0x6abb0ddbc816b460c,53,60),(0x17525383458c218164,54,57),(0x7913c5f6233079abc,54,58),(0x520c1b5cbe8cbede0,55,56),(0xb95ca81ea2ec8d9c,57,59),(0x13618edc41fcc6fd4,58,58),(0x11eed507795c55e008,59,60),(0x122db9b27e382d050c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16210

namespace W113Vega13.C00.N16212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x21dccfeb971d87c48,0x2001001010011,[.raw 2 0x3f7ddf5 12 0x13d02013801370136020b08]⟩,⟨2,0x4821243248ac76944,0x1001002010011,[.raw 2 0x1f7fdf5 14 0x13d020138013701360133012d0a]⟩,⟨2,0x1fd6b3dd7595899c8,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x1e00feff13da83218,0x110101000211,[.raw 2 0x35ddff5 10 0x13b0130012c06013a02]⟩,⟨2,0x25c8cb88ac3ace3bc,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013a02]⟩,⟨2,0x37629ac38bd4a9d44,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a02013b0130012c06]⟩,⟨2,0xadc47daae39ba95c,0x110112101100,[.raw 2 0x35d775f 14 0x138013701360133012d0a013d02]⟩,⟨2,0xc1487f3c6dc4c530,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xd0d387864b10265c,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d02053a0f360a350533052e0221021d06181411]⟩,⟨2,0x2081bef4211f61adc,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53a0f360a350533052e0221021d06181411012d02]⟩,⟨2,0x10e5a0ee359050200,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x1506bb51366923a4c,0x1010010001112,[.raw 2 0x1df7f57 34 0x1310232357d33193201af2f03c22e02c52c022a0d283222781d0a1801961206eb19]⟩,⟨2,0x2c176068af507d2c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b013a013206]⟩,⟨2,0x7684f74e989a4e7c,0x1110010001112,[.raw 2 0x15f7f57 31 0x131020b040f3d053c0a3b05380a360a330f32192f232e0420021804172819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16212.length) := [(0x35809fe4ba6f25c80,1,39),(0x358c304c2549b8f9a0,1,52),(0x536e20b1fae4540060,1,54),(0x260564813380aa7c8,4,40),(0x1a83bbfd1f7952d100,4,54),(0x3045217ecdb0b8e0,11,15),(0x8383cd9f6b034debc,11,16),(0x5186fa2c987db724,11,18),(0x1a12a6a49b22516578,11,26),(0x26b9016da5e153964,13,46),(0x9a3f2c012078c6710,14,57),(0x120496391c5e4580c,15,49),(0xb86e003cc6c11568,16,46),(0xec2242b64a49c6e8,16,49),(0x6d999b92615e39360,18,57),(0x1b99b26f347759ea2,20,56),(0x1aae013044243950,22,49),(0x5339c00147003fe40,22,56),(0xb1f1767167ebc991c,24,56),(0x2a558b9a4b7dd3c48,24,57),(0x82161c57df3230a84,24,58),(0x7e647d1f2a6c099c8,25,46),(0x27861100952cdee56,25,56),(0x4bb77da608c7de390,25,59),(0x136a1ab42095e1774,25,61),(0x243028c437fe99ff8,26,49),(0x2df75d843b012d706,28,56),(0x3f09f3b6021996ed4,30,46),(0x1997575bd43ae59bc,30,51),(0x1effc2f4e527d6bea,30,56),(0x95fd66ccf5bfce668,30,59),(0x3fa5927f7ee60f350,31,35),(0x11e78787d2f9d01cc,31,45),(0x231bade6a582a6e3c,31,59),(0x6d367835c791fb856,32,56),(0x19f0d99eac3b77140,32,59),(0xe0de6bf82151c1368,33,35),(0x1bc3074debc62c7dc,34,40),(0xb92fc26ace711aa1c,34,54),(0x8b4e28704520d28ac,35,46),(0x8993a3100e78c694c,35,51),(0x27e2d2093f3e7802,38,46),(0x702b98175d84372,38,56),(0x98d5d44baf25d27a,39,46),(0x98d5d44baf25d27a,39,47),(0x6f1288d7c3a63991,39,56),(0xb0c66cdc047d0c3e,39,60),(0x4482c84658c9e99c,39,61),(0xa1f242c1fd716608,40,46),(0x104e41c3c6b94ee60,40,47),(0x3de70ededdaaeed8,40,51),(0x9eb74d7a0507f0cb,40,53),(0x2cbbe782fcdf73d2,40,56),(0xfb29d54e42b85ece,40,58),(0x1667119a366402d86,40,59),(0x190655628dd11e43d,40,61),(0x80c49f2e98de5516,41,46),(0x462855af323e4dc2,41,49),(0xbe69559a2d7322d2,41,56),(0x882607da0d1bfe6e,42,59),(0x1d04f0fd0d6f3c37a,44,45),(0x15fd751e72ac80c30,44,51),(0x3f326a36b46dd28,44,59),(0xeff62de599eff32b8,45,45),(0x4070ac1cf5b30ce4,45,51),(0x2028a06c835a0397fa,45,59),(0x8be85dcf3c51d341c,45,61),(0x6a40ea1afacb683f,46,56),(0x1133cab64c02a735f0,46,57),(0x23a3858b7638df346,47,54),(0x1161dff8d9ddac4f74,49,49),(0x3c63260dea0f4ef26,51,57),(0x1deb0532396b0d9de3,53,53),(0x5e0a1328a342354f6,54,57),(0xc1312d78942443d04,54,60),(0x5c4976e6995f3570e,58,58),(0x14d03b9bbcbeb1468,58,60),(0xce94bc9961a47d95f,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16212

namespace W113Vega13.C00.N16213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c7047b2f865f3476c,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013a02]⟩,⟨2,0x219fb492e2c6aa7cde,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x1fbaa39a6743506e7e,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013d02]⟩,⟨2,0x5fd280a3ee8aa1365c,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a02013b0130012c06]⟩,⟨2,0x805e02b273cc2a9bc,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x134020104013d02]⟩,⟨2,0x56ebdfc64aa91ba200,0x210110101100,[.raw 2 0x3dd775f 6 0x13d02013502]⟩,⟨2,0x1c017151f3279ddf9c,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380137013606013502]⟩,⟨2,0x1c31dd9da7ffca37ea,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b013a013206]⟩,⟨2,0x2897ecae567b8b3f9e,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d02053a0f360a350533052e0221021d06181411]⟩,⟨2,0x67e58b4785715969c,0x1001012110100,[.raw 2 0x1f775df 10 0x13a0132012d06013b02]⟩,⟨2,0x1c3a5f9335771dedd0,0x1010010001112,[.raw 2 0x1df7f57 34 0x1310232357d33193201af2f03c22e02c52c022a0d283222781d0a1801961206eb19]⟩,⟨2,0x1ae4fb55d8aa91ba60,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b013a012c06]⟩,⟨2,0x13105304e64276e4c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13202013b013a012d06]⟩,⟨2,0x75f1fbf975be7f318,0x1001010100112,[.raw 2 0x1f777d7 38 0x32393237323601963519344b3101fa2e032a02281e180a120a0f0a0e02c51b013b013a012f06]⟩,⟨2,0xe8fa6d258b02c7542,0x110110201110,[.raw 2 0x35d7f57 8 0x13d020104013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16213.length) := [(0x429bbca9638e1a1b378,1,54),(0xed9da163ecf102782,3,40),(0x3f04471ebfd2bb98d04,7,46),(0x131edc311f87eaa60ce,7,54),(0x5142fd1ed1897d66c0,11,33),(0xba9b62af7af5fcb740,13,49),(0x1ac8042603f62d655c,13,59),(0x20e278e984c0625368,14,57),(0xa15f5f6c5f527f6c86,15,49),(0x84e1c3e42f2ad46f12,15,51),(0x56d8b3527ae22bf790,15,59),(0x7bbaf02a3d9c5c2ee,16,51),(0x7a5069e6540caa4b2,16,58),(0x1c7d9b883027aafd74,21,49),(0x14a08cdb84a07ab3bc,23,56),(0x6e21e81f1e9489145e,24,53),(0x15db9605a716095764,24,56),(0xc8be92fe25252f79f8,24,57),(0x7b94569eba57ccf04e,25,46),(0x1146b54772eb9525f6,25,49),(0x7ffb6a1e5e4dbf81fa,25,51),(0x27beb81b8a0cad2578,25,52),(0x46b823cde52fb619f8,25,56),(0x1133e42be181c2fb2a0,25,59),(0x6c73f003211078b7d4,26,58),(0x954af8f65c787dc00,29,39),(0x10db06c57c42b3e06,29,40),(0x3c3a588face7edaf2e,30,49),(0x7162187163d7eaa5e,30,59),(0x1a64c6fde25251d3558,31,35),(0x888214cc840d075fe4,31,49),(0xb92c985e625f7682f4,31,59),(0x9d089f38c14680122e,32,56),(0x23f3146cace33810b2,32,59),(0x458711cb018af970ba,32,61),(0x21b58a0182fbe5c97e,33,61),(0x186946b76d73fcb0bc8,34,53),(0xd71d8a1d53bcd9fb28,34,61),(0x1fd803d775621b3cbc0,35,44),(0x205cbe635741908ca4c,35,55),(0x829af78dbf4b4873,39,44),(0xd9e2d5a86fa942730,39,45),(0x4f2e13e509e3060d,39,46),(0x15bdf087d7cdc01fc0,39,55),(0x5879d3d7f206565e,39,57),(0x12b6257eff853666a5,40,46),(0x5239fe6ff74f8247e,40,49),(0x856d144fb39eb5c1f,40,57),(0x69f41ceaef32876c7,40,58),(0x505a23b79b72e7bf6,43,43),(0x12453e551c7858c6520,43,56),(0x3419146053c6b900e7,44,61),(0x97c6cbc03ab8daea39,45,45),(0x5964e8860857ab46a4,45,46),(0x77b7fc414ef8c672d5,45,49),(0x51746349ec96dade0,45,59),(0x1105693956bb0ea221e,46,55),(0x1655182a1a45b8d7d1e,46,57),(0xa9e045c74cca407730,46,61),(0x1ceeb69cf2a2bcbe2ca,47,54),(0x19b1bbc4d45b3d88be,47,56),(0x7fdf853acd19d781a5,47,59),(0x1000720b37ff95fd19c,47,61),(0x2eded2d47c606d01e6,49,49),(0x62ad68573a2c36b817,51,51),(0x2a672a0463b34ec5e7,51,53),(0x173cf8ce10f5c68fba,51,60),(0x2fa06cab3a4939047f5,53,53),(0xffdb7d473ecb54397c,53,54),(0x29f2c75996721c0ed32,54,55),(0x22c839834a585c07093,54,60),(0xeef569dbec64aa1a42,56,57),(0x2b5ace57d4b611491b3,56,60),(0x121991e8f7858353510,58,58),(0x9fbe06ab93a3b8e0dd,58,60),(0xdada26ca842329f312,60,60),(0x465be3d1c25c60ac31,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16213

namespace W113Vega13.C00.N16215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x14c6ceb0557ce84064c8,0x21011001011,[.raw 2 0x3f75f75 29 0x13b020a390a360a3505300a2f052c0a220220021d0418020f140b1419]⟩,⟨2,0x278d7f7073fb66fb31e4,0x11012001011,[.raw 2 0x3d77f75 35 0x13b0219394b37643601c8353234193102ac2c022803260196240a18140f1e0e02de1b]⟩,⟨2,0x220749a643b7bfe3889c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xa5cc937ac65c78cc1e58,0x110101000012,[.raw 2 0x35ddff7 23 0x13a02053805340a31052e0220021a041802120a0b0f13]⟩,⟨2,0x147f70058773d3438af0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd84e18e22767171f924,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013901330130020308]⟩,⟨2,0xff3f09e1bacac8642e4,0x110101010002,[.raw 2 0x35dddff 27 0x12f0205370a353c31412e02270a23101a04180216161214037817]⟩,⟨2,0x28bfc329cde05b63a6f8,0x1001010111102,[.raw 2 0x1f7755f 23 0x53805340a31052e0220021a041802120a0b0f13013a02]⟩,⟨2,0x41c70a64388877447e74,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x8045a4141ea9a9bbff7c,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,0x3ef5ee5f784995902714,0x1101002010011,[.raw 2 0x177fdf5 14 0x13502013b013801370136012c0a]⟩,⟨2,0x498c8fddb5e8ddc114ec,0x1100102110100,[.raw 2 0x17df5df 35 0x19394b37643601c8353234193102ac2c022803260196240a18140f1e0e02de1b013b02]⟩,⟨2,0x1e968a96af6b4680e97c,0x1101001010012,[.raw 2 0x177ddf7 14 0x1350201380136012e022402030a]⟩,⟨2,0x4347a840242f4439d57c,0x10112101100,[.raw 2 0x3dd775f 14 0x13b013801370136012c0a013502]⟩,⟨2,0x8db77e58b97c74470a38,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d020a360a35052e0220021d06180a030f0f]⟩,⟨2,0x4ebdb03e736ff14e190,0x1001100111200,[.raw 2 0x1f5f57f 19 0xa360a35052e0220021d06180a030f0f012d02]⟩,⟨2,0x3c470717e736b3d8e2a8,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1c68092a702fd1459c7c,0x1010012000111,[.raw 2 0x1df7fd5 10 0x131012c012b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16215.length) := [(0x2e9a0f95c1ab66af0dfc,4,39),(0x392e4d713e601abb8cd8,4,40),(0x9086cad0387733e742d24,4,54),(0x277955966a1e104bf530,11,32),(0x2682f01e1afab4338f980,11,33),(0xa036d98e9977189c52a8,13,49),(0x256feca805d74afcef08,14,49),(0x2c2a53493b147d675d148,15,35),(0xba800dda0e9118488ed0,15,49),(0x48921250178a4325eb4,16,44),(0x12875e567da75373ed794,16,49),(0x55e95ede5350221d6e3c,17,57),(0xea05f857f95cd4d67dcc,18,57),(0xb1acc8ad17a8e1610960,23,56),(0xcfda71c92a130f0e2400,24,24),(0x8f1df58146d10a4cda10,24,29),(0x258857a28738fe4935ac,24,46),(0x4273dada76dbad424ddc,24,54),(0x9f03ee5887b2f7efadc8,24,56),(0xecdc86a4233a7c79a698,24,57),(0xd584d332ad7265e2652c,24,59),(0xa3906d92b8d91ffa3d78,25,35),(0xd899411083eb396d47fc,25,46),(0x4433b849dea917957798,25,53),(0xa6c5e37fcc95cc1c6c0,25,56),(0x1030e0281e18fcbdb41d8,25,58),(0x285af79130487e232c918,26,35),(0x12b7d3b77bf259ebb1180,26,56),(0x366529453f9f5f6307e8,26,57),(0x15db780f761ceb7eebc9c,27,57),(0xd480c261b75ecdcdbb78,27,58),(0x17dd7454beb0271cfe284,28,44),(0x99d596a324522be4f98,28,57),(0x971da36dda82e21478a,29,39),(0xec874cadf5bdbd8e804,29,40),(0x2c802c271bcf5df681a8,29,56),(0x152c03e9284c9dd8e0ed4,29,58),(0xd2d157b4b79da4620610,30,35),(0x1b84306ce71c407e32f10,31,35),(0x9a06685c49b489146008,31,46),(0x55ebdc21117ed87a4764,31,58),(0xea5f6391691fbe500d8,32,35),(0xe57828e35ee26e17560,32,44),(0x2b8b86dd423dc2821830,33,35),(0x3e31409fdc29a76626,33,39),(0x11eb2805d848f9df173c0,33,45),(0xb4ccc5c8560a8a5342b0,33,56),(0x425739bfa7be7c78c790,33,57),(0x12c852030d776d89474b8,33,58),(0x2711ea47a377f7fdfc00,34,40),(0x4e0d563446ebd522270,34,44),(0xfb49f66e57452db38d9,39,44),(0x15982825b2224eed3406,39,46),(0x48d5c1e15748b541e35,39,51),(0x6070026238495b1bf96,39,59),(0x14fec7d006109badc836,40,46),(0x1b822044b33fe0fbeaca,40,47),(0x15bbad0de7b92221df8c,40,49),(0x227f3ef333081c34f744,40,59),(0x192a256d94064cc57a8,42,44),(0x612bb7e5febd71bcc2,42,46),(0x13d616e1647e64c1ace,42,47),(0x104ce9c6d41c7a5c94bcc,44,53),(0x10aa6231eb622ab882256,44,58),(0x14f9174f571e141da7560,45,46),(0x14529e47c02440d762554,46,57),(0xaad042c2ec4be128269e,47,56),(0x291b3f51ffa6a521336d4,48,57),(0x13c99585d0820d566f956,49,56),(0x3446bd4ca02a029cd9fba,52,53),(0x2b59d12c3bb9a2240aa4e,52,57),(0x2db4272cb389b731c33ce,53,53),(0x3ea1ec81daf226eb47d32,54,55),(0x2f177d8aaca2bc8171134,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16215

namespace W113Vega13.C00.N16216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,14344,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013b020304]⟩,⟨2,0x22ece,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,43654,0x110211000011,[.raw 2 0x35f5ff5 23 0x13a01380137060a360a35052e0220021d06180a030f0f]⟩,⟨2,0x1e61b,0x1001010111102,[.raw 2 0x1f7755f 27 0x53b143805341e310f2e0a230420061a0a18081202112d17013a02]⟩,⟨2,2305,0x120101011001,[.raw 2 0x37ddd7d 12 0x12f02030401390133013006]⟩,⟨2,0x3b9cf,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201380137013606]⟩,⟨2,72025,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380137013606013502]⟩,⟨2,64620,0x2100100111100,[.raw 2 0x37df55f 8 0x13b020304012b02]⟩,⟨2,0x36883,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d020a360a35052e0220021d06180a030f0f]⟩,⟨2,21309,0x1001210101110,[.raw 2 0x1f77757 28 0x41370f351931282e0327141d041a1a1806140a121e03018217012f02]⟩,⟨2,40452,0x1001010100112,[.raw 2 0x1f777d7 40 0x2933b01c83702de3501c83402de317d3006b92e092a082808271e193c183c1609e21b012f020304]⟩,⟨2,6257,0x1021010100110,[.raw 2 0x1f777d7 12 0x1390133013006012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16216.length) := [(2034,0,0),(3400,0,1),(2933,0,2),(3516,0,3),(3759,0,4),(3900,0,5),(3267,0,6),(3834,0,7),(3864,0,8),(3626,0,9),(3705,0,10),(3018,0,11),(3504,0,12),(2371,1,1),(3437,1,2),(3554,1,3),(3603,1,4),(3174,1,5),(4399,1,6),(3048,1,7),(3198,1,8),(3972,1,9),(3013,1,10),(3706,1,11),(4618,1,12),(66714,1,39),(16688,1,40),(2829,2,2),(3617,2,3),(3652,2,4),(3146,2,5),(3864,2,6),(3325,2,7),(3178,2,8),(3273,2,9),(3690,2,10),(5185,2,11),(3023,2,12),(1842,3,3),(3541,3,4),(3693,3,5),(3635,3,6),(3678,3,7),(3683,3,8),(3634,3,9),(3653,3,10),(3684,3,11),(3682,3,12),(0x100b952,3,35),(0x25aa9,3,37),(14975,3,42),(0xdd73e,3,45),(0x15684e,3,47),(0x13d0fb,3,54),(0x21f0bf,3,56),(0x6afdc,3,58),(2001,4,4),(3577,4,5),(3190,4,6),(3407,4,7),(3607,4,8),(3367,4,9),(3472,4,10),(4039,4,11),(3827,4,12),(0x18cbf,4,39),(11310,4,40),(1980,5,5),(3235,5,6),(3978,5,7),(3953,5,8),(3594,5,9),(3854,5,10),(3179,5,11),(3426,5,12),(2453,6,6),(3345,6,7),(3157,6,8),(4111,6,9),(3288,6,10),(3227,6,11),(3819,6,12),(2147,7,7),(3950,7,8),(3680,7,9),(4157,7,10),(3068,7,11),(2864,7,12),(0x34c120,7,35),(1991,8,8),(3514,8,9),(3886,8,10),(3187,8,11),(3338,8,12),(1980,9,9),(3503,9,10),(3064,9,11),(3750,9,12),(2078,10,10),(3307,10,11),(2805,10,12),(2741,11,11),(3918,11,12),(0x114e46,11,44),(0x1ffe61,11,47),(0x484ed,11,57),(2652,12,12),(0x215b0,14,49),(84670,14,51),(1766,16,49),(91513,18,51),(71282,22,49),(0x131766,24,35),(0x8e5c5,25,35),(2514,25,39),(0x2aa73,25,46),(0x2da5b,25,54),(0x7c651,25,56),(0x98575,25,58),(0x28d20,28,49),(9437,29,39),(30673,29,40),(0x23a6b,30,49),(0x6cddc,31,35),(0x89fdf,31,49),(0x65026,32,56),(0x9c7c3,32,58),(0x2b522,34,44),(0x2a3864,35,44),(0x1091d8,35,45),(0x10e520,35,46),(0x53ac3e,35,53),(28678,39,46),(22034,40,46),(60157,40,49),(13061,40,51),(15531,40,57),(56402,41,49),(46304,42,51),(0x6e7a1,43,46),(12134,43,56),(0x931c6,45,46),(0xebe69,45,49),(0x1fc26c,45,53),(0x21752d,45,58),(0x72e84,46,55),(0x7a127,46,56),(0x1e0791,46,57),(0x121744,46,58),(0x6857e,50,56),(69538,51,52),(0xb1abe,51,54),(0x8828d,51,58),(0x38dcc,51,59),(0x1154b6,52,56),(0x5a089,52,57),(0x5f5a2,52,58),(57005,53,53),(0x4c3e8,53,57),(0x14a40d,53,58),(99824,54,55),(0x3b3466,54,57),(0x1c4210,56,57),(0x928e8,56,58),(0xfd79a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(202,![8,-4,-18,0,16,8,-40,5,10,-12,0,22,14]),(184,![16,-4,-38,0,-7,13,-1,13,13,9,5,-40,-4]),(2994,![2,-28,20,0,-3,7,-13,19,7,-7,19,1,-40]),(897,![14,-29,-11,0,16,12,-40,-1,14,-19,9,1,3]),(497,![8,8,35,0,14,-2,-10,-34,-12,-19,-40,30,23])]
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
theorem conclusion : AffineWireTree.Solves t16216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16216

namespace W113Vega13.C00.N16222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa01081706009867485f5712,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13d0138012f06013b020704]⟩,⟨2,0x391bb35a84a1dbdfe8739a6,0x1100100121100,[.raw 2 0x17df75f 14 0x13d0138012f020b08013c020704]⟩,⟨2,0x96ddca8e46846c9508a8a50,0x2000100111100,[.raw 2 0x3fdf55f 12 0x13d0138012f06012b020b04]⟩,⟨2,0x4aabd156dd731410c5e98e6,0x1100100111200,[.raw 2 0x17df57f 16 0x13d0138012f020b08013a0133013006]⟩,⟨2,0x5818bfd930877025d0c9388,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x1390201360133012d020708]⟩,⟨2,0xa6bd24a2d0a7623b73c84c4,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x139020136020b020706]⟩,⟨2,0x1157ad6248369572df63aae,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x36496925e05ab810ed61b66,0x1101001010012,[.raw 2 0x177ddf7 14 0x135020136012f012e020702030a]⟩,⟨2,0x276ba0b28bb8995eeefa2c4,0x110101011002,[.raw 2 0x35ddd7f 27 0x12f02030405380a350a340a31052f192e052504180410020e1e15]⟩,⟨2,0x4121a770a5e8bd60b67cf32,0x110201010001,[.raw 2 0x35fddfd 34 0x12f0201af3801c8376435643101c82e072812271e1f6e1d3c1a0196183203058a19]⟩,⟨2,0x161ca0c0de14805ccca85fe,0x2111011000011,[.raw 2 0x3575ff5 12 0x12b020b04013d0138012f06]⟩,⟨2,0x475ff28543540b914f0e1c6,0x110101000211,[.raw 2 0x35ddff5 19 0xa380a2f052e0220021f021d040e0f0f013d02]⟩,⟨2,0x58f9f261888df552d09cbf0,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020136020704]⟩,⟨2,0x36af3e5d09e74b80f073fd0,0x1110010001112,[.raw 2 0x15f7f57 31 0x131020b040a3c053a053905380a3614330f32232f232e0218061702123219]⟩,⟨2,0x297d8cef27c56b700004d3a,0x101102111000,[.raw 2 0x375f57f 8 0x13302013a020c04]⟩,⟨2,0x1551e701e849401698a4716,0x1101010111200,[.raw 2 0x177757f 31 0x13d020b041e3a14390f381e3605330f2f0a2e052c061f081d041b02183219]⟩,⟨2,0x6728b426effea150006310a,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x611ad0dd3dd4e8b5f8e6338,0x1010010001112,[.raw 2 0x1df7f57 34 0x1310232357d33193201af2f03c22e02c52c022a0d283222781d0a1801961206eb19]⟩,⟨2,0x2a9362064686cc999f3a7c,0x1001010210011,[.raw 2 0x1f77df5 14 0x139022202070601360133012d06]⟩,⟨2,0x2f85306179a32b3b268738,0x111201010001,[.raw 2 0x357ddfd 10 0x1330130012f06013702]⟩,⟨2,0x388f0e391f224296d3b8982,0x1001010100112,[.raw 2 0x1f777d7 27 0x5380a350a340a31052f192e052504180410020e1e15012f020304]⟩,⟨2,0x2f532ad9ad8d19b6e4c58a2,0x1111010000211,[.raw 2 0x1577ff5 16 0x130020b04013d013a01380133012f0a]⟩,⟨2,0x176c043b04eec34d9e5cef8,0x1001001011012,[.raw 2 0x1f7dd77 16 0x1390203040136012f012e020b02070a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16222.length) := [(0xc83ceb37fb0e9eb7265ec,1,40),(0x2188bc859b33960f930dfea,3,40),(0x428116ed1257dbb94d608b0,3,42),(0x43840c2b4985c045f320680,4,40),(0x38c2358e2f54a09115cd7e2,7,39),(0xc2a53b46b47a289a27d9d2a,7,40),(0xc58fd71c8386ab9caeb5578,13,14),(0x23c269cebb89db4cc3733a,13,39),(0x15252e9c49b4a6376927550,13,40),(0x27b93379a3c84ccb3677e,13,53),(0x10ad0497812c3005f62d287c,14,35),(0x14b49c9330d92cd3e38d130,15,15),(0x147efc0c5def5292d893c84,15,40),(0x2a9c950adde973c5ac96cd0,16,16),(0x1137932e1a1de4cdc31cb58,16,24),(0xa89242f0e6653731440cff0,16,49),(0x113afcc37f742cf33a97a96e,20,46),(0x3320d5c8b8cfbb4d96113b8,21,46),(0x3ec3a97ed28d3d976e229ca,21,58),(0x1d1196eaf5700ee2f02268,22,35),(0x19fcdbb8daffefdf0381bf8e,22,49),(0x3c7dd79383b2077d881a528,24,24),(0x49b36be87cd21de66b16dfe,24,44),(0x30f7e62df47cad72c93d760,24,56),(0x2b0aeff3414abc0267c7c5c,25,54),(0x264a311a41bd11c11ec6d30a,25,57),(0x1079386267eaf72db3ab7300,26,35),(0x664b9fff90b99a9e935ee4e,26,56),(0x44203d1b93cf061c4dd04,27,30),(0x7552907a89be2b741051e8,28,30),(0xc7760e50f4c248b0ccc3cc,28,31),(0x329eafe7e13044af1ff6ff8,29,31),(0x24d33d78bc7770fffdc9c52,29,47),(0x84de1c0a157cff6f62b34d8,29,51),(0x13de8330583fb5ea918df940,29,58),(0x94018062f8174f4bfaad5ac,30,31),(0x3622d4f3d5047156de28e50,30,54),(0x30c080daba88b01e8e1bbec,31,32),(0x9102e8764469c7b76a43cda,32,46),(0x644b210cbf14cc649c9ff50,33,51),(0x3bf8a80884cfba269291026,34,40),(0x1fd9208340a34a66e73398c,35,42),(0xcf4c3850a6f446fa0b986c,36,40),(0x1c94f5e6227e39296ec61d4,38,46),(0x1553aa25562ed5b12ff3f1b,38,51),(0x331d09edcd6589c5d9e0071,38,55),(0x394d38d7b16be10ffa3b2d7,38,56),(0xce0eaadb9dae46cea82513,38,61),(0x3e79502f57f428db86845,39,39),(0x13b14c9868b69d29c0ff186,39,46),(0x12c2a7b27a0e334587421ff,39,51),(0x24d0283ceb52f28ed554b7,39,55),(0x505c1bc9a1adb7f3e985a4,39,57),(0x5a43db173a0a09498f7bca3,39,60),(0xec0b88af1436b4deadf75b,39,61),(0x11386557bf1f93ef97a93fd,40,47),(0x25c5046f8287c914e07a7a7,40,51),(0x838b8704bba7c98cec1feeb,40,60),(0x87f674d8b8b68fd180183c2,41,46),(0x4e3fd15de913b12379defdc,41,47),(0x41a74f2657292c5ba6a65fb,41,51),(0x254b92f919a38979f2d38ab,41,56),(0xa48471e72df8b7ec3ec446,41,58),(0xbd9055effd1dca6af97dc7,42,46),(0x3d29f119a46322d8230437,42,51),(0x39a748196da43e6e772194e,42,56),(0x27bf3c2dcaf01bbccc32adb,42,58),(0x4ced35d1e502aebfdd6bf1,42,60),(0x135d94693f83a97b0cd97b20,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16222

namespace W113Vega13.C00.N16223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xac8e36478cc621d2,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x139020136020b020706]⟩,⟨2,0x383a6a3ed760b416,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x612b993d615d56f0,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x1390201360133012d020708]⟩,⟨2,0xa046edd1201d652,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020704013502]⟩,⟨2,0x10d498355c4609ce,0x2110110101100,[.raw 2 0x35d775f 10 0x136020b020706013902]⟩,⟨2,0x4cdca77cecbb5488,0x110211000011,[.raw 2 0x35f5ff5 21 0x13d020704053b0f360a350533052e02210818140f]⟩,⟨2,0x9bdf250ee7ee04d0,0x1001200111100,[.raw 2 0x1f7f55f 21 0x53b0f360a350533052e02210818140f013d020704]⟩,⟨2,0x783e1e7ede9b578,0x1001010111102,[.raw 2 0x1f7755f 30 0x7d350196314b2f01962e0328022664231e2046180a12640301af17013d02]⟩,⟨2,0x1ba210e0ac874028,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d02053b0f360a350533052e02210818140f]⟩,⟨2,0x2cf1b533c97b8a38,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x53592342eb28caf0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x4c2fd3d090f4078,0x1010010001112,[.raw 2 0x1df7f57 34 0x1310232357d33193201af2f03c22e02c52c022a0d283222781d0a1801961206eb19]⟩,⟨2,0x22a87f1defb958,0x1101100111200,[.raw 2 0x175f57f 21 0x53b0f360a350533052e02210818280b1411013a02]⟩,⟨2,0x670ce1c48f0c0e0,0x110112101100,[.raw 2 0x35d775f 12 0x1360133012d020708013902]⟩,⟨2,0x8ea18c5047d3230,0x10011000211,[.raw 2 0x3df5ff5 21 0x13a02053b0f360a350533052e02210818280b1411]⟩,⟨2,0x1d715e8cff1e01d0,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16223.length) := [(0x12e41cd92c17c168,1,40),(0x31e3e3e0b5440f860,1,61),(0x1e2b7371a80ac0e00,3,25),(0x1c7f1189a490ebf8,3,40),(0x9d19f17fbf27d020,4,40),(0x57368fec04a51258,7,40),(0x20faae1d9fcc3d498,7,46),(0x3581df80033496a20,7,47),(0x85415e635c534bfb8,7,61),(0x215bb58d5cd527b54,11,16),(0x5da98b1a54c9daf0,13,46),(0xda14572f5c50b960,13,49),(0x1c6b8240ac25be7f0,14,34),(0x13331179e52e54030,14,56),(0x5c18d08a0db69360,14,57),(0x47842be6bec25320,15,46),(0x5e0dba56a3202ea0,15,49),(0xe78228adf0c02cf0,16,46),(0x5eb5405dc50f1708,16,49),(0x2c95152c834f1b0,17,35),(0x84b536d657372190,24,35),(0x7a1b18b7e01ead0,24,38),(0x128c9b004777f388,24,39),(0x71c40c483f3bcfd0,24,54),(0xea5835e4fd8db930,25,46),(0x4b6cf5761dee3ec8,25,49),(0x8b976ce340ef4850,30,46),(0x35cca3dfed9db818,30,61),(0x32b2b78f93ade9a80,31,35),(0x1b205e4411cbe25a8,31,49),(0x29079b29353ee188,31,58),(0xe8cdb55ad1412510,31,61),(0x77ed650a86b994d8,32,51),(0x4b3e9c1e8e0b84e8,34,40),(0x54e4add8519352db0,34,54),(0xe31ee059b676bbf8,35,51),(0x20515cb782bbeeae8,35,56),(0x606e41f7ac72e7a50,36,61),(0x62d256f135c1928,39,46),(0x226a36d174c678e4,39,51),(0x293dbe7ea855c034,39,53),(0x87862aafcbaf18c,39,56),(0x6d74d679b304241,39,59),(0x2787651d73023083,39,60),(0x7a42d6ae1144e50,40,49),(0x68edce0631c8878,40,53),(0x10ab388faf36f771,40,59),(0x23e894966a44ff47,40,60),(0x27cd601b87bf24d8,41,46),(0xa0b13db7fb06908,41,49),(0x114f52abca7500e8,42,49),(0x74b4819e5f415854,44,49),(0x1b7046f75d47fb310,44,51),(0xe508fc3c6f2e79ee,45,51),(0x66a7d67273228474b,45,59),(0xe63824b8da7fa72f,45,61),(0xe22dfad1ccc4fdc0,46,58),(0x1861c5e7f8e75ae8,47,47),(0x2c69c8dc01dee0400,49,55),(0x3ebcabef5462754c,51,51),(0xae2dbfa695663078,51,52),(0x2fdaea7f6654e34de,51,58),(0x43fc957ef77d11854,51,61),(0x284567d27e5195fc5,52,53),(0x294bb06c363d219df,52,57),(0xd4a63d4fae8aab7c,52,59),(0x245431253a733da69,53,53),(0x1b0697f9aab9e7b14,54,56),(0x3981a58996b9ee25c,54,59),(0xb966038222527480,55,58),(0xadd49cd89207f500,55,61),(0x9b62614e25fb7d77,57,57),(0x3149d11aefec16934,58,58),(0xcedca1ec4ffef9f5,58,60),(0xbe2e998bf58a70b1,58,61),(0x9e2a947d4f921aec,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16223

namespace W113Vega13.C00.N16224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xf81a09dcea0615184cd8,0x2100110101100,[.raw 2 0x37d775f 25 0x13c020a3b0a390a360531052b0220021d02190218020d1415]⟩,⟨2,0x28e214fa2443cea30efd0,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013b02]⟩,⟨2,0x350516bce8f252e086fda,0x2001001010011,[.raw 2 0x3f7ddf5 31 0x13902283c0a3b19360a3105300f2d012801271422021c041b0210100f5f1b]⟩,⟨2,0x10036e87a842777c40fe6,0x1001002010011,[.raw 2 0x1f7fdf5 30 0x1390201fa3c01e13a01fa2e142809270b2601c8206e1f6e1e0a15088115]⟩,⟨2,0x16bbb37dc52cec55e513c,0x110201010001,[.raw 2 0x35fddfd 34 0x12f0201af3801c837643519337d3101c82e072812271e1f6e1d3c1a019618058a19]⟩,⟨2,0xc6f40fe2de4ebf9279ae,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053c053905331e311e2e01270a1a02160a123c13]⟩,⟨2,0x2c0d7559a86713c8ba0c4,0x111201010001,[.raw 2 0x357ddfd 8 0x12f020904013702]⟩,⟨2,0x17b979b1caf75d216986a,0x110102010001,[.raw 2 0x35dfdfd 27 0x12f02233c503a463950332d3105274623121a04190e1804117d17]⟩,⟨2,0x7fb65cfded7875d981ec,0x110101011002,[.raw 2 0x35ddd7f 30 0x1330131012f061e3c0f380f351e342d303c2e012a0a1a06190610018215]⟩,⟨2,0x10c053572d11db3d24b3a,0x1001001010012,[.raw 2 0x1f7ddf7 31 0x13902643c193b193632337d317d2f7d2e0128042601c822281f141c01c819]⟩,⟨2,0xf73198f96d3e2ac9c78c,0x1000110101102,[.raw 2 0x1fd775f 29 0x193c053905380a36053405331431142f142e021f021806172319013b02]⟩,⟨2,0xe7a30e88302330b737a2,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x3a76d6b5441ae5cf22aa,0x1001100111200,[.raw 2 0x1f5f57f 19 0x53b0f360a350533052e02210818140f012d02]⟩,⟨2,0xc56624a448953d6332b4,0x1001010100112,[.raw 2 0x1f777d7 30 0x1e3c0f380f351e342d303c2e012a0a1a0619061001821501330131012f06]⟩,⟨2,0x10b97aaccba5af726683a,0x110112100100,[.raw 2 0x35d77df 31 0x193c323a642f192e192c04270126322332220a183207641701390133013106]⟩,⟨2,0x8c350906fb353f84ff8,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0xe23ac03751354b891ee4,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d02053b0f360a350533052e02210818140f]⟩,⟨2,0x1dea1c20d20a0f9e254c6,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x16ddbf2675ab4129eb72,0x1010010001211,[.raw 2 0x1df7f75 21 0x13102053b05360a33052e0f2c021d0418040e1411]⟩,⟨2,0x4e71396a7ac8fbb26220,0x1010010001112,[.raw 2 0x1df7f57 23 0x13102053c05340533052f1e2e192c01280c1d0a123c13]⟩,⟨2,0x416a92e7b517e37ccdde,0x110102101100,[.raw 2 0x35df75f 12 0x1360133012d060139020704]⟩,⟨2,0x17f731733187e30fdba06,0x2010010001111,[.raw 2 0x3df7f55 10 0x13102013c013b013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16224.length) := [(0x1a32a60addf498e13e6f8,3,38),(0xdd5c6b3c48657cf5fc06,3,40),(0x13aaee1babc17965d521e,7,38),(0x7363d51f5d8acf86c9176,13,49),(0x85021beac3c7d0ef0df0,13,52),(0x103eb1d47d98c3e2d62e,13,57),(0x947a0f1087e4458ead692,13,60),(0x2075edc3aa531fe39ced0,14,35),(0x90df8adfaa4236252da14,14,59),(0x95a50dc17c395014eb5fe,15,46),(0x4e4c3dc6c60c4d0caf1d4,15,49),(0x248b98292d574978f127c,15,57),(0x6cd118b2f054e474d5f0a,15,60),(0xabeab22f11152f230aaa0,16,54),(0x9e1e6440958641beb3b64,16,60),(0x3ab4b8515cc81255f81a8,20,51),(0x1d9c79a5186c4794e4c4e,21,58),(0x5f3265ec6e84165ed7780,22,46),(0x7dbeefbbc973b69d3c518,22,58),(0x4bdb582d98336972bc490,23,35),(0x21d309b0b3599634e16a,23,51),(0xef3b745270696d49050,24,26),(0x2654d18179875ad19f27c,24,32),(0x50c82a7cae47fe703b374,24,35),(0x623f0a39765e8260ff1e,24,38),(0x215ff37dc3b1409c2504,24,40),(0xa5f930b13330c4a366ec,24,51),(0x312dc34324ec8b887c45e,24,53),(0xe8de5bc304790b225aaa,25,46),(0x7d8abe6752199d99f50c,25,52),(0x774b83ae3b58500976002,25,57),(0x166a9ddb4835efcfc18a4,26,35),(0x55826b5734cc3d16b6f0,26,46),(0x40a33ace5bd782e6d6e32,26,57),(0x4aad223f7c3c1a1e97924,26,58),(0xd3eba3da35f9de792c00e,26,60),(0xce977dbf08205ddfa7d6,28,51),(0x12697159c6ecef54f50bc,29,47),(0x2d31e0855f309a54aaa08,29,51),(0xef03e6311f86660ffde,29,60),(0xe0d8bc1bc1973c1f8bba,30,54),(0x8619972344c04fa933fba,30,58),(0x23c4537cb8707b53827bc,31,32),(0xb0efc45cc7b0b8ce65c04,31,59),(0x156bf82f37455ef454cea,32,44),(0x154d2dcdc7779e4956c8c,32,46),(0x8680f8d0c62aa2277408c,32,60),(0x45febf414b2a3c1eeb72,33,58),(0x7b1a66c0134aa76d72e,34,39),(0x78f8aff6c50da7c6eef8,34,40),(0x141815e4b7ba62a464aba,35,40),(0xcd34c2dc4349629a88e7,38,46),(0xca89590e2e5ea5c8cbdc,38,51),(0xa8df0fd9c7cd22613694,38,57),(0x4143c75152624021dfb7,38,59),(0x94876792e3b0fbc5773,39,51),(0xb6bf8eab1cdb0e72963b,39,55),(0x23c7185ef39758f4b768,39,56),(0xeaf80a6e903aa0f9bb,40,40),(0x124d066ac9017dfd5481a,40,47),(0xc3c3dfbda367d0cc8016,40,49),(0x5a78ff28bad385ca706,40,57),(0xa9d1527f98b046dea0bc,40,59),(0xd06d25b4120af01d3952,41,46),(0x6f6a98cd9ca76c18cba3,41,51),(0xc6ed4bbe3c445c6c57dc,41,58),(0xcc7ce07da86e9b868d1e,41,60),(0x8eaa4091e206c835b52ec,44,44),(0x6d1b469bd334c0e519b90,53,53),(0x6f476f1c5cdf570cdb092,57,60)]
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
theorem conclusion : AffineWireTree.Solves t16224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16224

namespace W113Vega13.C00.N16225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2122e8da9e7ddd67956,0x2001001010011,[.raw 2 0x3f7ddf5 29 0x13902323b4b361930192e192d032802270a1f0a10280f01c80b01e117]⟩,⟨2,0x1353950cb5ea32d50666,0x1001002010011,[.raw 2 0x1f7fdf5 36 0x1390203a93b03a92e03a92d012a23280f27132602d42001b41f01c81e0a160a110def19]⟩,⟨2,0x3e66727821cb4898200,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x23add680d94cc00fa01a,0x110201010001,[.raw 2 0x35fddfd 34 0x12f0201af3801c8376435643101c82e072812271e1f6e1d3c1a0196183203058a19]⟩,⟨2,0x1c20b78b3de535e61e26,0x1001010101112,[.raw 2 0x1f77757 23 0x53b053519311e2e01270a1a02160a120a033c13012f02]⟩,⟨2,0x684cee54c381c51a250,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053b053519311e2e01270a1a02160a120a033c13]⟩,⟨2,0xd65c9028d5fefcfe2ec,0x111201010001,[.raw 2 0x357ddfd 10 0x1330130012f06013702]⟩,⟨2,0x22272dfb966049a5d8ba,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x79e39776db28d3fad5c,0x1100210101100,[.raw 2 0x17f775f 19 0x13b020b04053a0536061d021902180a030a0d]⟩,⟨2,0x23d5b746953d3fde6c7c,0x2000110101100,[.raw 2 0x3fd775f 17 0x13b0205360a350220021d0216040d0f0d]⟩,⟨2,0x70b4f9080c461938100,0x2100110101100,[.raw 2 0x37d775f 25 0x13b020b040a3905360531052b0a230220041d0218020d0f13]⟩,⟨2,0x3f83ad9ddbca0fe2cfa,0x1000210101110,[.raw 2 0x1ff7757 10 0x1370201330130012f06]⟩,⟨2,0x1f5e29e5696b983f802,0x1001001010012,[.raw 2 0x1f7ddf7 34 0x13902193b32363231642f7d2e032802260196220a20281f0a1801c80b640301af1b]⟩,⟨2,0x5192cabfdbe40698ade,0x110101011002,[.raw 2 0x35ddd7f 23 0x12f0203041e3b1e351e341e303c2e012a0a1a0c107311]⟩,⟨2,0x63cae9f414ecd1d71d4,0x1001010100112,[.raw 2 0x1f777d7 23 0x1e3b1e351e341e303c2e012a0a1a0c107311012f020304]⟩,⟨2,0x76a87c6510179778a3e,0x1101001010012,[.raw 2 0x177ddf7 35 0x135024b3b323a4b364b3102932f01e12e032802266422141e1418141403900301fa1b]⟩,⟨2,0x6fc06649ee12b6299d0,0x1001100111200,[.raw 2 0x1f5f57f 19 0xa360a35052e0220021d06180a030f0f012d02]⟩,⟨2,0x25dc4e3d9ac7905002b6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x87b82bdb914668dcd76,0x1001002011011,[.raw 2 0x1f7fd75 35 0x1390203044b3b323a01af2f4b2e192d322c06270426322364220a1e0a0d320701c81b]⟩,⟨2,0x4081ba47e9f0f128248,0x110112100100,[.raw 2 0x35d77df 35 0x4b3b323a01af2f4b2e192d322c06270426322364220a1e0a0d320701c81b0139020304]⟩,⟨2,0x2d12f1321a04ba36396,0x10102101100,[.raw 2 0x3ddf75f 12 0x13a01360133060135020704]⟩,⟨2,0xfce5f8040e2e23d17b8,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xcd01cce02a9bc5eac8,0x101101211000,[.raw 2 0x375dd7f 23 0x1330205380f3605310a30052f142d1e220819020f1e13]⟩,⟨2,0x2ef5979387e4b0f099a,0x1010010001211,[.raw 2 0x1df7f75 10 0x1310201330130012c06]⟩,⟨2,0x1a1f796f35a8b93f64e,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d020a360a35052e0220021d06180a030f0f]⟩,⟨2,0xbf800ae7f98ccac8b98,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16225.length) := [(0x584d74b16ca7053def2,1,39),(0x177de34ca9da823df3e6,3,38),(0x11754c5dd5798e54f8c6,3,40),(0x3cddca1092fa8af05624,4,14),(0x2aeb6c92911102f86b00,4,17),(0x1ed77259e01b944a0400,7,38),(0x3c971a61808c4e123730,13,14),(0x1b38b65bbaf11ceaf852,13,49),(0x8eaaed53df6913377568,13,59),(0x21e40f0ea909a1ce6f2c,15,49),(0x49a9d4b38adc495204dc,15,59),(0x191ba1e6dacfd971480,16,32),(0x281ec10261593f6858c2,16,45),(0x283d1e10f7ee044d7f8,17,24),(0x27bb66d1007431e63afa,17,56),(0xf0b89fdb6eb402aef8e,20,46),(0x12111144d53a99dc14e2,20,58),(0x566bcd7b52eda9875f10,20,59),(0x282d12cc11dea996046a,21,46),(0x67d2f876fad3c103af4,21,58),(0x279db484d7533cc2a7ee,22,58),(0xc5b5a14d96dda0b37ac,24,24),(0xd3a86f1ab2f83e85cb0,24,51),(0x7502c799383b629c7b2,24,57),(0x2f47bc7bc67372b543a6,24,59),(0x16404421d3496f988580,25,57),(0xc127faa1613d495f0330,26,35),(0x3f7592f18597ff2d3484,26,46),(0x5abae8b89c93b801a15e,26,49),(0xaec8d3510e257869b566,26,53),(0x6a4c1739173d0937adc0,26,59),(0xe657a7b57a96472cc56,27,46),(0x3ac35c58080a2d475c60,28,46),(0x88b1c2de149de471da,28,51),(0x132dfe77cb79f10f9f72,29,46),(0x3711f904cdb193a7fcfc,29,47),(0x5f43adbceec4fab33fe2,29,51),(0x2bc16e495770c08e09c,30,32),(0x3ef744955fb7c9cf9e32,30,46),(0x4130e32d71167d88f2ac,30,49),(0x1bf0967d574cde694b88,31,32),(0x30a3b9e37dfc7e8328d0,31,35),(0x28c25655216b74d88274,32,33),(0x17e9186c9cb7208e3664,32,44),(0x3a839481b0160b27065a,32,46),(0x27bc7de23771d30af2ba,33,46),(0x35941651d08f1f264d4,34,38),(0x2232d59735ba66ba8b46,35,38),(0x14f11d832ff76a61fbdc,35,40),(0x408687a326057d99d84,35,42),(0xa3cf8d187fee31c31b6,38,46),(0x14a0c70ecda5971669ba,38,51),(0x8a31d46d61ebb8ef147,38,55),(0x5c3183385012392dee5,38,57),(0xa40eebf7cdf7785a481,39,56),(0x1ee20ba804cf0f85b6e,39,58),(0xd8292c999eff8bf4406,40,47),(0xd26955837ba323cdaed,40,49),(0x3bca274959f99f4c3eb,40,57),(0xcf406e13425fca59ecf,41,46),(0x1e2bed111fa35b8f6de,41,49),(0x542afd49ff9012a06ff,41,51),(0x1eb881813bd735f6eac9,44,44),(0x3fe64341dd6f1eff492d,44,56),(0x3f2e9ce4609cddce3eec,53,53),(0x2a170751ee006b86d811,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16225

namespace W113Vega13.C00.N16226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x43b15,0x2100100111100,[.raw 2 0x37df55f 10 0x13a0131012c06012b02]⟩,⟨2,0x1e22f,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x139020136020b020706]⟩,⟨2,0x2bd38,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x1390201360133012d020708]⟩,⟨2,0x23944,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013a0131012c06]⟩,⟨2,64526,0x1001100111200,[.raw 2 0x1f5f57f 25 0xf3a0f390f3605330a300a2e042104200a1802112815012d02]⟩,⟨2,32076,0x1000210101110,[.raw 2 0x1ff7757 10 0x1370201330130012f06]⟩,⟨2,64818,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d020f3a0f390f3605330a300a2e042104200a1802112815]⟩,⟨2,0x1b7f5,0x1001010100112,[.raw 2 0x1f777d7 31 0xa3a14370535143405310a30052f232e0210020f060e321701330131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16226.length) := [(7863,0,0),(15808,0,1),(15772,0,2),(15805,0,3),(15697,0,4),(15794,0,5),(15810,0,6),(15840,0,7),(15787,0,8),(15737,0,9),(15806,0,10),(15834,0,11),(15774,0,12),(7854,1,1),(15774,1,2),(15759,1,3),(15821,1,4),(15792,1,5),(15730,1,6),(15780,1,7),(15729,1,8),(15757,1,9),(15708,1,10),(15786,1,11),(15826,1,12),(0x37b50,1,31),(51022,1,39),(0x1b856,1,54),(7944,2,2),(15741,2,3),(15799,2,4),(15770,2,5),(15690,2,6),(15760,2,7),(15735,2,8),(15719,2,9),(15642,2,10),(15872,2,11),(15804,2,12),(0x71ee2,2,56),(7882,3,3),(15808,3,4),(15743,3,5),(15777,3,6),(15751,3,7),(15780,3,8),(15766,3,9),(15787,3,10),(15743,3,11),(15749,3,12),(28726,3,31),(92226,3,40),(7877,4,4),(15769,4,5),(15749,4,6),(15789,4,7),(15830,4,8),(15764,4,9),(15763,4,10),(15891,4,11),(15775,4,12),(0x33f96,4,40),(60211,4,58),(7882,5,5),(15790,5,6),(15748,5,7),(15765,5,8),(15791,5,9),(15808,5,10),(15664,5,11),(15724,5,12),(7890,6,6),(15776,6,7),(15763,6,8),(15767,6,9),(15832,6,10),(15654,6,11),(15762,6,12),(7875,7,7),(15733,7,8),(15753,7,9),(15780,7,10),(15708,7,11),(15746,7,12),(25597,7,39),(36912,7,43),(0x121820,7,47),(0x3033cf,7,49),(0x194737,7,51),(0xf660a,7,54),(7900,8,8),(15764,8,9),(15773,8,10),(15753,8,11),(15729,8,12),(7917,9,9),(15799,9,10),(15733,9,11),(15805,9,12),(7916,10,10),(15626,10,11),(15762,10,12),(8000,11,11),(15806,11,12),(7893,12,12),(0x4ece7,15,46),(0x1a31a,16,24),(0x4d712,16,49),(0x37419,17,46),(0x3d94c,17,51),(0x339b4,18,46),(0xaea3c,18,49),(39508,18,51),(67728,19,46),(0x267c6,20,57),(0x79824,21,46),(37014,23,46),(73490,24,25),(0xa4538,24,34),(0x2e24c,24,35),(0x3bb14,24,36),(0x3957f,24,43),(38128,24,46),(67110,24,55),(48348,24,56),(0x68f3e,24,58),(95165,25,46),(0x2847e,25,49),(0x300dc,25,51),(0x1c3db,26,51),(0x3c3c2,29,31),(35904,29,40),(73728,29,45),(58718,29,56),(17850,29,58),(2679,30,39),(0x64aa6,30,46),(0x1f5a9,30,49),(0x4c83c,30,54),(72486,31,49),(0xb8f8c,32,43),(0x43851,32,56),(0x4b793,33,56),(0x3d07f8,35,43),(0x197961,35,47),(0xdc11c,35,54),(0xa28af,35,57),(0x1ccfe,37,46),(0x413d6,37,49),(6588,39,49),(14372,39,57),(11582,40,49),(0x27ed8b,43,57),(0x378b7,44,46),(0x13e513,44,47),(0x3148d,44,49),(0xe706e,44,51),(0x31dcb,44,56),(0xb05fc,44,58),(0x9c0ea,45,49),(0x1c6616,45,51),(0xa3154,45,56),(22137,46,50),(0xa29db,46,55),(0x64222,47,55),(0xb6452,47,58),(98275,48,56),(0x110ad5,51,51),(0x8abcc,53,56),(0x7d97d,54,57),(0x136726,56,58),(0xbb072,57,57),(0x12ebe3,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2625,![5,8,22,-5,14,-14,-18,-5,-5,-6,-22,40,7])]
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
theorem conclusion : AffineWireTree.Solves t16226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16226

namespace W113Vega13.C00.N16229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb8f6e0394719781f1effe8a,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13b0138012f06013a020704]⟩,⟨2,0xc5baaf43fd05fad777ffdd2,0x2000100111100,[.raw 2 0x3fdf55f 12 0x13b0138012f06012b020b04]⟩,⟨2,0x275d122154cdfae573d524,0x2100100111100,[.raw 2 0x37df55f 12 0x13b0138012f020b08012b02]⟩,⟨2,0xb2acb6535be5e3347c2c80,0x120100111100,[.raw 2 0x37df55f 14 0x13b013a01390138012f0a012b02]⟩,⟨2,0xa054d2c26b3aa4a203c6a,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x7696cb5b824494926f2f850,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013902]⟩,⟨2,0x49ea88206fb6eb622866228,0x110201010001,[.raw 2 0x35fddfd 34 0x12f0201af3801c8376435643101c82e072812271e1f6e1d3c1a0196183203058a19]⟩,⟨2,0x3df6e8240132623f085889a,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013b013a01390138012b0a]⟩,⟨2,0x30499d744adaf05fd41d01c,0x110101000211,[.raw 2 0x35ddff5 19 0xa380a2f052e0220021f021d040e0f0f013b02]⟩,⟨2,0x3840b0fce0b0180b426253a,0x1001010111200,[.raw 2 0x1f7757f 19 0x13b020a380a2f052e0220021f021d040e0f0f]⟩,⟨2,0x1a85aa83bb5077d397f0bec,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013b013a01390138012f0a]⟩,⟨2,0x20c02a2fc08c07b31b11546,0x1101001010012,[.raw 2 0x177ddf7 27 0x135020f390f360a311e2f192e052b021e02190418021728031e17]⟩,⟨2,0x472b9da07f8bb4851a00cd4,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x233a233828340421022014190416021404130211020d5a17013902]⟩,⟨2,0x6109c8530a81bc68b2f156,0x110110201110,[.raw 2 0x35d7f57 8 0x139020104013402]⟩,⟨2,0x123377165d8739628cd3ba0,0x1000210101110,[.raw 2 0x1ff7757 10 0x1370201330130012f06]⟩,⟨2,0x1cc2e70f8dbad1a5b31ff9c,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x4a26768b935336338c829fc,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x530d1ffa197bb9fc5cb8232,0x120110101100,[.raw 2 0x37d775f 10 0x13902013a0132013106]⟩,⟨2,0x29016001d8c3daec100828c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x2debeac639d541e4695c846,0x110100201110,[.raw 2 0x35dff57 12 0x13a01390138060134020704]⟩,⟨2,0x62b74676a2d1a646c56f77c,0x1010010001112,[.raw 2 0x1df7f57 34 0x1310232357d33193201af2f03c22e02c52c022a0d283222781d0a1801961206eb19]⟩,⟨2,0x294d588a8bab78e89314e44,0x1001010100112,[.raw 2 0x1f777d7 27 0x5380a350a340a31052f192e052504180410020e1e15012f020304]⟩,⟨2,0x270a8855cc662012168b3c8,0x1001010101112,[.raw 2 0x1f77757 28 0x193b1938193501fa3102932e01280927501a5a12320303f415012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16229.length) := [(0x2adf23d7f42b955170ca536,3,40),(0xa8b1670cdd6b8de9fdf3f2,3,42),(0xe087944634dcb0a63a7b4e,7,40),(0xeab81651bf5c13b387b4d6e,13,49),(0x144de65f7383d1adbae6ecbc,13,53),(0x2079efd5975d46951e0f6ed4,14,35),(0xeafde70d1f0d302ee693c48,14,49),(0xa71c123d59e138510be5168,14,53),(0x18a7685748008487f8dfd3c,15,35),(0x2d35314b007d3b9017104b6,15,57),(0x3f153cf0ecef09e26a86452,16,49),(0x1375d5aaa8390b9e08e2ab5c,16,57),(0x16e435f9c59fb61285d74424,17,56),(0x33753b7093ba0291320b5f0,18,35),(0xc0f9adcb015fb848d21f280,21,46),(0x60882c8a328581ba2aeba10,22,49),(0x4abc6782db7a2d82b107118,23,25),(0x7236afb56ba92e678b6204,23,32),(0x55ecdc702265b1da4eb1d68,23,46),(0x9b72a3d6ebc16c29e1fca5a,23,51),(0x184e5f0284b3a684d316914,24,25),(0x61d1274a7ddb9b9eea294e,24,38),(0x15b19bab1701a77eceeb56,24,39),(0xaca189e2762566a9b08922,25,40),(0x60c155c680771b20bb77d26,25,46),(0x23027b21df68c4d1027fd12,25,52),(0x2437e34782500478fbf1708,26,35),(0x197a611de64d37e5a320b596,26,49),(0x66b46fa6c35736fc5bf53b8,26,53),(0x170e4d2d483b68e575608a92,26,56),(0x1f574e0508fd827993f2f9e,27,43),(0x293d7faaad4447bd14938,28,47),(0x334e0a0cbe0b5d518d0d37a,28,56),(0xa4d60f4f82357cad216a40,29,29),(0x74161c87219c45f48289d34,29,43),(0x18e91d70e3eed6a231bbdd4,29,47),(0x961b254014e3571f728b522,29,50),(0x3578ae27386816e0d570fa8,29,51),(0x94a5144f9f737609e71cea,30,40),(0xcd1e0d5a25bb439fafffe94,30,46),(0x9a5c742320e1944cfb40732,30,47),(0x122de7a76d915816da649a08,31,32),(0x9162bacba9c5ce5817f7fc,31,39),(0x10b3b24608d14fd500f63fd6,31,43),(0xd65b1b428b9fae668a0a0a,31,54),(0x84beeda745242be458e8328,32,55),(0x9e88d6e7b7ed1eb7adc0f8,33,46),(0xa5262958b63496dd9d0fe2,35,42),(0x23ff2a5ba84bea809c27a75,38,46),(0x28f2c4169b622bc1bb8b677,38,51),(0x41a56f288e90390add9e0fc,38,56),(0x26b3f4861c7e9528b591e4d,38,59),(0x61325de5a712f4fd91ce6,39,39),(0x1c4eff1b8589926b968fd8a,39,43),(0xe6f3be46dc26a0f3c343c7,39,45),(0x1df8164671b312004d9005f,39,49),(0x3aea49acad0a3d2085df259,39,58),(0x30881864fb2930e013b0107,39,59),(0x6a5610208b16e9787ee1677,40,47),(0x2b81224cb71b8ce915a155d,40,49),(0x5878b41d9f3050f7479319b,40,58),(0x7890a80d9c20eac191bc0bb,40,59),(0x26a2f7b4217e99e1c05d088,41,46),(0x7014032d141565e1cca52c,41,47),(0x30921a67e90db24ff829b59,41,51),(0x1429c8bf538b62b210b35f,42,51),(0x28deea8c991b15e16d2ff5c,42,56),(0x7c286b02a34de147029a50a,43,43),(0x257f8c9e91871c8f91a2720b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16229

namespace W113Vega13.C00.N16230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8fdb835,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013902]⟩,⟨2,0x1af744b,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x4bf7e5f,0x1001200111100,[.raw 2 0x1f7f55f 21 0x53a0f360a350533052e02210818140f013b020704]⟩,⟨2,0x3d594cf,0x110211000011,[.raw 2 0x35f5ff5 21 0x13b020704053a0f360a350533052e02210818140f]⟩,⟨2,0x13c533c,0x110201010001,[.raw 2 0x35fddfd 34 0x12f0201af3801c8376435643101c82e072812271e1f6e1d3c1a0196183203058a19]⟩,⟨2,0x2d73e9f,0x210110101100,[.raw 2 0x3dd775f 6 0x13902013502]⟩,⟨2,0x7afd7a4,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013a02]⟩,⟨2,0xba20134,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d02053a0f360a350533052e02210818140f]⟩,⟨2,0x290beda,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7838f24,0x1001010111102,[.raw 2 0x1f7755f 32 0x7d351934019631322f01962e04280126322328204618320b640301af19013b02]⟩,⟨2,0x4de4ef3,0x110110201100,[.raw 2 0x35d7f5f 27 0x13902233a233828340421022014190416021404130211020d5a17]⟩,⟨2,0xa85f3c,0x1020010001111,[.raw 2 0x1ff7f55 10 0x13102013a0139013206]⟩,⟨2,0xaf30a7,0x1010010001112,[.raw 2 0x1df7f57 34 0x1310232357d33193201af2f03c22e02c52c022a0d283222781d0a1801961206eb19]⟩,⟨2,0x8cd8a2,0x110110201110,[.raw 2 0x35d7f57 8 0x139020104013402]⟩,⟨2,0x1c1a27,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16230.length) := [(0x6976b,0,0),(0xd2e79,0,1),(0xd2ed7,0,2),(0xd2f2f,0,3),(0xd2ea0,0,4),(0xd2e86,0,5),(0xd2ebf,0,6),(0xd2e7c,0,7),(0xd2fa7,0,8),(0xd2e0e,0,9),(0xd2f75,0,10),(0xd2fbb,0,11),(0xd2e50,0,12),(0x69734,1,1),(0xd2f3e,1,2),(0xd2f14,1,3),(0xd2f45,1,4),(0xd2ed2,1,5),(0xd2e1c,1,6),(0xd2eb5,1,7),(0xd2ec7,1,8),(0xd2f15,1,9),(0xd2e92,1,10),(0xd2f1c,1,11),(0xd2f45,1,12),(0x695ed,2,2),(0xd2eed,2,3),(0xd2d75,2,4),(0xd3091,2,5),(0xd30a2,2,6),(0xd3177,2,7),(0xd2f4a,2,8),(0xd2f29,2,9),(0xd2e80,2,10),(0xd2a90,2,11),(0xd2e67,2,12),(0x6975b,3,3),(0x96a2a39,3,4),(0xd2ec4,3,5),(0xd2ed6,3,6),(0xd2eb7,3,7),(0xd2ea0,3,8),(0xd2ec9,3,9),(0xd2eb5,3,10),(0xd2ec7,3,11),(0xd2e99,3,12),(0xe87e7c0,3,13),(0xe6ccccd,3,25),(0x877fd2a2,3,35),(0x695bee89,3,45),(0x6971b,4,4),(0xd2fc3,4,5),(0xd3003,4,6),(0xd2fc8,4,7),(0xd2efe,4,8),(0xd2eda,4,9),(0xd2e9d,4,10),(0xd2c97,4,11),(0xd2e9a,4,12),(0x37dd803,4,40),(0xe40b519,4,54),(0x69739,5,5),(0xd2db3,5,6),(0xd2db2,5,7),(0xd2dd7,5,8),(0xd2fa1,5,9),(0xd2e12,5,10),(0xd2fd1,5,11),(0xd2fe1,5,12),(0x6964f,6,6),(0xd2d2f,6,7),(0xd2e9c,6,8),(0xd2ef3,6,9),(0xd2f0a,6,10),(0xd3222,6,11),(0xd2fbd,6,12),(0x6966c,7,7),(0xd2e0d,7,8),(0xd2f4a,7,9),(0xd2e7b,7,10),(0xd31ad,7,11),(0xd2fca,7,12),(0x476dcd6,7,43),(0x622c375a,7,46),(0x47c923bb,7,52),(0xa12b82fb,7,59),(0x69786,8,8),(0xd2dfa,8,9),(0xd2f83,8,10),(0xd3074,8,11),(0xd2e0c,8,12),(0x697fc,9,9),(0xd2dab,9,10),(0xd2d6b,9,11),(0xd2fc4,9,12),(0x697f9,10,10),(0xd3058,10,11),(0xd2dc5,10,12),(0x695d2,11,11),(0xd2c5d,11,12),(0x3bd7b36e,11,49),(0x1ccd20d2,11,51),(0x6c7ab6ff,11,56),(0x69799,12,12),(0x1058383c,13,46),(0xe7a7da6,13,49),(0x8b897bd,14,56),(0x9727917,14,58),(0x291d58ea,15,49),(0xf02475,18,35),(0x5883b19,18,49),(0x7aa13201,24,35),(0xf6a922,24,39),(0x2ec834,24,40),(0x159c4fd,24,53),(0x16e74976,24,57),(0xc790b9f,25,46),(0x26be3dfb,25,49),(0x785eb44,30,46),(0x104ad6fe,30,49),(0x1548eedf,30,51),(0x5100667,30,59),(0x189ff564,31,35),(0x2d807624,31,49),(0x51236df,31,51),(0x1678e34f,32,57),(0x369833f,33,51),(0x190f3e,34,39),(0xabf7e72,34,54),(0x5ce7953,35,40),(0x1367d16bc,35,45),(0xbbb9e8b,35,46),(0x62fc0718,35,51),(0x4e9a283c,35,52),(0x70840d78,35,56),(0x57f5911f,35,57),(0x18a01d28,36,46),(0xf87d92a2,36,51),(0x49cd9e,39,46),(0x10aaa20,39,53),(0xb50914,39,56),(0x1f3dc1e,39,58),(0xc0af70,40,49),(0x17a7a9b,40,58),(0x6170b98,44,49),(0x1d55dfc7,45,45),(0xaad5de2,45,47),(0x714dc7e2,45,59),(0x21894c6e,46,55),(0x207eb52b,46,59),(0x16af67e8,47,57),(0x362b86df,47,59),(0xdf43e6,51,51),(0x2b6512ce,51,53),(0x42cebe06,51,58),(0x278dd326,52,53),(0x2b881dfe,53,53),(0x330cb100,53,54),(0x135bed92,53,56),(0x52a3d505,54,55),(0x1374ecc5,54,56),(24503,55,59),(0x107b471b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbb327,![2,5,-34,0,-17,15,27,26,8,-3,3,-40,-12]),(0x573ec,![7,-9,-40,0,7,6,-40,16,13,11,10,11,24]),(0x362c7,![26,-5,-15,0,-11,-20,8,-3,27,-40,36,36,-38])]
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
theorem conclusion : AffineWireTree.Solves t16230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16230

namespace W113Vega13.C00.N16231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x28a5176fcec4380c,0x2101001010011,[.raw 2 0x377ddf5 27 0x135020a3a0a390a360531052f0a2b0220021902180214020f1e17]⟩,⟨2,0x10e451a42df1c0e86,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013902]⟩,⟨2,0x13ab6819bd1929d8e,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053a053505331e311e2e01270a1a02160a123c13]⟩,⟨2,0xce019989fb23b848,0x110201010001,[.raw 2 0x35fddfd 34 0x12f0201af3801c837643519337d3101c82e072812271e1f6e1d3c1a019618058a19]⟩,⟨2,0x36453b86e2359000,0x1000210101110,[.raw 2 0x1ff7757 10 0x1370201330130012f06]⟩,⟨2,0xc8d696edb4f90cc4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x362d3a36d327c00e0,0x2000110101100,[.raw 2 0x3fd775f 17 0x13a0205360a350220021d0216040d0f0d]⟩,⟨2,0xe40fd81b7bdcf568,0x1001010101112,[.raw 2 0x1f77757 23 0x53a053505331e311e2e01270a1a02160a123c13012f02]⟩,⟨2,0x4ce2549373d8d6a4,0x110101011002,[.raw 2 0x35ddd7f 25 0x1330131012f061e3a1e351e341e303c2e012a0a1a0c107311]⟩,⟨2,0x7e9b66dd80cecb1e,0x1001010100112,[.raw 2 0x1f777d7 25 0x1e3a1e351e341e303c2e012a0a1a0c10731101330131012f06]⟩,⟨2,0x1b8cf90b3705f45bc,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x363fc96ab5e052e,0x100102110100,[.raw 2 0x37df5df 10 0x12c0201330131012b06]⟩,⟨2,0x9f2e534c936702cc,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201330131013006]⟩,⟨2,0x22e6472a1fb96326,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x48232626ea5535ca,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020a360a3505330531052e0220021d06180f11]⟩,⟨2,0x865af73e043fff76,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330131013006012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16231.length) := [(0x3442762202305b3b0,1,14),(0x7acf716f1dc7b262,1,38),(0x3bb087eaa7841718,3,26),(0x4e18a5a29ddb860e,3,38),(0xd2f8de5257ae7944,3,40),(0x125e34e95f82dc2c2,7,38),(0x8fc2c333b93d0b38,13,14),(0x892232591981f2e0,13,35),(0x1c853c91daa6d9846,13,45),(0x14a92e816acd0756c,13,53),(0x90464c4dd4aa6b94,14,25),(0xcf945b7e41633ccc,14,35),(0x10bd60bdb863135b2,14,49),(0x16299cf7f0dd8c6b6,14,53),(0x498ef4ac978e13a02,15,49),(0x16f77b7efea66174e,15,53),(0x1806ba6e1433c3134,15,58),(0x1aa3e4d1a248402c,16,32),(0x6c7f92d56bc0a5c,16,35),(0x1f0b51a4ed8758e40,17,56),(0x13c350215d45fbb68,20,58),(0x2111e4a567518e556,22,45),(0x1f318c93f97669b82,22,46),(0x1628fa5263492e242,22,58),(0x5cbecdf8c3905334,24,24),(0x19b46b5f62d1a1000,24,51),(0x76572c36148a8ba0a,24,58),(0xad98eaef12cdd6,25,38),(0x6c7f92d56bc0a5c,25,46),(0xd8ff25aad7814b8,25,54),(0x7a92efaec46e48830,26,35),(0x4e532308cb29fe86e,26,46),(0x402c724d4dcc99516,26,49),(0x9297e05d46a13b5ba,26,53),(0x135da35d9ec8f4abe,26,58),(0x25fd42b14b8d3c88,29,32),(0x198c3aacdd88c9804,29,47),(0x5172675e6453aaffa,29,51),(0xff4dcd22502fe738,29,54),(0x56283d371b378eb08,29,58),(0x1b0103ab3e468eb80,30,46),(0x2ec62b03d16a2b41c,30,49),(0x3902abbf40440926,30,51),(0xd3c5746afcb201a8,31,32),(0x4a5e39ac112115ac,31,35),(0x1b745e5e66d298ca8,31,49),(0x13ef905c5c509f508,32,33),(0x37f92b6c5fce25192,32,44),(0x445b73739cc1a13ee,32,46),(0x48ef4447174208dfa,32,55),(0x14499e40284439b22,32,57),(0x2b2df86a344099194,33,46),(0x3e1630306a18d424c,33,51),(0x16b4e95b55f6de4d0,35,38),(0xa823808d5c9b8f8,35,39),(0x10431f2b069fc7e72,35,40),(0x2403f6de308d8e45,38,46),(0xa17db7085b43ca32,38,51),(0x67c0a4b8d1ac8f62,38,53),(0xce1df9544468618,39,45),(0x45430eac1d68fcae,39,46),(0x3731c8eb845b6af0,39,49),(0x24087f15626d5cbd,39,53),(0x40b2e1489bbeb950,39,56),(0x20b93255bd4692a,40,46),(0x1832f22e572a3d4e,40,47),(0x69ce4346a3d890cd,40,49),(0x8d9b463dd1c270a3,41,46),(0x36807fcadff6fd64,41,51),(0x404a2eb81926609f,41,58),(0x9f723630dad8fd4,42,49),(0x396df6b7c2e8b80dc,47,47),(0x3b04e1e84252213f1,53,53),(0x70245538e790713a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16231

namespace W113Vega13.C00.N16233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xde47d86,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1380201370207020106]⟩,⟨2,0x5e374bb,0x1000100111200,[.raw 2 0x1fdf57f 25 0x138021937052e192d0127021f021d061b081a0218020e3215]⟩,⟨2,0x10096d08,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x219a2dd,0x1000110121100,[.raw 2 0x1fd775f 10 0x1380207040137020104]⟩,⟨2,0x23fc77,0x121001010011,[.raw 2 0x377ddf5 10 0x1370201040136020704]⟩,⟨2,0x5aa49ea,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360207040137020104]⟩,⟨2,0x6ca8ade,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380133012b06]⟩,⟨2,0x1552b7e,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x9dcb77,0x110011000211,[.raw 2 0x35f5ff5 29 0x12d02463819371936193519331931192e0127121d1c18081608117319]⟩,⟨2,0x1738e6,0x1001010101112,[.raw 2 0x1f77757 31 0x5380f351433018731782e04270a230a221e1a02190618281201d719012f02]⟩,⟨2,0x227d091,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,0x4e4f631,0x1001010100112,[.raw 2 0x1f777d7 29 0x5360f350a340a311e2e05250a2404180410020e231501330131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16233.length) := [(0x6a730,0,0),(0xd5832,0,1),(0xd623e,0,2),(0xd5a32,0,3),(0xd54f0,0,4),(0xd5c62,0,5),(0xd581c,0,6),(0xd5890,0,7),(0xd5c61,0,8),(0xd5d5d,0,9),(0xd5c3b,0,10),(0xd57e7,0,11),(0xd5d7e,0,12),(0x6aac9,1,1),(0xd5d76,1,2),(0xd5a2b,1,3),(0xd5744,1,4),(0xd5f2e,1,5),(0xd5604,1,6),(0xd5702,1,7),(0xd5dc3,1,8),(0xd585f,1,9),(0xd5c7d,1,10),(0xd5640,1,11),(0xd5b22,1,12),(0x47c50ff8,1,36),(0x7a3c350,1,39),(0x947becb,1,40),(0x4fc41aac,1,52),(0xb20d4250,1,54),(0x6a929,2,2),(0xd5a5f,2,3),(0xd5b48,2,4),(0xd56ee,2,5),(0xd5f12,2,6),(0xd5a8a,2,7),(0xd55f5,2,8),(0xd5e75,2,9),(0xd5acd,2,10),(0xd5b38,2,11),(0xd5a7c,2,12),(0x6ad4f,3,3),(0xd5a40,3,4),(0xd5a68,3,5),(0xd5a60,3,6),(0xd5a7f,3,7),(0xd5a85,3,8),(0xd5a59,3,9),(0xd5a93,3,10),(0xd5a88,3,11),(0xd5a5f,3,12),(0x4559ecd,3,28),(0x52bba79,3,37),(0x6abc2,4,4),(0xd5aaf,4,5),(0xd58d5,4,6),(0xd5c4a,4,7),(0xd5d1e,4,8),(0xd5e48,4,9),(0xd5dc5,4,10),(0xd56e5,4,11),(0xd5b12,4,12),(0xdfe26b05,4,36),(0x6aa40,5,5),(0xd5f11,5,6),(0xd5b68,5,7),(0xd5785,5,8),(0xd5fc6,5,9),(0xd59a3,5,10),(0xd5ca5,5,11),(0xd5a8d,5,12),(0x6aa8d,6,6),(0xd5744,6,7),(0xd5f71,6,8),(0xd557a,6,9),(0xd5af5,6,10),(0xd57b2,6,11),(0xd59c9,6,12),(0x4f64b8d6,6,49),(0x6aec7,7,7),(0xd5b32,7,8),(0xd5aca,7,9),(0xd5bef,7,10),(0xd580a,7,11),(0xd5a56,7,12),(0x63bdabff,7,36),(0xc903ec3,7,54),(0x6a8f8,8,8),(0xd5ece,8,9),(0xd597a,8,10),(0xd5d98,8,11),(0xd5cef,8,12),(0x6a6e4,9,9),(0xd5704,9,10),(0xd5c10,9,11),(0xd5699,9,12),(0x6abc0,10,10),(0xd5dad,10,11),(0xd593d,10,12),(0x6ab03,11,11),(0xd5b39,11,12),(0xfddc5d8,11,25),(0x1a995db3,11,30),(0x43125c83,11,35),(0x6abf3,12,12),(0x9b3d3e2,13,49),(0x1881f21,15,46),(0x24d7ad7e,15,49),(0x12390c60,15,51),(0xc39a4f5,16,46),(0x9b99b4c,16,49),(0x29f4510,17,49),(0xd4714e,18,51),(0x1daeeaaf,20,46),(0x147a6096,20,49),(0xa8a05b7,20,51),(0x120eabf6,21,46),(0x415f30d,21,49),(0xd6b5ee,23,49),(0xf4c0104,23,51),(0x5cf847c2,24,35),(0x20cdfda2,24,56),(0xb4ce2b,25,39),(0x36402a,25,40),(0xa68a4e4,25,46),(0x37f725f,25,54),(0x6ca1a64,25,55),(0x29f10f0,26,49),(0xcf5eebe,27,49),(0x12c031f3,27,51),(0x969491f,28,49),(0x6a2c7d8,29,36),(0x2aca8b9f,29,51),(0x37ca938,30,36),(0xfc1deaa,30,46),(0x805c4bc,30,54),(0x1d99dcd9,31,34),(0xe31b42,32,39),(0xa006a,32,40),(0x1e31e2e,32,46),(0xdc1c22,33,46),(0x4bb6580,33,51),(0x910508e,34,36),(0x1a2cec43,34,45),(0x4113efe1,34,47),(0x985ce71,35,40),(0xb061b922,35,53),(0x18da515d,35,55),(0x61c43b42,36,46),(0x127bc6ca,36,47),(0x1b5fca60,36,51),(0x9cface95,36,55),(0x1ea57fd,39,55),(0x199fe31,39,56),(0x1e058b8,40,55),(0x35e0ae2,40,56),(0x867cccb,44,46),(0x6b425d2,46,46),(0x1ad94fba,46,56),(0x9278f90,51,54),(0x19ab2c05,53,55),(0x21a47d12,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1153d5,![5,-35,-28,0,19,2,-23,40,15,14,24,-29,-8]),(0x58c8e,![38,16,-40,0,21,-18,21,3,-36,19,-3,11,4]),(0x19ce49,![32,36,-38,0,-4,-40,39,23,1,23,-1,16,-17]),(0xcc193,![12,37,22,0,21,-13,13,-11,-13,-32,-40,39,-5]),(46794,![37,-20,-13,0,20,20,-21,8,20,-40,-1,-8,-19]),(0xadf39,![40,6,-40,0,11,-21,26,7,-21,21,2,-3,-1]),(0xc1cad,![2,-25,-18,0,2,-19,-25,7,30,37,21,-40,-3]),(0x6a93d,![2,9,16,0,-10,-7,-10,0,40,-21,-6,7,-22])]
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
theorem conclusion : AffineWireTree.Solves t16233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16233

namespace W113Vega13.C00.N16236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x617dcb68f1c504d5df40fa40,0x112011000011,[.raw 2 0x35f5ff5 21 0x1380205370f360a350533052e022108180a011411]⟩,⟨2,0x24a82e21dc30afffbe4bc9e4,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053a0536053505331e31232e01270a1a0a1202103c15]⟩,⟨2,0x59fcab22b8f36b60fc1501e6,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360207040137020104]⟩,⟨2,0x1872d5c352f54daf6403a7be,0x110211000011,[.raw 2 0x35f5ff5 23 0x13802240405370f360a350533052e022108180a011411]⟩,⟨2,0x87b14dbe1ced12f223dd492,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5370f360a350533052e022108180a011411013802]⟩,⟨2,0xe9d4338a6823a122e23cc90,0x1020100111100,[.raw 2 0x1fdf55f 8 0x136020404013802]⟩,⟨2,0x43aecc0052956edfb78a6414,0x1101001010012,[.raw 2 0x177ddf7 27 0x135020a3a05380f3605330a31142f0f2e1422021f041e04181417]⟩,⟨2,0x1efdab3112c0ed9f1b9c34ba,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d0205370f360a350533052e022108180a011411]⟩,⟨2,0x2aeaacb59cf9dbe41620e48e,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x4a8d69822de18effc6429aa,0x1110010001112,[.raw 2 0x15f7f57 27 0x131020b040f3a143614330f32192f232e0a240221041d04192815]⟩,⟨2,0x6fa2867e6397fd02b8855aaa,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13a02220401380136012c020108]⟩,⟨2,0x79cc6e148d4d17420d8c80c,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x855329887e08e6678a65650,0x1001010100112,[.raw 2 0x1f777d7 29 0x53a05360a350a340530192e0a2402180610020e1e1501330131012f06]⟩,⟨2,0x67d7447e4db0b0ddf939098,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330131012c06]⟩,⟨2,0x1bb9faeb89c9b1165c156b6,0x10110101102,[.raw 2 0x3dd775f 27 0xa3a05380f3605330a31142f0f2e1422021f041e04181417013502]⟩,⟨2,0x111f910eb6eb05de522f1b26,0x1001010101112,[.raw 2 0x1f77757 25 0x53a0536053505331e31232e01270a1a0a1202103c15012f02]⟩,⟨2,0x12beff6b0577c81a16a04356,0x110101200110,[.raw 2 0x35ddfd7 14 0x1380136012c020108013a022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16236.length) := [(0x6ab0ab5e4d04aa7e7d7a5c02,1,39),(0x869cb42ed6bb5a12f856ef20,11,25),(0xc307705b56c143cc039da546,13,46),(0x34ca58efab61404b9950d470,13,49),(0xb9b04dd8fd222fb9048b4528,13,54),(0x4831d9939b430b4443668548,13,58),(0x4554e92965bbdd69e3044536,14,49),(0x521ebfec4a82ddd34b678572,14,57),(0x78073792c70437342548f544,15,49),(0x15fc7b3aa40c186e7d81e314,15,58),(0x23b78887395d822ffd788aa8,16,16),(0x37f87cba172171461f46a566,16,44),(0x69eece76fb5caaaa49689234,17,35),(0x64fc5bbde5c642a6c474458,17,44),(0x5c8a5050b14bca458cc00c4e,17,53),(0x54a519a96aa94aed11bcfe48,18,25),(0x149ff53d01557323c2081556,19,53),(0xd62fa61be39b67daba7e29a0,22,36),(0x44176f3de6fa1a6936f6b546,22,44),(0xe9b5eb4e4b4d12d3eca98144,22,57),(0x1af57979172508c85a0ce9f4,23,24),(0x122e4c48faa061ed6a5e2994,24,25),(0x517281a9ab9a3f7cd156bb58,24,29),(0x19eba118d64311118d76930f4,24,46),(0xb503fa1ed4973eb3f6754730,24,50),(0x4d80a35547914c46c91efe3c,24,52),(0x22a89ad88f37682d5d59c03cc,24,54),(0x52490c2d677e65484011830e,24,58),(0x2cf93273e3808e0b1d550776,25,46),(0x6d43e9c95a9a9b7441dcc1de,25,54),(0x8cb6d215e770c4acf5cdd44,25,55),(0x56ac2e45cbcba17af8a77f7e,26,46),(0xf4cee2cb2049e512dc653a6e,26,49),(0x28982087b98a315e4141f9d8,26,58),(0x1937d2aa7d147e754df71ebc,27,29),(0xb140f9f9d39c26679d4b2a4,27,55),(0x9d5c9c96d7f93a9189dbb830,28,36),(0x48f5620887f434e0c73c13b8,29,29),(0x31045f3a430d55e38f1968dc,29,31),(0x70cdbe851f92ebd291c66ce,29,39),(0x6b02b95fb0ae8ab8a440da08,29,47),(0x4347438bfc3240dd107129e,29,50),(0xab268de6a1b079db634164ae,29,57),(0x85370bad74d9b2a29c243938,29,58),(0x35b29e721c56efc03e41bfd6,30,54),(0xdd08d6ffc58405be65a852c,31,32),(0x71325334b2a656b002af4b04,31,34),(0x84625654c2239cb2c8c00230,31,35),(0xe7844ac489bf00b2edaa7d4,31,55),(0x19555b6ab5a321b8be13a06,32,39),(0x42c4a2c0f1c057ac9e8ce8ac,32,51),(0x39642fa8ac5035835de430c6,32,53),(0xb23e0ad5cfaa45a6ed724bcc,33,44),(0x43b9be33636e4082c2351f10,33,49),(0x37dfab83a2932edbc5cc689c,33,53),(0x1fa7158a0435f37b8f58103a,33,54),(0x2072b8d6f61cf3ecec17f612,34,40),(0x13670169e49c7c67a4d01e68,34,42),(0x1102be2ae9940ec8ef9f14d8,35,39),(0x84acb8dff11cbb644a52a0c,35,42),(0xb972bed38ed63854a8ad21a,36,40),(0x6159d04dcda664ed8479e4,38,46),(0x18e14a8e965116cc4f14a3f6,38,51),(0x23b1f620a4294912750de,39,39),(0x2d7c467ccf5ae3f5537dee2,39,44),(0x34510f7bcc7e1419ebff90a,39,51),(0x198317d8d0ca420e6752964b,39,54),(0x1985a6be85a54e07ed530512,39,57),(0x2b2c5132cadac40fca098a7,40,47),(0x28a60c4ba34dbe3fb2294a4c,40,49),(0x3890586474d7062317f3dec,40,56),(0x40bad1829e99bc84b372efd,40,57),(0xb7b760183d83ae3b7c0fcf3,41,46),(0x14c6aef9f5dbafb26afc50fe,41,55),(0x1539e1688b69c5eccf99d394c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16236

namespace W113Vega13.C00.N16237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2fad47b25d4dc1f040e6e,0x112011000011,[.raw 2 0x35f5ff5 21 0x1380205370f360a350533052e022108180a011411]⟩,⟨2,0x241a9f820f86458fc1104,0x1001011210001,[.raw 2 0x1f75dfd 12 0x134020704013a0133013106]⟩,⟨2,0x316180dddd19adb86cf4,0x110211000011,[.raw 2 0x35f5ff5 23 0x13802240405370f360a350533052e022108180a011411]⟩,⟨2,0x201fd21ecf2f310f42c6,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020704013502]⟩,⟨2,0x108a4d92dc962cb0752f4,0x121001010011,[.raw 2 0x377ddf5 10 0x1370201040136020704]⟩,⟨2,0x1af5c8c65a4a3884cd054,0x1020100111100,[.raw 2 0x1fdf55f 8 0x136020404013802]⟩,⟨2,0x1905df486d22969cd4734,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x6401383b87e5af75a3b4,0x10112101100,[.raw 2 0x3dd775f 12 0x13901360133020708013502]⟩,⟨2,0x10f3d17844ff1558f645a,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d0205370f360a350533052e022108180a011411]⟩,⟨2,0xefc0286c4546a70ed4a4,0x1101001010012,[.raw 2 0x177ddf7 16 0x13502013601330131012f012e02070c]⟩,⟨2,0x1b588aabaf0e3472c1b8e,0x110110201110,[.raw 2 0x35d7f57 12 0x13a01330131020708013402]⟩,⟨2,0x2a9ab930df5590c85336c,0x110101010002,[.raw 2 0x35dddff 30 0x12f0205360f3514336e31642e03270a23181a021906182012021001af19]⟩,⟨2,0x1dfb20615c8ec382869e,0x1021011011001,[.raw 2 0x1f75d7d 14 0x13701330132023102070a013a02]⟩,⟨2,0x82d81d22f056f49b1c6c,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x2473a345cf87ed845f7ae,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x1b5dc172d9574e8476740,0x1001010100112,[.raw 2 0x1f777d7 29 0x5360f350a340a311e2e05250a2404180410020e231501330131012f06]⟩,⟨2,0x1dcbcb0d32c73b8e140c,0x10110101102,[.raw 2 0x3dd775f 16 0x13601330131012f012e02070c013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16237.length) := [(0x1790254ca435b5a1cc66,1,39),(0x158b39189af68b6d798e8,3,38),(0x10e4bcbff6ae06467011c,3,40),(0x25081b174b8c467b8fadc4,11,58),(0x53d013bd988d4ed41fdea,13,46),(0x3a37bf959938fbfe99866,13,49),(0x57d8e38a9959a0be8192,13,54),(0x595c3a9e5af51d6b39d34,14,35),(0x12c89e6649f640d064fc4,14,57),(0x47debb4ea18d86f6f2850,15,34),(0x324709229a9c71d594c64,15,46),(0x796900e282f391d50764a,15,49),(0xd4e9b8a531a51413c182,16,53),(0x6a0ba3822f384bc4f962e,16,58),(0x20fb1ee771a91f8bd96e2,17,51),(0x3cd033d19058d30801514,18,25),(0x103166ba4c8a942197fd8,24,24),(0x1fa411781bb8a2bfeec18,24,25),(0x30d691a377b653c6c8738,24,29),(0x2ff440bab6d634ef6e0c,24,33),(0x1af47434c28dbfcd1012c,24,46),(0xacf034d084a0c9573640,24,50),(0x492a2cbe3e5612e3859d8,24,54),(0x280e0935298c9ed2c042c,24,57),(0x47a42a056ec8c3e428e38,24,58),(0x9c0850d4ef2c25adcda,25,40),(0x7defe575e73b5e3bafa98,25,46),(0x1e49b8b764d5715663a86,25,49),(0x5e6fe16aadedf54acf99a,25,54),(0x74173ef770760ede3acb0,25,55),(0xd396dd903ff888547bbe,26,46),(0x716bc0dfa3029b9549b2,26,49),(0x3f536b6c26b40df370d14,27,51),(0x1a1fd5154177cc748d4c8,27,57),(0x1cf893aeb715f1e870afe,28,51),(0x375e9638d903fe7851050,29,31),(0x8ee730d31472fd9ee92a8,29,36),(0x5cababdcc7a48c2df75c,29,39),(0x609fe90412214e39d03ec,29,47),(0x9bba5360e4dd8c4b83906,29,56),(0x253d0a64231ad2a52108,30,46),(0xc667976de9897a2285140,31,35),(0xd42a958e6891709cead6a,31,49),(0x40e4233b1694f11afa28c,31,55),(0x70adf7a9ed4ce563c088,31,58),(0x19dfe53c2936ac0843b6e,32,44),(0x8ee32aee5b42d06ff253a,32,53),(0x31b56b82ebd211a01a80c,33,53),(0x1408d418cd36061ab14e,34,40),(0xfbfbbd61bbc98bc7e818,36,38),(0x4e95a17319d52ee48a07,38,46),(0xb2b6d3ed7afa8dc907b5,38,49),(0x8356ba2e201f2faf939,38,58),(0xbbd01d350f3fe712e683,39,49),(0xa4cab9a251b4d88d8155,39,51),(0x4d23c038d6164b239f,39,53),(0xbc51c05c63d38a49fde4,39,55),(0xa52bb83b55c5cf339ac8,39,57),(0xd00f4827b773cd46a11b,39,58),(0x73e1e836eb5ccc1a9ef9,40,47),(0x3b48f54c245ad2ac80c,40,51),(0x1a5e156bb387fbde7aa8,40,55),(0x9e3fa5a9074ecc759eba,41,49),(0x81c3a75a07d6667c15dd,42,49),(0x201224e2b9f004b2cfe5,42,57),(0x67fa45e7a5a338b8d87a6,44,44),(0x1d3292fc2739c8488aa7,44,54),(0x2a46672ab27f93f406e7f,44,58),(0x43cd98e9b67bedba527fb,45,58),(0x122376eb6ad2ca49bac9f1,46,57),(0x1007db8d6acf960ac9499b,47,47),(0x8deb3399b1e01b21c6c68,50,50),(0x710ccde3557997d89c865,51,54),(0x1708cfddd87f454dc2722c,53,53),(0x258a28b131819797e0540,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16237

namespace W113Vega13.C00.N16239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5107efee30b4eadaa,0x112011000011,[.raw 2 0x35f5ff5 21 0x1380205370f360a350533052e022108180a011411]⟩,⟨2,0x2ab67738f18d024c2,0x1001012010011,[.raw 2 0x1f77df5 10 0x13a0201360133012d06]⟩,⟨2,0x19d42ce5a46d235f2,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x87ca6adfa54705a6,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5370f360a350533052e022108180a011411013802]⟩,⟨2,0xe22ec3536a2b0cc2,0x1020100111100,[.raw 2 0x1fdf55f 8 0x136020404013802]⟩,⟨2,0x40dc4eb96f752b14e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390131012c06013802]⟩,⟨2,0x22c5024297fa4e0de,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020704013502]⟩,⟨2,0x53e4dbb9f66e5cd6,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360207040137020104]⟩,⟨2,0x4bc75904c98dc529c,0x1001010210011,[.raw 2 0x1f77df5 12 0x13a02220401360133012d06]⟩,⟨2,0x29c5dde09a43c38e,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053905332831232e0127081a02190a1202113c13]⟩,⟨2,0x2ab3c57d1668d0008,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d0205370f360a350533052e022108180a011411]⟩,⟨2,0x150aba4d4c0a3ee8a,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020a3905350a330a321931142e01271424021f021d081814012319]⟩,⟨2,0x1f7fbef4c8f281fb4,0x1001010101112,[.raw 2 0x1f77757 23 0x53905332831232e0127081a02190a1202113c13012f02]⟩,⟨2,0xe393a165003aac72,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x1063c17e91b4ed34,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,0x13d127fd2c6484656,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1851bd29da347888a,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x6f8c93988dbce4d8,0x1010010001112,[.raw 2 0x1df7f57 25 0x1310205390538053305320f2f412e372c0228141d18127d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16239.length) := [(0x2ece218543a5d26194,1,18),(0x31e1aad7ba7c2659e,1,39),(0x15f4f348f7ea21e7dc,1,54),(0x8b31199d23bbb0584,3,24),(0x2cff14d4ccd68112e,4,54),(0x499d9b0b816895c32,13,46),(0x95f51a050e0f85486,13,49),(0x3f8169ff966627c0,14,35),(0xc54fea4b0731fc43a,14,49),(0x4b517eaa8e0db3b58,15,36),(0x15c94cf96ead1799e,15,54),(0x918d5871029ac4c36,16,46),(0x30610d53840a7367e,16,53),(0x38ea4b7882d6916b4,17,51),(0x12dee91c6b3dfaabb4,18,35),(0x268cee807c428a76,18,57),(0x41c01804c099b9bd6,23,51),(0x316d20380d32e67ae,23,58),(0x643d9000b8d626e1c,24,25),(0x553859c9ce11cfc18,24,29),(0x20ae65b0718e9c63c,24,36),(0xd80360f45ee74ec9c,24,46),(0x5b70d55462439dab2,24,51),(0x165e440bfd3479f9e6,24,54),(0x859cc908db89811f6,24,57),(0x4b0e7a646d83d854e,25,46),(0xf831dbc4a21ce7188,25,47),(0x2298025b2cc3d27d2,25,49),(0x2bd0e0d58eedf63a4,25,52),(0x9b71aea09c040328,25,55),(0x97933fe107d8ad99a,25,57),(0x1b92f279203c5a674,25,58),(0xca8eaba0b355b4088,26,36),(0x1226767db566699ba8,26,49),(0x24280ab919fecb4f08,29,36),(0x67c0863449a1c77f4,29,46),(0x1a9f21fbbf535dc30e,29,56),(0x6d7cad75588a8e982,30,46),(0x703f6a7072d330e6e,30,54),(0x3cb49585033a629d2,32,53),(0x1087a75dd79c2f3774,32,54),(0x10eb7615cfc7719d36,32,56),(0x18616a2fe16676f10,34,40),(0x5919a2769be2e0a6,35,39),(0x1e96359b6843480626,35,44),(0x10a030d58938da980,35,45),(0x23452d136ba5446f42,35,53),(0xb5be066afcc2bee0c,36,55),(0x2b4564b0e25dc9fc,38,51),(0x7217c4367a55e084,40,47),(0x1d2bd11127fcb4674,40,49),(0x88e16630d35ec1b,40,55),(0xbee9840d93653c8b,41,46),(0x205b1370f4b1479ea,41,49),(0x84b6e59e39d4b0b67,43,58),(0x20b3f868c124433b6b,44,53),(0x1a094d884140f06453,44,54),(0x9b27bf247645859fa,46,46),(0x1a8d875525bfeac97d,46,58),(0x17ff8ba17009a32df8,47,47),(0x89171acbffa731d34,47,51),(0x1d3e0c87bc9f14d057,47,57),(0xc9d6c9c53514f9dca,49,53),(0x81e31d96bdb587ee7,50,51),(0x1208a6a50e2e18a67b,50,58),(0x1c777732e08b9674ff,51,55),(0x6338ee40551e8893f,52,57),(0x214a0312d47ef52796,53,53),(0xf7be3e7e2ed34cc5,53,57),(0x1326d4ec8eddfe98f6,54,58),(0xe72c8b40bd061a038,55,56),(0xdc38a470f9aa89660,56,56),(0x9c3b122da48d7dc96,57,57),(0x99a7411e048811274,57,58)]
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
theorem conclusion : AffineWireTree.Solves t16239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16239

namespace W113Vega13.C00.N16240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x473be42a5fef00ee,0x1001011210001,[.raw 2 0x1f75dfd 10 0x134020704013a020104]⟩,⟨2,0x480bbff880f34c76,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013a02]⟩,⟨2,0x126a983799266bae,0x1201011010011,[.raw 2 0x1f75df5 8 0x135020704013a02]⟩,⟨2,0x24842bcad6827814,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360207040137020104]⟩,⟨2,0x165f23eb15a4e9b8,0x112011000011,[.raw 2 0x35f5ff5 21 0x1380205370f360a350533052e022108180a011411]⟩,⟨2,0x3bede7a86db87fea,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390131012c06013802]⟩,⟨2,0x2c56ed02ce36787e,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5370f360a350533052e022108180a011411013802]⟩,⟨2,0x13022be165963440,0x121001010011,[.raw 2 0x377ddf5 10 0x1370201040136020704]⟩,⟨2,0x2929601655b68c1e,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020136020704]⟩,⟨2,0x63dedf017bad5b92,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053905332831232e0127081a02190a1202113c13]⟩,⟨2,0x3caba509e64464d6,0x110110201110,[.raw 2 0x35d7f57 10 0x13a0207020106013402]⟩,⟨2,0x273fda83adf73172,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020a3905350a330a321931142e01271424021f021d081814012319]⟩,⟨2,0xb7fe988225934c0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,0x49c53d577581aa40,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d0205370f360a350533052e022108180a011411]⟩,⟨2,0x6b8902d294e7504,0x1001010101112,[.raw 2 0x1f77757 23 0x53905332831232e0127081a02190a1202113c13012f02]⟩,⟨2,0x19f3cafc594c9f74,0x1001010100112,[.raw 2 0x1f777d7 31 0x5390536053505340531142e0a24021902180210040e191701330131012f06]⟩,⟨2,0x39db5cca7b2d7c54,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x45552387385b96e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0xa89888f2a100c7a,0x1101001010012,[.raw 2 0x177ddf7 27 0x135020a3a0538053605330f310f2f0a2e021e0219041802170f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16240.length) := [(0xb22c06aa14c7b8ae,1,39),(0xbcc087476a302bc0,13,46),(0x36e0246183f6ea58,13,49),(0xd0e2e03ed592f1b4,13,53),(0x9a8ca3e5200f5bc4,14,35),(0x243ce17e8a2b72b2,14,46),(0x7f1bbacd541d9896,14,49),(0x7b4ce526da0e8a4,14,53),(0xaa4797531c2aabcc,15,36),(0xa6cd6eac0fdb176e,15,46),(0xcc72a3d6a992e74,15,49),(0x6bec3f3786f3331a,15,53),(0xbe897317ee47bf50,15,57),(0xa990424a31a24e12,15,58),(0x86332c3881053e68,16,49),(0x49d7be7a67ef413a,17,53),(0x6324e821ebfba2c4,18,25),(0x5ee683cfddf5f3d8,18,32),(0x13e5377393ec784,18,55),(0x35de50f4673c2146,19,53),(0x71dfc8a59992457c,20,24),(0x5017f8be3b69df2c,23,25),(0xd7de49383979fc72,23,51),(0x1333a26a0b45b4278,23,55),(0x53909a8ed4bb6598,24,25),(0x52234756fb3e5b18,24,29),(0xa402fe0a3a8d2fe,24,51),(0x7ee714c88fb296f2,24,54),(0x16ab45e99fbf1b4c,25,31),(0x1bd0bc6facce256,25,40),(0xc59f70356532a4ea,25,46),(0x236e518d5c4daea,25,47),(0x106a259360258a12,25,49),(0x5fdd3e42e1eb1eec,25,54),(0xae35415d2ec4b00c,25,55),(0x46ee0953e439fe74,26,46),(0x14d223bfb9d4db652,26,49),(0xff445e87638e7956,26,53),(0x4a1647707d6351ec,28,36),(0x51f47f7bd82b7ee4,29,31),(0x14624e1c7aa94b226,29,47),(0x6c20a158024fc35a,29,51),(0x169be56be70ecc512,29,56),(0x2e0b9203ec830606,29,57),(0xa4bff88be0ac7be0,30,46),(0x4a60c3d0d866df6,30,49),(0x66c79a150d1c3bea,30,54),(0x157d6b655249d4cfc,30,58),(0x6c9240a60f60ba04,31,32),(0x1ba96118a0e4b6d0,31,35),(0x3251023612fc8c94,31,46),(0x16126a21ce46e1794,31,49),(0x6d85cd6017ee7c84,31,55),(0x1dd1f6119ba75d04,32,50),(0xd38a90feb173ffba,32,53),(0x17cb9c56f0a6042a,33,44),(0xc56404a6d52c2ac2,33,53),(0x1abb81378b506972,36,41),(0x608294359fefce9,38,46),(0xeaab43affed9fe9,38,49),(0x299523d43fcaeb37,39,55),(0x1eb49682ce84a34,40,46),(0x4f88e92ad391946,40,47),(0x372cae5e6c67b39f,40,49),(0x2416ac61db3d9cf,40,55),(0x19ff8bfe60c0f07a,41,49),(0x9994d295b97fafb7,44,54),(0x3fb4cc2c09d7474,44,58),(0x10f861a67532bee93,45,46),(0x58c48a01c4d3c88c,47,51),(0x9b0545e65ca0fb03,53,53),(0xc5d1c4163ebdce0e,56,56),(0xf7f81af32a63a3ca,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16240

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16240 : AffineWireTree.Solves t16240 goal := N16240.conclusion
theorem solve16239 : AffineWireTree.Solves t16239 goal := N16239.conclusion
theorem solve16238 : AffineWireTree.Solves t16238 goal := AffineWireTree.combine t16238 l16238 goal solve16239 solve16240
theorem solve16237 : AffineWireTree.Solves t16237 goal := N16237.conclusion
theorem solve16236 : AffineWireTree.Solves t16236 goal := N16236.conclusion
theorem solve16235 : AffineWireTree.Solves t16235 goal := AffineWireTree.combine t16235 l16235 goal solve16236 solve16237
theorem solve16234 : AffineWireTree.Solves t16234 goal := AffineWireTree.combine t16234 l16234 goal solve16235 solve16238
theorem solve16233 : AffineWireTree.Solves t16233 goal := N16233.conclusion
theorem solve16232 : AffineWireTree.Solves t16232 goal := AffineWireTree.combine t16232 l16232 goal solve16233 solve16234
theorem solve16231 : AffineWireTree.Solves t16231 goal := N16231.conclusion
theorem solve16230 : AffineWireTree.Solves t16230 goal := N16230.conclusion
theorem solve16229 : AffineWireTree.Solves t16229 goal := N16229.conclusion
theorem solve16228 : AffineWireTree.Solves t16228 goal := AffineWireTree.combine t16228 l16228 goal solve16229 solve16230
theorem solve16227 : AffineWireTree.Solves t16227 goal := AffineWireTree.combine t16227 l16227 goal solve16228 solve16231
theorem solve16226 : AffineWireTree.Solves t16226 goal := N16226.conclusion
theorem solve16225 : AffineWireTree.Solves t16225 goal := N16225.conclusion
theorem solve16224 : AffineWireTree.Solves t16224 goal := N16224.conclusion
theorem solve16223 : AffineWireTree.Solves t16223 goal := N16223.conclusion
theorem solve16222 : AffineWireTree.Solves t16222 goal := N16222.conclusion
theorem solve16221 : AffineWireTree.Solves t16221 goal := AffineWireTree.combine t16221 l16221 goal solve16222 solve16223
theorem solve16220 : AffineWireTree.Solves t16220 goal := AffineWireTree.combine t16220 l16220 goal solve16221 solve16224
theorem solve16219 : AffineWireTree.Solves t16219 goal := AffineWireTree.combine t16219 l16219 goal solve16220 solve16225
theorem solve16218 : AffineWireTree.Solves t16218 goal := AffineWireTree.combine t16218 l16218 goal solve16219 solve16226
theorem solve16217 : AffineWireTree.Solves t16217 goal := AffineWireTree.combine t16217 l16217 goal solve16218 solve16227
theorem solve16216 : AffineWireTree.Solves t16216 goal := N16216.conclusion
theorem solve16215 : AffineWireTree.Solves t16215 goal := N16215.conclusion
theorem solve16214 : AffineWireTree.Solves t16214 goal := AffineWireTree.combine t16214 l16214 goal solve16215 solve16216
theorem solve16213 : AffineWireTree.Solves t16213 goal := N16213.conclusion
theorem solve16212 : AffineWireTree.Solves t16212 goal := N16212.conclusion
theorem solve16211 : AffineWireTree.Solves t16211 goal := AffineWireTree.combine t16211 l16211 goal solve16212 solve16213
theorem solve16210 : AffineWireTree.Solves t16210 goal := N16210.conclusion
theorem solve16209 : AffineWireTree.Solves t16209 goal := AffineWireTree.combine t16209 l16209 goal solve16210 solve16211
theorem solve16208 : AffineWireTree.Solves t16208 goal := N16208.conclusion
theorem solve16207 : AffineWireTree.Solves t16207 goal := N16207.conclusion
theorem solve16206 : AffineWireTree.Solves t16206 goal := N16206.conclusion
theorem solve16205 : AffineWireTree.Solves t16205 goal := AffineWireTree.combine t16205 l16205 goal solve16206 solve16207
theorem solve16204 : AffineWireTree.Solves t16204 goal := N16204.conclusion
theorem solve16203 : AffineWireTree.Solves t16203 goal := N16203.conclusion
theorem solve16202 : AffineWireTree.Solves t16202 goal := AffineWireTree.combine t16202 l16202 goal solve16203 solve16204
theorem solve16201 : AffineWireTree.Solves t16201 goal := AffineWireTree.combine t16201 l16201 goal solve16202 solve16205
theorem solve16200 : AffineWireTree.Solves t16200 goal := AffineWireTree.combine t16200 l16200 goal solve16201 solve16208
theorem solve16199 : AffineWireTree.Solves t16199 goal := AffineWireTree.combine t16199 l16199 goal solve16200 solve16209
theorem solve16198 : AffineWireTree.Solves t16198 goal := AffineWireTree.combine t16198 l16198 goal solve16199 solve16214
theorem solve16197 : AffineWireTree.Solves t16197 goal := N16197.conclusion
theorem solve16196 : AffineWireTree.Solves t16196 goal := N16196.conclusion
theorem solve16195 : AffineWireTree.Solves t16195 goal := AffineWireTree.combine t16195 l16195 goal solve16196 solve16197
theorem solve16194 : AffineWireTree.Solves t16194 goal := AffineWireTree.combine t16194 l16194 goal solve16195 solve16198
theorem solve16193 : AffineWireTree.Solves t16193 goal := AffineWireTree.combine t16193 l16193 goal solve16194 solve16217
theorem solve16192 : AffineWireTree.Solves t16192 goal := AffineWireTree.combine t16192 l16192 goal solve16193 solve16232
theorem solve16191 : AffineWireTree.Solves t16191 goal := N16191.conclusion
theorem solve16190 : AffineWireTree.Solves t16190 goal := N16190.conclusion
theorem solve16189 : AffineWireTree.Solves t16189 goal := AffineWireTree.combine t16189 l16189 goal solve16190 solve16191
theorem solve16188 : AffineWireTree.Solves t16188 goal := N16188.conclusion
theorem solve16187 : AffineWireTree.Solves t16187 goal := N16187.conclusion
theorem solve16186 : AffineWireTree.Solves t16186 goal := N16186.conclusion
theorem solve16185 : AffineWireTree.Solves t16185 goal := AffineWireTree.combine t16185 l16185 goal solve16186 solve16187
theorem solve16184 : AffineWireTree.Solves t16184 goal := AffineWireTree.combine t16184 l16184 goal solve16185 solve16188
theorem solve16183 : AffineWireTree.Solves t16183 goal := AffineWireTree.combine t16183 l16183 goal solve16184 solve16189
theorem solve16182 : AffineWireTree.Solves t16182 goal := N16182.conclusion
theorem solve16181 : AffineWireTree.Solves t16181 goal := AffineWireTree.combine t16181 l16181 goal solve16182 solve16183
theorem solve16180 : AffineWireTree.Solves t16180 goal := N16180.conclusion
theorem solve16179 : AffineWireTree.Solves t16179 goal := N16179.conclusion
theorem solve16178 : AffineWireTree.Solves t16178 goal := N16178.conclusion
theorem solve16177 : AffineWireTree.Solves t16177 goal := AffineWireTree.combine t16177 l16177 goal solve16178 solve16179
theorem solve16176 : AffineWireTree.Solves t16176 goal := AffineWireTree.combine t16176 l16176 goal solve16177 solve16180
theorem solve16175 : AffineWireTree.Solves t16175 goal := AffineWireTree.combine t16175 l16175 goal solve16176 solve16181
theorem solve16174 : AffineWireTree.Solves t16174 goal := N16174.conclusion
theorem solve16173 : AffineWireTree.Solves t16173 goal := N16173.conclusion
theorem solve16172 : AffineWireTree.Solves t16172 goal := N16172.conclusion
theorem solve16171 : AffineWireTree.Solves t16171 goal := AffineWireTree.combine t16171 l16171 goal solve16172 solve16173
theorem solve16170 : AffineWireTree.Solves t16170 goal := N16170.conclusion
theorem solve16169 : AffineWireTree.Solves t16169 goal := N16169.conclusion
theorem solve16168 : AffineWireTree.Solves t16168 goal := AffineWireTree.combine t16168 l16168 goal solve16169 solve16170
theorem solve16167 : AffineWireTree.Solves t16167 goal := AffineWireTree.combine t16167 l16167 goal solve16168 solve16171
theorem solve16166 : AffineWireTree.Solves t16166 goal := AffineWireTree.combine t16166 l16166 goal solve16167 solve16174
theorem solve16165 : AffineWireTree.Solves t16165 goal := AffineWireTree.combine t16165 l16165 goal solve16166 solve16175
theorem solve16164 : AffineWireTree.Solves t16164 goal := N16164.conclusion
theorem solve16163 : AffineWireTree.Solves t16163 goal := N16163.conclusion
theorem solve16162 : AffineWireTree.Solves t16162 goal := AffineWireTree.combine t16162 l16162 goal solve16163 solve16164
theorem solve16161 : AffineWireTree.Solves t16161 goal := N16161.conclusion
theorem solve16160 : AffineWireTree.Solves t16160 goal := AffineWireTree.combine t16160 l16160 goal solve16161 solve16162
theorem solve16159 : AffineWireTree.Solves t16159 goal := N16159.conclusion
theorem solve16158 : AffineWireTree.Solves t16158 goal := N16158.conclusion
theorem solve16157 : AffineWireTree.Solves t16157 goal := AffineWireTree.combine t16157 l16157 goal solve16158 solve16159
theorem solve16156 : AffineWireTree.Solves t16156 goal := AffineWireTree.combine t16156 l16156 goal solve16157 solve16160
theorem solve16155 : AffineWireTree.Solves t16155 goal := AffineWireTree.combine t16155 l16155 goal solve16156 solve16165
theorem solve16154 : AffineWireTree.Solves t16154 goal := AffineWireTree.combine t16154 l16154 goal solve16155 solve16192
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v15751 : Valid t15751 x := by
      refine push_valid 38 t15750 ⟨l15750, false⟩ x v15750 ?_
      change 0 ≤ evalLinear l15750 x
      rw [e15750]
      exact hpos 5263 (by decide)
    have e15751 : evalLinear l15751 x = signedMass w 3215 := eval_mask w 3215 l15751 (by decide +kernel)
    have v16023 : Valid t16023 x := by
      refine push_valid 38 t15751 ⟨negLinear l15751, true⟩ x v15751 ?_
      change 0 < evalLinear (negLinear l15751) x
      rw [evalLinear_neg, e15751]
      exact neg_pos.mpr (hneg 3215 (by decide))
    have e16023 : evalLinear l16023 x = signedMass w 5255 := eval_mask w 5255 l16023 (by decide +kernel)
    have v16145 : Valid t16145 x := by
      refine push_valid 38 t16023 ⟨negLinear l16023, true⟩ x v16023 ?_
      change 0 < evalLinear (negLinear l16023) x
      rw [evalLinear_neg, e16023]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e16145 : evalLinear l16145 x = signedMass w 3470 := eval_mask w 3470 l16145 (by decide +kernel)
    have v16153 : Valid t16153 x := by
      refine push_valid 38 t16145 ⟨negLinear l16145, true⟩ x v16145 ?_
      change 0 < evalLinear (negLinear l16145) x
      rw [evalLinear_neg, e16145]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e16153 : evalLinear l16153 x = signedMass w 6739 := eval_mask w 6739 l16153 (by decide +kernel)
    have v16154 : Valid t16154 x := by
      refine push_valid 38 t16153 ⟨l16153, false⟩ x v16153 ?_
      change 0 ≤ evalLinear l16153 x
      rw [e16153]
      exact hpos 6739 (by decide)
    exact solve16154 x (fun j => hw.nonneg _) (weights_mass w hw) v16154
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
