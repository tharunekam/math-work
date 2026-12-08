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
def t16241 := AffineClosure.negative t16153 l16153
def l16241 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t16242 := AffineClosure.positive t16241 l16241
def l16242 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t16243 := AffineClosure.positive t16242 l16242
def l16243 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,-1,1]
def t16244 := AffineClosure.positive t16243 l16243
def t16245 := AffineClosure.negative t16243 l16243
def l16245 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,1,-1]
def t16246 := AffineClosure.positive t16245 l16245
def l16246 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16247 := AffineClosure.positive t16246 l16246
def t16248 := AffineClosure.negative t16246 l16246
def t16249 := AffineClosure.negative t16245 l16245
def l16249 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16250 := AffineClosure.positive t16249 l16249
def t16251 := AffineClosure.negative t16249 l16249
def t16252 := AffineClosure.negative t16242 l16242
def l16252 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16253 := AffineClosure.positive t16252 l16252
def l16253 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16254 := AffineClosure.positive t16253 l16253
def t16255 := AffineClosure.negative t16253 l16253
def l16255 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16256 := AffineClosure.positive t16255 l16255
def l16256 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16257 := AffineClosure.positive t16256 l16256
def t16258 := AffineClosure.negative t16256 l16256
def t16259 := AffineClosure.negative t16255 l16255
def t16260 := AffineClosure.negative t16252 l16252
def l16260 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16261 := AffineClosure.positive t16260 l16260
def l16261 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16262 := AffineClosure.positive t16261 l16261
def t16263 := AffineClosure.negative t16261 l16261
def t16264 := AffineClosure.negative t16260 l16260
def l16264 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16265 := AffineClosure.positive t16264 l16264
def t16266 := AffineClosure.negative t16264 l16264
def t16267 := AffineClosure.negative t16241 l16241
def l16267 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16268 := AffineClosure.positive t16267 l16267
def l16268 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16269 := AffineClosure.positive t16268 l16268
def l16269 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16270 := AffineClosure.positive t16269 l16269
def t16271 := AffineClosure.negative t16269 l16269
def t16272 := AffineClosure.negative t16268 l16268
def t16273 := AffineClosure.negative t16267 l16267
def l16273 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16274 := AffineClosure.positive t16273 l16273
def l16274 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16275 := AffineClosure.positive t16274 l16274
def l16275 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16276 := AffineClosure.positive t16275 l16275
def t16277 := AffineClosure.negative t16275 l16275
def t16278 := AffineClosure.negative t16274 l16274
def l16278 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16279 := AffineClosure.positive t16278 l16278
def t16280 := AffineClosure.negative t16278 l16278
def t16281 := AffineClosure.negative t16273 l16273
end W113Vega13.C00

namespace W113Vega13.C00.N16244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x4391f346f8f4118a7c5e,0x2000100101100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x61d8c302b6589f851a84,0x2000100111100,[.raw 2 0x3fdf55f 10 0x138020404012b020b04]⟩,⟨2,0x230c5ecc8e6b962f81c8,0x1000210101100,[.raw 2 0x1ff775f 39 0x1438143705350533052e052d021f0218060e1e13012a01290128012701261421461d141a01af11]⟩,⟨2,0x7529b96dd7b035cca960,0x20110101100,[.raw 2 0x3fd775f 17 0x13502053805310a23041d0211040d0a0d]⟩,⟨2,0xa7cb547e4c15f3bcc9ba,0x1000100201100,[.raw 2 0x1fdff5f 25 0x138020f37372e01291e231020101e061d101c0a1a260d5f15]⟩,⟨2,0x24e1f704e40130771790,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b040138020404]⟩,⟨2,0x2e584ac4159b4833da86,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x363de8cc46b3fb49a290,0x1001210100100,[.raw 2 0x1f777df 38 0xf3805350533052e052d021d0218060d051105380537053305310a230221021f041d020d0a13]⟩,⟨2,0x2b5db126df48c8bb9e72,0x1001010101112,[.raw 2 0x1f77757 21 0x53805331e311e2e01270a1a0a12020d3711012f02]⟩,⟨2,0x472286d95657cfba9978,0x1001010100112,[.raw 2 0x1f777d7 21 0x1e381e2e01290a1a0a0e020d370d01330131012f06]⟩,⟨2,0x27ff34bbe7968514f602,0x110201010001,[.raw 2 0x35fddfd 33 0x12f02018c38553714364b2e142b0b27221f441d501a2618041304120e0d029d1b]⟩,⟨2,0x87dcd548f5ea91adf44,0x110201010011,[.raw 2 0x35fddf5 42 0xa380a37052f0a2d0a2304210a1d02190210020d19150f3805350a330531052e0f2b021b08181e0b1913]⟩,⟨2,0x11968796a16a23534e64,0x100101111200,[.raw 2 0x37dd57f 10 0x1330131012c06013002]⟩,⟨2,0x1627404a7d8e26ecd7aa,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,0x12579bc535bdb72310c,0x1020010001111,[.raw 2 0x1ff7f55 36 0x1310202c5380293376435193301962f01e12e4b2c062727267d250af82304ce1d08e519]⟩,⟨2,0x1a23c2ff44577354b442,0x2010010001111,[.raw 2 0x3df7f55 25 0x1310201c8386433322e322c03290226141d0a11500d01af13]⟩,⟨2,0x963ed91d4e270863de6,0x1021010000111,[.raw 2 0x1f77fd5 25 0x130020a38053705350a330531052d0a230220041d040d0a15]⟩,⟨2,0x21b5aee33d2c694dc970,0x1001010210011,[.raw 2 0x1f77df5 44 0x5380537052e0a22021d021a0219040d0f111e3805350a330531052f192d01270a230a20021d081c020e3719]⟩,⟨2,0x573ccccd75e9fb098718,0x1001010211011,[.raw 2 0x1f77d75 55 0x53805370f330f31052e0a22021d021a0219040d0f1502c5381936643501e12f4b2e01962d7d2c192b0827072603c2236e1d140e03a91b]⟩,⟨2,0x11aeabcf24b1c74b3c18,0x110101200100,[.raw 2 0x35ddfdf 55 0x2c5381936643501e12f4b2e01962d7d2c192b0827072603c2236e1d140e03a91b053805370f330f31052e0a22021d021a0219040d0f15]⟩,⟨2,0xf06c3c6b983ba36e308,0x100101101200,[.raw 2 0x37dd77f 12 0x1380133012d060130020404]⟩,⟨2,0x1d259ca96f8bf713c024,0x110211000011,[.raw 2 0x35f5ff5 40 0x3380437013502330131012e052d032b021d060b04150a38053305300220021d021a0218020d0a11]⟩,⟨2,0x1fc4a5645ae03dc2a4a,0x111201000011,[.raw 2 0x357dff5 40 0x338013502330131012e012d032b021d060b041305380a370a310a2c0221021f04190818040f2313]⟩,⟨2,0x11f848ecab658f196ace,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x11aeabcf24b1c74b3c18,0x101102111000,[.raw 2 0x375f57f 10 0x133020131012c012b06]⟩,⟨2,0x76b5d49f8e682cf67e8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201330131012d06]⟩,⟨2,0xdc457e12b8333e481f2,0x110101001102,[.raw 2 0x35ddf5f 31 0x138023301310130012f012d0c05380537052e0a22021d021a0219040d0f11]⟩,⟨2,0xf609520925977619c6a,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16244.length) := [(0x2aa9c9b7caf6ef46ff4e,3,40),(0x13d9f6ab1b62811c730a,3,41),(0xf5ca1bba18c57976dde,3,42),(0x193fa52ac0cbcd3e9728c,13,14),(0x8db98c2f13edb95ebd8,13,25),(0x177d8f01c9cc8c00a840,13,40),(0x14f399a21e686301d000,14,26),(0x9940a156ae8f2971d88,14,39),(0x35efe4171dca0a3a94f0,16,26),(0x17fce7103c23a65bca2c,16,33),(0x3bb5e7582ae676800530,16,45),(0xa31278d2c6a553b2f71c,16,49),(0x379073eaaeae11aba560,17,17),(0x5ea6af4a1e0e595ebf62,19,56),(0xd1dbd4ad183749c95914,20,46),(0xcc5b8ba004d9fcdda8a4,22,45),(0x1d8e1988ec4ac1ff747c,22,49),(0xdcc5405301fb07766526,22,55),(0x17fce7103c23a65bca2c,23,29),(0x4b21d2e19f92a3126f28,23,35),(0x3bb5e7582ae676800530,23,46),(0x90df9029fd4cd417840,24,39),(0x4d32790962c7701fdae,24,41),(0xc45fea748cf35ee054c,24,42),(0xa3f28714debe4aea1158,26,26),(0x1bda9a229c3e98bede0a,26,56),(0x761665dea7a611c56f54,27,32),(0xe109aa935f74528c9d9a,28,55),(0x5c9698ade3894dcb6260,29,29),(0x2f872f684f5117342118,29,32),(0x59303f7b6871a1afce2,29,40),(0x15656269a54307d28224,29,51),(0x61bcd7cce31fbfe85898,29,53),(0xf4c048bed923fc345f6,30,48),(0x7022ac61aa12855d428c,31,32),(0x2395973e2371b252d7a,32,38),(0x1198f5feff48859be66,32,39),(0x812b186a0d799bf7276,32,40),(0x4339e504aba51d54ee8,32,42),(0x4b21d2e19f92a3126f28,32,54),(0x36e02b13e79702da0e4,33,39),(0x8524f5a3e4a3504a3ec4,35,38),(0x26ecdebcd24d15d0262,35,40),(0x1458ce7c4d10d0b64c80,35,42),(0x1a68d424fb4da6949d49,38,51),(0x1882f948bf157c92722c,38,53),(0x16867c41e42c2799f001,38,55),(0x4ad2fc6b7842cb1adcbb,38,56),(0xccc8bc13fde3f10f29,39,39),(0xc8a750a67af23bca7a,39,44),(0x86c2f85f78e45f5000b,39,45),(0x76af89a31b9448609b9,39,46),(0x1f550fefdfef568e8fd4,40,46),(0x16a2be4fab5a5b12a49e,40,49),(0x57e7a419890ee809c72,40,53),(0x10ad81a0d614b324e9aa,41,46),(0x179403e66d824eee3ce2,41,51),(0xa050d37f60a5f5d5c79,41,56),(0x368ad969a5fd07c524da,42,46),(0x11a0581306c1f3b402a7,42,49),(0x61cc393ce928a2778398,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16244

namespace W113Vega13.C00.N16247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27b9e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,94771,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x209d6,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,52865,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0x27107,0x1001210101110,[.raw 2 0x1f77757 14 0x136023301320231012e0a012f02]⟩,⟨2,55765,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13a020135020b04]⟩,⟨2,0x2086b,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013502]⟩,⟨2,56515,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330131012f06012e020c04]⟩,⟨2,9602,0x110201010001,[.raw 2 0x35fddfd 14 0x12f020136023301320231012e0a]⟩,⟨2,0x1d417,0x100102111100,[.raw 2 0x37df55f 10 0x1330131012c06012b02]⟩,⟨2,20037,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,1071,0x110110201110,[.raw 2 0x35d7f57 19 0x53905350533052e0221021e0610140f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16247.length) := [(5168,0,0),(10168,0,1),(9777,0,2),(10207,0,3),(9829,0,4),(10299,0,5),(10252,0,6),(10406,0,7),(10154,0,8),(10057,0,9),(10019,0,10),(10256,0,11),(10278,0,12),(5236,1,1),(10397,1,2),(9985,1,3),(10197,1,4),(10059,1,5),(10524,1,6),(9828,1,7),(10482,1,8),(9907,1,9),(9867,1,10),(9640,1,11),(10258,1,12),(0x238614,1,14),(0x4ec8c,1,24),(0x487d7,1,43),(0x56d7c,1,48),(0x288cb8,1,54),(0xf02ab,1,58),(5290,2,2),(9874,2,3),(10866,2,4),(9729,2,5),(10073,2,6),(9833,2,7),(10144,2,8),(10744,2,9),(10032,2,10),(9411,2,11),(10721,2,12),(4903,3,3),(10130,3,4),(10105,3,5),(9867,3,6),(10027,3,7),(10332,3,8),(10350,3,9),(10622,3,10),(9707,3,11),(10069,3,12),(0x225f3,3,43),(0x468d6,3,52),(0x1ffebc,3,54),(0x1a12a8,3,55),(5429,4,4),(9944,4,5),(9943,4,6),(9849,4,7),(10015,4,8),(10342,4,9),(10032,4,10),(9927,4,11),(10243,4,12),(5090,5,5),(10097,5,6),(10330,5,7),(10100,5,8),(10264,5,9),(10316,5,10),(10199,5,11),(10217,5,12),(5306,6,6),(9810,6,7),(10678,6,8),(9763,6,9),(10005,6,10),(9440,6,11),(10210,6,12),(5053,7,7),(10353,7,8),(9953,7,9),(10719,7,10),(10148,7,11),(9664,7,12),(5048,8,8),(10075,8,9),(9575,8,10),(10288,8,11),(10452,8,12),(4952,9,9),(10430,9,10),(10505,9,11),(9521,9,12),(5049,10,10),(11181,10,11),(10151,10,12),(0x6735c,10,46),(4897,11,11),(9964,11,12),(0x21a806,11,35),(0xa37fd,11,58),(4836,12,12),(0x205bb,13,46),(0x20f2c,14,57),(0x1fa77,15,49),(0x83f82,17,55),(98463,17,58),(0x2d3cb,18,55),(0x268c7,18,57),(0x689da,20,46),(0x2f14f,22,49),(0xd4c5f,24,35),(41249,24,39),(50737,24,54),(0xa0390,24,55),(0x2db52,25,46),(39528,26,55),(3032,29,39),(4101,29,46),(0xc641e,29,55),(57771,31,35),(0x249b9,33,55),(58897,34,45),(0x87b70,34,49),(0x19433,34,55),(0x17f617,35,46),(37851,35,47),(0x2c92c2,35,49),(0x301064,35,51),(2846,39,44),(9799,39,54),(708,39,57),(18769,40,49),(4352,42,49),(0x1e89b,43,57),(0x1a0b4,44,54),(0x1c043,45,49),(12465,46,48),(0xef758,46,49),(0x1c2133,46,50),(0x4adf8,46,53),(0xd5bf9,46,54),(0x9ffbc,46,55),(0xbb9d8,46,57),(0xc6f25,47,57),(0x1b9ec,48,49),(0x80867,49,53),(0xe6e4f,49,54),(0x172a84,49,55),(0x6f29b,49,57),(0xaaecc,52,55),(29032,52,57),(0x12effd,52,58),(2869,53,54),(0x1d177,53,57),(0x60429,54,58),(0x94682,55,55),(0x7e48d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(877,![22,-8,-40,-9,-32,12,1,6,14,-16,17,-3,-12]),(634,![8,-3,30,8,-1,13,0,-16,4,-40,-3,16,-33]),(69415,![0,1,3,0,2,0,-2,-2,-1,1,-3,3,4]),(119,![6,31,14,-9,2,-6,40,-20,22,-26,-36,-33,13]),(96,![28,-12,13,-17,17,11,-16,-28,-9,-40,8,9,-20]),(12475,![2,-1,-3,-3,-2,0,-2,-2,3,-1,4,-4,-2]),(347,![19,-12,-29,-30,-15,5,-17,-19,28,-14,40,-38,-20]),(23963,![3,0,-3,-3,0,1,-2,0,-1,-1,-1,3,4]),(34839,![1,-2,-2,3,0,0,-3,3,-1,1,2,4,-4]),(0x188dc,![0,1,-3,0,1,-3,1,2,0,4,0,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t16247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16247

namespace W113Vega13.C00.N16248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x36c2b,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,54242,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,5821,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,22468,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x21fa6,0x1001210101110,[.raw 2 0x1f77757 14 0x136023301320231012e0a012f02]⟩,⟨2,62171,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x1beb1,0x100102111100,[.raw 2 0x37df55f 10 0x1330131012c06012b02]⟩,⟨2,13095,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,51683,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1370133013006012d02]⟩,⟨2,78111,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,75200,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330131012f06012e020c04]⟩,⟨2,34903,0x1021011010011,[.raw 2 0x1f75df5 19 0x531052b0220021d02190218020d0a0f013a02]⟩,⟨2,0x19594,0x1001010210011,[.raw 2 0x1f77df5 19 0x13901370134012e020c0201020d013a020604]⟩,⟨2,13558,0x1001011210001,[.raw 2 0x1f75dfd 27 0xa3728340533052e232d052b012808190c18020d4115013a020104]⟩,⟨2,7095,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16248.length) := [(5655,0,0),(10183,0,1),(9845,0,2),(10234,0,3),(10755,0,4),(10142,0,5),(10580,0,6),(10777,0,7),(10454,0,8),(10411,0,9),(10480,0,10),(10218,0,11),(10156,0,12),(5530,1,1),(11317,1,2),(10554,1,3),(11073,1,4),(10696,1,5),(10009,1,6),(9927,1,7),(10242,1,8),(10623,1,9),(10113,1,10),(24775,1,11),(11236,1,12),(0x161206,1,14),(0xbe865,1,24),(0x242e6,1,29),(0xfdf3f,1,46),(0xda65b,1,54),(5657,2,2),(10529,2,3),(10980,2,4),(10614,2,5),(9927,2,6),(10136,2,7),(10230,2,8),(11058,2,9),(9883,2,10),(11437,2,11),(11907,2,12),(5295,3,3),(10207,3,4),(10576,3,5),(10590,3,6),(10643,3,7),(10586,3,8),(10615,3,9),(10568,3,10),(10578,3,11),(10614,3,12),(0x462f73,3,35),(5899,4,4),(10325,4,5),(9749,4,6),(9884,4,7),(9985,4,8),(10868,4,9),(9659,4,10),(11305,4,11),(11649,4,12),(5274,5,5),(10470,5,6),(10610,5,7),(10533,5,8),(10801,5,9),(10426,5,10),(10800,5,11),(10940,5,12),(5525,6,6),(11013,6,7),(10830,6,8),(10317,6,9),(11032,6,10),(9976,6,11),(9704,6,12),(5395,7,7),(10810,7,8),(9936,7,9),(11147,7,10),(9645,7,11),(9289,7,12),(5353,8,8),(10403,8,9),(10842,8,10),(10218,8,11),(10058,8,12),(5098,9,9),(10511,9,10),(10419,9,11),(10361,9,12),(5472,10,10),(10166,10,11),(9956,10,12),(5432,11,11),(11000,11,12),(0xc86ec,11,50),(0xcb621,11,57),(5633,12,12),(0x87822,14,49),(0x33e21,14,57),(66900,18,55),(0x32a41,18,57),(0x29d57,22,55),(0x8637f,24,35),(30430,24,39),(0x2737c,24,45),(0x52966,24,51),(0xb5cb9,24,55),(6102,24,57),(0x28e5e,26,55),(0x23246,29,29),(0xcb965,29,55),(0x366f7,31,35),(57540,31,57),(0x23d64,32,58),(0x9e22e,33,55),(0x437ed,35,45),(0x11f2e8,35,46),(0x4f1a2,35,47),(0x61aeb,35,51),(0x1d8ea,37,49),(40762,38,49),(178,39,39),(5865,39,45),(12303,39,46),(1739,39,49),(26732,39,54),(0x8a8db,43,46),(0x3b125,43,54),(0x2bb89,44,44),(0xc6ad5,44,46),(81283,44,49),(0x1ffc88,44,58),(0x9e8a0,45,49),(0xbcd8e,45,58),(0x7b8ac,46,46),(0x1e4afd,46,49),(0x2ab2d5,46,50),(41223,46,53),(0xc9dbe,46,54),(0x97270,46,55),(0x1c5b35,46,57),(0x46bc4,47,57),(0x625b5,49,50),(0x18dcca,49,54),(0x210051,49,55),(0x1f1ddf,49,57),(0x37e67b,49,58),(0x55cb1,50,55),(18622,51,52),(0xf4003,51,54),(0x4c1de,51,55),(0x98b55,51,57),(0x1de7d0,51,58),(0x1442f1,52,55),(0x7bf18,53,58),(0xcd0b2,55,55),(0x7c65b,55,58),(0x4478e,57,57),(0x192524,57,58),(0x47745,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(952,![12,-26,-35,1,-35,-6,26,29,15,-9,24,-27,-40]),(57931,![4,0,-4,0,-1,1,-2,-2,0,0,0,1,1]),(78,![16,-11,24,4,30,15,-7,-37,-6,-38,8,-27,-40]),(45287,![0,4,-1,-4,2,-2,2,1,1,-2,-1,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t16248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16248

namespace W113Vega13.C00.N16250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e64207b4d358d17f085c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13a0201330130012d06]⟩,⟨2,0x1a84466805ace1d0f0ea4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x354ac8ee3ba0635a09788,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x157e4e8012c0d432e9b24,0x1010010001211,[.raw 2 0x1df7f75 10 0x1310201330130012c06]⟩,⟨2,0x23ce1e6e9da0e88fcadc,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330131012f06012e020c04]⟩,⟨2,0x10a3b9aedb2c31c762530,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0x1992316f48a4b8f518794,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401330131012f06]⟩,⟨2,0x22e250e1409ab014a24,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x703cfd3935a2e0278f98,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,0xc5f284ef16003905e570,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,0x10780cd30671e7fd4aa7c,0x111011020011,[.raw 2 0x3575ff5 6 0x13802013a02]⟩,⟨2,0x5f4c0f9163ae8c3d8b4c,0x110110201100,[.raw 2 0x35d7f5f 10 0x135020b040134020104]⟩,⟨2,0x1baa716b85f47600128c,0x102101111000,[.raw 2 0x37dd57f 6 0x13302013002]⟩,⟨2,0x8d3ba33592439213c504,0x1000210101110,[.raw 2 0x1ff7757 23 0x1390137013601330131012e0201020f01330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16250.length) := [(0x425c28e11d192ef3a57c0,1,17),(0xbffe99cdf7f25912d1db8,1,26),(0x8d3ba33592439213c504,1,39),(0x18a64d4103dbbe7c8b530,3,40),(0x22748d81b199f51e5a28,3,42),(0x808b9fd4d9240b389d3c0,11,26),(0xd6e0852db0a61e954e0,13,13),(0x297e10fb2c5666b8c698,13,18),(0x10d8760305773cb93518,13,39),(0x358307dd5904c838b34b0,13,49),(0xdba639bf5e20df31e0f28,14,35),(0x37fa1161a32ea311da2c,14,39),(0x192fe8b408f1955e3fcf4,15,49),(0x1dc7c4dd6f268bd33b87c,15,55),(0x311aa63586a2256b4408,16,24),(0x342ca892ffce92512280,16,26),(0x1392e032d17b5320b8320,16,44),(0x2e1bc4133bf66faa5cc48,16,45),(0x2ab66ffcf05508b53c770,17,35),(0x3ca329e228cb93cb7f50,17,39),(0xfba4193da596e22d60d4,17,57),(0x1d4a484993680d326bd8,19,26),(0x9b3526515895f24ec540,19,44),(0x19e48ddad9b7d95f499f4,19,58),(0x577506e723132d6e9efca,20,46),(0x200e4150bd77187b86082,21,46),(0x39e7edb888bf669e6493c,21,49),(0x342dfeeaa6448612b35c8,22,45),(0x3b0041801ba5ee1627854,22,49),(0x3b9c2b76278da1ae61a2,23,46),(0x1c6f6d31f4a62541aab0,24,29),(0x55bb6cc73a541ed5a5f38,24,34),(0x17f9e91d7a80850d8d388,24,35),(0x65623dac6ecf15509e30,24,39),(0x5a0ba7a292e9f87676958,24,57),(0xbe981f22c75d187b1698,25,25),(0x960fdd93dd3930744ad8,25,29),(0x1ad373fcb246ef5c331aa,26,46),(0xc25221f94f426c01d08e8,26,55),(0x109703c4ff03d56ef9cac,26,57),(0xe0c7cca9302cbc77328c,28,46),(0x31c75e74bd5f0ed6c9298,29,29),(0x128b14877d9cecede4e48,29,30),(0xc8e1f3b9c4817423ef70,29,31),(0x68751395b5426b0b0278,29,38),(0x613986e1f1ca79e20cfa0,29,53),(0x9553f37f26d3746bb7d64,29,55),(0x1dfc784d630e079a23184,30,49),(0x483358033a5d186d04508,31,49),(0x462bf1653212c838b374,32,39),(0xdb9b645c6459c6cf44ac,32,46),(0x140dc2744596847396150,32,54),(0x6061badaeecc225e302e4,32,55),(0x156faf799bb4c7626e064,33,46),(0x16a0f6ce3b962266661e4,33,54),(0x8e87e984a953a33dfdf4,33,57),(0x1075fbdb22a1630c66bd0,35,38),(0x120dc4d9fd396dd35bb4,35,39),(0xb9ce65aa437d7afbb804,35,40),(0xa54ac4f412dfeb5f0ba4,35,42),(0x702dd9901dc18389dc7f,38,46),(0xeb80f170d3ef172d38c8,38,49),(0xe44faa75f7e287907372,38,55),(0xc30dea0397c365c57a0e,39,45),(0x51ee72f1c2ee50aee2f4,39,51),(0x62017b635adad894f9d0,40,51),(0x414b11c1c565f615d82c,40,55),(0x2be325f5c30633f2e622,40,56),(0x4865c3d1d19c48f979fb,41,46),(0xa83ece1f96ac355dc30,41,49),(0x210f9f408c582b397644,42,45),(0x32592d038eece397217c,42,46),(0x21725655c4668233ff8,42,49),(0x4123040d67efcc08f0b6c,43,56),(0x45cc707ca8b04b6b02c9c,44,57),(0x1e629d4374b0087066ef0,47,55),(0xbf334c80bff36dd0c01c8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16250

namespace W113Vega13.C00.N16251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3ca34adffcbf3df321e36,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x3f4d173f564f5dbe8aa9c,0x111012000011,[.raw 2 0x3577ff5 8 0x13a020139020404]⟩,⟨2,0x8e4fa17f76a2e950b6edc,0x111021000011,[.raw 2 0x357dff5 31 0x13a021939019b3701823101822c012a14210a1f0a1a141952181e0f038117]⟩,⟨2,0x11b483e7b4ff16498ef74,0x1001210101110,[.raw 2 0x1f77757 21 0x13901370136033301310230012e02010211012f02]⟩,⟨2,0x4bbfd754581d29e6cfce2,0x1010020001111,[.raw 2 0x1dfff55 28 0x1310201d23a4b373c330a3201872c02290a22021d34180a0b01c815]⟩,⟨2,0x1fb321baae35f8f148e62,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,0x953b0398acb39ffe22444,0x1000120111100,[.raw 2 0x1fdf55f 31 0x1939019b3701823101822c012a14210a1f0a1a141952181e0f038117013a02]⟩,⟨2,0x858240e54ea06d05aa34a,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0x1271255d2fb03a166b3be,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330131012f06012e020c04]⟩,⟨2,0x2feccc0d836089ccae36,0x110201010001,[.raw 2 0x35fddfd 21 0x12f02013901370136033301310230012e02010211]⟩,⟨2,0x9ed5a138c81cb4e01f53a,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0x2fadf8b8ccf601fe5168c,0x100101111200,[.raw 2 0x37dd57f 10 0x1330131012c06013002]⟩,⟨2,0x42f762a4b7da9add3cf2,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401330131012c06]⟩,⟨2,0xf940ce9bb65840ea7f98,0x110210001111,[.raw 2 0x35f7f55 14 0x13602330231012f012e0a013202]⟩,⟨2,0x1d47f3e5451368f90f3c4,0x1000102111100,[.raw 2 0x1fdf55f 8 0x139020404013a02]⟩,⟨2,0x3626fe03aaa2017c3efe,0x101121110000,[.raw 2 0x375d5ff 28 0x1d23a4b373c330a3201872c02290a22021d34180a0b01c815013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16251.length) := [(0x18ed4dff363de22c2be0f0,1,17),(0x2e7ee0a1aecbfda796fd1c,1,26),(0x5b0749c6a3c247305eb46,1,38),(0xbe77fa2f569ad583cf2e,3,38),(0x182e6e183ecb74065d1c44,11,13),(0x7635aa1e921ec512e7a2,11,40),(0x9f17ff8faa0ee54f5dbc,13,18),(0x5a6b782ef57c60478e60,13,19),(0xf3e953e3707729b2dd64,14,39),(0x14c56c38397c3bf88e67b0,15,49),(0xba26a2b98566d801679aa,15,55),(0x4d87b9645629ddb88313c,16,32),(0x6e7883699de24807dfc4,16,33),(0xcde00e5820ba3497be77e,16,44),(0x43193a9a826fcfdc0a0f8,17,51),(0x16c03ba34b1109d31dc7e,17,55),(0xf561d18d1fc3b647e3048,18,35),(0x44096813f9e04b1f04066,18,51),(0x15f74a5fcab3031887046,18,52),(0x42a70a0b8d1c695f57280,19,44),(0x52ab0e084e1cb3bc66bcc,19,52),(0x1bb7237887745eb4003ca,20,44),(0x1685fc99e17a9950527376,20,46),(0x49dc9c29a554c51b5a2a0,20,54),(0x428fce21345ffce9d8e28,20,57),(0x2ce213488906b0d28caa0,21,46),(0x665fd938712ba0ff228c,22,55),(0x2f986dab5ecdb526320990,24,55),(0x214fffa09867bd5779b4c,25,26),(0x3bc0451f8fc9060261172,25,46),(0x7acacc15201d24be016c,25,54),(0x6950539fbbf1509693610,26,26),(0x1b4edfffb13e59586b52fc,26,35),(0x4934dc838ce7cabcb63e4,26,49),(0xb7a679c8c34a775d54d66,26,54),(0x11e851d70cbadf6040c2d2,26,57),(0x7f18ca3ffcb9490a271ec,27,29),(0x13244481dd5c9068735bc4,28,55),(0x3d4f1adba4c277aa78464,29,29),(0xaf839279af17a15493b34,29,31),(0x13fac16efebd4152ff50f8,29,44),(0x66495784bb4d7eefc564a,29,47),(0x197e95932a918c8cfaa5f6,29,50),(0x3edc778f9bc635ddebe64,29,53),(0x81c9625fdf6d3379cf60,29,54),(0x3173645e9ef5fb592cbed2,29,55),(0xe629ca7f2efed7ff24e0,29,57),(0x6fba1bb7d7ae01f39f92a,30,49),(0x1c88941c5e2016417d8cac,31,35),(0x661154a9db294416859d8,31,49),(0x11dc91fd30325f0f50fb74,33,54),(0xed65e911d89279c8c7fd2,33,55),(0xb3a58fc883f5f7f4a0524,33,57),(0x17dc1ca024bf6298e56c,34,38),(0x12b970478e10756cfb7ce,35,38),(0xdd0fa68d6537f3a9464,35,39),(0x24afd483518005963437a,35,40),(0x21eed3130005fead0f8c4,35,42),(0x28287352842df9f6fb40b,38,46),(0x1b60a90fdbf1b64961ac5,38,51),(0x199a3d9235846699734cf,38,55),(0x443072a7f862b5ed1c5d8,38,57),(0xfee037762b0e77a6d419,39,44),(0x1a27a233f433b39a5586c,39,49),(0x164b58c6628a759685562,40,49),(0x24466c7e3aa0b44173a5,40,55),(0x161984a11bafb9aa56ceb,40,58),(0xd8b79b6fa34efdba11c9,41,49),(0x9e36c7ff60e6de80f27e,41,54),(0x30de3cc83744c9595d08,41,55),(0x6f9e0c43761496f37eea,42,49),(0xbb46cb8859a5fdaba7c8,42,55),(0x9d48f6e7512d0b41b534e,46,48),(0x1a16a8c4f9f5b826513ea9,53,53),(0x132fafe34d048dbdb038e,54,54),(0x2a101435f5f64db34d11c6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16251

namespace W113Vega13.C00.N16254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd0427fd,0x1000100111200,[.raw 2 0x1fdf57f 25 0x1390205380a3705350533052e052d021f021b020e040d1915]⟩,⟨2,0x3b2631d,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xc78fd55,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,0x1960838,0x111211000011,[.raw 2 0x3575ff5 16 0x13602330131012f012e012b0c013902]⟩,⟨2,0x12e96d9,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012f020104]⟩,⟨2,0x200a030,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020137022404]⟩,⟨2,0xe5f171,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,0x11ddafb,0x110110201110,[.raw 2 0x35d7f57 19 0x136013502330131012d02220201020f013402]⟩,⟨2,0x1851713,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x1af7e84,0x110201011001,[.raw 2 0x35fdd7d 18 0x1330131012f060136013301320131012e0a]⟩,⟨2,0x2fc76ab,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,0x5b04662,0x110110200110,[.raw 2 0x35d7fd7 23 0x23601350133012f012e02230201020f01340133013106]⟩,⟨2,0x2989370,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x157f7f7,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x540adc3,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0xd3612c,0x1010010001211,[.raw 2 0x1df7f75 25 0x131020a3705330532192e232c01260a1d041808110a0b4115]⟩,⟨2,0x46fe5c,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040135020b04]⟩,⟨2,0x1754a8f,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16254.length) := [(0xa7f86,0,0),(0x150167,0,1),(0x15017b,0,2),(0x150084,0,3),(0x14fd71,0,4),(0x14fe5a,0,5),(0x14fe37,0,6),(0x150099,0,7),(0x1503ba,0,8),(0x1501d4,0,9),(0x1504df,0,10),(0x1503dc,0,11),(0x14fcbc,0,12),(0xa7f1c,1,1),(0x150084,1,2),(0x15006b,1,3),(0x14fe64,1,4),(0x14ffcd,1,5),(0x1502a8,1,6),(0x14ff50,1,7),(0x150043,1,8),(0x15011d,1,9),(0x1502bc,1,10),(0x150001,1,11),(0x14ff69,1,12),(0x531df6,1,39),(0xff418ae,1,46),(0x36f5d278,1,54),(0xa7e44,2,2),(0x150075,2,3),(0x1504ce,2,4),(0x14ff8d,2,5),(0x14fec6,2,6),(0x15020a,2,7),(0x150080,2,8),(0x150090,2,9),(0x15038a,2,10),(0x14ff2d,2,11),(0x14ff87,2,12),(0xa8041,3,3),(0x1500b1,3,4),(0x15008c,3,5),(0x150097,3,6),(0x15009a,3,7),(0x15009e,3,8),(0x15009e,3,9),(0x1500a1,3,10),(0x150096,3,11),(0x15009d,3,12),(0x12b79492,3,20),(0x962af9c,3,21),(0xc6308c9,3,24),(0x26dbb77,3,26),(0x9764846,3,30),(0xdf741d5,3,32),(0x29c6ff7,3,41),(0x1d900309,3,46),(0xa7e51,4,4),(0x1503a0,4,5),(0x150386,4,6),(0x1500b6,4,7),(0x14fece,4,8),(0x15009d,4,9),(0x14fc92,4,10),(0x14fe35,4,11),(0x15049f,4,12),(0xa8136,5,5),(0x14ffdb,5,6),(0x1502dd,5,7),(0x14ff69,5,8),(0x150079,5,9),(0x14ff07,5,10),(0x14fd5e,5,11),(0x15038b,5,12),(0xa7e2f,6,6),(0x150304,6,7),(0x1502a5,6,8),(0x150111,6,9),(0x150264,6,10),(0x150173,6,11),(0x14ff95,6,12),(0xa8001,7,7),(0x14fe32,7,8),(0x14ffb4,7,9),(0x14fc44,7,10),(0x14fe51,7,11),(0x150417,7,12),(0x2b6cd76c,7,35),(0xa8012,8,8),(0x150034,8,9),(0x15010b,8,10),(0x1501aa,8,11),(0x14fee6,8,12),(0xa8001,9,9),(0x14ffa1,9,10),(0x15010c,9,11),(0x15009f,9,12),(0xa7f15,10,10),(0x15053b,10,11),(0x14fe57,10,12),(0xa817c,11,11),(0x14fbf4,11,12),(0xbceb5844,11,35),(0x96ce3b,11,45),(0xa828c,12,12),(0xcfa88cc,13,46),(0x820ab10,13,49),(0x2154898d,15,49),(0x17f029f3,19,51),(0x4e1266e,21,49),(0x440b871,22,49),(0x39ba8ed2,24,35),(0x4cfe760,24,53),(0xfa64404,24,57),(0x31c75a6,25,46),(0x98e1a9d,25,51),(0x9be6ecb,25,57),(0x4cee56b,26,49),(0xb88be4c,27,49),(0xcb30bab,28,51),(0xbebc249,29,36),(0x8d7ec7,29,39),(0x2c00df72,29,53),(0x1d4f3083,29,54),(0xd3d1281,30,49),(0x288f918d,31,35),(0x1fa0e2,31,49),(0x124865f,32,54),(0x396edae6,34,44),(0xe07c54d,34,45),(0x16548d67,34,53),(0x846e5c3,34,56),(0x49e58df1,35,36),(0x3a7b0578,35,46),(0x757ad320,35,54),(0xa25b0cc4,36,55),(0x5857a781,36,57),(0xef58a0,38,49),(0x5017203,39,45),(0x544aa0,39,46),(0x7ecab9,39,55),(0x28bb5ab,39,56),(0x39d526e4,43,46),(0x723c546,43,55),(0x947d7f4,43,56),(0x2bd5a37,44,51),(0x950556b,46,46),(0x1e33e905,46,52),(0x205caacf,46,55),(0x3869811,46,56),(0xd17aa7c,47,53),(0xc929ba5,50,51),(0x2302b1b8,51,57),(0x4dabf63a,53,53),(0x1e1086da,53,54),(0x1212b1e2,53,56),(0xab8681f,53,57),(0x20920a29,54,55),(0x219b382e,54,57),(0x4dd626f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x54f80,![18,-8,35,0,-40,10,39,-29,-16,-7,-39,5,14]),(0xe61fd,![15,40,3,0,24,1,-21,-3,5,-12,-37,25,4]),(0x1582cd,![28,10,0,0,-24,-27,0,-22,16,2,28,35,-40]),(0x29423f,![40,-8,-29,0,25,-4,18,-10,-21,-10,2,-15,-1])]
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
theorem conclusion : AffineWireTree.Solves t16254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16254

namespace W113Vega13.C00.N16257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,14986,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013b02]⟩,⟨2,32959,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,0x25564,0x20110101100,[.raw 2 0x3fd775f 8 0x13502013b020c04]⟩,⟨2,0x1cf55,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013802]⟩,⟨2,80258,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013902]⟩,⟨2,50455,0x111021000011,[.raw 2 0x357dff5 8 0x139020138022404]⟩,⟨2,0x18ee6,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,77337,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,56116,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020137022404]⟩,⟨2,18128,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,71774,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩,⟨2,21021,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,22287,0x110210001111,[.raw 2 0x35f7f55 12 0x136012f012e040308013202]⟩,⟨2,61984,0x1121001010011,[.raw 2 0x177ddf5 8 0x13b020c04013502]⟩,⟨2,2870,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,73614,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,16193,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020135020c04]⟩,⟨2,26355,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16257.length) := [(2324,0,0),(2944,0,1),(2984,0,2),(3510,0,3),(3186,0,4),(3312,0,5),(3575,0,6),(3130,0,7),(2992,0,8),(2563,0,9),(5170,0,10),(4916,0,11),(1556,0,12),(2216,1,1),(3566,1,2),(3346,1,3),(3038,1,4),(2536,1,5),(3979,1,6),(3418,1,7),(4620,1,8),(3693,1,9),(4014,1,10),(3714,1,11),(3426,1,12),(17615,1,39),(86667,1,50),(0x20bb1,1,54),(1790,2,2),(3446,2,3),(3158,2,4),(4072,2,5),(3521,2,6),(4034,2,7),(3819,2,8),(4084,2,9),(2968,2,10),(2448,2,11),(3878,2,12),(2169,3,3),(3704,3,4),(3617,3,5),(3597,3,6),(3444,3,7),(3500,3,8),(3628,3,9),(3490,3,10),(3640,3,11),(3516,3,12),(59190,3,38),(0xa0c95,3,44),(0x2570af,3,53),(0x9eb28,3,54),(0xe09e6,3,58),(1607,4,4),(4115,4,5),(2723,4,6),(3302,4,7),(4536,4,8),(2388,4,9),(4590,4,10),(3262,4,11),(2886,4,12),(2614,5,5),(2585,5,6),(4294,5,7),(2465,5,8),(3666,5,9),(2154,5,10),(2505,5,11),(4330,5,12),(2230,6,6),(3553,6,7),(3566,6,8),(4027,6,9),(4283,6,10),(4035,6,11),(2491,6,12),(2072,7,7),(3130,7,8),(4169,7,9),(2510,7,10),(2524,7,11),(3974,7,12),(2121,8,8),(3922,8,9),(2601,8,10),(3804,8,11),(5362,8,12),(2084,9,9),(3612,9,10),(2754,9,11),(2881,9,12),(1683,10,10),(4926,10,11),(4122,10,12),(2351,11,11),(2502,11,12),(0x14e671,11,35),(0xa150a,11,49),(0x28d3ac,11,51),(1833,12,12),(52110,13,46),(0x783d9,13,49),(0x590ef,14,35),(0x43e64,15,49),(0x1c25b,16,49),(0x2eaa4,18,49),(0x1d49e,24,35),(7666,25,49),(68168,25,52),(0x2cc6c,25,55),(0x272bf,25,58),(48165,25,59),(0x2bc15,27,49),(22745,28,49),(0x2dd1b,30,49),(0x1c97e4,31,35),(12634,31,49),(0x31eb3,32,36),(0x2a8b7,32,51),(0x27547,32,54),(8923,33,39),(0xe4a1c,34,44),(0x237bc,34,54),(0x142f15,35,46),(0xa4582,35,51),(0x9639a,35,54),(0x87f03,35,56),(0xd72e0,35,57),(0x79778,36,53),(0x1acc70,36,55),(42341,37,49),(9715,39,44),(29986,39,46),(4878,39,53),(4664,39,54),(18749,41,49),(0x46d40,44,53),(0x695a0,44,54),(0x58e7a,45,49),(0x1dd91,46,54),(0x1bc90,46,57),(0x23732,46,58),(0xb94f1,47,51),(0x357e4,50,51),(79802,50,54),(0x1a4d75,51,52),(51703,52,57),(0x4c880,53,53),(0xd447e,54,55),(68376,55,57),(0x2074d,57,57),(18878,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(643,![1,11,16,0,27,-12,-9,5,-29,13,-23,40,20]),(737,![15,-4,-19,0,18,5,-30,-21,18,-40,13,23,9]),(3396,![2,0,-4,0,0,0,0,1,-1,2,0,-1,2]),(583,![16,4,-40,0,1,-3,0,6,-6,19,1,-7,17]),(385,![33,-22,-6,0,-9,17,2,7,-40,-5,9,16,-40]),(3479,![7,28,-6,0,-15,-40,25,-10,15,5,22,32,-21]),(223,![30,1,-32,1,-6,27,-22,-33,40,-34,-11,-25,22]),(1119,![20,6,2,-1,30,-11,13,-10,-24,17,-37,-4,40]),(1041,![40,-7,-25,5,15,-32,17,-31,-15,-14,37,32,-16]),(609,![4,7,2,-40,-4,-6,-1,3,0,-4,4,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t16257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16257

namespace W113Vega13.C00.N16258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x632be560ff22a410ab8,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x3321071a2e09022fafe,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xac8538d250b72a61958,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x198246ee829aa277726,0x1000210101110,[.raw 2 0x1ff7757 12 0x13b02010401330130012f06]⟩,⟨2,0x5cd951b7c558358be4,0x1000120101110,[.raw 2 0x1fdf757 12 0x13b02010401390138012f06]⟩,⟨2,0x6440455da7a3c24f8ba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013902]⟩,⟨2,0x1d45bc1c750bb0f3ef0,0x111012000011,[.raw 2 0x3577ff5 12 0x1390201320131012c020308]⟩,⟨2,0x37eb972e32f246c1e20,0x111021000011,[.raw 2 0x357dff5 8 0x139020138022404]⟩,⟨2,0x34ada1f1290f2ac14c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x68b1cfd2db5acdc984,0x110110200110,[.raw 2 0x35d7fd7 19 0x13901360135012c02220201020d0134020304]⟩,⟨2,0xece51c3bde8c4e8a1c,0x110110201100,[.raw 2 0x35d7f5f 10 0x135020b040134020104]⟩,⟨2,0x585af63ef5984f1b520,0x110201010011,[.raw 2 0x35fddf5 12 0x12f020104013b0133013006]⟩,⟨2,0x4af81b3c249a2d632f8,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x4143dd966bcc887334,0x110210001111,[.raw 2 0x35f7f55 12 0x136012f012e040308013202]⟩,⟨2,0x415e46ac7a88508b38c,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,0x19b887ef57522a4e706,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x27258bbb08ece42476,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0xb10964c48013fcd0e6,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x6a34b125ee266b0b48,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x134020136012f012e040308]⟩,⟨2,0x1f499c30f86567bf7e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1fa4c895effd203cf08,0x1001010110210,[.raw 2 0x1f775f7 14 0x13a020104013b0137012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16258.length) := [(0x26513e5193a979d6c0a0,1,17),(0x37e21a6362784185cd8,1,26),(0x200d63ebb0504f540aa,1,39),(0x12d14ae9e9a97782e26,1,42),(0x264a306ef71f4e81290,3,38),(0x2eb4ccecee557269bb2,3,40),(0xe24123f7a423ebacccc,11,13),(0x67519b465051f011dc8,11,17),(0x7910ea771ef8207a08,13,14),(0x9962f9c0424d9e8bd96,13,49),(0x4c774e9386b07eb13c2,13,52),(0x70ad9619b7cc1cd462,13,55),(0x37be445660cd6c7abe0,13,57),(0x1044b2312190e72940d8,14,35),(0x982b59aad9f27b5d1c8,14,49),(0xba0ad35c217394abf54,15,35),(0xb8934d459966ea59f8c,15,49),(0x7c388d15813f5740154,16,44),(0x12b3c3ef989f5848de10,16,49),(0x247da86930ee42f61d4,16,55),(0x205511d2427d9686a64,17,17),(0x5f5c047e01f8351152c,19,44),(0x910d33714a97a0b78de,20,59),(0x36d3f05054f8b36cba,21,49),(0x3a6c08817311dc39f62,21,59),(0xae5c3b9abd9b3c707a8,24,59),(0x63113482132ce5eb1e,25,43),(0x3847000f295e3c8d516,25,46),(0x8c28322f621f316bb0c,25,49),(0x416f21e3c918c09df28,25,52),(0x75d9343c660327d1164,25,55),(0x9dca884cb5e106f4a62,25,56),(0x210998b25ce8d9cf6dc4,26,35),(0x3866d94e9858e3046c8,26,44),(0x18048bcd58f71af2fbe,26,56),(0xcee736133a24aaa23c4,26,58),(0x1155f934f118ce3e60e4,26,59),(0x11f2b13a8a08d630a1fc,27,35),(0xc27aaa38a84060adb18,29,29),(0x113416ed1f7c336931c,29,32),(0xc0066a2943cc66bbf00,29,44),(0x3106add829155311b08,29,50),(0x12e1ecabe1943236f22e,29,53),(0x2823e138f0335d10842,30,46),(0xbfc2d4da71df72eacea,30,49),(0x8a5f089ef8b23678ec0,30,55),(0xd80d9c88df0fb3ef8dc,31,49),(0x912fb9e03c06d6d222,32,54),(0x1b47e18b37d62a3dd058,33,35),(0x527d766249c742ddaee,33,44),(0x815af359c64bc1391f0,33,49),(0x19facc22c1725b97be2,35,38),(0x52f7527e18ccfe374a,35,39),(0x4dba9f724353b68c96e,35,40),(0x3d5deee1e38ba1a3504,35,42),(0x25d88bec699d7bd28dc,38,51),(0x746eefa43a91d64d3aa,38,59),(0x1d2d3d99db5704e27ef,39,45),(0x931ae091d63342c1d6,39,46),(0x1bb1d07c75fcdb6b14e,39,55),(0x1a326cbd169d20287d,39,57),(0xabef6c629ed4d4057a,39,58),(0x3fcf2c01d70157e0ef,40,49),(0xb07210ce693ce52c56,40,57),(0x1e47b32733b53217e92,41,59),(0x57cd637db77fa8a9ba1,43,43),(0x32e3bdb9c9467277000,44,54),(0x16443ce1880bcdce863,46,46),(0x1748831eb3061e4bf09,46,54),(0x10f1f16b07bdcd519e91,53,53),(0x8e96a1ae82d306fc603,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16258

namespace W113Vega13.C00.N16259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3ec33,0x111021000011,[.raw 2 0x357dff5 8 0x139020138022404]⟩,⟨2,0x26300,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,5891,0x1011012001011,[.raw 2 0x1d77f75 10 0x1330131012b06012c02]⟩,⟨2,66928,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,0x205ac,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013902]⟩,⟨2,8067,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩,⟨2,15756,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013402]⟩,⟨2,25156,0x1010010001211,[.raw 2 0x1df7f75 25 0x131020a3705330532192e232c01260a1d041808110a0b4115]⟩,⟨2,6223,0x1010010001112,[.raw 2 0x1df7f57 23 0x13102053305320a2f232e192c01280a1d0c120a0b4113]⟩,⟨2,0x20708,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,6129,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,74271,0x110201010001,[.raw 2 0x35fddfd 14 0x12f020136023301320231012e0a]⟩,⟨2,94965,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012f020104]⟩,⟨2,5698,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330131013006012c02]⟩,⟨2,12028,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16259.length) := [(2311,0,0),(4956,0,1),(5108,0,2),(5345,0,3),(4181,0,4),(5770,0,5),(5583,0,6),(5706,0,7),(5868,0,8),(5743,0,9),(6023,0,10),(4239,0,11),(4828,0,12),(2265,1,1),(5920,1,2),(5341,1,3),(5069,1,4),(5443,1,5),(4793,1,6),(5666,1,7),(5491,1,8),(5113,1,9),(6007,1,10),(5487,1,11),(4256,1,12),(0x9c788,1,24),(69631,1,39),(0x1ad41,1,49),(0x2c748,1,56),(2379,2,2),(5307,2,3),(5399,2,4),(5683,2,5),(5424,2,6),(4844,2,7),(5617,2,8),(5012,2,9),(5065,2,10),(5089,2,11),(6544,2,12),(2650,3,3),(5316,3,4),(5321,3,5),(5337,3,6),(5311,3,7),(5308,3,8),(5314,3,9),(5308,3,10),(5320,3,11),(5331,3,12),(21204,3,29),(0xc8d57,3,36),(2001,4,4),(5814,4,5),(5698,4,6),(5627,4,7),(5876,4,8),(5550,4,9),(6116,4,10),(4612,4,11),(5119,4,12),(0x4486b,4,49),(0x13edb6,4,56),(2343,5,5),(5329,5,6),(5663,5,7),(4668,5,8),(5649,5,9),(5040,5,10),(6178,5,11),(4909,5,12),(2287,6,6),(5487,6,7),(5388,6,8),(5006,6,9),(5665,6,10),(5385,6,11),(4491,6,12),(2240,7,7),(5602,7,8),(4876,7,9),(4731,7,10),(4749,7,11),(6516,7,12),(2327,8,8),(5632,8,9),(4913,8,10),(6169,8,11),(5014,8,12),(2432,9,9),(5250,9,10),(4638,9,11),(5472,9,12),(2162,10,10),(5748,10,11),(6429,10,12),(2389,11,11),(6495,11,12),(0x235d7b,11,35),(1508,12,12),(0xc21f6,13,35),(95814,13,46),(19800,13,58),(0x7f002,14,58),(0x102ffa,15,49),(0x1c27b,15,58),(0x84040,16,58),(0x6bba3,18,35),(0x33448,23,35),(0x1c8e8,24,56),(0x3b5f7,25,34),(0xa1f4f,25,35),(36983,25,52),(0x7ee35,25,55),(21030,28,58),(0x2272c3,29,36),(5575,29,39),(0x1b19a,29,44),(1186,29,49),(83964,29,58),(78245,30,49),(0x1339d5,31,35),(0x5678d,31,49),(0x29823,32,44),(4960,32,51),(35760,32,53),(0x2c95f,32,56),(0x6f60b,32,58),(0x34bdd,33,58),(0x38891a,34,44),(0x91725,34,51),(73400,35,45),(0x3d24a,35,47),(0x1324fe,35,54),(0x222881,36,50),(0x4080cd,36,56),(11397,39,44),(13919,39,46),(24871,39,55),(7683,41,49),(0xd8362,44,54),(0x79636,44,55),(2360,45,55),(0xc10fc,45,58),(0x13dc77,46,49),(8210,46,57),(0x1145ea,47,58),(0x6221f,49,53),(0xba462,49,54),(0x44703,49,57),(35448,50,53),(0x4d971,50,54),(0x2f264,51,52),(54055,52,57),(0x9cac6,53,53),(0xf1d61,53,56),(59663,54,55),(49110,57,57),(0x20255,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35200,![0,3,-1,0,2,2,-4,-2,2,-2,-2,1,2]),(597,![40,12,-33,0,14,-6,10,-4,-6,20,-24,-36,5]),(34162,![0,2,-3,0,1,2,-4,1,3,-1,0,-2,-2]),(9083,![0,4,-1,0,-1,-1,1,1,-1,4,-2,1,0]),(130,![7,-11,12,0,14,-16,-18,23,-14,8,9,27,-40]),(1000,![3,-9,-33,0,11,32,-34,-21,33,-35,13,-40,13]),(830,![40,24,-23,0,35,-13,7,-15,-15,5,-37,-1,29]),(76,![25,-34,40,0,34,-7,-28,-20,-9,-40,-5,32,-24])]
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
theorem conclusion : AffineWireTree.Solves t16259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16259

namespace W113Vega13.C00.N16262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x8b3bce3d3e928b00d6c52,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x20d30788de0a85dcdcfcc,0x1000200111100,[.raw 2 0x1fff55f 25 0x13a020a3805350533052e0a2b021f021d0418020d140b0f15]⟩,⟨2,0x49b60f3c00a4dd97e4f92,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13a020a3705350533052e052d021f0218020e040d1413]⟩,⟨2,0x1ed877d2f6bee9d95f590,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0x1422bb810edda70e174f2,0x111211000011,[.raw 2 0x3575ff5 25 0xa3805350533052e0a2b021f021d0418020d140b0f15013a02]⟩,⟨2,0x26c2da4a10e2e0f39ff6c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,0x363c1e4f0241862a53ec,0x110211000011,[.raw 2 0x35f5ff5 12 0x138020704013a0133013006]⟩,⟨2,0x42faf2d5ee3a187afc87a,0x110102001110,[.raw 2 0x35dff57 8 0x139020134020704]⟩,⟨2,0x43748fed293199efb73f4,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x257ad3d4deb639b382bde,0x110101001210,[.raw 2 0x35ddf77 25 0x13902053a053405310a2f0a2e0a230618020e020d0a0b0f15]⟩,⟨2,0x119d2ec151a5a74091578,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020704013902]⟩,⟨2,0x3303a17e38afbe3456fa0,0x110201010001,[.raw 2 0x35fddfd 14 0x12f020136023301320231012e0a]⟩,⟨2,0x4dc1b55da2fa9185c540,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0x21a31d2aadf6ea3ca69c8,0x1001210101110,[.raw 2 0x1f77757 14 0x136023301320231012e0a012f02]⟩,⟨2,0xb19ae5fd29f6c934fe62,0x1010010200111,[.raw 2 0x1df7fd5 40 0x6b93a01e13805d53601e13501af340aad3104a62f06872e022a212910b42301dc1510b419013302]⟩,⟨2,0x2a06a5048ec6e547d00a,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x22e21581ee03a186e9cf4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x10bf722a49462ec59ad86,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x3e935500c6ace4fa90a4,0x1010010001211,[.raw 2 0x1df7f75 25 0x131020a3705330532192e232c01260a1d041808110a0b4115]⟩,⟨2,0x2d9932e8767a07138678,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x27f8df90941651beca2d8,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0x85afdb0ddaaea6bfc798,0x110101001012,[.raw 2 0x35ddf77 29 0x1380133013106053a053405310a2f0a2e0a230618020e020d0a0b0f15]⟩,⟨2,0x12cef645417419ea97f6e,0x110100201110,[.raw 2 0x35dff57 10 0x1390222040134020704]⟩,⟨2,0x643155f51a09a970d8ae,0x101101110200,[.raw 2 0x375d5ff 25 0xa3705330532192e232c01260a1d041808110a0b4115013102]⟩,⟨2,0x9c3396b01201135923e6,0x101101211000,[.raw 2 0x375dd7f 40 0x1330206b93a01e13805d53601e13501af340aad3104a62f06872e022a212910b42301dc1510b419]⟩,⟨2,0x5054fb399d2f2758e328,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201330131012d06]⟩,⟨2,0x1dbe075ec2e388400e758,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16262.length) := [(0x4b04617c26fa9050e0c8e,3,38),(0x442a37229220299ab869e,3,40),(0x1ae6afc25f0feaa6efb0,4,40),(0xa6677387bd43579339bbc,11,15),(0x238a2855a30ebf562c8d08,11,26),(0x23ac6ae36b72245a5dc80,13,13),(0x131b719ce815807772d58,13,22),(0x4d6bda5fc62b3c2318170,13,25),(0x5a1c97b6139a908fb65c,13,26),(0x7e198686aa85b3aa42a6,13,39),(0x4b3176a9b2a6a4013fc6,13,40),(0x5062bad4809eb454c728,14,39),(0x70778601577bdc401d6fa,14,49),(0x7c8c8adf441fdeaf92bc,15,15),(0x1b042b079164429835fa8,15,34),(0x728324a076c4b0bce0944,15,49),(0x22e4b4ba0b679a9bbaa44,16,26),(0x23fe1bae31c678cc4fbe0,16,58),(0x51565fd1245b3b932d600,17,51),(0x8c5f24611739aa61d9ce2,17,58),(0x1472064bad1e656536d62,18,57),(0xb4fe7c8196a98c05ffc84,22,45),(0xeef7b33e62c67b861b568,22,49),(0xd42b15a981f9572c63da4,23,35),(0x20f81df682bf40dc32da,24,38),(0x17a94705489b1adc8f782,24,39),(0x22c0ff7ae4bae5515834,24,40),(0xdc92aa5b740e9039e1732,24,50),(0x187421fdf2d5eb5c4b75e6,24,53),(0x58fc10e76266e68ad05ac,24,58),(0x37546b1c46e936242b708,25,29),(0x7de5b3ad56c3804bb7660,25,50),(0xaf7b8c34f9e2a861ef6,25,52),(0x1267bbf20a861827fe007c,26,35),(0x2c94477c52783ec884354,26,49),(0x6ae322e10727662a1a142,27,56),(0x8b47179e1a19e8dbdaf54,29,46),(0xdff28b635a8918ed3c748,29,53),(0x62d26e4bc83d45edc404,31,35),(0x6073a9a5a8e894153e5d6,31,55),(0xbf97cc37972f87ddf9010,32,49),(0x48d0a0b0c17709e3c12ba,32,54),(0x12cd980089eb887e1812c2,32,56),(0xebbab176b752b7d54d600,33,56),(0x1cf0f0b946557b7b0d08a,34,38),(0x405f89b22797855b40bc0,35,39),(0xc378ee055093db3b4fe4,35,40),(0x18944822cd94dacd22b1a,35,41),(0x261fbc65faa9bde70beda,35,42),(0x1b6c427deb967c5db908e,38,51),(0x643b3fc357ceac1e2bc8,38,53),(0x9dd663e6fd72e1061434,38,54),(0x1556210903a7e97271d9e,38,56),(0x1b656c99ece2c910a151a,39,45),(0x243403fa95b59cb0e9fd6,39,55),(0xc59b0ac9106ddf3c6a58,39,57),(0x127b7d52a47705c93c3cd,40,46),(0x296c90d214565a2a899d0,40,47),(0x35beb743d3c1cd7eefcb,40,51),(0x3451f14b221ad0f3e060,40,53),(0x14f8a307dbe0aff8df3f,41,46),(0x3f9350ea8785147a2afe,42,46),(0xe279b0dc60e9496377fa7,43,46),(0x1a03386fc13d60f12d038c,53,53),(0xe44d982552a697d0557de,55,56)]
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
theorem conclusion : AffineWireTree.Solves t16262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16262

namespace W113Vega13.C00.N16263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,1187,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x40e77,0x111012000011,[.raw 2 0x3577ff5 12 0x13a02013301320231012c08]⟩,⟨2,0x19b0e,0x110201001110,[.raw 2 0x35fdf57 23 0x13902053a0a3805340531052f0a22021908180a0b0a13]⟩,⟨2,2740,0x110101001210,[.raw 2 0x35ddf77 25 0x139020a340a3105300a2f0a2e052c0a230818020d140b1415]⟩,⟨2,6185,0x110102001110,[.raw 2 0x35dff57 8 0x139020134020704]⟩,⟨2,17177,0x1001210101110,[.raw 2 0x1f77757 14 0x136023301320231012e0a012f02]⟩,⟨2,0x1ea97,0x110201010001,[.raw 2 0x35fddfd 14 0x12f020136023301320231012e0a]⟩,⟨2,0x3a7b9,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,42588,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,21218,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,1637,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,44117,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,14761,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,19644,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,82478,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,10057,0x110100201110,[.raw 2 0x35dff57 10 0x1390222040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16263.length) := [(11705,0,0),(24143,0,1),(23758,0,2),(22950,0,3),(23151,0,4),(23628,0,5),(23918,0,6),(23357,0,7),(23143,0,8),(23200,0,9),(23991,0,10),(23892,0,11),(22840,0,12),(11767,1,1),(22309,1,2),(23723,1,3),(23762,1,4),(23361,1,5),(23571,1,6),(23522,1,7),(23904,1,8),(23791,1,9),(23230,1,10),(0x9451f,1,11),(24801,1,12),(11218,2,2),(24150,2,3),(23482,2,4),(23545,2,5),(23132,2,6),(24121,2,7),(24613,2,8),(23562,2,9),(23928,2,10),(22751,2,11),(24080,2,12),(12120,3,3),(23720,3,4),(23703,3,5),(23746,3,6),(23331,3,7),(23283,3,8),(23252,3,9),(23454,3,10),(24099,3,11),(23546,3,12),(0x1856a8,3,53),(11445,4,4),(24107,4,5),(24255,4,6),(22937,4,7),(23327,4,8),(22099,4,9),(24468,4,10),(0x29b01d,4,11),(23294,4,12),(29136,4,39),(11624,5,5),(23204,5,6),(23922,5,7),(23619,5,8),(24307,5,9),(22993,5,10),(22995,5,11),(23789,5,12),(11662,6,6),(23819,6,7),(23467,6,8),(24260,6,9),(22857,6,10),(23226,6,11),(24246,6,12),(11685,7,7),(23043,7,8),(22651,7,9),(24254,7,10),(24817,7,11),(22761,7,12),(0x188a46,7,35),(11785,8,8),(23670,8,9),(23230,8,10),(23140,8,11),(23112,8,12),(11035,9,9),(24535,9,10),(24422,9,11),(23270,9,12),(11444,10,10),(23311,10,11),(23397,10,12),(11794,11,11),(23744,11,12),(22678,11,24),(0x27ddad,11,35),(0xf63a8,11,49),(0x166d2e,11,57),(11781,12,12),(50767,13,25),(0x642cd,13,46),(0xb46ad,15,49),(46382,17,57),(7341,24,29),(0x9c45a,24,34),(0xe5607,24,35),(0x6706f,24,52),(0x33e18,24,54),(0xd4fab,24,57),(0x1c379,25,35),(0x2bd6e,25,48),(82178,29,31),(0x104a5b,29,36),(7260,29,39),(0xa1890,29,44),(0x27676,29,45),(0xb756c,29,49),(47597,29,56),(0x3adc6,31,34),(0x119274,31,35),(0x9d312,32,49),(0x1df784,34,44),(59203,34,46),(0x1385cb,34,51),(0x6be85,34,53),(4979,34,56),(0x91a72,35,36),(0xd22fe,35,44),(0x4459c,35,46),(0x4b3a0,35,51),(0x14e054,35,56),(45548,36,38),(0xc1482,36,48),(0x2091dc,36,55),(9564,38,56),(0x5b3e7,45,49),(0xb1f1a,46,49),(0x443e4,46,54),(0x948b7,47,49),(0x14042a,47,51),(0x9d5f8,47,56),(0x753f0,47,57),(0x2ea64,48,51),(0xc4c82,49,49),(0x1acdbb,49,53),(0xa57f2,49,54),(0x3f678,49,55),(0x23ff08,49,58),(12769,50,50),(4387,50,52),(0xcff21,50,53),(0x36671,50,56),(0x88ef9,51,55),(0x6f8d2,51,56),(0x19859,51,58),(0x5aaa3,53,54),(0xb8ec9,54,57),(0x35c30,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1177,![19,3,20,1,11,3,-3,-40,-4,-19,-28,25,36]),(137,![17,-31,-40,6,-12,8,-1,-3,27,-29,22,-1,21]),(2581,![0,27,-3,10,8,2,13,-32,-1,-5,-24,0,40]),(1937,![19,-35,-15,9,17,3,-9,-10,15,-40,13,10,15]),(438,![0,7,-8,16,23,-5,9,20,-32,1,2,40,-1]),(1302,![30,14,-30,-40,-7,-7,6,0,-9,0,8,2,3]),(1762,![18,-19,-18,9,34,-19,-22,27,7,40,-26,-28,21])]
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
theorem conclusion : AffineWireTree.Solves t16263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16263

namespace W113Vega13.C00.N16265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x16bb41ae09cec281f5d0,0x11021000011,[.raw 2 0x3d7dff5 14 0x13a020139013602330231012c0a]⟩,⟨2,0xb7746e4bc20559a60a4,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a0201330131012c020c08]⟩,⟨2,0x1abc4d451f3bce5fd4c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x2b2bf2c3ad2c263c5d0,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,0x2d1352c95a42cbeb78a,0x11012001011,[.raw 2 0x3d77f75 12 0x13a0133013106012c020c04]⟩,⟨2,0x9fe0ee153dc3caa4868,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,0x306d6148a3abd5df64,0x1010010001211,[.raw 2 0x1df7f75 27 0x13102193932371933642e01af2c01270426321d1418281102ac15]⟩,⟨2,0x83a3ba3b8439017935a,0x1010010001112,[.raw 2 0x1df7f57 25 0x1310219393233322f01962e7d2c012a0428321d3c1202c513]⟩,⟨2,0xe79131af36e4792ca0,0x111012000011,[.raw 2 0x3577ff5 14 0x13a020b04013301320231012c08]⟩,⟨2,0xe1042f2b9adfec5824c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x7532d6249e9fc2780c4,0x110101001112,[.raw 2 0x35ddf57 28 0x5f381e371e3523335f311e2e012722210c1f0a121a1101b417013902]⟩,⟨2,0x3552ec1af594230b1a2,0x1001210110100,[.raw 2 0x1f775df 37 0x4b394b361935323204a630192e04bf2c13290126141d0a1903cc1809c91901380133013106]⟩,⟨2,0x489be5a32f6311e326,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x19c1f8cc06edf38593e,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0xfb18f4c8193d8d191cc,0x110201010001,[.raw 2 0x35fddfd 14 0x12f020136023301320231012e0a]⟩,⟨2,0x8a487bdf05e7127c8f6,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0xb7704ccb7cb1f41854a,0x1001010111002,[.raw 2 0x1f7757f 23 0x13901330131063c381e371e311e2c012a0a210c18550f]⟩,⟨2,0x5f143ce6fdcc6eead52,0x110101200110,[.raw 2 0x35ddfd7 38 0x182382837323623321931232e5f2c0227018223282006191c14640101dc1b01390133013106]⟩,⟨2,0x21a4896cfe028c4a07c,0x110101201110,[.raw 2 0x35ddf57 29 0x37380f33053219310f2e02270a231a200c1a0411021028014b19013902]⟩,⟨2,0x278380a26f981fee1c0,0x1100120110100,[.raw 2 0x17df5df 18 0x139013601330131012c0a013a0133013106]⟩,⟨2,0x7f73bce509627cba408,0x1100120111100,[.raw 2 0x17df55f 14 0x139013602330231012c0a013a02]⟩,⟨2,0x1f99f4268d795b5862c,0x1100102111100,[.raw 2 0x17df55f 12 0x1330131012c020c08013a02]⟩,⟨2,0x22fcda58e4be3c03d96,0x1100102110100,[.raw 2 0x17df5df 12 0x12c020c04013a0133013106]⟩,⟨2,0x40b364c73f0b7cbd93e,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16265.length) := [(0x4cafc11cee165d85ba74,1,17),(0x361be844a2d75665820,1,39),(0xb006672c17e773b0f5a,3,38),(0xfab68dd25bf0bbbd0a,3,41),(0x1cc361d1dbb32faa2fb8,11,26),(0x461ea069772dab6c7604,11,29),(0x28254778b7e9d4885e4a,13,46),(0x137d6e4c31db0769be46,13,51),(0x13d3d21ca2d99a16b0c4,13,56),(0x2b044f4e8c55d1958c12,15,54),(0x13bd14a46149e0e855fc,15,57),(0x47adc5a081fe0fae2690,21,49),(0x5e508c1677edc3f7dd0,22,54),(0x41bf0be88b284df0a758,23,35),(0x2579d907ae3d903ac324,24,35),(0xc443c73df7bcc4ec6,24,39),(0x2191f18d2cbfab3c3b82,24,51),(0xc4ee2ab8b4246913af0,24,54),(0x1af47fc03855227c9274,25,29),(0x15d5db66769948bf2414,25,34),(0x328529b70f4936e242a4,25,35),(0x22f1ef729342372b6e92,25,49),(0x228e74359bbac82d3704,25,50),(0xe6151529d54c5f4654e,25,52),(0x1ad5128c2f1594f609c0,25,55),(0x65f2c37da602fbf204c,26,35),(0x3ab3d71e5468e3cc97a8,26,51),(0x590b75993ccd8c2f4ce8,26,54),(0x1b44fa0b744b9d6b3844,27,54),(0x7b76cc395e22a9f0f830,29,36),(0x6cea56762e19442b58b8,29,44),(0x560301c928ec301a2e8,29,45),(0x15694410425ec2bc12e6,29,51),(0x26f80cddb02ad208f8de,29,56),(0x2c4111f0908b9665314c,30,34),(0x489445cb14e55ba06700,30,35),(0x699506f76b93277f29c,32,36),(0x5f88b2063752d61e941a,32,49),(0x320a102c18873c0dd62c,33,35),(0x31da52f31def3b83e7cc,33,49),(0x1c5fce74b2cdc0b5dc22,33,54),(0xd18b4c3d6a8bb7dd89fe,34,44),(0x693e839612a6faed2ae0,35,44),(0xb0f4463a094d663ab0,36,38),(0x239bb0e1d8aabcb5a91,38,44),(0x14206a119c552aabe84,38,49),(0x2fd02ae001ecdb89f76,38,54),(0x757e0bc689f3fdb447e,38,56),(0x86b3d6a5e69c4962960,39,44),(0x3be5f4da418b3d64d89,39,50),(0x36368dd224448f99040,39,54),(0x1785d8cd8e9bb5912d5,39,55),(0x65f5b32efe6655fd2bd,39,58),(0x6b7d926b0e081594b97,40,51),(0xbfcf8af010900dbe05,40,58),(0x7534e65e64bfbde0dc6,41,49),(0x927ae5af2af0fc20c7b2,44,50),(0x54fcca382270a40e32b6,44,55),(0xdb6ab5a782dd9fc15d1,46,55),(0x286acc1912ec41132839,47,47),(0x7fdb48fd4164303a5c79,47,56),(0x2c8a3044c26aa078e440,50,50),(0x547cede78554b53d60db,53,53),(0x134e148b6e9959bb5730,53,57),(0x43b6a50348c15576fe29,54,55),(0x1f41aae1c1f24c964072,56,58),(0x81560306e5a22d8b5efc,57,57),(0xa774caf3b573d4e82ccb,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16265

namespace W113Vega13.C00.N16266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,89011,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,97249,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,93682,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,86479,0x110101000112,[.raw 2 0x35ddfd7 23 0x3c381e371e311e2c012a0a210c18550f01390133013106]⟩,⟨2,9396,0x110101200110,[.raw 2 0x35ddfd7 38 0x182382837323623321931232e5f2c0227018223282006191c14640101dc1b01390133013106]⟩,⟨2,59337,0x110101001112,[.raw 2 0x35ddf57 28 0x5f381e371e3523335f311e2e012722210c1f0a121a1101b417013902]⟩,⟨2,0x30a50,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,36510,0x1001010211001,[.raw 2 0x1f77d7d 38 0x13901330131060182382837323623321931232e5f2c0227018223282006191c14640101dc1b]⟩,⟨2,12195,0x1001010110002,[.raw 2 0x1f775ff 28 0x139025f381e371e3523335f311e2e012722210c1f0a121a1101b417]⟩,⟨2,44900,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,18742,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,13351,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1c3f4,0x110201010001,[.raw 2 0x35fddfd 14 0x12f020136023301320231012e0a]⟩,⟨2,29997,0x1001210101110,[.raw 2 0x1f77757 14 0x136023301320231012e0a012f02]⟩,⟨2,17973,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401330131012f06]⟩,⟨2,34903,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,30951,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,10376,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16266.length) := [(752,0,0),(911,0,1),(1261,0,2),(1205,0,3),(1201,0,4),(1262,0,5),(1026,0,6),(944,0,7),(1358,0,8),(850,0,9),(1370,0,10),(1277,0,11),(706,0,12),(0x7fa6b,0,49),(981,1,1),(1510,1,2),(1242,1,3),(1150,1,4),(1033,1,5),(1505,1,6),(943,1,7),(1197,1,8),(1243,1,9),(745,1,10),(1472,1,11),(1617,1,12),(0x1cffc,1,39),(0x488b2,1,54),(791,2,2),(1180,2,3),(1014,2,4),(1173,2,5),(1273,2,6),(732,2,7),(1363,2,8),(819,2,9),(1028,2,10),(1395,2,11),(1056,2,12),(594,3,3),(1169,3,4),(1233,3,5),(1237,3,6),(1209,3,7),(1172,3,8),(1225,3,9),(1186,3,10),(1214,3,11),(1219,3,12),(0x67c33,3,15),(0x1b677,3,22),(0xbd613,3,32),(0x10b936,3,57),(0x21dc57,3,58),(743,4,4),(1040,4,5),(1005,4,6),(1391,4,7),(1240,4,8),(1503,4,9),(1105,4,10),(1324,4,11),(1411,4,12),(0xde865,4,51),(0x4330b,4,57),(702,5,5),(1270,5,6),(1236,5,7),(988,5,8),(1165,5,9),(1410,5,10),(1093,5,11),(1025,5,12),(818,6,6),(966,6,7),(1064,6,8),(1196,6,9),(1174,6,10),(1025,6,11),(1286,6,12),(1178,7,7),(761,7,8),(2042,7,9),(1277,7,10),(1296,7,11),(1694,7,12),(0x4ef04,7,29),(0xbe225,7,35),(831,8,8),(763,8,9),(1123,8,10),(976,8,11),(1112,8,12),(997,9,9),(1104,9,10),(1335,9,11),(1824,9,12),(757,10,10),(865,10,11),(907,10,12),(927,11,11),(1328,11,12),(1008,12,12),(0x3bfa1,13,35),(0x3c5d3,13,49),(0x5a6e9,13,51),(0x1fde4,14,49),(0x629ed,15,49),(57752,16,49),(0x1fbac,17,51),(31467,21,49),(63201,22,49),(0x180f19,24,35),(45135,24,39),(0x1ac48,24,51),(45882,24,53),(0x723cf,24,54),(0x2dfef,24,56),(26280,24,58),(87319,25,29),(0xa60d3,25,35),(0x31a5e,29,36),(3542,29,39),(25342,29,46),(52562,29,56),(72472,29,57),(0x37c04,30,49),(12968,32,39),(0x23084,32,46),(47001,32,53),(0x1362dc,32,56),(47992,32,57),(0x12fee5,34,44),(0x227e6c,35,43),(0x45966,35,46),(0x7befa,35,49),(0x5f5da,35,53),(0x81a44,36,55),(13785,38,51),(30385,38,53),(41793,39,45),(31974,39,55),(5378,41,49),(0x55b95,43,43),(0x5d293,44,54),(0x3e8f5,44,55),(0xc8c8c,44,58),(0x3835f,45,49),(0x21261,46,54),(0x3113d,46,55),(0x324bf,46,58),(89486,50,53),(0x9502c,50,57),(0xf83ee,51,58),(0x61bcd,53,53),(0x35d7e,53,55),(0xc1013,54,55),(0xbe4d6,54,58),(0x85abf,55,56),(0x35c4e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1760,![18,-7,10,0,13,-8,-34,7,2,-5,-11,40,-8]),(703,![12,-40,-17,0,0,12,-12,20,-6,1,25,-16,-20]),(52,![17,-4,17,0,-12,4,3,-40,16,-39,7,-7,-30]),(1388,![7,11,3,0,-13,16,19,-1,-40,5,7,23,-17])]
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
theorem conclusion : AffineWireTree.Solves t16266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16266

namespace W113Vega13.C00.N16270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1ea55,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201330131012c020c08]⟩,⟨2,98319,0x11021000011,[.raw 2 0x3d7dff5 10 0x1370201390224020b06]⟩,⟨2,21196,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020c04013802]⟩,⟨2,51767,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224040137020b04]⟩,⟨2,37917,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020104]⟩,⟨2,48634,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013902]⟩,⟨2,61864,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,57563,0x1001010121100,[.raw 2 0x1f7775f 8 0x13902012f020104]⟩,⟨2,2643,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x1940c,0x20110101100,[.raw 2 0x3fd775f 8 0x135020138020c04]⟩,⟨2,26595,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,86035,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,63819,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013702]⟩,⟨2,21902,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,79008,0x1101001210001,[.raw 2 0x177ddfd 10 0x134020b040135020104]⟩,⟨2,5333,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩,⟨2,69943,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,3725,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,34776,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16270.length) := [(2244,0,0),(4702,0,1),(4600,0,2),(4769,0,3),(5099,0,4),(4943,0,5),(4259,0,6),(5062,0,7),(4611,0,8),(4562,0,9),(5242,0,10),(4689,0,11),(4113,0,12),(2378,1,1),(4697,1,2),(4776,1,3),(4784,1,4),(4780,1,5),(4678,1,6),(4752,1,7),(4768,1,8),(4691,1,9),(4892,1,10),(4674,1,11),(4638,1,12),(0x48005,1,17),(0x284d0,1,29),(56256,1,39),(0x10a73c,1,48),(2301,2,2),(4747,2,3),(5009,2,4),(4880,2,5),(4427,2,6),(5026,2,7),(4652,2,8),(4674,2,9),(4992,2,10),(4705,2,11),(4355,2,12),(2373,3,3),(4722,3,4),(4749,3,5),(4800,3,6),(4701,3,7),(4789,3,8),(4801,3,9),(4729,3,10),(4754,3,11),(4788,3,12),(0x39b02,3,47),(0x138454,3,51),(0x204051,3,56),(0x12bd74,3,57),(2135,4,4),(4539,4,5),(5428,4,6),(4331,4,7),(4999,4,8),(5027,4,9),(4093,4,10),(4752,4,11),(5564,4,12),(2313,5,5),(5080,5,6),(4570,5,7),(4819,5,8),(4889,5,9),(4411,5,10),(4778,5,11),(5183,5,12),(1915,6,6),(5405,6,7),(4465,6,8),(4408,6,9),(5615,6,10),(4736,6,11),(3618,6,12),(2299,7,7),(4836,7,8),(5098,7,9),(3914,7,10),(4841,7,11),(5607,7,12),(2340,8,8),(4589,8,9),(5116,8,10),(4870,8,11),(4400,8,12),(2329,9,9),(4957,9,10),(4769,9,11),(4364,9,12),(2123,10,10),(4735,10,11),(5709,10,12),(0x470526,11,11),(4696,11,12),(0xf58d3,11,46),(0x1f50a7,11,54),(0x17df09,11,56),(0x1c681a,11,57),(1707,12,12),(0xa90fc,12,54),(0x261d7,14,49),(39354,14,54),(0xb8a0a,15,49),(0x357ba,16,53),(0x73541,17,36),(11898,17,44),(6686,17,49),(39562,18,54),(35716,19,49),(0x24c14,21,49),(17920,24,25),(0x61eef,24,35),(87545,24,51),(0x1c415,25,46),(0x1c182,25,49),(0x2fdde,25,54),(0x2a018,27,49),(5468,29,39),(0x3d92b,29,44),(0x8373f,30,49),(0x20b92,31,35),(0x5e9e7,32,36),(0x30199,32,44),(0x34960,32,49),(0x21545,32,51),(0x6dd975,34,36),(0x126289,34,44),(0xef343,34,51),(0x4263b,34,55),(0x90543,35,46),(0x1b2a12,35,55),(22950,36,39),(0x12b578,36,54),(0x435665,36,56),(0x2512b,36,57),(13263,37,49),(51341,39,44),(13153,39,46),(1662,42,49),(0x631e0,43,54),(25948,44,47),(0x8cace,44,50),(0x8da41,45,56),(0xeffa6,46,57),(0x464ce,51,51),(36204,51,53),(29340,51,57),(0x3268d,52,54),(0x68623,53,53),(0xa83fe,55,55),(0x2a714,55,56),(0x43d2c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(615,![18,3,12,-1,-24,-12,33,-23,10,12,-29,1,40]),(46,![6,7,-8,3,-4,-7,2,-40,14,-13,31,-1,-7]),(0x1997b,![0,1,-1,0,4,1,-3,-1,2,-1,-2,-1,4]),(39214,![2,-4,-1,2,2,0,1,-1,-2,-1,0,-1,1]),(0x24faf,![1,1,1,0,1,0,0,-1,-2,0,0,4,0]),(203,![8,8,6,2,12,-3,-3,-5,-17,-4,1,40,5])]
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
theorem conclusion : AffineWireTree.Solves t16270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16270

namespace W113Vega13.C00.N16271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5d543,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201330131012c020c08]⟩,⟨2,16218,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020c04013802]⟩,⟨2,55340,0x110101000012,[.raw 2 0x35ddff7 27 0x13902143605340f310a2f0a2e061a0a180212060f060e140b2817]⟩,⟨2,0x24a4d,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1b7cf,0x20110101100,[.raw 2 0x3fd775f 8 0x135020138020c04]⟩,⟨2,20491,0x121001010011,[.raw 2 0x377ddf5 8 0x138020135020c04]⟩,⟨2,0x1bc73,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020134020b020106]⟩,⟨2,76360,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,60411,0x1100102111100,[.raw 2 0x17df55f 12 0x1330131012c020c08013702]⟩,⟨2,12442,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16271.length) := [(31840,0,0),(63572,0,1),(63678,0,2),(63719,0,3),(63410,0,4),(64054,0,5),(63606,0,6),(63713,0,7),(63794,0,8),(63492,0,9),(63683,0,10),(63655,0,11),(63657,0,12),(31885,1,1),(63836,1,2),(63701,1,3),(64018,1,4),(63330,1,5),(63764,1,6),(63685,1,7),(63776,1,8),(63810,1,9),(63741,1,10),(0x18c9c3,1,11),(63763,1,12),(0x1bb3e,1,14),(0x539aa,1,24),(64898,1,39),(0x2ae9e,1,46),(0xc1b10,1,54),(0x50abb,1,55),(0x6bcde,1,57),(31876,2,2),(63703,2,3),(63958,2,4),(63347,2,5),(63779,2,6),(63715,2,7),(63657,2,8),(63889,2,9),(63743,2,10),(63733,2,11),(63771,2,12),(31848,3,3),(63725,3,4),(63698,3,5),(63698,3,6),(63696,3,7),(63692,3,8),(63698,3,9),(63704,3,10),(63706,3,11),(63704,3,12),(0x1d8bb6,3,48),(0x9a4f4,3,52),(0x3f49b9,3,56),(32298,4,4),(62508,4,5),(63930,4,6),(63647,4,7),(63905,4,8),(64141,4,9),(63819,4,10),(63693,4,11),(63891,4,12),(1959,4,39),(0x24d327,4,57),(32627,5,5),(63400,5,6),(63781,5,7),(63481,5,8),(63142,5,9),(63538,5,10),(63704,5,11),(63485,5,12),(31881,6,6),(63693,6,7),(63749,6,8),(63802,6,9),(63734,6,10),(63700,6,11),(63737,6,12),(31842,7,7),(63695,7,8),(63665,7,9),(63690,7,10),(63696,7,11),(63714,7,12),(0x7a14a,7,34),(31801,8,8),(63847,8,9),(63702,8,10),(63744,8,11),(63701,8,12),(31924,9,9),(63780,9,10),(63666,9,11),(63789,9,12),(31864,10,10),(63708,10,11),(63718,10,12),(31838,11,11),(63700,11,12),(0x1591f8,11,29),(0xdf8fa,11,34),(88261,11,39),(0x1a9b82,11,46),(0x45590,11,49),(0x22611,11,53),(0x161533,11,55),(0x9559a,11,56),(31868,12,12),(59528,12,57),(13533,13,54),(58217,14,49),(0x3be4b,15,49),(0x81a86,16,49),(0x39b62,16,54),(0xcdcda,17,44),(0x8a469,17,49),(0x123622,17,51),(0x9e6fd,19,49),(0xbc476,24,35),(0x24c81,25,34),(50787,25,46),(0x72e4d,25,56),(0x43699,28,49),(0xd9c05,32,36),(0x34fd7,32,44),(0xd5de0,32,49),(13907,32,51),(71705,32,57),(0x5e3b6,33,49),(76480,33,57),(0x4e5901,34,36),(37133,34,39),(0x4051d7,34,44),(0x1c88e,34,45),(0x25a357,34,51),(1104,35,39),(0x34145c,35,49),(0xb098d,35,51),(0x36373,35,53),(44355,35,54),(23852,35,55),(0x1a661,36,39),(0xe5342,36,48),(0x2a961c,36,54),(0x25b8dc,36,56),(0x1c6b5d,36,57),(58761,39,44),(15642,39,51),(53601,42,49),(0xa77f8,44,48),(0x126516,44,52),(0x20d025,44,56),(0xc46ad,44,57),(0x34cd2,45,56),(0xc1fbd,46,55),(0x60ada,49,56),(0x27a4e,50,54),(0x3e304,50,57),(0x33505,51,52),(0xb9271,51,54),(0x11d323,51,57),(0x3607e,53,55),(0xe751d,55,55),(0x6f2cc,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x35b30,![1,1,1,0,-1,0,1,-4,1,1,-3,0,4]),(973,![9,-10,-9,0,-31,40,-8,2,-5,-15,-4,0,-6]),(2214,![34,13,-25,2,6,0,4,6,-40,30,-11,17,-2])]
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
theorem conclusion : AffineWireTree.Solves t16271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16271

namespace W113Vega13.C00.N16272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa654e08f73fdb74dfd498,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020138020b020406]⟩,⟨2,0x6a2977d6dcdace9e8e9d4,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201330131012c020c08]⟩,⟨2,0x192a4fbc387aa48c754af8,0x111021000011,[.raw 2 0x357dff5 10 0x137020b040138020404]⟩,⟨2,0x1214f28f1a2ea0c91ef2b8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380204040137020b04]⟩,⟨2,0x32c6f31dd1391d8215d5fc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x2e5b2cc8384cdc62e0d00,0x1000120101100,[.raw 2 0x1fdf75f 10 0x138020137020b020406]⟩,⟨2,0x2968131bc1d09d7648a0f4,0x1001010101102,[.raw 2 0x1f7775f 14 0x13801360130020b08012f020104]⟩,⟨2,0x89086ac03ba4d2e696a04,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401330131012f06]⟩,⟨2,0x2efdaecefc9afbab2b0d4,0x1000210101110,[.raw 2 0x1ff7757 12 0x13802010401330130012f06]⟩,⟨2,0x108ba7b15dd55c2976f370,0x110201010011,[.raw 2 0x35fddf5 12 0x12f02010401380133013006]⟩,⟨2,0x948735a872d8cd7fadc24,0x110101011002,[.raw 2 0x35ddd7f 12 0x1330131012f06012e020c04]⟩,⟨2,0x483e9df6e8ded081c3f94,0x110110201100,[.raw 2 0x35d7f5f 10 0x135020b040134020104]⟩,⟨2,0xd67cbfa77eec9a6138118,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x6ef1075bee14743ea52c,0x1110010001112,[.raw 2 0x15f7f57 25 0x131020b040a380a3614320f2f142e0221041d021c02172313]⟩,⟨2,0x1999e6040db518521914c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x3909d204f2b9c2e0a59d8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x2d25a442596d4ea7ad5f8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201330131012d06]⟩,⟨2,0x48558af2a254578bfba28,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201330131013006]⟩,⟨2,0x380963e2479298ce76540,0x111201010001,[.raw 2 0x357ddfd 12 0x1330130012f060138020104]⟩,⟨2,0x47606079fe0d019a3110,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1300201330131012c06]⟩,⟨2,0x1809f261d2dbaa6cb26f0,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330131013006012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16272.length) := [(0x3046c09ccbe88e9121dc40,1,17),(0x4a96cdb1d61b4cbd06a38,1,38),(0x2b0913e2cc514dff9e338,1,39),(0x7a535b29911e0611f2ee4,3,38),(0x1243332bc00417fa0b2bd0,11,13),(0x7e0fa346988fe2b3449f8,11,38),(0x9e98529d34010da84147c,11,40),(0xa7742d31732a96e74f60,13,45),(0x49ff57ef5e15aec529bb48,14,35),(0x4698becd3673016d45280,14,39),(0x25ecbbe23b7ac1643dadd8,14,45),(0x49ce45a527b933c83ebe3c,15,49),(0xe151e6758c81e4725c068,15,56),(0xe709e18a0870ebdee1ccc,16,16),(0x7bf1408fea2db9768750,16,33),(0x54fde807476d41041a69c,17,17),(0x69d8552eb6d7d3627c050,17,25),(0x108d04f380fb97242483bc,17,44),(0x90181e8740676587887d8,18,35),(0x98f225b3a84ecbfe590e4,19,52),(0x1bb9e7b6e72ef9fd8f8a3c,20,44),(0x207092520269f8f85134c,20,46),(0x944e8e9c99878347b96dc,20,54),(0x5f25475b642c9be3ad2500,20,56),(0x216eb1e5c125223ba7b30c,21,49),(0x4e7474d8a759a78ec258c,21,54),(0x116425235ea49161939c6c,22,44),(0xfdf18f86c8dde1d8d9730,23,35),(0xe9112b181551834acdda8,24,24),(0xa7a4a4d38e410eb96a540,24,25),(0x2091e284b21d4e5311ed58,25,48),(0x95618534e2163a7b83bf8,25,49),(0xdab337113cc3ad105a9a8,25,52),(0xf46059c105ef9fa42e800,26,26),(0xf88db11ccaf564cc8d01d0,26,35),(0x715abc787f50464b679e60,26,56),(0x1c3781bede01268a2a8810,27,35),(0x19addb5ae8ae36fb6781e8,29,29),(0x1df5f3afb168fa2683598,29,39),(0xe856840dc3374c4b62e2c,29,44),(0x22578c85d862293a255b0,29,46),(0x1f2934342025588f0f7db8,29,50),(0x44e26e11288010e57987b4,29,51),(0x38f92f84fd8c4b848b2334,29,53),(0x7a158609cec02bead76a8,29,56),(0x2a627e0c54c694a5feac38,31,35),(0x1470de6cf4d96cfb79d784,31,49),(0x166e5c581b6a4ac075ae80,33,49),(0x7d2405c7f001497ccc44,33,52),(0x14e0325c57c31a1a6c6a00,35,38),(0x980cef879731b8c11af74,35,39),(0x5d1d667906accd7a887a0,35,40),(0x9a46b5e3521776de813fc,35,42),(0x20d7b70dc8086e198abee,38,51),(0x15956abd83cb9b57247e0,38,54),(0x1cbe883ebeea5df352d790,38,56),(0x186e621825a9f7b48cfd,39,39),(0x29fb5a53738f11590538,39,45),(0x11756ba4746ea07913560,39,46),(0x6b8495e7305ced1497638,39,49),(0x88c55f8282339c7a60438,39,54),(0x6eb3653512a7d8d944f46,40,49),(0x55aa151df6ecb209860d4,40,54),(0x140fb7d07e1e48156ab4c,41,46),(0x13a11e9f4ca026adfb944,41,54),(0x1847b84835e190b6e49b0,41,56),(0x16c2fc0c635fce36c87c2,42,44),(0x16d713ba2ebb18e07d5a2,42,46),(0x2487e44d1160395bce674a,49,49),(0x37f7499e243ae11aa5c2d0,53,53),(0x31b52be2819b98be624229,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16272

namespace W113Vega13.C00.N16276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3091359485eab911c58,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020704013802]⟩,⟨2,0x2d6886fedabecad6162,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13a020138020704]⟩,⟨2,0xa9f473f3079d16e2bae,0x1000100111200,[.raw 2 0x1fdf57f 24 0x13a0219397d387d2e192d01270426321f0a18320e029313]⟩,⟨2,0x6a6ce541433f1a07b62,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013402]⟩,⟨2,0x497ab47cc2caae3ca,0x20110101100,[.raw 2 0x3fd775f 8 0x135020138020c04]⟩,⟨2,0x169d6d25fd2f02f8666,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x5fbbe71f573c49273ae,0x1020110101100,[.raw 2 0x1fd775f 13 0x13a0135013101250209013802]⟩,⟨2,0x234f9c203a671e6f9d0,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩,⟨2,0x1792276942a30d60f4a,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0x4f79cf3561a9e4bb53e,0x111011000211,[.raw 2 0x3575ff5 24 0x19397d387d2e192d01270426321f0a18320e029313013a02]⟩,⟨2,0x24d1ef3b4fcfe0653f8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x957ef5ae2cefb2aee6,0x1000110121110,[.raw 2 0x1fd7757 10 0x13a0207020106013902]⟩,⟨2,0x105beffc7a4e1016862,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201330131012d06]⟩,⟨2,0x1dbb790bb4ab97939e0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x22c037e4c8eb3138fdc,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x36b11947512cfe5fe0,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x134020135020b020106]⟩,⟨2,0x3ae727a69055fb0b6a6,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040135020b04]⟩,⟨2,0x3b567815cea72c63d7a,0x121001010011,[.raw 2 0x377ddf5 13 0x13802013a0135013101250209]⟩,⟨2,0xc93250ea6331345f60,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13801320131060135020b04]⟩,⟨2,0x12520e29f7f80e98470,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013502]⟩,⟨2,0x32d8db383cf87d8216,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401330131012f06]⟩,⟨2,0x5eb4d4b790444fb956,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16276.length) := [(0x15e1fa76f134424a21a,1,39),(0x1dec55729a13def8b4f8,3,15),(0x1b85ef3ef7a8f8c10b20,11,32),(0x1386427720d85d55dc74,13,49),(0x99862cc3480b6745c84,13,54),(0x13e7e48b4e6912ef5ba,14,39),(0x89811e83af19c7e2c74,14,49),(0x6bd0e0f9eb12bad8ebc,14,54),(0x229eac029a78a529234,15,51),(0x887d4e8a3a1311c59a4,16,16),(0x5ef0e7bbcffcc817c4,16,53),(0xd531af4920914ab427a,18,45),(0xfc8472a8ea2a5bfa02,18,49),(0xf2e718c26f2405648a4,18,54),(0x9d0903e76d2d357be92,18,55),(0x86d010fb1742a6664b4,19,54),(0x404ed6096dbc63884c2,19,55),(0x264b28241af7e558e2,19,58),(0x272def9a50e50dd369a,20,46),(0x84b6d7776ed62cba8b4,20,51),(0x11da4cbc9afd90394bd0,23,54),(0x1ad62fcbd5991e57b56,23,57),(0x34658dbfd1576f2d610,24,25),(0x2eb22ff7efa4f21d0c74,24,35),(0x897e25c56b86248dab4,24,54),(0xfad5d1d3b59b45c48a8,24,58),(0x2822d75baf6365d7c78,25,25),(0xacb978c843afa2e2f08,25,35),(0x326fcd2651ce1e2282,25,46),(0x24713ad414285c5327c,25,57),(0xfb5f06a6e3cd8d83364,26,49),(0x6c4748cf266b53c69c,26,58),(0x33f086f73c106d0ef9a,27,54),(0x3c17f3e599472f7b272,27,58),(0x4ff06f801473ede3b34,28,51),(0x856ec0718bbca47e074,29,29),(0xb56605e15be06038a88,29,31),(0x65496d65dca9425a66,29,39),(0x66a9a686d848c45940c,29,46),(0x199285cc8c8e7e8db44e,29,51),(0x4669a598265fe18e6b6,29,53),(0x352466e87ad4cdf53dc,29,58),(0x19dd7e424a05b5f12a68,30,49),(0x5435031586bff87ddbc,31,34),(0xae3950e58c470abaa0,31,39),(0x1b553ee98a2c61728a98,31,46),(0x9959c54533df39db99e,31,54),(0x6fa2b8df071c7ac54c,31,55),(0xffa2a71faad9bb171de,31,57),(0x499bc7229a292d957a8,31,58),(0x451a522d097bba615580,32,36),(0x7f82f00164173293318,32,51),(0x5456f97194f2e39b20,33,39),(0x709210df369ccd767e4,33,46),(0x13a53a1eb9afb935edee,33,49),(0xc53ac4f4f7a5c3f116,34,53),(0x26f0f9c9c87bfe710a2a,36,57),(0xb7d763b7fac9ecbaa3,38,49),(0xb1fc3a645b057c374,39,39),(0x16101441c1a592ab368,39,44),(0xa31df316434704e12e,39,45),(0x984f8031732ea543f3,39,46),(0x28bc003f01b3d748a2f,39,54),(0x14eef3d35f4c55f82c5,40,49),(0x1cafdda7776ea4e4e69,42,46),(0x1913340746c158f2a1c,42,49),(0x1013f11a29817b3d00bd,43,54),(0x175772f275266c566ce8,46,50),(0x2ad7478994cbd7b3d359,53,53),(0x13cc0d574a623aaef75b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16276

namespace W113Vega13.C00.N16277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26296,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013702]⟩,⟨2,37093,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x1c3f2,0x1020110101100,[.raw 2 0x1fd775f 15 0x1370235013202310125030b013802]⟩,⟨2,0x27dab,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013a02]⟩,⟨2,26119,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013402]⟩,⟨2,48974,0x110110201100,[.raw 2 0x35d7f5f 10 0x135020b040134020104]⟩,⟨2,13944,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩,⟨2,40417,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1da9c,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012d06013202]⟩,⟨2,0x1cacb,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0x1a5ee,0x1101001210001,[.raw 2 0x177ddfd 10 0x134020b040135020104]⟩,⟨2,11103,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩,⟨2,28602,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013502]⟩,⟨2,11531,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16277.length) := [(1082,0,0),(4460,0,1),(4279,0,2),(3852,0,3),(2982,0,4),(4122,0,5),(3506,0,6),(3860,0,7),(4809,0,8),(3626,0,9),(3991,0,10),(4025,0,11),(4015,0,12),(0x17e3f6,1,1),(3227,1,2),(3681,1,3),(4251,1,4),(3173,1,5),(4042,1,6),(3814,1,7),(2572,1,8),(4792,1,9),(3537,1,10),(3761,1,11),(4027,1,12),(0x4f8a5,1,14),(0x12ec2e,1,24),(23522,1,29),(0x4c6f2,1,31),(43402,1,39),(0x41981,1,46),(1742,2,2),(3537,2,3),(3795,2,4),(3865,2,5),(3803,2,6),(3689,2,7),(3701,2,8),(3492,2,9),(3682,2,10),(2854,2,11),(3690,2,12),(1752,3,3),(3990,3,4),(3954,3,5),(3632,3,6),(3590,3,7),(3610,3,8),(3687,3,9),(3517,3,10),(3289,3,11),(4273,3,12),(0x31a5da,3,35),(0x197ec,3,46),(0x12796b,3,49),(0x139d20,3,53),(0x3bd975,3,57),(1389,4,4),(3106,4,5),(4048,4,6),(4358,4,7),(4375,4,8),(5024,4,9),(4381,4,10),(3757,4,11),(2749,4,12),(1734,5,5),(3990,5,6),(4016,5,7),(4395,5,8),(3460,5,9),(4235,5,10),(3483,5,11),(2271,5,12),(1740,6,6),(3516,6,7),(3504,6,8),(3697,6,9),(3427,6,10),(4083,6,11),(4619,6,12),(1709,7,7),(3418,7,8),(3315,7,9),(3341,7,10),(3919,7,11),(4561,7,12),(0x419596,7,49),(1385,8,8),(2983,8,9),(3258,8,10),(3438,8,11),(3845,8,12),(1854,9,9),(3257,9,10),(4875,9,11),(5334,9,12),(1608,10,10),(3754,10,11),(4680,10,12),(1186,11,11),(4132,11,12),(0x8f45e,11,44),(0x296e75,11,49),(0x87bf8,11,54),(732,12,12),(0x37311,13,46),(0x38535,14,54),(0x2e4ca,15,49),(0x1fc30,16,49),(0x2de1e,19,54),(96141,22,49),(0x817d0,24,35),(1637,24,39),(35226,24,46),(77561,24,49),(0x69d16,24,54),(0x329ab,24,58),(0x1a07c,25,29),(42096,25,46),(0x765f9,25,54),(4244,29,31),(0x6dac1,29,36),(0x354ec,29,58),(37496,30,46),(58863,31,54),(0x8932d,31,56),(3162,32,46),(0x4e9d5,34,36),(0x1e9926,34,44),(0x1c1eae,35,49),(0x9a498,35,55),(0xaf5c1,36,50),(0x2cda07,36,53),(0x17cd10,36,54),(0x4a194b,36,55),(0x22606d,36,56),(0x103596,36,57),(39303,39,44),(52350,39,49),(29980,39,53),(51021,39,54),(49511,39,55),(7496,40,49),(0x4185d,43,46),(37257,44,51),(0xe8794,44,58),(79864,46,50),(0x78fc3,46,53),(0x29b0b,49,49),(0x53694,49,53),(0xc449a,51,57),(0x156bf8,54,55),(0xbd3d0,55,55),(0x36e23,56,58),(0x3f2d2,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![32,2,5,6,22,-22,-7,-6,-16,5,-13,40,-4]),(457,![19,1,-24,-12,35,-8,9,-15,18,-40,-8,-22,31]),(54274,![1,0,3,-1,0,-2,4,-2,-1,0,-2,1,2]),(3577,![6,0,4,13,-11,-20,15,10,3,5,15,16,-40]),(26819,![3,0,-2,-2,4,-2,-1,2,-4,2,-1,2,0]),(0x1f316,![2,0,2,-1,0,0,1,-4,-1,-2,-1,2,2]),(85,![3,-33,10,-2,-16,27,-7,-3,21,-40,3,-25,-18]),(23737,![2,1,2,0,0,-4,3,-4,0,2,-1,1,1]),(341,![5,-2,10,2,38,23,-12,-21,-32,-40,-22,34,40]),(483,![7,12,-4,-6,2,-11,-2,21,-29,16,8,40,-22]),(1318,![40,-32,-17,-6,13,1,6,0,-32,10,-8,-30,-8])]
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
theorem conclusion : AffineWireTree.Solves t16277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16277

namespace W113Vega13.C00.N16279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xec931db31b01f5ebbb3e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13a020138020704]⟩,⟨2,0x3a266fc4ce20e6284e9ea,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13a020a3805350533052e052d021f0218060e1411]⟩,⟨2,0x6018d67b209812164c44,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020704013802]⟩,⟨2,0xf3b4752831d838994106,0x1020110101100,[.raw 2 0x1fd775f 13 0x13a0135013101250209013802]⟩,⟨2,0x79ae501960d2941b0a96,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x9e56ef56c311f7bd814e,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x2473f3ebf54493fd3f7e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0xff1241cb111d78d95ffa,0x111001020011,[.raw 2 0x357dff5 8 0x13802013a020704]⟩,⟨2,0x1b433df27d1f50b09f9ce,0x20110101100,[.raw 2 0x3fd775f 8 0x135020138020c04]⟩,⟨2,0x10e6a4a9b0237532b759e,0x120110101100,[.raw 2 0x37d775f 12 0x135020b0401380132013106]⟩,⟨2,0x8399e22560b0277640c8,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201390133013006]⟩,⟨2,0x1cff413c69f472c68770,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0xcbf7c9caee2bed2e0ece,0x121001010011,[.raw 2 0x377ddf5 13 0x13802013a0135013101250209]⟩,⟨2,0x3e47d297f26f4a023a66,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x663879eb29b03c3133fa,0x1000210101110,[.raw 2 0x1ff7757 10 0x1390201330130012f06]⟩,⟨2,0xda3fa158f626982a78aa,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201330131012d06]⟩,⟨2,0xb27ce3a4fb27deaed458,0x111011000211,[.raw 2 0x3575ff5 21 0xa3805350533052e052d021f0218060e1411013a02]⟩,⟨2,0x96160583fb3d3386d8c0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0xc8236285c60a1b1b28b4,0x1020010001111,[.raw 2 0x1ff7f55 12 0x13102013801350132020b08]⟩,⟨2,0x16bff0063e5f0b157db92,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x175756672b705f681a032,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x134020135020b020106]⟩,⟨2,0x9eaf93373a36fcab512e,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040135020b04]⟩,⟨2,0x1943afab003a6bb834a72,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0x1923bc06a46c271d1584,0x1001210101110,[.raw 2 0x1f77757 10 0x1390133013006012f02]⟩,⟨2,0x5e2573cde0bc3cd697a0,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩,⟨2,0x485f9b631547876c44ea,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16279.length) := [(0x4eae308bf54969da4e02,3,40),(0x2830a47f021558e4facdc,11,15),(0xbc647b1807f12670aa38,11,38),(0xee91dfc9f95f6ae615b0,13,25),(0x57ea5abbd7ec446c9081c,13,49),(0x54ca770194dc1bc68e48,14,39),(0x1a99e12915d167b6a8840,14,45),(0x9ac01af633c8cce6142be,14,49),(0x93205737c2a92fdff1afa,14,54),(0xd29665b532f18dcab148,15,34),(0x7ca07b9db81f0e8442d6,15,55),(0xdb6d7a6eed6ced8314fc,16,24),(0x38ae06e490ae3f25ff54e,16,49),(0xf93fcb55e79fcf29903a,16,55),(0x1063b6f7547b12e86eca2,18,44),(0xda35daff1e0a938fcbee,18,56),(0x5c47700fa44bb58cfbcb6,20,51),(0x1dbf6bc392da27b8c41c2,22,49),(0x6277ed3a3e1f8e84e0fa2,22,57),(0x41683b74fe3f168b9a40,23,35),(0x84428c9cc2976d27de768,23,54),(0x22b9761af1af6f0dba79a,23,56),(0x3203833210e59e790ac4,24,24),(0x2cf8b19b352ca525a5e0c,24,25),(0x2705101137f2e4dd4c664,24,34),(0xb72c6211404fce4d6081c,24,35),(0x242f37a968cb30fc459d0,24,51),(0x16fa44250413d9dc29886,24,55),(0x101be93ad8b5391aff042,24,58),(0x37fc345cf31952bdbf266,26,49),(0x50892fa091a663d05180e,26,57),(0xa765fd685b692d43c64,27,54),(0x232fede97f02a0d27780c,28,51),(0x2d3e860b50a3b5b0c3c08,29,29),(0x14e99d5a49efc98b674cc,29,31),(0x2aba1b0d5fb4692b53092,29,53),(0x24c7644f8141e8075b66a,30,46),(0x82bec6e5a586cd46397c,31,32),(0x12b3aa382c0753a14716e,31,55),(0x84d311ed7203cdca7cc94,32,57),(0x776b1d37c0ea496e9f2a,33,46),(0x7d5721a916a02e6ea1e8,33,51),(0x1a3c6b3bfbfe276dff870,33,54),(0x13ab1cb81da35ae59ad46,35,40),(0x9e999d33784ef75f9073,38,49),(0xb34a764d491977cd376,38,54),(0x1d604a5f08d5eaf1eec5,38,57),(0x454fd51b7fdad69141e,39,39),(0x39dfe3fa35bde7daddc9,39,44),(0x53cae95660f6c6f37538,39,45),(0x55e696a9bcb763a350d7,39,46),(0x76f680b0e314e8bb4ef8,39,56),(0x5141d0e72e66e6ed547c,39,58),(0x35a18f21a12d2b2bfa58,40,47),(0x1b7694c2f2c8d19927cf,40,49),(0x12f88484d07903f7a928,40,54),(0x154ba5c6d6d344da4d8d,40,55),(0x1c07a851bab4fe40d80a,40,58),(0x3f7594d180fde401ddf2,41,49),(0x29859918bd1f3153b911,41,54),(0xb88682038f5bd1089098,42,46),(0x275f1c6308a9ba8acf7,42,54),(0xfcb6a69cfa4ec9b02d4a,46,57),(0xadce935e08be5ef10057,47,47),(0x121a39bd881318507a81b9,53,53),(0xa8b41dcf6b152b38b48ba,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16279

namespace W113Vega13.C00.N16280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1fbd7691f20000d34f608,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x3c7ff9b8a45f6513ed40,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013a02]⟩,⟨2,0x13981b776da437d2578d8,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x13dcd3801a61aef3bd0f8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013702]⟩,⟨2,0x16945d72f3cb6e32320,0x111012000011,[.raw 2 0x3577ff5 12 0x13a02013301320231012c08]⟩,⟨2,0x2d8f168ed4a0df444f940,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13801370135013201310a013a02]⟩,⟨2,0x5b75f6daa74cb0c56828,0x1000100111102,[.raw 2 0x1fdf55f 29 0x5391e370a36053514322331142f142e0221021d021804122319013a02]⟩,⟨2,0x39ddd98274d69b05ddc0,0x1020110101100,[.raw 2 0x1fd775f 15 0x1370235013202310125030b013802]⟩,⟨2,0x7ceb13cf34c20c267808,0x20110101100,[.raw 2 0x3fd775f 8 0x135020138020c04]⟩,⟨2,0x1cf1c12a044b5397b3bf0,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201390133013006]⟩,⟨2,0x975f115f49f968cbebac,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330131012e020c08]⟩,⟨2,0x7a977766068b45991b4c,0x120110101100,[.raw 2 0x37d775f 12 0x135020b0401380132013106]⟩,⟨2,0x3fc1cee490e772640af0,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020c04013502]⟩,⟨2,0x199ae89745af7a2a76c4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x1b3fbb0c4aa4b744c3fc4,0x121001010011,[.raw 2 0x377ddf5 15 0x1380201370235013202310125030b]⟩,⟨2,0x1124b76789fd15a9ae08e,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xcd5ad2056e8bb8a8230a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0xfbc885388099817eec2c,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩,⟨2,0x13babfe114269c344f9c,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1320131012d06013302]⟩,⟨2,0x2b2cd33ff819e45ff320,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330132013106012d02]⟩,⟨2,0x11bcae8f0b5b34f250ad0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x2c5699940270ab10ee024,0x1001010101112,[.raw 2 0x1f77757 12 0x1330131012e020c08012f02]⟩,⟨2,0x1284ade175a109da2dc00,0x10110201110,[.raw 2 0x3dd7f57 10 0x1350201040134020b04]⟩,⟨2,0x144ecf7c98907cd7cae24,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16280.length) := [(0xe735efdb27af25dda5d8,14,46),(0x622363235f1efe2b6f6f4,14,49),(0x51444fb5e8a6a74a516f0,14,56),(0x10ca243264ca0c5668268,16,24),(0x501d6c0ed13108cb98698,16,47),(0x41a856233d81d58172168,16,49),(0x38f169f02aef58b0d5870,17,54),(0x851d3ded2b25efd6908,17,57),(0x3af3f641d7ba2f5a37de8,18,49),(0x7bbbe70376b98d5860e40,19,44),(0x659a12ce4aa184c67b7a6,21,49),(0x82c9e7242016a50e151c,22,44),(0xb55b14be315616b5e3cb0,22,57),(0x3c4b135d0840e707e0f04,23,55),(0x1c5420b5cd2c5f39e46c8,24,25),(0x632ffab98b8f51614848,24,34),(0x99e5bc10b70b8a459b148,24,35),(0x317c5258991b982f074,24,39),(0x3d00ee62f3d811fc6b404,24,51),(0x4302a0023bb19bf48d814,24,56),(0x4571125d4c421e645a3c,24,57),(0x3baeadb405b649bed86c0,24,58),(0x17c24559525a40aa36d38,25,26),(0x197aba162e19271f66ffc,25,46),(0xa0ae77cf643d591fea88e,25,49),(0x234f6ce357ef62b46ddc8,25,54),(0x348a0feaf05c96f692750,25,55),(0xbccf5d0e84db5fc9268,26,57),(0x95fb9927a7f83213fd60,29,29),(0x537f470379fad10b9306c,29,50),(0x46546761f4d79ae380940,29,57),(0xa4a3f9a34847c6d722f60,29,58),(0x10863c8bd0b9523a21348,31,35),(0x13f50825459a0fb123d1c,31,55),(0x9a4828771638cbda3f440,31,56),(0xa524451ecd323712633b4,32,49),(0x22cabb1bb803f59b782d8,32,54),(0x6fdd40ad482b154c76470,32,57),(0x5fce924c07c4d243650,33,39),(0xcdd999b170b1825fbd0,35,38),(0x443bd6b767bf4eab80154,35,45),(0x7dcdf93c32eae151928c,38,54),(0xb8badccf48798415e198,38,57),(0x70c449e58ba123041514,38,58),(0xe6032814cc8a2bdd67c,39,39),(0x1aeca81c697e69da63aa4,39,44),(0x97779494f42c4ccaf47c,39,46),(0x16af56094d8b85d2a1bf1,39,49),(0x6480fdd6777fb528d354,39,54),(0x44e28651f5fba1e5c440,39,56),(0x9390990280b2081f192d,40,49),(0x34730ba0a14665c78e4,40,53),(0xc6b06edcb1f9cfc5cef8,40,54),(0x35331490c6041f8fb14,40,55),(0x866618d705c948a52fc8,42,54),(0x463da384df1c1a3f0528e,44,46),(0x4f8e7beefa6e96ce8c548,45,46),(0x47bc34d192daf9ec53c6,46,46),(0x9e0028ade67958dd65e7c,47,47),(0x52d7dd79a4245e6bcb37c,47,53),(0x13b81591f30f23857a067a,48,57),(0xe49b2ca6e5bc447f6a6b2,50,50),(0x3c59b7ff753c3d6743e7e,50,54),(0xc04295fd8b0d18fedd4fa,52,54),(0x11cf7856022f51f32eec0,52,57),(0x12c85b4238c571f8e3e67c,53,53),(0x2601d90624a4085f390de6,55,55),(0xc329624408b311ee5c554,55,57)]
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
theorem conclusion : AffineWireTree.Solves t16280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16280

namespace W113Vega13.C00.N16281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1133c0d70ed38192c8f0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x712abe2537b5152840c,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x7536e0d225ae1cb43f8,0x1001010101102,[.raw 2 0x1f7775f 14 0x13801360130020b08012f020104]⟩,⟨2,0x19713b5c47395b2d17e,0x1001010101112,[.raw 2 0x1f77757 14 0x13701330131012e012b0a012f02]⟩,⟨2,0x2a2f1a03cafdd0d9147,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013801330130020108]⟩,⟨2,0x1ae4a89b7a71dc9d33,0x110201010011,[.raw 2 0x35fddf5 12 0x12f02010401380133013006]⟩,⟨2,0x5f9e73c4376dfc224a2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x3402d3e1e46542f58c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13002013302]⟩,⟨2,0x10ca8d3c410495c4570,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x1c684258721f8e8cc6e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201330131012c06]⟩,⟨2,0x21604c2dffc7110c7b4,0x1101001210011,[.raw 2 0x177ddf5 10 0x134020b020106013502]⟩,⟨2,0x16b483f87537cf7ddf2,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201330132013106]⟩,⟨2,0x32c9f9108a60427b2d1,0x111201010001,[.raw 2 0x357ddfd 12 0x1330130012f060138020104]⟩,⟨2,0x7a43777d36955f06df,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16281.length) := [(0xe9a522a9d00f518055c,1,17),(0x58639566a7fd8969ae6,1,39),(0x8967f3d33d6c3acac50,11,17),(0x3a7c35fd661619569670,11,24),(0x233cff3f57f314b8cdd0,11,26),(0xed4858e6b545db5c23c,11,31),(0xe7c24e8d240c2fc0d6,11,38),(0x2dea92ee15b20961d536,11,45),(0x6d7d6a47f3d3ae0e33b0,11,55),(0xb3b2fbd648d8b4fe81c,13,35),(0x4290432daee1fc00e,13,39),(0x2199be35febddd6fde4,13,45),(0xb0b033d94584804668c,13,54),(0x6af8232330f07c608f0,14,35),(0x8964d0f66a52aa047dc,14,45),(0x13655a5d9084cc97100,15,45),(0x1ed9abf11ddb6244f52,15,46),(0x3f47cdfc78e2447239e,16,46),(0x9de21f8c1d24a3588ac,17,46),(0x13365096ad4768f6eac2,17,49),(0x31cdba322ef8fac8754,17,51),(0xa9956d0f41a6d04e7ea,17,54),(0xbae5d8226877953ac4e,17,56),(0x34beb54ba838d8c7dbe,18,44),(0x1e0dbd675164bd39698,18,49),(0x5dd4b60bf7d48396aca,19,44),(0x167c8723bdad9aac330,19,46),(0xfe0f36b3d725898506,20,46),(0x28259e50d3afd81b6d2,21,49),(0x1f30fc1ae0845abe2582,21,54),(0x19f3497afadf18df7a0,22,54),(0x1721e90b53d9697ca9d4,23,35),(0x1e868b5e8b40ddaded4,23,49),(0xcd4dcdfa541b0a593b4,24,25),(0x7ea346124dc3ba1509a,24,56),(0x2133c4b307077bda4ca0,25,35),(0x5b1e3306943303add4,25,39),(0x1cd5074bfe7e80f8df26,25,49),(0x1e8873ab3336ce01286,25,50),(0xc17d4ebe513b945f146,26,46),(0xf6e7b31ea2f4f801e1e,26,49),(0x11f7822ab9191f6fce6,26,55),(0x18384a1abe8dc6690358,26,56),(0x555fee2d36bdf88e2e8,27,35),(0xd447d375fce5329d4c0,29,29),(0x19439aaf22a28c3f771a,29,44),(0x9ca18455ed190a20214,29,46),(0x23792c1d5724cea22008,29,54),(0xe9df28bf83edca33cfa,30,49),(0xc427d258dc93ee7e100,31,35),(0x50107ea691548a79018,31,55),(0xf6d288c6ff7ca31f2e,32,39),(0xdacd828ac32ac56db96,32,46),(0xe2c61e96b76c76faa34,32,49),(0x6eb11d76f3069207e82,33,49),(0x3d6ba22529d7e299d96,33,54),(0x17807c124db81feefd4,35,38),(0xfb211ce6dfaeb2024c,35,39),(0xb3c2454aa1c4b6c4cc,35,40),(0x66e3b434a3fbe85cba,38,45),(0x12b4727f55381c91250,38,54),(0x492d42fdb9bae7ec703,38,56),(0x17784608966928881,39,39),(0x97091b19fedae9fc92,39,44),(0x18c7c738d35bd0bf9cf,39,45),(0x31715815f547877e84f,39,48),(0x17993c546dddeb6848e,39,49),(0x23ab41cb93456569dfb,39,50),(0x24daebd74e1fefea04,40,45),(0x26faf34e3a374ef71a2,40,49),(0x571de795cc6c2b1e63,42,46),(0x179620f303381d27d39,45,45),(0x36d3daf5a7574119b34,50,50),(0x4ea5bfbe5ba8726e9da1,51,51),(0x16f55388ad67cc9ace22,51,55),(0x1f56515bf8a80c2be867,53,53),(0x163173d51928a75dfb5f,55,55),(0x16c21dc3d0c31a9ee54,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16281

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16281 : AffineWireTree.Solves t16281 goal := N16281.conclusion
theorem solve16280 : AffineWireTree.Solves t16280 goal := N16280.conclusion
theorem solve16279 : AffineWireTree.Solves t16279 goal := N16279.conclusion
theorem solve16278 : AffineWireTree.Solves t16278 goal := AffineWireTree.combine t16278 l16278 goal solve16279 solve16280
theorem solve16277 : AffineWireTree.Solves t16277 goal := N16277.conclusion
theorem solve16276 : AffineWireTree.Solves t16276 goal := N16276.conclusion
theorem solve16275 : AffineWireTree.Solves t16275 goal := AffineWireTree.combine t16275 l16275 goal solve16276 solve16277
theorem solve16274 : AffineWireTree.Solves t16274 goal := AffineWireTree.combine t16274 l16274 goal solve16275 solve16278
theorem solve16273 : AffineWireTree.Solves t16273 goal := AffineWireTree.combine t16273 l16273 goal solve16274 solve16281
theorem solve16272 : AffineWireTree.Solves t16272 goal := N16272.conclusion
theorem solve16271 : AffineWireTree.Solves t16271 goal := N16271.conclusion
theorem solve16270 : AffineWireTree.Solves t16270 goal := N16270.conclusion
theorem solve16269 : AffineWireTree.Solves t16269 goal := AffineWireTree.combine t16269 l16269 goal solve16270 solve16271
theorem solve16268 : AffineWireTree.Solves t16268 goal := AffineWireTree.combine t16268 l16268 goal solve16269 solve16272
theorem solve16267 : AffineWireTree.Solves t16267 goal := AffineWireTree.combine t16267 l16267 goal solve16268 solve16273
theorem solve16266 : AffineWireTree.Solves t16266 goal := N16266.conclusion
theorem solve16265 : AffineWireTree.Solves t16265 goal := N16265.conclusion
theorem solve16264 : AffineWireTree.Solves t16264 goal := AffineWireTree.combine t16264 l16264 goal solve16265 solve16266
theorem solve16263 : AffineWireTree.Solves t16263 goal := N16263.conclusion
theorem solve16262 : AffineWireTree.Solves t16262 goal := N16262.conclusion
theorem solve16261 : AffineWireTree.Solves t16261 goal := AffineWireTree.combine t16261 l16261 goal solve16262 solve16263
theorem solve16260 : AffineWireTree.Solves t16260 goal := AffineWireTree.combine t16260 l16260 goal solve16261 solve16264
theorem solve16259 : AffineWireTree.Solves t16259 goal := N16259.conclusion
theorem solve16258 : AffineWireTree.Solves t16258 goal := N16258.conclusion
theorem solve16257 : AffineWireTree.Solves t16257 goal := N16257.conclusion
theorem solve16256 : AffineWireTree.Solves t16256 goal := AffineWireTree.combine t16256 l16256 goal solve16257 solve16258
theorem solve16255 : AffineWireTree.Solves t16255 goal := AffineWireTree.combine t16255 l16255 goal solve16256 solve16259
theorem solve16254 : AffineWireTree.Solves t16254 goal := N16254.conclusion
theorem solve16253 : AffineWireTree.Solves t16253 goal := AffineWireTree.combine t16253 l16253 goal solve16254 solve16255
theorem solve16252 : AffineWireTree.Solves t16252 goal := AffineWireTree.combine t16252 l16252 goal solve16253 solve16260
theorem solve16251 : AffineWireTree.Solves t16251 goal := N16251.conclusion
theorem solve16250 : AffineWireTree.Solves t16250 goal := N16250.conclusion
theorem solve16249 : AffineWireTree.Solves t16249 goal := AffineWireTree.combine t16249 l16249 goal solve16250 solve16251
theorem solve16248 : AffineWireTree.Solves t16248 goal := N16248.conclusion
theorem solve16247 : AffineWireTree.Solves t16247 goal := N16247.conclusion
theorem solve16246 : AffineWireTree.Solves t16246 goal := AffineWireTree.combine t16246 l16246 goal solve16247 solve16248
theorem solve16245 : AffineWireTree.Solves t16245 goal := AffineWireTree.combine t16245 l16245 goal solve16246 solve16249
theorem solve16244 : AffineWireTree.Solves t16244 goal := N16244.conclusion
theorem solve16243 : AffineWireTree.Solves t16243 goal := AffineWireTree.combine t16243 l16243 goal solve16244 solve16245
theorem solve16242 : AffineWireTree.Solves t16242 goal := AffineWireTree.combine t16242 l16242 goal solve16243 solve16252
theorem solve16241 : AffineWireTree.Solves t16241 goal := AffineWireTree.combine t16241 l16241 goal solve16242 solve16267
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
    have v16241 : Valid t16241 x := by
      refine push_valid 38 t16153 ⟨negLinear l16153, true⟩ x v16153 ?_
      change 0 < evalLinear (negLinear l16153) x
      rw [evalLinear_neg, e16153]
      exact neg_pos.mpr (hneg 6739 (by decide))
    exact solve16241 x (fun j => hw.nonneg _) (weights_mass w hw) v16241
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
