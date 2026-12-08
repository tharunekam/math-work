import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
def t16282 := AffineClosure.negative t15750 l15750
def l16282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t17056 := AffineClosure.negative t16282 l16282
def l17056 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17057 := AffineClosure.positive t17056 l17056
def l17057 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17089 := AffineClosure.negative t17057 l17057
def l17089 : Linear 13 := ![-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1,1]
def t17090 := AffineClosure.positive t17089 l17089
def l17090 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17091 := AffineClosure.positive t17090 l17090
def l17091 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t17092 := AffineClosure.positive t17091 l17091
def l17092 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t17093 := AffineClosure.positive t17092 l17092
def t17094 := AffineClosure.negative t17092 l17092
def l17094 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t17095 := AffineClosure.positive t17094 l17094
def l17095 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t17096 := AffineClosure.positive t17095 l17095
def t17097 := AffineClosure.negative t17095 l17095
def l17097 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17098 := AffineClosure.positive t17097 l17097
def l17098 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17099 := AffineClosure.positive t17098 l17098
def t17100 := AffineClosure.negative t17098 l17098
def t17101 := AffineClosure.negative t17097 l17097
def t17102 := AffineClosure.negative t17094 l17094
def t17103 := AffineClosure.negative t17091 l17091
def l17103 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t17104 := AffineClosure.positive t17103 l17103
def t17105 := AffineClosure.negative t17103 l17103
def l17105 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17106 := AffineClosure.positive t17105 l17105
def l17106 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17107 := AffineClosure.positive t17106 l17106
def t17108 := AffineClosure.negative t17106 l17106
def l17108 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17109 := AffineClosure.positive t17108 l17108
def t17110 := AffineClosure.negative t17108 l17108
def l17110 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17111 := AffineClosure.positive t17110 l17110
def l17111 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t17112 := AffineClosure.positive t17111 l17111
def l17112 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17113 := AffineClosure.positive t17112 l17112
def l17113 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t17114 := AffineClosure.positive t17113 l17113
def t17115 := AffineClosure.negative t17113 l17113
def t17116 := AffineClosure.negative t17112 l17112
def t17117 := AffineClosure.negative t17111 l17111
def t17118 := AffineClosure.negative t17110 l17110
def l17118 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17119 := AffineClosure.positive t17118 l17118
def t17120 := AffineClosure.negative t17118 l17118
def l17120 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17121 := AffineClosure.positive t17120 l17120
def t17122 := AffineClosure.negative t17120 l17120
def t17123 := AffineClosure.negative t17105 l17105
def t17124 := AffineClosure.negative t17090 l17090
def l17124 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17125 := AffineClosure.positive t17124 l17124
def l17125 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17126 := AffineClosure.positive t17125 l17125
def t17127 := AffineClosure.negative t17125 l17125
def t17128 := AffineClosure.negative t17124 l17124
def l17128 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17129 := AffineClosure.positive t17128 l17128
def t17130 := AffineClosure.negative t17128 l17128
end W113Vega13.C00

namespace W113Vega13.C00.N17093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x292d60b5fd91c6,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02233628350f340f32282e052b01270a24061f081d121814143c03731b]⟩,⟨2,0x6d3387b99c4d16,0x110101010002,[.raw 2 0x35dddff 23 0x12f0201360135013401320230022e0223060302000413]⟩,⟨2,0xc4503a7a5deb8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2fb4c1811d2a04,0x1001210101110,[.raw 2 0x1f77757 31 0x233628350f340f32282e052b01270a24061f081d121814143c03731b012f02]⟩,⟨2,0x3f91163d11deb4,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x26a46ea5750050,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3ab074d3480a2c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f57f2ff3b883c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17093.length) := [(0x81d46df7cd6700,3,12),(0x126330d7a449d28,3,32),(0x45c54754ebf964,3,47),(0x24aa0aa52dcce24,3,51),(0x3f34f513a39bad0,3,55),(0xab6bf9aa469b44,12,53),(0x8d343fdeb6ba04,13,53),(0x30624f2d8fbaec,14,35),(0xa53b70a9542fb8,14,36),(0xa46e933f1664a4,16,56),(0x102f4c5bbdeb574,17,35),(0x5374297b708930,17,36),(0x50a7fdb2149ff8,18,55),(0x6f52658ba62e00,20,43),(0x1184b04f799416,20,53),(0x4891e6c1c3710c,20,56),(0x25442e75246d44,24,25),(0x2b29e27c062d0c,24,30),(0x1428288d556aea4,24,36),(0x583f94f0610004,24,43),(0x5ab3f4f9eb1f2a,24,46),(0x3a40bf308dfc6,24,49),(0xc75977c6682482,24,53),(0xec0c0c095b5a46,24,55),(0x26e5dc97ff9d82,24,56),(0x828cb11a0bf600,26,54),(0x5ef7a6ced81f3c,26,56),(0x4d8b2da8a65fb4,27,56),(0x602a5e85e278,29,29),(0x47cbb4efc370c8,29,36),(0xa93141b1d19aa2,29,43),(0x6e9b914141190,29,47),(0x250554422c6e18,29,49),(0xd31d1d57b7bb4,29,53),(0x11cbf022b914268,29,55),(0x1b31f36b3e0cc8,29,56),(0x17e0dc69722872,30,47),(0x16df306d969f54,30,52),(0xc640cc6c67526a,31,47),(0xc90b286996e86,31,55),(0xe7f81066f7bbea,33,53),(0x5cc5f0fd5ca0d8,33,54),(0x405536a85f9a50,33,56),(0x44270c0b4ccafc,34,43),(0x4a6df37d6f8175c,35,35),(0x59a21e258a3d94,35,44),(0x53c49576ec30ec4,35,46),(0x3508be1042329b2,35,48),(0x7c4eb0950afa7a6,35,50),(0x14abc01aa032e84,36,48),(0x13777f8060dcdbc,36,49),(0x4b9eaa1d746c,38,56),(0x9b6e4aa5923a2,39,53),(0x285a2d77037a0,39,56),(0x26d604ba0995ac3,43,43),(0x1cbea47ba53ac0,43,47),(0x73a3d0d199b0dd,43,48),(0x176b20ad866faf,43,49),(0x663454b7a2c456,43,51),(0x121d5952a84251c,43,55),(0x44616c1c2651c8,45,45),(0x12e15e580c3cb48,45,54),(0x24ca9cd240d681e,46,48),(0x335c19cf6c2b838,46,51),(0x106f65aa6aaf7b8,46,55),(0x13cf46f2d4230aa,47,47),(0x334068dd5bfe311,48,53),(0x18c33de3cddc972,48,54),(0x25726f074b3fb61,48,55),(0x21df312b370c104,48,56),(0x61dad27b18c0ce,49,49),(0x66088586076be0,49,51),(0xc28afef458cbae,49,52),(0x9d59c3f2bbd976,51,52),(0x237205621c4f2c7,51,53),(0x16f022a25e0b2f0,51,54),(0x14d1089ea3f31e4,51,56),(0x6505fb71772694,52,53),(0x210edd2a76be3e,52,55),(0x4f39de7a5c281c,53,54),(0x1cd6905e18f961a,53,55),(0x67ce0ccd6c3cf6,54,54),(0x2895f8c0920964b,54,55),(0x164675121dadbc3,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17093

namespace W113Vega13.C00.N17096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x896ee5184650bd91cd53ee0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6b125c9819059f47d7f9a84,0x110101010002,[.raw 2 0x35dddff 19 0x12f0201390136013401320130012e0223020f]⟩,⟨2,0x6ae3e9459d9c72af1f339c6,0x110201010001,[.raw 2 0x35fddfd 36 0x12f02323a0182390f3701c33601a5351e3401a02e09275a240e1e621822175c1404ba1b]⟩,⟨2,0x225525adb4eef8cee5d392,0x110201011001,[.raw 2 0x35fdd7d 40 0x12f02030404f1357d3304d82e04d82b0129132703c2240a1f018c1d321903b8180a1428100ac61b]⟩,⟨2,0x3afefcedd9a02d581783b0a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x693727542e8c6cf2d9e37c,0x1001010101112,[.raw 2 0x1f77757 19 0x1390136013401320130012e0223020f012f02]⟩,⟨2,0x3d18b31a909bae57fd09216,0x1001010100112,[.raw 2 0x1f777d7 17 0x13801320130012e0206020b012f020304]⟩,⟨2,0x77b2207480486be45691d8,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x9a034ae37ddd7fa1421e7a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x4049fd8e1d0b70200112c2,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x685c870796a542c34c79e8c,0x201001010011,[.raw 2 0x3f7ddf5 23 0x13a0205370f3205300a2f052b04200216021402101413]⟩,⟨2,0xa980ea3b2c17bf1377b9ec,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x2468329903e4c82d60cd196,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xc3831edb05f642a6e8e7e4,0x110200001111,[.raw 2 0x35fff55 21 0x1390205370a31052c142b14240220021906181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17096.length) := [(0x10c51543b37ef9cd30a9be2,3,39),(0x16c2bc4db38af264682bea0,3,40),(0x483cd0089adb6eb5e2e25f0,13,31),(0x78074fd7edf7dfd74e13fc8,13,43),(0x6b15ae84733c7c34d9d8106,13,46),(0xe53d8d0751745b5e91e748c,13,50),(0x266920901067b26beefc80e,14,45),(0x101447cfd5c3121f7fa9d0a,14,55),(0x6ca858958c1381e517c064,15,46),(0xa785dc8b8da264cb14d7398,15,50),(0x12ec6f5b3deb79cef8c9464,16,31),(0x46d89490d95d5117c6fa550,16,43),(0x16b6584644de4e796d68434,17,55),(0x53a209d496a9284117c0604,17,56),(0x1977856a365303ff11eb3cbe,17,58),(0x24eca706238f18bd1db698c,18,32),(0x93a152b0131c4bd07797cac,18,35),(0x78bbed6cf1ce497e5a50c96,18,54),(0x3201ca0b9e89b14dae1e83c,20,52),(0x1041eb5e407c4467d0bd9140,22,35),(0x10c0546189537078acc38f0e,22,45),(0x1bc38b15055e1df1ca3a68,22,46),(0x244d43b96f1c4b29a84b64c,22,50),(0x22f47ce8c170dd6df2a7c28,22,55),(0x37a8654fe9952a2932c0dc0,23,51),(0x8a4f31d52bc0841ebb28e1c,23,55),(0x7296e9c1773a5d13270134e,23,56),(0x1b7b2c32b551c8fc4dad6b4,24,24),(0x367c017b726346fda9ce410,24,25),(0x1d84d1351644cdf3df13604,24,29),(0xf090ce89de067e1060a63a,24,39),(0x22e3ef151e40683123cd7fa,24,55),(0x201a55db601028d0be6788e,24,56),(0x50a1f3c8056e279a00754c0,25,46),(0x132c1ebd8b06d1eff876e7e4,25,48),(0x32401e5609d7827fc90e16c,25,57),(0xb79d412023a18cc82b0360,26,46),(0xd42b0d8b1055052a5b38486,26,50),(0x4757e922b6d1b7f6a56244e,26,55),(0xc426dd05afed753dc11bd0c,26,58),(0x302adffe7c6285b279295ec,29,31),(0xc3f3e98795e3e20b65bfa90,29,58),(0xae7fd5c54dd5c2604b235e,30,46),(0x12ca8890c90046464ba9cbc,30,52),(0x107a71e4395c12fae5764ee,30,57),(0x354d23fc67b44d524d5ea00,31,33),(0x70cb90b3952561eb601ec24,31,51),(0x3ad5e43f35839456420dfb0,31,56),(0x92e10281a1d9c50b2c3b6a4,32,32),(0x22b4394e37e6fbfb74cd4658,32,46),(0x1c630c31165c6c42becdd0c4,32,50),(0xf62908857e5115fba213fd4,32,52),(0x571f7eb8b3af56717a8626a,32,53),(0x12d3ada8359785d8ec34478,33,36),(0x32f9accf2473ab4bc4ded0e,33,50),(0x3a7148616d3f7e41fa78ec6,33,57),(0x4faa271f4c9cb0994b74ecc,36,38),(0x28105e2e2151ca5d01fee16,36,40),(0x17f1874f3ee06b201275e94,36,41),(0x14edd55db09c0ebd3bf306e,36,42),(0x1170930611e8e1c88372f61,38,43),(0xb27f4ba68a96e635f6a1e4,38,46),(0x22009ac71c2c22f5e582675,38,58),(0xd0281440fae331ff90d1b,39,39),(0x350162e56f3f79a7a7570,39,43),(0x8585b83b26322a6447325,39,51),(0x34db7859b6297d328547d5,39,52),(0x1c8c47c498afe163faf0614,40,47),(0x20726c852617859f334b27,40,54),(0x1a7da88338c47d924f5355f,41,43),(0x173c52696357299ed5efba,41,46),(0x10b5690253be8dede5900,41,47),(0x15e37c574d736f16046d7d8,41,58),(0xb719620d1cd5be70cd4f84c,46,46),(0x2574678117b740116396090,47,47),(0x3380c5094f79a554530bfbe7,48,50),(0x44a669b4ee09095194ed23e,50,51),(0xe5b51479434f5f4c07e1320,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17096

namespace W113Vega13.C00.N17099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,85105,0x1001010101112,[.raw 2 0x1f77757 19 0x1390136013401320130012e0223020f012f02]⟩,⟨2,30932,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,96849,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x22057,0x2100100111100,[.raw 2 0x37df55f 12 0x13c0135012f020308012b02]⟩,⟨2,54809,0x110101010002,[.raw 2 0x35dddff 19 0x12f0201390136013401320130012e0223020f]⟩,⟨2,0x1a461,0x110201010001,[.raw 2 0x35fddfd 33 0x12f025f390a37019b366e3514341931732e06273c24061e3e1810173a1402fc1b]⟩,⟨2,76376,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x28f5d,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c020139012c012b06]⟩,⟨2,29744,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x206f4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,78591,0x1001000210011,[.raw 2 0x1f7fdf5 21 0x13802053a053705320531052e0a2b0620041f0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17099.length) := [(3401,0,0),(8572,0,1),(8139,0,2),(8305,0,3),(7059,0,4),(7343,0,5),(8480,0,6),(7869,0,7),(7684,0,8),(8353,0,9),(7634,0,10),(7911,0,11),(8342,0,12),(4308,1,1),(8521,1,2),(8277,1,3),(8295,1,4),(6620,1,5),(8126,1,6),(7225,1,7),(6361,1,8),(7161,1,9),(6864,1,10),(8283,1,11),(8898,1,12),(97769,1,50),(4651,2,2),(7562,2,3),(8486,2,4),(7357,2,5),(7891,2,6),(6620,2,7),(6244,2,8),(6732,2,9),(6251,2,10),(8624,2,11),(8707,2,12),(4291,3,3),(7902,3,4),(6961,3,5),(8239,3,6),(7914,3,7),(7138,3,8),(8086,3,9),(7709,3,10),(7200,3,11),(0x20d8db,3,12),(0x48cbe9,3,35),(0x13dbff,3,45),(0x2e8093,3,47),(0x19fd89,3,51),(0x13fe29,3,54),(0x45c01,3,57),(0x3f3c9a,3,60),(3547,4,4),(7744,4,5),(8055,4,6),(7592,4,7),(7467,4,8),(7580,4,9),(7531,4,10),(8422,4,11),(8333,4,12),(5076,5,5),(7179,5,6),(7795,5,7),(8423,5,8),(8020,5,9),(8204,5,10),(5912,5,11),(6205,5,12),(3967,6,6),(7653,6,7),(6922,6,8),(7513,6,9),(7484,6,10),(7603,6,11),(8312,6,12),(4185,7,7),(8522,7,8),(8364,7,9),(8597,7,10),(6972,7,11),(7137,7,12),(4712,8,8),(8101,8,9),(9029,8,10),(7373,8,11),(6328,8,12),(3988,9,9),(8633,9,10),(6800,9,11),(7291,9,12),(4463,10,10),(6615,10,11),(6606,10,12),(0x179cb4,10,43),(5147,11,11),(8597,11,12),(4558,12,12),(15734,14,35),(0x1afe0,14,53),(0x267b8,17,35),(0x1f3f9,17,55),(84853,18,35),(0x44aef,18,55),(0xb9855,24,55),(0x68b98,25,43),(91217,29,43),(0x33841,29,53),(0x30a4a,29,55),(0x29c05,30,50),(0x58880,32,49),(0x1c7a5,33,55),(0x9b6f0,35,46),(0x38c0b,35,48),(0x14e59a,35,50),(0x15feff,35,57),(0x15186e,35,60),(0x18460f,36,48),(0x2d6b92,36,52),(0x191c9d,36,57),(0x12c211,36,60),(161,39,39),(17498,39,50),(18553,39,52),(18335,39,58),(1941,39,60),(70416,43,43),(0x11b9ee,43,45),(0x51d64,43,46),(0x56b8c,43,47),(0x2e5cd,43,48),(0x184cb3,43,60),(0x60564,45,53),(57030,45,57),(0x29be2,46,48),(0x98f84,46,51),(0x6068e,46,55),(0x81456,46,58),(0xa25ec,46,60),(0x776ee,47,47),(40852,47,53),(0x72799,47,55),(0x1b3cc,48,53),(0xbf46b,48,55),(0x11089e,49,56),(77211,49,58),(0xfb4b9,50,51),(0x6fef2,50,57),(69148,51,53),(99692,52,55),(0x51137,52,56),(0x109081,53,57),(0xa7018,53,59),(0x141392,53,60),(26752,54,54),(0x58a80,54,55),(0x89f52,54,56),(0x91ce9,54,57),(0x20af4,55,56),(0x39791,55,59),(0x1d840,55,60),(0x602aa,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(138,![10,33,38,8,14,-38,13,-23,-40,-21,-37,38,40]),(1257,![40,-17,-7,8,-8,10,-21,7,-16,-36,18,7,9]),(0x2976f,![0,0,3,0,-1,-1,-1,4,-1,0,-1,0,-2]),(31521,![4,1,-2,-2,3,-1,-1,-1,-1,2,-2,0,-3]),(926,![3,7,16,8,3,32,8,-8,-26,1,-10,-40,2]),(337,![17,16,-24,40,-8,-33,20,22,-8,23,18,-23,18])]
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
theorem conclusion : AffineWireTree.Solves t17099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17099

namespace W113Vega13.C00.N17100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x10e62b5181d99f54d4a4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x119129c236b3ff6cf480,0x110101010002,[.raw 2 0x35dddff 19 0x12f0201390136013401320130012e0223020f]⟩,⟨2,0x16119f1694cb9d4f120,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xa33bb3961fc252213f6,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02283c5a3928380187365a355a2e0727121e581812172614021302e819]⟩,⟨2,0x7e77424801f9df66764,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xaef161ab36ccdf3cab0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x39f6d833262eeba72e8,0x1001210110100,[.raw 2 0x1f775df 28 0x323519334b304b2f322e192c0229032614195a1801e115013c020304]⟩,⟨2,0xb7ccdd74a425f62278a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9d5c5b75327407ce2d4,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xf60c7edd8debe53f20,0x210101000011,[.raw 2 0x3dddff5 8 0x13c020137020204]⟩,⟨2,0x9e65b13a8a7d1dd05f6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1bb26c21cf216c26a26,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0xaccb6cff7b9577edc2,0x101201010011,[.raw 2 0x377ddf5 10 0x13b0139013106013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17100.length) := [(0x69271f8d0f42dc6430,3,15),(0x1f58d183cbee43a9dba,13,54),(0xb8a8d7371b27e62bb4e,14,45),(0xdd71441027543d9ac98,14,55),(0x144e79a867b773ed6f22,14,59),(0x9e6b8a54071711b0352,15,60),(0x15953d9fc9398624174a,17,53),(0x23f108125b7a0a918a98,18,35),(0x157182e55c8d06aeebe0,18,55),(0x4fb5e543d88ff855912,18,59),(0x19c2145a926f0869664,20,55),(0xed1370a434786adcc44,22,35),(0x2ff356aa41025f917b4a,22,45),(0x1507add1843a3593cabc,22,55),(0x53a0e82521588623f8,22,59),(0x163acc5be4002a420702,22,60),(0x10adaf3914bd8f480870,23,55),(0x81be4013218f5f41b88,24,24),(0x1a2085f9ed459f003d6,24,38),(0x7f1919cf48d8b3b3f8,24,39),(0x54721c295cefb88a1d56,24,43),(0x116fd428ff61a9c62b58,24,49),(0x2de68226d23cf95d677a,24,55),(0xd50a3a7a1f7d82ec122,25,43),(0xc27e65628597c25eaae,25,48),(0x3c4f2cddaa02521aace,25,56),(0x2cfc04f0d0ba919c8638,26,35),(0x206f4a016e65fd2b2698,26,55),(0x99080298eb428ae1038,26,60),(0x2ee9c87704966d772f8,27,55),(0x25a2baf637fecc089a2c,29,59),(0x3a47ad1a80783a68d8f6,29,60),(0x6883fde2af2f49d6796,30,58),(0xa38b710f3008fef9808,31,32),(0x1304b26a5abd301d18e4,31,35),(0x91f3f0a12c97c5e92cc,31,47),(0xdb523f7f2f3e5901c4e,31,58),(0xcbc6f2911bd83a6dae8,32,32),(0xdec786995a112875012,32,44),(0x22dd2e7b72d2fae69bde,32,46),(0x15c865bc9e9a79b55092,32,50),(0x433545605479f35e021a,32,52),(0x30d990b302fae956e69c,32,57),(0x11281ea9e39644240d78,33,53),(0x35ac97d9d21ce4aaf844,33,54),(0x1e580f123bb14ca20ab4,33,55),(0x29282a23eb8032a653e6,33,60),(0x998eed200a179ffae0,35,39),(0x3d1013f21a78fae666e,35,42),(0x200f19ed8cb8c16c48fe,35,46),(0x137703a2e286ed16e9f,38,46),(0x2de929ffab87df42588,38,55),(0x619671a944005ef6422,38,60),(0x1bc44ec62c2db793345,39,43),(0xa802d94bbf134b61dd,39,46),(0x3707ba5c7126ecaa6de,39,51),(0x3600876279c39f80b68,39,55),(0x5278f7ccd888c283b9,39,59),(0x1107e58a9eb4d72e7e9,40,47),(0x16ef31c1254110f296c,40,55),(0x202704157e0e7076806,40,59),(0x464b555ba55702c53aa,40,60),(0x46c6138c05abc20ad70d,43,43),(0x23d5170d23cd0ea34f2d,43,58),(0x1b96030a24f7b3409a00,45,45),(0x128629c8ece1bf652c55,45,48),(0xacba11c4c2b58648e8b,46,46),(0x4237c7d31f0681c3f1d9,46,51),(0x3d6ca1dca263dc75511,46,53),(0x11454e753058e322e373,46,58),(0x53a98f3973a5285dbcc,47,47),(0xb052ec753e52e65c8145,48,50),(0x3c6e97fd3aa822bd2640,50,51),(0x9b3a180a8ce1ba12c48,51,53),(0x233f7e5d9e252212bcd0,52,56),(0x26a67c178bc9643521cb,53,54),(0x17b6fa88daf4141682ff,54,55),(0x9eca92153d3f442b21,54,56),(0x12c0664927dc94e0c5f2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17100

namespace W113Vega13.C00.N17101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32c5a,0x110201010001,[.raw 2 0x35fddfd 33 0x12f025f390a37019b366e3514341931732e06273c24061e3e1810173a1402fc1b]⟩,⟨2,85887,0x120100111100,[.raw 2 0x37df55f 8 0x13b020404012b02]⟩,⟨2,84117,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,96385,0x1001010101112,[.raw 2 0x1f77757 19 0x1390136013401320130012e0223020f012f02]⟩,⟨2,17329,0x1001210101110,[.raw 2 0x1f77757 33 0x5f390a37019b366e3514341931732e06273c24061e3e1810173a1402fc1b012f02]⟩,⟨2,0x23c48,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,6817,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2f47d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x19630,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013b02]⟩,⟨2,28749,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013b02]⟩,⟨2,28606,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17101.length) := [(7803,0,0),(13688,0,1),(13838,0,2),(13757,0,3),(14372,0,4),(13735,0,5),(13213,0,6),(14820,0,7),(14173,0,8),(13504,0,9),(14398,0,10),(14122,0,11),(13709,0,12),(7058,1,1),(14029,1,2),(14452,1,3),(14395,1,4),(14378,1,5),(15219,1,6),(13519,1,7),(14372,1,8),(14331,1,9),(13996,1,10),(14088,1,11),(13622,1,12),(0xa80ce,1,17),(0x95fda,1,24),(0xbd498,1,50),(6930,2,2),(14562,2,3),(14705,2,4),(14850,2,5),(14552,2,6),(12796,2,7),(13736,2,8),(14039,2,9),(13839,2,10),(14305,2,11),(14550,2,12),(6778,3,3),(13747,3,4),(14712,3,5),(13555,3,6),(14372,3,7),(13524,3,8),(14605,3,9),(13770,3,10),(13758,3,11),(14710,3,12),(0x6044d,3,24),(0x12f8a4,3,44),(0x12f49a,3,53),(0x1d9070,3,56),(0x3ad6d9,3,59),(7288,4,4),(14113,4,5),(14280,4,6),(13865,4,7),(13441,4,8),(13890,4,9),(13881,4,10),(14441,4,11),(13921,4,12),(6780,5,5),(14109,5,6),(14376,5,7),(13674,5,8),(13555,5,9),(14330,5,10),(14880,5,11),(14818,5,12),(7371,6,6),(12854,6,7),(13762,6,8),(14867,6,9),(13797,6,10),(14671,6,11),(14481,6,12),(7046,7,7),(14775,7,8),(14204,7,9),(14485,7,10),(13751,7,11),(14978,7,12),(7466,8,8),(14823,8,9),(14398,8,10),(13767,8,11),(13946,8,12),(7178,9,9),(14429,9,10),(14348,9,11),(14069,9,12),(7061,10,10),(13658,10,11),(13908,10,12),(6867,11,11),(13446,11,12),(6939,12,12),(0x59d5d,14,55),(0x23cf4,15,54),(0x40e11,17,36),(99336,18,55),(49851,24,30),(0x65cff,24,35),(0xc3535,24,36),(0x30cac,24,43),(0x1b4ba,24,45),(0x284cf,24,46),(0x3ebca,24,53),(0x73c84,24,55),(0x47fd8,24,59),(0x1f303,29,43),(0x2cd08,29,54),(27153,31,43),(67674,32,54),(0x790f4,32,59),(0x5cca8,33,54),(0x19741e,35,46),(0x1a1822,35,50),(70886,35,52),(15029,36,47),(0x12ba1a,36,48),(0x1fc4f4,36,54),(0x80d8f,36,57),(0x277183,36,59),(0x11cdae,43,43),(0x4b3ab,43,47),(0x5bcd5,43,48),(0xd55ca,43,51),(33617,43,55),(0x12ee1d,43,57),(0x5a47d,44,56),(0x7ac1b,44,59),(0x6787c,45,46),(0x15065b,45,57),(0x31f32,46,48),(0xecde1,46,51),(0x386f7,46,55),(0xd3a54,46,58),(0x136fac,47,47),(0x272f3,47,49),(0xb07a0,47,53),(0x79f5d,47,54),(0xb8957,47,55),(0x3e809,47,56),(0xf86a1,48,53),(0x10001b,48,55),(0x23a01,49,51),(0x9f864,49,56),(0xbb89f,50,51),(0x4b126,50,56),(0x42bd1,51,52),(0xe708a,51,53),(14803,51,54),(0x57419,51,57),(0x56f6b,52,54),(0xcfe79,52,55),(0x37516,52,56),(16563,53,56),(0x4b258,53,59),(0xde7e5,54,55),(0xb981c,54,56),(0x13e11b,55,57),(0x2dfb1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(788,![28,-14,17,4,25,16,-17,-3,-40,-35,-10,8,3]),(734,![36,-21,-25,-4,-13,-10,-40,36,21,-7,15,-15,-1]),(2323,![7,-12,-37,3,10,27,-6,-40,8,10,-5,-10,12]),(238,![1,-23,2,7,3,27,27,17,3,0,-10,-30,-40]),(959,![34,14,-10,-34,22,-26,14,-21,9,0,2,15,-40]),(716,![1,15,10,-40,-9,18,-19,5,-17,24,-15,-17,1])]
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
theorem conclusion : AffineWireTree.Solves t17101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17101

namespace W113Vega13.C00.N17102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,46091,0x110101010002,[.raw 2 0x35dddff 23 0x12f0201360135013401320230022e0223060302000413]⟩,⟨2,0x3c811,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02233628350f340f32282e052b01270a24061f081d121814143c03731b]⟩,⟨2,0x20325,0x1001010100112,[.raw 2 0x1f777d7 17 0x13801320130012e0206020b012f020304]⟩,⟨2,0x21c17,0x1001010101112,[.raw 2 0x1f77757 23 0x1360135013401320230022e0223060302000413012f02]⟩,⟨2,11265,0x1001210101110,[.raw 2 0x1f77757 31 0x233628350f340f32282e052b01270a24061f081d121814143c03731b012f02]⟩,⟨2,0x1c812,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x21725,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,13832,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x265a7,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17102.length) := [(4544,0,0),(10376,0,1),(11566,0,2),(10907,0,3),(10006,0,4),(11804,0,5),(11050,0,6),(10078,0,7),(11342,0,8),(10489,0,9),(10896,0,10),(9992,0,11),(10825,0,12),(5898,1,1),(11247,1,2),(10210,1,3),(11383,1,4),(9843,1,5),(11226,1,6),(10713,1,7),(10089,1,8),(11016,1,9),(10156,1,10),(11974,1,11),(10378,1,12),(25804,1,24),(0xd2452,1,43),(4665,2,2),(9341,2,3),(12055,2,4),(9988,2,5),(10857,2,6),(10378,2,7),(11096,2,8),(11410,2,9),(9729,2,10),(11697,2,11),(9928,2,12),(4352,3,3),(11480,3,4),(10931,3,5),(10764,3,6),(9683,3,7),(11438,3,8),(10920,3,9),(10426,3,10),(11368,3,11),(10451,3,12),(0x338286,3,24),(0x1bc590,3,32),(0x26b492,3,35),(0x17fee3,3,36),(0x11525f,3,48),(0x3a9fd9,3,53),(0x241fa4,3,56),(0x30cc28,3,57),(5068,4,4),(10557,4,5),(10533,4,6),(11195,4,7),(10109,4,8),(10597,4,9),(10697,4,10),(10687,4,11),(11241,4,12),(5252,5,5),(10149,5,6),(11444,5,7),(11434,5,8),(10332,5,9),(11149,5,10),(9845,5,11),(10492,5,12),(4721,6,6),(11961,6,7),(10444,6,8),(11209,6,9),(10362,6,10),(11168,6,11),(10996,6,12),(4492,7,7),(10529,7,8),(10749,7,9),(10513,7,10),(11131,7,11),(10560,7,12),(4794,8,8),(10162,8,9),(11311,8,10),(10142,8,11),(11356,8,12),(5168,9,9),(10980,9,10),(10901,9,11),(10948,9,12),(0x122780,9,36),(34043,9,53),(0xcb51c,9,57),(5395,10,10),(10488,10,11),(10716,10,12),(5663,11,11),(10934,11,12),(4986,12,12),(74940,14,36),(14822,14,45),(0x5fece,14,55),(0x6ddcf,17,36),(48823,17,46),(58636,17,55),(0x1b1e3,18,55),(76047,24,30),(0x12cc00,24,35),(0x12a2cf,24,36),(0xb1cd6,24,53),(90743,24,55),(0x83e0e,24,57),(3349,29,46),(0x2fef5,29,57),(49411,31,47),(4658,31,51),(0x9c718,32,46),(0x58047,32,53),(4962,35,39),(0x1409ef,35,49),(0x2d5c86,35,50),(0x5df32,35,52),(0x35ff6,36,43),(0xda8c2,36,49),(0x763fa,36,54),(40829,43,43),(0x569cf,43,45),(0x4bb20,43,56),(0x58cd9,45,54),(0x1d3bee,46,48),(0xa1b05,46,51),(0x2b0b2,46,52),(0xc6c35,46,53),(0xcac14,46,55),(0x2ef05,46,56),(0xe624a,46,57),(86863,47,49),(0x9d54e,47,54),(0x1b444,47,57),(0x19fbcc,48,53),(0x22c23,48,54),(0x3c285,48,55),(0x1cf700,48,57),(0x63439,49,56),(0xf425f,50,51),(5110,50,55),(0x62e5c,50,56),(42177,50,57),(0xbbba7,51,53),(0xcce20,51,54),(0x13e7ff,52,55),(0x9832c,52,57),(0x30181,53,55),(0x2994c,53,57),(0x18a78,54,54),(0x4de47,54,55),(61754,54,56),(0xabf2e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4908,![1,2,4,0,4,-3,1,-1,-2,-1,-4,2,0]),(739,![14,-20,12,4,-5,35,11,-36,-40,-20,11,-10,11]),(1216,![40,3,-13,9,-4,-20,-22,18,-14,-10,7,-3,29]),(318,![24,-2,-40,-19,24,7,0,-26,6,13,-17,8,-9]),(1349,![30,16,8,2,28,17,-5,-39,-23,-2,-40,0,-11]),(635,![22,-40,-19,5,-11,33,-11,-16,6,-15,16,-32,6]),(1397,![40,-16,-14,-8,16,-21,-18,32,-5,2,3,12,-29]),(1369,![12,10,-35,17,8,-21,-10,-16,3,4,7,17,40]),(12,![8,1,-2,25,10,-17,40,-7,4,-14,11,-12,-15]),(5270,![6,9,14,40,-12,3,-16,18,-15,7,-3,-12,4])]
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
theorem conclusion : AffineWireTree.Solves t17102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17102

namespace W113Vega13.C00.N17104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x61149,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x20e40,0x110201010001,[.raw 2 0x35fddfd 29 0x12f0223380a36323505300f2e0127081f121802170216181408126e19]⟩,⟨2,0x2f00f,0x110101010002,[.raw 2 0x35dddff 29 0x12f0205370f360a3505340f321430192e1423021a041604123c033719]⟩,⟨2,0x1c2cf,0x1001010101112,[.raw 2 0x1f77757 29 0x5370f360a3505340f321430192e1423021a041604123c033719012f02]⟩,⟨2,87360,0x1001210101110,[.raw 2 0x1f77757 29 0x23380a36323505300f2e0127081f121802170216181408126e19012f02]⟩,⟨2,69713,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,2631,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17104.length) := [(9735,0,0),(18140,0,1),(19527,0,2),(19011,0,3),(18978,0,4),(18376,0,5),(18817,0,6),(17443,0,7),(17822,0,8),(18767,0,9),(17813,0,10),(19188,0,11),(19633,0,12),(9481,1,1),(18377,1,2),(18451,1,3),(18514,1,4),(18670,1,5),(18523,1,6),(19041,1,7),(19052,1,8),(18333,1,9),(19067,1,10),(18318,1,11),(17979,1,12),(10200,2,2),(19273,2,3),(19361,2,4),(18219,2,5),(18793,2,6),(17150,2,7),(17744,2,8),(18238,2,9),(18106,2,10),(18699,2,11),(18810,2,12),(9445,3,3),(18922,3,4),(18489,3,5),(18684,3,6),(18006,3,7),(18264,3,8),(18552,3,9),(18341,3,10),(18716,3,11),(18808,3,12),(0x15d7bd,3,32),(0x7f7cbe,3,35),(0x31aaa0,3,44),(0x2bdab1,3,45),(0x3e8df3,3,50),(0x5090a,3,53),(0x364467,3,56),(9430,4,4),(18478,4,5),(18707,4,6),(18043,4,7),(18202,4,8),(18565,4,9),(18357,4,10),(18724,4,11),(18869,4,12),(9370,5,5),(18559,5,6),(18983,5,7),(18877,5,8),(18640,5,9),(18801,5,10),(18507,5,11),(18416,5,12),(9321,6,6),(18410,6,7),(18427,6,8),(18666,6,9),(18454,6,10),(18681,6,11),(18798,6,12),(10104,7,7),(19697,7,8),(18578,7,9),(19558,7,10),(18113,7,11),(17608,7,12),(0x7292f,7,43),(0x5199b,7,48),(9670,8,8),(18594,8,9),(19243,8,10),(18209,8,11),(17914,8,12),(9446,9,9),(18414,9,10),(18911,9,11),(19044,9,12),(0x103b0d,9,53),(0x15d4a7,9,56),(9653,10,10),(18083,10,11),(17732,10,12),(0x1b7141,10,50),(9501,11,11),(19337,11,12),(0xe4ca0,11,24),(62942,11,35),(0x1619b3,11,47),(0x1606ef,11,53),(0x91911,11,56),(9916,12,12),(30601,12,56),(0x2a25b,13,34),(0xb52f1,13,43),(0x8790a,13,48),(0xa72e5,13,50),(0x8b1ed,13,53),(0x12b257,13,56),(0x91b22,14,34),(0x89dcb,14,35),(89717,16,43),(66183,17,35),(0x36284,17,49),(0x6e70c,17,53),(0x6a0b5,17,56),(0x2ee18,18,56),(0x347c0,24,34),(3982,24,40),(0x777ea,24,43),(0x42b8f,24,46),(82079,24,49),(0x53da3,24,53),(0x74867,24,56),(0x47514,29,45),(0x4e7f9,29,47),(51753,29,50),(0x1a2c4,29,56),(18901,32,45),(0x36f3d,32,46),(0x9603d,34,47),(0x185092,34,50),(0x11ac19,34,54),(97665,34,56),(0x1bf0e5,35,35),(0x3ae21b,35,46),(0x26b55f,35,47),(0x147fd0,35,48),(0xa9cc4,35,50),(0x792d7,35,53),(10336,38,46),(19957,38,53),(731,39,39),(17402,39,45),(12282,39,47),(1396,39,51),(0x48cb7,43,43),(0x158303,43,48),(0x5ba29,44,49),(0xdb22b,45,47),(0x6ec88,45,55),(0x1b07a,46,48),(0xe1428,46,51),(0xf9228,47,47),(0xb1ebb,47,48),(0x66197,47,49),(0x32db4e,48,50),(0x156cb1,48,53),(0x22eeeb,48,56),(0x1ed65,49,49),(0x31178,50,52),(0x94aa5,51,53),(0x5bad8,53,53),(0xefb77,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40464,![3,-2,3,1,1,-1,1,-4,-3,0,-3,1,3]),(345,![31,-15,32,14,15,-9,6,-40,-27,3,-25,15,28]),(70049,![1,-1,-4,-1,-1,1,0,1,0,2,-1,2,3]),(668,![7,-13,-40,-11,-12,5,1,8,1,23,-13,20,31]),(19,![14,-40,0,7,-15,23,15,17,-29,-9,17,-13,-9])]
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
theorem conclusion : AffineWireTree.Solves t17104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17104

namespace W113Vega13.C00.N17107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa84c31717b76506,0x110201010001,[.raw 2 0x35fddfd 32 0x12f02053a053732362d3519341e32322e0127061f0a1d12181c143c0301911b]⟩,⟨2,0xbb1d43052632f4a4,0x110101010002,[.raw 2 0x35dddff 29 0x12f0205370f360a3505340f321430192e1423021a041604123c033719]⟩,⟨2,0x9ddb6e284bacb2fa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x30dd9e360320cb58,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013a01340130022302030a]⟩,⟨2,0x719c7369b342a512,0x1001010100112,[.raw 2 0x1f777d7 27 0x53705360a350a321930142e14230419021804122d15012f020304]⟩,⟨2,0x6fe4d00ad2f12a3e,0x1001210101110,[.raw 2 0x1f77757 32 0x53a053732362d3519341e32322e0127061f0a1d12181c143c0301911b012f02]⟩,⟨2,0x6f41b9d0e642c2d0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd255d4ab11a4080e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x55dbc49e0c861e8,0x110210000111,[.raw 2 0x35f7fd5 8 0x13a020004013402]⟩,⟨2,0x10c976a5049df1a4,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x15a9e7bd399715ac,0x2110100100100,[.raw 2 0x35df7df 6 0x13802013602]⟩,⟨2,0x1d25aec23d2c780e,0x110210001110,[.raw 2 0x35f7f57 25 0x13a020304053805370a3405300a2f052e0419021804121413]⟩,⟨2,0x2ba0603eb62777aa,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17107.length) := [(0x90b33ba1f8e902090,2,35),(0x362d91caec838d8d0,3,15),(0x128aca436155cb050,3,32),(0x3581269ba373f266,3,38),(0x699aad43b4a98c,3,40),(0x6ad8f39b37e00f0c4,3,44),(0x795d4cb2de2cb7de6,3,50),(0x523d38bdfe5aa1d4,3,53),(0x5f8d49beee946d380,4,50),(0x44a847980e7f71d22,11,57),(0x13b818ca57c33de18,13,46),(0x8e2c8cb456debb04,13,53),(0xccaf54962d655498,14,54),(0x190ccd767179424ec,14,58),(0x12da7c290b6ed276,15,46),(0xcbb195e9a4855254,15,58),(0x10c88db8ec7f55f7e,17,53),(0x790794c1ae9ebb84,24,25),(0x3b9c1f1795b79a71c,24,35),(0x109739d5d3e3cf94,24,36),(0x11c53a96418ef6960,24,43),(0x1743deeddc73255cc,24,46),(0xeaecf6ebc900dc3a,24,47),(0x10642ec4e372d436,24,50),(0xc038a4b0f24cdde4,24,53),(0x31e8944e9a3398088,24,58),(0x4b29c6d96623138,25,47),(0xc8038d52ae2fea4a,25,58),(0x445d4b2e14735184,26,58),(0xd512eb21691ca666,27,58),(0x8a7aa48ce58c9cf6,29,43),(0x14d145c24a15a114c,31,58),(0x7c74e69662499848,32,35),(0x27eaf4249e59c512,32,46),(0x112ef2f14126cbbfc,33,35),(0x6ffcaeb10aaee4ea,33,45),(0x2483086ef1c36710,33,54),(0x5dd0883aecf99128,33,58),(0x2306e8b9c4edfc84,34,40),(0x6680d7712a5a18bf0,34,43),(0xcb2701493dfd6a04,34,47),(0x111cdfe1694fa7952,34,49),(0x2581978df1144f584,34,50),(0xa8bb00ba5c7c89c54,35,45),(0xa4b910a18b4b4225c,35,46),(0x9ea5c36cf3ad76cbc,35,48),(0x75d2e1f9e3851e59a,35,50),(0x4351846b1da9d8fe0,35,55),(0x94042c0fe42cacc8,36,47),(0x245513c68d1d6dbc,38,53),(0x1949862da94766ab,40,43),(0x536774cdc48f36d89,43,43),(0x3f88770df9683580,43,48),(0x124f6010cdc63f488,43,56),(0x1743ed849f1688aea,44,55),(0x14985b2386945376e,45,48),(0x79ada3cb735c69df,45,54),(0xc151c814b3833f3f,45,55),(0x17b475ebb050347aa,45,58),(0x1806c7514069c8c4,46,48),(0x16565e60c11162fa4,46,51),(0xe943d1a0172dc515,46,56),(0x3f9c93fb53890661a,47,47),(0x6c23c8df81ded93d0,48,50),(0x175f091ceaf51c878,48,53),(0x6cae7778597f1af43,48,54),(0x43d53b690dc65fcda,48,58),(0x27bfaf169031600cc,49,52),(0x1e1524f9f33d6f923,49,57),(0x29ea0c7a414e7ccc,50,57),(0x12a40541dbcd73e,52,52),(0x265dd8c3dad6c8150,53,53),(0x1aeceb1355627d7c7,53,54),(0x304dfc75bec322a6b,53,57),(0x38b415bf45ffad20d,54,54),(0x233f07051fe3eb561,54,57),(0x30ece1294b0a0a0,55,55),(0x42ffb0f764affb2bc,55,58),(0x106d7ebb10be9f417,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17107

namespace W113Vega13.C00.N17109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x21ed5098b37cdf88,0x110101010002,[.raw 2 0x35dddff 34 0x12f02373b373a6e366e35373201a52e0127201f141a161862160a1201aa0303b31b]⟩,⟨2,0xc26198a8d0cec70,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02233628350f340f32282e052b01270a24061f081d121814143c03731b]⟩,⟨2,0x46076ea3b86bfa0,0x1001010101112,[.raw 2 0x1f77757 34 0x373b373a6e366e35373201a52e0127201f141a161862160a1201aa0303b31b012f02]⟩,⟨2,0xe35ca3e7a673ef0,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩,⟨2,0x3005a1c53886df4,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13902013202]⟩,⟨2,0x532d771f101c818,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe7b8ee85a8cb988,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x636599dd3c0fe9c,0x1200110101100,[.raw 2 0x1fd775f 6 0x13202013902]⟩,⟨2,0xa32a92cafe4fdd0,0x1101001010002,[.raw 2 0x177ddff 12 0x13b02013702220207020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17109.length) := [(0x4be79f07b303aa88,3,24),(0x40064208df9c5138,3,25),(0xd88327b572f78090,3,32),(0x10a7fada85f27947c,3,45),(0x18713e4b60eacb954,3,51),(0x157523f035ba21320,4,59),(0x85bc18ce1f4a400,7,39),(0x14e1786462c2ec0,13,31),(0x15c0d6a4754373a0,13,36),(0x2db82ef88f94e610,13,46),(0x8e7deb55708f364,14,46),(0x5497a15a63bcd108,15,36),(0x168c08a70f20fdbc,15,50),(0xd74891d8d5216f0,16,43),(0x9f70dfc2daa8006,16,45),(0x4033841ae286fb88,18,35),(0x545a8bdc2b3e958,22,35),(0x3533288f1f7c2498,24,36),(0x7aa87744035a21c,24,44),(0x28764c5dd74e1f90,24,49),(0xde5c001beac09b8,24,53),(0x2f02cbe9fcaae18,24,54),(0xb9c730d2dfe0150,24,55),(0x2be3773427fbd24,24,59),(0x2cefaf52da9a6354,25,46),(0x2a3f2ec46d32964,25,49),(0xf4762f03771b20a,26,45),(0x13368d9cbced9538,26,46),(0x15351b9c16794c7c,26,59),(0x3be8ba1a2cc9c668,29,36),(0x174cc97325b2aaa0,29,43),(0x15409acf9e355b3e,29,45),(0x3376942d1b8efc0c,29,49),(0x1412c3a3c162300,30,57),(0xf0281defda954b0,31,35),(0x2d10b417040f1a9c,31,47),(0x2c2975f15fb815e8,32,35),(0x6e6536929a327f44,32,46),(0x12bc7b0fd56dfd38,32,49),(0xcd8809af537c42c,32,59),(0x21f4ccc7bcaa0c0,33,35),(0x32ca07b6503efa16,34,45),(0x3e6311bec61217bc,34,50),(0x81083861b997e320,35,50),(0x2113b73a1b1d6014,35,53),(0x9ec46f92348405dc,35,55),(0x2c539276a1687fc,36,38),(0x2079a83e768bfbcc,36,47),(0x35410842fea43c,38,46),(0x1eb5f8550be3901,39,47),(0x1a2be7423ff9f66,39,51),(0x71f45d71ace202,40,47),(0x5c9e9ad4a5b6bd6c,43,43),(0x3e97de4d527917c,44,46),(0x4cbd7c406934f42e,44,54),(0x225a585ab232fd43,45,46),(0x261bd131c340bd63,45,48),(0xaa747b661627319,45,53),(0x10e00ada882996f,45,54),(0x32a8a2b0ab1e5184,46,48),(0x107f26ab23fbb83a,46,51),(0x1ac1aaab3efcb47e,46,59),(0x61c1523ffece3755,47,47),(0x2599bdab7b904937,47,49),(0x40ba172c5f97b38,47,50),(0x1326e2fb33ed774f,47,53),(0x4c726b5421bbe357,47,55),(0x31218d5796a63aab,47,59),(0x3b05cfb8dd5ef85c,48,50),(0x7b5a480f57ba2be,49,49),(0x6b769094730a1e6c,49,51),(0x2c5d09a3abff9222,49,55),(0x1399803b0b8026f4,50,51),(0x6c6b070cb9cd9372,50,57),(0x3646e1315af6a8b2,51,53),(0x92dbedc80fc75e,51,54),(0x91595e0fb447214e,51,55),(0x253e5b0382cd544e,51,59),(0x1f157d812cc58870,54,54),(0x346f4874cf58618e,54,59),(0xd73123f36d30042,55,57),(0x1c4c349b41665138,57,59),(0x30e9a06ee2c2a54,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17109

namespace W113Vega13.C00.N17114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2a5d8117a9a8d15b2d91286,0x112011000011,[.raw 2 0x35f5ff5 19 0x13d020a3f0a38052e0220021d06181e030f0f]⟩,⟨2,0xa4a5b765455e893af06812,0x1001002010011,[.raw 2 0x1f7fdf5 23 0x13f020f3d053b1432052e0f2b0e20021f021802171e13]⟩,⟨2,0x444d0d78208d9b8ae3b69b0,0x2001001010011,[.raw 2 0x3f7ddf5 30 0x13f020a3d0a3b2d382d320a2b012801260a1f0a160610120f2803018c19]⟩,⟨2,0x38399c71d4d3e975ce90768,0x1001001010012,[.raw 2 0x1f7ddf7 25 0x13f02053d0a320f2f052e0a220220021f021804160a030f15]⟩,⟨2,0x12550285cbc094bc7e743b2,0x110101010002,[.raw 2 0x35dddff 24 0x12f02373f3732372e01270a1f141a20160a123c0301a013]⟩,⟨2,0x2e4f3a15473b400a4d60f94,0x110201010001,[.raw 2 0x35fddfd 32 0x12f020a3f053b2836283514341e322d2e0127081f0a1d12181a14320301871b]⟩,⟨2,0x128b34c744c69680712de6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13c02013b02]⟩,⟨2,0x1ec9fb1527ece8b78c5d444,0x1002100111100,[.raw 2 0x1fdf55f 19 0xa3f0a38052e0220021d06181e030f0f013d02]⟩,⟨2,0x82085bc35ee4889e9eb84,0x110201011001,[.raw 2 0x35fdd7d 32 0x12f020304193e053d193b0f375a35322e322b012902270a1d041b341801a519]⟩,⟨2,0x139489915dfe1223d7cf9c8,0x110101011002,[.raw 2 0x35ddd7f 25 0x12f0203041e3f0f381e320f302d2e012a0a1a061906166413]⟩,⟨2,0x527f2ae262286073e7b90,0x1001010101112,[.raw 2 0x1f77757 24 0x373f3732372e01270a1f141a20160a123c0301a013012f02]⟩,⟨2,0x96dc13d0fd6b19311e436e,0x110211001011,[.raw 2 0x35f5f75 21 0x13d02240203060a3f0a38052e0220021d06180f0d]⟩,⟨2,0x3586fb59ead9de121a29882,0x1001010100112,[.raw 2 0x1f777d7 25 0x1e3f0f381e320f302d2e012a0a1a061906166413012f020304]⟩,⟨2,0x992c7ea607a3673f0f8010,0x1001200110100,[.raw 2 0x1f7f5df 21 0xa3f0a38052e0220021d06180f0d013d0224020306]⟩,⟨2,0x19b5d898fdedbc2d67a0d84,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12283de2cc1118eb57f02fe,0x1000210101110,[.raw 2 0x1ff7757 12 0x13f013b013206012f020904]⟩,⟨2,0x31f21add1e79e1f585fe5c,0x110112101100,[.raw 2 0x35d775f 23 0xf3d053b1432052e0f2b0e20021f021802171e13013f02]⟩,⟨2,0x113414f9ad286cebb911c80,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xcb65c746ed88ab7b09586,0x1100210101100,[.raw 2 0x17f775f 23 0x132020a3f0a3b05390537052f052b041d021c04181413]⟩,⟨2,0x53fd940e47aa9c46e19260,0x10110201110,[.raw 2 0x3dd7f57 34 0x13b02193f193d01c83c7d3a4b384b3219317d2f642e0228032601c8230a1802ac1b]⟩,⟨2,0x2315efc7d60ff95f73c48a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x1ad289666e91252bf22604,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1dcc38411d3959be4e3b2cc,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xf55f93511276aaeac9e258,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x3247fc5104423e4bf7fefc,0x1011010001112,[.raw 2 0x1d77f57 23 0x130020304013f01320131022f012e0224022302030211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17114.length) := [(0xb911ee27682ae5e1dcf0b6,3,39),(0x4333bab8b10a6dd513f8ea8,3,40),(0x4e3e6782ca40fed72da200,13,14),(0x368439f037d105c3efd24fa,13,43),(0x2be4eacaf1d68442fe4f494,13,48),(0x63e757b1772b1bb1421602,13,50),(0x131da027a5e0929ed69ca46,13,61),(0x6931fc128e5389a1570dd28,14,35),(0x1b75b66ef456ce705d6cadc,15,22),(0x6e30bad1e00101c862ea6c6,15,46),(0x192b31225fe233cf97916f58,15,50),(0x809b1da3582551249b2d1c,15,55),(0x35281cf325dcde30bcd31cc,15,58),(0x12bbc7407137c485be5f60c,16,22),(0x7c70e36e7034770a989fdf0,16,48),(0x3ccfd2b37159a6082305698,17,53),(0xad730028bbc6628885cc826,17,63),(0x97cd22b7100999dc75c7530,21,46),(0x1de75adf43d7801d8ed13c,22,22),(0x2bc22dbbdd73275fba52bde,22,45),(0xc3aaeda081611c5aff23c2,22,50),(0x66757bd643976e8aed6a54,23,32),(0x16dc09236059125fb6e1460,24,24),(0x2fa2ef99e852b79ee00cebc,24,25),(0x171ddcd0cce4d39f1599e58,24,32),(0x40294cf881145f5dc05c94,24,40),(0x14e8dc86c3f035f60c2e160,24,49),(0x663cad13139e129bb88f4dc,24,52),(0x3dcf9d6743993eab3642bee,24,59),(0x285c39adfe9edc869789ac2,25,46),(0x43a8d0e24b8b03b997c7bee,26,45),(0x9c492f09e556bb36dabaea6,26,50),(0x686d92c305aedee3de47aa,26,56),(0x48625685424aa788464b63e,26,58),(0x48dabf065577069ed22bc,29,31),(0xc5c02501bf29133ef74cdfe,29,50),(0x56bb5ec2734854135b948c,31,33),(0x9a0022793e59c54c41f057a,31,51),(0x2ef6719d5ea25ee16124fe6,31,57),(0x7bbf10553d4e1fae2194262,32,44),(0xc89e68391cafddf2c0dc08,32,50),(0x8d677f32db50c16aecf604,33,50),(0x1553bbc96f25dcaeae6f6c8,33,55),(0xda8df15d28d62cd6dd3dd6,34,38),(0x32f25d41a5b60b85160b6e,34,40),(0x77d06cb84ae038ef378772,34,42),(0xec9cb724be9338451ce648,35,42),(0x1aad4955f8c3000ecc102f,38,46),(0x4b93006323c54d85a183b8,38,59),(0x73aa85c9b80c285344e42a,38,63),(0xb646f1807b34fde4a5c6f6,39,49),(0xb96ae94258a2a007206765,39,53),(0xcba9a3528e59de832855c9,39,59),(0x5995afc90c212dd88f6922,39,61),(0x183a5f91f8b693ef6392ae0,40,47),(0x2877dfded3be4be5e39962,40,48),(0x1ce02915292c017865b83df,40,57),(0xd6efb90e9936836af19fd3,40,59),(0x66a55b41f64748fe755e3e,41,46),(0x12e852b3c21468a414450de,41,47),(0x16bebc27cfa54724d46fa0,41,48),(0x3713e6ab0c02c6e17502b,41,50),(0x69cfab3f45a4fe235b46e3,41,61),(0xadef913be9122cedd4de03,41,63),(0x80b3ea765b3fb36f82ec21,42,63),(0x75056b3c825fb5915158d80,55,59),(0x229145bb5d9da42e639236b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17114

namespace W113Vega13.C00.N17115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4a594,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13c02013f02]⟩,⟨2,54912,0x110101011002,[.raw 2 0x35ddd7f 24 0x12f0203041e3a1e351e323c303c2e012a0a1a0c19019111]⟩,⟨2,0x2555d,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02233628350f340f32282e052b01270a24061f081d121814143c03731b]⟩,⟨2,61974,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053c053a0536053505320a2e021f021806160a031915]⟩,⟨2,55507,0x110201011001,[.raw 2 0x35fdd7d 32 0x12f020304193e053d193b0f375a35322e322b012902270a1d041b341801a519]⟩,⟨2,7490,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13e02013f02]⟩,⟨2,65175,0x1001010101112,[.raw 2 0x1f77757 25 0x53c053a0536053505320a2e021f021806160a031915012f02]⟩,⟨2,59353,0x1001010100112,[.raw 2 0x1f777d7 24 0x1e3a1e351e323c303c2e012a0a1a0c19019111012f020304]⟩,⟨2,0x29a36,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,67582,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17115.length) := [(5759,0,0),(11556,0,1),(11725,0,2),(11542,0,3),(11629,0,4),(11579,0,5),(11546,0,6),(11577,0,7),(11484,0,8),(11516,0,9),(11468,0,10),(11608,0,11),(11508,0,12),(5596,1,1),(11411,1,2),(11534,1,3),(11621,1,4),(11589,1,5),(11608,1,6),(11375,1,7),(11916,1,8),(11220,1,9),(11722,1,10),(11534,1,11),(11484,1,12),(5824,2,2),(11558,2,3),(11652,2,4),(11533,2,5),(11453,2,6),(11578,2,7),(11454,2,8),(11409,2,9),(11527,2,10),(11647,2,11),(11499,2,12),(5772,3,3),(11544,3,4),(11543,3,5),(11555,3,6),(11547,3,7),(11560,3,8),(11552,3,9),(11569,3,10),(11561,3,11),(11530,3,12),(0xc689f,3,32),(57224,3,38),(0x50669,3,45),(0xcdf50,3,54),(0x83514,3,55),(0x1f49d7,3,60),(5773,4,4),(11545,4,5),(11491,4,6),(11634,4,7),(11350,4,8),(11621,4,9),(11473,4,10),(11599,4,11),(11607,4,12),(0x309f6,4,58),(0x5d257,4,61),(5759,5,5),(11541,5,6),(11547,5,7),(11523,5,8),(11552,5,9),(11545,5,10),(11551,5,11),(11528,5,12),(5787,6,6),(11543,6,7),(11552,6,8),(11656,6,9),(11578,6,10),(11498,6,11),(11594,6,12),(5759,7,7),(11632,7,8),(11373,7,9),(11579,7,10),(11587,7,11),(11487,7,12),(5667,8,8),(11961,8,9),(11476,8,10),(11470,8,11),(11673,8,12),(5629,9,9),(11724,9,10),(11492,9,11),(11490,9,12),(0x1a7c51,9,62),(5751,10,10),(11508,10,11),(11568,10,12),(5803,11,11),(11500,11,12),(5746,12,12),(62005,13,46),(0x693bf,14,53),(5280,14,54),(0x45995,24,35),(0x8111f,24,47),(0xb1bcf,24,53),(0x65c07,24,54),(13565,24,60),(0x7dd7d,24,62),(0x21cdd,26,50),(48122,26,61),(0x9798e,29,60),(0x23ef5,31,47),(0x7564f,32,46),(0x4b4c7,34,43),(0xa318a,34,45),(0x8aafd,34,50),(0x6ef07,34,55),(0x4d5d3,34,58),(0x1cc46b,35,46),(29138,35,48),(0x290f1a,35,50),(0x13d56f,35,55),(0x90078,35,58),(8103,35,61),(803,36,38),(49561,38,46),(3514,38,53),(2675,39,53),(0x27622,43,53),(0xbca0e,43,60),(0xe6768,44,47),(0x2e68f,45,45),(0x23352,45,46),(0x86eee,45,47),(0x619d2,45,48),(0x81c07,45,61),(0x3d874,46,60),(58100,46,62),(0x11e773,47,47),(0xa5815,47,50),(0xea775,47,54),(0xf6a13,47,61),(27760,47,62),(17369,48,50),(0x4c178,48,54),(0x5f0a8,48,60),(0x224120,48,62),(63150,49,49),(49032,49,51),(0x540fc,49,52),(0x157c8e,50,54),(0x230fc5,50,57),(0x152a5d,50,59),(0x44bd3,50,62),(0x18de3,51,55),(0x57a83,51,61),(0x244a1,53,55),(0x140b7e,53,60),(96484,54,60),(0x9b69d,55,57),(0x101be6,55,59),(0x1cb00,56,62),(0x2c5216,57,58),(0x16739d,57,61),(0x1a7ee6,58,62),(0x22ed0a,59,61),(51768,60,60),(0x1d6d02,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(754,![24,-12,40,0,22,0,-17,16,-31,-25,-14,23,-11]),(1251,![40,-18,-28,0,-26,1,-33,11,-9,-8,24,4,39]),(181,![0,39,4,0,-13,-3,-5,16,-38,40,-16,-2,12])]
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
theorem conclusion : AffineWireTree.Solves t17115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17115

namespace W113Vega13.C00.N17116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12de8b1bbb948374,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13c02013e020704]⟩,⟨2,0x80c45b1d59e96ba,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02233628350f340f32282e052b01270a24061f081d121814143c03731b]⟩,⟨2,0x1deccc01b3757c00,0x110101010002,[.raw 2 0x35dddff 25 0x12f02053c053a0536053505320a2e021f021806160a031915]⟩,⟨2,0xbda8384eeb57d4e,0x110101011002,[.raw 2 0x35ddd7f 24 0x12f0203041e3a1e351e323c303c2e012a0a1a0c19019111]⟩,⟨2,0x12f1a2c57b7aee70,0x1001010101112,[.raw 2 0x1f77757 25 0x53c053a0536053505320a2e021f021806160a031915012f02]⟩,⟨2,0x18af1bb6239d2372,0x120100111100,[.raw 2 0x37df55f 8 0x13e020404012b02]⟩,⟨2,0xd74bfce50e9c43a,0x1201011010011,[.raw 2 0x1f75df5 8 0x13c020704013e02]⟩,⟨2,0x83a84e17c82d224,0x1001210101110,[.raw 2 0x1f77757 31 0x233628350f340f32282e052b01270a24061f081d121814143c03731b012f02]⟩,⟨2,0x11c2bb2b675764a4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xbacc1d97a481086,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x2a582dd77cc48c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17116.length) := [(0x1719fca1c7127f78,3,13),(0x327d2141d2f9114c,3,15),(0xf53327a05bd16e,3,38),(0x2f85ed96b506745a,13,46),(0x1017d7bedab59918,13,54),(0x4a9355c6f24f0be,13,60),(0x3d198d60d1bbb8de,14,53),(0xbe67d8b9510cf58,14,54),(0x50fe7fc93d3d1e6,15,46),(0x44c597f11f76548c,15,50),(0x3530d42fd396d6a,15,62),(0x63be5681f1865c4,16,62),(0x273334a95f3c6b20,20,60),(0x310d27ce0ceef12,20,61),(0x17b11da026ea6cf6,22,60),(0x3639b91357c11a18,24,25),(0x6c9c6a71c062bc4,24,35),(0x19e1a7c2ee32e8a4,24,36),(0x133546e0c7c9dea2,24,46),(0x339805d20c4a2068,24,53),(0x1ba12e002779c78e,24,61),(0x3b4c2ce54ebbcc6c,25,60),(0x8179522804a16f52,25,62),(0x13dea8b7c4a0b4f2,26,50),(0x2f2ae452acc4cb8c,26,54),(0x90060e33a8424de,27,54),(0x2f0304e01f86c5aa,28,54),(0x140cb089e80fbe3a,29,43),(0x1dee52872ba68d2e,29,49),(0x10130d1ec506cd4,29,60),(0x74506e73cc15da6,29,61),(0x735467b0dc5b92a,30,62),(0x41d4b063ff3cd30c,32,46),(0x4c2c8371a62a6f8e,32,54),(0xe162ca8e4c64fb38,32,62),(0x4810859159f96,33,45),(0x3ba137fbd97ac94,33,50),(0x1da4ada1452d0234,33,60),(0x66ae7b319a75e584,34,47),(0x4110777279c2d904,35,44),(0x1bb73830356d65d82,35,46),(0x7fd6d911f523eda8,35,55),(0xc6b645d229f45646,35,58),(0x2979e81f7b37584,36,61),(0x256a1e5a931603f,38,46),(0x14567cdd0382b00,38,53),(0x5fddfa73ff8f7be,38,54),(0x6f6c023b9477f8,39,55),(0x17b97147a9ef32a,40,54),(0x2a052541f516f9e,41,54),(0x9cd2f03a3d9d3c4e,43,43),(0x9f3f5ced02e3e8d,43,53),(0x6df63fc07131942d,43,61),(0x6725b2158e7137b5,44,54),(0x4a059914419eaf37,45,45),(0x50f3eca67886c090,45,46),(0x525a01a35b66adc1,45,54),(0xe0d6d75cb44a6488,47,47),(0x7dfd70da2869f1e2,47,49),(0x264616ca7ac2cbc2,47,50),(0xdf24287ba014053,48,48),(0x668d893c7651a87b,48,50),(0x5595b2ae1fde413d,48,61),(0x3eb72b0f5cf5212f,49,49),(0x786d9a56c8312c58,49,51),(0x19f28079a4c2e7eb,49,52),(0xee36b97b00c4112,49,55),(0x170add002bbffbdd,49,59),(0x139b1f345c335781e,50,57),(0xaf231419e609d396,50,59),(0xa33addaba10c9e1,50,62),(0x47354b2fffe398e1,51,55),(0x8e2672bb1eb374e,51,61),(0x7d4c23d7fb7cef5,53,55),(0x1561f32b31a8c5b1,53,58),(0x18bcaaf4eb207d66,55,57),(0x831684d451f326ab,55,59),(0x19ef781e5def770a,55,61),(0x5636c41ab60bf28,57,60),(0x51738e438a267ed5,59,61),(0x7e0f890cb0e81e3e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17116

namespace W113Vega13.C00.N17117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1c8387bdfccbb3ad6aa8b78,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13d0201390132012b06]⟩,⟨2,0xebb7bd44efebe7bdb39244,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13d020139020704]⟩,⟨2,0x70e3cab694c93ae6451be6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13d02012d020904]⟩,⟨2,0x10c7a7c9b00fe635d88f3d6,0x1001010101112,[.raw 2 0x1f77757 28 0x323d373c053737363c326e2e0127081f36160a12460301dc17012f02]⟩,⟨2,0x65a02cc550326f7cec752a,0x1001010100112,[.raw 2 0x1f777d7 24 0x1e3a1e351e323c303c2e012a0a1a0c19019111012f020304]⟩,⟨2,0x125b9c6ba3ae2ae7a03d642,0x110101010002,[.raw 2 0x35dddff 28 0x12f02323d373c053737363c326e2e0127081f36160a12460301dc17]⟩,⟨2,0xb14a09c4239bbf4c764c30,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02233628350f340f32282e052b01270a24061f081d121814143c03731b]⟩,⟨2,0x434ff303d350522963f7e2,0x1001210100110,[.raw 2 0x1f777d7 32 0x1e3b73350533372e552b02271424121d0a1b0c1940180a0701c819012f020304]⟩,⟨2,0x85d8ac934535b96e633156,0x110201011001,[.raw 2 0x35fdd7d 32 0x12f0203041e3b73350533372e552b02271424121d0a1b0c1940180a0701c819]⟩,⟨2,0x10dad9c367459f7fe301610,0x1101001010021,[.raw 2 0x177ddfd 6 0x13c02013b02]⟩,⟨2,0x2aa9244ba73422f16bd3a4,0x2111011000011,[.raw 2 0x3575ff5 10 0x1390132012b06013d02]⟩,⟨2,0x18b75ef161d9c29295f80a,0x1101001210001,[.raw 2 0x177ddfd 19 0x13c013a013201310130012f0223020f013b02]⟩,⟨2,0xed01d0631cc1f68b2eb4a,0x1200110101100,[.raw 2 0x1fd775f 6 0x13202013902]⟩,⟨2,0x17b37c79163fa01d1e422c,0x10110101120,[.raw 2 0x3dd775f 6 0x13b02013c02]⟩,⟨2,0xb9cd54c19adf90291c2d52,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩,⟨2,0x122d1ff1ed433fcd6c4c5a6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x2fd36dc295db34e5f39c8,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013d0131012b06]⟩,⟨2,0x53e315027c3922ef5d3132,0x10110201110,[.raw 2 0x3dd7f57 19 0x13b02013c013a013201310130012f0223020f]⟩,⟨2,0x722ece03d07763c539c2e,0x2110100100100,[.raw 2 0x35df7df 6 0x13802013602]⟩,⟨2,0x59d24240e49397ff02384e,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17117.length) := [(0x1dfe4210eb9fae9862a7ab4,3,15),(0x28b82ca740fe540770e4524,3,32),(0x19fee0eb58e4327c704b13a,3,38),(0x813ed5a6cf16827464935e,3,41),(0x20958730432994879d8fcd0,9,59),(0x409c467c1f496d342d0c22,13,43),(0xd20e7331661031103829340,14,35),(0x33d42422d623eeb2fcb19e,14,45),(0x22fc7cb5107075798cd0960,15,46),(0x38d7c8139b0552b33c2b0a6,15,50),(0x5fa09ed8b1aea8cfe3cdd64,18,35),(0x1459e7fc8e085af07d8bb9e,21,46),(0x31390dbc362e534b05eda8,22,35),(0xa5f4b559d7e1db579868b4,24,25),(0x2d8565677e5813b3f47422c,24,36),(0x16e340edd8adcbe209ae69e,24,43),(0x328ec350e5b229b93f2cfee,24,49),(0x1603711d6a2c5642aa246a4,24,53),(0xe14ae2d51f2aa9449e881c,25,46),(0x15feee32be3bcad9db48698,25,57),(0x3734c6ef872df4c76c3eda,25,58),(0x5dbb5094b8b1acd625680e,25,60),(0x1d99baf02cf3d9221dcbf0c,26,35),(0x4d9e2838f1269c5c5d4c116,29,47),(0x1ef517b0298d1b23b3aa094,29,49),(0x1edbdb51cc151edcfe031bc,30,46),(0x39581818fec848f29bac7c8,31,45),(0x5281add3187497ed1f8f9e,31,47),(0x71e3b6d77d4f091dbd610,32,39),(0x7b5ceb3a703130f305aaaa,32,50),(0x210771bde7e0612b9dfcdf6,32,53),(0x12de10220ae68136ed553c,32,55),(0xaa1e225539907ab9f6d7d4,35,40),(0x73e1ca5993fcc4b68ddfa08,35,50),(0x383357c1ab350b6f0e9f144,35,58),(0x676f8b8ef65663a802261a0,35,60),(0x9cdedb1b53ceadeb2ada77,38,43),(0x1b017067e682494627a933,38,46),(0x376182ad0727fc9056d18f,38,53),(0x789c4a7f47000aeb651e,39,39),(0x1326f2872f9fbb714f5e7a,39,46),(0x8a51abd0536ce1cf95343,39,51),(0x32982cac365eb37ac03eea,39,55),(0x6f48f14edbf9a6dc529ee1,39,59),(0x6b451dc6b29ae9b91ecf14,40,47),(0x7d7258a6336f864cf3cd7,40,54),(0x2c1fb3f220a31a535cebb1,40,59),(0xd8548151f5daa246b1ddc,41,46),(0x27e4029f3ffaccb23d07a13,43,46),(0x798dfae4426346c0752e631,43,48),(0xf81b0dbf8743e6168896777,43,57),(0x8073d96c34329394451,43,59),(0x33a55d23b6dd27653f76b7e,45,46),(0x6e97902b5a975fb69d2659,45,50),(0x1f0878f57459cc43ae1ba77,45,53),(0x137344eaa122482f0bb2f1a,46,59),(0x4f15041fc59bdb12daf657f,47,47),(0x3d366309ff122807c8f39f5,47,54),(0x723f7da713538e04694c39f,48,50),(0x4c67a099db86b374d657a1d,48,53),(0x40e6d39c617a6a31be37cd0,48,59),(0x4ed1736cc01baf04327016d,49,49),(0xabbe06c50ab66115f2781d,49,52),(0x3521eb5f84f658f4abd852,49,54),(0x2610ffeadf5040aa99c2c74,49,55),(0xaae3d49ad787ea63a0592f8,50,57),(0x6320845431abd22b33416fd,50,61),(0x4c49a7522621f8c0e963d01,51,53),(0x3958405b5319bc6c375fc27,53,57),(0x5590bb7caa54bf70252414a,54,60),(0x4f522dd8def90682ff19beb,58,59),(0x304a06611643b14865f44df,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17117

namespace W113Vega13.C00.N17119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x31a8176b906af16ca3cc3a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13d0201390132012b06]⟩,⟨2,0x1d0fadfebd7678bb41fd064,0x1000200111100,[.raw 2 0x1fff55f 23 0x13d02053c0a320531052e0a2b021f061d020d0a030f13]⟩,⟨2,0x2727b0fe4fd89103cee4254,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13d02053c0a390531052e052d021f0218060e0a031413]⟩,⟨2,0x2e3a246446819c6325fdfae,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13d020139020704]⟩,⟨2,0xd5cf83c308ee9c95bebca0,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0139013206012b02]⟩,⟨2,0x20f613a14876938304c175e,0x111011000211,[.raw 2 0x3575ff5 23 0x53c0a390531052e052d021f0218060e0a031413013d02]⟩,⟨2,0x16a8c0a86c380dfd5263dae,0x1001010101112,[.raw 2 0x1f77757 29 0xa3a14360f350f320a301e2e021f021a0c160212021128034619012f02]⟩,⟨2,0x2222b7b573776cf4f78f2be,0x1001010100112,[.raw 2 0x1f777d7 24 0x1e3a1e351e323c303c2e012a0a1a0c19019111012f020304]⟩,⟨2,0xf594950e5f3b18015309b2,0x1121001010011,[.raw 2 0x177ddf5 10 0x1390138013606013c02]⟩,⟨2,0x2ec1be7ec66752b1947b5a2,0x10110201100,[.raw 2 0x3dd7f5f 35 0x13c02053a019639019635052d012701be231221141a3a1944120a11080e1e0d02d91b]⟩,⟨2,0x1d83850aa3cc3d15a727ae0,0x20110101100,[.raw 2 0x3fd775f 10 0x13c0201390138013606]⟩,⟨2,0x1b9b70a16f1e0103e94feda,0x110201011001,[.raw 2 0x35fdd7d 35 0x12f0203040a3c1e3b0187350533372e5f2b0227041f161d0a1b101948180a0701dc1b]⟩,⟨2,0x2f90fad5a635d33e8385f28,0x110101010002,[.raw 2 0x35dddff 29 0x12f020a3a14360f350f320a301e2e021f021a0c160212021128034619]⟩,⟨2,0x5a393c4154e7efde60a628,0x1101001210011,[.raw 2 0x177ddf5 35 0x53a019639019635052d012701be231221141a3a1944120a11080e1e0d02d91b013c02]⟩,⟨2,0x17dba9544ea7caaf943bde0,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x568ca603d51a05a96a64f2,0x121001010011,[.raw 2 0x377ddf5 32 0x13902783d01823c2338233201822b012801260a1f0a160a100e0f140301fa19]⟩,⟨2,0x39eda2a7e8c9c549c01d6a,0x111001020011,[.raw 2 0x357dff5 8 0x13902013d020704]⟩,⟨2,0x219da08a4e3c369d3dd2c2,0x1000210101110,[.raw 2 0x1ff7757 12 0x13c0136013506012f020904]⟩,⟨2,0x1f9f1ae66810e7b4c77c958,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩,⟨2,0x1fcbef0187abd1e78a97ac,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d0131012b06012d020304]⟩,⟨2,0x29f4659642ee2592816dca,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13a02013c01390135020708]⟩,⟨2,0x2ef16c7574fd66617b68e96,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1cd5acf5227747e29aa056,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013d0131012b06]⟩,⟨2,0x1e5094466e574828a4d46,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xc05442b8d14991ce0282a4,0x110110200110,[.raw 2 0x35d7fd7 12 0x13c01390135020708013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17119.length) := [(0x39a2558c9742b3b5e451668,3,38),(0xeba9ad38c599fdfa8d2f66,3,39),(0x1890c422e94c2a9b30bf09a,3,40),(0xf88b32f38160736d89a4d4,3,41),(0xf9990a41ee0d1f208274c6,13,43),(0x101e3d83aab4f90ccf85b7f8,14,35),(0x280d05b226563474a2f5d66,14,43),(0x40d59e715585d0ae41c93da,14,45),(0x4af12fd8f00b2b8df33b5aa,14,53),(0x1b68baa4469f0a0a3b774bc,15,50),(0x728cb64220ff16ecbff8388,15,53),(0x762e585c5654a8dba59ad66,17,53),(0x1d02a10be2844aef6cf116,17,61),(0x10b510143f7704fe8132cc4,18,35),(0x4c2abc1813002a9752eb24,18,57),(0x3ac97bd198fc3762b78ec64,22,45),(0x18f237711085a7c1b4ce1a0,22,50),(0xd3b399166d0b2dd8215ee6c,23,57),(0x10558fd88672e6173ab28f8,24,25),(0xf262fbbadcb01dd8e351090,24,35),(0x502e7a58c09632b023b514a,25,46),(0x6e0f9887bf8dbd3ca8bb660,25,58),(0x5f5d09ea13796aefff16e6c,26,35),(0xb3a5c7d0367482bf6a929b6,26,50),(0xec4ca53ba6738b1f2c46cc,26,53),(0x9ba643a40a1781e81431b4,28,54),(0x332be6ba167de1aee4d5ce4,29,29),(0x50195d7ecbe036aad6d3bf4,30,46),(0x565bb74f1e2e666fd4aef6,30,55),(0x15c5f7c435e4ea9480f60d8,31,31),(0x290872ce7a8e3adcbc82f74,31,45),(0xc3d16821ca0491fa08ce16c,31,57),(0x2f132894745b10d5c9c6178,32,46),(0xafa632583ddbc6723914cbe,32,50),(0x3c38c4c3d8585e04b400b82,32,53),(0x1fda0420fb4b9a266dd3e30,32,55),(0x19f3a783a0633cd925d6e08,32,58),(0x27e4ef2d887e3ce55fda19a,32,61),(0x4ab35dd57d6a6c5eaefb058,33,53),(0x43c1f831d1e5741ff26ca,35,38),(0x1a0c79b0a90a0ccbf97c8c,35,40),(0x13c51e972cf1b457d5cf48,35,42),(0xf6515ef3635b211c4c8740,38,43),(0x545a03e33937f43796efd,38,46),(0x840b4cd3db9d71f9108ba7,38,53),(0x6754a749ccdc90e85c069c,38,60),(0x1bc00a0a74c4557cc84f0,39,39),(0x16400472cfec46732fcab5,39,46),(0x42d774241904855becf292,39,48),(0xd24feaa021d4d87ac9d0c8,39,55),(0xbc188c114c09718916c414,39,57),(0xa3839fede67d5960d9be3,39,61),(0xe5964391d2d131a2bd1bc6,40,47),(0x8c82a73b749f653c960f3,40,54),(0x4301f9cd6f56847123a5b8,40,57),(0x61a5b527672fadc3bb6a25,40,60),(0xb827404e338f6c38ac98,41,46),(0x1413157db69ae4d2309a9e5,42,46),(0x5b088853da41fffa6c23af,42,60),(0x7fe846b461676c5b3743537,47,47),(0x12a3ed44d0953166c138274e,49,49),(0x64dd0869fd1fbff2dfa6cdf,49,52),(0xa66a6bc12a2c4b00a519a84,49,55),(0x67cdd528c342b338f698f46,50,57),(0x6c9b385affd391316f28eec,54,58),(0x6afe2bfd9d805399818475,55,55),(0x1c262059c31d6d400980a27f,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17119

namespace W113Vega13.C00.N17121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x964131a493b9456271bb8,0x11021000011,[.raw 2 0x3d7dff5 8 0x13e020132020404]⟩,⟨2,0x15517c6e99ff3a5cd44c3a,0x21011000011,[.raw 2 0x3f75ff5 10 0x13e0201380204020306]⟩,⟨2,0xac65d3e77ffb58e495fd4,0x11012000011,[.raw 2 0x3d77ff5 23 0x13e02053a0a3605350a320a2c0221062002111e0c1e13]⟩,⟨2,0x939512edf592a2f41150a,0x11011000021,[.raw 2 0x3d75ffd 10 0x13e0201350204020306]⟩,⟨2,0x28745347bcb421b0702108,0x110101010002,[.raw 2 0x35dddff 29 0x12f020a3a14360f350f320a301e2e021f021a0c160212021128034619]⟩,⟨2,0x41235066ed645d98a6d2,0x110101011002,[.raw 2 0x35ddd7f 24 0x12f0203041e3a1e351e323c303c2e012a0a1a0c19019111]⟩,⟨2,0x1ec1d15fd8d50a46a5aae,0x110201010001,[.raw 2 0x35fddfd 32 0x12f02283e193b6436018c354b2e0327141f0a1d42183214141201820302bb19]⟩,⟨2,0xf234aa0f4442d972b460,0x121001010011,[.raw 2 0x377ddf5 8 0x13902013c020c04]⟩,⟨2,0x1537f7bc348209cea34870,0x110201000011,[.raw 2 0x35fdff5 28 0x13e0135012f020308012a01290128012701261421141a461801af11]⟩,⟨2,0xb7f7fa077b9de4d64bf24,0x110201001011,[.raw 2 0x35fdf75 36 0x13e0135012f0403080f3e0f380a35053369300f2f0a2e6e2c042904196c18060d01ff19]⟩,⟨2,0x30322dfbffb988479c3c8,0x1001012011011,[.raw 2 0x1f77d75 12 0x13602013e0138012c020308]⟩,⟨2,0x16809d4d653a4f8a88b22e,0x1001010100112,[.raw 2 0x1f777d7 24 0x1e3a1e351e323c303c2e012a0a1a0c19019111012f020304]⟩,⟨2,0x21f20dda1043aad4fd02e,0x1001210110100,[.raw 2 0x1f775df 36 0xf3e0f380a35053369300f2f0a2e6e2c042904196c18060d01ff19013e0135012f040308]⟩,⟨2,0xa55868a0ea3179d8d0b86,0x20110101100,[.raw 2 0x3fd775f 8 0x13c020139020c04]⟩,⟨2,0x93f7a2c1e7b225629fb0c,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩,⟨2,0x602e9186f2f27b5bb4de4,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404013e02]⟩,⟨2,0x669fc089704f2316bb08c,0x1121001010011,[.raw 2 0x177ddf5 8 0x139020c04013c02]⟩,⟨2,0xcea3fea1e172d5000748a,0x1001210100110,[.raw 2 0x1f777d7 19 0x53e0a35021b0219041802140f0d012f020304]⟩,⟨2,0x14203f443d0798bb96b7c0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa90c1e2257e74e78c65ce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa47da170b1e5499cfae22,0x1200110101100,[.raw 2 0x1fd775f 6 0x13202013902]⟩,⟨2,0x29b72f6d2d020042d5bbc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1cc19421c474145e3b350,0x1101001210011,[.raw 2 0x177ddf5 35 0x53a019639019635052d012701be231221141a3a1944120a11080e1e0d02d91b013c02]⟩,⟨2,0x1d50acef46711ac4078a,0x1011210011,[.raw 2 0x3f75df5 21 0x13e01360131012e022402230204020f0138020304]⟩,⟨2,0x32b494c1d7bcf019a6cc6,0x1001011210001,[.raw 2 0x1f75dfd 27 0x53e053a05320a2f0a2304190418020e0f11013c01390135020308]⟩,⟨2,0x708e27ff4938d5ceb1c50,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x676e0c955887ca9a6e912,0x110101200100,[.raw 2 0x35ddfdf 14 0x13e0138012c0203080136022204]⟩,⟨2,0x854799cdd946cdc2ebfca,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17121.length) := [(0xc9241d18ec52e82933ad0,13,24),(0x380b5c50edf5a93941148,13,29),(0x722d87f8301de7fdae120,13,33),(0x2906877ac3940dcfe87450,13,48),(0x589350ebd987980fcbf6c,14,24),(0x4a98c9bc09d30941aae70,14,45),(0x68e754f99543db2cdecf4,14,46),(0x7f869f945fa4094667d9b8,15,50),(0x1e1941f33d5705eb0a3c90,16,47),(0x882393ec99a22cf7d26fe,16,55),(0x102ea4703c09b6cbc1c8,17,26),(0x1925c40d20146fdbcdf7a0,17,53),(0x44765cb6e9080e90497178,17,54),(0x4c1d38322040adb3aac0c2,22,45),(0x4bb65ca1b30b1f901ba698,22,50),(0x13dbb96dbe887feace83ea,22,54),(0x1b2879de3ffce29434888,24,25),(0x1877c5f60a9de0e4569ab4,24,35),(0x121b063e7955285d466f4,24,38),(0x10d9b01fd2e087473026c,24,39),(0x1f12bbf7ce615240b91c00,24,49),(0x75f01c29190b55387c2830,25,48),(0x7e37a2cc24232992d01ec,25,55),(0x9224e7bed747928a3a036,25,56),(0x36b7ee32880d211844e20a,25,58),(0xaea267570fdc28c2a8dc48,26,35),(0x5a267ee00f1cd0751cccc0,26,50),(0x75c27478bd481b62f8d4c,26,53),(0x3a0b304139cfc1ca3cc98,27,45),(0x5166cb13feb32aa714e40,29,47),(0x5f150b461b48456e099a34,29,54),(0x7b6a0e389d225b46f17f42,31,57),(0x149a345adccfd9c07a1d70,32,32),(0x1bb83c9787150ca1c0917a,32,53),(0x3ea6bf3f5d8b719c03e618,32,55),(0x51762c6ab53438099b9d42,32,58),(0x136194b55bd0ce0077d288,32,60),(0x2a496902748cb32477029c,33,45),(0x41e6565091f44e83e28a3e,33,47),(0x6ba7beeeea53ed7faade1e,33,53),(0x594a363d19725c9ce8486,35,42),(0x2f5246ae7d698739669e0,38,46),(0x4a390a3b7a51880a1438a,38,50),(0x8b8ba0dfcf3fe7a1f6a2e,38,53),(0xeb1d46b57300d7b9c1a7,38,62),(0x285c7804188a37f43a96a,39,45),(0x1ca9346e8bf24a385f6ae,39,54),(0x1f289753c7528b6a316b8,39,62),(0xa1102964f7a5722a5d0c4,40,47),(0x2cdac4d5ac2b9e869e658,40,62),(0x167e14d5ca341e357d976,41,53),(0xa086ddb3c26c2c22f6f69,42,53),(0x9a6b4c135b598c9c32c6a,42,62),(0x291895581604cdc61e09b9,44,46),(0x16bc8a1af8e11284c07d92,44,57),(0xa5869dd6b70a26e3d5eff,46,46),(0x2610581070c3a76280cf00,47,47),(0x3dc90b86171cc838907c8,48,50),(0xa1400034a6d6a16dfe037e,49,49),(0x2920ae0a03fa6245140d28,50,51),(0x5398ad30b29a9c63237a9b,50,57),(0x5ca79f1e713d8c5d3fa340,55,56),(0xa9a2adaafb7270a28d32b,58,58),(0x9a90baa26a8069ab0baaa8,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17121

namespace W113Vega13.C00.N17122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1641110a472038897ec,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13e02013d02]⟩,⟨2,0xeb88202fbb04277594,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02053c05372d3628350f341932282e0127041f0a1d101816143203781b]⟩,⟨2,0x2045dc0be194f41c298,0x110101010002,[.raw 2 0x35dddff 29 0x12f020a3a14360f350f320a301e2e021f021a0c160212021128034619]⟩,⟨2,0x59944c27e416ca624e,0x110101011002,[.raw 2 0x35ddd7f 24 0x12f0203041e3a1e351e323c303c2e012a0a1a0c19019111]⟩,⟨2,0x60e16e30e306a3fb32,0x211011000011,[.raw 2 0x3d75ff5 6 0x13d02013e02]⟩,⟨2,0xf23b56120190b6f6b0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013e02]⟩,⟨2,0x4d7b3c66c30fc53a74,0x2100100111100,[.raw 2 0x37df55f 6 0x13e02012b02]⟩,⟨2,0x1da0d7365c07d455b2,0x1121001010011,[.raw 2 0x177ddf5 8 0x139020c04013c02]⟩,⟨2,0x91963d4e1c6232d6b4,0x1001010101112,[.raw 2 0x1f77757 29 0xa3a14360f350f320a301e2e021f021a0c160212021128034619012f02]⟩,⟨2,0x7ca6bb2f258b9b52c,0x1001210101110,[.raw 2 0x1f77757 31 0x53c05372d3628350f341932282e0127041f0a1d101816143203781b012f02]⟩,⟨2,0x10b215ef0c2cc654084,0x1001010100112,[.raw 2 0x1f777d7 24 0x1e3a1e351e323c303c2e012a0a1a0c19019111012f020304]⟩,⟨2,0xf491d8d68a6e4313e8,0x20110101100,[.raw 2 0x3fd775f 8 0x13c020139020c04]⟩,⟨2,0x600aeb5320e52917ea,0x120100111100,[.raw 2 0x37df55f 10 0x13e013c013906012b02]⟩,⟨2,0x7b78a16efd6de12432,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12ecf3fc7c8c2504a6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8c3648e25787729e44,0x1101001210011,[.raw 2 0x177ddf5 35 0x53a019639019635052d012701be231221141a3a1944120a11080e1e0d02d91b013c02]⟩,⟨2,0x1118413d895eea668be,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x69cc340eca99e09528,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩,⟨2,0x3c01b007f8dbd5534a,0x110110200110,[.raw 2 0x35d7fd7 17 0x13d013c0135013302220207020d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17122.length) := [(0x1197a8ed94d3d789bdc,3,13),(0x2486e62bd6a991373ec,3,32),(0x15ee736975428140ddc,3,38),(0x9076f19ad03e90d164,3,40),(0x24c084b58c1d1a308,3,41),(0x48d3d25839dc1ea151a,3,44),(0x449882ae9976e9ffa2,13,46),(0x12d7b7c536d38a010da,13,53),(0x97f6d2689177722edc,13,54),(0x3f4695ae212deaebd7c,14,35),(0x41daa368d2441976e0,14,53),(0x74df7f240f8b4b0752,14,54),(0xf818bf54f3d47a46a6,15,50),(0xcf2fffaa4f18c994a4,16,45),(0x775fc546c541821dd0,22,35),(0x22c66f3e08ac735fc24,24,25),(0x46c3f073b937baaee38,24,35),(0x8d97c4ba1d24569fa6,24,46),(0xb6a63e9745a9e3cba6,24,49),(0x266f2ebfb2f22f70a5a,24,61),(0x14108f7c078951a0d54,25,48),(0x236220facd13a572296,25,58),(0x7208f59149b179e54f4,26,50),(0x14e61d55bc6a370d16c,26,53),(0x269804e6ccc9d8d6c68,29,47),(0x31339f16f3b04d5c6aa,29,49),(0x4c9e58a507084490a92,31,57),(0x520a13d9751d632ef56,32,53),(0x78504c1503deca0b3c,32,54),(0x104317bd6f2a2d8b51c,33,47),(0x19804770fbb13b092f6,33,53),(0x45f747ee48cea7457e0,33,54),(0x130a7a296330eba059c0,35,46),(0x422a2472ff0a0f4963a,35,50),(0x9f8d03485e3e85b402e,35,55),(0x18df49cd068393195a2e,35,58),(0x2f80615fe8c9a52b49e,36,47),(0x613ba866f937e790bea,36,62),(0x4c8d9bee2e4f58b8c6,38,53),(0x2cf4e501efb7bbc7b2,38,60),(0x6ca63e4ceb5d154e,39,39),(0x26cbb8be103647703e,39,51),(0x58efa88f7336b6dbc5,39,55),(0x1254401b3c8a884465,40,60),(0x3da41ad2f2625efdf75,43,43),(0x2ab1c1d54e48598ae63,43,48),(0x594d953cecc5f79e485,45,45),(0x47939e8ced5c5d2b85b,45,46),(0x834c0d653d97d6f386b,45,48),(0x579a59b0bcd5008c3a0,45,60),(0x960a6c01671262e2a56,46,51),(0x2b07f8fc21eb765b283,46,57),(0xaa4a25c032e35730b54,47,47),(0x1daf13cf39786acd66,47,62),(0x5c14f9993420a50a16a,48,53),(0x19eb46953e118c2d48f,48,61),(0x3f0f823e16d8fc79324,49,49),(0x9c87b38ba3ab2b9db6,49,51),(0x18381a793f032375749,50,51),(0x9d72189da5ddac454a7,50,57),(0x45584891373358672c,50,59),(0x25d8c42100216162cc1,51,53),(0xce0de53a0d6a74d5b5,51,55),(0x305b899c77271db0a14,51,58),(0x766924409a705850e72,51,61),(0x671e4c44c4e6f1c1602,52,55),(0x8cf4be0351296eb83f9,53,62),(0x9a997703482efc389b,54,56),(0x10ffa025d2189bb08b0d,54,57),(0x2bf74162f868c948818,54,62),(0xb4ff6222344d8c9ca8,55,57),(0x93616c97cce5e968435,60,60),(0x35e092a4a271d5412c1,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17122

namespace W113Vega13.C00.N17123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5dc80b7,0x1001010101112,[.raw 2 0x1f77757 23 0x539053605350a2e021a04160212020e14031913012f02]⟩,⟨2,0x982b6d0,0x110101010002,[.raw 2 0x35dddff 23 0x12f020539053605350a2e021a04160212020e14031913]⟩,⟨2,0x2b6d9b0,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f39233623351e2e0127041f021e081d10181214041228036419]⟩,⟨2,0x10db4ee0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x4a695d4,0x1001010100112,[.raw 2 0x1f777d7 27 0xa3905380a350f30192e041a061902160412040e3715012f020304]⟩,⟨2,0xfc6d09,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x158255d,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb886de7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x20c3b7b,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x1d8d04d,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0xcd87f3,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x173400d,0x2001011011011,[.raw 2 0x3f75d75 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17123.length) := [(0x41aea,0,0),(0x835a6,0,1),(0x835c3,0,2),(0x835e6,0,3),(0x83707,0,4),(0x834fd,0,5),(0x836f7,0,6),(0x837ee,0,7),(0x834f5,0,8),(0x836e7,0,9),(0x834eb,0,10),(0x834dc,0,11),(0x83812,0,12),(0x419a1,1,1),(0x83253,1,2),(0x835e8,1,3),(0x830d5,1,4),(0x83863,1,5),(0x834e7,1,6),(0x836ea,1,7),(0x83833,1,8),(0x83531,1,9),(0x83be3,1,10),(0x834f6,1,11),(0x83190,1,12),(0x4b9f9444,1,14),(0x41866,2,2),(0x8361c,2,3),(0x82f8e,2,4),(0x83929,2,5),(0x83536,2,6),(0x8371f,2,7),(0x83917,2,8),(0x834ca,2,9),(0x83e0a,2,10),(0x83389,2,11),(0x82fbf,2,12),(0x41b02,3,3),(0x83602,3,4),(0x8360d,3,5),(0x835ef,3,6),(0x835ff,3,7),(0x83602,3,8),(0x835eb,3,9),(0x835fd,3,10),(0x83602,3,11),(0x83608,3,12),(0x1a2b49ec,3,15),(0x817cc11,3,26),(0x7a9a370,3,30),(0x5fc1e10f,3,32),(0x89da2bec,3,36),(0x1107b8cd,3,45),(0x7aa3229b,3,46),(0x2fd62ed2,3,51),(0x69fa29e2,3,54),(0x4157bdf5,3,57),(0x41901,4,4),(0x836ad,4,5),(0x835fc,4,6),(0x83bc6,4,7),(0x836b7,4,8),(0x835e8,4,9),(0x83b86,4,10),(0x83155,4,11),(0x8352b,4,12),(0x41b3b,5,5),(0x835bb,5,6),(0x8327c,5,7),(0x83684,5,8),(0x835a7,5,9),(0x834ca,5,10),(0x83836,5,11),(0x83464,5,12),(0x41a56,6,6),(0x837af,6,7),(0x835c7,6,8),(0x83606,6,9),(0x8355a,6,10),(0x83511,6,11),(0x83793,6,12),(0x41bd9,7,7),(0x83276,7,8),(0x83689,7,9),(0x83041,7,10),(0x83628,7,11),(0x83cb6,7,12),(0x49ae195,7,14),(0x50df92ff,7,57),(0x41b57,8,8),(0x8359f,8,9),(0x834d4,8,10),(0x83846,8,11),(0x8345e,8,12),(0x41acd,9,9),(0x836c0,9,10),(0x83665,9,11),(0x8363f,9,12),(0x416e0,10,10),(0x83a4b,10,11),(0x838c5,10,12),(0x11a071b0,10,45),(0x41a8e,11,11),(0x8328a,11,12),(0x1f27364a,11,14),(0x41c99,12,12),(0x170311f4,13,46),(0x17f26a21,13,57),(0x38e4f3a8,14,35),(0xa8b723,14,51),(0x160d3780,14,54),(0xc4b7169,17,35),(0xb45881d,17,46),(0x313a44f,17,53),(0x5fa27a1,17,54),(0x1e22abfe,22,35),(0x221d478a,24,35),(0x11dd02a2,24,46),(0x341dd13,24,49),(0x3ce94d8,24,50),(0x1a401168,24,53),(0x15662807,24,54),(0x2526fe92,24,57),(0x18aef8c8,26,35),(0x1d6deac8,29,46),(0x517ba9d,29,49),(0x1012cf11,32,45),(0x30a8fd5,32,46),(0x1369e37e,32,49),(0x11848656,32,53),(0xbb5d30,33,49),(0x580dd5fe,34,45),(0x3f5c983b,35,35),(0x470cfb,35,38),(0x1367dcc,35,40),(0xa0c609db,35,46),(0x4e097160,35,50),(0x43332b7f,35,54),(0xc8c34f5d,35,57),(0x9513f0,38,57),(0x1c175e,39,53),(0xee8021,39,57),(0x6118c27,44,49),(0x3c0ebee,45,47),(0x59dea69f,45,48),(0x125694f6,45,55),(0x2eba493f,45,57),(0x481c9e,46,48),(0x25536c23,46,51),(0xbdd8978,46,52),(0x80866d9,46,56),(0xf5761f1,47,49),(0x5235ae8,48,53),(0x9113bdd5,48,57),(0x4c91bf2,49,52),(0x60bd485,49,53),(0x186cd5e2,49,55),(0x1371b08a,50,57),(0x3529a3f,52,53),(0x7012341,53,55),(0x16c7594,54,56),(0x150bf79a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5525,![14,9,34,0,33,-16,-18,-11,-16,-8,-40,36,26]),(0x9806ef,![2,-4,-2,0,0,-1,-1,4,-1,1,1,2,1]),(0x5a2fa,![27,26,10,0,26,-2,-17,-40,-2,-9,-36,16,15]),(0x1ae54f,![10,-1,-24,0,-5,-13,-6,24,-13,19,-8,14,40]),(0x668f9,![9,-29,-37,0,-31,10,-9,21,10,-7,40,-14,-18]),(0x86234,![16,-19,-18,0,23,-21,13,40,-21,1,-13,-22,40]),(0xa9ca1fc,![1,0,-2,0,2,0,0,-1,0,4,-1,0,-2]),(0x2a5ad,![14,-5,-9,0,24,-13,40,-16,-13,-24,21,15,-21])]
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
theorem conclusion : AffineWireTree.Solves t17123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17123

namespace W113Vega13.C00.N17126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xcd3b67250abcdf984,0x120100111100,[.raw 2 0x37df55f 10 0x1360204020306012b02]⟩,⟨2,0x611abc9e47eb31612,0x2100100110100,[.raw 2 0x37df5df 14 0x1370135012f020308012b020304]⟩,⟨2,0x6b1b5981f182fd3b4,0x2100100111100,[.raw 2 0x37df55f 12 0x1370135012f040308012b02]⟩,⟨2,0x1bead79e6a0ce854fc,0x110101001210,[.raw 2 0x35ddf77 8 0x138020137020004]⟩,⟨2,0x87d31a495b3963326,0x1021010100110,[.raw 2 0x1f777d7 14 0x1380137012b022208012f020304]⟩,⟨2,0xb1cbe4461521d5f42,0x1001010120100,[.raw 2 0x1f777df 10 0x13702012f0203020106]⟩,⟨2,0x2e21c34b38a486418,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012f020104]⟩,⟨2,0xa0bf45dcf454084a2,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xaa7101ca646e56ccc,0x110201010001,[.raw 2 0x35fddfd 30 0x12f022835192e192b01270a24061f081d06191a1806140182030a015519]⟩,⟨2,0x1b4e8d0fa99f22a40a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x509f046f65bc67c20,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040137020304]⟩,⟨2,0x95d5109bf0fa1be4c,0x110101021011,[.raw 2 0x35ddf75 10 0x12f0203020106013702]⟩,⟨2,0x28b74b022a3cd87c8,0x120101001110,[.raw 2 0x37ddf57 14 0x138020137012f012b022202030a]⟩,⟨2,0xd823457895a0dbee4,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201360204020306]⟩,⟨2,0xc80a4c42a06a74556,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x6e3fa51b88821e59a,0x1001010110201,[.raw 2 0x1f775fd 8 0x137020004013802]⟩,⟨2,0x98a7e2b6911ac47de,0x110100200100,[.raw 2 0x35dffdf 15 0x13602193801280a1a0c190a031e0b]⟩,⟨2,0xae5bff3b40cb621a6,0x110100201100,[.raw 2 0x35dff5f 24 0x136020304012a01290128012701261421141a461901af11]⟩,⟨2,0x4ed80d686acc0e99e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x8c4a515d5859517e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17126.length) := [(0x174d5c5df4c2a1860,3,38),(0x7bd24e3d6f50d75b8,3,40),(0x7c860aaf0f118212c,13,14),(0x17dcdd99731275f90c,13,18),(0x1eb97807406eef8788,13,29),(0x211d801f157d68e866,13,46),(0x2fbf375c8bd66419c,13,48),(0x46eb422aad4b271112,13,50),(0xd27d2b35cbfac77c8,13,53),(0x2427bd9fa1ebabd5c,14,46),(0x523872dae7727a044,14,50),(0xf812a222e027d03a4,14,53),(0x8d7aa12ef65396c54,15,46),(0xda16a898bb47ba8da,15,50),(0xb77e75cbc5e0ebfa,16,54),(0x35a2b57211d5b89c32,16,55),(0xeb1b6ec35ea592a44,18,34),(0x133bd955e2e514146e,18,54),(0x930aefaa2de079a54,22,46),(0x2ba834a07bc2eb50b4,22,54),(0x6ab7567cadc462b7e2,23,54),(0x107570739001d64430,24,35),(0x3f7026c3ef2f4bcfe,24,40),(0x1b3c9a51cad743cbd8,24,43),(0x62a86cf32bfb98e918,24,49),(0x491942a32d7b405614,24,50),(0x1314b851392fcc394,25,25),(0x7ff4c79399ee12c52,25,44),(0x3b99dc4658876dafa6,25,46),(0x772151aa4c38a9f6b4,25,52),(0x18d6b91b296302fd96,25,55),(0x5f74f3aee4227216ae,25,56),(0x77c21bde0c581bd6c,26,46),(0x22da78c87a7f8749a6,26,50),(0x2a9304de165cd9147c,29,47),(0xb9e8d8baa9496b50c,29,50),(0x30ed05e7151a7232a8,30,47),(0x100260e0387d729b02,31,45),(0x13458d5aa0ed8c7db8,31,54),(0x124c1efa4d1ebd774c,32,36),(0x7c7c65d12841be304,32,54),(0x365e729fd8d0263676,33,50),(0x1045cb10eb661d7e22,33,53),(0x70463e6fb7822be85c,35,36),(0xf8f5ad01026c08a406,35,46),(0x78140bcd203833401a,35,53),(0xd697f29329ccda666a,36,44),(0x185f2683ecaf2480f2,36,49),(0x16600be47a90f9fdf,38,43),(0x277d9882f50085b64,38,46),(0x5858526a31488efee,38,50),(0x3171cb892e29af637,39,43),(0x1d4f0dc38fa71e937,39,54),(0xda491ee0a76ab2257,39,56),(0xd06cb3bdaa27ee6c,40,54),(0x20b14c4d9c2da39cd,41,47),(0x2a01438778a8fcf2e,42,54),(0xd858a7dd93e41cee39,43,43),(0x5048b99e14120b21d,43,48),(0xb2b7db86310dbcebb,43,55),(0x36d2b73f61c1a065ae,44,53),(0x2d286c60cacab408c2,45,46),(0x11444405060bcd5389,45,53),(0xfc2cee61c9f51bfe93,46,55),(0x3ff17c6f60d9a3fe1f,47,49),(0x91e93d64440daf09a1,48,50),(0x1cbb431049bda2c3a8,49,49),(0x554ff169b6aaa04f90,49,56),(0x8850e6504742aa20,53,53),(0x7becb9ec8e129ac419,53,55),(0x7bc8fe9a13833da148,54,54),(0x10fe07e4de90e0e715d,54,56)]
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
theorem conclusion : AffineWireTree.Solves t17126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17126

namespace W113Vega13.C00.N17127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d5e9,0x1001010120100,[.raw 2 0x1f777df 10 0x13702012f0203020106]⟩,⟨2,32466,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020304012f020104]⟩,⟨2,72348,0x1001210100110,[.raw 2 0x1f777d7 40 0x4f1357d3304d82e04d82b0129132703c2240a1f018c1d321903b8180a1428100ac61b012f020304]⟩,⟨2,51244,0x120100110100,[.raw 2 0x37df5df 10 0x136020404012b020304]⟩,⟨2,10422,0x2100100110100,[.raw 2 0x37df5df 14 0x1370135012f020308012b020304]⟩,⟨2,0x22452,0x2100100111100,[.raw 2 0x37df55f 12 0x1370135012f040308012b02]⟩,⟨2,29469,0x110201010001,[.raw 2 0x35fddfd 30 0x12f022835192e192b01270a24061f081d06191a1806140182030a015519]⟩,⟨2,28381,0x110201011001,[.raw 2 0x35fdd7d 40 0x12f02030404f1357d3304d82e04d82b0129132703c2240a1f018c1d321903b8180a1428100ac61b]⟩,⟨2,14423,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201370203020106]⟩,⟨2,0x21fd9,0x1001010210001,[.raw 2 0x1f77dfd 19 0x138020a35052e0a2b0620021e021d1e030f0f]⟩,⟨2,61217,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,79331,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201360204020306]⟩,⟨2,54670,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040137020304]⟩,⟨2,60586,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,32304,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,34181,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110136020304]⟩,⟨2,11087,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,27979,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17127.length) := [(9144,0,0),(20289,0,1),(19835,0,2),(20206,0,3),(18659,0,4),(20072,0,5),(19599,0,6),(20112,0,7),(21143,0,8),(20896,0,9),(20272,0,10),(20657,0,11),(20030,0,12),(8803,1,1),(20070,1,2),(19827,1,3),(19522,1,4),(19807,1,5),(20140,1,6),(20247,1,7),(19570,1,8),(19465,1,9),(21351,1,10),(19486,1,11),(19501,1,12),(0x8a3f4,1,43),(0x10befd,1,52),(9340,2,2),(19812,2,3),(20730,2,4),(19802,2,5),(19974,2,6),(19280,2,7),(20449,2,8),(20674,2,9),(20401,2,10),(18890,2,11),(19632,2,12),(9903,3,3),(20189,3,4),(19784,3,5),(19817,3,6),(19825,3,7),(19813,3,8),(19775,3,9),(19832,3,10),(19823,3,11),(19813,3,12),(0x5f6dd,3,13),(0x446da,3,15),(0x18828,3,41),(0x117cb2,3,47),(0x1add03,3,50),(0x2c6a7e,3,51),(0x1752ea,3,52),(0x218624,3,53),(0x8c3e3,3,55),(8990,4,4),(20145,4,5),(19994,4,6),(21019,4,7),(19949,4,8),(20408,4,9),(20689,4,10),(20170,4,11),(20067,4,12),(9934,5,5),(20045,5,6),(19838,5,7),(19714,5,8),(19867,5,9),(20198,5,10),(19369,5,11),(19665,5,12),(10077,6,6),(19641,6,7),(20027,6,8),(19852,6,9),(20251,6,10),(19306,6,11),(19461,6,12),(9405,7,7),(20657,7,8),(19680,7,9),(19442,7,10),(20225,7,11),(19726,7,12),(9218,8,8),(19311,8,9),(19353,8,10),(19893,8,11),(20341,8,12),(9229,9,9),(19060,9,10),(20850,9,11),(19993,9,12),(9341,10,10),(19735,10,11),(19958,10,12),(10061,11,11),(20357,11,12),(9893,12,12),(0x37302,12,53),(86673,13,29),(12000,13,46),(0x6da96,13,53),(0x3de07,14,50),(70777,16,46),(55056,16,52),(0x2f691,17,36),(0xa10e7,24,35),(7071,24,39),(89495,24,49),(0x9da67,24,50),(7666,24,54),(0x4196a,24,56),(34394,25,29),(58530,25,43),(0x19113,25,46),(0x1e4ef,25,53),(0x56a64,30,54),(9099,31,35),(723,31,55),(56415,33,53),(0xc131a,34,52),(0x2d6af,35,46),(0x40d26,36,48),(0xb0b8f,36,52),(0xb8974,36,53),(0x1bffda,36,54),(0xa90ba,36,55),(221,39,39),(6790,39,43),(13436,39,46),(5435,39,51),(370,39,54),(0x14886e,43,43),(0x3e387,43,46),(0xa34f4,43,51),(0x20a72,43,52),(75550,43,53),(0x1aee09,43,55),(98587,45,53),(0x981f7,46,50),(0xd79a5,46,55),(0x3f96e,46,56),(0x5d907,47,49),(0x1e2a4,47,53),(0x181da6,47,56),(0x9f135,48,50),(0x89e3e,49,51),(0xbb426,49,52),(0x879be,49,55),(0x7dd77,50,55),(0xd47d6,51,53),(0xc65b6,51,54),(0x1f712,52,56),(0xd5d48,53,55),(0x1d2fd,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(947,![18,-14,-15,0,0,-16,-27,9,8,15,-19,40,17]),(247,![15,33,20,0,16,6,6,-7,-19,-28,-40,12,9]),(392,![18,-40,30,0,-22,-1,6,27,-33,-24,11,6,3]),(686,![39,-27,-34,0,40,-3,16,-20,-15,-6,4,-23,11]),(1027,![12,28,-10,0,-12,-8,2,38,-33,40,-7,-31,20])]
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
theorem conclusion : AffineWireTree.Solves t17127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17127

namespace W113Vega13.C00.N17129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37eb4,0x110201001011,[.raw 2 0x35fdf75 28 0x1370205380f36053555300a2f502c0329021b08195218040d01c317]⟩,⟨2,0x385ed,0x120100111100,[.raw 2 0x37df55f 10 0x1360204020306012b02]⟩,⟨2,79048,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,13438,0x1001210101110,[.raw 2 0x1f77757 30 0x55373235232e232b0427061f061d1a1a061944180614280101b919012f02]⟩,⟨2,29529,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,94618,0x1001210110100,[.raw 2 0x1f775df 28 0x5380f36053555300a2f502c0329021b08195218040d01c317013702]⟩,⟨2,47178,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,80708,0x110100201100,[.raw 2 0x35dff5f 24 0x136020304012a01290128012701261421141a461901af11]⟩,⟨2,42670,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110136020304]⟩,⟨2,75043,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,14366,0x1021011010011,[.raw 2 0x1f75df5 10 0x12b0204040136020304]⟩,⟨2,63465,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17129.length) := [(6168,0,0),(10859,0,1),(11212,0,2),(12068,0,3),(12192,0,4),(11217,0,5),(11586,0,6),(11833,0,7),(12456,0,8),(11020,0,9),(11866,0,10),(11742,0,11),(10644,0,12),(5835,1,1),(12163,1,2),(11269,1,3),(10617,1,4),(12006,1,5),(11583,1,6),(11958,1,7),(10923,1,8),(12197,1,9),(11955,1,10),(11259,1,11),(12245,1,12),(0x183b15,1,47),(6477,2,2),(10784,2,3),(10523,2,4),(12186,2,5),(10633,2,6),(12417,2,7),(10365,2,8),(11475,2,9),(11568,2,10),(11957,2,11),(12635,2,12),(5844,3,3),(12448,3,4),(11287,3,5),(12267,3,6),(11334,3,7),(12564,3,8),(11593,3,9),(11373,3,10),(11362,3,11),(10908,3,12),(14869,3,13),(0xbf571,3,15),(0x3946e,3,25),(0xa563db,3,35),(39444,3,38),(28254,3,41),(0x158c96,3,49),(0x1db017,3,53),(0x27fd1c,3,54),(6138,4,4),(10921,4,5),(12256,4,6),(11565,4,7),(12954,4,8),(11742,4,9),(12026,4,10),(11424,4,11),(10394,4,12),(5793,5,5),(11108,5,6),(12131,5,7),(11017,5,8),(12211,5,9),(11513,5,10),(12230,5,11),(12371,5,12),(6213,6,6),(10911,6,7),(12425,6,8),(12290,6,9),(11490,6,10),(11734,6,11),(11302,6,12),(5899,7,7),(10936,7,8),(10643,7,9),(11557,7,10),(11689,7,11),(11899,7,12),(0x73ca0,7,24),(0x32d22,7,48),(0x103a14,7,54),(6539,8,8),(11268,8,9),(11766,8,10),(11427,8,11),(10276,8,12),(5928,9,9),(11412,9,10),(10786,9,11),(12094,9,12),(0x40e2c,9,56),(5575,10,10),(12068,10,11),(11666,10,12),(5298,11,11),(11298,11,12),(0x35a00,11,47),(6424,12,12),(0x8c4ae,12,49),(32197,13,17),(68234,13,46),(0x205f5,14,56),(12528,16,56),(18942,17,25),(10608,18,56),(45464,22,56),(98659,24,24),(0x192d4d,24,35),(47470,24,36),(0xae2ab,24,49),(0x862a6,24,50),(0x30bc9,24,54),(10443,25,48),(0x1bb12,25,53),(97981,25,54),(0x3b496,26,50),(0x7dd0e,26,55),(0x1c2d2,27,56),(71609,29,50),(56386,32,36),(0x6ebb4,32,54),(87492,33,49),(0x345b8,33,50),(0x449ca,33,55),(0x240ec,34,47),(0x139a95,35,44),(0x3763f2,35,46),(0x382beb,35,47),(97679,35,52),(0x258adb,35,53),(0x187dd,35,55),(0x81fdf,36,47),(0x85961,36,54),(3122,39,56),(19338,42,56),(79954,43,43),(0x6fb8b,43,46),(76278,45,53),(3748,45,55),(26224,46,47),(43832,46,55),(0xc5ca2,46,56),(0x51e8f,47,47),(0x1450bf,47,49),(0xda920,47,53),(0x83b20,47,55),(0x19d53,48,49),(0x118f5b,48,50),(0x334b3,49,53),(0xf1895,50,56),(0x24518,53,56),(0x4e922,54,56),(0x8db66,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(633,![1,7,-5,0,1,-23,-11,12,8,24,-14,40,8]),(180,![13,40,2,2,39,13,-8,-37,-10,-33,-32,16,13]),(174,![26,-16,22,6,-2,-2,-36,27,-3,-40,13,19,-16]),(1462,![40,26,-9,-5,-16,-12,27,16,-27,3,-3,-4,-16]),(793,![22,-21,-34,24,33,-20,19,-13,40,-6,3,-1,-36]),(39502,![1,-2,1,-1,-2,2,0,2,2,-3,0,-4,-2]),(0x26860,![2,-1,0,-3,-4,-3,0,4,-1,1,2,0,3]),(5441,![3,1,1,0,0,1,3,1,-2,-4,-4,3,1]),(1575,![12,-15,11,40,-5,-9,-24,7,-4,-15,28,22,-12])]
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
theorem conclusion : AffineWireTree.Solves t17129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17129

namespace W113Vega13.C00.N17130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x20c29,0x120100111100,[.raw 2 0x37df55f 12 0x13801360133020308012b02]⟩,⟨2,0x1b1e7,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013801360133020308]⟩,⟨2,83198,0x110101010002,[.raw 2 0x35dddff 19 0x12f020138013501340130012e012d0403020f]⟩,⟨2,47426,0x110201010001,[.raw 2 0x35fddfd 30 0x12f0255373235232e232b0427061f061d1a1a061944180614280101b919]⟩,⟨2,0x24385,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370130012c06013802]⟩,⟨2,0x31823,0x1001210110100,[.raw 2 0x1f775df 33 0x4b3619351933029330322f01fa2c012a09290a1b281902ac18140d05bc19013702]⟩,⟨2,42102,0x1001010110102,[.raw 2 0x1f775df 10 0x1380130012c06013702]⟩,⟨2,16421,0x110101020110,[.raw 2 0x35ddfd7 6 0x13302013802]⟩,⟨2,73131,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,43523,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110136020304]⟩,⟨2,82147,0x110100201100,[.raw 2 0x35dff5f 24 0x136020304012a01290128012701261421141a461901af11]⟩,⟨2,12699,0x110101200110,[.raw 2 0x35ddfd7 28 0x3237323628353233192e02271a20061e061d14191015019b17013802]⟩,⟨2,2945,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17130.length) := [(7536,0,0),(15124,0,1),(15254,0,2),(14869,0,3),(15475,0,4),(15377,0,5),(14365,0,6),(14947,0,7),(14263,0,8),(14620,0,9),(14511,0,10),(14944,0,11),(15290,0,12),(7711,1,1),(14662,1,2),(14067,1,3),(15529,1,4),(14767,1,5),(15019,1,6),(14585,1,7),(14871,1,8),(15052,1,9),(14369,1,10),(14528,1,11),(15772,1,12),(6882,2,2),(15417,2,3),(15155,2,4),(14441,2,5),(15867,2,6),(14124,2,7),(15854,2,8),(14980,2,9),(15160,2,10),(14805,2,11),(14368,2,12),(0x86761,3,3),(15196,3,4),(15989,3,5),(13220,3,6),(15663,3,7),(13823,3,8),(14786,3,9),(14737,3,10),(15082,3,11),(15471,3,12),(0x4fe77b,3,35),(0x41275d,3,36),(0x14176b,3,44),(0x1c7b9,3,47),(0x22931b,3,51),(0x1501df,3,54),(0x195064,3,55),(8044,4,4),(15346,4,5),(14414,4,6),(14585,4,7),(13913,4,8),(14377,4,9),(14195,4,10),(15302,4,11),(15355,4,12),(7573,5,5),(15302,5,6),(14181,5,7),(15059,5,8),(14223,5,9),(15197,5,10),(14980,5,11),(13977,5,12),(7141,6,6),(15531,6,7),(14604,6,8),(15117,6,9),(14778,6,10),(13691,6,11),(15911,6,12),(7475,7,7),(15586,7,8),(15498,7,9),(15153,7,10),(15885,7,11),(14402,7,12),(25524,7,14),(0x6d74b,7,17),(7458,8,8),(15114,8,9),(15183,8,10),(13886,8,11),(15258,8,12),(7830,9,9),(14862,9,10),(15621,9,11),(15128,9,12),(7735,10,10),(14327,10,11),(14570,10,12),(8455,11,11),(15721,11,12),(0x4b9ee,11,25),(7421,12,12),(0xafc25,12,49),(0x2433f,13,24),(10044,13,46),(49300,13,53),(75125,14,43),(59919,14,53),(0x29de8,17,36),(69634,17,51),(0x28dfb,24,25),(0x23357,24,35),(8627,24,39),(70139,24,45),(0x2f769,24,49),(0x699ce,24,50),(0x2ba22,24,53),(0x969a1,24,54),(0x1a998,25,49),(81075,31,54),(0x2781b,32,46),(935,32,49),(0x2f916,32,53),(22067,32,54),(0x353e7,32,55),(0xab302,35,46),(0xd0de9,35,49),(0x14082b,35,53),(0x90ec4,35,56),(0x42998,36,44),(0x25006,36,49),(0xb989c,36,54),(13189,39,48),(0xca947,43,45),(0x7f7a5,43,46),(0x116e5f,43,48),(0x3f23b,43,49),(3951,44,44),(0x80f88,44,46),(0x3261f,44,51),(0x23378,44,53),(0x44ac0,44,54),(0xb56ef,44,55),(0x30099,45,46),(0x86713,45,53),(0xe7eee,45,54),(0x9a40c,45,55),(0x1d93d,46,47),(0x3ab6e,46,51),(0x96fa9,47,47),(0x2e42a,47,49),(0x7849e,47,53),(0x48ab7,47,54),(0x28ff5,47,55),(0x1cbcbd,48,50),(0x5a92a,48,53),(0x261ea,49,51),(0x8e3b8,49,52),(76818,50,51),(0x721cd,50,54),(0x19f599,51,54),(0xaa529,51,55),(0x1b0b9,54,54),(47636,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(814,![17,12,4,3,30,27,0,-33,-11,-40,-3,-37,-8]),(989,![14,2,-8,18,28,5,-18,2,-25,-1,-17,40,9]),(1707,![4,40,0,-27,15,-25,20,-10,2,12,-24,-4,32]),(408,![8,-35,-40,-20,19,5,-10,-9,17,15,-2,-11,15]),(175,![12,7,-32,37,6,-24,40,-26,27,-1,7,17,-28])]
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
theorem conclusion : AffineWireTree.Solves t17130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17130

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17130 : AffineWireTree.Solves t17130 goal := N17130.conclusion
theorem solve17129 : AffineWireTree.Solves t17129 goal := N17129.conclusion
theorem solve17128 : AffineWireTree.Solves t17128 goal := AffineWireTree.combine t17128 l17128 goal solve17129 solve17130
theorem solve17127 : AffineWireTree.Solves t17127 goal := N17127.conclusion
theorem solve17126 : AffineWireTree.Solves t17126 goal := N17126.conclusion
theorem solve17125 : AffineWireTree.Solves t17125 goal := AffineWireTree.combine t17125 l17125 goal solve17126 solve17127
theorem solve17124 : AffineWireTree.Solves t17124 goal := AffineWireTree.combine t17124 l17124 goal solve17125 solve17128
theorem solve17123 : AffineWireTree.Solves t17123 goal := N17123.conclusion
theorem solve17122 : AffineWireTree.Solves t17122 goal := N17122.conclusion
theorem solve17121 : AffineWireTree.Solves t17121 goal := N17121.conclusion
theorem solve17120 : AffineWireTree.Solves t17120 goal := AffineWireTree.combine t17120 l17120 goal solve17121 solve17122
theorem solve17119 : AffineWireTree.Solves t17119 goal := N17119.conclusion
theorem solve17118 : AffineWireTree.Solves t17118 goal := AffineWireTree.combine t17118 l17118 goal solve17119 solve17120
theorem solve17117 : AffineWireTree.Solves t17117 goal := N17117.conclusion
theorem solve17116 : AffineWireTree.Solves t17116 goal := N17116.conclusion
theorem solve17115 : AffineWireTree.Solves t17115 goal := N17115.conclusion
theorem solve17114 : AffineWireTree.Solves t17114 goal := N17114.conclusion
theorem solve17113 : AffineWireTree.Solves t17113 goal := AffineWireTree.combine t17113 l17113 goal solve17114 solve17115
theorem solve17112 : AffineWireTree.Solves t17112 goal := AffineWireTree.combine t17112 l17112 goal solve17113 solve17116
theorem solve17111 : AffineWireTree.Solves t17111 goal := AffineWireTree.combine t17111 l17111 goal solve17112 solve17117
theorem solve17110 : AffineWireTree.Solves t17110 goal := AffineWireTree.combine t17110 l17110 goal solve17111 solve17118
theorem solve17109 : AffineWireTree.Solves t17109 goal := N17109.conclusion
theorem solve17108 : AffineWireTree.Solves t17108 goal := AffineWireTree.combine t17108 l17108 goal solve17109 solve17110
theorem solve17107 : AffineWireTree.Solves t17107 goal := N17107.conclusion
theorem solve17106 : AffineWireTree.Solves t17106 goal := AffineWireTree.combine t17106 l17106 goal solve17107 solve17108
theorem solve17105 : AffineWireTree.Solves t17105 goal := AffineWireTree.combine t17105 l17105 goal solve17106 solve17123
theorem solve17104 : AffineWireTree.Solves t17104 goal := N17104.conclusion
theorem solve17103 : AffineWireTree.Solves t17103 goal := AffineWireTree.combine t17103 l17103 goal solve17104 solve17105
theorem solve17102 : AffineWireTree.Solves t17102 goal := N17102.conclusion
theorem solve17101 : AffineWireTree.Solves t17101 goal := N17101.conclusion
theorem solve17100 : AffineWireTree.Solves t17100 goal := N17100.conclusion
theorem solve17099 : AffineWireTree.Solves t17099 goal := N17099.conclusion
theorem solve17098 : AffineWireTree.Solves t17098 goal := AffineWireTree.combine t17098 l17098 goal solve17099 solve17100
theorem solve17097 : AffineWireTree.Solves t17097 goal := AffineWireTree.combine t17097 l17097 goal solve17098 solve17101
theorem solve17096 : AffineWireTree.Solves t17096 goal := N17096.conclusion
theorem solve17095 : AffineWireTree.Solves t17095 goal := AffineWireTree.combine t17095 l17095 goal solve17096 solve17097
theorem solve17094 : AffineWireTree.Solves t17094 goal := AffineWireTree.combine t17094 l17094 goal solve17095 solve17102
theorem solve17093 : AffineWireTree.Solves t17093 goal := N17093.conclusion
theorem solve17092 : AffineWireTree.Solves t17092 goal := AffineWireTree.combine t17092 l17092 goal solve17093 solve17094
theorem solve17091 : AffineWireTree.Solves t17091 goal := AffineWireTree.combine t17091 l17091 goal solve17092 solve17103
theorem solve17090 : AffineWireTree.Solves t17090 goal := AffineWireTree.combine t17090 l17090 goal solve17091 solve17124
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
    have v16282 : Valid t16282 x := by
      refine push_valid 38 t15750 ⟨negLinear l15750, true⟩ x v15750 ?_
      change 0 < evalLinear (negLinear l15750) x
      rw [evalLinear_neg, e15750]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e16282 : evalLinear l16282 x = signedMass w 1619 := eval_mask w 1619 l16282 (by decide +kernel)
    have v17056 : Valid t17056 x := by
      refine push_valid 38 t16282 ⟨negLinear l16282, true⟩ x v16282 ?_
      change 0 < evalLinear (negLinear l16282) x
      rw [evalLinear_neg, e16282]
      exact neg_pos.mpr (hneg 1619 (by decide))
    have e17056 : evalLinear l17056 x = signedMass w 3414 := eval_mask w 3414 l17056 (by decide +kernel)
    have v17057 : Valid t17057 x := by
      refine push_valid 38 t17056 ⟨l17056, false⟩ x v17056 ?_
      change 0 ≤ evalLinear l17056 x
      rw [e17056]
      exact hpos 3414 (by decide)
    have e17057 : evalLinear l17057 x = signedMass w 3207 := eval_mask w 3207 l17057 (by decide +kernel)
    have v17089 : Valid t17089 x := by
      refine push_valid 38 t17057 ⟨negLinear l17057, true⟩ x v17057 ?_
      change 0 < evalLinear (negLinear l17057) x
      rw [evalLinear_neg, e17057]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17089 : evalLinear l17089 x = signedMass w 6438 := eval_mask w 6438 l17089 (by decide +kernel)
    have v17090 : Valid t17090 x := by
      refine push_valid 38 t17089 ⟨l17089, false⟩ x v17089 ?_
      change 0 ≤ evalLinear l17089 x
      rw [e17089]
      exact hpos 6438 (by decide)
    exact solve17090 x (fun j => hw.nonneg _) (weights_mass w hw) v17090
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
