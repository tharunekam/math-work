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
def t17131 := AffineClosure.negative t17089 l17089
def l17131 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17132 := AffineClosure.positive t17131 l17131
def l17132 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t17133 := AffineClosure.positive t17132 l17132
def t17134 := AffineClosure.negative t17132 l17132
def l17134 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,1,1,-1,-1]
def t17135 := AffineClosure.positive t17134 l17134
def l17135 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17136 := AffineClosure.positive t17135 l17135
def l17136 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17137 := AffineClosure.positive t17136 l17136
def l17137 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17138 := AffineClosure.positive t17137 l17137
def t17139 := AffineClosure.negative t17137 l17137
def t17140 := AffineClosure.negative t17136 l17136
def l17140 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17141 := AffineClosure.positive t17140 l17140
def l17141 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t17142 := AffineClosure.positive t17141 l17141
def l17142 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17143 := AffineClosure.positive t17142 l17142
def t17144 := AffineClosure.negative t17142 l17142
def l17144 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17145 := AffineClosure.positive t17144 l17144
def t17146 := AffineClosure.negative t17144 l17144
def l17146 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t17147 := AffineClosure.positive t17146 l17146
def l17147 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17148 := AffineClosure.positive t17147 l17147
def t17149 := AffineClosure.negative t17147 l17147
def t17150 := AffineClosure.negative t17146 l17146
def t17151 := AffineClosure.negative t17141 l17141
def l17151 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17152 := AffineClosure.positive t17151 l17151
def t17153 := AffineClosure.negative t17151 l17151
def l17153 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t17154 := AffineClosure.positive t17153 l17153
def l17154 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17155 := AffineClosure.positive t17154 l17154
def t17156 := AffineClosure.negative t17154 l17154
def t17157 := AffineClosure.negative t17153 l17153
def l17157 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t17158 := AffineClosure.positive t17157 l17157
def l17158 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17159 := AffineClosure.positive t17158 l17158
def t17160 := AffineClosure.negative t17158 l17158
def t17161 := AffineClosure.negative t17157 l17157
def l17161 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17162 := AffineClosure.positive t17161 l17161
def t17163 := AffineClosure.negative t17161 l17161
def t17164 := AffineClosure.negative t17140 l17140
def l17164 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17165 := AffineClosure.positive t17164 l17164
def t17166 := AffineClosure.negative t17164 l17164
def l17166 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t17167 := AffineClosure.positive t17166 l17166
def t17168 := AffineClosure.negative t17166 l17166
def l17168 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17169 := AffineClosure.positive t17168 l17168
def t17170 := AffineClosure.negative t17168 l17168
def l17170 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17171 := AffineClosure.positive t17170 l17170
def t17172 := AffineClosure.negative t17170 l17170
def t17173 := AffineClosure.negative t17135 l17135
def l17173 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t17174 := AffineClosure.positive t17173 l17173
def t17175 := AffineClosure.negative t17173 l17173
def l17175 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17176 := AffineClosure.positive t17175 l17175
def l17176 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17177 := AffineClosure.positive t17176 l17176
def t17178 := AffineClosure.negative t17176 l17176
def t17179 := AffineClosure.negative t17175 l17175
def l17179 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t17180 := AffineClosure.positive t17179 l17179
def t17181 := AffineClosure.negative t17179 l17179
def t17182 := AffineClosure.negative t17134 l17134
def l17182 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17183 := AffineClosure.positive t17182 l17182
def l17183 : Linear 13 := ![1,-1,-1,1,1,-1,-1,1,-1,1,1,1,-1]
def t17184 := AffineClosure.positive t17183 l17183
def l17184 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17185 := AffineClosure.positive t17184 l17184
def t17186 := AffineClosure.negative t17184 l17184
def l17186 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17187 := AffineClosure.positive t17186 l17186
def t17188 := AffineClosure.negative t17186 l17186
def l17188 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17189 := AffineClosure.positive t17188 l17188
def t17190 := AffineClosure.negative t17188 l17188
def t17191 := AffineClosure.negative t17183 l17183
def l17191 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17192 := AffineClosure.positive t17191 l17191
def l17192 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17193 := AffineClosure.positive t17192 l17192
def l17193 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t17194 := AffineClosure.positive t17193 l17193
def l17194 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17195 := AffineClosure.positive t17194 l17194
def t17196 := AffineClosure.negative t17194 l17194
def t17197 := AffineClosure.negative t17193 l17193
def l17197 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t17198 := AffineClosure.positive t17197 l17197
def t17199 := AffineClosure.negative t17197 l17197
def t17200 := AffineClosure.negative t17192 l17192
def t17201 := AffineClosure.negative t17191 l17191
def l17201 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17202 := AffineClosure.positive t17201 l17201
def t17203 := AffineClosure.negative t17201 l17201
def t17204 := AffineClosure.negative t17182 l17182
def l17204 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t17205 := AffineClosure.positive t17204 l17204
def t17206 := AffineClosure.negative t17204 l17204
end W113Vega13.C00

namespace W113Vega13.C00.N17133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xea378055001fbd9438fe,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb0d7c19981e0f763d78a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x203723fcd152bd911046,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4bf4a047450728ec987c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x35853c63b7ac24fe1e9a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xc0702dc829578651d022,0x201001010011,[.raw 2 0x3f7ddf5 8 0x137020132020a04]⟩,⟨2,0xcad234f9f01eef05ecc,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x15b245252cb1b07865b4,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x23909b6c1b2814fa3fac,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x13402012d022204]⟩,⟨2,0x18422bc7b1818c3c4be8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x27ba356d86657ea33944,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17133.length) := [(0xc8c2cbfc4874b5caddcc,3,33),(0x1ec5e0925192e4db34c0,10,31),(0x14a83e6afcffc191c3856,13,43),(0x8250c09b92cc65addbc8,13,46),(0xd67a55d3c7180535a700,13,50),(0x2c07a8d6e2fff385d93a,14,54),(0xa2512121d7366a3cce0,15,47),(0x1c59e6cd1af891b5e90fa,15,50),(0x5318276c858831f61dd8,16,31),(0x10fa56d957b99bfea082a,16,43),(0x100a6acbfab3147f7b196,16,47),(0x8b2eb532800d1d200444,16,48),(0x5fdc6cbe7e4f04f3a6e0,16,52),(0x1d946447a55faacb1f1c,17,52),(0x1e77fd6b76f7169681a3c,17,55),(0x9a829cbc22981f29b24c,18,35),(0x22ae8c30bd18148246ba,18,51),(0xde82a0e75c2f2a7e2ec2,18,54),(0x4fc71bc453b33f0b89b0,20,43),(0x91a011e9476fa2b7321c,20,46),(0x5ed94a19e0368af3e138,21,46),(0x434aab8eb6ec08cbe58,22,22),(0x4803ecd24a017dc634bc,22,26),(0x34a324141bbcc30ea0c6c,22,35),(0x2726490c4fbb07d160122,22,50),(0x981fdfce77ac5addb7a8,22,53),(0x4fd30cd93d8d53e8ee88,23,35),(0xde310e58900137ed6fe,23,55),(0x83eebefe02f742c8a65c,24,25),(0x30eae396811f8a9ffc4,24,29),(0x358901b75c9cbc350f2,24,40),(0x34beeed39962ea91f9be,24,43),(0x22afa6f620673164ccb0,24,47),(0x515a52925aafa588b6ee,24,48),(0x357ebf8b3175af9a0f24,24,52),(0x2c5cc43a60af14003966,25,46),(0x18f2b242f53d78ba061b0,25,48),(0x1c4c60be0c33cd76946a,25,55),(0x16136578bfa02a94dc778,26,50),(0x2457de02d8e9dd3a50dac,26,55),(0x3827347233cd9b590f4a,27,43),(0xeca3923c57896601772c,27,55),(0x483ba310755d9f20c8e,28,55),(0x226553d8ec26a7e6d4508,29,36),(0x4bdf5814fbf9222562d2,29,47),(0xb34f4d0e431d56958df4,29,53),(0x9fae04d8eaa6a8f92bfc,29,55),(0x1da66a088fde23a9e24c,31,34),(0x6ab034d8932627638900,31,35),(0xb9fc061282e39b34be14,31,48),(0xe7bb3ac56f2ddd3be430,31,51),(0x71bdf6ec91ee8572529c,32,32),(0x1c875f0ddeefcddcfb700,32,46),(0x1a0285ea42d4deca28f8,32,49),(0x125f2dd9b3818e342b29e,32,50),(0x1469d3482b78afb0eba8a,32,52),(0x1150d1b0700e641823f6c,33,36),(0x91e90ff80c405d352726,35,46),(0x4b69c6fe5c3c4f69ca54,36,38),(0x163845531d4d9417943a,36,39),(0x8000fb4e39985dcd5a7e,36,40),(0x78c5c0465d322b929ca,36,41),(0xa2b8f912a08ff218dec,36,42),(0x38a76d62c473dbc916c,38,46),(0x111ac0350b7fcdd8f59b,38,55),(0x1244b23c48d3ce7c929,39,43),(0x12f79a81e6277a01ce40,39,52),(0x1561c66e2b8f4bd08daf,39,55),(0x13f646a1c2368768c2ca,40,53),(0xd49ee28dc3ce8fe24ef,40,54),(0x2bff4b6a5097416a9eb7,40,55),(0x8dc563c9eac12986c97,41,43),(0x9bfb52caad9c631faa6,41,47),(0x250a3b4c524ceaf09cf,41,48),(0x2696ce7915aff15366e,41,53),(0x323e6b62f083d88b1ec,42,51),(0x1276b85d0955b46d8d7d3,46,51),(0x116f2695a6c2d79403680,49,49),(0x1b9d12650e8c35ae7af27,50,51),(0xe548288d0d642df5e70e,53,53),(0xc29b7167caa29f1dcb,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17133

namespace W113Vega13.C00.N17138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x54e919298f77ad098cb62,0x1001010121110,[.raw 2 0x1f77757 10 0x1390203020106012f02]⟩,⟨2,0x1f8e99bb8a8158f2d4a65c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013702]⟩,⟨2,0x8e921052db03aa2ed3f96,0x1102001010011,[.raw 2 0x17fddf5 8 0x13b020138020704]⟩,⟨2,0xb8a759fca378d78b8407e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0xb767f8f066b0a69cd360e,0x1000200111100,[.raw 2 0x1fff55f 17 0x13a0205350f32052e0a2b021e081d0f0d]⟩,⟨2,0x6919adaade9ced5accb3e,0x1000100111200,[.raw 2 0x1fdf57f 34 0x13a02193b19386435193301962e642d032702261421141d0a1b3c0e01c80b02de1b]⟩,⟨2,0x3f2ebe5efb901ae2ee682,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0xf7956f53870b2c7daa396,0x1001010101112,[.raw 2 0x1f77757 29 0x373b373a323637326e2e052b01270a1f34160a1201aa0301d717012f02]⟩,⟨2,0x42e55dcb5c72e3f0ea9b8,0x2100100111100,[.raw 2 0x37df55f 8 0x13a020b04012b02]⟩,⟨2,0x4707b7e0169c7f3e498f6,0x110101010002,[.raw 2 0x35dddff 29 0x12f02373b373a323637326e2e052b01270a1f34160a1201aa0301d717]⟩,⟨2,0x537c2445da1c0e05176c2,0x110101011002,[.raw 2 0x35ddd7f 31 0x12f020304553b5a3a5532503001af2e142b032a0a230a221c191c1602ca17]⟩,⟨2,0xe6743ff77d0205904ddde,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013b02]⟩,⟨2,0xaf6940851e504595dd1ac,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013801360132020108]⟩,⟨2,0xb1659335faafab961eeda,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,0x2701f7f66922aed85fb3e,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020104012f020304]⟩,⟨2,0x29432b4daa64b02622892,0x1001010100112,[.raw 2 0x1f777d7 31 0x553b5a3a5532503001af2e142b032a0a230a221c191c1602ca17012f020304]⟩,⟨2,0x72329fc425828e11f7a0a,0x1001010110200,[.raw 2 0x1f775ff 14 0x13902013b0138012d022402030a]⟩,⟨2,0x1e4f173bb68945babd86,0x1002011010011,[.raw 2 0x1ff5df5 8 0x136020138020b04]⟩,⟨2,0x2f3536c0cfd6d325e2f0e,0x110101001211,[.raw 2 0x35ddf75 14 0x13b0138012d022402030a013902]⟩,⟨2,0x265fc037ba5d5d800e2b2,0x112100101100,[.raw 2 0x35df75f 8 0x138020b04013602]⟩,⟨2,0xcae30ebe43efe18a7b9ca,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17138.length) := [(0x411a4ed76370e774edab64,1,31),(0xb6d8953e535860bb1a6a0,1,39),(0x1209ea0ad784bc14897fc6,3,38),(0x465e67ac41999fb4b7aa8,3,40),(0x17293956c901481f53305c,13,46),(0x15d25cda570440989a2196,13,50),(0xb22fd4623c281d97a98404,14,35),(0x54db64d6b2135f413a10c,15,43),(0x27c08c795e07592b583162,16,43),(0x9af6923ec68df0c17caec,16,46),(0x56ee3ff4147e636608a73e,16,50),(0x8fa63cc5434bfd34f16be,16,53),(0x3a37b883829574971a5c8,16,56),(0x418fab4557616e399911b0,16,58),(0x9778fdba0d5bebfe492fac,18,35),(0x3478b1484005294f4be0e2,20,43),(0x70a6a6e4ecb1bf1c12c1a,20,46),(0x21c274538f3231eb17df42,20,53),(0x43913aae2c53305a6984b8,20,56),(0xd7f2bc0afe098ef94bd3a,20,58),(0x1a1d62372d372c2c405528,21,46),(0x12517b2d0e151242d08720,24,25),(0xc7ddf95a2c3cc63c9cdc8,24,35),(0x2ace672b1c567aa9db657e,24,58),(0x947a727e65ab64f966520,25,56),(0x13d1c75b002ceb18129d54,25,57),(0x338ffa6f29606110e68340,25,59),(0x3c8f7d45893dd20a51e258,26,35),(0x4c4281bd168710d454ab6e,26,50),(0x59bd9cfac0fc896ca3b918,28,36),(0xc4a6bd2d12cf31cf1238e,29,43),(0x21adb32abdefcb9a5149f4,29,47),(0x14dc1fb270fafa0061f08e,29,49),(0x2334aadeb0369bdb8f6c9c,29,50),(0xcdfa4ab6fd7888957f72,29,52),(0x32cdf28eaa8b132f8e838,30,31),(0x47fde907045a74b0db8116,30,46),(0x38d900cac7b3061fdf12d6,30,59),(0x32a1f0173f231c5e347458,31,35),(0x315ffb9ec9fe1393451970,31,45),(0x1ecaa813bf52ef1a324892,31,59),(0x4e6d20ba579f354d8d8dc,32,36),(0x3529367c499fb7a250b96,35,40),(0xaa602f0a68ac2ea6ba1c,35,42),(0xaef8be7a3d67bdccd5fec,35,50),(0x50089c3dea4a1544cf754,36,38),(0x2aebe107a0ecda4d7ed42,36,42),(0xce07a87cc8807813c00164,36,56),(0x8c2df260ca0ef67f7b44,38,46),(0x2cf0ff2362601537bf16f,39,46),(0x1c68a53112b97b44d719a,39,49),(0x564d9e988bc4afb1dbac4,39,51),(0xe47a9db8f124d7af8f9d,39,53),(0xee1ece3133c0d5bf3c64,39,54),(0x4fcc1096fa1a98034702,39,58),(0x3580328d73be95e2678bd,40,53),(0x4d705d80e765345517026,41,53),(0x28209c55783fa6d5940d6,41,58),(0x298832911984c776cf10d3,43,48),(0x58b6fcc19908be75fb5ac4,43,51),(0x150a0512d299a9fa4f38ae,43,57),(0x14346f4c815ae7df33256e,44,59),(0x5912c5c9b4ff97073b1ca,46,51),(0x39c1ed77f8985aceb79600,46,54),(0x4d03b18642475e88fad027,46,57),(0x3313aed5e623b0493073fb,47,47),(0x519428a2022098d18c8803,49,49),(0x8a40bb3d9ddf8712234cb,49,52),(0xc135399ed4b1ebd3d727d2,50,51),(0xcb650a21e13beda6001d7,55,56),(0xc5a095ce8860a746fbece3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17138

namespace W113Vega13.C00.N17139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,85904,0x1000100111200,[.raw 2 0x1fdf57f 35 0x13a021938019635323301c82e7d2d0427012614211e1d0a1b0a115a0e02ac0b03db1b]⟩,⟨2,45139,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x202af,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,18929,0x1000200111100,[.raw 2 0x1fff55f 17 0x13a0205350f32052e0a2b021e081d0f0d]⟩,⟨2,58757,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,17909,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040139020304]⟩,⟨2,45317,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,66083,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020104012f020304]⟩,⟨2,28860,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,0x1ac33,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0131012b06012d020304]⟩,⟨2,8970,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,10582,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0x3d818,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020136020b04]⟩,⟨2,48526,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,40055,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013b02]⟩,⟨2,31660,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13002240223060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17139.length) := [(3481,0,0),(7663,0,1),(7741,0,2),(7701,0,3),(7406,0,4),(7553,0,5),(8182,0,6),(7011,0,7),(8217,0,8),(7999,0,9),(8071,0,10),(7498,0,11),(7318,0,12),(3279,1,1),(6623,1,2),(7673,1,3),(8095,1,4),(7951,1,5),(7779,1,6),(8113,1,7),(7700,1,8),(8244,1,9),(7396,1,10),(7315,1,11),(7604,1,12),(0x41a5b,1,29),(0x69684,1,46),(0x2ea3e,1,50),(0xc6ab5,1,54),(2977,2,2),(7651,2,3),(8439,2,4),(8054,2,5),(7411,2,6),(8306,2,7),(7815,2,8),(8441,2,9),(7310,2,10),(7439,2,11),(7705,2,12),(3813,3,3),(7645,3,4),(7651,3,5),(7630,3,6),(7631,3,7),(7611,3,8),(7641,3,9),(7643,3,10),(7625,3,11),(7639,3,12),(0x7062f,3,16),(0x3cf29,3,19),(0x3b20c,3,20),(0x5fd86,3,24),(0x63fb7,3,26),(0x380bf,3,28),(0x11fd75,3,37),(80990,3,46),(0x57433,3,49),(12643,3,56),(3602,4,4),(7269,4,5),(8066,4,6),(7337,4,7),(7963,4,8),(7301,4,9),(7943,4,10),(7494,4,11),(7268,4,12),(3643,5,5),(7939,5,6),(7986,5,7),(8271,5,8),(7239,5,9),(7648,5,10),(7209,5,11),(7093,5,12),(3484,6,6),(7581,6,7),(6803,6,8),(7623,6,9),(7423,6,10),(8292,6,11),(8356,6,12),(2886,7,7),(6659,7,8),(8253,7,9),(8582,7,10),(8609,7,11),(8423,7,12),(2739,8,8),(7958,8,9),(7824,8,10),(9033,8,11),(9206,8,12),(3365,9,9),(7382,9,10),(7431,9,11),(7348,9,12),(3537,10,10),(7313,10,11),(7519,10,12),(3247,11,11),(6542,11,12),(14403,11,39),(36205,11,43),(0x19fe5,11,54),(3223,12,12),(0x83bec,14,35),(0x42ee7,16,58),(11162,17,58),(0xc2fdc,18,35),(20860,18,59),(0x2c053,24,58),(0x1889c,25,29),(0x8e888,25,58),(0x11fb28,29,35),(0x44e1b,29,36),(0x24722,29,59),(52076,30,46),(77229,30,50),(0xc8368,34,49),(0x4f2bd,34,54),(0x14bf69,34,58),(0xcfb71,35,46),(0x3611e1,35,50),(0x44098d,35,54),(0x239e43,36,36),(0x3b258,36,49),(0x374324,36,56),(21565,39,45),(41118,39,46),(5155,39,47),(5506,39,48),(11707,39,50),(5785,39,53),(4386,39,56),(0x309ab,43,51),(0x13356e,43,57),(0x34da1,45,46),(0x19e3c,45,50),(0x65a1f,46,46),(0x773b7,46,50),(64634,46,54),(0x9221b,46,57),(9458,46,58),(0x77d8b,46,59),(0x87afe,49,49),(35951,49,52),(0x1aff4,49,56),(0xf0ff0,49,58),(0xb4f3a,50,51),(0x4c2dd,50,54),(0xd1e01,50,57),(0x8c048,50,58),(0x568ef,50,59),(0x39fe5,56,56),(0x1d8e4,56,59),(0x5be32,58,58),(0x1b50d,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13031,![1,2,-2,0,2,2,-3,-2,-3,1,0,4,4]),(11,![7,21,-18,0,18,17,-35,-23,-28,11,3,40,36]),(678,![35,14,18,0,2,-8,-19,38,-12,-40,-24,3,5]),(533,![1,-11,-28,0,8,-7,6,36,40,-1,-15,-27,-25]),(596,![16,-37,-40,0,26,19,-14,11,-31,21,-11,9,22]),(64832,![3,-3,-1,0,-1,0,-2,-2,1,-2,4,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t17139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17139

namespace W113Vega13.C00.N17143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,72801,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,45479,0x1021010101110,[.raw 2 0x1f77757 21 0x13d013b013901380134012b022302010211012f02]⟩,⟨2,0x220ec,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,13114,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,27861,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02013d013b013901380134012b022302010211]⟩,⟨2,27375,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x1d3f4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,9608,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x266aa,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,77770,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,37962,0x110210000111,[.raw 2 0x35f7fd5 27 0x373d0a3b053314322330412f322e1e2406130210020d5a17013402]⟩,⟨2,79078,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,53933,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,6267,0x1110010001112,[.raw 2 0x15f7f57 10 0x13b020134012f012e06]⟩,⟨2,66978,0x110210001110,[.raw 2 0x35f7f57 12 0x13d020134012f012e020c08]⟩,⟨2,40698,0x110120101100,[.raw 2 0x35df75f 33 0x7d3d0f3a0f39283828370a3550320a31412f2d2e02280182230e2001c31b013602]⟩,⟨2,24426,0x1001021010011,[.raw 2 0x1f7ddf5 33 0x136027d3d0f3a0f39283828370a3550320a31412f2d2e02280182230e2001c31b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17143.length) := [(10162,0,0),(20890,0,1),(20751,0,2),(19585,0,3),(19954,0,4),(20236,0,5),(20499,0,6),(19526,0,7),(19788,0,8),(19942,0,9),(20041,0,10),(20703,0,11),(20556,0,12),(9425,1,1),(19483,1,2),(20183,1,3),(19868,1,4),(20368,1,5),(20081,1,6),(21388,1,7),(20044,1,8),(19280,1,9),(20927,1,10),(18899,1,11),(19592,1,12),(0x24976,1,44),(0x230372,1,50),(9474,2,2),(19912,2,3),(20459,2,4),(20264,2,5),(19000,2,6),(21093,2,7),(20632,2,8),(19895,2,9),(20422,2,10),(19576,2,11),(20015,2,12),(0x37f9d1,2,35),(0x6c84f,3,3),(20621,3,4),(19950,3,5),(19832,3,6),(20041,3,7),(20537,3,8),(20920,3,9),(19772,3,10),(20404,3,11),(20111,3,12),(0x78b12a,3,35),(0x28e0b,3,36),(0x79f76,3,47),(0x178d8c,3,50),(82395,3,53),(0x75ee1,3,55),(0xa68d8,3,56),(0x9ba9b,3,57),(10028,4,4),(20089,4,5),(20729,4,6),(20234,4,7),(19955,4,8),(20118,4,9),(20191,4,10),(19911,4,11),(19942,4,12),(10103,5,5),(20119,5,6),(20078,5,7),(20104,5,8),(20100,5,9),(20125,5,10),(20309,5,11),(20346,5,12),(9337,6,6),(20619,6,7),(20855,6,8),(20343,6,9),(20092,6,10),(20208,6,11),(20227,6,12),(9431,7,7),(20024,7,8),(20778,7,9),(19465,7,10),(21371,7,11),(20742,7,12),(9971,8,8),(20230,8,9),(20201,8,10),(20041,8,11),(19996,8,12),(10125,9,9),(20425,9,10),(19413,9,11),(19578,9,12),(9925,10,10),(20850,10,11),(20555,10,12),(9457,11,11),(19585,11,12),(9982,12,12),(0x8c78a,12,46),(0x64bef,12,50),(0x336f5,14,35),(53564,14,60),(86580,17,35),(40596,18,57),(67904,21,60),(0x2ba7f,24,60),(0x38177,29,47),(46117,29,61),(0x40a1a,31,35),(98727,31,61),(0x24567,32,60),(0x539af,33,60),(0x531b4,33,61),(0x99076,34,43),(0x41b21,34,50),(0xe20c3,34,54),(0x26d5ae,35,46),(0x1337cd,35,48),(0xb5c76,35,50),(0x165e70,35,56),(0x8c2b3,35,59),(0x123c7a,36,61),(14349,38,60),(0xeb625,43,43),(0x89f30,43,46),(0x5724f,43,54),(0xaeb55,43,59),(0x9d573,43,61),(0xadf4c,45,61),(0x40da0,46,51),(0x717e8,46,57),(0x997c8,46,61),(18791,47,47),(0x486bc,47,56),(0x19125,47,61),(0x3b916,48,50),(0x88967,48,54),(0x11bf61,48,61),(61403,49,51),(31419,49,52),(0x5c9e6,49,56),(0x14f489,50,56),(0x16ff56,50,59),(64638,51,58),(0x1d8fe,51,60),(0x2b2b1,53,59),(0x36e1e,53,60),(0x92a9c,54,59),(1731,55,60),(98891,56,60),(0x5290a,56,61),(0x6cfff,57,58),(0x2003e,57,59),(0x152e42,57,60),(19877,59,59),(0x31b7c,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(865,![18,-40,-28,6,-2,4,-13,40,4,-19,20,-37,-18]),(571,![5,10,-26,-13,17,-2,-40,1,19,11,-8,13,8]),(860,![13,-4,0,24,40,-5,4,14,-28,-24,-23,12,23]),(443,![30,14,6,-40,-14,11,-2,-1,-12,-32,9,3,15])]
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
theorem conclusion : AffineWireTree.Solves t17143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17143

namespace W113Vega13.C00.N17145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x59987e4126077d9a1cda0a,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013c020904]⟩,⟨2,0x6c8e19bc3e87ab78703e92,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013e0139012b022202030a]⟩,⟨2,0x116f060458c22db2123cf0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x59c07527da8b1bf9d56918,0x111021000011,[.raw 2 0x357dff5 10 0x13a0201390224020306]⟩,⟨2,0x1dfde1cefcfd91ef8bd5b4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,0xa3655e12e3993c3d3fc0,0x1021010101110,[.raw 2 0x1f77757 14 0x13e0139012b022202030a012f02]⟩,⟨2,0x1226db34dab9ddd2514774,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x268b7de5bd0b2bbdbdc8ce,0x110102001110,[.raw 2 0x35dff57 30 0x13e025a3d50390f3514320a2f052e462d052c0a2b032826191c17028419]⟩,⟨2,0x5329d29f915655b2748124,0x110101001210,[.raw 2 0x35ddf77 23 0x13e020a3d053b05390a2f0a2e021a0418020f020e1413]⟩,⟨2,0x70c4ce7f968f134459a92,0x110101001120,[.raw 2 0x35ddf5f 8 0x13e020136022204]⟩,⟨2,0x337b2dd3ec2d558ad130f6,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0xe706cf93cd38642cd3c5c,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013e0139012f022202030a]⟩,⟨2,0x279e46528311172e85ad80,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1e78cac0bc3a18a00ae812,0x1021010100110,[.raw 2 0x1f777d7 14 0x13e0139012b022208012f020304]⟩,⟨2,0x265daa1c282eaa0aff4870,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013e02]⟩,⟨2,0x8b8144e5073019c217692,0x1000210101110,[.raw 2 0x1ff7757 21 0x13c0205390538053505320a2f061d0212020e1411]⟩,⟨2,0x14ce93dcd53816df9ee844,0x120100111100,[.raw 2 0x37df55f 14 0x13e0139012f022202030a012b02]⟩,⟨2,0x11f212abcb01553091ab7e,0x110100121100,[.raw 2 0x35df75f 14 0x13e0139012f022202030a013602]⟩,⟨2,0x225920a150f5d0c1123acc,0x110110201110,[.raw 2 0x35d7f57 19 0x13e013c013a0135013301320422020f013d02]⟩,⟨2,0x514a8e607ab48e07e511c6,0x1100210101100,[.raw 2 0x17f775f 12 0x1320201380136012f020108]⟩,⟨2,0x57206afdf4d6ece75a1a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x4926d01e64499ec566a8c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x259696347620b2a0de1e,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013b02]⟩,⟨2,0x2e68cf82310ae65bd01ca,0x1001010100211,[.raw 2 0x1f777f5 14 0x12e020c04013e0139012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17145.length) := [(0x704905b3590eb0adc9e60,3,38),(0x6044f940a72debc64020a,3,40),(0x461913f1faa14ffcfaebc,13,18),(0x1da90ccbd42adf366f09fc,13,29),(0x308d13e617c8df608a1ed4,13,46),(0xd396a3b13d01fe931dc56e,13,50),(0x24339a827b81771677b1c8,13,58),(0x76a508c84841c45265ece8,14,35),(0x485e32ea6a6a61256154d0,15,50),(0xa45d1c2a3a8a5f196e3248,15,60),(0x222f01c0b775217ef87408,16,46),(0x2243109ed6a0498b10e05e,16,54),(0xdb5b2071e856fd69c8ea0,18,59),(0x11512483ce60b10bd2f2972,19,57),(0x61112e2758df7c09950882,19,59),(0x3c4315bb91ad62fc6adbc,19,61),(0x11d76c1cefdd11e0a52f590,19,62),(0x203c24b22f777ce3e8e38a,20,46),(0xc892e06e2c6ef0c64f49ba,20,50),(0x7606772a2c3ededb7e99f4,22,35),(0x38608c9b9f9ae0f631a754,22,50),(0x873fe40f74b5b15f5a366a,22,57),(0x1cf9d8b6518cf5cbacffea,22,61),(0x8747dfefec287ee37c4ac8,24,34),(0xcf7a8d5d479f587a7bf7c,25,56),(0xa9c8b87d1e811ea3114bd0,26,35),(0x1cd8fd0ec997ead0a8a2f0,26,50),(0x57714eb16663dc72a6702,26,57),(0xa0e498851931a9ebc8bce2,26,61),(0xca1a7e2c19b6f4f4679906,29,49),(0x1797c87b1a9e30920d92d8,29,54),(0x22387b1b36d154ae011728,30,56),(0x12edc330a92e3380b317808,31,35),(0x3f9ae68f7ed3a3bec0a116,31,56),(0x64a5097c6ce65ab775124c,31,59),(0x13010fbab2fa666e92470c,31,62),(0xc66dbb242e15f315545c12,33,47),(0x537e14329f93e9a322bb26,33,59),(0x5a789299a15ff7ca5f46ce,33,62),(0x7f1525f3f4a959b6479a8,34,38),(0x34b3248f1010626b9dbd48,35,42),(0x1ca06eee0a1a0c88aa3db8,38,50),(0x72b584299939c21d691e4,38,60),(0x10828966f969bd0ac41ee,38,61),(0x3026f331e4369238bcfe27,39,43),(0x10ca0e57707278ef2dd4d1,39,46),(0x2a62008e44eb9713061a47,39,62),(0x63c8336dddd4ad6b4b03f,40,47),(0x6549f5a3fa9720dac5c17,40,53),(0xac9abe4a137c27832d4e2,40,61),(0x2138e8b1e972b7c3f78bff,41,61),(0xa160c8d1b01baab8fcb1,42,43),(0x121aa88ef8204804b8d92e,42,62),(0xd4efca36bf6e03921f3022,43,43),(0x34c218a4accc2ae70ebfc5,43,46),(0x310f6cfcd09b2c2f9851f9,43,58),(0xa329eeaa2b063253c34ea8,45,59),(0x14328644dd0fba0d853fb1f,46,57),(0xed9087d615fb6ad653f2d,47,47),(0x44e10d073ae713634bdf93,49,52),(0x93cec113ae66eb6884fa21,50,52),(0xc568432c79f09e1f67a762,50,53),(0x32616f042e06a1f7b4c92a,53,56),(0xa03cea9bff16a243ce923f,55,55),(0x1a03aafee0b7de2a907767a,55,56),(0x3aa53d6f949f4b0b860cf6f,57,60),(0x33fcec6bd60aeb241367c5,58,58),(0x1d25d7c2ceb70fc61682d3a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17145

namespace W113Vega13.C00.N17148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2d102738d5288c2daaa50172,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,0x4e29e8ad44039c3dc7bfb46,0x1001010100112,[.raw 2 0x1f777d7 26 0x1e403c3d1e3c1e323c305a2e012a0a1a0c1001af13012f020304]⟩,⟨2,0x1392d0ede2af78d5a2625e32,0x1001010101112,[.raw 2 0x1f77757 23 0xa40053d053c05320a2e021f0218061614031913012f02]⟩,⟨2,0xbfdcfc32d27fb444b49bf32,0x1001210101110,[.raw 2 0x1f77757 30 0x3c40783c233a2338192e02270a1f0a1d0a1a221814140a1201c319012f02]⟩,⟨2,0x420b2a5cb7b69d17b907ab52,0x110201010001,[.raw 2 0x35fddfd 30 0x12f023c40783c233a2338192e02270a1f0a1d0a1a221814140a1201c319]⟩,⟨2,0xae90a6f96ae3e1c562ed65e,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f020304013c0131013006]⟩,⟨2,0x1936ee36aaaf0b47b1ea068,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,0x51cad8d51d9addae9f98a34c,0x1001010110002,[.raw 2 0x1f775ff 14 0x13e0201400138012d022402030a]⟩,⟨2,0x15931da30445e0a3e819c012,0x110101000211,[.raw 2 0x35ddff5 14 0x1400138012d0224080139020304]⟩,⟨2,0x945250a0747dfb560a83214,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,0x12bce3decb9e3e115b17ab9e,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x197db3a4f7a2a59b50c5985c,0x2101001010011,[.raw 2 0x377ddf5 6 0x14002013702]⟩,⟨2,0x31cef1f4a688d19e51c0124e,0x1101001010012,[.raw 2 0x177ddf7 31 0x14002143e053d0f3b1e3805370f350532052f0f2e462414230220081f2d1b]⟩,⟨2,0x10134662b2dfea94b3dc8ab0,0x1001010120001,[.raw 2 0x1f777fd 8 0x13e020133020304]⟩,⟨2,0x120044c43361a877e62abe9c,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013e02]⟩,⟨2,0x17f89423a9e27ee94e816de,0x1002100110100,[.raw 2 0x1fdf5df 14 0x14001390138022408013a020304]⟩,⟨2,0x26141d7f76f906e337337ca,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013a02]⟩,⟨2,0x1bcb9d37dca29c1eaad462be,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xdd438c8cf415d948131c0b6,0x10110101102,[.raw 2 0x3dd775f 31 0x143e053d0f3b1e3805370f350532052f0f2e462414230220081f2d1b014002]⟩,⟨2,0xf5928ed02fbc3036deb1632,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201380136012c06]⟩,⟨2,0x3a356fefdb07aca24f124b0,0x1110010001112,[.raw 2 0x15f7f57 10 0x13b020134012f012e06]⟩,⟨2,0x215bca1387ab206bfd3d0a2c,0x112011000011,[.raw 2 0x35f5ff5 6 0x13a02013f02]⟩,⟨2,0x14e36e9bb3975921c862beee,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3a3a8742600b9ef355e5b08,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0xa2f2d35159984fbf61898c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1f5eb7ede8ae0dc9a9b12a8,0x111201000011,[.raw 2 0x357dff5 16 0x140013a013802240801390224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17148.length) := [(0x1207e6a512653cc559ef7842,3,38),(0x282143b833b3470559eaa084,13,50),(0x28416927240e3a4aac152cc,14,60),(0x1bb783de085c49d945b143e0,15,50),(0x484952be6be0837c286c7796,15,56),(0x5791c0d62d76581ef9b49bfc,15,61),(0x36daca30263aa5428f23e662,17,60),(0x16c37d0b7f2276c09891a7b6,17,64),(0x7102f4d2d2298d7bf45935f0,18,51),(0x509a84bbad224ee185148e48,18,53),(0xb3968ffb468874a0a86933d8,20,60),(0x59aa27f13e0e14c952539e6,22,53),(0x3ce52291c74a61153f1b5966,24,52),(0x5e70d83e6e4c82bedf5400b2,24,56),(0xac8d162ed8b5754823466ca0,24,60),(0x453688f1765bed4c72871490,24,61),(0x1d10ca14ddf9363bf0549ef8,25,35),(0x1f860e3379b7a4b346991d2e,25,46),(0x4e518091b18a2d512366e588,25,64),(0xa140d3e643c1480192c85834,26,35),(0x797c4154b89b6ff606fa582e,26,50),(0x18e10ea7035e1d74af697d76,26,60),(0x215952109b9467dcb3a7f918,26,61),(0x11b46d0432194f32b5729a66,26,64),(0x3da17d64bc8d31891b65c35a,27,47),(0x3017ec73c8684d6fb435fea,29,39),(0x148037f89e0ea5166cd099ba,29,43),(0x362d59f640f2ea364f116e1a,29,47),(0x49379530bc33a5c2869f39fc,29,50),(0x3c7b41fe5f06e7c099a5fa56,29,52),(0x8f4f3536c08bf438097c2b90,29,61),(0x9056dfaaf16c62cf8308b300,30,35),(0x700c758c9fe97640110789cc,30,56),(0x9d2e8cfc12547dc07b0b115a,31,47),(0x3b61c02cc7b3ef1ccb82dfac,31,56),(0x98b6bb20cafc1c1581c6ca50,31,59),(0x39959de58aee0c2a94fa6036,32,44),(0x57ce2caa44e6bded11d9fece,32,50),(0x650b90088837215d8658634e,32,64),(0x185cd856476a109a600238a0,33,33),(0x277253cf0fcdff84fcf111fa,33,64),(0x862bf03971238078dcb1716,35,38),(0x19bc308e9a50d7a0badc94fa,35,40),(0x127dcdec0097e5529cf2a3b0,35,42),(0xab2a83174e620dc7323dbf8,38,56),(0x21a56e70b6473456da1e33fc,38,60),(0x9a2c56e94f699706449c233,39,46),(0xa82daeaddfaef8237c50a6,39,47),(0x7b444d90d5407d327ec46c1,39,51),(0xc65f8307bb7748b8ec0f808,39,54),(0x1a6a4873796268a2db07fedd,39,58),(0x52bba7690a979ade264d624,40,47),(0x56bb6896d752d8ffd0ea181,40,53),(0x151dcc8243575391d054d0c7,40,62),(0xdc03c240c972b134869c41,41,43),(0x496aa1fc7d7c44af64fac70,42,53),(0x83b70d7de6ead44a6a76854,42,60),(0x117e26118886bf9937a240101,43,48),(0x405ffd8726576f60eb684d41,43,58),(0x5cf0cdc1c5ae76bf5b0f0f4,45,45),(0x2461c74a560ef35ef426fe51,45,46),(0x6668bf120095c187656f5128,45,58),(0xd5b14e42d2a72b8b454719f2,46,57),(0xcecdb0f5b35fe8b4582a246a,51,56),(0xa957e17050528594d1ec1f2b,53,56),(0x95a1986c5cc123ae42085c46,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17148

namespace W113Vega13.C00.N17149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1dc59,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,3231,0x1001210101110,[.raw 2 0x1f77757 31 0x143f0a3e323c053b0a3605320a30192e02270e1d081802123c03551b012f02]⟩,⟨2,14761,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x3794e,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,27341,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,31458,0x10110201100,[.raw 2 0x3dd7f5f 12 0x14002013d013b0131020108]⟩,⟨2,87397,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,55568,0x112011000011,[.raw 2 0x35f5ff5 6 0x13a02013f02]⟩,⟨2,61809,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013a02]⟩,⟨2,15059,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,15738,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201380136012c06]⟩,⟨2,0x1932c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,3457,0x1001010120001,[.raw 2 0x1f777fd 8 0x13e020133020304]⟩,⟨2,3125,0x110110201110,[.raw 2 0x35d7f57 21 0x140013c013b013a01330131022202030211013d02]⟩,⟨2,57730,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02143f0a3e323c053b0a3605320a30192e02270e1d081802123c03551b]⟩,⟨2,2971,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a6d9,0x10120101100,[.raw 2 0x3ddf75f 10 0x14002013b0136013106]⟩,⟨2,59287,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17149.length) := [(3997,0,0),(7515,0,1),(7105,0,2),(7650,0,3),(8088,0,4),(7982,0,5),(7199,0,6),(8028,0,7),(8240,0,8),(7557,0,9),(7786,0,10),(7594,0,11),(7457,0,12),(4252,1,1),(8738,1,2),(7529,1,3),(7327,1,4),(7363,1,5),(8062,1,6),(7901,1,7),(7175,1,8),(8446,1,9),(7845,1,10),(7779,1,11),(7516,1,12),(5208,1,39),(0x1b9913,1,50),(4720,2,2),(7533,2,3),(7999,2,4),(7433,2,5),(8330,2,6),(7151,2,7),(7077,2,8),(8712,2,9),(7001,2,10),(8263,2,11),(7812,2,12),(0x260060,2,60),(0x2aeb01,3,3),(8582,3,4),(8111,3,5),(7527,3,6),(7368,3,7),(8252,3,8),(7608,3,9),(7194,3,10),(8010,3,11),(7873,3,12),(0x1e69e,3,32),(0x8b07e0,3,35),(0x2c67df,3,36),(0x426ce,3,50),(0x1b6b09,3,52),(0x26d5c9,3,57),(0x1e84b0,3,59),(0x29f69b,3,61),(0xdff37,3,63),(0xf7185,3,64),(3291,4,4),(7665,4,5),(9049,4,6),(7598,4,7),(7131,4,8),(7225,4,9),(8524,4,10),(7868,4,11),(9013,4,12),(3958,5,5),(7963,5,6),(7702,5,7),(7872,5,8),(7351,5,9),(8004,5,10),(7772,5,11),(8155,5,12),(3826,6,6),(6975,6,7),(8043,6,8),(8178,6,9),(6509,6,10),(8343,6,11),(7820,6,12),(4299,7,7),(8070,7,8),(7871,7,9),(8306,7,10),(7260,7,11),(6817,7,12),(3910,8,8),(7105,8,9),(8526,8,10),(7570,8,11),(8265,8,12),(4194,9,9),(7947,9,10),(7785,9,11),(7632,9,12),(3783,10,10),(7454,10,11),(6723,10,12),(4067,11,11),(8359,11,12),(4084,12,12),(6545,12,54),(0x102db1,14,35),(91230,16,46),(0x4fb0c,17,35),(0x4ad65,17,60),(52336,20,60),(20479,24,47),(27717,24,60),(73966,32,60),(0x6b8d9,33,60),(0xab7c1,34,50),(0xd44f7,34,54),(0x2689ea,35,46),(0x5a85c,35,48),(0x1ce13e,35,50),(0x99871,35,54),(0x7e5f6,35,59),(0x49448,35,61),(0x2cea6,36,56),(10856,39,46),(15280,39,58),(0x63487,43,43),(86140,43,45),(35447,43,54),(0x4a9d3,43,58),(0x5d737,43,59),(0x6b4d3,45,56),(0xa6fd5,45,59),(77952,46,51),(0x468d3,46,52),(51117,46,57),(78026,47,62),(0x7ed9f,48,60),(0x6c90f,49,52),(0x85ee3,49,61),(0xfc8a6,50,56),(27179,50,57),(0x142bc3,50,59),(0x2029e,51,60),(0xb574a,52,60),(44316,52,61),(0x2f83d,53,59),(0x9473a,53,60),(0x127320,54,59),(0x702a5,54,62),(56638,56,60),(0x3c1bc,56,64),(0x8dec9,57,58),(0x1a026a,57,60),(0xc478b,57,61),(0x5ae0f,57,62),(18466,58,59),(0x8ddeb,60,60),(51769,62,64),(0x4322e,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(970,![16,-18,-40,1,-5,7,-21,21,18,-18,20,-15,-11]),(34844,![1,-1,0,2,-4,-1,3,1,-2,-1,3,0,2]),(54,![10,-6,5,16,-40,-8,28,6,-20,-10,29,-4,21]),(338,![3,-32,-16,23,23,17,18,-33,15,-30,-18,18,40])]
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
theorem conclusion : AffineWireTree.Solves t17149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17149

namespace W113Vega13.C00.N17150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xccfcdf65ecd912c233bfa,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,0x386886749c387c7f81562c,0x11021000011,[.raw 2 0x3d7dff5 12 0x13f01380136060132020404]⟩,⟨2,0xedf22c14a14a2a3e286e2,0x11012000011,[.raw 2 0x3d77ff5 14 0x13f0138013606013b0134012c06]⟩,⟨2,0x2615fd1cfdc3f4f1c7952,0x111021000011,[.raw 2 0x357dff5 10 0x13a0201390224020306]⟩,⟨2,0x5f09e634eae99a2689822,0x1021010100110,[.raw 2 0x1f777d7 16 0x13f01390138020c02010a012f020304]⟩,⟨2,0x28cd9ad703cc83c7fb0d0e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3931089b872ccae86d85c,0x120101010001,[.raw 2 0x37dddfd 16 0x12f02013f013b01390138013402010c]⟩,⟨2,0x32fb1c2aaf9de20b4b4ee8,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013c020904]⟩,⟨2,0x2fcc03732ec76cefd902d6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x1e017fc604c2e6605fe516,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x3a0c2246767c869fae8f1a,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0xbac4008bfdb72179717a2,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x2e470f668b65be2a8514c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1481b76f51f35fc7154684,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13e02323f053d143c23380a340a331e230a2102130c11061014013219]⟩,⟨2,0x1da2ab0e510c17688f1c8a,0x110121000011,[.raw 2 0x35ddff5 32 0x1873f373c05380a32052b02280182241c1d161b0218021701be170139020304]⟩,⟨2,0x1096e82ca8267143d53d0a,0x11010201011,[.raw 2 0x3d77f75 16 0x13f01380136022202030a012c020c04]⟩,⟨2,0x1361990f390a2685c672d8,0x1120010001111,[.raw 2 0x17f7f55 14 0x13b02013f013e0138013401330a]⟩,⟨2,0x8981172fb06314cb28328,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201380136012c06]⟩,⟨2,0x1cc5b64b0c4bd06bdaa084,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1a09a9cbe62b9bdcc9b53a,0x1001010120001,[.raw 2 0x1f777fd 8 0x13e020133020304]⟩,⟨2,0x52b52b042e032ba9b2018,0x111021010001,[.raw 2 0x357ddfd 17 0x13b013a013901350131012f020d013c02]⟩,⟨2,0x13a67bcc211d1677c167a,0x111201010001,[.raw 2 0x357ddfd 21 0x5390538053505320a2f061d0212020e1411013c02]⟩,⟨2,0x2f1c2e30452c8007478c0,0x110121001001,[.raw 2 0x35ddf7d 18 0x13f013801360132012f02030c0139020104]⟩,⟨2,0xb43d8a128c5cf8e4b481e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x134e67ec81715eefa26f4,0x1100102111100,[.raw 2 0x17df55f 14 0x13b0134012c06013f0138013606]⟩,⟨2,0x124304ae4dc6944c87ddc2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x61a69be362c8aa2ab9940,0x21101110000,[.raw 2 0x3f5d5ff 14 0x13f013e0138013401330a013b02]⟩,⟨2,0x112cf2b1cd8ac608f8b674,0x1000210101110,[.raw 2 0x1ff7757 21 0x13c0205390538053505320a2f061d0212020e1411]⟩,⟨2,0x33a330831ca8b7c97cd61e,0x1000120101110,[.raw 2 0x1fdf757 17 0x13c02013b013a013901350131012f020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17150.length) := [(0x3a95ed2c44b3e68ba3bae8,1,14),(0xf373aba760d9a21c7a248,1,39),(0x204c97bc4f378bf5f59d84,3,40),(0x7ac4efe42a6a0142b2b26,3,41),(0x88704d0c3b2aea0c5bacc,13,18),(0x4f44601c52c7a68bd6e50,13,46),(0x1bdffa62a7814f0428eae0,13,50),(0x1828019b407494b9485c80,13,61),(0x12402ff9883820cdb38a88,14,59),(0x7679a68fc5bec9f0034dfe,15,50),(0xbf65bf385d1becbacb66e,15,56),(0x5da0cf71c532c8ff54f9de,15,59),(0xa0fba8e11865244663506,16,46),(0x2bb726f2a5e1ef43fa2148,17,17),(0x133e61076edd91f28b9c214,17,35),(0x42446387e7f16ed59a84e,17,39),(0xc8d94dc7f8234d260a69e,18,57),(0x20700eebcc9c37b5e2be08,19,29),(0x9efbece5dfffeee7231d96,20,60),(0x6af7b7da2eb912e146733e,21,63),(0xac323a0fcd1a35c4260066,22,61),(0x14c3030ca78fd665390aa80,22,63),(0x1b93bddf225ca836bcf508,23,56),(0x6fad07b525b4f241d6427c,24,56),(0x901fe76e25a043b5d3f9c2,24,62),(0x18ddc9475c75186f0474a4,26,35),(0x105aa217a33cd41dbc7f474,26,57),(0xf52d61379afcd3005d5940,26,59),(0x29c5412f1d39fa0467cf64,26,61),(0xce45f3c07e81bc4e4a8958,27,63),(0x998b26195e9bcc1e1d7ace,29,49),(0x5c0a142321bcc402412e62,29,50),(0x895047fc0a1985a2bff63a,30,56),(0x57e40a64b4eec261b375a0,31,35),(0x1635678cedd34a3ecc4b7c,31,56),(0x1f767574bdda1068716f5c,32,56),(0x15a50c012dfe0c2fbf96f2,33,51),(0x39740c99989d78a1c889dc,33,61),(0x22562dcc5205912dd567c6,35,46),(0xa42a461a35e9b924e329c,38,56),(0x65f80b23fe5f137eee8ea,38,59),(0x1ce4b37ab35338a6ebb585,38,60),(0x11734db5674ac612e26e10,38,61),(0x179a91bcc0e495606a4753,38,63),(0x51ab77873b998146a8799,39,46),(0x10f60a93138e74c78567cf,39,48),(0x89a363de9324cce5ea47a,39,54),(0x1521b0a13f29137bc741a9,39,57),(0xb88ad6e60ac55bdbdc3de,40,56),(0x3a3049e4c60d6587279e7,40,61),(0xcb9af8d4e15c884e94a45,40,62),(0xeb69a62cd88e0abf3b953,40,63),(0xadfc1b5b403ceae9dd8a4,41,61),(0x4fff1f35a470e03b6aafa,42,59),(0xda1bec8405abc454189030,44,56),(0x272cbedd59ee0d5d22941cd,46,57),(0x681a36c8cbbdef4926b5bc,49,49),(0x3c9c95aa55b7b2943f2b55,50,56),(0x4d3fd29e5149d4e56635bb,51,60),(0x10b6fe790ea7294558c0e7,53,62),(0xaed869adc56624e3740180,54,54),(0x6cc3ee2738c1f8063f30c4,55,56),(0x20f7a7b82d8cbe129ef7fc,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17150

namespace W113Vega13.C00.N17152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,49177,0x1001010121110,[.raw 2 0x1f77757 10 0x1390203020106012f02]⟩,⟨2,0x19971,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013801360132020108]⟩,⟨2,0x1ca5e,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,64873,0x1001010100112,[.raw 2 0x1f777d7 12 0x13d0137012e06012f020304]⟩,⟨2,53910,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,10929,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,54465,0x110101000211,[.raw 2 0x35ddff5 14 0x13d0138012d0224080139020304]⟩,⟨2,46774,0x1001010111200,[.raw 2 0x1f7757f 14 0x139020304013d0138012d022408]⟩,⟨2,0x38037,0x2101001010011,[.raw 2 0x377ddf5 6 0x13d02013702]⟩,⟨2,47719,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13d01390138022402030a013a02]⟩,⟨2,86859,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,22430,0x1002011010011,[.raw 2 0x1ff5df5 10 0x13602013b0138013106]⟩,⟨2,40424,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,70848,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17152.length) := [(9192,0,0),(18785,0,1),(19239,0,2),(18563,0,3),(19032,0,4),(19615,0,5),(18662,0,6),(18868,0,7),(19043,0,8),(18937,0,9),(18611,0,10),(18498,0,11),(19065,0,12),(9340,1,1),(18950,1,2),(18550,1,3),(18911,1,4),(19398,1,5),(18871,1,6),(18747,1,7),(19036,1,8),(18714,1,9),(19120,1,10),(18759,1,11),(18812,1,12),(0x2b1abd,1,43),(0x16b7ff,1,44),(0x664dce,1,50),(0x105b14,1,52),(9331,2,2),(18912,2,3),(18805,2,4),(18624,2,5),(19141,2,6),(18915,2,7),(18857,2,8),(18867,2,9),(19300,2,10),(19169,2,11),(18784,2,12),(0x1c0d57,2,35),(8960,3,3),(18567,3,4),(19893,3,5),(18937,3,6),(18602,3,7),(19103,3,8),(18520,3,9),(19528,3,10),(18621,3,11),(18673,3,12),(0xb964e,3,32),(0x1f545,3,33),(0xbc188,3,36),(0x12e673,3,45),(0x24d43,3,51),(0x6863c,3,54),(0xc146a,3,59),(0xc5c16,3,61),(9390,4,4),(19048,4,5),(19020,4,6),(18854,4,7),(18889,4,8),(18738,4,9),(19265,4,10),(18940,4,11),(18811,4,12),(8825,5,5),(19165,5,6),(19218,5,7),(18661,5,8),(19261,5,9),(18758,5,10),(19499,5,11),(19021,5,12),(9373,6,6),(18958,6,7),(19008,6,8),(18988,6,9),(18689,6,10),(18722,6,11),(19047,6,12),(9388,7,7),(19008,7,8),(18725,7,9),(19155,7,10),(18858,7,11),(18785,7,12),(9443,8,8),(18995,8,9),(18957,8,10),(19080,8,11),(18937,8,12),(9320,9,9),(19353,9,10),(18894,9,11),(18722,9,12),(9046,10,10),(18801,10,11),(19252,10,12),(9301,11,11),(18975,11,12),(9370,12,12),(927,13,43),(0x4fa92,16,43),(0x3a387,16,46),(61767,24,35),(0x61225,25,53),(13045,25,60),(26189,27,35),(0x30bc8,30,46),(0x3a9fd,31,35),(10695,32,36),(0x127c80,34,43),(0xed05a,34,50),(0x158c25,34,52),(0x88014,34,53),(0x1215fb,34,54),(0x4d107,35,44),(0x29fb54,35,46),(0x10f9a9,35,47),(0x31b59,35,48),(0xed9f2,35,50),(0x261425,35,56),(0x1e641d,35,59),(0x4bfa4,35,60),(0x309c6e,35,61),(77155,36,39),(24727,36,43),(0x1561c0,36,45),(0xf9918,36,47),(0x137e0d,36,50),(0x10159c,36,56),(0x13bb43,36,59),(0x293bed,36,60),(0x247e46,36,61),(2386,39,44),(6966,39,56),(42037,39,61),(0x6c6a3,43,49),(0x95260,43,53),(0xf10db,43,54),(59077,43,57),(0x282c1,44,61),(0x611ab,45,45),(0x16c4b9,45,61),(0x42880,46,50),(0xad5a8,46,51),(0x8da72,46,54),(0x399a6,46,57),(0x43d06,49,52),(0x469ea,49,60),(0x38b7b,49,61),(0x9c08e,50,53),(0x34404,50,54),(0x125645,50,57),(0x52f77,50,59),(0x25375,52,52),(0x6e0fb,53,61),(0xb0c70,54,56),(0xcc804,54,61),(0x10de57,58,60),(0x155268,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88711,![3,-4,-1,0,2,0,-4,1,-1,-1,1,-1,3]),(0x3ade8,![0,3,2,-1,-4,-2,-2,3,0,1,2,-3,1]),(1909,![28,-2,-22,-12,-15,-13,17,-6,-5,-16,40,17,-16]),(707,![19,15,-5,35,9,-40,4,11,-8,14,-14,15,6])]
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
theorem conclusion : AffineWireTree.Solves t17152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17152

namespace W113Vega13.C00.N17155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa20b65a7734d6,0x1021010101110,[.raw 2 0x1f77757 31 0x53f193e0f3c053805360534053001270a22021d061a02180214281b012f02]⟩,⟨2,0x33258f896c625a,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x9322f2818ae6e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13f02013402]⟩,⟨2,0x77c7115badacc,0x210010001111,[.raw 2 0x3df7f55 8 0x13f020131020c04]⟩,⟨2,0x5252b1987441e6,0x110020001111,[.raw 2 0x35fff55 30 0x13f02193d32393236193432314b2f192b0128042764241e191e1801af19]⟩,⟨2,0x54c2d6cd98d1da,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x3b49294e5c5578,0x120101010001,[.raw 2 0x37dddfd 31 0x12f02053f193e0f3c053805360534053001270a22021d061a02180214281b]⟩,⟨2,0x4dd1fa705cf668,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013f01390134020108]⟩,⟨2,0x106163f57034a6,0x1110010001112,[.raw 2 0x15f7f57 10 0x13b020134012f012e06]⟩,⟨2,0x5256d46484ebae,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0134012c06]⟩,⟨2,0x297ff43de80908,0x100120111100,[.raw 2 0x37df55f 14 0x23f01390134013102240a012b02]⟩,⟨2,0x18424988f8188a,0x1001010121100,[.raw 2 0x1f7775f 12 0x13f0139013406012f020104]⟩,⟨2,0x14829084b1310,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x3c9e5e3921bd06,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013c020c020106]⟩,⟨2,0x71c80066e0ffe,0x110101020011,[.raw 2 0x35ddff5 12 0x12f020104013f0139013406]⟩,⟨2,0x435043a8018176,0x10120101100,[.raw 2 0x3ddf75f 10 0x13d02013b0136013106]⟩,⟨2,0x268e66868bedc,0x100102111100,[.raw 2 0x37df55f 10 0x13f0134012c06012b02]⟩,⟨2,0x2df84a268d592,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13402013f01310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17155.length) := [(0x1cade9c2680c27c,0,62),(0x7a8e0ead8be8f8,1,14),(0xde8882563a38fc,1,17),(0x38cd74f5c419868,1,48),(0x32f5016b2ab23fe,1,59),(0x24500fb2354fa22,2,62),(0x2e104b185e52d28,3,47),(0x10b9d4c24eafd70,14,63),(0x3e371c4399f230,15,63),(0x9d9f39bf3d43c,17,39),(0x35fbdf8830b29c,17,50),(0x35c79710817fc8,18,34),(0xbf1788ca42b696,18,49),(0x27b280259137e4,18,50),(0x6d330765b8eae,19,50),(0x758bc30dae44e,21,54),(0x830341782f944c,22,63),(0x9d81cd4a3d414,23,35),(0x5d2f3295b3a00c,24,36),(0x1ed84e2a68f4c4,24,44),(0x3681daf4329fa6,25,46),(0x1045ad3ef19e100,25,47),(0xc8ad778b6b6e34,25,54),(0x9bc3562749bfc4,25,60),(0x8434d0423a9190,26,50),(0x103eece5c8340be,26,54),(0x1237fe0aacc5900,26,63),(0x38cf62ae08b702c,29,36),(0x18c7594ef8c91b4,31,62),(0x734fa30f3550aa,32,54),(0x1815909a65ef9ee,32,63),(0x1cc03a4ec0f62,33,39),(0x22dfb212be96296,33,49),(0x73be2943cbd754,33,50),(0x60629eda059f4c,33,63),(0xeac9e40820b704,35,50),(0x4962abaa6c36196,35,52),(0x1c087c7e3b47202,36,53),(0xe5694c7e97c448,36,56),(0x823b6f9f109aba,36,57),(0xe9cfe90ac8755a,36,60),(0x62e9b574aa0a9da,36,62),(0x1273f5ad5ebbcb,39,48),(0xffe94156972e4,39,54),(0x65dfafacf6111,42,63),(0x206bf6d05d470e4,43,43),(0x17d9a3ee08e3aef,43,60),(0x1fb203e71c348a4,43,61),(0xd132192f843388,44,51),(0x9b2e960308234e,44,56),(0xc44263a1fad050,44,62),(0xd14deade03dc32,46,46),(0x483ba013f8a8365,46,49),(0x1fec28b34bd171c,46,50),(0x2075f64c8ef2bb3,46,54),(0xbf0f323fa3445,46,57),(0x9149e2d82e91e5,46,58),(0x619f0f63c421623,46,62),(0x1f7c3f1f2074f8,47,63),(0x32cbd121bb8937b,49,56),(0x32e17af6245fec,50,52),(0x245877ff7adc7bc,50,62),(0xe0c0a6f0530f3c,51,51),(0x4dac672c434bed,51,54),(0x17c206ada948e90,52,52),(0x1382ccea9f0b58,52,53),(0x15381aa0a15a01,52,60),(0x39f2e3dec603d8a,52,62),(0x4aea722ed5202,53,53),(0xbcf0f7544a5327,54,56),(0x9afc08c92d84cb,54,57),(0x23cafe1129245a,56,62),(0x35a8251b9088dca,60,63),(0x1d51ce9be9f186b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17155

namespace W113Vega13.C00.N17156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,17354,0x1021010101110,[.raw 2 0x1f77757 29 0x193e0f3c05380536053001270a22021d061a021802140a032819012f02]⟩,⟨2,11066,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0x1ba43,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,93631,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,52952,0x1001010121110,[.raw 2 0x1f77757 10 0x1390203020106012f02]⟩,⟨2,0x36902,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,86865,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013c020c020106]⟩,⟨2,0x36bde,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013f02]⟩,⟨2,42817,0x10120101100,[.raw 2 0x3ddf75f 10 0x13d02013b0136013106]⟩,⟨2,96659,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,20178,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,17547,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17156.length) := [(1144,0,0),(3844,0,1),(4175,0,2),(2806,0,3),(3079,0,4),(2864,0,5),(4018,0,6),(3772,0,7),(2767,0,8),(4014,0,9),(2360,0,10),(3351,0,11),(2901,0,12),(0x637d8,0,62),(497,1,1),(1948,1,2),(3035,1,3),(2094,1,4),(4179,1,5),(3583,1,6),(4336,1,7),(2838,1,8),(3181,1,9),(3880,1,10),(1464,1,11),(2932,1,12),(0x1cf85,1,17),(0xb69e2,1,50),(0x8a661,1,60),(1082,2,2),(2421,2,3),(2230,2,4),(4120,2,5),(2397,2,6),(3539,2,7),(2995,2,8),(3137,2,9),(3819,2,10),(2346,2,11),(3232,2,12),(0x4306df,2,62),(2951,3,3),(4551,3,4),(2407,3,5),(4030,3,6),(2328,3,7),(3702,3,8),(2736,3,9),(3418,3,10),(3339,3,11),(3803,3,12),(0x202ee6,3,44),(0x6d922,3,49),(0x565025,3,50),(26529,3,53),(0x1ee755,3,54),(0x6cbcd4,3,60),(0x2229d9,3,61),(0x76bc15,3,62),(0x2e668f,3,63),(1546,4,4),(3304,4,5),(4023,4,6),(3505,4,7),(3187,4,8),(3383,4,9),(3509,4,10),(2312,4,11),(3430,4,12),(1612,5,5),(2892,5,6),(3197,5,7),(2911,5,8),(3563,5,9),(2316,5,10),(3551,5,11),(3076,5,12),(960,6,6),(1692,6,7),(3887,6,8),(2162,6,9),(3936,6,10),(4061,6,11),(3781,6,12),(0x18e4f9,6,49),(88550,6,54),(0x128088,6,62),(1185,7,7),(3258,7,8),(2878,7,9),(2952,7,10),(4231,7,11),(3385,7,12),(1771,8,8),(3074,8,9),(3503,8,10),(2900,8,11),(2971,8,12),(1214,9,9),(3324,9,10),(3255,9,11),(3239,9,12),(1528,10,10),(3873,10,11),(2983,10,12),(1004,11,11),(2966,11,12),(1628,12,12),(0x509fc,12,49),(0xc89c2,12,58),(87812,17,50),(0x572f7,17,54),(0x5e75f,24,35),(0x1b721,24,50),(0xbf92a,26,50),(0x3e4cc,31,62),(0x29e6a,33,50),(0x194ef6,35,46),(13612,35,57),(0x2c2e9,35,59),(0x268351,35,60),(51383,36,39),(0x3ac5c,36,50),(4853,36,56),(0x87a64,36,57),(0x314fa8,36,60),(0x26ce84,36,62),(32041,39,44),(16604,39,46),(4194,39,57),(0xec238,43,49),(0x25909,43,58),(0x26f3c,43,61),(2043,44,46),(0x15ccc9,44,50),(0x40ccc,44,54),(0x1dc1b,45,58),(0x1564ad,46,49),(0x62fdf,46,50),(0x1a019b,46,54),(0x39761,46,57),(58412,46,60),(47177,46,61),(0x13ee85,46,62),(0x1c603,46,63),(0x13da1d,48,62),(0x85de1,49,56),(0x7bfc5,49,59),(0xf7fbb,50,52),(0xc6ca2,50,56),(0x19768d,50,62),(0xcd85e,52,54),(46820,52,61),(0xbd519,52,62),(0x12d2ac,54,54),(0x4955d,54,56),(0xf57e2,54,62),(0x1134f8,56,58),(0x23ca3a,58,59),(0x3018c,59,62),(0x1b4f5,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(516,![15,-40,-13,4,-7,14,13,25,-11,-19,12,-32,-9]),(0x2d29e,![2,0,0,0,-3,-2,0,2,-4,0,3,4,2]),(145,![8,7,16,-40,-14,20,-19,15,-17,11,-18,-7,-5]),(460,![22,-22,-40,1,-16,17,-9,20,16,-10,14,-23,-13]),(49858,![1,1,-2,0,1,0,0,-2,0,-4,2,2,3]),(433,![8,40,24,-4,31,-13,-28,-30,4,-25,-8,35,4]),(196,![38,-20,-40,2,-6,17,-40,-17,11,-20,27,-5,11]),(509,![22,-6,1,1,-4,-10,3,24,-40,-4,2,25,14]),(1232,![0,3,8,-40,-24,-4,-5,4,6,1,13,10,-14])]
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
theorem conclusion : AffineWireTree.Solves t17156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17156

namespace W113Vega13.C00.N17159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xa566ea3143e9e74efe6a32,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x64cde57c718863d731fc02,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013801360132020108]⟩,⟨2,0x1c5d2ed0a9538e039a3360,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,0x11de4fb3d374c22c52d96,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040139020304]⟩,⟨2,0x2669bd1e25e24f4c0beaca,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x748fdb82bfe4871c6ffa0,0x10210101100,[.raw 2 0x3df775f 17 0x13d02013f023e013b013901340401020d]⟩,⟨2,0x8e18f7ce020144abe3f74c,0x20110101100,[.raw 2 0x3fd775f 17 0x13d02013f023c013b013901340401020d]⟩,⟨2,0x1363ff7ac13dc49552d27e,0x10110201110,[.raw 2 0x3dd7f57 19 0x13d020104013f023e013b013901340423020d]⟩,⟨2,0x254d368590f57a6a2c5108,0x112001010011,[.raw 2 0x35fddf5 12 0x13c02010401380136013206]⟩,⟨2,0x51767f96a7d19fbac4a8e6,0x110120101100,[.raw 2 0x35df75f 10 0x13d013b013106013602]⟩,⟨2,0x7212bc95a41a23e817cc8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,0x1191b619872b24e68dba4c,0x1002110101100,[.raw 2 0x1fd775f 12 0x1380136013206013c020104]⟩,⟨2,0x9cbdb7afd438499f8db9fe,0x1001010210011,[.raw 2 0x1f77df5 27 0x13602220414400a3f0a3d0f380f310a2c32230220081f14033215]⟩,⟨2,0x27dc02cdc30e0467ed1312,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,0x283a7c25c7e53c287653ec,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x3d6838a431b82c2810fd9a,0x110102101100,[.raw 2 0x35df75f 25 0x14400a3f0a3d0f380f310a2c32230220081f14033215013602]⟩,⟨2,0x1599b48896c19948f6e126,0x110101000102,[.raw 2 0x35ddfdf 14 0x140012f012e0601360222020306]⟩,⟨2,0x61992ccb39a00ad6ff1f74,0x110101001102,[.raw 2 0x35ddf5f 14 0x140012f012e0203080136022204]⟩,⟨2,0x3fe35b52ca197770030306,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13602013d013b013106]⟩,⟨2,0x560ccb75c61f603161c6e8,0x111021000011,[.raw 2 0x357dff5 10 0x13a0201390224020306]⟩,⟨2,0x3c672b821303c51f81bac8,0x110101000211,[.raw 2 0x35ddff5 29 0x1440193f05380a330a2f232e052d052c0621021f021d37170139020304]⟩,⟨2,0x51a335d3c0a3c28e8af02,0x110101001211,[.raw 2 0x35ddf75 25 0x1e40233f053a0a380a31282e0a231621081f50035a15013902]⟩,⟨2,0x49bd36ee05cf5cc248817a,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,0x85851e06f22cd1614c5ec,0x1101001210001,[.raw 2 0x177ddfd 19 0x13f023e013b013901340423020d013d020104]⟩,⟨2,0xadefe65a43a5b3907460c,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0x2525201a435c0d943bd06,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x56b9108a0b92b9f2ff684,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17159.length) := [(0x39a762cd3be67519df040a,1,39),(0x8497e93c8aaeae7c206bbe,3,38),(0xa0db24d87fa55ab391a1c,3,40),(0xed941fb0192500799626fc,13,46),(0xa51013219f171bcf65f50,14,35),(0xaf3af7f11d020c8aeb6fca,14,54),(0x73391746fb64916492a6ac,14,59),(0x6c6f03b51e9ca71646064c,15,50),(0xcf5c2cc2bd2dff07feee78,15,62),(0x173ed252b90e51d3f706ed2,15,64),(0xc1a048211c4a505c2cb558,16,46),(0x237ea33580fbb7ffe78dae,16,50),(0xbb3df0e9e198cb6a76c3a,20,62),(0xe269661940ca00683d09b6,20,64),(0xa4991f0303ce294efd9432,22,50),(0xb529d424f803ab8281c16,22,54),(0x4830150e535e058993c098,22,62),(0x7e18d295622f7419b16fc0,23,35),(0xc4aa1ceefa9baf6b545ae8,23,60),(0x2cc9bfda07bf18b59c5a34,24,64),(0x2dbf188e76f2c972db158c,25,25),(0x72429639228d5f9bc9edf0,25,35),(0x51b8c43ae261121ece767e,25,54),(0xd14d6a4a7b6e65c48c5e,25,60),(0x1ed0ae565f187e3bd18d58,26,35),(0x96a481c7a2a1fd1b25e568,26,59),(0x21394f873b41bc8aa94a58,27,64),(0x19547cb20ba285e2732305c,29,62),(0xa1e36ba4bb3c65c8faf058,29,63),(0x189f6f830e758295a445d40,29,64),(0x133df575c239c06ee92695a,30,56),(0x925d7767f871342a7e158e,30,64),(0x366f0a7c1c56e9d1552efb8,31,35),(0x78ad63addafaae7dec9ada,31,58),(0x39db7d6ecf5bbd8021858,31,59),(0x43709ee1e95c3bf660872a,31,60),(0x1200b8555dcbb9c81036692,31,63),(0x12f8d127fb5de6bc692624,31,64),(0x17350080e0af62c686f8360,32,46),(0x150f0ab5b0a9450342539d0,32,50),(0x1d5a9ca7954f353e122f5be,32,62),(0x76a654e6a782960dbd759c,33,62),(0xb7a539cf322c207d9e932a,33,64),(0x16f6ea2afa151ce39de4b4,35,40),(0x23161e8a7db3e27bd07732,36,39),(0x16b5c6920f620268f50157,38,46),(0x357604123833007f4d4c0,38,50),(0x3c8eccd2fc38617e0f4fec,38,64),(0xac0455a22a4aa0577382,39,39),(0x98b872ee083e5c18fe4da,39,44),(0x114893a6d0d4cef764e2c8,39,46),(0x25f778539fbfe0281bd4,39,51),(0x70d58e774d756959b1827,41,64),(0x125a5d004d165a761623acd,43,43),(0x69685c2aa1e7bbff456bde,43,63),(0x2e359d4ee9c9490287dea9b,46,57),(0x27717f93600b0e3a92ff324,47,63),(0x878129d7b215428baf12e4,51,56),(0x16f4537bf93fa022980a389,51,64),(0x400ab1fe163c18f683d036,53,59),(0x10b42ced81af8d5a65ad6c1,53,63),(0x107dd42df5fdaf2f2eaaa01,56,61),(0x2b01eed06d106ca7500f550,58,58),(0x2e13dad0728740d19921998,59,59),(0x2660b96c1ee88ecff0263f1,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17159

namespace W113Vega13.C00.N17160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5478c5b,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0xddc6bff,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,0x24d63a,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,0x355bbb4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe3ecfb,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0xd46668,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x35fca55,0x1001010121100,[.raw 2 0x1f7775f 17 0x1390203040140013f0133012f0203020b]⟩,⟨2,0x1521832,0x20110101100,[.raw 2 0x3fd775f 17 0x13d02013f023c013b013901340401020d]⟩,⟨2,0x1d753db,0x10120101100,[.raw 2 0x3ddf75f 10 0x13d02013b0136013106]⟩,⟨2,0x82ce810,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa8e6e0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,0x469a0b,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b0136013106013d02]⟩,⟨2,0x72be15,0x1121001010011,[.raw 2 0x177ddf5 17 0x13f023c013b013901340401020d013d02]⟩,⟨2,0xb36c5e7,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x136020a40143d143c053a0538053319320220021f06100a032817]⟩,⟨2,0x62eb91e,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,0x1c60fdf,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17160.length) := [(0x4873b,0,0),(0x91787,0,1),(0x9140d,0,2),(0x91207,0,3),(0x9140b,0,4),(0x910ed,0,5),(0x915c3,0,6),(0x90ec3,0,7),(0x91574,0,8),(0x91181,0,9),(0x90f90,0,10),(0x910ec,0,11),(0x91386,0,12),(0x4867f,1,1),(0x90c9a,1,2),(0x911fb,1,3),(0x9109c,1,4),(0x9100c,1,5),(0x91094,1,6),(0x913dc,1,7),(0x91055,1,8),(0x9128e,1,9),(0x915b1,1,10),(0x9134b,1,11),(0x911f1,1,12),(0x88bc3c48,1,43),(0x291d15de,1,46),(0xee53404d,1,50),(0x1ff30560,1,52),(0x16d6c390,1,56),(0xba11b56,1,62),(0x488ad,2,2),(0x91204,2,3),(0x9117a,2,4),(0x915b0,2,5),(0x90e04,2,6),(0x91458,2,7),(0x90e4d,2,8),(0x911be,2,9),(0x912bd,2,10),(0x912c9,2,11),(0x91101,2,12),(0x2da75663,3,3),(0x91215,3,4),(0x91205,3,5),(0x9120a,3,6),(0x9121f,3,7),(0x9120f,3,8),(0x91217,3,9),(0x91207,3,10),(0x75fae241,3,11),(0x9121a,3,12),(0x4bc5f05,3,17),(0x1324f96d,3,18),(0x4a1d3a99,3,26),(0x18f01c7c,3,33),(0xccd7cd8a,3,44),(0xaafc0cfe,3,49),(0xb53b96,3,53),(0x305af34d,3,54),(0xcd7e8f78,3,60),(0x9ee2706,3,62),(0x487ce,4,4),(0x9109a,4,5),(0x91082,4,6),(0x91490,4,7),(0x91081,4,8),(0x912b4,4,9),(0x9142d,4,10),(0x912f1,4,11),(0x910b9,4,12),(0x48b07,5,5),(0x90e5a,5,6),(0x914c3,5,7),(0x90ea2,5,8),(0x9120f,5,9),(0x91121,5,10),(0x91285,5,11),(0x90fdc,5,12),(0x4893f,6,6),(0x9133a,6,7),(0x911f3,6,8),(0x9130a,6,9),(0x914bd,6,10),(0x912e1,6,11),(0x9129f,6,12),(0x7b62154,6,64),(0x48794,7,7),(0x91332,7,8),(0x910f2,7,9),(0x90f51,7,10),(0x9111b,7,11),(0x912ad,7,12),(0x48926,8,8),(0x912dc,8,9),(0x91510,8,10),(0x91254,8,11),(0x91211,8,12),(0x488ee,9,9),(0x91179,9,10),(0x911f9,9,11),(0x912a5,9,12),(0x48826,10,10),(0x91090,10,11),(0x91384,10,12),(0x488f6,11,11),(0x912ca,11,12),(0x488ca,12,12),(0xdf6f3ce,12,50),(0x9183bb3,13,62),(0x8db12a4,13,63),(0x824f7b5,16,62),(0xaa750a6,16,63),(0x178cb446,24,35),(0x29c9f4c,26,50),(0x268d69ed,33,35),(0x148e9c91,34,50),(0xbdf19e0,35,36),(0x902b3f18,35,46),(0x515fe0b1,35,54),(0x4f5ef5e5,35,57),(0x23e2e611,35,59),(0x65fc38c8,35,62),(0xec2fb1,36,39),(0x3cf801d5,36,52),(0x33dc537,36,60),(0x5a1468,39,45),(0x5da3e2,39,54),(0x6131c2,39,59),(0xbd9a39,43,54),(0xba9818,43,58),(0x9d8ad14,43,64),(0x1ccf0904,46,49),(0x2caa0f65,46,51),(0x10cca538,46,54),(0x216eff2,46,58),(0x148f1dfc,46,60),(0x23463b3b,49,56),(0x2b9fa3ac,49,62),(0x59106b42,50,56),(0xb4127cb,50,57),(0x4935b983,50,59),(0x5a16e7f4,51,62),(0x24caa276,51,63),(0x9b229f0,52,54),(0x146bf808,52,64),(0xcf4d1b5,54,54),(0x4051dbb5,54,60),(0x9b36beb,54,62),(0x11c51207,56,58),(0x5c4480bb,57,62),(0x7b533e3,58,59),(0x53f8f9c,58,63),(0x6244ca01,60,63),(0x16c8f8ec,61,63),(0x1cf5f86,62,64),(0x2a04358f,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1558d15,![3,-2,-2,0,4,2,-1,-2,-1,-1,-4,2,3]),(0x2fa7660,![3,1,-3,0,0,-4,3,-2,1,0,2,2,0]),(0xe438c,![40,-39,-26,0,-29,-16,-26,33,-22,7,39,9,-19]),(0x6d064,![19,-40,-39,0,35,30,-1,-21,-8,-9,-19,5,34]),(0x3ba979,![9,15,5,0,1,-14,-13,40,-15,11,-29,-11,38]),(0x10adc6,![15,15,-30,0,1,-40,27,-11,23,6,11,0,16]),(0xf8709,![12,-4,-6,0,-25,-26,-11,18,5,0,40,-8,-30])]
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
theorem conclusion : AffineWireTree.Solves t17160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17160

namespace W113Vega13.C00.N17162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,95829,0x11021000011,[.raw 2 0x3d7dff5 8 0x140020132020404]⟩,⟨2,93515,0x11012000011,[.raw 2 0x3d77ff5 10 0x14002013b0134012c06]⟩,⟨2,0x1c19d,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,73884,0x110101020001,[.raw 2 0x35ddffd 15 0x12f02013f013b013901340401020b]⟩,⟨2,4603,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1b959,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,31332,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404014002]⟩,⟨2,29790,0x110101020011,[.raw 2 0x35ddff5 15 0x12f020104013f013b013901340209]⟩,⟨2,37097,0x1001010121100,[.raw 2 0x1f7775f 15 0x13f013b013901340209012f020104]⟩,⟨2,94798,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013c020c020106]⟩,⟨2,68497,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13d02013e0223020c020108]⟩,⟨2,51022,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053f0f3d0f3c0a3205310a22041f06101e11]⟩,⟨2,7983,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,52782,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201380136012c06]⟩,⟨2,34444,0x1101110002,[.raw 2 0x3f5d5ff 10 0x134012f012e06013b02]⟩,⟨2,58484,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,34596,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,3256,0x10110201110,[.raw 2 0x3dd7f57 12 0x13d020104013e0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17162.length) := [(4757,0,0),(9514,0,1),(10334,0,2),(9944,0,3),(9862,0,4),(9794,0,5),(10265,0,6),(9470,0,7),(9191,0,8),(9740,0,9),(9242,0,10),(9495,0,11),(10228,0,12),(5055,1,1),(9360,1,2),(9290,1,3),(9246,1,4),(9290,1,5),(9291,1,6),(9792,1,7),(10388,1,8),(9537,1,9),(10256,1,10),(9617,1,11),(0x3b2f7e,1,12),(0xb0a26,1,17),(0x244087,1,44),(79552,1,50),(22960,1,56),(0xf46d1,1,59),(0x16a795,1,62),(4473,2,2),(9776,2,3),(10614,2,4),(9568,2,5),(8139,2,6),(10620,2,7),(9588,2,8),(9369,2,9),(9308,2,10),(9965,2,11),(8234,2,12),(5001,3,3),(10252,3,4),(9937,3,5),(9661,3,6),(9730,3,7),(9053,3,8),(9707,3,9),(9108,3,10),(9733,3,11),(9944,3,12),(98238,3,16),(0x6c7aeb,3,35),(0x2fe746,3,36),(30169,3,39),(0x4028f,3,50),(0x2574a6,3,52),(0x89b1f,3,54),(0x4ccf0,3,55),(0x14080d,3,57),(0x1c00c6,3,59),(0x1cad4,3,63),(5514,4,4),(9592,4,5),(9347,4,6),(10464,4,7),(8659,4,8),(9370,4,9),(8490,4,10),(9543,4,11),(9214,4,12),(5081,5,5),(10311,5,6),(9102,5,7),(9151,5,8),(9918,5,9),(9436,5,10),(9783,5,11),(10886,5,12),(4427,6,6),(9511,6,7),(9815,6,8),(9804,6,9),(9993,6,10),(10206,6,11),(9929,6,12),(5163,7,7),(9414,7,8),(9361,7,9),(9136,7,10),(9373,7,11),(8674,7,12),(5385,8,8),(9646,8,9),(10694,8,10),(9535,8,11),(9204,8,12),(4902,9,9),(9769,9,10),(9760,9,11),(10191,9,12),(5365,10,10),(9609,10,11),(9736,10,12),(4789,11,11),(10239,11,12),(5745,12,12),(0x8880f,12,44),(0x1e9cc,12,50),(0x1618af,12,54),(0x11338f,16,36),(0x41a40,16,46),(52679,16,64),(0x3e674,26,50),(0x482a2,26,54),(0x77c69,34,36),(0x1c955,34,44),(40440,34,50),(0x4fe1d,34,54),(0x31c24,35,45),(0x28ec6e,35,46),(0x1ff50f,35,48),(0x1c871f,35,50),(0x1e27ce,35,52),(0x6154e,35,53),(0xca7a5,35,56),(0x84c30,35,60),(0x67d33,35,62),(0x26c98,35,63),(0x2a6fd,35,64),(93554,36,43),(16607,36,52),(0x1702fb,36,56),(0x146253,36,60),(16678,39,46),(12347,39,56),(0x50ed8,45,59),(0x3b2ee,46,51),(0xa69e7,46,54),(0xaaad6,46,63),(0x18cc8,47,64),(0xd1e95,50,56),(0xae31d,50,57),(43786,50,59),(0xcba2b,50,60),(0x96b11,51,64),(68353,52,52),(40732,52,54),(0x2cebe,52,62),(61895,54,54),(0x422cf,54,62),(0xb8461,59,59),(0x5dc56,59,63),(0x834b5,59,64),(0x8212f,60,62),(14196,60,64),(81625,61,64),(0x1277cf,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(747,![19,-9,-40,0,4,10,-35,9,4,-1,4,14,-14]),(65541,![1,-1,-1,0,0,1,1,1,-1,-3,3,-4,0]),(97,![0,0,30,7,36,-17,-18,32,-13,-13,-24,-8,-40]),(79,![16,-28,-1,23,25,26,5,-4,-40,6,-31,7,36])]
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
theorem conclusion : AffineWireTree.Solves t17162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17162

namespace W113Vega13.C00.N17163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6714bd4,0x2100100111100,[.raw 2 0x37df55f 6 0x14002012b02]⟩,⟨2,0xf3fdf1,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x856f809,0x110101020001,[.raw 2 0x35ddffd 15 0x12f02013f013b013901340401020b]⟩,⟨2,0x10ff2d,0x120100111100,[.raw 2 0x37df55f 17 0x140013d013c013302220203020d012b02]⟩,⟨2,0x3b84ab2,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x26553b3,0x1001010121110,[.raw 2 0x1f77757 15 0x13f013b013901340401020b012f02]⟩,⟨2,0x4cda5c8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x3167d76,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02014002]⟩,⟨2,0x2a8de57,0x1001010121100,[.raw 2 0x1f7775f 15 0x13f013b013901340209012f020104]⟩,⟨2,0x3990b97,0x20110101100,[.raw 2 0x3fd775f 12 0x13d020140013c012b020108]⟩,⟨2,0x9a90c0,0x10210101100,[.raw 2 0x3df775f 12 0x13d020140013e012b020108]⟩,⟨2,0x161bfb9,0x10120101100,[.raw 2 0x3ddf75f 10 0x13d02013b0136013106]⟩,⟨2,0x4b0ab04,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13d020140013e012b022302010a]⟩,⟨2,0x5c3ce9,0x1101001210001,[.raw 2 0x177ddfd 14 0x140013e012b022308013d020104]⟩,⟨2,0x9b7b96,0x1101001210011,[.raw 2 0x177ddf5 14 0x140013e012b022302010a013d02]⟩,⟨2,0x268990c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x7774abe,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x1c67ed8,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,0x3b81ca,0x110010200111,[.raw 2 0x35f7fd5 8 0x12d022204013402]⟩,⟨2,0x403450d,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x13602053f0f3d0f3c0a3205310a22041f06101e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17163.length) := [(50283,0,0),(0x18a1e,0,1),(0x18b21,0,2),(0x18a1a,0,3),(0x188e1,0,4),(0x18857,0,5),(0x18b06,0,6),(0x189e5,0,7),(0x18a4b,0,8),(0x18a75,0,9),(0x18b6b,0,10),(0x18a5f,0,11),(0x18865,0,12),(50381,1,1),(0x188fd,1,2),(0x189c2,1,3),(0x18907,1,4),(0x18a03,1,5),(0x1894e,1,6),(0x18a83,1,7),(0x18aa5,1,8),(0x18a27,1,9),(0x18b23,1,10),(0x18935,1,11),(0x18925,1,12),(0x402e31dd,1,44),(0x1d05b623,1,46),(0x6c8630c6,1,50),(0x1b720481,1,52),(0x55328f6f,1,62),(0xa7c33f2,1,64),(50186,2,2),(0x189e5,2,3),(0x18a48,2,4),(0x18aec,2,5),(0x1884f,2,6),(0x18a7a,2,7),(0x189da,2,8),(0x18980,2,9),(0x18a2c,2,10),(0x189a6,2,11),(0x189fa,2,12),(50381,3,3),(0x189f1,3,4),(0x189be,3,5),(0x189e3,3,6),(0x18a25,3,7),(0x189c7,3,8),(0x189dd,3,9),(0x189cb,3,10),(0x189cd,3,11),(0x189df,3,12),(0x18cf4e9a,3,13),(0x40b50b0,3,25),(0x3cd77dab,3,34),(0x13535a2fc,3,35),(0x37a23fd7,3,44),(0x70b24f4e,3,47),(0x52c282e6,3,50),(0x24002424,3,51),(0x86d2ecc8,3,54),(0x4a1abf95,3,57),(0x6940e4dd,3,59),(0x68fa834a,3,64),(50201,4,4),(0x187f2,4,5),(0x18a81,4,6),(0x18a6a,4,7),(0x18b28,4,8),(0x18ab4,4,9),(0x18ca2,4,10),(0x1899c,4,11),(0x18700,4,12),(50214,5,5),(0x18b03,5,6),(0x18aae,5,7),(0x18adb,5,8),(0x18af1,5,9),(0x18bba,5,10),(0x18956,5,11),(0x18846,5,12),(50280,6,6),(0x18a13,6,7),(0x189db,6,8),(0x1896f,6,9),(0x189cf,6,10),(0x18975,6,11),(0x18a29,6,12),(0x358e57fa,6,35),(50427,7,7),(0x1897c,7,8),(0x1898e,7,9),(0x188b6,7,10),(0x18a30,7,11),(0x18ae8,7,12),(50354,8,8),(0x1896f,8,9),(0x18806,8,10),(0x189a4,8,11),(0x18bb2,8,12),(50377,9,9),(0x188d2,9,10),(0x18a12,9,11),(0x18b4a,9,12),(49942,10,10),(0x18b0c,10,11),(0x18d84,10,12),(50510,11,11),(0x188d4,11,12),(50072,12,12),(0x1922a80b,25,64),(0x47d002,33,39),(0x50da85a,33,50),(0xf54d0c3,34,52),(0x2773bdf5,35,36),(0x16feb092,35,44),(0x728b7c3,35,45),(0x427b809f,35,46),(0x7b46504e,35,50),(0x138f1898a,35,54),(0x1070aaa7f,35,56),(0x3dd90c13,35,62),(0xc1653d,36,39),(0x674be6b,36,45),(0x1d9439ed,36,51),(0x5b92db9f,36,56),(0xfca0b49,36,59),(0x84d23ca,36,60),(0x1445812e,36,61),(0x1151e75f,36,63),(0x133996e,39,46),(0x13bd913,39,48),(0x53f7be,39,54),(0x205fdf,39,56),(0x4183b,39,62),(0xe45a6dc,43,43),(0xd10c090,43,54),(0xc39d3b6,43,61),(0x2ca8ad8a,43,63),(0x128b5baa,46,51),(0x28cbf665,46,54),(0x2a6177f3,46,63),(0x4ce03e1,49,62),(0x1e607a2,50,51),(0x258c4039,50,56),(0x3e913e86,50,63),(0x46e4ee05,50,64),(0x1011c2a5,51,62),(0x16853853,52,52),(0xba4b60d,52,64),(0x340c294d,54,54),(0x9884e0b,54,59),(0x1495120,58,60),(0xea44b39,60,62),(0x12fe1f72,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7fc37,![21,-25,-40,0,-1,15,-28,7,8,-4,18,-10,-10]),(0x7e3af,![7,4,-5,0,5,12,-13,-18,-4,5,-10,1,40]),(0x30826,![13,-17,6,0,10,-11,-8,-2,-23,-2,0,40,-5]),(0xb8249,![22,-40,-27,2,-1,18,-1,5,-14,-12,22,-8,-2]),(0xd75f0,![18,8,-6,1,29,25,-9,-13,-18,-12,-38,9,40]),(0xc21d701,![1,2,3,-1,-3,0,-2,4,-4,-1,1,0,1]),(0x3f2c8e,![7,-7,-1,-40,3,-12,2,-2,-1,-2,-1,22,-3])]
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
theorem conclusion : AffineWireTree.Solves t17163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17163

namespace W113Vega13.C00.N17165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8d984d,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0x3c76a94,0x1021010101110,[.raw 2 0x1f77757 21 0x13c01390138012b0223020c040302010211012f02]⟩,⟨2,0xdfb922,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,0x5ef7327,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x295e6f8,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x17f21a9,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02013c01390138012b0223020c040302010211]⟩,⟨2,0x844e34,0x120101011001,[.raw 2 0x37ddd7d 21 0x12f020304013c01390138012b0223020c0201020f]⟩,⟨2,0x6f235e3,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,0x606735b,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x22f2890,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b164,0x1001210100100,[.raw 2 0x1f777df 14 0x13b0132013006012f0203020106]⟩,⟨2,0xf635ba,0x110210001111,[.raw 2 0x35f7f55 12 0x13c0203020006013b020c04]⟩,⟨2,0x421c2e3,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13b020c04012d020304]⟩,⟨2,0xaa05a1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x40feabb,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013b020304]⟩,⟨2,0x1679ebc,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b04013b020304]⟩,⟨2,0x35a79f7,0x1110210001111,[.raw 2 0x15f7f55 12 0x13c020c0203020008013b02]⟩,⟨2,0x768072a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8277fe,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1531170,0x110210001110,[.raw 2 0x35f7f57 12 0x13c020304013b020c020006]⟩,⟨2,0x151ad2c,0x1001021011011,[.raw 2 0x1f7dd75 44 0x13602030409b03c01eb3b02ac39039f3801f037058f3206872f01f52e01af2d052a11280b962304200cd41b]⟩,⟨2,0x390815d,0x110120101100,[.raw 2 0x35df75f 30 0x413c2338233546320a2f012846233c220a200a1f021e0a03018219013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17165.length) := [(0x43248,0,0),(0x866fc,0,1),(0x86c00,0,2),(0x86520,0,3),(0x864ab,0,4),(0x8654c,0,5),(0x864fd,0,6),(0x866e4,0,7),(0x86305,0,8),(0x860cd,0,9),(0x862bc,0,10),(0x865cd,0,11),(0x86876,0,12),(0x43428,1,1),(0x864d8,1,2),(0x8653f,1,3),(0x8604f,1,4),(0x860b4,1,5),(0x861bb,1,6),(0x86654,1,7),(0x86473,1,8),(0x86557,1,9),(0x86b74,1,10),(0x86a37,1,11),(0x867f8,1,12),(0x2c3dd7cf,1,47),(0x69cd3aed,1,50),(0x2b60e017,1,52),(0x20ec84a7,1,54),(0x956b3c5d,1,57),(0x3091cba8,1,59),(0x42b2f,2,2),(0x8651e,2,3),(0x8660f,2,4),(0x85f10,2,5),(0x86671,2,6),(0x86988,2,7),(0x86429,2,8),(0x86bff,2,9),(0x86a52,2,10),(0x862e3,2,11),(0x85f0a,2,12),(0x4327b,3,3),(0x86501,3,4),(0x864f6,3,5),(0x8651c,3,6),(0x86533,3,7),(0x86502,3,8),(0x86555,3,9),(0x86540,3,10),(0x8651e,3,11),(0x86515,3,12),(0x25c658df,3,15),(0x5b3741a,3,16),(0x3fd6897,3,18),(0x7d9086c,3,26),(0x3e32785,3,31),(0x137839cd,3,33),(0xc589c11f,3,34),(0x91ce1529,3,50),(0x42f15,4,4),(0x8671d,4,5),(0x86388,4,6),(0x86239,4,7),(0x866b7,4,8),(0x861fb,4,9),(0x86cdf,4,10),(0x8691c,4,11),(0x864eb,4,12),(0x433cb,5,5),(0x86751,5,6),(0x864ce,5,7),(0x86629,5,8),(0x868bd,5,9),(0x86440,5,10),(0x85fd7,5,11),(0x85ece,5,12),(0x42f5a,6,6),(0x8622b,6,7),(0x86483,6,8),(0x863f7,6,9),(0x86849,6,10),(0x86e60,6,11),(0x8632b,6,12),(0x434bd,7,7),(0x86051,7,8),(0x862d7,7,9),(0x86558,7,10),(0x8664f,7,11),(0x8677c,7,12),(0x43428,8,8),(0x8658b,8,9),(0x8650f,8,10),(0x868cb,8,11),(0x86632,8,12),(0x43238,9,9),(0x86489,9,10),(0x86445,9,11),(0x8670e,9,12),(0x42d3f,10,10),(0x86249,10,11),(0x869b8,10,12),(0x42ea0,11,11),(0x86859,11,12),(0x430d2,12,12),(0x2dde348d,12,43),(0x10c0c7eb5,12,46),(0x5e18851f,12,50),(0x6e67539,13,36),(0x1329ce1,14,60),(0x8859d,17,36),(0xfbec2b0,18,35),(0xc657324,18,60),(0x3d4709d,21,60),(0x1743729,27,60),(0x32c82d,29,60),(0x1f8b572a,31,60),(0x4c08543e,33,35),(0x19ad60b3,33,60),(0x33127e62,34,54),(0xa391ff33,35,46),(0x1a12482d,35,47),(0xc0c1e053,35,48),(0xcdacc554,35,50),(0x552e5adf,35,54),(0x7b1411f0,35,56),(0x5b4d7218,35,59),(0x18417ce3,36,47),(0x493c1b0e,36,50),(0x1b02aaf5,36,53),(0x4b3e757,36,54),(0x3e684179,36,57),(0x2575133,36,59),(0x30c36b7f,43,57),(0x527f177f,46,60),(0x2a67c99,47,60),(0x113e700d,48,50),(0x2e6b4602,48,54),(0x338bf556,48,59),(0x17cb62c7,48,60),(0x30f2cf00,50,51),(0x3d15f1f1,50,56),(0x886e04dd,50,57),(0x913c9c5,51,54),(0x23d00cb,54,56),(0x37a0f7dd,56,60),(0xc0e963d,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x798f46,![2,-2,-4,0,-1,0,-2,2,1,0,2,-1,-1]),(0x4167a57,![1,-3,3,0,-1,3,-3,0,0,-4,-1,1,2]),(0x357b93,![11,-3,5,0,5,11,-3,19,-40,19,-18,-15,-3]),(0x3b00a7,![22,35,11,0,-21,-40,-9,32,-16,-14,22,15,30]),(0x51d2b,![14,0,-40,0,2,-9,-12,-4,-3,19,19,27,-20]),(0x29053,![31,-32,-18,0,14,-9,25,32,2,-40,-1,-30,-35]),(0x1dd6e,![0,2,15,0,30,24,-6,-3,-40,22,-37,2,-39]),(0x158cfb,![16,-15,-40,0,-18,-14,4,10,3,13,35,-4,-13]),(0xad258,![7,9,-13,0,23,-19,16,-31,12,-10,5,40,3]),(0x36281,![3,9,-23,0,40,-13,32,13,13,5,-33,-38,-24]),(0x3d32b,![23,-16,-28,0,23,-9,-32,11,-10,16,0,21,-40]),(0x38e1f,![25,-9,-27,0,-16,-23,29,22,16,-20,32,-40,-17]),(40870,![16,14,-25,0,34,-1,27,11,-32,39,-40,-39,26])]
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
theorem conclusion : AffineWireTree.Solves t17165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17165

namespace W113Vega13.C00.N17167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x204c8,0x1001010101112,[.raw 2 0x1f77757 17 0x13c01320130012e02030201020d012f02]⟩,⟨2,24878,0x1001210101100,[.raw 2 0x1f7775f 12 0x1380136013206012f020104]⟩,⟨2,66249,0x1021010101110,[.raw 2 0x1f77757 29 0x1e3d053c053a0f390a380a3001270a22061d041a020d28033219012f02]⟩,⟨2,97815,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,26493,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013c01320130012e02030201020d]⟩,⟨2,12460,0x120101010001,[.raw 2 0x37dddfd 29 0x12f021e3d053c053a0f390a380a3001270a22061d041a020d28033219]⟩,⟨2,0x287f6,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,0x239de,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,83448,0x1101210000,[.raw 2 0x3f5ddff 10 0x13b02013d020b020006]⟩,⟨2,8287,0x1110010201111,[.raw 2 0x15f7f55 10 0x13d020b020006013b02]⟩,⟨2,5942,0x1110210001111,[.raw 2 0x15f7f55 14 0x1320130012f020302010a013b02]⟩,⟨2,63345,0x1100210101100,[.raw 2 0x17f775f 23 0x13202053d053b0a380f36052f0a240221061d02161413]⟩,⟨2,19739,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013b020304]⟩,⟨2,0x2332c,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013b02]⟩,⟨2,3112,0x112100101100,[.raw 2 0x35df75f 8 0x138020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17167.length) := [(1923,0,0),(3507,0,1),(3965,0,2),(3680,0,3),(3704,0,4),(3008,0,5),(4407,0,6),(4465,0,7),(3147,0,8),(3612,0,9),(2852,0,10),(3138,0,11),(3995,0,12),(1627,1,1),(3492,1,2),(3575,1,3),(3133,1,4),(3595,1,5),(3902,1,6),(3828,1,7),(3404,1,8),(3661,1,9),(4049,1,10),(3901,1,11),(3352,1,12),(0x129451,1,57),(1592,2,2),(3650,2,3),(3681,2,4),(3817,2,5),(3264,2,6),(3980,2,7),(3484,2,8),(3679,2,9),(3431,2,10),(3463,2,11),(3586,2,12),(1823,3,3),(3657,3,4),(3533,3,5),(3706,3,6),(3805,3,7),(3560,3,8),(3600,3,9),(3395,3,10),(0xe2c87,3,11),(3675,3,12),(32968,3,15),(0x86f77,3,32),(84252,3,33),(0xf718c,3,35),(22879,3,44),(0x3c2922,3,47),(0xbe19d,3,50),(0x25d5ec,3,54),(0x217d0e,3,57),(0x2b19ab,3,60),(791,4,4),(3378,4,5),(5393,4,6),(5105,4,7),(1503,4,8),(5074,4,9),(3514,4,10),(5158,4,11),(3551,4,12),(1839,5,5),(3531,5,6),(2935,5,7),(4119,5,8),(3474,5,9),(4322,5,10),(3858,5,11),(3223,5,12),(1155,6,6),(3624,6,7),(4682,6,8),(2675,6,9),(2655,6,10),(1871,6,11),(4158,6,12),(2220,7,7),(3822,7,8),(2991,7,9),(1757,7,10),(1783,7,11),(4498,7,12),(943,8,8),(5107,8,9),(4459,8,10),(5939,8,11),(3220,8,12),(1191,9,9),(3514,9,10),(2124,9,11),(3635,9,12),(2528,10,10),(4600,10,11),(3081,10,12),(1246,11,11),(3261,11,12),(0x107508,11,43),(0x37629,11,46),(1886,12,12),(0x19d15,12,46),(0xa0ec5,12,59),(0x6e58b,12,61),(0x36866,13,46),(0x54df3,14,50),(0x5f782,14,61),(17940,15,61),(0x8a152,17,50),(0x2a00e,17,54),(0x3d32b,17,61),(85018,18,61),(0x58644,22,61),(0x29748,24,50),(0xe35f3,24,61),(0xd1ea7,26,50),(3013,26,54),(86490,26,61),(0xf62f8,31,61),(0x44896,33,50),(23350,33,61),(0x173026,34,35),(0xe000b,34,59),(0x42021,35,46),(0x278b1f,35,48),(49989,35,56),(0xfda15,35,60),(90556,36,51),(0xdb6de,36,57),(0x2f6fe,36,59),(1430,39,45),(25342,39,46),(0x1c76b,43,45),(0x2c655,43,51),(0x2e6c2,46,54),(0x6bf03,46,57),(34950,48,50),(0x1353d0,48,54),(50896,48,58),(0x89bb4,50,50),(0xd8a2e,50,53),(0x55e54,50,56),(0x21dc5,50,57),(39429,50,60),(0xfea56,50,61),(21467,53,61),(0x43137,54,57),(0xc14a6,54,60),(0x722eb,56,58),(0xaf365,57,60),(0xb4585,58,60),(0x13cca3,59,59),(54443,59,60),(0xc4169,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16,![9,-11,-40,0,3,9,-26,21,12,-5,14,-9,-9]),(184,![9,11,-12,0,-23,25,-13,-5,-29,33,0,40,-2]),(556,![22,-40,-27,0,-23,4,-34,19,6,19,26,-20,-12]),(340,![8,12,-3,0,39,4,-40,-22,38,-24,-7,-33,4]),(409,![12,17,12,-1,-1,25,-30,-7,-21,40,-34,4,-7]),(75822,![2,1,0,0,1,-3,0,4,0,0,-3,-1,3]),(332,![20,-40,-32,0,17,16,-12,12,0,-40,25,-15,-11]),(1289,![7,-15,-3,-1,-40,-10,14,24,-11,13,16,12,-16]),(150,![19,-6,7,5,13,-21,21,40,-14,-4,-39,-31,18])]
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
theorem conclusion : AffineWireTree.Solves t17167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17167

namespace W113Vega13.C00.N17169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x14917b3e1e44aeff6a770,0x2101001010011,[.raw 2 0x377ddf5 6 0x13e02013702]⟩,⟨2,0x47a4d1a21b6ea6c350a6,0x1102001010011,[.raw 2 0x17fddf5 25 0x13e02053b0a3a0f3805370535052e021f04180210020f1915]⟩,⟨2,0x1fe6d7245fc04f4db61f8,0x110201011001,[.raw 2 0x35fdd7d 14 0x12f020304013b01320130020108]⟩,⟨2,0x954be6880f73c8fdd6d98,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013c01320130012e02030201020d]⟩,⟨2,0x28ca15e3a1a0745c46490,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,0x9044b2d8aa509ac7419e,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,0x69fcfbd5240bd373a07de,0x1101002010011,[.raw 2 0x177fdf5 12 0x13e02013b0137012d020308]⟩,⟨2,0x3007305c6220f53b3e542,0x1001010101112,[.raw 2 0x1f77757 17 0x13c01320130012e02030201020d012f02]⟩,⟨2,0x2268f461597ceb3e83d86,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,0xff9007bdd5a3c5d31cc0,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,0x2e1ab698329ac746c4b98,0x1001010110200,[.raw 2 0x1f775ff 14 0x13902013e0138012d022402030a]⟩,⟨2,0x16d00341e0894339fd774,0x101201010011,[.raw 2 0x377ddf5 8 0x13d020104013702]⟩,⟨2,0xe7a3bbe5afff5d1d9956,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13e01390138022402030a013a02]⟩,⟨2,0x29ff1fa9574cdefb7dc74,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6d476efc4a0f72834ae6,0x101201010001,[.raw 2 0x377ddfd 8 0x13d020137020104]⟩,⟨2,0xbf3dc9645a350f9269ac,0x110101001211,[.raw 2 0x35ddf75 14 0x13e0138012d022402030a013902]⟩,⟨2,0x3567e4b6531ef09dba43a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306013a02]⟩,⟨2,0x20275c5e135076388b83e,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013e02]⟩,⟨2,0xb05909f110fc9ea99924,0x10112101100,[.raw 2 0x3dd775f 12 0x13b0137012d020308013e02]⟩,⟨2,0x106bb9c1794e9bca3c0f6,0x1101210000,[.raw 2 0x3f5ddff 23 0x13b02053e05320a2f052d0a23021a041604100a030f13]⟩,⟨2,0x3240e153c10b8d8dc9ac4,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xd8cc66ecdd6191de572a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xcb343c4fc6c47efb00f2,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013b02]⟩,⟨2,0x555d6e464eb66b241146,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17169.length) := [(0xaee398c1ae118af1a810,1,39),(0x939d1218baa8c7ed5158,3,40),(0x16d65bd4bcd56f7b9bf10,13,43),(0x40cb291a529745ea6351a,13,50),(0x3d93cf69959bcb8b02b1a,13,62),(0x16884d68aa3abfb91be4de,15,50),(0x483af9b4cf4a540ef3f36,15,60),(0x8eaee93587bb34e12dc20,16,43),(0xfa0eda2d927c1f132416,16,55),(0x176f49616ca7d6da7660a,16,56),(0x5b7169b0df18d44b8062,17,59),(0x1844be8f403cbd55191d1c,18,35),(0x2ea011f97755f094de324,22,57),(0x74d62909ccbf2fcb2d4e2,24,54),(0x17fa130f5bac997f2ec5b6,24,59),(0x418eb65e60f4e8a2296ce,25,46),(0x28c1776c540da43ad018e,25,57),(0x5aadd9bbf8d285ea7fcc2,25,61),(0xc16f402369f4789191382,25,62),(0xf8ebfef33f51e1cb2e1d8,26,35),(0x19e9edd50b884c2538115e,26,50),(0x83da3eacf15164157af34,26,57),(0xc3510d02f9975d2ececde,26,60),(0x21d4f9b9e50f3f3c7a138,27,35),(0x38aca9f39c18dc1ae55b4,28,35),(0x2fe717dfc0186cf49fad60,29,36),(0x3f2684f74751c876489b8,29,43),(0x54082cf69e5c61ab2957c,29,59),(0x205292dad45a592597690,30,31),(0x49d3bfaeb507ec124a9b0,30,56),(0x1bb4d699f9335e07201d68,31,35),(0x3ff64285b7ca2291a8144,32,33),(0xa423dc481860e4ef099a4,32,36),(0x1c53b34c0bf5315b42976,32,44),(0x13b0f870af10e447d56d12,32,46),(0x465cb7b475333c4089d80,32,50),(0x184cf451250e412105088,32,56),(0xbb8c11825310def0c26fa,32,59),(0xe2671620337bdc73bad90,33,36),(0x68ce0e4617f93356cf500,33,50),(0x6b5659871ec11eaa785e6,33,62),(0x1ea539f73318859a5226,35,40),(0x12225498e3fff6f12e2fe,35,42),(0x129cc1e70378a05c2cf904,35,46),(0x281a8b9185cf70c49ecb0,36,38),(0x779dac77bec1001ac754,36,39),(0x100a592897a3890a99bd4,36,42),(0x21de90e274dabde6a0be,38,59),(0x19ac81d5c9c2db45f35aa,39,45),(0x211fa10438e6fcdfd7c8,39,46),(0x3cbe46981145f7dd0ecc,39,53),(0x142db74b98933c457afc8,39,59),(0x134a1ed74993bb07891e2,40,53),(0x124a5eef39d64de02d039,41,59),(0x14d9cf52ea7e8dcee49d2f,43,48),(0x3a979f58ea4ab97714d72,43,58),(0x4b426e835559abbdb3cd0,45,45),(0x1f48cd1f15e5ac3d05ead1,45,46),(0xd4da01eff171d2f19f0b,46,53),(0xffbb4b550f3bd5a90f9d0,46,57),(0x1d810b86b8d1c3a12fc824,47,47),(0x3113afe19b6e0dbe02547b,50,51),(0x96cacb6ea6b2f2538b359,51,56),(0x16581b57c797061fc0aaa7,51,60),(0x9a5f370331598c54c2e94,51,61),(0x897b24faef2d927f55e4e,53,58),(0x55f06c66efdef86863bc5,58,58),(0x1c01353df56cc6a49fd6d6,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17169

namespace W113Vega13.C00.N17171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,89273,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,53783,0x1001010101112,[.raw 2 0x1f77757 17 0x13c01320130012e02030201020d012f02]⟩,⟨2,0x1f7a6,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,16011,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,42926,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013c01320130012e02030201020d]⟩,⟨2,37575,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,3768,0x1100102111100,[.raw 2 0x17df55f 10 0x13c0133013206013f02]⟩,⟨2,48746,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0x284b5,0x11012000011,[.raw 2 0x3d77ff5 10 0x13f02013c0133013206]⟩,⟨2,32311,0x11021000011,[.raw 2 0x3d7dff5 8 0x13f020132020404]⟩,⟨2,11409,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13602013e020b04]⟩,⟨2,668,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013e02]⟩,⟨2,36393,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404013f02]⟩,⟨2,5339,0x110101021011,[.raw 2 0x35ddf75 10 0x12f0203020106013902]⟩,⟨2,11266,0x10210101100,[.raw 2 0x3df775f 10 0x13e02013d020c020106]⟩,⟨2,0x22ef3,0x10120101100,[.raw 2 0x3ddf75f 8 0x13e020136020b04]⟩,⟨2,63274,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,43630,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13b020c04012d020304]⟩,⟨2,49585,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13c02013f01330132022208]⟩,⟨2,8267,0x1110210001111,[.raw 2 0x15f7f55 14 0x1320130012f020302010a013b02]⟩,⟨2,6824,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013b02]⟩,⟨2,1880,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17171.length) := [(1356,0,0),(2739,0,1),(2896,0,2),(1667,0,3),(2658,0,4),(1588,0,5),(2293,0,6),(2735,0,7),(2989,0,8),(2298,0,9),(2036,0,10),(3397,0,11),(1957,0,12),(599,1,1),(2205,1,2),(0x4bfe8e,1,3),(2415,1,4),(2977,1,5),(2826,1,6),(2022,1,7),(2044,1,8),(2345,1,9),(2989,1,10),(1476,1,11),(2738,1,12),(0x1686cc,1,50),(0x71c7d,1,51),(0xaf0d5,1,52),(0x1c082,1,54),(0x2c87c5,1,57),(0x4d663,1,59),(1681,2,2),(2925,2,3),(2186,2,4),(1988,2,5),(2407,2,6),(3181,2,7),(1354,2,8),(2775,2,9),(2498,2,10),(1861,2,11),(2475,2,12),(521,3,3),(1877,3,4),(2436,3,5),(2264,3,6),(2458,3,7),(3431,3,8),(2159,3,9),(2573,3,10),(3000,3,11),(0x325e1a,3,12),(76816,3,26),(0x653ce,3,33),(0x539e8b,3,35),(0x2636f7,3,36),(0x13066e,3,45),(0x3f3637,3,50),(0x151f8d,3,54),(0x91099,3,60),(672,4,4),(1632,4,5),(2569,4,6),(3657,4,7),(2660,4,8),(2331,4,9),(2986,4,10),(2919,4,11),(1851,4,12),(1551,5,5),(2802,5,6),(2215,5,7),(2717,5,8),(2659,5,9),(3010,5,10),(2305,5,11),(2171,5,12),(1075,6,6),(2484,6,7),(2540,6,8),(2404,6,9),(2385,6,10),(2038,6,11),(2762,6,12),(789,7,7),(2900,7,8),(2215,7,9),(1673,7,10),(3058,7,11),(1704,7,12),(685,8,8),(2951,8,9),(2513,8,10),(2038,8,11),(4151,8,12),(968,9,9),(2712,9,10),(2137,9,11),(1574,9,12),(1082,10,10),(2615,10,11),(3135,10,12),(731,11,11),(3456,11,12),(0x239d1,11,36),(0xb5036,11,54),(640,12,12),(0x206d6a,12,44),(0x214c4,12,61),(0x3ce86,16,36),(97417,16,63),(53615,17,36),(0x18c06,24,35),(0x1cff8,26,50),(68995,26,54),(0x1cf8d,29,50),(0x1ceb3,34,35),(0x10e52f,34,50),(0x203343,35,46),(0x1649a7,35,48),(0xcf639,35,50),(0xea9e9,35,54),(6358,35,56),(0x56fd9,35,60),(0x2e435f,35,61),(2990,35,63),(0x3ba45,36,51),(0x13d3ae,36,56),(19584,39,46),(0x3dd07,46,51),(0x7d295,46,54),(0x5f6ec,46,57),(0x5cfe1,48,50),(0x110dc2,48,54),(0x32d30,48,63),(0x6189f,50,51),(0xdb5e3,50,56),(0x1f3d48,50,57),(31983,50,60),(0x349e9,51,60),(0x31f3b,51,63),(0x3cb78,54,60),(15212,54,61),(0xb0e60,57,60),(0x2f6e0,57,63),(0x7f430,59,59),(0x72648,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38742,![1,0,-4,0,1,1,-3,1,0,0,1,1,-1]),(1016,![11,-30,-4,1,-30,-9,5,13,7,-27,40,-21,-19]),(229,![32,-14,5,2,11,-40,3,15,-7,-7,-6,29,15]),(639,![1,-9,21,3,9,-10,-17,35,-10,18,-28,-24,-40]),(1365,![6,11,-5,1,-22,10,-3,27,-40,13,8,-13,31]),(496,![9,-40,-12,32,15,14,11,-17,-12,12,-9,-13,7]),(764,![1,12,40,-1,-18,-3,1,1,-23,-2,11,-11,2]),(489,![7,0,-1,2,-14,-21,20,-2,-2,1,8,40,6]),(1934,![6,0,11,1,19,16,4,-40,1,-21,4,8,14]),(186,![7,-23,-2,3,-4,-20,-12,2,18,-28,40,-11,-9]),(503,![25,-19,-10,35,15,-10,0,12,-29,5,-1,-13,40])]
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
theorem conclusion : AffineWireTree.Solves t17171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17171

namespace W113Vega13.C00.N17172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,20928,0x2100100111100,[.raw 2 0x37df55f 6 0x13f02012b02]⟩,⟨2,0x1b08c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13f02013a02]⟩,⟨2,32418,0x1001010101112,[.raw 2 0x1f77757 17 0x13c01320130012e02030201020d012f02]⟩,⟨2,27626,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013f02]⟩,⟨2,8424,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,22946,0x1001210100110,[.raw 2 0x1f777d7 14 0x13b01320130020108012f020304]⟩,⟨2,61482,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13602013f013e013a06]⟩,⟨2,0x19d62,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,25037,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,43249,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013c01320130012e02030201020d]⟩,⟨2,65581,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,41795,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13e02013d0223020c020108]⟩,⟨2,21896,0x1101201010011,[.raw 2 0x177ddf5 10 0x13d020c020106013e02]⟩,⟨2,81898,0x10120101100,[.raw 2 0x3ddf75f 10 0x13e02013f013a013606]⟩,⟨2,12171,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012f0203020106]⟩,⟨2,81754,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,12160,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013f02]⟩,⟨2,59285,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,69349,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02012d0222020c020308]⟩,⟨2,35182,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,11411,0x1101001210011,[.raw 2 0x177ddf5 12 0x13d0223020c020108013e02]⟩,⟨2,18291,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013b02]⟩,⟨2,8118,0x1112010001111,[.raw 2 0x15f7f55 12 0x13f013a0130020308013b02]⟩,⟨2,5035,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12d0222020c06013b020304]⟩,⟨2,17408,0x1201111000,[.raw 2 0x3f7d57f 14 0x13b020304013f013a0130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17172.length) := [(1900,0,0),(5022,0,1),(4716,0,2),(4440,0,3),(3795,0,4),(5074,0,5),(4029,0,6),(4807,0,7),(4980,0,8),(4309,0,9),(4768,0,10),(4567,0,11),(4180,0,12),(2123,1,1),(4372,1,2),(4498,1,3),(5031,1,4),(4172,1,5),(4737,1,6),(4209,1,7),(4322,1,8),(4521,1,9),(4362,1,10),(4745,1,11),(4772,1,12),(0xfb336,1,44),(0x1808ab,1,54),(0x157c88,1,60),(0x486d75,1,63),(2555,2,2),(4547,2,3),(4785,2,4),(3946,2,5),(5539,2,6),(4179,2,7),(4100,2,8),(4737,2,9),(4280,2,10),(4115,2,11),(4726,2,12),(2282,3,3),(4477,3,4),(4549,3,5),(4491,3,6),(4525,3,7),(4515,3,8),(4505,3,9),(4532,3,10),(4531,3,11),(4542,3,12),(0x3491b,3,13),(0x8bede,3,30),(99998,3,40),(0x7b9ba,3,44),(0x8ed89,3,47),(0x5968a,3,50),(0xcb8d9,3,63),(1779,4,4),(5251,4,5),(3856,4,6),(5242,4,7),(4663,4,8),(4590,4,9),(4599,4,10),(4172,4,11),(4263,4,12),(2027,5,5),(4803,5,6),(4091,5,7),(4514,5,8),(4503,5,9),(4518,5,10),(4841,5,11),(4614,5,12),(2326,6,6),(4712,6,7),(4393,6,8),(4426,6,9),(4429,6,10),(4140,6,11),(4621,6,12),(1826,7,7),(5163,7,8),(3862,7,9),(4721,7,10),(5356,7,11),(4425,7,12),(1778,8,8),(5395,8,9),(4168,8,10),(3913,8,11),(4822,8,12),(1769,9,9),(4757,9,10),(5350,9,11),(4451,9,12),(2228,10,10),(4371,10,11),(4636,10,12),(1938,11,11),(4409,11,12),(2145,12,12),(0x21195,13,61),(13398,15,59),(45066,24,35),(85471,32,46),(2093,33,39),(0x4c87a,33,50),(0x4e404,34,50),(0x1bc756,35,36),(0x1a454e,35,46),(0x13b555,35,48),(0x17ce73,35,54),(0xebb44,35,56),(0xa7a85,35,60),(0x217d66,35,61),(0x1602b3,35,63),(0x655a2,36,36),(0x65a72,36,47),(0x14dd32,36,56),(0x2fb7f,36,62),(0x132087,36,63),(21667,39,46),(5942,39,51),(10780,39,54),(0xdef71,43,51),(2821,43,56),(0x27dce,43,57),(0x2184d,45,56),(0x26db6,46,51),(0x93935,46,54),(0x21512,46,57),(0x47f9a,47,47),(0xa7ac9,47,59),(1585,48,54),(0x6aea3,50,51),(0x2490e,50,56),(0x20a070,50,57),(0x3efe4,50,62),(0x825ba,50,63),(0x2d9fc,51,59),(0x556c1,51,61),(0x23cd9,52,59),(0xbd5c6,54,54),(62724,54,57),(0x2d37b,54,60),(83892,54,63),(53792,57,59),(0xc65b9,57,60),(0xc3af8,59,59),(0x50052,59,63),(0xea2b6,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(650,![8,-1,-40,0,6,11,-32,10,7,2,6,14,-7]),(49291,![0,3,2,0,1,-1,-1,1,-1,2,-4,4,-3]),(946,![25,-18,-13,0,40,-29,22,-39,13,-20,2,29,5]),(711,![29,-11,-18,0,18,-13,11,15,-40,37,-15,-24,13]),(544,![11,-23,25,0,2,15,-30,7,-20,-23,-15,19,40])]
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
theorem conclusion : AffineWireTree.Solves t17172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17172

namespace W113Vega13.C00.N17174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x14e24834,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x131047f3,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x620be6f,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013801360132020108]⟩,⟨2,0x595908a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4cfc57d,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3222562,0x1002011010011,[.raw 2 0x1ff5df5 8 0x136020138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17174.length) := [(0xa374b,0,0),(0x146ff3,0,1),(0x14732a,0,2),(0x14701c,0,3),(0x146fd8,0,4),(0x1470c6,0,5),(0x146fac,0,6),(0x146dea,0,7),(0x146b19,0,8),(0x14709c,0,9),(0x146ea4,0,10),(0x146d8d,0,11),(0x146bc6,0,12),(0xa37bb,1,1),(0x1470e3,1,2),(0x146d47,1,3),(0x146fc1,1,4),(0x1470c9,1,5),(0x146f6f,1,6),(0x146d73,1,7),(0x146c44,1,8),(0x146fab,1,9),(0x146cc9,1,10),(0x146f1e,1,11),(0x1470cb,1,12),(0xe0ce5b7,1,45),(0xa36da,2,2),(0x146a84,2,3),(0x146c0a,2,4),(0x146dc2,2,5),(0x146e60,2,6),(0x146ff2,2,7),(0x146e09,2,8),(0x146eb0,2,9),(0x146de0,2,10),(0x146f65,2,11),(0x14771e,2,12),(0xa35e7,3,3),(0x146a3c,3,4),(0x146e6a,3,5),(0x146db0,3,6),(0x1471e8,3,7),(0x1472cb,3,8),(0x146ac6,3,9),(0x14734c,3,10),(0x146def,3,11),(0x14774e,3,12),(0x127a27b4e,3,35),(0x93cc929c,3,46),(0x6ac686b,3,47),(0x5aa7ac73,3,49),(0x115bb3dfa,3,50),(0x28ec6134,3,57),(0xa384e,4,4),(0x146c84,4,5),(0x146f62,4,6),(0x147220,4,7),(0x147043,4,8),(0x147080,4,9),(0x146e5a,4,10),(0x146ec1,4,11),(0x14706c,4,12),(0xa3632,5,5),(0x146e01,5,6),(0x147203,5,7),(0x146fb5,5,8),(0x146f60,5,9),(0x146fae,5,10),(0x146ff8,5,11),(0x1471fc,5,12),(0xa3783,6,6),(0x146fa2,6,7),(0x146fb0,6,8),(0x146f8e,6,9),(0x146e52,6,10),(0x146f99,6,11),(0x14700a,6,12),(0xa37d1,7,7),(0x1469c4,7,8),(0x1471ec,7,9),(0x146ef0,7,10),(0x146c93,7,11),(0x146bb0,7,12),(0xa3bbf,8,8),(0x146be9,8,9),(0x146f51,8,10),(0x1471b5,8,11),(0x146c37,8,12),(0xa376f,9,9),(0x146f18,9,10),(0x146df5,9,11),(0x146dea,9,12),(0xa38b8,10,10),(0x146e31,10,11),(0x146f2e,10,12),(0xfb7f8f0,10,57),(0xa37c4,11,11),(0x146fe1,11,12),(0x21e60bc8,11,36),(0x720d3572,11,50),(0x7781b497,11,54),(0xa31f2,12,12),(0x16c4dfd,12,50),(0x46bf97c8,12,57),(0x3276fbdf,12,58),(0x23496737,13,46),(0x14478657,13,50),(0x19d16fa1,13,54),(0x228b4f1c,13,57),(0x1747a22,14,46),(0x3282c41,15,57),(0xe2511d1,16,43),(0x21d6526,16,54),(0x21039675,17,35),(0x1c7bc27,24,35),(0x20a7bce,24,47),(0x23966f3,24,58),(0x46646d8,26,58),(0xb577545,29,44),(0x1cba68ce,29,50),(0x33b252f,29,54),(0xf6c962d,29,58),(0x1597bce9,32,46),(0xf355c19,33,44),(0x21e4adc,33,49),(0x1b8f857d,34,44),(0x2d3e6764,34,45),(0x8bcdeec,34,47),(0x481b4854,34,50),(0x65a1104,34,53),(0x144b253c,34,54),(0x1c03a33d,34,58),(0x87e9c6d9,35,46),(0x1e67e4b9,35,48),(0x3308dc99,35,50),(0x15418dcd,35,56),(0x549daacb,35,57),(0x3befd5,36,39),(0xe4652f,36,51),(0x28322881,36,56),(0xa9f8ed,39,46),(0xaefe8,39,54),(0x2c0ace9,43,43),(0x11397bb3,43,48),(0xcbd4f9,44,44),(0x1fa97a8a,44,49),(0x2ffd4194,44,56),(0x9879cfc,45,48),(0xee7ebfd,46,51),(0x6a12828,47,50),(0x51862c92,47,57),(0x40d4131e,47,58),(0x499e49ab,48,50),(0x25be8698,48,54),(0x1bc5db4,48,57),(0x3e1d2f71,48,58),(0xee88af6,49,51),(0x34bfde0e,50,51),(0x7612217,50,56),(0x6d2412e1,51,57),(0x3e3dc092,52,58),(0x3a3bfaf6,53,57),(0x468e25c9,56,57),(0x29bf810,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cf0dc2,![4,-4,-2,1,-1,2,-1,0,-2,-1,1,1,-1]),(0x1041a34,![0,1,3,2,-1,1,0,0,-1,-2,1,0,-4]),(0xbdf59,![4,-13,-27,-21,7,-8,-3,2,12,19,-13,1,40]),(0x3f893,![26,27,-3,17,-26,-31,-15,40,-13,3,6,17,12]),(0x14d4f8,![11,8,15,40,32,5,11,-33,-12,-3,-39,3,9]),(0x62a35,![32,-21,22,-15,4,17,-4,-8,-35,-40,19,7,-19]),(0x7bcfd,![23,-12,-39,1,1,5,1,2,-2,-13,0,-6,40]),(0x1165f8,![4,24,12,40,-34,-1,-13,28,-26,-4,9,6,13]),(0xa5527,![12,11,-3,-25,20,-5,2,27,-40,32,-18,-10,-1]),(0x48c3e,![4,-24,-40,2,-4,-5,-6,35,4,-7,36,-22,13]),(0xa9b12,![29,8,25,-3,-19,3,-5,8,-40,-15,19,-8,-5]),(0xed93a,![11,-3,-24,-40,-21,-10,-5,30,10,-17,26,-12,29])]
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
theorem conclusion : AffineWireTree.Solves t17174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17174

namespace W113Vega13.C00.N17177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb1f4059acfa1dda12514,0x11012000011,[.raw 2 0x3d77ff5 10 0x13c02013b0134012c06]⟩,⟨2,0x1cdfcd1c4988e008635d0,0x11021000011,[.raw 2 0x3d7dff5 8 0x13c020132020404]⟩,⟨2,0xf7c5acd8cac61b50043c,0x21011000011,[.raw 2 0x3f75ff5 12 0x13c02013b013a0131020408]⟩,⟨2,0x11795d8596e23969263e6,0x1001210101100,[.raw 2 0x1f7775f 12 0x1380136013206012f020104]⟩,⟨2,0x205681c3d74a8b49898a,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0xcd0c3e83a7851ab42554,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x8b23e6b2e5d24da41b62,0x1001210110100,[.raw 2 0x1f775df 19 0x5310a30052f052c0219061802100f0f013902]⟩,⟨2,0x43a2111cd68e6273d74e,0x1120100111100,[.raw 2 0x17df55f 12 0x13b013a0131020408013c02]⟩,⟨2,0x2b3a31303b65c2351364e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x5791ed54518a6ac5dd22,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b53635164d2b6780ab8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1738f10cb6973fcec9ca,0x1100210101100,[.raw 2 0x17f775f 17 0x13202053c053a0221041d021902180a0d]⟩,⟨2,0xab8420e11ad8ca1a4514,0x2110010001111,[.raw 2 0x35f7f55 10 0x13b02013a0136013106]⟩,⟨2,0xdeaf546860332e8e786,0x2001011010011,[.raw 2 0x3f75df5 10 0x13602013b013a013106]⟩,⟨2,0x106f192791ecb158f59ce,0x1001010210011,[.raw 2 0x1f77df5 27 0x1360222040a3c053a0a3905380a32052c0a2306200211020e1915]⟩,⟨2,0x7195b80f4f7b4a528c,0x1001012010011,[.raw 2 0x1f77df5 25 0x136020a3c053a0a3905380a32052c0a2306200211020e1915]⟩,⟨2,0xbee4351412252f4250e0,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205310a30052f052c0219061802100f0f]⟩,⟨2,0xd253f99c96f7cc6dfec,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13a0136013106013b02]⟩,⟨2,0x15ace7ffaf4ca867e65a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0136013106012d020304]⟩,⟨2,0x108f4ba181efcd347408,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x38361b25abb0d0f5d5f2,0x10102101100,[.raw 2 0x3ddf75f 16 0x13c013a012c020308013b0136013106]⟩,⟨2,0x748ec8a9bd59de225c5c,0x110102101100,[.raw 2 0x35df75f 25 0xa3c053a0a3905380a32052c0a2306200211020e1915013602]⟩,⟨2,0x8e08a9e35e47b611cc0c,0x2110100101100,[.raw 2 0x35df75f 10 0x13b013a013106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17177.length) := [(0xf0e081758d6cc1bd1458,13,24),(0x36d74d6c4d05818b9c5b4,13,46),(0x1c00ba57757c39037b1ae,13,57),(0x1ee52b64d2cf74a61fda,14,39),(0xd9a6f7fe408d4a7686a,14,45),(0xddc7380f4c2e8bbc026c,14,54),(0x3b38bf2fd6c7e1682d46,14,57),(0x5b86bb189b8e1d2cc1dd0,15,50),(0x1b5ead325b11f8d4bebd4,15,57),(0x161583a22436e6e6d67a8,15,59),(0x2e303d24be29920c7dc0,16,24),(0x1c6b1d651919db4b00722,16,59),(0x2660ec846c3beb37274,17,17),(0xa8215af7bfeb4b7de1718,17,35),(0x172f0886435658a1b1d2,17,39),(0x401e1370e38d96f0c3980,17,54),(0x386e0a20b84480952b758,18,35),(0x22cdfff86c725e7204f4,18,54),(0x3773e4f0db9f0766578aa,19,54),(0x90050839255bc37029d2,21,58),(0x9e3b962e2a86bc683650,22,54),(0xdec180b59cf882d168a0,24,24),(0x3cdf79e375f2f1d1cecc0,24,49),(0x1efb054cc43115c59ee8,24,50),(0x13431308b324d142b2dce,25,46),(0x1ce8d3057a12f08f2f0cc,25,48),(0x5d98fcc4739face9d9ede,25,58),(0x7f95e8b0d11c08a0edeb4,26,35),(0x26e55a323773b8dcb6e62,26,50),(0x13949ce67926027b3bc8e,26,59),(0xc7d3c15574b5da88952c,29,29),(0x33a76d266a6da53df8aec,29,36),(0x3cb15847add9ec7f61b26,29,44),(0x7ce5fecb01d0f31a5660,29,47),(0x4e61505067e5049f8fb42,29,50),(0x45744a047252cda2022a0,29,57),(0x2ee42281b1fb2bbc8decc,30,46),(0xb493f19d5b16259c8560,30,58),(0x55c67bf3e66233fc611ac,31,35),(0x21e7aac7faee0a9a218f4,31,58),(0x413afb8fa624f1e9165aa,32,57),(0x7860b25fa250e9f2ecf80,32,58),(0x25867d5ca0647a9453144,33,44),(0xb631aec4debe899e09ee,33,59),(0x79d63b7cbefde2f4f35d8,35,46),(0x5834da2ee8a18914e917,38,50),(0x2c66bc98f7fe8af215b0,38,60),(0xe16e98a01e2b7f31f,39,39),(0x224d602e07c6b054648e,39,44),(0xf46cd63eb25a956cfed,39,58),(0x3cd7d6a83c73755eb396,39,60),(0xbe4a7a0d63ea6a818c7,40,60),(0x1c045f6e4344386518c,41,46),(0x21d2937d0c1a779894df,41,47),(0x20397bd8445124158c60,42,59),(0xca899f86ec1d848a04a4,43,58),(0x38d315f218e489ecb4a00,44,51),(0x1051a31e41224f328dd44,45,58),(0x77efc4aa01161ec10cee,46,46),(0xe7ae85067490f0db563d,46,49),(0x14f1cd77f4ffc895357a7,47,47),(0xd34d5b43fce3aa0cc939,47,57),(0x10578469ab290ad15958ed,50,56),(0x22b68e66c48cc0ab50e7,51,51),(0x2e6ccb9979cd85946114b,51,57),(0x3310d7c69ff6d7a4fc5db,51,58),(0x3b7998d2d3330b28c920c,58,58),(0x6a10588a6e93c2c3905ed,59,59),(0xa5e56cc04720fc9c8ce5b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17177

namespace W113Vega13.C00.N17178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x604c5e0c2a0ef1cb58,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x552a99a5d210eef8fa,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a3c053a14390f3605300f2e01270a220c1814012315]⟩,⟨2,0xda1caeb713bbf6ba5a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x2959f6d5b3cafd3ab0,0x110101011002,[.raw 2 0x35ddd7f 17 0x13c01390135012f0209013c012e012b06]⟩,⟨2,0x27520f23b593cabe2c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a2b90d0169ef92fae,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x1658caa8d4ec5f256c,0x1001210101110,[.raw 2 0x1f77757 25 0xa3c053a14390f3605300f2e01270a220c1814012315012f02]⟩,⟨2,0x3dbd123abb92f1f0e0,0x1001210101100,[.raw 2 0x1f7775f 12 0x1380136013206012f020104]⟩,⟨2,0xd9c46d243f90f93fbe,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,0x3aca4e10fc9e39c69e,0x1001210110100,[.raw 2 0x1f775df 19 0x5310a30052f052c0219061802100f0f013902]⟩,⟨2,0xa1acb11582f946b0a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c0138013606]⟩,⟨2,0x20139dc246dff2b4d0,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205310a30052f052c0219061802100f0f]⟩,⟨2,0x2eb7097745526efb20,0x2110010001111,[.raw 2 0x35f7f55 10 0x13b02013a0136013106]⟩,⟨2,0x7d70a652ec29191f78,0x1001012010011,[.raw 2 0x1f77df5 12 0x13602013a0131012d020308]⟩,⟨2,0x2a3f3473fe2572323c,0x110102101100,[.raw 2 0x35df75f 12 0x13a0131012d020308013602]⟩,⟨2,0x24595ccb7cf893777c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17178.length) := [(0x928951104f2b4842e24,3,59),(0x75a912de9ffc6cf5d2,3,60),(0x1addbc04fa5a173ca4e,11,60),(0x146f64f01e7fe5696e8,13,46),(0x237a2c0f07b4cc194e,13,50),(0x21537a2118b88df6da6,13,54),(0x322ecf6c3fcd3d13290,14,35),(0x83aecee8db5cbb0ea0,14,45),(0x604f4e45fea95591c8,14,51),(0x1a224b9f296c48c760,14,54),(0x722b212fb165687db0,16,46),(0x6ce10549cdfcee3600,17,35),(0x7dee962560c93998e0,17,59),(0x313cdaab9382be1f90,18,35),(0x2d4a6d0a05444cc8b2,19,54),(0x44cc5bcc51474d4c4e,22,54),(0xa168632eb0c5ae89d8,23,35),(0x23ed3055bf314af2a90,24,49),(0x26544738dcc5f00e94c,24,50),(0x22b64fb06ae0c2e81c,25,35),(0x644d3a8feb8fd6d8c2,25,46),(0xdeada48800bf78932a,25,53),(0x17aed132d116686b818,25,54),(0x6dd3f72846d16df7bc,25,57),(0x23ec8c173563287550c,25,58),(0x363b2002ce72f0fec2,26,50),(0x56c19a4f2c3f96e48,26,54),(0x10054b1e1f19d5443f4,26,57),(0xebd85df8d3dd8045ae,29,49),(0x1ff92b2e8c6857751ca,29,50),(0xbec88d785dadf513e,29,54),(0x14c6f11a8dff366f0ea,29,57),(0x8a7b56b61bf8ea32de,30,46),(0xace94a9110f104c3aa,30,58),(0x1965fd22f46372729de,32,46),(0x3a9cd973d6109c62848,32,57),(0x1d9929ba3605cdfa62e,33,49),(0x4f90c4137983cb69f16,34,50),(0x13a510f60a78e92b198,34,53),(0x18c97e1b8151723a9ba,34,57),(0xaad6fea91bfb889d2b4,35,46),(0x7cd9e15fafe1eccbfb4,35,52),(0x41ac549cb8e9d0e5b62,35,57),(0x22ac91fa37ff83ea87e,35,58),(0x13618bc8ced81ebd6,39,39),(0x29caf7c37de4b76c1,39,51),(0xd2c611c0e67a47e9c,39,53),(0x22a7a677a8f3b21716,39,54),(0x1aa66660fcbf09eaf9,39,56),(0x14a3da8a603487c3e4,40,53),(0x1d9ad61816f4fb728f5,43,46),(0x84cc3e6bd10dc0f93e,43,53),(0x18a4bb98718f1e7a235,43,58),(0xa3f48c6d89f9ed1b04,44,45),(0x16cc07ce8675b7cb9c3,45,45),(0x67589e925ecd3ef1b7,45,46),(0x1e92de6362e3491df10,45,56),(0x251b83996999176eda8,45,58),(0x1430af6000abb37ef9b,46,47),(0xfde1dd85c0ca1c48d6,46,51),(0x14ee0029ba5cc8f59a4,47,47),(0x1796c8af3bf8751cdc,47,49),(0x4323758d3a78d3351a2,47,57),(0x1616219fb3f81943e6f,49,51),(0xaf51d84cff02189eee,49,53),(0x52f294f19d114c401c5,49,60),(0x330d534a47c379818af,50,51),(0x7a6aa685975b58ddb6,50,53),(0x33bd82342cd6f0e0533,50,59),(0x2230bfa44e13731ce36,51,54),(0x3e8a99087b590a00e76,51,57),(0x32dfc05528dd83ea0f9,51,58),(0x2e8281de62f678a018f,53,58),(0x2b415dc95da5aca008a,58,58),(0x2f31899afe42834121e,59,59),(0x2ce2148ff2704f102bf,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t17178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17178

namespace W113Vega13.C00.N17180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x19859a0,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x2306749,0x1001210101110,[.raw 2 0x1f77757 12 0x13801360132020108012f02]⟩,⟨2,0x15891636,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2e26321,0x11012001011,[.raw 2 0x3d77f75 8 0x13c02012c020c04]⟩,⟨2,0x5d23917,0x1001210110100,[.raw 2 0x1f775df 30 0x143b0a3605330f324b30052f3c2c022914223218020f020d018c19013902]⟩,⟨2,0x60baaf3,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9d4c0f0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x19a2ff2,0x2110100101100,[.raw 2 0x35df75f 8 0x13a020b04013602]⟩,⟨2,0x2d8e978,0x2001011010011,[.raw 2 0x3f75df5 8 0x13602013a020b04]⟩,⟨2,0x53b1d23,0x1100210101100,[.raw 2 0x17f775f 29 0x132020f3c0f3b143a053505330f3014240621141d021a081904183719]⟩,⟨2,0x5b437,0x1110210001111,[.raw 2 0x15f7f55 25 0x1939193219300a240421021d041a0218040f040d2315013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17180.length) := [(0x3253b,0,0),(0x64c6c,0,1),(0x64ba3,0,2),(0x649fa,0,3),(0x64937,0,4),(0x64b1f,0,5),(0x64b2b,0,6),(0x64996,0,7),(0x64dde,0,8),(0x64a0a,0,9),(0x64e59,0,10),(0x64c4d,0,11),(0x64971,0,12),(0x32738,1,1),(0x64bcb,1,2),(0x65012,1,3),(0x64edf,1,4),(0x64cff,1,5),(0x64b79,1,6),(0x64c44,1,7),(0x6479e,1,8),(0x64d76,1,9),(0x64509,1,10),(0x646ed,1,11),(0x64f81,1,12),(0x324fd,2,2),(0x649a3,2,3),(0x64d48,2,4),(0x649de,2,5),(0x64a44,2,6),(0x64bb7,2,7),(0x64c8b,2,8),(0x64ba5,2,9),(0x64a3e,2,10),(0x64ba8,2,11),(0x64f40,2,12),(0x32563,3,3),(0x648c1,3,4),(0x64c29,3,5),(0x64a17,3,6),(0x64b2c,3,7),(0x64de8,3,8),(0x64bb2,3,9),(0x64ac9,3,10),(0x6477d,3,11),(0x64dc1,3,12),(0x24e189c61,3,35),(0x7efda4cb,3,44),(0x67c22c22,3,50),(0x32625,4,4),(0x64a51,4,5),(0x64a3a,4,6),(0x6482b,4,7),(0x64d6a,4,8),(0x64b59,4,9),(0x64b2a,4,10),(0x64f06,4,11),(0x64d62,4,12),(0x6245f928,4,59),(0x325dd,5,5),(0x64b1e,5,6),(0x64d8d,5,7),(0x64aef,5,8),(0x64cdd,5,9),(0x64a02,5,10),(0x648ba,5,11),(0x64d68,5,12),(0x325ae,6,6),(0x64d03,6,7),(0x64b99,6,8),(0x64c31,6,9),(0x64bda,6,10),(0x64b1a,6,11),(0x64c74,6,12),(0x326ee,7,7),(0x648f4,7,8),(0x64f0e,7,9),(0x64a55,7,10),(0x64bcd,7,11),(0x64995,7,12),(0x3263f,8,8),(0x6471c,8,9),(0x64e2d,8,10),(0x64b89,8,11),(0x647b9,8,12),(0x327e2,9,9),(0x6474f,9,10),(0x64905,9,11),(0x64f41,9,12),(0x3288f,10,10),(0x64e04,10,11),(0x645ee,10,12),(0x3262e,11,11),(0x64eca,11,12),(0xf481a82,11,45),(0x4b1a3ff,11,57),(0x32590,12,12),(0x155924bb,12,45),(0x43d72540,12,59),(0xee63b60,13,46),(0x25206477,13,50),(0x11281a5b,13,54),(0x75688e0,14,34),(0x96c4d11,14,35),(0xacbab2,14,36),(0xccf5d33,14,51),(0x123badf8,14,54),(0xd5f57bc,15,50),(0x7ecbc6c,15,57),(0xf6ad19,16,50),(0xa40ecf0,17,35),(0x18c0ed3,17,44),(0x5d22e10,24,50),(0x465e4a7,24,57),(0xc129347,24,59),(0xe1299d6,26,50),(0x31a2c63,26,59),(0xdacbce3,29,59),(0x19746fd4,32,46),(0xf2c5b82,32,57),(0x1edce7a6,34,45),(0x338218e6,34,59),(0x9ff6bba9,35,46),(0x18440fd4,35,47),(0x33a81098,35,48),(0x174076aa,35,50),(0x5191fd5,35,53),(0x94ec5b35,35,54),(0x49ca956,35,57),(0xaadf300c,35,58),(0x1d61b31b,36,58),(0xc0aad0b,36,59),(0x885ae5,39,46),(0xea7b6,39,50),(0x25dbfbe7,44,44),(0xea1a468,44,47),(0x276299f5,44,49),(0x252ece81,44,58),(0x24ba4329,45,46),(0x5c503c7,45,48),(0x277ecd4a,45,58),(0x807aa66,46,47),(0x8b8ae73,46,51),(0x11da075a,46,54),(0x3d935b75,47,57),(0x98596c0,47,58),(0xcbff10a,47,59),(0x42dfe254,48,50),(0x16d9901c,48,54),(0x256fac,49,54),(0x1e2e7d45,50,51),(0xedf80ac,50,53),(0x2a27e6f9,50,56),(0x11bf349b,50,58),(0x5791f386,51,57),(0xb54699b,51,58),(0x1496962b,51,59),(0x1f0ca447,53,57),(0x63d4ea8,54,59),(0x86e8176,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf4fe5,![17,1,8,40,23,5,6,-11,-17,7,-28,16,-20]),(0x1513095,![2,-1,0,-1,3,0,-1,-2,1,-4,0,0,2]),(0xcc907,![14,-1,-7,-5,-14,-4,6,-18,10,-11,25,19,-40]),(0xe0f75,![6,23,23,22,38,3,-5,-40,-3,-9,-29,14,4]),(0x4e2ab,![6,7,-2,39,-14,12,0,-5,7,-16,6,-40,-22]),(0x63b27,![4,-25,10,-12,2,-10,-3,-30,29,-36,40,26,-31]),(0x1079e19,![1,1,4,4,-4,-1,-4,4,-1,-4,1,4,4]),(98997,![12,-17,25,40,26,13,7,-12,-22,-23,-4,-34,-11]),(0x6e147,![16,-6,3,-17,40,4,-4,-17,-7,1,-31,30,18]),(0x6639c,![9,-11,-24,0,7,-7,-3,38,-12,12,-14,-33,40]),(0xbf9627,![0,3,3,0,-1,0,0,2,-4,2,-1,1,0])]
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
theorem conclusion : AffineWireTree.Solves t17180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17180

namespace W113Vega13.C00.N17181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2e490f9a2a26e12ba857fa,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013c020304]⟩,⟨2,0xafc8121a890143621bb0c6,0x2100100111100,[.raw 2 0x37df55f 8 0x13c020304012b02]⟩,⟨2,0x46e8bac8a0fd3a0fa43336,0x1001210101100,[.raw 2 0x1f7775f 12 0x1380136013206012f020104]⟩,⟨2,0x699cf5a3c909893d07ba2,0x1001210101110,[.raw 2 0x1f77757 27 0xa3c053a14390f3605300f2e01270a220c18140314012317012f02]⟩,⟨2,0x29d89c68e46b6568ef920e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x5fba27aacb044a17f5fd8a,0x1001010110102,[.raw 2 0x1f775df 25 0x1e3c053a193505320a300f2e021a04190212020e1e15013902]⟩,⟨2,0x14bcfbe47c80595b4239a2,0x2011011001011,[.raw 2 0x3d75f75 8 0x12b020304013c02]⟩,⟨2,0x11688e2251116af812a4b8,0x11011021011,[.raw 2 0x3d75f75 8 0x135020104013c02]⟩,⟨2,0x2d3c7877ef9973079ed256,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020a3c053a14390f3605300f2e01270a220c18140314012317]⟩,⟨2,0x101cccb019c4c1b75e6d6a4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x65174f7ad482c3b716e28,0x110101011002,[.raw 2 0x35ddd7f 12 0x13c0139013506012e020c04]⟩,⟨2,0x5af26eb5040cd0f6592610,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6f4d2c7b7e3d2560ea05d0,0x1001012010011,[.raw 2 0x1f77df5 25 0x136020a3b053a0a3905380a32052d0a230620040e0a031915]⟩,⟨2,0x4af0da1aa927a98f91c818,0x11011000211,[.raw 2 0x3d75ff5 12 0x1380136012d06013c020304]⟩,⟨2,0x11526229535c815f3c0238,0x110201001011,[.raw 2 0x35fdf75 19 0x13902053c053b1930052d142c01291618370f]⟩,⟨2,0x3cc994b1c78937501f87da,0x110101001012,[.raw 2 0x35ddf77 25 0x139021e3c053a193505320a300f2e021a04190212020e1e15]⟩,⟨2,0x19be2ae146e0515bec3298,0x110101201100,[.raw 2 0x35ddf5f 27 0xa3b053a0a3905380a32052d0a230620040e0a0319150136022204]⟩,⟨2,0x40a5341e4c88b3242f51a,0x10102101100,[.raw 2 0x3ddf75f 14 0x13b013a012d0203080136020b04]⟩,⟨2,0x76bb7b97a2469fdfaaa62,0x110102101100,[.raw 2 0x35df75f 25 0xa3b053a0a3905380a32052d0a230620040e0a031915013602]⟩,⟨2,0x359d4511f0ff32e4ffcea,0x2101111000,[.raw 2 0x3fdd57f 10 0x13b0203040130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17181.length) := [(0x15c1dc0fcd964f5974c92e,3,39),(0x12ce301b1f46a610cce40ec,11,17),(0x29787d951e9859ccf6ab1c0,11,24),(0x2a75178dbfafcf15c55448a,11,50),(0x54a3e987307805ffc4344a,13,46),(0x1cdd8a3ca6f62efa21e84ba,13,54),(0x176ef5e2ca9fcd041018010,13,57),(0x10bdcc5909b702c8d00125c,14,35),(0x21fd2a86f58f684a77e13be,14,45),(0x2b7a57493e98445195b05c,14,51),(0x1d082eac52b7f50781b96c6,15,50),(0x35089a009a60147da857e6,15,57),(0x4a7be672bf2d303b3f2f7e,16,56),(0x11e2037bd775d6e3479a2ec,17,35),(0x31450f73f74df5ca3584ec,17,60),(0x5de147121b3aab26628b34,18,51),(0x8c7b7b14bc3d38fd8e3ba,20,59),(0x19b8722711e40d7c0f3c0ec,21,35),(0x19b8d0e57ad7e3012992f16,21,59),(0x5de5b248f2e6b30ebe89a6,22,54),(0x4ccf5804c34c11089c3730,23,35),(0x137127d77234e1984c5a96,23,53),(0x341aad96846ef1f6c35870,24,35),(0x22092ef0fc2a0ca9e299c,24,39),(0x12209c9c46d6e95c7dd128a,24,49),(0x119b07bf4f4019b73079bf4,24,50),(0x159a1ac60be4ea48b130254,25,48),(0x56c461e4b03de03b1356b2,25,54),(0x149bddd1b7da702dea1e9e0,25,58),(0x9995d1f2f828d0c246f412,25,59),(0x480f2ac1f50c3e2b35050bc,26,35),(0xad02148734676759abf868,26,50),(0x17366c43530444636edd3a0,29,47),(0x1e3e2da56de9b081c9c734e,29,50),(0x1170da2b22a904139582f50,29,57),(0x6c38b5c646cbab0d38ed16,29,59),(0x3e7b25984a2e9dec46bc0,30,46),(0xc24c7a2981dfb07c76863a,30,57),(0x1725074d5f53e821f8bbaa8,31,35),(0xeb8a6a25228576f977c91e,32,46),(0x1df5d71a0cc141fd516cb70,32,57),(0x12e6b1a35a6aec07969d98e,32,59),(0x10adb84b43fcfad8d66f1ba,33,50),(0x6bba20ac6c782810c8ab08,33,57),(0xf0b77947d217e9d8907c3c,33,60),(0x1123152288e4d0de448df5a,35,58),(0x9349e3d6b26b38b6650f,38,46),(0xbffad2395d77022f1578,38,50),(0x888da92406f10ee59694,39,39),(0x25fcd5052afc307912164b,39,48),(0x7ec87ce59c21022b77161,39,56),(0x1406eb1da24e75e7815dcb,40,53),(0xeab1867face39671e0a11,41,59),(0x241bef6aae1a662af6ff4,42,53),(0xb730fdec1e78868f74bdcb,43,43),(0x15106b0dc6f6bc0f761aae8,43,48),(0x1aec3ae184b179a81e97849,43,53),(0x34e1412287fa6d80489b3f7,45,46),(0x7640b11cad56e2a399323e,45,56),(0x638badd129e4284d7dde958,45,58),(0x1d026622b756cce974c49dd,46,53),(0x148ef025808d82e4b70b80c,50,51),(0x9bcaf0e0594b112339083,50,53),(0x69f5892db9a15a3347af82,50,56),(0x38420c20cc43581c71d749b,51,57),(0x566c581d1eacc8cb1cbc08,51,58),(0x25ebdbda0d88d6402f31a12,51,59),(0x365155799de3b1014e49d8f,53,57),(0x25da2d1f536aca3c82025a1,53,58),(0x3ccce46df1f5b0bfaa04273,58,58),(0x31332d6c36da0d893c33e,58,59),(0xbc4e0ae5d3b154e532af18,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17181

namespace W113Vega13.C00.N17185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1cea04c96e6569668796,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x261f7009866188e707d2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x6423cd67a6d4debb316,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1f3a464692865d97502,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x3bf4e09c89a01c4f468,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12482d136df96efeac66,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x1017a88d1696f61146c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x81c7ec0a07e8c892ce,0x110210000111,[.raw 2 0x35f7fd5 19 0x13b013a013301320130012e0224020f013402]⟩,⟨2,0x5799ee1e0ad389067ce,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17185.length) := [(0x5f4061d5fe1067bc94c,1,17),(0x21deebd3782760daa5a6,1,52),(0x42a0fb90c52f5a931ffc,3,13),(0xf42058df49f55b8dd3c,3,16),(0x3d044484da5ff84923c4,3,17),(0x302cceb3e0bec831e880,3,32),(0x540ac85aab3019b05010,3,33),(0x32c036f050e2da080d4,3,39),(0x117d30ec20c652bf4eb2,3,51),(0x4c9b20d9c1a7f7d5a37a,12,46),(0x11596cbf5acbbc0a21164,12,56),(0x122b76f054cca9620330,13,24),(0x2e81476eb855d578fa52,13,46),(0x38eb47766629823ab954,13,50),(0xd38f18d2b3b82b50c54,13,54),(0x285b8b8c2b7ed8c0d94c,15,59),(0x5312bfd891df2e29fc,16,39),(0x49cbeb9633fbbdfb55c,16,43),(0x252f5129acc5abb6ff2,16,50),(0xbb2ebab699918bc3480,16,52),(0x10b2f98d9ede99e34ff2,16,53),(0xc6f339d157b84bbec82,16,58),(0x262d83c8c98933b2ef0,17,17),(0x800ae916be5ecc49b46,17,49),(0x250e0c8f7289233aeec,17,56),(0x2e5c68b82fc28b612550,18,35),(0x11d951d7c4cb2012ebba,20,59),(0x121587b4d645b91f3a54,22,56),(0x119d5e19d87e06511f34,24,24),(0xce3484c491c00813c8,24,29),(0x7c297f4e9a40bba2a6,24,38),(0x4a9e9b3b553cdc8e680,24,39),(0xfc78bc2600b1bf22c62,24,49),(0xc92d0af56f9b3bb7a6a,24,52),(0x10e32ffbb9c407994a90,24,58),(0x3289e519e697fba63ee,24,59),(0x23ce2bd2905b3f28f1a2,25,58),(0x8a83d8b314a3858d7138,26,35),(0x24b206834ee8f99f3990,26,56),(0x5c0356f33e90e867afa,27,59),(0x22117901a3b951f9962c,29,49),(0xd9c115444aa63a6b7c2,29,54),(0x3518937e7f5090c7f154,29,56),(0x2a51efa6a08eced386b8,29,59),(0x35ceb1c8956650605264,30,59),(0x478e77f5f4e36e041df4,31,35),(0x63555cdcc59b06cb81e,31,58),(0x8975304f50d934ab0cc,32,32),(0x3ddb557c0088d5e69dfa,32,46),(0x41306e6264a84dddbc00,32,59),(0x3c50ac2a773e61ca88b4,35,35),(0x11dce1e985881c613f44,35,39),(0x4353cd9f966e95a56e3e,35,46),(0x1a60ee1958601854bcf,38,59),(0x1b14fdbcd2314f5a671,39,45),(0x57d724e50eaf6f30415,39,48),(0x11650674abbe855a98e,39,50),(0x15bf1e9fdfc0aca7000,39,51),(0x3be05c95ac749543633,39,56),(0xb23103f7accd616576,39,58),(0x73fbfe1a7afbd2620d,40,58),(0x165690b8002cd2f76ed,41,59),(0x8383df8c389ca60cd3f9,43,43),(0x2ef95d1b5e88c32fb8e,43,48),(0x12da8c6c4b280abdad04,43,55),(0x449e8c5a4f95f0240a23,43,58),(0x4870b133bfcd74853da2,46,48),(0x17a18926a26114f4567,46,51),(0x562e782465117f635c29,48,50),(0x140e85473090f4508e54,48,54),(0x44f8a506629bef37270c,48,56),(0x742f67615532b666409,49,49),(0x5808e8eabaa34b06b35e,49,52),(0x16c1853b53f4f6ad8f04,50,51),(0x2d781d5eaa3154df7135,50,58),(0x22146577abe3fb68e0e,51,57),(0x3caa82588ef225384dc1,51,59),(0x547e34005c63a918dc72,52,56),(0x118b183ec795c4551cbf,53,55),(0xfa21fbb2b0436985313,53,59),(0x31fb741adadcfe1e0a6a,55,55),(0x6e86d31b95966aa7eb6,56,58),(0x1ac73124aa42f8b1ca6b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17185

namespace W113Vega13.C00.N17187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x33eb6e363ab806e8be3692e,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x4453341fe00df944fbca246,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0137012e020308]⟩,⟨2,0x7364e3737da3a4893eae4,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x330706edc69000ae4c132fa,0x1001010101112,[.raw 2 0x1f77757 12 0x13c0137012e020308012f02]⟩,⟨2,0x1e9d2a0bb4addb3527565a,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104012f02]⟩,⟨2,0x1524a2e5fc0a98703a3c48a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a60cf19a23405a5856ddc6,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013c0137012e06]⟩,⟨2,0x738dd083c34137b5344ecee,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013702]⟩,⟨2,0xca5186347a8a2f9684a8c0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x27ddf987418f269622fa00e,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020139020104]⟩,⟨2,0xd67ea12128396f1961d7de,0x110101000211,[.raw 2 0x35ddff5 8 0x139020104013b02]⟩,⟨2,0x165151e9f2115375521adf0,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xa2f7f3ee4aaf879737360e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x29db6fa26c3ea5160a04b1c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xb6c46cf195f1e7a1c3b6e0,0x110101000102,[.raw 2 0x35ddfdf 10 0x1390201360222020306]⟩,⟨2,0x72ea47c054ac285c4ebb0,0x110101001102,[.raw 2 0x35ddf5f 10 0x1390203040136022204]⟩,⟨2,0xdf349213538eb9ce7710de,0x10110101102,[.raw 2 0x3dd775f 19 0x13901370135012e022402220203020f013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17187.length) := [(0x1eeac8d26d821bbea348cda,1,39),(0x6b1d83cfdc9cdeacbf2a53a,1,57),(0x1073ad7993bf588fc4031e34,3,32),(0x10e7b7c36cacd10a48bdb5cc,3,33),(0x1502a736a772a9568d30eb6,3,39),(0x1aa3bcc5c03f143cb083d24,13,46),(0x44384e316fd6877c0a74c70,14,35),(0xbb51a0348e2e695dfd76da,16,50),(0xda79f2801dcb6dee36748e,16,53),(0x4599af71b6e75c6e0b9f9ce,16,57),(0xf8f898b42a03e2c3ac66944,17,35),(0x88ab093bfb775b2d60221e4,17,56),(0x33b97969a36db8338092dae,17,60),(0x1928733b18bd9bf25c2b2c0c,18,35),(0x125a0bafe4c8e69946d584a,18,56),(0x1f5f8be545d4c145527c3fe,20,43),(0x44629e9733a3ea99ce80898,20,50),(0x171562debe0cfe57b8f4492,22,43),(0x2d1cf1909cb0be723a19788,22,50),(0x4ed4088473763ec1c5d9058,23,58),(0x2cfec7bae123ffcf91139dc,24,24),(0x14f16462ab81f4bd164eb20,24,34),(0x52d2e70c1215338cee51b6e,24,52),(0x1de25e491f1a1adb83e23ba,25,49),(0x2b4afa94edcc6a32ce1e2,25,58),(0x3dfe2d75f4f972821452e,25,60),(0xacc0b2400b3b46fc3a9233c,26,35),(0x2d13c88f8e998426e8066fe,26,50),(0x635822261aa547a797791c,29,39),(0x216d66f0163e18cf473a142,29,43),(0x828fb10236b89297f4562ce,29,47),(0x55c4920c15860bf99076626,29,49),(0x9ce18a5d5fe1ede98bf7b10,29,52),(0x24c9453bd42b5c0995c7e5c,29,53),(0x140fcf1204be43fde361c00,29,56),(0xab95ca8f53939c5c40b1132,29,57),(0x37d96ce4681a0bb2e39fe26,30,57),(0xc6b79223fb92c701d7f3ef4,31,35),(0x72fb37d3daa6beb6ecb0ea2,31,56),(0x39d0b05bf15d89febbbe664,32,50),(0x35a4cd2486c39d728d45fac,32,60),(0x43b30b3ff431e6f9351082,33,39),(0x56bb68c59352c5009d3fa28,33,56),(0x338d03b232dcfc8d927e55fc,35,46),(0x8923d07b25dbc561d61f5ca,35,50),(0x54964b76bb9088a29cc50a,36,39),(0x12cf7a4cc7b76a6ad0a6eec,36,40),(0x151110a152b0f0ab817925,38,46),(0xa48240ff0d77b2a71eda51,39,46),(0xb5d4d272c14e67b6869707,39,54),(0x158537511ca00a65b24ced,39,56),(0x5499fbac77b2ed6b70d7a2,39,60),(0x48f5642dc663c62c94ef4d,40,58),(0xd7fea06718bc3411402e89,41,43),(0xa4e788ead7abcb9b6b7c8bb,43,43),(0x11731f339241304265601df,43,48),(0x3ca67cbcaedfda6cb4c62ef,45,45),(0x14dee7f845f7496799741011,45,46),(0x1034b81d8e903cc9e5a752f9,46,51),(0xa8ea9156aed198b353fa677,46,56),(0x1b3189ebe8a966e2f8ea23d3,46,59),(0x25e85ac02e25bd34c87f053,49,49),(0xe6ba38260cae60eb3ec86fa,49,51),(0xf32a09ceb8b054a662a331a,49,52),(0x27a3da367480dbd0a768bee,49,54),(0x20cd3b338eeeead317ab67b0,50,51),(0x116f6074ddf42402611baa49,51,57),(0x257514ae8bbed9090b0cf18,52,52),(0x18d9a880b42cd519df452cf,52,60),(0x3efc758a1dc35bf67a8dc3c,53,60),(0xd3100e416ea3cd7e45108a7,55,55),(0x281f8368ae14931c8fcbbad,55,58),(0x1234b1bed2dd2b039c8091d9,56,58),(0x2c2d4427cd5a86462c008189,56,60),(0x6aa16b14565f2e47649b8a,57,58)]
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
theorem conclusion : AffineWireTree.Solves t17187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17187

namespace W113Vega13.C00.N17189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bd71,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020104]⟩,⟨2,0x39d96,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,75053,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,56504,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02013d022404]⟩,⟨2,0x18bf0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1611,0x1121001010011,[.raw 2 0x177ddf5 8 0x13d020c04013c02]⟩,⟨2,55160,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x28c0b,0x20110101100,[.raw 2 0x3fd775f 8 0x13c02013d020c04]⟩,⟨2,6969,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,44865,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,665,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,83912,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,55993,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d0136013206013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17189.length) := [(2402,0,0),(4924,0,1),(4796,0,2),(4361,0,3),(4279,0,4),(4305,0,5),(4640,0,6),(4714,0,7),(4217,0,8),(4673,0,9),(4918,0,10),(4483,0,11),(4416,0,12),(2116,1,1),(4714,1,2),(4586,1,3),(4087,1,4),(4729,1,5),(4342,1,6),(4932,1,7),(4147,1,8),(4275,1,9),(4836,1,10),(3939,1,11),(4578,1,12),(0x64be6,1,46),(0x28e3b,1,49),(0x9c206,1,53),(12755,1,54),(0xff24e,1,57),(22653,1,58),(1898,2,2),(4585,2,3),(4623,2,4),(4618,2,5),(4652,2,6),(4786,2,7),(4572,2,8),(4365,2,9),(4758,2,10),(4635,2,11),(3828,2,12),(26107,2,39),(2318,3,3),(4457,3,4),(4583,3,5),(4585,3,6),(4589,3,7),(4559,3,8),(4614,3,9),(4581,3,10),(4580,3,11),(0xdf493,3,12),(93597,3,15),(0xea7a3,3,16),(0x2dad4,3,17),(0x536ae,3,26),(0x65a8e,3,33),(0x80419e,3,35),(0x1aaf00,3,52),(0x25f6c3,3,56),(36073,3,58),(0x19ca45,3,59),(0xe1a02,3,61),(1997,4,4),(4930,4,5),(4437,4,6),(4673,4,7),(5042,4,8),(4546,4,9),(4535,4,10),(4666,4,11),(4911,4,12),(2286,5,5),(4775,5,6),(4202,5,7),(4832,5,8),(4187,5,9),(4287,5,10),(4704,5,11),(4480,5,12),(2290,6,6),(4608,6,7),(4597,6,8),(3999,6,9),(4528,6,10),(4309,6,11),(4374,6,12),(2213,7,7),(4040,7,8),(4915,7,9),(4816,7,10),(4357,7,11),(4392,7,12),(2636,8,8),(4091,8,9),(3865,8,10),(4802,8,11),(4790,8,12),(2848,9,9),(4501,9,10),(4688,9,11),(5087,9,12),(2392,10,10),(4189,10,11),(4512,10,12),(2292,11,11),(4709,11,12),(2387,12,12),(0x430a2,12,49),(88897,14,56),(10016,16,46),(0x19662,16,57),(66173,17,52),(0x6c649,17,56),(1731,20,39),(2260,21,39),(2609,25,39),(1009,27,39),(50245,29,35),(9640,29,39),(0x366e5,29,56),(1143,33,39),(87496,34,43),(0xae053,35,36),(0x79e50,35,43),(0x33a862,35,46),(0x3761bf,35,50),(0x91948,35,52),(0x198f4e,35,54),(77083,35,57),(19551,36,39),(100,39,42),(4897,39,46),(39456,39,48),(7267,39,51),(23436,39,60),(40575,43,43),(0x2a378,43,46),(0x454d6,43,58),(86438,46,48),(0xf59ea,46,51),(0x37c7b,46,56),(0x4d3ae,46,58),(0x171fa2,46,59),(0x17c139,48,56),(0x7bb60,49,52),(0x9b5fc,49,61),(0x74570,50,51),(0x8ae63,50,59),(14581,50,60),(0x8f40f,51,56),(39420,52,52),(0x1d3f1,52,59),(0x25c4a,52,61),(0xad9e0,54,56),(0x932b5,56,58),(0x311b9,57,58),(0x12397f,57,60),(0x15a48f,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40567,![1,-1,-4,0,-1,1,0,2,1,-1,1,0,-2]),(1166,![6,-8,-40,0,-11,14,-4,18,11,-7,11,1,-17]),(45874,![1,1,2,0,-1,-1,1,1,-2,-1,1,1,-4]),(449,![10,10,21,0,-12,-8,11,12,-18,-9,8,6,-40]),(342,![26,-39,22,0,-35,12,-24,26,-28,-2,11,-40,28]),(224,![2,8,-3,0,4,-10,-1,40,-11,-26,-28,29,23]),(388,![6,11,5,0,-11,11,13,3,-2,-40,14,-20,-14]),(1968,![21,3,7,0,-20,-12,-13,24,-40,23,24,-24,11])]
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
theorem conclusion : AffineWireTree.Solves t17189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17189

namespace W113Vega13.C00.N17190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x23ae1ab4ff3b18adc5c614,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xd366c10fa499a09ab539e,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x16a7c3bbb52ece18671836,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1371e6ae2102d5d9e83b28,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02012f020104]⟩,⟨2,0x72179223b6c536607e110,0x110201011001,[.raw 2 0x35fdd7d 14 0x12f020304013d01310130020108]⟩,⟨2,0x29de79ac2a39060c2a5dec,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x11dadd6ef04c9f44dc2184,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13d020a3a0535053305310a2e0221041e021d02190a0d2315]⟩,⟨2,0x1641520a95fb4fe7923f0c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1dfcc027bd2d4c00f849c,0x110201011011,[.raw 2 0x35fdd75 14 0x12f0203020106013d0131013006]⟩,⟨2,0x6fe3250b799c493612b48,0x111021010011,[.raw 2 0x357ddf5 25 0xa3a0535053305310a2e0221041e021d02190a0d2315013d02]⟩,⟨2,0x12e3a9f0f16494a71e82c,0x1011021000011,[.raw 2 0x1d7dff5 12 0x12b02013d013a012c020108]⟩,⟨2,0x4bf02e33be89f594faa0c,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013b02]⟩,⟨2,0x15cfae612ffcb985a6c44,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d02052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x78f42ee5a3e0f1d03ea40,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xa957c8f0ed7b609e7b8f2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x48a2a17ebdeaa93c3a794,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xbbc04a5d67839e2564f08,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x6c958f6a56437302d05a,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x1848f784a8433362c93b0,0x1001010110012,[.raw 2 0x1f775f7 10 0x1360222040139020304]⟩,⟨2,0x27ae3d1f66fdd1b079f04,0x110120101100,[.raw 2 0x35df75f 8 0x13c020b04013602]⟩,⟨2,0x118f16e76a86bdf466dc8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x10f1590028e960c763a234,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x2e4701330591557cba78,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17190.length) := [(0x826ca67c6d60f332e0b9c8,1,17),(0x2c7fccdddc6f8d31cf3620,1,33),(0x12f11d2e7c379a4c5822c8,3,16),(0xd775326c6259a31047dc8,3,26),(0x901d486e41d824e3ba460,3,30),(0x146acac8ccdd6c25529bf0,3,33),(0x77ad4681710cef3a1151c,3,38),(0x87e4a4ead9a5fcf2cd84,3,39),(0x716e8bee16893b6cfd66c,3,40),(0x2fdd0a7e391616cb9bbb0,12,39),(0x833d1560c1063f4df3db0,13,56),(0x7a14fb03ac854d2ae4638,14,35),(0x7ecb662ccda468741c84,14,39),(0x5721652cdc0826c9976ec,14,43),(0xb209470b317bd0b029b08,14,48),(0x4682595d983ecf7669a914,14,56),(0xc93f2042beba483530c70,15,46),(0xa29a054f7c031ba953f40,15,61),(0x18db27d11edba14fd94b0,16,31),(0x282945e5e37af6e5eb500,16,33),(0xc2c634dc109307c6d55a0,16,57),(0x154223c9437ad4c7d7170,17,17),(0xfeeeb08bf66919c588e0,17,35),(0x27edb192ec0686ef87aeac,17,56),(0x5680a80597db77d74ef448,17,59),(0x3383c7435225789fe9f010,20,46),(0x213e893ceaeb366e6399f8,20,61),(0x607e18c7ffc3b481606a40,22,35),(0xdcfabf754c3881b6106d4,22,48),(0x72d48e44a332841049500,24,35),(0x162db10dbd02a0e5711900,24,56),(0xe245b08e8da75ffb64f058,26,35),(0x35bdccb00b982baadc142a,26,56),(0x4238eff61d3c64978f3c50,26,61),(0x8257e42bbda1eca7fd3120,27,35),(0x31f6c398249b6eece54e2c,29,47),(0xae89be47f447b898426550,29,49),(0x1fb0fa209dac0ba92c9950,32,46),(0xcc46977b44edd85e0109c,32,50),(0x285ec9a6becfb537d327ec,33,51),(0x101838a10966c30eedad60,35,38),(0xd2bddf223323c884b34c,35,40),(0x7e598c92a585788d90608,35,42),(0x588f7fd57f0b92f95a35,38,56),(0x189fe83bbebbc187f06e16,38,61),(0x75db5a916d7fb285af6,39,39),(0x245046de8f15e56c900c0,39,43),(0x4d99ae9af40254a721fca,39,48),(0x8198cf18603dd3a3df59a,39,51),(0xbb54a95712c7cf3abc06,39,56),(0x3b040bab5c4eeb7c8d786,39,58),(0x252c17b03019dc373478a,39,59),(0x57d6d0f6e87c2c0eaf5a,40,58),(0x48d566e482e121850f11e,41,61),(0x4f1816c37fbf0872c0c9e,42,61),(0x5c5369070fc50f88cff184,43,43),(0x5998c9da16ce5f1d3d32d4,43,58),(0x6601707ad3bdf09baa882,44,51),(0x90358ff10a5d8ee68f80f8,46,48),(0x4059d5741c8c28a83ba2e2,46,51),(0x259d696d9f38e63ffc03e0,46,52),(0x18142dd247ffa0ca5f7bdc,46,55),(0xd27aacf2c16dd9f4e80fc2,46,59),(0x74aa89b297cf50c0427e5c,49,49),(0x1ac0c514298c3c3e464aa8,49,52),(0x3c4e2f2dc653db0ecdaa24,51,57),(0x2a8f57cdec63c26d7943f2,56,58),(0x9545d77283dfe9f2fda9ed,56,59),(0x2b075d57cc162f88dc5b28,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17190

namespace W113Vega13.C00.N17195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12420c8b0a59dc45d65fb7fac,0x1001010101112,[.raw 2 0x1f77757 23 0xa3e053a0a3205300f2e021a0217061614032313012f02]⟩,⟨2,0x27ec5c4499f8f910488154878,0x1001010121110,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,0x6abd14f16a937629c0597c6e0,0x110101010002,[.raw 2 0x35dddff 23 0x12f020a3e053a0a3205300f2e021a0217061614032313]⟩,⟨2,0x1728865797b8e2e51c7010182,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0203020106]⟩,⟨2,0x42a2c22b3a336294836f90fa0,0x110101011002,[.raw 2 0x35ddd7f 40 0x12f02030401963e5a3d02ac3b028e3a3c391e3801b43202ac3003e02e052a3e1a5416181309971b]⟩,⟨2,0x7e8088aadd322f8710ba27c44,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x20c003737e620896b498b96e4,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,0x61d817f5087e374dc276a3bdc,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0201390203020106]⟩,⟨2,0x48f555372b207f7859fc4638,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0203040139020104]⟩,⟨2,0x2a068de356536c6c2b84ee6a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x20a72f1518c04deaf9a40749e,0x1101001011012,[.raw 2 0x177dd77 10 0x13e020137012f012e06]⟩,⟨2,0x11f94a487f7f31d938dd57446,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x69c41906a783190f78a64146,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17195.length) := [(0x44fd7616f16ad561fac1599d8,13,43),(0x11d145ebcf2ef2d8eb05472c0e,13,46),(0x15aa0967ddd4df88324b01949c,13,50),(0x55c4a34ace805d44205893f0,13,58),(0x85307452c97d5c0854be043e,14,46),(0x1d7fba1200e38617bb6c3aae0,16,24),(0xb62e3fde569fd22b9d90251e,16,39),(0x9abe6588c3de99a6d44b05452,16,43),(0x373dd0e3cf6034e493eeff236,16,49),(0x5d39a401af9357679a22e5ccc,16,50),(0x642daa2cb254b91d623982be,16,52),(0xdbf4c25c3c36bd9338698e8a,16,57),(0x54bfd729d696fdd89676e31dc,16,59),(0x83a616c41ba60f4fd0ab976c0,18,35),(0x2b4407db0b7eedfe212331aee,18,53),(0x366468fde9336eec89b69db84,18,60),(0x1c60765f1fd16d34f8b191714,20,50),(0xb9ff4f22eb3ab0c96fec95ab0,22,56),(0xae635c7bb758e5dd8f090f6,24,39),(0x6710a989e865dfef7d76da96e,24,62),(0x12e018932957b7374041001ba,25,60),(0x1564702b99568ff8a35fec186,25,61),(0x3acc4ea7eb9beb5a5152777b8,26,61),(0x55cf1c6b0a6487080d710cf0c,26,62),(0x5051edffb1da313dfd245cc,29,29),(0x11379a47d19aef45d35cfd8508,29,36),(0x56ee8c346b7bc2e9dffc979a,29,39),(0x5433994cb56ce2afab27b43da,29,43),(0x8e8368846542b3860e03b3032,29,47),(0x114b4fb63e234737fdfcc7ce72,29,49),(0xa14b6a144d1ac53b241d00144,29,56),(0x55b1f867264ee7a523a198e58,29,58),(0x5df50122f930789b946ed773c,30,57),(0x11576af00eae6956b8f3a9a32,31,48),(0x2a06d1e109b959307913c3b60,32,46),(0x853cf3d57e383d0df18cafe0,32,50),(0x1b533d5d07fe03612e6ef9a50,32,58),(0x4e10835e2b784c1c0eab8ec,32,62),(0x8c2486933f175463e5a9d6c0,34,38),(0x2f7877c058dd26b5143d0c1410,35,35),(0x41cecba95eddd52bc1205696e6,35,46),(0x111b7b014e606e7cf7e434f9a8,35,50),(0x22160befb9aaa5d88c1833ea4,35,57),(0x1b0b4685e7cfcab9cd886ce4c,36,39),(0x274cb461a696d9a2f53c373,39,39),(0xa474b6324f680f0b519269e7,39,43),(0x15ef516d64a23acb8cb81c9fb,39,46),(0x14566688b8289f6fdcdd9750,39,49),(0x15a20230b6b6e17c473a2e158,39,53),(0x43882fee02a50fbeaf97ec17,39,56),(0x12c2777566ea44b1b5a9668b,39,60),(0x19a897a89e604221495da41fe,40,59),(0x7cb97a411ce594e1c7242a8a,41,43),(0x184342f85a642ee45ad4845804,43,43),(0x145ba4dc6be755fb701ecb682f,43,47),(0x12e057150ec4293c5054321e5a,43,48),(0x10940d74996ce4e1605e840fc4,43,60),(0xf030a6bea6ca361239b225ac7,46,48),(0x878f8b6042b37773c732ed566,46,51),(0x37e38ccd747f11b6791c97696,46,53),(0x3d384dd494d537bd7b13d0987a,46,60),(0x1799686636519ae6f747b9c2e3,48,56),(0x75db4f7aa9eaffcc02c493920,49,49),(0x15866c0aacbfecd74eced69777,49,52),(0x9518dc7aea93b026c859bbe05,50,51),(0xa4d76adbba9bb7ed231ccc8a5,50,60),(0x66e049adb53c4cabaa31fb94c,51,57),(0x143f94e64c6d4449ea8ea74416,51,62),(0x15dbcd61f1da14a6cb8ef2a763,52,56),(0x83702113b0f7c9ee5fad39d8c,52,60),(0x9d5ccb01e1ba9847affa535,53,58),(0x3be9092d9af7c13d901401f90,53,59),(0x9e878df00ee792bc1c1f582fd,54,61),(0x1117e9c227ca6998b7bf9e5d91,56,62),(0x27edd5f68dd256f18df5d80e06,58,60),(0x75bdf8aeb4b4ba997abce4c3,58,61),(0x564b2a7a14467c40dfea46118,60,62),(0x1d4384b44115b8aeaab69a11f,61,62),(0x8785172e5cfe677137ad421dd,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17195

namespace W113Vega13.C00.N17196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,74080,0x1001010120110,[.raw 2 0x1f777d7 10 0x13c020104012f020304]⟩,⟨2,0x1edd4,0x110101011002,[.raw 2 0x35ddd7f 32 0x12f020304143d193b233a05390f380f323230412e061a0c1602130a12019619]⟩,⟨2,41242,0x1001010100112,[.raw 2 0x1f777d7 32 0x143d193b233a05390f380f323230412e061a0c1602130a12019619012f020304]⟩,⟨2,21945,0x1001010120100,[.raw 2 0x1f777df 10 0x13c02012f0203020106]⟩,⟨2,60240,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,0x2eaf5,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0203020106]⟩,⟨2,0x2033e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d314,0x10120101100,[.raw 2 0x3ddf75f 25 0x13e0203040a3d0f3805360535041d02180212020e0a031913]⟩,⟨2,51956,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0201390203020106]⟩,⟨2,30722,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,59139,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,13091,0x1101021010011,[.raw 2 0x177ddf5 25 0xa3d0f3805360535041d02180212020e0a031913013e020304]⟩,⟨2,11979,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,23344,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,43148,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17196.length) := [(5428,0,0),(9936,0,1),(10142,0,2),(10419,0,3),(10179,0,4),(10337,0,5),(10512,0,6),(10515,0,7),(10206,0,8),(10514,0,9),(10901,0,10),(11309,0,11),(10606,0,12),(5801,1,1),(11412,1,2),(10489,1,3),(10517,1,4),(10093,1,5),(10292,1,6),(10453,1,7),(11214,1,8),(10002,1,9),(10187,1,10),(9053,1,11),(10014,1,12),(5797,2,2),(10438,2,3),(10003,2,4),(9634,2,5),(10212,2,6),(10633,2,7),(11331,2,8),(9908,2,9),(10773,2,10),(9621,2,11),(10000,2,12),(5232,3,3),(10437,3,4),(10467,3,5),(10488,3,6),(10473,3,7),(10489,3,8),(10500,3,9),(10443,3,10),(10493,3,11),(10476,3,12),(0x8f9a8,3,16),(0x197de,3,18),(0xcddbf,3,24),(0x6f393,3,26),(0xdd2e1,3,35),(58420,3,39),(0x723bc,3,50),(0x1ba6f1,3,56),(0xae09e,3,58),(0x1a4053,3,61),(5538,4,4),(11392,4,5),(10703,4,6),(10170,4,7),(10109,4,8),(10699,4,9),(9638,4,10),(9972,4,11),(10593,4,12),(5812,5,5),(10673,5,6),(10211,5,7),(9774,5,8),(10973,5,9),(9458,5,10),(10220,5,11),(10782,5,12),(5253,6,6),(10373,6,7),(10286,6,8),(10590,6,9),(10293,6,10),(10517,6,11),(10526,6,12),(5310,7,7),(10546,7,8),(10413,7,9),(10726,7,10),(10602,7,11),(10471,7,12),(5582,8,8),(10036,8,9),(10777,8,10),(9847,8,11),(10087,8,12),(5401,9,9),(10215,9,10),(10841,9,11),(10730,9,12),(5774,10,10),(11406,10,11),(10377,10,12),(6278,11,11),(10879,11,12),(5349,12,12),(0x57af7,12,46),(0x38a0c,13,56),(93616,16,46),(0x3f92c,16,57),(95112,17,56),(0x1f404,18,56),(0x5b516,20,50),(2579,24,39),(95673,24,43),(76390,24,61),(0x27dd1,29,35),(23121,29,39),(0x1b8e2,29,49),(28181,29,53),(44573,29,56),(0x5e3a5,34,49),(0x5b624,34,52),(0x214b7d,35,46),(0x5b7ca,35,49),(0x1f9d8d,35,50),(0xe9ca9,35,54),(0x98fe6,35,56),(0x189781,35,57),(55180,35,58),(6680,36,39),(12915,39,46),(23933,39,48),(34166,39,50),(3527,39,57),(3380,39,58),(9878,39,62),(0xa9960,43,43),(0x29318,43,47),(0x427ff,43,48),(65885,43,53),(35436,43,56),(33358,43,59),(0xa545e,43,62),(0x76330,46,51),(0x1740f4,46,60),(0x70bd6,46,61),(0x122c97,48,56),(0x20c8e,48,61),(0xb5293,49,52),(0xa3518,50,51),(0x123067,50,60),(91470,50,62),(0x71f2a,51,58),(0x2e13e,51,61),(64514,52,52),(0x89e43,52,56),(0xfaf32,54,61),(32711,56,60),(0xa4eb5,56,61),(0x40448,57,62),(67305,58,58),(0xbfa4a,58,60),(0x23106,58,61),(0x2b565,59,59),(0x21d74,60,61),(68830,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58417,![2,0,4,0,0,0,1,-3,-3,-2,-1,1,0]),(451,![16,-37,-35,0,7,18,6,-2,-27,17,0,40,15]),(34386,![1,-1,1,0,-3,-3,-1,1,1,-1,4,3,0]),(340,![14,-8,13,0,-32,-35,-6,10,11,-9,40,33,-3]),(346,![3,-11,16,0,-29,18,-29,40,-31,9,7,-30,29])]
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
theorem conclusion : AffineWireTree.Solves t17196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17196

namespace W113Vega13.C00.N17198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x45c18,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,52224,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0203020106]⟩,⟨2,19373,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,98184,0x1000110120100,[.raw 2 0x1fd77df 8 0x13c022404013e02]⟩,⟨2,76508,0x1001010121110,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,5831,0x111001021011,[.raw 2 0x357df75 8 0x13e02013c022404]⟩,⟨2,0x25729,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,36908,0x1100210101100,[.raw 2 0x17f775f 32 0x13202503d143c2d3a1e350a330f300f2e4a1d0a1a0a1902180215161401b91b]⟩,⟨2,35325,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0203040139020104]⟩,⟨2,83652,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0201390203020106]⟩,⟨2,4999,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,40416,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,39052,0x101101210000,[.raw 2 0x375ddff 27 0x13102193d053a0a380a320f30052e28230221021a081608102817]⟩,⟨2,68423,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17198.length) := [(3335,0,0),(7560,0,1),(7199,0,2),(7192,0,3),(6012,0,4),(5713,0,5),(6368,0,6),(6659,0,7),(7252,0,8),(5901,0,9),(7047,0,10),(6426,0,11),(5772,0,12),(2963,1,1),(7205,1,2),(6816,1,3),(5424,1,4),(6969,1,5),(6660,1,6),(6245,1,7),(5936,1,8),(5517,1,9),(7505,1,10),(6812,1,11),(5788,1,12),(0x5e70e,1,49),(0xd5a43,1,56),(3616,2,2),(7309,2,3),(5283,2,4),(5708,2,5),(6437,2,6),(6894,2,7),(7239,2,8),(5210,2,9),(7828,2,10),(6441,2,11),(5169,2,12),(0x6a2fd5,3,3),(5522,3,4),(6272,3,5),(6556,3,6),(6495,3,7),(6677,3,8),(5425,3,9),(7475,3,10),(6272,3,11),(5620,3,12),(0x772f57,3,35),(55650,3,39),(0xdac84,3,56),(0x1b8670,3,58),(0x4b924c,3,60),(3577,4,4),(7499,4,5),(6656,4,6),(6847,4,7),(6174,4,8),(7549,4,9),(5989,4,10),(6630,4,11),(7702,4,12),(3002,5,5),(6351,5,6),(7104,5,7),(7303,5,8),(7504,5,9),(5944,5,10),(6739,5,11),(7067,5,12),(3257,6,6),(6699,6,7),(6738,6,8),(6739,6,9),(6511,6,10),(6892,6,11),(6548,6,12),(2988,7,7),(5867,7,8),(6746,7,9),(6136,7,10),(6473,7,11),(6927,7,12),(2747,8,8),(6167,8,9),(6617,8,10),(6738,8,11),(6508,8,12),(3856,9,9),(5696,9,10),(6281,9,11),(7867,9,12),(0x14024a,9,56),(3492,10,10),(6403,10,11),(5685,10,12),(2443,11,11),(6734,11,12),(3871,12,12),(0x8c6c1,12,46),(0xd1cdd,12,56),(0x25998,13,46),(0x46a68,13,50),(14685,16,39),(0x1885c,16,43),(0x3b05c,16,46),(20263,16,49),(0x21169,16,50),(97632,18,35),(0x2c82b,18,56),(0x43d9e,29,49),(6820,29,56),(515,31,39),(0x429d9,32,50),(40716,34,39),(0xb420c,34,57),(0x166edb,34,61),(0x47962,35,35),(0x14d081,35,46),(0xbd19c,35,48),(92817,35,50),(0x685fd,35,58),(0x212e87,35,59),(20226,39,43),(6742,39,45),(27223,39,46),(7600,39,48),(21406,39,50),(1297,39,53),(34072,39,57),(22917,39,61),(0x774d3,43,43),(0x23156,43,45),(0x33b85,43,48),(0x380a6,43,53),(0x7ff43,43,60),(46765,45,50),(92293,46,47),(86194,46,48),(0x41666,46,51),(0x1ccaf8,46,60),(12276,46,61),(0x42f42,48,50),(0xb4e44,48,56),(0xb4704,49,49),(10096,49,52),(0x5f46c,49,58),(0x61bec,49,61),(0x23dc1,49,62),(18411,50,51),(0x4b016,50,56),(0x186cf2,50,60),(0x6c35b,50,61),(49476,50,62),(0xafcc5,51,58),(0x25d4f,53,58),(32868,54,56),(26203,56,56),(0x2030e,56,58),(0x9a072,57,61),(0x11d3d0,58,60),(0x2628a,58,62),(0x1ee71,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![3,-26,-40,-22,-27,7,4,33,20,-17,32,-21,-9]),(72,![22,-36,12,-6,-14,37,8,-21,-40,-10,4,3,5]),(1020,![25,22,37,28,-33,-20,-2,-7,6,-40,29,-2,-39]),(16,![1,-9,-5,3,-4,-5,-7,8,0,6,7,40,-5])]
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
theorem conclusion : AffineWireTree.Solves t17198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17198

namespace W113Vega13.C00.N17199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1230f45d90cfcc1bef4718,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013e02090203020108]⟩,⟨2,0x32a1c16c1583a3f492d41b2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4319097c914b08b65519a2,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xb1e30b6a29411cbfa7486d,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1e80a737376dcd835d05a41,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x244cc75e3798231d110190e,0x1000210101100,[.raw 2 0x1ff775f 24 0x13e020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x20feeb92457c9b88d743aba,0x1000210100100,[.raw 2 0x1ff77df 17 0x13e02012801270a21181d0a1a46033c0d]⟩,⟨2,0x855b0748ee043ce4f8c498,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013e020304]⟩,⟨2,0xecacacca44abab506e7f3a,0x11021011011,[.raw 2 0x3d7dd75 10 0x135020104013e020b04]⟩,⟨2,0x977dd1f826bb02e439bf1e,0x1001010110200,[.raw 2 0x1f775ff 10 0x13c0201390203020106]⟩,⟨2,0xe07e087effab0a128244d2,0x1001010121100,[.raw 2 0x1f7775f 29 0x13c0203040f3d053a0f3805330a2f052e0a230a2202210c1d06102d17]⟩,⟨2,0xb4a1311f368482052206aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4da52793ae06e5253f4d5c,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0xfecc0a270254944b40ff06,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0201390203020106]⟩,⟨2,0x68ee32fa02f615f22eeb38,0x101101210000,[.raw 2 0x375ddff 19 0x13102053e053d05380a230221061602100f0f]⟩,⟨2,0x12e162a488041ef89578448,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x11a34f4909a67ca4b0f1ab6,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x4f89545689fe8acdff6996,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x9143de6e8f0551c356dcd9,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x77981c5241650c8e391a67,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x79db358aa475cd8fa1b186,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17199.length) := [(0x93a3a21c8c7c0ba2d295c98,1,17),(0x492eac8380eb2f548907028,3,38),(0x16b12adc76ae4540a64c444,13,46),(0xe38c6ac1a838942aaaceae,13,50),(0x10b102845ca74575e27596,14,43),(0x464cf4b513ca87ac40c8660,14,56),(0x18b3716dd5596d0a3d8fbb8,15,46),(0x1384f1b3b8bbcc715890586,15,62),(0x35aec5ee5f2e9ed5061ea,16,39),(0x151e54b7390c7f89cd2e710,16,50),(0x257cf1479a020773181282c,16,57),(0x3211be0ef9a13f5738eab1c,17,56),(0x522b846975c84f4075259e6,17,60),(0x9891a9fb6480ec0ffd3ca6,18,56),(0x19cc9be1e0075ef7c768c4a,18,60),(0x10e6987a7e96a0610e97868,20,46),(0x38edee135c2493bf9e1a62c,20,62),(0x7198b8420cba0ebb7dbbdd8,22,35),(0x2922e2d4fdc5517b4381138,22,46),(0x14f94c65a186f2028cb5464,23,35),(0x76c26f2cbf83d2509bcb968,24,35),(0x5470ebbcef198a8fa452262,24,56),(0x115e6a3f6bae25c6bcab10e,24,58),(0xc206c841a23e60d78e3ad20,26,35),(0x1699bf19fcc1acd36e15348,26,58),(0x246a868d8f4dab803ca1044,26,60),(0x529a07338a40cc87f7ce700,27,35),(0x23819d1eeae2bbffdab70f4,29,29),(0x108998bfe12f28d7063442,29,39),(0xbfb2197f820adab018b0c08,29,49),(0x1e17a64647e0261176fc772,29,57),(0x18800c9fbab8723e4f5b7fe,29,61),(0x2e7bd2b194a29e66c6e638,30,62),(0x80de7784a2459f424c6b8,32,39),(0x5a85fc90bb7326422700ce,32,46),(0x35b9e34befe3ed6d18de746,33,58),(0x4ba5d7baebd7466bf98b09a,34,58),(0x81fa6029e34803f21d338c,35,38),(0x55431accfd759a4a97cb9e,35,39),(0x2abb9febf01bd7b255d79c,35,40),(0xadc22737a9759b04b38ea2,35,42),(0x1603c75d9e6c05dd8a86bbd,38,62),(0x14341ed5139cda7085326,39,39),(0x40264efbdb665bbaf7c98a,39,45),(0xe5c75af4bf38989a75f21,39,47),(0x6acd0b0a8c7029336987cc,39,48),(0x1106cc2436c5bacd89c6f,39,51),(0x56bfcf91587358894e8aa7,39,60),(0x664fad40977c0e9ddb6a26,40,62),(0x14d90c23ea9a1f3b18834d,41,62),(0x6f15fe3220d89cdcd4c6ad,42,62),(0x96e0d94fbcbd631de0c4613,43,43),(0x130d25c1b0351f1671606e7,43,53),(0x1f05f23a44c24fc8fd689f7,45,48),(0x29c87df4cb1d37c6e9883c6,46,48),(0x6f689539b63e8e43da58294,46,51),(0xec1eadb9965ffc654bcba64,46,60),(0x4e089f36f3ece4d2bc1618,46,61),(0xa8a42344f6914cb324f030f,49,49),(0x4fff2936632e49e2e4e0e8d,49,52),(0x26f43a3184328c2c6fa6a1c,49,61),(0x236923b574b56165ba1702d,50,51),(0x247895b5aca7be17731763a,50,56),(0x2f4f9cfa474b0894ee4eef1,50,60),(0x54149abcabe39d6b016bb12,51,57),(0x4077d93e5aad31b1ef0143c,51,58),(0x1845b73baa042cd0888bd33,56,56),(0x20bd016a4a68484a05a8776,56,60),(0x5854581ffb44476d6a02075,58,60),(0x55e3bef3e1923a63ed69feb,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17199

namespace W113Vega13.C00.N17200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5c6b7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x67f26,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,32959,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1a91c,0x1001210110100,[.raw 2 0x1f775df 33 0x2ac3b193a3239029333193219313230192e062a0229022701dc1804bf19013c02]⟩,⟨2,37529,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,2953,0x1001010111002,[.raw 2 0x1f7757f 31 0x13b020304143c143a2d3905380a330530142e0a220a21081d0610060e5f19]⟩,⟨2,9356,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,4059,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17200.length) := [(13559,0,0),(25969,0,1),(26621,0,2),(26951,0,3),(26533,0,4),(25925,0,5),(25700,0,6),(26144,0,7),(27185,0,8),(26122,0,9),(26242,0,10),(26860,0,11),(26163,0,12),(13659,1,1),(27042,1,2),(26402,1,3),(26782,1,4),(26692,1,5),(27261,1,6),(25829,1,7),(25086,1,8),(27213,1,9),(25765,1,10),(26345,1,11),(26900,1,12),(14006,2,2),(27390,2,3),(27190,2,4),(26021,2,5),(26639,2,6),(24845,2,7),(25513,2,8),(27293,2,9),(25071,2,10),(27107,2,11),(26820,2,12),(0x1a3f94,3,3),(26938,3,4),(25928,3,5),(26053,3,6),(25359,3,7),(26490,3,8),(26647,3,9),(25553,3,10),(0x246de3,3,11),(26446,3,12),(0x8fbf9f,3,35),(22107,3,39),(0x4e5be,3,45),(0x101f27,3,46),(0x195c5c,3,49),(0x7923e,3,50),(0x11ca79,3,56),(13400,4,4),(26265,4,5),(26519,4,6),(25611,4,7),(25971,4,8),(26851,4,9),(25693,4,10),(26749,4,11),(26640,4,12),(13424,5,5),(26914,5,6),(26797,5,7),(25974,5,8),(26516,5,9),(26679,5,10),(25994,5,11),(26567,5,12),(13694,6,6),(26254,6,7),(25122,6,8),(27066,6,9),(26178,6,10),(26086,6,11),(26849,6,12),(14011,7,7),(27263,7,8),(25620,7,9),(27816,7,10),(25710,7,11),(26055,7,12),(14211,8,8),(25198,8,9),(27317,8,10),(26536,8,11),(25651,8,12),(13631,9,9),(25610,9,10),(26544,9,11),(26923,9,12),(0x1910c,9,53),(0x4ff89,9,56),(13862,10,10),(25906,10,11),(25995,10,12),(13456,11,11),(26373,11,12),(0x22e60,11,44),(0xa81f0,11,46),(0x3ed53,11,50),(0xc0e86,11,58),(0x6a1cd,11,60),(13374,12,12),(0xdc4cf,12,46),(80948,13,24),(0x70cad,13,46),(0x3e6c5,13,50),(0x88632,13,56),(47735,13,58),(91992,13,59),(2501,16,39),(0x2c64b,16,60),(0x5292d,17,35),(0x2b5a0,17,49),(0x5f93b,24,49),(26050,24,53),(0x4d32a,29,46),(0x5f007,29,49),(0x3510d,29,50),(28421,29,53),(0x4dbf2,29,56),(0x2e492,29,58),(0x26d24,29,59),(0x731d7,32,46),(0x34558,32,49),(0x45e92,32,60),(0x8b0b3,34,45),(0x4d2db,34,53),(0xd7c46,34,56),(0x41cb0,34,57),(0x35ec71,35,46),(0xc023d,35,50),(0x7c2d0,35,56),(0xb898d,35,58),(0x10243f,35,60),(16193,38,46),(11572,38,56),(19928,39,43),(47734,39,48),(6497,39,53),(4816,39,56),(18686,39,59),(0x5909a,43,48),(66183,43,59),(0xd3e51,46,48),(0x579a2,47,49),(0x12b559,47,60),(0xf1bee,48,50),(0x108fcd,48,53),(0x22b058,48,56),(0x19da1,49,49),(0xe1801,49,51),(0x576e8,49,53),(0x8a449,50,51),(14636,51,58),(0x24f9c7,51,60),(0xf6c4d,52,56),(0x1e507,53,54),(12817,53,59),(0x13d57f,53,60),(86362,54,59),(0x5e7e9,56,59),(69274,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33498,![0,2,4,2,2,-1,1,-4,-3,2,-3,2,1]),(101,![4,17,40,23,19,-9,7,-39,-25,23,-33,17,11]),(0x35ba5,![1,1,1,3,2,0,0,-2,-1,1,-4,0,0]),(158,![14,12,11,25,21,4,-1,-23,-11,5,-40,-3,1]),(0x2fe8e,![1,0,-4,1,-1,0,-1,2,0,3,-1,1,3]),(41969,![2,-3,-1,3,-2,4,1,-1,-4,-2,1,2,-1]),(137,![27,-26,2,19,1,-20,-33,-4,40,-18,1,16,-14])]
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
theorem conclusion : AffineWireTree.Solves t17200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17200

namespace W113Vega13.C00.N17202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc8cae0deb4a556262c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3bb5bb7547862797d0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7251173b7c4028038,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x5e074a2fecf91008f8,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013702]⟩,⟨2,0x7180358bf85ba475f0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013c02]⟩,⟨2,0x498707497b99769e30,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4c91fadfca3121afc0,0x110101001120,[.raw 2 0x35ddf5f 8 0x13b020136022204]⟩,⟨2,0x12492944e343868ee0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x23d1456d5272144fc0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x89cef3aaad36c67c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x52e1bd1bae8e3daec,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩,⟨2,0x3634c1ab8b41f12ae4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17202.length) := [(0x1a9305bdc96df3c3b18,1,57),(0x1ab6aa22d8db0c3fd28,3,14),(0x13b3e11b04fe0037368,3,17),(0xa1fdd19562bfa6418,3,26),(0x13f5bd13788cf808124,3,53),(0x681daee48dcd7471258,3,60),(0x1531e598af9f20c3440,13,46),(0x10e2880459894354c90,13,56),(0x71aa9958d8d1c96a54,14,56),(0x1d0ff62e278d0d1578,15,46),(0x4af3b32a3254762800,15,56),(0x125a79508aa472e5c04,15,59),(0x5bbc2b1ec016e276f0,16,43),(0xe0245f6c13fad9b924,16,50),(0x159d2784102768be570,16,57),(0x6c0249fd8a40844f4c,16,59),(0x3c1eb2f5a9bd7edb10,17,24),(0xa00abcd3e94627af04,17,56),(0x2c470c80898ac80e38,17,60),(0xa687ecc5986b894d8,18,53),(0x3fc1c3e7a9018fdcdc,20,59),(0x3eb86363afef31672d0,22,35),(0xcd36d48ff731d5c64,22,50),(0x5cd61608438fbe6cec,22,56),(0xad8824f53ef7e29b28,22,59),(0xdbdab3c15d57b80430,23,35),(0x16535e88766e6a5bf28,24,35),(0x1e558af0b407bd9ffc,24,46),(0x543ef2a65b887aedc8,24,57),(0x12ffb4d4f4b3455224,24,58),(0x136bfc1826b7ed41b2c,24,60),(0xa95d6da318b25ad9c0,25,50),(0x14112cd9f291f2462c4,26,50),(0x8145ad969e3fb9c59c,26,56),(0x23ee3790ac00718eec,27,59),(0x35c5adc4c48024c9aa,28,59),(0x1a579d27847570e40fc,29,49),(0x4a0bcabcc3a46e4818,29,53),(0x3a8bb492b8012a6464,29,57),(0xaab3adfbea7b441a06,29,59),(0x5d8e14a228f33268b0,31,53),(0xacddbd8718b17b8c68,32,46),(0x180226387106250fcc0,32,50),(0x1fb0d68e713092fa0a,32,59),(0x9e5c499db1f65cfbd6,33,59),(0x5e95a78fd302ee30cd8,34,50),(0x3f340ce06702ca13ecc,34,53),(0x1293e5a42fa3d3fd8,35,39),(0xe828173ba4a2d4f0a8,35,43),(0x3d5fbf3ab1eab007ad8,35,46),(0x329e991ef0fe000ecf4,35,50),(0x25f6caa2559c4eaf784,35,58),(0xff3a58ccd8f7cc2ec,36,47),(0x39fa2430e827c4214,38,46),(0xc48053b12cc99a1a0,38,56),(0x205a99d0b6c1ee37e0,39,43),(0x1709c932ddc45a7a30,39,47),(0x4a198b82f8a40156b,39,59),(0x78c6547754441133e,40,53),(0xa934312073c9885c,40,56),(0x82a360bdd2fb75ab,42,59),(0xa7e8f06f3dec7060a,43,45),(0x29bb53249421d9c2cea,43,47),(0x2cee8ee82124699e57a,43,55),(0x21254ad1c056d840d1a,46,48),(0x24fea6f2c15c78815bc,46,51),(0xdc8ef7fa16474f9244,46,53),(0x1fc7c5e44922f8e3e7c,46,60),(0x3f0510ffb83291325fc,47,47),(0x8c7caa0ad0a9d91f6,47,49),(0x1c57bda6d36ed35d4e2,48,48),(0x84f2d58bbff7a6311a,48,56),(0x6e7268cd8865e070ae,49,52),(0xf6aab0d7c32c790170,49,58),(0xb1f2bb6addb8a5ad28,50,52),(0x1d7cc514afc5b533b46,50,55),(0x2a7ac8e44d6ca4a784,54,60),(0x216668110a385cc84b6,56,60),(0x134af545e9bb7dc100,58,58),(0xf12a01bca26d089794,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17202

namespace W113Vega13.C00.N17203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1754c02381c775ceebe4c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x25d00e09838808e06a38,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013c0209020106]⟩,⟨2,0x2113be7c9c495137a94e,0x111021010011,[.raw 2 0x357ddf5 23 0xa3b05380a3505310a2e0a22021d020f060d1413013c02]⟩,⟨2,0x5888a3b0521f866387aa,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x195abcb78c9a6ebace4c4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1993153eff65808fbcb34,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13c020a3b05380a3505310a2e0a22021d020f060d1413]⟩,⟨2,0x570b25869d4f781c8ad2,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xf6364234d482e093c0dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1955158c3d0a9d42ade54,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x257f61286c71c1615370,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x8444f37584727739a53e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1241b477e62762358ddc,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x362c7cc7713218d9c478,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13c02052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x4040586d32801b7d6d9c,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013c02]⟩,⟨2,0x37eb80a9dbe8c7c89ce0,0x110101200100,[.raw 2 0x35ddfdf 20 0x13c013b01310130012f02230c01360222020306]⟩,⟨2,0xf5e4313adf9c78950e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xd043457f63c06ae1882e,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013b02]⟩,⟨2,0x188793f5bfda06507ac8,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x98cb8ca10aa279bdad2a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x4548ccdbe0bf9ab12f9c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x36c7e77e8b2f03abcae8,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x6358b3ef21788318ec1e,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x25d1dc0a5e0a399b04dc,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17203.length) := [(0x102d023efcb958c73436e,3,38),(0xc53d7df7b4110644118,3,39),(0x5a141b00216a136a0ee10,11,26),(0xb289606f944333a95bc0,13,14),(0x699d5779dd9281dd8b4,13,39),(0xd522a46a0ecfe8a51694,13,46),(0x4dbfa16238317f092c30,13,50),(0x10661391eec4e24b5eea0,13,56),(0x16a9cc03664483e5a2fc,14,26),(0x1f296dd5ac2235fec5dbc,14,56),(0x95ce02534d418e11630a,15,46),(0x1410d8ff0157d8e9c98ac,15,50),(0x6e935a406b26d149674,15,56),(0x2597b0e86fedd67126222,15,60),(0x718b5056e0c9402519ec,16,53),(0x115c3ea06b61f7b41bd8a,16,57),(0x279606d07600e53f33ec,16,59),(0x1ebc86275bf38f12a1c,17,17),(0x50736e420c425326e9dc,17,24),(0xde52ef06f4f3ab52fe9c,17,26),(0x3ba1bb607c2c4d7ec1f8,17,35),(0x61a230f2ac93cc7f707c,17,49),(0x225f2a0b83a5117748d60,17,56),(0x1d5f30d2c8b9c8cb4cc20,17,59),(0x3195963e243b91872f60,18,24),(0x2aaca285c04512f90858c,20,46),(0x122740fa173344c8b1ce4,20,57),(0x258f7179643dffd3e9a9c,20,60),(0x8003b52bca4175bc9bb2,21,48),(0x11c601c22fd2420655c7c,22,53),(0xe797ef4e28495e13030c,22,56),(0x945325c3993a1d81634,24,39),(0x1f84c325b54a9558cbb22,24,49),(0x2d4547719f4adc96c1e3e,24,58),(0x20f1964237aa3a4803328,26,26),(0xa89c887be220d11d4ba24,26,35),(0xe82e776ff1cab36fc282,26,56),(0x28673a8459652ffa7b80,29,29),(0x118382932dc58c6b26cba,29,47),(0x59e8d274f666cffe26164,29,49),(0x269a33806805ee27397e,29,57),(0x233f67315dd9ed68aa180,32,34),(0x242f0d78cf3200f1b1d74,32,46),(0x1a9bb74926bee51791bd4,33,34),(0x3b280c76ca7337a887100,33,59),(0x3a7c4c308f484b257c94,34,38),(0xf29fd5d7c5c62c5c5080,35,38),(0x8f076a0c3483baf90a2c,35,39),(0xd45a0b095bbef31d730c,35,42),(0x1f8f1f96c24316d1137c,38,46),(0x44d0d8bce7083b939a0f,38,56),(0x30ac82ede9a359bbff72,38,59),(0x943a46c7b498a8eefd2d,38,60),(0x4c61d7c31bebd6595471,39,48),(0x4c713e7e5cee5577fe2a,39,59),(0x2e86d9fd335e823adfbf,40,53),(0x13c3f4f7dcc88d978ce,40,56),(0x893790bb1c618ac8283,40,60),(0x565bc9de525382cd067,41,53),(0x1926152a996a8add77a7,42,59),(0x8b99afaa6f583f5d7b87,43,46),(0x36e24e611b4020bc870d1,43,48),(0x347f9559e9f90ff489eba,46,48),(0x15b353cea2480003dc94b,46,51),(0x286737d520b00787a158,47,47),(0x2976c19e5dbe132d92147,49,49),(0x3df2f67c37300fc074cb3,49,52),(0x206c59eff03c2c42abce0,50,52),(0x40c87c47ad9c6524b3c4a,51,57)]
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
theorem conclusion : AffineWireTree.Solves t17203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17203

namespace W113Vega13.C00.N17205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x207dd,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x220fb,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020204]⟩,⟨2,0x2e485,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,69378,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,30386,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x3b098,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,91513,0x1001010121110,[.raw 2 0x1f77757 8 0x139020204012f02]⟩,⟨2,32666,0x1001010121001,[.raw 2 0x1f7777d 10 0x13a0135013206013302]⟩,⟨2,10358,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,44241,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,17470,0x1001000210011,[.raw 2 0x1f7fdf5 39 0x13a0201c83701af3501c83201e12e01e12d01af2c11281027022601b4205a1f5a1e0a1708b31b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17205.length) := [(7147,0,0),(12588,0,1),(13116,0,2),(12927,0,3),(13981,0,4),(13258,0,5),(13406,0,6),(13072,0,7),(13289,0,8),(13241,0,9),(13249,0,10),(13351,0,11),(12846,0,12),(7093,1,1),(13904,1,2),(13717,1,3),(12941,1,4),(12942,1,5),(13770,1,6),(13304,1,7),(13549,1,8),(13141,1,9),(13753,1,10),(13439,1,11),(13730,1,12),(6738,2,2),(13533,2,3),(13857,2,4),(13609,2,5),(13024,2,6),(13338,2,7),(13158,2,8),(13393,2,9),(12777,2,10),(13141,2,11),(13470,2,12),(6702,3,3),(12046,3,4),(12416,3,5),(14003,3,6),(13721,3,7),(13741,3,8),(13240,3,9),(14806,3,10),(13628,3,11),(13917,3,12),(0x3c8a1e,3,35),(0x3b1f47,3,44),(0x180f13,3,50),(0xa175f,3,55),(0x79d9e,3,56),(0xbc938,3,57),(6577,4,4),(12884,4,5),(14289,4,6),(12887,4,7),(13623,4,8),(13250,4,9),(13490,4,10),(13928,4,11),(11979,4,12),(7103,5,5),(13636,5,6),(13495,5,7),(13387,5,8),(13940,5,9),(12689,5,10),(13999,5,11),(12197,5,12),(6251,6,6),(13544,6,7),(12955,6,8),(13343,6,9),(12709,6,10),(12865,6,11),(14104,6,12),(0x7ee7e,6,57),(6674,7,7),(13492,7,8),(13449,7,9),(13653,7,10),(13405,7,11),(13722,7,12),(6640,8,8),(13337,8,9),(13384,8,10),(13065,8,11),(13754,8,12),(6825,9,9),(12922,9,10),(13549,9,11),(13099,9,12),(0x224836,9,56),(7258,10,10),(12526,10,11),(15047,10,12),(6592,11,11),(13563,11,12),(0xf70f3,11,36),(7298,12,12),(0x9aabb,12,50),(0x3929e,12,57),(6601,14,56),(42234,14,57),(48445,16,43),(84363,17,57),(0x2349c,17,58),(0x6b9c4,18,57),(0x47cf3,24,35),(16727,24,39),(68298,24,56),(0x2335e,24,58),(93056,26,57),(0x81c7c,29,35),(0x31af6,29,56),(0x1e50b,31,57),(0x18f07,32,58),(0xbf9dc,35,36),(4730,35,43),(0x1936f8,35,46),(0x88373,35,50),(0x73047,35,52),(0x716c1,36,47),(0xa476a,36,49),(0xca497,36,53),(53739,38,46),(4101,38,58),(11,39,39),(10455,39,43),(54038,39,47),(35713,39,48),(15099,39,49),(885,39,51),(721,39,56),(53494,43,43),(0x1020a9,43,47),(0x6381a,43,48),(0x3546b,43,50),(89121,43,55),(0x2060e6,43,57),(8577,44,46),(92909,44,58),(88920,45,46),(92392,46,47),(0x1b8a72,46,48),(0x5d419,46,51),(0x5f86e,46,57),(0xf452c,47,47),(0x351e5,47,49),(53881,48,50),(0x1fbede,48,56),(0x71679,49,49),(0x5022e,49,51),(0x8252c,49,58),(0xc9fc0,50,51),(23480,50,52),(0x7efbd,50,55),(0x16a6bb,50,57),(0x51e97,50,58),(0x48968,52,58),(0x18740,54,56),(22969,56,57),(93711,57,58),(78366,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61775,![2,-4,0,1,-2,2,2,-3,-4,2,0,1,4]),(537,![6,-15,4,-27,7,32,-3,-2,-4,15,-35,11,-40]),(1829,![12,3,-17,18,40,9,-33,4,-15,-2,-23,-20,19]),(1862,![20,-40,-30,9,-13,6,-10,13,2,8,24,-3,15]),(18172,![2,-1,0,3,2,-1,1,3,-2,-1,-1,-1,-4]),(1792,![12,-8,-7,-7,7,8,9,3,-19,9,-40,19,23]),(1158,![10,2,2,-40,-15,-12,-2,27,-3,10,6,17,-20])]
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
theorem conclusion : AffineWireTree.Solves t17205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17205

namespace W113Vega13.C00.N17206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ccf3,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,50873,0x1001010121110,[.raw 2 0x1f77757 8 0x139020204012f02]⟩,⟨2,0x492b3,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020204]⟩,⟨2,97200,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,47490,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,46765,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1e384,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,19774,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x22bf6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,8225,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,22853,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,23011,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13602013a022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17206.length) := [(1553,0,0),(1849,0,1),(2665,0,2),(3343,0,3),(2191,0,4),(2777,0,5),(2134,0,6),(3241,0,7),(2322,0,8),(2468,0,9),(2898,0,10),(2420,0,11),(3182,0,12),(1948,1,1),(3432,1,2),(2668,1,3),(2948,1,4),(2300,1,5),(2627,1,6),(2826,1,7),(2691,1,8),(2185,1,9),(2081,1,10),(2899,1,11),(2577,1,12),(0x176d65,1,50),(0xf26ca,1,58),(1776,2,2),(3358,2,3),(2738,2,4),(2217,2,5),(1895,2,6),(3488,2,7),(2198,2,8),(1713,2,9),(2271,2,10),(2373,2,11),(3055,2,12),(2026,3,3),(2698,3,4),(2227,3,5),(1885,3,6),(3652,3,7),(1770,3,8),(1569,3,9),(2261,3,10),(2263,3,11),(3481,3,12),(0x425c32,3,35),(0xadc58,3,36),(0x20c3a5,3,44),(0x9a096,3,50),(0x192c8,3,56),(14624,3,57),(1618,4,4),(2496,4,5),(3151,4,6),(2484,4,7),(2627,4,8),(2537,4,9),(1981,4,10),(2955,4,11),(2261,4,12),(1481,5,5),(2937,5,6),(2145,5,7),(2783,5,8),(3074,5,9),(2833,5,10),(2393,5,11),(2408,5,12),(1956,6,6),(1491,6,7),(3052,6,8),(3428,6,9),(2298,6,10),(3132,6,11),(1798,6,12),(1896,7,7),(1908,7,8),(1661,7,9),(2515,7,10),(2449,7,11),(3595,7,12),(1613,8,8),(3165,8,9),(3014,8,10),(2613,8,11),(2171,8,12),(1866,9,9),(2946,9,10),(2869,9,11),(1916,9,12),(0x107f99,9,56),(1771,10,10),(2428,10,11),(2876,10,12),(1673,11,11),(2166,11,12),(0x73759,11,36),(1555,12,12),(96337,12,57),(0x529f1,14,56),(77584,16,43),(13107,16,58),(0x49d8e,17,50),(42590,17,56),(0x8d4c4,18,35),(0xccad2,18,57),(18202,24,39),(0x5e5b4,24,56),(0x28579,29,35),(3465,29,39),(88365,29,43),(61531,29,49),(91929,29,50),(0x62584,29,56),(25093,29,58),(0x891a2,32,36),(13718,34,50),(0x95922,34,58),(0x5ea2f,35,36),(0x124340,35,46),(0x146f62,35,48),(0xff026,35,50),(0x382b7,35,54),(19917,36,38),(11812,36,39),(0x54aa7,36,47),(0xb65a2,36,48),(0x24c7a9,36,57),(0x8191d,36,58),(20011,38,46),(1330,39,46),(52671,39,47),(36037,39,48),(151,39,50),(23414,39,58),(97062,43,43),(0x53f0d,43,45),(0xbdf63,43,47),(0x3d86f,43,48),(0x229d5,43,57),(96930,43,58),(0xe7dea,44,46),(0x167084,46,48),(0x7a8c9,46,51),(49460,46,56),(0x16136d,46,57),(0x8725d,46,58),(0x168d05,47,47),(0xb30b7,48,56),(0x18794,48,57),(732,49,50),(0x45066,50,52),(0x63a32,50,57),(0x4fc42,52,57),(8892,53,56),(42786,54,56),(0xc073c,54,57),(81061,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85,![5,-13,-40,-1,-14,6,-15,23,7,2,21,9,-15]),(3427,![4,0,2,2,0,-1,-2,2,-4,-4,2,-2,-1]),(1500,![29,-40,-24,4,-20,5,-11,9,-6,10,26,-2,7]),(666,![8,-24,-2,29,13,28,28,-23,-18,10,-40,-15,14]),(1485,![13,3,19,40,5,-16,-20,29,-16,-36,-5,-5,19]),(912,![5,3,-16,1,-12,-20,-5,31,1,-14,35,3,-40]),(211,![0,18,9,9,19,-21,6,22,-30,-5,-34,40,-7]),(728,![6,11,34,20,-25,3,-40,34,-16,-15,2,-23,31]),(43602,![3,-4,1,-1,1,2,-2,-1,0,-2,-1,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t17206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17206

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17206 : AffineWireTree.Solves t17206 goal := N17206.conclusion
theorem solve17205 : AffineWireTree.Solves t17205 goal := N17205.conclusion
theorem solve17204 : AffineWireTree.Solves t17204 goal := AffineWireTree.combine t17204 l17204 goal solve17205 solve17206
theorem solve17203 : AffineWireTree.Solves t17203 goal := N17203.conclusion
theorem solve17202 : AffineWireTree.Solves t17202 goal := N17202.conclusion
theorem solve17201 : AffineWireTree.Solves t17201 goal := AffineWireTree.combine t17201 l17201 goal solve17202 solve17203
theorem solve17200 : AffineWireTree.Solves t17200 goal := N17200.conclusion
theorem solve17199 : AffineWireTree.Solves t17199 goal := N17199.conclusion
theorem solve17198 : AffineWireTree.Solves t17198 goal := N17198.conclusion
theorem solve17197 : AffineWireTree.Solves t17197 goal := AffineWireTree.combine t17197 l17197 goal solve17198 solve17199
theorem solve17196 : AffineWireTree.Solves t17196 goal := N17196.conclusion
theorem solve17195 : AffineWireTree.Solves t17195 goal := N17195.conclusion
theorem solve17194 : AffineWireTree.Solves t17194 goal := AffineWireTree.combine t17194 l17194 goal solve17195 solve17196
theorem solve17193 : AffineWireTree.Solves t17193 goal := AffineWireTree.combine t17193 l17193 goal solve17194 solve17197
theorem solve17192 : AffineWireTree.Solves t17192 goal := AffineWireTree.combine t17192 l17192 goal solve17193 solve17200
theorem solve17191 : AffineWireTree.Solves t17191 goal := AffineWireTree.combine t17191 l17191 goal solve17192 solve17201
theorem solve17190 : AffineWireTree.Solves t17190 goal := N17190.conclusion
theorem solve17189 : AffineWireTree.Solves t17189 goal := N17189.conclusion
theorem solve17188 : AffineWireTree.Solves t17188 goal := AffineWireTree.combine t17188 l17188 goal solve17189 solve17190
theorem solve17187 : AffineWireTree.Solves t17187 goal := N17187.conclusion
theorem solve17186 : AffineWireTree.Solves t17186 goal := AffineWireTree.combine t17186 l17186 goal solve17187 solve17188
theorem solve17185 : AffineWireTree.Solves t17185 goal := N17185.conclusion
theorem solve17184 : AffineWireTree.Solves t17184 goal := AffineWireTree.combine t17184 l17184 goal solve17185 solve17186
theorem solve17183 : AffineWireTree.Solves t17183 goal := AffineWireTree.combine t17183 l17183 goal solve17184 solve17191
theorem solve17182 : AffineWireTree.Solves t17182 goal := AffineWireTree.combine t17182 l17182 goal solve17183 solve17204
theorem solve17181 : AffineWireTree.Solves t17181 goal := N17181.conclusion
theorem solve17180 : AffineWireTree.Solves t17180 goal := N17180.conclusion
theorem solve17179 : AffineWireTree.Solves t17179 goal := AffineWireTree.combine t17179 l17179 goal solve17180 solve17181
theorem solve17178 : AffineWireTree.Solves t17178 goal := N17178.conclusion
theorem solve17177 : AffineWireTree.Solves t17177 goal := N17177.conclusion
theorem solve17176 : AffineWireTree.Solves t17176 goal := AffineWireTree.combine t17176 l17176 goal solve17177 solve17178
theorem solve17175 : AffineWireTree.Solves t17175 goal := AffineWireTree.combine t17175 l17175 goal solve17176 solve17179
theorem solve17174 : AffineWireTree.Solves t17174 goal := N17174.conclusion
theorem solve17173 : AffineWireTree.Solves t17173 goal := AffineWireTree.combine t17173 l17173 goal solve17174 solve17175
theorem solve17172 : AffineWireTree.Solves t17172 goal := N17172.conclusion
theorem solve17171 : AffineWireTree.Solves t17171 goal := N17171.conclusion
theorem solve17170 : AffineWireTree.Solves t17170 goal := AffineWireTree.combine t17170 l17170 goal solve17171 solve17172
theorem solve17169 : AffineWireTree.Solves t17169 goal := N17169.conclusion
theorem solve17168 : AffineWireTree.Solves t17168 goal := AffineWireTree.combine t17168 l17168 goal solve17169 solve17170
theorem solve17167 : AffineWireTree.Solves t17167 goal := N17167.conclusion
theorem solve17166 : AffineWireTree.Solves t17166 goal := AffineWireTree.combine t17166 l17166 goal solve17167 solve17168
theorem solve17165 : AffineWireTree.Solves t17165 goal := N17165.conclusion
theorem solve17164 : AffineWireTree.Solves t17164 goal := AffineWireTree.combine t17164 l17164 goal solve17165 solve17166
theorem solve17163 : AffineWireTree.Solves t17163 goal := N17163.conclusion
theorem solve17162 : AffineWireTree.Solves t17162 goal := N17162.conclusion
theorem solve17161 : AffineWireTree.Solves t17161 goal := AffineWireTree.combine t17161 l17161 goal solve17162 solve17163
theorem solve17160 : AffineWireTree.Solves t17160 goal := N17160.conclusion
theorem solve17159 : AffineWireTree.Solves t17159 goal := N17159.conclusion
theorem solve17158 : AffineWireTree.Solves t17158 goal := AffineWireTree.combine t17158 l17158 goal solve17159 solve17160
theorem solve17157 : AffineWireTree.Solves t17157 goal := AffineWireTree.combine t17157 l17157 goal solve17158 solve17161
theorem solve17156 : AffineWireTree.Solves t17156 goal := N17156.conclusion
theorem solve17155 : AffineWireTree.Solves t17155 goal := N17155.conclusion
theorem solve17154 : AffineWireTree.Solves t17154 goal := AffineWireTree.combine t17154 l17154 goal solve17155 solve17156
theorem solve17153 : AffineWireTree.Solves t17153 goal := AffineWireTree.combine t17153 l17153 goal solve17154 solve17157
theorem solve17152 : AffineWireTree.Solves t17152 goal := N17152.conclusion
theorem solve17151 : AffineWireTree.Solves t17151 goal := AffineWireTree.combine t17151 l17151 goal solve17152 solve17153
theorem solve17150 : AffineWireTree.Solves t17150 goal := N17150.conclusion
theorem solve17149 : AffineWireTree.Solves t17149 goal := N17149.conclusion
theorem solve17148 : AffineWireTree.Solves t17148 goal := N17148.conclusion
theorem solve17147 : AffineWireTree.Solves t17147 goal := AffineWireTree.combine t17147 l17147 goal solve17148 solve17149
theorem solve17146 : AffineWireTree.Solves t17146 goal := AffineWireTree.combine t17146 l17146 goal solve17147 solve17150
theorem solve17145 : AffineWireTree.Solves t17145 goal := N17145.conclusion
theorem solve17144 : AffineWireTree.Solves t17144 goal := AffineWireTree.combine t17144 l17144 goal solve17145 solve17146
theorem solve17143 : AffineWireTree.Solves t17143 goal := N17143.conclusion
theorem solve17142 : AffineWireTree.Solves t17142 goal := AffineWireTree.combine t17142 l17142 goal solve17143 solve17144
theorem solve17141 : AffineWireTree.Solves t17141 goal := AffineWireTree.combine t17141 l17141 goal solve17142 solve17151
theorem solve17140 : AffineWireTree.Solves t17140 goal := AffineWireTree.combine t17140 l17140 goal solve17141 solve17164
theorem solve17139 : AffineWireTree.Solves t17139 goal := N17139.conclusion
theorem solve17138 : AffineWireTree.Solves t17138 goal := N17138.conclusion
theorem solve17137 : AffineWireTree.Solves t17137 goal := AffineWireTree.combine t17137 l17137 goal solve17138 solve17139
theorem solve17136 : AffineWireTree.Solves t17136 goal := AffineWireTree.combine t17136 l17136 goal solve17137 solve17140
theorem solve17135 : AffineWireTree.Solves t17135 goal := AffineWireTree.combine t17135 l17135 goal solve17136 solve17173
theorem solve17134 : AffineWireTree.Solves t17134 goal := AffineWireTree.combine t17134 l17134 goal solve17135 solve17182
theorem solve17133 : AffineWireTree.Solves t17133 goal := N17133.conclusion
theorem solve17132 : AffineWireTree.Solves t17132 goal := AffineWireTree.combine t17132 l17132 goal solve17133 solve17134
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    have v17131 : Valid t17131 x := by
      refine push_valid 38 t17089 ⟨negLinear l17089, true⟩ x v17089 ?_
      change 0 < evalLinear (negLinear l17089) x
      rw [evalLinear_neg, e17089]
      exact neg_pos.mpr (hneg 6438 (by decide))
    have e17131 : evalLinear l17131 x = signedMass w 4819 := eval_mask w 4819 l17131 (by decide +kernel)
    have v17132 : Valid t17132 x := by
      refine push_valid 38 t17131 ⟨l17131, false⟩ x v17131 ?_
      change 0 ≤ evalLinear l17131 x
      rw [e17131]
      exact hpos 4819 (by decide)
    exact solve17132 x (fun j => hw.nonneg _) (weights_mass w hw) v17132
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
