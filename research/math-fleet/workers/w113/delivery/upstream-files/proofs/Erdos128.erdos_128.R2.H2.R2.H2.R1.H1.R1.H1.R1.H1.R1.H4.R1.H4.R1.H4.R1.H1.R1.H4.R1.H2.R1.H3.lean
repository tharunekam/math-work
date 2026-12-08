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
def t17207 := AffineClosure.negative t17131 l17131
def l17207 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17208 := AffineClosure.positive t17207 l17207
def l17208 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17209 := AffineClosure.positive t17208 l17208
def l17209 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17210 := AffineClosure.positive t17209 l17209
def l17210 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17211 := AffineClosure.positive t17210 l17210
def t17212 := AffineClosure.negative t17210 l17210
def t17213 := AffineClosure.negative t17209 l17209
def l17213 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17214 := AffineClosure.positive t17213 l17213
def t17215 := AffineClosure.negative t17213 l17213
def l17215 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17216 := AffineClosure.positive t17215 l17215
def t17217 := AffineClosure.negative t17215 l17215
def l17217 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17218 := AffineClosure.positive t17217 l17217
def t17219 := AffineClosure.negative t17217 l17217
def t17220 := AffineClosure.negative t17208 l17208
def l17220 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17221 := AffineClosure.positive t17220 l17220
def t17222 := AffineClosure.negative t17220 l17220
def t17223 := AffineClosure.negative t17207 l17207
def l17223 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17224 := AffineClosure.positive t17223 l17223
def l17224 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17225 := AffineClosure.positive t17224 l17224
def t17226 := AffineClosure.negative t17224 l17224
def l17226 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t17227 := AffineClosure.positive t17226 l17226
def l17227 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17228 := AffineClosure.positive t17227 l17227
def l17228 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t17229 := AffineClosure.positive t17228 l17228
def t17230 := AffineClosure.negative t17228 l17228
def t17231 := AffineClosure.negative t17227 l17227
def t17232 := AffineClosure.negative t17226 l17226
def l17232 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17233 := AffineClosure.positive t17232 l17232
def l17233 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17234 := AffineClosure.positive t17233 l17233
def t17235 := AffineClosure.negative t17233 l17233
def t17236 := AffineClosure.negative t17232 l17232
def l17236 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17237 := AffineClosure.positive t17236 l17236
def t17238 := AffineClosure.negative t17236 l17236
def t17239 := AffineClosure.negative t17223 l17223
def l17239 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17240 := AffineClosure.positive t17239 l17239
def l17240 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17241 := AffineClosure.positive t17240 l17240
def l17241 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17242 := AffineClosure.positive t17241 l17241
def l17242 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17243 := AffineClosure.positive t17242 l17242
def t17244 := AffineClosure.negative t17242 l17242
def l17244 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17245 := AffineClosure.positive t17244 l17244
def t17246 := AffineClosure.negative t17244 l17244
def l17246 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t17247 := AffineClosure.positive t17246 l17246
def l17247 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17248 := AffineClosure.positive t17247 l17247
def t17249 := AffineClosure.negative t17247 l17247
def t17250 := AffineClosure.negative t17246 l17246
def l17250 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17251 := AffineClosure.positive t17250 l17250
def t17252 := AffineClosure.negative t17250 l17250
def l17252 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17253 := AffineClosure.positive t17252 l17252
def t17254 := AffineClosure.negative t17252 l17252
def t17255 := AffineClosure.negative t17241 l17241
def l17255 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t17256 := AffineClosure.positive t17255 l17255
def t17257 := AffineClosure.negative t17255 l17255
def l17257 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17258 := AffineClosure.positive t17257 l17257
def t17259 := AffineClosure.negative t17257 l17257
def l17259 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17260 := AffineClosure.positive t17259 l17259
def l17260 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t17261 := AffineClosure.positive t17260 l17260
def t17262 := AffineClosure.negative t17260 l17260
def l17262 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17263 := AffineClosure.positive t17262 l17262
def t17264 := AffineClosure.negative t17262 l17262
def l17264 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t17265 := AffineClosure.positive t17264 l17264
def t17266 := AffineClosure.negative t17264 l17264
def t17267 := AffineClosure.negative t17259 l17259
def l17267 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17268 := AffineClosure.positive t17267 l17267
def t17269 := AffineClosure.negative t17267 l17267
def l17269 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17270 := AffineClosure.positive t17269 l17269
def t17271 := AffineClosure.negative t17269 l17269
def l17271 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17272 := AffineClosure.positive t17271 l17271
def t17273 := AffineClosure.negative t17271 l17271
def t17274 := AffineClosure.negative t17240 l17240
def l17274 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17275 := AffineClosure.positive t17274 l17274
def l17275 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17276 := AffineClosure.positive t17275 l17275
def t17277 := AffineClosure.negative t17275 l17275
def t17278 := AffineClosure.negative t17274 l17274
def l17278 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17279 := AffineClosure.positive t17278 l17278
def t17280 := AffineClosure.negative t17278 l17278
def t17281 := AffineClosure.negative t17239 l17239
def l17281 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17282 := AffineClosure.positive t17281 l17281
def l17282 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17283 := AffineClosure.positive t17282 l17282
def l17283 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17284 := AffineClosure.positive t17283 l17283
def t17285 := AffineClosure.negative t17283 l17283
def t17286 := AffineClosure.negative t17282 l17282
def l17286 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17287 := AffineClosure.positive t17286 l17286
def t17288 := AffineClosure.negative t17286 l17286
def t17289 := AffineClosure.negative t17281 l17281
end W113Vega13.C00

namespace W113Vega13.C00.N17211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe2c58fcea724552a86,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013901340130022308]⟩,⟨2,0xe50095e288e01d6460,0x110201010001,[.raw 2 0x35fddfd 17 0x12f020139023401320130012e0201020d]⟩,⟨2,0x1d37c6823a0c74d4d0e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x13f2bee53944ee82452,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4f2b8f8ea52deda9a2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9d88465eb2247f7956,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x2aa59b2790bc6a8d32,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x54c26f3ba8f0b01242,0x1001210101110,[.raw 2 0x1f77757 17 0x139023401320130012e0201020d012f02]⟩,⟨2,0xdf37acb3526b3a2ac6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,0x86cd3c9abeff19750c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x177431e778b8f1e45e,0x110210000111,[.raw 2 0x35f7fd5 34 0x53a01a53932371933503201873001c32f018c2e01296e241413021002ac19013402]⟩,⟨2,0x9f467fada1140ff82c,0x1201001010011,[.raw 2 0x1f7ddf5 33 0x13a0201c83902de366435019632642f7d2e322b012804260a1e46191e0f03c219]⟩,⟨2,0x12b0008c3ec38951c0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x205983611fd775387e,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013602]⟩,⟨2,0x3ad2d09c11a38e4020,0x1101001010012,[.raw 2 0x177ddf7 23 0x13a0203360335013401320230022e0824022302000413]⟩,⟨2,0xa77b77b8ec2fddcfc2,0x110210001110,[.raw 2 0x35f7f57 12 0x139020134012f012e020c08]⟩,⟨2,0xd794e7a2a78536b090,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x8ac65ba31f090c00c4,0x12110101100,[.raw 2 0x3dd775f 32 0x5395f36463505330a31282f412e1e2b02271424021d20181414018c1b013a02]⟩,⟨2,0x56cc2d6659c05862fe,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x134012f012e020c08013902]⟩,⟨2,0x5abbbef21837024e10,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0xaa37f93858441c95e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17211.length) := [(0x7af63b6417e1ebec45a,1,44),(0x3349f6ef79ad132eb56,1,50),(0x2f017041114f3fd632c,13,36),(0x3923cb4cd8c783c97dc,13,58),(0x9315c338e59729198c,15,46),(0x5a7dd07b2e2c10ca1c8,17,35),(0x92e0a149e32844588,17,52),(0xfaba0c7e46457a84f8,17,58),(0x2bc22101cb1239cfa4,18,53),(0x121e426394fae6cf250,18,56),(0x3b53fee723a996398e,18,58),(0x34530ee51c7f775ee3c,20,43),(0xedba7d79cf67dd59c4,21,54),(0x40609bb912f9c5462ae,22,50),(0x3e2887304cb6bc5d4b6,22,55),(0x1386030141460a78850,23,53),(0x1527b8d86030d02b55a,23,56),(0x17639482049139cd09c,24,25),(0x1676f3b2934bd1fc8c,24,29),(0x28e4f929a6f6a70576,24,46),(0x2a87168151379241c62,24,57),(0x2acbb0b8784b0ef6c4,25,33),(0x126395afd8fe28dada8,25,46),(0x3d2715124bcd9aff958,25,48),(0x1d0c43a9f8ac1ea7d9e,25,53),(0x2752b72c80b2d6c08ca,25,55),(0xfe2a11b8d8c7bbfd80,26,35),(0x3dbcc6a33871616213c,26,50),(0x19ae7263d7c3c101612,26,58),(0x1356bf6226e50931132,27,57),(0x63d703f672a373c198,29,36),(0x1b2e036fd02b5900da,29,50),(0x59dbb125c0de74c06,29,52),(0xdb84219964520c755c,29,58),(0xc599cc47e9f40e3d30,30,52),(0x9386a60fe91c7c37cd8,31,35),(0x48ed54c4c58f77c5960,31,51),(0x155e309f09cf6e5a07a,31,53),(0x18891b93451a79081d2,31,56),(0x4500c921ce87553437e,31,57),(0x10827a75de089b9f7ae,32,52),(0x1921d611ca6174b4434,32,54),(0x6ec3e20b01200c819a,33,49),(0x65faf2c8d4d453e808,33,58),(0x1a6080135b3d530d017a,35,46),(0x33c3118045318770d8,36,38),(0x86522aa46901c2da44,36,40),(0x155da3bf70b9bdb84d0,36,53),(0x351eb0e886c91bfd0e,38,46),(0x88d5fc7979f8febe7d,38,52),(0x227eee7c61ae02f271,38,54),(0x9e81ba4c1c76a2a85,39,43),(0x46ae96c101a67784af,39,48),(0x25c9a0cdc1e4555c40,39,57),(0x451674f7e26d953a54,40,55),(0x6b97cbc88c64edb45b6,43,43),(0x2f1e2ece50c26026440,43,46),(0x1d998ceef8f1175c3cb,43,48),(0x2411d7bfb4b0e0995a8,44,51),(0xc51a60fad8096edd0f5,46,51),(0x41a31b46a75bde37af,46,53),(0x299c0384eb424a57eb6,46,56),(0x6d6e027472425c18237,47,47),(0x26448a9af2e6c571c6c,48,50),(0x1b414171c591562fbe,49,51),(0xaaea1460fa4bc7e8478,49,52),(0x8996d5451d9f8bd6b4f,50,51),(0xafab7619517262b4b2,51,52),(0x797af688c4806cbc1c7,51,57),(0x4ef80e7cc2123dc6046,53,55),(0x4d3695c598696020f44,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17211

namespace W113Vega13.C00.N17212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,85646,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x1e46a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,33167,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,87121,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013901340130022308]⟩,⟨2,90728,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2157d,0x20110101100,[.raw 2 0x3fd775f 10 0x13a020138020c020106]⟩,⟨2,0x23053,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,0x1c3fa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,11439,0x110010001112,[.raw 2 0x35f7f57 12 0x137020134012f012e020c08]⟩,⟨2,6804,0x1001210101110,[.raw 2 0x1f77757 17 0x139023401320130012e0201020d012f02]⟩,⟨2,0x2363b,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,9930,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,10477,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17212.length) := [(3401,0,0),(7739,0,1),(7234,0,2),(6588,0,3),(7343,0,4),(7762,0,5),(7069,0,6),(7800,0,7),(7829,0,8),(7044,0,9),(5777,0,10),(5389,0,11),(8638,0,12),(2392,1,1),(4995,1,2),(7343,1,3),(7896,1,4),(7983,1,5),(8104,1,6),(6689,1,7),(7358,1,8),(7153,1,9),(7104,1,10),(6184,1,11),(5989,1,12),(0x100cd7,1,43),(0x3a8cbd,1,44),(0xbc534,1,47),(0x1ee2fe,1,50),(0x69b2e,1,53),(0xbade7,1,56),(2636,2,2),(7334,2,3),(8209,2,4),(8117,2,5),(7593,2,6),(6361,2,7),(7911,2,8),(6879,2,9),(6773,2,10),(6689,2,11),(5745,2,12),(0x109d03,2,57),(3786,3,3),(7091,3,4),(6569,3,5),(7315,3,6),(6653,3,7),(6727,3,8),(7907,3,9),(7351,3,10),(7633,3,11),(0xd8ddf,3,12),(0x98dbfa,3,35),(0x42878,3,43),(0x1ab448,3,57),(3980,4,4),(7614,4,5),(6104,4,6),(8229,4,7),(6259,4,8),(6323,4,9),(6176,4,10),(6820,4,11),(4915,4,12),(3587,5,5),(6061,5,6),(7634,5,7),(6576,5,8),(5820,5,9),(6550,5,10),(7632,5,11),(5871,5,12),(3389,6,6),(7615,6,7),(6604,6,8),(7501,6,9),(7870,6,10),(7528,6,11),(7271,6,12),(3429,7,7),(7398,7,8),(6818,7,9),(6020,7,10),(6328,7,11),(7484,7,12),(3083,8,8),(6267,8,9),(8013,8,10),(7999,8,11),(6579,8,12),(4114,9,9),(8445,9,10),(8027,9,11),(6704,9,12),(3775,10,10),(7220,10,11),(9714,10,12),(3423,11,11),(7726,11,12),(3390,12,12),(0x32629,12,43),(0xaba01,12,46),(0x31f756,12,55),(0x98cf5,12,57),(0x1c9d5,13,36),(0x18e22,13,55),(0x21d24,15,55),(42654,24,25),(81294,24,35),(0x26e2e,24,36),(0x1d33f,24,54),(0x323bf,24,55),(6620,25,26),(41651,25,33),(0x39055,25,36),(0x134503,25,48),(0x4bae0,25,52),(0x302fd,25,53),(0x2c1fa,25,55),(47584,26,43),(0x37dca,29,43),(45036,29,56),(0x98663,31,35),(0x1b486,31,57),(0x83ed7,33,57),(0x85a32,34,36),(0x242afa,35,36),(0x9eb7f,35,44),(0x429791,35,46),(0x22d410,35,50),(0x21c69c,35,52),(0xd63b5,36,43),(0xefdfb,36,52),(0x24b889,36,56),(0x3885da,36,57),(72465,39,48),(4798,39,51),(43179,43,54),(0x877ad,43,55),(0x87932,43,57),(74440,44,52),(0x37181,46,51),(48831,46,53),(15566,46,56),(0x1c5c3d,46,57),(0xdbde8,48,50),(0xba2e5,48,55),(0x97395,48,57),(0x4e78d,49,56),(0x565b9,50,51),(0x19238e,50,52),(0x64155,50,58),(0x6985b,52,52),(0x17b297,52,57),(26411,53,54),(0x682f4,54,57),(0x52665,54,58),(0xadc35,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42665,![3,1,-3,-1,2,-2,-4,-1,2,2,-2,3,1]),(501,![18,-16,-40,9,3,3,-3,27,10,-3,3,-27,-36]),(1274,![5,-2,19,-22,11,28,-19,5,8,-40,-21,-4,-8]),(691,![29,37,-23,0,36,-40,3,-25,17,4,-19,36,16]),(4946,![2,1,-1,0,4,1,-1,3,-1,-1,-3,-3,-4]),(276,![18,10,-8,2,36,13,-8,28,-5,-8,-33,-29,-40]),(432,![26,-40,-27,1,5,1,16,-17,-12,-7,20,14,-26]),(705,![40,2,-29,-18,-25,-11,4,29,9,-14,10,-32,34]),(637,![29,35,35,-4,-29,-32,-30,29,-40,-23,32,34,-37])]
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
theorem conclusion : AffineWireTree.Solves t17212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17212

namespace W113Vega13.C00.N17214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe57875de4fa235a6dc,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020136020704]⟩,⟨2,0x1a7c2db700a6596a16,0x1102001010011,[.raw 2 0x17fddf5 19 0x13a020f360535052e0a2b021e021d06180f0f]⟩,⟨2,0x31c2fc0f2f5db5b71ba,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x5ad1a1d3c28f249888,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x102619431a32d8fba98,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5397420caea7885032,0x1012011000011,[.raw 2 0x1df5ff5 23 0x12b020a3a05370a360531052e0220021d06180a030f13]⟩,⟨2,0xea047084ef370e49e,0x102100111100,[.raw 2 0x37df55f 23 0xa3a05370a360531052e0220021d06180a030f13012b02]⟩,⟨2,0xd2bb540e5ca529af32,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x93c86063486780d39c,0x1101001010012,[.raw 2 0x177ddf7 29 0x13a020a39283628350f3205300f2f1e2e6e24021f04180c1602154119]⟩,⟨2,0x9586c3ab81fbfe52ee,0x1001011210001,[.raw 2 0x1f75dfd 37 0x2de3919384b357d324b2f322e01e12d322b0828022601a01964180a0f05d51b0136020104]⟩,⟨2,0xa5c8e8aa67d1d5b2a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x82a14a1834c77507cc,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d013902]⟩,⟨2,0x4ffbd81513c09b40c2,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x6125898ba6a28253cc,0x210010001111,[.raw 2 0x3df7f55 8 0x137020131020c04]⟩,⟨2,0x98380698ee1afa9a10,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,0x525a4ed04ae48e4f0a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17214.length) := [(0x104937bea2631770f28,1,39),(0x596e73c85a3bf54a4e,1,50),(0x1f200c04f3d676c3c18,3,25),(0x882abf44496552c168,13,46),(0xb7f7358234feb0d408,13,52),(0x2b25520d451e8d5eaf6,13,58),(0x12c6e0893f01c55ecc4,15,36),(0x150100d80751ab9ff4a,15,55),(0x3108019c380aab8ac4,17,35),(0xc6e8e465b019ae4c0a,21,55),(0x37eb5031e5f64800982,22,55),(0x234c76d38bea9264e66,23,53),(0x1ea9ec05b021130abc0,24,25),(0x4d211388c2ed988fd4,24,29),(0x59e60bfb64ceda9358,24,36),(0x76575025adf9d020d8,24,51),(0x5bf3962bd180ff86f0,25,31),(0x26b9b6c5e4e2697de5a,25,46),(0xed32b36be0d525f030,25,53),(0x5da97ae845f87c42c78,25,54),(0x8141693717da8ebca,25,55),(0x409ba300d9dd8fc45ce,25,57),(0x15f0c6d6eb4fb88737e,26,50),(0xe0ede03b0fae1dd3a2,26,55),(0x70804651dd20a066784,26,58),(0xbab6715affc5ea87bc,29,36),(0x1a028314de721c6e54,29,39),(0x1406626a42b9c6d383e,29,43),(0x5db3d5d5733b22c6f6a,29,47),(0x7253876a28a0a2c62a,29,49),(0x2b5cb838c2816013782,29,50),(0x14c0ef4b1ff4af4dab6,29,58),(0x18f8478c5a872203c4e,30,55),(0x1c0ab6d8e9c6a51a908,31,34),(0x4102def40d651193040,31,35),(0x5fc084f4e3dfb0f971e,31,51),(0x25aaa55e6b25bd925be,31,53),(0x14e5cef9907e022a732,31,55),(0x177f83f5a3f4928efa4,31,56),(0x5e847be54bfe8f6ce8,32,46),(0x46c573cb9f92e5eb358,32,52),(0x2e8cda5e9111ee9083c,32,54),(0x1d1ddf44f42fdd608fa,32,55),(0x14b25a553455ded3bb0,32,58),(0x38ae654b7d7c281c098,33,49),(0x4cf45dad0d4fecbd1b0,34,50),(0x19f31f49de921ef4c612,35,46),(0x33eaec8709b4a3b90e,36,38),(0x4b3c2a7d0afa41ab64,36,40),(0xb1dea4b36c822ca3bc,36,41),(0x1ed4e8edb6167e84264,36,47),(0x3ef9beca6367d1d729,38,46),(0x65e31391cbbc11eb05,38,52),(0x31d4efe8fba1345344,38,54),(0x2a613886278753b2c4,39,48),(0x29dc75ee06b76053e0,39,54),(0x1cedf047a6d8cbf450,39,56),(0x11c21e8470bbecedbe,39,57),(0x5e0a2c44644ef8b7b4,40,55),(0xc7afbe3a5c9956f213b,43,43),(0x361264d33da9c296bd4,43,46),(0x612314973e517de307,44,51),(0x7740750f4893234be2,45,55),(0xb9883cc409784b2d02c,46,51),(0x5212824db936f3f7f18,46,53),(0x2f963060f7a7bc3dae2,46,56),(0x56b2d5bdfcb702890a,46,57),(0x50d3d77107c3891223e,48,50),(0x1c04af8e5aabc5025c4,49,51),(0x49e57451d00b6e2a613,49,52),(0x36e0c532e6886aa1edf,50,51),(0x30004b19d3bb19d7ce8,50,53),(0x20b493f3fac445443d4,50,57),(0x848defc8bb671302a66,52,56),(0x21157b5a6972c345af0,56,58),(0x1a90cb1fdd885484026,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17214

namespace W113Vega13.C00.N17216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25d2b,0x11021000011,[.raw 2 0x3d7dff5 8 0x13b020132020404]⟩,⟨2,75976,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0x1f757,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020136020c020406]⟩,⟨2,0x2544f,0x20110101100,[.raw 2 0x3fd775f 10 0x13a020138020c020106]⟩,⟨2,12236,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a020c040138020104]⟩,⟨2,70374,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1ed54,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,40958,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,8468,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,75183,0x110010001211,[.raw 2 0x35f7f75 10 0x1370201340130012c06]⟩,⟨2,27897,0x110010001112,[.raw 2 0x35f7f57 34 0x13702039a39233669344630232e062a03b82410214a1d3c181e1702141e1204ab1b]⟩,⟨2,44304,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,63769,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,3557,0x112010000111,[.raw 2 0x35f7fd5 10 0x1370131013006013402]⟩,⟨2,14554,0x121001010011,[.raw 2 0x377ddf5 10 0x138020104013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17216.length) := [(12126,0,0),(25117,0,1),(25600,0,2),(25122,0,3),(25366,0,4),(24700,0,5),(24963,0,6),(24947,0,7),(25605,0,8),(26128,0,9),(24981,0,10),(25657,0,11),(23831,0,12),(12551,1,1),(25148,1,2),(25120,1,3),(25131,1,4),(25129,1,5),(25174,1,6),(25081,1,7),(25131,1,8),(25149,1,9),(25146,1,10),(25174,1,11),(25136,1,12),(0x12e506,1,13),(0x4d87c,1,17),(0x6aac3,1,24),(0x34b5a,1,25),(0x46f74,1,29),(0x15b70b,1,31),(0x1bf0d7,1,44),(0xfc566,1,49),(0x122847,1,50),(0x12573c,1,51),(12433,2,2),(25092,2,3),(24981,2,4),(25600,2,5),(25087,2,6),(25515,2,7),(24751,2,8),(24382,2,9),(25222,2,10),(24506,2,11),(25916,2,12),(12577,3,3),(25133,3,4),(25120,3,5),(25137,3,6),(25109,3,7),(25157,3,8),(25112,3,9),(25158,3,10),(25160,3,11),(25110,3,12),(52702,3,39),(3329,3,40),(0xbd6da,3,50),(0x24e9f0,3,57),(12594,4,4),(24876,4,5),(25129,4,6),(25017,4,7),(25260,4,8),(25306,4,9),(24956,4,10),(25410,4,11),(25242,4,12),(12825,5,5),(25713,5,6),(24731,5,7),(24584,5,8),(24585,5,9),(25826,5,10),(24724,5,11),(25224,5,12),(12327,6,6),(25900,6,7),(25034,6,8),(24845,6,9),(25006,6,10),(24314,6,11),(25144,6,12),(99608,6,54),(12041,7,7),(25017,7,8),(25304,7,9),(25625,7,10),(25859,7,11),(24963,7,12),(12730,8,8),(25440,8,9),(24800,8,10),(25707,8,11),(25234,8,12),(12647,9,9),(24545,9,10),(25542,9,11),(25655,9,12),(0xa9d84,9,55),(12653,10,10),(24312,10,11),(25409,10,12),(0x4a4da7,10,36),(12660,11,11),(25091,11,12),(11872,12,12),(87965,12,24),(0xf6239,12,51),(0x418c6,13,36),(0x3d634,13,55),(0x9bb87,13,57),(0x2adab,14,55),(0xa1bd3,15,55),(0x669ad,16,52),(0x34af5,16,57),(0x2b55b,18,59),(73957,19,51),(45571,21,55),(0x72e8d,22,55),(0x308b9,24,25),(83014,24,50),(0xdbea4,25,48),(0x3d91f,25,54),(0x284f8,26,55),(27784,28,59),(50761,29,33),(0x19c10,29,59),(0x21637,31,59),(0x205b8,32,52),(0x21739c,34,36),(0x210d96,34,50),(0x23835a,35,36),(0x2edbd5,35,46),(0x64c11,35,50),(0x271824,35,52),(24011,35,54),(0x1d18c9,35,55),(0xde8f7,36,47),(11385,36,53),(0xf7e2b,36,54),(0xa4fde,36,56),(0x218a3,37,59),(37150,39,48),(4906,39,56),(21453,39,57),(12033,42,59),(0x7b941,43,54),(90909,46,51),(0xf7570,48,50),(0xc82bb,48,51),(0x19d67,48,55),(0x1430b5,49,57),(61656,49,59),(0xf3e5a,50,51),(0x8eb8a,50,52),(0x19d4be,50,54),(0x511c1,50,56),(0xa26fc,51,54),(0x319ef,52,52),(28138,53,54),(0x505f2,54,59),(0x79bb5,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(815,![24,0,-23,0,14,-40,-18,1,30,34,-31,39,-10]),(931,![20,-2,-1,0,-8,-14,34,-40,-10,-9,17,26,27]),(1074,![38,1,-27,0,-1,7,-13,23,-4,-22,-13,-16,40])]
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
theorem conclusion : AffineWireTree.Solves t17216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17216

namespace W113Vega13.C00.N17218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x85d04022407282770c,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xa4a48b9b8be8921994,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b012e012b020308]⟩,⟨2,0xa454b4ec52aede6ef6,0x110101000012,[.raw 2 0x35ddff7 32 0x13c0201dc3901dc37322f012a03281e200a1f501a76180a160a121e0e02f219]⟩,⟨2,0x2264ef7b7f5f67bdca,0x211011000011,[.raw 2 0x3d75ff5 10 0x1370131012b06013b02]⟩,⟨2,0x6acba8c8f1eaeaa096,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3384cde3548b5bc33c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0xc7046bdd2d1ff38fe,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b02013b0136013501330222020b]⟩,⟨2,0x1ccac920df278ca8b4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x30168e82cc675c401a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0xd24e6211554b0d1ca,0x1001010111102,[.raw 2 0x1f7755f 32 0x1dc3901dc37322f012a03281e200a1f501a76180a160a121e0e02f219013c02]⟩,⟨2,0x7557b8dfb61e06fdca,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x4483b88d00d5e5a196,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0201370131012b06]⟩,⟨2,0x54e5dd7045e27e2d80,0x110201001011,[.raw 2 0x35fdf75 21 0x13c020304053c05310a30052c02190618020f0f0f]⟩,⟨2,0x8a1a8f64e5470984c,0x110101001012,[.raw 2 0x35ddf77 33 0x13c0203040a3b14390a38053705320f300a2f0f2e0a2d021a04190a18040f281b]⟩,⟨2,0x9ae7b574683abb83e8,0x121001010011,[.raw 2 0x377ddf5 12 0x138020104013b013a012b06]⟩,⟨2,0x5330e0b227e2dca4e,0x1121001010011,[.raw 2 0x177ddf5 12 0x13b0138012b020108013a02]⟩,⟨2,0xd2faf12010066471fc,0x20110101100,[.raw 2 0x3fd775f 12 0x13a02013b0138012b020108]⟩,⟨2,0x58e61c3182c203eb7e,0x1001210110100,[.raw 2 0x1f775df 21 0x53c05310a30052c02190618020f0f0f013c020304]⟩,⟨2,0xe733e18688e2f6f80,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x6648662d3045d4d87c,0x110010001211,[.raw 2 0x35f7f75 10 0x1370201340130012c06]⟩,⟨2,0xc7d5edb13d697fab96,0x210010001111,[.raw 2 0x3df7f55 10 0x13702013b0131012b06]⟩,⟨2,0x601640677e30555712,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x404c13c3587ef2f406,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x220f6566b363a48c5a,0x110100201110,[.raw 2 0x35dff57 30 0x136020104053a41390a3805350f32052f372d052b02281e191818018717]⟩,⟨2,0x3c831f681a441b6284,0x1001011210001,[.raw 2 0x1f75dfd 30 0x53a41390a3805350f32052f372d052b02281e1918180187170136020104]⟩,⟨2,0x7db06cdcc7734c2ea4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x5e5292872857c8d36e,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17218.length) := [(0x32dad6b6f7ca9bf36c,2,39),(0x1402fe475bd91e2e4b0,3,38),(0x128ffac159f63c22c18,13,24),(0x79bd4829088a907b1c,13,26),(0xcff27b50d198fa510,13,29),(0x1105e258f1eb0fcff4c,13,48),(0x111318f951fc06259a6,13,55),(0x229fc19df6e42801232,14,55),(0x18771b52944b8cfe196,15,59),(0xbc515793b9484e4ef4,15,60),(0x1114640b5e659809ee8,16,57),(0xd655fc96d9a78b4d36,16,58),(0x1c830884eb7473880,17,39),(0x174e0df6dd9af0af8de,17,51),(0x7a64151f63ac47d01a,17,52),(0x35e384d14b1580869c,19,51),(0x23bf16b2c45b4c9cb4,19,52),(0x1420feed34ef0fd5b20,20,50),(0xffcf490bf7bc48110,20,60),(0x1cc9c03731e6a2a0da,21,43),(0xac140b9c6b2f89f07c,22,25),(0xefb73961fe63192ff4,22,36),(0x1ab7d1492fd707ebf82,22,55),(0x24da63b158d68b1844,24,39),(0x1b0b9ad0209fc27a9e,24,50),(0x42aa69ffb7ed80b5546,24,56),(0x529e280b1956d47860,24,57),(0x306becc75f180db8fe,24,59),(0x13d994f3167b4474380,25,33),(0x262dd31798d58c479f8,25,46),(0x10ed059a9bcd966e008,25,48),(0x173a89a567104914a3c,25,53),(0x341ddc3ba4d21e60bc2,25,57),(0x281ce44e096bb00aa86,29,56),(0xaa1e8d35e5cac65dae,30,55),(0x24524c1ee755a847d1c,31,35),(0xad378cdf53de70f408,31,51),(0xc8b23903f1b2eab3a,31,55),(0x11e93df6ab424be0bba,31,56),(0xf818ef1d8bbd3f07c0,33,35),(0x1cb14ff3cff6051e80c,33,56),(0x5219ebbb5b0e944adf6,33,60),(0xe137e5d2cf18c0847e,35,58),(0xe37f9a200bc35f37a,38,55),(0x425f2058c727b962b6,38,57),(0x20e05d3792ef7232cd,38,60),(0x20ae181bddcf17a28,39,44),(0x3d8542b3f182e648e4,39,46),(0xd25ec6c5580c6608e,39,48),(0x6dadac5da7b182ca49,39,51),(0x2536879aebc5be7ba,39,55),(0x231096b0dd07e2c2f6,39,57),(0x26f222886ccdf6370a,40,55),(0x5d3e015729bcfe97e1,41,60),(0x3ec6b218b113caea5,42,51),(0x646e9aa72d5420deb19,43,43),(0x1f67608f0dc26f0c2,44,51),(0xbc785be86885bc6297,46,51),(0x2eeed4866d89ee81f9d,48,50),(0x224c773ec72600542a1,49,52),(0x20e2b0d74a17bd3e70b,51,60),(0x19f6650387738bd7add,55,55),(0x1d280e714e9df122db,57,58),(0x86821fe896e9806a28b,58,58),(0x27f8c9f80b4d6e5babe,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17218

namespace W113Vega13.C00.N17219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,35055,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b02013b0136013501330222020b]⟩,⟨2,49976,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,24767,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,37004,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c02240401370131012b06]⟩,⟨2,14161,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,0x1d919,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c02012f020104]⟩,⟨2,71350,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x1a311,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,20193,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0201370131012b06]⟩,⟨2,67872,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013c02]⟩,⟨2,20251,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013b012e012b020308]⟩,⟨2,0x2a2e9,0x20110101100,[.raw 2 0x3fd775f 12 0x13a02013b0138012b020108]⟩,⟨2,18963,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a020139020b020106]⟩,⟨2,95805,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,64407,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,1072,0x110010001211,[.raw 2 0x35f7f75 10 0x1370201340130012c06]⟩,⟨2,51914,0x1001011210001,[.raw 2 0x1f75dfd 30 0x53a41390a3805350f32052f372d052b02281e1918180187170136020104]⟩,⟨2,6779,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1390205370a22041e021d021802100f0d]⟩,⟨2,19259,0x1121001010011,[.raw 2 0x177ddf5 12 0x13b0138012b020108013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17219.length) := [(4031,0,0),(6134,0,1),(4991,0,2),(6945,0,3),(6878,0,4),(5995,0,5),(7297,0,6),(6334,0,7),(7846,0,8),(6459,0,9),(9190,0,10),(6458,0,11),(6669,0,12),(4133,1,1),(7743,1,2),(6955,1,3),(7188,1,4),(7103,1,5),(6531,1,6),(6514,1,7),(6768,1,8),(7789,1,9),(5686,1,10),(8196,1,11),(7299,1,12),(0x612bba,1,36),(0x2162e,1,43),(0x22c92f,1,47),(0xedcea,1,49),(4331,2,2),(6944,2,3),(6325,2,4),(7374,2,5),(8634,2,6),(7417,2,7),(6477,2,8),(7950,2,9),(6199,2,10),(7161,2,11),(5642,2,12),(3477,3,3),(6953,3,4),(6954,3,5),(6960,3,6),(6939,3,7),(6947,3,8),(6980,3,9),(6925,3,10),(6959,3,11),(6940,3,12),(0x291eb,3,49),(0x62f5a,3,50),(0x16fcb7,3,59),(0xd1868,3,60),(3400,4,4),(6423,4,5),(7277,4,6),(6576,4,7),(7436,4,8),(7239,4,9),(7790,4,10),(7164,4,11),(6583,4,12),(3545,5,5),(7714,5,6),(7373,5,7),(6927,5,8),(7476,5,9),(7075,5,10),(6797,5,11),(6078,5,12),(3865,6,6),(7359,6,7),(5799,6,8),(5912,6,9),(5671,6,10),(6399,6,11),(7346,6,12),(3878,7,7),(6780,7,8),(7073,7,9),(6872,7,10),(6316,7,11),(6283,7,12),(3487,8,8),(6499,8,9),(6720,8,10),(7072,8,11),(7931,8,12),(3710,9,9),(5275,9,10),(7715,9,11),(7674,9,12),(3453,10,10),(6242,10,11),(8443,10,12),(4117,11,11),(7417,11,12),(3089,12,12),(1820,13,46),(0x5818c,13,52),(0x97bf1,13,55),(0x383dd,13,57),(0x1be1a,14,55),(3555,15,52),(22587,15,55),(97669,16,52),(22950,16,55),(0x5eea1,22,55),(0x19123,23,55),(6728,25,43),(53450,25,46),(0x64d55,25,48),(0x70818,25,52),(83671,25,55),(59915,25,57),(0x322eb,26,55),(11503,29,43),(47135,29,56),(0x94a5a,30,52),(0xb2865,30,55),(0x5f604,31,35),(0x1d802,32,54),(54329,33,43),(0x2f3676,35,36),(0x276744,35,46),(0x8381c,35,52),(0x7fbac,36,43),(0xff3ca,36,46),(0x3c4e3d,36,54),(0x3067a,36,56),(0x1b8fe3,36,60),(20718,39,46),(53015,39,48),(16439,39,54),(19968,39,57),(32136,39,58),(0x1b0f4,43,43),(0x78058,43,51),(0x518f0,43,53),(0x35d6b,44,54),(0x97c5a,46,60),(0x70ce2,47,54),(0x78ecb,48,50),(0x7646a,49,52),(0xb655d,49,54),(0x6b195,50,51),(0xdc271,50,57),(69188,50,58),(0xeb638,50,60),(0x19583,51,57),(0x4829e,52,52),(0x55777,52,59),(0x6114f,53,54),(0xff7a0,53,57),(0x2e29b,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(108,![12,8,-33,0,7,-10,-40,-12,17,9,10,14,15]),(33882,![1,-2,-2,0,1,0,-1,2,1,0,1,-3,-4]),(158,![8,-19,-23,0,7,5,-7,19,7,-1,13,-28,-40]),(979,![7,11,-14,0,4,-22,40,-34,9,-3,31,11,-16]),(740,![18,22,-22,0,15,-24,-15,-39,14,4,2,40,28]),(966,![40,-38,-34,0,3,-8,-2,1,8,-31,35,-28,6]),(104,![21,-10,18,0,16,19,-36,12,-19,-20,-40,-5,36])]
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
theorem conclusion : AffineWireTree.Solves t17219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17219

namespace W113Vega13.C00.N17221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,26424,0x11021000011,[.raw 2 0x3d7dff5 8 0x139020132020404]⟩,⟨2,0x315bb,0x11012000011,[.raw 2 0x3d77ff5 12 0x1390201370134012c020c08]⟩,⟨2,41536,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370134012c06]⟩,⟨2,44416,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,44857,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404013902]⟩,⟨2,49093,0x1120100111100,[.raw 2 0x17df55f 10 0x136020c020406013902]⟩,⟨2,74231,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020138020904]⟩,⟨2,61535,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201370134012e020c08]⟩,⟨2,0x2018a,0x1001010101112,[.raw 2 0x1f77757 12 0x1370134012e020c08012f02]⟩,⟨2,99366,0x1001210101110,[.raw 2 0x1f77757 8 0x138020904012f02]⟩,⟨2,59211,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,77198,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,15111,0x110010001211,[.raw 2 0x35f7f75 10 0x1370201340130012c06]⟩,⟨2,60597,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,12789,0x1000210101110,[.raw 2 0x1ff7757 23 0x1380205360535053105300a2f041d02180212020e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17221.length) := [(26777,0,0),(54050,0,1),(54783,0,2),(54935,0,3),(53499,0,4),(53878,0,5),(54605,0,6),(54570,0,7),(55290,0,8),(55596,0,9),(55322,0,10),(54678,0,11),(54270,0,12),(26763,1,1),(55021,1,2),(54811,1,3),(53297,1,4),(54950,1,5),(55235,1,6),(54088,1,7),(54274,1,8),(54384,1,9),(55978,1,10),(53990,1,11),(0x1838ce,1,12),(0x4481c,1,17),(0x84676,1,24),(0x1c7f88,1,44),(0xa9b0b,1,50),(27055,2,2),(54542,2,3),(55346,2,4),(54026,2,5),(53821,2,6),(55159,2,7),(55139,2,8),(55061,2,9),(53782,2,10),(54910,2,11),(54455,2,12),(27220,3,3),(55034,3,4),(54824,3,5),(54551,3,6),(54575,3,7),(54319,3,8),(54245,3,9),(54198,3,10),(54618,3,11),(54671,3,12),(0x32d42,3,15),(26323,4,4),(55038,4,5),(55646,4,6),(53695,4,7),(54338,4,8),(54479,4,9),(56457,4,10),(53963,4,11),(54671,4,12),(26399,5,5),(53269,5,6),(55580,5,7),(56339,5,8),(56520,5,9),(53760,5,10),(55396,5,11),(54058,5,12),(26591,6,6),(55665,6,7),(55750,6,8),(55901,6,9),(53310,6,10),(55300,6,11),(54075,6,12),(26870,7,7),(53628,7,8),(53556,7,9),(55586,7,10),(53986,7,11),(54958,7,12),(26455,8,8),(52678,8,9),(55174,8,10),(53794,8,11),(55090,8,12),(26118,9,9),(55188,9,10),(53754,9,11),(55310,9,12),(0x169b0d,9,56),(26260,10,10),(55444,10,11),(54274,10,12),(0x1019f1,10,55),(26986,11,11),(54844,11,12),(27159,12,12),(0xa90e3,12,51),(0x60e02,13,46),(0x48d85,13,48),(37134,13,52),(3822,13,56),(60080,15,55),(0x2150e,18,35),(15882,18,51),(68242,18,53),(10558,18,57),(10370,19,24),(0x19b2f,20,56),(40479,22,55),(73212,24,25),(0x7d01d,24,35),(59012,24,56),(0x50dd3,24,57),(54639,25,26),(24920,25,46),(0x1d46f,25,48),(0x38942,25,52),(0x56d39,25,55),(12590,25,57),(0x7dd27,26,50),(0x2d984,26,56),(0x1b175,30,55),(0x1c7e7,33,35),(0xad527,34,44),(0xd1e45,34,47),(0x20afb,34,50),(0x1ccce,34,52),(0xcdce2,35,46),(0x86117,35,47),(0x22a0cd,35,48),(0x3b35f7,35,52),(0x27963d,35,55),(0x183c36,35,56),(0x11cd4c,36,52),(0x25be2c,36,55),(28329,38,56),(18210,39,48),(10146,39,56),(0xbe26e,44,54),(0x6f764,45,55),(0x21b9f,46,57),(0x86927,47,47),(10637,47,52),(0x38727,47,57),(0x8f6ba,48,49),(0x98009,48,50),(0x12925a,48,55),(0x1d08ff,48,56),(0x14c6b2,50,52),(0x18cff8,50,54),(0xebb91,50,57),(32134,51,55),(0xa4609,51,56),(0x634b9,53,54),(0x9a1ad,53,56),(0x805db,55,55),(0x291c4,55,56),(0x18adef,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24835,![0,2,-2,0,3,-4,-4,3,4,4,-4,2,-1]),(404,![3,-21,19,0,-28,39,37,-29,-36,-40,36,-23,13]),(931,![18,-40,-25,10,11,7,-32,25,4,-10,18,-28,-2]),(944,![10,14,-15,6,3,-29,13,-4,23,-19,21,-1,40]),(135,![36,25,-8,-14,40,21,-3,2,-23,-33,-32,2,8]),(95609,![1,-2,-1,3,2,-1,1,-2,-4,3,1,3,2])]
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
theorem conclusion : AffineWireTree.Solves t17221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17221

namespace W113Vega13.C00.N17222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,89357,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,58431,0x100102111100,[.raw 2 0x37df55f 10 0x1370134012c06012b02]⟩,⟨2,13186,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390201370131012b06]⟩,⟨2,73568,0x120100111100,[.raw 2 0x37df55f 15 0x1390136013501330222020b012b02]⟩,⟨2,0x1bf9d,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201370134012e020c08]⟩,⟨2,0x245e2,0x1001010101112,[.raw 2 0x1f77757 12 0x1370134012e020c08012f02]⟩,⟨2,77610,0x1001210101110,[.raw 2 0x1f77757 8 0x138020904012f02]⟩,⟨2,0x19f98,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,24823,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370134012c06]⟩,⟨2,73381,0x211011000011,[.raw 2 0x3d75ff5 10 0x1370131012b06013902]⟩,⟨2,25992,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020138020904]⟩,⟨2,32540,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,0x1a7c5,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,31144,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,21541,0x1000210101110,[.raw 2 0x1ff7757 23 0x1380205360535053105300a2f041d02180212020e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17222.length) := [(3852,0,0),(7112,0,1),(7725,0,2),(7445,0,3),(7498,0,4),(7572,0,5),(7232,0,6),(8219,0,7),(8325,0,8),(8014,0,9),(8224,0,10),(7597,0,11),(7561,0,12),(4635,1,1),(8025,1,2),(7707,1,3),(7816,1,4),(7178,1,5),(8036,1,6),(7525,1,7),(7985,1,8),(8838,1,9),(6794,1,10),(9009,1,11),(7843,1,12),(0xa3227,1,47),(0x249d8a,1,50),(4071,2,2),(7801,2,3),(7617,2,4),(8240,2,5),(8517,2,6),(7262,2,7),(7029,2,8),(7463,2,9),(7955,2,10),(7596,2,11),(7982,2,12),(3492,3,3),(7587,3,4),(7088,3,5),(7073,3,6),(8680,3,7),(8082,3,8),(8799,3,9),(7848,3,10),(7607,3,11),(7694,3,12),(95847,3,25),(0x2bfce4,3,35),(0x10be50,3,36),(0xe3c3f,3,53),(0x51712,3,56),(0xce216,3,57),(3867,4,4),(6897,4,5),(6964,4,6),(8437,4,7),(8374,4,8),(8926,4,9),(7534,4,10),(8229,4,11),(7951,4,12),(4113,5,5),(8064,5,6),(7919,5,7),(7328,5,8),(7654,5,9),(8732,5,10),(6891,5,11),(7543,5,12),(4223,6,6),(7531,6,7),(7351,6,8),(7974,6,9),(8204,6,10),(7543,6,11),(7435,6,12),(3854,7,7),(8240,7,8),(7385,7,9),(7427,7,10),(8088,7,11),(7562,7,12),(4209,8,8),(7849,8,9),(7255,8,10),(7990,8,11),(7836,8,12),(3895,9,9),(6490,9,10),(8827,9,11),(7835,9,12),(4371,10,10),(6837,10,11),(7797,10,12),(4311,11,11),(8248,11,12),(4136,12,12),(0x3712f,13,46),(85634,13,52),(51355,15,52),(54668,17,56),(0x2af0e,24,25),(0x9a0fb,24,35),(0x6f95a,24,49),(24814,24,52),(0xa805a,24,55),(0x23a97,24,56),(0x3e3b0,25,48),(0x4a8ad,25,52),(0x4dede,25,53),(0x1f98d,25,54),(0x3aec0,26,50),(0x70a89,26,56),(16907,29,44),(36978,29,50),(0x1d450,29,51),(0x2f4c3,29,53),(977,32,55),(0xaff37,32,56),(0x63a53,33,35),(0x61e9c,33,49),(78312,33,55),(97139,33,56),(0x2bacb,34,47),(60664,35,36),(0x266787,35,46),(0xe4d83,36,54),(41046,36,55),(14725,38,56),(23123,39,46),(188,39,48),(29651,39,56),(0x52be8,43,43),(0x29a95,43,46),(0x6af66,43,48),(0x103796,43,51),(0x152ba9,43,53),(0xede91,43,55),(0x921eb,44,54),(0x180c26,45,55),(33914,46,53),(0x1f397,47,54),(0x15ee45,48,49),(0x35e39,48,50),(0x1be330,48,55),(0x2b657d,48,56),(0xddc95,50,52),(0x117e94,50,54),(0x4763b,51,55),(0x34d3d,51,56),(0x1de2a6,53,54),(0xaa3e3,53,55),(0x3765c,53,56),(0x3c713,55,56),(0x198d3b,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(306,![0,24,-22,-1,24,-40,-32,25,37,35,-35,31,0]),(31,![30,-35,-26,2,11,9,-40,17,8,-12,13,-26,-1]),(85,![24,29,-8,0,40,7,8,-10,-11,-37,-17,0,10]),(64978,![0,1,0,-1,0,0,1,1,1,0,0,-2,-4]),(518,![12,-40,-15,-2,-14,9,-9,28,22,-6,17,-34,-36]),(1144,![3,24,-1,-40,-16,-5,11,-4,19,-16,7,-1,-5]),(1348,![25,19,-18,-11,-12,-9,15,36,-39,24,2,-40,35]),(0x23def,![2,1,-2,0,4,-1,-1,2,2,-2,-3,0,-2]),(680,![15,-40,-11,0,9,-4,-27,7,13,-25,26,-11,22]),(536,![12,-4,-1,40,12,26,23,-30,-19,-30,-4,5,7])]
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
theorem conclusion : AffineWireTree.Solves t17222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17222

namespace W113Vega13.C00.N17225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x655b9,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,3176,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,1070,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,25375,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013902]⟩,⟨2,57039,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404013902]⟩,⟨2,76077,0x1120100111100,[.raw 2 0x17df55f 10 0x136020c020406013902]⟩,⟨2,42104,0x11021000011,[.raw 2 0x3d7dff5 8 0x139020132020404]⟩,⟨2,1556,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,76335,0x21011000011,[.raw 2 0x3f75ff5 10 0x139020136020c020406]⟩,⟨2,75630,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,98951,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,90748,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,12777,0x1100120101100,[.raw 2 0x17df75f 8 0x132020139020404]⟩,⟨2,24000,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17225.length) := [(709,0,0),(1580,0,1),(1829,0,2),(1938,0,3),(2078,0,4),(3158,0,5),(3063,0,6),(1670,0,7),(2648,0,8),(2998,0,9),(1360,0,10),(3331,0,11),(2072,0,12),(1528,1,1),(1350,1,2),(2015,1,3),(4188,1,4),(2339,1,5),(3583,1,6),(1350,1,7),(3521,1,8),(2149,1,9),(595,1,10),(2920,1,11),(3134,1,12),(0x110073,1,24),(0x5af33,1,44),(0x434ad4,1,47),(503,2,2),(1913,2,3),(2700,2,4),(2599,2,5),(3624,2,6),(1624,2,7),(3275,2,8),(2553,2,9),(1458,2,10),(3345,2,11),(2386,2,12),(474,3,3),(1486,3,4),(2549,3,5),(2525,3,6),(2784,3,7),(3063,3,8),(2416,3,9),(2178,3,10),(1991,3,11),(1170,3,12),(21824,3,24),(0xabc5c,3,25),(0x9edae5,3,35),(0x1a9d2,3,44),(68340,3,53),(1746,4,4),(1846,4,5),(2171,4,6),(2553,4,7),(2917,4,8),(1787,4,9),(1353,4,10),(1789,4,11),(2486,4,12),(0x41e2c6,4,50),(876,5,5),(1519,5,6),(2994,5,7),(1809,5,8),(2021,5,9),(3416,5,10),(1391,5,11),(1451,5,12),(800,6,6),(3191,6,7),(1035,6,8),(1405,6,9),(2981,6,10),(1312,6,11),(3057,6,12),(750,7,7),(2595,7,8),(2867,7,9),(1418,7,10),(3256,7,11),(2373,7,12),(873,8,8),(2418,8,9),(2436,8,10),(1657,8,11),(2126,8,12),(704,9,9),(3538,9,10),(1109,9,11),(2097,9,12),(1035,10,10),(3458,10,11),(1945,10,12),(0x4914e,10,56),(875,11,11),(3259,11,12),(2127,12,12),(0x5d2ee7,12,35),(80797,13,18),(0x85535,13,36),(0xabee8,13,46),(0x1e359,13,48),(0x696e6,13,56),(17880,14,56),(69849,15,18),(0x232bf,15,50),(19522,16,56),(0x5e67c,18,35),(0x22612,18,51),(0x1aa24,18,53),(0x188aa,19,24),(0xb5ece,22,56),(0x4600b,24,36),(67774,24,50),(0x3649b,24,57),(0x4b9c9,27,56),(0x7c1da,29,47),(0x498c5,29,56),(0x34c63,30,56),(15190,31,56),(0x54b52,32,36),(87431,32,50),(0x5aa72,33,50),(0x26c7b,34,47),(0x1045cf,35,36),(0x3c3c98,35,46),(0x2ff79e,35,48),(0x822fe,35,52),(0x65999,36,44),(0xd3a0c,36,49),(0x19fc6,36,51),(0x40df7,36,53),(24431,36,54),(0x186ec,43,47),(57165,45,56),(0x62648,46,53),(0x7b6f7,47,50),(0x7a183,47,54),(0x603b0,47,55),(0x431b0,47,57),(0x17f514,48,50),(0x1100ab,48,57),(75737,50,51),(0x6aa6f,50,53),(0x1a7cb9,50,54),(63187,54,55),(0x62049,54,56),(51418,54,57),(0x309c4,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(365,![6,-3,-7,0,-9,-37,-11,13,5,6,30,7,40]),(687,![10,-29,0,1,-29,-5,-17,22,-2,18,13,9,-40]),(359,![11,40,20,4,38,-36,-8,20,-6,2,-33,31,14]),(44,![23,-10,20,-6,-28,-13,-25,4,-28,-11,40,23,38]),(768,![23,-27,-40,6,19,-33,8,5,30,-8,18,12,2]),(174,![11,0,16,4,-14,-5,14,7,-29,-24,13,-3,40]),(54523,![1,4,2,1,3,0,-1,0,-1,-1,-3,1,0]),(657,![21,16,18,-22,-17,-13,-37,40,6,-23,14,-17,-28]),(104,![24,-12,-18,0,26,-40,-12,-1,10,1,23,30,12]),(394,![32,18,32,17,-8,-21,-25,18,-33,-36,40,-28,36]),(612,![3,15,11,40,35,-15,-8,-11,-22,25,-20,33,14]),(60510,![2,1,0,3,-1,-1,0,2,-3,-2,2,1,4]),(262,![1,-34,-4,1,-40,23,3,5,-10,-6,26,-20,-22]),(505,![18,20,19,-18,-14,-37,-33,40,-10,15,13,3,-29]),(1540,![24,-14,-40,-1,15,-32,22,-8,7,12,24,3,-10])]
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
theorem conclusion : AffineWireTree.Solves t17225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17225

namespace W113Vega13.C00.N17229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x374a4ab8053dbd977a84,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x10a94ddc8aa99b3f738e,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x20ce84c55bf2ad132852,0x110101001210,[.raw 2 0x35ddf77 14 0x13802013c013901370135012e0a]⟩,⟨2,0x832a5db5dd7bbbe9cde,0x120100111100,[.raw 2 0x37df55f 15 0x1390136013501330222020b012b02]⟩,⟨2,0x7dbc59cfef502c43328,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x2c9590ea194cbdb9ffa,0x120101001110,[.raw 2 0x37ddf57 12 0x13802013c01370135022208]⟩,⟨2,0xa0a24503132da1807d4,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b0201390136013501330222020b]⟩,⟨2,0x146f5f10e24a96ca53a4,0x211011000011,[.raw 2 0x3d75ff5 10 0x13a0136012b06013902]⟩,⟨2,0x10c7c62addbc5ed54358,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xaf12862477d54e5e112,0x1110010000112,[.raw 2 0x15f7fd7 12 0x13c020134012f012e020308]⟩,⟨2,0xa4cdb95216eaa75384a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013402]⟩,⟨2,0x3f7d7c3487adf767978,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020131020304]⟩,⟨2,0x6958567a0ee5c4b75ae,0x1021010110001,[.raw 2 0x1f775fd 12 0x13c01370135022208013802]⟩,⟨2,0x9b0ebeec41b397239fe,0x1200110101100,[.raw 2 0x1fd775f 6 0x13202013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17229.length) := [(0x1307ac72a150efd77340e,1,44),(0x91ca27485ad1d5f6ec30,3,15),(0x139a8ce245a3bb202ac,3,38),(0x126ce1fb5022e8fa2bd2,3,40),(0xd79358ed07b325d8418,13,18),(0x71d648dffa2ab7660380,13,46),(0x16bb428072ba971919e2,13,56),(0x3f65480c2906f8e1f34,13,60),(0x63de7005d7108c63d90,14,56),(0x6ee4eb259007cf7b19e,14,60),(0xd3b9c65444774ae4440,15,43),(0x2b78413d4976574f6e5e,15,46),(0x3d7b6f35fba1da21ce58,15,50),(0x55fc2db22505baeedce,16,47),(0x181860cc808bc2c14d24,18,35),(0x41a79b740f02e9f3e06e,18,59),(0xb02e2ed18c23d99ca46,18,60),(0x1db0e7867595261dc712,19,60),(0x1953eb2d5d62dd7f265a,20,43),(0x1d50902e891f74338300,20,46),(0x21b816c23c3d3b786682,20,47),(0x55c11974b719a8d8cd8,24,29),(0x1399ad2e099607f92fc0,24,34),(0x1663a8e28a4fc8c762,24,40),(0x4b3622a5b31ead73b36,24,46),(0x17d2b3a28a556d0191a8,24,54),(0x51b798e4e44c1d6d3c72,24,58),(0x166f344fa054383a57a4,25,25),(0x275212a840b4815b66c,25,36),(0x484407e6a7a6a9e772ec,25,56),(0x2076ecd9ccdee6880258,26,35),(0x6f5703dee28d34d0190,26,58),(0xbf5654924a8610f1f30,26,60),(0x8647aa540e5ed2407a2,27,54),(0x3d19da356f59a51e562,28,54),(0x457c2ec14d6e8ef3bb36,29,44),(0x72dc5fdd4ebf335eedae,29,47),(0x384b81d4625bf8170b66,29,50),(0x827f23011ef459b28c56,29,53),(0x3a22ecb7cd0481398240,29,58),(0x1d4263e19ea882aba5cc,30,36),(0x62c914e512c08b4e3ca,31,43),(0x41383977286ef2377734,31,54),(0x41d21d8de5d3933f85c0,32,36),(0x203eba893713a2743d3c,32,50),(0x193d0b30c2c26084ead02,35,46),(0xc6dc9579f79e2cac9de,36,38),(0x1b7863a07618ad71c4,36,40),(0x20a9bdc2a653ed64cc95c,36,47),(0x937aca3bd37545138efc,36,55),(0x96e484d5748fd64fbae,38,43),(0x33815dda65f34336572,38,46),(0x4d2fdfec6db75e52deb,38,54),(0xe9135023230a570e98,39,46),(0x879ba5827223a4285de,39,47),(0x559630836f217ff9245,39,48),(0xe779d5f6c1686c3fb0,39,55),(0xc62834e4a3062f9a7e6,39,56),(0x23f9f0d3cd45bb0026b,39,60),(0x9b141131ab2ce39390,40,54),(0x30b72b5d37b503f2f36,42,54),(0x2539259a33d661eac5b1,43,43),(0x1ebfd9a8cb8792c435c4,43,48),(0x5e907b6027ca6d9b98b0,44,56),(0xa42a560c0b16a8d78c,45,56),(0x2acb61cdffb1ba979c35,46,49),(0x83773d6a340f8976b4b,46,51),(0x5d8a064a409980b38011,48,58),(0x41841fd09358a6a2502e,49,55),(0x73394752f2addccce21e,50,51),(0xf946e76ef47d5c1dec7c,50,53),(0xa5083f3701789f3606ef,50,55),(0x5fff85a22ea63da07bb8,54,54),(0x735cfdde98aae7d8b4c7,55,55),(0x148640451a87a855644dc,56,59),(0xe0ea3791d998eb00b8b3,57,57),(0x54d7111d659f75f857f8,57,58),(0x74b5bc081555c2995068,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17229

namespace W113Vega13.C00.N17230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x570d040884,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013c01320130020108]⟩,⟨2,0x1ab32d3356c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4ffef55a3a,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x32abdf2c04,0x120100111100,[.raw 2 0x37df55f 15 0x1390136013501330222020b012b02]⟩,⟨2,0x35afb628b6,0x100102111100,[.raw 2 0x37df55f 10 0x13c0139012d06012b02]⟩,⟨2,0x245c611808,0x1001210101110,[.raw 2 0x1f77757 12 0x13c01320130020108012f02]⟩,⟨2,0x25a03f60a0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x5c554a4634,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b0201390136013501330222020b]⟩,⟨2,0xabcff4dc88,0x1002110101100,[.raw 2 0x1fd775f 10 0x13c0132013006013b02]⟩,⟨2,0x2c0c9aaacc,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13c0139013006013a0136012b06]⟩,⟨2,0x2cb632b2e4,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xf4106dc3e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,0x436ce2dc18,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13b01320130022408013c02]⟩,⟨2,0x4a1c8556a8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013c02]⟩,⟨2,0x58298f1568,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x5ab7095416,0x210100101100,[.raw 2 0x3ddf75f 8 0x13602013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17230.length) := [(0x1684dfe6d294,0,35),(0x3972708b06c,2,35),(0x4c113ac505c,3,3),(0x4054a493c68,3,13),(0x4b2f1aadf4,3,16),(0x934bb4da78,3,26),(0x14641016bba0,3,35),(0x82818068c70,3,45),(0x8b7b35ea1d2,3,53),(0x1318413d3fee,3,57),(0x37b67a7d088,15,36),(0x25441224c90,15,46),(0x15543274a54,15,56),(0x9ab8e3bb62,16,46),(0xd8018eda76,16,47),(0x80b9cc7fec,16,56),(0x12c0ee536b2,17,56),(0x1a157b31b64,22,56),(0xc1a5830948,24,36),(0x3f2ac7d30,24,54),(0xe6d3b37440,24,58),(0x2d605962a48,25,57),(0x57085424b4,26,35),(0x46cd8c820,26,36),(0x2b1b1da59c,26,50),(0x7fb65b74c2,26,56),(0x1e3d21f24fa,29,47),(0x62244ca438,29,56),(0xe5c7984812,29,58),(0x4a75f89dce8,31,36),(0x7c44ad1ff4,32,36),(0x2540854cd2,32,56),(0x3bc1a9aeaa,33,50),(0x1c73b8ac89e,34,60),(0x6de2cf43646,35,43),(0xb1be6f1750e,35,46),(0x17d59ab820e,35,48),(0x7efd95cbb76,35,50),(0x1a8ddd59468,35,52),(0xac0c15dbe2,35,53),(0x1ba31dbbe3c,36,36),(0x12fec9261c6,36,50),(0x21e0cd74354,36,53),(0x6b806d953e0,36,57),(0x7f4a1d5672,36,58),(0xb5fd183237c,36,60),(0x165d8cb352,38,56),(0x209d909c91,42,56),(0x8667a657be,43,43),(0x27c8a3ee5cd,43,45),(0x179a5ab453,43,47),(0x34647175729,43,48),(0x2a782235fe7,43,53),(0x1777d0303f9,45,46),(0x490da070660,46,51),(0x32583035218,46,53),(0x3fe802f9135,47,47),(0x408760520c1,47,54),(0xdc6195feacd,48,50),(0x2089a52243,48,54),(0xbb19bf141b,49,60),(0x659dc3acf64,50,51),(0x7f3c2b627e1,50,53),(0x69c0956f9b8,50,54),(0xafdca8c9e9d,50,57),(0x2e258a667fa,51,56),(0x311c2132ba9,54,54),(0x6541c8117,54,55),(0x684b860d8b,54,56),(0x7a3743ba73f,54,60),(0xa9de201993,55,55),(0xa814e6967a,56,59),(0x2b1d2403405,57,57),(0x57f7eb2b47c,57,58),(0x1d4d5c89c67,58,58),(0x450323730c6,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17230

namespace W113Vega13.C00.N17231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x4eacdbcd20cb039c9aa,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x4e2021e57cd9b9bfec,0x110201010001,[.raw 2 0x35fddfd 29 0x12f02233b0a3a0a390f3414300f2e01270a22081d0418280332013219]⟩,⟨2,0xa3ddb79bcbe22741d22,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x8a05b879ced6e1416ec,0x110102001110,[.raw 2 0x35dff57 27 0x138020a3b053a0537053505300a2f1423041902180212020e1417]⟩,⟨2,0xdebbf37190617591e2a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x49192724a3c2be38bd4,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13b02053a0535052e0220021d0210040d0f0f]⟩,⟨2,0x17d7519b5e600b04bc4,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1737479a0e7d8a7c9d0,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x364d2e7bc521abaa498,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7b4c19c4b6bae30daf6,0x120100101100,[.raw 2 0x37df75f 8 0x13602012b020404]⟩,⟨2,0x71420abca2c931b767a,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x929d33f83b2c8c3aaae,0x110102010001,[.raw 2 0x35dfdfd 16 0x12f02013b013a01380134013002230c]⟩,⟨2,0x1959977b33eaf8f74b4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b020404013a0136012b06]⟩,⟨2,0x2ae094020f2c5f8b832,0x1001210100110,[.raw 2 0x1f777d7 14 0x13b01310130020108012f020304]⟩,⟨2,0x12ee9fe00b6d7e6acc8,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1266acd2d26d37d031a,0x11011200011,[.raw 2 0x3d75ff5 19 0xf360535052e0a2b021e021d06190f0f013902]⟩,⟨2,0x6594d5f539f50f1b4c,0x11211000011,[.raw 2 0x3d75ff5 17 0xf3b0535052e0a2b021e081d0f0d013902]⟩,⟨2,0x771c93c2d63f26a6e58,0x1001010110201,[.raw 2 0x1f775fd 23 0x13b013a0239013701350230012f012e02230213013802]⟩,⟨2,0x296ad5bce79ccdb33fc,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x10af48bdb38c53a329a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x4312f8bf1ca74ce2da,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a01360130022408013402]⟩,⟨2,0x7ec04c5d11e633e7cc,0x110210001111,[.raw 2 0x35f7f55 14 0x13a01360130022402030a013702]⟩,⟨2,0x30daafab8765ec00a6c,0x1001012110001,[.raw 2 0x1f775fd 27 0xa3b053a0537053505300a2f1423041902180212020e1417013802]⟩,⟨2,0x20fe816ba6c4e795b9e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x3c229ce6be726d96bbe,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x1a7f1394ef142eed8a,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,0x138139fa9172aa7fe04,0x110200101100,[.raw 2 0x35ff75f 21 0x136020a3b053a052b0221041d021902180a0c0a11]⟩,⟨2,0x75a0f836040e7d23ebc,0x111021000011,[.raw 2 0x357dff5 12 0x13a0136012b06013b020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17231.length) := [(0x6a4794a9a598faf5824,1,17),(0x61186b723982446a78a,3,38),(0x19702be5722afe57dd0,3,40),(0x138e90c9c438eb316b14,13,14),(0xb7c0a986c0d03b964f0,13,18),(0x2a819e01c73bb387b4c,14,26),(0xb039ac8bd48e59dc4e,14,56),(0xe4e8b720035f2ff8cc8,15,59),(0x12ce17c4bcb6500bc18,16,17),(0x5cfc85312eb753db4d6,16,53),(0x121c81738088846ff80a,16,57),(0xb5545f35de7c2c4ac8,17,19),(0x11424c88808a7e9bada0,17,34),(0x165582180cb625d90db2,17,57),(0x1152dd61696c9a997bf0,17,58),(0xa6285a7bcf513c4274,18,24),(0x885de55167cd9ff47ee,18,53),(0x9e8175caeb690a2221c,18,57),(0x4fe17f60a91444c2c94,19,24),(0xd9066383a2aa57aee3c,19,44),(0x12fa128fecfc91642d1c,19,53),(0x2914680b431391a8f6e,19,55),(0x917c4b6b81a18dc8fc6,20,46),(0x2c1055a71ec55b4efca,21,46),(0x5c49da6f5f6cc5f916,21,48),(0x7653cfc6dda1221e666,21,59),(0x7b185c5aa3a1df373b0,22,48),(0x18a0b688a48e106d4b0,24,25),(0x13156f6574b851881c8,24,35),(0x6d38c6fbf7fdf52a8cc,25,25),(0x57bd18bf30c9056a94,25,26),(0x9df17cc28e9824c3716,25,46),(0xc5de5c1f62a8fd1ec68,26,26),(0x42fb629b2337a077d44,26,35),(0xc5ed3c147c12c867222,26,57),(0x4792e79bfb81014ddc4,26,58),(0x62b712dde0295f337b6,28,54),(0x40fe5a38494ca131db0,29,32),(0x1a068ad5f04bc967d1e,29,44),(0x2674809d76ae0b4f999c,29,49),(0x686df1162bf3087b5b6,29,53),(0xd14e86a53d90ddd30fc,31,48),(0x35bd05de72272a5f6a,31,54),(0x65a9d63e1b6422c1a46,32,46),(0x377825387deacd66632,32,59),(0x1b765a33f10dc66c073e,33,54),(0x20aa21cc179fd3fb0390,33,56),(0x4701a890fe55529ab1a,35,39),(0x4e59e8cfe1248198934,35,42),(0x36d9501e2fb89e5ee33,38,46),(0x20c88179625d1d7387,38,54),(0x2c92e9f3cae5a85b3af,38,56),(0x86ec33bb14d9bce58d2,38,59),(0x2ad59bdd57750c864e,39,48),(0x3007cfe36cdc17261f9,39,56),(0x4a02c8282499ccbf56,40,48),(0x1f113b715f3e3ef1c26,40,53),(0x1d5cdf9799938788eff,40,54),(0x99098fc5a2fa589e97,41,46),(0x383400cf6b16b8f2ec4,41,59),(0x1d6edc841303b925032,42,48),(0xa95e23f01d4f6f61e0,42,54),(0x207b066f4a1255bcc59,42,56),(0x30120a9df665b14b5bcf,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17231

namespace W113Vega13.C00.N17234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x107cd0f63330e870ca,0x110201010001,[.raw 2 0x35fddfd 17 0x12f02013c023401320130012e0201020d]⟩,⟨2,0x4cbe0d19a1f242cff4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x305d8651aad8c8492e,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013b0137012e06]⟩,⟨2,0x310d7805e876e10602,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x7437522305026d3a98,0x120100111100,[.raw 2 0x37df55f 15 0x1390136013501330222020b012b02]⟩,⟨2,0x2268b02c3a68eecb4a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0x452284ef59c9114586,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013c01340130022308]⟩,⟨2,0x639c07105cffdf7da0,0x110210001110,[.raw 2 0x35f7f57 27 0x13c02143a32371e301e2f192e052c0a2406210a19061712125a17]⟩,⟨2,0x4aa8f4ecd779de7268,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,0x3cd9cead9dd586e13e,0x1001210101110,[.raw 2 0x1f77757 17 0x13c023401320130012e0201020d012f02]⟩,⟨2,0x45ef55366210ad9d46,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x62bbf63683cf634648,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x6fa6c5471f9517682,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x88d88a9f6bfbcff4c,0x11211000011,[.raw 2 0x3d75ff5 14 0x13c0134012f012e012b0a013902]⟩,⟨2,0x4a4b6a2a64c81649fc,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x38150d8564bc2124dc,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0xf9cea52b5bcd8e7e2,0x120110001110,[.raw 2 0x37d7f57 12 0x13c0201340130012f022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17234.length) := [(0xa89a4ff7f6a2710bdc,3,32),(0x5796c674efa6c50732,3,38),(0x16378c1deecb7b6b224,13,46),(0xf34e98ac265d4073b4,13,56),(0x13d0461a2ded9c9578,13,57),(0x266e2ae2028b1bf0aa6,13,59),(0x1f2e4992b98e46b89fe,14,56),(0x2641e7e117f9b29de,15,46),(0x2e1fd1e46e409e2192,17,54),(0x15942e91fb17c9424a,17,56),(0x14b47f6f2d5bed1aee,18,49),(0x1222b6e82a0355c26e,18,53),(0x3662db9939e7c698ee,18,57),(0x2a608b2632608ef67e,23,58),(0x119f00ed1aa4535e558,24,25),(0x1c2b5be9b1f7199d450,24,35),(0xb864196e8f68fdc9e6,24,43),(0x7cccbc66466faf4976,24,54),(0x3a4582eafe574c0d630,24,60),(0x13bcc27d5612a22394,25,33),(0x544351bd1c9a9177a8,25,36),(0x12d464894f05a1c42e6,25,45),(0x8c091ad6f3889cd058,25,46),(0x129a45bf26b271b08aa,25,51),(0x119433e82ee98055154,25,53),(0xdacd224ffcaf28e846,25,56),(0xdc6d698fe448611320,26,35),(0x1466b5909bd8407e840,26,50),(0x1c7707f6fcdfa0ac6b6,29,49),(0x677655df1121eca3c,29,56),(0x7aa56f243d2a07fb0,29,57),(0xff5d8478fc5b3a7106,30,58),(0x3b7d2683e66fb9f7a7c,31,35),(0x1170da4d1a6c04c344,31,53),(0x33e7ec9d032648f912,31,58),(0xf2df1f00567fb09ba,31,60),(0xc9ae8e0a3937ee81ea,33,47),(0x252ec34264d786a05fc,33,60),(0x7c6b484c6bfcaef873a,35,46),(0x15912a5132c6f240de,35,50),(0x6570464072c08351fa,36,47),(0x168a0f8d5b8814b72f2,36,51),(0x1b55bb0130063b3946,38,46),(0x23b2df8900575ecc41,38,56),(0x11cdc0dfa471d89b7d,39,48),(0xcb6e6c8a3c415c8fa,39,56),(0x8b900e5f4208af4e6,39,58),(0x178409478b14c5382b,40,53),(0x1275eec632bd8a12b8,40,58),(0xcd57600c72815b374,41,56),(0x249052797bc3bfc5371,43,48),(0x40e6d105f42cae8e12,44,56),(0xfd6ea224b06afc492,44,60),(0xf1cae9978f49da2313,45,46),(0x2bccb5f4a58c224291d,45,58),(0x49dc78034493493b43a,45,60),(0x1a4b6d60744c12a0f77,46,48),(0x2763b6de605c7fdb5cc,46,51),(0x406ef82b642b637376,46,58),(0x152806e3543be44a82b,46,60),(0x19bce4545ec6459939e,47,47),(0x18caa1a988eccf3ca9b,47,53),(0x2262c7037ec9ad9e378,47,60),(0x33a495389011db77b87,48,50),(0x365dfa1b210c9377302,49,57),(0x99351b5abc10994687,50,51),(0x1b99d8a5454e44bc317,50,53),(0x77b85c4233e522fe92,50,58),(0xda63b52f93eba6c2e4,53,54),(0x5b00aaa42ef5d1f712,53,58),(0x241c215af56c0530da4,54,54),(0x8ce0d67922a3b26d2,55,56),(0x4c6c562ecf2941c89b1,57,57),(0x3323188536820a5cc4,58,58),(0x3ea74f94cb482ac2643,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17234

namespace W113Vega13.C00.N17235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x33cdbf0c92752400,0x120100111100,[.raw 2 0x37df55f 15 0x1390136013501330222020b012b02]⟩,⟨2,0x2c8eaeebcce4cb94,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x6d7f2f4963450b8,0x1100100111200,[.raw 2 0x17df57f 17 0x13902013801350130012e012c012b020d]⟩,⟨2,0x69240c56fa387f84,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x35078c7a0792506c,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f020304013b0137012e06]⟩,⟨2,0x52eddedff6319828,0x110102001110,[.raw 2 0x35dff57 29 0x1380201963c32354b321930322f192e4b2d0328022650191e1802c517]⟩,⟨2,0x3248c818f5f7a540,0x110101001210,[.raw 2 0x35ddf77 23 0x138020a3c0a3b05300a2f0a2e052c0a230818020d1413]⟩,⟨2,0x44c002bef62d5b10,0x110110201100,[.raw 2 0x35d7f5f 10 0x136020704013c020104]⟩,⟨2,0xe20c2ceb9e0920c,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0xd7248aef4598898,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x49a4b00cec9b454,0x120100101100,[.raw 2 0x37df75f 25 0x136020a3a0a350a330f2b0a24021d041a04190218080d2315]⟩,⟨2,0x24ae7a3d8b5770e0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xe2132cf47298568,0x11011000211,[.raw 2 0x3d75ff5 17 0x13801350130012e012c012b020d013902]⟩,⟨2,0x2cb844754661944,0x1001010110201,[.raw 2 0x1f775fd 23 0xa3c0a3b05300a2f0a2e052c0a230818020d1413013802]⟩,⟨2,0x72808f6308d0c4,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,0x5c4755696fce584,0x1001012110001,[.raw 2 0x1f775fd 29 0x1963c32354b321930322f192e4b2d0328022650191e1802c517013802]⟩,⟨2,0x23f7803cc526562c,0x1021011010011,[.raw 2 0x1f75df5 25 0xa3a0a350a330f2b0a24021d041a04190218080d2315013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17235.length) := [(0x2040a9397d12e8c38,1,44),(0x3adf2a3dccd0c87c,1,60),(0x488798b150a61548,3,13),(0x86da00f77d0ba280,3,32),(0x2d411773d15e2bc4,3,38),(0x3056600ceb8a15d88,3,53),(0x3272fce2ece618ae4,3,57),(0x5e2d1efc32fa0fb8,11,24),(0x27fe9de4e9693058,13,24),(0x244e10860fa88608,13,29),(0xdfea5850348ff528,13,46),(0x121af8a652a6d9368,13,50),(0x6d9455cd8b10bc00,13,56),(0x8021350bba9b8ae8,14,29),(0x59646acafcd58e06,14,56),(0x4b0e31982069c254,16,47),(0x95d00dffe20f4ba4,16,60),(0x1fb69d0511c5572c,19,56),(0x9e3e803b9fd4728,20,47),(0x297683bcdb761d88,20,53),(0x22d3305399842a48,22,56),(0xa2a2ca1184175188,24,34),(0x930a1965a116e2f8,24,47),(0x7e436bd2d73d47f8,24,50),(0xc8c23db5d4a5b768,24,54),(0x90c282e929151ca4,24,59),(0x9a96ba53d4d664ec,25,55),(0x1dc721513f0d1998,25,58),(0x1019ade0b119c8910,29,47),(0xf035e587cdd35958,29,49),(0x247fbcf1ab858595c,29,53),(0xaf37eb2382ff7bc0,29,56),(0x2f5392197a9662f04,29,57),(0x11fd1394e99fac4,30,58),(0x247b82043027c902c,31,54),(0x10c37030f51f5116,33,56),(0x366d32c333e62872c,35,46),(0x11e3c91faf69852ae,35,56),(0x13408d04c147f5a1c,36,44),(0x328c066f890af6140,36,47),(0x16b033dc5465198a8,36,49),(0x15806e6f2104efa68,36,53),(0x5eebd8148fb876c8,36,55),(0xc86eecdec7c4782,38,50),(0x421e62eb4a6f600,39,47),(0x1ddc846b096fc17c,39,48),(0xa491e119323e44a,39,54),(0xf382d94dc737545,39,56),(0x1cc2d48ac9d73e0,39,58),(0xd689d4d1c2c009e,40,54),(0x1c6e1ac4a5f5da73c,43,43),(0x679f19a99b2e17be,43,45),(0x291d95104f74ce464,43,47),(0xfa7c5de8909388fe,43,51),(0x145a09ff7fed156be,43,53),(0xaa20c0b9563712de,43,58),(0x5f320b470c11485c,45,46),(0x57eb5563d34278ac,46,46),(0xea8641ebd4136eec,46,48),(0x1579bd9ce8a9bbe1a,46,51),(0x30ab12b4b4400c8e,46,53),(0x2eeb2bc911d40c2c,48,50),(0x1297d428acaaf71b8,49,58),(0x320967b602bc8c862,50,51),(0x29ad0b1542ecd0220,50,53),(0x168337610c111cdc8,50,54),(0x11c594426b4bcedce,50,57),(0xd70aedb3d014740a,50,60),(0x1c7a4541f57e4f105,51,56),(0x161be9dec6565ff2,53,53),(0x1263af1bd2a265922,54,54),(0x19b180756416ba910,54,58),(0xcf7025d2385bc852,57,57),(0x2aa201cce91628e02,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17235

namespace W113Vega13.C00.N17237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1ffe68d109807422d8,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013b01320130020302010a]⟩,⟨2,0x5731208b612750e8d4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x601d19866d10efb4a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xeada710027477e44e,0x120100111100,[.raw 2 0x37df55f 15 0x1390136013501330222020b012b02]⟩,⟨2,0x4578135f75a6d5d444,0x110101000210,[.raw 2 0x35ddff7 25 0x13c02053a1e39193505320a300f2e021a04190212020e1e15]⟩,⟨2,0x12f3008860353681b8,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x477f1ea7805b74554,0x1100100111200,[.raw 2 0x17df57f 23 0x139020f3c053a0f350f2e052b022102190218040e1913]⟩,⟨2,0x1976629001f1cb13d6,0x120101000110,[.raw 2 0x37ddfd7 10 0x13c0201350222020c06]⟩,⟨2,0x2049cea769b1f6b710,0x1001210101110,[.raw 2 0x1f77757 14 0x13b01320130020302010a012f02]⟩,⟨2,0x24190402873f71d22,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3314f612f6967c5a44,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x654b147d62609a814,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x240792ea450ec5711c,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b0201390136013501330222020b]⟩,⟨2,0x8eded1093546b40ac,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,0x7e1e20bd9deb311d4,0x1001010111201,[.raw 2 0x1f7757d 25 0x53a1e39193505320a300f2e021a04190212020e1e15013c02]⟩,⟨2,0x949c5a5c7771ea9d4,0x1021010111001,[.raw 2 0x1f7757d 10 0x1350222020c06013c02]⟩,⟨2,0x43d3639a749dccece,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b04013b020304]⟩,⟨2,0x7eb4d9e04da0699ca,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013b020304]⟩,⟨2,0x3f45d93e89ff444f0,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013b02]⟩,⟨2,0x7556d659bf57026d2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xca5f2772a7288cf16,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13b0201300224020b020308]⟩,⟨2,0x180296de8510f5be9a,0x1100210101100,[.raw 2 0x17f775f 25 0x132020a3b053a05350530052b0a240221061d021a0a011415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17237.length) := [(0x52b45c136b026326d8,1,17),(0x13acf255cf3d9e8e914,3,13),(0xece41170cbd71051c,3,30),(0x37a56d61a1b1ea0f688,3,32),(0xe1d4fe2e287a0295a,3,38),(0x359b03f014900f1618,13,18),(0x253cb0eb7ed4742484,13,24),(0x130002ae53bd430e1c,13,26),(0xbc7e8b1a2dcc728e24,13,46),(0x63d901babf4090eb6c,13,48),(0xb4ef1867d4af44aa18,13,50),(0xf2887b8ec3cde66542,13,56),(0x31a652fe277e30c524,14,29),(0x54d45ebfd471e11c74,15,46),(0x614f601c5fe40c3494,15,50),(0x388d08145c52cde3f4,16,53),(0x7bea53c4f0e99841cc,17,34),(0x8aadd59c17db4f0770,24,34),(0x192b7c996b42e12884,24,35),(0xb2ff4c12e191a84bfa,24,50),(0x1ab84cdd1b71a071b8,25,26),(0x5ee5c568a7c641d2b0,25,56),(0x1aaf76c96721fc70f4,26,26),(0x16e1eee5a9de9c325e,26,50),(0x717032f129690e01f8,27,54),(0x4162ffd2120e32dd86,29,44),(0x3e06f0144836fe3ac2,29,45),(0x9d47f48caabb390ea,29,47),(0x51256826c9e5afc6ca,29,49),(0x1464509e4556d1dedb2,29,53),(0xdcea4d70eddbb54ed4,29,57),(0x4c49ca6a622bc03bb0,31,54),(0x944478a7b4d9410a28,32,36),(0x606347fdbe6cecab74,32,46),(0x1ef555810cf473b4e6,32,56),(0xaaa722cb3cba0c1e44,33,50),(0x13ee81e46668452811e,35,46),(0x9dfb45021a99a7e7f4,35,48),(0x6260753bc7233178c,35,56),(0x1b80e2298f92e4e9c42,36,44),(0xe3e82e80d9f68790aa,36,47),(0xf781ea280ef11567ec,36,53),(0x3663f527c7a1fa6e7,38,43),(0xec7ed3afb17f493c0,38,50),(0x8cd623312f1a9af7e,39,43),(0x1c71387a399be3203,39,59),(0xc8566d9e5d024387f,39,60),(0x8d35f2eda6d868be1,40,58),(0x3f0087ec5835f90a3,40,59),(0xd7262f492d6b1f992e,43,43),(0xea906bcb444bb86d60,43,53),(0xd78d5d7b8da04929b7,43,58),(0x39fbdab1e012451046,45,46),(0x8bd17f9633c7cdd728,45,58),(0x2dbabc229baaa9ffd,46,46),(0x7371cdfc13b18b2968,46,48),(0x8e894615b86d2b2773,46,53),(0x499f3aeb08fab5b825,46,54),(0x1bd6ad2cc9370ef2497,47,47),(0xc692b5fa53c8e4c390,47,54),(0x8bbedb908540eb3b61,48,50),(0xc526ff471e584329b7,50,53),(0x287a79904352fda56a,50,58),(0x152567ed15f9877541,53,54),(0xeed6f25173a1992716,54,54),(0xfa11dbc8c4c22a55cf,54,58),(0x1c1c8a828f09ace4b3,57,57),(0x31c0874669b8f7f82d,58,59),(0x1973fcba013ed8d4ee8,59,59),(0x11cfcf514a560801392,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17237

namespace W113Vega13.C00.N17238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x12db988a1682d7d9934,0x120100111100,[.raw 2 0x37df55f 10 0x13c0136013306012b02]⟩,⟨2,0xed27ff05deaf57d770,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x2357da41d1f6e602a70,0x110201010001,[.raw 2 0x35fddfd 16 0x12f02013c013b01380132013002010c]⟩,⟨2,0x298e6e11aa2732ddd86,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0138012e020c08]⟩,⟨2,0x14b2da8477af06bf762,0x110102001110,[.raw 2 0x35dff57 23 0x138020a3c053b053a05350532052f052c0619040e1413]⟩,⟨2,0xf5356153093c2344c4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013c02]⟩,⟨2,0xf55cb79424fb9baa7c,0x110101001210,[.raw 2 0x35ddf77 10 0x13802013c0130012c06]⟩,⟨2,0x69072b6696802bced4,0x110101000112,[.raw 2 0x35ddfd7 12 0x138012f012e020c08013c02]⟩,⟨2,0x1d6fda9196add22386e,0x1001210101100,[.raw 2 0x1f7775f 16 0x13c013b0138013201300a012f020104]⟩,⟨2,0xe1edde6915102b032,0x1001210101110,[.raw 2 0x1f77757 16 0x13c013b01380132013002010c012f02]⟩,⟨2,0x65c2aad1cf4bb59192,0x1001010112001,[.raw 2 0x1f775fd 6 0x13c02013802]⟩,⟨2,0x15d2808e305af9773b4,0x1001012110001,[.raw 2 0x1f775fd 23 0xa3c053b053a05350532052f052c0619040e1413013802]⟩,⟨2,0x11d02fa7ebcd84dbf44,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x1274a8378998dda06ac,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0xd537db8aeeeadc9268,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013c0136013306]⟩,⟨2,0x9b7f6ccf4a7614264,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x7c161340a1a52ef4a2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x10442055f3576394ec,0x1112010000111,[.raw 2 0x15f7fd5 12 0x130020b04013c013b013806]⟩,⟨2,0x5cc30b0213b7ec07f4,0x1110010201111,[.raw 2 0x15f7f55 14 0x13c0138012d0222020c0a013b02]⟩,⟨2,0x8485962b5635bc221e,0x2101111000,[.raw 2 0x3fdd57f 12 0x13c013b0138060130020b04]⟩,⟨2,0x1a814607995c8ea846c,0x120100101100,[.raw 2 0x37df75f 25 0x136020a3a0a350a330f2b0a24021d041a04190218080d2315]⟩,⟨2,0x7d7bb15e5a677a92b0,0x1100210101100,[.raw 2 0x17f775f 25 0x132020a3b053a05350530052b0a240221061d021a0a011415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17238.length) := [(0x1df6c7b9abe3a4aff1c6,1,44),(0x1194e4c5ee621bbdbda4,3,32),(0x3b2172a9c5b81a57740,11,24),(0x14bdf9146433a7d127c,13,18),(0x6268ae08ed4d3f2d996,13,46),(0x327f3a89707c66626d8,13,48),(0x5dfbb5af89264a0f920,13,50),(0xdee312420e8ecc9ed2e,13,56),(0x302dd8ca5517a8ff4ac,14,29),(0x3582aec3b4a596f6a2,14,48),(0x722917bb06cb1a53ac,14,50),(0x59121343f4a67889618,15,46),(0x6be458cd44c17f249e,15,50),(0x637754ce3bdad7be604,15,60),(0xdc2fb254f51c5d8d54,16,57),(0x49cf6dd3e74c341d7aa,16,59),(0x1856eb38ac39f63b12c,17,34),(0xb1d38cd95609136960,18,47),(0x11e6b8c1cf5a4d9dad2,18,53),(0x4cb20fe00008f81023a,24,50),(0x25446d7ab098280052e,24,54),(0x2644473797354130790,26,35),(0x958d0fb096c0d5b800,26,46),(0x16fe160a5128b0d598,26,57),(0x58e6781b2eca325ed14,29,44),(0xb420ade203e878fcfc,29,47),(0xb1e28bfe750dcc7f6a2,29,53),(0x2e70ac0874301797cca,29,54),(0xa31e4f675087f15cf7a,29,57),(0x18c33e115409e2af0a8,30,56),(0x1adafa467fd4ad23d74,30,58),(0x19c4df32109aeea7de4,31,47),(0x80d4e849b5cb5059f98,31,54),(0x7d75de15b19aaca0e94,32,36),(0x418cc17a812d77195f2,32,46),(0x5c7ab8bd49610e004d2,32,56),(0x45d7612d3e3cd2c5f32,33,50),(0x36ba0c117cbd8160f6c,35,46),(0x595e80670a078048446,35,58),(0x6a17061263407203af2,36,44),(0xaab61a4be5c312d5a70,36,47),(0x7eec2d9764b4b331bd,38,43),(0x176a88d79b9b801699c,38,50),(0x2ad446210d1690d583,38,60),(0xadd1db00250c465be5,39,48),(0x20648ec338c70cc8d1,39,54),(0x57e62c717fa4e70252,39,59),(0x27f4072063843c0b4c,40,58),(0x2ac7a7c66b56086f48,40,60),(0x9c286693fd82fc6c336,43,43),(0x979e8186f41dd3172a9,43,53),(0x6c2cad0ba08757a67a4,43,58),(0x68817a917753aa7cc7,43,59),(0x1b879eaa0fd26ce9eff,44,60),(0xb369c39559411da8989,45,46),(0xdd89f3acc5ab48ba2e,45,56),(0xd42ee298132937ccde8,45,58),(0xf37d2b6604b9467d49f,47,47),(0x6e4e2df9a4d4a592515,48,50),(0x5e1d79c7b64b4e4addc,50,53),(0x6a9efc4be67a83f30a8,51,56),(0x6f600aeb86a78c1c85b,54,54),(0x7b68cce524afae23f73,54,58),(0x1e25ad32727058e062e,54,59),(0x8d81261291b4171d7be,56,56),(0xc1042a53b4c47fb9456,57,57),(0x382e2c1e6884ddf9c83,58,58),(0x64aaf6e2234201340e0,58,59),(0x16aa4c64de46a2addb1f,59,59),(0x1efcd41358b5741e4ee,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17238

namespace W113Vega13.C00.N17243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x41a3a39aab091db7578b3e,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0xa11a2e9f2abdf228173dec,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13c0219381933052d012a0a24141f021b3c0f]⟩,⟨2,0x75daa5300ac3b586308a6,0x1001010121000,[.raw 2 0x1f7777f 28 0x13c024b3855330f300f2f052e0a2c032a462102190213021001be17]⟩,⟨2,0x15f9075bd69fd5ecc257c2,0x1001010211000,[.raw 2 0x1f77d7f 27 0x13c022d36052e052d052c0a2b012a0a240e210c19021504132d17]⟩,⟨2,0x679ab60e86ce5caae6ea42,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040139020304]⟩,⟨2,0x29a85afad0319c1142ca30,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x3d6f95447270006204c8a8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0x12f8e5a4f9dd99169a1c40,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x3b7cf16492280e5a584716,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x13702053c0a3b0536052e0a24041f041d02180f11]⟩,⟨2,0x29075e61433690eef240ac,0x1020110001,[.raw 2 0x3f7f5fd 16 0x13c012f012e0601330132012b020308]⟩,⟨2,0x7cb7704a8be3a4f663520,0x1001101210000,[.raw 2 0x1f5ddff 29 0x137020f3c143b05360a2e0a2d2823322204210a1f021e021d021c3219]⟩,⟨2,0xc0da31c0b548ba642c47a,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x40c7c4c5d042dd28fb06f2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13f00b3da6c6eb1747b06e,0x100120111100,[.raw 2 0x37df55f 27 0x323c05360f331e320f2f192e0a2c0821061f041d020f2817012b02]⟩,⟨2,0x15b01093869997b2e29770,0x120100111100,[.raw 2 0x37df55f 23 0x53c05380f36053302210220021d021a020f1413012b02]⟩,⟨2,0x30d2097e58afa0945a03f8,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0x9ba2a769d07391f641f1ec,0x120101010001,[.raw 2 0x37dddfd 31 0x12f021e3c0a36053419331430052e052b01270a2414230c161e030a01371b]⟩,⟨2,0x1e6c4fe10935b4ab2dde8,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013c020204]⟩,⟨2,0x478db228584a2fd816bfc,0x110101200111,[.raw 2 0x35ddfd5 27 0x2d36052e052d052c0a2b012a0a240e210c19021504132d17013c02]⟩,⟨2,0x271253ef18a059233ad584,0x1001010100211,[.raw 2 0x1f777f5 12 0x13b0137012e060139020304]⟩,⟨2,0x453c02ed54e02001653e3a,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053c05380f36053302210220021d021a020f1413]⟩,⟨2,0x2878488b44b3d6e048f4e4,0x110101021011,[.raw 2 0x35ddf75 14 0x12f0203020106013c0130012c06]⟩,⟨2,0x144a8e96b3d617ad5ee8e,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201390134012e06]⟩,⟨2,0x71bb53135ed27c6c14926,0x1101110200,[.raw 2 0x3f5d5ff 10 0x1390134012e06013b02]⟩,⟨2,0x1dcafea67296c36f4e4a20,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013b02]⟩,⟨2,0x4ae3d735ad2cd811d73e4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x183f63725b9f42e93b2d70,0x1020110100100,[.raw 2 0x1fd77df 29 0x23c02390137023601320230012e022b062402230315013a0203020106]⟩,⟨2,0x2aab999aaecd00a03a335c,0x1000110121100,[.raw 2 0x1fd775f 12 0x13c0224020206013a020104]⟩,⟨2,0x4d1e94826173029d693600,0x1020110101100,[.raw 2 0x1fd775f 16 0x13c0136012b022402020a013a020104]⟩,⟨2,0x1efa4115468bbbea6ad71c,0x1021010100100,[.raw 2 0x1f777df 27 0x23c02390137023601320230012e022b02230313012f0203020106]⟩,⟨2,0xe109997177476b4c5872a,0x120101010011,[.raw 2 0x37dddf5 14 0x12f020104013c0136012b020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17243.length) := [(0x1ebc19492abe1d70aeb628,3,41),(0x58029a1a805b1956fcb64c,13,18),(0xa2e6e2b8a396b44b1334a4,13,59),(0x6cc1def1925ee98be674bc,14,14),(0x242f0acc11a11ffdfbc16,14,39),(0x4b24064c9bc744849d7860,14,43),(0xcfa94c428a7fc2080ab68,16,19),(0x1441051f888862fecc969c,16,33),(0xe51a505017efdeedfd4570,16,50),(0xfda9fc06e7902157f0c58,17,17),(0x6d426516b75e06f643847c,17,19),(0x3471c19e9aef4d0c7f56a4,17,44),(0x3fb565849b817c35e53d7a,17,50),(0xbf1947cb1a01a4fb3cf8fa,18,51),(0x11f4ed209d94570bebd3632,18,57),(0x23fc0e6702de4245b05b3c,18,59),(0xb33b44c345fe91532e7884,18,60),(0x14dabd498a79448b7a520,19,19),(0x46f3a8aa76b9bedac19056,19,59),(0x1b031e0d092ad5295961b00,22,50),(0xdc3ca37e1edd087dca8764,23,60),(0x765f2942b91627dc4c894c,24,25),(0x2306a39a3a5da0f533714d0,24,35),(0xfbd232071eb47bf54c3af0,24,44),(0xaf3c16abf2cde868a5e5dc,25,29),(0x9f7aa7e17aaa0dc512a39a,25,60),(0x7b8ff6fefca820a515e930,26,50),(0x5e66c1ca959f57d7450802,26,59),(0x11ce5ab6f6fcbfbbe760336,26,60),(0x85709e118deb68db03bd4,27,35),(0x12daaead567188a092a7a4,27,46),(0x81363428c28a29f4332b40,29,29),(0x2e95268aa6ad3aba484bf4,29,58),(0xf414b0fc27ebf8d8d2d246,30,54),(0xcb88b3a11509ecbee76bc,31,35),(0x109c2044a25d52fea6e0660,31,45),(0x33ea4172b0e688d142ee1a,32,52),(0xa5424648c4468f8ca6d5a,33,39),(0x1e550d67de4bf7f0e0130d4,33,54),(0x26a3ce65059586dc27050a,36,39),(0xf345f3e501b72b588c0a6,36,40),(0x1e95d3986d270fdbf3998c,36,42),(0xc5ac8aaee47695af55a27,38,46),(0x50dd2b9437cf054196bd25,38,54),(0xc3af6423f1abaafd2c01,39,39),(0x1cf0efb26f398782da1fb2,39,43),(0x2b41358f7258e83aa182a8,39,46),(0x1d2456919b5e778769b433,39,48),(0x128e46988a5b3e491cad21,39,54),(0x35b841643b19b45b73d154,39,55),(0x6eed2489c03b179a54a2b,39,59),(0xcd178437b6f72d1376f9a,40,43),(0x1a9b5fc15a5e27039d4162,40,60),(0x1880b9fde1b5eb127a2eee,41,46),(0x160c17082f8ce37987f2b2,42,43),(0x21a7c47980ffce1bc2c12d,42,46),(0x1d0e7cd2b9f4e0096d50c,42,50),(0x33601b93ca3a28cc341de0,42,60),(0xf9388c82a4b67aa3001d5f,43,43),(0xb86e3fa80151454a6d2eff,46,46),(0x17d7aa9b0b9fea18b304907,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17243

namespace W113Vega13.C00.N17245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x26b904b0d2071d858fa,0x110101201110,[.raw 2 0x35ddf57 12 0x1360134012d020108013802]⟩,⟨2,0x2a2dcee6a81803090526,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13d02013b0131012b06]⟩,⟨2,0x25fee58062fe03e9df6a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13d02013a0207020106]⟩,⟨2,0x10cd952741169ab3c950,0x1000110121100,[.raw 2 0x1fd775f 10 0x13d020704013a020104]⟩,⟨2,0x451760b6f7d2369d0e12,0x1020110101100,[.raw 2 0x1fd775f 14 0x13d0136012b020708013a020104]⟩,⟨2,0x2cdacd625c0dd0efdac8,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xb80f7bb80cfd56f8e74,0x110100201110,[.raw 2 0x35dff57 27 0x136020104053d0a3a0538053705350a32052d0619021702151915]⟩,⟨2,0x2590d47ac7db291871e,0x1000110121110,[.raw 2 0x1fd7757 10 0x13d0207020106013a02]⟩,⟨2,0x210b3b487c8d915d6a7e,0x1020110101110,[.raw 2 0x1fd7757 31 0x143d05360a350533052e0f2b1424021e0219021604140a100a01281b013a02]⟩,⟨2,0x36065ab7f70b8ce762d2,0x1001010110002,[.raw 2 0x1f775ff 8 0x13802013c020304]⟩,⟨2,0x8206c6ec3f30b590f90,0x120100101100,[.raw 2 0x37df75f 30 0x136023c3d3c351e331e303c2b01290a21021d18190a140210220d01af19]⟩,⟨2,0x1cad99d214277db6f53c,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,0x65ced1adfa559903f1e,0x110101200100,[.raw 2 0x35ddfdf 14 0x1370136012d0601380203020106]⟩,⟨2,0xffa4619aec44706c024,0x110101000112,[.raw 2 0x35ddfd7 8 0x13c020138020304]⟩,⟨2,0x85fd6040e0986d835f8,0x110101200110,[.raw 2 0x35ddfd7 14 0x1370136012d0201080138020304]⟩,⟨2,0xdc20eaf2757ed2385e4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x10a24a0be4ef57562e56,0x111011020011,[.raw 2 0x3575ff5 10 0x13a0207020106013d02]⟩,⟨2,0x341e56efd4111d8f41c,0x2111011000011,[.raw 2 0x3575ff5 10 0x13b0131012b06013d02]⟩,⟨2,0x47ed63a849b328d2aa58,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x13d02053a0a360532052e052b021e021d0419020d0a030a15]⟩,⟨2,0x13a7713bf2d9c0bf7dbe,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13802030401370136012d020108]⟩,⟨2,0x301c827da282568ef36a,0x1001010211011,[.raw 2 0x1f77d75 14 0x138020302010601370136012d06]⟩,⟨2,0x10a8eeeaa730a1312a7a,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x50bb57676ec8c6d70aa,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0x3513fc56babb38132668,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x7f248e9f883c6256a88,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x7a7773f5af84473afda,0x110011001211,[.raw 2 0x35f5f75 12 0x12d020304013d0131013006]⟩,⟨2,0x7699f67ab9b21596e9e,0x111011200011,[.raw 2 0x3575ff5 25 0x53a0a360532052e052b021e021d0419020d0a030a15013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17245.length) := [(0x1d96e96bd6ad04875bf4,1,17),(0x261176a5adaa32f3e75a,1,39),(0x984d17b5705c7b281acc,3,33),(0x2aa085bc77f350340cec,3,38),(0x2de93fb4c712c83d9c8c,3,40),(0x1e0607c1d909c458b7c4,3,41),(0x3aca820b57f6bd49dca,14,39),(0x717db17955dadfc47e56,14,59),(0x11fece29e688dadced4c,15,43),(0x2abdfb9ba3e184c8a8dc,15,46),(0x6eb0d51e0c42e28be64e,15,54),(0x420c3e0f10cf6ef62324,16,35),(0x29ffceaf6c2e48903528,16,46),(0xab8b4041dcd82d39afee,16,61),(0xca5a06939abdd26c72,17,39),(0x27f1d3370a287d39cdc,17,50),(0x9c35ac84915052684de0,17,61),(0x256b8b8ab320d39f461c,18,24),(0x7cad59b3dca34f42774e,20,46),(0x4f92fb1ebf7c6e64974e,21,50),(0x181692768fa85c98f988,24,25),(0x28b2267c0a4e5bd93da8,24,35),(0x5290d5fdf308cbeb0ea0,24,43),(0xb60c5164e1b4fc0bbbf0,24,46),(0x240922a45e678eda6469a,24,54),(0x2adbec9821130cb7c21e,24,60),(0xe79828539d90362e52,25,39),(0x64ef733f243629b8d906,25,43),(0x44f5f3e8f2832405be94,25,50),(0x1524f6f5799625107ec78,25,56),(0x1141b9124a6cc1c52b082,25,61),(0x18cd22c62f582790a812,26,50),(0x37acc38d49b83d70d84c,29,29),(0x29a33e64a0d987f0edc8,29,31),(0x672169ff984e937fe074,29,49),(0x8a962858dac8e931b878,29,51),(0x276864a8a0b069f0918a,29,53),(0x3dd10f31883abe144044,29,58),(0xc3e035cb78365f17bd54,30,43),(0x2cd1f1ae2f1ec337f00,31,31),(0xe1145237303a8ae0b0fe,31,46),(0x445dacdcee011d7890f0,31,54),(0x9c89768410fcde9fefe0,32,36),(0xfef5458ce0876acbca7a,32,50),(0x461413cec430112efbca,32,54),(0x119d06fadd6019471696,35,39),(0x243fec26c739f8ace2672,36,53),(0x1a8bba4e13a078260e37,38,43),(0xcce1f14d7cf45a9b50,39,39),(0x86c9c0d61fdbe123fc7,39,44),(0x1a9fe26907a334a93aa5,39,45),(0x10e45d9c4a60559a8d5c,39,58),(0x794787d5e63903d7cd0,39,59),(0x20e1d472d2a6880e9a84,39,61),(0xa87fa440b01c09cb51,40,46),(0xb2ca3b31573cf369d36,40,54),(0x8d5a0f1de2321b7dcb4,41,46),(0x14f3ca93ef80d63cd437,41,54),(0xc3b010211e67777f051,42,46),(0x4fefbe577c3f8e3fc21d,43,45),(0xc0b1aacc4520c06a721d,43,53),(0x5613b95596e1d2491cef,47,54),(0x1cb4f1ee2253178668b9,53,54),(0x224349e3e560306c9ab44,54,57),(0x1ead36772f8b844a2e3f8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17245

namespace W113Vega13.C00.N17248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x7fb9c4eb942cc7bfa71c,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0x1f3be2c71257790406464,0x110101010200,[.raw 2 0x35dddff 10 0x13902013b0134012e06]⟩,⟨2,0x681a7d8b4bea9e5c82c3c,0x110201000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x3845aec8a29e610293d70,0x110101000112,[.raw 2 0x35ddfd7 8 0x13c020138020304]⟩,⟨2,0x1bc039ed7c87c7cfb1744,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013802]⟩,⟨2,0x1eb2e7612bcb449bbb260,0x110101000012,[.raw 2 0x35ddff7 21 0x13f020f3e0a35052e04200c1a0618021506122811]⟩,⟨2,0x80bcbd0a850eda396db8,0x1001010110002,[.raw 2 0x1f775ff 8 0x13802013c020304]⟩,⟨2,0x5380a169ce407b0abcd7c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013f02]⟩,⟨2,0xe681b98710ae394fc238,0x1001010111102,[.raw 2 0x1f7755f 21 0xf3e0a35052e04200c1a0618021506122811013f02]⟩,⟨2,0x851e3771a51d31f40980,0x1001010210011,[.raw 2 0x1f77df5 12 0x13802010401360134012d06]⟩,⟨2,0x1cbf1149f7a4d5169f9d4,0x120100110100,[.raw 2 0x37df5df 10 0x139022204012b020304]⟩,⟨2,0x19b8cb18f15aa0b234968,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x21061a6b9df43c3d87c7c,0x110101200100,[.raw 2 0x35ddfdf 14 0x1370136012d0601380203020106]⟩,⟨2,0x47fa5eeaa2505cd48bec0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x7cda90577310859d6398,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x173dcddefb870d47997cc,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13e0201040131020304]⟩,⟨2,0x53dfa9117a61a7cab89c,0x1001011210001,[.raw 2 0x1f75dfd 33 0x1873e323a3c372335322e0a2c022646231020681940170a1102fc190136020104]⟩,⟨2,0x19bcabc046582ab983224,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x6b3075a8dc095012d460,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013602]⟩,⟨2,0x37c9e618a9926560dcecc,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x83c634429eab44bf04c4,0x211001010011,[.raw 2 0x3d7ddf5 8 0x13a020104013202]⟩,⟨2,0x38b6da1e55e8ed7fc0d8,0x120100101100,[.raw 2 0x37df75f 8 0x13602012b020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17248.length) := [(0x94cdb5340ef5fb51aea18,1,17),(0x4988fba674a5105f8fd9c,3,38),(0x6404c211395f1a3c6998,3,40),(0x3541f5523775631b30338,13,17),(0xb6e7bf383e558a6e670c,13,58),(0xb3a87e1fb2e74e0a8678,14,39),(0x390121a35bc302e307bd0,14,63),(0x224689c5e152a922b0ab0,15,50),(0x45e1ea06328a5dd90e9f0,15,54),(0x1167c7c4473124cebaea8,16,44),(0xcb7bd75bd9cff0f9794,17,50),(0x6c3ec189d547078343880,17,51),(0x3c07e3fa6e455d87a7e44,17,59),(0xe3a47cdc7bd5e308acfc,18,49),(0x10463b6531aac82952980,18,50),(0x41251508bbed614506e4,19,49),(0xac90689bff533b4c08c48,21,63),(0x235e505ae100cc5f274f4,22,50),(0x8d0a4a04d58f8b848880,24,24),(0xe1e3eadb23e3e8a3a1d4,24,38),(0x17835ad52ac094e4511c4,24,39),(0x16099b90c15e6dccb5540,24,53),(0x46797c1d7ad83a981a624,24,55),(0x15e15649961dc17755dcb8,24,62),(0x47023eacf61f3581b72a,25,39),(0x261443f0a7c6be83d12d0,25,46),(0x2c3c297732013d218f6c0,25,55),(0x32c7a3a18af6411e2ec28,25,63),(0x1042e4561509b83db986f0,26,35),(0x43a941c4165a04c9d120,27,58),(0x173912f0992bcbe98c8d4,27,62),(0x69f8f00a24b167f06f30,29,39),(0x16099b90c15e6dccb5540,29,44),(0x2eba523d0da330cfb0864,29,57),(0x1defc4d356ed8d0c8815c,29,58),(0x5e364c1e02f9e8e252bb8,29,62),(0x16a54f60fb0bbca4e2ac24,30,54),(0x449d24aa5c842d365260,31,39),(0x268295a44ce30250f5568,31,58),(0x6616dc034b0c88e585490,31,63),(0x5f602e61ec1ffb9c48050,32,54),(0x72cc68fa9237ad456f93c,32,57),(0x37bb770a24c5936de1c2,33,39),(0xe53a70a62957e0da7ae4,33,51),(0x1bfd04322cc243b88d19ec,33,63),(0x3286e5093fa90c3fd378,38,54),(0x17dd87bca2ac281e8a628,38,63),(0x167476ff5e8ae907a1489,39,43),(0xe36d6896d2c385a1bec4,39,46),(0x5cc13632276a17ac9d59,39,48),(0x3e763ecc580b0591c157,39,57),(0x9a8ed04571ae539c0e48,39,62),(0x2ec1d725c0ffa0499bc7,39,63),(0x2031dcad0f494fa7110a,40,49),(0x98b5023228c31b00dba4,40,58),(0x8f6047c4b4ec4e544200,41,58),(0x477d34b3d76c0cb1b91a,42,62),(0x2fd4ed28a3119a5e1276,42,63),(0x5e56c3ceac7171d64f7d8,44,51),(0x648839f497d408397f9fe,44,54),(0x1db2c90982db028db550,46,62),(0x69b3f38f761e437221062,48,61),(0xee6476d96a3c1848c42e8,48,62),(0xc1ef91b4f15ccc01f119e,49,55),(0x6243c79a1b84720ea9132,50,54),(0x347f8a2f83fc10b2a68be,52,52),(0x1c832be615ff5b78da3d98,54,57),(0x2d0b3694cde8d7b04f42e,55,55),(0x1c163bb92f8ef7c1c4df26,59,59),(0x446b0e13c98bd388df5a2,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17248

namespace W113Vega13.C00.N17249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x37d15e22d5d2c6d0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13f02012f020104]⟩,⟨2,0x4c439b1b2d15e4cc,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013802]⟩,⟨2,0x887568a150b8624,0x120100110100,[.raw 2 0x37df5df 10 0x139022204012b020304]⟩,⟨2,0x20f8bf915353a14a,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x26ece91a05148910,0x1001010110002,[.raw 2 0x1f775ff 8 0x13802013c020304]⟩,⟨2,0x1848798c36df6506,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013c02]⟩,⟨2,0x6ae30ad776cbb04,0x1001010111200,[.raw 2 0x1f7757f 6 0x13f02013c02]⟩,⟨2,0x34c614113e0c19c6,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013f020104]⟩,⟨2,0xfec023d69953986,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013f02]⟩,⟨2,0x1d490be9f582fa7e,0x1001010210011,[.raw 2 0x1f77df5 12 0x13802010401360134012d06]⟩,⟨2,0x3083a309992971ac,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x165da9da11c4a7ee,0x1021011001011,[.raw 2 0x1f75f75 10 0x12b0203040139022204]⟩,⟨2,0x214142e6f66e351e,0x110101000211,[.raw 2 0x35ddff5 6 0x13c02013f02]⟩,⟨2,0x69275c04d1172442,0x1020110101100,[.raw 2 0x1fd775f 14 0x13f0136012b022408013a020104]⟩,⟨2,0x2e10257963688698,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13e020104013402]⟩,⟨2,0x43f393cac1e3af0,0x2001101111000,[.raw 2 0x3f5d57f 8 0x13402013e020104]⟩,⟨2,0xa2a1353d665c834,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x126765f5f7357396,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13f022404013d02]⟩,⟨2,0xae020efea8c86e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xa95eac585bd2,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17249.length) := [(0xc1b394b1dbbf222c,1,17),(0x4b4795117846a0a8,1,26),(0x56656d20001e32e8,1,32),(0xd342e9bf1282bcd0,1,33),(0x22facf5932e5da4c2,1,44),(0xe888b1471b4f15d4,1,45),(0x195cff67a0c71cc88,1,59),(0x71d59d80ea3901b6,1,62),(0xc8b0bf5abd2ee018,3,13),(0x222b7f44f8e8a3a0,3,14),(0xd682feee063ba414,3,32),(0x4b68b7c38cbcbef0,3,33),(0x17f221cb4bc3ecd6,3,38),(0x14b63336e57faf74,3,39),(0x29698a6d3fe3fde,13,46),(0x918e06a2afe7955a,15,54),(0xe82ae60cd08ff3b4,16,35),(0x68847dffb0fa328a,16,46),(0x1831157fb4adc90,16,50),(0x26064d141f8dab6,17,39),(0x273a529b6e82985e,20,50),(0xead215024ffd05b0,24,35),(0x24486fbee2bb8f50,25,25),(0xbe5faf607c7d24e,25,43),(0xaf839213d984bf86,25,54),(0xbfc82eb800fcdae,25,55),(0x3d4b46d985f9ebaa,29,58),(0x39bb9fa95061e17e,29,61),(0x5539a6386606d6e0,30,54),(0xada5e688529078,31,43),(0xb9fc09ac6c02f08e,31,54),(0x45d9950451f65aae,32,54),(0x57c6ce0b41f26454c,35,36),(0x2f3e64dc1123ef64,35,46),(0x7fd0c1eba7ba0aae,35,50),(0x6886a9047392505ee,35,56),(0x8aaf949b1f7d242a,36,43),(0x5518ed8ff7f9a07bc,36,52),(0x5c44f43a6b0495da0,36,54),(0x5596678efe509aa2,36,55),(0x98fb268984017fde,36,62),(0x5552e05280fb49,39,39),(0x1e7cc352d31f2f0a,39,46),(0x9001939cfd4c2dd,39,48),(0x47e4bc130de9ed6,39,50),(0x111c299b750a6ed4,39,52),(0xa0928fb27262a6a,39,57),(0x613843159e60276,39,60),(0x60e42d61e64330e,39,62),(0x228ea81e5590ee473,43,43),(0x1c6d8b360c4c86788,43,50),(0x4709e90de48cfb41,43,61),(0xfb308499d3d6664,44,54),(0x1fbe7295d11e390a,46,61),(0x1f7000b1c5b4f2ec,46,62),(0x93ce5378955bbdc8,46,63),(0x2c496dedb146ae92,47,54),(0xb745d03552b8a966,50,54),(0x1ff952b79facd731f,50,55),(0x22370b7c9100553df,50,59),(0x2b1965f44b68d190a,50,63),(0x1c1369ce3940ea1b,52,57),(0x16e6cd215a12322a0,53,54),(0x186c81aec28be5dbe,54,57),(0xca3d9b7ba519ce62,55,63),(0x15f62d146c7d4fbe1,57,60),(0xbab9974da63afc91,58,61),(0x1cebd03127e1f010f,59,59),(0x9e4a0d8cc0c3f51c,60,61),(0x67d6dddd006852a0,61,61),(0x672be7969e3f8ee6,61,62)]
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
theorem conclusion : AffineWireTree.Solves t17249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17249

namespace W113Vega13.C00.N17251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0xa9d31040dc5e843236b0,0x110101020100,[.raw 2 0x35ddfdf 10 0x13902013e013b013806]⟩,⟨2,0xd217ae190ca08f52ce02,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0x221fa4c7c81e3fe8817e,0x110121000110,[.raw 2 0x35ddfd7 12 0x13f0134012d060138020304]⟩,⟨2,0x310e778a992f7dc41b16,0x110121001110,[.raw 2 0x35ddf57 12 0x13f0134012d020308013802]⟩,⟨2,0xd9e2763ed6adc246b356,0x110101000112,[.raw 2 0x35ddfd7 8 0x13c020138020304]⟩,⟨2,0x8ed306b80c72c516b4d0,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013802]⟩,⟨2,0xd3ecc697ea16347756d6,0x120101011001,[.raw 2 0x37ddd7d 14 0x12f020304013f01340130022308]⟩,⟨2,0x9d0ac08319899dfbf88a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x5d89cea3a1897b3e096,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x1811fa1e408be817069e,0x100120111100,[.raw 2 0x37df55f 12 0x13f0138012c040308012b02]⟩,⟨2,0xa3e574b1d6e4f3e95d8,0x110101011200,[.raw 2 0x35ddd7f 10 0x139020304012e020c04]⟩,⟨2,0xb485e2c72bee02a347b0,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13802013f0134012d020308]⟩,⟨2,0x7c5d7552f8505465e62,0x1001020111001,[.raw 2 0x1f7f57d 12 0x138020304013f0134012d06]⟩,⟨2,0xf68f3fd80a834c2dd68,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c040139020304]⟩,⟨2,0xe10baad43dddbd79b0b6,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x185746ff724eac20782a4,0x1001010110002,[.raw 2 0x1f775ff 8 0x13802013c020304]⟩,⟨2,0x19c182b6f7385d065700a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x6203571cf9299ef6b0f6,0x110210000111,[.raw 2 0x35f7fd5 32 0x503f553b0f380f3605303c2f4b2e012a5a240c1f161d1018021201b41b013402]⟩,⟨2,0x6feb9474d21b8f4418c6,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,0x7d8c0fef04e81b8d7ff4,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013e0132013006]⟩,⟨2,0x33a2cff05f0feac1db0,0x110201011001,[.raw 2 0x35fdd7d 21 0x12f020304013f013e023702320230012e0201030f]⟩,⟨2,0xf4f6127e0ed7b13f1fa,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x2ae22bfe533454618678,0x1001201111000,[.raw 2 0x1f7d57f 32 0x13402503f553b0f380f3605303c2f4b2e012a5a240c1f161d1018021201b41b]⟩,⟨2,0x8050a9aa6bd37e7978bc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x23b50a403f5a3a6459e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x67848f24540b4abc6070,0x1021011001011,[.raw 2 0x1f75f75 10 0x12b0203040139022204]⟩,⟨2,0x120cb37c7b20d7bbc1b4,0x110210000110,[.raw 2 0x35f7fd7 8 0x13f020134020004]⟩,⟨2,0x46dd610c61779ab374be,0x1021010100110,[.raw 2 0x1f777d7 14 0x13f01340130022308012f020304]⟩,⟨2,0xe1dc573e4da55056552c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe08994d9133ae45b8324,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x71a5c1d25b9f7c8960,0x1002110100110,[.raw 2 0x1fd77d7 21 0x13f013e023702320230012e0201030f013a020304]⟩,⟨2,0x39ea2324770b4de12690,0x1020110100110,[.raw 2 0x1fd77d7 16 0x13f01340130022402230a013a020304]⟩,⟨2,0x83d96eff29268449226c,0x1002110101110,[.raw 2 0x1fd7757 10 0x13e0132013006013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17251.length) := [(0x134491bd30ae56fd2b13b0,1,17),(0x83fff371a27168b60d86,3,40),(0x45727e46d5e6b0aab24,13,60),(0x6e8ec016d91009be59c,14,39),(0xbda0b48170134c79dbe6,14,59),(0x2eb4b31266e11c56bad70,14,63),(0x10035c4549db84847bc90,15,54),(0xb74df3843a7f8e0db98c,17,17),(0x3c30af508a1db8749e5f2,17,59),(0x8aac95c85799edcd58ba,17,63),(0x19e2a5834801f0296d0d2,18,58),(0x368c82eaf9d0b44649fc,18,59),(0x2dc65e6927c08208cd7c0,19,55),(0x1e4e5d0a0102fa8c0b582,19,58),(0x7a15f1128644c82df9fc,19,59),(0x105204b4529e9727e5f40,20,44),(0x22454544b955e3f8a37d2,20,50),(0x3c9528eab97adc6f12420,21,63),(0xbc67246196da2fd995f0,22,50),(0x1f7daa50edc4f679d2cd4,24,35),(0x314379f63132eca7298c4,24,54),(0x16b5eebe614fda37c2290,25,55),(0x61274099d1fd95aa3095e,25,56),(0xd04c0a7fbd427282cad0,25,62),(0x1f052f20b87bfc3b2fd84,26,35),(0x37a3b51e94d27dfb7f3ac,26,59),(0x5100a88d0389d7935c038,26,63),(0xc296d839fa55c324282a,29,57),(0x24a00ccd0925cf6a5a9e0,29,58),(0x1cc983c9d0c39bf1c82b2,29,59),(0x19336c59d0a87f81c5774,30,54),(0xdfee47b24a1193566514,31,43),(0x74ec2fd33e6ee43a2f82,31,52),(0x13c5b3afbbb3d59abc1a8,31,54),(0x10e9413c51f82fc8ec11c,31,58),(0x85dc28ca30cc5a747125c,31,63),(0x13bd35a30458fcd026e70,32,54),(0x12917c2222c1aab479dd0,33,52),(0x59b4dae1fbdb1386ecf36,33,63),(0xd92d45d7f23730ee7c354,35,46),(0xe46b14e354bf0d81ea2,36,40),(0xf285598889a852024741,38,54),(0x233c42b9de0b3560626d,39,46),(0x9a4350a3a7316a71d42c,39,48),(0x8d3728fec58d18ce88dd,39,55),(0x166455d278d2de1c21d2,39,57),(0x108f5e99bc1111f4890b,39,58),(0x126486c2d905c3d9c733,39,62),(0x294008c18409d1ab0dbe,40,43),(0x22aae91b62bf3b7d5472,42,63),(0x673cafe73376cbfc735b1,43,43),(0x4da379d4aa957a740a38e,43,61),(0xc85855eb75a915d0a5a7,44,54),(0x435c91e338a8223a5b1b0,46,63),(0x2f211f4ac76816a9f0bd7,47,47),(0x1ec1015a6e06dc7ba20,48,50),(0x860f993acad02765fdb6a,57,60),(0x7116a0e7b430dc17ab5c0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17251

namespace W113Vega13.C00.N17253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4850a04a3c072e51b6584ec,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013802]⟩,⟨2,0x20cfcbe19d214b591c8cd68,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x140020136020704]⟩,⟨2,0x85a4ae025d110b4309e8ac6,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013e0132013006]⟩,⟨2,0x807a93b5d8d0a78a39352fe,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013f013e013b01320130012e020d]⟩,⟨2,0x960402c254cb4209f836510,0x1101001010012,[.raw 2 0x177ddf7 27 0x14002053f0a3819360f3505300a2e3224041f0218021602151e17]⟩,⟨2,0x6d8300b274a89c6377e150e,0x1001010110002,[.raw 2 0x1f775ff 8 0x13802013c020304]⟩,⟨2,0x1070da6d45b42fcb9f10b8e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13c020138020304]⟩,⟨2,0x509f2893356c2c7638e1b6e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0xb436a41364847d650cec2c,0x110101020110,[.raw 2 0x35ddfd7 8 0x133020138020304]⟩,⟨2,0x6266109c567ea14eac8c850,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x4823d16b3cd038259111104,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0x61b3b771396d3d3ca5b9be,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x3871dc2b741c7ff7d22d0e8,0x1001011210001,[.raw 2 0x1f75dfd 27 0x1e3f3c3805350532192d232c232b01260c190a1778150136020104]⟩,⟨2,0x9a69fcdc5f59e224341274,0x110101200110,[.raw 2 0x35ddfd7 31 0xa40053e0f3c37361e330a2e0a2c142b01271e2414230c193c190138020304]⟩,⟨2,0x18fa351a70203eacb3eeb96,0x1001210101110,[.raw 2 0x1f77757 10 0x13e0132013006012f02]⟩,⟨2,0x192e5f6c4df11d3cd88c5ee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe7c5f52a100c16c704a5c,0x110101010200,[.raw 2 0x35dddff 17 0x13902013f013e013b01320130012e020d]⟩,⟨2,0x3764d3a4ae5947ac7b14afc,0x1001010100112,[.raw 2 0x1f777d7 12 0x13b0137012e06012f020304]⟩,⟨2,0xae3be19167fd05d5cbb0fa,0x1001010101112,[.raw 2 0x1f77757 17 0x13f013e013b01320130012e020d012f02]⟩,⟨2,0x21a1ad2495aced6588bbac8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0xac6570842e334bc0e1f930,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x186da5eaa4d7da39b38a576,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x18a931902c97c4814e5b9b4,0x1200110101110,[.raw 2 0x1fd7757 8 0x132020104013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17253.length) := [(0x7c3e2d6520b3671895c72d2,1,39),(0xb551caa0b82d231f622a59c,13,46),(0x155e488d6b1cc0f5156794c6,13,50),(0x13a5dad55a2f3afcaaa3c67a,13,63),(0x27df5bd19367d28804f969e,14,59),(0x1abd66615426bb55b20bb7a,15,46),(0x14d31ca4fc3767ed761c2660,15,50),(0x168b40b41b2ce99a30bd2c88,15,54),(0x715c10c2f25423f0478de4e,15,64),(0x88faa6ca6aeceef6105b794,16,24),(0x5ba50cb37f860fe1f9f4176,16,50),(0x5fc27a8888980f7568f6e9a,17,51),(0xe45f93e23be950f13aaf9ae,17,62),(0x11310770b211cca2d215dbb8,18,53),(0x50daf72b7a0667da84c782c,18,57),(0x3b81e5ece8cade2fd07928,18,59),(0x9640dbb1cef492dafdc6b5e,19,57),(0xd773f066a555224066b2a0,20,57),(0x4946a52a6fc893dff0419e4,21,24),(0x72a46c9245c5b82d31a22a,22,50),(0xc10fc81032c0ef8bb84d94c,22,59),(0x51d6052464321b7261bade,24,39),(0x26df53905908d22177bcd2,24,43),(0x68d5669e83824ce14400742,24,55),(0xcf8d2390aef4f9ac5354ebc,24,63),(0xf8e0ee26132e3197a7c92d4,25,46),(0x1b86682e5526722fb7919e40,25,54),(0x208a22f0f258d7650db30a30,25,56),(0x1ac16b80f195e98d688972c,26,50),(0x1365f7c721c7275c0a61db6e,26,64),(0x298b2759cf872434984506,27,43),(0x545a64c945cab0aafb99d28,29,31),(0xcbd6c498cfc560b6cc9d980,29,36),(0x187360c8953e774b1aea4948,29,43),(0xa2c036f69cbc6cbe7cafa82,29,47),(0xc453b5cb7d72d0141e42720,29,50),(0x79941c7c219d1809b9ccc1e,29,57),(0x33d7f5491a2827e77cd7ac4,29,64),(0x121bee13d5553dcd24bcc2ce,30,46),(0xb85d8cbc8fd7fddcc8584f2,30,54),(0x17f3853300b3e9277f9d814,31,31),(0x91641fd2bdcf14bd4d2da98,31,53),(0x178ca7a98aa3bcd16743a288,31,57),(0xca82bc64f8ee9469c907d3c,31,59),(0xa7697e46bd57e3a6245f034,32,46),(0xd6b942738a0e2975b83f4ea,32,54),(0x4e3d9b53d6f7d7596bf7f22,32,62),(0x386337dc3fa819595b8fe8,33,33),(0x3c71d5431c82c5c71712016,33,54),(0x678b0969dfbca4cbe30f112,33,57),(0x1099a40d3d2d19f5112d9f66,33,64),(0x25e832411b0fd46027e70a0,36,38),(0x303cd0292cddc2e6df34794,36,40),(0x2943d9374d3843ce0674764,38,46),(0x187b1528484308de45b33de,38,54),(0xed87fcb143930ea721d352,38,62),(0x3f342ee6439df4293678547,39,43),(0xd13cce396816dc7f4fcfef,39,48),(0x14476f515c4c49839a4ac,39,51),(0x84de04352950a885940f27,39,53),(0x53e0c750953f58c292aaa2,39,62),(0x1a657478ec7d7dc62ae2474,40,53),(0x1497e4a2ae9781e8d12d33d,41,64),(0x1536dad49d6b92173fdbfc94,43,43),(0x1127da97f74c334d74998d40,44,62),(0xf1ade6a445a64c3eda547eb,45,46),(0x7bb4c92db2dde566475d5f2,47,47),(0x16e252d48d6f5bcc3e56be21,48,48),(0x3aa10e3115a848edf6b9414,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17253

namespace W113Vega13.C00.N17254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x677e434,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013802]⟩,⟨2,0xca1563,0x20110101100,[.raw 2 0x3fd775f 12 0x14002013b013a0137020108]⟩,⟨2,0xa0ad476,0x1020110101100,[.raw 2 0x1fd775f 12 0x140013b013706013a020104]⟩,⟨2,0x2e6e466,0x1001210101110,[.raw 2 0x1f77757 10 0x13e0132013006012f02]⟩,⟨2,0x484cb58,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013e0132013006]⟩,⟨2,0x28f400d,0x110101010002,[.raw 2 0x35dddff 17 0x12f02013f013e013b01320130012e020d]⟩,⟨2,0x494d225,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x1cb93b,0x1001010101112,[.raw 2 0x1f77757 17 0x13f013e013b01320130012e020d012f02]⟩,⟨2,0xc2bd0b6,0x1001010110002,[.raw 2 0x1f775ff 8 0x13802013c020304]⟩,⟨2,0x1025429,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013c02]⟩,⟨2,0x570aa32,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x50c4bd5,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0xe756d1,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x4e6dbe,0x1121001010011,[.raw 2 0x177ddf5 12 0x13b013a0137020108014002]⟩,⟨2,0x2a0d9bb,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1fc798,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17254.length) := [(0xf7d3f,0,0),(0x1ef2c2,0,1),(0x1ef5fb,0,2),(0x1ef6c1,0,3),(0x1ef6e0,0,4),(0x1ef230,0,5),(0x1ef43e,0,6),(0x1ef567,0,7),(0x1ef467,0,8),(0x1ef29c,0,9),(0x1ef7c3,0,10),(0x1ef972,0,11),(0x1ef710,0,12),(0xf7950,1,1),(0x1ef391,1,2),(0x1ef57e,1,3),(0x1ef688,1,4),(0x1ef780,1,5),(0x1efa04,1,6),(0x1ef543,1,7),(0x1ef285,1,8),(0x1efc18,1,9),(0x1ef45f,1,10),(0x1ef6e8,1,11),(0x1ef422,1,12),(0x1a2872da,1,17),(0x3a832208,1,24),(0xf7ac9,2,2),(0x1ef5b1,2,3),(0x1ef8ab,2,4),(0x1ef5bd,2,5),(0x1ef7e9,2,6),(0x1ef492,2,7),(0x1ef0fc,2,8),(0x1ef943,2,9),(0x1ef48a,2,10),(0x1ef99f,2,11),(0x1ef471,2,12),(0xf7ae9,3,3),(0x1ef5d3,3,4),(0x1ef56c,3,5),(0x1ef569,3,6),(0x1ef617,3,7),(0x1ef4e1,3,8),(0x1ef593,3,9),(0x1ef627,3,10),(0x6e25779a,3,11),(0x1ef624,3,12),(0x3e5e0465,3,16),(0x34a0d322,3,29),(0x1798e3,3,39),(0x143cf01,3,47),(0x37c18cfc,3,50),(0x117ce07d,3,52),(0x51f1caee,3,57),(0x862c990,3,58),(0xcb0e7775,3,59),(0x69f3a15c,3,62),(0xf7da4,4,4),(0x1ef568,4,5),(0x1ef586,4,6),(0x1ef3d5,4,7),(0x1ef331,4,8),(0x1ef490,4,9),(0x1ef303,4,10),(0x1ef99a,4,11),(0x1ef5aa,4,12),(0x1dd56c85,4,50),(0x56ef2cf,4,54),(0xf7cf8,5,5),(0x1ef5d4,5,6),(0x1ef5e5,5,7),(0x1ef5fb,5,8),(0x1ef662,5,9),(0x1ef503,5,10),(0x1ef222,5,11),(0x1ef5c2,5,12),(0xf7a5b,6,6),(0x1ef4ef,6,7),(0x1efa19,6,8),(0x1ef3e0,6,9),(0x1ef4f5,6,10),(0x1ef4fa,6,11),(0x1ef4f6,6,12),(0xf7b98,7,7),(0x1ef6a4,7,8),(0x1ef4cf,7,9),(0x1ef6c2,7,10),(0x1ef4df,7,11),(0x1ef8a5,7,12),(0x1b90776b,7,54),(0xf7dfd,8,8),(0x1ef8d5,8,9),(0x1ef526,8,10),(0x1eef75,8,11),(0x1ef3c1,8,12),(0xf7a9f,9,9),(0x1ef59d,9,10),(0x1ef5fe,9,11),(0x1ef418,9,12),(0xf7c60,10,10),(0x1ef4df,10,11),(0x1ef521,10,12),(0xf7f19,11,11),(0x1ef5ce,11,12),(0x11c5025,11,59),(0xf7e15,12,12),(0xfd033a3,13,46),(0x1f59ad7c,16,46),(0xa9fc96,17,62),(0x2191b6ea,24,35),(0x708f99,24,39),(0x45b1a24,24,46),(0xedfd406,24,50),(0x138388e7,24,54),(0x265e8e3,24,60),(0xa9a29de,24,62),(0x186a8211,24,63),(0xaa974e6,29,57),(0x14b4667,29,59),(0xb47d7312,35,50),(0x4d3b2892,35,56),(0x4a00b260,35,62),(0x182d931,36,39),(0x51d2a050,36,54),(0x13364e1,39,43),(0x1151f93,39,48),(0x284c6d6,39,59),(0xae2a471,44,54),(0x141c42cd,46,51),(0x565b8b4,46,57),(0xfaf329a,46,58),(0xd21aff7,46,62),(0x2df53564,48,50),(0x1094436e,50,51),(0x3f43499f,50,52),(0x4ea3dfd5,50,54),(0x8ae5ee3,50,57),(0x63008f,50,59),(0x1fa52403,50,64),(0x3dbda02d,51,54),(0x369e6653,53,54),(0x258c329d,54,57),(0x271dfff,54,62),(0x4c57e8ac,57,59),(0x14090a6e,57,60),(0x4d036f5c,57,62),(0x304f9966,58,59),(0x41fec2e,58,60),(0x2c522c5e,58,62),(0x1d63a5e3,59,59),(0x975f059,61,63),(0xe8da529,62,63),(0x22c68da4,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1516b4,![15,-29,-7,0,40,-11,9,-23,10,-26,-11,19,9]),(0xfdb66,![34,-8,3,6,-11,-18,-17,19,-40,-5,17,21,18]),(0x1bac97,![7,2,5,0,-3,-40,16,-2,25,14,-5,26,-10]),(0x1172f9d,![4,-3,-1,0,2,2,-3,-3,0,-2,-1,3,-3]),(0x34c8d58,![1,-4,-3,0,-1,0,2,1,-2,3,0,-1,0]),(0x3aa00,![11,-40,-29,0,-9,-2,22,12,-21,29,5,-9,-3]),(0x39eba,![9,-29,-34,0,-30,-3,7,17,28,-3,16,-40,9]),(0x3b7399f,![2,-1,-2,0,1,4,-3,0,-2,-2,-1,-1,0]),(57544,![19,-9,-18,0,12,40,-32,-4,-21,-17,-6,-10,-2]),(0x2ba523,![16,-7,0,0,-3,-8,1,-14,-3,5,18,1,-40]),(0x4a075,![9,38,17,0,-40,1,-21,33,-25,15,13,-15,-3])]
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
theorem conclusion : AffineWireTree.Solves t17254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17254

namespace W113Vega13.C00.N17256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,173,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,0x19c7a,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,20756,0x110101001112,[.raw 2 0x35ddf57 12 0x13c012f012e040308013802]⟩,⟨2,57091,0x110201011001,[.raw 2 0x35fdd7d 14 0x12f020304013b01320130020108]⟩,⟨2,0x26188,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2442d,0x110101000112,[.raw 2 0x35ddfd7 14 0x13c012f012e0203080138020304]⟩,⟨2,24656,0x1001210100110,[.raw 2 0x1f777d7 14 0x13b01320130020108012f020304]⟩,⟨2,24971,0x110101201110,[.raw 2 0x35ddf57 25 0x53c053b1e3601270a230a21021f0a190a030a012315013802]⟩,⟨2,0x2d3a6,0x1001010110002,[.raw 2 0x1f775ff 12 0x13802013c012f012e040308]⟩,⟨2,31826,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,20577,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,2297,0x1002110100100,[.raw 2 0x1fd77df 14 0x13b0132013006013a0203020106]⟩,⟨2,0x29575,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,18294,0x110100201110,[.raw 2 0x35dff57 10 0x1360201040138020604]⟩,⟨2,3701,0x120100101100,[.raw 2 0x37df75f 8 0x13602012b020404]⟩,⟨2,21852,0x1110210000111,[.raw 2 0x15f7fd5 14 0x1320130012f020108013b020304]⟩,⟨2,9062,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17256.length) := [(5718,0,0),(12635,0,1),(12027,0,2),(12074,0,3),(12598,0,4),(12897,0,5),(11928,0,6),(11484,0,7),(11199,0,8),(12398,0,9),(11873,0,10),(12874,0,11),(12557,0,12),(5775,1,1),(12114,1,2),(12020,1,3),(11509,1,4),(11209,1,5),(12235,1,6),(12631,1,7),(12931,1,8),(11753,1,9),(12294,1,10),(11291,1,11),(11616,1,12),(0x17c312,1,35),(0xb4e35,1,44),(0x1a0472,1,58),(6017,2,2),(12078,2,3),(12145,2,4),(12168,2,5),(12091,2,6),(12047,2,7),(11958,2,8),(12137,2,9),(12046,2,10),(12113,2,11),(12148,2,12),(6053,3,3),(12066,3,4),(12060,3,5),(12046,3,6),(12087,3,7),(12096,3,8),(12047,3,9),(12083,3,10),(12082,3,11),(12074,3,12),(0xa4db5,3,15),(0xabe0f,3,16),(0x460aa,3,20),(0x42969,3,24),(0x42936,3,29),(0x2d1cc,3,30),(83638,3,38),(0xb1537,3,51),(0x21fbe,3,52),(5804,4,4),(11339,4,5),(12196,4,6),(12528,4,7),(12919,4,8),(11688,4,9),(12225,4,10),(11394,4,11),(11609,4,12),(5461,5,5),(12297,5,6),(12897,5,7),(13373,5,8),(11587,5,9),(12341,5,10),(10972,5,11),(11412,5,12),(6000,6,6),(11924,6,7),(11789,6,8),(12172,6,9),(11983,6,10),(12244,6,11),(12203,6,12),(5778,7,7),(11211,7,8),(12446,7,9),(11883,7,10),(12810,7,11),(12559,7,12),(5354,8,8),(12607,8,9),(11731,8,10),(13214,8,11),(12776,8,12),(5938,9,9),(12171,9,10),(11582,9,11),(11821,9,12),(5999,10,10),(12337,10,11),(12220,10,12),(0x16f8d9,10,50),(5540,11,11),(11445,11,12),(5859,12,12),(0x4b55b,13,50),(36356,13,59),(0x21b9b,14,50),(0x5ce5d,15,59),(82623,15,60),(0x58671,16,35),(0x756e3,16,46),(0x1dae2,16,59),(0x80226,16,60),(0x19386,18,57),(0x27a13,19,57),(54978,20,54),(71083,20,60),(0x283ec,24,35),(0x3e9be,24,46),(0x7fc5e,24,50),(0x465c2,24,54),(36227,24,59),(0x8e898,24,60),(73408,27,54),(96145,29,35),(41083,29,50),(0x5d2af,29,57),(0x4ee82,29,58),(93924,29,60),(84848,31,54),(0x4ce9e,31,60),(0x2918c,32,50),(0x55adf,33,50),(0x2a3909,35,56),(0xd79ff,36,54),(0x62ee0,36,57),(0xa2989,36,58),(0x5fdd0,36,59),(0x5e086,36,60),(50448,39,43),(40872,39,46),(29209,40,50),(18091,40,54),(4033,42,54),(0x530c9,43,43),(0x1519b8,43,58),(0x29c30,46,48),(0x116895,46,57),(0x3c4b9,47,59),(71126,48,60),(0x35eb4,50,57),(0x223c5,50,58),(0x358e3,52,59),(0x8df95,53,54),(0x53aea,53,60),(0x5c3c1,54,54),(0x11954e,54,57),(54477,54,60),(0xb063d,57,60),(0xf587e,59,59),(0x93948,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8110,![3,-3,0,0,-2,-4,1,3,4,-2,1,-3,-2]),(786,![26,-26,3,0,-24,-37,7,25,40,-16,9,-34,-21]),(14170,![0,2,4,0,3,0,-2,-2,1,-2,-2,-4,0]),(11362,![0,4,2,0,-3,0,-1,2,0,2,-1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t17256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17256

namespace W113Vega13.C00.N17258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x15eab7cdb79aaf7642dfc60,0x1001011210001,[.raw 2 0x1f75dfd 12 0x1380134012d060136020104]⟩,⟨2,0x30c072dfe721f6f2f08be12,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013b01320130020302010a]⟩,⟨2,0x79fc6527b32921abcdfb25a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x4c7f86bc09b9ac1e67cb7e2,0x1001010110002,[.raw 2 0x1f775ff 18 0x13802013d01390136012e012b022404030e]⟩,⟨2,0x3a8e8dc366d833620928da,0x1001010111002,[.raw 2 0x1f7757f 20 0x138020304013d01390136012e012b022402030e]⟩,⟨2,0xe57f6f940beda2a696edd4,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,0x373b43a8fa92e905854e858,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf08a0221dbce3b2184097c,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x5a2d00cecab4f9b1bf06b26,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b02013c0133013206]⟩,⟨2,0x49e038172c759df06880608,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0xacde71c552660639b99c30,0x110101001112,[.raw 2 0x35ddf57 18 0x13d01390136012e012b022404030e013802]⟩,⟨2,0x61ea0b8d6d762a2b502ca6,0x110101020110,[.raw 2 0x35ddfd7 8 0x133020138020304]⟩,⟨2,0x1390727b15013a50d7dd5f4,0x110101020100,[.raw 2 0x35ddfdf 10 0x1390201380203020106]⟩,⟨2,0x85250d0bd815c4a0a37440,0x102100110100,[.raw 2 0x37df5df 29 0x143d0a3c0a3b0f390f36053205300a2e021d041804101417012b020304]⟩,⟨2,0xdb93d409c431cc1e82a144,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x2d3a85ca616dfa3d7c159b0,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,0x4bf717c4a6aaece844514c,0x1201001010011,[.raw 2 0x1f7ddf5 29 0x13d02373c053b2d3914382d360f32052d0f2b01270a1f021b14105a19]⟩,⟨2,0x6b93f5e6c0e57835bc7963e,0x1101001010012,[.raw 2 0x177ddf7 23 0x13d0203360335013401320230022e0824022302000413]⟩,⟨2,0x3b26f85b09f48f7c373f7e,0x1001210100100,[.raw 2 0x1f777df 14 0x13b0132013006012f0203020106]⟩,⟨2,0x2a88ee8e927a64c461c257a,0x1001210101100,[.raw 2 0x1f7775f 14 0x13b01320130020308012f020104]⟩,⟨2,0x72033e23146ae1e7da9566,0x110100201110,[.raw 2 0x35dff57 12 0x13602010401380134012d06]⟩,⟨2,0x8bd212e23db8ca273c22de,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x66a2008e7af459958e5242,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c040139020304]⟩,⟨2,0x44357b2ed87b961baf0bb5c,0x1001010101211,[.raw 2 0x1f77775 10 0x12e020c020306013902]⟩,⟨2,0x5cb6bcb795da339c1972ac,0x1112010000111,[.raw 2 0x15f7fd5 27 0xa3d0a3c0a3605330a321430021d0210040e020d1915013b020304]⟩,⟨2,0xdfb0321bcad7f60454acba,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1038fd420cfccac3a26893a,0x1001011201011,[.raw 2 0x1f75f75 25 0x13d013b0132012e022b022402230603021101380136013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17258.length) := [(0x19dc9ce1b93377a76523754,1,39),(0x26bd54088d24ba67ad1590c,3,38),(0x22a46b6b2e859f7503e8544,13,31),(0xa9c26cde7fbec7f9adeaa82,13,50),(0x4930ec525fe4290a17646da,13,61),(0x93cfacbbb7a3740b2ce15d2,14,60),(0x1495cd8539e26d22070153c4,15,50),(0xe56e54e643ee3feb7246028,15,54),(0x2b1cea3e4c2b548a5942bd8,16,31),(0x97c5237f2e975c77de2968,17,24),(0x2ae9a00481174aaaf51b0e4,17,51),(0x9f67f1d6fd184cdc919ad8,18,60),(0x22e0fb95bcb558b224e1254,19,24),(0x50e194686d507f5881e3da,19,59),(0x7efbfd6821c0e4de264782c,20,50),(0x69b86b4389ce90531d058,21,48),(0x15d3e047af16b93bf84605e,21,60),(0x8682350580d1dbc853d24c,24,39),(0xac1b4e060d1d2993e13d97a,24,52),(0x36b3e326c68b79bc16466e,25,39),(0xae592f2274cc09acf7d992,25,54),(0xa2d5ce2c18be79202c2dd7e,25,58),(0x15e44ee3afbbb1de5007c74,25,59),(0x12ba97a641a8bf07c8816ddc,25,60),(0x66d52b0daa57b474fdd7ed6,26,46),(0x2425014b5002551f92463068,26,50),(0x37869e82da65fc8bde0f74,26,54),(0x5ba28a47c57aaf4fefa9b2e,26,60),(0x64a618044b10a0faa897448,26,61),(0x56f993622309afc83278c54,27,45),(0x1c069ad73672ff7774f926c,29,31),(0x10497e5e543b23408f39f540,29,36),(0xd13022cf34d619baf0dbd44,29,50),(0x73b2e5bf3af151fc231edc,30,46),(0x9bdd0d46b4158955d0e6f50,30,54),(0x14780fa94f291145918708c,31,31),(0xc877355df4dc6dd8c40eaa6,31,47),(0x332c272745e6ab2debd195e,31,54),(0x56ddff4e820348ccfce6342,31,57),(0xb401eb8b1713139f39de45c,32,59),(0x4c9d7879ed7843eeee75fc2,33,47),(0x25fd88738d8c4230dd1c76c,36,38),(0x15be32d6fa3a07289a04052,36,40),(0x9b041790bdcc8f5bf2682e,36,42),(0xed3ef37dc2a45e7d43a70c,38,46),(0x2c013ecb610f6403932621c,38,54),(0x13a6c58878571c2411400f,38,60),(0x1cd9018538706f2822df9,39,39),(0x20ff037744a88a8f2c0e0e2,39,43),(0x1ca0af1932fee0eabbaa7f1,39,45),(0x987b7a9398d1d922172bc1,39,46),(0x11e42dc0cbafc4303d98517,39,59),(0xbc299a55c39e8d84a17f80,40,43),(0x193673574f887e0534295c8,40,60),(0x29f227acec80088c40b152b,41,59),(0x1e889e322c95f98c326aed1,41,61),(0x9eb6217f81a577b66873e7,42,43),(0xbc1985f6f11cd58ac6479f,42,48),(0xba9a1d7ec20d8ec782af39,42,57),(0x849b16c1d984596461a26f,42,60),(0x1a4729ea96c5ab9600f9d0b2,43,43),(0x2156c195d290f6cffc4cae,46,46),(0x2b75beaebbac396444662d,46,60),(0x40a6864d9fcc0bd66ee237,55,59),(0x1481518f4471210a2e6c775,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17258

namespace W113Vega13.C00.N17261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0xb61109d8ece37dc071a2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x20220da3cf5019f5a414,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013b01320130020302010a]⟩,⟨2,0x1a3c572d9d68a41c732a,0x1110101020110,[.raw 2 0x15ddfd7 8 0x133020c04013c02]⟩,⟨2,0x4a462000c57843812680,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0x4c92b03d7ab3dc3c54c,0x110101011200,[.raw 2 0x35ddd7f 10 0x139020304012e020c04]⟩,⟨2,0x503c07f92f5adbc3850,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0x3e67285164df128cad7c,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c040139020304]⟩,⟨2,0x2c3242e384438bf60f9e,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040139020304]⟩,⟨2,0x103d183e63d824f1f2d8,0x1001010101211,[.raw 2 0x1f77775 10 0x12e020c020306013902]⟩,⟨2,0x48d0a0cc91375dd9906a,0x21011000011,[.raw 2 0x3f75ff5 16 0x13f013b01300203080136020c020406]⟩,⟨2,0x4adf0773fac02ddde2ee,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x16369f17d119109061d4,0x11021000011,[.raw 2 0x3d7dff5 14 0x13f013b01300203080132020404]⟩,⟨2,0x1a67b3294dcf9c053312,0x11012000011,[.raw 2 0x3d77ff5 16 0x13f013b0130020308012c020c020306]⟩,⟨2,0x6dad9f6c5dab024e708,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x622a2d0d440dd405ec6,0x1100102111100,[.raw 2 0x17df55f 16 0x12c020c020306013f013b0130020308]⟩,⟨2,0x1ff271a006f8acdeadcc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x26472a6f317c35cb3918,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,0x50c2a2aa483653622c9a,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,0x233d09fe4ae223e6d12a,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d020c04013a020104]⟩,⟨2,0xb4ca1fac7a0b701e3e2,0x110121001100,[.raw 2 0x35ddf5f 18 0x13f013b01390132013004030c0138020104]⟩,⟨2,0xe6d43a79cd270ea2308,0x1001210100100,[.raw 2 0x1f777df 14 0x13b0132013006012f0203020106]⟩,⟨2,0x3c15fcefcdfb425a1e,0x1001210100110,[.raw 2 0x1f777d7 14 0x13b01320130020108012f020304]⟩,⟨2,0x29bfa5331ec0db5677fe,0x1001210101100,[.raw 2 0x1f7775f 14 0x13b01320130020308012f020104]⟩,⟨2,0x39107d4a32093cd54e3a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,0x2e7afcc1bb534178ef6,0x1101210000,[.raw 2 0x3f5ddff 31 0x13b02193f0f3605320a2f142304210c1a061604120810020f040e1e0c2d1b]⟩,⟨2,0xf54deb1e67485485330,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x3b892e921b3869d7e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x20091e7b1fc170b7e90a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0xda7b2ffe2007383a424,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013b020304]⟩,⟨2,0x21ad212330364b03e5b4,0x1110010201111,[.raw 2 0x15f7f55 31 0x193f0f3605320a2f142304210c1a061604120810020f040e1e0c2d1b013b02]⟩,⟨2,0x1c82473a98c4c2a6a63c,0x1110210001111,[.raw 2 0x15f7f55 27 0x53f0f320f30052f0a240221041d021a02100a0c1e031417013b02]⟩,⟨2,0x1a85b4d5aa9c2be3faae,0x110201010011,[.raw 2 0x35fddf5 14 0x12f020104013b01320130020308]⟩,⟨2,0xcc90126d2314d3c2cbe,0x110021000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x770ba7b7c8e2e66a5bc,0x110021001011,[.raw 2 0x35fdf75 23 0x13f020304053b0538053305321e30192c012916183c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17261.length) := [(0x253acc80bee4072d481a0,1,17),(0x75101ff3ad0884a4b118,1,26),(0x381fa5553b3ad406f78,3,40),(0xa56a8ae55dd7b21ee764,12,18),(0x25b106a92ae1d7691d58c,13,46),(0x20375c1a4c56d0bf2b0f6,13,50),(0x2538797b9fe3f8ef44c14,13,62),(0xa2c29195267467acc2e8,14,48),(0x119e6736b475ef4d54bb4,15,36),(0x7ef28b35547a5911134,15,50),(0x50074dab18cd74a7c45c,16,46),(0x2e8d0715af06ac2dae8,17,17),(0xfb942671d9cfa546c2c,18,29),(0x40c1ab330dcd01c337fc,18,55),(0x90b10ae440a13970ed8c,18,58),(0x2f4f20805fd6235cfd28,19,29),(0x2b5c74670dac8365c41c,20,46),(0x90b2027ee265f64f4bee,20,50),(0x1491a9b29da001f56d60,20,62),(0x19ab95c3229b87e9eb44,20,63),(0x6000e14d681a998d508,21,63),(0x2a01c955a343b5112f24,22,62),(0xfab8ae212ca15630aeb0,22,63),(0xdc29f7bc47deba966fcc,23,54),(0x7e4d1e30a2f9ee774110,24,46),(0x875d927f85e5879a376c,24,52),(0xb620e8e02818ef8198,26,26),(0x6abb73e7ce6233cab332,26,46),(0x22420651d122d45f2e37c,26,50),(0x83dc100934ef5238de12,26,62),(0x31f40c1d4712787f08ba6,29,63),(0x144c304d57d86ee25c9ea,30,54),(0x349c1abfd4aee7bc12c,31,48),(0x112e259a3ee35ff9d4f7e,31,54),(0x1108737fe2f9ea77277d6,32,50),(0x14c8576f6e299b8fac90,33,33),(0xd583f03867c5de87e5cc,33,36),(0x137b819cb7faaa837253c,33,51),(0x23ba5dce20a7259826ea,35,39),(0x2e830c043c4cbd99dfce0,36,36),(0x156f8a5c74f0508432b86,36,47),(0x1dde62a6dc0693d320266,36,61),(0x2d0c9c8ee00ceee78590,38,54),(0x1835515e71a89f1ff444,38,63),(0x461c691ca0f2cf3627,39,39),(0x2ae6e7f3aacb377be31a,39,48),(0xfc7e6326837661ae5c3,39,57),(0x18c16b9eb26167fa35f7,39,59),(0x16b07f9747690f81b22d,39,62),(0x2828bf6c176b5e84140,40,52),(0xf9643eff7810a359ba0,40,62),(0x1118bedc461f5c6ad1b,41,63),(0xfd0c150cd45aece1fa6,42,54),(0x119778218d92c073b78ae,43,43),(0x3e166d5fe4744548ecfb,43,48),(0x19c891af90b58c388b942,46,60),(0x3d80a7bd67006b135ecf5,59,59),(0xc7a50739fe10312201e9,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17261

namespace W113Vega13.C00.N17263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4eddfcaaa819e1f8aa,0x2100100111100,[.raw 2 0x37df55f 10 0x140013a013206012b02]⟩,⟨2,0x6259a64ce4cff40bf0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb9926086a5f395d800,0x120100111100,[.raw 2 0x37df55f 23 0x540053c053a0f3605330220021d021a040f1913012b02]⟩,⟨2,0x8061b6fdc4106598d0,0x1100100121100,[.raw 2 0x17df75f 14 0x140013a013206013c0133012b06]⟩,⟨2,0xc94908b5ea09e6c6f4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x58a74f27bd02225708,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013b01320130020302010a]⟩,⟨2,0x16abb4f2c970d6578e,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,0x8dc7522ffe188dcb96,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13b0201300224020b020308]⟩,⟨2,0x4195e9400a33733c20,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02012d0222020c020308]⟩,⟨2,0x603d222b33b07fac08,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13b020130020b020306]⟩,⟨2,0x759c5911e39ead7546,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,0x80a9fcfcaaaaccdb4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x12f1103d06b1d5ff672,0x1001010210001,[.raw 2 0x1f77dfd 31 0x1380205400a3b0f36052d052b01270a241e230821021f02130a030a01231b]⟩,⟨2,0x12049fac781efaf7f4,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0x463a46299a1d9b3774,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x140013b013a013201300a012d020304]⟩,⟨2,0x442209d07877018696,0x1001210101110,[.raw 2 0x1f77757 14 0x13b01320130020302010a012f02]⟩,⟨2,0x4655159224257c12a2,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b020140013a013206]⟩,⟨2,0x103e57db93c714be266,0x20110101100,[.raw 2 0x3fd775f 12 0x13d020140013a012b020b08]⟩,⟨2,0x487bab55a1a6e87608,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,0xf20bbeba9a6742a85a,0x1000110121100,[.raw 2 0x1fd775f 19 0x140013e013d013901380132020d013a020104]⟩,⟨2,0x445184d603101483be,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xa38ab314e656566a5e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x84abc923186a0f732,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x63e4824362c76b9a64,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013f02]⟩,⟨2,0x1fd2e17831db89e4d0,0x1021011010011,[.raw 2 0x1f75df5 31 0x182403739018235373001822b032908211619081808153c0d02cf17013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17263.length) := [(0x604e4dd9c49e38fbc04,1,49),(0x1adedda0ede1e53b2ea,1,51),(0x6211e8227e53d0a548,3,38),(0x30f1bb21c827b4ce57e,13,62),(0x7ca8b53997102b34c6,14,50),(0x17f6e1c9730fd043640,14,62),(0x766657feb8675fec894,15,54),(0x80845edb8a9d5a802c,15,64),(0x252723d747265abed2a,16,46),(0x1a1235474b0cffcca6a,16,59),(0x3a50fefe334d3c605b4,16,62),(0x6248329b70d4f13a8e,17,62),(0xbc1d36ef1ad41e3914,18,57),(0x327d2bba4bb45feec92,18,60),(0x19054e8d087ab0ad804,19,64),(0x72caad4b7bc91d9d92,22,60),(0xb999349bfc5be8dbb0,22,62),(0x72a8eb0fbaf5ae337b4,24,35),(0x111243288215d891f74,24,46),(0xa783190ed324f8b688,24,54),(0x2cb688dbc7a954bfd8a,24,64),(0x29805a8d11bc01b6f16,25,60),(0x6cf729907e48adc917a,26,50),(0x257f4b817c9025f7b7c,26,64),(0x31c6b362adbaa03888,28,64),(0x2cf4712a3505fea85c,29,49),(0x6de6dc86babb2a250aa,29,58),(0xc9e43da910141eb4f0,29,59),(0x595fef0fddaae0df69e,29,64),(0x4388bc6d85e31e2e84c,30,54),(0x277461ad702e34c8190,30,64),(0xd0e6c89e8e55561974,31,36),(0x17c33d803dbf4bb4fa6,31,45),(0x28e75f8b25efbe8952a,32,54),(0x205e342803c563a35b4,32,59),(0x48f71537e84a4d39456,32,62),(0x20270853ace39a7f5d0,32,64),(0xb2035ceccc337152a6,33,50),(0x7c90cf082f3690d25c,33,64),(0x1320545b7357b26902d4,35,48),(0x4ecac1252c6e126d7c0,36,36),(0xa2a0855d57efd8c0706,36,47),(0xa02fe1745e7ece2fde2,36,60),(0x79c6a98e376760fe002,36,61),(0x1868a372d1936027d9,38,62),(0x22b99cefa54045fdd,39,39),(0x3017f574a626e36150,39,46),(0x59a0e433074f3336d,39,62),(0x8fa0488650207d0fe,41,64),(0x57077f4ecc428e8376a,43,57),(0x88f0924ef21d3d6f610,43,61),(0x2f7df56e251dc3b5551,44,54),(0x16d2f99a80cb3c3545c,45,46),(0x12de189494646805f6,46,50),(0x5f9ffc3d365e69623ef,46,57),(0x55a5d20aee18f9f9875,46,60),(0x4ce8b3facec2b977987,46,61),(0x1460ac0f728bbbf68da,48,50),(0x4d4cf31955184936c97,49,54),(0x15dfaa981071a224787,49,59),(0x12073a9aea0b2d5ed853,50,57),(0x14214e6d32f67a6fafb,50,58),(0x172d86250296749db55,51,59),(0x1da3dabbdb9124636a3,54,60),(0x3a141922d6910c1e8e,56,60),(0x52c52b2a7668da20f9f,59,59),(0x3a0c0fd6c97885718a6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17263

namespace W113Vega13.C00.N17265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,19098,0x1001010101112,[.raw 2 0x1f77757 12 0x13e0136012e020c08012f02]⟩,⟨2,2745,0x110121001110,[.raw 2 0x35ddf57 14 0x141013e013b0136012d0a013802]⟩,⟨2,0x1b7f5,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x138020141013e013b0136012d0a]⟩,⟨2,56148,0x1001010120001,[.raw 2 0x1f777fd 10 0x13802013e0136013306]⟩,⟨2,65128,0x100102111100,[.raw 2 0x37df55f 10 0x13e0136012c06012b02]⟩,⟨2,73595,0x1001210101110,[.raw 2 0x1f77757 10 0x1410134012e06012f02]⟩,⟨2,39794,0x110101021110,[.raw 2 0x35ddf57 10 0x13e0136013306013802]⟩,⟨2,86583,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e0136012e020c08]⟩,⟨2,70891,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,68561,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13f020140020104]⟩,⟨2,22801,0x1001210101100,[.raw 2 0x1f7775f 16 0x13e013b0136013201300a012f020104]⟩,⟨2,54443,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,17045,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c04013e013b013606]⟩,⟨2,0x1c62a,0x1110210001111,[.raw 2 0x15f7f55 8 0x141020004013b02]⟩,⟨2,36599,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1d2b1,0x110101021100,[.raw 2 0x35ddf5f 12 0x13e01390136060138020104]⟩,⟨2,38201,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1380201360206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17265.length) := [(4505,0,0),(8248,0,1),(8132,0,2),(8305,0,3),(8936,0,4),(8014,0,5),(8594,0,6),(8310,0,7),(8662,0,8),(7998,0,9),(8405,0,10),(8406,0,11),(8184,0,12),(4272,1,1),(8504,1,2),(8463,1,3),(8232,1,4),(8696,1,5),(8304,1,6),(8512,1,7),(8302,1,8),(8662,1,9),(8431,1,10),(8476,1,11),(8554,1,12),(0x95e5a,1,17),(0x37523,1,51),(0x17f62b,1,57),(0x3f19a,1,58),(0x2be26,1,59),(0xad5be,1,65),(4412,2,2),(8529,2,3),(8298,2,4),(8516,2,5),(8566,2,6),(8368,2,7),(8344,2,8),(8636,2,9),(8503,2,10),(8352,2,11),(8568,2,12),(4248,3,3),(8313,3,4),(8467,3,5),(8447,3,6),(8515,3,7),(8503,3,8),(8479,3,9),(8508,3,10),(8505,3,11),(8521,3,12),(2174,3,38),(1696,3,40),(0x9007a,3,52),(0x1d789,3,53),(0x143fde,3,56),(0x9f92b,3,58),(0x49c65a,3,65),(4557,4,4),(7918,4,5),(8788,4,6),(8280,4,7),(8738,4,8),(7758,4,9),(8353,4,10),(8364,4,11),(8290,4,12),(4928,5,5),(7294,5,6),(8646,5,7),(7460,5,8),(9734,5,9),(8093,5,10),(8312,5,11),(8838,5,12),(4756,6,6),(8328,6,7),(9298,6,8),(7330,6,9),(8779,6,10),(8606,6,11),(8252,6,12),(0x2895d,6,65),(4245,7,7),(8414,7,8),(8610,7,9),(8417,7,10),(8524,7,11),(8516,7,12),(4664,8,8),(7374,8,9),(8725,8,10),(8702,8,11),(8254,8,12),(4989,9,9),(8249,9,10),(8206,9,11),(8652,9,12),(4325,10,10),(8563,10,11),(8351,10,12),(4289,11,11),(8434,11,12),(4321,12,12),(0xb5c8e,12,57),(0x2077be,12,62),(0x59c708,12,65),(43076,13,62),(0x1bad5,15,54),(0x416b0,15,62),(13188,19,58),(17273,19,65),(0x39bc1,24,54),(0x23d78,24,62),(0x232c3,29,58),(74517,31,54),(0xbaf8d,32,54),(16302,33,54),(0x51e0d,33,65),(64173,35,39),(0x4b715,35,43),(0x241ced,35,46),(89324,35,48),(0x10a027,35,50),(0x87169,35,59),(0x1aff79,35,62),(0x1117a5,36,54),(0x6229e,36,58),(0x31be3,36,60),(0x95351,36,65),(53716,38,54),(338,39,39),(31306,39,59),(43354,39,65),(0x6f88a,43,46),(0x7119f,43,57),(40438,43,60),(0xdeb9d,43,64),(0x12038c,43,65),(0x5e29a,45,65),(0x22381,46,60),(0x30ca90,46,65),(0x74e14,48,50),(0xa4084,48,59),(12518,50,54),(0xbbe55,50,56),(0x84763,50,57),(0x22ac3,50,60),(0x381da,50,61),(0x97235,50,63),(5029,53,54),(0xd66ad,54,57),(0x911d2,54,62),(85675,55,59),(0x8732b,55,62),(0xbfd7f,56,62),(0xe10b6,59,59),(37929,59,63),(0x1c5e2,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(728,![17,-1,-40,0,1,11,-21,11,13,-10,-6,15,-3]),(629,![6,3,11,0,14,-13,-5,-20,5,20,-21,40,4]),(11734,![2,-1,-1,0,-3,-3,0,0,0,4,3,0,-4]),(78,![17,-5,-13,0,-29,-29,1,-1,0,40,28,0,-37]),(666,![11,-6,-3,0,15,-39,33,-4,30,-40,9,6,-8])]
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
theorem conclusion : AffineWireTree.Solves t17265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17265

namespace W113Vega13.C00.N17266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x101f0b0,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x911e98a,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,0x4cbc6d3,0x1001010120001,[.raw 2 0x1f777fd 10 0x13802013e0136013306]⟩,⟨2,0x2c81377,0x1001210101100,[.raw 2 0x1f7775f 16 0x13e013b0136013201300a012f020104]⟩,⟨2,0x1cd7388,0x1001210101110,[.raw 2 0x1f77757 16 0x13e013b01360132013002010c012f02]⟩,⟨2,0x96798a5,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e0136012e020c08]⟩,⟨2,0x1edcd4b,0x110201010001,[.raw 2 0x35fddfd 16 0x12f02013e013b01360132013002010c]⟩,⟨2,0x403f3f,0x110201010011,[.raw 2 0x35fddf5 16 0x12f020104013e013b0136013201300a]⟩,⟨2,0x26c6b24,0x100102111100,[.raw 2 0x37df55f 10 0x13e0136012c06012b02]⟩,⟨2,0x101cae0,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0x352245c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13f020140020104]⟩,⟨2,0x4aae19c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x1284b30,0x112011000011,[.raw 2 0x35f5ff5 8 0x140020104013f02]⟩,⟨2,0xe5e506,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013e0136012c06]⟩,⟨2,0x122c705,0x1101210000,[.raw 2 0x3f5ddff 14 0x13b02013e0136012d0222020c0a]⟩,⟨2,0x16c0820,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xb9bb92,0x110012001111,[.raw 2 0x35f7f55 10 0x13e0136012d06013702]⟩,⟨2,0x1b98542,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13702013e0136012d06]⟩,⟨2,0xa0861f,0x1110210001111,[.raw 2 0x15f7f55 14 0x13e013601300224020b0a013b02]⟩,⟨2,0x264e3d5,0x1001010210001,[.raw 2 0x1f77dfd 21 0x1380205410f3601270a240a23082104190a011911]⟩,⟨2,0xff261e,0x1001010101112,[.raw 2 0x1f77757 12 0x13e0136012e020c08012f02]⟩,⟨2,0x115d5c3,0x1001010100211,[.raw 2 0x1f777f5 12 0x12e020c04013e0139013606]⟩,⟨2,0x4cf4cb,0x1001010101211,[.raw 2 0x1f77775 12 0x13e0136012e020c08013902]⟩,⟨2,0x1ec5399,0x121001010011,[.raw 2 0x377ddf5 10 0x13a020104013d020c04]⟩,⟨2,0xafbbb9,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a020c020106013d02]⟩,⟨2,0x6db186,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13b02013e01360130020b08]⟩,⟨2,0x1a36521,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13b02013e013601300224020b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17266.length) := [(0x6e4c8,0,0),(0xdc9d0,0,1),(0xdcb6c,0,2),(0xdc88a,0,3),(0xdcaaf,0,4),(0xdca78,0,5),(0xdc896,0,6),(0xdc8cc,0,7),(0xdc998,0,8),(0xdc866,0,9),(0xdc806,0,10),(0xdc67c,0,11),(0xdc7d1,0,12),(0x6e425,1,1),(0xdc980,1,2),(0xdc978,1,3),(0xdc83d,1,4),(0xdc7bc,1,5),(0xdca52,1,6),(0xdca4a,1,7),(0xdc8c8,1,8),(0xdc90c,1,9),(0xdcab8,1,10),(0xdc9b8,1,11),(0xdc865,1,12),(0xdaa4394,1,29),(0x296f5761,1,51),(0xcac89d3,1,52),(0x112e9e24f,1,57),(0x784b3551,1,59),(0x60b31085,1,63),(0x6e573,2,2),(0xdc7b0,2,3),(0xdc9c7,2,4),(0xdc9f6,2,5),(0xdc87e,2,6),(0xdc626,2,7),(0xdc82c,2,8),(0xdcb36,2,9),(0xdc788,2,10),(0xdcb1e,2,11),(0xdcaf5,2,12),(0x6e59e,3,3),(0xdc9f3,3,4),(0xdcb18,3,5),(0xdc8ac,3,6),(0xdc9b4,3,7),(0xdcb84,3,8),(0xdc7ac,3,9),(0xdc856,3,10),(0xdc882,3,11),(0xdca83,3,12),(0x371c975e,3,44),(0x6e2ca,4,4),(0xdc9df,4,5),(0xdc93d,4,6),(0xdcc7b,4,7),(0xdc8cf,4,8),(0xdc80d,4,9),(0xdcab5,4,10),(0xdc605,4,11),(0xdc88c,4,12),(0x85cfe420,4,50),(0x6e10f,5,5),(0xdcd3c,5,6),(0xdc9c8,5,7),(0xdcaba,5,8),(0xdc6fe,5,9),(0xdcba8,5,10),(0xdcebc,5,11),(0xdc881,5,12),(0x6e3ae,6,6),(0xdc874,6,7),(0xdc8c4,6,8),(0xdcaf6,6,9),(0xdc7f2,6,10),(0xdc77c,6,11),(0xdca99,6,12),(0x6e439,7,7),(0xdcaf4,7,8),(0xdc8ee,7,9),(0xdc7c8,7,10),(0xdcc50,7,11),(0xdc809,7,12),(0x6e5b2,8,8),(0xdc6e0,8,9),(0xdc8ba,8,10),(0xdc778,8,11),(0xdc9fd,8,12),(0x6e5dd,9,9),(0xdcb82,9,10),(0xdca4c,9,11),(0xdc9c7,9,12),(0x6e427,10,10),(0xdca4e,10,11),(0xdc975,10,12),(0x6df8f,11,11),(0xdc9f3,11,12),(0x6e69c,12,12),(0xc603fc,15,50),(0x1b7120a9,16,46),(0xf4da470,16,62),(0x891f8db,19,62),(0x10315ec4,20,50),(0xc78019,22,62),(0xd44a7a3,24,50),(0x116d36f,24,54),(0x1ec59142,24,65),(0x321024,26,39),(0xa8d99ed,26,54),(0x15d668cd,26,62),(0xd6f89d8,29,65),(0xe2d4e26,32,62),(0x10f5227f,33,62),(0x22fbb7ba,34,62),(0xaa1d8bf2,35,46),(0x169928db,35,48),(0x90c0420e,35,50),(0x12637915a,35,54),(0xb71be76,35,59),(0xcd019fff,35,62),(0x1811447a,36,51),(0x14871fa61,36,54),(0x43de1aca,36,57),(0x29c2f4cf,36,62),(0x1bd272bb,36,65),(0x217447,39,48),(0xbbc3d4a,43,57),(0x3f405d5,44,54),(0x61f3ead,46,48),(0x5cbbee3,46,60),(0x926288f,48,50),(0x177b093,50,51),(0x36f475fe,50,57),(0x573d836,50,61),(0x14bc7dbc,50,63),(0x2f456cfe,51,54),(0xb8df774,52,59),(0x7db9cdab,54,54),(0x5cd9101d,54,57),(0x2a43e330,54,59),(0x1b5548e,54,60),(0x5eabae62,54,62),(0x6e8e5d04,57,65),(0x5fea7bb,59,59),(0x1f624db0,59,65),(0x1286b45a,60,65),(0x71a8ad6,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x36b44,![0,2,-40,7,-11,15,-11,31,3,-9,9,-6,-27]),(0x5f531,![8,3,-20,3,6,0,-4,-13,3,10,-9,40,0]),(0xc5208,![40,0,12,-3,27,-11,-8,-1,17,-40,-24,-4,-26]),(0x5b71a,![15,-15,7,1,-20,-40,21,15,-9,-4,25,19,-12]),(0xaf122,![4,1,21,-1,40,-39,18,-31,14,-10,-11,39,5]),(0x705af,![39,-1,-40,-12,6,6,-19,9,0,-22,-7,26,-12]),(0x84e16,![17,2,16,-35,-14,-24,6,3,-40,28,22,10,-33])]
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
theorem conclusion : AffineWireTree.Solves t17266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17266

namespace W113Vega13.C00.N17268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x50531fb7008ec37330,0x110101001112,[.raw 2 0x35ddf57 12 0x23f013c012f012e08013802]⟩,⟨2,0x2b6ff90cb10ad4b24c,0x110201010001,[.raw 2 0x35fddfd 16 0x12f02013f013c013b0132013002010c]⟩,⟨2,0x6dc923cf3ec533e498,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013f013c012e020c08]⟩,⟨2,0x51fe991758b5b814c,0x100120111100,[.raw 2 0x37df55f 10 0x13c0133013206012b02]⟩,⟨2,0x8228cbee6b9b1a76a,0x1001210100110,[.raw 2 0x1f777d7 16 0x13b01320130020108013f013c012f06]⟩,⟨2,0x380dc123f15c799be4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x387e272c89ac6aa1d0,0x1001010110002,[.raw 2 0x1f775ff 12 0x13802023f013c012f012e08]⟩,⟨2,0x4958d6a6b665d244be,0x1001010111002,[.raw 2 0x1f7757f 12 0x13c020c04013f012f012e06]⟩,⟨2,0x57b882cda693084838,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,0x158aea6f64dd70d718,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x4d16d9630f2df5b9e2,0x1002110101100,[.raw 2 0x1fd775f 16 0x13f013c013b013201300a013a020104]⟩,⟨2,0xd1fe81f20149a8890,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d020c04013a020104]⟩,⟨2,0x13b94772a4818f73e,0x1001210100100,[.raw 2 0x1f777df 16 0x13b0132013006013f013c012f020108]⟩,⟨2,0xd7462f653fc312f5c,0x1101210000,[.raw 2 0x3f5ddff 14 0x13b02013f013c012d0222020c0a]⟩,⟨2,0x23ac075add96d9b6,0x110101201100,[.raw 2 0x35ddf5f 12 0x1360134012d060138020104]⟩,⟨2,0x11e23894243bff9696,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12d020c04013f013c013b06]⟩,⟨2,0x230c6997950ad8c958,0x1110210000111,[.raw 2 0x15f7fd5 16 0x1320130012f020108013f013c013b06]⟩,⟨2,0x198ca11f42d033648,0x1110010201111,[.raw 2 0x15f7f55 14 0x13f013c012d0222020c0a013b02]⟩,⟨2,0x84f077ab9368c4b0,0x1110210001111,[.raw 2 0x15f7f55 16 0x13f013c01320130012f02010c013b02]⟩,⟨2,0x22ce8805282be50e06,0x100102111100,[.raw 2 0x37df55f 10 0x13f013c012c06012b02]⟩,⟨2,0x47d489af5c369da76,0x1001011210001,[.raw 2 0x1f75dfd 12 0x1380134012d060136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17268.length) := [(0x12e54bfa898a3af51f4,1,17),(0x24b9574ca351ced5ee,3,38),(0x146122a83f0c91497e2,13,46),(0x3a32a2683cb91db45c,13,50),(0x1d235692a3c1aaea40,13,58),(0x31b12f8cdea118c03a,14,48),(0x7373f8c373d78ec9f4,15,63),(0x1698f54c1a44a4fc7a8,16,35),(0x1f73b25f995b3711a,16,45),(0x22a23d2aba57b4cede,16,46),(0xc799d8fc7035e7ed2,16,58),(0x1eb895a1be842c50fa,16,59),(0x3b3eeba56c6fb5bc88,17,50),(0x3b900627133db32a1a,18,57),(0x8d9ab1faf5a806432a,19,57),(0x27319723d229b3dda0,21,50),(0xcf88331a1738ac9bfe,22,50),(0x17e9ca6d4bd3e75fd8,22,60),(0x68080587ac96ac1670,24,35),(0x27d3e3ccdb792e7a6,24,44),(0xef1e21017fe1b78c16,24,46),(0xe8a44d5877e2a22e2e,24,54),(0x5fbbda5e9c99dae64a,24,59),(0x25b037f2f5249d1088a,24,63),(0x5ae0b1805682c28ff8,25,35),(0x80ea06e5e05804710e,25,60),(0x170156d0ea50056f48,26,26),(0x13ebd296e02059f667c,26,35),(0x829921f3adfd19d9f8,26,50),(0x9f0898aa1f72225098,26,60),(0x167fd0ae4361834064,28,50),(0x33b104d9f8888639c4,28,60),(0x191878a27186f7569a,29,57),(0x10bb6c496f283822514,29,58),(0xd723ae20512bcc9c5a,29,63),(0x1b04cc05945888b2be,30,60),(0xb1662ef80dcda4cd8,31,31),(0x18f526404ab4c9080c4,31,54),(0x51829cf91c4c0ba25c,31,57),(0x8564c5159fe8403c4a,31,63),(0x1ef3d2c5882abb6888,32,50),(0x6b062e856c30612058,32,59),(0x10524882a0d884f0110,32,60),(0x930e01eda3d3b7a25c,33,36),(0x824fbb33f9452354ce,33,50),(0x26e1a5114ea99e72ec,33,57),(0xc06682a50eaf8682c6,33,63),(0x1e592734b13277877c,35,39),(0x1583923a4059c3a475,38,50),(0x497bd6ebd98cf3f75,38,63),(0xd35d2f7f8e16f8ff5,39,43),(0x70118ae51f590bba2,39,46),(0x20c35fd2932300416,39,48),(0x9df53e705764b54b6,39,58),(0x458a9cf2beae565ea,39,63),(0x7c0ae7f40b3f1ed9f,41,50),(0x14d264ab4604fcde5,41,63),(0x214c2141775aca2a8ed,43,43),(0x129423c63da24168cb1,45,48),(0x2d5b1ac4851f4cc4f33,46,51),(0xd09ef2ee75308902,46,53),(0xb621e4554398869398,46,61),(0x70f42e4564474eff9b,47,47),(0x2a9c7fcde351412eef7,51,63),(0x430441e8e1711869a,53,54),(0x446d8e94672516c13a,54,59),(0x288bea75c8e12511588,54,61),(0x20737ceedaf95b6df45,59,59),(0x11a37b8d77132f96d7b,59,61),(0xe2f887e11627cc59b6,59,62),(0xdb1810705753f5afe,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17268

namespace W113Vega13.C00.N17270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x2d27d1c1433134554e80,0x110121000110,[.raw 2 0x35ddfd7 12 0x1400134012d060138020304]⟩,⟨2,0x1bac6871ff5f47c55d8,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,0x2a8823c4a31f29a0a6f0,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0x2bf3da0bcb174dea3be0,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c040139020304]⟩,⟨2,0x716e7ff0c8762068eac,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x49e5d016d288c9cb9cc,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1c16c9b6c89c249e0188,0x1001210100110,[.raw 2 0x1f777d7 21 0x1400137013401320130012e0201020f012f020304]⟩,⟨2,0x26ee031c9587984e4b0c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x1515d1f8aaac34af77dc,0x1021011001011,[.raw 2 0x1f75f75 12 0x12b02030401380136013306]⟩,⟨2,0xe57502784d9cee3dc80,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13b020130020b020306]⟩,⟨2,0x38a8585ce3229ae5f160,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,0x396de6ea0fef1d26b2d8,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13b0201300224020b020308]⟩,⟨2,0x1b681ad1e284397619f6,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x415228102128abc5b78a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3e6d87323bc60cf95880,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x353ebb60b517e0013f28,0x110210000111,[.raw 2 0x35f7fd5 8 0x140020004013402]⟩,⟨2,0x9db988e80ef2ea25e90,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x220a4740f4a09a718cdc,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,0xdce9a211138d83136c0,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d020c04013a020104]⟩,⟨2,0x201635cc144c70907050,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x954300e8c62f50d1328,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7638f98681548a1e804,0x1002110100100,[.raw 2 0x1fd77df 14 0x13b0132013006013a0203020106]⟩,⟨2,0xc8d6ce3d4bc04ffd750,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02014001340130022302030a]⟩,⟨2,0x406a94c94621b1d2e00,0x120101011001,[.raw 2 0x37ddd7d 14 0x12f020304014001340130022308]⟩,⟨2,0x3019463b6ac892290078,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x12b38ffddaef5531740,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12d0222020c06013b020304]⟩,⟨2,0x40b2031784b648b18128,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x1380201400134012d020308]⟩,⟨2,0x928574958b2183c218,0x110101011200,[.raw 2 0x35ddd7f 10 0x139020304012e020c04]⟩,⟨2,0x4bb61517d796eeb1451e,0x110101020100,[.raw 2 0x35ddfdf 10 0x1390201380203020106]⟩,⟨2,0x309e935c2e1b2baa676a,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0xca6ee82c42c00c73bb0,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,0xbf41a843fb937891d80,0x1110101020110,[.raw 2 0x15ddfd7 8 0x133020c04013c02]⟩,⟨2,0x6cd72bda28af26e8d08,0x1001010210011,[.raw 2 0x1f77df5 12 0x13802010401360134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17270.length) := [(0x2f85cf4e19f6e974cdd70,1,17),(0x152ee874488518d3f56e0,1,19),(0x3d1def1020f82bbfc08,3,40),(0x817a21cb550e697a1d4,3,41),(0x159458783f08477764660,12,17),(0x87b377795556e6641bd0,12,18),(0x13b87debde398c9bb48,14,48),(0xe686b655c2fbfeb8c7c0,14,58),(0x539cf57a15fb20533770,14,64),(0xbab2c8e72f8943f829f0,15,36),(0x1144e9195658ab00fb60,17,17),(0x615a7bd70b2fe9eb6a08,19,58),(0x287e7debd4cef948cc60,20,35),(0x33542a5d489d502a0b58,20,50),(0x118bdaa153fc32d4eace8,21,64),(0x16d693f5156cc37f74c80,24,35),(0x2558a3ec9498595685f8,24,50),(0x13eb96646a3e4bd5f16a8,24,62),(0x9a50e5403ae93b8ed2d8,25,63),(0xb36bff9afcecf9e67d80,25,64),(0x23ec40fd18066f5debd0,26,26),(0xaf5ad2a4fe75a7cf6cd0,26,35),(0x11ee6c7166efe3bd289f8,26,50),(0x172ed271c8250663b0320,26,64),(0x481fe04dab94adb9d6c8,29,58),(0xb71918a7d047cdddba28,31,54),(0x1d294771dd0c75e04710,31,58),(0xd056284bfdbd889ac110,31,64),(0xf21f108709d3f5988ab0,32,54),(0x3816f9d84e38d61b90f8,33,54),(0x8c88e97c10ddcfae14e0,33,57),(0x11dae5f18c5643c85700,33,58),(0xed4a6f5229f9995f7268,33,64),(0x472eec47952a3fe102bb8,36,47),(0x619d7395b9e8d609e8,39,39),(0x50841dc70ba15188bb4,39,43),(0x7ce2f49f0c623a176f0,39,48),(0x49131814f614e707e38,39,51),(0xe2437383abac489eb2a,39,54),(0x97256a15f668c10a070,39,57),(0x843ef5334846a44fa50,39,59),(0x111d16628f55e5107586,39,62),(0x77e8c96ba7ecbb5f9c0,40,59),(0xe4d10a28d82a0413a84,42,64),(0x1f3ed9cd63e2b62cf93d4,43,43),(0x149c738d70e19c611804,44,51),(0x2d11bf4f863bd8a06df64,44,54),(0x1af422053fe59adfdcf34,45,64),(0x1ef8a4364bd315170b580,48,50),(0x26499eba9fe1d823cc38,50,54),(0x8e84b6e36c5900e37817,54,57),(0x1b189f6dc6dd39cab5124,54,61),(0x1bb001350de4c5677a910,55,59),(0xd378e20694485bd5418,56,63),(0x1841ded04d260fbf8fe71,57,62),(0xb7cd21d52e69cb288388,59,59),(0xf07ead19f17c14933911,60,60),(0x10005f9958e50a441af0,61,61),(0x34795238d62e53c85df3,63,63)]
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
theorem conclusion : AffineWireTree.Solves t17270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17270

namespace W113Vega13.C00.N17272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,38564,0x120100110100,[.raw 2 0x37df5df 10 0x139022204012b020304]⟩,⟨2,42586,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,5163,0x120100111100,[.raw 2 0x37df55f 15 0x141013c01360133020a020b012b02]⟩,⟨2,37684,0x2100100111100,[.raw 2 0x37df55f 6 0x14102012b02]⟩,⟨2,5826,0x1100100121100,[.raw 2 0x17df75f 10 0x14102013c0133012b06]⟩,⟨2,30096,0x1100100111200,[.raw 2 0x17df57f 12 0x141020139012e012b020308]⟩,⟨2,53399,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014102]⟩,⟨2,51893,0x1001210101100,[.raw 2 0x1f7775f 14 0x13b01320130020308012f020104]⟩,⟨2,11995,0x1001210101110,[.raw 2 0x1f77757 14 0x13b01320130020302010a012f02]⟩,⟨2,94967,0x110101010002,[.raw 2 0x35dddff 17 0x12f02014001320130012e02030201020d]⟩,⟨2,2399,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,24771,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,63925,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,83293,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,58716,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,28541,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x141013b013006012d020304]⟩,⟨2,29463,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013b01320130020302010a]⟩,⟨2,24455,0x110201010011,[.raw 2 0x35fddf5 14 0x12f020104013b01320130020308]⟩,⟨2,29297,0x1001010210001,[.raw 2 0x1f77dfd 27 0x138020540053e053b0a3601270a2414230821021f021914011e17]⟩,⟨2,5576,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,23386,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13b0201300224020b020308]⟩,⟨2,9693,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c040139020304]⟩,⟨2,2655,0x1001010101211,[.raw 2 0x1f77775 17 0x14001320130012e02030201020d013902]⟩,⟨2,12577,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,46246,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,75237,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,66473,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x140020f3f053e0a3b0a33052e0a2d021d021b10102313]⟩,⟨2,20397,0x1001001211011,[.raw 2 0x1f7dd75 37 0x14002010401e13f01c83e643d0196397d32322d192b022903270a1f141b3c10140d03c21b]⟩,⟨2,20727,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17272.length) := [(1164,0,0),(2443,0,1),(2253,0,2),(2202,0,3),(3196,0,4),(1030,0,5),(2785,0,6),(1133,0,7),(2667,0,8),(2050,0,9),(2057,0,10),(3424,0,11),(2088,0,12),(537,1,1),(1942,1,2),(2210,1,3),(2077,1,4),(2183,1,5),(2142,1,6),(2050,1,7),(2542,1,8),(1733,1,9),(2608,1,10),(2151,1,11),(1267,1,12),(40985,1,51),(0x2d0355,1,57),(0xb7caa,1,59),(0x62aad,1,65),(1042,2,2),(2144,2,3),(2003,2,4),(2549,2,5),(2040,2,6),(2478,2,7),(2206,2,8),(1981,2,9),(2094,2,10),(1825,2,11),(1909,2,12),(1070,3,3),(2136,3,4),(2154,3,5),(2239,3,6),(2184,3,7),(2157,3,8),(2234,3,9),(2180,3,10),(2169,3,11),(2205,3,12),(0x11accd,3,16),(0x289785,3,35),(0x1b08c2,3,36),(0x96a64,3,56),(0xb9e5f,3,61),(0x67fec,3,62),(86472,3,63),(0x2c2ece,3,65),(1700,4,4),(766,4,5),(2505,4,6),(1511,4,7),(2335,4,8),(1754,4,9),(2051,4,10),(3602,4,11),(1544,4,12),(0x51d50,4,59),(1722,5,5),(1279,5,6),(2553,5,7),(1719,5,8),(2976,5,9),(2785,5,10),(1466,5,11),(2612,5,12),(1547,6,6),(2208,6,7),(2402,6,8),(1653,6,9),(2166,6,10),(2135,6,11),(2035,6,12),(925,7,7),(2196,7,8),(2857,7,9),(2606,7,10),(2059,7,11),(2631,7,12),(1313,8,8),(1433,8,9),(2274,8,10),(2249,8,11),(1387,8,12),(1326,9,9),(1969,9,10),(1454,9,11),(2988,9,12),(866,10,10),(1321,10,11),(2453,10,12),(1511,11,11),(1550,11,12),(1280,12,12),(0x277e3,16,46),(0x53364,24,50),(0x225ef,24,62),(10609,25,59),(24349,32,59),(0x23347,34,59),(0x10715a,35,36),(0x1cec7,35,43),(0x69a45,35,46),(0xff193,35,48),(0x102908,35,50),(34465,35,59),(0x148fe2,36,54),(0x2fc89,36,57),(44957,36,59),(0x5e098,36,65),(12882,39,62),(0x25a19,43,57),(0x25691,43,63),(0x74f27,46,57),(0x2648f,46,61),(0x5b33f,47,59),(0x13d932,48,50),(0x36e84,50,51),(0x608c6,50,54),(0x119908,50,57),(0xda712,50,60),(0x92d6c,50,65),(0xc97af,51,54),(0x8b05c,51,62),(0x2abce,54,57),(21823,54,60),(0x294a7,54,61),(0x50778,55,59),(0x5dc2c,59,60),(0x3b3bf,59,63),(0x2e8d9,59,64),(0x8152c,59,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1187,![24,-8,-10,0,12,-40,36,-21,23,-26,20,4,-9]),(138,![15,-8,-21,0,-5,29,-40,23,0,-10,-1,-27,-6]),(1073,![26,-12,-13,0,40,-3,-24,-19,-10,0,-22,36,7]),(191,![5,-19,-13,0,-4,-4,14,17,-39,40,-6,-14,37]),(235,![16,-8,-14,0,-12,22,-11,27,3,-25,2,-40,-5]),(568,![23,8,-10,0,40,-2,-1,-7,6,-29,-30,9,19]),(986,![18,-40,-6,0,1,-17,0,-16,14,-21,25,13,-20]),(253,![27,3,-2,0,40,-37,15,-11,6,-15,-17,35,-16]),(421,![37,-21,-20,0,10,16,-18,40,-26,-3,-28,-19,-13]),(569,![10,-40,-16,0,-15,-21,23,-4,-12,16,35,-2,-16]),(1432,![22,40,15,0,-25,-28,-1,28,-26,-7,21,4,11])]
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
theorem conclusion : AffineWireTree.Solves t17272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17272

namespace W113Vega13.C00.N17273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,19686,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404014102]⟩,⟨2,0x20321,0x110101010002,[.raw 2 0x35dddff 17 0x12f02014001320130012e02030201020d]⟩,⟨2,17183,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,45376,0x110201010011,[.raw 2 0x35fddf5 14 0x12f020104013b01320130020308]⟩,⟨2,35828,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,36820,0x1001210101100,[.raw 2 0x1f7775f 14 0x13b01320130020308012f020104]⟩,⟨2,17674,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,75633,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,4361,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040141020304]⟩,⟨2,64851,0x1100102111100,[.raw 2 0x17df55f 10 0x1400133013206014102]⟩,⟨2,2513,0x11012000011,[.raw 2 0x3d77ff5 10 0x1410201400133013206]⟩,⟨2,46946,0x20110101100,[.raw 2 0x3fd775f 10 0x13d02013a020c020106]⟩,⟨2,0x19533,0x11021000011,[.raw 2 0x3d7dff5 8 0x141020132020404]⟩,⟨2,2013,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,14493,0x1001010210011,[.raw 2 0x1f77df5 27 0x13802010419400a3e053b053914360a2d01270a240620061f3215]⟩,⟨2,14457,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040139020304]⟩,⟨2,54835,0x1002110101100,[.raw 2 0x1fd775f 14 0x13b01320130020308013a020104]⟩,⟨2,20203,0x110110200100,[.raw 2 0x35d7fdf 30 0x2341553f553e193d3c393c32192d012901260a1b221001c3170140020104]⟩,⟨2,32366,0x110110200110,[.raw 2 0x35d7fd7 31 0x324101af3f643e01c83319321931642e032902271e1f018210039017014002]⟩,⟨2,14687,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13b020130020b020306]⟩,⟨2,5955,0x2101111000,[.raw 2 0x3fdd57f 10 0x13b0203040130020b04]⟩,⟨2,45794,0x21011000011,[.raw 2 0x3f75ff5 10 0x141020136020c020406]⟩,⟨2,135,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,38811,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,46801,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,10415,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,7062,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1300224020b06013b020304]⟩,⟨2,232,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013b02]⟩,⟨2,15619,0x20110101110,[.raw 2 0x3fd7757 10 0x13d020104013a020c04]⟩,⟨2,73648,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c040139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17273.length) := [(5528,0,0),(10863,0,1),(10540,0,2),(10870,0,3),(11079,0,4),(10717,0,5),(11114,0,6),(10257,0,7),(10729,0,8),(11095,0,9),(10318,0,10),(11592,0,11),(10891,0,12),(5287,1,1),(10386,1,2),(10762,1,3),(10341,1,4),(10499,1,5),(11171,1,6),(10865,1,7),(10913,1,8),(10587,1,9),(11213,1,10),(10977,1,11),(10715,1,12),(0x50e1a,1,17),(31639,1,24),(93206,1,29),(89418,1,33),(97162,1,44),(0x4c984,1,51),(0x1c8add,1,57),(5247,2,2),(11245,2,3),(10491,2,4),(10766,2,5),(11454,2,6),(10481,2,7),(10656,2,8),(10409,2,9),(11704,2,10),(10536,2,11),(11231,2,12),(6091,3,3),(11414,3,4),(10966,3,5),(10597,3,6),(10275,3,7),(10210,3,8),(10847,3,9),(10449,3,10),(11267,3,11),(11253,3,12),(0x26dde,3,16),(0x902a5,3,32),(0x62d35,3,35),(0x239b26,3,36),(0x75daa,3,44),(0x1d48e8,3,62),(5038,4,4),(10347,4,5),(10991,4,6),(11144,4,7),(10851,4,8),(10414,4,9),(11341,4,10),(11269,4,11),(10556,4,12),(0x147c23,4,50),(5237,5,5),(11099,5,6),(10965,5,7),(11099,5,8),(10300,5,9),(11301,5,10),(10731,5,11),(10911,5,12),(4697,6,6),(11581,6,7),(10055,6,8),(11415,6,9),(10116,6,10),(10422,6,11),(9857,6,12),(5009,7,7),(11333,7,8),(10596,7,9),(10805,7,10),(10503,7,11),(11600,7,12),(5940,8,8),(10356,8,9),(10151,8,10),(10499,8,11),(10555,8,12),(5543,9,9),(11237,9,10),(11385,9,11),(10480,9,12),(5278,10,10),(9706,10,11),(10857,10,12),(6197,11,11),(10371,11,12),(5163,12,12),(99060,13,46),(0x20b48,16,46),(18741,24,35),(0xa24f0,24,50),(0x40a2f,24,64),(88570,24,65),(38590,26,50),(12216,32,50),(0x42635,35,36),(0x181d40,35,48),(0x2763d4,35,50),(0x7ea26,35,52),(0x52c3a,36,47),(35264,36,51),(0x21a0ef,36,54),(0x101725,36,57),(0x69460,36,58),(0x39283,36,60),(3319,39,46),(28922,39,54),(0x37228,45,48),(0x26e53,46,51),(0x14afa6,48,50),(0x891b3,50,51),(68560,50,52),(0x25ebf,50,53),(0xf81a7,50,54),(0x5cedd,50,58),(0x32ba8,51,62),(15240,52,62),(51988,54,57),(0x12c8c6,57,62),(0x5e5d9,57,64),(0x5a491,59,59),(0x9a233,59,62),(63315,59,63),(0x6890d,59,64),(0x63aa1,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(645,![20,2,-17,0,3,-6,1,-5,7,9,-23,40,-10]),(200,![5,-2,-40,0,3,27,-16,8,8,-14,-1,-15,-7]),(379,![7,13,25,0,14,11,-40,16,-21,17,-24,-9,-19]),(124,![16,-13,-4,0,-40,-22,-7,35,-10,-3,29,5,-37]),(21282,![4,0,-2,0,4,-4,-3,1,3,1,-4,4,-4]),(0x21811,![0,0,1,0,0,-4,3,-2,2,-1,2,2,1]),(35545,![2,0,2,1,-1,-1,-3,2,0,-4,2,0,-1]),(1015,![10,0,1,-40,-30,-22,9,18,-30,30,26,-3,-40]),(864,![9,0,19,35,10,-4,-3,-11,-40,18,0,18,-1])]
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
theorem conclusion : AffineWireTree.Solves t17273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17273

namespace W113Vega13.C00.N17276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4003d042256ea6ac5da36,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13c02013b0131012b06]⟩,⟨2,0x176087811b219778c4b9c,0x1000100111200,[.raw 2 0x1fdf57f 32 0x13c0201af3b323901af35323102ac2e01fa2d07270326641d3211460e04d817]⟩,⟨2,0x212212cdf30597384bc,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x19b0a79d4b23e0a6590aa,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,0x2a72a52985d5bcf5b57e,0x2111011000011,[.raw 2 0x3575ff5 10 0x13b0131012b06013c02]⟩,⟨2,0x6f057b1ea2faf4b65bb0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1380201360206020106]⟩,⟨2,0x8ea0a18fc3aeef72a436,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0x108cd962a275231b40030,0x1000210101110,[.raw 2 0x1ff7757 23 0x13a0205360535053105300a2f041d02180212020e1413]⟩,⟨2,0x6b37a566e91d2e02ce46,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xbb3e797d5f26c2f71ba8,0x110101200110,[.raw 2 0x35ddfd7 14 0x136012c012b0201080138020304]⟩,⟨2,0x9c0521f04f27b2e7244e,0x1001010211001,[.raw 2 0x1f77d7d 14 0x1380203040136012c012b020108]⟩,⟨2,0x2bf915005f80eab88990,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0xe7e9fd31813cec2aed56,0x1100210101100,[.raw 2 0x17f775f 17 0x132020f3c0535052e0a2b021e081d0f0d]⟩,⟨2,0x891b6f1b20b3250cdd0c,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,0x47331cb228d98d436108,0x1001210100110,[.raw 2 0x1f777d7 12 0x13a0131013006012f020304]⟩,⟨2,0x88801d1e1f4526e31eca,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020904]⟩,⟨2,0x15cb8e35d70e35e5985c4,0x120100101100,[.raw 2 0x37df75f 30 0x136023c3c3c351e331e303c2b01290a21021d18190a140210220d01af19]⟩,⟨2,0x5a34919197db322195a,0x110101200100,[.raw 2 0x35ddfdf 14 0x136012c012b0601380203020106]⟩,⟨2,0x75e1686608b2cf1dd290,0x110101020100,[.raw 2 0x35ddfdf 10 0x1390201380203020106]⟩,⟨2,0x3418ac2c7e1b805c2494,0x1010010201111,[.raw 2 0x1df7f55 27 0xf3c193b053a0a350533052e0f2b50244623022112164617013102]⟩,⟨2,0xd9158d070829b2bf09b0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,0x4a8ee4f3b599427e768c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0xea9ed4d54fd911e371f2,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x37512e8adace6dcb1270,0x1021011010011,[.raw 2 0x1f75df5 30 0x3c3c3c351e331e303c2b01290a21021d18190a140210220d01af19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17276.length) := [(0x3600a90d0f8391bb6cf4,1,39),(0x32cc3b9178c6813a295b0,3,13),(0x2f47f4e216c183f3fa040,3,38),(0x95e760f18fe5b0e54b6,3,39),(0x254a865688cf2d69926e,13,59),(0x81adc7a3885b8a1e34db0,14,35),(0x7f7396590004d8ab9b16,14,39),(0x25069e485c9b732a32e2c,14,59),(0x5c8fba039bb34526ac58,17,59),(0x19ea0f4afe941a292f952,18,49),(0x31305ef36fc59226f22a,18,50),(0x117c1b8e3961e277b2116,18,53),(0x288cca547fa23105a89e0,19,60),(0x32d36c1141d3f5eb67eb0,20,46),(0x1fe85699b7181ab13ab4,23,50),(0xa5850a40327348379ce6,23,56),(0xf07a8b3ca9a270e7f968,24,25),(0x2d88d73203045ae9ee420,24,43),(0x212506a88cee4088bdb8a,24,46),(0x9ea875be362839c882204,24,54),(0xce0f8bc509cf5fd93e2b0,24,58),(0x11127248da7c81c2e44c,25,43),(0x6d79c3d19a3722bfb650,25,58),(0x1d0cf2f3da3e889c9448c,25,60),(0x1c2e4ac37d41094fdc068,26,58),(0x323ff2b32ffcc0f21e3e6,27,54),(0xf07a8b3ca9a270e7f968,29,29),(0x2556a01cfa40fff154668,29,49),(0x246c1732cdb24bd2d936e,29,51),(0xe62c7eee70b6a5cada58,29,53),(0x1abbbc0cb137b2d62a2ae,29,54),(0x426b7e28542ebf416bb7a,29,57),(0x49b1c5c405fdda96d1822,30,43),(0x3a6e61b516f9c7fb9e974,30,58),(0xa858817086434118ff12,31,45),(0x2fc6ee6b5e3940452cf16,31,46),(0x321e6251b26e1333c4476,31,54),(0x9d7c7e79b7541c732870,32,50),(0xa9ecb57b97ae5a55d9ae0,32,54),(0x7546595c1097a54469a3e,32,58),(0x9a7bcb6cd78e7e8d84e2,33,50),(0x4534f077db9ef6cc221e4,33,58),(0x12e5a27d45e9eafb07ef4,35,39),(0x6ace4e4787abd8586664c,36,53),(0x1235a49f80118583a780,38,43),(0x1727987b6e908debfb5b,39,45),(0x1576c27aa18c8151b6bf,39,46),(0x56811e53a5dd9a2d2314,39,51),(0x6e82f8f13019b2b15a8e,39,60),(0x8ae5e598adf45acc586b,40,46),(0x4d15b02a7a435b17a23,40,49),(0x78a728f7a704a8162d33,40,53),(0x2e29f55b5bd371b306e7,40,54),(0x7b534b677ee4333459df,40,60),(0x91d728b275bcc6e9f097,41,60),(0x4162f8992d474f752d58,42,46),(0x34e15d24457bd73693b,42,53),(0x4b576ed6180393893b0e0,43,45),(0x373009d895d18db91bcd1,43,53),(0x3fa436eeb4c08f2003ba,45,59),(0x2622dbef5c16eab0bd0ca,46,46),(0x44c288dffe67c1ee45002,47,53),(0x34a6bcf5ba268faa84357,47,54),(0x2b3f3383c9c07b82eed96,50,53),(0x1660e97b675fafcdb1515,51,58),(0x14695d675339cecf953f9,54,54),(0x3363d383b3c29e4e4292c,56,56),(0xdf53875667acce76ec053,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17276

namespace W113Vega13.C00.N17277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,89513,0x110121001110,[.raw 2 0x35ddf57 12 0x13c013a0139020308013802]⟩,⟨2,19840,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020904012f02]⟩,⟨2,47161,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,17963,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,17563,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1380201360206020106]⟩,⟨2,66026,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,40352,0x1001010100112,[.raw 2 0x1f777d7 12 0x13b0137012e06012f020304]⟩,⟨2,0x266c2,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0134012e06012f02]⟩,⟨2,12177,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013b0134012e06]⟩,⟨2,0x1ad79,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020904]⟩,⟨2,0x2e06e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a01390138020308013c02]⟩,⟨2,24339,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,26740,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013702]⟩,⟨2,15275,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013102]⟩,⟨2,11062,0x1110010001211,[.raw 2 0x15f7f75 10 0x13b0201390134012e06]⟩,⟨2,18402,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,27852,0x110100201110,[.raw 2 0x35dff57 10 0x1360201040138020604]⟩,⟨2,0x1ad40,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17277.length) := [(6212,0,0),(12276,0,1),(12336,0,2),(12383,0,3),(12520,0,4),(12321,0,5),(11871,0,6),(12376,0,7),(12598,0,8),(12538,0,9),(12191,0,10),(12455,0,11),(12232,0,12),(6046,1,1),(12684,1,2),(12296,1,3),(12956,1,4),(12781,1,5),(11893,1,6),(12288,1,7),(11768,1,8),(12286,1,9),(12093,1,10),(12453,1,11),(12782,1,12),(0x7490f,1,44),(0xe2eea,1,57),(6171,2,2),(12314,2,3),(12416,2,4),(12060,2,5),(12581,2,6),(12384,2,7),(12597,2,8),(11976,2,9),(12451,2,10),(12479,2,11),(12298,2,12),(6166,3,3),(12387,3,4),(12334,3,5),(12358,3,6),(12356,3,7),(12327,3,8),(12337,3,9),(12351,3,10),(12357,3,11),(12346,3,12),(0x664ca,3,15),(0x2fd01,3,16),(68226,3,24),(0x13db3e,3,35),(43012,3,38),(50071,3,40),(0x129013,3,49),(0x67b33,3,50),(0x12293a,3,54),(0x20418e,3,56),(0x1fc3b,3,60),(6642,4,4),(11522,4,5),(12297,4,6),(12214,4,7),(13141,4,8),(11268,4,9),(12263,4,10),(12901,4,11),(12144,4,12),(5969,5,5),(13171,5,6),(12473,5,7),(12869,5,8),(12278,5,9),(12750,5,10),(12197,5,11),(12074,5,12),(6579,6,6),(12157,6,7),(11132,6,8),(11935,6,9),(12670,6,10),(12190,6,11),(13115,6,12),(5812,6,60),(6230,7,7),(12272,7,8),(12680,7,9),(12319,7,10),(12225,7,11),(12378,7,12),(5868,8,8),(12919,8,9),(11747,8,10),(12374,8,11),(12485,8,12),(6911,9,9),(12259,9,10),(11969,9,11),(11744,9,12),(6264,10,10),(12264,10,11),(12631,10,12),(6296,11,11),(12367,11,12),(6249,12,12),(3478,13,46),(0x473a4,14,35),(6784,14,39),(0x5f1d9,14,58),(0x35607,14,60),(14952,15,58),(0x22096,16,46),(0x4299f,17,35),(13040,17,58),(62891,19,57),(0x3d7e4,22,58),(0x18a53,24,54),(0x69404,24,58),(0x6a1aa,26,58),(0x45a21,29,50),(0x636c8,29,57),(0x3f78c,30,54),(98043,31,54),(38174,32,58),(43216,35,39),(0x12ad7f,35,46),(0x8c032,35,48),(16136,35,58),(0x21951,35,59),(46422,38,58),(14309,39,43),(16465,39,46),(4988,39,54),(6756,43,50),(10838,43,59),(0xe0fc4,43,60),(0x9d986,44,54),(0x884ae,45,54),(0x36412,45,59),(0x1c00d,46,49),(80371,46,50),(42131,46,54),(22585,46,56),(0x1a183,46,60),(55052,47,47),(0x8b65b,48,50),(0x3f937,48,60),(0x8c8b2,50,52),(0x8949e,50,54),(0x104e03,51,58),(0x29365,52,60),(0xb6699,53,54),(56616,53,59),(0x59bba,54,54),(0x60863,54,57),(0x439c8,54,58),(0xc2a2f,56,56),(0x6cde0,57,58),(0x454a9,57,60),(0xcc9c0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86936,![2,-4,-2,0,1,0,-1,2,1,-3,1,-4,-1]),(69,![14,9,5,0,40,-19,-37,-2,22,-9,-19,16,-10]),(427,![4,28,-13,0,-22,-33,25,5,40,-12,13,2,-19]),(255,![8,-7,-7,0,-20,1,-22,7,11,40,-7,-9,-16])]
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
theorem conclusion : AffineWireTree.Solves t17277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17277

namespace W113Vega13.C00.N17279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x678c9e652dfdc7bf156ee,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13c02323901af3502ac2e7d2d072703263221321d780e02de0b04d815]⟩,⟨2,0xb1f9dc603bbb7a91fa484,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13c02012b020b04]⟩,⟨2,0x3e90e57445c36efb9850e,0x1000210101110,[.raw 2 0x1ff7757 23 0x13a02053b05380f360a35142f0c1d06180412080e2d13]⟩,⟨2,0x216ca986b25fd2997a284,0x1100210101100,[.raw 2 0x17f775f 27 0x132020f3c0a3b053a0a350533052e0f2b0a2402210e1d04162317]⟩,⟨2,0x1b46830fae33581fef8a6,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020904]⟩,⟨2,0x1d17ee348f8e01f86c710,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,0x403ca777e41b3a86ed6ec,0x1001210100100,[.raw 2 0x1f777df 14 0x13b0132013006012f0203020106]⟩,⟨2,0x86a496945b8bb322b4a2,0x110101020110,[.raw 2 0x35ddfd7 8 0x133020138020304]⟩,⟨2,0x2df8e0dbded31268a2ac,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x324cee7ca69e0aa183da4,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,0x551f10f6d83d324fbcd00,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x835acaf8a0b9652e889e,0x110101200110,[.raw 2 0x35ddfd7 14 0x136012c012b0201080138020304]⟩,⟨2,0x1b05a4e6294e0cfb1992e,0x110101020100,[.raw 2 0x35ddfdf 10 0x1390201380203020106]⟩,⟨2,0x453bb878595eec7aa32a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013c02]⟩,⟨2,0xb4f26b9b20214f251014,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02012d0222020c020308]⟩,⟨2,0xac2b93ce1850ddc185e,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13b020304012d0222020c06]⟩,⟨2,0x8c283e54316367aafc06,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2647029c75e28f5f8f7fe,0x1001010210001,[.raw 2 0x1f77dfd 27 0x138020a3b053a0f36052d052b01270a241e230a21021214012317]⟩,⟨2,0x16f6e03869405dc29ba32,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020133020304]⟩,⟨2,0x2c46c4a4c429196821100,0x1001010121001,[.raw 2 0x1f7777d 8 0x138020304013302]⟩,⟨2,0x184fb2568d8cf63a22348,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x692c0f871863d836263b8,0x120100101100,[.raw 2 0x37df75f 30 0x136023c3c3c351e331e303c2b01290a21021d18190a140210220d01af19]⟩,⟨2,0x14e7b39cae816ed765bfa,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12d0222020c06013b020304]⟩,⟨2,0x3cb89e635aaa432da96fe,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x1ceef8f450e20850095c0,0x111011200011,[.raw 2 0x3575ff5 23 0x5350a320531052e0a2b1e23021f061d02100f13013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17279.length) := [(0x70529fe7f0acb46b3ad20,3,38),(0x1bd33a4601ee8d05529e8,3,41),(0x1bf1474cf90e7991864f0,14,14),(0x11107401ddf7c715a93fb4,14,35),(0x1895071618ab77b25e548,14,39),(0x340dcfa4da6cfc2141684,14,50),(0x871f763ad9e63f81152c4,17,35),(0x1f18147044892381504a,18,49),(0x2066c7893ca9abe2858ee,18,56),(0x8a81b6a8c4df487861906,18,57),(0x2fb3acf794713dfa9a7c0,19,57),(0x8e5fbe88330ae7149bf14,20,46),(0x1327fda56b88e3a8fd80a,20,54),(0x2af1419f737a6c0fed9d4,20,58),(0x170b0033741a08192789e,20,59),(0x53be5f40b7d438dac147a,23,46),(0x1c33fb18345b8899a2d54,24,25),(0xf675954dfc32d670509fe,24,43),(0x208dd7ade4054f8304f3e,24,46),(0x1298c3782dc5c3dc179b3c,24,54),(0x2e693dc13ed0d5760a694,24,56),(0x1fa26e2aaf95ba9d5a0260,24,58),(0x5e444503d321534d79736,24,59),(0x2c4cadae4a19847f42fe,25,60),(0x1b13bdc9e19a52456a7cf4,26,50),(0xb5a1c9fdb5d574ece1d50,26,58),(0x1aabea4fe7beebcdbf77b8,27,54),(0xa0053b20de0bc5a3c50c,29,29),(0x74a4f94726d0cc7596d00,29,49),(0xdbcbcd97227b1659bf65c,29,51),(0xbbf1e22c28a739769478c,30,58),(0x14928cf3c9f3f65d73e36,30,60),(0x399f46e778f8a69c04e28,31,31),(0x14086912c80effa1aed2a,31,45),(0x68bf4217b6d7d099b8d06,31,46),(0xa08bb7bdd4dbc77b9610,31,54),(0x2208b1459788b293cd2c06,32,54),(0x1cc6c9049eabbbc83548c6,32,58),(0x821308456da2e61cc2dc6,32,60),(0x15aee60b8afe1024e97f0,33,58),(0x35883d44d03f32a2fafc2,35,39),(0x12e69ea5e997afcee4984,38,43),(0xf05c1a1b475389adfa76,38,50),(0x1264baab00b7b00026373,38,54),(0xc925df3112dd8368fb8c,39,43),(0x56ae0189084d55fba803,39,45),(0x18403b95a496d6aa69ff9,39,60),(0x12e9c02e5b62ae3c66b05,40,46),(0x93edb3abe146e961d2db,40,50),(0x19886271d87808d70d605,40,53),(0x649c2fb0f0771d231ff2,40,56),(0x7c3ae31a0b693a2f2e14,40,59),(0x383fbf1bbcde92134a54,40,60),(0xc6eceb196057852c906e,41,59),(0x21d5c9eb0e9b1b9daa1e2,41,60),(0xecf362f4db8954c88506,42,46),(0x37e5e4164d9ce0b6e6df77,43,45),(0xb9c83353121474c58e760,45,48),(0x8a5b752a74df15c0c60fc,46,46),(0x792735d3eeae2575c2b0,46,58),(0x755349f0b2219e8f52ea9,47,47),(0x1106bc0e8f7f4154886437,47,54),(0x4dbc3318ab56d8c348b9,50,53),(0x683edfc3ce778151cf261,51,58),(0x51487ed37b44ddc83ad6b,54,57),(0x85fb21a0162a4e13364e5,56,56),(0x2cfd5c25abab355903f903,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17279

namespace W113Vega13.C00.N17280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,96445,0x110121001110,[.raw 2 0x35ddf57 12 0x13c013a0139020308013802]⟩,⟨2,8418,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x287fe,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,42732,0x120100110100,[.raw 2 0x37df5df 12 0x1380136013306012b020304]⟩,⟨2,97657,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390203040138020104]⟩,⟨2,17641,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,46578,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,60943,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020904]⟩,⟨2,34964,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020904012f02]⟩,⟨2,0x21376,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2f29c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a01390138020308013c02]⟩,⟨2,21417,0x110100201110,[.raw 2 0x35dff57 10 0x1360201040138020604]⟩,⟨2,24247,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,8826,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,16991,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12d0222020c06013b020304]⟩,⟨2,10326,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013b02]⟩,⟨2,17695,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17280.length) := [(3896,0,0),(7845,0,1),(7838,0,2),(8000,0,3),(7845,0,4),(7953,0,5),(7940,0,6),(7975,0,7),(8045,0,8),(7908,0,9),(7959,0,10),(7805,0,11),(7856,0,12),(4402,1,1),(8747,1,2),(7898,1,3),(8430,1,4),(8076,1,5),(7795,1,6),(7134,1,7),(7480,1,8),(8235,1,9),(7408,1,10),(8906,1,11),(8275,1,12),(0x29f8c,1,14),(0x217be4,1,50),(91761,1,59),(4341,2,2),(7882,2,3),(8333,2,4),(8124,2,5),(7760,2,6),(7281,2,7),(7480,2,8),(8182,2,9),(7437,2,10),(8795,2,11),(8270,2,12),(0x8fe75,2,54),(3950,3,3),(7946,3,4),(7876,3,5),(7919,3,6),(7907,3,7),(7898,3,8),(7912,3,9),(7901,3,10),(7933,3,11),(7915,3,12),(0x2b321,3,15),(2631,3,30),(0x14645a,3,34),(0x4b576,3,35),(64637,3,40),(0x45946,3,47),(0x6b016,3,49),(0x135da3,3,50),(0x208157,3,56),(4130,4,4),(8095,4,5),(7779,4,6),(7452,4,7),(7685,4,8),(8041,4,9),(7650,4,10),(8464,4,11),(8069,4,12),(0x1bedab,4,58),(4005,5,5),(7830,5,6),(7720,5,7),(7782,5,8),(7970,5,9),(7792,5,10),(8097,5,11),(8004,5,12),(3992,6,6),(8071,6,7),(8010,6,8),(7886,6,9),(8035,6,10),(7771,6,11),(7866,6,12),(4298,7,7),(8332,7,8),(7659,7,9),(8384,7,10),(7108,7,11),(7583,7,12),(4062,8,8),(7756,8,9),(8174,8,10),(7443,8,11),(7736,8,12),(4019,9,9),(7811,9,10),(8247,9,11),(8060,9,12),(0xe7116,9,58),(4088,10,10),(7348,10,11),(7755,10,12),(4489,11,11),(8345,11,12),(4045,12,12),(0x3277c,12,46),(0x92083,12,50),(1081,14,39),(0x2e083,14,54),(0x28ced,14,58),(0x959db,14,60),(94231,17,35),(31641,17,54),(43757,17,58),(0x24258,18,57),(57591,19,50),(0x3edc1,21,58),(0x4389a,24,54),(0x41934,24,58),(0x302c3,26,50),(6271,26,54),(0x296f7,26,58),(0x2702e,27,58),(0x4c3b9,29,57),(0x719df,31,54),(0x885c0,32,54),(52170,32,58),(0x3c166,34,50),(0xf77e6,34,59),(0x99a3b,35,35),(3624,35,39),(0x868c3,35,46),(0x124f1b,35,48),(0x687a1,35,50),(0x23296,35,59),(0xf11c4,36,57),(85,39,39),(3818,39,45),(2369,39,50),(0x3cd80,43,45),(45741,43,46),(0x2f481,43,60),(66706,44,59),(0x72236,45,54),(5169,46,50),(24240,46,52),(0x6fa1a,46,54),(6403,46,56),(0x5e73d,47,47),(0xce425,48,50),(0xb7ac0,49,59),(0x697d4,50,52),(0xbdec1,50,54),(0x4f084,51,58),(0x316e3,53,54),(0x42470,53,58),(70975,54,54),(0x9e33b,56,56),(0x9544e,57,58),(30536,57,60),(0x29c38,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(706,![3,-37,-33,0,-21,-8,7,32,19,-12,21,-40,-15]),(94427,![1,0,-1,0,4,0,-3,0,2,-2,-1,0,-1]),(20189,![1,3,0,0,-1,-4,1,1,3,-1,0,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t17280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17280

namespace W113Vega13.C00.N17284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x6691219ce52899e79c1e1fd6,0x1000100211100,[.raw 2 0x1fdfd5f 37 0x13c0202ac39193619351931048d2e04bf2d07291f2816270ac623641e02c01d320d0adf1b]⟩,⟨2,0xfbc59806e9b57161ef8317ca,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13c02012b020b04]⟩,⟨2,0x38cfbd3288214de1db0923f4,0x1000200111100,[.raw 2 0x1fff55f 27 0x13c0205390a3805350f320a2f0a2e0a2b0127061f101d14072817]⟩,⟨2,0x578bdedc5901516a7bc8903a,0x120100111100,[.raw 2 0x37df55f 15 0x13a0136013501330222020b012b02]⟩,⟨2,0x9c07848ba6fcd473b4c38d46,0x1001010101112,[.raw 2 0x1f77757 21 0x53c0a39052e021f021a02160211020e1411012f02]⟩,⟨2,0xc0186beca6be6805e9da730,0x1001210101110,[.raw 2 0x1f77757 33 0x19b3c553b46391e322330782e09271e24101f361d2c180213161002981b012f02]⟩,⟨2,0x5b2c03ac90ff1b3e0e53be0a,0x110201010001,[.raw 2 0x35fddfd 33 0x12f02019b3c553b46391e322330782e09271e24101f361d2c180213161002981b]⟩,⟨2,0x294f8be2aa8d7c8ef91b1e66,0x110101011002,[.raw 2 0x35ddd7f 25 0x13b0136012f060f3c05390538142e052b02130210060e1e11]⟩,⟨2,0xb3562262df714be00a789dba,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1380201360206020106]⟩,⟨2,0x2470ac16f45aff9440a1e6a6,0x111011200011,[.raw 2 0x3575ff5 37 0x2ac39193619351931048d2e04bf2d07291f2816270ac623641e02c01d320d0adf1b013c02]⟩,⟨2,0x19ebbe01fc40602bce745d4,0x1001010120001,[.raw 2 0x1f777fd 10 0x13802013b0136013306]⟩,⟨2,0x523391954dbf92b7a1137ae0,0x110101021110,[.raw 2 0x35ddf57 10 0x13b0136013306013802]⟩,⟨2,0xebf725faed4039717bc1f18,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0136012c06]⟩,⟨2,0x1b824b42f920195e5e47cdc,0x101101210000,[.raw 2 0x375ddff 29 0x131020f3c0a3905350530052f0a2d052b0a2414230221041604101919]⟩,⟨2,0x404bd97d70ccc0f920bcbd94,0x1100210101100,[.raw 2 0x17f775f 17 0x132020f3c0535052e0a2b021e081d0f0d]⟩,⟨2,0xd2a81572f05fe08dd30c932,0x110011001211,[.raw 2 0x35f5f75 14 0x13b0136012d06013c0131013006]⟩,⟨2,0x116f2b1e6efc5e9f0ebe8a3e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13702013b0136012d06]⟩,⟨2,0x368d95bfb6b65dbe96e85d76,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1c8c492b2ab727165b74143a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x3946032fc30edde8d0c12bca,0x1001211010011,[.raw 2 0x1f75df5 12 0x13b01310130022408013602]⟩,⟨2,0x682c1748a7e2f099abd9580,0x1001010210011,[.raw 2 0x1f77df5 10 0x1380201040136020604]⟩,⟨2,0x3a12b4c80076fbac722ad43c,0x1001010101021,[.raw 2 0x1f7777d 6 0x13902013302]⟩,⟨2,0x8e4256b1e63743ca5cadc6c,0x1011010001211,[.raw 2 0x1d77f75 10 0x13b0136013006012c02]⟩,⟨2,0x4b177b06aca77483dc3c67e,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xee13f1cb032852ce0f02aec,0x120100101100,[.raw 2 0x37df75f 30 0x136023c3c3c351e331e303c2b01290a21021d18190a140210220d01af19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17284.length) := [(0x80bd4c4a6dac8f40bdd59fe,3,41),(0x2e62e9bb9539c991b0ff5abc,13,13),(0xd6fd1e1a9cba5943a1a1519c,13,14),(0xe350601c70a5a3386fae312c,13,18),(0x91dd37dedfa4140e8295288e,13,59),(0x385c826755d6521a9950fe3c,14,14),(0xd76842ac1246f598d8580b4,14,39),(0x16ff9a7d454f29c713e4bcc9a,14,45),(0x48cd6ac3f497c82ca1eb2866,14,50),(0x4013e640c6d637550e10a100,15,50),(0x44f03ee995fa24da3af310fc,16,33),(0xf91d5909abd7797740ef2bd4,17,35),(0x54a4c9b9f2e986cce3d5fc88,17,60),(0x65989a7032e8b39e96f7fdc0,19,59),(0xa1d308cfe34fd24c0353434e,19,60),(0x70056017ff52b10fb8a0d706,22,50),(0xd735db440e4c1c1d42d7c3b6,22,59),(0x10b722df8f457e0e814dcf04,23,46),(0xc48a9504a7754c7b422fd04a,23,49),(0x984dc9c2335cc349fac4ae0,24,29),(0xbd365d7d773b578552ff58c4,24,31),(0x1f0176c9c300593ce42101d00,24,36),(0xadcf564194f2aaa3545d028,24,39),(0x29379c967d13e9b6bf114e76,24,46),(0xf0a6fa7233c38c231399affc,24,49),(0x1eb29cd915e2aa1ec388f2a4,24,55),(0x56f47e68bf8080e5ed3284,25,29),(0x5a43db0489269153cbc1a10,26,39),(0x2dfe22932b2e7f1919fca0a7a,26,57),(0xae600f67b934c102a38c5aca,26,60),(0xa4d86df334f0be524fda82c,29,29),(0x33fb60c2cd2bf3e1ab5191b4,29,30),(0x18b162264285dbc37ca3b5ae8,29,49),(0x191fb8526e371ac15e912bb6a,29,51),(0x3af63ea983e178e2dd00a96c,31,31),(0x211cdee3c06da8edaed8140e,31,46),(0x72e14a34e017a27bd4e69a3e,31,53),(0xa86d08029aba37c74d55c6b8,31,54),(0x5f135aa3b64856014510584,32,52),(0xf80479353efe519d0ea2ed2,32,55),(0x5674e9621427786b3c73d792,32,59),(0x7e3e980be8decb63de93a798,35,39),(0x43e68f7d7e820388aa0014f,38,47),(0x97cda42a37b4fcdbf856de1,38,49),(0x51af9a867a2fac7fd33ec567,38,54),(0x85c5f15d5d9fb4dfe426bbc1,38,57),(0x5217898be6250ba6baf3a60f,38,60),(0x360c328ae93acd98cab27e3,39,39),(0x25a2729dc1e7fb28108fb70d,39,45),(0x184e1612419fe058ced57c22,39,46),(0xbad8b19c96cc7a01b78f944,39,48),(0x673b45e6c231354a2b14ce14,39,51),(0x20947a3f8ad0395a60dd9fb5,39,53),(0x552b5ae0a4f265ddb8cf455,39,54),(0x3d7f054476e5e709e5c5be1a,39,60),(0x1b41c491808112fc8550ab60,40,53),(0x5cde05f6b288f972158c5bb,41,49),(0x10f2e6600272794f7bf4d924,41,53),(0x85b056c26a9ae0a39d59eef,41,54),(0x5db4f5497655291b9bfb151,41,57),(0x30d6ea33021093ff74dbf9f4,42,46),(0x1a3e93a037c1a9ce20136195,42,53),(0x16199107cff9768e2bd627d1,42,57),(0x1e620250cb7f2f8463b3de6a,42,60),(0x2e390ff175331d2f2f2996d1,49,49),(0xb7775319ac1578498df09617,49,55),(0xff522b16dbbcb149d8109b7c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17284

namespace W113Vega13.C00.N17285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33aa0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,38231,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x2acb5,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013c02]⟩,⟨2,18250,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b02013a0136013501330222020b]⟩,⟨2,0x1c01b,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1380201360206020106]⟩,⟨2,88054,0x1001010120001,[.raw 2 0x1f777fd 10 0x13802013b0136013306]⟩,⟨2,0x34906,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020204]⟩,⟨2,3937,0x110101011002,[.raw 2 0x35ddd7f 12 0x13b0136012f06012e020c04]⟩,⟨2,14977,0x211011000011,[.raw 2 0x3d75ff5 6 0x13c02013a02]⟩,⟨2,62181,0x1001010101112,[.raw 2 0x1f77757 8 0x139020204012f02]⟩,⟨2,49671,0x110012001111,[.raw 2 0x35f7f55 10 0x13b0136012d06013702]⟩,⟨2,7782,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17285.length) := [(9170,0,0),(17253,0,1),(16504,0,2),(16624,0,3),(18080,0,4),(17207,0,5),(16994,0,6),(16985,0,7),(16457,0,8),(16901,0,9),(16080,0,10),(17476,0,11),(18533,0,12),(8598,1,1),(17347,1,2),(17077,1,3),(17205,1,4),(17216,1,5),(16929,1,6),(17090,1,7),(17150,1,8),(16822,1,9),(17197,1,10),(17403,1,11),(17192,1,12),(0x5b2c8,1,50),(0x799de,1,58),(9357,2,2),(17276,2,3),(16540,2,4),(17323,2,5),(16206,2,6),(16843,2,7),(17886,2,8),(15588,2,9),(18134,2,10),(18210,2,11),(16069,2,12),(8736,3,3),(16786,3,4),(17067,3,5),(17440,3,6),(17313,3,7),(17458,3,8),(17588,3,9),(17638,3,10),(16796,3,11),(16489,3,12),(8950,4,4),(17189,4,5),(17140,4,6),(17055,4,7),(16591,4,8),(17123,4,9),(16236,4,10),(17242,4,11),(18237,4,12),(8600,5,5),(16963,5,6),(17076,5,7),(17163,5,8),(16819,5,9),(17181,5,10),(17411,5,11),(17216,5,12),(9108,6,6),(17505,6,7),(16997,6,8),(18835,6,9),(17082,6,10),(15944,6,11),(17091,6,12),(8677,7,7),(17162,7,8),(17812,7,9),(17217,7,10),(16755,7,11),(17096,7,12),(8866,8,8),(16867,8,9),(17957,8,10),(17253,8,11),(16134,8,12),(9907,9,9),(16891,9,10),(15307,9,11),(17228,9,12),(9147,10,10),(17238,10,11),(15759,10,12),(9252,11,11),(17291,11,12),(9548,12,12),(0x6aed3,13,36),(0x4477a,13,46),(0x3cb72,13,59),(72262,14,51),(0x8a915,14,59),(84280,15,57),(0x28585,17,51),(0x3268c,24,36),(0x1eb46,24,44),(0x42131,24,45),(14163,24,47),(83887,24,50),(0x3a344,24,55),(0x11fcee,24,57),(0x85710,25,54),(0x2b7f9,25,55),(21492,29,29),(0x56d08,29,36),(0x554e8,29,49),(73797,29,51),(0x59119,29,59),(36348,29,60),(86058,31,35),(0x3fcae,31,51),(0x545a8,31,53),(8675,33,39),(27056,35,39),(0x1164d7,35,48),(17281,35,52),(0xd3c24,35,55),(0x1a5778,35,57),(0x16f1e4,35,59),(0x5c341,36,49),(0x1b9bea,36,51),(0xb02bb,36,53),(0x40f8b,36,54),(0xd38ba,36,56),(0x96077,36,60),(14273,39,46),(784,39,48),(43923,39,51),(6276,39,53),(56819,39,54),(14260,39,55),(0x157fcc,43,43),(0x3be3f,43,53),(0xfdc47,43,54),(0x4eb03,44,48),(0x1da57,44,55),(0xc8e98,45,48),(0x964b3,45,54),(0x1851d8,45,57),(0x315e7,46,51),(0x378ce,46,60),(0x85deb,48,50),(0x21ea8,48,57),(89676,48,58),(99315,49,59),(0x126cd8,50,54),(0x3f31b,50,57),(0xbb578,51,57),(0x6a85f,53,54),(0x2f06c,53,57),(38187,53,60),(0xb2638,54,57),(0x2ea86,54,60),(3544,55,55),(0x68065,55,59),(0xc462a,57,58),(0x1c6fc3,57,59),(0x12271c,58,58),(0x62e45,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58751,![2,-3,-2,-1,1,-4,-4,4,3,3,-2,4,-2]),(75272,![1,0,-4,0,1,0,-2,0,4,-3,2,-3,1]),(304,![32,6,3,-20,22,6,-27,-11,-16,-40,-24,32,37]),(1528,![0,1,-2,0,2,-3,4,-2,1,-1,1,3,-1]),(381,![19,-5,-40,-4,18,-4,23,7,-20,38,-26,-25,30])]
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
theorem conclusion : AffineWireTree.Solves t17285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17285

namespace W113Vega13.C00.N17287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,54841,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,0x33dbb,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c02012f020104]⟩,⟨2,0x1bce0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x1d65f,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b02013a0136013501330222020b]⟩,⟨2,0x1dddc,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,76929,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,72168,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,0x22503,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1380201360206020106]⟩,⟨2,17159,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,69310,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17287.length) := [(20681,0,0),(40006,0,1),(40122,0,2),(40612,0,3),(41769,0,4),(41154,0,5),(40416,0,6),(40403,0,7),(41128,0,8),(40408,0,9),(40677,0,10),(40030,0,11),(40454,0,12),(21037,1,1),(41830,1,2),(40645,1,3),(40891,1,4),(40680,1,5),(40946,1,6),(40953,1,7),(41054,1,8),(41240,1,9),(39277,1,10),(41706,1,11),(40992,1,12),(19960,2,2),(40819,2,3),(40040,2,4),(40920,2,5),(40808,2,6),(40242,2,7),(41480,2,8),(41672,2,9),(40740,2,10),(42115,2,11),(40355,2,12),(0x347115,3,3),(40906,3,4),(40997,3,5),(40712,3,6),(40855,3,7),(40901,3,8),(40918,3,9),(40505,3,10),(40680,3,11),(40740,3,12),(0xfb1d2,3,13),(0x29743,3,16),(0x2d38c,3,30),(0x4c2356,3,35),(0x592fde,3,36),(0x34747,3,45),(0x8286d,3,47),(0x959cf,3,50),(0x2b6c2,3,51),(20496,4,4),(40406,4,5),(40903,4,6),(40130,4,7),(40580,4,8),(40074,4,9),(41913,4,10),(40482,4,11),(40993,4,12),(19726,5,5),(40644,5,6),(41378,5,7),(40456,5,8),(41080,5,9),(41114,5,10),(41983,5,11),(41847,5,12),(20262,6,6),(40931,6,7),(41232,6,8),(41366,6,9),(39973,6,10),(41578,6,11),(40932,6,12),(20241,7,7),(40971,7,8),(41051,7,9),(41313,7,10),(40766,7,11),(40131,7,12),(19998,8,8),(40209,8,9),(41428,8,10),(40315,8,11),(41166,8,12),(20293,9,9),(41160,9,10),(40345,9,11),(40512,9,12),(19729,10,10),(40493,10,11),(40802,10,12),(19767,11,11),(39855,11,12),(20237,12,12),(32380,13,29),(0x38d59,13,36),(60078,13,52),(0x4463b,13,57),(0x24439,14,57),(6603,24,25),(0x4299f,24,35),(10981,24,36),(0x6c0b1,24,50),(69914,24,53),(0xb70eb,24,57),(99188,25,29),(43106,25,46),(0x5301b,25,48),(0x2db40,25,55),(0x45c07,25,57),(0x25c17,25,59),(0x3e109,26,57),(0x6d5f7,29,36),(26906,29,47),(65132,29,49),(12543,29,51),(42972,31,35),(574,31,39),(0x19576,31,57),(0x67e19,31,60),(97446,33,57),(33107,36,39),(0x7e2a2,36,48),(0xc7ae7,36,52),(0x3f473e,36,54),(0xd0ca5,36,58),(0xf3a0b,36,60),(990,39,39),(1575,39,43),(38896,39,46),(21,39,48),(31506,39,51),(0x1361ab,43,43),(0x1b6c6,43,45),(0x3e402,43,59),(0x99824,44,57),(7704,45,52),(0xe8f35,45,54),(0x3ef54,45,57),(0xb5268,46,50),(0x417d4,46,60),(0xcd98a,47,47),(0x154c24,47,57),(0x100ef3,48,50),(0x909a9,49,55),(0xcced3,49,58),(32051,50,52),(0x1d2da,50,54),(0x850ae,50,58),(0x50753,50,60),(0x58cc8,51,51),(95065,51,52),(0x5f9fb,51,54),(0x45afe,53,53),(0xb26e4,53,55),(0x9760f,53,57),(0xf5f16,53,59),(0x61be3,57,58),(0x56b8b,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23806,![1,-1,-1,0,1,-3,-2,1,1,2,-1,4,2]),(1177,![5,-10,-15,0,5,-27,-17,8,13,20,-13,40,19]),(1264,![8,-13,40,-2,14,-17,0,26,-19,-10,-17,-9,17]),(148,![21,-40,-24,1,16,0,-12,-2,1,-11,19,-22,8]),(435,![13,40,-7,-2,37,-5,4,-35,12,-27,-14,-8,39]),(18,![16,14,0,9,-23,-25,12,-1,-21,-10,40,11,15])]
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
theorem conclusion : AffineWireTree.Solves t17287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17287

namespace W113Vega13.C00.N17288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5548b257b40c179686f4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x1d9749a166a538667b62,0x120100110100,[.raw 2 0x37df5df 19 0x23b013a0138013502330222030d012b020304]⟩,⟨2,0x7db0e9aaf9a7cd0f18c4,0x120100111100,[.raw 2 0x37df55f 15 0x13a0136013501330222020b012b02]⟩,⟨2,0x1753bed44739b1c3ff3d6,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x22a60cd62968a8819a3e6,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020204]⟩,⟨2,0x1fc60500455ebd27fa2d0,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b02013a0136013501330222020b]⟩,⟨2,0x1a8584b66cb4aadbe8d96,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0203020206013802]⟩,⟨2,0x150a64812b2388b46db6,0x110101021110,[.raw 2 0x35ddf57 8 0x133020304013802]⟩,⟨2,0x1017ad10f56a44776c4b6,0x110201001011,[.raw 2 0x35fdf75 23 0x13c020304053c053b1e381e33012a02191c18020e4111]⟩,⟨2,0x1ae8eb735e074a29ffaec,0x1001210110100,[.raw 2 0x1f775df 23 0x53c053b1e381e33012a02191c18020e4111013c020304]⟩,⟨2,0x1b6a20d43fc20b6c01d80,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x92579017ba8bbd8a420c,0x11211000011,[.raw 2 0x3d75ff5 19 0xf3c0535052e0a2b021e021d06180f0f013a02]⟩,⟨2,0x66784cf8533eaa0a70de,0x110101010120,[.raw 2 0x35ddddf 6 0x13302013902]⟩,⟨2,0x7a775952eaffa7566834,0x110101210100,[.raw 2 0x35ddddf 28 0x323b32384b33192f732c012901264c201a1d2e151a0f02e317013902]⟩,⟨2,0x1dd5d68268e86ba6802fa,0x1001010110002,[.raw 2 0x1f775ff 10 0x13802013c0203020206]⟩,⟨2,0xb180386b1f879f9ef716,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x20ad192bb10060117104,0x1001010110102,[.raw 2 0x1f775df 10 0x138020204013c020304]⟩,⟨2,0x2a81031530952b1631c2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x1976c3142ae81e9c4d082,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xa3716dc34ee480ccf3b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x61504af6d0c9e525978e,0x1001010210011,[.raw 2 0x1f77df5 10 0x1380201040136020604]⟩,⟨2,0x31b032a2502a6d861584,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1380206040136020104]⟩,⟨2,0x36418fdcfea6cdca146,0x110100201110,[.raw 2 0x35dff57 10 0x1360201040138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17288.length) := [(0x12f10417d76629784eda,2,39),(0x299e80b6f722a1eea6294,3,17),(0xdc4a43e50b1fb0240518c,3,33),(0x14af63ff7805e49c09864,13,14),(0x753a14f5a22300069cd8,13,17),(0x4ea89d89e4132fe89d34,13,18),(0x1c77d55b7523c26aa32c0,13,24),(0x1ae7f5969fb7784dbb1ec,13,29),(0x4946ec08b69ec8b180f76,13,57),(0x40c529a341e545bcc59c6,13,58),(0x1597d61c0009828d41d8,14,39),(0x5dfef344e317e968cb372,14,50),(0x25676bcc0b01d7a7e150a,15,54),(0x23684941e0a4a4a8ad050,17,51),(0x389d71cf3061d2f4457fc,20,35),(0xca3779aa94e7ab5aa48,24,38),(0x69872aa84dd4b1c418aa,24,39),(0x27c3c803feabd718b142,24,40),(0x89afdcf8d57c96595c8e,24,49),(0x6e7ab4cdb39ae055b7396,24,50),(0x42025b71494a9738613e,24,55),(0x13efd8b9f46490b481dc4,24,56),(0x86ad07a588c95857de28c,25,35),(0xc1ac00a2c8fe75336b40,25,46),(0x540827ddb070e5bd56614,25,55),(0x656d759e90182f623bda0,25,57),(0x2222116c1f0a42e1f6d74,25,59),(0x80826ce3498986e30fe2,29,44),(0x238c19eb118061728ea16,29,49),(0x42c5cf6c7a712025fa42c,29,50),(0xc6a320e8e42e6b36ed12,29,55),(0x5a3113f223502968ca580,30,54),(0x13cb6f3dffa4e6a9f9540,31,60),(0xd39c56060a9227c05496,32,51),(0x1c8b5a6753ec89f400f64,32,54),(0x6fd0b71ec1b214b60957e,32,60),(0x78ac80b0944fae5a86e50,33,60),(0x121ecd31e9a68b9938bc3a,36,59),(0x3333a96dff6b74c854d,38,54),(0x6865eab0b47bf7af05e1,38,57),(0x302fa3bd304583de6020,38,59),(0x19a6de597a48f8612f43,38,60),(0x68de4e513695ae8e83,39,39),(0x38a006db5dffa7599ee8,39,44),(0x5dedd1d212c7c2856853,39,45),(0x901d2f65ac7d903ca00d,39,48),(0x10a91514282204f56654,39,51),(0x46e24848c31a5f4474a0,39,53),(0x510ad59f523fedceb5c1,40,53),(0x82babad1c74904310e000,43,43),(0x57c6a33fc9ba1bbbe4e56,43,46),(0x7f4a35ecc15558d3bc299,43,48),(0x319bd11babb753226dafa,44,60),(0x54e16c91f8a28be566ed1,45,46),(0xaf12959459855065832b3,45,48),(0x1fc05369a3a1d8b7cc97b,47,60),(0x5c32026299bac559cae89,48,50),(0x3cca404fa7dd86eba6ea8,49,49),(0xfdf5cd73faaaeb805c39,49,51),(0x4d3f197d9764f58a78bf,49,55),(0xca98bc75459e2cee86954,50,54),(0x89d4ac3538f384991493,50,58),(0x755241d6710044bf2210a,51,52),(0xefb58805d3f830b39a85b,51,60),(0x4af2bdfa24ee6f2c655f0,53,55),(0x740ad4ae19c0ab7105525,53,59),(0x5c73c905b616f0589011e,53,60),(0x6d19347837014a5bc7f9f,55,55),(0x7afd234314aa499f58792,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17288

namespace W113Vega13.C00.N17289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x327f2,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,0x1f663,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a020136020c020406]⟩,⟨2,0x205c4,0x1100120111100,[.raw 2 0x17df55f 8 0x132020404013a02]⟩,⟨2,55406,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13802053a053905370f36052c01270a2414230a2102190a011e17]⟩,⟨2,0x1c18d,0x1001010101112,[.raw 2 0x1f77757 8 0x139020204012f02]⟩,⟨2,99915,0x110101010002,[.raw 2 0x35dddff 8 0x12f020139020204]⟩,⟨2,75375,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,85301,0x110121001110,[.raw 2 0x35ddf57 12 0x13a01330132020308013802]⟩,⟨2,1777,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013a02]⟩,⟨2,8729,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,39139,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,51281,0x1001010210011,[.raw 2 0x1f77df5 10 0x1380201040136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17289.length) := [(12054,0,0),(24102,0,1),(23753,0,2),(23819,0,3),(24355,0,4),(23977,0,5),(23754,0,6),(23493,0,7),(23680,0,8),(23582,0,9),(23772,0,10),(23467,0,11),(24060,0,12),(12015,1,1),(23839,1,2),(23859,1,3),(24365,1,4),(23818,1,5),(23612,1,6),(23671,1,7),(23759,1,8),(23738,1,9),(23604,1,10),(23705,1,11),(23912,1,12),(0x54766,1,44),(12015,2,2),(23864,2,3),(23788,2,4),(23864,2,5),(23671,2,6),(23928,2,7),(23774,2,8),(23756,2,9),(23887,2,10),(23746,2,11),(23800,2,12),(11939,3,3),(23966,3,4),(23858,3,5),(23769,3,6),(23782,3,7),(23880,3,8),(23778,3,9),(23783,3,10),(0x14936c,3,11),(0x4444ce,3,12),(0xa5bec,3,33),(0x35575,3,46),(0x2dc185,3,50),(0x616f4b,3,54),(0x5bc8e,3,57),(12515,4,4),(24081,4,5),(23595,4,6),(23186,4,7),(23609,4,8),(23392,4,9),(23589,4,10),(23306,4,11),(24239,4,12),(11807,5,5),(23583,5,6),(24042,5,7),(23974,5,8),(24097,5,9),(23444,5,10),(24149,5,11),(23699,5,12),(11967,6,6),(24045,6,7),(23984,6,8),(24118,6,9),(23708,6,10),(24223,6,11),(23645,6,12),(11904,7,7),(23758,7,8),(23632,7,9),(24293,7,10),(23582,7,11),(23854,7,12),(11892,8,8),(23743,8,9),(23993,8,10),(23720,8,11),(23907,8,12),(11790,9,9),(24286,9,10),(23505,9,11),(24000,9,12),(11796,10,10),(24379,10,11),(23441,10,12),(11714,11,11),(24048,11,12),(4893,11,52),(0x152323,12,12),(5253,12,13),(0x9ced6,12,25),(0x494b3,12,26),(0x4140b,12,33),(0x1a8c8,12,45),(0x31762,13,33),(0xb111e,13,36),(0x64a9b,13,57),(0x3664a,14,51),(0x19799,14,55),(13367,16,35),(0x2a554,17,51),(0x2a968,17,55),(0x59f10,17,57),(0x1d3b1,19,51),(70121,24,35),(0x92241,24,36),(2205,24,44),(0x22256,24,45),(0x10fdff,24,57),(0x95e41,25,54),(0x876b3,25,57),(6430,27,51),(0x40230,29,36),(37127,29,47),(13021,29,49),(92870,29,50),(37637,29,55),(0x433ff,31,51),(0x20e0a,33,50),(50525,33,51),(0x21bfc,33,52),(0x31966,35,35),(0x1d8baa,35,48),(0x14b5d0,35,50),(0xf8d86,36,47),(0xb0750,36,48),(0x2c44a,36,51),(0x3c9b6,36,53),(0x2c600b,36,54),(0x2a1e8,36,58),(11923,39,48),(22811,39,51),(4877,39,58),(4227,42,51),(0xca8f0,44,51),(0x3663b,44,52),(0x2ecb9,44,54),(0x4153c,44,55),(0x10d625,45,48),(0x1a4ac,45,54),(0x206fc8,45,57),(0x19241,46,51),(0x6479f,47,50),(0x12a179,48,50),(0xf4c71,50,51),(0x2b502,50,52),(0x29992,50,53),(0x1db39f,50,54),(0x1ab63,51,54),(17435,53,57),(0x88535,54,58),(0xab7dd,57,58),(0x10e497,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26115,![1,0,0,0,1,-3,-2,3,1,3,-3,4,-2]),(871,![14,-3,2,-1,15,-29,-18,26,13,31,-34,40,-22]),(63625,![0,1,3,0,-1,3,2,-3,-4,2,-2,2,-1]),(1092,![5,-6,-40,0,3,-2,32,-21,12,9,-10,15,16]),(1738,![19,16,0,4,40,4,-12,-15,-5,-9,-14,-11,10])]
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
theorem conclusion : AffineWireTree.Solves t17289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17289

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17289 : AffineWireTree.Solves t17289 goal := N17289.conclusion
theorem solve17288 : AffineWireTree.Solves t17288 goal := N17288.conclusion
theorem solve17287 : AffineWireTree.Solves t17287 goal := N17287.conclusion
theorem solve17286 : AffineWireTree.Solves t17286 goal := AffineWireTree.combine t17286 l17286 goal solve17287 solve17288
theorem solve17285 : AffineWireTree.Solves t17285 goal := N17285.conclusion
theorem solve17284 : AffineWireTree.Solves t17284 goal := N17284.conclusion
theorem solve17283 : AffineWireTree.Solves t17283 goal := AffineWireTree.combine t17283 l17283 goal solve17284 solve17285
theorem solve17282 : AffineWireTree.Solves t17282 goal := AffineWireTree.combine t17282 l17282 goal solve17283 solve17286
theorem solve17281 : AffineWireTree.Solves t17281 goal := AffineWireTree.combine t17281 l17281 goal solve17282 solve17289
theorem solve17280 : AffineWireTree.Solves t17280 goal := N17280.conclusion
theorem solve17279 : AffineWireTree.Solves t17279 goal := N17279.conclusion
theorem solve17278 : AffineWireTree.Solves t17278 goal := AffineWireTree.combine t17278 l17278 goal solve17279 solve17280
theorem solve17277 : AffineWireTree.Solves t17277 goal := N17277.conclusion
theorem solve17276 : AffineWireTree.Solves t17276 goal := N17276.conclusion
theorem solve17275 : AffineWireTree.Solves t17275 goal := AffineWireTree.combine t17275 l17275 goal solve17276 solve17277
theorem solve17274 : AffineWireTree.Solves t17274 goal := AffineWireTree.combine t17274 l17274 goal solve17275 solve17278
theorem solve17273 : AffineWireTree.Solves t17273 goal := N17273.conclusion
theorem solve17272 : AffineWireTree.Solves t17272 goal := N17272.conclusion
theorem solve17271 : AffineWireTree.Solves t17271 goal := AffineWireTree.combine t17271 l17271 goal solve17272 solve17273
theorem solve17270 : AffineWireTree.Solves t17270 goal := N17270.conclusion
theorem solve17269 : AffineWireTree.Solves t17269 goal := AffineWireTree.combine t17269 l17269 goal solve17270 solve17271
theorem solve17268 : AffineWireTree.Solves t17268 goal := N17268.conclusion
theorem solve17267 : AffineWireTree.Solves t17267 goal := AffineWireTree.combine t17267 l17267 goal solve17268 solve17269
theorem solve17266 : AffineWireTree.Solves t17266 goal := N17266.conclusion
theorem solve17265 : AffineWireTree.Solves t17265 goal := N17265.conclusion
theorem solve17264 : AffineWireTree.Solves t17264 goal := AffineWireTree.combine t17264 l17264 goal solve17265 solve17266
theorem solve17263 : AffineWireTree.Solves t17263 goal := N17263.conclusion
theorem solve17262 : AffineWireTree.Solves t17262 goal := AffineWireTree.combine t17262 l17262 goal solve17263 solve17264
theorem solve17261 : AffineWireTree.Solves t17261 goal := N17261.conclusion
theorem solve17260 : AffineWireTree.Solves t17260 goal := AffineWireTree.combine t17260 l17260 goal solve17261 solve17262
theorem solve17259 : AffineWireTree.Solves t17259 goal := AffineWireTree.combine t17259 l17259 goal solve17260 solve17267
theorem solve17258 : AffineWireTree.Solves t17258 goal := N17258.conclusion
theorem solve17257 : AffineWireTree.Solves t17257 goal := AffineWireTree.combine t17257 l17257 goal solve17258 solve17259
theorem solve17256 : AffineWireTree.Solves t17256 goal := N17256.conclusion
theorem solve17255 : AffineWireTree.Solves t17255 goal := AffineWireTree.combine t17255 l17255 goal solve17256 solve17257
theorem solve17254 : AffineWireTree.Solves t17254 goal := N17254.conclusion
theorem solve17253 : AffineWireTree.Solves t17253 goal := N17253.conclusion
theorem solve17252 : AffineWireTree.Solves t17252 goal := AffineWireTree.combine t17252 l17252 goal solve17253 solve17254
theorem solve17251 : AffineWireTree.Solves t17251 goal := N17251.conclusion
theorem solve17250 : AffineWireTree.Solves t17250 goal := AffineWireTree.combine t17250 l17250 goal solve17251 solve17252
theorem solve17249 : AffineWireTree.Solves t17249 goal := N17249.conclusion
theorem solve17248 : AffineWireTree.Solves t17248 goal := N17248.conclusion
theorem solve17247 : AffineWireTree.Solves t17247 goal := AffineWireTree.combine t17247 l17247 goal solve17248 solve17249
theorem solve17246 : AffineWireTree.Solves t17246 goal := AffineWireTree.combine t17246 l17246 goal solve17247 solve17250
theorem solve17245 : AffineWireTree.Solves t17245 goal := N17245.conclusion
theorem solve17244 : AffineWireTree.Solves t17244 goal := AffineWireTree.combine t17244 l17244 goal solve17245 solve17246
theorem solve17243 : AffineWireTree.Solves t17243 goal := N17243.conclusion
theorem solve17242 : AffineWireTree.Solves t17242 goal := AffineWireTree.combine t17242 l17242 goal solve17243 solve17244
theorem solve17241 : AffineWireTree.Solves t17241 goal := AffineWireTree.combine t17241 l17241 goal solve17242 solve17255
theorem solve17240 : AffineWireTree.Solves t17240 goal := AffineWireTree.combine t17240 l17240 goal solve17241 solve17274
theorem solve17239 : AffineWireTree.Solves t17239 goal := AffineWireTree.combine t17239 l17239 goal solve17240 solve17281
theorem solve17238 : AffineWireTree.Solves t17238 goal := N17238.conclusion
theorem solve17237 : AffineWireTree.Solves t17237 goal := N17237.conclusion
theorem solve17236 : AffineWireTree.Solves t17236 goal := AffineWireTree.combine t17236 l17236 goal solve17237 solve17238
theorem solve17235 : AffineWireTree.Solves t17235 goal := N17235.conclusion
theorem solve17234 : AffineWireTree.Solves t17234 goal := N17234.conclusion
theorem solve17233 : AffineWireTree.Solves t17233 goal := AffineWireTree.combine t17233 l17233 goal solve17234 solve17235
theorem solve17232 : AffineWireTree.Solves t17232 goal := AffineWireTree.combine t17232 l17232 goal solve17233 solve17236
theorem solve17231 : AffineWireTree.Solves t17231 goal := N17231.conclusion
theorem solve17230 : AffineWireTree.Solves t17230 goal := N17230.conclusion
theorem solve17229 : AffineWireTree.Solves t17229 goal := N17229.conclusion
theorem solve17228 : AffineWireTree.Solves t17228 goal := AffineWireTree.combine t17228 l17228 goal solve17229 solve17230
theorem solve17227 : AffineWireTree.Solves t17227 goal := AffineWireTree.combine t17227 l17227 goal solve17228 solve17231
theorem solve17226 : AffineWireTree.Solves t17226 goal := AffineWireTree.combine t17226 l17226 goal solve17227 solve17232
theorem solve17225 : AffineWireTree.Solves t17225 goal := N17225.conclusion
theorem solve17224 : AffineWireTree.Solves t17224 goal := AffineWireTree.combine t17224 l17224 goal solve17225 solve17226
theorem solve17223 : AffineWireTree.Solves t17223 goal := AffineWireTree.combine t17223 l17223 goal solve17224 solve17239
theorem solve17222 : AffineWireTree.Solves t17222 goal := N17222.conclusion
theorem solve17221 : AffineWireTree.Solves t17221 goal := N17221.conclusion
theorem solve17220 : AffineWireTree.Solves t17220 goal := AffineWireTree.combine t17220 l17220 goal solve17221 solve17222
theorem solve17219 : AffineWireTree.Solves t17219 goal := N17219.conclusion
theorem solve17218 : AffineWireTree.Solves t17218 goal := N17218.conclusion
theorem solve17217 : AffineWireTree.Solves t17217 goal := AffineWireTree.combine t17217 l17217 goal solve17218 solve17219
theorem solve17216 : AffineWireTree.Solves t17216 goal := N17216.conclusion
theorem solve17215 : AffineWireTree.Solves t17215 goal := AffineWireTree.combine t17215 l17215 goal solve17216 solve17217
theorem solve17214 : AffineWireTree.Solves t17214 goal := N17214.conclusion
theorem solve17213 : AffineWireTree.Solves t17213 goal := AffineWireTree.combine t17213 l17213 goal solve17214 solve17215
theorem solve17212 : AffineWireTree.Solves t17212 goal := N17212.conclusion
theorem solve17211 : AffineWireTree.Solves t17211 goal := N17211.conclusion
theorem solve17210 : AffineWireTree.Solves t17210 goal := AffineWireTree.combine t17210 l17210 goal solve17211 solve17212
theorem solve17209 : AffineWireTree.Solves t17209 goal := AffineWireTree.combine t17209 l17209 goal solve17210 solve17213
theorem solve17208 : AffineWireTree.Solves t17208 goal := AffineWireTree.combine t17208 l17208 goal solve17209 solve17220
theorem solve17207 : AffineWireTree.Solves t17207 goal := AffineWireTree.combine t17207 l17207 goal solve17208 solve17223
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
    have v17207 : Valid t17207 x := by
      refine push_valid 38 t17131 ⟨negLinear l17131, true⟩ x v17131 ?_
      change 0 < evalLinear (negLinear l17131) x
      rw [evalLinear_neg, e17131]
      exact neg_pos.mpr (hneg 4819 (by decide))
    exact solve17207 x (fun j => hw.nonneg _) (weights_mass w hw) v17207
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
