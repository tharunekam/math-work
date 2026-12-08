import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3092 := AffineClosure.positive t3091 l3091
def l3092 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3093 := AffineClosure.positive t3092 l3092
def l3093 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t3094 := AffineClosure.positive t3093 l3093
def l3094 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3266 := AffineClosure.negative t3094 l3094
def l3266 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3267 := AffineClosure.positive t3266 l3266
def l3267 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,-1]
def t3403 := AffineClosure.negative t3267 l3267
def l3403 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3404 := AffineClosure.positive t3403 l3403
def l3404 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3405 := AffineClosure.positive t3404 l3404
def l3405 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3406 := AffineClosure.positive t3405 l3405
def l3406 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,-1,1,-1]
def t3407 := AffineClosure.positive t3406 l3406
def l3407 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3408 := AffineClosure.positive t3407 l3407
def l3408 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3409 := AffineClosure.positive t3408 l3408
def l3409 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3410 := AffineClosure.positive t3409 l3409
def l3410 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3411 := AffineClosure.positive t3410 l3410
def t3412 := AffineClosure.negative t3410 l3410
def t3413 := AffineClosure.negative t3409 l3409
def t3414 := AffineClosure.negative t3408 l3408
def t3415 := AffineClosure.negative t3407 l3407
def l3415 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3416 := AffineClosure.positive t3415 l3415
def l3416 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3417 := AffineClosure.positive t3416 l3416
def t3418 := AffineClosure.negative t3416 l3416
def l3418 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3419 := AffineClosure.positive t3418 l3418
def l3419 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3420 := AffineClosure.positive t3419 l3419
def t3421 := AffineClosure.negative t3419 l3419
def t3422 := AffineClosure.negative t3418 l3418
def t3423 := AffineClosure.negative t3415 l3415
def l3423 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3424 := AffineClosure.positive t3423 l3423
def l3424 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3425 := AffineClosure.positive t3424 l3424
def l3425 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3426 := AffineClosure.positive t3425 l3425
def l3426 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3427 := AffineClosure.positive t3426 l3426
def t3428 := AffineClosure.negative t3426 l3426
def t3429 := AffineClosure.negative t3425 l3425
def l3429 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3430 := AffineClosure.positive t3429 l3429
def l3430 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t3431 := AffineClosure.positive t3430 l3430
def l3431 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3432 := AffineClosure.positive t3431 l3431
def t3433 := AffineClosure.negative t3431 l3431
def l3433 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t3434 := AffineClosure.positive t3433 l3433
def t3435 := AffineClosure.negative t3433 l3433
def t3436 := AffineClosure.negative t3430 l3430
def t3437 := AffineClosure.negative t3429 l3429
def t3438 := AffineClosure.negative t3424 l3424
def t3439 := AffineClosure.negative t3423 l3423
def t3440 := AffineClosure.negative t3406 l3406
def l3440 : Linear 13 := ![1,1,-1,1,-1,1,-1,-1,-1,1,-1,1,1]
def t3441 := AffineClosure.positive t3440 l3440
def l3441 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t3442 := AffineClosure.positive t3441 l3441
def t3443 := AffineClosure.negative t3441 l3441
def l3443 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t3444 := AffineClosure.positive t3443 l3443
def l3444 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3445 := AffineClosure.positive t3444 l3444
def t3446 := AffineClosure.negative t3444 l3444
def l3446 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3447 := AffineClosure.positive t3446 l3446
def t3448 := AffineClosure.negative t3446 l3446
def t3449 := AffineClosure.negative t3443 l3443
def l3449 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3450 := AffineClosure.positive t3449 l3449
def t3451 := AffineClosure.negative t3449 l3449
def l3451 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3452 := AffineClosure.positive t3451 l3451
def t3453 := AffineClosure.negative t3451 l3451
def t3454 := AffineClosure.negative t3440 l3440
def l3454 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t3455 := AffineClosure.positive t3454 l3454
def l3455 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3456 := AffineClosure.positive t3455 l3455
def l3456 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3457 := AffineClosure.positive t3456 l3456
def t3458 := AffineClosure.negative t3456 l3456
def t3459 := AffineClosure.negative t3455 l3455
def t3460 := AffineClosure.negative t3454 l3454
def l3460 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3461 := AffineClosure.positive t3460 l3460
def t3462 := AffineClosure.negative t3460 l3460
def t3463 := AffineClosure.negative t3405 l3405
def l3463 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3464 := AffineClosure.positive t3463 l3463
def l3464 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3465 := AffineClosure.positive t3464 l3464
def l3465 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3466 := AffineClosure.positive t3465 l3465
def t3467 := AffineClosure.negative t3465 l3465
def l3467 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3468 := AffineClosure.positive t3467 l3467
def t3469 := AffineClosure.negative t3467 l3467
def l3469 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t3470 := AffineClosure.positive t3469 l3469
def l3470 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3471 := AffineClosure.positive t3470 l3470
def t3472 := AffineClosure.negative t3470 l3470
def t3473 := AffineClosure.negative t3469 l3469
def t3474 := AffineClosure.negative t3464 l3464
def l3474 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3475 := AffineClosure.positive t3474 l3474
def t3476 := AffineClosure.negative t3474 l3474
def t3477 := AffineClosure.negative t3463 l3463
def l3477 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3478 := AffineClosure.positive t3477 l3477
def l3478 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3479 := AffineClosure.positive t3478 l3478
def l3479 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3480 := AffineClosure.positive t3479 l3479
def l3480 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3481 := AffineClosure.positive t3480 l3480
def t3482 := AffineClosure.negative t3480 l3480
def t3483 := AffineClosure.negative t3479 l3479
def l3483 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3484 := AffineClosure.positive t3483 l3483
def l3484 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3485 := AffineClosure.positive t3484 l3484
def l3485 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3486 := AffineClosure.positive t3485 l3485
def t3487 := AffineClosure.negative t3485 l3485
def t3488 := AffineClosure.negative t3484 l3484
def t3489 := AffineClosure.negative t3483 l3483
def l3489 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3490 := AffineClosure.positive t3489 l3489
def l3490 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3491 := AffineClosure.positive t3490 l3490
def t3492 := AffineClosure.negative t3490 l3490
def l3492 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3493 := AffineClosure.positive t3492 l3492
def t3494 := AffineClosure.negative t3492 l3492
def t3495 := AffineClosure.negative t3489 l3489
def t3496 := AffineClosure.negative t3478 l3478
def l3496 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3497 := AffineClosure.positive t3496 l3496
def l3497 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3498 := AffineClosure.positive t3497 l3497
def l3498 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3499 := AffineClosure.positive t3498 l3498
def t3500 := AffineClosure.negative t3498 l3498
def t3501 := AffineClosure.negative t3497 l3497
def l3501 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3502 := AffineClosure.positive t3501 l3501
def t3503 := AffineClosure.negative t3501 l3501
def l3503 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3504 := AffineClosure.positive t3503 l3503
def t3505 := AffineClosure.negative t3503 l3503
def t3506 := AffineClosure.negative t3496 l3496
def t3507 := AffineClosure.negative t3477 l3477
end W113Vega13.C00

namespace W113Vega13.C00.N3411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9b5754ae695637b21e62c6,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13c020a390538052e012846243c2304210620061d0c1c021902122803411b]⟩,⟨2,0x82d2b07fce2a7f7c3110a8,0x1010010000112,[.raw 2 0x1df7fd7 19 0x139020538052f052b021d041c021702120f0f]⟩,⟨2,0x79a22f0e399e53147554de,0x1010010200110,[.raw 2 0x1df7fd7 19 0x13b020538052f052b021d041c021702120f0f]⟩,⟨2,0x9339ea829f4bb6113d6e1c,0x1210010000110,[.raw 2 0x1df7fd7 19 0x137020538052f052b021d041c021702120f0f]⟩,⟨2,0x4848210818e86fd4286f00,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013c02]⟩,⟨2,0xb9004fccf7d993fc5d9fb6,0x1001010100210,[.raw 2 0x1f777f7 8 0x13c02012e020604]⟩,⟨2,0x70b96d3149efac2b76285a,0x111021000011,[.raw 2 0x357dff5 23 0x12c0205390537052b0a2402200219041802170a030f13]⟩,⟨2,0x34f09aab28236251cd0cf2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x731b36504e52ebbe54bc02,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5390537052b0a2402200219041802170a030f13012c02]⟩,⟨2,0x49daa04af8d27f33947b8,0x101001211011,[.raw 2 0x377dd75 21 0x538052f052b1423061d021902121e030f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3411.length) := [(0x2abd9521c1d16bc956e430,3,13),(0x41e2959ce5011a1604f4fbc,3,26),(0x1851d4013af6ffd7a27ecf8,3,27),(0x3298ae950004e8c71ecf2ec,3,33),(0xe1c0baa3144c3f818a2ba0,3,38),(0x17c62d9d0a7354412f9048,3,41),(0xe664b9955aff8cadc64970,13,25),(0x1cfe638fcbb4ee80d17bdac,13,45),(0x1a98e09ea18358b47e83f12,13,55),(0x7dcb2d771e71c4cdb74b74,14,25),(0x8f759d3ee67d5858880e8c,15,43),(0x23d6653484f5bc852eebe50,15,57),(0xc509769b4f38d004266cf8,16,24),(0x4061534a9ce1cece60443c,16,55),(0x86873c31e5b19877568f38,17,36),(0x8f170ceaa104202545260c,17,55),(0x5bfd7ad0ff582c643535d0,18,18),(0x5562b815c2caa22f92d210,18,25),(0x169cec36d9876fba66afc54,18,56),(0x7136f76ec5d3bd22b3c1f8,20,24),(0xd1d0a64434ea74cde6624,21,35),(0xb52cf55fcab56421617622,21,56),(0x75dc87ac683e15eeabc652,22,56),(0x41549c42b46871517ff7e8,23,29),(0x1e0f0cc0a4337a2d5b8e74,24,24),(0x1753517bcee1ac45eb1e42c,24,25),(0xc993e4a516a0fcaa115ea4,24,29),(0x352fe1a378fd7c6061ab24,24,48),(0xb7beec03325a4c419ef45a,24,59),(0x206d9d2a7dd4579e0037d0,25,29),(0x33d0fe32b08760f61d9588,25,33),(0x22997ff641dd86e26e440,25,40),(0xd8ba7e6c34a89772f296a2,25,46),(0x95ab900801b3e9ad3874a0,25,48),(0xd789ff7fe73af0d0eea7e,25,52),(0x49006ce564eea9b6925302,25,54),(0x1bbf91e3813e7707795fb88,26,36),(0xc05acb4e02b5580e9a2376,26,45),(0xa5e8673000b54b50b0a6c2,26,55),(0x4ee104cdb5a4745553f324,26,57),(0x12307a5c42122e03e842810,28,32),(0xa153370434716211ddbbc,28,40),(0x91a12c57ae1dc0476a6b40,28,44),(0x587a50a6fcfa0b1522d7ec,29,30),(0x2fc2bfa17469214d4d8c,29,39),(0xe35fa19d3f98cc67d63fce,29,45),(0x1485b9f85cb61a01aa76fa0,30,57),(0xa1484ba1f51592686e7d32,31,57),(0x4a7ed37a700a856987c578,32,32),(0x80f50672f4deb153557e,32,40),(0x756876f98a7143f0e76a2,32,44),(0xfc6e8efefb2955344425ee,32,50),(0x1d21a8eaf6a759430534028,32,56),(0x33cca7c574b105d75cc1bc,32,57),(0x4cd54a26b6186610ff8fb88,33,36),(0x9a987f57a8aaf509239626,33,55),(0x144df1707773b900fea854,33,56),(0x139065672975667664f3426,33,57),(0x3620ea81ba59588aeb0320,35,40),(0x48c3fc8350dc0f8365b8e,35,42),(0x9a8fe59218d0c2a742697c,36,38),(0x1072988be2d39fc143701f,38,43),(0x94e8d91d972e219922520,39,44),(0x2808264544ae4548bf77a2,39,47),(0xe337ae085b82547384b9e,39,55),(0x1ebd4c828bb41f9d257ecd,39,58),(0xca87458ca723e89265413,39,60),(0xdbd0adb02849f243c581,40,40),(0x1ed77bea8f2bd8a626b740,40,43),(0xe3596cd4e798896311526,40,50),(0x2031db405d06405588368f,40,53),(0xe96056522bf9e8cee09c8,40,56),(0xf6d106cc2c557713450c2,42,57),(0x2a4c7704d78a94348adcd7d,44,44),(0x559b210e3cb615cb12cb51,44,53),(0x1b0cde863f41cf96601b250,49,56),(0x4dae9d0e69e4c9034442e8,50,50),(0x249571f1a2328c678fecca,51,56),(0x51d3c1b15a021f66e4a9b5,52,55),(0x4264feebbef2fd0ea52e12c,53,59),(0x1638e2b6bb3798be19a9a1,55,55),(0x125bde1ebb024f177c76ec5,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3411

namespace W113Vega13.C00.N3412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x58753c8d924005e5d477e,0x1010010200110,[.raw 2 0x1df7fd7 19 0x13b020538052f052b021d041c021702120f0f]⟩,⟨2,0x10705f4d5f94248c332f3a,0x1020010100110,[.raw 2 0x1ff77d7 8 0x13b02013c020904]⟩,⟨2,0x56146df5810f3a30b9c44,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f020f3c05380f32052b1423041d021c021902131413]⟩,⟨2,0x18da8cdc395fc41a84f28c,0x110101021001,[.raw 2 0x35ddf7d 29 0x13c02053b14370a3505300a2f0f2b0a23081d021a0a19081802112319]⟩,⟨2,0x1636d407af0240b0758274,0x110101000210,[.raw 2 0x35ddff7 19 0x13a020a3c05380a361423021a061802120f0f]⟩,⟨2,0x32cf51b68741ef2b437ea,0x1010010000211,[.raw 2 0x1df7ff5 19 0x139020538052f0220021d021c021802110a0f]⟩,⟨2,0x1e0491135247644d98ac3a,0x1010010000112,[.raw 2 0x1df7fd7 19 0x139020538052f052b021d041c021702120f0f]⟩,⟨2,0x1a027d7feb3f1387c23c7c,0x110101010021,[.raw 2 0x35dddfd 31 0x1e3c0f3b053905380537052d0a2b14240221101d081902130210371b012f02]⟩,⟨2,0x5f517e73fa703c5fef02,0x1210010000110,[.raw 2 0x1df7fd7 19 0x137020538052f052b021d041c021702120f0f]⟩,⟨2,0x38832f8515482eeb83454,0x1001010120110,[.raw 2 0x1f777d7 29 0x53b14370a3505300a2f0f2b0a23081d021a0a19081802112319013c02]⟩,⟨2,0x4c90f888117ccc29a3750,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0xad1cf57d579b7609e207c,0x1001020101110,[.raw 2 0x1f7f757 23 0x12f02143c053805370a320a2c052b021d041904180f13]⟩,⟨2,0xc91f55e51db6096e07a2a,0x1001010111201,[.raw 2 0x1f7757d 19 0xa3c05380a361423021a061802120f0f013a02]⟩,⟨2,0x15edc3b34d7c81c09647c8,0x111021000011,[.raw 2 0x357dff5 27 0x12c020a3c053b053805370530052f052b0a240219061802171417]⟩,⟨2,0x4d31e0f2a30f512bcb62,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x638afb0adb8a75d326450,0x1200100111100,[.raw 2 0x1fdf55f 23 0x53c0f3705340a30052f142b0219021806121e13012c02]⟩,⟨2,0x4e24848b325427ef982e,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3c053b053805370530052f052b0a240219061802171417012c02]⟩,⟨2,0x241f0f167fa17451c1026,0x1100100111200,[.raw 2 0x17df57f 23 0x53c0f3705340a30052f142b0219021806121e13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3412.length) := [(0x7a66ac44340bce9b9b7dc,9,40),(0x302e0d110a71de985eea56,13,56),(0x13144230b1a1355fd0bf3e,14,56),(0x3ce89a453e91fc9582958,15,43),(0x1f8a60f32d493f5fb36740,15,57),(0xca68e5e1f269fb2192238,17,19),(0x32094b5e06f5dece5aa08,17,25),(0xab108330605d0bb016510,17,36),(0x943114a6849d8bfc39ce,17,39),(0x56265bb15b06bbbf9ec76,17,52),(0xe82606512f121e6a42894,18,25),(0x593c71cc9e76c2f5a526,18,38),(0x8e778381f704c5ca26614,18,43),(0x45fd594958762016aa8c88,18,55),(0x90e6dd3b53b7407f6e3ec,19,24),(0x210f130f147039823f9a70,19,25),(0x100457c0ef275efadc40aa,19,43),(0x302c05e8bde6de6092259c,19,55),(0x3853ce9a64535fbe67424,20,25),(0x13004ff77dac7630fcfaa,21,44),(0x264d7c83b1a6812f3a490,22,24),(0x1090e81dce9b276895484,22,25),(0x34965bbda2d13c07645438,22,56),(0x124c650a6e5c978e7f50ee,22,59),(0x11209b0c704c5fc7b33280,23,29),(0x3ce89a453e91fc9582958,23,55),(0x13164e30bae67d57e8bfd4,24,24),(0x356b727e5e56486020ce6,24,41),(0x340cacee28ac39b2e76d4,25,26),(0x91fae7cb243a5ae265a00,25,29),(0x1b929ce52280de3d6ec18,25,39),(0x271c096cd49a79e19b57a,25,42),(0x1902cef3d2aa46a5102d58,26,26),(0x5ff900b5773136e10ef98c,26,55),(0xeb777c86155f2a1ca997c,27,29),(0x5d462af059d6b8baa9922,28,40),(0x12bb88cf5be805e9df0f1c,29,29),(0x13c3e5e5098aec21092,29,38),(0xb3b1154d92e2278157aa,29,39),(0x8ce687c740d6bc04adc8,29,40),(0x2702f9fac4d5cfa9e7d4e8,29,56),(0x5e75b32fef5b6273ccc72,30,48),(0x121b4d2b52a207135f1b62,30,57),(0xb916c8a8c4c6f043d667c,31,32),(0x1cd1d47891281634dfe8ac,31,55),(0x774b835dd61ecfea5fdfe,31,57),(0x897259cee489b893d7fbc,32,32),(0x1077576184d3a97c9aa00,32,42),(0x2e342305001c37dac74cce,33,55),(0x3be1f908ff04d9e28f976c,33,60),(0x5334ac3a00074a59837fc,34,38),(0x11944ff3ad95fbecb1034,35,40),(0x4c90441d7d0f28999c022,35,42),(0x1e27e7fad351cb280767d2,36,38),(0xd3aa1c77153559b0b52,38,39),(0x65c1634254aca25d918bb,38,44),(0x156141bbeb7712de75bda,38,47),(0x165e47b7e3b80936b0c49,38,52),(0x1f781d202a94be2b85f7,38,58),(0x692458da7d8172adbfa1f,39,44),(0x16c18e92925a9810e8655,39,45),(0x38e4953f3f1f93539f295,39,47),(0x30fde884b60f43f0af25e,39,55),(0xab4c9af7902dd867295e9,39,58),(0x3f512062d7cdba48f4b8a,40,43),(0x20d96d34e41b4aaad24de,40,44),(0xc6f6f600daf7598a2a4b6,40,47),(0x44d21f6ff780666b1ba09,40,54),(0x5aa0c79521963410bd043,41,56),(0x131103a927edb387b6340d,41,60),(0xc84cfdfd8df33c7f88d3,42,50),(0x7d443f80df3a9347c262,42,53),(0x6f480a9690f2e4de21e68,42,57),(0x3bf3ea674d31216d80dbb,42,59)]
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
theorem conclusion : AffineWireTree.Solves t3412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3412

namespace W113Vega13.C00.N3413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb0631c4888a5ef1e65dda94,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f02193b19390a381e320a2b01283c2464230a20161d021c04190412411b]⟩,⟨2,0x83800add35835c7304649c4,0x110201000110,[.raw 2 0x35fdfd7 25 0x13a023c3b2339022832244622061a0e190e180a1414035515]⟩,⟨2,0x3035c93ace38a86a0d23808,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0203a93b01af39323701fa32192f03290228322403c2221e1d6e194618039019]⟩,⟨2,0x2bd99649de5db4240e10c22,0x1010210100110,[.raw 2 0x1df77d7 27 0xf3a14391e3205300f2b0a24021e061d0e190a1408104117013b02]⟩,⟨2,0xd752b5678021e9b472e1ce,0x210101000110,[.raw 2 0x3dddfd7 34 0x13a0201c33b2d390a38019637372f372b09280182230196222a1a1619041201e119]⟩,⟨2,0x2ce75be095c1ca8cb78b770,0x1010210100100,[.raw 2 0x1df77df 8 0x13202013b020104]⟩,⟨2,0x1480ab2798b114c9fc1fc52,0x110201010011,[.raw 2 0x35fddf5 27 0x53b0539053714240a230220061d02190a030f13013b0132012f06]⟩,⟨2,0x797df0574b01a61ec62a456,0x110101010021,[.raw 2 0x35dddfd 23 0x53b0539053714240a230220061d02190a030f13012f02]⟩,⟨2,0x4678a6f286bdd489b37c2a0,0x1010010000112,[.raw 2 0x1df7fd7 19 0x13902053b0538052f052b061c02170213140f]⟩,⟨2,0x3277aa4b5abfeb28712c378,0x1210010000110,[.raw 2 0x1df7fd7 19 0x13702053b0538052f052b061c02170213140f]⟩,⟨2,0x569cb4de7f5c9390960f66e,0x100100111200,[.raw 2 0x37df57f 32 0x12b024b3b7d394b36643519311930322d02280227012632232819141101c81b]⟩,⟨2,0x8170826376ca29134846ee,0x1010010000211,[.raw 2 0x1df7ff5 32 0x13902643b01913501f52b062702261620141d141c021b161a28193c1102de19]⟩,⟨2,0xdaeccdb333f802e38d9fc2,0x1001010001211,[.raw 2 0x1f77f75 21 0x13b0139012f060532052b0420021d0219020e0a0d]⟩,⟨2,0x2ecf0d95cabc1ae4ac80768,0x110001000112,[.raw 2 0x35fdfd7 31 0x13b013a01390223083c3b2339022832244622061a0e190e180a1414035515]⟩,⟨2,0x418c85517095bad37882bfc,0x110101200100,[.raw 2 0x35ddfdf 27 0x13b013a0132022308053b053905371422021d0619021828030f11]⟩,⟨2,0x12e9d39aa0ce8ec1016092,0x110101201100,[.raw 2 0x35ddf5f 27 0x13b0132012d022308053b053905371422021d061902180a030f11]⟩,⟨2,0x359d23bbb72a25536673bc8,0x1001010111021,[.raw 2 0x1f7757d 21 0x53b053905371422021d0619021828030f11013a02]⟩,⟨2,0x191d062986db3708acd7894,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02323b64391937322c0128042732230a1d0a191412140d019617]⟩,⟨2,0x2480dd2db57f028c7076a00,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0x484ec79674062a046a7951a,0x111021000011,[.raw 2 0x357dff5 23 0x12c0205390537052b0a2402200219041802170a030f13]⟩,⟨2,0x1034c2a1edbc837a8c2e2f6,0x101201011001,[.raw 2 0x377dd7d 27 0x13b020f3a14391e3205300f2b0a24021e061d0e190a1408104117]⟩,⟨2,0x1017dda6fed775944f7aae,0x110101000201,[.raw 2 0x35ddffd 29 0x23b013a0139013202230a0537052f0220021d021a021902180a030a11]⟩,⟨2,0x405ea0aef425a47d2ce247c,0x1001010210011,[.raw 2 0x1f77df5 27 0x53b053905371422021d061902180a030f11013b0132012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3413.length) := [(0x1089d3067e6a1178a18aef8,13,25),(0x71b9c5685af59198a02ed00,13,52),(0x70c1b162995b1eed076775c,13,55),(0xcdc223a9ef4172ac14d7f0c,14,55),(0x6a69073f4ef80eedbd13b08,15,18),(0x7b79e026d5c77673874aac8,15,43),(0x153def6d5815c28b0fc64dbc,16,57),(0xb2510883a884f0c30562798,17,55),(0x4901ba5b6afe0518e0ed400,18,18),(0x1d37fd27a974c5ea61c2f70,18,24),(0x6639b7831472cb0342b0370,19,25),(0x520f361dbf772a705ba0ad2,20,50),(0x1e37852ea104790479ceb6c,21,44),(0x16767c149d54a7c3be1a1c4,22,22),(0x4d9decb587a2123014bb694,22,24),(0xb0be921c6b43cace57f9c0,22,25),(0x140bbbe35d445da97e93313c,22,56),(0xae6b6f85dc565ecaa4e1e0,23,28),(0xc98e8fd75b8d85602245f0,23,40),(0x9f32230e45c837c155a0d16,23,55),(0x65c8babb7379068f6eaee08,24,35),(0x259499c15a9327f6fabc72,24,40),(0x22cf7fc98fe5356bbe0da6,24,41),(0x8755184a8b8f0fc7db20a14,24,50),(0x53f73269ff23788ef4ac2,25,38),(0x19795bf4b35490b5add10a4,25,39),(0x731e49708dcbaef945842a,25,41),(0xc10d91380396142a2c306dc,26,34),(0x80c3b7cb58f1d29070860fc,26,55),(0xee83312705012a21001e9b2,26,57),(0x87c22ba5ef6cae044da0024,27,29),(0x3bef379f0d1761f5f65590,28,31),(0x5e1024b2690b06aca08c494,29,29),(0x640108a61e80d0a687341b4,29,32),(0x6348ed530b63cbe3086b72,29,42),(0x9822ac16bfe81a7e2f882a,29,53),(0x9a58783a1d32b2a3767bab8,29,56),(0x35f72f95728f6236a4e7ff0,29,58),(0x5a0e6b13eb8b3989f4b197a,30,57),(0x7434e39c7ae6f3d492f4f20,31,32),(0xdafed508dbd69391b129e00,31,55),(0x11adf27874965be21dd978d6,31,57),(0x1cba4e0a89fc1244f89b456,32,40),(0xea977350d77e1c90832ad6a,33,43),(0x42b5a648bf3f0e1b37a6ca2,33,52),(0xb5a0af0eefcfa38f8cf9b8a,33,55),(0x17e13294389f9855bd0e176,33,56),(0x984461bfc2f43de1ad77b6e,34,38),(0x85f536a87d6a751f6b741c0,36,38),(0xc4ae4ed5c7a5a6754d718,38,40),(0x12845423929260b78b9d89c,38,55),(0x1d5c37aec37dfbb59c68fc6,38,58),(0x1a268350626f0b16b485f9,39,39),(0x28508260fbcbbe78079bfc6,39,44),(0x5f377c55c6ff479efea410,39,45),(0xcebe909e58d0f8b186fe0d,39,55),(0x2ab685fae269f2fb8d745ca,39,58),(0x1f030bb4f42864324e5134,39,59),(0x1d9645ab2a843fdde37644,40,40),(0x3ca0308325dab04cebf6e9,40,47),(0x4b7d5d2ed04a14de0d0d2f4,40,53),(0x475a6c1e9ee1219a459a12,40,56),(0x1d14bd9cf07a27d0fc10653,40,59),(0x1760e87cc9586c86c61bc66,41,43),(0x3d8c26797c173b654f3c42d,41,57),(0x2f1d96718011663924f7b80,41,59),(0xeb9ab357926f4681a4a708,42,43),(0x20f582bc322fe84036a9ba8,42,57),(0x594ca7429801e34283d75c3,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3413

namespace W113Vega13.C00.N3414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb217095defd0e80384bbce,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013a02]⟩,⟨2,0x26e0f347da79d82a85bc376,0x110101001120,[.raw 2 0x35ddf5f 31 0x12d022d3a193905380f37142f0f2b0a243222161d1a190618021304105f1b]⟩,⟨2,0x15bd11cdcfc941c879f9a0a,0x1210010000110,[.raw 2 0x1df7fd7 19 0x137020538052f052b021d041c021702120f0f]⟩,⟨2,0x258a501ecee4ec9d767d2ee,0x1010010000112,[.raw 2 0x1df7fd7 19 0x139020538052f052b021d041c021702120f0f]⟩,⟨2,0x174f20b2dcd97c272991bb0,0x1010010000211,[.raw 2 0x1df7ff5 19 0x139020538052f0220021d021c021802110a0f]⟩,⟨2,0x214df8b4de765d78b521fc8,0x110101020110,[.raw 2 0x35ddfd7 27 0xa3905380f3705310f2d052b02210a200c1d081908182317013a02]⟩,⟨2,0x3c1bf07fbf18bab047914e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0xbf185cf4392f13229bc6cc,0x1001010121001,[.raw 2 0x1f7777d 27 0x13a020a3905380f3705310f2d052b02210a200c1d081908182317]⟩,⟨2,0xc6342c27e915f12719f026,0x1001020111001,[.raw 2 0x1f7f57d 25 0x13a020538053705320a2d0a2c0a240220021d021904180f15]⟩,⟨2,0xa36b8c8449d1e26576667c,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053a05390537052d052b0a2402200219041802170f15]⟩,⟨2,0x530a3cfa87dabc1aac3a64,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a05390537052d052b0a2402200219041802170f15012c02]⟩,⟨2,0x98a3613602920fd465bb74,0x1200100111100,[.raw 2 0x1fdf55f 23 0x53a0f3705340a30052d142b0219021806121e13012c02]⟩,⟨2,0x24da937a14b900557b5bf8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x85bcede9119cc5fb025042,0x1001010110021,[.raw 2 0x1f775fd 31 0x2d3a193905380f37142f0f2b0a243222161d1a190618021304105f1b012d02]⟩,⟨2,0x5484e72d32a02e9c8d424,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x13a0132012d060538052f052b1423061d021902120f0f]⟩,⟨2,0x94e91e6412bc4ed785e346,0x101001210011,[.raw 2 0x377ddf5 23 0x538052f052b1423061d021902120f0f013a0132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3414.length) := [(0x168778dcc45680f32c9886,3,40),(0x2ac814babda7f55c410eb4,13,25),(0x67453a76fbce32a125acdc,14,25),(0x9e16ab56697584fad4ee18,14,29),(0xc2490c9fd004a8c0861e1a,14,55),(0x3abb83fd2388b5339af7de,15,57),(0x39009bcd6f7c8b2e77c2d70,16,45),(0x998284173a5e9e32e4ef28,17,25),(0x29dd4804808789b7f1d936c,17,29),(0xb39600ee7fb22024a4f2cac,17,36),(0x5b959206d1be6c2249447ea,17,47),(0x3f60ed19348f5a19f595302,17,55),(0x14dca4f8a05e4f47cbf36ac,18,18),(0x24926331c7878d0e6036aec,18,24),(0xf1f9f1c5588a6b4dd240bc,18,25),(0x20a7a52d9955fa1289dcb0c,20,32),(0xdb88bde46e109651f9913e,20,43),(0x9519fd987cf6b6f119b71ea,20,53),(0x1f6d3df46294a944efb96e8,21,29),(0x8b33722ca0dfd8a068ca20,22,24),(0x59c82a8412d91340982be0,22,25),(0x86b732e514eb1aec593808e,22,43),(0x2dce31005527ff4992b69e,23,40),(0x1835a3edcb0c4929016a48,24,24),(0x1b88bae30768e061c20aa2,24,39),(0x4bd61855781317a9dd9e96,24,40),(0x6025ad01c225ed4ed5cae26,24,50),(0xc945e2d36fa26344c0126c,25,25),(0x135c035bd7b8386808536cc,25,29),(0x9813ef510d2fcd2dafc1a9c,25,35),(0x1459d8fcde6d0af12716cc,25,39),(0x176848dbca40852f2a20714,25,49),(0x1f72eb7109715f82be02e0e,25,55),(0x185a188cd1801c9c0eb6e60,26,29),(0x1dcb52937968373496a4aee,26,47),(0xa758f02ef12d7912f5de462,26,55),(0x31ddb74cc0796ef47477fd6,26,57),(0x1f5dfde8f3c1f2e3e8e1914,27,29),(0x16d8862db0afb8cedc50b88,28,29),(0x12f2ccbab7cf8a0640ae030,28,30),(0xe43e306e0a0756fea493f4,29,30),(0x26fdc2cefc021a553d9fd88,29,32),(0x211a228ea98c6d4e773992c,29,33),(0x20d02a66ced10909acb194,29,42),(0x14646f1d82eba18c4c5a9a4,29,56),(0x52d7b85461bd9ffcce337f4,30,35),(0x3eb2f44d07786458024670,30,45),(0x58e26ca037156d71e33b68,30,48),(0x88358bde24ab34908876ad0,31,57),(0x56d25c84a716f9a9dcea7c,32,32),(0x58fd4fef00c07b79c40716,32,45),(0x488a52271bfe434d14e6126,33,43),(0x39d11661f210c29dbbde4f8,33,45),(0x53dc44f57f3e8034536978c,33,55),(0x14111b51779e231b9336492,34,38),(0x11c27a45145efbf98da9590,35,41),(0x23f8de1199e09082aaa520,36,38),(0x80c78b9e60a3d60ef2f976,36,40),(0x17ddb48b6c01a9fc64af5c,36,42),(0x464c34b8756b96ca131d59,38,43),(0x20041f1974aa27bd539232,38,47),(0x50f2cc91c94fa5fddb6c9f,38,55),(0x13f646e62d6b14e2ab00213,39,45),(0x7d01708b3c707ea556262e,39,56),(0x17cb9c1b098bd32762a27,40,40),(0xe064b4c15f8d2c70dc5da3,40,44),(0xdcbb6859a10c6448773571,40,45),(0x43e4186ca55ba005f1ac81,40,56),(0x2f08f837b0ebd4703e4a6f,41,45),(0x2fbfc1bfe97b046418b0e4,42,47),(0xac575d87110f68fc6b1291,42,55),(0xa8f8bcd4a2412bd86bfa65,42,57),(0x2b099b9b2b2d955d1365445,43,48),(0x1cb396a30141a1354ba9cf9,50,50),(0x2bffdd9505005f7004a5fb,52,52),(0xb8567d574705e0e3785939,52,55)]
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
theorem conclusion : AffineWireTree.Solves t3414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3414

namespace W113Vega13.C00.N3417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5b6728cc87cf0bb412ee2c0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x6681dd8683989ca34dcfd86,0x1210010000110,[.raw 2 0x1df7fd7 19 0x137020538052f052b021d041c021702120f0f]⟩,⟨2,0x8f0630fc6a1f2bb4a823f3e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013b022404]⟩,⟨2,0x31f6b1de3ddf4280af706aa,0x1011010000211,[.raw 2 0x1d77ff5 19 0x136020538052d0a2b0420021902170211140f]⟩,⟨2,0x18a61766826927b177ba9cc,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304013b02]⟩,⟨2,0x7ef0a2a67557abff037c800,0x110101010021,[.raw 2 0x35dddfd 8 0x13b022404012f02]⟩,⟨2,0x2acd0fefa763e94c981426,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0xf47957214593ed9111944c,0x111001020011,[.raw 2 0x357dff5 23 0x13b02053a053805370a30052b0a240219061802171413]⟩,⟨2,0x240d9482a1f36a558347214,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020132020304]⟩,⟨2,0x45acbaa24c97a5e548b0816,0x1000110121100,[.raw 2 0x1fd775f 23 0x53a053805370a30052b0a240219061802171413013b02]⟩,⟨2,0xf382e5757a8cd7706de306,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11a70364f3f1baeb142a70c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x32f4af764a566a9dd74c1d6,0x110021001011,[.raw 2 0x35fdf75 17 0x13a020532052b021d02190418020e0a0d]⟩,⟨2,0x3f932dc54aac151d45e102,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053a053805370a30052b0a240219061802171413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3417.length) := [(0x2004e85f9fc630565fa35da,3,40),(0x11f7c1835a6ef568f38a404,13,25),(0x7fbf198fe332bf106f56e4,13,46),(0x33189604d135c1485dcc444,13,52),(0x413414c0d659c6fcc20d47a,13,54),(0x96839e6c785d8d23821ea54,13,55),(0xe2e3063783c29cd6c790fb2,13,56),(0x40432832a0001b2868de9fc,14,25),(0x92c5fa6d27889c73f41ee54,14,58),(0xffc9a974cc57516398324d4,15,48),(0x49878178af03e89f3641e74,15,56),(0x1076d302e80724f508f8a962,16,56),(0x242b647c334e433bdfebbfc,17,25),(0xf67ed07d2a0abb27d8716c,18,25),(0xd505797219dc488ebc67d22,18,47),(0x79dac0be6f82401fb93286e,20,50),(0x2971d9ee81feb6e1b78b14e,20,53),(0x2ec52178c31c8941daa1afa,20,56),(0x238b3174e7d4901e508a5e2,21,47),(0x44b6bf7ba658dd1b270591a,21,56),(0x4a17bc84ca17f64061e897c,22,22),(0x108692c211c8a950f6ad9880,22,35),(0x12295e218552f2fea13dd62,22,50),(0x889ba039b50eee87ac0df9a,22,58),(0x36db858bf5ab9586d189a24,23,25),(0x5c42fd52ae84da75706f00,23,26),(0x1a7bd13232d6e58e8613e14,23,29),(0x6c761f8d1e22e7d0611c0fe,23,55),(0x8dfe550fa80b1a6d98da2ae,23,59),(0x2bdccbc6ba98a8090071160,24,25),(0x3dcdf8346e4174c29b3cba8,24,48),(0x3753c32b821263b172b488a,24,52),(0xb464793821b69d4ae01bfa6,24,55),(0x203f9c755903fa7d1c2e2e4,25,25),(0x1f584be32b4cda7b2b65a1c,25,26),(0x1a50b028a72a027c4e7478,25,40),(0xe43c8e43a1175fabeb338fe,25,46),(0x18069c14ee0670d5fde7d44,25,52),(0x7cd0f76279f1639fef89c50,25,56),(0xc80123ff1800235823a50,26,40),(0x27fd6d03ac271db304efb30,26,48),(0x7d6a365ca91e5e91a682432,26,50),(0x1b27d250683fbd82957ef8,26,55),(0xc1825de84a9e41a5a575f8,26,58),(0x45078749350e7c754b11e5c,27,50),(0xc6fd54a35854d58640372de,27,58),(0x10bef6038075e42542ac5b6,28,58),(0x12bce035cfed8de85215c29c,29,29),(0x194cb79461fa880866b8ac,29,40),(0xd6b15f0dc3669a08551f1d2,29,50),(0xf6419e1adb5937b87e41994,31,48),(0x16bdcf433b0d3636bc6dbc0,31,58),(0x77b8671b2c17102d2fbbec4,33,36),(0x6616d5c5ba0b8af6ecef4ba,33,48),(0x58f47008ec2a0331647c040,33,55),(0x162d663fa7bb43795de544ba,33,56),(0x29664ef448ecbb3cda466ba,35,39),(0x5d511f42df951863f8241fe,36,38),(0x1169b93a096d04d9767ede0,38,58),(0x1c90d6a5737df2f62c4e478,39,47),(0xb0e52b3dd21ae1f70d497,39,56),(0x27abe03c94e9f9d48c03e8,39,58),(0xef172311b14d859cad340d,40,43),(0x700606600bf2415e1e33c,40,47),(0x195dcc61c490c5226db702,40,58),(0x6c32a7640be23f0ac6fea7,41,48),(0x5bdfd0a7f796a3fa4301c2,42,48),(0x64809ef525dbe745a717c74,46,46),(0x795660593827bb454d7563e,48,52),(0x1296fd47a0dced344afb2174,48,56),(0xf2ce278f3beb6b5449cfd52,49,52),(0xd3aeacae6ce4a2d15db6296,50,50),(0x278990793f14b340546163e4,50,53),(0xc4d47f0c8c6c875889f2710,51,55),(0x1c0bb287886ba8e3b344526,52,52),(0x65818f001f390df37c6c6f0,52,55),(0x3cf6b626f07514f085f7b92,54,54),(0xae663f0d846f3a4f042831f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3417

namespace W113Vega13.C00.N3420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2e3896b248b3f66c865eb7a4,0x1010010200111,[.raw 2 0x1df7fd5 29 0x413d0f3805370f343c32052e50235a2206210c1d0e1908157319013902]⟩,⟨2,0x51e94376e1120c7a4e5b864c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x9782f6881708358a2a00562,0x1210010000111,[.raw 2 0x1df7fd5 40 0x1fa3d01fa3804bf3701fa3601c83401fa2e04290b2801fa230390221e1d1e19141207b61b013902]⟩,⟨2,0x5ff6866639bbd9f21d9364ea,0x1010010001121,[.raw 2 0x1df7f5d 25 0x13d020a3c053b0f390537052f1e2b01270a22101d10192d15]⟩,⟨2,0x98482df30000220c46cf456,0x211011000011,[.raw 2 0x3d75ff5 23 0x12c02053d193705340f30052d232b041904180c123213]⟩,⟨2,0xdefe296b6b6712d38fe63024,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x40f5f4e255be6c2c9db7f4c8,0x110021001011,[.raw 2 0x35fdf75 17 0x13a020532052b021d02190418020e0a0d]⟩,⟨2,0x4ac37617cf0f0f887d6cc818,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x2ffe0527a745857f0885c1f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x109908f36520fcf38e61dec4,0x111021000011,[.raw 2 0x357dff5 29 0x12c020a3b053a0a370530052e052b0a24022102200619081802171e19]⟩,⟨2,0xf2275a3b4f039a1b32382cc,0x1000120111100,[.raw 2 0x1fdf55f 29 0xa3b053a0a370530052e052b0a24022102200619081802171e19012c02]⟩,⟨2,0x988b749c7581e7dc13f09fc,0x111021010011,[.raw 2 0x357ddf5 25 0x53a0537052e0f2c0420041d021a04190418020d1415013b02]⟩,⟨2,0x6da890a034c8285a5607933e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3420.length) := [(0x58b2df5191da7e90ad191a8,13,13),(0x226793f72a27f0795d540974,13,18),(0x68854083d5da9d85b28fa4ac,13,56),(0x2f96cb5bf9b9b46bdcc0d1c,14,25),(0x5ab120b322d488ddab10a48,14,55),(0x1671e56c54ea041dbdd832052,14,58),(0x33c798e75703fa87587e7de4,15,59),(0x922745a720e2f416c38f5eda,15,61),(0x11728af8f1f8d709692b6b244,16,61),(0x22d843f5258fba5f9cdc4b4c,17,17),(0x9f102e7342b7b51e8e1c32ea,17,47),(0xb785e9dc4721d86d61c312c,17,55),(0x57711a691d29e15cbb3d52fc,18,18),(0x346a54ab4332677f357bf270,18,25),(0x11ce4ad98c9efb4a5e01a3ba4,18,55),(0x317d21ace93500e14bc04b1c,19,25),(0x1f2773f058f04bfea6a1d97c,20,43),(0x3231f0e2233c71864735fcf2,20,53),(0x2b5997a350ccfd577b0645c0,22,22),(0x1e1193a0c6a6ae533abe6484,22,25),(0x53ecdc660e8c176cff733ec0,22,32),(0xfefd8927ac94ad7777feae80,22,53),(0x1464807ffb5666455e52b6b8,24,24),(0x33911aa5e559bf7bacc61c,24,40),(0x9f188f5e7402d6679d742dc,24,48),(0x2cd43540d1f23d6156ad36dc,25,26),(0x63c76ea07f8732908e42a774,25,29),(0xa930862f2b7ddb697481330,25,40),(0x11e77c7f64a6f9fd84d0fdcc,25,42),(0x26b92513eb4af7a976aed6aa,26,61),(0x97394e22f365df79048dad54,27,35),(0x11362faacc4ce2cb6f8ba4f18,28,29),(0x19bc549a4fb0f5113db20d64,28,32),(0x1397cf738cdfd5677c260d40,28,58),(0xd04fc1cebfd0647edea16e9c,29,29),(0x9d0f793d9d2c4463662a56,29,39),(0x1e70cff9911b766b37928836,29,42),(0x47dab84e351df90937bbc83e,29,44),(0x6cbfb8d02587bf13fce5060,30,43),(0x4ccf1c637740a77b9a11a6,30,46),(0x31bd4b567825f1d4118db2be,30,48),(0x134eb2bc1534f9b3953699ca8,31,35),(0x45f9de26d3ae6d7ac5b19e86,31,48),(0x3d9b21c95f68e698f334b814,32,32),(0x2aa15e5aa27d9ec727f0b022,32,43),(0x1cec227e490ec4c492c90bcc,33,35),(0xb507e3aca00a5158f33ad82a,33,43),(0x4de2a4dd587183fafd494eec,33,47),(0xd02df9b5a880c9ae62fe51ee,33,58),(0x42edd269d57f3ad0dd17980,35,38),(0x13375efa1799513efeb3585c,35,40),(0x6a1b5d583e857fb2e36ca164,35,41),(0x580cdec5f9715b23d38be40,38,47),(0xcb00b747b59c5bee6ff8d6e,38,56),(0x2e576414251f26dea56139cd,38,59),(0x2b36d059bcb40a0b0b1c08f,39,47),(0x370704c729367458a6a0f19,39,52),(0x7cfdb60b8a367e53a45e3b7,39,53),(0x1102d2fe31c5702091434515,39,56),(0x54ca0e7d829a0ca1a5ddf20,39,57),(0x2887a65c79662060e60dcb,40,40),(0x20b452af25072e75ff97c5b,40,43),(0x1e29fcdac58d5c26a848b915,40,58),(0x352b2f12001604a4bd0b16ac,40,59),(0x3da662bd6b549474ae930c3,40,61),(0x50cd436bb269d4e49cb4a93f,41,43),(0x20e596c1f86f35bf9d8c6316,41,53),(0x30529df9b165ef8c3585d17a,41,59),(0x161ce27e79217b91bc783b09,41,61),(0x611b75091aeb7648e079923,42,45),(0x888c251a51815c8c7225aee,42,47),(0x1093daffd1a3dee74bf29d4b,42,48),(0x102179988d32c436a6886d6a,42,59),(0x224d6bc5569db6f4a682fb68,42,60),(0x25f2d995dcf1e07a8f64a3e8,42,61),(0x76a769c6f91027f441de57e1,48,56),(0xe360d8671264dc8633518c04,49,56),(0x56440039cfe6e996cb4a9a4e,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3420

namespace W113Vega13.C00.N3421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x80069dfb90dff430bde50,0x1210010000111,[.raw 2 0x1df7fd5 29 0xa3b143a0a38413728361e34282e01281e232822021d0a196419013902]⟩,⟨2,0xccc797c133aaeca640430,0x1011010000211,[.raw 2 0x1d77ff5 21 0x13602053b05390538052b02210420021902111411]⟩,⟨2,0x16f8b350be665bb2d8b7a4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0xd55a2191c4587e6fc8498,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13b02053a0537052e0f2c0420041d021a04190418020d1415]⟩,⟨2,0x1b8af8f93144f69f5592f4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x16b995e427b0aa4018d1f0,0x210010001111,[.raw 2 0x3df7f55 12 0x13a0136012b06013d020c04]⟩,⟨2,0x1bd78a17840f0a81ce0324,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1aa74f3376ba87ae76dbdc,0x1001010200111,[.raw 2 0x1f77fd5 27 0xf3b05380f36052f052b1423061d021902120f13013d013a013006]⟩,⟨2,0x2dc3aaee1723e795314038,0x110201011011,[.raw 2 0x35fdd75 29 0xf3a05370a30052b142404210a1d0419021228032315013d013b013606]⟩,⟨2,0x9fbf39cc8aee5f192027c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x2338a7b2fc2379d54ff58,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3421.length) := [(0x672dec3e1fe4d7a8d230,3,38),(0x13f97e2b258ad2329ec600,3,40),(0x41e139ff9984657522ffc,3,42),(0x3bac8ff2d07836ee020430,13,56),(0x5370bf7a89533eb4eb7f6c,14,55),(0x171f4552d29453e1adf754,14,58),(0x27658e89e44fe398dbe5c,15,58),(0x3e9ffbf55386bd8ca5cbe0,15,59),(0xcac1fc9c37abea00d7ac,16,43),(0x1884e69a58f3e0e7725a3c,16,46),(0xa143f741b032ebac78e20,17,17),(0x3068492107670e3c5ae18,17,24),(0x8b0083c000c15a3eeaab8,17,47),(0x7ad0098fa4565d0113dde,17,55),(0x4143ab688dfa130595f30,18,18),(0x91bc3112ce2818b05ada8,18,24),(0x73f6629e75ad6e3806810,18,25),(0x9c210ad927e870512c1b8,18,29),(0x2a8306cf606e7823fe0590,18,55),(0x5c8d1c8fe636b89bb85e8,19,25),(0x1ecb012d4e85bdf82dfb8,19,29),(0x619a287768eacd845efc4,20,43),(0x541a015a0e865a21b5fb74,20,56),(0x3aead9a5b68782f1de4674,21,58),(0x144844a007027a305201b8,22,22),(0x1d4517c444e1ba4afa8dc8,22,25),(0x58c8fbfa6155b6c3e473d8,22,29),(0xbc6b52b08b7011358f38c,22,47),(0xaa0517cb5454672320ca4,22,48),(0x57e221fb2269e5f0d8130,22,54),(0x46707ae2cd2a8b4564a884,22,55),(0x4a85cb5a248e85ddbf4c4c,22,59),(0x1f2ef0c543cbcb6a2e85a8,23,54),(0x23af90cb48ea5334142e2e,23,55),(0x20865ffc58d89e14eba84,24,38),(0x168bd59ab71c55a967dd18,25,25),(0x1dc5d04aed97d91107ff80,25,28),(0x194da785a1481e0ce0df8,25,29),(0x106d1bc5d4efa294c8eea0,25,33),(0x8c5dc7708ccb3f4404b0,25,42),(0x35235b911c13366966df3c,25,46),(0x2f6ff05b6d01bbc3e61904,25,52),(0x6c8ba492c498c4abf15bec,25,56),(0x1a310e4406538b487bdb0,26,26),(0x2dc481a38480f242dc1c38,26,48),(0x185e5946e939fe0ae18808,26,55),(0x3a4d4f4aa1fdae2405939c,26,58),(0x356d2baf69cba681a51d94,27,58),(0x31aaa73d37a043f0e274d8,28,29),(0x273e7a5d280bb8ac137828,29,29),(0x361bc2561ba3ec51f32354,29,52),(0x2eb2c4a42aabed36983ef8,29,56),(0x1e12c98582b03af99c3128,30,35),(0x15c9fc8798744043aa0178,32,32),(0x33818d99df4f5886bcc6c4,32,59),(0x13e10d8b72b94afcbc35d0,32,60),(0x65a84e136c302fbea41f10,33,34),(0x5b1233e8d4662bdf8b0b8,33,43),(0x455e5f3d3a620a91128ac2,33,55),(0x2074d23cc9b5ca3c494650,33,56),(0x6740d83283821b86193ac,33,59),(0xa5bbecfccc54d19c11b40,35,41),(0x458c8b808c284aac452a8,38,59),(0x55c7b08d3d5b99532e898,39,47),(0x3dea99521b21da6afa0c4,39,53),(0x11717ce31a7e232923e2a,39,54),(0x178fd3915a71cdbd1618e,40,58),(0x7517261807e5277273ad0,41,59),(0x13bfd98af290a9c77fa4a,42,45),(0xa12306a23ed6bf7a97c4a,42,48),(0x6b47465defedbdf0f686,42,58),(0xbd0a529334551644a984e,45,56),(0x11de32669f1be09b4a7eef,46,55),(0x105dcb6c8179819187e903a,46,58),(0x6eb8623975fb7d6fa15ba,48,56),(0xc658f3253904f6536aa3c8,50,53),(0x3bff449a0c32dd8e7289a8,52,52),(0x4c108271c6e454afd6848b,55,56),(0x8ee2a6c728676a8133724,56,58),(0x5ac600fbc35246afa7354,57,61),(0x73227b199d86c039ee981c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3421

namespace W113Vega13.C00.N3422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1a03b7eaacde3aab5868acc0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x13cf2dcf705582a8b91027ac,0x1000120101100,[.raw 2 0x1fdf75f 31 0x13b02053c0a3a05370a350f2c0a2b0420081d021a04190418020f060d231b]⟩,⟨2,0xdfea85e1e2a39cfb740ff6c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x5c8e91cc19ba9e70a018ef8,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1360224022306013902]⟩,⟨2,0xdcc69d9a7a708da7254fb20,0x1210010000111,[.raw 2 0x1df7fd5 39 0x283c01b93a643804c43702c536029d342d3202d42e082801b42302fc2250190616078e1b013902]⟩,⟨2,0x1501dceefbfa9c7f0a2463d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12c9f615462031808aa85e,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020f3c053b05380a32061d021802130f0f]⟩,⟨2,0xb1a69eb0f216c250847adf8,0x110121000110,[.raw 2 0x35ddfd7 31 0x1e3b143a283823370a351e32232d012604200a1e221d0a190e185f1b013c02]⟩,⟨2,0x1654b1ebc9d88bea6f54c492,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d02053c053b05370a22041d021a04190f0f]⟩,⟨2,0x570ff2460d7905589273774,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53c053b05370a2402210220021904180f11012c02]⟩,⟨2,0x8bb23498cee25ea239ab864,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x89649f168621d0528d6277c,0x110101200110,[.raw 2 0x35ddfd7 35 0x7d3b193819350293323231048d2d02932b092a012705ee2301aa1d641904d819013c02]⟩,⟨2,0x7727ec47650a0cfd21d5558,0x1001010121001,[.raw 2 0x1f7777d 21 0x13c02053805370530052d0220041d021902180a11]⟩,⟨2,0x4326a5db190e2e330f5bbd0,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xbb75c703191ea2432a3bc48,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x134c5677f94620fe926f4e0,0x1110020000110,[.raw 2 0x15fffd7 23 0x13702053b053a0535052b021d021c0219021802170a13]⟩,⟨2,0x1a51ddbe865eb86e20f8bf4,0x110100200110,[.raw 2 0x35dffd7 21 0x43b01370136012d012b0623021d020f013c020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3422.length) := [(0x53116c3d1415bd25aa31b68,13,25),(0x19755bec93a7b706bbde1508,13,52),(0x155205e837ed9eaf39aefc20,14,29),(0x673c124cab08f5566a0099b8,14,55),(0x24cac7f0b7838b3e7c808cd8,14,58),(0x161d42fa70caba9152453090,15,48),(0xdcb637038c3ee367f88f318,16,33),(0x1da5f8fdadab94d21d1c3d50,16,46),(0x224f8d3d9dc80fc0d9cc599c,16,48),(0x4ea47434ab34ae7fd84100,17,25),(0x18932dce4dcbc30e610534a0,17,29),(0x33c73099d6a500ddfc8fcc0,17,43),(0x286ab509d360a535b3feb6b8,17,47),(0xa825d0e85f088bf72581730,18,18),(0xbfc37416ae4288bfdd0e248,18,24),(0xe9024429ca489535be6a248,18,25),(0x115132f508954907fe80d0c8,18,47),(0xbd15f3de6458af7dec5f6f0,19,45),(0xad16cb39aa3bee67d0c63d8,20,32),(0xbf0dcfb2379f55e307bc50,20,53),(0x7d1a3f7904cb901d30f78c0,21,55),(0x370040fc163007fcf732760,22,24),(0x13d28683603f8d03f55dc5d0,22,26),(0xe08ea041e4022e9d51c4f18,22,46),(0x6c7d18ec0694cb1b0eb5d67c,22,53),(0x7be1e74cec5374e0da98290,23,55),(0x1517dee0a04a4217ee9cb28,24,42),(0x114a4cb083f2f97e454da8,25,25),(0x17ffb6edfcadebe131e0bc,25,40),(0x2eaa35b753cab0c356b5bb8,25,49),(0x3d5500ea8d5219e0f603ffb8,26,35),(0x19107b29ecf29480ebe42df8,26,43),(0x6145cf18eae046767f79cee4,26,55),(0xb9fd445bfd92c5687bb89c0,27,29),(0x26a804511d1d05dfb2989c5c,28,29),(0x17f32019b6efcfd8c8eeabae,28,45),(0x5474e21fded07ef327d857c,29,29),(0xaeeb5a0b17cea09bd5e80ec,29,32),(0x5d69283a529b1169c80200,29,38),(0x28bf8de4a8245e188f8c9da,29,42),(0xbf3460faa98443a84cf53b0,30,35),(0xc9381a04c02060cc16938ca,30,45),(0xde1def73a7c68ae2faf7158,30,48),(0x1391aa1d2b79144f3111f300,31,46),(0x17a1172ba798229bb50666a8,31,48),(0x1c1f432b8af036d9bf3ee438,32,43),(0x30846355fe8f47d562927a4,33,43),(0x36cd3010620be02fc0a63b0,33,51),(0x2b882980a4d76dd1b9e6fd16,33,58),(0x1c5fc9ac533412603cbecd64,35,41),(0x815db896c905ad4e72d35c,38,55),(0x75393b71b29589ff1cf98a,38,58),(0x8333ecc53a384180710a9ba,38,59),(0xab700910380a1d412a83d6,38,60),(0x27afebdf42fc5779ba3a7d8,39,43),(0x5ca5eedfd4abc4c38bbd09b,39,45),(0x1780438069f2ff846a48b42,39,47),(0x6efd502526a90d7b9a07f60,39,56),(0x2fff256349bea8385e2a883,39,58),(0x26d4bd8efea6f9254a23de2,40,54),(0x1692b20a3ff590b4e480678,40,55),(0x31e2822bff6aebd224ae970,40,56),(0x365dee8fe03a48a6eb5ed96,40,58),(0x6dd26a2eebf882309d7b0ee,40,59),(0x348fa7bfcd25ba7bceb0644,40,60),(0x1cdd229974c32d073e8d783,41,45),(0x79f6bacfbad56a08958604a,41,53),(0x3b4bb613f251ac4e4a84c5e,41,56),(0x6b4936d24ba1f46d3306fff,42,45),(0x4cba0af66a9c9a5fb4a47a0,42,48),(0xc039e41927bf0d38b26848,42,54),(0x13978425599116cf88ab1d2,42,55),(0xacc4279db05c743a7d45f6e,42,59),(0x1688f51858377ab00698e79e,50,53),(0x1c18a1bc7014058c31200b14,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3422

namespace W113Vega13.C00.N3427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4df75ee646bd989d4e1c3c8,0x110101000210,[.raw 2 0x35ddff7 21 0x13c02053e053d052e052c0a230219061802120a11]⟩,⟨2,0x4a468390ead5b16c4cb27c6,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02143e0f32052e0f2b01281e2414230220081d041c08192817]⟩,⟨2,0xf0cbda646c34fa03320a88,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x170e502bad3cfe96aed9020,0x1210010000111,[.raw 2 0x1df7fd5 39 0x7d3e01963d01c83804bf3701fa3601af34643301fa2e03290c2803f42246190a1207e81b013902]⟩,⟨2,0xf002b1a02fc81ed2a38954,0x110010001211,[.raw 2 0x35f7f75 12 0x13d012c012b06013a020604]⟩,⟨2,0x1db40fa0069078584b0957c,0x1210010000110,[.raw 2 0x1df7fd7 21 0x1370205390538052b021d021c0217021602120f11]⟩,⟨2,0x23ff281ea51c5738862260,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x5abfd5c87ac58509e3ffb2,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132020304053e052f052c0a2b0a23041d041902120f11]⟩,⟨2,0x1ae92b3f0fc1fab5b5db132,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053d0537052b0a2402200219041802170f11]⟩,⟨2,0xd3e0f3e8b3904b58d2c732,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbece5b3456d1237411d6ae,0x1001010111201,[.raw 2 0x1f7757d 21 0x53e053d052e052c0a230219061802120a11013c02]⟩,⟨2,0x10ba2346cbe1103e54ac18c,0x1200100111100,[.raw 2 0x1fdf55f 23 0x53d193705340f30052d232b041904180c123213012c02]⟩,⟨2,0x3f130c88ad3a0ecb0e1f2,0x110211001011,[.raw 2 0x35f5f75 10 0x12c0224020306013a02]⟩,⟨2,0xaf978ef5298c63d2bbce72,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53d0537052b0a2402200219041802170f11012c02]⟩,⟨2,0x31cf63c8e8cbf1082d77fc,0x110101210001,[.raw 2 0x35dddfd 27 0x143e0f32052e0f2b01281e2414230220081d041c08192817012f02]⟩,⟨2,0x571771a619dd0150f9910,0x101001211011,[.raw 2 0x377dd75 23 0x53e052f052c0a2b0a23041d041902121e030f13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3427.length) := [(0x3c385d1d4c19e6500da8e88,13,25),(0x18d0efaadfe9a8deab3b5f8,14,29),(0x5f736e1c566985dc93296a4,14,55),(0x4bf2ba5f56ce20d5fe5bb4,15,34),(0xd7706fa640c55c77b1d4460,15,61),(0x11266fa5deff54c813aaa4,16,25),(0x4bccec19be3969ef4a21fc0,17,36),(0x6d421111c9646a922c7ca8c,17,55),(0x1fcb53df5be1a16284e386c,18,18),(0x1c3488dcc0febda3c007ea8,19,25),(0x2fe5a4dfd01bd50509c8294,20,24),(0x40f0dd35cdc733a8a5c0124,20,25),(0x35796f5e42c5eedcd17cbce,20,44),(0x1c9292dab39e1605636c916,20,53),(0x75312c5892335419880b68,20,56),(0x2c547f74b90d96a0822093c,21,36),(0xe3b0724dc324b2c1c61578,22,43),(0x72bb9b9ceb8dfebd0e30fc,24,24),(0xe1f53c7393bc708cbc91ec4,24,34),(0x52e3fabb48ea9d470437e0,24,41),(0x100be78657aaf1e800caa88,25,26),(0x26be408168a88543e696480,25,29),(0x740cbf29ec167d7ac35330,25,39),(0xa5edfcc34451d61a0bbb2d4,26,34),(0x244120be53cc2b7fa0e1bea,26,43),(0xa03d86ba622c24b96ffb996,26,55),(0x51ac5dcee0c6b60078e154a,26,61),(0x53cc5aab868d525f04de04,27,29),(0x21b0c57ef0199ffa97e6454,27,34),(0x27af574ddd8986a974fe22c,27,50),(0x16512b36825988393ca8dfc,28,28),(0x9b4655f3542eec11bd42b8,28,32),(0x6e41d6e8f662ce7965404,28,40),(0x9a80d3a099afbae832e7fa0,28,43),(0x222bdb50c87f878e96e6c12,28,50),(0x5d5e7ebe45637bd1e9017a,29,38),(0xd930d43481f02bc0572f0,29,42),(0x61ab29869aaf2c5693e62a4,29,44),(0x11c71e432545576002e66d2,29,53),(0x16f6ad73de7cb4b5701a05e,29,56),(0x8179ca2bf3258dcfd0df6a,30,53),(0x8abc2fd8959d5f0d6c03dee,30,62),(0x7e742a860f580a4200396a,31,50),(0x592f2dbf1fc223231fe68a4,31,61),(0x18493cdd410e613e838bd4c,33,61),(0x1b7cdc566a5f56430c3a86,34,38),(0x2f3d1f2b62fa18131e668c,34,40),(0x1881a1ab0a7451adf9efc0,34,46),(0xa8be70478160ff0d005a6,35,40),(0xa2ee895e93416bfa3b89b8,35,41),(0x3787746fe6d83ac7d221ff2,36,38),(0x10f6cc2e91f6b36be059661,38,57),(0x10f95215341d420fbc7762f,38,59),(0x20c0962d84a9467c4838ee,39,44),(0x141142d4dcbb2be805bfe3,39,45),(0x7dfa707a5c5903b1af1b9e,39,55),(0x539a2327a2c6c34c90649f,39,57),(0xd5e0832fbdc6fc6632f653,39,60),(0x5d6083225c5ce29f84da8e,39,62),(0x190d9109f3ce4ee42684b,40,40),(0x1e28b3c40392a629c3e762,40,43),(0x1535f6a33ab8f4a6baf36c8,40,44),(0x51c54cfb934277aa23366d,40,46),(0x8b342ca379279266b9cedf,40,50),(0x7e5ea2e3af72f8fe2ccd83,40,53),(0x4d807e3956dfa1bf1e252c,40,58),(0x55067e7e405aa26f10c70,40,62),(0x9f9e5d93fb629038ae0b40,41,43),(0xc31c66f236c0d879d71e91,41,46),(0x10a258e76e45ea4ccd6a35,41,56),(0x7542d0e49cae5eaab8df0f,41,61),(0x8bf86b6b543d82e94a44ae,41,62),(0x54c211607b0b9bd33a9de5,42,61),(0x708736c4323398b755fa0b6,43,58),(0x6c6acb93b4d6e0c2a99385,48,56),(0x35ca78dc2a0cc53be518778,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3427

namespace W113Vega13.C00.N3428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21a9b870413ec5c38ef29ae6,0x1210010000111,[.raw 2 0x1df7fd5 40 0x1fa3d01fa3804bf3701fa3601c83401fa2e02290d2801fa230390221e1d1e19141307b61b013902]⟩,⟨2,0x485ed91ed636551bc261eff2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x2ba61c7185593054aa8b8d24,0x1010010001211,[.raw 2 0x1df7f75 30 0x13d02643a4b394b3832354b2b022a032632230a201e1d0a190a1101c819]⟩,⟨2,0x2ae0983684764bc5a62650a2,0x1010010001121,[.raw 2 0x1df7f5d 29 0x13d020f3e2d3c2d3905380a370f2f412b02272822221d261902137819]⟩,⟨2,0x1e65ff2e66567b328aab68e,0x1210010000110,[.raw 2 0x1df7fd7 21 0x1370205390538052b021d021c0217021602120f11]⟩,⟨2,0x3415ab3787ca256c77ba1eea,0x110101000120,[.raw 2 0x35ddfdf 23 0x13c020a3e0f3d052f052c0a2b0a23041d041902120f13]⟩,⟨2,0x64d00c7391dd68c467d9651c,0x110201000110,[.raw 2 0x35fdfd7 23 0x13c020f3e053d05380536052e1422021d061702121913]⟩,⟨2,0xf0351e6000f5034cb601edc,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053d0537052b0a2402200219041802170f11]⟩,⟨2,0x115336cdd388df579f1a3b96,0x1200100111100,[.raw 2 0x1fdf55f 23 0x53e053d0f3705340a30192b0219061202112313012c02]⟩,⟨2,0x168da2fead59729bdc05a2da,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53d0537052b0a2402200219041802170f11012c02]⟩,⟨2,0x17d2378dd87cd42f6c947964,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x96e9d6d8214ebb258fd2b26,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x46f61d06750445f5203410e,0x1001210111001,[.raw 2 0x1f7757d 23 0xf3e053d05380536052e1422021d061702121913013c02]⟩,⟨2,0x27413e4699c4df1d60528e08,0x1001010111021,[.raw 2 0x1f7757d 23 0xa3e0f3d052f052c0a2b0a23041d041902120f13013c02]⟩,⟨2,0x7cf491196a0f4672056f9fc,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x13a020604013d012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3428.length) := [(0x399f87f5e6886176b55142dc,3,38),(0x301d88e2bab6b39241acef98,13,25),(0x7c90c8513903b077e0e334e4,14,55),(0x4d87f12efedcc85f97a46c68,15,61),(0x79dbe2d26696367fc604bda0,17,55),(0x61f54f2413e60b75588a4c7c,17,57),(0x1110729609e620a6ad0f28440,17,62),(0x1aae86ea1392ab33b380e48c,18,18),(0x193f929a83b6b4a18cac6fc8,18,25),(0x17a75af4ae9fdef3a7fb578,18,49),(0x4efb57774a25d76ee7a673fc,18,55),(0x324d6b9baaee06b6b100ec5c,19,25),(0x2d1e0fda1100b974329f0988,19,58),(0x20aba381254ef1e6b5a39e2a,20,46),(0x48ea143c2f0498f46a54e4ae,20,53),(0x1db2c197c8f3daa725e438a,21,55),(0x6b2b80cfaf1bec60e319be04,21,62),(0x1f6b26c2beda68fb19bfe78c,22,22),(0x3608c983310efab65c36604,22,34),(0xbc5a6f32bc4820c9733d6f6,22,44),(0x222e7dbc9f16a6c2d1dc1150,22,53),(0xc4996263e75c1ff0bcd19e4,23,40),(0x13ee2ba8035d1a875ddf640e,23,55),(0x3893f744593dea741cabd5aa,24,50),(0x1447da81c520ddffd54bbc60,24,58),(0x1855820a2d3a0c1560c69d68,25,25),(0x2bc0a3cdd9825c2e368a283c,25,29),(0x2b27f809426126f9b9444e0,25,32),(0x85fe4586bfc4f87edee2762,25,39),(0x25b1735fa1364a3f0b7e46c,26,29),(0xcc01c9c0c413aeeaf7a997e8,26,34),(0xb3bec7b6dd0910246d1bb362,26,55),(0x38669aaec3eebb50633b9c6e,26,59),(0x98f382fdaad5d70aba4337e2,26,61),(0x5f98bb2945ef439b5546ad48,27,29),(0x80120ed0e1cfba93ba070f22,27,50),(0x6e79cfa4e33885926b11823e,27,55),(0x1d5a92d56af4c565b39d3e38,29,30),(0x846899dffe696c633853da50,29,32),(0x394f62a7fe14d37bcedce1c,29,38),(0x852843aa8bd11bd6f1693ac,29,41),(0x566088b135a1d2b74251150,29,42),(0xa54d22efebc0b5ad87f34868,30,35),(0x1a681dd1aca1f644a0e1bfae,30,48),(0x2a6877a7d7915c79e8fc787e,30,61),(0x4ea0b35c1f0f086eadb6db6c,31,61),(0x5e61aa499337ea2f3e087290,32,34),(0x1339828666d31b0c71130ea2,32,57),(0xbd4d16fad79df8aab8569d78,32,59),(0xab436047cc11304c21650b3c,32,62),(0x6cdf68b7ad48ed813e106796,33,55),(0x49b94ac0032270c15262432,33,59),(0x3b264636ed94f25bcbacde4a,34,38),(0x1ed4275ac9e10e4b13fad19c,35,41),(0x12657365fe8113e33776c646,36,40),(0x8e194469e0b52cd47341bbc,38,47),(0xa9f5bf540c7da3e33cfc809,38,61),(0x9386ffe60a91fc12f861a40,38,62),(0x1d488508e14af489b85e4c95,39,56),(0x1fdde0bc2fe887cd77007e2a,39,60),(0x15ee70d0896ad9c99d284ffe,40,44),(0x3536645f496c40b5248a094,40,45),(0xd8c62a7a74d2601e08e6737,40,56),(0x7880621fab4236b2fcc092e,40,61),(0x738eb84c1165142d769a02b,40,62),(0x227061925ccc24521414b4d9,41,43),(0xa47b531c1fcec347fa97e68,41,53),(0x214890857b2b46cdefd0924a,41,61),(0x79303e8d7ea874d629349a7,42,43),(0x6bf87e6b8bcf81343158292,42,55),(0xc95434d90c9a93150cfb676,42,62),(0x5240031abf1d1c31f81f45a0,43,48),(0x5f105c1e6b6e9d6413939e8b,44,53),(0xbf02895b7ed17930e684a567,48,56),(0xceda6a6fa4619065ee88239a,50,50),(0x5f468bc7b70732c3f73adcf7,52,52),(0x44f74afd7731046acf48654b,52,55)]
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
theorem conclusion : AffineWireTree.Solves t3428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3428

namespace W113Vega13.C00.N3432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3e1f73458e18697395f4,0x110020001110,[.raw 2 0x35fff57 35 0x1400202de3a01af3801af32322e022a09290c2802264621461b01a01901fa1707cf19]⟩,⟨2,0x16725fba158d1618da5c,0x210010001110,[.raw 2 0x3df7f57 38 0x1400204a63a029338643401af2e072a212801c8234620281d461901fa1301b412460e0baa1b]⟩,⟨2,0x2895db824bc289a86280,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x1be3d126b4307d0d7ee0,0x210010001111,[.raw 2 0x3df7f55 10 0x140020004013d020c04]⟩,⟨2,0x3fb0c596a14137d76348,0x1011010000211,[.raw 2 0x1d77ff5 19 0x136020538052d0a2b0420021902170211140f]⟩,⟨2,0x2f3bb75f3e1b3e97e168,0x110010001120,[.raw 2 0x35f7f5f 19 0x14002053a052d0a24021d0419021602120a0f]⟩,⟨2,0x862dd1f501f72d4d1b74,0x1010010201110,[.raw 2 0x1df7f57 25 0x13b020a3f053d053a0538052e052c021d0419021702120f15]⟩,⟨2,0x168993f1c0552f1d6680,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3432.length) := [(0x8008cb31084da789c6b0,3,38),(0x8f1e24d16dbbc05e7c14,3,40),(0x4e8a47ca817d0fe7434,3,42),(0x266e6db7da0c9f15098,13,25),(0x1f5a6e1a447f1ba29cd0,13,29),(0x1bd29a3a4b2c923a6ed0,13,52),(0x788da070551acc900fe4,13,56),(0x55839ea3fe77a5bf1cd8,13,58),(0x7e4dc8cbb2ec73cac330,13,64),(0x1bf1a3e96797810683c4,14,64),(0x7b7ed0ce1ff2a1883c70,15,64),(0x5abed33d50360e4383fc,16,64),(0x16baa85fc3807885e130,17,52),(0x17136df81d6ab2e098c,17,58),(0xd6e156afd7cc792062f0,18,52),(0x138af014b08eebdc760c,18,56),(0x9651e10becc2794ea158,18,58),(0x31246ebfadec89727740,20,25),(0x10d30ff2d911bf4cc1ac0,20,36),(0x7e102e4b0bba26f2b5fe,20,53),(0xfea407d9fafcdee176b0,20,54),(0x2343dd36aa187d81544c,20,56),(0x58511d5702e5bf5084a8,21,25),(0xe79e7a34ab813e651990,21,64),(0x1c5ea8275252223b44b0,22,23),(0x5f3351d52f4d8448700,22,50),(0x1fc407e587a1335a9b0,22,54),(0x629b8052c02ebe536c6c,22,55),(0xe47f11028d50f082e20,23,29),(0x3eb5f7dc183c33e77d40,23,46),(0x26d94873635e5d2ca7d8,23,56),(0x6b62ef4c8fe51b1ac800,24,25),(0x1499a1814f10f169eae0,24,33),(0x4870cd3ff0574a7dcf0,24,36),(0x3eddb1d99b1bd661a960,24,52),(0x370fb52a935f566d2438,25,25),(0x947981dea04d4a8f498,25,31),(0xb36f78161b07ae172e78,25,33),(0x639687c0b1ab58759a8,25,38),(0x4b855b42c982d19d134,25,41),(0xb1c696325cc7da859518,25,49),(0x6b37e6a37c3773542e4c,25,50),(0x56e5f3c8d827135b87ac,26,48),(0x940c731be7b5969016a0,26,54),(0x10af1935c5fcaee16548,26,55),(0xd841649f2cb67a7111c,29,50),(0xe0b27fdbb05c375582e,29,53),(0x738ef99e14d206e0b3ac,29,54),(0x69b8a925386653c94234,29,55),(0x9bc9c8f076c14d7e224c,30,48),(0x30ebcfe1db6565883870,31,36),(0x78322656ae4bd81c4f2c,31,53),(0x1bc3611e2857c6ebbdd4,32,48),(0x40560e1d566f518f2b08,32,60),(0x4082bfb67df486db66e0,33,36),(0xf7559966971fd31fe118,33,48),(0x46d132150b6735b3fdec,33,50),(0x3c62584a5d3f293962c6,33,53),(0xe14331d89760eb12786c,33,54),(0x1de2abb2dcf01eeb3e2c,33,55),(0x35aea811a9d10d2ff2a8,33,56),(0x8fba19fe55b7054c4040,33,60),(0x1c344cc9773c677b558a0,33,64),(0x24b25d4314732be40f28,36,38),(0x2666813895a1a2b633c8,36,41),(0x10e6c74ffc04c6df26c2,38,58),(0xefd88ec98b4453193fe,39,56),(0x1d5408cb3803f8577de0,39,58),(0x68c579954cb2fc545f4,39,60),(0x1c8cefb25bd18f63e3f6,39,64),(0x1d25022ae5eb4eb8a171,40,53),(0x5b9b9cdb6be137f5df4,40,63),(0x5b1d5eb1204bf445c20,41,54),(0x11ec84381369a4ff3b70a,47,55),(0xe62500420ba1b9e52f68,48,50),(0x53b0a47908d2f9f3ed40,48,56),(0x12cadbd629661e070a44e,48,62),(0x352c8009f0b501eca80a,49,60),(0x49d50a94f6d6ac66fb10,49,64),(0xdafa8a5178ccbfe10503,50,53),(0xab2c84622fa3ad69be84,52,52),(0x50a50048d5f544858aec,53,53),(0x28fcb359f895b1f3adb4,54,54),(0x2570032b5ff678be216,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3432

namespace W113Vega13.C00.N3434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x64a4463882c68,0x110210000110,[.raw 2 0x35f7fd7 8 0x13e020140020304]⟩,⟨2,0x1d8fc39b40f35c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020004013902]⟩,⟨2,0xd8c872b5b7750,0x1210010001111,[.raw 2 0x1df7f55 6 0x13302013d02]⟩,⟨2,0x9091b98abea40,0x1010010200110,[.raw 2 0x1df7fd7 28 0x1410140013b01370209053f05390538021d021c021a021702120f11]⟩,⟨2,0x4384955aaa184,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3434.length) := [(0x80eebfd451974,3,14),(0x31a90e89134544,3,15),(0x13eda8b00d7ba4,3,21),(0x4f4dbbe95a26c4,3,22),(0x3d4ce6fe7dbd28,3,33),(0x11b35b0de4af8c,3,38),(0x1bb9cda08e58,3,40),(0x4dd7aced35236,3,42),(0x966fa62c9056e,13,25),(0x21edab8200d880,13,65),(0xfb7ea2b646a4,15,25),(0xa0b247e49a7fc,15,65),(0x1dff441b565f64,17,60),(0xae7ea23da5e78,22,29),(0x3028ef286a8806,22,65),(0x10dbb9dfab7f50,23,25),(0x18f0c710bcf530,23,46),(0xae070888528e6,23,48),(0x7d3086c6f0dcdc,23,54),(0x105b93f92ba41c,24,33),(0x43a1907e645a98,24,48),(0x1418d8ae5ae3a4,24,53),(0x1734c64f7288d0,24,54),(0x181e2cb9035360,24,55),(0x13274c505f2c8e,24,56),(0xf1a4974336706,24,60),(0x12e8abb6ffccbe,25,31),(0xf3b73e0ad8528,25,33),(0xb477b84b0402,25,41),(0x5324016a54186,25,46),(0x1fa37a8c31d39,25,50),(0x9f95b133784d2,25,51),(0x122b25c8e71df7,25,52),(0x227e2d1ddd5f28,25,54),(0x19bec0b9885d36,25,55),(0x237a331156a090,26,55),(0x121d01b4a35a0e,27,65),(0xc50b538f4744c,28,29),(0x9cca6e261bbce,28,65),(0x2f33e9fd645e8,29,29),(0x11db24e1255100,29,33),(0xf0320701d8218,29,43),(0x1e265656e6218e,29,46),(0x28fb8a41389c2c,29,53),(0xc8b33cb4ba8c,29,56),(0x1b4df4bff58ed6,29,58),(0x1b2a8af76ebba4,29,63),(0x21a6c2b844664e,29,65),(0x1a2a8edbbd0b10,31,55),(0xb5943cbd3423a,32,45),(0x53aa71ae463782,33,55),(0x21ceffa3956ac6,33,65),(0x871cd46d395b76,35,58),(0x157e9494f588f88,36,36),(0x32de515fa33e2,36,40),(0x1bb84fc873b0e0,36,51),(0x1bb30a09f9f36c,36,52),(0x7ddbd253e37338,36,54),(0x5c2c103cba750a,36,55),(0x61abc29196dba4,36,59),(0x635c35c73b053,38,65),(0x185b026fe4978,39,46),(0x99abf21e1c42,39,54),(0x21d49c133abea,39,56),(0x6048febe12645,40,46),(0x2fb6072a05cf5,40,54),(0x3baea280345c5,40,56),(0x18b5c42f157f1,40,65),(0x3af11c3cd3b9,41,65),(0x5744db18faea7b,45,46),(0x6a2f57a7cea124,45,53),(0x202d26037e650,45,58),(0x15edeb52a8fdae,47,52),(0x2b036b37417a28,47,58),(0x6e6c1da3ca62cd,48,56),(0x38b2baca9f13a,48,62),(0x9f42691acd414,52,52),(0x3909a4a9679518,52,55),(0x175c887bfcbcd85,54,55),(0x8c7037e3b364c,54,57),(0x38256723610200,54,62),(0x416a6525589ba8,55,55),(0xf9fc96130d52f,55,56),(0x3cbee5e02b7840,57,58),(0x239077b7a1e8ce,58,58),(0x2dbe894913fbe6,60,61),(0x65ca7d9fb36116,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3434

namespace W113Vega13.C00.N3435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbb93d65000b5a0d0c22390,0x110101000210,[.raw 2 0x35ddff7 23 0x13c02054105380a360a2e1e230219061802170a031413]⟩,⟨2,0x219b3c4a47ed252ecc81a4,0x1010010201110,[.raw 2 0x1df7f57 27 0x13b020a400f3d053a0f38052e052c1422021d041c021702122317]⟩,⟨2,0x46b6e1612bf410a8ef8490,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x5cb8915114b834b1f8af5c,0x110210000110,[.raw 2 0x35f7fd7 8 0x13e020140020304]⟩,⟨2,0x3fca154c877d62de152b04,0x1210010001111,[.raw 2 0x1df7f55 6 0x13302013d02]⟩,⟨2,0xf4effaec5159f0845838,0x1011010001211,[.raw 2 0x1d77f75 25 0x13602030405400a3d0a3a0f380537052b0a24082002191e13]⟩,⟨2,0x219997c50f777fba930a0c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4f0091b4ae0055196f9750,0x110100201100,[.raw 2 0x35dff5f 22 0x13f02012a01290128012701261421141a461901af11]⟩,⟨2,0x1b176bc62993d3ec7d0014,0x1001010111201,[.raw 2 0x1f7757d 23 0x54105380a360a2e1e230219061802170a031413013c02]⟩,⟨2,0x21fca21a49ca9b73e40f4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304012c02]⟩,⟨2,0x910e63989f15c56f2d3e0,0x1201011010011,[.raw 2 0x1f75df5 21 0xa41053e053905380537021a0419040d1411013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3435.length) := [(0x40ad7581a745c89d86e2b8,3,38),(0x3298509991e212393a0740,3,40),(0x253ca8fb801d53946a7508,3,41),(0x7bc364e586bf80d2c4130,13,47),(0x2bbd94910a1a909b54e958,13,54),(0x591ba5343e7d6fc36f1e08,16,55),(0x3c53551d05f0d90fc97fe4,17,63),(0x4cea7539e3015d3ce85850,18,58),(0x59045a030ef57d5d3092d0,18,63),(0x15f880f838535898f6bc638,20,35),(0x78964d81bb572863894884,20,46),(0x9d3c22357f3c2821abbbbc,20,53),(0x3c20a85360bc0a0c95b09c,20,55),(0x51a43f945272e1dae3e2c,20,56),(0x35699a127c5e7d55f74330,22,24),(0x51f53ed7d3dc9834f5ff84,22,46),(0x3fbb5408f12f9314383e28,22,55),(0x3f84257c796902e1c4dfc,23,23),(0xf10f11b1876448ef74bc,23,53),(0x2a2829209a371a63d03078,24,24),(0xad87226e147d8d5cd3810,24,25),(0xbde5f9c259b1dd198a7890,24,34),(0x63343ad8a936411e02e24,24,40),(0x3ae9d25ffef3c8b1542e14,24,46),(0xaab7e777a0c30382580b0,24,48),(0xb6905535be72bf48fab7ec,24,54),(0x39f2e3095399ca4e214d4,24,59),(0xd34b3a6f02ebbf5de760c,25,25),(0x3bf3a30855fbda13a72dc,25,53),(0x3b6db45397aac194262188,26,26),(0xee93a452d4c70583fa31d0,26,34),(0x775cf34309c8a390f721e4,26,46),(0x20227c0ca0af8e946aa6d8,26,54),(0x1d467d77240fd0c8847f5b8,26,55),(0xbfb8c6542968a421cdb14,26,59),(0x24e941be0d21d551e637010,29,35),(0xacba72cd63705dd01d038,29,38),(0x180308f72bd604fc6ae60,29,40),(0xe5052bfa44fe94a2037b14,29,46),(0x1226fbbafaba0d9ffc6bec4,29,53),(0x9d9520ea9fedb4f2d2b6d0,29,56),(0x42077d661ef16fe66105ec,31,53),(0x793a7881e0ad37eb4a54ac,31,55),(0x6d9535b98fe4861bfd518,32,36),(0x18fcfc94a40e5f38d520c8,32,45),(0x5696fc84662ac79a4cc7e4,32,59),(0x64406fd59d377e7579a6dc,32,62),(0xb786ca53e0b7af031651b4,33,55),(0xa4be5f833ed506ae5ad4e4,33,59),(0x145da4af118f104346a0398,34,46),(0x1ada792e60191da83d1cb38,35,63),(0x14ffc0161895bbd90ab97c,36,38),(0x2aae7f79f78c66c82fb6a8,36,40),(0xc0b8fc9b9be2b98486f8c0,36,48),(0x277aa18e4f2ac1ca6e5dc00,36,53),(0x11d933d98042fdc3e11d52,38,45),(0xaeca227ff80cd1ec5d2a8,38,47),(0x969738882fabdbee8ea1e,39,55),(0x3ab40564373d9c34f0e40,39,56),(0x18bec5f00701c83c6dcca8,40,46),(0x261ab94d0006e9ceac0b6a,40,54),(0x934c4ef01f2f4bf89ba6c,40,62),(0xf1794c789226cd7f2c412,40,63),(0xc2686fef0c47be0c75e218,43,63),(0x45710f22d8ce901013eaae,45,45),(0xb47910bb004e0b30f72c9e,46,46),(0x462780986158cd757f7bea,46,62),(0x90186cebf0363e853e9c7a,48,62),(0x11032df6a3e0232c2e9097c,49,60),(0xc547a79987239ecfb076d5,50,50),(0x10c9b4abd60fc60f3042e70,50,56),(0x5ca3c73d3ed4693c7f8e20,51,54),(0x17568d8816277e8ca26575c,52,65),(0x229d9ea5fd554646209ab2e,53,59),(0x1d9ad92da7b5b218b87a0c2,53,62),(0x9bac1651ddbcad4d8fa81e,54,54),(0xbe624e4df5e1fe8c29530e,55,55),(0x141056583e809a9dd51cd6e,55,62),(0x1421789667c6c9c5f18a40a,56,59),(0x62a83b759082c607fdc8c4,58,58),(0xea2a1a9fd807140761449f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3435

namespace W113Vega13.C00.N3436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1cb463e5524af43d430b0a,0x1210010001111,[.raw 2 0x1df7f55 6 0x13302013d02]⟩,⟨2,0xbf55440c7e025e897f1f2,0x1210010000110,[.raw 2 0x1df7fd7 19 0x137020538052f052b021d041c021702120f0f]⟩,⟨2,0x9f8d51dce7b7dbf5d7db2,0x1210010001110,[.raw 2 0x1df7f57 10 0x137020304013d020004]⟩,⟨2,0x29c04efe0abb9fab3eb5b4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x200b770361f59c21d4a566,0x1010010201110,[.raw 2 0x1df7f57 8 0x13b02013d020004]⟩,⟨2,0x1a63af2780da6fc54f2c54,0x110101000120,[.raw 2 0x35ddfdf 10 0x13c02013f0222020306]⟩,⟨2,0x1eccd867ebaf5da7a768ec,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013f022204]⟩,⟨2,0x3c15819af6ea3c33820f78,0x110101000210,[.raw 2 0x35ddff7 23 0x13c02053f05380a360a2e1e230618021702120a031413]⟩,⟨2,0x1dd97cda039c54a028a248,0x1200100111100,[.raw 2 0x1fdf55f 21 0x53f053b0f3705340a30192b021808122311012c02]⟩,⟨2,0x135a750ff86a222d9e8afa,0x110120101100,[.raw 2 0x35df75f 12 0x132012c012b020308013f02]⟩,⟨2,0x11fa676647a6c713621ee6,0x101101210001,[.raw 2 0x375ddfd 8 0x13d020004013b02]⟩,⟨2,0x150b09360b9514360dd78,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13f0132012b06012c020304]⟩,⟨2,0x64ad708e601469441b9f8,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,0x20d936ec2176ee6d5eb12,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304012c02]⟩,⟨2,0x61fe0d9f4ca5536a417a0,0x110100121100,[.raw 2 0x35df75f 23 0x53b0537052e052b0a220420021d021c02181413013f02]⟩,⟨2,0xd15f1af06f96bba3f80ba,0x101021010011,[.raw 2 0x377ddf5 12 0x13f012c012b060132020304]⟩,⟨2,0x55997e422b278b29f7d94,0x101001211011,[.raw 2 0x377dd75 21 0x538052f052b1423061d021902121e030f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3436.length) := [(0x3a4dd81eb09a422589f70c,3,33),(0x2c03d53e781e4cf77b6362,3,38),(0x2279c481cb6ba7b3d0b852,3,40),(0x2afd60fad3b871a6c8e60,3,41),(0x8349663b9db36d1680500,3,42),(0x295faeb7f3d38b82e6406e,13,55),(0x561604eebe224749e2e9e4,13,63),(0x823cfa2515b443698b2e0,14,29),(0x10c6b9497260bea823e880,14,55),(0x334911e9dfd46a06ed2294,16,55),(0x387f63462acfeb7604f5ca,16,56),(0xbef79246bfeb6197008,18,18),(0xb7b6e6ee40d2d25da5d9bc,18,43),(0x2106b79ddd43b88c8ee328,18,61),(0x2f24cf7779b8b41210cb9a,19,63),(0x9adabe0adeda2c72febaa,20,46),(0x3b8e335d1b64e48c1fb7d8,20,53),(0x45cfcc02722aef7c361964,21,34),(0x167d8b48ad98fc8c02d208,21,47),(0x3e610cd05693eea6467174,22,24),(0xb62c3d2229a697b29480c,22,25),(0x742a3f5bfdca16d669ad2c,22,46),(0x1115432b1a4d947cad807e,22,53),(0x1827a68071438868fd8d18,22,59),(0x124a743d88698da552f16a,22,63),(0x1c98bcccaa50a1e26f2cf6,24,50),(0x44643845b41d943247c2f0,24,55),(0x2036dd5f0180b9947b2894,24,58),(0xf1e7a5a475709bb0d176c,25,25),(0xa48fdc4b231b9a94c0674,25,26),(0x70aa5f4705a66365bba310,25,35),(0x1c7493630f811eefd1ce0c,26,34),(0x9b90c0e4d0f996e3a1e8e0,26,35),(0x84b3a016e5e4d664f05b32,26,46),(0xa30e41c1d3feda6804a9a,26,48),(0x6c36705bb47981fb809a2,26,54),(0xe28a4539dac7b35d32f2a4,26,55),(0x4e419892fb6cf52557608c,29,32),(0x91a6bd2c70426591f87ca0,29,35),(0x902a6dd999cb89c0af90,29,38),(0x38cd22c522cf75ad32ede,29,40),(0x34c3062f8fa482a9ae2918,29,46),(0x9fd62f94aa19536d568d44,29,53),(0x5c3e00ec40e63c0d8091c8,29,56),(0x14c4dfdd7e87720a8ddb82,29,63),(0x2338a7744ce122e131abce,31,55),(0x118e96d22d85f1d573bb84,32,34),(0x755a85f52b1f1c4dc37b80,32,36),(0x1962e6ade984b3cd33dbf0,32,47),(0x9a766beff395321b15caaa,32,62),(0x2e96f0a2e7c3580ec72706,33,55),(0x4fd2de53db413bd27655d2,33,59),(0x1bdb8c1fbfed9298d5e83e,36,38),(0x7c9bfa65b69feb0df644c,36,40),(0x3a818753ed942bf7f643fc,36,52),(0x4ffed02d46004d7359f30,38,47),(0x19b26afdb7a12809ee2b4,39,55),(0x3ef2053c6a981b5ba8502,39,60),(0x61b965cf2b91ba4838b2,40,45),(0x1018250fca75e892f1da02,40,46),(0x6970dac76cd6aa3cc4977,40,53),(0xa13342326f5a59186de23,40,56),(0x92bf607537b609c5d3c527,43,58),(0x11e5c5527bf298ecce03c0b,46,62),(0x150f5668110220c446773,47,58),(0x1b7bd4dbc0ecdd2420678b,48,62),(0x7daf5bbf1a45e199215ef3,50,50),(0x15783a75b555a49fbb81cc,50,62),(0x88517d79d8ef3e68b9a99d,52,52),(0x590668b940b98b7a8a62d7,53,59),(0x107fe5751f17cc89b43ae40,53,62),(0x378ace4c7def2f02485e1a,54,59),(0x63183537f21bee6d749661,55,55),(0xefce63ffd5763ebf2640f,55,63),(0xb0ecf158151099efd4544f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3436

namespace W113Vega13.C00.N3437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x42407724fe63a39d850840fc,0x1001010201110,[.raw 2 0x1f77f57 38 0x12f0203903e03903804bf3201e12e01af2b0429152808fe240bdc235a2003b81d141c09b019]⟩,⟨2,0x849f9fa8e472fd15b4bbcc78,0x110102000110,[.raw 2 0x35dffd7 33 0x13c025a3e1e3b3c381e350a2e052802210620021a22191e18060d018c0301c31b]⟩,⟨2,0xd4f208cc8060046424f9d4e,0x1001010101210,[.raw 2 0x1f77777 23 0x12f020a3e053c0a380a320a2e0220041d0218020d0f13]⟩,⟨2,0x1c98692e610a7811370508ac,0x1010010201110,[.raw 2 0x1df7f57 29 0x13b020a3e1e3d0a3a233805360a32052e28220a1d081c061706124119]⟩,⟨2,0x750c24f47728aa08e11c4ca,0x1200100111100,[.raw 2 0x1fdf55f 27 0xa3e053b1e3705340a30232b0a240221061802130a123717012c02]⟩,⟨2,0xd8111375537efd1afb437b2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020004013902]⟩,⟨2,0x254b9538fc8815f756f4d68a,0x110101010201,[.raw 2 0x35dddfd 23 0xa3e053c0a380a320a2e0220041d0218020d0f13012f02]⟩,⟨2,0x13356b23e71b68a65b2542e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x4e7c40d732de54a1089fd0c,0x1000100111102,[.raw 2 0x1fdf55f 12 0x13e0136012b022408012c02]⟩,⟨2,0x1dd7010b3c137ea44583316,0x1010110200100,[.raw 2 0x1dd7fdf 25 0x13202053e0538052f052c0a2b1423061d0219021328031415]⟩,⟨2,0x14cd5be1669e01ec16ddcc46,0x101001010211,[.raw 2 0x377ddf5 33 0x643e0a3a4b384b373735192f052e052d4b2b361d081a0a180811731b0132020304]⟩,⟨2,0x74445a1715ea271b168d2ac,0x1001010110201,[.raw 2 0x1f775fd 29 0x2d3e233a233814370a361932372e2d2c1e231e22121916185019012d02]⟩,⟨2,0x1df8c832fce2c294f26107de,0x1110010000210,[.raw 2 0x15f7ff7 23 0x137020a3e053c053a0a350f2b021f021d041702160f13]⟩,⟨2,0x57f010ecefdfa6465554e1e,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b022d3e4137193619341933462c02280227121d0a190817020d019119]⟩,⟨2,0x73b69460e3be5964179092,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b024b3e4b3c323b32324b2c012a032801273224141d3219281601c819]⟩,⟨2,0x752788dbb68067421c6566e,0x100100111200,[.raw 2 0x37df57f 29 0x12b02373e193b1e376936018735503101260a210a192017140e028917]⟩,⟨2,0xc176ad6bbc87f7f30c995d8,0x110100200110,[.raw 2 0x35dffd7 35 0x13c0222045a3e1e3b3c381e350a2e052802210620021a22191e18060d018c0301c31b]⟩,⟨2,0xd160266cd2914a3e08f97ea,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x143e0a3c05370536052f052b0a240a22041d061914150132012c012b020308]⟩,⟨2,0x57a23d237711306260ad4dc,0x101101210001,[.raw 2 0x375ddfd 29 0xa3e1e3d0a3a233805360a32052e28220a1d081c061706124119013b02]⟩,⟨2,0x550c9957204bda2605e4a2,0x100101111002,[.raw 2 0x37dd57f 12 0x13e012c012b022408013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3437.length) := [(0x1c8c19bffaeefcd4815a981c,3,40),(0x21485772801146c36bd862d0,13,25),(0x4082a400cc406d4f7a34d3d8,14,29),(0x2bc27c893555a7080646d80c,14,36),(0x1821c2054a36f9097709fd48,15,46),(0x3f98f7a47a4f93ba7eb3738c,17,43),(0xf0c5ee479ddc6fd670634fc,18,24),(0x197b78f39d4884c253d035b4,18,25),(0x6361f2dea94ae1f3369444f4,19,62),(0x2e681287da904df655d55d42,20,50),(0x33dc6e5d08db13ffb5553c4,21,29),(0x27323b446842c83f61cb4d68,22,59),(0x49c88d50cc078b3c454a18a,23,40),(0x3a6b8b884014a8384c532ab0,23,62),(0x2103aa72e3449762914ae1e8,24,34),(0x13efecbc0279b8f720420a6,24,39),(0x10aed56de8987601e64ee64,24,40),(0x61169565ffd9edf2d83630e,24,41),(0x11e2027ebba97744dfd3b2a4,24,61),(0xb2b1da306578f8fbebcab88,25,25),(0x2f7f4a43554323638c2a41d4,25,29),(0x180610ec91343bfd58eb725c,26,29),(0xf8f195e552e61a52a3d77dfa,26,55),(0x1968416a2269bb8e5557ba2c,27,29),(0x2a56247cbf10aaf6c67a5f18,28,29),(0x15f05bae1692334ea9b6900c,28,32),(0x8f4d1aaf6647aedeb8f53f2,29,38),(0x4acc4c3679b5ee30602675e,29,42),(0xbb916aaa8b81abddcf33234,30,53),(0xafc5f30c12ebe2b8754983e,30,54),(0x272a70a666901e5fece870e6,30,62),(0x600a78c370bf19b1cde2af26,31,50),(0x1074791a8307393fe4fa8228,31,53),(0x5a9134b7e5f5cff926e65d18,31,62),(0x59edc0808498c4541e16fe4,32,32),(0x1fd08a2b0ebe53abb4dfacc,32,40),(0x50ee3aed1682b4d94f442342,32,46),(0x11db9990c7658902b3bde90c,33,33),(0x4fbcd1fda9a4462ec7604576,33,46),(0xb0271654b0fe6a0a97f5fc32,33,55),(0xba635eb6793deb27ec5d7ce6,33,56),(0x21f7fa9a0e822904d16bf63c,33,62),(0xf91dec6634cb2811e47f7d2,34,38),(0x43c868150c4f4c81631102c2,36,38),(0x7c439ec3b21863d64aa00b6,38,43),(0x27eece0ada2c2d6984a610b,38,45),(0x10046ced041a0c59dc2dbb7,38,55),(0x663fd46fa59172c83dba4b6,38,60),(0x40dad2cce69622a11616dc0,39,44),(0x9050e25a0d24f1bb1622296,39,47),(0x126b4a0606483c7897787fb3,39,53),(0x236e8757ded10e62d3d2bb16,39,55),(0x54e7b90053d8c12fff408c2,39,59),(0x88d0a8196bf2a11bf9632c9,39,61),(0xc163047c7cf9a88f63df266,39,62),(0xdb0b8e4d52df6049626841,40,40),(0x30fdd4647e09546d45efc6d,40,53),(0xb97647c164a6df229948b04,40,56),(0x4346e22d495a31a750735b2,40,62),(0x79cadfefae60355a560437c,41,44),(0xbd9000718b24fca8f5d5286,41,46),(0x926963702703b64bb49a226,41,53),(0xa9ecdd685ef3e27cf334256,41,55),(0xbfecb92965c15ccabcac17b,41,56),(0x13c058d7ccbd5bf1c6fe73a9,41,62),(0x150cd4cef18bf38503ca6b4c,42,43),(0x5686e62c22e367abbaeabeb,42,46),(0x9dca825090d200d4460e6c8,42,50),(0x8e2201ec058f898ae3b654b,42,55),(0x1defccd83132edc28a0e488,42,56),(0x2c2f84a3298a32aceb7d371c,46,46),(0x60dfd3b127cd11db341e2f90,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3437

namespace W113Vega13.C00.N3438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8297a3b2707f1d458beda,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x90fb4a700d887249d782,0x1011010000211,[.raw 2 0x1d77ff5 19 0x136020538052d0a2b0420021902170211140f]⟩,⟨2,0xb34f127c05f48c01ac06,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02013c013a012c022408]⟩,⟨2,0x34fddc768071995e7aad2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013c02]⟩,⟨2,0x84856c14c051e48032bfc,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3c05370536052f052b0a240a22041d06191413]⟩,⟨2,0x6b00c8b789067792a566e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020004013902]⟩,⟨2,0xccac0ff5b0f5e1af94ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x78fc2942fda8a15aa6fae,0x110101020110,[.raw 2 0x35ddfd7 21 0x53805370530052d0220041d021902180a11013c02]⟩,⟨2,0x31b7f3e39b9feb7f76a68,0x1200100111100,[.raw 2 0x1fdf55f 23 0x53c0f3705340a30052d142b0219021806121e13012c02]⟩,⟨2,0x20800e50570833250c284,0x1210010000110,[.raw 2 0x1df7fd7 21 0x1370205390538052b021d021c0217021602120f11]⟩,⟨2,0x448bb48d0bc2c8aca9c2e,0x1001020111001,[.raw 2 0x1f7f57d 25 0x13c020538053705320a2d0a2c0a240220021d021904180f15]⟩,⟨2,0x1cc073cc95967b1da9272,0x1001010121001,[.raw 2 0x1f7777d 21 0x13c02053805370530052d0220041d021902180a11]⟩,⟨2,0x18431cdd1129214524ece,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0xfdc012d5c805afa05912,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3c053805370530052d14240220021906181413012c02]⟩,⟨2,0xffe841b08188d33c4642,0x102101111000,[.raw 2 0x37dd57f 6 0x13902013602]⟩,⟨2,0x244de2fe9068325083b12,0x101001210011,[.raw 2 0x377ddf5 23 0x538052f052b1423061d021902120f0f013c0132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3438.length) := [(0x180d8224218216bcbc802,3,42),(0x112e1beb48b4181521ed0,14,29),(0x29e4743335a2525ae41fe4,14,36),(0x13eee2befe78c4a7c6b718,14,55),(0x186b8e29878ad0f460604,15,55),(0x10e45c3e1d3d1ace6e9858,16,45),(0x32330863b07dae63b1876,16,48),(0x419df744468d4f6db0a44,16,58),(0x686484cd600a422384dfc,17,29),(0x202c6f720863a413987aa,17,43),(0x65454acc0289eab808e24,18,24),(0xacba2af6695297c57eee0,18,36),(0xd8918255eb3ac85b61710,18,47),(0x200959135c14e7f349ab6,18,52),(0x6a8e12d55fcd59b7f4afa,18,57),(0xea1fc0937a7df0bf90a4,19,58),(0x212ad0bbf6b63cad58ec00,20,35),(0xc8b9e2b55c4b693b7e538,20,46),(0x465df4fa7f63668446706,20,50),(0x19c88cb862f45032362d0a,20,53),(0x3efcc8d200cdcc86f1a48,20,56),(0x1011d3ff7e4ad2f4306be4,21,29),(0xe8682e394c741a44e2f2c,21,55),(0x2f89885bb5d697f6f69c0,21,59),(0x4cd501ff89b007f2473ac,22,24),(0x4e2d3d77da7623a38c49a,22,53),(0xc2900f90538f4534eb1aa,22,56),(0x2547641e75ad2dc2f3c44,22,60),(0x8f806a2fc360c02296db0,24,50),(0x5c2b2ccaf959a91ad91b2,24,54),(0x19d6706adf3addf9a1910,25,25),(0x3551613ace417f06f9adf0,25,35),(0xc9b972d9777e0bcf3189e,25,52),(0x393225a0571beb0e10454,26,29),(0xaec77ce5d82964feb3db0,26,34),(0x4476e1d10eaaa75fff07c,26,35),(0x321b13eb044ba56746b128,26,55),(0x21ecc2a55777db38137b4,27,29),(0x817c3a78b69b8742397c4,28,29),(0x41898480fa906f3b524b0,29,29),(0x8d9057e7c66cec43e65e4,29,32),(0x5fde9c50e36e9b2510aa4,29,33),(0x1e2740296a155b2babc0c,29,53),(0x1062b2145e6e05438bd3ca,29,56),(0xeb891cdea1e25afc1e504,30,45),(0x2bba9f68eb9ae856e951ac,32,34),(0x4d0256530b1e71ac71e2c,32,36),(0x415a353f7db4cfff7e074,32,45),(0xacee9a8e4ed2891dfcd32,32,47),(0x5708770b562aa1e83e660,32,59),(0x60c8550b396c01b97d4d0,33,36),(0xf2de36fe890d75c4055d2,33,55),(0xe1a99325194eb98856840,33,59),(0x11df4a6d9f7559ece3694,34,38),(0x26d9471bf03ff564383b0,36,38),(0x3f1d225431c1455446a18,36,40),(0x1df4dce5220dc408b229da,36,48),(0xac2f24592dfe72b1ef6d,38,55),(0x14d24523b649cf66f7fcb,39,45),(0xcdd09ff76c07e00ab08,39,55),(0xa00b971101e8772eb3a4,40,53),(0x1965be89c6ada905a2019,40,56),(0x2fc6989a5dd351fdf2dae,40,60),(0x88126e9a9a121bf59a4,42,47),(0x1e0602722ef5544ff066d,42,55),(0x660d51cfe5b3511a919d,42,60),(0x3a511b1b4147d443536f3,43,48),(0x10a4424838d515444f07b2,44,44),(0x4c04ee436adeb48635c9e,44,53),(0x121384849f0dfc41902126,46,46),(0x23c2bf208fb70b619fa04b,47,58),(0x193878c31fa887adf0a917,50,50),(0x220d4eadd3c695c7ed9b35,50,53),(0xa286010eafc7056ffe163,52,52),(0x45430941883787d81291a,55,55),(0x47022d4bea1dafdc9460a,56,59)]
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
theorem conclusion : AffineWireTree.Solves t3438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3438

namespace W113Vega13.C00.N3439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6ffadc48eecf8e617c094d5f8,0x110101001210,[.raw 2 0x35ddf77 27 0x12d020f3b0a3a0a380a3714360532142e3c230619081806172817]⟩,⟨2,0x3e338fb3fbddfb592a0682fbe,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02143b0a3805350a320f30052e052d01283c245a230c1d2d17]⟩,⟨2,0x994bf21fdad9b8d8e593c732e,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013b0130012c06]⟩,⟨2,0x70210a2e9657afbd8b9e17788,0x110101010201,[.raw 2 0x35dddfd 35 0x1913b01be3823374b350a32143101f5302d2e04283c230a20241d021501eb1b012f02]⟩,⟨2,0x35841cfac4eb47db912cae472,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x1fe138209cfd4007e9796a11e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x12997efce3a3b0f260e0ea176,0x1010210100100,[.raw 2 0x1df77df 10 0x13202013b0203020106]⟩,⟨2,0x7a2ac73cb0a06fcbe1e1d39c,0x1010210101100,[.raw 2 0x1df775f 10 0x132020304013b020104]⟩,⟨2,0x48bb92a3f0214782bf0396360,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x368c5b4de83dc7cebe73490c,0x112101010001,[.raw 2 0x35dddfd 10 0x13b0130012c06012f02]⟩,⟨2,0x3d188f9e048fda7c094f4c0a6,0x101201010011,[.raw 2 0x377ddf5 10 0x13b0201040132020304]⟩,⟨2,0x13254436b4dcfe07515e8521a,0x101201011011,[.raw 2 0x377dd75 10 0x13b0203020106013202]⟩,⟨2,0x576e1907ee0f878234d64e46e,0x1110010000210,[.raw 2 0x15f7ff7 16 0x13702013b013a01350224022304030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3439.length) := [(0x3c42780f090b0b0f45317f1f2,3,38),(0x5a32a5f94c3384fa419dcae5e,3,40),(0x54b6b65fbb57b9ba3a967a08e,3,42),(0xaf2f57b826dd7f584be787c,7,40),(0x74d7544b2bfaa4bef6293b264,14,36),(0x3dd2bc7d65b9a5257b2404e4c,15,25),(0x78bfe0e3b5dbd5c8c60ec0a10,15,35),(0x50d8548110487febc4f243380,16,59),(0x7e78aef53043ffadf4e210f2e,18,43),(0x2aa583e32b60ff4928951f1d4,20,53),(0x21142dfda5818e2fe2cb32d4a,20,55),(0x167daa56c6c34ba06dafbd36c,21,36),(0x34e196f5199de2c06fa295290,22,50),(0x8c25b3fb055804af9125c3b08,22,56),(0x8c4728dbfb86e150489afeb4,23,25),(0x6198b704387e1d6a236904698,24,34),(0x33144309ca0a0a8c530e59e74,24,35),(0x11aab407f0d2fefbc3afd5932e,24,47),(0x552a8250784b569864b914d2,24,48),(0xd9dcc52b0bfa74aedd6a17c0,25,31),(0x53947f6018f1886f8fd371b88,25,33),(0xbd4a19957e11f53b1eb6d634,25,40),(0xbca16fdf2a0d4c4f3e369d96,25,41),(0x5942096cc63ee0ee4f57d15a,25,42),(0xa5f6adb74cdf9f682e428ebba,25,46),(0x93b11580507ecb7c74c718014,25,52),(0xa88b6f86af33389b92c46e7ca,25,59),(0x5e02fd36d25af830d61fc4cbc,26,35),(0x1e876dc3f3f16c9b5968bc9a4,26,43),(0x53a924dd30b610cc9fe4a118e,26,48),(0x1471282a91b11931a54cea1e9a,26,55),(0xce20d6832744cb6932720024c,27,35),(0x127fdf3460f966369d20196ef0,28,35),(0x3fbfcdef66a749ad5a163d0e0,29,29),(0x5a6b04dd45295cc0687e5ff4,29,32),(0x14042af205d6f4bd29e75916,29,38),(0x74c49f59ea7ca605e594a8dda,29,53),(0x410225f34efe280eb94d9c766,29,59),(0x3d4994d5bce864f77f3d43954,30,35),(0xb196767b76cc7d23506af3c7c,30,50),(0x53a670c0cb68c5f85d773f0,30,53),(0xb1e500687eb09d85dcafdcd1e,31,48),(0x60cbc3bf7038c11c92ebb6c6a,31,55),(0x1c43907e06c386ae99333d790,32,32),(0xbe12da919150ace1e1485220,32,40),(0x7e2098fe38b3f4a4fd29025c0,32,50),(0xca48bd68608d1c7f0fd47776c,33,36),(0x451123a025c7562c71bb6912,33,52),(0x20667b2b0865e985f9f700afb8,33,56),(0x338b0d1cc4e69fbaf9bef12f6,33,59),(0xd337844bdc60dd2fed338674,35,42),(0x91699d34dd59ecc750113a4b6,36,38),(0x2d13f7f82471cdcaa1fc28ce6,36,40),(0x394c0794da8f0518bc5e1ac7,39,45),(0x14f6b7c5a52f72c6b6ad05eab,39,53),(0x23f36a991142559eac4e96c05,39,55),(0x21357d19fabcdbbb53b8b5813,39,59),(0x8b4df94ca335410900f5ab0,40,40),(0x191bf0200a75a522829e066a,40,44),(0x1af471cf71e7f370e59369c0d,40,46),(0x11ae71fefb4b2f5bd6905e484,40,53),(0x1d006f414217aa7c45f21b6c1,41,48),(0x22d41bd8c72c33d793d5e89f6,41,53),(0x1c1b93787301448ecb432c90e,41,55),(0x644d681b79f4a31d0709d05b0,41,59),(0x9509f255ce994ef43e074f24,42,48),(0xb4a587fbc8a52582cd045738,42,55),(0x634007b995e3d496e9b41ab25,43,43),(0x5fc14289ca9afe3e72d9bb75c,44,44),(0xd11f0c9bb67684c873a2bf300,44,53),(0x17fb1ac9c7009d99f68ac678da,45,49),(0x26fc975bf36dc645c1b3d49bd2,46,46),(0x177882eb40f66db853f9937d0,46,51),(0x770549550505cffe5c4e5f0c0,47,47),(0x37012b112154221f202552092,48,52),(0xb789093df3e2facf8fead2ade,50,50),(0x31e15db8e367874ec068f9b55,50,53),(0x5409e6b4b8575eb9b42c31405,52,52),(0x669f095c81804654d2bdb856d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3439

namespace W113Vega13.C00.N3442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x15dd900d740365f4dfeb4,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0x826568bb1152f9460208,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02143a05370a350a30142d01280a23021d061904151e15]⟩,⟨2,0x358476979ae4faa5195cc,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3a05380537052e052b021d021a06190a071413]⟩,⟨2,0x5a0a9dd350137059e008,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0xcaae836fdcb8fb0bae0c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x35d7daea510e18f47b18,0x1011011200011,[.raw 2 0x1d75ff5 25 0x143a05370a350a30142d01280a23021d061904151e15012b02]⟩,⟨2,0x151f637d0f5848eacf6fc,0x1210010000110,[.raw 2 0x1df7fd7 25 0x1370205390a35052d0a2c192b021d041c0219061706122315]⟩,⟨2,0x6ce28d9b841f07d2a9d8,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013a02]⟩,⟨2,0x5acfbaa6f0e67d5f9e8,0x1001010100021,[.raw 2 0x1f777fd 8 0x13a02012d020404]⟩,⟨2,0x1587e1ae167fb55d41638,0x1001010201011,[.raw 2 0x1f77f75 19 0x13a0203040532052b0420021d0219020e0a0d]⟩,⟨2,0x100bfb583ba7035b0798,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13002012c02]⟩,⟨2,0x1146384c4bb24c023110,0x110100211100,[.raw 2 0x35dfd5f 31 0xf380a3705350f2e052c142b1e220c20021e021d021a020f3c19013a020604]⟩,⟨2,0x607c3489388f1dcdee00,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3a05380537052e052b021d021a06190a071413012d02]⟩,⟨2,0x6c7028fb9bb3986e330c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x61399f7e0a6f5c17a244,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3442.length) := [(0x811d59554b0b3dcffbd0,3,40),(0x222a921ba5dd3f6c4960,3,42),(0x65bafb05ce3e811ce698,13,13),(0x11a7c08571b6afaaef20,13,29),(0xda133f1317e58c34b628,14,24),(0xb73c8d27583cce22386c,14,55),(0x3a4a7bfdbd6f6ccc8b268,14,58),(0x2ca10c3ae99ad0ea8def6,15,55),(0x6feaed8825dddc7609e8,17,24),(0xdb105526e9f8f8500544,17,29),(0x6b6d34573eed2fc6b924,17,56),(0x11365c2f7753b182b74b8,17,57),(0x692df50def4008ab779c,18,29),(0x49ec750a1ac4c5839c76,18,55),(0x4ea6070c8d6d8de075a,19,55),(0x1840f92e65a04a2a0157c,20,46),(0x2015c22d62d7c54dfb3fc,20,53),(0x33d0e73d8aa557f8fa218,21,58),(0x940ff5cf98602dd74f08,22,24),(0x55fb019790af1e3e0ee8,23,29),(0x30f40c54f077dd4076f0,23,55),(0x1dc730e23278b685c4a48,23,56),(0x1d90d79f44da8e5b8a34,24,39),(0x1155078a76fb5008e7cc,24,42),(0x54729027b971724d5230,24,52),(0x13fdee4d4572ebd8284dc,24,57),(0x200b474f9f65cedf61d80,25,25),(0x119e977be308959a4c41c,25,29),(0x5079ca0470719ab471380,25,35),(0x2a446ab8856068de5b02c,25,50),(0x2b8038fd583b8842e09da,25,55),(0xf71b27c36b322856cbc4,25,56),(0x4c0d461fc98fe3bd6d858,26,46),(0x719b941582eb0cfb1e14,26,54),(0x6987656b215fcfada5c7a,26,55),(0x1158d97560791c07b655c,26,56),(0x53953f457f02833e1d140,26,58),(0x3a1449be095680b588374,27,53),(0x195752070c1f72795be74,28,43),(0x99055e6bd2a492ca6e4,29,32),(0x1f1b270740ee94ed36a0,29,33),(0x10a5525e18ca6cd51332c,29,43),(0x4996450b91cf1f545286e,29,44),(0x2a2222747f0fc54b5e790,29,53),(0x53f2f628c3ebb7939e4c,31,31),(0x26ecde0ca5e24785638,31,40),(0x67a0ad4518f26c11052e8,31,45),(0x45294a2ae359f1c0be190,31,46),(0x1943d12a2410b3a9650a6,31,50),(0x2f0f601f9e889f6d4aaaa,31,56),(0xa5ee6c11f678fb8831a0,32,32),(0xc7553c7544921c7ff00,32,41),(0x255005f3fa90b814008e0,32,43),(0x183292f9914168196a0b0,32,50),(0x5670f2abc2424ef06314c,32,56),(0x320e8d135750211ac38d4,32,58),(0x1adb579edca9daad4d8,33,40),(0x16d7a8893bab01b67d622,33,55),(0x1edb3c0c259c9cf70e0b8,33,58),(0xe88894da17531712a5cc,36,38),(0x3675791a8117e6a6507c,36,40),(0x525d6704e5d12128f9b2,38,43),(0xadd07aa152989f81cb4,38,55),(0x3bf4ce3a3739265487e,39,43),(0x3d17055e40d351908a9a,39,45),(0x8d2abf09d35f12d6dce,39,46),(0x202dedd07cbcfda67247,39,55),(0x130abb414698a4698118,40,46),(0xa0da43e831b652e48cc0,40,53),(0x34650078766c7b82a5ae,40,55),(0x24713d7c0f499aae2eed,42,55),(0x14d7ee337518b598375ac,44,53),(0x205498439c7689605cdee,46,57),(0x3aedfd58d21a4745fb6a6,52,52),(0x35b0176d555b78545d2f4,52,56),(0x203cbb3338856db962176,52,57),(0x252b809d3cd41a182aa60,53,58)]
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
theorem conclusion : AffineWireTree.Solves t3442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3442

namespace W113Vega13.C00.N3445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x51cc1648bc9005223f53fd96a86,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d020a3c0539053805370536052e052b0a23021d021a0c1904181e19]⟩,⟨2,0x40247707825f82a3239fa0e7b6,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b02193c7d3b7d396437643601e13102c52c0e28012728190a153c0e140d05ee1b]⟩,⟨2,0x14cf20d3b0ce01ebab4ba64ef92,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x2563d0ea99165469913abdce93e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0xbf61ae4514d871ce6c7806d570,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53b053923370a341930322b0219021804170a1202114617012c02]⟩,⟨2,0x10eec3d8894565fa2e81d2de758,0x110101021100,[.raw 2 0x35ddf5f 29 0x13a020a3c0539053805370536052e052b0a23021d021a0c1904181e19]⟩,⟨2,0x954633adff3cc8840d46d4d9f8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0132012b06012c02]⟩,⟨2,0x1bfec3f899c34710b9cae622f22,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0132012b06]⟩,⟨2,0x1fcc45e05daad3f024670b597b6,0x1210010000110,[.raw 2 0x1df7fd7 25 0x1370205390a35052d0a2c192b021d041c0219061706122315]⟩,⟨2,0x1eafa44174c8db2908ae35f9450,0x1001010120011,[.raw 2 0x1f777f5 29 0xa3c0539053805370536052e052b0a23021d021a0c1904181e19013a02]⟩,⟨2,0x9cfab05b5cad7280e9f6dc8e60,0x1001021011011,[.raw 2 0x1f7dd75 10 0x13b020132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3445.length) := [(0x3b893f2cad4ac92bdf405132b2,14,54),(0xbc698e0e7f126cc694d904c5cc,14,55),(0x4098ab2ecda83c4c25feb9b4d40,14,57),(0x40cef9ee48d136fe2506441c55a,14,60),(0x424c733633e3f23507a587c2aa,15,50),(0x3c06f106e8ad0fff928a1be1772,15,55),(0x66978a3d6cd5e491ea6b790ab6,16,43),(0x4f3ee6282aefb429a4d0de8a0a,16,55),(0x1279d0c7f2206566d3835953174,17,29),(0x4701381c75af03f09c68c0bb14,17,57),(0xe742508fed395e5cbbfc5bc134,17,60),(0x12741e815ffdbd13d24f65680,18,24),(0x8cf4e19520f10d040769d1ec80,18,29),(0x487d9444c281a09b25a8f096a4,19,43),(0x372f7e61169bf1c7e9fabaaf93c,20,43),(0x19cb6f9a00744ad6a780d2eecb2,21,50),(0x2fac09f60022f4af1f2846eb3fe,21,60),(0x862b377365ef97e0c79732ebb0,22,22),(0x2d0b44fd31a21abcf9a1d4d9140,22,24),(0x1591e0293fdaf0cb240737e7484,22,46),(0x19f71add2b7e8513a1e5f619dce,22,53),(0x12d4ee6a736e4dbb6cc0e221094,22,54),(0x2fe20f233f90de0e93a5f05ca5a,23,56),(0x13a063aad415001c195d12dbda4,24,24),(0x2d13a7db5558f2fbfd04e448d22,24,52),(0x21521299712c736e95671f11822,24,54),(0x36e15e56a43b06d2474fa18a9cc,25,25),(0x21410b5cfc0841447ac0421f920,25,29),(0x4c7f4649e2785d136ec9634f24,25,32),(0x817930cd5c2aa1bb0126cddc344,25,35),(0xa05f351d3e3a96f484a629884,25,41),(0x28385c3f713a3ff0ee55c773e40,25,44),(0x23b8569bc636bb475089681f1a2,25,50),(0x74dc9fe62d49239fefc97561c5c,25,55),(0x214fb47d1d35ecd53c24738b4f8,26,46),(0x6ab062992c5348ce70fd83af1a,26,50),(0x76b2c2b22ae1f602f62e2ab7f96,26,55),(0x209ef8777c789b6dd594facef9e,26,57),(0x215f864bcf5e700c72fcbb63e20,27,53),(0x139f0e717da325176a8a9fb27c2,27,57),(0x40005ec3ceb2651aebc4502b8e,29,44),(0x32d32e9f521de7ef2398623bedc,29,53),(0x135206fba7f9a0a3970702fc42a,29,59),(0x194ef241fcb94cd18039e643646,30,50),(0x419800f44a7543fa01898d2c562,31,45),(0x2044ef91fcb24e11ff1e7cc0e10,31,46),(0x2b8b7bf7e7e27489b7de716fd42,31,54),(0x6211b4e6e7df645824f46aab8c6,31,56),(0x62f6f6158090ee14038ecce44f8,31,60),(0x2bf5e7bcd689841ddefd7652428,32,32),(0x1f5050af07d02b2833018857b0,32,50),(0x4d8540cba18d42895e4a2dd61b4,32,56),(0x4ba352ff08a53edfb88e0026b84,32,60),(0x3c7973f0357fb4224919ead6b62,33,46),(0x2715a4f41dadbe110b1bb6bbb64,33,57),(0x149afd5537255fe6888eb302dcc,33,60),(0x2910909f5d13775fa4b4abfafe,35,41),(0xb093be7fd9deaa16e88362b8ea,36,38),(0x1e72fd3bc03a9e6f92ff5f013,38,50),(0x245a9f088d9d9396f6fbb83e49,38,52),(0x2a89aedc6218a599d5e4eba8d5,38,57),(0x18e778ca2092a529f81a759414,38,60),(0x87c7eeab608c39039e2ee799fa,39,45),(0x1f9d28715c4e122a9557a0ab80,39,52),(0x37731382f20e9483bda28edfd8,39,53),(0x4a4c5c3c083c6f9d2f691ea0da,40,45),(0x594ba96e7a6a8482651d6a5ecd,40,53),(0x4568430cf6348e9dcc0ddf3a21,40,55),(0x234acc99a52c98984d6c11ebea,40,58),(0x51c5b957c8888851a18fbfdfc,40,59),(0x12492f7cf5b971a3422bc9f43,42,47),(0x5485652c8a41bb3d5673ba42ff,42,53),(0x45550c40c22d721c3194615d9f,42,59),(0x7158a3d99a861eb422ba2cca1f4,43,56),(0x1398b7f325b40f437e25ec4cb12,44,44),(0x13b14302ff907c755628abc6edd,46,52),(0x12ada760f323667670590df31a,46,59),(0x7657756e9332940c69e7ae799ce,49,52),(0x3eb7a7b52e09568af5bc71c523,51,51),(0x9bd78a9e66eecba996297cd6d0,51,55),(0x216a5712865d6f0f4629d3f3d0,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3445

namespace W113Vega13.C00.N3447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x621b03e8ed132090e32d8d0a,0x110101000120,[.raw 2 0x35ddfdf 8 0x13d02013b022204]⟩,⟨2,0x654b362abb195dac59e9b8,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02643b7d3964377d3601e13102c52c0e2801270a1f3219320e140d05d519]⟩,⟨2,0x1c31448c055c3887047d1c8c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0132012b06012c02]⟩,⟨2,0xd593eba7bfc5c678ece19b6,0x100100111200,[.raw 2 0x37df57f 30 0x12b02193c373b0f3a0a3750365a3519340f32283102281615020e01d719]⟩,⟨2,0x1cea0169f17949e4d8f721da,0x1200100111100,[.raw 2 0x1fdf55f 30 0x53c0a3b0539413714342d305f2b04190618041718120210018719012c02]⟩,⟨2,0xf561d4766c9972766c42844,0x1001010111021,[.raw 2 0x1f7757d 8 0x13b022204013d02]⟩,⟨2,0x7b487927535eaa8fef72b7e,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053d0f390a380537053619350a320f2d0128142414230c192319]⟩,⟨2,0x41af8a7957d1bb4df4abc0e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x49ecf8967c9c149d2cdbb84,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0132012b06]⟩,⟨2,0x1a70fe2319d4766ef1001114,0x1210010000110,[.raw 2 0x1df7fd7 25 0x1370205390a35052d0a2c192b021d041c0219061706122315]⟩,⟨2,0x11ba497297d47fb7f9764952,0x101001210011,[.raw 2 0x377ddf5 27 0x53c0a39053505340f2c192b14230220081d0a1923150132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3447.length) := [(0x1e9c098923907aebc3a4dec4,3,13),(0xdc86ea72e74244289b9a1f8,3,15),(0x33c9f6b611dee9b0d265c478,3,30),(0x146bf2dc4f5604282dd48e8,3,38),(0x4aa2d386c249cb43245ce78,3,41),(0x1dcf6d5b0e513a25f5dc7ee4,13,35),(0x4cf5dbfaf4ffbd013bc411e,13,57),(0x4c55dd64d68b71e41d7fd460,14,57),(0x18c42279b6eb20e69e143032,15,55),(0xc7788065d766c66766b6230,15,56),(0x1ac6ddcc2181863aefe3a6d2,16,55),(0xaf95bfcc02bebc54c9eec1dc,17,36),(0x1871ec1c1582cfe28405dadc,18,29),(0x4d7d3161b35fede914fe647c,20,53),(0x108d6aae9992b2aa49f8c18e,20,60),(0xcd2209eaacf29193a0a99e0,22,22),(0x111dbd6a57918dfd4355ceb4,22,46),(0x21f7e1a2365345e370a1d0e,23,56),(0x1d193f4f6360dbbe05576d4,24,24),(0x2e05ef0c7fee37de4e0a856e,24,50),(0x748669eb26b0df92103c632,24,53),(0x4c2dd9c14bc18ee4fe71fa54,24,54),(0x2f28975ede005dbdad86eab2,24,60),(0xf8cef6c101a9836a893357dc,25,35),(0xc31aeff016e5497c8c9c48,25,40),(0x362f9d95c41bfb884647b524,25,55),(0x5769b4ef7be1173c5d1f5464,25,56),(0xe820849562612cc8961aa14,25,57),(0x4f6c8a0b7aeae5e6f3255dba,25,59),(0x758a61bd955a3e79855c46e8,26,35),(0x2dd0e46137ff7f16e8bd91ac,26,43),(0x66d3dac87caa23e95c2efda6,26,46),(0x2049a9a705cb6416649a35f2,26,55),(0x172cdddf763af9ab5c4061f0,26,56),(0x593a2513c1d8d781836eb750,26,57),(0x362689fc99d882d91625b44a,27,53),(0x62daa609fffce60aaab35c10,27,61),(0x37a5d8e07eaedfe256303a22,28,43),(0x15b5e18ec9e29a4768c65ee4,28,44),(0x4a7c84f0e407bafa2e0c64,29,40),(0x30cebcb2f25559d184bfd914,29,52),(0x22a87973d5f4b11fd2f47092,29,53),(0x2621700b091d7e67d8ae05e,31,61),(0xbdf9b519982f61f6587fe384,32,34),(0xd15a47240e4fbd1da4ae765c,32,36),(0x1926cb3e3d3259119c3de194,32,43),(0x4a0f7fda881e1779545cf6d6,32,44),(0xa18d2a31bc67e2b1fb4fd08c,32,56),(0x29fa80f6db18ce654b11f418,32,57),(0x6193311f08529e0d05876c16,32,59),(0x1e188d0b703eebeb4f186646,33,43),(0xd31f9bcff12330120dbf636,33,57),(0x5160a0307538f714f1727f8,34,60),(0x6792e74f5c7f62caf6ea08e,35,40),(0x1ca7e67fa92ea972193025ef6,35,59),(0x23d02fa9e9ce7f72ff9c46a,36,38),(0x72a3f81cfb58c29825f9ad80,36,60),(0x9d1df108d9d532c8d3de039,38,43),(0x346db0fb53863444a10e73f,38,56),(0x3b808c26d06e0d339f0e8b1,38,57),(0xc7810f6f37706256c304015,40,53),(0x3e7c94b9b04bd6defd63ad4,40,55),(0xf9333c9cc9ef4035236308,40,56),(0x82310dfe248ea67dd712d63,40,58),(0x721ca740fa23e9032e94a1b,40,59),(0x3f68db9e120ecbdf8c8e777,41,46),(0x6c071df5db4bd4516274d0c,42,43),(0xbceebb6f0f84a7126ad744,42,46),(0x410e2462e6e67f1d9113f2,42,61),(0x4c939e689a44691c41305f6b,44,53),(0x1eb17de3cfb2b02914329da7,46,46),(0x7ba78ca9621718f54b3f22a9,50,50),(0x48552f91a10746437b69c8ee,50,52),(0x94a3cc630c192f979fd5e96,50,54),(0x883e3a52207756d970fb6d65,51,55),(0x108dac72bacdc79387b8c117,53,57),(0x83e9ea87ef5eae9610faab6c,55,59),(0x4513a98462c533ce8391738a,55,60),(0x15860cc10fce3f99726ad825,56,60),(0x9080b9fdda89f36bb4d06df3,57,60),(0x8a492ad1a56796992ae2e0c8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3447

namespace W113Vega13.C00.N3448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb5b906bb0c4397be231dabe4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013d02]⟩,⟨2,0x22842aee11ac455b7a0ad070,0x110101020110,[.raw 2 0x35ddfd7 29 0x143a14370a350a3205310530142d192b02210c1d0e1902182d19013d02]⟩,⟨2,0xe826ce4ac751510f0d19dcf8,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3d05370536052f052b0a240a22041d06191413]⟩,⟨2,0xe90e153e1c0389e78321ae0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13d02012d02]⟩,⟨2,0x90ece728470a6a9d2c183538,0x1200100111100,[.raw 2 0x1fdf55f 30 0x53c0a3b0539413714342d305f2b04190618041718120210018719012c02]⟩,⟨2,0xa05e0701b27e15c6bd76ecae,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0132012b06012c02]⟩,⟨2,0x1d92cc24f4436376a22d3304,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13d02053c0a39053505342332232d0f2c192b14230220081d0a192319]⟩,⟨2,0x40a73b70d488b00a28a9a854,0x100100111200,[.raw 2 0x37df57f 30 0x12b02193c373b0f3a0a3750365a3519340f32283102281615020e01d719]⟩,⟨2,0x95e3f9f12d8fbbbca25dc372,0x1210010000110,[.raw 2 0x1df7fd7 25 0x1370205390a35052d0a2c192b021d041c0219061706122315]⟩,⟨2,0x56914818dc364575f4147e34,0x1011011000211,[.raw 2 0x1d75ff5 30 0x193c373b0f3a0a3750365a3519340f32283102281615020e01d719012b02]⟩,⟨2,0xafbcf13ba85e0885e0650928,0x1001010120011,[.raw 2 0x1f777f5 23 0xa3d05370536052f052b0a240a22041d06191413013a02]⟩,⟨2,0x24c7f736a788aec326244898,0x110101021100,[.raw 2 0x35ddf5f 23 0x13a020a3d05370536052f052b0a240a22041d06191413]⟩,⟨2,0x9e0892630411aa453954a0,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0132012b06]⟩,⟨2,0x371a7c821956d208329c4898,0x101001210011,[.raw 2 0x377ddf5 27 0x53c0a39053505340f2c192b14230220081d0a1923150132020304]⟩,⟨2,0x136a940c0d5a28e6a19dc57a,0x101021011011,[.raw 2 0x377dd75 10 0x13b012c012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3448.length) := [(0xd951eb7850c4ab0277207294,13,55),(0x354417828b1a7d32dfeb788,13,57),(0x117bed72ad3ff88faa492d586,14,57),(0x69ae0748cda656fe534dbe38,15,50),(0x16d0953541497bfbde15c524,15,55),(0x10c155e5df82c2c08105fe08c,16,55),(0x14c8dce2231bbdd337e24770,17,29),(0x8218584562cbc0e83046d594,17,56),(0x27577e2ea4abccc5553b5e60,18,24),(0x1678b8ceafd6bfac6f9c27b0,18,29),(0x4bbdc4be95e1a5d217d8d5c2,19,43),(0x96d254b3b576445878bbcee,19,60),(0x188af983217948e6c580b10c8,20,53),(0x57d541635c47efe15e81f858,21,55),(0x63b3ddee3a12fd50e001f174,22,24),(0xb863207f9de0ea979001246,22,55),(0xa130753d482053455d56710a,23,50),(0x6cd1d12d2913c899a271f9d4,24,24),(0x20d3261ad7f199b4f3e2289ce,24,46),(0x12e8d83930c195d7c047ff112,24,50),(0x136d94a7e8da71668424359f2,24,57),(0x97cfeb9a6b511589d8c0f7ac,25,25),(0x104230a6f6fc058099029bab8,25,29),(0x20c4d7379f6a0d8383d2761c,25,32),(0x18ed699430116effe7500578,25,43),(0x1dfa675f8a166c6e6e02f3244,25,55),(0x70e6fc41cef55810c6750790,25,56),(0xb3678c5118649c47506de170,26,43),(0xe4c4eba290fcead01decdd96,26,50),(0x1e96a2432fa8c3ed634ea17f4,26,55),(0x17a17a4391a4957ca9752eeae,26,57),(0x1613ff2d334918b19ab4c5396,27,53),(0x408324e940b2ca865f45d038,27,57),(0x356f0d39be35d18d43528404,28,29),(0x3e05c430e30e8f32c9f6af30,29,29),(0xfb53127bf11af11482e8fb48,29,31),(0x71a423e506449b84f22f7d64,29,32),(0x644f4a60c6c56b17f26634c,29,33),(0x1e93985d476fbd500a61f6e,29,39),(0xe1afc3cb04b33a409d519ffa,29,60),(0xb8863444fd9f91c59c1f96ba,30,50),(0x149c3c612180f4184750c173e,31,45),(0xabdc14bb972c4e96e04137be,31,46),(0x347c8bd010a7a0a189843754,31,50),(0x29622c1816c3763751680940,31,54),(0x4d9e77d84edf2ed99aeb3162,31,56),(0x17aa188cbdb5e8e24e6e5e1c,32,32),(0x1438cdff3dcc99d0cc966e2ac,32,36),(0xc1a7a5aba3fb5cf93dc9b074,32,43),(0xdf576c417362984282d02f42,32,45),(0x25774314579479bb03ab12638,32,56),(0x1f7e6b028510adda8b6173ba2,33,57),(0x599d299a962426f994c02fae,36,38),(0x8bec1f9c2964130bfe20904,38,43),(0xb56eda668ad717ea7b278ae,38,56),(0x25a4d3035e1b989a1054c777,38,57),(0x28f9752e6fdc0649aa22f36f,39,43),(0xacffdcbe616f9a0aee3cef6,39,44),(0x208c4c8e786de56aaeaccd1d,39,45),(0xbb955d3d57dcbae97709a3b,39,53),(0x5432176770c34c269d532c8,40,44),(0x29fb0401e3b67b487415b495,40,53),(0xbf9221136905aac41062dfd,40,55),(0x744f7413da6c5e3cdc87799,40,58),(0x22727c853c173c49f2253eb7,40,61),(0x20408b519559f5aaffc5df7c,41,43),(0x197bb55b69f43e20f278a6ae,41,60),(0x323bfc3745a2a830555ea4a,42,45),(0xec43d44bf34e80e63ea83bc,42,53),(0x1e0f360023efa35199e27fbe7,44,44),(0x38cb706bded19feb9a0fa643f,46,46),(0x12c41234142f38e28d14ea020,49,49),(0x9e4f732b6bc7babd5fc74628,49,52),(0x9583183ebeb42b6ca1d3f75e,51,55),(0x48c3e0d1d8a1295ae62042e,53,57),(0x5a370151c68432e76c2f09a8,54,54),(0xa6a16ad5899e3f8129455fde,57,59)]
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
theorem conclusion : AffineWireTree.Solves t3448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3448

namespace W113Vega13.C00.N3450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc51841be1de1ef811b7034694,0x110101001120,[.raw 2 0x35ddf5f 34 0x12d0201dc3c5f397d381e37052e1e2b01287824241d141a01981940180a0302f21b]⟩,⟨2,0x71945d5b9152349f27fdd724,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x199121b0ba351d1816373ac36,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7335f054ebceba84749e18e7a,0x120010000111,[.raw 2 0x37f7fd5 8 0x13c020138020604]⟩,⟨2,0xb2aef3e93ea3318e93d97b32,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x464320ae4beb9844b833a9650,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0x34db3c0f3a9ab82673b20f472,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0x50ac46f570313349c4dd06b36,0x1210010000110,[.raw 2 0x1df7fd7 25 0x1370205390a35052d0a2c192b021d041c0219061706122315]⟩,⟨2,0x695ed5630dcbf80aeed9f8638,0x110101021100,[.raw 2 0x35ddf5f 34 0x13a0201dc3c5f397d381e37052e1e2b01287824241d141a01981940180a0302f21b]⟩,⟨2,0x84a26447260f05fce129c2c6,0x110101011200,[.raw 2 0x35ddd7f 21 0x13a02053c053b0539053505340419041802160f11]⟩,⟨2,0x378e01a68ee3b557aaeed82f0,0x1001010110021,[.raw 2 0x1f775fd 34 0x1dc3c5f397d381e37052e1e2b01287824241d141a01981940180a0302f21b012d02]⟩,⟨2,0x1a98e5bd702520fdd761a0d9a,0x110100200100,[.raw 2 0x35dffdf 17 0x13b02012801270a210a1a181946033c0d]⟩,⟨2,0x21b72911a49924535577ca20c,0x1010110200100,[.raw 2 0x1dd7fdf 23 0x13202053a0a390535052c0a2b0220021d061914030f13]⟩,⟨2,0x2653e5e7f1718ea7459d3a4d6,0x1001010120011,[.raw 2 0x1f777f5 34 0x1dc3c5f397d381e37052e1e2b01287824241d141a01981940180a0302f21b013a02]⟩,⟨2,0x18fed9c3da987037ce63d3f10,0x1001011211011,[.raw 2 0x1f75d75 17 0x12801270a210a1a181946033c0d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3450.length) := [(0x9f67a8ecd59402d331ac8c36,3,42),(0x18ab94669cc71c84d077d1fc0,14,24),(0x985e6354749cac0c90888d81a,14,55),(0x334f63ef3649d21d757463bbc,14,56),(0x358fb5a391e3fa01f95748f40,15,55),(0x522cde76b5735dd58e1cf944,15,57),(0x3f0f358b2e8f1d6e2f061f36e,16,46),(0x78da0ea9c69dd298941a4e64,16,52),(0x2265a859b0b5cb07869714916,16,57),(0x614a15647776413d9ae5947b4,17,24),(0x80c44ae71fce215895040c5dc,17,29),(0x2c47708508b552d851a97fb28,17,43),(0x7e8965d2e68a87c8b45c1a014,17,55),(0x6ef54082575e529eba77b7444,17,56),(0xdfcb6db08125f4bd8931d5420,17,57),(0xdafd70ac51ab3e50e7d96e4,18,18),(0x1861c68f0278cddb1444d1c3c,18,29),(0x3d692c973a095f820627f0868,19,55),(0x16c8fd504dd2574849418a6e8,20,57),(0xfb40342adedc082a25503478,21,24),(0x26d3d80ef6aa0540d74747108,21,55),(0xbb468ec21b38c24ccb7a65ae0,22,24),(0x9fc36d925fe8ec011c504172,22,44),(0xa09d770b90d55c4ad26fb8442,22,60),(0x33dbace8fa94578d68e3c9780,24,26),(0x2b4fd3deed4d5b510dc51616c,24,31),(0x4691f515d875c60b709dbf860,24,32),(0x43fa89415feee159975e1872,24,39),(0xf4fdecf08d90367d64efa99dc,25,25),(0x3ba68e5d78fb0c380de690c8,25,29),(0x45f6ac0ad620288413753752,25,40),(0x68ca18a30ec80736080e1bb6,25,41),(0xcf8f6fe7ad052c812d9098f1a,25,59),(0x21cc6ec1dec4c5811dd5bb6f4,26,29),(0x12fea975937bf3291f5eba3702,26,55),(0x4627c6c918187e588bb3bd2ba,26,56),(0x987172dc6e343df4964e75cfc,26,57),(0x515f04fc1d703d09f66646612,26,59),(0x98d3c14077bb40e703b50924,27,45),(0x60e822727fbb67bb5c6b0cb9e,27,53),(0x4cecb2279c51ba8f2ce9fab50,28,29),(0x1ab4e10336dbd97c102caed7c,29,31),(0x11a1cd725f40975e9ee58f6440,29,53),(0x35c8ba7f3f4a5f1dcec8d4a0,29,57),(0x7b78c68974473b1248c75ecf6,30,59),(0x42e440e658b2e4ad10c767ee8,31,31),(0x13ec140ee4e35f65bd7aca6f38,31,45),(0x49e09b10ffd0b62718f95dcb4,31,46),(0x534423b7cc561a69a495f6cfe,31,53),(0x43a09124de96b63807079b74c,31,54),(0x1b69d5663d0a96f2d0ae4defac,31,56),(0x4d2c38dcb6dd0f27d6c4fb0fa,32,43),(0x14ba3310493757e70fc9843e9c,32,56),(0x9213f52890b7afcc8d5f2022c,32,59),(0x44a77c80f51fe15d946281afe,33,46),(0x8d70682b0986c9809ab2c6206,33,57),(0x3e8f3a88cf12da6007d8de0f2,36,38),(0xbf0f85eca7e1ea82edc7a1d9,38,56),(0x1ae951019b9ee8c3005b5d8,38,57),(0x152be6fc309f7d9b9a3fa5c76,38,59),(0xe84e0cf82a6ce4eeb406051,39,45),(0x632e67595c7019c35f3ead81,39,52),(0x1375fdb0c65cd8068d24e3cd4,39,53),(0x52f44be616911a34e92a0581,40,46),(0x6e22e7294b53e1c67189a300,40,48),(0x183d737f1c82b3b640c9c04c,40,52),(0x242909cc0a9770cb7cdf8a8d3,40,53),(0x1212f2fa23a2bffa41a860,40,54),(0xf8ea1fe2b93b999c36ae8fb0,40,57),(0x661047acf165bec96c8139fc,40,58),(0x3e39a56cb712143d7281c809,41,52),(0x709d20ed1bf07b3dd6930e9,41,57),(0x8ed0fbd9fe65e9c82b3494ce,41,58),(0x14ff2b08a221c96eede8ae467,42,45),(0xb7cf878e6b043c7232b512b1c,44,53),(0x297ea5b30564d462f5a1adf37,48,55),(0x5045406518d14d9718db1f83f,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3450

namespace W113Vega13.C00.N3452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x178bce84b970702fbefe61a8,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013c02]⟩,⟨2,0xb146b0608116ad99a33f99a,0x1210010000111,[.raw 2 0x1df7fd5 12 0x137020004013c012c012b06]⟩,⟨2,0xc4e9f9a311ee406745869500,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b027d3c01963902933702ac3601963402ac2d03a92c1828012778193c0e460d089a19]⟩,⟨2,0x18418d7b3ef168b20d1120866,0x110100001120,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x4c3e257489e2fc0ca6bf65c2,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3d0a3914350a3205310530052d01280a230c191915]⟩,⟨2,0x834a74ce885b644ab2965216,0x110200001110,[.raw 2 0x35fff57 38 0x13d0201af3b01af3401af3201fa2e032a032904280a26461d461b02b6194618028e1708811b]⟩,⟨2,0x1a94e5df96b63eb2b132302,0x110100001121,[.raw 2 0x35dff5d 28 0x13d01390135012e0224020b053d053c0537052c0220061902180a0f]⟩,⟨2,0x24890e77e31b02feb1f4ade6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0136012b06012c02]⟩,⟨2,0x854c45bf5aae1ded2a496db6,0x110100021101,[.raw 2 0x35dff5d 19 0x12e02053d053c0537052c0220061902180a0f]⟩,⟨2,0x724f7a19ec9f7b964a2bb0d6,0x1110010000210,[.raw 2 0x15f7ff7 27 0x137021e3c053b0a392d350534142e1e2b0a240a23041906172317]⟩,⟨2,0x102af7ac7b82ff40313a888,0x1110010000211,[.raw 2 0x15f7ff5 12 0x137020004013c0135012b06]⟩,⟨2,0x4d5354bf87cb01de6485fdc6,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,0x62e799d108f92d0addb6dbd2,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013c0136012c022408]⟩,⟨2,0x3dd77d142e2b3466e5ee90fa,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13c0136012b06012c022404]⟩,⟨2,0x11b720b4e2f4364adb234bce,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13602013c012c012b06]⟩,⟨2,0x23feea35ae46d82a2494d3ac,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x121e96707c737973ee71d78e2,0x120100001110,[.raw 2 0x37dff57 23 0x13d02053b0a3a0f360535053001280a2302200a191913]⟩,⟨2,0x760a361ddac1345f13ab4aac,0x110100200100,[.raw 2 0x35dffdf 17 0x13b02012801270a210a1a181946033c0d]⟩,⟨2,0xd36a215cc17cad0e8bda192,0x211011000011,[.raw 2 0x3d75ff5 21 0x12c02053c143705340a30192b021a021706122311]⟩,⟨2,0x68f1a0632982df4d88dc540a,0x11011000121,[.raw 2 0x3d75fdd 30 0x1350201823d413c28390f3832370f330a2e5f2b02286e243e190c0d7819]⟩,⟨2,0x1d8cd23cc6df7f27c47a7cfc,0x102101111000,[.raw 2 0x37dd57f 10 0x13c012c012b06013602]⟩,⟨2,0x46aaeab447c9ae832a3a8d76,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020304]⟩,⟨2,0x47807c110304a35f44c15cac,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13c020136012c012b06]⟩,⟨2,0x8e155a89a37f31abc10859a,0x1101111200,[.raw 2 0x3f5d57f 12 0x13c0135012b060137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3452.length) := [(0xd102a3cedec6094d5a4a7eb8,13,13),(0x1731842776e6d62942ad855c,13,29),(0x3281be0eb5c99c06bab11748,14,26),(0x11111f1c0d01bc83a2e8733c,15,46),(0x28a680196095475707a4c710c,16,46),(0x36c4fdaa43a860e4b2f9b7f8,17,17),(0x15e382aea894b83efcbdd64c,17,18),(0x1f29797145a7a638da7fe0f2,17,52),(0xecfed83c589bfd5990661958,17,57),(0x878c8c5cbe6c2c4221e1744c,20,32),(0xa326f568300859faa39612f4,20,43),(0x22342ac7bba303b1beee69a0,20,59),(0x113bfd20a74595757a3cc940,22,22),(0x4c323b3d4a50f8f48972318,22,24),(0xa219ae686a5aeb9a36d63b30,22,26),(0x349e70aa4699b985c1996a28,22,31),(0x1d90371793b0bec1bca5c274,22,32),(0x329b766f976706f7a7ac6838,22,46),(0x115cde409a38f7965af9f269c,22,50),(0x358068aed0ce900b1bb5e57e,23,38),(0x110770bb58853a516da8ecd6,23,40),(0xfea7f363aa4b25ee003a1166,23,50),(0x9252f1740328a4f5b3c8220,23,59),(0x2a2530dc31068eed76f8f44,24,38),(0x87a9271dcd197d8460a6b6e,24,39),(0x1003472de5174740d5985148,24,40),(0x2479c6c1421d0fd0004d53c,24,42),(0xecfed83c589bfd5990661958,24,57),(0x1b6fb1a52e0d364c1567a8e78,25,25),(0xb12d216f7aabbb6d18d8c8,25,29),(0xfbe472c4e33e770936d256f4,26,55),(0x1783227cb839c2e9f8da9cb52,26,59),(0x1b5644e10581b3fe006a80f8,28,46),(0x7b3ed8fbc5c23e1fe40889a,29,40),(0xa5ddedd627e5cbda3b0aa3de,29,44),(0x6219244b0a44508420463c2c,29,57),(0x213411dd95a4ca9a22240710,30,53),(0xf4d7e6160b8b952f8104ece0,30,59),(0xc090b99ea32c5e6b860c085e,31,61),(0x6d0a2fe0ea34ab2164c23fbc,32,32),(0x23a2cfd875d94101b2317ce0,32,33),(0x205d512332e83bdf6058a7752,33,46),(0x196956e63c69db11750e4a30,33,57),(0x1a13c293366c4ee98e814632,33,59),(0x34d3c3bc34fb65404bf25658,35,41),(0x1cad65613593d547e084f4c,36,38),(0x229907e95e9e83671c37f504,38,43),(0x15d5d8ceb500a7181eb4458,38,57),(0x89b0b3b72da176ec24f9da98,38,61),(0x17ace23bade3c13232172d09,39,46),(0xbe1b2a6c4d57534c519122,39,50),(0x11ee49de8ec53f41f132f11a,39,52),(0x123aaeece9c6b8fdec68fc68,39,53),(0x260667ce9130269a9107d1b5,39,55),(0x5aab37f1f8a08b56c29847c6,40,46),(0x6891117f42529158e4d8057,40,50),(0x291a79a40560be414ee971d0,40,53),(0xcc185f72dbec58e9d4bef64,40,60),(0x13a38a130e4409d9e7cd7b7c,40,61),(0x346752db26b54e5f7c67afa5,41,43),(0x183d08821c14dc136b277f70,41,53),(0x618a273be8d17ab12dff575,41,55),(0x38ca2eff0e3a5e69f642bb79,41,59),(0x1602e2d2934d421fd1cc6794,42,53),(0x291a2df6851e019281d31844,42,54),(0xef5e1e82a54571fd57a3ab6,42,55),(0x3dd5ca56239762b17e5c38e4,42,58),(0x4aa94990bce8af55b87749e,42,61)]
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
theorem conclusion : AffineWireTree.Solves t3452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3452

namespace W113Vega13.C00.N3453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17ede525ae486a029a7c9a320,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013d02]⟩,⟨2,0x2577ba649cf34e322f23209c,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013c02]⟩,⟨2,0x53badc8c953b241e801b2f5c,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013d0136012b06]⟩,⟨2,0x5aec69c931a3b08df035c4e,0x110100201110,[.raw 2 0x35dff57 8 0x12d022204013d02]⟩,⟨2,0x3fae3c002ee0c70e63f75d3e,0x1200100111100,[.raw 2 0x1fdf55f 21 0x53c143705340a30192b021a021706122311012c02]⟩,⟨2,0xf3e9b2d4e4e69014b0f81a42,0x1001010110201,[.raw 2 0x1f775fd 10 0x13d0136012b06012d02]⟩,⟨2,0xb3fb466e4a873039e3e18aec,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020004013c02]⟩,⟨2,0x626ff8da98d5fd6dfee22e64,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0136012b06012c02]⟩,⟨2,0x101f7baaa18201c3ae827310,0x100100111200,[.raw 2 0x37df57f 17 0x12b02013d013c0136023501330131030d]⟩,⟨2,0x35776e1fba56f21982184208,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b027d3c01963902933702ac3601963402ac2d03a92c1828012778193c0e460d089a19]⟩,⟨2,0x749b9996feb58f02e4707d14,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02053c053b23391938143746350f320531192d02283c24282318194b1b]⟩,⟨2,0x229d60b7d188123b82d969b6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13602013c012c012b06]⟩,⟨2,0x23291e2a787a1c9831d5a42a,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013c0136012c022408]⟩,⟨2,0x80d4009e6e7d7813030ae9e2,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,0x17ef8a7b320b8a6233643cf2,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020304]⟩,⟨2,0x191a30d30eea811794523c8,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013c0136012b06]⟩,⟨2,0x1364a3277419540b49739242,0x110211000011,[.raw 2 0x35f5ff5 12 0x12c022404013c0136012b06]⟩,⟨2,0x1019f6fe3e3137477a00c772,0x101001210011,[.raw 2 0x377ddf5 23 0x53b0a3a0a390535052c0a2b021d08190f110132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3453.length) := [(0x4c5050d822378cbe2f9e2a2a,3,42),(0x52dee55b9e6cf9ddff523136,13,54),(0x13bacd7e2fb3e5b3745fa8042,13,57),(0x1af1f4d182c394190f03a3a8,14,29),(0xb2a88030e7a65d2c339e0b18,14,55),(0x9b3eee911c0fd7836d727506,14,57),(0xdf42c891e6c656c5a037c634,16,35),(0x11dfe303e6cce70fb599c4672,16,46),(0x60cf68af4fc603f2e95b6b78,16,53),(0x3e67adb0f8c57c4853194f7c,17,24),(0x4b7ab6982a8404b62037726c,17,43),(0x5716cc36736de97a6803674,17,45),(0xcc5a7a958434f1b53303af82,17,47),(0x72ddf3dd0afaf956379eae18,17,57),(0x681ecd6103b8f36788002670,17,59),(0x6078600e430267262fd4c97c,18,24),(0x2b77a3c8e80a9a9db81aa1d8,19,24),(0x62e347800df0afecf876cf5e,19,59),(0x236e065aa76b850aa429830c4,20,35),(0x4792b394815339d4ae4104d4,20,46),(0x286460c0c12ab3c910e9f46a8,20,53),(0xf62a0633081d48c93d0be9b4,20,58),(0x1456c1b3509ed55584c341c5c,21,36),(0x31f922bca2f279969a1d7a0a,21,55),(0xa25618b42734a550b4db907c,22,24),(0xf1cb0f507a07e0d408160d9e,22,55),(0xf9bf6194d87e256fe1767c30,23,23),(0x156063b209775bdc59f123ad4,23,50),(0x2a326547400f85418381d650,24,24),(0x19c90d06dbcaa335163108f8,24,28),(0xb602b17d626150c6e00cc24,24,29),(0xe448031144533c9e8aad044,24,42),(0xcb5b3641ebe4c46c6ceb27d0,24,57),(0x30ac39b86bdfbf633cfba030,24,59),(0x25ca3f3278a05d90b846ad9b4,25,25),(0x52203dcd5c15a14eaf9fb5e,25,40),(0x113df3258ff9790f325a5573e,25,56),(0x3383f22ddf2cf616fbccfc18a,26,46),(0x157c2694b9c5d9075cf7b2308,26,55),(0x1a4834bbfbf28ffa6d3d652f4,26,56),(0xca2103283f4ab14dbf137f68,26,57),(0x1ace1751a780c76b135b13ab8,26,59),(0x613a895f5cae78a89f108678,28,55),(0x6aaa907f75faaa9be75aef7c,29,29),(0x5efc63b520f433875cf6455a,29,43),(0x2ad79c5d24eab993e944fb9d8,29,46),(0x63ce772d6b0e7e3f2331b8bc,29,59),(0x68750a8b06a5f034c7454bc34,29,61),(0x67084a717a4ddc1df6999452,30,59),(0x68f48ae3977cdbc483787e96,31,46),(0xd2c46c6a350c616bd7db20b4,31,53),(0xab94454f3e4d2c1abf93ae20,31,54),(0x3da5d06e426b6b32f4180b732,32,45),(0x9b2eeac226d7390ecf338790,32,56),(0x2bed809969ddd9e4d393f990c,33,55),(0x1e63b7db6e8af9355bbfbed18,33,57),(0x36d48af4155a803f8479a1ce,35,41),(0x761b8a8278ba761607a69b44,36,38),(0xcc52e1dc882e6846581ad97,38,47),(0x1d0b552be9cee3be4569aa7f,38,55),(0x1beb6a0b79e7565524ae9455,38,56),(0x7c6b87ea029f651edebbe23,38,57),(0x5852a37aa4197adeabc7912,39,59),(0x57720dcac373cea6467cd23,40,44),(0x6bd7227226f5ac8bad1e4acf,40,46),(0x3c71be2a22f0ff946d71432,40,54),(0xb146167e56b98dde0893e1d,41,46),(0x1fc9d8cbc8f82bfb737992bb,41,54),(0xf739a7abac000b28b4da6bd,41,55),(0x29b60ee6b7ddd15d694daf3c,41,59),(0x2485822641aaa841980952d6,42,55),(0x26670c40a57be456a50a99198,44,44),(0x3a63250b05d70803ab558b987,45,52),(0x4e3dca9ca746fbe4cd95b2c8,52,60)]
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
theorem conclusion : AffineWireTree.Solves t3453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3453

namespace W113Vega13.C00.N3457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x190ef59b4c259daffe6b627a,0x1210010000110,[.raw 2 0x1df7fd7 21 0x13702053c0535052c0a2b021c0219021704120f11]⟩,⟨2,0x2bdde801fcc110a0d3265ee,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x2d9726b46e4f29bac2521d1e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f517975c38333d4d09997a,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0x35a96cc1b575d5c336cef45c,0x110200001110,[.raw 2 0x35fff57 26 0x13c02193a3239192e032a02282819141814170a13141201af15]⟩,⟨2,0xd9fdf6653a1827aaf9cce0a,0x110100001120,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x1d61f71e79c52500e212ef72,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x1d1d1e24e6d582c3ec9b1d4e,0x120100001110,[.raw 2 0x37dff57 25 0x13c020a390a3605350a3001281e23021d06190212020e1e15]⟩,⟨2,0x2a19397afb98252f889b1dc,0x1100100111200,[.raw 2 0x17df57f 21 0xf3705340a30142b0219021806120a031e11013502]⟩,⟨2,0x3534b903f6ccca53204664,0x1000100111120,[.raw 2 0x1fdf55f 19 0xf3c05340a30052b081902180a030f0f012c02]⟩,⟨2,0x16a86f4dec051c0f67b5cac,0x1001211110001,[.raw 2 0x1f755fd 26 0x193a3239192e032a02282819141814170a13141201af15013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3457.length) := [(0xf7decace91865d3b3108852,3,38),(0x9af77c04e568d4785a71dbe,3,40),(0x4d5d28c165d150c8d8c002c,13,13),(0x6c4af53ae2abef46dba1654e,13,55),(0x8ad6c23f7e65eb8584c7668,14,18),(0x32bde18af74f50477322af34,14,23),(0x69e8985e097529649e6cf54,14,31),(0xa510113789c821527d3b0ce,14,47),(0x173541ea909d034cc038a44e,14,52),(0x11cb76a6d8a59b544bf9d4be,16,43),(0xd3e0a924f120658f8afd160,18,18),(0x39fe898c4a2ad87d01142548,20,35),(0x2db7bff564da6098fc9a2480,20,43),(0x1dfe1e302e07c055986194c,21,25),(0x1a874ec63162b6a8562849d4,21,58),(0x228155584384f8deb059a14a,22,46),(0x1d0be85890dcda00f397bfa8,22,53),(0x1379f544ed52aa0b84bd9d18,23,35),(0x1deed6102a65a0b770fbdfe,23,38),(0x236ff52c7ac8163af4db38e,23,40),(0x259f3c50d380964ae2dbfb82,23,50),(0x575dd3a81ca585eb56b97d6,24,40),(0x207614d80c3e626bfcb3b40,24,42),(0x20b0cca2bf5738eb77d9d8,25,25),(0x2424901f693f3b409e2f0c64,25,32),(0x26592bb025a5271e35d0980,25,38),(0x203923487624b783f7de61c,25,41),(0x1022430e019c70c9f171b324,25,50),(0x16cce55df6b52b6ff874b498,25,55),(0x3072e328b48bcb354d19040,26,26),(0x108c31434856987fdc358988,26,29),(0x5b329a6ea3aef778300d152c,26,35),(0x10c0a36d8dc15d2d30f28258,26,43),(0x3b40f32d46296efaea4848f0,26,54),(0x16229ddff2f659c5e21abc64,26,55),(0x2adb1eb1d62ae3733ba150e0,27,54),(0x10746773e655e49deaa4cff0,28,28),(0x118e2598f7a94ae599dde3c,28,53),(0xb09720e9c321657326f6bcc,29,29),(0x5540bfdd74068c8f56f87832,29,44),(0x1e076b8d7f061efd06570894,30,32),(0x1f05273b810621201b081c30,30,35),(0x54e967e332dc00d757e09da,30,57),(0x45545f1d11d29e43b038daa6,31,46),(0x2582cff1c92fde4694959ee6,31,54),(0x12267b563d8d511f4c30c1c2,31,55),(0x919b955d2a42299c6d036e6,31,60),(0xee37099092bb46a4ae9cae8,32,32),(0x28b70b6b243fe145a2b94d48,32,43),(0x17ba1d1e0c4cce2748f90648,32,58),(0x403cd571826360c8684d5fe0,33,35),(0x1538106f936fc2bbb84ca48a,33,46),(0x1e8bd12720a0ee325a20f024,33,55),(0x3bf8f0cb1f2ff2d256507ca,33,60),(0xda35127aed72a5b23727678,35,41),(0x233b7fbdd35818a84e2ba3,38,44),(0x20cde9907a9e0919d3c69f4,38,47),(0x4384ba4b3cf7911a0ac46aa,38,52),(0x8e558f0a2fa93216dde123b,38,60),(0x555d22d349888d8d12e18eb,39,43),(0x4d434046670cdb2ff989f64,39,46),(0x20e6a179789d6b35438109e,39,52),(0xc357dd9f15472ba2134e5b8,39,53),(0xbcd778f7199afc222410e0e,39,55),(0x20e10c7c5bf7d2e8a64439,40,40),(0x464a147996dbfe34ca8a712,40,46),(0x64dec45bb7fc8f6f58bacd8,40,53),(0x6aeba8aefa26feb2d404b82,40,57),(0x47652200ad7ee4c15e30ae3,41,43),(0x5da78582daa119715aa807a,41,46),(0x1ed8da29811c328d2fd5395,41,54),(0x1326bf244bdd27b4ef4f2b5,41,55),(0x36b1d10f74d2397929f0dac,41,57),(0x60535508537fcbc0c8a08af,41,60),(0x17b3aa3b3496d6dde5d5361,42,47),(0x1d0b3f9935179d753b36498,42,48),(0xf155e1936faa67fd1a6341,42,52),(0x7f2b5f9b184feec5d8191f,42,54),(0x268df07a79d4a9dafe44d9f,42,60),(0x80f8ff63c512272448378fd2,43,48),(0x15909369ed64874f750df6c4,48,58)]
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
theorem conclusion : AffineWireTree.Solves t3457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3457

namespace W113Vega13.C00.N3458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x170c6c71743a638379270,0x110102000110,[.raw 2 0x35dffd7 8 0x13b02013c020304]⟩,⟨2,0x3dad40272f810cd995c0,0x110101000210,[.raw 2 0x35ddff7 10 0x13b02013c012f012e06]⟩,⟨2,0x15f4fa609b5bf6d1fbaf2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0xfa34a17ad05255a7e8a,0x110101010201,[.raw 2 0x35dddfd 10 0x13c013b012e06012f02]⟩,⟨2,0xbe39ab9334c1e213ad0c,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0x108eea4ec2c16c18e36de,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013c013b012e06]⟩,⟨2,0x1b68767ea715c0de9c1e,0x1001010111201,[.raw 2 0x1f7757d 10 0x13c012f012e06013b02]⟩,⟨2,0xb7eaad2c90a9895be3fe,0x110100201110,[.raw 2 0x35dff57 8 0x12d022204013c02]⟩,⟨2,0x1ffa83584cb1cd6b08ba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x10f1889fb8965487e190,0x211011000011,[.raw 2 0x3d75ff5 21 0x12c020f3705340a30142b0219021806120a031e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3458.length) := [(0x2bc7c7f33db23b1b1ce7c,3,13),(0x6e44aafd8ba40d6e957c,3,14),(0x2c371d95f84c59df92588,3,32),(0x5218e25fdee411084b4cc,3,33),(0xd07d8b42ca9e87494c1c,3,40),(0x529c285d609e8fb13c30,13,29),(0xdd13fc27a30707c4eade,13,44),(0x303846b8787ec0b7c8cc,14,29),(0x5cc49e658899ccb71290,14,34),(0x4969ca7abed4a5c25cc6c,14,36),(0x7ca593bed2cac07a4ac2,14,44),(0x1379a538b17419d39c270,14,55),(0x83ed353f83abcff29542,14,56),(0x75c9594f821d29b8f154,14,58),(0x8ce9e8592ed62b97dd2e,16,55),(0x1871ad1718c6f780c8bd6,17,55),(0x9f60173dbfb06924b804,18,23),(0x73ae570192407191d1fc,18,24),(0x203acf129aef5e909cc8,18,25),(0x108bb46b8d5d5a53c33a8,18,52),(0x34805187fe1b7bffedae4,18,54),(0x87adc10437093767cee8,19,55),(0x510dc3654b58b94ec8fe,20,43),(0x189d6dfa0fcc9a942948,23,40),(0x1a188084b25833d76b20e,24,44),(0xf80ff4cf1eac77ff9fa6,24,47),(0x4560ee7519b63ead6598,24,59),(0x66fe244b260e36246554,25,25),(0x1390b36fc5c3d3d24da,25,40),(0xb5d2bf27ea87bb6abd3a,25,43),(0x48252ef53cd2834567f0,26,29),(0x2d56b9aa0d72ff2510b12,26,55),(0x4aee01a554ae1395671c,28,55),(0x112bd0f4ca60838f698ee,29,44),(0x18adeded1e733574a0136,29,46),(0x1377a1edc12945a34fe82,29,53),(0x89446dbde285aad27c90,30,55),(0x3dc824f32d52e81afa6cc,32,35),(0xa377320ed04b259ba42f8,32,36),(0x18947dcc504eda5cba078,32,45),(0xc6eee5f5df8307f40adc,32,55),(0x4858530563ff91b61f488,33,35),(0x3b5c02b30c0cf69e5b374,33,55),(0xc1ae2ff7526b5a492c800,34,46),(0x4b65846bda96f928f628c,34,54),(0x3a243a5aaeca567bb908,35,40),(0x256ca3386c5cdf28d5ca,36,38),(0x8e371bf5e80963800c4,36,40),(0x12b8be38fa6eff5da3b262,36,46),(0x533fc5cf07d32aca2bed8,36,57),(0xd47ccec7f99d79dba3488,36,60),(0x20cbc7b2bc1ad469ad67,38,43),(0x1e6198abc1bdc79fcecb,38,44),(0x4a59ecf60f20e2786a86,39,43),(0x12ea596fe03f381ba7fd,39,44),(0xe264fe215afc48d870f,39,50),(0x2bc533f39c569e49684,39,59),(0x12f0e68e1d10386aad,40,40),(0x1bc7871551f027845b77,40,44),(0x1a7d9d7a04e52562ce71,40,47),(0x425e047e01b9e1e61ec2,40,58),(0x200ea2374a3252d3014d,41,43),(0x29314a0c0bc1036dae93,42,47),(0x92e9674f258bb2ab4f5,42,55),(0x3ce940a2016e73f9d4f77,43,56),(0x2ac39f712632fafc7dcb3,44,44),(0x440940b7fd6752c5606f4,44,54),(0x167c5d21fd4f69c5e60cc,45,46),(0xe1197a26887ce461ef29,45,53),(0x58efa1f4850ae36dc1a1,45,57),(0xd015ab21a44f77def4b8,46,51),(0x4033ccfb6ecd768cd306,46,52),(0x22a11b6a05ac88cfe4897,46,58),(0xa1ef7c26e1cdaa5ce688,47,50),(0x848ec9bba4a4e9ff76b2b,47,54),(0x8ed66c91d261f93d24da,50,50),(0x840bf4b0f25155a0534c,52,52),(0x3cb2e916d7d803f4fb53,53,56),(0x49434d902028f8c0ec0ce,53,58),(0x453a4dbb351df72e7b3c1,54,58),(0x55c7a4cbbd19c9cacf8d9,56,60),(0x2bdc78d15c07e0f55e4ed,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3458

namespace W113Vega13.C00.N3459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4a0311e46fa2adc5c4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x5a2d09993bc2f054c8,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d021e3b0f3a053814370a2f0a2b1422081d021a101904133c17]⟩,⟨2,0x11ee8ffd099b5301f4,0x110121000110,[.raw 2 0x35ddfd7 36 0x413a01cd39018c374634372d01be2c01c82b0b277824201f041e201d361903e01b013b02]⟩,⟨2,0x5142090be2cb44d24,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x244891b69c471a2c,0x1200100111100,[.raw 2 0x1fdf55f 21 0xf3705340a30142b0219021806120a031e11012c02]⟩,⟨2,0x878152b2771ee1a90,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3b0f390f3705340a300f2f142b1e240219021806170a032d19012c02]⟩,⟨2,0xb537038163cb8fa14,0x1001020111001,[.raw 2 0x1f7f57d 36 0x13b02413a01cd39018c374634372d01be2c01c82b0b277824201f041e201d361903e01b]⟩,⟨2,0x20442c9d1ebee71a7c,0x1001010121001,[.raw 2 0x1f7777d 23 0x13b02053905370531052d052b0220041d021a02190f13]⟩,⟨2,0x10563dc802e71b3ba0,0x110101020110,[.raw 2 0x35ddfd7 23 0x53905370531052d052b0220041d021a02190f13013b02]⟩,⟨2,0x2df22de5de64fd6ca,0x211011000011,[.raw 2 0x3d75ff5 21 0x12c020f3705340a30142b0219021806120a031e11]⟩,⟨2,0xb4191854546e74f42,0x111021000011,[.raw 2 0x357dff5 29 0x12c020f3b0f390f3705340a300f2f142b1e240219021806170a032d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3459.length) := [(0x1ce0aadf0461a05434,14,29),(0x7ff7448ba372ad7f98,14,34),(0x22db495b441d7da790,14,36),(0xa8a87d252621dadbe,14,55),(0x3272e415a97408034c,15,44),(0x1a2d8bf0c0f7eda8ec,16,45),(0x1bbbbffc0b63c18168,17,29),(0x5e33ff8732983446d8,17,34),(0x5e77207938c60be64,17,43),(0x262da6a6c15f6d7d30,17,47),(0x17871ab18e987a0080,18,23),(0x1c2317296e0e8b91c8,18,24),(0x102d573604883e2388,18,25),(0x8ebe52ead9d08578c,18,29),(0x3d908a2daf10cd9f70,18,54),(0x40f68e5851e9a37934,18,55),(0x234b36c7229ec1c1cc,18,56),(0x3522bee797f9e5bd54,18,58),(0x25f61b673a80cd0fc4,18,59),(0x3b00986fb63ea25c1e,19,55),(0x6fcdad52775f79f68,21,29),(0x2ef3ccfe9b2c095adc,22,43),(0x194fe36848245b2428,22,44),(0x1b5e75947c2c030472,22,55),(0x502be7b3e65fe340,23,40),(0x75d0afef8c5968bcc8,23,50),(0x221586d1133ccb118,24,24),(0x37f2069551a7bfe960,24,52),(0xb474f46c695c0b75c,25,25),(0x38faccd037bfcc77ac,25,29),(0x2524dc69ecf027a5f5c,25,35),(0x27ce011277cb9e9fa,25,40),(0x1f583010c21a6c3678,25,56),(0x1030cd9b760f75150e6,26,55),(0x522c3f4520b27304bc,28,45),(0x14116d98ac66fa1430,29,29),(0x16b9fabcadbf292c90,29,32),(0x5c608b72d4b71a570,29,33),(0xccb174d86408e646b8,29,35),(0x1b11321323f73ace88,29,46),(0xb8219e5977b8a987f4,29,52),(0xaba7b1e4b0070c2cb2,29,53),(0x811f42de0d463b3c0,31,44),(0x6a5cfc42a53a1ad0c0,31,45),(0xeb43e941e495f358c0,32,34),(0xe5efa1f2298ad1a10,32,35),(0x2dfb9a276ac216cf2f0,32,36),(0x39946a0abd0b2a7988,32,43),(0x5d01a69805930dd898,32,45),(0xbe27d007bbcea53b04,32,55),(0x6e625bd04c92635fd4,32,56),(0x44d120b553b259af5a,33,55),(0x2299d97f70585734dc,33,56),(0x187c5daba1cc9dbcd8c,34,46),(0x26b086487b0aecf2784,34,53),(0xa50754691255acc250,35,43),(0x12a821bc20cff0106f2,35,55),(0x8d90b0a984ddeb980,36,40),(0xdcef7431def33161,38,44),(0x1b753dd903b6d1414,39,52),(0x169bb8336b64c0047c,40,44),(0x7c6d9ac02d143e720,40,45),(0x9f85beebfbdcd9258,40,52),(0x22aa8895b40aed19a,42,44),(0x9b2114dc36f16510a,42,47),(0xcb7d02f2b9a743a36,42,55),(0x163029b08de4821b7a,43,47),(0x2b23956c70ca8532fd,43,55),(0xfdcc2bf7cc08db6772,43,56),(0x3df9636befdb837175,44,48),(0x83595f340ad143b2f4,44,50),(0x90c936229bfff8a518,45,45),(0x630550ce646d60ea60,45,51),(0x1663267c59ac84d097a,46,59),(0x17dbc5e4c1b2f72d00,47,50),(0xeb40ce9d16ab9ded6,47,54),(0xa082578c6bdb8fb5bc,52,52),(0x665e466c748c18a0e7,52,55),(0x24704349084eccccd0,53,56),(0x21674b432f31549387a,54,58),(0x101cbd2692feaca8b4e,54,59)]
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
theorem conclusion : AffineWireTree.Solves t3459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3459

namespace W113Vega13.C00.N3461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x480179b0357d19b9560e2e704,0x1210010000110,[.raw 2 0x1df7fd7 21 0x13702053b0535052c0a2b021c0219021704120f11]⟩,⟨2,0x48d42b71c9885fa565c584cd8,0x110100001120,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x5e274771907207470f1e06d1c,0x110200001110,[.raw 2 0x35fff57 36 0x13b0201c8394b344b3201c82e4b2b132a022909283c1d01fa196e1801be17321208811b]⟩,⟨2,0x73cc82931efa69b01a6fd6f66,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b024b3b4b3a32370196364b3419331931322d01af2c092801273c190a0d02de1b]⟩,⟨2,0xa34f0388c57e0d5bc591cd28,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x58acbf7372c361e8e6e0c6aa4,0x110100021101,[.raw 2 0x35dff5d 30 0x12e0201963b323a323919381937192c192b022703260196190a1801e117]⟩,⟨2,0x184861f68c01ba9c15a7367f4,0x11012000111,[.raw 2 0x3d77fd5 8 0x13502013a022404]⟩,⟨2,0x1fd2146eaf87c6729429f76b4,0x2011010000111,[.raw 2 0x3d77fd5 8 0x13602013a022404]⟩,⟨2,0x23c8fc0c20ee894ca68dfe8e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x7bd24962958156fd08f75b2c4,0x120100001110,[.raw 2 0x37dff57 25 0x13b02053a0a390a360530052e01281423021d061904151e15]⟩,⟨2,0x34a7e7902ae546852cb7ff14,0x1100100111200,[.raw 2 0x17df57f 23 0x53a0f3705340a30142b0a24021a021806122313013502]⟩,⟨2,0x22887d774e9a43445f536f514,0x1011010000121,[.raw 2 0x1d77fdd 21 0x136020f3b053a052c052b0a240220061902170a11]⟩,⟨2,0x2ea5f97f9188b78dfb2c6d4a,0x1100102111000,[.raw 2 0x17df57f 8 0x13a022404013502]⟩,⟨2,0x12a7c4d89ac9cd75c0d8b1c4,0x1001211110001,[.raw 2 0x1f755fd 36 0x1c8394b344b3201c82e4b2b132a022909283c1d01fa196e1801be17321208811b013b02]⟩,⟨2,0x1e7a90fef5b8e5fd4b4c388e0,0x1000100111120,[.raw 2 0x1fdf55f 19 0xf3b05340a30052b081902180a030f0f012c02]⟩,⟨2,0xa72014242d0d63c023b97b1c,0x111011000021,[.raw 2 0x3575ffd 19 0x12c020f3b05340a30052b081902180a030f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3461.length) := [(0x16f631c55fa590af3db09097a0,13,55),(0x144d22254a390803195a1345c,14,31),(0x81c5cb510aaf1694a149f4ffc,16,46),(0x326a39331b366e0e663b96abe,16,50),(0x18760f9f110287c0f23ea752,16,57),(0x1415edd5f8baa38140a30b2bc,17,44),(0x2655ea55b1ff2880c37bcbf2,17,55),(0xb8b70ede8fe00460ab9fd267c,18,58),(0x31898b53c48462f193f4c1826,19,43),(0x3c1910b47e89464348e8723c6,19,58),(0x1c30e19800964418394adf9fc,20,35),(0x1343647c92c8773c67322dfea8,20,43),(0x40c407dab7299ad9e479b65e,21,43),(0x51d8bb07441b3fca6ec15629e,21,50),(0x2e34e7743efa47053e843c94,22,22),(0x49d57d527dff87b7a25e67820,22,32),(0x7232165c422cd63e9e068aacc,22,46),(0xb58ec5e153ff3c9b49844abc,22,50),(0x4a19cc0e0427b21fd1dd397c0,22,53),(0x16c3e9fe4e6d1c8279511956a,23,38),(0xba65986efdd54372585e828c,23,40),(0x4a29073adcb54ed610ae08ee,23,42),(0x2405c5eb451f58ccd64feb9bc,23,44),(0x7c3229d96e2c546af3de6f24c,23,55),(0x4c23e9938edd75a4efde57692,23,58),(0x3057f8723c64313d7f2daf9c,24,40),(0x17f00a63d660b953c2e589014,25,32),(0x9e7d407618e44bbc2fb1ec6a,25,41),(0x3bb454911b9c2ec7e2d60e816,25,58),(0x128bf0bae15a8799a0d8a763c,26,29),(0x13065e9b79a82601fbbcc35360,26,35),(0x370ed5be12c0290bf7df38c3a,26,50),(0x9418fd0427b2fcbe9757c74ce,26,55),(0xabba1f876812789a78ef8644,26,56),(0x2c694b222300479b2d45f0ad4,28,28),(0x1d6eae7da197cfad2b6c992a4,29,29),(0xc15004ea7c62634419b47710,29,31),(0x681f125d4d81d9d054a4a7cc4,29,44),(0x86ac93d2816d2aa0245bf7ef4,31,32),(0x16638cda043dbeb78bee26ade6,31,54),(0x58bc69f47c2b48b9e92346d50,31,58),(0x4f7dd1836db46969579cce760,32,32),(0x3fc749edfd3b93d70a17bc8,32,33),(0x105e1095cc238cb900b3633af0,32,43),(0x2bda568e15492d6f080a04dc4,33,35),(0x28a545ca319afc2d414593b98,33,43),(0x57eb0237e0cb342d0e227ff48,33,46),(0x80109a49e473c62e1c7d58eb6,33,55),(0x5e44d0417e81b8c18f0ff233c,33,59),(0x314b9edf37093cb1c8f2d0e32,35,41),(0x4a0786090d8ad8aaef181c1c,38,43),(0x584172ef311f3c246984f736,38,44),(0xad780aaf53e48d23a02e6daa,38,47),(0xb1167749648de142a6dc790f,38,52),(0x32679cb9466e5aac1960be8a,38,55),(0x322d906ca18671fab7951644d,38,59),(0xaee1c4ebb6cc9b4ddc20f80c,39,43),(0x26f15ed7bc4c09308885d2ed,39,52),(0xf741045817704f311c76b763,39,53),(0xf2df6e9aba580f43bbc672e2,39,54),(0x1cd96f144bcf7902b871c8075,39,55),(0x2bded7d2c58f17ca87351c86,39,58),(0x18dea7cd2d52d3f23c96c03e3,40,46),(0xeb86e58c594f809a14115514,40,53),(0x101babe789320293a15c2d556,40,54),(0x136b4d9367db954108b89d5d7,40,57),(0x17729c82f55cb49352b51cb6,40,58),(0x14e3cf178d333b09a6755c427,40,59),(0xd99d075a8cd241a9cef98cc3,41,43),(0x10eb61eb92a003e16cd2fdba6,41,46),(0x6be67c91325015c30b75abae,41,57),(0x5fdb161e25dcf2661a9991ef,42,52),(0x5e66301d44a97cfdcd262e8b,42,57),(0x1449da168db13f13ed02890b0,42,59),(0x52682928e76c2d7e017600fe5,43,48),(0x58a706f6b3cb4bc2a25f802dc,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3461

namespace W113Vega13.C00.N3462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xc988a7139ba008,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013b02]⟩,⟨2,0x31218b75fb2a18,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013b0136012b06]⟩,⟨2,0x311a5bbf4490c6,0x1200100111100,[.raw 2 0x1fdf55f 23 0x53a0f3705340a30142b0a24021a021806122313012c02]⟩,⟨2,0x42168db70a190,0x1001010110201,[.raw 2 0x1f775fd 10 0x13b0136012b06012d02]⟩,⟨2,0x51e0237d4c3df0,0x2011010000111,[.raw 2 0x3d77fd5 8 0x13602013a022404]⟩,⟨2,0x223371b3ece910,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0xd96877312e0ca,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13002012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3462.length) := [(0x5bf8c50e39cd80,3,18),(0x52f0bcf35085e0,3,22),(0x375ab01c3d5f0,3,39),(0x7973392c198bc70,3,46),(0x404804af4fcafe0,3,50),(0x2c7ec4ab6591980,3,54),(0x1a170e538ada08,13,43),(0x55355b7cc6cd40,13,55),(0x1ba06b36bbb8c40,14,36),(0xc2f51996551992,14,44),(0x286fecd39b3720,14,55),(0x2a2dc543851460,14,56),(0x1279b38edc96ed8,16,43),(0x26f90a3d9da1e0,18,18),(0x555a4c38e4140,18,24),(0x1d89f8f4b3f3a0,18,43),(0x364d25e1ca5f50,18,47),(0x46ecdb52a7a538,19,55),(0xb058f726b1e5a0,21,34),(0x110683de6645378,21,55),(0x2ce3dfdb394b50,22,34),(0xddaa5bd9a81ca,22,44),(0x475fba98addc8,22,45),(0x7ebc992d781c28,23,44),(0x1e25b7a0a30e8,24,40),(0x41494e25890afa,24,44),(0x8cc909de569fb0,25,29),(0x7168fd87ffb720,25,34),(0x3fceaa173540c40,25,35),(0x4d3a61195fa350,25,50),(0xe2968dcd31568,25,55),(0x40f19d10280606,26,44),(0xfe9938fe64b3e0,26,55),(0xb1faea41b3d30,29,29),(0x8eb885834a8d50,29,35),(0x424054cf3df170,29,43),(0x15f11c12813be0,29,50),(0x831eb36f1dd20,29,52),(0x5d61b5dbacd000,29,55),(0xfe590739873f0,29,58),(0x1433e61f166e920,29,59),(0xadd9421f26960,32,34),(0x15275f0cf04f1d0,32,36),(0x339ebe14c617f0,32,45),(0x7f17c0059330d0,32,55),(0x1f09cc41a99850,32,56),(0x60661eefb70d48,33,43),(0xa7db40ea845108,33,55),(0x9d3455381c59d0,34,35),(0x67f7710b8efe258,34,46),(0x48dfcf17aebc0d0,34,53),(0xc6dc714aef6500,35,35),(0x3c8a0edd90a5eb8,35,45),(0xf93da10c958f00,35,55),(0x1b1986a08e89690,35,56),(0x2cc4c1a2246efb8,36,46),(0x66f782ddb948d00,36,50),(0x199ec0b0ed1e2c8,36,53),(0x6741d2f9aab7690,36,58),(0xbb3c93159c892c8,36,59),(0x9945d8c991728,38,43),(0x3487c453dd60f,38,44),(0x8277782fe05c0,39,43),(0x451fc184d212c,40,43),(0x213ff1f53c9100,40,44),(0x325419c02843c,40,56),(0x3f4a2792b52fc,41,43),(0x1ed1526855e510,43,58),(0xb847a3c226d278,44,46),(0x1394567191a5a40,44,53),(0x39220112629b07,44,54),(0xb5ad8b6d504cc0,44,57),(0x28f3096334084a0,45,45),(0x322400d99cecac8,45,46),(0x32afaca93e9b098,45,53),(0x2089f15a6c6b1b8,46,56),(0x275e6b38a050c34,47,50),(0xa035d474f29d0,47,54),(0x3322e2613c031bc,47,58),(0xdff2550c4c44e0,50,56),(0x4dd4ab4a05b8c0,52,56),(0x118e72b75830418,53,56),(0x5add74d0eee440,55,55),(0x23636a44478cb50,56,59),(0xf82e25993e7c28,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3462

namespace W113Vega13.C00.N3466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1287c76953881fc1341c8b24,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbab5c8b2a1e84fdb19c5e08,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b021938143714360a350a3214310a2c012801272823061d0e1904154b1b]⟩,⟨2,0x121f7aa32a90c328a352b4a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa8eb1f39df1ac5783c45bee,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x2aea0d8cf124748ae16e37a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2a7be122902289ec111dd6a,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩,⟨2,0x15d471020771a2f62381c850,0x110100001120,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0xd4b296b9359d01d8f51e97c,0x110200001110,[.raw 2 0x35fff57 33 0x13a024b3701af3401af32642e012a0e282820281d461b01dc196e183217058a19]⟩,⟨2,0x11931f3259c818125ada380,0x1011011200011,[.raw 2 0x1d75ff5 31 0x1938143714360a350a3214310a2c012801272823061d0e1904154b1b012b02]⟩,⟨2,0x2f2cc963780dba29f4a72a6,0x1001211110001,[.raw 2 0x1f755fd 33 0x4b3701af3401af32642e012a0e282820281d461b01dc196e183217058a19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3466.length) := [(0x6c6d44effc6b4f7cd7e4d26,6,40),(0xbcb8ee228cf55caf42a4798,13,13),(0xb8c0e64329dbd88ced2e47c,13,25),(0x15fa9b731aa4b8b9de714efc,13,44),(0xfcef40840365ad8f3ed7d30,14,23),(0x20060a74417de1e8322e378,14,31),(0x4887e3f5e1702b1c12d3f54,14,47),(0x1448b77447063084a983a9bc,14,52),(0x6d7d3f74d47c5e69ce49d14,15,43),(0x715f12be8e6931be88a6d3a,15,56),(0x50f13f633750bd698e84630,15,58),(0x14d571fc0caef0e986c17dba,16,43),(0x12a019081d2c5fb8d835e004,16,58),(0xb869076084acafddf11952a,17,43),(0x13b7657f534e4166698fa40,17,47),(0xc68ebade0c50ac3d6ed06e4,17,52),(0x12182f4ce63efbdefc4b2d8,18,24),(0x35471af316e0b13cda8984c,18,46),(0xc72f8112b2256e020eff2ae,18,51),(0x169166c5e3fc868af9f52c,19,24),(0x3efb3b676c23abf9bd89d44,21,50),(0xe60440352a12d357402e3e4,22,53),(0xb21d2cb6b4ab58fdb25bd44,22,54),(0x2c960df21aaf8e71d7ae128,23,32),(0xb8e77f72d7b1524e92ff00,23,40),(0x22281438fb44bfc20eeab16,23,50),(0x188a1c98ff54e9916cae7a70,24,35),(0x3623f4081051aac0a70572,24,39),(0x3382a938972c5428bcfcf38,24,40),(0xd6c98ab6d97a55229d4d7c,24,42),(0x37748703d0ee4ca593b2d74,24,44),(0xd99f5f636f96bbdafe474dc,25,29),(0x24b82bc4831f495c3fdf260,25,32),(0x7248ee2e42c766d85478c984,25,35),(0x392e44e22de72f578ab2a106,25,50),(0x11d68058a2d6843ba1b83e9a,26,43),(0x156aa63c728d4125f1094c5e,26,54),(0x9469d84c34099943c420a9c,26,58),(0xce4dc9e57a9957f7fcf277a,27,58),(0x255b55b3ae2353d6059321c,29,56),(0x3127b30ebc9a91bdc2232e8,30,32),(0x12949752d209dae1416658a4,30,35),(0x4ebad1104f3da998b5a8510,30,50),(0x1d56415d0881fc6359eb140,31,32),(0x2e17633abeaebc30e76f82,31,40),(0x86e9928358373c5a833f2f2,31,46),(0x27aa9479ff0c6b3d7944495a,31,54),(0x13751283e6537b6ed4da36dc,31,58),(0xca10c6e7e2b4d04f50dcff0,32,32),(0x20228fde496836f75dcc9244,32,36),(0xde777c777f3cd0e1029998e,32,56),(0x1b4a8ed47cb9eeb4854b38b8,33,35),(0xd78c1bedf2a9681b16cfd2,33,56),(0x27271d4baf7082475f7cf4fc,33,58),(0x1492c1941dbe53395e4786,35,41),(0x243808bb294b15dff6da964,36,40),(0x19d6799707ef30d865301ae,38,44),(0x179cead3940cfa1c821b8d0,38,47),(0x14d977f707efc1f79a4c77c,38,52),(0x419beb3228ba7910c726b4,38,56),(0x3f49d0eef437f8149bdd3de,38,58),(0x664fa0ca048396e701e38a,39,43),(0x163215651c5d2209be4fd55,39,46),(0x1091b2bdb0112162b3aad83,39,53),(0x5bf785965f530a1683826c0,40,46),(0x20a192322dd606b314e2812,40,53),(0x3dac9fef531b6956d784e2,40,57),(0xfa32d984dbb07b9a4d430a,41,43),(0x2c1cfb076bfcfe94d14f989,41,46),(0x1e551b96823c5471f70348e,41,58),(0x10f4bb5e28f8a9806f2ae7a,42,46),(0xbcf299bbbb8123ba5a3e33,42,48),(0x386ba732fc873a2489961b,42,50),(0x1d1432e7fd43d691dc626b1,42,53),(0xb16121ab311c7831bcd7b2,42,54),(0xf6d36aae42013d883a558d,42,58),(0x1c4f9905c3a33ad75a6c5808,46,56),(0x10b3912a0365c4d9e8556878,48,56),(0x423493d4034b3c027022877,50,50),(0x2ce5cb96c349843fa7855c9,50,56),(0x2808d636a77e022e6cd8a3b,53,53),(0x1cb1486b4fad9b1fa864e664,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3466

namespace W113Vega13.C00.N3468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4d55f1ecb808cb09670,0x110010000112,[.raw 2 0x35f7fd7 8 0x13b020137020c04]⟩,⟨2,0xc662c49286b1cf82f6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13b020c04013702]⟩,⟨2,0x117e81f66b81f85ef54,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x17c590e27d2bd5470d6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19723e3ef4221393836,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x2d1dade299c3817f0ca,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x2e10d8bd09a8a134388,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013a02]⟩,⟨2,0x59f2072e55783aacba,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013a0136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3468.length) := [(0x1c884ce35e8a7e4d020,13,29),(0x1e9cb91304132e7450a,13,52),(0x4620d36e6ac1b19170e,14,47),(0x883b3e74dad79718a4,17,56),(0x5d647996b7081b9c48,18,29),(0x26757de2b16b9752ce6,18,49),(0x4cf4aa58ef42cb7e512,18,56),(0x3ca77ca5f978b224fba,20,59),(0x665528c32eef353eb66,21,57),(0xf77229fc77ed45277a,21,59),(0x3d732790f6a188d8cbe,22,59),(0x9cdcc16c88b2257c4c,23,29),(0x11d6b14e2fea37b6754,23,50),(0x5bcfdf91c8d3ebcd224,23,56),(0x5e8c36431819253decc,23,57),(0x2c5ee917dc3f74492e8,24,24),(0x9dcbd839f5c4ea8c48,24,46),(0x3647035da911bc79dd8,24,54),(0x1cf1b9749c1abd6fba2,24,55),(0x59a79ecca01f9cedf30,24,56),(0x110c49556b598267f18,25,25),(0x350855d3c0bc5d25db4,25,29),(0x73b1141400c73e824bc,25,35),(0x4638af59f9b79400f1e,25,47),(0xd3ba8ce2d7c83dfc13a,25,50),(0x214ea3284ed3969e496,25,56),(0x109b59d5a96ef5ecc6e,25,57),(0x4c3959428149b3ba9f4,26,29),(0x738922ce7754f110aa8,26,47),(0xb5d9f5fe30883951a6,26,56),(0xf1cbb06c5e46cbbcc0,26,57),(0x27448ec1f3a950e6236,26,59),(0x299e441058a0cc24b0,29,29),(0x65ffc2ecaf6742927c,29,33),(0x22dbe37404452e78aa,29,40),(0x3cd762f99f23f773b74,29,46),(0x320f36c9b4929774ffc,29,55),(0x101572cff42ed11c0,31,45),(0x3e59ccf63aa1448bf8,31,50),(0x36d9771848e0c4ded90,31,54),(0x77389c52f9a1ec1f7da,32,43),(0xa419e1375411fc64fd0,32,47),(0x7335b496337f67c4122,32,50),(0xdc947000ac3acf05c6,32,56),(0xca4722ae30dff05445a,32,57),(0xc0bfeba3c67293490c,32,59),(0x3a07ac2f33e063bb8e8,33,47),(0x2a55db7d17206e0a43c,33,56),(0x44a9afa865abf22ef14,33,57),(0x66e797879f2bead0912,33,59),(0x6a38bbf2ba6d5392938,35,43),(0x1145728de104afd330e,36,38),(0x58af45bae1cdd49fda,36,40),(0x50b5e5139eb4a2fee1c,36,48),(0x59969f3a019c0cb66c,38,57),(0x813719979a59bedd8f,39,45),(0x2aff3f7a8b1b94cf39,39,46),(0x2765c305ad0364b9d5,39,48),(0x192174574f0e714d13d,39,54),(0x6f228da55169615344,39,55),(0xd1e7bad6c21ef180,40,45),(0x3e39e3b70870613a48,40,48),(0x14b5ea57347c1c1ea4,40,52),(0xd632b3f6b5553dc038,40,54),(0xdabb362484b16fa3ac,40,55),(0x80112dd9c414ad0e500,43,48),(0x18fc16901d5c35b8e290,43,49),(0x1aa4d5a5aca5f9d553a,44,45),(0x82f48d7397c9694d40c,44,53),(0x41cafe5bad01bceedaa,44,55),(0xc66847d9a7a38a47ba,47,53),(0xb63d4c209a456030dc7,48,56),(0x26e5aa98c6b2e81a92dd,48,59),(0x7416bf71ea2d037a3ec,49,49),(0xb0fb3fa4130859fc3f,49,52),(0xfbd42693826a6d79fb,50,50),(0x11dd2601cf98fa28ef87,50,53),(0xb3f7c57c01b39b47610,50,55),(0x8e0ed52c6f8e5031802,52,54),(0x322a389b22ffae297dd,53,57),(0x115551d224c42c8e8ad3,53,59),(0x132bddbc7ce073c78c2,55,56),(0x55204f13aac393cb1bd,57,58),(0xd172295be0106cad32e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3468

namespace W113Vega13.C00.N3471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3abc0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13d02013b02]⟩,⟨2,35719,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0136012b06012c02]⟩,⟨2,0x242e1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,20945,0x1011011000211,[.raw 2 0x1d75ff5 17 0x13b013a0136023501330131030d012b02]⟩,⟨2,79364,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013b0136012b06]⟩,⟨2,0x2ff0b,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013a02]⟩,⟨2,37270,0x100100111200,[.raw 2 0x37df57f 17 0x12b02013b013a0136023501330131030d]⟩,⟨2,82315,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20209,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13a0139013606012b02]⟩,⟨2,77905,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13602013b012c012b06]⟩,⟨2,61141,0x1011011200011,[.raw 2 0x1d75ff5 40 0x2de3b0687383236019632323103902c042a1328112701c82301e61d01fa1903f41511b11b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3471.length) := [(2184,0,0),(3402,0,1),(2992,0,2),(3248,0,3),(3816,0,4),(3688,0,5),(3372,0,6),(3317,0,7),(3413,0,8),(3567,0,9),(3461,0,10),(3845,0,11),(3061,0,12),(1768,1,1),(3644,1,2),(3614,1,3),(3388,1,4),(3566,1,5),(3638,1,6),(3475,1,7),(3539,1,8),(3491,1,9),(3503,1,10),(3537,1,11),(3517,1,12),(1956,2,2),(3748,2,3),(3154,2,4),(3521,2,5),(3742,2,6),(3614,2,7),(3582,2,8),(3507,2,9),(3546,2,10),(3384,2,11),(3782,2,12),(1828,3,3),(3284,3,4),(3575,3,5),(3692,3,6),(3558,3,7),(3548,3,8),(3527,3,9),(3516,3,10),(3476,3,11),(3636,3,12),(2196,4,4),(3236,4,5),(2962,4,6),(3757,4,7),(3661,4,8),(3599,4,9),(3699,4,10),(3423,4,11),(3711,4,12),(1873,5,5),(3730,5,6),(3393,5,7),(3454,5,8),(3541,5,9),(3434,5,10),(3658,5,11),(3343,5,12),(1943,6,6),(3413,6,7),(3445,6,8),(3475,6,9),(3429,6,10),(3635,6,11),(3433,6,12),(1812,7,7),(3625,7,8),(3508,7,9),(3573,7,10),(3401,7,11),(3718,7,12),(1799,8,8),(3542,8,9),(3580,8,10),(3456,8,11),(3635,8,12),(1758,9,9),(3540,9,10),(3550,9,11),(3488,9,12),(1784,10,10),(3472,10,11),(3633,10,12),(1853,11,11),(3249,11,12),(1964,12,12),(87254,13,29),(0x910bc,13,56),(33913,14,57),(0x2a657,17,57),(0x57fe6,20,43),(56780,24,54),(0x1d3e7,24,59),(0x67181,25,29),(0x71315,25,47),(0x91eb6,25,50),(0xcb3a4,25,56),(0x523b7,25,61),(0x1aa80,27,43),(0x18dc6,27,57),(0x26fa6,28,57),(0xb9950,29,35),(0x24df5,29,43),(0xbc05a,29,46),(0x3d183,29,53),(0x2d639,29,57),(0x93c3f,29,58),(0x54565,29,61),(17263,31,43),(0x6d33d,32,56),(94633,32,57),(0x1fd7d8,34,36),(0x348d9,34,52),(0x9f240,35,45),(0x119377,35,47),(0xe399b,35,52),(0x178f07,36,44),(32561,36,50),(0x2b8107,36,54),(45775,39,43),(25172,39,53),(26813,39,55),(0x3c70e,43,46),(0xb5a4e,43,49),(0x99b4b,43,51),(0x51f9e,43,52),(0x1b5f7a,43,61),(0x1875ad,44,45),(29946,44,52),(0x3ced48,44,54),(0x3fbed,44,55),(0x72d6c,45,46),(0xbc3b0,45,49),(0x271e8,45,57),(0xb0a81,45,61),(0x8a231,46,47),(0xc2ecb,46,50),(0x102d80,46,56),(0x4d5e5,46,57),(0x15972d,47,48),(81444,47,53),(0x1d4795,47,54),(0x167a54,48,50),(0x3b479,48,61),(0x2cd41,49,52),(0x18dd7c,49,54),(0x264f2,49,56),(0x5000b,50,52),(0xbd338,50,53),(0x10cec1,50,55),(0x73a62,50,56),(0x218c0,50,57),(0x43e1e,52,54),(0x46be7,52,57),(78834,52,61),(0x82e2a,53,57),(0x8c079,54,60),(0x261c1c,54,61),(0x11fa39,55,61),(0x75e79,56,60),(0x19297a,56,61),(0x7d0d4,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84769,![3,-3,0,4,-1,-2,0,-2,3,2,0,-1,2]),(0x20890,![0,1,1,0,1,0,0,-3,-2,-1,-1,2,4]),(354,![23,5,-4,2,-40,25,27,-21,-13,-1,-12,21,-31]),(1110,![40,-9,-28,-16,31,0,-19,-4,-1,3,0,9,-16])]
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
theorem conclusion : AffineWireTree.Solves t3471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3471

namespace W113Vega13.C00.N3472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9370e619f79ac5d50,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0136012b06012c02]⟩,⟨2,0xb509befb3ab5ba485c,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13002012c02]⟩,⟨2,0x4b258918412266bc48,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0133012b06012c02]⟩,⟨2,0x2a5c4988bdf172a07fe,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013d02]⟩,⟨2,0x141e28c93a4deb48a2,0x1210010001111,[.raw 2 0x1df7f55 10 0x13302013d012c012b06]⟩,⟨2,0x660a29389522b55a6,0x110210001111,[.raw 2 0x35f7f55 12 0x12f012e012c022408013d02]⟩,⟨2,0x23a0b6ed23c4a07a722,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013a02]⟩,⟨2,0x2c7d56fa1ebbef3204,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013a0136012b06]⟩,⟨2,0x1de436c5babc04403f8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d0133012c06]⟩,⟨2,0x1a7589dd26e08c4bd1e,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3d23380a2c012801270a1d0a1918155f11]⟩,⟨2,0x12e664591189b88dbe6,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013b0136012c022408]⟩,⟨2,0x259ecd0472f8208877a,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013b0136012b06]⟩,⟨2,0x1c43a3350887fa2fac,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa3d23380a2c012801270a1d0a1918155f11012b02]⟩,⟨2,0x5c2a490c76314d64aa,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013d012e012c06]⟩,⟨2,0x2568840228bf27194b4,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f02013d012e012c022402230a]⟩,⟨2,0x42f738543b271a8d40,0x110101210001,[.raw 2 0x35dddfd 14 0x13d012e012c022402230a012f02]⟩,⟨2,0x8b3e691837e40033e6,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a0136012b06012d02]⟩,⟨2,0x3cd88ee1eb0b0b273c,0x1001012110001,[.raw 2 0x1f775fd 6 0x13a02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3472.length) := [(0xbc0df52935e1a8078,13,29),(0x466cacc18aa7dfcc6b8,13,44),(0x28ac983bf29fd7eba6,13,52),(0x118f34924bdb68c0f66,13,56),(0x302438098060c5ef1d2,14,52),(0x11a8aa2a27bf9569482,14,57),(0x6f96cf7b8ca65f2d9e0,15,56),(0xfe0ff741030f3762f8,15,57),(0x3c1a913b815777b8862,16,43),(0x10d92fc36628e78c700,16,46),(0xa3b542d4e8050951402,16,54),(0x1ce554d621ccb3ef550,17,52),(0x3684941381a9088b598,19,43),(0x2aaab4149f97e293f8c,22,36),(0x6f760d770fca3e551e0,23,61),(0x1628e3039d9a0fd455c,24,24),(0x2947b753b6115b34404,24,25),(0x3ca5c09d67f1e730bfc,24,36),(0x251302a59ad88da3c24,24,50),(0x825409fd9761f4e3b00,25,29),(0x78be9ca801d1d2207c,25,47),(0x214c8c895917918f07c,25,50),(0x277b34cd0cb5ab0c532,25,54),(0x4805a6babc8f770d21a,25,56),(0x61c74dd95cec5b901e2,25,61),(0x13b24be5e59bde23490,26,36),(0xbd634a06719ce2d6a8,26,50),(0x4d3caf229b025c05262,28,60),(0x4df809ef6096ec7d186,29,44),(0x742336a259d8fd6fd6a,29,46),(0x29052d36a4ddc89ee08,29,50),(0x6b2db802e7848eb678,29,53),(0xd4911bd6272a6f8d40,29,54),(0x1889e76ae1b9bed72be,30,50),(0x2b6786cb6d0eddb555c,31,50),(0x203cda1a51e059b80ba,31,54),(0x4468fac0d3ed5bd0aea,32,43),(0x35f5f395679087fb0e8,32,45),(0x21358b8990be4f5ae9c,32,52),(0x40703c085de59a56414,32,56),(0x6553aa8e1713afc17c,33,43),(0x1295a33b1cb13456daa,33,50),(0x539c8a9fc6e684d650,33,56),(0x34de7e0d9974e8b393,38,56),(0x50daa2d51215721f72,38,57),(0x5aa1f9791d75c0ca9,38,61),(0x18b6a8101591b13207,39,43),(0x990e17b9581eb051a0,39,53),(0x35076ac64dc5b9d48b,39,57),(0x5ba1c9f01d7498214,39,60),(0x14912503c8278489eb7,40,46),(0x24dd8ad42fef86a335,40,60),(0x16e3921a38f3200bb6,41,54),(0x106578929fff96bc5a,42,43),(0x778b2a3d8f60db4fc0f,43,48),(0xa797da1eacca2091ee,43,49),(0x14213e0d2c9809d5997e,44,46),(0x47833492f5c1a7331c1,44,53),(0x16f2b5bcdc1106bd0dc,45,45),(0x15ff90d5b3ddf9697ab,46,52),(0x195411ebe4f660c64bb,46,56),(0x3353aa51c2ba0ab90e1,47,53),(0x2df45de810cfbe1a8c2,48,52),(0x32d865aef52a6df1057,49,49),(0x360fe25417a4f601f02,49,51),(0xade25eb7f32c78cfdca,50,53),(0xa5093121dceb017ebc9,50,55),(0x503758386ae7cb50fab,51,51),(0x825dcc5cab9e0d2f075,51,57),(0x87e675f368fede90ba0,53,56),(0xc3e2ea4c5da486f5c1,55,60),(0x18960977af6e8978d7f6,56,58),(0x56a18afc5d79f3c4c3f,58,61),(0x236cdceed432896e785,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3472

namespace W113Vega13.C00.N3473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb3e63448240ec2d8,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013b0136012b06]⟩,⟨2,0xb0daa7a888e413e2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x78b5360e09e53098,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0136012b06012c02]⟩,⟨2,0x77c42ab3282f0022,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013b02]⟩,⟨2,0x3b11e64a032652a0,0x100100111200,[.raw 2 0x37df57f 17 0x12b02013b013a0136023501330131030d]⟩,⟨2,0xe4c477c9a1a8425e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013c020704]⟩,⟨2,0xc115f333a6012a,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013a02]⟩,⟨2,0x618588849020d0fc,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13a0139013606012b02]⟩,⟨2,0x3d6ab2900daec96e,0x1011011200011,[.raw 2 0x1d75ff5 36 0x193c01963b02f7384b32193101c82c012a0a28092732236e1d781902841508cc1b012b02]⟩,⟨2,0x4f0e8bb2ac48b9f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x559c923402fe933a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13602013b012c012b06]⟩,⟨2,0xb9e93eb0cfa18de,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0xc56b41652f505ee,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a0136012b06012d02]⟩,⟨2,0x6506f52808820454,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c020704012d02]⟩,⟨2,0x1ca2e0c72feea33a,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13c0206040132012c012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3473.length) := [(0x3c08545e790cc469a,3,55),(0x7f18a1d5b0db55924,3,59),(0x2b273a77afaf0d620,13,44),(0x560d5bfa38ac4b16,13,46),(0x7796037ce53a4210,13,57),(0x14b0eba644df9aab2,13,60),(0x29d56fb3e60df6b24,15,56),(0x40fe9f7a23e1066e,16,43),(0x122470e20a97e15a2,17,60),(0x1accb3497a5c5897a,20,43),(0x534c4f44d7badb28,24,24),(0x9317b5a7d2ebd716,24,47),(0xfb32835da81f1988,24,53),(0x1206deaaf13293be6,24,54),(0x9bfa1ec4fadd3938,24,55),(0x1ef7e5ac5952bece,24,56),(0xcbc56cda363299d0,25,29),(0x11f905bd85b4c02bc,25,44),(0x72affe58aca9b28c,25,46),(0x3a0be961a55ca3402,25,50),(0x3c5d197a3b707674,25,54),(0xbb9597d36cd3501c,25,56),(0x30a9fe0535a4e0904,25,60),(0x159cb2caa466d21c4,28,36),(0x1426bab77b2746952,29,43),(0x3e1728a33a45d1e16,29,53),(0xb082dd4997d68e30,29,56),(0xc98709fd9f263066,29,57),(0xd272cbcdad494c1a,30,56),(0x1589a4a4dcbadf1ae,31,44),(0x6b762488ea789726,31,46),(0x384edf4fbec18e5ae,31,54),(0x37593a05590b76dc,32,56),(0x2ec42141fdd4a550,32,57),(0x55e26ae332dd6504,32,60),(0x36793c6c08e0b332,36,39),(0x1971731b930c0c8c,36,40),(0x226508f3e0742a0fc,36,44),(0xcfa6e5082a313d12a,36,46),(0x8b83ddb563bc56b,38,52),(0xf50172d4ade7e72,39,52),(0x28c988068fbd81fb,39,53),(0x127a2139e95d2198,40,46),(0x4f1f3aa1a077353,41,46),(0x1da9fcb93e1579b50,43,46),(0x3d8d7713b2c97d83,43,48),(0xe76d63adea17ac90,43,49),(0x17974e9d2d3806324,43,50),(0x140a7bf83ab534067,43,52),(0x1fa3418707b7e0c14,44,44),(0x3354be932fc46b1f7,44,46),(0x30b0af81d265468d,44,51),(0x2fc00cfdc3dd31498,44,53),(0x2826155931000fcd8,44,57),(0x490764443648caea,45,45),(0x382da7badb82ad77,45,47),(0x412225719da573f31,45,52),(0x1d74285871a7acea1,45,55),(0x2202543ca4c0e23b4,45,59),(0x94f3db8d442d9471,46,52),(0xe414cfdab868c11,47,47),(0x19e24f59979428958,47,52),(0x2d502d20161d2a19a,47,54),(0x15b44d64ad112e529,50,50),(0x1195f57d1fe8c6599,50,51),(0x4b9c7757f21b0de02,50,53),(0x1dce6e525ce5786dd,50,54),(0x278df85e6a384d874,50,57),(0x30745535af6cde12f,51,51),(0x2fd05a210082a2032,51,54),(0x7a67a5f9b47a1dccb,51,60),(0x1e650aa695c708f0c,52,59),(0x16c0855afeabeb832,52,60),(0x8a54379fa125a686b,53,56),(0x353833249875a99e3,56,57),(0x141ab8f9a0074c76,57,57),(0x67e2e9eaed8262e69,58,60)]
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
theorem conclusion : AffineWireTree.Solves t3473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3473

namespace W113Vega13.C00.N3475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1863692dbcdbe4993677b0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9743f2252213a3e782d12,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4910ef4d3f7ec70e5c16e,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b02643901c83819370196356431323007280827019623461d5a19141503c219]⟩,⟨2,0x3889565315de25cff14b0,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13a02012c020404]⟩,⟨2,0x46f494da13b996e87b218,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0xdb1a8324e059a61f6c28,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0x27153d905ea35b1e5c578,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2aa833e33b76763386ed0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf363d9cc23a31eeb399a8,0x110101001210,[.raw 2 0x35ddf77 21 0x12d020a390536052e052b022004190218020d0f11]⟩,⟨2,0x2cbfeb76ce8ed6555b658,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0x6d40bb8cc7c6b84100338,0x110201001110,[.raw 2 0x35fdf57 37 0x12d0204f13a03903901e13832327d2e02932b0129092802e81d01a019018c186e0d05ee19]⟩,⟨2,0x78abc1fa0eb163879c0a0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x27c4610751eb15610f598,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013a02]⟩,⟨2,0x2ae9edc378adb53b0ec68,0x1001010110201,[.raw 2 0x1f775fd 21 0xa390536052e052b022004190218020d0f11012d02]⟩,⟨2,0x3d5fcff63788a91589828,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x221623dcd41689f06d1f8,0x1001010100201,[.raw 2 0x1f777fd 8 0x13902012d020404]⟩,⟨2,0x60e337d704ca2020ff70,0x11011000211,[.raw 2 0x3d75ff5 8 0x13502012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3475.length) := [(0x2f47f0628d149eac56c00,3,38),(0x1dea30e18740928036430,3,39),(0x95a443acbe3a32ad55340,3,40),(0xdecc093957f3d5663dc0,3,41),(0x172f6de0228c2b7bf7e10,13,13),(0x328f4c62c4275d3a8838,13,40),(0x2fc9bda16c6f4e368ce70,14,47),(0x3f15934c614f467fdd2c0,17,29),(0xdb2f683113238d57623b2,17,43),(0x475d0bf42bc572621de60,17,47),(0x4a7d15bf97071d09c8b70,17,52),(0x104dcec011c772c98eda8,18,52),(0x3bd668e0dbeb3bfe68918,18,54),(0xcc5b63f0f83168f807a6e,20,43),(0x484a9895a4e73f29d7ba8,20,46),(0x5cb75927384a575dcd098,20,57),(0x18bcde719aa0be8092d98,21,45),(0x1a86ae781dfce4fc4cf950,22,57),(0x7e311dafbf3b81867bf0,24,40),(0xe12d1ddcc2fb70b36d07e,24,43),(0xb7e90c406a666f4c2f538,24,46),(0x1af7a820af484015049f48,24,56),(0x1cc62da2acb0b843c4f818,24,57),(0x2ea12de08a085adf6cc50,25,32),(0x1e73c75f3ccea8996b790,25,39),(0xff334c4be87d3e1a65d0,25,40),(0x140d3f4308297ef2670f20,25,48),(0xeb1bf3df79751228e8216,26,43),(0x12f90ba55f4f2e8495a538,26,47),(0x8e4cd541d4dd0931b85b8,26,56),(0x1e6b38211b21c73547cd38,26,57),(0x282db021c85b2fae14798,27,46),(0x45acf17642411c92dec60,27,57),(0xfb5a13a116f5077b767c0,28,46),(0x707d7ae620cfe92e68e50,29,29),(0x9cb1fc9379768d1f138f0,29,32),(0x283c9f3531fac590d9600,29,33),(0x48027a5d51f261c1e8ace,29,43),(0x254db7bc587e0804a64388,29,53),(0x330ebc6f3b91ae8a4bda20,29,55),(0x1af88ae294cfbeac0b5888,29,57),(0x4db4adc9c57bfd92f5e60,30,32),(0xc1098d493f906ccd2d7c0,31,54),(0xff7ea6bd9fc249c59c8c0,31,57),(0x131d0907b94dc17459ba0,32,32),(0x140c0def67b7f4e62d15f0,32,36),(0x191387b8a7cf8a4ef01e2a,32,43),(0x2a891861ac0d13b9e971a0,32,45),(0x1ea57ff69ade56deb0e4b8,32,56),(0x23732235005009ecdd2b40,33,34),(0x1ebf1e75d3a5f52ffe50f0,33,35),(0x2c48dff5721e06329f070,33,43),(0x134a6df8f8422edd248168,33,56),(0xe8726ba716cf249d79598,35,41),(0x6e98563b4c77833e9330,38,43),(0x2bb63400f807d1999804,38,44),(0x398856fecb7c633d3a48,38,56),(0x2e60aad11a4d101da6bcc,38,58),(0x21bf0054ef63239781888,39,45),(0x2fadc24a77718b6d81990,39,53),(0x17585dc1692d6b32417b8,40,46),(0x1b669eb62bee2e6db2dcc,40,57),(0x4ecb72fde1c4b04993924,40,58),(0x1ef520beec93b4b09c0a8,41,46),(0x272267b0427bc3183997c,42,45),(0x72ea96a3fb694080e6c3b,43,46),(0x108f67807052f9e82beb93,43,48),(0x59971e4c06574d36193fc,44,53),(0x8651e4d704c599616a12c,48,56),(0xd8a42f0d3aed10bda2670,49,52),(0x59971e4c06574d36193fc,50,53),(0x5b3ebf66ddca53f0dc7f88,50,58),(0x4154752b6694b6a94ec690,51,51),(0x347ebe47c502dc39c02920,53,56),(0x27ba50797440f9d932cf10,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3475

namespace W113Vega13.C00.N3476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,51636,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304013a02]⟩,⟨2,0x1ff42,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x26961,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2ecf1,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013a022404]⟩,⟨2,0x392c3,0x110101001210,[.raw 2 0x35ddf77 21 0x12d020a390536052e052b022004190218020d0f11]⟩,⟨2,26099,0x121001010011,[.raw 2 0x377ddf5 8 0x13a020132020304]⟩,⟨2,57776,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0x2001a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,18552,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3476.length) := [(1692,0,0),(5692,0,1),(5640,0,2),(3636,0,3),(5324,0,4),(3061,0,5),(5033,0,6),(5202,0,7),(5027,0,8),(6117,0,9),(4064,0,10),(5246,0,11),(5405,0,12),(1991,1,1),(4203,1,2),(5177,1,3),(4885,1,4),(4966,1,5),(4519,1,6),(4809,1,7),(4772,1,8),(4460,1,9),(5122,1,10),(4920,1,11),(4712,1,12),(1975,2,2),(5521,2,3),(4858,2,4),(5567,2,5),(4234,2,6),(4688,2,7),(4918,2,8),(3758,2,9),(5315,2,10),(4034,2,11),(5052,2,12),(2195,3,3),(3985,3,4),(4462,3,5),(5760,3,6),(4779,3,7),(4749,3,8),(5517,3,9),(4041,3,10),(5118,3,11),(4633,3,12),(17651,3,38),(10502,3,40),(0x1003ed,3,50),(2993,4,4),(3110,4,5),(4234,4,6),(4943,4,7),(4715,4,8),(5540,4,9),(4652,4,10),(5579,4,11),(5227,4,12),(2680,5,5),(5971,5,6),(5229,5,7),(4944,5,8),(5406,5,9),(4486,5,10),(4585,5,11),(3243,5,12),(2369,6,6),(4318,6,7),(4812,6,8),(3638,6,9),(5073,6,10),(4109,6,11),(5231,6,12),(0x9d5b8,6,29),(50318,6,39),(0x18fdf4,6,47),(0xbf581,6,56),(2202,7,7),(4328,7,8),(4400,7,9),(4905,7,10),(4772,7,11),(4224,7,12),(0xda738,7,29),(0x3a5a3,7,47),(0x29880,7,52),(2180,8,8),(4698,8,9),(4566,8,10),(5083,8,11),(4400,8,12),(1717,9,9),(5478,9,10),(4069,9,11),(5516,9,12),(2230,10,10),(5050,10,11),(3872,10,12),(1995,11,11),(6363,11,12),(0xd39c2,11,24),(3176,12,12),(40215,18,24),(0x1e704,18,57),(0x3f563,20,57),(35616,22,57),(26937,24,25),(0x32285,24,34),(0x2aa80,24,35),(22548,24,40),(0x36de5,24,43),(0x18f39,24,44),(0x23aea,24,47),(0x10c9f4,24,56),(0x3994f,25,29),(11761,25,39),(0x3df13,25,43),(15043,25,47),(0x325d9,25,50),(0x740fc,25,56),(0x574ad,26,57),(36814,29,36),(0x27aa9,29,53),(9186,30,57),(50815,31,49),(0x8cbf7,32,36),(0x5caa4,32,43),(0x691d0,32,45),(0x1b45f,32,47),(24520,32,52),(0xa7f35,32,56),(0x41489,34,57),(27876,36,38),(15319,36,40),(0x1e7e2a,36,45),(0x15cd73,36,46),(0xce09e,36,48),(0x75cb2,36,49),(0x34d4c,36,50),(0x38c50b,36,57),(0x141606,36,58),(8137,38,52),(12986,39,46),(6484,39,53),(3080,40,46),(18420,40,53),(0x79c1c,43,43),(27174,43,45),(0x47600,43,47),(0x11c21f,43,48),(0x59a18,43,50),(0x40cb2,43,56),(0x59e90,43,57),(0x1193d8,44,46),(0xd955b,44,51),(0x45294,44,53),(0x794cf,45,57),(33516,46,56),(0x8aff2,47,51),(0xd4174,47,57),(0x8d179,48,57),(0x79218,50,53),(0x32156,51,52),(0x18c7b3,51,56),(0x3aec8,52,57),(11108,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28550,![1,3,0,-2,4,-3,-4,3,-1,-1,-2,4,2]),(867,![0,3,4,15,-7,-3,14,-18,-3,-5,-17,12,40]),(29749,![4,-4,0,0,1,-4,1,-1,3,3,0,1,0]),(282,![38,-13,-36,25,21,18,-32,-1,8,-40,27,-30,27]),(965,![27,1,-11,-9,40,-34,-22,1,0,5,2,9,32]),(434,![11,-32,-13,-11,-9,-25,12,40,20,26,20,9,-30]),(916,![40,-23,-8,15,-2,16,-3,-21,-18,-13,3,24,-18])]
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
theorem conclusion : AffineWireTree.Solves t3476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3476

namespace W113Vega13.C00.N3481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xc6a7168,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x68a958f,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0xb617fd4,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x3e50341,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa0c3e0b,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,0xf5301e9,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3481.length) := [(0x9b612,0,0),(0x1368b6,0,1),(0x1372b4,0,2),(0x136f98,0,3),(0x136c4b,0,4),(0x13773e,0,5),(0x13733a,0,6),(0x136e3c,0,7),(0x1372ce,0,8),(0x136e5a,0,9),(0x1370d4,0,10),(0x136906,0,11),(0x1370b1,0,12),(0x9b92e,1,1),(0x136d58,1,2),(0x1376dc,1,3),(0x137201,1,4),(0x136fce,1,5),(0x136680,1,6),(0x137366,1,7),(0x1372d8,1,8),(0x1373da,1,9),(0x136e0a,1,10),(0x1370d8,1,11),(0x136f6d,1,12),(0x9b819,2,2),(0x136ed4,2,3),(0x136e8d,2,4),(0x136fae,2,5),(0x1373da,2,6),(0x136d54,2,7),(0x136ef0,2,8),(0x136f20,2,9),(0x1370e6,2,10),(0x136f0a,2,11),(0x13707b,2,12),(0x9b85b,3,3),(0x136f6b,3,4),(0x13685a,3,5),(0x136ec0,3,6),(0x13714c,3,7),(0x136e32,3,8),(0x137480,3,9),(0x136dfe,3,10),(0x13732e,3,11),(0x137075,3,12),(0x5317d5e,3,56),(0x9b73c,4,4),(0x136bef,4,5),(0x136d9b,4,6),(0x137363,4,7),(0x13731d,4,8),(0x13730f,4,9),(0x136fc5,4,10),(0x137023,4,11),(0x136e92,4,12),(0x9b519,5,5),(0x137690,5,6),(0x13700e,5,7),(0x136da1,5,8),(0x136e21,5,9),(0x137494,5,10),(0x136fae,5,11),(0x136f99,5,12),(0x9b6c0,6,6),(0x136f10,6,7),(0x1370a0,6,8),(0x136954,6,9),(0x1374a4,6,10),(0x136a6a,6,11),(0x136ca7,6,12),(0x9b7c2,7,7),(0x136cb6,7,8),(0x136fae,7,9),(0x136d62,7,10),(0x1372b4,7,11),(0x137071,7,12),(0x9b643,8,8),(0x136f85,8,9),(0x136be8,8,10),(0x13743c,8,11),(0x1370b1,8,12),(0x9b907,9,9),(0x136b02,9,10),(0x137338,9,11),(0x136fbf,9,12),(0x9b85b,10,10),(0x136e5e,10,11),(0x137095,10,12),(0x9b766,11,11),(0x136e57,11,12),(0x9b7d1,12,12),(0x41b2f2,12,55),(0x26c2faa,13,47),(0x357e912,18,57),(0x14062c46,24,35),(0x10adac,25,40),(0x77d2b0c,25,44),(0x2c2adf43,25,58),(0x4d4ca69,25,60),(0x38f547,29,39),(0xe58b4,29,40),(0x2c67033,29,43),(0x22919af,29,47),(0xb852e64,29,50),(0x48e5abf,29,52),(0x4ef3b38,29,60),(0xa4dd1b8,33,35),(0x28e424e0,34,50),(0x67d66590,34,56),(0x64d4cce1,35,36),(0x28747125,35,43),(0x415b7632,35,45),(0x1b1343ea,35,46),(0x4cb59351,35,47),(0x2dc4d2c8,35,48),(0x30fad521,35,52),(0x68f07e91,35,55),(0x403c187e,35,59),(0x4911c346,35,60),(0x5b74827,36,49),(0x62e7b0f5,36,50),(0x5301b2d6,36,54),(0x3ec4daa4,36,56),(0x13662e1fc,36,57),(0x205b72e5,36,58),(0x23a72f0d,36,60),(0x4f2b08,39,48),(0x47e3fc4,39,54),(0x1ad49c8,40,45),(0x2014aa0,40,48),(61450,40,53),(0x2a26e61,40,54),(0x12c6ab,40,55),(0xce47f6,40,59),(0xc770fdc,43,48),(0x284c9693,43,49),(0x67a53b2,43,54),(0x3e0a773c,43,59),(0x4af39dd,44,49),(0x149624ff,44,50),(0x624f1b6,44,54),(0x6e5ee5c6,44,57),(0x33de7cf,45,49),(0xd57ddeb,45,51),(0x2886b2a5,45,56),(0x5d6d0fd1,45,58),(0x1a584706,45,60),(0x4dae1fe6,47,48),(0xff859ae,47,49),(0xc9b2b97,47,57),(0xab64fa6b,47,58),(0x2a3c63ec,48,52),(0x739a9d2,49,55),(0x34476b3,49,60),(0xdb10e93,50,55),(0x35465d9e,50,59),(0x6614bac,50,60),(0xf8bb5e9,52,54),(0x36178bfa,52,59),(0xa0d0ac0,54,58),(0x3b4f96cc,54,60),(0x1244cbbf,56,59),(0x3c1e745,58,58),(0x512db57,58,60),(0x426cd9e3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x78c8f,![35,-37,20,-15,-29,25,33,-10,-20,-32,40,-31,5]),(0x1dc6ed,![9,9,7,-7,8,7,-40,19,-4,-37,7,2,-21]),(0x37698e,![24,25,-2,-31,-14,-40,7,14,-11,6,11,11,8]),(0x1e1bc,![31,6,3,4,28,10,0,-35,-40,-10,-26,26,18]),(64552,![6,-40,6,9,-11,12,-31,19,15,-11,39,-18,-26]),(0x595c9,![13,0,-3,-40,0,3,6,2,2,-20,5,-2,2]),(0x176f57,![16,-24,12,-3,0,8,29,-40,5,13,-24,-3,16]),(0xeda33,![3,-40,3,-8,-2,18,8,5,13,-23,25,-12,-30]),(0xd0050,![12,-9,-2,40,6,-2,-5,0,-7,-2,1,0,0]),(0x14f46a,![40,8,-17,-13,1,-30,21,-2,-12,-7,16,21,-11])]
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
theorem conclusion : AffineWireTree.Solves t3481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3481

namespace W113Vega13.C00.N3482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,68148,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013c0135013306]⟩,⟨2,0x3c190,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0133012c06]⟩,⟨2,0x2d1cd,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,25872,0x112101010001,[.raw 2 0x35dddfd 10 0x13c012e012c06012f02]⟩,⟨2,48125,0x1210010001111,[.raw 2 0x1df7f55 10 0x13302013c012c012b06]⟩,⟨2,0x2054c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,0x1af9d,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013c02]⟩,⟨2,0x2ceb9,0x110210001110,[.raw 2 0x35f7f57 12 0x13b013a012f06013c020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3482.length) := [(10361,0,0),(20510,0,1),(20539,0,2),(20514,0,3),(20496,0,4),(20424,0,5),(20764,0,6),(20418,0,7),(20578,0,8),(20367,0,9),(20489,0,10),(20241,0,11),(21071,0,12),(10417,1,1),(20295,1,2),(20482,1,3),(20740,1,4),(20428,1,5),(20340,1,6),(20988,1,7),(20612,1,8),(20433,1,9),(20455,1,10),(20375,1,11),(20413,1,12),(10491,2,2),(20399,2,3),(20063,2,4),(20664,2,5),(20679,2,6),(19907,2,7),(20282,2,8),(20752,2,9),(20692,2,10),(20770,2,11),(20500,2,12),(10574,3,3),(20672,3,4),(20597,3,5),(20476,3,6),(20678,3,7),(20455,3,8),(20517,3,9),(20469,3,10),(20469,3,11),(20575,3,12),(0x4bd25,3,50),(0x204649,3,57),(0x582fa5,3,58),(10477,4,4),(20419,4,5),(20370,4,6),(21166,4,7),(20733,4,8),(20385,4,9),(20403,4,10),(20349,4,11),(20451,4,12),(10323,5,5),(20470,5,6),(20347,5,7),(20427,5,8),(20649,5,9),(20567,5,10),(20773,5,11),(20288,5,12),(10428,6,6),(20140,6,7),(20536,6,8),(20457,6,9),(20553,6,10),(20341,6,11),(21069,6,12),(10742,7,7),(20779,7,8),(20297,7,9),(20339,7,10),(20331,7,11),(20269,7,12),(10335,8,8),(20423,8,9),(20465,8,10),(20353,8,11),(20658,8,12),(10336,9,9),(20584,9,10),(20802,9,11),(20182,9,12),(10298,10,10),(20672,10,11),(20440,10,12),(10532,11,11),(19832,11,12),(10863,12,12),(0x254b6,13,44),(0x37269,13,47),(0x26141,13,52),(0x2452d,24,35),(0x611ff,24,47),(0x28e18,25,44),(49585,25,45),(35713,25,49),(29706,25,52),(94867,25,58),(0x2396c,25,59),(0x59710,26,58),(13997,29,43),(0x21828,29,51),(71743,29,52),(0x2b672,29,58),(0x207448,34,43),(0x64ea2,34,57),(0x321171,35,36),(0x219f28,35,43),(0x1d28fa,35,45),(0x1441bf,35,46),(0x273087,35,47),(0x80564,35,48),(0x5ffe1,35,50),(0x21b538,35,53),(0xd241f,35,55),(0x86e33,35,58),(0x287df8,35,59),(0xea486,36,48),(0x151a93,36,50),(26266,36,53),(0x53e21a,36,57),(2440,38,47),(87309,39,54),(32648,40,45),(42511,40,48),(25652,40,53),(14572,40,54),(787,40,57),(50405,40,59),(0x3029f,43,44),(0x23fe7,43,47),(0x965c4,43,49),(11132,43,54),(0x19703f,43,60),(0x82660,44,45),(0xc5269,44,48),(0xa8669,44,57),(0xabea7,44,59),(0x5aaba,45,50),(0x7201d,45,52),(0xc2a5f,45,56),(0x120115,45,58),(0x584bf,45,60),(0x1edeef,47,57),(0x20dbf6,47,58),(0x214112,47,60),(0x57cd9,48,52),(0x49aa9,49,56),(27376,50,50),(0x70811,50,55),(0x12323a,50,59),(0x45b73,51,51),(37309,51,54),(0x1b9a0,52,54),(0x74bef,52,59),(0xadc42,53,58),(0x520db,53,60),(0x2e3d2,54,58),(0x89527,55,60),(0x286060,56,59),(0x24b63,56,60),(0xd417f,58,58),(0x11d562,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(474,![4,-27,7,1,-24,18,17,23,9,-13,13,-40,-30]),(1267,![2,-18,27,-7,-26,8,13,-40,-11,10,8,12,5]),(841,![18,-2,-4,1,0,-9,17,-5,6,-12,-3,-24,40]),(63107,![4,2,2,1,-2,-2,-1,2,-3,-4,3,2,0]),(9982,![1,6,-1,-40,-2,-7,0,1,8,-3,2,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t3482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3482

namespace W113Vega13.C00.N3486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,76952,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132020304053e053b052c0a2b0a23041d041902120f11]⟩,⟨2,0x2f0d1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,82256,0x110101011201,[.raw 2 0x35ddd7d 28 0x193e3239193519345f2e0128082112200a191217080e01a517013b02]⟩,⟨2,88258,0x1110010001211,[.raw 2 0x15f7f75 10 0x13302013c0138013706]⟩,⟨2,54033,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013c0137012c020c08]⟩,⟨2,0x1f808,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13b02193e193c0a37192b02281e240621041d081c06193715]⟩,⟨2,0x1fd5f,0x1001010100210,[.raw 2 0x1f777f7 28 0x13b02193e3239193519345f2e0128082112200a191217080e01a517]⟩,⟨2,0x2b856,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a020137020c04]⟩,⟨2,25695,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,42390,0x110001001211,[.raw 2 0x35fdf75 21 0x13e02053b19381932052e0129081a02190c183711]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3486.length) := [(9133,0,0),(16142,0,1),(17540,0,2),(16482,0,3),(17013,0,4),(17992,0,5),(16686,0,6),(16432,0,7),(16529,0,8),(16139,0,9),(16346,0,10),(17469,0,11),(17307,0,12),(8740,1,1),(16954,1,2),(17546,1,3),(16921,1,4),(16592,1,5),(17036,1,6),(17222,1,7),(17339,1,8),(17799,1,9),(17318,1,10),(16907,1,11),(16815,1,12),(8390,2,2),(16679,2,3),(17135,2,4),(16953,2,5),(17402,2,6),(16946,2,7),(17131,2,8),(16574,2,9),(17158,2,10),(16997,2,11),(17441,2,12),(8624,3,3),(17080,3,4),(16512,3,5),(17330,3,6),(17441,3,7),(17328,3,8),(17395,3,9),(17456,3,10),(16731,3,11),(16952,3,12),(0x72dcf,3,24),(0xcefcd,3,50),(0x1aac48,3,54),(0xb9097,3,56),(0x1fb6a4,3,58),(0x7b6f0,3,60),(0x1b83d3,3,61),(8720,4,4),(17174,4,5),(17153,4,6),(17633,4,7),(16661,4,8),(16644,4,9),(16999,4,10),(16882,4,11),(16490,4,12),(8692,5,5),(17204,5,6),(16877,5,7),(16823,5,8),(16280,5,9),(16860,5,10),(17173,5,11),(17410,5,12),(8350,6,6),(17276,6,7),(16747,6,8),(17185,6,9),(16810,6,10),(17079,6,11),(16521,6,12),(9022,7,7),(16749,7,8),(16982,7,9),(17186,7,10),(16737,7,11),(16129,7,12),(8663,8,8),(17810,8,9),(17083,8,10),(17094,8,11),(17132,8,12),(9043,9,9),(17631,9,10),(16798,9,11),(17399,9,12),(8539,10,10),(17013,10,11),(16679,10,12),(8537,11,11),(17426,11,12),(8728,12,12),(0x2588d,12,62),(92859,13,62),(0x1b772,24,34),(1369,24,35),(17012,24,40),(0x1ae8b,24,44),(0x7de3e,24,45),(0xd00cb,24,60),(0x21700,25,50),(0x39a74,25,58),(0x5d544,25,62),(38093,29,36),(23291,29,50),(92049,29,51),(0x35292,29,56),(0x3e5ab,29,58),(0x2adff,31,60),(0x40df6,32,62),(0x4f167,34,56),(0x4d17f,34,57),(0x39005,35,36),(0x6c684,35,50),(0x4fe7c,35,56),(0x3da5c,35,57),(44681,35,62),(0x11815e,36,44),(0x40478e,36,46),(0x3ad2e,36,50),(0x2adb00,36,56),(0xf34a8,36,57),(0x20c560,36,60),(0x191bce,36,62),(54383,40,46),(33975,40,48),(69313,40,55),(37788,40,57),(2444,40,60),(59071,40,62),(0xb1b0b,43,43),(0x511a0,43,48),(0x59a37,43,55),(88339,44,46),(0xa73ea,44,54),(0xadefc,44,57),(0xebba5,44,58),(0x7d331,45,56),(0x8247b,45,59),(0x7ef11,45,61),(0x407ad,46,47),(0xb2f7e,46,59),(0x123d0a,46,62),(0x197e3,47,58),(0x20215,47,61),(86389,50,55),(0x8432b,50,60),(0x1dd74,50,62),(43870,51,54),(0x64bb0,51,62),(0x53031,54,58),(41922,54,59),(0x37b92,55,57),(0x1e001,55,58),(0xc0c39,55,60),(0x3825b,57,62),(0x1a0c29,58,60),(0xceb7d,60,62),(0xd5992,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(150,![5,-1,9,-3,-27,4,-17,-40,14,22,-7,13,27]),(340,![17,33,-6,1,37,-40,-34,12,-12,-3,-16,26,33]),(103,![40,-23,5,-21,6,21,2,-9,-14,-36,-13,7,9]),(0x1cc53,![1,-2,2,-2,-2,2,1,-4,1,-1,-1,0,2]),(49391,![1,-3,-1,0,-1,3,-1,1,0,-1,3,-1,-4]),(47863,![3,0,-4,-2,2,-1,4,2,1,-4,2,-2,2]),(280,![29,1,-36,-25,17,-13,40,20,8,-40,22,-17,21])]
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
theorem conclusion : AffineWireTree.Solves t3486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3486

namespace W113Vega13.C00.N3487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x728a249360bf1d456c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0xe834b2b1d65b1492be,0x1110010001211,[.raw 2 0x15f7f75 10 0x13302013c0138013706]⟩,⟨2,0x126aa6a203c8348e894,0x110201000110,[.raw 2 0x35fdfd7 10 0x13d02013e0137013306]⟩,⟨2,0x11acfb9b238003976b8,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b020537052e052d0128282432230621021d041c2813]⟩,⟨2,0x1ce4cccad52ca409ac,0x110101011201,[.raw 2 0x35ddd7d 29 0x53c3c391937143519340f33322e012814230220021f08195f19013b02]⟩,⟨2,0x901514579f8d00175c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7a533d139210a68b00,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a020137020c04]⟩,⟨2,0x11fa328ae8e62dd6be,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x316ea00a9c87798da8,0x1010010200110,[.raw 2 0x1df7fd7 31 0x13c0205381e37232c282b021f041e021d081c021b061a021902171612641b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3487.length) := [(0x3b630e9ffc6e0fe48e2,0,51),(0x12d791aed9771bc7204,3,13),(0x291eafd73dffe1eff4,3,14),(0xe4b7d348d9324222fe,3,38),(0x86d067e9385d7a066a4,3,53),(0x1187992a51d20078753c,3,56),(0x876dfb416f2183069be,3,58),(0x373945ccd69dc4b818,13,25),(0x1af3a1e3028da69498,13,29),(0xa44231229ab08fb79c,13,45),(0x3c7a170f614ea899e0,13,62),(0x31a6e94b6150f163a0,14,36),(0x1995679b4be7d054b4,20,59),(0xc4c94a59c65e4b7ea,23,40),(0x22c29f067d1eb47af00,24,60),(0x195da977866672737c,25,49),(0x10bbddc3360cf9d418,25,51),(0x19991e5846aaf6484ca,25,58),(0x1ca995ef3d9c37f576a,25,60),(0x6237aa2cba62058812,25,62),(0x37157b88ae1c509158,26,58),(0x3681a698177c861f2a,26,60),(0x254034efd68ae7684c,29,43),(0x26e36d8ecf6efdf126a,29,44),(0x136c13628524e4d8986,29,45),(0xb001454ba965aadca4,29,51),(0x38b22529891e55e8388,29,56),(0xde9347061f13aa9f5a,29,57),(0x43efdec4f7983d5a6,29,58),(0xf965006bce908b8fd8,29,59),(0x3cd71fd088dd6380fde,29,60),(0x31ffc8ddadf2bcc3822,30,60),(0x6914a96e7eba65c2fe,31,60),(0x14dd88352024b4202bc,32,43),(0x533199ba4ab2b171d36,34,46),(0x468d6e2ee5815aa65c2,34,54),(0x6012f4ac761e66959c0,34,56),(0x69349640f9ae0ff74a,35,45),(0x655247587ca88ef84f2,35,46),(0x9557b99975ac0a1998,35,61),(0x14d8c0f26ad963aeea,36,40),(0x829122d718989e3e4ec,36,46),(0x1dadfbe2fba881453e2,36,51),(0x7f6c7d307293fef4abc,36,54),(0x5d6ec7f1d98e5245f3e,36,56),(0x943f2298bdbc2f4ff32,36,57),(0x1cc3227ac7f580432,38,62),(0xa5fd5da92d230536,40,40),(0x39c2392350c142ca1f,40,46),(0x1c59407af7647981cd,40,50),(0x2b07e6f537fc5e60da,40,53),(0x70a4b7b4eaf35f98bb,40,55),(0xd486cae368a28d18e0,43,43),(0xe1d62cad59234da15c,43,46),(0x3010ba2c432941dbb94,43,48),(0x11c623d05eaf920f4a8,43,61),(0x35f31fcf1af4a0f06f,44,45),(0x34970e0c43197d3f349,44,46),(0x2bc7bfe026aacbf71ef,44,57),(0x230da1d1c6db738002,45,47),(0x859902a08b211459f1,45,56),(0x8da0241757c8e285b8,45,59),(0xf112112f5595245e2b,45,61),(0x226517c2c0d331b34c6,46,51),(0x1022ad3d7c715f136ef,47,47),(0x3c0188206fc43a097a,47,54),(0x136c2f61b13d14b16cb,47,58),(0x3753b95163701195018,47,61),(0xda64052b59057e2cf,48,59),(0x15c2bba2d7e5142f730,50,50),(0xccc8955bf060fc800a,50,55),(0x4111d1acd556b820458,51,54),(0x6b540fa166a6ecaaf9,51,55),(0x18085d162194a0eddca,52,52),(0x39d3375cac9e9fc6e36,53,58),(0x1b9ba1cd5d6f3ae386e,53,60),(0xc1dbb878673358172c,55,60),(0x3b32987962130d370e9,56,62),(0x140b67fd52c9858296c,57,62),(0x1bc0eac101dd95379c7,58,58),(0x6a919b102c57ec4926,58,60),(0x5117c7482228a9ae8,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3487

namespace W113Vega13.C00.N3488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb2b202906cd828f7a68,0x110101011201,[.raw 2 0x35ddd7d 31 0xf3d053c2d390a3714351934232e0128142306210220021f0219501b013b02]⟩,⟨2,0x2299582b2980747231be,0x110101020110,[.raw 2 0x35ddfd7 29 0x193c0a3a19390a380a310a2d0f2b06210a1d0a190218020d3719013d02]⟩,⟨2,0x1780d9fb382efaf36184,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020f3d053c0a3b0533052b0a24061d04191411]⟩,⟨2,0x1aec0e62f87651f65148,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x30a9c737efa202314b28,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b020537052e052d0128282432230621021d041c2813]⟩,⟨2,0x12f01427ed1021034fa4,0x1001010100210,[.raw 2 0x1f777f7 31 0x13b020f3d053c2d390a3714351934232e0128142306210220021f0219501b]⟩,⟨2,0x2835ec65d498c7d6036e,0x1110010001211,[.raw 2 0x15f7f75 10 0x13302013c0138013706]⟩,⟨2,0x2ac440ffa6605946702,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13d013b0139022408012c02]⟩,⟨2,0x136f91173330716f376e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1cdf481d00af241a0bce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x607c11a399e09cf05ea,0x1001010121001,[.raw 2 0x1f7777d 29 0x13d02193c0a3a19390a380a310a2d0f2b06210a1d0a190218020d3719]⟩,⟨2,0x17c261c1dca7a580a4ba,0x1001010112001,[.raw 2 0x1f775fd 6 0x13d02012d02]⟩,⟨2,0x1bc37cca63e52cf4949a,0x110120000110,[.raw 2 0x35dffd7 8 0x13a02013d020604]⟩,⟨2,0x8ae5516ddf1de6fa516,0x1010010200110,[.raw 2 0x1df7fd7 31 0x13c0205381e37232c282b021f041e021d081c021b061a021902171612641b]⟩,⟨2,0x868943a68c6c8e04798,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xbaccdb47c20e687dabc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013d013b0139022408]⟩,⟨2,0x1b32ca62f0b614ab8308,0x1010020100110,[.raw 2 0x1dff7d7 14 0x13c02013d0138012c022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3488.length) := [(0xac4de343eedea42f568,3,38),(0x3f093f31eb10aac28c8,13,25),(0xb64e1eade31a42df444,13,29),(0x2bdedb15863515ab89fe,13,61),(0x81468135d9bfc35dddac,14,36),(0x7b55fcbda3265e2e8fc,18,56),(0x16c5ced07fa297c7044,20,58),(0x2f9b60ffdb7f122c61c,22,50),(0x1bc186a0543201f62ec2,22,51),(0x6bac2eec944bbeecf726,22,58),(0x23b098d5fb4b35852410,24,47),(0x492cb00d9d1beb7296c4,24,59),(0x29651388b31cff0319f8,24,60),(0x1d4d7e8a9ead02f48442,24,61),(0x77eb211640000c7e3eca,25,49),(0x30055ebcfb83bb5f0f1,29,47),(0x26bb04cf619b78828fb8,29,51),(0x9cff26d7e1f68fe3dc4b,29,56),(0x6b30ae40fef63acbac13,29,57),(0x6fb0a9529ebe273a4c4c,29,58),(0x46f9c142090d14ab89d9,29,60),(0xdd864253e72882023e,31,40),(0x86c2c74d03c51e118f6,31,44),(0x4fdd213ee2f304ebd02c,31,50),(0x1266548c8ae96cf3d592,31,58),(0x3e9bfae1946d89186360,32,60),(0x2dd3844f70ee58fdcfbe,33,60),(0x3c89afeff019a63df7f0,34,46),(0xb5c80ae59583191c7c8a,34,50),(0x1a6693ab8c4918973b84,34,51),(0x24d869fce45f5199c6092,34,56),(0x16d6cfde151f250cd9426,34,57),(0xcbd3b81211ad25199b84,35,46),(0x60621a922e47c938320a,35,50),(0xa7be262cd91a1d133d2,36,38),(0x7af8e4c65069c714110,36,40),(0xf83e54a2fc2fc9698402,36,46),(0x189ac1a07c214c4387996,36,54),(0xcf7b02fb25c41765cc4c,36,56),(0x19207c1e97ff9a8524d2a,36,57),(0x1475de5a44373b246bbb,38,45),(0x6d4ad57291e8288fef6,40,46),(0x73a86e5cb4b35a60113,40,50),(0x687ab9962710b7e4869,40,53),(0x1228183614d6490b6e0b,40,55),(0xf52c17a6433899c925d,40,56),(0x7796d61b265024889e7,40,57),(0xf760dbef67d5e1f090f,40,61),(0x68bb1782d59179d5daab,43,43),(0x4f1a3b3d503a550db1de,43,48),(0x68d90b4b981b40595141,43,50),(0x7575febc66f11edd6e8c,44,44),(0x226b31df142f069a99e8,44,51),(0x13f635bdd6779d702fbcb,44,54),(0x1f3abfaeaa6531f4e92c,45,45),(0x199eca0ce903e46e47df,45,49),(0x538b5bac8b05c3c5925d,45,53),(0x62b4d2226de34205a321,45,56),(0x13043af32d10a12cb3dbc,45,57),(0xe26e9b31d9153e47b693,45,58),(0xc6d85e914cedd8b0cd20,46,51),(0xd5eeb9aa9fe5442686a1,46,52),(0xcd73b025bebc9010259d,47,49),(0x9fc7ff5babe9faf0289d,47,54),(0x5c1eb84bf6d39df4129e,47,56),(0x8e5945159f61ea7af03e,49,52),(0x3a17918c6354d6dc4bf7,49,59),(0x9e7d174aa0ef07c9530a,50,50),(0x4ec444fe14daf2f14865,50,55),(0x572de30e1f571d03944f,51,52),(0x15304c26b360f27500ad,52,52),(0x12a7c37307065bc7d16c,52,54),(0x4fe9b16acabec9403163,55,60),(0x5ef730965be62d5429a,56,61),(0x6833c7f634ce2fa3e5ee,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3488

namespace W113Vega13.C00.N3491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,58283,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x2a129,0x10210101100,[.raw 2 0x3df775f 25 0x13e020a3c053b0534052f052b0a24061d0219020d1e0c1415]⟩,⟨2,0x1b42c,0x110101011201,[.raw 2 0x35ddd7d 29 0x53e37391437143519340f332d2e012814230221022008195a19013b02]⟩,⟨2,9104,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13e020534052f052b1423041d02190212020d0a0c0f13]⟩,⟨2,0x2f659,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,36889,0x110101011200,[.raw 2 0x35ddd7f 8 0x13902013b020004]⟩,⟨2,59351,0x1002010100110,[.raw 2 0x1ff77d7 27 0x13b02053e1e3c0f390f360530052d012814230a1d021614033217]⟩,⟨2,20594,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b020537052e052d0128282432230621021d041c2813]⟩,⟨2,34698,0x1001010100210,[.raw 2 0x1f777f7 29 0x13b02053e37391437143519340f332d2e012814230221022008195a19]⟩,⟨2,0x2bfd0,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a020137020c04]⟩,⟨2,65532,0x112101011001,[.raw 2 0x35ddd7d 27 0x53e1e3c0f390f360530052d012814230a1d021614033217013b02]⟩,⟨2,6330,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,50917,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3491.length) := [(5272,0,0),(8609,0,1),(8700,0,2),(10200,0,3),(9568,0,4),(8287,0,5),(10288,0,6),(9146,0,7),(9452,0,8),(10210,0,9),(9192,0,10),(9722,0,11),(8960,0,12),(4634,1,1),(9861,1,2),(8791,1,3),(8709,1,4),(10118,1,5),(9037,1,6),(8559,1,7),(9685,1,8),(9183,1,9),(9269,1,10),(8991,1,11),(10123,1,12),(4939,2,2),(8542,2,3),(8894,2,4),(9585,2,5),(8760,2,6),(10438,2,7),(8966,2,8),(8482,2,9),(10116,2,10),(8908,2,11),(9162,2,12),(5303,3,3),(10246,3,4),(9472,3,5),(9632,3,6),(8774,3,7),(9117,3,8),(10060,3,9),(8244,3,10),(9810,3,11),(8946,3,12),(0x10958b,3,35),(89863,3,38),(51777,3,40),(0x28dd50,3,46),(0x12ffea,3,48),(0x1d956,3,49),(0x113886,3,51),(0x38929f,3,58),(4754,4,4),(9093,4,5),(9870,4,6),(7954,4,7),(9936,4,8),(10372,4,9),(8712,4,10),(9606,4,11),(9844,4,12),(4304,5,5),(8897,5,6),(10249,5,7),(9314,5,8),(9170,5,9),(10393,5,10),(9045,5,11),(9293,5,12),(4916,6,6),(9336,6,7),(9238,6,8),(9592,6,9),(8898,6,10),(9738,6,11),(8836,6,12),(4448,7,7),(9282,7,8),(9268,7,9),(9844,7,10),(8520,7,11),(10126,7,12),(4672,8,8),(9097,8,9),(8836,8,10),(9706,8,11),(9062,8,12),(4792,9,9),(8436,9,10),(9934,9,11),(8648,9,12),(4822,10,10),(8818,10,11),(9386,10,12),(4834,11,11),(9490,11,12),(4432,12,12),(36434,13,45),(14084,13,60),(0x1d21d,13,61),(78324,13,62),(57794,18,57),(0x5bc40,24,61),(0x64ac0,25,51),(0x7d06b,25,60),(0x318a7,25,61),(0x9bfbb,25,62),(0x21792,29,52),(0x4d8eb,31,61),(0x22b24,33,61),(0x152ee1,34,57),(0x2ebb9d,35,36),(0x82ab5,35,46),(0x6fd6d,35,48),(0x2104cb,35,52),(0xd0ff0,35,55),(0x1e3aeb,35,57),(0xfe0d6,35,60),(41968,36,40),(0x6813a,36,43),(0xff8ac,36,46),(0xa7003,36,48),(0x457ce,36,56),(0x37c48b,36,57),(0x35e63,36,60),(30697,40,46),(16387,40,48),(48249,40,54),(21229,40,55),(42583,40,57),(24598,40,60),(0x5410c,43,43),(0x64785,43,47),(0x443e4,43,48),(0xeb822,44,57),(0x6b996,45,49),(30543,45,51),(0x9930d,45,54),(0x61478,45,57),(0x67ce7,45,58),(0x4d77f,47,48),(0xe05dd,48,52),(0x184b5a,48,60),(0x311c0,49,52),(0x817ef,49,60),(0x301d9,50,59),(0x29d5a,51,53),(0xd58b9,51,54),(0xa5940,51,58),(0x397b0,52,54),(10761,52,61),(70715,53,61),(0x7f06c,54,60),(0x9e861,54,61),(0x224b3,56,62),(0x1d241,57,61),(0x715e5,58,62),(0x6ad92,59,59),(0x994c4,59,62),(0x1d652e,60,61),(0xbdcf8,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1093,![0,28,-17,0,28,-19,-10,40,-13,-17,3,12,-30]),(1033,![40,-28,11,-4,-21,-7,21,25,-18,1,19,-11,-15]),(64071,![2,2,2,0,-4,-1,-3,1,0,2,-3,2,-1]),(640,![19,-6,1,-19,12,40,-7,-5,-16,-19,-31,3,-9]),(2475,![12,6,-6,-40,-1,-20,14,-10,20,-10,-1,12,4]),(2135,![37,-18,-36,40,31,-21,25,-25,7,33,-33,24,-11])]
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
theorem conclusion : AffineWireTree.Solves t3491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3491

namespace W113Vega13.C00.N3493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xcda8c4d3e1a8504a645d334,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b02013c0130012c06]⟩,⟨2,0x17b381fe8748aeacf751464,0x110101011201,[.raw 2 0x35ddd7d 29 0x53f2d390f37143514340a33282e012814230421022006195019013b02]⟩,⟨2,0x6fa6cfa1574a97c518bc5a4,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b020537052e052d0128282432230621021d041c2813]⟩,⟨2,0x51c39f94c05f02038ad8308,0x110101011200,[.raw 2 0x35ddd7f 8 0x13902013b020004]⟩,⟨2,0xed91e7354ae87e997562cc,0x110101000210,[.raw 2 0x35ddff7 31 0x13d02413f413c1e3941363c2e012801be23161a181918180a0e020d019619]⟩,⟨2,0x7e2e9c3d725baf86276c744,0x2000110101100,[.raw 2 0x3fd775f 10 0x13f02013e0130012c06]⟩,⟨2,0x462a26af51b961035da3c2e,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13f02322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x9d531adf65fc800003fbff6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13f02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9393c2730f0387c33e28c6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6610bfae5d098423397e28,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13f020404012c02]⟩,⟨2,0x7e52223d99827eaeaee7356,0x110201000110,[.raw 2 0x35fdfd7 29 0x13d02283f0a3c0a360a2e01281e220c1d041a0a190418020d28032d19]⟩,⟨2,0xc0ced71ae39f4a5cd2fc16,0x1010210100100,[.raw 2 0x1df77df 8 0x13202013c020104]⟩,⟨2,0x2d4804f7419646311355ef0,0x110210000110,[.raw 2 0x35f7fd7 27 0x13a02193f283e3c3705360f311430052d01280219041706164b17]⟩,⟨2,0x409c9650fac941f7411790a,0x1001010111201,[.raw 2 0x1f7757d 31 0x413f413c1e3941363c2e012801be23161a181918180a0e020d019619013d02]⟩,⟨2,0x768574c219507be7978754,0x2101001010011,[.raw 2 0x377ddf5 10 0x13e02013f0130012c06]⟩,⟨2,0x118b2774a165ad789bae334,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13e02013f0130022c012b08]⟩,⟨2,0x225aeb7fc7017ff45599578,0x112101011001,[.raw 2 0x35ddd7d 10 0x13c0130012c06013b02]⟩,⟨2,0xb0a06ecc57b3b7241c195c,0x102101011001,[.raw 2 0x37ddd7d 10 0x13c02013b0130012c06]⟩,⟨2,0xeefee9bbf5d5c4f6326f2a,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13602013c0224022306]⟩,⟨2,0x3a1afa0a3e633b3c849208,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013f020404]⟩,⟨2,0x165edfbe8747cf7fe7e8918,0x1001011000211,[.raw 2 0x1f75ff5 14 0x13f013e0135060130012c012b06]⟩,⟨2,0x127fdb6e978585f7af99acc,0x1011011000211,[.raw 2 0x1d75ff5 29 0x193f193e05391e362d3505310f30142d01280a230819040e4119012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3493.length) := [(0xe38157a1a9e6711b2a030b6,3,38),(0x2029f3b5ab7174faea99218,3,40),(0xca3f15cd4f6109381aa15ec,13,13),(0x2ef2dabd65f539d82a02b74,13,45),(0x63f8c723fd75d055a792238,14,25),(0x55dbbea5e6c5b3a8eb4b408,15,35),(0x184f7376d0d41580d0ac262,15,43),(0x5ef69da554a0cd88d0a60c2,15,63),(0x10f49b95eab2ed4649dce4a6,16,57),(0xcef6b8aab3c610258acad42,17,62),(0xebcc84ed0204d1e4bdcaf8,18,26),(0xbb56529c1b8f8a50d44014,18,29),(0x25f96b9d5ce3d3439455ed8,18,46),(0x6b292570bb25b22ae049d72,18,48),(0x205880cd84a46343a86b208,21,58),(0x32211d730bb2eca331d33fc,22,25),(0x58c6687e15a974d0ac79d18,22,26),(0xe679fc4d96e4cf40348fb14,24,34),(0x22622d5af2f039a28a1180,25,38),(0x618eb558571ee2c9a7f324,25,39),(0x74bf4df64a61577988b590,26,26),(0x16598aa3eb7709e9ba68efda,26,43),(0x28076f5933c423ab60c1312,26,47),(0x154f345094705c1c081854de,26,51),(0xe123021fa4baa223f45fa88,26,63),(0x2bd3d563439232d8d6c2520,27,35),(0xb957669c6428c432c9e53b0,28,29),(0x104c23a3f889ea23fa3bc64,29,29),(0x1595e30b376e29a5988d86c,29,39),(0x1b69db7e98cd5146ace048,29,40),(0x236dfd16daddccc28d9802e,29,56),(0x86f40c2ab0ece3c3260dbc,30,57),(0xcce84bcb5065fe3c00d0bc,31,32),(0x7d21168ffaa69494f20f198,31,45),(0x4de3a88856d7448e3f1fd40,31,51),(0x445b936e420a202dce0ac94,32,33),(0x181688a1c6682b9b32b650dc,32,36),(0x6b9a25ccddc87a063155442,32,43),(0x12fb07cd3bf01388c0726b20,33,35),(0x1afd0d61249d4ca02d6a48e,33,62),(0xb501a4004d4620b993dff64,35,38),(0x325e54c3b437408db1ae9f2,35,40),(0x8e093c5900d68e2fb1c9b80,35,41),(0x73ced711f2aa4e221439970,35,42),(0x225a90c199a62a747190bae,36,38),(0x3a70125b14f0be872b4c48,38,44),(0x5e3f8b95b6cbabf2db3c3dc,38,63),(0x1fc6fdf14f65f83e5e2779d,39,45),(0x1f5c3dcfc60c0293977dd6a,39,54),(0x22385619516f5cbb6f6ba4b,39,58),(0x18a7ba2745bb3a182f26777,39,62),(0x1aa1f80ca673d650383928,40,40),(0x163ec0766eac1f510c4872e,40,46),(0x8b0a50f00d0875a48cc11f,40,48),(0xf15e41c31db5966e38cb10,40,54),(0x231b0092517485622bb7139,40,55),(0x11063a8f2be5b2936a3c9f9,40,60),(0x9391c56220fcde127cd20f,41,53),(0x1d1f16624446c6249d6895d,41,54),(0x218172728c1442ef9195b00,41,56),(0x33a566a25e2f1aa1391f126,41,57),(0x33981408b9f454620cec389,41,60),(0x35e9aec1b508eaed83879b1,41,63),(0x21b234bbe6238d7bcc972d6,42,46),(0x45affea513019d7489db3a,42,50),(0x1c6290964699b9078c035de,42,54),(0x247d1183f9a58e44a6a137,42,61),(0x55113547f6665ad817ef3aa,42,63),(0x12ec5649a545a31185ecef0,43,48),(0x212f6c50cc28f6ebe01397c1,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3493

namespace W113Vega13.C00.N3494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4c155b1,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x2dd90d7,0x121001010011,[.raw 2 0x377ddf5 8 0x13f020132020304]⟩,⟨2,0x218fd42,0x110101010021,[.raw 2 0x35dddfd 8 0x13f022404012f02]⟩,⟨2,0x3adf1c9,0x110101011021,[.raw 2 0x35ddd7d 10 0x13f0224020306013b02]⟩,⟨2,0x219b8a9,0x110101011201,[.raw 2 0x35ddd7d 27 0x3c391437143519340a330530322e01281e23041f08195f17013b02]⟩,⟨2,0x9a01902,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a020137020c04]⟩,⟨2,0x441eb78,0x110210001110,[.raw 2 0x35f7f57 12 0x13a020304013e0137013206]⟩,⟨2,0xb73cb27,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28e3d9a,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13e020132012c012b020308]⟩,⟨2,0x1eca86,0x121001011011,[.raw 2 0x377dd75 8 0x13f020304013202]⟩,⟨2,0x88bf815,0x1001010100120,[.raw 2 0x1f777df 10 0x13b02013f0224020306]⟩,⟨2,0x144abf1,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b02013c0130012c06]⟩,⟨2,0x1e68ef6,0x1001010100210,[.raw 2 0x1f777f7 27 0x13b023c391437143519340a330530322e01281e23041f08195f17]⟩,⟨2,0x1a85fb,0x2010110100100,[.raw 2 0x3dd77df 8 0x13202013e020304]⟩,⟨2,0x706ae,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013c013b013006]⟩,⟨2,0x1ebd35a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c013b013006012c02]⟩,⟨2,0x253d104,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3494.length) := [(0x20c42,0,0),(0x417eb,0,1),(0x41bc1,0,2),(0x417ce,0,3),(0x413b5,0,4),(0x41b00,0,5),(0x41754,0,6),(0x416ee,0,7),(0x4170c,0,8),(0x4178d,0,9),(0x416d6,0,10),(0x415b9,0,11),(0x419ee,0,12),(0x20ba2,1,1),(0x4149c,1,2),(0x4183d,1,3),(0x41ad4,1,4),(0x41631,1,5),(0x4190d,1,6),(0x41971,1,7),(0x418fd,1,8),(0x4187c,1,9),(0x41897,1,10),(0x41930,1,11),(0x4141f,1,12),(0x20c75,2,2),(0x41839,2,3),(0x41624,2,4),(0x41709,2,5),(0x41bb5,2,6),(0x412e9,2,7),(0x419bf,2,8),(0x41af4,2,9),(0x4165d,2,10),(0x4188c,2,11),(0x414b5,2,12),(0x20be8,3,3),(0x417cb,3,4),(0x417e8,3,5),(0x417f6,3,6),(0x417e0,3,7),(0x417d4,3,8),(0x417e9,3,9),(0x417de,3,10),(0x417dd,3,11),(0x417f8,3,12),(0x7603838,3,38),(0x47ce8f6e,3,46),(0x10b0d746,3,51),(0x34fba707,3,60),(0x20cfe,4,4),(0x4182b,4,5),(0x415ff,4,6),(0x41bc3,4,7),(0x41717,4,8),(0x41674,4,9),(0x4192b,4,10),(0x417e2,4,11),(0x41881,4,12),(0x20a46,5,5),(0x41a3c,5,6),(0x41434,5,7),(0x41934,5,8),(0x41b2b,5,9),(0x4171a,5,10),(0x41a0d,5,11),(0x416cc,5,12),(0x209d4,6,6),(0x418b8,6,7),(0x41620,6,8),(0x413f9,6,9),(0x418c4,6,10),(0x41659,6,11),(0x41f28,6,12),(0x20d73,7,7),(0x418a2,7,8),(0x419ed,7,9),(0x4184a,7,10),(0x41a43,7,11),(0x41390,7,12),(0x20b7c,8,8),(0x4163d,8,9),(0x41826,8,10),(0x416fd,8,11),(0x41a82,8,12),(0x2099f,9,9),(0x41933,9,10),(0x415f6,9,11),(0x41de1,9,12),(0x20bd3,10,10),(0x41869,10,11),(0x41622,10,12),(0x20b3d,11,11),(0x41923,11,12),(0x20839,12,12),(0x88b3ef6,12,45),(0x25af2c8c,12,61),(0x8a88654,13,61),(0xa8ac6,20,45),(0x8f001e0,24,45),(0x11b94050,24,61),(0xa431d9,25,40),(0x3a162f6,25,44),(0x6aa86f0,25,50),(0x121d0521,25,51),(0x17e61cf,25,60),(0x1096717b,25,61),(0x1045441,29,60),(0xac8132,31,45),(0x40073664,35,36),(0x3d281ce2,35,43),(0x4b76e183,35,46),(0x13144189,35,47),(0x39d00722,35,48),(0x44c3f827,35,52),(0x722ff11,35,53),(0xa87f1301,35,57),(0x73565171,35,59),(0x1391f4f,36,38),(0x1ea9fe48,36,43),(0x621595f7,36,46),(0x49cf3d95,36,50),(0x5b086fa8,36,51),(0x414820b4,36,56),(0x123f88eb8,36,57),(0x6ba7c20,36,61),(0x81443f,39,46),(0x1191f30,40,46),(0x1b3a3e2,40,48),(0x36e61d,40,53),(0x2f2fa74,40,54),(0x19375cb,40,57),(0x34ee540,43,43),(0x1c4d9c51,43,48),(0x12d90cf,44,53),(0x3cd55bce,44,57),(0x1ef8d96b,45,45),(0x1a8ed36a,45,51),(0x6355dd0,45,54),(0x42e3f306,45,58),(0x3aaabab,46,47),(0x6ec5c1b,46,52),(0x10c2e62c,47,51),(0x270be3e,48,52),(0x614e5c67,48,60),(0x10449966,49,61),(0x41de9e17,50,55),(0x3e343b5c,50,59),(0x33fccae,50,61),(0x1d8d56b1,51,53),(0x3b62d263,51,54),(0xc1cc65e,51,58),(0x599484d,52,57),(0x42ced20e,54,61),(0xd5a5b29,57,60),(0x1fa7aa2,57,62),(0x2d19ee9,58,58),(0xddf81e9,58,62),(0x6dbd527c,60,62),(0x86f0837,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x71caf,![29,-19,36,0,-40,21,12,-31,1,6,-15,-15,2]),(0x127122,![5,-6,-19,0,4,-20,30,-18,12,37,-11,13,-40]),(0x218c44,![1,22,-9,0,2,-10,-15,40,-4,-6,-2,1,-32]),(0xedf46,![2,18,-4,0,15,-40,-27,-2,-3,-2,8,24,39]),(0x6c503,![39,-34,-40,0,35,-33,28,-14,19,10,6,23,-33])]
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
theorem conclusion : AffineWireTree.Solves t3494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3494

namespace W113Vega13.C00.N3495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x20a0132229e6cd67fb0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x1780dc6b9fb1e3d7fc2,0x110201001110,[.raw 2 0x35fdf57 29 0x12d022d3d0f3c053b0f3a05370a342332052b0a1d0619021802132d19]⟩,⟨2,0x86d8e9422779fce40c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013d02]⟩,⟨2,0x1120f28f65814cecea4,0x110121000110,[.raw 2 0x35ddfd7 8 0x13a020604013d02]⟩,⟨2,0x1ed34eafd880591b922,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe5c2c273bdd25bbfce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xeb3cf60343d06f6708,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13d013b0139022408012c02]⟩,⟨2,0xd3511d9d03ac16425c,0x1001020111001,[.raw 2 0x1f7f57d 8 0x13d02013a020604]⟩,⟨2,0x51f3440324c9a7a146,0x1001010112001,[.raw 2 0x1f775fd 6 0x13d02012d02]⟩,⟨2,0x9adabfd708291b5f8a,0x110101011201,[.raw 2 0x35ddd7d 27 0x143d28390537193519341e2e01280a241423082104205017013b02]⟩,⟨2,0x23a095e702ca9897f1c,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b020537052e052d0128282432230621021d041c2813]⟩,⟨2,0x1b69d7eba697c7c7cb8,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13b02013c020a04]⟩,⟨2,0xd5ff5aff8baa33b3f4,0x1001010100210,[.raw 2 0x1f777f7 27 0x13b02143d28390537193519341e2e01280a241423082104205017]⟩,⟨2,0x24d4ab4b63262e8704e,0x1010210101100,[.raw 2 0x1df775f 21 0x1320203040a3c053a0534052f052b061d0419140f]⟩,⟨2,0x143057e8bd2ec3ec938,0x112101011001,[.raw 2 0x35ddd7d 8 0x13c020a04013b02]⟩,⟨2,0x3250924dbbdce6d8c0,0x110210000110,[.raw 2 0x35f7fd7 8 0x13a020137020c04]⟩,⟨2,0x1149a55d1688a54a16e,0x110120000110,[.raw 2 0x35dffd7 8 0x13a02013d020604]⟩,⟨2,0x198f6b00296db91d022,0x101201010011,[.raw 2 0x377ddf5 21 0xa3c053a0534052f052b061d0419140f0132020304]⟩,⟨2,0xa628e430304d038a4c,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132020304053c0534052f052c0a2b1e23061d04191411]⟩,⟨2,0x36a74be4c045a81364,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x30075baffa4a4a770c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013d013b0139022408]⟩,⟨2,0x4287fe93e84174e7de,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x99cb92a24776ceb6b8,0x1001201111001,[.raw 2 0x1f7d57d 8 0x137020c04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3495.length) := [(0x536b11ad475dec31e7a,13,45),(0x2b1677100eb6d24e61e,13,51),(0x383e07f5f8b52d82812,14,52),(0x5a4105c841ee966e2fa,15,61),(0xeac3650fba716b653a,16,51),(0x6f5a6666aafbed908b4,16,57),(0x6666c00e03376162fc,16,61),(0x247c5ba60a1f0bc8c40,18,57),(0x46c0d245c95ccf7aba6,21,60),(0x7067f9e97e36f2f844,22,52),(0x4035f73d9b59f3c9354,23,35),(0xbc16b707a04a13c0488,24,35),(0x4a8d69938a69d2247ac,24,47),(0xa54f0eb0a2cb4fa0ac,24,61),(0x4e898e34432d79942bc,25,35),(0x2bf4037d5c0cb3a631c,25,43),(0x5b6af2709b844bcc940,25,49),(0x11b718edac3be4b2a48,25,60),(0x89bbb887abb3e039c4,26,43),(0x15e544f019f7b80793c,26,51),(0x2f6a597bf563c9b568,27,35),(0x91af4838b23cc63ef4,29,44),(0xcbfd088eca7619fc5c,29,57),(0xde60cd82756111faa74,29,60),(0x4d8ec3f6f558ed0cc92,31,50),(0x68e817090612b90dc44,32,36),(0x408fe18f3a6f8bb9f52,32,52),(0x9ce8c76cea488ecd7c8,33,35),(0x2ea3b59f797c5f01294,33,43),(0x1b05e98e5424ef2a62e,34,43),(0x18fc39f77f105755807a,34,56),(0xd93a00005c89bbb39ce,34,57),(0x6981d3f702151bbafc,35,42),(0x22ff8080f81cf71ed04,35,46),(0xe0a85377daeadfbdad4,35,50),(0x21e988cbfc5ccd9f3fe,35,52),(0x1a28ff3e7f36fe1da76,36,38),(0x1d3ff6707ae67eca6072,36,46),(0x12b3a6d1e800f6038a7c,36,56),(0x429fdd23ad5de494fc,39,45),(0x72ffeb670169cf9fd,39,57),(0x18aa2753d9ea7969de,39,59),(0x1632b8a7a6762e20a,40,44),(0x644ac6aae0b4b6bc86,40,50),(0x212c8efa6a098845c48,40,57),(0xf1a9f4b62f60e64813,40,61),(0x270548009898c40126,41,60),(0x5e437eebb0b502a1a49,43,43),(0x2bb364c165c487abab1,43,48),(0x2472a201a592b5f40ce,43,51),(0x858874cb1c6079c1cca,44,44),(0x560c7f66f0d0b55fd6a,44,50),(0x9e742c828f817738073,44,53),(0x1e68864118df8405369,45,45),(0x125bd7247101a88dd19e,45,57),(0x18cfe635d225da5dc9e8,45,58),(0x1a63ccd58f84be9bbfc,46,52),(0xac5112a9a2ff7b091af,47,49),(0x4605d03655916cc217d,48,60),(0xfd0c0f379dbaf170699,50,50),(0x26b140ff9507ecbf526,50,52),(0x1e696478ca53c4a76ec,50,53),(0x5fae36dc8823ac9ef8d,50,55),(0x9112fe460a4fea4ae66,51,51),(0x2dd707e9b4578d9201f,51,61),(0x62f3c25bd076efe1405,52,52),(0x23726bb4f9adb42ab2c,59,59),(0x318aebd07ed042ad016,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3495

namespace W113Vega13.C00.N3499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x64bf13d457af856b0,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13c02053a0534052f052b1423021d0413040d1411]⟩,⟨2,0x115735312d2f5f38c,0x110110200100,[.raw 2 0x35d7fdf 12 0x132012c012b06013a020104]⟩,⟨2,0x26bcb0a21ebb3799c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xaedb41c501f2b488,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x143391296723ef05c,0x100100111200,[.raw 2 0x37df57f 29 0x12b020a3a05390f361935053305320f31052f02190417020e020d2d19]⟩,⟨2,0x38ce63273a1a38a48,0x110102000110,[.raw 2 0x35dffd7 8 0x13d02013a020704]⟩,⟨2,0x10619a0af011b5de0,0x110101000210,[.raw 2 0x35ddff7 25 0x13d02053c0a3a05360533052e052c0a2b04190418020e0f15]⟩,⟨2,0xdd3494ca93e59378,0x1110010001211,[.raw 2 0x15f7f75 25 0x133020f3d0f3c0f3a0f380536052b0a22021d061902181415]⟩,⟨2,0x3b057feae3b9c6b2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3499.length) := [(0x17a702268c4455cba,3,38),(0xd8d517a10d9f9c1c,13,25),(0xcc9bcd205b23e0932,13,59),(0x3d69f4af793fff8e4,16,43),(0x4818659fd4e55d76c,18,43),(0x61caef2f8a05353b0,18,54),(0x15ace1482ef07b934,18,56),(0x8a7d899c93e118166,19,43),(0x18f74f0b7ad21d670,19,47),(0xc715355a18c21fa6c,19,58),(0x27104e28177f307c,22,43),(0x6ba3a3018c299a484,22,59),(0x2044187dca7f0a80e,23,58),(0xa89741bb64e6f446,23,61),(0xa47c5cad519c84aa8,24,34),(0x221774913349421a,24,40),(0x4390c4d66baed1e00,24,58),(0xa6c13e3b9a23ff6d2,24,61),(0x56ecbff4fd4515078,25,35),(0x2a8f86581e54b7d62,26,47),(0x10e30f58ee44e6bf2,29,46),(0x9b9403b91ef099920,29,52),(0x121343cf702673b80,29,53),(0x11481b9fd38def856,29,55),(0x393487c9d81bb612c,29,56),(0x2d8646816e387b558,29,58),(0x10a59fa190a7372d58,29,59),(0x6b363237b8accce8c,31,58),(0x71651547eef359874,32,59),(0x531d01f4f755382a8,33,58),(0x5a34f8f6e98717bf98,34,36),(0x171c5ef4a1438df8ae,34,43),(0x224ac47fbe09d42966,34,53),(0xb198a1ce5de59efc2,34,54),(0x1ab4749160a722ac2c,34,56),(0xff87d7d7563f02e00,34,60),(0x1863f87e14772830ec,35,36),(0x3a32ef578284422330,35,59),(0xfadb2566f6bce590,36,39),(0xa381a344b0dc84e,36,40),(0xe54f3415c1239ebde,36,49),(0x167452940208ba9d7c,36,51),(0xde999e8bb21db7f,38,59),(0xdf99b9d4e8e46ec9,39,54),(0x7fb654a4e1b5bd81,39,56),(0x1106df39200782af9,39,58),(0x9019c1f84016cb97,40,46),(0x35f4bdbd881e03a2,40,54),(0x2c6e2ed2f0da0a6f,40,56),(0xe83237b2565fa801,40,60),(0x1118af0ecad013fb1,41,58),(0x888880083c782717,42,61),(0xc2f1ceffb1a0a48cd,43,47),(0x65ad0d6019b1dd31,43,48),(0x9a4c850838a3fea8d,43,52),(0x3ece58358908f1758,43,54),(0x470340d40aac33e49,44,53),(0x3c2a83b6913baa59c,44,54),(0xe1d234051206b616f,44,59),(0xc04fd7db1153e209,45,57),(0x2912be8a487157e818,45,60),(0x4802244e71a4bea55,46,46),(0xb8004f42b89842086,46,54),(0x5b3228e6a2ef9921c,46,60),(0x710543db35076abd1,47,47),(0x10e036e6e4e0012f6f,47,51),(0xa5e2bd88c729c814e,47,52),(0x618fe1f851dca0c3b,48,48),(0xad4630d9092e612e4,48,60),(0xf7bb2bfb55cb143b,49,56),(0x428c7474de8c69375,50,61),(0x1587e9f61155b52e33,51,52),(0x68030afea3807fb0f,51,56),(0x4929da44a55f6e136,52,58),(0x14ee64a05cf19e72c0,52,61),(0x75244b283eecc0a89,53,61),(0xacf7087c70eae6a80,54,54),(0x189f675ae687441d7a,54,60),(0x26d6759e9c8d88708,55,61),(0x12bc89a397fcea0679,56,61),(0x110e868fdb4d1ba0a4,57,59),(0x65c63c7071773bda,60,60),(0x3b3bb285cc167f193,60,61)]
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
theorem conclusion : AffineWireTree.Solves t3499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3499

namespace W113Vega13.C00.N3500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x64448,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13c02053a0534052f052b1423021d0413040d1411]⟩,⟨2,0x24c61,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x261af,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3ebe8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013d02]⟩,⟨2,25600,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13602013a012c012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3500.length) := [(3383,0,0),(6162,0,1),(6086,0,2),(5394,0,3),(5661,0,4),(5590,0,5),(5482,0,6),(5193,0,7),(5242,0,8),(5575,0,9),(5494,0,10),(6153,0,11),(5847,0,12),(3050,1,1),(5822,1,2),(5652,1,3),(5583,1,4),(5670,1,5),(5806,1,6),(5719,1,7),(5228,1,8),(5701,1,9),(5126,1,10),(6427,1,11),(5503,1,12),(2884,2,2),(5836,2,3),(5691,2,4),(5590,2,5),(5614,2,6),(5617,2,7),(5682,2,8),(5729,2,9),(5916,2,10),(5791,2,11),(5763,2,12),(2724,3,3),(5693,3,4),(5928,3,5),(5860,3,6),(5539,3,7),(5888,3,8),(5665,3,9),(5786,3,10),(5447,3,11),(5843,3,12),(2899,4,4),(5795,4,5),(5669,4,6),(5692,4,7),(5849,4,8),(5722,4,9),(5811,4,10),(5512,4,11),(5892,4,12),(2849,5,5),(5794,5,6),(6015,5,7),(5676,5,8),(5765,5,9),(5532,5,10),(5883,5,11),(5575,5,12),(2927,6,6),(5987,6,7),(5632,6,8),(5801,6,9),(5446,6,10),(5973,6,11),(5465,6,12),(2894,7,7),(5769,7,8),(5756,7,9),(5479,7,10),(5690,7,11),(5598,7,12),(3172,8,8),(5769,8,9),(6512,8,10),(4905,8,11),(6029,8,12),(2864,9,9),(5705,9,10),(5694,9,11),(5694,9,12),(3488,10,10),(4565,10,11),(6369,10,12),(3451,11,11),(5174,11,12),(2978,12,12),(0x1d3b5b,12,43),(24008,13,52),(0x47ae5,16,58),(0x40b3f,18,43),(0x6b9b7,18,54),(0x4c77d,18,56),(0x1a4a9,18,57),(51045,18,58),(32417,19,43),(0x41933,19,58),(0x1bf01,23,45),(0x4ee02,23,58),(0x19b2b,24,51),(0x2d62c,24,58),(82813,25,44),(0x534a7,25,45),(90584,27,45),(0x6ce3a,29,43),(0xa4074,29,45),(44588,29,47),(0x41c46,29,52),(3045,29,53),(589,29,55),(53091,29,56),(64657,30,45),(0x3b73a,31,45),(0xa77d0,32,45),(0x7aae64,34,36),(0x33110b,34,43),(0xc68a5,34,47),(0x256284,34,53),(0x306a64,34,56),(0x1fb542,34,58),(0x167bb4,34,60),(0x413d6d,34,61),(0x68d72,35,52),(0x3f6b01,35,59),(0x284970,35,61),(23449,36,39),(0x5ffd0c,36,43),(0x49e222,36,44),(0x574398,36,49),(0xc9682,36,51),(0x3282d3,36,58),(0x199e5,37,45),(51568,39,46),(319,39,53),(7444,39,57),(5017,39,61),(21394,40,46),(7268,40,54),(28883,40,57),(13697,41,45),(37196,43,43),(0x3227ff,43,47),(0x4cc1f,43,49),(0x55de6,43,52),(0x4f055,43,58),(0x6121c,44,45),(0x298202,44,47),(0xe442d,44,56),(0x5c2a8,45,53),(0x7352a,45,60),(0xc9d9e,47,47),(0x3c1a92,47,49),(0x37ae0,47,52),(0x1c3972,47,58),(0xa9e5c,48,59),(0xcc8c5,48,60),(0x4d8bf,48,61),(0x6259d,50,58),(0x365fc,51,52),(0x6f28e,51,54),(0x4fb7b,51,56),(0x362f6,51,57),(0x1ea7c,52,54),(0xcdf09,52,58),(0x3bc56,54,54),(0x1d3bd7,54,59),(0xb7ca9,54,60),(0x55be3,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38632,![2,-4,3,0,-3,-1,-1,-1,3,4,2,-3,-2]),(106,![3,-40,31,-2,-12,-32,23,21,-11,-9,-26,33,37]),(1191,![17,22,1,-6,-6,3,7,1,-28,-1,-38,40,-17]),(1389,![40,8,17,-6,0,-14,-16,-22,-6,-6,16,-2,12]),(2568,![17,-6,-16,40,8,-22,-12,28,-2,7,11,12,-11])]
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
theorem conclusion : AffineWireTree.Solves t3500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3500

namespace W113Vega13.C00.N3502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5ae81,0x110102000110,[.raw 2 0x35dffd7 8 0x13d02013a020704]⟩,⟨2,77971,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,78407,0x101201011011,[.raw 2 0x377dd75 10 0x13c013b013706013202]⟩,⟨2,43458,0x210110101100,[.raw 2 0x3dd775f 14 0x13b013a0132012c012b0a013c02]⟩,⟨2,4777,0x100100111200,[.raw 2 0x37df57f 29 0x12b020a3a05390f361935053305320f31052f02190417020e020d2d19]⟩,⟨2,48343,0x2010110101100,[.raw 2 0x3dd775f 10 0x13b013a013206013c02]⟩,⟨2,58264,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13c02013b013a0132012c012b0a]⟩,⟨2,0x199c5,0x2101001010011,[.raw 2 0x377ddf5 10 0x13c02013b013a013206]⟩,⟨2,84846,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,58000,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13602013a012c012b022408]⟩,⟨2,68681,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3502.length) := [(1524,0,0),(3327,0,1),(2589,0,2),(2612,0,3),(2308,0,4),(1955,0,5),(2909,0,6),(2703,0,7),(3047,0,8),(4038,0,9),(1663,0,10),(3015,0,11),(2284,0,12),(1219,1,1),(428,1,2),(2843,1,3),(2871,1,4),(1284,1,5),(3446,1,6),(4556,1,7),(3266,1,8),(5419,1,9),(2184,1,10),(4038,1,11),(371,1,12),(1258,2,2),(2653,2,3),(3181,2,4),(1968,2,5),(2190,2,6),(3310,2,7),(5346,2,8),(3603,2,9),(3058,2,10),(1622,2,11),(2479,2,12),(1220,3,3),(2730,3,4),(3039,3,5),(2519,3,6),(2853,3,7),(2399,3,8),(2708,3,9),(2553,3,10),(2683,3,11),(2894,3,12),(0x1338a0,3,44),(0x41773,3,58),(0x85ac5,3,59),(1426,4,4),(3315,4,5),(2737,4,6),(2145,4,7),(2141,4,8),(1504,4,9),(3195,4,10),(2529,4,11),(3444,4,12),(2220,5,5),(1822,5,6),(4126,5,7),(2413,5,8),(1308,5,9),(3688,5,10),(2564,5,11),(3079,5,12),(2530,6,6),(1396,6,7),(2006,6,8),(2253,6,9),(3288,6,10),(4280,6,11),(1697,6,12),(1596,7,7),(476,7,8),(2199,7,9),(1970,7,10),(2604,7,11),(3725,7,12),(0x743e3,7,59),(1805,8,8),(2128,8,9),(2168,8,10),(996,8,11),(4371,8,12),(2567,9,9),(531,9,10),(2671,9,11),(2452,9,12),(1940,10,10),(2706,10,11),(3633,10,12),(2305,11,11),(1575,11,12),(1464,12,12),(0x1f42c,13,58),(0x20557,16,43),(6823,16,58),(57205,24,44),(0x20639,24,59),(31926,25,40),(0x9d50f,25,44),(0x3c0b6,25,51),(0x86d52,25,58),(0x75b51,25,61),(0x2408b,29,44),(0x2beb0,29,50),(0x5fad1,29,51),(0x53eee,29,56),(0xe4fd2,29,58),(0x38c9d,31,61),(0x42cf2,33,44),(0x60220,34,36),(0x30a537,34,43),(0x46a324,34,53),(0x1dfa51,34,58),(0x2d91a7,35,36),(0xee099,35,43),(0x30f61,35,47),(0x297a3d,35,59),(47755,36,39),(0x21d0a,36,40),(0x406bd0,36,43),(0x3c30f,36,44),(0x5f65e,36,51),(0x7a6db,36,54),(97792,36,61),(34953,40,43),(22560,40,46),(10405,40,53),(5368,40,57),(49660,40,58),(0x1028d8,43,45),(0xa4c43,43,48),(36141,43,51),(0x1ef8e0,43,60),(0x6abcb,43,61),(0xa6cbe,44,46),(13797,44,54),(0x1b7c6,44,57),(0x26a3c5,44,59),(0x125afb,44,60),(49252,45,46),(0x258aa,45,51),(0xa8f4a,46,50),(0x45b3a,46,52),(0x14a741,46,59),(0x22d48,46,61),(0x5d530,47,51),(0x6e642,47,58),(0x55383,48,50),(0x70629,48,51),(0x1651b5,50,59),(0x1149b6,51,60),(63470,51,61),(0xabc12,52,54),(0x2a1fb,52,61),(52411,53,59),(0x191dca,53,61),(38772,56,60),(0x9955f,56,61),(0x49a37,57,59),(0xe2fb7,58,59),(62490,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79,![21,11,19,-4,-21,-17,-11,-13,30,34,-40,-8,-4]),(290,![7,35,40,-5,-12,13,-7,-38,-29,-31,-1,-13,28]),(1921,![15,4,5,40,-3,-19,2,-2,1,-3,16,2,-6]),(476,![12,7,22,0,-3,-40,-10,-13,29,40,-13,-28,4]),(1096,![20,-40,-27,0,19,-11,-3,22,19,9,36,-6,-31]),(269,![14,35,-31,2,-8,-23,28,12,-26,38,-19,40,-36]),(770,![0,4,-8,6,-3,19,-40,40,-11,19,-17,-11,7])]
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
theorem conclusion : AffineWireTree.Solves t3502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3502

namespace W113Vega13.C00.N3504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x5ec52e8ea2cbb32fafe0290,0x2101001010011,[.raw 2 0x377ddf5 10 0x13c02013b013a013206]⟩,⟨2,0x444a0e0da48c9430a4b22c,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13c02013b013a0132012c012b0a]⟩,⟨2,0x58212977def7895612d8d0,0x101201011011,[.raw 2 0x377dd75 10 0x13c013b013706013202]⟩,⟨2,0x15dabe9b5b05a414b57e7b6,0x100100111200,[.raw 2 0x37df57f 29 0x12b02193a14363c350f330a322331052f021904180617020e060d5a19]⟩,⟨2,0x3b309d99444f50da7890d24,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x124a5f0bfa4f4fae5d126d0,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3a0a32052d0a2c021d0419021602100f11]⟩,⟨2,0xa07319b0ae00910313b124,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc3950b91c5c64ddb07cbe0,0x110101010201,[.raw 2 0x35dddfd 35 0x1c83e783a01b4394b382d370a355a34019b32642e022812202e1d321902bb1b012f02]⟩,⟨2,0x96126943fa7648fea90e94,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013d02]⟩,⟨2,0x378e88953381dcaddb74262,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013d013c0132012c012b0a]⟩,⟨2,0x2ef15a8f3afdd156f080c2c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13d02012d02]⟩,⟨2,0xdc0eca7753532d9c484606,0x1001010111002,[.raw 2 0x1f7757f 23 0x13d02143e053a0a370f340a320f2d0220061d02152313]⟩,⟨2,0x237292883052a98d80a68fc,0x110101000112,[.raw 2 0x35ddfd7 23 0x143e053a0a370f340a320f2d0220061d02152313013d02]⟩,⟨2,0x2488200c1a721468b32a54,0x110101210001,[.raw 2 0x35dddfd 31 0x143e0f3a0538053705340f32052b01283224322306200e1d02192d1b012f02]⟩,⟨2,0x1543d6a426808a7cb72cd7e,0x110101011200,[.raw 2 0x35ddd7f 14 0x13902013e013c01370132012f0a]⟩,⟨2,0x100180fbe794d3a71254aaa,0x110010000211,[.raw 2 0x35f7ff5 30 0x13e023c3a1e381e371e311e30232d01270a210c1924180c150c11019619]⟩,⟨2,0x55e07eaa824c33f4371012,0x210110101100,[.raw 2 0x3dd775f 14 0x13b013a0132012c012b0a013c02]⟩,⟨2,0xe36475ebb3545bcc96a97c,0x1010210100100,[.raw 2 0x1df77df 10 0x13202013c013b013706]⟩,⟨2,0x10e412d80b71d3bb5c69918,0x2010110101100,[.raw 2 0x3dd775f 10 0x13b013a013206013c02]⟩,⟨2,0x266eab0ecf82dc437424722,0x110010000112,[.raw 2 0x35f7fd7 21 0x13e020a3a053705340530021d0417021402121911]⟩,⟨2,0x4fc7e74e0a24c7f1e1eaabc,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f02143e0f3a0538053705340f32052b01283224322306200e1d02192d1b]⟩,⟨2,0x45f5329ad57fa2813cfa74,0x1001010101210,[.raw 2 0x1f77777 35 0x12f0201c83e783a01b4394b382d370a355a34019b32642e022812202e1d321902bb1b]⟩,⟨2,0xa374f3927bb96e90f5daf2,0x101001011211,[.raw 2 0x377dd75 27 0xf3e053c0f3b1e3a0f380f2d052c052b021d061a02191917013202]⟩,⟨2,0x135b60b2a3af4e7e7b0d9ae,0x1101001010012,[.raw 2 0x177ddf7 14 0x13c02013e013b013a013701320a]⟩,⟨2,0x1cb0b9e21f5e27dc1f5d606,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02013c0137013206]⟩,⟨2,0x18f7a34001fd359d5728f6a,0x1110010000112,[.raw 2 0x15f7fd7 13 0x13e013c013301320209013702]⟩,⟨2,0x303ebab83bcd2eb2bb1f5e,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa3a0a32052d0a2c021d0419021602100f11012b02]⟩,⟨2,0x65aa22d104dc70c47121b2,0x10110101102,[.raw 2 0x3dd775f 14 0x13e013b013a013701320a013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3504.length) := [(0x43aba02a0b4685587a857f6,14,62),(0x29c3ebdc1d0f67407c73108,16,43),(0xd796e9e58fc24be241cb3e,16,62),(0x573e4f440613b28a9cca29e,17,60),(0x59cfd9c547d2e7f19716e8c,18,43),(0x6ca706b35df90be075b2c74,18,48),(0x31e783db1be271726f912c,18,60),(0x241c64fd8fea0c42c281712,19,43),(0xdffd6a1e32dc185ef252c4,20,20),(0x14e2600c2f6e4b110f564c46,20,50),(0x4b3b9c571a02f2a31d6ec7c,20,54),(0x3e470de572482ea61061bf8,22,24),(0x5d47b31f8bd1f405a430eda,22,61),(0x350265de0953e8e498e5b30,23,29),(0x52281353c6e01f79943748c,24,34),(0x943979e165a00eadb7ebae4,24,35),(0x65f56c737e75110f8d60752,24,50),(0x16fcf8d21c70353bdadd6d8,24,58),(0x129a37bf2462219df8d99a4,25,28),(0x1152dcdc53bfc24e21f21c8,25,39),(0x778d1976b1c581ba7634a1c,25,44),(0xc480b86fddfd2d3a32453c,26,58),(0x684fde1879c769b99fa18d0,26,62),(0x109b1d8aab68b9e6747ace8,27,50),(0x227b270893f32a6129794ec,27,58),(0x1ffa153b1fc4d04bf36f2f8,29,29),(0x63d50c5982aecec30c53aa,29,38),(0xa6fd26c5ed2664f640327e,29,39),(0x670bce9edea43286c44cda,29,40),(0x4812b79c975b4f90e4fc86,29,42),(0x1c73ff13eb84434d659e63e,29,49),(0x1ad96c6d01615ed1bc8422,29,50),(0x7353a92ab227c0db21f9d26,29,53),(0x294c14a9d47a82191c7706c,31,48),(0x21cbde05ca425cebed05b7c,31,50),(0x635464b61da6c7129c04bc,32,32),(0xbe8ded190c648bd02b132cc,32,43),(0x4287b0288af86580f5c6636,33,49),(0x168beaffcf767679987dea82,33,62),(0xca9b711d73ffc3f3e52994,35,38),(0x2b52bbb48ebfd4a2f8bba88,36,38),(0x24f5172486203895b63d790,36,40),(0x1d85db4467d4fb4fc8f39fe,36,42),(0x15cc2df38c5a7247d1bb709,38,45),(0x11122ed99c35d221a55ec81,39,45),(0xce9c758dfbb386de6bde05,39,47),(0x3398a0dce26873804df9b7,39,59),(0x128320068a0aa22d43f65e6,39,62),(0x7f127e82f3d02204d28c64,40,48),(0x13cfa323fba581238efc3ef,40,53),(0x696d48d95f1d728341a3a0,40,55),(0x2388ed230d622cec2b8e0b5,40,57),(0x1be36b157517584800f03a,40,58),(0x2c9bf95f10ef8716cb15c13,40,61),(0x157226c17808e1df3015806,41,56),(0x1bfd2e88564ad354fd33ea,41,57),(0x2fc5ea9aeedf31e47c1d746,41,58),(0x15b2f1b57394faaf7fe2c7e,41,62),(0x7ed9add665f150cb93c38,42,48),(0x1230c300cf1708d45105864,42,62),(0xe467cec85786206fc01ef2,43,48),(0x803943c3807ad2829c2f690,51,51),(0x6f063cddbe0dcf1c4e8328f,52,60),(0xb94e9267feebe2368bcffc6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3504

namespace W113Vega13.C00.N3505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2cf3f0f,0x210110101100,[.raw 2 0x3dd775f 14 0x13b013a0132012c012b0a013c02]⟩,⟨2,0x4c9618b,0x100100111200,[.raw 2 0x37df57f 29 0x12b02193a14363c350f330a322331052f021904180617020e060d5a19]⟩,⟨2,0x5f73e8e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0136012b06012c02]⟩,⟨2,0xdecdef9,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013d02]⟩,⟨2,0x26f8576,0x110101001210,[.raw 2 0x35ddf77 27 0x12d02193d0f380f36053505340f320a2e0f2b14230819020e2317]⟩,⟨2,0x3014aa1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb4865b,0x1001010112001,[.raw 2 0x1f775fd 6 0x13d02012d02]⟩,⟨2,0x163273e,0x1001010110201,[.raw 2 0x1f775fd 27 0x193d0f380f36053505340f320a2e0f2b14230819020e2317012d02]⟩,⟨2,0x8522c78,0x2010110101100,[.raw 2 0x3dd775f 10 0x13b013a013206013c02]⟩,⟨2,0x16dfca6,0x2101001010011,[.raw 2 0x377ddf5 10 0x13c02013b013a013206]⟩,⟨2,0x4740c5b,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13c02013b013a0132012c012b0a]⟩,⟨2,0x28dd9e,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013e02]⟩,⟨2,0x204c4a7,0x101201011011,[.raw 2 0x377dd75 10 0x13c013b013706013202]⟩,⟨2,0x77dc54b,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13602013e012c012b06]⟩,⟨2,0xb5f126,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3505.length) := [(29298,0,0),(60092,0,1),(61364,0,2),(60801,0,3),(59787,0,4),(60647,0,5),(60872,0,6),(58265,0,7),(61860,0,8),(58820,0,9),(60206,0,10),(60445,0,11),(59668,0,12),(30062,1,1),(60064,1,2),(60105,1,3),(60131,1,4),(59645,1,5),(60132,1,6),(60283,1,7),(60712,1,8),(61018,1,9),(59656,1,10),(60003,1,11),(60238,1,12),(29969,2,2),(59873,2,3),(60607,2,4),(59428,2,5),(59857,2,6),(60419,2,7),(59610,2,8),(60454,2,9),(60146,2,10),(60469,2,11),(60330,2,12),(29839,3,3),(60254,3,4),(60443,3,5),(59508,3,6),(61188,3,7),(59079,3,8),(60663,3,9),(60285,3,10),(59452,3,11),(60867,3,12),(0x148c2fd6,3,50),(29943,4,4),(60319,4,5),(60148,4,6),(59698,4,7),(60817,4,8),(60177,4,9),(60019,4,10),(59894,4,11),(60279,4,12),(29846,5,5),(60112,5,6),(60825,5,7),(60510,5,8),(60896,5,9),(60707,5,10),(59958,5,11),(59550,5,12),(29668,6,6),(61346,6,7),(59343,6,8),(61313,6,9),(59940,6,10),(59225,6,11),(61115,6,12),(29483,7,7),(61607,7,8),(58961,7,9),(60439,7,10),(60796,7,11),(58815,7,12),(28431,8,8),(59784,8,9),(60304,8,10),(60377,8,11),(61362,8,12),(28996,9,9),(60078,9,10),(61915,9,11),(59418,9,12),(30572,10,10),(59253,10,11),(59962,10,12),(29397,11,11),(61589,11,12),(29541,12,12),(0x528a66fe,12,43),(0x1257d1b1,24,34),(0x792131,24,45),(0x188e9036,25,44),(0x263aecaa,25,45),(0x1e3f481,25,50),(0x2287552,29,43),(0x6520b21,29,51),(0x7d294c1,29,52),(0x15f40a61,29,58),(0x72752d6,31,45),(0x1d7e6db,31,60),(0xd588486,33,50),(0x5f51afde,34,36),(0xafce0837,34,43),(0x20537ebd,34,47),(0x1061390d2,34,53),(0x258b1f4d,34,57),(0x3ec49b5b,34,58),(0x799fc98c,35,36),(0x8a83fa85,35,59),(0x34a833d,36,39),(0x305831c,36,40),(0xd746b706,36,43),(0x69d8e89b,36,44),(0x9cb6f47a,36,45),(0x279aa132,36,46),(0xae98e1ca,36,50),(0x5ae65ed7,36,58),(0xba90dc,39,47),(0x1bd7d45,39,59),(0x179d2fc,40,53),(0xe7b200,40,61),(0x30eda056,43,60),(0x553d3eac,43,61),(0x48dcd1e4,43,62),(0x1c8e875e,44,48),(0xa22a7f0,44,60),(0x60a42f5,45,49),(0x6bb9fe,45,51),(0x51315528,45,53),(0x26752b2b,45,54),(0x3cc27532,45,57),(0x10822564,45,59),(0x9fa557f,46,46),(0x8b6035ac,46,59),(0x53a357c5,46,61),(0x62fcd6a,46,62),(0x820c644,47,47),(0x338ceb54,47,51),(0x56b6666,47,54),(0x2521483e,48,50),(0x6814163,48,51),(0x30e0d569,50,53),(0x1727a42,50,55),(0x4134c5da,50,59),(0x7f70dad9,50,61),(0x53a1b8f,51,54),(0x72d9ae,51,57),(0x33e2f475,51,60),(0x102d5081,52,54),(0x1750107f,52,58),(0x186bc148,54,57),(0x1ca8e148,54,58),(0x3f77653,56,59),(0x414dfdf2,58,59),(0x1a9dcb5a,58,60),(0x6570272e,58,61),(0x33f7ad10,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55894,![2,-11,0,6,-11,-14,-4,-2,40,36,-12,-15,-7]),(0x5f696,![2,16,25,-15,-1,-10,-4,-25,-1,1,-40,15,29]),(0x71693,![27,-31,40,-8,6,5,-22,-32,16,-26,37,-33,17]),(0x20e6dd,![37,-3,-11,-24,6,-5,-30,40,-37,34,-3,-27,32]),(0xdda54,![4,25,7,-10,-2,17,2,-7,-40,-27,-16,25,11]),(0x12170a,![26,-1,-40,11,16,-22,12,23,-19,1,17,32,-35])]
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
theorem conclusion : AffineWireTree.Solves t3505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3505

namespace W113Vega13.C00.N3506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2315f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38453,0x100100111200,[.raw 2 0x37df57f 29 0x12b02193a14363c350f330a322331052f021904180617020e060d5a19]⟩,⟨2,85363,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,17360,0x110101010201,[.raw 2 0x35dddfd 21 0x13b013901380136012e012c042402230211012f02]⟩,⟨2,87753,0x110102001110,[.raw 2 0x35dff57 8 0x12d02013b020704]⟩,⟨2,34947,0x110101210001,[.raw 2 0x35dddfd 34 0x1fa3b19327d2e01fa2c192b0429012804a624642301c8225a20141d039019012f02]⟩,⟨2,31966,0x110110201100,[.raw 2 0x35d7f5f 14 0x132012c012b020308013b020104]⟩,⟨2,72549,0x110110201110,[.raw 2 0x35d7f57 10 0x12d0222020706013b02]⟩,⟨2,0x1dd55,0x1001010101210,[.raw 2 0x1f77777 21 0x12f02013b013901380136012e012c042402230211]⟩,⟨2,0x191c8,0x1001010201110,[.raw 2 0x1f77f57 34 0x12f0201fa3b19327d2e01fa2c192b0429012804a624642301c8225a20141d039019]⟩,⟨2,39407,0x1001012110001,[.raw 2 0x1f775fd 8 0x13b020704012d02]⟩,⟨2,48582,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132020304053a0534052f0a2c0f2b1423061d04191411]⟩,⟨2,54696,0x110112001110,[.raw 2 0x35d7f57 8 0x12d020704013b02]⟩,⟨2,4405,0x110110001112,[.raw 2 0x35d7f57 12 0x12f012e012c022408013b02]⟩,⟨2,21784,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,39785,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,3944,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa3a0a32052d0a2c021d0419021602100f11012b02]⟩,⟨2,50243,0x101001210011,[.raw 2 0x377ddf5 23 0x53a0534052f0a2c0f2b1423061d041914110132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3506.length) := [(1389,0,0),(2948,0,1),(3418,0,2),(3188,0,3),(2468,0,4),(2447,0,5),(1670,0,6),(2319,0,7),(1947,0,8),(860,0,9),(2855,0,10),(2752,0,11),(3678,0,12),(1535,1,1),(2612,1,2),(1962,1,3),(2496,1,4),(2335,1,5),(2412,1,6),(2479,1,7),(2297,1,8),(2444,1,9),(1785,1,10),(2410,1,11),(2406,1,12),(195,2,2),(2734,2,3),(4100,2,4),(2113,2,5),(3406,2,6),(2515,2,7),(1577,2,8),(3320,2,9),(1465,2,10),(3158,2,11),(2622,2,12),(2152,3,3),(2488,3,4),(2789,3,5),(2104,3,6),(2661,3,7),(1693,3,8),(918,3,9),(3469,3,10),(2614,3,11),(3402,3,12),(0xeeafe,3,46),(0x44b8a4,3,50),(0x131c2c,3,51),(698,4,4),(2733,4,5),(1668,4,6),(2543,4,7),(2831,4,8),(1378,4,9),(2949,4,10),(2020,4,11),(2574,4,12),(1158,5,5),(2903,5,6),(2188,5,7),(2265,5,8),(2918,5,9),(2328,5,10),(2603,5,11),(2507,5,12),(713,6,6),(3129,6,7),(3087,6,8),(1474,6,9),(3687,6,10),(2124,6,11),(2460,6,12),(834,7,7),(2374,7,8),(3229,7,9),(2004,7,10),(2529,7,11),(2505,7,12),(1466,8,8),(3886,8,9),(2018,8,10),(2603,8,11),(1863,8,12),(1221,9,9),(3391,9,10),(1888,9,11),(1732,9,12),(1226,10,10),(2663,10,11),(2257,10,12),(1160,11,11),(2464,11,12),(1300,12,12),(0x101deb,12,59),(0x1f3d4,13,51),(75870,18,59),(0x77d2a,24,34),(1101,24,40),(938,25,40),(0x34c5e,25,44),(43030,25,50),(43463,25,51),(33694,29,43),(27754,29,50),(0x31612,31,45),(66634,33,51),(0x15ef0e,34,43),(0xed142,34,50),(0x23db01,34,56),(0x4070f,34,57),(0x238769,35,36),(0x87767,35,46),(30634,35,51),(0x1f8a8b,36,43),(0x22be1e,36,44),(0x2b2843,36,46),(0x15f195,36,50),(0xbc0d9,36,56),(0x26446d,36,57),(0x3e7d64,36,59),(33826,40,46),(12159,40,53),(31315,40,57),(14860,40,58),(5633,40,59),(0x13864c,43,45),(0x7a9bc,43,46),(0x108b5c,43,51),(0x1160bd,43,58),(0x11f773,43,59),(0x15d53b,44,46),(0x71a3e,44,53),(0x97da6,44,54),(0x209a2,44,56),(0x2a76d,44,57),(0x297bf,45,45),(0x4fcc5,45,46),(0xd1542,45,51),(6795,45,52),(0x180959,45,56),(0x1987b,45,57),(0x490ef,46,58),(0x3d12b,47,50),(0x9026b,48,50),(0x6b6d0,48,51),(0x3cf89,49,59),(26465,50,54),(0x291f9,50,55),(0x44a53,50,58),(0x570cf,51,51),(57192,51,57),(0x8b51d,52,54),(0x24da3,52,59),(0x3d284,56,59),(0x4dd67,58,58),(0x62543,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(246,![22,-32,13,18,-32,12,19,4,6,10,10,-27,-40]),(22994,![2,4,4,0,-2,-1,2,-4,0,-3,-3,-2,1]),(594,![3,40,6,-35,18,-14,-21,-4,0,-10,-36,16,20]),(321,![11,-3,-33,-9,17,10,-16,40,0,-14,10,3,-12]),(260,![30,2,7,40,9,0,-5,-5,-27,-36,3,8,27]),(16705,![2,0,-4,1,3,-1,3,-1,-2,3,-3,1,0]),(1774,![18,-3,-40,11,30,-12,34,-14,-17,34,-27,12,-5])]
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
theorem conclusion : AffineWireTree.Solves t3506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3506

namespace W113Vega13.C00.N3507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc0be941,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb03b1b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd7926c3,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13901380130020308012c02]⟩,⟨2,0x18a2cf3,0x110100211100,[.raw 2 0x35dfd5f 12 0x130012c012b060139020604]⟩,⟨2,0x754cec3,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,0xb35d91f,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020139020404]⟩,⟨2,0x5457596,0x110201001110,[.raw 2 0x35fdf57 35 0x12d0206b93902933802933204f12e09291028039024501d01be1901dc183c17099717]⟩,⟨2,0x2dce407,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3ee0a6d,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x1404602,0x101001211011,[.raw 2 0x377dd75 23 0x53905380534052c0a2b1e23061d04193c031413013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3507.length) := [(0x5d8a4,0,0),(0xbb02f,0,1),(0xbb1c8,0,2),(0xbb09a,0,3),(0xbaf95,0,4),(0xbb074,0,5),(0xbb107,0,6),(0xbafd4,0,7),(0xbb15e,0,8),(0xbb127,0,9),(0xbafe5,0,10),(0xbaf61,0,11),(0xbb089,0,12),(0x5d917,1,1),(0xbaf82,1,2),(0xbb056,1,3),(0xbb1d1,1,4),(0xbb0a8,1,5),(0xbb07a,1,6),(0xbb17c,1,7),(0xbaf5c,1,8),(0xbb011,1,9),(0xbb18c,1,10),(0xbb232,1,11),(0xbb049,1,12),(0x5d8e1,2,2),(0xbb06a,2,3),(0xbaf14,2,4),(0xbb0b8,2,5),(0xbb17f,2,6),(0xbafee,2,7),(0xbb19e,2,8),(0xbb172,2,9),(0xbaff4,2,10),(0xbae61,2,11),(0xbb02e,2,12),(0x2b3e6d6a,2,45),(0x5d861,3,3),(0xbb0c0,3,4),(0xbb0ca,3,5),(0xbb0a7,3,6),(0xbb0c0,3,7),(0xbb0be,3,8),(0xbb09c,3,9),(0xbb0aa,3,10),(0xbb0b5,3,11),(0x1cbcb0300,3,12),(0x537a3671,3,24),(0x199b4984,3,29),(0x1dad72b,3,40),(0x5f3da325,3,43),(0x19c565e96,3,46),(0x155230f0,3,47),(0xca27c321,3,48),(0x9dbb910d,3,56),(0x145a15e77,3,57),(0x5d939,4,4),(0xbb0d3,4,5),(0xbaff8,4,6),(0xbb1da,4,7),(0xbaf63,4,8),(0xbafd4,4,9),(0xbb1cf,4,10),(0xbb2e6,4,11),(0xbb0be,4,12),(0x5d80d,5,5),(0xbb069,5,6),(0xbb060,5,7),(0xbb0b7,5,8),(0xbb093,5,9),(0xbb006,5,10),(0xbb15f,5,11),(0xbb218,5,12),(0x5d871,6,6),(0xbb00f,6,7),(0xbb0ff,6,8),(0xbb0ea,6,9),(0xbb020,6,10),(0xbb000,6,11),(0xbb0aa,6,12),(0x275ef75d,6,45),(0x5d87d,7,7),(0xbaff4,7,8),(0xbb010,7,9),(0xbb0d6,7,10),(0xbb269,7,11),(0xbb184,7,12),(0x5d8de,8,8),(0xbb155,8,9),(0xbafe4,8,10),(0xbaee9,8,11),(0xbb09a,8,12),(0x5d883,9,9),(0xbb017,9,10),(0xbaf9c,9,11),(0xbb0b2,9,12),(0x5d84f,10,10),(0xbb2a6,10,11),(0xbb1f9,10,12),(0x4d85c624,10,36),(0x5d97f,11,11),(0xbaf78,11,12),(0x5d6f9,12,12),(0x1624999d,12,54),(0x3284292,13,46),(0xbf8a17,17,45),(0x48443a9,18,24),(0x2dd265,24,40),(0x1c58e3bf,24,45),(0x21cf5c8d,24,50),(0x1ae49cc,24,56),(0x26e18685,24,57),(0xcb7aeba,25,29),(0x18e1367,25,40),(0x124ee6f,25,48),(0x1826e70b,25,57),(0x8d6a4e3,26,45),(0x9308e26,28,36),(0x3aeb280,29,32),(0x14c9160d,29,35),(0x27a5d2f4,29,36),(0x6fdd130,29,44),(0x4db9805,29,55),(0x243da028,31,45),(0x217df61,31,46),(0x1ccc7b0e,32,45),(0x167b1ff7,32,57),(0x3406953,33,45),(0x7be93b2a,35,36),(0x465ca894,35,43),(0x47a15190,35,48),(0x545d1305,35,57),(0x1c97f59,36,40),(0xa0779186,36,43),(0x367040c0,36,46),(0x660d37f0,36,48),(0x2d60fea7,36,50),(0x332a1d6b,36,56),(0x201f8c4,40,46),(0x1a218b6,40,53),(0x29a7e6ef,43,43),(0x183c21c6,43,47),(0x9c1e1f14,43,48),(0x1775cff8,43,50),(0xbde649c,43,51),(0x6161184a,43,57),(0x3b2b582b,44,46),(0x1d211bc9,45,45),(0xe6b2b82,45,52),(0x230776bd,45,55),(0x1759a3e9,45,56),(0x37e84e1b,46,50),(0x12e8c29c,46,51),(0x2b9e2f42,46,54),(0x52c6e549,46,56),(0x40266f5,48,48),(0x25d8caf5,48,52),(0x5a5cce55,48,53),(0x11f94b41,48,55),(0x2c06d6b0,48,57),(0x28b649a0,49,54),(0xb263965,50,53),(0x11b4eddc,50,55),(0x1c5c0d3,51,54),(0x6d76d40b,51,57),(0x5c5db8a4,52,57),(0xcd9ab7ec,53,57),(0x34975e9c,56,56),(0x7a4b3e14,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x134b58,![0,3,6,0,1,-20,-2,-13,2,-1,-20,19,40]),(0xbde28,![19,-24,28,0,-32,-2,11,-20,24,15,-20,-40,-1])]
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
theorem conclusion : AffineWireTree.Solves t3507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3507

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3507 : AffineWireTree.Solves t3507 goal := N3507.conclusion
theorem solve3506 : AffineWireTree.Solves t3506 goal := N3506.conclusion
theorem solve3505 : AffineWireTree.Solves t3505 goal := N3505.conclusion
theorem solve3504 : AffineWireTree.Solves t3504 goal := N3504.conclusion
theorem solve3503 : AffineWireTree.Solves t3503 goal := AffineWireTree.combine t3503 l3503 goal solve3504 solve3505
theorem solve3502 : AffineWireTree.Solves t3502 goal := N3502.conclusion
theorem solve3501 : AffineWireTree.Solves t3501 goal := AffineWireTree.combine t3501 l3501 goal solve3502 solve3503
theorem solve3500 : AffineWireTree.Solves t3500 goal := N3500.conclusion
theorem solve3499 : AffineWireTree.Solves t3499 goal := N3499.conclusion
theorem solve3498 : AffineWireTree.Solves t3498 goal := AffineWireTree.combine t3498 l3498 goal solve3499 solve3500
theorem solve3497 : AffineWireTree.Solves t3497 goal := AffineWireTree.combine t3497 l3497 goal solve3498 solve3501
theorem solve3496 : AffineWireTree.Solves t3496 goal := AffineWireTree.combine t3496 l3496 goal solve3497 solve3506
theorem solve3495 : AffineWireTree.Solves t3495 goal := N3495.conclusion
theorem solve3494 : AffineWireTree.Solves t3494 goal := N3494.conclusion
theorem solve3493 : AffineWireTree.Solves t3493 goal := N3493.conclusion
theorem solve3492 : AffineWireTree.Solves t3492 goal := AffineWireTree.combine t3492 l3492 goal solve3493 solve3494
theorem solve3491 : AffineWireTree.Solves t3491 goal := N3491.conclusion
theorem solve3490 : AffineWireTree.Solves t3490 goal := AffineWireTree.combine t3490 l3490 goal solve3491 solve3492
theorem solve3489 : AffineWireTree.Solves t3489 goal := AffineWireTree.combine t3489 l3489 goal solve3490 solve3495
theorem solve3488 : AffineWireTree.Solves t3488 goal := N3488.conclusion
theorem solve3487 : AffineWireTree.Solves t3487 goal := N3487.conclusion
theorem solve3486 : AffineWireTree.Solves t3486 goal := N3486.conclusion
theorem solve3485 : AffineWireTree.Solves t3485 goal := AffineWireTree.combine t3485 l3485 goal solve3486 solve3487
theorem solve3484 : AffineWireTree.Solves t3484 goal := AffineWireTree.combine t3484 l3484 goal solve3485 solve3488
theorem solve3483 : AffineWireTree.Solves t3483 goal := AffineWireTree.combine t3483 l3483 goal solve3484 solve3489
theorem solve3482 : AffineWireTree.Solves t3482 goal := N3482.conclusion
theorem solve3481 : AffineWireTree.Solves t3481 goal := N3481.conclusion
theorem solve3480 : AffineWireTree.Solves t3480 goal := AffineWireTree.combine t3480 l3480 goal solve3481 solve3482
theorem solve3479 : AffineWireTree.Solves t3479 goal := AffineWireTree.combine t3479 l3479 goal solve3480 solve3483
theorem solve3478 : AffineWireTree.Solves t3478 goal := AffineWireTree.combine t3478 l3478 goal solve3479 solve3496
theorem solve3477 : AffineWireTree.Solves t3477 goal := AffineWireTree.combine t3477 l3477 goal solve3478 solve3507
theorem solve3476 : AffineWireTree.Solves t3476 goal := N3476.conclusion
theorem solve3475 : AffineWireTree.Solves t3475 goal := N3475.conclusion
theorem solve3474 : AffineWireTree.Solves t3474 goal := AffineWireTree.combine t3474 l3474 goal solve3475 solve3476
theorem solve3473 : AffineWireTree.Solves t3473 goal := N3473.conclusion
theorem solve3472 : AffineWireTree.Solves t3472 goal := N3472.conclusion
theorem solve3471 : AffineWireTree.Solves t3471 goal := N3471.conclusion
theorem solve3470 : AffineWireTree.Solves t3470 goal := AffineWireTree.combine t3470 l3470 goal solve3471 solve3472
theorem solve3469 : AffineWireTree.Solves t3469 goal := AffineWireTree.combine t3469 l3469 goal solve3470 solve3473
theorem solve3468 : AffineWireTree.Solves t3468 goal := N3468.conclusion
theorem solve3467 : AffineWireTree.Solves t3467 goal := AffineWireTree.combine t3467 l3467 goal solve3468 solve3469
theorem solve3466 : AffineWireTree.Solves t3466 goal := N3466.conclusion
theorem solve3465 : AffineWireTree.Solves t3465 goal := AffineWireTree.combine t3465 l3465 goal solve3466 solve3467
theorem solve3464 : AffineWireTree.Solves t3464 goal := AffineWireTree.combine t3464 l3464 goal solve3465 solve3474
theorem solve3463 : AffineWireTree.Solves t3463 goal := AffineWireTree.combine t3463 l3463 goal solve3464 solve3477
theorem solve3462 : AffineWireTree.Solves t3462 goal := N3462.conclusion
theorem solve3461 : AffineWireTree.Solves t3461 goal := N3461.conclusion
theorem solve3460 : AffineWireTree.Solves t3460 goal := AffineWireTree.combine t3460 l3460 goal solve3461 solve3462
theorem solve3459 : AffineWireTree.Solves t3459 goal := N3459.conclusion
theorem solve3458 : AffineWireTree.Solves t3458 goal := N3458.conclusion
theorem solve3457 : AffineWireTree.Solves t3457 goal := N3457.conclusion
theorem solve3456 : AffineWireTree.Solves t3456 goal := AffineWireTree.combine t3456 l3456 goal solve3457 solve3458
theorem solve3455 : AffineWireTree.Solves t3455 goal := AffineWireTree.combine t3455 l3455 goal solve3456 solve3459
theorem solve3454 : AffineWireTree.Solves t3454 goal := AffineWireTree.combine t3454 l3454 goal solve3455 solve3460
theorem solve3453 : AffineWireTree.Solves t3453 goal := N3453.conclusion
theorem solve3452 : AffineWireTree.Solves t3452 goal := N3452.conclusion
theorem solve3451 : AffineWireTree.Solves t3451 goal := AffineWireTree.combine t3451 l3451 goal solve3452 solve3453
theorem solve3450 : AffineWireTree.Solves t3450 goal := N3450.conclusion
theorem solve3449 : AffineWireTree.Solves t3449 goal := AffineWireTree.combine t3449 l3449 goal solve3450 solve3451
theorem solve3448 : AffineWireTree.Solves t3448 goal := N3448.conclusion
theorem solve3447 : AffineWireTree.Solves t3447 goal := N3447.conclusion
theorem solve3446 : AffineWireTree.Solves t3446 goal := AffineWireTree.combine t3446 l3446 goal solve3447 solve3448
theorem solve3445 : AffineWireTree.Solves t3445 goal := N3445.conclusion
theorem solve3444 : AffineWireTree.Solves t3444 goal := AffineWireTree.combine t3444 l3444 goal solve3445 solve3446
theorem solve3443 : AffineWireTree.Solves t3443 goal := AffineWireTree.combine t3443 l3443 goal solve3444 solve3449
theorem solve3442 : AffineWireTree.Solves t3442 goal := N3442.conclusion
theorem solve3441 : AffineWireTree.Solves t3441 goal := AffineWireTree.combine t3441 l3441 goal solve3442 solve3443
theorem solve3440 : AffineWireTree.Solves t3440 goal := AffineWireTree.combine t3440 l3440 goal solve3441 solve3454
theorem solve3439 : AffineWireTree.Solves t3439 goal := N3439.conclusion
theorem solve3438 : AffineWireTree.Solves t3438 goal := N3438.conclusion
theorem solve3437 : AffineWireTree.Solves t3437 goal := N3437.conclusion
theorem solve3436 : AffineWireTree.Solves t3436 goal := N3436.conclusion
theorem solve3435 : AffineWireTree.Solves t3435 goal := N3435.conclusion
theorem solve3434 : AffineWireTree.Solves t3434 goal := N3434.conclusion
theorem solve3433 : AffineWireTree.Solves t3433 goal := AffineWireTree.combine t3433 l3433 goal solve3434 solve3435
theorem solve3432 : AffineWireTree.Solves t3432 goal := N3432.conclusion
theorem solve3431 : AffineWireTree.Solves t3431 goal := AffineWireTree.combine t3431 l3431 goal solve3432 solve3433
theorem solve3430 : AffineWireTree.Solves t3430 goal := AffineWireTree.combine t3430 l3430 goal solve3431 solve3436
theorem solve3429 : AffineWireTree.Solves t3429 goal := AffineWireTree.combine t3429 l3429 goal solve3430 solve3437
theorem solve3428 : AffineWireTree.Solves t3428 goal := N3428.conclusion
theorem solve3427 : AffineWireTree.Solves t3427 goal := N3427.conclusion
theorem solve3426 : AffineWireTree.Solves t3426 goal := AffineWireTree.combine t3426 l3426 goal solve3427 solve3428
theorem solve3425 : AffineWireTree.Solves t3425 goal := AffineWireTree.combine t3425 l3425 goal solve3426 solve3429
theorem solve3424 : AffineWireTree.Solves t3424 goal := AffineWireTree.combine t3424 l3424 goal solve3425 solve3438
theorem solve3423 : AffineWireTree.Solves t3423 goal := AffineWireTree.combine t3423 l3423 goal solve3424 solve3439
theorem solve3422 : AffineWireTree.Solves t3422 goal := N3422.conclusion
theorem solve3421 : AffineWireTree.Solves t3421 goal := N3421.conclusion
theorem solve3420 : AffineWireTree.Solves t3420 goal := N3420.conclusion
theorem solve3419 : AffineWireTree.Solves t3419 goal := AffineWireTree.combine t3419 l3419 goal solve3420 solve3421
theorem solve3418 : AffineWireTree.Solves t3418 goal := AffineWireTree.combine t3418 l3418 goal solve3419 solve3422
theorem solve3417 : AffineWireTree.Solves t3417 goal := N3417.conclusion
theorem solve3416 : AffineWireTree.Solves t3416 goal := AffineWireTree.combine t3416 l3416 goal solve3417 solve3418
theorem solve3415 : AffineWireTree.Solves t3415 goal := AffineWireTree.combine t3415 l3415 goal solve3416 solve3423
theorem solve3414 : AffineWireTree.Solves t3414 goal := N3414.conclusion
theorem solve3413 : AffineWireTree.Solves t3413 goal := N3413.conclusion
theorem solve3412 : AffineWireTree.Solves t3412 goal := N3412.conclusion
theorem solve3411 : AffineWireTree.Solves t3411 goal := N3411.conclusion
theorem solve3410 : AffineWireTree.Solves t3410 goal := AffineWireTree.combine t3410 l3410 goal solve3411 solve3412
theorem solve3409 : AffineWireTree.Solves t3409 goal := AffineWireTree.combine t3409 l3409 goal solve3410 solve3413
theorem solve3408 : AffineWireTree.Solves t3408 goal := AffineWireTree.combine t3408 l3408 goal solve3409 solve3414
theorem solve3407 : AffineWireTree.Solves t3407 goal := AffineWireTree.combine t3407 l3407 goal solve3408 solve3415
theorem solve3406 : AffineWireTree.Solves t3406 goal := AffineWireTree.combine t3406 l3406 goal solve3407 solve3440
theorem solve3405 : AffineWireTree.Solves t3405 goal := AffineWireTree.combine t3405 l3405 goal solve3406 solve3463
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v3091 : Valid t3091 x := by
      refine push_valid 38 t3090 ⟨l3090, false⟩ x v3090 ?_
      change 0 ≤ evalLinear l3090 x
      rw [e3090]
      exact hpos 3357 (by decide)
    have e3091 : evalLinear l3091 x = signedMass w 4782 := eval_mask w 4782 l3091 (by decide +kernel)
    have v3092 : Valid t3092 x := by
      refine push_valid 38 t3091 ⟨l3091, false⟩ x v3091 ?_
      change 0 ≤ evalLinear l3091 x
      rw [e3091]
      exact hpos 4782 (by decide)
    have e3092 : evalLinear l3092 x = signedMass w 5436 := eval_mask w 5436 l3092 (by decide +kernel)
    have v3093 : Valid t3093 x := by
      refine push_valid 38 t3092 ⟨l3092, false⟩ x v3092 ?_
      change 0 ≤ evalLinear l3092 x
      rw [e3092]
      exact hpos 5436 (by decide)
    have e3093 : evalLinear l3093 x = signedMass w 7494 := eval_mask w 7494 l3093 (by decide +kernel)
    have v3094 : Valid t3094 x := by
      refine push_valid 38 t3093 ⟨l3093, false⟩ x v3093 ?_
      change 0 ≤ evalLinear l3093 x
      rw [e3093]
      exact hpos 7494 (by decide)
    have e3094 : evalLinear l3094 x = signedMass w 2651 := eval_mask w 2651 l3094 (by decide +kernel)
    have v3266 : Valid t3266 x := by
      refine push_valid 38 t3094 ⟨negLinear l3094, true⟩ x v3094 ?_
      change 0 < evalLinear (negLinear l3094) x
      rw [evalLinear_neg, e3094]
      exact neg_pos.mpr (hneg 2651 (by decide))
    have e3266 : evalLinear l3266 x = signedMass w 7311 := eval_mask w 7311 l3266 (by decide +kernel)
    have v3267 : Valid t3267 x := by
      refine push_valid 38 t3266 ⟨l3266, false⟩ x v3266 ?_
      change 0 ≤ evalLinear l3266 x
      rw [e3266]
      exact hpos 7311 (by decide)
    have e3267 : evalLinear l3267 x = signedMass w 1720 := eval_mask w 1720 l3267 (by decide +kernel)
    have v3403 : Valid t3403 x := by
      refine push_valid 38 t3267 ⟨negLinear l3267, true⟩ x v3267 ?_
      change 0 < evalLinear (negLinear l3267) x
      rw [evalLinear_neg, e3267]
      exact neg_pos.mpr (hneg 1720 (by decide))
    have e3403 : evalLinear l3403 x = signedMass w 1735 := eval_mask w 1735 l3403 (by decide +kernel)
    have v3404 : Valid t3404 x := by
      refine push_valid 38 t3403 ⟨l3403, false⟩ x v3403 ?_
      change 0 ≤ evalLinear l3403 x
      rw [e3403]
      exact hpos 1735 (by decide)
    have e3404 : evalLinear l3404 x = signedMass w 5767 := eval_mask w 5767 l3404 (by decide +kernel)
    have v3405 : Valid t3405 x := by
      refine push_valid 38 t3404 ⟨l3404, false⟩ x v3404 ?_
      change 0 ≤ evalLinear l3404 x
      rw [e3404]
      exact hpos 5767 (by decide)
    exact solve3405 x (fun j => hw.nonneg _) (weights_mass w hw) v3405
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
