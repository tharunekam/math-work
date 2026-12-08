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
def t3508 := AffineClosure.negative t3404 l3404
def l3508 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t3509 := AffineClosure.positive t3508 l3508
def l3509 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3510 := AffineClosure.positive t3509 l3509
def t3511 := AffineClosure.negative t3509 l3509
def l3511 : Linear 13 := ![1,-1,-1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t3512 := AffineClosure.positive t3511 l3511
def t3513 := AffineClosure.negative t3511 l3511
def l3513 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3514 := AffineClosure.positive t3513 l3513
def l3514 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3515 := AffineClosure.positive t3514 l3514
def t3516 := AffineClosure.negative t3514 l3514
def t3517 := AffineClosure.negative t3513 l3513
def t3518 := AffineClosure.negative t3508 l3508
def l3518 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3519 := AffineClosure.positive t3518 l3518
def l3519 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t3520 := AffineClosure.positive t3519 l3519
def l3520 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3521 := AffineClosure.positive t3520 l3520
def l3521 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3522 := AffineClosure.positive t3521 l3521
def t3523 := AffineClosure.negative t3521 l3521
def l3523 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3524 := AffineClosure.positive t3523 l3523
def t3525 := AffineClosure.negative t3523 l3523
def t3526 := AffineClosure.negative t3520 l3520
def t3527 := AffineClosure.negative t3519 l3519
def l3527 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3528 := AffineClosure.positive t3527 l3527
def t3529 := AffineClosure.negative t3527 l3527
def l3529 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3530 := AffineClosure.positive t3529 l3529
def l3530 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3531 := AffineClosure.positive t3530 l3530
def t3532 := AffineClosure.negative t3530 l3530
def t3533 := AffineClosure.negative t3529 l3529
def l3533 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3534 := AffineClosure.positive t3533 l3533
def t3535 := AffineClosure.negative t3533 l3533
def t3536 := AffineClosure.negative t3518 l3518
def l3536 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3537 := AffineClosure.positive t3536 l3536
def t3538 := AffineClosure.negative t3536 l3536
def l3538 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3539 := AffineClosure.positive t3538 l3538
def t3540 := AffineClosure.negative t3538 l3538
end W113Vega13.C00

namespace W113Vega13.C00.N3510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5ca32,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x1f12c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x3c844,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1da4a,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,54713,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,69276,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3510.length) := [(4816,0,0),(4806,0,1),(5751,0,2),(2936,0,3),(5795,0,4),(3935,0,5),(4770,0,6),(5964,0,7),(4864,0,8),(4288,0,9),(5898,0,10),(5766,0,11),(6720,0,12),(3506,1,1),(5997,1,2),(5588,1,3),(4345,1,4),(5319,1,5),(4350,1,6),(6870,1,7),(4556,1,8),(6928,1,9),(6378,1,10),(3942,1,11),(5598,1,12),(3437,2,2),(5334,2,3),(3953,2,4),(4972,2,5),(4436,2,6),(6171,2,7),(4237,2,8),(6296,2,9),(7195,2,10),(4726,2,11),(5989,2,12),(3807,3,3),(5578,3,4),(7410,3,5),(5453,3,6),(4602,3,7),(5737,3,8),(4839,3,9),(4734,3,10),(5673,3,11),(4560,3,12),(0xc4c41,3,13),(0x143a2f,3,43),(0x8a808,3,49),(0x1874ea,3,50),(3660,4,4),(6291,4,5),(6556,4,6),(4450,4,7),(6330,4,8),(4203,4,9),(3673,4,10),(6436,4,11),(4658,4,12),(4621,5,5),(5270,5,6),(4741,5,7),(4271,5,8),(4692,5,9),(4429,5,10),(4602,5,11),(3479,5,12),(3601,6,6),(4235,6,7),(7191,6,8),(5065,6,9),(4226,6,10),(6554,6,11),(5075,6,12),(3417,7,7),(4856,7,8),(6247,7,9),(6202,7,10),(4153,7,11),(6144,7,12),(3409,8,8),(5955,8,9),(4742,8,10),(6865,8,11),(5158,8,12),(3375,9,9),(5934,9,10),(4095,9,11),(6043,9,12),(3549,10,10),(4786,10,11),(6674,10,12),(3897,11,11),(5851,11,12),(3261,12,12),(0x137b10,12,24),(0x10962d,12,43),(24856,13,18),(36264,13,40),(0x369da,13,44),(0x6bc17,13,47),(0x102339,13,52),(0x1c694,13,55),(54657,14,56),(0x189dd,17,54),(0x38973,18,45),(20973,18,48),(0x2b834,18,50),(85487,18,53),(0x1969b,18,54),(12717,22,24),(0x1c146,24,29),(0xde85a,24,34),(0x160029,24,36),(0xa61a5,24,44),(0x39eb8,24,47),(0x34c0d,24,54),(0x2bb58,25,29),(0x37721,25,43),(0x65cc3,25,54),(0x2afaf,29,51),(30040,29,53),(0xba806,29,54),(649,32,40),(0x5b6c7,32,52),(0x8c19e,32,55),(0xb0d93,34,45),(0x22b19,34,50),(12552,34,53),(0x11249e,35,54),(0x20e5ed,35,55),(0x273539,35,56),(574,38,55),(252,40,45),(31821,40,48),(88152,40,53),(0x1650e4,43,47),(0x19437d,44,45),(0xa2c14,44,48),(0x23de4,44,50),(38947,44,51),(0x1f7e8,44,53),(0x88fcb,45,47),(83572,45,50),(0x3e916,45,52),(0x24aa45,46,54),(75809,46,56),(0x1c8526,47,48),(0x8b473,47,49),(83485,48,52),(0x1b5f28,48,54),(0x56810,48,55),(0x15fd40,49,55),(57553,50,50),(21623,50,52),(0x16f57b,50,54),(42946,50,55),(0x10aa58,50,56),(0x1cab0,51,55),(0x374fc,52,53),(0x18b456,52,56),(0x1ad6c2,53,54),(0xe07ef,53,55),(0x222b66,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(638,![40,-17,3,-7,12,28,-15,-6,-30,-31,3,4,-2]),(39333,![2,2,-3,2,3,-2,-2,4,-1,0,-3,1,0]),(183,![27,-19,-5,-40,13,-30,25,-11,27,-4,-10,11,13]),(88861,![4,-3,1,-3,0,2,3,-3,-2,-2,2,-1,0]),(1039,![37,10,-40,-6,32,-2,-5,27,-14,4,-24,-7,-17]),(22,![21,-13,-6,0,3,-38,1,-2,10,-12,8,40,20]),(3720,![1,4,1,-1,0,-2,2,-3,0,1,-2,0,-1]),(0x999f5,![2,2,2,-2,-2,-2,-2,2,-1,1,2,-2,1]),(1241,![40,-24,11,-4,1,-1,-1,-12,-4,-24,3,5,-3]),(16066,![2,4,-1,-2,2,-4,1,0,1,0,-4,2,0]),(1043,![24,-4,-35,25,16,-5,0,25,-40,26,9,11,-24]),(863,![32,32,35,-34,-39,-36,-35,37,-26,25,40,-31,29])]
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
theorem conclusion : AffineWireTree.Solves t3510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3510

namespace W113Vega13.C00.N3512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8b9559e0b6d6d3f2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x266bbbf9342de5ab8,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013802]⟩,⟨2,0x3d800b2e27880d268,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2950676ab83e83b18,0x1001010200110,[.raw 2 0x1f77fd7 25 0x138020a370f360534053001281e230621021d021c02161e15]⟩,⟨2,0x1e76e666aa54ab71c,0x1001010100210,[.raw 2 0x1f777f7 8 0x13802012e020604]⟩,⟨2,0x6008c498389eb33a0,0x110201001110,[.raw 2 0x35fdf57 17 0x12d020a39052e021d04190218020f0f0d]⟩,⟨2,0x17ad89d85f5fce5a0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x40037100b55f147c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x162bffac8c216f4ec,0x1001210110001,[.raw 2 0x1f775fd 17 0xa39052e021d04190218020f0f0d012d02]⟩,⟨2,0x462d5ce0b2c3946c,0x1011010200111,[.raw 2 0x1d77fd5 30 0x19638193201962e012a042932220a1d0a1946163c150a0d02de17013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3512.length) := [(0x166a989a3547dcb768,3,13),(0x8fb3304de7cee1a10,3,15),(0x27423af1368ee7fb8,3,38),(0x193e09c8ab086f270,12,40),(0x5bceb0dc2251a5dd0,13,13),(0x27a20d5e1dfb91be0,13,29),(0x44f03dadb58880990,13,36),(0xe157f7ca789819386,13,45),(0xe85f05ed8fc2043c,13,52),(0x12cafc6fe7d6aa7a0,13,55),(0x249ec45e550a15334,14,51),(0xa56dc84b05e133708,14,57),(0x64bcdf0cb47d8410,16,24),(0x3cd7b29bfb58e0360,17,48),(0x7bc18c17177990bc,17,50),(0x2c80929795b80e068,18,46),(0x462b85fd18216515c,21,48),(0x1c7732cf24051ad54c,22,46),(0x51ca590dd3690953c,22,48),(0x106c997f4a1a51794,22,54),(0x28cd5d690b2eb52ac,23,50),(0x6dadf9dff1490eaa0,24,29),(0x15db29d9d2e952abb0,24,34),(0xac8761dec5311928,24,40),(0xa6581b18be7e84c3c,24,44),(0x2cac5177b05e3e98,24,49),(0x18f709d5bfbd1de04,24,50),(0x10d7e8b12b71bf1cb4,24,51),(0x343826e6ec68a2c28,24,54),(0x14c50861cc06124c2c,24,57),(0x30eb29939be7c128,25,40),(0x1623d12a2bea2bd4,25,46),(0xb79d17bfda375d7a8,25,48),(0xc8b78d135c99327a0,25,57),(0x1421b4f0ded691f81c,26,54),(0x29a2151e3e987dcc8,28,54),(0x8d96da2a32726c804,29,45),(0x1e1520eca528e7ca8,29,46),(0x3dd4864f108d3737c,29,53),(0x8974c1f30b93497f8,29,54),(0x7bc18c17177990bc,31,51),(0x39deff476bd538220,32,45),(0xfbc35044ffec79f7c,32,48),(0x3cfbbec6e94db4920,32,50),(0x15bc91eac7c4024f74,32,54),(0xcbf5b8ef75dc624c8,32,55),(0x116aff19f159a16230,32,57),(0x60a3a45ffd60a2ee8,33,54),(0x142366883c1e1a7e8c,34,53),(0x30746aaed83ef2718,35,50),(0xf851a6c48711f8a90,35,52),(0x165a73e888055163,38,45),(0x125468147c869a2e6,38,54),(0x90f176b2ae0fcee,38,55),(0x89e013642cc6a26,39,48),(0x6fbf53c61e764ec8,40,46),(0x7ed396db2abacb9a,41,46),(0x3a324e036cfe74e8,41,54),(0x9469d0f7b67d3d50,42,54),(0x32ee5f692db38dbc9,43,45),(0x671deb1396371843d,44,45),(0x1f6d6e966e50b029f8,44,53),(0xe897957a4e5e6593b,45,45),(0x1243a80a5d94b8ce7e,45,47),(0x2e1c94041ec5304c3,45,53),(0x12a4595d267c66361c,45,55),(0x2b92b70e7b90a6030d,45,56),(0x13bd8f6bfac0bba0ee,46,49),(0x1998f8bb0320854cea,46,51),(0x2370d14693e875da8c,46,54),(0x12427b64f2cfed6fce,46,57),(0x17c92b5ec87d5eaed8,47,48),(0x3daa9c13ebf26eb36c,47,56),(0x11b6c4e4ac598c4fde,48,56),(0x71ce63d414bb713ac,49,52),(0x709240e3f7e64d3fe,50,52),(0x81f46c9c0d51c33ce,51,52),(0xf4febebfba3aea012,51,53),(0x33f6d09db0587a4f8,52,57),(0x1c2d47b1e9ed2e9c66,53,57),(0x370e685fff97bbe0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3512

namespace W113Vega13.C00.N3515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2c8e1,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,0x51494,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013802]⟩,⟨2,0x2e534,0x1001010200110,[.raw 2 0x1f77fd7 25 0x138020a370f360534053001281e230621021d021c02161e15]⟩,⟨2,0x1dc8f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c4df,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,56872,0x11012000111,[.raw 2 0x3d77fd5 8 0x135020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3515.length) := [(1091,0,0),(1654,0,1),(1812,0,2),(1459,0,3),(1543,0,4),(1073,0,5),(2423,0,6),(1450,0,7),(1350,0,8),(1415,0,9),(1695,0,10),(2254,0,11),(1364,0,12),(485,1,1),(905,1,2),(2284,1,3),(2125,1,4),(1918,1,5),(1571,1,6),(1760,1,7),(960,1,8),(2545,1,9),(2159,1,10),(1805,1,11),(2345,1,12),(604,2,2),(1624,2,3),(1567,2,4),(1607,2,5),(2251,2,6),(1851,2,7),(1156,2,8),(2238,2,9),(1933,2,10),(2199,2,11),(2185,2,12),(692,3,3),(1566,3,4),(1225,3,5),(1770,3,6),(1600,3,7),(1757,3,8),(1649,3,9),(1822,3,10),(1771,3,11),(545,3,12),(814,4,4),(1230,4,5),(1730,4,6),(1571,4,7),(1562,4,8),(1869,4,9),(1832,4,10),(1865,4,11),(922,4,12),(813,5,5),(1644,5,6),(1827,5,7),(1971,5,8),(1807,5,9),(1668,5,10),(1689,5,11),(1090,5,12),(743,6,6),(1377,6,7),(1989,6,8),(778,6,9),(936,6,10),(1447,6,11),(2469,6,12),(810,7,7),(1918,7,8),(1424,7,9),(1454,7,10),(1389,7,11),(1671,7,12),(554,8,8),(2283,8,9),(2213,8,10),(1870,8,11),(1911,8,12),(0x9c400,8,54),(458,9,9),(1306,9,10),(773,9,11),(1033,9,12),(0x5ba4e,9,59),(545,10,10),(1194,10,11),(1717,10,12),(0x5fe9bd,10,54),(628,11,11),(1960,11,12),(64,12,12),(0x839b9,12,24),(0x76a0e,12,52),(0x8ffca,12,56),(13552,13,40),(0x506d1,13,52),(78311,13,54),(0x4de2e,13,55),(39168,13,58),(87384,14,54),(0xc9d08,14,55),(0x64b78,14,59),(88664,15,54),(35149,18,23),(28286,18,50),(0x3815c,23,25),(0x4b849,23,29),(23360,23,34),(0xe8f0e,23,44),(15360,23,56),(0x2de5c,24,25),(0x12f641,24,36),(0x8e410,24,54),(0x100e44,24,58),(0x4d426,24,59),(62589,25,29),(25823,25,40),(33610,25,45),(0x86ca6,25,46),(0x531c0,25,49),(77048,25,55),(0x6e0f6,26,59),(0x48832,29,52),(0xe2e5a,29,53),(99506,29,54),(0xfa441,29,59),(0x57265,32,55),(0x2f86a,35,49),(0xe14bd,35,55),(0xea532,36,43),(10559,36,46),(0x61227,36,50),(72019,38,54),(312,38,55),(15730,40,44),(0x269a8,40,46),(45517,40,52),(24102,40,53),(73346,40,57),(0x8b265,44,48),(0xf7e1e,44,59),(0x8a8cc,45,46),(47211,45,50),(0x60426,46,49),(0x737b9,46,54),(0xec325,46,55),(0x162dc9,47,59),(0xb768e,48,52),(0x1bad89,48,54),(0x6389e,48,58),(0x23608,49,52),(0x131ca1,50,50),(0x8a092,50,54),(0x419f9,50,55),(0x3f0ba9,50,58),(0x12df44,52,57),(0x773b5,52,59),(0xb4a4d,53,55),(0xf6c50,53,59),(0x102bb1,54,55),(0xa9275,55,57),(0x22081,56,59),(0x47d54,57,58),(0x9c94a,57,59),(0xb4b5e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77064,![3,-2,2,0,1,1,3,-1,-4,-4,2,-1,0]),(298,![29,-20,21,2,14,13,32,-6,-39,-40,25,-13,1]),(69724,![4,-1,0,1,2,-1,-1,-1,-2,-2,1,1,0]),(91814,![4,-1,0,2,3,-3,3,0,-2,-2,3,0,0]),(943,![40,-16,19,-8,-3,-13,37,-8,-15,-31,-4,16,14]),(1589,![31,26,-14,34,40,-29,-11,-20,-20,9,13,6,-25]),(744,![16,-5,10,23,18,16,-32,-8,13,-17,-22,-24,40]),(1148,![0,40,28,-20,-5,-11,-9,-8,28,-38,-19,-17,-38])]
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
theorem conclusion : AffineWireTree.Solves t3515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3515

namespace W113Vega13.C00.N3516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xfb77b1f,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013802]⟩,⟨2,0x9c6f2c5,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013b02]⟩,⟨2,0xf9788c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x9806256,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb4c73b6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x48ebe78,0x1110010201110,[.raw 2 0x15f7f57 14 0x138013601330130012c0a013b02]⟩,⟨2,0x7c74f0c,0x1001010100210,[.raw 2 0x1f777f7 8 0x13802012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3516.length) := [(61429,0,0),(0x1e1dd,0,1),(0x1e286,0,2),(0x1dedf,0,3),(0x1e0db,0,4),(0x1e137,0,5),(0x1df87,0,6),(0x1e007,0,7),(0x1e0c8,0,8),(0x1dfcb,0,9),(0x1df9f,0,10),(0x1df67,0,11),(0x1e150,0,12),(60316,1,1),(0x1da6d,1,2),(0x1dd42,1,3),(0x1e2a0,1,4),(0x1e66e,1,5),(0x1dff4,1,6),(0x1e436,1,7),(0x1e4c1,1,8),(0x1e1cc,1,9),(0x1e11a,1,10),(0x1ded4,1,11),(0x1e3ce,1,12),(60754,2,2),(0x1e249,2,3),(0x1e17f,2,4),(0x1e270,2,5),(0x1e250,2,6),(0x1e369,2,7),(0x1e258,2,8),(0x1e2f3,2,9),(0x1e2c1,2,10),(0x1e22d,2,11),(0x1e132,2,12),(0xf8bc4855,2,54),(60399,3,3),(0x1e25c,3,4),(0x1e6f1,3,5),(0x1dbf9,3,6),(0x1e118,3,7),(0x1e42b,3,8),(0x1de2e,3,9),(0x1dd6c,3,10),(0x1daae,3,11),(0x1e546,3,12),(0x50ea79,3,38),(0x24c2f07,3,40),(0x9f59242e,3,43),(0xf1dd720d,3,50),(0x5991fe24,3,56),(0xd095faf8,3,57),(61308,4,4),(0x1de97,4,5),(0x1e1a3,4,6),(0x1e120,4,7),(0x1df65,4,8),(0x1e144,4,9),(0x1e1de,4,10),(0x1e218,4,11),(0x1de2c,4,12),(60791,5,5),(0x1e38d,5,6),(0x1df63,5,7),(0x1dd1c,5,8),(0x1e1ad,5,9),(0x1e29c,5,10),(0x1e4f0,5,11),(0x1dc73,5,12),(61196,6,6),(0x1e067,6,7),(0x1e24a,6,8),(0x1df1d,6,9),(0x1dea8,6,10),(0x1dd7c,6,11),(0x1e304,6,12),(61254,7,7),(0x1dfad,7,8),(0x1df9e,7,9),(0x1df7a,7,10),(0x1e066,7,11),(0x1e132,7,12),(61239,8,8),(0x1e115,8,9),(0x1e19d,8,10),(0x1e2f9,8,11),(0x1de31,8,12),(61342,9,9),(0x1df20,9,10),(0x1dece,9,11),(0x1e218,9,12),(61263,10,10),(0x1de26,10,11),(0x1e2f8,10,12),(60993,11,11),(0x1e402,11,12),(60965,12,12),(0x11938f31,12,23),(0xa3c4ae1,12,24),(0x38901738,12,46),(0x291d8144,13,54),(0x845d59d,13,55),(0x28702750,13,58),(0x55e2df7,14,45),(0x63234ee,14,49),(0x5a98d58,15,54),(0x135884a6,18,50),(0xf49d51c,19,54),(0x5411d72,22,24),(0x1a96fcca,22,46),(0x3bfacb2,23,29),(0x13e1228,23,40),(0x7da5696,24,29),(0x10d2cd13,24,34),(0x124c4940,24,36),(0x1288e909,24,51),(0x2251ce93,24,54),(0x272929f0,24,58),(0xd21474a,25,54),(0x33207ec,25,57),(0x10fe93c0,29,52),(0xa01da51,29,53),(0xdd83edc,29,54),(0x181536ed,29,57),(0xc00c1ce,33,54),(0x1abbd476,35,45),(0x682b4d32,35,46),(0x3bb7a69,35,48),(0x1b30b2f,36,40),(0xebefb539,36,46),(0xcbf9d582,36,57),(0x10a52e,40,40),(0x94b809,40,45),(0x4314ae,40,48),(0xbed327,40,52),(0x3c46672,40,55),(0x8a158fb,40,57),(0x4caec90,40,59),(0x3adffba3,43,45),(0x60440c9e,44,46),(0x9c7246b,44,48),(0x49d66273,44,55),(0x1d5226ca,44,57),(0xbe2d927,45,46),(0x56c8078b,45,50),(0xc958dfe,45,51),(0x60870494,45,56),(0xb70a4fc,46,49),(0x94447b0a,47,50),(0xfea18a5,47,56),(0x1da5b207,48,51),(0x17b80d01,48,52),(0x585970b7,48,54),(0x4326cba3,49,53),(0x10e4775f,50,50),(0x417e2cdd,50,55),(0xab53841,50,59),(0x22c41d00,51,52),(0x147aa3d3,51,57),(0x39bbb2d1,51,58),(0x222e2b9c,51,59),(0x17ee483a,52,57),(0x7cbba70,53,55),(0x6f81b76,55,55),(0x54dd30ae,55,57),(0x4acb92dd,55,59),(0x280c7145,56,58),(0x14a573cd,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3bf117b,![3,-2,1,0,0,1,4,-1,-2,-3,1,-2,1]),(0xe4b60b,![1,3,-2,0,4,-2,0,1,2,-2,-3,-2,3]),(0x338f51,![4,34,8,40,-2,-33,18,-16,-20,4,6,24,-13]),(0x93dfcef,![4,-2,1,0,1,-1,2,0,-1,-4,0,0,1]),(0x708d90f,![1,2,-4,-2,0,-2,3,3,4,0,-2,-2,0]),(0x184d1c,![10,1,-15,36,-24,-26,22,19,-14,19,28,30,-40])]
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
theorem conclusion : AffineWireTree.Solves t3516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3516

namespace W113Vega13.C00.N3517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x147375d8,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013802]⟩,⟨2,0x133627a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xdd094f7,0x1210010001111,[.raw 2 0x1df7f55 8 0x13302013a020904]⟩,⟨2,0x620978d,0x1001010100210,[.raw 2 0x1f777f7 8 0x13802012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3517.length) := [(0x181aae,0,0),(0x3041c5,0,1),(0x303f8f,0,2),(0x303c43,0,3),(0x30377a,0,4),(0x303aca,0,5),(0x303ce2,0,6),(0x30382f,0,7),(0x303d74,0,8),(0x303eda,0,9),(0x303d36,0,10),(0x3040c2,0,11),(0x30399b,0,12),(0x17bfc9d,0,40),(0x181a78,1,1),(0x303bcb,1,2),(0x303bb5,1,3),(0x303eed,1,4),(0x303f5a,1,5),(0x3039db,1,6),(0x304089,1,7),(0x303b2f,1,8),(0x3037d7,1,9),(0x303beb,1,10),(0x3037ab,1,11),(0x304107,1,12),(0x181c20,2,2),(0x303bc4,2,3),(0x303dd4,2,4),(0x303e5c,2,5),(0x303808,2,6),(0x30406f,2,7),(0x303dac,2,8),(0x303df3,2,9),(0x3038c6,2,10),(0x303945,2,11),(0x303d7b,2,12),(0x181e43,3,3),(0x303c65,3,4),(0x303c62,3,5),(0x303c88,3,6),(0x303c6b,3,7),(0x303c7d,3,8),(0x303c7a,3,9),(0x303c7a,3,10),(0x303c89,3,11),(0x303c5f,3,12),(0x27716d8e,3,13),(0x2705b214,3,15),(0xa983af33,3,24),(0xca91a12,3,29),(0x27bed7f,3,38),(0x22a76db,3,39),(0x12ec026c,3,40),(0x18d9f18ad,3,57),(0x181bd6,4,4),(0x303bd7,4,5),(0x303c97,4,6),(0x3039d0,4,7),(0x303d6e,4,8),(0x303ef3,4,9),(0x303dbe,4,10),(0x304069,4,11),(0x303a2c,4,12),(0x181b36,5,5),(0x304439,5,6),(0x303a69,5,7),(0x3037bb,5,8),(0x303b26,5,9),(0x3040b9,5,10),(0x30402c,5,11),(0x303751,5,12),(0x181812,6,6),(0x303d18,6,7),(0x304447,6,8),(0x3040e9,6,9),(0x3035ce,6,10),(0x303896,6,11),(0x30418c,6,12),(0x181b19,7,7),(0x303c42,7,8),(0x303ddd,7,9),(0x303e8c,7,10),(0x303f3f,7,11),(0x303918,7,12),(0x181ba0,8,8),(0x303901,8,9),(0x3040fc,8,10),(0x303e69,8,11),(0x3039a7,8,12),(0x181b21,9,9),(0x303e38,9,10),(0x303a97,9,11),(0x303e88,9,12),(0x181b34,10,10),(0x303884,10,11),(0x304050,10,12),(0xf983900,10,46),(0x181b90,11,11),(0x30415d,11,12),(0x561d9c75,12,12),(0x6e19ab32,12,25),(0x336494b1,12,36),(0x94d3d282,12,46),(0x6814a74e,12,51),(0x3cd7f734,12,52),(0x9b2103,13,51),(0x1fdb5c0,15,54),(0x893600b,18,45),(0x26f7f8fb,18,48),(0x1b105996,18,58),(0x3c48888,20,50),(0xb51f9e2,21,58),(0x6603519,22,24),(0xab44eb1,22,45),(0x527db53,23,29),(0x21560f43,23,51),(0x9274b85,23,55),(0x3a26ce57,23,58),(0x61c95ac,24,29),(0x9fc2e6e,24,45),(0x265beb3,24,50),(0x50ffd1,25,40),(0x3477f17,25,46),(0x15ed27c,25,51),(0xa831273,28,58),(0x10ef3d9,29,40),(0x331d3a4b,29,53),(0x4a406dd8,29,54),(0xf942a3f,29,55),(0x14f7d749,29,57),(0x5d79d8c,30,58),(0x44e1c24,32,58),(0x23fcf8b3,33,58),(0x29aa1c9,34,54),(0x8db3b1ed,35,46),(0xbe2c4d0f,36,46),(0x7b500623,36,57),(0xdfaaef,38,54),(0x1733cc,40,40),(0xcb2ff5,40,46),(0x109ee01,40,48),(0x43bd388,40,52),(0x82325c4,40,53),(0x133dc06,40,54),(0x69d8fab,40,55),(0x5842c14,40,57),(0x66ce436c,44,46),(0xc8c5368,45,50),(0x3feafca7,45,53),(0xa7daa2ab,45,56),(0x390bd51b,46,49),(0x161cdc70,46,54),(0x961a9805,47,50),(0xabce733,48,48),(0x68ae030,48,50),(0xc315d9d,48,54),(0x2547224,48,55),(0xb3bf7d1,48,58),(0x1c84719e,49,55),(0x32d6470d,50,50),(0x6c979003,50,54),(0x29c5d1de,51,57),(0x27e6a262,52,55),(0x4e8c7618,52,57),(0x38a73c76,53,55),(0x3f4c9b11,54,57),(0x3cfa5f1a,55,55),(0x7f561913,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5a84240,![3,-1,1,0,0,1,4,-2,-2,-3,1,-2,1]),(45130,![33,-13,10,0,2,10,40,-15,-17,-25,12,-24,8]),(0x7fb149,![0,1,-1,0,2,-3,1,4,-1,-4,-2,2,2]),(0x38f52,![4,-10,12,0,17,28,-40,-6,22,-15,-31,-36,37]),(0xa6d56,![36,19,-29,0,40,-12,-6,-7,-2,21,-12,-16,-23]),(0xdddfb,![23,-25,9,0,22,-19,40,12,-32,-38,20,-7,3]),(0x8b09d,![12,-40,17,0,-8,15,-24,-33,1,6,37,10,-4]),(0x17c888,![34,-40,-37,0,16,29,-29,39,14,0,-20,-25,29])]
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
theorem conclusion : AffineWireTree.Solves t3517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3517

namespace W113Vega13.C00.N3522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x65f04,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x24540,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,0x21bf4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,907,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a6de,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,5544,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5320a22021d021a02160215020e0f0f013602]⟩,⟨2,46871,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,0x20ae1,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3522.length) := [(4172,0,0),(9245,0,1),(8222,0,2),(8710,0,3),(8930,0,4),(8355,0,5),(8199,0,6),(8937,0,7),(8875,0,8),(8858,0,9),(8481,0,10),(8770,0,11),(8624,0,12),(0x122a95,0,25),(0x1166d4,0,35),(0x86ae0,0,46),(0xcd2be,0,55),(3568,1,1),(9516,1,2),(8556,1,3),(8045,1,4),(9310,1,5),(9706,1,6),(7989,1,7),(8182,1,8),(8191,1,9),(8943,1,10),(8384,1,11),(8632,1,12),(4123,2,2),(8732,2,3),(8932,2,4),(8251,2,5),(7955,2,6),(8993,2,7),(8939,2,8),(8870,2,9),(8503,2,10),(8760,2,11),(8636,2,12),(4301,3,3),(8584,3,4),(8699,3,5),(8741,3,6),(8550,3,7),(8584,3,8),(8584,3,9),(8681,3,10),(8626,3,11),(8629,3,12),(4208,4,4),(8933,4,5),(9104,4,6),(8348,4,7),(8441,4,8),(8463,4,9),(8744,4,10),(8549,4,11),(8629,4,12),(4182,5,5),(8153,5,6),(8889,5,7),(8869,5,8),(8799,5,9),(8513,5,10),(8748,5,11),(8630,5,12),(3929,6,6),(9125,6,7),(9018,6,8),(8988,6,9),(8423,6,10),(8832,6,11),(8640,6,12),(4188,7,7),(8409,7,8),(8475,7,9),(8780,7,10),(8543,7,11),(8629,7,12),(4225,8,8),(8483,8,9),(8731,8,10),(8560,8,11),(8632,8,12),(4267,9,9),(8722,9,10),(8581,9,11),(8636,9,12),(4260,10,10),(8677,10,11),(8641,10,12),(4287,11,11),(8648,11,12),(4325,12,12),(0x3249b,13,23),(0x5cfe7,13,36),(0x5d374,13,47),(0x97107,13,52),(0xbf0bd,22,50),(0x188c3,23,29),(51619,23,43),(0x54247,23,50),(0x22710,23,56),(34587,23,58),(91107,24,29),(0x88987,24,34),(0xf0381,24,36),(0x7acce,24,44),(0xd2d50,24,47),(0xb0f77,24,54),(0x2f836,24,57),(0x1d1cc,25,36),(5170,25,40),(0x5f5ef,25,43),(60014,25,46),(40824,25,50),(40692,25,52),(0x1a606,25,59),(0xbaf86,29,44),(0xd22d4,29,47),(0x33ad6,29,50),(0x19ba0,29,52),(0x878bf,29,54),(0x61f3f,34,55),(0x1e6af8,34,56),(41527,35,40),(0x73369,35,51),(0x1385be,35,52),(0x3f34a,35,57),(0x26a674,35,59),(0x22f047,36,43),(0x9f736,36,50),(0x253710,36,53),(0x1779dc,36,55),(0x7c606,36,56),(0x1387d0,36,58),(2432,40,48),(11865,40,53),(0x1ed24,43,51),(0x6daa5,43,52),(0xbd513,44,53),(0xec096,44,56),(0x9b6a3,44,58),(0x11dcce,44,59),(0x6acf2,46,51),(93043,46,52),(0x5e17b,46,59),(0x35eaf,47,48),(0x3f833,47,55),(0xadd6f,47,56),(0x173ad9,47,57),(21250,48,50),(0x11ee6e,48,52),(0x1a06e5,48,54),(0x48f27,50,50),(0x36b08,50,54),(0x5abe3,50,57),(0xb819c,50,58),(0x17b622,50,59),(96067,52,56),(0x1246fe,52,58),(0x21a872,52,59),(0x93415,53,54),(0x529a5,53,59),(0x547da,54,54),(0x47e68,54,55),(0x83456,54,59),(0x47bcf,56,57),(0x2dd95e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1242,![18,-40,24,-4,-17,18,30,-18,-14,-12,8,-7,0]),(23938,![4,-1,0,1,3,0,-2,2,-4,-4,-2,3,3]),(57941,![1,-2,0,-2,1,-4,3,3,2,1,-1,1,-1]),(59472,![0,0,1,2,-3,-2,-1,4,-2,1,4,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t3522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3522

namespace W113Vega13.C00.N3524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcf10a9d1894253c1a,0x110101011201,[.raw 2 0x35ddd7d 19 0x53c0a2e0221022002190217020e0f0f013b02]⟩,⟨2,0x69b5cdff540256afe8,0x110102001100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x1e234d1b5094e5ee2e,0x110101001200,[.raw 2 0x35ddf7f 17 0x13c020532052b021d041a0219020e0a0d]⟩,⟨2,0x7f3be271c90471b5f6,0x110100201100,[.raw 2 0x35dff5f 24 0x13c022204012a01290128012701261421141a461901af11]⟩,⟨2,0xb344f74614614d318,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b0202ac3c4b39323664324b2c012a062903283223281d01be19018c16039019]⟩,⟨2,0x83fd78b7920891e14,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6192883c2e8e61ea2a,0x1001010100210,[.raw 2 0x1f777f7 19 0x13b02053c0a2e0221022002190217020e0f0f]⟩,⟨2,0x1f19d52ea225300f80,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13b02053c0536052e0128322432230821021d081c021902163217]⟩,⟨2,0x459815a3b197cb7138,0x110201001100,[.raw 2 0x35fdf5f 21 0x13c02053b05330a240a22041d0219021802170a11]⟩,⟨2,0x23912d529be32c584,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x7330fde954e696c28,0x110100101200,[.raw 2 0x35df77f 21 0x13c0222040a3c053b0533052e021d06190218050f]⟩,⟨2,0x144bdf3be77b4b9e1a,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13002012c02]⟩,⟨2,0x33a9969a53998a9b98,0x1110100001210,[.raw 2 0x15dff77 19 0x139020f3c053b0a2e052c0a2208190218050f]⟩,⟨2,0x296e8e83be64a6f604,0x210110000111,[.raw 2 0x3dd7fd5 12 0x13b012e012c022408013702]⟩,⟨2,0xd83d27589c25839da,0x1001011010211,[.raw 2 0x1f75df5 21 0xa3c053b0533052e021d06190218050f013c022204]⟩,⟨2,0x25beba66cd428ac68a,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3524.length) := [(0x42d215ba25abfe5b4,13,23),(0x207084cb15ec6e8c40,13,29),(0x1482ba725439d83154,13,31),(0x293f35b95da2ad9664,14,57),(0xb4ca935750c654d4,15,24),(0xa4fcf12003dede3420,15,46),(0x61667fee55495ab20,16,24),(0x106811b7ac709eb6c7c,16,46),(0x3706da2660f0d5c70,18,18),(0x392cc6526c254a71c,18,29),(0x3b8cf2ba74561da8a4,18,55),(0x1bcd4fa76d624af600,20,24),(0x1390da380a26afe61c2,20,44),(0xb5950401e127cd6d84,20,59),(0x89a34a077985799000,21,36),(0x29b75d162ad3b500fc,21,50),(0xdca25ed7ca5079ea2,22,40),(0x2bd0383c43031d0c52,22,43),(0x36ca30e4888005f52c,22,46),(0x5f7700c27e22e369a,22,51),(0x5d322910b73136dd4e,22,57),(0x30d87ee8f1285ec2f4,22,59),(0x47c4b2f03f8a835f08,23,25),(0x2525efe0218f37b5c4,23,29),(0x917b0140383738c422,23,50),(0x1123fa6c82dd0b6cdc,24,24),(0x4ca8f82bac27d8eec8,24,26),(0x3f4a1c91d0b30fc90c,24,29),(0x25073f36c3e7a6c3fc,24,30),(0x362b8d4cd1b0c6bb6,24,39),(0x8b29454b2d513e62c,24,40),(0x33a016645593b5bf6,24,41),(0x3d241d893dcbb64cf0,25,25),(0x4edffe8f26e19f4bdc,25,29),(0xf0a428e4a0c3b69638,25,36),(0x532fd86ff9fd4ffe4,25,40),(0x5ece8b6600e0f6d1e,25,41),(0x7a9cbe7314486a8f38,25,50),(0x3e1b992d79d5f37a90,26,57),(0x604ee841000a22a3c,27,29),(0xa4ce4715ad7dc18b30,27,44),(0x990a1edbb9a67fa3fc,28,46),(0xdddd1956f1fd849e8,29,29),(0xe6a2ab0422007adc,29,38),(0x124910fccdacdf2a2,29,39),(0x19dbcf3bc067c9f26,29,40),(0x26bdb9011527f38a24,29,54),(0x37ae504be5b36058f4,29,55),(0x54b7075aaa60350bce,30,46),(0xad98e9a8f79f7ffe2a,31,46),(0x27bae883e812b30ada,31,50),(0x4407f9eca79c139f4,32,46),(0x4c7e5b6ee1b534c818,32,50),(0xd310beb88bbdc2ed00,32,60),(0x64a92d1af690b9cd3c,33,36),(0x3ba923c01caff983b6,33,46),(0x3d0c0c76254a370b46,33,50),(0x7519ac54348487e89c,33,57),(0x2ae077496a1f802ffa,34,38),(0x12b80b82c03eb86710,34,42),(0x3233b266ac4ab3be4,35,40),(0x28c4e3f447a693606c,36,38),(0x126c699f8864129827,38,57),(0x4e8b77c2681423d0d,39,57),(0x96cbd34f27deea18d,39,59),(0x1238cc872fd332f9fa,39,60),(0x8165fcb59e94b93f8,40,46),(0x8ee14d45be61aa6e,40,48),(0x8cc3df4aabe639ba4,40,53),(0x17d1ef9a555b64a4b9,40,54),(0x1483d20f54509e0886,40,60),(0x1ad80c3aacba896c28,41,60),(0x126761f553ba7771b,42,46),(0xb75ee831b3906f724,42,54),(0xa424972122acc17bd6,44,44),(0x191306fb2452d53c53,48,52)]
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
theorem conclusion : AffineWireTree.Solves t3524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3524

namespace W113Vega13.C00.N3525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20ebff47af997da93318,0x110101000120,[.raw 2 0x35ddfdf 8 0x13a02013c020304]⟩,⟨2,0x110c2b8a1e03dac6fd08,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013b02]⟩,⟨2,0x6a43dcfac5d8b1d32a4,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013c02]⟩,⟨2,0x133299b5bb97adc12fc4,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13b020f3605350530052e052d01281e2428230421041d021c02161400281b]⟩,⟨2,0x1114fcb3457e5a907588,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53c0f39143705360a3405330f320f2e192b061904182d17012c02]⟩,⟨2,0x1fe0ac078b5b3addd04,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x9c628fb62ebb37f65e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x308ba4dd638b7d5f1cc,0x1110100001120,[.raw 2 0x15dff5f 10 0x13902013c0136013506]⟩,⟨2,0x7dfc53e56f26e48eef8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,0xcf0a6cf3fdf878dbc0,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13b012e012c020c08013602]⟩,⟨2,0x3cad3c3e427c47882c4,0x1001010100210,[.raw 2 0x1f777f7 8 0x13b02012e020604]⟩,⟨2,0x239e356b7ff178be004,0x110101211000,[.raw 2 0x35ddd7f 10 0x136020a04013b020004]⟩,⟨2,0x4ca446ce52c8f680e4,0x1001010111021,[.raw 2 0x1f7757d 8 0x13c020304013a02]⟩,⟨2,0x4468486e0a43745c38,0x211011000011,[.raw 2 0x3d75ff5 27 0x12c02053c0f39143705360a3405330f320f2e192b061904182d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3525.length) := [(0x15b15cb015562008d338,13,23),(0x80d4324ca6b79ed74a8,13,25),(0x25d615897fb2235084,13,40),(0x1f17a00cc336a98fab5c,13,51),(0x1b62eb9e2b540353af4,13,60),(0x3514d7a52045a91a3080,14,36),(0x1d4de0d6d0d6d5d0a6c,14,44),(0x7e26fc7db21b20a85cc,14,54),(0x2050354f8859109984b4,14,57),(0x14481b361c3dca2aa5a4,14,60),(0x202674b578f704b32ba0,15,46),(0x7d8e5c94c44edd5998c,16,46),(0x11af3dbfdd63bc009ce8,17,57),(0xa3d0f22e8deee47b614,18,46),(0x1aae78b03a9cc9723e44,18,54),(0xd055498a3f5bd61dea0,20,24),(0x1ce16be5ebf9f88b3200,22,35),(0x121e6749a5b97751ac90,22,43),(0x10991784b9b5eff07d60,22,50),(0x192928eb4e9942110f14,22,55),(0x637781e880fc571c95c,22,56),(0x7bfae2b7d2c83d3d150,22,59),(0x7af981aa71a7c9638c0,23,29),(0x477380203bec56ad960,23,46),(0x3fbdd252eb4c08a955f8,23,50),(0x32451dd87d904e088210,23,54),(0x37df453dcae4d472114,23,56),(0xb5e82d7de850559268,24,24),(0x92eea6f306e6110dd58,24,29),(0x1a16618b19b8b417bcb0,24,34),(0x65d417ac076942158168,24,44),(0x21edc4b1d978cfd4491c,24,57),(0x2d2874387a636cfb137c,24,59),(0x7729436cd7e5b376748,25,25),(0x1e02bf3fb30afe408c0c,25,46),(0xd4a8e6339f7dee04878,25,51),(0x1c7fc888ae73f44ff584,26,46),(0x4fbe31a4975ed16277c,26,50),(0x142de005f3c61cab9304,26,51),(0x18217d534e4631b26770,27,44),(0x1050ce0f8907234d1fb0,29,36),(0x13d196cd33dfd8310c,29,40),(0x45f266baa5063471bea0,29,44),(0xdf5779ce3c2e94d5eac,29,52),(0x1cce65eb1c4efac65448,29,54),(0x1556e46e6a40024ead70,29,56),(0x189c0f59b3ae4db7dd48,29,58),(0x199e27bd6d6f91bc9b4c,31,46),(0x1105350a21c659a444a8,31,50),(0x86570f259e4c38be840,31,58),(0x30ac45f8799f832ed008,32,34),(0x861f0f7ca0b9d47941f8,32,36),(0xa76b800fc485bf3fdc0,32,46),(0x4f1b6f8609edd204ae0,33,46),(0x70b8920925a1f923dae,33,57),(0x3fd2a8a8a883c576e8,34,52),(0x4ba0d0d31265f450a6c,34,53),(0x9235cb88ec0cda269a4,36,38),(0x9ce164a1659af8a90ec,38,54),(0x45509cff977ae8ce07c,38,57),(0x3138a6bb4ed681aafe7,39,57),(0x83398343abd8e266dce,40,46),(0x107385c30eddba416aae,40,53),(0x1373a82cd6d96028bce,40,54),(0xb0648f14ddc830a247e,40,55),(0x9ae063ce61e2230b1c,40,56),(0x2d46d567f26e94bec3e,42,46),(0x5075a5769c91c5b2806,42,50),(0x3db88cb387913db42d82,44,53),(0x6a8e71e56edf0b836d92,44,56),(0x4d4f8149eedc36bfef50,44,58),(0x19919b1510f93eb80c5b,45,57),(0x53d9c2fc7b8803a0b8c6,47,56),(0x1f31380e207911ca6d90,51,51),(0x37f363fe9f6d643ae810,53,57),(0x9bc8c9c04bd3fc84ef3a,55,60),(0x30f57120f5a0e14a6f02,56,60),(0x44693b19ea49c3e705d2,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3525

namespace W113Vega13.C00.N3526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xa5adca653fc573a59a0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013a02]⟩,⟨2,0x8be955b0973595fb238,0x1200100111100,[.raw 2 0x1fdf55f 27 0xf3a0f390f3714340a320a302d2b02190218020f040d3c17012c02]⟩,⟨2,0x23006c240a1714452b6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13a02012d02]⟩,⟨2,0x378e2e5adb95ab713d4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x13c75fb0ba7b2254a36,0x100102111000,[.raw 2 0x37df57f 8 0x136020135020c04]⟩,⟨2,0x95c1141add3e09640a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,0x2e74d33455acf234ce8,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5320a22021d021a02160215020e0f0f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3526.length) := [(0x32dd4fbbc4d91532310,13,29),(0x670ccc3472c25dcd760,13,34),(0x5ff789b58153f11754,13,44),(0x3b38f2a20d90730f450,13,58),(0x64450d6b0b074d0844,14,34),(0x5360807e5f41d939c9c,14,36),(0x129280d90c465857f874,14,57),(0x7f1e7e68b20de899f34,14,58),(0x1448a5fe495d84bc72e,16,57),(0x1c427358749f09c250,17,50),(0x460b18370aa34829cc,18,24),(0x1cb86738636c5a8851a,20,43),(0x2546c954bf58f54c44a,20,53),(0x65514d7281fbc02261e,21,50),(0x59b05b002fc43ac7a4,21,57),(0x479a940dbde3d1c0142,22,43),(0x43a7d6800778e3d10b0,22,46),(0x4c36f5ba45b8ed577c8,22,48),(0xcbc615f1d2834d6882,22,50),(0x3d91edceccf086ac0ba,23,50),(0x94f090aaadbd1db1dc,23,52),(0x94de6bbec4e055f850,24,24),(0x1ac4df9ef0bfff73fa60,24,34),(0x67ff0d3005fb83569c,24,40),(0x81ca96aad0238b4d2a,24,42),(0x1b11c84e10cfc5976b0,24,43),(0x9b1edc68cb2b5915cee,24,44),(0xdc25f24b660358342fe,24,58),(0x333d74e8cba409b1df4,25,25),(0x2b8bed3ccee039ca66c8,25,35),(0x11217b00af3196f36ba8,25,45),(0x231f114d4db0ad259ee,25,54),(0x305b278fa0c162eb954,25,55),(0xe342ed9c2edd5868fb4,25,57),(0x44aef38f73e7c3673c8,26,34),(0x1575ecb67ca9004e79c,26,35),(0x17f812f591ecf4dd844e,26,57),(0x1bce1d6b8e4630359b8,29,29),(0x322519baeb53b5148f0,29,32),(0x521825a64c2ee9a4bd8,29,33),(0x2b5b7c793def2ec9d6,29,40),(0x7d890510708f00c8e1c,29,53),(0x8c4a27da6bf2ec25070,29,54),(0xa9a7e6710fb7bf57514,29,56),(0x8e706f92fcf16c82d0a,30,53),(0x40beaca3dde4a1868ea,31,44),(0x1208d6ffb30606aaf72,31,52),(0x4a3b3e0e839d027e28,31,53),(0x44d47a96b5f3e04ddc8,32,34),(0x26179f777fb16dde5e98,32,36),(0xe138be5f5c8c88563ac,32,47),(0x4e880cbf86839fc660,32,50),(0xb200a8bc84967b9d946,32,54),(0x1f6064e6f9d12d7c3738,32,57),(0x9701001fa00081cce28,33,34),(0x1efc8d6beb05c615fb0,33,36),(0xdf8d764fd21eeac5fb2,33,50),(0x8e202855496ae12e59c,33,54),(0x11eb97c880b55852a512,34,46),(0x325f840ccdaf85e80128,35,48),(0xc345bb1c2ea06354b6,36,38),(0x4b654179751d1ddc58,36,40),(0x23113555906f3c87e2e,38,54),(0x2119c34bf05fb9dff4,40,46),(0x1508adfdf0b8357286,40,52),(0xed11534d505c9c8ec9,40,58),(0x301d3470e8fafe6c28,41,53),(0x409cfdfdbb24451290,42,46),(0x8189cddabaf510710b,42,53),(0xe7267c794a559bd22a,43,47),(0x1d554259697e32041933,44,46),(0x246db45d0b4f8bf74ffc,44,53),(0xd4119b83f6c2de5ed42,44,56),(0xd73d18488ce790a1fca,45,45),(0x3d931ae4c10e26508893,46,58),(0x9fca44d7f56f98e6bc,47,49),(0x4d964d6412595f90573,48,48),(0x7b81b2c2359b050f422,48,50),(0x12571a6c320bf957b319,49,57),(0x3763c59a17c8b869dfa,50,53),(0x43d8684fc6ca3b31aab,51,57),(0xa95cdd15a2f63be4b6,52,52),(0x6e20ee59313a3790fb4,52,57),(0xfec5ea40404d8a919bc,56,56),(0x11505bb83708680ccbdd,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3526

namespace W113Vega13.C00.N3528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x280ad09272788d9eb1e944,0x110102001110,[.raw 2 0x35dff57 8 0x12d020139020c04]⟩,⟨2,0x37acc5f7643b8b1892ef3e,0x110100201100,[.raw 2 0x35dff5f 24 0x13a022204012a01290128012701261421141a461901af11]⟩,⟨2,0xb8625dbca79a4df3b620c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16f3419363f5053ed0ed52,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc8e8db7eb1642f3c6710a,0x1001010201110,[.raw 2 0x1f77f57 30 0x12f020a3a1939193619343232232e0228462401aa230621221d04196e19]⟩,⟨2,0xce2e2db881b3c4e14d814,0x110101010201,[.raw 2 0x35dddfd 10 0x1390131012e06012f02]⟩,⟨2,0x6aeacbe5341a2ca74efc4,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201390131012e06]⟩,⟨2,0x137f6b562a55270aad38ba,0x110101210001,[.raw 2 0x35dddfd 30 0xa3a1939193619343232232e0228462401aa230621221d04196e19012f02]⟩,⟨2,0x4af60c762f04a42b6c176,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3528.length) := [(0x1ead9a0def221da8544d4,13,18),(0xc0ad7f9c7eb4d2cf55734,13,24),(0x22d6afbe6f0139efdbc8a,13,40),(0x90acc631de22822927d58,13,47),(0x1f2e4542c7b319641ee4c0,14,29),(0x180d438c598799f9a09498,14,47),(0x1c8c46d970d8a8d7c22396,14,51),(0x1aae5090bce4dc16bf9508,14,58),(0xa7960c3f562d806b2c51c,15,52),(0x1a8ecca2ab786064732548,15,58),(0xe6370644a069ccde5f8d4,16,24),(0x6b3f0677de8a3df449fbb0,16,46),(0x621c57585dc96ac47a560,16,50),(0x12f864ba2536e01c0ba090,16,51),(0x19e1f837f866bb4fe92394,16,58),(0x34c67b35229088dbf71364,18,46),(0x1e2f1bd5a4493288e4d05e,18,48),(0x37b5e615cc8e2b2f0e869a,18,50),(0x2da8fa5c6532e4cd97d084,18,55),(0x1d6432500bf957128ba624,20,43),(0x18cf4aef9e3ce1b98f12c,21,34),(0x2b7d01345e77427e82aa54,21,36),(0xdc9638f4915d6fc06c74,22,34),(0x41df2be3870c307ee60eb6,22,50),(0x5711a990d43e5b5bbfd90e,22,58),(0x1933f266ce2150c63cf008,23,25),(0x2eb55375c34014c122a070,23,57),(0x6cb3a9a6bed2ad52388cc,24,24),(0x2d8005c2df20d2eb98b64,24,41),(0x2e4cf138863ed116eb3614,24,44),(0x750b6639e0b9bf210a31c4,24,47),(0x16c892b0cc0756638d635a,24,54),(0xd8129f734751d75e1ee84,25,25),(0x10cbe0d4d56e9ab7efe4274,25,36),(0x1fee05b61be4e21fd33abc,25,52),(0x151e4e5a8eb6976bb3e8d0,26,34),(0x2e0111698e1d76fa406d4,26,43),(0xa04030c879652c238a3c4,27,29),(0x4822eebbb5539a84e8098,27,43),(0xcbaea8ce76023c35d580a,27,44),(0x27b9936cbd809aca75c5a4,28,46),(0xac23f0d3ffdd80ce796a0,29,31),(0x2cc8545ac887415997392,29,38),(0x1265a9d83333bf6244f42,29,39),(0x12986106a08fc4f27def6,29,40),(0x18c0321e8ada000b43884,29,43),(0x16d4200213fef84b27084,29,56),(0x2ecdfa011f953325f1433e,29,57),(0x1901a503a2b34e9205bb9a,30,58),(0xeed0bb5269e00e83f964c,31,43),(0x3b3ba1b5134c53222a574a,31,46),(0x3d0ce9158e0031d331d7c,31,50),(0x26701675c7d2085c4e2354,31,58),(0x6134c8f234c6ff798e3990,32,34),(0x13f4e151ac8d620d768600,32,36),(0x262fa68a748d53a091f754,32,52),(0x98f0926f790ecffb1be98,33,34),(0x2f3b98f0a87a445e337430,33,46),(0x26f9b752f70b112c212414,33,52),(0x380c5174277856b087810a,33,58),(0xa7b258d04413705edd87a,34,38),(0x34095dd474f91bc1812f8,34,42),(0x22d99d9ae0be528f852478,36,38),(0x52d7607939052149bf980,36,42),(0x5808f971bd5897b4cd284a,36,57),(0xf3f53e2287b5d326819bc,38,58),(0x789d9d852e32d5f8ba942,39,47),(0x80b5fcfb565cefb4902,40,40),(0x7c28dab3d53d6c2863913,40,46),(0x120b15fd449ad41ff6560,40,50),(0xdf08cc117db0915cdb4c,40,55),(0x2f97dc3b8493436f63e0d,40,57),(0xa15effe6a797ab655626b,40,58),(0x337aeb317ee5aefc6994e,41,58),(0x205c1461ecd4e191454b7,42,58),(0x1993e8906da7174ddf7f1,43,52),(0x358b330198dddef087a2ea,44,44),(0x189f815c00b859365a1fc1,46,54),(0x563aef896be9d97343524,47,47),(0x41c9a678be0b199e63285,49,52),(0x17a40e801b95dc523e555b,51,51),(0x7c9646be2919d4624d2c4,52,52),(0xcb27e7ca70dbec710b04a,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3528

namespace W113Vega13.C00.N3531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ba6a5f566973e67cbebe2,0x110101010021,[.raw 2 0x35dddfd 10 0x13c013b013a06012f02]⟩,⟨2,0x251141ec17208f895a9fd2,0x110101012001,[.raw 2 0x35dddfd 6 0x13c02012f02]⟩,⟨2,0x1cc4af3c4c9e9bce1e2216,0x110102011001,[.raw 2 0x35dfd7d 40 0x13c0203c23b01e139193802933701e13501c83401fa3204d82f0127042601aa191e180a0e06eb1b]⟩,⟨2,0x4dd9f3d292160c056eb4bc,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f02013c013b013a06]⟩,⟨2,0x1cc6b313e8bf725cbc7bb0,0x110101000210,[.raw 2 0x35ddff7 12 0x13b020139012f012e020c08]⟩,⟨2,0x2bcb913afea68da06f3720,0x110102000110,[.raw 2 0x35dffd7 12 0x13b02013c0139012f020c08]⟩,⟨2,0x242affd849b035ae5a85b8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ba35075227c6c11e815fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdaaf656fe1e9fb2ab14c2,0x1001010111201,[.raw 2 0x1f7757d 12 0x139012f012e020c08013b02]⟩,⟨2,0x10e20b851eaed2e4f5054c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x1474b79bb2d573e9348162,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x57e8cfaea5d343ed88d8,0x100102111000,[.raw 2 0x37df57f 8 0x136020135020c04]⟩,⟨2,0x843655939213c4aefb27e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,0xa11d17bc914e54eb1cd08,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3531.length) := [(0x2e0c10d12d730380915e48,13,29),(0x5482c0dab19a0e545ad00,13,40),(0x444ae7d0acc0d85a90dd4,13,51),(0xbc15b2ed9bb891be1b2b34,13,52),(0xb8b0db506c4ce5085eaba,13,54),(0x4522de2da67b21b6a46286,13,58),(0x5afa41254b4e8f42f793c,13,60),(0x881968c4186adff953e9ce,16,46),(0x30e304a2303113a6b009a2,16,55),(0x28a3227773f7618eab1d58,16,56),(0x438d20d5c83e9473c1cbb0,17,34),(0x89fd4fa7f7afdca242a8a6,17,50),(0x86c7dfc60d4dd7542fa320,18,55),(0x76f1dc808dd0f6fb24a164,20,50),(0x51283268d919bb75a5659e,20,55),(0x19616a0c145d68b2ac01ac,20,56),(0xea3a634715d7c88b5c153c,22,35),(0xe1302d4f3766446bcede4e,22,50),(0x474c29022d24f70af3ff04,22,51),(0x2b0073d4f1926320a0a214,22,55),(0x1898bdd01642e4d54446c8,23,50),(0x4138373abb8408f7345338,24,29),(0xb0310e107554a9bc0ab8a8,24,34),(0x41328e70fa25d052298f2,24,40),(0x8c35ed6ff29f93970801ec,24,44),(0x19cda304bb618a2339ed02,24,50),(0x1f4f9e26b47d182ccd4d2c,24,54),(0x8ef9d92b8eeb80161b27ba,24,58),(0x14a08657b17a9b2c479b00,25,43),(0x7a179c594c3f84232e8a32,25,52),(0x1ad6f8bc7f49f459de3218,25,54),(0x177af5edc11f66c26a5f98,25,58),(0xb75ad6cc1dd692d652fc8e,26,51),(0x90d91aa41906e339d609b0,26,54),(0x20c76fe8d623d8adbb3c7e,26,55),(0x15db07eed84194152dc378,27,50),(0x419e87bcb98f0799b57c,29,40),(0xa051b1a351b8a82baec55c,29,44),(0x226af12d52d6a6a6e765d6,29,52),(0x5f0a96423832b17f298ea6,29,57),(0xd5b400816c294bb303f34,31,59),(0x7acbe6660453d40d10eeac,32,52),(0x2b004e0e8612e3106740f8,32,54),(0xeb1960d95b33aea152f8,33,51),(0x40608ae7d23cca540d5926,34,53),(0x200fbe13630748dad3030e0,34,57),(0x6ff10c9dd757dacad262ae,35,52),(0x3215c3d85abbcd8d937dd0,36,38),(0x5dddbc535946ef500c8caa,36,57),(0x6b1604fa6f54bcd2ca8aa,38,44),(0xcc071f3fdd657b859e545,38,54),(0x536589289e319c483320b,39,44),(0xad73b7fa3a87f6af82375,39,47),(0xcf5a397b9436a8d6a40a,39,56),(0x1883dd7923b4cdbd9b47e,39,59),(0x19b60b0a40f4c5e9055fd,40,44),(0x1f9fbb9e2f7f7129b8960,40,46),(0xb2c182935e8f1848b43dd,40,53),(0x5f2eca59bdae0e7af789a,40,56),(0xe007a96a727b6fa907f78,40,60),(0x6774ad0aa7388b249fe0,41,46),(0xb7a1d999c40dde3ed744,42,50),(0x25a8a2ec45c2e23f52a93,42,59),(0xef7501480c6095b643320,44,44),(0xa2c08c178f7e214cb121e1,44,53),(0x8b39edfa0549d6d481bfda,44,56),(0x162bddf80402028be5f4bd2,46,52),(0x6d4f1174e0c0e7a641001a,47,47),(0x8f82091aabcd00ea9bd4aa,47,55),(0x35e6fb949db62c176dac1a,48,52),(0x150bf747cd30b40dd4ebbf6,48,54),(0xa2b433089f99fe398ce700,50,52),(0xb70c1e1e7f4b067c730df,50,53),(0x1ca54d1fa0854a7f3bdc88,51,56),(0xf317760a3867d98b2a3ef7,52,59),(0x28693dd649f25dee223f6b,55,58),(0x7222f887eea01800e80c67,59,59),(0x5a3c11888fbb302780def,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3531

namespace W113Vega13.C00.N3532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2ce37,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013c02]⟩,⟨2,0x204a1,0x110102000110,[.raw 2 0x35dffd7 10 0x13b020139020c020306]⟩,⟨2,0x3fa7a,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13c020f3605350530052e052d01281e2428230421041d021c02161400281b]⟩,⟨2,0x1a965,0x110101000120,[.raw 2 0x35ddfdf 8 0x13b02013a020304]⟩,⟨2,53856,0x1001010100210,[.raw 2 0x1f777f7 8 0x13c02012e020604]⟩,⟨2,0x3851d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,29708,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3532.length) := [(1587,0,0),(4682,0,1),(4157,0,2),(4921,0,3),(4773,0,4),(4218,0,5),(4073,0,6),(5640,0,7),(5479,0,8),(5440,0,9),(5056,0,10),(5125,0,11),(4383,0,12),(2175,1,1),(5611,1,2),(4573,1,3),(4217,1,4),(5268,1,5),(4441,1,6),(4076,1,7),(3755,1,8),(5092,1,9),(4694,1,10),(4077,1,11),(4515,1,12),(2528,2,2),(4751,2,3),(4942,2,4),(4418,2,5),(4129,2,6),(4931,2,7),(4245,2,8),(4974,2,9),(3805,2,10),(4250,2,11),(4836,2,12),(2177,3,3),(4392,3,4),(4617,3,5),(4991,3,6),(4323,3,7),(4880,3,8),(4238,3,9),(4927,3,10),(4720,3,11),(4268,3,12),(0x7eb05,3,13),(0x284fb5,3,50),(0x172f12,3,51),(0x8589c,3,54),(0x2afd56,3,55),(0x6c1d1,3,56),(0x15f32c,3,59),(2157,4,4),(4636,4,5),(4857,4,6),(4297,4,7),(4719,4,8),(4468,4,9),(5335,4,10),(4844,4,11),(4158,4,12),(2023,5,5),(4608,5,6),(5105,5,7),(5151,5,8),(4604,5,9),(4674,5,10),(5009,5,11),(4383,5,12),(2176,6,6),(5236,6,7),(4931,6,8),(5170,6,9),(4761,6,10),(4892,6,11),(4873,6,12),(1896,7,7),(4414,7,8),(4029,7,9),(4976,7,10),(4511,7,11),(4514,7,12),(2061,8,8),(4807,8,9),(4859,8,10),(4680,8,11),(5104,8,12),(1753,9,9),(4382,9,10),(4489,9,11),(4598,9,12),(1977,10,10),(4615,10,11),(5462,10,12),(2294,11,11),(5001,11,12),(1844,12,12),(0x89165,12,25),(0x938e5,12,29),(0xb7571,12,48),(0x22622f,12,55),(22318,13,40),(93287,13,52),(0x84dbc,22,46),(65059,22,50),(0x318f2,22,55),(6801,23,40),(0x2521e,24,29),(0xb4d77,24,34),(60219,24,36),(3545,24,40),(0x458e7,24,45),(0x99f68,24,51),(0x7c193,24,54),(0x2bd99,24,59),(0x5ab62,29,46),(0x7ed15,29,52),(1687,29,55),(0xb39fd,29,56),(20954,29,57),(0xa3244,34,46),(0x1be4a7,34,50),(0x222ccd,34,55),(0x8e383,34,56),(0x1426f7,35,46),(0x7a8db,35,52),(0x5f66f4,36,46),(0x13e99f,36,48),(0x1c80ae,36,50),(0x52ec99,36,55),(0x26eb00,36,56),(0x3fa7c4,36,57),(624,40,40),(95674,40,46),(56473,40,48),(41257,40,53),(8078,40,55),(2218,40,56),(0x19e7e,40,57),(90734,40,59),(0xa5ab5,44,46),(0x4de9b,44,59),(0x11823f,45,50),(74517,46,46),(31592,46,51),(0xa4c6c,46,52),(0x15353c,46,54),(0x48420,46,59),(0x1511fc,47,50),(0x1fd37,47,51),(88055,48,50),(0x848db,48,51),(0x3e33e,48,52),(0xb95ea,50,50),(0x1b8b6d,50,52),(0xb7ac1,50,54),(0x171a78,51,52),(0x31656,51,53),(0x12a38a,51,56),(0xfdcf6,51,57),(0x13b483,52,54),(7730,52,56),(0xad73c,52,59),(0x1a6302,53,54),(0x6b513,53,59),(0x23b7d5,54,55),(0x2a0eb,54,57),(0x75207,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(237,![40,-22,16,-11,-8,18,18,-34,-20,-21,7,-10,0]),(833,![38,-40,27,-21,25,1,5,-40,-28,-31,17,-7,0]),(881,![22,31,-9,2,19,-7,6,1,1,-29,-40,-9,27]),(470,![40,10,-34,-3,2,-30,27,12,-18,14,11,27,-30]),(2477,![3,19,26,18,-14,-12,-17,4,-40,7,10,16,22]),(1455,![11,-40,-36,24,23,25,-6,14,-19,33,-8,-4,36])]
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
theorem conclusion : AffineWireTree.Solves t3532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3532

namespace W113Vega13.C00.N3534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x436c3f0d1f5966eabdc7a,0x110101010201,[.raw 2 0x35dddfd 10 0x1390131012e06012f02]⟩,⟨2,0x3fa0e1c8d1eabfbde8cfa,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x1f011d4348dcdd88cd33c,0x110102001110,[.raw 2 0x35dff57 15 0x12d02013c013b013901320206020b]⟩,⟨2,0x316ab16d9dfb788021c80,0x1001010112001,[.raw 2 0x1f775fd 6 0x13b02012d02]⟩,⟨2,0x46792bdf974f02ace10e0,0x2010110101100,[.raw 2 0x3dd775f 10 0x13b0132012d06013c02]⟩,⟨2,0x3aa9a131b8d781fe9abe2,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201390131012e06]⟩,⟨2,0x4e17c9b3ee1c2aebc383a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32355cf21c7064274b4fa,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x161d0d12f54d5a7fa8ad8,0x2101001010011,[.raw 2 0x377ddf5 10 0x13c02013b0132012d06]⟩,⟨2,0xde64546b1f23094ee9ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x241354f617e330af9e9d2,0x210110101100,[.raw 2 0x3dd775f 14 0x13b0132012d012c012b0a013c02]⟩,⟨2,0x921c5da99314dd810f2a,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13c02013b0132012d012c012b0a]⟩,⟨2,0x1470f50657ca7979331fe,0x100102111000,[.raw 2 0x37df57f 8 0x136020135020c04]⟩,⟨2,0x2cad74b6cd445a1edf5d6,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0532052b021d04160215020e0f0f013602]⟩,⟨2,0x13b7490701c2a94c74232,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩,⟨2,0x183cc3362ad38006f5dc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3534.length) := [(0x94a77b03b4a9e0254d16,3,40),(0x1826dec736dac72fcebd4,13,46),(0x184c1286f5f8fa9ccf23c,13,52),(0x16fa4f8ea7f7c82a6a85c0,14,36),(0x953c887be0a110f03f044,14,51),(0x29826451aa5c2fffaae14,14,54),(0x2e1f7d4aad10a62445de2,16,46),(0x426abf89ae2a089073188,16,53),(0x9d1dd11b6935551c28e8,18,24),(0x2232339adeec2b2880020,18,59),(0x87d8edd9e1d0c4bb26b3c,20,45),(0x5aa7e59aa2a8c702cea94,20,46),(0x38f7fc081d026952a563a,20,50),(0x173af9b5c7d0ba4318dd4,21,50),(0xce6a6b36bec9a477b3b8,21,54),(0xdcee183356d3cc310802c,22,50),(0x43224eac68b68238f2a0,22,51),(0x1307dde3d38d20167029c,22,56),(0x8a250dba4710cd5c924c,23,46),(0x66085ebefcc3df40c4b3c,23,50),(0x310b5f81be3078403568c0,24,34),(0x6b48ca8881637d887ae6,24,39),(0x4843af51954a0f6c60e6,24,40),(0x8ccffb82fd00c9dd6d670,24,44),(0x60790742a3c43543e809a,24,50),(0x21ef59232858830000d84,24,52),(0x97c953cb1c43d7fcdb5ce,24,55),(0x775c3abb0a5956c9a12e6,25,46),(0x344c878a2f2598cf64088,25,52),(0x160c4413f7c20877c6de6,26,50),(0x12e24d0b12fb2ac542d38,29,31),(0x44fb1c4239e86cd2fcbc,29,40),(0x178cec299a96a991af264,29,44),(0x1eece42f8450087d7d2d4,29,45),(0x787c112555057cb7730a0,29,53),(0xfe786d42cbaa4103305c,29,56),(0x4ac550b004a1f4cc8c870,29,57),(0x2ccfea939051009280cca,31,45),(0x313922e49eacba236fbcc,31,50),(0x3c9dba3a12f038a9644890,32,36),(0x2f28803fd3e04db61a96c,32,45),(0x10243d9bc49646658f2334,32,54),(0x13af84923877f21e97d84,33,45),(0xb094c3df0303529499360,33,46),(0x56664f5f68ee773dc05ae,33,50),(0x9c2e91a54dc7565c53c36,35,51),(0x19b49cb10f1acec2bfba4,36,40),(0xf9bbbd6b5d2a329edae8,38,45),(0x8292c8e86e4cce56018f,38,54),(0x2b9fbea39a4b134deac9,39,47),(0xba490c27e953c4c3bf07,40,46),(0x2ab561a2b073ad1580,40,48),(0xc466fe1a85f248eb2c5b,40,53),(0x2b8a3cf1b9c71e8d952c,40,56),(0xd773ce020276eb71be8b,40,57),(0x1a92e9f0359a5d31bcbd4,40,59),(0x42cfcd39837b2db4d36e,42,45),(0x18b57e1606120253aa6b1f,44,53),(0x15404f8695050286573d8b,44,56),(0x176f2651ccb8827008a333,46,51),(0x1ccd97dcda5ae051f9b8f0,46,59),(0x119e2f44cf50fdeec8ea2b,47,47),(0xa3c823d1bb79b96fd93bd,48,50),(0xafe19f8de38cdd5053905,48,52),(0x2c332f610be4e0c70eac3,49,52),(0x742ca3a982ebfee831b07,49,56),(0xb3ca7c76870efaa85bf86,50,53),(0x439e28693ceb7e38f517,51,53),(0x4d72f5abdf654873c1e5f,51,55),(0xabc6c2d4036fa25b3f73f,51,56),(0x631bc16c6a278fc3dc393,52,58),(0xc47dc6060cafd17a74844,52,60),(0x7d8ed48555410d54b1234,54,60),(0x33e92f692b4a8274ef95d,55,59),(0x10285ad37d7130ac608bc3,55,60),(0xf6f8b02cc4275d13561b1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3534

namespace W113Vega13.C00.N3535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x469318845d87d5fe74abf0,0x10210101100,[.raw 2 0x3df775f 21 0x13c02053b05370a34052f0a24061d0218020d0f11]⟩,⟨2,0x228024757a0aa4e687eca8,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13c02053705341423021d021a0413020d140f]⟩,⟨2,0x2dd319deaa116cfc6709f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x6266e0ed5223acc5b90f8,0x110102001110,[.raw 2 0x35dff57 8 0x12d020139020c04]⟩,⟨2,0x25738da8d44af413996d08,0x110101010201,[.raw 2 0x35dddfd 10 0x1390131012e06012f02]⟩,⟨2,0x1f55a72f589b5253e570b0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x58a31717a2fe00066def8,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013a02]⟩,⟨2,0x25f91beaf80fb15c8a4338,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a4527ef9320c36825db48,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x131c3edbaba1ade68489a8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13b02012d02]⟩,⟨2,0x3aa03bbbdde40c6c40788,0x2110101000110,[.raw 2 0x35ddfd7 6 0x13102013b02]⟩,⟨2,0x24f1be437de13fac78fec0,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201390131012e06]⟩,⟨2,0x635c7f83f430fe291c10,0x1101201010011,[.raw 2 0x177ddf5 21 0x53b05370a34052f0a24061d0218020d0f11013c02]⟩,⟨2,0x11d48763bd1b4b4c098468,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0532052b021d04160215020e0f0f013602]⟩,⟨2,0xf4af4c794bfead1e6abf0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3535.length) := [(0x11ef450443eeec66f01480,13,52),(0x153fb791bf1abfb001be08,13,54),(0x12415e383c1885a535f020,13,59),(0x2e9c9b9835a3afc2521490,14,36),(0x1a9011ad4456b32cdcbbb0,14,51),(0xcf3406db6b2cfe1f34828,14,52),(0x192353760bf055bdb71fc8,16,46),(0x65f01ce8abfcd3d19523e8,16,53),(0x31a7ebad8d56b7cf1f1340,16,56),(0xc2c08dfea9b7d2537daf4,18,46),(0xc27702dfd7c7bb7b41b70,18,52),(0xf740113d722ef9b5516b8,19,46),(0x70d371cbf2137c20eece00,19,52),(0x4e144b195ce428c5856330,19,55),(0x2177dba0b56f28015301e8,20,49),(0x1567e5ce89e6f560584d30,21,52),(0x2799f972b5034288798e60,22,24),(0x321e7da7c40e54234101f8,22,43),(0x17a6b97bdec8495b388abc,22,46),(0x44df7565ebbb05e8d56c88,22,52),(0x9f435335901642d1ea8f0,22,56),(0x29ee5fe51ef8188c82b748,23,49),(0x25201d0cc71bc807fc2288,23,50),(0x99ad1f21f9f65d4878460,24,29),(0x231fc05946925be7ef48680,24,34),(0x1d9e3b91888ce246b1c78,24,39),(0x5660ad496f7cf58552550,24,40),(0x42a45c7e8e87980aa36270,24,44),(0x405c56eff27120a0ae7e20,24,50),(0x7f49897a6a756f80128710,24,55),(0x61371c46b08934f7561240,25,46),(0x1634f2cb5b201c3da5e370,26,35),(0x39cd355f9f9103bba1366,26,46),(0x44d08ccb1dfaab9610ed8,26,52),(0x17dfdfc040fcb3396b5050,29,29),(0x2b6b7c22dd45721de2ca10,29,33),(0x12fc9bb52bb0d2a0736720,29,45),(0x11fc24da2abd73eb43ccf0,29,54),(0x29681f5867b87caded6db0,29,55),(0x1b1c1a7665296914b51bc4,31,46),(0x2eac4eebde6d0488e09bef0,32,36),(0x4a23a10e69bf1c2bd55970,32,54),(0x468dff2b26191795cbb980,32,59),(0x61fc3dc3d47300f20cb94,33,46),(0x201a102b687845c111190,33,54),(0x611f7414c067a5c1c5b848,36,48),(0x1283431bba5d0a3c77fae0,36,53),(0x181fdcab5035ee38cd21cc,38,45),(0xeac9565f3c00b045a11c,38,60),(0x222c79ee72fcb8b4e874,39,45),(0x82a44889d2c21e1f523c,39,49),(0x104fe26e9330c414dd9fdf,40,46),(0xa47eafb73862da17fd388,40,53),(0x57724ce26304a417c828c,40,56),(0x53524a998b71919c260c,40,57),(0x16fd15273857561b3ee4a4,40,59),(0x9f1131c64c6f2eaf3ad3a0,43,43),(0x98df4e4fa786e08149ba64,43,47),(0xf6833cd90d6820e51a68e4,44,53),(0xa6c61766a1dad7a0a8f360,44,56),(0x724715018fe86c371fc4a8,45,49),(0xe2bfba2169217873c55770,46,51),(0x15f0f534cf68c2411f09a7,46,59),(0x852bb92631269067e02560,47,47),(0x45c232a593409efc2db26c,47,49),(0x836035665fb8bb6e79cec8,48,51),(0x9ac1c95c64ed35edc50a60,48,52),(0x9070b5d2697c76f99f8f0,50,51),(0x4ef37d7e9eee62a235f400,50,56),(0x8da71a08d19453e72a07e4,50,59),(0x3138d26793e59879020ce0,51,51),(0x9cb7e3aa651644b99c23e8,51,56),(0x3ce5329b7557c0e533244,52,52),(0x13ade5e6a45ff5f1a526a88,53,60),(0x99738d90bc9954cdb3fee0,54,55),(0xa1b0d21190dcbcd7098214,54,57),(0x150b6a02e10086c3fab604,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3535

namespace W113Vega13.C00.N3537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1c0ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x50878,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3e6d7,0x110201000110,[.raw 2 0x35fdfd7 10 0x1390201380207020306]⟩,⟨2,36065,0x1110010001112,[.raw 2 0x15f7f57 10 0x1330201380136013506]⟩,⟨2,0x1f47c,0x110101210001,[.raw 2 0x35dddfd 31 0x3239193819360a350f32322e0a2c022828246423021f061d10194b1b012f02]⟩,⟨2,16664,0x1001210111001,[.raw 2 0x1f7757d 10 0x1380207020306013902]⟩,⟨2,71229,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f023239193819360a350f32322e0a2c022828246423021f061d10194b1b]⟩,⟨2,47505,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3537.length) := [(3791,0,0),(8197,0,1),(7625,0,2),(7927,0,3),(8203,0,4),(7680,0,5),(7889,0,6),(8224,0,7),(8108,0,8),(7918,0,9),(7939,0,10),(7804,0,11),(8008,0,12),(3677,1,1),(8044,1,2),(8062,1,3),(7598,1,4),(8021,1,5),(7828,1,6),(7893,1,7),(7691,1,8),(7911,1,9),(7662,1,10),(8211,1,11),(7913,1,12),(3825,2,2),(8005,2,3),(8096,2,4),(7777,2,5),(7898,2,6),(8220,2,7),(8022,2,8),(7895,2,9),(7822,2,10),(7921,2,11),(8082,2,12),(3660,3,3),(7863,3,4),(7842,3,5),(8026,3,6),(7501,3,7),(8273,3,8),(8106,3,9),(8242,3,10),(7455,3,11),(7061,3,12),(0x24d3f5,3,24),(0x1c5212,3,25),(0x102d43,3,43),(0x312bb1,3,46),(0x2729bc,3,50),(0x6d9d8b,3,53),(0x290982,3,55),(0x1dd8e,3,57),(3813,4,4),(8053,4,5),(7882,4,6),(7649,4,7),(7717,4,8),(7909,4,9),(7880,4,10),(7967,4,11),(7817,4,12),(3807,5,5),(7825,5,6),(8269,5,7),(8163,5,8),(8026,5,9),(7865,5,10),(7890,5,11),(7787,5,12),(3912,6,6),(8073,6,7),(7823,6,8),(7871,6,9),(7780,6,10),(8041,6,11),(8051,6,12),(3483,7,7),(7781,7,8),(7846,7,9),(8211,7,10),(7520,7,11),(7384,7,12),(3684,8,8),(7646,8,9),(7695,8,10),(8190,8,11),(8523,8,12),(3870,9,9),(7819,9,10),(7972,9,11),(8284,9,12),(3843,10,10),(8227,10,11),(8357,10,12),(3726,11,11),(7312,11,12),(3256,12,12),(0x1a015,13,29),(8237,13,40),(21568,13,44),(0x70f20,15,54),(40605,20,57),(0x5edfa,21,54),(0x1da84,22,54),(0x44743,23,54),(0xd969a,24,34),(0xb10aa,24,44),(0x97afb,24,50),(0x441af,24,51),(0x3a416,24,54),(0x810e6,24,56),(0x29d93,25,44),(0x340af,25,50),(0x34fd8,25,51),(0xc015f,25,56),(75010,27,54),(38627,28,54),(0xda803,29,53),(0xab371,29,54),(0x87243,29,57),(0xdfe49,33,54),(0x4f9e1,34,48),(0x89b63,34,53),(0x1a5787,34,57),(0x2ffa44,35,36),(0x21f88,35,43),(0x52dec,35,46),(0x678e7,35,48),(0xcabf7,36,44),(0x1f3d5e,36,46),(0x122f85,36,50),(0x1769c1,36,55),(0x17a503,36,57),(22394,40,46),(53468,40,54),(0xdf066,43,47),(0x63693,43,48),(0xd3e85,43,56),(0x3b18ce,44,46),(0xd726a,44,53),(0x1829db,45,46),(0x5b720,45,53),(37534,45,57),(0x32b6f,46,46),(0x10a833,46,50),(0x135bd3,46,51),(0x92763,46,54),(0x348c7a,46,56),(0xe1a23,47,48),(0x1c584,47,55),(0x20bddc,47,57),(0x21102,48,48),(0x105ade,48,50),(0x2ab6c3,48,51),(0x127063,48,54),(0x87072,48,55),(0x1ec7ae,48,56),(0x854cc,48,57),(0x6c16e,50,52),(0x33a4d8,50,53),(0x15e180,50,54),(0x15a5da,50,56),(0x84dc0,51,51),(0x70002,51,52),(0x193e40,51,53),(0xbffac,51,55),(0x1b9894,53,56),(0x191863,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(487,![32,-26,24,1,-27,27,2,-40,-28,-8,-1,6,0]),(591,![15,-40,5,-2,-15,-18,-10,29,14,21,-13,22,-27]),(0x1ee89,![0,2,2,0,0,1,-3,0,0,-1,-4,0,-1]),(104,![1,7,5,-26,-1,-1,7,-20,18,9,16,-21,-40])]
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
theorem conclusion : AffineWireTree.Solves t3537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3537

namespace W113Vega13.C00.N3539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x69dc2c6bed6f44e6a20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa553d1f6418bb77f42e,0x1200100111100,[.raw 2 0x1fdf55f 29 0x143a0a380f370f360a3419330f3205310f302d2b081802104b19012c02]⟩,⟨2,0x599bae9e479d3f2ca88,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x5ea19e90119d5bf9fa0,0x110101001210,[.raw 2 0x35ddf77 14 0x12d02013a013901350132012b0a]⟩,⟨2,0x117d7e93f57d8529f5c,0x110102001110,[.raw 2 0x35dff57 14 0x12d02013a01390136013501320a]⟩,⟨2,0x12c834cd9d37cf929a0,0x110201001110,[.raw 2 0x35fdf57 8 0x12d020138020704]⟩,⟨2,0x9bf4584e57395cacff6,0x110101010201,[.raw 2 0x35dddfd 14 0x13a013601350132012e0a012f02]⟩,⟨2,0xaac800a603e8586568a,0x2010110101100,[.raw 2 0x3dd775f 10 0x1390132012d06013a02]⟩,⟨2,0x94190b9b69611e74a66,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x3e1c202c09ec7e05d20,0x2101001010011,[.raw 2 0x377ddf5 10 0x13a0201390132012d06]⟩,⟨2,0x8149b953ed167d97866,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x44c4c5dc4f9d6f27196,0x1001012110001,[.raw 2 0x1f775fd 14 0x13a01390136013501320a012d02]⟩,⟨2,0x24d555502655a486846,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f02143a0f3828361e351e3205311e2e0a2c0128462464230c1d4119]⟩,⟨2,0x6306b4f01ce2b436ffc,0x1001010101210,[.raw 2 0x1f77777 14 0x12f02013a013601350132012e0a]⟩,⟨2,0x55b683e58de0b792a1a,0x210110101100,[.raw 2 0x3dd775f 14 0x1360132012f012e012c0a013a02]⟩,⟨2,0x2d2f19e6be7e6faf6de,0x1110010001112,[.raw 2 0x15f7f57 10 0x1330201380136013506]⟩,⟨2,0x232c63e113c231df0f6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5a2705e1e42a7804694,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5320a22021d021a02160215020e0f0f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3539.length) := [(0x34edd51130cd100cf12,3,38),(0xd2c3eff6a12524a4a84,13,44),(0x8679b2cf6ece7aa68d0,13,55),(0xb37c8ce18d4cae96e98,13,56),(0x1283160723d43b6e3abc,14,36),(0x79defdf3d0198e2c48a,14,51),(0x62ffb002872d025c154,16,46),(0x160437202e2743146216,16,53),(0x5f522235f15bb0c62ee,17,54),(0xb173a4ee4033a1e3c2e,18,58),(0xc976fd2a5bf7c26a1ca,20,45),(0x184b2beb72fb7d9f3e84,20,50),(0x80968dcab7e0dd632dc,20,53),(0xb5c97576995d3ba2fec,21,50),(0x4547fa667f711057438,22,24),(0x2bd54160f11d20ef7c,22,32),(0x269df37e90c97ccf604,22,43),(0xff22ddbe68d21f52aee,22,46),(0x1b96b488ee1b82e1ec74,22,50),(0x25b1e87d6860055e30c,23,46),(0x1461a89c02c6112f1e0a,23,50),(0x92975c95a67b663936,23,56),(0x5f17a3f1a98905adb60c,24,34),(0xc28e5e7ef11b999920,24,39),(0x664648f1d0c147de34,24,40),(0x269c94a70ed9ae8c3472,24,44),(0x11092461272323f8343e,24,50),(0x1c878a2dd55be57ac386,24,51),(0x160c0d43468f5e1746e2,24,55),(0x36323597346d7ba937ae,24,56),(0xa8a1fbef305b66baae,25,44),(0xd13c822a2fcef7b9248,25,46),(0x8407e22c8b5e2d87e68,25,52),(0xe669b156d8052acf3e,25,54),(0xcbe74cdf05c1defaeb2,25,55),(0x12aa974ce1580d8af880,25,56),(0x8cca29e19d98707f4b4,26,35),(0x2dfb4369c5138785cba,26,43),(0x4c760ace875f8022e4,26,55),(0x482d68ac8280ccceea,28,54),(0x4c0a80e628bb5eeee94,29,44),(0x104515b75e5ecbe93cb6,29,53),(0x5a1d0baf513143c4ae8,29,54),(0x738b18fd523aae8465c,31,50),(0xafe0a5bcd7004314b78,31,53),(0x93a591f2dbbb17f2eeac,32,36),(0x86ad6a8bbaa2f69990c,32,56),(0x1180b0926adfe2ec60ce,33,46),(0x29711c521c877d48c68,33,50),(0x6b741cb5476e3433afe,33,56),(0x21d43f8e637d9313785a,35,43),(0x32c18da413df80acb86,36,40),(0x36f567574d8e687085f,38,45),(0xb587614b58558eafb6,38,47),(0x54c75a0024f3bea7fbd,38,54),(0x4a5cef4b7e0fe62d26,39,45),(0x3105335c59a8876699,39,53),(0x4c0a70378c030027343,40,46),(0x4a8efb9ce79441ca78c,40,53),(0x588a01c99577093ddde,40,57),(0x17cac9603e631621aae,41,54),(0x1447f227b5cd25869c87,43,43),(0xaae44dafa97e147099,43,47),(0x13b2dc65932892dea12e,43,48),(0x476f6e6bf2b90e3d4d2f,44,53),(0x76b4afc54d0a17dbde4,45,53),(0xde68970d792b98145f4,46,51),(0x308d41d042ca9f133f22,47,47),(0x103ce19cd0e9645c5352,48,52),(0x2bf95b61b0aa97d854bc,51,51),(0x235de4250e18efea6483,51,58),(0x28ab453e55657d792f31,52,58),(0xc61ea42291dab3a88a1,55,58),(0x3167dfbc46ffb1cf12,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3539

namespace W113Vega13.C00.N3540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x385f1f818316bc6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x35aba5c4727b1e6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5cd11d7dafdc3a0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x3d68445ec3f9652,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13a02053705341423021d021a0413020d140f]⟩,⟨2,0x3030de7f0876158,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x1047d8ca6619ebe,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x10a6303ecfc70e4,0x10210101100,[.raw 2 0x3df775f 23 0x13a020539053805360a34052f052d041d0218040d0f13]⟩,⟨2,0x8717f7fbeafbce,0x1101201010011,[.raw 2 0x177ddf5 23 0x539053805360a34052f052d041d0218040d0f13013a02]⟩,⟨2,0x437483b96ebf56,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe69f4aaf3e5d4e,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0x939eb6ef8b6cb2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3540.length) := [(0x1a4df6c99244132,13,45),(0xb6cb539f117888,13,54),(0x8e24aa1aa3c37c4,14,45),(0x317ce43c5a1653e,14,51),(0x43c53548c95dbba,14,52),(0x97cc8c562e99262,14,57),(0x1e0c5fecc9f2ea,15,45),(0x394d397d5f762e0,16,46),(0x1fcf685eb3705ee,16,53),(0x18796249e2c1c44,16,55),(0x3b61c9fbb2b2b50,21,54),(0x5d296d9e17c3d18,22,24),(0x208d77de75587e,22,43),(0x385079335789ff8,24,35),(0x175afbd591c0197e,24,44),(0x55dd262b6486054,24,51),(0x10cf46b7c5da1918,24,55),(0x1a0514165b325420,24,56),(0xe4b1d8b16158142,24,58),(0x8e1f4b66bc452c,25,29),(0xaf2b02bd0200590,25,34),(0x105bd4d5824b59b8,25,45),(0x16addcc459b4528,25,47),(0x235b09f1804852c,25,49),(0x51dfc4cb557dbd8,25,55),(0xe24e692f219f19c,25,56),(0x350c1ab5866012a,26,47),(0x5f0b94d49f27542,26,51),(0x20cd9af47fd8bce,27,45),(0x264b271aa07bb4c,29,33),(0xe766e6de37e592,29,52),(0x409820244e61d30,29,53),(0x490ee5f6b92aad8,29,54),(0x9cf0d585bca4222,29,55),(0x2812a0f0ad80326,30,45),(0x1d282252af1285a4,32,36),(0xa694c939c282950,32,45),(0xbf8a32fb3b6fa5a,32,47),(0x43ebe5baf8aa032,32,54),(0x535d0a86471218c,32,56),(0x79c5b700aa11d54,33,34),(0x9ffa840155d6630,33,45),(0x3734cbff43908b0,33,47),(0x62e00fea86c3a0,33,49),(0x970bd7e3ef384d4,34,48),(0x5ffd34f93668404,35,43),(0x1159cfd2cfd90602,35,47),(0x946cd1743458e0a,35,54),(0x12038062bf0f61aa,36,55),(0xc04ccdeedc5121,38,45),(0x233ad6ea96ac0c,39,52),(0x14cd4fce8960278,40,46),(0x575ffe0cfea41d,40,57),(0x2fa9f1fbc00b59,41,55),(0xf9cc4347ff0fc66,43,43),(0x123e438571be9968,43,47),(0x10d6d53b874e479,43,48),(0x9279cb0e1f52067,43,56),(0xc8af07804d18b08,44,46),(0x2910dc15c8dfefcd,44,53),(0x126867558f6b2580,45,49),(0x4197593c612b1ae,45,53),(0xc6d89cfb29ce3fe,46,51),(0x240f44b43669817b,46,56),(0x1159dc27aa75d1e5,47,49),(0x1156f68d3d6b0c8c,47,52),(0x89b5fb98af0bf53,48,48),(0x599cc6b1822fd,48,54),(0x183831b1bfa986f,48,56),(0x997f2fd496066b3,48,58),(0xb628b7d2c04a9f,49,52),(0x713d354aabb337e,51,53),(0x12a14638bd25865,52,52),(0x3c98b6c7d236a08,52,55),(0x1d60ba779f123e1f,52,56),(0x2207d32301b90a7f,53,56),(0x106bef12175ba72c,53,58),(0x47417852ca384e6,55,56),(0xfc95bab456ff51b,55,57),(0x3757ff7b8259bf5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3540

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3540 : AffineWireTree.Solves t3540 goal := N3540.conclusion
theorem solve3539 : AffineWireTree.Solves t3539 goal := N3539.conclusion
theorem solve3538 : AffineWireTree.Solves t3538 goal := AffineWireTree.combine t3538 l3538 goal solve3539 solve3540
theorem solve3537 : AffineWireTree.Solves t3537 goal := N3537.conclusion
theorem solve3536 : AffineWireTree.Solves t3536 goal := AffineWireTree.combine t3536 l3536 goal solve3537 solve3538
theorem solve3535 : AffineWireTree.Solves t3535 goal := N3535.conclusion
theorem solve3534 : AffineWireTree.Solves t3534 goal := N3534.conclusion
theorem solve3533 : AffineWireTree.Solves t3533 goal := AffineWireTree.combine t3533 l3533 goal solve3534 solve3535
theorem solve3532 : AffineWireTree.Solves t3532 goal := N3532.conclusion
theorem solve3531 : AffineWireTree.Solves t3531 goal := N3531.conclusion
theorem solve3530 : AffineWireTree.Solves t3530 goal := AffineWireTree.combine t3530 l3530 goal solve3531 solve3532
theorem solve3529 : AffineWireTree.Solves t3529 goal := AffineWireTree.combine t3529 l3529 goal solve3530 solve3533
theorem solve3528 : AffineWireTree.Solves t3528 goal := N3528.conclusion
theorem solve3527 : AffineWireTree.Solves t3527 goal := AffineWireTree.combine t3527 l3527 goal solve3528 solve3529
theorem solve3526 : AffineWireTree.Solves t3526 goal := N3526.conclusion
theorem solve3525 : AffineWireTree.Solves t3525 goal := N3525.conclusion
theorem solve3524 : AffineWireTree.Solves t3524 goal := N3524.conclusion
theorem solve3523 : AffineWireTree.Solves t3523 goal := AffineWireTree.combine t3523 l3523 goal solve3524 solve3525
theorem solve3522 : AffineWireTree.Solves t3522 goal := N3522.conclusion
theorem solve3521 : AffineWireTree.Solves t3521 goal := AffineWireTree.combine t3521 l3521 goal solve3522 solve3523
theorem solve3520 : AffineWireTree.Solves t3520 goal := AffineWireTree.combine t3520 l3520 goal solve3521 solve3526
theorem solve3519 : AffineWireTree.Solves t3519 goal := AffineWireTree.combine t3519 l3519 goal solve3520 solve3527
theorem solve3518 : AffineWireTree.Solves t3518 goal := AffineWireTree.combine t3518 l3518 goal solve3519 solve3536
theorem solve3517 : AffineWireTree.Solves t3517 goal := N3517.conclusion
theorem solve3516 : AffineWireTree.Solves t3516 goal := N3516.conclusion
theorem solve3515 : AffineWireTree.Solves t3515 goal := N3515.conclusion
theorem solve3514 : AffineWireTree.Solves t3514 goal := AffineWireTree.combine t3514 l3514 goal solve3515 solve3516
theorem solve3513 : AffineWireTree.Solves t3513 goal := AffineWireTree.combine t3513 l3513 goal solve3514 solve3517
theorem solve3512 : AffineWireTree.Solves t3512 goal := N3512.conclusion
theorem solve3511 : AffineWireTree.Solves t3511 goal := AffineWireTree.combine t3511 l3511 goal solve3512 solve3513
theorem solve3510 : AffineWireTree.Solves t3510 goal := N3510.conclusion
theorem solve3509 : AffineWireTree.Solves t3509 goal := AffineWireTree.combine t3509 l3509 goal solve3510 solve3511
theorem solve3508 : AffineWireTree.Solves t3508 goal := AffineWireTree.combine t3508 l3508 goal solve3509 solve3518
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v3508 : Valid t3508 x := by
      refine push_valid 38 t3404 ⟨negLinear l3404, true⟩ x v3404 ?_
      change 0 < evalLinear (negLinear l3404) x
      rw [evalLinear_neg, e3404]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve3508 x (fun j => hw.nonneg _) (weights_mass w hw) v3508
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
