import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t7442 := AffineClosure.positive t7441 l7441
def l7442 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7443 := AffineClosure.positive t7442 l7442
def l7443 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7773 := AffineClosure.negative t7443 l7443
def l7773 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t7961 := AffineClosure.negative t7773 l7773
def l7961 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t7962 := AffineClosure.positive t7961 l7961
def l7962 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t7963 := AffineClosure.positive t7962 l7962
def l7963 : Linear 13 := ![-1,1,1,-1,1,-1,1,1,1,-1,1,-1,-1]
def t7964 := AffineClosure.positive t7963 l7963
def l7964 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7965 := AffineClosure.positive t7964 l7964
def l7965 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t7966 := AffineClosure.positive t7965 l7965
def t7967 := AffineClosure.negative t7965 l7965
def t7968 := AffineClosure.negative t7964 l7964
def t7969 := AffineClosure.negative t7963 l7963
def l7969 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t7970 := AffineClosure.positive t7969 l7969
def l7970 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t7971 := AffineClosure.positive t7970 l7970
def l7971 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t7972 := AffineClosure.positive t7971 l7971
def l7972 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7973 := AffineClosure.positive t7972 l7972
def t7974 := AffineClosure.negative t7972 l7972
def t7975 := AffineClosure.negative t7971 l7971
def l7975 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t7976 := AffineClosure.positive t7975 l7975
def l7976 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7977 := AffineClosure.positive t7976 l7976
def t7978 := AffineClosure.negative t7976 l7976
def t7979 := AffineClosure.negative t7975 l7975
def t7980 := AffineClosure.negative t7970 l7970
def l7980 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t7981 := AffineClosure.positive t7980 l7980
def t7982 := AffineClosure.negative t7980 l7980
def t7983 := AffineClosure.negative t7969 l7969
def l7983 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,-1,1,-1,1,1,1]
def t7984 := AffineClosure.positive t7983 l7983
def l7984 : Linear 13 := ![1,1,1,1,1,-1,-1,-1,-1,-1,-1,1,1]
def t7985 := AffineClosure.positive t7984 l7984
def l7985 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7986 := AffineClosure.positive t7985 l7985
def t7987 := AffineClosure.negative t7985 l7985
def t7988 := AffineClosure.negative t7984 l7984
def l7988 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t7989 := AffineClosure.positive t7988 l7988
def l7989 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7990 := AffineClosure.positive t7989 l7989
def t7991 := AffineClosure.negative t7989 l7989
def t7992 := AffineClosure.negative t7988 l7988
def l7992 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t7993 := AffineClosure.positive t7992 l7992
def t7994 := AffineClosure.negative t7992 l7992
def l7994 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7995 := AffineClosure.positive t7994 l7994
def t7996 := AffineClosure.negative t7994 l7994
def t7997 := AffineClosure.negative t7983 l7983
def l7997 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t7998 := AffineClosure.positive t7997 l7997
def t7999 := AffineClosure.negative t7997 l7997
def l7999 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8000 := AffineClosure.positive t7999 l7999
def t8001 := AffineClosure.negative t7999 l7999
def l8001 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8002 := AffineClosure.positive t8001 l8001
def t8003 := AffineClosure.negative t8001 l8001
def t8004 := AffineClosure.negative t7962 l7962
def l8004 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t8005 := AffineClosure.positive t8004 l8004
def t8006 := AffineClosure.negative t8004 l8004
def l8006 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8007 := AffineClosure.positive t8006 l8006
def l8007 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8008 := AffineClosure.positive t8007 l8007
def l8008 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8009 := AffineClosure.positive t8008 l8008
def t8010 := AffineClosure.negative t8008 l8008
def l8010 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8011 := AffineClosure.positive t8010 l8010
def t8012 := AffineClosure.negative t8010 l8010
def t8013 := AffineClosure.negative t8007 l8007
def l8013 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t8014 := AffineClosure.positive t8013 l8013
def l8014 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8015 := AffineClosure.positive t8014 l8014
def t8016 := AffineClosure.negative t8014 l8014
def t8017 := AffineClosure.negative t8013 l8013
def l8017 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t8018 := AffineClosure.positive t8017 l8017
def t8019 := AffineClosure.negative t8017 l8017
def t8020 := AffineClosure.negative t8006 l8006
def l8020 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8021 := AffineClosure.positive t8020 l8020
def t8022 := AffineClosure.negative t8020 l8020
end W113Vega13.C00

namespace W113Vega13.C00.N7966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d865,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,81290,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2056d,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,85000,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,59856,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,4810,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,28230,0x110201011001,[.raw 2 0x35fdd7d 8 0x136020137020104]⟩,⟨2,0x289c0,0x110201011011,[.raw 2 0x35fdd75 8 0x136020104013702]⟩,⟨2,0x1e270,0x1001210100110,[.raw 2 0x1f777d7 8 0x137020104013602]⟩,⟨2,22364,0x1001210100100,[.raw 2 0x1f777df 8 0x137020136020104]⟩,⟨2,28271,0x110110201100,[.raw 2 0x35d7f5f 10 0x12e0207040132020104]⟩,⟨2,64372,0x110110201110,[.raw 2 0x35d7f57 21 0x5360530052c0a2b021e0219041402100f11013202]⟩,⟨2,61285,0x110010000211,[.raw 2 0x35f7ff5 27 0x130020f3519340a33283101270a240221041f021d081806113717]⟩,⟨2,21094,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205340f310a24021f021d0217021402121411]⟩,⟨2,194,0x110110001112,[.raw 2 0x35d7f57 21 0xf300a24021f021d02180214021214030f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7966.length) := [(1262,0,0),(2409,0,1),(4751,0,2),(4266,0,3),(2023,0,4),(4437,0,5),(2249,0,6),(3556,0,7),(2372,0,8),(1870,0,9),(2539,0,10),(2177,0,11),(4255,0,12),(2213,1,1),(3146,1,2),(1611,1,3),(3762,1,4),(2846,1,5),(3750,1,6),(2223,1,7),(3679,1,8),(3371,1,9),(2076,1,10),(3352,1,11),(1834,1,12),(0x119f2f,1,43),(0xc1bf5,1,47),(0x1e9af9,1,48),(1281,2,2),(2969,2,3),(4314,2,4),(2914,2,5),(3060,2,6),(2977,2,7),(1870,2,8),(2700,2,9),(2508,2,10),(2116,2,11),(3038,2,12),(2611,3,3),(2681,3,4),(3157,3,5),(1825,3,6),(3952,3,7),(1763,3,8),(2455,3,9),(4163,3,10),(2605,3,11),(5331,3,12),(32950,3,29),(0x1878d8,3,46),(0x37d28,3,47),(0x7adfd,3,48),(0x1d8dd2,3,53),(1452,4,4),(3770,4,5),(3002,4,6),(2753,4,7),(3224,4,8),(2540,4,9),(1970,4,10),(2828,4,11),(2874,4,12),(0xdc276,4,36),(1650,5,5),(2998,5,6),(3103,5,7),(1931,5,8),(2499,5,9),(2540,5,10),(1994,5,11),(3110,5,12),(1908,6,6),(2543,6,7),(3870,6,8),(3400,6,9),(2582,6,10),(3384,6,11),(1632,6,12),(1711,7,7),(2562,7,8),(2808,7,9),(3633,7,10),(2865,7,11),(3949,7,12),(2228,8,8),(4310,8,9),(3586,8,10),(4314,8,11),(1635,8,12),(1927,9,9),(3590,9,10),(4186,9,11),(2459,9,12),(2366,10,10),(3996,10,11),(4010,10,12),(0x225dd,10,48),(2202,11,11),(2532,11,12),(2786,12,12),(0x1df5e3,12,43),(0x11ab11,12,46),(0x8f8f8,13,36),(0x8ecf2,13,55),(90444,14,51),(0x9967a,16,51),(0x224a8,17,51),(24244,18,46),(0x1de16,18,53),(91158,19,51),(34271,20,39),(0x19687,20,43),(0x6a84f,20,48),(1220,24,39),(0x5c2b3,24,46),(0x39fe6,25,52),(51672,29,43),(30610,29,44),(44821,29,48),(0x96586,29,51),(0x2faba,29,54),(18639,31,51),(0x1aed3,32,36),(0x33007,32,51),(25511,32,55),(0x4bffb,35,36),(0x4dd20,35,55),(0x3756b,36,43),(0x134416,36,46),(0xa6c4f,36,47),(0x27a7dc,36,50),(0x5167f,36,51),(0x193dd3,36,52),(0x2142cb,36,53),(26502,39,51),(80424,39,52),(9611,39,53),(7586,39,55),(11949,42,51),(0x17deba,43,46),(0x4a630,43,50),(79840,43,52),(42076,44,52),(0x632cd,44,53),(0x32491,45,52),(0xa7a46,46,48),(83691,46,49),(0x2b5aa4,46,54),(0x1a449d,46,55),(0xd826c,47,51),(0x568f9,47,55),(0x47fb3,48,48),(0xfb659,48,51),(0x58f62,48,53),(0x2c224,48,54),(0x211a1,49,52),(0x4165f,50,52),(59008,51,51),(0xc21c0,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68221,![2,-2,0,1,-2,3,1,1,-2,-2,1,-4,-1]),(1604,![0,4,15,27,3,2,-23,4,-14,-10,1,0,40]),(230,![31,-36,6,40,-10,16,-20,20,-34,-22,11,-26,35]),(49448,![1,2,2,-2,2,2,1,-1,-2,-2,-4,-3,-1]),(411,![12,18,22,-16,19,20,6,-10,-20,-21,-40,-29,-14]),(12,![11,-24,10,-27,14,4,-13,-40,-1,-15,-2,35,29]),(878,![40,-6,-37,-10,29,-20,9,-1,-12,11,6,-6,-12])]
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
theorem conclusion : AffineWireTree.Solves t7966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7966

namespace W113Vega13.C00.N7967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ffc66b9db2c1ad0a278,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x3561346de8d8aa975cd0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3ece6d317ef941a18320,0x110010000211,[.raw 2 0x35f7ff5 27 0x130020f3519340a33283101270a240221041f021d081806113717]⟩,⟨2,0x131d73e87d1851954818,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205340f310a24021f021d0217021402121411]⟩,⟨2,0x3284233a2644338223d0,0x110110201110,[.raw 2 0x35d7f57 27 0x5370a30052c0a2b0a22061e021d02180217041404101e17013202]⟩,⟨2,0x1c2cec892f2610ba9a18,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x21490a8dbf96bab2ae18,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6e7fab3d1fa24dbbbe40,0x110001021011,[.raw 2 0x35fdf75 33 0x13702323502933401c830322f322b042a0529062632241e1b501901dc1805bc19]⟩,⟨2,0x93de9f828031025b778,0x110110201100,[.raw 2 0x35d7f5f 10 0x12e0207040132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7967.length) := [(0x33afc108d6922893f650,3,38),(0x3658cc5482b90f52b3bf8,3,47),(0xa36817ad4ee32182b760,12,13),(0x2d2b09df83d9935cf440,12,14),(0x405b928b7733ae1e05b0,12,16),(0xb5fc3585cf6fb5a09d0,12,17),(0x66159a8b85fad2c1c88,13,51),(0x696a0bf443750dfd15f8,16,46),(0x967524a7f3dfff9cf30,16,48),(0x3884b44ec7c3a97d4b10,16,51),(0x1122dbe18885e91681688,16,55),(0x57e4e8acb03fbb098fa8,18,46),(0x311a4ee172ba5c1be040,18,47),(0xb70ec004b02011228488,18,52),(0x196e3ac8cfaccd87b38,19,39),(0xdb2c96069e93d625b450,19,48),(0x9ad6c28dfe7aa942acb8,19,52),(0x9038d35cab17c31240b0,19,55),(0x2d3d59c6987710203a00,20,24),(0x11ec7bc8545f820a160,20,38),(0x6e692dcc119b41231cc,20,39),(0x257bdef8c6fc0b87278,20,40),(0x211ab81f0f09e140aa80,20,46),(0xf73e6317f1e231b9f350,20,48),(0x115171a1593128b1d550,20,54),(0xce17f938534078ebbc60,20,55),(0x62b31b8b061269c1e1a0,21,36),(0xdd1b4e7ad53118bc5a8,21,48),(0x311d15d8d78484094738,22,48),(0x241ca0c90cf5fc02cc78,22,55),(0x1a5bdabc4cc59e6a0b18,23,44),(0x6b8f17f8550bc42a9da8,23,46),(0x3ba5b79e5038c3c434d8,24,46),(0x9ff35afa5ed7392fc30,24,47),(0x2b56e2560b743e50dc00,25,25),(0xbac86e81e3a633455d40,25,36),(0x3948d4a2c6296ddff96,25,39),(0xa0ca1381737d66dc39d8,25,50),(0x399d65e0603e853cfeb0,26,36),(0x119051c4d201d5b7096,26,39),(0x7ad38db56e01e0e398b0,26,46),(0x19c157517e625968e80,26,48),(0x3cafe9b7196e95d60808,28,46),(0x46878e7ec7cd501b330,29,29),(0x7a3b4c73eceb0101dc0,29,30),(0x48aac8b1f6982b8e0df0,29,36),(0x296118fb42b624b0ef0,29,39),(0x39fe0389687aa24198e0,29,43),(0xe7cf6ef9e39cc88f77a8,29,44),(0x23834f44e16505d1a8b8,29,50),(0x820827cde2799121d0a0,29,51),(0x5b5bb75688852fa78df0,29,54),(0x30307a2d477ee4529d80,29,55),(0x173ba473b24b53788a0,30,46),(0x1a87b141737bdd741240,30,50),(0x56e8e48bf4669e47d8e0,31,46),(0x151a8fe9500e227835bf0,32,36),(0x24a81e9865882fccaa4,32,39),(0x4bdf2593aeced7c37ca,33,39),(0x3b292126b515955da0c8,33,46),(0x2221de7847e9ab130cc8,36,42),(0x29330f9f21bcd61ffd1b8,36,52),(0x17f32a3690d9598d78098,36,53),(0xef14401fb3248d1469,39,39),(0x6fa8087a0452fddbab2,39,43),(0x6428db15ef12e9f2747,39,49),(0x2254e472479bbe8d94b9,39,51),(0x2bf66121538d99ff3759,39,52),(0x470105eeeb56d951056,39,55),(0x5e57c66e0babe9e3f68,41,51),(0x4940f6825d6bcc9bcb0,42,48),(0x336c99fb1c130e861b0,43,50),(0x14952a5ef0638a529d0b8,43,52),(0x468e89f3bebdc87ec768,44,44),(0x142fac397c08dc5cbdba0,44,53),(0xbe0b37890931d93768a8,46,55),(0x79b2dc37505d4cd653a0,47,51),(0x3b18ff8dcea8cf7f42570,48,51),(0x5dbecbca3b196b59627c,50,53),(0x1f3ba26b0839b648452d8,51,52),(0x9726599b641ec91b568,51,53),(0x223934376f0b80b0f752c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7967

namespace W113Vega13.C00.N7968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7e003b7b5e4ad894,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11f2ca6dbb16ee4fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfb38b4a366c750e,0x110101000112,[.raw 2 0x35ddfd7 14 0x1340133012c022408012d020304]⟩,⟨2,0xc1036476a873c8f8,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x2e62361a807c3538,0x110101200110,[.raw 2 0x35ddfd7 39 0x4bf3602c533193264304b2f02c52e062a0e2706d22401e62001c81d01a01906b919012d020304]⟩,⟨2,0xcd240c4efcd866b8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x18df943131939155a,0x1001010100210,[.raw 2 0x1f777f7 21 0x13602053305310530052f0220021f021d04180a11]⟩,⟨2,0x2c71c508f2d73eb8,0x2110101010001,[.raw 2 0x35dddfd 8 0x12f020136020304]⟩,⟨2,0xa8cef277c3cda46,0x110101011201,[.raw 2 0x35ddd7d 21 0x53305310530052f0220021f021d04180a11013602]⟩,⟨2,0x4cb15e8d45f727a2,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12f020304013602]⟩,⟨2,0x3d363425c5ca0ae8,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0xa90c95866bf1abc,0x1000110200110,[.raw 2 0x1fd7fd7 27 0x1360224040a31052e052d0a2c052b0420021d0216020d0a030f15]⟩,⟨2,0x173d82ba7c28a38a,0x1010110200110,[.raw 2 0x1dd7fd7 14 0x1360224020a060131012c012b06]⟩,⟨2,0xec7eb01d0ed55c4,0x110110000112,[.raw 2 0x35d7fd7 19 0xa300a24011d011b0118011401120a0f013102]⟩,⟨2,0xe195f8fc3d9a5e2,0x110110001112,[.raw 2 0x35d7f57 21 0xf300a24021f021d02180214021214030f11013202]⟩,⟨2,0xa2c2b506c92525c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5d63f3442e793db8,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205340f310a24021f021d0217021402121411]⟩,⟨2,0x40458184569e8130,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x4ab1f76e2c4f94d8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7968.length) := [(0x2f3e2beafe979d7c8,1,24),(0x394931d3365a99850,3,13),(0x413df6f05a9127d60,3,15),(0x24346c3637124bde0,3,26),(0x4b40a1048d3d698b0,3,33),(0x72e8564a29b87e1c,3,38),(0x2bd209d010fae790e,12,48),(0x159c5955c189fd6af0,12,51),(0x1907bea652bd1d2a0,13,47),(0xa42e457710cfb21a,15,46),(0x19836d9b53b6f63d8,16,24),(0x38abc48669c9788c2,16,47),(0x4247d4dacefc1220,16,51),(0x48bdaee4427fc372,17,47),(0x1b8e53e6b89745e46,18,51),(0xc725023c3700cc62,19,47),(0xaa6a1a917973f318,20,24),(0x1b8e53e6b89745e46,20,51),(0x15afadd629c6dfa78,21,36),(0x74338da46ccb31b2,21,46),(0x8c688b93f5c96f8,24,25),(0x35635b7af1d03bac,24,35),(0x119fc9f92f2ced15c8,24,36),(0x2840133c9d4af966,24,39),(0x268950dfa01890a22,24,46),(0x380973e0fc4d711d0,24,49),(0x4748915e445cb45e4,24,54),(0x229763dfb8a429bbc,27,36),(0xd92a1c0f0e1874c,29,38),(0x2acc26c1c38720e4,29,39),(0x1aa09426bafa1dfbc,29,43),(0xf0e50c1ef5d65e06,30,47),(0x7f0d345e2bb576d4,31,36),(0x4a1cb37b34cdafc20,31,46),(0xa10c6266e3e6cf6ac,32,36),(0x379b3b63f23271052,32,46),(0x270635b6f0b622ef0,32,49),(0x601108097968e7c5c,33,36),(0x11a103fb8e290e10,33,47),(0x3a7345127bd40a1ea,36,48),(0xe57466a12d636986e,36,50),(0x12846b24587aa45a8a,36,51),(0x733bce6da070e64fa,36,53),(0x29abebc43b66a286,38,46),(0x33f217cf92cfb350,38,54),(0x307d02da4c70c3e,39,47),(0x45c3a61823441a3e,39,51),(0xbffbd1ba242415,40,40),(0x11524374290a4e22,40,45),(0x2d90bc28972bc79b,40,50),(0x12280e21b0ffbfc3d,43,43),(0x637ba909cd74b724,43,47),(0x315173e98b4f4b2c5,43,49),(0x8522e4c1a6e295eac,44,53),(0x243cba44b4610993c,45,45),(0x38453d751885d6bdc,45,46),(0x51787bf2baa6d35b,45,49),(0x3869696c8d5b1a27e,46,46),(0x183a1315595c2c382,46,48),(0x1cb059fe618293e64,46,50),(0x5a63543e85b93a62b,46,54),(0x50bdc86a79eadd31,47,48),(0x1e8b181bfed3a2279,47,53),(0x54ea4d22979020b53,48,51),(0x1f2965c7da4f8b688,49,53),(0x311f074107749aac4,50,50),(0x37b698a973eaa1d31,51,51),(0x19a60f2c1597ec615,51,52),(0x92532eb3d35147a53,51,54),(0x62a493900d38a8a00,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7968

namespace W113Vega13.C00.N7973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x80fcf8b55fd487b6cc88c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x14c961a719f00948403a16,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe43dbc90965d4aae38476,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c0fe6d8ccfb567e49b140,0x110101011002,[.raw 2 0x35ddd7f 21 0x139020537053505340530021f0419021802140a11]⟩,⟨2,0x94be152dd6939a9132524,0x110101001112,[.raw 2 0x35ddf57 19 0x538053505330221041f021d02140f0f012d02]⟩,⟨2,0x2d0ec5d80d90dee103d30,0x110100201110,[.raw 2 0x35dff57 12 0x136012e012c06012d020604]⟩,⟨2,0x1021d759733aaf6a2268d2,0x110101000112,[.raw 2 0x35ddfd7 28 0xf384b370f351e34012a3c240421181f121d0614018215012d020304]⟩,⟨2,0x10b728061da552c5ec60,0x1001010111002,[.raw 2 0x1f7757f 28 0x12d0203040f384b370f351e34012a3c240421181f121d0614018215]⟩,⟨2,0x170062af98f896435f6d80,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0xb019f9b98dc620dd7efc,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0xa7e5f556ef65279d9dc9e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x409a373f592ce49e64f50,0x1001010100112,[.raw 2 0x1f777d7 21 0x537053505340530021f0419021802140a11013902]⟩,⟨2,0xa917f0432f9efe29fbb2c,0x110001000211,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x90dd669b1a1c9ced0b3c,0x110001001211,[.raw 2 0x35fdf75 24 0x1330219382d342d30022901260a1b021a08192e18018c13]⟩,⟨2,0x140c0d58e10489be60aa50,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7973.length) := [(0x40ac3093602a189fb1211c,3,13),(0xb5121539d66224f1a5040,3,40),(0x519984084b376fa13358b4,6,29),(0xd05342a8ba072619e77c4,10,39),(0x1437e1ebe3c793d2b330,12,22),(0xf1030bd79dcc329e55394,13,13),(0x518c35f8ea9145f974b40,13,20),(0x9b0c8f04e70399518e8ee,13,51),(0x38408a64b940783ccaab28,13,53),(0x11b0a6798093360850fc9c,14,48),(0x240721b05e1f85f6ff71c4,14,51),(0xeb4eef8963628b855cdc0,14,54),(0x974c87a641088a10fd444,15,20),(0x23d0105369fdd3b0a29548,15,36),(0xbde4a9e8dae2350482d9e,15,53),(0x11c29b351802f128d6884,16,20),(0x219bc3c5f9009a4bb7b8b4,16,48),(0x149d511a19a00a1e3c9160,16,54),(0x7a41c52705b9a22742cbc,17,29),(0xb5c9531b2e1642c857bba,17,54),(0x13e8ff05bacda0bff9a8be,17,55),(0x3c45ca97f42936b2088050,18,54),(0xac6de9346b095a6a0ee18,20,25),(0xac6de9346b095a6a0ee18,20,31),(0x2937b0d5204206012a9a54,20,36),(0x14a3333cc910582e50802,20,38),(0x10270c5119a5b777e588d2,22,48),(0x3c1f2b4a127e948141fec,22,53),(0x31e06b2c9618b4b4a0f2a,23,29),(0xcb76600223792ad5dbe34,24,29),(0x743a59edcbf05c996de36,24,39),(0x37ce61f6dc6932a8c184d0,24,46),(0x17fe01659b12930dcacd60,24,52),(0xe41a7df411bc7e2808ef4,25,25),(0xd7e97377f657b24675000,25,29),(0x1fd76f9cadb7f78720008e,25,50),(0x83e60063c873f707653e8,25,54),(0x2e6c08fe310d8e53592a42,25,56),(0x8509ac6964b369290ddf0,26,53),(0xe2b23032501c4a97065ea,26,54),(0x9d8bbb8673fedaf7c049e,29,29),(0x22d96cd9f1cc0bdd122d36,29,31),(0x20c8b3198a1b7af329578,29,38),(0x2cdf2a9290a1a3c3d612d,29,39),(0x115611cc4fd70acd2bfb1c,29,43),(0x31f4c6483271d60d6d20ba,29,44),(0x1424b8692b2d625136ac75,29,56),(0x2347105c4617a200abf988,29,57),(0x332263a232972ac7fb308,30,56),(0x69a26a4cd1216bc68b3d4,31,47),(0x634b75f17d808820f38b0,31,57),(0x39b1b51585c781b2042ba8,32,36),(0x104648ef70cbbd4c9d0ba,32,39),(0x21aad1137e553f6db4455c,32,46),(0x2b788604dea7e183e71570,32,53),(0x1f822bf5155cf7515ef2f4,33,36),(0x7442bd2d9b4d25ceb9c52,33,54),(0x10003f6ae8b0939e961b8c,33,57),(0x16070ce8d382f74e007cd4,36,38),(0x15ed2d4af9de5badf1ed,38,39),(0xbe45116e9f98a116014f,38,46),(0x55afeac8edc1efbf0430e,38,53),(0x53e3166e972fbf8b08c78,39,51),(0x5611b90193e403c0cb3d2,39,55),(0x1137fe4a665ceaf5417cd,40,46),(0xe288801289f94ce14db7,40,48),(0x379602b1c33f041221da,42,48),(0xb0ff067df8f9af4442237,42,55),(0x1c6686f8c310a330d92d7c,45,45),(0x926ef0332f31fc7bb89e5,47,51),(0x115b9710fa04d2d18e9fce,49,54),(0x87c585cf88a1bd910117e9,51,54),(0x330871f84619cb1bd30103,52,56),(0x964dec392e3c734324fce,53,53),(0x12585df2dd4b8584ced522,54,54),(0x91ccf9e4ae4ddbaa21b5f,56,56),(0x58a0890c7653da45095259,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7973

namespace W113Vega13.C00.N7974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5a9b08d1f3ae93a947018,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x670b6f51f9769eca1c6f8,0x110101001112,[.raw 2 0x35ddf57 19 0x538053505330221041f021d02140f0f012d02]⟩,⟨2,0x145ea3ecc53421b71fc4a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4342b6777f58c40c8b68,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13402012c020304]⟩,⟨2,0x13031e3fd124cf47ec556,0x110101000112,[.raw 2 0x35ddfd7 28 0xf384b370f351e34012a3c240421181f121d0614018215012d020304]⟩,⟨2,0x79f84a479eb5cf1e030fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ef53d3f608ff93e10636,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x1051eaf546ceea9776a6e,0x110101200110,[.raw 2 0x35ddfd7 34 0x64397d3801c8374b3601e12e022a042904271420501e501d281903db19012d020304]⟩,⟨2,0x1998b5ebfd9b04a8add56,0x1001010211001,[.raw 2 0x1f77d7d 34 0x12d02030464397d3801c8374b3601e12e022a042904271420501e501d281903db19]⟩,⟨2,0x2bcc86b15444aa5a5ddfe,0x110101010201,[.raw 2 0x35dddfd 23 0x53705320530052f0220021f021d04180a110139020304]⟩,⟨2,0x346388845d993fc6fbd64,0x1001010201110,[.raw 2 0x1f77f57 29 0x1390203047d327d30192e0429012801fa2432200a1d281c0a1901fa15]⟩,⟨2,0x4e5d8928be5a9ab3bb6e2,0x1001010100210,[.raw 2 0x1f777f7 19 0x139020a330530052f0220021d041802170a0f]⟩,⟨2,0xe9954c86590c92c4fb36,0x1001010101210,[.raw 2 0x1f77777 23 0x139020304053705320530052f0220021f021d04180a11]⟩,⟨2,0x64db8a10e19bf2628bce2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x2b69947eb16d241f3e01c,0x110001000211,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x382111df04c473713186,0x2110101010001,[.raw 2 0x35dddfd 8 0x12f020139020304]⟩,⟨2,0x122cea29803d64ff5589c,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12f020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7974.length) := [(0x25e84d560a8334c013022,3,38),(0x104aaa6716d79ea1ad21a,3,40),(0x5ea36e28076d15f3f896,10,38),(0xb8e9923deea62700740c,10,40),(0x6ee6f21628c79cf4a4120,13,13),(0x4d0648386da25a0be8dc,13,20),(0xe44f8f0e759ba592aa80,13,29),(0xeed347e29da2362ed41e,13,39),(0xea3988bda9223e8cfc,13,40),(0x49ee51a7f39e0d7152b7e,13,47),(0x25cec0ccd65766804750e,13,49),(0x609827b3967525cbe53aa,13,53),(0x8d1578d88a616b4c35eca,14,51),(0x57a34b1c9fe11f3884126,14,54),(0xb28f9fb2f2b1c3fb4fecc,15,53),(0x6707f0cbf177cf31eaa98,16,24),(0x1c2531c1a193c5bf14fc,16,47),(0x8c00ec5bcfa95edf0bb08,16,51),(0x8dc449f8a4c53dad930,16,55),(0x31b640506778d795103a4,17,29),(0x1563988cdc122c3f409be,17,54),(0x10659cec1a9b6877f4b34,17,55),(0x4ab4a3483ab51b5e75ef0,20,24),(0x82013901d03955ad9476,20,39),(0xc82626e125aa73d9b2930,20,48),(0x3f736c5551015976e8170,20,51),(0x3d0522e7c043868352be8,21,36),(0x8753053327fad95399ea,21,47),(0x4c19fc1792d41a24cf39a,22,47),(0x171c1f4f68e77ee10e180,22,48),(0x10f90dd30f203a97a145a,22,54),(0x1fc15a6450b1d776706bc,24,25),(0x1c58af0b3ee64335c3c6a,24,39),(0x123a4c46133360a8edd838,24,46),(0xb742996b28348142a9ece,24,53),(0x1987c5cce2b17e99891266,24,54),(0x5fc0296491c5a5c78f238,25,29),(0xc952b35c1fecad4ca30b6,25,50),(0xce4219ca34fd7e921ba34,26,47),(0x935e2ea5d388ff8f65a2,26,53),(0x25a2ffcaf2c0030d35434,29,29),(0x1ded6df16b6a1e4ce8260,29,31),(0xc66d341c1d21bd2d0c60,29,38),(0xae96e902e3d66cff92f0,29,39),(0x10ffabaaacc70e48e4878,29,44),(0x5979e99e2b8859da7ed22,29,56),(0x59654a6de80711473686c,31,47),(0xff4f030cd6702e4dbaec0,32,36),(0x8c3dd8227d7c790c1970,32,40),(0x102a9c486bffbf5c12269e,32,46),(0xce933ad71844a7aecccf0,32,50),(0x40232a23abfdd5231772dc,33,36),(0xb540a59bc15f94e90fab0,33,47),(0xc5af779fc2ada12ae520e,33,51),(0x830c396bb663e6f55f142,36,38),(0x1ff33a46efa34be87d07c,36,42),(0x24c82303d536285c88e98,38,46),(0x25b7a3555d5e50763d51,38,49),(0x655ecabe0383f45b6021,38,53),(0xd59ac1b11c2693316bcc,39,51),(0x2676ea990a09e3ea1c01d,39,55),(0x1374e6e61882e00eb1623,39,57),(0x8ae0c8d52d159465cd28,40,45),(0x92ce4c3802488e438da7,40,47),(0xa6634b43c5051de72658,42,55),(0x12289840af7c8fcb38f032,45,45),(0xc743cdf34fe0c5bd5a48a,48,48),(0x6fbea03a05b074de99dba,48,53),(0x9ea08ed54a835fa944398,51,53),(0x26ee0498dcf780ad9bef29,51,54),(0x8cee0293453fd8c18ccf5,53,54),(0x104f28cb0b9c6165009666,53,55),(0x8c770361810d21f086223,54,54),(0x37b90a142e72967420868,54,56)]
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
theorem conclusion : AffineWireTree.Solves t7974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7974

namespace W113Vega13.C00.N7977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x16e91892f9add0fef2db50,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x26452b0e0147bb6c922e20,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x281f15c1c8a322169a41b6,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x322b31eadda231dd80e9b4,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x4812f39d0555987f0baf6e,0x110201010001,[.raw 2 0x35fddfd 23 0x13a02193819370a360f3201272824021d041910181413]⟩,⟨2,0x31818bfeadf63d79f184e6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc1f3d69d4a5e7e12699b6,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d021437193605330532052e01270c1e021d081c3713]⟩,⟨2,0x5caec82190ec0c4b210ec,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x25a3283ad5655f052bc88c,0x110100201110,[.raw 2 0x35dff57 34 0x7d383737028936463002f72e05271e23221e381d26190616061303db19012d020604]⟩,⟨2,0x59ce64d809a3de9768276,0x110101000112,[.raw 2 0x35ddfd7 35 0x9c937193503f434092a012707e82402a21f01c81d0a175a1450120da417012d020304]⟩,⟨2,0x4eb237c0ed2846d1b8b10,0x1002100110100,[.raw 2 0x1fdf5df 8 0x134020138020604]⟩,⟨2,0x6c1b46e062eb3f6160a20,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xb4862a5ed315035ad0f02,0x1001010100112,[.raw 2 0x1f777d7 23 0x537053505340530021f0419021802140a11013a020304]⟩,⟨2,0x1a98292379340ae4e8c65a,0x1001010101112,[.raw 2 0x1f77757 19 0x5370535021f021a0219021802140a0f013a02]⟩,⟨2,0x24975b92090bb4afbf596,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1340201380224020606]⟩,⟨2,0x3948a3dccb37b03e3627f4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x419e7bf76cde2dff6d2e2,0x110001000112,[.raw 2 0x35fdfd7 32 0x13702413801af36503501ff2d072864244c1f461d601840172016061003e019]⟩,⟨2,0x91a06aac59757089f314e,0x110001000211,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x11562cea5b1f029495aee0,0x110001001211,[.raw 2 0x35fdf75 24 0x13302553432300129022632240e1b18192c18040f01aa13]⟩,⟨2,0x1545b499f31392b87dca3a,0x210001000111,[.raw 2 0x3dfdfd5 27 0x137024b3a4b38193632354b2b0427012664241e1932181e0d7d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7977.length) := [(0x14de7399e4ea1faa59b1f6,3,40),(0x1d797b7213edebcdc5f6f4,13,13),(0x23133e764e2e087159b380,13,14),(0x23d58478bf4d745de617f0,13,29),(0x245719cc1ed12e3cf9465e,13,53),(0x2f01b4847d0772df665806,14,51),(0x405dcd323f10711a1c737a,14,54),(0x1fba34ae399385dc71e882,14,55),(0x5b1418f0d862c051bb441c,14,56),(0x1e2ff2999b64ed52b926b0,15,20),(0x5a43e21bbf6aa49a2dd64c,15,53),(0x9d8a7d75bb97742dcf396e,16,48),(0x1e0f06742dcc6650459b62,16,51),(0x4ddc0bf38517a7ccac72ba,16,54),(0x9e84d647675996a39c4b86,17,54),(0x216916be543ab3bd9babc2,18,51),(0xdb0bac5243f6751078ca8,18,55),(0x1967bb849ec80e9957775c,20,24),(0x56aa057f022da40daf224,20,31),(0x3cf81df88383a0c5e269c,20,38),(0xe74078970d0b4bde8afe,20,39),(0x40b5f4665e81743adfb1a2,20,48),(0x720985ed5567ef993a6940,22,36),(0x294963d0a55b57374c2e36,22,51),(0x564d1a61863f4c6906726,22,53),(0x375dd4da529ce0eaea660,23,32),(0x2c851f248b2f2c28f054e8,23,57),(0x50bd0d41e945837bd781b2,23,58),(0x239ec22111938708a85c44,24,24),(0x11dd0fbbf6d3d8a612260,24,30),(0x3aa0b113520df157a1e0e4,24,32),(0x1af72fcdf3d418c4697d54,24,39),(0xdbf41b7a57ec4619e6d70,25,25),(0x221db48ba2e2e2a611d864,25,29),(0x442b1701e3457996a5af8,25,39),(0xac2e5ba231d56186996228,25,50),(0x2a1fc5f9b9df45d07ace1c,26,53),(0x7b809406462df7d663564a,26,54),(0xd077ea369640e19f2134c,29,29),(0x235d9e21f387b758a11c94,29,31),(0x868b6a906f240f1532aa,29,38),(0xb989df42213d847ee9084,29,39),(0x727d985c5a3f28b0ccb648,29,43),(0x511fcbbdff69475d5ffd0e,29,58),(0x1e74dce884a3b06e642e,31,51),(0x24a6c11db7f4231f26dca0,31,54),(0x98b6fd5c3fe96f9f62838,32,39),(0x17bef7efd0b47b3e4721e0,32,43),(0x3735a30e6a1c174d7f8f24,32,46),(0x9a6c8f240f87e8c60b7b78,33,47),(0x60783fb6ea3750479d5e08,33,51),(0x46dfdf800ebff6c1b5a254,36,38),(0x9147e58c7361ac4c21520,38,46),(0x4f9319abb4c47398ffdf2,38,50),(0x1a071be4dbe8be41278d74,38,53),(0xa0a3cdf18b3fcd9946989,38,56),(0x1080310f77bd9d466f8ba,39,39),(0xf19e3252070ed6220ba4a,39,54),(0x30c7c19f6daa04a7773671,39,55),(0xcadda912d275097466727,39,56),(0x12e05378331108423a9eca,39,57),(0x4867aa7a9a84142d8ba8,40,49),(0x1ad3f81fbfae3a7850f29,40,51),(0x45d1f1a407092be3de4dc,40,56),(0x1c54157577e465d58a7e,40,57),(0x1a1d7dca67c64b965b803,40,58),(0x4c4cdfe4a88900a9f1b47,42,55),(0x175f7c195cde4a670a02f,42,58),(0xd7c0c1f3cf9e3f06901df,43,43),(0x4843c684953f79beb577d,47,57),(0x358b2ad367ab6cc591af83,51,53),(0xa4cbdcf119038d1039dfc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7977

namespace W113Vega13.C00.N7978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x262179ac23c3dba8e4d0472,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x12775d54b97580edd5592d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c9753629dcca370a641ae4,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x4218af530435c9211fdadfe,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x639379c50baaa9d6787af0,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d021437193605330532052e01270c1e021d081c3713]⟩,⟨2,0x18889a097ae9b35f2381f7c,0x110101010201,[.raw 2 0x35dddfd 19 0xa37052f052d0220021f021d04180a0f013a02]⟩,⟨2,0x78eee8f542679b5fb568876,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19db33104f85af915d9721a,0x110101000112,[.raw 2 0x35ddfd7 35 0x9c937193503f434092a012707e82402a21f01c81d0a175a1450120da417012d020304]⟩,⟨2,0x2c7d31e227ee355f3304ba,0x1001010201110,[.raw 2 0x1f77f57 27 0x13a027d37192e7d2d0429012801fa2432200a1d281c0a1901fa15]⟩,⟨2,0x5933cb2efb40f7e434ef866,0x1001010101210,[.raw 2 0x1f77777 19 0x13a020a37052f052d0220021f021d04180a0f]⟩,⟨2,0x2ddb4480db986b6e3d7fb8,0x110010001112,[.raw 2 0x35f7f57 35 0x130020304193503f43409c932092a012707e824641f01c81d01c8175a1450120da417]⟩,⟨2,0x11584ecf0828a621a714ec,0x1002100110100,[.raw 2 0x1fdf5df 8 0x134020138020604]⟩,⟨2,0x64b7407359fe7378fd9fee,0x110100201110,[.raw 2 0x35dff57 25 0x53a053805370a36142e021e041d021902101913012d020604]⟩,⟨2,0x1026925becc6bd433f34d56,0x1021011010011,[.raw 2 0x1f75df5 6 0x13902012e02]⟩,⟨2,0x4684aa01a9dd42f5797d104,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x9cdb1d74d4a4999341d5ce,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x329b3254557b39fefb19862,0x110001000211,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x12988b897f1909ee8789cba,0x110001000112,[.raw 2 0x35fdfd7 32 0x13702413801af36503501ff2d072864244c1f461d601840172016061003e019]⟩,⟨2,0x11f60d50a02e1aa0d1a2eca,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013a02]⟩,⟨2,0x6c1b89b7609bee3b37c4f6,0x111001210001,[.raw 2 0x357ddfd 29 0x193705350532232d0a2c0126322308200e1d081c02164117013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7978.length) := [(0xfaa14949e78b07510f599c,3,22),(0x2a19bed43597c54bf5cc4c,3,40),(0x56e0ca82393531d9f6ebd30,6,29),(0x1896d8709b4a0e79cb833d4,13,13),(0x1752f84f72ce30710dcbec,13,39),(0x81900a58c29e6ec4a2b2fb0,13,47),(0x5b2c1a59694ff51fadaf3e,13,56),(0x7b6fc1e11bfaac2aabfb3e8,14,47),(0xe6627d73165dd4b9ea33e6,14,51),(0xd62fb865d752e9948b69534,14,54),(0x4282b08b26aced1c5e76782,14,55),(0x10e292096502afb7d341e2e6,14,56),(0x1ef0460ca1f1eb6d7469aa6,15,46),(0x84764263a47833c948b26da,15,53),(0x15474bd036e437b2ff1c7a,15,56),(0x40c42f62921988de2b3b02c,16,24),(0x26b8b4b384821bf60d4032c,17,29),(0x21f1261954d5cf3206b6ee8,17,54),(0x2bf0b76ec0f59728903c9f8,20,24),(0x38e7288a397529534b7ea24,20,36),(0x5f0ff52f22348eaf37f55a0,20,48),(0x2a617b6f0a1a1a655677888,21,36),(0x15ae212fd923d60480c9790,22,36),(0x25664d348243a51a10bd13a,22,48),(0xa761329914a4922715ebc6,22,51),(0x91e42279faf30359ce90b6,22,54),(0x288c9272e6898bf301bc736,24,39),(0x311816f87d2582fff4232a,24,41),(0xd627f372d4ec2e809273c28,24,46),(0x14e1111e665d0c38cff1dcc,24,53),(0x7974f07a1e6a93e72c96594,24,54),(0x75e8c9474671078a61f74a8,25,29),(0xc4315f701ace8e1b6b972a2,25,50),(0x5ac231749de4a7697162e7c,26,47),(0x2452612c3cebb9088fc0ad0,26,53),(0x22ce3ce54af46933f667940,29,29),(0x2ebf3ee295a310d4768ef28,29,31),(0x5587273f1132c00da1b1a0,29,38),(0xa5c859f19027986a784f8a,29,39),(0xdc5063530c89c9eb69a1f2,31,47),(0x64c7a99de4fca69f811cd14,31,55),(0xbb07446824f13f636a05b8,32,32),(0x140c6b8ae5a743c8e6d69804,32,36),(0x86bf23c84da68d7f4ab7b6,32,40),(0x155b95c92434fca27730b986,32,46),(0x60cdc062fe81bac5b87c208,32,50),(0x1ed4f09a3c47cc7e9903e3c8,33,36),(0xcbd5bc1f0495d95f4e5804a,33,47),(0x8d01fec80912900497a9e28,33,51),(0x3994e643a27f1d122c40842,33,54),(0x3e52dabca2d35cf27e99068,36,38),(0x2d82e3aa144c60e6c3c5f04,36,40),(0x15abbefab24f1acf76401f0,36,42),(0x1be414470e33e96c904bf9,38,47),(0x15f4d64b66a41b22a35d6e3,38,50),(0x554d2aec37bccc771b52d2,38,53),(0x15734022f5c70887fd14af6,38,56),(0x10fd659e6bf20688be44c1,39,39),(0x9e650816c00236348f6fd4,39,47),(0x745da5828e1bc7a3c5a977,39,51),(0x40e8bc821cea2c7067e67d5,39,55),(0x7b57d714683a61af2c5502,39,56),(0xef202cde7703f7451008d3,39,57),(0xfa58e8bee273ccb6476065,40,56),(0xc76859c221f95f4acd25ce,40,57),(0x12f471c7fac3069cbb255f5,42,55),(0x2693ba38423b7f007694c8,45,45),(0xa3c7890631c2ea6083e2e38,49,49),(0x2dbbc9a1b1509368709fd72,51,53),(0x109e35e28258e2cc1eafca2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7978

namespace W113Vega13.C00.N7979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7bb1cd02a90ee,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x1d8ee5f9ac34db0,0x110101001112,[.raw 2 0x35ddf57 41 0x3db3903db36193503db3410b43303db2f092a0127058a1f02fc1d01c817028e14461217d11b012d02]⟩,⟨2,0x3b62c97fa3376e4,0x1200100111100,[.raw 2 0x1fdf55f 25 0x1e390f36053305320a2f021a04180211040f080d2315012c02]⟩,⟨2,0x5246dfcbfe4822,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf70b44a612fbd8,0x110101000112,[.raw 2 0x35ddfd7 39 0x643905bc376436193502ac347d32642f092a012703902402841f01a01d321409b01b012d020304]⟩,⟨2,0x2643acc78eb114,0x1011011210011,[.raw 2 0x1d75df5 27 0x1280a210a200a1d2a190a160a150a140a0f0a0d3c0a6917013902]⟩,⟨2,0x1c79fe210ed8ae8,0x1211011010011,[.raw 2 0x1d75df5 22 0x12a01290128012701261421141a460d01af11013902]⟩,⟨2,0xdac2ae8f00903e,0x110001000211,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7979.length) := [(0xab420e79b014,3,38),(0x6d2dcbe06240fe,3,40),(0x9ae9fab03147b9c,6,29),(0x4d591da4daafd0,10,39),(0xdc3bac049c8fe34,10,46),(0x9a72415603b6cd6,10,54),(0x29a2111d8b3adfb0,12,12),(0x487a29199efe148,12,24),(0x247e58ca6e7a5c72,12,54),(0x3aaf886136cf0a8,13,49),(0xddb06c59be51d2,14,51),(0x3710c49e70a46da,14,55),(0x7d44d761edca7e,14,56),(0x490c58207af430,20,20),(0x3a14db35157b1d8,20,24),(0x1d0936d34f20af8,20,25),(0x3b2b2247580aa80,20,31),(0x18f65536fa50b80,20,32),(0x63ecededbb818c,20,36),(0x2408d47d169a7ec,20,48),(0xf3e317011d0a5c,20,51),(0x54291aaaaefb22,20,54),(0x67387b598b8f58e,20,55),(0x34ce8227841ca2c,24,29),(0x481da56c03c248c,24,36),(0xa4792bbf43faca,24,39),(0x5375297ac690370,24,47),(0x1ce8fd36cf69d76,24,51),(0x1ffe64d323ff2de,24,54),(0x67e6bd01247cc,24,55),(0x51ce88f0aa9ec2,24,56),(0x725bcddf5e6e238,24,57),(0x40a812f3649bbec,25,47),(0x2c9e2d7e80f57c,25,57),(0x1b80f1e0a01c674,26,56),(0xfc6e5f5b189d2e,26,57),(0x23dc54bcf10e738,27,57),(0x271ca931054e5fc,29,29),(0x31522b3a3cfa690,29,31),(0x9786d454a8ab60,29,32),(0x487ec1fb2201d3c,29,36),(0x2abd495460b140,29,39),(0x3d0a25e0ef29f1c,29,51),(0xef05c9cd619ef0,29,55),(0x17d66286669e614,31,36),(0x7afb4bc021231d8,31,51),(0xc9c4acba893334,31,55),(0xfc270811b3a712,31,57),(0x1050fed2c27318c0,32,36),(0x2d56844ce19b12,32,39),(0xe704888ccb70cc,32,47),(0x274c054f04c1a36,32,49),(0x489db84182333d0,32,50),(0x6a73c43d9119c64,32,57),(0x346cc31612ea8bc,33,57),(0x19407d6dffd48430,35,54),(0xb99a5a9691015f0,36,36),(0x11c0ecbc6e4ffaf8,36,46),(0xb6d87129685c,38,39),(0x7cda44c827daee,38,47),(0x360568f913833,38,49),(0x679d6f1614f737,38,54),(0xf0251ae9c5e61b,38,56),(0xd8f585b0572461,39,55),(0x17ab4dba805a915,46,46),(0x97f334ec7737b3f,46,49),(0x2b822621b09d3a0,46,50),(0x2fd01d414b1dc78,46,54),(0xfdad4e1661b88aa,47,48),(0x49a0c998ac4fe2c,47,49),(0x6e2612bb4062154,47,51),(0x3e80eb0409782c8,48,56),(0x3c02a7d5cfef3c7,48,57),(0xed8438614bf549,49,53),(0x3e05fd5095bce7c,50,50),(0x33b7ae6d4a6c4c0,50,54),(0x1957e71773c6b41,51,53),(0x15c0c8f3772f4e,53,53),(0xe16f2d7c5bc0025,53,54),(0x1afd2d35e5eafa,53,55),(0x259a4a37c1431ea,53,56),(0x539c8653bc8e9a5,54,54),(0x7f34f2fa52f4e18,54,55),(0xfbf49ff3515eeb3,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7979

namespace W113Vega13.C00.N7981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e7a5,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370134013306012c02]⟩,⟨2,0x49d89,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,53199,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2ebb3,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,24447,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d0205340f330a24041f021d02140212140f]⟩,⟨2,16891,0x1001010111002,[.raw 2 0x1f7757f 16 0x1370133012d0601340133012c022408]⟩,⟨2,0x23e0e,0x201001011011,[.raw 2 0x3f7dd75 25 0x13802193419324b30192f192e322d0327022664240a106415]⟩,⟨2,10524,0x110021000111,[.raw 2 0x35fdfd5 8 0x130020604013702]⟩,⟨2,0x1f8eb,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7981.length) := [(18644,0,0),(39329,0,1),(38462,0,2),(38022,0,3),(37839,0,4),(38023,0,5),(38964,0,6),(38499,0,7),(38060,0,8),(38284,0,9),(38505,0,10),(38417,0,11),(39109,0,12),(18452,1,1),(37779,1,2),(38757,1,3),(38912,1,4),(38494,1,5),(37320,1,6),(37731,1,7),(38453,1,8),(38158,1,9),(38189,1,10),(38055,1,11),(37095,1,12),(18977,2,2),(38591,2,3),(38568,2,4),(38392,2,5),(37889,2,6),(37996,2,7),(38213,2,8),(38223,2,9),(38438,2,10),(38248,2,11),(37937,2,12),(18771,3,3),(37785,3,4),(38073,3,5),(38465,3,6),(38751,3,7),(37991,3,8),(38061,3,9),(37872,3,10),(38364,3,11),(38852,3,12),(0x199ed5,3,24),(18850,4,4),(37999,4,5),(38697,4,6),(38605,4,7),(38208,4,8),(38288,4,9),(38078,4,10),(38304,4,11),(38623,4,12),(0x2ca585,4,36),(19090,5,5),(38420,5,6),(38386,5,7),(38208,5,8),(38230,5,9),(38175,5,10),(38277,5,11),(38453,5,12),(18770,6,6),(37998,6,7),(38234,6,8),(38040,6,9),(38230,6,10),(38231,6,11),(37682,6,12),(0x4f8e4,6,20),(0x8f19c,6,29),(0x117c3c,6,46),(18919,7,7),(38445,7,8),(38381,7,9),(38394,7,10),(38051,7,11),(37661,7,12),(18986,8,8),(38020,8,9),(38324,8,10),(38441,8,11),(38731,8,12),(18995,9,9),(38205,9,10),(38359,9,11),(38485,9,12),(18894,10,10),(38139,10,11),(38122,10,12),(0xfbd94,10,36),(0x5678a,10,50),(24178,10,53),(0x7673d,10,56),(19042,11,11),(37869,11,12),(18448,12,12),(0x59c15,12,51),(0x18c52c,12,54),(0x3829d,13,36),(15493,13,46),(0x90619,13,50),(18875,13,53),(0x26393,20,24),(0x1c4dd,20,32),(0x8dd3d,20,48),(0x4530e,20,51),(0x45620,20,52),(0x92df3,21,36),(0x1ec28,22,54),(0x2b430,24,29),(21078,24,39),(0x16c4ae,24,46),(0xfde25,24,47),(40531,24,51),(0x47f7e,24,53),(0xe5279,24,54),(0x7421b,25,36),(225,25,39),(69874,25,47),(0x7a581,25,52),(0x2faf1,29,29),(16086,29,30),(28045,29,31),(0x1a13a,29,32),(93050,29,36),(0x1ded7,29,51),(0x1c8f71,32,36),(4858,32,39),(0x6540d,32,46),(0x69ab5,32,53),(5799,32,55),(28617,33,36),(0x22698f,35,50),(0x68c7e,35,54),(0x57b8f,36,36),(3702,36,41),(0xf98e6,36,47),(0x1c4316,36,48),(0x324413,36,54),(7117,38,50),(37870,39,48),(10793,39,50),(55420,39,51),(16680,39,52),(72982,39,54),(0xbb2ac,46,47),(0x8be2a,46,54),(0x1fc8a,47,48),(0x462b5,47,50),(0x18e30b,47,51),(0x7294f,47,53),(0x788d0,48,51),(0x23fdc,48,52),(0x1166d0,48,53),(0xc131f,48,54),(0x24a00,49,54),(0x36700,50,50),(0x90471,50,52),(0x1ddae4,50,54),(0xfdaa3,50,55),(0xd80c4,51,51),(0x179f29,51,52),(0x6f70f,51,53),(0xa1265,51,54),(0xec61f,53,54),(0x44ec7,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1353,![10,5,28,-15,-31,-7,22,2,33,24,-40,-23,-36]),(228,![32,-40,-15,20,19,8,-25,-18,9,2,1,-7,-38]),(448,![32,-14,5,-40,-5,-5,-24,25,-18,-25,-28,9,11])]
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
theorem conclusion : AffineWireTree.Solves t7981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7981

namespace W113Vega13.C00.N7982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,61358,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370134013306012c02]⟩,⟨2,0x45e70,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,75886,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,33575,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201370134013306]⟩,⟨2,0x33b18,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,98990,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d0205340f330a24041f021d02140212140f]⟩,⟨2,17764,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,40363,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x138013701330619350a3428331e2c5f2b01274623221d041b021a30190211020e7d1b]⟩,⟨2,23126,0x110011000211,[.raw 2 0x35f5ff5 12 0x13002060401370134013306]⟩,⟨2,97062,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,53821,0x101001211011,[.raw 2 0x377dd75 29 0x323714354b330531192c372b01270a230620141d081a1c194b19013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7982.length) := [(10764,0,0),(22921,0,1),(23013,0,2),(22805,0,3),(21418,0,4),(22776,0,5),(23018,0,6),(22823,0,7),(23075,0,8),(22946,0,9),(22810,0,10),(22867,0,11),(22608,0,12),(11250,1,1),(22526,1,2),(22444,1,3),(22860,1,4),(22459,1,5),(22499,1,6),(22478,1,7),(22547,1,8),(22540,1,9),(22391,1,10),(22484,1,11),(22411,1,12),(11287,2,2),(22447,2,3),(22713,2,4),(22490,2,5),(22455,2,6),(22536,2,7),(22576,2,8),(22507,2,9),(22120,2,10),(22466,2,11),(22371,2,12),(11263,3,3),(22980,3,4),(22495,3,5),(22451,3,6),(22455,3,7),(22417,3,8),(22424,3,9),(22638,3,10),(22502,3,11),(22576,3,12),(0x1511bb,3,24),(0x3921c,3,33),(0x5167c,3,43),(0x165308,3,47),(0xe44e1,3,48),(10833,4,4),(22870,4,5),(22910,4,6),(22787,4,7),(22668,4,8),(22737,4,9),(23333,4,10),(22969,4,11),(23060,4,12),(92883,4,53),(0xf6473,4,55),(11260,5,5),(22480,5,6),(22500,5,7),(22494,5,8),(22527,5,9),(22545,5,10),(22465,5,11),(22523,5,12),(11223,6,6),(22499,6,7),(22446,6,8),(22487,6,9),(22308,6,10),(22497,6,11),(22474,6,12),(0xd9bde,6,29),(11260,7,7),(22563,7,8),(22570,7,9),(22436,7,10),(22452,7,11),(22461,7,12),(11298,8,8),(22525,8,9),(21991,8,10),(22467,8,11),(22336,8,12),(11280,9,9),(22250,9,10),(22464,9,11),(22489,9,12),(11518,10,10),(22555,10,11),(22985,10,12),(11242,11,11),(22491,11,12),(11375,12,12),(0x35783,12,48),(0x18a7d1,12,54),(5811,13,29),(23189,13,47),(0x26606,13,50),(0x798ef,13,53),(85054,15,54),(26406,16,51),(0x343a8,17,51),(0x25154,17,54),(0x1c6a8,19,54),(0x590e9,20,24),(67104,20,48),(0x74bca,20,51),(0x4574f,24,29),(0x235f07,24,36),(47296,24,39),(0x9ed73,24,46),(0x7ca51,24,51),(0x7c521,24,53),(17874,24,56),(6424,25,39),(0x5dc42,25,54),(0x336d6,29,29),(0x2942f,29,30),(0x2ba31,29,31),(37117,29,32),(0x18db4,29,36),(0x1ef19,29,43),(0x5dc34,29,51),(0x3269b,29,55),(0xc0169,31,51),(0xd5bdd,32,36),(0x4c54b,32,46),(0x4304e,32,53),(0x6b58e,32,55),(15041,32,56),(75290,33,51),(0x11046f,35,36),(0x9a4b1,35,50),(0x1729a4,35,54),(74709,35,56),(15441,36,39),(0x8b4fc,36,46),(99,39,39),(13776,39,43),(1312,39,48),(76388,39,51),(8104,39,52),(0x8d818,43,49),(0x95816,43,53),(0x60add,43,54),(0xed25a,45,55),(0x4971e,46,51),(0x92872,46,56),(0xb4de7,47,51),(0x683e9,47,54),(0x5180d,48,53),(10539,48,54),(93343,48,56),(0xbec4f,50,50),(0x2caf5,50,54),(0xab1ed,50,55),(0x7b0fb,51,52),(0xf5688,51,53),(0x116e48,51,54),(0x6307e,52,52),(0x6d160,53,54),(0x75c8d,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1415,![12,5,16,-9,-22,-2,4,5,21,9,-40,-4,-24]),(23896,![3,-2,1,4,0,-4,-2,0,2,0,1,-1,1]),(163,![40,6,-23,3,3,6,-21,9,-34,-19,-36,9,22])]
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
theorem conclusion : AffineWireTree.Solves t7982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7982

namespace W113Vega13.C00.N7986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x33e9e,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x27a49,0x110101010012,[.raw 2 0x35dddf7 25 0x139022404053605350a33053205300a240219061802140a13]⟩,⟨2,36814,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a33142e052b01270a2406210220021d0a1902141e15]⟩,⟨2,0x29da8,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0223382837413614330327061f061d1c1902170e14020e080d0a0c691b]⟩,⟨2,0x1e54f,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,43653,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,92312,0x1200100111100,[.raw 2 0x1fdf55f 27 0x643819376432322f01af2b0427012632241e181e10029315012c02]⟩,⟨2,80764,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,17974,0x1211011000011,[.raw 2 0x1d75ff5 31 0x23382837413614330327061f061d1c1902170e14020e080d0a0c691b012b02]⟩,⟨2,57798,0x1001010101102,[.raw 2 0x1f7775f 25 0x53605350a33053205300a240219061802140a130139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7986.length) := [(10456,0,0),(20744,0,1),(20379,0,2),(20766,0,3),(20596,0,4),(20615,0,5),(21016,0,6),(20409,0,7),(20472,0,8),(20512,0,9),(20407,0,10),(20066,0,11),(20953,0,12),(9879,1,1),(19978,1,2),(21169,1,3),(21105,1,4),(20783,1,5),(20812,1,6),(20450,1,7),(20607,1,8),(20624,1,9),(20695,1,10),(20362,1,11),(19550,1,12),(23730,1,24),(12039,1,39),(0x111c14,1,50),(0x28cf3,1,54),(10116,2,2),(20815,2,3),(20660,2,4),(20339,2,5),(19971,2,6),(21121,2,7),(20636,2,8),(20628,2,9),(20874,2,10),(21035,2,11),(19567,2,12),(10032,3,3),(20411,3,4),(20330,3,5),(20646,3,6),(20422,3,7),(20432,3,8),(20418,3,9),(0x15e59d,3,10),(20372,3,11),(21630,3,12),(0x118a30,3,13),(0x134b8e,3,24),(0x1f76b5,3,36),(0x2aba4,3,48),(0x607d9,3,51),(0x1fcc51,3,52),(49979,3,55),(10041,4,4),(20282,4,5),(20454,4,6),(20846,4,7),(20507,4,8),(20505,4,9),(20508,4,10),(20560,4,11),(21216,4,12),(9743,5,5),(19713,5,6),(21688,5,7),(20655,5,8),(20659,5,9),(20693,5,10),(21307,5,11),(20554,5,12),(10156,6,6),(21521,6,7),(20539,6,8),(20591,6,9),(20585,6,10),(20816,6,11),(20815,6,12),(0x1e2bc,6,29),(9479,7,7),(20426,7,8),(20442,7,9),(20162,7,10),(19669,7,11),(20894,7,12),(10248,8,8),(20483,8,9),(20511,8,10),(20511,8,11),(20688,8,12),(10251,9,9),(20512,9,10),(20521,9,11),(20686,9,12),(10173,10,10),(20443,10,11),(20878,10,12),(0x443cd,10,29),(22390,10,39),(10149,11,11),(20443,11,12),(9630,12,12),(22315,13,29),(60727,13,36),(0x427a3,13,53),(0x2d0bc,13,54),(0x298cb,13,55),(84561,16,51),(78494,18,51),(0x30c25,20,24),(4282,20,32),(26285,20,35),(0xa2a3b,20,36),(31097,20,39),(0x4a095,20,48),(0x41ce3,20,50),(0x74239,20,51),(0x6f8fe,20,54),(0x44272,20,56),(0x2b23c,24,35),(0x1ccbbf,24,36),(1257,24,39),(0x128156,24,46),(0x318be,24,49),(83745,24,51),(64973,24,53),(0x38b4d,24,55),(0x3f635,25,52),(80975,25,55),(40990,25,56),(6045,26,51),(50629,29,29),(0x1f6fe,29,32),(0x189963,29,36),(6882,29,38),(1019,29,39),(0x473ef,29,54),(0xb6d50,31,51),(0x1c411f,32,36),(16389,32,39),(71915,32,46),(0x2c4ca,32,50),(48023,32,52),(0x880f6,32,53),(23749,33,39),(38443,33,51),(0x79d5c,36,36),(21936,36,38),(33569,36,39),(0x91f71,36,48),(0x1ea9df,36,55),(18854,39,48),(10374,39,52),(0x8d073,43,51),(0x10eaa4,46,51),(0x402a7,48,55),(0x63a9c,50,56),(0xc6a98,51,55),(0x5a487,51,56),(0x57953,53,56),(0x5b8b2,54,55),(35762,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45465,![1,0,-1,0,-1,4,-2,2,-3,-3,1,-1,1]),(937,![10,3,-12,4,-9,40,-24,16,-34,-34,13,-8,8]),(68877,![1,-1,-2,1,0,-3,-2,4,0,0,1,2,-2]),(104,![8,-7,-22,11,0,-28,-21,40,4,4,11,20,-20]),(1128,![3,32,13,-27,-17,-23,-15,14,-3,-3,-8,10,40]),(487,![40,9,-33,26,13,-13,36,10,-1,-1,-9,-28,32])]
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
theorem conclusion : AffineWireTree.Solves t7986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7986

namespace W113Vega13.C00.N7987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1cb2b2f129c1d05b12e64,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13902012c020404]⟩,⟨2,0xd3cf5acb6f8f189a9c2e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x5c1da2386ed46ede12cc,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013902]⟩,⟨2,0x29b148e954995f94ed956,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xd08f5166cfb058275b1e,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b022d3919371936193523330a2c0227061f0e1d14190a140a0e220d01871b]⟩,⟨2,0x51cd3da172903377e46a,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020537053605330532021e041904140a0f]⟩,⟨2,0x1435e39b879365417df20,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x139021933012a0229012702a2231420441d0a1c1e1a0a0d01c315]⟩,⟨2,0x478c5821806584ffc140,0x1000210101110,[.raw 2 0x1ff7757 21 0x1390201040a360534052f0221041d021c0218140f]⟩,⟨2,0x3b36fc7259e68c87bf24,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020404]⟩,⟨2,0x1478b2435dedf84030e1a,0x110101001102,[.raw 2 0x35ddf5f 27 0xf390a3605341433052f052e0221041d021802171415012d020104]⟩,⟨2,0x4cb51516a55bb3838fce,0x1001010110002,[.raw 2 0x1f775ff 22 0x12d0237395033012a14210a1f161d0a140a12018211]⟩,⟨2,0x700fd0e5804ae0d4661a,0x1001010111002,[.raw 2 0x1f7757f 37 0x12d0203040390397d3402f7331932019630042a012701fa24322001d21d3219320e03f419]⟩,⟨2,0x3a603dd37814fc000bf6,0x1211011000011,[.raw 2 0x1d75ff5 32 0x2d3919371936193523330a2c0227061f0e1d14190a140a0e220d01871b012b02]⟩,⟨2,0xb54424eaae5395ef69b0,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d0205390533192e012708210220021d0a190a011e13]⟩,⟨2,0x5de29e52b6b2876745e0,0x1001010210011,[.raw 2 0x1f77df5 27 0x12d0201040f3905360a333232322e02271620101f021e041d6e15]⟩,⟨2,0x43f551202098188681ea,0x1001200111100,[.raw 2 0x1f7f55f 10 0x134020304012c022404]⟩,⟨2,0x2cc4dd6f8e858e64c23e,0x1001200110100,[.raw 2 0x1f7f5df 10 0x13402012c0224020306]⟩,⟨2,0x51882013b89f2ad4dc,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x4bfd31632388722d0afe,0x110001011211,[.raw 2 0x35fdd75 12 0x13302040401390134012c06]⟩,⟨2,0x4ba1bfa32c67522da89e,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x10b67fa357a9e84d9015c,0x110001001211,[.raw 2 0x35fdf75 24 0x13302553432300129022632240e1b18192c18040f01aa13]⟩,⟨2,0x4003b8ec861c75b18cc0,0x1000010101102,[.raw 2 0x1ff775f 26 0x1390131013006012a01290128012701261421461d141a01af11]⟩,⟨2,0x17965db7611c916b3420,0x1000010100102,[.raw 2 0x1ff77df 21 0x1390132013006012801270a21181d0a1a46033c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7987.length) := [(0x5528c0e038be9e76b42,3,38),(0x90692ba538d85a8ae8ba,3,40),(0x499712c84c0b640c8f24,10,38),(0x6a5766ab681c8b3c4e78,10,40),(0x150f7a9a89b080cdb0768,13,13),(0x334470a8f597f06af2c,13,38),(0x2643e2d85e9ec3b0a0dc0,13,53),(0x8835ec2e3f8288b34af2,13,54),(0x9f8cf719e3489db3ef14,14,20),(0x479d35b8cd26693aff34c,14,51),(0x5010a0578849d71b37b14,15,46),(0x14bdbb00db8626c3fbc0,16,32),(0x2bcef129b53489788880,16,48),(0x6478e30bc8a91260db14,17,29),(0x4eb5864c29790cc084a8,18,24),(0x1160d628962bf81d51ebc,18,32),(0x1a3ba9c41ae46d1a435f4,19,29),(0x4f403970f30f4670ac7e,19,52),(0x54d5206a1af694f1bfa8,20,21),(0x81f5c44f630a9d6c60b0,20,24),(0x13697f085ce9d14a93ec,20,31),(0xcc8f7b14553735a4954,20,39),(0x55c54c50afccfe21628,22,22),(0x3afeadab238486c15f3c,22,24),(0x1eff9b18ba23011f4dd8,22,26),(0x57a81de990602dc3be44,22,33),(0xeee278e27a5883c6cdec,22,56),(0x18d00dd5995b3a2f6d39c,24,28),(0x27a9e2c5d71c74beeeb2,24,39),(0x60f75e6cf0984de2f50,24,40),(0x1cc5e2f243623a4ffaac,24,42),(0x2aec99298ebc524332e00,25,25),(0x93dc30e16baeec6e51e,25,39),(0x1182f0fdd4d37012910b6,25,50),(0x165456ae81a8e3d3160c0,26,53),(0x1580c1a93521700ae48e6,26,56),(0xdc4b3025ce7c5cd6cc14,27,29),(0x42002b8f45ecc88d51c4,27,51),(0x5ccfe7141409987c1f40,28,29),(0x611048a9f22e34ea22f8,29,29),(0x95a0aba4feab65e139bc,29,32),(0x5105047b8ff441d7d72,29,42),(0x522d0737ba344b26a2d0,31,48),(0x1ee188955ef8bf6e7858e,31,51),(0xad7993ea24c0695d612,31,54),(0x1bf0a4c4046564a1e7c4,32,32),(0x2ab714a81fd7bf69fea8,32,39),(0x17554aa68380abfaae52,32,40),(0x26021f780a4409f0f8216,33,46),(0x5a1f104915f47999b2792,33,51),(0x1cd75db5da731b337361,38,51),(0x68e0235a406f040c3a8,38,55),(0x89384e5ba3e3f1ff3fea,38,56),(0x1983e6f7443e1ad87ab7,38,57),(0x30bc2a0e7b83c6a2242,39,39),(0x32d15cda4f401298c3c6,39,48),(0x1a22ba65f1423fd6b65c,39,51),(0x2794d9a0bf30c34b8937,39,52),(0x1e0c8cc83255182833bc,39,57),(0x26e7e06a0fed0cae7330,40,48),(0x63867435ead09cad7aa5,40,51),(0x124bd194490e06b885b4,40,54),(0x1a00bdfc6a23a51770c0,41,50),(0xbf45820335f01c2714ed,41,51),(0x6df6e34fd55b1e800c41,41,57),(0x228661e5e4349888cbf0,42,48),(0x3d316c205a6260f83415,42,51),(0x4d9b6eefd6aaec93bb23,43,43),(0x3d26b2541c60baa0bf684,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7987

namespace W113Vega13.C00.N7990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x9d81f79385c4ea2f05cc98e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3eea562c5be0b38b67fe5a36,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13a0205390a2c0220021d021a040d0f0d]⟩,⟨2,0x1ab911e7ead04cc47ec65724,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x2de6f7506ae153de8a30eac0,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b022d3a19371936193523330a2c0227061f0e1d14190a140a0e220d01871b]⟩,⟨2,0x28a6af6d4a5805008b7af16,0x100100211100,[.raw 2 0x37dfd5f 22 0x12b024b3819374b33322f022903273c19321601c811]⟩,⟨2,0xe7e8b31076b42c379fc12b0,0x1000210101110,[.raw 2 0x1ff7757 21 0x13a0201040a360534052f0221041d021c0218140f]⟩,⟨2,0x3f65cd8a3268243d4474c1d2,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x16c8141856cec86d9c2b9942,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a0219330329012702a2231420441d0a1c1e1a0a0e01c313]⟩,⟨2,0xe47fb0bcb3e3c4e539f1282,0x210111100,[.raw 2 0x3ff755f 34 0x1390201dc3a78373735783337310727019e1d2c1904171a140413300e6e0c02a71b]⟩,⟨2,0xe35c3cc5e966c5e560f2a,0x210111110,[.raw 2 0x3ff7557 31 0x139020104283a14370f360535193319320127121d06180214020e040d2319]⟩,⟨2,0x42549a019399aa01e769314,0x1001010110002,[.raw 2 0x1f775ff 22 0x12d02373a5033012a14210a1f161d0a140a12018211]⟩,⟨2,0x82e30a00a74fd1ccf3c0176,0x1001010111002,[.raw 2 0x1f7757f 37 0x12d02030403903a7d3402f7331932019630042a012701fa24322001d21d3219320e03f419]⟩,⟨2,0x17668b9f01910e170219ae08,0x111001210011,[.raw 2 0x357ddf5 25 0x19330329012702a2231420441d0a1c1e1a0a0e01c313013a02]⟩,⟨2,0x1a869a405daa8aa315bf722,0x1001100110200,[.raw 2 0x1f5f5ff 21 0x13402053a053905360f33021f021e021a040d1411]⟩,⟨2,0x1df4d3a890895aa9fb6f434,0x111201010001,[.raw 2 0x357ddfd 21 0xa360534052f0221041d021c0218140f013a020104]⟩,⟨2,0x1da0278d7ed6d2c755c5dfca,0x110101001102,[.raw 2 0x35ddf5f 27 0xf3a05380a36053505340f33052f0621021d02181415012d020104]⟩,⟨2,0x1213c7f48834c6db2d82d8b8,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d02053a0533192e012708210220021d0a190a011e13]⟩,⟨2,0x542df4774e4d4f0f98ff28c,0x111021000001,[.raw 2 0x357dffd 10 0x13602013a0204020106]⟩,⟨2,0x11100e198f14148b179527aa,0x1001010210011,[.raw 2 0x1f77df5 27 0x12d020104233a19380a3532330f2e012a01272220041d06127d15]⟩,⟨2,0x2bc5c577b7e8fc98556e71c,0x110101000102,[.raw 2 0x35ddfdf 29 0x193a0a360a340f3305320a30052f0220081d0a061415012d0203020106]⟩,⟨2,0xb8a827489cd37a801ff6c6,0x1111021000001,[.raw 2 0x157dffd 31 0x283a143732360535193319320127041d06180214020e120d46190139020104]⟩,⟨2,0x8ffa3ab5dfb107c68c19120,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0xf517c71379fa18207b892f0,0x110011001211,[.raw 2 0x35f5f75 21 0x53a053905360f33021f021e021a040d1411013402]⟩,⟨2,0x57718665dc88133b057658,0x1110110200,[.raw 2 0x3f575ff 12 0x1390134012c060133020c04]⟩,⟨2,0x548992fb2d28d53dd1a612,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053a053205310221021d0217021402120f11]⟩,⟨2,0x14ef4faa7e7e5ec94509800e,0x1110001001211,[.raw 2 0x15fdf75 12 0x133020c0401390134012c06]⟩,⟨2,0x1bf5b9ec37f29b9834076c6,0x110001001211,[.raw 2 0x35fdf75 29 0x13302193a64390196341930042901260a1b0a1932181e0e0a0d029317]⟩,⟨2,0x18abae87ff9b1058087f53f4,0x1000010100102,[.raw 2 0x1ff77df 21 0x13a0132013006012801270a21181d0a1a46033c0d]⟩,⟨2,0x307ade2f4d493fa342cbcf4,0x110200101100,[.raw 2 0x35ff75f 17 0x12e020a3a0533041d02190218020d050d]⟩,⟨2,0x9c897e5eebbaba55fff2c9c,0x1001100211100,[.raw 2 0x1f5fd5f 12 0x134020304012c0224022306]⟩,⟨2,0x10b65188fddc642cb74763a,0x1001011101002,[.raw 2 0x1f7577f 25 0x13a0131012c06053705340a30052b0421021d021902140f11]⟩,⟨2,0x8233acf67c1e7a7ea62196,0x101001210001,[.raw 2 0x377ddfd 36 0x1cd362d3519344633733202a72b01275a23361d52190815081102d419013a020a020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7990.length) := [(0x10e9e7c7d316d86dd21b36de,3,38),(0x1ee987e4bebb26f4bbae1e2c,13,13),(0x1fa08682326c787674b597c4,13,14),(0x28c8d5eb1eb942b2e6b749c,13,40),(0x4549f3e39ed40f1c0edcd738,13,53),(0x7e2474af79fa797acb6852e,13,54),(0x5cea8172eaeac15aa4699c,14,14),(0x690413d6bdabe32fda299b0,14,22),(0x737dfaf2e9d339c22e4682,14,39),(0xd0968158d12b52058055694e,14,51),(0x31b9e4ec9d81c06569d000,15,15),(0x96e9193dfcfbc650aa35548,15,16),(0x77720177d94a60a095495300,15,46),(0x60d28df997151ffb303cd04,17,32),(0x14af6a6a3c5fab2215fea170,18,29),(0x342271b0dbcd05290551d876,19,52),(0x35385f51f41e92d43a1264c,20,24),(0x13b863f20847bfb237d8087c,20,31),(0x17493fb891bd7b0af21836,20,42),(0x1046759ecf83cf4fd4c432c,22,22),(0x54b287143d867f892b93b80,22,24),(0x5aa636eee0bc78c40a2ec10,22,26),(0x45641bd20e454a14dd25705c,25,25),(0xa17b7fa7b7f1bcf74bd10a4,26,26),(0x3df6fcd5ca11a7dbedfadaf8,26,53),(0x7e3ce53a9cd68b40672e384,27,29),(0x28c9b2f719d9ade66478ca98,28,29),(0x2b2a53f4f99aa2719b4f0a4c,29,29),(0x13ef22ba22324f8df7264ea,29,39),(0x6d86b8af30796ec48e16478,31,48),(0x31264b31679c46b38c42bcc,31,51),(0x3b8d4f7af4fcc8592bc9db74,32,43),(0x245c2e9abbef24c80df6e1a,33,39),(0xdac66461afc628b422244e1a,33,51),(0x350186247b1ab92cda1c2a00,33,53),(0x79beff011b71d4a80683aba,38,46),(0x4911b339a8fdaed5fcf0dbf,38,49),(0x16fdb5084dc3442e5fcd41,38,51),(0x2d81023a6d5f14975aadbd4,38,53),(0x978d1409337d9ea3cfb777d,38,58),(0x2a5a98be1be6b50846b906,39,39),(0x654204213422805af6a2e0,39,48),(0x1b9fed5746b92a5ad904b88,39,51),(0x4b72590aaca067c6992cfa2,39,52),(0x37ff764553cf2b03b7e163f,39,56),(0x69b337bce8ee0d9ea87d2f2,40,49),(0x18750960c31efd0bf7269f6f,40,51),(0xe6d6017bff41cd0bffeec1,40,54),(0x5dc22809279ffc34ca934e5,40,55),(0x114f5f4471f2309f1d6b4789,40,57),(0x6dcbe4e229eb9e99ae16d0d,41,50),(0x171dd43ff27b92df72201c19,41,51),(0x51638b2fc0c503d7edf3e08,41,58),(0x421bf836cd8d8e2e977f4d6,42,48),(0xb89c7e9a68e8f471120d989,42,51),(0x7a6e775f02a51be08834a3a,42,52),(0x3585d896d97ddaa25c24c4c,42,56),(0xa9d557feab2e60a36ddafc7,42,57),(0x2a162accb9bc6078051de71,42,58),(0x1fc2390d6214c3e86cf80c93,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7990

namespace W113Vega13.C00.N7991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x32885357c29d5137e62b40,0x1000110121100,[.raw 2 0x1fd775f 8 0x139020c04013a02]⟩,⟨2,0x2b336481aa860a6aba5dc6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x3de30575a82329466ac116,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf3f9d0fbe8d07ab030396,0x110121100,[.raw 2 0x3fd775f 8 0x13902013a020c04]⟩,⟨2,0x2473871dbf8bd74d62178e,0x110111200,[.raw 2 0x3fd757f 34 0x139023237193501873401c3330a3219310327141d10190e140413440e0e0d01ff1b]⟩,⟨2,0x2b8b9a5c8aba882baee696,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdc4a54a39130070d22aa34,0x111001020011,[.raw 2 0x357dff5 8 0x13a020139020c04]⟩,⟨2,0x5ed89cba7fe43d9ad1e9ce,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x2f2be89f01758861abbd44,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020c04]⟩,⟨2,0x4a378a5d3ef01285f9c344,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x108fcc3a1b8ad0b7e06792,0x100100211100,[.raw 2 0x37dfd5f 22 0x12b024b3819374b33322f022903273c19321601c811]⟩,⟨2,0x1139d7ae99d1c3c43df814,0x110100201110,[.raw 2 0x35dff57 21 0x12e020104053905360a3204190217020f020e140f]⟩,⟨2,0x58a2cbf430220a718854a8,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a33142e052b01270a2406210220021d0a1902141e15]⟩,⟨2,0x9a968228a18d87ae2ba782,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3a273327dcf403409573d0,0x110101000112,[.raw 2 0x35ddfd7 40 0x323801af36323504bf3406eb3301e130012a09270bdc24018c1d461b5a19140e07e81b012d020304]⟩,⟨2,0xced836fbbe84e96c242ce6,0x110101010012,[.raw 2 0x35dddf7 25 0x13a022404053605350a33053205300a240219061802140a13]⟩,⟨2,0x7e2283af4321d6d15f588a,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x2d3959b648b40a8a55f6ec,0x1110001001211,[.raw 2 0x15fdf75 12 0x133020c0401390134012c06]⟩,⟨2,0x17018f3632edf0ca068614,0x1001010101102,[.raw 2 0x1f7775f 25 0x53605350a33053205300a240219061802140a13013a022404]⟩,⟨2,0xd0ce5823cb55046bde2a,0x110001001211,[.raw 2 0x35fdf75 28 0x133024b397d343230192f0329012701260a1b14193c18140e01fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7991.length) := [(0x2230274d8eff77e94c5bce,1,39),(0x1657fc2cb56ea1a279f3c,1,42),(0x1d2ea5d9f5c427960ea4c8,3,38),(0x264d388eaeb38852b42b62,3,40),(0xe4dcebae6f11f592c87bc,13,39),(0xeb1e08ead84d0ab943eae0,13,50),(0x12edddc91b7a7e0d611afa2,13,53),(0x13a7937de52217b06e9f90c,13,54),(0xc763824527c056d25a04ca,13,56),(0x26e0d27a8634d7adfba63c,14,48),(0xc58019896ba4fbf2754954,14,51),(0xb8f2675515147d77e79a24,15,53),(0x887705f80fa9c66e23297c,15,55),(0x796b2fb25703c2cfb562b6,16,46),(0x1621fe8d31543add1ab1f00,16,51),(0x381c119b41dbb530da9c2a,17,52),(0x60787d6dc145a721ef8880,19,52),(0x6e64234a0ab5ac1b741e0,20,21),(0x483559bb19f007afe9cea8,20,25),(0x11f88cf520d4021c54884c,20,30),(0x152fbe2b5ff0fb908fe1cc,20,39),(0x1b1434e1e6e7eac13cf72,20,40),(0x2295aa4c6fc86ae30689a,20,42),(0x51d30227a07cb50b81660a,20,48),(0x6da777617fdb9a0d004b8c,20,53),(0x14a3816c0c9c566613aad20,20,54),(0x1c4bd2aeed780f732e0884,22,25),(0x976f1748daf5163b33f094,22,48),(0x8e3b71addb76c623202040,22,51),(0xb5e35c05218db2479c1410,24,24),(0x2eaa4c4d179b0be564a28,24,38),(0x86ebdb214bd9789d4080,24,39),(0xb0579d1a32c65ff247e40a,24,43),(0x879ebd3fe814d6f76988c4,25,25),(0xbb9dd64fc920e1569a500,25,29),(0x5767dfb830cb3aa0649d8,25,39),(0xdbc2757f33ffb62d4b3b38,25,50),(0x1275b0ecb9a562331a40450,25,53),(0x96cd94c18854516fd8b208,26,50),(0x4ca97b8edcda88b4f45214,26,51),(0x12669ce51b97c8a7e91902,26,55),(0x829f1486f92ef6151b15ac,27,36),(0xca3a41220368c6837d4ab0,29,29),(0x5da028b7b7bf4b65800754,29,32),(0x2c9a7649ea1c168926e17f0,29,36),(0x55ad1fee79ed03c31a34ae,29,47),(0x982687487f14129cbe6cfe,29,50),(0x27f43f1daa34153283dee,31,55),(0x47acd8f819b5cff33b702,32,39),(0xf1e6b713657fb4ecac5902,32,43),(0x100eea19eec446fde0f0000,32,53),(0x2d0defcc04ef6c8c0da924,33,36),(0x31ab974a08e9845d78f58ec,33,51),(0x12f575af7a8d834e3f5427c,36,38),(0x8021ebb1a5b8d4c1dcf972,36,41),(0x4650d2982d45d3eb4bd8f2,36,42),(0x166369abc77dfd6c766509,38,53),(0xe0fa5c2658f3a0bccd1d8,38,56),(0x11058afebbf10dd86d489,39,39),(0x67268113d1377e8e6b6d17,39,51),(0x5a3da2f54a767d8fa66f28,39,52),(0x1bd0637bf7ec69089f5ae9,39,57),(0x5b60744aa131c6ce316f0e,39,58),(0x4b3cbd14731c1a74450755,40,51),(0xc82b54f5adbbef1a17f9b,40,57),(0x3c596aef760fa8ea2051b7,41,51),(0x93f9dd7c00dade2e93ede,41,55),(0x36bfe1de4396ec3701561c,42,51),(0x2127014c051d87e095de2,42,55),(0x15804fdff3890bf0f877f1,42,57),(0x96f2ae4872a1e56a8ae9c9,48,48),(0x1b60905812bbd3ae03c6fc7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7991

namespace W113Vega13.C00.N7993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3b48fb2db1bd3d3e864bd52,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x315ed04cb4bcad7ef9dd8d0,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x2486b18a9a69238aa6efcf6,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a33142e052b01270a2406210220021d0a1902141e15]⟩,⟨2,0x1911c4f5e023088cb33fc2e,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d020104053805360f332d322d2e052b0227142412200e1f02186417]⟩,⟨2,0x4b8b7bcc09692721158fee6,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0214390a370f360a35053001270a1f0a1902180414020e0e0d0a0c4b1b]⟩,⟨2,0x3dce3206e575c47daf882c,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a392d382333232f0129012720191c1604107313]⟩,⟨2,0x2721e6271437eac24614164,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x9a057eecad980569a75534,0x1001011210001,[.raw 2 0x1f75dfd 19 0x5360a32021f04190218020f0f0d012e020104]⟩,⟨2,0x58b60afaa3aad69bd49b1f0,0x110101010012,[.raw 2 0x35dddf7 33 0x13a0139012b0224080539053805360a35143305320a30142404190e1802161417]⟩,⟨2,0x85b8b4bbdc79738eef4dac,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013a020c04]⟩,⟨2,0x51f817170d60defa27c74c,0x110100201110,[.raw 2 0x35dff57 19 0x12e02010405360a32021f04190218020f0f0d]⟩,⟨2,0x6221ba4004dab5a061eaaa,0x1112001000011,[.raw 2 0x15fdff5 27 0x139020a3a0a3805350a3305300f2b021f021d02190e180a011917]⟩,⟨2,0x563464f9d29d4b5ff09412,0x1021011010011,[.raw 2 0x1f75df5 8 0x13a020c04012e02]⟩,⟨2,0x4dda26c70c6fdaf90a2df8,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13402012c020304]⟩,⟨2,0x12568b7004e73fa4acdc1aa,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x6f95107a99c3d8de4e254c,0x110001001211,[.raw 2 0x35fdf75 24 0x13302553432300129022632240e1b18192c18040f01aa13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7993.length) := [(0x113f942c33cbaf54b3fae944,3,22),(0x2b0e049e6094101372e441a,3,38),(0x6ef690a4e4e62829b62594,13,52),(0xa9745a3cc7dde0fe491b930,13,53),(0x2b8b329b52b8a8b94bbd83e,13,56),(0xf84bf49f80054c2eddf1b38,13,57),(0x6da8d5a7b514a6ac823358,14,55),(0x354c069daa272e20bef9264,15,53),(0xc624ebca2a32410d2bd7e2,16,51),(0x197a8f953636038201bcb32,16,56),(0x371f64aec24e36fc996c45c,17,29),(0x13506fa227b4cd6746da8dc,17,43),(0x5c5c22618e856f78760a11e,17,51),(0x5fc16d201fd20f62db40fcc,18,51),(0x162b16c734c75145d27240,20,24),(0x31f4731b45c084707d0d214,20,25),(0x6e63dfe845e8b9cd12ba8d0,20,36),(0x11d3c2b740f936ba83d46a,20,38),(0x1e911549b774d1b02674094,20,48),(0x2ac38ddd0635ab6798f5a24,20,54),(0x7df0e003e7134fc0d29993c,22,48),(0x14bc32e5391aabf108bd1d2,23,55),(0x3c23fc845e82fab743bc69e,23,58),(0x386920f1307c701132bb058,24,24),(0x10ce6c0b6b29f7e581c3d88,24,39),(0x34eaa481f870dbd5ce57c0e,24,49),(0x574774d9e26c2f9dc41919a,24,53),(0x318866c00dd848d62aafb4e,24,55),(0x1a6e263a1015579deea80ec,25,25),(0x14c03737420d59a121cb738,25,35),(0x45b2c93cff447bf496a6880,25,46),(0x546b28687702b2345ed7b54,25,50),(0x2a434e9de074e8bff6fa746,25,55),(0x5e7ec01c8e381be254f2eae,26,51),(0x15feffab075f71bfa399b10,29,29),(0x147a840c203dbd8475988404,29,36),(0x517d455df040af8f60475e,29,38),(0x29ee667ae75fcb4d5c05fe,29,39),(0xae829e3e26d80ef971bb4a,29,43),(0x6b0b70ca62a7fc99c4c23a,29,54),(0x7dcc7ce6ad562395c8f27dc,31,51),(0x109926b912f64c07ff168a2e,31,55),(0x6726b4d265c01ae5e17ab26,31,58),(0x4b09de664599bec93c045c8,32,36),(0x34e8310ecd73f4203522014,32,43),(0x2dab390e0b5c8b22faa5ed0,32,46),(0x1e56f3c72169504c54167aa,32,50),(0x5f9eae8f8e868dcb9c80c2c,32,53),(0x5e7b110ebf707e0fdcde9a2,32,56),(0x6f04d593fae5cf3189e6c38,33,36),(0x193e98e22b5f791679ea7c0,33,51),(0x35cff4c8ec023e7972d358c,35,53),(0x469463d5f88745878eb505a,36,38),(0x1eeeda3c0a1c1529a3c2944,36,39),(0xd3fa219cb3ba6b43dffbe8,36,41),(0xed8946a6e0410dd1b8e24,36,42),(0x6eaf2b6e99a4c35d1847f2,38,52),(0xe407354a7aed7d363c77b,38,53),(0x289d19b4931d7be01b5666,38,55),(0x629b1936887222f46a86f0,38,57),(0x117407d960e79943a0f5b8,39,39),(0x268f7898f92a96fa06491b,39,43),(0xb76edb463bc92737c896db,39,46),(0xad4e4765d5d2fd9b25f649,39,48),(0x3413fcbf6499e360b44c4d7,39,51),(0x10106658fd6422f88569c4e,39,52),(0x3507d2ec2a52ded26fa0e8,39,56),(0x14a09911f5aacb6fe266f2b,39,58),(0x3b81fd38e83d02d92985ed,40,58),(0x68190c974ed4b8683caae1,42,51),(0x51917866ff2587fe6c35afa,43,49),(0x3cd26e4b81b763128ff3e9c,48,48),(0xf2baeaa64316e3b24d5ace,48,54),(0xafdfb8c1357bbfb04061dd,48,56),(0xe3fb9479ba15a79c992cd8,54,55),(0x14d50e9a29a7c6b323895f25,54,58)]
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
theorem conclusion : AffineWireTree.Solves t7993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7993

namespace W113Vega13.C00.N7995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x121e8f48254fb9887de8e68,0x2000110101100,[.raw 2 0x3fd775f 8 0x13b020139020404]⟩,⟨2,0xb25755ecb399ebdf7dd1a4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x6f7f2019ff13682d3f7016,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x51892df18352d296d48c24,0x2111001010011,[.raw 2 0x357ddf5 8 0x139020404013b02]⟩,⟨2,0x4b0a12291086ba9d13ea,0x1000210101110,[.raw 2 0x1ff7757 21 0x13b0201040a360534052f0221041d021c0218140f]⟩,⟨2,0x29441f2a57a095efc3fdf0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404012c02]⟩,⟨2,0x23589201943a5357d0d65ac,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3854d95536ba21ef916302,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02233b3c39193619350a2c012a0127141f0a190a14360d01c317]⟩,⟨2,0x4df0fe004ba73bac27242e,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a392d382333232f0129012720191c1604107313]⟩,⟨2,0xa5174c33544ba6a2c33e42,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b021933012a0229012702a2231420441d0a1c1e1a0a0d01c315]⟩,⟨2,0xc5a523994b1e6fd60bb0d0,0x1001010110002,[.raw 2 0x1f775ff 22 0x12d02373b5033012a14210a1f161d0a140a12018211]⟩,⟨2,0xd13a497e21b2bf79e0fe8,0x110101201100,[.raw 2 0x35ddf5f 26 0x193b0a3a23383c33192e012a012722200a12019113012d020104]⟩,⟨2,0x57276629c4b3254a1a2c82,0x1001010210001,[.raw 2 0x1f77dfd 19 0x12d02053a05330220021e021d021902140a0f]⟩,⟨2,0x12121f0cafc8ea43b16264,0x1001010111002,[.raw 2 0x1f7757f 32 0x12d0203045f3b053a0538233464332330012a46240c20341d0e190e0e018219]⟩,⟨2,0x862dbfb883cb1d99e255b8,0x110101001102,[.raw 2 0x35ddf5f 27 0xf3b053805370a36053414330421021d021802121415012d020104]⟩,⟨2,0x3eac70de9551382b876390,0x1001010210011,[.raw 2 0x1f77df5 26 0x12d020104193b0a3a23383c33192e012a012722200a12019113]⟩,⟨2,0x5907e5a1b93d15cac58af0,0x110101000102,[.raw 2 0x35ddfdf 16 0x13601340133022408012d0203020106]⟩,⟨2,0x691a24fc350f7d54857306,0x1211011000011,[.raw 2 0x1d75ff5 28 0x233b3c39193619350a2c012a0127141f0a190a14360d01c317012b02]⟩,⟨2,0x65f6420a37c6b5d48f8a6e,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x1660979f47070e1e7ce160,0x1001200111100,[.raw 2 0x1f7f55f 10 0x134020304012c022404]⟩,⟨2,0x1492d7fa201a7a232130c6,0x1112001000011,[.raw 2 0x15fdff5 21 0x13902053805330530052b021d021906180a030a11]⟩,⟨2,0x11f17e0aad9cddc1acb550,0x110211000011,[.raw 2 0x35f5ff5 10 0x12c0224040134020304]⟩,⟨2,0x49a552381aad56a1e31e9c,0x1211001000011,[.raw 2 0x1d7dff5 8 0x13902012b020704]⟩,⟨2,0x39121e5acc8aba1dee099c,0x111201010001,[.raw 2 0x357ddfd 21 0xa360534052f0221041d021c0218140f013b020104]⟩,⟨2,0x117bc3298f681d31624336,0x110001011211,[.raw 2 0x35fdd75 12 0x133020404013b0134012c06]⟩,⟨2,0x3059159bb07f3c41cc6ab8,0x1110201000011,[.raw 2 0x15fdff5 23 0x139022404053805330530052b021d021906180a030a11]⟩,⟨2,0xdf3c1183beda37d1f5642a,0x110001001211,[.raw 2 0x35fdf75 24 0x13302553432300129022632240e1b18192c18040f01aa13]⟩,⟨2,0x5495059601b553593ce72a,0x1000010100102,[.raw 2 0x1ff77df 21 0x13b0132013006012801270a21181d0a1a46033c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7995.length) := [(0x53eac23f76f9a8992a1884,1,39),(0x2b440b058c4de7fc24dfae,3,38),(0x8310622752b06b4b6ca4b8,3,40),(0x6fa34aa98c16ebe00dbaa8,13,13),(0x506d3d7d87de1e5164c12c,13,22),(0x45e72d4de8345ebd3be46,13,38),(0x2104012d5070aa09633d52e,13,51),(0x27db789d16a0947c25fbd6e,13,53),(0x6861939030bda323c99026,13,57),(0x90faa0b4d4b987dcdaf90c,14,20),(0x21efb0a2f0b11cb2c0d624,15,15),(0x34dfb671899455b286b3cac,15,46),(0x3c84f08c55ccad187c63ae,15,48),(0xa8ce9b0bab3d3d4006378e,15,55),(0x63f09988216068fb18432,16,48),(0x4261975b162814e06b83ec,17,24),(0xe5fd0bf4f08d90d344b24,17,29),(0x3f59a6970f38ffaf84ec9c,18,29),(0xddc256482bcc0447992f08,19,29),(0x37434ad71a2787d4c36704,19,32),(0x14bbe27cd786a27796a05c6,19,52),(0x6c1dc5f3d659b6630895c,20,20),(0x1c88d6b59116176766b2a,20,39),(0x353cfb2bcccf776c7b839c,22,26),(0x70afea53e84a639fa03db0,22,33),(0x2c95cf7bb2b2849190771a,22,48),(0x4e5f1d57e5ae8d908325e6,23,56),(0xcc8aa168b4cd7768ef6b7c,24,24),(0x9bbd3e11215ab32c160dc4,24,28),(0x244b281e8bdcbb8c34eb80,24,39),(0x1248da8ca92950928ed446,24,42),(0x22aeaec453492f8f353f44c,25,25),(0xd482a5870c7a003065d7aa,25,50),(0xcf4c52410294d2ddf534e8,26,53),(0x9757bae9ca6961aa5dd56c,27,29),(0x1c9bd37b3449c6883e5f9da,27,51),(0x314e3e597965cd03945f4,27,56),(0xa431665c1ca4d8c8f33c08,28,29),(0xdfbf109a652c64c913bb24,29,29),(0xbcb08f4afd37b8e56a06e4,29,32),(0x888af6e57c933a9181970,29,33),(0x67ef18ae4e4bcfac4ff6da,31,48),(0x12a1e700e46ce772c2b02a,32,39),(0x5617bfa59184bd89b8ae4,32,40),(0xedc0ebcd84781a093fd0,32,41),(0x294d8e16ea311e415a99c82,32,43),(0x14d35ff1dfa5bc5fc308d6,32,53),(0x52c92c7cab01ce1a1e47072,33,51),(0xee7aa759642c7697b55b4,35,40),(0x1bcc77abe2de573cc1533a,38,48),(0x39e33cf9cbb3b59f668942,38,51),(0x232df3a20cd2b5ae2f2d79,38,55),(0xf752760edda92166c6d2,39,39),(0x3f4b14a4a86d61b4d0724d,39,51),(0x1eefb3b3fdd3f7e88a60d3,39,52),(0x9858b5bbe6542b2609521,39,59),(0xcd504f12db35581a86dd2,40,48),(0x7bb982eb25549d56aa23d0,40,51),(0x469a3c67f4e5c054ba3794,41,51),(0x19c10758fefc665110f5ca,41,56),(0x82396cc09516ce5b4fc0cc,41,59),(0x2b2458ffb9b8c98fcc05b5,42,48),(0x6dd78ec6b119788be2ef2d,42,51),(0x3a408c5b071ef5ea939e9c0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7995

namespace W113Vega13.C00.N7996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5d6f551c4bf65e5323a,0x110101001112,[.raw 2 0x35ddf57 19 0x53a053305320221041f021d02140f0f012d02]⟩,⟨2,0xf35c8d2da998397c52,0x1200110101100,[.raw 2 0x1fd775f 8 0x13a020704013b02]⟩,⟨2,0x10b1b50b64890cf416a,0x110101201100,[.raw 2 0x35ddf5f 24 0x233a23383c33192e012a012722200a17019111012d020104]⟩,⟨2,0x4da61b9362533b140f8,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0214390a370f360a35053001270a1f0a1902180414020e0e0d0a0c4b1b]⟩,⟨2,0xe8bd78801ba1b6bd34,0x110100201110,[.raw 2 0x35dff57 19 0x12e02010405360a32021f04190218020f0f0d]⟩,⟨2,0x319902eae96a9eef6dc,0x1001010210001,[.raw 2 0x1f77dfd 19 0x12d02053a05330220021e021d021902140a0f]⟩,⟨2,0x46af66344df997ddbf2,0x211001010011,[.raw 2 0x3d7ddf5 8 0x13b02013a020704]⟩,⟨2,0x25938b068fcff64dd82,0x110101010012,[.raw 2 0x35dddf7 29 0x13b0224040539053805360a35143305320a30142404190e1802161417]⟩,⟨2,0x157f9c65ce35ef5675e,0x1001010210011,[.raw 2 0x1f77df5 24 0x12d020104233a23383c33192e012a012722200a17019111]⟩,⟨2,0x1777caf4b027ae9d290,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x2cf15fcabb4d0b8f15e,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x2d51bbe66d40447edf2,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0xbdb18232bdb98a33ba,0x2110111100,[.raw 2 0x3fd755f 21 0x53805330530052b021d021906180a030a11013902]⟩,⟨2,0x181668fbb85b9b68956,0x1001010101102,[.raw 2 0x1f7775f 29 0x539053805360a35143305320a30142404190e1802161417013b022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7996.length) := [(0x1850e5e1ef07aa81318,1,39),(0x239a34354d1bc211218,1,50),(0x81bebe5d560295eeb0c,1,58),(0xb624a489ef1f1abd24,3,21),(0x1a03a4f3266c57d968a0,3,22),(0x159feff4c49d2225fa8,3,32),(0x5ad3888ff8fd45e36d4,3,38),(0x3a492a699432e9d620,3,40),(0x948aa96b3ca24ed371e,4,53),(0x560548aa0d42242e91e2,4,58),(0x124daca04f9a0a447e24,6,29),(0x2974412997db1faf92,13,51),(0x6df01fa4267650651c6,13,54),(0x1d829ac71f7168c6f20,13,55),(0xa0a272b60d16f957c4a,13,56),(0xd8eb5d596e428ec31da,13,57),(0x289c8dd819fe8d1decc,13,58),(0x6001f5a14477f671510,15,36),(0x845bf6e42abc9f2bba,15,55),(0xc5e10d79c274b86a2b6,16,51),(0x55e70471b7223531a9e,18,51),(0x54e544773f074040a2,19,51),(0x5c88160b58bb5236db4,20,24),(0x32c40a1369ace9bf3c4,20,25),(0x1622d1fab473595b07d0,20,36),(0x16632b6ad859354868,20,38),(0x316ac5b5d44fb39586,20,39),(0x2a83e6eb4b8239bcc46,20,48),(0x8e4f7c0dd0680e20248,20,51),(0x46d811339aba73f10e6,20,54),(0x2f16665ff3aaa158e62,20,56),(0x6637842b50f02e95436,20,58),(0x1644083615ef5e2c564,22,24),(0xca397ed264350e94d84,22,48),(0xdff7565dc01c490d8c,24,27),(0x196ea091cddc986244c,24,28),(0x61adfd2dc04bb3c95c8,24,29),(0x1f8fbc8fa94f66c1c3c,24,33),(0x289d7549d9c91c53522,24,52),(0x49b337b9d72874c81d8,24,53),(0x1588551c860e16dc438,25,25),(0xb0dbc49f07385685abc,25,35),(0x27c7f48d460d5bb6a42,25,45),(0x440dc00ee92bcedfdd2,25,46),(0x359fa72ecd37edfb584,25,50),(0xf0ea3190304730ab0,25,53),(0x6afcc584cb56838b4be,25,55),(0xb1a6f1d0dd95963f0a0,27,51),(0x61b0cb95c9d82b29608,29,29),(0x1074c33afbdd8502b48,29,32),(0x132084a6f9cec446be,29,38),(0x5f976498cd7d2aa9a10,29,51),(0x1797ec1ba842cce5812,30,56),(0x12b8956f2bdbc24d0f8c,31,36),(0x8c0b67ed66c734e1402,31,55),(0x4d23b945aaf5f3c7c50,32,46),(0x20a4d9227963efda722,32,53),(0x7bdb8bfd5609d9f6cf6,32,56),(0xcb3ebce5eba0d0447a0,32,58),(0x15a9c4026e4bd52d04,33,36),(0xbb60b25afbef0921cd2,33,51),(0x43a95fc1fc11643d2b8,36,38),(0x5fd3f71409abc21052,36,39),(0xcc1c7767a51af07666,36,40),(0x11c4111b8d0e0f1fcd2,36,42),(0x9bc44eac9105388b4,39,39),(0xb34ebcd1d433976d21,39,48),(0x25ff00c0a67310a58e7,39,51),(0x23756ae423ea8180fe4,39,52),(0x89606dc08ba2b48b1f,40,51),(0x28124d2895e300c336,40,55),(0x2e077238bb0b9120921,43,52),(0x1546450572ba3910d6d,47,55),(0x1f4e4c47b5195898823,48,53),(0x50662c23a1e66a76fea,51,55),(0x238c803988794a3b109,55,55),(0x7fc97218ad02f82b0f3,55,58),(0x89d2ca7c692de116e92,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7996

namespace W113Vega13.C00.N7998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x552736d76b2f2969970b0,0x201001010011,[.raw 2 0x3f7ddf5 30 0x138023c3632352333192f192e02267824061f2218141536101e0f01eb19]⟩,⟨2,0x50b5021aa4d72886754ac,0x102001010011,[.raw 2 0x37fddf5 30 0x13802373619330531322f322e01260a242a1808170a160a15341401b419]⟩,⟨2,0x750673294f819d9f9cd1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ab790a8f6c1a4b3196b0,0x1210110101100,[.raw 2 0x1dd775f 30 0x3c3632352333192f192e02267824061f2218141536101e0f01eb19013802]⟩,⟨2,0x17434e71f4aeb7a74befc,0x100201010011,[.raw 2 0x37fddf5 32 0x138022404373619330531322f322e01260a242a1808170a160a15341401b419]⟩,⟨2,0x29fa33b1849fef4268fc4,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d0205370f33322e022714240e210620021d12190214021314014619]⟩,⟨2,0x443724b52dc9fd4ad7a3e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xaa0104c5fba8e0064a1e,0x110100201110,[.raw 2 0x35dff57 19 0x12e02010405360a32021f04190218020f0f0d]⟩,⟨2,0xca3c493cffb449fe382a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x253b8d55b18f298fe0a82,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x13da4a390b6570771e68a,0x110101000112,[.raw 2 0x35ddfd7 35 0x6438643601e13402de334b30022a032705ee24321d141b1e150a1403db19012d020304]⟩,⟨2,0x59c2659f560911e7b0fbc,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x20f2ae6521a0ef64de48a,0x110011000211,[.raw 2 0x35f5ff5 12 0x1370130012f060134020304]⟩,⟨2,0x40359e5795c57c56fb470,0x1001010101102,[.raw 2 0x1f7775f 27 0x53605350a33053205300a240219061802140a1301380224020a06]⟩,⟨2,0x30385e14d8b7f01b2c232,0x110001001211,[.raw 2 0x35fdf75 24 0x13302553432300129022632240e1b18192c18040f01aa13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7998.length) := [(0x1cf6c0c85a29aa9941208,1,39),(0x3118c80822f830ca53df6,3,38),(0x157b484f89488f35def30,3,40),(0x2065c29c6567b7e637c666,4,53),(0x27e738c3ee2910f6a286c,10,38),(0x136bcbb826dac6f93eb150,12,16),(0x2aae41147c2f58f79c0c,13,39),(0xb2347296ff53dec6cd634,13,47),(0x33d202d8467382bd1f6,13,53),(0x110aacc7396f91040fab36,13,54),(0x11d39a404ecc1af87b6ea,14,51),(0xd16d9dc37c06d28c2e162,14,56),(0x4e39ed6ba09c5cd23168,15,15),(0x18bbd95a7955b040dd546,15,53),(0xdac3b6eec0baf280368c,16,24),(0x7d0415b1479d0e3e804c0,16,48),(0x17144bc8bb34d87b8cf1a8,16,51),(0xbf8be009d77bc94739618,18,51),(0x49dbd7ee2fac2a445ac2c,19,56),(0x4c535a80c302dcc1ff350,20,21),(0x47818e73c392c06661d94,20,24),(0x532ead258698f41b28464,20,31),(0x75913b15649732db1d0e,20,38),(0x417b08d8fb2f155e7f5b2,20,52),(0x1fffa6f414c520c2d4b30,20,54),(0x1c6b51029ac7c64be6c86,20,55),(0x1049ece0eadf33738567c,21,55),(0x349416378598501483a48,22,24),(0x63bcfc2a2c17e9a465342,22,48),(0x1e7f07ddfde364426173c,24,32),(0x529f97cca65d06e5e0c8,24,40),(0x50f8bd108d615bd975e6,24,41),(0x50c98a5e6974724fe7de,24,42),(0x634dfc1433030e603cff8,24,46),(0x701455ad5065469fc59c2,24,47),(0x2daf1b2603e3d69be57a0,25,25),(0x4c6559cd7a02164ba43c4,25,45),(0x1006319a41006ab0d8bb96,25,46),(0xba1b824cff75cfdc0912a,25,50),(0xf4523a7559307c97a7b4,25,53),(0x28389d379a445180f817a,25,54),(0x3411b2ddacd0229a22366,25,55),(0x2e875c146e23d250fa098,26,36),(0x36b8908359908cec31c48,27,36),(0x8ecf3ac880252f464a6d8,27,51),(0x121da182bba5905529e24,28,36),(0x4f17548a9761312959a68,29,29),(0x15c44057f969d885b04d6,29,52),(0xa7d598ab75dd36570bc00,29,54),(0x2ed423e2b8242f7948150,29,55),(0x90d28a3dac4fb6effe0e2,31,51),(0x35ab9e311ef7ab046e606,32,45),(0x124a8af527281a32efd918,32,46),(0x107dbee3c325a6f642872,32,53),(0x2c11d2e7ece12e5843c22,32,54),(0x326486f4aac40321e98e0,32,55),(0x36415af5f2de7e3734068,33,36),(0xbce24dfa780e4d05f2f24,33,47),(0x8166d1838401ec18532d8,33,51),(0x4f768951d2662f5eea3d4,36,38),(0xeb87f15796fcb647ad74,36,39),(0x730f45ce859ba5c91598,36,40),(0x3d54b28adfc77ba7754da,36,41),(0x3ca9bcce2ed579bc3448c,36,42),(0x5607b5d46d74cc65e87,39,39),(0x71b7978236ba9ecee6cc,39,51),(0x228adf0891ebee82ad5e7,39,52),(0x1594fa14f65a2c0c100df,39,56),(0xadee8ab640e88553c055,40,51),(0x172cf0c2876528a9aacca,42,51),(0x1294f2a779c823f0e1a162,43,43),(0x4a0983f42b8a841b7bb1c,45,45),(0x145c68192597005066c1b,48,53),(0x178e40cbb7b231d8e7810c,52,56),(0x1ebd7d10b1c7caf99b986,53,56),(0x145c68192597005066c1b,55,55),(0x131b614c84372321a685c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7998

namespace W113Vega13.C00.N8000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,18486,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4a9a7,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x2b4ef,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x138020f370f3505330f30142b142304200e1d0e1904130211020d3219]⟩,⟨2,995,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d0205340f330a24041f021d02140212140f]⟩,⟨2,91184,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d0205370f33322e022714240e210620021d12190214021314014619]⟩,⟨2,0x38dfe,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,10969,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d02010405370a3605340f332832322e02271e2414200c1f02176917]⟩,⟨2,89425,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,37100,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,35916,0x101001210011,[.raw 2 0x377ddf5 29 0xf370f3505330f30142b142304200e1d0e1904130211020d3219013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8000.length) := [(3438,0,0),(5140,0,1),(4268,0,2),(5112,0,3),(5106,0,4),(4866,0,5),(5469,0,6),(5933,0,7),(5273,0,8),(5680,0,9),(4705,0,10),(5443,0,11),(4830,0,12),(2733,1,1),(5518,1,2),(5422,1,3),(5636,1,4),(5604,1,5),(5331,1,6),(5295,1,7),(5243,1,8),(5192,1,9),(5529,1,10),(5473,1,11),(0x29d542,1,12),(0xea0fe,1,13),(0x252ec,1,24),(38936,1,48),(0x280d18,1,50),(0x161389,1,51),(0x1b93a,1,54),(0x358c6,1,57),(3443,2,2),(5620,2,3),(4777,2,4),(5488,2,5),(5477,2,6),(4835,2,7),(6185,2,8),(5580,2,9),(5279,2,10),(5347,2,11),(5792,2,12),(0x59d70d,3,3),(5503,3,4),(5494,3,5),(5387,3,6),(5297,3,7),(5453,3,8),(5332,3,9),(5657,3,10),(5355,3,11),(5490,3,12),(0xc465e,3,32),(0x6b7e08,3,36),(0x42d44c,3,43),(0x11144f,3,46),(0x1fd43f,3,52),(3290,4,4),(5921,4,5),(5133,4,6),(5574,4,7),(4549,4,8),(4836,4,9),(6451,4,10),(5449,4,11),(5515,4,12),(2905,5,5),(5295,5,6),(5301,5,7),(5064,5,8),(5061,5,9),(5905,5,10),(5481,5,11),(5656,5,12),(2733,6,6),(5406,6,7),(5588,6,8),(5505,6,9),(5220,6,10),(5376,6,11),(5391,6,12),(2815,7,7),(5172,7,8),(5381,7,9),(5334,7,10),(5398,7,11),(5191,7,12),(3093,8,8),(5828,8,9),(4882,8,10),(5276,8,11),(5403,8,12),(2857,9,9),(4919,9,10),(5319,9,11),(5232,9,12),(3411,10,10),(5252,10,11),(5569,10,12),(2761,11,11),(5477,11,12),(2807,12,12),(94352,13,20),(0x8a220,13,53),(0x47e5a,14,51),(0x6d310,20,24),(716,20,38),(6998,20,39),(0x539c1,20,48),(0x8152a,20,51),(0x3af89,24,29),(0x79e2e,24,36),(14141,24,39),(0x17a386,24,51),(0x2bd57,24,52),(0xa66cf,24,53),(0x6fc50,25,53),(0x41802,25,55),(0x1fb3f,29,29),(67738,29,32),(0x228645,29,36),(9670,29,39),(0x34404,29,43),(43441,29,46),(0x134b68,29,51),(0x92662,29,52),(0x5b5b0,29,53),(51715,29,54),(0xd0656,29,55),(0x3d00d,31,51),(0x1204bb,35,36),(0x1e58e6,36,43),(0x2a4c2c,36,46),(0xeca9f,36,48),(0x25f5ca,36,51),(0x34f16e,36,52),(0x2823cb,36,55),(0x24657,36,57),(28460,39,46),(6526,39,48),(83237,39,51),(13413,39,52),(18172,39,54),(66844,39,55),(0x1bf9c,43,49),(0x191748,43,52),(0x18a10,43,53),(0x2678f,43,55),(0x84ed7,46,46),(0x4230a,46,57),(0x13bd28,48,51),(0x8b300,48,53),(0xdb12d,48,55),(0x4974d,50,55),(0x11c844,51,51),(0x1e1f99,51,53),(0x24612,51,55),(0x37df5,52,52),(0xa663c,52,53),(0xac363,52,55),(0x33661,53,53),(0xbfe0d,53,54),(0xad87e,53,55),(0x547a2,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(338,![22,-8,9,-6,-39,-21,8,1,25,21,-40,-1,-8]),(67327,![0,2,0,-1,0,2,0,-1,-2,-2,-4,3,2]),(1272,![2,-18,-4,10,-5,-15,4,8,19,16,40,-26,-16]),(47936,![1,-2,-1,3,4,0,4,-4,2,-1,-2,-1,1]),(345,![37,-4,-40,-7,11,-6,-1,16,-18,-2,-5,2,-12])]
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
theorem conclusion : AffineWireTree.Solves t8000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8000

namespace W113Vega13.C00.N8002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x938897529f591b399fe18,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b025539019b382d361933192e0127101e241d081c62191a16081501f019]⟩,⟨2,0x38e9425244feee572ca840,0x110201010001,[.raw 2 0x35fddfd 23 0x13a020f390f370a3505302824021b0e18041428012313]⟩,⟨2,0x95a4364f358a8de5b9850,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d0205340f330a24041f021d02140212140f]⟩,⟨2,0xaf9d9b966cd73f3e5bd42,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d0205370f33322e022714240e210620021d12190214021314014619]⟩,⟨2,0x278097df8e58ec9c2f9768,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02413905380f360a350a301e2d02271424141f0819061802141c0d01871b]⟩,⟨2,0xa3532143b4713bbc9620c,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x138020f370f3505330a30192b142304200e1d0e190413020e020d3219]⟩,⟨2,0x5a91c29dd83a167682a96,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d020104053a053705360a332d32322e0227142412200e1f02186417]⟩,⟨2,0x6d9ba37444181a9584a94,0x110100201110,[.raw 2 0x35dff57 19 0x12e02010405360a32021f04190218020f0f0d]⟩,⟨2,0xeaed0350e0c00a6b79520,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x32198b936c61fc628e6c4,0x1001010111002,[.raw 2 0x1f7757f 31 0x12d020304193a1e391e3705363c3455331e30012a01b4240c1d0a1b018c17]⟩,⟨2,0x21d8ec05d1a242e5620588,0x1001010101112,[.raw 2 0x1f77757 23 0xa3505340a330530041f021a0619041804141413013a02]⟩,⟨2,0x93d5aed0e61b18a0e1df4,0x1001210101110,[.raw 2 0x1f77757 23 0xf390f370a3505302824021b0e18041428012313013a02]⟩,⟨2,0x15b767aeb264126743f738,0x110101001102,[.raw 2 0x35ddf5f 29 0xa3a0539053805370a360535053419331e24021d08181417012d020104]⟩,⟨2,0x225da46b284ea24146f3a4,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x2656ac0eb15d7282af027c,0x2110111100,[.raw 2 0x3fd755f 23 0x53a05380a370530052d052b041d06180a030f13013902]⟩,⟨2,0x1e97e340511300dd1d17a,0x1001011210001,[.raw 2 0x1f75dfd 19 0x5360a32021f04190218020f0f0d012e020104]⟩,⟨2,0x1f75e99d81433e4011e7c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x1788e993629d32c7d12c54,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x5c99ef9759f0267cd18c0,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013902]⟩,⟨2,0x1a637f5650b3d832564ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x16228e27e627d711dcdb26,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x497f86d850060002521e0,0x1001010100112,[.raw 2 0x1f777d7 27 0x539053705350a340a300a24021f0419021802160f15013a020304]⟩,⟨2,0x13ccb7f8cfbe0510e755c0,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8002.length) := [(0x2b6ba7e2e07964a0618070,1,39),(0x4e468728deab02827156a8,3,26),(0x24bf501a129c35f8c99fac,3,38),(0x10185eb75a49f940e31cd4,3,40),(0x25d6f9e59104f3fb5a558,13,29),(0x265451e6584c176c8bcbc,13,39),(0x5654cb5706ac17f0d247e4,13,53),(0xd8b5bdb4864cb30aa32bcc,13,57),(0x2c0e7fc8cfe42a986b9dfc,15,53),(0x478b74362d472d4968a728,16,24),(0x55c5b6a0a956d01dbd0e88,16,48),(0x87719db2956a07f766f6c8,16,51),(0x1781e99994a6b6fd65c974,17,43),(0x6353324d8d77550e85428,18,24),(0x10d7b120817e4c74d89878,18,51),(0x3ba3e21414cd2712ad124,19,51),(0x8b6ef597dba436d35f20,20,31),(0x2584ab3192f19e8c940760,20,36),(0x3bdc1a46ae00b8bf06044,20,38),(0x983d42c3689971e897cc,20,39),(0x43e9b8eb33c22a10ea999c,20,55),(0x3f0cdd149de4e94245f2e0,21,36),(0x15ee75ec6dd49d8963ac0c,21,55),(0x101e63e96fb0db766b8f08,22,24),(0x48dab49fc04e5c00280f68,22,48),(0x213620f70ca371ce44f20,23,48),(0x4e037daf68295c61c04b8,24,26),(0x37e51dd133b8a0863768,24,28),(0x327b575537cb8d036a9710,24,33),(0x55392151f4dc2d214c24c,24,39),(0x47705fdedbd682b45ec8a8,24,53),(0x1cc02d7c1dbd0af87f9f68,25,25),(0x37b40b61a1ee3edfb42df8,25,45),(0x309e27b995ec5936cd7488,25,50),(0x2b222069e41df352bdce7c,26,43),(0xdbe518be065e26e2c0bc4,26,51),(0x7d552155328253d09e5710,29,36),(0x46625f79caaddec2273c4,29,38),(0xf42278707a6434b45ec0,29,39),(0x7d6beacad5c85e29fea1f4,29,58),(0x13eb8de6aabcc1db85b8e4,30,52),(0xaab7588fc627d97bee45ac,31,51),(0x17f24f814de735c1bdf10,32,39),(0x267e3845c072acf43eb2cc,32,50),(0x9103959bb5d7c4b9ae74d8,32,53),(0x5e9970bdea8c61f461d5c,32,55),(0xa8d1fb243ca0711d06094,33,33),(0xdf14726cd7ed2c1f8968c0,33,36),(0x3baf4aa3ea89c53a648d0c,36,38),(0xf15958163a50663a81e4,36,42),(0xe53d189737f7a042692c8,38,46),(0xd1f94fd79ee25b136a2b0,38,55),(0xc75a26569e7c81b2471,39,39),(0x8b0810f7d39261c749c16,39,48),(0x819b13c2c44f24dfc2be,39,51),(0x12b55a6ca2ce403432c8a4,39,52),(0x1c966782db287e12ed7ac,39,55),(0x407c457d18a0abe970800,40,48),(0x4df0190dd0e7af2a0cffc,40,56),(0xfe6899e90c198c0b47c0,41,51),(0xd80f773f62050fcec38,42,48),(0x4b6638b10cf463fc07b64,42,51),(0x99159b7b5357cc90f6310,43,43),(0x3c5b9c69ca59e44eafd6e8,43,52),(0x5e198e6c3b2cdd6b56e41f,45,45),(0xbf677a8de1a567a7b1b5a,45,49),(0x8ec2e16a5828039da56e00,54,54),(0x8c0042c23298679f586dd6,54,56),(0xae85867dc89fcdadcc5710,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8002

namespace W113Vega13.C00.N8003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13ee8b85b80d026c7ca5a0,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d0205340f330a24041f021d02140212140f]⟩,⟨2,0xe851385c0d1d14f569f02,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x138020f370f3505330a30192b142304200e1d0e190413020e020d3219]⟩,⟨2,0x216b04d4b05759e00c2e1e,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053a1e390536192d01270a240a1f0c0d3c11]⟩,⟨2,0x14ce462dd53bf4fd9cb3c8,0x110101001112,[.raw 2 0x35ddf57 19 0x5340f330a24041f021d02140212140f012d02]⟩,⟨2,0x48f6719587bf827331a78,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d0205370f33322e022714240e210620021d12190214021314014619]⟩,⟨2,0x2eb02720cddd49b8f43598,0x1001010101210,[.raw 2 0x1f77777 25 0x13a020a360a3405320a30052f0a240621022002180a061415]⟩,⟨2,0x4b5428fd236724dff90b6,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d02010405370a3605340f332832322e02271e2414200c1f02176917]⟩,⟨2,0x99abf31073aada673ac10,0x110101010201,[.raw 2 0x35dddfd 25 0xa360a3405320a30052f0a240621022002180a061415013a02]⟩,⟨2,0x40c4d53c4224d36d6bed6,0x1000210101110,[.raw 2 0x1ff7757 21 0x13a0224040a360534052f0221041d021c0218140f]⟩,⟨2,0xd2587fdc8ded80144515e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x6a2f80f8b8550d84fb664,0x200110101100,[.raw 2 0x3fd775f 14 0x13a0136012b0224080139020404]⟩,⟨2,0x1424edb3d5d3fba9e81e2,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013902]⟩,⟨2,0xbf346665e40bc03428b3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x103e5eee6d43a17312f6ae,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020304]⟩,⟨2,0x2227182d99cf1d4a84ad0,0x111021010001,[.raw 2 0x357ddfd 10 0x136020404013a022404]⟩,⟨2,0x624f0292e03b8a27e3a94,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xf8d54f515b76e61996fdc,0x110011000211,[.raw 2 0x35f5ff5 10 0x1300206040134020304]⟩,⟨2,0x4e7091cfd78151ac7b8d2,0x112101010001,[.raw 2 0x35dddfd 19 0xa360534052f0221041d021c0218140f013a02]⟩,⟨2,0x692f5c3b23013699b5d0a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x25bf20af555d7cbdc120e,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53a1e390536192d01270a240a1f0c0d3c11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8003.length) := [(0x1ee9a2df4bf38bff27c69e,3,38),(0x319f40dc546e164153dd8,3,40),(0x73cd58ef43e4214eecdbc,13,29),(0xfb9da868e10a2447a49c8,13,53),(0x7fc650958ea0b7e53b3d0c,13,57),(0x839b75a8d70ef6d9b47b4,14,29),(0x256346b33666d1d0f3c5ac,14,51),(0x5e8090a08f749fe58bf58,14,57),(0x3c07bc0f1f3afc4046d444,14,58),(0x3860606d6626f5edab3750,16,24),(0x5b669f4672a3550e2cecac,16,51),(0x27a01c7eb76b9a51fca7d0,18,51),(0x2d66585418c18301443790,20,24),(0x18347c815084a8fe70a6e,20,48),(0x37abdea943581c10225bd6,20,54),(0x3d6894a827fe2cf958bea,20,55),(0x54854205b8989dbc347980,21,36),(0x15d6b1f13b583bbf4a4d40,22,24),(0x2707c606044e5fda383e84,22,48),(0x19917077836fb1765aab88,22,51),(0x40b8705410114769c40128,24,25),(0x292b9ab912e55aca8114f4,24,29),(0x40b54672103a31122957f2,24,51),(0x50d9eac93e886482c29e58,24,53),(0x4b30a1b249b87f756a30a8,25,50),(0x24c43f47d4bd9cfdf6bafc,25,52),(0x19c5e1982417ff08d30cb0,25,54),(0x748299552dcd131a93d330,26,36),(0x2c5938302135483844ace,26,47),(0x11aedfc0048a9a51f14b9c,28,36),(0xe5ad03e6bc20891146574,29,29),(0x2aa070f9aa43848f9eadf4,29,36),(0x87b8960c6972ab059838,29,38),(0x1081f57085c46e2c73ce0,29,39),(0x32c0f302adc53b89c1662,29,48),(0x2f0ca3598b6e27f919930a,29,55),(0x2ac84de14cd34538d72b10,30,54),(0x49c2fb00a5802cd7b19cde,31,51),(0x329c5111c846299769fb8,32,32),(0x27c3ad5266eab83375940,32,40),(0x28a4a6d85b52adc992356c,32,45),(0x325a79a8abbace77d8455e,32,46),(0x2ad66b5212ed5fe0804e,32,49),(0x1ec09952c03eda2013fb2c,32,50),(0x16179e703d1aa2306d2886,32,56),(0x496b89faafc942cc23d4,33,33),(0xbc7adc2390c3cad65a8c28,33,36),(0x6ec99fd7ac55473a662e7e,33,47),(0x1b73477014d7965b19a478,36,38),(0xead25dc813b0273980270,36,41),(0x35d5f569da3800d0b4cc8,38,46),(0x2d580aec099722b59b1,38,58),(0xe641476063fc7666755,39,48),(0x10183091ddfcba38bd24a7,39,52),(0x892e000b813708731409,39,58),(0x554175280aa4a6a0a7970,40,45),(0x41c2e9706d14fb00c5018,40,48),(0x2ff816a47e39ac9507661,40,54),(0x162e8c9e20022d6c7ed3f,40,56),(0x23681587ad24b42066264,41,48),(0x255e628655ee216b9b130,42,51),(0x420de482cb7a8aedc4d6ee,43,43),(0x111c62123addeb84985f92,43,49),(0x604c9a0b23aaf26727dc40,43,50),(0x7857880ec8898c1da7de0d,43,52),(0x24883f3060565d89477345,43,53),(0x6585312503a1c7c934f612,45,45),(0x40800292b51f913998a595,47,53),(0x3ffc2213887ac6ce2a4d4c,49,49),(0xca1ff1ceb8eb83f84ad50,54,54),(0x1784a1d8dfb507b1827a8f,54,56),(0x4ee95054be6dcfe8ae7966,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8003

namespace W113Vega13.C00.N8005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7973edc080b31f26a14,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205320a310a24021f021d0218021402120f11]⟩,⟨2,0xb5d382fea220b26eaba,0x110010000211,[.raw 2 0x35f7ff5 21 0x1300205350a33193201270a240621021d0e181911]⟩,⟨2,0x7b9d30e50513fe17b92,0x110101001112,[.raw 2 0x35ddf57 19 0xa330a24011d011b0118011401120a0f012d02]⟩,⟨2,0x2f196c06095943112fa,0x110020000111,[.raw 2 0x35fffd5 21 0x1300214350a340a3201270a24021d0e1806171911]⟩,⟨2,0x10ef86768be4df6fce6,0x110021001011,[.raw 2 0x35fdf75 21 0x13402643532323230032a022732240a1d64187d11]⟩,⟨2,0x1748e0fdcceed23fbeda,0x110001020011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x60a53ac85a21348394c,0x110001001211,[.raw 2 0x35fdf75 21 0x13302643532323230032a022732240a1d64187d11]⟩,⟨2,0x81f17b3451a2f2b4262,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x49894a8abdee3bc21de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x232ec9d04f6080d4e7e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1ec75e14696e78c3d22,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020a330a24011d011b0118011401120a0f]⟩,⟨2,0x2ee37c6cf60801bd484,0x110110201100,[.raw 2 0x35d7f5f 29 0x19347d3001af2e192d192c042801263224321e3c1802ac150132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8005.length) := [(0xad4b935d529a6186ec4,2,39),(0x275fe9260d4815b32d0,3,40),(0x1c8e2b3e85d62cb234f4,12,13),(0xe0ec3f87782860dbc3c,12,18),(0xb6c0728db93b68a8a0,13,14),(0xe9a5e9fbffd4e4b7244,13,51),(0x257f637a7dddd95ac0,14,14),(0xd0df436c5d1b2b3b0c,14,18),(0x2ad0169430adb445fa,14,39),(0x20d44dbe7cbe114f43c,15,51),(0x3566d4f7c85fbc8bedc,16,17),(0x4b13e0ec07d6c77f2c0,16,19),(0x6e9c0436d20168df9cc,16,46),(0xaa210e2af93aee31516,16,47),(0xe256bfd3dc8b5b31462,16,51),(0xd14c4d1794060b381a,17,39),(0x12b585f2012227d4bc3e,17,43),(0x4d5f9c33d64fda5cf44,17,48),(0x380e2a013ea3bcd1d48,18,18),(0x441e9df838533068c18,19,29),(0x703d605a0a1c4265ce,19,43),(0x15e00fbf0f6d45b7f08,19,46),(0x6236bcf24fbb8f1f206,19,48),(0x12b3e1a20e30a36dc276,19,51),(0x1329a0c4c50b6099ee86,19,53),(0x93f29e20db33ce23424,20,25),(0x24e512c98adee848a7e,20,39),(0x4dad104ea0a42b228c,20,40),(0x158591c1a92a8f69b24,20,42),(0x8372639b5e22a04f086,20,43),(0x143d082cf9c4b521bc,20,50),(0x21763ffc5a0c7b0ae79e,20,52),(0x68673264e8329b65046,20,53),(0x1f704760cec077914de2,21,52),(0x13b0d3a8d713af92faba,22,43),(0x24faaf5ca899b303450,22,45),(0x1075c5b90b7cc8183be8,22,47),(0x20229065266472097858,22,48),(0x734c75131b806ec3594,22,52),(0x1c4f36dc513d6fb4cc8e,22,53),(0x5a8c604828e6ff9bca0,23,24),(0xba36d7631b65da9e200,24,24),(0x1501b789a83b4d6716a,24,39),(0x179686501e1ec2c3ee6,24,42),(0xb93a83eca017005d612,24,45),(0x84e6b0915e59a2fb614,25,25),(0x1b13cc9cbf04d7b4478,25,50),(0xb4c25cdbcca49bf2802,26,46),(0x159e7fb7a34b58e571e4,26,48),(0xe934167710b296d34a0,26,50),(0x68d321503e59d2e866c,28,46),(0x116a75872ffc7dde9c8,29,29),(0xb36892da23f61d08e2,29,39),(0xd9a8fb3cb02a86b774,29,41),(0xb0af6817f4f7872e8a,29,42),(0x25c142eb644fa4b5514,29,47),(0x1371ffd9ffd025667c1e,29,52),(0xb07c69e68af87baa6fa,29,53),(0x2c610849a5fea322ce38,30,36),(0x2d4e175c17204d96b22,30,50),(0x39aebd1ec6f37ab38a0,31,31),(0x10cee09c6536d2c66892,33,46),(0xb44f9909ae8008ab7ba,33,47),(0xc765ccddf3dfbd069f0,33,48),(0xb0087420c1ad1a5cbe4,33,51),(0x1effbc0c84f8a569cd3c,33,53),(0xb07aedc2f04ec7c458,36,38),(0xf7b3dc1d5f752a62b2,36,42),(0x75576616b0cbde0e,39,39),(0x18791ece060be4a3496,39,48),(0x4929087a6864d7cea5b,39,50),(0x21c511a8208a2bbed0e,39,51),(0x459beacf5d88135da95,39,53),(0x2c0408527507e62280b,40,52),(0x1e3c2edf9045a49e0f6,41,46),(0xb07a185efd6c7d9463,41,48),(0x6c23948ccbd3882167d,41,50),(0x12ac6d5749426788f6a,41,51),(0x27d8682b736f9e6e28e,41,53),(0x23fd2dfb874f30c5f55,42,48)]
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
theorem conclusion : AffineWireTree.Solves t8005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8005

namespace W113Vega13.C00.N8009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2c676,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,16830,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x45085,0x1201001010011,[.raw 2 0x1f7ddf5 21 0x1380205371e30232e052c01280a240a1e0c183c11]⟩,⟨2,0x4c78d,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d023735018733012a6e2414210a1f161d0a140a1201b913]⟩,⟨2,14753,0x210110101100,[.raw 2 0x3dd775f 21 0x5371e30232e052c01280a240a1e0c183c11013802]⟩,⟨2,0x2e858,0x110101001112,[.raw 2 0x35ddf57 25 0x3735018733012a6e2414210a1f161d0a140a1201b913012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8009.length) := [(17048,0,0),(34204,0,1),(33993,0,2),(33950,0,3),(34168,0,4),(34353,0,5),(33994,0,6),(34084,0,7),(33849,0,8),(34250,0,9),(34189,0,10),(34069,0,11),(34354,0,12),(17294,1,1),(33586,1,2),(33610,1,3),(34065,1,4),(34132,1,5),(34490,1,6),(34615,1,7),(33696,1,8),(34578,1,9),(33781,1,10),(33715,1,11),(34703,1,12),(71288,1,39),(0x154c35,1,47),(0x396732,1,50),(0x6c0ae,1,56),(17307,2,2),(34569,2,3),(34230,2,4),(34218,2,5),(33667,2,6),(33464,2,7),(34529,2,8),(33570,2,9),(34564,2,10),(34599,2,11),(33330,2,12),(17234,3,3),(34272,3,4),(34397,3,5),(33558,3,6),(33371,3,7),(34432,3,8),(33551,3,9),(34682,3,10),(34640,3,11),(33287,3,12),(39291,3,24),(0x29e893,3,48),(17021,4,4),(33968,4,5),(34052,4,6),(34151,4,7),(34131,4,8),(34165,4,9),(34076,4,10),(34096,4,11),(34347,4,12),(0x6cd10,4,50),(16750,5,5),(34325,5,6),(34190,5,7),(34355,5,8),(34156,5,9),(33942,5,10),(34125,5,11),(34242,5,12),(17314,6,6),(34738,6,7),(33829,6,8),(34348,6,9),(33693,6,10),(33683,6,11),(34190,6,12),(17445,7,7),(33722,7,8),(34555,7,9),(33527,7,10),(33526,7,11),(34502,7,12),(17247,8,8),(33569,8,9),(34461,8,10),(34487,8,11),(33242,8,12),(17335,9,9),(33841,9,10),(33702,9,11),(34945,9,12),(17236,10,10),(34524,10,11),(33911,10,12),(0x3a87e,10,51),(17652,10,56),(17280,11,11),(33640,11,12),(17672,12,12),(0xe0a44,12,50),(56358,15,29),(0x1cdfd,16,24),(0x19f6e,18,24),(70542,20,24),(69,20,27),(32443,20,31),(63439,20,43),(89763,20,51),(0x3f92f,20,53),(5455,20,54),(0x229f0,20,56),(16541,22,29),(0xae505,24,36),(72404,24,39),(0x63e33,24,46),(0x1f3d3,24,47),(0x13078c,24,49),(0x5f7bc,24,51),(0x429d8,24,52),(0x88c6d,24,54),(0x880de,25,46),(0x216ca,29,31),(38461,29,32),(0x2965c,29,33),(24324,29,38),(7117,29,39),(0x5dd20,29,47),(0x6a3c1,29,49),(0x34329,29,51),(0x26901,29,52),(0x135ebd,29,53),(69410,29,54),(0x89d96,34,48),(0x68ef1,36,44),(0x79bfd,36,45),(0x2aa026,36,46),(0x7e5c9,36,47),(0x27566e,36,48),(0xb1d0e,36,50),(0x2d13ba,36,55),(37545,38,51),(873,38,52),(0x1bb8a,39,52),(0xb7e83,43,46),(0x5e074,43,48),(0xa5a26,45,48),(0x26a817,45,55),(0x116422,46,48),(0x299f56,46,54),(0x137ea9,46,55),(0x2210b,47,49),(0x7d9e9,47,51),(0x20fd6,48,48),(0x5b0f6,48,52),(0x34a067,48,53),(0x221a6,48,56),(0x122874,50,55),(0xb2231,50,56),(0x64d88,51,51),(0x19e2e7,51,52),(0x3e46a,51,53),(0x164a71,52,54),(0x1c1c9e,53,54),(0x98318,53,55),(75008,54,56),(44824,55,56),(0x52e20,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17266,![1,1,-1,2,3,0,-4,-3,-2,-1,3,1,4]),(1620,![18,1,10,25,-12,-40,7,2,15,6,-10,1,21]),(0x1bbfe,![1,-4,-3,4,1,0,-1,2,1,-3,1,2,-4]),(58887,![3,-2,-2,-4,2,0,1,2,1,-4,-1,-2,3]),(65613,![2,0,0,1,1,-1,-3,-2,-1,1,2,1,4]),(1095,![17,0,2,9,6,-10,-26,-24,-12,15,17,10,40]),(0x28ea1,![0,2,2,2,0,-4,2,0,2,-1,-1,0,2]),(334,![6,28,-33,-34,1,0,23,34,-28,30,-24,-28,40])]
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
theorem conclusion : AffineWireTree.Solves t8009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8009

namespace W113Vega13.C00.N8011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x375af65f37305d7738f94,0x1001210101100,[.raw 2 0x1f7775f 8 0x135020139020104]⟩,⟨2,0x4c19ebbf6ce233728024,0x1001210101110,[.raw 2 0x1f77757 8 0x135020104013902]⟩,⟨2,0x2783d4fa8337ae2c8e3e0,0x110101001112,[.raw 2 0x35ddf57 25 0x3735018733012a6e2414210a1f161d0a140a1201b913012d02]⟩,⟨2,0x22c29034ed197acf8b498,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020132020b020106]⟩,⟨2,0x3104a2ca172339b50d7c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2e5bb0becf6688bae51b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x122fcba8f80ed0e319304,0x110201010001,[.raw 2 0x35fddfd 8 0x139020135020104]⟩,⟨2,0x13e23b37fbb03a75f9c6c,0x110201010011,[.raw 2 0x35fddf5 8 0x139020104013502]⟩,⟨2,0x14d2cc31bc8c287d10b5c,0x110101010002,[.raw 2 0x35dddff 12 0x13902013501310130020108]⟩,⟨2,0xc3ecc1bd3e911a610048,0x110101201100,[.raw 2 0x35ddf5f 25 0x5390538053314320f2e052b01270620061f2813012d020104]⟩,⟨2,0x6509083beeb128c1d0c,0x1001010101112,[.raw 2 0x1f77757 12 0x13501310130020108013902]⟩,⟨2,0x105fd9f0ccac32162d414,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa676260664579a8c2d60,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2b84d463c990c71414a0,0x1110100201100,[.raw 2 0x15dff5f 21 0x12e020c0405380533052c052b021d061902180a0f]⟩,⟨2,0x1ca1fe6e0ffa6e94ffb8,0x1001010100112,[.raw 2 0x1f777d7 14 0x135013201300201080139020304]⟩,⟨2,0x8c25bae0e8372ec139b4,0x110010000211,[.raw 2 0x35f7ff5 23 0x130022d361933053214310127121d1c18081508115a13]⟩,⟨2,0x76cddf940c6d26d40d34,0x110010000112,[.raw 2 0x35f7fd7 23 0x13002053505320a310a240221021d0217021402121413]⟩,⟨2,0x3b1a1d96b4314e23f838,0x101001210001,[.raw 2 0x377ddfd 14 0x132012c012b060138020c020106]⟩,⟨2,0x4063a05917ae0da70e34,0x1001010210011,[.raw 2 0x1f77df5 25 0x12d02010405390538053314320f2e052b01270620061f2813]⟩,⟨2,0x975a62723fb2f9a9828,0x101001210011,[.raw 2 0x377ddf5 14 0x132012c012b0201080138020c04]⟩,⟨2,0x14a010256c6ae0c22594,0x1101001210011,[.raw 2 0x177ddf5 10 0x132020b020106013802]⟩,⟨2,0x21f66b87d171062d0f24,0x11011200011,[.raw 2 0x3d75ff5 23 0xa3805330532052e0a2c021d061902140f11012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8011.length) := [(0x1d8d94bdbcb3d11bca8,3,40),(0x4aeb8ce0b7090648f4670,12,14),(0x5a888d78759811e578c10,12,15),(0x28291b98f0edb16be6b8,12,38),(0x2b2a851e00d4384f44f48,13,48),(0xc0e36e938caaa5f7803b0,13,52),(0x12de5003673da86ee0388c,13,53),(0xc9b095f53d12f671a754,15,49),(0x2dad9cc3c2fef798a7ac0,16,24),(0x9d9765cd4abacb83ac78,16,43),(0xf1a0dbe9e3f1351cc114,16,48),(0x1bd225d752b9eb1d23974,16,50),(0xa00c2249da7facebc163c,16,51),(0x2fd08b677b51edb637924,16,54),(0x24b09b924e1fb72fecdb8,18,54),(0x29a4bd0521f93b38e5a00,18,55),(0x7c37773df7b7bfd05e8f0,19,43),(0x5d1423de4596c7d04f460,20,36),(0x2fd276e160c27821a3f8,20,39),(0x3e8f8f8c0c52b704a5718,20,53),(0x70067f63590fa86a648,22,48),(0xe25b29f636cecbb75bb8,22,52),(0xf8686f64172055a96638,23,50),(0x8a24f658085eee8150fc,24,39),(0x1ee1eb7b6688579bc43c,24,40),(0x12bbc3d95b30ce651f100,24,45),(0x10fa7b6ddc0dca3f4ce2c,24,50),(0x653f57158c65f19feae68,24,52),(0x36d56c01c867da4d66bf8,25,25),(0x2439d7282c6e5e2b777a0,25,29),(0xf4c07e23f4ee74c91918,25,43),(0x4651fa321d6bdfa0199b0,26,43),(0x47c343011d9d64958b1c4,26,48),(0x294cd49895fca7acd36c,26,50),(0x102ec66e81862ee60060,29,29),(0x1e7142d6db00943f24448,29,36),(0xa683a6c24e2b39d1fa32,29,39),(0xa7d49774ab4f7f61d3e0,29,52),(0xc1061c3bf1b5b25b66df8,29,57),(0x5200ac0bbf07152752e10,31,46),(0x2559f6fcccce7aee63bb0,31,50),(0x5942fc21a489dbd891f54,31,51),(0xd4f60105ea3f21268a0f0,32,36),(0x424574db7129b9436cee8,32,43),(0x111b494d5ca94f27e9590,32,52),(0x8c34fb800171b93e447d0,33,36),(0x11805d997a97320c498d0,33,46),(0x811c35d0bd6606578b1f8,33,51),(0x5913de959d7815396000,33,52),(0x8885d975c7a18fcf6ce,38,51),(0x30e0875ab9a76eef440e,38,52),(0xde459b2d5994529ebdb2,38,53),(0x86f942eac7bb2bdde3d,39,39),(0x12677489763ba4a413d04,39,48),(0x87d3f83fbbc3a28c603f,39,50),(0x3b5c5708a472b05e16bd,39,51),(0xa32ef45a113be91cd0e3,39,54),(0x64ee6a6a76e3ccb05c80,40,46),(0x62a53ec838c33d09f22,40,49),(0x65bffa0529320338ec2a,40,51),(0x2cb1b4a1cfd5636fc3a8,40,56),(0x2038fedb3e79505550ec,41,43),(0x866d7ec801ce32bbfe44,41,51),(0x3a1b8cf52e25f987fd5a,42,51),(0x585ff2e9afaae0aae194,43,43),(0x7f6862085a9d2e28a686,45,45),(0x39f9c6ed4ecb0a59efc6c,46,56),(0x2a01042000595d815b89c,47,47),(0xc051efd99d77d30feb54,47,52),(0xd6a542d7b6af00367492c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8011

namespace W113Vega13.C00.N8012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c5d9a848121b6c78aae9e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25d92a2caef65ef1d8e78,0x1001010201110,[.raw 2 0x1f77f57 34 0x139021938193403903202de30192e192b0e29012805bc24018c20141d781c05d519]⟩,⟨2,0x2306aeeeb7205097e1cf68,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2855a684d20e70f826524e,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13802053905330532052b0a230613040d140f]⟩,⟨2,0xba44bc734230428460406,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02193801fa3402ac323230192f082902270a1d141950156e1403f417]⟩,⟨2,0xc692936b3d7148811cc3e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8dda89d7fffa97b54e68a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x20f28aab5a5fa05e277a3e,0x2001010101110,[.raw 2 0x3f77757 6 0x13902012f02]⟩,⟨2,0x1c5960d651af5edcf3fdb6,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d023735018733012a6e2414210a1f161d0a140a1201b913]⟩,⟨2,0x1fe5d4ac279b3bf5ed9390,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013902]⟩,⟨2,0x2131faa9bc1c9e2e1e3894,0x110101001112,[.raw 2 0x35ddf57 25 0x3735018733012a6e2414210a1f161d0a140a1201b913012d02]⟩,⟨2,0xd071a5c1bd1de528d9bba,0x110101201110,[.raw 2 0x35ddf57 30 0x1939323646334b2e012708201c1e1e1d1419081408130a1001a519012d02]⟩,⟨2,0x7f2c90a11b543894c412,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138020c040539053305320a2c0f2b0a23041d041902131413]⟩,⟨2,0x1131d80ea080e6de74508,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d021939323646334b2e012708201c1e1e1d1419081408130a1001a519]⟩,⟨2,0x4d4216c15fd2cc34cdd6c,0x110020000111,[.raw 2 0x35fffd5 24 0x1300203c23704290b2702de242821461d6e186e1705d511]⟩,⟨2,0x236408adea6adc025c2850,0x110010000112,[.raw 2 0x35f7fd7 23 0x13002053505320a310a240221021d0217021402121413]⟩,⟨2,0xd1e05fbbacf100791d106,0x1101001210011,[.raw 2 0x177ddf5 19 0x53905330532052b0a230613040d140f013802]⟩,⟨2,0x75db06bba1c638d740c1e,0x1011011200011,[.raw 2 0x1d75ff5 30 0x193801fa3402ac323230192f082902270a1d141950156e1403f417012b02]⟩,⟨2,0xde7fdfe480f5909aa720a,0x1010101112,[.raw 2 0x3f77757 27 0xf39053805350a3405330f320a30052b0a24061d04180a17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8012.length) := [(0x41eddd301dafee7ad4328,3,40),(0x40c73e8044e32d7726cf58,13,36),(0x2d3da2b5c776b397ac1b96,13,48),(0x1d72d9ca58bd451f655f8c,13,52),(0x3b18004ffa36554271cb70,13,53),(0xdc5fd5bb5c40efcad402,14,39),(0x12ce077f8e68d238a2dd66,14,48),(0x28297623cc65d129cc7dd4,16,24),(0x21a362a77e58a1ed3b8118,16,47),(0x61127aa4d4172047a08440,16,48),(0x7902787fcc09fea9574454,16,51),(0x758721a34f11aac9f53fca,16,54),(0x27a0eaa136a0303ccb4926,18,47),(0x7fccaead4077210f29b18,18,55),(0x46adde1b5e39985e096f74,19,43),(0x1110ae91112fbe058e98c8,19,54),(0x52c43f05d18f0b27984740,20,47),(0x4031f3dfaadd4c25f4b124,22,24),(0xc31fac67e18191e837328,22,36),(0x4b44c66bdce82ccc3fec4e,22,52),(0xb44b93820e851be66e676,22,56),(0x2b5e09f4ee857d96c3d81c,23,55),(0xafd830e845dbcfd314d2e,24,39),(0x24bac1463b0c600d2a022,24,41),(0x1998737c2d7f8391ad34c4,24,46),(0x13b31081325746a4ae88ec,24,49),(0x15d27afc7b233050d13dc2,24,50),(0x4e5ccc622eb90d7a92d2f6,24,52),(0x10b36671dca7746684051c,25,25),(0xed2c39bb5776591017610,25,29),(0xbe1d1056759560debc340,25,50),(0x6cdd9a49f637d1760e50c,26,43),(0x3092bf0592428df94ea654,26,48),(0x2387c52ac71fcd0a3cc75c,29,29),(0x702651d501befdf5016eec,29,31),(0x2915627473940da7d28da0,29,36),(0x7b85fe7c98c75aa5b3baa,29,38),(0xa76dc460f6a34e6685574,29,39),(0x3ca46192b1a0fcbc8330a,29,41),(0xf916d537c93cdeed1062c,29,47),(0x1beea1052efbe0dc955bd0,29,55),(0x202ba336c8cb2974801ee6,29,56),(0x241730563708379be09f1a,30,50),(0x1132bcd24752e368580db4,31,48),(0xb73281a19044c4cb4cc382,31,51),(0x2432d503ccc2465d3188c,32,46),(0x1fc5a18a5292dbf23b5032,32,50),(0x1972ae03398ca9febe151c,32,53),(0x94e2c512eb7c7c3ca2434a,33,47),(0x261f96171eaba06a318702,33,48),(0x1e236f414a42f6caf601a4,36,38),(0x5dd53953f7ff5cbc15434,38,46),(0xeb59d1c1b340f98b84fec,38,52),(0x55db337954496db00c0d7,38,56),(0x479e82c8c3f050335e0c,39,39),(0x15e006cb578f206e1f2d58,39,48),(0x5afea2e5687dc643b33b8,39,51),(0x11132e73b0b95d939a5deb,39,54),(0x3e5b7a583a2649b9b4c1,39,57),(0x1269bece8848af90c8af9,40,46),(0x8899e80e13eae7d8aa8b1,40,47),(0x3bed46f4f048860b1946d,40,49),(0x251114acb3c864c523cd3,40,52),(0x166de6060b211db65cf33,40,55),(0x1c9be61444a9f9719b157,40,56),(0x716cbdfaa2c51efc8d931,41,50),(0x127bb49713c3aa1b1b078,42,48),(0x330d7dc8306d243bb323a,42,57),(0x123e23f126906c41a25890a,43,43),(0x988bea7b2e9eb90c82ccc0,43,49),(0x20bf2490cbc4197b68723e,46,54),(0x9bc4c77fae703923076fc,46,56),(0x19f33b07039e36c3e18b66a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8012

namespace W113Vega13.C00.N8015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x84083cd9a99a30f31a08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9ffb7dadd081bb738854,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x184b27d171f006b1d4c4e,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13902053405300a2c0420041d021a02190418040d1413]⟩,⟨2,0x95db2609052c3f0e3cfe,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x695b9c9b96e552714d2a,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201390138012b06]⟩,⟨2,0x2db4874f87ffdbd991f0,0x100100121100,[.raw 2 0x37df75f 6 0x12b02013802]⟩,⟨2,0x415cb4df1630d1edbb66,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x33ff534c49031b6aa114,0x120100101100,[.raw 2 0x37df75f 6 0x12e02013802]⟩,⟨2,0x4d35b498bb0b30e905fe,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x139021933012a0229012702a2231420441d0a1c1e1a0a0d01c315]⟩,⟨2,0x1adce6149f5dc031db70,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x56cbe00d6561f6a05c08,0x110101001112,[.raw 2 0x35ddf57 19 0x53705360a33041f021d02140212140f012d02]⟩,⟨2,0x504f770edfdd16e69a94,0x111001210011,[.raw 2 0x357ddf5 27 0x1933012a0229012702a2231420441d0a1c1e1a0a0d01c315013902]⟩,⟨2,0x357d5578c19f458ff3dc,0x110101201110,[.raw 2 0x35ddf57 27 0x19362d33322e01270820121e0a1d0a190814081332017317012d02]⟩,⟨2,0xbb9aee2c0c193383d0b4,0x110101201100,[.raw 2 0x35ddf5f 27 0xa39053405331932192e01270c20061f021d021b3715012d020104]⟩,⟨2,0x17532a114990ebc284b6,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x8ff2c2f812bbdd37584a,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0219362d33322e01270820121e0a1d0a190814081332017317]⟩,⟨2,0x3020d75b47b3fa3c8b64,0x1001010111002,[.raw 2 0x1f7757f 25 0x12d0203040a3914371936053319321e300127081f0e1d3213]⟩,⟨2,0x15a9ca78eb7fed1afdc8,0x110101000112,[.raw 2 0x35ddfd7 25 0xa3914371936053319321e300127081f0e1d3213012d020304]⟩,⟨2,0x7eadc14511a0c1222ae6,0x1000010101102,[.raw 2 0x1ff775f 26 0x1390131013006012a01290128012701261421461d141a01af11]⟩,⟨2,0x11c8117a5ce99eebf222,0x1011011200011,[.raw 2 0x1d75ff5 31 0x193919387d340196321930192e042901270a1d0a192815321401fa19012b02]⟩,⟨2,0x7cc2b44445dadf03e5c,0x1001010210011,[.raw 2 0x1f77df5 27 0x12d0201040a39053405331932192e01270c20061f021d021b3715]⟩,⟨2,0x220a5cb36a950363f44a,0x1110010000112,[.raw 2 0x15f7fd7 23 0x130020c040539053405330532052e041d021904180511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8015.length) := [(0x48163270250dd5190614,1,39),(0x354795142b288bf79630,12,38),(0x1687072e2d0ca75b503e8,13,13),(0x17eaab33d02b02dcc1dc,13,17),(0xeec036878c72faadd236,13,43),(0x6d08f96530ae1726515f4,13,51),(0x16a857f94dcec6d4b30c,15,15),(0x922435898edc90c09826,15,43),(0x180f99f7860c80332d4c,15,46),(0x27ef23622ca88712a37e,16,48),(0xc1f84046ebbd329d3114,17,29),(0x46043dfb6cdf3695dd2c,17,43),(0x194881b7b10cd0ac9972,17,54),(0x1804d744d2b9626bc9d00,18,24),(0x106454e5fa567289c16,18,51),(0x33a16a5243171eee37c,19,24),(0x28e719ef5ff236e178d7e,19,51),(0xcc7be926bb30efce804,20,20),(0x296d06204f4f23bdad34,20,21),(0x4774988b25857be4f9c,20,24),(0x58b14c1c64afcecd28,20,27),(0x8fa3867c0ea7eed8ed40,20,31),(0xb70d89fa0cd60ccc5974,20,57),(0x568ab7bd2f9deb495de0,21,52),(0x1f1a56de1f30a9d36028,21,57),(0x8a341ae9ced5915ffa70,22,24),(0x54de471428cda2f2d1e6,22,52),(0x8f3d5abb4499e0b8d23c,23,29),(0x24f846c2b1f7b930cc4c,24,33),(0x1af0991aebc473fa42a,24,41),(0x25e370d0f372f46d5570,24,42),(0x3b9339f84af8aadc17a4,25,25),(0x1debce75d8d38dee7fcd0,25,29),(0x7e175ce5af098d86ffa,25,39),(0x110d3a41b405c86e83ad8,26,26),(0xb60adede8ddca882bf2c,26,49),(0xff9b885d7fe6434136a8,26,51),(0xc7d480f18395152c684c,27,29),(0x86b0323852ebfb6aa370,28,32),(0x18d306e82d9f819026f4c,29,29),(0x1f959589bbff19c8bc0e,29,39),(0x6a66405c8b60eb5e9f08,30,50),(0x511dbea4da541ab20596,31,48),(0x16285d29d2073f78403c,32,32),(0x1c7c345227874162e04a,32,39),(0x5a1a9e15164697a11ad2a,33,46),(0x36762c80d90b18b79fe62,33,51),(0x6b953178e00cb063a02c,33,55),(0x3a14ff01df4422a7a4f0,35,39),(0x16dc3b2136433a56196,35,40),(0x1354ad1965a4626f0b72,35,41),(0x18a5f79c7cc12e9d391,38,43),(0x1c8c61e0793d8162596c,38,51),(0x138b077547ad4d53b85a,38,52),(0x24e7ae22aa34efd6ee7,38,54),(0x60f9ed0661c2b3f361ed,38,57),(0x2ce0895729a41523b1c,39,39),(0x306d1feb26abb12efe97,39,48),(0x26c54812b5237310a54e,39,51),(0x18eea416bddb0c8d4bec,39,54),(0xb120c3ee463ad3d45d4,39,56),(0x38931b3e50b0a61dbfb,40,48),(0x450d72a961c78d137183,40,51),(0x26ab01f043eca058b5d5,40,52),(0x10279807894887c9e2c8,40,56),(0x296b729674b391658a40,41,46),(0x662addf9ae516bda0b28,41,50),(0x5c829246bc55c339c97e,41,57),(0x197027cd8e5f76ee3b11,42,48),(0x605e5186cafc04ae1de0,42,51)]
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
theorem conclusion : AffineWireTree.Solves t8015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8015

namespace W113Vega13.C00.N8016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x477aeb557f63293ea27a4,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013902]⟩,⟨2,0x386949f8ed75516f15a920,0x1001210101100,[.raw 2 0x1f7775f 8 0x135020139022404]⟩,⟨2,0x2a52a5c54b8807e46626bc,0x110201010011,[.raw 2 0x35fddf5 8 0x139022404013502]⟩,⟨2,0x49d3db307f1944b89660b8,0x112001010011,[.raw 2 0x35fddf5 6 0x13902013502]⟩,⟨2,0x18584515d66054595bed16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1614c65e2dbabcd090c760,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x30e17108f8bc9dd0bf446,0x110101000112,[.raw 2 0x35ddfd7 10 0x137020604012d020304]⟩,⟨2,0x21374d62c1523476ac970e,0x110101001112,[.raw 2 0x35ddf57 19 0x53705360a33041f021d02140212140f012d02]⟩,⟨2,0x1cc2693928d59805b9e480,0x110101201110,[.raw 2 0x35ddf57 27 0x19362d33322e01270820121e0a1d0a190814081332017317012d02]⟩,⟨2,0x54b71799a6bca116f6216,0x1001010101102,[.raw 2 0x1f7775f 12 0x13501310130060139022404]⟩,⟨2,0x1219ef9feb8050d0c5b7e4,0x100100121100,[.raw 2 0x37df75f 6 0x12b02013802]⟩,⟨2,0x164a27a38fcf927e5bde66,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053705360a33041f021d02140212140f]⟩,⟨2,0x825a3736cfed863aec068,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xa60f6201b41b3d6e47ec0,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x186159dba5ffa44f8c8da2,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x1486f85d75a1ff6b92e71c,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0219362d33322e01270820121e0a1d0a190814081332017317]⟩,⟨2,0x180d28c3f9b59bdcae950a,0x110010000211,[.raw 2 0x35f7ff5 23 0x130022d361933053214310127121d1c18081508115a13]⟩,⟨2,0x6747203665983c762a99e,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053705360a31021d041702140212140f]⟩,⟨2,0x1a9ca3ca9f69691534236,0x1011011200011,[.raw 2 0x1d75ff5 31 0x19387d3401af321930192e192c0429012732240a1928153c14029319012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8016.length) := [(0x330d587ee520168301dec8,12,13),(0x7562869f623c66e3901d98,12,15),(0x86562f8904819d352728b8,12,17),(0x760d92c4e0618411c1978,12,26),(0x39bdd9c7e8b095dbd53538,13,18),(0x5de04f3d029e292dfcd87c,13,51),(0x23f2f510cdf6009fc91a32,13,55),(0x1474917dfa3037d5604abc,14,24),(0xceadb4f65aa513a610c20,15,49),(0x1a3ba6b56329658af95564,15,55),(0xec48d1152fc2f9db45914,16,43),(0xe5196475c7c8c77b1c0cee,16,51),(0x8237b4798fcf26645f0f38,17,43),(0x5c207642e8d4b20c7e4814,17,51),(0x3582aa83cb8b9730ed6c1e,17,54),(0xfa4429103482c4bdc8fc6,18,54),(0x10fbe8689b2f7c2d71ebb2,19,51),(0xe4733dc68777813ba33a50,20,36),(0xa8761823ee4014ae75c50,20,39),(0x933aa60e1567538130d44,20,46),(0x2ea3196d1535eb0c159452,20,48),(0xe86495a95c3be090db7384,20,50),(0x7bc91f115f8d8bc510bec8,20,52),(0x62427cedd44fdcfe4b1b1c,20,53),(0xa4e1274bf2b83007dfb98,21,25),(0x49b9e60ec0aa022e809858,21,36),(0x693b52af96ab9bd78e7aea,21,52),(0x8b9daccc75f3c31837d90c,22,48),(0x41a3ffdb8cb3fc8d7a1e86,22,52),(0x3164858d615f067970ce0,24,39),(0x4950354c169fa59aaa754,24,40),(0x10d99b07a7909f021b90e,24,42),(0x132aceaa87edf901b0026fc,24,53),(0x2539c85cfec38ab1a0c44,25,25),(0x2da4820f995e2dc70b180,25,39),(0xa9c6979436b6e523ea8e8,25,48),(0x108f83c2fc96524927e7b8,26,43),(0x962b49a9bdd6b042b94ec,26,47),(0x313043dd2166dd86abcad4,26,48),(0x7e24685fd8e30053ef6080,26,50),(0x1f84804687edecb3cd7a64,28,36),(0x34187a96d454bc679cbeb8,28,54),(0x35f5f7c428e68b1c551b28,29,32),(0xa8442c8be0a34980434b2,29,39),(0x236fbc6ebbbc07949ec46,29,42),(0x779157414bd32f628f51fe,29,44),(0x8a9d70f9fedba3c6c1d068,29,50),(0x58afd54ac315957dbf8916,29,52),(0x1540803c9224c6b4ba7e00,30,50),(0x4a9a4c5da4a1b4fcf2d60,30,54),(0x5337fb195a6086b5ff1a40,32,36),(0x6032ad2dbd519a7d4ab20a,32,46),(0x3c7ee0d390c967cecba110,32,50),(0x5a39f0db972c5970173296,32,54),(0x6fe833de1e67a2e53846e,33,46),(0x21556f3cb6a4e5e115e358,33,47),(0xd80457049b1ebb59c53abc,33,52),(0x13915ff5f6d499af1bf5512,33,55),(0x11d9559f26a8f206233753,38,52),(0x8c279d14fd7662b7bc9fa,38,55),(0xf28ab8718bb8d111e960,39,39),(0x1cc8a283e020290d1f907c,39,48),(0x15fee5479100b1eb85f497,39,54),(0xa95896e141836f12bdae5,39,56),(0xbd0211f5f111cc725312a,39,57),(0xeac7de47dbbf415ca807c,40,52),(0x4e92675704a4346d34bd6,41,46),(0x8421e54ecceea8b9508fa,41,48),(0xf36ff2ce0aa976d8a89f3,41,50),(0x3945a459f64a8cb685a6a,41,55),(0x9ab550a5e175852e4127,42,48),(0x1ca32ed23069698318857,42,56),(0x7620395fc2fecd8cc44a8c,53,56)]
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
theorem conclusion : AffineWireTree.Solves t8016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8016

namespace W113Vega13.C00.N8018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5045f4f9fe883cda16ccea,0x110201010011,[.raw 2 0x35fddf5 10 0x1390224020a06013502]⟩,⟨2,0x4efa70b10d83cc447f906,0x102001010011,[.raw 2 0x37fddf5 8 0x139020135020a04]⟩,⟨2,0x3a6b0796e3d89a68a9904a,0x112001010011,[.raw 2 0x35fddf5 8 0x139020a04013502]⟩,⟨2,0x5673b08aa92c7a30aec2e0,0x201001010011,[.raw 2 0x3f7ddf5 36 0x1390201fa3801e1356434643001e12f062809260a1f321632150196106e0f0a0e06eb1b]⟩,⟨2,0x592f43b76aa1fba3ea5e82,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b8a8e241e73d8d910b498,0x101001010012,[.raw 2 0x377ddf7 23 0x1390205370a340532052f052e0a240618021602150a13]⟩,⟨2,0xdbb82c557a70cd24e45a,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b027d3401af321930192c0429012732240a1928153c14320a029317]⟩,⟨2,0x145c829076afec212e9e1c,0x1200110101100,[.raw 2 0x1fd775f 21 0xa380534052f021904180210020e0a0f0139020a04]⟩,⟨2,0x2455bedf98ec4a73a48fc,0x100201010011,[.raw 2 0x37fddf5 10 0x1390224040135020a04]⟩,⟨2,0x325f5b0bf136495cf1e33c,0x1002110101100,[.raw 2 0x1fd775f 8 0x135020139020a04]⟩,⟨2,0x1640590ae826ea5cbade1a,0x1001210101100,[.raw 2 0x1f7775f 10 0x1350201390224020a06]⟩,⟨2,0x30133ed94f20ccbe39343c,0x110101001112,[.raw 2 0x35ddf57 19 0x53705360a33041f021d02140212140f012d02]⟩,⟨2,0x2f19fba6fe5df0e223ecde,0x110101000112,[.raw 2 0x35ddfd7 10 0x137020604012d020304]⟩,⟨2,0x49ba1e492f113317ce8ba,0x100100201100,[.raw 2 0x37dff5f 27 0x1380201280a210a200a1d2a190a160a150a140a0f0a0d3c0a6917]⟩,⟨2,0x1ab46761bde3045609433e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x19e73d5130cf58af233808,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x557134aa059ea3e4f9ac46,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d02193819364633192e01271220121e141d1419121408130a10018c19]⟩,⟨2,0x1a3098b0e97de5011f390c,0x1001010100102,[.raw 2 0x1f777df 16 0x135013201300601390224020a020308]⟩,⟨2,0xdacd48bc773211e7773da,0x210011001011,[.raw 2 0x3df5f75 21 0x134020a38053605320530021d02180214040d0511]⟩,⟨2,0xba3f7508a53c0faca5716,0x1110010000112,[.raw 2 0x15f7fd7 23 0x130020c04053805360a340a320530041d041802140511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8018.length) := [(0xcfb5028492f9fcb5adb88,4,40),(0x3663ab9e4c8eba16ae6c46,10,40),(0x836210e73a9ffb73c59780,13,14),(0x759c0fa0c0849763fbffc,13,18),(0xea389896c8ba36ecee11c,13,40),(0x173be4a5c17009daba54b2,13,51),(0x10db804736aafb474308dc,13,52),(0x1284a9b3c99fb9b5388f70,15,16),(0xd0cb4e36c22d844632d1c,15,26),(0x277042f21dfe53e99dbc3e,15,47),(0x2a1594ae0cf403b233ff5c,15,51),(0x8b2a60c5dc9b5161c40318,15,54),(0x25eb60c836949789416524,15,56),(0xcfd0e9fe4fc8cefbe6ea8,16,16),(0xac6a4c354de03ac8ee36b6,16,48),(0x542b720466678a3e01a090,16,51),(0x7b539ac942326e2cfdfba,18,54),(0x14ce0237f2878185d38c34,20,21),(0x112548fbc1c09bff9ecd78,20,30),(0x998d2717094f47d2b2a98,20,31),(0x49d43240025f7aeb8a7fc,20,38),(0x71534674a155577310cb0,20,39),(0xd2bb1aba95a51fa25f05a,20,42),(0x1a69096786e063c809cfe0,21,24),(0x44d4de7febd16586e74da4,21,29),(0x2e164c71857dcad488406,22,48),(0x31221848ee917db637a6c8,22,52),(0x5008a6e29456a9f8cf1c2c,23,24),(0x311459258fbba5fd1354,24,38),(0xf79b18cbd4f87c42f3478,24,40),(0xc0b658694aeb32964b950,24,42),(0x45e127b5adcfcd7674bd8,25,25),(0x5ab62a7d68b5404b5c5514,26,45),(0x23b39053427c1a5d7a82bc,26,47),(0x1751ab7375d21b5d193398,26,49),(0xd681edf9d3783ca0db48ae,26,51),(0x7cd4898fa04de5253f5f3a,26,54),(0x729835e33464c72dff5a12,26,56),(0x6ead9f98f9abdd7a364424,29,29),(0xffc5d79f2f8eeb90edfce,29,39),(0x7990123a20e1ec2447a80,29,40),(0xa06f4b51aae0d9bd6023e,29,42),(0xc60af055972d504e71140,29,50),(0x184e229e769bc605c571a,30,54),(0x2a85e1ac26c49ef3c41894,31,33),(0x3e2fcf3838863b15e1baa2,31,52),(0x167d6c91ccdb165e309810,32,32),(0x3d3d98e682763da6ac61a2,32,56),(0x13f09c43c69a08f8527eac0,33,47),(0x40bac93774350a230607e8,33,51),(0x1f15a794d7eedb9670192c,33,52),(0x11dfc2d07472b7862c5a98a,33,56),(0x17d1bcf018783e5f79006c,36,38),(0x4c472ad70aa362397e363,38,54),(0x3f4ec3793cebe3fee7010,38,55),(0x2116e84c1062a5712426c4,38,56),(0x394b37f6a32ba4c415442,38,57),(0xb3000e8e13a0b8d3a2db,39,39),(0xea03e002837978fd121f8,39,48),(0x143f78ec84650c8ed004e3,39,52),(0x315b632e19072780054b4c,39,54),(0x154b2c3669062375992661,40,48),(0x18f46ee4521c57c1a69d97,40,52),(0x242f7cee751b70584e0a76,40,54),(0x76a6bf32d00278701ef3a,41,48),(0x3fec1fe8fc4ea253e35e34,41,50),(0x2344bf6de5aaf5df134fb1,41,52),(0x325f6e972767ed7ee1a24d,41,56),(0x39d94819d19c21bfa3f4a3,42,48),(0x130b44f3819a8a9caaad59,42,52),(0x44383098fa127cd44a0c83,42,54),(0x64ed4f89b8359c697cf1e,42,57)]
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
theorem conclusion : AffineWireTree.Solves t8018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8018

namespace W113Vega13.C00.N8019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2dd1a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2d6f0,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1390214380a330f2c0f2b28230e1d041a0e1902130411020d3217]⟩,⟨2,40627,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040137020604]⟩,⟨2,13534,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x47b7c,0x110101001112,[.raw 2 0x35ddf57 19 0x53705360a33041f021d02140212140f012d02]⟩,⟨2,0x1f5bf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,68710,0x1211011010011,[.raw 2 0x1d75df5 22 0x12a01290128012701261421141a460d01af11013802]⟩,⟨2,1598,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,73915,0x1011011210011,[.raw 2 0x1d75df5 28 0x1e3901280a211620161d361916160a150a140a0f160d018717013802]⟩,⟨2,5643,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d0201040a390a380534053319320f2e01270c20061f021d021b3717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8019.length) := [(10959,0,0),(22248,0,1),(21870,0,2),(22221,0,3),(22153,0,4),(21662,0,5),(21491,0,6),(21890,0,7),(21808,0,8),(21890,0,9),(21190,0,10),(22551,0,11),(22698,0,12),(10852,1,1),(21522,1,2),(22303,1,3),(22487,1,4),(22326,1,5),(21305,1,6),(21611,1,7),(21587,1,8),(21650,1,9),(22506,1,10),(21831,1,11),(21805,1,12),(0x1c603f,1,13),(0x13d5f4,1,25),(0x64bfc,1,48),(0x376e9d,1,50),(0xf9167,1,51),(0xd5845,1,54),(0x2beb75,1,56),(10989,2,2),(21737,2,3),(21760,2,4),(22263,2,5),(22201,2,6),(22006,2,7),(22022,2,8),(21953,2,9),(22592,2,10),(21251,2,11),(21245,2,12),(11047,3,3),(22386,3,4),(21522,3,5),(21514,3,6),(21652,3,7),(21699,3,8),(21787,3,9),(21293,3,10),(22624,3,11),(22507,3,12),(0xdf7f9,3,13),(0xa1353,3,24),(51640,3,38),(0x114cd3,3,50),(0x14adf3,3,54),(11318,4,4),(21410,4,5),(21056,4,6),(21620,4,7),(21600,4,8),(21734,4,9),(20723,4,10),(23064,4,11),(23156,4,12),(0x24257a,4,50),(10644,5,5),(22521,5,6),(22195,5,7),(22246,5,8),(22245,5,9),(21100,5,10),(22281,5,11),(22208,5,12),(11372,6,6),(22305,6,7),(22312,6,8),(22110,6,9),(23075,6,10),(20758,6,11),(20757,6,12),(11034,7,7),(22025,7,8),(21976,7,9),(22518,7,10),(21265,7,11),(21278,7,12),(11026,8,8),(21951,8,9),(22621,8,10),(21274,8,11),(21236,8,12),(10961,9,9),(22541,9,10),(21372,9,11),(21392,9,12),(0x6a31c,9,24),(10383,10,10),(22347,10,11),(22322,10,12),(0x3c7b73,10,52),(11161,11,11),(22207,11,12),(11059,12,12),(0x5236d,12,13),(0x1c42e0,12,48),(0x2419a3,12,51),(0x278d4,13,24),(8235,13,49),(0x3c629,13,51),(0x5a744,16,24),(0x43467,16,51),(49040,17,56),(0x2c1c4,18,51),(0x3d3d4,20,20),(0x6db3a,20,24),(0x69f20,20,29),(76846,20,32),(0x148421,20,48),(0x5b4e4,20,51),(0x564d7,20,52),(0x10bfa6,20,54),(0x69021,20,56),(84962,20,57),(0x2a2ff,24,29),(60546,24,31),(13992,24,39),(34812,24,40),(0x1a509,24,46),(0x199b8d,24,51),(0x5bf9f,24,52),(73912,24,55),(30402,25,32),(0x86f74,26,56),(22641,27,29),(0x222f1,27,56),(56169,28,29),(0x1987d,29,29),(0x5cf01,29,31),(0x1f87e,29,32),(0x18b18,29,33),(10698,29,38),(7558,29,39),(0x65e73,29,51),(0x4c2ab,29,53),(0x1d592,29,56),(0xb91d3,31,51),(0xd4c1b,32,36),(13272,32,50),(85517,32,52),(0x24c08,32,55),(0x65a2b,32,56),(61100,33,56),(1137,38,52),(19679,38,55),(49863,39,51),(0x11c6a8,43,56),(0x111a90,46,52),(0x1baa43,46,54),(0x9e502,48,52),(0x1c911,48,55),(0x97cf1,49,54),(0x7797a,51,51),(0xeae64,51,52),(0x1aa4eb,51,55),(0xafffc,52,52),(0x2adb8,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(491,![20,12,-18,22,39,-7,-40,-20,-20,-14,-19,34,32]),(15715,![1,-2,-1,1,2,3,-2,-1,-1,-1,4,-2,-2]),(803,![12,-20,-13,10,18,26,-17,-10,-12,-12,40,-22,-22])]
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
theorem conclusion : AffineWireTree.Solves t8019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8019

namespace W113Vega13.C00.N8021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xe6c0bdd,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d023735018733012a6e2414210a1f161d0a140a1201b913]⟩,⟨2,0x174cee1,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0219367d340196320429012732240a1932153214320a029315]⟩,⟨2,0x54f1fff,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b020a37143605350f340532142f01270419021702160214080e040d3c1b]⟩,⟨2,0xd26c986,0x110101001112,[.raw 2 0x35ddf57 25 0x3735018733012a6e2414210a1f161d0a140a1201b913012d02]⟩,⟨2,0x4c76adf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x832abce,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x137021936193519347d3001962e192d0428012632240a20321e321802ac19]⟩,⟨2,0x6a2ca89,0x1211011000011,[.raw 2 0x1d75ff5 31 0xa37143605350f340532142f01270419021702160214080e040d3c1b012b02]⟩,⟨2,0x5a72487,0x210110101100,[.raw 2 0x3dd775f 31 0x1936193519347d3001962e192d0428012632240a20321e321802ac19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8021.length) := [(0x1e02e,0,0),(0x3bff6,0,1),(0x3c1ce,0,2),(0x3c195,0,3),(0x3bee6,0,4),(0x3c037,0,5),(0x3bd61,0,6),(0x3c2c7,0,7),(0x3c2f7,0,8),(0x3c020,0,9),(0x3c311,0,10),(0x3c0a1,0,11),(0x3c055,0,12),(0x1e0d2,1,1),(0x3c0bf,1,2),(0x3c137,1,3),(0x3c17c,1,4),(0x3c35f,1,5),(0x3c0c4,1,6),(0x3bf6e,1,7),(0x3be05,1,8),(0x3bf43,1,9),(0x3c021,1,10),(0x3c15f,1,11),(0x3c1d5,1,12),(0xa0eb6f6,1,46),(0x7eead144,1,47),(0x108cce0d,1,48),(0x4265a2ec,1,50),(0xdb9a8e0,1,54),(0x1e235,2,2),(0x3bf91,2,3),(0x3bd33,2,4),(0x3c186,2,5),(0x3bf33,2,6),(0x3c604,2,7),(0x3bc93,2,8),(0x3bc6e,2,9),(0x3beee,2,10),(0x3c131,2,11),(0x3bf36,2,12),(0x1e0e4,3,3),(0x3c365,3,4),(0x3c111,3,5),(0x3beb2,3,6),(0x3be45,3,7),(0x3bf50,3,8),(0x3c091,3,9),(0xf8ea7c04,3,10),(0x3c18a,3,11),(0x3c239,3,12),(0x10fbc943,3,48),(0x1e25d,4,4),(0x3c1ea,4,5),(0x3bf99,4,6),(0x3b924,4,7),(0x3c662,4,8),(0x3c29d,4,9),(0x3c4c9,4,10),(0x3c027,4,11),(0x3c461,4,12),(0x30f874b0,4,46),(0x42d2ab8d,4,50),(0x17fd06cb,4,54),(0x1e103,5,5),(0x3c2c6,5,6),(0x3bdde,5,7),(0x3bcc3,5,8),(0x3bf90,5,9),(0x3bd62,5,10),(0x3c1b4,5,11),(0x3c58c,5,12),(0x1e4fc,6,6),(0x3bea6,6,7),(0x3c60a,6,8),(0x3c4df,6,9),(0x3bf1f,6,10),(0x3be1e,6,11),(0x3bdee,6,12),(0x35268189,6,20),(0xc3592e3,6,29),(0x26d7fb21,6,52),(0x1e59c,7,7),(0x3c031,7,8),(0x3bd26,7,9),(0x3bfcb,7,10),(0x3c086,7,11),(0x3bc2c,7,12),(0x1e01f,8,8),(0x3c9ab,8,9),(0x3be3c,8,10),(0x3c011,8,11),(0x3bd2b,8,12),(0x1e299,9,9),(0x3c450,9,10),(0x3be60,9,11),(0x3bdee,9,12),(0x1e0c9,10,10),(0x3c1f8,10,11),(0x3c234,10,12),(0x59e9ada9,10,36),(0x1e0e0,11,11),(0x3c18e,11,12),(0x1e11b,12,12),(0x109b6cff,12,20),(0x204ae40,13,20),(0x3220567,13,29),(0x250ad444,13,50),(0x12bb6c4c,13,54),(0x254341d,14,20),(0x467cd3a,14,29),(0xcd4ed76,16,24),(0x27e0e74,16,51),(0x4a143d8,18,24),(0x3aee919,19,24),(0x12942706,20,24),(0x93ec6e8,20,25),(0x9fa3e1,20,39),(0x26403249,20,48),(0x6af97d4,20,52),(0x37d1759,24,28),(0x1ee34cde,24,29),(0x5414f7a,24,33),(0x3bf118f,24,36),(0x286c194,24,39),(0x278d03ff,24,46),(0x638cb0d,24,47),(0x9e78247,24,49),(0x83d7e275,24,51),(0x8be5f,25,39),(0x167913cb,25,46),(0xebb047,25,54),(0xf8836be,27,36),(0x692426,27,52),(0xa7451e8,29,29),(0x21b0217c,29,36),(0x2598f0d,29,39),(0xd2a39d7,29,47),(0x57ff1ab7,29,51),(0x22e4fd1,29,52),(0x2e21389d,32,36),(0x19be0010,32,46),(0x7708f3e,32,52),(0xcb1ac1b,32,54),(0xcdb6739,33,51),(0x2878bb3,36,38),(0x81a83fc2,36,46),(0x202354e4,36,48),(0xc61ebc62,36,51),(0x2b0e4277,36,54),(0x1fe69f7,39,48),(0x63b2646,39,51),(0x24e6669,39,52),(0x2c4564f,44,52),(0x32089d1b,46,51),(0x39fd260d,47,51),(0xb9a48a6,48,51),(0x27ceae54,48,52),(0x13efc8d6,48,54),(0xb848fcb6,51,51),(0x8fec44c,51,53),(0x60e2ef9b,51,54),(0x2949d8ab,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7ede4,![8,6,-11,19,27,0,-40,-27,-14,-10,20,14,28]),(0x1a625c,![5,13,10,6,-16,-40,7,2,19,11,-7,3,39]),(0x8559d,![24,-40,-31,29,18,-26,10,39,16,-26,16,-2,-7]),(0x3923c,![12,-5,-2,-3,19,-14,6,10,-40,22,-25,8,1]),(0x95e40,![6,4,36,2,-32,0,-30,40,-31,-35,3,6,4]),(0x2634e5c,![1,1,1,1,1,-3,-2,-1,0,0,0,1,4]),(0xc7608,![10,8,7,8,11,-26,-18,-8,-4,-4,4,13,40]),(0x208ce61,![2,-2,-1,0,0,-4,-1,3,2,2,2,0,-2]),(0x96c51,![19,-19,-6,-1,-2,-40,-12,27,24,23,17,-2,-22]),(97959,![9,-1,20,-10,-25,-2,-26,40,-27,-31,-23,13,-9])]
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
theorem conclusion : AffineWireTree.Solves t8021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8021

namespace W113Vega13.C00.N8022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1ff6c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x50174,0x110101001112,[.raw 2 0x35ddf57 25 0x3735018733012a6e2414210a1f161d0a140a1201b913012d02]⟩,⟨2,0x3f63a,0x10110201100,[.raw 2 0x3dd7f5f 29 0x137020f3619333232282b0127041a06190e1304100e0d0a0c1e014b19]⟩,⟨2,0x1b27c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x298aa,0x1211011000011,[.raw 2 0x1d75ff5 33 0x7d3641341e31412f05270c1d1a190c1702140212340e0e0d01b40c02c01b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8022.length) := [(2291,0,0),(2839,0,1),(3053,0,2),(4251,0,3),(4190,0,4),(3402,0,5),(2295,0,6),(3042,0,7),(2638,0,8),(3280,0,9),(2129,0,10),(4551,0,11),(3229,0,12),(0x332b3,1,1),(3146,1,2),(3386,1,3),(3399,1,4),(3639,1,5),(3684,1,6),(4205,1,7),(3602,1,8),(2876,1,9),(5178,1,10),(2502,1,11),(0x384da8,1,12),(0x1a204,1,13),(0x8f1ba,1,14),(0x1ab432,1,24),(0x1e5e7,1,39),(0x283e95,1,48),(0x510ede,1,50),(1501,2,2),(3648,2,3),(3668,2,4),(3603,2,5),(3461,2,6),(3809,2,7),(3693,2,8),(2811,2,9),(5074,2,10),(2768,2,11),(3286,2,12),(1675,3,3),(3464,3,4),(3125,3,5),(3375,3,6),(3261,3,7),(2983,3,8),(4061,3,9),(1908,3,10),(3966,3,11),(3744,3,12),(0xd02be,3,24),(62840,3,32),(74640,3,38),(0x2f51a,3,47),(0x10ce10,3,48),(0x18f66,3,55),(1622,4,4),(4009,4,5),(2733,4,6),(2345,4,7),(2863,4,8),(3781,4,9),(1189,4,10),(4971,4,11),(3604,4,12),(1979,5,5),(3220,5,6),(3120,5,7),(3254,5,8),(2798,5,9),(3305,5,10),(3587,5,11),(3491,5,12),(2061,6,6),(4068,6,7),(4408,6,8),(3450,6,9),(5168,6,10),(2674,6,11),(3475,6,12),(0x7374f,6,29),(0x25c294,6,54),(2015,7,7),(3686,7,8),(4592,7,9),(3131,7,10),(3039,7,11),(3543,7,12),(2121,8,8),(3628,8,9),(4647,8,10),(2668,8,11),(3629,8,12),(1475,9,9),(5379,9,10),(2564,9,11),(3281,9,12),(1167,10,10),(3254,10,11),(4182,10,12),(1869,11,11),(3138,11,12),(1643,12,12),(0x15321a,12,24),(0x74ee8a,12,36),(0x6e289,12,43),(0x50160,12,50),(0x89497,13,36),(0xbc815,13,54),(0xecbb5,16,51),(32609,17,50),(41321,17,51),(71550,18,51),(0x50ad6,20,24),(16674,20,32),(0xdcc7b,20,36),(14416,20,38),(0x7d08f,20,48),(0x63717,20,51),(0x5a280,20,52),(0x29a8e,20,55),(0xa7fe9,24,29),(0x1199e8,24,36),(35009,24,39),(0xe999e,24,46),(0xb2101,24,51),(0x2f1cf,24,54),(0x2ea6c,25,29),(88309,25,50),(0x2f7a2,25,54),(0x5f4c5,29,29),(9312,29,31),(0x1e26ea,29,36),(39613,29,39),(0x2cc45,29,43),(2829,29,49),(0x1e52cf,29,51),(0x22bac,29,52),(0x715e3,29,53),(0x50a88,29,55),(0x83e04,31,51),(0x1035d3,32,36),(96401,32,55),(0xa771e,33,51),(47203,36,39),(0x3bbdb8,36,46),(0x15b1ef,36,50),(0x102a0f,36,51),(59272,39,50),(53814,39,51),(14464,39,53),(0x9b2b3,43,50),(0xa5281,43,51),(0x1a5f48,46,51),(0x35d6c,48,54),(0x2c78e,50,50),(0x4255d,50,52),(0x99df1,51,53),(0x1bbfe,52,54),(0x92639,54,55),(0x20384,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(152,![13,-32,-9,39,-3,-40,-1,21,10,31,6,-6,-9]),(97,![38,-21,-17,19,38,10,-33,-23,-29,-15,-40,30,-6]),(47,![22,12,-35,-15,-9,0,24,33,-40,2,-7,-12,2]),(1560,![4,-15,-7,1,19,-13,2,27,-6,-22,40,-25,-7]),(398,![7,40,7,-18,18,-7,-11,15,-15,-18,-13,0,18]),(0x34eec,![1,0,1,1,-2,-1,2,1,-2,2,0,-2,4]),(716,![40,-17,-22,-7,35,5,28,-29,-26,4,-22,-14,-2]),(253,![3,-22,-28,30,27,2,-21,7,-2,-26,40,-6,-12]),(95713,![1,-3,0,-1,-4,-3,0,2,0,4,3,-1,-1]),(953,![40,-16,-8,7,15,-19,-9,-7,-25,11,-21,4,21]),(584,![2,32,10,2,-1,-9,-29,40,-16,-5,-3,-8,-2]),(7,![13,2,-40,-36,-29,29,19,13,-36,-24,13,-1,18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8022

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8022 : AffineWireTree.Solves t8022 goal := N8022.conclusion
theorem solve8021 : AffineWireTree.Solves t8021 goal := N8021.conclusion
theorem solve8020 : AffineWireTree.Solves t8020 goal := AffineWireTree.combine t8020 l8020 goal solve8021 solve8022
theorem solve8019 : AffineWireTree.Solves t8019 goal := N8019.conclusion
theorem solve8018 : AffineWireTree.Solves t8018 goal := N8018.conclusion
theorem solve8017 : AffineWireTree.Solves t8017 goal := AffineWireTree.combine t8017 l8017 goal solve8018 solve8019
theorem solve8016 : AffineWireTree.Solves t8016 goal := N8016.conclusion
theorem solve8015 : AffineWireTree.Solves t8015 goal := N8015.conclusion
theorem solve8014 : AffineWireTree.Solves t8014 goal := AffineWireTree.combine t8014 l8014 goal solve8015 solve8016
theorem solve8013 : AffineWireTree.Solves t8013 goal := AffineWireTree.combine t8013 l8013 goal solve8014 solve8017
theorem solve8012 : AffineWireTree.Solves t8012 goal := N8012.conclusion
theorem solve8011 : AffineWireTree.Solves t8011 goal := N8011.conclusion
theorem solve8010 : AffineWireTree.Solves t8010 goal := AffineWireTree.combine t8010 l8010 goal solve8011 solve8012
theorem solve8009 : AffineWireTree.Solves t8009 goal := N8009.conclusion
theorem solve8008 : AffineWireTree.Solves t8008 goal := AffineWireTree.combine t8008 l8008 goal solve8009 solve8010
theorem solve8007 : AffineWireTree.Solves t8007 goal := AffineWireTree.combine t8007 l8007 goal solve8008 solve8013
theorem solve8006 : AffineWireTree.Solves t8006 goal := AffineWireTree.combine t8006 l8006 goal solve8007 solve8020
theorem solve8005 : AffineWireTree.Solves t8005 goal := N8005.conclusion
theorem solve8004 : AffineWireTree.Solves t8004 goal := AffineWireTree.combine t8004 l8004 goal solve8005 solve8006
theorem solve8003 : AffineWireTree.Solves t8003 goal := N8003.conclusion
theorem solve8002 : AffineWireTree.Solves t8002 goal := N8002.conclusion
theorem solve8001 : AffineWireTree.Solves t8001 goal := AffineWireTree.combine t8001 l8001 goal solve8002 solve8003
theorem solve8000 : AffineWireTree.Solves t8000 goal := N8000.conclusion
theorem solve7999 : AffineWireTree.Solves t7999 goal := AffineWireTree.combine t7999 l7999 goal solve8000 solve8001
theorem solve7998 : AffineWireTree.Solves t7998 goal := N7998.conclusion
theorem solve7997 : AffineWireTree.Solves t7997 goal := AffineWireTree.combine t7997 l7997 goal solve7998 solve7999
theorem solve7996 : AffineWireTree.Solves t7996 goal := N7996.conclusion
theorem solve7995 : AffineWireTree.Solves t7995 goal := N7995.conclusion
theorem solve7994 : AffineWireTree.Solves t7994 goal := AffineWireTree.combine t7994 l7994 goal solve7995 solve7996
theorem solve7993 : AffineWireTree.Solves t7993 goal := N7993.conclusion
theorem solve7992 : AffineWireTree.Solves t7992 goal := AffineWireTree.combine t7992 l7992 goal solve7993 solve7994
theorem solve7991 : AffineWireTree.Solves t7991 goal := N7991.conclusion
theorem solve7990 : AffineWireTree.Solves t7990 goal := N7990.conclusion
theorem solve7989 : AffineWireTree.Solves t7989 goal := AffineWireTree.combine t7989 l7989 goal solve7990 solve7991
theorem solve7988 : AffineWireTree.Solves t7988 goal := AffineWireTree.combine t7988 l7988 goal solve7989 solve7992
theorem solve7987 : AffineWireTree.Solves t7987 goal := N7987.conclusion
theorem solve7986 : AffineWireTree.Solves t7986 goal := N7986.conclusion
theorem solve7985 : AffineWireTree.Solves t7985 goal := AffineWireTree.combine t7985 l7985 goal solve7986 solve7987
theorem solve7984 : AffineWireTree.Solves t7984 goal := AffineWireTree.combine t7984 l7984 goal solve7985 solve7988
theorem solve7983 : AffineWireTree.Solves t7983 goal := AffineWireTree.combine t7983 l7983 goal solve7984 solve7997
theorem solve7982 : AffineWireTree.Solves t7982 goal := N7982.conclusion
theorem solve7981 : AffineWireTree.Solves t7981 goal := N7981.conclusion
theorem solve7980 : AffineWireTree.Solves t7980 goal := AffineWireTree.combine t7980 l7980 goal solve7981 solve7982
theorem solve7979 : AffineWireTree.Solves t7979 goal := N7979.conclusion
theorem solve7978 : AffineWireTree.Solves t7978 goal := N7978.conclusion
theorem solve7977 : AffineWireTree.Solves t7977 goal := N7977.conclusion
theorem solve7976 : AffineWireTree.Solves t7976 goal := AffineWireTree.combine t7976 l7976 goal solve7977 solve7978
theorem solve7975 : AffineWireTree.Solves t7975 goal := AffineWireTree.combine t7975 l7975 goal solve7976 solve7979
theorem solve7974 : AffineWireTree.Solves t7974 goal := N7974.conclusion
theorem solve7973 : AffineWireTree.Solves t7973 goal := N7973.conclusion
theorem solve7972 : AffineWireTree.Solves t7972 goal := AffineWireTree.combine t7972 l7972 goal solve7973 solve7974
theorem solve7971 : AffineWireTree.Solves t7971 goal := AffineWireTree.combine t7971 l7971 goal solve7972 solve7975
theorem solve7970 : AffineWireTree.Solves t7970 goal := AffineWireTree.combine t7970 l7970 goal solve7971 solve7980
theorem solve7969 : AffineWireTree.Solves t7969 goal := AffineWireTree.combine t7969 l7969 goal solve7970 solve7983
theorem solve7968 : AffineWireTree.Solves t7968 goal := N7968.conclusion
theorem solve7967 : AffineWireTree.Solves t7967 goal := N7967.conclusion
theorem solve7966 : AffineWireTree.Solves t7966 goal := N7966.conclusion
theorem solve7965 : AffineWireTree.Solves t7965 goal := AffineWireTree.combine t7965 l7965 goal solve7966 solve7967
theorem solve7964 : AffineWireTree.Solves t7964 goal := AffineWireTree.combine t7964 l7964 goal solve7965 solve7968
theorem solve7963 : AffineWireTree.Solves t7963 goal := AffineWireTree.combine t7963 l7963 goal solve7964 solve7969
theorem solve7962 : AffineWireTree.Solves t7962 goal := AffineWireTree.combine t7962 l7962 goal solve7963 solve8004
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v7442 : Valid t7442 x := by
      refine push_valid 38 t7441 ⟨l7441, false⟩ x v7441 ?_
      change 0 ≤ evalLinear l7441 x
      rw [e7441]
      exact hpos 7505 (by decide)
    have e7442 : evalLinear l7442 x = signedMass w 3207 := eval_mask w 3207 l7442 (by decide +kernel)
    have v7443 : Valid t7443 x := by
      refine push_valid 38 t7442 ⟨l7442, false⟩ x v7442 ?_
      change 0 ≤ evalLinear l7442 x
      rw [e7442]
      exact hpos 3207 (by decide)
    have e7443 : evalLinear l7443 x = signedMass w 3462 := eval_mask w 3462 l7443 (by decide +kernel)
    have v7773 : Valid t7773 x := by
      refine push_valid 38 t7443 ⟨negLinear l7443, true⟩ x v7443 ?_
      change 0 < evalLinear (negLinear l7443) x
      rw [evalLinear_neg, e7443]
      exact neg_pos.mpr (hneg 3462 (by decide))
    have e7773 : evalLinear l7773 x = signedMass w 3470 := eval_mask w 3470 l7773 (by decide +kernel)
    have v7961 : Valid t7961 x := by
      refine push_valid 38 t7773 ⟨negLinear l7773, true⟩ x v7773 ?_
      change 0 < evalLinear (negLinear l7773) x
      rw [evalLinear_neg, e7773]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e7961 : evalLinear l7961 x = signedMass w 3151 := eval_mask w 3151 l7961 (by decide +kernel)
    have v7962 : Valid t7962 x := by
      refine push_valid 38 t7961 ⟨l7961, false⟩ x v7961 ?_
      change 0 ≤ evalLinear l7961 x
      rw [e7961]
      exact hpos 3151 (by decide)
    exact solve7962 x (fun j => hw.nonneg _) (weights_mass w hw) v7962
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
