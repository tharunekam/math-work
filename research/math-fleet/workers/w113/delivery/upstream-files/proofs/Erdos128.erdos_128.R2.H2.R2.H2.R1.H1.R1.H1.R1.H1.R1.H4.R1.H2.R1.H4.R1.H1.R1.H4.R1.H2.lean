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
def t8023 := AffineClosure.negative t7961 l7961
def l8023 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8024 := AffineClosure.positive t8023 l8023
def l8024 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t8025 := AffineClosure.positive t8024 l8024
def l8025 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t8026 := AffineClosure.positive t8025 l8025
def l8026 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t8027 := AffineClosure.positive t8026 l8026
def l8027 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t8028 := AffineClosure.positive t8027 l8027
def l8028 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8029 := AffineClosure.positive t8028 l8028
def l8029 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,1,-1,-1,1,1]
def t8030 := AffineClosure.positive t8029 l8029
def t8031 := AffineClosure.negative t8029 l8029
def l8031 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t8032 := AffineClosure.positive t8031 l8031
def t8033 := AffineClosure.negative t8031 l8031
def l8033 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8034 := AffineClosure.positive t8033 l8033
def t8035 := AffineClosure.negative t8033 l8033
def t8036 := AffineClosure.negative t8028 l8028
def l8036 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8037 := AffineClosure.positive t8036 l8036
def l8037 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8038 := AffineClosure.positive t8037 l8037
def t8039 := AffineClosure.negative t8037 l8037
def t8040 := AffineClosure.negative t8036 l8036
def t8041 := AffineClosure.negative t8027 l8027
def l8041 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8042 := AffineClosure.positive t8041 l8041
def l8042 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8043 := AffineClosure.positive t8042 l8042
def l8043 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t8044 := AffineClosure.positive t8043 l8043
def t8045 := AffineClosure.negative t8043 l8043
def t8046 := AffineClosure.negative t8042 l8042
def t8047 := AffineClosure.negative t8041 l8041
def l8047 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8048 := AffineClosure.positive t8047 l8047
def t8049 := AffineClosure.negative t8047 l8047
def t8050 := AffineClosure.negative t8026 l8026
def l8050 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t8051 := AffineClosure.positive t8050 l8050
def l8051 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8052 := AffineClosure.positive t8051 l8051
def l8052 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8053 := AffineClosure.positive t8052 l8052
def l8053 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t8054 := AffineClosure.positive t8053 l8053
def l8054 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8055 := AffineClosure.positive t8054 l8054
def t8056 := AffineClosure.negative t8054 l8054
def l8056 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8057 := AffineClosure.positive t8056 l8056
def t8058 := AffineClosure.negative t8056 l8056
def t8059 := AffineClosure.negative t8053 l8053
def l8059 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t8060 := AffineClosure.positive t8059 l8059
def t8061 := AffineClosure.negative t8059 l8059
def t8062 := AffineClosure.negative t8052 l8052
def t8063 := AffineClosure.negative t8051 l8051
def l8063 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t8064 := AffineClosure.positive t8063 l8063
def l8064 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8065 := AffineClosure.positive t8064 l8064
def t8066 := AffineClosure.negative t8064 l8064
def l8066 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8067 := AffineClosure.positive t8066 l8066
def t8068 := AffineClosure.negative t8066 l8066
def t8069 := AffineClosure.negative t8063 l8063
def l8069 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t8070 := AffineClosure.positive t8069 l8069
def l8070 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t8071 := AffineClosure.positive t8070 l8070
def l8071 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8072 := AffineClosure.positive t8071 l8071
def t8073 := AffineClosure.negative t8071 l8071
def t8074 := AffineClosure.negative t8070 l8070
def l8074 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,-1]
def t8075 := AffineClosure.positive t8074 l8074
def l8075 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8076 := AffineClosure.positive t8075 l8075
def l8076 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8077 := AffineClosure.positive t8076 l8076
def t8078 := AffineClosure.negative t8076 l8076
def t8079 := AffineClosure.negative t8075 l8075
def t8080 := AffineClosure.negative t8074 l8074
def t8081 := AffineClosure.negative t8069 l8069
def l8081 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8082 := AffineClosure.positive t8081 l8081
def t8083 := AffineClosure.negative t8081 l8081
def t8084 := AffineClosure.negative t8050 l8050
def t8085 := AffineClosure.negative t8025 l8025
def l8085 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8086 := AffineClosure.positive t8085 l8085
def t8087 := AffineClosure.negative t8085 l8085
def t8088 := AffineClosure.negative t8024 l8024
def l8088 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t8089 := AffineClosure.positive t8088 l8088
def t8090 := AffineClosure.negative t8088 l8088
def l8090 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t8091 := AffineClosure.positive t8090 l8090
def t8092 := AffineClosure.negative t8090 l8090
def l8092 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8093 := AffineClosure.positive t8092 l8092
def t8094 := AffineClosure.negative t8092 l8092
def t8095 := AffineClosure.negative t8023 l8023
def l8095 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t8096 := AffineClosure.positive t8095 l8095
def l8096 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,1,1,-1,-1]
def t8097 := AffineClosure.positive t8096 l8096
def l8097 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8098 := AffineClosure.positive t8097 l8097
def l8098 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8099 := AffineClosure.positive t8098 l8098
def l8099 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8100 := AffineClosure.positive t8099 l8099
def t8101 := AffineClosure.negative t8099 l8099
def t8102 := AffineClosure.negative t8098 l8098
def t8103 := AffineClosure.negative t8097 l8097
def t8104 := AffineClosure.negative t8096 l8096
def t8105 := AffineClosure.negative t8095 l8095
def l8105 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t8106 := AffineClosure.positive t8105 l8105
def l8106 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8107 := AffineClosure.positive t8106 l8106
def t8108 := AffineClosure.negative t8106 l8106
def t8109 := AffineClosure.negative t8105 l8105
def l8109 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8110 := AffineClosure.positive t8109 l8109
def l8110 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8111 := AffineClosure.positive t8110 l8110
def l8111 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8112 := AffineClosure.positive t8111 l8111
def t8113 := AffineClosure.negative t8111 l8111
def l8113 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t8114 := AffineClosure.positive t8113 l8113
def t8115 := AffineClosure.negative t8113 l8113
def t8116 := AffineClosure.negative t8110 l8110
def t8117 := AffineClosure.negative t8109 l8109
end W113Vega13.C00

namespace W113Vega13.C00.N8030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x45d64,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53a23390a3619342830052d052b5a24041a16180210020f5f19012c02]⟩,⟨2,25666,0x1200100111100,[.raw 2 0x1fdf55f 23 0x4b3a193619344b324b304b2b032702260a187d13012c02]⟩,⟨2,61462,0x1201001011011,[.raw 2 0x1f7dd75 12 0x1380201330130012e020608]⟩,⟨2,0x271ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c051,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x45e69,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8030.length) := [(5588,0,0),(15757,0,1),(14576,0,2),(13267,0,3),(13386,0,4),(15935,0,5),(15127,0,6),(14995,0,7),(15423,0,8),(14032,0,9),(14291,0,10),(14195,0,11),(14003,0,12),(6717,1,1),(14235,1,2),(15142,1,3),(14257,1,4),(13246,1,5),(13916,1,6),(13920,1,7),(13718,1,8),(14681,1,9),(14520,1,10),(14428,1,11),(14648,1,12),(0x366caa,1,50),(0x4780a9,1,51),(0x184d9e,1,54),(6968,2,2),(13875,2,3),(14972,2,4),(14443,2,5),(14067,2,6),(14279,2,7),(13960,2,8),(13783,2,9),(13991,2,10),(14169,2,11),(14035,2,12),(88854,2,39),(6247,3,3),(15569,3,4),(15626,3,5),(14306,3,6),(14586,3,7),(14543,3,8),(13070,3,9),(13170,3,10),(13908,3,11),(13242,3,12),(0x2c356,3,39),(0x8a61b,3,53),(6099,4,4),(13939,4,5),(14645,4,6),(14485,4,7),(14668,4,8),(15437,4,9),(15251,4,10),(14677,4,11),(15203,4,12),(6336,5,5),(14314,5,6),(13550,5,7),(14075,5,8),(15350,5,9),(15210,5,10),(14174,5,11),(15044,5,12),(6718,6,6),(14496,6,7),(13392,6,8),(13671,6,9),(13528,6,10),(14696,6,11),(14028,6,12),(6890,7,7),(14423,7,8),(14716,7,9),(14720,7,10),(13962,7,11),(14458,7,12),(0xd3f52,7,46),(6624,8,8),(13815,8,9),(13776,8,10),(14676,8,11),(14235,8,12),(6451,9,9),(13083,9,10),(14379,9,11),(13394,9,12),(6353,10,10),(14498,10,11),(13348,10,12),(6911,11,11),(14162,11,12),(6776,12,12),(0x2ea9e,20,24),(33606,20,29),(4683,20,38),(0x99805,20,43),(0x11e7fe,20,48),(84013,20,52),(0x4d7f1,20,54),(0x28a54,20,56),(11700,22,39),(0x252b8,24,29),(0x18ef49,24,36),(6939,24,39),(0xf1746,24,46),(0x90670,24,49),(7128,24,50),(0x198aa,24,52),(0x4204e,24,58),(0x787e2,25,46),(59930,25,57),(9030,26,57),(8091,29,29),(0x35eda,29,36),(0x817f8,29,46),(0x591fb,29,49),(45262,29,50),(24331,29,51),(0x3617c,29,52),(0x1aeea,29,54),(0x8db51,29,58),(290,31,46),(0xe8a91,32,46),(0x34e7e,32,58),(0x5bf4a,33,46),(87375,33,58),(0x253062,35,50),(0xaa950,35,54),(0x18c3ec,35,57),(0x5a5e7,36,43),(0xca9c6,36,52),(785,39,39),(51678,39,48),(3558,39,49),(1634,39,52),(38389,39,56),(0x907b0,43,50),(45834,43,57),(0xa6117,43,58),(0x6cad4,45,46),(0x28973,45,57),(0x205c0b,46,48),(0x1e7f69,46,51),(0x869f2,46,52),(0x6e72d,46,57),(0x74286,48,48),(0x2ac8de,48,50),(0xaed00,48,57),(0x2c4cb9,48,58),(0xe1276,49,54),(0x4d4b7,49,56),(0x287ce1,50,51),(0xea1b4,50,54),(0x9c116,50,56),(0xd2a35,50,57),(0x38382,51,52),(0x227574,51,57),(0xb4160,52,53),(0x7e37e,52,58),(63477,53,53),(79491,54,56),(0xbe75d,54,57),(0x1733fb,54,58),(0x5e6a0,56,56),(0x655b3,56,58),(0x15e7b0,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![9,-2,27,-5,-12,-7,-1,-5,21,21,-40,1,-14]),(770,![34,-24,7,40,-21,-39,2,-14,-5,31,28,2,24]),(18022,![0,4,4,-1,-2,1,0,-3,-3,0,0,1,3]),(1089,![30,-16,-5,11,1,4,-39,16,-40,-22,-30,26,-4])]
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
theorem conclusion : AffineWireTree.Solves t8030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8030

namespace W113Vega13.C00.N8032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1aa00805750611b91bc13e36,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x1549f68713f768fbe5714ed6,0x110001020011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1b251b92958fd733ac371d7c,0x120001010011,[.raw 2 0x37fddf5 27 0x13b02053a0a3919351433052f0f2e061806160c14020e040d3217]⟩,⟨2,0x5cec49ccfba7e094a1858bc,0x111001020011,[.raw 2 0x357dff5 42 0xf3b0a3a0f3805330530052e061d0218021619130f39053705360a340f30052d052b2824021a08182815]⟩,⟨2,0x377076baf6bc9309a6d583e,0x210010000111,[.raw 2 0x3df7fd5 31 0x13002053b0f39283805342833052f0a2e0a2b02270a20041d12120211641b]⟩,⟨2,0x38afbdaab8201c3d33d8f4e,0x210010001111,[.raw 2 0x3df7f55 27 0x1300203040a3b0a380a35053419330f320a300a2b0127021d1415]⟩,⟨2,0x92397e0d0fb6f86804c84a6,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02180217021402131411]⟩,⟨2,0x7381a7c0bad27ffcc606ee0,0x110010001112,[.raw 2 0x35f7f57 27 0x1300203040a35053328321e24041d021b04180217041404132d15]⟩,⟨2,0x815413d6aaef76d97aea81a,0x110020000111,[.raw 2 0x35fffd5 26 0x13002463914371434143301270a24081e121d0a181a17018715]⟩,⟨2,0x1235b9a6656700e9edb4bd1e,0x110010000211,[.raw 2 0x35f7ff5 31 0x13002143a193814353c341932052b0127101d061a1218081404110a02641b]⟩,⟨2,0x77f215ddea6a11a413602ea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5ebe4034d59fa36cf5a1290,0x1021110101100,[.raw 2 0x1f5775f 27 0x53a0a3919351433052f0f2e061806160c14020e040d3217013b02]⟩,⟨2,0xefa41f6262a07be15b6b23e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa69fc4d8ad0a66340de3ce,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b027d3b323a01af32322f01af2c0328072702de2446195a160a15321403a919]⟩,⟨2,0x20f80e190c9ffa9af82f718,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x3b31b6c0998f01bf6645658,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0x1e41992234ba8589023f01e,0x1001210110000,[.raw 2 0x1f775ff 8 0x133020135020104]⟩,⟨2,0x797474964b5869d9847e6f8,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,0x7f75affa1887ced5fb2258a,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d020a3b053a0a3405320531372e052b02270c21061f021d0e193201411b]⟩,⟨2,0x10e6100cb248e920f39f1300,0x101001210001,[.raw 2 0x377ddfd 25 0x132012c012b06053b05390534053014240216061402101411]⟩,⟨2,0x226181a26932cd4826bf200,0x110110201110,[.raw 2 0x35d7f57 28 0x1e335530372b01283c22381e161d0a1a16141610780301e117013202]⟩,⟨2,0x1549bf56d8cc4d7956ce2ca,0x10110120100,[.raw 2 0x3dd77df 23 0xf3b0a3a0a330530052e14240221061802160f13013802]⟩,⟨2,0x1177d7b74d52021949a6772,0x1010110201110,[.raw 2 0x1dd7f57 25 0x53b053905340530142402160614021014110132012c012b06]⟩,⟨2,0xbb56b01f70ab3ce63b9ab8,0x1101100211000,[.raw 2 0x175fd7f 18 0x1380133012e06013a01310130022402010a]⟩,⟨2,0x3f0a8529b1ce7855e6457a4,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x132021e335530372b01283c22381e161d0a1a16141610780301e117]⟩,⟨2,0x4266c7a7141f7fb77df7936,0x1001210110010,[.raw 2 0x1f775f7 8 0x133020104013502]⟩,⟨2,0x11cfeb1406c8e7d5bb47ab2,0x10011200111,[.raw 2 0x3df5fd5 18 0x13a01310130022402010a01380133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8032.length) := [(0xccb18f4f8780b407cc7aab0,3,40),(0x726388c091996465325fb4,3,42),(0x2decb48f3f054fcf657aae,13,56),(0x1daad68b57e9c6645dc25bc0,13,59),(0xcb60d52aa6ecc55b249146,14,39),(0x49fb2eaa675daba2cef646d6,14,56),(0xf0b32b107928c85a3686242,15,46),(0x76ffcffc3dbfa6ba6ff1fac,15,48),(0xfff6cc560577b7c2e010bc0,15,56),(0x884175208fdec117d8b1a74,16,22),(0x1bd25c0c83571cad6adbb05e,16,46),(0x10886fb3c02d028c29fb2b18,16,55),(0x3a50a75bfe11b774be34e56c,17,43),(0x14f8d49482056537bb8e1c18,17,46),(0x1ba46a63d84eb9dd6ebe8bd2,17,56),(0x24105d2e1d35b086161dd1ca,17,59),(0x550b7c77beecf8ada125312,19,43),(0x1dd072caef4aac3245bfea26,19,46),(0x11cfcfabafba1a47db2febf4,19,56),(0xe9e5151295b572e8f9fdd62,19,59),(0x5c04f56600c37ed8062f4ca,20,39),(0x27875383581cb58c4d096c9c,21,44),(0x7d49f23f44473ea21a7008,22,40),(0x3028d432f936900a14c2ab30,22,48),(0x5ecdd5b5b8a62721ceab440,22,55),(0x3b0908f739dc8c85b5ce0d16,23,51),(0xa55b2446a652b2ab647dbc8,23,58),(0x30c1a6cc30fbc9953eeb0ce,24,39),(0x688b1dbf769de8c022b272,24,40),(0x92aa575a5795ffb0515f9e,24,42),(0x2d3603b453f19e9208511bf4,24,50),(0x277a824ffaf7f473ac42574,25,25),(0xe7051137928b5a538369d00,26,46),(0x5827ae14b8da598fed49794,26,47),(0x828657dca3e2f53ed01216a,26,50),(0x2256c45a7df0ddb61d42b47e,26,59),(0x8614940a3a1a7960b3ac164,29,29),(0x1a4579621f20881415f4fc8c,29,31),(0x3d7ce550dacaef5f66da73c,29,32),(0x4e667dacd4bf7e95db20148,29,39),(0xc9871c36f8d833c3ac66ea,29,40),(0xe999ed4e1b05f6e8046a30,29,42),(0x2fd71eb5b022f8de2bfd9a2,29,53),(0xd328a99faf6443c188d2050,31,31),(0xb1e29ffbfcb240763d06634,31,53),(0x3c1bb58b8a9b093440320da2,33,46),(0x6ce9de28598fc1e3d406bd8,33,47),(0x364f289e3c5785bc3cff7a2c,33,59),(0x70b9d4d023bc109796101e2,36,38),(0x1a7dd22cebf2cb0a5136da2,38,48),(0x15c207ef1382158ef6a4804,38,53),(0x2222d4a42fdd88cd310049,39,39),(0xb4a59d46cacb0849e98b0be,39,48),(0x631a13abef07fa00ba0e405,39,50),(0xecf3a6edce97b5599ddb7bc,39,52),(0x3133e124061a33b1172261f,39,58),(0x2a6588826bc79df5cfe98c8,40,49),(0x42075a55b96b23be1956b9e,40,53),(0xd1142904e75f0aeec5e70ae,41,50),(0x94c9852aca3d6e127f0dcbc,41,59),(0x17ea5a3580aa93c15ef01b6,42,43),(0x1d0440fa3a3132040be6d3,42,46),(0x4d7e3918b27e342fc3345b5,42,48),(0x1dc9193da4cba0d62c24d32,42,51),(0x1d174177485a6698386503d,47,56)]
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
theorem conclusion : AffineWireTree.Solves t8032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8032

namespace W113Vega13.C00.N8034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x98d557dc344a0aae60fc,0x1001210101110,[.raw 2 0x1f77757 8 0x13b020104013c02]⟩,⟨2,0x73bde517c9b84b83df168,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf39053705360a340f30052d052b2824021a08182815012c02]⟩,⟨2,0x9642e31f9fb5cfff058e2,0x1001210101100,[.raw 2 0x1f7775f 8 0x13b02013c020104]⟩,⟨2,0x87e22d55a1bbc87febfc2,0x110201010001,[.raw 2 0x35fddfd 8 0x13c02013b020104]⟩,⟨2,0x4588672f725b7107b3db2,0x110201010011,[.raw 2 0x35fddf5 8 0x13c020104013b02]⟩,⟨2,0x79ad01e14defc3a10439c,0x110101010002,[.raw 2 0x35dddff 12 0x13c02013b01310130020108]⟩,⟨2,0x252b0641c3e2285238b72,0x1001010101112,[.raw 2 0x1f77757 12 0x13b01310130020108013c02]⟩,⟨2,0xd120b119b990fa048c4a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd20e7570136acee3520e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x467c468748c00bff03c10,0x1201001011011,[.raw 2 0x1f7dd75 30 0x13802193c323a4b337d304b2e322b012a01280227012664240a1901af19]⟩,⟨2,0xb6289133d6cb147cac734,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x411510547cb8115bd4f4c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0xb66349c85fc62031f700,0x1101002011011,[.raw 2 0x177fd75 8 0x13802013a022404]⟩,⟨2,0x132ac0a7e7bc8b7207b0a,0x110021010011,[.raw 2 0x35fddf5 12 0x13c01390130020108013b02]⟩,⟨2,0x288bbfa143c8ef832ed12,0x210010000111,[.raw 2 0x3df7fd5 30 0x130020a3c0a3946380534413305320a2e0a2b03271420021d1812018c19]⟩,⟨2,0x6ba7559a828e05b7d2700,0x110020000111,[.raw 2 0x35fffd5 26 0x13002463914371434143301270a24081e121d0a181a17018715]⟩,⟨2,0x3457cc8647f43b8887c92,0x110010000112,[.raw 2 0x35f7fd7 25 0x130020f3b05360535233114240221061d0617021404133215]⟩,⟨2,0x551199efab08e99acff8,0x110110201110,[.raw 2 0x35d7f57 28 0x1e335530372b01283c22381e161d0a1a16141610780301e117013202]⟩,⟨2,0x201e30e5cff6b7d2f0d2a,0x10112100100,[.raw 2 0x3dd77df 8 0x13a022404013802]⟩,⟨2,0x87101c5c55cc27bf7efc2,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0xe217759d5a168bc19e0a,0x210100101100,[.raw 2 0x3ddf75f 12 0x12e02013801330130020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8034.length) := [(0x90acacb0e178842d32f2c,1,17),(0xfac8045621bf5282093e8,1,19),(0x207c63895c817d24a59c0,3,38),(0x15ba9617582bf446fadfc,3,40),(0x11e143c0d4d731a2dd64a0,13,48),(0x2036fd8de948fa451ffba4,13,49),(0x183df49d5e6ebeb9bf6ff8,13,56),(0x209559d0a233e1622d70f4,13,59),(0x1732b3edeff7eef863c62,14,48),(0x1141a487176eb2441966c6,14,56),(0x15551137d7c75e0d763a0,15,49),(0x85e9871cfc7a3c879f0d0,16,48),(0xe7cb6ddc208ed611d5fe,17,56),(0x572af52178fc71b8e050,18,29),(0xb7e99dcfe591ec41bd7b8,18,54),(0x750b380aa801eaeaa0c70,19,43),(0x357b78f0aa95e7d5179f90,20,36),(0x1a2475af973b860a38da8,20,39),(0x1d6dc91eafea1fa9f8d2ea,20,50),(0x1fc34115fb44aa86911112,21,48),(0x10bdd5d5639a70317e3cb8,22,55),(0x10a9b673229b750c669040,22,57),(0x10a1bbed5f89487dea072c,23,57),(0x80ac097862fc3b64ec132,23,58),(0x31de8647fd36b33dd996a,24,39),(0xba05e5079ff93a4018bd0,25,25),(0x16f6728728a3b573e393e6,25,43),(0xa1c244fc40fb1873bc602,25,54),(0x2a3fcd35c5b649375b8e2a,26,46),(0x1f443e17baee85ecff2a74,26,48),(0x983c564e3ab3caaa162a6,26,50),(0x3bb4c0f2ace0c042983e4,28,46),(0x2e8a1b1fb9ce88344c51c,29,29),(0x65fe18ee8d0e0cc2a5ea8,29,36),(0x1e342701e0b08dcfa55f2,29,39),(0x15896b07972e1e30b13c06,29,50),(0xa3b160d163f6219d3c8e8,29,51),(0xd09d5a437f81fbdd88f18,29,53),(0x29f73047e9ae5781e12c6,29,60),(0x10cd25b2a8c427a0eea30,31,48),(0x3ecd5201e5cde221b0998,31,55),(0x128c657c59917db22df226,31,60),(0x37d53fbb678b75ddf6ddc8,32,36),(0x191b235d0c8fcaa284b0a8,32,46),(0x1afea01eab4deebd47d98e,32,50),(0x486a4a07de99d4243cee8c,33,36),(0xe66db21ac366316dcfbc,33,39),(0xb15591f3ddceeee383cf0,33,46),(0x801d3501bbfefed91b28a,36,38),(0x33b60aec9ded7533dc6e4,38,46),(0x2cf47fec80c90708996b,39,39),(0xa3677fc78a5ef662f46d4,39,48),(0x33aca6c6f86dedd14af15,39,52),(0x3dc5b8d37a754847fc99,39,53),(0x40a684c26cd3d428c1163,39,56),(0x55a739790cb1b33fd1e5b,39,58),(0x10bc4bbd3ff123f9ac39a,40,46),(0x175e4e2b217d85ea923b7,40,48),(0x318c595e683a410b66c74,41,50),(0x239b1259997fc0d9e20de6,43,43),(0xad17408c693d0ebc51934,43,52),(0x2755e4e6f55ee64f4dc37b,44,60),(0x3c78a610f0ce8a232bc31,49,54),(0x3058026dea29f7dd04371f,50,57),(0xe7e17f393aa48fa73a8a2,53,55),(0x3c7c03244a8bb4e46a8048,54,56),(0x4f7540663ed8dfe5a7c34c,54,59),(0x13b39b831b207de4d7f3ec,55,56),(0x2110341edc590f28f8579b,56,56),(0x59683eac88ce37dc0a6343,57,59),(0x74e25b45872a7c773c71,58,59)]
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
theorem conclusion : AffineWireTree.Solves t8034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8034

namespace W113Vega13.C00.N8035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1b420eed57646c106e0fa,0x1002010101110,[.raw 2 0x1ff7757 23 0x13c0205390a35053305320530052e061d0218020d0f13]⟩,⟨2,0x46995a056f877b131cde4,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf39053705360a340f30052d052b2824021a08182815012c02]⟩,⟨2,0xbbd84e0a877895e030c6,0x1001010201110,[.raw 2 0x1f77f57 27 0x13c027d327d30192e0429012801fa2432200a1d281c0a1901fa15]⟩,⟨2,0x1ce4930704398274158d6,0x1001010101210,[.raw 2 0x1f77777 29 0x13c020a3a05390a350f340a321e30142f0a2b0421081d021b06182819]⟩,⟨2,0x192a809fefc8f237fcc6a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12526ae19f83c7d046714,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013c0132012c0224020a0a]⟩,⟨2,0x56b0962721b58790b00,0x1201001011011,[.raw 2 0x1f7dd75 19 0x13802013a01330230012e012b01250224030f]⟩,⟨2,0x1527b931023732d212ec,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x2ecb1ddc92ef8b83f652e,0x110101010201,[.raw 2 0x35dddfd 29 0xa3a05390a350f340a321e30142f0a2b0421081d021b06182819013c02]⟩,⟨2,0x2f865aa58ee0ffddb867a,0x112101010001,[.raw 2 0x35dddfd 23 0x5390a35053305320530052e061d0218020d0f13013c02]⟩,⟨2,0x18ec50b2fad4d0ded9922,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x4f2b5e330fd548f734fe0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x21ae58b5baf15206974e,0x110010000112,[.raw 2 0x35f7fd7 25 0x130020f3b05360535233114240221061d0617021404133215]⟩,⟨2,0x282d02e2a5ac177cb4b5c,0x210010000111,[.raw 2 0x3df7fd5 30 0x1300214393c380534373305320a2f0a2e142b03271020061d1812018c19]⟩,⟨2,0x7345d571dbc4aae372c2,0x110110201110,[.raw 2 0x35d7f57 28 0x1e335530372b01283c22381e161d0a1a16141610780301e117013202]⟩,⟨2,0x24f8fdbdef00f542c93a,0x1101002011011,[.raw 2 0x177fd75 8 0x13802013a022404]⟩,⟨2,0x32f54b7eac25fb37ea0a,0x1201011010011,[.raw 2 0x1f75df5 12 0x13801330130020608012e02]⟩,⟨2,0x1a7feda6ba31bf3919e2,0x210110100100,[.raw 2 0x3dd77df 19 0x13a01330230012e012b01250224030f013802]⟩,⟨2,0x48fc2ddcccbe88713a82,0x111021000011,[.raw 2 0x357dff5 25 0x12c020f39053705360a340f30052d052b2824021a08182815]⟩,⟨2,0x2a8b5924589ca83bca60,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1205c937ed94962859de,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13c0132012c0224020a0a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8035.length) := [(0x176e0f486aa6116e79712,13,46),(0xec5a31786bdcf87d5e88,13,53),(0x81dcf45555d75aee88c4c,13,56),(0x60e68ac68c8e15fa9e4c6,14,48),(0x2f598a1801a9249628114,15,46),(0xedf50200147aa83bade,15,50),(0xf1e43a197d9adaaf7a18,16,24),(0x80831aca836c67f20a75c,17,56),(0x8ac30f8e0a989de3e89bc,18,54),(0x1eeaa2ff0c0e97cdf76c2,18,57),(0x9bacff7545de5f1e4c18,20,24),(0x37848aee08b3fcc308b04,22,47),(0x4310ef3f56b9c7b7acb40,22,48),(0x538bc0ab8b259c82fd00a,22,57),(0x9d9d613319d91ebc7e2,23,57),(0x1dd87e6646ebe842960f4,24,25),(0x72f842a1572c9a956095c,24,36),(0xa0e95a526120825801d2,24,39),(0x2f46d16936e295e14f60a,24,46),(0x15dc8c10b40c3edf6ff78,24,60),(0x3977b46db87518d32b114,25,46),(0xf1c5e7a2aabb7224cba4,25,51),(0x5009738b6bacdd990810,26,46),(0x2d22b92e7ba6a9f40bab6,26,50),(0x288329b5d66586c7cb06a,27,57),(0x1caf4c82a9648c191de4a,28,47),(0x39edd200b7e4e4642d606,28,51),(0x1b6ddb3d847870c6dde70,29,29),(0x111a33197bb56f81672e8,29,32),(0x37238c39f89bf1012711c,29,36),(0x1c7b196e97dcf59660a0,29,38),(0xcb0b596fb6ae9ad7305c,29,39),(0x4087db12ec2f9e725806,29,40),(0x5e7f83a9a72fdf1f63520,29,43),(0x338dfd5ad21d3f03bbd0a,29,47),(0x5588ddb17f138fb80e216,29,51),(0x2fe5eb67347b00ca6bb24,30,47),(0x9ecf864ee4adcd9aeb6c,30,51),(0x15dacddc73e8f55a797204,33,36),(0xef0c94af0c5a0346e5df4,33,47),(0x66d3e67ed26c6176b3db0,36,38),(0x10633b5a8c24c1dc3d60,36,41),(0x1b6024af2fd878a9a613e,38,46),(0xe749e96367875a800783,38,49),(0x193facc367433c63f0e75,38,50),(0x522116978d2f191d32be,38,56),(0x59c3c2698336c973ce7d,38,60),(0x13f809f48b382d83502e8,39,48),(0x157fe5f1cb30c1824f347,39,55),(0xf4fc262c7376ef3570f0,39,56),(0x22bd51d595f24b373bfd0,39,58),(0x37679d2cf044752ded31,40,46),(0x28f56bf19e03d9acb59e3,40,48),(0xd633f474aa8281715756,40,49),(0x1396987f3bd0ff64b504,40,50),(0x7e0c2ec8b836c8bb39a9,40,53),(0x13030d87184d4e48a6aee,40,57),(0x37c8b656197db85e0801,41,46),(0x9cee2001b5683debb641,41,47),(0x13a90be45c9ed3f0dd141,41,50),(0x102b88549eb7ada84d228,41,51),(0xbfe3fb198f00ee309a62,42,48),(0x2162a72ec068ab8012d,42,54),(0xa5243ff0f09ae9d60889,42,57),(0x10526832f8916cabe47a47,43,43),(0x51c9e2efb5776187b32f0,43,51),(0x19f52ab213a1e6b67aac09,44,53),(0xa07f264dfb6f114493f8b,54,59),(0x62170db1af96a82ea6379,55,55),(0x7941df1446313195a77a,56,56),(0x56df4f24e1ac860b2b3b2,57,59)]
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
theorem conclusion : AffineWireTree.Solves t8035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8035

namespace W113Vega13.C00.N8038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,50623,0x110101021110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩,⟨2,0x21685,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,65693,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2cade,0x1201001011011,[.raw 2 0x1f7dd75 12 0x1380201330130012e020608]⟩,⟨2,0x216eb,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x19b2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,29843,0x110101021100,[.raw 2 0x35ddf5f 8 0x13b02012d020104]⟩,⟨2,0x2ee2e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,88348,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040139020604]⟩,⟨2,11408,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8038.length) := [(9994,0,0),(20444,0,1),(20356,0,2),(20296,0,3),(19930,0,4),(20300,0,5),(20526,0,6),(20379,0,7),(20384,0,8),(20447,0,9),(20356,0,10),(20471,0,11),(20323,0,12),(10110,1,1),(20232,1,2),(20276,1,3),(20412,1,4),(20238,1,5),(20264,1,6),(20287,1,7),(20294,1,8),(20241,1,9),(20256,1,10),(20223,1,11),(20179,1,12),(0xfcdd8,1,48),(0x24c674,1,50),(4662,1,57),(10107,2,2),(20338,2,3),(20374,2,4),(20332,2,5),(20174,2,6),(20297,2,7),(20213,2,8),(20198,2,9),(20340,2,10),(20285,2,11),(20305,2,12),(10121,3,3),(20252,3,4),(20312,3,5),(20376,3,6),(20285,3,7),(20385,3,8),(20326,3,9),(20232,3,10),(20193,3,11),(20243,3,12),(0x330215,3,46),(0x177ba2,3,48),(0x1b654f,3,50),(0x54ff6d,3,51),(0x212bc0,3,55),(0x31ce13,3,59),(9906,4,4),(20346,4,5),(20644,4,6),(20365,4,7),(20545,4,8),(20474,4,9),(20324,4,10),(20421,4,11),(20257,4,12),(0x2d15ca,4,50),(10150,5,5),(20268,5,6),(20255,5,7),(20337,5,8),(20306,5,9),(20222,5,10),(20209,5,11),(20337,5,12),(9996,6,6),(20223,6,7),(19999,6,8),(20134,6,9),(20316,6,10),(20281,6,11),(20391,6,12),(0x5dd76,6,57),(10125,7,7),(20259,7,8),(20304,7,9),(20249,7,10),(20228,7,11),(20302,7,12),(10033,8,8),(20164,8,9),(20349,8,10),(20302,8,11),(20433,8,12),(10096,9,9),(20268,9,10),(20263,9,11),(20264,9,12),(0x125ab1,9,57),(10129,10,10),(20225,10,11),(20211,10,12),(10091,11,11),(20194,11,12),(10069,12,12),(0x11ed37,12,56),(0x2708a,13,50),(0x43320,14,57),(9990,20,39),(35172,20,50),(0x45ab4,20,52),(0x281f4,20,54),(0x27c63,20,55),(0x2aeee,20,56),(60766,20,57),(5892,20,59),(23869,24,39),(0x82849,24,46),(0x2216e,24,47),(0x3e7a3,24,51),(0x1a18e,24,55),(0x3a9af,24,56),(0x626bf,24,57),(30338,25,39),(0xa706b,25,46),(0x87b98,25,50),(0x147654,25,51),(1024,27,39),(98708,27,57),(32301,29,39),(0x42a8d,29,48),(0x1ffef,29,50),(0x5c3f4,29,51),(0x742ba,29,57),(0xb4b07,29,59),(0x2c5d9,32,36),(0x266f2,32,46),(0x55bd4,32,51),(0x1a0b5,33,50),(0x1aa73a,35,46),(0xfbb8b,36,43),(0x29e076,36,48),(0x12524f,36,51),(0x479c5,36,52),(0x295039,36,59),(437,39,39),(90461,39,48),(20436,39,52),(66931,39,59),(0x74531,43,46),(0x2fdd0,43,51),(15012,44,52),(0x53bcd,45,46),(0xcd54e,46,48),(0x1679a7,46,51),(0xbb4af,46,52),(0x8f222,46,54),(0xa77ef,46,59),(0x4d24e,48,56),(0x15907b,49,51),(0x12185b,49,59),(0x20f34,50,54),(0x87c31,50,56),(34034,51,51),(86537,51,52),(0xa1b06,52,57),(19693,54,54),(0xf5d83,54,56),(0xad0c7,56,56),(0x1bd01,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42261,![2,-4,1,2,-1,-3,-1,1,0,2,2,-1,2]),(795,![2,8,-14,24,26,9,-39,0,-40,-17,16,16,29]),(291,![17,-27,-40,6,-2,19,0,28,1,-19,9,2,-36]),(92717,![0,2,-1,2,-4,0,3,2,-4,4,-1,2,0])]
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
theorem conclusion : AffineWireTree.Solves t8038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8038

namespace W113Vega13.C00.N8039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9d4cc5b262c090cde,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x22e469ec2982d4fca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4cdedb23333f9698a,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x49e081db3e30942e8,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02013b020204]⟩,⟨2,0x1b2f77fcef1025066,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x3362e2e8697dc01ce,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040139020604]⟩,⟨2,0x31fc83922aa62d6b6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x202616689982ee0f0,0x1201011010011,[.raw 2 0x1f75df5 12 0x13801330130020608012e02]⟩,⟨2,0x244a2feab14697262,0x210010000111,[.raw 2 0x3df7fd5 21 0x13002053a143814330532052b0127062006122811]⟩,⟨2,0x28232c62e18b2a46c,0x1001010100112,[.raw 2 0x1f777d7 8 0x13b020204013a02]⟩,⟨2,0x24cb750babbfb886,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,0x39152ad40f1ec736,0x110201000111,[.raw 2 0x35fdfd5 10 0x1390206040133020304]⟩,⟨2,0x14fe00dd18ca7f95c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013401330130020308]⟩,⟨2,0x14d59e5d7b6d32a1e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1430b840ca2519956,0x210110100100,[.raw 2 0x3dd77df 12 0x1330130012e020608013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8039.length) := [(0x2a2a13cfbac5f08f4,1,39),(0x94bb494e4988f6e0,1,43),(0x19df38bbb2078902b4,1,52),(0x3d1cf8061cc5cc13e,2,39),(0xfbc9176f781edc644,3,20),(0x4c65fcd7f9411ed7c,3,40),(0x4cd78175c90147f172,3,55),(0x15a59d5b617a63e54,3,58),(0x130d8f450c3856c6e,9,39),(0x2918292afb5d82f4a4,12,48),(0xad607eb54a59f812,13,47),(0x3ebafb10785517d18,13,50),(0x884ec1cdf611fe3f8,13,56),(0x3a61c7ca7e591a328,13,58),(0xc7aae621be1f02c26,13,59),(0xb907d630c47e667c,14,39),(0xedc5f4e2792ef5ef0,14,48),(0x3928c44d8d16656aa,14,50),(0x6c93d8e231b72552,20,39),(0x930bdfd86395fd1d8,20,52),(0x118a501e6d267ab96,20,53),(0x82f9dbf4db6961a,21,39),(0x238ec9c8be7b972c8,24,29),(0x1363641cf211bbd078,24,36),(0x50af008ca55612c86,24,43),(0x11d9f6a48310742c4a,24,46),(0x1d96862fe3e91e578,24,51),(0x1252737a9778687a1a,24,52),(0x223073918ce0a07d4,24,54),(0x37d6e5378114449f6,24,56),(0x285518eb736054ef7a,24,59),(0x94c46a73fcf836e84,25,46),(0x164533b438e8daf1c4,25,50),(0x143f72821100e7cf8,25,51),(0x5668c520ebdc48522,25,56),(0x10fd571926a82b794,25,57),(0x159b9987335b911972,25,59),(0x719c20e32fbf0c80e,26,57),(0x36bcf07e4f5799850,29,29),(0x7304c1aa3286d3878,29,36),(0x580e685a6349e85c,29,39),(0x89f1b84345dd58cb0,29,51),(0x23603cceeb738571d4,29,52),(0xfa44276e1a8467c00,29,53),(0x3d4d53e856283ee5a,29,56),(0x641793f31a46591ba,29,59),(0x16c45e25dc0b97025c,32,36),(0x219e79892877e731c,32,43),(0x1dad8cf45db03e2cb8,32,46),(0x9a0e4d5b6f23da438,32,51),(0x452ced1bcb7b52cda,32,52),(0x12c2a4bf9ba680aa40,32,59),(0xc93d90448a41cf9c,33,52),(0x4a3028416a4d0ee02,33,57),(0x10aa0c889c71449a3c,35,59),(0x115fe3d4a1f5cc130,36,54),(0x2357b73080e6fce4e,39,48),(0x2fbf444fb5ca15042,39,50),(0xd27022a244df92acd,43,54),(0x2191049fa6fc47c9bd,43,56),(0x22d7aff527eac4fb6,44,53),(0x3803644363b3f36ab1,45,54),(0x18efec99344aaaf214,48,50),(0x2c9c090ae7434583f8,48,52),(0x9878d19f588f26f97,48,53),(0x1b298b85655a02c5a,48,56),(0x11d927bf3f5975e922,48,57),(0x4e7c5c9d773129de26,48,59),(0x11e57f53ca0be976fa,50,50),(0xf55bdcb27037ef460,50,56),(0x2b13da56c2c55094a5,52,52),(0x815fb183e85558fa3,52,54),(0x185654a79b3ac9a654,54,55),(0x23f7cc1dbc295a1f41,54,56),(0x9226c7c63f3d7c97a,54,58),(0xf8dc9a8397b0b8051,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8039

namespace W113Vega13.C00.N8040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x148ea677504ad073876ad2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x5be01fb16a6bf44b4ad6c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6ec7aa7717d02dafed7d4,0x1201001011011,[.raw 2 0x1f7dd75 12 0x1380201330130012e020608]⟩,⟨2,0x2ff41df6d8ed9bdcf342c,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x54cbea278ff289f4096a4,0x210100101100,[.raw 2 0x3ddf75f 12 0x12e02013801330130020608]⟩,⟨2,0xd15ba9c53e2f24cc8b0ba,0x110101011201,[.raw 2 0x35ddd7d 17 0xa35052d042102200218020d0f0d013a02]⟩,⟨2,0x5fa920e6d8c760994f3ee,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xa34de86a81e0defb224e4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x3c02bc1ef918460b43e3c,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040139020604]⟩,⟨2,0x4808fab07899e16ec4cbc,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x129a884b65d27d0a261dcc,0x1001010100210,[.raw 2 0x1f777f7 17 0x13a020a35052d042102200218020d0f0d]⟩,⟨2,0x56db140ad2177a33629fc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a0205310530192e01280a2408210220021d0a190a031e15]⟩,⟨2,0x8179aee7569878ba75a40,0x1201011010011,[.raw 2 0x1f75df5 12 0x13801330130020608012e02]⟩,⟨2,0x1cfcb495ea06ad3ca4a04,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x9f9f1d09d443369cb306,0x110101000112,[.raw 2 0x35ddfd7 10 0x139020604012d020304]⟩,⟨2,0x8ca2d374d8feaadf28eea,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053905340a31021d041702140212140f]⟩,⟨2,0x447d0dc0f6675af94d264,0x210010000111,[.raw 2 0x3df7fd5 21 0x130023238193419331932322b022803270a1d6411]⟩,⟨2,0x7d56045835d546ab18ce,0x210110100100,[.raw 2 0x3dd77df 12 0x1330130012e020608013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8040.length) := [(0x56eb6472be4b5b33a7ac4,3,38),(0x534e1b342b2cc66e40254,3,39),(0x23f28ef85b1f1a39eeebc,13,39),(0x96672f51d7558b340a378,13,47),(0x7647d1c237328a8304cc6,13,49),(0xf54141db446f221a7a0c8,13,53),(0xd0834df875f9a04bc3226,13,56),(0x144e0d01d8e0cd7f1ff9ce,14,48),(0x44d073714a780d31fe114,14,55),(0x1536f36d02e71a24cc3c4,14,56),(0x3ffb997c1ab3f59c9e5a0,14,58),(0x2cc901cc62d469a02f731c,15,49),(0x1778fcfaef5b30e51a6d1c,16,24),(0x17f9296e01a713066128b6,16,48),(0xef3c39aa779d2eb2f2e3a,16,54),(0x89cc6b4a4ae17c1d0baa0,17,58),(0x10ea2c23359f23b09d83f0,18,54),(0x21186abaea748fd74c1c4,20,24),(0x4df95b6a0046ee07196e2,20,55),(0xa34acd8528bf090275218,22,48),(0x93df3f651ffd5fad80f56,22,55),(0x31b4d015f4f1b4da16d2c,23,29),(0xf2fc50b3bede08c51aa9a,23,51),(0x40b7806432ab60e3bb090,24,29),(0x3e0ac5a76aad76de4d673c,24,36),(0x1b2c91844a76b1e43d24,24,39),(0x40a73dcaa165cfc2cc630,24,51),(0x1a02563e056f5cffaddad2,24,54),(0xee6f419c2694eebd5cd3e,24,56),(0x7e35728bc05ec4ec409ac,25,50),(0x2330f19e8041de7f076c88,25,51),(0x2a7bae9b9e9ddb448b373c,25,53),(0xc599f23dc4fd66c42418,29,29),(0xd30c8c1ad65fd349399e,29,38),(0x24ac12663986292246400,29,39),(0xed436e1af8134e98f3a32,29,51),(0x1f7f0f7517c4b771c7534e,29,52),(0x98eda06b851311eb034bc,29,53),(0xf0c19fb69c59e263427bc,29,56),(0x34c14b363397a32174aec6,30,53),(0x17b7239f88b13a5b6f9738,31,36),(0x74b321d870f67a3e090,31,44),(0x6e2a62948371474f2ed57c,32,36),(0x2df30c94a6fe5fb69c893e,32,46),(0x3ce6bb24f0d674b0d9cde,32,51),(0x1f87f05789d370206e86b0,33,36),(0xa9795bdd2c601901d984,33,39),(0x482496c56fde019adce940,33,47),(0xb137bacc651788a56d3e2,36,38),(0x127818ffbb001226adee4,36,40),(0x1ca156788e5e6a76291b,38,39),(0x37776615bf9c45f3e161c,38,46),(0x48bed1d8d09e738878e4d,38,49),(0x334451e8116573fec018f,39,44),(0xd3bce697622f08c37848,39,48),(0x28275cd22c05a49acebf,39,54),(0x7dd6d3ea2b06ccda5e7ea,39,58),(0x2b13d7b7ce9eda108326d,40,45),(0x216af48affb1e88fae382,40,48),(0x3ad5b793aa380a005255b,40,49),(0x6a4bec9a19cf8249c395,40,54),(0x1f4acae373119539ba16f,41,50),(0x23fa2f438a79deb5516c,42,48),(0x264b8ca1c303e441a621e2,43,43),(0x10c5be3b37afffd1277c9c,43,51),(0x35c3eff2b8e5763103a4cc,47,48),(0x25655439a59c0df7099b60,48,53),(0x11969f6a3b817307bfae2b,50,50),(0x440013cf821b6d9626ac9b,54,56),(0x24893b7816ac0b8e327b1c,55,55),(0x47fdf585c525628e0a5491,56,56),(0x1597d80c48114c55441c95,56,57),(0x264500cd7c1702c048dcf,56,58),(0xfdeb5d7b4cb0f4ccbf113,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8040

namespace W113Vega13.C00.N8044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x312abbb3cae7e7248a,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x12a90f5ccbf963741c6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ae652000c228805a0,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x84e4118ad340803ec8,0x1000210100100,[.raw 2 0x1ff77df 17 0x13b02012801270a21181d0a1a46033c0d]⟩,⟨2,0x987225eb7d423c5c40,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013b020304]⟩,⟨2,0xc0f76d6402685eda9a,0x111201011011,[.raw 2 0x357dd75 17 0x12801270a21181d0a1a46033c0d013b02]⟩,⟨2,0xd1a1f09f377bc209aa,0x1000120100100,[.raw 2 0x1fdf7df 21 0x13b020530052c0220021d02190218020d1e030a11]⟩,⟨2,0x916ad8321add8dffbe,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13b0203040530052c0220021d02190218020d0a030a11]⟩,⟨2,0x9cca47cdacc90bd5e,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053b0a310221021d0217021402120f0f]⟩,⟨2,0x389120a1315725ca60,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013901330131012c012b0a]⟩,⟨2,0xe320040f56034c9d0,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x71149b1ea8813c5636,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020134020904]⟩,⟨2,0x11cb529bd95c23c91c,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020135020104]⟩,⟨2,0xfb2cac8faeadf0be8,0x210010001111,[.raw 2 0x3df7f55 16 0x130020304013901330132012c012b0a]⟩,⟨2,0x83b0f8252d0c420c1c,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,0x611b3ff3dcff51cd5e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xc70516b424c4673998,0x1001010211001,[.raw 2 0x1f77d7d 18 0x12d020304013901380132012c012b02010c]⟩,⟨2,0x34460e61bde3be7c34,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x100f2028490bece6c0a,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0xe6deda47c3d6fc1de,0x10110200100,[.raw 2 0x3dd7fdf 10 0x138020131020b020106]⟩,⟨2,0xbcb668f4b0dea3290,0x110101200100,[.raw 2 0x35ddfdf 18 0x13901380132012c012b0a012d0203020106]⟩,⟨2,0xbca1a3253e68782bde,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x31a4d6995ccd21d6f6,0x1001010211011,[.raw 2 0x1f77d75 18 0x12d0203020106013901380132012c012b0a]⟩,⟨2,0x16fa2ed8547f9efa5c,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13a02012c0224020306]⟩,⟨2,0xad06a2d533f5aaae42,0x1001020111100,[.raw 2 0x1f7f55f 10 0x13a020304012c022404]⟩,⟨2,0x1e78986b8424c261b6,0x1001010110210,[.raw 2 0x1f775f7 8 0x13a020104013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8044.length) := [(0x1345689e9fad84a3378,1,39),(0xca670e5924e9fc6dca,3,38),(0xdf5350dd594d7bb21a,3,40),(0x709e8cbd3d62c922ac,3,42),(0x1ffded472a855f2a6,13,43),(0x101605770fac02c93a,13,46),(0x1a353ddebc4cd571abc,13,48),(0x3029265691d60473464,13,49),(0xf1203dacbc8bd0ae0,13,58),(0x3b3454c60c2d79dd864,14,48),(0x2a19122d44577bb376a,14,57),(0x1d168c44cfb6c13a7cc,15,46),(0x2593bbd1831ce147afa,15,57),(0x61ddeb19a0bf6bb580,16,43),(0x1d84487f03fdf7832a4,18,57),(0xfa46db102285db6abc,18,58),(0x65ac72fcabd51b1fae,19,43),(0x113f38725d89037a49c,21,29),(0x2e40784bec1ccc451c,21,44),(0xb6fe2b287a56baa5c,22,29),(0xb855cfa3dec4968064,22,48),(0x1d08478f47ac032321a,23,56),(0x5c58fee5863b7f06eac,24,50),(0x33e13b8f445cd0fae96,25,50),(0xa6b2913b548f3e9f68,26,29),(0x3bd7756b8eb7476a500,26,35),(0xd1724a128abf2d83b4,26,43),(0x703916e3ab1f0a9c4,26,46),(0x296d3cbd48c8d5d0ab2,26,48),(0x193d6c708c4c74087c0,27,29),(0x16e12db08b234cb0a60,29,29),(0x27e1d45c1fcdcf9870,29,30),(0x1bd3cf35e95e0b9362,29,39),(0x37c1726c7099bf039de,29,43),(0x1e7b67b029ea02a149c,29,49),(0x6a64ae5e7ad62789cc,31,44),(0x466b97e7dac41b01ae,31,53),(0xc8b62cd929a6f4434,31,56),(0xe5e100097005f6d13c,31,57),(0x38209da02d3da806aa0,31,59),(0x682aeb2f95f31072,32,39),(0x1b33acbe8b577127160,32,46),(0x221ec7f1e76bd1805a,33,39),(0x36a6d2f41275c145b26,33,46),(0x255c44f13c34111eb5c,33,49),(0x2666aa5f14fb690da74,35,43),(0x1cb181250e918b5038,38,46),(0x48ddeed1c3fe833183,38,49),(0x11ca8e3722b2ce24fa,38,57),(0x771413381f7fce3013,38,59),(0x1f7d8fb172297f2d7,39,39),(0x47e01da4715101888d,39,44),(0x52981116757d4a39f4,39,52),(0x75a8b0c00666b85618,39,56),(0x6dba440686e6f6ca3b,39,58),(0x7edd2c9647992f210f,40,48),(0xe31992696dd362045,40,56),(0x8153c8e3887f9ae96,40,57),(0x13058c1fb17e59a3f5,41,46),(0x3085b1f9174c4e1b95,41,48),(0x3546fb927beac0c7a7,41,49),(0x922aa72ded1a6d49eb,41,50),(0x1f72f1135cff7e8a4aa,43,43),(0xc2e8823535805d53fe,43,46),(0x2410016256c8cb77c86,43,54),(0x693ead712adab540a89,56,59)]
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
theorem conclusion : AffineWireTree.Solves t8044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8044

namespace W113Vega13.C00.N8045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4506ad47a9421f70e007e,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x8f6fe058ef7646ee8e36,0x111001021011,[.raw 2 0x357df75 10 0x13b0201340133013006]⟩,⟨2,0x4adc2ce4d5281f3cd632,0x110101021011,[.raw 2 0x35ddf75 8 0x13b022404013a02]⟩,⟨2,0xe5155f97b13df22eefee,0x1020110100100,[.raw 2 0x1fd77df 8 0x138020c04013b02]⟩,⟨2,0x5c30de18866beb1458ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x110465bc753b71d779c22,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053905380531052f052e0a2c0619021602140f13]⟩,⟨2,0x2750e697010ef53324a9e,0x20110101100,[.raw 2 0x3fd775f 16 0x138020304013b01390133013201300a]⟩,⟨2,0x2b95413054f41fac19e20,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x2eca77f89dd937ffb6a2,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x3a38d0233be2bf22a2ea,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x1f2531bdeb55cdcda859c,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020134020904]⟩,⟨2,0xa71881c4d39947a17c08,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02180217021402131411]⟩,⟨2,0x2c062d4a835e800f151e4,0x1001010120100,[.raw 2 0x1f777df 8 0x13a02013b022404]⟩,⟨2,0x1230d0432ca1daab26f22,0x120010000111,[.raw 2 0x37f7fd5 14 0x13002013b01390138013301310a]⟩,⟨2,0x17615109ade8b436efb08,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x159f4a3415adcc18a3552,0x10110200100,[.raw 2 0x3dd7fdf 10 0x138020131020b020106]⟩,⟨2,0xcff2d25a237e5e4a7882,0x121001011011,[.raw 2 0x377dd75 8 0x13b020138020c04]⟩,⟨2,0x7332f2116c62c1d87daa,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1822c53f8d0a98d702e18,0x1121001010011,[.raw 2 0x177ddf5 16 0x13b01390133013201300a0138020304]⟩,⟨2,0x4a7a83fbfcb78b28a248,0x110101200100,[.raw 2 0x35ddfdf 18 0x13901380132012c012b0a012d0203020106]⟩,⟨2,0x5b0bd311a8689e650c1e,0x110101200110,[.raw 2 0x35ddfd7 18 0x13901380132012c012b02010c012d020304]⟩,⟨2,0x72fa6145f1d1dd3b3f4c,0x1101001211001,[.raw 2 0x177dd7d 10 0x131020b040138020104]⟩,⟨2,0x99035b59715737cdcea,0x110121001011,[.raw 2 0x35ddf75 10 0x12c0224020306013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8045.length) := [(0x1dc996503cf39ab61a504,1,39),(0xb7d3c2e2dd9f7c1fb6f0,1,42),(0x1354ca124973a6b30c5a2,3,40),(0x20e457108ea06d3b9cda8,13,57),(0x2ad529d51ed7e579ebb82,14,48),(0x638ef67af3b15b31b588e,14,57),(0x2b6cc864d090786e10f2e,15,48),(0xbf34b27c3528b6bd606e,15,50),(0x28f4468f96c6473419106,16,46),(0x2a4ecbb42cd4ac657f5b0,17,57),(0x1d84be076eba17e9a1860,18,48),(0x373d175dd7831118fe8ae,18,57),(0x3a1ada315bd45c948adf0,19,43),(0x3083ddbb3f16520a3333e,19,57),(0x304d23379f1404e47232a,19,58),(0xbb67142d35cd63ba72fc,20,24),(0x1c62f94287a74fa329c2,20,56),(0x1a4a2d57a383191fedc40,22,55),(0x4f79a93aa0a5bd6cccd90,23,46),(0x2866c0bed9b3e3f6a0a4c,24,29),(0x3444facf2311f952cb20,24,39),(0x2e0298c1740d70251b520,24,46),(0x29465685edb278b86fd84,24,50),(0x7b8098fcaf05f59cd056a,24,57),(0x3242a96a000880ffe4,24,58),(0x2285a1074b5b5fd9527c4,25,25),(0x502455a2399119f81fdc,25,29),(0x2867300bd79c03cd45a6,25,39),(0x4ee09b1f30c44e5903a12,25,48),(0x1c1d47c74b5a7d837076c,25,50),(0x22a7338fee714ca8e2bee,25,56),(0xb0b631116c1572750ce,26,43),(0x3e6f185465c1ef68ea404,26,48),(0x65ad7da5be0dbc38d2716,26,58),(0x3a7b187dd888a8fc86ad8,29,29),(0x2092ffcc070404ce10060,29,31),(0x567d6e8b31aef7597ef4,29,33),(0x15813f5973a30b833fe8,29,39),(0x52b6a35d4b23e8299e414,29,49),(0x74ab0f2b6a48eaef8be60,29,57),(0x2b8fe853e0ee59203fb20,29,59),(0x27b3821ef32c1f305e28c,30,46),(0x6ef5e42d694d2346072d8,30,50),(0x1cfe5797fe1350285ec6,30,56),(0x762d526adc87e3b1bd4e,31,39),(0x413d654b4a3158bbb8dc6,31,46),(0x288415f36ba7ad7a00b22,31,50),(0x4adb8d195831f8258ed86,31,56),(0x67572c71acb6d079a5618,32,51),(0x91161c3b4ad6c83ffc03a,33,46),(0xa8c7d57efc2e8e8e8fc34,33,57),(0x663c264617846bb3a27,39,39),(0x55e7ce8fea08161cd23f,39,43),(0x21b4ec12f58001327b15,39,52),(0x10c5ed9eebc45f7f9c003,39,56),(0xcf51a1714d895cb008e9,39,58),(0xb06d5bfef98f1fd2e35,40,59),(0x137e8d5638879b8048c37,41,50),(0x7ce0189f7d4e75b75641,42,48),(0xe1c3ad40db13cabcfe8da,43,43),(0xaed03b911eee3d77eed0,43,46),(0x5370ca778cd2e0e0eca5,43,50),(0x5bfa08b0fec28786f11d3,46,54),(0xf3639780e1fbc5f36ce06,49,51),(0x19ba6c525df43656cdf49e,50,51),(0x3c8d1e580a35b6c0ed07,54,54),(0xb3cce595937049c36b9b5,54,55),(0x18e4c86dd7d439f4ac0ea,55,59),(0xc1929ba946d34901ce042,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8045

namespace W113Vega13.C00.N8046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x141ca8a5d0068,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x476aaf73983e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x398c62a95a148,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x11f174ab473e0,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013401330130020308]⟩,⟨2,0x166004129f940,0x1001010110102,[.raw 2 0x1f775df 23 0x37323730322d012a0a210a200a1a20180a0e6913013a02]⟩,⟨2,0xdcaa24c09f30,0x1001210110100,[.raw 2 0x1f775df 27 0xa38053605340a3305300a2b041d04190c180213080e2317013a02]⟩,⟨2,0x1f512c2a8f298,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013901330131012c012b0a]⟩,⟨2,0x2bdb3b5107b0,0x110101201100,[.raw 2 0x35ddf5f 27 0x53a053814350f320a2e052b01270a230820041e3715012d020104]⟩,⟨2,0x668bfea25478,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380203040132020b020106]⟩,⟨2,0x1f67cc072dc60,0x110201001011,[.raw 2 0x35fdf75 27 0x13a020a38053605340a3305300a2b041d04190c180213080e2317]⟩,⟨2,0x7f16c6269de8,0x1101001211011,[.raw 2 0x177dd75 10 0x131020b020106013802]⟩,⟨2,0x8f2b2494a778,0x1001010210011,[.raw 2 0x1f77df5 27 0x12d020104053a053814350f320a2e052b01270a230820041e3715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8046.length) := [(0x5aa0bf2fb2cc0,1,25),(0x5213a70f66d70,1,32),(0x3d096e7a2efed0,1,35),(0x25aa42af7d25c8,1,43),(0xc89ecb541f248,1,54),(0x278a0b7e0a7e0,2,39),(0x65daedd97d2f0,3,13),(0xb84f6e8c3248a,3,46),(0x2a5b211f3b55b8,3,51),(0x10b55f90d0f8f8,3,54),(0x1be7097a4f6e70,3,58),(0xa9a47c4648e20,4,51),(0xa20ffe87c778,9,39),(0x924767c2d0d0,9,53),(0x18abfa0e86610,13,13),(0x4b8df7f5f01b0,13,49),(0x59fe802f970d8,13,54),(0x1825aa79b96d4,16,48),(0x746dddec81bc,17,29),(0x4919e437835f8,17,57),(0x8bc92e5e7ff8,20,52),(0x10d1d9a5062f0,21,48),(0x14c2578c868638,24,46),(0xb9065b0a9590,24,56),(0x63a6404700398,24,58),(0x1578f15bec23c,25,29),(0xd62a7a9e84610,25,50),(0x1e5843b2c7cb0,25,54),(0x320f35d45c0d0,25,56),(0x29252d3912a20,25,57),(0x1f59bee1fd520,26,57),(0x11c5a44ed9818,27,56),(0x5474b7109e670,27,57),(0x65bfdc6ff1268,29,36),(0x19a8964d7b5a,29,39),(0x2f20ed195fc7a,29,43),(0x3b992bdb648a8,29,44),(0x49aa20ff0e182,29,50),(0x2b22fdbf8bf64,29,51),(0x15c1b89b0d11c,29,52),(0x5ff6b04f5d10,29,57),(0x9f8322f1f52bc,29,58),(0x176be91fd6a84,30,48),(0xaeb2adb2cad48,32,46),(0x22e9088297ec8,32,48),(0x51debaa1263e0,32,50),(0xa8c6bf02ca658,32,51),(0xc0836ad89b370,32,58),(0x89321a11d643e,33,46),(0x1158348c24750,33,51),(0x1578d9f73bdd0,33,57),(0x2a5ef5a1fb728,33,58),(0x19ab3b718c32c0,35,43),(0xdb6b6fd446574,35,48),(0x28299b67bcd4,39,48),(0x45c5a4b039c0,39,50),(0x877f7fad98d8,39,56),(0x14760f8a5658,39,57),(0x10bfd3617c00,41,48),(0x2f581b86d01c,42,48),(0x1580a51606489c,43,50),(0x5cf9ed961d260,43,57),(0x2c87bcb195f0c,44,44),(0x46e2c97d72734,45,54),(0xce89d78354539,46,48),(0x173d21fc9cebc8,46,49),(0x8931b679ee215,46,52),(0x6a432811f9772,48,48),(0x249f8b82f3fe36,48,58),(0x11ea19a74b3f4,49,51),(0x821676f71b74,49,54),(0xd7a949137714,49,55),(0x12a6b575e067c4,49,58),(0x158f6e8742104,50,57),(0x9b1b6afce4ad4,52,56),(0x66196fcbc2898,54,54),(0x4d4db9f13ad18,56,56),(0x70165c23acd40,57,57),(0x110e4ce1638bf0,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8046

namespace W113Vega13.C00.N8048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6a42aeffc0a0a16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4cb615ca1a4f16c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x22be8b0807be69a,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x1c4d8ca846da78,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x4f0ffe45ffe84e,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13a0205390a2c022102200218040d0a010f0f]⟩,⟨2,0x40f793cfc54e6c4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0xb76493a62450c2,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1615f3150346a4a,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020134020904]⟩,⟨2,0xfa446b65af2ff8,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,0x1eb731731480c4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x2b4a34c9839553c,0x111021010011,[.raw 2 0x357ddf5 19 0x5390a2c022102200218040d0a010f0f013a02]⟩,⟨2,0x10c39093d5dcfce,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8048.length) := [(0x235c2479be56960,1,14),(0x891d3428cb91590,1,17),(0xb7bfb1084743454,1,22),(0x1867a2a2cac55b2c,1,24),(0x671d712b0a1d56c,1,26),(0x97b01eb7e70d2e0,1,29),(0x148893eb49e4e552,1,43),(0x364824ac14525c02,1,57),(0x2f11c0b0eb6f65d8,2,29),(0x1b7d8761a8fc1988,3,14),(0x5e07cfa47c315c8,3,18),(0x1b52618356fb9c,3,22),(0xe24b7c4ffb24824,3,33),(0x64e3380c9d062e,3,39),(0x2213348c9a062b4,3,40),(0xd7e7a274822ec2,3,42),(0x1bf7df983c0df27e,4,46),(0x23e721f6962eef8c,9,9),(0x3d139fa3588390,9,20),(0x191c891d9a7a2f94,9,53),(0x50301dceafadbf8,13,49),(0x85855de1ec1cf02,13,50),(0x1fc7b9d9e46da06,13,55),(0x403bfd9d2ae92a,14,39),(0x1210dc6696c403f0,14,48),(0x8fe3f05e76e220,14,58),(0x2ca377d84b9e83e,17,48),(0x62f82a73762866,20,39),(0x4beac92719aee12,20,48),(0xf862bab847f47c,20,56),(0x4c76f13fb8ac74,20,57),(0x7feefaf6fe3228,24,39),(0x6c412f6c06bb6da,24,46),(0x17a99bf1698246d4,24,49),(0x2cb5d535e06703e,24,50),(0x2b1cb81b91bcc30,24,53),(0x1ca2465d2e8dfaaa,24,58),(0x4916841ff4d85fc,25,35),(0x56bd8a14e1c2d50,25,50),(0x82343d5c04cfe0,25,54),(0x13bef18280c0240,29,29),(0x11b5d4459cedab0,29,33),(0x98d9b80aa7ac7d8,29,43),(0xf2eb99b5a46aae,29,46),(0xee30c27890cd402,29,52),(0x33045dc4da8a17c,32,43),(0x969922192ae36,33,39),(0x527cdccbf540598,33,46),(0x1d36aa4a3c3f9b64,35,35),(0x375a47ade3347546,35,43),(0xa756e66626c19e6,35,51),(0x1942f53774fa24e8,35,54),(0x1f6233b52040b2a,35,55),(0x12b1d01893e050b6,36,54),(0x4dee5a75dbca0c,39,48),(0x33df3e23957dc2b,39,52),(0x618367b85400d8,39,56),(0xa506c01eb6256fc,43,54),(0x39e9eaf08fc290f,46,52),(0x11eddb4e5fcb094d,46,57),(0x5869bcc7d7a2c60,47,54),(0x23a010caec7203f9,48,49),(0x23ceffab1bd41990,48,52),(0x1764e68dad082a7b,48,55),(0x4fa86e4979b0a350,48,58),(0x35682cc47b7a399c,49,52),(0x7e1f8329a46745f,49,54),(0x10d63e02b519aec4,49,55),(0x108960754d602d10,50,52),(0x87e957ab345b1a,50,54),(0x3e59b48777511e9,50,56),(0x1492becfef34303a,50,57),(0x8d9b53060ed6e8f,52,55),(0x248eb4e1207ce930,52,58),(0xcdf64affd0f64a7,54,58),(0x7dc178987d948f9,56,57),(0x39feee79c3a4f5b,56,58),(0x8a6583456f0e0c9,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27c7af9d02698,![10,-1,-24,0,-27,12,10,18,16,-6,17,-40,-14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8048

namespace W113Vega13.C00.N8049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2131c,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,51251,0x111001020011,[.raw 2 0x357dff5 10 0x13a0201390137013406]⟩,⟨2,0x1e653,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,17234,0x1020110100100,[.raw 2 0x1fd77df 10 0x138020c04013a020304]⟩,⟨2,12901,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390137013406013a02]⟩,⟨2,0x1d290,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380137013106013a02]⟩,⟨2,40347,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02180217021402131411]⟩,⟨2,99589,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,8065,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020134020904]⟩,⟨2,28034,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0201380137013106]⟩,⟨2,21693,0x111001021011,[.raw 2 0x357df75 12 0x13a02030401340133013006]⟩,⟨2,0x30d6e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,3006,0x10110200100,[.raw 2 0x3dd7fdf 10 0x138020131020b020106]⟩,⟨2,35327,0x20110101100,[.raw 2 0x3fd775f 10 0x138020304013a020c04]⟩,⟨2,17215,0x1001101111002,[.raw 2 0x1f5d57f 21 0x5350f310a24021d02180217021402131411013002]⟩,⟨2,67267,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a020c040138020304]⟩,⟨2,13075,0x1101001211011,[.raw 2 0x177dd75 10 0x131020b020106013802]⟩,⟨2,5048,0x1101001211001,[.raw 2 0x177dd7d 10 0x131020b040138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8049.length) := [(5322,0,0),(9078,0,1),(8944,0,2),(8956,0,3),(10755,0,4),(8881,0,5),(8957,0,6),(8860,0,7),(8933,0,8),(8986,0,9),(9005,0,10),(9096,0,11),(9030,0,12),(4719,1,1),(9427,1,2),(9393,1,3),(9038,1,4),(9393,1,5),(9451,1,6),(9429,1,7),(9394,1,8),(0x3afa6,1,9),(9417,1,10),(9452,1,11),(0x4083d5,1,12),(0x3f148,1,17),(0x15f977,1,24),(36012,1,26),(0x2522e,1,39),(0x1522d9,1,43),(0x8e833,1,48),(0x441c9,1,50),(0x3bfce2,1,58),(4818,2,2),(9464,2,3),(8931,2,4),(9162,2,5),(9465,2,6),(9198,2,7),(9497,2,8),(9647,2,9),(9749,2,10),(9426,2,11),(9626,2,12),(4720,3,3),(8975,3,4),(9440,3,5),(9415,3,6),(9446,3,7),(9442,3,8),(9403,3,9),(9435,3,10),(9450,3,11),(9435,3,12),(0x6380d,3,14),(0x4cc22,3,20),(59606,3,22),(0x23327,3,27),(46102,3,28),(37395,3,40),(0x142c9d,3,46),(0xdaba5,3,47),(0x3fe98,3,53),(0x3a8d05,3,55),(5257,4,4),(8924,4,5),(9072,4,6),(8971,4,7),(9082,4,8),(9097,4,9),(9058,4,10),(8727,4,11),(8749,4,12),(4991,5,5),(9446,5,6),(9920,5,7),(9377,5,8),(9103,5,9),(8849,5,10),(9517,5,11),(9052,5,12),(4410,6,6),(9079,6,7),(9332,6,8),(9303,6,9),(10146,6,10),(9317,6,11),(10495,6,12),(4826,7,7),(9315,7,8),(9067,7,9),(9349,7,10),(9480,7,11),(9712,7,12),(4687,8,8),(9400,8,9),(9530,8,10),(9575,8,11),(9711,8,12),(4792,9,9),(9864,9,10),(9460,9,11),(9923,9,12),(4551,10,10),(9755,10,11),(8749,10,12),(4490,11,11),(9520,11,12),(4050,12,12),(0x2480fd,12,48),(0x8c907,12,55),(0x55073,18,52),(17965,20,35),(0x234c7,20,36),(3595,20,39),(38926,20,43),(23955,20,52),(0x5115e,24,36),(15455,24,39),(66723,24,46),(0x1dc44,24,49),(0x224f7,24,50),(0x29e3a,25,50),(81567,29,29),(0x5558c,29,53),(0x1baa2,29,58),(2011,31,39),(3471,33,39),(3920,33,53),(0x2eabfb,35,50),(0x187ba9,35,57),(0x57a61,36,46),(0x15445e,36,48),(0xcd802,36,52),(0x2c672,36,54),(486,39,39),(69274,39,48),(35458,39,52),(11021,39,53),(29342,39,55),(53125,39,56),(0xb9d82,43,46),(0x9a98e,43,48),(5310,44,52),(0x46c55,46,51),(0x1500da,46,52),(0x13296d,46,55),(62962,46,56),(0x1444dd,46,57),(0x9740c,48,48),(0x126158,48,55),(0x1a919d,50,51),(0x299b86,50,55),(0x24c54,50,56),(0x2eaa9,52,53),(43781,52,57),(11580,53,53),(0xa1a41,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38015,![1,0,4,0,-1,-3,2,-2,1,4,-1,-1,-2]),(802,![10,0,-12,0,-25,20,2,22,13,0,1,-40,-24]),(630,![1,0,-23,0,-9,40,-13,30,-1,-25,-20,-13,-13]),(52,![1,0,-5,0,3,10,-31,-9,-5,-12,26,-10,40])]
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
theorem conclusion : AffineWireTree.Solves t8049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8049

namespace W113Vega13.C00.N8055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x40475a2d287361175eb96a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4fc3f9a35fffb395a29e1a,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13c02012c020404]⟩,⟨2,0x11312f3324c5527fa7979c,0x1001210101100,[.raw 2 0x1f7775f 10 0x13c020904013a020104]⟩,⟨2,0x8e6ec453c219fbc693e3c,0x1001210101110,[.raw 2 0x1f77757 10 0x13c0209020106013a02]⟩,⟨2,0x5b348d9583b66601743020,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x862281c5ccfa500102da6,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x52a3a0ba1f15cb71a99da,0x1000102110100,[.raw 2 0x1fdf5df 8 0x13b02012c020304]⟩,⟨2,0xad41b4ea0d493c5fd5df6,0x1001101111002,[.raw 2 0x1f5d57f 21 0x539053505320531021d0417021402121411013002]⟩,⟨2,0xd630b14d0b3a934b9354c,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0xb018ceecb77cd9b9778b6,0x110101011002,[.raw 2 0x35ddd7f 16 0x13a020304013c01320130020902010a]⟩,⟨2,0x2f5120676a75c502bb9b62,0x110201010001,[.raw 2 0x35fddfd 10 0x13a02013c0209020106]⟩,⟨2,0x26c38daaa330dac42d775c,0x110201010011,[.raw 2 0x35fddf5 10 0x13a020104013c020904]⟩,⟨2,0x8c63bb8e16f75651c4604,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x81e5632c7b9f52b2124dc,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x1b503df93c4612758ac7ec,0x1001010100112,[.raw 2 0x1f777d7 16 0x13c01320130020902010a013a020304]⟩,⟨2,0x17dc25d6dd807312b00814,0x110101200100,[.raw 2 0x35ddfdf 25 0x323b323a32373230322e012a04270a207d11012d0203020106]⟩,⟨2,0x6dc38b937e35d7e007df2,0x1110010000112,[.raw 2 0x15f7fd7 25 0x130020c04053c0a370531052b021f041d021702140a030f13]⟩,⟨2,0x19d5efe9a09f50e33bb996,0x110010001211,[.raw 2 0x35f7f75 21 0x1300203040a3b0537021d021802140211020e0f0f]⟩,⟨2,0x28069ea2c272f0a49f0ee,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,0xa208f7ace4effec45e730,0x100110201100,[.raw 2 0x37d7f5f 14 0x13c012c012b060132020a020106]⟩,⟨2,0x3f933f64200efcc703ebc0,0x1001010210011,[.raw 2 0x1f77df5 27 0x12d020104053b0a3714350531052f142e01270a230620061e3c15]⟩,⟨2,0x59eac43757456655e1652,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13c0132012c020a02010a012b02]⟩,⟨2,0xb89368d4d9bb2388714d8,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013c020404]⟩,⟨2,0x8248113f36dc82ceb7550,0x111021001011,[.raw 2 0x357df75 27 0x12c0203040a3c0a3b053a05390a330f30022002190418020d1915]⟩,⟨2,0x27c2e17a004d7fe500278,0x1101111002,[.raw 2 0x3f5d57f 25 0x53c0a370531052b021f041d021702140a030f130130020c04]⟩,⟨2,0x36cb0ad1460063e025496,0x1110101011002,[.raw 2 0x15ddd7f 16 0x12f020304013c01370130020902010a]⟩,⟨2,0xcbf2955fbfad3f7614416,0x101011200011,[.raw 2 0x3775ff5 19 0x23c01380137032c012b02230401020f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8055.length) := [(0x6462b444c8aff8553d1c2,3,40),(0x474c7f554fa87c1f5eab0e,3,41),(0xb08a37d1b1d5e97ab38b7c,13,14),(0x38096cf84bc487579a1f60,13,18),(0x3a4989c3cf8486b6bbab4,13,39),(0x9779c78dbcf43783f6e64,14,14),(0x17d49acfda6b0c9c5b152c,14,16),(0x1e57cbe23d34fc216f3c8c,14,31),(0x515da70795d91cacd5486,14,39),(0x244cfe7544ca4a7f7dc892,15,46),(0x1d0b657a035b14d80bcf22,15,48),(0xd968f002f3d1e4b7a464,16,17),(0x19e5d85ae76f3b741c107c,16,48),(0x2e04fc977602d251b67e80,17,35),(0x620a0be8074012d773cce2,17,43),(0x3ce364569d41f325be1fe,17,57),(0x1c81f44a1a19f6480cb710,18,33),(0x173d24324d028bf9b5dcc,18,57),(0x2c6ded7d3776c095a67b16,19,43),(0x149119b19b1287a18dc178,19,57),(0x3ea0163bd073824668140,20,39),(0x1962e7443c4cea3af438c8,20,55),(0xaf0332dccffa1f65e543d4,20,60),(0x81ffca2321e67fe01d88,21,39),(0x4a957cf470f4cf3984304,24,39),(0x4f654ae7f9e06df511790,24,41),(0x1999c44a59948bac283e16,24,55),(0x36876ca6fb5900ec224e90,26,26),(0x19f20854d493a5b1ce2700,26,35),(0x1d1627b907a1718cafb530,26,49),(0x34d935c1906403ac26c9c,27,29),(0x9e7dfdaf4e49545870388,27,39),(0x4662e950ce8ff290fbb660,27,55),(0xfb1bb262fc8fce7d3e544,28,29),(0x43f1204c90939bbc02b110,29,29),(0x229b96c0f2c634bc904038,29,32),(0x99ece23956aac00383e2a,29,39),(0x2254ea3098695f55002650,29,46),(0x7131343062cc18f3927f6,29,53),(0x675b11626d1def4471c0b0,29,55),(0x7172b6eac3a6783b6e9134,31,53),(0x36f17a7508b459f758c48,32,46),(0x2f9bb343480657b63cfe6,33,40),(0x5e6447305eeef5bb983d5a,33,46),(0x13657421efd42b90090a5,38,39),(0x66494c91ffc6493ac6b1,38,44),(0x1f7c9d65e7d5f54ed6d9f4,38,46),(0x67d4fdccf8a2819bbca60,38,48),(0x1ef5f73b6a923e957c4c6f,38,49),(0x14e834ad0e1c57bd05b2bb,38,55),(0x34e6b2bf85538b15791c22,38,60),(0x7f0539c6a1e4bba877e5,39,39),(0x89a92c61ea06b30933694,39,57),(0x6c8172bf3406dd8a937f7,39,59),(0x73f144e99480e289f29c6,40,48),(0x3648ce06f5286a99fb1a6,40,54),(0x230278a2718c27fb6a449,41,46),(0x1c649ba43347d32f1f3aef,41,55),(0xf9980e2944bcfea83c029,41,60),(0x1bdd20bf5af349565e6bb,42,46),(0x2348b36e5774c3ac2bec05,42,48),(0x776cd6a69096ac0156c4e,42,54),(0x1e1e69fcbf6d69274503e3,42,55),(0x1dbc543c6b955770e9ed7c,42,57),(0x3a36a030497da430fa9614,43,57)]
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
theorem conclusion : AffineWireTree.Solves t8055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8055

namespace W113Vega13.C00.N8057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,93978,0x1000110120100,[.raw 2 0x1fd77df 17 0x13d013b013301300224020b013c020304]⟩,⟨2,44608,0x1001101110002,[.raw 2 0x1f5d5ff 25 0x193a19391e381e371e32012a0a240a170c1455130130020304]⟩,⟨2,17474,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x1340133012c060130020304]⟩,⟨2,37065,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x26c9a,0x110101020001,[.raw 2 0x35ddffd 8 0x13a02013d020104]⟩,⟨2,0x27e42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,54749,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,21513,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x23ae3,0x111001020011,[.raw 2 0x357dff5 8 0x13c02013d022404]⟩,⟨2,17166,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053c053a0a390f37052e01270a230421041f04101915]⟩,⟨2,15186,0x110010001112,[.raw 2 0x35f7f57 25 0x130020304193a19391e381e371e32012a0a240a170c145513]⟩,⟨2,30047,0x110020000111,[.raw 2 0x35fffd5 12 0x1300201340133012c020308]⟩,⟨2,5746,0x110020001111,[.raw 2 0x35fff55 12 0x13002030401340133012c06]⟩,⟨2,35877,0x110010000211,[.raw 2 0x35f7ff5 31 0x130020a392337053605353734233102270c210e1d1e18061408110e0e7d1b]⟩,⟨2,48306,0x110010001211,[.raw 2 0x35f7f75 21 0x1300203040a3b0537021d021802140211020e0f0f]⟩,⟨2,13344,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,88361,0x110110200110,[.raw 2 0x35d7fd7 33 0x323919374b33019630192e192b012a022902270a201e1e0a1d0a1401af1b013102]⟩,⟨2,8163,0x1001010211011,[.raw 2 0x1f77d75 25 0x12d0203020106323b323a32373230322e012a04270a207d11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8057.length) := [(2805,0,0),(7356,0,1),(7207,0,2),(7403,0,3),(6019,0,4),(7504,0,5),(7207,0,6),(7144,0,7),(7529,0,8),(7382,0,9),(7539,0,10),(7708,0,11),(7136,0,12),(2519,1,1),(8179,1,2),(6999,1,3),(6909,1,4),(7150,1,5),(6331,1,6),(7862,1,7),(6801,1,8),(6844,1,9),(5969,1,10),(6444,1,11),(7080,1,12),(0x136115,1,48),(0x11a349,1,57),(3019,2,2),(6910,2,3),(7852,2,4),(7125,2,5),(6984,2,6),(6177,2,7),(7047,2,8),(7088,2,9),(7534,2,10),(7237,2,11),(6563,2,12),(3436,3,3),(7348,3,4),(6934,3,5),(6938,3,6),(6978,3,7),(6927,3,8),(6945,3,9),(6954,3,10),(6941,3,11),(6952,3,12),(0x40021,3,33),(0x33e1a,3,47),(0xefd77,3,54),(0xfcbe9,3,56),(71209,3,58),(0x32e8a,3,59),(2879,4,4),(7203,4,5),(7398,4,6),(7665,4,7),(7418,4,8),(7217,4,9),(7060,4,10),(7115,4,11),(7377,4,12),(3410,5,5),(7215,5,6),(7140,5,7),(6802,5,8),(6977,5,9),(6799,5,10),(6660,5,11),(7178,5,12),(3167,6,6),(6973,6,7),(6904,6,8),(6941,6,9),(6986,6,10),(7261,6,11),(6725,6,12),(2835,7,7),(6901,7,8),(7126,7,9),(8035,7,10),(7710,7,11),(6922,7,12),(3187,8,8),(7064,8,9),(6852,8,10),(7235,8,11),(7567,8,12),(3459,9,9),(6857,9,10),(6754,9,11),(6878,9,12),(3004,10,10),(6481,10,11),(7275,10,12),(3116,11,11),(6918,11,12),(3063,12,12),(0x389fb,13,36),(73642,16,48),(0x3bb6c,19,48),(12120,20,39),(0x2d3f7,20,43),(0x2687c,20,48),(0x1b408,20,55),(0x49f55,23,55),(41291,24,39),(0x7dd06,24,55),(0x4c962,24,57),(0x39a56,25,57),(30735,29,39),(0x6d841,29,55),(0x9911c,29,58),(0x39141,30,55),(7637,31,39),(16947,31,57),(0x12b812,32,36),(7937,32,39),(0x3181d,32,46),(0x2a97d,32,48),(0x405de,32,49),(0x27e92,32,55),(0x3951f,32,56),(32502,33,39),(0x448f5,33,48),(0xc2cec,35,46),(0x30e600,36,54),(0x32453,36,55),(0x1ea99,36,60),(0x1c95db,36,61),(1354,39,39),(5805,39,48),(29052,39,57),(75875,39,59),(17262,42,48),(69960,43,46),(45021,43,55),(0x178838,43,57),(0xac371,44,57),(33265,45,52),(0x9d9df,45,59),(0x1b10f,46,46),(0x488c4,46,48),(0x3ca0d,46,61),(0x53993,48,54),(0x7b156,48,59),(0xb5eae,49,61),(0x4497b,51,52),(0x2e1ff,51,55),(56446,51,57),(54141,51,61),(0x1e0b5,54,56),(62008,55,55),(0x119ecc,55,57),(0x48ab3,55,59),(0x14f77f,56,57),(0x20ce8,56,58),(44965,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(723,![8,-40,32,0,-16,-6,1,22,1,-6,-18,-21,8]),(89,![5,-40,-30,0,0,-18,6,10,30,-13,25,26,-8]),(1887,![5,32,-15,0,5,-5,16,-40,3,1,35,4,2]),(532,![4,20,-14,0,-5,-7,17,24,40,-11,-2,-33,-36]),(300,![18,30,9,0,-4,-20,36,17,-22,3,-24,-17,40])]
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
theorem conclusion : AffineWireTree.Solves t8057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8057

namespace W113Vega13.C00.N8058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x31896e3aeb01385bb0eb2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2945aaa0c7e0db7934f7d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x148916193fb009db6fb836,0x111001020011,[.raw 2 0x357dff5 12 0x13c02013401330130020308]⟩,⟨2,0x111964d4a6d6f8182fe8a,0x111001021011,[.raw 2 0x357df75 12 0x13c02030401340133013006]⟩,⟨2,0xce01a57d7fefa49eee48,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013401330130020308]⟩,⟨2,0x3d8dba883b0631eae8e66,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401340133013006]⟩,⟨2,0xadc728f4d2f962b4c3b1a,0x110101000112,[.raw 2 0x35ddfd7 27 0xf3d053b0a39053705350530052e0221041b040e1e15012d020304]⟩,⟨2,0x82da712a2909adf114062,0x110101001112,[.raw 2 0x35ddf57 29 0x193d0a3905371e35053001270821021f021d081a020e14033c19012d02]⟩,⟨2,0x29535ae9cffb0ca8c1732,0x1000110120100,[.raw 2 0x1fd77df 12 0x1340133013006013c020304]⟩,⟨2,0xd8317218a044f642c8638,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x67ad40f8500fafaf214f0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x2a59438445d58ff7b3e14,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf83e27315dc693363b7e,0x110020000111,[.raw 2 0x35fffd5 12 0x1300201340133012c020308]⟩,⟨2,0x21bc5b67ac9ba1614dd78,0x110010000112,[.raw 2 0x35f7fd7 21 0x130020539053505320531021d0417021402121411]⟩,⟨2,0xb955100d37a0706fb447c,0x110101001012,[.raw 2 0x35ddf77 40 0x13d0203046e3b01963a02bb376e36373502ca3003812d062a01a41a01aa182c11260f7e0e07891b]⟩,⟨2,0x1e6d5acdfbeeef68396e2,0x1110201000011,[.raw 2 0x15fdff5 19 0x13d020c0405370530021e021d06180a030a0d]⟩,⟨2,0xd39964304fc2aa53d81f0,0x1110010000112,[.raw 2 0x15f7fd7 29 0x130020c04053d05391937052e041f041d04180417021402121e031e17]⟩,⟨2,0xb37abad2007c36ab791fc,0x1001210110100,[.raw 2 0x1f775df 22 0x4b3c4b3b19334b30032a02296e1801e10f013d020304]⟩,⟨2,0x614521b99930cc5255040,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x24e450b97a3cee5412298,0x110021000111,[.raw 2 0x35fdfd5 12 0x1340130012c060133020304]⟩,⟨2,0x8469a19818a3b7825fb2c,0x110101200100,[.raw 2 0x35ddfdf 25 0x323b323a32373230322e012a04270a207d11012d0203020106]⟩,⟨2,0xcbcee43f7abcf227759bc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8058.length) := [(0x49020bdef4a37d85e8d7a,3,38),(0x4e858c54316f4f7578ec8,3,39),(0x99aa9c6090b2a0f97a944,3,40),(0x107b80489b40229fef7684,3,41),(0x149857c2b1fe9cea31a3a4,13,13),(0x145e3f9e1abaa9d8d20594,13,47),(0x15c5e10dd08d08fc89463a,13,54),(0x119243f214b2ec64837ca4,14,14),(0x52a30a30d867395488634,14,39),(0x874fcbf7b8b5ac5d65974,15,43),(0xb7e5bcb302c2b2b91a628,16,43),(0x59aa6696026250ddfc31c,16,57),(0x7f4ce89713ede1a6193e,17,46),(0x707b0450c46acf6923c,18,32),(0xf18530b7527031530f400,18,48),(0xbb7be7c7b72f3e718733e,18,52),(0x5e6e01b9793b235962b0c,19,52),(0x231e904b36665f964f7bb2,19,57),(0x2c94851383c1435c00d50,20,20),(0x3b752c025b4a399d8ac4,20,25),(0x802b56480847968386214,20,30),(0xb6971543fcc0067dee24,21,24),(0xba9d0141ef0137a6e90c,22,33),(0xc9c1dd5a66dd9ccb5ecde,22,48),(0x51b4f41aae702d573e77a,22,60),(0x224962bda4f657a8cf86d2,23,55),(0x11307fd437f1a1baba05c0,24,24),(0xea9b043cca768afdbbe0,24,30),(0x201092807a5002c754cde,24,39),(0x26f2d99b00ce54903e30a,24,40),(0x56479786b6cba4284897e,24,42),(0x100361e58572e7e504937a,24,59),(0x364db90d125898e6a3b90,25,29),(0x26c732c97d586bf45c06d2,25,55),(0x85193caecafb3f2e35b2,26,39),(0xd1ac8fd60de5ec31a9010,26,46),(0x13de3951ef1497b176bb4,26,54),(0x652327cf8f2ea9c4ff787c,27,61),(0x1938d748c6a4311622d06,29,39),(0x89fe70b1e208faa93ef32,29,49),(0x136278696804e75f5978c8,29,55),(0x27d73e986fd1a46619524,29,61),(0xca7bd050c1af63093ea18,30,54),(0x121a1ce9ee48619f81fca,31,39),(0xb636b8c46b3cdd55e4562,32,43),(0x6002ab9f4abe7f6182f612,32,46),(0x2eff5f9d16e95eb34d4c6,32,57),(0x2887f1b949d3d47867a34,33,39),(0x1ef25f0a0f385e5578ebc6,33,46),(0x322f219f16b0c68f7e752c,33,49),(0x6335752c092880df956412,33,61),(0x5f009b94f35632b15524a,36,38),(0xbbb9c42df1bc349948f6,36,40),(0x229777feb00aece7028db,38,46),(0x90d63a9e9e258996f7e8f,38,51),(0xe76d00ae39b0f7384fb14,38,61),(0x2ac4f96f907ab90dde70,39,39),(0x207558f30ddaaec8569cd,39,44),(0xadd6fe6d3cef8bf50c294,39,55),(0x23aaa2b8bc553e016f25f,40,48),(0x10b86c5f0612f8c137e58,40,52),(0x1836ca2ec86678e181f80,41,54),(0xe3e83e6af4fbdddc1969c,41,55),(0x5095abe6f8f9de1505154,41,57),(0xaed72eb539f4ba79f98e0,41,61),(0xeb95d9c794e83d08eebac,42,48),(0x601ed991a7c473d9633e1,42,52),(0x356eaf55fa6adc7ea3dc2,42,57),(0xeccda67fd96371adb5355,43,46),(0x116a03fb9f777e4ff05334,43,54)]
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
theorem conclusion : AffineWireTree.Solves t8058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8058

namespace W113Vega13.C00.N8060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e9ec5155b1091bcf3b425e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4b81193ce5005eb4743a70c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4ab37625e0a186fc07c034,0x110021000111,[.raw 2 0x35fdfd5 12 0x130020604013b0134013306]⟩,⟨2,0x32acd49c6308f9ed3b9e1cc,0x110010000112,[.raw 2 0x35f7fd7 21 0x130020539053505320531021d0417021402121411]⟩,⟨2,0x1a36510dd47647480890b32,0x210010000111,[.raw 2 0x3df7fd5 39 0x1300201fa3c03f43b02c538643703f43401fa3301e13103db2b03281d2703263c1d3c1906a01b]⟩,⟨2,0xe8fb077055606c9bc22a58,0x210010001111,[.raw 2 0x3df7f55 25 0x13b0134013006323c323832373233322b042701260a137d11]⟩,⟨2,0x51146f278418ef5025ea6fc,0x110101001112,[.raw 2 0x35ddf57 37 0x6e3c01a53b03b83901dc3703d63537300a27022101901f421d0c160c132c0e05ee1b012d02]⟩,⟨2,0x329bc3ed82157cb43b15382,0x1001010110002,[.raw 2 0x1f775ff 37 0x12d026e3c01a53b03b83901dc3703d63537300a27022101901f421d0c160c132c0e05ee1b]⟩,⟨2,0x3baa100003b2a0580e20e24,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b02340133013008012c02]⟩,⟨2,0x1d9e2ee70406f3783b2f57a,0x1110001020011,[.raw 2 0x15fdff5 19 0x13c02053b0a3705300221041e021d0c18140f]⟩,⟨2,0x179f042fae9e4257a9f46ee,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x55115ef0eb62ab1e057d8f2,0x1110001010012,[.raw 2 0x15fddf7 29 0x13c02143b0a390a3823370a350532143001272824041f0e1804161919]⟩,⟨2,0x1d3b1f0bd4b3c46cf61c3f8,0x1001010211001,[.raw 2 0x1f77d7d 34 0x13b0134012d064b3c03a93a058a3904bf3704bf300c2a2b275a203c1e3c1d06eb15]⟩,⟨2,0xc8aa9ca835c0f1a27df12,0x1110121100,[.raw 2 0x3f5775f 19 0x53b0a3705300221041e021d0c18140f013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8060.length) := [(0x4338942e536025f8a62358,3,40),(0xfc3d8a2fdef957520c32a,3,41),(0x238ae482b4f8a334ea7050,13,39),(0x6c253b772c8e229f50c6e6,13,60),(0xee88c50eea8b0fb8b2eec,14,14),(0x1385129d60f3f3800194b6c,14,39),(0xc5447e639a23ba978b96294,14,59),(0x268a53ddc0542dece4b8e5c,15,57),(0x60fe4e79ddf1c8ac6442ec,16,20),(0x29f4b1c09a7449ba497beb6,16,54),(0x76c228dd5b807daddb6ebfa,16,57),(0x2d5835434e741760e8c2b0c,17,29),(0x237112f5b716a241b135d22,17,43),(0x1b73759ca3ce123482fe804,18,24),(0x2a1571b698a87202720da90,18,55),(0xe25e09c8e586c0b95abf71c,18,57),(0x27ad8cb0e584346fde14d08,20,25),(0x422e182129cd6c8ba631648,20,31),(0xdabebece64fa20d11401af4,20,36),(0x6054a32facc1bd5234756c,20,39),(0x151342cd9fce3be812409d4,21,51),(0xfebb001c5ec244d7363d64,22,24),(0x237112f5b716a241b135d22,22,43),(0x25ff2320197d46f1378afc,24,24),(0x70c42434c2b8751fa9d392,24,38),(0x10801943fca442d6c76e522,24,39),(0x42296c15ba1449fcc8a3e,24,40),(0x4b79db309f6716ca6adcfc,24,42),(0x6720b62cb6c5bce74fbcca2,24,46),(0x2b021b3c75b8e6168dbb746,24,53),(0x39b585b8aed8e62a0da90,25,39),(0x8fb553bb98d7d06dbf25928,26,46),(0x1579fd45e5d7bb52333a70c,26,59),(0x8e51a689ed2f6f0b4a9b7c,27,55),(0x3f0ea574db4e382155fd9f4,28,59),(0x29863a1bb4f998540458e7c,29,31),(0xdd4d461a4357c1963e3ea0,29,33),(0xaf87050d42d86182a4a782,29,39),(0x1afc8e8110b6686e16897ee,29,43),(0x90de1ce044a706c1e87c642,29,53),(0x198aa18134894bb1f1070e4,29,56),(0x4a1103cfe5315e9d577d3b4,30,46),(0x751c7dced10c8c9f665ff34,30,55),(0x650ce6e321f8ac4c4bcd8f8,31,31),(0x8d2c2eb8fc7971b1dbe662,31,55),(0x1b78ad68fcddb37dc7b4820,31,58),(0x1542d76c09db5a916de4544,32,39),(0x6a0178cc7b7a4f56b5df0d2,32,43),(0x473fda212f3661218e9c34e,32,46),(0x21b93ed07dd0c73b4a86d8,33,39),(0xb9387d44902748444f80236,33,46),(0x57438b81a391425fd4147dc,33,56),(0x6233585c3830b5b0ff4510,33,59),(0x759ea65462fe8b33a7362fa,36,38),(0x1c31b98e0f81be1483620ee,36,40),(0x151f2a217b1fbff548ee198,36,41),(0x6d104c9654bd0428fec380,38,46),(0x1a52d5b50638a3bd4ae8689,38,50),(0x536242e64b8ad99e162ad8,38,53),(0x1a331dfc0b61759d10fcf2f,38,55),(0x4737a37cd0ba40c2c68d79,38,56),(0x273ba049259fc18bbea8242,38,59),(0xb2005bc619551112441fe,39,39),(0x12d5c03c5e866cdc59fe508,39,48),(0x8b3396743c02c8983dd9e8,39,55),(0x2559bb12f050c37e03e01a,40,54),(0xae43b7469d983e3877e367,40,55),(0x343301cf4d760c1cf6cad3,40,57),(0x15630da24989bf2376444bd,40,59),(0x345baa706721973f35b9980,41,55),(0xd5e8ae5df0dd50dbaa0369,41,57),(0xac071604e17c08df03cbea,41,59),(0x5672dd84da72ae73a9e32d,41,60),(0x130e6d23854cca5feec3bb7,42,48),(0x1a5ae9531b675f3c2aafd8,42,55),(0x481bb70c0c6ee1c1ee418a,42,57),(0x404ae65a6f8bd0e42078e5,42,59)]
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
theorem conclusion : AffineWireTree.Solves t8060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8060

namespace W113Vega13.C00.N8061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc7d3710177b0ea3b0c2d60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x565ec6e3d4928449c5d548,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b02340133013008012c02]⟩,⟨2,0x13485fd115cbc783c737ac,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006013b020604]⟩,⟨2,0x1c5fb270cc8d027205ae84,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x19b43545c484818d8d1814,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02053b053a0a390f370530282e03271424142316210e194117]⟩,⟨2,0x89752f4aeac5be583976ec,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x77e2a0ec68518671b227f0,0x110201010001,[.raw 2 0x35fddfd 34 0x13a0201823c4b3b019b39373804275a24021f20190a180a160c1402101e0e01eb1b]⟩,⟨2,0x1be689c348a9f9db7a0a50,0x110020001111,[.raw 2 0x35fff55 12 0x13b01340130060133020604]⟩,⟨2,0x13bbb174804356c5e11a98,0x110010000112,[.raw 2 0x35f7fd7 21 0x130020539053505320531021d0417021402121411]⟩,⟨2,0x1571ebd3e9929dbd006838,0x110010001112,[.raw 2 0x35f7f57 30 0x13b013401300619393c383c3719363c32022a46240a1d14170e1401aa15]⟩,⟨2,0x1f3f3aaf20ff39154bbb88,0x1001210101110,[.raw 2 0x1f77757 34 0x1823c4b3b019b39373804275a24021f20190a180a160c1402101e0e01eb1b013a02]⟩,⟨2,0xa3bdaf8af93e9e02a04dc,0x1110010000112,[.raw 2 0x15f7fd7 29 0x130020c040f3c053b0a390f371431052e0a240220041f081d06172817]⟩,⟨2,0x3bc4e30581937ba3c5df4c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x27920a16c824b5ce73ac58,0x1001010100112,[.raw 2 0x1f777d7 35 0x233c0a3b233914382d323c3001270a240a1906160214040e0a0c3c1b013b013a013406]⟩,⟨2,0x205733e4a8913a0736fb54,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8061.length) := [(0xa4a9c0d6e35b2e8f9280,3,40),(0x1357aef367bfc7ae524a0,3,41),(0x2b494e59438ce8fb4236b38,12,13),(0xba705dc1a906d0ec919aa8,12,14),(0xa5cd8c505959e86c03228,13,39),(0xd0300f23f06be062071700,13,56),(0x8d8f439f31600700dd6fec,13,59),(0x6e472d2539d06d9b988d0,14,14),(0x130378a83d297607890948,14,39),(0xd442fa98a4e3b3d21b07b0,14,59),(0x22caaacc2dd3cb2f442590,15,57),(0x35de4d821ea8356a5d394c,16,48),(0x3036075b1d7716154dbd08,16,54),(0x44c8434dcf69788b91d90,17,49),(0x24c085d0da4142e13ae834,18,48),(0xb12ac8a334f06a216cd10,18,54),(0xd03597740890d06fd71f0,18,59),(0x6cd0743e415bfb9c42ed28,19,57),(0x1a11384cd8f8bed39ac5b8,20,31),(0xf461a6489ba47973574820,20,36),(0x759e98ec5d4e4e8eae9f8,20,39),(0x5fdd8ae0cb5c2cb8072c30,20,52),(0xb466a94b95beda49fef67c,22,48),(0xa100026d1a5a72b60ef264,23,58),(0x3653ba89ceca2f4f0fc218,24,39),(0x6754d7977318795758194,24,40),(0x5925d03aa84d75acd0810c,24,46),(0x190d2558ac3abc6b74754,24,55),(0x209136ed26f1efd24668a0,25,25),(0x2bd732e057c683e5007768,25,51),(0x1015dd8bf0e169b1990d988,26,57),(0x4ca69a234c5b9ef206a934,26,59),(0xd9888c0c6505c54df81d30,29,36),(0x71c62d171daae897332c2,29,39),(0x731afee79a4175beb3c48,29,58),(0xcd55f740ce9f2ac2409b4,31,54),(0xaf22877ca49a915dc53088,31,58),(0x981defe36e01bcbcf3580,32,43),(0x6947e17f9d5ee67c5360a8,32,46),(0x91917dcb93cb3fcc82a348,32,57),(0x2c91c427595d2374839d14,32,60),(0x8ede6f731f91d598f86b18,33,36),(0x20fcdffc984fc6e8470d1a,33,39),(0xbd30faf14520605ab1c498,33,53),(0xedf9de712441d3375190c0,33,56),(0x2aefbcfa61f33fc4cd0bb0,33,57),(0x71ff59dde591bae4391e34,33,59),(0xb1b5dabe6ffe8203c0eadc,36,38),(0xf77febb77aada6ed020c,38,39),(0x19271b817f72adfe32c172,38,46),(0x567d859fa40eac3368bce0,38,50),(0x11298852b6ea77a0bb304,38,51),(0x7713ff6e153b7009e3a90,38,55),(0x1f4b89d24d112c9be3bce0,38,57),(0x4e1315fdfdf5810cb21276,38,59),(0x349fb5b7e8996e3efa086,39,39),(0x2c1d5614b77157fc5fc65d,39,48),(0x306f35e7703bed26019a74,39,55),(0x11e377f50959ffc1fe281,39,59),(0xefd220faa2b05557061ac,40,54),(0x7f216f6e3af853edcc5ae,40,55),(0x362ad043afd90548c89ce,40,57),(0x1d44c6082a5d1c218c0c76,40,59),(0x7feeb9431e7e7dd320bd2,41,52),(0x35e2f8c9a1e5f966210dc8,41,55),(0x19ca9c280846b1b34368fc,41,57),(0x1b0e3123712453f5d2d42e,42,48),(0xc62acbd7038127bbdfb28,42,52),(0x110323adc1dbd105d8b8b50,43,43),(0x15eca8dcb9aac24838f49a0,43,46),(0x53b643398352f60b6e99d0,43,50),(0xf4838b829d777fc8528aa8,43,54),(0x657b71ba98729ed0880284,45,45),(0x2aadca00b3e347459cb640,51,51),(0x45e0251109cd8aef3b8e42,53,53),(0x99f7ffa2e8d159fec821d8,54,60),(0xda60f1502add5d74d18fd8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8061

namespace W113Vega13.C00.N8062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x52f47463cf51e6ee2c40,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x2a8f4908566f77e6030,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x206171dc4bb6a4aaa3b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d66dfb7cf4a032ed848,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x51514ef9b053a5b7dce,0x1001010211001,[.raw 2 0x1f77d7d 28 0x12d0203045a396e376e302d2f012a0727282412200a1e121d018715]⟩,⟨2,0x1e8f69acd2d6cdf944cc,0x110010000112,[.raw 2 0x35f7fd7 21 0x130020539053505320531021d0417021402121411]⟩,⟨2,0x38a8e8a2bfd95de16aa,0x1110010000112,[.raw 2 0x15f7fd7 29 0x130020c040a3a0539193705350a2e0a24021f081d021808171e032317]⟩,⟨2,0x9170d216691ea6166d4,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401340133013006]⟩,⟨2,0x328bf2b37cc5b7959184,0x110101010201,[.raw 2 0x35dddfd 27 0xa3705350a3414300f2f02210420041d021b0618020e1e17013a02]⟩,⟨2,0x9f4bef75c0ac112a64c,0x1001010201110,[.raw 2 0x1f77f57 39 0x13a02058a3702c53002c52f06b92e01af2d072a21291428058a24028e2101c82001c8190cf219]⟩,⟨2,0x2b2dd8d2b900da1eaf9e,0x1001010101210,[.raw 2 0x1f77777 27 0x13a020a3705350a3414300f2f02210420041d021b0618020e1e17]⟩,⟨2,0xf1a9de140c802cc514c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x10e7b4a468935d610a4e,0x112101010001,[.raw 2 0x35dddfd 19 0x5370a350533052e041d0218040d0f0f013a02]⟩,⟨2,0x15fa793caee3d1aed498,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x14c4ab190c803bf36b2c,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0xbcceae4734343437528,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x4c987908755a2bf4b12,0x110101200110,[.raw 2 0x35ddfd7 28 0x5a396e376e302d2f012a0727282412200a1e121d018715012d020304]⟩,⟨2,0x455e7f592c035b11f24,0x1010101112,[.raw 2 0x3f77757 29 0x2d3a0539193705350f300a2e142d0a240a1f081d02181e032319012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8062.length) := [(0x23f4c8d13c4f3a708f3c,3,38),(0x230f2f99bf97c17a1b60,3,40),(0xb561a6eb40926b2c5fa,3,42),(0x264acb0b36b79649308,13,39),(0x54238990337138af7792,13,47),(0x1563119fb6fd6a612180,13,49),(0xa27fed7d89f65468666a,13,56),(0x6bd7da1b63424ad812,13,58),(0xa96ea6f2812e9bf979c,14,39),(0x2398f556912f3b3b76a4,14,48),(0x63e16f01a4351e3b4932,15,47),(0x9af7f56cd7d7d94b5cc0,15,49),(0x1fddd27224970658f2ec,16,24),(0x7521df15324b4fec007e,16,48),(0x19f51658398a8f90d06e,16,54),(0x1d2abcaf51030493f984,17,49),(0x3a01ee2e56b3de21598,18,48),(0xb621d98c3e628f6caf98,20,36),(0x3fc8f36284252aa5eee,20,39),(0x6c787cac367936978d0,20,51),(0x4003775ecf5ad0f3bd1c,22,48),(0x8043b75a7d9dc539f128,23,36),(0x2fe49420dcb6720a965e,23,55),(0x5dff10bd6cce2d692484,24,36),(0x3ce7da168ddb62382a4,24,39),(0x20fabef7888899a9a26e,24,57),(0xe8e3455192f21926726,25,47),(0x12c863494aad9a131928,25,52),(0x2613bf54b33e18e2f73c,25,54),(0xa791d569059c255df9a,25,55),(0x3a0c32d2cd3cb6805d0c,26,47),(0x500945260f44ccac9948,27,36),(0x4eafd047d951aabc9bc,29,29),(0xc6db8eaeb4a980fcc9c,29,32),(0x6ca725e01388ec88972,29,39),(0x538700fbb417acc9f960,29,43),(0x7d890841731784cd636,29,51),(0x621d5b5210120a234552,29,52),(0xf6e99dcaaaeb2767ec4,30,47),(0x1c59e9c1cf18fe8722b2,31,47),(0x15f582034054ac301677c,32,36),(0x20c7e0b8a2b6bc2338ee,32,55),(0x53b16a73d195ccb24ce4,32,56),(0x179fa1753e31c16eabd84,33,36),(0x14a755adabe0c1442660,33,46),(0x6d0a2efdc81fd42f0926,33,47),(0x475c5320c5f21e6530e0,36,38),(0x1009d3a4db8b51667e35,38,44),(0x286f7106033ef53d7fe8,38,46),(0xa7fe4fd847759e24d18,38,55),(0x149f07e0d5de1f9caba2,38,58),(0x17770e3038ed98afb46,39,48),(0x47113dd614dee1cde51,39,54),(0x33d377ce56efa105638,39,58),(0x2fd35b279b37bac4f28,40,47),(0x4f24e94a8d5ad1b2f1e,40,48),(0x48c310984ec3fb68638,40,54),(0xd853d16897d4cfe85b0,40,55),(0xf74b319cf0b22ff35f,41,47),(0x76b8bb7cddaca65132c,41,55),(0x6f04442447e91e70ed8,42,48),(0x9e4c095dc107d7b8bea,42,55),(0xc50447984cf153473fcf,43,46),(0x36db92369d3af768e3e,43,49),(0x15625a7927a790eabf4ce,43,57),(0x103cda3ff9cfb211da27,44,53),(0x825dd9229a4fb5516924,46,48),(0x75e44dc7def809ac979d,48,53),(0x135ce54ac84f80e20bdb8,51,51),(0x17bf252d981c3026d3c,51,54),(0xb2a39cc4eadc55931294,51,57),(0x2d9abe8d2377c9bd59d9,56,57),(0x653a866f5e36e7f145c5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8062

namespace W113Vega13.C00.N8065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2b036762eb62cf1ea8848,0x1201001010011,[.raw 2 0x1f7ddf5 27 0x13b020a39053323302d2e052d01280a24101e0e18020f14035517]⟩,⟨2,0x1f0afc07d3fe246d2d6e,0x1200100110100,[.raw 2 0x1fdf5df 16 0x13b013401330130012e0a012c020304]⟩,⟨2,0x13d64e731f28b6ce814ca,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x44a28be33a156803d848,0x210110101100,[.raw 2 0x3dd775f 27 0xa39053323302d2e052d01280a24101e0e18020f14035517013b02]⟩,⟨2,0x1a81b79c603bf0c3ab14,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d0205370f2e01270a240a23082104190a011911]⟩,⟨2,0x1e81229d6b9f34ed38414,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x2d99220651fea74d3bdd8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x26837e5d23acc221628c,0x210110100100,[.raw 2 0x3dd77df 35 0x1e139193701e13405a33305bc3003c22e082a022732245a20501e078417013b020304]⟩,⟨2,0xb14fd0983ac91fa42e22,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053a0537053202210217041402120f0f]⟩,⟨2,0x30d3c19ad1061ec862d8,0x210010001111,[.raw 2 0x3df7f55 27 0x130020304323b1938193732331932192f322b012904270a207d15]⟩,⟨2,0x61a5f0dd0ac9815212b6,0x110101201110,[.raw 2 0x35ddf57 21 0x5370f2e01270a240a23082104190a011911012d02]⟩,⟨2,0x7edd9e6c5d0e1246aba6,0x110101200110,[.raw 2 0x35ddfd7 33 0xa3b1e370f361e343730192e052b0327282402200e1d0a191401371b012d020304]⟩,⟨2,0x45c2b9dd119604a0425e,0x1101001010012,[.raw 2 0x177ddf7 30 0x13b0223395a371e363c301e2e012801be24161f181818160c1446037819]⟩,⟨2,0x10f45a837aee68918a52,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0xec99d05acc91984ff94,0x10110100102,[.raw 2 0x3dd77df 31 0x5390f370536053505331430052e1e2402180217021504141419013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8065.length) := [(0x8361ddcc1346a7d12276,1,38),(0x11d252979223b8bd8d258,1,39),(0x16c405174edd475b454a,1,40),(0x1423d3b83a0223c1839b7e,1,53),(0x1a131ee36aa440bd21db8,3,21),(0x11a99a143e4bea4e6fc94,3,22),(0x535d0721f9660b17c944,3,32),(0xc5940c41024deff1a75c,3,38),(0xabd4369ac582ff24971e,3,40),(0x603a2c0f57773e5e97fe,3,42),(0xde5e9ae369cdebaaa5d8c,4,46),(0x3b1ab5ad31fc738b498f0,13,54),(0x23b6e6b2e091bcd3df89c,13,55),(0x1682fcc0dcad59b88cd0a,13,58),(0x68f033c036c6d04fdf60,14,20),(0xec0209d143ce57f868ac,15,36),(0x24adfeaf39e45288ac76e,16,48),(0x193d062ce15b6e2c0faae,16,51),(0x291706b431df6675570b6,16,54),(0x9f39981469d70b3860c2,19,48),(0x221dd8bb197fb3eada8bc,20,20),(0x2ad7eb352b851b670c05c,20,24),(0x14972f00f793bfec8d85c,20,33),(0x33c4aab07979fef8487cc,20,52),(0x9ee5cb0c57c1fd118140,20,55),(0xb0225ad6fe7e6651b56f6,20,59),(0x3062ae8ae6b6879cdae98,22,48),(0x698e390ef06c038ba818,24,29),(0x6cfba716193b27778e620,24,36),(0x70bb701a9ae4cc6ce288c,24,46),(0x411babe53d8161af5db7a,24,52),(0x1d9f125cc0f637e125c14,24,53),(0x5717abc70181c1b8a8096,24,55),(0x31abcc2960027004ee4a4,24,58),(0xaff966254faaacbc194e,24,59),(0x7d9f3a3abfb070fa1f884,25,35),(0x45eca29014d6cf4ae9006,25,46),(0x4a0dac8168661d42b8a66,25,51),(0x104a9e2d40ae3903922d8,25,55),(0x609be3e4100072056b02,26,54),(0x18d930b4752e59e58048,26,55),(0x626d0e85f1a8d48451ac,26,58),(0x41ab9d6fb0f594b68d2c,27,55),(0x7417d8ca8333e697c24c,29,29),(0xc7bc8f2b3d0848ffcb2,29,39),(0x58ebc36bb463b013251e4,29,52),(0x34986833c782c30769bfe,29,53),(0x53690dd8daecf2b38f28,29,57),(0x889a8aa51189bcfa4450c,30,36),(0x44fabda2128b1aa810ae,30,55),(0xb158971546c7549d8ea6,31,55),(0x665bb187d690e123a6bc8,32,36),(0x20700751bf3388efabaa,32,39),(0x56734c58e2398432808c2,32,46),(0x364afb936b87c5afc4,33,39),(0x1fb23bc6e6d91a3b055b6,33,46),(0x3ad8bbfcb0c987dcfcc74,33,53),(0x50e7d14b796e5556b6470,34,54),(0x25c7b0390fd74097cb8,36,38),(0x684882c67a665188931ac,36,43),(0x170a1be17d04c189c649,38,55),(0x4ef8ac0c23e4fa6485e,39,39),(0xd1e85e03d66c91643b10,39,44),(0xeb8291aed3a2bd984cc9,39,48),(0x4f1de52423a509374b4e,39,52),(0x8328345c3f6d893eeea1,39,55),(0x28f8de1fe2389fdae39e,40,54),(0xb40df28a24c5b7e37bfb,41,55),(0x537b51d5c68ff9ab8d49,42,48),(0x2a620e4101aaa95ca9e60,43,43),(0x695c4d0291ad2bae2570,43,54),(0x6d543db52029722260a8,48,58),(0x134da3d0023319b47ac8d,51,51),(0x7614fc9bf41a2b1ed33c6,51,54),(0x38bfb87a19817a648a2ce,54,54),(0x10616be828b5e27513b17b,54,59),(0x18ca6151fb62ab19b5908d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8065

namespace W113Vega13.C00.N8067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x9b9f29a8523cd711bbbbb8,0x111021010001,[.raw 2 0x357ddfd 21 0x53b0a390537052b02210218060d0f0f013c020104]⟩,⟨2,0x92de677cc7c2ab9268286,0x111021010011,[.raw 2 0x357ddf5 21 0x53b05370a2c052b02210218060d0a010f11013c02]⟩,⟨2,0x86530119afb49911498934,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c020404012c02]⟩,⟨2,0x16044823a75f7b9b7bdfae2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1211f2e28b1b8c9801cedd6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0xbfeabff101b7784ea78628,0x1000210101110,[.raw 2 0x1ff7757 30 0x13c0201041439053805370a365035052f4b2d052b0326481d041801be17]⟩,⟨2,0x4f916d31a60885ad235d50,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x2f48215b8aff02ec9fa64c,0x111201010001,[.raw 2 0x357ddfd 30 0x1439053805370a365035052f4b2d052b0326481d041801be17013c020104]⟩,⟨2,0x621b24a62b4734e08ac86e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x16a24429a7ec45ded13ef2,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x57222a2d9371a6b0ebbd56,0x1001010211001,[.raw 2 0x1f77d7d 27 0x12d0203040f37053605340f30052f052b01270a24021d14010f15]⟩,⟨2,0x4a3d1edbf2ebb164145264,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x379ba2f4d209f1ce2ee72e,0x210010000111,[.raw 2 0x3df7fd5 34 0x1300201e13a193601af3303a93103db2b01281d27641d141914181412640d05d519]⟩,⟨2,0x2aa30d7b21a44baf1ebfe2,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x4a39e5c66e97a8a9141b8e,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053c05340531041d0217021602120f0f]⟩,⟨2,0x223bb78ba58dfd647aa090,0x1001210110010,[.raw 2 0x1f775f7 8 0x133020104013502]⟩,⟨2,0xc248e74a4bdf8c13ad9c8,0x1201101111000,[.raw 2 0x1f5d57f 34 0x1e13a193601af3303a93103db2b01281d27641d141914181412640d05d519013002]⟩,⟨2,0x2ae05f5ebcff653c22e8fa,0x110101200110,[.raw 2 0x35ddfd7 27 0xf37053605340f30052f052b01270a24021d14010f15012d020304]⟩,⟨2,0x4abaadf974d1dca5c0eb10,0x1001010210011,[.raw 2 0x1f77df5 27 0x12d0201040a37143505340532052f142e01270a230620061e3c15]⟩,⟨2,0x348b6d9ae5c9fb548ba52a,0x1010101102,[.raw 2 0x3f7775f 16 0x13c01370130020902030a012f020104]⟩,⟨2,0x2398e37a8da3ad25bd0844,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13b0132012c020c02010a012b02]⟩,⟨2,0x90d5f8b047b2f8fdfa158,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x27a8f5d3711fe85145fe02,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0x12b8c8a230d01726a6ceac,0x110201001111,[.raw 2 0x35fdf55 8 0x135020104013302]⟩,⟨2,0xc161cfdc57fcb762b156,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401340133013006]⟩,⟨2,0x286ee43efce612f81fd3a,0x1110101011002,[.raw 2 0x15ddd7f 16 0x13a020a04013c01370130020902010a]⟩,⟨2,0x2db9367de400d63e5f9cf6,0x1100101011002,[.raw 2 0x17ddd7f 21 0x13a025037503001290a200a1b0a1a0a1620146911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8067.length) := [(0x5967475f172fa4aacdfb02,3,38),(0xf6f90271656fd917344c14,3,40),(0xeb2ff41ced70a474cca26,3,41),(0xcedd3ef81ab579039d8624,3,42),(0x11be5a13311bfceadfd2cc0,13,13),(0x3cddc9344a8d3c5bc92c40,13,39),(0x188de588e3cb9d3d7e4a85e,13,49),(0xeeec662d836371e46e31f4,13,58),(0x600e3cfc9ef09f5f06f820,14,14),(0x8abb0075c2466d345281c,14,22),(0xcba7d23800e59eb8f8a82,14,39),(0x762d492878a19c86de9a3e,15,43),(0x7bfc92136510d8f4adf168,17,29),(0xa14a5408df2d834a36c00e,17,49),(0xb2390c8f3fcfccbf8b0f10,18,54),(0x81c7bc3f4fc9ff3a31b918,19,24),(0x1a2fad55880be8a4eea5d78,19,43),(0x3ec557647cbc5bd2ae2514,19,54),(0x48f292f5b964a60cfeba0c,20,24),(0x2469d6481bb43e3677b2a2,20,39),(0xc14a5bb916679a5969da6a,20,55),(0x3d22d89b2b3075a6e0bc094,20,60),(0xa7d703fa4152dcbd103244,22,33),(0x110fe6ba3f3c63fa16c4e80,23,55),(0x13fba910e59f00aa346694,24,29),(0x1bb49c9aa08696d97fc366,24,39),(0x160f4180082f6eeb441fe48,24,55),(0x719d04398bf6aa1e2338a,25,39),(0x80a49db743a4b4791ce658,26,26),(0x52de44b3a5085f5f9d3b82,26,49),(0x79fec3d676ab6a3432a90,27,29),(0x7170fb9087654448b0ec5c,27,55),(0xe77369113cdecc65932ce,28,43),(0x209c1bbf1321cf7e354feee,28,55),(0x219eff3039744ddbcfa166c,29,29),(0x3a24ac412af1fd636f682c,29,39),(0x132402586636f219da09898,29,43),(0x120b80e7f0bc06309aa3634,29,53),(0x46d079ee4da5730ef0b5fd8,29,55),(0x3f87c0ed49d2170f5f2f64,30,54),(0x1e05b09233c61465cddfa0,32,32),(0x10d3d4f4d5cb9da5fa4d804,32,43),(0xd96e4e377a248e49bd816,33,39),(0x2485bc497657eb49912299a,33,46),(0xe21dc967960b7fadf46d52,33,53),(0x12e46df2efc8864ffa29e6,33,57),(0x750cee4c5643ccf02ea7e8,38,46),(0x1bc902a6a68bd05bd1f628,38,48),(0x80d4bed4e4c7ea536e545f,38,55),(0x3124e9204c26155bc81a94,38,58),(0x81423e93581e6cf39323dc,38,60),(0x4e501d153ac1aa125edb7,39,39),(0xa03a5b4ed23ccdea862d55,39,48),(0x805a38b4d1c0c69b5103d0,39,52),(0x46873f98aeec9afcbc0dda,39,55),(0x5c1f330ac0da31bc758ea0,40,48),(0x2bfe0007b8972b8eae9ff8,40,52),(0x1289255f9ca02608f8abf7,40,55),(0xd31b053608d06a7e28b2c,41,48),(0x1a1e6e270b982527b912e4,41,52),(0x517dc3c4eeaa2f7a6d7050,41,54),(0x1a867266e89e1f772d4ee7,41,55),(0x375f90f691deeea08dd678,41,60),(0x6d4ac75314f449e663487f,42,48),(0x61164d07d49e541008d47a,42,55)]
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
theorem conclusion : AffineWireTree.Solves t8067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8067

namespace W113Vega13.C00.N8068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3adca00ef6032293b3d118,0x121001010011,[.raw 2 0x377ddf5 8 0x13c02013b020c04]⟩,⟨2,0x6126eb866600f6f5ed35c,0x111001020011,[.raw 2 0x357dff5 12 0x13c02013401330130020308]⟩,⟨2,0x8ab9fb0fb879da4972758,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013c02]⟩,⟨2,0x1a6e3085e5077866049b88,0x1000110121100,[.raw 2 0x1fd775f 12 0x13401330130020308013c02]⟩,⟨2,0x3384f464c4edbeef5c580,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x540888bd863b7a96a7924,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x334f57eae5adb1996f668,0x1000110120100,[.raw 2 0x1fd77df 12 0x1340133013006013c020304]⟩,⟨2,0x1bb3ec1f1a6addcfb364d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc8e2a54f9699b4a6da33c,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013b0132012c020c02010a]⟩,⟨2,0x8f4c52dc4252467387834,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x441457e253df265bf3670,0x1000120110110,[.raw 2 0x1fdf5d7 14 0x134013301300201080139020304]⟩,⟨2,0xc8b633b81e5f1d567f54c,0x10210101110,[.raw 2 0x3df7757 8 0x13b020104013802]⟩,⟨2,0x863206cdd1c5a00a1e55c,0x10110201110,[.raw 2 0x3dd7f57 25 0x13b020104053c053a28321430052d142b01270612060d2813]⟩,⟨2,0x16eb2923b1756ae6c31270,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12d020304053c0a370536053405320f30052b01271424021d0a010f17]⟩,⟨2,0x2179aa5ef33440ea0a5c4,0x1001210110000,[.raw 2 0x1f775ff 8 0x133020135020104]⟩,⟨2,0xb7e1e36795c3987afa8d8,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0xa75bd643c99dfdafa59ac,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,0x161cdb4b5958ad01efc4e8,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053a05370534021d02170216021402120f11]⟩,⟨2,0x6448f0c029baca1e452a8,0x110101200110,[.raw 2 0x35ddfd7 29 0x53c0a370536053405320f30052b01271424021d0a010f17012d020304]⟩,⟨2,0x8b1117997864f5aa5aeba,0x1200101011001,[.raw 2 0x1fddd7d 31 0x13a0201c83c7d377d3302c5307d2b0d270226019623141a0a18321402c517]⟩,⟨2,0x8bda4d06fc804ad96b75a,0x1100101011002,[.raw 2 0x17ddd7f 21 0x13a025037503001290a200a1b0a1a0a1620146911]⟩,⟨2,0x65affdaec66a3a7000454,0x1101001210001,[.raw 2 0x177ddfd 25 0x53c053a28321430052d142b01270612060d2813013b020104]⟩,⟨2,0x2e2ea2a97466702975924,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x3af89e53c3de162225b4,0x110001020111,[.raw 2 0x35fdfd5 12 0x13c01340130060133020304]⟩,⟨2,0x53b72fb7ede818f78d41c,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0x5e8917bbe30c5722a5e90,0x110201001111,[.raw 2 0x35fdf55 8 0x135020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8068.length) := [(0x9d7a7ff05e3d3e24b24e0,1,17),(0x96ee1fff16029cb15e334,1,38),(0x1959786e4b8c26257e3684,1,39),(0x9a2f2993226dec25f23f4,1,42),(0x3769409ffcba40cafac7b8,3,13),(0x4e00c1be922ec5c787f54,3,38),(0x123653cef931183cdcf70c,3,41),(0x140e150b9fda39a3ac2058,13,35),(0x82b4adace5503958ee58,13,39),(0x144f9251a51fdb4f933c68,14,24),(0x5b1b58b258b29c4d897544,15,48),(0x4f8edd69ca160ae2940f50,15,58),(0x149f9dc37551d7755e80,16,16),(0x12d618e4779b78e1d48c0,16,35),(0x23dafb135bbd528df1c628,16,48),(0x3bbfd705d38fbcb03a593c,16,54),(0x36c4e64ed1e93da31338,17,29),(0x9d9371d23e8b1295904fc,17,55),(0x4549fba8d14efc632f054,19,55),(0xfa8c2334b5ff7ec57f068,20,24),(0x213f3ab289acdf99fdb432,22,58),(0xdded38c4f71fa64eced30,24,29),(0x4837d7a36d395705ea2fc,24,39),(0xc4a63fef6331a309b51694,24,55),(0x300d1d9f5649d08e9a4748,25,35),(0xf314c9d15ecb4da31234,25,54),(0x4c141e97c13617b300d934,25,59),(0x1516f1ec6dbbfdbcb0d054,26,48),(0x29d4b8c683d44068633520,27,55),(0x335fd126d57bcd2323e5f8,29,29),(0x13c1fc93b0a89ebbb40a38,29,33),(0x7cabcc838f5aba1a30724,29,39),(0x9ffff939b748cee3c28,29,52),(0x1c226765a24e50ad7c127c,29,55),(0x16e48378981dce8f5bf78,30,39),(0xa12a27b46d5291d066aac,30,48),(0x518554cfceb50db52ef8,30,59),(0x1da40bc6fae4dfd5660c50,31,48),(0x4e967fad366f3b6bd3dc,32,43),(0x2060d3e158bb10a61ad2a8,32,46),(0x1057c13bade3797ae26a28,32,55),(0x23e625ac0647a73dbab54a,32,58),(0x1ffb739b24f2a83ef8a048,33,43),(0x222f331bf233a023cd362c,33,55),(0x3a6e1dbfa23d795baa2e10,36,59),(0x59eec8eca99e51e5f2d4,39,39),(0x14543a492ea23a6d792c14,39,48),(0x157608455d3e92a8c7257c,39,52),(0xe8b6c1e152189d66f6160,39,59),(0x1e26a812521ece58a7bf6,40,48),(0x620dcbc38420a26fa42ba,40,52),(0x1665320b1b83f41b1c068,40,54),(0x5cc6d0eb433be7c1d83d6,40,58),(0x3fe875446b2b745cb33ae,41,52),(0x1355fc01cada1582ea4e78,41,55),(0xe079e01dea644b0e615a8,42,48),(0x77ed75ad18a4a1747e84e,42,52),(0xcc6973081860d7d95159,42,58),(0xe82061c777233980ac12ec,43,43),(0x529b5f874cbbf413f243f8,43,52),(0x27b738a20335e957de3130,51,54),(0x5454a4b86b0296c7d80fa,52,57),(0x1609e8afa1f3c3dc3b1ec7,54,58),(0x105f0a54da364154a4b626,58,59),(0xe6a048a2e1c47282f06604,59,59),(0x9d012f6bf29ce41f18e814,60,60)]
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
theorem conclusion : AffineWireTree.Solves t8068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8068

namespace W113Vega13.C00.N8072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x34f87c244c9bec1a247514e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ea87b0b5c706eead69e850,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13d02053a0537052b021f021d060d0a070a030f11]⟩,⟨2,0x25d970a71df5020c6baf14c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1415266725043d4bd2e048,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x4a8fdf3d020194fe1e78770,0x100200111100,[.raw 2 0x37ff55f 19 0x12b020a3d0a3c05330a24061d0215020e0f0f]⟩,⟨2,0x7d8b6f98773108abdf24c,0x1012011001011,[.raw 2 0x1df5f75 10 0x13c02013a0138012b06]⟩,⟨2,0x1edd093a2f0610e2092fa60,0x1021011001011,[.raw 2 0x1f75f75 10 0x13c02013a012f012b06]⟩,⟨2,0x10e54af632ac0b40495e9de,0x111021010001,[.raw 2 0x357ddfd 10 0x139020404013d020104]⟩,⟨2,0x6e06c099ba8f612d512d070,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13d02053a0537053073230a20051e1b1d051c061a07160913010e0a0d5a1b]⟩,⟨2,0x3a2db825d1ccd97f766317e,0x1110010000211,[.raw 2 0x15f7ff5 14 0x130020c04013b013a0134020308]⟩,⟨2,0x1eae33b021760603a5bcc68,0x1210100100,[.raw 2 0x3f777df 14 0x13d013b013a06012f0203020106]⟩,⟨2,0xd32a6127ebb43591a8a64,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x13a01380134060130020304]⟩,⟨2,0x1bceeaaf01288a86829cf40,0x111201010001,[.raw 2 0x357ddfd 21 0x53b053905361935192d0126161d3c0f013d020104]⟩,⟨2,0xa32b3abfe69a8f9d5d029c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x30a57593f96b71067de4b68,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0xaaf4c1493d70be16a8d446,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x15c38d74bf6ca3df548bdd8,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12d020304053a0f370a340f300a2f052e052b01270a24021d1e011417]⟩,⟨2,0x35aa1eef3d9701b390f3798,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0xc3f758210192964b68bc3a,0x1001210110000,[.raw 2 0x1f775ff 8 0x133020135020104]⟩,⟨2,0x12f157fe6557cdeeb0ef144,0x110010000211,[.raw 2 0x35f7ff5 23 0x13002053c0a370f340221021d041804140611020e1e13]⟩,⟨2,0x10895e3354cb3e48ce08ebc,0x110020000111,[.raw 2 0x35fffd5 12 0x1300201340133012c020308]⟩,⟨2,0x1dd4a4dabf48320389070c,0x110010000112,[.raw 2 0x35f7fd7 19 0x13002053d05340531041d0217021602120f0f]⟩,⟨2,0x6105cf996e5de51143606a,0x110101200110,[.raw 2 0x35ddfd7 29 0x53a0f370a340f300a2f052e052b01270a24021d1e011417012d020304]⟩,⟨2,0x201d8ae986917d74d5d86b2,0x1012010100110,[.raw 2 0x1df77d7 10 0x13a020c04013b020304]⟩,⟨2,0x81dfa40ded4f69e4f13fda,0x1101201010001,[.raw 2 0x177ddfd 10 0x13802013a0224020306]⟩,⟨2,0x185c0987c8bad40e9caccbc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xe78bda2b0c4e16363e6c8,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0xa4df07cf7cfa34ad432d8,0x1110101010002,[.raw 2 0x15dddff 18 0x12f02013d013b013a01310130020302010e]⟩,⟨2,0x13df80b1d9cfbc61a91d470,0x1010101102,[.raw 2 0x3f7775f 18 0x13d013b013a0131013002030c012f020104]⟩,⟨2,0x186e284e95d9a19b3e6602,0x100101010201,[.raw 2 0x37dddfd 14 0x13b0134013006013a020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8072.length) := [(0x150b2112a5c5d1e55717e76,1,38),(0x273b3ab3900a532efedd732,3,38),(0x11621feab84dc45fbfd342a,3,40),(0x5bdd9ede3e891d9a142d2e,3,42),(0x363cf3a4cc451cc7194bfcc,13,13),(0x4e979a0687d5ad7ea555f7c,13,26),(0xa3dcd8a7eb62563697510e,13,39),(0x21e6d3609ceb47dc839daf0,14,14),(0x134f8eecb5e622e4acec6c,14,33),(0x314bf2ed7b9cb3db226848,16,33),(0xc8465c04154fff7177d0e0,17,17),(0x3d47ed825cfc2a38ad1ba36,18,43),(0x1531b8c447fe3066b2deb4,20,25),(0x10aec5768c28ea72e4ecee,20,58),(0x6a60df7b281ef1d24fbc324,20,61),(0x16867d57db0716f14498760,22,24),(0x28df73795550cb6b2bc2414,22,26),(0x5a6c5c9414d57b4131c585c,23,55),(0x36d48a170e135d8cb7d880,23,58),(0xd3f92943dbb303bc06af16,24,39),(0x4a1360d53c80151f29cb3f6,24,46),(0x10fa0f0f07f9bfa7ae0175d0,24,55),(0xd409b7162302745e451e0,25,39),(0x6cb35565ac08530a6295d4a,25,50),(0x97b28939a5b1275597c7a6,25,60),(0x40fb86c8d3fb33d2051283e,27,46),(0x3ab1a3641d8567ab509e882,27,55),(0x1351d4fa77754e314ec1a54,28,29),(0x54e6f296dbfe2de83eee52c,29,29),(0x4c06c4cbd4d79ce204338c,29,30),(0xe56d1f453233897f61a792,29,39),(0x65a8a668e1c63a175580892,29,55),(0x75f7b2b1a230346a3251264,29,59),(0x64786f42370372cf0bac9de,30,54),(0xc1c0bf13630db2652695156,30,58),(0x83479ee7b074f5f17b96be,31,39),(0x501f4f208e44f93e9c5a8f8,33,33),(0xe3bc3c7ff865defd9ccc13a,33,46),(0x160c7b543eb72ee7f6e42b0,33,48),(0x1117a6cfe4c816301c070fe,33,53),(0x1b2b77ed6e417247badec4,35,38),(0x156ce3b04e06b39bac7fc45,38,46),(0x1a0f3c6d0ab7d8d9876c6b9,38,55),(0x700228ab4ff1005d5f6df8,38,60),(0x19589b19820f708faa1ba2d,38,61),(0x394091447ca47f00a6bf0,39,39),(0x21f2cdfbc4dbebaa6fc5e07,39,52),(0x95585d1f4a7786a8ac20b4,39,58),(0x10f40a9fdc730babb3b523e,39,59),(0x2301b8a54e98698a32ba6d7,40,48),(0x146b19ce9399f5e4d62954,40,54),(0xb136c8d343fb615cde84ed,40,60),(0x187613c0bbc9ea2c48888af,41,43),(0x1084dd1b1feaaf058bb7575,41,52),(0xc2b8f41177382d02fa4db6,41,54),(0x2dac025cabac96d00ebf9d6,41,55),(0xe3a3d89edad68b264586e,41,58),(0x10fd68a36a4a5efaea8d069,41,60),(0x1cd4e294a5bdce3d1e87b8b,42,48),(0x3b02450820332f4e75ba79,42,58),(0xc3f9d66cca96c57780236c,42,60),(0xad87fac7fd3c7728de1ed15,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8072

namespace W113Vega13.C00.N8073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x279123f2abfc70617e,0x1020110101100,[.raw 2 0x1fd775f 14 0x13c013401330130012e0a013d02]⟩,⟨2,0x1d74dee09fc0a212f0,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013c013a0138022408]⟩,⟨2,0xa4263734cb5f6bd68,0x100100121100,[.raw 2 0x37df75f 14 0x12b02013d013c0134013301300a]⟩,⟨2,0x30e01f042aaf86efc,0x100120110100,[.raw 2 0x37df5df 14 0x13401330130012c012b0a013c02]⟩,⟨2,0xbdb283cda7b526784,0x120100110100,[.raw 2 0x37df5df 10 0x13a012f012b06013c02]⟩,⟨2,0x245ad4e2ee51828014,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1507aee254c1418e3c,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053805370a310a2402210217041402121411]⟩,⟨2,0x7665d69eaf13cacc,0x110010000211,[.raw 2 0x35f7ff5 23 0x13002053c0a370f340221021d041804140611020e1e13]⟩,⟨2,0x4695e2312592451b2,0x110010001112,[.raw 2 0x35f7f57 31 0x130020304053805371935018232012a6e24141d14180a170c140a1301a017]⟩,⟨2,0xc523942f94286153c,0x1021011001011,[.raw 2 0x1f75f75 10 0x13c02013a012f012b06]⟩,⟨2,0x1fea25d999733f1800,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x77702a784df2246658,0x121001010011,[.raw 2 0x377ddf5 14 0x13d02013c013401330130012e0a]⟩,⟨2,0x14e2122d8915190cf0,0x1110010000112,[.raw 2 0x15f7fd7 29 0x130020c040a3b2337052b14240221021f021d04170814021232032817]⟩,⟨2,0x10acac607bad6345f6,0x110020000111,[.raw 2 0x35fffd5 12 0x1300201340133012c020308]⟩,⟨2,0x2782b503a74d61b528,0x110020001111,[.raw 2 0x35fff55 12 0x13002030401340133012c06]⟩,⟨2,0x21530a970cc2d12c18,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0xf197e1c19fb4d3094,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12d020304053a0f370a340f300a2f052e052b01270a24021d1e011417]⟩,⟨2,0x2a5857b53dabb7cb52,0x1000110121100,[.raw 2 0x1fd775f 12 0x13401330130020308013d02]⟩,⟨2,0xc297af99b28547b20,0x10210101110,[.raw 2 0x3df7757 10 0x13a0224020306013802]⟩,⟨2,0x13762e29a272eeba8,0x10110200110,[.raw 2 0x3dd7fd7 10 0x13a0224040131020b04]⟩,⟨2,0x346e0168fa9b77c04,0x110101200110,[.raw 2 0x35ddfd7 29 0x53a0f370a340f300a2f052e052b01270a24021d1e011417012d020304]⟩,⟨2,0x19cfd7c25ef55e2d70,0x102101011001,[.raw 2 0x37ddd7d 10 0x13b020304013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8073.length) := [(0x2cc4886322ae83ff60,1,14),(0x1cfbe874ba05bff830,1,20),(0x19c0a55ed23fd597430,1,24),(0x398294be7372676b60,1,26),(0x1768b56d269f02b9b30,1,29),(0x2eb7d2cfc6595f3ea0,1,39),(0x48fd84253167beb01c,3,13),(0xd171825d583747a10,3,40),(0x82f8d493ee032a3200,12,13),(0xb0e8f7a79b0bfc0780,13,43),(0x195281dc5141685950,13,49),(0x1dabaa6b59d6e8d28,15,36),(0x44c4604ffc1eb8e2b8,15,43),(0x52d37b88705f91c3c4,15,48),(0x2969851678c7815a768,16,36),(0x918baadb3c126d0bcc,18,43),(0x87e1042323ad3f630,20,39),(0xddff740a403d0e2944,20,55),(0x19394b870681a682a2,20,60),(0x1d8ad695e6ce220a78,21,36),(0x5fff4304e50e3d9466,22,48),(0x8943d3225e9fc0d08,23,55),(0xa25f0f3e9bdf40130,24,39),(0x415c93e64bdaa5fd0,24,46),(0x42640e262b20ba0ce,24,48),(0x4b2fb116c70432c2c,24,55),(0xe1794104170472900,25,45),(0x832c2ff744f43688fe,25,48),(0x10b330792aec8a2e7fc,25,50),(0x1cc14a5f39b933b5b0,25,54),(0x1205774ff456d7644,27,60),(0xdc46154ec88ff7408,29,29),(0xf60d4a472b2e2c60,29,33),(0x8646f3e66be6a0748,29,39),(0x7a33d19b9e295fc0c,29,52),(0x5543684cf255572368,29,55),(0xe8ad8c55b6a557ac18,29,59),(0x37100f3a07bc766b06,29,60),(0x42d700a38bf08e212,29,61),(0x8e104467e4d3046958,30,36),(0x38af0227ec693d93a4,30,48),(0xeb6f9e19051e9ef828,30,55),(0x42064b81b6068d3fc,31,58),(0x21ad7cf7817175c7be,31,60),(0xb1517e88824e24293c,32,43),(0x342343e68e4d5efc38,33,55),(0xa58beb1bfba5c14538,33,59),(0x2ded2e6513646f7b8,36,38),(0x17eb849426b97e61c4,36,40),(0x18c136d829b860cd37c,36,54),(0x218318976e3b2ce4d34,36,58),(0x44d9aa584d2013e55,38,48),(0xe91a724746c547aec,38,60),(0x58059c309a48d726,39,39),(0x2bd318c70340944082,39,48),(0x2d051c4d87816b1e26,39,52),(0x625ed6bd8fc41b87e,39,58),(0xd79d3a4040af75c0a,39,60),(0xcdefbeba923839240,40,52),(0xa5198a95c150bbe4b,40,60),(0x115b85a90896f04426,41,60),(0x111c7d388aafa15b35,42,48),(0xfe846e9e71fee397c,42,52),(0x32e2f2ac3b342bbf19,43,54),(0x2d03d023e47941672,45,49),(0x465552a10727aa04f8e,51,55),(0x8dcb5c1fdc0c1d4314,52,53),(0xa3291ea243d3116242,54,55),(0x35341a8c14a0ad920,55,58),(0x202a62cd85e38b4eb3c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t8073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8073

namespace W113Vega13.C00.N8077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2c66c48,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x264c8bb,0x200100110100,[.raw 2 0x3fdf5df 10 0x13c02012c020c020306]⟩,⟨2,0xb08ee11,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1adfe49,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb805bb0,0x120101010001,[.raw 2 0x37dddfd 10 0x13e02013a020c020306]⟩,⟨2,0x10e9ffc,0x120101011001,[.raw 2 0x37ddd7d 10 0x13e020304013a020c04]⟩,⟨2,0x1782523,0x110010000112,[.raw 2 0x35f7fd7 27 0x13002053b05350534053214311424041d021a0417061404122817]⟩,⟨2,0x49608d3,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x3106a8b,0x10210100110,[.raw 2 0x3df77d7 10 0x13a0224040138020304]⟩,⟨2,0x2265971,0x10210101110,[.raw 2 0x3df7757 10 0x13a0224020306013802]⟩,⟨2,0x4d22c9,0x1010210101110,[.raw 2 0x1df7757 12 0x13a0224020c020308013b02]⟩,⟨2,0x25023c1,0x1001010121100,[.raw 2 0x1f7775f 8 0x13f02013e020104]⟩,⟨2,0x656e6c,0x1001010121110,[.raw 2 0x1f77757 8 0x13f020104013e02]⟩,⟨2,0xa82e57,0x1012010100110,[.raw 2 0x1df77d7 10 0x13a020c04013b020304]⟩,⟨2,0x111c7b,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13d020c04012c020304]⟩,⟨2,0x1d0f072,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13f022404012c02]⟩,⟨2,0x9a3e6a,0x1110010000211,[.raw 2 0x15f7ff5 14 0x130020c04013b013a0134020308]⟩,⟨2,0x3bf29c2,0x110020000111,[.raw 2 0x35fffd5 28 0x130020a3d1439233428330127021f061d08190217040d0182033c17]⟩,⟨2,0x1f0c6c0,0x10110200110,[.raw 2 0x3dd7fd7 10 0x13a0224040131020b04]⟩,⟨2,0x30edf75,0x1001010211011,[.raw 2 0x1f77d75 40 0x12d020302010601af3e7d3c7d3a02c537323501e13402933001af2f01962e012a1827642404a619]⟩,⟨2,0x3c3730,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2c28538,0x1211011001011,[.raw 2 0x1d75f75 10 0x12c020c020306013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8077.length) := [(66314,0,0),(0x205ea,0,1),(0x20880,0,2),(0x206e3,0,3),(0x20668,0,4),(0x20872,0,5),(0x20579,0,6),(0x207a3,0,7),(0x2063b,0,8),(0x208e8,0,9),(0x206c8,0,10),(0x20764,0,11),(0x20606,0,12),(66915,1,1),(0x20790,1,2),(0x2077f,1,3),(0x2061c,1,4),(0x20808,1,5),(0x207f3,1,6),(0x2085d,1,7),(0x207f9,1,8),(0x206e0,1,9),(0x206f8,1,10),(0x20536,1,11),(0x208f8,1,12),(0x57523784,1,52),(0x1d3b1835,1,57),(0x21286460,1,60),(0x4361abee,1,61),(66696,2,2),(0x20751,2,3),(0x207c2,2,4),(0x20772,2,5),(0x2073d,2,6),(0x2051f,2,7),(0x205e1,2,8),(0x20740,2,9),(0x2045a,2,10),(0x2092c,2,11),(0x20920,2,12),(66478,3,3),(0x20702,3,4),(0x2074c,3,5),(0x20752,3,6),(0x20762,3,7),(0x20761,3,8),(0x2076b,3,9),(0x2074f,3,10),(0x2074d,3,11),(0x2075b,3,12),(0xc461f5f,3,14),(0x513f7c6,3,38),(0x23d8be76,3,48),(0x3710b62b,3,54),(0x2a454aaf,3,57),(0x1c275bd,3,58),(65883,4,4),(0x2082a,4,5),(0x20997,4,6),(0x20a6f,4,7),(0x20635,4,8),(0x208fc,4,9),(0x2091a,4,10),(0x20296,4,11),(0x20630,4,12),(66673,5,5),(0x206b9,5,6),(0x207bf,5,7),(0x20655,5,8),(0x20568,5,9),(0x20592,5,10),(0x20588,5,11),(0x206ec,5,12),(66088,6,6),(0x2060c,6,7),(0x2089e,6,8),(0x207cb,6,9),(0x206eb,6,10),(0x20ad5,6,11),(0x20749,6,12),(66503,7,7),(0x2087e,7,8),(0x20479,7,9),(0x2070f,7,10),(0x20709,7,11),(0x2067b,7,12),(66619,8,8),(0x20767,8,9),(0x20979,8,10),(0x2064d,8,11),(0x20765,8,12),(66372,9,9),(0x206ae,9,10),(0x20a36,9,11),(0x2084a,9,12),(66783,10,10),(0x208c0,10,11),(0x2064e,10,12),(66356,11,11),(0x2083a,11,12),(66689,12,12),(0x21cc848b,12,52),(0x6b72bfe,13,46),(0x5bc70cf,13,56),(0x1485b099,13,59),(0xac20fb,14,39),(0x5a2faa,20,39),(0x1adf63c,20,48),(0x114290ad,22,48),(0x28e0cbf,24,39),(0xd695c6,24,48),(0x1543093,25,46),(0x4c8c718,29,62),(0x316badfe,32,36),(0xa7041d9,32,59),(0x4c7d73,33,39),(0xb3a9403,36,52),(0x3cfb4bb4,36,54),(0x225aba7c,36,60),(0xedc3e518,36,63),(0x2f27c94,39,48),(0x1364683,39,52),(0x21e9c73,39,53),(0x5a6472,39,55),(0x3c85473,39,58),(0x74ab4b,39,59),(0x4681b41a,43,46),(0x17e2ab73,43,55),(0x29b6b80e,44,52),(0x356389b0,45,63),(0x44c85fc3,46,52),(0xc09f851,46,55),(0x1212a0c1,46,59),(0x696bb46,46,61),(0x2844cab4,46,63),(0x1ffe6f2a,48,48),(0x23d3dd9,48,51),(0x1345e1e8,48,57),(0xb2facdf,48,58),(0x273d15ae,48,63),(0x4d64116a,49,63),(0x1853b2c9,50,52),(0x78cb83,50,63),(0xf409280,51,52),(0x23c73e15,51,55),(0x7ad3633,51,58),(0x128a710,53,57),(0xd71d2f3,54,57),(0x1244c41d,54,59),(0x13facce3,55,55),(0xe0ec0a3,55,57),(0x1d9f8a3b,55,60),(0x133a9a71,55,61),(0xf5c1071,55,63),(0x49fd122,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8e4e4,![8,-8,40,0,-18,-10,9,-33,-20,26,-27,33,27]),(0x7157a,![6,27,19,0,4,36,-14,11,-20,-18,-40,-28,7]),(0x8d77b,![3,11,-11,0,40,-2,-25,-17,9,-16,-12,34,1]),(0x747ef,![17,-40,1,0,7,9,-8,-3,-15,-2,-7,-2,-24]),(33404,![40,4,-14,0,7,-13,37,-12,-7,-28,-1,-8,14])]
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
theorem conclusion : AffineWireTree.Solves t8077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8077

namespace W113Vega13.C00.N8078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x380be1b6ce638d2c6cdaa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x91a4fdc4ab91931c4e94,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013d020c020306]⟩,⟨2,0x6ce885662de20784e254,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa050b20f95cd2c5f8c04,0x211011001011,[.raw 2 0x3d75f75 10 0x12c020304013c020c04]⟩,⟨2,0x7fa934b6dd0148617ac,0x110020000111,[.raw 2 0x35fffd5 28 0x130020a3d1439233428330127021f061d08190217040d0182033c17]⟩,⟨2,0x25507d2b9831e3b15b54,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053f05320531022102180217021402120f11]⟩,⟨2,0x6f454fff13ec3d4dd76c,0x110010001211,[.raw 2 0x35f7f75 12 0x130020304013a0138013406]⟩,⟨2,0x3276569e5c6528e120f8,0x1110010001211,[.raw 2 0x15f7f75 14 0x130020c020306013b013a013406]⟩,⟨2,0xc8558d3e419a6fc40358,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8b49b13467bc9457a3dc,0x120110100,[.raw 2 0x3fdf5df 10 0x13d02012c020c020306]⟩,⟨2,0xa4170771619a09651808,0x120111100,[.raw 2 0x3fdf55f 10 0x13d020304012c020c04]⟩,⟨2,0xd34db76370929e37aa04,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d020c020306012c02]⟩,⟨2,0x165fefa45d78efb013486,0x120101010001,[.raw 2 0x37dddfd 10 0x13e02013a020c020306]⟩,⟨2,0x18e4077d182152feabbce,0x110201000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0xa74dcb9d6c0d3dac813,0x110101000012,[.raw 2 0x35ddff7 19 0x13f02193505310530192d0126141a0218370f]⟩,⟨2,0xcd2b296606c12b2e6848,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x5415e8a171f9e906e967,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x10a93d7fd54dae1c5c87d,0x110101000112,[.raw 2 0x35ddfd7 25 0x143f053c053a053505340221021a0218040e1413012d020304]⟩,⟨2,0x1362be9abff173b97e579,0x110101001012,[.raw 2 0x35ddf77 33 0x13f020304373d693c37373736503502a22d01261421401a2a181415560e03a919]⟩,⟨2,0xc6104edfb6b22ecf0d5e,0x1001210110100,[.raw 2 0x1f775df 29 0x4b3d4b3c4b361933032a02291e1d1e19018c183c0e02f715013f020304]⟩,⟨2,0x55a6e3ca067e0ba700d2,0x1021010100110,[.raw 2 0x1f777d7 10 0x13a020c04013e020304]⟩,⟨2,0x9222b66d212e14d46bc4,0x110101200110,[.raw 2 0x35ddfd7 35 0x2a73f029d3c503a46360a34112701962354211c2038193615020e03f919012d020304]⟩,⟨2,0x5692bdc3ad5c5d9886f0,0x10210100110,[.raw 2 0x3df77d7 10 0x13a0224040138020304]⟩,⟨2,0x1fdc8aa135f30de0172c,0x10210101110,[.raw 2 0x3df7757 10 0x13a0224020306013802]⟩,⟨2,0x660252839949e9fa389e,0x1012010100110,[.raw 2 0x1df77d7 10 0x13a020c04013b020304]⟩,⟨2,0x1b6a5f3f93d2a9a99168,0x1011011200011,[.raw 2 0x1d75ff5 28 0x643f32393236022803270a204619281614150a140a0d01e117012b02]⟩,⟨2,0xc5b6ddf0168f6cf9c7ea,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xebfa735cdd9991f449de,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8078.length) := [(0x2b58437b2bc96064f35b0,3,38),(0x1511857ff9d50f58032b6,3,40),(0xc925a5599d91f38b9b40,12,26),(0x14d0ec66f33ee5e830050,13,13),(0x255280a1bfe533d34d26,13,54),(0x17eaea2aa0020cb915840,14,14),(0x7cd2465abc7a8fe32ec0,14,39),(0x2b952c81d63039a2fc78c,15,54),(0x31e1b7518800e40c9b61e,16,43),(0x630a65f73b28e33d02b8,17,17),(0x36aaffe2c37259a0627f2,17,50),(0x18733bb72ed549efab2a0,17,60),(0x2eb784cfc5223377a0902,19,52),(0x478bd8d2c55843741c6,20,39),(0x5389702e89b3156711d70,20,52),(0x7c3cb4a53251cad6df358,22,48),(0x20247d61f26b4e5131b66,22,52),(0x3ef98f1a84d49f0463388,23,58),(0x626efec65b04a269724,24,24),(0x4a63c0e38dee1a881394,24,38),(0x8940cee41ada4e60a3ce,24,39),(0x7770905969f14cef98f94,24,57),(0xfdac3956b7d6dce2eb18,25,29),(0x2467b1d0aeb482bbfedf8,25,50),(0x11a839433c69880ab1166,25,54),(0x2a0034f6d55b33aa9bdfc,25,55),(0x28e01de0661a48ba5a340,25,63),(0x1b57c809224a1896783c,26,39),(0x1f13ec53dc15cbe773fba,26,49),(0x1ad1133bccaaf061ab5a0,27,63),(0x13f5342b1f40241715ca4,29,55),(0x1b6966cee4c354c7fa2a2,30,55),(0x2c1d0007afcde1dc1eae6,30,58),(0x48e04938ce331d93f476,30,63),(0xb128cdf043d238f4420,32,32),(0x65d2ad7fe6ac584df4152,32,43),(0x5e1c03f3c45f03b2d4a8,32,54),(0xb4fa7b7fc58f6206d4e0,32,55),(0x2bbd0a14a882c69ed05e,33,39),(0x10832566aa73189e5bc1da,33,63),(0x83405fb1f4e009683ebe,38,54),(0x218536d90ff9c0275f26,38,55),(0x2254c4703e4b307185936,38,63),(0x1c8851187f3b7a620b4,39,39),(0x2d4752b14c82937b8fb,39,52),(0x755e13e2be177bc6c8,39,53),(0x37d8a539285b5b935ee,39,55),(0xb5f82ecf4e89b2cd39ee,39,58),(0x3c67fd9fd623f9b05d85,39,59),(0xaebc7078706cd5c8f76a,39,63),(0x413e775f67ec14aa4b0,41,52),(0x229a49a8c3667064444f,41,55),(0xa64e7b4e66086bcd5e95,42,48),(0x3e627c9f480d7d523f11,42,52),(0x17d901b13c03901f125b,42,55),(0x2adfc498e6e313ab6cceb,43,54),(0x58d25c6581ebf095001f,48,53),(0x38b237db53f3c7aca6b8f,51,51),(0x4fa51e82b75725fe123ae,51,61),(0x957929ffa8f5a3a7ef3e0,54,61),(0x194cf673fed7436d0fe9,55,55),(0x41c6efca7c49475b25d6b,55,61),(0x31e5f23c5b5a8202778eb,57,57),(0x2c2c8a5ad9f0356861aa8,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t8078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8078

namespace W113Vega13.C00.N8079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x341f97e738019f9066e3ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f01b0ee0b4c2880a7f60,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e013b013606012c02]⟩,⟨2,0x225c75c67d04414b25bb88,0x120111100,[.raw 2 0x3fdf55f 10 0x13d020304012c020c04]⟩,⟨2,0x36168858bb8b5c50a3368c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d020c020306012c02]⟩,⟨2,0xba1a12dd8b8c498c317a6,0x120110100,[.raw 2 0x3fdf5df 10 0x13d02012c020c020306]⟩,⟨2,0x278e1d8fefab4b6c1bd19e,0x1001010101210,[.raw 2 0x1f77777 32 0x13e027d3d323c5a3732367d352830732f232d032646211e1d06183c0e02ed1b]⟩,⟨2,0x2394b652dc4a6d9a202142,0x1002010101110,[.raw 2 0x1ff7757 19 0x13e02053b053905361935192d0126161d3c0f]⟩,⟨2,0x188906d8531f5bc5bfa982,0x1001010201110,[.raw 2 0x1f77f57 37 0x13e0202933d05d53702933005d52f0c8e2e042a28291a2802f2216e20461f03b81910b419]⟩,⟨2,0x70530cf9f8ba3917b494c,0x1000210101110,[.raw 2 0x1ff7757 21 0x13e022404053b053905361935192d0126161d3c0f]⟩,⟨2,0x4ebdab483aff3a77134124,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x1cc968c09fc6786cbf51f8,0x1010110201100,[.raw 2 0x1dd7f5f 18 0x13e01390136022408013c0131012c020108]⟩,⟨2,0x9bafdc3775028197f3e7c,0x1001010211001,[.raw 2 0x1f77d7d 33 0x12d020304053c0f3705361934053223300a2e02271e2414230c1d02191401281b]⟩,⟨2,0x938d1542caad8cfe8ffe4,0x112101010001,[.raw 2 0x35dddfd 19 0x53b053905361935192d0126161d3c0f013e02]⟩,⟨2,0x11c8988edd50e97b470038,0x110101010201,[.raw 2 0x35dddfd 32 0x7d3d323c5a3732367d352830732f232d032646211e1d06183c0e02ed1b013e02]⟩,⟨2,0x1614703ca11cac5cca32ec,0x110121010001,[.raw 2 0x35dddfd 31 0x693d6939053705300f2f032801d2241e210220041d280d460301c819013e02]⟩,⟨2,0x225c0a4c73c1a2f0b26432,0x1110010000112,[.raw 2 0x15f7fd7 27 0x130020c04053e053b0f37052e0a240221021d0417021414031415]⟩,⟨2,0x1749e5bb1b6f63228b27ea,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x25a4aed41a7175264f0b4,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x8ea57111be36f4f82f640,0x1000110201110,[.raw 2 0x1fd7f57 29 0x13e022404323c019b37692e012a32231420281c14160a0e520d01ff15]⟩,⟨2,0x1b9644491c094697afb9c2,0x1110101010002,[.raw 2 0x15dddff 29 0x12f02143e053b0f3705330a30052e0a24041f021d021a021614031419]⟩,⟨2,0x1934b6229bc0e18297c9e4,0x110101200110,[.raw 2 0x35ddfd7 33 0x53c0f3705361934053223300a2e02271e2414230c1d02191401281b012d020304]⟩,⟨2,0x17c5cc93c55886ad73c92e,0x101201010011,[.raw 2 0x377ddf5 14 0x13b020104013e01390136022408]⟩,⟨2,0x112bbba0e7b6dd0504bed2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xefff7aa7422fe0080f7f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x54fb5bf46445e7ac62c58,0x1011011201011,[.raw 2 0x1d75f75 14 0x13e01360131022c02240a013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8079.length) := [(0x35fa7a881071b28d3f5ddc,3,38),(0x403157bc8be77e5c9feb00,3,40),(0x1d81537e78e385a0d931c0,3,42),(0x3eefe0f1b52ec1dc203e0,13,14),(0x7d9aee0b54ab812bc729c,13,39),(0x1ac6765584e433602f595a,13,49),(0x8c6db2e2cc027c5fce7bd0,13,56),(0x1563f6c5ab5349cc061cb6,13,57),(0x4af78d82ba7d308906690,14,39),(0x6dcc7cfcc2c6dff013c690,14,48),(0xf3dfb7b9880aa4d5eed570,14,62),(0x3c8d87cde95c36fcab5750,15,46),(0x353dcdbd8f4633735dbe28,16,24),(0x29df996ba2101ee29c2e,16,48),(0x187b72d43c87eb77d2f2a6,17,49),(0x1bd4f7b35f7bee1abc3d54,18,48),(0x63976d46570d612c3fe116,19,52),(0x83a0c27a578b9fafb327d2,19,60),(0xace29a90175d18eb458a34,20,36),(0x15b16c9b0df23bd23edc6c,20,51),(0x65ec4569f274d6b6fadf48,20,61),(0x855ace8d937b89a04d64d8,21,57),(0x5789e001b0283dadcdee58,24,25),(0x177f55cbc8c2af7e2b0b4,24,39),(0x6a55ba46dbd7f95915125c,24,46),(0xd8c258be951fdf608bf112,24,49),(0x26f5d846d62eb35d8f114,25,50),(0x4189a9160b6d717d576934,25,52),(0x1db44b212d6be94fc6aa92,25,56),(0x4fb8eb6dd3582ea3f2b25a,26,49),(0xbc7d44b4d1048bdc62aae,26,62),(0x280b6b88a4ae2ba71da928,29,29),(0x1388049a35a80606994ce4,29,39),(0x716c62987974f5266b25a,29,52),(0x943c38b59915cb117cfc1e,29,59),(0x511922399ae5274198ee56,29,61),(0x1191876f546b3021f50924,30,47),(0x194afc08568329818445bc,31,36),(0x16718b1d0d929c7b594ac4,32,59),(0x1e0f522e4373f883ac50450,33,36),(0x8d630e5bcb2dac1dc6d956,33,47),(0x7b0302c32ef6f59106739a,36,38),(0x216cce47c9216565b0b85b,38,46),(0xee925ec292c272608fa00,38,55),(0x1177d9f3098884ce0b8430,39,52),(0x12b631add414a1aaab2e26,39,54),(0x2a33a884fac92808a3793b,39,57),(0x2984e47424e7006f19b18,39,58),(0x2288107bef85cae2efd220,39,62),(0xcb82f514e0383d6f7951d,40,47),(0x174d8086485874e98dc083,40,48),(0x334abcfd0610e99c0313b,40,54),(0x21cd9ceb3470e4db0661d9,40,55),(0x62fd7bc8a8636a3d8571b,40,57),(0xeb8535546a839d72ab56,41,52),(0x166287d2047eb10cbc1714,41,55),(0x121459a365bf5548d5e0c2,42,48),(0xa214e757106cb80df94a1,42,52),(0x64c10ccb54155a778e28c9,43,43),(0x10535f1a21f2bd6f176510,43,46),(0x1388c3666701849cb48b921,46,61),(0x11f3b6efa13a56bc477017,49,56),(0x4e6fb55b9e04764de4246c,49,60),(0x19a06c5f8349e91a7f51f5b,51,51),(0x398f5be736aeb60c9616e,54,59),(0x2ddb214954146ef248ea3,55,60),(0x4ad00dbd56a7869da32fbb,55,61)]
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
theorem conclusion : AffineWireTree.Solves t8079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8079

namespace W113Vega13.C00.N8080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,85541,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,89477,0x1001010111002,[.raw 2 0x1f7757f 18 0x12d020304013d013b013a0134013002240c]⟩,⟨2,17280,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0201c83d4b397d336430322f012904271e1f32190a10280e1e0d03a919]⟩,⟨2,0x1ec15,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013401330130020308]⟩,⟨2,0x36c25,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x32255,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,34373,0x1001010210011,[.raw 2 0x1f77df5 32 0x12d020104053d05390f3728350f341e320530052f372e02271020121e019119]⟩,⟨2,0x1bb96,0x1211011000011,[.raw 2 0x1d75ff5 31 0x1c83d4b397d336430322f012904271e1f32190a10280e1e0d03a919012b02]⟩,⟨2,22550,0x1101001210001,[.raw 2 0x177ddfd 29 0x53d0f3c053905320a31021902120210020e020d1415013a0224020306]⟩,⟨2,10938,0x1101001211001,[.raw 2 0x177dd7d 27 0x53d05390f3105300a2b0219021202110210020d1415013a022404]⟩,⟨2,70620,0x1101201010001,[.raw 2 0x177ddfd 10 0x13802013a0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8080.length) := [(19064,0,0),(37580,0,1),(38003,0,2),(37705,0,3),(38535,0,4),(37184,0,5),(37266,0,6),(37324,0,7),(38356,0,8),(37355,0,9),(37878,0,10),(37794,0,11),(38504,0,12),(18849,1,1),(38120,1,2),(37830,1,3),(37791,1,4),(37257,1,5),(37274,1,6),(37960,1,7),(38331,1,8),(37609,1,9),(37960,1,10),(38020,1,11),(39096,1,12),(0xc1ec4,1,48),(0x42322d,1,52),(0x86534,1,57),(18960,2,2),(37810,2,3),(37638,2,4),(37665,2,5),(37955,2,6),(38132,2,7),(37683,2,8),(38319,2,9),(37326,2,10),(37551,2,11),(37532,2,12),(18902,3,3),(37690,3,4),(37837,3,5),(37861,3,6),(37844,3,7),(37821,3,8),(37855,3,9),(37822,3,10),(37837,3,11),(37770,3,12),(0x362030,3,46),(0x10cd25,3,54),(0x6609f,3,57),(0x518b4,3,58),(19406,4,4),(37497,4,5),(37121,4,6),(37893,4,7),(37523,4,8),(37558,4,9),(37347,4,10),(37643,4,11),(38521,4,12),(19070,5,5),(37848,5,6),(37485,5,7),(38029,5,8),(37177,5,9),(38633,5,10),(38292,5,11),(38057,5,12),(19093,6,6),(37568,6,7),(38283,6,8),(37620,6,9),(38400,6,10),(38006,6,11),(37602,6,12),(89905,6,55),(18614,7,7),(38638,7,8),(37444,7,9),(38302,7,10),(38132,7,11),(38366,7,12),(18451,8,8),(38845,8,9),(36718,8,10),(37197,8,11),(36728,8,12),(18812,9,9),(38286,9,10),(38074,9,11),(38590,9,12),(18727,10,10),(37564,10,11),(36584,10,12),(18830,11,11),(37288,11,12),(18664,12,12),(0x2584e6,12,48),(50531,13,20),(0x19b573,13,36),(38013,13,46),(0x105104,13,55),(0x51cf2,13,58),(0x20051,13,60),(0x1690ed,13,61),(0x360d5,14,48),(87818,14,61),(66630,17,61),(0x374e5,20,52),(42388,21,48),(0x48d06,24,25),(0x128e65,24,36),(0xa4a07,24,54),(0x8ee9d,24,60),(0x75637,24,61),(0xd7180,25,48),(0x104087,25,51),(0x2a2a5,25,55),(49817,25,58),(33924,25,60),(0xc5724,25,61),(0x54ec4,26,61),(0x4aa8f,29,36),(5205,29,39),(0x28449,29,46),(0x32c99,29,48),(0x5e3d5,29,52),(0x43837,29,60),(0x6afc6,31,61),(0x17a045,32,36),(18605,32,58),(93421,33,36),(35870,33,60),(0xed8f2,35,55),(0x299ade,36,48),(0x18ce8d,36,52),(0x1eb059,36,55),(0x522eb,36,57),(0x46ab5,36,59),(2696,39,39),(56702,39,48),(82350,39,55),(8643,39,57),(3735,39,58),(0x20b57,43,57),(0x298d9,48,50),(54329,48,52),(0x8babe,48,58),(0x1b133e,48,60),(0xe4d40,48,61),(10967,50,55),(0xabe5f,51,52),(0x3f29d,52,54),(0x11809d,52,55),(0x2236e,52,58),(0x16691a,52,60),(0x2162a0,52,61),(0xff181,55,55),(0x4133e,55,57),(0x10024d,55,60),(0xb7d9f,55,61),(0xbac8f,56,61),(0x5cb70,59,60),(0x5aa8c,59,61),(0xe5532,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1391,![8,-6,32,0,-29,-40,23,1,39,33,-15,-18,-21]),(127,![19,32,11,-1,33,-26,-31,10,5,11,-29,-9,40]),(1000,![12,-40,-4,-2,-20,-8,-2,36,-16,1,-5,-1,26]),(388,![21,19,-13,-1,3,17,11,22,-40,25,-32,-18,-37])]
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
theorem conclusion : AffineWireTree.Solves t8080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8080

namespace W113Vega13.C00.N8082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x14fbbb9ee2a22b02d28620,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13c02053a0537052c052b0221021d060d14070a031413]⟩,⟨2,0x19c3aeb7d241e0dbddafcb6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x96673cf4f2d939528d568a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013b0138012c06]⟩,⟨2,0xa2d2faa2a1d92cbdce435c,0x110010001211,[.raw 2 0x35f7f75 12 0x130020304013a0138013406]⟩,⟨2,0x45b41dd654d48e910f7576,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x1130d87477ff3c3cc484416,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13c02053a14230221021d021c0213020d0f0f]⟩,⟨2,0x380dacc3b4f015bfae5210,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x998838f4d1d495a70c0c,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,0x14acaffe0cd7bc9c610eb6,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x86c14d897126d60b92ce6,0x10110201100,[.raw 2 0x3dd7f5f 25 0xf3c0f3b0a390537052b0221061d02180a1101380223020106]⟩,⟨2,0x1fea34d3182c9061882d2,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401340133013006]⟩,⟨2,0x11080d6a43b411075de616,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013b0138012b06]⟩,⟨2,0x3fd0bcde933efa6500393e,0x1110010000112,[.raw 2 0x15f7fd7 27 0x13b0138013006053c0a370531052b021f041d021702140a030f13]⟩,⟨2,0x9ac045294d1797f9d6878c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x6357fbbe3e6bd91102a08,0x1001210110000,[.raw 2 0x1f775ff 8 0x133020135020104]⟩,⟨2,0x38f241763777896db8783c,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x16f30aa8609662884e6dd2,0x111001210011,[.raw 2 0x357ddf5 19 0x53a14230221021d021c0213020d0f0f013c02]⟩,⟨2,0xad9e9ae19e7985f0dd368,0x111021010011,[.raw 2 0x357ddf5 23 0x53a0537052c052b0221021d060d14070a031413013c02]⟩,⟨2,0x3118dfbdc57d4a744dcdd8,0x1001210110010,[.raw 2 0x1f775f7 8 0x133020104013502]⟩,⟨2,0xe814073dc09cb8670adc,0x10100211110,[.raw 2 0x3ddfd57 25 0x53c0f3b0537052b0221061d02180a0f013c0138012c022308]⟩,⟨2,0x7d9e1a8006becd18af5d28,0x1000010100102,[.raw 2 0x1ff77df 21 0x13c0132013006012801270a21181d0a1a46033c0d]⟩,⟨2,0x48137c945240101e8dc02,0x110101200110,[.raw 2 0x35ddfd7 38 0x783b193a01b43701aa3401ff30232f192e462b0e2701aa240620521d1e1302981b012d020304]⟩,⟨2,0x2461776c66d82d7485a1c,0x1010100211100,[.raw 2 0x1ddfd5f 19 0x13602023c01380137032c012b02230401020f]⟩,⟨2,0x37033be167e36ac07860e,0x1101201010011,[.raw 2 0x177ddf5 23 0x1380201040f3c0f3b0a390537052b0221061d02180a11]⟩,⟨2,0x1328b77adb6e774ab93222,0x1010101102,[.raw 2 0x3f7775f 16 0x13c01370130020902030a012f020104]⟩,⟨2,0x166c76a7fd182b8cdccbfc,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0xb9ab26592247edb63c4b94,0x100200111100,[.raw 2 0x37ff55f 19 0x12b020f3c053b0537061d020e020d0a03050f]⟩,⟨2,0xa227de7a873808d5e0f04,0x1011211000011,[.raw 2 0x1d75ff5 19 0xf3c053b0537061d020e020d0a03050f012b02]⟩,⟨2,0x1c991d60e2fe4b97ff1e6c,0x1100101010201,[.raw 2 0x17dddfd 12 0x1380134013006013a020304]⟩,⟨2,0x250023b85ba3a401a94020,0x101101210001,[.raw 2 0x375ddfd 21 0x53c05393737372b0228021d141b16136e11013b02]⟩,⟨2,0x3c68426556584acfe86df8,0x1101101011002,[.raw 2 0x175dd7f 25 0x138020304053b0a3a1437053619302824021e021906162313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8082.length) := [(0x26ab19922ec9ac80d71eb2,3,38),(0xa9969c07d23c70df0263ac,3,40),(0x194cc0f5e709bbf9aef0ca,3,42),(0xacfc97bb0eff8fe467cf58,13,13),(0x4bfe179c4a3f8e9cf32584,13,14),(0x49342e3a04917ac7cf2b9c,13,16),(0xbd7c60efa764746e5bbf84,13,18),(0x4ccd4d6b5ebbbe36bca34,13,39),(0x754a9cd3c133b12bfd46a0,14,14),(0x1b00a43a639d8bfb44ff98,14,31),(0x1b4b36214c917ed954e7f8,14,39),(0x46fe3b52665595bc9e1d90,17,17),(0x289a1c4c4f7e70412a918,17,26),(0x9ce46715ec91cb44771db6,17,43),(0x17d8affb99116bca009fac,18,33),(0x5de179161bef5ce3029756,19,43),(0x1de5a26c0614715326f8f4,20,25),(0x496cecaff6f2dea52bfd98,22,26),(0x11b4408ef50c993aaaad68c,23,55),(0x26fe31b94c88cfc37b7b18,24,28),(0x26545860c6bd4d1fba876c,24,39),(0x16cf5967fb612166ef5c24,24,41),(0x2c5dfb9e66bd484ca8e78,24,42),(0x6c0abe75ade10bfdaee0b4,24,46),(0x13ecbbdf519edfb299e40d6,24,55),(0x4e2abc8cd3cbf768f1c86,25,39),(0x240785d30c78cfc41db9a4,26,49),(0x28d549f55f450ef62f189fa,26,59),(0xeb1df1ed7be313d0e61ea6,27,55),(0xd33bda98bc927a2616fd10,28,29),(0x20d2180a4bae2185e000a0,28,33),(0x216eb675334f9d40f257030,29,29),(0x421f44bc26675b95537c4,29,30),(0x9dc4c837e518c23ee14694,29,32),(0x441c2715488dff9ff417a6,29,39),(0x18875d3fc1ded8ab6672c3c,29,43),(0x2dcec5c9af58c2841f3e36,29,55),(0x4b224e843cda8fd6902d34,30,54),(0x12f4ed7b2c3ed7c0737e5e,31,39),(0x1027b377b2e407a7f6fc18a,31,53),(0x1628581d1ec7c12c7078238,33,46),(0x1f9d9fe59cbdb8ac2b6d74,38,46),(0x2251a558f954c80480dd6,38,48),(0x30dbca5eb67a6ab71418be,38,49),(0x2e50142a423c3cee68b8ff,38,55),(0x6b03533517298524dc3841,38,59),(0x5b63a0e333c08c1aff24b2,38,60),(0x3256d1fc1cffc008b5c101,39,52),(0x1c10106313a1870b4484f,39,57),(0x2cb1582f9e6724f09b08e0,39,58),(0x36e03dcfece8f4ecb3945e,39,60),(0x35bd3b9069929fe257aa07,40,48),(0x329d1df28b7fda5e2c01c2,41,52),(0x95435bffeb906d7e722512,41,55),(0x6f4fd1ce4cffeac36481b0,41,59),(0x175c6a9544c3417e8d46b9,41,60),(0x317478e86f59f5114c44f7,42,43),(0x4d3133b47bd7624b7aa11d,42,48),(0x2ebcaf16942cf8ce514661,42,55),(0x34a1155fd8cf741c759454,42,59),(0x1cf19c07606b5686badbc7b,43,54)]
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
theorem conclusion : AffineWireTree.Solves t8082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8082

namespace W113Vega13.C00.N8083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1781892399b4cac92d74,0x1020110101100,[.raw 2 0x1fd775f 10 0x13b0135013306013c02]⟩,⟨2,0x183f67c52ab2f33a304,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,0x5448ac09cd6f47db86c,0x110010000211,[.raw 2 0x35f7ff5 21 0x1300205370a34021d021802140211020e0a030f11]⟩,⟨2,0x870be9a834c5a97a14c,0x110010000112,[.raw 2 0x35f7fd7 21 0x13002053805370a310a2402210217041402121411]⟩,⟨2,0x1d59508df9d0d65ad000,0x110010001211,[.raw 2 0x35f7f75 12 0x130020304013a0138013406]⟩,⟨2,0x1ee5eef34e786bfd57c4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013b0138012c06]⟩,⟨2,0x7efe727736e1f644534,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x38f04e5b00f2d68e350,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b0203f43b02933903a93703a92f062a06281c270390243c1f01aa1d02d4190298161e1409fb1b]⟩,⟨2,0x6c014f0d90c14f6ef08,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0xea273d8ed6738d83864,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0x1ab175928a0ed1b235a0,0x1000110121100,[.raw 2 0x1fd775f 12 0x13401330130020308013c02]⟩,⟨2,0x4ffb82e9a0cc9e7d4,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401340133013006]⟩,⟨2,0xa4bfc218f08e94056bc,0x10110200110,[.raw 2 0x3dd7fd7 10 0x13a0224040131020b04]⟩,⟨2,0x202f6f6e6b0441e6d55c,0x121001010011,[.raw 2 0x377ddf5 10 0x13c02013b0135013306]⟩,⟨2,0xeef47676d99b826f1f0,0x1110010000112,[.raw 2 0x15f7fd7 25 0x13b01380130060f370a24021f021d02180214021214030f11]⟩,⟨2,0x39307a2e2ce25000b44,0x1001210110000,[.raw 2 0x1f775ff 8 0x133020135020104]⟩,⟨2,0x5356480ef92e2250cf8,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,0x17118d5f0cfdba9e8eec,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0xd38f6a8cf87bc19c888,0x111001020011,[.raw 2 0x357dff5 12 0x13c02013401330130020308]⟩,⟨2,0x4c3b55b825e2a76a68c,0x110201001101,[.raw 2 0x35fdf5d 8 0x135020133020104]⟩,⟨2,0x1020a73a6ef2ce33d74,0x110110200100,[.raw 2 0x35d7fdf 35 0x1e139193701e13405a33305bc3003c22e082a022732245a20501e0784170131020104]⟩,⟨2,0x2ad383d5ce16e239c44,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f02013a020304]⟩,⟨2,0x962312661bd5ea6b4f4,0x1101101011002,[.raw 2 0x175dd7f 25 0x138020304053b0a3a1437053619302824021e021906162313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8083.length) := [(0x9cf6e3944c7f89d85c0,1,39),(0x52639f1f868d2b2696f8,3,29),(0xbea3d54f72a6365dba8,3,38),(0x147e0970e78d3e39e218,3,40),(0x650534249264f6f8764,3,42),(0x16f719d2c323a58f488,13,14),(0x3e404565327cb5975e04,13,49),(0x4224aed40e4d817b08c4,13,56),(0x15f36d26e19a563e8770,13,59),(0x9d7a37b1861893bb08,14,14),(0xb847a54ce72a258b48,14,26),(0x3b01736a92cf4a07fa4,14,39),(0x164649c827e83b0b608,14,48),(0x8b80bf0d4d82415a37c,15,48),(0xa9f65eeff81c897b678,15,59),(0x16c001ec70e8a8166950,16,48),(0x2a857ac69423b1a1c958,16,52),(0x23e2490d02eb15da098,17,48),(0xfa03dc3a095d80fadec,17,56),(0x2a7f427dacceda81d00c,18,43),(0x4ebcb08725a0d981503c,19,43),(0x29555437cffc7e8b2b0,20,24),(0xb0cc6b31226167d0690,20,31),(0x107c3d234863fdc9000,20,39),(0x2ce34f32953d266e8770,21,48),(0xfa183a74c8a35d3bda4,23,55),(0x6b5cc16d9d88cf2389c,24,39),(0x6908fd420642c6ebddc,24,52),(0x1314e7dc087060b549f0,24,54),(0x9db14e1d1ba1d7bd8c7a,24,55),(0x46ae4b2da71a79d6ddc,24,59),(0x20414e74dde59c67ae8,25,25),(0xe0ab399c5c4804516ac,25,51),(0x21f2a845a0e92ad7ff80,26,48),(0x154a230555f66a1c5b68,26,59),(0x57e8de55727ef21ef5c,27,59),(0x4a8a19953c6f3df29220,29,29),(0x859af90c9fd7dac2fd0,29,33),(0x569207e5b35872e4480,29,39),(0x18b73e07796cc8a2e694,29,55),(0x1e5a7d1ddec91139ac98,30,36),(0x149ec2f307f15ff0d400,30,55),(0x37e53fd3d9695c0a32e4,31,46),(0x310bf5c8595423eb1614,31,53),(0x2bcf2d20bba2d0d918,31,59),(0xddd625208ed180a8928,32,43),(0x60a8f8527178acb1888,33,43),(0xbeb200f471f31a61b20,36,38),(0xd87457af20352d69974,36,40),(0xf7326bc00df018c03cc,36,42),(0x27f23fc586a268fee6,38,59),(0x1d8ae92b8a0d5b71ec4,39,48),(0xffbf574bbe21563f316,39,52),(0x5ad1dfda6985e666a6c,39,55),(0x75e50d08dc01d76f6be,39,58),(0x261daadc12f153b5346,40,55),(0x5d0d7c57f1c36d96e12,40,59),(0x6642dc38dd1532eef4,41,48),(0x1495848758c345d57a79,41,55),(0xaaf8aa649b3da137dac,41,59),(0x4821cc09e905d589b70,42,48),(0x69a21f8477f0e1fd734,42,59),(0x6af37a78a309584d0f02,43,46),(0x8e6bdbd759aec213ca4,43,47),(0xa8f4ed1a8ae0c2ebadec,43,54),(0x2e8d36da6d93069f5b40,51,52),(0x188c5b7e9ca889dd58ef,51,55),(0x393fd8f3f8c6c480cff4,55,55),(0x19907f2c4ac3265639aa,60,60)]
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
theorem conclusion : AffineWireTree.Solves t8083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8083

namespace W113Vega13.C00.N8084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ad1f,0x110010000211,[.raw 2 0x35f7ff5 21 0x1300205370a34021d021802140211020e0a030f11]⟩,⟨2,0x2463e,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02180217021402131411]⟩,⟨2,2869,0x110010001112,[.raw 2 0x35f7f57 27 0x1300203040a35053328321e24041d021b04180217041404132d15]⟩,⟨2,2738,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,1158,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,24467,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,16602,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x36159,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,23181,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1bf38,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13801350133060132020b020106]⟩,⟨2,0x1b948,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,12156,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401340133013006]⟩,⟨2,33757,0x21010101110,[.raw 2 0x3f77757 8 0x138020904012f02]⟩,⟨2,0x1f842,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020138020904]⟩,⟨2,28138,0x1020010101110,[.raw 2 0x1ff7757 21 0x138020c0405370a350533052e041d0218040d0f0f]⟩,⟨2,17952,0x1010010201110,[.raw 2 0x1df7f57 36 0x138020c0404bf374b33192f4b2c04bf2b032a1129141f141d01b41b0a1301d21208e519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8084.length) := [(10545,0,0),(18486,0,1),(19968,0,2),(19454,0,3),(19712,0,4),(19429,0,5),(19059,0,6),(19583,0,7),(19177,0,8),(18220,0,9),(19225,0,10),(20009,0,11),(18892,0,12),(10257,1,1),(19182,1,2),(19566,1,3),(19652,1,4),(19701,1,5),(20053,1,6),(19533,1,7),(19829,1,8),(20580,1,9),(19969,1,10),(19257,1,11),(20226,1,12),(0xb1685,1,13),(0x2d85e,1,39),(0x27fd21,1,43),(0x39b496,1,48),(10046,2,2),(19623,2,3),(19060,2,4),(19403,2,5),(19563,2,6),(19772,2,7),(19757,2,8),(19745,2,9),(19076,2,10),(20059,2,11),(18905,2,12),(9813,3,3),(19509,3,4),(19668,3,5),(19573,3,6),(19655,3,7),(19632,3,8),(19615,3,9),(19607,3,10),(19602,3,11),(19658,3,12),(0x1e99d,3,15),(0x2195c,3,18),(0x3c01a,3,23),(0x7ce22,3,26),(67974,3,40),(0x9f9b8,3,43),(0x47e47,3,45),(0x30f41b,3,47),(0x1ce85f,3,53),(0x116f7f,3,54),(10195,4,4),(19867,4,5),(19353,4,6),(19331,4,7),(19200,4,8),(18611,4,9),(20233,4,10),(19151,4,11),(20296,4,12),(9879,5,5),(19564,5,6),(19461,5,7),(19621,5,8),(19487,5,9),(19755,5,10),(19448,5,11),(19878,5,12),(9900,6,6),(19782,6,7),(19664,6,8),(20261,6,9),(19684,6,10),(19412,6,11),(19749,6,12),(9791,7,7),(19844,7,8),(19998,7,9),(19298,7,10),(19870,7,11),(19261,7,12),(9837,8,8),(20041,8,9),(19619,8,10),(19498,8,11),(19627,8,12),(10727,9,9),(19545,9,10),(19561,9,11),(19599,9,12),(9091,9,39),(10001,10,10),(19240,10,11),(20227,10,12),(9899,11,11),(19115,11,12),(10260,12,12),(0x101bbe,12,13),(0x87df4,12,43),(0x39a81c,12,48),(0x139341,12,52),(26921,13,20),(0xa8fe8,13,36),(0x34fb9,13,46),(0x27007,13,50),(0x2f515,14,56),(0x54c9c,16,55),(0x30aa4,18,55),(0x227ec,18,56),(12032,20,39),(0x65081,20,43),(0x7baa9,20,56),(0x34178,24,29),(0xe8b47,24,36),(13190,24,39),(0x30f29,24,46),(60311,24,47),(0x2df11,24,56),(81660,29,31),(0x10d9eb,29,36),(2205,29,39),(0x480d3,29,43),(0x23f06,29,48),(0x82928,29,53),(0x355e8,29,55),(0xe4bea,31,56),(0x3abfb,33,36),(0x6cbe3,35,55),(0x23630,36,43),(0xb8102,36,47),(0x21c1ad,36,52),(0x15c393,36,54),(0x1d1e6e,36,55),(5194,38,46),(0x21d1d,39,53),(22930,39,55),(0xe4c42,43,46),(51616,43,49),(0x13df63,43,52),(96253,43,53),(0x170287,44,55),(0x74452,44,56),(0x48c84,45,56),(0xb3cc9,46,48),(38116,46,52),(488,46,55),(0x2a09f,48,48),(0x1ac48e,48,53),(0x45e62,51,52),(0x2a47b,51,55),(0xe351c,51,56),(0x7d8c2,53,56),(0xa983e,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64014,![1,4,0,0,-1,3,0,-1,-3,0,-4,3,2]),(646,![0,4,-25,0,40,13,-9,-16,-10,-35,24,-19,33]),(1375,![40,-34,14,0,2,-2,-18,1,-9,-38,-13,11,-19]),(1240,![17,-2,-25,0,36,-16,24,-40,25,16,-16,24,-18])]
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
theorem conclusion : AffineWireTree.Solves t8084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8084

namespace W113Vega13.C00.N8086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2f690,0x111001020011,[.raw 2 0x357dff5 12 0x13702013401330130020308]⟩,⟨2,0x33349,0x211001010011,[.raw 2 0x3d7ddf5 18 0x137020136013401330130012e020c02030e]⟩,⟨2,79636,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2d602,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x1ed87,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x31dcb,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8086.length) := [(8332,0,0),(16271,0,1),(16365,0,2),(16176,0,3),(16915,0,4),(15591,0,5),(15737,0,6),(16015,0,7),(15950,0,8),(15892,0,9),(16353,0,10),(16400,0,11),(17019,0,12),(8452,1,1),(15969,1,2),(16158,1,3),(16102,1,4),(16066,1,5),(17004,1,6),(15501,1,7),(16156,1,8),(16093,1,9),(16802,1,10),(16163,1,11),(0xc4e07,1,12),(0xe843c,1,20),(0x9d9e3,1,29),(39202,1,39),(0x451a1,1,47),(0x4d067,1,50),(0x3b6568,1,53),(0xeba97,1,55),(8196,2,2),(16183,2,3),(16038,2,4),(16269,2,5),(15638,2,6),(16556,2,7),(16058,2,8),(15791,2,9),(16288,2,10),(16015,2,11),(16631,2,12),(8092,3,3),(16177,3,4),(16176,3,5),(16181,3,6),(16163,3,7),(16185,3,8),(16165,3,9),(16172,3,10),(16187,3,11),(0x4053b6,3,12),(60307,3,15),(0x630d6,3,17),(0xd3d09,3,24),(14001,3,38),(0x62ebc,3,46),(0x1c86d0,3,47),(0x31b512,3,53),(8732,4,4),(14406,4,5),(16808,4,6),(15472,4,7),(16193,4,8),(15939,4,9),(16760,4,10),(17023,4,11),(0x10e990,4,12),(0xae464,4,50),(8361,5,5),(17198,5,6),(16531,5,7),(16747,5,8),(16438,5,9),(16729,5,10),(15265,5,11),(15316,5,12),(8011,6,6),(15462,6,7),(15827,6,8),(16673,6,9),(15178,6,10),(16559,6,11),(15112,6,12),(8562,7,7),(16278,7,8),(16139,7,9),(15954,7,10),(15683,7,11),(16070,7,12),(0x6e566,7,54),(8021,8,8),(16227,8,9),(15690,8,10),(16244,8,11),(15775,8,12),(8191,9,9),(15959,9,10),(16292,9,11),(15593,9,12),(7915,10,10),(16187,10,11),(16402,10,12),(0x28b5c1,10,46),(0x63298,10,50),(0x152dfb,10,54),(8399,11,11),(16431,11,12),(8848,12,12),(0xa4c13,12,13),(0xa5dd4,12,25),(0x5e69fe,12,48),(0x4ffc98,12,52),(0xb1478,12,55),(0x64de2,13,46),(0x1dc0d,13,50),(0x3b739,13,54),(54476,16,52),(0x35c9a,18,52),(0x3b321,19,52),(0x36ea3,20,35),(0x27b66,20,48),(0x4f769,20,52),(0x1f263,20,54),(0xbc695,24,46),(0x6d27a,24,52),(0xf911d,24,54),(0x3620b,25,50),(0x25b6c,25,54),(45136,29,29),(84590,29,52),(0x28367,29,53),(0x73a1a,29,54),(0x4900e,30,54),(32764,32,36),(0x5b1e5,32,50),(86441,33,46),(0x31bfa,33,53),(0x5277e,33,54),(0x19b0c,35,51),(19664,36,36),(0x2e50f,36,38),(26704,36,40),(0x151eb2,36,46),(0x48868,36,47),(0x3ab58e,36,48),(0x1ee9d2,36,51),(0x14be5d,36,52),(0xd5e0b,36,53),(0x277ab,36,54),(0x9000a,43,52),(0x1dcdae,46,48),(0x1cbd05,46,52),(0x6a793,48,49),(0x1bcf5,48,50),(0x9a4de,48,52),(0x1a2eb7,48,54),(0xdcf6e,49,51),(0xf12a3,50,51),(65452,50,55),(26094,51,51),(0x2934b,51,52),(0xe8a0f,52,54),(0x392c9,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31485,![1,2,4,0,-1,-2,-1,-3,1,4,0,-2,0]),(1292,![5,-11,-2,0,-19,-28,40,0,13,-6,32,-2,12]),(39,![19,-5,21,0,3,-10,-34,16,-7,-21,15,-12,40]),(16786,![4,1,-2,0,3,-1,3,0,-4,2,-3,-2,3]),(11251,![0,0,3,0,-1,-4,2,-1,3,3,2,-2,-1]),(1148,![3,0,-30,0,12,40,-16,5,-30,-30,-16,22,7]),(477,![0,40,-5,0,-8,17,21,-27,-5,-5,21,-11,-2]),(188,![17,7,-5,0,40,-34,6,-22,-5,-5,6,24,25])]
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
theorem conclusion : AffineWireTree.Solves t8086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8086

namespace W113Vega13.C00.N8087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5425fbf4638,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013702]⟩,⟨2,0x3e98ad2e650,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x869cc09ae4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x609bb6b0918,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x4eaa3aedccc,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13702012c020404]⟩,⟨2,0x40ab4916930,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x2c21c5dad80,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020104]⟩,⟨2,0x65afe5f11f0,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040134012e012c06]⟩,⟨2,0x1fc1545a8ec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a8a1e833e0,0x110101001102,[.raw 2 0x35ddf5f 8 0x13502012d020104]⟩,⟨2,0xf1d0d80ac,0x1011010210011,[.raw 2 0x1d77df5 14 0x12d020a02010601360134012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8087.length) := [(0x18540e66cb08,1,17),(0x8a4f0c92d5c,1,24),(0x15db04759834,1,26),(0x12117ba53810,1,29),(0x3af235bfc158,2,29),(0x2eaa9b0327ac,3,14),(0x4ec17631d2c,3,17),(0x7bb3aa22874,3,18),(0x39677f4bf3a0,3,33),(0x1da22014e28,3,40),(0x24b34b45478,3,42),(0xbafc1cfb1d40,4,46),(0xbaecb4c0628,9,33),(0x3be8aafff004,10,46),(0x3122663c8b24,10,55),(0x19fa7c98e3c,12,24),(0x728c3b52c70,13,13),(0x15543ed34ecc,13,49),(0x10215de144,13,54),(0x2eb41858748,14,14),(0x239dadbcb90,14,33),(0x12bc3be6b25c,14,48),(0x1b0dcb28e8a0,14,52),(0xd9b96bc9c58,14,54),(0xa877f96a06c,15,49),(0x154f6f865136,16,48),(0x6858b35ae14,18,48),(0x229aea4630,18,52),(0xa14de3a73a,19,49),(0x8ff8db715d0,20,20),(0x2167cca2b8,20,29),(0x8159ca389dc,20,50),(0xb5041671910,20,52),(0xe6945a62cac,20,53),(0xe968cfb53e8,20,54),(0xd677c1b898,22,24),(0xa4654e8d60,22,29),(0x98bc70aa4b8,22,48),(0x79cc40adf44,22,54),(0x77e199667c2,24,46),(0x7f0a50fbe94,24,49),(0x8f27ed16afe,24,50),(0xbefb0910cac,24,52),(0xba41fad2a4a,24,53),(0xfa704084a0c,24,54),(0x9e5a8336e9e,24,55),(0xbaecb4c0628,25,35),(0xe0158c2648,25,49),(0x1055a1b76b6c,25,50),(0x1ac2d851444,26,26),(0xf06ad73a70,26,29),(0x5c059d2b8dc,26,43),(0x238399275b6,26,48),(0x6326ad42d9c,26,49),(0xf4cb3fd205a,26,50),(0x38b627465bc,26,54),(0x36c6658a178,29,29),(0xaa22d7c4228,29,33),(0x9e93e3d1b1c,29,46),(0x206cd75ca878,29,50),(0x1d6c5bfd9bcc,29,54),(0x1b143de734e,31,48),(0x396a5c56b68,32,32),(0xc52ebbba068,32,36),(0x11d2bb0c6648,32,46),(0x11b3dad1f322,32,50),(0x87da2f1130,32,51),(0x19a70d80e0d0,32,54),(0xb0a66d240bc,33,49),(0xe6c79917e38,35,51),(0xb725a0c058,39,52),(0x7376e36f68,40,52),(0x376c1e7a78,42,48),(0x910fa036529,43,49),(0x3ce927fcc112,46,52),(0x13439c0af882,47,48),(0x1d6c886239e8,47,52),(0x576ebbe511f,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8087

namespace W113Vega13.C00.N8089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7e59019a7273dacb881c82,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,0x52aab8ae940274b52ccf5a,0x1001101111002,[.raw 2 0x1f5d57f 21 0x5320a310a24021f021d0218021402120f11013002]⟩,⟨2,0x5a59d9fce7d82ca5a2cbb0,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020134020904]⟩,⟨2,0x4dec4db7ab3cdfbce96df0,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205320a310a24021f021d0218021402120f11]⟩,⟨2,0x1ca79d50566af072edbb74,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x11b39f74ca7469facb45e4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0xb9473035ccbd8e908481b6,0x110001021011,[.raw 2 0x35fdf75 30 0x13602323546343733233278300f2f042a1420221d061972180e0e01ff19]⟩,⟨2,0x150d75a839ea303a30d0a8,0x110001021111,[.raw 2 0x35fdf55 8 0x136020204013302]⟩,⟨2,0x2f3ca5c0df1380ba96f402,0x1001110120100,[.raw 2 0x1f577df 30 0x323546343733233278300f2f042a1420221d061972180e0e01ff19013602]⟩,⟨2,0x108faaf0979e8460a3840,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x132020f300a24021f021d02180214021214030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8089.length) := [(0x70a2e3afa285253491cd0,1,39),(0x40212d8db3ebf7a09f58464,1,47),(0x38e26123456c2b72cee0886,1,54),(0x44cf61ba8958b0774cb0c8,2,39),(0xf184313516b6170c61ae50,3,15),(0xbfb55943c97f909b5cbe0,3,38),(0xe432f53f87d8d31171c7e,3,40),(0x28b9130354fd66748b1a45e,12,43),(0x1c3745b4f6cab90561efe5a,12,46),(0x10d18503f6a9c9558ad4dd2,12,48),(0x75786d470c0b97c5d129d0e,12,54),(0x5abfc98c54e4e521cee68a,13,50),(0x90e9168c08bd41dae94f4,14,39),(0x28356f4d454b15f7b6ed724,14,48),(0x99833a38832c296d6ab9ba,14,53),(0xb7ea514d1c7f663557c10a,16,46),(0xc51e1f368b0d2dbd1e88d8,17,50),(0x2a78ca06b36abcb3847b4,18,20),(0x1a56933879a24380a5ca9a6,18,46),(0x201c301a59927fc9116c4e,18,48),(0x10d4ebc7d9ced8c890a634c,18,50),(0x11ec2c664317482b057b864,18,53),(0x93437feaca2a68f3c2456a,19,46),(0xeaef50da3bb481e6d76df2,19,48),(0xb46b11b65463a44fc72282,19,53),(0x16f63b0136afd96a8bf3670,20,36),(0x5835674414afd5f506688c,20,43),(0x240609d1aa2a40235ab25ce,20,44),(0x2e4bd646601a7110f72f0a,20,46),(0xca4ff36b095200199d680c,20,49),(0x16f3c7eadee31504a33570,20,51),(0x186996f91a4c8c539bfde00,20,53),(0x1d5437460d37229be6bba8,20,54),(0x3b20c86be0368dda7bf4f8,22,36),(0x3edad8766d6a38dcbf8ca,22,39),(0x124f5707f6011da1908b720,22,46),(0x16de9dd734dd91c8c670100,22,54),(0x1b82cb974d080b17c5c4138,23,36),(0x78fa67c4e32757cc498b02,23,50),(0x748a551244c8c38b98f098,24,24),(0x3558ef8b4a87246752e3cfc,24,36),(0x19c7a39aa99a034377327b4,24,43),(0x6128a185eb682ca7b3bde2,24,50),(0xb9d57ffa777c0d4a934e,26,46),(0x68265046b0b14498056efa,26,48),(0xd03335412c1f00e5795e04,26,50),(0x3023ba9c724ad28e8cf5ac8,27,50),(0x4408bb3ede8b116fb31ba14,29,36),(0xccfb43d3b55200fdef444,29,39),(0x24827ec413aff8f4f82e0b6,29,43),(0x1d2a08b204377057094157e,29,44),(0x27fb64778c6a4ca340d504,29,47),(0x7399437c7e3a126510f458,29,50),(0x928eb21cd7b6fe46d9a76,29,51),(0x20ebc30e7292b20930571f6,29,54),(0x28f54ff28f7dd4b87e43e08,31,36),(0x8f9a821b84f7d2a43e92e6,31,46),(0xd58aec22f7c6352a496140,31,50),(0xc4228935eed9afc9bb51b0,31,53),(0x6f1bb93db6677c6fbf0b7c,31,54),(0x7a6cac61fd144d0bda446,33,39),(0x364e6f7fe14126ce73c388,33,53),(0x6490e1e1302f111245d54,33,54),(0x144e46f4ff9f806becb520a,36,46),(0x85f6e813ebd1e846d15348,36,54),(0xa066562031149cc835fe7,39,50),(0x1a8d9865da4f5fd49ffbba,39,52),(0x3dd78286329f3ff50c02,40,49),(0xa801b0c9f6a659a499212b,43,52),(0x13e69a96aef8f951f5a85f2,44,52),(0x45f5e15d9949d83cb706e3,46,49),(0x1b73145cbdbb360c2fea7ba,46,52),(0x3d0f7ca2247e081adbf0229,46,54),(0x71241511bbda42bc978b748,47,49),(0x91e1b97fe9e500c451292e7,49,53),(0x1b01f0be7f3ff394e081102,49,54),(0x9a86d0e85cc491e861109f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5a015f277eb120301391bc,![0,3,-1,-2,2,1,0,-2,2,-4,-1,0,0]),(0x3184fbc8d9cb8464725e44,![2,-1,-2,0,-2,2,1,2,2,-1,-1,-3,-4]),(0x2de119f31f756821ac64,![33,-7,-24,30,16,-10,-40,-4,5,-24,32,-28,29]),(0x3cbfe475dbcba13d6734,![38,-2,25,-40,-9,2,-20,4,-40,-30,6,14,-14])]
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
theorem conclusion : AffineWireTree.Solves t8089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8089

namespace W113Vega13.C00.N8091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,52241,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x34090,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,5885,0x1001101110002,[.raw 2 0x1f5d5ff 29 0x5370f360a341932052f052e0a24081d0617041602132d170130020304]⟩,⟨2,90560,0x1001101111002,[.raw 2 0x1f5d57f 25 0xa370a361e31052f052e0421021d0617061402122815013002]⟩,⟨2,0x2915d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c05b,0x110201010011,[.raw 2 0x35fddf5 10 0x137020a040136020304]⟩,⟨2,76742,0x110201011011,[.raw 2 0x35fdd75 10 0x137020a020306013602]⟩,⟨2,33555,0x1001210100100,[.raw 2 0x1f777df 10 0x136020137020a020306]⟩,⟨2,0x1bf93,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d020134012e012c020108]⟩,⟨2,42993,0x110010000112,[.raw 2 0x35f7fd7 25 0x130020a370a361e31052f052e0421021d0617061402122815]⟩,⟨2,2154,0x110010001112,[.raw 2 0x35f7f57 29 0x13002030405370f360a341932052f052e0a24081d0617041602132d17]⟩,⟨2,19555,0x110020000111,[.raw 2 0x35fffd5 12 0x1300201340133012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8091.length) := [(6632,0,0),(13722,0,1),(13035,0,2),(13002,0,3),(13052,0,4),(13151,0,5),(13568,0,6),(12753,0,7),(12830,0,8),(13201,0,9),(13619,0,10),(13114,0,11),(13150,0,12),(0x21b0d,0,50),(5894,1,1),(13138,1,2),(13147,1,3),(13337,1,4),(13028,1,5),(12743,1,6),(14341,1,7),(13741,1,8),(12983,1,9),(11914,1,10),(12869,1,11),(12208,1,12),(6584,2,2),(13176,2,3),(13386,2,4),(13018,2,5),(12964,2,6),(12963,2,7),(13115,2,8),(13123,2,9),(13164,2,10),(13384,2,11),(13459,2,12),(6596,3,3),(13086,3,4),(13238,3,5),(13156,3,6),(13188,3,7),(13187,3,8),(13214,3,9),(13144,3,10),(13098,3,11),(13228,3,12),(0xa2ba0,3,15),(0xf1817,3,32),(42604,3,33),(0x40422,3,47),(0x1f629,3,53),(6370,4,4),(13068,4,5),(13468,4,6),(13100,4,7),(12901,4,8),(13528,4,9),(13232,4,10),(13362,4,11),(13208,4,12),(0x1df8f0,4,46),(6718,5,5),(13130,5,6),(13433,5,7),(13438,5,8),(13018,5,9),(13136,5,10),(12726,5,11),(12843,5,12),(6388,6,6),(13532,6,7),(13518,6,8),(12831,6,9),(12776,6,10),(12852,6,11),(12786,6,12),(6085,7,7),(12774,7,8),(13078,7,9),(14309,7,10),(13066,7,11),(13681,7,12),(6473,8,8),(13256,8,9),(13724,8,10),(12960,8,11),(13330,8,12),(0x1d9634,8,46),(0x377b2,8,50),(0x29d96,8,53),(6493,9,9),(13080,9,10),(13335,9,11),(13379,9,12),(6012,10,10),(12742,10,11),(12293,10,12),(0x1551d0,10,55),(6892,11,11),(13604,11,12),(6580,12,12),(0x7f909,12,32),(24543,12,38),(0x4a7e53,12,48),(0x69646,12,52),(8641,14,39),(0x84789,15,49),(0x19e8b,16,49),(0x50f05,16,53),(0x1c669,18,49),(0x20e55,18,53),(27251,20,32),(4103,20,38),(6310,20,39),(32896,20,44),(0x3cd0d,20,46),(67377,20,47),(32235,20,50),(0x50512,20,53),(51354,22,46),(7380,22,47),(32115,22,48),(0x2472c,23,46),(0x3386e,23,50),(0x15c1a1,24,36),(0x9a141,24,51),(0x4addd,24,55),(0x18ce3,26,46),(0x5a754,26,49),(71028,28,46),(23576,28,49),(0x1fb17,28,53),(0x1d178,29,36),(5481,29,39),(0x85c7e,29,48),(0x80d2d,29,49),(0x7c3b9,29,55),(0x7bf51,32,36),(0xbb061,32,46),(0xdec4b,32,54),(0xaa5f6,32,55),(0x196e8b,33,36),(25331,33,39),(0x66a61,33,46),(0x114601,33,49),(16198,33,53),(0x7361c,33,55),(0x3f4a3,36,47),(0x2602f8,36,55),(14874,39,48),(6020,40,50),(22213,43,46),(0x3a4b4,43,49),(0xaf124,44,52),(0x111742,46,53),(0xd2455,47,49),(0x2e46c,47,53),(0x233d5,47,54),(0x123a9f,48,48),(0x13d223,48,55),(0x158185,49,53),(0xd3917,49,55),(37505,51,53),(0xe9b11,52,53),(0x65d59,52,54),(0x220e67,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(814,![10,13,-15,0,-8,22,11,9,11,-13,15,-40,-30]),(226,![14,-40,3,0,4,-6,-15,34,17,-2,-37,-3,-21]),(872,![17,4,-19,0,40,-8,-30,-12,14,-34,9,0,11])]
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
theorem conclusion : AffineWireTree.Solves t8091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8091

namespace W113Vega13.C00.N8093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b0c92b9e63a34dac,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1330201300206020306]⟩,⟨2,0x1207f48ef54b24444,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,0x1e4d042baea46d4b8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x12c2b89663830e6f0,0x1001101111002,[.raw 2 0x1f5d57f 21 0x5360f310a240221021d0217021402121411013002]⟩,⟨2,0x250c760a80b356138,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x769f571f7274c8a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5ed114f42baf0474,0x1001210100100,[.raw 2 0x1f777df 10 0x1360201380203020106]⟩,⟨2,0x1ce41361e6be72fac,0x1001210101100,[.raw 2 0x1f7775f 10 0x1360203040138020104]⟩,⟨2,0x15011cd056c14ff0c,0x110021001111,[.raw 2 0x35fdf55 10 0x1300206020306013302]⟩,⟨2,0x418ed8f171b63a0f4,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020134020904]⟩,⟨2,0x23caea3a444f1cec4,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205360f310a240221021d0217021402121411]⟩,⟨2,0x65d0e3e90c7158cc,0x1001010101112,[.raw 2 0x1f77757 14 0x13601310130020302010a013802]⟩,⟨2,0x2e35485ce7f43441c,0x1001010121110,[.raw 2 0x1f77757 10 0x1350203020206013802]⟩,⟨2,0x8377aa85dbe9e0070,0x120101010001,[.raw 2 0x37dddfd 8 0x138020137020104]⟩,⟨2,0x3fec9fd206896e08c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8093.length) := [(0xcc24a24d61ec0f5c,1,38),(0x2c290e4f8cb415cf0,1,39),(0x49810c8a33936f234,2,39),(0x130a12df2202d71990,3,22),(0x2d09963b324d101cc,3,40),(0x93465cc432b4097c,3,41),(0x2ae31f8fbf8c89604,3,42),(0xa48443aa855205c28,12,12),(0x11b1410c71a99d1e28,12,17),(0x95671b41d68d8eae0,12,33),(0x1ff95d898814cc68b0,12,43),(0x241182a12f9319e24c,12,47),(0x181e7412978200b028,13,49),(0x15c271812eb56c46d0,14,48),(0x9f2abed778243cdb4,15,49),(0x5cf04f518e76be8b4,16,48),(0x8a899801a4c3a0d0,16,49),(0x582a962a48f7f45dc,17,43),(0x76226e9984e7944,17,48),(0x75b427f1bb2202c44,17,50),(0x63273beafac9c6640,18,52),(0x795946315dcaec2e4,18,53),(0x582a962a48f7f45dc,18,55),(0x6757fc1656d74ea84,19,48),(0x99ba4579a4d935db8,19,53),(0xaf95be3081b0885c0,20,36),(0xd4e7956397e61fe8,20,44),(0xa726ca2e75967a634,20,53),(0x8daa615286cbff044,20,56),(0x14eecce3fa73a474,22,39),(0x103673ffe36e14de74,22,48),(0x87dc5d28063172eb8,22,49),(0x23ccc0d65de7e616e0,24,36),(0xee44a488ae805dcde,24,53),(0x1122c15be53dacabc,24,54),(0x3cf0ab8526c3a6a48,25,36),(0xc98b25b38b0cc268,25,52),(0x51afa7f005cdbe0fc,25,54),(0x25550393e942c8180,27,50),(0x69eecccc84ab23358,28,50),(0xda55e1e139dd8ce4,29,39),(0xced8e2894abd89820,29,43),(0x5ecd10c16b673b1ac,29,47),(0x34a6dfd60a4e7661c,29,49),(0x7add99e34d0386eb8,29,53),(0x1a6e98473675b68a78,29,56),(0x17c47535336d8f7d8,30,50),(0x4ec67ceb30f5f9f8,31,31),(0x60f5f257881fb8ce8,31,52),(0x21d34cdbf815904fe0,32,36),(0x5626cab9c0c0c1db8,32,49),(0x3290ce1a4a15ce440,32,54),(0xca329d5e7c6b0aa8,33,39),(0x11059aabb2560a50e0,33,43),(0x1eff2596fa8ae5614,33,47),(0x34eab452b49aaa5f8,33,48),(0x1588c245e7165adb94,33,53),(0x142b79a691f028fc80,36,55),(0x2e900ea2e6891f1c8,36,56),(0xf7f6559ac59aa286,38,46),(0x1808b7178964886e,39,39),(0x229abbf5c19da82,39,50),(0x49084f56b3ec656c,39,52),(0x1f0561f1084b69bf2,39,55),(0xcf3d0abc9f46d30,40,46),(0x4f956e84b91cd8c4,41,49),(0xe6b0df3ae0838145,42,53),(0x18c6474bbb357823b6,43,46),(0x72aeae047dcbb852,43,47),(0x195287b28224d2630,43,50),(0x1781b74049a90fe1e0,44,54),(0x18096081cb26ee67e6,45,46),(0x125c1d4d3e9c4d4c62,47,48),(0x36e8e228948195fb6,47,53),(0xd758145e34fc61502,48,49),(0x214c1a6ca34e89d7e5,53,54),(0x227dc060d3dd3950b8,54,55)]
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
theorem conclusion : AffineWireTree.Solves t8093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8093

namespace W113Vega13.C00.N8094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xfc12761f18e960ff8a,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1340133013006012c020304]⟩,⟨2,0x7984753a4b7921ba778,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13401330130020308012c02]⟩,⟨2,0x20f088f40d73fd3f86a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x2ad35e818e008b77c0c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x649662f66c06fe4298a,0x1001010201110,[.raw 2 0x1f77f57 27 0x138027d327d30192e0429012801fa2432200a1d281c0a1901fa15]⟩,⟨2,0x27bbbc834403242333c,0x2001010101110,[.raw 2 0x3f77757 6 0x13802012f02]⟩,⟨2,0x22316efbe726b2dbd7a,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x44c454b4783eb432046,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205360f310a240221021d0217021402121411]⟩,⟨2,0x386659c7f195520426,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x142c695aede9e28ceba,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012f012c06012b02]⟩,⟨2,0x11e6ba4bf8905e368e,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1380132012c0224020a0a012b02]⟩,⟨2,0x242cef806c90ff972bc,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013802]⟩,⟨2,0x260580d03fe5e01126,0x101001210011,[.raw 2 0x377ddf5 14 0x132012c012b0201080137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8094.length) := [(0x46284f18acc35896174,3,15),(0xe0dd8bfe08cc7793e0,3,17),(0x86df24f92103bbfb4,3,38),(0x287a613d3fe21f34fbc,12,33),(0x244484df28c0dd4d91d8,12,56),(0xb5b192262a070914758,13,47),(0x5f1a7243def963c62d0,13,49),(0x411bea57f8da4ffda0e,13,56),(0x28e2ddc1266a54a1a6,14,39),(0x920c4582b3ac4268ba6,15,49),(0x908ca273ceae1a4b940,16,47),(0x16c5a93b523b64c591f0,16,48),(0x4dee005259213ff20d8,16,52),(0x87673617943b49a8bba,17,53),(0x10b1ce1a648e69594d2,17,56),(0x5740eba01ef4c169610,18,48),(0x123470a360ff130206c,19,47),(0xc48c0cd1114f0f6d418,20,53),(0x1beb2ddc120ebe5c5cc,21,50),(0x39548b17085bf738d66,22,48),(0x251db797a6fe6e2bf3e,22,52),(0x1b671f708200df1d5320,23,36),(0x61a0954ef8c39bfb660,23,55),(0x657b9e659e3565ee2b68,24,36),(0x9c0dcb8cf375319ba54,24,46),(0x874aeee55e35d2de532,24,49),(0x18ac7989088df46bae16,24,53),(0x1a9a3c138839fcf2770,25,47),(0x20a0c7be58bb698bf0,25,52),(0xbef8a6cd65006cbdee,25,55),(0x185ce19f83610c2aec2,26,47),(0x1d615f51758a0674cea,27,46),(0x2992c1fead386e1038a,27,50),(0x1bcf5458c4f9eb47b430,28,36),(0x1b9b594e14e408c1d72,28,50),(0xc43c4bc18dea412724,29,39),(0x9b4266fde7f0eb491a,29,40),(0x52d78e24f5e7bf0a3d2,29,43),(0x5f01672851a1d37423c,29,46),(0xd9724aee4e0ec519eae,29,51),(0x29a48440af68a29046e,30,55),(0x19872928b3ef36c84f8,31,31),(0x6812eb099a31ad81e64,31,44),(0xc7af7c2953e28604d6a,31,55),(0x1a27a22b2a4248fc2da8,32,36),(0x18063480ae66a057782,32,46),(0x4689d4623a3af9207ae,32,54),(0x17bc22bb924d3fa642dc,33,36),(0x3d9912c908d3415d6cc,33,43),(0xd6105b2ed9f4389fe62,33,47),(0x6df3f86ba4f342de558,33,52),(0x87814115511d2950a0e,33,53),(0x177b250ca1ed925259a,36,38),(0x3686aa26c7facb2069,38,44),(0x22440e088f9e11c35f3,38,46),(0x56c65a120ce666a667,38,49),(0x63a74a768acf6bca4e,38,55),(0x42f70e9ef7b4cfd62,39,39),(0x10a98b630188b1af8e6,39,48),(0x1d839ea985688e37d56,39,52),(0x2702406b5baa08abbc,40,44),(0x217f7c84b092a37bce0,40,49),(0xf5b72a57b74c1968e1,40,50),(0x1a727cc7a097d9cb858,40,55),(0x2d19970172662889c3,41,50),(0x18ed1650ef8da7756c,42,50),(0x1940078f93ec507702bb,43,46),(0xfe6214bf15c1c18269a,43,47),(0x1cbeb88e34dcfb83f36d,43,49),(0xa46d303f1febdfd870e,44,54),(0x738b5e5a4313c0d84fe,46,48),(0x8f2df461da2000fdc15,47,48),(0x995cc10ff1421060e9f,47,53),(0xf04546eaee21b8e18b3,48,54),(0x135aaecfcb49989dcd5,52,53),(0xd1c68271dfc439eaee2,53,56),(0x4b27d2fae557d6fb177,54,55),(0x2bb08e2e0c1c60a804a,55,55),(0x985ec1fd04964721cbc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8094

namespace W113Vega13.C00.N8100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1196ab8b28c5dec48,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b0205390f3705360a353c3405320a31232f0227061f0c19100e3c0c691b]⟩,⟨2,0x28c45592237b12728,0x110001021011,[.raw 2 0x35fdf75 8 0x135020133020204]⟩,⟨2,0xf09cbc4f0ab022d4,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,0x2eb0a21ae000b780,0x1211011000011,[.raw 2 0x1d75ff5 31 0x5390f3705360a353c3405320a31232f0227061f0c19100e3c0c691b012b02]⟩,⟨2,0x6a9d210ed5e07038,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa5a6fe39ee1ef1f4,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1363ef1be55de8d90,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8100.length) := [(0xfbe26232f522a3ee,1,39),(0x7c2c2ad2ad9004b58,1,43),(0x4874e89cacf49f658,1,46),(0xbd4ffd3ec38e94804,1,57),(0xc802fc7e5d64bb1e,2,39),(0xf0bb04921fe15b60,6,39),(0x22a46cee140a06848,12,17),(0x62346d44153b71488,12,18),(0xedfc4999bf205980,12,24),(0x110305c3772a25b60,12,26),(0xa11546fc9d4fe1a,13,52),(0x1338501115f4c2e0,14,14),(0x1ebfa1acf897a933c,14,56),(0x113ff185ca8928868,16,53),(0x2eda9e56cb6aa58,17,24),(0x217eda596b5a7b4f0,18,48),(0x3c5b76f0097b3db98,19,48),(0x128e579a0050c927e,19,50),(0x26fe9ff0835dcd50,20,31),(0x77ad05e4314faea30,20,36),(0x1c0c961832d6a502,20,39),(0x138561c4820df24,20,40),(0x18480031eb2d04858,20,46),(0xe8fc1180416d19c,20,47),(0x4f239e5be6ebd41ea,20,52),(0x905c5b389653f458c,20,53),(0x951329cb1b6a0dc,20,55),(0x200ead1c585d97c,21,39),(0x13443467c5811ed2c,22,48),(0xac84ec6cb4d7451c,22,53),(0x12e1145d73a789e60,23,36),(0x122a42754b50e209c,23,51),(0x19a03cfdb5bd72f08,24,24),(0x5c73e1b98d51abd0c,24,46),(0x5082ca220a751176c,24,50),(0x27a891badb42f4634,24,51),(0x227c9731ed732cbb4,24,52),(0x3317cac7418e16ad8,24,57),(0xeaac5e6ae9132d48,25,29),(0x211b52c471cc98d50,25,46),(0xeb18ba4d60381c30,25,48),(0x1cde4a95e6d00d52e,25,50),(0xd762f0f82aad0e8c,26,48),(0x3262fdf1afd0417b2,26,50),(0x103a1b7aa4418b720,28,36),(0x2fab345d914580b4,28,48),(0xb10ec72e39a34960,29,31),(0x26e3864d5a39f994,29,39),(0xaccc322023be912a,29,49),(0x56ba85957be3643d0,29,50),(0x54d08c7162a54b99e,29,57),(0xdb3fdeb9cf265c18,30,36),(0x43f53725f0abbfaf4,30,50),(0x4da1f94a7cced09ac,31,48),(0xcf130a90d75cb700,31,51),(0xf9304c7d3a4256c,32,39),(0x6387bfdd866f54bb8,32,46),(0x2f289799163cf6100,32,50),(0x2e57c3a715cef1af2,32,52),(0x59cb71397f8e53524,32,57),(0xe02d16dee2790a,33,39),(0x2bf77288cbf02233c,33,46),(0x3989ec9fffbcd17c0,33,50),(0x52c2b1a5dee00ad8,33,52),(0x2e1ceb1942e245a0,36,41),(0x62f1dd8e8762aa96,39,48),(0x10a5ebab995203f,39,53),(0xdf66235f19f0636,39,55),(0x36564919cb09ffa5,41,50),(0x275fb48259634b58,42,50),(0x21f54a5fb5f50e238,44,48),(0x4a67750f2dd2631ec,46,51),(0x824dce4d34696142,46,53),(0x75712dbe321474ea0,47,53),(0x2f5471907280212cd,48,52),(0x7504ef46dbf009d54,48,57),(0x773d1917db49abb03,49,51),(0x72afe3b5106dc6a8c,51,54),(0xaecb16de63c20c7ed,51,57),(0xb353ae556526cd23,52,53),(0x6793642ce46945fa4,52,56),(0xc8b2d20e5a717e176,53,53),(0x306f8c93e0e5d6c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8100

namespace W113Vega13.C00.N8101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x25c9b6d3e2f9c9b83e8,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa3705352334053205310f2f0127061f021d0619080e320c3c19012b02]⟩,⟨2,0x4d9bbc90476765859c4,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a3705352334053205310f2f0127061f021d0619080e320c3c19]⟩,⟨2,0x22199892f6ae1ba91dd4,0x120101010001,[.raw 2 0x37dddfd 12 0x13802240401390203020106]⟩,⟨2,0x25c11a484869861c326,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,0x11bcf7ee7b93110a1802,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e37143301270a240821021d02180a173711]⟩,⟨2,0xb33d4d75c82ca39982e,0x110010000112,[.raw 2 0x35f7fd7 23 0x13002053605320f311424021d02170214021202111913]⟩,⟨2,0x5b6053c6f2e959e91c6,0x110010001112,[.raw 2 0x35f7f57 33 0x1300203047d36078432082a022707842401821d64181e171e1432121e1107cf17]⟩,⟨2,0x8daeafae69b56df0df6,0x110001021011,[.raw 2 0x35fdf75 8 0x135020133020204]⟩,⟨2,0x42f664ee2a0f0b70ff0,0x120001011011,[.raw 2 0x37fdd75 32 0x1350204a63932364b2f4b2e082a0227039024501d0a1b6e181e17281405bc19]⟩,⟨2,0xebe38d848a9a75d152e,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,0x54a6eac40bf7c6d7ba8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2d31d37799b2ba41d4a,0x1021110100100,[.raw 2 0x1f577df 32 0x4a63932364b2f4b2e082a0227039024501d0a1b6e181e17281405bc19013502]⟩,⟨2,0x8880aef78a811f7c900,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x428eb32651df1afea88,0x100101211001,[.raw 2 0x37ddd7d 29 0xa371435233437320f313c2b012750240e1f021d06173c170139020104]⟩,⟨2,0x9b7162081bc73e49e1a,0x1020110101100,[.raw 2 0x1fd775f 12 0x13902240203060138020104]⟩,⟨2,0x126aa28f97bbde049d6,0x110110201100,[.raw 2 0x35d7f5f 23 0x53705331e30232e0128021f0a1e0a183c110132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8101.length) := [(0x7ea206d8a559195489c,1,39),(0x31dc45e56c02881150,1,40),(0x4e818b1fb8966707502,1,42),(0xee378c52f8df2b56b7c,2,39),(0xdd37b1df4e407840b20,6,29),(0x245461fb73a51f6f8b88,12,14),(0x1058cba1d10951b77cb0,12,16),(0x1c28e36738095d8784c0,12,18),(0x1b32ff11185a387859c0,12,26),(0x24c02acaa7c853eee8f8,13,50),(0x83260a2f543aac96368,14,14),(0x2986e85d1bd5bebe9ec,14,43),(0x4934bf8da7a4ea587544,14,48),(0x15191fa7919f9ce10c22,14,53),(0x17997dfcfcbd4746a028,15,43),(0x37975169644cb0ec406a,16,49),(0x110f31eb2817b010c1d8,16,53),(0x498de86c0452466e354,17,17),(0x481667bb932197c530fa,18,53),(0xf3bf184a19446eed152,18,57),(0x188a5d2fba7d245d2da8,19,43),(0xbdec7e01e5b5da7fb64c,20,36),(0xb62f9f34b17145aade,20,39),(0x4aee8d1e56056ec3d8,20,50),(0x16de6b5b4fd4f5e67d70,20,52),(0x103a7aff186f5bf66f2,21,39),(0x10b60479afef1478d04,22,39),(0x2497ece4d20f99ecabe,22,46),(0x2ae0046c923dd2c22f5e,22,48),(0x2ddd2eb2034caa04604c,22,52),(0x2973d10dd9d6baaef39e,24,50),(0xf9844ef6030ab310d72,24,52),(0x75da675791da646d40,25,25),(0x7f43f95097e4f5a89fc,25,29),(0x17bf8d74cbf24ab08f6c,25,31),(0x980acb24af4e2b2630,25,33),(0x3c584832d8e5f8b589cc,25,36),(0x1a9fe1fae383bac58bdc,25,49),(0x4a28036eedfbdf2fe880,25,50),(0x7a5b1e7060960321e7c,26,36),(0x66d955b9719502ac276,26,43),(0x12f9177d396dfa6d0ab4,26,50),(0xf2197ff1bfbe07b6134,27,29),(0x5206424a72128609d68,27,43),(0xb9c7c13a593bc9db960,29,29),(0x652e69851e78054c7b6,29,43),(0x8b81abc139f938ae714,29,55),(0x1c60c71d3d4534049224,30,36),(0x441a7e7244104386b8ca,31,53),(0x4391d793cb6275d7b642,31,57),(0x32772bb755e9c9b8d1d0,33,43),(0x114e9a5f4f110c2bf9d8,33,51),(0x2e82afcd1a9851dcb2c,33,52),(0x2d654a615b4afc02a6d0,33,53),(0x325e7331a66f4d278f6,33,55),(0x8a9443439dcb1dec3a8,36,38),(0x22bf065014497d17336,36,40),(0xf098080d01dcab1404,38,50),(0x3bc43725fa6280dbb9,39,39),(0xdc1def18de692351be,39,48),(0x2af68dc0bfd24ace835,39,50),(0x16483fe505a16be69d4,39,54),(0x4da91e98c4c7e5fb53e,39,57),(0x324c1677c4c6aa60684,40,50),(0xd08a5b1650abae36aa,41,50),(0x419c5fcb77d04e42c3f,42,43),(0xadd0c3ca743f4656f2,42,48),(0xa6bc2cd9fe72fbe9da,42,53),(0x2a5dde5627fb0648c66f,43,48),(0x10b1ed71b1784b81ac95,46,48),(0xdf1fb63ff015024c88b,46,57),(0x301cfa69898763eb09db,47,53),(0x233dc5df19dbaec16f7,48,48),(0xba7f0dda7891458df353,49,57),(0x5127317e8c43b046bc9,51,54),(0xaa76fb3c4f7b4d5b6a5a,54,55)]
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
theorem conclusion : AffineWireTree.Solves t8101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8101

namespace W113Vega13.C00.N8102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1218c4a605beecb5f4,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,0x2b7af1afdd469a5694,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa380537053505320a30052f0a24022008181413012c02]⟩,⟨2,0x8106ef92b05e5b130,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f380a370a3523340a31192f0127021d041902170e0e3c17]⟩,⟨2,0x6ed43988c3bdad8b4,0x111021000011,[.raw 2 0x357dff5 23 0x12c020a380537053505320a30052f0a24022008181413]⟩,⟨2,0xc9185a81dd18dd794,0x110010000112,[.raw 2 0x35f7fd7 23 0x130020a38053605320f31052f052e041d041702111913]⟩,⟨2,0x789a3937b0e5efe24,0x1211011000011,[.raw 2 0x1d75ff5 27 0xf380a370a3523340a31192f0127021d041902170e0e3c17012b02]⟩,⟨2,0x8d5fa7a252faf3078,0x1001110120100,[.raw 2 0x1f577df 8 0x133020204013502]⟩,⟨2,0x1c34c14031f1f1e468,0x110001021011,[.raw 2 0x35fdf75 8 0x135020133020204]⟩,⟨2,0x1172f72a96798cea0,0x111001210001,[.raw 2 0x357ddfd 19 0x5034503201292a200a1c0a1a0a0e690f013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8102.length) := [(0x482fe100c87ba44c8,2,39),(0x2cf92450198bb84e14,3,20),(0x5658745a26311b9ac,6,39),(0x8f766eaed1699eded8,12,12),(0x1e3c5243009a7ea650,12,17),(0x45e27f3840d7f913b4,12,24),(0x614037315713fe4358,13,50),(0x837526caf50329eb08,13,53),(0x3871a5e77b501c608,14,39),(0x53ed692e0b44a95ac4,14,48),(0x17954aaf1b3cab70f4,15,53),(0x16d6fe5508de07295c,15,56),(0x38082506231a6b0262,16,53),(0x664b64373ad908780,18,29),(0x38277c1c9088b1a3e4,18,48),(0x300e72c7cd9675391a,18,50),(0xf83f1727db25e7406,18,53),(0xaf2f61f77f21a8678,19,50),(0xaadf365e73bca9e80,20,31),(0x6e61a0fde44ee55fa0,20,36),(0xf1e2921804d3f5328,20,43),(0x31efe4c525e95bbf46,20,49),(0x4db97477a4be2ed500,20,52),(0x4adb007f973f26f396,20,53),(0xdb19f87f7f3022318,21,36),(0x7bf65d907eeae4858,21,52),(0x1453e2337e3986d370,22,52),(0x19c1e1e648c0dd5b38,24,24),(0x5e6dbe48c95926039a,24,47),(0x1e7ec7a40a473664ec,24,51),(0x683e0dc119cddec342,24,56),(0x75ec348785e910ad0,25,46),(0x47a3143762bb81267c,26,46),(0x1ee61fa2da706d28ee,26,50),(0x1d83cff354542c2f88,26,56),(0x1aae4dce5c916270,27,46),(0x100af2b869ae1867fc,27,50),(0xa3e12a628713a4234,28,46),(0x8b4465fb0a35512f0,29,29),(0x20870723dfaf22a900,29,31),(0xdba0b78588bf526f0,29,33),(0x33612803cff6cbdeb0,29,36),(0x39e0b8c3e7000f363c,29,43),(0xfa5a710e61a8e36dc,29,46),(0x2335fe4c7f5533707a,29,53),(0x100346288ebbb674cc,29,56),(0x144522a384c3fbbdc0,30,46),(0x4bdebe5ddcc98ad4e0,31,48),(0x3b86a4ed67c6dccd1e,31,50),(0xda33e33962b0345cb8,32,36),(0xf9fbb7cea962458fc,32,46),(0x32bac050fde80d8d08,32,49),(0x36df207f8ffe17f2c,32,52),(0xbb5a6e25829abe3a4,32,56),(0x30f7f0d4417d4a090,33,39),(0x4bd50f2c8d085a9884,33,46),(0x5a08c46584e18abaf4,33,50),(0x1fdf6bf8a699fd13b4,33,52),(0x76d8c1671bb2d55a98,33,56),(0x127fdc7a7564a0a06,36,41),(0x1a96def3f63e68d982,36,51),(0x624372b4ba3bf2098c,36,54),(0x61f37c501d80b1a2a,38,46),(0x13a15aeec1551298d,38,50),(0x4ce8fe6e1f4895e52,38,52),(0x7826ee21da51af84,39,39),(0x659ac2a6ea4f85658,39,48),(0xb3db9f30c1f1107de,39,50),(0x9add4cbcde345516,39,54),(0x29f10100c11252b3a,41,46),(0xd96dd2cc60714bb4e,41,50),(0xb9c3e39a4bf277a44,41,56),(0x41c9869afd0c8b16a,42,48),(0xa906fa586bd7e960,42,50),(0x25cb66d3c0c11e4fe4,43,43),(0x6058b6e2b6572a9a8,47,47),(0x57903eb481541a05e4,47,48),(0x78e8405394efa0ad38,47,53),(0x6c1ad7a63ca5545560,48,56),(0x42405ae1828965b6fa,51,54),(0x388a33102d180a25fd,53,53),(0x6cfd84849037217114,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8102

namespace W113Vega13.C00.N8103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7032dbef150d09c251c,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,0x404940bbec4cf741736,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370206040133020304]⟩,⟨2,0x6ab88a1045b0f80c824,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x4e76e004281197eaed0,0x110010000112,[.raw 2 0x35f7fd7 19 0x1300205370f310a24021d041702140211140f]⟩,⟨2,0x269f59dc4860848881a,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040137020604]⟩,⟨2,0xf95934e4c24cc3541f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7a30334e101d93bece6,0x110101001112,[.raw 2 0x35ddf57 10 0x1370206020306012d02]⟩,⟨2,0x4a7b31ee56616d6c9a2,0x1001210111000,[.raw 2 0x1f7757f 10 0x1330203040137020604]⟩,⟨2,0x3129bae9932b96d3470,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xce6ccebd9cab6bd4d26,0x110001021011,[.raw 2 0x35fdf75 17 0x1350205370533022002190418020e0a0d]⟩,⟨2,0x15cdce0ca9bd2bf16ee,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x423b035d0f385028704,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x3fe81f0b72956360bca,0x1001010210011,[.raw 2 0x1f77df5 23 0x537053505340a330532041a041902101411012e020604]⟩,⟨2,0x47ae3f446b064288e88,0x110001011012,[.raw 2 0x35fdd77 25 0x1350214370a3423320531143001271424041f0e1804171915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8103.length) := [(0x64689b17bb419a4a94a,1,39),(0x6c03d2ec8e239e50260,2,39),(0x3388569a300839094e94,3,20),(0x216c7f58f7b5b1795bc,3,38),(0x7d58b6227a1496bebf3a,3,47),(0x42fb4818145bfe36c0b0,6,29),(0x7bca751fb205126e13c,12,12),(0x4d9858a3baa1b395f50,12,13),(0x19b417373bdb831e1458,12,14),(0x2110ea385f8086e6a1bc,12,17),(0x547731c8192c50efcef4,12,24),(0x45077028acb2798b002,13,49),(0x1562f5632edef8ff11c2,13,53),(0x2488fd06391f834e7456,13,55),(0x274b1959ef2a8b23d02,14,39),(0x134d4f1dca25336673d6,14,52),(0x615f9597a4c327adf2,14,55),(0xd8c7717660685525a4,16,20),(0xd8b393fe2b75252bb8a,16,53),(0x1f369c68e4ef4b75c568,17,50),(0x1a26a85b46ad3ceff208,17,55),(0x1538161cbf5d872c7de6,18,48),(0xc828b6d209897962756,18,51),(0x2ec038bc5e42dd9dad5c,18,53),(0x20d5ab901b4264031e04,19,55),(0x2ac9e1fdc7e042d4c36c,20,36),(0x1088751c2fc0437350de,20,43),(0x10b36ff8b934b6e57aba,20,46),(0x1fee4dadb0961b7d010c,20,49),(0x10b302dbdb3a7ef84df6,20,52),(0x4c9e2862934c9f1fd3f4,21,36),(0x9af7d4b16b1f4e4ea8,21,39),(0x1c967fd3ca8cb3638af6,21,52),(0x29c4e63481ac6fbf9b12,22,53),(0x213a287f33006435487e,23,51),(0x902a951533e897231f4,24,24),(0x33a8df1bdf2c725beee,24,39),(0x7ab5b57480489c16a3e,24,43),(0xfebd991842ef8e54662,24,46),(0x3499ba745c4275edc306,24,52),(0x4cff290e29715b81350,25,25),(0xfac8a17f29e1543f14,25,29),(0x17214309d66f79a05aa,25,39),(0x2f6d3d78a96aa9761c1c,25,50),(0xc9d335115c4252323e6,25,55),(0x1dfbf0e9c4bbf5d06410,26,48),(0x271167308285db47e6fa,26,50),(0x142773cf75d7ed07ad0,26,55),(0x464f20145e76409c1a8,29,31),(0x10a2fa89b63e39936ed4,29,44),(0x6481a42636e9ee5ffae,29,50),(0x9e400de9f13ce29298c,30,50),(0x67909d83877da8d0e28,30,55),(0x9337aa689abca248d00,31,36),(0x77a41ca5dc027237cce,31,51),(0x153b3775a30c4ac0c924,32,36),(0x18bd8d12024ecbf50c2,32,39),(0x10b36ff8b934b6e57aba,32,43),(0xda96f761796ef140598,32,46),(0x159286faecfdc2433be6,32,50),(0x3ba42345f28e208d1b4,32,55),(0x84844747531849e4fa,33,39),(0xb459e305f70517c6cfe,33,50),(0x2b57d08003e691688b8,33,52),(0xb19ad98f396bac62b4,36,38),(0x39c5f642f2d834287ac,38,49),(0x16d27370b5d5c35fc50,38,52),(0x131478695c937d67aea,39,48),(0x2319c5609e1ab7dc15f,39,53),(0xf2314c7a2a2a68066,40,53),(0x295524c67760a8a04a2b,43,43),(0x109f0381c93c1b51a941,46,46),(0x14d12caf1902fb80fb1e,47,47),(0x8e665db7fd0c7919a68,47,52),(0x19d29a76855adae99,47,53),(0x1f86985a2ac8aa626034,48,55),(0x69038ae3dfc5a0ddfe11,49,51),(0x31b0b3be19723d921063,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8103

namespace W113Vega13.C00.N8104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1543fb578ef0a498,0x110001021011,[.raw 2 0x35fdf75 23 0x135021e3614331e30012a0a2408210e1d30180c155513]⟩,⟨2,0xb48bb646576c02c,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,0x55c6a8a96a6ba78,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x1330201300206020306]⟩,⟨2,0x4757d775eeb2780,0x210010000111,[.raw 2 0x3df7fd5 26 0x1300201af3601fa3511270326461d01aa181e1301aa1205a311]⟩,⟨2,0xa9fe80380746e4c,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,0x750080fc7cc54,0x1201101111000,[.raw 2 0x1f5d57f 26 0x1af3601fa3511270326461d01aa181e1301aa1205a311013002]⟩,⟨2,0x218af6be58e5134,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5a06dcf0611cb58,0x1001110120100,[.raw 2 0x1f577df 23 0x1e3614331e30012a0a2408210e1d30180c155513013502]⟩,⟨2,0xc2819bfeaf6250,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x13202010405360534052e052d0220041f021802140a11]⟩,⟨2,0x283395743bf0d04,0x101001210001,[.raw 2 0x377ddfd 27 0x132012c012b060a360a3505301e24021f0418021602150a141913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8104.length) := [(0x2e4e67b641ca41e0,1,20),(0x390dc30e3d2d7828,1,29),(0xd95e5e7cb96cf8,1,32),(0xcd5d604e03b924,1,39),(0x53bb8e60d1ce740,1,41),(0x9e7d8db35a1abf8c,1,54),(0xb4db409d62eeff4,2,39),(0x4a57e0357f3d7bd8,3,20),(0x2d1c0fa5487b750,3,32),(0x45025909980b0864,10,49),(0x102aa11637ab080,12,20),(0x95706115beb6248,12,24),(0x127578011f017d660,12,53),(0x8f297c1aca300b0,13,52),(0x2daa10ac264e430,14,24),(0x8cac4055bb2410,14,39),(0x24822a0e0ebb5020,14,48),(0x1e03b15534065674,14,54),(0xceb7ec8f8d98838,16,46),(0x391422115890f0,17,24),(0x1369be658bc05838,17,50),(0x10fc1d4b46dc8744,17,54),(0x14f16f70045a4768,18,24),(0x792ef60c1ace418,18,46),(0x38e7214022ec9a48,18,48),(0x888cb603535f248,19,29),(0x50463551d574a34,19,50),(0x7a851d1b3545028,20,31),(0xe6ed8ee1e83cc0,20,39),(0x4a681d5f1d97c77c,20,49),(0x9bcc8e70dad34e0,20,53),(0x348237a78dfb820,21,31),(0xeb484a6a687a124,21,52),(0x776e44a5be56a48,22,48),(0x13c73449fc0aa85c,22,53),(0xee76bb26fe8dc34,22,54),(0x288272dd79fb01b6,23,50),(0x14af930151c43930,24,24),(0x27d1d11cb8fdd20,24,26),(0x2583cced6c9b1412,24,50),(0x8e3aca7ad1e0748,25,31),(0x2f480d67670c7328,25,36),(0x7b73602339e943e,25,50),(0x2c930dd4b145a9a4,26,48),(0x2761caffd6bbb4f6,26,50),(0x319dcf66328d9f64,27,50),(0x107a6aef8db3a0,29,29),(0x4cf3288d6c76fa8,29,31),(0x14cd2643d85e4bf0,29,36),(0x1ca32f4f84c7f4,29,39),(0x76bdd20d53039dc,29,43),(0x82d73ccfb13d640,29,46),(0x294cab9c98182328,29,49),(0x248596469b8eb170,29,53),(0x4f743e682d81330,31,32),(0x21f90a1ed580638,31,48),(0x10d1184a980c260,32,52),(0x99daaa0fafb90f4,33,46),(0x402c5affd24f7ec,33,52),(0xe37fd27ed30c660,33,54),(0x7c25a182c719dfb0,36,36),(0x3e61d9c4c85db20c,36,43),(0x2ddf4f93fade5068,36,46),(0x245834df75f9c1ac,36,51),(0x54e8e9eb90fcc76,39,48),(0x1985b3e5b8e9461,39,50),(0x6c1f1f859429ce,40,46),(0x9e5b08f7e539e6,40,52),(0x29837f0cb97816e,41,46),(0x60d169c083bbaa,41,50),(0x2d02c9a0bce64fb,42,50),(0x1a3490c4b572f70a,43,43),(0x371f150b0a100b82,46,53),(0x26d6ec3f6a05332,46,54),(0x1fbd4fe4102a5d20,47,49),(0x56ff5a83c863ba8,47,52),(0x66987cc6904c536,49,51),(0x7951c698fe59a730,49,53),(0xbb3e80f9408bdecc,49,54),(0x2f49e669c2d2386e,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8104

namespace W113Vega13.C00.N8107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x289370cf3bd727b980,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1cb42a1ca421725ec4,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0xbbd14818652165b8a,0x1001010100002,[.raw 2 0x1f777ff 24 0x1360134013106012a01290128012701265a21141a01af0f]⟩,⟨2,0x2bded89905c9380232,0x1001010101002,[.raw 2 0x1f7777f 31 0x13601340131020308143605300c210620081d041a02150213020e040d2315]⟩,⟨2,0x1815f896e7ddf63ed4,0x1000210100100,[.raw 2 0x1ff77df 17 0x13602012801270a21181d0a1a46033c0d]⟩,⟨2,0x9215583290786fb56,0x110101010112,[.raw 2 0x35dddd7 31 0x143605300c210620081d041a02150213020e040d2315013601340131020308]⟩,⟨2,0xcad9f2dab32850992,0x110101011112,[.raw 2 0x35ddd57 24 0x12a01290128012701265a21141a01af0f01360134013106]⟩,⟨2,0x1cc5abc39d6b37f1e4,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x295d8578f29b62ae3c,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1360203040534052c0221022002190218020d0a0f]⟩,⟨2,0x1893531ab2c6a5cc8,0x1001010200001,[.raw 2 0x1f77ffd 25 0x136013401310601270a2116200a1d0a1a0a190a100a013711]⟩,⟨2,0x14fc1d0ee43605d740,0x111001210011,[.raw 2 0x357ddf5 27 0x534052c1e230820081d021a021904160413020d1e150136020304]⟩,⟨2,0x27045d833dc959eb8,0x1000110200100,[.raw 2 0x1fd7fdf 31 0x136026934019b31012732230a212a20141e281d1e1a14100a0d3c01019b19]⟩,⟨2,0xdab7c15822da51dbc,0x110010000112,[.raw 2 0x35f7fd7 19 0x1300205360a310221021d0217021402120f0f]⟩,⟨2,0x515051fa04258110c,0x110021001111,[.raw 2 0x35fdf55 10 0x1300206020306013302]⟩,⟨2,0xa6d22f017ba68112c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21e7c043e774c1d98,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8107.length) := [(0x5c03d834fb8b96fb88,1,17),(0x1ed7a3ca769fe49538,1,22),(0x301970ce92dd7d00c0,1,26),(0x1a13fb45e6470f3952,1,39),(0x9b7c59e584b06d874c,2,29),(0xa13f24c4c131edd840,3,22),(0xfa49575f0d1fcf8f4,3,38),(0x139ec1bc0f560cfe02,3,40),(0x10118ace7b958a6908,6,39),(0x73e329869b6e9c00c,10,39),(0x7f51e8889d4491cd40,12,13),(0x2eb2842fe125c2c400,12,14),(0x3f730a379c8b073340,12,17),(0x48b04c59b90de38824,12,48),(0xca15eeb31c1ce4308,13,48),(0x225b89b0071c451bd0,14,14),(0x17ad113af18e9b789c,14,33),(0x2abf1168bcba05639e,14,48),(0x2b7c246f247b5a200,15,46),(0x35325ff8df2802cab6,15,49),(0xcc5846ddb450341cc,16,43),(0x3c40f5ebeb6f9ec758,16,55),(0x1bf93063e06cd9367c,19,55),(0x1ea674401fd691100,20,30),(0xddf69a7664edda698,20,31),(0x2bc25b14a005a9528,20,39),(0x5ed6d1090c93110f8,20,43),(0x3b5f90fed53b5eb006,20,49),(0x1165e2a4c729893ca,20,52),(0x761bc7a9043610b34a,20,54),(0xb810c1cbd583c5b2,21,49),(0x9bcaa8aa97f326c60,21,52),(0x169b6c79fd73c8ae8e,21,54),(0x628da4bf59a324fb7a,22,52),(0x553a09d3ce19f8f12,23,54),(0x4b0d73458f343c554e,24,50),(0x4b172889f62e03b504,24,54),(0x2a0f7789ed577bf5c,25,39),(0xf60e6aae42d0d2ce0,25,46),(0x8ea5c9180b4e0fb5b2,25,49),(0x1ea813a28fb38606ea,25,50),(0x93b6ca489ace9a4644,25,52),(0x5bbef538f2c132295c,25,55),(0x38fbe0e5d526549894,26,46),(0x67864e1921e6198f4,26,52),(0x1d79eaffe47468fd58,27,29),(0x4f957af33231682fd4,27,54),(0x2e57a650516a186d3c,29,29),(0x15c42682f06ae3930,29,33),(0x2f2d49148752fd2ec,29,39),(0xd2882daf7759d7538,29,43),(0x88cb3c8ce6cf9e678,29,46),(0x1c06ee639b27584472,29,50),(0x50b7a06c46112b086,29,53),(0x1b33b4a74fcac679a0,30,52),(0x1346c221ccf248cfcc,31,54),(0x6632b2aa6d382d8e2,32,39),(0x2d984ce27d9ceda314,32,46),(0x1e57795083978e9e28,32,49),(0x14a4cb7cd21c803d2,32,50),(0x1d930d6c96a437050e,33,49),(0x3c121db0f4c4ffb92a,35,51),(0x11292fb432343ee408,36,55),(0x66be98825de6264ba,38,49),(0x92a7a8b9563e44c06,38,52),(0x4d2b61bcc37bb41c6,38,54),(0x789967853c26d70,39,39),(0x83371aff4f2805ec8,39,48),(0x170698dead5ed340d,39,54),(0x49fe8c16c2088dfee,41,49),(0x68fc5d438ff53722c,41,50),(0xed190a969f6faaa6c,43,43),(0x4c77418526269effe4,43,46),(0x852d24138d4a216d82,46,51),(0x6ef8ea3aeea1c76c0e,47,48),(0x1a2a8a88ff2361aecf,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8107

namespace W113Vega13.C00.N8108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b5aeeeaab8ca,0x1001210110100,[.raw 2 0x1f775df 27 0xa36053305300220041d021a061802150211020d14150137020304]⟩,⟨2,0x11485a657db2c,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370203020206]⟩,⟨2,0x630e4f6c1f2e8,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360204020306]⟩,⟨2,0x2e9749dadb404,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040136020404]⟩,⟨2,0x35188e28e37e12,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f370a36193419310127041f02170210080e100d140c4617]⟩,⟨2,0x5ff72c6287b0,0x110101210100,[.raw 2 0x35ddddf 25 0x536052b0420021d0215020d0a0d013601340131020302010a]⟩,⟨2,0x52f4fd2d82f88,0x111021010011,[.raw 2 0x357ddf5 21 0x534052c0221022002190218020d0a0f0136020304]⟩,⟨2,0xa4e1127127ce0,0x110101001112,[.raw 2 0x35ddf57 10 0x1370203020206012d02]⟩,⟨2,0x2dd2087901ea7e,0x110201010011,[.raw 2 0x35fddf5 10 0x1370204040135020304]⟩,⟨2,0x1852b771015e26,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x10074bbbe5d27e,0x1001210100100,[.raw 2 0x1f777df 10 0x1350201370204020306]⟩,⟨2,0x31637a223f1926,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1360203040534052c0221022002190218020d0a0f]⟩,⟨2,0x3172ebbb4aff1,0x1001010100102,[.raw 2 0x1f777df 14 0x135013101300601370204020306]⟩,⟨2,0x6cda376e55cbb,0x1001010101102,[.raw 2 0x1f7775f 14 0x135013101300203080137020404]⟩,⟨2,0x2ed75f9d942c,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x9f6b3e479b105,0x1001010100002,[.raw 2 0x1f777ff 24 0x1360134013106012a01290128012701265a21141a01af0f]⟩,⟨2,0xdaceae7246ca1,0x1001010101002,[.raw 2 0x1f7777f 31 0x13601340131020308143605300c210620081d041a02150213020e040d2315]⟩,⟨2,0x12fd5e816308ae,0x1001010200011,[.raw 2 0x1f77ff5 28 0x13601340131020108012a012901280127012614214620141a01af11]⟩,⟨2,0x114182c6a39508,0x110021001111,[.raw 2 0x35fdf55 10 0x1300206020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8108.length) := [(0x280550876b5c24,1,16),(0x2024e7b1f3948,1,17),(0x2fc4385445dc30,1,26),(0x15a1b3662e47f0,1,39),(0xcb6ed3dbbed07c,3,13),(0x71c20fe0055860,3,22),(0x26b2fe12e0e644,3,38),(0xa837f00995d4c,3,39),(0x3d8fdd755d0500,12,33),(0x3fef70e413478,13,13),(0x318fe55912fa70,13,14),(0x443d687e13cfb4,13,43),(0x23fee13cbec216,13,48),(0x29404947566144,13,49),(0x1e66aaef1b2104,14,14),(0x35504b943f858,14,39),(0x2d83bfe62e429c,14,54),(0x21d850d5b2438a,15,48),(0x692391bc24589e,15,49),(0x7a83a7d0bc54,16,26),(0x4513b99cf0098e,16,48),(0xe2a55aee09066,18,48),(0x18cb97b4bd06c,20,24),(0x2465048782086,20,39),(0x37dcafd62b9072,20,49),(0x2db837061d6320,20,52),(0x82d9207e8c0dac,20,54),(0x4e0f6f1cd25b2,20,55),(0x184ece7eeebdb8,21,52),(0xa9e340ae74370,22,54),(0x2e930a1cff676,23,50),(0x8c58fcf313a6,24,38),(0x3d8f890bd23ac,24,39),(0x30bcdc36bcade,24,40),(0x440c4698199586,24,46),(0x23e869bf572ed6,24,50),(0xae9a27caa92,24,51),(0x362c971393858e,24,52),(0x31b640e9210108,24,53),(0x77b2ff3d77763c,24,54),(0x2a69e2ce7f09c8,25,35),(0x46bea5ac194554,25,50),(0x2f21808578728c,25,52),(0x8f4fd6f9e2b8,26,26),(0x17f134ca088fb0,26,35),(0x433c4140843310,26,43),(0x2ac311f2a08768,26,49),(0xdc00138717710,28,32),(0xa77ebecf5d21e,30,50),(0x1ad9c8e5586e0a,31,48),(0x9c3f2b82fbb1e,32,39),(0xacc80aae1d92,32,40),(0x443d687e13cfb4,32,43),(0x1534f1673f84e4,32,46),(0x12c079f24330d4,32,50),(0x1a2e851e236f4a,32,52),(0x143b3b1a1e2766,32,53),(0x6a1248116d5b8e,32,54),(0x1040885c25c850,33,43),(0x1de2de2188c16a,33,49),(0xebbd12b7fc01c,33,54),(0x4936ee4b033040,33,55),(0x2eced53a8835d,38,49),(0x25a28897b9897,40,48),(0x47f75b936a84b,41,50),(0x58ad237c51ccf,47,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8108

namespace W113Vega13.C00.N8112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x31f3b,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,37799,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,51905,0x110101011002,[.raw 2 0x35ddd7f 12 0x13702013501310130020108]⟩,⟨2,0x2444f,0x110201011011,[.raw 2 0x35fdd75 8 0x137020104013502]⟩,⟨2,0x3154f,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,27808,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13802012c022404]⟩,⟨2,8840,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2f95e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13902012e020704]⟩,⟨2,70311,0x1001010100112,[.raw 2 0x1f777d7 12 0x13501310130020108013702]⟩,⟨2,36586,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040133020604]⟩,⟨2,10122,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,6493,0x1201101111000,[.raw 2 0x1f5d57f 30 0x5f3950370f3650334131412b07270c2006190c181212061001cd19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8112.length) := [(11893,0,0),(23800,0,1),(23992,0,2),(23723,0,3),(23958,0,4),(24008,0,5),(23734,0,6),(23746,0,7),(24299,0,8),(23590,0,9),(23953,0,10),(23920,0,11),(24136,0,12),(11892,1,1),(23998,1,2),(23591,1,3),(23924,1,4),(24046,1,5),(23800,1,6),(23918,1,7),(24243,1,8),(23686,1,9),(23815,1,10),(23822,1,11),(0x199770,1,12),(0x257e5,1,39),(89612,1,47),(11913,2,2),(24209,2,3),(23917,2,4),(23857,2,5),(24108,2,6),(24006,2,7),(23574,2,8),(24200,2,9),(23901,2,10),(23932,2,11),(23703,2,12),(11299,3,3),(0x9e34d0,3,4),(24192,3,5),(23535,3,6),(23883,3,7),(24983,3,8),(22989,3,9),(0x3a7318,3,10),(23597,3,11),(24286,3,12),(0x208e91,3,47),(0x1e5c6e,3,48),(0x302b98,3,51),(0x274a17,3,56),(12018,4,4),(23808,4,5),(23806,4,6),(23754,4,7),(23883,4,8),(23861,4,9),(24048,4,10),(23965,4,11),(23970,4,12),(0x407c1,4,57),(11898,5,5),(24110,5,6),(24036,5,7),(23558,5,8),(24214,5,9),(23974,5,10),(23989,5,11),(23679,5,12),(12221,6,6),(24272,6,7),(23995,6,8),(23890,6,9),(23577,6,10),(23750,6,11),(23326,6,12),(0x1a7b1,6,39),(0x1a32e,6,52),(12079,7,7),(23857,7,8),(24050,7,9),(23803,7,10),(23884,7,11),(23583,7,12),(11445,8,8),(24693,8,9),(24194,8,10),(24111,8,11),(23800,8,12),(11662,9,9),(23626,9,10),(23709,9,11),(23935,9,12),(11937,10,10),(23833,10,11),(24254,10,12),(0x248171,10,53),(11916,11,11),(24083,11,12),(12258,12,12),(0x198eb,12,33),(0x157478,12,48),(71293,13,48),(0x34744,13,49),(0xfafd2,13,50),(98908,13,53),(0x3565b,14,48),(14456,16,48),(0x456ba,20,57),(63426,22,57),(0xc65d3,24,36),(0xd43f6,24,50),(0x1d525,24,52),(36333,25,31),(0xd2308,25,36),(9643,25,39),(0xb3294,25,46),(0x8f15d,25,48),(0xd11a3,25,50),(89351,25,53),(0x49ce7,26,50),(0xa597e,29,36),(0x3eb17,29,50),(23456,29,53),(0x49f0d,29,57),(9825,31,51),(64854,31,52),(359,32,39),(0xac851,32,46),(0x2f269,32,53),(0xa73f3,33,36),(1076,33,39),(66739,33,46),(0x79e42,33,50),(99993,33,52),(0x2c89f,33,57),(0x1ce4d,34,57),(0x12275e,36,43),(0x1b2f8a,36,48),(0x135fe5,36,54),(0x21f682,36,55),(0x330ea0,36,56),(51199,39,48),(11214,40,48),(0x3047f,43,47),(0x92c92,43,56),(85650,45,50),(0x78c3a,46,56),(0x390a8,46,57),(0x30d8e,47,50),(0x3ea93,47,57),(0x141939,48,48),(0x106cdc,48,49),(0x6c632,48,52),(0x418d7,48,57),(0x28616,49,50),(0x2175e,50,50),(0x1d588,50,57),(61411,51,53),(0x77dfd,52,55),(0x1310b2,53,56),(0x16e2bc,56,57),(0x92de5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1209,![12,3,-10,9,9,-9,-38,-22,4,-9,15,5,40]),(37572,![2,0,-2,1,4,-1,-1,0,1,-2,-3,2,-3]),(2802,![10,11,-11,40,-3,-11,7,-1,-35,28,11,9,-7])]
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
theorem conclusion : AffineWireTree.Solves t8112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8112

namespace W113Vega13.C00.N8114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24deb,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x1b27f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,19940,0x1002110100100,[.raw 2 0x1fd77df 6 0x13502013602]⟩,⟨2,0x1c527,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,57184,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013a02]⟩,⟨2,27728,0x1001210100100,[.raw 2 0x1f777df 8 0x135020137020104]⟩,⟨2,71612,0x110201011011,[.raw 2 0x35fdd75 8 0x137020104013502]⟩,⟨2,61586,0x112001011011,[.raw 2 0x35fdd75 6 0x13602013502]⟩,⟨2,0x22cff,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304012d02]⟩,⟨2,0x1e1b2,0x10110201100,[.raw 2 0x3dd7f5f 10 0x139020132020b020106]⟩,⟨2,337,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,83947,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,28829,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201330206020306]⟩,⟨2,4675,0x10110201110,[.raw 2 0x3dd7f57 10 0x1390201040132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8114.length) := [(4062,0,0),(8639,0,1),(8266,0,2),(8003,0,3),(8047,0,4),(8213,0,5),(7745,0,6),(8547,0,7),(7558,0,8),(7975,0,9),(7787,0,10),(8195,0,11),(8448,0,12),(4564,1,1),(7969,1,2),(8462,1,3),(8363,1,4),(7373,1,5),(0x365ad,1,6),(8694,1,7),(7211,1,8),(8133,1,9),(7887,1,10),(8834,1,11),(8402,1,12),(0x269dd,1,17),(3104,1,38),(0x233ab3,1,43),(0x3a59d,1,47),(49099,1,49),(0x1c091b,1,50),(0x4ce88,1,53),(12134,1,55),(0xcce79,1,56),(4016,2,2),(8386,2,3),(8543,2,4),(8046,2,5),(7893,2,6),(7644,2,7),(8087,2,8),(7889,2,9),(7925,2,10),(8470,2,11),(8003,2,12),(4027,3,3),(8075,3,4),(8452,3,5),(7877,3,6),(8323,3,7),(7655,3,8),(7738,3,9),(7769,3,10),(8138,3,11),(0x7a735c,3,12),(0x14a2e6,3,29),(0x12a64b,3,32),(0x31afcd,3,48),(0x54037,3,54),(4299,4,4),(8926,4,5),(7696,4,6),(7750,4,7),(7524,4,8),(7283,4,9),(7232,4,10),(8560,4,11),(8461,4,12),(0x3178e,4,50),(4194,5,5),(8090,5,6),(6812,5,7),(8409,5,8),(7599,5,9),(7719,5,10),(8671,5,11),(7767,5,12),(4400,6,6),(7794,6,7),(8936,6,8),(8469,6,9),(8632,6,10),(7464,6,11),(7645,6,12),(16862,6,39),(0x21989d,6,52),(4474,7,7),(7852,7,8),(8844,7,9),(8677,7,10),(8211,7,11),(8063,7,12),(4486,8,8),(8349,8,9),(8600,8,10),(7161,8,11),(7735,8,12),(4374,9,9),(8744,9,10),(7366,9,11),(7963,9,12),(4429,10,10),(7235,10,11),(7904,10,12),(4315,11,11),(8602,11,12),(0x182dbf,12,12),(0xc4e3e,12,25),(86248,12,36),(53825,12,39),(0xf642b,12,43),(0x1cb6ac,12,48),(0x9a513,12,49),(0x2d9f8,13,50),(34643,13,52),(4606,14,39),(8191,20,25),(0x1bbfa,20,36),(6255,20,39),(0x306fd,20,48),(30965,24,39),(0x3039e,24,50),(0x3d9fa,25,50),(64709,25,52),(0x68a5c,29,36),(5525,29,39),(13767,29,43),(0x28c5e,29,48),(0x3759c,29,49),(0x375f3,29,58),(0x589d5,32,36),(0x1adc7,32,46),(0x324e3,32,49),(0x31c6a,32,52),(46824,32,53),(0xafc0a,33,36),(26143,33,39),(0x260b8,33,46),(3896,35,53),(0x28ac9a,36,46),(0x6d4fd,36,48),(0x1e89e4,36,50),(0x1daadd,36,56),(15375,39,53),(0x3a8f7,43,43),(0xecd37,43,50),(37951,43,51),(0x1981b,43,54),(72352,43,56),(9704,46,48),(0x19fe4b,46,56),(0x50485,46,57),(18838,48,49),(0x956ef,48,52),(0x3da22,49,54),(0x180664,49,56),(0xf60cd,50,51),(0xdd09b,52,56),(0x576eb,53,56),(0x7a2f9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84040,![2,0,4,-2,-2,-3,3,-2,0,0,-1,2,2]),(435,![16,30,11,15,34,12,-35,-7,-39,-31,-37,40,18]),(1083,![21,-16,-23,28,23,-40,-7,-27,16,15,13,29,-20]),(1670,![3,-13,16,40,-3,-6,-8,5,8,-15,11,-20,28]),(1534,![11,31,-8,2,-16,-33,-13,40,-17,21,13,1,8])]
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
theorem conclusion : AffineWireTree.Solves t8114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8114

namespace W113Vega13.C00.N8115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x21b5be0a869d36948253a,0x1001010121000,[.raw 2 0x1f7777f 27 0x13a0205381935053214300f2f12210820061d0619020e28013217]⟩,⟨2,0xae221937fdee22d448e90,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13a022330012a01265a240a2104200e1f121b0e19040e7315]⟩,⟨2,0x3c6095036eb2ea4939cbc,0x1001010100102,[.raw 2 0x1f777df 12 0x13501310130060137020104]⟩,⟨2,0x473c281aa8026bd78bcfa,0x1001210100100,[.raw 2 0x1f777df 8 0x135020137020104]⟩,⟨2,0x29b090a82ac2a508689c2,0x1001210100110,[.raw 2 0x1f777d7 8 0x135020104013702]⟩,⟨2,0x21d437858f4a65a45cd78,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x95be8dadfd27b6dd67f5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8a8f89b44673aa51d26,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201390132012c020c02010a]⟩,⟨2,0x3c757926a6886b0929438,0x110101020111,[.raw 2 0x35ddfd5 27 0x5381935053214300f2f12210820061d0619020e28013217013a02]⟩,⟨2,0x1470d9c6a7c7bc5e5968c,0x1001020111010,[.raw 2 0x1f7f577 14 0x13a020104013701350130020608]⟩,⟨2,0x226f8ab93a14b1896bf8a,0x10110201100,[.raw 2 0x3dd7f5f 10 0x139020132020b020106]⟩,⟨2,0x5f23e787520c6b310fc48,0x110020000111,[.raw 2 0x35fffd5 23 0x130020a3a143701270a24021d08190a18021714062313]⟩,⟨2,0x2e5415f2b2135949b2dc0,0x110010001112,[.raw 2 0x35f7f57 29 0x1300203041e354632052f052e282408210a1d0a170614041302125a17]⟩,⟨2,0x1389a85ee5b808f96ab64,0x110021011001,[.raw 2 0x35fdd7d 14 0x13a013701300206080135020104]⟩,⟨2,0x6d25b70a0b9c9c4215b5a,0x110201011011,[.raw 2 0x35fdd75 8 0x137020104013502]⟩,⟨2,0x1c1ac5f77136fc17c4fe,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1390132012c020c02010a012b02]⟩,⟨2,0x2c4a282a0210a8a9e520e,0x10110201110,[.raw 2 0x3dd7f57 10 0x1390201040132020b04]⟩,⟨2,0xd567f6b6d824e0187158,0x1101001210001,[.raw 2 0x177ddfd 10 0x132020b040139020104]⟩,⟨2,0x151fbfe9866be316096fe,0x1101001210011,[.raw 2 0x177ddf5 10 0x132020b020106013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8115.length) := [(0xd5d6e61a46e86b033bc90,1,17),(0x1a0bfa24353b81f2ff156c,1,26),(0x171d217a47de5077de3c4,1,39),(0xe951412124792e0464ce0,2,39),(0x37af3b739c2aa2d0f93498,3,13),(0x1510e32b5e39a441850fa,3,40),(0x1fdc3dcf4d37c06589ea14,12,14),(0x1973efc65d450701682408,12,17),(0x116321ae5ae23e0fbdbb80,12,26),(0x8ded3b43175bdf2ef2aa6,13,49),(0x4066e6984801673b82412,14,48),(0x96909f8855e7ca836600a,14,52),(0x907df8feaf3bb02b5d22e,15,46),(0x2c125522a65bb414b3cec,16,17),(0x83befd28cc1b118e7b6e8,16,33),(0x37400233e90e9dea4f8f8,16,49),(0x1884147a7a203a55f2425c,17,36),(0x1b746234b0744a0c8d2182,17,48),(0x4f17491555414ffdff1d8,17,58),(0x3a1ba72ebe44e37e067c6,18,48),(0x602746dd18a5d34d7382c,18,58),(0x1efeda61828233e13d9a0,19,29),(0x5cc0ace6e1edab2d0588,19,43),(0x1ba8d1cfa7b1b8a965bb90,19,50),(0x3b18cc0e1d09a01baa9dc,20,20),(0x2873ae9431f00267cb06,20,39),(0x286ffd4544e60273ad93c,20,46),(0x5cb6959d45d68bdc16b3c,20,53),(0x3e672b4678a1859f2e896,21,53),(0x360e1a9d329939676f56e0,22,36),(0xaeb54928baaf08778808a,22,48),(0x5367ad8dfe808cdfd2474,22,58),(0x7e706f62b3607f8f86662,23,50),(0x10e4577907e21db975a2fc,24,36),(0x51e9798c11366ee0be54,24,39),(0x2dca9f0b84c331cf339d5c,24,50),(0x29636ddaf82694c5ca06c2,24,58),(0xb60c4df61adb1c621858,25,39),(0x7e2a47046fe678d11c3a6,26,46),(0x208f50d7868d42bc0a8882,26,48),(0x21d0b1fd4518c7fafcd1d8,26,50),(0xfbd51a89a1efa3922af20,26,58),(0x22c0bc3bf15fce7706e38,27,36),(0x6c1bfe58b523402fdf594,27,48),(0x1530391d79cc74c2dc817e,27,50),(0x282caa0c9b65778273d2e,28,46),(0x4a9bc7e3e874c16087dc8,29,29),(0x7653628305553abb03f8,29,39),(0x798d0d10e7ae0e171faf6,29,53),(0x1dc74e29da36d90ad0c72,32,46),(0x30f4d82188c921f27718ae,32,49),(0x66d342c13fb8c8768e27c,32,53),(0xb815b78b4d456510095d8,33,36),(0xd4b93ea2e1af70a0d8722,33,46),(0x16877a09cee6abb0fad9c,36,38),(0x3b8b90b9cda6cf16a27e,38,46),(0xf8913c39af4506eb2c56,38,52),(0x2ae4f552d4abafcbca2a8,38,53),(0xa1a8af834ab8b1c7046b,39,48),(0x20322ded5f809e0218473,39,53),(0x7976f3fab7f2184476f8,39,56),(0x8fb6d2799bc75a394e82,39,57),(0x8f632ebd000799a0c6d7,40,58),(0x55e8bffa96ff41627cbe,41,46),(0x60ee505e94600a4a5e5,41,49),(0x294bddfef67343d3d7f0,41,53),(0x91777e9de8e4cbec0806,42,46),(0xda09dc95d160f3efc749,42,48),(0x148076769c1056dc465d,42,52),(0x2a6c5bb8c6f9cea1f63d4a,43,43),(0xf7332e497478c63e25d43,47,49),(0x6e91983d7418a2bb323f,51,53),(0x17cf16eb83e71b2603de24,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8115

namespace W113Vega13.C00.N8116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22bf343bc26e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19ae1380fd10,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206012d02]⟩,⟨2,0x15f12fef38ec,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x76cfce7553e,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x6750cfad7b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x445eb059396,0x1001210101100,[.raw 2 0x1f7775f 10 0x1350203040138020404]⟩,⟨2,0x1189b5ba829a,0x110201010011,[.raw 2 0x35fddf5 10 0x1380204040135020304]⟩,⟨2,0x32722d7429e,0x112001011011,[.raw 2 0x35fdd75 6 0x13602013502]⟩,⟨2,0xe9d23db21c,0x1001210111000,[.raw 2 0x1f7757f 10 0x1330203040138020204]⟩,⟨2,0x669334df830,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,0xaf5f843b07c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8116.length) := [(0x1b4f584f5d68,1,25),(0x10f78f4e7a2c0,1,43),(0xe415600af71c,1,50),(0x3aeeee2a55a4,3,15),(0x57448109537c,3,22),(0x78d11aee034,3,24),(0x80dabbdcbfec,3,33),(0xce8d450723c,3,38),(0xb02c640c2498,3,47),(0x406def720f04,3,49),(0x5b5274f0e52a,4,43),(0x282a1d8adcc2c,4,49),(0xa10f31ff32a,6,39),(0x2e7f236c4564,6,56),(0x2240d8bcd00,10,39),(0xa21bdca595c,10,49),(0x58e3916efce4,10,51),(0x12fae64323e60,12,12),(0x2c89af55034c,12,13),(0x237044aa224c,12,17),(0x2a09ff8fdf80,12,26),(0x5df296435454,12,33),(0x2da0f4be632,12,38),(0xef058dba6d0,12,43),(0x240a52245268,12,48),(0x3f52c260c242,12,54),(0x3050bf4e800,13,14),(0x5d6344602ac,13,17),(0x1f2af8d1140,13,47),(0xc90375c5e6c,13,49),(0x50da0eaa10ca,13,52),(0x121cbdfc70e2,13,55),(0x2371dbd3ae30,13,56),(0x63b03d0a2d4,14,14),(0x1c298b8dc9a,14,39),(0xe961ffe455c,16,24),(0x3c94aeff1048,16,48),(0x9fa4eb5cf3c,17,48),(0x4a2a6d68d58,18,48),(0x4a1b332b9ec,20,25),(0xed541322d1c,20,35),(0x3fef97520c8,20,36),(0x1d31d70ba4c,20,39),(0x147290510b32,20,48),(0xe9782af06ae,21,56),(0x256b0859aaa4,22,36),(0x7c564c900dc,22,48),(0x25017f17012,24,38),(0x4ccebcd4ab2,24,39),(0xab42997606,24,40),(0x3512ea049ab6,24,46),(0x23a3dea5fa32,24,47),(0xbbe625137d2,24,48),(0xee0ec9e7c4a,24,52),(0x2c9cd4be2998,24,55),(0x17dd7adee1c,25,25),(0x7531be6c948,25,29),(0x15454797eb94,25,50),(0x1357230e9d62,25,56),(0x8e2d463f32,26,48),(0x48292174bfc,31,48),(0x2ab7242f82f2,32,43),(0x4a8c827c9aa8,32,46),(0x1c19206e99e8,32,49),(0x163b9f3125ea,32,50),(0x114f409c61fc,32,51),(0xb8d1274866e,32,52),(0x8268bf5bb224,32,56),(0x37c2e16f974,33,39),(0x6dc42d68fce,33,43),(0x3ffcf36719e0,33,48),(0x8eee5d35546e,33,56),(0x8c55b4ffb630,35,35),(0x7b8f140de34a,36,50),(0x58846fb85cee,36,54),(0x4cf0cd2a67c7,48,49),(0x38c8d23488ab,49,54),(0x65c29840616b,50,51),(0xea370a40f4d,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8116

namespace W113Vega13.C00.N8117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,33291,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201370131012c0224020a0a]⟩,⟨2,0x49579,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,98034,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,79533,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32fa5,0x1001010100120,[.raw 2 0x1f777df 8 0x137020136022404]⟩,⟨2,17560,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1370205340531192e01280a240a2102200a191e11]⟩,⟨2,3127,0x1002110100100,[.raw 2 0x1fd77df 6 0x13502013602]⟩,⟨2,25664,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1330203040130020604]⟩,⟨2,17047,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a240221021d0217021402121411]⟩,⟨2,0x19b97,0x112001011011,[.raw 2 0x35fdd75 6 0x13602013502]⟩,⟨2,0x1aec2,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040133020304]⟩,⟨2,888,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8117.length) := [(1694,0,0),(3810,0,1),(3395,0,2),(3748,0,3),(4021,0,4),(3494,0,5),(3448,0,6),(3597,0,7),(3742,0,8),(3960,0,9),(3437,0,10),(3668,0,11),(3620,0,12),(1884,1,1),(3265,1,2),(3480,1,3),(3485,1,4),(3474,1,5),(3824,1,6),(4131,1,7),(4130,1,8),(3812,1,9),(3389,1,10),(3118,1,11),(3376,1,12),(2064,2,2),(3404,2,3),(3548,2,4),(3957,2,5),(3875,2,6),(3392,2,7),(3822,2,8),(3068,2,9),(3692,2,10),(3581,2,11),(3732,2,12),(0x27d900,2,36),(1985,3,3),(0x44f890,3,4),(3457,3,5),(3406,3,6),(3624,3,7),(3124,3,8),(4286,3,9),(0x5846c3,3,10),(3806,3,11),(0x3c83a2,3,12),(0xec571,3,24),(50742,3,32),(0x7b1f8,3,33),(0x19c979,3,47),(1664,4,4),(3575,4,5),(3797,4,6),(3924,4,7),(3850,4,8),(3634,4,9),(3720,4,10),(3267,4,11),(3362,4,12),(0x25093,4,49),(1989,5,5),(3650,5,6),(3433,5,7),(3777,5,8),(3083,5,9),(3607,5,10),(3602,5,11),(3671,5,12),(1885,6,6),(3559,6,7),(3870,6,8),(3124,6,9),(3359,6,10),(3710,6,11),(3828,6,12),(1778,7,7),(3573,7,8),(3641,7,9),(3336,7,10),(3891,7,11),(3764,7,12),(2099,8,8),(2520,8,9),(3034,8,10),(3544,8,11),(3671,8,12),(2455,9,9),(4062,9,10),(4142,9,11),(3659,9,12),(1990,10,10),(4011,10,11),(3779,10,12),(0x1df692,10,36),(0x196d82,10,49),(1694,11,11),(3486,11,12),(1816,12,12),(14877,12,24),(0xfb531,12,47),(0x70337,12,55),(78485,13,47),(39478,14,47),(13006,16,55),(0x33ba6,17,48),(43239,20,47),(0x34709,20,51),(0x3e84e,21,55),(0x3e11d,22,36),(0xf5e40,24,35),(0x4304ad,24,36),(11081,24,39),(0x29549,24,43),(0x4c969,24,46),(0x121795,24,49),(0x4b4f0,24,51),(0x14337e,24,52),(0xcae9a,24,55),(25806,25,29),(0x37a15,25,46),(27266,25,50),(26556,25,53),(0x82f9b,29,36),(85708,29,48),(0x3b14a,29,51),(8236,31,52),(0x39d81,31,55),(0xc97f1,32,36),(0x20019,32,43),(0xb3a16,32,46),(0x43b23,32,49),(0x6b73f,32,55),(0xed5ee,33,36),(43648,33,39),(0x3de13,33,43),(0x461ed,33,47),(0x96f5d,33,49),(0x46ffd,33,51),(0xbe543,33,52),(0x515f1,34,50),(0x653dc,36,43),(0x909bf,36,46),(0x1f8e39,36,48),(0x21787a,36,50),(18223,36,54),(0x1ebd6f,36,55),(5684,38,55),(8158,39,48),(25269,43,43),(0xfb25f,43,49),(0x20b10,45,50),(0x5cf69,46,48),(0x1ca5ed,46,55),(0x4a6c8,47,48),(0x5e791,48,52),(0x1257db,49,55),(0x814ca,50,50),(0xe9c7e,50,51),(53921,53,55),(0x14eaa2,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(395,![16,-35,-3,-2,-40,3,20,33,20,17,19,-40,-22]),(46591,![1,-1,-2,0,1,3,-4,-1,0,-1,0,-1,-2]),(460,![11,-7,-16,3,7,30,-40,-11,1,-7,-4,-13,-24]),(170,![19,40,-36,-4,11,-22,2,23,19,12,-28,-12,-9]),(1891,![40,15,9,-3,-23,-4,-2,2,-25,-23,5,6,0]),(1654,![5,-4,-15,20,-1,-12,-13,1,-28,40,16,10,-1])]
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
theorem conclusion : AffineWireTree.Solves t8117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8117

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8117 : AffineWireTree.Solves t8117 goal := N8117.conclusion
theorem solve8116 : AffineWireTree.Solves t8116 goal := N8116.conclusion
theorem solve8115 : AffineWireTree.Solves t8115 goal := N8115.conclusion
theorem solve8114 : AffineWireTree.Solves t8114 goal := N8114.conclusion
theorem solve8113 : AffineWireTree.Solves t8113 goal := AffineWireTree.combine t8113 l8113 goal solve8114 solve8115
theorem solve8112 : AffineWireTree.Solves t8112 goal := N8112.conclusion
theorem solve8111 : AffineWireTree.Solves t8111 goal := AffineWireTree.combine t8111 l8111 goal solve8112 solve8113
theorem solve8110 : AffineWireTree.Solves t8110 goal := AffineWireTree.combine t8110 l8110 goal solve8111 solve8116
theorem solve8109 : AffineWireTree.Solves t8109 goal := AffineWireTree.combine t8109 l8109 goal solve8110 solve8117
theorem solve8108 : AffineWireTree.Solves t8108 goal := N8108.conclusion
theorem solve8107 : AffineWireTree.Solves t8107 goal := N8107.conclusion
theorem solve8106 : AffineWireTree.Solves t8106 goal := AffineWireTree.combine t8106 l8106 goal solve8107 solve8108
theorem solve8105 : AffineWireTree.Solves t8105 goal := AffineWireTree.combine t8105 l8105 goal solve8106 solve8109
theorem solve8104 : AffineWireTree.Solves t8104 goal := N8104.conclusion
theorem solve8103 : AffineWireTree.Solves t8103 goal := N8103.conclusion
theorem solve8102 : AffineWireTree.Solves t8102 goal := N8102.conclusion
theorem solve8101 : AffineWireTree.Solves t8101 goal := N8101.conclusion
theorem solve8100 : AffineWireTree.Solves t8100 goal := N8100.conclusion
theorem solve8099 : AffineWireTree.Solves t8099 goal := AffineWireTree.combine t8099 l8099 goal solve8100 solve8101
theorem solve8098 : AffineWireTree.Solves t8098 goal := AffineWireTree.combine t8098 l8098 goal solve8099 solve8102
theorem solve8097 : AffineWireTree.Solves t8097 goal := AffineWireTree.combine t8097 l8097 goal solve8098 solve8103
theorem solve8096 : AffineWireTree.Solves t8096 goal := AffineWireTree.combine t8096 l8096 goal solve8097 solve8104
theorem solve8095 : AffineWireTree.Solves t8095 goal := AffineWireTree.combine t8095 l8095 goal solve8096 solve8105
theorem solve8094 : AffineWireTree.Solves t8094 goal := N8094.conclusion
theorem solve8093 : AffineWireTree.Solves t8093 goal := N8093.conclusion
theorem solve8092 : AffineWireTree.Solves t8092 goal := AffineWireTree.combine t8092 l8092 goal solve8093 solve8094
theorem solve8091 : AffineWireTree.Solves t8091 goal := N8091.conclusion
theorem solve8090 : AffineWireTree.Solves t8090 goal := AffineWireTree.combine t8090 l8090 goal solve8091 solve8092
theorem solve8089 : AffineWireTree.Solves t8089 goal := N8089.conclusion
theorem solve8088 : AffineWireTree.Solves t8088 goal := AffineWireTree.combine t8088 l8088 goal solve8089 solve8090
theorem solve8087 : AffineWireTree.Solves t8087 goal := N8087.conclusion
theorem solve8086 : AffineWireTree.Solves t8086 goal := N8086.conclusion
theorem solve8085 : AffineWireTree.Solves t8085 goal := AffineWireTree.combine t8085 l8085 goal solve8086 solve8087
theorem solve8084 : AffineWireTree.Solves t8084 goal := N8084.conclusion
theorem solve8083 : AffineWireTree.Solves t8083 goal := N8083.conclusion
theorem solve8082 : AffineWireTree.Solves t8082 goal := N8082.conclusion
theorem solve8081 : AffineWireTree.Solves t8081 goal := AffineWireTree.combine t8081 l8081 goal solve8082 solve8083
theorem solve8080 : AffineWireTree.Solves t8080 goal := N8080.conclusion
theorem solve8079 : AffineWireTree.Solves t8079 goal := N8079.conclusion
theorem solve8078 : AffineWireTree.Solves t8078 goal := N8078.conclusion
theorem solve8077 : AffineWireTree.Solves t8077 goal := N8077.conclusion
theorem solve8076 : AffineWireTree.Solves t8076 goal := AffineWireTree.combine t8076 l8076 goal solve8077 solve8078
theorem solve8075 : AffineWireTree.Solves t8075 goal := AffineWireTree.combine t8075 l8075 goal solve8076 solve8079
theorem solve8074 : AffineWireTree.Solves t8074 goal := AffineWireTree.combine t8074 l8074 goal solve8075 solve8080
theorem solve8073 : AffineWireTree.Solves t8073 goal := N8073.conclusion
theorem solve8072 : AffineWireTree.Solves t8072 goal := N8072.conclusion
theorem solve8071 : AffineWireTree.Solves t8071 goal := AffineWireTree.combine t8071 l8071 goal solve8072 solve8073
theorem solve8070 : AffineWireTree.Solves t8070 goal := AffineWireTree.combine t8070 l8070 goal solve8071 solve8074
theorem solve8069 : AffineWireTree.Solves t8069 goal := AffineWireTree.combine t8069 l8069 goal solve8070 solve8081
theorem solve8068 : AffineWireTree.Solves t8068 goal := N8068.conclusion
theorem solve8067 : AffineWireTree.Solves t8067 goal := N8067.conclusion
theorem solve8066 : AffineWireTree.Solves t8066 goal := AffineWireTree.combine t8066 l8066 goal solve8067 solve8068
theorem solve8065 : AffineWireTree.Solves t8065 goal := N8065.conclusion
theorem solve8064 : AffineWireTree.Solves t8064 goal := AffineWireTree.combine t8064 l8064 goal solve8065 solve8066
theorem solve8063 : AffineWireTree.Solves t8063 goal := AffineWireTree.combine t8063 l8063 goal solve8064 solve8069
theorem solve8062 : AffineWireTree.Solves t8062 goal := N8062.conclusion
theorem solve8061 : AffineWireTree.Solves t8061 goal := N8061.conclusion
theorem solve8060 : AffineWireTree.Solves t8060 goal := N8060.conclusion
theorem solve8059 : AffineWireTree.Solves t8059 goal := AffineWireTree.combine t8059 l8059 goal solve8060 solve8061
theorem solve8058 : AffineWireTree.Solves t8058 goal := N8058.conclusion
theorem solve8057 : AffineWireTree.Solves t8057 goal := N8057.conclusion
theorem solve8056 : AffineWireTree.Solves t8056 goal := AffineWireTree.combine t8056 l8056 goal solve8057 solve8058
theorem solve8055 : AffineWireTree.Solves t8055 goal := N8055.conclusion
theorem solve8054 : AffineWireTree.Solves t8054 goal := AffineWireTree.combine t8054 l8054 goal solve8055 solve8056
theorem solve8053 : AffineWireTree.Solves t8053 goal := AffineWireTree.combine t8053 l8053 goal solve8054 solve8059
theorem solve8052 : AffineWireTree.Solves t8052 goal := AffineWireTree.combine t8052 l8052 goal solve8053 solve8062
theorem solve8051 : AffineWireTree.Solves t8051 goal := AffineWireTree.combine t8051 l8051 goal solve8052 solve8063
theorem solve8050 : AffineWireTree.Solves t8050 goal := AffineWireTree.combine t8050 l8050 goal solve8051 solve8084
theorem solve8049 : AffineWireTree.Solves t8049 goal := N8049.conclusion
theorem solve8048 : AffineWireTree.Solves t8048 goal := N8048.conclusion
theorem solve8047 : AffineWireTree.Solves t8047 goal := AffineWireTree.combine t8047 l8047 goal solve8048 solve8049
theorem solve8046 : AffineWireTree.Solves t8046 goal := N8046.conclusion
theorem solve8045 : AffineWireTree.Solves t8045 goal := N8045.conclusion
theorem solve8044 : AffineWireTree.Solves t8044 goal := N8044.conclusion
theorem solve8043 : AffineWireTree.Solves t8043 goal := AffineWireTree.combine t8043 l8043 goal solve8044 solve8045
theorem solve8042 : AffineWireTree.Solves t8042 goal := AffineWireTree.combine t8042 l8042 goal solve8043 solve8046
theorem solve8041 : AffineWireTree.Solves t8041 goal := AffineWireTree.combine t8041 l8041 goal solve8042 solve8047
theorem solve8040 : AffineWireTree.Solves t8040 goal := N8040.conclusion
theorem solve8039 : AffineWireTree.Solves t8039 goal := N8039.conclusion
theorem solve8038 : AffineWireTree.Solves t8038 goal := N8038.conclusion
theorem solve8037 : AffineWireTree.Solves t8037 goal := AffineWireTree.combine t8037 l8037 goal solve8038 solve8039
theorem solve8036 : AffineWireTree.Solves t8036 goal := AffineWireTree.combine t8036 l8036 goal solve8037 solve8040
theorem solve8035 : AffineWireTree.Solves t8035 goal := N8035.conclusion
theorem solve8034 : AffineWireTree.Solves t8034 goal := N8034.conclusion
theorem solve8033 : AffineWireTree.Solves t8033 goal := AffineWireTree.combine t8033 l8033 goal solve8034 solve8035
theorem solve8032 : AffineWireTree.Solves t8032 goal := N8032.conclusion
theorem solve8031 : AffineWireTree.Solves t8031 goal := AffineWireTree.combine t8031 l8031 goal solve8032 solve8033
theorem solve8030 : AffineWireTree.Solves t8030 goal := N8030.conclusion
theorem solve8029 : AffineWireTree.Solves t8029 goal := AffineWireTree.combine t8029 l8029 goal solve8030 solve8031
theorem solve8028 : AffineWireTree.Solves t8028 goal := AffineWireTree.combine t8028 l8028 goal solve8029 solve8036
theorem solve8027 : AffineWireTree.Solves t8027 goal := AffineWireTree.combine t8027 l8027 goal solve8028 solve8041
theorem solve8026 : AffineWireTree.Solves t8026 goal := AffineWireTree.combine t8026 l8026 goal solve8027 solve8050
theorem solve8025 : AffineWireTree.Solves t8025 goal := AffineWireTree.combine t8025 l8025 goal solve8026 solve8085
theorem solve8024 : AffineWireTree.Solves t8024 goal := AffineWireTree.combine t8024 l8024 goal solve8025 solve8088
theorem solve8023 : AffineWireTree.Solves t8023 goal := AffineWireTree.combine t8023 l8023 goal solve8024 solve8095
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
    have v8023 : Valid t8023 x := by
      refine push_valid 38 t7961 ⟨negLinear l7961, true⟩ x v7961 ?_
      change 0 < evalLinear (negLinear l7961) x
      rw [evalLinear_neg, e7961]
      exact neg_pos.mpr (hneg 3151 (by decide))
    exact solve8023 x (fun j => hw.nonneg _) (weights_mass w hw) v8023
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
