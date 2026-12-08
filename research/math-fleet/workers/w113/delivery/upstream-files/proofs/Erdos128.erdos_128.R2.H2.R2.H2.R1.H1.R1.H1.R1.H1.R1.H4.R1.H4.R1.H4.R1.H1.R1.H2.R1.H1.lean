import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
def t16024 := AffineClosure.positive t16023 l16023
def l16024 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16025 := AffineClosure.positive t16024 l16024
def l16025 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t16026 := AffineClosure.positive t16025 l16025
def l16026 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16027 := AffineClosure.positive t16026 l16026
def l16027 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16028 := AffineClosure.positive t16027 l16027
def t16029 := AffineClosure.negative t16027 l16027
def t16030 := AffineClosure.negative t16026 l16026
def t16031 := AffineClosure.negative t16025 l16025
def l16031 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16032 := AffineClosure.positive t16031 l16031
def l16032 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,-1,1,1]
def t16033 := AffineClosure.positive t16032 l16032
def l16033 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,1,1]
def t16034 := AffineClosure.positive t16033 l16033
def l16034 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16035 := AffineClosure.positive t16034 l16034
def l16035 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16036 := AffineClosure.positive t16035 l16035
def l16036 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16037 := AffineClosure.positive t16036 l16036
def l16037 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16038 := AffineClosure.positive t16037 l16037
def t16039 := AffineClosure.negative t16037 l16037
def t16040 := AffineClosure.negative t16036 l16036
def t16041 := AffineClosure.negative t16035 l16035
def t16042 := AffineClosure.negative t16034 l16034
def t16043 := AffineClosure.negative t16033 l16033
def l16043 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16044 := AffineClosure.positive t16043 l16043
def l16044 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16045 := AffineClosure.positive t16044 l16044
def l16045 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16046 := AffineClosure.positive t16045 l16045
def l16046 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t16047 := AffineClosure.positive t16046 l16046
def l16047 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16048 := AffineClosure.positive t16047 l16047
def t16049 := AffineClosure.negative t16047 l16047
def t16050 := AffineClosure.negative t16046 l16046
def t16051 := AffineClosure.negative t16045 l16045
def t16052 := AffineClosure.negative t16044 l16044
def t16053 := AffineClosure.negative t16043 l16043
def t16054 := AffineClosure.negative t16032 l16032
def l16054 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t16055 := AffineClosure.positive t16054 l16054
def l16055 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t16056 := AffineClosure.positive t16055 l16055
def l16056 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16057 := AffineClosure.positive t16056 l16056
def l16057 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t16058 := AffineClosure.positive t16057 l16057
def t16059 := AffineClosure.negative t16057 l16057
def t16060 := AffineClosure.negative t16056 l16056
def l16060 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16061 := AffineClosure.positive t16060 l16060
def t16062 := AffineClosure.negative t16060 l16060
def t16063 := AffineClosure.negative t16055 l16055
def t16064 := AffineClosure.negative t16054 l16054
def l16064 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16065 := AffineClosure.positive t16064 l16064
def t16066 := AffineClosure.negative t16064 l16064
def l16066 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t16067 := AffineClosure.positive t16066 l16066
def t16068 := AffineClosure.negative t16066 l16066
def l16068 : Linear 13 := ![1,-1,-1,1,-1,1,1,-1,-1,1,-1,1,1]
def t16069 := AffineClosure.positive t16068 l16068
def t16070 := AffineClosure.negative t16068 l16068
def l16070 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16071 := AffineClosure.positive t16070 l16070
def l16071 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,1]
def t16072 := AffineClosure.positive t16071 l16071
def t16073 := AffineClosure.negative t16071 l16071
def l16073 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t16074 := AffineClosure.positive t16073 l16073
def t16075 := AffineClosure.negative t16073 l16073
def t16076 := AffineClosure.negative t16070 l16070
def t16077 := AffineClosure.negative t16031 l16031
def l16077 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,1]
def t16078 := AffineClosure.positive t16077 l16077
def t16079 := AffineClosure.negative t16077 l16077
end W113Vega13.C00

namespace W113Vega13.C00.N16028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x211d4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x3e615,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020137020704]⟩,⟨2,0x19f2d,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013702]⟩,⟨2,0x236de,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,11725,0x1001010111200,[.raw 2 0x1f7757f 23 0x136020a350533052e052c0a2b02210220021f041d0f13]⟩,⟨2,0x3d7ba,0x110201010001,[.raw 2 0x35fddfd 29 0x12f021e351931192e02271424021f101d0c191618021432031e014619]⟩,⟨2,93893,0x110011001211,[.raw 2 0x35f5f75 23 0x12d0203040a360a350a330a32052e0220061d02180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16028.length) := [(5151,0,0),(10214,0,1),(9605,0,2),(10336,0,3),(11259,0,4),(10061,0,5),(10929,0,6),(10411,0,7),(10195,0,8),(10147,0,9),(9942,0,10),(10856,0,11),(10785,0,12),(4998,1,1),(12017,1,2),(10138,1,3),(8733,1,4),(10408,1,5),(10117,1,6),(9961,1,7),(10386,1,8),(10329,1,9),(10812,1,10),(8720,1,11),(9491,1,12),(0x453c3,1,45),(5286,2,2),(10185,2,3),(9362,2,4),(10508,2,5),(8954,2,6),(10177,2,7),(10425,2,8),(10696,2,9),(10498,2,10),(10986,2,11),(9916,2,12),(5178,3,3),(10294,3,4),(10357,3,5),(10305,3,6),(10395,3,7),(10325,3,8),(10321,3,9),(10311,3,10),(10307,3,11),(10370,3,12),(0xdb54d,3,15),(0xdc783,3,25),(0xf6b40,3,33),(0x26527a,3,36),(0x1ff4a,3,38),(92065,3,40),(58734,3,44),(0x3ae533,3,45),(0x61b3b3,3,47),(0x6696c,3,49),(4989,4,4),(10723,4,5),(9952,4,6),(10176,4,7),(10901,4,8),(11000,4,9),(11313,4,10),(9943,4,11),(9690,4,12),(0x7d4c9,4,35),(5051,5,5),(10873,5,6),(10467,5,7),(10027,5,8),(9903,5,9),(9798,5,10),(10354,5,11),(10749,5,12),(4397,6,6),(10190,6,7),(10841,6,8),(11188,6,9),(11143,6,10),(10921,6,11),(9702,6,12),(0x96f29,6,49),(0x1be4d8,6,53),(5190,7,7),(10398,7,8),(10392,7,9),(10448,7,10),(10198,7,11),(10256,7,12),(0x8d81f,7,25),(0xc2951,7,46),(4978,8,8),(9897,8,9),(9770,8,10),(10326,8,11),(10693,8,12),(4810,9,9),(9595,9,10),(10149,9,11),(10796,9,12),(4672,10,10),(10582,10,11),(11033,10,12),(4407,11,11),(10025,11,12),(4900,12,12),(38469,13,25),(0x25ad6,13,35),(9419,13,39),(0x14fda0,14,35),(0x6a2db,14,53),(620,15,39),(0x618bc,18,35),(31254,20,30),(0x42843,23,35),(0x21545,24,24),(6202,24,39),(12708,25,34),(0x8c772,25,54),(0xd1b7d,25,55),(9857,26,35),(30226,29,39),(0x40d54,29,47),(21640,30,32),(27926,30,39),(62809,30,43),(0x78fce,30,46),(10612,30,49),(0xa81eb,30,52),(0xaa39f,30,54),(0x1ac51,30,55),(0x1aaa0,31,35),(5192,32,39),(0x837d7,32,43),(0x7dccb,32,46),(0xc0084,32,53),(0x655fb,33,35),(78225,34,44),(0x29426,34,45),(19809,34,46),(96868,35,40),(14438,35,42),(2467,35,45),(0x2a2320,35,47),(0x7327b,35,51),(0x246563,36,44),(0x2b58fc,36,45),(0xe9d14,36,46),(652,39,40),(21533,39,47),(4448,39,50),(527,40,40),(0x36bd8,43,43),(0x21067c,43,45),(97892,43,49),(0xb12c7,43,51),(86699,45,49),(0xdf5fe,45,53),(71177,46,46),(0xf1928,46,47),(0x44437,46,51),(0x777ee,46,53),(0x329d5d,47,47),(0x42199,47,53),(0xaeb9c,49,53),(0x728d4,50,52),(0xc25ab,51,53),(0x125dd0,51,54),(0xc0256,52,53),(0x20ab7,53,53),(0x1cda40,53,54),(0x15d8b6,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(494,![6,-33,30,0,-9,-3,26,-2,-3,-10,1,-40,-3]),(189,![23,-30,-19,0,-35,22,-38,-6,22,30,40,-11,-30])]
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
theorem conclusion : AffineWireTree.Solves t16028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16028

namespace W113Vega13.C00.N16029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3487613b1fe6b2e59ecea,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xa7adccb13e4db3bc593ba,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x1dfbd1b61a90897e846e4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602012f020104]⟩,⟨2,0x43e2da999eabbe3d8757e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x3e4952fbd332c4f343bae,0x1001010111200,[.raw 2 0x1f7757f 23 0x136020a350533052e052c0a2b02210220021f041d0f13]⟩,⟨2,0x26e3c5514e68711c652d8,0x1000210101110,[.raw 2 0x1ff7757 10 0x137020104012f020904]⟩,⟨2,0x1576fd0200d78b6eace92,0x1001010101112,[.raw 2 0x1f77757 21 0x53519311e2e052b01270c1a0a120a033c11012f02]⟩,⟨2,0x927278114944649346d2,0x2100100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x3ab50e0c57f2f2201efa2,0x1001010100112,[.raw 2 0x1f777d7 19 0x1e351e301e2e012a0a1a0c19550d012f020304]⟩,⟨2,0xca5c6c03567e73981e74,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x6f6945d3f300dd077c0e,0x110101011002,[.raw 2 0x35ddd7f 19 0x12f0203041e351e301e2e012a0a1a0c19550d]⟩,⟨2,0x3570f836216f7071fc1e2,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x10dfeabcb6b9f4541a86e,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x36fcfbdf783c958c2383a,0x1001010100102,[.raw 2 0x1f777df 18 0x1360135012f012e012b0a012f0203020106]⟩,⟨2,0x52a2805567c8478c7444,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xd6846f1fa20694f63264,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1dbbca8b04ff476724aea,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1dbbca8b04ff476724aea,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16029.length) := [(0x36401707ba61f9baad060,1,17),(0xc04593d3a02fcec0e67e,1,39),(0x87ef12058e22fc620b8f8,3,26),(0x21c11f75faf2933e022b0,3,38),(0x48d42d01d40dd25818aa8,3,40),(0x266b509a02c2bb5ead506,3,41),(0x2a3c2421edad749191404,13,14),(0xd171c1b2652cb469dfbd0,13,43),(0x2b86bf07c3b624b2b89b0,13,49),(0xbd9e60ec084e124755e70,13,53),(0x17c052a16adc8581d76134,14,35),(0x80fd908856e139c500c4,14,39),(0x72af44e10ecf0b40b7f40,14,45),(0x4c9eb70b6e491b06efe12,14,53),(0x58066ccad12a27390e3a2,15,55),(0x84504052626aa63fb18e0,16,49),(0x70cd283f49876dfaf5e0e,16,53),(0x11b2c8193bc81938538266,16,54),(0x322537100ad5f944d4550,17,25),(0x84a2fce6f1e30a8566d8,20,25),(0x63714d225df938629a9a8,20,46),(0x120b77ad2959f92b54738,20,55),(0x59ab21a42a1eb545275c,22,25),(0x1e65f3707f3ef037d68a8,22,45),(0x5065a29ed6c9a13a52e4,23,30),(0x3a329992f60312c5f12ec,24,25),(0xea1b79f7cf5d252b592,24,53),(0x2960dd8ca5c575f96b692,24,55),(0x4c86a8cc228a2135ed1c0,25,26),(0x25f8d083db3f3aac29274,25,33),(0x1b085106f7fee27e680e,25,39),(0x96fc2dbd36cb1ae1e6650,25,49),(0x293fee8ec934ad0fc097c,25,54),(0x1570567dc5c97c65da6978,26,35),(0x78bc36d787fc7fc0a6bdc,26,53),(0xd0b39bac3f4f2eff2090c,26,54),(0x329e8fd548ac682183824,27,46),(0x8632ab31e339fd2f40f44,28,29),(0x42ebfb3cb985342ac9b4,28,46),(0x8430f9c33b46f4c470528,29,29),(0x41b43061d625b15628b64,29,32),(0x926f8697a1e6783deda4,29,39),(0x6b2b4d57ebb420902c40c,29,46),(0x1cc9f849f53e79b7a7b6,29,50),(0x2738285a535331f414c2c,30,31),(0xfae0350f71a70fda9ac4,30,33),(0x948717fc97a464d548002,30,49),(0xd0c0e8e0de3ca5d149c08,31,49),(0x13302defa67bf021696d8,32,46),(0x2960dd8ca5c575f96b692,32,55),(0xa570d6d14ca8e5b8250ec,33,35),(0x6180b3b0bf9d675b7c82,33,39),(0x159979a758f9800026d00c,33,53),(0x8c30ea1e33d97e6367b6,33,55),(0x5163682596ceebdc18626,35,38),(0x1a063252207c4b9621728,35,40),(0x1c8a0e9e78f8f6518eb5e,35,41),(0x58b930e39d892cdad3708,35,42),(0x5e108bf81573a4cbea3d,38,46),(0x435b13b4798c7c3e64650,38,55),(0x3f1c2d2566c5fd27077,39,39),(0xa50b27b21cd960b11c51,39,44),(0x414fc83a43db23278db1,39,50),(0x4badba7169a0fed0077c,39,54),(0x5ab4714ac5e078ec3a8,40,43),(0x8878c2bde848ae444f47,40,47),(0x36c03218ef5331baceb1,40,49),(0xd158cca7f9d3678e5b33,40,54),(0x18583b1950c5aaf8b3d2,41,46),(0x14d8b73f1cd43637f6607,42,46),(0x1d2b15cf557323df8117,42,51),(0x378dbaa166e7d762b0b9a,42,55),(0x107311e9f81e686f3d25bc,49,49),(0x5438bc8f4794a07b08329,51,53)]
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
theorem conclusion : AffineWireTree.Solves t16029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16029

namespace W113Vega13.C00.N16030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18cca75ae0567c4eb8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x2e3280b27c803cfe4,0x1000200111100,[.raw 2 0x1fff55f 10 0x1340201360209020706]⟩,⟨2,0x27202417c78f8d9c64,0x1000210111100,[.raw 2 0x1ff755f 10 0x1340207040136020904]⟩,⟨2,0x78d6ef0262495a668,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x468d8316cf39176554,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x14e1d1afaa588cae5c,0x1001010101112,[.raw 2 0x1f77757 21 0x53519311e2e052b01270c1a0a120a033c11012f02]⟩,⟨2,0x51583386c59e10fd8,0x1001210110100,[.raw 2 0x1f775df 33 0x19354b331932019630322e01c82c08290226141d01be180a0d03db170136020304]⟩,⟨2,0x9b3b308cac04b0700,0x1001010100112,[.raw 2 0x1f777d7 19 0x1e351e301e2e012a0a1a0c19550d012f020304]⟩,⟨2,0x67324302e93a241c8,0x2011011010011,[.raw 2 0x3d75df5 19 0x531052b0220021d02190218020d0a0f013502]⟩,⟨2,0x40d8649a9546cad5c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020134020904]⟩,⟨2,0xec07b79bf353caad8,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02143605350531052e0127021d061a02190c180a030a011e17]⟩,⟨2,0x9513b0927b56d43a8,0x110101011002,[.raw 2 0x35ddd7f 19 0x12f0203041e351e301e2e012a0a1a0c19550d]⟩,⟨2,0xb42a38f9bd07af948,0x110201001011,[.raw 2 0x35fdf75 33 0x13602030419354b331932019630322e01c82c08290226141d01be180a0d03db17]⟩,⟨2,0x149453be2ad3cfa78,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x85a5e160e00ea63cc,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16030.length) := [(0x6f93bfc57f7e4f980,1,39),(0xf13ea3ff17fd23be58,3,26),(0xee0d02cdd33c3ffbe8,3,33),(0x3101810b2b9c3a37d4,3,38),(0x47d8c8ffdce6ce064,3,40),(0x1928f40d37391aa734,3,41),(0x94d46bd781ec3a5e10,7,15),(0xb1b9be6e561a962338,7,32),(0x506349d424f8b06a3c,7,49),(0x2538fa5638629b2e78,13,25),(0x6dcd7a645eb31f99fc,14,35),(0x1bb46904cdd0723004,14,53),(0x59dfc6086c78c69c8,15,25),(0x3414b6311716b4c424,15,35),(0x2118106b291eaaa68,16,25),(0x8d76bdf3125514d44,16,35),(0xe124ca71fa2f5d4c8,16,49),(0x91331ad64f1b1cc008,17,35),(0x4f67b1f36e68566cc,17,39),(0x42facbe7cf11c52e8,18,35),(0x3458e587cdda059860,23,35),(0x676cdf9df576ca4178,24,24),(0x19cb8acd48c07e81f0,24,30),(0x3e1e38327036fb0f00,24,35),(0x1d90bfa2283652bf48,24,50),(0x16f7ecda8e03bd20ec,24,51),(0xa3d7e5f6e747e1c06c,24,52),(0x1851dbbe7ee5b9fa2b8,24,54),(0x2dfdc0f52d203015c,25,25),(0x33003348e560d1b938,25,29),(0x28bca2183cef1c5f0,25,33),(0x2b5dbdfbee3ca76828,25,49),(0x13d6eda24ebdc6880c,25,51),(0x639addf8f73c652e18,25,52),(0x847d04bd83733fc680,26,35),(0x33adb16cf59dbdc314,26,53),(0x83a04b2a3627c3388,27,46),(0xc3aac171f19000282c,29,54),(0xa5785217cd9955408,30,34),(0x3983e3be9230dc5330,30,49),(0xbf5d3327714608320,30,51),(0x373c32197c8aadeab0,31,35),(0x8634464691bbabbed8,31,46),(0x40b31e632f397a204,32,39),(0x1c393020b3668c9b18,32,43),(0x457a4a49d31579cfd4,32,46),(0xf541c3d1cc27a54a04,32,54),(0x57e0b14c0f1b1b0444,33,53),(0x89d20bde64ce18e36c,33,54),(0x6c8cdcd36df5f97fa,35,40),(0x106c2ffe2d0b0a0d6e,35,41),(0x115fc78d3833eae0a0,35,42),(0x4746843bbe0b4959a,38,43),(0x11dc81e541590eb80,38,46),(0x97e858089613a70,39,39),(0x7b7f64ec6a9cfc3f0,39,46),(0x206c324d4aa3656ae,39,48),(0x41fe458c00f706340,39,51),(0x133f2b307f49c3a16,39,52),(0x2f644b526342d23bc,40,47),(0x21940d85c5d5e4a0c,40,49),(0x406b08a0297e168c2,40,52),(0x407253c79bdfda1599,43,43),(0x240ad468210f2e68802,43,45),(0x7cf3c63aa5f312b3de,43,46),(0x7b8bf315672e8827dc,44,53),(0x158e6a2679b1f4ac8b,45,45),(0x10742f659ac5128e5fe,45,53),(0x94b970234d55d265c5,46,46),(0x4079729bddec88f6c,46,47),(0x98c2524b78e10ddfa6,46,50),(0x63d1be9a7ae26ecbd9,49,49),(0x741bb3ff7d9c40030,49,53),(0x2e3ea0f80b24279658,50,50),(0x6d73e3ca422ab580a,51,51),(0xcec64419e4044c2ae4,51,53),(0x6dce647463182868ac,52,54)]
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
theorem conclusion : AffineWireTree.Solves t16030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16030

namespace W113Vega13.C00.N16038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3727d66d41275c3be2d36,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020134020b04]⟩,⟨2,0x30508d3fcc9e036a98e16e,0x1001010101112,[.raw 2 0x1f77757 28 0x53a053805345031552e03270a23181a02181e120a03019b17012f02]⟩,⟨2,0x164f54b005a8a50b9e3720,0x1001010100112,[.raw 2 0x1f777d7 25 0xf3b053a28332d2e0127041a04130c1202104613012f020304]⟩,⟨2,0x10df51edfa820bd000d344,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0xee46122348e8fcfc773e0,0x111211000011,[.raw 2 0x3575ff5 30 0x193c32381933642f642e192b032807273224141f281d0a1801af19013402]⟩,⟨2,0x30f14679447d7fd37c72d8,0x2111011000011,[.raw 2 0x3575ff5 25 0x193a323819334b2f192e192b0128042732230a0e6415013402]⟩,⟨2,0x21a5353306c451ec680604,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x6ee1f20f7181c5a3b53c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x82f5e7c033a37cfe6fdf6,0x1010010000112,[.raw 2 0x1df7fd7 14 0x133020132012f012e020b04030a]⟩,⟨2,0x35ac66613aaae57aa67a4a,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x10def789c2534632501622,0x1010010001112,[.raw 2 0x1df7f57 14 0x131020132012f012e020b02030a]⟩,⟨2,0x14450c172dacdce2d09678,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x19ba17703e66f5e7a62d6c,0x110101020001,[.raw 2 0x35ddffd 34 0x12f0201823c4b3b4b395a3801913423310f2e062746231e20221a1614101001f51b]⟩,⟨2,0x5242f2b84c79c2baf30c4,0x110101010002,[.raw 2 0x35dddff 28 0x12f02053a053805345031552e03270a23181a02181e120a03019b17]⟩,⟨2,0x130ebe14938703d839b742,0x110101011002,[.raw 2 0x35ddd7f 25 0x12f0203040f3b053a28332d2e0127041a04130c1202104613]⟩,⟨2,0x7a5c3a5a52812545bcfc6,0x1000110121100,[.raw 2 0x1fd775f 17 0x537053114240a2302200818140d013902]⟩,⟨2,0x1efaaf7ef8557ee4b1e24,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013102]⟩,⟨2,0x584d0be0b943eb82f3fc8,0x2101101111000,[.raw 2 0x375d57f 10 0x132020b020306013302]⟩,⟨2,0x411b0d37cc70979379f00,0x1101111002,[.raw 2 0x3f5d57f 14 0x132012f012e0403080133020b04]⟩,⟨2,0x1a4313b98bc1a58364244a,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1320203040133020b04]⟩,⟨2,0x3acf676015ce50078ae0b4,0x1011020011,[.raw 2 0x3f75ff5 27 0x13c0264397d346431642f0427012601c8221e111e0f320b01c815]⟩,⟨2,0x1bdbfdef9552be5943d2a,0x1101010021011,[.raw 2 0x1777f75 19 0x13802053c0a330a32052f052e082002140f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16038.length) := [(0x2719838a7faff09b84c088,3,40),(0xbd88bf2cef4fbf5c26632,3,41),(0x5abe8214c1467b1cbd74ec,13,46),(0x3cdffd1ff11d4f306edbf2,13,49),(0x15881bfdb0968e755933260,14,35),(0x66a5c545578d9b7fa3c6a6,14,51),(0x406ce14b30e8ac7f8bb734,15,46),(0x2d0c70c582e93e626ae5c4,16,31),(0xdb4247ba7034f8723477f6,16,46),(0x46647fa7a4ce083f58174,16,49),(0x39f2b9d07b86afc196f954,17,35),(0xa205eecd7ff43cc142a0a,17,39),(0x59579efd8f3979f4f8b25c,17,55),(0x554eb55e9226536ebeb40a,17,58),(0x2d6a0c5b355ab91862eafc,20,46),(0xbeb25422942bbf191e6bf0,20,60),(0x8883bdda410938fef412d2,23,60),(0x42628bc13d5af077c6cfb8,24,34),(0x1eb4e47153b70a3fb2c28,24,35),(0x87644af59c53c80def5d48,24,52),(0x35ad8f5273b750309cbdb2,24,55),(0x40e00aabe83d1113e88d04,24,60),(0x4abcc81a7e8622a137288e,25,46),(0xb7b767715aedaf57a917c,25,56),(0x17838e3eb3ca2a5a32162a,25,58),(0x6e8f65c7dad96f2a6c1140,27,35),(0xd4c25224487261a3a605e,27,39),(0x70ea5a47f956a1c2292c94,27,60),(0x3188ce653ebedaed6611c,28,39),(0xa01695aaeda84d746b0a18,29,36),(0x70ec01bca99b546baf846,29,39),(0x174f52214fd11d6926b6f24,29,47),(0x84485a2db04f85c18fedd2,29,55),(0xebca0a619ed32208c9fea0,29,60),(0x16bf3919989131c99dc0e,30,56),(0x115901d933fb6ad5014ce4,30,58),(0x22e88a77ed3821328a5f8,31,39),(0xba61649256b07daeaadde,31,49),(0xf016ec41dcfff92134275e,31,51),(0xded9103e31c731a0ebad8,31,56),(0x42380d55d6136e694e45a,33,39),(0x1eea03f88ab32b182673e4,33,51),(0x1206a95ec0bcd751ef298e,34,38),(0x22ca2523710d544b2556f4,34,40),(0x3531d5ac55810272b0b0c4,34,42),(0x247cb1e48496c6d671eb76,36,38),(0xb34d8994b05c7e18dfe6,38,39),(0x48602a849f2806312730c,38,58),(0xb0c464c9f0442735c24,39,39),(0xb47f1d373a899b1c9a57,39,40),(0xe9964040e51ed48a84e90,39,47),(0xc2290f0cb7d0083e527bc,39,50),(0x12ab6b15a65124113021c,39,58),(0x5579c77c0561a97d7447,40,40),(0x2ea332ca8133002e4395c,40,46),(0x18d8771a39da0f6f81c70b,40,47),(0xfc4de253b6815f94c414c,40,49),(0x92c4a1b4e54a76e9e17bf,40,60),(0x2c03f032047b082998cee,41,49),(0xa9176c43cd329623803c,42,49),(0x180626b5d2a9c1f6521825,42,58),(0x68599e5f613fc58d8f832,42,60),(0x3dd9a0fe1cc771cbf7a3dc,44,58),(0x4a53e9cc10aba25400ddf7,46,50),(0x109ef0de64f59408cab14ff,46,53),(0x8e5897be395b500e01ea7f,47,47),(0x1157c03c1081775e51a78e1,52,52),(0x556090930e91e021bcd114,52,56),(0xa64b338ff287b35e84661f,55,56),(0xf20804553d0af9ef517464,55,58)]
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
theorem conclusion : AffineWireTree.Solves t16038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16038

namespace W113Vega13.C00.N16039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1e7a1980c03eccddcf86a,0x2111011000011,[.raw 2 0x3575ff5 25 0x193a323819334b2f192e192b0128042732230a0e6415013402]⟩,⟨2,0x7e7f63dacc236831770f4a,0x111011020011,[.raw 2 0x3575ff5 28 0x643b7d397d387d354b2f192e4b2d03280227281e141d02c517013402]⟩,⟨2,0x7273b6fdbb812c269e21c8c,0x1000100121100,[.raw 2 0x1fdf75f 28 0x13402643b7d397d387d354b2f192e4b2d03280227281e141d02c517]⟩,⟨2,0x118ea92df92f74cd9846224,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xa817c09a20e5fa89ea9e45e,0x2000100111100,[.raw 2 0x3fdf55f 25 0x13402193a323819334b2f192e192b0128042732230a0e6415]⟩,⟨2,0x5845459582d051ab54b9e2a,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,0x4c4bb11e4839046a96c7054,0x1001010100112,[.raw 2 0x1f777d7 39 0x1963c01963b01963a01963801963403c23305ee2e0d2a0c27461a3c19781209c919012f020304]⟩,⟨2,0x19ae868333a45b420a01a76,0x1001010120110,[.raw 2 0x1f777d7 10 0x13b020104012f020304]⟩,⟨2,0xc5b78000a65fbc5a2dc6,0x1001010121110,[.raw 2 0x1f77757 10 0x13b0203020106012f02]⟩,⟨2,0x16f78b5a169637ee6b1f3ec,0x1110010001112,[.raw 2 0x15f7f57 19 0x13c01380131012d02090132012f012e020308]⟩,⟨2,0x44466003dbc9d4badb78cd6,0x1001010110200,[.raw 2 0x1f775ff 19 0x13b020a3c0a3a052e0220061f021d0a030f0f]⟩,⟨2,0x56ffd8bbe6345d56dcef510,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x5ca69162fcbc6088756a2b6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x7a7f533bd4a154a7834ad02,0x1010010001112,[.raw 2 0x1df7f57 14 0x131020132012f012e020b02030a]⟩,⟨2,0x133bb3110e5f49af7285dacc,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13a02013c020704]⟩,⟨2,0xdfaa21efe61b80e2adaa9ca,0x1001001010012,[.raw 2 0x1f7ddf7 14 0x13a02013c012f012e020702030a]⟩,⟨2,0x31ede356e067285c1ea56ec,0x1001001011012,[.raw 2 0x1f7dd77 14 0x13a020304013c012f012e020708]⟩,⟨2,0x50830f2acee9f638eda5658,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02053a0a380f340f2e01270a24021f021d0218021704141e17]⟩,⟨2,0x2af9b75249db4663e3e04b2,0x110101011002,[.raw 2 0x35ddd7f 39 0x12f02030401963c01963b01963a01963801963403c23305ee2e0d2a0c27461a3c19781209c919]⟩,⟨2,0x177903bb3f11a5ed7cc96d0,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0xac858c6ef8603f073ca476e,0x1100100121100,[.raw 2 0x17df75f 13 0x13c01380134012c0209013502]⟩,⟨2,0x2c6b8181000f24c0e91c66,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012d020304]⟩,⟨2,0xf47619480850eb7f1d72bc,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d020a3c0a3a052e0220021d06180a030f0f]⟩,⟨2,0x4ad6cf87d59f9feffdd4fbe,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x1bf82e062f161b0a9a69242,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xd2e91f7b5abb6dc119d7fe,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16039.length) := [(0xb20e4c20e47dbcb806eb216,3,40),(0x5e1786b051d69a41c5e7f42,3,41),(0xc35493e8a98a4eb4bcfce9e,14,49),(0x16242aa6130d6aef0371a89e,14,56),(0xdd3bcbda10b8cda3b94099e,15,60),(0x17191a7953e29b15f50cfcb0,16,24),(0x899dc8ba531b7d0e49205ec,16,31),(0x73b0b776783984abe3eaff2,16,46),(0x29bda830fc7abfd88be0514,16,49),(0x2d3c7769f131beaef5a72f26,16,60),(0x1ac181afca9fbb1ba1d7f7e,17,39),(0x5ca45417b86a5e5a88f8aea,17,55),(0x7888f2e7bfb0bc4214c1bc4,18,55),(0x5f98e415fce642e080ee2a4,20,30),(0x18610b618a2c39bb7665cec8,20,46),(0x140c70ef7f8535bb4901ef04,21,46),(0x5661e98312edd51fe06cbc4,22,35),(0x2212bdd9d27110f8130b53ca,22,49),(0xf44e30d6879f8338d539078,22,55),(0x411d1d38bc4c44875afbd0,23,25),(0x5f5e70babafb8df9bf3938c,23,29),(0x27d6046e5a6f11736be3894,23,30),(0xc2b8314062f6931a479dc84,24,24),(0x808daa974edc3e9084f48c,24,40),(0x4f55ee3c8bc1ec748cf86a,24,41),(0x7c2407144e1c1d9ec79d6c6,24,44),(0x21dba7e19800ba3b3040929c,25,58),(0xeb7b9d2f73951db0032e7bc,27,51),(0x7bb31f2916f9e0b7852c34e,27,52),(0x3927d1512381ad2f0c03794,29,30),(0x6ef12bcbed72e2ab88bb804,29,31),(0x30947f1eefdce9d1dbf512e,29,39),(0x141425a4da5b03785a77d3c,29,40),(0x1b0092afb6f48573bcc5aea4,29,47),(0x7d6b64a4c10a3e6c75fda4c,30,31),(0x1b2469c46a82f0413e93ab0,30,32),(0xc2d2a9bdcc199cba61e6,30,39),(0x2697246b4e4a8564810889f4,30,43),(0x72da9e3e9c1800b9adbf234,31,32),(0xe77a981b7e7330ec2e1402,32,39),(0x5d60355eb0a4ec948c92cc,32,40),(0x2083206c171c348b4ad76c58,33,46),(0x13a153eb7f16303dae3188,34,38),(0x64bb2bfd32c6a20cf015d7e,34,40),(0x48143752281c52cd7f8200e,35,38),(0x78e476fd567c52da34674ac,35,42),(0x243acf15ecaa520a9de6dc3,38,46),(0x2e5928ce6e2f59afe1b6fd3,38,52),(0x15a002d4289c5ab93e0e95,39,39),(0x4fb1f3012436288770f508,39,44),(0x551017fa9d0a1314738027d,39,46),(0x40fec59851b94640633fb14,39,53),(0x174841aa123f3ea8d71f85a,39,56),(0x353917c23c4ffff10e1ecca,39,58),(0x35fde49a6203bea59268a,40,40),(0xdd59874e455af821cf0dde,40,50),(0x23e9d00ecbfd54543456fb2,40,52),(0xacaa5e73475baf25d8c985f,40,53),(0x2ae3d6f69ab1ce787a1494e,40,56),(0xa47b2e5771b0ff2114b59a8,41,46),(0x665e4959b49c46ccb6a3b74,41,47),(0xaa3c0bfbacc95e11e7271d,41,50),(0xa76cd22fe9138bf3617096,41,52),(0x9dbdd3b9f04e094e9210b5,42,56),(0xb051c356e6a5687edd2fe19,46,52),(0x685a247a7732df9d5db0cb2,56,60)]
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
theorem conclusion : AffineWireTree.Solves t16039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16039

namespace W113Vega13.C00.N16040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x461a15c997f35a479329de0c,0x2111011000011,[.raw 2 0x3575ff5 25 0x193a323819334b2f192e192b0128042732230a0e6415013402]⟩,⟨2,0xb1bf7e59550fa5a3c4200916,0x2000100111100,[.raw 2 0x3fdf55f 25 0x13402193a323819334b2f192e192b0128042732230a0e6415]⟩,⟨2,0xd267a8cd18133e07203aa66,0x1000200111100,[.raw 2 0x1fff55f 35 0x134027d3b4b381937193301e12f01c82e4b2b03280c27461d141b281801fa0702f71b]⟩,⟨2,0x2c8e6a1ab6dff0f2d09697ce,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x61a543533077ee58191f2980,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x553d357a03309c224706d15c,0x1001010100112,[.raw 2 0x1f777d7 40 0x1af3a01e13801e13403903304f12e122a072702de231419461814164612141108b31b012f020304]⟩,⟨2,0x6e29022dfcdd8d8b06d135a6,0x111001020011,[.raw 2 0x357dff5 17 0x139020537053114240a2302200818140d]⟩,⟨2,0x2207fc37eb83ad19e15169fc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020134020904]⟩,⟨2,0x129e2a4103859dd3669fba60,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x23a2f33d8be296c354ce9e88,0x1001210101110,[.raw 2 0x1f77757 26 0x373b373a372e0327081f081a3418081408131610019615012f02]⟩,⟨2,0x27ad74f98b2de16dd3bfae40,0x1010010001112,[.raw 2 0x1df7f57 14 0x131020132012f012e020b02030a]⟩,⟨2,0x79ab18d602aea84128f3abd4,0x110201010001,[.raw 2 0x35fddfd 26 0x12f02373b373a372e0327081f081a3418081408131610019615]⟩,⟨2,0xc2fb7674062aa6f8258522,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x464b09258732c775021d7a0,0x1100100121100,[.raw 2 0x17df75f 8 0x134020b04013502]⟩,⟨2,0x1d492ec7911b252970dba584,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0xb954c5fb3c68adfd81d5a4c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x1c72808307fbe5e87264515a,0x110101001012,[.raw 2 0x35ddf77 29 0x13b02053a05381933282f192e3c23021a161804120411060e020d3219]⟩,⟨2,0xfc4d40d8d565cf2ae1e040,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012d020304]⟩,⟨2,0x6f07964066f71b2bbb2668a,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16040.length) := [(0x3407ac34533eb0dc2c1adfe4,3,39),(0xe79ace645010b3019789bde2,13,55),(0x20d494dba82fb27fbdc6d3f74,14,35),(0xada194e74ff97b1281563e6,14,39),(0xd184e8d9c30095082ec0497a,14,51),(0x149c044247ad3d855ce8a098,16,16),(0x34b0817ce62a5078f68c8a6c,16,30),(0x4398d43a8578167538f0cb0,16,32),(0xe89c251057fd9283f7308464,17,55),(0x1153a4606c482e11102637d0,18,35),(0x46689b2b57d151656155d64a,18,58),(0x3c5d11b8c91f65b98340c6c8,19,44),(0x18b45a727027ae8969748cae,19,55),(0x160ce87e5c97e70d76ed4e2a6,20,46),(0x10db8b1a4467404a291116e48,21,46),(0x1e5cfcded4438596a3ea1b29c,22,35),(0x24c617f7a41660b98ba7632ca,22,55),(0x8f43884339fe3f17bc516fa0,22,59),(0xc36c2e45bb149d4e70bce88,23,46),(0x10559182df89a2f28a59104f8,24,24),(0x24ff77ec68b151f52d890276,24,39),(0xe1e3a376693364054cde102,24,40),(0x793dbb2982b017899d0a188,24,44),(0xee0f9cdff786fc82c510d536,24,50),(0x5633bc37225588b7346bf42c,25,29),(0x735bb62be609ea65c3136ffa,25,56),(0x75616cc06972ec81fce376f0,25,58),(0x2564e7742827c8dcaeb429c,26,55),(0x4cc94125584ccaa3a6772500,26,56),(0x3a165d0e3de58c1939f7a3ec,26,59),(0x859e3d95e0c98f657e80042,27,39),(0x5c7a9f334350b231579a20c2,27,59),(0x13f1d333234bd30bf290a0c08,28,59),(0x3bfa6aee4bbf061537d9c514,29,30),(0x82943a2603549c6dbeabba66,29,55),(0x38fe84917533d64d0140660c,29,59),(0x144df4cb118bd3f0eddc160be,31,51),(0x14c0a119b8dfc187706bfdfa,32,39),(0x81ef2ec69a1ab39de9d3210,32,40),(0x83ed7aac0f902cc0612cb010,32,46),(0xd4f1e4a64c863935ab4c75b8,33,46),(0x15129068212f2e3ba45990f6,33,55),(0x1e4cdf6dc2d42e2e8840f9c8,33,56),(0x1253a0b1c8eed7ddb1b2d718e,33,59),(0x5f7c8dec9070b5df036380c2,35,38),(0x24cc1cafd9e2414a9069ced2,35,40),(0x43fe88706a1b76c363676a98,35,42),(0x13c29a7ad81cc0b70b86a764,36,38),(0x14e74903b316e924aacc86,38,40),(0x20ce13901fa2285c1b6a0dd5,38,46),(0x3122bc33457d7c6e1c3b819,38,50),(0x1ea39aff8327b2914424dc5b,38,51),(0xa228a7cc3581587c6fa673b,38,55),(0x626d8dc40961e14e088702d4,38,59),(0x1b1f0cedb9b3d22685c2069,39,39),(0x64b1b07db943c12c1aac7c6,39,46),(0xbacd596c8fede5028c5ec28,39,48),(0x1bcdb3ceaf81cd00404f1aaf,39,49),(0x2a94ebb01624cd57b123414d,39,57),(0x39d9ed123ca0071878105ad1,39,58),(0xa1eb3f31e6a704dcd30f6d,40,40),(0x2bdeeeef82e7fd93ab16324,40,43),(0x1004438fbba7c44389d4d3b2,40,45),(0x223673aaa23742ce8682e87,40,47),(0x2b7e5d068a6e09a59c8ec69,40,49),(0x9cecca9269960c28921bdb6,40,51),(0x189765b82b14ff6dc78bbc25,40,53),(0xe493cd7cc2416e558d35fcb,41,46),(0x184a1dc9bc9948bb815e667,41,47),(0x11f39decb32e475c12072e44,41,59),(0x13abd60fbb52bad062f3bab14,44,44),(0x81cf0cf3f5d5c4487ba9a06f,49,49),(0xe83565ad0d520abded8397d5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16040

namespace W113Vega13.C00.N16041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,25205,0x1001010101112,[.raw 2 0x1f77757 27 0x53805341e31232e0127061a021902160a1202110a033c17012f02]⟩,⟨2,0x1d32e,0x1000100121100,[.raw 2 0x1fdf75f 35 0x134027d3a01fa3901963864370293357d2e4b2d192c032807261e1e321d280d05a31b]⟩,⟨2,65073,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,42795,0x1000110121100,[.raw 2 0x1fd775f 21 0xa3a0a37053514340533021e061802171e11013902]⟩,⟨2,25266,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,42280,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x216f6,0x110201010001,[.raw 2 0x35fddfd 31 0x12f0223380a3646341431462e052b05273224121d0a18081704141e03731b]⟩,⟨2,53833,0x1020110100100,[.raw 2 0x1fd77df 12 0x13a01330132060139020304]⟩,⟨2,60188,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0134012b06013902]⟩,⟨2,21859,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b040132012f012e020308]⟩,⟨2,67300,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,7419,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,43385,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x197fa,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x2d056,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16041.length) := [(4662,0,0),(10733,0,1),(10637,0,2),(10762,0,3),(9319,0,4),(10806,0,5),(10044,0,6),(10917,0,7),(10708,0,8),(10921,0,9),(10671,0,10),(11092,0,11),(11261,0,12),(5301,1,1),(10649,1,2),(10373,1,3),(10919,1,4),(10158,1,5),(11226,1,6),(10135,1,7),(10294,1,8),(10200,1,9),(10295,1,10),(9868,1,11),(9980,1,12),(0x1f47b,1,14),(0x8493b,1,18),(0x527e2,1,31),(27548,1,39),(0x278f0,1,43),(0x5e3fa,1,47),(5317,2,2),(10345,2,3),(10956,2,4),(10095,2,5),(11238,2,6),(10102,2,7),(10299,2,8),(10292,2,9),(10244,2,10),(9920,2,11),(10044,2,12),(5185,3,3),(10776,3,4),(10339,3,5),(10378,3,6),(10325,3,7),(10383,3,8),(10367,3,9),(10333,3,10),(10363,3,11),(10314,3,12),(0x1966f,3,15),(32410,3,38),(61054,3,40),(46543,3,41),(0x2b1fa,3,47),(0x165084,3,53),(0x21318,3,54),(0xaaa9b,3,56),(4637,4,4),(10659,4,5),(11371,4,6),(10740,4,7),(10741,4,8),(10632,4,9),(10826,4,10),(10411,4,11),(10464,4,12),(5260,5,5),(9778,5,6),(10493,5,7),(10436,5,8),(10457,5,9),(10459,5,10),(10740,5,11),(10549,5,12),(5394,6,6),(9902,6,7),(10072,6,8),(10617,6,9),(9396,6,10),(10068,6,11),(11017,6,12),(5225,7,7),(10423,7,8),(10402,7,9),(10456,7,10),(10624,7,11),(10446,7,12),(5187,8,8),(10427,8,9),(10331,8,10),(10552,8,11),(10571,8,12),(5104,9,9),(10606,9,10),(10231,9,11),(9982,9,12),(5082,10,10),(10872,10,11),(10984,10,12),(5287,11,11),(10045,11,12),(0xbc8f5,11,51),(4702,12,12),(56415,14,56),(0x9ec1d,16,46),(31980,17,35),(49002,17,55),(0x23942,17,56),(42483,18,30),(75608,18,34),(0x1024bd,18,35),(40467,18,53),(0x8be7c,24,35),(0x84895,24,52),(0x256ca,24,55),(11448,29,31),(0x1dae6,31,34),(0x1fabc,31,35),(24544,32,39),(0x7393c,34,47),(0x610fe,35,44),(0x4f7b8,35,46),(0x319453,35,51),(0x51206,35,52),(0x1377a4,35,55),(0x35687,36,46),(0x1f0f3a,36,47),(0x124e51,36,57),(5176,38,49),(3084,39,39),(64585,39,46),(36445,39,51),(90395,39,52),(1660,39,53),(24947,39,56),(11805,39,57),(34042,39,58),(1121,43,52),(0xb33b7,43,53),(0xab206,43,55),(0x702a8,45,56),(0x591f1,46,47),(0xecd79,46,50),(0x782e0,46,52),(0x140d08,46,53),(46427,46,55),(0x9cf90,46,58),(0xda1b7,49,51),(0x2e8d9,49,52),(46697,49,56),(0xccaf9,49,58),(0x407b7,50,53),(0x68b18,50,54),(53902,50,55),(0x1dd84,51,51),(0x7b387,51,58),(0xab72e,52,52),(96853,52,54),(0xf0541,52,55),(0x4ed2c,54,55),(76219,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1247,![14,-24,-25,0,-14,18,-40,15,7,1,18,23,3]),(5528,![0,2,0,0,0,-2,-1,-2,4,2,0,0,-2]),(476,![18,-14,-10,0,-14,8,32,4,7,-16,27,-16,-40])]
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
theorem conclusion : AffineWireTree.Solves t16041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16041

namespace W113Vega13.C00.N16042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3adaf98de8e19e1d655630,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x75916c66e7055e982c8450,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x21a60651ac91a618b07b3a,0x1001010101112,[.raw 2 0x1f77757 27 0x53805341e31232e0127061a021902160a1202110a033c17012f02]⟩,⟨2,0xf4858bcd7ceccc418f26e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x87f57d361084225174eda,0x1000200111100,[.raw 2 0x1fff55f 31 0x1340214390f3805370a350533192f1e2e052b01280227061f121d021b3c1b]⟩,⟨2,0x7d33240698cc62963998cc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x33af38ef6227f89d86e22,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x16483c4ea135a2abe3cf48,0x1001210100110,[.raw 2 0x1f777d7 35 0x4b392838233737346e335f3201a52e142c0827421d2a180613161001ff1b012f020304]⟩,⟨2,0x608bdb4df9633e54bce8e6,0x1001010100112,[.raw 2 0x1f777d7 41 0x1af3901c83801c83401e13301c83204d82e042a012701c823461646130a126e0e07cf1b012f020304]⟩,⟨2,0x32a3cecd651e1942e7d64,0x111211000011,[.raw 2 0x3575ff5 31 0x14390f3805370a350533192f1e2e052b01280227061f121d021b3c1b013402]⟩,⟨2,0x36afb7759720a48d4d1c08,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2da096702882c2a8fbe22c,0x110201010001,[.raw 2 0x35fddfd 25 0x12f022d39053805360a340a2e0227121d0e1a02140a033715]⟩,⟨2,0x9ecc7a0b60589c38a0dec,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0x254f3defd56d7209a82612,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x30290fb33fdd72f3129720,0x1010010000112,[.raw 2 0x1df7fd7 14 0x133020132012f012e020b04030a]⟩,⟨2,0x4b1dcec5b72e58716c3d4,0x1010010001112,[.raw 2 0x1df7f57 14 0x131020132012f012e020b02030a]⟩,⟨2,0x1343c5ae3011311b39d868,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0xf24dcdde9c45f1b3c2c9e,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020131020904]⟩,⟨2,0xfa39c3019b44c0f9cf97a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x1a7bceda7ee0b3e40e83fa,0x1101010021011,[.raw 2 0x1777f75 19 0x13802053905350a330a32052e0820021d0f0f]⟩,⟨2,0x4dc5cb660b546382818046,0x110201010011,[.raw 2 0x35fddf5 23 0x53705340531052f0a240a23021e081d14110139020904]⟩,⟨2,0x518ec55ca419247d207478,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13902052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x34be485a6f28d52675610,0x111021010011,[.raw 2 0x357ddf5 8 0x135020b04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16042.length) := [(0x5b0dd48be73c5ee057b738,1,17),(0x342ab2fd2f8bd6f5a3dbe4,3,38),(0x3bf2f89de398e89267b6a2,3,40),(0x3ec7f1ea27f7f7bade4612,3,41),(0x10e4ac12330879da100b9c,9,39),(0x1f5bdaf783e8b5bed6cc164,14,35),(0xb61984c993fd28d572864,14,39),(0x286be78952b7e7da33cd1e,14,51),(0x116a82410d91ba82275ad74,14,55),(0x83c3c6dbb849e1cd020cf6,15,57),(0x2bf002e13e24093e39f7c,16,31),(0x1297ae7dd65685db189278,16,32),(0x194ec759fc542004e23724,17,25),(0xf50e9766530ae93c0ba52,17,39),(0xa7c8b76b31ceb2b3dca7cc,17,52),(0x4544fcbe63114410620bf2,17,55),(0x5710f023e7667ad14b2c2c,17,57),(0x11d2f7b09bede72d33ef98,18,53),(0x242c1b1a8d831437776a00,19,52),(0x1de7261e4c6807b327cb7b6,20,46),(0xc828e4a34e5f18824cb82,21,46),(0x36ff7fdf90060c82eedff8,21,51),(0xdd86d216e5359868c062b4,22,49),(0x70b083305474911c9e09bc,23,35),(0x59e7da998233acf95d1d4,24,39),(0x244e13f186dba3a278cff6,24,46),(0x8323da69f7b08e0a063a98,24,50),(0x38f82e09ead39c514ad73c,25,52),(0x20db8983941801b51b245e0,26,35),(0x15a33568ad9ef46394e1db8,26,55),(0x841091edbb1024167be3f4,26,56),(0x50b829cee9ee04b6c1a8c4,26,57),(0x1e715a58cec1ecea5f7760,27,29),(0x5b4ef1107d85d8dcaa0820,28,29),(0x3eb409785b3894cd5e337c,29,29),(0x4d0e5a69fd627fe5b1ebc8,29,32),(0x3138cf4730acc3e62c24e,29,38),(0xd1f5dfca5beb1446f7a1c,30,33),(0x5f3bdc86356f3ba7725abc,30,49),(0x14102a8bb5a3af0a63a3ac,31,32),(0x46c7ec3800fff0da8f130e,31,49),(0x4f722abe52fa8ae795483a,31,51),(0x8f1fe689727387efd5e00,32,39),(0x241a393d4b050504678744,32,46),(0x1812d5b720cf86dbe33708,32,56),(0x58730d45febce56adf5884,32,57),(0x77290d2e70acc329b8336,33,39),(0x781f37f0218fdb020e47e8,33,46),(0x22623a7ef48c7a8441e1e2,33,57),(0x55a9ac3941d33f288a99d4,35,38),(0x33cad299eb74b119a7a040,35,40),(0x5705668aaff311cbef2194,35,42),(0x12586a1d7239caa55fb39d,38,46),(0x47235157fa9d7ad6fd910,38,56),(0x53c3614badb0b220e9adeb,38,57),(0xc25923e87cb1730993de,39,39),(0xd73ac7f0fc489aa2f2d08,39,48),(0x177454cfc489c81c21213f,39,53),(0x1129d5b6d538d0f0461b30,39,56),(0xef9b4ddb0aede6e80680c,40,47),(0x66fc367f27b5a1ae4ba5,40,49),(0x1665dc945d6b1c300fae68,40,53),(0x99c25d699445a45446bae,40,56),(0xfa91d0e0bbbeed9c67f96,41,46),(0x1161cace6ce398fa31957b,42,46),(0xc69d7ac625c19bf52076a,42,51),(0x11f40751475f1a79f9b8,42,57),(0xe486820d8646a441ab2fef,49,49)]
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
theorem conclusion : AffineWireTree.Solves t16042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16042

namespace W113Vega13.C00.N16048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x19bdafb57c3bbeb3681db3a6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x4bab6ff9df457836491271e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020139020704]⟩,⟨2,0xaaa0a5ddb85ef206a5f7268,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x30d8a83d8c74729d1b72d27c,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x13d020138020b0207020308]⟩,⟨2,0x15ea7dc0d1aa6eed6f101202,0x1100100121100,[.raw 2 0x17df75f 8 0x134020b04013502]⟩,⟨2,0xee7adc95caac28c5457d9f2,0x1001010100112,[.raw 2 0x1f777d7 25 0x53d0f3a28332d2e0127041a04130c1202104613012f020304]⟩,⟨2,0x13860e65b1d8eeac280ab94,0x1001010121110,[.raw 2 0x1f77757 10 0x13a0203020106012f02]⟩,⟨2,0x4dda77ea748afc7180658ce,0x1000110120100,[.raw 2 0x1fd77df 10 0x13a0224040139020304]⟩,⟨2,0x4c6be00cfa4aa1f1b53a114,0x1000110121100,[.raw 2 0x1fd775f 17 0x537053114240a2302200818140d013902]⟩,⟨2,0x1c5c3b68f43d1da4b5d29b8,0x1001010111200,[.raw 2 0x1f7757f 20 0x13a020304013d013c0138012f012e020b02030e]⟩,⟨2,0x9b118d46d81ecd94d36b032,0x1001010110200,[.raw 2 0x1f775ff 18 0x13a02013d013c0138012f012e020b04030e]⟩,⟨2,0x25ef01426b8ed6146a86766,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x9fbb23d9cc023fbff9f5ed6,0x110101011002,[.raw 2 0x35ddd7f 25 0x12f020304053d0f3a28332d2e0127041a04130c1202104613]⟩,⟨2,0x10cb9965b549919d15ad6d08,0x110201010001,[.raw 2 0x35fddfd 30 0x12f023c3d0f3c4b2e03274624021f081d20180814081212106e03018719]⟩,⟨2,0x1042a8974f28397638e3fd4,0x110112100100,[.raw 2 0x35d77df 12 0x138020b020706013d020304]⟩,⟨2,0xc6b300a4123b5878e011ee,0x110101000211,[.raw 2 0x35ddff5 20 0x13d013c0138012f012e020b02030e013a020304]⟩,⟨2,0x3573fa4bd638edfa094b132,0x110101001211,[.raw 2 0x35ddf75 18 0x13d013c0138012f012e020b04030e013a02]⟩,⟨2,0xccecbcfed140c1b3de55e2,0x111001020011,[.raw 2 0x357dff5 17 0x139020537053114240a2302200818140d]⟩,⟨2,0xf781b9a1475f7d27135973a,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x2aceac0c23348754accd294,0x1010010000112,[.raw 2 0x1df7fd7 14 0x133020132012f012e020b04030a]⟩,⟨2,0xd602cf366a4f968f14b7368,0x1010010001112,[.raw 2 0x1df7f57 14 0x131020132012f012e020b02030a]⟩,⟨2,0x1027cfed9962ff4f8b64de3c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0xc0f50baefcc27bd89353bc0,0x1101210001,[.raw 2 0x3f5ddfd 14 0x132012f012e020308013c022304]⟩,⟨2,0x34ab5f8093a511715ce709a,0x1001012010011,[.raw 2 0x1f77df5 10 0x136020138020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16048.length) := [(0x4180e50ef944e2917eb4f78,3,38),(0x128120ae250e0c929495d134,3,40),(0x2fd4bc81a1986e44c835122,3,42),(0x2325e6ac18ce9022ebbc488,13,49),(0x1a5271196348ca718542ce80,14,49),(0xf6ce9fe233791df1daf94c8,14,55),(0x26895e04909734ee356ef18,14,61),(0xf4f70b16f5f5854a830d28,15,55),(0xfae0fb60dba3d381851e7fc,16,31),(0x40db49654cef579a0b2f2a0c,17,55),(0x36cf0e156ddb08014b1245a,18,55),(0x3c4c3d5484803193ac5376a,18,61),(0x4083d8debd007202a5e3dfa2,19,61),(0x3cb7d46533f928a4ff4487a2,20,46),(0xc432420d903d0f1b1332888,20,55),(0x5587e8151670690661d16c8,20,59),(0x1912795ecd58d5f5f17a78e4,21,46),(0x22824b2df9f3e21864a5734,22,25),(0x3a29fa79e239f974baa3cb0,22,35),(0x9e5ba0962ce2114f7fd5456,22,46),(0x4a14efe236e4d705c0760c34,22,49),(0x59105822b73b7546671f410,22,55),(0x17a397589eb6abaf7d547f9e,22,61),(0xecdf521776145e0ee473750,24,24),(0x961ccc44d0104c3ff1c24f8,24,25),(0x809f442607e889668f8544a,24,39),(0x11d1c36e271f67ad71d598,24,40),(0x7d605da7da8e1c81eac5fb00,24,52),(0xff95bd35d68a241057c628,25,40),(0x1526341bf8c4b5f3db1e0730,26,35),(0x1631314b8a8f206e919d7c06,27,56),(0x1011113b904135741ba91dd0,29,30),(0x17b7cbaff6ca09e64e5746b8,29,31),(0x3e6101e03e4fda6f549832,29,39),(0x51a4378d5ac4968542d926e,29,40),(0xf4f70b16f5f5854a830d28,29,55),(0xe7dacb69ee1b04ba5041abc,29,56),(0x8dc2e4e2e8d5a3e3abcde92,29,59),(0x1f6f7494ecedbcee64db6cbc,30,31),(0x18c018afd966ebc5af95b36,30,40),(0x3a9de41be9fe93e461aad6ac,30,46),(0x1339343f62ca2e4edc2e8696,30,56),(0x1310638ae3669a360bf8c17c,31,56),(0x3b934583eb3464fac97c246,32,39),(0x1cd84b8e11a34525598e700,32,40),(0xfb3a6eb980469135fd1a54c,32,46),(0xaec5d8cfdaecb5818dd030,33,39),(0x5ca2564b7de3c6b3ba2f8c8,34,38),(0x9ca703ae00004694c55a50,34,40),(0x7ada19952bf759da2c0e0c4,34,42),(0xc5dd46b8a59e4a0ae9ce99e,35,42),(0xd4afc107f463fd3681f732c,38,46),(0x9cb976f316da555ec2a61d,38,52),(0x831de755c35a40e83c4f69,39,39),(0x2ba03353acb666a58e3b15a,39,49),(0xff7bb25007f99b92b0c43de,39,57),(0x20559d82b34b39b4096f2d5,39,60),(0x51bd35b44db7e4804becdde,39,61),(0x26ace086aa993a431ab3ad,40,40),(0x4d820248203e57180ace3a,40,47),(0xf09a5b197d85160d60b5ebf,40,53),(0x300d4bc0104069be72bec10,40,55),(0x8dd350d8da71f9d9614ec2b,41,46),(0x671198839c7ae9769ceeea,41,47),(0x5857afe1e23eb61c466dd28,42,61),(0xa3f2178ba8ae50aac25039e6,48,55),(0x29300113c2f05e839bb93fdb,56,56),(0x6d8f700cf287923d97602b05,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16048

namespace W113Vega13.C00.N16049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19086,0x1000110120100,[.raw 2 0x1fd77df 10 0x13a0224040139020304]⟩,⟨2,45336,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020139020704]⟩,⟨2,78393,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,21094,0x111011020011,[.raw 2 0x3575ff5 8 0x139020704013402]⟩,⟨2,26885,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,16791,0x1020110100100,[.raw 2 0x1fd77df 12 0x13d01330132060139020304]⟩,⟨2,0x1c567,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0132013106013902]⟩,⟨2,63323,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b040132012f012e020308]⟩,⟨2,2871,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x1d97a,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013c0132012e020308]⟩,⟨2,11143,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f020304013c0132012e06]⟩,⟨2,62289,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,91416,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,74748,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x26a22,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013d02]⟩,⟨2,4354,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,1808,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,1492,0x1001010211011,[.raw 2 0x1f77d75 12 0x13602220203060138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16049.length) := [(8472,0,0),(16773,0,1),(16531,0,2),(16539,0,3),(16600,0,4),(16527,0,5),(16378,0,6),(16359,0,7),(17007,0,8),(16215,0,9),(16551,0,10),(17096,0,11),(16027,0,12),(8627,1,1),(16762,1,2),(16624,1,3),(16157,1,4),(16492,1,5),(16427,1,6),(16298,1,7),(17198,1,8),(16268,1,9),(16608,1,10),(17317,1,11),(15872,1,12),(0xa29b0,1,18),(33476,1,43),(8361,2,2),(16578,2,3),(16481,2,4),(16513,2,5),(16591,2,6),(16456,2,7),(16603,2,8),(16574,2,9),(16530,2,10),(16613,2,11),(16498,2,12),(8288,3,3),(16505,3,4),(16578,3,5),(16615,3,6),(16585,3,7),(16581,3,8),(16594,3,9),(16584,3,10),(16570,3,11),(16591,3,12),(0x3ccdd,3,20),(10947,3,23),(0x366a2,3,27),(0x2ac59,3,36),(0xf3f24,3,37),(78376,3,38),(36777,3,40),(0x21743,3,48),(8565,4,4),(16499,4,5),(16600,4,6),(16549,4,7),(16195,4,8),(16655,4,9),(16457,4,10),(16144,4,11),(16871,4,12),(8317,5,5),(16565,5,6),(16672,5,7),(16513,5,8),(16596,5,9),(16616,5,10),(16504,5,11),(16656,5,12),(8328,6,6),(16659,6,7),(16315,6,8),(16763,6,9),(16587,6,10),(16292,6,11),(16883,6,12),(8419,7,7),(16290,7,8),(16764,7,9),(16640,7,10),(16219,7,11),(16932,7,12),(8676,8,8),(16104,8,9),(16640,8,10),(17490,8,11),(15706,8,12),(8465,9,9),(16548,9,10),(16009,9,11),(17136,9,12),(8309,10,10),(16631,10,11),(16538,10,12),(8808,11,11),(15547,11,12),(8779,12,12),(0x189c7,13,46),(0x5ef76,15,46),(0x19835,16,46),(0x3d65a,17,55),(1596,18,30),(0x73cf6,18,34),(0x8691b,18,35),(48937,18,55),(0x21751,18,59),(53993,23,35),(0x30f51,24,35),(0x54264,24,52),(6641,29,29),(0x2c582,29,47),(0x6436c,29,59),(0x8992f,31,35),(10805,32,39),(0x41cca,34,46),(0x46f3a,34,56),(0x75b2c,35,36),(10646,35,40),(0x40746,35,46),(0x17fa7b,35,51),(0xd42ce,35,55),(85313,36,56),(0x123ff9,36,57),(1873,39,39),(12767,39,44),(93507,39,46),(54465,39,52),(32179,39,57),(31833,39,58),(14601,39,59),(37023,39,60),(1054,40,46),(0x5225b,43,57),(0xf776c,43,59),(0x7d8db,46,50),(0xb9a68,46,51),(0x10cdbf,46,53),(0x53c82,46,56),(0x38b1e,46,58),(0xb37bb,49,49),(0x11247e,49,55),(0xb5fca,50,54),(0x636a8,50,55),(0x4c030,50,59),(0x2caf4,51,55),(0x1cec5d,51,61),(0x637f6,52,52),(0xaf72b,52,55),(0x8cc81,52,56),(0xb381c,52,58),(0x7fd74,52,59),(0x3156f,54,55),(0x1d79e,55,57),(0x9337a,55,58),(0x786f1,55,59),(0x26beb,56,60),(0x83563,56,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(539,![18,-35,-39,0,-17,31,-18,40,7,-16,17,9,0]),(1093,![19,28,3,0,-15,-3,-11,-14,34,-21,2,40,-38]),(71412,![0,0,2,0,-1,-1,-4,0,-3,-1,2,3,3])]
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
theorem conclusion : AffineWireTree.Solves t16049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16049

namespace W113Vega13.C00.N16050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,43183,0x111011020011,[.raw 2 0x3575ff5 8 0x139020704013402]⟩,⟨2,0x2299a,0x1000110121100,[.raw 2 0x1fd775f 21 0x53c0537053405310a24021e0618020f1411013902]⟩,⟨2,52965,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,57529,0x1001010121110,[.raw 2 0x1f77757 10 0x13a0203020106012f02]⟩,⟨2,0x30dc1,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104012f020304]⟩,⟨2,40526,0x120101011001,[.raw 2 0x37ddd7d 25 0x12f020304053c0a3a0a39053505340f330127142202141913]⟩,⟨2,64857,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02053c0a3a0a39053505340f3101271422021414031915]⟩,⟨2,0x1c615,0x1110010000112,[.raw 2 0x15f7fd7 23 0x133020b040f3c0a24021f021d02180214021214030f11]⟩,⟨2,22437,0x1110010001112,[.raw 2 0x15f7f57 23 0x131020b040a3c0538052e0a24041d0218021702121411]⟩,⟨2,19650,0x111001020011,[.raw 2 0x357dff5 21 0x13902053c0537053405310a24021e0618020f1411]⟩,⟨2,58766,0x111001021011,[.raw 2 0x357df75 10 0x139020304013a022404]⟩,⟨2,28643,0x1010010000112,[.raw 2 0x1df7fd7 23 0x133020f3c0a22041f021e041d04180612140b14031913]⟩,⟨2,79927,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,20249,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,41954,0x1001012010011,[.raw 2 0x1f77df5 10 0x136020138020b020306]⟩,⟨2,4374,0x1001010210011,[.raw 2 0x1f77df5 12 0x1360222040138020b020306]⟩,⟨2,6841,0x1010110201110,[.raw 2 0x1dd7f57 34 0x1938193501af3401af310429012832243c1e0a1d14195014281003a919013c020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16050.length) := [(9259,0,0),(18678,0,1),(18620,0,2),(18622,0,3),(18330,0,4),(18526,0,5),(18488,0,6),(18606,0,7),(18684,0,8),(18685,0,9),(18485,0,10),(18591,0,11),(18285,0,12),(9518,1,1),(18774,1,2),(18560,1,3),(18392,1,4),(18487,1,5),(18530,1,6),(18176,1,7),(18575,1,8),(18745,1,9),(18197,1,10),(0x616841,1,11),(18139,1,12),(0x1b0c4,1,39),(0x67425,1,46),(9431,2,2),(18519,2,3),(18614,2,4),(18586,2,5),(18471,2,6),(18340,2,7),(18425,2,8),(18537,2,9),(18081,2,10),(18565,2,11),(18367,2,12),(40060,2,39),(9258,3,3),(18560,3,4),(18497,3,5),(18569,3,6),(18550,3,7),(18515,3,8),(18517,3,9),(18542,3,10),(18538,3,11),(18513,3,12),(0x367cf,3,25),(78725,3,40),(9273,4,4),(18600,4,5),(18464,4,6),(18526,4,7),(18528,4,8),(18487,4,9),(18567,4,10),(18431,4,11),(18795,4,12),(9282,5,5),(18480,5,6),(18722,5,7),(18473,5,8),(18429,5,9),(18482,5,10),(18485,5,11),(18491,5,12),(9280,6,6),(18441,6,7),(18525,6,8),(18527,6,9),(18627,6,10),(18527,6,11),(18605,6,12),(9785,7,7),(18649,7,8),(18429,7,9),(18519,7,10),(18501,7,11),(18003,7,12),(0x2b4934,7,49),(9275,8,8),(18533,8,9),(18632,8,10),(18553,8,11),(18389,8,12),(9314,9,9),(18548,9,10),(18670,9,11),(18312,9,12),(12794,9,39),(9469,10,10),(18470,10,11),(18802,10,12),(9302,11,11),(18374,11,12),(0x4599da,11,16),(0x4746f3,11,60),(9690,12,12),(85544,13,49),(0x7f23f,13,60),(80130,14,34),(0x2c11d,14,55),(9247,14,60),(0x492f3,15,51),(0x59ad9,15,60),(0x48d53,16,43),(0x1bf96,16,49),(0x446e6,16,60),(0x9d3d1,17,55),(13434,18,30),(73039,18,35),(0x1ce72,18,59),(0x2d510,19,60),(18297,21,39),(4490,22,39),(0x339f2,22,51),(0x2597d,24,24),(0x179411,24,34),(48896,24,39),(17679,24,46),(0xacb7a,24,55),(13222,26,39),(23074,26,49),(0x601f8,26,51),(65887,26,60),(19269,27,39),(0x44da2,27,60),(62857,28,51),(0x4e89b,29,46),(0x916f0,29,55),(0x4cd6c,30,51),(0x182cfb,31,34),(1408,33,39),(0x496ac,33,51),(0x2083d4,34,60),(0x3d02d,36,57),(0x2541c3,36,58),(0xaca93,36,59),(4564,38,55),(48524,39,46),(31250,39,53),(59072,39,59),(93034,40,60),(0x123100,43,55),(0x4ddce,45,51),(0xa750e,46,49),(0xbd2f3,46,51),(0x82ef5,46,52),(0x38ea8,46,53),(0x19d808,46,54),(0x137423,46,58),(0x2df50,46,59),(0x103e04,46,60),(0x5ba3c,48,55),(0x10d0b4,49,55),(0x102e36,49,58),(0x761a2,55,57),(0xa4999,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(906,![0,24,17,0,-1,-7,1,-40,-5,5,-12,5,10]),(99771,![1,-2,2,0,-2,1,2,-2,-2,-4,2,3,-2]),(3806,![19,16,-33,0,-12,-20,11,-14,11,17,40,8,-12]),(552,![13,24,13,0,-9,1,-5,18,4,10,-18,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t16050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16050

namespace W113Vega13.C00.N16051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf2e3ba878e4dc9f8f2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,0x18918d43c3641914f9e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x24844ed134747262f0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x1f8e26350e6d61f63c,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104012f020304]⟩,⟨2,0x1fb87e70c335e03674,0x1001210100110,[.raw 2 0x1f777d7 33 0x373b3c373c347d333c3201b92e0a277824321d36180413021001ff19012f020304]⟩,⟨2,0x38b14d181ce49e06c4,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x64b4f21877b53e06c4,0x120101010001,[.raw 2 0x37dddfd 31 0x12f020a3b0a3a0a3905380a3505341431052e01270a230a22021414031e1b]⟩,⟨2,0xa4db5953ca5f26e0c4,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f3b0f360f340531142e01270a24041f021d021804140a032319]⟩,⟨2,0xf3644a28ac90e34bd2,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x36e50fdd1fe6dc99a2,0x1020010001111,[.raw 2 0x1ff7f55 35 0x1310202933b01af3a7d3801963501e12f4b2e04280b2701fa233220141e6e1d03f419]⟩,⟨2,0x1ac8dfa59ba46a430e,0x2010010001111,[.raw 2 0x3df7f55 34 0x13102048d3b7d394b3801c83703c2324b2f4b2e01fa2c022a05280827500e078419]⟩,⟨2,0xbb2f5ff8f8ddb73288,0x1020110101100,[.raw 2 0x1fd775f 12 0x13b01380131020708013902]⟩,⟨2,0x79c4b2753fc2b8bae2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x2c3731f712204ff79a,0x1001010211011,[.raw 2 0x1f77d75 27 0x193b05370f350f310a2e0a241422021a0819320328150138020b04]⟩,⟨2,0x1545eca3face899dbbe,0x1001012010011,[.raw 2 0x1f77df5 10 0x136020138020b020306]⟩,⟨2,0x2dda1bd7846513180e,0x1001012011011,[.raw 2 0x1f77d75 10 0x1360203040138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16051.length) := [(0x26b1f6613a7185a06e8,3,33),(0x1cc976016a96a13b0f6,3,38),(0x3ffac9e57f3fc6516c,3,40),(0xb0f4e0b607c5002ddc,3,41),(0x83670b5cb7650f89c,3,42),(0x1cb2ce5b13dab51968a,13,55),(0x3333f682e02343a41ce,13,59),(0x1350ed2092daecc7a1c,14,35),(0x8cadc20d0c27df4d8,14,39),(0x25c9b29d9bb0cae12fc,14,51),(0x2bea1de89142cbc574,14,55),(0x3ab7c968ef871fb76a,16,46),(0x16a899e0e00cc43cc4,17,39),(0x8e5cf68c0a0fa6c6ba0,18,35),(0x5a249e0e2520f1aa304,20,46),(0x625088b85d2dbac2f4,20,55),(0x316376840e105cfec2c,20,59),(0x5ffd21585ed638bd26,21,46),(0x1ec3b17e468a3222406,21,55),(0x292bf87c3ffe3902cce,22,49),(0xe38f28edb1b98a58dc,24,43),(0x236dd2a357911dc4f7e,24,55),(0x1abc6f295e2798fe08c,24,56),(0xca0126f3b24c8f473a,25,51),(0xa761df4a302d2eab40,25,55),(0x344950954ef48652864,25,59),(0x2bf932ece07bed3974,26,46),(0x79a516ee23f8dd1d6,26,51),(0x17d659fe09e998eb57e,26,55),(0x2a30435a4bb5151ec90,29,31),(0x1df233622c4c8de4a10,29,56),(0x2d85952c137b78d5dc4,29,59),(0x230dceab06bd881bfc,30,31),(0x613041a5e540319964,30,46),(0x228b2c98e89bb78fee,30,47),(0x84e7a8c246f426df8c,30,49),(0x275013ae45ef24bbb38,30,56),(0x29bd3c107968546642c,31,34),(0x4c79ed43de56a334b14,31,35),(0xe4fefa24d63f9bea56,31,49),(0x16150e6ab2cf5cc5918,32,46),(0x311cd2ca95d8f3fb232,32,56),(0x46c4133b7506d92474e,32,59),(0x364446b1936dca233a,34,40),(0x59bf2b22ea5feaf34f8,34,47),(0x1192e4d127ecb0f029c6,35,51),(0xac33ec236e97439180,36,36),(0x52d24f15b876032c18,36,40),(0x4011713cbf77c8bba4,36,43),(0x4058a914c55f20522b,38,46),(0x3f7b922dbd74d63f33,38,49),(0x3a8bad598b1f8888d1,38,59),(0x4b3699c21bf22944d,39,39),(0x3762bc91d121d029b7,39,44),(0x2c447b916c07a2cdd0,39,46),(0x45af2141d75df78ce9,39,49),(0x1b5ad75876e43d7a9c,39,52),(0x1dbf85fbb409d884e,39,56),(0xafeb1ca1131830fbe,40,43),(0x1af45b1fd804371494,40,49),(0x1e987332ef34a90657,40,53),(0x52e03039d1604e1f0a,41,46),(0x776ba888ff630c2e8,42,46),(0x9120cb0c4b4436f30cb,43,53),(0x8223029d3a1a1820b0,48,55),(0x212222a0e4a5da432d1,51,55),(0xa279bc863666791ab65,52,52),(0x7e1a02bb27bc1e0427e,53,56),(0x60390017570a69b39bd,53,59),(0x185351179b5b07feb92,54,55),(0x9e015d537e632cc685a,56,57),(0x57f389f138b38d4eca1,56,58),(0x8af0faf164b4df4fd56,57,59),(0x610b1fce45a08578120,58,59)]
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
theorem conclusion : AffineWireTree.Solves t16051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16051

namespace W113Vega13.C00.N16052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1995dbf40f50d74a977676bb0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x25343fef089a0f5656361eb78,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,0x2ad24f010c00720e8691ba440,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x83b369c3d30e9414f19922f4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x15458c76fc6aecbe944d9cc,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020134020b04]⟩,⟨2,0x120ca878b3a62ca38e758e464,0x1000110121100,[.raw 2 0x1fd775f 21 0x53705340531052f0a240a23021e08181411013902]⟩,⟨2,0x7139e49194a2086b18f8ed44,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,0x7f42e8e615fa733cab0515ac,0x1001010101112,[.raw 2 0x1f77757 29 0xf360f3419310a30282e01270a230a22021a0a12140b32033c19012f02]⟩,⟨2,0x1ba8ddd1dd2a636e457c6412c,0x1001010100112,[.raw 2 0x1f777d7 32 0x233723341e330a323c30642e02271e231422021802131412018c19012f020304]⟩,⟨2,0xae7a91e39b2b2d9776388cb8,0x1100100121100,[.raw 2 0x17df75f 8 0x134020b04013502]⟩,⟨2,0xa39ad7d9e63aa387a7fd67e8,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x34138ad1761a134bac7507f8,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0xfec88f41dba55fee3ae7e6c,0x1001210101110,[.raw 2 0x1f77757 27 0xf3a053705360a3405300a2e01270a22021d021a08181917012f02]⟩,⟨2,0x157b3a110196fe07d8d1c7960,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x9db13ec1304d2f477a9c84e4,0x1010010000112,[.raw 2 0x1df7fd7 14 0x133020132012f012e020b04030a]⟩,⟨2,0x3969a86ae0f508f9714ac8fec,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020f3a053705360a3405300a2e01270a22021d021a08181917]⟩,⟨2,0xcc479ec657558beb73aea554,0x110201001011,[.raw 2 0x35fdf75 28 0x13a024b3319321930192e642c042901263222141d7818140e029317]⟩,⟨2,0x192f06b5ffbc50ff902d093c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020134020904]⟩,⟨2,0xf3b6feba091fdf064fc729c0,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x7184d329a9c141cb5c5af358,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x988f7ab247aa9cbf41892dc8,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x13b8e2636c6b4b681525c9e3c,0x111001020011,[.raw 2 0x357dff5 21 0x13902053705340531052f0a240a23021e08181411]⟩,⟨2,0x36bc3c6055a770e37efebb90,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0xa736f977828178c3656fe8bc,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x16b189054e6e40e90c5bd3c8,0x110102101100,[.raw 2 0x35df75f 10 0x138020b020306013602]⟩,⟨2,0x27b4e573e96cfba2781094c98,0x1001012010011,[.raw 2 0x1f77df5 10 0x136020138020b020306]⟩,⟨2,0x93b9df6dac75b8e3fe0ab164,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16052.length) := [(0x199ec61b2b542a1b124486394,3,40),(0x1b1d8839546ef138e24f8dcac,13,43),(0x433d4a2aeb1a6beb3b8e6c950,13,55),(0x5ae59539012b3ed7349afc5d8,14,35),(0x2e0b2f16dcebc217089081a88,14,51),(0x4cdb151e97d52afacada45360,14,55),(0x21354f14996a68043124ee5c8,16,31),(0x6d07dda0a73f3480670214a8,17,39),(0x3e703133baccefcee547e9ecc,17,52),(0x226a1056bd26094c21d8d2660,17,55),(0x617a38069c653cdce789a0798,18,35),(0x3c0753cdc87328694f1c76654,18,55),(0x37a04cb71979dca5155164b98,18,57),(0x1dc90d44bf7438edc6d12df0c,19,55),(0xc953e3a6e2d124ca3534cacec,20,46),(0x85935d3a988fdcf0a6995b630,22,35),(0x5e30e87c5f358701cc3858500,22,49),(0x65ccde78cd3eee44d106e1758,22,55),(0x14d125fc439dd8efc585e0ef0,22,58),(0x53165557534e226e6887191d0,24,24),(0xe93d2b66fcaf63262a5bad60,24,39),(0x5147cf15242f193c5df8b06a4,24,50),(0x6508758eea54d254e0fb3e260,24,55),(0x247325812069436b942b3de10,25,29),(0x23e3ddbb57fa7b2f45c1f01b4,25,54),(0x1a780c682404dad5b6cc27908,25,57),(0x27167d0c227e0e759165c4a2c,26,55),(0x314224ee9745823284efaa5b4,26,58),(0x2b12e75d336f2483ccaa1d328,27,56),(0x3d1173d7129943d844fce94ba,27,58),(0x17db80767c4a8ce65d1716006,28,58),(0xe273c923294410d631f1da88,29,29),(0xce3376906695372247a2700c4,29,58),(0x3fae7559755d0c27e1b4bfc12,30,58),(0x573caeb9f3465ce543d6f928,31,34),(0x569c27bef5ba904b377a12c48,31,51),(0x4d5d4b954b34715f9f26f040,32,34),(0x609ad38a0ffa59782b419d98,32,39),(0x475e942e4880121ea21f910c8,33,34),(0xd0246d00789146dac26cd7c,33,39),(0x3e33628e28b2ff3fab638ebe4,33,46),(0x3a6999a70f8f983094cc14de,33,58),(0x103ea50a291676f1f54220750,34,38),(0x97ec920b7ed9815f62f371a0,34,40),(0x10c41d75819e96f04348f7e0,35,40),(0x1eb351753cec095dd63b33074,35,42),(0xdd2588f0f7f4270ad3a8640c,38,46),(0x17e941d744176f871ef021a95,38,58),(0xd7b4649ee1c2e31580c4af0,39,39),(0x35c5d5cb04db1624bcf607ac,39,44),(0x5a75a74681af4281a59f346,39,45),(0x6a141e57ce5e71c418ee6ac8,39,46),(0x11e5a869e9d817fa5fbe894e4,39,49),(0xcdbe2d478c75ed9509a50886,39,54),(0x3f1df28c13b9cd62f1756460,39,56),(0x21d3e81818f73bc19ed3b3c8e,39,57),(0x27c965c33170eb6488b627c,40,40),(0x127eea7c02b321d9f376fde4,40,46),(0x440efb97d884802c4d5d97a0,40,47),(0x440d99a2fca5d865ef545a70,40,49),(0x13ec8a370a48f7201d659a1ba,40,53),(0xd39576072050f00eec2b14a0,41,46),(0x3926fbc92b57c09437d8b673,41,58),(0xa533d1856a5c98a2e4dcd4a78,44,52),(0x4e80df545ff4a84f9c93cedf4,46,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16052

namespace W113Vega13.C00.N16053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xcf08b83e54442943b55382,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x46bb7406d76a3fe0e9bae,0x1001210100110,[.raw 2 0x1f777d7 29 0xa390a370a340533053205300f2e01270a22081d04181917012f020304]⟩,⟨2,0x154ff29c1171a92ca9b9dc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xb11e9975d7f0f4f79191a2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x63487b0f2c1f827c69426,0x2100100111100,[.raw 2 0x37df55f 8 0x134020b04012b02]⟩,⟨2,0x35dc60ece35a9b683114be,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,0x18aadddf477ac04227e1ca,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,0x86ac8370fab250e1618328,0x1001010100112,[.raw 2 0x1f777d7 32 0x23371e3423330f323730642e022714231e22021a14120211018c19012f020304]⟩,⟨2,0x93afaf125ab3bccecbfb8,0x1100100121100,[.raw 2 0x17df75f 8 0x134020b04013502]⟩,⟨2,0x61070ea16d6b8235c8ae8,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x992900354885f2eb38d02,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0x504fc0032351ab7fe8dd72,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f390a370a3614340f31192e022714220e1d0818021228032d19]⟩,⟨2,0x3f165a10870455516ba16,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020134020904]⟩,⟨2,0x709e2832ea1d4d468ecf9c,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x42b7cfe7c94a931d54a80,0x110102100100,[.raw 2 0x35df7df 10 0x138020b040136020304]⟩,⟨2,0x4051a6c2fb11342f03b48c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x1a94b219ed3256beb008a6,0x110201010011,[.raw 2 0x35fddf5 23 0x53705340531052f0a240a23021e081d14110139020904]⟩,⟨2,0x1508b29241ab843d403de4,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020131020904]⟩,⟨2,0x44c140fcfc2532d6b8380,0x111021010011,[.raw 2 0x357ddf5 8 0x135020b04013902]⟩,⟨2,0x5f30810f28826e5c549788,0x1001010211011,[.raw 2 0x1f77d75 12 0x13602220203060138020b04]⟩,⟨2,0x1e47456e05131012126c6,0x1001012010011,[.raw 2 0x1f77df5 10 0x136020138020b020306]⟩,⟨2,0x29a3650f1b3c4e49dc0408,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13902052e3c230620021e0e1d021c021a04160413060d2d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16053.length) := [(0x1a7a9c482462e07f6536a4,1,17),(0x2d8eeef6bc8708fd1ee3ee,3,38),(0x4d9ac748d8a9a47b0adf8a,3,40),(0x4eccda605561b640204276,3,41),(0xa75cb37fd1f39183d81a,13,40),(0x3108922ab9562f425c2eef4,14,35),(0xa58bde6a177cf1bc1038a,14,39),(0x357692a3bc80bcca1a634a,14,51),(0xfbd89dddf5897058c5e318,14,55),(0x149645270703d94c9670b60,15,57),(0x21f4e008daca4ee77f8e1c,16,32),(0x22b31b23d855e2132efdd2,16,49),(0x10fe944b4a78ab1fe2b4c8,17,39),(0xa50907b67e866b468b833c,17,52),(0x34711bf036769747c8ee1a,17,55),(0x73c9efa16c5b66951e728c,18,24),(0xb38ee48f6e6a6c4a449c74,18,55),(0x2e84923b2938945773118,19,24),(0x421c7c704d6486e83eb2f2,19,46),(0xda3e296ae64d00942a5876,19,52),(0x40aeabba95d81efc3dad2c,19,55),(0x29e5a394b19eb280d95a092,20,46),(0x60e66acbd33ef0f3994cc8,21,46),(0xbf271eba36bdb8169c2eda,22,49),(0xc98c1859a734f6146740d6,22,55),(0x149950ca012151111c5f0,24,25),(0x8f15a8f4a8c506c92346c,24,39),(0x70954c4112aac9095b270,24,46),(0x2c706cad4cd6c9dbc0e944,24,50),(0x633ce45f51689ff68f5500,24,56),(0x639205ba8ee9274ee12762,24,57),(0xb4dc8d364aceb9ac83b4c,25,54),(0xdb817e41ea98c1595d0a0,26,26),(0x12cde546e81cb0bf9524998,26,35),(0x2063dc60a4fc4312a6fb0,26,46),(0xe27da1c144177af4eff824,26,55),(0x24b77cabf0a08a064beb98,27,29),(0x92c590163c09f8b41ecfc0,28,29),(0x607d16cdaa6d90d321eca4,29,29),(0x63284be131d06c5436f6fc,29,32),(0xbd9af340360be24d25294,29,38),(0x15d9bb10f1c2be2e7626c,29,39),(0x6ee81cf116cd253d16a48,30,32),(0xe4132c043f352edaf2904,30,49),(0x6e50a7e6f3339f1770550,31,32),(0x7b29584333c88e7c41f090,31,49),(0x7fb883883728d8e9508230,31,51),(0x11fad64e6bd7c7c30cc736,33,39),(0x5dbc1835ca294e0cb79c6e,33,46),(0xdbe0d01d11d086088d782,34,38),(0x6abefe129e7a5e0fcea3d6,35,38),(0x4ac4ff27397823265cee6a,35,40),(0x55d18b0a52e9210a3a0a74,35,42),(0x181b3652834a67f2cb2f4,38,39),(0xc102da12fdf3bb7354b1f,38,46),(0x5024488c2b4c5377682ef6,38,57),(0xeb1f16e292da98220ae6,39,39),(0x6ed18fe7271620e5716f6,39,48),(0x51ab8c66bb5a1ae56ddc,39,49),(0x118d9091ca7b43a0636db2,39,53),(0x796684c8178de301434ed,39,54),(0x3032dc4e1cdd712b8e4d0,39,56),(0x1367b265a80ccee3a8ac1a,40,47),(0x2301fad6b83b774dddc48b,40,49),(0x175ddea1837dc94bd6c0ee,40,53),(0x20594d9d1123ae689ce84d,41,46),(0x2e688f890f4a4b34f44ab,42,46),(0xdbe1c8e18e285dfe0887e,42,51),(0xec2ee43c650b43ad26e952,49,49),(0x314e2a135ec850ee3da79d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16053

namespace W113Vega13.C00.N16058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x43928,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,12905,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,0x22471,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1360201390222020306]⟩,⟨2,0x1e6a0,0x1001001021011,[.raw 2 0x1f7df75 10 0x13b0201390222020706]⟩,⟨2,69820,0x110110120100,[.raw 2 0x35d77df 10 0x1390222020706013b02]⟩,⟨2,38449,0x1001210101110,[.raw 2 0x1f77757 25 0xf3b0a380531142e012714240a180414021206102d15012f02]⟩,⟨2,0x1d23d,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,6060,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x23bc5,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b040132012f012e020308]⟩,⟨2,58143,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13302053b14380537142e0a2c0126062006110a0b32032d15]⟩,⟨2,4717,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,2423,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16058.length) := [(9814,0,0),(19127,0,1),(19265,0,2),(19445,0,3),(19612,0,4),(19382,0,5),(19320,0,6),(19499,0,7),(19367,0,8),(19278,0,9),(19537,0,10),(19094,0,11),(19222,0,12),(10168,1,1),(19240,1,2),(18796,1,3),(19305,1,4),(19286,1,5),(19588,1,6),(19172,1,7),(19478,1,8),(19809,1,9),(18874,1,10),(19987,1,11),(20085,1,12),(98488,1,18),(88771,1,39),(37309,1,40),(0x26aca5,1,46),(0x132335,1,51),(10090,2,2),(19896,2,3),(18819,2,4),(19435,2,5),(19443,2,6),(19172,2,7),(19176,2,8),(19043,2,9),(19792,2,10),(19783,2,11),(18801,2,12),(9993,3,3),(19147,3,4),(19427,3,5),(19287,3,6),(19498,3,7),(19256,3,8),(19003,3,9),(19876,3,10),(19245,3,11),(18745,3,12),(0x165910,3,36),(0x35369,3,39),(0x1b7dd6,3,51),(9933,4,4),(19324,4,5),(19324,4,6),(19571,4,7),(19483,4,8),(19528,4,9),(19211,4,10),(18968,4,11),(19688,4,12),(9709,5,5),(19392,5,6),(19413,5,7),(19373,5,8),(19343,5,9),(19490,5,10),(19378,5,11),(19271,5,12),(9730,6,6),(19247,6,7),(19381,6,8),(19477,6,9),(19308,6,10),(19642,6,11),(19463,6,12),(9852,7,7),(19456,7,8),(19385,7,9),(19460,7,10),(18891,7,11),(19431,7,12),(0x72704,7,51),(0x178a02,7,55),(9721,8,8),(19559,8,9),(19224,8,10),(19347,8,11),(19611,8,12),(9853,9,9),(19039,9,10),(19542,9,11),(19858,9,12),(9919,10,10),(19225,10,11),(18737,10,12),(10170,11,11),(19384,11,12),(0x17da66,11,35),(0x265f2e,11,36),(0x1e58bb,11,49),(0x93f06,11,55),(0x8c5af,11,58),(10169,12,12),(0x71809,14,34),(0x1b922,16,18),(0x70f44,16,46),(0x25543,16,55),(0x3617a,16,59),(0x73d6f,18,34),(0x1ce8d,20,46),(0x882ab,24,34),(0x40f3c,24,36),(0x33b5a,24,51),(0x1a806,27,46),(8065,29,39),(78253,29,43),(0xba22c,29,47),(8136,30,40),(0x3c0e3,30,47),(0x70d14,30,51),(0x1a93a,31,34),(0x211ec,31,35),(0x84731,31,46),(88237,34,40),(0x99765,34,45),(0x59fed,34,47),(0x1216a1,34,58),(0xc74bd,35,47),(0x8d32b,35,56),(0x3bd83,35,57),(0x38657,36,52),(0x3100d,36,55),(0x9717b,36,56),(0x2da2f9,36,57),(0x7363c,36,59),(18219,39,46),(1673,39,55),(0x1929e,39,57),(26260,39,58),(13925,40,53),(26501,40,57),(13449,40,58),(38953,41,46),(0x92792,44,55),(0x75445,44,59),(0x76689,45,47),(15161,45,51),(0x26c856,46,50),(0xc632f,46,51),(0x26641,46,54),(79090,46,56),(0x4cd2d,46,57),(0x3213a,46,58),(0x57877,47,47),(0x4cca6,47,58),(0xf4845,49,51),(0x3635b,51,52),(0x84d86,51,54),(0x1efc7,51,58),(0x5b421,52,52),(0x34213,54,59),(0xb3f8e,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1722,![1,-11,-25,13,4,-5,-6,40,16,12,6,-19,-4]),(764,![7,-32,29,31,-13,4,-5,1,-9,-23,27,-6,-40]),(4755,![6,27,-40,-13,-1,-4,28,11,-5,17,3,1,3]),(1248,![14,-23,-20,2,22,2,-10,17,1,-5,3,-40,4]),(565,![8,-22,-7,-11,-2,13,8,-8,-1,4,23,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t16058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16058

namespace W113Vega13.C00.N16059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1d36d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x21798,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,21549,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x321c1,0x110110201100,[.raw 2 0x35d7f5f 14 0x13b020304013801320131022308]⟩,⟨2,8746,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,30315,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,23787,0x110110200100,[.raw 2 0x35d7fdf 14 0x13b02013801320131022302030a]⟩,⟨2,51590,0x110101011002,[.raw 2 0x35ddd7f 31 0x12f0203040f3614341e3305320a30322e01270a230a220a12020d1e0b4119]⟩,⟨2,4133,0x1001010100112,[.raw 2 0x1f777d7 31 0xf3614341e3305320a30322e01270a230a220a12020d1e0b4119012f020304]⟩,⟨2,11941,0x1001010101112,[.raw 2 0x1f77757 29 0xf360f3419310a30282e01270a230a22021a0a12140b32033c19012f02]⟩,⟨2,0x1af55,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13302053919380537142e0a2c01260a230420081146033215]⟩,⟨2,13213,0x1010010000112,[.raw 2 0x1df7fd7 25 0x1330219380537052f142e142c01280a23041c08125a033c15]⟩,⟨2,3203,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x26b49,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13602013b020304]⟩,⟨2,31529,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,19187,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,49825,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16059.length) := [(703,0,0),(1334,0,1),(1220,0,2),(1498,0,3),(1559,0,4),(1491,0,5),(1728,0,6),(1561,0,7),(1253,0,8),(2078,0,9),(1608,0,10),(1533,0,11),(1501,0,12),(761,1,1),(1730,1,2),(1521,1,3),(1413,1,4),(1479,1,5),(1788,1,6),(1197,1,7),(1324,1,8),(1782,1,9),(1273,1,10),(1539,1,11),(1735,1,12),(0xe3241,1,18),(25517,1,24),(0x48fbb,1,31),(35271,1,39),(0x3e29b,1,43),(0x15c960,1,46),(998,2,2),(1500,2,3),(1194,2,4),(1491,2,5),(2008,2,6),(937,2,7),(1239,2,8),(1860,2,9),(1080,2,10),(1675,2,11),(1963,2,12),(743,3,3),(1460,3,4),(1501,3,5),(1524,3,6),(1521,3,7),(1485,3,8),(1510,3,9),(1536,3,10),(1519,3,11),(1525,3,12),(0x180154,3,20),(0x8ce66,3,21),(0x6489e,3,23),(0xfc032,3,27),(34125,3,48),(0x85084,3,53),(0x533fb,3,57),(768,4,4),(1441,4,5),(1112,4,6),(1931,4,7),(1659,4,8),(1575,4,9),(1929,4,10),(1710,4,11),(1215,4,12),(754,5,5),(1418,5,6),(1566,5,7),(1505,5,8),(1543,5,9),(1589,5,10),(1602,5,11),(1488,5,12),(406,6,6),(1401,6,7),(1697,6,8),(919,6,9),(1592,6,10),(2429,6,11),(1500,6,12),(1029,7,7),(1692,7,8),(1477,7,9),(1777,7,10),(914,7,11),(1138,7,12),(749,8,8),(1920,8,9),(1565,8,10),(1124,8,11),(1519,8,12),(106,9,9),(1412,9,10),(1513,9,11),(1319,9,12),(770,10,10),(865,10,11),(1323,10,12),(366,11,11),(1894,11,12),(0x1e7ed2,11,51),(0x14e3b9,11,55),(864,12,12),(83244,14,49),(88135,15,49),(9659,18,58),(23130,22,51),(0x26a81,24,29),(10058,24,34),(0xcd5b0,24,35),(0x3537a,24,52),(34193,24,55),(0x341d3,25,46),(47588,29,31),(0xe34cf,29,36),(1661,29,39),(0x240d8,29,56),(0x9895b,31,34),(0x38ced,31,35),(46151,31,55),(0x2ac35c,35,36),(1031,35,39),(0x7b74c,35,46),(0x25276,35,51),(0x25dda,35,54),(0x64879,35,56),(0x48ddf,36,46),(0xb8e25,36,57),(0x8baf5,36,58),(41031,39,46),(9545,39,55),(61253,39,57),(0x6d304,43,46),(0xa459b,43,53),(0xae9b5,43,58),(0x19ae7,45,51),(71201,46,46),(0x1a85f1,46,50),(0xf730a,46,51),(0x2fbfd,46,58),(0x88265,47,56),(0x1adff,48,49),(0x5f614,49,49),(76500,49,55),(44478,49,57),(0x7ef91,49,59),(0xd8b5f,50,54),(0xa81ed,51,59),(0xd46af,52,52),(0x117e15,52,54),(95772,52,56),(0x2fbd1,54,54),(0x1a146,54,56),(0xc9a71,55,56),(0x16e6f5,55,59),(0x9df43,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88,![2,-18,-35,0,22,0,-20,40,16,1,25,-25,-25]),(109,![18,10,11,0,1,1,-17,-1,12,-40,-4,0,-5]),(1273,![3,1,0,0,-13,-5,-33,14,7,-1,20,40,-8]),(2223,![9,-12,-16,0,26,-5,5,9,-1,-1,0,-40,-5]),(671,![39,-13,-40,0,-1,3,-13,21,-26,-2,34,33,-20]),(570,![11,20,-26,0,15,1,37,-4,-24,26,-40,18,22])]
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
theorem conclusion : AffineWireTree.Solves t16059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16059

namespace W113Vega13.C00.N16061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,26629,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x3cd1e,0x1001210101110,[.raw 2 0x1f77757 29 0xf3a19380f341931192e02271424021f06190a18061414034119012f02]⟩,⟨2,0x49275,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1360201390222020306]⟩,⟨2,20970,0x1001010120011,[.raw 2 0x1f777f5 10 0x1360222040139020304]⟩,⟨2,96062,0x1001010121001,[.raw 2 0x1f7777d 10 0x13b0222040139020104]⟩,⟨2,88304,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,19587,0x110100121100,[.raw 2 0x35df75f 10 0x1390222020306013602]⟩,⟨2,0x18a73,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,52294,0x1010010000211,[.raw 2 0x1df7ff5 29 0x1330201af3b01af3a32397d3802ac2e0727032632217820321103a915]⟩,⟨2,44955,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13302053b053a0538052f0a2e0220021e021c04120a031415]⟩,⟨2,1466,0x1010010001112,[.raw 2 0x1df7f57 36 0x13102193b323a64381937193201962f03902e02c52c0d2802276423641d01821206871b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16061.length) := [(1366,0,0),(3242,0,1),(2794,0,2),(2520,0,3),(3180,0,4),(2762,0,5),(3180,0,6),(2793,0,7),(2778,0,8),(3157,0,9),(2817,0,10),(2695,0,11),(3260,0,12),(1078,1,1),(3136,1,2),(3778,1,3),(2530,1,4),(3134,1,5),(2564,1,6),(3399,1,7),(3108,1,8),(2395,1,9),(3003,1,10),(3043,1,11),(2494,1,12),(0x5f15f,1,39),(0x3ba5b8,1,51),(0x3e73ef,1,56),(0x70f95c,1,59),(1636,2,2),(2556,2,3),(2786,2,4),(2996,2,5),(2588,2,6),(2199,2,7),(2994,2,8),(2913,2,9),(3315,2,10),(3399,2,11),(2590,2,12),(987,3,3),(3622,3,4),(2643,3,5),(3650,3,6),(2677,3,7),(2634,3,8),(3360,3,9),(2373,3,10),(2515,3,11),(3642,3,12),(0x14de47,3,35),(0x1f01f7,3,36),(0x4ee354,3,44),(0x21da10,3,51),(0xed762,3,57),(1321,4,4),(2893,4,5),(2800,4,6),(3593,4,7),(2933,4,8),(2747,4,9),(2897,4,10),(2927,4,11),(2850,4,12),(1457,5,5),(2915,5,6),(2536,5,7),(2901,5,8),(3089,5,9),(3036,5,10),(2977,5,11),(2887,5,12),(1522,6,6),(3887,6,7),(2913,6,8),(2691,6,9),(2531,6,10),(2735,6,11),(3048,6,12),(1779,7,7),(2564,7,8),(3294,7,9),(2038,7,10),(2226,7,11),(3841,7,12),(10195,7,39),(0x69b6c,7,43),(0x22b7ef,7,46),(0x2741fe,7,49),(0x19472e,7,51),(0x2c6e3d,7,58),(1446,8,8),(3097,8,9),(3050,8,10),(2981,8,11),(2901,8,12),(1251,9,9),(2912,9,10),(2886,9,11),(2639,9,12),(1721,10,10),(3124,10,11),(2479,10,12),(1528,11,11),(2737,11,12),(0x272f5b,11,35),(1502,12,12),(58012,13,46),(0x70804,13,51),(0x2ee44,13,58),(7347,16,39),(0x46c7c,16,43),(0x96a74,16,46),(0x7e1fc,16,51),(0x3c779,16,56),(0x65f86,16,58),(0x3a44f,20,58),(0x6f99c,22,58),(29642,24,39),(53552,24,43),(0x36a32,24,46),(0x1f5e2,24,56),(0x38c2f,24,58),(0xeb129,25,46),(0x91aac,25,58),(0xef2d7,26,51),(0x43a86,26,58),(0x89307,29,35),(71365,29,46),(0x7efb2,30,35),(0x69714,30,43),(0x1fc00,30,55),(0x25c68,30,56),(50548,31,35),(0x44411,31,51),(0xa387b,32,35),(0x3a6281,34,59),(32983,35,38),(74586,35,39),(0x19208c,35,49),(0x98b64,35,55),(0xd4f19,35,57),(0xefea2,36,55),(0x9392c,36,57),(0x1b725,39,46),(38903,39,49),(46999,39,51),(13329,39,52),(43586,39,57),(66581,39,58),(0xea223,43,53),(0x4a42c,43,57),(0x43bf1,44,52),(0x66bea,45,55),(0x90970,46,50),(0xc4373,46,51),(0x128abc,46,53),(0x10fec3,46,54),(0x1f244,46,57),(0x673a5,46,58),(0x7fb84,50,57),(39339,51,54),(0x5c987,52,52),(0x87c45,52,59),(0x33b39,53,56),(0x3c770,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1195,![1,2,-26,19,8,-13,28,40,-13,16,-24,-25,28]),(623,![12,-40,-8,24,-11,5,-18,8,5,5,28,-27,-18]),(3052,![1,-11,30,-30,13,16,-25,-40,16,-33,8,6,-25]),(948,![18,-38,7,40,-24,11,-26,20,11,-21,16,7,-26]),(2371,![0,19,7,-21,-9,10,-15,-21,10,-14,11,40,-15])]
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
theorem conclusion : AffineWireTree.Solves t16061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16061

namespace W113Vega13.C00.N16062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x334490,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xd470297,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,0x273dde0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x503ae6b,0x1001210100110,[.raw 2 0x1f777d7 29 0x53b053a0f3814330a320f2e01270a240219081802102317012f020304]⟩,⟨2,0xe2c002,0x1001210101110,[.raw 2 0x1f77757 29 0xf3a19380f341931192e02271424021f06190a18061414034119012f02]⟩,⟨2,0x1c86351,0x1001010100112,[.raw 2 0x1f777d7 28 0x4b3a01e13301e12e022a0327141a1e191e121e1102de13012f020304]⟩,⟨2,0xb1cf7f9,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13602013b020304]⟩,⟨2,0x31f4876,0x1001011011021,[.raw 2 0x1f75d7d 8 0x136020304013b02]⟩,⟨2,0xdcc8e5,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x5c0e7ce,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x27ebbc2,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x662b2a,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13302053919380537142e0a2c01260a230420081146033215]⟩,⟨2,0x54e4e00,0x110100101120,[.raw 2 0x35df75f 8 0x13b020304013602]⟩,⟨2,0x4d89a1,0x110100100120,[.raw 2 0x35df7df 8 0x13b020136020304]⟩,⟨2,0x6a3238c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16062.length) := [(0x3bb26,0,0),(0x76c28,0,1),(0x77079,0,2),(0x77305,0,3),(0x76e5f,0,4),(0x7763d,0,5),(0x76d20,0,6),(0x77891,0,7),(0x778f6,0,8),(0x76fcd,0,9),(0x778b8,0,10),(0x77605,0,11),(0x76daa,0,12),(0x3bd0a,1,1),(0x77ac7,1,2),(0x7731f,1,3),(0x77545,1,4),(0x77245,1,5),(0x77940,1,6),(0x76cdb,1,7),(0x76e02,1,8),(0x77507,1,9),(0x76df6,1,10),(0x77107,1,11),(0x778e6,1,12),(0xc515c4,1,39),(0x3bc19,2,2),(0x772fc,2,3),(0x77716,2,4),(0x76f34,2,5),(0x7799b,2,6),(0x76c90,2,7),(0x76c8d,2,8),(0x7772a,2,9),(0x76d13,2,10),(0x772e6,2,11),(0x77911,2,12),(0x3b9b1,3,3),(0x77363,3,4),(0x77323,3,5),(0x77367,3,6),(0x7734a,3,7),(0x7733b,3,8),(0x77345,3,9),(0x77333,3,10),(0x77342,3,11),(0x7737c,3,12),(0xc1a670a,3,18),(0x2af01535,3,31),(0x7defb682,3,37),(0x629b956,3,40),(0x23691d11,3,47),(0x272f58a0,3,52),(0x3b950,4,4),(0x773ab,4,5),(0x77505,4,6),(0x7718e,4,7),(0x77336,4,8),(0x77320,4,9),(0x771d1,4,10),(0x77234,4,11),(0x774ff,4,12),(0x3b960,5,5),(0x771cb,5,6),(0x77574,5,7),(0x77494,5,8),(0x7736f,5,9),(0x77489,5,10),(0x77304,5,11),(0x771ca,5,12),(0x3bc26,6,6),(0x76ded,6,7),(0x76f44,6,8),(0x7751d,6,9),(0x76e6c,6,10),(0x771b5,6,11),(0x77838,6,12),(0x3bc6f,7,7),(0x777c1,7,8),(0x770c8,7,9),(0x77857,7,10),(0x773a2,7,11),(0x76e13,7,12),(0x1fd73b9e,7,43),(0x4a825b7e,7,51),(0x18c18a7b,7,55),(0xcc229bb,7,56),(0x3bada,8,8),(0x771ca,8,9),(0x776fa,8,10),(0x7732d,8,11),(0x76f4d,8,12),(0x3b99f,9,9),(0x7719f,9,10),(0x772f4,9,11),(0x77515,9,12),(0x3bbc9,10,10),(0x77423,10,11),(0x76ea6,10,12),(0x3baff,11,11),(0x771f9,11,12),(0xb1e16659,11,49),(0x1f0d6233,11,59),(0x3bbfc,12,12),(0x2318a1e2,13,51),(0x252bafc2,13,58),(0x19a1807c,14,35),(0x757c040,14,58),(0x1647386f,14,59),(0x16655f18,16,46),(0x5013add,16,51),(0x4de91c6,16,58),(0x63d4566,17,35),(0x4846357,17,58),(0x1bb1434c,18,35),(0x20a88e6,18,53),(0x15d4572d,18,59),(0x157f57c0,20,46),(0xc2c36a2,20,58),(0x7002491,21,58),(0x417ee30,22,58),(0x1f3350c,23,46),(0x6f53e03,24,43),(0x8236ec3,24,46),(0xa4909e1,24,49),(0x14b94c5e,24,51),(0x7e00590,24,58),(0x82c32d8,25,46),(0xf7284f3,30,55),(0x4c0028f,31,35),(0x19a0c948,31,59),(0x1df63597,34,47),(0xabaf01,35,39),(0x5c4bc0ad,35,51),(0x1d235155,35,55),(0x13ec9fe6,35,56),(0x4c9f4bf5,36,46),(0x11048f33,36,47),(0x4ae33c7a,36,55),(0x1d1198cc,36,57),(0xeb8f56e,37,46),(0xe16442,38,46),(0xa351af,38,51),(0x8ea427,38,58),(0xdf6535,39,46),(0x335899a,39,49),(0x28b04f1,39,57),(0x13ab6e1,39,58),(0x1895e3a,39,59),(0x18f9109,40,59),(0x8070fd,42,46),(0x3dde0ea3,43,53),(0x40ca8df,43,57),(0x22ee48e2,45,51),(0x2a0fa44,45,59),(0x11dc328c,46,50),(0x256c691c,47,47),(0x417ba728,49,49),(0x10c23aa4,49,57),(0x32cae82,51,51),(0x25543e5b,51,59),(0x3c24a33e,52,52),(0x114430b0,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x308ff,![12,-22,-40,0,0,16,-21,32,25,-12,24,-21,-21]),(0xa2589,![40,24,-39,0,24,-35,6,4,-5,28,-13,3,6]),(0x73719,![38,-40,-29,0,-17,7,-33,28,24,-12,28,22,-31]),(0xd89c2,![40,-10,-33,0,39,-3,10,-6,-37,8,-6,-17,5])]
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
theorem conclusion : AffineWireTree.Solves t16062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16062

namespace W113Vega13.C00.N16063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x217465c5206b98f5fac0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x120ddf5bf9b4c57a8e0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020134020b04]⟩,⟨2,0x93215aa7278f93e208,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x5dcbe76f2735176d8f0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x12b53e7fe7867f008f70,0x1001010101112,[.raw 2 0x1f77757 22 0x50393731372e012a0a1f141a0a16201101b911012f02]⟩,⟨2,0x2539808902dda15200,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,0x289a0bb9be8b0d528a8,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,0x440651a133435fd6b88,0x1001010100112,[.raw 2 0x1f777d7 32 0x4139553423330532782e052c012a3c220a190c180c13300e01f019012f020304]⟩,⟨2,0x11c2a731b59a3c2b488,0x11011000211,[.raw 2 0x3d75ff5 12 0x1370136012d060134020b04]⟩,⟨2,0x102ab8d657962ff84d0,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0x2969a219fe7e5de0cf8,0x1100100111200,[.raw 2 0x17df57f 12 0x134020b0401370136012d06]⟩,⟨2,0x28224e8378d37d091b0,0x110201010001,[.raw 2 0x35fddfd 29 0x12f0214391e3819340a330a2e0227061f041a02190c18081402104b19]⟩,⟨2,0x17c1bb1d492aee74d60,0x110101011002,[.raw 2 0x35ddd7f 32 0x12f0203044139553423330532782e052c012a3c220a190c180c13300e01f019]⟩,⟨2,0x24eceec077af97b5db8,0x1110010000211,[.raw 2 0x15f7ff5 14 0x133020b0401370136012c020308]⟩,⟨2,0x21e6a8c53c584be5c80,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0xd26519f727d655132a8,0x1002011010011,[.raw 2 0x1ff5df5 8 0x136020137020b04]⟩,⟨2,0x188756403bd2bb07a58,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x25a33279a56cec064a0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16063.length) := [(0x56e2314d06e50755e38,1,39),(0x7f65e16c4f29234bae0,3,18),(0x230e8a1f528756c5b10,3,39),(0x5749ba4f33175229ad0,3,40),(0x634853cd495077932a0,3,42),(0x50371b8a9a9cdce2d10,11,14),(0x1e5491703cf09560f450,11,16),(0x15dfe7e7b5c188006850,11,31),(0x98fb45a647632ad3d060,14,35),(0x5e646aace42c618998,14,39),(0x8524b1b99dcf7524f20,14,49),(0x31d8d3dab342ca22000,15,16),(0xd205b70ed98a946ccf0,15,36),(0x236582bc6c40b0e8240,16,24),(0x1417bc85b6096f92f08,16,44),(0xdea3241796591242f8,16,47),(0xd1b88cf16c01e92d2e8,16,51),(0x1ef451797e266c97d10,17,39),(0x18dbf29a1121b1c2a910,17,52),(0x184a8b34b0f57baf9300,22,51),(0x25d4a8ded0b1a240730,24,24),(0x1cdbfa012bec0af85f0,24,29),(0x1aa172ee59aaf82d45a0,24,34),(0x78666076bce7b9bac200,24,36),(0x2405b3ff117a8b3234c8,24,55),(0xb3a94cb77639d5e2ba8,24,57),(0x514d29265f7f5a20ef0,25,55),(0xcaf88224983b26cdca8,26,44),(0x649ae31978931c98af3e,26,57),(0xbd70f359891ff95c1de,27,57),(0xad95db39c47c4d6fb80,29,36),(0xe5ab162a13c254020,29,40),(0x31f913a1f24adc82a290,29,47),(0x17291f3c3c920b36ecf8,29,54),(0x5bc0a49b8df19c4dbc0,30,32),(0xdbd53bae4cf2225bbb0,30,47),(0x17d425d1bde819b651f0,30,52),(0x31c403e7144cc483e130,30,55),(0x20a03716c56449d64d0,31,33),(0x1adfb486f54cf40bf768,31,49),(0x30aedbe40d5ea9939e0,31,52),(0x40dc4fcb23c63bf80216,32,57),(0xb4912afdd52a6b0e30,33,39),(0x203aafae7a4a547cb1a0,33,44),(0xf7311fd2ca69bc2fb28,33,45),(0xc2d63a7067446762168,33,51),(0x1b5a3bbc76ed9db67262,33,57),(0x3c519d547f675fed330,34,40),(0x1a0676c7492d78b0f98,35,38),(0x5389ba863c5a1308788,35,39),(0x712e2360995668f0db8,35,40),(0x1295cedaf655cefbddc8,36,46),(0x1e0e592a0e32a12e0608,36,55),(0x264a785928e15dc59e1,38,57),(0x4e554f4d1ff37348294,39,45),(0x481a6b981f2b34bc02c,39,46),(0x21676333c14f5081df0,39,49),(0x37b7806030f323646d8,39,54),(0x2197a82216b4dcdfaa4,39,55),(0x1fdae63554c8e766cf4,39,56),(0x20e02a8df8ca0bad8b8,40,53),(0x2c8b36ad663e2d4811c,42,46),(0x359a6ff5b8de55062364,44,46),(0xbdcba89b5e4e25782b8,44,52),(0xed469ba3c2683573b1c,44,55),(0xa58fd03d10486532234,45,49),(0x1ab5b466713bd3115c7c,46,50),(0x1f5bfc24bfddf0bceed4,46,51),(0x1b5adb667787d69e3da5,46,57),(0x114714e229f656d880cc,47,57),(0x6d2b00db708d27f8c34,50,55),(0x2e3035fb6853c94c1084,52,52),(0x119eb44b6ddb6608ec10,53,57),(0x1ae7cc4ed2c5a8bd816c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16063

namespace W113Vega13.C00.N16065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc4e986a191d4ae6db99c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x137edae292bde8173f44a,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x58e8598a0957a8e90830,0x1010010001112,[.raw 2 0x1df7f57 14 0x131020132012f012e020b02030a]⟩,⟨2,0x1030d71ee941da1c5dc34,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x1730c99d3c9b52ce3a33e,0x1020010000111,[.raw 2 0x1ff7fd5 28 0x133024b3919374b32192c0228032601c823321d0a1c01fa0301af15]⟩,⟨2,0x15b1225a8f94edec07ce6,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x891d1099caa229ca0864,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x8939ff5bce65b369bf8a,0x1001210100110,[.raw 2 0x1f777d7 33 0x28390a360a3419332d320530232e01270a22041804130412140b371b012f020304]⟩,⟨2,0x18a00f5f558190820e734,0x1001010100112,[.raw 2 0x1f777d7 31 0xf3614341e3305320a30322e01270a230a220a12020d1e0b4119012f020304]⟩,⟨2,0xb951578d27611be874a0,0x1000200111100,[.raw 2 0x1fff55f 28 0x134027d394b36642f7d2e322b012a042805270a1f281d141201e117]⟩,⟨2,0x1be15419c89ef202265b8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x8c29213bdb38c253f6ea,0x1100100121100,[.raw 2 0x17df75f 8 0x134020b04013502]⟩,⟨2,0x6a41c945c7e31f0a54b2,0x1100100111200,[.raw 2 0x17df57f 12 0x134020b0401370136012d06]⟩,⟨2,0x4862cd36da79f3b02a1a,0x1110010000211,[.raw 2 0x15f7ff5 14 0x133020b0401370136012c020308]⟩,⟨2,0x27f5b988ad2d8296cc3c8,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020a39053819370f360a340a3101271e230a22041a080d0a012819]⟩,⟨2,0x1bebef67ccedcd07a6dc2,0x110120101100,[.raw 2 0x35df75f 39 0x5bc3903a938643701af2f02c52e02932c1128032732230196221420461201960b06d21b013602]⟩,⟨2,0x1002bc20dafd6de872ce,0x110120100100,[.raw 2 0x35df7df 18 0x13901380132012f012e020b0c0136020304]⟩,⟨2,0x99c1f3f8a6f512bf9f18,0x110100121100,[.raw 2 0x35df75f 27 0xa39053805370a340a2f14230220041d021a0218140b1417013602]⟩,⟨2,0x11931ae020919f72f8cf6,0x1001011020011,[.raw 2 0x1f75ff5 27 0x136020a39053805370a340a2f14230220041d021a0218140b1417]⟩,⟨2,0x3a7d4f076fba28a4e48e,0x1101011020011,[.raw 2 0x1775ff5 19 0x136020b040139013701350234012f0223020d]⟩,⟨2,0x52c985de691ce0b42724,0x1001021010011,[.raw 2 0x1f7ddf5 39 0x1360205bc3903a938643701af2f02c52e02932c1128032732230196221420461201960b06d21b]⟩,⟨2,0x13892cad7f69bcadb00b2,0x110210001110,[.raw 2 0x35f7f57 23 0x13902053405330a32052f052e021d0217021504121413]⟩,⟨2,0x1cc51eb304adb7d138b00,0x120110001110,[.raw 2 0x37d7f57 27 0x139020f370a36193214310a30192f3c23021c02120211040d2317]⟩,⟨2,0x24f3f2d37a5d1f14c366,0x1002011010011,[.raw 2 0x1ff5df5 8 0x136020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16065.length) := [(0x113b19d40b10bb27b3ba4,3,38),(0x28af034405219007ed29c,3,40),(0x945777f35632f7dea080,3,41),(0x541e80de65ef4edf00,13,14),(0x3014cc104453894209374,13,49),(0x4dd36eba5f1d4f8947a0,14,29),(0x132e0b2e1bb21320ae4d38,14,35),(0x5c6da80d07030f5a1294,14,39),(0x69d5f224c6a39578a45aa,14,49),(0x11e9bb0cc55fcb9d576d8,14,51),(0x2e563462abfcf2c7c1420,14,57),(0x2d6775a45ac8083a44af2,15,52),(0x2a02e5fbb0561433fd17c,16,49),(0x3710650a89ed08aba0744,16,51),(0x3316ec0f3f7d5d3b3b64c,17,19),(0x358ffd7db3a1c3f466c0,17,39),(0x107fe17dc4f325fe50cc8,17,52),(0x3100bbc5b2243ab2864fe,19,54),(0x483f23239a194fada5d6a,20,46),(0x9ec6376e6518ec0ba0a2,20,56),(0x957005998c080000173c,22,51),(0x658520e675b7ea07c524,23,25),(0x2af86edf83788c74cf634,23,35),(0xaa968bd49660418131488,23,56),(0x1e0449ef8daa60b14ed4,24,25),(0x90b490e21a2feab69ee,24,56),(0x495e9c8e8f36685de4bc,25,26),(0x2812e66a0756e882892c,25,32),(0x28d43a40e49c5ed7795de,25,53),(0x622de41cddc2f3e043674,25,54),(0xc44bf275aa5f8ccc473c,27,29),(0x3ab6ef119d829bb08b4,29,38),(0x7d00e0f72a076f85d20,29,39),(0x69de53df33430023a032,29,40),(0x41c0dc1daa62f27c79fe0,29,47),(0xc23f1f6e2666823cab92,30,46),(0x15b1cf93474553a54fd12,30,52),(0x41b0a541cdcb01b6418a,30,53),(0x358fe3e9fa290ddccf396,30,55),(0x7831a8855c5e301c2f3f8,31,35),(0x52288bd98ad4cc90665b6,31,53),(0x186977e0906c6f744169e,32,44),(0x2fc3ad4ed0c00a38e10c4,32,50),(0x367b669cca441122c64c,33,35),(0x1642c7bd11b7fd5ab760,33,39),(0x487fcedb60305145c53c,33,44),(0x748af25627252249ec11c,33,57),(0xa91c8bcb040f8d90e8dc,35,42),(0x15a1879dd9f45439ef64,38,52),(0xbfb76377fb5efee8e44f,38,57),(0x846e69eb45fd6cd3790b,39,44),(0xb92e7878dcbceb669307,39,46),(0xdd565413c5ae8ab87366,39,54),(0xaaaed43674bf7a67b4f8,39,55),(0xb605ddc9dff266c660af,39,57),(0x1b9a1175d5240aae2d16,40,46),(0x2ae08750028e585bff6f,40,47),(0x5014709a3d709f496a12,40,55),(0xf799dea5b0ef1f080220,41,46),(0x4217489531bc5f183132,41,47),(0x2585d61c55bf046d23b3,41,54),(0x9352274c1aafbc7eee17,42,52),(0x92f4be0a7405e8b8404,42,56),(0x60de972004f34bf331af,42,57),(0x12d90b72566538e0a97cf,44,52),(0x37bc097e6106e19921670,46,56),(0x2707775c82e6ea139d15c,53,53),(0x127d6a552f5030a4758f7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16065

namespace W113Vega13.C00.N16067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x301e5918287ebd9fc2a99e4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x24b0deb8c95ef0e309da3a,0x1001210101110,[.raw 2 0x1f77757 29 0xf3a0a360a3405310a2e01270a22081d021a02180a0b14031919012f02]⟩,⟨2,0xbc12637ce4f5c21e60a17a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xe46c0db5cefd9ed6eabe1e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x2b27cf040ddd0b803c70a2,0x1000210101110,[.raw 2 0x1ff7757 10 0x13a020104012f020904]⟩,⟨2,0xe3f464ae3bad6f4e0fb68e,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13a020135020b04]⟩,⟨2,0x52a04e6437e93f81304f1c,0x1001010101112,[.raw 2 0x1f77757 29 0x5390a360a3419310530232e01270a22041a0812140b28033719012f02]⟩,⟨2,0x2d9037a9eccea030f3eab4,0x1100100111200,[.raw 2 0x17df57f 12 0x134020b0401370136012d06]⟩,⟨2,0x802edde3eccbc2a0351ce,0x11011000211,[.raw 2 0x3d75ff5 12 0x1370136012d060134020b04]⟩,⟨2,0x1f9627d730c10d69a0862a,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0x1e823d049447b7c290bea0,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,0x7c778263ddaa8c8f02fe58,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,0x1341aa04c4e9277afb7ca0c,0x1001010100112,[.raw 2 0x1f777d7 33 0xa3a0f390a360a3419330f302d2e01270a22041a04130412280b4b1b012f020304]⟩,⟨2,0x4b0f9dda949144afcae12,0x1021010101110,[.raw 2 0x1f77757 10 0x1380209020106012f02]⟩,⟨2,0x434c46777d364d4e3e8cf2,0x110101010002,[.raw 2 0x35dddff 29 0x12f0205390a360a3419310530232e01270a22041a0812140b28033719]⟩,⟨2,0x3288e374f46941e05635a4,0x110101011002,[.raw 2 0x35ddd7f 33 0x12f0203040a3a0f390a360a3419330f302d2e01270a22041a04130412280b4b1b]⟩,⟨2,0xae15b2c784a3c87c39f20,0x110201010011,[.raw 2 0x35fddf5 10 0x12f020104013a020904]⟩,⟨2,0x7b77b66b3360f698e91834,0x1110010001211,[.raw 2 0x15f7f75 12 0x131020b0401370136012c06]⟩,⟨2,0xb3a26fca884e3660115f14,0x1002011010011,[.raw 2 0x1ff5df5 8 0x136020137020b04]⟩,⟨2,0x10ae8e868c9e9e11e47cfe,0x11201010011,[.raw 2 0x3d7ddf5 23 0x53a053705350534052b0221061d02190f11013a020b04]⟩,⟨2,0x11440a1ee9a9ccbccf498a8,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16067.length) := [(0x56a0f74552c41999eaade24,1,17),(0x20f43e98db3fb8bc82bdca,1,38),(0x2345f095b1a74fae22490f8,3,22),(0x12ca7e714c0b022180b979a,3,38),(0x1d96c9ea146510d3eb0152,3,39),(0x1136aa6489d91904504ba60,3,40),(0x113f602eb533170012ed288,3,41),(0x79979c4b2960700b48d7a,3,42),(0x110658b20d0158fcc2a3cf8,11,13),(0x18557dae6bab5c3cb548180,11,19),(0xa55a0a3fdc06055efecf218,14,35),(0x2b9b41d0a5920c596cada74,14,49),(0x694104ffce370e82ee900e,14,54),(0x5269ed4f119b644d4e3ffc,15,35),(0x4c7415928959107b7888bfe,15,58),(0x1f40f8ba055a297ab8ac098,16,45),(0x10e395874780e83cc3192a0,16,49),(0x34423cf02cf1f494b5fe90,17,39),(0x30f8877b63bb8e583ce5a38,17,52),(0x2896bbbae1ae3930d861708,19,44),(0x344248ef39ee3a89cc3ae,19,46),(0xed2b47e0429c2e906a48be,20,46),(0x1bab6cc99671f0eca1ba98,20,56),(0x19a7249780c5971df8f3f1e,21,58),(0xac2656a6d982bbca50b9de,22,49),(0x10e2c5e4977a4d870013c7a,23,46),(0x165c85aea28b5f878b3394,24,25),(0x139fab53cc101409073d5c,24,39),(0x150377607e8d890d8d32eb8,24,46),(0x319fcfb674b8aaa80844fb8,24,58),(0xf16489ffb34804c5c965ee,25,51),(0x9595449a173791cd0152f4,26,26),(0x82d96f4ff6ca781184585d0,26,35),(0xdb223a9c6372b8e3f73dba,26,49),(0x10894903017685014a520ac,26,52),(0x1745e3595a6c3352938d7b0,27,35),(0x5a8fd56d58f3ebe6ec42fc,28,29),(0x1c0d6e9872aa4603b7b3904,29,29),(0x6a7c80c7c7f644caca185c,29,30),(0xb03c85ef207cc5625e28ac,29,32),(0x3ec016e64642d6f25da5540,29,55),(0xc2216cc803d23adcb3a668,30,33),(0xef5a1141edd8082d3c90b8,30,49),(0x166977a067de03041864b52,30,51),(0x3e03d5dd6d7a8dabb478e18,30,55),(0xf780058b02f8602443f674,33,35),(0x8d1ac738c4ee0fc1325524,33,45),(0x19381d0ccc09c038ba06488,33,46),(0x1309b7bdf824710963c71c8,35,38),(0x3b41b7161e38a1246ec5a6,35,40),(0x807975e41b2aca6c970c5e,35,41),(0x5acba8b719aeac753c1aa2,35,42),(0x6545b3aa3944bffb176f46,38,58),(0xf7210636cfdc05f8bb21,39,39),(0x77b623217e79903bbfa505,39,45),(0x6083b0d20644f09085fe4d,39,46),(0x16ee034fd69092f807f5c2,39,49),(0x68f8b923f99e491384d4a,39,52),(0x4d86ef213211020144cf2f,39,54),(0xfca1d431151819c58df35,40,47),(0x74d3688fdf9dda6bcfa0f9,41,46),(0x5500e02a1bfa80e056d713,41,56),(0xfa65ba99b81349631ef46,41,58),(0x486d9b72d1909431123c3e,42,46),(0x100054993723111a35a7db,42,52),(0xd9767f669dae555400f6f,42,54),(0xf1b10305ac571c0a79f6f0,49,49),(0x34bef1f5c7458a30d4941f7,49,56),(0x505fc1df74f960875ad979,53,55),(0x64249d5a10ff300d297e8f,54,57),(0x4835667a13ec2761d2f046,55,55)]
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
theorem conclusion : AffineWireTree.Solves t16067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16067

namespace W113Vega13.C00.N16069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34aee624e9407ff1596dd2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x2510d02eaece5e180d2cc6,0x1000110121100,[.raw 2 0x1fd775f 8 0x134020704013a02]⟩,⟨2,0xd1f22d418f2dc054c1f66,0x1020110101100,[.raw 2 0x1fd775f 32 0x2de38193764341933642f042a0528012702ac24281f3218501404d819013a02]⟩,⟨2,0x2ddd2295c5baa6e3af4312,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x14c3c35aba0751e237008c,0x110101010002,[.raw 2 0x35dddff 26 0x12f02373b3731372e01270a1f1e1a0c180a140a130a0101a015]⟩,⟨2,0xbcddc3f2a796c3026004,0x110101011002,[.raw 2 0x35ddd7f 30 0x12f020304193b14384b335f2e0127081a12181a130211060e020d01a017]⟩,⟨2,0x6283151a742ec3295b2e4,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02143a143805370536053101270a22061a021804140a012817]⟩,⟨2,0x2356d481ded28bb9ec68de,0x1001010101112,[.raw 2 0x1f77757 26 0x373b3731372e01270a1f1e1a0c180a140a130a0101a015012f02]⟩,⟨2,0x4ac6f401e3c7faa3990a4c,0x1002011010011,[.raw 2 0x1ff5df5 8 0x136020137020b04]⟩,⟨2,0xd107757b5f590cd2ddbec,0x1001010100112,[.raw 2 0x1f777d7 30 0x193b14384b335f2e0127081a12181a130211060e020d01a017012f020304]⟩,⟨2,0x1e5143bfb42da7c4fc397c,0x1001010101102,[.raw 2 0x1f7775f 25 0x1e3b053a0a3814310f2f192e021f1018020e2d13013a022404]⟩,⟨2,0x50a9ff58d47629de7ae0e,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0x8c3b8ae004376ef875e60,0x1100100121100,[.raw 2 0x17df75f 8 0x134020b04013502]⟩,⟨2,0x3a1c14c51a2b8015945376,0x121001010011,[.raw 2 0x377ddf5 32 0x13a0202de38193764341933642f042a0528012702ac24281f3218501404d819]⟩,⟨2,0x9f9e54f9b6b8cfd663a86,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,0x2846ded51c9ef26ddcf9e,0x1001011011012,[.raw 2 0x1f75d77 25 0x136020304013b02370233022f012e012c02240222040b0313]⟩,⟨2,0x14a0ea62a43a8f7651db82,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16069.length) := [(0xb08d85ae9e8000026e0594,1,14),(0x16a61ee009025054dcf828,1,39),(0x6c3361c9d8d2c547a7840,3,20),(0xa5c63a636823be350766e0,3,23),(0x2ca030640632623502f720,3,24),(0x15a6be117dc6a8e81c4722,3,38),(0xd2753879b6b4a63ec7714,3,40),(0x116e1d0e2bb41338f30dd8,3,42),(0x214119bf827b9a277e5bd0,11,15),(0x105e6c14cc5241d914601d4,11,16),(0x32f253dace2a2faaeef270,11,25),(0xe9c01762ef352e14911bea,13,59),(0x828bb07503b4bce6416100,14,35),(0x72c28495ded1ad4408aa42,14,56),(0x17d9f669aded7ff3b3f762,14,59),(0xaa8e2015ac478ffbf8370,15,36),(0xbbbd786bf3ad620e89c,15,56),(0x51832fee68bbea37b124,16,26),(0xa0c661b91b08cb2e2205ac,16,45),(0xa8adb3874ecd3bc942d4e0,16,49),(0x692d86113778d81134f338,16,52),(0x74dea3c753d28be87f22a,16,54),(0x7fcc639c56c8642013f20,16,56),(0x19168f73cdb9c00b107522,17,46),(0x7db2f6e5d6e45d2e4b19ce,17,52),(0x2c3dab54a62417dccaeee6,19,46),(0x1cae5ceed4bd6b90bafa14,21,59),(0x46b188df18cebb370737dc,22,56),(0x5a5617bec015ccf3025946,23,46),(0x13311aabd1b9c9827f9798,24,30),(0x46bce885608239e432824c,24,34),(0xdb754d0002200101470f8c,24,35),(0x543b455db01517ed30acee,24,52),(0x17508ade24b19bf192f3cc,25,34),(0x2356a74df61d63eeaa98a6,25,55),(0x5ff5bbfbf2d87f41c73cd0,26,46),(0x80a15a10f0ae5b7c3fdc8,26,49),(0x413ccc24154b7c122fdf8e,26,52),(0x31aa5dac9816ce0539bd64,26,56),(0xcfd5c6b627bc37dcea5d2e,26,59),(0x4a1ceed3f48371740d2fb4,29,29),(0x2747676d66e8eea8c2f2e8,29,50),(0x6f16ee452b484f6106e7c,29,54),(0xc7a7ce9b5f8535b42814c,30,31),(0x398bcfa8680e7ebf955de,30,39),(0x2efee362bd2528c8796606,30,51),(0x3da8afef79a999aad72dc2,30,52),(0xae40befda551e88aec0264,30,55),(0x369a197ebfa12527119958,30,59),(0x105a4d2d8c06ee1bf8c538,31,31),(0x4f7c2512ce162292248d34,31,46),(0xfd3f84980eb743119b80c4,32,36),(0x21e989c77476e684597b46,32,52),(0xd076aa79b23898e72f1ae4,32,59),(0x2fe74a487839f4b71086,33,39),(0x1c504506cfbade8372e40e,33,46),(0x51bdc3ee09e207005f1c16,33,59),(0x1c5fe5e81ff1619b277a06,34,40),(0x21b579fe27f5c6888fe3ee,35,51),(0x1236565ff293c9fd2a3e32,36,38),(0x5d46faa7d680bfa0f167d,39,44),(0x2d316186bc17e02796d03,39,45),(0x120351970cc45c3231c380,39,46),(0x390f2293079a2440f1ae6,39,54),(0x684d27d3909dd68ecfc12,39,55),(0x3b2117dd8169dad1fd32f,39,58),(0xedb1888db334ea7a8dd03,39,59),(0x11fa027bfa2ddc2a9c42a4,42,46),(0x2e5263dec86a76f1cdf42,42,56),(0xa6295af8e20bcf040f2eba,46,52),(0x2cc9671d5254e1eb25c913,50,55),(0x2a031e5b442ef669ee9ac5,51,59),(0x8a1b4b71ebd3100204dbb4,54,55),(0x97080c374542a8e62e0a05,54,58),(0x2aeceec7d71eebb608eec5,58,59)]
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
theorem conclusion : AffineWireTree.Solves t16069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16069

namespace W113Vega13.C00.N16072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a274,0x1000110121100,[.raw 2 0x1fd775f 8 0x134020704013a02]⟩,⟨2,46744,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13402013a020704]⟩,⟨2,93197,0x1020110101100,[.raw 2 0x1fd775f 26 0x323d193b7d3832374b34022a0328141f1417141001fa15013a02]⟩,⟨2,0x23a9c,0x1020110100100,[.raw 2 0x1fd77df 36 0x2933d01e138193719343232642f642e642c042a062864220a180a1203901b013a020304]⟩,⟨2,31603,0x1001010101112,[.raw 2 0x1f77757 29 0x5390a360a3419310530232e01270a22041a0812140b28033719012f02]⟩,⟨2,14876,0x1100100111200,[.raw 2 0x17df57f 12 0x134020b0401370136012d06]⟩,⟨2,2879,0x1001010100112,[.raw 2 0x1f777d7 33 0xa390a360a341e330530282e01270a22021a0218021306121e0b3c1b012f020304]⟩,⟨2,358,0x1010010000112,[.raw 2 0x1df7fd7 14 0x133020132012f012e020b04030a]⟩,⟨2,34024,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,7481,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,59644,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,11838,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020134020b04]⟩,⟨2,71075,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,9557,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1320203040133020b04]⟩,⟨2,95101,0x1001011020011,[.raw 2 0x1f75ff5 25 0x13602013b013a013801370134012f012c0222040b04030315]⟩,⟨2,0x210c5,0x1001001111002,[.raw 2 0x1f7d57f 16 0x139020304013d012f012e020b02030a]⟩,⟨2,67521,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16072.length) := [(1947,0,0),(800,0,1),(1372,0,2),(2266,0,3),(2714,0,4),(3551,0,5),(1054,0,6),(2301,0,7),(1591,0,8),(1262,0,9),(2571,0,10),(3404,0,11),(2002,0,12),(1637,1,1),(3310,1,2),(2266,1,3),(2422,1,4),(1978,1,5),(2564,1,6),(1611,1,7),(3718,1,8),(2932,1,9),(743,1,10),(1492,1,11),(2914,1,12),(0x915ac,1,54),(1222,2,2),(2296,2,3),(2430,2,4),(991,2,5),(2986,2,6),(2851,2,7),(2055,2,8),(2864,2,9),(2281,2,10),(1140,2,11),(2860,2,12),(1118,3,3),(2256,3,4),(2241,3,5),(2275,3,6),(2278,3,7),(2271,3,8),(2289,3,9),(2254,3,10),(2271,3,11),(2245,3,12),(0x20194,3,23),(0x737ef,3,26),(4473,3,33),(62700,3,38),(0x79afc,3,43),(58629,3,48),(533,4,4),(2516,4,5),(2214,4,6),(2361,4,7),(1810,4,8),(1840,4,9),(3033,4,10),(4274,4,11),(2002,4,12),(993,5,5),(2103,5,6),(2960,5,7),(1017,5,8),(1961,5,9),(3525,5,10),(2205,5,11),(1972,5,12),(1304,6,6),(1793,6,7),(3222,6,8),(2945,6,9),(1675,6,10),(1494,6,11),(2192,6,12),(884,7,7),(2654,7,8),(1691,7,9),(1814,7,10),(2429,7,11),(2027,7,12),(1295,8,8),(3348,8,9),(2527,8,10),(1793,8,11),(2342,8,12),(1496,9,9),(1745,9,10),(1750,9,11),(2110,9,12),(637,10,10),(1953,10,11),(2273,10,12),(116,11,11),(2576,11,12),(0x2626e,11,36),(14452,11,39),(0x9182e,11,49),(0x431ef7,11,51),(0x381c58,11,52),(0x216f08,11,56),(1229,12,12),(0x32987a,12,46),(77413,15,46),(0x5964a,16,56),(0xea007,18,35),(0x39521,18,56),(0x4331b,21,46),(0x2adad,23,46),(0x776bb,24,35),(907,24,39),(0x6bca9,24,46),(0x63ff3,24,52),(0x376c7,25,46),(0x3908f,30,46),(60123,30,55),(0x1dba7,34,36),(0x47194,34,56),(11954,35,40),(60839,35,54),(61854,35,61),(0xc3d05,36,51),(0x25becf,36,52),(0x122b33,36,55),(0x29c9c,36,56),(0x1c3174,36,58),(20981,39,44),(30955,39,45),(5113,39,46),(3906,39,51),(62281,39,52),(3203,39,55),(1946,39,58),(1424,39,59),(3145,42,46),(0x22e15,46,50),(0x60aee,46,56),(18453,46,60),(0x7c450,46,61),(38439,49,54),(0x7368f,49,59),(0x500fc,51,56),(0x41b9d,51,59),(25341,51,61),(0x9cc26,52,52),(0x33c06,52,54),(0x12fee7,52,56),(0x1ed2bd,54,56),(0x1b6e5f,56,56),(0x581db,56,61),(0xd73da,57,61),(28032,58,61),(0x23240,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70,![13,10,-40,0,12,17,-24,17,-4,3,-7,3,38]),(29,![14,-4,-26,0,-3,4,-19,-10,11,4,40,-18,-29]),(164,![32,-26,11,0,8,22,-19,-4,7,-40,-14,30,-16]),(1906,![7,-6,14,0,-16,-3,5,-18,8,-10,27,-1,-40]),(63,![5,-1,26,0,-17,18,1,-8,9,-24,-26,40,9]),(532,![21,-28,-4,0,8,9,-12,13,-40,-28,18,5,5]),(477,![15,17,-3,0,10,5,-18,7,-10,-16,-25,26,40]),(67,![40,-32,-38,0,7,26,-21,-1,-12,-7,21,12,-20]),(1066,![13,3,-15,0,23,-19,9,10,-16,-5,0,-40,11]),(1323,![5,29,-15,0,-30,-26,19,25,-31,9,40,28,3])]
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
theorem conclusion : AffineWireTree.Solves t16072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16072

namespace W113Vega13.C00.N16074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x765c5f1df78ae929304dca,0x1000110121100,[.raw 2 0x1fd775f 25 0x53e053d05380a360a34052d1e240818020f0a0b1e15013a02]⟩,⟨2,0x2943ae8583bf14a93d5594,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x38d16346d82e72b4f57a6c,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x19226f1079830c6b45d966,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x59f36528a9e910eac9d7e,0x1010010001112,[.raw 2 0x1df7f57 31 0x13102323d32324b2f01af2e642c042801273224321d0a183212640b02c519]⟩,⟨2,0x50faa154bf843d17258e86,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b04013d01370136022408]⟩,⟨2,0xf4754e58773b9dbe7f88a,0x1110010001211,[.raw 2 0x15f7f75 12 0x131020b0401370136012c06]⟩,⟨2,0x21ee292128570aa5f9a176,0x1000100111200,[.raw 2 0x1fdf57f 19 0x13402053e053d053a052d041b0218040e140f]⟩,⟨2,0x50fd60e301570dd83bbcfa,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13402053e0a3d053b021d021b060d0a07140f]⟩,⟨2,0x1ce0e184b20629d0b55c6e,0x1100100111200,[.raw 2 0x17df57f 25 0x134020b04053e053d143c053a0f370f36041b0218040e2313]⟩,⟨2,0xefd42fef15bbbda40994a,0x1001010121110,[.raw 2 0x1f77757 29 0x193e053d1e3a233623340a310a2e01270a220c183c0b0a032d19012f02]⟩,⟨2,0x1c3051857b95838f4ea40c,0x1020010000111,[.raw 2 0x1ff7fd5 28 0x1330201af3e01af3d01af34092809270726142001a01d141a039013]⟩,⟨2,0x11f66224bf51ce22ee9464,0x1020110101100,[.raw 2 0x1fd775f 33 0x643b04a6387d3702ac347d33082a1128052703f424501f3218501408cc19013a02]⟩,⟨2,0x21848922b7a1f5ea747328,0x10012000111,[.raw 2 0x3df7fd5 10 0x13c020132020b020306]⟩,⟨2,0xdd87577ba2007701133f0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012d020304]⟩,⟨2,0x36a1158791351d3b8b621a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,0x1bac14197d97e5d7174ce8,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020134020b04]⟩,⟨2,0x29772accfa23f868a2ff64,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x9cd8f991d2117a905d620,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x13402193e323d1933192e192d0229012802270a1d4b13]⟩,⟨2,0x43d34c909709b6395a65b6,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02053e3c3a32380a370f3605340f3103271e22121a04180e147319]⟩,⟨2,0x3f9238da22c49349c2d4a6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020134020904]⟩,⟨2,0x3a7ee1d6c4c31d2b7246c8,0x10110200110,[.raw 2 0x3dd7fd7 40 0x3db3e03a93b193701c83302ac3203db2f048d2e01281d2705ee2404d8220a1d08e519013d020c04]⟩,⟨2,0x3773362bdbc570d07693ac,0x10110201110,[.raw 2 0x3dd7f57 33 0x373e053b0a3705340a2e3224041f041e0a1d0418061706140610551b0139020b04]⟩,⟨2,0x1afff6f4cb70e482e5de,0x110110200110,[.raw 2 0x35d7fd7 42 0x2ac3e02c53b7d3301963202f72f02f72e192c0129182703f42404a6220baa0b06d219013d0132013106]⟩,⟨2,0x60d3fab505d77fb3623ab4,0x121001010011,[.raw 2 0x377ddf5 33 0x13a02643b04a6387d3702ac347d33082a1128052703f424501f3218501408cc19]⟩,⟨2,0x3b33d5d5a9b57ee17ffd26,0x1001011020011,[.raw 2 0x1f75ff5 29 0x136020f3e0a3d0a3b0a3a143719340f2f0a2202210220060f460b3719]⟩,⟨2,0x8356851ccdf10165c0e12,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x139020a3e053d052f052e021f021e041d041808100a0b1915]⟩,⟨2,0x27f9ca5f77aeefdcf4564e,0x1001001211001,[.raw 2 0x1f7dd7d 42 0x13d013201310602ac3e02c53b7d3301963202f72f02f72e192c0129182703f42404a6220baa0b06d219]⟩,⟨2,0xd0eda5448e9b26dc00336,0x1021101010001,[.raw 2 0x1f5ddfd 31 0x5390a371432193105301e2f0f2b061d061802120411020d2819013e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16074.length) := [(0x2711e17ae3648845add4be,3,38),(0x865442dd5b71cabb7645a,3,40),(0x3db0793f0acf18bb6174ee,3,41),(0x153523904a6a41e6aed981c,11,17),(0xa18052bae0fec1dd836eb4,13,49),(0x47d856dae878787eb7b6a6,13,61),(0x979b9bab40c683feca608a,14,49),(0x26a203947a97dead89c138,15,52),(0x133a7ed70716716070b2cac,16,51),(0x62a56d5785cf9421a808ae,16,52),(0x474bab20d9a84305ac9dfa,16,61),(0x1377eae6896c85dd49d27e,17,39),(0x298f41256cc97ccee22aac,17,52),(0x3ff36cd9a5cf30743d0138,18,18),(0x1329dc520761cdd0c5c46c,18,24),(0x22777594a10c507f98b018,18,54),(0xa4160a31aab76a17124b50,18,61),(0x86829190d6c6f671adefa4,19,61),(0x51b00e3a089c4257ddd5dc,20,46),(0x215131a9fb901691d20b69a,20,62),(0x1cc9c4a4f923700d650efc,21,46),(0x8214502964789299345f76,22,54),(0xb25a31de5d64029579d62,22,62),(0x10527aa7859ca9fa4d4854c,24,52),(0x392850e854c8534852a64a,25,49),(0x154f9f933ae369c80c6bb72,25,54),(0x25eb7b1210de06fdaacd14,26,49),(0x2338e761d30a8d91bf7aba,27,62),(0x2310f53d106848b98c1a528,28,36),(0xf8b6f29d45ef3c632be3e0,29,29),(0x73ef32c29c1963eb149b20,29,30),(0x712954566f116e786dc66,29,39),(0x718c586bbe73cc033e9fe,29,40),(0x7369f61e179f6e654bea70,29,50),(0x828baf57600734c0a9b9b2,29,62),(0x3d2cebb232e8953b03cb10,30,51),(0x53161ddc541806b33aca4e,30,52),(0x39b9a8c32cdedb0958c8b2,31,55),(0xe3592cbf5d35cae7ab6c6,31,56),(0xa8370558d872e8324e55fe,31,60),(0x187d36cab0ca699443c0a6e,31,62),(0xfb5b62e5f34d21dff5882c,32,36),(0x59eb301bd8440ee98a706e,33,62),(0x9e04a2fa2cba8f667b06c,36,38),(0x144bd15028defdf58775f9,38,46),(0x6712b756182f3a0f6a04,39,39),(0x1c79cb54cfeb9bd1825cfb,39,46),(0xde8e08a7f9b289e16b852,39,52),(0x214efc4172f9a3088ae47,39,54),(0x8144a580c15f44cdc7f5,39,55),(0x19ed8117c4ed50dc63ccb4,39,60),(0x96f9a0fae1bfe4f8eb28,40,40),(0x1ac8bb77830ade80bf0029,40,47),(0xd7aaa2b13a38eec5b8756,40,49),(0x1ce7d6415d58980e4eeeea,40,54),(0xaac1879d8d754aafb3fe5,40,55),(0x14eb1957634c3a78c7e336,40,61),(0x3e7943952d2fa365a8b993,40,62),(0x2b6a53be975755bc8dcbe9,41,46),(0x96d93f33c23a66c84f5dd,42,51),(0xef17c788737ad14964171,42,62),(0x415cf683883b9684c968e5,43,43),(0xfc2d24603e86af8f7bfb8f,44,52)]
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
theorem conclusion : AffineWireTree.Solves t16074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16074

namespace W113Vega13.C00.N16075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x66d8abc,0x1000110121100,[.raw 2 0x1fd775f 8 0x134020704013a02]⟩,⟨2,0x7c1a78e,0x1020110101100,[.raw 2 0x1fd775f 33 0x643b04a6387d3702ac347d33082a1128052703f424501f3218501408cc19013a02]⟩,⟨2,0x5ce19d8,0x1020110100100,[.raw 2 0x1fd77df 29 0xf3e0a3b1e380a330a32142f0f2e01271424142202182317013a020304]⟩,⟨2,0x1f33c38,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xcbeada1,0x1001011020011,[.raw 2 0x1f75ff5 29 0x13602193d193b0a3a0a381437193405310f2f0a2204200610460b3719]⟩,⟨2,0x3ead265,0x1001010101112,[.raw 2 0x1f77757 27 0x53e053d053605341931192e01270a22061a06120a032d17012f02]⟩,⟨2,0x637e89,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,0x664259,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012d020304]⟩,⟨2,0x1146587,0x2101101111000,[.raw 2 0x375d57f 10 0x132020b020306013302]⟩,⟨2,0x45ec341,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x461697d,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x431a13d,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0xd206df,0x1010010000112,[.raw 2 0x1df7fd7 23 0x133020f3d052e0a24021f021e041d021c041806121e13]⟩,⟨2,0x1076202,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x3a28333,0x2101101010001,[.raw 2 0x375ddfd 8 0x13e020138020104]⟩,⟨2,0x2046b8,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x949a71,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16075.length) := [(0x1c6d0,0,0),(0x38c6a,0,1),(0x38baa,0,2),(0x38d05,0,3),(0x38d70,0,4),(0x38da8,0,5),(0x38c7d,0,6),(0x38df0,0,7),(0x38cf4,0,8),(0x38c42,0,9),(0x38c5d,0,10),(0x38d14,0,11),(0x38db2,0,12),(0x1c659,1,1),(0x38df8,1,2),(0x16531c539,1,3),(0x38c13,1,4),(0x38c43,1,5),(0x38d4f,1,6),(0x38bb6,1,7),(0x38dcc,1,8),(0x38d4b,1,9),(0x38e75,1,10),(0x38c7a,1,11),(0x38aad,1,12),(0x39b01b5,1,31),(0x77c7860e,1,36),(0x104fd1d,1,39),(0x5c38367e,1,46),(0x1bb37bf1,1,54),(0x3c548cab,1,60),(0xf0e6cbb7,1,62),(0x1c6dd,2,2),(0x38d05,2,3),(0x38db4,2,4),(0x38c58,2,5),(0x38dfd,2,6),(0x38cc8,2,7),(0x38c6c,2,8),(0x38d3e,2,9),(0x38cf9,2,10),(0x38bea,2,11),(0x38c7a,2,12),(0x1c678,3,3),(0x38d0a,3,4),(0x38ce3,3,5),(0x38ce1,3,6),(0x38cf5,3,7),(0x38cd8,3,8),(0x38cf9,3,9),(0x38cde,3,10),(0x38cee,3,11),(0x38ce7,3,12),(0xab502c7,3,22),(0x1593995a,3,26),(0xaa77eff5,3,43),(0x1719b28c,3,48),(0x2b497688,3,58),(0x1c600,4,4),(0x38d3a,4,5),(0x38c83,4,6),(0x38c00,4,7),(0x38d78,4,8),(0x38c72,4,9),(0x38deb,4,10),(0x38d48,4,11),(0x38b50,4,12),(0x1c6ba,5,5),(0x38c5b,5,6),(0x38d52,5,7),(0x38d00,5,8),(0x38cc4,5,9),(0x38c6b,5,10),(0x38cec,5,11),(0x38d82,5,12),(0x1c6a0,6,6),(0x38c15,6,7),(0x38cdb,6,8),(0x38d3d,6,9),(0x38d68,6,10),(0x38d0f,6,11),(0x38c3d,6,12),(0x1c641,7,7),(0x38dc2,7,8),(0x38cda,7,9),(0x38d9d,7,10),(0x38d72,7,11),(0x38c24,7,12),(0x1c611,8,8),(0x38d1e,8,9),(0x38b9f,8,10),(0x38d6e,8,11),(0x38f2c,8,12),(0x7dd7b0c,8,46),(0x1c6a1,9,9),(0x38d45,9,10),(0x38ce8,9,11),(0x38cc6,9,12),(0x1c5cb,10,10),(0x38d63,10,11),(0x38f47,10,12),(0x1c5c3,11,11),(0x38bd2,11,12),(0x3f2f5c7,11,39),(0x205237d2,11,49),(0xf65cc535,11,51),(0x8537bb19,11,52),(0x303d508,11,56),(0x7e20fbb0,11,61),(0x1c4a5,12,12),(0x5edc9,15,46),(0x1c4e5930,16,46),(0x163450d1,17,46),(0x1761a598,20,46),(0x7a6334a,23,46),(0x14f885,24,51),(0x1e2f5717,24,52),(0x171b2c87,24,56),(0x1664f38a,24,61),(0x1bee6e14,25,46),(0x691902,30,39),(0xb53910,30,46),(0x6e6099,31,39),(0x225addcb,31,61),(0xbd6f5568,34,56),(0x1967abc9,34,60),(0x3232494e,35,62),(0xe0326c,36,39),(0x58e5c49b,36,51),(0x91fc7e42,36,52),(0x2d64a602,36,55),(0x231dc204,36,57),(0x2a50c299,36,61),(0x9410f0,38,46),(0x1aac294,39,45),(0x5737554,39,52),(0x57725cc,39,56),(0x79904d,39,59),(0x32513759,43,46),(0x6fd6b5a,44,52),(0x1ad5ff7a,44,55),(0x187a0861,46,52),(0x38af009d,46,54),(0x37445fa4,49,56),(0x3cc38c7b,49,59),(0xa005f936,51,56),(0x241695b2,51,59),(0xb7149c5,51,61),(0x3882789f,52,52),(0xe558d18,52,54),(0x31069ed4,52,56),(0x42f27e0d,52,61),(0x4bdea187,54,56),(0x7bd562d,55,61),(0x90a3c6,56,56),(0x764c326d,56,61),(0x190335ab,56,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x627629,![1,0,-4,0,0,1,-1,3,1,0,-2,1,4]),(0x708d1,![12,-4,-36,0,-3,14,-15,32,5,1,-18,10,40]),(0x1b544a,![1,-14,6,0,-10,-2,1,-14,15,-1,23,-13,-40]),(84910,![16,-14,38,0,-31,-1,-16,-40,5,-1,12,39,-11]),(0x8cf12,![40,-29,-18,0,20,16,-20,3,-7,-21,-15,8,5]),(0x147f71,![14,-14,16,0,-18,14,-16,-19,14,-21,19,31,-40]),(0x5ea54,![14,-14,0,0,-6,3,-12,5,-15,10,-17,40,28])]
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
theorem conclusion : AffineWireTree.Solves t16075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16075

namespace W113Vega13.C00.N16076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xa5a39a5c258b09a037cbda,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0xd35f9038eaa88bfd02ba20,0x1000110121100,[.raw 2 0x1fd775f 8 0x134020704013a02]⟩,⟨2,0x35dacdf80e76807e64212,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012d02]⟩,⟨2,0xdaf57c5199eba570b809f4,0x1020110101100,[.raw 2 0x1fd775f 33 0x643b04a6387d3702ac347d33082a1128052703f424501f3218501408cc19013a02]⟩,⟨2,0x534a104c8cdfb9a70a876a,0x1001010101112,[.raw 2 0x1f77757 23 0x53c2331232e0127081a02190a1202110a033c13012f02]⟩,⟨2,0x6687946b8cc8bdafa40136,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13402013c012d012b06]⟩,⟨2,0x2029565a6d99c10fcea0b4,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x13302643c4b3a32374b351932192c032802271e20141e0a1c640301e119]⟩,⟨2,0x3ebf27b866aeb458392c68,0x1020010001111,[.raw 2 0x1ff7f55 34 0x131027d3c01af38193764351932192f322e01af2c0428052701266423781d02ac1b]⟩,⟨2,0x61d26e82740d58567c1140,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13302193c05391436052f052c01270620061214032d13]⟩,⟨2,0x9bbb341bc5588844818b52,0x2010010001111,[.raw 2 0x3df7f55 25 0x13102193c0a390a36053305320f2f052e0f2c0127020d2315]⟩,⟨2,0xf0e1dd7434e3f397d1f10,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0131012d06013202]⟩,⟨2,0x11613fdec864061d79fdb6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x48f2428c0fa74e3e06af8e,0x1110010000211,[.raw 2 0x15f7ff5 16 0x13c0133012d0601370136012c020308]⟩,⟨2,0x25133c6273999b43a77886,0x1110010001112,[.raw 2 0x15f7f57 16 0x13c0131012d060132012f012e020308]⟩,⟨2,0x18adcf5703fc57e7805bb6,0x110110001112,[.raw 2 0x35d7f57 23 0x43c013b013a013801330131012f022e021f0413013902]⟩,⟨2,0x701bc03fc8c82ccdbd6f34,0x110101010002,[.raw 2 0x35dddff 23 0x12f02053c2331232e0127081a02190a1202110a033c13]⟩,⟨2,0x438908940a7a5ec46c18ec,0x110110201110,[.raw 2 0x35d7f57 23 0xa3c053b053a0538052e0a22041f041e02101413013902]⟩,⟨2,0xcc0cecff6819760450df90,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x139020a3c053b053a0538052e0a22041f041e02101413]⟩,⟨2,0xfb8ce5cb191353d4e7fd4a,0x1001011020011,[.raw 2 0x1f75ff5 27 0x136020a3c033b013a06380137032f042e032d0222022102200b17]⟩,⟨2,0x4ce3c8928cde32de316d86,0x1001011021011,[.raw 2 0x1f75f75 27 0x136020304023c013b013a013801370133012f012d022c02220315]⟩,⟨2,0x5249c037c13f3e898eedea,0x1002011010011,[.raw 2 0x1ff5df5 10 0x13602013c0137012d06]⟩,⟨2,0xa83b4e3568345f4a2b2e8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0xace4b1d6bbfa7d85d99a8,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x34f0f19d7d624bf46208f2,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16076.length) := [(0x1ca7d2e25fc9bdf7c52d4d8,1,24),(0xb176709d756980a0a3080,1,38),(0x179c768efb74b6d69125c72,3,38),(0xc477451389618a7af53ac8,3,39),(0x289730a29a6161c2d8dab2,3,40),(0xbe721daa657126a57c6e2e,3,41),(0x1ae09602285c8412312668,3,42),(0x11419d8df6d7e5af5af47e,13,46),(0xfe20f2030da0dc46c107e2,13,51),(0xca7d837fd1e47727d77b7a,13,60),(0x2b3650976815dcbd841ca6c,14,35),(0x6ffe54f17ebd800d18aaa0,14,51),(0xe9a81d34617549867346f2,15,51),(0xd625772ceda9875ac92962,15,56),(0x1d6849566c03c8c7c750c84,15,60),(0xf3a0bbeaaaaf953a808bd4,16,46),(0x8f19425744936a141b2900,16,49),(0x33422dd128a7bc8e57a8278,16,51),(0x111426b2eb182a3c9ea2402,16,60),(0x12cd4d4aadce5c695c7dea,17,39),(0x12f6e619fd617f719925eac,17,60),(0x19b5f99e8d40dd30dd2e7e0,18,35),(0x4ba000136dee88ea492734,18,52),(0x167f9122b95c267594e9162,19,46),(0x16bd45195d656dc7ae08c9a,19,60),(0x1119cd3d8707e4d4947808e,21,46),(0x907b262d0b471220131bac,23,35),(0x198eb5e4795f03fa876824a,23,46),(0x1731d9d23e0fa05121ffe6,23,58),(0xbb44d9a4bef3396b031378,24,56),(0x6ed8610bf982efd1831ca,24,60),(0xb45c029a4aa3d938db7a88,25,46),(0x871a9806b1faf97eca1e0c,25,47),(0x2b16d60801bab33c4c34536,25,54),(0x3b76df72509fb9068b3bf76,26,49),(0x182ed004df7b919b9de5718,26,60),(0x21f898a8d8a1ebe450186fe,28,47),(0x6bbd42c38f09d4d909c268,29,29),(0x336b1d3779f968a70e5981a,29,47),(0xffecb863eda5eae5df6cbe,29,50),(0x10717d16e8600d38940a086,30,52),(0x150eeead86ed1167cda9860,30,55),(0x7ac7a7ad7518c944b6a73c,31,56),(0x2ab74d3708360fe2ed01872,31,58),(0x661342be60eb30c3a34b2e,32,50),(0x888416eaf409bfff17889e,32,52),(0x38525e297f48f5b9434aa,33,39),(0xbf5c0260aa41d60d0a80e0,33,46),(0x624fdda0b6ef929721c72f,38,46),(0x350d88ec8f7157802e8dbd,38,52),(0x12eb9c5a9dea254b0ef51,39,39),(0x28fef3eb7ba81190d3b65d,39,44),(0x6747fc275a5b63a6c4834d,39,45),(0x4f70739ac63edc9d0f4ce8,39,46),(0x3e0b4c26ee0b25f31d447,39,55),(0x44d5ee118e1cdf147f0de2,39,58),(0x33b95cd801b968175da19f,39,59),(0x2051ad210afd05f63ad2bd,39,60),(0xe070f70dc5d7d32b861ee,40,52),(0x45666158d869fe549d8942,40,56),(0x358915751c928d3575d9,40,59),(0x24349ee305bc4fa1fee0b,40,60),(0x52aed4a1f4b4907c28cce1,41,46),(0x8073c59ea83c3d2b9c7dbe9,44,52),(0x2911c37feadba64978a2038,51,56),(0x150190121f464198f5468eb,55,55),(0x1f3070dd531360b98928a53,55,59),(0x90769bdcb0fdcded1c57c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16076

namespace W113Vega13.C00.N16078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x43dc3,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,42125,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,0x18c61,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,39727,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,83365,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,21354,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,32298,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,25075,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,54934,0x1001210100110,[.raw 2 0x1f777d7 16 0x1370132012e020b02030a012f020304]⟩,⟨2,0x38698,0x120100101100,[.raw 2 0x37df75f 21 0x13602143514340f2b02210217021502140c0d2d11]⟩,⟨2,29174,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,61455,0x1021011010011,[.raw 2 0x1f75df5 21 0x143514340f2b02210217021502140c0d2d11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16078.length) := [(823,0,0),(1047,0,1),(1284,0,2),(1327,0,3),(1971,0,4),(1307,0,5),(938,0,6),(1275,0,7),(1572,0,8),(522,0,9),(772,0,10),(717,0,11),(1331,0,12),(806,1,1),(1000,1,2),(1247,1,3),(917,1,4),(1105,1,5),(1259,1,6),(1201,1,7),(1112,1,8),(1952,1,9),(1723,1,10),(1708,1,11),(1189,1,12),(0x4cf18,1,14),(30478,1,17),(0x8a78b,1,24),(0x4ab32,1,31),(2740,1,39),(829,2,2),(1237,2,3),(1498,2,4),(1431,2,5),(1290,2,6),(1195,2,7),(1122,2,8),(794,2,9),(655,2,10),(1088,2,11),(1627,2,12),(604,3,3),(1318,3,4),(1226,3,5),(1227,3,6),(1245,3,7),(1229,3,8),(1263,3,9),(1202,3,10),(1199,3,11),(1248,3,12),(0xa6db4,3,20),(0x8689a,3,21),(0x3575a,3,22),(0x41ef2,3,30),(62411,3,31),(0x106925,3,33),(85209,3,38),(0x1e0fc,3,40),(86721,3,42),(1437,4,4),(1284,4,5),(263,4,6),(1324,4,7),(1447,4,8),(72,4,9),(58,4,10),(671,4,11),(1980,4,12),(752,5,5),(1691,5,6),(1225,5,7),(1520,5,8),(648,5,9),(805,5,10),(740,5,11),(1112,5,12),(1421,6,6),(1081,6,7),(1846,6,8),(826,6,9),(1272,6,10),(533,6,11),(301,6,12),(0x4b003,6,55),(648,7,7),(1233,7,8),(1278,7,9),(1298,7,10),(1295,7,11),(1321,7,12),(97965,7,29),(0x8d615,7,49),(0x55772,7,54),(982,8,8),(369,8,9),(746,8,10),(165,8,11),(656,8,12),(1801,9,9),(3035,9,10),(3102,9,11),(1316,9,12),(1460,10,10),(2399,10,11),(789,10,12),(1450,11,11),(1844,11,12),(0xd1968,11,29),(0xb5a21,11,47),(0x43d4bb,11,49),(0x3398f,11,51),(0x591d8,11,54),(1146,12,12),(0x4227a,14,55),(0x38635,16,46),(97361,16,49),(1612,17,46),(24344,18,30),(0x8994a,18,35),(0x44759,18,44),(56258,18,53),(0x2c6e3,20,46),(0x1c52d,21,46),(0x18859,23,46),(25602,23,55),(0x8500d,24,36),(0x47da2,24,46),(81355,25,29),(92765,25,31),(0x1957d,25,55),(0x12031e,29,36),(1511,29,39),(0x32316,30,46),(44688,30,49),(0x19e3a,31,34),(72913,31,54),(66825,32,55),(1935,33,39),(0x11ef91,35,51),(0x38825,35,55),(0x18873,36,45),(0x104ae7,36,46),(0x1bb3a8,36,53),(0x2c973b,36,54),(84629,37,46),(40779,38,55),(41993,39,44),(5844,39,46),(51401,39,52),(7865,42,46),(30653,43,55),(0xe8e9c,44,54),(0x149a4d,45,54),(0xabcf0,45,55),(0xa2fed,46,50),(0x7cf7f,46,54),(17616,49,54),(0xa37b9,49,55),(0x148901,52,52),(0x391ba,53,55),(0xd6f46,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45550,![1,-3,-4,0,1,0,-2,3,2,1,3,-2,-3]),(390,![3,-1,2,0,-2,16,38,-5,29,-36,-25,-40,-21]),(27718,![1,-4,1,0,-1,1,0,1,-4,-2,1,-2,2]),(101,![17,1,1,0,40,-3,-30,2,3,-17,-27,-7,21]),(38850,![2,0,-3,0,1,-1,0,0,3,0,2,-3,-4]),(239,![22,-2,-33,0,5,-7,-5,4,27,-4,23,-28,-40]),(1672,![11,-21,14,0,19,10,-1,3,6,-40,-27,-25,6]),(75,![30,16,2,0,15,-15,-22,2,11,-11,-14,40,-6])]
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
theorem conclusion : AffineWireTree.Solves t16078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16078

namespace W113Vega13.C00.N16079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b252,0x1000100121100,[.raw 2 0x1fdf75f 8 0x134020135020b04]⟩,⟨2,0x376a3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012d020904]⟩,⟨2,21049,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013402]⟩,⟨2,50343,0x111011020011,[.raw 2 0x3575ff5 8 0x135020b04013402]⟩,⟨2,1022,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,33515,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,95077,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,14489,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,6125,0x1010010000112,[.raw 2 0x1df7fd7 19 0x133020a370536021f021d0218021702130f0f]⟩,⟨2,45725,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,71458,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1f468,0x110110201110,[.raw 2 0x35d7f57 14 0x136020702010601370133013206]⟩,⟨2,99121,0x1021011010011,[.raw 2 0x1f75df5 21 0x143514340f2b02210217021502140c0d2d11013602]⟩,⟨2,4345,0x120100101100,[.raw 2 0x37df75f 21 0x13602143514340f2b02210217021502140c0d2d11]⟩,⟨2,91464,0x110110201100,[.raw 2 0x35d7f5f 14 0x136020704013701330132020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16079.length) := [(2706,0,0),(6013,0,1),(5399,0,2),(5469,0,3),(5090,0,4),(5345,0,5),(6552,0,6),(5552,0,7),(5891,0,8),(5808,0,9),(5513,0,10),(5730,0,11),(5456,0,12),(2783,1,1),(5499,1,2),(5557,1,3),(5614,1,4),(5659,1,5),(5043,1,6),(5132,1,7),(5619,1,8),(5530,1,9),(6108,1,10),(0x60c02b,1,11),(4372,1,12),(0x446f3,1,24),(0x56500,1,31),(0x5cf1a,1,51),(0x218492,1,52),(2884,2,2),(5570,2,3),(5282,2,4),(5770,2,5),(6391,2,6),(5333,2,7),(5969,2,8),(5926,2,9),(4972,2,10),(5323,2,11),(5164,2,12),(2796,3,3),(5504,3,4),(5592,3,5),(5625,3,6),(5569,3,7),(5624,3,8),(5606,3,9),(5624,3,10),(5638,3,11),(5570,3,12),(0x104595,3,13),(43061,3,15),(0x31e27,3,21),(0x8732e,3,22),(0x2185f,3,23),(0x9280f,3,28),(0x1b260,3,31),(87386,3,37),(72905,3,38),(7019,3,42),(0x9d72a,3,53),(3039,4,4),(5345,4,5),(4950,4,6),(6621,4,7),(5158,4,8),(5546,4,9),(5917,4,10),(4764,4,11),(6751,4,12),(2690,5,5),(5249,5,6),(6145,5,7),(5229,5,8),(5248,5,9),(5954,5,10),(5124,5,11),(6320,5,12),(3111,6,6),(5200,6,7),(5355,6,8),(4534,6,9),(5045,6,10),(5000,6,11),(5822,6,12),(2610,7,7),(5702,7,8),(6169,7,9),(4635,7,10),(5382,7,11),(5511,7,12),(0xe741a,7,29),(0x7fa92,7,46),(0x3acf55,7,49),(0x1ac8be,7,54),(2557,8,8),(4791,8,9),(5958,8,10),(5552,8,11),(6282,8,12),(2385,9,9),(6267,9,10),(5182,9,11),(6471,9,12),(2175,9,39),(3035,10,10),(7539,10,11),(4125,10,12),(3720,11,11),(4360,11,12),(0x20c3ef,11,35),(0x14737f,11,49),(0x11f10a,11,51),(0xfb097,11,54),(2374,12,12),(12977,18,53),(0x510cf,24,35),(0x2af18,24,46),(0x19a56,24,54),(13253,24,55),(42323,29,29),(0x2a48f,29,31),(0x4da30,29,36),(13524,29,39),(0x245e7,29,43),(62961,30,46),(0x2a786,30,51),(73693,31,49),(0x1bf6e,31,52),(0xc6453,31,54),(32430,32,46),(0x27a15,34,45),(0x12cd74,34,53),(1608,34,55),(0x2024d1,35,36),(0xf1852,35,46),(29625,36,51),(0x1c514,36,52),(0x38c655,36,53),(0x1c3935,36,54),(0x1f05ba,36,55),(440,38,46),(188,39,39),(67087,39,45),(27405,39,53),(46620,39,54),(16276,39,55),(0xcbc2f,43,45),(0x1c90d3,43,46),(0x589b7,43,53),(88266,44,52),(0x9287d,45,46),(276,45,49),(69482,46,46),(83523,46,53),(0x2a609,46,54),(36983,46,55),(0x5b0b1,50,55),(0x67afc,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(188,![22,-3,24,0,-25,-5,40,-23,2,-15,-29,-5,2]),(496,![32,-6,-12,0,-2,-12,-7,-20,1,-24,29,40,-32]),(507,![13,19,23,0,-6,4,16,-37,-13,-4,-40,23,38]),(1983,![1,-27,-3,0,18,3,7,12,2,-3,-26,-40,23]),(0x2dd3e,![3,1,-4,0,1,-2,3,1,-3,3,1,0,0]),(1729,![1,-13,-13,0,22,20,11,-25,22,27,-29,10,-40]),(1058,![40,-22,5,0,12,-5,-21,-15,-12,-30,4,4,-14])]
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
theorem conclusion : AffineWireTree.Solves t16079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16079

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16079 : AffineWireTree.Solves t16079 goal := N16079.conclusion
theorem solve16078 : AffineWireTree.Solves t16078 goal := N16078.conclusion
theorem solve16077 : AffineWireTree.Solves t16077 goal := AffineWireTree.combine t16077 l16077 goal solve16078 solve16079
theorem solve16076 : AffineWireTree.Solves t16076 goal := N16076.conclusion
theorem solve16075 : AffineWireTree.Solves t16075 goal := N16075.conclusion
theorem solve16074 : AffineWireTree.Solves t16074 goal := N16074.conclusion
theorem solve16073 : AffineWireTree.Solves t16073 goal := AffineWireTree.combine t16073 l16073 goal solve16074 solve16075
theorem solve16072 : AffineWireTree.Solves t16072 goal := N16072.conclusion
theorem solve16071 : AffineWireTree.Solves t16071 goal := AffineWireTree.combine t16071 l16071 goal solve16072 solve16073
theorem solve16070 : AffineWireTree.Solves t16070 goal := AffineWireTree.combine t16070 l16070 goal solve16071 solve16076
theorem solve16069 : AffineWireTree.Solves t16069 goal := N16069.conclusion
theorem solve16068 : AffineWireTree.Solves t16068 goal := AffineWireTree.combine t16068 l16068 goal solve16069 solve16070
theorem solve16067 : AffineWireTree.Solves t16067 goal := N16067.conclusion
theorem solve16066 : AffineWireTree.Solves t16066 goal := AffineWireTree.combine t16066 l16066 goal solve16067 solve16068
theorem solve16065 : AffineWireTree.Solves t16065 goal := N16065.conclusion
theorem solve16064 : AffineWireTree.Solves t16064 goal := AffineWireTree.combine t16064 l16064 goal solve16065 solve16066
theorem solve16063 : AffineWireTree.Solves t16063 goal := N16063.conclusion
theorem solve16062 : AffineWireTree.Solves t16062 goal := N16062.conclusion
theorem solve16061 : AffineWireTree.Solves t16061 goal := N16061.conclusion
theorem solve16060 : AffineWireTree.Solves t16060 goal := AffineWireTree.combine t16060 l16060 goal solve16061 solve16062
theorem solve16059 : AffineWireTree.Solves t16059 goal := N16059.conclusion
theorem solve16058 : AffineWireTree.Solves t16058 goal := N16058.conclusion
theorem solve16057 : AffineWireTree.Solves t16057 goal := AffineWireTree.combine t16057 l16057 goal solve16058 solve16059
theorem solve16056 : AffineWireTree.Solves t16056 goal := AffineWireTree.combine t16056 l16056 goal solve16057 solve16060
theorem solve16055 : AffineWireTree.Solves t16055 goal := AffineWireTree.combine t16055 l16055 goal solve16056 solve16063
theorem solve16054 : AffineWireTree.Solves t16054 goal := AffineWireTree.combine t16054 l16054 goal solve16055 solve16064
theorem solve16053 : AffineWireTree.Solves t16053 goal := N16053.conclusion
theorem solve16052 : AffineWireTree.Solves t16052 goal := N16052.conclusion
theorem solve16051 : AffineWireTree.Solves t16051 goal := N16051.conclusion
theorem solve16050 : AffineWireTree.Solves t16050 goal := N16050.conclusion
theorem solve16049 : AffineWireTree.Solves t16049 goal := N16049.conclusion
theorem solve16048 : AffineWireTree.Solves t16048 goal := N16048.conclusion
theorem solve16047 : AffineWireTree.Solves t16047 goal := AffineWireTree.combine t16047 l16047 goal solve16048 solve16049
theorem solve16046 : AffineWireTree.Solves t16046 goal := AffineWireTree.combine t16046 l16046 goal solve16047 solve16050
theorem solve16045 : AffineWireTree.Solves t16045 goal := AffineWireTree.combine t16045 l16045 goal solve16046 solve16051
theorem solve16044 : AffineWireTree.Solves t16044 goal := AffineWireTree.combine t16044 l16044 goal solve16045 solve16052
theorem solve16043 : AffineWireTree.Solves t16043 goal := AffineWireTree.combine t16043 l16043 goal solve16044 solve16053
theorem solve16042 : AffineWireTree.Solves t16042 goal := N16042.conclusion
theorem solve16041 : AffineWireTree.Solves t16041 goal := N16041.conclusion
theorem solve16040 : AffineWireTree.Solves t16040 goal := N16040.conclusion
theorem solve16039 : AffineWireTree.Solves t16039 goal := N16039.conclusion
theorem solve16038 : AffineWireTree.Solves t16038 goal := N16038.conclusion
theorem solve16037 : AffineWireTree.Solves t16037 goal := AffineWireTree.combine t16037 l16037 goal solve16038 solve16039
theorem solve16036 : AffineWireTree.Solves t16036 goal := AffineWireTree.combine t16036 l16036 goal solve16037 solve16040
theorem solve16035 : AffineWireTree.Solves t16035 goal := AffineWireTree.combine t16035 l16035 goal solve16036 solve16041
theorem solve16034 : AffineWireTree.Solves t16034 goal := AffineWireTree.combine t16034 l16034 goal solve16035 solve16042
theorem solve16033 : AffineWireTree.Solves t16033 goal := AffineWireTree.combine t16033 l16033 goal solve16034 solve16043
theorem solve16032 : AffineWireTree.Solves t16032 goal := AffineWireTree.combine t16032 l16032 goal solve16033 solve16054
theorem solve16031 : AffineWireTree.Solves t16031 goal := AffineWireTree.combine t16031 l16031 goal solve16032 solve16077
theorem solve16030 : AffineWireTree.Solves t16030 goal := N16030.conclusion
theorem solve16029 : AffineWireTree.Solves t16029 goal := N16029.conclusion
theorem solve16028 : AffineWireTree.Solves t16028 goal := N16028.conclusion
theorem solve16027 : AffineWireTree.Solves t16027 goal := AffineWireTree.combine t16027 l16027 goal solve16028 solve16029
theorem solve16026 : AffineWireTree.Solves t16026 goal := AffineWireTree.combine t16026 l16026 goal solve16027 solve16030
theorem solve16025 : AffineWireTree.Solves t16025 goal := AffineWireTree.combine t16025 l16025 goal solve16026 solve16031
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
    have v16024 : Valid t16024 x := by
      refine push_valid 38 t16023 ⟨l16023, false⟩ x v16023 ?_
      change 0 ≤ evalLinear l16023 x
      rw [e16023]
      exact hpos 5255 (by decide)
    have e16024 : evalLinear l16024 x = signedMass w 4412 := eval_mask w 4412 l16024 (by decide +kernel)
    have v16025 : Valid t16025 x := by
      refine push_valid 38 t16024 ⟨l16024, false⟩ x v16024 ?_
      change 0 ≤ evalLinear l16024 x
      rw [e16024]
      exact hpos 4412 (by decide)
    exact solve16025 x (fun j => hw.nonneg _) (weights_mass w hw) v16025
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
