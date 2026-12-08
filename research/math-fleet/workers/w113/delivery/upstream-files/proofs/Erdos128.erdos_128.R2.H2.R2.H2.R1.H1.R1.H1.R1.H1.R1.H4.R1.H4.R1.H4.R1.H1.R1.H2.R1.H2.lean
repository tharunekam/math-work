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
def t16080 := AffineClosure.negative t16024 l16024
def l16080 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16081 := AffineClosure.positive t16080 l16080
def l16081 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16082 := AffineClosure.positive t16081 l16081
def l16082 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16083 := AffineClosure.positive t16082 l16082
def l16083 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16084 := AffineClosure.positive t16083 l16083
def l16084 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t16085 := AffineClosure.positive t16084 l16084
def t16086 := AffineClosure.negative t16084 l16084
def t16087 := AffineClosure.negative t16083 l16083
def l16087 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t16088 := AffineClosure.positive t16087 l16087
def t16089 := AffineClosure.negative t16087 l16087
def t16090 := AffineClosure.negative t16082 l16082
def t16091 := AffineClosure.negative t16081 l16081
def l16091 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t16092 := AffineClosure.positive t16091 l16091
def l16092 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16093 := AffineClosure.positive t16092 l16092
def t16094 := AffineClosure.negative t16092 l16092
def t16095 := AffineClosure.negative t16091 l16091
def l16095 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16096 := AffineClosure.positive t16095 l16095
def t16097 := AffineClosure.negative t16095 l16095
def l16097 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16098 := AffineClosure.positive t16097 l16097
def l16098 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16099 := AffineClosure.positive t16098 l16098
def l16099 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t16100 := AffineClosure.positive t16099 l16099
def t16101 := AffineClosure.negative t16099 l16099
def t16102 := AffineClosure.negative t16098 l16098
def t16103 := AffineClosure.negative t16097 l16097
def t16104 := AffineClosure.negative t16080 l16080
def l16104 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16105 := AffineClosure.positive t16104 l16104
def l16105 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,1]
def t16106 := AffineClosure.positive t16105 l16105
def l16106 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16107 := AffineClosure.positive t16106 l16106
def l16107 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t16108 := AffineClosure.positive t16107 l16107
def l16108 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16109 := AffineClosure.positive t16108 l16108
def l16109 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16110 := AffineClosure.positive t16109 l16109
def t16111 := AffineClosure.negative t16109 l16109
def t16112 := AffineClosure.negative t16108 l16108
def l16112 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16113 := AffineClosure.positive t16112 l16112
def t16114 := AffineClosure.negative t16112 l16112
def t16115 := AffineClosure.negative t16107 l16107
def l16115 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16116 := AffineClosure.positive t16115 l16115
def t16117 := AffineClosure.negative t16115 l16115
def t16118 := AffineClosure.negative t16106 l16106
def l16118 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16119 := AffineClosure.positive t16118 l16118
def t16120 := AffineClosure.negative t16118 l16118
def l16120 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16121 := AffineClosure.positive t16120 l16120
def t16122 := AffineClosure.negative t16120 l16120
def t16123 := AffineClosure.negative t16105 l16105
def l16123 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t16124 := AffineClosure.positive t16123 l16123
def l16124 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16125 := AffineClosure.positive t16124 l16124
def t16126 := AffineClosure.negative t16124 l16124
def t16127 := AffineClosure.negative t16123 l16123
def t16128 := AffineClosure.negative t16104 l16104
def l16128 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t16129 := AffineClosure.positive t16128 l16128
def l16129 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16130 := AffineClosure.positive t16129 l16129
def l16130 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t16131 := AffineClosure.positive t16130 l16130
def l16131 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t16132 := AffineClosure.positive t16131 l16131
def t16133 := AffineClosure.negative t16131 l16131
def t16134 := AffineClosure.negative t16130 l16130
def t16135 := AffineClosure.negative t16129 l16129
def t16136 := AffineClosure.negative t16128 l16128
def l16136 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t16137 := AffineClosure.positive t16136 l16136
def t16138 := AffineClosure.negative t16136 l16136
def l16138 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16139 := AffineClosure.positive t16138 l16138
def l16139 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16140 := AffineClosure.positive t16139 l16139
def t16141 := AffineClosure.negative t16139 l16139
def t16142 := AffineClosure.negative t16138 l16138
def l16142 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16143 := AffineClosure.positive t16142 l16142
def t16144 := AffineClosure.negative t16142 l16142
end W113Vega13.C00

namespace W113Vega13.C00.N16085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13b67fc4a18a78477daf88,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0x8aa214b9db610bea4c56c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a239c700f7043431897a0,0x1001001020011,[.raw 2 0x1f7dff5 23 0x13602053905380534052f0a22022004180210020f0a13]⟩,⟨2,0xd99a8aaf654f33a727306,0x110101011002,[.raw 2 0x35ddd7f 39 0x12f02030401fa3504bf334b3205ee2e042a06270196232819641828160182122811461008cc1b]⟩,⟨2,0x62b36b586e45ee14f5b28,0x110101021001,[.raw 2 0x35ddf7d 29 0x12f0203042d3923330f321e230a220420061e121804140410040d2317]⟩,⟨2,0xe0be10c5d64717a4031c,0x101001010021,[.raw 2 0x377ddfd 17 0x1390205310a2402200219041402100f0d]⟩,⟨2,0x15fa146b1a11705105329c,0x101001020011,[.raw 2 0x377dff5 19 0x139020531052f0220021902180214020f0a0f]⟩,⟨2,0x99dc849d47a3ba0fbe1d4,0x101002010011,[.raw 2 0x377fdf5 30 0x1390232384b334b326431192e322c04280627322428200a18141701af19]⟩,⟨2,0x1f7e8a0124806d5a91ed4,0x1000102110100,[.raw 2 0x1fdf5df 12 0x1320131012c060134020304]⟩,⟨2,0x36741783c11799dc3c048,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1320131012c020308013402]⟩,⟨2,0xb5d43c5e90b6ab1e452e6,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x8af4c9cbe1fcb8196728,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x9f7f4f43a6b9bf0eb371a,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x47c391c1497054397ca1a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0xde1ef17d743d33affde2,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xd4a3ab308a6f92bdd34a2,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0xaab1d9b97f8132133dd3e,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x60e9dce8f618bb34d5214,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16085.length) := [(0xdb32bc1cd77544edfb55c,13,46),(0xdbcce50d5047160a8e50,14,30),(0x26fa93f2711da9ab0afd8,15,18),(0x7f862629b47716da86c00,15,31),(0x1f8ab550875ad4522fa25c,15,49),(0x17b2a79502366a45bf4c96,15,51),(0x6820e3b0221a8e62db9d0,16,17),(0x484445f317acfc13bd81a4,16,18),(0xc25e9e9aca797c4739104,17,24),(0xf0186edb48054cc38e926,17,57),(0xb6c76cb76dc73306f8b54,18,25),(0x1499ddd4a3736b1128eaa8,18,32),(0x33370bb635c4399a01786e,18,50),(0x394a9743a7312e5cfa0b6a,18,54),(0xf896b4d49a3f6a53ba742,19,50),(0x682e745529618449b579a4,19,57),(0x1b1ab2a551f0ac68ae34ec,20,23),(0x3994bca6979c41175eac,20,39),(0x2e6372120cbbef6723d98c,20,46),(0x1d0981ed7259b496286cdc,22,36),(0x4f158fdb87e966dd6ec00,22,56),(0xea231c59001697c41d2cc,23,24),(0x18a68affc78008f3f9e13c,23,29),(0x68583b0b34dd36bc58134c,23,57),(0x1654eab4cdcc46ef5a386,24,38),(0x24825b525e6dd3cd0741a,24,39),(0x5ae481762840a7a2f012e,24,40),(0x229ba8dbc3aff38d815f6,24,42),(0xd630abcbd749c32134664,24,54),(0x5549f7f812962e4d608c,25,40),(0x2a188a4aae909787717e40,25,46),(0xd630abcbd749c32134664,25,57),(0x3477569eebb2828bc8682c,26,51),(0x16f13570c84ea171233912,27,51),(0x1fb81aa724722390b9c31c,27,56),(0xae0a9f6730635cb56b4a8,28,36),(0x102b6734574ecdf6592fb8,29,31),(0x3ca3ba7b3ce91c1392688,29,39),(0x18fc59a77f0db2adc95ce,30,39),(0xa20553f34bdf5558df0a8,31,32),(0x273876ce0f5dfa9aa6d294,31,55),(0x1329f5600bf5522aa84598,32,32),(0x63c52c36d7ff0780c07a2,32,44),(0x221e7f1d9f437be03d405c,32,46),(0xc549c01bb922f1013d978,34,40),(0x93922a1d5ed97907f8c34,34,42),(0x9206471d2dfc894ccb8ca,35,42),(0x95e90bd4eeaaa0ee9d610,36,38),(0x250677e58c0a5b2452b22,36,39),(0xc2a21e9842866a89ee06,36,40),(0x11e7f01cc6c9acf3e8e658,36,42),(0x74364aecdfec29ff046a0,38,44),(0x54713f092ddead1c7131b,38,46),(0x2aac2295e7c5fa27fcb3a,38,51),(0xac3040cbf21ad000f6b5,38,57),(0x26edf8171a1c5c46de4a,39,39),(0x382388533244cc0c9ee9f,39,50),(0xa1f1a347956458172ffa7,39,51),(0x5268ae9d259beba81bfdd,39,52),(0x37280ea918e2f84d44324,39,54),(0x1792e86f396c58071e45e,39,56),(0x6f99e9cbc0ba961487b3,40,40),(0x5ad173d26b341e64c14be,40,47),(0xc6ff61745bb2d002b2278,40,56),(0x226deb1fdfaa14ca56c49,41,46),(0x738677369be96e42d6fe1,41,47),(0x5d04a94c78f1d017d8ee2,41,51),(0x5eea881020437c22999f6,41,56),(0x31a1c0c655612d718c8de,42,49),(0x392d9dadfcf14302e88ce,42,51),(0x758611a6ac024e4c93ed9,42,57),(0x41d1a1cf29214afd78a052,43,46),(0x22667404b7ce0e9fda8b,46,54)]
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
theorem conclusion : AffineWireTree.Solves t16085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16085

namespace W113Vega13.C00.N16086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4c6eeddc116d2384a0d6,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0xe2e027b2ba0229e1d6,0x111012001011,[.raw 2 0x3577f75 12 0x13402030401320131012c06]⟩,⟨2,0xcbdb63599948fb1536e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902013702]⟩,⟨2,0x17b6940eedbafb7bd80a,0x110101011002,[.raw 2 0x35ddd7f 39 0x12f02030401fa3504bf334b3205ee2e042a06270196232819641828160182122811461008cc1b]⟩,⟨2,0x1f10da4cb7742657a5a0,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x136020139020b04]⟩,⟨2,0x116bce7baf3856ef5592,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x1360201390134012c020308]⟩,⟨2,0x199eac55207d68497bd0,0x1001001010012,[.raw 2 0x1f7ddf7 14 0x136020139012f012e020b02030a]⟩,⟨2,0x605245336b94ca81a06,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020f360531142e01271424041d0a18021206101e032315]⟩,⟨2,0x223fbdeb746ee9eb51e,0x1001210101110,[.raw 2 0x1f77757 25 0xf360531142e01271424041d0a18021206101e032315012f02]⟩,⟨2,0x11ee032e32cf5223e8a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0xea31279155918e7b56c,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013902]⟩,⟨2,0x2f0f95d95d5a0b7de0e,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x13b6c6ede030ff47b7e4,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x967fe9fe4bc408df5d6,0x1010010000112,[.raw 2 0x1df7fd7 25 0x133020a3405320a2f0a2e0a2c0a22021d021806123c031915]⟩,⟨2,0x1b14a3488295da30b714,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16086.length) := [(0x111bf454fd10d89eb5bf8,1,18),(0x24ec4cd572305b902460,1,39),(0x4512ed60c37d077fe1ec,3,38),(0x220172d685313e33afb6,3,40),(0xa1c7f454028f5cce7fc,4,40),(0x8226146ae15633da8d8c,11,15),(0xfbbc9499b2c7d0164cc,11,16),(0x84b072260d013371dee6,13,46),(0x58af21ba379ee19243f2,13,47),(0x6bacdd92d5fc162357b4,14,36),(0x1ec4c7206ff68be26348,14,54),(0x494fd9649243fe88580,15,18),(0xcc61424e959311d8704,15,44),(0xb15076e7f03ad459f32,15,49),(0x5f894e9175c3360525b6,15,51),(0x23199cc2dbc4ae190010,16,18),(0x2bf4a86fd6ff1c63b0c0,16,34),(0x2ba545f1d1c17390ad8,16,47),(0x100a3b02db3280e5b9de,16,49),(0x63b3d495cd0b4bfc3bc2,16,51),(0x61b5c6ead22de8f76546,17,44),(0xcc843bf1904f41119636,17,54),(0x12271ee9198654a873cd4,18,34),(0x6b811cb95672b18ac874,18,54),(0x4d5c4625b46a24a76c98,20,46),(0xc933bf7627523c11ac4,20,56),(0x34fe817b807070d6f704,22,35),(0x1fde29e4785edef68fa8,22,36),(0x521658b8829d2aad1c22,22,44),(0x68a300296258952b748a,22,56),(0xd140668f92881876f8,23,24),(0x27ded314d0b47338c8b8,24,24),(0x1170623e7d2794f887c4,24,25),(0x1187c6f183cffd2cafe0,24,28),(0x1c0ad8fee68782d298c8,24,29),(0xf55f080b2b27ef6fcc0,24,43),(0x3019d51d436b7bde92,24,46),(0x38f79feef97f8c88ec66,24,50),(0x8c27af4bc142ff9b2438,24,52),(0x91b5503d47bbbf873c4,24,56),(0x77181f71e0b34b28849e,25,46),(0x706febdcc2caa57fb9ea,25,47),(0x2d9fd6397a2700f3e214,25,48),(0xb65a848dd02ad548abe,25,51),(0x84bd795fb77c6c745854,25,52),(0x34891e0a1e176723e056,26,49),(0x195a89c0184e2c2450b8,26,51),(0x103ee95511e245f0d0edc,28,36),(0x33121a54ff133dc18af0,29,31),(0x87d09b814e9d5e770a,29,39),(0x28372fc78b6c606313c6,29,44),(0x86fad89918cced3df74,29,46),(0x886f84045b83cd04af4c,29,56),(0x9a55991b8727103006,30,39),(0x10e8819192c5058e7970,30,46),(0x6f6e5a056a74a0acdc0,31,32),(0x58c8a03d534c12527b2c,31,34),(0x1e987121d9dda7d991a0,31,55),(0x40517f5f97f2f9da46,32,39),(0x6c5f7fad2ad80830b3c2,32,44),(0x1010d45212043dd3af0a,32,46),(0x1e7034e6c9abc02cd820,33,49),(0x9219054456d1099530,34,42),(0x834b72278944106d362,36,39),(0x89bee270685af876be0,38,46),(0x6d8c6c74a311c8a9639,40,47),(0x1795c2f3267d723e1a6,40,52),(0xfe9401222be7f3a6e1,40,54),(0x6ef50cde86aaad68a5f,40,55),(0x438d0d130ecba68f586,41,51),(0x2d2643d201129f51c581,44,55),(0x79028af975d0a4a8378,46,55),(0x5295aea7e47f6a7d3cca,52,52),(0x7aa53ff4006671f3fd32,52,56),(0x5ae12f480a8ae20ae58,53,53),(0x718497b98f1ef6868dbe,54,54),(0x2581e957fdaaa8317cb4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16086

namespace W113Vega13.C00.N16088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x167df369fce160f95658e,0x211011000011,[.raw 2 0x3d75ff5 12 0x1340201380131012c020308]⟩,⟨2,0x6350361dc9a88fb0813da,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0xdbe4021fd677d1832fbe,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1380131012c020308013402]⟩,⟨2,0x341e4c37ff76f7da063dc,0x2010010000111,[.raw 2 0x3df7fd5 26 0x133024b3932381936192c0128042714180a1714120a11019615]⟩,⟨2,0x7d038a3ad0a2d2faf28e2,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13302053905380a3405320420021c021802140a030f13]⟩,⟨2,0x1b9cb35ccaad25abce8fe,0x121011000011,[.raw 2 0x3775ff5 19 0x1340205380a3214310a220620021d02180f0f]⟩,⟨2,0x30aa9d2bd0bad9a01588e,0x1010010001112,[.raw 2 0x1df7f57 23 0x1310205380534052f0a2e0a2c021d021c021704121913]⟩,⟨2,0x28c2d950c364e3d649eec,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x1314c32f4ec97959c8e38,0x2100100111100,[.raw 2 0x37df55f 12 0x1380131012c020308012b02]⟩,⟨2,0x2fbde51a20330648b5958,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020b040132012f012e020308]⟩,⟨2,0x314a6b3f1228fbc4c1c2,0x1011010020011,[.raw 2 0x1d77ff5 25 0xf3905380a340f330532052b0a22021d08180f13012c020304]⟩,⟨2,0x2c8a3d6e8ab671447bf8a,0x2010010001111,[.raw 2 0x3df7f55 22 0x13102323832353232322c0228022701260a1301af11]⟩,⟨2,0x35c9d4f90ec8e1109f7e0,0x1000100111102,[.raw 2 0x1fdf55f 18 0x13801320231012f012e012c04030e013402]⟩,⟨2,0x163b6031c0155054fcc62,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x11a9f83b3cc64ca0cc6648,0x1001001020011,[.raw 2 0x1f7dff5 21 0x1360205390534052f052e022004180210020f0a11]⟩,⟨2,0xc3c8d0a516cf9dcfe320,0x110201010001,[.raw 2 0x35fddfd 29 0x12f0205390a381936192e01271424061f0c180614021206101e033219]⟩,⟨2,0x60bd10f18cac836f6c312,0x110201011001,[.raw 2 0x35fdd7d 38 0x12f02030401c83802f73602933304bf2e4b2c042a1f2705bc24781d1e19028e186410088119]⟩,⟨2,0x1ee7a459471de1ae5c08c,0x110001021011,[.raw 2 0x35fdf75 31 0x1390219384b33019630192e01c82c012a07290226141d0a1901be1803db17]⟩,⟨2,0x19ccfc4afcdc1062aeaa,0x2000101111100,[.raw 2 0x3fdd55f 16 0x1320131012c02030801380134013106]⟩,⟨2,0x721a430d5413f436548c,0x1110000020011,[.raw 2 0x15ffff5 25 0x13901380133060a360a34052e0620021f021e081802170f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16088.length) := [(0x9049ec5f727d634560b8,13,49),(0x42a98f91e7f26eec1783e,14,57),(0x8b6b05eb36f359c8bbcc2,15,49),(0x13f43eaba70c0479b414,16,16),(0xd3990cae28a7aed5d67c8,16,17),(0x92272a65d1b10d841f4c4,16,18),(0x93833a1947260d29ea642,16,49),(0x28e41cbe29bc8e9f3c9ea6,16,51),(0x580f8f6803b645893f2cc,17,24),(0xb6ea6b4d562bf56d1bed8,17,44),(0x1303e86d5766e727fdfde8,17,56),(0xda19b086e64f64c2e820a,18,56),(0x1318ab8be2922bd994dfc2,18,57),(0x16734178847f1c0b6de868,19,54),(0xf87854f31ed284432a7c,20,23),(0x1c0850072910b904ab5c8,20,31),(0x295b3697e209204a07d2,20,39),(0x3c44d4a81e6f4c8ccb886,21,46),(0x449b8abebb4589248bf4c,23,24),(0x12f37c941e266c4320160,23,29),(0xa5ce09e5e27d8dd9d99a6,23,46),(0x1f5c0c7b0a4b4cf22e2b0,24,31),(0xa403393f99fa5b3fe0b6,24,38),(0xd7f73434c2ca19f18b30,24,39),(0x28b3dca5d3100755b1df2,24,40),(0x1cbc45d34c4bdf5ace1bc,25,28),(0x6a2f31b095b5e52b78b68,25,29),(0x6459b4f926da432cbee38,25,54),(0x12d7a8a87f3f063469a8d2,26,49),(0x1268bac17261e4f820feba,26,54),(0x8f760f98d51b538e9fd00,28,30),(0x5213a96d56562cf3274cc,29,31),(0x583d8baa283ee4391d60,29,39),(0x857209c856696e3cca39e,29,54),(0x4eaedaec41880b0daf18,30,39),(0xf6b377ac2e662194ee84,31,38),(0x10f3a607b138552866da,31,41),(0x129457789b7a32c7b1b15c,31,55),(0x5f039011896eb0cad358c,32,32),(0x4cdd5122424a1b181060,32,40),(0x13dd05362fad3dd2c6d54,32,44),(0xa4de9b3a8936de30f136,33,44),(0x50e2d763e6673cbb90600,34,40),(0xfdffe5373e673f235bf4,35,40),(0x122f493a75e0b4198352,35,42),(0x3d42800ab97e8252b43a4,36,41),(0x4513f55e60bb2b7ed35dc,36,42),(0xca68df28c998ecaa9350,38,45),(0x374ef3fafd31afa4748ae,38,46),(0xe5f492f745c2549995b9,38,51),(0x189e4b26bb60821b45600,38,52),(0x6ead13cb5c3ccbbd931,39,39),(0x4688d0fcff6c8ed284e8,39,43),(0x1580bbf6e997ffd88620c,39,46),(0xa154030b394ca079062e,39,50),(0x4424bbd6edfa64003cd0,39,51),(0x1c635fd81061a153eb870,39,54),(0xb83f557776e0f19e295,40,40),(0x8445808e3cc5b4f838ad,40,46),(0x52e784d28a725aa660d85,40,47),(0x164182bc1771bdfcb6687,40,51),(0x12def03ffa14d8ee13900,40,52),(0x2eb9c57686a87e9bb8363,40,57),(0x4515439ad80e47e1c0da8,41,46),(0x563f0eced1d8f694c23,41,47),(0x1e0c7a4695e97e2286e6,41,51),(0x1070f825fd8b9234ae891,41,54),(0x171616ae699b9db398f97,42,46),(0x1fe53b43e6d1f2dbee06,42,51),(0x559172b60b27e968a791,42,56),(0x343ab0292279a9348d9ed,42,57),(0x1e58ada21df64fb3476688,43,52)]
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
theorem conclusion : AffineWireTree.Solves t16088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16088

namespace W113Vega13.C00.N16089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3ae5aefe8fbbe9a1844,0x211011000011,[.raw 2 0x3d75ff5 12 0x1340201380131012c020308]⟩,⟨2,0x3fe23c5a240e9d21f272,0x1001001010012,[.raw 2 0x1f7ddf7 29 0x13602193905340a311e2f0a2e14231e220220061f020f140b46031e19]⟩,⟨2,0x122e77b903465872dfa4,0x112011000011,[.raw 2 0x35f5ff5 23 0x134020a390a380a360a31052e0620021d02181e030f13]⟩,⟨2,0x50ffacf06fc8ca57b66,0x1002100111100,[.raw 2 0x1fdf55f 23 0xa390a380a360a31052e0620021d02181e030f13013402]⟩,⟨2,0x3ebf7f801629e944c74,0x1001001011012,[.raw 2 0x1f7dd77 31 0x136020304193905340a311e2f0a2e14231e220220061f020f140b0a031e19]⟩,⟨2,0x117eec0f68d18805fd9a,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1380131012c020308013402]⟩,⟨2,0x1862ca258bc1b7409f6,0x121011000011,[.raw 2 0x3775ff5 19 0x1340205380a3214310a220620021d02180f0f]⟩,⟨2,0x624c53fc850992c8cb0,0x121011001011,[.raw 2 0x3775f75 23 0x13402030405380f330a3205310a220620021d02180f11]⟩,⟨2,0x4401d4b8978503c1eba,0x2100100111100,[.raw 2 0x37df55f 12 0x1380131012c020308012b02]⟩,⟨2,0x8794f3eb43005694c1a,0x110201011001,[.raw 2 0x35fdd7d 21 0x12f0203040a390a36052e021e021d021804100f0f]⟩,⟨2,0x104f875f40e99ce66740,0x110101011002,[.raw 2 0x35ddd7f 28 0x12f020304323801c83301c82e012a04271e1a14192812141102c513]⟩,⟨2,0x926959acbf29b1fd358,0x110211000011,[.raw 2 0x35f5ff5 25 0x1340224040a390a380a360a31052e0620021d02181e030f13]⟩,⟨2,0x3e3c10350c56ea56a7e,0x1001010100112,[.raw 2 0x1f777d7 28 0x323801c83301c82e012a04271e1a14192812141102c513012f020304]⟩,⟨2,0x9b67db578d7e1d48558,0x1001210100110,[.raw 2 0x1f777d7 21 0xa390a36052e021e021d021804100f0f012f020304]⟩,⟨2,0x1148a0efa3af70cffa0,0x110110101102,[.raw 2 0x35d775f 29 0x193905340a311e2f0a2e14231e220220061f020f140b46031e19013602]⟩,⟨2,0x43848454bcfcda12612,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020a390a380a360a31052e0620021d02181e030f13]⟩,⟨2,0x2e3dc10fffa3c64123e,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x13302053805370f340a32052f0a2206200218021428031415]⟩,⟨2,0x8c661798879ee4d093c,0x2010010000111,[.raw 2 0x3df7fd5 27 0x13302193819360f350a2c012801270620061e0618061246034117]⟩,⟨2,0x14fe44a01d35f35d2cec,0x2010010001111,[.raw 2 0x3df7f55 22 0x13102323832353232322c0228022701260a1301af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16089.length) := [(0xf276c4f03bcc9f990cc,1,18),(0x1c3653c3e36f4f7f01b4,1,39),(0xfc0d478a107d6509550,3,40),(0x1f35fe4d074e593d910a,4,40),(0x3163f745bbcd38436884,13,46),(0x1f742c99cb614e54ae6e,13,49),(0x7413a273b1d34e146c4,13,52),(0x237a0d18533e8951f940,15,49),(0xe5d8a3bfa8dc0da24e0,16,18),(0xf21f122b90d7dd8939c,16,31),(0x1acbbbef9cfe4e2a4290,16,44),(0x8493ae3a877b25cfe134,16,49),(0x3e4a628d763c10877a0e,16,56),(0x1e1d7713e2c86d449722,16,57),(0xa518f59370a0f2306ec,17,44),(0x275ed703950f1b3addea,17,56),(0x1789350fb5265be48b0,18,34),(0x21e9d30237b58d38f080,19,44),(0x17f1f7fb19b6ed47c90c,19,56),(0x1090acc06a54d5c0c6ee,21,46),(0x14f5395e739464a1c63e,22,45),(0xdfd7012c45aae3d704c,23,24),(0x6aad93e67b56fd85fb8,23,32),(0x4babe8c8974b5e7ff64,24,24),(0x1cbdeab3ab6ed1b4f0a,24,39),(0x722b3e46b19e98c2b72,24,50),(0x3707da0e4a90e0aebdc4,24,57),(0x31a8a9c317f5181ce8c,25,29),(0x65fd9abb419d0798e258,25,46),(0x1eb4944f10abf6faf690,25,47),(0x2909d013c6e27f5ae06c,25,56),(0x9f11a9fc2e95050b746,26,49),(0x1a75844dd133a194d1e6,26,51),(0x105adcd7db7a76e3655c,27,49),(0x3f657e77846ddadcb0b0,28,36),(0x4b783afaaf5a6f5f2694,29,31),(0x1c200ba2d607ac41720,29,40),(0x26ac497d011ccb679d0a,29,52),(0x1cfa8c2ae56ce0428d8e,29,54),(0x3e4806284d376a0ddcae,29,57),(0xa4f8cf4d648d1718ba0,30,31),(0xe0a2236eddcbf540510,30,32),(0xbb20b4cf0cfd1c669e,30,39),(0x158b3f0c693399fcad0,30,40),(0x6106f1ed05322d5f8934,30,57),(0xd5332460cc5131865ec,31,32),(0x8c7e0ac27689828d374,31,49),(0x1ef3d72b6dfbccc60aca,31,55),(0x4705d63768698279da,32,39),(0x73246515235a542e10,32,40),(0x2b073c280ce0cd206c4,32,44),(0x81ec217967e8c238a060,33,35),(0x3872b085a7b01bf920be,33,44),(0x54f5b9190a54a7931f2,33,45),(0x25d760b29595b51455b4,33,46),(0xb44f71f9e2c16e6c99e,34,40),(0x314fc7e600f671475c6,35,38),(0xfadb3731065e8ed51b0,35,42),(0x2ea2e07bfaaa14f4f56,36,38),(0x8ce341c64df448cdca,36,42),(0x4458b07655a1cd6147b,38,46),(0x6b33ae2d4417b552d0b,39,46),(0x9b3f92586b2de8a2f25,39,55),(0xe007da9b3bf7114c6b,40,47),(0x30dcfd45bbc7c5270bc,40,52),(0x27546a4df167b9c46c6,40,55),(0x72c6a1ab25995a67ba7,41,46),(0x7cd632aa263d82f2191,41,47),(0x8c14af7d5451aa47c0c,41,49),(0xe51c02b4c9ba2107c2,42,49),(0x28724aa87fc6e214a26,42,51),(0x19559022e642142a7566,43,52),(0x9c5d0f0f83a853929914,53,56)]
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
theorem conclusion : AffineWireTree.Solves t16089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16089

namespace W113Vega13.C00.N16090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x717776b1b3d61cfc92540,0x111201010001,[.raw 2 0x357ddfd 10 0x12f0209040137020104]⟩,⟨2,0x2953ed1fb94d06b1cdaa8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013402]⟩,⟨2,0x418415e81fe521c9c3682,0x1001010101112,[.raw 2 0x1f77757 23 0x537053519311e2e01270a1a02160a120a033c13012f02]⟩,⟨2,0x63ef28be03991d21d1d0c,0x111021000011,[.raw 2 0x357dff5 8 0x134020137020404]⟩,⟨2,0x1b496b29549b8e45a561a,0x111011000012,[.raw 2 0x3575ff7 27 0x134020a370a360a310a2f052e1422022102200218021202110f17]⟩,⟨2,0x1263041fa0a71b32183c,0x110201010001,[.raw 2 0x35fddfd 23 0x12f0219370536052e01270a1d081a021802100a031e13]⟩,⟨2,0x882f6fbb75efb3b02f416,0x1001012000011,[.raw 2 0x1f77ff5 26 0x1370136013406012a012901280127012614214620141a01af11]⟩,⟨2,0x37fb88d223add6dc5c9fa,0x2001001010011,[.raw 2 0x3f7ddf5 29 0x13602643719314b30192f03280127012632221e201e1001c80b01c817]⟩,⟨2,0x3d5102cc56a71b149e6e4,0x1001001010012,[.raw 2 0x1f7ddf7 31 0x1360219370a340f3105300f2f0f2e14220420041f081c0218020f280b231b]⟩,⟨2,0x5f48324d2c6c95bcf3ed2,0x110201011001,[.raw 2 0x35fdd7d 32 0x12f0203044b373236193532331932642e192c01290427281d28181e1001af19]⟩,⟨2,0x4183e373de96dfa6effc,0x2001001011011,[.raw 2 0x3f7dd75 30 0x1360203043237193519344b334b2f192c032702260196220a18320b6417]⟩,⟨2,0x2c7df9d00b3dc37a46582,0x1000102111100,[.raw 2 0x1fdf55f 21 0xa3705360532053102210420021902110f11013402]⟩,⟨2,0x4a6971f86f3c83f224db6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x1dd50132abf63b03c5bf0,0x1001210101100,[.raw 2 0x1f7775f 10 0x137020904012f020104]⟩,⟨2,0x425b319d29ea5d95547e0,0x1000120101100,[.raw 2 0x1fdf75f 8 0x137020134020404]⟩,⟨2,0x17519c0da2e49224f10b8,0x1000102110100,[.raw 2 0x1fdf5df 25 0xa3705360f330f320a2c022104200219021119130134020304]⟩,⟨2,0x436d6d3d54dd8841c0ec,0x1110010000211,[.raw 2 0x15f7ff5 25 0x133020b040a370a360534052e0620021d02180a090a030a13]⟩,⟨2,0x2c3903537abe18e7dee6e,0x1001011000012,[.raw 2 0x1f75ff7 29 0x13701360134060a310a2f052e142202210220021c021802110a0b0f15]⟩,⟨2,0x545818fa27a61f0ada186,0x1110010000112,[.raw 2 0x15f7fd7 14 0x133020b040132012f012e040308]⟩,⟨2,0x2c32c5751c3ead5694104,0x1001010200011,[.raw 2 0x1f77ff5 28 0x13701360134022208012a012901280127012614214620141a01af11]⟩,⟨2,0x85428361c379a9a5c26da,0x1001010100012,[.raw 2 0x1f777f7 29 0x1370136013402220805340a310f2f052e02210220021804110a030f13]⟩,⟨2,0x3a42986956768a288de2,0x1001010101012,[.raw 2 0x1f77777 29 0x13701360134022202030a05330f2f052e0221022002180211020e0f11]⟩,⟨2,0x1508f4842358694a861ee,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x23560dac1b003cc6d3a26,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x4c25b9a6f3a17aa1258d6,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0xa26fb3d5f8178839e48a,0x11001210011,[.raw 2 0x3d7ddf5 23 0xa3705360534053114230220061d021805110137020b04]⟩,⟨2,0xb1459ac4df58bb96a880,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩,⟨2,0x1d7b6ce20b545d4f9a6f2,0x10112100100,[.raw 2 0x3dd77df 23 0xf3705360a3405330a230420041d021805110135020304]⟩,⟨2,0xc68fb801c91dcad6d834,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16090.length) := [(0x5b48551335bfffc3ba7c4,3,40),(0x131679cb3d08caf5df484,3,41),(0x2e7fbccdd0a1bce7494f4,13,14),(0x5923b001e3326c9b0b0f8,14,45),(0x14bee9025d6e48ecd9dc66,14,49),(0x456137570655a372caa5c,15,15),(0x13640e4f5159e0f056a21a,15,55),(0x5d3d008f17c6eeb4de3a4,16,16),(0x14ceec2c5ab334f1dfdec,16,17),(0x7f2dc265aeb27f1aa3028,16,49),(0x1c2003d857d9882d5cb08,17,24),(0x184beb9e9e002fb0359758,17,53),(0x4c3b4b53b0956280915ec,18,24),(0x1fe0f2e4fc2cf3053be8,18,29),(0x61b853d4bf4e83a6bfa84,19,53),(0x41bd7164da2bd7cfc8ab4,20,24),(0x1ce7133f809856d21ea8fa,20,55),(0x8667f18ffe84deeb230f6,21,46),(0x7827cdfecffea41f456b0,21,52),(0x71564378f369070dda08,22,49),(0x6364929603b187f55611c,22,55),(0x68861f51600e94dbaf2ec,23,24),(0x35c32d6ccc3525f7a79fc,23,29),(0x6ff5288e339fe1b241298,24,25),(0x2a1551d6bcf4da7cccc5c,24,32),(0xaff09f69113cae5035d6,24,39),(0x5df08baaf7c190865139c,26,26),(0x84b6e5897cb2278055d6c,26,49),(0xadc9b56b9c2d221a956ac,27,29),(0x3cf4adb817f459cb8384c,28,32),(0x5358171d91688f8b8f238,29,31),(0x86863ed60310708731c04,29,32),(0x54388d4d6f4fc68cb6c0,29,39),(0xcda10c117b418e38cfe,29,42),(0x5e83e23c8b0d049c47e0,30,39),(0x5abe4fbf0adb8aa7f5e70,31,48),(0xbc2cd293ff7e24b0fd00,31,49),(0x5b1b7b72c3fd0560edd74,32,32),(0x1015e686ee00bb47fbf58,32,39),(0xc5b75363eb6fd7f84d7a,32,42),(0x7176a2d072a5128dd054e,34,40),(0x2d86c354cd232a5929b2c,34,42),(0xbdd2cf4fc9ad6b6016d8,35,38),(0x1c361050bc6b2ed3b20a2,35,40),(0x2ce1fe8102cebea2e5f0e,35,42),(0x330010cc7228e2dd7f54c,38,46),(0xbaa1ef3d10803c7550ac,38,54),(0x4663ec23122519c08ed94,38,55),(0x8633f13d4e8aa40eec7,39,39),(0x57605ed018214db1b72e,39,44),(0x1e65ea121354ee0b5be91,39,46),(0x1f4073d8abdf741dbdaa6,39,52),(0x319d236983f412c45c40e,39,54),(0x35c3fe9434cf43cb3c01f,40,47),(0xc927fedbe28c5a9f3252,40,49),(0x4f38a3efe109c34f77dcb,40,52),(0x399e892046bc386ec746d,40,54),(0x3b1bdd775a0d4ff2cdc6c,41,46),(0x33c641cd7638d1816984c,41,54),(0x20a7956bf8ee055e85084,41,55),(0x105b1b333db50c215db04,42,49),(0x265b7d337641a88155dc,42,51),(0xfaddab0c351362f96f83,42,54)]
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
theorem conclusion : AffineWireTree.Solves t16090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16090

namespace W113Vega13.C00.N16093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x67de5e1620fbf7c9a58fb4,0x11021000011,[.raw 2 0x3d7dff5 25 0x13802053705350531052c14240a23081802101e0b0a031415]⟩,⟨2,0x14202f1e0efc8da32c5c604,0x11012000011,[.raw 2 0x3d77ff5 25 0x138020537053505320a310a2c14240a230811021014031915]⟩,⟨2,0x42103a65321c67c679db78,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360132013106013502]⟩,⟨2,0xd2c35ae52e6f75cdcbbc24,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x2dd93c711df8a529e11d8a,0x1010010000112,[.raw 2 0x1df7fd7 25 0x133020a38053705360a2e0f2c0a22061d02180c123c032315]⟩,⟨2,0xa1089eb969c257802fa14c,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a3505324131462e02270a23101a0418161202101e037817]⟩,⟨2,0x955389b7f5b145fe4b261e,0x110101011002,[.raw 2 0x35ddd7f 39 0x12f02030401fa3504bf334b3205ee2e042a06270196232819641828160182122811461008cc1b]⟩,⟨2,0x14454348fcf0ee5947f14c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x1bd79546a28c67dcd7aeaa,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201360132013106]⟩,⟨2,0x2def1b066134f9fc50fb84,0x2101001011011,[.raw 2 0x377dd75 12 0x13502030401360133013206]⟩,⟨2,0x2400d164e0e7770a6397a6,0x1101002010011,[.raw 2 0x177fdf5 16 0x135020138013601320131012c02030c]⟩,⟨2,0xd0b63a72fe41ec8bd775f2,0x1101001010012,[.raw 2 0x177ddf7 16 0x13502013601320131012f012e02030c]⟩,⟨2,0x45be2f82a0ac442ec07b08,0x1001010101112,[.raw 2 0x1f77757 27 0xa3505324131462e02270a23101a0418161202101e037817012f02]⟩,⟨2,0x7a56260e3417bf765e1c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x3e7e42a981089c90503a2a,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x2acd6e93dae2dcd4f3c32,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x3748e1b699e440a81ca6ea,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x24756caf1c58cf56106b20,0x110110201100,[.raw 2 0x35d7f5f 25 0x136021435233214310f2e142432230221061d02191e032815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16093.length) := [(0x5482259cb1881c0761980d8,1,14),(0x5dad5bc9ee4e09342856888,1,18),(0x1449553fef999333b0a466c,1,31),(0x18e0d3f6d9e9ffbb40273c,1,39),(0x3fe2e223d60371973b0154,1,42),(0x120d4d8a076ebd929abc30c,3,38),(0x852ab9af7947bfcb95ecb8,3,40),(0x1557b6023e66df58bea184,13,24),(0x3baa382b5684b2843d56ad4,13,46),(0x1170572f5395f1feb6f706a,13,55),(0x1524d91818a363c266d0aac,15,36),(0x113cfe645e91c2b6f007232,15,49),(0x751468e66a10efa1f4b084,15,51),(0x8ac3e019e923f8b12cbd2a,16,51),(0x1340f0b0b92098d3535b55c,16,54),(0x22557b1ae4a546714da2228,17,53),(0x1a5b004d96b2b771d57d89c,18,34),(0x11bc8832eb3ac74841ade80,18,50),(0x8d2f67ce9a85477b21b738,20,36),(0x1826e563b1fe1dca4f23c34,20,46),(0xb198fb2b3c2629d5a62c3c,21,49),(0x45dd046e0f64df17288983c,22,36),(0xcb1b6dbaa7a11396e637da,22,55),(0x3f8c3f1bfcf312b7b61bc,23,24),(0x5f02da809070d523215ce4,23,29),(0xf7e98a63c9f06587f0173a,23,49),(0xf312b07da355d9dda55d22,23,56),(0x6663f54cf0598b5b390958,24,24),(0xfeebd17c6ed61bd16aafc,24,25),(0x4f1e46a4f099acc67aecb0,24,27),(0x8660efbdb5d3909aa58928,24,29),(0xc403de80afac3134947dc,24,38),(0xa853e9dbb08b3b8efa4b0,24,39),(0x22300f186428247921288,24,41),(0x19edeb23375cf2bc44b91ac,25,46),(0xd4f550df1a0022f3a178ba,25,48),(0x8b5ca3f86cb10234793a8c,26,46),(0x12cbf1cee9385803ecf024,26,55),(0x2f48053054b59ce291faba,27,55),(0x186928125e7fc507d82affa,27,56),(0xe9b4d5dd6526af220ef9ac,29,31),(0xa6b5edda0cee673b4e72798,29,36),(0x2402b683f9e04fc7d3d258,29,39),(0x68c36d92740052da4c3f9c,29,44),(0x2d69f2c88b84ee14cf5bc40,29,55),(0x3ca835920be52e752aef04,30,49),(0x604e1ccef38c98b6bbb3f4,31,32),(0x1c4be8fbd47d050584c31a4,31,34),(0x1cee1532fa28b8fb01d7688,31,35),(0xdeec393ec4649a9c7295ae,31,51),(0x1ead7f3cd7477bb42951c6,32,39),(0x155bcdbaf1365727f4e5cce,32,44),(0x11e7e84685c8c7b47cf4442,32,46),(0x588bc3a2b4c446e9d259c6,33,51),(0x246f9111bbcc462c2916a8,34,40),(0x9f935c49d225ef81dd3a,34,42),(0x23083296927729986f254c,35,42),(0x69b3a0288747ef4464ddac0,35,46),(0x5f0a361b918150810d9acc,36,38),(0x35931429abfadc011c3f9c,36,40),(0x334e532badbe75cf47ec10,38,44),(0x2e6cbd97c4f406a8481d01,38,46),(0x7bdc4f74ace36bf4e152,38,53),(0x16ce33d81b6b7e5d9c23d3,38,56),(0x83bef4eb80c7b6b858bc1,39,46),(0x2c3070b1da7279b78c7524,39,56),(0x19297937afd58f45b4dac8,40,49),(0x3e80ac3fb8163ab280319c,40,55),(0x1d6547daddbf6ed40534,41,46),(0x22d3b76d3ed1d3a9fe1c5a,42,51),(0x12ec366aad839ed7bd1d371,49,49),(0x3566dd3a3633fff11fe7f17,50,50),(0x10d52adf5f36feebf9af4be,53,53),(0x12eff7f6de2e0dd572b6915,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16093

namespace W113Vega13.C00.N16094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b52457,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013802]⟩,⟨2,0x30e8068,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x2d4df05,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xad278a1,0x110101010002,[.raw 2 0x35dddff 32 0x12f0205380f35053278317d2e04270a230a221e1a021906182812320301dc1b]⟩,⟨2,0x48a107a,0x110101011002,[.raw 2 0x35ddd7f 36 0x12f0203045538693501f0330a3202c52e032a05271423142222192a181e16321204831b]⟩,⟨2,0x37596be,0x1001010101112,[.raw 2 0x1f77757 32 0x5380f35053278317d2e04270a230a221e1a021906182812320301dc1b012f02]⟩,⟨2,0xd2387ab,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201360132013106]⟩,⟨2,0x402f537,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013402]⟩,⟨2,0x1209c7,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,0x548dd8,0x2010110100100,[.raw 2 0x3dd77df 12 0x13601330132060135020304]⟩,⟨2,0x62ea30,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360132013106013502]⟩,⟨2,0x19ce7f6,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x7f9ac4c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x4a99371,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16094.length) := [(0xe05ea,0,0),(0x1c0b8f,0,1),(0x1c0d48,0,2),(0x1c0bd9,0,3),(0x1c0b91,0,4),(0x1c0a54,0,5),(0x1c0bb9,0,6),(0x1c0e17,0,7),(0x1c0c2f,0,8),(0x1c0da7,0,9),(0x1c0be9,0,10),(0x1c0b9d,0,11),(0x1c0841,0,12),(0xe02e1,1,1),(0x1c0acd,1,2),(0x1c0bb1,1,3),(0x1c0c79,1,4),(0x1c0c1c,1,5),(0x1c0b01,1,6),(0x1c10bd,1,7),(0x1c0e6d,1,8),(0x1c0769,1,9),(0x1c108d,1,10),(0x1c0a41,1,11),(0x1c06c5,1,12),(0x2c5c2ca5,1,17),(0x843b249f,1,18),(0xd53a98a,1,31),(0x7927387,1,39),(0x6d70c307,1,46),(0x5c869aea,1,49),(0xe0344,2,2),(0x1c0bd9,2,3),(0x1c0c56,2,4),(0x1c0ba7,2,5),(0x1c0aeb,2,6),(0x1c0875,2,7),(0x1c0fda,2,8),(0x1c0989,2,9),(0x1c0e61,2,10),(0x1c0987,2,11),(0x1c1020,2,12),(0xe05f7,3,3),(0x1c0bf3,3,4),(0x1c0bcf,3,5),(0x1c0bac,3,6),(0x1c0bc7,3,7),(0x1c0bc5,3,8),(0x1c0bb7,3,9),(0x1c0bbb,3,10),(0x1c0bcb,3,11),(0x1c0bbd,3,12),(0xcf4c169,3,13),(0x2ec5b5e,3,14),(0x10278105,3,15),(0x1572e22f,3,31),(0x1305e87,3,38),(0x36625b0,3,40),(0x1fd935f6,3,55),(0xe05b1,4,4),(0x1c0b87,4,5),(0x1c0c1e,4,6),(0x1c0aaf,4,7),(0x1c0bb5,4,8),(0x1c0c1c,4,9),(0x1c0ba0,4,10),(0x1c0c9a,4,11),(0x1c0c15,4,12),(0xe07c6,5,5),(0x1c0c91,5,6),(0x1c081a,5,7),(0x1c0907,5,8),(0x1c078a,5,9),(0x1c0b93,5,10),(0x1c0e99,5,11),(0x1c1138,5,12),(0xe0637,6,6),(0x1c0bba,6,7),(0x1c0b8c,6,8),(0x1c0b10,6,9),(0x1c0c46,6,10),(0x1c0aa6,6,11),(0x1c0cf8,6,12),(0xe02e7,7,7),(0x1c0f57,7,8),(0x1c10c0,7,9),(0x1c0b5e,7,10),(0x1c0a2e,7,11),(0x1c10a7,7,12),(0xe051a,8,8),(0x1c11a7,8,9),(0x1c0856,8,10),(0x1c0c68,8,11),(0x1c0646,8,12),(0xe0680,9,9),(0x1c10b6,9,10),(0x1c06ec,9,11),(0x1c04ae,9,12),(0xe033d,10,10),(0x1c0ce6,10,11),(0x1c0ce0,10,12),(0xe066e,11,11),(0x1c0f4a,11,12),(0x5aff95f0,11,55),(0xe044e,12,12),(0x5a0e881,13,49),(0xe4ae7a7,16,49),(0x1a64bee1,16,51),(0xc5fc237,16,55),(0x9fa42f3,17,53),(0xfd93c48,18,35),(0xe3941c7,18,55),(0xb007d,20,51),(0x2e791a2,24,25),(0x15d0a7fc,24,35),(0x422e0592,24,36),(0x28bcc554,24,46),(0x7711a,24,49),(0x1089d2b7,24,51),(0x2021c18,24,55),(0xb3f0707,25,49),(0x616d13e,25,50),(0x8d0335,27,53),(0x8ea553d,29,31),(0x6f4eba81,29,36),(0x27a4ea7,29,39),(0x4229eef2,29,46),(0x106ca897,29,52),(0x464b488b,29,55),(0x15a9dc33,30,51),(0x36faf935,31,35),(0x48e0484,31,55),(0x1f69e1dc,32,36),(0xdcf3df,32,39),(0x452bd07,32,52),(0x14c5bfcc,32,53),(0x1dc1096,33,52),(0xc7e73f3,34,46),(0x2f5cef8b,34,47),(0x18e35c0,35,39),(0xfb3ab1a6,35,46),(0x902f877,35,51),(0x2e09ef22,36,55),(0x6390ffe,39,46),(0x98af91,39,51),(0x2ed75c2,39,55),(0x88722ba,44,53),(0x4745c819,46,49),(0x7e7083b,46,51),(0x48804637,46,53),(0x9242da3d,46,55),(0xfffaa06,47,53),(0x8346b672,49,52),(0x44c4b1ad,49,55),(0xe96f430,50,50),(0x6a7d2ea0,50,52),(0x15b584e4,50,53),(0x26b022a0,51,51),(0x40fc784,52,55),(0xcf8b021,53,53),(0xaa365b8f,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x234689d,![3,-1,-3,0,0,4,-3,-4,-1,-4,1,2,2]),(0x38421,![20,-9,-38,0,12,-16,-11,5,36,14,8,-40,6]),(0x343773,![7,40,-3,0,-4,-9,1,-33,-4,33,-26,3,34]),(0x1914a9,![15,-37,-19,0,23,20,-9,2,-12,0,-9,-40,30]),(0x75a6c,![22,4,-20,0,3,-37,-12,10,40,37,7,-31,-23]),(0x147931,![3,-8,-10,0,4,-9,17,13,0,25,0,-40,-1]),(0x52d65,![10,-4,-33,0,-7,-16,-3,-33,40,-13,34,-8,19])]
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
theorem conclusion : AffineWireTree.Solves t16094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16094

namespace W113Vega13.C00.N16096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1bc10,0x112011000011,[.raw 2 0x35f5ff5 10 0x1340201380137012f06]⟩,⟨2,0x20e95,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,0x24522,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,17035,0x1001210101110,[.raw 2 0x1f77757 17 0xa370534021f0219041802100f0d012f02]⟩,⟨2,14778,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201360132013106]⟩,⟨2,0x1b6db,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,0x290b9,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013402]⟩,⟨2,17674,0x2010110100100,[.raw 2 0x3dd77df 12 0x13601330132060135020304]⟩,⟨2,63274,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360132013106013502]⟩,⟨2,40322,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380137012f06]⟩,⟨2,10826,0x210110101100,[.raw 2 0x3dd775f 6 0x13602013502]⟩,⟨2,7065,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa370a350f320a310a2f052e1e230221021d06190a031e17013602]⟩,⟨2,12044,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,54188,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,85070,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16096.length) := [(8282,0,0),(16526,0,1),(17007,0,2),(16897,0,3),(16693,0,4),(16949,0,5),(16781,0,6),(16993,0,7),(17063,0,8),(16603,0,9),(16936,0,10),(16433,0,11),(16566,0,12),(8352,1,1),(16896,1,2),(16751,1,3),(16497,1,4),(16987,1,5),(16625,1,6),(17046,1,7),(17019,1,8),(16629,1,9),(17123,1,10),(16959,1,11),(16318,1,12),(0xbd125,1,18),(60206,1,39),(50645,1,40),(0x61835,1,46),(0x22877e,1,51),(8338,2,2),(28642,2,3),(16945,2,4),(16668,2,5),(16696,2,6),(16703,2,7),(16594,2,8),(16854,2,9),(16672,2,10),(17007,2,11),(16846,2,12),(8388,3,3),(16885,3,4),(16765,3,5),(16770,3,6),(16753,3,7),(16749,3,8),(16776,3,9),(16736,3,10),(16753,3,11),(16770,3,12),(0x364ac,3,17),(0x4b23a,3,23),(0x10ed32,3,24),(84772,3,30),(6352,3,42),(0x18d1aa,3,44),(8203,4,4),(17093,4,5),(16804,4,6),(16998,4,7),(17216,4,8),(16086,4,9),(17446,4,10),(16711,4,11),(16073,4,12),(8266,5,5),(16883,5,6),(16564,5,7),(16451,5,8),(17219,5,9),(16282,5,10),(16719,5,11),(17389,5,12),(8296,6,6),(16914,6,7),(16901,6,8),(16782,6,9),(16865,6,10),(16708,6,11),(16739,6,12),(8229,7,7),(16462,7,8),(16911,7,9),(16544,7,10),(17007,7,11),(17151,7,12),(0x1d010,7,55),(8171,8,8),(17249,8,9),(16220,8,10),(16751,8,11),(17505,8,12),(7965,9,9),(17746,9,10),(17339,9,11),(15786,9,12),(7875,10,10),(16439,10,11),(17933,10,12),(8307,11,11),(16972,11,12),(0x13b71d,11,35),(7771,12,12),(0x1a436,13,46),(0x41889,13,49),(8534,13,51),(0x4ead9,14,35),(0x1a250,16,46),(1102,16,47),(0x3ff94,16,49),(0x4d0e7,16,51),(0xb5857,17,35),(88986,18,35),(59601,24,25),(8104,24,35),(30583,24,49),(0x3e565,25,46),(16587,25,49),(2349,25,50),(0x43d19,25,55),(0x538e1,29,36),(20077,29,39),(40155,29,52),(78397,30,46),(0x3fd86,30,49),(0x311b2,30,52),(0xd58bf,31,35),(0x5e9f5,31,49),(0x1f0ae0,32,36),(3397,32,39),(5390,33,39),(0x7e49b,34,44),(11485,35,38),(0x34187,35,44),(0x877bc,35,47),(0x3a3a57,35,52),(0x56bda,35,53),(0x3200af,35,56),(0x21b4b,36,43),(0x54bbb,36,46),(28259,36,50),(0x1f8c7a,36,55),(0x325379,36,56),(29804,39,46),(3791,39,49),(5783,39,53),(0x45bdc,43,53),(0x79830,45,55),(0x4816b,46,49),(0x2b90a,46,56),(0x1627f5,47,52),(0x127b05,49,52),(0x128ec2,49,56),(0x4631a,50,53),(0x9eb1f,50,56),(76508,51,52),(0x27d46,51,53),(41053,52,52),(0x1eac1,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(183,![29,-35,-40,0,25,11,-37,26,11,3,8,-23,2]),(1797,![40,5,-23,0,16,-9,5,-35,-17,-32,14,39,1]),(43321,![4,-4,-4,0,3,1,-1,0,1,-2,1,-4,1]),(936,![40,-39,-38,0,33,7,-5,0,10,-21,11,-40,11]),(1489,![25,19,-31,0,-14,-17,40,-21,-14,1,26,18,-3]),(2130,![7,13,-4,0,23,-18,2,-11,-22,32,-36,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t16096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16096

namespace W113Vega13.C00.N16100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x22fc0fc3894e0312d3dae,0x11012001011,[.raw 2 0x3d77f75 8 0x13b02012c020c04]⟩,⟨2,0x31839134cffbb80b1ead2,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1e3177fdcc2d4605cb926,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020304]⟩,⟨2,0x39cac73150aa559070c0,0x110110201100,[.raw 2 0x35d7f5f 27 0x13602053b053a1e38143537320f31052e3c2304210e1a02194117]⟩,⟨2,0x200986c8748a198d51284,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360132013106013502]⟩,⟨2,0x196000bd211094a34a024,0x120110101100,[.raw 2 0x37d775f 10 0x13602013a0132013106]⟩,⟨2,0xbd14bda0101174267a80,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201360132013106]⟩,⟨2,0x159e475cc835fb7b002fe,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x13a0132013106013602]⟩,⟨2,0x34c5a0e910550dcdcebc,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,0x1207c628e0a497c0df602,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0x11c6c2f6f186a4ac47e40,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013b02]⟩,⟨2,0x1860955eb9472d7f915e,0x110101010002,[.raw 2 0x35dddff 31 0x12f0205370f357d3101822e04271423201a021908182c120210280301eb19]⟩,⟨2,0x82083835a7329c91ce40,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x12b4068816f138092e6be,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9e265db7cf7e1a6aa60c,0x120101000011,[.raw 2 0x37ddff5 25 0x13802053b143a05330532143101261423142202200a181e15]⟩,⟨2,0x1f947fa6e4ab3182f8552,0x1010010000211,[.raw 2 0x1df7ff5 23 0x13302053b052e052c0220021d021804110a0b0a030f13]⟩,⟨2,0x1c3b61985eb3d30abaea,0x1001012111100,[.raw 2 0x1f7755f 28 0x7d3b643519327d3101962c0128012703260196233c18019615013802]⟩,⟨2,0x6f3eb807f545cedd9fec,0x1021010111100,[.raw 2 0x1f7755f 25 0x53b143a05330532143101261423142202200a181e15013802]⟩,⟨2,0xe4e8404138e224d9b7d0,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16100.length) := [(0x839c35603b7cdb940ed2,1,39),(0x305b0c4498602bfda8130,3,39),(0x2b9e77ce6fdf6f1861a44,13,59),(0x372c7a361bda8440a4f82,14,57),(0x6b162e7b280460c5b338,15,47),(0x40cfee47beebab46b88f2,15,51),(0x85bba23e5c079a5e24724,15,59),(0x141fb3545f8c0a9cc6be2,16,49),(0xac5fa1c666c42d3a6659c,17,53),(0x79ba9925fe19f27d4878,18,35),(0x32122ee3e6b9dc7cd827a,18,57),(0x13d35f3eadd4ad99052aa,19,51),(0x423ff04c05b58cd5a60,21,53),(0x26fe933e4608d8ea19c7c,22,36),(0x66330c829d613ed1eb38e,22,44),(0x18c838c08348d458cea40,23,35),(0x23767babe9cf7c6a979bc,23,51),(0x8db911b7e77fd682096c,24,24),(0x6bbf599cb6d68235f0f4,24,38),(0x75586da4f730697705bc,24,39),(0x58bbe62fc2942a6c47ac8,24,50),(0x120499c8a9dffdc9486b0,24,51),(0x43e8d6365aef7e417af9c,24,59),(0x1af78e78b7a2e14cc6114,25,35),(0x61c35de60982c9a1bd94c,25,46),(0x4eecd830cabb5f65866c,25,47),(0x52513bc856d0f0158b3a6,25,53),(0x8d13972e6a272b70361d0,26,35),(0x1229b7a839f9b92fa50868,28,36),(0x66eebc46255b8ac31988,28,44),(0x648fc80c2b5c60446c882,29,44),(0x6f9d6eaa34fa3c06dc5ea,29,59),(0xeafc810828eff60378464,31,35),(0xae06e97fb8348d0b9f12,31,49),(0x7e03260a7a618fc275c94,31,58),(0x1598ed9a4c139899557c2,31,59),(0xa39c178e9a6959a76b7e8,32,36),(0x138c45634135aedf44e0,32,40),(0xa13950ce6f48fdec424ae,32,44),(0x6f144e6795df395361b8,32,49),(0x12717f29dfdc964c11da2,32,54),(0x7a1b2da529e0a127e0c0a,33,51),(0x2cd06b4ce17782e09d9e2,33,56),(0x4eafef2dd6e68dbbc8b0,34,40),(0xdac3c510fac2fdbebeb4c,34,44),(0x9412266047f38bf048f0,35,40),(0x957ed5e27e311ea804f4,38,44),(0xeab6bf4ea2a87a31afe,38,49),(0x39c72bac08cddae9e925,38,59),(0x129e30ce9b13223967183,39,44),(0xc00a57a538ddc03f7052,39,46),(0x29480cce8664a11f3c0d,39,49),(0x83c2129ae8a402d98f0,39,53),(0x18b9528305c3122762fd,39,55),(0x148696eaf76856a84e31f,39,56),(0x132c9221ee9d94d85b7b,39,59),(0x1cd06529931c159562a4,40,49),(0xa6a556018be8590108d,40,57),(0x861b009c16a6da4ad97e,40,58),(0x4fbceb83d91b321d76c4,40,59),(0x7632c9517fd34fc1192d,41,51),(0xce747017b53d14931292,42,51),(0x5f99cef1b75d95b21b14,42,56),(0x561d66191eebf7f2f8f29,44,50),(0xacd8991560b522dc681e3,44,55),(0x104b53aa63b772c2c3f1aa,44,58),(0x2aebd1f02cf3cfaf3c6d6,49,49),(0x22ee76d667d3c4388f43a,50,50),(0x1cc1a3518fecbeca3ed8b,50,55),(0x40e76285e9ea83330bbb7,52,59),(0xee476b542cc60eb73b7e6,53,53),(0x17f4f3bab416fc2a0edec,54,54),(0x1409816a9512d546195114,59,59)]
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
theorem conclusion : AffineWireTree.Solves t16100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16100

namespace W113Vega13.C00.N16101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,34281,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020304013402]⟩,⟨2,0x318a4,0x211011000011,[.raw 2 0x3d75ff5 8 0x13402013b020304]⟩,⟨2,7719,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013b020304]⟩,⟨2,0x1a61a,0x211011001011,[.raw 2 0x3d75f75 8 0x134020304013b02]⟩,⟨2,43310,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13b020134020304]⟩,⟨2,0x2d3c3,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,11537,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,72566,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,41431,0x1020110100100,[.raw 2 0x1fd77df 12 0x1360133013206013a020304]⟩,⟨2,10705,0x110201010001,[.raw 2 0x35fddfd 17 0x12f020a370534021f0219041802100f0d]⟩,⟨2,38326,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201360132013106]⟩,⟨2,60825,0x1001010121110,[.raw 2 0x1f77757 8 0x139020304012f02]⟩,⟨2,13250,0x121001011011,[.raw 2 0x377dd75 12 0x13a02030401360133013206]⟩,⟨2,29378,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,60930,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,23389,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,56097,0x110110201100,[.raw 2 0x35d7f5f 27 0x13602053a0f380a351e320a31052e1e230221061a02190a032317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16101.length) := [(8130,0,0),(15363,0,1),(15021,0,2),(15626,0,3),(15897,0,4),(15958,0,5),(15161,0,6),(16053,0,7),(15753,0,8),(15344,0,9),(15871,0,10),(15399,0,11),(15270,0,12),(7929,1,1),(15810,1,2),(15697,1,3),(15458,1,4),(15583,1,5),(16114,1,6),(15366,1,7),(15674,1,8),(15851,1,9),(15634,1,10),(15648,1,11),(15873,1,12),(96120,1,54),(8292,2,2),(15673,2,3),(15466,2,4),(14965,2,5),(16312,2,6),(15604,2,7),(15554,2,8),(16029,2,9),(15682,2,10),(16220,2,11),(15593,2,12),(7819,3,3),(15661,3,4),(15678,3,5),(15673,3,6),(15661,3,7),(15673,3,8),(15690,3,9),(15633,3,10),(15677,3,11),(15684,3,12),(0x3eeca,3,46),(0xa20ec,3,52),(0x32ab42,3,58),(7889,4,4),(15693,4,5),(15354,4,6),(16068,4,7),(15720,4,8),(15555,4,9),(15826,4,10),(15672,4,11),(15293,4,12),(8096,5,5),(15365,5,6),(15786,5,7),(15806,5,8),(15523,5,9),(15721,5,10),(15221,5,11),(15744,5,12),(8057,6,6),(15214,6,7),(15524,6,8),(15905,6,9),(15402,6,10),(15754,6,11),(16111,6,12),(7716,7,7),(15577,7,8),(15249,7,9),(15560,7,10),(15982,7,11),(15705,7,12),(0x1c0587,7,35),(0x8a2ed,7,58),(7816,8,8),(15566,8,9),(15604,8,10),(15632,8,11),(15753,8,12),(7901,9,9),(15467,9,10),(15865,9,11),(16070,9,12),(0x89560,9,25),(7793,10,10),(15726,10,11),(15643,10,12),(7945,11,11),(15347,11,12),(0x2b3d68,11,56),(7989,12,12),(0x3fa5c,14,49),(0x1ea7a,15,51),(0x46efd,16,49),(0x1895b,16,51),(52167,16,56),(0x780c3,17,56),(0x1d3e3,18,51),(1267,18,56),(18319,19,51),(85243,22,49),(0x3b281,24,56),(0x207bd,25,46),(0xd7f1b,25,47),(0x8d27a,25,48),(0x53511,25,55),(0xae94c,29,56),(51090,30,46),(0x52266,31,56),(28449,32,40),(0x8e01b,32,44),(29688,32,45),(0x4b693,32,49),(0x2bd7a,32,51),(59914,32,54),(0x49fad,32,59),(0x4f158,33,51),(0xe3d68,34,49),(0x1af0b7,35,35),(0x84d51f,35,36),(0x1a878b,35,44),(0x2fd17,35,46),(0x2f137,35,47),(0x7d283,35,49),(0x181289,35,53),(0xaa8a4,35,59),(0x156277,36,51),(0x6f8d6,36,54),(19694,39,46),(51001,39,49),(10276,39,55),(11566,39,57),(37360,39,58),(7932,40,57),(17949,40,58),(5164,42,49),(0xcaf88,43,46),(0x27e120,44,55),(0x47efe,44,58),(0x1e19e2,45,58),(0x18a2b4,46,52),(0x16cbf4,47,56),(0xbce9a,49,56),(59408,49,59),(0x11c06d,50,53),(0x88fc2,51,59),(0x8a497,52,57),(0x43196,53,53),(73689,53,55),(53881,53,58),(0x540c5,54,56),(0x698b5,55,56),(0x6ac87,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2320,![13,1,9,0,14,5,-15,-40,-12,-21,-16,20,23]),(369,![32,-18,-40,0,16,27,-34,14,7,-21,8,-14,-14]),(939,![5,-24,31,0,25,-29,-18,22,-5,-8,7,40,-36]),(5541,![4,-1,-3,0,4,-4,3,0,-4,3,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t16101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16101

namespace W113Vega13.C00.N16102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9d4cc17866c819318b5fe,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404013402]⟩,⟨2,0xec6159fb803572843dedc,0x111021000011,[.raw 2 0x357dff5 8 0x13402013a020404]⟩,⟨2,0x556711421ed203fc50950,0x110201010001,[.raw 2 0x35fddfd 17 0x12f020a370534021f0219041802100f0d]⟩,⟨2,0x8d2834253b4c31d643dde,0x110101011002,[.raw 2 0x35ddd7f 33 0x12f020304693a553973356433053201cd2e042a0a230a22041828162212039519]⟩,⟨2,0xa8b2704cf31cbb35f3ca,0x110201011001,[.raw 2 0x35fdd7d 30 0x12f020304193a4b397d38193719351933322e012a012903273c1801af17]⟩,⟨2,0xdf436feb920b4f9f0734,0x1001010100112,[.raw 2 0x1f777d7 33 0x693a553973356433053201cd2e042a0a230a22041828162212039519012f020304]⟩,⟨2,0x134181e617c498be380ca8,0x1001010101112,[.raw 2 0x1f77757 23 0x53a053519311e2e01270a1a02160a120a033c13012f02]⟩,⟨2,0x4222c3119e61c10802082,0x2000110101100,[.raw 2 0x3fd775f 8 0x13a020135020a04]⟩,⟨2,0xe66fcedd904b8b7d35ca4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x14c5e9d9d3448bebb6853c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x44d20abacbf0461c59268,0x1000210100110,[.raw 2 0x1ff77d7 14 0x13a0139013806012f0209020306]⟩,⟨2,0xb78283cac3cfe594d232,0x1001210110100,[.raw 2 0x1f775df 33 0xf390a35233305320f2f0f2e192c012a012901260a22081d3018731b0138020304]⟩,⟨2,0x5a8ac1e3c56474f010698,0x1001010110102,[.raw 2 0x1f775df 25 0x5350a33142f0a2e1e23021a0c180212040e19130138020304]⟩,⟨2,0x4a2c614a943aa1d713672,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,0x262d6bc3a4f3e23f04e7e,0x210110101100,[.raw 2 0x3dd775f 6 0x13602013502]⟩,⟨2,0x4e4d9afd6e8162aef3d38,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x17ee812594b482102caa,0x110110201100,[.raw 2 0x35d7f5f 27 0x136020a380a3519320a31052e1e230221021d041a02190a031e17]⟩,⟨2,0x1073c26601fa63ed95912,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa380a3519320a31052e1e230221021d041a02190a031e17013602]⟩,⟨2,0x55156ea8255f3d2f4831a,0x1101001010012,[.raw 2 0x177ddf7 29 0x135020f3a05360a311e2f142e052b0a230220021c021804141e031919]⟩,⟨2,0x5c30092811c8c5639f040,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x226c2815b4840007a2790,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0x5efc2b31ea7e361bff3c6,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x5072700faea372bb686c4,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x1a790f916695dc9f46d1e,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x1bec8561cb9910a26bfc4,0x110121001001,[.raw 2 0x35ddf7d 12 0x13a0134012f020308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16102.length) := [(0x840913e108697208bafae,3,40),(0xbbf2a1704e8cf8d05090,4,40),(0xa495cd3ecdba84a3ba850,14,25),(0x96ecb6140eb30cd67cc84,14,30),(0x1c8ef1c5be2f4ce49b95a2,14,49),(0x15e77e23905f61c71f2428,14,53),(0x2111e681f70fcf7663a50,15,15),(0x65fd2231850949f76b20c,15,58),(0x4555cdf9ba26efd90f3c2,16,44),(0x47b03a7d80580d0add837c,16,49),(0xc3fcdd7bcacedae71560,16,53),(0xa664361d7c3fef202f68c,17,30),(0x23da22366cbdd30226fb96,17,53),(0xa5840f5af70c95f753aa,17,57),(0xe86cf781fbc87a88c2b0,18,32),(0x260523e35be02c83d3d7e,18,49),(0x1a67e225deb831814ebf0,18,57),(0x246126f688c1f02e592fc0,20,58),(0xc419edc6fd5893e3f366e,21,46),(0x46820839053ec7e860d26,21,52),(0x4c58630f6b0cbe89cb4a4,22,25),(0xe37f91008210764ff9fea,22,49),(0x30bd6506b2d45f43c372,22,58),(0x115bdc2f9d069192743f84,24,24),(0xdb99c7f350345c473c3bc,24,32),(0x1d3680091b2c1cbfea042,24,39),(0x2350f3de1d0fc2d2db9824,24,50),(0x174b3ae15f1ef07b3bd54,24,57),(0x17e8bead20363089ad30,25,38),(0xe38773f9e802081bb2e12,25,48),(0x7a9624c791578f1f17a608,26,35),(0x12958bfd4fd991e9140e8,26,53),(0x208f0a6197c0c881066216,26,58),(0xa49bb5ab58f976b28e3ec,27,52),(0x17b77d7f320b74ee37526e,27,56),(0x886034579de2903f0a770,29,32),(0x138a9058353ebce9c4dea,29,39),(0x542db39d26e107078b78,29,40),(0x17b7c5d11ca80079761ab6,29,50),(0x1d3559af0ecc769e17f304,29,56),(0xa93f3481e0e1d69d4a47c,30,32),(0x4e964b2f36e137f5196b4,31,32),(0x15691a7a5ba9b2e17648d0,31,35),(0xbe8a7b667efb89acb462,32,39),(0x131189559bf231d2f670,32,40),(0x6d474e2194a5409590ee,33,39),(0x37c616d2172eec837dbbc,33,56),(0xbddfb242e207e6067a80a,35,38),(0x30b2880861a6e401eef1e,35,40),(0x128e5c6fdfa31594f5d54,35,41),(0xbc219a34cb5c89019fc54,35,42),(0x147cd87a1e5bc31a55a29,38,46),(0xb1630afb05933003546a5,38,58),(0x19f010f415fffbc49423,39,39),(0x196b06b26fc007e751516,39,45),(0x3b9dea061d5053c5aef38,39,46),(0x26aaa8f4f28d246504ffb,39,52),(0x23129c4ce7d9971b36dd9,39,53),(0x2c7f04074412e342fe7ee,40,47),(0x86ef3fb96f3df921a78f,40,49),(0x2a218af4179e8920706b4,40,52),(0x30ee867edd78e6c472c1,41,46),(0xff5a47628df20efa53b0,41,58),(0x27d6d8366f3d849eb468b,42,51),(0x15c92b4cdaf155bd976f31,50,50),(0xfa2781ef08270caf664ad,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16102

namespace W113Vega13.C00.N16103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1227a457f808112ea3aec4,0x112011000011,[.raw 2 0x35f5ff5 21 0x1340205390537053505330a230220021d06180a11]⟩,⟨2,0x2f3629cc0e02d89ba7d73c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1f909cb344ee9c8c653400,0x110201010001,[.raw 2 0x35fddfd 17 0x12f020a370534021f0219041802100f0d]⟩,⟨2,0x287726069b84bc9b92178,0x110101010002,[.raw 2 0x35dddff 30 0x12f02143905370f3569316e2e04271423281a021908182412021001d719]⟩,⟨2,0x5393989356e0ba7902d86,0x110101011002,[.raw 2 0x35ddd7f 34 0x13902040419374b3501af3301c82e032a022764230a1a0a19281828120a1002de19]⟩,⟨2,0x15f7b043dd6d55a015c164,0x1001210110100,[.raw 2 0x1f775df 35 0x323501af3319324b304b2e01c82c022a082905263222281d01f01804bf190139020104]⟩,⟨2,0x35e677bc8e0dee98df5ca,0x1001010111102,[.raw 2 0x1f7755f 26 0x5f3928353733372f372e05265023481a2018061201a515013802]⟩,⟨2,0x8d1225af3de6a21585eb2,0x210110101100,[.raw 2 0x3dd775f 6 0x13602013502]⟩,⟨2,0xa3eba1976a4b97b5d59fa,0x1001210101100,[.raw 2 0x1f7775f 27 0x28390a35193305321e2e02270a232418061202105015012f020104]⟩,⟨2,0xb0a37c65e650f09d722d0,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5390537053505330a230220021d06180a11013402]⟩,⟨2,0x36881565c7044ae658f9e,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201360132013106]⟩,⟨2,0x12a4fe0338950630a9747a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,0xf33256093b688e4048592,0x1001010100112,[.raw 2 0x1f777d7 34 0x19374b3501af3301c82e032a022764230a1a0a19281828120a1002de190139020404]⟩,⟨2,0x527cf18d0cedfc911fe4c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x3dd5dc372d6d5a02a0a1e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8bec24cab11ee3c4daa4a,0x110110201100,[.raw 2 0x35d7f5f 25 0x1360205390537053505330a3214230221021d021a04191415]⟩,⟨2,0x7d3ebce171ae7d44e32c4,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x156bd2295594da4338c672,0x1101001010012,[.raw 2 0x177ddf7 29 0x135020f390a3605330f310f2f142e0a22062002190418041704141e19]⟩,⟨2,0x1a08fec06af4220cd5a9c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3d84f48ee30a52855eb4a,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x1b1fcbe98965d89a30be,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1320131012c020308013402]⟩,⟨2,0x9d2147225f76ef08cbd36,0x10110101102,[.raw 2 0x3dd775f 29 0xf390a3605330f310f2f142e0a22062002190418041704141e19013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16103.length) := [(0x1ad8e0f4078a9434067336,1,39),(0xaf9589c5a6b461bf7d3a,3,38),(0x2c4ddc32475cb14f095ec,4,40),(0x9b5750bb2fe7c41e7e358,13,13),(0x42a27e6f5ad818294ec86,13,52),(0x2cb22428f02e0030449d8,15,15),(0x1f55914621f8a68a5737f2,15,54),(0x9a7d5aa058168dad30e14,15,57),(0x14ae11c1261885b644b8c0,16,32),(0x8ae3bf11a3ed9714c20c0,16,33),(0x1fa6576ce8c699b63898a0,16,49),(0x1fbca7ebe3d67d59433f18,17,25),(0x23d63eca4749803707a7ec,18,32),(0x29b7827cefc18ba4cc2cc2,19,53),(0x5044777829d766b658e10,20,24),(0x38e8565dfd0be0c2a9c352,20,57),(0x1779c46f4c44e8b9ef8b0,21,25),(0x233d5cd83c99eec5dbe014,22,25),(0xea7e64bddd2f1fcfde6d4,23,32),(0x990fcb4ddf7cc802ddd18,24,24),(0x5c4d4f6a470ffb12e8eb6,24,38),(0x59d89292ce0acbe6ba0ac,24,39),(0x3997eb60016b75475d6e2,24,40),(0x8305457457a3e4998cd2ee,24,50),(0x43c2feb4a383bc635c5c0,25,28),(0x28e9dd184848265e796720,25,29),(0x136e9164e15c8183ac444,25,38),(0x1761bb1edb46a27d76d632,25,46),(0x57a5c3657f842ae4f3a424,26,51),(0x18d5c182ef5314a792910,26,57),(0x261a8e17be9ecc82c05d86,27,51),(0xdcdb1613ea56ca7421054,27,56),(0x318e1b8239f43ad495ad8,29,39),(0x42a27e6f5ad818294ec86,29,50),(0x58946452a85c854d5b4570,29,56),(0x33aebde024ab98e39a0e76,29,57),(0x11e98b4b7398afdd86c340,30,32),(0xf00cd4a95e33795c5f2,30,38),(0x354c8f96045d10c0420c,30,39),(0x4feac13ac0494408f4527c,30,46),(0x263162b6ebf6ad0d2317e4,31,32),(0xa59efc3ee3813ab51be9e4,31,35),(0x5413bfecaa6550341e912,31,51),(0x1b686d9d97559f3a54832,32,39),(0xa875931c94f17a0ed932,32,42),(0x2b27a6dbd2611b85ba9790,32,44),(0x7482455369a324ba39fdc,32,46),(0x1daf47bf51e87971e4b404,33,51),(0x83d91f70cf7fc184ae3030,33,57),(0xacbd17a0ea19cdb816dd0,35,40),(0x4cf72ded8b77cf79f7412,35,41),(0xb4b9c0c52eb619f3a2d46,35,42),(0x3e4bcda67e8f8ac6228be,38,46),(0x177d3fecc59bd29b85c51,38,52),(0x7dae337f919ce21ac468,38,57),(0x4d191dc734cfd2ca7bfc,39,39),(0x17dd036b9ab7a878566e,39,43),(0x144ef88265b96ea3053ac,39,46),(0x7ea01a5232efc655943c1,39,51),(0x28bcbacbd206a2c88db12,39,52),(0x42cc389c85b2a72f3b21b,40,49),(0x3e2692caccf0bfe2862f5,40,51),(0xc53dabb5427d6f4b24282,40,52),(0x3574ab59ee38f8457cc68,41,46),(0x6e2cb6af6ee93add4378,41,52),(0x9234e0ddf473b89fc72b8,41,57),(0x2c4b3da7daf7dfafa38e,42,44),(0xa1cd8c7f01016bd9642cc,42,51),(0x4596ab38dd59e9c7464ee,50,50),(0x24288e0f4ce7cf45c88de4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16103

namespace W113Vega13.C00.N16110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,11858,0x1001210100110,[.raw 2 0x1f777d7 16 0x1370132012e020b02030a012f020304]⟩,⟨2,0x2a5c7,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,94815,0x1001010120110,[.raw 2 0x1f777d7 8 0x13b02012f020304]⟩,⟨2,40774,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020304012f02]⟩,⟨2,0x20eb9,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013b020304]⟩,⟨2,0x215ff,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,47246,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,13144,0x1010010001112,[.raw 2 0x1df7f57 23 0x1310205360534052f052e0a2c0a22021d021806121413]⟩,⟨2,71876,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13a020135020b04]⟩,⟨2,66877,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013502]⟩,⟨2,9909,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,0x1f92b,0x10120101100,[.raw 2 0x3ddf75f 8 0x13502013a020b04]⟩,⟨2,69122,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16110.length) := [(603,0,0),(2127,0,1),(3126,0,2),(2232,0,3),(1427,0,4),(2578,0,5),(1984,0,6),(2678,0,7),(2607,0,8),(2254,0,9),(2282,0,10),(2773,0,11),(2334,0,12),(1024,1,1),(2308,1,2),(2286,1,3),(2301,1,4),(2418,1,5),(2304,1,6),(2251,1,7),(2327,1,8),(2298,1,9),(2103,1,10),(1909,1,11),(2238,1,12),(0xdb8b7,1,17),(85110,1,39),(0x14a18d,1,44),(0x10d918,1,56),(0x209471,1,58),(700,2,2),(2239,2,3),(3173,2,4),(2056,2,5),(2760,2,6),(1944,2,7),(1853,2,8),(2574,2,9),(1932,2,10),(1604,2,11),(2192,2,12),(1129,3,3),(2233,3,4),(2274,3,5),(2280,3,6),(2280,3,7),(2268,3,8),(2305,3,9),(2257,3,10),(2272,3,11),(2248,3,12),(0x19de6f,3,16),(0x76f0f,3,20),(0x5cdc1,3,25),(0x7b549,3,37),(5041,3,39),(34808,3,42),(0x10e383,3,46),(0x5b8cf,3,51),(0x51548a,3,54),(0x10ae77,3,55),(592,4,4),(2308,4,5),(1617,4,6),(2493,4,7),(2775,4,8),(1709,4,9),(2939,4,10),(3212,4,11),(2263,4,12),(1034,5,5),(2188,5,6),(2078,5,7),(2248,5,8),(2045,5,9),(2560,5,10),(2386,5,11),(2207,5,12),(837,6,6),(2236,6,7),(2643,6,8),(1632,6,9),(3000,6,10),(2873,6,11),(2218,6,12),(975,7,7),(2275,7,8),(1982,7,9),(2556,7,10),(2034,7,11),(2180,7,12),(963,8,8),(2696,8,9),(1783,8,10),(1988,8,11),(2294,8,12),(689,9,9),(3270,9,10),(2723,9,11),(2160,9,12),(0x25de55,9,58),(513,10,10),(1493,10,11),(2388,10,12),(276,11,11),(2248,11,12),(0x982f2,11,17),(0x60e65,11,29),(51571,11,49),(0x84172,11,54),(0x563e8,11,58),(1107,12,12),(0x106baf,12,58),(22484,13,46),(0x2abaa,17,57),(0x942ce,18,35),(7501,24,39),(59540,24,46),(0xd7c3c,29,35),(0x13a2d6,29,36),(0x20191,29,52),(0x3b475,29,55),(0x776d2,31,34),(0x4250b,31,35),(33576,31,55),(0x273190,34,36),(23804,34,39),(0x1f38ec,34,46),(0x46ef9,34,54),(0x1ae515,34,56),(0x24dd7a,35,36),(0x2d7062,35,46),(0x1fffaa,35,56),(0x18ebc9,35,58),(7339,36,39),(0x1e92c2,36,48),(0x1e0b3f,36,49),(0x22b0ae,36,50),(0xe6b55,36,56),(44874,39,44),(54956,39,46),(43558,39,55),(0x4d34f,44,51),(54599,45,49),(0xa0bc6,46,54),(0x20be1a,46,55),(0x36912,46,57),(0xeeb99,46,58),(0x8946b,46,59),(0xa4b3c,47,51),(0x1432b2,47,54),(0x35169,49,51),(0x6cfdf,49,56),(0xf0c07,51,57),(0x1441c3,52,54),(0x340eb,52,55),(90187,52,56),(0x823a3,54,55),(0x5f756,54,56),(0x75351,55,55),(0x7e4df,55,56),(0x342f4,56,57),(0x69b0e,57,58),(86308,57,59),(0x8b6e2,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68163,![1,-2,-4,0,-1,1,-4,3,3,2,0,0,-1]),(267,![40,9,-24,0,14,-22,-9,-26,1,-31,37,-3,-6]),(1464,![11,18,-9,0,5,-7,6,7,-15,14,-5,40,3]),(262,![23,-3,-29,0,38,1,28,-4,-19,26,-33,-40,1])]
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
theorem conclusion : AffineWireTree.Solves t16110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16110

namespace W113Vega13.C00.N16111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1cfb7378f0d625d2950bc8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0xd4187c02776d8178b876d6,0x110201010001,[.raw 2 0x35fddfd 14 0x12f0201370132012e020b04030a]⟩,⟨2,0x4158a3b6f99f63ba09a0e6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3e457330e9bf62164f0c7e,0x110201001011,[.raw 2 0x35fdf75 37 0x13b0201043238323719334b3204bf304b2e058a2c182901263222141d04b018140d0b911b]⟩,⟨2,0x2e4a58a34b8d4f1e1565ca,0x10120101100,[.raw 2 0x3ddf75f 8 0x13502013a020b04]⟩,⟨2,0x465c4a4fb463145faeef3a,0x110101200100,[.raw 2 0x35ddfdf 37 0x693b413846370f334632552e462c04270196230a222e201a1d061101c81b013a0222020306]⟩,⟨2,0x82fb0c3fde1d4bc3032120,0x110201001001,[.raw 2 0x35fdf7d 34 0x13b020191370a2e01872c0329052728223e1d5c1a1019421804130810080d02a21b]⟩,⟨2,0x1eed7d3192be6b534f14a4,0x110102101100,[.raw 2 0x35df75f 27 0x373b0a3305320f2e1e2c02270a231a200c16041102106917013a02]⟩,⟨2,0x1c10ea3c609560e4fefdf6,0x1001210101110,[.raw 2 0x1f77757 14 0x1370132012e020b04030a012f02]⟩,⟨2,0xda6bd857c038943378ef4c,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0x6f62317d0f5418a162017c,0x110120101100,[.raw 2 0x35df75f 8 0x135020b04013a02]⟩,⟨2,0x701526765c780754685054,0x110101000102,[.raw 2 0x35ddfdf 14 0x13b0130012c06013a0222020306]⟩,⟨2,0x31aa03ffae06638e5649f8,0x1001210110100,[.raw 2 0x1f775df 37 0x3238323719334b3204bf304b2e058a2c182901263222141d04b018140d0b911b013b020104]⟩,⟨2,0x2191100373379c99188084,0x1000210110110,[.raw 2 0x1ff75d7 16 0x13a0137012c022202030a013b020904]⟩,⟨2,0x2219cb9b583ab3709f5a52,0x1001010110102,[.raw 2 0x1f775df 31 0x233805360f32052f0f2e0620041d021c0c1a0619081802112d19013b020104]⟩,⟨2,0xade2960e80ee1bc3b03424,0x1001010210011,[.raw 2 0x1f77df5 29 0x13a022204373b0a3305320f2e1e2c02270a231a200c16041102106917]⟩,⟨2,0x39c35131a19db7c62429ac,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4169247fb5bbe57f89e61a,0x1010012000011,[.raw 2 0x1df7ff5 27 0x13b013a01370223080534052e052c0220021d0218041114030f11]⟩,⟨2,0x4b2ebaffc8f00e70a5baa6,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x5d761f88decdc1833cf8da,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0xe7f2dde5ee141e1233802,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x5f1959d9bb02cd3a089eec,0x1010010201110,[.raw 2 0x1df7f57 38 0x1370223020306373b0f382334053201872e01aa2c042828233222481d0e191a18421202cf1b]⟩,⟨2,0x75a02cb9a75e7a58ca11a4,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013502]⟩,⟨2,0xd343d969d24f3f12a12f2,0x110102001001,[.raw 2 0x35dff7d 25 0x13b020a3a05370536052c1423022004180211020e14010f15]⟩,⟨2,0xbde5d00be763856dccafc,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1320131012c020308013402]⟩,⟨2,0x64eabacbe9f8a2737b2c66,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16111.length) := [(0xcb72bc6dbac5cb94e77a68,1,39),(0xdbae2d07d41f34200bd644,3,39),(0x707f3e4832c2fe2ddb01e,11,39),(0x3c9bf8a9e234f3b38d9e2c,13,18),(0x24a54a48d3cce312233730,13,26),(0x125ad38d42f9b4746576ffa,13,46),(0x70cb3be16c6e1e78aa751a,13,57),(0x2eba7fb6e3bcc94557c786e,13,58),(0x9bc0bd778d732eaa427e7e,15,56),(0x9b9b7fcf514bb581cafc92,16,49),(0x81f45398f680ce944071f2,16,56),(0x3f3c218e3dd0123a519df4,17,17),(0x379e0632ecb8aa68c4bc58,17,32),(0x615d3d6c87d8c188576c4c,17,35),(0x273a47a599a60aed545c97e,17,44),(0x4eb7a1a1a2236ff4bafa40,19,29),(0x266a9bf77a2988283fca956,19,58),(0xc0d30e5ad6d30d4d339f94,20,55),(0x1a10d2f3ef94fdf11f9bd0,21,56),(0x654ce08229c7559cdb921c,22,56),(0xa769009b804365a7e3a508,22,57),(0xea2b8aa20577d0734ddf9c,22,58),(0x5a1de758a5f6474cd1e7b8,23,35),(0x9f4e2e3ed07185bc6c9718,24,24),(0x16ba17e105fc8f6c2daf72c,24,34),(0x35ec5c2ef5ad2be8a43488,24,39),(0x10303f89184a5e9681f08,24,40),(0x4856dc639c0528cc192466,24,53),(0x1ecc92c45a8976fb5adadde,24,54),(0xb5fa4a3ff8ac5304c4451e,25,56),(0x206613b815ed3da87d78344,27,55),(0x55950e8ca4c1fa451d13d0,28,55),(0x1b2de09cc1f4ee71638a1e8,29,31),(0x24dcb717bb406411cc3edc4,29,44),(0x8980875bb1ac547228ca5a,29,58),(0x1f159d46fcff609c0f575fa,29,59),(0x69ec26e3316aca99338e38,30,55),(0xb4501304e1944fbacaf55c,31,34),(0x69470969ab7753c8485346c,31,35),(0x604a7cf81d8e102d55f61e,31,55),(0x244cf9ca7c27b836ba0259e,31,56),(0x1ca1fbb858eb68e2cfef7be,31,59),(0x6d8a29a3ea678c307c0ca8,32,44),(0x37fbb111e9b46f166e50fe,32,55),(0x1399217f8a6f007ea930c54,33,55),(0x1ad143aeb38ecf759d50746,33,56),(0x962caa1ae7aac776b37100,33,59),(0x85f516d4d145cecebb7a36,35,42),(0x564ac0e5f0e76db5e2610,38,46),(0x4cafe2ba33831dde7fecce,38,59),(0x6697e3822b3002253ba1a0,39,44),(0x9f8ecbc73f5e4c01cf7e,39,46),(0x501793c20d73f99c47ef44,39,52),(0x49767d19487d5e0ced313c,39,55),(0x30e19678f78f9b7a76bc95,40,46),(0x8be9d1eb1111b5f6561e7,40,56),(0x39a6c70976bc6b41d9c656,40,59),(0x11183598f81223e583b5f7,41,56),(0xe793d0a3bee8ba2952fa0,41,59),(0x21c81dfe49d90cbab89c38,42,55),(0x15610b0384da2b052dcb340,46,52),(0x154ded23aad69095764a957,46,54),(0x58e0a18274e74f44a6332e,50,50),(0x842ac11df21a88e2b8c44f,53,53),(0x340721ffc48269be44303e4,53,54),(0x45541e771457535e715389b,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16111

namespace W113Vega13.C00.N16113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4f77b89f22c213b486d02008,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602013a020c020406]⟩,⟨2,0x160fc8ffad1cf2c1e92cde3a,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0x81faeed50f3b0a5e18f78b16,0x110100201100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x4f81486574b57cd5a9413d5a,0x110101001012,[.raw 2 0x35ddf77 29 0x13b02233805360f32052f0f2e0620041d021c0c1a0619081802112d19]⟩,⟨2,0x4ed39d38f46cefc87046e9b6,0x110201001011,[.raw 2 0x35fdf75 35 0x13b023238323719334b3204bf304b2e058a2c182901263222141d04b018140d0b911b]⟩,⟨2,0x3fdc390288c3cfe08d008840,0x120100101100,[.raw 2 0x37df75f 23 0x13a02053605322331012602200c1d0c190218040d2813]⟩,⟨2,0x8781c2740409a6e1be14a0c,0x1120100111100,[.raw 2 0x17df55f 10 0x13a020c020406013602]⟩,⟨2,0x178934309c5a87e81fe812b0,0x1001010110102,[.raw 2 0x1f775df 29 0x233805360f32052f0f2e0620041d021c0c1a0619081802112d19013b02]⟩,⟨2,0x463d4b9af4ce75b059cc7778,0x1001210110100,[.raw 2 0x1f775df 35 0x3238323719334b3204bf304b2e058a2c182901263222141d04b018140d0b911b013b02]⟩,⟨2,0x6ff27d7f62a592ff4d0699a,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x83465c326f96ba933076d04,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x2a36ee966b103aa9bf22074,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x2794caed8a80232ed0778bf6,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x5bc3123bd62aa55183f97a8,0x2101011011011,[.raw 2 0x3775d75 10 0x13902013a0133013206]⟩,⟨2,0x393eccbd050f5ef4c83b3bc,0x1001011210001,[.raw 2 0x1f75dfd 19 0x538053602200419021802120a0d013a020104]⟩,⟨2,0x64594e1cc668c6689c2b840,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,0x12832e161f878a9facd318e4,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13302013a0139013206]⟩,⟨2,0xdb69d681764adad18139436,0x10012001111,[.raw 2 0x3df7f55 14 0x1360131012c0203080132020b04]⟩,⟨2,0x1b670b2c3567426a37377c76,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x4133fad56e881ec2a2a4974,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13302053a0a340a320a220420021d0218020d1e030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16113.length) := [(0x14ccacb97be083a710a5f166,3,40),(0x399d27d45554e0baa63a753c,13,24),(0x2d55e432ee15595faf4fbd10,13,29),(0x1dd62239f5712ce5489f48c0,13,33),(0xe68c8414dabee22393d55fe,13,46),(0x850ccf746006d143038c126c,13,57),(0x9c02d0bec6d62a1c8198a650,14,56),(0x9302c65469a764a7a0c4c5c,15,24),(0x2f5047490850933de281e3ec,15,56),(0xcef4ac7416aba505e995bcc2,15,58),(0x20d6aa8c61d672a62e1d024c,16,24),(0x1d82d41333cf6d8f2d40cd60,16,46),(0xb1bd206d54b8e3789e9c284a,16,49),(0x218208a80212877735c73de,16,56),(0x46f979e0ffb7f31a11470e20,17,25),(0x55fba03e36961c0b3641e42,17,39),(0x129a078f670ebbb4eada5b830,17,44),(0x1aa7d786924b5011010db0a,17,50),(0x88baaf7c3da3da51f4101334,17,55),(0x29b872ec01b8cdd3c80e2ec2,17,57),(0x7743a7331c7d975bafdb3af4,19,44),(0x3b2eb62ff3b96b851c4a006a,19,59),(0x280021dbc326ccce990029d8,21,44),(0x11e07f848436223fa9f03d98,21,51),(0x2093bc11f3fb2f69b4feae5c,21,55),(0x51953bd4542b85941a1b68e,22,56),(0x32bd83feeaec2a608906aadc,24,24),(0x91061c431a2a855930921a4,24,25),(0x100ed553c06d2c1ae7bb3d40,24,35),(0x385bcc5984232c591343bb6,24,38),(0x4a807910303aecbaa8b6c20,24,40),(0x11eb2e271fefbab1d87766698,24,52),(0x17855d049d6412c3343cc968,25,26),(0x15e26c9f8fc3fc45536f43038,25,46),(0x187426214c756fd723453021a,25,50),(0x165fd1af5d1368b3a9debf944,25,51),(0x8d5c526906c7df7ca5834fda,26,56),(0xa88db0538e5cf477693625ae,27,54),(0xbff59e5a076a9c1d0904b68,29,30),(0x2660452daaae49a77c19982,29,39),(0x188a087b09ee73b2dab237b0,29,44),(0x29d6d64dcf526fd4b88b35d8,29,56),(0x2297d3d535b59696634d0cb8,29,57),(0xd31457a3c059ea7e4c38270c,29,59),(0xc7029bfcd32d8d6ba28030,30,46),(0x85cd6f836282ed7a8581411a,30,51),(0xc60cf064eadc4baf61cd76b0,30,58),(0x4e37389796e60e6cb9d6bf8a,31,58),(0x20ae4db128ab0d7a957d8a5e8,33,35),(0x7b927d68bba5471bb03e593c,33,51),(0xb87ecc75517c16b09fac4a38,33,55),(0x2b95fd00838cecf2e81238a0,33,56),(0x10a25af753c6c2a5bd5354b76,33,59),(0x13e2adae88a728cb58f75e62,38,55),(0x7b39b5d6348459d333c4c1b,38,58),(0x47a3164aa348c89e381443e,38,59),(0x26f3a1a287a5df94dfebcf5,39,44),(0x18143384a03ac780affec5cf,39,46),(0x1ff93408e923236cb64b241,39,55),(0xdf56fcb2690b3a6e12f0329,39,57),(0x11126fd9f01b7501cff20e9,39,59),(0x83cf7b52df0b15e47b72fe8,40,58),(0x63f9c7682562f181a5bb700,40,59),(0xc8b23730c8f51366e6729c3,41,51),(0x5937aaf1376dfac151071f4,41,54),(0x12580228143d7e902d907a41,41,59),(0x3d583400f03ff83b07161db,42,55),(0x66443993905bde0b8809d41,42,56),(0x10416de389942ec334e1eb73,44,50),(0xb567c36f54360e0713361b47,46,52),(0x9dded8b6bac7830e41c89284,46,54),(0x80d0d67a6534f3578d14d7c2,50,50)]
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
theorem conclusion : AffineWireTree.Solves t16113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16113

namespace W113Vega13.C00.N16114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x49fd258a4b0a48e,0x11021000011,[.raw 2 0x3d7dff5 12 0x13602013b013a0139022408]⟩,⟨2,0x191b7aed7afaf89a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x29941e04ade85228,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013b0203020106]⟩,⟨2,0x27683e8560d64680,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306013402]⟩,⟨2,0x17ebb0364fbffc8,0x1001210101110,[.raw 2 0x1f77757 16 0x13a013901370132012e02030c012f02]⟩,⟨2,0x274f839b83ad2fc,0x1001010120100,[.raw 2 0x1f777df 10 0x13b02012f0203020106]⟩,⟨2,0x15b73cefe2c91bfc,0x1001010120110,[.raw 2 0x1f777d7 10 0x13b020104012f020304]⟩,⟨2,0x4388ddc45da2668,0x110121000011,[.raw 2 0x35ddff5 10 0x134022404013b020304]⟩,⟨2,0x968dcd842d5fc50,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13302053a0534052f052e052c021d0219021804121e030f15]⟩,⟨2,0x15648ced9098bcd8,0x1010010001112,[.raw 2 0x1df7f57 23 0x13102053a0534052f052e052c021d0219021804120f13]⟩,⟨2,0x1298c9cc21666550,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0xce1dbb985abc190,0x1001011210001,[.raw 2 0x1f75dfd 21 0x53b0538053602200419021702120f0f013a020104]⟩,⟨2,0x111de6a5d7708d30,0x1101021011011,[.raw 2 0x177dd75 12 0x13902013b013a0136022408]⟩,⟨2,0x318a02158ebd028,0x1110210001110,[.raw 2 0x15f7f57 16 0x13a01390137060132012f012e020308]⟩,⟨2,0xdbfe98b3e6ec748,0x110100201100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x1b47905816621808,0x10120100100,[.raw 2 0x3ddf7df 12 0x13b013a0136022408013902]⟩,⟨2,0x11a1f5790bc1f6d8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0xbcf2716beac67b8,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13302013a0139013206]⟩,⟨2,0x47432bcae404a0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16114.length) := [(0xc4610f65b13b0118,1,17),(0xf9b7d2f4052e7b0,1,31),(0x9138a5bbe5526c8,1,39),(0x267c04a9ef1bfb1ac,1,44),(0x1caf20514b4e6a8c,1,57),(0xcf9ef73d84fa0fa0,3,15),(0x1750a131d68d65b50,3,16),(0x26f3c46c09217970,3,25),(0x1710f6803e5e808,3,40),(0xc76353b9350267a0,11,29),(0x89437a029a0a4c84,16,46),(0xbb394fa5f9115e70,18,35),(0x52c32969924c477e,18,54),(0xf7ffa2f7fb26078,18,55),(0x31e3df227fd1d30,24,24),(0x18100e2f44bd69c0,24,34),(0x2ba1b7de60772cc0,24,36),(0xc3b416b1e1edef0,24,55),(0x53efdb02c1c77ae4,25,46),(0xf4f2b65728f5a820,29,35),(0x109346f8afe52e3b0,29,36),(0x165c77a206b89360,29,52),(0x23de681e5bfec318,29,55),(0x68b053fe26d0d18,29,57),(0x52533aab8abb4a20,31,35),(0x29dcff8cc7ecccc2,31,54),(0x7a8baf3ee881380,31,55),(0x54e8b9e8bd6d0a90,31,58),(0x4f360d4a0c46e1990,34,36),(0xc28005c424e33d58,35,46),(0xb46e89cbfe6b4b90,35,49),(0x249dcd6d22862f2b0,35,56),(0x191954fa662716620,36,47),(0x20535def4666756a8,36,49),(0x20480c357d7d725e8,36,50),(0x93be0c7a20ddcc34,36,54),(0x5739a3108f8f4598,36,58),(0x2619b2904e3fb2600,36,59),(0x14b58f6a47ef3494,39,44),(0x33566ecce545bf0,39,46),(0x41babd59d0117a4,39,51),(0x29482ec4ed37d14,39,55),(0xee934f99ecf4ae4,39,57),(0xf15a2e825077a6,42,54),(0x3b40daf196cee6c0,44,44),(0x10c6dcfad558a70d0,44,49),(0x3ba9d46cfacbf5cc,44,50),(0x133d9ba9179e1c160,44,51),(0x5de6f7c9df664690,46,52),(0x523cc6303e9263c8,46,54),(0xe2be5ebe7ca953ae,46,55),(0x478827e0226bc6e2,46,57),(0x12c79aa2a92810188,46,59),(0x898cbc9888bf98b8,47,47),(0xb186ecb2a8437a44,48,55),(0x157c96d4b4f5c182a,49,51),(0x8a242f2a34952be9,49,54),(0x4ab5f0e678c163a8,49,55),(0xb517ec7ce8525af2,51,54),(0x2e723c1ac7d6bcbf2,51,57),(0x3b6d5c1384ca8482,52,56),(0x3bd74ea4e38ba62,52,58),(0x22ff49e5ff78c903,53,54),(0x1a95c5dc970b6f08c,54,54),(0x853ab545d966e7d1,54,55),(0x1c8f3b3bddc4f75b1,54,58),(0xebd9d5347c1bb7cc,55,55),(0x21f71efbe8d7d964,55,56),(0x20ae482631ee3183c,55,58),(0xb391ba804f156e2,56,56),(0xf75455922ce67dc2,56,58),(0x7ab2dcf86474da80,57,57),(0xa738938d3fcea1cc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16114

namespace W113Vega13.C00.N16116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xa25adce05700eaa87b890,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x83764cba9ce5e0aabd1dc,0x1001210100110,[.raw 2 0x1f777d7 14 0x13a0132012e020c08012f020304]⟩,⟨2,0x1e7dad1604505b64a4286,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13302053a0536052f052e052c0a23021d0218061214030f15]⟩,⟨2,0x3ff9d823614627834b5c3a,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x1bdbcea666c6c1cf93ba22,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x5b68d76eb9a6c658b350e,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x32b67dc03ec2fdb0a1ae06,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x24200236ee94e39e75855a,0x21011000011,[.raw 2 0x3f75ff5 14 0x136020139020c020b020402030a]⟩,⟨2,0x1732b647b31010d2e300ba,0x1001210100100,[.raw 2 0x1f777df 18 0x13a01380232012e02030a012f0203020106]⟩,⟨2,0x6b3415c870e1bad2c190,0x1021010100110,[.raw 2 0x1f777d7 12 0x1370223020906012f020304]⟩,⟨2,0x375021ab777f34befcce0,0x1120100110100,[.raw 2 0x17df5df 14 0x139020c020b0204080136020304]⟩,⟨2,0x1e79e1d0b74154a75e59ae,0x1120100111100,[.raw 2 0x17df55f 14 0x139020c020b020402030a013602]⟩,⟨2,0xa55fa30903aa852180d12,0x1001010100102,[.raw 2 0x1f777df 16 0x1380132012e020308012f0203020106]⟩,⟨2,0xb082b281db9e0ef302f60,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x8c1e2c9c35508ae846e44,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013702230209020308]⟩,⟨2,0x9c7075667b7d677db7770,0x110100200100,[.raw 2 0x35dffdf 19 0x139020b04012801270a210a1a181946033c0d]⟩,⟨2,0x25d535299a2b48ed388204,0x110100201100,[.raw 2 0x35dff5f 26 0x139020b020306012a01290128012701261421141a461901af11]⟩,⟨2,0x23d4bceb60f567eb0b9b0a,0x110120001110,[.raw 2 0x35dff57 17 0x13a020538053602200419021802120a0d]⟩,⟨2,0xdd9b21bbd601ed85c6fba,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013a0132012e020c02030a]⟩,⟨2,0x83f874570e2c1348a3768,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x39b85e18afd6c1d04ac78,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x10165c4ef67de367ad80dc,0x120101011001,[.raw 2 0x37ddd7d 12 0x12f02030401370223020906]⟩,⟨2,0x2e41a6750d01ef8f9b05fa,0x10100201100,[.raw 2 0x3ddff5f 25 0x139020304052e052c021e021a041904120210060d0a0b1413]⟩,⟨2,0x1c1345ef138ddc1ff88e4,0x1021011010011,[.raw 2 0x1f75df5 27 0x53605322331012602200c1d0c190218040d28130139020b020306]⟩,⟨2,0x9b8f4114b4beb1f7a404,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1064b1006cb291f1b35376,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x34fa38d25e86e5c6779c0c,0x120110001110,[.raw 2 0x37d7f57 25 0x13a02053805360f320f31052f1e23041d021c021802110f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16116.length) := [(0x494b60a0cc546178c5d6,3,38),(0x5cd1b42ed1298b0217f40a,3,40),(0x2c7de4b5df16ff6b669e0,13,17),(0x47d0ae805b0265b7d158f0,13,18),(0x475535b6f2f2970cae8550,13,31),(0x34b338a8ad8629a340d70a,13,44),(0x68e4684e316187277527f0,13,46),(0x4945ace356c3f23e4e58d0,14,58),(0x1ad52cc5ca1917ec5961a8,15,26),(0x51017a30ba6e4fb7120e30,15,49),(0x3cbc3188b44b82de687b30,16,33),(0x1089ca489fa6479dc5dc94,16,56),(0x4440422a108eb27f75910,17,17),(0x6385c7fdc45aa4bd1c8f24,17,25),(0x10a43c008f5a6b85ab8b52,17,39),(0x183ccf84a90abfbd4a95a0,18,18),(0x14687a966667b8ab9dae94,18,29),(0x250e665cfba3e5d594ab3c,18,47),(0x30e0e451e13f9db7b360e2,18,50),(0x1ec6ef27270b64cd1b764,19,29),(0x5be4526007a8248972cc2a,20,46),(0x2623e7971eef1004c1292,20,56),(0xaad0f15cb0d88993264394,21,51),(0xcac21f5ac5d6d86128838,22,46),(0x5f849f900390609c6ae5d8,22,58),(0x102af916a903b76a9c41f4,23,25),(0xc9d879bc2d7274fc8324,23,54),(0xa38d5e79a5cb7bf4ea048,24,24),(0x1abd7ea8e8d76b8ea781b8,24,25),(0x14c99b42646a00fb0d4e3c,24,32),(0x2e57b0931ff1b4bbf0fc44,24,35),(0x1910bdbaa2a8b83483612,24,38),(0x16e73b0ca584af4a17046,24,40),(0x2a90f1f4dc230a3975d020,24,54),(0x2ef49a63c72e11e3dc8ac8,25,25),(0x5659c5cfe964a344e8d0fc,25,26),(0x315a57f9b4023e2ecf008,26,26),(0x341337692e2cc0db42212c,26,30),(0x7abfba135eb32228841f16,26,56),(0x5904809f389ce15bd38300,27,35),(0x6fc20c47ea426959d00532,27,58),(0x4452c38cc3652ea852a58,29,29),(0x1f5268cf6e7aa4accd69a8,29,47),(0x7f0a6ff2af9d7e0bb5c850,29,58),(0x25291c7ac50180db4c8454,30,51),(0xa29c2439e7cb08307c4470,30,57),(0x668b321a947aa46c268d48,31,35),(0x3b4257e79340aca27e20f4,31,49),(0x10cf3823d92a1404736c28,31,57),(0x4107baa031e54daba0211c,32,33),(0x28ea9f12723a7e3f83eb52,32,44),(0xef0ce090cbe47165b9bbe,35,39),(0x5425e6c649502c2ad5c8e,38,44),(0xc17f6a7aa754c9f7b890,38,46),(0x1825613db971df19213dab,38,58),(0x85af53c01baa05acae1da,39,46),(0x5ac892642b75b3dee84c,39,58),(0x2ce5270a75ad448c58048,40,47),(0xb251bbbe2a2be5c19d82f,40,49),(0x8505816ba1eb6af4d08e0,40,54),(0x21e07a07257ce3bd169cb3,40,57),(0x721a0558e5c98e8daab8,41,46),(0x41fed224274ac1b361db4,41,56),(0x31f8904d35990209d633f,42,57),(0x25d2dbd1b30ca201031d144,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16116

namespace W113Vega13.C00.N16117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,91690,0x21011000011,[.raw 2 0x3f75ff5 14 0x136020139020c020b020402030a]⟩,⟨2,0x468ac,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,6073,0x11012001011,[.raw 2 0x3d77f75 10 0x136020304012c020c04]⟩,⟨2,30515,0x21011001011,[.raw 2 0x3f75f75 14 0x1360203040139020c020b020408]⟩,⟨2,8485,0x1120100110100,[.raw 2 0x17df5df 14 0x139020c020b0204080136020304]⟩,⟨2,65759,0x1001210100110,[.raw 2 0x1f777d7 16 0x1370132012e020b02030a012f020304]⟩,⟨2,38069,0x1001210101110,[.raw 2 0x1f77757 14 0x1370132012e020b04030a012f02]⟩,⟨2,83977,0x10110200100,[.raw 2 0x3dd7fdf 14 0x139020704013a020b0203020108]⟩,⟨2,3257,0x10110200110,[.raw 2 0x3dd7fd7 21 0x13701360135012c02220201020d013a020b020306]⟩,⟨2,8261,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13502013a020b020106]⟩,⟨2,0x2f81b,0x110110200100,[.raw 2 0x35d7fdf 14 0x139020b020706013a0203020106]⟩,⟨2,29908,0x110112000110,[.raw 2 0x35d7fd7 14 0x1370134012c020308013a020304]⟩,⟨2,34336,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,23996,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,48807,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af110139020b020306]⟩,⟨2,27796,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,15541,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16117.length) := [(14623,0,0),(29364,0,1),(29671,0,2),(29616,0,3),(29237,0,4),(30112,0,5),(28811,0,6),(29944,0,7),(29505,0,8),(30170,0,9),(29251,0,10),(29489,0,11),(29667,0,12),(14700,1,1),(29589,1,2),(29577,1,3),(29369,1,4),(29828,1,5),(29179,1,6),(29718,1,7),(29579,1,8),(29886,1,9),(29377,1,10),(29557,1,11),(29651,1,12),(0x1b4d46,1,17),(0x31f9e,1,29),(0x1aa90b,1,44),(0x1631b7,1,46),(0x2f4fa,1,52),(0x2699b5,1,55),(0x1aabf2,1,56),(14739,2,2),(29539,2,3),(29702,2,4),(29414,2,5),(29676,2,6),(29532,2,7),(29543,2,8),(29357,2,9),(29659,2,10),(29557,2,11),(29377,2,12),(14747,3,3),(29580,3,4),(29552,3,5),(29590,3,6),(29510,3,7),(29546,3,8),(29565,3,9),(29540,3,10),(29544,3,11),(29558,3,12),(38439,3,15),(0x7019d,3,30),(0x1b9f71,3,33),(0x116fe5,3,46),(0x493513,3,51),(0x32e3be,3,56),(0x767fb2,3,57),(14550,4,4),(30126,4,5),(28772,4,6),(29951,4,7),(29512,4,8),(30390,4,9),(29170,4,10),(29490,4,11),(29828,4,12),(0x89e0e,4,54),(0x194370,4,55),(0x2e3857,4,56),(14395,5,5),(30483,5,6),(29030,5,7),(29534,5,8),(28658,5,9),(29964,5,10),(29536,5,11),(29300,5,12),(14211,6,6),(30229,6,7),(29619,6,8),(30672,6,9),(29146,6,10),(29616,6,11),(29836,6,12),(14554,7,7),(29599,7,8),(28949,7,9),(29684,7,10),(29530,7,11),(29551,7,12),(14773,8,8),(29499,8,9),(29632,8,10),(29583,8,11),(29496,8,12),(14121,9,9),(30211,9,10),(29524,9,11),(29113,9,12),(0x8c50a,9,46),(14583,10,10),(29642,10,11),(29943,10,12),(14796,11,11),(29555,11,12),(0x7a303,11,49),(0x18d96b,11,55),(0x4493e2,11,56),(14567,12,12),(0x7e4e4,12,44),(0x8a8c7,13,46),(0xee6d9,13,49),(0xf1cd9,17,36),(0x8d051,17,44),(0x1c3b4,17,46),(35059,24,44),(0x71752,24,51),(26771,25,29),(0x812ff,25,49),(0x2748c,25,57),(0x3e84a,25,58),(0xe1aec,26,36),(7815,26,39),(0x858fb,26,46),(0x2759ef,29,36),(0x12e05c,29,44),(0x5a7f8,29,52),(76223,29,54),(0x73041,31,35),(0x369ec,34,44),(0x3fd3a3,35,36),(0x27f86f,35,44),(0xa5e07,35,46),(0x13208b,35,55),(0x21322,35,56),(0x56542,35,57),(0x436672,36,49),(0x420738,36,57),(0x52cb3,36,58),(7930,39,46),(0x141146,44,49),(0x1b2cd8,44,57),(0xa2e02,44,58),(0x61edd,45,55),(0xef41e,45,56),(5165,46,52),(0x13ab84,46,54),(0x5e334,47,56),(0x79cf4,49,55),(0x7162e,50,51),(0x293b1,52,52),(0x621a7,52,54),(0x1a1d81,52,55),(0x727e7,52,56),(0xdea67,54,57),(0x70d4e,55,55),(0x19e7d2,55,57),(0x36c876,56,57),(0x3e89d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2368,![14,2,13,0,-8,-11,13,-26,9,12,-25,0,40]),(31278,![2,1,0,0,2,-3,4,-2,0,-4,2,0,-1]),(327,![21,12,-5,0,25,-30,38,-20,-2,-40,18,-1,-12])]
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
theorem conclusion : AffineWireTree.Solves t16117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16117

namespace W113Vega13.C00.N16119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e890f538cea482750,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x338d9d740bf6e0318,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x1670e3f23abfac1d648,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0xdc5e26815ae19bac84,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0xec32e93d03a86b17c0,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x13d97d208ca164bf4ac,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x124678cc88d7efb5c34,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x9dbe41d96e91ff6360,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,0xa784c77028b6bd0364,0x1010010201110,[.raw 2 0x1df7f57 33 0x13901320131022308053823340a32232f232e232c1e22061d021c081818125f17]⟩,⟨2,0x184d3328e8639e0cc4,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013901320131022302090a]⟩,⟨2,0xf9a83214cdbe42c814,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb9f31dd49c4cb258ac,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x12debbb7c58103a6c88,0x110210001110,[.raw 2 0x35f7f57 28 0x13902018c3301fa32372f552e012a1621161c0a1a1617381202b115]⟩,⟨2,0x6f8acaddad93c08060,0x120110001110,[.raw 2 0x37d7f57 14 0x1390201320131012f022302090a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16119.length) := [(0x170581fbed1f61a4364,3,40),(0x66738c65fc403720ba8,11,29),(0x1713522d96cecb68fd0,13,17),(0xddc1c849a02360c768,13,25),(0x18670238cdd6c700b8,13,26),(0xdded48db2909c3ee60,13,33),(0x18a6c6ca186b85abeb0,13,45),(0x4697470bc0af19e0d08,13,46),(0x1812fcce1903a340460,13,49),(0x1f164c08db6494f24,14,55),(0x393f2919bc5c65ccf54,15,49),(0x2825db1824348fc7208,17,17),(0x35a461755517a9b420,17,50),(0xbac306bb28595a0d48,18,18),(0x4704259bec921d28868,18,50),(0x25435124216b13a9ce0,21,35),(0x2b6ed6dfdf75750c39e,21,57),(0x24ef912dedd3f1dfb84,23,51),(0x206aa0985a92998de48,24,25),(0x13fc3d826919a2dd18,24,40),(0x108a90611d6b5eb192c,24,52),(0x200712999fe25f7b96c,24,53),(0x2a7acb836c51003b888,24,54),(0x2692e8582a434788438,24,57),(0x2e1ddb88dbbdabe0208,25,29),(0x134d8d5d441911e038,25,34),(0xcc3004afc6bd98a14,25,38),(0x72c6f76feb88c141d8,25,48),(0x39844c8fa9ae952e75c,25,49),(0x101ac23ad723c86303b8,26,35),(0xd83a0195ddea34e58c,26,55),(0x4a92f3c6d7bbd2b24fa,26,57),(0x2f4b0732681fbbad510,27,35),(0x55729faefda797fa8ae,27,57),(0x19df35acf6727cbf534,28,47),(0x58266ada4fa11923140,29,36),(0xf9c01d8226b4e34a60,29,44),(0x860ddac4c79310e42c,29,47),(0x9f388881e80d067fe8,29,52),(0x470e4d683fe913d06b4,29,57),(0x3d27e5b87b0fecd37a0,30,35),(0x6eb79de037942c2d40,30,51),(0x9a7fe24166c51f43088,31,35),(0x19d830cc74ed62931f8,31,49),(0x5b92d0e943135b5398,31,51),(0x311587c31ec630a7d90,32,35),(0x1396385e938faf44968,33,35),(0x28b5ff9e32a9ea21b4,33,49),(0x19f0f1d296759aad5dc,33,51),(0x4317a0bf08c1df24338,33,55),(0x41949bba9fd8cd55d4e,33,57),(0x87a868d951578e9680,35,38),(0x8b366f9b737ca9ccd4,35,42),(0x2452cbbd15bfa15ab2,38,44),(0x8982e4e2866e659e36,38,51),(0x75b83303914edf62b8,38,56),(0xf5f5ffec3651100053,38,57),(0x992f14769d59dbec0,39,44),(0x5224e052a198bb9022,39,51),(0x149f92d717e310dfee,39,56),(0x213cd4e6f7ea2a20a0,40,46),(0x7cf450e31e6ae582fa,40,47),(0x3e64aa5d817da00268,40,54),(0x6a0f3cd073a42e75c2,41,51),(0x261e735663dc2f16328,44,50),(0xe214cc3390f5092edc,44,55),(0x41f0de4cef465b7add4,44,56),(0x43b7571f85613d2491a,45,55),(0x2244e49fba62b954d0a,45,56),(0x2a9c45cc4552439b038,46,50),(0x521f78cd399485e3a98,46,55),(0x719b7cc3cd6b535cbf0,47,54),(0x19ccd0f018c92a25a0e,53,53),(0x4775e3c238e6846c8c,53,54),(0x938d65bb5856ed50c42,54,54),(0xbf48be2ce67c9a492f,54,57),(0x1a69da44be0814965a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16119

namespace W113Vega13.C00.N16121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x37432,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,51004,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,14494,0x111012001011,[.raw 2 0x3577f75 12 0x13402030401320131012c06]⟩,⟨2,33998,0x1110010001211,[.raw 2 0x15f7f75 25 0x131020b040a3a0a390536052e052c0220021d06180a030f13]⟩,⟨2,15540,0x110101001210,[.raw 2 0x35ddf77 25 0x13a020304053905330a2f052e0a23021a0618020e0a0b0f13]⟩,⟨2,0x189ed,0x110102000110,[.raw 2 0x35dffd7 10 0x13a0201390207020306]⟩,⟨2,34139,0x110102001110,[.raw 2 0x35dff57 10 0x13a0203040139020704]⟩,⟨2,31018,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13302053805340a2f0a2e052c021c021806120a0b1e031915]⟩,⟨2,92027,0x1010010001112,[.raw 2 0x1df7f57 27 0x13102053823340a32232f232e232c1e22061d021c081818125f17]⟩,⟨2,47936,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x1bcc6,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020139020b020106]⟩,⟨2,7491,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013702230209020308]⟩,⟨2,73927,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1a3e3,0x110201010001,[.raw 2 0x35fddfd 14 0x12f0201370132012e020b04030a]⟩,⟨2,27562,0x1000102110100,[.raw 2 0x1fdf5df 12 0x1320131012c060134020304]⟩,⟨2,22312,0x110100200110,[.raw 2 0x35dffd7 12 0x13a02220401390207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16121.length) := [(18694,0,0),(37398,0,1),(37436,0,2),(37383,0,3),(37366,0,4),(37390,0,5),(37431,0,6),(37446,0,7),(37456,0,8),(37395,0,9),(37485,0,10),(37462,0,11),(37362,0,12),(18732,1,1),(37450,1,2),(37361,1,3),(37410,1,4),(37344,1,5),(37423,1,6),(37472,1,7),(37432,1,8),(37433,1,9),(37487,1,10),(37442,1,11),(37310,1,12),(0x104649,1,57),(18701,2,2),(37415,2,3),(37440,2,4),(37483,2,5),(37389,2,6),(37378,2,7),(37385,2,8),(37424,2,9),(37374,2,10),(37402,2,11),(37448,2,12),(18704,3,3),(0x3e4eef,3,4),(37456,3,5),(37430,3,6),(37445,3,7),(37408,3,8),(37443,3,9),(37401,3,10),(37397,3,11),(37445,3,12),(0x62cb2,3,21),(0xd8780,3,32),(0x2dedbe,3,34),(0x7a315,3,44),(0x128236,3,45),(0x15d591,3,53),(0x91381,3,58),(18687,4,4),(37406,4,5),(37439,4,6),(37432,4,7),(37418,4,8),(37431,4,9),(37405,4,10),(37408,4,11),(37472,4,12),(16675,4,39),(48170,4,52),(18763,5,5),(37325,5,6),(37476,5,7),(37364,5,8),(37444,5,9),(37384,5,10),(37422,5,11),(37322,5,12),(18714,6,6),(37511,6,7),(37407,6,8),(37444,6,9),(37454,6,10),(37403,6,11),(37349,6,12),(18582,7,7),(37483,7,8),(37314,7,9),(37335,7,10),(37414,7,11),(37762,7,12),(0x13698e,7,35),(18691,8,8),(37445,8,9),(37442,8,10),(37398,8,11),(37385,8,12),(18694,9,9),(37368,9,10),(37421,9,11),(37568,9,12),(18720,10,10),(0x3b41ff,10,11),(37517,10,12),(18712,11,11),(37414,11,12),(0x1d113,11,13),(0xb573a,11,33),(14334,11,41),(46056,11,50),(0x456c9,11,56),(0x236f8,11,58),(18512,12,12),(0x7db9b,12,44),(0x258d7,13,25),(0x98a8c,13,46),(73438,13,49),(0x23853,13,52),(53857,13,58),(0x4b247,15,49),(0x2eba2,17,58),(0x39d60,24,34),(0x4ec63,24,55),(0x98707,24,58),(28270,25,35),(0x21f343,29,36),(1931,29,39),(0x4e906,29,44),(0x51217,29,45),(0x2d590,31,34),(0x1aed5,31,51),(0x587ad,32,49),(0x45e6c,32,55),(64642,33,51),(10408,34,39),(0x35f446,34,44),(0x104de1,34,45),(0x5e74d,34,46),(0x5932d,34,53),(0x257814,35,36),(0x2b926,35,44),(0x1fc987,35,46),(0x154685,35,55),(0x1b8641,35,58),(0x25186,36,38),(0x3e443,36,48),(0x1c75fc,36,51),(24978,38,58),(11136,41,49),(0x18d4ae,44,57),(0x145592,44,58),(0x6abad,45,58),(0x1326f5,46,55),(0x23580,47,49),(0x18976,47,53),(0x77f8d,47,54),(15817,47,55),(0xdd8ea,49,51),(81109,49,55),(0x1a1e2e,49,58),(0x45947,52,52),(0x2e5c6,52,55),(0xf6dab,53,54),(0x52ff5,54,54),(0x4396b,54,55),(0x156188,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1795,![6,10,-6,0,-3,7,9,-32,6,-13,-13,0,40]),(0x1d5fc,![2,-3,-3,0,-1,2,0,0,1,-4,3,0,-1]),(372,![1,-10,22,0,-9,40,-27,-7,-13,-2,-15,0,-5])]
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
theorem conclusion : AffineWireTree.Solves t16121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16121

namespace W113Vega13.C00.N16122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,24134,0x11021000011,[.raw 2 0x3d7dff5 14 0x13602013a0137012c020b02030a]⟩,⟨2,0x199f6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x1b0e6,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,3123,0x111021000011,[.raw 2 0x357dff5 12 0x13402013a0137012c020308]⟩,⟨2,0x29070,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020139020b020106]⟩,⟨2,11067,0x110201010001,[.raw 2 0x35fddfd 14 0x12f0201370132012e020b04030a]⟩,⟨2,71294,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,3894,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,14153,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,26583,0x110121000110,[.raw 2 0x35ddfd7 12 0x1370134012c020308013a02]⟩,⟨2,0x1ea75,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,48907,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,36381,0x1010010001112,[.raw 2 0x1df7f57 27 0x13102053a05350f3405320a2f0f2e142c0a22061d02180c122d17]⟩,⟨2,20829,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13a0137012c060134020304]⟩,⟨2,14504,0x1100120110100,[.raw 2 0x17df5df 14 0x13a0137012c020b080136020304]⟩,⟨2,0x20416,0x1100120111100,[.raw 2 0x17df55f 14 0x13a0137012c020b02030a013602]⟩,⟨2,3510,0x110112000110,[.raw 2 0x35d7fd7 14 0x1370134012c0203080139020304]⟩,⟨2,80127,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13a0201370134012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16122.length) := [(8901,0,0),(17468,0,1),(18014,0,2),(17694,0,3),(17674,0,4),(17561,0,5),(18177,0,6),(17341,0,7),(17690,0,8),(17166,0,9),(17820,0,10),(17695,0,11),(18132,0,12),(8976,1,1),(17376,1,2),(17687,1,3),(17764,1,4),(18189,1,5),(17319,1,6),(17991,1,7),(17702,1,8),(17634,1,9),(18384,1,10),(0x19c8c3,1,11),(17304,1,12),(8867,2,2),(17743,2,3),(17198,2,4),(17630,2,5),(17708,2,6),(17713,2,7),(17932,2,8),(17884,2,9),(17860,2,10),(17726,2,11),(17418,2,12),(8888,3,3),(17724,3,4),(17773,3,5),(17738,3,6),(17739,3,7),(17724,3,8),(17739,3,9),(17721,3,10),(17730,3,11),(17734,3,12),(0xa26d5,3,13),(0xcc343,3,20),(0xe195b,3,29),(0x4b368,3,30),(0x14c9bc,3,32),(0x6f3286,3,34),(0x163832,3,44),(0x9b26e,3,46),(10009,4,4),(18065,4,5),(16635,4,6),(17831,4,7),(17642,4,8),(16656,4,9),(17598,4,10),(17694,4,11),(18940,4,12),(8934,5,5),(17488,5,6),(17999,5,7),(17576,5,8),(17993,5,9),(17552,5,10),(17748,5,11),(17761,5,12),(8963,6,6),(17576,6,7),(18195,6,8),(18324,6,9),(17676,6,10),(17815,6,11),(17587,6,12),(9046,7,7),(17503,7,8),(17710,7,9),(18177,7,10),(17746,7,11),(16977,7,12),(0xa575d,7,35),(8876,8,8),(17694,8,9),(17520,8,10),(17744,8,11),(18056,8,12),(8816,9,9),(18714,9,10),(17777,9,11),(16744,9,12),(33061,9,46),(8566,10,10),(17774,10,11),(17326,10,12),(8886,11,11),(17734,11,12),(61071,11,17),(0x6cb5d,11,26),(0x4f3aa,11,29),(48299,11,56),(9764,12,12),(0x71365,12,46),(0x2db7a,13,46),(0x66017,16,49),(0x32167,17,36),(0x61ae9,17,44),(35612,17,46),(0x47f99,17,56),(0x2fe9d,20,49),(0x369e3,21,49),(0x3a88a,23,51),(0x66880,24,34),(0x44305,24,36),(0x2a5c1,25,34),(0x318a0,25,49),(0x21b784,29,36),(0x9a424,29,44),(0x4bb06,29,46),(0x7a77f,29,55),(0x1f546,30,49),(0x9f60c,32,36),(11509,32,44),(0x2edac,32,49),(0x56ab6,32,55),(0x481e92,34,44),(0xaf472,34,54),(0x133422,34,55),(0x2861ac,35,36),(0x662e2,35,44),(0x2047d2,35,46),(0x16b55b,35,47),(0x11e8ee,35,54),(0x8d147,35,55),(0x1032ec,35,58),(5428,38,46),(2703,38,49),(85331,39,44),(8675,39,49),(7790,39,51),(1968,39,54),(20040,39,55),(19184,39,56),(13414,44,49),(0x1e73d,44,57),(0x5ea31,46,50),(0xcc6af,46,55),(0x42f8f,49,53),(75303,49,55),(0x7e46d,53,54),(0xd69b9,53,55),(0xe094a,54,54),(0x756c1,55,57),(0xfd01a,56,57),(0xaa44c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(214,![6,8,15,0,-24,-14,38,-26,6,9,-28,0,40]),(1069,![2,-20,12,0,-40,-7,17,-1,2,4,17,0,-34]),(1329,![2,29,10,0,4,-11,16,-5,-5,23,-40,0,31]),(1100,![21,-36,0,0,40,-10,-6,-20,7,-38,-11,0,38]),(1322,![19,1,-19,0,13,1,-40,17,8,22,-11,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t16122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16122

namespace W113Vega13.C00.N16125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4e704,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,16653,0x1020110100100,[.raw 2 0x1fd77df 14 0x13501330132020b080138020304]⟩,⟨2,74930,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,20779,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,53358,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13502013701330132020b02010a]⟩,⟨2,23339,0x110110201100,[.raw 2 0x35d7f5f 14 0x135020b04013701330132020108]⟩,⟨2,11772,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,69199,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,30385,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,12599,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x22cb7,0x1101021010011,[.raw 2 0x177ddf5 6 0x13902013502]⟩,⟨2,97462,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,15295,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,88140,0x10110201110,[.raw 2 0x3dd7f57 14 0x135020104013701330132020b08]⟩,⟨2,22286,0x110110201110,[.raw 2 0x35d7f57 14 0x135020b02010601370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16125.length) := [(7710,0,0),(15496,0,1),(15313,0,2),(15516,0,3),(15351,0,4),(15440,0,5),(15663,0,6),(15501,0,7),(16092,0,8),(15460,0,9),(15537,0,10),(14402,0,11),(15401,0,12),(7515,1,1),(15169,1,2),(15547,1,3),(14992,1,4),(15951,1,5),(15101,1,6),(15543,1,7),(15879,1,8),(15084,1,9),(16341,1,10),(15362,1,11),(14649,1,12),(0x5050b,1,14),(0xc6eb4,1,17),(0xbf68e,1,24),(0x1c692,1,39),(0x5b9e1,1,47),(0x5a068b,1,51),(0x249408,1,55),(8012,2,2),(15542,2,3),(14923,2,4),(16308,2,5),(14842,2,6),(15294,2,7),(15249,2,8),(14785,2,9),(16397,2,10),(16913,2,11),(14647,2,12),(7744,3,3),(15509,3,4),(15509,3,5),(15494,3,6),(15499,3,7),(15506,3,8),(15522,3,9),(15510,3,10),(15504,3,11),(15506,3,12),(0x59569,3,16),(0xea54d,3,28),(0x1fef5,3,32),(0x12541a,3,35),(0xbdb03,3,37),(37290,3,40),(0x198b2,3,47),(0x58043,3,49),(7287,4,4),(15994,4,5),(15125,4,6),(15561,4,7),(16453,4,8),(14971,4,9),(16621,4,10),(14353,4,11),(14280,4,12),(7687,5,5),(15720,5,6),(15304,5,7),(14812,5,8),(15693,5,9),(14862,5,10),(16646,5,11),(16270,5,12),(7611,6,6),(15728,6,7),(15840,6,8),(15397,6,9),(16182,6,10),(15143,6,11),(14791,6,12),(7725,7,7),(16037,7,8),(15599,7,9),(15351,7,10),(14393,7,11),(15557,7,12),(0x65bfcc,7,51),(7199,8,8),(16432,8,9),(14622,8,10),(16640,8,11),(16728,8,12),(7662,9,9),(16164,9,10),(14154,9,11),(14718,9,12),(60774,9,57),(6992,10,10),(16329,10,11),(17163,10,12),(7409,11,11),(14193,11,12),(0xa050a,11,44),(0xb19d9,11,49),(0x71c18,11,51),(0x12c152,11,56),(6786,12,12),(69493,13,46),(16426,16,29),(58783,16,46),(0x30b04,16,49),(46317,19,24),(3432,24,39),(0x4eb0e,24,46),(0x4fc6d,24,51),(0x50000,24,55),(22767,24,57),(25444,29,35),(0x138a37,29,36),(6403,29,39),(0x8b834,29,44),(0x47ec2,29,57),(0x4fc93,31,34),(39422,31,35),(0x2fd6f,31,56),(97178,32,36),(0x38552,33,49),(0x27f035,34,36),(13448,34,39),(0xd14d6,34,54),(0x2fb1d,34,57),(0x1a8a56,35,46),(81668,36,39),(0x93817,36,48),(0x6cd16,36,50),(0x7af5d,36,53),(0x66458,36,55),(0x2bdc32,36,56),(39875,39,44),(3201,39,46),(12970,39,55),(27136,40,46),(0xbdd39,44,51),(0x118444,44,55),(0x85c84,45,49),(0x3faa6,46,52),(58979,46,54),(0x385f5,46,57),(0x8cc83,49,52),(0x9a069,49,53),(0x70694,49,56),(0x2d371,51,53),(0xb46ba,52,54),(0x2fa91,53,54),(0x3dcf1,54,54),(0x172e77,55,57),(0x11f20a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23e96,![2,0,1,0,0,1,1,-4,0,-1,-2,-1,3]),(78,![20,6,-14,0,25,-18,5,19,-35,25,-19,40,30]),(744,![7,-23,-29,0,-24,16,-21,12,10,-12,40,-2,-40]),(0x2a695,![1,-4,-1,0,1,1,-1,-2,1,-3,0,0,4]),(1919,![18,-4,-40,0,12,-20,8,20,3,22,-6,-28,10])]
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
theorem conclusion : AffineWireTree.Solves t16125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16125

namespace W113Vega13.C00.N16126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,36481,0x21011000011,[.raw 2 0x3f75ff5 12 0x136020139020c020b020408]⟩,⟨2,0x1c07a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x1fd0c,0x121011000011,[.raw 2 0x3775ff5 10 0x134020139020c020406]⟩,⟨2,66891,0x1020110100100,[.raw 2 0x1fd77df 14 0x13501330132020b080138020304]⟩,⟨2,9501,0x1020110101100,[.raw 2 0x1fd775f 32 0x1af390196333231192c03280227052632240a1914182817321002de19013802]⟩,⟨2,0x1b895,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13502013701330132020b02010a]⟩,⟨2,12352,0x110110201100,[.raw 2 0x35d7f5f 14 0x135020b04013701330132020108]⟩,⟨2,67595,0x1120100111100,[.raw 2 0x17df55f 12 0x139020c020b020408013602]⟩,⟨2,68769,0x10110201110,[.raw 2 0x3dd7f57 14 0x135020104013701330132020b08]⟩,⟨2,20636,0x110110201110,[.raw 2 0x35d7f57 14 0x135020b02010601370133013206]⟩,⟨2,0x193c1,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,5470,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,65365,0x1101011210011,[.raw 2 0x1775df5 29 0xf370f2e0f2c041f021a0c1902180213061202110c10120d3719013902]⟩,⟨2,11009,0x1121011010011,[.raw 2 0x1775df5 22 0x12a01290128012701261421141a460d01af11013902]⟩,⟨2,0x2383b,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,29187,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16126.length) := [(4619,0,0),(10328,0,1),(10753,0,2),(10453,0,3),(10375,0,4),(10046,0,5),(10227,0,6),(11419,0,7),(10775,0,8),(10684,0,9),(11692,0,10),(10531,0,11),(9201,0,12),(0x5a8bc,1,1),(10057,1,2),(10531,1,3),(10024,1,4),(10185,1,5),(10477,1,6),(10259,1,7),(11073,1,8),(10087,1,9),(11342,1,10),(10501,1,11),(10534,1,12),(26212,1,13),(0x1579b8,1,17),(0x8168e,1,24),(0x86b53,1,31),(39943,1,39),(0x8801e,1,44),(5059,2,2),(10556,2,3),(10306,2,4),(10433,2,5),(10422,2,6),(10166,2,7),(10784,2,8),(10147,2,9),(10703,2,10),(10482,2,11),(10824,2,12),(5256,3,3),(10406,3,4),(10495,3,5),(10509,3,6),(10550,3,7),(10457,3,8),(10523,3,9),(10503,3,10),(10492,3,11),(10484,3,12),(0x8b31c,3,28),(0xc0899,3,34),(0x77333,3,35),(96613,3,40),(0x5b402,3,52),(0x5fe71,3,54),(0x1dbc84,3,56),(0x1010fd,3,57),(4850,4,4),(10285,4,5),(10870,4,6),(9978,4,7),(10904,4,8),(10243,4,9),(11047,4,10),(10514,4,11),(10860,4,12),(0x53df26,4,36),(0x1b6818,4,51),(5010,5,5),(10547,5,6),(10741,5,7),(10760,5,8),(10467,5,9),(11300,5,10),(10524,5,11),(9943,5,12),(4954,6,6),(11042,6,7),(10543,6,8),(10484,6,9),(10777,6,10),(10500,6,11),(9934,6,12),(4680,7,7),(10610,7,8),(10127,7,9),(9915,7,10),(10519,7,11),(11888,7,12),(0x16e2ea,7,46),(0x67535,7,51),(0xe779f,7,57),(5013,8,8),(10805,8,9),(9733,8,10),(10476,8,11),(10610,8,12),(5083,9,9),(10768,9,10),(10510,9,11),(10869,9,12),(4310,10,10),(10469,10,11),(11699,10,12),(5236,11,11),(10523,11,12),(0x3c86c,11,24),(12338,11,31),(0x11f2e7,11,33),(0x445e42,11,44),(0x97e05,11,45),(0x131597,11,49),(0xb38ff,11,54),(4294,12,12),(0x24d912,12,44),(0x50128,13,46),(97634,15,36),(72628,15,49),(0x91f8e,16,49),(64933,19,44),(27910,24,35),(19356,24,36),(31630,24,46),(0x9613c,24,51),(0x7e868,24,55),(0x83437,24,57),(0x2756e,29,31),(5410,29,39),(0x3d26e,29,54),(0x6618e,30,51),(0x23d52,31,56),(0x2e073,31,57),(0x2123cd,34,36),(0x7d673,34,44),(0x11542e,35,36),(0x98245,35,49),(0x5900d,36,47),(0x1cfd06,36,50),(0x2be617,36,56),(0x2529f9,36,57),(11596,39,44),(596,39,46),(10553,39,55),(35502,39,57),(0x394fc,44,46),(52362,44,51),(0x91231,44,55),(0x26017,44,56),(0x243ea2,44,57),(23158,45,46),(0xd0e35,45,49),(0xb673f,46,52),(0xb4da0,46,54),(0x73cae,49,49),(0x56d81,49,52),(0x139f87,49,53),(0xbdc1f,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![16,1,2,0,-27,7,29,-35,-2,-1,-18,0,40]),(93252,![1,3,2,0,2,2,0,1,-3,2,-4,0,0]),(549,![9,34,19,0,24,16,0,11,-26,19,-40,0,-1]),(1305,![40,0,-15,0,8,14,0,-26,-3,-12,-32,0,40]),(1675,![15,3,9,0,16,-37,40,-3,-8,5,-3,0,-5])]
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
theorem conclusion : AffineWireTree.Solves t16126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16126

namespace W113Vega13.C00.N16127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc3b82e838957bee872a40,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020138020b020406]⟩,⟨2,0xaa182ec1f5df90e28c5c98,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x1d7f1ad40648f96509eb4c8,0x111021000011,[.raw 2 0x357dff5 8 0x134020138020404]⟩,⟨2,0x4d7796b8d32ead94750500,0x1000210101110,[.raw 2 0x1ff7757 10 0x138020104012f020904]⟩,⟨2,0x2add4265707f7e699b9f204,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x8446d1572583f028f8628,0x11012001011,[.raw 2 0x3d77f75 10 0x136020304012c020c04]⟩,⟨2,0x111de52de5d0d2f56425448,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404013402]⟩,⟨2,0x4f979d15e6fa0b646e603c,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201380209020106]⟩,⟨2,0x12672ce2850f17e93a5edb4,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040138020904]⟩,⟨2,0xcd3809b417dfb27d1d48a0,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x24eef1097360a54d4e83ce8,0x1001010101102,[.raw 2 0x1f7775f 12 0x1380137013006012f020104]⟩,⟨2,0xd22b0d977cd83fb8f45048,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x2ecd9dcab7785fac049e1c,0x1110010000112,[.raw 2 0x15f7fd7 25 0x133020b040f380f37053605350a3205310221061d021a0f13]⟩,⟨2,0x43e482a8d5a95897071210,0x10110201110,[.raw 2 0x3dd7f57 14 0x135020104013701330132020b08]⟩,⟨2,0x9b8f2dd3f82dbe5907a7dc,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x2ed7084be6a09f4f750ccc,0x1100120101100,[.raw 2 0x17df75f 10 0x138020b040136020404]⟩,⟨2,0x9fed3f125a034bd79abdc,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020131020904]⟩,⟨2,0xe57f2e7cf6f1dd42d86e4,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x38673f133fa1c9bb7327a8,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x138021937192e012902b62328200a1e521d0a1a1e1614131e0d01ff17]⟩,⟨2,0xd7d0ffe7da927a19deb9a8,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x4a16a80a56b01221b6586c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16127.length) := [(0xfb68c4439c16cecb2ffef4,1,38),(0xc6a8df985fd5eae000bf84,1,39),(0x1f130254f91bbd69735a04,3,40),(0x8a45f4760a29e5683f158,13,13),(0x6e4b8ddef5d1494ff24078,13,45),(0x3c970cee0e46e1bff857374,13,55),(0x216de305fedb250cf0203b8,14,35),(0x2ea1a0732010978f526bb0,14,39),(0x2779532f03ad0cad156b22c,14,45),(0x1768e63d0e38d23bb203e44,14,49),(0x1f342a560cfc813c4839e8,15,16),(0x4014f818da947c404d1e170,15,49),(0x77de1a52c71d479c56922c,15,56),(0xf30eea66edc4549a1df020,16,33),(0xeda45f35e01c8848aa8ff8,17,17),(0xade1d82462df6a7f606860,17,25),(0x4dbe6c2fe7d6fd96c4028,17,39),(0x18edd73c409646e46a3182c,17,44),(0x10c3d2c39a5f04e48c98574,20,44),(0x30800aff99e7dcff314fa84,20,56),(0x31fccd4fc0eeddca1bb478,21,49),(0x301b0a64244c1898418b6e8,22,56),(0xd7b638864a3e54f53212c8,24,24),(0x2ff270ede93ee971bc3a78,24,25),(0x38194bfbbcdf94d65b8358,24,46),(0x1277739080b5eb243cfe618,25,26),(0x30e673d1ae9cca36fec2fa4,25,48),(0x110b2808986211909c4fee0,25,49),(0x18fceb463d97bc6d0daf660,25,51),(0xb5f8407566e8bff6306fa0,26,26),(0xbeee1db84a41874502717e0,26,35),(0x553f4d536ed7ae9ca39d958,26,56),(0x1bb47b59f179efbb5a10200,27,35),(0x1278bcc8a87d7c6671f3cac,28,54),(0xeedd798ed6535bd9e7c6f4,28,55),(0x307bad92cc757d0151a83d8,29,29),(0x5f65c2a0987c13d399d2a,29,39),(0x33be71e3cc77a25230b5c38,29,44),(0x3a08899ff11b1187b09620,29,50),(0xf0ac2e38285efa1cfbfbac,29,53),(0x333e07bfe7b7646888f8174,29,54),(0x4fa03641de9a400b219ea50,29,56),(0x355ed117600e987998d80,31,32),(0x205c7304a2352c9c1b1d628,31,35),(0x221420a00af9e0f284cfaa0,31,49),(0xa7e9f23f9b9a7b539b93a8,32,49),(0x19df6370ba86182bf6216,33,39),(0x159e00a6f94b4147bcee770,33,49),(0xe880e6cd9f9bee2b34af80,33,55),(0x9efe6c0825ef579225fd44,33,56),(0x146e11d76b5b9566ab50044,35,38),(0x16c90296e1cd73b368c21fc,35,42),(0xf143ad0b8ddce23557d12,38,52),(0x2aa776a5ef900542180ca8,38,54),(0x1e20590a2dc573ca605f1bc,38,56),(0x140ad029a6ce5058e4c6a,39,39),(0x7e54a241330ea8c57eb51,39,44),(0x264af7a663cf239c001af2,39,46),(0x56bfc9a17c0d27add49e25,39,51),(0x2ed06cc719c5e7ed0009d2,39,54),(0x8350e45a00e06c224662d4,39,55),(0x276678c88912fa5f782160,40,49),(0x9756756ef579a2d37a87a,40,54),(0x594277fa3b9a32598b67ac,40,55),(0x89d04974882052e397b2a,41,55),(0x415ff1af9f771fae2997ea,41,56),(0x27a66f4bc8f9f3d8fae480,42,51),(0x5d6d48e8867e37e8bc3858,46,46),(0x31d6be85857e4ba003bcb4e,49,49),(0x4098e711ade27d0d8506154,53,53),(0x21f61c371b4fa2cce0d462c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16127

namespace W113Vega13.C00.N16132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x39535b67ffb729f492af2,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1380224040134020304]⟩,⟨2,0x7abc4b108ff9687b2617e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404013402]⟩,⟨2,0x8c783eaa280069d2ba02a,0x1021010100110,[.raw 2 0x1f777d7 16 0x1380137012b020302010a012f020304]⟩,⟨2,0x4702e35d1b43fcb7dc4919,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x6cc0c5544c985009eb88b,0x1000210101110,[.raw 2 0x1ff7757 10 0x13a020104012f020904]⟩,⟨2,0x2f48159e3235b4c89765fc,0x1001010101112,[.raw 2 0x1f77757 29 0xf390f3614322d310a303c2e01270a230a22021a0a125a035019012f02]⟩,⟨2,0x32b7fa462cab0ca81e8478,0x111021000011,[.raw 2 0x357dff5 8 0x13402013a020404]⟩,⟨2,0x161d698cf97ec0582794c,0x1021010100100,[.raw 2 0x1f777df 16 0x1380137012b020308012f0203020106]⟩,⟨2,0x1acaa49d2559aada2b6a4e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x16978418a6df2c6fbb7468,0x1001010120100,[.raw 2 0x1f777df 10 0x13802012f0203020106]⟩,⟨2,0x14499b6b7b79e04454a8d4,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020304012f020104]⟩,⟨2,0x1eb4a74fbc023b8f1aab82,0x110101011002,[.raw 2 0x35ddd7f 31 0x12f0203040f390f36233314320a310a303c2e01270a230a22021a0a125019]⟩,⟨2,0xdf3fae681a48c35f47246,0x120101010001,[.raw 2 0x37dddfd 14 0x12f0201380137012b040302010a]⟩,⟨2,0x88b79af78ab17e5fd941c,0x110201010011,[.raw 2 0x35fddf5 10 0x12f020104013a020904]⟩,⟨2,0xe17f28af65adcaa18f21a,0x110101021011,[.raw 2 0x35ddf75 10 0x12f0203020106013802]⟩,⟨2,0x7b42e1958009cfb9681da,0x110121001011,[.raw 2 0x35ddf75 10 0x1340224020306013802]⟩,⟨2,0x91410811db3dbba81627e,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020904012c02]⟩,⟨2,0x11905faa7fde3f8dfade90,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x17b8a923d8a6d486fc23e,0x1101021010011,[.raw 2 0x177ddf5 6 0x13902013502]⟩,⟨2,0x813696eb6bc97ab143d50,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110137020304]⟩,⟨2,0x24fef4ff6ad0ef89f8cef2,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x24441574aec88098567c0,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0xf869173d6f02065805a6,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x4ffbfa097d0a708774ef4,0x1001011210001,[.raw 2 0x1f75dfd 31 0xa3a14380534142f052e0a2b0a23061904120a061e031e1701370203020106]⟩,⟨2,0x11916b0a2dbf3c8a16dfca,0x120100100100,[.raw 2 0x37df7df 21 0x137020531052b0220021d02190218020d14030a11]⟩,⟨2,0x126ae6f34824103c10cd0d,0x110100200100,[.raw 2 0x35dffdf 17 0x13702012801270a210a1a181946033c0d]⟩,⟨2,0x13afe3ed0f7152eb31fbc,0x1021011010001,[.raw 2 0x1f75dfd 16 0x138012f012b02030801370203020106]⟩,⟨2,0x30e7184d0d450cec0cdc3,0x110100200110,[.raw 2 0x35dffd7 29 0x1370201040a3a14380534142f052e0a2b0a23061904120a065a031e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16132.length) := [(0xdd8fabbb2a2ce04ab3bd60,1,17),(0x1897019949ad44201d74f0,3,38),(0x153a2095befc493888423e,3,40),(0xe2d97a0343fdf57dbf2e,3,41),(0x5495c57b84b364724c78,14,39),(0x263c45492ca31b61d9bbbe,14,45),(0x2d1871a718a699d2efdce,14,49),(0x4893dd4ec8bc9a350dbdfa,14,57),(0xc1f5bf273283c4ea2adb0a,16,49),(0x25111db585c520f2fa534,16,56),(0x461fab1f055868c90fb42c,17,25),(0x60e4ebed6dc6854979c2c,17,39),(0x211b4d04242524ed3a07a8,17,44),(0x2c339d7d0cac9f980d1bb2,17,57),(0x7b5e9af42280229ad0f1ba,20,58),(0x77f3dce3a9ec663a5eb466,21,51),(0x1f16be6fc0609152395f2c,21,58),(0xfbe9b9b38439fdafed0bc,23,25),(0x58677fc1a457d230c30b4,24,25),(0x4bddcf12f6ed00f565c2a6,24,46),(0x338615d72e6ecba1e8e5d0,24,58),(0x1ea9c023c1301a32931464,25,26),(0x4cdee7677213a04a2891e2,25,46),(0x4cbd334e71c3465c51e614,25,49),(0x2719272493f283c26e5bce,25,50),(0xbc7025cfc1a8a0cd6a9d5c,26,35),(0x1f104f2176f0cd768bf3e4,26,46),(0x41d1838322c54f65c1b28e,26,49),(0x1d0cc5ea10ead8250b6bde,26,56),(0x95b4fa9c1686523b95eb18,26,58),(0x2563ab1bc75d5bcef30b44,27,35),(0x514640d23724a7993fa1c8,29,29),(0x2aa2fcfbf81ee7e19c4130,29,30),(0x31ef4ed4bd51f3c42f93c,29,39),(0x6a70d44814f2350c08bebc,29,50),(0x4799ad9caa7bd3c9b57af4,29,53),(0x587066cf6d96ddd3e2ff4,29,55),(0xcf4c02d0f46e96e9b0388,30,46),(0x447fac85d8e60d42889424,30,49),(0x2931667209c89ec4b41550,30,55),(0x3cfe8ae4aa0e7bc12c72c,32,33),(0x10f453b4594f217f4384a0,32,55),(0x5ac731c8a46607d741cf5c,33,35),(0x36c3a0aa0a3689c5818ee,33,39),(0x2f8c90831e5f60a4a1c0e6,33,49),(0x156359da825876ba717074,33,50),(0x1973ce2f18fd82e36384e8,35,38),(0x2ab1ac59d28f0f2ec70f02,35,42),(0x51bcbec0c141741b99d89,38,46),(0x230df412f3618387c804,38,52),(0x337b55af708d64b640039f,38,58),(0x4c0b7836ab2b74f4efc9,39,39),(0x49138c501880c70e83944,39,44),(0x91e79d921803f1bb48ab8,39,45),(0xd8e90a95f1a98b32dbb4e,39,46),(0x1d8d8c8429b55a9ae8d20,39,56),(0x187398342d6be39f6d04b,40,52),(0x48642e241ba0211257f1f,41,46),(0x20eca2983c495b4b4bf4f,41,55),(0x63f25bff9da1cdd0faa6b,41,58),(0x56931d8e8493ca8403a8c,46,56),(0x4eec26273019cd15278436,52,52),(0x27faa6875e87ece02c0d45,53,55),(0xebb624b6fc815c4cbfea60,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16132

namespace W113Vega13.C00.N16133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3164c3e70d3714f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0x4e0e95563d1df5e2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013402]⟩,⟨2,0x1f9ceaea4982f39e,0x1020110101100,[.raw 2 0x1fd775f 26 0x3236553541332332233102280227062006170614019615013a02]⟩,⟨2,0xaaa53cd7a7a68082,0x20110101100,[.raw 2 0x3fd775f 8 0x13502013a020c04]⟩,⟨2,0x3bf2e571ef1c9f20,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x6ddb5b08ab5faa,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201380203020106]⟩,⟨2,0x43d20b54dded1382,0x1001010120110,[.raw 2 0x1f777d7 10 0x138020104012f020304]⟩,⟨2,0xd1d1d6168c6758a,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0xbc82837ff4b8534,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040138020304]⟩,⟨2,0x28862084a117232e,0x110121000011,[.raw 2 0x35ddff5 10 0x1340224040138020304]⟩,⟨2,0x374a51bf4eb2cb72,0x110101021011,[.raw 2 0x35ddf75 10 0x12f0203020106013802]⟩,⟨2,0x168797c5849128c,0x1101021010011,[.raw 2 0x177ddf5 6 0x13902013502]⟩,⟨2,0xf6093a209d8ea,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110137020304]⟩,⟨2,0x5bc00b35b3af4c94,0x1201011010011,[.raw 2 0x1f75df5 8 0x139020137020304]⟩,⟨2,0x11736ac692cc3708,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x4180de32726ec0c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x393a602000f57e50,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0x1ebfdcc1440a3968,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x12f191e3417ea114,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16133.length) := [(0x3a0fdd89f83745070,1,17),(0x2d1e8f6c988231968,1,31),(0xfce8215460aaccea,1,50),(0xfce8215460aaccea,1,55),(0x13e741260052b87cc,3,15),(0xcd3dce35ec8ab9ec,3,25),(0x2a2d28c0f7194c60c,3,32),(0x1fefafd21692d8a6,3,38),(0x26b47a2cb577c616,3,40),(0x8fd5346106444c38,3,41),(0x52c0d49535877ee48,4,55),(0x15746ed3e2fe31d96,13,51),(0x196dc7ac486731ec,14,51),(0xe9028957e8c1bf0,14,57),(0x922c5e5e332ed7f0,15,49),(0x6be3cb809b94ec9c,16,46),(0x1247a47d6049762da,16,49),(0x1ce54213fe95701c,16,51),(0x3b6aefbeedf6f0bc,18,35),(0xd9382cf10c93f628,24,25),(0x16e728ff64f40fbc,24,34),(0x2992965af1f6f5b0,24,49),(0x41d93591964319dc,25,25),(0x33c5155c76e679be,25,46),(0xcbbc6b8abb129636,26,51),(0x3d22cd895ce01b24,29,29),(0x28dba59c334e06c94,29,36),(0x37c0b9b1e7ddbeae,30,46),(0x1ea3dc08c91b086e8,30,49),(0x3d0b20ad51d2c884,31,58),(0x49fa15bb45f95ba0,34,36),(0x10e43d559981c6f794,35,36),(0x1a3119971963925e,35,40),(0x1c27d79268d7c42f0,35,44),(0x6bc0f4628825f4002,35,46),(0x51373a50950655c4a,35,47),(0x1f745566545e7b87a,35,54),(0x1322d06549b9b946,35,57),(0x28245b1d2729ee0ce,36,46),(0x29c2a487208209668,36,47),(0x96e12414c6d36e3fc,36,50),(0x7e20336b660e45efa,36,55),(0xe188e5c8c8ac9b,39,39),(0x31fca0fb930603e8,39,44),(0x20f54bfc023cc9b7,39,46),(0x880e7ffdec99457,39,51),(0x21893cfba6ff2853,39,58),(0x11b767a91f35d619,44,44),(0x1fa16e8d5722e1cae,44,55),(0x5fc324aa724e9e31,45,45),(0x109e68d021f1b52a2,45,55),(0x77f3fb257289cd9,46,46),(0x1221a5baa4938ef96,46,52),(0x34acd8ca145ff4ea0,46,53),(0x1977c25b263511a3,46,56),(0x1ada5b0cf67dda2f2,46,57),(0x1292254a5a4260d6e,47,47),(0x869c89c2c4dd64ed,49,51),(0x4a88d6f7a6a02d53,50,50),(0x15752df5842555c6,51,51),(0x79f6a64bcf054beb,51,52),(0x2a9e3421e97b403bb,51,57),(0x1780529e04dfef3ff,52,52),(0xd6da86c1a4073089,52,56),(0x5d9dcab557fdabce,52,57),(0x1bc7640969e38a2b2,52,58),(0x11507a56913a279cc,53,53),(0x17a5942e564b65547,53,55),(0x1d2cf2298966310dd,54,54),(0x6b81d9934da7421e,55,57),(0xb345ca8fb6cfccae,56,56),(0x8a4585699f70f8d8,56,57),(0x19c151b516208135e,57,58)]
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
theorem conclusion : AffineWireTree.Solves t16133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16133

namespace W113Vega13.C00.N16134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,35069,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,90292,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1380224040134020304]⟩,⟨2,0x2a7de,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013402]⟩,⟨2,0x1b096,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,1050,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,1117,0x1001010120100,[.raw 2 0x1f777df 10 0x13802012f0203020106]⟩,⟨2,30518,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201380203020106]⟩,⟨2,29157,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040138020104]⟩,⟨2,20366,0x1001010120110,[.raw 2 0x1f777d7 10 0x138020104012f020304]⟩,⟨2,57713,0x1010010000112,[.raw 2 0x1df7fd7 27 0x1330205390f340a2f0a2e0f2c0a22041d021904180a1246032317]⟩,⟨2,80162,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040138020304]⟩,⟨2,27812,0x10100201100,[.raw 2 0x3ddff5f 23 0x13902052e052c021e021a041904120210060d0a0b1413]⟩,⟨2,36111,0x20100101100,[.raw 2 0x3fdf75f 22 0x13902012a01290128012701261421141a460d01af11]⟩,⟨2,61721,0x120100100100,[.raw 2 0x37df7df 21 0x137020531052b0220021d02190218020d14030a11]⟩,⟨2,34774,0x1001011211011,[.raw 2 0x1f75d75 17 0x12801270a210a1a181946033c0d013702]⟩,⟨2,5257,0x2010010000111,[.raw 2 0x3df7fd5 12 0x13302013601340132020308]⟩,⟨2,47364,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,40237,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13601340133060132020304]⟩,⟨2,16830,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,48760,0x2110010001111,[.raw 2 0x35f7f55 10 0x1360134013106013202]⟩,⟨2,13635,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x13302053905360f340a320a220420021d0218020d1e030f15]⟩,⟨2,37267,0x120100101110,[.raw 2 0x37df757 18 0x139013601340201080138012f012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16134.length) := [(839,0,0),(2191,0,1),(2408,0,2),(2199,0,3),(1827,0,4),(1857,0,5),(2242,0,6),(2401,0,7),(2386,0,8),(2518,0,9),(2067,0,10),(2045,0,11),(2271,0,12),(1032,1,1),(2084,1,2),(2135,1,3),(2285,1,4),(2137,1,5),(1977,1,6),(2252,1,7),(2178,1,8),(2100,1,9),(2102,1,10),(2112,1,11),(2096,1,12),(0x68a69,1,14),(0x2aa30,1,19),(0x47769,1,29),(0x2e10c,1,31),(58955,1,33),(33069,1,39),(0x1773a4,1,54),(1097,2,2),(2136,2,3),(2171,2,4),(2310,2,5),(1936,2,6),(2059,2,7),(1848,2,8),(1965,2,9),(2209,2,10),(2629,2,11),(1919,2,12),(1069,3,3),(2150,3,4),(2140,3,5),(2147,3,6),(2141,3,7),(2124,3,8),(2145,3,9),(2127,3,10),(2134,3,11),(2111,3,12),(71675,3,20),(0x140c55,3,37),(962,4,4),(1948,4,5),(2527,4,6),(2066,4,7),(2320,4,8),(2346,4,9),(2170,4,10),(1702,4,11),(2416,4,12),(0x82e664,4,36),(1047,5,5),(2065,5,6),(2321,5,7),(2255,5,8),(2366,5,9),(2108,5,10),(2270,5,11),(2095,5,12),(789,6,6),(2615,6,7),(2401,6,8),(2049,6,9),(2073,6,10),(2117,6,11),(1917,6,12),(740,7,7),(1806,7,8),(1861,7,9),(2244,7,10),(2060,7,11),(2282,7,12),(1083,8,8),(1905,8,9),(2152,8,10),(1704,8,11),(2280,8,12),(878,9,9),(2238,9,10),(2286,9,11),(2019,9,12),(1020,10,10),(2112,10,11),(2128,10,12),(1496,11,11),(1946,11,12),(0x1a24d0,11,49),(0x7e17f,11,51),(1044,12,12),(48172,13,46),(64449,13,49),(55079,15,49),(0x2de65,15,57),(0x2a53e,16,44),(10377,16,46),(0x22c11,16,49),(81132,18,30),(0x67eaa,18,35),(0x43879,19,44),(0x400f5,24,36),(0x35e07,24,46),(0x282ea,24,57),(0x4d253,25,36),(0x663c9,25,46),(0x533c6,26,36),(10817,27,57),(13562,28,51),(0x8f44d,29,35),(0xa0c05,29,36),(0x2a2d5,29,52),(0x2bcd1,29,57),(0x3558e,30,57),(0x1e6b2,31,51),(0x56e47,31,52),(0x30326,31,57),(1832,33,39),(0x9458d,34,36),(0x1904e7,35,49),(0x4f47e,35,54),(0x50765,36,47),(0x592c0,36,54),(0xebb8a,36,56),(0x2b2f42,36,57),(52652,39,44),(22377,39,45),(38272,39,46),(46230,39,49),(0x54bc6,44,57),(0xe8a3c,45,51),(0x359e6,46,52),(0x4caa2,46,53),(0x3d084,46,56),(0x4cbb8,46,57),(0x5dbfd,47,54),(0x35a3e,49,49),(0x2fd7d,51,52),(0x1304c0,52,52),(0xffb6f,52,57),(0x3aade,53,57),(7967,54,54),(0x271a5,55,55),(0x3b4a6,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4424,![1,-1,-1,0,2,0,-4,3,1,-1,0,1,-2]),(460,![8,-11,-9,0,24,-3,-40,32,13,-5,-3,9,-17]),(650,![40,-3,-20,0,21,21,0,-31,-22,-37,7,4,-6]),(1966,![0,2,-19,0,15,-6,7,1,19,-3,-2,-40,11])]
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
theorem conclusion : AffineWireTree.Solves t16134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16134

namespace W113Vega13.C00.N16135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x190bad1c63e7bb4c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0x1a45992bc946828,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x3a12b62072dcee8,0x110101010002,[.raw 2 0x35dddff 12 0x12f020136012e012b020308]⟩,⟨2,0xe08e34a6e2c623c,0x110201001011,[.raw 2 0x35fdf75 23 0x13802053705331430192c0129021d02191a18020e3c13]⟩,⟨2,0x31f8e71ec3519e8,0x120100100100,[.raw 2 0x37df7df 21 0x137020531052b0220021d02190218020d14030a11]⟩,⟨2,0x166350b8c8af80fc,0x110100201100,[.raw 2 0x35dff5f 24 0x137020304012a01290128012701261421141a461901af11]⟩,⟨2,0x8aad0fc64b98360,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x28581aa5f45e198,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x4d87e9e3bc3e134,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x103b0596dc345878,0x1001210110100,[.raw 2 0x1f775df 23 0x53705331430192c0129021d02191a18020e3c13013802]⟩,⟨2,0x6b30752ff977044,0x1021011010011,[.raw 2 0x1f75df5 21 0x531052b0220021d02190218020d0a0f0137020304]⟩,⟨2,0x297a34aaac84754,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110137020304]⟩,⟨2,0x4ab17342a037954,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x63fd04ea53e5260,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x54f86a9f2fa3468,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16135.length) := [(0x29d68b30c9fd1be8,1,18),(0x590961072b369f0c,1,44),(0xcf85f1e5d6ca7fc,1,47),(0x104aa13beb85ea8,1,50),(0x75e576661d45d8,3,39),(0xc4c563f63430944,3,41),(0x16518b6218719ec8,7,24),(0x7961927baeed6e84,7,46),(0x98fb95066e15b640,7,55),(0xc75575bedafd148,13,47),(0x258ef4068269380,13,51),(0x29123314dc1dba28,14,51),(0x128e7c7ce7418fe4,15,51),(0xc0ce1477d845030,16,49),(0xa664410c5869e0,17,39),(0x1d3f76c8fc7a55b0,17,44),(0xb68b198a5d126f4,17,51),(0x190b133868c46f8,22,49),(0x173da4ff946fba20,24,24),(0x16b89d4d7cbf0528,24,25),(0x61fa2ec8e8b02c,24,40),(0x842e1e48f4a9596c,24,52),(0x4db66ceac0293d0,25,25),(0x18f0658803e7a28,25,26),(0x151ff1e0159eb3f0,25,29),(0x528e022eea7095d0,25,46),(0xb803eebabe545dc,25,47),(0x66af69950a36a244,25,49),(0x7d51eab3a617e10c,25,50),(0x18719fac24090fac,25,56),(0x10f3c0801531accc,26,51),(0x2861f0c5333ff674,26,56),(0x5a07f7c0c4bcc968,29,36),(0x14167e855d91e56,29,39),(0xb9ec30d1e00058,29,40),(0x27f93065180ae078,29,44),(0x2ba8b0cf7caed578,29,52),(0x144777d79ba3eec2,29,56),(0x3cb202adbb3dacc0,30,49),(0x27e4056a5abdcec,30,55),(0xc30e1ac18204be8,32,35),(0x11b63d98db441014,32,51),(0x17dd71c26a618e90,32,56),(0xee5858604577ee,33,39),(0x1836994d1f5ddf0a,33,51),(0x2f35b03f6cf4cac,33,54),(0x314ca5849cf38c86,33,56),(0x2dbf553d79966d8,34,36),(0x44f3d237d91d4f40,34,47),(0xe473e89c2ada502c,35,44),(0x6a397eb14c007c4,35,53),(0xa002b3f4941a8850,35,56),(0x8a567ae8323f928,36,47),(0xfcd9439c1b4fb560,36,55),(0x11a25658e3ac517,38,51),(0x1813cf7b5bd4e0,39,39),(0x22891bc5e073f47,39,44),(0x3dfa7d7ded33efc,39,46),(0x1e2ea182a5c4160,40,49),(0x4be21e322770d,40,51),(0x22efa59d9163a6,40,53),(0x2a478ab78371c46,41,49),(0x59b841bdb51607b2,44,50),(0x1ed08ed5f679f320,44,55),(0x526ab61bf5fbde4b,44,56),(0x296e7aa397203bac,45,46),(0x2f017c9f991da106,46,49),(0x6f4930ef6d82416e,46,52),(0x28b5fae0187b9cde,46,54),(0x21b09fb6825f9506,46,56),(0x3bd0e3ed7e16a132,47,56),(0xa2a92a1e65331ae,49,55),(0x966e6fa89cbde1e2,52,52),(0xb312dae71953916,52,53),(0x31468e7463246f5c,53,53),(0x305191bc9ac59224,53,55),(0x617670db715b799a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16135

namespace W113Vega13.C00.N16137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xa26735059551e4da1014,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x4cffb77804fcaf6b1cf96,0x2010010001111,[.raw 2 0x3df7f55 8 0x131020132020b04]⟩,⟨2,0x23d12cd5dab87a3e1f232,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x8852197d027f5644eae92,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x514c976e539de141fbba,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040132020304]⟩,⟨2,0xc9f9c2d32cf39e7ef504,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x254d316cd137503807fc,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x1c809fa0c6f71097a918,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0x44c94167d0f08771a44d6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x14fc3494050f089a3e022,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x3a3fdd27f08d44717b40,0x110010200111,[.raw 2 0x35f7fd5 10 0x12d0222040132020304]⟩,⟨2,0x1028dc13e4e9a9923b00,0x120101010001,[.raw 2 0x37dddfd 16 0x12f020138013201310223020902030c]⟩,⟨2,0x28931d4f2f217e51af12a,0x110101010002,[.raw 2 0x35dddff 29 0x12f020f370f36053228312d2e01270a230a22021a0a1214090a034119]⟩,⟨2,0x242b9d0cb31e37f155eee,0x110101011002,[.raw 2 0x35ddd7f 31 0x12f0203040f3714362d3314320a30412e01270a230a220a12020d140b5019]⟩,⟨2,0x13490ddeda27645df04cc,0x1001010100112,[.raw 2 0x1f777d7 31 0xf3714362d3314320a30412e01270a230a220a12020d140b5019012f020304]⟩,⟨2,0x2f7ca6ad196e220463cec,0x1001010101112,[.raw 2 0x1f77757 29 0xf370f36053228312d2e01270a230a22021a0a1214090a034119012f02]⟩,⟨2,0xee3f8fd27f06bb602ab2,0x1010010200110,[.raw 2 0x1df7fd7 31 0x138013201310223080a3405320a2f0a2e0a2c0a22021d021806123c031915]⟩,⟨2,0x901203041ebbb4dec9e2,0x1010010201110,[.raw 2 0x1df7f57 33 0x13801320131022302030a0a3405320a2f0a2e0a2c0a22021d021806120a031915]⟩,⟨2,0x343aa15475fd3a4c40c0,0x110201010001,[.raw 2 0x35fddfd 31 0x12f0223380f370f3628321931232e01270a22021d0218021406125003321b]⟩,⟨2,0x8b853da35e65cf7c5b84,0x1021010100110,[.raw 2 0x1f777d7 16 0x13801320131022302090a012f020304]⟩,⟨2,0xccf02b6eda75aa921cae,0x1021010101110,[.raw 2 0x1f77757 16 0x138013201310223020902030c012f02]⟩,⟨2,0x14e5e65a0f40e31e6d56,0x1001210101110,[.raw 2 0x1f77757 31 0x23380f370f3628321931232e01270a22021d0218021406125003321b012f02]⟩,⟨2,0x173184bcdc98754de03e6,0x1020010100110,[.raw 2 0x1ff77d7 16 0x13801320131022308012f0209020306]⟩,⟨2,0x934f6514616c47c7266e,0x110210000110,[.raw 2 0x35f7fd7 21 0x13802053705350f320a31052e0221021c06121411]⟩,⟨2,0x23b6e94cc33fa58373e2e,0x110210001110,[.raw 2 0x35f7f57 30 0x138020304018c3301fa32372f552e012a1621161c0a1a1617381202b115]⟩,⟨2,0xd9d9fbe9697e76405752,0x120110000110,[.raw 2 0x37d7fd7 16 0x1380201320131012f0223020902030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16137.length) := [(0x8124c15326406ebd9fd6,1,38),(0x3a34a7b3d2d38f803ba8a,3,38),(0x7a15804a84c12832d70b4,3,40),(0x28c53108d917c8008e518,13,36),(0x12eb8645923425046d47c8,13,46),(0x568c184826c80df7b5a54,13,55),(0xd652e2973ad499aacd73e,14,49),(0x4fca1a82630f11347f526,14,50),(0x1018081785ede15c684072,16,51),(0x13276772acd0b81cad0c08,17,35),(0xd79d0f43700fac7077b0,17,39),(0x11af81c437d39d5a507a62,18,50),(0x259fcd46d2f3add4e717c,19,54),(0xf851d4cee67f3f45f5a90,21,35),(0x3a2f038fd36af73a1937c,21,55),(0x8b57297572c2caae2b7d4,21,56),(0x7720836db5fb91b7e2030,22,49),(0x2e438b85a947a110d74cc,22,55),(0x1b77ec132771ed519dbc4,22,56),(0x9715f59ff64715bfbda9c,24,25),(0x159f98443148fb2285aeac,24,35),(0xd38b80c3624447037cfd0,24,36),(0x608f7cf0604cfe6c31ee,24,39),(0x171cbda0c456007769270,24,52),(0x1a02ee74418a189137f38,25,32),(0x61ff700898a6c4148c036,25,47),(0x13bad423efd5bbed32e634,25,51),(0x20558f38a3039900ddcd7c,26,35),(0x23a67b1eed8682b79da6,26,39),(0x16d8a5ca6e44c7670bfd56,26,56),(0x1a4b539a632ed510375b2,27,50),(0x1b5d44b8f92ad2a883b1f6,27,56),(0xf23261cda3db3d00a1048,29,36),(0xafd3b51f7831fe5006ee,29,39),(0x8e09f4d34f0cc86cd3b8,29,40),(0x347677d339182158d5a0,29,50),(0x2f29ac3281556467e1efe,29,56),(0xb4a80ac51fa3721a232f4,30,35),(0x10104bca3b3751dd8bda44,30,51),(0x95431e010b282d6c04118,31,35),(0x84c9fe80b3d1226234da,32,39),(0x5d81b896e4a6e264f1d64,32,55),(0x178d91a5b39995d8dcb684,33,35),(0x14e98da8529718c21147c2,33,55),(0x1f9f3536c057e8fff82994,33,56),(0x1b44672f0bd438eee5234,35,38),(0x4a918d56bfb65ed80b7d0,35,42),(0x5a5c48b3d51f68aabc10,38,46),(0x1900149eca0f84e66c717,38,49),(0xb0bdbbb080baa9cf9ecc,38,55),(0x2f09732f7dd7cf2d5fb81,38,56),(0x1284aad4cb54e5fd66750,39,44),(0xcdd69d5049860d2cfcd,39,46),(0x660071bd5394ce70a03e,39,51),(0x3c5e0c8460098b03c0ee,39,55),(0xfe2ffbe18f4e01a00d71,40,46),(0xeb2dfb7a0321fc3ac67b,40,47),(0xd7edf15e7d40929a2ee4,40,49),(0x2122d1b6d8f38fbd7fc2,40,50),(0x2d178696081fedfdc192,40,53),(0xd6f19d19cac59a51f621,41,55),(0x349f7568b41a8ba6ec06,42,50),(0x225ddb700d32b818f6f8e8,47,47),(0x62fb14d18650acaf5afab,49,49),(0x24946d917f5fa6190c171d,53,53),(0x2dc05cb42adf785719926c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16137

namespace W113Vega13.C00.N16140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x8ea45a0f22e331c8dc,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0138013206]⟩,⟨2,0x5ec4b8b6bdd14e4fac,0x2010010000111,[.raw 2 0x3df7fd5 12 0x13302013a01380132020b08]⟩,⟨2,0x8f26c093c1d1c4e308,0x1010010000211,[.raw 2 0x1df7ff5 23 0x133020a3a0a380534052e052c0220021d021804110f13]⟩,⟨2,0x4e9fdb11dfc30f51cc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390136013506013402]⟩,⟨2,0x194320138291845b50,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0xac9b775f986a3a920,0x111021000011,[.raw 2 0x357dff5 10 0x1340201390136013506]⟩,⟨2,0x108d172a1eef2d8d4,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x366ab449afc5df2c8c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x519dd6318c33af9f1c,0x10120101100,[.raw 2 0x3ddf75f 8 0x135020139020b04]⟩,⟨2,0x37503e67bf75b2c906,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02023a01380132013002230a]⟩,⟨2,0x2bd53bd65bb61ea534,0x110101010002,[.raw 2 0x35dddff 27 0x12f02053a0a380a370a3619310530232e01270a22041a08123717]⟩,⟨2,0x46f3a406ea27190030,0x1010010201110,[.raw 2 0x1df7f57 31 0x13a01320131022308053a053405320a2f0a2e052c0a23021d021806121415]⟩,⟨2,0xdbcaedf3f66514ad2,0x1001010101112,[.raw 2 0x1f77757 27 0x53a0a380a370a3619310530232e01270a22041a08123717012f02]⟩,⟨2,0x325cf18890a4da7bd0,0x110201010001,[.raw 2 0x35fddfd 31 0x12f02283a05380f370f3628321931232e01270a22021d021802140612321b]⟩,⟨2,0x686eabae5643e49b78,0x1021010100110,[.raw 2 0x1f777d7 16 0x13a01320130022308013a0138012f06]⟩,⟨2,0xe93995f4a84bf2ff2,0x1020010100110,[.raw 2 0x1ff77d7 18 0x13a01330132022308013a0138012f020908]⟩,⟨2,0x19f764464ec5f4c9e,0x1020010101110,[.raw 2 0x1ff7757 14 0x13a01320131022308012f020904]⟩,⟨2,0x64d03d28eb7a86ae4e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020135020b04]⟩,⟨2,0x505f4deb9c0b258e0,0x11211000011,[.raw 2 0x3d75ff5 16 0x23a01380132012f012e012b0c013602]⟩,⟨2,0x5ae04d79b00b13dca,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013a0138012c06]⟩,⟨2,0x443a765076f93d21ca,0x110210001110,[.raw 2 0x35f7f57 31 0x13a021938553301e1326e2f552e012a16210a18161716160a132e1202b119]⟩,⟨2,0x1f5f01ddb82505b3e,0x110110002110,[.raw 2 0x35d7fd7 6 0x13a02013802]⟩,⟨2,0x14d2fd4541b4f654bc,0x120110001110,[.raw 2 0x37d7f57 32 0x13a0201963819357d334b3219304b2f0127042601c8233222321d0a1601c819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16140.length) := [(0x1f26db57b201495bc,1,38),(0x20501c1a0fb638c9aa,1,39),(0x29982853f8d00a09fe,3,40),(0xe5f74bf9cc9184842a,13,46),(0xa274ae584f078bf316,13,55),(0x86c035b33c715840e8,13,57),(0x299e4a3682024dbcda8,14,35),(0x735502ac473fafa6ce,14,49),(0x5afa27e67c295ffd8,14,51),(0xb1391ff1f8d652b662,14,57),(0x1b3b5d839fab9c4460,15,46),(0x933c0984a4ee3f6bc8,15,49),(0x26c8e210ca0d57bcfa0,17,35),(0x235f0ac3fd4bad4c7e,17,39),(0x13c9395c8d89f64c934,17,50),(0x2ca0c98a0e092a3fa4,17,54),(0x3174b60bca4c8653bc,19,24),(0x483e8d0b1f0493e1fc,19,54),(0xc4628282a663565d16,20,58),(0x44dbd4d204229d268,21,51),(0xdba5e451dee0363fd6,22,58),(0x15d0673c2cf857008,23,29),(0x9d17eee43fa73e67d0,24,25),(0x18b8ccd3ef4e38dd6c,24,36),(0x1c9d3fec0e487752c2,24,50),(0x5bb2e0ac2b012c8f90,25,26),(0x16a9fc673cdd4dc2458,26,35),(0x18e0fc6ee0ad2a87b0a,26,51),(0x3e8e4c4a3a051c3b88,26,54),(0xb2af6fb9ae3d270926,27,58),(0x56c22b2cff357ce6bc,29,31),(0x100598c43c66184730,29,39),(0x4127ecd0c2b27889a,29,40),(0xbe6e0000356c01cc36,29,44),(0x75e67d17ae2f8db426,29,53),(0xac066da92c9d7d459a,30,49),(0x935c14a09eb17684a6,30,51),(0x21ec1dd6733ce8d49a0,31,35),(0x7cbac5b9ff35ed3122,31,49),(0x121173130ed2338d852,32,44),(0x1031a420047111d8de2,32,55),(0x63a0d349583da0077e,32,57),(0x38d79cb379ac944b1c,33,51),(0x1f945f11ebe26dadcb8,33,57),(0x1a4879c721753fd3cc4,33,58),(0x197d0970a3aec740e8,35,39),(0x4ea16a6def255cd3d6,35,42),(0x15dc555424f399db7e,38,46),(0x5e7d83a2268684869,38,49),(0x82e4670bda9e7cd57,38,51),(0x54c9a8463f6feaaf9,38,57),(0x55ba0a337a07680ac9,38,58),(0x2d25ee48caee65b890,39,46),(0x6ff76338c27950ae,39,50),(0xe432dbd94065af6c9,39,51),(0x118f03497d46f32004,39,57),(0x125951220e28f4e22f,40,46),(0x1f633b1201f1b0bb3,40,47),(0x2173ba70683d4425e7,40,56),(0xfc1f6b0439d4779ad,41,46),(0x130d259085d3f32bda,41,51),(0xeb2f08d2ed1dc5501,41,56),(0x89bc9f7cb7761f7dd,42,50),(0x226bf2c7ad5b316d17,42,51),(0x2c09d7c255ca16091e,42,58),(0x265946711d09a628f56,47,47),(0x137d54dafdc99f86d77,50,50),(0x37b396344610053f32f,53,53),(0x3c143e8e88b0c76abb2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16140

namespace W113Vega13.C00.N16141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6ea38bc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390136013506013402]⟩,⟨2,0x1abe73b,0x111021000011,[.raw 2 0x357dff5 10 0x1340201390136013506]⟩,⟨2,0x652eaca,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0x5a3decc,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13502013a020b020106]⟩,⟨2,0x4ccb66d,0x110101010002,[.raw 2 0x35dddff 25 0x12f0205380a370a361e31232e01270a22041a08120a093715]⟩,⟨2,0x325561f,0x110101011002,[.raw 2 0x35ddd7f 27 0x12f020304053a0a39143619330f302d2e01270a22041908124115]⟩,⟨2,0x1cb88b,0x1001010100112,[.raw 2 0x1f777d7 27 0x53a0a39143619330f302d2e01270a22041908124115012f020304]⟩,⟨2,0x33112a5,0x1001010101112,[.raw 2 0x1f77757 25 0x5380a370a361e31232e01270a22041a08120a093715012f02]⟩,⟨2,0x5778631,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x12872f5,0x1010010000112,[.raw 2 0x1df7fd7 25 0x133020a3405320a2f0a2e0a2c0a22021d021806123c031915]⟩,⟨2,0xd4fee5,0x1010010001211,[.raw 2 0x1df7f75 8 0x13102012c020904]⟩,⟨2,0x772656e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020135020b04]⟩,⟨2,0x1831773,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013502]⟩,⟨2,0x1c0d15d,0x10110201110,[.raw 2 0x3dd7f57 10 0x135020104013a020b04]⟩,⟨2,0x2301019,0x110110201110,[.raw 2 0x35d7f57 10 0x135020b020106013a02]⟩,⟨2,0x2ed348e,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0xecf235,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0x3988b92,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16141.length) := [(0xb7716,0,0),(0x16efc3,0,1),(0x16f306,0,2),(0x16f1d4,0,3),(0x16ef19,0,4),(0x16f252,0,5),(0x16ef97,0,6),(0x16f024,0,7),(0x16f455,0,8),(0x16ef45,0,9),(0x16f3bc,0,10),(0x16f213,0,11),(0x16f1a6,0,12),(0xb79ab,1,1),(0x16f44a,1,2),(0x16f182,1,3),(0x16f0ef,1,4),(0x16efbb,1,5),(0x16f4a4,1,6),(0x16eb90,1,7),(0x16f20e,1,8),(0x16ed2f,1,9),(0x16f1c5,1,10),(0x16f4c8,1,11),(0x16f480,1,12),(0x2231b7a2,1,14),(0x3f5294ae,1,17),(0x110ac6fb,1,24),(0xfb8e4f3,1,47),(0x10829e7f,1,51),(0xb78f7,2,2),(0x16f123,2,3),(0x16f333,2,4),(0x16efe0,2,5),(0x16f4c5,2,6),(0x16ef4e,2,7),(0x16eea6,2,8),(0x16f176,2,9),(0x16eec0,2,10),(0x16f285,2,11),(0x16f2dc,2,12),(0xb788b,3,3),(0x16f1b8,3,4),(0x16f12a,3,5),(0x16f151,3,6),(0x16f12b,3,7),(0x16f140,3,8),(0x16f14c,3,9),(0x16f145,3,10),(0x16f156,3,11),(0x16f121,3,12),(0x7502cad,3,15),(0x1912cfbc,3,16),(0x4db6fdd,3,38),(0x35f151c,3,40),(0xb77fc,4,4),(0x16f0ae,4,5),(0x16f203,4,6),(0x16ee4f,4,7),(0x16f421,4,8),(0x16ed87,4,9),(0x16f351,4,10),(0x16f334,4,11),(0x16f2b7,4,12),(0xb7981,5,5),(0x16eef2,5,6),(0x16f454,5,7),(0x16ef8d,5,8),(0x16f4d9,5,9),(0x16f16b,5,10),(0x16f05f,5,11),(0x16ef6f,5,12),(0xb7a91,6,6),(0x16ebd5,6,7),(0x16f37e,6,8),(0x16ec65,6,9),(0x16f0ad,6,10),(0x16f396,6,11),(0x16f48c,6,12),(0xb7a43,7,7),(0x16f3b4,7,8),(0x16f254,7,9),(0x16f5dc,7,10),(0x16eff9,7,11),(0x16ee80,7,12),(0xb164b249,7,49),(0x149e1cb7,7,51),(0xb774e,8,8),(0x16f38a,8,9),(0x16ef6c,8,10),(0x16f064,8,11),(0x16f0f0,8,12),(0xb7872,9,9),(0x16f4e7,9,10),(0x16f1d2,9,11),(0x16eff2,9,12),(0xb7780,10,10),(0x16ee4f,10,11),(0x16ef9c,10,12),(0xb781e,11,11),(0x16f217,11,12),(0x4d503c62,11,35),(0xb7959,12,12),(0x1517c7cf,13,46),(0x8103dd4,16,49),(0x9f00535,18,35),(0xb8aa691,24,35),(0x11d6fe27,24,36),(0x5e70cc,24,46),(0x30e5181,25,54),(0x21c86b4,26,51),(0x3ccab2c,29,31),(0x6f9da3b8,29,36),(0x3a0701,29,39),(0x4f3d810,29,45),(0x760dc6f,29,46),(0xff47bf0,29,52),(0xcb8c954,29,53),(0x174a80c9,29,55),(0x122fc2f6,30,49),(0x7481447,31,34),(0xdd07adb,31,35),(0x8650657,31,49),(0xf391c5,32,39),(0x2187687a,34,36),(0x10639ccc,34,49),(0x13a311d2,34,51),(0x5d5a268,34,53),(0xf71c8ee6,35,36),(0x3e830f,35,39),(0x7ed49d41,35,46),(0x1e2ad8bd,35,52),(0x2d3f7652,35,55),(0xdd54cc7,36,50),(0x3c394378,36,54),(0x5a83d0,38,46),(0x30e2f11,39,46),(0x92ffb5,39,47),(0x1e406ea,39,52),(0x2912bc,39,53),(0xf5496dc,43,46),(0xbc9e747,44,50),(0xaf54911,45,49),(0xc02cf8a,46,49),(0x656f21,46,50),(0x1eb634a2,46,53),(0x269a96c2,49,49),(0x175c52fb,49,53),(0x1742bbf1,51,52),(0x15533116,52,52),(0x15b78c9,53,53),(0x8e63cb3,54,55),(0xc16a6be,54,57),(0xa724326,55,57),(0x3d6f9478,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72589,![16,-14,-6,0,-4,22,0,-2,-28,-24,-13,40,25]),(0xb8873,![16,25,-3,0,11,15,-5,26,-30,35,-40,-11,-9]),(0xd807b,![14,-17,-14,0,8,9,-10,-2,18,-12,8,-40,-16]),(0x2a9a78b,![4,-2,-1,0,2,2,-4,-3,-1,-3,-2,3,4]),(0x9594f,![35,2,-27,0,40,-34,36,12,-35,22,-17,-18,7]),(42312,![7,3,-3,0,-12,35,-32,32,-25,40,-21,-6,-18]),(0x8ff3f,![1,-40,-26,0,-7,7,-29,32,17,9,29,-23,-22]),(0xb62d23,![0,2,0,0,3,-1,0,2,0,3,-3,-4,0]),(0x9d388,![30,2,-30,0,-9,-10,24,12,-40,28,8,18,-10])]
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
theorem conclusion : AffineWireTree.Solves t16141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16141

namespace W113Vega13.C00.N16143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x5d55ca6830ae82aedc,0x111021000011,[.raw 2 0x357dff5 15 0x13402013a0137013601350224020b]⟩,⟨2,0x121b3914c13947aed0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0x6e1d16e1b23f33b394,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x54b6d98bd7a2c9b63dc,0x1000120111100,[.raw 2 0x1fdf55f 15 0x13a0137013601350224020b013402]⟩,⟨2,0x1002409768d798e2618,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013a020304]⟩,⟨2,0x334d38bd4a6fc1022a0,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02012f0203020106]⟩,⟨2,0x2c28cc190ca29fb051c,0x110121000011,[.raw 2 0x35ddff5 10 0x134022404013a020304]⟩,⟨2,0x257f5112d9400bc60fc,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0x13b957999c101b102a4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x35eab27a03ce3d9400,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104012f020304]⟩,⟨2,0x6b8a93f7a5001120d4,0x1001010101112,[.raw 2 0x1f77757 27 0x5380a370a3619310530232e01270a22041a08120a033717012f02]⟩,⟨2,0x1bef74143f68eb82470,0x110101010002,[.raw 2 0x35dddff 27 0x12f0205380a370a3619310530232e01270a22041a08120a033717]⟩,⟨2,0xe4d7106f19bc263c4,0x1021010101110,[.raw 2 0x1f77757 14 0x13a0139012b020302010a012f02]⟩,⟨2,0xcb202496f833f4c144,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x83963320229b46f8e0,0x1010010001112,[.raw 2 0x1df7f57 23 0x1310205390534052f052e052c021d0219021804120f13]⟩,⟨2,0x3db137fe98e9b0ea6d4,0x110110200110,[.raw 2 0x35d7fd7 14 0x13a01390134022402010a013802]⟩,⟨2,0x2523572c775fa10efbc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x322b2ddfd421befde5c,0x1001010211011,[.raw 2 0x1f77d75 12 0x1370222040139012c012b06]⟩,⟨2,0x22a53388f555e102b60,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020132020304]⟩,⟨2,0xacf2d15d589c0935e4,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x1330205390a340a320a230220041d0218020f1e030f13]⟩,⟨2,0x36710112d2430fcab2c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x1ad7a2a5fb1c2b17b9c,0x110110200100,[.raw 2 0x35d7fdf 14 0x13a013901340224080138020104]⟩,⟨2,0xb01a2229527f11933c,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x269009885db7af34d34,0x120100101100,[.raw 2 0x37df75f 19 0x139020531052b0220021d02190218020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16143.length) := [(0xe990a49444da07574e8,1,29),(0x147e53527ceb53a0aac,1,39),(0x46970279359d890b9810,1,54),(0x15e9518f1482e307404,7,49),(0x746c746e1dafb0a1dc4,7,57),(0x434e70bf2d0822d84a0,13,29),(0x5684517fc67129aa930,13,46),(0xd1aa34b6558123fdd70,13,51),(0x759c2e127335c911304,13,57),(0x47fce6c88269a7ac8,14,39),(0x7a3b850dfed1283549e,15,51),(0x6b88ee15aa4e70afd0,16,29),(0x168d4c3d8ec06985364,16,49),(0xa59c56631506ef32e4a,16,51),(0x7bcb4ffeb4256e89f20,18,35),(0x63f827e3b0f0f3eca48,18,55),(0x10b5c6448601f6e318,23,50),(0xbbef93e062a0efe8b8,23,55),(0xae6f7f7f8cee95bbac0,24,34),(0xc84ec7ae7aeeee3a454,24,49),(0x10e858a1f319e0592654,24,50),(0x61e93f0340ceb068680,24,53),(0xbeaf2ae62ca60e32f40,24,57),(0x579334fd75b86efc58,25,29),(0xebd529623b32baa3b18,25,46),(0xdb94b835186ae9a8604,25,49),(0x6d298c9a1373fd51864,25,50),(0x11cef523213b0186cef4,25,55),(0xdaf00479a64d1576dc,25,56),(0x92ad9dd11142a32e6d4,26,51),(0xc0241e209926fe4060,27,51),(0x3986f59e16d85c2d9480,29,36),(0x69fe706a14d80cb1ae,29,39),(0x551a8d427fde2a8ad64,29,52),(0x3aecc2111db22fa644c,30,49),(0x446824a1287040546b4,30,51),(0x79dfee94e3cad499ba0,30,57),(0x83033f22f6ea4658718,31,35),(0x5e007e3d6f7ad3ca260,31,51),(0x24e0574c185ba6d0030,31,57),(0x44f3e90741d75108be0,32,36),(0x27928f55fdbbde937a,33,39),(0x23e1d205e75adde07b10,35,36),(0x964e8bb660d5567b88c,35,46),(0x434cc88800b37a01f914,36,56),(0x873dd9eb67721b9dab,38,51),(0xe430f4dfecb480b34,39,39),(0xb86e913017be97e587,39,44),(0x1e024b5b85a94901b96,39,45),(0xccfaad5678be507960,39,46),(0x3c8064a41a0704a57e,39,54),(0xb5ffcebbe23443077c,39,55),(0x77fdae0cdc9dbcd72a,39,58),(0x1a89836aedf1e767846,41,57),(0xabf21108836b281846,43,46),(0x1a7bf1adbea0b17f31ae,44,50),(0xf7e4abfcbfd0e460b6c,44,57),(0x185d363ec69c7195a8bc,45,51),(0x78b3f898868a47c7bda,46,52),(0x102ee34de083b1b846a8,46,58),(0x102f94e2f6dd0799f934,47,50),(0x62ee2ecbb8b8b84f96e,50,54),(0x5c75dbad295ffe04118,50,55),(0x8144082926458c338a8,50,56),(0x2f090e5aeefff003658,52,52),(0x130a5816148e6a176a9a,53,53),(0x1cde5c5ea4ea104535c6,54,54),(0x9e6494899c6bb57392c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16143

namespace W113Vega13.C00.N16144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x356eb1508e975418d53580,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013602]⟩,⟨2,0xa389b699a1fcef549d840,0x111012000011,[.raw 2 0x3577ff5 12 0x1340201320131012c020308]⟩,⟨2,0xb11a14069dee1b17ee300,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x527ee7a1d58f2ed684d40,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013402]⟩,⟨2,0x3054137fc32d9a88c6dec0,0x110201001011,[.raw 2 0x35fdf75 27 0x13a0205390a3305320f30052e192c0129021d1a18020e020d3c17]⟩,⟨2,0x186c28b26be35ee6f1e980,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0xb403731f1ed37251756c0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x1577dfc7e58a5edeb80ec0,0x1000100111102,[.raw 2 0x1fdf55f 27 0x53a053914380f360f33052f0a2e14240221021d06181917013402]⟩,⟨2,0x319db47f19e59272816580,0x110101001012,[.raw 2 0x35ddf77 23 0x13a020538053605330a2f0a2e0a230618020e020d0f13]⟩,⟨2,0x419a2b588d2daed58ae00,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4dfc613ca2c296bffe1c0,0x110201010001,[.raw 2 0x35fddfd 27 0x12f020f3a0a370a360a3305320f2e01270a22021d0a180a011e17]⟩,⟨2,0xd51ade13fca4f96611240,0x1001210110100,[.raw 2 0x1f775df 27 0x5390a3305320f30052e192c0129021d1a18020e020d3c17013a02]⟩,⟨2,0x1c921c240b8e8cf70f41c0,0x1001010110102,[.raw 2 0x1f775df 23 0x538053605330a2f0a2e0a230618020e020d0f13013a02]⟩,⟨2,0x37460a37c919ee13ca60e,0x1010010000211,[.raw 2 0x1df7ff5 21 0x133020534052e052c0220021d0218041114030f11]⟩,⟨2,0x44b2f76270c5783c9fb00,0x1001210101110,[.raw 2 0x1f77757 27 0xf3a0a370a360a3305320f2e01270a22021d0a180a011e17012f02]⟩,⟨2,0x1a5696a6d457005f1dc480,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x3485b2892052eb5b32f00,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0xe7d72d7f3732206a86140,0x1001010211011,[.raw 2 0x1f77d75 12 0x13702220401390132012d06]⟩,⟨2,0x11ef20e5d77fa9c98d6932,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020132020b020306]⟩,⟨2,0x10982b74b8dc474f7ca8c0,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013202]⟩,⟨2,0x8b99fce155283374eb400,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x1330205390a340a320a230220041d0218020f1e030f13]⟩,⟨2,0x145e595e8d69a65ad86680,0x120100101100,[.raw 2 0x37df75f 19 0x139020531052b0220021d02190218020d0a0f]⟩,⟨2,0x45e974c28e9a3a38335c00,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16144.length) := [(0x4e0a67736d28a07d5d82c0,1,56),(0x18fe8184cc18131f4480c0,3,40),(0x77160851da041b24448f40,13,49),(0x51da8961ce4b1490445540,13,51),(0xb45ba07cf70bb55d43d300,15,57),(0x21c88836ec87f1d37a2c80,15,58),(0x390be4d2c466a55f60c80,16,24),(0x2edf5327e10c47e46cdac0,16,58),(0x529022751f1c102788800,17,39),(0x8dd7ef449e2554768ef580,17,44),(0x5df42e07744a52ce066ffa,17,51),(0x55192cb928c1a41e485c0,19,44),(0x3d879ca907662676ccaf00,19,55),(0x287c289bd4e7c7c340adc0,20,55),(0x29f2ddf215390eacb85380,21,44),(0x56b0add6bbe7eb066fedf4,21,51),(0x27d76e07fafaa4c3c04400,22,44),(0x149b6c180458e756d55380,22,55),(0xafb8bd2fe3625b0964a00,24,24),(0x111d228c7da1bc0f73f880,24,25),(0x32cea2d16b67d14363140,24,39),(0x3fc3591c3292f323548c0,24,40),(0xda8233aba52f14f6c99e80,24,52),(0x200bfe33af07b142e5e540,24,53),(0xe3a8857c1f6630651279c0,25,46),(0x2d923fb1d2752ccfff7540,25,47),(0xce45bcc3dc2e49dd9c4340,25,50),(0x54119745778e4497e9658c,25,51),(0x7b071db41bf4925f749900,25,56),(0x5d3b61baf6a6076dd8d53a,26,51),(0x62c0c85940a67d63eeb580,29,36),(0x421b4eb1c8920a5aba600,29,39),(0x5d5df65695b59151ffb40,29,40),(0xe55e340f426f7ba8f2a640,29,44),(0x57d3392806678eac271fc0,29,52),(0x48166b1c2e0cd03d39bd80,29,55),(0x648dcbcdf77e7618451c40,29,58),(0x78723a7535a486414dff3a,30,51),(0x636880f3d74ee2a590c740,30,57),(0x6d97177772e76e2a26580,31,35),(0x9b3f283e8b75bdfcf84600,32,50),(0x7162cfed07ef91cdfa0e46,32,51),(0xd6174ee8cd7a3f97ee6f80,33,35),(0x2ec2d445e5e62b733f7d40,33,50),(0x833028bb8f8398561443a,33,51),(0x9cd44016ff3608cba004c0,33,58),(0xddbf9867fc8fc38b13a3c0,35,44),(0x1273f951fc2a4e51ebea0,38,46),(0x20ae0f883180509754d99,38,51),(0x703da6dffb6148bcfcbc0,38,57),(0x3eec020830443e3d74c0,39,39),(0x58f809ce8849b58f683e0,39,44),(0x11e8d396c0f12424c28760,39,46),(0x391eff24923376b802880,39,50),(0xb04001bfbd8f4bf3a6520,39,55),(0x22ebd8e8d26e6ef1d8a60,40,46),(0x44d1ff648ae867c666c80,40,57),(0x4c4f130cc5420d9ad67cb,41,51),(0x4ea7ebe612f35be484b20,41,55),(0x35272c22f94db7508ac60,41,58),(0xca96026a094a218bfb82e,42,51),(0x63eaf4cc98aaf4fd00bf40,44,46),(0x2d984d0f781f67c1072780,44,50),(0x129556212c3612ad03fac0,44,56),(0x562a01c27faaf672835040,50,50),(0x19139ce77b3a19813bcfee0,52,52),(0xb279f8cdb485210bca69e0,53,53),(0x1581238093cee7ffc244100,54,54),(0x399c822f4dca5e9b8334e0,54,56)]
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
theorem conclusion : AffineWireTree.Solves t16144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16144

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16144 : AffineWireTree.Solves t16144 goal := N16144.conclusion
theorem solve16143 : AffineWireTree.Solves t16143 goal := N16143.conclusion
theorem solve16142 : AffineWireTree.Solves t16142 goal := AffineWireTree.combine t16142 l16142 goal solve16143 solve16144
theorem solve16141 : AffineWireTree.Solves t16141 goal := N16141.conclusion
theorem solve16140 : AffineWireTree.Solves t16140 goal := N16140.conclusion
theorem solve16139 : AffineWireTree.Solves t16139 goal := AffineWireTree.combine t16139 l16139 goal solve16140 solve16141
theorem solve16138 : AffineWireTree.Solves t16138 goal := AffineWireTree.combine t16138 l16138 goal solve16139 solve16142
theorem solve16137 : AffineWireTree.Solves t16137 goal := N16137.conclusion
theorem solve16136 : AffineWireTree.Solves t16136 goal := AffineWireTree.combine t16136 l16136 goal solve16137 solve16138
theorem solve16135 : AffineWireTree.Solves t16135 goal := N16135.conclusion
theorem solve16134 : AffineWireTree.Solves t16134 goal := N16134.conclusion
theorem solve16133 : AffineWireTree.Solves t16133 goal := N16133.conclusion
theorem solve16132 : AffineWireTree.Solves t16132 goal := N16132.conclusion
theorem solve16131 : AffineWireTree.Solves t16131 goal := AffineWireTree.combine t16131 l16131 goal solve16132 solve16133
theorem solve16130 : AffineWireTree.Solves t16130 goal := AffineWireTree.combine t16130 l16130 goal solve16131 solve16134
theorem solve16129 : AffineWireTree.Solves t16129 goal := AffineWireTree.combine t16129 l16129 goal solve16130 solve16135
theorem solve16128 : AffineWireTree.Solves t16128 goal := AffineWireTree.combine t16128 l16128 goal solve16129 solve16136
theorem solve16127 : AffineWireTree.Solves t16127 goal := N16127.conclusion
theorem solve16126 : AffineWireTree.Solves t16126 goal := N16126.conclusion
theorem solve16125 : AffineWireTree.Solves t16125 goal := N16125.conclusion
theorem solve16124 : AffineWireTree.Solves t16124 goal := AffineWireTree.combine t16124 l16124 goal solve16125 solve16126
theorem solve16123 : AffineWireTree.Solves t16123 goal := AffineWireTree.combine t16123 l16123 goal solve16124 solve16127
theorem solve16122 : AffineWireTree.Solves t16122 goal := N16122.conclusion
theorem solve16121 : AffineWireTree.Solves t16121 goal := N16121.conclusion
theorem solve16120 : AffineWireTree.Solves t16120 goal := AffineWireTree.combine t16120 l16120 goal solve16121 solve16122
theorem solve16119 : AffineWireTree.Solves t16119 goal := N16119.conclusion
theorem solve16118 : AffineWireTree.Solves t16118 goal := AffineWireTree.combine t16118 l16118 goal solve16119 solve16120
theorem solve16117 : AffineWireTree.Solves t16117 goal := N16117.conclusion
theorem solve16116 : AffineWireTree.Solves t16116 goal := N16116.conclusion
theorem solve16115 : AffineWireTree.Solves t16115 goal := AffineWireTree.combine t16115 l16115 goal solve16116 solve16117
theorem solve16114 : AffineWireTree.Solves t16114 goal := N16114.conclusion
theorem solve16113 : AffineWireTree.Solves t16113 goal := N16113.conclusion
theorem solve16112 : AffineWireTree.Solves t16112 goal := AffineWireTree.combine t16112 l16112 goal solve16113 solve16114
theorem solve16111 : AffineWireTree.Solves t16111 goal := N16111.conclusion
theorem solve16110 : AffineWireTree.Solves t16110 goal := N16110.conclusion
theorem solve16109 : AffineWireTree.Solves t16109 goal := AffineWireTree.combine t16109 l16109 goal solve16110 solve16111
theorem solve16108 : AffineWireTree.Solves t16108 goal := AffineWireTree.combine t16108 l16108 goal solve16109 solve16112
theorem solve16107 : AffineWireTree.Solves t16107 goal := AffineWireTree.combine t16107 l16107 goal solve16108 solve16115
theorem solve16106 : AffineWireTree.Solves t16106 goal := AffineWireTree.combine t16106 l16106 goal solve16107 solve16118
theorem solve16105 : AffineWireTree.Solves t16105 goal := AffineWireTree.combine t16105 l16105 goal solve16106 solve16123
theorem solve16104 : AffineWireTree.Solves t16104 goal := AffineWireTree.combine t16104 l16104 goal solve16105 solve16128
theorem solve16103 : AffineWireTree.Solves t16103 goal := N16103.conclusion
theorem solve16102 : AffineWireTree.Solves t16102 goal := N16102.conclusion
theorem solve16101 : AffineWireTree.Solves t16101 goal := N16101.conclusion
theorem solve16100 : AffineWireTree.Solves t16100 goal := N16100.conclusion
theorem solve16099 : AffineWireTree.Solves t16099 goal := AffineWireTree.combine t16099 l16099 goal solve16100 solve16101
theorem solve16098 : AffineWireTree.Solves t16098 goal := AffineWireTree.combine t16098 l16098 goal solve16099 solve16102
theorem solve16097 : AffineWireTree.Solves t16097 goal := AffineWireTree.combine t16097 l16097 goal solve16098 solve16103
theorem solve16096 : AffineWireTree.Solves t16096 goal := N16096.conclusion
theorem solve16095 : AffineWireTree.Solves t16095 goal := AffineWireTree.combine t16095 l16095 goal solve16096 solve16097
theorem solve16094 : AffineWireTree.Solves t16094 goal := N16094.conclusion
theorem solve16093 : AffineWireTree.Solves t16093 goal := N16093.conclusion
theorem solve16092 : AffineWireTree.Solves t16092 goal := AffineWireTree.combine t16092 l16092 goal solve16093 solve16094
theorem solve16091 : AffineWireTree.Solves t16091 goal := AffineWireTree.combine t16091 l16091 goal solve16092 solve16095
theorem solve16090 : AffineWireTree.Solves t16090 goal := N16090.conclusion
theorem solve16089 : AffineWireTree.Solves t16089 goal := N16089.conclusion
theorem solve16088 : AffineWireTree.Solves t16088 goal := N16088.conclusion
theorem solve16087 : AffineWireTree.Solves t16087 goal := AffineWireTree.combine t16087 l16087 goal solve16088 solve16089
theorem solve16086 : AffineWireTree.Solves t16086 goal := N16086.conclusion
theorem solve16085 : AffineWireTree.Solves t16085 goal := N16085.conclusion
theorem solve16084 : AffineWireTree.Solves t16084 goal := AffineWireTree.combine t16084 l16084 goal solve16085 solve16086
theorem solve16083 : AffineWireTree.Solves t16083 goal := AffineWireTree.combine t16083 l16083 goal solve16084 solve16087
theorem solve16082 : AffineWireTree.Solves t16082 goal := AffineWireTree.combine t16082 l16082 goal solve16083 solve16090
theorem solve16081 : AffineWireTree.Solves t16081 goal := AffineWireTree.combine t16081 l16081 goal solve16082 solve16091
theorem solve16080 : AffineWireTree.Solves t16080 goal := AffineWireTree.combine t16080 l16080 goal solve16081 solve16104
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
    have v16080 : Valid t16080 x := by
      refine push_valid 38 t16024 ⟨negLinear l16024, true⟩ x v16024 ?_
      change 0 < evalLinear (negLinear l16024) x
      rw [evalLinear_neg, e16024]
      exact neg_pos.mpr (hneg 4412 (by decide))
    exact solve16080 x (fun j => hw.nonneg _) (weights_mass w hw) v16080
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
