import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def t3095 := AffineClosure.positive t3094 l3094
def l3095 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3096 := AffineClosure.positive t3095 l3095
def l3096 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3120 := AffineClosure.negative t3096 l3096
def l3120 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t3121 := AffineClosure.positive t3120 l3120
def l3121 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3122 := AffineClosure.positive t3121 l3121
def l3122 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3123 := AffineClosure.positive t3122 l3122
def l3123 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3124 := AffineClosure.positive t3123 l3123
def l3124 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3125 := AffineClosure.positive t3124 l3124
def l3125 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t3126 := AffineClosure.positive t3125 l3125
def t3127 := AffineClosure.negative t3125 l3125
def l3127 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3128 := AffineClosure.positive t3127 l3127
def t3129 := AffineClosure.negative t3127 l3127
def l3129 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3130 := AffineClosure.positive t3129 l3129
def t3131 := AffineClosure.negative t3129 l3129
def t3132 := AffineClosure.negative t3124 l3124
def t3133 := AffineClosure.negative t3123 l3123
def l3133 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3134 := AffineClosure.positive t3133 l3133
def t3135 := AffineClosure.negative t3133 l3133
def t3136 := AffineClosure.negative t3122 l3122
def l3136 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3137 := AffineClosure.positive t3136 l3136
def t3138 := AffineClosure.negative t3136 l3136
def t3139 := AffineClosure.negative t3121 l3121
def l3139 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3140 := AffineClosure.positive t3139 l3139
def l3140 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3141 := AffineClosure.positive t3140 l3140
def l3141 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3142 := AffineClosure.positive t3141 l3141
def l3142 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,1,-1,-1]
def t3143 := AffineClosure.positive t3142 l3142
def l3143 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3144 := AffineClosure.positive t3143 l3143
def l3144 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3145 := AffineClosure.positive t3144 l3144
def t3146 := AffineClosure.negative t3144 l3144
def t3147 := AffineClosure.negative t3143 l3143
def t3148 := AffineClosure.negative t3142 l3142
def l3148 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3149 := AffineClosure.positive t3148 l3148
def t3150 := AffineClosure.negative t3148 l3148
def l3150 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3151 := AffineClosure.positive t3150 l3150
def t3152 := AffineClosure.negative t3150 l3150
def l3152 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3153 := AffineClosure.positive t3152 l3152
def t3154 := AffineClosure.negative t3152 l3152
def t3155 := AffineClosure.negative t3141 l3141
def l3155 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3156 := AffineClosure.positive t3155 l3155
def t3157 := AffineClosure.negative t3155 l3155
def t3158 := AffineClosure.negative t3140 l3140
def l3158 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3159 := AffineClosure.positive t3158 l3158
def l3159 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3160 := AffineClosure.positive t3159 l3159
def l3160 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3161 := AffineClosure.positive t3160 l3160
def l3161 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3162 := AffineClosure.positive t3161 l3161
def l3162 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3163 := AffineClosure.positive t3162 l3162
def t3164 := AffineClosure.negative t3162 l3162
def t3165 := AffineClosure.negative t3161 l3161
def l3165 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3166 := AffineClosure.positive t3165 l3165
def t3167 := AffineClosure.negative t3165 l3165
def l3167 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3168 := AffineClosure.positive t3167 l3167
def t3169 := AffineClosure.negative t3167 l3167
def t3170 := AffineClosure.negative t3160 l3160
def t3171 := AffineClosure.negative t3159 l3159
def t3172 := AffineClosure.negative t3158 l3158
def l3172 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3173 := AffineClosure.positive t3172 l3172
def l3173 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3174 := AffineClosure.positive t3173 l3173
def l3174 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3175 := AffineClosure.positive t3174 l3174
def t3176 := AffineClosure.negative t3174 l3174
def t3177 := AffineClosure.negative t3173 l3173
def t3178 := AffineClosure.negative t3172 l3172
def t3179 := AffineClosure.negative t3139 l3139
def l3179 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3180 := AffineClosure.positive t3179 l3179
def t3181 := AffineClosure.negative t3179 l3179
def l3181 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3182 := AffineClosure.positive t3181 l3181
def l3182 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3183 := AffineClosure.positive t3182 l3182
def t3184 := AffineClosure.negative t3182 l3182
def t3185 := AffineClosure.negative t3181 l3181
def l3185 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3186 := AffineClosure.positive t3185 l3185
def t3187 := AffineClosure.negative t3185 l3185
def l3187 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3188 := AffineClosure.positive t3187 l3187
def t3189 := AffineClosure.negative t3187 l3187
def t3190 := AffineClosure.negative t3120 l3120
def l3190 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3191 := AffineClosure.positive t3190 l3190
def l3191 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3192 := AffineClosure.positive t3191 l3191
def l3192 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,1,1,-1]
def t3193 := AffineClosure.positive t3192 l3192
def l3193 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3194 := AffineClosure.positive t3193 l3193
def l3194 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3195 := AffineClosure.positive t3194 l3194
def l3195 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3196 := AffineClosure.positive t3195 l3195
def l3196 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3197 := AffineClosure.positive t3196 l3196
def t3198 := AffineClosure.negative t3196 l3196
def l3198 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t3199 := AffineClosure.positive t3198 l3198
def l3199 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3200 := AffineClosure.positive t3199 l3199
def t3201 := AffineClosure.negative t3199 l3199
def t3202 := AffineClosure.negative t3198 l3198
def t3203 := AffineClosure.negative t3195 l3195
def t3204 := AffineClosure.negative t3194 l3194
def t3205 := AffineClosure.negative t3193 l3193
def l3205 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3206 := AffineClosure.positive t3205 l3205
def l3206 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3207 := AffineClosure.positive t3206 l3206
def t3208 := AffineClosure.negative t3206 l3206
def t3209 := AffineClosure.negative t3205 l3205
def t3210 := AffineClosure.negative t3192 l3192
def l3210 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3211 := AffineClosure.positive t3210 l3210
def t3212 := AffineClosure.negative t3210 l3210
def t3213 := AffineClosure.negative t3191 l3191
def l3213 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3214 := AffineClosure.positive t3213 l3213
def l3214 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3215 := AffineClosure.positive t3214 l3214
def t3216 := AffineClosure.negative t3214 l3214
def t3217 := AffineClosure.negative t3213 l3213
def l3217 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t3218 := AffineClosure.positive t3217 l3217
def t3219 := AffineClosure.negative t3217 l3217
def t3220 := AffineClosure.negative t3190 l3190
def l3220 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3221 := AffineClosure.positive t3220 l3220
def l3221 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3222 := AffineClosure.positive t3221 l3221
def l3222 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3223 := AffineClosure.positive t3222 l3222
def t3224 := AffineClosure.negative t3222 l3222
def l3224 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3225 := AffineClosure.positive t3224 l3224
def l3225 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3226 := AffineClosure.positive t3225 l3225
def t3227 := AffineClosure.negative t3225 l3225
def l3227 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3228 := AffineClosure.positive t3227 l3227
def t3229 := AffineClosure.negative t3227 l3227
def t3230 := AffineClosure.negative t3224 l3224
def t3231 := AffineClosure.negative t3221 l3221
def t3232 := AffineClosure.negative t3220 l3220
def l3232 : Linear 13 := ![-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t3233 := AffineClosure.positive t3232 l3232
def l3233 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3234 := AffineClosure.positive t3233 l3233
def l3234 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3235 := AffineClosure.positive t3234 l3234
def l3235 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3236 := AffineClosure.positive t3235 l3235
def t3237 := AffineClosure.negative t3235 l3235
def l3237 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3238 := AffineClosure.positive t3237 l3237
def l3238 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3239 := AffineClosure.positive t3238 l3238
def t3240 := AffineClosure.negative t3238 l3238
def t3241 := AffineClosure.negative t3237 l3237
def t3242 := AffineClosure.negative t3234 l3234
def t3243 := AffineClosure.negative t3233 l3233
def l3243 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3244 := AffineClosure.positive t3243 l3243
def l3244 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3245 := AffineClosure.positive t3244 l3244
def t3246 := AffineClosure.negative t3244 l3244
def t3247 := AffineClosure.negative t3243 l3243
def t3248 := AffineClosure.negative t3232 l3232
def l3248 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t3249 := AffineClosure.positive t3248 l3248
def t3250 := AffineClosure.negative t3248 l3248
end W113Vega13.C00

namespace W113Vega13.C00.N3126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x34339,0x110101010021,[.raw 2 0x35dddfd 23 0x53a05370536053205301e240a23081d02191913012f02]⟩,⟨2,0x29c65,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,34670,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,4653,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x27929,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,98665,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x31ae3,0x210010001111,[.raw 2 0x3df7f55 8 0x137020134020c04]⟩,⟨2,0x1b391,0x1210010100110,[.raw 2 0x1df77d7 10 0x1360222020c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3126.length) := [(1269,0,0),(3147,0,1),(5011,0,2),(5243,0,3),(3729,0,4),(4380,0,5),(4718,0,6),(2946,0,7),(3964,0,8),(4487,0,9),(4273,0,10),(5066,0,11),(5015,0,12),(0x3715f,0,58),(1358,1,1),(4596,1,2),(5092,1,3),(3262,1,4),(5139,1,5),(4535,1,6),(3125,1,7),(4389,1,8),(4704,1,9),(4984,1,10),(4223,1,11),(4574,1,12),(1729,2,2),(3438,2,3),(4478,2,4),(4302,2,5),(3536,2,6),(4916,2,7),(4389,2,8),(4064,2,9),(3783,2,10),(3466,2,11),(3609,2,12),(1416,3,3),(5136,3,4),(4100,3,5),(3860,3,6),(4586,3,7),(4229,3,8),(3602,3,9),(3261,3,10),(3460,3,11),(3255,3,12),(1281,4,4),(4100,4,5),(4287,4,6),(4121,4,7),(4406,4,8),(4814,4,9),(5886,4,10),(4009,4,11),(4090,4,12),(1180,5,5),(4152,5,6),(4981,5,7),(3641,5,8),(3741,5,9),(4157,5,10),(4776,5,11),(4170,5,12),(1624,6,6),(4982,6,7),(4161,6,8),(4195,6,9),(3958,6,10),(3863,6,11),(4165,6,12),(1195,7,7),(3936,7,8),(4229,7,9),(3940,7,10),(4859,7,11),(5005,7,12),(1819,8,8),(3884,8,9),(3776,8,10),(4761,8,11),(4731,8,12),(1750,9,9),(3579,9,10),(4082,9,11),(3916,9,12),(1049,10,10),(4423,10,11),(4279,10,12),(1269,11,11),(2796,11,12),(1276,12,12),(22627,13,36),(6072,14,40),(74168,15,36),(0x6a443,18,48),(0xedfd8,22,54),(9852,23,54),(0x4949b,24,35),(0xc1fca,24,36),(27656,24,39),(0x4c874,24,44),(0x445c6,24,50),(8438,24,54),(50007,25,25),(20025,25,29),(0x542b3,25,34),(0xe97cf,25,36),(6610,25,43),(0x2aafe,25,44),(54018,25,46),(1280,25,52),(0x3066f,25,54),(66068,25,56),(0x628f7,25,58),(0x36e93,27,54),(0xce3ae,29,36),(7785,29,42),(0x22553,29,44),(0x205e0,29,52),(0x6eb8d,29,54),(0x105cdd,29,57),(0x57979,31,54),(0x17318c,34,47),(0x44d2f,34,49),(0x7e41e,34,54),(85243,35,42),(0x101d5f,35,43),(0x1a6e4d,35,57),(64992,35,58),(64334,36,40),(42107,36,41),(0x2fb058,36,46),(0x391daf,36,48),(0x174934,36,52),(0x68188,36,53),(0x50d78e,36,54),(0x4f3fb,36,58),(13711,39,43),(25511,39,49),(14066,40,47),(44890,40,53),(55475,40,55),(18277,40,57),(19976,42,48),(8295,42,49),(14012,42,50),(17538,42,56),(21398,42,58),(0x3a451,43,52),(0x83ff9,44,48),(0x21daa,44,50),(0xcfdf1,44,54),(0x1b424,44,58),(0x4e292,47,54),(0x2b0b2,47,58),(0x569a2,48,52),(0x49381,49,49),(0x50296,49,52),(98382,50,52),(0x2795b,50,57),(0xccbc4,50,58),(0x628e9,52,53),(25705,54,55),(0xd69c0,54,57),(0x33c50,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68,![6,-22,13,8,-30,21,40,-25,4,6,29,-35,-15]),(28,![25,18,-12,-32,17,3,0,13,11,-18,-9,-33,-40]),(980,![16,20,-3,-15,-29,-27,-20,10,14,40,27,-9,9]),(883,![2,-2,-1,3,-1,-1,-1,4,0,-2,2,0,0]),(764,![20,34,-12,-21,36,-21,-8,13,-15,-15,-40,9,7]),(1148,![25,11,-16,-1,-19,-13,-19,40,7,7,22,-18,-14]),(363,![28,-2,4,-11,-6,11,-20,-14,-20,-20,28,9,40]),(2352,![9,-10,-18,-11,10,40,-15,-3,11,11,-15,-18,0])]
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
theorem conclusion : AffineWireTree.Solves t3126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3126

namespace W113Vega13.C00.N3128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd9759b50c8e44e16b7a,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x46a37566f91b02a6ff68,0x110101010021,[.raw 2 0x35dddfd 25 0x53b053805370536053105300a240a22061d04191415012f02]⟩,⟨2,0x68da40a8062d3a45b8e,0x1110101012001,[.raw 2 0x15dddfd 8 0x138020c04013a02]⟩,⟨2,0x28edfb10c698f1ca9c0c,0x200101011001,[.raw 2 0x3fddd7d 12 0x13b0201360222020c020908]⟩,⟨2,0x4c5ca6d5c21d34dc4608,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdee83391dab40ff93aa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1edb75740fc9bd6be66,0x1100101012001,[.raw 2 0x17dddfd 12 0x13b020c04013a0130012c06]⟩,⟨2,0xb21d2c4177413cf8c5a,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053b05370536053014240a23021908180a0c1413]⟩,⟨2,0x5f1c9f9aa44e6210cc4,0x101101210000,[.raw 2 0x375ddff 23 0x13402053b05370536053014240a23021908160a0c1413]⟩,⟨2,0x1187f9772cbbd41f76b2,0x210010001111,[.raw 2 0x3df7f55 8 0x137020134020c04]⟩,⟨2,0x826f0a52c9d5074ea8,0x1011010120110,[.raw 2 0x1d777d7 23 0x53a05360a300a22021d02190218020e020d0a13013b02]⟩,⟨2,0x5df393163eb4dc355be,0x1010010201111,[.raw 2 0x1df7f55 23 0x53b05370536053014240a23021908160a0c1413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3128.length) := [(0x3f207d541c75bcd94f2,9,39),(0xfe5e88c0aafc177591c,13,13),(0x121aad6a3d6cbe6f58a4,13,16),(0x14ec31392a1877ad794,13,39),(0x1c20e9fc971ed9f2f98,13,41),(0xb65f65587144da620b6,13,49),(0x12d49f647a0c7ffa5c94,13,59),(0x2b6fecde3a94bdc52c5c,14,14),(0x306f89bdc8d952a9274,14,39),(0x3761e3ffaaddcc4e37e,14,40),(0x194ed32183194684a014,14,44),(0x21f560445ecd7348ef3a,16,48),(0x2de8314057181e8f27c0,17,35),(0x1234413964e754fe5afe,17,49),(0x4d50fd20ea1f1dbd4ec,20,20),(0x14bb1897abe990c259c,20,38),(0xbb2577548e3470309a,20,39),(0xdf664d0b5b7b7b79ac,20,40),(0x318c937dc04d4ff4e184,20,48),(0x78a501c38c15cc032d24,20,54),(0x1210ab83bf10c5b3ba8,21,42),(0x1147e240af26f5f62fe,22,38),(0x67b539529aa76e07870,22,40),(0x13ffea5bd01ccf4d8ae4,23,29),(0x28fbe35de555c53f4ea2,23,48),(0x63f4677bf9224764c74e,23,54),(0x13114789f06a70899db8,24,25),(0x8a918466ebdc51af3e0,24,29),(0x718fcac6ee17d405614,24,39),(0x5d99815d6fc17c85b56,24,40),(0x732ccd61e0c9f4dd428,24,41),(0x1ec6ecfb1ecce0109c00,25,25),(0xc6671379f077e79945c,25,32),(0x9cbb1705ab0a7ecf42,25,38),(0x2f0babe02740dcaa0b4,25,41),(0x22767545ca3a5ea5c52,25,42),(0x10ab17cdcb775d281766,25,43),(0x3c4638a60188d3016e9a,25,46),(0x9a11aeb491a7b969aea4,26,34),(0x6184f93f350a6b811be4,26,35),(0x1c2ed375c81105ec6540,26,49),(0x400533d50520a8515c36,26,59),(0xe47acbd489ded7b9470,27,29),(0x1a8e5cec7fc11ad4658c,29,31),(0x27ddbd028e77a8db642,29,38),(0x499c9cbba62e131aa22,29,39),(0xa910e453598303a8f60,29,41),(0x8e23997b7607b8f756,29,42),(0x83b761389954c653b9a,29,54),(0x10ead5a9672ee45abd354,30,34),(0x172b0f7e99871f78b224,30,48),(0xa2473db6a8a334158af2,31,54),(0x2cfc94f07319a8765dc,32,36),(0x5d82e999dd4650357f46,32,48),(0x56bc09025cdb59ba061c,32,52),(0x35ab4cc81248e6d706fe,32,59),(0xdf82433d65433ab42ba,33,49),(0x8a1d2d8a16214daf8032,33,59),(0x298560a2c7e051815b4,34,38),(0x2f102328d8e2b126870,34,39),(0x12b125b1122ab2a3f690,35,42),(0xfe483867192106f863e,36,38),(0x5c7bf454b1d243e2eb2,36,41),(0x2a0b33e05b882bcd07a,38,49),(0xaa33ee900fc462d6036,38,58),(0x24e9023238ba92273649,38,59),(0x12b6962c7767d4369e0,39,47),(0x30d9b001d53717862e7,39,48),(0x6e758eddf425574ccc7,39,49),(0x73801fc7fc6eb03ee76,39,58),(0x4401532e609fb7f6f94,40,48),(0x6ec7d21f916d12803cf,40,54),(0xeb8fd11deff423c68af,41,48),(0xfa4eb664d55b584ca2,41,53),(0xaf38539e5e356d956a7,41,54),(0x2d7c5a1ee2e7113c03d6,41,59),(0x1442298192411fc5cb25,42,48),(0x857c1ef8b0a6fb1767b,42,52),(0x2430942e68880e0715a,42,53),(0xc254168effecf99645e,42,54)]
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
theorem conclusion : AffineWireTree.Solves t3128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3128

namespace W113Vega13.C00.N3130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1471158c121c90f3de36e1c,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013b02]⟩,⟨2,0x3257bf747e8476b29661320,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x14c359a512e1b57245a1cc4,0x210101011001,[.raw 2 0x3dddd7d 12 0x13802013c0134012f020c08]⟩,⟨2,0x4567fe81266789df2e27a40,0x110101010021,[.raw 2 0x35dddfd 27 0xa3c0a3805360a3205310a303c2414230e1d0419020d3217012f02]⟩,⟨2,0x48c3f4dab20495cf2e865f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x291f38a1073ff2a4e5135ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x31d0ccd3d65e861ad047fd8,0x1010210100110,[.raw 2 0x1df77d7 8 0x13b022404013902]⟩,⟨2,0x1b5c41d3c08091019182ba8,0x110010000211,[.raw 2 0x35f7ff5 12 0x13c0201350134012f020c08]⟩,⟨2,0x17cc957aa8cb5ccf9d45e20,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13c020c0401350134012f06]⟩,⟨2,0x5a6bc199895b428de25d8,0x101201011001,[.raw 2 0x377dd7d 8 0x13902013b022404]⟩,⟨2,0x4e0cbce97bcb4ff5b05b160,0x210010000111,[.raw 2 0x3df7fd5 12 0x13c0201380134012f020c08]⟩,⟨2,0x18dfcf14caf194f81d65e6c,0x101001011021,[.raw 2 0x377dd7d 8 0x13202013b022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3130.length) := [(0x27f7f3fca7c14a684e4c020,13,25),(0xda288956326aeb4c9097f48,13,36),(0x4df59a182b98618737747b4,13,49),(0x9dcd467857ed802a12e0a84,13,50),(0x461a3515c3b3ae043ee43c,14,40),(0xde9525c9b055d7981e3398,15,25),(0x15755a163abf09f95c26c628,15,36),(0x339565fbfce7a95af33ecb8,17,49),(0x385b6ece6b0d1f37594c24,17,52),(0x2c78913d61afeea4e1a06488,18,35),(0x1179dddb4529fe3a4ed1db90,18,48),(0xa00dfaed732b94bfef6c7b8,18,49),(0x9bee350392f597807c9288,18,50),(0x447d2b7189487a19f45484,19,49),(0x19674d252593abd415c7105,21,54),(0x2303b67c0e565d667eb75c,22,40),(0x9a1d1d4f913cd7f4a191383,22,54),(0xb2be69ccde581acbea974,22,58),(0x77b05e9d9d01db347530564,22,60),(0x227b7f48b2da16f303d4a58,23,29),(0x2a2d3d168b2173fbe7c4cd0,24,25),(0x46358d82f98b0a23eb28da,24,29),(0xd9deceae519ce38e8fb2978,24,35),(0x7fd1ac96fd1a6abe649cd30,24,36),(0x96bb2193246e8e8127394c,24,39),(0x2f46efc3cc82f2a22c0be0,24,40),(0x16e06b283a0cdd82536b48,24,41),(0x4259939dbab3f7efa5b9758,24,49),(0x233fe8208ed070723a399a8,25,25),(0x193c5f322b7a5ce113d8b6b0,25,36),(0x1a7e9fb5b915dd310c4bcd0,25,43),(0xa2d13a269ea8d8da91fc38,25,48),(0x1ba84b03220628a509930e7,25,54),(0x512124074e0ba941f3c05c8,25,60),(0x61076959a39a4dabae023d,26,54),(0x1cda15deb674e60e36e2428,26,56),(0x115bebc91642ada0138bfa2,27,29),(0x32094b15c164c971901fa53,27,54),(0x147a4f36091432b5078a262,29,29),(0x20063de4be158b8a3aad6f8,29,31),(0x6632115163cdf6a0fb68834,29,36),(0x73d0b729075063ceb74681,29,39),(0x3e2b9c0c40ff59f6f149d8,29,40),(0x882562c4cef1d37100294c,29,49),(0x294e8d30b4f9d88e3f497d4,29,53),(0x7e99e4687cdb76f4d1de698,29,57),(0x5147417e3bc077ad8779ddc,30,60),(0x50aff7ab55219dfa0983ed0,31,48),(0x7fa4d5948e51a2d36d537c1,31,54),(0x1bfc11ebf98690f640253750,32,36),(0x10a46ccc31774ac1a7669dc,32,52),(0x144d80f62fe7b88f1210a73,33,54),(0xc6d60e33b844b1f7322c44,34,53),(0xa6bf095da901e128325f88,35,42),(0x14549ca562d718537bca514,36,41),(0xaad2837198dc0ad27b844dc,36,48),(0x418ba8ac1c12e249837d974,36,53),(0x37a68b6037b01cb0f4e006,38,58),(0xfffc5c3a84fbb5dbf6dd26,39,48),(0x9aca92b61b80689e2b2612,39,49),(0x16d324e035db75e79664b4c,39,58),(0x53e86dd22a7c1da322a4aa,39,59),(0x1368977b4c8765ca12e62d6,40,53),(0x11dfb6b9bd744d13b44ff6c,40,57),(0x535c6dc63b3da7c64387ba,40,58),(0xc456edb033bd961c253ac0,40,60),(0x606f324b70981cc46dcafe,41,53),(0x82ef0b247d36169bdc2b50,41,60),(0xbf13de7a511b565295b244,42,54),(0x85018002112cf5f5ded7404,43,43),(0x1ad4ac79d6fa5763b8c4b9cc,43,50),(0xdaa80643fce8190951904e,48,57),(0x1a471dd0273d439f5dbb2576,48,58),(0xbe63ac8a7f25af2e8000698,49,49),(0x74a476fe2b6836a77b4335c,50,50),(0x15dab36e6383f7cc33994418,52,52),(0x15d124c75a5cc517bf381cbc,52,53),(0x117411f1f27bba56d9cc8b34,53,54),(0x1a48066ec3ff2bcc02af624,54,60),(0x8e771bf6ab3c926dabcab6,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3130

namespace W113Vega13.C00.N3131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2d5f8,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x1a2d8,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013b02]⟩,⟨2,0x34b79,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013c02]⟩,⟨2,82572,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e3d0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,48852,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013c02]⟩,⟨2,23036,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,19579,0x1012010100110,[.raw 2 0x1df77d7 6 0x13b02013902]⟩,⟨2,62033,0x1010110100120,[.raw 2 0x1dd77df 8 0x13b022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3131.length) := [(11049,0,0),(20517,0,1),(21868,0,2),(20585,0,3),(20436,0,4),(22056,0,5),(22181,0,6),(20992,0,7),(21302,0,8),(21281,0,9),(21513,0,10),(20926,0,11),(20974,0,12),(0x31e87,0,29),(0x5d8c94,0,34),(0x2a4755,0,54),(10937,1,1),(20520,1,2),(22093,1,3),(22303,1,4),(20842,1,5),(20790,1,6),(22316,1,7),(21799,1,8),(21674,1,9),(21190,1,10),(21367,1,11),(21966,1,12),(10355,2,2),(20385,2,3),(21465,2,4),(21765,2,5),(22567,2,6),(22060,2,7),(21418,2,8),(21235,2,9),(21012,2,10),(20709,2,11),(21332,2,12),(10776,3,3),(22412,3,4),(20264,3,5),(21532,3,6),(22565,3,7),(21425,3,8),(21400,3,9),(21055,3,10),(21626,3,11),(21703,3,12),(10738,4,4),(20588,4,5),(20394,4,6),(21545,4,7),(21694,4,8),(21829,4,9),(21707,4,10),(21806,4,11),(21479,4,12),(0x1d2f38,4,36),(10656,5,5),(22817,5,6),(21097,5,7),(21015,5,8),(21244,5,9),(21562,5,10),(21281,5,11),(20709,5,12),(10288,6,6),(19929,6,7),(21338,6,8),(21241,6,9),(21590,6,10),(21167,6,11),(21145,6,12),(10221,7,7),(21232,7,8),(21443,7,9),(21738,7,10),(22181,7,11),(21518,7,12),(10548,8,8),(21191,8,9),(21351,8,10),(21760,8,11),(21452,8,12),(10576,9,9),(21162,9,10),(21533,9,11),(21603,9,12),(10530,10,10),(21197,10,11),(21524,10,12),(10604,11,11),(21717,11,12),(0x1c7e7c,12,12),(0x7d4a3,12,48),(0xc165a,12,50),(0x11ebc1,12,55),(0x35b08,13,50),(96723,13,58),(38332,18,29),(0xaa95a,18,34),(0x1970a,18,48),(23486,22,34),(0x6bba2,22,54),(0x8fd2f,24,34),(0x401ee,24,44),(0x5d031,24,45),(10499,24,49),(63186,24,50),(0x78f6a,24,58),(0x75076,24,60),(0xecd96,25,36),(17532,25,40),(61641,25,54),(0x3c949,25,56),(0x1463fd,29,36),(2464,29,42),(0xc0a0f,29,44),(0x4c3f3,29,55),(0x330f4,29,57),(0x824df,29,58),(0x495b2c,34,36),(0x1b1cd7,34,43),(0x22f1d9,34,47),(0x115890,34,53),(0x1f860a,34,58),(0x3077c,35,36),(0x1b4cb2,35,46),(0xc181b,35,49),(0x6d018,35,52),(97860,36,43),(0x33ff02,36,46),(0xd5c51,36,48),(0x37bde,36,51),(0x1a3727,36,53),(0x54fe99,36,54),(0x15d55d,36,58),(0xd39a3,36,59),(45894,39,48),(21295,40,43),(4928,40,48),(17815,40,49),(51403,40,53),(4997,40,58),(14452,40,60),(27300,42,49),(40487,42,54),(0x168798,43,49),(0x8b3d6,43,56),(0x18dc22,43,60),(0xd93f6,44,46),(0xa7d66,44,48),(0x5eedb,44,53),(0xc74d9,44,54),(0x1b590,46,50),(0x989aa,47,55),(0x8f1c2,48,49),(98849,48,55),(70025,49,49),(0x7327c,49,54),(0xb3530,49,60),(0xf9160,54,57),(0x208969,54,58),(0xcd23c,54,60),(0xb5c83,55,55),(0xaa84a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![40,-40,22,-37,-36,37,34,-25,-9,-9,2,-18,-17]),(1066,![19,15,1,-13,40,7,-1,-21,-36,-36,-25,15,19]),(523,![3,8,31,28,-14,15,-40,-40,-1,3,13,12,-1]),(39,![18,16,-13,-10,4,7,-19,6,9,2,-12,2,-40]),(2786,![1,22,14,-9,-12,-40,25,-13,-16,4,17,26,-22])]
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
theorem conclusion : AffineWireTree.Solves t3131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3131

namespace W113Vega13.C00.N3132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3edfc881a524953f70,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7646d77010dd128950,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020139020904]⟩,⟨2,0xfc4955a2856df99f0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xd77d4780fcdefd7f4c,0x210010001111,[.raw 2 0x3df7f55 8 0x137020134020c04]⟩,⟨2,0x2509c6f9164e285e9c,0x110101010021,[.raw 2 0x35dddfd 21 0x5390a3805370531052b0a24061d04191411012f02]⟩,⟨2,0x3af6385af935deff88,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x43048d3b57bb3acb48,0x1010010201110,[.raw 2 0x1df7f57 12 0x1390138012f060134020004]⟩,⟨2,0x9a88f0636e42557ca0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21c9f409bf7fb60ebc,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f0205390a3805370531052b0a24061d04191411]⟩,⟨2,0x18f2888198ba3b7984,0x1010010201111,[.raw 2 0x1df7f55 21 0x14390a37053505320a240217041604121411013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3132.length) := [(0x4d1c535892ac86b970,3,40),(0x21136c18222c12f0988,12,13),(0xd1e677b5dbac4c7ec,12,40),(0x212b94b569ad8ccc8f0,12,50),(0xf549fe7226ee6b188,13,25),(0x146bc12e0892f8e68cc,13,36),(0xebb37479db8cfc948c,13,50),(0x55d204794b699d4dc,14,14),(0x55965e010aaccd8e4c,18,43),(0xd574b930d3a2449ad0,18,49),(0x28bf8f79bdbc73098ba,18,52),(0x9f2d79457aac946634,18,57),(0x8866b6887855e99bac,20,24),(0x4051a8a45081afadc4,20,54),(0xf54bc8e61bbffa6d08,20,57),(0xc00c83cbaca7521ac8,22,49),(0xec6c6e0b11cb85ade,22,52),(0xfa38a841826e33be78,22,57),(0xe19a358eeb00d32224,23,46),(0x21ff0c3cce95e0fe70,23,54),(0x8b9a08abd16d946362,23,57),(0x432ea6118352266eea4,24,36),(0x82e7454b91a092820,24,40),(0x2f89c0838e33aaf1126,24,44),(0x1706fec6db48b3a401e,24,45),(0x2cef3605837c505ed24,24,47),(0xc231ae8428e2286914,24,50),(0xa88a935a8836cc380c,24,55),(0x2518c6d42af0e9d5a38,24,56),(0x2a04873fe28df1e744,25,25),(0x54ad62c5da3876077fc,25,36),(0x61a40a5b415d0adb1a,28,57),(0x338dd75f99a60a8e5c,29,29),(0x40289028908f6daab3c,29,36),(0x1648287e2cfd49c99b4,29,44),(0x1095143597717151072,29,54),(0xfdf84ca55d8cc00fee,31,54),(0x24b721b225d4f1f483a,31,57),(0x12dbca98a521ebe4940,32,36),(0x77bb22cc667f8b3c12,34,43),(0x250514eba0d1dc4348,35,36),(0x1c8e776fc1a8e2280e,36,40),(0xb95d3c324ab014f9206,36,46),(0x97591987e217fbe0e2,36,50),(0x5f364fb805769535ce2,36,54),(0xc6206fcf28896bf454,36,55),(0x1d5dc5c582e05b7fa,39,43),(0x1282856f03e0760c7a,39,45),(0xe7fc7d0a4c48294b6,39,46),(0x58a2920c0ffe6309e,39,48),(0xbc552bb6de4b6143c,40,46),(0x12c397801ba1b1af8c,40,47),(0x823441bde3b0e086c,40,50),(0x30ed80fad564554c24,40,53),(0x1bf7d5dd1e4b3157de,40,55),(0x1415ae63692022135,42,52),(0x116479d34ad600cc3,42,57),(0xb68dea4ec9902f360e,43,48),(0x2a35f4c2223046ed5b2,43,52),(0x3e5794006c5c069aea9,43,57),(0x4c363e1fe32de1cad9b,44,44),(0x1535e1097d1069ef4d0,44,53),(0xdf6fd83f64f3573a6d,44,55),(0x13f57c633037ce6bfe3,45,45),(0x20f4375d989578e8da,45,52),(0x19660969265adcef660,46,47),(0x344bc208d990d9ce5a2,46,50),(0x3194eca63a6a5454b53,47,52),(0x26f95402d2f61ddc5bb,47,54),(0x52f3f6c10434dc9f83,48,52),(0x1c91ffb1da8aff07417,49,49),(0x5118cbdf1f21496524,49,53),(0xd30d9eb1203f076f9e,50,54),(0x2c486892d6624b6fb5,52,52),(0x3cc0422323fda654c7a,52,53),(0x14d4f15e24095e5b431,53,54),(0x11194dc1b99737fba1,53,57),(0x16e98a7e555a882fb84,54,55),(0xf187a72fd04b2251e8,55,55),(0x2500a993febbc541752,55,56),(0x87952f3f8b30e08471,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3132

namespace W113Vega13.C00.N3134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1fc257fcdb99b949a6,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320130012c022408013802]⟩,⟨2,0x30b6ed0b6ee7a5704a,0x110101011201,[.raw 2 0x35ddd7d 21 0x5361e3519331e2e01280a2102120a115511013802]⟩,⟨2,0x1afe283698a664213c,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f0201390130012c022408]⟩,⟨2,0x1ba7334dc1ecec90f4,0x1010110101120,[.raw 2 0x1dd775f 21 0x5360530142402190216041402100a031411013902]⟩,⟨2,0x2f2428f798ecbde068,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b85fa43cbad5c017c,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201380135012c020c08]⟩,⟨2,0x19195722735fc0316c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2032ce48b02d39c9b0,0x110010001211,[.raw 2 0x35f7f75 12 0x13702013801350134020c08]⟩,⟨2,0xf037a1dc360097202,0x110101010021,[.raw 2 0x35dddfd 12 0x1390130012c022408012f02]⟩,⟨2,0x5199e849b6f8210daa,0x210010001111,[.raw 2 0x3df7f55 8 0x137020134020c04]⟩,⟨2,0x28aac072da04814d88,0x101001020011,[.raw 2 0x377dff5 28 0x13902323732362335643001290228322418191e180e14120f01aa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3134.length) := [(0x2006fdaaf9cd978a36c,3,24),(0x19a58f1f617b5e6f3bc,3,46),(0x159e460a3482f359e26,3,54),(0x2efa9a7aba939b4e70,12,40),(0x5769d48973cf2f3710e,12,57),(0x22dd946da09f7e7ec,13,40),(0x145bfe689abc7dac34,14,35),(0xe94f76cb66c30f7f8,17,35),(0xedb9960b5f4239fbe4,18,35),(0x11791d1ba8a260a5118,18,48),(0x2f49933af67d08538,18,49),(0x6f8e027c6fddbf3208,18,54),(0x10cf7c519ec70a9812,20,44),(0x4e0a479302298ec692,20,52),(0x19509a26007fe600f6,20,53),(0x59dd7888039413b16,22,40),(0x1cfcfcea77104bb832,22,44),(0x5332aff15acb35424,22,49),(0x65e639241b89981018,22,56),(0x718033d6a1c2702a0,23,29),(0x65b13f9ec77a27760,23,40),(0xfc2e0a89ffd7ee66be,23,54),(0x15330b96d7cc3be58c,24,29),(0x7f83816f47d62b3a38,24,35),(0x73064bce0f873cca0,24,40),(0x8bcc89b7fe3933152c,24,45),(0x185f3b7df7da8acf7dc,25,36),(0x2e652e6a4971f8584,25,40),(0x5b5cdfb6309ff24d88,25,43),(0x312ac1e6db295b99c,25,52),(0x3f417eaff3a7975050,25,53),(0xea967259661699eb6,25,54),(0x10a20e7c21ea8380d0,25,56),(0xb3192299da709d7168,26,36),(0xcbe601250ee7a3d1c,26,54),(0xef8dc91bb5914cf4c4,27,36),(0x162542686aba83b82c,28,36),(0x268433dc8dc2722364,29,31),(0xb23f3b7fc8c8af1372,29,44),(0xaadb2a5182248dca5e,29,53),(0x9a4475b033b209e1c0,31,48),(0xcee89a877a48da57b8,32,36),(0x93a9db685bdb5bee98,33,36),(0x1146715e2306f5f334,35,42),(0x334091c82c7034c460,35,43),(0x1ae73da3f456948c2e,35,49),(0x10b28473ff8c188c5c8,35,53),(0x95a2394976e76daa1a,35,54),(0x2a01e7c646230925d4,36,40),(0x6b5db833d32810080,36,41),(0x9ebdc8a6f4b5f3c7f0,36,43),(0x387d234890523f98ea2,36,46),(0x3b253fa3d52d8d0bdbe,36,57),(0xd0a12018b70bc6f49,38,45),(0x69d1564761cfd3ab8,39,45),(0x1f0c08bd43de2b3e1,39,53),(0x42890aa45a27914e1,39,56),(0x1167e88717bd7ba8a5,40,46),(0x239756678bb71b8990,40,50),(0x196a52493220d13e79,40,53),(0xa444fa28137e9abd5,40,55),(0xd15649f3059f62de,40,57),(0xa84ec6c36b572ad9d,42,44),(0x14f7b1de5f65ce59553,43,48),(0x56fb8ba2afb80e6d73,43,50),(0x1313ddbc99936107c7,45,46),(0x9dabba445e3c27a708,45,52),(0x4c99fcb853cfd7db2e,45,56),(0xf5dd7c4f8e1d5316a0,46,50),(0x9f034d5fda4c302b56,48,52),(0x114bb57061f31ed7eb,48,53),(0x438162c7e3abcf3f4,48,54),(0x1728fcfa3f9fb92cabd,49,49),(0x40c94e1b1fb8b72ab9,49,50),(0x6a21366e0f76d4015b,50,54),(0xe7fa8463a2f27fa57f,52,52),(0x19d1c80dc4537905e90,53,54),(0x72964268433981e26b,53,56),(0x357628ddd062199de6a,54,55),(0x4644728f986ce3790c,55,55),(0x3dcf963b1f992a88e8e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3134

namespace W113Vega13.C00.N3135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x306c5,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x139020a380a3405330f32052b0a242823061d0219021314002317]⟩,⟨2,44276,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320130012c022408013802]⟩,⟨2,0x1dcf9,0x110101011201,[.raw 2 0x35ddd7d 21 0x5361e3519331e2e01280a2102120a115511013802]⟩,⟨2,0x1a6d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,3761,0x1001010100210,[.raw 2 0x1f777f7 21 0x1380205361e3519331e2e01280a2102120a115511]⟩,⟨2,51632,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1380205350532052e052d02286e246e230e21021d121c6415]⟩,⟨2,63629,0x1001010100120,[.raw 2 0x1f777df 12 0x1380201320130012c022408]⟩,⟨2,0x1df21,0x110010001211,[.raw 2 0x35f7f75 12 0x13702013801350134020c08]⟩,⟨2,8908,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a52e,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201380135012c020c08]⟩,⟨2,0x1c79c,0x210010001111,[.raw 2 0x3df7f55 8 0x137020134020c04]⟩,⟨2,23743,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,20248,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,7994,0x101001012011,[.raw 2 0x377ddf5 6 0x13202013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3135.length) := [(14892,0,0),(30565,0,1),(30293,0,2),(28348,0,3),(30020,0,4),(30896,0,5),(30982,0,6),(29073,0,7),(29885,0,8),(29351,0,9),(28900,0,10),(29801,0,11),(29553,0,12),(15052,1,1),(29850,1,2),(29729,1,3),(29923,1,4),(30338,1,5),(29697,1,6),(29676,1,7),(30017,1,8),(30180,1,9),(29917,1,10),(29746,1,11),(29888,1,12),(15010,2,2),(30315,2,3),(29639,2,4),(30029,2,5),(29651,2,6),(29318,2,7),(30203,2,8),(30425,2,9),(30427,2,10),(30062,2,11),(30284,2,12),(15315,3,3),(30238,3,4),(29289,3,5),(30670,3,6),(29931,3,7),(30451,3,8),(30196,3,9),(30000,3,10),(30347,3,11),(30197,3,12),(0x23aa08,3,54),(15176,4,4),(29465,4,5),(29846,4,6),(31509,4,7),(29508,4,8),(29605,4,9),(30040,4,10),(30153,4,11),(29917,4,12),(15180,5,5),(29822,5,6),(30083,5,7),(29507,5,8),(29654,5,9),(30309,5,10),(29903,5,11),(29524,5,12),(14513,6,6),(30645,6,7),(29683,6,8),(30117,6,9),(30500,6,10),(29985,6,11),(30379,6,12),(15408,7,7),(30342,7,8),(29746,7,9),(28513,7,10),(29654,7,11),(29854,7,12),(14976,8,8),(30246,8,9),(30853,8,10),(30071,8,11),(29759,8,12),(15153,9,9),(30502,9,10),(29959,9,11),(29644,9,12),(14795,10,10),(29737,10,11),(29989,10,12),(15086,11,11),(30646,11,12),(15396,12,12),(0x2a65fe,12,36),(0x2692a6,12,50),(0x289c5,12,56),(87496,13,36),(0x2f9aa,14,35),(33092,18,25),(0x13a323,18,35),(0x2b813,18,48),(0x1a856,18,50),(0x3c9cd,18,54),(0x52496,22,54),(0x1f65c,23,29),(0x21383,23,48),(0x31bba,24,34),(0xf83db,24,35),(20850,24,40),(0x83dd8,24,45),(0x33268,24,48),(0xe4062,24,50),(0x77122,24,57),(0xc0995,25,36),(93941,25,50),(0x2c016,25,55),(59613,25,56),(0x2f068,29,31),(2340,29,40),(0x4b08f,29,43),(0x38642,29,45),(36258,29,52),(30356,29,53),(67003,29,57),(13192,31,35),(42453,31,48),(69312,34,52),(0x4fe43,34,53),(0x40db4a,35,36),(0xc2bf7,35,53),(0xf5452,35,54),(0x8c20f,35,55),(0x3e4102,36,46),(0x17a9a7,36,50),(0x1c9314,36,52),(0x240b8c,36,53),(0x1390ac,36,54),(0x258beb,36,56),(11840,38,45),(3248,40,45),(31799,40,50),(67768,40,53),(0x764f5,43,48),(0x97fbd,44,44),(0x70a09,44,53),(36070,45,46),(31618,45,48),(0x8864d,45,49),(6982,45,52),(40088,45,54),(75706,45,57),(0x1744da,46,50),(0x8f3ca,46,57),(0x5c312,47,54),(0x664f8,49,52),(0x22cdd,50,50),(0x98fb5,50,52),(0x5631d,52,56),(0x12f217,53,54),(0xd1215,54,55),(42379,54,57),(0x9a99e,56,56),(0x16bd2d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19647,![1,-1,0,0,0,0,1,-1,-2,-2,-1,2,4]),(1499,![9,-5,5,0,0,-4,6,-11,-16,-21,-10,24,40]),(258,![39,15,0,-40,-14,31,-3,-16,-13,-12,-7,-11,-15]),(920,![4,-3,-20,-7,28,0,4,40,-10,-16,-24,-3,-5]),(1240,![40,-4,-8,20,-17,-12,-35,30,-17,3,35,4,5]),(89,![34,-35,-34,35,36,37,-40,-35,35,35,-38,-33,35])]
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
theorem conclusion : AffineWireTree.Solves t3135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3135

namespace W113Vega13.C00.N3137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,96280,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2afd0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,36086,0x110101010201,[.raw 2 0x35dddfd 10 0x1370133012e06012f02]⟩,⟨2,73366,0x112101010001,[.raw 2 0x35dddfd 10 0x137012e012c06012f02]⟩,⟨2,55483,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224020a06012f02]⟩,⟨2,42725,0x101001010021,[.raw 2 0x377ddfd 21 0x1380205360530142402190216041402100a031411]⟩,⟨2,62874,0x101001020011,[.raw 2 0x377dff5 8 0x138020130020704]⟩,⟨2,16538,0x110010201110,[.raw 2 0x35f7f57 12 0x13602220203060137020004]⟩,⟨2,0x28e0e,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020137020304]⟩,⟨2,17819,0x1010110121100,[.raw 2 0x1dd775f 8 0x130020704013802]⟩,⟨2,0x1f53b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304013302]⟩,⟨2,0x1f015,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f020137012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3137.length) := [(4719,0,0),(9345,0,1),(8409,0,2),(0x28b0f6,0,3),(8485,0,4),(8292,0,5),(8289,0,6),(8633,0,7),(8508,0,8),(8523,0,9),(8507,0,10),(8749,0,11),(7910,0,12),(0xb607f,0,34),(0xca6e7,0,54),(4197,1,1),(9024,1,2),(8357,1,3),(8780,1,4),(8576,1,5),(7360,1,6),(8708,1,7),(8365,1,8),(8291,1,9),(8814,1,10),(8856,1,11),(8291,1,12),(5255,2,2),(8115,2,3),(8016,2,4),(7784,2,5),(7372,2,6),(8574,2,7),(8229,2,8),(8181,2,9),(9510,2,10),(8734,2,11),(8065,2,12),(5159,3,3),(8131,3,4),(9371,3,5),(9648,3,6),(8493,3,7),(8650,3,8),(8655,3,9),(7783,3,10),(7751,3,11),(0xce932,3,12),(83042,3,14),(31320,3,18),(0x467bf,3,43),(4312,4,4),(8670,4,5),(9023,4,6),(8048,4,7),(8680,4,8),(8699,4,9),(8398,4,10),(8734,4,11),(8521,4,12),(4449,5,5),(9469,5,6),(8896,5,7),(8563,5,8),(8604,5,9),(7446,5,10),(7998,5,11),(8931,5,12),(4562,6,6),(8372,6,7),(8848,6,8),(8855,6,9),(8276,6,10),(8379,6,11),(9348,6,12),(3950,7,7),(8758,7,8),(8786,7,9),(9126,7,10),(8470,7,11),(8435,7,12),(0x39ad9d,7,36),(4322,8,8),(8623,8,9),(8350,8,10),(8407,8,11),(8755,8,12),(4331,9,9),(8376,9,10),(8390,9,11),(8788,9,12),(4547,10,10),(8822,10,11),(8203,10,12),(4654,11,11),(8043,11,12),(4462,12,12),(0xddaea,12,50),(4238,16,46),(0x3ca05,18,34),(0x5334b,18,35),(7662,18,46),(0x7f028,18,48),(11604,22,43),(88133,22,54),(0xe2fa8,24,35),(0x546af,24,36),(0x53be6,24,44),(0x1ef70,24,54),(0x83a86,25,36),(0x37759,25,44),(0x18ac9,28,36),(0x129227,29,36),(14959,29,40),(0x33273,29,44),(0x47027,29,56),(10423,31,46),(0xa6a4e,32,36),(23037,34,42),(0x88ba0,34,43),(0x762e1,34,45),(0x11a675,34,46),(0xcc720,34,53),(0x19a3ef,34,55),(0x34918,34,56),(0xd26a8,35,43),(0x8421f,35,46),(0xb3bc4,35,47),(61646,36,38),(39512,36,40),(0x128bfc,36,43),(0x23b06b,36,46),(12963,36,52),(0x8c00f,36,53),(0x811a5,36,56),(6610,39,53),(537,40,40),(39023,40,48),(24947,40,53),(7105,40,55),(99949,40,56),(40823,42,54),(0x4deeb,43,45),(0x3651b,43,48),(0x19c97,43,53),(0x24e55,44,44),(0x118510,44,46),(0x9d131,44,53),(0x180a3d,44,54),(0x5a369,45,55),(0x9dec5,46,47),(73150,46,49),(90363,46,51),(0x132d8f,46,54),(0x889c9,46,56),(0x35a18,48,56),(0x41cbe,49,53),(0x90a8d,55,56),(0x10a84b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1020,![2,8,3,13,-5,-10,-1,-9,-11,-11,-11,25,40]),(712,![15,-5,3,5,12,-15,-5,40,-8,-8,-17,-4,-2]),(41171,![1,-1,-4,-1,1,-3,0,1,2,2,3,1,1]),(599,![7,27,29,-40,-4,-31,-17,-4,-10,-10,16,29,-25]),(54449,![1,1,0,1,2,-2,0,0,-2,-2,0,0,4]),(795,![7,13,4,40,-10,11,-1,14,-11,-11,-24,-1,-7]),(842,![40,5,13,-18,-3,-12,-31,33,-2,-2,9,-11,-16]),(745,![26,13,-40,-18,19,12,7,-7,1,1,-30,7,-6]),(2796,![14,-40,-17,21,10,22,-15,5,7,7,12,-2,15])]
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
theorem conclusion : AffineWireTree.Solves t3137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3137

namespace W113Vega13.C00.N3138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb626c2b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65449a5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6b711e8,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x13802013701330132022208]⟩,⟨2,0x5043bac,0x110101010201,[.raw 2 0x35dddfd 10 0x1370133012e06012f02]⟩,⟨2,0x3838925,0x110210001111,[.raw 2 0x35f7f55 12 0x12f012e012c022408013702]⟩,⟨2,0x6224fbd,0x110012000111,[.raw 2 0x35f7fd5 10 0x1330201380137013206]⟩,⟨2,0xe3d9f7,0x110012001111,[.raw 2 0x35f7f55 10 0x1380133013206013702]⟩,⟨2,0x5d85a60,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013206013302]⟩,⟨2,0x48f17f9,0x112101010001,[.raw 2 0x35dddfd 10 0x137012e012c06012f02]⟩,⟨2,0x8ee84ac,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f020137012e012c06]⟩,⟨2,0x491cbf,0x101001210011,[.raw 2 0x377ddf5 12 0x13701330132022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3138.length) := [(0x4b416,0,0),(0x9642c,0,1),(0x965a1,0,2),(0x96506,0,3),(0x96922,0,4),(0x9629c,0,5),(0x96359,0,6),(0x964fa,0,7),(0x966d0,0,8),(0x96696,0,9),(0x9698f,0,10),(0x96890,0,11),(0x967dc,0,12),(0x22ed3afc,0,50),(0x8fa86e7b,0,54),(0x13f08fa0,0,56),(0x4b8c0,1,1),(0x967f3,1,2),(0x95ed2,1,3),(0x960ea,1,4),(0x96348,1,5),(0x9680d,1,6),(0x968e6,1,7),(0x965fe,1,8),(0x965f6,1,9),(0x9633b,1,10),(0x96484,1,11),(0x96444,1,12),(0x4b52a,2,2),(0x965b5,2,3),(0x9639f,2,4),(0x96adf,2,5),(0x9625f,2,6),(0x9653d,2,7),(0x9664f,2,8),(0x96654,2,9),(0x9631a,2,10),(0x963f9,2,11),(0x9656d,2,12),(0x4b62e,3,3),(0x9697e,3,4),(0x966a4,3,5),(0x9670c,3,6),(0x9621a,3,7),(0x966d2,3,8),(0x966b5,3,9),(0x96883,3,10),(0x966c6,3,11),(0x96a44,3,12),(0x180a508,3,24),(0x4b52d,4,4),(0x96452,4,5),(0x964ee,4,6),(0x96676,4,7),(0x9658c,4,8),(0x9657f,4,9),(0x96937,4,10),(0x9687c,4,11),(0x96860,4,12),(0x5ea0e240,4,36),(0x4b7a6,5,5),(0x961c8,5,6),(0x960c4,5,7),(0x9690e,5,8),(0x968e7,5,9),(0x96367,5,10),(0x962d6,5,11),(0x962dc,5,12),(0x4b84e,6,6),(0x96822,6,7),(0x96468,6,8),(0x96476,6,9),(0x96692,6,10),(0x9665d,6,11),(0x9681a,6,12),(0x4b293,7,7),(0x96746,7,8),(0x96733,7,9),(0x968c7,7,10),(0x967a2,7,11),(0x9667e,7,12),(0x4b32c,8,8),(0x9666f,8,9),(0x96495,8,10),(0x96524,8,11),(0x963a0,8,12),(0x4b343,9,9),(0x964c7,9,10),(0x9654a,9,11),(0x963ab,9,12),(0x4b430,10,10),(0x9687b,10,11),(0x96795,10,12),(0x4b42b,11,11),(0x967d8,11,12),(0x4b679,12,12),(0x74f9e5d,12,46),(0x646709bf,12,50),(0x12591a4,14,50),(0x1a49b91,14,54),(0x266a66a2,18,34),(0xc3c44b0,18,35),(0x2146df4,18,43),(0xb7451ab,18,48),(0xdc2918b,22,43),(0x46d3c1ab,24,34),(0x21b9af7d,24,35),(0x1dcbb889,24,36),(0x5639fbd,24,45),(0x14af6086,24,50),(0x18058fb1,24,54),(0x1a07c764,25,36),(0x1172c84f,25,50),(0xa89c85d,25,56),(0x2548b46,27,54),(0x5d74576e,29,36),(0x1d8b7877,29,44),(0x43d5df,31,54),(0x42a2c8ac,34,46),(0x6c26521,34,50),(0x3259700a,34,53),(0xd971c0a4,35,36),(0x1805ef1,35,40),(0x467cb3a1,35,43),(0x180ff05d,35,46),(0x36b46c8,36,40),(0x795c32ae,36,43),(0xc2595f24,36,46),(0x1f6667e2,36,48),(0x14b9a6ef,36,50),(0x5c923710,36,53),(0xafe2d6c1,36,54),(0x565b5a0f,36,55),(0xefaff,39,46),(0x2027d12,40,46),(0xad4f1c,40,48),(0x2f121ee,40,50),(0xbbfdad,40,53),(0x2a18dc1,40,55),(0x4004bf47,43,45),(0x1de0364b,43,49),(0x15e70e6a,43,50),(0x1811ce5a,43,53),(0x25cf7e67,43,55),(0x5ed4fc72,44,46),(0x43296788,44,53),(0x73a1ca3f,44,54),(0x20513153,46,47),(0x27c26012,46,50),(0x35c0c0a7,46,54),(0x1ba2542,46,55),(0x4f626832,47,54),(0x1c5a6341,47,56),(0x252ebe47,50,55),(0x5a8f01b,51,54),(0x1e04013,53,54),(0x22756c61,53,56),(0x4e5466f0,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x550563,![1,-1,0,0,1,1,0,2,0,0,0,-3,-4]),(54633,![2,-40,-22,-9,25,6,29,-2,-6,-6,8,-1,12]),(0x116ac7,![8,3,6,8,6,-16,2,-2,-13,-13,2,6,40]),(0x63a86e1,![3,1,-1,2,0,1,-2,4,-1,-1,-2,0,-1]),(0x935ef,![30,8,-5,18,-3,13,-19,40,-15,-15,-18,-3,-10]),(0x2b03ce4,![1,-2,-4,-1,1,-3,1,3,2,2,4,-1,0]),(0x13c5042,![2,-4,-3,-4,3,4,0,-2,-1,-1,-2,3,1]),(0x89a95,![9,22,8,-40,-8,-14,-4,7,-7,-7,7,12,-7]),(0x17afe4,![6,13,27,40,-12,-14,-4,5,-13,-13,-6,-6,23]),(0x8b7f1,![33,19,-5,-13,9,-18,-40,28,-2,-2,2,9,-9]),(0x108111b,![2,-4,-3,2,3,-4,2,1,-1,-1,3,3,2]),(0x26d73,![16,-40,-33,24,34,-37,21,5,-7,-7,35,26,22]),(0xab194,![11,-38,14,18,13,32,-40,-16,5,5,2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t3138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3138

namespace W113Vega13.C00.N3145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa64635f0018fa4d185133a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6f22524a7e0e6bed0aabc6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe5ded9249b587db612363c,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3c0a38053705350a2402190818140f012c02]⟩,⟨2,0x795c93e80c719689526056,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020134020c04]⟩,⟨2,0x7c48935894be6e5e10105a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020138020904]⟩,⟨2,0x37ece3f366c3127e1c43d2,0x1101001020011,[.raw 2 0x177dff5 25 0x139020a3b143a0f380f3705360a350a2c021d08180a0a2315]⟩,⟨2,0x14e478d0748661a2143a24a,0x110101010021,[.raw 2 0x35dddfd 19 0xa3c0a38053705350a24081d0219140f012f02]⟩,⟨2,0x822f1d0527b27b67ba4e7e,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f020a3c0a38053705350a24081d0219140f]⟩,⟨2,0xc8f2c51cbc904d4b3e82b2,0x100101211000,[.raw 2 0x37ddd7f 17 0x13802053c0a22021d0218021604150f0d]⟩,⟨2,0x33499f3507f4fd70031f70,0x1011010200111,[.raw 2 0x1d77fd5 17 0x53c0a22021d0218021604150f0d013802]⟩,⟨2,0xa7204a2c9e736c3034aad2,0x111021000011,[.raw 2 0x357dff5 19 0x12c020a3c0a38053705350a2402190818140f]⟩,⟨2,0x1dd9590188d01e95bf6afc,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x4b0cff70709d354137ccca,0x1110010000211,[.raw 2 0x15f7ff5 10 0x13c0201350134012f06]⟩,⟨2,0x7af3dbce9b46880307f9ce,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3145.length) := [(0x7ecd2e7525cd6bd73c80dec,13,36),(0x14d5e49033e69449a47633a,13,50),(0xa3a80ea3218c864188a0ae,13,53),(0xad4402208aac9a8a4988fe,13,59),(0x26ffca8ef06343cf0c2c720,15,36),(0xb65dcaa77df23e6c595082,15,54),(0xbeec16285a289b948ba1ae,16,53),(0xc84f3f86eed1a27e7bf510,17,36),(0x276e47b38590086182190c2,17,56),(0x9bc37a0214d61cfaff8628,19,36),(0x16a6e67ecc77adcd08abd62,21,47),(0x25f29a06f13f02e2b282e70,22,35),(0x1cc8dcae8387b37874282a,22,47),(0x11cf89acd63fce54feb3cf0,22,55),(0x100ae7ddfc5f722da7c738e,23,58),(0x82538e9e6940cf56f54990,24,29),(0x43b8e9581c6559d848eb6,24,40),(0x11fa563c8a58cf2e295f66,24,48),(0x10844b2bf36356f67db5626,24,54),(0x25e24b694a4d850b7a80a2a,24,55),(0x18a3dbbb9b40b7b7c4e298,25,29),(0xca9d063df02b96c3e577c,25,40),(0xa773791d2163bcfcbc25f6,25,48),(0xd0e59deb5174f4d07d40da,25,54),(0x9611cecc8e8ad672941a42,25,57),(0x48cc8eb10d63f11ef6900c,25,60),(0x32d09e8082df2fc73ac01b0,26,36),(0xbd178907034527ebde8756,26,55),(0x20cb4428d71ad1d44a1d3e,26,56),(0xe99c304246d4b04a284d4e,27,45),(0xd6de8fd59274899287db4,27,49),(0x4db063aef208b9aef639c0,29,29),(0x1719c5fad5fb14bc5bef968,29,36),(0x10cadf83360ad16b1678b1e,29,56),(0x1e5940cc7a2be4eccd450b4,29,58),(0x55d96d32f5a557def966cc,31,53),(0x754b4684af703d240156a,31,58),(0x24e6df82ba079619f681da,32,45),(0x11ad642a86b165cefa82730,32,56),(0x1e5a8630700ca41f10ecbec,33,36),(0x22de19929f52600584b1d8,35,39),(0xc870e7b4925cd3c213f6a,35,42),(0x53c0fe8186babc1ea4a0910,36,48),(0x765d240fecac67da5f2ce9c,36,57),(0xde6109a0a5b0920c8c7a89e,36,58),(0x3b537eeb4d8c204296487,38,53),(0xdf01c7c77527ea3582564,39,47),(0x15eddb9d2dfc8d9fc027aa,39,53),(0x281e36d7468635f999f98d,40,50),(0x2664ad8f9b1b89930eff04,40,53),(0x6fcb1a47146b372d14225,40,57),(0x3a373615d72c56752aa1c0,40,59),(0x2221f175d76490662908a3,41,53),(0x11fd86868235824af1e97e,42,43),(0x1794d1324da2783486b6eb,42,45),(0x680bd211131ad512de23d,42,49),(0x3e5ce0504dbb6a0e9a9ff,42,52),(0x8b22b1f8a5f12364243d09,43,45),(0xaa3dbca804eaf8d02aa467,43,48),(0x2b703b967b990a3aed05c7b,43,54),(0x162710637f132d0e5011b60,43,55),(0x4f1cd37194121b13aaef62a,43,56),(0x251861bd8d80a6e4ed6fa43,44,44),(0x2beeb29ec91146b53b28848,45,45),(0x97621759fea2ff6d2bab87,45,49),(0x381ffc6b7316527e6c11f4,45,51),(0x969858b0db35a0a058135f,46,56),(0x35d2c3016657d97515df86,47,55),(0xb2347bd3d77f543adbc0c4,48,54),(0x129dfad139bd07e434ea333,50,60),(0x15a0925df3132ec2cfe04df,54,54),(0x90ff29ee5a1478c00c36f4,54,58),(0x5771d5548e120783fd0183,54,60),(0xbe5ad78adfb3c1c3a9b2c3,55,59),(0x4b715cf86def8d72dbe6424,55,60),(0x67b13f64d09f65640f4e498,57,57),(0x12198b701d61a3e8136ae8d,59,59),(0x171b4e51dacc5213f8ecdc4,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3145

namespace W113Vega13.C00.N3146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x347c1f5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x193ff8ef,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10105211,0x110010002111,[.raw 2 0x35f7fd5 8 0x13b02013c020c04]⟩,⟨2,0x4833ba5,0x10110121100,[.raw 2 0x3dd775f 25 0x193c1e3b373a05381e37053501280821021d0c185515013902]⟩,⟨2,0x78f323,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020134020c04]⟩,⟨2,0xa068e43,0x101101210001,[.raw 2 0x375ddfd 10 0x1360134013306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3146.length) := [(0x9a8ba,0,0),(0x1358c0,0,1),(0x135e99,0,2),(0x135aaa,0,3),(0x13555c,0,4),(0x1359c1,0,5),(0x13597d,0,6),(0x13586e,0,7),(0x13586e,0,8),(0x135fda,0,9),(0x135be0,0,10),(0x13574c,0,11),(0x135afb,0,12),(0x1b84ef48,0,55),(0x9ab5c,1,1),(0x135aa1,1,2),(0x1359b4,1,3),(0x135970,1,4),(0x1354dd,1,5),(0x135a5d,1,6),(0x135952,1,7),(0x135c16,1,8),(0x135a8e,1,9),(0x135b98,1,10),(0x135a16,1,11),(0x1359a3,1,12),(0x9aeaf,2,2),(0x13551f,2,3),(0x135419,2,4),(0x135dd2,2,5),(0x135b12,2,6),(0x135862,2,7),(0x135a0d,2,8),(0x135747,2,9),(0x1352de,2,10),(0x135860,2,11),(0x135587,2,12),(0x9ac04,3,3),(0x135c42,3,4),(0x1358bb,3,5),(0x135929,3,6),(0x135bb5,3,7),(0x135ab0,3,8),(0x1356ce,3,9),(0x135ad5,3,10),(0x13585f,3,11),(0x135a80,3,12),(0x9aeff,4,4),(0x135758,4,5),(0x1357af,4,6),(0x135b9c,4,7),(0x1357b3,4,8),(0x135a28,4,9),(0x135e08,4,10),(0x1359b4,4,11),(0x135bf3,4,12),(0x9a8ff,5,5),(0x135bfa,5,6),(0x135a64,5,7),(0x135f3e,5,8),(0x135c4c,5,9),(0x135b08,5,10),(0x1359b6,5,11),(0x135661,5,12),(0x153c291c,5,36),(0x9ac9d,6,6),(0x13585b,6,7),(0x1357c7,6,8),(0x13592b,6,9),(0x1356f9,6,10),(0x135935,6,11),(0x1358d8,6,12),(0x9abf9,7,7),(0x1356a3,7,8),(0x1357f7,7,9),(0x13589f,7,10),(0x135af9,7,11),(0x135b89,7,12),(0x9aa58,8,8),(0x135a09,8,9),(0x1356e7,8,10),(0x135955,8,11),(0x13599a,8,12),(0x9a9fb,9,9),(0x135581,9,10),(0x1359c9,9,11),(0x135954,9,12),(0x9ad07,10,10),(0x135af4,10,11),(0x135b34,10,12),(0x9abb3,11,11),(0x135a72,11,12),(0x9ab3c,12,12),(0x747cec3,13,60),(0x53b62c3,14,60),(0x1f66c69,15,60),(0x32687ce,16,60),(0x1f9c442,19,36),(0x918ce61,23,55),(0x3e36743d,24,35),(0x9a4a4c,24,40),(0x3f2a7ed9,24,55),(0xa59622c,24,56),(0x13d3cc25,24,60),(0xa080c77,25,29),(0x4ad1d0,25,46),(0xa0371fb,25,55),(0x7a8aaef,25,59),(0x14a50309,26,36),(0xccd59f,26,55),(0x3dc3dcd,29,29),(0x4e01772,29,49),(0xb93b853,29,51),(0x549d606,29,56),(0x3eaf0920,29,59),(0x246781,33,36),(0xa7f3099,34,36),(0x64e0a612,34,43),(0x1b551f23,34,53),(0x5aa0f6c4,34,55),(0x567e7168,34,57),(0x352befa,34,58),(0xd0ed064a,35,36),(0x7599af4,35,43),(0x70315fb,35,53),(0x51c2e68e,35,55),(0x5b758c41,36,43),(0x42ac3f79,36,50),(0x28be1a0e,36,51),(0x3b7de464,36,55),(0x54f78a73,36,56),(0x92e7110b,36,58),(0x27583534,36,59),(0x2089e20,38,60),(0x3b563ac,39,53),(0x2df1a31,40,43),(0x190c2d,40,47),(0x3697c7d,40,53),(0x22d8dae,40,57),(0x45eb603,42,43),(0x3cdb24,42,47),(0x2c6f8d98,43,44),(0x4cf448a9,43,49),(0x40b0f6c2,43,54),(0x19685b02,43,55),(0x69fe5891,43,60),(0x3ed81e68,44,53),(0x17a3039b,44,59),(0x4b3670ab,44,60),(0x3820ef61,45,47),(0x28593adf,45,49),(0x2d44f20c,45,58),(0x3dea00c8,46,55),(0x3130eb9e,47,59),(0x26236228,48,56),(0x8d81b2a,49,53),(0x1da75c26,49,59),(0x7814503,49,60),(0x2debcd66,51,59),(0x81fa7ef,52,60),(0x25e7881f,53,54),(0x1bb0977e,53,56),(0x13d6045e,54,55),(0x2ce649ed,54,57),(0x4366a705,54,58),(0x43f83d94,55,59),(0x503b1f21,56,57),(0xdb2d2b6,56,60),(0x2bafb5df,58,59),(0x1b6930d8,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x43030,![19,3,34,-18,-40,17,6,-20,14,12,-18,-9,-18]),(0x2fd2b,![38,26,-32,-14,11,40,-10,-4,-16,-38,-25,-1,0]),(0x99d02,![33,-19,-4,-20,9,-33,13,10,40,-23,1,3,-2]),(0x11cc6c,![2,8,-40,10,25,-4,-14,-1,-3,-3,28,2,12]),(0x23b576,![8,-12,11,26,12,11,-7,-40,-19,-19,-23,30,28]),(0x5c226e,![30,-1,-7,13,4,-20,-1,1,1,1,-8,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t3146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3146

namespace W113Vega13.C00.N3147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2decb,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2e452,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,58766,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b012f012e06013302]⟩,⟨2,68098,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02143b193714360535322c1e24142302190815140c3215]⟩,⟨2,14243,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304013302]⟩,⟨2,0x2b6f0,0x112101010001,[.raw 2 0x35dddfd 10 0x13b012e012c06012f02]⟩,⟨2,9150,0x110101010201,[.raw 2 0x35dddfd 10 0x13b0133012e06012f02]⟩,⟨2,54284,0x110012000111,[.raw 2 0x35f7fd5 8 0x13302013b020304]⟩,⟨2,0x1a2c1,0x110210001111,[.raw 2 0x35f7f55 12 0x12f012e012c022408013b02]⟩,⟨2,18141,0x1101001020011,[.raw 2 0x177dff5 8 0x13902013a020304]⟩,⟨2,82536,0x101101210001,[.raw 2 0x375ddfd 10 0x1360134013306013702]⟩,⟨2,2380,0x121101010001,[.raw 2 0x375ddfd 10 0x13b012e012c06013702]⟩,⟨2,4589,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,25079,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013b012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3147.length) := [(2914,0,0),(6183,0,1),(6313,0,2),(6002,0,3),(6345,0,4),(6442,0,5),(6465,0,6),(5779,0,7),(6930,0,8),(6970,0,9),(7167,0,10),(6482,0,11),(6758,0,12),(3207,1,1),(6254,1,2),(6407,1,3),(6574,1,4),(6439,1,5),(6300,1,6),(6458,1,7),(6569,1,8),(6521,1,9),(6612,1,10),(6367,1,11),(6631,1,12),(3352,2,2),(6385,2,3),(5898,2,4),(6393,2,5),(6932,2,6),(6506,2,7),(6423,2,8),(6381,2,9),(6872,2,10),(6515,2,11),(6197,2,12),(3133,3,3),(6545,3,4),(6386,3,5),(6365,3,6),(6127,3,7),(6770,3,8),(6688,3,9),(6779,3,10),(6318,3,11),(6498,3,12),(3380,4,4),(5923,4,5),(6916,4,6),(6916,4,7),(6227,4,8),(6193,4,9),(6990,4,10),(6815,4,11),(6269,4,12),(3085,5,5),(7177,5,6),(6655,5,7),(6182,5,8),(6238,5,9),(7071,5,10),(6962,5,11),(6264,5,12),(2604,6,6),(5668,6,7),(7123,6,8),(7137,6,9),(5314,6,10),(5511,6,11),(6765,6,12),(3003,7,7),(7201,7,8),(7181,7,9),(6254,7,10),(5659,7,11),(6467,7,12),(2929,8,8),(5866,8,9),(6395,8,10),(6778,8,11),(5900,8,12),(2981,9,9),(6449,9,10),(6798,9,11),(5938,9,12),(2374,10,10),(5829,10,11),(6721,10,12),(3103,11,11),(7262,11,12),(3421,12,12),(0x3e51c,12,53),(0x30342,12,56),(0xc6462,13,36),(0x2831a,13,44),(40049,15,56),(81304,16,36),(0x382a6,19,56),(55603,22,43),(0x3968c,24,55),(0x90eb8,24,56),(0x3cf85,25,55),(94608,29,36),(4064,29,40),(83311,29,49),(0x4d88c,29,56),(40202,32,36),(0x41660,34,43),(0x15d171,34,53),(0x235a06,35,43),(0xef34c,35,46),(0x24752,35,53),(0x98600,35,59),(0x11e8b8,36,43),(0x220dea,36,44),(0x9551b,36,45),(0x2cf90d,36,46),(0x251153,36,50),(0x17f081,36,51),(0x1ca6ff,36,55),(0x2153bc,36,56),(0x317553,36,58),(0x4684e,37,56),(46800,39,53),(59501,40,46),(32033,40,50),(15226,40,53),(21505,40,57),(3127,42,53),(7838,42,56),(0x67f96,43,43),(0x8befe,43,45),(0x89ac2,43,55),(0x1110ca,44,46),(0x1b3efa,44,50),(0x530fa,44,53),(0x23d379,44,58),(0xf9d83,45,51),(0x2a42c,45,58),(0x30aca,46,46),(0xaf0e6,46,49),(84743,46,54),(0x47b88,46,56),(0x665ec,46,57),(0x456d3,47,53),(0x861b8,47,55),(0x475ec,48,54),(0xc75e6,48,56),(0x298a9,49,49),(0x1fa32,49,56),(0x680f2,49,59),(0xb589a,50,50),(0x74645,53,54),(0xf75d3,54,55),(0xcd50c,54,56),(0x173fca,54,57),(0x1d3d5a,54,58),(0x6a041,55,55),(0x57a1d,55,57),(0x2daa3,55,59),(0x1032e3,56,59),(0x4d7c1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46410,![1,-2,3,0,-4,2,2,-2,0,0,0,0,-1]),(237,![11,-20,31,-3,-40,19,17,-19,5,5,-3,1,-7]),(1143,![35,8,9,19,4,6,-4,19,-22,-22,-40,1,-7]),(716,![10,1,-7,-2,-2,4,-7,-24,-12,-12,3,30,40]),(72368,![0,3,1,-3,-1,-2,-1,-1,1,1,-2,4,-3]),(967,![4,2,-11,3,-17,-20,40,24,-20,-20,30,27,-15])]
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
theorem conclusion : AffineWireTree.Solves t3147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3147

namespace W113Vega13.C00.N3149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x151e81c180222c0f548ed2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x46cf988b4a6d1f1bf71ee,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xfb8faab9bc8ee6858d8e0,0x110101012001,[.raw 2 0x35dddfd 10 0x13b0130012c06012f02]⟩,⟨2,0x6c2f45426ae55901dd86,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x620569874b606ef52fea,0x101101012001,[.raw 2 0x375ddfd 23 0xf3b0a3a05350a34052e0a2c021d061802161913013702]⟩,⟨2,0x2c267cfffb37c74743736,0x1010010102110,[.raw 2 0x1df77d7 23 0x137020f3b0a3a05350a34052e0a2c021d061802161913]⟩,⟨2,0xafeb11d1bdd24fd7b622,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩,⟨2,0x54de69809e20b49e2f7ae,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩,⟨2,0x1271a630eaccc9284a048,0x1001010102110,[.raw 2 0x1f777d7 10 0x12f02013b0130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3149.length) := [(0x4819186fde23f52eee7dc,13,13),(0x16e75d2ac00e6e4a43dc,13,24),(0x48fc35239ad5a75746cfb4,13,36),(0x207a5ed33ba1318d07b60c,13,58),(0xa6035dd9bf1a65880fd04,13,59),(0x119b0ab72649476112bfc,14,58),(0x6d4a208ca0d3aa7b0cbda,15,55),(0x32aa5a6bb86150f68b9e4,16,24),(0x520ceca5f5943f8f0eb4c,16,29),(0x21afd036fde5f7e34510e,16,43),(0xf2d525dcc3700e0df0cf2,16,55),(0x63784d9860187f70db306,17,59),(0x8b321efdc1cb15f102378,20,24),(0x6cb323f80ff0abb0a9ef0,20,29),(0xec1f61bd57a12a0311516,20,43),(0x3702f19afe365b3c121a0,20,49),(0x180fc4d3eeacd71bc2724,20,52),(0x82b1622d89ee08cd9e3d8,20,55),(0x16d4274551a0e50d8325c,21,35),(0xae17d6fe79d40f46e6e9e,21,59),(0x6bfaf0fd120b4f7575e4,24,24),(0xb9f4d619827d61482ec,24,29),(0x8c90d42256de96a15170,24,39),(0x2bc475452ce9582dcb18c,24,41),(0x153f24ed486d1409f4091e,24,44),(0x22d5b54bc7944582493168,24,47),(0x48313260a0d2b894220d4,24,58),(0x16434a893ac5dce086da4,25,25),(0x11e90e65abbe23488ee04c,25,29),(0xe12c7c73a99e561a51c28,25,34),(0x1d7842179beca5b6788c4,25,36),(0x16af2aebc1ccec9c0f40d0,25,48),(0x17cfc5948b2e844ac0730c,25,56),(0x131ddc05a5e670a4551078,26,34),(0xfd7ceb5ead9383d9b622a,26,55),(0x13820197c04e816d9262ac,26,59),(0x7f633bd139e7d5ad74d44,27,44),(0x2e4f7a6a3eeaf1e7249a4,29,31),(0xb87417b1a84e08fa22ce,29,39),(0x26bcad99e04ec5a7171328,29,44),(0x26c44ae0134dffc61fe0e,29,47),(0x9b5d82615fbf54399b99a,29,55),(0x4015a98bce8fe18c38430,29,59),(0x950196a9e15faed71f9ac,30,55),(0x18ebb1beba7bda0db9caac,32,34),(0x2086ce5e0eb6712ecd68dc,32,36),(0x12fcee959bf087dba978b4,32,53),(0x150a6d576d63796587abde,32,54),(0x22d8a7c95338c663dd58c,32,56),(0x198311f3a8e0c58caaf6e,32,59),(0x60752fc1f7fd3612b29f8,33,34),(0x2ecfb9e78d276750b3978,33,36),(0xfd90deebc2781ab3de000,33,59),(0x623d104e7a01b6b80ef2c,35,42),(0xcd1ab5f438c965e7ec2c,36,41),(0x1e6d3c7d15cd43a016704,38,44),(0x1cdaa31e3ed8a887e74f,38,55),(0xb256fe3a869b6222c038,38,58),(0x179412927965c5e506ac9,38,59),(0x97311fe537bf9e7a6b7,39,45),(0x1728a4caf4f8e1559aa19,39,49),(0xbdad30808623963168e6,40,51),(0x2b52c84aba19154614496,40,53),(0x28192ebe6dc51a42a80d,41,55),(0x33688edad31c7d8f37391,41,59),(0x287557f320bb593bff321,42,43),(0xba6dee8320917ed2a044,42,46),(0x27d6dc5d4f456ba3b34c1,42,49),(0x54a9cd974b2433b760ff,42,51),(0x3f56a989f4973af007447,42,53),(0x204253209d2ad1ab320413,43,54),(0x726950a99bfd4d8d6e8580,43,56),(0x10411698587d474fa4cfa6,44,44),(0x1978595962ce9ce28fe6a3,45,45),(0x1873982cc7557ddaf41df5,46,58),(0x25678375cdcbce3c0e6814,48,56),(0xe80e2771fc9fdc33a1ffe,48,58),(0x82a954de188041dfa4a65,49,54),(0xdf989ae1bdaed35c4259,49,58),(0x469481d230a7a303f6d62,51,54),(0x3a1b812d69f25b6d6eb4e,53,53),(0x223e0ea7fb9259fedab6cb,53,59),(0x5501ddac6cebbef601100,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3149

namespace W113Vega13.C00.N3151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x194b6930ac49ed286d44da,0x120101011000,[.raw 2 0x37ddd7f 10 0x13c02013b0136013306]⟩,⟨2,0x5344d11247e24168b5f910,0x110101012000,[.raw 2 0x35dddff 10 0x13c0201360133012f06]⟩,⟨2,0x5ba5838083ea9961b0ab08,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa9d5c17a06f1be623489cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8dc092dced9ca5665c956e,0x110101010021,[.raw 2 0x35dddfd 23 0x53c053905370533052e1e240a23081d02191913012f02]⟩,⟨2,0x3cf73a48b9ec201dc90d3e,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x4d05b3e5119a347015bd0,0x110011002110,[.raw 2 0x35f5fd7 10 0x13c0133012f06013602]⟩,⟨2,0x1d7156b3d2d712567ace6,0x1001100112001,[.raw 2 0x1f5f5fd 10 0x13602013c0133012f06]⟩,⟨2,0x19b08be72b5376db9eb9bc,0x101101210000,[.raw 2 0x375ddff 10 0x1340201370136013306]⟩,⟨2,0x1846b04f8dc8601e81659a,0x1001010102110,[.raw 2 0x1f777d7 10 0x12f02013c0136013306]⟩,⟨2,0x263267a5e1149baf1ce43a,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩,⟨2,0x15d23fbcecdfc95ef12984,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩,⟨2,0x527b20d14a4730d5292a,0x110011200110,[.raw 2 0x35f5fd7 10 0x13b0138013306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3151.length) := [(0x165568208a555f1635a20c,13,13),(0x85c45ff4b5f531f7cbb88,13,31),(0x17b35d89405cd1fc2eb4d0c,13,36),(0x63ade2bea46d5bb0d1ef86,13,46),(0x1390b8a309ed9176f75a81a,13,58),(0x59b399021fda81e7a43326,14,58),(0x1e3e40e70d92bb5ccdee20,16,22),(0x1de960f76f9428339c51e4,16,47),(0x3e325d975294cd540110a8,18,43),(0xa719970540a4ed53f7d0f4,19,43),(0x6b770e8f447b5f6c3c5788,19,58),(0x6df62bddb74f0423262690,22,22),(0x5b46e62e24dbea7ab08a26,22,58),(0x15c6dea42c884926e5dfc,23,34),(0x74a361a9a19963f25251f2,23,43),(0x1084e7356dd056be835acc,24,30),(0x825dadee3816875d47f2,24,39),(0x522236d96993a0be6c1e6,24,40),(0x162072641fa7d48562115e,24,41),(0x10b5d5395ff2f1339007c06,24,44),(0x1b1b9a805afe052f804394,24,55),(0x2eed703f8132427e370060,25,25),(0x8e35f2016fbbf5e30dbd50,25,29),(0xb651d4154a4ece108a248,25,40),(0x7ffc159e945d9b60e4c84,25,41),(0x173e9a83d9efb934704574,25,54),(0x1dacacdb50df9f0cbf7f1a,25,57),(0x319a21b5d421bfd794b328,25,60),(0x154262648734d994b242734,26,36),(0x103b7ca029a570151867bcc,26,43),(0x16a9b3358c9cfdc6bb2d8,27,29),(0x15ec482f34f199f7c36ffa0,27,44),(0xc180b9e965c0d5da27f972,27,60),(0x7d1d0ebb19ec22bf988716,28,43),(0x78c2a7b8c8f2e754d2a6c,28,54),(0x2a531f2dd942f00f67a6fc,29,31),(0x11e85cbc394fcf916b3a8,29,40),(0xd507c93f86e1c69fe4e800,29,44),(0xb9e2ac6fe7f24caf28a1d8,29,60),(0x29e83ea8d597e507221fa2,30,43),(0x6e66a65cfd524cfca0325c,31,46),(0x7dfa264071550a38ef7c92,31,59),(0xf246ebe8b91c714c70e288,32,36),(0x1badc4f425d93e59c587e4,32,43),(0x64cb1d43bc4b2ae3a4b536,32,54),(0xc3e50d85f4d26abbe69202,32,56),(0x2794defa3492509c4311d14,33,36),(0x84da80a0b3481b3e46ce6,33,43),(0x459b779bbb776db7783754,33,58),(0x65ecb9aac087b3a484e9a8,33,60),(0x4e185ea6574d3d19bfba6,34,40),(0x831f9b880ced19104dfaa,35,42),(0x23effc829ed3672e52398e,36,38),(0x4b5fbfe2b1c1f79369a7de,36,41),(0x1b81d77928edde43127421,38,58),(0xda89b4e725a965bf5aa92,38,60),(0x631253c64d936762c76c,39,48),(0xe297ce27d3f1c8c5026e2,39,53),(0x946ad74740125a2d6c8c,39,54),(0xd9a2e4bbab4a6d436cb92,39,59),(0x7e350ecb1348b50977afe,39,60),(0xdc790be874e1d00146a42,40,46),(0x3c400619ce9bbc548a90,40,50),(0x1471bae83cc1fccf1b21ed,40,53),(0x2247ba056e15598060e0b,40,54),(0x43f80517659aab064ba8c,40,59),(0xd7329aa58f0586cd173f3,41,46),(0x17d7c064f9e6ad7a75cc,41,53),(0x535fdf122d5191fad9bd4,41,57),(0x29d9581d3e27e55b5046e,41,58),(0x212737e370e40abfbd330f,41,60),(0x28fc98b45fb3c8773e77d9,42,43),(0x15df7a1f8e551b511a7c03,42,49),(0x8cfa2b7e8c95aac34f594,42,52),(0x208c0474d38e58c50df4ee,42,53),(0x260bb887d398b23b14132b,42,59),(0x1e3f34ca9e0ab30f31656dc,48,56),(0x11da6dcdf4f838efee0b23,52,53),(0x963bc908147f324c8dfd,53,56)]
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
theorem conclusion : AffineWireTree.Solves t3151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3151

namespace W113Vega13.C00.N3153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24974fd97dc6c881b69a027e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x546e63dce85fb4257da11106,0x110101010021,[.raw 2 0x35dddfd 10 0x13d0224020a06012f02]⟩,⟨2,0x80ec7ffceced4d5c113c7918,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a501cf6ea1d3b974167e462,0x101001010021,[.raw 2 0x377ddfd 19 0x13d02053705300a24021f021904140210140f]⟩,⟨2,0x4d6e9bcf072d8bdf434605ca,0x101001020011,[.raw 2 0x377dff5 19 0x13d02053705350a2402190418040f140a140f]⟩,⟨2,0x558f0bf903aab59d8a728b1e,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x1cf536445a7100c8eda7242,0x100101211000,[.raw 2 0x37ddd7f 25 0x138020a3c0f3b05360a2e052c0a240a2202160615020d2315]⟩,⟨2,0x1ca5e6776c17fa6a7e7d3d80,0x110101211000,[.raw 2 0x35ddd7f 8 0x138020a04013c02]⟩,⟨2,0x28c029a9c8d40c3fa2cc9d10,0x1011010200111,[.raw 2 0x1d77fd5 25 0xa3c0f3b05360a2e052c0a240a2202160615020d2315013802]⟩,⟨2,0x145134253805e6bba5a83d2e,0x101101210001,[.raw 2 0x375ddfd 10 0x1360134013306013702]⟩,⟨2,0x252f3df087b86d304f0b226c,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3153.length) := [(0xf888dfe1e4e142fe2388dde4,13,36),(0xc0010567048db8a6d07807e,13,40),(0x55fce223754c1738b9ecb5ee,13,46),(0x8bd73a26157f1e145bdc67a8,13,58),(0xe4ee9abe18a24397b6eda322,13,61),(0x80b6a3f780b9140d3eb5222,14,49),(0x21601c986d677e4b16eea74c,14,51),(0x2e7442f576c9fe237347f990,14,58),(0x1a465281641c78c8c8709e898,15,36),(0x3cc9bbe6d8cd9e472212d5fc,15,46),(0x2b9a576cd58062d843d4f40,15,58),(0x4471215fedb7d60a16be053c,16,53),(0x34a62a601778af6ae0896e18,16,58),(0x26cfadbafa346e0d0f311484,17,36),(0x272e45802d7396b8be4f4de4,17,58),(0x6d25d4b6afeea31480b26bf6,18,56),(0x1c3f95488e8d4bbc630ff940,19,43),(0x3542436633cc244e64a752e,19,56),(0xfff03b929dc096991e630e28,20,44),(0x18e3d2517a5c10b71b5cafc8,21,24),(0x25e0179b0550d053bba05464,22,22),(0x6be3061bd4f1b9185f7c6ee8,22,55),(0x41c1b88e9598c15ffa6cdf40,24,29),(0x463a328a53084a7e75b1278c,24,35),(0xd45370ac54db27ce913c46a,24,40),(0x1ba2615708d4001a7f75aa,24,41),(0x1efeb0bf0e5195e311234886,24,44),(0x18290545e9aba7d374c08e22,24,55),(0x1076165f7d2e6c9295a907e,25,46),(0x192d6762375150354e10925a,25,54),(0x4fb1bda317d7d3bc022bc6a2,25,61),(0x126127f031878d41fb9f0a6b4,26,36),(0x23cabac450000ee90618e596,26,58),(0x2df67b8373a1a5ce05b3d4c0,27,55),(0x6744e25e8dd8a7c4bf7295f0,28,53),(0xea87b5d773fbc65c4192d0,29,29),(0x1db9191cfa5a209b77c739c54,29,36),(0xe34997dee94a06af8ceaf4a6,29,44),(0x7ccbc1a8d685a58a38187280,29,53),(0x1258b3ef13d4f2c20fcc5eb0,31,46),(0x318cdcf59766d5d5887e5f3c,31,61),(0xd5f66ac81ee099aac281bcc,32,43),(0x911ae19bff3dc8508ad47aec,32,56),(0x7f258f0c7ed35fa0c76051b2,33,58),(0x350aa2921f2eb01e78d039ec,34,54),(0x1bf5a8a76a6851659c66e33a8,35,43),(0x2a96082c54cc6862185b0106,36,38),(0x1ddc06fbb37a26fa829e1b08,36,41),(0x10232cf9de7eb097157b4a4a,36,42),(0x71639553e86c15a4d1a57f,39,45),(0x793afdc280b3c9a453b4b82,39,49),(0x942af20b80c440d21b850b5,39,53),(0xb0bb8f542c64d138e5275c6,39,59),(0x5571336f02c0e0f026ccd0,40,40),(0x403596bb895cc29550715c9,40,48),(0xbf16da0c363e4717b35a9b5,40,53),(0xaa44a304dae3dda870826ed,40,55),(0x5f55f6b9cef6b4af5a212f6,40,61),(0x9d7551bb13b7f0cad23bd65,41,53),(0x1b3c5ccbfcdcc3c86ff0070e,41,61),(0xcac377382e4a40d78ed252f,42,43),(0x399148184f74f23c8bd25ae,42,49),(0x9be3e959d209afc80397c85,42,53),(0xd5e98f9c4c8b7a7ce7ffc07,42,55),(0x96fba31f1141755016fc886,42,56),(0x15b4f12d9fd8cc5e4b0e5f5b,43,43),(0x3f3cf4b2e02a1fed122eb362,43,48),(0x1370e4a986c1e678a83a6f8ff,43,56),(0x119d5aca971a56f638cb77714,44,53),(0x1d7d72b28c5f24349643eb54f,46,51),(0x81f28787de29bb3ebce54f24,46,55),(0x187d4d2ead7582f6f18cc6c1,48,56),(0x43515331384c0eff8aa59a7f,49,49),(0x2833df7ad1fccaaeb40f0872,49,51),(0x3834f548145ce9037d9a20ec,49,58),(0x12801c93d90b1e8b5ca3a5c0,51,51),(0xd012b385c6ea343b61c180ce,54,54),(0x1543ae1fa30a7014655979bfa,54,56),(0xa29941274c40f8c23d8f622,55,60),(0x318a7f4617f2516c7c2902e6,57,58),(0x8072385aa3e8fde53b8d5820,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3153

namespace W113Vega13.C00.N3154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xda277b6,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0139012b06012c02]⟩,⟨2,0x62c2243,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020f3d053a052c0a23041d041902150f0f]⟩,⟨2,0xb8e950c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d0139012c06]⟩,⟨2,0x461e573,0x2010110101100,[.raw 2 0x3dd775f 6 0x13d02013902]⟩,⟨2,0xfedddc9,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013d02]⟩,⟨2,0x8533c7,0x210110101100,[.raw 2 0x3dd775f 10 0x13d012c012b06013902]⟩,⟨2,0xf26756,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩,⟨2,0x6763ca2,0x110101211000,[.raw 2 0x35ddd7f 8 0x138020a04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3154.length) := [(0x9fa93,0,0),(0x13f3d9,0,1),(0x13ef7d,0,2),(0x13ef10,0,3),(0x13ed35,0,4),(0x13eb4c,0,5),(0x13f244,0,6),(0x13efff,0,7),(0x13f0a7,0,8),(0x13f1c4,0,9),(0x13edca,0,10),(0x13ed6f,0,11),(0x13f372,0,12),(0x9f8df,1,1),(0x13ef6a,1,2),(0x13f049,1,3),(0x13edb2,1,4),(0x13ed4d,1,5),(0x13f313,1,6),(0x13f0c2,1,7),(0x13ee56,1,8),(0x13ed87,1,9),(0x13ee53,1,10),(0x13edf2,1,11),(0x13f56b,1,12),(0x9fa11,2,2),(0x13f54f,2,3),(0x13ecdd,2,4),(0x13efec,2,5),(0x13eec7,2,6),(0x13ee2d,2,7),(0x13eb87,2,8),(0x13ef19,2,9),(0x13f06c,2,10),(0x13f0d7,2,11),(0x13f15c,2,12),(0x9fbab,3,3),(0x13ed44,3,4),(0x13ed8f,3,5),(0x13ec1e,3,6),(0x13ee44,3,7),(0x13ea47,3,8),(0x13f005,3,9),(0x13f1ef,3,10),(0x13f22c,3,11),(0x13f263,3,12),(0x9fb6d,4,4),(0x13ef97,4,5),(0x13ef11,4,6),(0x13f156,4,7),(0x13f105,4,8),(0x13f155,4,9),(0x13f078,4,10),(0x13f22b,4,11),(0x13ecf7,4,12),(0x9fb9f,5,5),(0x13ee24,5,6),(0x13ef09,5,7),(0x13f3c7,5,8),(0x13ef97,5,9),(0x13f153,5,10),(0x13f022,5,11),(0x13e92c,5,12),(0x9f816,6,6),(0x13ef2d,6,7),(0x13f4bb,6,8),(0x13f51e,6,9),(0x13ef10,6,10),(0x13ee11,6,11),(0x13ecca,6,12),(0x9f8bc,7,7),(0x13f1ae,7,8),(0x13eee4,7,9),(0x13f128,7,10),(0x13ef85,7,11),(0x13f0c9,7,12),(0x9f993,8,8),(0x13ebfc,8,9),(0x13ed76,8,10),(0x13ed85,8,11),(0x13f009,8,12),(0x9f897,9,9),(0x13eaad,9,10),(0x13f0ba,9,11),(0x13f119,9,12),(0x9f8b8,10,10),(0x13f0e3,10,11),(0x13f2a5,10,12),(0x9f93b,11,11),(0x13eed8,11,12),(0x9fa69,12,12),(0x2dcbc8b7,14,36),(0x82c8b53,18,53),(0x15bc0d13,20,53),(0x5146a884,22,36),(0x8b94621,23,53),(0x26ba803,24,25),(0x7052108,24,29),(0x536cd072,24,35),(0x1f22e515,24,36),(0x7cc538,24,40),(0x24fb8838,24,44),(0x49f265,24,52),(0x449b3286,24,54),(0x61d0b3f,24,56),(0x476fa02,24,58),(0x6bc4878,24,61),(0x14700d97,25,54),(0x1d0dcc7a,25,56),(0x227d2482,25,58),(0x15a24f3,27,47),(0xa779296,28,53),(0x21d827b1,29,44),(0x12a38430,29,53),(0x104a02a4,29,54),(0x3a2229af,29,56),(0x249b02b6,29,58),(0x5cd44dc,29,60),(0x48bbeb6,29,61),(0x26260b2,31,53),(0x3b722769,34,53),(0x56c7a5d,35,36),(0x381b33b,36,38),(0x181136293,36,43),(0xb14b5dd0,36,44),(0x38f01529,36,46),(0x606b876,36,52),(0x2fce2869,36,58),(0x25caf5ad,36,60),(0x18995bfb,36,61),(0x2f22705,40,43),(0x24d0173,40,50),(0xafb157,40,53),(0x98e546,41,53),(0x31b9211,42,53),(0xda4e269,43,44),(0x4806c9eb,43,52),(0x126945bd,43,54),(0x926ddbe0,43,56),(0x7b09cc8a,43,58),(0x4b73a9a7,43,60),(0xaf93392,43,61),(0x817c1ac0,44,50),(0xf70854a,44,55),(0x4d2061f7,45,47),(0x6a7d5cb,45,54),(0x233e631,45,60),(0x261f53af,45,61),(0x2dd272f8,46,50),(0xf79b8c1,46,56),(0xee12037,47,52),(0x695831c2,47,60),(0x132d6ac,48,56),(0x267822,49,58),(0x59955cfb,50,51),(0x221f18d1,50,52),(0x13bd7c73,50,60),(0x7911093c,50,61),(0x8406e50,53,54),(0x3ad9b473,53,56),(0x22f414d6,53,58),(0x979663cf,54,55),(0x802592c3,55,56),(0x1146e4cf,55,58),(0x1572cb74,55,61),(0x89acc192,56,57),(0x6409ce4b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xba73d,![7,10,14,-9,-40,24,4,-20,24,24,-10,-16,-31]),(0x14365c,![23,1,-35,-40,26,-13,36,7,18,18,-28,-10,-3]),(0x33912,![36,34,7,10,-32,-36,3,3,-1,-1,1,-18,40]),(0x835222d,![4,0,1,-2,0,2,-2,-3,-1,-1,-1,-1,2]),(0x68e93,![0,30,19,0,-29,-6,-37,-13,35,40,23,-8,-33]),(0x24446d7,![1,-1,-4,2,2,-2,-4,0,1,0,3,2,2]),(0x1e19f2,![7,-3,22,34,0,-25,0,-17,-40,33,-15,18,4])]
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
theorem conclusion : AffineWireTree.Solves t3154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3154

namespace W113Vega13.C00.N3156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9c4b8f6ac942ba50b6928,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe4127cf709f667880186,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1eca94f93c21d2cba7a6c,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3a053705350a2b0a2402190418040d1411012c02]⟩,⟨2,0x20141c6529d6f84d7de76,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x7205efb524bce6719f1fe,0x1000120101100,[.raw 2 0x1fdf75f 27 0x13a020a39053305320a2c052b0220041d021a02190218080d1917]⟩,⟨2,0x8c5fc8e8eb6e7b4fb738,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a023232012a042902ac232820461d141a14160a0e01e113]⟩,⟨2,0x6c8dfa84be543207038c,0x111001210011,[.raw 2 0x357ddf5 25 0x3232012a042902ac232820461d141a14160a0e01e113013a02]⟩,⟨2,0x21fbf4a9dabab77cfbe86,0x111021010011,[.raw 2 0x357ddf5 27 0xa39053305320a2c052b0220041d021a02190218080d1917013a02]⟩,⟨2,0x25f5f0353a8d3c7b20f9a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x3666f8d78d26f65fe4852,0x1010010101120,[.raw 2 0x1df775f 17 0x137020a3a0532052b061d0219020e0a0d]⟩,⟨2,0x29dd7b6977ed4e3130d40,0x1010010201110,[.raw 2 0x1df7f57 8 0x137020134020004]⟩,⟨2,0x265628df2a68960692212,0x1010010201111,[.raw 2 0x1df7f55 8 0x137020004013402]⟩,⟨2,0x3092a877d5ecedbcd28de,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x1a38498489f80570d0f2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3156.length) := [(0x6195a3e0b2664724fa1e4,13,13),(0x897ca98da0c029d856568,13,50),(0x44d36747a0f2ff4b7ab84,14,14),(0x3fde9da5853351ecf0962,14,44),(0x5a2b7b9103e0bd24ce484,15,35),(0x18a0ca23b64d4882d262a,15,50),(0x90cf81ca7f724de500240,15,55),(0x1133c815212312423e2b4,16,46),(0x1133c815212312423e2b4,16,53),(0xc7ebe50f2f168ca1a8b62,19,43),(0x1faf9a10c42ee68526772,19,50),(0x24dbf88111fa0ba3b08a8,19,53),(0x87dba71b103610c0109d6,19,58),(0x28930663f39827b55c3e4,20,47),(0x339b22eb54f966c56a44,21,29),(0x267fbd129d732d4352c0a,21,47),(0x7c4ad8d550c1f58369fae,21,50),(0x2512daa752d9c192c378c,22,26),(0x23c8459f9fcc681fe7a6c,22,33),(0x2a1e8c514ad4a472af846,22,47),(0x17d9ad58c707a665ee26,22,50),(0xac4f5fe91c468ea8f6d2c,22,51),(0x3fd9b5ea2a2117abdcd80,22,53),(0x895618c0b8a47be4e9856,22,55),(0x385c52adf01f3100ac5e,24,40),(0xb048f270e0ef026052082,24,57),(0x13464b871c93fa91f93e0,25,29),(0x24f4b6ef4e32d59b7c88,25,42),(0x47c818fe39a760b06e9f6,25,54),(0x62f3b4df539e1d119a078,26,35),(0xeada9a5bedd3b6380cc8,26,45),(0x64b3d5ad98bfebc7c6f14,26,50),(0x8e3aa6e6bc77d2bec585c,26,54),(0x36f841cf469b0dc16294e,26,55),(0x664eae17e1ebbfe1809aa,26,56),(0xc664305787b25ca35a84c,26,58),(0x429ea3950af805b9c39a4,27,29),(0x12e2fa7089b78d1d05b1c,28,43),(0x6fcf4652c8f9bb3667c5a,28,53),(0x233f328713ecc144bd800,29,29),(0x7cf68f921b2abc991242,29,42),(0x8d2322412f7fa40f85824,29,47),(0x4be336c85dc56be35a3c,29,52),(0x50e72fd20f71b244cd0d0,29,57),(0xabf27753c3961c5a29c54,30,35),(0x3f3220eb22bc6bc460a68,30,53),(0x9a79f47b06318c11ea32c,31,46),(0x95f18ef7c4a1f1004b58,31,48),(0x3dcc9e7689ee374f7d960,31,49),(0x89e890508a7293bb9cf5a,31,55),(0x4c44f8ebec41c6cd5ab26,32,43),(0x58d9cd43a36f14e347df8,33,35),(0x69f836019792760e692ce,33,50),(0x475c41bcc34732d1b2330,33,55),(0x27c678c83f3643db9ba18,35,38),(0x31e153b6ee577ed5564c6,35,41),(0x27ab5c9de0dce63aaba86,38,50),(0x31e6295add4171f44b71f,38,58),(0xc1a304507bd2bbb5d927,39,47),(0x6aa0e182e6b8adaec33b,39,49),(0x10a0754ae665855ce7393,39,53),(0x703bdea3e04e8e123d2e,40,46),(0x4c6591b2ead749212940,40,48),(0xaef6cf2c05b23f567c8a,40,50),(0x64cc0c1a56d04ba94898,40,53),(0x44bd2ef0420879a65596,41,50),(0xdef107be54d90499642a,41,53),(0x18d88e04cc5cc53ac9316,41,58),(0x1ace3a780ec5f26f58323,42,43),(0x1ce265508c876dcc20c0b,42,47),(0x512743ce4e9dc3b0fd48,42,49),(0x4523e023d0b0f93bdb60,42,51),(0x12fd8c3d76f4a05e84ea3,42,53),(0x185becf97dcbf978855e2,42,58),(0x56e9473e617f233b0239b,46,56),(0x85a8b3ec4363e2a7ac18e,48,56),(0x68b1494ae013d2a663cc5,52,52),(0x1641bbc200f5558d106ed7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3156

namespace W113Vega13.C00.N3157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2d554,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2d9da,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x188b1,0x20110101100,[.raw 2 0x3fd775f 8 0x13902013a020c04]⟩,⟨2,84595,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13902053605320531052b142302190413020e020d1413]⟩,⟨2,0x1c7a6,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404012f02]⟩,⟨2,62032,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013a022404]⟩,⟨2,0x21c6c,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,21038,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1975e,0x101101210001,[.raw 2 0x375ddfd 8 0x134020004013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3157.length) := [(4613,0,0),(9106,0,1),(9919,0,2),(8364,0,3),(7793,0,4),(9997,0,5),(9466,0,6),(7865,0,7),(9400,0,8),(9721,0,9),(8382,0,10),(9077,0,11),(8231,0,12),(0x3f8fe9,0,43),(0x13e167,0,50),(4508,1,1),(8975,1,2),(9208,1,3),(9221,1,4),(8935,1,5),(9000,1,6),(9239,1,7),(8895,1,8),(8834,1,9),(9124,1,10),(9051,1,11),(9239,1,12),(5212,2,2),(8667,2,3),(7646,2,4),(10308,2,5),(9665,2,6),(7648,2,7),(8829,2,8),(9162,2,9),(8131,2,10),(9092,2,11),(8606,2,12),(4238,3,3),(8849,3,4),(8967,3,5),(9000,3,6),(8839,3,7),(9786,3,8),(9953,3,9),(9106,3,10),(9067,3,11),(8351,3,12),(0x4cb0b,3,43),(4987,4,4),(8026,4,5),(8533,4,6),(9930,4,7),(9866,4,8),(9721,4,9),(9769,4,10),(9012,4,11),(8802,4,12),(0xeedf0,4,54),(0x3d84c,4,57),(5015,5,5),(9537,5,6),(8044,5,7),(8578,5,8),(8761,5,9),(8313,5,10),(9078,5,11),(8986,5,12),(4639,6,6),(8575,6,7),(8837,6,8),(8926,6,9),(8702,6,10),(9049,6,11),(8965,6,12),(4960,7,7),(9832,7,8),(9715,7,9),(9793,7,10),(9048,7,11),(8832,7,12),(4182,8,8),(8071,8,9),(9390,8,10),(8999,8,11),(9953,8,12),(3916,9,9),(9195,9,10),(8992,9,11),(10102,9,12),(0x961bd,9,50),(4801,10,10),(9033,10,11),(9099,10,12),(4515,11,11),(9056,11,12),(4136,12,12),(0x79638,12,43),(0xb844f,12,49),(0x1e06db,12,54),(0x70dc6,13,50),(39977,13,54),(0x1db26,14,50),(0x1d1e4,15,49),(961,16,49),(0x38bf7,17,49),(0x19f1a,18,50),(42238,20,57),(76746,21,36),(0x28cf7,21,57),(23917,23,46),(0x1364fe,24,35),(0x9bcef,24,36),(0x7172f,24,44),(27495,24,45),(0xa4738,24,54),(0x26727,24,55),(0x8c20d,25,36),(39079,25,50),(5524,25,53),(0x1f7af,25,54),(0x37416,25,56),(74784,26,45),(0x1ac7e,27,57),(18960,29,29),(0x296ad,29,36),(78516,29,44),(0x20a80,29,50),(42212,29,53),(0x5b223,29,56),(0x21316,29,57),(66225,30,36),(74919,31,49),(27761,32,57),(54668,33,57),(0x718c8,35,43),(0x1bf8f8,35,47),(0xbb6bd,35,54),(7180,36,41),(0xefe80,36,43),(0x175296,36,48),(0x832c9,36,49),(0x40841,36,51),(0x6c540,36,52),(0x640b7,36,55),(0x2c56ba,36,58),(5839,39,53),(19273,40,53),(15573,42,50),(0x82c1b,43,49),(0x16e1dd,43,56),(0x11f789,43,57),(0x81494,44,46),(0x2eb24,44,50),(0x1e834c,44,53),(0xf243f,45,47),(64245,46,47),(0x4087f,46,49),(0x776e7,47,55),(0xa133a,47,56),(0x4ed4c,48,56),(87902,49,49),(0xb70e8,49,53),(0x123fc2,53,54),(0x5f411,53,55),(0xacb33,53,56),(0x5cd06,53,57),(0xc4e68,54,55),(0xf1440,54,56),(0xbfc6b,55,57),(0x912b8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(817,![28,-3,40,-5,-35,33,16,-34,-12,-5,-24,1,-6]),(804,![26,-7,9,28,17,-4,-1,16,-33,-40,2,-1,33])]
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
theorem conclusion : AffineWireTree.Solves t3157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3157

namespace W113Vega13.C00.N3163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x23a6c09bf82b6e0e7cf6700,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe048f1fad32febf3a426a0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x41f0c25e5c6b8da249a0494,0x110010000112,[.raw 2 0x35f7fd7 8 0x13d020136020604]⟩,⟨2,0x3ac3a4b0135cb2a429f5d0,0x110010000211,[.raw 2 0x35f7ff5 12 0x13d0201350134012f020c08]⟩,⟨2,0x41ebba8e9ddece1f32a83f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13b26470ec671de0c1b017c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x1869ffc3d05d932d30ffc58,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406012f02]⟩,⟨2,0x11af93d7308eb50a286c930,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x30cd4c1de62588d0f3c0de4,0x210010000111,[.raw 2 0x3df7fd5 10 0x13d020134020c020306]⟩,⟨2,0x5901fdd718cdf5cf712d1c,0x110001000211,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1e32ce94e0ea77a2b858fc8,0x110101001210,[.raw 2 0x35ddf77 31 0x12d022d3d5a3c0a3b05390f3819360f340a30052e02281e2316193418501b]⟩,⟨2,0x112c8d24771dc7622dcd534,0x101001011021,[.raw 2 0x377dd7d 12 0x13202013801370134022408]⟩,⟨2,0x126a3639f1655741b370f0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0xc7ba747616eebd5e0075c4,0x1001010110201,[.raw 2 0x1f775fd 31 0x2d3d5a3c0a3b05390f3819360f340a30052e02281e2316193418501b012d02]⟩,⟨2,0xe750f12b7ba35faddda0dc,0x101101010021,[.raw 2 0x375ddfd 12 0x13801340132022408013702]⟩,⟨2,0x1787c1dea77dac66643a6c,0x101101210001,[.raw 2 0x375ddfd 31 0x373d373c3736018734192e192b012a0a1c0a1b141916170a1201b919013702]⟩,⟨2,0x1d93305e5ff701be6f0fd8c,0x1010010101120,[.raw 2 0x1df775f 12 0x13702013801340132022408]⟩,⟨2,0x253beca67c590d1740502fc,0x1010010201110,[.raw 2 0x1df7f57 31 0x13702373d373c3736018734192e192b012a0a1c0a1b141916170a1201b919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3163.length) := [(0x4934627afc368ca9d72d050,7,29),(0x17634dc50d2fd68d69bfbc0,13,29),(0x73f9209d1a1e1130168923c,13,58),(0x1f79b5f513d5330a96f2340,13,61),(0x62aadf48ebada305740eb0,16,59),(0x2241f4f45b5ee6cf92ed60c,18,43),(0x46d021f739d51c8fdc58620,20,24),(0x4123606afd906681365bc8,20,25),(0x21843ab760b07e657afa40,20,38),(0xc2be4411cd9bf7f9e9a6bc8,21,36),(0x8acff8b593c83569ade568,21,52),(0x7aec61f394f72d1ca592fd0,22,55),(0x7e6826c60b2af30f4e7544,22,61),(0x39a91f9a001950c52f9f88,24,25),(0x83c00a46b9bdd0d614a27c,24,37),(0xc2ed5b3f076b6cdeb5db4,24,39),(0x62982c2776aa62cf7a4fdc,24,41),(0x1380aaabb3fdda95fd8f6128,24,44),(0x102e16fae642b5d1cddfafc,24,52),(0x3024f66d1f4d6f060c57c0,24,56),(0x4d67388efc523b7197571e8,25,29),(0x455841528ccb1c24291efd0,25,34),(0x9a0e178b794d3f2ea037a,25,40),(0x3ac823527ea99980def6b0,25,52),(0x6856e4c40160ad3190b6934,26,55),(0x2f9b44d0d7a1e9a8dbc0874,27,61),(0xba437cf7bd99d74860d6d4,28,52),(0x6bfebc351cbe1baf0a379f4,29,44),(0x515076af525d8289fbe2e94,29,45),(0x2a81ef26e1202b2f4664578,29,50),(0x585f4d6ac41a5865191258c,29,53),(0x26580e92ed15e3273f8b42c,29,61),(0x37c76ae692a60cb9f7327d4,30,55),(0x4b138b1fc4500f9f2df7f40,32,36),(0x87d3845d832ebe33f363f40,32,52),(0x89dbaa2eb82547f5fb7cf38,32,55),(0xba1afcab92f5bf8e458b5f8,33,36),(0x424b4069efc523fe13afeac,33,55),(0x30de8bb5e0d9b6368ad1254,33,61),(0x103605d67d1dd3689d2542c,36,38),(0x7c0672dc7ca823f5972416,36,40),(0x1e98bf0c1bf968edffe76c4,36,41),(0x10bed3ddba390f0debff7a18,36,48),(0x63acc351ba00fabfc924cc,36,53),(0x96b48ffa89b9cf7ba0a28,38,44),(0xc9581985bc504d9545b8f6,38,45),(0x9b39758a8a87c27647df36,38,54),(0x1ba1be7b8374f5a2d8694,38,55),(0x642d177611286f5cd40be2,39,49),(0xebcae2a51927f213f992f2,39,56),(0x1a78d07e52fd7313f1c49d2,39,60),(0x29a034855d08de132368c,40,40),(0x401df54a222fcd03490ede,40,48),(0x12cbc03963b8acea3489066,40,50),(0x134b322650d9b29c64356e9,40,53),(0xb01ba9b90f7ce4be31f034,40,54),(0xd8b8118d32d1aed49b6317,40,55),(0x8d03d5c43742555e13718c,40,59),(0xdba50b0de5724f39c80b930,43,43),(0x7760534141b0f7166c3ba8c,43,48),(0x13b318d3b43626035e315784,43,54),(0x151887eec5825e9351ebd2bc,43,60),(0x1c064710d7c5e2a7b9770d02,44,44),(0x19de5973096558fa1ccf4764,44,53),(0x808921fe04109c7783d94ec,45,45),(0x11f95318ac1b8ad19c535f0c,48,50),(0x4f44b1b3a99d6094d897852,49,50),(0x7d7e61cde1eae9a4d8986f2,49,59),(0x1f6a53bea5fc0bae20bbde2,52,53),(0xc5800ab718ee2b0d68259ae,53,61),(0x7fc9c0dfdf1bed4b79d1226,54,59),(0x987dc887655e90b17f34a9e,56,61),(0x4eec4bada810eb2c27b0ffa,58,61),(0x14b4690ac4f66c9812244cbc,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3163

namespace W113Vega13.C00.N3164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x18d67,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013d0138012b06]⟩,⟨2,69218,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013d0139012b06]⟩,⟨2,0x20988,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0139012b06012c02]⟩,⟨2,95583,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d0139012c06]⟩,⟨2,59084,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013d0138013306]⟩,⟨2,0x32a5f,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013d02]⟩,⟨2,10693,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013d02]⟩,⟨2,55967,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013d02]⟩,⟨2,96743,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406012f02]⟩,⟨2,2939,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13d0139012c06012b02]⟩,⟨2,73534,0x1010010201110,[.raw 2 0x1df7f57 25 0x13702233c0a3a1e3628340f2b01280a24081b0a1904183715]⟩,⟨2,70555,0x1010010101120,[.raw 2 0x1df775f 12 0x13702013801340132022408]⟩,⟨2,22981,0x101001011021,[.raw 2 0x377dd7d 12 0x13202013801370134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3164.length) := [(13888,0,0),(27785,0,1),(27735,0,2),(27700,0,3),(27718,0,4),(27711,0,5),(27687,0,6),(27710,0,7),(27765,0,8),(27818,0,9),(27728,0,10),(27648,0,11),(27719,0,12),(13866,1,1),(27674,1,2),(27673,1,3),(27697,1,4),(27742,1,5),(27890,1,6),(27647,1,7),(27818,1,8),(27843,1,9),(27715,1,10),(27673,1,11),(27508,1,12),(13838,2,2),(27731,2,3),(27869,2,4),(27662,2,5),(27720,2,6),(27656,2,7),(27688,2,8),(27667,2,9),(27685,2,10),(27861,2,11),(27804,2,12),(13869,3,3),(27732,3,4),(27745,3,5),(27759,3,6),(27751,3,7),(27742,3,8),(27703,3,9),(27730,3,10),(27726,3,11),(27707,3,12),(13818,4,4),(27805,4,5),(27715,4,6),(27856,4,7),(27760,4,8),(27779,4,9),(27716,4,10),(27498,4,11),(27573,4,12),(13838,5,5),(27678,5,6),(27696,5,7),(27669,5,8),(27678,5,9),(27753,5,10),(27851,5,11),(27882,5,12),(13808,6,6),(27653,6,7),(27637,6,8),(27628,6,9),(27723,6,10),(27893,6,11),(27918,6,12),(13844,7,7),(27683,7,8),(27654,7,9),(27712,7,10),(27894,7,11),(27924,7,12),(0xfa0a5,7,29),(0x1e9538,7,55),(13829,8,8),(27661,8,9),(27716,8,10),(27813,8,11),(27820,8,12),(13814,9,9),(27713,9,10),(27806,9,11),(27835,9,12),(13847,10,10),(27776,10,11),(27801,10,12),(13749,11,11),(27453,11,12),(13711,12,12),(67140,13,58),(0xe03eb,15,36),(0x1fc1d,15,55),(0x4e206,16,60),(73865,20,36),(60660,21,55),(0x5b0f6,22,55),(6313,24,39),(0x725e4,24,44),(0x978a9,24,45),(0x23816,24,47),(69026,24,52),(0x57326,24,54),(86022,24,55),(0x2a09f,24,61),(0x422d6,25,54),(0xc615b,26,36),(38193,26,55),(59006,27,55),(0x3b04f,28,36),(0x11d43d,29,36),(2941,29,38),(0xc4707,29,44),(0x1ebcc,29,50),(0x24fd6,29,51),(0x952b8,29,58),(0x27252,30,55),(39220,33,36),(0x141e05,34,43),(0x552c1,34,57),(0x1223ad,34,60),(412,35,43),(0x236cc,35,48),(7476,36,38),(2900,36,40),(35091,36,41),(0xeb07d,36,48),(0xb7b49,36,53),(0x62701,36,55),(0x268e48,36,61),(21976,38,54),(3832,39,56),(9053,40,43),(20969,40,50),(20840,40,53),(56509,40,58),(68279,40,60),(0x59171,43,54),(0x10ba8d,43,60),(0xc9c6d,44,53),(0xb0ca6,44,56),(0xb00ec,44,58),(34430,45,45),(0xa1b8f,45,47),(0x204a6b,45,60),(0x7e86d,46,55),(0x2e3eb,47,47),(0x273a7,47,49),(15119,47,56),(0xdcfc8,48,50),(0x4936a,48,52),(0xd9bf0,49,60),(0x4f534,50,52),(0x767a0,50,59),(0x5975c,50,61),(0x3ace9,52,53),(38703,53,55),(0x3b480,54,59),(0x7aa80,55,58),(0x21fb5,57,58),(0xaee32,58,58),(0x107a33,59,60),(80353,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(890,![2,16,-13,3,21,-16,-23,-19,-13,-13,-6,33,40]),(35869,![1,-1,1,1,-4,0,0,-1,1,1,-2,1,2]),(52013,![4,-3,-1,3,1,2,2,-1,-3,-3,0,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t3164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3164

namespace W113Vega13.C00.N3166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd6b4b9f7ff8b8cb1ba2d304,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x111118c2890b458719e8c50c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x48690043d0e9978e8875c368,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x367b30b52b1b748efcb5fb48,0x1012010000111,[.raw 2 0x1df7fd5 8 0x138020134020304]⟩,⟨2,0x2e65d94ff59492c41652c9fc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x694ad5b149917caeb7453ca8,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a3d0a3c0a3805370f350a2c0a240619040d140a1e15]⟩,⟨2,0x3a49ceb206f6529e8bce876c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020134020304]⟩,⟨2,0x1e76fac7f1192a7c90659c14,0x102101111000,[.raw 2 0x37dd57f 8 0x134020304013802]⟩,⟨2,0x42efaf29e375ad98f1783e84,0x110021000111,[.raw 2 0x35fdfd5 6 0x13302013c02]⟩,⟨2,0x8dd7a1f38945cff283cea9cc,0x110101010021,[.raw 2 0x35dddfd 19 0x53d053a053528241423081d020d190f012f02]⟩,⟨2,0x1ec896db8265864323c63d0,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f02053d053a053528241423081d020d190f]⟩,⟨2,0x238af0f4a9c8fab18f59c558,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩,⟨2,0x31f2517f107c16b5a4deafc,0x101101210001,[.raw 2 0x375ddfd 10 0x1360134013306013702]⟩,⟨2,0x1a85eb2a04551927c425f684,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩,⟨2,0x6617ca588aabeaa0aa591cc8,0x210010001111,[.raw 2 0x3df7f55 8 0x13a020134020c04]⟩,⟨2,0x1e4e4befc4111b27730618e0,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩,⟨2,0x3b26a004c413c1d3bfd2b1c,0x1000100111120,[.raw 2 0x1fdf55f 14 0x13d0135012f022402220a012c02]⟩,⟨2,0x206e9ec4ba17f1c0dfd4f804,0x111001010021,[.raw 2 0x357ddfd 25 0x33d013c013a01380235012e022c0823021d0713012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3166.length) := [(0x2ab0cbb3c7a9504af642e1f60,13,36),(0x7125533c4c816f0b23b733b0,13,44),(0x1c9a459307c9a8f69338d47e4,13,58),(0x10f44f2a02787cd2b7089731c,14,61),(0x8a647f44ac36b5e03816b5c,18,43),(0xa8e92dafd55dd55703467ee0,18,61),(0x397d9e33542be869f2428234,20,58),(0x4254c34fba2ffa17bd41e700,21,55),(0x66c336397eb5d1255f0b1160,22,35),(0x2c3b6bc1747b0383408f3428,22,55),(0x961841d8b276aa0378f00e0c,23,61),(0x128f5de84d37367747b7498,24,40),(0x1a12731a186e019cc91be84,24,58),(0x113462660d33b6b8689db0a4,24,60),(0x2e25ab0f8ca1f8ceb6dd2b78,25,25),(0x880d435c6be0744c59b7db58,25,29),(0x17f087c08e7cd8c34fb7dfe90,25,34),(0xe27931773e251232bbf1ef4,25,40),(0xcab848c9c49750a4f03da090,25,55),(0x131f0c7a772df1db42e4c0100,26,36),(0x8edce20182d25a93a42a98b0,27,55),(0x250726ca457532de0c2131f4,27,58),(0x3d3f3f9cadbbb94d3bb79540,29,29),(0xef65f3dfbd4552f09678978,29,36),(0x4c2c35dee85536ff6d2cc4a0,29,43),(0x8af43b2957bf0a492ed0e608,29,44),(0xd8065461056cfef5e38d5f98,29,52),(0x244ed785a949f78a78c5f9be,29,53),(0xd4be4bb2eb8dd5df8339bf90,29,60),(0xb58b6345e0275dbfad8510bc,32,43),(0xfc18f9415eea72157c2e50e8,32,45),(0x4d176a351d93651c75fca87c,32,50),(0x1bfa9878803793b0e0c50f04,32,52),(0x369b50d86cc6829b281b02c80,33,36),(0x3f52c21d7a62ece40e261f14,33,43),(0xa7864f6e682935729deaef8,35,39),(0x1f59ff0e12c0c0e3b97b05bbc,35,54),(0x31dd5ebe4d754c287ee167fc,36,38),(0x19d84fd1e8e8a60f0efa71b8,36,40),(0x4727e6ff955847f7622144b0,36,41),(0x2168c60d2bcebe43996fc1cd4,36,46),(0x1b6567c6c16cad679a68c566c,36,48),(0x65cbeb418546ef1c8217b476,36,53),(0xf9a067d30c907d4db9807ea,38,58),(0x5bf39a85eb0119fe438cea,39,39),(0x1964f24b03997e22384fcdc,39,45),(0x83b3776b662150ad24d03b8,39,47),(0x5e84388345cd05081df7932,39,56),(0xaca04081924f1f69452c560,40,44),(0x101b45882baad039ffff0892,40,50),(0x1f7688b162d1e0e81dc65323,40,53),(0x1b80d94b21d7d422fb10b8f8,40,54),(0xeac7f0c9eaad05ebf32b3aa,40,58),(0x2a400191433600dfc93f8c0,40,60),(0x1254e26b5b49b2325cc3df21,41,53),(0x97ede6fcb08abe85550e72a,42,45),(0x97bec672e8ed7aeb0fd0ca6,42,49),(0x1c9e46a9b7d7ebf5215c2f78,43,45),(0x2295ffdaa592f78cb8b80e4a,43,49),(0x1171a18612cfdee17e7f6b184,43,61),(0x12850664cfcfd363e74506d64,44,44),(0x30b8b89c175283b21f744cfc9,44,53),(0x26167e9fbc7c245921c572c02,44,56),(0x23df103ccb56747b996404b0,46,60),(0x25093a226a8be9f82f08de90,46,61),(0x83b7799764bc92e46d4748e6,47,55),(0x591a2a78d264f08c0f524f20,48,52),(0x101792fe645a6855a6a06c724,51,61),(0x105e760af8576ade910b39f15,52,53),(0x1c6a15981e829c646544cb4ce,53,55),(0x112f882767da080403dd2a39,53,60),(0x12f57ae971bc6b6897c267d81,53,61),(0xbe5f2de9f2cc9c3643772e86,58,58),(0x2e96fdf50893ef85220f37802,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3166

namespace W113Vega13.C00.N3168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2372b3e0506c283bee5122968,0x210010000111,[.raw 2 0x3df7fd5 10 0x13e020134020c020306]⟩,⟨2,0x1842bcb80c175cd04fb18f9dc,0x110020000111,[.raw 2 0x35fffd5 8 0x13e02013c020604]⟩,⟨2,0xf2da9fed9082bffafff20f34,0x110010000211,[.raw 2 0x35f7ff5 12 0x13e0201350134012f020c08]⟩,⟨2,0x1036a7938da0c9bb43ef5711c,0x110010000112,[.raw 2 0x35f7fd7 8 0x13e020136020604]⟩,⟨2,0x3d9bfbe0583447827d25bfc8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020134020304]⟩,⟨2,0x296c37476feb03d5fb51bef10,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x2133a421bc11ace886db4d6a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x180e2401e0c343fb63e495d90,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24f26ad132dca3345cdf98e9c,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3e053c053b053705360a22021d061902181413]⟩,⟨2,0x279316fb2c1df500e8da69a30,0x1101001020011,[.raw 2 0x177dff5 14 0x13b02013e013c0137013501340a]⟩,⟨2,0x33958d80ae2adf7301ed6bc0,0x1001110121000,[.raw 2 0x1f5777f 14 0x13c02013e013b0137013501340a]⟩,⟨2,0x1de9f16b67a124f7d3889f250,0x1010010201110,[.raw 2 0x1df7f57 27 0x13702323e0f3d143619355a340a32012a021d021a0a1912126917]⟩,⟨2,0x19968c32486eb5c9a91ee2948,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406012f02]⟩,⟨2,0xefba541cf58d7def1934bc58,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3e053c053b053705360a22021d061902181413012d02]⟩,⟨2,0x3e759893442e85c314c63180,0x101101210001,[.raw 2 0x375ddfd 27 0x323e0f3d143619355a340a32012a021d021a0a1912126917013702]⟩,⟨2,0x18efa28a77addb2cb0d990938,0x1010010101120,[.raw 2 0x1df775f 12 0x13702013801340132022408]⟩,⟨2,0x97a882b6d7d9a92e19c5c2ec,0x101101010021,[.raw 2 0x375ddfd 12 0x13801340132022408013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3168.length) := [(0x16662cb65e7ac8bec7e14cdb0,13,29),(0x2e902ad755587050823b4668,13,36),(0x43c1f994ec055e83a8e8d63f0,13,62),(0x1454cc4fa4c1bd43d45cf0588,14,29),(0x121c3e477fa229e70bda110e0,14,45),(0x468233965297d11e77276be1c,14,60),(0x1ae1d0be9e8884176d9c95904,14,62),(0x30ae07eea4d5f228829c4dad8,15,43),(0x4e246187bee7cf2c91621030,15,48),(0xcb1208df7b8ca08a4f661bcc,15,54),(0x14037c81a178ecea5b6cd52e0,16,48),(0x12e10b8b5a45632c013ddb414,16,49),(0x5263ab922647ea937b97594f0,16,59),(0x2b5ff5af44263e773b667ab38,18,43),(0x51b13773fd9af721b57bf358,18,60),(0x15342c3955f13a1cad1e4d7c0,19,36),(0x26ebe50aa415f2dc2fbcd77a4,21,60),(0x48c0d56e79e3b7aa898814590,22,55),(0x529473277620b6331ce0798c,23,60),(0x2b60bc1116f9e6ebe8f5d7198,24,29),(0x43dd302e49d4b2b6df999498,24,39),(0xc8c84331624b7f0b736a0548,25,25),(0x45a14d21aaebc57bbb8222e0,25,29),(0x1a743aadb5131247e76f7fb6,25,40),(0x5c59159b9cb003bf81c848da8,25,52),(0xe54e781975ee3eaafad7e87c,25,61),(0x10b184026f2b8a3ad2d0cbc50,26,36),(0x13b6ce5641291e4630fd8d2c,26,48),(0x7aa84c959bc3f49fdf411b818,26,55),(0x17d207ac6c446aa825b44fc3c,27,44),(0xc1e013667c2842598d3eca30,27,62),(0x8667142d64434acdc7488724,28,55),(0x1888d23b85cfedf259b0c5f8,29,38),(0x5cc2e19a503071ec37d149b3c,29,50),(0x147e167274a6f4fe74bc3b604,29,51),(0x6424a1a367e7b8a4738661458,29,53),(0xc437128d77b32bf3a1a222f4,30,53),(0x318d6e7a2338f4d17386f8fd4,31,53),(0x782e25da2edadd74d575a81a4,31,62),(0x1c35c101e9037d78b78e7a250,32,43),(0x1b854b89736a43da0ac4ce6cc,32,52),(0x94f13eb34e1654fa12c36f390,33,36),(0x5e3fb5d03e0198f7df55a4f0,34,38),(0x1d2be5b8e25ed72e0b895a10,35,40),(0x9613d2d0c95e1bceba69f48c,36,38),(0x54614516006fdd08993fe896,36,40),(0x16058b6043988d6690aa41f84,36,41),(0x21655317e107742c69a3ca30,38,52),(0x2765af604ef854e909bef110,38,55),(0x593540bd630548b4a7825188,38,60),(0xd1ebfbc51662e862a4643c7c,38,61),(0xd1a1b2ad675b65f6a49a84,39,39),(0x1a9cf9a502c16bc9bc0757216,39,45),(0xbe93b1e2871a85f953cd6fa8,39,53),(0xf3720fa67e01695ab4e5c8ba,39,56),(0xd5b8b04e9a0f8b0b8f1feb42,40,50),(0x169ab51492ad265896ebd7927,40,53),(0x9e22c377ec9ed1c6198e7b7b,40,55),(0x30cbb2d1879f987a4d99d5f6,40,58),(0x693eca5c2ad138b151c310bc,40,60),(0x7a3938e902f6fb164dd3170,40,62),(0x3e2666708eaaf8f66c490dc4,41,53),(0x155e0a914d331794b57d06f4,42,55),(0x268f56f9af81f9f21330c943e,43,43),(0x8dc2957eef2e29db60b24b876,43,48),(0x5c8ea8fd519882a7fb8f96c2c,44,44),(0x1907b286def8c189a4d7aa2dc,44,61),(0xbd12d15257f1525ff7054944e,46,50),(0x409191ef0125b334115e8dae2,46,58),(0x31aafe6a5bfb7cc870e60e356,48,50),(0x855f1c621919b76850565a3dc,49,50),(0x3b68e1467744b6d3770eea726,52,52),(0xa0d315e491e50b759d2a8dd0,54,59),(0xc463234f47c1320ed515eda34,59,59),(0x1d7865811e2b83154254eebe8,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3168

namespace W113Vega13.C00.N3169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2e369,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013e0138013306]⟩,⟨2,46141,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f651,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,21352,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0138012b06012c02]⟩,⟨2,58669,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013e02]⟩,⟨2,0x22cd3,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013e02]⟩,⟨2,28266,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020134020304]⟩,⟨2,34073,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013e0138012b06]⟩,⟨2,18496,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,91176,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406012f02]⟩,⟨2,70955,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013e02]⟩,⟨2,3732,0x1101001010012,[.raw 2 0x177ddf7 6 0x13b02013d02]⟩,⟨2,31457,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201390135013406]⟩,⟨2,24113,0x1010010101120,[.raw 2 0x1df775f 12 0x13702013801340132022408]⟩,⟨2,0x1b223,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3169.length) := [(4238,0,0),(8489,0,1),(8542,0,2),(8520,0,3),(8501,0,4),(8504,0,5),(8477,0,6),(8456,0,7),(8489,0,8),(8462,0,9),(8494,0,10),(8479,0,11),(8435,0,12),(4243,1,1),(8449,1,2),(8481,1,3),(8540,1,4),(8477,1,5),(8530,1,6),(8445,1,7),(8517,1,8),(8524,1,9),(8477,1,10),(8474,1,11),(8490,1,12),(4218,2,2),(8458,2,3),(8507,2,4),(8457,2,5),(8540,2,6),(8480,2,7),(8494,2,8),(8523,2,9),(8494,2,10),(8457,2,11),(8497,2,12),(4241,3,3),(8495,3,4),(8487,3,5),(8496,3,6),(8496,3,7),(8471,3,8),(8494,3,9),(8468,3,10),(8489,3,11),(8483,3,12),(4243,4,4),(8489,4,5),(8484,4,6),(8489,4,7),(8455,4,8),(8466,4,9),(8481,4,10),(8464,4,11),(8524,4,12),(0x4e7541,4,36),(4253,5,5),(8490,5,6),(8490,5,7),(8495,5,8),(8487,5,9),(8488,5,10),(8499,5,11),(8523,5,12),(4232,6,6),(8479,6,7),(8460,6,8),(8460,6,9),(8487,6,10),(8480,6,11),(8486,6,12),(4239,7,7),(8514,7,8),(8503,7,9),(8476,7,10),(8525,7,11),(8447,7,12),(4237,8,8),(8496,8,9),(8470,8,10),(8485,8,11),(8497,8,12),(4243,9,9),(8471,9,10),(8510,9,11),(8484,9,12),(4251,10,10),(8517,10,11),(8497,10,12),(4272,11,11),(8508,11,12),(4239,12,12),(0x4529d,13,34),(9065,13,54),(0x3e016,13,58),(14364,14,55),(83547,15,36),(5245,15,58),(0x520d0,20,55),(49126,21,55),(0x91720,24,34),(23885,24,36),(0x4b83b,24,44),(0x7a8d5,24,45),(0x1a062,24,54),(62142,24,55),(0x2473d,24,60),(0x48b38,25,36),(92424,25,45),(0x42a37,25,60),(58980,26,36),(0x62aa5,28,36),(0x22c3d,29,43),(0x8e3f1,29,44),(55931,29,51),(0x7d0c1,29,58),(50241,31,55),(57135,32,55),(92565,32,58),(0xcff4f,34,36),(2496,34,38),(0xade9d,34,51),(0x27555,34,53),(0x3ecde,35,48),(12152,36,40),(56118,36,41),(0x2cab0,36,48),(0x1fb908,36,53),(0xd4c64,36,56),(11620,39,53),(49009,39,56),(9543,40,43),(30229,40,50),(40786,40,53),(9274,40,56),(10250,40,58),(0x431ee,43,43),(0x912a2,43,45),(0xc00cc,43,48),(0x5a6bf,43,54),(0x1088f4,44,53),(0x46058,44,56),(0xb94db,44,58),(0x42b59,45,45),(0x91f58,45,47),(0x9f008,45,49),(0xed9eb,45,51),(0x45e1f,45,52),(0x47c09,47,60),(0xcbc66,48,50),(8473,49,55),(33846,50,57),(0x1b605,51,54),(0x364da,52,53),(0x5af19,53,55),(0x5de2d,53,60),(9972,55,55),(65179,55,56),(0xb3f74,55,57),(0xcaf32,55,61),(96168,57,57),(0x8e3c1,57,58),(0x6adf0,58,58),(0x2ef23,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82364,![2,-1,1,1,-2,-1,1,-2,-1,-1,-2,2,4]),(78842,![0,3,-2,0,4,-1,-1,-2,-2,-2,0,2,2]),(28873,![3,-3,-1,4,1,3,4,-2,-3,-3,2,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t3169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3169

namespace W113Vega13.C00.N3170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9b1417b6576c8c940150fb0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x56ee63b13764995b41eb4ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e259a3df2909f9f159b5e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3ecfca4c7fbd728debbba0a,0x10210101100,[.raw 2 0x3df775f 14 0x13b020138013401320224020c0a]⟩,⟨2,0xbdb9ccbf8c8da21fc41870,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13b020a3905360a3205312823021d041908130411020d2815]⟩,⟨2,0x2cad4e86d0d02ffedb6f072,0x10110102100,[.raw 2 0x3dd77df 8 0x13b020132020c04]⟩,⟨2,0x383b9104ffa0178ec406d06,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020134020304]⟩,⟨2,0x3dac831e810bb5dabe27648,0x210010001111,[.raw 2 0x3df7f55 8 0x13a020134020c04]⟩,⟨2,0x34dfb301a2065eace2c9392,0x1110010000211,[.raw 2 0x15f7ff5 10 0x1390201350134012f06]⟩,⟨2,0x4aae43c542a7396c2aa427a,0x110101010201,[.raw 2 0x35dddfd 10 0x1390135013406012f02]⟩,⟨2,0x3b4a5f929af91c3a827d598,0x1101001012011,[.raw 2 0x177ddf5 8 0x132020c04013b02]⟩,⟨2,0xffb895e397de4725bea6f8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x138020134020304]⟩,⟨2,0x1ec72700b029e13b4be93a0,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x1d803a220f071a3160fa09e,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201390135013406]⟩,⟨2,0x2628a6c355bed7fe5f2f910,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩,⟨2,0xeeec54cae6d37a417392b0,0x1010010101120,[.raw 2 0x1df775f 12 0x13702013801340132022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3170.length) := [(0x96da1c9f8fa7e9d0291070,13,13),(0x2c26babff6830ec637ec63c,13,24),(0x1253de18860fc5a440fb1b24,13,36),(0xd1829d0eac280b46ff9b2,13,40),(0x34385f1f1547735e4034afe,13,46),(0x10e7d62c9659b2945ce1f77e,13,58),(0x976515688ef7623189799b4,15,36),(0xa062487560f792474418c4,16,24),(0x6764723b2b7b62014211a6,17,43),(0x14b9fb4f3da89a105607ffd0,17,49),(0x18fc46490300f030cdcef4,17,50),(0xe844ccdc469b60bf43a99e,17,52),(0x24906ccf099c8d7b2b003fa,17,54),(0x247e592406c10218ccf43ac,18,25),(0x27bafd828f69d1611be12cc,18,54),(0x235dcd03c405c21b1d5a300,19,25),(0x15ea8751c109838c3b1d9e,19,43),(0x559c69dde02b94093f99544,19,49),(0x16c5885f7a3e9882e4c294fe,19,50),(0x4b3252040feba66b7b2b7a8,19,54),(0x1bffce458f6c14458eaf970,22,25),(0xaf08668cddf764c8c69da0c,22,36),(0x19f5baada5279023fedde9a,23,57),(0x12f8368875a05e4a2f755c8,24,29),(0x1f1c06dbeec1eb289528c644,24,34),(0x482b642e9b7b418a2a1ae4,24,39),(0x6cd164361dd2c432d503d2,24,40),(0x86a922194f1e1f472cb5606,24,48),(0xb119552e540b5c58e18e190,24,52),(0xfa383f8ea59bd7874992276,24,55),(0x1ccb0faa62d904e8fe44a74,25,28),(0x2953b4a86217d2e193e3da0,25,32),(0x60ab4874a3f61deec87264,25,33),(0x380f4b4b7ee7c725cd57c2,25,42),(0x1c5ebee7ee9166eb09b78480,26,36),(0x113cdd70f7c78259f42d4b6,27,56),(0x94f3d8b1104b66e8c46932a,28,50),(0x3ec2f9dacaaa602e8d41778,29,29),(0x64cd2943825a5830d07af6,29,44),(0x1fe42a2710527dbf181ed9a,29,50),(0x31b2b81ae2eff14487486d8,29,58),(0x7018f8deaa939fe0fcff106,31,55),(0x514bd5881ed2e544190060c,31,56),(0x2d030a718b21078f644bc71c,32,36),(0xac7ee6fe095909a7190ceb2,32,50),(0xfc37cc3af21ec857e505d0a,32,52),(0x1784516e62fe9003bc8df5ce,32,59),(0x93b5c9f15c4a8d525961af0,33,36),(0x89555c4e3ff30e63cfc870a,33,50),(0x352263fb60a25b157b629bc,36,41),(0x534a90951164b158037f39b,38,50),(0x272ad6ba951aa585864efb8,38,59),(0x3597f541089db66611d0c5,39,47),(0x6ec25a0914307c4e255a55,39,52),(0xcadc407fdc0381e3998066,39,53),(0x44344dbe7f68bb2e9098cdd,39,56),(0x101838386b6a599147ce667,39,59),(0x2837a306b49f0c37cde9b1f,40,53),(0x830dae47b976d52a81d411,40,57),(0xbf0353f00d0596e0d460d0,41,53),(0x24791b3566ebbe6bbcd8be,41,56),(0x1302210bc55d304bfb4596c,42,49),(0x6a6079e7061d533ccad599,42,50),(0x1c12ec0dc4e3162aff9be4,42,53),(0x81057508b66f9235cdb830c,43,43),(0x112abc4568466bd033671942,43,48),(0xb237de4092f111742670bf,44,53),(0xa57342058746394fdb6a3c8,44,56),(0x1604542ee162a9ccaa6301b7,45,45),(0x544bcf3edd9dddf724da1a6,46,57),(0x9c4fee05aaf589865d50bed,47,47),(0x1e6192dbd01a0470f9d2c4d,49,49),(0x2daccba3b89148eae02cfa4,51,53),(0x9f2c887b8430755abcd4a8d,51,59),(0x1d5f4021b8ba04090230c635,53,57),(0x1418910861475b8bd2da4e04,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3170

namespace W113Vega13.C00.N3171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x268be,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,70607,0x110012000111,[.raw 2 0x35f7fd5 8 0x13302013a020304]⟩,⟨2,0x237e9,0x100100111200,[.raw 2 0x37df57f 23 0x12b020a3a0a3805370a35052f052c021f0219060e1913]⟩,⟨2,58067,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,43391,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020134020304]⟩,⟨2,0x1a282,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13902013a020304]⟩,⟨2,82210,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0133012e06012f02]⟩,⟨2,92252,0x112101010001,[.raw 2 0x35dddfd 10 0x13a012e012c06012f02]⟩,⟨2,15791,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013a02]⟩,⟨2,43354,0x2110010001111,[.raw 2 0x35f7f55 8 0x139020304013a02]⟩,⟨2,84115,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013a012e012c06]⟩,⟨2,22335,0x1011011000211,[.raw 2 0x1d75ff5 23 0xa3a0a3805370a35052f052c021f0219060e1913012b02]⟩,⟨2,47340,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,30130,0x1010010201110,[.raw 2 0x1df7f57 8 0x137020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3171.length) := [(755,0,0),(2487,0,1),(2978,0,2),(1919,0,3),(1883,0,4),(1871,0,5),(2570,0,6),(2704,0,7),(3111,0,8),(3253,0,9),(1715,0,10),(1961,0,11),(2655,0,12),(0x1eea86,0,55),(1136,1,1),(1829,1,2),(1782,1,3),(2850,1,4),(2744,1,5),(2359,1,6),(2419,1,7),(2648,1,8),(2174,1,9),(2772,1,10),(2408,1,11),(2032,1,12),(701,2,2),(2057,2,3),(2783,2,4),(3492,2,5),(3235,2,6),(1328,2,7),(2330,2,8),(1764,2,9),(2433,2,10),(2195,2,11),(2751,2,12),(236,3,3),(2358,3,4),(2435,3,5),(2806,3,6),(1725,3,7),(3623,3,8),(2821,3,9),(2434,3,10),(2652,3,11),(2744,3,12),(1186,4,4),(1894,4,5),(1563,4,6),(3551,4,7),(2537,4,8),(2683,4,9),(2786,4,10),(2436,4,11),(1352,4,12),(433,5,5),(1628,5,6),(2707,5,7),(2550,5,8),(2983,5,9),(2044,5,10),(3038,5,11),(3012,5,12),(961,6,6),(2304,6,7),(1971,6,8),(2384,6,9),(2729,6,10),(3359,6,11),(2659,6,12),(1049,7,7),(2532,7,8),(2092,7,9),(2411,7,10),(2317,7,11),(2651,7,12),(639,8,8),(1692,8,9),(2801,8,10),(2613,8,11),(2075,8,12),(835,9,9),(3019,9,10),(2747,9,11),(2147,9,12),(496,10,10),(1340,10,11),(3292,10,12),(446,11,11),(2520,11,12),(570,12,12),(0x6c331,13,34),(0x125b5b,13,36),(0x46c23,13,50),(21775,13,54),(0x3bf24,15,36),(0x116c57,24,36),(0xadd69,24,44),(94590,24,50),(0x482d5,24,55),(0x8d865,25,36),(84416,25,50),(41766,25,54),(30008,25,55),(0x21bce,26,36),(65460,29,35),(0x138cd2,29,36),(1534,29,40),(0x85de3,29,43),(0xce7cd,29,44),(0x49723,31,55),(0x8e3f2,32,36),(0x443775,34,36),(59324,34,38),(0x9e423,34,53),(0x22e83,34,55),(0x5ef5b,35,46),(0x33ebd,35,58),(23029,36,40),(0xce5e3,36,44),(0x3cda1,36,46),(0x2a272,36,52),(0x2a437a,36,53),(35215,39,53),(5434,39,56),(28720,40,50),(53691,40,53),(5312,40,56),(38948,40,57),(0x8f88a,43,43),(0x5aabd,43,45),(70998,43,46),(0x214a7,43,48),(0x6ad70,43,54),(0xecb2d,43,55),(0x16a7de,44,44),(0x789b2,44,46),(0x10a078,44,53),(0x46f7c,44,55),(0xa541d,44,56),(0x60a6b,45,47),(0x99f05,45,49),(0xe1a64,45,51),(42321,45,58),(0xe9d1a,46,50),(0x5c3c3,47,47),(0x462c1,47,55),(0x95acb,47,58),(0x47612,49,57),(0x4b722,50,50),(14975,50,53),(0x91955,50,57),(0x103ed4,50,58),(0x550ea,52,53),(0x19597,53,55),(81646,53,58),(35176,54,55),(11009,54,57),(0x99af4,54,58),(0xa1240,55,56),(0xa653f,57,57),(0x26810,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(286,![6,-20,20,9,-40,6,26,-29,-5,0,-4,9,19]),(394,![13,7,-7,7,22,-21,-15,-17,-12,-8,-12,19,40]),(636,![32,-12,-34,9,17,40,12,-18,-21,-31,22,1,-14]),(678,![2,-13,-2,-40,-5,-7,-11,-9,16,-2,28,35,-5]),(814,![14,9,28,40,-22,-17,-30,23,-32,-13,29,29,-24])]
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
theorem conclusion : AffineWireTree.Solves t3171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3171

namespace W113Vega13.C00.N3175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x5422267685f16577f78a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1854645dc38d97289a56,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a390a38053705350a240219080d140f]⟩,⟨2,0x271e5f681a22176daaf94,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe268123a4191a1817084,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x212b890e1cc775a5adaf0,0x100100111200,[.raw 2 0x37df57f 23 0x12b020a390f38053705350533053102190217060e1913]⟩,⟨2,0x6adbcf79d286e9216dfc,0x100100211100,[.raw 2 0x37dfd5f 16 0x12b0201390138012c02240223020c0c]⟩,⟨2,0x1a6d597f9e7439a6bc0ea,0x110011000211,[.raw 2 0x35f5ff5 12 0x1330201390138012b020c08]⟩,⟨2,0x297bbe75172b8a3c35a0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013902]⟩,⟨2,0x99a0e51c910416516842,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013902]⟩,⟨2,0x1d7a46ee99c7f40fba5ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020139020c04]⟩,⟨2,0x274e8e6d3bf4b90f8f574,0x110101010021,[.raw 2 0x35dddfd 10 0x13c0224020a06012f02]⟩,⟨2,0x503dc4e4413a13773b7c,0x1000110121100,[.raw 2 0x1fd775f 8 0x13b02013c020a04]⟩,⟨2,0x2b8ffd1bad13e82dc308,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04013302]⟩,⟨2,0x3483cd274d22d83a53c,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013b02]⟩,⟨2,0x9a47a8a0fcc9305745ea,0x100200111100,[.raw 2 0x37ff55f 14 0x12b0201390138012c0224020c0a]⟩,⟨2,0x218c81b66edec62590612,0x1101001010021,[.raw 2 0x177ddfd 16 0x13a02013901380137012c012b02240c]⟩,⟨2,0x2f197e8750b4ed439b9ac,0x101001020011,[.raw 2 0x377dff5 19 0x13c020a390a38053705350a240219080f140f]⟩,⟨2,0x1b7f772cc06f52bcf00c,0x102101111000,[.raw 2 0x37dd57f 34 0x3903903903403db3203902b03290d28102703261e1e1e1c1e181e120ac619013802]⟩,⟨2,0x182471662d3d57f622c96,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x943b8db90bf170582c9e,0x101101210001,[.raw 2 0x375ddfd 10 0x1360134013306013702]⟩,⟨2,0x51334886756c08c17130,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩,⟨2,0xe98c6a27513f7e7f6594,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013902]⟩,⟨2,0x114489d1f32b2698328ba,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f02013c0224020a06]⟩,⟨2,0xd689fe77dbb687a9de36,0x2101111000,[.raw 2 0x3fdd57f 8 0x139020138020b04]⟩,⟨2,0x9aad983c08b69d860dba,0x1102111000,[.raw 2 0x3f5f57f 8 0x139020133020c04]⟩,⟨2,0x181e2d7128e6b8600c436,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩,⟨2,0x750c0f58487a01a55aec,0x1011011200011,[.raw 2 0x1d75ff5 16 0x1390138012c02240223020c0c012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3175.length) := [(0x2808759ccea0de401150,13,40),(0x11fb9821b59539b08d2f6,13,46),(0x5e4d7c9d3cbfb4f3c2488,13,60),(0x2381c345566c3a4ce12c,14,56),(0x4101370c5fed1302c26c2,15,46),(0x66f2b2be7b7eaf8e83ce,15,60),(0xe11231ce1fd71ffb7dcc,16,46),(0x25fbfa6963fd2fb80d6f0,16,53),(0x2362cff047aa7e85d2de8,16,60),(0x4bf11e66c53eaa03ff4ec,18,43),(0x4eb8bd2d4efe972b4b846,18,55),(0x5cb6dbd1e1c778256de4,18,60),(0x84252a19b876bd897ed16,21,44),(0x228913a3e6564d3065174,22,22),(0x976947125893054e3720,22,44),(0x3ca829a1a9666ae1d46,22,51),(0x7b23566789acdaa149e26,22,55),(0x208529e439a4c56d7a8b8,23,36),(0xacad62337faf81f1f9744,24,35),(0x6e51da648ea996d54cbc,24,40),(0x361ec38600579708d00ee,24,55),(0x4cdd5f9f93f8694fe0754,25,54),(0x1838d7c7de7f41cc6f570,25,60),(0x1259c929708f65a3fc000,26,35),(0x12c80859bdc91f1fd8ea30,26,36),(0x1af3ac4cc7bbc6ac8c9d0,26,46),(0x1c1c0549e11bc6f1ba2de,26,60),(0x192274cb55ac064c9518,27,55),(0x28b98b4c2375880198cde,28,55),(0x29469be9d919522fef6d2,31,44),(0x2f20cfcd931ef34d6426e,31,46),(0x3009a06dea1b61d5cfee8,31,51),(0x2617dab9546aacf309db8,31,55),(0x32fe61de1a9e10b789b92,32,43),(0x15983a020843153f8f5258,33,36),(0xd98c669bc9407de360ac6,33,60),(0x22121a290fd2662fcbbc0,36,38),(0xbaa1804b512bbf2c77a4,36,39),(0x24b478018c4e64caa1c02,36,40),(0x25e8592b3de87d7e1c824,36,41),(0x2d15dbe00ddb1511e936,39,53),(0x3f8c9c7fd0e1ffca2b4a,39,55),(0xc26595f0c21e59094832,39,56),(0xb7606170fa0e7d2ddf5,40,40),(0xd7e0bb99189592784724,40,46),(0x13281c4eddac57f62a8a1,40,53),(0x17129938875cf37f9d5b2,40,55),(0x94828c9939fa69bffe7d,40,56),(0xb2897d2f0d8de065e7f2,40,57),(0x2c1fd642db1a370afc783,40,60),(0x667abbee0b6e3d6e774,41,57),(0x19ca1dc5363ffc9612c3,42,51),(0x759f2f86429e54dd1ef1,42,53),(0x3abba6ea74a8067f860d,42,56),(0x78fdcf26c091cb919a69,42,57),(0x45555a863251f906177ba,43,48),(0x32c54584b1cfbc4587713,44,53),(0x494623220542e9e5d3fe0,44,56),(0x41f6b2bfd84a045805f76,45,45),(0x401abdd26e00cb8c800a0,45,49),(0x42430f84dbced672d1481,50,55),(0x538b2f4d82fbae889d92a,50,58),(0x6e6fef1545a13ad05054e,51,51),(0x176b09ca1830c2e745da3c,57,57),(0x86831c800c7a928f64a88,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3175

namespace W113Vega13.C00.N3176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7dcdfde,0x100100111200,[.raw 2 0x37df57f 23 0x12b02053c0f39143805370a350531021f06190c0e2813]⟩,⟨2,0x6b2803d,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a390a38053705350a240219080d140f]⟩,⟨2,0x2894126,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x154153f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5415357,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02043c023902380137043601350431082c0224082302190817]⟩,⟨2,0x3c71545,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x91f3c3,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013902]⟩,⟨2,0x6b39e84,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020139020c04]⟩,⟨2,0xfa0862,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1380224020b06013902]⟩,⟨2,0x19c1aaa,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04013302]⟩,⟨2,0x883cfd9,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013c02]⟩,⟨2,0x4971f9f,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013902]⟩,⟨2,0x2f18e7f,0x101101010021,[.raw 2 0x375ddfd 12 0x13801340132022408013702]⟩,⟨2,0x2cd3b70,0x101101210001,[.raw 2 0x375ddfd 10 0x1360134013306013702]⟩,⟨2,0x3703c2a,0x1010010201110,[.raw 2 0x1df7f57 10 0x1370201360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3176.length) := [(33126,0,0),(66019,0,1),(65831,0,2),(66239,0,3),(66325,0,4),(66123,0,5),(65912,0,6),(66272,0,7),(66116,0,8),(66152,0,9),(66303,0,10),(66175,0,11),(66056,0,12),(0x4ca57dee,0,36),(33143,1,1),(66442,1,2),(65970,1,3),(65898,1,4),(66114,1,5),(66401,1,6),(65921,1,7),(66104,1,8),(66136,1,9),(65880,1,10),(66098,1,11),(66227,1,12),(33461,2,2),(65832,2,3),(65598,2,4),(66118,2,5),(66845,2,6),(65593,2,7),(66102,2,8),(66128,2,9),(65510,2,10),(66058,2,11),(66363,2,12),(0x618a5859,2,36),(33099,3,3),(66298,3,4),(66150,3,5),(65839,3,6),(66359,3,7),(66123,3,8),(66119,3,9),(66400,3,10),(66148,3,11),(66047,3,12),(0x1d0cbd6,3,25),(33237,4,4),(66146,4,5),(65655,4,6),(66469,4,7),(66153,4,8),(66127,4,9),(66516,4,10),(66178,4,11),(65979,4,12),(33055,5,5),(66095,5,6),(66147,5,7),(66097,5,8),(66099,5,9),(66152,5,10),(66130,5,11),(66081,5,12),(33390,6,6),(65666,6,7),(66152,6,8),(66128,6,9),(65581,6,10),(66047,6,11),(66316,6,12),(33226,7,7),(66127,7,8),(66123,7,9),(66521,7,10),(66187,7,11),(66000,7,12),(33070,8,8),(66130,8,9),(66121,8,10),(66141,8,11),(66119,8,12),(33068,9,9),(66113,9,10),(66109,9,11),(66103,9,12),(33299,10,10),(66192,10,11),(65963,10,12),(33053,11,11),(66119,11,12),(33076,12,12),(0x10ec1c7d6,12,50),(0x303986fc,13,36),(0xb482587,14,36),(0x179d3ee7,15,36),(0x6ee56b8,15,43),(0x84ba325,15,50),(0x42be5b0,16,50),(0x519e7cc,17,50),(0x3a9aa65,18,50),(0x33371a,19,50),(0x2981b4a4,20,36),(0x7947746,20,43),(0x16b2e8ca,21,36),(0x4a4c789,22,43),(0x29624f0,22,57),(0x21ee87d5,23,36),(0x89983ce,23,55),(0x12b61b0c,24,35),(0x1f0db1ca,25,44),(0x1bff22f9,25,54),(0x1f0021f,25,55),(0x8681b0,27,36),(0x44fac88,27,43),(0x21ffecc,27,50),(0xeed1921,28,55),(0x9abc70f,29,60),(10806,30,50),(0x17a21ab,30,55),(0x1a2b53a8,31,36),(0x21a54b27,31,43),(0x4235531,32,55),(0x6909829,34,45),(0x8bf2995,34,49),(0xbc2f243,34,53),(0x29ccc8f,35,45),(0x2991dbd5,35,47),(0x11eb9349,35,51),(0x59fa28bb,35,56),(0x1ad4626d,35,57),(0xf182ab,36,41),(0x4fc8a8ea,36,55),(0x123b8cb,39,50),(0x1ca8b43,40,53),(0x23fdb0,42,50),(0x328cce9f,43,46),(0x2488dec5,43,53),(0x18f8a9f,43,54),(0x780fdfe8,44,50),(0x4201972a,44,51),(0x7c0cbbc2,44,53),(0xb5082086,44,56),(0x1096d0c1,44,57),(0xd67ba27,45,45),(0x2187a5ca,45,51),(0x4386c8b1,45,56),(0x334805ed,46,58),(0x640b4b7,47,51),(0xdadb4f0,47,53),(0x5d13720a,47,56),(0x93e9087,47,57),(0xdf8488,49,50),(0x3d66565b,53,54),(0x7a599c0,53,55),(0x444610f,53,60),(0x1cc89b51,54,55),(0x1369b059,54,56),(0x2059a395,54,58),(0x31477d34,55,55),(0xbb36761,55,57),(0xde1177bf,56,60),(0x4d65be01,57,57),(0x45acc085,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x117eb2,![13,-16,-40,16,26,2,-36,26,0,0,30,4,-10])]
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
theorem conclusion : AffineWireTree.Solves t3176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3176

namespace W113Vega13.C00.N3177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb7bc1556cc8840fd2f4e,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a390a38053705350a240219080d140f]⟩,⟨2,0x26e4b72b1e093f106428a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x987bd185ff57b9bf4f1a,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b027d3b643703290228322414191e1732150a1401fa13]⟩,⟨2,0x41c342d94be7260bc960,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x12fc46f5e76ddf2aedcec,0x110011000211,[.raw 2 0x35f5ff5 29 0x13302023b013a013901380236013502310130012f022b022302180619]⟩,⟨2,0x11023a6fc6de92b2eda92,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020139020c04]⟩,⟨2,0x574a5f4ed78f98b93a3a,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x1a8c2d4cc76766cc64b72,0x112001000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xe175c5c456d2ef87f820,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x1066d21db3c0d0c08069e,0x111001000021,[.raw 2 0x357dffd 29 0x13b02053a1437053305320a2b32240421061910180210020d28012d19]⟩,⟨2,0x4a8d33d4fad6571b801b4,0x100200111100,[.raw 2 0x37ff55f 25 0x12b020f3b05390a3805370531052c1e2404180417020d0f15]⟩,⟨2,0x4569ef0620045f175cf0,0x110101010021,[.raw 2 0x35dddfd 21 0xa3b053705350a2b1e24041d0219040d1411012f02]⟩,⟨2,0x189f3a78dd3db581f995e,0x1110011000211,[.raw 2 0x15f5ff5 12 0x133020c0401390138012b06]⟩,⟨2,0x185df2aee542795e1e5c,0x110200000111,[.raw 2 0x35fffd5 16 0x13b0138012b0224080139020c020706]⟩,⟨2,0x2e4645fc7d723e4ba782,0x110210000111,[.raw 2 0x35f7fd5 14 0x138012c012b0224080139020c04]⟩,⟨2,0x2b4bddc289e2562471f36,0x1101001010021,[.raw 2 0x177ddfd 16 0x13a02013901380137012c012b02240c]⟩,⟨2,0x148ddef7428328deb794,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013902]⟩,⟨2,0x179c8d21b712bbd5cbda,0x110100000121,[.raw 2 0x35dffdd 18 0x13b0138012b022408013a01390137020708]⟩,⟨2,0x3aa529aefbea53a824fa,0x1012010000111,[.raw 2 0x1df7fd5 32 0x1380203903903903403db3203902b0329102810271e1e1e1c1e181e110ac617]⟩,⟨2,0x219f1546c46c0f5bdee6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x25175fb9f74c8edeac4c,0x1010110100120,[.raw 2 0x1dd77df 12 0x13801370134022408013202]⟩,⟨2,0x4e7b74470895c3c4f98b6,0x120101000011,[.raw 2 0x37ddff5 21 0x13b0224040a3b053705350a230618020f020d0a0f]⟩,⟨2,0x501a295db3d6bcc1db52,0x1011011200011,[.raw 2 0x1d75ff5 24 0x7d3b643703290228322414191e1732150a1401fa13012b02]⟩,⟨2,0x2422f034324307162cecc,0x2101111000,[.raw 2 0x3fdd57f 8 0x139020138020b04]⟩,⟨2,0x1c9a2d92b6c64c8d1787c,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f020a3b053705350a2b1e24041d0219040d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3177.length) := [(0x3ee9015a0d68b4987bf84,13,13),(0x29a3a1198db72a85674,13,40),(0x8d0733b3f3a10616f4a6,13,58),(0x4b56c2af8808ff1cdc6d4,14,51),(0x7823eea15ed86e50086c,15,16),(0xde06274714d4d83c1b3e,17,43),(0x5333df8a21e43556ca9e,19,58),(0x114a4ddaea7e71b8a6858,20,35),(0xa88401043fef7adcf3f8,22,22),(0x34988a8a5913183863864,22,25),(0x1ad781d12d12febd62390,22,30),(0x487d7b9e744629ab0cc0,22,31),(0x2e1c558d9e2930fc949e,22,51),(0x11399d9ce3e05bade4bf4,22,55),(0x3e5adf7e639e466533c8,23,25),(0x27054eeae51d91ffc4a8c,24,24),(0x2b330aa131940572e32f0,24,25),(0xb7cbe1d177cca9345c34,24,38),(0x6dedff12d7560a4d35c6,24,39),(0x874d3a4898d793729664,24,40),(0x1348e109e6a3a6cb2608,24,42),(0x7eeae83b6b59619ac1cc,25,25),(0xbe376e27abf35b351c8c,25,26),(0x5d41b67c93fd1b168324,25,28),(0x2f03b6e8d651a85bc7594,25,29),(0xafcc14d10724ec4449ae,25,40),(0x1ec2af962d9efe5176f00,25,57),(0xc54964ee2bcf23efe0c16,26,55),(0x291a09c7cf7077c75ddc0,27,59),(0x2752a22d1e8a0d20303ee,28,55),(0x3dfbe231e66e95ab84be,29,40),(0x510d005913d80e52e355e,30,53),(0x760e3ca4540773474684,31,32),(0x8e186b0ec5a6f0ca4ee,31,40),(0x567a43bdd9b822113b564,31,51),(0x11399d9ce3e05bade4bf4,32,50),(0x7835b6381d9ffbe46ecc8,33,50),(0x78f08b4c34f2d24a0069c,33,55),(0x2d1d151a9162b230c7f9c,33,58),(0xba1b6927b748d987fe8e,34,38),(0x1a84cef304b55280d7ee,35,39),(0x5b936e898d6235ac9d220,36,38),(0x1ac4103ef5c9ff9c14d0,36,39),(0x6b393bb27d69e35431e,36,40),(0x1901fc8a37ec8f81d7556,36,41),(0x2b03d579b851e0b2db90,38,43),(0x49513f35c890a4655dff,38,55),(0x37ff65b53540827751b64,38,59),(0x2487c1fe9e9d8caa5a34,39,43),(0x6d03e56ef3e47d5b0421,39,53),(0x5b451d01dacfd3c16a2f,39,55),(0xd26c62909384ec851d8f,39,57),(0x14b15239572c064d3a4df,40,46),(0xd0f6cf02db6b937f65ec,40,50),(0xeb3dbb59a09fe3239675,40,53),(0x163fb127810150c0be874,40,55),(0x1a00063d77ae9accc0fe,41,50),(0x6cf823ad0e9f56db46f3,41,53),(0x56cb5798a2d82a40f69,41,55),(0xa7a570d27c10016e21ed,41,57),(0x86ce72a68e192d6b7d4c,41,59),(0xab4d734e8a85a2a1ba4a,42,51),(0x468cd0a121e218bcd070,42,53),(0x1041bd266e2d269cfbc7a,42,55),(0x4caea8ead413cf9a8aee,42,56),(0x606c164f718a856c45cc,42,59),(0x46f18914059402a046f25,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3177

namespace W113Vega13.C00.N3178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa500255f1a30d636ce5dc,0x100100111200,[.raw 2 0x37df57f 25 0x12b02053a0a39143805370a350531052d061902170c0e2815]⟩,⟨2,0x722975a4e4ca7e5eafe82,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7cffe6002cc5a2a09de2,0x110011000211,[.raw 2 0x35f5ff5 12 0x1330201390138012b020c08]⟩,⟨2,0x321e9db2a40d1fd3af6a,0x1001100111200,[.raw 2 0x1f5f57f 12 0x1390138012b020c08013302]⟩,⟨2,0x361257da73c10a2e4e63c,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13a02053805320531052b1423021904130212020d1413]⟩,⟨2,0x3e847a14aac6f03bf7d8e,0x10210101100,[.raw 2 0x3df775f 14 0x13a020138013401320224020c0a]⟩,⟨2,0x5d7253b3b2a9578a442f4,0x10110102100,[.raw 2 0x3dd77df 8 0x13a020132020c04]⟩,⟨2,0x4125a95fc419366eb896,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013902]⟩,⟨2,0x6943901626866f751cc66,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020139020c04]⟩,⟨2,0x1f4d9f28892b3df0750aa,0x100200111100,[.raw 2 0x37ff55f 14 0x12b0201390138012c0224020c0a]⟩,⟨2,0x463347c65c2bc7a0908e,0x112011000011,[.raw 2 0x35f5ff5 12 0x12c0201390138012b020c08]⟩,⟨2,0x492474ad7e472652f65c2,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013902]⟩,⟨2,0x34ba55d1f7d02b9152152,0x1101001210011,[.raw 2 0x177ddf5 23 0x53805320531052b1423021904130212020d1413013a02]⟩,⟨2,0x142cd3f42843a15b38f56,0x1012010000111,[.raw 2 0x1df7fd5 34 0x1380203903903903403db3203902b03290d28102703261e1e1e1c1e181e120ac619]⟩,⟨2,0x947791888f67449bb908,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04013302]⟩,⟨2,0xaf333715b5737b5dc6c6,0x102101111000,[.raw 2 0x37dd57f 34 0x3903903903403db3203902b03290d28102703261e1e1e1c1e181e120ac619013802]⟩,⟨2,0x3b0647a4610a423c9eb76,0x101101010021,[.raw 2 0x375ddfd 12 0x13801340132022408013702]⟩,⟨2,0xa01244c0503fc40b5b1a,0x1101001012011,[.raw 2 0x177ddf5 8 0x132020c04013a02]⟩,⟨2,0x669deac6e9cdfbe79a46,0x1011011020011,[.raw 2 0x1d75ff5 19 0xa390a38053705350a240219080d140f012b02]⟩,⟨2,0x9b822197d0068e495dcc,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3178.length) := [(0x3c626f77bd944b32f70e4,13,13),(0x118d6799a0e785ee39472e,13,46),(0x107fcfc4966f453ff0d6de,13,50),(0xcdcca31c76e1516f6ed48,13,58),(0xe08cd75da0c2773e458f6,14,50),(0x11a14e25fff1c086f46794,14,56),(0x35cdd7e8ecd2fd9d5fdd8,15,43),(0x74b654651643b47a2a5b8,15,50),(0xf29ace3a65c1c42671d56,16,43),(0x105f169d5e047afe3cc05e,16,50),(0x6e125309c112f005709f8,16,53),(0x20511463eef755e930936e,16,56),(0x17b63021413b09bdfa5084,17,36),(0x17bc02e12b5862a4ab7dbc,18,36),(0xd9398ec30d605dc16f72e,18,49),(0x9eb2876b4d96c9e20259c,18,50),(0xb2125fcbfe74f872c624,18,57),(0x9eebdb61a65ec6c0e49b8,19,36),(0x284f94c99f64a79d9cbde,19,49),(0x26b7850816041f607fd082,19,50),(0x82c3565d8bfc0ba493382,21,47),(0x1a51cd97a4298801631b54,22,36),(0x3c99d82cac88b40a18028,22,50),(0x41fe2f7d39c9cec061ba,22,56),(0x1a215278bab9b8d1e8b20,24,29),(0xba61fcd3ac56e25cb62b8,24,34),(0x1ab9d65ccd779018703d94,24,35),(0xe06ab8238e2af184013e6,24,55),(0xaf4ea840b1f9ba1914c10,25,34),(0x1031e92c9ed0946b89116c,25,35),(0x1477699265959dff2c1198,25,36),(0x3f7a43b6cc62d538ecfe,25,42),(0xc4b389e68ccbb1540ef64,25,44),(0x1856ad67130e4aeb8251ec,25,54),(0xf7381cdfc38ebfb4efa7c,26,36),(0x7dcd53888e5ea6b3dede6,26,50),(0x1fa168b1614460d816846,29,43),(0x1b61a1e1d90daa1ef4d44,29,58),(0x179579488db2f8abe139a0,31,55),(0x2b385c0248e6dc05e35cb0,32,36),(0x5b434c82667379a8def94,32,43),(0x75863cee827236266bcba,33,43),(0x752173f87da456e865298,33,50),(0x23341eb578b24f47e528,35,42),(0x620c089973c4a44d628fa6,35,47),(0x21915af4323a2a3186564,36,39),(0x5629f93332c9889a93dd4,36,41),(0x277c26642e4173ddf4383e,36,48),(0x7466b72cd28f69ce4d22,38,58),(0x224ffdb4dbb440c8c21da,39,50),(0x5e57b8b76ff88ec93b51,39,53),(0x301d5739b5259acf6eb9a,39,56),(0xbaa5ee4c0c1f1fdc60e1,39,57),(0xe98e42bd05999890a919,40,50),(0x11daa8197af51296fd42d,40,55),(0x12f422fa9e8e9758433a0,40,56),(0xedc5ce0550d1b546a0e6,42,43),(0x696dfee9b1f34a4707c5,42,47),(0x17d393d60a00d3a1a5747,42,49),(0x1767650138e131b92bcd9,42,56),(0x5cd903500257841d41756,44,51),(0x56028a9294248bebdd254d,44,53),(0x1b55a4d091b18edf263977,46,46),(0xee5602a9ce03344a24879,47,49),(0x16da6097268f85882baadc,47,53),(0x149f20285aaeb61fa69f66,49,49),(0xc78a945c361f189a0fe97,49,54),(0x2487e2b19d76794b1db203,51,51),(0x260f830933279a6423b7f0,53,54),(0x16a974a9e7d99b8edf565a,54,54),(0x103a664f142df097354b6f,54,57),(0x15fb5923f1c992c875c705,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3178

namespace W113Vega13.C00.N3180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f2a52ea5a9c95c5dcda,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9f1555bbfff09cc86e,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201370130012f06]⟩,⟨2,0x20eabf1a383441826fa,0x110101010201,[.raw 2 0x35dddfd 10 0x1370133013006012f02]⟩,⟨2,0xba55d8e3c3ddcd31fb0,0x110101012001,[.raw 2 0x35dddfd 8 0x138020a04012f02]⟩,⟨2,0xf22ba244d6065c0093e,0x112101010001,[.raw 2 0x35dddfd 8 0x137020a04012f02]⟩,⟨2,0x7e3ae9cafeb993eda00,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3a907af3f1ff10cf530,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x28a800fef1a254cef60,0x1012010101110,[.raw 2 0x1df7757 8 0x12f020a04013702]⟩,⟨2,0x65a420c05ccf4b8f4fe,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020137020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3180.length) := [(0x122ea79fac856e4dd564,12,13),(0x9f7e39ae4489b1f1c3c,13,13),(0x1d2476d6af92ade4d04,13,20),(0x476a40cc62ba0f08ef40,13,36),(0x394d2196420d633dbf26,13,44),(0x1a99d90100d86629601c,13,47),(0x3eaae32a3df75a1fb9a,13,49),(0x2772a139c2c90d437b60,13,54),(0x10ae47326ffce6c426f2,13,56),(0x22777940eb7893e51f5a,14,49),(0x1cd91fc0c019fad1a4d4,14,56),(0x49b12c635788a7ca4844,15,36),(0x2cd4c6c04a0cb8d62b2,15,56),(0x2dad9d29be5c3aa67ba,17,49),(0x4192d64dd840f147420,17,56),(0x21bd964bb698ca4ad64,19,56),(0xdfb76741c0396e65248,20,24),(0x2974c45a66fe2161b064,21,35),(0x1b8ffcc72a505972f0ea,21,48),(0x7129dbd4b3d123bed4,21,53),(0xce64dc924381fa2c68e,22,51),(0x724e86cae1b4cd98d5c,22,53),(0xc1ec31eb91e5fe94868,24,25),(0x31d7781a1151a25059c,24,29),(0xafda8d54d0530298de0,24,34),(0x25652d7ce85d163b2e24,24,36),(0x1dea07eb9de603238c,24,39),(0x13e9b2503647e2a34980,24,45),(0xf0344e381dea36f6628,24,47),(0x1677b90306d7312d3d64,24,56),(0x39d3409f2db0d615984,25,25),(0x91b96177532015897e0,25,29),(0xaeba179ac492ed38ee0,25,36),(0xcd0cfb28f0c51890d72,25,43),(0x1be0493270993d0bd81c,25,47),(0x44f644cfef15f6a56c84,25,56),(0xc34ae510cd1fc61ff8,29,29),(0x8a510684f335ec38ce54,29,36),(0x5f703d09a02011766e6,29,44),(0x6e90f3363c2dff4e02e,29,45),(0x447c8e97b4690b60e4a,29,49),(0x16046a29f8aff37b1c8c,29,52),(0x1d43838399bd5766c7c,30,36),(0x11125ab4fad1479425c8,32,35),(0x9a7db7daadca7cb79068,32,36),(0x275d8ca87381eef02506,32,54),(0x67c1459f005556679da,33,49),(0x25c67b58fa349224b72a,33,56),(0x10b132b548085ab9aa24,34,43),(0x33b368322d70980cc2f6,34,51),(0x171d29206967c16b3e78a,35,43),(0xeb7cfe1259d3e105bf9e,35,53),(0xdc5f74f064c873acef8,35,55),(0x1db74339ac7ec526d3b4,36,51),(0x5effe37a6809c3dbe9c,38,44),(0xaa3a216b3930200cbb,38,49),(0x12108e007db183d60c,38,54),(0x1f5e4103841803d48cb,38,56),(0x35064c955ee2b72867a,39,43),(0x1443cc2b9ca5e606a10,39,48),(0x9f619ed71879f1b8c5,39,51),(0x354a2eb054af2257bcd,39,53),(0x8a63f2400de2c1244f,40,46),(0x20aad996fd0016f2c4d,40,48),(0x564787e61fda523f45,40,53),(0x1c6e464d56f7fe83f9d,40,55),(0x1cc497c4270a0493f,41,49),(0x1bbf2fdcc3b4b28d7c,42,48),(0xdb07652c940381ca88,42,51),(0x3089a0ad50f3bebd42e,42,53),(0x9199a6aef30ab491739,43,54),(0x4ba4107eede6f8f8950c,44,44),(0xd66b7f42d72eb41e7c1,44,46),(0x33466e3aea3c6fcc863a,44,51),(0x5b4a3ee490c42bf6c2ed,44,53),(0x24ae99a1e692f7073751,45,45),(0x71ba629365cc4c8ad144,46,56),(0x17ef279fda1530e25acf,47,47),(0x61835cd1120d9d6cd00c,48,56),(0x3c991399d36057d526,49,49),(0x23ac31b560b436b54ebd,51,54),(0x277f7cfbae50b78df5b0,52,52),(0xd9c96029e9cf7c6e1ff,53,56)]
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
theorem conclusion : AffineWireTree.Solves t3180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3180

namespace W113Vega13.C00.N3183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x52073,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,29710,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2656b,0x1010210101100,[.raw 2 0x1df775f 27 0x13a021e3705330a320531142f052b1e240c1d021a041902102d17]⟩,⟨2,8177,0x101201010011,[.raw 2 0x377ddf5 27 0x1e3705330a320531142f052b1e240c1d021a041902102d17013a02]⟩,⟨2,6421,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370130012f06013302]⟩,⟨2,0x23e56,0x110101010201,[.raw 2 0x35dddfd 10 0x1370133013006012f02]⟩,⟨2,0x1ca73,0x112101010001,[.raw 2 0x35dddfd 10 0x1370130012c06012f02]⟩,⟨2,2679,0x102101011001,[.raw 2 0x37ddd7d 8 0x137020304013802]⟩,⟨2,58758,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201370130012c06]⟩,⟨2,52262,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩,⟨2,15605,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,8563,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,28506,0x100101211000,[.raw 2 0x37ddd7f 23 0x139020a380537052e0a240a22021904160215020e1413]⟩,⟨2,31905,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201370130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3183.length) := [(9089,0,0),(17804,0,1),(18609,0,2),(18433,0,3),(18347,0,4),(18933,0,5),(17601,0,6),(18168,0,7),(17886,0,8),(17773,0,9),(17596,0,10),(17440,0,11),(18617,0,12),(8981,1,1),(18131,1,2),(18561,1,3),(18345,1,4),(18703,1,5),(17367,1,6),(18472,1,7),(18164,1,8),(18173,1,9),(17906,1,10),(17468,1,11),(18585,1,12),(9662,2,2),(17418,2,3),(17734,2,4),(18208,2,5),(19358,2,6),(17195,2,7),(17396,2,8),(17921,2,9),(17751,2,10),(18467,2,11),(17946,2,12),(8806,3,3),(17934,3,4),(16852,3,5),(18982,3,6),(18085,3,7),(18420,3,8),(18333,3,9),(18921,3,10),(19283,3,11),(17430,3,12),(0x6bf79,3,48),(0xff99d,3,49),(0x95cac,3,53),(9100,4,4),(17770,4,5),(18214,4,6),(18217,4,7),(18277,4,8),(18062,4,9),(18387,4,10),(18417,4,11),(17892,4,12),(0xc406b,4,36),(0x7e67f,4,54),(8488,5,5),(19826,5,6),(17261,5,7),(18045,5,8),(18020,5,9),(18611,5,10),(19469,5,11),(16948,5,12),(8602,6,6),(18101,6,7),(17666,6,8),(17933,6,9),(17045,6,10),(16695,6,11),(19234,6,12),(9254,7,7),(18592,7,8),(18297,7,9),(18762,7,10),(18700,7,11),(17751,7,12),(9283,8,8),(18360,8,9),(18434,8,10),(18082,8,11),(18117,8,12),(9191,9,9),(18283,9,10),(18109,9,11),(18128,9,12),(9014,10,10),(17452,10,11),(18653,10,12),(8402,11,11),(19269,11,12),(8698,12,12),(0x12f4e6,12,53),(0x13d5bd,13,36),(11584,13,40),(0x33b89,13,44),(0x5656e,13,50),(12827,13,54),(40031,13,55),(0x24f71,22,43),(0x5ee62,24,44),(0x3301c,24,45),(0x4f2fb,24,54),(0x907da,24,57),(0x4c64d,24,58),(0x44415,25,36),(52473,25,46),(0x1e292,25,57),(58380,26,57),(83710,27,57),(0x3fa6b,28,57),(0x1c389,29,45),(97028,29,50),(0x7c8da,29,55),(5171,29,57),(0xe5aa7,32,36),(0x2fe6a,32,55),(0x80b19,34,57),(0x275f0,35,36),(0x2ce039,35,43),(0x2d9ac,35,46),(0x1cd2e6,35,50),(0x21554a,35,53),(31045,35,55),(0x283a41,36,43),(0x1bcce9,36,48),(0x132380,36,50),(0x5db0f,36,51),(0x1a6837,36,53),(0xc5db8,36,57),(33532,41,57),(6188,42,57),(0x3a50b,43,44),(0xa953a,43,45),(0x819de,43,47),(0x13747f,43,54),(0x7b8c4,43,55),(0x8aa96,43,57),(0xfb1bf,44,46),(0x213816,44,53),(0x7f597,45,45),(0x266fc,45,53),(0x1b6ff,45,55),(0x410c2,45,58),(0x18e0d,46,49),(0x1e4e5,46,51),(0x1f2e7,46,53),(0x5cc8d,47,47),(79043,48,54),(0x13e65e,48,55),(0xdc5eb,48,58),(44318,49,50),(0x100643,51,55),(0x1a25fc,51,58),(0x10ba42,53,54),(0x9d2e5,53,57),(27562,53,58),(0x79386,55,56),(0x27d0e,55,57),(0x93fb4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1081,![14,-28,5,30,5,-28,11,13,-19,-14,0,30,40]),(931,![10,-5,40,-13,-8,16,22,-25,-21,-10,-19,-4,1]),(157,![40,4,-15,-15,24,9,-14,7,-4,-33,-5,-4,-4]),(1775,![17,18,-11,-29,-8,-40,38,-13,2,1,20,38,-30])]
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
theorem conclusion : AffineWireTree.Solves t3183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3183

namespace W113Vega13.C00.N3184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x44425,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20974,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1cb49,0x110101010021,[.raw 2 0x35dddfd 12 0x13a0130012c022408012f02]⟩,⟨2,0x2273a,0x101001010021,[.raw 2 0x377ddfd 12 0x13a020130012f012c022408]⟩,⟨2,14054,0x101001020011,[.raw 2 0x377dff5 8 0x13a020130020704]⟩,⟨2,51035,0x112101010001,[.raw 2 0x35dddfd 10 0x1370130012c06012f02]⟩,⟨2,42509,0x101201010001,[.raw 2 0x377ddfd 12 0x137020130012f012c022408]⟩,⟨2,27649,0x100101211001,[.raw 2 0x37ddd7d 8 0x139020004013802]⟩,⟨2,14736,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370130012f06013302]⟩,⟨2,3871,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩,⟨2,43027,0x1010110121100,[.raw 2 0x1dd775f 8 0x130020704013a02]⟩,⟨2,0x18740,0x100101211000,[.raw 2 0x37ddd7f 23 0x139020a380537052e0a240a22021904160215020e1413]⟩,⟨2,23646,0x110101210001,[.raw 2 0x35dddfd 14 0x1370130012c022402230a012f02]⟩,⟨2,44608,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201370130012f06]⟩,⟨2,29776,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201370130012c06]⟩,⟨2,45676,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3184.length) := [(12138,0,0),(22495,0,1),(21693,0,2),(22845,0,3),(22738,0,4),(22721,0,5),(21370,0,6),(22840,0,7),(21858,0,8),(21914,0,9),(21710,0,10),(22640,0,11),(21522,0,12),(10932,1,1),(22376,1,2),(22468,1,3),(22189,1,4),(22530,1,5),(21697,1,6),(22441,1,7),(22565,1,8),(22425,1,9),(22685,1,10),(22841,1,11),(21941,1,12),(12340,2,2),(21592,2,3),(21811,2,4),(23046,2,5),(22631,2,6),(21509,2,7),(21517,2,8),(21357,2,9),(21711,2,10),(22833,2,11),(22007,2,12),(11457,3,3),(22809,3,4),(21774,3,5),(22303,3,6),(22777,3,7),(22321,3,8),(22361,3,9),(22223,3,10),(22439,3,11),(22869,3,12),(0x58d1ce,3,35),(0x4e54b,3,45),(0x45f0d,3,46),(0x11a4d7,3,50),(11313,4,4),(21907,4,5),(22136,4,6),(22738,4,7),(22422,4,8),(22488,4,9),(22462,4,10),(22622,4,11),(22722,4,12),(0x2082c4,4,36),(11633,5,5),(21827,5,6),(22077,5,7),(22146,5,8),(22210,5,9),(22249,5,10),(22249,5,11),(21061,5,12),(11287,6,6),(22276,6,7),(22711,6,8),(22729,6,9),(23156,6,10),(22980,6,11),(22992,6,12),(11362,7,7),(22456,7,8),(22482,7,9),(22296,7,10),(22224,7,11),(22630,7,12),(0x48e9e,7,55),(11533,8,8),(23073,8,9),(22922,8,10),(21675,8,11),(22528,8,12),(11588,9,9),(22918,9,10),(21661,9,11),(22586,9,12),(11339,10,10),(21512,10,11),(22780,10,12),(11164,11,11),(22918,11,12),(0x3eeddf,11,36),(12005,12,12),(0x11f1b0,12,45),(0x6cb61,12,51),(0x453b2,12,58),(0x5ab4c,13,36),(24821,13,40),(94743,13,45),(187,13,49),(0x3fd34,13,55),(0x20fbd,15,36),(41556,15,53),(73252,18,53),(23537,23,53),(0x71610,24,44),(0x721fb,24,54),(54999,24,55),(0x63c03,24,57),(72259,25,53),(0x20c96,25,57),(0xa613c,29,36),(0x8ab93,32,36),(36643,33,36),(0x925da,34,53),(91759,34,57),(0x1973ef,35,43),(0x1c55f,35,46),(41174,36,40),(8483,36,41),(0xa3b90,36,43),(0x218c3f,36,50),(0xec4c0,36,51),(0x10b57c,36,57),(17206,38,45),(33941,40,46),(8591,40,51),(19977,40,53),(25846,40,57),(0x1a455,40,58),(10423,41,57),(24996,42,53),(37014,42,57),(0x3aaeb,43,53),(0x90f3d,43,57),(0x8d09e,44,46),(0xd52cc,44,53),(0x91f44,45,45),(0x556fb,45,46),(0x18f8b,45,51),(0x914c6,45,55),(27492,46,50),(0x12e554,48,54),(0xeddd1,48,55),(0x8a269,48,57),(0x44bf0,48,58),(0x53ae1,49,51),(97061,50,50),(0x58020,51,53),(0xa75b0,51,54),(0x2ce40,52,53),(0x7418e,52,57),(0x38aea,53,57),(0x28a6e,54,57),(0x37da4,55,56),(95996,55,57),(0x2de755,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(726,![14,-6,12,23,16,-30,4,9,-28,-28,-23,34,40]),(718,![18,4,40,-15,-11,28,-14,-12,-24,-24,-21,9,-32]),(88,![40,5,-32,15,11,4,-22,15,0,0,-8,-4,-16]),(99,![4,35,-7,-4,11,8,35,-6,-9,-9,-29,-40,11])]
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
theorem conclusion : AffineWireTree.Solves t3184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3184

namespace W113Vega13.C00.N3186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8f72092,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4cddf95,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0x77220f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7b8f4d,0x110101010021,[.raw 2 0x35dddfd 12 0x13a0130012c022408012f02]⟩,⟨2,0x8c02339,0x101001010021,[.raw 2 0x377ddfd 12 0x13a020130012f012c022408]⟩,⟨2,0x1c0ab7c,0x112101010001,[.raw 2 0x35dddfd 10 0x1370130012c06012f02]⟩,⟨2,0x11b24c0,0x1010110121100,[.raw 2 0x1dd775f 8 0x130020704013a02]⟩,⟨2,0x939df60,0x101001020011,[.raw 2 0x377dff5 8 0x13a020130020704]⟩,⟨2,0x14e85e4,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013902]⟩,⟨2,0x6d329e5,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201370130012c06]⟩,⟨2,0x83f032,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013302]⟩,⟨2,0xa1733f5,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩,⟨2,0x4816b6,0x110101210001,[.raw 2 0x35dddfd 14 0x1370130012c022402230a012f02]⟩,⟨2,0x5085b04,0x100101211001,[.raw 2 0x37ddd7d 12 0x13702240223020308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3186.length) := [(35100,0,0),(69238,0,1),(68280,0,2),(69187,0,3),(70383,0,4),(68027,0,5),(69468,0,6),(69070,0,7),(69757,0,8),(69760,0,9),(69078,0,10),(70342,0,11),(68618,0,12),(0x315a9606,0,45),(34676,1,1),(68016,1,2),(69427,1,3),(69733,1,4),(67619,1,5),(70044,1,6),(68914,1,7),(70497,1,8),(70608,1,9),(69296,1,10),(70622,1,11),(68428,1,12),(34990,2,2),(69387,2,3),(68283,2,4),(70118,2,5),(68270,2,6),(69734,2,7),(69804,2,8),(69856,2,9),(70348,2,10),(69138,2,11),(70244,2,12),(34647,3,3),(69438,3,4),(69307,3,5),(69335,3,6),(69179,3,7),(69413,3,8),(69369,3,9),(69205,3,10),(69423,3,11),(0x65256011,3,12),(0x9f28f7d3,3,43),(0x64caf117,3,47),(0xce4262f,3,48),(0x4da07e91,3,49),(0x27543a08,3,53),(0x18ba0088,3,57),(35258,4,4),(70224,4,5),(69835,4,6),(69247,4,7),(69257,4,8),(69184,4,9),(67973,4,10),(68565,4,11),(68077,4,12),(36465,5,5),(68695,5,6),(68712,5,7),(68148,5,8),(68112,5,9),(69183,5,10),(68579,5,11),(70177,5,12),(35073,6,6),(68748,6,7),(70122,6,8),(70093,6,9),(68608,6,10),(69532,6,11),(68314,6,12),(34964,7,7),(69207,7,8),(69217,7,9),(70128,7,10),(69856,7,11),(69836,7,12),(0x1c4512f6,7,54),(34501,8,8),(68926,8,9),(69202,8,10),(69724,8,11),(69182,8,12),(34468,9,9),(69137,9,10),(69661,9,11),(69197,9,12),(35295,10,10),(69020,10,11),(70878,10,12),(34378,11,11),(69206,11,12),(35258,12,12),(0x2ab977ed,12,44),(0x62f933ec,12,45),(0x17d383b,13,36),(0x1b1181a8,13,55),(0xe844a58,14,35),(0xe556bd6,14,36),(0x15604952,18,36),(0x2971dd87,24,35),(0xb3fbc93,25,44),(0x1e813f90,25,54),(0x18983a6,25,55),(0xacb357,25,58),(0xcff1351,31,35),(0x26318129,32,36),(0x40cf735,33,36),(0x2da8a226,34,53),(0xc4d073,35,40),(0x3f6833f6,35,45),(0x3a2f3999,35,46),(0x53b4107,35,53),(0x3550f623,35,55),(0x1885aab,35,57),(0x7325b49b,36,37),(0xaa0f2c,36,38),(0x3f8ec2a7,36,43),(0x50f8757e,36,46),(0x2cbba979,36,49),(0x6d929020,36,50),(0x26181599,36,51),(0x78d6575d,36,55),(0x1b6970f,39,53),(0x2a18604,40,48),(0x49fb628,40,50),(0x16ffe00,40,53),(0x71cddb,40,58),(0x140d4a5f,43,53),(0x9de3378,44,48),(0x6a3cea3,44,49),(0x32bbd6e0,44,53),(0x595efb1,44,57),(0xc177fb0,44,58),(0xbac18cf,45,47),(0x4101983,45,51),(0x97bb6d9,45,55),(0x2b3d2680,45,57),(0x32d5df78,45,58),(0x8db7ac4,47,53),(0x3cc5402a,48,55),(0x241d49a,51,54),(0x971315b,53,55),(0x3fb17b22,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x120cadf,![1,0,1,1,1,-2,-2,0,-2,-2,-1,4,3]),(0x685f2,![23,37,25,4,-40,1,1,27,-15,-15,2,-33,19]),(0x2c42f93,![3,2,4,0,1,0,-3,2,-4,-4,-3,1,-1]),(0x8981b,![38,-36,-40,0,28,-4,-11,32,-3,-3,14,7,16]),(0x1d1180,![7,14,10,0,-26,-40,-12,29,14,14,11,-3,4]),(0xeee89,![26,25,-19,0,23,-40,26,-23,3,3,-24,28,-30]),(0x6c12f,![24,6,21,1,16,-22,11,-9,-40,-40,3,31,40]),(0x44af1,![13,-4,40,5,-24,-3,-15,9,-4,-4,18,-24,-5]),(29219,![17,-40,-18,13,10,21,-4,19,-5,-5,19,-2,7]),(0x1e1eb,![16,-7,33,0,-23,-9,-13,0,-20,-20,26,11,40]),(0xc7727d,![2,-4,-4,0,1,0,-2,4,2,2,2,-1,2]),(0x2b150,![21,-40,-40,0,8,-2,-17,39,18,18,15,-5,25]),(0x37158,![2,-26,12,1,24,40,-21,-1,-19,-19,-20,-5,-5]),(0x5d581,![26,-15,-17,0,18,-11,24,-14,-16,-16,14,40,-19]),(0x78103,![11,24,6,1,-21,-13,5,11,-21,-21,14,20,40]),(0x28cc004,![0,0,4,0,-1,0,-2,1,-1,-1,0,-1,-1]),(0x479d4,![11,-36,-20,14,-4,20,-25,40,8,8,23,-26,30])]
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
theorem conclusion : AffineWireTree.Solves t3186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3186

namespace W113Vega13.C00.N3188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,92640,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b72e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34c41,0x110101010201,[.raw 2 0x35dddfd 10 0x1370133013006012f02]⟩,⟨2,0x27aaf,0x100100111200,[.raw 2 0x37df57f 27 0x12b020a3b2339053805371e350533052f052c01270e19080e4117]⟩,⟨2,0x2401d,0x101201010011,[.raw 2 0x377ddf5 27 0x53919370a3205310f2f0a2b1424021f0a1d061902102817013a02]⟩,⟨2,27804,0x1010210101100,[.raw 2 0x1df775f 27 0x13a02053919370a3205310f2f0a2b1424021f0a1d061902102817]⟩,⟨2,24015,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,12657,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201370130012f06]⟩,⟨2,0x21b4e,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201370130012c06]⟩,⟨2,66299,0x110011000112,[.raw 2 0x35f5fd7 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3188.length) := [(5633,0,0),(10791,0,1),(10782,0,2),(11103,0,3),(11181,0,4),(10829,0,5),(10991,0,6),(11419,0,7),(10855,0,8),(10858,0,9),(11188,0,10),(11423,0,11),(11318,0,12),(5016,1,1),(9651,1,2),(12114,1,3),(11630,1,4),(11390,1,5),(11466,1,6),(11948,1,7),(10988,1,8),(10997,1,9),(11909,1,10),(11066,1,11),(11171,1,12),(4732,2,2),(12373,2,3),(11923,2,4),(11452,2,5),(11327,2,6),(12047,2,7),(10853,2,8),(10859,2,9),(11852,2,10),(11447,2,11),(11452,2,12),(4974,3,3),(10344,3,4),(10839,3,5),(10692,3,6),(9948,3,7),(11193,3,8),(11187,3,9),(10165,3,10),(10688,3,11),(10669,3,12),(74624,3,13),(0xd9bd4,3,43),(0x2b544,3,51),(5327,4,4),(10824,4,5),(10704,4,6),(10406,4,7),(11055,4,8),(11016,4,9),(10365,4,10),(11060,4,11),(11001,4,12),(5551,5,5),(10996,5,6),(10554,5,7),(11194,5,8),(11145,5,9),(10815,5,10),(10690,5,11),(10713,5,12),(5601,6,6),(10696,6,7),(11266,6,8),(11259,6,9),(10991,6,10),(10546,6,11),(10583,6,12),(5239,7,7),(10994,7,8),(11017,7,9),(10427,7,10),(11076,7,11),(10943,7,12),(5579,8,8),(11161,8,9),(11243,8,10),(10696,8,11),(10785,8,12),(5593,9,9),(11236,9,10),(10691,9,11),(10824,9,12),(5333,10,10),(10577,10,11),(10576,10,12),(0x57ca2,10,55),(5876,11,11),(11589,11,12),(5718,12,12),(0xc46d7,13,35),(0x221bbb,13,36),(7963,13,40),(6083,13,44),(7331,13,47),(0x425b5,13,50),(0x9fb44,13,55),(4219,14,36),(0x18e50,14,50),(45418,17,36),(0x2234d,19,50),(0xad698,25,34),(0x43aca,25,35),(0x3ac98,25,36),(1104,25,40),(80970,25,44),(0x1d0e8,25,50),(4667,25,52),(0x6bdbd,25,54),(0x1ced8,25,55),(0x4d481,25,59),(12651,29,50),(62438,29,52),(0x3bfc1,29,55),(0x3df84,32,36),(0x468e8,32,54),(0x400a5,32,55),(24555,33,50),(0x44ba1,34,53),(0x2bb77b,35,43),(0x8206f,35,49),(46645,35,50),(0xe856b,35,51),(0x439674,35,53),(0x66ad6,35,55),(0xe6d04,35,59),(54975,36,38),(0x43dba3,36,43),(0x251e2,36,48),(0x288019,36,49),(0xc089f,36,52),(0x5bf793,36,53),(0x8730c,36,55),(20392,40,53),(89399,43,46),(0xcf734,43,58),(0x2e004,43,59),(0x38d56,44,45),(0x15767c,44,49),(0x94a4d,44,51),(0x1a2edb,44,53),(0x9db3c,44,57),(0xfe36a,45,47),(0x6eb80,45,55),(0xf9e7f,46,50),(29820,47,51),(0x1c26f,47,53),(0xd68f5,47,59),(0x5fc0d,48,55),(0x134c96,48,59),(0x6ba28,49,50),(0x1d4db,49,59),(0x34eb1,50,50),(195,50,51),(0xc7d21,50,55),(0x27315,51,54),(0x58be1,51,59),(0x62d03,52,52),(0x12763e,53,55),(0x77c71,53,59),(0xb2aff,57,59),(0x85681,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(765,![17,-8,8,-6,8,-14,-22,11,-18,-18,-15,40,31]),(4349,![1,3,4,-3,-2,-1,-1,-3,0,0,-2,-1,-1]),(1044,![6,33,40,-34,-22,-9,-11,-27,3,3,-25,-7,-8]),(30367,![3,-2,0,-2,2,2,3,-4,-3,-3,2,-2,2]),(154,![34,22,-17,-31,-25,-31,16,40,-4,-4,38,0,-11])]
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
theorem conclusion : AffineWireTree.Solves t3188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3188

namespace W113Vega13.C00.N3189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1da22,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a756,0x101201010011,[.raw 2 0x377ddf5 25 0xa3b0f370a320a31052f0a24021f041d021802131e15013a02]⟩,⟨2,15927,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370130012f06013302]⟩,⟨2,61980,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,20139,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020c04012d02]⟩,⟨2,83566,0x1010210101100,[.raw 2 0x1df775f 25 0x13a020a3b0f370a320a31052f0a24021f041d021802131e15]⟩,⟨2,34189,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13a020a3b0a371e320531052d192b012a50230a1d0a1902134617]⟩,⟨2,45498,0x112101010001,[.raw 2 0x35dddfd 10 0x1370130012c06012f02]⟩,⟨2,86081,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x34028,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020c04]⟩,⟨2,28619,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013902]⟩,⟨2,0x18cd2,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201370130012c06]⟩,⟨2,34790,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201370130012f06]⟩,⟨2,5152,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201370130012f06]⟩,⟨2,39690,0x102101111000,[.raw 2 0x37dd57f 8 0x134020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3189.length) := [(4006,0,0),(8241,0,1),(8373,0,2),(8687,0,3),(8775,0,4),(8631,0,5),(8523,0,6),(8266,0,7),(8488,0,8),(8013,0,9),(8703,0,10),(8462,0,11),(8620,0,12),(4259,1,1),(7982,1,2),(9854,1,3),(8850,1,4),(8522,1,5),(8826,1,6),(7965,1,7),(8229,1,8),(7762,1,9),(8780,1,10),(8573,1,11),(8055,1,12),(3782,2,2),(8814,2,3),(9004,2,4),(8500,2,5),(8373,2,6),(8505,2,7),(8517,2,8),(7987,2,9),(9240,2,10),(8543,2,11),(8443,2,12),(4304,3,3),(8820,3,4),(8312,3,5),(7873,3,6),(7939,3,7),(7479,3,8),(8359,3,9),(8068,3,10),(9253,3,11),(7235,3,12),(0x142661,3,43),(0xf884f,3,58),(3683,4,4),(7881,4,5),(8766,4,6),(8847,4,7),(8277,4,8),(9369,4,9),(7966,4,10),(8305,4,11),(7755,4,12),(3873,5,5),(8228,5,6),(9294,5,7),(8269,5,8),(9242,5,9),(8913,5,10),(8510,5,11),(7688,5,12),(3889,6,6),(8707,6,7),(8057,6,8),(8529,6,9),(8861,6,10),(8952,6,11),(7857,6,12),(3820,7,7),(8925,7,8),(7823,7,9),(7639,7,10),(8110,7,11),(9800,7,12),(4310,8,8),(8763,8,9),(8662,8,10),(8291,8,11),(8673,8,12),(3816,9,9),(8395,9,10),(8536,9,11),(9419,9,12),(3443,10,10),(8049,10,11),(9243,10,12),(4256,11,11),(8220,11,12),(4108,12,12),(0x1c8556,12,50),(0x674c4,13,36),(0x80f3a,13,44),(98249,15,50),(0x1aba7,16,51),(0x83cd3,24,35),(0x40499,24,54),(0x4d999,25,34),(40430,25,49),(10037,25,50),(0x2d39f,25,55),(21930,29,47),(0x734b4,29,55),(0xf4a59,32,36),(0xcbff2,34,43),(0x376ce,34,45),(0x6d856,34,50),(0x160f08,34,51),(0x1bdcba,34,53),(28488,35,43),(0x154fe8,35,49),(0x6fb33,35,50),(0x1f44b8,35,55),(0x25de17,35,59),(45882,36,38),(0x4e852,36,43),(0xd075c,36,44),(0x94e4f,36,45),(0xebca2,36,46),(0x136411,36,49),(0x40c4e,36,50),(0xc30a2,36,55),(0x6e827,36,57),(544,38,40),(5097,38,58),(5865,40,43),(11717,40,53),(1700,40,55),(0x52355,43,48),(34113,43,54),(0x201c2,43,58),(0x671cf,44,45),(29052,44,49),(0xeec10,44,53),(0xd8dac,45,45),(0x7ed82,45,47),(0x30acd0,45,55),(68142,45,57),(0x172dc4,45,58),(12278,45,59),(19105,46,51),(0x6a2bb,46,58),(26438,47,49),(0xaa63c,47,57),(0x2c16d,47,59),(0x29b85,48,50),(0x5c18d,48,55),(0xbf8b6,49,50),(0x6a365,49,57),(0x492d4,49,59),(0x1c038f,50,55),(0x1137f4,50,57),(0x6d7c6,50,58),(0x94960,51,54),(0x760df,51,57),(0x4011c,52,55),(48374,53,54),(0x70d3a,54,55),(0x12aead,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89559,![2,-2,1,1,0,-2,-1,2,-1,-1,-1,4,3]),(982,![10,21,25,-12,-14,7,4,-19,-1,1,-40,-8,10]),(121,![0,21,-1,-40,32,7,-37,-9,-13,-19,7,19,-4]),(379,![17,24,16,-19,-33,-35,-19,36,-13,38,11,2,-40]),(3810,![1,24,-1,40,10,0,6,-18,-21,-7,-6,19,-31])]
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
theorem conclusion : AffineWireTree.Solves t3189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3189

namespace W113Vega13.C00.N3197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x428b9e159cf0dc4501877e4,0x110101000120,[.raw 2 0x35ddfdf 21 0x13b02053c05350532052e0a240419021804160a11]⟩,⟨2,0xc2a9d467a0b67fa65895a0,0x110101021000,[.raw 2 0x35ddf7f 19 0x13c02053b052e0a22021a04190218020e0a0f]⟩,⟨2,0x534e53d4ba87ea4e7e5d8e,0x110101012000,[.raw 2 0x35dddff 8 0x13c02012f020004]⟩,⟨2,0x29c9836a15d48251b3d22c4,0x210101011000,[.raw 2 0x3dddd7f 21 0x13c02053b0f350a2b021a02180215040e28001411]⟩,⟨2,0x59e7e8c2f8889770592056,0x110101010021,[.raw 2 0x35dddfd 23 0x53c053b053605330a2e0a240a22041d06191413012f02]⟩,⟨2,0x9e127f0ae69dc58f02b43a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1cb491ceeb3e691985edc16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3dcbc63d0b378e1910f12,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0xfff7af4f10af734c138cc6,0x1001010102111,[.raw 2 0x1f777d5 8 0x12f020004013c02]⟩,⟨2,0xa3a615035c5d85837bcc9c,0x1001010111021,[.raw 2 0x1f7757d 21 0x53c05350532052e0a240419021804160a11013b02]⟩,⟨2,0x239c58770ab8f4362a8028,0x1001010120111,[.raw 2 0x1f777d5 19 0x53b052e0a22021a04190218020e0a0f013c02]⟩,⟨2,0x1fe788d322b323e0e98a94,0x110100021101,[.raw 2 0x35dff5d 25 0x12e020f3c0f3b05350a2f0a230220101906180214040d2315]⟩,⟨2,0x446312c890004f36fbfda4,0x1201010100111,[.raw 2 0x1f777d5 21 0x53b0f350a2b021a02180215040e28001411013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3197.length) := [(0x1d856bf4523491be149cebc,13,23),(0x3a0eec8876ff5b25dd9d476,13,50),(0xed0e22a5bdb65978447870,13,53),(0x12d908f558e3873a3dfb2,13,55),(0xae60c84023cac431686068,14,14),(0x1f00d5a37cce1176c3e2a34,14,22),(0x225d3604826cc7d16bdd9c,14,23),(0x66d4abf1cec18e9c4c8990,14,24),(0xeb093e61c04adfb638abb8,14,29),(0x8a8c95388f6d618a8a9850,14,31),(0x3524886669125162666e036,14,46),(0x223eb0e1b32cc3f81039888,14,53),(0x2b762185122e3872f5a7890,14,54),(0x77874faaa89827670272e0,15,23),(0x5c0fb34ce8f2d9eb5b2388,15,25),(0x53169369f47a8868d6936a,15,47),(0x197853041474a1f429c7d5e,15,50),(0x15a151047a41102430b02e4,15,55),(0x117f77d12189dd8c478acec,17,34),(0x99488b26a3e59e19256cbc,18,46),(0x1ae62904c18cf4655da1dc2,18,48),(0x144a89c26a6a5d8be3f414,20,43),(0x15a151047a41102430b02e4,20,51),(0x1aef8121e5f0a7422f79d14,21,23),(0x5371e2e3f26b4fc96b874,21,40),(0x2dcbaee9c1be35b75f6e90c,21,53),(0x1e20be1e6dd85e0585c33e4,22,22),(0x16b548570bdd5ed25a8bc4,22,38),(0x633a9eb0569d5394367220,22,55),(0xe01e794972b0d2f0ac6ce8,23,29),(0x45af3905095c1b2b51c74e,23,46),(0x117ef4a8c72b795ca164cca,23,51),(0x9829aa7141e4ec83935dcc,23,59),(0x1386f73dea4ec7c9758c154,24,28),(0xca12180237621138b98a8c,24,32),(0xce2002ac3e13348c70e248,24,33),(0x210bbda4bd122786070986,24,38),(0x2590a3c64224bb57d6edc6,24,40),(0x6ec23f20ec2423909cefc0,24,42),(0x111b1e737d07c3a084bb9ec,25,25),(0x1ae45404b65b5b97cf5b122,25,53),(0x2461c4df2739edb6415d334,26,26),(0x57ca4a22cf1e1c71b77c1ca,26,43),(0x15e449bc92dc79defe09698,26,46),(0x9e2984d5d897a51a3d99e0a,26,53),(0x22a7adfa5480993789e050a,26,55),(0x42cf041a421fd8180bd1c8,27,27),(0x731d65847aaa89e8dddca,27,42),(0x11541e0ad37b43d4be4f5ca,27,44),(0x160dd9db24ce3a446d5327a,27,53),(0x11490705c72755fe3292e42,28,52),(0x191a607084abc3a1e9ec1a,29,42),(0x82f4bfe4d4d4bf5f734f1c,29,52),(0x3b5661cb0b757b37c4f751a,31,46),(0x544d800474be4412cf1ade,31,48),(0x867b497ff73fcf7b2c7a624,32,34),(0xbc7ec9337adfade135fe2c,32,54),(0x2363926befa5c78c33dc824,33,36),(0x1fcd8e8adce70c1280361a0,33,53),(0x91437482e9dc89d23f7d18,34,39),(0xf84656bcbb754890465292,35,40),(0x1b116577ee272c0bd04afac,36,38),(0x5c7aabe4eb3bd982771b82,36,42),(0x9d37d708277345b80ea7d9,38,53),(0x22d733d2e6e155b17eeef9,38,54),(0x2bb6436b22b0d0325ac191,39,46),(0xa798cd71c3ea010bb6091,39,59),(0x631a7805c6720f1cc329db,39,60),(0x297494659f03e08a643462,40,44),(0x2b8fa03b350c45c3536f1b,40,52),(0x80a11fa60fe9b796d47e0,40,59),(0x2849f81016337ddcde2ee8,41,43),(0x3fd458c8040057464166f9,41,50),(0x656e7b688177d1796aa418,41,51),(0xa6e212805e396a5331350a,41,55),(0x1ca4c6468d545ab4f9ae39,41,59),(0x10f815c954d4986855f99c2,42,59),(0x36462e385abc3bccfbd11c,43,48),(0x3872d8875be5f49459822a6,46,55)]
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
theorem conclusion : AffineWireTree.Solves t3197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3197

namespace W113Vega13.C00.N3200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x388ef26f09307fe003896aa,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0x3c6ee7e75cd587e30d5ae4,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013c02]⟩,⟨2,0x4c081ff0fddff06cad31cc0,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013c02]⟩,⟨2,0x26b723dc69ac37982f0b1ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17cc72f179dc8bd12aab79a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc977046b53268bb810892,0x110101211000,[.raw 2 0x35ddd7f 10 0x13d0224022306013c02]⟩,⟨2,0x3333e71931481f1fa4a7f62,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3200.length) := [(0x2cdc7042135d88b7167558,13,23),(0xf409efcf32d5f9dfc03a88,13,31),(0x3f570935565a34505df327a,13,44),(0xe031f961c86303a381cc3a,13,50),(0x17b344c182ff2c570916672,13,53),(0x89c45a777bd0893d011472e,13,54),(0x6543f2944dfb1287062cd94,13,62),(0x52311d8b26808a32e41d58,14,40),(0x1456f37d251a4bc7d138162,14,55),(0x1e44d3a4869eec80c609720,14,60),(0x68fa3de9fb38c5c2175ea2,15,54),(0x774d25c28b4dd63110b0174,15,62),(0x1aeebf4687201a9e94ace,16,54),(0x4735cd696f056c0e403c7ac,18,48),(0xd394a273afc6b5078d9256,18,53),(0xe9d8e5031efd277a568b3c,20,20),(0xa96ae45519676396a9b528,20,24),(0x631d08f47cb311076caa91a,20,53),(0x22f80e454106578a14d6fa0,22,22),(0x18782dcc7f4d9b1cef7525c,22,24),(0xb9c2139e94cdb841de8188,22,46),(0xed1bf34834113b8363adb4,23,29),(0xb60555ab081a28d310bf6e,23,46),(0xc7bd5bea40c3334b38045a2,23,48),(0xf19857eb401527f81668ee4,23,56),(0xe00f4fcbf68e338b328968,23,61),(0x20cbb9f8c3e34d18a22a52,24,39),(0x179fcfa1193b33ed6da1e9a,24,44),(0xcabe8aadd44fcf56729df5c,24,47),(0xa893e996c441ff8b036f71a,24,50),(0x73001fa7b800489709c6594,24,53),(0x1e369b15225b2982acb840e,24,54),(0x29913f2a0a26c67d59720c8,24,61),(0x2ffc60529b5472a30c91fb4,25,29),(0xaa57f50d989ffab2a1c990,25,46),(0x10086fc2740ab92cbeb67962,25,62),(0xd238f7c926bb59bd3a8f804,26,36),(0x135f1b80a84be5bf413ff6fe,26,53),(0x5dbe5f44997299f220c3a,26,54),(0x57bbc81f9a8f20f98153dfc,26,57),(0x1133220d76b33bf8405cabe,27,44),(0x22a2f9d9082f58f0267e628,29,44),(0x3e1759bd7892aee68acc906,29,47),(0x35820cd637ecd1df2b9867a,29,53),(0x6e378de3ba32bdbaf80dcda,29,62),(0x6e857b8efcd2788282c9cde,31,46),(0x1ac9ef8b2a4d39885de7fea,31,53),(0x2ab245123467d1b0025f9c,31,56),(0x2c29db0568c83fd57df1d20,31,61),(0x1e2c0af4d42d97f87c4e18,32,32),(0x2bbb5e1f100c189eb40936c,32,36),(0x48feec7cf1a51063447ff12,32,43),(0x359f0426c0075c483566b8e,32,62),(0xa0c44888582bc8cee4db2b4,33,36),(0x5cdfc7227aa8e4a0a5e1cc,33,53),(0x2a49a395a2c80ed8ccd3600,33,62),(0x3b9b05065ec2ab1f75feea,34,42),(0x1ec3f448436ddf07256de94,35,40),(0x11403a96f3c9db581b95a13a,35,55),(0x23396a735731d85dffcfa3c,36,38),(0x737501215e90bf90d965b2,36,39),(0xe4b6e132fe379faa37b97,38,57),(0xa2d07af2b72dd7b5f67ae,39,48),(0x123c44b13102856fb06ada7,39,59),(0x257832b4e92190a45add1c,39,61),(0x8afa0812b5daf780ae779,40,44),(0xc7a6b03c5e2af1327efff6,40,52),(0x26b1e6621b18c27f775902,40,53),(0x11bc7b0c7d4cd2759d37eb,40,55),(0x32a9046335dd6cef263c8b,40,59),(0x12c2ec7a0805bf3a90c5b1,41,62),(0x5f5deb4315ca00c8aae6d4,42,59),(0x20684e9735ee04cddf2a401,43,43),(0x495e60d009061849b29d2be,44,44),(0x5e5bd69529c45bc5eb44a3b,46,47),(0x16a64515a32f10bf04bb27a,46,53),(0xb4e1116b7a7d694073dc0c8,46,55),(0x4d9cd12b2612729c2ce2e5,48,55),(0x32707d4b7565a11456ea838,50,50),(0x1ebb0e25f2aff5fcfbc7a3f,50,54),(0x35458b5ab18362dd68f53a0,50,57),(0x8085c6695fb34b883aba98,53,55),(0x86ec28c5ea04890a1e9bad,55,56),(0x5704ae7ff7861e4d5b064e5,57,62),(0x354c4b77385ec5bde393192,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3200

namespace W113Vega13.C00.N3201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x249f94e9465b4cf7a0d5610,0x110201000110,[.raw 2 0x35fdfd7 19 0x13b020a3e053505320a2e0a2404180617140f]⟩,⟨2,0xffb8601940034bb83cfa7c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013c02]⟩,⟨2,0x565f9192576c81ae21d6d0,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013c02]⟩,⟨2,0x103f937e13e6fe5d2d32304,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020a3e0536052c0220021902170415140f]⟩,⟨2,0x1375c62b3c45d2a7fc92cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x160894438a97e10fed287e8,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053e0537053605350a2c0217040e040d1e11]⟩,⟨2,0x3a5bc07b8c92d93b928fc8,0x1001210111001,[.raw 2 0x1f7757d 19 0xa3e053505320a2e0a2404180617140f013b02]⟩,⟨2,0x56e5f456748e22c9e34380,0x1001010100112,[.raw 2 0x1f777d7 6 0x13c02013902]⟩,⟨2,0x2165bff28e6fabf7e3ed8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x5f7e2f933191ff2f57b218,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13c02013d0224022306]⟩,⟨2,0x11dcd32b07268bb3f90ac0,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3201.length) := [(0x14b1932ab4b0e1ff4b8d20,13,24),(0xe81f59b077300fb6afe590,13,31),(0x44464ff7470531e9b77bc0,13,36),(0x1c5578d226db73786da0bf0,13,50),(0x5d14e8f418f5ea04ddd14,13,53),(0x1c2209c1aa09cd139de113c,13,54),(0x17fee9ce0c28027c0457500,14,24),(0x15c723c92d2ce5f5433d08,14,36),(0x29fe81f809892dfc18a30a8,14,46),(0x3433a802d1aba94dc0c1c54,14,53),(0xccc0a1e4ae4ab05107ac88,14,55),(0x5f393671fccc26c8633b2c,14,56),(0x129a3ffd094fe4ff9b8d6f4,15,43),(0x3ce68638261aab9a0b14,15,46),(0x14c8690d61913160fd25a64,15,50),(0x6feb677de89193baf66798,16,24),(0x8308282a74a3a1d05b9330,17,53),(0x3ad695346ed023a6a92e80,18,24),(0xc74d466f32308b072f5318,18,46),(0xf065ed26fa783543dcba30,20,32),(0xff63baab4d1acd847d9b18,20,47),(0xedcc29e1e5ed86b4cc23a4,20,51),(0xa62f5b8ad4bc67784148d0,20,58),(0x4e43b1730ee243ba3dd88,21,40),(0x25ca268208bf2395a447460,21,62),(0x1c8d14e3a9b8db3aac7500,22,22),(0x7b5154c3c22d1a8c82caa0,22,24),(0x40d6e221ed6f187c77cd08,22,31),(0x676d1a95882965703c5fd0,23,32),(0x1253e871d2c6382072e784,23,38),(0x2786075e184f9950c8d98,23,40),(0x93b26a80f1aba52e11af9c,23,56),(0x25e67e0f70ff355e64bf20,24,28),(0x5eac74b0f900511f7bd4fc,24,40),(0xd8dbc34a9f64489ceb0644,24,46),(0xb2517674d93a768fcd9f98,25,25),(0x1d748c05dcf5b55be97d64,25,40),(0x2fcbe49725257f744ca4680,25,59),(0xfbed8126be1fbab8d981d0,26,43),(0xe1cb6a91f7eba5b8791558,26,46),(0x1fc0ed3f02796073818ead4,26,53),(0xeba265dd43c8ac71aa2c3c,29,50),(0x2b529ab35589750a48f09c,29,51),(0x2d71f7be3f0ea42c891cc8,29,56),(0x7a8fd0c7b779d230da1ae8,29,58),(0x1bd764215051ff82306960,30,32),(0x3253b83825757d20326334,30,45),(0x23f624130a03d06b24c6d4,30,50),(0x14ccc71ea78949188d97450,30,59),(0x20fa5ae6dba90b9c57c130,30,61),(0x259fda371082f37f3f94400,31,46),(0x614cded82d5d1d47eeddfc,31,51),(0x122d39abfae32fa024c4f8,31,58),(0x1d154707e328dd44bb28658,32,43),(0x1f1737c104f8503df70cd8,32,52),(0x1f692408db569824c8780c,33,43),(0x7db8a419441bb6e8063842,33,53),(0x34f84d4bec610c823832674,33,54),(0xb3c169fa027d30af9f1f80,36,38),(0x14006c61eef102aa05c71e,38,50),(0x2dab63035c72da7f0d15bb,38,53),(0x132dbaeb72ac79a15d9d7a,38,54),(0x244eb5687794584deb6d28,38,57),(0x529d46d6ee1a9557bf2fe0,38,62),(0x3adafbaeaf39e7d41a2d8,39,48),(0x3a4d1ea45cc3310e65aa64,39,59),(0x53ddb11528fd20cb24a5e,39,61),(0x23a2e6d7d82bc6048ab80,40,55),(0x9503156d835ece8a252d0c,40,57),(0x188073ccfcdcfd33fca0ba,41,59),(0x34072135a08db5846cc600,42,46),(0x54a716357c095385032c5da,43,43),(0x7a6254229a587d9e297e50,43,48),(0x240a72f47d5910db08154e,46,46),(0xbb8425b57cde0135be34f6,46,55),(0x13b83fe460a86ff958ee6c8,50,56),(0x11fb640941846ec8ff6607c,50,61),(0x3f8fd99fcbb8b5d8f6218e3,53,58),(0x1fc1d2a5373ea05dd5d7efe,54,58),(0x335007e860bc76109e5aa9a,55,62),(0x1a50ca79047bdb6f8ec443e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3201

namespace W113Vega13.C00.N3202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc9a3a9dd55e4bc6a9a7e1bc,0x110201000110,[.raw 2 0x35fdfd7 19 0x13b02053d0a390535021d0418021702160a0f]⟩,⟨2,0xa8d8033b07a7f24744b5d50,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013c02]⟩,⟨2,0x4614f314779f7af413125b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xffdce8d953b746a86d33020,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x598a1914dd4e4afec245c38,0x210101000110,[.raw 2 0x3dddfd7 27 0x13b020f3d05390f350f320f2e012814230818020e020d0a031e17]⟩,⟨2,0x98ac99ce9458f40e47264,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013c02]⟩,⟨2,0x5b512633cf9afb095a00378,0x1001010100112,[.raw 2 0x1f777d7 6 0x13c02013902]⟩,⟨2,0x4c2ccb8c25ec64085fa6410,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x1735848b8aebbe1b8c964e0,0x1001210100110,[.raw 2 0x1f777d7 21 0x53d053c0a3b0535021d0418021702140f11013902]⟩,⟨2,0x5529079a8add6f02d40e2e4,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013002]⟩,⟨2,0x3ffd7bd00ecb5f60d52974,0x1201010111001,[.raw 2 0x1f7757d 27 0xf3d05390f350f320f2e012814230818020e020d0a031e17013b02]⟩,⟨2,0x20513220ddb639348687be4,0x1001020101110,[.raw 2 0x1f7f757 6 0x12f02013802]⟩,⟨2,0x8c5cbbee8694cf5cc4c90,0x101011200011,[.raw 2 0x3775ff5 12 0x13d0134012c020308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3202.length) := [(0x1f0c19378f67119454403c8,13,13),(0xa0795733875cb4ee611f80,13,14),(0x8ed792f89a09b767f83af90,13,24),(0x54d504086f924cd7c62da78,13,31),(0x10415210515dbea92f1cd028,13,50),(0x1ad0714537e245f49e7723d0,13,54),(0x111e58208f7b46c54263cf8,14,22),(0x53c05790fc2ebf963528868,14,29),(0x2862e974f4c13f9fe0ebbb8,14,46),(0xbd19e2cdac5a33fbf578a60,14,53),(0xd3ecbe216fdfaced3887628,14,61),(0x1b0890ec76c68101cb69da8,15,24),(0x1a535a83240cbe280a1a5ec,15,50),(0x1b5afece1289f7a35ae73a18,15,61),(0x13a27d849b73ff83726c08b0,16,58),(0x922f675af41cf6ad2bcfcec,17,53),(0x1736960bf5a4cd7087e0f78c,17,61),(0x34298dee6c640477ca57a44,18,43),(0xe90ba4c9ab7f9f744937a3c,18,48),(0x51f43d6573afe28215a1974,20,44),(0x5a925fea4dcea5faeefe258,20,47),(0x17673e95651ce5451feb104,20,51),(0xcb064874b0ecd1de1fcdf54,20,58),(0x84c0b28d7b826db1f53dd8,21,40),(0x66a87e75bdd558c238b52f4,21,53),(0x14c9a8c01a065d8f360f39f0,21,61),(0x1e8387edc111c8871406a38,22,22),(0x12251b4ed460250082dd4be,22,38),(0x45a836f15f0a9d6c7b1240,22,39),(0x65d90b43fd40976cf6b6d48,22,59),(0x44d5af30511abff2135d770,22,61),(0x2a073902429557faf4083f0,23,29),(0x89b70786d6b4922043679a8,23,32),(0x925ba03d0c67877e11f7de,23,38),(0x135b52e108e307c88ed7734,23,52),(0x42beaa4e2b9fa5cccd78be0,24,26),(0x1ad5597ef2226683f820ea8,24,28),(0x4a3fe7a28aeab8057a47ba0,24,30),(0x38a0167ba66916a67f74bc,24,38),(0x50dfc78386f3d1da1273a4,24,39),(0x2933d1710f7977333e35a28,24,40),(0x119bf68d4f5b5f1dbda3a0,24,50),(0x55923e00de62967d2b40eec,24,53),(0x291032957f222380e37bac8,25,25),(0x3087789ab862ca3f0042a78,25,29),(0x124e49a5b0480f58da1485cc,26,46),(0x1332b424767ac267c1468638,26,53),(0x184f3d138b505541dda2730,26,61),(0x755d1a9caa9dc7501624234,27,44),(0x72f949b356be28080ce58c,28,52),(0x16c3e946e5123bd9b016eb6,29,38),(0x6ef2f0092e7a375250a4d70,29,51),(0x119cfc82a4a5299eae6ccd8c,31,46),(0x1549a44d83134bb246a387b8,32,34),(0x1fa4b626993f929e8c947ff0,32,43),(0xa4c8fc4ffad29ab6ada8760,32,48),(0x1a9ba249f243e46e57c2240,32,61),(0x406137d28c84a78d7d6c330,33,53),(0x711b4b35937e702892a7748,33,54),(0xeba0b229104c7063406f7b,38,53),(0xb835a54cdac3743e643792,38,54),(0xeb66366155f93637078db5,38,61),(0x315fa6d99e7eb4296d9c26,39,46),(0x1322c98cb47dc3621c3ab24,39,48),(0x2048d876bbfd426cbb6ed6c,39,59),(0xc79f91491c026550641ba,40,40),(0x37a2d25eda9347e642dfae,40,52),(0x13bfb5efe2ec513df959648,40,55),(0x40aa81f03b76ea809bb168c,40,57),(0x118629d15cd2e11a3b9fdf0,40,58),(0x3d331d62b9ed491bd4a3f4,41,50),(0x1237f6133d7b6b0654a899a,41,58),(0x27e624a4955f989db714aa,42,46),(0xd0a90f32488c0ceed99d7e6,46,55),(0x336d21d7f39f81b34442ba2,46,61),(0x2ea74f4efd72adab7fa68940,48,61),(0x1313dc3e1388d8454ed6effe,50,54),(0x9f88688644f5177fa7dfc2a,52,52),(0x4304970020be2b335400251a,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3202

namespace W113Vega13.C00.N3203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8a33673462982e0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x4b1184b908befbc,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0x4ec1d16437f9a9c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3369b55c957517c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x1b0b7d2fc37c6be,0x1001010112001,[.raw 2 0x1f775fd 6 0x13b02012d02]⟩,⟨2,0xabb18478683e7b6,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b020a3b05380a360535052c021d0215060e1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3203.length) := [(0x2bba51ddefd8f72,13,50),(0xa6cf187ef9ed83a,13,54),(0xd16f36b50acc150,14,36),(0x5f6a3d524b62698,14,44),(0x700d19f9a7d7e50,14,46),(0x4ad9b4154d5a36c,14,53),(0x217f3b2244decdc,14,55),(0xb686ee0cbbf5cbe,18,48),(0x2e704fcc2f77ddc,20,24),(0x40fc6da9e245312,20,45),(0x3bdc3f365b3b8c4,20,47),(0x14ba27cc8032bb6,20,49),(0xa0edba0558beb8,21,43),(0x1a5ebd250f9fcc6,21,48),(0x1a9bc63c3df22ce,21,52),(0x2b1e547ab69ea10,22,24),(0x73dad4c13d71940,22,32),(0x6fe81cfdb9b3a98,22,43),(0x8282f853d3df71c,22,48),(0x17f24ec1f8ba708,22,49),(0x31823820c96bfaa,22,51),(0x2c90e3905290852,22,58),(0x13f7ed8fc610d84,23,24),(0x66f2d509f3a98e0,23,46),(0x76e19909ce01e4a,23,52),(0x81158221c04bd2,23,56),(0x4ec856b1854c73a,23,58),(0x43531f231cf754,24,29),(0x1c4c87929fd7268,24,31),(0x70ed91f958b2ee8,24,34),(0x1020f28983a6de54,24,36),(0xb3e86084b61842,24,40),(0x292f2881fa884c,24,42),(0x140d4454710f6128,24,44),(0x15f2b8f48aa49102,24,53),(0x1e890d79fb952c0,25,29),(0x1000ec0b1b4fbdac,25,36),(0x33ac3cfef68667a,25,48),(0x59009b2c436ae6e,25,52),(0x93a6ee0551b5fa2,25,54),(0x44773257d688a42,25,57),(0x9591adfa57e2474,26,53),(0x117c6765dbee1fc,27,27),(0x16d7dfb29e47d64,28,58),(0x23e4d895ec4dab8,29,44),(0xeb57137e9f9367e,29,45),(0x5dfe2529a410b0e,29,51),(0x10968b9e6b650ea,29,52),(0x18449384b87774a,29,53),(0xa7eccac105fc05a,29,58),(0x6bda6035823f72e,31,51),(0x4bdb67b39ef9f444,32,36),(0xc3402759569eacc,32,43),(0x43f2ef97b38e190,32,45),(0x1222251ffd1347fc,32,52),(0x5b17cccf941563c,33,53),(0x39caf7b1ec72bf6,35,48),(0x21a69932dad94676,36,49),(0xcdba4015583ad5,42,46),(0x113faca1cd2e6ab9,43,43),(0x13fd4c8a2c10c0c,43,45),(0x6cbbeffb31c70ca,43,47),(0xd57b38bfcc42214,43,48),(0x141ebb0dec56013e,44,44),(0x77f35c35c8d2a58,45,45),(0x1a7afd43c2e2ea99,45,47),(0x19fbbbd10e879e88,45,51),(0x6896f8ce41f043,46,53),(0x5af284ca8c082fe,46,55),(0x3c03ecad6601b7ed,46,59),(0x1d4a81d8c5b0d182,47,48),(0x10af55e09fb4e700,47,49),(0x4778d26a5bc6220,47,53),(0x31def229de0356,48,52),(0xefa3aa87bd50496,49,53),(0x70df95a45b27c,49,54),(0x1782a4858f560722,50,53),(0x4c1ef0a9b7f1899,50,56),(0xed100c2189f9b1e,51,54),(0x2826db9d5ca1003,53,58),(0x358e246522f4e696,54,58),(0x9b854dbc9f3c783,55,55),(0x5b97e28cfd629b6,55,56),(0x13dbe98b6bf64cb0,56,57),(0x913bfec170899f1,56,59),(0x8037657a8fc4933,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t3203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3203

namespace W113Vega13.C00.N3204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x56eb8b669f2a7f848,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b0203db3a03db36643202f72c082917280427281f281603cc0e01e60d119817]⟩,⟨2,0xef767cd5a97c05a8,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3a05360a300f2c02200219021704151411]⟩,⟨2,0x4033ef2e5699efc0,0x110100211100,[.raw 2 0x35dfd5f 12 0x130012c012b06013a020604]⟩,⟨2,0x226f74ea8ae8d34f0,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902013a020204]⟩,⟨2,0x8f1576be254a0390,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c93c2c0473d0c2a8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x51f8db7a2895c180,0x1001010100112,[.raw 2 0x1f777d7 8 0x13a020204013902]⟩,⟨2,0x12c36ffaa42e8738,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x1b83c223dfdfa5e30,0x110201001110,[.raw 2 0x35fdf57 23 0x12d02143a0a38053705340530052e021d021906181413]⟩,⟨2,0xb76343bb396414c0,0x1211011000011,[.raw 2 0x1d75ff5 33 0x3db3a03db36643202f72c082917280427281f281603cc0e01e60d119817012b02]⟩,⟨2,0x37e9d6b22874df10,0x1001210110001,[.raw 2 0x1f775fd 23 0x143a0a38053705340530052e021d021906181413012d02]⟩,⟨2,0x1bbebacc49bd29960,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3204.length) := [(0xbdeb38b25cebb5e0,13,13),(0x2519fc9af500b7bd0,13,50),(0x8b137232f85a379b0,13,54),(0x70db934b206189830,13,58),(0x146191e15f25a5ec0,14,14),(0x11b0aec8624db692a,14,24),(0x7067c3b482ad0c78,14,49),(0x13de2cb486dc703d8,14,56),(0x58fbdccd15bad5fd8,14,58),(0x152d944f06b717fa,18,24),(0x24e9045f7d59e59a0,18,46),(0x62b8d339af9cc188,20,44),(0x1bc5ca46125f414c0,20,45),(0xc43254db98e0bca2,21,24),(0xe2960c3796b98c48,21,58),(0x32da6207a5d2d8c5e,22,24),(0x778f8ec1a0596030,23,29),(0x178e68fc2a3b7b1b8,23,48),(0x9896c2a117f3da68,23,56),(0x1acda31f122c8e786,24,25),(0x9101aea875e0bfc8,24,30),(0x2e5b6aab76bfa01c,24,39),(0x8b053de61afa5d66,24,40),(0x71b8a022cc1237df,24,41),(0x34a85b82fca1bd4f,24,42),(0x5bfd9a7a2602608ab,24,50),(0x7558c2f8798c73494,24,53),(0x28c30e1052fc290eb,24,54),(0x172845a33994b5a40,25,25),(0xe355c7af29a6340,25,29),(0x90a9a872c9ea5f50,25,43),(0x19e35576bc8555900,25,46),(0x2e2f9ca1e9b80ac88,25,48),(0x6c9ed8e01d08e9518,25,52),(0x3016b69d666898f8,25,56),(0x300eb277177727320,25,57),(0x6e80ef08afa0ff190,25,58),(0x579d3ff1b7cafb6c8,26,46),(0x110a48cedccb3c750,26,58),(0xecf3f93a70993718,27,45),(0x186f6caa75eb104c8,27,49),(0x688c04a69319c110,27,51),(0x1f0a2f4719e12ab80,29,44),(0x70feff8b844f8b50,29,50),(0x1d38dcf111d41f4a0,29,54),(0xf68102b0cad80040,30,48),(0x2b0e94702a4b82100,31,46),(0xa016f2efdbff4b58,31,56),(0x26d3fc2f715d2aa90,32,32),(0x203b80f7ef34a2ba0,32,36),(0x50d929fde59feade0,32,48),(0x3a6bca6806bf9b070,32,52),(0x11ebe29709f9461048,32,58),(0x1706bb5ff1ce21478,33,53),(0x34c2c6ffb046b63a0,33,54),(0x79970c46589fff90,36,38),(0xaf4f1c6cfd2b7520,38,57),(0x82e495794496a4f0,39,45),(0x3225bd3e2f3aa5e8,39,46),(0x9ebdac1ade157adc,40,46),(0x38c7d1ca98e964f4,40,48),(0x2df58fb92ecc109c,40,51),(0x131c1147588e4664,40,57),(0x68c939b24062bd2c,42,51),(0xa9f1b0f2b681f3814,43,43),(0xa2ed6a4c55af5cd54,43,48),(0x5f8132a48d37c76b0,44,44),(0x4084bebb137339dbc,46,50),(0x9e2982f0887b9c38,46,53),(0x2dbbc16334e100d24,46,54),(0xbab15d17d5e482654,48,58),(0xc349d91312e9708,49,50),(0x4a88d386450b8a368,49,55),(0x9651dc12f263a47f4,50,53),(0x3058fc758542a040c,50,54),(0x4869dcb0e03efaca4,50,56),(0x324b506c6c11f9cd8,51,53),(0x1dbe6ecd9932a9400,52,52),(0xb69ffa2995fdd4af4,56,57),(0x66c0e3012b2bd83a8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3204

namespace W113Vega13.C00.N3207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,80616,0x110101011021,[.raw 2 0x35ddd7d 23 0xa3b0536053205300a240220041d021902170f13013902]⟩,⟨2,96305,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013902]⟩,⟨2,0x2b6b9,0x1001010200110,[.raw 2 0x1f77fd7 27 0x139020f3b0a3805371436192e5024462308201a1c0c1904175f17]⟩,⟨2,99065,0x1001010100120,[.raw 2 0x1f777df 23 0x139020a3b0536053205300a240220041d021902170f13]⟩,⟨2,0x1fc69,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020134020c04]⟩,⟨2,0x1f2d0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x408aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,23955,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3207.length) := [(7312,0,0),(14691,0,1),(14657,0,2),(14654,0,3),(14577,0,4),(14868,0,5),(14623,0,6),(14494,0,7),(14586,0,8),(14728,0,9),(14681,0,10),(14613,0,11),(14553,0,12),(7415,1,1),(14589,1,2),(14310,1,3),(14793,1,4),(14933,1,5),(14645,1,6),(14417,1,7),(14850,1,8),(14679,1,9),(14346,1,10),(14566,1,11),(14214,1,12),(7359,2,2),(14971,2,3),(14497,2,4),(14462,2,5),(14622,2,6),(14799,2,7),(14382,2,8),(14637,2,9),(14937,2,10),(14697,2,11),(15038,2,12),(7226,3,3),(14406,3,4),(14784,3,5),(14758,3,6),(14915,3,7),(14671,3,8),(14493,3,9),(14822,3,10),(14712,3,11),(14414,3,12),(0x26d07f,3,24),(7475,4,4),(14872,4,5),(14665,4,6),(14323,4,7),(14935,4,8),(14695,4,9),(14267,4,10),(14601,4,11),(14254,4,12),(6859,5,5),(14554,5,6),(15257,5,7),(14726,5,8),(14560,5,9),(14623,5,10),(14657,5,11),(15316,5,12),(7329,6,6),(14668,6,7),(14619,6,8),(14687,6,9),(14729,6,10),(14693,6,11),(14805,6,12),(7113,7,7),(14269,7,8),(14807,7,9),(14939,7,10),(14669,7,11),(14555,7,12),(7385,8,8),(14759,8,9),(14402,8,10),(14630,8,11),(14542,8,12),(7286,9,9),(14573,9,10),(14657,9,11),(14614,9,12),(7538,10,10),(14750,10,11),(14874,10,12),(7346,11,11),(14710,11,12),(7077,12,12),(0x1bf05,13,23),(1849,13,36),(95349,13,54),(0x23350,14,36),(0x42221,14,54),(774,22,38),(0x32822,22,49),(11148,22,51),(0x2f1fc,22,56),(65733,23,25),(0x232c5,23,32),(46319,23,46),(0x60084,23,48),(92836,23,49),(0x5b70d,23,56),(27276,24,28),(8998,24,29),(0x14190b,24,34),(0x4e69a,24,35),(0x137c3d,24,36),(0xfd5e1,24,44),(0x1d920,24,45),(53453,24,50),(87719,24,52),(0x6a11b,24,54),(10079,25,25),(0x35ad5,25,36),(0x29ef1,25,43),(0x1fd84,25,46),(0x32136,29,50),(0x5ddb2,29,54),(12436,29,55),(0x5caf3,29,56),(51330,31,56),(0x13ca83,32,36),(0x50845,32,43),(0x3724d,32,55),(0xbe951,35,46),(0xeb04b,35,48),(0x19c82b,36,46),(0xf2620,36,49),(0xd20d7,36,51),(0x2cba5c,36,57),(13850,38,45),(19491,40,46),(15031,40,50),(0xfc15a,43,48),(76907,43,57),(0x7f261,44,45),(0xa2cf1,44,46),(0xe35e3,44,51),(61291,45,53),(0x573e7,45,54),(0x2bcb7,45,57),(73841,45,59),(0x21a1e,46,50),(58071,46,52),(94154,46,53),(0x6a1d8,46,54),(0x2d7c9,46,56),(0xaadfd,48,53),(0x8162d,48,54),(0x97373,48,55),(36046,50,50),(0x439aa,50,52),(0xae1ed,50,53),(0xa5ea4,50,54),(0x7da43,50,56),(0xb838b,51,54),(0xa7379,51,59),(0x3c0e6,52,55),(0x5d10d,52,57),(0x1bb5a,52,58),(0x4b828,54,57),(0x4540f,55,57),(83413,56,59),(0x13bb19,57,57),(0x41af3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65965,![3,-2,2,-1,1,1,1,-2,-2,-2,-4,2,3]),(2091,![8,14,-10,10,11,-40,-5,22,3,-3,-1,0,30]),(423,![2,29,-27,-19,35,-1,-5,-21,26,4,-40,-8,-20]),(307,![9,-13,19,-36,-3,-10,9,40,23,-20,-5,2,-21])]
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
theorem conclusion : AffineWireTree.Solves t3207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3207

namespace W113Vega13.C00.N3208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x668cac3219eb563ab2,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320130012c022408013902]⟩,⟨2,0x1c4090dc4be77f707c,0x110011000211,[.raw 2 0x35f5ff5 10 0x13302013b012f012e06]⟩,⟨2,0x22748b4162084207d0,0x110101010201,[.raw 2 0x35dddfd 10 0x13b0133012e06012f02]⟩,⟨2,0x3d791946fa90b6fd30,0x1001010100120,[.raw 2 0x1f777df 12 0x1390201320130012c022408]⟩,⟨2,0x45bfd5cdf815a6bf80,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1390205380536052e14241e230221061c02171911]⟩,⟨2,0x33f0717b77d58b6860,0x1001010100210,[.raw 2 0x1f777f7 8 0x13902012e020604]⟩,⟨2,0x1df9e093a48ae71d0a,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013b012f012e06]⟩,⟨2,0x4ff96107cbae298580,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a3b053805360a2c0a240a230219061602151413]⟩,⟨2,0x4dc21a200decebf184,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b012f012e06012c02]⟩,⟨2,0x71b57e5bce0802e9c6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x646705361b21ec8076,0x110012000111,[.raw 2 0x35f7fd5 8 0x13302013b020304]⟩,⟨2,0x128dfc488fd587706a,0x112101010001,[.raw 2 0x35dddfd 10 0x13b012e012c06012f02]⟩,⟨2,0x15c1eebea794a243e,0x101001021011,[.raw 2 0x377df75 10 0x1320201390138013006]⟩,⟨2,0x1bd5924220ae828aea,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013b012e012c06]⟩,⟨2,0x8f9c652dfcda7ae30,0x1000100111120,[.raw 2 0x1fdf55f 12 0x13901320130022408012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3208.length) := [(0x324d558e2462c993d38,3,24),(0x1d00e95dfac5fd4da0,13,22),(0x120030a83b5b4dd3d4,13,25),(0x1a1e6904d74cf7ba81c,13,36),(0x86bf6d994c1b10f644,13,46),(0x3201eacc9c96e12bc0,13,50),(0x568b98681b8d51515e,13,54),(0x7b392bac535c2156ba,14,53),(0xfbe13b18d1405cfc7c,14,54),(0x8ae59bab9f1041f368,15,46),(0x16cd03c96057e12d56,20,44),(0x422811c89f14556850,22,24),(0x4888db7b21b6cb2154,22,35),(0x2406a120216e072990,22,48),(0x19c54c2502748e25f4e,23,48),(0x720e4eddf0332a9a10,23,56),(0x14da0870a6ec8bcbc38,24,34),(0x3af6f3a037d15bddb4c,24,36),(0x101df55ca8b88157744,24,44),(0xb91a3d49fcb6d56354,24,46),(0xc8ed97e311f6564908,24,50),(0xd81badfea8686de01e,24,53),(0x1c124cc8dc1051a08c6,24,54),(0x20de42a0111058b508,25,25),(0x8d9e04612af95cf5ac,25,46),(0x119cced4c35b5970642,25,50),(0x64339df20317799464,25,53),(0x1338c1f31cfc629b15a,25,56),(0x6a57fba02b3ffc942,29,40),(0x11efccf865ca77b7138,29,54),(0x63e4aa39671a3e7da,31,45),(0x1699401a3b2a77a80de,31,48),(0x8f9cc1a95d048c1150,31,56),(0xd0f0aa00680a3411e,31,57),(0x1c44c4616682dc9f5b4,32,34),(0x3716c9e9161e481ea0,32,43),(0x1de03314606cfe790c,32,44),(0x17ca13e60b5668cc2e,32,55),(0x27061db79e0d5222d80,33,36),(0xbadd40c3436f01348,35,40),(0x66022ee8d37a7926ff6,35,55),(0x2c80e6e2f568a45c2a,36,38),(0x2b5e6a09f3466238826,36,45),(0x2df962afbf1019b7c24,36,51),(0x13c68947262bf99a7e,40,48),(0x8197a2a4588d8e0f8,40,50),(0x11dcada5725b74b756,40,59),(0x1f59b8b1e99b3cce753,43,43),(0x3ce7db3e656f2be27a,43,45),(0x9368d601f22e696a55,43,46),(0xea7256bf7300d86e5e,43,55),(0x1fa61170c2a9f2bdbe,43,58),(0x1b54fea02e3b517b0ba,43,59),(0x1cc809be3b7a9a77879,44,44),(0x284147b288f7bbedfae,44,56),(0xa51902ad2deb1d3eb3,45,45),(0x3344c1eeec76fb99a25,46,50),(0x14250fc2f2f68c76558,46,53),(0x128ae2a656bb40d0e76,46,54),(0x160db826781019f7690,46,55),(0x2a8f85e8d08620773d1,46,56),(0x1771418ec866c06f4fd,48,53),(0x179443c9828dae427d5,48,54),(0x75eb09fda779781fd4,49,55),(0x154664c36ada7131f67,50,50),(0x1baaeeba85d7f1c0b1b,50,53),(0x3ad48dcdfbddec4c9fb,50,54),(0x1d9c9e377d4b6a809e0,50,56),(0x270364133dcde18078,51,51),(0x1910c623689c74c927,51,53),(0x33815904b77423a0f8a,51,55),(0x3f1cece68164ed10042,51,57),(0xb36bc5852abbc23738,54,54),(0xb73eef7a4520a04e46,54,55),(0x690c40ddc61729babe,56,56),(0x1c62f2e1ced8b30011e,57,57),(0x20588b9cf15466a0bac,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3208

namespace W113Vega13.C00.N3209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x261b63928a0be01f7031a,0x1001010100120,[.raw 2 0x1f777df 27 0x13902193a0f381436143246241e231021021f0c1d021c08164617]⟩,⟨2,0xd0e6ae3080918f5db3fc,0x1001010100210,[.raw 2 0x1f777f7 8 0x13902012e020604]⟩,⟨2,0xc0709051f700d3755f9ac,0x1001020100110,[.raw 2 0x1f7f7d7 23 0x139021e3a1e3805370536052e04210a1f041c02192d13]⟩,⟨2,0x41eb500167acc781cbb8e,0x1001010121000,[.raw 2 0x1f7777f 29 0x13a02323914380a331e313c2e012a0a241e210c200e1d181902187319]⟩,⟨2,0x1881611b2d9edfcaf0460,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a02193919380533012a0a240a210a1f021b3c11]⟩,⟨2,0x29a8fbd03141a5de05b0,0x110101020111,[.raw 2 0x35ddfd5 29 0x323914380a331e313c2e012a0a241e210c200e1d181902187319013a02]⟩,⟨2,0x2b106277026f92bfe30e8,0x110101011021,[.raw 2 0x35ddd7d 27 0x193a0f381436143246241e231021021f0c1d021c08164617013902]⟩,⟨2,0xb292e77f57c700f2d36c6,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053a0538053705360535052c021d02190216040e1415]⟩,⟨2,0x3312b83fe5795b904760c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d02013a020004]⟩,⟨2,0x3b14cbb5955c4b6e6f050,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013a02]⟩,⟨2,0x383d0dee50c1c06e4ff26,0x1001010112001,[.raw 2 0x1f775fd 8 0x13a020004012d02]⟩,⟨2,0xf8b7d5afcea453a85a0a,0x110021000111,[.raw 2 0x35fdfd5 27 0x13302233a05360a35052e052c2824061d021c0c18061704143c17]⟩,⟨2,0x75aed0c06714299abd20,0x210011000111,[.raw 2 0x3df5fd5 25 0x133020f3a0f390f3605350a34142e0a22021d021806121e15]⟩,⟨2,0x35fd1459a336cd71bcde,0x110121000111,[.raw 2 0x35ddfd5 21 0x193919380533012a0a240a210a1f021b3c11013a02]⟩,⟨2,0xa8408637be900869f8ae,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1390200040a3a0536052c14240a230620021d021c1411]⟩,⟨2,0x607a1edef7f1308da0292,0x2001010111000,[.raw 2 0x3f7757f 8 0x13a020131020004]⟩,⟨2,0x55cff4554fdc12cb029b2,0x110101211000,[.raw 2 0x35ddd7f 23 0xa3a0536052c14240a230620021d021c14110139020004]⟩,⟨2,0x1ad7133aff7b659036384,0x110100021101,[.raw 2 0x35dff5d 27 0x12e02193a0f3905380a310f2d0420021e041d10190218020d2817]⟩,⟨2,0x1456e7012e719504da944,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3a053905370a330530052b1e240221021906181915012c02]⟩,⟨2,0x150062d7ac64a5de5f890,0x110120000111,[.raw 2 0x35dffd5 14 0x139012e012c022408013a020604]⟩,⟨2,0x1ccacf68007d2dbcb2580,0x111021000011,[.raw 2 0x357dff5 25 0x12c020f3a053905370a330530052b1e240221021906181915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3209.length) := [(0x126e6dbcdf41ff04ead74a,13,50),(0x7aa426fdc2d30881ad9ea,13,54),(0x12a73cdf82cbf65ac548e,13,55),(0x394c902fb08aead8fa9e4,14,14),(0x139194955fb477438f26,14,40),(0xb98386f7d59b8af066c58,14,54),(0x3ae8b0317b5d591317c60,15,22),(0x1f54ea76395d88fb72bce,15,50),(0x63f96fb309b42d3d0bae2,15,55),(0x6901ee365df73d57ddad0,16,46),(0x235ea5d12d934cf7b0696,16,55),(0x29e27188c7bd287f22dca,17,43),(0x36b013c3a8d0b2de6aec8,18,32),(0x90967af6ac3ccca7f3782,18,46),(0x29e27188c7bd287f22dca,18,48),(0x41e9d842c71fa98577590,19,25),(0x698bd3646b8220c370d2,21,40),(0x37bdaf763d6b57c24ca4,21,42),(0x51bd04ca786db7ec7c2a,22,55),(0x410f0c3c596f49e1ab4fa,23,48),(0x7136166ae0de39d85ec,24,32),(0xa6deadf431c1150aa1060,24,35),(0xcea8af960631fede341c,24,40),(0xd73519163fa510865fce,24,41),(0x6063f6b292ccd2dd1e0c8,24,53),(0x1568e731392e6f32537d80,26,36),(0x8416a0b9816a0aeece638,26,43),(0x18c51d8f96c4a8539b2850,26,46),(0x2880bd483ffe051760fb4,26,48),(0x1a3f4de7b875ab3f5fbfc,26,53),(0xc7ef15ffa64e6bb7670e,26,55),(0x6f2339c7a56ea7cece9c,27,42),(0x88ac3343beb0d2938a260,27,54),(0x1927de3ece627daaf58f0,28,32),(0x1d212bef8f727680c5a6,28,48),(0x2b07b7abac871c6db3986,28,49),(0xc1d2cdb00bd53309d2b38,28,56),(0x45b8ca782470d84f5b4c,29,29),(0x6c5264eae505fed5099a,29,38),(0xcb3fcceeed0bbdff291c,29,41),(0x429df2fda09383639a7a4,29,52),(0x2371e64dfaea33966bb48,29,56),(0x16559a35df7e25a7f8370,30,46),(0x48340dcbf2359e6aeafe8,30,55),(0x45a3beea8084d80484872,31,46),(0xdbdd6d0ffa0e176c0b80c,31,51),(0x1018fc4cf0ae81ec5e1ee,31,54),(0x90dbed18421dbe6150af4,32,32),(0xa47cc9c23e2ba1e5e87a,32,42),(0x71027b4e57c9548cc3e08,32,43),(0x29bbcfba739b02ea7098e,33,43),(0x972365826f73f5238900,33,53),(0x33b62eaf6750cef1a2fa36,33,54),(0x35dddff52cd66f83ab3fe,34,38),(0x5d4b55603aa59ea618046,36,38),(0x2fd5385fb6b4fd056b08e,36,39),(0x865c33a6569525feac1d,38,44),(0x285977ad5e9508692bdde,38,54),(0xeca5833e70734404617d,39,45),(0x16d14902af05ed03d0cfe,39,56),(0x2527e3ec12a7141d37a5c,39,57),(0x36a62fa0ccb4656ef412b,39,58),(0x17632e9cf4f64747533cb,40,44),(0x1044b620bcbb992e34952,40,46),(0x2364af41be5242da6d2d,40,55),(0x252c2e7a79f2579b42843,40,58),(0x18b795708aaf600dae88f,41,50),(0x3240c5ce6d947df9aa9fd,41,55),(0x94b151920b1d0882f096,41,58),(0x15525c4e5dd2ea7f652f,42,51),(0x2e858681f041d500ae1f,42,56)]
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
theorem conclusion : AffineWireTree.Solves t3209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3209

namespace W113Vega13.C00.N3211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xc0535da4565b9c,0x1002100111100,[.raw 2 0x1fdf55f 21 0xa38053705340530052e021d021906181411012c02]⟩,⟨2,0x1b7402be72b6708,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd125afcd50f33c,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0xe7c6d1e106ebda,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0xd441a587cfaff6,0x110011000211,[.raw 2 0x35f5ff5 21 0x133020a38053705340530052e021d021906181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3211.length) := [(0x59d43711278320,0,32),(0x2a7251197fbbfe0,1,24),(0x4f6f37d5b5f60a0,1,47),(0x208787c5e378b1c,4,22),(0x9bfa2848b3cda4,4,24),(0x7c8a13b48df1048,4,44),(0x1348ec9dae068bc,4,53),(0x6ab909b9a6af10,13,36),(0x8d4a1212b9340c,13,50),(0x9995f51a121576,13,53),(0x343cf8340a4d59c,13,54),(0x1fa9d11ae2b6a40,15,36),(0x11eeac396cbc316,15,46),(0x16a33556773c28c,15,56),(0x27f9516aae707f2,16,56),(0x19ff56d828188b6,20,24),(0x14a5dcd78ed604,20,29),(0xdaff319069f39c,20,44),(0x6680e4fe02e4c,21,32),(0xac4800a159a448,21,35),(0x4a6d1d26d1d724,22,43),(0x209466cfa61928,22,48),(0x12f6c69b236b9ac,22,51),(0x192156ab0fb0e32,23,43),(0x2b8f571ddc657b4,23,48),(0x798b4a9791aaa8,24,25),(0x2ad8dc9f7fe2b6,24,29),(0x38bd933e1bb8970,24,36),(0x2d9a79fb0fa3c90,24,48),(0x14c7f670e008cbd,24,50),(0x52dc29021208fe0,24,53),(0x61468b3d7224ee,24,54),(0x429ebce6571389,24,57),(0xc09a2181c5d820,25,25),(0x1396611d6e5f1b0,25,36),(0xc876e249289356,25,44),(0x187be71e9d7cf4c,25,46),(0x8af7100ae11594,25,50),(0x1a541aeda6aa6dc,25,53),(0x4e174ece3365c74,25,57),(0x1c1c39d8476b2bc,26,36),(0xc49fab6c80b5b6,26,53),(0x3bfc9242629920,27,36),(0x6c706dd4e7738,28,35),(0x1929b0beef4160,29,29),(0x34a3a7c9733670c,29,36),(0x11b559a96506a7a,29,44),(0xc2446fdca8a068,29,47),(0x1c75755ed78001a,29,53),(0x44834561006f2c,29,54),(0x11f89581fcd910c,29,56),(0x203dcc3096d2c1c,30,36),(0xc2fca6f67471b2,31,48),(0x264e37ecfc98964,32,34),(0x1e3b2d045c13088,32,35),(0x986e7c5c95e39f4,32,36),(0xc00063d25d14c,32,40),(0x252425a6aaf3182,32,52),(0x33a01d49bb6fa4a,32,56),(0x1328bdaf6f6672,32,57),(0x50da3c44e2d429c,33,36),(0xb06471bf481548,34,43),(0x31665cbb8d00c2a,34,48),(0x6775794ce498134,35,46),(0x320af192e58b5aa,36,51),(0x44d50ae9151220,38,57),(0xedc461dbc328b,40,46),(0x1f7c2feeefc6ac,40,51),(0x18aaa49621e65a,42,51),(0x2a8888ddf9699d4,43,46),(0x1a33f2f3b157cd9,43,56),(0x2f07e4760605a72,44,48),(0x7ff9d7c9ade2e0,46,50),(0x15becdb81cd37ea,46,53),(0x326245ed135539a,46,54),(0x56ed1e417ea21df,46,57),(0xc6e4201faca77a,49,49),(0x2c5f55166f8aa78,49,56),(0x689dc7d9ed5af6,50,50),(0x9f39f8aa9dbd0,51,51),(0xe69a8601674e55,51,53),(0x8efeebd828f63e,51,54),(0x334d04af53c1caa,51,55),(0x93ac9945656b01,54,56),(0xf92a762e6c468e,55,55),(0x1db08daf2d1ecb1,55,57),(0x37820ff10c7aa46,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3211

namespace W113Vega13.C00.N3212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,64397,0x1002100111100,[.raw 2 0x1fdf55f 21 0xa38053705340530052e021d021906181411012c02]⟩,⟨2,0x1cf3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x36bbd,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,29208,0x112011000011,[.raw 2 0x35f5ff5 21 0x12c020a38053705340530052e021d021906181411]⟩,⟨2,0x22f5b,0x110011000211,[.raw 2 0x35f5ff5 21 0x133020a38053705340530052e021d021906181411]⟩,⟨2,0x1f77d,0x1001010100120,[.raw 2 0x1f777df 12 0x1390201320130012c022408]⟩,⟨2,10398,0x1001010100210,[.raw 2 0x1f777f7 8 0x13902012e020604]⟩,⟨2,0x1df4c,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1390205360a2e052c142414230220041c021902171413]⟩,⟨2,96331,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320130012c022408013902]⟩,⟨2,56639,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013902]⟩,⟨2,5461,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3212.length) := [(16397,0,0),(32851,0,1),(32870,0,2),(32367,0,3),(31992,0,4),(32148,0,5),(33043,0,6),(32389,0,7),(32726,0,8),(32687,0,9),(33120,0,10),(33333,0,11),(32340,0,12),(16775,1,1),(31570,1,2),(32957,1,3),(33600,1,4),(32309,1,5),(32949,1,6),(32840,1,7),(32925,1,8),(33010,1,9),(32906,1,10),(32573,1,11),(31689,1,12),(15651,2,2),(32075,2,3),(33859,2,4),(32409,2,5),(33751,2,6),(31420,2,7),(33471,2,8),(33597,2,9),(31057,2,10),(33149,2,11),(33155,2,12),(0x4c3c6b,2,36),(16604,3,3),(33402,3,4),(32807,3,5),(32385,3,6),(32980,3,7),(33088,3,8),(33078,3,9),(32611,3,10),(32249,3,11),(32343,3,12),(0x60c04,3,13),(0x1dfcbb,3,24),(0xc4606,3,29),(15870,4,4),(33196,4,5),(31474,4,6),(33792,4,7),(32361,4,8),(32307,4,9),(33791,4,10),(32005,4,11),(32447,4,12),(0xd67fc,4,36),(23711,4,40),(16230,5,5),(32410,5,6),(32368,5,7),(33271,5,8),(33300,5,9),(31495,5,10),(32615,5,11),(33609,5,12),(16346,6,6),(32950,6,7),(32019,6,8),(31962,6,9),(33549,6,10),(33184,6,11),(32807,6,12),(16166,7,7),(33593,7,8),(33542,7,9),(32161,7,10),(32657,7,11),(32041,7,12),(0x5792a,7,29),(0xf3571,7,46),(16023,8,8),(32043,8,9),(33370,8,10),(32168,8,11),(32964,8,12),(16013,9,9),(33339,9,10),(32133,9,11),(32929,9,12),(16136,10,10),(33397,10,11),(32122,10,12),(0x2d3c5,10,24),(16593,11,11),(32408,11,12),(16415,12,12),(13533,13,25),(27015,13,46),(0x45abe,13,50),(0x1f4f4,14,54),(0x1c312,22,51),(2328,23,32),(0x2a459,23,35),(0x2238b,23,48),(0x270f6,23,54),(0x13254d,24,34),(0x47e5f,24,35),(0x1c97e3,24,36),(19412,24,40),(0x25f6e,24,44),(0x639f4,24,54),(0x3c9b9,24,56),(0xe1634,25,36),(1910,25,40),(74598,25,50),(0x34133,25,53),(0x68ebb,25,54),(22855,28,32),(0x1bbc1,28,43),(0x2d931,29,36),(8837,29,40),(71374,29,43),(0x2a7eb,29,54),(0x2cb8a,31,54),(0x1875db,32,36),(8299,32,40),(61612,32,46),(0x1f563,32,52),(46574,32,56),(0x141947,35,43),(0x2e872,35,46),(42085,35,51),(0x47241,35,52),(0x20ebc0,35,55),(0xb6f53,35,56),(0x53914,36,43),(0x32759f,36,46),(41087,36,49),(0x29484,36,50),(0x3128ae,36,51),(0x462d8,36,52),(0x9b1b1,36,57),(36975,40,46),(40592,40,48),(20917,40,50),(36185,40,51),(13939,43,46),(0x19f836,43,56),(0x8de7a,44,51),(0x25630,46,46),(0xc8e5a,46,50),(0x5dfd1,46,51),(0x17593a,46,54),(0xaa990,48,53),(0x79be6,48,55),(0x108a64,48,56),(0xc514f,51,55),(0x1ad39a,51,56),(0xdc2df,54,54),(33285,54,55),(0xb4f9f,54,56),(0x6d170,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(399,![11,-40,26,-30,-28,6,20,-28,-9,-9,-16,20,28]),(693,![9,9,-3,8,9,-29,-11,16,-9,-9,-10,11,40]),(895,![1,-12,-40,-6,34,-17,21,-26,25,25,-33,10,-3]),(982,![38,-16,-9,-2,40,28,14,9,-27,-27,0,-18,-2]),(435,![35,20,-17,-16,-16,-39,34,-2,-13,-13,40,40,-33])]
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
theorem conclusion : AffineWireTree.Solves t3212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3212

namespace W113Vega13.C00.N3215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x258c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bb89,0x110101020111,[.raw 2 0x35ddfd5 31 0xf3719332831372e0a2b012a0a24142106200c1d161908180415641b013902]⟩,⟨2,0x26dd3,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013902]⟩,⟨2,0x240f4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c33012a012946240a210a1f0e1b0a187811]⟩,⟨2,19743,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020139020004]⟩,⟨2,0x4527a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,19701,0x1001120111000,[.raw 2 0x1f5f57f 27 0x233905360a35052e052c2824061d021c0c18061704143c17013302]⟩,⟨2,78404,0x110021000111,[.raw 2 0x35fdfd5 27 0x13302233905360a35052e052c2824061d021c0c18061704143c17]⟩,⟨2,24670,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3215.length) := [(20044,0,0),(40892,0,1),(39162,0,2),(39264,0,3),(39091,0,4),(38795,0,5),(40350,0,6),(39336,0,7),(38877,0,8),(38700,0,9),(39641,0,10),(40214,0,11),(39174,0,12),(0x4b9ea,0,29),(0x596601,0,35),(0x50c94,0,46),(20031,1,1),(39006,1,2),(39314,1,3),(40133,1,4),(40196,1,5),(40015,1,6),(39475,1,7),(39256,1,8),(38759,1,9),(39584,1,10),(38885,1,11),(38329,1,12),(19639,2,2),(39900,2,3),(39645,2,4),(39033,2,5),(39674,2,6),(39991,2,7),(39996,2,8),(40467,2,9),(40095,2,10),(39229,2,11),(39406,2,12),(0x6254d5,2,34),(0x2e2561,2,54),(19862,3,3),(39714,3,4),(39968,3,5),(38567,3,6),(39072,3,7),(39399,3,8),(38908,3,9),(39032,3,10),(39661,3,11),(40945,3,12),(19701,4,4),(40415,4,5),(39926,4,6),(39279,4,7),(39696,4,8),(38768,4,9),(39277,4,10),(39077,4,11),(39070,4,12),(20190,5,5),(39609,5,6),(38526,5,7),(39508,5,8),(39030,5,9),(39798,5,10),(38440,5,11),(39655,5,12),(19747,6,6),(38863,6,7),(38774,6,8),(39801,6,9),(39558,6,10),(40005,6,11),(39178,6,12),(43432,6,28),(0x467d4,6,29),(0x2702ef,6,34),(0x1f366e,6,54),(19569,7,7),(39006,7,8),(40063,7,9),(39470,7,10),(40843,7,11),(40880,7,12),(19692,8,8),(40009,8,9),(39464,8,10),(39883,8,11),(40657,8,12),(20783,9,9),(39677,9,10),(40411,9,11),(38847,9,12),(19637,10,10),(39958,10,11),(39177,10,12),(0x3b848,10,52),(19906,11,11),(38982,11,12),(20184,12,12),(49270,14,29),(19950,18,29),(47467,18,32),(50659,21,22),(53900,22,32),(0xa71c4,22,35),(0x26351,22,36),(0x1d7b0,22,45),(0x45eb0,22,46),(0x6d4c0,22,49),(0x407cd,22,51),(31228,23,44),(77091,23,46),(92257,24,28),(0xcc186,24,34),(0x350e4,24,35),(0x1d270,25,28),(0xfc894,25,54),(0xc49ba,28,36),(0x1d4d5,28,46),(0x2925c,28,48),(0x1cdf1,28,55),(5997,28,56),(18036,28,57),(0x1dc14,29,35),(0x1f2c5,29,44),(78685,29,50),(0x400d7,31,46),(74966,32,34),(0x39e25,32,52),(0x1d992,32,54),(0x8ad39,34,45),(0x239b24,34,48),(0xdf6dd,34,50),(0x5d803,34,55),(0x28df0,34,57),(0x493ebc,35,36),(0xdf0fb,35,43),(0x1c397,35,46),(0x231cd8,35,50),(0x10eb6c,36,45),(0x5d7bc,36,52),(10789,40,46),(0x19840,42,45),(0x81b49,43,48),(0x1a02b,43,55),(0xa8ad7,44,46),(0x5fd61,44,50),(0x13abec,45,45),(0x72b19,46,50),(34294,46,53),(0x2a3b58,46,54),(0x56af4,46,55),(0x323ca,46,57),(0x2585e,48,48),(0x9d89f,48,52),(89317,48,54),(0x9a858,50,54),(0xcd918,51,54),(0x2877e,52,55),(0x27a0f,54,55),(0xa453f,54,56),(0xa1b31,54,57),(0x201b9,55,57),(0x67b74,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1061,![13,29,-15,3,18,26,7,-21,-11,-40,-3,-23,-10]),(615,![8,-17,-18,25,-6,3,22,40,27,-2,7,-29,-32]),(20263,![0,0,4,-1,-3,3,0,1,1,-3,-4,2,-2]),(355,![2,3,-40,12,35,-34,-1,-13,-10,25,36,-19,19]),(70,![39,3,-15,13,-18,-35,-4,25,-10,-40,-8,23,29]),(2727,![27,20,-2,-29,-5,-16,24,-1,-17,17,9,18,-40]),(898,![40,-30,4,-14,23,17,-25,5,-5,10,-7,-7,-1])]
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
theorem conclusion : AffineWireTree.Solves t3215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3215

namespace W113Vega13.C00.N3216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,30169,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020137020c020006]⟩,⟨2,0x1b4f4,0x110101010021,[.raw 2 0x35dddfd 25 0x53905380537053605330a2e14240a23061d04191915012f02]⟩,⟨2,0x412da,0x110101000121,[.raw 2 0x35ddfdd 23 0x139020f38143705360535052f061a021702160a031e13]⟩,⟨2,0x34055,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24683,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,99317,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d5bb,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f02053905380537053605330a2e14240a23061d04191915]⟩,⟨2,9232,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3216.length) := [(8354,0,0),(17582,0,1),(16887,0,2),(17444,0,3),(17550,0,4),(17126,0,5),(17105,0,6),(16544,0,7),(16547,0,8),(16188,0,9),(16306,0,10),(17900,0,11),(17873,0,12),(0xb9442,0,51),(0x2f559f,0,56),(8343,1,1),(17263,1,2),(17052,1,3),(17598,1,4),(17515,1,5),(16727,1,6),(17308,1,7),(17088,1,8),(16552,1,9),(16712,1,10),(16862,1,11),(17809,1,12),(8668,2,2),(17095,2,3),(16977,2,4),(17957,2,5),(17415,2,6),(16039,2,7),(17221,2,8),(16989,2,9),(17203,2,10),(17113,2,11),(16470,2,12),(71261,2,40),(0x1085e4,2,54),(8533,3,3),(17384,3,4),(17557,3,5),(16932,3,6),(17298,3,7),(17101,3,8),(16722,3,9),(17330,3,10),(16314,3,11),(17667,3,12),(0x2ea68c,3,35),(8783,4,4),(15975,4,5),(16704,4,6),(17738,4,7),(16237,4,8),(16670,4,9),(16168,4,10),(18060,4,11),(17989,4,12),(8763,5,5),(17539,5,6),(16662,5,7),(17033,5,8),(17815,5,9),(17386,5,10),(17346,5,11),(15733,5,12),(8702,6,6),(17221,6,7),(17725,6,8),(17771,6,9),(17614,6,10),(16658,6,11),(16236,6,12),(0x1a6d4,6,40),(0xdfe79,6,53),(0x1976b6,6,54),(8539,7,7),(17135,7,8),(16830,7,9),(17468,7,10),(17140,7,11),(17811,7,12),(8992,8,8),(18509,8,9),(18300,8,10),(16718,8,11),(15456,8,12),(8949,9,9),(18272,9,10),(16334,9,11),(16079,9,12),(0x478b9,9,36),(9358,10,10),(16100,10,11),(16039,10,12),(8590,11,11),(18133,11,12),(9727,12,12),(0x491ac,14,36),(0x50264,14,54),(49411,14,55),(0x517eb,18,55),(0x29fed,18,56),(5724,21,40),(10010,22,24),(0x6cff2,22,35),(0x38b56,22,43),(0x5f32a,22,51),(0x2005f,23,35),(32033,23,56),(0xc472e,24,34),(0x19200c,24,35),(14591,24,53),(0x81c0e,24,54),(6546,25,40),(0x238a9,25,53),(95168,25,55),(0x1b1a2,29,51),(39736,29,54),(5311,29,56),(0x55ba1,32,34),(0x16f654,32,36),(0x2c0d5,32,54),(0x31531,34,45),(0x3ff59,35,36),(0x4ae8b,35,47),(0x54845,35,50),(0x6fb6a,35,55),(0x10afc4,36,46),(0x7c0a5,36,48),(0x30054,36,52),(0x2732a,36,56),(10731,39,46),(36906,40,46),(7630,40,48),(293,40,49),(24521,40,50),(924,40,56),(66820,43,46),(0x4ee57,43,48),(0x2cf47,44,46),(0x4072f,44,50),(0x23815,44,51),(0x376ba,45,54),(0x11402d,46,51),(0xd874f,46,52),(99429,46,53),(0x62e88,46,54),(0x67ff0,48,53),(0x26544,50,51),(0x1e023,50,53),(0x186d4,50,55),(0x6a98c,51,53),(0x9b4df,51,54),(0x14feda,51,55),(0x1e8f3,52,55),(0x478ab,52,56),(36758,54,55),(0x718ce,54,56),(0xed6f4,55,56),(0x20c87,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85,![24,17,-14,11,30,-26,-17,10,-39,-30,-33,22,40]),(95928,![2,0,-4,-1,3,-1,2,1,0,0,0,-1,-3]),(2463,![17,9,-21,21,22,11,-8,-19,-40,-12,-1,-4,24]),(1146,![10,9,-33,-40,28,-17,7,-7,11,0,6,-3,-7]),(8981,![2,1,0,1,-1,-4,-1,3,-2,2,0,1,0]),(975,![20,12,-2,11,-7,-40,-8,30,-16,18,4,10,-1]),(133,![35,-34,11,-18,7,18,-20,33,8,3,6,-40,27]),(427,![10,-6,-9,-40,23,-16,-11,-7,-8,-12,-36,34,31]),(2041,![3,-2,-22,-1,5,-40,-6,36,7,17,21,-7,12]),(0x2e348,![1,0,1,2,-1,1,-2,1,-2,-1,0,-1,4]),(669,![10,-3,9,21,-7,12,-18,8,-23,-11,2,-13,40])]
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
theorem conclusion : AffineWireTree.Solves t3216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3216

namespace W113Vega13.C00.N3218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x35aab,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42efd,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x312fe,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020137020c020006]⟩,⟨2,89590,0x1001010100121,[.raw 2 0x1f777dd 27 0x138020c040f391437193605330f2e052d0a2404210220041d2315]⟩,⟨2,28048,0x110100002111,[.raw 2 0x35dffd5 10 0x1380136012e06013902]⟩,⟨2,68213,0x110101011020,[.raw 2 0x35ddd7f 27 0xf391437193605330f2e052d0a2404210220041d23150138020c04]⟩,⟨2,0x1cfa0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3218.length) := [(551,0,0),(892,0,1),(1205,0,2),(1236,0,3),(637,0,4),(650,0,5),(893,0,6),(1158,0,7),(1246,0,8),(1224,0,9),(844,0,10),(809,0,11),(813,0,12),(526,1,1),(949,1,2),(978,1,3),(957,1,4),(746,1,5),(1039,1,6),(980,1,7),(1108,1,8),(976,1,9),(982,1,10),(835,1,11),(619,1,12),(487,2,2),(785,2,3),(493,2,4),(890,2,5),(1275,2,6),(623,2,7),(660,2,8),(1036,2,9),(567,2,10),(1801,2,11),(936,2,12),(0x3c7a0f,2,54),(0x111ce7,2,56),(455,3,3),(760,3,4),(821,3,5),(1034,3,6),(882,3,7),(779,3,8),(1039,3,9),(988,3,10),(1246,3,11),(1079,3,12),(783,4,4),(943,4,5),(1039,4,6),(1048,4,7),(1229,4,8),(811,4,9),(1287,4,10),(469,4,11),(477,4,12),(0x28180,4,36),(570,5,5),(1322,5,6),(801,5,7),(1078,5,8),(1070,5,9),(614,5,10),(1222,5,11),(566,5,12),(145,6,6),(798,6,7),(479,6,8),(423,6,9),(1043,6,10),(660,6,11),(1743,6,12),(0xe4571,6,55),(547,7,7),(738,7,8),(988,7,9),(1276,7,10),(916,7,11),(1285,7,12),(132,8,8),(539,8,9),(1263,8,10),(1027,8,11),(1703,8,12),(379,9,9),(1205,9,10),(863,9,11),(1809,9,12),(585,10,10),(481,10,11),(517,10,12),(406,11,11),(1249,11,12),(28,12,12),(72370,17,36),(7575,22,24),(0x22a35,23,53),(0x121b1b,24,35),(26403,24,40),(1807,24,42),(0x2a905,24,46),(0x556c4,24,48),(0x2c4b3,24,51),(0x2e0c8,24,53),(0xe0638,24,54),(0xb8c90,24,56),(0x2cd66,28,36),(509,28,55),(3710,29,31),(29836,29,32),(0x25ada,29,36),(43133,29,43),(71959,29,55),(74916,29,57),(2756,31,40),(0x95f8c,31,46),(0xf1c2b,32,36),(0x2d2ee,32,54),(0x66eef,32,56),(34919,33,40),(0x3e646,33,54),(10686,35,36),(0x17579b,35,48),(4274,36,38),(0x19df33,36,48),(0xad5dd,36,52),(0x1fbbb0,36,55),(1843,38,46),(42808,39,46),(56722,40,45),(15938,40,46),(2960,40,48),(7642,40,51),(12095,40,57),(0x20082,43,46),(0x25dab1,43,48),(33801,43,54),(0x12b7c2,43,56),(0x6b7a7,44,46),(0xf194b,44,55),(0x10518d,45,46),(0x20d41b,45,54),(0xa978a,45,55),(0x187934,45,56),(0x100b91,46,50),(0xb409b,46,52),(0xbcc40,46,54),(0x1b879,46,55),(0x1c9d7,46,57),(0x6bc4e,47,56),(0x36dd8,48,48),(0xa664a,48,56),(0xfeb94,48,57),(0x13431d,49,54),(0xf4d29,49,56),(0x37f4c,50,53),(0x51be7,50,54),(0xd54c0,50,55),(0x102d8f,51,54),(0x16c427,51,56),(0xe702f,52,57),(0x9ac5f,53,57),(0x1b6bd,54,55),(0x119f28,54,57),(54039,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51795,![1,1,-1,0,1,0,-4,1,-4,-4,-2,3,4]),(419,![10,2,-5,17,-5,40,4,-39,-9,-9,-10,-6,-6]),(151,![10,-7,37,19,-40,1,-7,7,9,11,-17,4,18]),(21202,![2,0,1,0,-1,1,0,1,-1,-2,4,-3,1]),(49714,![3,1,-1,-1,2,2,-2,-4,-1,-2,-1,0,4]),(828,![28,10,-25,11,5,-29,-17,30,3,16,40,-31,20]),(1663,![11,7,2,0,6,11,-28,-7,-26,-22,15,-7,40]),(1488,![4,1,-4,1,7,-40,-6,37,-3,12,15,-6,9]),(952,![0,8,-40,-21,32,-6,12,-13,-19,-7,12,16,-14])]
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
theorem conclusion : AffineWireTree.Solves t3218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3218

namespace W113Vega13.C00.N3219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x6d725,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bd41,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5ef7a,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d0205390a3705350a2e061902170216140c1411]⟩,⟨2,17282,0x110101011020,[.raw 2 0x35ddd7f 14 0x1370136012e0206080138020c04]⟩,⟨2,31453,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3219.length) := [(7276,0,0),(14279,0,1),(14734,0,2),(14580,0,3),(14177,0,4),(14354,0,5),(13988,0,6),(14870,0,7),(14182,0,8),(14112,0,9),(14382,0,10),(14408,0,11),(14668,0,12),(6586,1,1),(14956,1,2),(13754,1,3),(14507,1,4),(14690,1,5),(13868,1,6),(15537,1,7),(15494,1,8),(14155,1,9),(13264,1,10),(14276,1,11),(14119,1,12),(7138,2,2),(14727,2,3),(14215,2,4),(13563,2,5),(14628,2,6),(14052,2,7),(13790,2,8),(14956,2,9),(14340,2,10),(14869,2,11),(14974,2,12),(7116,3,3),(14352,3,4),(14136,3,5),(14135,3,6),(15012,3,7),(14871,3,8),(14480,3,9),(13653,3,10),(14620,3,11),(14562,3,12),(80686,3,43),(0x3a00c,3,45),(0x24b954,3,46),(0x420e5,3,57),(7232,4,4),(14672,4,5),(14504,4,6),(14104,4,7),(14341,4,8),(14244,4,9),(14744,4,10),(14157,4,11),(14078,4,12),(6887,5,5),(15415,5,6),(13188,5,7),(14639,5,8),(15366,5,9),(14223,5,10),(14810,5,11),(14218,5,12),(6931,6,6),(14971,6,7),(14731,6,8),(13503,6,9),(14621,6,10),(13707,6,11),(13803,6,12),(0x52e11,6,40),(0x290d60,6,54),(0x1fef9a,6,55),(0x4c1357,6,57),(6676,7,7),(13339,7,8),(15198,7,9),(14660,7,10),(15117,7,11),(15248,7,12),(6669,8,8),(14205,8,9),(15759,8,10),(14070,8,11),(14281,8,12),(6631,9,9),(14878,9,10),(13687,9,11),(14144,9,12),(0x155aa6,9,46),(0xe720b,9,51),(6541,10,10),(14678,10,11),(14108,10,12),(7032,11,11),(14491,11,12),(7391,12,12),(47015,13,55),(18673,14,44),(0x33c51,14,54),(0x1fc36,18,48),(0x3ea89,22,24),(0x2b521,22,46),(0x2a77c,22,49),(95975,22,51),(14805,22,57),(0x3d785,23,32),(0x1ca04,24,32),(19235,24,39),(47649,24,40),(0xca023,24,45),(0x8484d,24,54),(0x69193,24,56),(0x81dfe,24,57),(0x21577,25,52),(68724,25,55),(0x1b7f0,29,55),(0xcb7ae,32,36),(0x26bb4,32,43),(0x5664b,32,54),(0x3a9df,32,55),(0x8d396,32,56),(40456,32,57),(0x101e66,35,36),(0x854e2,35,43),(0x3c262,35,46),(0x389e61,35,48),(0x102645,35,50),(0xc2f72,35,55),(0x118773,36,48),(0x9831a,36,52),(32133,38,50),(0x20250,40,45),(0x23e7d,40,46),(3804,40,48),(21111,40,49),(12453,40,50),(20805,40,51),(46010,40,55),(0xb6a07,43,43),(0x120310,43,48),(0xbaf5e,43,56),(49600,44,45),(0xaf023,44,46),(0x3c1e1,44,50),(0x202c4d,45,45),(0x97599,45,54),(0xe2f85,45,56),(0x1b0ed1,45,57),(0x9a6b8,46,47),(0xfee0a,46,54),(0x3f02c,46,55),(0x428db,46,56),(0x1640e8,46,57),(0x5c5fb,48,48),(0x82fc0,48,52),(0x10a3fb,48,54),(0x896ad,48,56),(0x83f11,48,57),(0x109465,50,54),(0xaffcf,50,55),(0x8e96c,50,57),(0xfdf23,51,54),(0x4588d,51,55),(0x98750,51,56),(0xc3c7f,51,57),(0x486db,54,55),(0xa24d8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bb6b,![1,0,3,2,-4,3,1,-3,0,1,-2,0,-1]),(31241,![3,1,-1,-2,2,2,-1,-3,-2,-4,-3,2,2]),(401,![26,4,29,21,-21,-31,-23,33,-24,1,-14,20,40]),(511,![7,-19,-7,-16,8,-26,19,-6,31,32,-40,22,3]),(38,![6,35,-21,14,-2,-23,24,-40,-27,22,19,13,12])]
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
theorem conclusion : AffineWireTree.Solves t3219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3219

namespace W113Vega13.C00.N3223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x80dcc,0x110101000210,[.raw 2 0x35ddff7 10 0x139020136020c020306]⟩,⟨2,75031,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020134020c020306]⟩,⟨2,0x2c8ee,0x1210010000111,[.raw 2 0x1df7fd5 10 0x137020c040134020304]⟩,⟨2,0x3466f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3223.length) := [(11551,0,0),(23705,0,1),(23910,0,2),(23620,0,3),(23282,0,4),(24210,0,5),(23592,0,6),(23220,0,7),(23869,0,8),(23346,0,9),(22859,0,10),(24312,0,11),(23706,0,12),(11862,1,1),(23559,1,2),(23695,1,3),(23621,1,4),(24003,1,5),(23815,1,6),(23341,1,7),(23660,1,8),(23841,1,9),(23484,1,10),(23701,1,11),(23785,1,12),(11713,2,2),(23722,2,3),(23976,2,4),(23503,2,5),(23839,2,6),(23878,2,7),(23653,2,8),(23986,2,9),(23901,2,10),(23335,2,11),(23748,2,12),(11792,3,3),(23617,3,4),(23586,3,5),(23825,3,6),(23716,3,7),(23804,3,8),(0x9bed2e,3,9),(23799,3,10),(23759,3,11),(23578,3,12),(0x1687bf,3,14),(0x249d1,3,29),(0x92bc6a,3,35),(19212,3,44),(0x60ee0,3,46),(0x17c5f5,3,50),(0xfe246,3,55),(11742,4,4),(23571,4,5),(23507,4,6),(24077,4,7),(23832,4,8),(23351,4,9),(23632,4,10),(23926,4,11),(23347,4,12),(11683,5,5),(24190,5,6),(23171,5,7),(23615,5,8),(23623,5,9),(24215,5,10),(23756,5,11),(24351,5,12),(11676,6,6),(23290,6,7),(23523,6,8),(23577,6,9),(23108,6,10),(23939,6,11),(23974,6,12),(40986,6,29),(12299,7,7),(23872,7,8),(23620,7,9),(23509,7,10),(23506,7,11),(23236,7,12),(11783,8,8),(23715,8,9),(23847,8,10),(23558,8,11),(23758,8,12),(11607,9,9),(23421,9,10),(24149,9,11),(23836,9,12),(11130,10,10),(24236,10,11),(23799,10,12),(11630,11,11),(23694,11,12),(11559,12,12),(0x34fcd,12,44),(0x4d725c,12,48),(0x337b2c,12,55),(77073,14,29),(91702,14,36),(0x336d2,14,48),(0xd1b5d,14,53),(0x55693,18,48),(0x56def,20,56),(0x1ab87,21,53),(0x66c1d,21,57),(0x36169,22,24),(0x28195,22,25),(44441,22,29),(0xcace2,22,36),(25396,22,40),(0x2161d,22,50),(50308,22,52),(16510,22,54),(0xb3911,22,55),(0x60071,23,48),(0x6e848,23,53),(0x20950,23,57),(12850,24,40),(0x352de,24,48),(0x144d1c,24,55),(10326,25,29),(0x2e140,25,53),(0x83d7b,25,55),(0x23ddf,25,57),(0x1a54c4,29,35),(10719,29,40),(64839,29,44),(57803,29,50),(0x4ce88,29,54),(0xff01c,29,56),(943,34,40),(0x73886,34,46),(0x264d83,35,36),(0x24977e,35,45),(0x2f4789,35,48),(67479,35,50),(0x20e3f8,35,53),(0x43295,35,55),(0x39577,36,40),(0xc18d8,36,46),(0x19f509,36,50),(0x1d7065,36,56),(30099,40,46),(56699,40,54),(14440,40,55),(33947,40,57),(0x13fb09,43,48),(7538,44,45),(0x83f5d,44,46),(0xa9469,44,50),(0xcf2f6,45,56),(0x237e70,47,48),(0x623f1,48,50),(0xc5995,48,53),(0x107a95,48,54),(0xe4e5e,48,55),(0x136d4d,50,53),(0xfcb0b,50,55),(0x1222d4,53,54),(0x47e48,53,56),(0x5b353,54,55),(0x525ca,54,57),(0x14b4e3,55,55),(58743,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f074,![0,2,-2,0,2,-1,2,2,-2,-4,1,-1,3]),(11043,![1,1,-1,0,-1,2,1,-4,0,0,-1,1,3]),(9,![11,13,-7,-2,-13,17,15,-40,-4,-1,-6,13,25]),(1487,![8,9,-4,0,1,-20,4,-11,-5,-11,-1,10,40]),(52388,![0,2,-1,0,1,4,2,-2,-4,-3,1,0,-1]),(2373,![28,0,-13,0,12,-16,15,8,-4,16,40,-23,-3]),(3990,![12,-20,-27,20,40,23,-17,-10,-6,35,-37,-23,21]),(1621,![14,11,21,16,-5,6,-40,21,-29,-8,8,-9,5])]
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
theorem conclusion : AffineWireTree.Solves t3223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3223

namespace W113Vega13.C00.N3226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b2d3a6ad0b8be99b15a77a,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020134020c020306]⟩,⟨2,0x7f33d532ff15c57dcea866,0x1210010000111,[.raw 2 0x1df7fd5 10 0x137020c040134020304]⟩,⟨2,0x234af23d466da83f8e0cc98,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x16fc9fe307743f30662d798,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a022204]⟩,⟨2,0x2e0760bb5b7acf7b360c988,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x225bc70fba9fc329b877dd6,0x1001010101120,[.raw 2 0x1f7775f 15 0x12f021e3b01293c240a210c1d550b]⟩,⟨2,0xec6c651a171fb844d24acc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe812036c034c042e3bc946,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802013a022204]⟩,⟨2,0x1bf916830fd962768f0768e,0x1001010121001,[.raw 2 0x1f7777d 19 0x139020f3b05360a31052d021e021d06180f0f]⟩,⟨2,0x1d6cbbec67e9bfa5be6d568,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3b01293c240a210c1d550b012f02]⟩,⟨2,0x8e9e03ec078b9ecee94220,0x210101001110,[.raw 2 0x3dddf57 12 0x12d02013901370134020c08]⟩,⟨2,0x594d40f9b30e06ab541718,0x110001020011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3226.length) := [(0x26c46e64d8f3305688e4824,0,24),(0x5af084c5ecff8b04c82780,13,49),(0x5d15adf67595e0637c0a96e,13,55),(0x573e9cc21f73c1fa934560,13,59),(0x7d5677b900a48c78e07c94,14,29),(0x34d797b489c79fad22376c,14,40),(0x18afb3ac381da97586500e6,14,49),(0x1037616254c2b3bd29729e,14,50),(0x274202e3bc24c2d8df931a6,14,53),(0xd75fee405452d11d870bbc,15,55),(0x2c117263f41e26ea4626c6e,16,45),(0x5e374ff69889513e5bed646,16,48),(0x1654171a62ee48efa3b9622,16,55),(0x44fcbf25eff7ad6aae55efe,17,45),(0x57304bdb92a876f2ba266a2,17,48),(0x69cf828441e166f6a608e,17,49),(0x494ada64fbdb7f147caac66,17,53),(0x15e25aa28abc8e1bf35a346,18,45),(0x892d6ae819336638a9ec542,18,48),(0x1934c42f8611aa0e5aad926,18,49),(0x2a3f39c1db248d56528bc0a,18,50),(0x587223a2a1f161acecff8d8,18,53),(0xbd2eafc70d426b53961a6a,18,56),(0x221ff99758ba04f06106c70,20,21),(0x54b030b0a9038e7d481d9a2,20,51),(0x11d01ca1e2dc297767c4efc,20,54),(0x2122184c7d84a72af74ec46,20,55),(0x56763c8f982992dc893be40,21,36),(0x30c9c7e5d2c860cd4b3f482,21,52),(0x2b6dd220ecfb783990c8b98,21,53),(0x55f4b411257fd1def6f6a6,22,38),(0xd8c90e84e965109b26c2f0,22,45),(0x12a0d750082c1fc4d540c72,22,47),(0x344d34cc7fc8615254d58e,22,48),(0x4b15c09b0c825ad119abbcc,22,53),(0x3e305d2ea444c155bc2a1a0,22,56),(0x2734ea8efcd73bcd7bbd212,22,57),(0x14d4659be1794c6430cb4f0,23,29),(0x4de5c8b4f0841f366d44d6,23,40),(0x197ce4d7f0fc56dec04332,24,40),(0x43144365fdd8ea1e9269614,24,55),(0x3a21f2819382ed64a359fe8,25,36),(0x53ab3aff83e968069283728,25,59),(0x4ebe02ef339a5f972e1800,26,55),(0x2b8fcb8473a556a0e63bc3e,26,59),(0x2779afd04f17b012e250a00,27,36),(0x8e29b215d29d3dce71d62,27,40),(0x22885bde345e145310113d4,29,29),(0x218eb09220f05960868f2a,29,40),(0x7534564384ec76c1dd25dda,29,49),(0x2038518b2fabd12a117edb6,29,54),(0x75684c07a493b28fcd352cc,29,56),(0x2430f8fa90133bc145e8dcc,31,36),(0xa2928c53f95a00d066c11e2,31,55),(0x458e7e63be940b5e55561d6,32,45),(0x1e091ae39c772f84957b124,32,48),(0x27fb52576ec733520e2cc68,33,59),(0x47273ea7532511b404b69e,35,39),(0x416d53ecf92800ac18d1cd8,35,43),(0x1b6e212ae68df0be0ce1370,36,38),(0x98fca260b934474a778054,39,45),(0x31d9517bfd7c2e0569fdef,39,48),(0x672ee812a3989cc9829c99,40,45),(0xf0c7cc6a96bd3e34dbcc50,40,46),(0x351a49b7058a7acc799736,40,54),(0xc4090bb1acb0ccf65d5e02,40,58),(0x2728a429ce0884d0729ea,41,59),(0x2f05e04c99a0c7d43b1e0a,42,48),(0x533e73d6ea1f673190aab9,42,56),(0x4d633415a83024772dc8091,43,43),(0x795b6e90aa5d6ce102803ff,43,48),(0x152a374bc795bf2a230682f,46,50),(0x39c33b82772bfa444b93aa7,46,53),(0x5d04f03b5c3e8edc26d29ba,49,49),(0xaefede61a4b6115a3c31a56,49,50),(0xdb3256525f461e184c1909e,49,58),(0x733ab520ac77b4f5720f649,50,53),(0xb07ebd2e752d3cae30e61cb,52,52),(0xa2315eadb2753beab2e59b2,53,54),(0x740d1941d368192f45cf2e7,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3226

namespace W113Vega13.C00.N3228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2005f2a3b0ab5825a2f0c0c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802013a022204]⟩,⟨2,0x5f5f334d8574532f85eeeee,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013c02]⟩,⟨2,0x932e0f02ea4f5b5a9ff0f3e,0x210010000111,[.raw 2 0x3df7fd5 21 0x13702013c013b0135013401320130020c02060211]⟩,⟨2,0x986bac83688e8785bcd472,0x1001010120110,[.raw 2 0x1f777d7 14 0x13a013701340130012f0a013c02]⟩,⟨2,0x287791cfdea59d8fea1744c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7504c2b76531441c44ada96,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x885f9418cafc2763f17d0e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013a020a04]⟩,⟨2,0x2da1f75c11812888610b53c,0x110101021001,[.raw 2 0x35ddf7d 14 0x13c02013a013701340130012f0a]⟩,⟨2,0x2698abef4db0e8027900638,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x1c4cdbeb811263a4e8b054,0x110101020110,[.raw 2 0x35ddfd7 14 0x13a013701340130012d0a013902]⟩,⟨2,0x4227f73d8c25df60ff414ca,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a022204]⟩,⟨2,0x1a9fff551f2b5bed3848f14,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f02043c0337013501310230022d012b0424021d02190815]⟩,⟨2,0x2b711473a59897dea5f9b68,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,0x1a288569a09770269381892,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x2e7bdebbafd9b23c799f53e,0x110101010021,[.raw 2 0x35dddfd 25 0x43c0337013501310230022d012b0424021d02190815012f02]⟩,⟨2,0x2cbb37359c1b4b1cc2f5c04,0x1001010121001,[.raw 2 0x1f7777d 14 0x13902013a013701340130012d0a]⟩,⟨2,0x1d30ffe3c15a47045ed2748,0x110201010011,[.raw 2 0x35fddf5 25 0x43c0337013501310230022d012b0424021d02190815013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3228.length) := [(0x1be1ff2ca1882eff64c1fd0,13,46),(0x5e22c6a791fce9778a6a978,13,49),(0x380568f3c3ebcac58a34bfc,13,50),(0x9eb6be48b31cb3bd238000,13,58),(0x40bc8c48c4d7745d7da8850,14,29),(0x990f929850243859aae086,14,40),(0x48bb2fd1adefe94f63180e4,14,49),(0xc2f11d6516181bde9fcc228,14,53),(0x3dc5f2e3faf9d189dafd124,14,58),(0x18116d1e52343982c042420,14,60),(0x887acca90ae2bfd485e83c,15,55),(0x5fe6a05bf7ea809e3eb9f0,16,54),(0x615d64194614d9466cada02,16,56),(0x5b2fbe9356e3f3694fd5dc2,17,48),(0x16ee278a69fb05464b519afc,17,53),(0x23a24c604f6a3555f5615984,18,48),(0x491193b712b6feb460a4ba,18,49),(0x9b1767b5a16ca06906e59fa,18,50),(0x10b35c6031873cff9236814,18,58),(0x2d626e45bdf57bd696d1a62,19,56),(0x301b1d658495ac4d925f7c,20,21),(0x1f45b3754dadc74d0cf3a12,20,44),(0x570e47c654d3009311bd110,20,55),(0x2cd8cdc153d2727c4dc05e8,21,36),(0x98c73f31e9aa4727dda610,21,39),(0x887acca90ae2bfd485e83c,21,53),(0x5a5dda3bfea7e053245aa10,22,24),(0x10c3a7b2d96b46242d16e16,22,38),(0x760775b84903f47f1c217b8,22,48),(0xb27967c6c4a630606036c98,22,53),(0x6689506d528e1ed9bd810f8,22,55),(0xb3170f091bda79e018541a,24,50),(0x426ecbb8bdc0e96cf68b956,24,53),(0x37024e73e8048db9133f592,24,55),(0x2c2a8c93b7020172698ee6,25,42),(0x1ecaf37bed0e95c7f48308a,26,48),(0xc6ea06e7de99ef031001c64,26,53),(0xf4f19866ea9ecd74494f89e,26,55),(0x301b1d658495ac4d925f7c,29,29),(0x1b08df283897397dcf04f4,29,38),(0x7f5f81bc4956d42f4ce1bc,29,39),(0x33fa8bcb3a927a33717608,29,40),(0x2f5024cd1b3ce2c140dd222,29,58),(0x113c4a4d426d3b304422544,30,36),(0x6a857b86353971d15d9ae24,30,48),(0x2b32fc5a455352542d3531a,30,54),(0x275791b91308bf1e82cce6c,31,36),(0x14fa905761dfc435df6990bc,31,55),(0x72be3ec2c81039123cb0418,32,36),(0x6685757bb28739bf37f659e,32,43),(0xa802e943380cb288c292f3a,32,48),(0x131a4707ad795cf1783d395c,33,49),(0x529a1d69f3c79ce508f80d4,36,38),(0x1035d0196e82b3db4f89acc,36,42),(0xf55d5cd276cd7fa13642ae,38,45),(0x1d5e17154c00cf18e70f5,38,55),(0x1de863446206a8a68aaf3f3,38,59),(0x117477fbea6286c66749c8c,38,60),(0x1d35202215b48e5c05f9eea,39,45),(0x112493489445cc02afd228,39,49),(0x6814136edbccfbe9d5a2d7,39,59),(0xc7415ae5b5a01902bcb3d4,40,54),(0x1a2efe6ff4f0861d63cb98c,40,55),(0xdd51a4d875c707ec75d77,40,58),(0xc446b23eefe8dc8a6bbc7d,40,59),(0x305ab787a90b61609726953,40,60),(0x85d3cfa0df7210bcc56bcc,41,54),(0x17d22da8db66973a40e4c7d,41,58),(0x7b2c9aa4267fef645ab735,41,60),(0x88308f641e225c87096aa2,42,48),(0x79dcd132dc81a5e3ef2805,42,52),(0x12bb2f0f9db7c117a5f69c,42,56),(0x12a52909543ff986756db,42,60),(0x449081bb2647f1a83c179b1,46,50),(0x1f608103916085e515ac29c7,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3228

namespace W113Vega13.C00.N3229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xccad53af76f0c7a05a97ca,0x1001010100120,[.raw 2 0x1f777df 10 0x13c0201320224020a06]⟩,⟨2,0x91dd15e800236d63567654,0x1001010100210,[.raw 2 0x1f777f7 8 0x13c02012e020604]⟩,⟨2,0x10311b67910506a7e4275fa,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x7cb0ea5589e4ac88da1388,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013c02]⟩,⟨2,0xdb2849c49718858b52cbaa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x558510e72b47f88b3123a0,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d02053c0a390537053505300a24041d021a04191413]⟩,⟨2,0x4b56a3f96bde111fd4c4c0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x137020c040134020304]⟩,⟨2,0x159514102b165331aaf4d64,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020134020c020306]⟩,⟨2,0x446695ebb7d08efa6dc76e,0x110101011021,[.raw 2 0x35ddd7d 10 0x1320224020a06013c02]⟩,⟨2,0x1609ba8b46a6c17f03c2c4,0x1001010121001,[.raw 2 0x1f7777d 27 0x13902043c08380337013501310230022d012b0424021d02190817]⟩,⟨2,0x8751132c784179a6a49218,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x66893354d5f7bbcaae45d6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5882b05d67bf0cb230c1a8,0x210101001110,[.raw 2 0x3dddf57 12 0x12d02013901370134020c08]⟩,⟨2,0x6e25ee32a46aeb43d8e7f6,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c01390138022408012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3229.length) := [(0x1182174c3224c7154c0279e,13,49),(0x129735f22614d2205fda030,13,50),(0x108bffa2487aacf28912226,13,55),(0x9dcaacc64347fa61e11384,13,58),(0x135cfd583d18a44048d21c,14,29),(0x13ca479898ff65be49b82e0,14,36),(0x16e3b02844be800d6089da,14,40),(0xf5563cf37f72247e91c4de,14,48),(0x20194f437ef01e857431a8,14,49),(0x177ca43c897b625a5c35af6,14,53),(0x20e34196b88a21b3c8e8a3c,16,56),(0x2590a92a4da7aafe7f6778,17,48),(0x30527758adbcd3d04e7616a,17,53),(0x1f4b7ecfb2af6949f2e68,18,40),(0x41c3bf5e93d8123f88b4cda,18,48),(0x252cb178d905c0d1ec5d00,18,49),(0x4713e840d590a5b1316726,19,48),(0xfe5063f24d15456dbb84,20,22),(0xe8e967d5dcece0c2cf5c10,20,44),(0x120073a2df2cd666e37caa6,20,55),(0x133a8f88154d6e7fb438a8,21,29),(0x106de9e8a95a31ee4ec9230,21,36),(0x201c40a553c81882b3ed59e,21,44),(0xe066172601e3c44b6c62a8,22,24),(0x7591c576704a0b2533d028,22,29),(0x32a2ebe7ffd079a8a2800c,22,38),(0x33c98b1867ce69b3fa06754,22,53),(0x420385954a06902a777ed0,23,29),(0x101b3ce578271a4e0e9dc0,23,40),(0x9bad93578dd9dfbf1bb4e,24,53),(0x10cfe4fd507e3fda716e24,24,55),(0xf2395cbe4c91f26061d8c,24,57),(0x4f26715448be969bfbd6f4,25,36),(0x166d7dfddc69bcfa64ceaf2,25,49),(0x3b5728b5bf9a4bab368a2bc,26,48),(0x20b0490f210432617939282,26,55),(0x547453129807cf1423902,29,40),(0x2a0ba631c55e29ac6d9f82a,29,45),(0x24f11f307bdec962a7765b4,29,56),(0x1f3e1394be8b8e25d9498d6,29,57),(0x10e5b5021345d15012c4e70,29,58),(0x3ac1e51e40fad271a13e0,30,48),(0xb0137b699fd1765296b94,31,36),(0xebe358f4659dedee18f0cc,31,45),(0x3242beeb93c35cac3b2cd70,31,55),(0x1438ef2c4fd0b9965a54c,32,42),(0x27edb8674cd4ada3d2dfc4e,32,48),(0xa14dab5b3d9ed941773ed0,32,52),(0x55e545ff66389f02a845088,33,36),(0x2a420823bb8406273d4fa,33,45),(0xea63873a4a0eca56627698,33,48),(0xe2d70e26e8671f7b205be6,33,49),(0x131d1c50a7f233ab983724,35,42),(0x101a20276f9c72d421c7eda,36,38),(0x1e7e4f644903b8ca475247e,36,51),(0x6656dfded2f3abdc11de54,38,45),(0x10cecfef84f4721879cff0,39,45),(0x319f48997e1d7c7a96885a,39,48),(0x14e455e47f14fce8cfa79,40,40),(0x5f10d0c705889746acb435,40,46),(0x23e2af88d269d3ce09e5b7,40,50),(0x32a59711f3a55f26d71280,40,54),(0xafa0dd02596896a22532,40,56),(0x531de2bc1b5863d45c9dea,40,58),(0x87882fdf0d272e7103d7f,42,48),(0x187ebaef1a5ed56436bf5d4,46,50),(0x1a63b5f58c04e817efc9c8a,46,53),(0x5163ad96e777389972637b2,46,57),(0x259ca1742af4c5a7a2eb341,49,49),(0x5586cecaa47040f684e3760,49,50),(0x5d0f81a99ae42ae3a255b87,50,50),(0x2c86191d8b8513e3f1770a,50,53),(0x5dd18be2020658827602ceb,52,52),(0xde257d784368f200ae819b,52,59),(0x2dbfe9a8f76076c6e5cd929,53,54),(0xb064047b881aaf4ea04305,53,57),(0x1a63b5f58c04e817efc9c8a,55,58),(0x782e01128523f29e26621a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3229

namespace W113Vega13.C00.N3230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2f94f3d23885476934,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x1bd3582f791489ed84,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd52f9a3dd32ae65d4,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,0xd5b3d7599bfddd80c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2287f75aea336724a0,0x210010000111,[.raw 2 0x3df7fd5 12 0x1370201390134012d020c08]⟩,⟨2,0x3f0fe187201041acc,0x1210010000111,[.raw 2 0x1df7fd5 12 0x137020c0401390134012d06]⟩,⟨2,0x43f3db7da05b21d90,0x210101001110,[.raw 2 0x3dddf57 12 0x12d02013901370134020c08]⟩,⟨2,0x928e8f3ad96c45214,0x110100201100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3230.length) := [(0x1b4168fa29c9495414,13,45),(0x26f34cd9a94e474ba8,13,48),(0x1b38b8b94f6671928,13,49),(0x3fb6846eded64d1694,13,55),(0x11cc9d95f366701500,14,20),(0x2cc8b8b45173202e8,14,24),(0x6742ab91a623bf8dc,14,29),(0x716d7859e1c73587e8,14,57),(0x7d9795fbad776699c,17,53),(0xa8e5824822918324,17,58),(0x2c6fcd35907e33f4c,18,18),(0x3b7c2d92906534d010,18,48),(0x5004176e54b5e8ccc,18,57),(0x4523a510247fec9d04,18,58),(0x11829f885b14474584,19,48),(0x2636ed3f7ada362480,19,58),(0x2dafb2d9cd1accde8,20,21),(0xb95da4ad2257f1134,20,44),(0x21d8b67927b9568280,20,54),(0x28f3d9cf4d48dcda38,20,55),(0x44274783c5b21016d0,20,56),(0x15014f0c157ff1ecac,21,29),(0x4e1f7ccea1c5a5b408,21,36),(0x65a04917ee3e8cafd0,21,45),(0x33dcc2289071e241fc,21,53),(0xd109e39a93294d9e8,21,58),(0x1457e85c3c388d5c78,22,24),(0x2577950c15c6041cac,22,48),(0xbc0d15c692e5a26e8,22,56),(0x1a1b195c531242b174,23,29),(0xd8323a5c266836210,23,36),(0x121590188e9257648,23,40),(0x4be8960aab62593ac,24,24),(0x1313c2802ff784b70,24,40),(0x11499ef2f58c1c9a4,24,42),(0x179793e49e12f78b68,24,55),(0x1ac25d85cbd9105f8,24,57),(0x3199616cb281256bc0,24,58),(0x23ebe3afd76de04164,25,25),(0x2f23488c785851fb74,25,45),(0x1d2821d704054c5274,25,48),(0x19db88b415178f558,25,50),(0x640713dcd599ca934,25,53),(0x305f9f235c7698524,25,58),(0x422522db02cae9ddb0,26,48),(0x33a041abef72a05b40,26,58),(0x393e6c96080967594,27,29),(0x6fde194136f1ddd6c,28,29),(0x49e3395a804d8bd88,29,31),(0xc0064541b80c6a9e8,29,32),(0x18908e1b482083bb42,29,44),(0x2521a8db3dc099d216,29,50),(0x14f41d3e340d893f64,29,51),(0x1922a8c4bb3eceb3bc,29,54),(0x60a30d9e5ce080a7b8,29,56),(0x30d5704424d154a5a0,30,55),(0x2db8abe2d287012164,31,55),(0x655bab63bc148e1598,32,36),(0x85ed84d86cdc37ae78,32,45),(0x3fea0173e108d72390,32,48),(0x523f69c8b584ae0634,35,48),(0x5ea3f553b426ebd2c,36,38),(0x57ffb4a214b7a565c,36,54),(0x386d08949e446584,38,55),(0x549822c3b38463802,39,45),(0x1f93b2afebdc72afa,40,46),(0x17bf3ddf13ff83d0e,40,57),(0x298d5f2b6c1b45533,44,44),(0x3ec4f37bc8cfcfcf8c,44,45),(0x74fabf24e03d16d7,45,45),(0xdf85755f792d11c55c,46,57),(0x1bc8a3698de7dcb48,47,53),(0x3c971d4b087a3c6e41,48,48),(0x10f4d66b6ab08e082a,48,50),(0xf8078a687bcc3ed9c0,48,53),(0xc28aedede6ede60958,49,49),(0xdc75c984ca7dbc9db2,49,50),(0x82fad6f68f2b0ec846,49,53),(0x60629f5062cdaac2b4,50,50),(0x119a8984da6e7dae9a4,50,53),(0xbef8e82a5613573cf6,53,54),(0x116d1da4b795209350,54,58),(0x4b7e8dc88f5b95a2df,55,55),(0x2ab60c17f70ccdafac,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3230

namespace W113Vega13.C00.N3231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x409cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,4849,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3ee30,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a38053705320530021d04190218020f0f11]⟩,⟨2,85002,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020134020c020306]⟩,⟨2,18138,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,45631,0x1001010110201,[.raw 2 0x1f775fd 8 0x136020c04012d02]⟩,⟨2,73673,0x110100211100,[.raw 2 0x35dfd5f 25 0xa3705350a30052b0420021d021c02180a0314130138020604]⟩,⟨2,0x22f27,0x1210010000111,[.raw 2 0x1df7fd5 10 0x137020c040134020304]⟩,⟨2,0x1a33f,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3231.length) := [(19748,0,0),(39797,0,1),(39451,0,2),(39561,0,3),(39854,0,4),(39671,0,5),(39708,0,6),(39835,0,7),(39570,0,8),(39313,0,9),(39725,0,10),(39389,0,11),(39420,0,12),(19630,1,1),(40002,1,2),(39663,1,3),(39003,1,4),(39506,1,5),(39407,1,6),(39116,1,7),(39717,1,8),(40266,1,9),(39394,1,10),(40008,1,11),(39865,1,12),(19518,2,2),(39491,2,3),(40258,2,4),(39733,2,5),(39860,2,6),(40261,2,7),(39459,2,8),(38958,2,9),(39779,2,10),(39149,2,11),(39296,2,12),(19810,3,3),(39740,3,4),(39631,3,5),(39654,3,6),(39740,3,7),(39629,3,8),(39466,3,9),(0x5cd47d,3,10),(39505,3,11),(39517,3,12),(17267,3,28),(0x7eb36,3,35),(0xd4d77,3,44),(0x1812ed,3,46),(0x11162f,3,49),(0x1b139d,3,55),(19367,4,4),(39489,4,5),(39294,4,6),(38894,4,7),(39903,4,8),(40605,4,9),(39421,4,10),(40089,4,11),(39901,4,12),(19769,5,5),(39546,5,6),(39408,5,7),(39550,5,8),(39747,5,9),(39501,5,10),(39801,5,11),(39805,5,12),(19738,6,6),(39302,6,7),(39662,6,8),(39935,6,9),(39511,6,10),(39849,6,11),(39779,6,12),(0xac210,6,48),(0xd79a7,6,53),(19385,7,7),(39631,7,8),(40346,7,9),(39239,7,10),(40303,7,11),(40179,7,12),(19715,8,8),(39294,8,9),(39550,8,10),(39661,8,11),(39766,8,12),(19251,9,9),(39853,9,10),(39032,9,11),(39261,9,12),(0x30f79,9,50),(19720,10,10),(39958,10,11),(39970,10,12),(0x554f6b,10,36),(19500,11,11),(39050,11,12),(19515,12,12),(0x261c2,12,46),(0x314415,12,48),(0x4f2dec,12,56),(50885,13,55),(16658,14,24),(0x365cc,14,53),(0x60af2,17,45),(0x2c0c5,18,45),(94689,20,55),(24212,21,24),(0x3b5d8,21,36),(1390,21,53),(6268,22,24),(0xeb2b7,24,35),(0x20b1e,24,44),(0xd43ac,24,45),(0xb6945,24,46),(0x128df4,24,56),(0x2b4e2,25,29),(0x54cd9,25,55),(44647,27,45),(0x20bc6,28,50),(0x4d393,29,32),(80996,29,44),(27038,29,50),(47023,29,51),(18048,29,54),(0x2d8fb,29,55),(41684,31,55),(0x55662,32,56),(0x2731c7,35,48),(44246,36,40),(0x55ec9,36,48),(0x323bb,36,55),(6683,36,56),(39208,40,45),(32767,40,46),(20745,40,48),(30765,40,50),(37659,40,54),(0xa439d,43,45),(0x71037,43,46),(0x1cddd3,43,48),(0xa2f81,43,49),(0x3d667,43,56),(0x106ee5,44,45),(0x42f4f,44,50),(0x1ecaa8,44,55),(0x1b751b,45,45),(0xf6c66,45,46),(71759,45,50),(75160,45,52),(0x9fb93,45,55),(0x69d3f,46,46),(79960,46,50),(0xcdee6,47,48),(0x1c398e,48,51),(0xfdd56,48,53),(0x75860,48,56),(0xf73b9,49,56),(20236,50,52),(0xb4d61,50,53),(0x1bc592,50,56),(0x19deca,51,56),(0x12be3f,53,54),(0xc0124,55,55),(0x32c6a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(174,![12,-25,28,6,-36,-8,-14,-36,6,40,-14,29,22]),(1501,![2,9,-5,1,27,-12,2,-17,-34,-28,-22,26,40]),(0x37e77,![0,0,1,-1,0,-4,0,3,0,2,3,-1,3]),(1084,![22,-3,-32,-4,40,-1,12,-37,-2,39,19,-15,-2])]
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
theorem conclusion : AffineWireTree.Solves t3231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3231

namespace W113Vega13.C00.N3236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3a4c3c6dae2b6010a0f8a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2135facd67f5188fdd8d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1549ab52cf652a796d758,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b0139013206013702]⟩,⟨2,0xf5bdc184721d5e2221c6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013302]⟩,⟨2,0x3cacd0457f011dbb6d3b4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,0xc127d7bfa10cabf521d2,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13b020a3905380a3205312823021d04190813041202112815]⟩,⟨2,0x23ad1251c118522a37094,0x10110102100,[.raw 2 0x3dd77df 8 0x13b020132020c04]⟩,⟨2,0x4cedad4fe3e205d933998,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,0xca52b4ba26af841bb404,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020134020004]⟩,⟨2,0x11caa0aff3ad16d0d1d70,0x210100011101,[.raw 2 0x3ddfd5d 8 0x12e020135020604]⟩,⟨2,0x2cbf72fc4e6a6a5d1a98,0x101101210001,[.raw 2 0x375ddfd 8 0x134020004013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3236.length) := [(0x2b1c9eb2c846260923accc,0,53),(0x3b5906a22ae38718e5cbe,13,50),(0x4a489db1fceb8447c4108,13,56),(0x338ca886743bd29f7e91c,13,57),(0x2468ee3d19781550f5546,13,58),(0xb25f8efeacaa666dc8ddc,14,45),(0x1ba703b7f277c5c362f22,14,47),(0x23c9e8e2501db48d4adea,17,49),(0x1325901fe5d580e6b2c4,18,43),(0x2ddeb02b6590c244b4f5c,18,54),(0x5ef1ec4958c82da96242a,19,48),(0xea6bc7e46084ac6f4b9c,20,54),(0x6c82f4f0e67f58139a0,21,45),(0x3cd178f4272d18a6fcfe2,21,59),(0x1c7d52bb566ae2fc0cf78,22,24),(0x2650a51417289917c7b8,22,38),(0x5e2dbba04606c78c98584,22,43),(0x745b4d803bf525c2afecc,22,46),(0x2c515d86baa3d994f4b4,22,54),(0x8bcf5501ece30f21fd36,22,56),(0x482a89c2b137b1a40a8f4,22,57),(0xaf5436dcb85c4f84cea0,24,29),(0x76f64686190a868b9e7d6,24,55),(0xf116757cfacc642c5bc4,25,25),(0x1340c949a495d25e82fb4,25,29),(0xb517a12bf40a8c74cb2c0,25,36),(0x368be995bb9bb02384d8,26,29),(0x5168b2a5aa0fedb9e7270,26,35),(0x2ec3cd724cffc6f8cd846,26,48),(0x144307965a32e7cabeda,26,53),(0x1887926e8bfca6a42324,29,33),(0xc65bf08df85800a232c,29,36),(0x4310e40cfec027d9fb568,29,46),(0x32aed69584cbc4ecdbb56,29,50),(0xfa4f02ad08c5a9d04d732,29,51),(0x3f6e1ffa054ec8aa439b6,29,54),(0x78a7ad5ab26e4b992944,29,57),(0xc8be1da3619e17d3d847c,32,36),(0x18de9e6e84e61a84f1d02,32,45),(0x3e23487cef97dcfa9be58,32,50),(0x80723e2f9fc8d0da9e6a,32,59),(0x53dd46d01809fced7ebf4,33,59),(0x6397fdf3433e24db4685c,34,43),(0x4f9ab623ae557e2ba4594,34,46),(0x6fbbc081877e04215e356,34,54),(0x4c34d5e8ca6f652dc76878,35,36),(0x9a2c06a7c1666ccbf3c12,35,43),(0x5609e9836277f764b680c,35,45),(0x25cbeb37c33d5882df4a36,35,47),(0x932047cc3b7a1e0b80c7c,35,50),(0xc8bf67722b20cdbaea84,36,40),(0x13622e363bace01e0142e2,36,48),(0x46f737ccb373584faffd,38,59),(0x100f9726a5b920d9cdb05,40,46),(0x4b5dc4c7f200d6e0dec9,40,50),(0xfc7e7dedd4dd1e7f2cb,40,56),(0x7fecc0d4f2cfc00c8ca4,41,50),(0x122a0e769a7787987b0a,42,49),(0xf85edc9dc291d587699f5,43,43),(0x8138076f1d127e396cf95,43,49),(0x5ac07a166f05034e96df4,44,56),(0xf59dc70e8cb792556b9e6,45,49),(0x6f8f14e8ea715ca3038a6,45,54),(0x3d6549c46f7b781a2963e,46,46),(0x948b8c27760932f0df22,47,49),(0x241f2e643fe94ed11f544,47,52),(0x1028e2f9ae2af897cae24c,48,53),(0xbf14e55196a561c4c52cf,49,52),(0x10e581aadb094fc3d92cbc,49,53),(0xea228782d7b742edd96cb,50,53),(0x81b9a3f06fb530965455e,50,57),(0xddb53ed4ee1d15009aba6,51,59),(0x1eb9554ec78bef2826b321,53,54),(0x6434194ebd69c7c035c,53,55),(0x3dc37dbc0dccca5cb1391,54,59),(0x319ca29b5f97250158d35,56,57),(0x6382608448955fdbac5bf,56,58),(0xcce786fd3ae7155efdb05,56,59),(0x1094a192b857c6728394f2,57,57),(0x321f7b083b042520126d9,57,58),(0x6f7d6525685ff556c36b4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3236

namespace W113Vega13.C00.N3239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x63778cc,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013d020a04]⟩,⟨2,0x35b97c8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201390137012c06]⟩,⟨2,0xc57c6d9,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390137012b06012c02]⟩,⟨2,0xc86f564,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,0x1713967,0x1012010001111,[.raw 2 0x1df7f55 6 0x13c02013402]⟩,⟨2,0xca81fc2,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013d022204]⟩,⟨2,0x21259c8,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201390137013606]⟩,⟨2,0x35f93c,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390137013606012d02]⟩,⟨2,0x514de66,0x101101210001,[.raw 2 0x375ddfd 8 0x134020004013a02]⟩,⟨2,0x6c95be,0x1001010110021,[.raw 2 0x1f775fd 8 0x13d022204012d02]⟩,⟨2,0x345dcdd,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3239.length) := [(0x11cd95,0,0),(0x239653,0,1),(0x239677,0,2),(0x239682,0,3),(0x239d12,0,4),(0x239b7d,0,5),(0x239718,0,6),(0x2395a8,0,7),(0x2398a1,0,8),(0x23975c,0,9),(0x239453,0,10),(0x239bd8,0,11),(0x23994c,0,12),(0x48fc645,0,48),(0x11cad5,1,1),(0x239ab2,1,2),(0x239947,1,3),(0x2399dd,1,4),(0x239d4e,1,5),(0x23991f,1,6),(0x2394bd,1,7),(0x23992c,1,8),(0x239a25,1,9),(0x23942c,1,10),(0x239ab5,1,11),(0x239615,1,12),(0x11cf62,2,2),(0x239b47,2,3),(0x239251,2,4),(0x23962c,2,5),(0x239891,2,6),(0x239bb9,2,7),(0x2399d9,2,8),(0x239898,2,9),(0x239cd2,2,10),(0x23989d,2,11),(0x239657,2,12),(0x11cd6f,3,3),(0x239566,3,4),(0x2398bd,3,5),(0x23999c,3,6),(0x2398e4,3,7),(0x239a9a,3,8),(0x23987b,3,9),(0x2398d5,3,10),(0x239822,3,11),(0x2399f4,3,12),(0x2feb69f7,3,48),(0x11ce8a,4,4),(0x239737,4,5),(0x239812,4,6),(0x2399de,4,7),(0x239718,4,8),(0x239783,4,9),(0x23991d,4,10),(0x2398b0,4,11),(0x239c86,4,12),(0x11c97d,5,5),(0x239877,5,6),(0x239fd3,5,7),(0x23952b,5,8),(0x239992,5,9),(0x23a126,5,10),(0x23940f,5,11),(0x239bdf,5,12),(0x11cd94,6,6),(0x2397ee,6,7),(0x239ab6,6,8),(0x239935,6,9),(0x239885,6,10),(0x23980a,6,11),(0x23988c,6,12),(0x11ca76,7,7),(0x2398a1,7,8),(0x239a5e,7,9),(0x2392d9,7,10),(0x239af8,7,11),(0x239428,7,12),(0x11ce90,8,8),(0x239792,8,9),(0x239a8d,8,10),(0x23989c,8,11),(0x23987b,8,12),(0x11cc9f,9,9),(0x239990,9,10),(0x239723,9,11),(0x239966,9,12),(0x11c81f,10,10),(0x239c79,10,11),(0x2393cf,10,12),(0xed453de,10,36),(0x11cca7,11,11),(0x239918,11,12),(0x11ced4,12,12),(0x6ac9d93,18,48),(0x5d890ba,20,36),(0x3d50341,20,45),(0x1f79d830,21,36),(0x9194d6e,22,43),(0x4bd2bc8,22,46),(0xc0b8f9b,22,56),(0x1942bff,23,48),(0xaf8c5b2,24,35),(0xa31e92a,24,45),(0x79fe3d,24,49),(0x782ec68,29,32),(0x5a534dd,29,45),(0x1d6913c5,29,51),(0x1f3bdb9,29,56),(0xaa2fb92,29,58),(0xbba41bd,29,61),(0x3e00374,31,36),(0x5e11bff1,32,36),(0x187aa74d,32,60),(0x121fac58,34,46),(0xdcf6c17,34,51),(0x477d724d,34,54),(0x1918fbea,34,56),(0x12292f43,34,61),(0x2e18fbb5,35,48),(0x4d7ab759,36,36),(0x2526ee2,36,38),(0x6f196,36,40),(0xbacadad,36,44),(0x157c5468,36,45),(0x110fa88f,36,54),(0x63149a71,36,55),(0x3aed5d9f,36,58),(0x18c2ae2,39,46),(0x140843e,40,45),(0x15b6e56,40,46),(0x1095216,40,50),(0x23d1e7d,40,54),(0x24b9e4,40,60),(0xacbba6,40,61),(0x1bfa4e86,43,46),(0x50e6a5ef,43,48),(0x2c33c3d2,43,49),(0x3367809e,44,45),(0x6c7c61fd,44,46),(0xc7c117b,44,56),(0x11987099,44,58),(0x2c2706eb,45,46),(0x43eec7e,45,52),(0x61d7f31c,45,53),(0x1c32a568,45,54),(0x36a53e0,46,46),(0x5f6aaa3,46,53),(0x4025d73a,46,58),(0x4f4f855f,47,48),(0x27e690,47,49),(0x10d86e9d,48,57),(0x57ad402,49,50),(0x176e2044,49,58),(0x2fad10fc,51,53),(0x36a76460,53,54),(0xd5f8d91,53,58),(0x318b5277,53,61),(0x19cac8c3,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x943cc,![0,2,-1,-1,2,0,0,2,0,0,4,-4,-4]),(0x312af74,![1,2,-2,-4,3,-1,-2,-2,-2,-2,3,2,4]),(0x1d11be,![5,14,-1,-4,-1,-24,6,32,-2,-2,40,-29,-5]),(0xf98c8,![27,-6,16,6,-1,-5,-40,9,-15,-15,8,18,6]),(0x8b0af,![0,3,-17,14,7,4,13,18,2,4,16,-20,-40]),(0x296b97,![21,-8,-40,-25,40,9,-2,-3,-10,0,-12,-3,10]),(0x98916,![21,24,-18,2,-13,-40,-1,23,-7,-2,32,-5,28]),(0x5be85,![9,13,10,-15,-2,0,-18,5,-40,5,5,27,-26]),(0x2da501,![28,-13,3,4,14,-40,6,-23,36,-16,4,36,-29]),(0x86362,![13,3,-17,10,4,-9,-2,-18,-3,-3,-13,13,40]),(0x71a94,![3,34,26,21,-40,-24,-27,28,-21,-21,38,6,20]),(2202,![32,-23,14,31,18,-40,-6,-23,8,8,19,29,-34])]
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
theorem conclusion : AffineWireTree.Solves t3239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3239

namespace W113Vega13.C00.N3240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc6922f72d03dbe81fce6,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390137012b06012c02]⟩,⟨2,0xc2149ebd2c68f0876cbc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201390137012c06]⟩,⟨2,0x50ef06c048d18a60cc22,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013702]⟩,⟨2,0xa08887696bc9ba8316de,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,0x149f8246d1e60a2f40df8,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201390137013606]⟩,⟨2,0x2a0f96a1f257d714396,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390137013606012d02]⟩,⟨2,0x1d5a25754d2c8485f542,0x110100201100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x1acc3706607ab66984f2,0x101101210001,[.raw 2 0x375ddfd 8 0x134020004013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3240.length) := [(0x16833aa53a2c0dab63ae,13,56),(0xc40a3cc6ed3b3583e3ae,14,45),(0x2be3b2b469c5ed9fc9454,17,61),(0x1be96956c9147f21dda3e,20,54),(0x205b83bbf019831fd630,21,24),(0x12f8e5ad4467e5506d828,21,36),(0x3d1858825b728a7e2e52,21,47),(0x81cef817ba949be9b470,22,43),(0x611ce861727f9e16fa1e,22,46),(0x7c55d3bc0210d610ad24,22,54),(0x99495e62c70c60c2c40,22,61),(0x6cb5414d407880d9fd7a,24,44),(0x5c916d25a69754a4cf32,24,60),(0x3677e5a81c246103ad58,25,25),(0x6f6d55310790c1720fe4,25,29),(0x3f6142b7e79b9098c71a4,25,36),(0x1a335ddeb6e652f0b1264,25,43),(0x156f512d6a2e028f8046c,25,48),(0x13d3a8e51e876691f7f4a,25,50),(0x2f72d099f07333eacc72,25,56),(0x875f8f6dc0ffae316b6a,25,58),(0x170057a3cd22ed603ea80,26,48),(0x14fab6abd40bbbb969f5c,26,61),(0xd97655f504f95e7dd1b8,29,32),(0xd9b234f61471c6a392,29,38),(0x887ee4f9726d4a287ea,29,40),(0x436995e32d5ec06dfcd2,29,46),(0x4e7fe5a205cc43b1e32c,29,50),(0x1dbabf1cbdc4c43e5f544,29,51),(0x96a21564363ef6672456,29,54),(0x321fd6f0bd1143676f76,29,57),(0x8c1aec314f079831002,29,59),(0xd9ca1896e66c2d496708,31,44),(0x6a906ef04699abdefd42,31,54),(0x481f798b5cccc8f12486,31,56),(0x10bb0b0aa8559eb090a64,31,61),(0x362928bee2b7122925e74,32,36),(0x16debf6a81a08daaf3b96,32,58),(0x7941f24e14e46f96d020,32,61),(0x54c1f11206da5212078,33,53),(0x4ddd95b49c847525a7d4c,34,46),(0x1a7bdb956139c846cd306,34,48),(0xe948e37955bf3edd7d26,35,53),(0x378eacc31c6866542f42,36,38),(0x7d87823b33b51a6043aa,36,40),(0x127241f909dc4d4f6cd8,36,42),(0x432ff281faacfeaf4268e,36,54),(0x16ed0f4fbbf414f0808f0,36,57),(0x319218676f618c02e833,40,46),(0x203c7b0f20045329913c,40,50),(0x9319d97f6109a91ff7b,40,54),(0xd3a09116fdb45ffbfd0,40,56),(0x3159ce96a2f8169b4e56,40,60),(0x23a165663e324956faf,41,58),(0x79327c3fcb1c000eac73,43,57),(0xec5e4afd85aa5b8d84b5,43,61),(0x159030e24496ed8b698ea,44,44),(0x1d0ba729652a8f07fcfed,44,45),(0x3aad786d011478296408f,44,56),(0x39c2235862048b264585f,45,49),(0x309f6a3898e5478b25558,46,46),(0xd03b5255fed733c2bfec,46,53),(0x570c05b5cfcc62ea6998,47,49),(0x2c2a533825ff555a6c843,47,57),(0x37059b7a20a322999237f,48,48),(0x1b97c7388fd02bd2b07f,48,50),(0x73079fa1d68e5ae33d766,48,53),(0xb776fab93f41d93f21f3,48,59),(0x6c63b991a437d85e3911,49,49),(0x15ef3abd316a75767ba78,50,53),(0x143a4d43321baac8556a0,50,54),(0x3ffcb43dd4307d25d464,50,56),(0x155ebf0ed9386163df77e,50,57),(0x110f580b11d077e7a1b7f,51,56),(0x2466c180758114259f5db,51,61),(0x53f71d63078ffbbb408e3,53,54),(0x2f00f540773a1c6bb3a21,53,59),(0x229bfe002dbd05406250b,55,55),(0x18d079663a834b2ee5097,56,60),(0x230bb758d4e39a5f12007,57,57),(0x21c17ff851ee3477f27c8,57,58),(0x37f688e27ca0cbf5eeca,57,60),(0x263f57898b5c5683a99b3,59,59),(0xd9563a20dddbc48a433d,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3240

namespace W113Vega13.C00.N3241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x34573,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,96805,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x306b7,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,11029,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020137012c012b06]⟩,⟨2,0x200c0,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f02013c020a020006]⟩,⟨2,0x30a25,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,43438,0x100101211000,[.raw 2 0x37ddd7f 33 0x13c0203044b394b384b364b30092a01290196221e1d0a1a14197816281504a619]⟩,⟨2,69511,0x110101210001,[.raw 2 0x35dddfd 10 0x13c020a020006012f02]⟩,⟨2,36034,0x101101210001,[.raw 2 0x375ddfd 17 0xa3c0536021d021b021604120f0d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3241.length) := [(7880,0,0),(16056,0,1),(15112,0,2),(15570,0,3),(15466,0,4),(15260,0,5),(14365,0,6),(15089,0,7),(14893,0,8),(14857,0,9),(14684,0,10),(15226,0,11),(15728,0,12),(8333,1,1),(15122,1,2),(15668,1,3),(15412,1,4),(15348,1,5),(13883,1,6),(15081,1,7),(14662,1,8),(14756,1,9),(14252,1,10),(15120,1,11),(16028,1,12),(7709,2,2),(15430,2,3),(15078,2,4),(14933,2,5),(15577,2,6),(16318,2,7),(15287,2,8),(15434,2,9),(16073,2,10),(14589,2,11),(14951,2,12),(7746,3,3),(15080,3,4),(15197,3,5),(14689,3,6),(15346,3,7),(15152,3,8),(15097,3,9),(15145,3,10),(15161,3,11),(15371,3,12),(7700,4,4),(15642,4,5),(14831,4,6),(14059,4,7),(15159,4,8),(15091,4,9),(14214,4,10),(15968,4,11),(15606,4,12),(7585,5,5),(15279,5,6),(15067,5,7),(15142,5,8),(15161,5,9),(15067,5,10),(15325,5,11),(15370,5,12),(8325,6,6),(15344,6,7),(15853,6,8),(15799,6,9),(16151,6,10),(15385,6,11),(14427,6,12),(0xb6011,6,36),(8179,7,7),(15501,7,8),(15502,7,9),(16312,7,10),(14628,7,11),(14721,7,12),(7757,8,8),(15482,8,9),(15824,8,10),(15196,8,11),(14888,8,12),(7727,9,9),(15758,9,10),(15124,9,11),(14873,9,12),(8366,10,10),(14808,10,11),(14359,10,12),(7821,11,11),(15453,11,12),(7918,12,12),(27803,16,60),(0x2d5c4,18,48),(0x1f3c8,18,60),(0x2f791,19,60),(81226,20,45),(93912,20,54),(49982,20,60),(0x62ba2,21,36),(66596,21,46),(79752,22,24),(0x6dfa6,22,46),(0x30bc5,22,48),(0x20949,22,56),(0x3a5ab,22,60),(82582,23,29),(0x242f9,23,36),(21016,23,48),(81441,24,45),(0x18cd7,24,47),(98123,24,50),(0x3042e,24,58),(8423,25,29),(17319,25,40),(0x23eda,26,48),(0x70ea1,29,51),(0x2d14b,29,54),(0x5e489,29,56),(0x3dbe7,31,60),(0x32571,33,60),(15645,34,54),(0xdf227,35,48),(58032,36,36),(0x19452,36,38),(29776,36,40),(0x59069,36,48),(0x1d7441,36,54),(0x146272,36,55),(0xbc8f6,36,56),(0x81dd0,36,58),(0x89ab5,36,60),(99229,40,46),(689,40,50),(1142,40,56),(14460,40,57),(3259,40,58),(26181,42,46),(9869,42,58),(0x232c0,43,48),(0x2b975,43,60),(0xb00c7,44,44),(0xa55c0,44,45),(0xf463d,44,46),(0x328d2,45,45),(0x19a15,45,46),(0x7a4eb,45,49),(14095,45,54),(0xf7dfb,45,57),(0x8fbb2,45,60),(0x10eac6,46,46),(24396,46,51),(0x1206b0,46,60),(0x124f4f,47,48),(0x1f272,48,48),(29387,48,54),(0x10c7fa,48,57),(0xb5e18,48,60),(0x2bd64,49,53),(0x35d32,49,57),(0x4a031,49,58),(0x3dadf,49,60),(0x11deac,50,57),(0x160be4,53,54),(0x51bf9,53,56),(0x49a74,53,59),(0x80ffc,54,58),(0x64be7,55,59),(0xf5276,57,57),(0xad0ad,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(827,![21,32,-18,7,21,6,-34,-26,-16,-16,-40,11,26]),(574,![1,-4,27,-9,-40,19,-11,-21,7,7,-13,16,-2]),(1031,![19,33,26,22,-25,-11,-34,40,-8,-8,16,-28,2])]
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
theorem conclusion : AffineWireTree.Solves t3241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3241

namespace W113Vega13.C00.N3242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,86408,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x46028,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24c94,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,38498,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0133013006012f02]⟩,⟨2,8907,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013702]⟩,⟨2,0x1be49,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013a0130012c06]⟩,⟨2,0x23b3b,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013702]⟩,⟨2,73407,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020137012c012b06]⟩,⟨2,94862,0x112101010001,[.raw 2 0x35dddfd 10 0x13a0130012c06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3242.length) := [(2688,0,0),(6240,0,1),(7439,0,2),(6328,0,3),(5463,0,4),(6220,0,5),(5896,0,6),(6398,0,7),(6751,0,8),(6672,0,9),(5943,0,10),(6670,0,11),(6507,0,12),(2547,1,1),(7027,1,2),(6406,1,3),(5821,1,4),(7702,1,5),(6686,1,6),(6168,1,7),(6449,1,8),(6438,1,9),(6455,1,10),(6560,1,11),(4307,1,12),(2673,2,2),(5683,2,3),(7545,2,4),(5005,2,5),(6497,2,6),(6195,2,7),(5829,2,8),(5890,2,9),(8296,2,10),(6466,2,11),(7336,2,12),(2914,3,3),(6576,3,4),(5112,3,5),(7066,3,6),(7002,3,7),(6808,3,8),(6809,3,9),(7559,3,10),(5765,3,11),(7661,3,12),(0x1b65f6,3,54),(0x20a006,3,57),(2682,4,4),(7964,4,5),(5897,4,6),(6018,4,7),(6547,4,8),(6538,4,9),(4714,4,10),(6658,4,11),(4805,4,12),(0x2f2c33,4,36),(2937,5,5),(6705,5,6),(5561,5,7),(6192,5,8),(6160,5,9),(6064,5,10),(6208,5,11),(7430,5,12),(2967,6,6),(6797,6,7),(6504,6,8),(6490,6,9),(4634,6,10),(5983,6,11),(6826,6,12),(0xc3c2c,6,36),(3273,7,7),(6523,7,8),(6532,7,9),(6751,7,10),(6317,7,11),(7589,7,12),(3123,8,8),(6262,8,9),(6227,8,10),(6209,8,11),(6814,8,12),(3137,9,9),(6248,9,10),(6228,9,11),(6815,9,12),(2785,10,10),(6999,10,11),(6984,10,12),(0x16c201,10,51),(0x3cfa7,10,57),(0x172ab5,10,58),(3225,11,11),(5792,11,12),(2378,12,12),(0x1b27a,12,36),(0x1b187,22,24),(0x2461a,22,32),(2703,22,38),(73008,22,56),(23479,24,35),(0x4f069,24,48),(6068,24,53),(0x3afc7,25,53),(31288,29,32),(0xd7980,29,36),(10793,29,40),(0x26b5c,29,46),(0x246cc,29,58),(0x74c69,32,34),(0x53765,32,36),(0x31a76,32,45),(0x39b15,32,55),(0x31421,32,58),(0x42703,34,50),(0x35cd6,34,56),(0x205e2,35,43),(0x58d29,35,45),(0x1eb733,35,46),(0x133ee6,35,48),(34601,35,55),(0x6d17a,35,58),(72146,36,38),(68913,36,40),(20265,36,42),(0xf6f8c,36,46),(0x29a17e,36,48),(0x19b321,36,51),(0x1965eb,36,54),(0x118784,36,58),(17796,38,45),(13029,39,45),(42935,40,46),(18696,40,50),(4919,40,58),(0x4a422,43,48),(0x6077c,43,55),(0xafc16,44,46),(0x43cc7,44,51),(0x154aa7,44,56),(0x96239,44,58),(0x4b67b,45,49),(0xcc8d7,45,51),(48812,45,54),(0x537c9,45,57),(81472,46,50),(0x90875,46,53),(0x9084b,47,48),(0xb7ba0,48,53),(0x6fe57,48,54),(0x709c4,48,57),(0x2717e,50,58),(0xc78ce,51,53),(0xf1f7f,53,54),(22894,53,56),(0x233fe,53,57),(0x699aa,53,58),(0x7f2d8,56,58),(0x8df42,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(367,![19,32,-31,13,36,-17,-10,-27,-20,-20,-15,13,40]),(21741,![1,0,-3,-1,4,0,2,3,0,0,3,-3,-2]),(50,![6,3,-33,-9,40,2,16,27,1,1,34,-35,-17]),(759,![1,9,5,-27,19,28,-13,-28,-12,-12,-6,12,-40]),(581,![40,-18,6,12,-2,-22,-25,-3,-2,-2,37,23,-14]),(208,![24,-3,-4,40,-6,30,-10,23,-16,-16,-26,-14,-14]),(61,![1,-22,-15,19,0,9,40,-24,0,0,4,14,-6]),(823,![19,21,-40,-21,33,-33,18,2,-4,-4,30,-9,34]),(1092,![20,-23,-9,-8,10,19,15,-3,-3,-3,30,-3,-40]),(863,![18,-5,-1,26,-14,17,-5,40,-10,-10,11,-34,19]),(843,![9,-2,31,-5,-16,-27,-27,2,-3,-3,40,17,2])]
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
theorem conclusion : AffineWireTree.Solves t3242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3242

namespace W113Vega13.C00.N3245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7eae2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,84019,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2fc41,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013902]⟩,⟨2,28035,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013302]⟩,⟨2,0x21cb5,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,34994,0x101101210001,[.raw 2 0x375ddfd 8 0x134020004013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3245.length) := [(20618,0,0),(41403,0,1),(40684,0,2),(41230,0,3),(41473,0,4),(41103,0,5),(40989,0,6),(40995,0,7),(41003,0,8),(40959,0,9),(41143,0,10),(41042,0,11),(41266,0,12),(21046,1,1),(40059,1,2),(41423,1,3),(42294,1,4),(40994,1,5),(40678,1,6),(40748,1,7),(40680,1,8),(40760,1,9),(41106,1,10),(40803,1,11),(41537,1,12),(21164,2,2),(40792,2,3),(39938,2,4),(41254,2,5),(41478,2,6),(41605,2,7),(41517,2,8),(41609,2,9),(41039,2,10),(41347,2,11),(40786,2,12),(0x2ba2a9,2,59),(20599,3,3),(41408,3,4),(41070,3,5),(41016,3,6),(40961,3,7),(40975,3,8),(40965,3,9),(41131,3,10),(41073,3,11),(41200,3,12),(0x3ee85,3,59),(21175,4,4),(40930,4,5),(40671,4,6),(40637,4,7),(40637,4,8),(40607,4,9),(41180,4,10),(40798,4,11),(41486,4,12),(0xd5764,4,36),(20570,5,5),(41167,5,6),(41099,5,7),(41159,5,8),(41137,5,9),(41066,5,10),(41218,5,11),(41070,5,12),(20642,6,6),(41311,6,7),(41294,6,8),(41276,6,9),(41164,6,10),(41185,6,11),(40942,6,12),(64312,6,59),(20654,7,7),(41278,7,8),(41248,7,9),(41166,7,10),(41186,7,11),(40901,7,12),(20660,8,8),(41298,8,9),(41126,8,10),(41228,8,11),(40921,8,12),(20628,9,9),(41098,9,10),(41224,9,11),(40901,9,12),(20603,10,10),(41063,10,11),(41051,10,12),(0x95a38,10,50),(0x89b3c,10,57),(20616,11,11),(41065,11,12),(20637,12,12),(0x176068,12,58),(0x3b5c9,14,58),(0x28cc3,15,36),(37337,18,48),(56358,21,59),(0x4f181,22,24),(0x85496,22,46),(79415,22,50),(0x2327a,22,56),(85176,22,58),(0x388fe,23,36),(75414,24,29),(0x40a81,24,35),(0xde9dd,24,36),(194,24,40),(0x208e8,24,49),(98112,25,36),(85155,26,36),(0x1a74e4,28,36),(31282,29,46),(0x3dba1,29,50),(57902,29,54),(0x30b0c,32,57),(77316,32,59),(0x28c38,34,54),(0x30f83e,34,57),(0xc98fe,35,46),(0x1a7c40,35,48),(0x20ed9b,35,54),(0x5822bb,35,57),(0x2146da,35,58),(0x21d968,35,59),(9651,36,40),(81642,36,41),(0x1cc7a5,36,43),(0x4a91b,36,48),(0x11b635,36,54),(0x35844f,36,58),(54605,40,46),(63368,40,50),(23889,40,54),(54300,40,56),(1497,40,57),(368,42,58),(0xe4048,43,48),(86040,43,53),(0xba4fe,44,45),(0x8fedf,44,46),(0x48123,44,50),(38784,44,54),(0x95976,44,56),(0x45c1f,44,57),(0x70758,45,49),(0x876ad,45,53),(0xea78b,46,53),(0x109573,46,57),(0x8870b,46,59),(0x93bf8,47,49),(0x31fe4,47,53),(0x1bc46,47,58),(0xc6942,48,53),(0xb5950,48,59),(28326,49,49),(22889,49,58),(0x112801,50,53),(0x160110,51,59),(0x1bb668,53,54),(0x1a84f,53,57),(0xb95b0,53,58),(0xa4c68,54,58),(0x8e52b,54,59),(0x1aaf1f,57,57),(0x12acfe,57,59),(17226,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23530,![1,4,-4,1,4,-1,-1,-1,-1,-1,0,-1,1]),(1179,![12,36,-38,10,40,-5,-14,-15,-15,-15,1,-9,13]),(70207,![3,-1,-1,4,-1,-3,0,2,1,1,-1,-1,4]),(1354,![4,-1,6,4,-14,24,-18,-27,-6,-6,-40,31,25]),(21375,![0,1,0,4,-1,-1,0,-3,1,1,1,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t3245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3245

namespace W113Vega13.C00.N3246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4e561,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,88801,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013302]⟩,⟨2,0x25ac7,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013902]⟩,⟨2,0x33a90,0x110102001110,[.raw 2 0x35dff57 8 0x12d02013b020004]⟩,⟨2,4092,0x1001010110201,[.raw 2 0x1f775fd 8 0x136020c04012d02]⟩,⟨2,18065,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013902]⟩,⟨2,88486,0x101101210001,[.raw 2 0x375ddfd 8 0x134020004013a02]⟩,⟨2,60318,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b012f012e022408012c02]⟩,⟨2,53462,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3246.length) := [(1345,0,0),(2216,0,1),(1912,0,2),(3235,0,3),(2873,0,4),(1171,0,5),(3399,0,6),(2843,0,7),(3213,0,8),(3178,0,9),(2749,0,10),(2921,0,11),(4018,0,12),(980,1,1),(2444,1,2),(3411,1,3),(2383,1,4),(1615,1,5),(3261,1,6),(3095,1,7),(3218,1,8),(3223,1,9),(2607,1,10),(2947,1,11),(3488,1,12),(1512,2,2),(3269,2,3),(2391,2,4),(3107,2,5),(2611,2,6),(2889,2,7),(2676,2,8),(2671,2,9),(2679,2,10),(2499,2,11),(2156,2,12),(808,3,3),(2776,3,4),(4264,3,5),(1866,3,6),(2330,3,7),(2081,3,8),(2052,3,9),(2744,3,10),(2350,3,11),(1411,3,12),(1775,4,4),(2900,4,5),(2070,4,6),(2700,4,7),(2576,4,8),(2539,4,9),(3070,4,10),(1972,4,11),(3877,4,12),(1817,5,5),(1978,5,6),(3202,5,7),(2650,5,8),(2647,5,9),(3006,5,10),(1716,5,11),(3079,5,12),(1698,6,6),(2478,6,7),(2807,6,8),(2832,6,9),(2226,6,10),(3652,6,11),(1993,6,12),(1112,7,7),(2445,7,8),(2480,7,9),(2522,7,10),(2764,7,11),(2409,7,12),(1279,8,8),(2540,8,9),(2473,8,10),(3043,8,11),(2148,8,12),(1275,9,9),(2510,9,10),(3064,9,11),(2199,9,12),(1285,10,10),(2526,10,11),(3331,10,12),(0x7862a,10,47),(1684,11,11),(1873,11,12),(1550,12,12),(0x5f8fc,15,36),(0x1b511,16,36),(0x1ebfe,20,46),(77454,20,58),(0x21a78,21,46),(51232,22,43),(0x356c2,22,45),(0xc1fc0,22,46),(0x32e0b,22,54),(99258,22,56),(15561,22,57),(0x52d36,22,58),(0x5da22,22,59),(0x50cd4,23,36),(0x1f8ad,24,58),(0x1a76f,28,46),(0x242f4,29,45),(88887,29,50),(0x34353,29,51),(24823,29,58),(0x9505a,29,59),(0x32905,30,46),(84567,31,46),(54870,31,49),(0xb4b22,32,36),(0x5f9f8,32,46),(0x9b99b,33,46),(0x19f87b,34,36),(0x9f075,34,43),(0x1d58f,34,48),(0xf5115,34,50),(0x18de90,34,57),(0x10b4be,35,36),(0xd0efd,35,56),(0x4327c3,35,57),(87442,36,37),(66915,36,41),(0x9d419,36,48),(0x1e7ba0,36,54),(0xf09fe,36,55),(0xc2442,36,58),(0x153353,36,59),(9817,38,46),(809,39,46),(26077,40,50),(16974,40,56),(0x34048,43,48),(0x2231e,43,49),(0x265f4,44,47),(0xd9a81,44,54),(0x4a21b,44,56),(0x5b841,45,45),(0xc0b5b,45,49),(0x9b4cd,46,57),(94533,46,58),(0x1170eb,47,49),(0xd6efd,47,58),(37637,48,48),(0x2361ee,48,53),(0x7162e,48,54),(0xb92ce,48,57),(0x3cf0b,49,50),(0x5fbbb,49,51),(21503,49,53),(0x80ee8,49,54),(0x4bd01,49,56),(0xbadca,49,58),(0x135b8b,50,53),(0xf794a,51,53),(0x158880,53,54),(0x6d0be,53,58),(63369,53,59),(0x94e82,54,58),(0x116ccd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(596,![9,26,-34,10,40,-12,-3,-6,-19,-19,6,-6,20]),(86,![0,9,17,-2,-2,28,-15,-40,-10,-10,-35,27,23]),(294,![0,30,5,-19,3,29,0,-30,-4,-4,25,-25,-40]),(1510,![26,6,-25,-12,30,-19,-4,-2,-3,-3,10,-9,40]),(0x1e7e3,![1,-2,0,-1,0,2,-1,-3,1,1,-4,3,2]),(466,![30,27,6,-40,4,22,-13,-9,-15,-15,-1,1,-28]),(682,![17,11,-9,-16,-21,-40,33,-1,12,12,-12,32,-12])]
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
theorem conclusion : AffineWireTree.Solves t3246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3246

namespace W113Vega13.C00.N3247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x69d72,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,49197,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,29271,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0133013006012f02]⟩,⟨2,57347,0x2101111000,[.raw 2 0x3fdd57f 19 0x13902053a05380a350a2e0a240416060e140f]⟩,⟨2,22533,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013302]⟩,⟨2,74968,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,46777,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013902]⟩,⟨2,0x19fa6,0x1112010000111,[.raw 2 0x15f7fd5 19 0x53a05380a350a2e0a240416060e140f013902]⟩,⟨2,67583,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013a0130012c06]⟩,⟨2,21504,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0133013006]⟩,⟨2,90893,0x112101010001,[.raw 2 0x35dddfd 10 0x13a0130012c06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3247.length) := [(4413,0,0),(7753,0,1),(6570,0,2),(7789,0,3),(8477,0,4),(8582,0,5),(8547,0,6),(8513,0,7),(8226,0,8),(8267,0,9),(8085,0,10),(7062,0,11),(7077,0,12),(5487,1,1),(9705,1,2),(8892,1,3),(7348,1,4),(6415,1,5),(6832,1,6),(8252,1,7),(7639,1,8),(7506,1,9),(8280,1,10),(6573,1,11),(7804,1,12),(5729,2,2),(8677,2,3),(5069,2,4),(6744,2,5),(7893,2,6),(8442,2,7),(8071,2,8),(7951,2,9),(7611,2,10),(7210,2,11),(8268,2,12),(4661,3,3),(6633,3,4),(7349,3,5),(7837,3,6),(9173,3,7),(8343,3,8),(8368,3,9),(8532,3,10),(6732,3,11),(7867,3,12),(0x1e743,3,22),(82666,3,54),(5407,4,4),(9313,4,5),(7862,4,6),(6928,4,7),(7710,4,8),(7765,4,9),(7128,4,10),(8973,4,11),(7946,4,12),(4558,5,5),(8223,5,6),(7296,5,7),(7846,5,8),(7882,5,9),(7089,5,10),(9084,5,11),(8096,5,12),(4227,6,6),(8180,6,7),(8091,6,8),(8144,6,9),(8884,6,10),(8107,6,11),(7598,6,12),(4652,7,7),(8295,7,8),(8345,7,9),(9380,7,10),(6633,7,11),(7572,7,12),(4059,8,8),(8117,8,9),(8524,8,10),(7865,8,11),(7969,8,12),(4084,9,9),(8569,9,10),(7926,9,11),(8003,9,12),(4833,10,10),(6565,10,11),(7850,10,12),(0xf5287,10,58),(5132,11,11),(9071,11,12),(4334,12,12),(18513,13,29),(78556,13,44),(11878,15,22),(0x154ca3,15,36),(0x28c2c,22,24),(1942,22,38),(0x82bad,22,43),(0x74093,22,48),(0x71acc,22,51),(0x53698,23,36),(0x1ca81,24,45),(0x9b60c,25,36),(1909,25,40),(89545,25,50),(0x6f91a,28,36),(0xab02d,29,36),(49756,29,56),(0x14a5e4,32,36),(0x30fde,32,46),(0x3bd83,33,36),(0x6a03f,34,46),(0x3d61af,35,46),(0x2cd70,35,47),(0x8569d,35,48),(89517,35,50),(0xb3007,35,54),(0x3c34e5,35,57),(12421,36,38),(0x1f56a3,36,46),(0x208346,36,54),(0x1b5cc2,36,55),(0x2059ad,36,57),(0x89643,36,58),(206,40,40),(39828,40,46),(39771,40,50),(43809,40,56),(14198,40,58),(0xc8abe,43,48),(0xc5dcd,43,53),(0x143a95,44,46),(0xa4933,44,56),(0x6696f,44,58),(0x90b03,45,46),(0x7c9e5,45,49),(0x1495ed,45,51),(0x1cb69,45,54),(0x1ae9c,45,56),(0x8a489,45,58),(0x22e84,46,49),(0x13046f,46,57),(0x1412d1,46,58),(0x6d70b,47,48),(41121,48,50),(0x1237c0,48,53),(3450,48,54),(0x1d323,49,56),(0x6fb4c,50,53),(0x229da,50,56),(0x19b4d,50,57),(23242,50,58),(0x16f8c4,51,53),(0xb4128,53,54),(0x21ad7,53,56),(0x16b651,53,57),(0x717cf,53,58),(0x7ac2f,56,58),(0x1caaa1,57,57),(0x500bc,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(698,![8,33,-37,0,40,-7,-18,-3,-6,-6,6,-12,-1]),(582,![16,-9,-8,32,1,-27,10,13,3,3,-10,-3,40]),(974,![6,-15,-13,4,-2,-2,20,25,6,6,40,-23,-17]),(436,![39,-15,39,23,15,-13,-38,-13,-20,-20,40,19,-9]),(48187,![2,3,-4,1,4,-4,0,1,0,0,0,0,3]),(521,![9,8,4,27,3,16,-21,3,-5,-5,-40,-6,-3]),(349,![1,30,30,36,-40,-32,-3,31,7,7,26,-37,-1]),(381,![40,-6,-21,-6,10,12,13,11,1,1,9,-32,-37])]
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
theorem conclusion : AffineWireTree.Solves t3247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3247

namespace W113Vega13.C00.N3249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x47abd,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x310fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2188a,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩,⟨2,0x2ef3f,0x110101010201,[.raw 2 0x35dddfd 10 0x1390136012d06012f02]⟩,⟨2,32334,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013702]⟩,⟨2,7131,0x1001010110201,[.raw 2 0x1f775fd 8 0x136020c04012d02]⟩,⟨2,32407,0x1001010201110,[.raw 2 0x1f77f57 37 0x12f0201fa3901c83801e1364b3402933002ac2c04290128058a2404d8233c20641d05bc19]⟩,⟨2,0x195fe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3249.length) := [(1090,0,0),(2471,0,1),(2702,0,2),(2972,0,3),(2852,0,4),(3937,0,5),(3792,0,6),(1859,0,7),(2754,0,8),(2761,0,9),(1845,0,10),(3121,0,11),(2176,0,12),(1473,1,1),(2930,1,2),(2808,1,3),(2628,1,4),(3697,1,5),(3115,1,6),(1795,1,7),(2538,1,8),(2477,1,9),(1658,1,10),(3356,1,11),(2744,1,12),(1213,2,2),(3004,2,3),(3170,2,4),(3014,2,5),(3214,2,6),(2996,2,7),(2857,2,8),(2887,2,9),(3059,2,10),(2684,2,11),(2465,2,12),(1400,3,3),(2690,3,4),(2736,3,5),(2752,3,6),(2958,3,7),(2919,3,8),(2945,3,9),(2935,3,10),(2880,3,11),(3041,3,12),(0x257ec,3,24),(0x6a80b,3,53),(0x999f0,3,54),(0x1a40aa,3,57),(1220,4,4),(3223,4,5),(2850,4,6),(2247,4,7),(2775,4,8),(2786,4,9),(2128,4,10),(3267,4,11),(3128,4,12),(749,5,5),(1179,5,6),(3908,5,7),(2683,5,8),(2705,5,9),(3706,5,10),(2781,5,11),(4137,5,12),(909,6,6),(4561,6,7),(3266,6,8),(3245,6,9),(4745,6,10),(2243,6,11),(3622,6,12),(1118,7,7),(3313,7,8),(3321,7,9),(2516,7,10),(2703,7,11),(1615,7,12),(1610,8,8),(3218,8,9),(3523,8,10),(2526,8,11),(2518,8,12),(1606,9,9),(3508,9,10),(2513,9,11),(2534,9,12),(1487,10,10),(2496,10,11),(1429,10,12),(74982,10,24),(0x3d3fd,10,54),(1559,11,11),(3312,11,12),(1125,12,12),(0x399b88,12,48),(0x1a3f0,13,36),(68539,20,24),(0x29202,20,45),(75772,22,43),(74421,22,45),(40510,22,46),(0x2d9d7,22,51),(69997,23,46),(32073,24,29),(0xdf28e,24,34),(2792,24,40),(0x49713,24,44),(0x1e424,24,46),(0x65631,24,53),(0x1961c,24,56),(0x1eb73,25,29),(0x77a49,25,36),(0x23c5f,25,43),(0x38822,25,48),(0x39755,25,53),(0x2f539,25,57),(0x467ae,29,32),(0xc0edc,29,36),(0x23fd2,29,44),(0x4e523,29,50),(0x546db,29,54),(16756,29,55),(0x180a6a,32,36),(7984,32,54),(0x55cf5,32,56),(0xf993e,35,48),(0x6211e,35,54),(0x1ae97e,36,36),(0x1a311,36,40),(31011,36,43),(0xcf2fb,36,44),(0x472f6,36,50),(0x3ac3f,36,52),(0x198fa6,36,54),(15610,40,46),(66629,40,50),(14701,40,57),(0x1afffa,43,48),(0x8dbb0,43,56),(0x45475,44,45),(0x14feb0,44,46),(0x9692d,45,45),(0x9e497,45,49),(0xe3a45,45,53),(0x710ee,45,54),(0x3c439,45,56),(0x78a1b,46,47),(0xc940e,46,51),(0xec0c7,47,48),(0x6fbe7,47,53),(0xdead4,47,56),(0x14e9dc,48,48),(0x4f0cb,48,53),(0xbebf3,48,54),(0x21b8b9,48,56),(0x59e1a,49,56),(0x26dac,50,52),(81281,50,53),(0x902b7,50,56),(0x55584,50,57),(0x3eabf,51,53),(0x987b6,51,56),(0x7fd95,53,54),(0x11fce6,54,56),(39526,55,57),(33114,56,56),(0x750ca,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1061,![5,-14,33,-14,-40,-4,-6,-9,6,6,-9,9,18]),(1471,![8,24,-6,-1,14,10,-28,-26,-23,-23,-40,22,23]),(519,![28,19,3,-3,8,-39,-40,33,-1,-1,31,-6,30]),(579,![4,-2,-1,2,-1,2,2,0,-3,-3,1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t3249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3249

namespace W113Vega13.C00.N3250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x785d9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b0de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,71935,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013702]⟩,⟨2,0x4f28b,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3250.length) := [(1458,0,0),(5343,0,1),(2349,0,2),(3718,0,3),(5054,0,4),(4806,0,5),(4672,0,6),(4637,0,7),(4458,0,8),(3638,0,9),(4351,0,10),(4297,0,11),(5337,0,12),(1888,1,1),(4227,1,2),(4554,1,3),(5140,1,4),(3662,1,5),(4070,1,6),(3870,1,7),(4044,1,8),(4705,1,9),(4667,1,10),(4411,1,11),(3872,1,12),(1568,2,2),(3827,2,3),(4958,2,4),(3739,2,5),(5363,2,6),(4675,2,7),(5363,2,8),(4715,2,9),(5070,2,10),(4366,2,11),(3685,2,12),(1794,3,3),(4077,3,4),(4056,3,5),(5276,3,6),(4190,3,7),(4842,3,8),(3748,3,9),(4581,3,10),(4343,3,11),(5152,3,12),(217,3,40),(0x3a927,3,46),(0xd4749,3,54),(1404,4,4),(5605,4,5),(3375,4,6),(4386,4,7),(3493,4,8),(3196,4,9),(3146,4,10),(4054,4,11),(5500,4,12),(1721,5,5),(4502,5,6),(3616,5,7),(4444,5,8),(4814,5,9),(5027,5,10),(4645,5,11),(4014,5,12),(1641,6,6),(4689,6,7),(3536,6,8),(4496,6,9),(3944,6,10),(4475,6,11),(3945,6,12),(1690,7,7),(3928,7,8),(4398,7,9),(4623,7,10),(5048,7,11),(4894,7,12),(1582,8,8),(4422,8,9),(3957,8,10),(5219,8,11),(4642,8,12),(1822,9,9),(3752,9,10),(4247,9,11),(4812,9,12),(1681,10,10),(3863,10,11),(4461,10,12),(0x4d329e,10,36),(0x360ffc,10,55),(0xa101b,10,57),(1337,11,11),(3100,11,12),(1427,12,12),(0x955cb0,12,48),(0xf1eaf,12,53),(26552,14,45),(0x5c5e8,14,57),(0x297d1,15,48),(91093,16,48),(48799,17,48),(89165,20,32),(11700,20,51),(0xaeb0e,20,54),(33519,22,24),(0x35739,22,43),(0x623e1,22,46),(0x2b24b,23,46),(0x1d0dd,24,29),(63099,24,44),(0x45415,24,46),(0x2c9b5,24,48),(0x113bae,24,53),(0xe193f,24,56),(0x5a91b,25,48),(0x6613a,25,53),(0x751a6,25,56),(88,26,48),(0x3d028,29,32),(0x1c63a,29,51),(62362,29,54),(55284,31,46),(0xd15e2,32,36),(0xd4832,35,36),(0x1e70b9,35,48),(10806,36,38),(59286,36,40),(0x11125f,36,51),(0x43317,36,53),(0x26455c,36,54),(73422,36,56),(1591,38,45),(39639,40,46),(37605,40,50),(2084,40,55),(6456,40,57),(10200,42,57),(0x2a826e,43,48),(0x3e5d2,43,53),(0x15d4e6,43,56),(0x116921,44,45),(0x217d1d,44,46),(31176,44,55),(0xe588f,45,49),(0x385cf,45,51),(0x239fa,45,54),(0xceba6,45,56),(0x3924a,46,46),(0xd540c,46,54),(44602,46,57),(0x22121f,47,48),(0x76c91,48,53),(0x10f17b,48,56),(0x12d204,49,56),(0x5bcc8,49,57),(0x1a38cf,50,53),(0x572ba,50,56),(0x18d75a,51,53),(0x8ee79,53,54),(0x8f986,54,56),(0x6843e,54,57),(0x34cf4,55,56),(0x73412,56,56),(0x55385,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(446,![40,5,40,-4,-35,11,-5,-23,-28,-27,-23,8,38]),(1762,![21,10,-26,-28,40,13,-8,-28,-5,-4,-13,-6,4]),(183,![26,-5,17,4,-4,9,-5,8,16,2,-20,-40,-37]),(3672,![1,-1,3,-1,-3,-2,1,2,4,1,2,-2,-3]),(404,![8,-14,27,-10,-35,-15,7,16,40,14,25,-22,-26]),(1427,![3,-3,29,-6,-40,5,-14,-4,-15,-9,-1,27,28]),(331,![37,-11,-1,-8,21,-40,-5,-3,0,-9,17,30,-2]),(312,![33,15,-29,16,21,3,-5,3,-26,-24,-2,2,40]),(395,![2,-8,-19,18,12,-7,6,40,13,-7,15,-22,-22]),(40,![3,6,28,38,-39,23,-40,31,-26,-1,-19,0,-7]),(103,![40,-34,17,26,28,-28,-17,-21,-20,33,18,17,-24])]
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
theorem conclusion : AffineWireTree.Solves t3250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3250

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3250 : AffineWireTree.Solves t3250 goal := N3250.conclusion
theorem solve3249 : AffineWireTree.Solves t3249 goal := N3249.conclusion
theorem solve3248 : AffineWireTree.Solves t3248 goal := AffineWireTree.combine t3248 l3248 goal solve3249 solve3250
theorem solve3247 : AffineWireTree.Solves t3247 goal := N3247.conclusion
theorem solve3246 : AffineWireTree.Solves t3246 goal := N3246.conclusion
theorem solve3245 : AffineWireTree.Solves t3245 goal := N3245.conclusion
theorem solve3244 : AffineWireTree.Solves t3244 goal := AffineWireTree.combine t3244 l3244 goal solve3245 solve3246
theorem solve3243 : AffineWireTree.Solves t3243 goal := AffineWireTree.combine t3243 l3243 goal solve3244 solve3247
theorem solve3242 : AffineWireTree.Solves t3242 goal := N3242.conclusion
theorem solve3241 : AffineWireTree.Solves t3241 goal := N3241.conclusion
theorem solve3240 : AffineWireTree.Solves t3240 goal := N3240.conclusion
theorem solve3239 : AffineWireTree.Solves t3239 goal := N3239.conclusion
theorem solve3238 : AffineWireTree.Solves t3238 goal := AffineWireTree.combine t3238 l3238 goal solve3239 solve3240
theorem solve3237 : AffineWireTree.Solves t3237 goal := AffineWireTree.combine t3237 l3237 goal solve3238 solve3241
theorem solve3236 : AffineWireTree.Solves t3236 goal := N3236.conclusion
theorem solve3235 : AffineWireTree.Solves t3235 goal := AffineWireTree.combine t3235 l3235 goal solve3236 solve3237
theorem solve3234 : AffineWireTree.Solves t3234 goal := AffineWireTree.combine t3234 l3234 goal solve3235 solve3242
theorem solve3233 : AffineWireTree.Solves t3233 goal := AffineWireTree.combine t3233 l3233 goal solve3234 solve3243
theorem solve3232 : AffineWireTree.Solves t3232 goal := AffineWireTree.combine t3232 l3232 goal solve3233 solve3248
theorem solve3231 : AffineWireTree.Solves t3231 goal := N3231.conclusion
theorem solve3230 : AffineWireTree.Solves t3230 goal := N3230.conclusion
theorem solve3229 : AffineWireTree.Solves t3229 goal := N3229.conclusion
theorem solve3228 : AffineWireTree.Solves t3228 goal := N3228.conclusion
theorem solve3227 : AffineWireTree.Solves t3227 goal := AffineWireTree.combine t3227 l3227 goal solve3228 solve3229
theorem solve3226 : AffineWireTree.Solves t3226 goal := N3226.conclusion
theorem solve3225 : AffineWireTree.Solves t3225 goal := AffineWireTree.combine t3225 l3225 goal solve3226 solve3227
theorem solve3224 : AffineWireTree.Solves t3224 goal := AffineWireTree.combine t3224 l3224 goal solve3225 solve3230
theorem solve3223 : AffineWireTree.Solves t3223 goal := N3223.conclusion
theorem solve3222 : AffineWireTree.Solves t3222 goal := AffineWireTree.combine t3222 l3222 goal solve3223 solve3224
theorem solve3221 : AffineWireTree.Solves t3221 goal := AffineWireTree.combine t3221 l3221 goal solve3222 solve3231
theorem solve3220 : AffineWireTree.Solves t3220 goal := AffineWireTree.combine t3220 l3220 goal solve3221 solve3232
theorem solve3219 : AffineWireTree.Solves t3219 goal := N3219.conclusion
theorem solve3218 : AffineWireTree.Solves t3218 goal := N3218.conclusion
theorem solve3217 : AffineWireTree.Solves t3217 goal := AffineWireTree.combine t3217 l3217 goal solve3218 solve3219
theorem solve3216 : AffineWireTree.Solves t3216 goal := N3216.conclusion
theorem solve3215 : AffineWireTree.Solves t3215 goal := N3215.conclusion
theorem solve3214 : AffineWireTree.Solves t3214 goal := AffineWireTree.combine t3214 l3214 goal solve3215 solve3216
theorem solve3213 : AffineWireTree.Solves t3213 goal := AffineWireTree.combine t3213 l3213 goal solve3214 solve3217
theorem solve3212 : AffineWireTree.Solves t3212 goal := N3212.conclusion
theorem solve3211 : AffineWireTree.Solves t3211 goal := N3211.conclusion
theorem solve3210 : AffineWireTree.Solves t3210 goal := AffineWireTree.combine t3210 l3210 goal solve3211 solve3212
theorem solve3209 : AffineWireTree.Solves t3209 goal := N3209.conclusion
theorem solve3208 : AffineWireTree.Solves t3208 goal := N3208.conclusion
theorem solve3207 : AffineWireTree.Solves t3207 goal := N3207.conclusion
theorem solve3206 : AffineWireTree.Solves t3206 goal := AffineWireTree.combine t3206 l3206 goal solve3207 solve3208
theorem solve3205 : AffineWireTree.Solves t3205 goal := AffineWireTree.combine t3205 l3205 goal solve3206 solve3209
theorem solve3204 : AffineWireTree.Solves t3204 goal := N3204.conclusion
theorem solve3203 : AffineWireTree.Solves t3203 goal := N3203.conclusion
theorem solve3202 : AffineWireTree.Solves t3202 goal := N3202.conclusion
theorem solve3201 : AffineWireTree.Solves t3201 goal := N3201.conclusion
theorem solve3200 : AffineWireTree.Solves t3200 goal := N3200.conclusion
theorem solve3199 : AffineWireTree.Solves t3199 goal := AffineWireTree.combine t3199 l3199 goal solve3200 solve3201
theorem solve3198 : AffineWireTree.Solves t3198 goal := AffineWireTree.combine t3198 l3198 goal solve3199 solve3202
theorem solve3197 : AffineWireTree.Solves t3197 goal := N3197.conclusion
theorem solve3196 : AffineWireTree.Solves t3196 goal := AffineWireTree.combine t3196 l3196 goal solve3197 solve3198
theorem solve3195 : AffineWireTree.Solves t3195 goal := AffineWireTree.combine t3195 l3195 goal solve3196 solve3203
theorem solve3194 : AffineWireTree.Solves t3194 goal := AffineWireTree.combine t3194 l3194 goal solve3195 solve3204
theorem solve3193 : AffineWireTree.Solves t3193 goal := AffineWireTree.combine t3193 l3193 goal solve3194 solve3205
theorem solve3192 : AffineWireTree.Solves t3192 goal := AffineWireTree.combine t3192 l3192 goal solve3193 solve3210
theorem solve3191 : AffineWireTree.Solves t3191 goal := AffineWireTree.combine t3191 l3191 goal solve3192 solve3213
theorem solve3190 : AffineWireTree.Solves t3190 goal := AffineWireTree.combine t3190 l3190 goal solve3191 solve3220
theorem solve3189 : AffineWireTree.Solves t3189 goal := N3189.conclusion
theorem solve3188 : AffineWireTree.Solves t3188 goal := N3188.conclusion
theorem solve3187 : AffineWireTree.Solves t3187 goal := AffineWireTree.combine t3187 l3187 goal solve3188 solve3189
theorem solve3186 : AffineWireTree.Solves t3186 goal := N3186.conclusion
theorem solve3185 : AffineWireTree.Solves t3185 goal := AffineWireTree.combine t3185 l3185 goal solve3186 solve3187
theorem solve3184 : AffineWireTree.Solves t3184 goal := N3184.conclusion
theorem solve3183 : AffineWireTree.Solves t3183 goal := N3183.conclusion
theorem solve3182 : AffineWireTree.Solves t3182 goal := AffineWireTree.combine t3182 l3182 goal solve3183 solve3184
theorem solve3181 : AffineWireTree.Solves t3181 goal := AffineWireTree.combine t3181 l3181 goal solve3182 solve3185
theorem solve3180 : AffineWireTree.Solves t3180 goal := N3180.conclusion
theorem solve3179 : AffineWireTree.Solves t3179 goal := AffineWireTree.combine t3179 l3179 goal solve3180 solve3181
theorem solve3178 : AffineWireTree.Solves t3178 goal := N3178.conclusion
theorem solve3177 : AffineWireTree.Solves t3177 goal := N3177.conclusion
theorem solve3176 : AffineWireTree.Solves t3176 goal := N3176.conclusion
theorem solve3175 : AffineWireTree.Solves t3175 goal := N3175.conclusion
theorem solve3174 : AffineWireTree.Solves t3174 goal := AffineWireTree.combine t3174 l3174 goal solve3175 solve3176
theorem solve3173 : AffineWireTree.Solves t3173 goal := AffineWireTree.combine t3173 l3173 goal solve3174 solve3177
theorem solve3172 : AffineWireTree.Solves t3172 goal := AffineWireTree.combine t3172 l3172 goal solve3173 solve3178
theorem solve3171 : AffineWireTree.Solves t3171 goal := N3171.conclusion
theorem solve3170 : AffineWireTree.Solves t3170 goal := N3170.conclusion
theorem solve3169 : AffineWireTree.Solves t3169 goal := N3169.conclusion
theorem solve3168 : AffineWireTree.Solves t3168 goal := N3168.conclusion
theorem solve3167 : AffineWireTree.Solves t3167 goal := AffineWireTree.combine t3167 l3167 goal solve3168 solve3169
theorem solve3166 : AffineWireTree.Solves t3166 goal := N3166.conclusion
theorem solve3165 : AffineWireTree.Solves t3165 goal := AffineWireTree.combine t3165 l3165 goal solve3166 solve3167
theorem solve3164 : AffineWireTree.Solves t3164 goal := N3164.conclusion
theorem solve3163 : AffineWireTree.Solves t3163 goal := N3163.conclusion
theorem solve3162 : AffineWireTree.Solves t3162 goal := AffineWireTree.combine t3162 l3162 goal solve3163 solve3164
theorem solve3161 : AffineWireTree.Solves t3161 goal := AffineWireTree.combine t3161 l3161 goal solve3162 solve3165
theorem solve3160 : AffineWireTree.Solves t3160 goal := AffineWireTree.combine t3160 l3160 goal solve3161 solve3170
theorem solve3159 : AffineWireTree.Solves t3159 goal := AffineWireTree.combine t3159 l3159 goal solve3160 solve3171
theorem solve3158 : AffineWireTree.Solves t3158 goal := AffineWireTree.combine t3158 l3158 goal solve3159 solve3172
theorem solve3157 : AffineWireTree.Solves t3157 goal := N3157.conclusion
theorem solve3156 : AffineWireTree.Solves t3156 goal := N3156.conclusion
theorem solve3155 : AffineWireTree.Solves t3155 goal := AffineWireTree.combine t3155 l3155 goal solve3156 solve3157
theorem solve3154 : AffineWireTree.Solves t3154 goal := N3154.conclusion
theorem solve3153 : AffineWireTree.Solves t3153 goal := N3153.conclusion
theorem solve3152 : AffineWireTree.Solves t3152 goal := AffineWireTree.combine t3152 l3152 goal solve3153 solve3154
theorem solve3151 : AffineWireTree.Solves t3151 goal := N3151.conclusion
theorem solve3150 : AffineWireTree.Solves t3150 goal := AffineWireTree.combine t3150 l3150 goal solve3151 solve3152
theorem solve3149 : AffineWireTree.Solves t3149 goal := N3149.conclusion
theorem solve3148 : AffineWireTree.Solves t3148 goal := AffineWireTree.combine t3148 l3148 goal solve3149 solve3150
theorem solve3147 : AffineWireTree.Solves t3147 goal := N3147.conclusion
theorem solve3146 : AffineWireTree.Solves t3146 goal := N3146.conclusion
theorem solve3145 : AffineWireTree.Solves t3145 goal := N3145.conclusion
theorem solve3144 : AffineWireTree.Solves t3144 goal := AffineWireTree.combine t3144 l3144 goal solve3145 solve3146
theorem solve3143 : AffineWireTree.Solves t3143 goal := AffineWireTree.combine t3143 l3143 goal solve3144 solve3147
theorem solve3142 : AffineWireTree.Solves t3142 goal := AffineWireTree.combine t3142 l3142 goal solve3143 solve3148
theorem solve3141 : AffineWireTree.Solves t3141 goal := AffineWireTree.combine t3141 l3141 goal solve3142 solve3155
theorem solve3140 : AffineWireTree.Solves t3140 goal := AffineWireTree.combine t3140 l3140 goal solve3141 solve3158
theorem solve3139 : AffineWireTree.Solves t3139 goal := AffineWireTree.combine t3139 l3139 goal solve3140 solve3179
theorem solve3138 : AffineWireTree.Solves t3138 goal := N3138.conclusion
theorem solve3137 : AffineWireTree.Solves t3137 goal := N3137.conclusion
theorem solve3136 : AffineWireTree.Solves t3136 goal := AffineWireTree.combine t3136 l3136 goal solve3137 solve3138
theorem solve3135 : AffineWireTree.Solves t3135 goal := N3135.conclusion
theorem solve3134 : AffineWireTree.Solves t3134 goal := N3134.conclusion
theorem solve3133 : AffineWireTree.Solves t3133 goal := AffineWireTree.combine t3133 l3133 goal solve3134 solve3135
theorem solve3132 : AffineWireTree.Solves t3132 goal := N3132.conclusion
theorem solve3131 : AffineWireTree.Solves t3131 goal := N3131.conclusion
theorem solve3130 : AffineWireTree.Solves t3130 goal := N3130.conclusion
theorem solve3129 : AffineWireTree.Solves t3129 goal := AffineWireTree.combine t3129 l3129 goal solve3130 solve3131
theorem solve3128 : AffineWireTree.Solves t3128 goal := N3128.conclusion
theorem solve3127 : AffineWireTree.Solves t3127 goal := AffineWireTree.combine t3127 l3127 goal solve3128 solve3129
theorem solve3126 : AffineWireTree.Solves t3126 goal := N3126.conclusion
theorem solve3125 : AffineWireTree.Solves t3125 goal := AffineWireTree.combine t3125 l3125 goal solve3126 solve3127
theorem solve3124 : AffineWireTree.Solves t3124 goal := AffineWireTree.combine t3124 l3124 goal solve3125 solve3132
theorem solve3123 : AffineWireTree.Solves t3123 goal := AffineWireTree.combine t3123 l3123 goal solve3124 solve3133
theorem solve3122 : AffineWireTree.Solves t3122 goal := AffineWireTree.combine t3122 l3122 goal solve3123 solve3136
theorem solve3121 : AffineWireTree.Solves t3121 goal := AffineWireTree.combine t3121 l3121 goal solve3122 solve3139
theorem solve3120 : AffineWireTree.Solves t3120 goal := AffineWireTree.combine t3120 l3120 goal solve3121 solve3190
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have v3095 : Valid t3095 x := by
      refine push_valid 38 t3094 ⟨l3094, false⟩ x v3094 ?_
      change 0 ≤ evalLinear l3094 x
      rw [e3094]
      exact hpos 2651 (by decide)
    have e3095 : evalLinear l3095 x = signedMass w 3271 := eval_mask w 3271 l3095 (by decide +kernel)
    have v3096 : Valid t3096 x := by
      refine push_valid 38 t3095 ⟨l3095, false⟩ x v3095 ?_
      change 0 ≤ evalLinear l3095 x
      rw [e3095]
      exact hpos 3271 (by decide)
    have e3096 : evalLinear l3096 x = signedMass w 5263 := eval_mask w 5263 l3096 (by decide +kernel)
    have v3120 : Valid t3120 x := by
      refine push_valid 38 t3096 ⟨negLinear l3096, true⟩ x v3096 ?_
      change 0 < evalLinear (negLinear l3096) x
      rw [evalLinear_neg, e3096]
      exact neg_pos.mpr (hneg 5263 (by decide))
    exact solve3120 x (fun j => hw.nonneg _) (weights_mass w hw) v3120
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
