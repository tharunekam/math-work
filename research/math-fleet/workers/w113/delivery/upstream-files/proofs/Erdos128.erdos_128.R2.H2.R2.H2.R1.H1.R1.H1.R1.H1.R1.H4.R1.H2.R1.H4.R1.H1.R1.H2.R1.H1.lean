import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
def t7444 := AffineClosure.positive t7443 l7443
def l7444 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7480 := AffineClosure.negative t7444 l7444
def l7480 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t7481 := AffineClosure.positive t7480 l7480
def l7481 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t7482 := AffineClosure.positive t7481 l7481
def l7482 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7483 := AffineClosure.positive t7482 l7482
def l7483 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7484 := AffineClosure.positive t7483 l7483
def l7484 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7485 := AffineClosure.positive t7484 l7484
def t7486 := AffineClosure.negative t7484 l7484
def l7486 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7487 := AffineClosure.positive t7486 l7486
def l7487 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7488 := AffineClosure.positive t7487 l7487
def t7489 := AffineClosure.negative t7487 l7487
def t7490 := AffineClosure.negative t7486 l7486
def t7491 := AffineClosure.negative t7483 l7483
def t7492 := AffineClosure.negative t7482 l7482
def l7492 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7493 := AffineClosure.positive t7492 l7492
def l7493 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7494 := AffineClosure.positive t7493 l7493
def t7495 := AffineClosure.negative t7493 l7493
def t7496 := AffineClosure.negative t7492 l7492
def t7497 := AffineClosure.negative t7481 l7481
def l7497 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t7498 := AffineClosure.positive t7497 l7497
def t7499 := AffineClosure.negative t7497 l7497
def l7499 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7500 := AffineClosure.positive t7499 l7499
def l7500 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t7501 := AffineClosure.positive t7500 l7500
def l7501 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7502 := AffineClosure.positive t7501 l7501
def l7502 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7503 := AffineClosure.positive t7502 l7502
def t7504 := AffineClosure.negative t7502 l7502
def l7504 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7505 := AffineClosure.positive t7504 l7504
def t7506 := AffineClosure.negative t7504 l7504
def l7506 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t7507 := AffineClosure.positive t7506 l7506
def t7508 := AffineClosure.negative t7506 l7506
def t7509 := AffineClosure.negative t7501 l7501
def t7510 := AffineClosure.negative t7500 l7500
def l7510 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7511 := AffineClosure.positive t7510 l7510
def l7511 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7512 := AffineClosure.positive t7511 l7511
def t7513 := AffineClosure.negative t7511 l7511
def l7513 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7514 := AffineClosure.positive t7513 l7513
def l7514 : Linear 13 := ![-1,-1,1,-1,-1,1,1,-1,1,-1,-1,1,-1]
def t7515 := AffineClosure.positive t7514 l7514
def t7516 := AffineClosure.negative t7514 l7514
def t7517 := AffineClosure.negative t7513 l7513
def l7517 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t7518 := AffineClosure.positive t7517 l7517
def t7519 := AffineClosure.negative t7517 l7517
def l7519 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7520 := AffineClosure.positive t7519 l7519
def t7521 := AffineClosure.negative t7519 l7519
def t7522 := AffineClosure.negative t7510 l7510
def t7523 := AffineClosure.negative t7499 l7499
def l7523 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7524 := AffineClosure.positive t7523 l7523
def l7524 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7525 := AffineClosure.positive t7524 l7524
def l7525 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t7526 := AffineClosure.positive t7525 l7525
def t7527 := AffineClosure.negative t7525 l7525
def t7528 := AffineClosure.negative t7524 l7524
def l7528 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,1,-1,-1,1,-1]
def t7529 := AffineClosure.positive t7528 l7528
def l7529 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7530 := AffineClosure.positive t7529 l7529
def l7530 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t7531 := AffineClosure.positive t7530 l7530
def l7531 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7532 := AffineClosure.positive t7531 l7531
def t7533 := AffineClosure.negative t7531 l7531
def l7533 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t7534 := AffineClosure.positive t7533 l7533
def t7535 := AffineClosure.negative t7533 l7533
def t7536 := AffineClosure.negative t7530 l7530
def t7537 := AffineClosure.negative t7529 l7529
def t7538 := AffineClosure.negative t7528 l7528
def l7538 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7539 := AffineClosure.positive t7538 l7538
def t7540 := AffineClosure.negative t7538 l7538
def t7541 := AffineClosure.negative t7523 l7523
def l7541 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,-1,-1,-1,1]
def t7542 := AffineClosure.positive t7541 l7541
def l7542 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7543 := AffineClosure.positive t7542 l7542
def t7544 := AffineClosure.negative t7542 l7542
def l7544 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7545 := AffineClosure.positive t7544 l7544
def t7546 := AffineClosure.negative t7544 l7544
def t7547 := AffineClosure.negative t7541 l7541
end W113Vega13.C00

namespace W113Vega13.C00.N7485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,83140,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fc4f,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,10136,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0x4ecfd,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,10966,0x120111100,[.raw 2 0x3fdf55f 12 0x1340224020306012c020c04]⟩,⟨2,0x31133,0x110101020001,[.raw 2 0x35ddffd 12 0x136020134020c0203020108]⟩,⟨2,10401,0x110101021001,[.raw 2 0x35ddf7d 12 0x1360203040134020c020106]⟩,⟨2,0x1ae70,0x110101201110,[.raw 2 0x35ddf57 12 0x133012e012c020108012d02]⟩,⟨2,2767,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,26469,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,78426,0x1001010121110,[.raw 2 0x1f77757 12 0x134020c0203020108013602]⟩,⟨2,13552,0x1011010120100,[.raw 2 0x1d777df 10 0x134020c020a06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7485.length) := [(2303,0,0),(4625,0,1),(4541,0,2),(4240,0,3),(4013,0,4),(4325,0,5),(4656,0,6),(3993,0,7),(3982,0,8),(4048,0,9),(4513,0,10),(4200,0,11),(4285,0,12),(2274,1,1),(4367,1,2),(4157,1,3),(4404,1,4),(5179,1,5),(5368,1,6),(3302,1,7),(3854,1,8),(3742,1,9),(4578,1,10),(3558,1,11),(4195,1,12),(0x103bad,1,55),(2124,2,2),(4280,2,3),(4377,2,4),(4856,2,5),(5265,2,6),(3601,2,7),(4084,2,8),(3773,2,9),(4723,2,10),(3667,2,11),(4252,2,12),(2335,3,3),(4155,3,4),(4068,3,5),(4255,3,6),(4615,3,7),(4322,3,8),(4378,3,9),(4493,3,10),(4331,3,11),(0xe21320,3,12),(0x52ca49,3,36),(17194,3,39),(68561,3,42),(0x3ac19d,3,44),(0xe4702,3,45),(0x24e6c6,3,46),(0xc5e22,3,49),(0x2f70d3,3,50),(0x4111e8,3,55),(2068,4,4),(4134,4,5),(3510,4,6),(4676,4,7),(4320,4,8),(4625,4,9),(3794,4,10),(4756,4,11),(4351,4,12),(2500,5,5),(3504,5,6),(3731,5,7),(3771,5,8),(4535,5,9),(3049,5,10),(4642,5,11),(4104,5,12),(1640,6,6),(4508,6,7),(3941,6,8),(4465,6,9),(3720,6,10),(5236,6,11),(4299,6,12),(2503,7,7),(4893,7,8),(4259,7,9),(4972,7,10),(3996,7,11),(4401,7,12),(2370,8,8),(4466,8,9),(4379,8,10),(4541,8,11),(4404,8,12),(2284,9,9),(4439,9,10),(4033,9,11),(4175,9,12),(2227,10,10),(4962,10,11),(4419,10,12),(0x20dbd,10,46),(0x227735,10,55),(1802,11,11),(4235,11,12),(2165,12,12),(21748,12,20),(0x3bf8e,12,23),(0x27292,12,24),(0x5648b,12,36),(11594,12,40),(0x1b9476,12,47),(0x23caf,12,51),(0x314e7,12,55),(0x8172e,13,55),(71549,14,20),(23699,14,22),(28714,14,39),(0x24704,15,46),(5575,17,20),(17523,17,22),(835,17,39),(0x46341,18,49),(0x420db,20,35),(87316,20,47),(0x46831,20,51),(0x44984,20,52),(0x5b3ed,22,46),(0x95dc9,22,49),(0x5cb4c,22,51),(0x2a9bd,22,52),(0x7046a,23,46),(0x6a41e,24,35),(23927,24,39),(21308,24,46),(0x5ceec,25,51),(0x8ee21,29,36),(37748,29,39),(0x23259,29,44),(0x251a7,29,45),(51689,29,47),(47677,29,48),(0x93c38,29,54),(61409,29,55),(93355,31,46),(0x3369d,32,36),(0x68b5b,32,46),(23521,33,39),(0x68514,33,46),(0x622cd,36,46),(42568,36,51),(0x30d698,36,52),(0x1ca07,39,49),(0x20eb2,39,51),(45994,39,52),(8210,39,55),(0x23582,44,49),(0x35751,44,51),(0x1fed94,45,51),(0x10bc93,45,52),(0x6cf15,46,46),(0x1dc698,46,51),(0x19ed5,48,53),(0x122825,49,55),(0x33ece0,51,55),(0x18ef7b,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38335,![2,4,3,0,-1,2,-1,-3,-2,-1,-3,1,0]),(776,![15,40,28,-5,-14,19,-7,-25,-25,-6,-25,6,-4]),(1625,![18,16,22,16,-20,-40,-1,26,-3,-26,21,5,10]),(4110,![5,0,-7,40,-2,1,-13,10,-17,28,-4,1,-13]),(701,![10,40,34,0,-23,-15,-40,6,-16,7,-31,30,0]),(1182,![20,12,14,0,-28,-27,32,-10,-8,0,40,7,0])]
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
theorem conclusion : AffineWireTree.Solves t7485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7485

namespace W113Vega13.C00.N7488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2c185,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013902]⟩,⟨2,0x277b0,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,29076,0x110101020110,[.raw 2 0x35ddfd7 12 0x1390133013106012d020304]⟩,⟨2,0x33709,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,40830,0x1021010100110,[.raw 2 0x1f777d7 10 0x1370201040136020304]⟩,⟨2,11218,0x1021010101110,[.raw 2 0x1f77757 10 0x1370203020106013602]⟩,⟨2,6538,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,63545,0x120101010001,[.raw 2 0x37dddfd 10 0x1360201370203020106]⟩,⟨2,67441,0x110101020001,[.raw 2 0x35ddffd 12 0x136020134020c0203020108]⟩,⟨2,20903,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d02030401390133013106]⟩,⟨2,17770,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013502]⟩,⟨2,22204,0x1001010121100,[.raw 2 0x1f7775f 12 0x134020c0203060136020104]⟩,⟨2,59517,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,63161,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,4227,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,33465,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,7082,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7488.length) := [(9888,0,0),(19640,0,1),(19531,0,2),(19783,0,3),(19849,0,4),(19807,0,5),(20074,0,6),(20066,0,7),(19977,0,8),(19804,0,9),(19880,0,10),(19652,0,11),(19695,0,12),(10104,1,1),(19623,1,2),(19846,1,3),(19877,1,4),(20217,1,5),(19926,1,6),(19938,1,7),(20041,1,8),(19700,1,9),(20082,1,10),(19326,1,11),(19073,1,12),(75872,1,39),(0x2c0e34,1,43),(0x10ccc9,1,48),(0x131e93,1,52),(9255,2,2),(19799,2,3),(19858,2,4),(20341,2,5),(20617,2,6),(20571,2,7),(20535,2,8),(19531,2,9),(20457,2,10),(18997,2,11),(18582,2,12),(0x1e97d,2,39),(9921,3,3),(19772,3,4),(19865,3,5),(19889,3,6),(19792,3,7),(19887,3,8),(19887,3,9),(19867,3,10),(19859,3,11),(19857,3,12),(7656,3,15),(0x433dc,3,16),(27414,3,17),(0xab826,3,18),(0x6894a,3,20),(0x64d08,3,27),(5759,3,28),(0x104f9a,3,33),(30885,3,40),(0x233fad,3,47),(0x16c257,3,56),(9931,4,4),(19915,4,5),(19699,4,6),(19883,4,7),(19713,4,8),(19845,4,9),(19729,4,10),(19733,4,11),(19854,4,12),(10132,5,5),(18963,5,6),(19578,5,7),(19390,5,8),(19934,5,9),(19393,5,10),(20011,5,11),(20075,5,12),(10070,6,6),(19198,6,7),(19811,6,8),(19982,6,9),(19890,6,10),(20246,6,11),(20383,6,12),(9662,7,7),(19350,7,8),(20004,7,9),(19396,7,10),(20472,7,11),(20631,7,12),(9854,8,8),(19966,8,9),(19765,8,10),(20149,8,11),(20266,8,12),(9871,9,9),(19950,9,10),(19656,9,11),(19612,9,12),(9919,10,10),(20072,10,11),(20137,10,12),(9796,11,11),(19507,11,12),(9678,12,12),(0x866fb,12,36),(53052,12,39),(0x1f5e20,12,48),(0x6bc67,12,49),(0x54c50,12,51),(3618,17,39),(0x39872,18,51),(0x26f6b,18,55),(91951,19,51),(20021,20,39),(48988,20,43),(2903,22,39),(0x5f5db,22,48),(0x2bb9a,22,51),(0xa2b9b,24,35),(0x63ff0,24,46),(64806,25,35),(12734,25,43),(0x6184d,25,46),(27862,25,47),(0x1b2e6,25,52),(33863,25,54),(1194,26,39),(0x19022,29,29),(0x7d4d8,29,49),(0x3d570,29,51),(0x28d31,29,54),(0x1a20e,29,57),(8035,33,39),(0x29dca8,35,36),(0x411b9,35,43),(0x81020,35,45),(0xc8c62,36,43),(0x20a23,36,46),(0x38e5f5,36,51),(0x1b9e8d,36,55),(0xd294f,36,57),(675,39,43),(26708,39,51),(17788,39,55),(0x93ab0,43,46),(70360,44,51),(0xbeeb5,46,46),(0x2ad3b,46,50),(0x4e956,46,51),(0x95178,46,52),(0x113582,46,56),(0x72aad,48,48),(0xa81ad,48,51),(0x22366,48,53),(0x26667,49,53),(0x1a2582,49,56),(4441,51,56),(0xf5cb3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(662,![8,13,40,0,-1,-15,-19,-26,-17,9,-14,21,30]),(21754,![4,-1,2,0,-4,1,-1,1,-1,-3,2,-4,2]),(336,![1,40,22,0,3,-5,13,-24,10,-1,16,-22,-34]),(141,![10,-18,0,0,-4,-40,38,-8,14,1,15,8,11])]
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
theorem conclusion : AffineWireTree.Solves t7488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7488

namespace W113Vega13.C00.N7489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x39c9b08ffe59f10c9c6a,0x1021010100110,[.raw 2 0x1f777d7 10 0x1370201040136020304]⟩,⟨2,0x5f7e6196f152c42ff10,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x174345286b6051022bb88,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe5869ede99fbc500dfd0,0x1000120101100,[.raw 2 0x1fdf75f 27 0x1390228340f30192c01280a210a1e101d041a06191a0d3c036917]⟩,⟨2,0xf80b68d7aeaaf67888c4,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x99718eaa0af4ce90afc6,0x1021010100100,[.raw 2 0x1f777df 10 0x1370201360203020106]⟩,⟨2,0x1501111ce0d5c280db5a,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x1a28a785855251257b8a,0x1001010121110,[.raw 2 0x1f77757 12 0x134020c0203020108013602]⟩,⟨2,0xc20b32c6e1f1593f5b44,0x120101010001,[.raw 2 0x37dddfd 10 0x1360201370203020106]⟩,⟨2,0x744840b45501c1ade692,0x110201010001,[.raw 2 0x35fddfd 10 0x1360201390209020106]⟩,⟨2,0xc2b0a70e21c4f56a1620,0x1001010120100,[.raw 2 0x1f777df 12 0x134020c0401360203020106]⟩,⟨2,0x2c39ae5d88684c9c1acc,0x1001010121100,[.raw 2 0x1f7775f 12 0x134020c0203060136020104]⟩,⟨2,0x126bc9eb51f8fcba2fbe,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x23fb95aca1349587ab3c,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013502]⟩,⟨2,0x90d952043dd830ed86c0,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x84ff1c3bbe27d1edf1a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x14f14e4e2d6e82c510aa,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020404]⟩,⟨2,0x132d08626211fd2695d2,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401330131012d06]⟩,⟨2,0xbc9f4e24591929bdc238,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7489.length) := [(0x2483c48ca68982829a00,1,17),(0x2b9657903d95d51df31a,1,39),(0x1db9e29322fed87c7e70c,3,13),(0x26d948d54e8abbddd3fa,3,38),(0x7b64994595edfed00656,3,40),(0xa3cda2061715c8d841e,3,41),(0x20c415199ce507606dae,3,42),(0x34da6aa6ccd62dda9b5c,9,39),(0x4bf8832532457359e2c94,12,14),(0xeac3aa576890dfe62290,12,26),(0x53844c545277d4283734,13,14),(0x5cd0b23fd99e6cc6c72c,13,18),(0x2e737a28af60b99036ba,14,39),(0x267413ede7e2ead6122c8,14,48),(0x207b358a312aa39b913c,14,57),(0x1c865b6139b6ceb684d8,16,17),(0xb0188a46c951bcc2904,16,26),(0x17bfe50215215c874940c,16,43),(0x20b23eefe35c3dfda5f06,16,51),(0xd28ebb128a40c14fee56,16,56),(0x1254a9a6857bb7289bea,17,48),(0xde7fb825d7a212aa5e2e,18,55),(0x49e56afe592d31ee1ac4,19,43),(0x1407de1060bb2057f92f2,19,51),(0x1df70947f37fc151d3b8,19,52),(0x23471864263415caba56,20,39),(0x598d808a90c4a037f0e,20,43),(0xbf34f4b009aeeedb6d3a,20,46),(0x3ae6cbdc548139104dfce,21,57),(0x2fcc91243ded9e17fbbc,22,35),(0x7b18dea587ad5ea926c,22,46),(0x2823671f7cc63b9f51d5c,22,48),(0x1786386bffbd1badf030,24,39),(0x234f8e4dffaa4fb8767fe,24,46),(0x288c2f53d4e1aac1772a4,24,57),(0x3bd9aa2c3fdae2a23774,25,25),(0x10edd7daa1733dd1bf1d8,25,29),(0x29e592aa8da5fa68f7bce,25,51),(0x36c48e613e8607b794d18,25,52),(0x10b1877d924b81d641828,25,55),(0x450daf4916809be30ba48,26,35),(0xb9837592d393570d304,26,39),(0xc1acdd7c627df2bb05bc,26,43),(0x1ff78bf15a3de508da60,29,29),(0xa8c5b0705a6be5ff9d2c,29,32),(0x1db58c963a5caf5d4c98,29,39),(0xc733c14f4071ce09bd2a,30,51),(0x1f6eb3f5a6d84d610aa4,31,51),(0x9cdf6158d026f5e1fdc,31,56),(0x27912ebd5f93dca9c166,31,57),(0x2bbaa557f2d835499b384,32,46),(0x176c2964e24c293113872,32,56),(0x2f100edda7635dccfb12,33,46),(0x9e9f2240f8eaa8bde49e,33,48),(0x19ebbfa1d2ead618181d8,33,53),(0x2485027f18b7546d0620e,33,57),(0x45d30098ba351b16c440,35,42),(0x86fc1e3ec93117966fd,38,57),(0x1d9ac7c5d9436a6f0721,39,51),(0x1ebf31bd0165d563f70f,39,52),(0x187aec33fd4dd587dcef,39,53),(0x32a9cca2a27653d6454f,39,57),(0x54dd07b5f61043d4d3a,40,55),(0x1c48a5dbe7acb1fbb743,41,52),(0x235f88bf2df29efb4184,42,46),(0x120f5473964a8d5b784d,42,52),(0x1817fdcf862c2eadf662c,43,43),(0x786f957374581c9173b2,43,46),(0x1481c76cffb711c13d95b,45,55),(0x9fc699480acb93f50d37,46,46),(0xc4490a2b1eb669caef87,46,52),(0xb43d3a93d85b6c1008aa,49,56),(0x53122f5d36154c1d1e95a,52,57)]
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
theorem conclusion : AffineWireTree.Solves t7489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7489

namespace W113Vega13.C00.N7490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6cb3ccd748eab64,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0x28b3dc9490617642,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa888759123cf536,0x1021010101110,[.raw 2 0x1f77757 12 0x13801370135020308013602]⟩,⟨2,0x51df958a2ba059e,0x1001010121110,[.raw 2 0x1f77757 23 0xf3805340533052b0221021a0214040e1e031413013602]⟩,⟨2,0x18d8a37851a61d8e,0x1021010100110,[.raw 2 0x1f777d7 12 0x13801370135060136020304]⟩,⟨2,0x5335681aeb6b98a,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013502]⟩,⟨2,0x23f6cdb529df158,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x1e12eb7c9875a130,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x271a35a806087a0,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x28ea72f05238f668,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0xe1bb7a01e6900e,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602030401380137013506]⟩,⟨2,0x888cb25d1120448,0x1001010120100,[.raw 2 0x1f777df 14 0x134020c04013801360135020308]⟩,⟨2,0x2796f42dfde317a,0x1001010121100,[.raw 2 0x1f7775f 14 0x134020c02030601380136013506]⟩,⟨2,0xd12733c2a15b76,0x110101020001,[.raw 2 0x35ddffd 23 0x136020f3805340533052b0221021a0214040e1e031413]⟩,⟨2,0x8252b06c237fdf0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x19688eaa964b4140,0x120101010001,[.raw 2 0x37dddfd 12 0x13602013801370135020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7490.length) := [(0x9da5ff4714328248,3,20),(0x636a89dd3fe16e7c,3,24),(0xc4b2127a1d4d85c,3,40),(0x486051408033274,3,42),(0x11822599e7f94c462,3,47),(0x2b4b9ba81c4ee220,3,54),(0x1dc43b06e5f538a,9,39),(0xda583cfbb7d67cc0,12,14),(0x1b083dc6acb0df50,12,19),(0x57ebe340f12815b4,12,26),(0xe668312308a3e368,12,43),(0xcfcc1199d2e9d63e,12,48),(0x1dfc89378bba22e4,13,56),(0x4cf4ea62096ba32,14,39),(0x5e8bf40355644e70,14,53),(0x1337e825b983755e,14,56),(0xff64cd415b724c4,16,51),(0x51569a2c01030ff6,17,46),(0x12958f8ef5f3b824,17,53),(0x57869f4bb736051c,17,56),(0x4e9e3651975e5dc4,18,35),(0x21a35d58783f402e,18,51),(0x1c22f72e371192c0,19,48),(0x12b8464fb19a02b0,19,51),(0x287e71810931a0ae,19,56),(0x6108fa6f97ace02,20,39),(0x1c4397183a6db296,20,48),(0x16c7b4190309acc8,20,51),(0xc10a2310f15e2f4,22,46),(0x4eb25fb986bd214e,22,48),(0x640226fefdf8a28,22,51),(0x482eda08d1e6294c,23,54),(0x30fb17489ecadd00,24,35),(0x5bc17d4ec1c5ea0,24,39),(0x12a71507931c44a4,24,54),(0x610074c1fe03a390,25,52),(0x52b3fa5464852712,25,55),(0x2863ba463669584e,26,46),(0x84f85874f3ae482,26,48),(0x28b6aa0c9034724c,26,56),(0x3bbac26fe29f306,29,39),(0x14151109334257ae,29,43),(0x32e14bc2e8c5e9b8,29,47),(0x47ba992a83998fba,29,54),(0x1506e93a1217e020,29,56),(0x30a117a6459f75c0,31,36),(0x575144d87faa39a4,32,36),(0x3cec5fd19e6c14f4,33,36),(0xcee5e76b82fb9de,33,43),(0x3ab6ce1c7fe41d70,35,46),(0x971f0166e2989bc,35,50),(0x18c5cfc1aef44f2,36,38),(0x1815baac383741d9e,36,51),(0xd2c4b019642a44da,36,52),(0x64f258394bff13f4,36,54),(0x13e699fa1ba200036,36,55),(0x4b31ac054eb02,39,39),(0x81832b2a35487a8,39,50),(0x68097d96ced6aa2,39,51),(0x4e713e64b65e1eb,39,52),(0x4209f5dfdf7f1b5,39,53),(0xa44b57a9d221ac,39,55),(0x21993cff7aeb4a3,43,51),(0x8bdea1bedf3be5f7,43,53),(0x899bda1ca3ba9ff9,45,55),(0x2d64806c260432cf,45,56),(0x6d20087adc815014,46,46),(0x4cacc0fc612d5b37,46,51),(0xd492a20eced4bd31,46,52),(0x7a764a0f7dd7dce2,46,55),(0x5710ccddb1ae97,47,56),(0x98e0c63b2a49bb0,49,49),(0x2e4cdd3c1347a3a9,49,53),(0x10c78528e4e24a748,50,56),(0x345bac4205dc31e6,55,56)]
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
theorem conclusion : AffineWireTree.Solves t7490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7490

namespace W113Vega13.C00.N7491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x468d21c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x136012f012b06012c02]⟩,⟨2,0x29c30e0,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x65b08f3,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020136012f012c06]⟩,⟨2,0x9b82df9,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x88a0959,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0x3b11426,0x1001010201110,[.raw 2 0x1f77f57 27 0x13602053405320f30142f192e052c1e240620021d081c0e192d17]⟩,⟨2,0x917a555,0x1001010101210,[.raw 2 0x1f77777 10 0x1360201350134012f06]⟩,⟨2,0x466b475,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012f06013602]⟩,⟨2,0x1999115,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013502]⟩,⟨2,0x3afa3fb,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x116c023,0x1010120100,[.raw 2 0x3f777df 10 0x13402012f0203020106]⟩,⟨2,0x630dde,0x110120000110,[.raw 2 0x35dffd7 10 0x13102012d0206020306]⟩,⟨2,0x8fa1ff,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0x923e74,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0x2e4354a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7491.length) := [(0xc0372,0,0),(0x1809bd,0,1),(0x180991,0,2),(0x1809ec,0,3),(0x180df7,0,4),(0x180b98,0,5),(0x180780,0,6),(0x18085a,0,7),(0x180aca,0,8),(0x180c8e,0,9),(0x180913,0,10),(0x180a35,0,11),(0x180d45,0,12),(0xc0444,1,1),(0x1809c2,1,2),(0x180a5d,1,3),(0x180b4c,1,4),(0x180bcb,1,5),(0x180869,1,6),(0x180943,1,7),(0x1808cb,1,8),(0x180b45,1,9),(0x180a74,1,10),(0x180a3e,1,11),(0x180c7a,1,12),(0xc04fe,2,2),(0x180a23,2,3),(0x180b84,2,4),(0x180acc,2,5),(0x180943,2,6),(0x18099f,2,7),(0x1809f5,2,8),(0x180a82,2,9),(0x1809a2,2,10),(0x180a08,2,11),(0x180aea,2,12),(0xc0523,3,3),(0x1809e6,3,4),(0x180a4e,3,5),(0x180a40,3,6),(0x180a38,3,7),(0x180a29,3,8),(0x180a37,3,9),(0x180a35,3,10),(0x180a43,3,11),(0x1b0f5668,3,12),(0x75696d0,3,23),(0x31252372,3,24),(0x1007c1ca,3,26),(0x3752c0eb,3,31),(0x14619896a,3,36),(0x3825a2e,3,40),(0x564b240,3,43),(0x847aac10,3,47),(0x3a934d5d,3,48),(0xcb7755b7,3,51),(0xc031b,4,4),(0x18091e,4,5),(0x180dc7,4,6),(0x180afb,4,7),(0x180823,4,8),(0x18088c,4,9),(0x180b2c,4,10),(0x180ad2,4,11),(0x1806c0,4,12),(0xc0479,5,5),(0x180c66,5,6),(0x180a7d,5,7),(0x180b0c,5,8),(0x18082d,5,9),(0x18095f,5,10),(0x180a2d,5,11),(0x1806ea,5,12),(0xc0389,6,6),(0x180838,6,7),(0x1809da,6,8),(0x180c66,6,9),(0x18095d,6,10),(0x180a3b,6,11),(0x180dd9,6,12),(0xc053e,7,7),(0x180aa6,7,8),(0x180bbf,7,9),(0x180ae5,7,10),(0x180a3f,7,11),(0x180cc3,7,12),(0xc03a6,8,8),(0x180bcc,8,9),(0x180c63,8,10),(0x180b15,8,11),(0x180c97,8,12),(0xc03ca,9,9),(0x180a03,9,10),(0x18097d,9,11),(0x18068a,9,12),(0xc04f2,10,10),(0x18096c,10,11),(0x180a3c,10,12),(0xec0268e,10,18),(0xc04c7,11,11),(0x180966,11,12),(0xc0260,12,12),(0x103c6620,12,48),(0x7257576b,12,51),(0x160d9de2,12,52),(0x2780d60d,14,36),(0x92dc0b,14,39),(0xba5c142,17,46),(0x39198d5,18,46),(0x41ccb79,18,51),(0x301982,20,39),(0x8204172,20,49),(0x98c7627,22,46),(0xcd9db16,23,47),(0x21927c4f,24,35),(0x1a06598c,24,36),(0xf4ff9f,24,39),(0x17548f3c,24,46),(0x5b14e55,25,47),(0x15cdada9,25,51),(0x15ba0cb5,25,52),(0x1730cc53,26,46),(0x1f5db7e3,29,36),(0x110e161,29,39),(0xc815a,29,40),(0x85670b7,29,43),(0x55ff794,29,48),(0x1f5f5cda,29,51),(0x12659a9,29,52),(0x253c7ce,30,47),(0x26867426,31,46),(0x3f21edd,31,47),(0x12ab2388,32,46),(0x9c3a63a,32,47),(0x1a2be07c,33,47),(0x2493a624,35,46),(0x70c6ff1a,35,47),(0x30458147,36,46),(0x110f32a92,36,47),(0x101c6f359,36,51),(0x14a7df4a6,36,52),(0x547342,39,48),(0x308ff8,39,49),(0x508436,39,51),(0xeb0745,39,52),(0xdb2311,39,53),(0x31fe338,43,47),(0x23cb294f,44,51),(0x1d71c8d1,44,53),(0x1e7e9d37,46,46),(0x5556dd7c,46,51),(0x5fd2225,46,52),(0x20b56115,48,54),(0x50412c0,49,49),(0x5f432734,49,53),(0x12caf30a,49,54),(0x598b883d,51,54),(0x1574c501,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x190b7,![17,-35,-1,-1,-1,29,-18,-8,-40,11,10,-2,28]),(0x3cb8291,![1,-1,-1,0,-3,1,4,2,1,-1,1,-2,-3]),(0x464b024,![3,4,4,0,-3,-2,0,0,-2,-4,1,0,2]),(81988,![32,-3,8,0,21,25,20,-38,-28,-22,-35,0,-40]),(0x4e38c4a,![1,-4,-3,0,2,2,-2,1,0,2,0,-2,-1]),(0x9a41a,![11,-9,1,0,-22,10,7,-8,-40,18,21,20,14]),(0x93d57,![34,11,9,0,-30,-14,31,12,-3,-26,2,-2,-40]),(0x94af6,![8,-14,-8,0,40,18,-4,-15,19,-17,-40,-25,-33])]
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
theorem conclusion : AffineWireTree.Solves t7491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7491

namespace W113Vega13.C00.N7494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9fbf35cf437748a1e,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1360133012c06013002]⟩,⟨2,0x8be4065a0175dfbc,0x1001101111200,[.raw 2 0x1f5d57f 8 0x133020904013002]⟩,⟨2,0x720756301ee917ee2,0x1001010120100,[.raw 2 0x1f777df 25 0xf3505340a330a30021d021802160211020e14130137020104]⟩,⟨2,0xaf1e2a0905dd0c592,0x1001010120110,[.raw 2 0x1f777d7 25 0xf3505340a330a30021d021a02140211020e1e011415013702]⟩,⟨2,0x17c43a9a0b10357b14,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa9974a133bad871e,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201330131012c020308]⟩,⟨2,0x46e80b2004d5a0ea2,0x110101020111,[.raw 2 0x35ddfd5 19 0x5340531052f0621021502130f0d0135020304]⟩,⟨2,0x90ffc3981b1733ae8,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0xe1abd28ad2cc0b058,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x38cd5d676658a3bfc,0x110101021001,[.raw 2 0x35ddf7d 25 0x137020f3505340a330a30021d021a02140211020e1e011415]⟩,⟨2,0xe1aadb89e7cfd2a6,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e35053301270821021f021d0a170a031e11]⟩,⟨2,0x28ef52f47ef704120,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x1df76379179c91e40,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,0x22bc70ec29a0a666,0x1010121110,[.raw 2 0x3f77757 10 0x1340203020106012f02]⟩,⟨2,0x301305c939fd9768,0x110120001110,[.raw 2 0x35dff57 12 0x1310203040133012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7494.length) := [(0x55c9014f050c13ceac,1,14),(0x56b12c99e587bfb68,1,16),(0x33523feabc3af771b8,1,17),(0x6ea8f5c941dff6735c,1,26),(0x60d58851fad9654c3c,1,33),(0x4f7b1104a838c2a3d8,3,3),(0xd9d62962981747016c,3,12),(0x447d24c8cab8835b8,3,16),(0xa404a625769e25f9c0,3,47),(0x10bf6136fe904408526,3,53),(0x43f8df719c5fa4c368,3,54),(0x7e48d6ec4382c714b0,12,12),(0x10cb446cc4b346bb6c,12,13),(0x55ea2dec71c7ec6128,12,14),(0x203306437b152b19c,12,17),(0x142b72ddd634c73a54,12,26),(0x18a13daad9ad626410,12,33),(0x1dbd3a94e0449cd8,13,39),(0x5985f24465376c1a,14,39),(0x234a3d2744a94f27f6,14,48),(0x23215e9e9c9fbee9fc,17,46),(0x1068a6e2344e66aa42,19,46),(0x2903d5e6e78c57aaa,19,51),(0x5207abcdcf18af554,20,35),(0x2e037b394f046ae760,20,46),(0x17e9c058545a4e02a,20,53),(0x1bc721501868a4a30,21,25),(0x1908c05bdf78767c0,21,29),(0x25838ac4d7a8b90974,21,36),(0x476210f70a3bb428,21,39),(0x938f45bdd5bc27228,21,44),(0x1f4b4b6f7984bd966,21,46),(0xd23ef643b1bd17e4,22,29),(0xd48b3a04291263f0,23,39),(0x365a2973b80c680aa,23,46),(0x303466036c93ec66d4,23,53),(0x33f220053cd6dff94,24,39),(0x9a3cc5a8c236307f8,24,46),(0x1f4d2b9e9b6a7af76c,25,29),(0x485d8a547a50a3f8,25,31),(0x14bf35dc9270af9f54,25,46),(0x1ce38328ea80228a,25,49),(0x3627a05034b9192bf2,25,51),(0x1b7dc350d37bd29eba,25,52),(0x2b4e3ff9929d2ca19a,26,46),(0x3c02616126f5babd88,26,53),(0x297d3be770db12544,29,29),(0x36970930b452bcaf8,29,39),(0xc16b80af36658e186,29,44),(0x1b9aaa0be4ce766032,29,47),(0x59d31d96fc60018c2,29,50),(0x277caf2ade20e3302e,29,55),(0x1e673767bb4210af0,31,39),(0x8faed086c6740d4,31,51),(0x101fa4f9e05f3f43d8,31,53),(0x320613db194c477958,32,36),(0x36d9898ac8865df0a2,32,46),(0x1573d5875cd448f3e,33,39),(0x18097640f8dbbd3c18,33,46),(0x78b4cdeec4b6bab868,35,54),(0xaaec74567dd9ab5928,36,51),(0x5759ccbdd9b4a3d058,36,52),(0xd8bcc9a84bce77d,38,39),(0x26bd2128f0979ba04,39,51),(0x14edab856f8670b6,39,52),(0x247706454a583aaff,39,55),(0xcc40a0002083dc27,42,51),(0x71931022ceb4dea20,44,50),(0x32c697eb6f847ef5cf,44,51),(0x105012171d5d903dba,46,51),(0x2c324631e79ea09f9f,49,51),(0x6ab1dd448b4152caf,51,53),(0x56c53005d0ebd2e5e3,51,54),(0x62ba134fd29796435a,53,54),(0x9b6cb801bd0087c8df,54,55),(0x6c967209b45112159a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7494

namespace W113Vega13.C00.N7495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x21ee8635ead45fab64,0x1001101111200,[.raw 2 0x1f5d57f 8 0x133020904013002]⟩,⟨2,0xa967e6a054981a3ad0,0x1001010121000,[.raw 2 0x1f7777f 25 0x135020304193719340a330a30192f012a01292821041d5513]⟩,⟨2,0x2e6319ee6a4698dc72,0x1200100110100,[.raw 2 0x1fdf5df 12 0x137012f012b06012c020304]⟩,⟨2,0x443f0c99ef250e52fc,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201330131012c020308]⟩,⟨2,0x22f1f99e675a212942,0x1001010200110,[.raw 2 0x1f77fd7 21 0x137020535052f142414230221021f061c0a031411]⟩,⟨2,0x2ab6a1e82905d22eec,0x1001120110000,[.raw 2 0x1f5f5ff 35 0x4b3602ac354b32019631022903270196241e1d32181e1703a91501330130012c020308]⟩,⟨2,0x98576eeb5f6e5c84ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a21a05c0b4f32d032,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1360201330130012c06]⟩,⟨2,0x62cac28279d5864d38,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x65438423a234127538,0x110101200111,[.raw 2 0x35ddfd5 23 0x53305300a2e021f021d0219021502130a110135020304]⟩,⟨2,0x7bcb55c1e3117aeb50,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1360201330131012c06]⟩,⟨2,0xd9226a231abf05911a,0x2001010100110,[.raw 2 0x3f777d7 8 0x13702012f020304]⟩,⟨2,0x798df03c78aecbc338,0x2001010101110,[.raw 2 0x3f77757 8 0x137020304012f02]⟩,⟨2,0x1c8178e9e73cc2b4dc,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x28475c04a49a5625c,0x1001100211001,[.raw 2 0x1f5fd7d 12 0x1360201330131012c022308]⟩,⟨2,0x84042106cd92815f6e,0x1010120100,[.raw 2 0x3f777df 10 0x13402012f0203020106]⟩,⟨2,0x2601f68d3451039bd0,0x110101210001,[.raw 2 0x35dddfd 29 0x5350a3214300f2f142e052c1e240820021d081c0c192d170137020304]⟩,⟨2,0x1300fb469a2881cde8,0x110121010001,[.raw 2 0x35dddfd 21 0xa350530052f0220041f021d02170a0f0137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7495.length) := [(0x4e9da7f6dc9eb3fda0c,1,14),(0x2975e216ec99f10b8b4,3,26),(0x47bedb31f20bfceed0,3,40),(0x848fcb90fdb69b8e7e,3,41),(0x1f6c75d9a0d53e8f914,6,31),(0x31fff793890adb2aea0,12,14),(0x9b6a1958098ea71174,12,26),(0x1300fb469a2881cde8,14,19),(0x1b5370ab02a074518a0,14,25),(0x3652af27e895cc712,14,39),(0xa4388935a240139952,14,47),(0x1885899466b2fa380a2,14,48),(0x5f04e86102ca890588,17,35),(0x565286fba335e87df4,17,47),(0x2f82743081654482c4,18,46),(0x1ebfb092e8779c4630c,18,47),(0x2243df1d8ac821cd0b,18,53),(0x2f82743081654482c4,18,54),(0x2601f68d3451039bd0,19,29),(0x8506deee371b8ca158,19,33),(0xd899665d9ed2ddcbcc,19,47),(0x2f82743081654482c4,19,51),(0xf32af286e394263e8b,20,53),(0x62fe7125ebeb6c9ccc,21,47),(0x2886611315c31d98d3c,22,47),(0x19d2c3566c5298f359a,23,44),(0x7ed55b94ccb71c67ea,23,46),(0x13adbfdc78621a7acd6,23,51),(0x9c488aa809e51d0b08,24,25),(0x10461d35bb302ba0770,24,36),(0x6fceb427e70ebad5a,24,39),(0x1745d5810687241a2d3,24,53),(0xbe3538ca7c77afbd34,25,29),(0x125e03252344acebf8,25,46),(0x32a3d907c869ae9c120,25,52),(0x185eddb4800e8fb3e26,25,54),(0x42ea01d2f1a7b764cce,26,46),(0x2be49b8d75894558098,26,53),(0xc4555b1f1267a036c0,26,54),(0x5cfa1d3cb73b0dac20,27,36),(0x2c0ae90e543a72d896c,27,44),(0x3b1c326d4e496df5432,27,46),(0x2267acdc98337cbef81,27,53),(0x16cc5e8a589af3ec1d2,28,47),(0x49082875a3097b58d6,28,53),(0x7cfa7aa1cd58fff99c,29,29),(0x170a27e0d9d51bb5f4,29,39),(0x1b443e8deced42983a,29,41),(0x4e6bbcfc9e45ddfcb4,29,47),(0x70f37c63dee722a433,29,53),(0x1968150cdef77632dda,30,51),(0x85764b79fff92fca14,31,31),(0x100dca55b1011963a2,31,39),(0xac4081d99d6ebc328,31,51),(0x23242cd6c7c40206922,32,46),(0x195aec24f84cdd99d2,32,54),(0x2659b6c51f594b1a508,33,47),(0x7e505388dc852aedbc,33,55),(0x313e6a6c4b4a7fe21c,36,38),(0x5c58cc3d5e65a43f12a,36,52),(0x486befc6eeff8049af,38,46),(0x165f95ae7189229b74,39,51),(0x2971465da54e11979d,39,53),(0x1a1994ca8e8418a367,40,44),(0x1e91d2ba78008ae9d,40,46),(0x1fd9516ad4c23bef1,40,50),(0x6565f580063cd646fa,40,53),(0x73724f2f55bf7a011,40,54),(0x103c5cedabfc6a53c1,41,46),(0x4c2fad82de800ea735,41,51),(0x36063a552266c321a3,42,46),(0x2339cdf95796994a2d,42,53)]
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
theorem conclusion : AffineWireTree.Solves t7495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7495

namespace W113Vega13.C00.N7496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x67a9c76fbf2c5d32,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bba351c6a20b5f02,0x1201101111000,[.raw 2 0x1f5d57f 25 0x53619350533052b01270621041d0c120a0c14032315013002]⟩,⟨2,0x116fb4494c2cb94d2,0x110101020111,[.raw 2 0x35ddfd5 19 0x5340531052f0621021502130f0d0135020304]⟩,⟨2,0x13b7ce6b32f14d4d0,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0xeb86daa362d3b47e,0x110121000111,[.raw 2 0x35ddfd5 26 0x37343731372f052a1c21481f061b1c19060f01fa130135020304]⟩,⟨2,0xa667ea8df298195c,0x110101020110,[.raw 2 0x35ddfd7 25 0x5360a350a330531052e0421041d020e0a010f13012d020304]⟩,⟨2,0xdbfbbdbc74d4546a,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0xb56a3af66a9ec2e2,0x1001010121001,[.raw 2 0x1f7777d 25 0x12d02030405360a350a330531052e0421041d020e0a010f13]⟩,⟨2,0x92308b8fa9bdaf38,0x210010000111,[.raw 2 0x3df7fd5 25 0x13002053619350533052b01270621041d0c120a0c14032315]⟩,⟨2,0x51d6503060b37870,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xaa7c89f52fab3936,0x1010121100,[.raw 2 0x3f7775f 10 0x134020304012f020104]⟩,⟨2,0x1a330213b72e0d14,0x1010121110,[.raw 2 0x3f77757 10 0x1340203020106012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7496.length) := [(0x8da7a2244f4d010c0,1,14),(0x2c0398d022333744,1,18),(0x2517cf027dc240008,1,21),(0x5d10caa7efca68fc,1,22),(0x16c0afcb350b172cfc,1,35),(0xaa3b0f96585c2e28,2,39),(0x1732d7f4b50e9860,3,15),(0x1911b9f42fc0ef86c,3,16),(0xc526829fe3689060,3,19),(0x39249eab595a12ec,3,40),(0x16dc5da7fb4e12894,3,41),(0x8071284e397cd005c,3,47),(0xb2e729e65e903e64,3,53),(0x13a13eb4317c0776,9,39),(0x7525a000e7868fe4,12,18),(0x573e2596cebac63c4,12,22),(0x4dffd921af3d3b4b8,12,33),(0x688d9c2c4289a98,14,39),(0x129c995bb64bb8eb6,17,29),(0x73bd6f9c8d90087e,17,46),(0x3a814369c4915848a,18,53),(0x9e0cbfa56fe6af8,19,22),(0x848cc9af1522e350,19,29),(0x19798bc7c3f41dddc,19,35),(0x47957823d897f45c2,19,46),(0x4f0f0d14b5129dc1e,19,51),(0x978cddd4b0f9351c,20,35),(0x5b2e00d20ac80ae04,20,46),(0x50a668e816e966600,20,51),(0x1a56d3d181add9a04,20,52),(0x274151fdbf62e2bec,20,54),(0x2433e8afc27410ea6,21,29),(0x1f9c032bbcd40c1e0,21,36),(0x7292bf853597d90,22,39),(0x830d82b161594135a,22,53),(0x86394032b24a48ec,23,29),(0x82d6ff907d97946c,23,46),(0x3df4814586a339ec2,24,46),(0x3f1e0ca4f191e511e,24,53),(0x26be4a3bbcb1e9394,24,54),(0x17151fec65820ac74,25,29),(0x436f647786ca4706,25,36),(0xcbc46e5455f2825a,26,46),(0x1987115b4f95728fc,26,53),(0x16dbed333a35e1f6e,27,51),(0x2d345599dd4bd2a7c,27,54),(0x3ffc028c838771ce8,28,36),(0x1f7cfa3618ce9c744,29,29),(0xe755e1d945f11d58,29,32),(0x18fc4a97e02235008,29,33),(0xbc31d33fab0d2a0,29,38),(0x1695ee17b116a918,29,40),(0x5ad97206f7aff34d,29,42),(0x886b5aa272ecfc58,29,50),(0x21128abf912c7e31b,29,51),(0x133c7842173082e,30,46),(0x3db39a2bc0efd1a8,31,51),(0x2be8a074e7c7a4334,32,36),(0x16c788abbf6fc616,32,46),(0x2575e8665af0d60c6,33,36),(0x5ecbcf753db758c64,33,46),(0x549c402b14f2b712,35,36),(0x2ff5e1b0501505ecf,36,47),(0x8fed4cbda3e00f9bd,36,50),(0x97c0a033ceba4c3a,36,51),(0x5e89df3035245c43,38,46),(0x5e8fa0ea8abec7c,39,48),(0xa56abd5c4d88d836,39,50),(0x4b083e01f625ffab,42,46),(0x3f126bbbd1a4cdbb,43,51),(0x47708fbcbcb900373,46,51),(0x4a51ee407183a18,49,51),(0xcd2d5ef469ad4eb5,49,52),(0x9f37c135e92dc5f46,49,54),(0x1bbf156b8bd6980e6e,50,53),(0x369d56f80c597d009,50,54),(0x2260a578ae2e63574,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf6f3eb727ed87238,![2,-4,-2,0,-3,0,2,4,3,-1,-1,-2,-3]),(0xb50d400fbcf42940,![3,-2,-1,0,-3,1,2,-2,-1,1,2,2,4])]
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
theorem conclusion : AffineWireTree.Solves t7496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7496

namespace W113Vega13.C00.N7498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x140d29d3acabc3bc,0x110101020110,[.raw 2 0x35ddfd7 14 0x13501330131020a08012d020304]⟩,⟨2,0x7a47eb73380184f0,0x110101021110,[.raw 2 0x35ddf57 14 0x13501330131020a02030a012d02]⟩,⟨2,0x909aa302a2f4a6f6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd3cd634169b2717e,0x201001010011,[.raw 2 0x3f7ddf5 28 0x13502193432334b30322e192d03280127012614181e100a0e019617]⟩,⟨2,0x147bd37d75e7432a,0x101001020011,[.raw 2 0x377dff5 14 0x1350201330131012d020a02030a]⟩,⟨2,0x6b979abff212fa0a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0x22a2f9b53b90fd7c,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d02013501330131020a02030a]⟩,⟨2,0x1c8b58caef9c9d14,0x1010110121100,[.raw 2 0x1dd775f 14 0x1330131012d020a02030a013502]⟩,⟨2,0x19da28007e0363fc,0x1001010121001,[.raw 2 0x1f7777d 14 0x12d020304013501330131020a08]⟩,⟨2,0x4093b62bd0dd7cc4,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a35053405330a2e0220041e021502140a011413]⟩,⟨2,0x1a8241d3dcf45bf0,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201330131012c020308]⟩,⟨2,0x73bd58b23030df98,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x18a0521c080ec8a2,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x2047866c75169aa,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040133012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7498.length) := [(0x8ca1c8da1ee51a592,1,46),(0x2756f467ba976d674,3,20),(0x2cccd6f4e1d4dc8cc,3,22),(0x3c215e938916be52,3,40),(0xbcab197b9bf6a8f7c,3,45),(0x160b043b36a0d4832,3,46),(0xc59edc1933f153096,3,47),(0x3fb0ce06e30aac9d8,3,52),(0x5dccc9a00aafe452c,4,46),(0x2003564d591dfa1f8,9,29),(0x12091d6311994ff88,10,10),(0xf34bb294b9c2bf88,10,32),(0x8df9e82cbe9cf3c,10,38),(0x26cb808963a5fd78,10,39),(0x53ce05e3bc6ec44ba,10,52),(0x66d1522aae64c810a,12,53),(0xbcf2dc838430192c,13,51),(0xd05139f65ccdeeee,13,52),(0x8744011cc6cc7afc,14,22),(0x7533a152dea16140,14,48),(0xf3119f57022f222e,16,51),(0xd21a82fab9afe6ea,19,51),(0x461eeb4e1156820c,20,22),(0xa45295f92144d08,20,39),(0x8d80aa61aae3c2c6,20,44),(0x1cc0a18900a5e6840,20,51),(0xbb3b0bf2ef7bc1b0,20,53),(0x10c70ec403515a10,21,29),(0x1d62f45b7f5367d70,21,49),(0x2e9c0d562cb52684,22,29),(0x4b80a3ecc551254c,22,31),(0x247da66284ac95e,22,39),(0x140066c5100cea888,22,53),(0x1b620ffb1ea90bc8,23,23),(0x727b6cc698fe6280,23,36),(0x7624f65f443642f8,24,33),(0x9327c40ca8ab5624,24,36),(0x8807bef2516be896,24,48),(0x1149967ec0fe744c,25,32),(0x735b7afea4f76efc,25,44),(0x6cce2e47c9681df0,26,46),(0x53892253f054e06e,26,51),(0x771b07c58feed258,29,29),(0x91a11ae4a9477fa8,29,44),(0x10a06a1b01ee17d88,29,51),(0x30c4e9e6d500fc5c,31,31),(0x6b4708a68ed91508,32,35),(0x37d0ad29bcec79da,32,46),(0x138149b3d13b6d832,32,51),(0xe09d5d4c376be77a,33,46),(0x1c89751758d23734,33,51),(0x4b5fe27fa8325d42,34,46),(0x22daa643de8427520,35,35),(0x10992ede84e0ae4e,35,39),(0x34afcf78de85f38,35,49),(0xe90b73bfcf948a02,35,52),(0xb139ad21e515be,36,38),(0x1b0257c6a8301118e,36,44),(0x9c3edfa6061cc296a,36,45),(0x458216e0123fa7f2a,36,46),(0x2889cad4192c41d,38,52),(0x3c0d0d53cfd1460,39,48),(0x2691cb4bcb10d957,39,51),(0xfa907ef7af62269,39,52),(0x23ad0302514600dd,39,53),(0x1114ec7f1d0260f4,41,51),(0x2269f38569b53f641,43,46),(0x3d3f2c8f1e68c2d35,45,45),(0x187784836ccc7d511,45,47),(0x862122d367e4e1b6,46,48),(0x2b13e109e7d7f6764,46,49),(0x191eb603a805d499c,47,47),(0xc84efbbb960c176d,48,49),(0x77de304178b46cd8c,48,52),(0x3a48b20b5f790217a,49,52),(0x58a22cb81e8efa375,51,52),(0x3abcf3dd8fdee6956,52,53),(0x45a8bce5e591dc859,53,53)]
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
theorem conclusion : AffineWireTree.Solves t7498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7498

namespace W113Vega13.C00.N7503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,21344,0x110101021110,[.raw 2 0x35ddf57 14 0x13901370136013301310a012d02]⟩,⟨2,0x43d1c,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,16505,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,97854,0x1000120111100,[.raw 2 0x1fdf55f 14 0x137013601330131012d0a012c02]⟩,⟨2,27952,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x2f1f5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,80056,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013502]⟩,⟨2,40842,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013902]⟩,⟨2,28311,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d02013901370136013301310a]⟩,⟨2,17097,0x1001010121001,[.raw 2 0x1f7777d 14 0x1370136012d0601390133013106]⟩,⟨2,65919,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,63960,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,55358,0x1121001010011,[.raw 2 0x177ddf5 8 0x139020c04013702]⟩,⟨2,14000,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7503.length) := [(12880,0,0),(26783,0,1),(26660,0,2),(25984,0,3),(25315,0,4),(25948,0,5),(26073,0,6),(26063,0,7),(25447,0,8),(25989,0,9),(25897,0,10),(26170,0,11),(25850,0,12),(12486,1,1),(25130,1,2),(26242,1,3),(26001,1,4),(25408,1,5),(25641,1,6),(26198,1,7),(26355,1,8),(25274,1,9),(26433,1,10),(26086,1,11),(26429,1,12),(0x35ea4,1,14),(0x667f4,1,44),(71450,1,46),(12604,2,2),(26246,2,3),(26050,2,4),(25468,2,5),(25710,2,6),(26162,2,7),(26297,2,8),(25400,2,9),(26321,2,10),(26021,2,11),(26415,2,12),(0x95c67,2,46),(0xd64aa,2,52),(13322,3,3),(25263,3,4),(25139,3,5),(26452,3,6),(26312,3,7),(26382,3,8),(26190,3,9),(26103,3,10),(26001,3,11),(25985,3,12),(0x5ee8b,3,14),(0x9a9f8,3,24),(0x1d5803,3,46),(0x17cf3b,3,47),(0x3f33f,3,54),(0x251a0,3,55),(13439,4,4),(27180,4,5),(25708,4,6),(25369,4,7),(25357,4,8),(26143,4,9),(25417,4,10),(25701,4,11),(25858,4,12),(13716,5,5),(25042,5,6),(25308,5,7),(24909,5,8),(25334,5,9),(25661,5,10),(25821,5,11),(26413,5,12),(13233,6,6),(26261,6,7),(26999,6,8),(26341,6,9),(26175,6,10),(25859,6,11),(25722,6,12),(13117,7,7),(26307,7,8),(26070,7,9),(26129,7,10),(26050,7,11),(25809,7,12),(13679,8,8),(27127,8,9),(25966,8,10),(25736,8,11),(25046,8,12),(13157,9,9),(26169,9,10),(25774,9,11),(25663,9,12),(0x1a02bf,9,49),(12986,10,10),(26050,10,11),(25800,10,12),(13061,11,11),(26073,11,12),(13158,12,12),(0x3826d,14,49),(0x4dab2,14,52),(61069,14,54),(6019,20,32),(57704,20,44),(78464,20,48),(35822,20,51),(0x19a84,20,54),(0x2106e,20,57),(5955,22,39),(81415,22,54),(0x7c3e0,24,35),(0xab779,24,46),(0x9090f,24,51),(0x54f34,24,52),(98633,24,54),(0x516ef,24,57),(0x30e8e,25,32),(0x4990f,25,51),(0x3657e,29,32),(0x3e1bc,29,44),(25940,29,45),(66344,29,47),(0x7819b,29,51),(0x3b695,29,54),(28150,29,55),(45715,30,46),(0x1f7d6,31,46),(0x29ed7,31,55),(35957,32,50),(0x25393,32,52),(0x119faa,33,46),(0x73c44,33,54),(16907,35,39),(0x1228fb,36,51),(10474,38,54),(59081,39,46),(9828,39,48),(56637,39,51),(0x95d0d,43,46),(0x5dd15,43,51),(35703,44,52),(9282,45,52),(0x1f270,46,49),(0xcca9c,46,51),(0xb3502,46,55),(0x38932,47,54),(0x9eba5,48,52),(0x4e79f,48,56),(0xcde26,49,51),(0x92cd3,49,56),(0x57eba,50,57),(0x130577,51,52),(0x47ae6,51,55),(0x4af19,52,55),(0xac2fb,52,57),(0x56fc3,54,54),(0x2793a,54,57),(0x46d83,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2989b,![0,2,4,0,-1,-2,0,-1,1,2,0,-1,0]),(49225,![3,-4,-4,1,2,-1,-1,0,2,-2,1,0,2]),(274,![25,-40,-35,5,15,-12,-11,3,17,-20,13,0,15]),(1759,![2,4,3,20,-24,-40,24,16,36,18,9,0,-13]),(304,![31,21,16,21,-40,-20,-14,17,-38,-36,13,21,31]),(769,![16,6,-5,-40,-8,-7,-14,6,1,-3,11,15,-32])]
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
theorem conclusion : AffineWireTree.Solves t7503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7503

namespace W113Vega13.C00.N7505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc121d1d528b11e1e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x7f35309dc5c05680,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x6bb41cbf9249c09c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x136b86cba49b845c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x117dddd897a82c6a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc323471403fabda,0x110121001110,[.raw 2 0x35ddf57 12 0x1330131012c020308012d02]⟩,⟨2,0x456262a5015d7d8a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc19df590c7cedc6,0x110100201110,[.raw 2 0x35dff57 12 0x12e0201040133012d012c06]⟩,⟨2,0x72c23005c74806fc,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x379ba879d647d122,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x626795d1f01b35b2,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13902053a05370a2c052b021d021a0219040d0f11]⟩,⟨2,0x35f3eeedc6472478,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x1a10b7aebada2e56,0x1101021010011,[.raw 2 0x177ddf5 27 0xf3a0a3923361e31052f192d0f2c021f0c190411020e2d17013702]⟩,⟨2,0x30e4bc6f50712602,0x1101201010011,[.raw 2 0x177ddf5 21 0xa390a3605330531052d061d0213020e0f11013702]⟩,⟨2,0xa6d4fd1214282e6,0x1101001011012,[.raw 2 0x177dd77 10 0x1360201370132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7505.length) := [(0xf7e9befa6aac3298,2,29),(0x1841bb8342e585a8,3,40),(0x8ea1e28ad2fd1d88,9,20),(0x1fe58b1ce6e370cc,9,22),(0x2c17f05c18722416,9,39),(0xdd184308c69393c6,13,54),(0x792299e03302e820,14,22),(0x4702259de87499e,14,39),(0x8a00056a330ae682,14,48),(0x2fefb905e3c3a066,14,55),(0x1f55c6afc49c21ec,14,56),(0xb009a35d6ec9cc5e,14,58),(0x4525acff6be50d30,15,46),(0x5aa7b3aa907ffbcc,17,29),(0x1feedef744b05940,17,46),(0x4337fa4fdc906054,20,54),(0x5286552a42c631b8,20,56),(0x91ead1522265fc44,21,29),(0x48448780e592b78,21,39),(0x12a630b1b15021042,21,58),(0x24f60c6d331ffdc0,22,22),(0xd4498a04143d11c8,22,48),(0x3d1a80ce7a5833ee,22,55),(0x825dcdfe798972ce,22,56),(0x215b9e12afa672fe6,22,57),(0xca8d49053ff20040,22,58),(0x5e328f85bfd8876c,24,46),(0x78412ec5ab7f64cc,24,54),(0x1067b6ef0ed5af3b4,24,55),(0x1396689c89e1cafcc,25,25),(0x3e6e8d282105b58a,25,43),(0x148b1dc787274a2da,25,45),(0x26bf89f4f4e598df2,25,46),(0x42480df7e211e670,26,29),(0x27b06792265e6e342,26,46),(0x33d66bc45591cf5f0,26,54),(0x4fd2565ae801d7e8,26,57),(0x26132b55d6cf6f54,27,29),(0x3e57b8e07501800c,28,29),(0x6d50d407cee22dd2,28,58),(0x321298115d2dce9a,29,43),(0x22c2b1cc9c4234fd4,29,44),(0x280fc42b87c566b6,29,50),(0x1589acae9c005c4e0,29,51),(0x1f2cf313859505af6,29,56),(0x63f3a506ac13b762,31,57),(0x1bba9525a24881094,32,46),(0x23587a25dc6665460,33,46),(0x85d7b2895fa9995a,33,54),(0x1bad7e4c61b8f94c2,33,57),(0x83f83987bb7bace8,33,58),(0x39660a5e0a1482c0,35,41),(0x8782d5ce8e1ca41,38,55),(0x3df51b61879e5b,39,39),(0xd339994ce1092ac,39,51),(0x19db9b7c82fa4339,40,55),(0xdf0d6d271b1857,41,54),(0x6709c9a41429e30,42,46),(0x2211457117516259,42,54),(0x46c97fb9c9cdcb94,42,57),(0x6e18da2115abc042,43,43),(0x182c558422e1692a9,43,46),(0x370c6d108ad5e021,43,52),(0x34134c884aeb443bb,44,48),(0xf2c5cffd05ebd224,44,52),(0x2b3e48565407a5e7a,45,52),(0x7f56a734e70e2ee3,45,55),(0x143b1e62b76e1b8a,46,49),(0xbdee97c4872442ae,46,51),(0x1fb15874e3506af55,47,54),(0x85ee72a52c7b3f2d,47,58),(0x259846fa22b745299,49,51),(0x34b27ed3e5c93faa5,49,56),(0x14dd0784f22e1b7f3,52,54),(0x318649ad9761fd2d5,52,58),(0x57520cb6b76fd929,56,58),(0x5a36e29b03999f46,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7505

namespace W113Vega13.C00.N7507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20d5249636,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x329e75c89e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11c2ed015c,0x110101021110,[.raw 2 0x35ddf57 10 0x13b0133013106012d02]⟩,⟨2,0x20c45ccd78,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x39a9f6e1c,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x4603ec262c,0x1000120101100,[.raw 2 0x1fdf75f 27 0x139020a3b05370a300f2c052b0420021f041d06190618080d2317]⟩,⟨2,0x59cde5966e,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x6ee525ffe,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x4453c91110,0x110101011120,[.raw 2 0x35ddd5f 10 0x13b0133013106013a02]⟩,⟨2,0x1faf0e2aae,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x2a545f04fe,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x86346e5e2,0x1101021010011,[.raw 2 0x177ddf5 12 0x1360131012d020608013702]⟩,⟨2,0x24008aa25c,0x1101201010011,[.raw 2 0x177ddf5 10 0x1360132013106013702]⟩,⟨2,0x36e8b48df4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7507.length) := [(0xe84e877f8,0,29),(0x395230f0e04,2,29),(0xa67e29a3b8,9,22),(0x1a0522dc6e,9,39),(0x4ce6eff424,13,54),(0x20b550b0a0,14,14),(0x3c7adad358,14,22),(0x3987149d4,14,39),(0x38564583e4,14,48),(0x41a77c7b9c,14,55),(0x15c75a49d40,14,57),(0x1cb1ce5fe0,15,46),(0x310691cb16,15,54),(0x59eeaa4dba,15,59),(0x82a2db75c,16,46),(0xe13dec2970,16,51),(0x3a9398f3a0,22,44),(0xa155bf727c,22,48),(0x1067912ae6e,22,54),(0x98a6129b36,22,57),(0x2fa0fee316,22,58),(0xf5a75d75ee,24,51),(0x16d30df8dd0,24,54),(0x1077020c286,24,55),(0x3c9138f824,24,56),(0x16471ff879c,24,57),(0x19b8393c07c,24,58),(0x1b66f9cd548,25,35),(0x1ee0d2402a,25,46),(0x13362d1ac5e,26,46),(0x28457e63b0,26,54),(0x1221178260,27,59),(0xa0a34b3928,29,43),(0xec6d91e362,29,44),(0x1684bf22a6,29,48),(0x179c044e09a,29,51),(0x56caa0246a,29,55),(0x9ce0125322,29,56),(0x699d8a2da0,29,59),(0x11a7431184,31,59),(0x3735502a78,32,32),(0x52a09bf9b8,32,45),(0xd88648ecfc,32,46),(0x6b026f3890,32,54),(0x17eb68d58de,32,57),(0x85792ca174,33,46),(0xf86b407c66,33,54),(0x14600384c02,33,57),(0xd4dcb8d72c,33,59),(0x13072511d98,35,35),(0x19067417e9c,35,58),(0x306720aa48,36,45),(0x71f834c2d,38,55),(0x18dca570cc,38,59),(0x6ee433715,39,51),(0x40b819799,40,51),(0x60d40424c,40,59),(0xdb517c9bba,43,45),(0xa4895e6388,43,46),(0xad0dab0918,43,51),(0x5e2cde1ca2,44,48),(0x9b1fe8c9d8,44,49),(0xde049290fe,45,47),(0x49fd55b229,46,48),(0x1ec1c95f187,46,49),(0x53efefbaa3,47,55),(0x1d0e25dad36,47,57),(0x169a937b7a2,47,59),(0xb1a4bf33b1,48,48),(0xb1a4bf33b1,48,52),(0x1214a3ec80f,48,54),(0x304f22d4b15,48,57),(0xbb137863e6,49,51),(0x2a59b2eb1a,49,56),(0xa1f333050f,49,59),(0xc0968ae8d,51,57),(0x2f907a4ed9c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7507

namespace W113Vega13.C00.N7508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x11c75925e8fa4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x7a981f1f8c5c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8c6966a6b36c,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x3f8f6f62080c,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013a020a04]⟩,⟨2,0x17dae509a4660,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x181c57bf46798,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x30a9feca119e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x4e97ecf5c7e,0x111021011011,[.raw 2 0x357dd75 21 0x530052c0220021d02190218020d1e030a11013b02]⟩,⟨2,0xfc15c57a252c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xfd0bcbb0bedc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x54c108a1ec10,0x1101201010011,[.raw 2 0x177ddf5 25 0x3c3b41360a340621041f1c1d0e181013060e060d6915013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7508.length) := [(0x154de24841414,2,29),(0x57a18c7d6b668,3,14),(0x3030683fb67a8,3,22),(0x44f9c2251abf0,3,24),(0x85020b3b39b34,3,33),(0xd416c13c2470,3,38),(0x9ac863877111c,4,46),(0x13b4d6e7db930,4,59),(0x52f649a072eec,9,29),(0x16b530f6a94,9,39),(0x108ecdfa4ecc,9,49),(0xe353151e1fc7e,10,57),(0x1db051de42fd8,13,45),(0xd8a181449304,13,47),(0x678304403178,14,14),(0xf33d6314a80,14,39),(0x1c1b690b8563c,14,44),(0x13796b4587c5c,14,49),(0x1ef22ce88bda,14,55),(0x51af382959832,15,54),(0x822b95daaae6,16,51),(0x256cf49ac5974,17,54),(0xc5c04ff2da16,19,51),(0xa686218be40,20,48),(0x2a843df51b9e,20,54),(0x2e38a874fe3e8,22,48),(0xe3904d5c2300,22,54),(0x5e02a65fb912,22,57),(0x1db657825a804,22,58),(0x1bcdb66ad6d94,24,43),(0x28b6f88cb0932,24,46),(0x4ada7a8d07562,24,51),(0x1f31f6439b548,24,52),(0x2a80f2c710062,24,55),(0x3a276679916f4,24,57),(0xc67a0631106d0,24,58),(0x2eca045ac35c6,25,46),(0x104457d66cc48,26,29),(0x192dfcc81f66a,26,46),(0xf0549ea7b3a2,26,51),(0x9f659b5b304c,26,58),(0x96aa8a9743d4,29,29),(0x12f4fe5dd659c,29,33),(0x348cdb22dd658,29,35),(0x314c632288e70,29,43),(0x2fed7256af0ec,29,44),(0x398c73d9d36c2,29,51),(0x2d990c0466842,29,55),(0x198e5eab9a450,29,56),(0x49e105a77a6c,31,55),(0x39e4839dff10,32,38),(0x4baed46aaa6b6,32,46),(0x4fac415931e98,32,59),(0x4e8a04b61adf4,33,46),(0x29e535ed322ee,33,54),(0x11cc6608a0ac2,33,57),(0x968542c06e0a4,35,58),(0x110144aa58b96,36,51),(0x9f97f8cf90f1,38,55),(0x1bf819a81e02,41,51),(0x89fd26bdb0b79,46,48),(0x3c542d3da542e,46,55),(0x1b5ff2e391752,47,51),(0x6a4a9ae4c50b,47,54),(0x2835133b801d2,48,52),(0x140e3388142d81,48,57),(0x8a972cd447b3,49,51),(0x20414ff1f029c,51,52),(0x388913fd9ca2c,51,58),(0x6a8c64ac7ce4f,52,55),(0x2c1a72cca214,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x43221cc90e4c,![0,0,0,0,1,-2,1,-2,2,-2,2,3,-4]),(0xf28124057e70,![0,0,4,0,-4,-4,0,0,2,3,1,1,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7508

namespace W113Vega13.C00.N7509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xe7b60862d5549903878a,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x1320201370136013006]⟩,⟨2,0x5952121f8b631d05b98f0,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1370136013206013002]⟩,⟨2,0x5e00128a7e6449eceb21c,0x1201101111000,[.raw 2 0x1f5d57f 32 0x1af3801e13601af3301af2b0229072810271420461d14185a1204f117013002]⟩,⟨2,0x1e93598d68ffc4cb9f7bda,0x1001010121100,[.raw 2 0x1f7775f 27 0x138013701360202080538053405300a2402210220041d02190f11]⟩,⟨2,0x3c55eaa0771758cb39c22,0x1000120111100,[.raw 2 0x1fdf55f 29 0x1938053505340f330530052b14240221061f041a0618020f2819012c02]⟩,⟨2,0x28a7f3f2c76a5267bd36a,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013701360131020608]⟩,⟨2,0x30ea8f66b34903f938f6c,0x210010000111,[.raw 2 0x3df7fd5 32 0x1300201af3801e13601af3301af2b0229072810271420461d14185a1204f117]⟩,⟨2,0x4cbe80630a91afd8d4fd6,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0xaddab2815c5e1b5d1fb68,0x110121000111,[.raw 2 0x35ddfd5 34 0xa3337314130372f042a142412211620421f1e1b2c19121802a71901380137013606]⟩,⟨2,0x140a7a10cc18852ec77414,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x46f4186138df7943c69f6,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013802]⟩,⟨2,0xda5f87f533922ac8950e,0x110021000111,[.raw 2 0x35fdfd5 27 0x1300206040f380a370a3605340531052b021d0218041702141415]⟩,⟨2,0xef4ac71b34b716365ec54,0x110021001111,[.raw 2 0x35fdf55 29 0x1370136013002060814380537053405320a31021d0418021702131913]⟩,⟨2,0x8fc022b306166e0ac83c4,0x2001010110000,[.raw 2 0x3f775ff 25 0x1380205360f340f330a30052e021d021b02180216020e1415]⟩,⟨2,0x108e90e492bc1f77866f06,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13802012a01290128012701261421461f141a01af11]⟩,⟨2,0x8e2f9e7898ce31569f01a,0x1001010120000,[.raw 2 0x1f777ff 20 0x13802012a01290128012701265a21141a01af0f]⟩,⟨2,0x43550d7e9061cf1211c9a,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1320201370136013106]⟩,⟨2,0x4c293d540916dcc19215c,0x100100211100,[.raw 2 0x37dfd5f 41 0x12b0203db3803db3705ee3402932c03290b280b270390231e2001be1d02ca19018c16039a150eba1b]⟩,⟨2,0x15815c469d1ba37d482c14,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b0205381e34192d1e2c01270c0e0a0d550f]⟩,⟨2,0x88b61a56ec591e222b756,0x1200100111000,[.raw 2 0x1fdf57f 12 0x1380134012b06012c020204]⟩,⟨2,0x60fbaf06c730f12b2e780,0x10110201100,[.raw 2 0x3dd7f5f 19 0x1370205380a3605300a23022002150613140f]⟩,⟨2,0x3a1c4f20384c78e871a7e,0x1101001012011,[.raw 2 0x177ddf5 6 0x13602013702]⟩,⟨2,0x158e0d6ea5a70d40fbe64,0x1101001011012,[.raw 2 0x177dd77 10 0x1360201370132013006]⟩,⟨2,0xc22dccd7eb44736b90260,0x110101020011,[.raw 2 0x35ddff5 27 0x538053405300a2402210220041d02190f11013801370136020208]⟩,⟨2,0x15d73da40f3d9f013f014,0x110101201100,[.raw 2 0x35ddf5f 23 0x12e020604053805340531052d0a22021d041a04191411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7509.length) := [(0x4a52257011adc86047e86,3,42),(0x1a0daaad330bc925a413f0,13,22),(0x1c1d086f2644c2bf35e9e8,13,52),(0x48cd39b3837fee183cfb6a,13,54),(0xb1383d24346b64672261c,14,24),(0x19b1606ad9ce93d7f8ca60,14,31),(0x440185fecd60704bc2624,14,54),(0x871fef170ef31b471a4c0,15,22),(0x5159589be7deb4c936de2,15,46),(0x2f8402810644b51be0b256,15,54),(0x1b7e6448ea85ad226bf1e4,16,22),(0x15363f5e3bf9b8b5f592c2,16,51),(0x7d66c419c5f9774a6f304,17,24),(0x4f04689899ef3370c2bc2c,19,35),(0x1c52da45fa23bad5a17cd6,19,51),(0x30aa92777dad4f7a7cce1c,19,54),(0x2889789cfe4bc09a2990c,20,32),(0x50f9c0807146d0286a73ae,20,51),(0x149188b7885e2c75fce52c,20,56),(0x22d2fc1f490738c9958e0,21,22),(0x1ebace06e7f776362c49dc,21,29),(0x578cf04c990a8caf04a8c,22,25),(0x7eda341a1978d2573f51c,22,26),(0x72a329764be361268f5e,22,41),(0x2006f97dac5f20c7a42e46,23,56),(0x40dbf42e63ac675d0f4e,24,39),(0x4533455f4098ed4b9fce8a,24,46),(0x58d764adb85674fc7863ac,24,56),(0xff89ecc4cedfa8f265178,25,25),(0x6fa22618744c17ebb8b3c,25,29),(0x5faa7e354cacac65671916,26,46),(0x18a07341577a2c102f014,26,51),(0x3b7a2c2b148bd47fcd4d2a,26,56),(0x588d2bd1e1840f8d8623e,27,39),(0x51da2b82d386748e5cf6fc,27,56),(0x6df6ca58cedc30a16c0c0,28,29),(0x11bfe17cb4f8a3c1e10b8,28,50),(0x74a1e1ca3cfa0fe87d504,28,51),(0x1510822d0ecaf605100a32,28,52),(0x19c4a726be1407741a1eb4,29,29),(0x3c6641f65d986fd6a2758,29,32),(0x12bcb489c322b1393829e,29,39),(0x4bbda279d9182f48ed7e8,29,41),(0x1fbce8581b07c2832a4d80,29,52),(0x22484609cab71c23a1b28,30,46),(0x1f6f62509eaf8828202066,31,44),(0x344e3d52ce862406031ac4,32,43),(0x325009620b135b123655a,32,46),(0x222acd3e02285bde16c026,32,52),(0x7fc9697918b51787595108,33,46),(0xa3a96ae031e2dbbc70374,33,51),(0x121dcb76fdd9fa8155d622,33,52),(0x16ef721a8e6b3d45721fa,38,46),(0x254f01fcf4db4e55eed9a,38,52),(0x821419211e6f291bd14ff,39,46),(0x7ad8851a5bd262accf78a,39,48),(0x8ee349045181a6b8db23a,39,51),(0x1dbb12dad811f6f3a173a,39,55),(0x1fe4236602e4d728d8ca1,40,50),(0x1610e096a653caae978a9,40,52),(0x8bb4a3fe8228ab7d513b3,40,55),(0x8fc4b2a29fa84c86f9acd,40,56),(0xb91e75eca3e9905e1c3c5,41,46),(0x97e70aa0daf49713c9fff,41,51),(0x10646612d68845a6c7faa,42,44),(0x42ab5f651b1d2c13ccb03,42,48),(0x170a2d2b3cd0156f6bc5a,42,54)]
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
theorem conclusion : AffineWireTree.Solves t7509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7509

namespace W113Vega13.C00.N7512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3d409,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,19071,0x110101021110,[.raw 2 0x35ddf57 10 0x1390203020106012d02]⟩,⟨2,86074,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,26318,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,93140,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,73977,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,58397,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,59139,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040139020104]⟩,⟨2,44269,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,43790,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13702012e020704]⟩,⟨2,0x22451,0x110101021100,[.raw 2 0x35ddf5f 10 0x139020304012d020104]⟩,⟨2,40724,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013702]⟩,⟨2,5149,0x210110101100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩,⟨2,58694,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7512.length) := [(18441,0,0),(36210,0,1),(35445,0,2),(0x323dbd,0,3),(37501,0,4),(36103,0,5),(36115,0,6),(35560,0,7),(34999,0,8),(35666,0,9),(35114,0,10),(36706,0,11),(35225,0,12),(0xa2b15,0,52),(17679,1,1),(35567,1,2),(36225,1,3),(35985,1,4),(36260,1,5),(35827,1,6),(36602,1,7),(36568,1,8),(35766,1,9),(36816,1,10),(35730,1,11),(36487,1,12),(0x26f9c2,1,46),(0x151f04,1,55),(17347,2,2),(36246,2,3),(36211,2,4),(37043,2,5),(36448,2,6),(36797,2,7),(36108,2,8),(35358,2,9),(36351,2,10),(36381,2,11),(36056,2,12),(0x7a0c6,2,52),(18114,3,3),(35684,3,4),(36190,3,5),(36234,3,6),(36197,3,7),(36225,3,8),(36202,3,9),(36241,3,10),(36215,3,11),(36190,3,12),(66995,3,14),(0x15bef0,3,22),(0x2603a6,3,24),(0x61ce2,3,29),(0xad77b,3,48),(0x51d367,3,52),(0x7cd2a,3,56),(0x361e08,3,57),(18797,4,4),(35451,4,5),(35548,4,6),(35236,4,7),(35440,4,8),(36075,4,9),(35311,4,10),(36041,4,11),(35615,4,12),(17810,5,5),(35874,5,6),(35978,5,7),(36567,5,8),(36669,5,9),(36480,5,10),(35747,5,11),(36547,5,12),(17947,6,6),(36443,6,7),(36872,6,8),(36197,6,9),(36739,6,10),(35371,6,11),(36610,6,12),(0x19f451,6,46),(18162,7,7),(36633,7,8),(36437,7,9),(36306,7,10),(35686,7,11),(36351,7,12),(18274,8,8),(35994,8,9),(36090,8,10),(35879,8,11),(36090,8,12),(17903,9,9),(36298,9,10),(36432,9,11),(36164,9,12),(27047,9,39),(0x14259c,9,46),(0x11141e,9,49),(0x14b20b,9,52),(17972,10,10),(36434,10,11),(36031,10,12),(18240,11,11),(36365,11,12),(18044,12,12),(23468,14,29),(0x43397,14,49),(0x2f5eb,14,52),(14974,17,29),(81895,20,35),(0x23a66,20,57),(1299,21,39),(10848,22,39),(25803,22,48),(0x2cfeb,22,49),(881,22,52),(0x35eaf,22,57),(65334,23,29),(30929,24,29),(5550,24,35),(0x43c31,24,46),(0x58d43,24,57),(15134,25,25),(10572,25,45),(0x227b4,25,51),(0x5cd39,25,55),(33185,27,44),(91144,27,46),(305,29,39),(0xd261d,29,44),(0x1258e2,29,51),(0x45227,29,57),(0xdb2c0,33,46),(45675,33,55),(0x167b8a,36,51),(258,39,39),(42320,39,51),(9774,39,56),(0xc32bf,43,46),(84104,43,55),(0x6234d,44,44),(0x51f92,44,50),(0x781d1,45,52),(0x21add,46,49),(0xb15c5,46,51),(0x4a2e2,46,57),(0x49b06,48,52),(0x673e1,48,54),(0x541ec,49,51),(0x168974,49,56),(0x1f037,49,57),(0x19e4f,51,51),(0x658e8,51,55),(0x107359,52,57),(0x423c7,54,54),(0x2d03b,54,55),(0x4749f,54,57),(0x3fcc6,55,55),(0x42845,56,57),(0x7771f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1908,![11,12,40,0,-14,-24,-10,-14,8,22,2,-10,8]),(494,![36,-40,-13,0,16,-13,-30,5,17,-10,26,-24,16]),(3,![40,25,-9,0,-40,-27,13,24,-10,-29,29,17,-33]),(443,![22,-7,-3,0,17,-5,-22,-26,-35,9,-8,40,-6])]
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
theorem conclusion : AffineWireTree.Solves t7512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7512

namespace W113Vega13.C00.N7515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfba1bdb6f00,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1381bba384a8,0x110101210100,[.raw 2 0x35ddddf 29 0xa3b0a3a0a310530052f052d0e20041d04190415020f020d2319013902]⟩,⟨2,0x11ac92ffda98,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0x1c7f099677c8,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0xb83c596dc8c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,0x499ffdb752e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2c522cdd132,0x1201001010011,[.raw 2 0x1f7ddf5 29 0x13702053b0a3905350a311930142e052c01280620061e0a180a033719]⟩,⟨2,0x12db2aa24030,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d3ede76318,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0x1c7cf4815558,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0xd283d73ee48,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7515.length) := [(0x8a7ba019d3e4,1,58),(0x9ffeb2e14226,2,49),(0x4e7218bf6a20,3,3),(0x60264f3c2d70,3,14),(0x5c8e57cb0614,3,24),(0x876f2a3d3a6c,3,29),(0x30637332b728,3,33),(0x8f46c2b5403a,3,47),(0x3b7a3ddbcae8,3,52),(0x32d9931300e8,3,54),(0xfe9e9146a756,3,56),(0x78ab04e7af86,3,58),(0xece2dfe14e2,6,39),(0x13bbcb0e48848,10,10),(0xa231ee63c424,10,45),(0x121751c3cbf0,10,47),(0x9e50613a6a6,13,45),(0xd068a589d26,13,47),(0x1e52764fed5e,21,49),(0x10356d6dd58c,22,49),(0x16b316d9754,23,29),(0x66692685214,24,29),(0xd6808aba7660,24,46),(0x4a4bd360f5a4,24,51),(0x39b0d073b3f0,24,52),(0x5065a3188e,24,57),(0x1373fd23f94,24,59),(0x3cf34ca7f1d0,25,45),(0x1eb1724b49f6,25,57),(0x451318350a82,25,58),(0x1280c7b9dc64,25,59),(0x1402d2e0b738,29,29),(0x17606b9123c8,29,31),(0x1426a93dd930,29,32),(0x1202403cee4,29,38),(0x6ed41bd7894,29,47),(0x40f5d13c5836,29,51),(0x1abe5123cc68,29,53),(0x3fa84f14f71c,29,59),(0x837be2e14ba,32,46),(0xe6b68ea2ee6,32,47),(0x47a16c2b0cc8,32,52),(0x3a7397febba,32,55),(0x3456f418ea96,32,59),(0x59525b140e54,33,46),(0x10d2bb92664,33,52),(0x80e4c25be,35,39),(0x91407932672,35,49),(0x27739d66ff2,35,55),(0x120cf44d116f6,35,58),(0xacfb5eac1bae,35,59),(0x8dd80bc09d12,36,51),(0x7c3ce859c800,36,58),(0x1dba423db5c,39,44),(0x3eda99b6703,39,48),(0x347e92109272,43,58),(0x9bb48219a4b,44,44),(0x9b9d7ab8c302,46,48),(0xa53d94c3564b,46,51),(0x3b237b87356e,48,48),(0x1e8d8518b75e,48,49),(0xd8dee98faafb,48,52),(0x39024d7689c7,48,54),(0x10c772096d4e,48,55),(0x609ffcd4d805,48,57),(0x701c01765f29,48,59),(0x1443ee39ccbd,49,51),(0x1a2f19469f3f,49,55),(0x3b854538dcb7,49,58),(0x98680a6e775,51,51),(0x525e55169b25,51,52),(0x4b69e8a75bfa,51,55),(0x21880dcf38f0,51,57),(0xc42064d10008,55,55),(0x76bd9e75080,55,59),(0x83313874acba,57,58),(0x1d37b6c3638c,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19eabb1574c0,![1,1,4,1,-4,-4,0,0,3,3,1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t7515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7515

namespace W113Vega13.C00.N7516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7051058,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0xa449bc8,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x4f959dc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0x3c00234,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7a03788,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x3da6bf5,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1526fd4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1512118,0x110010000211,[.raw 2 0x35f7ff5 8 0x13002013a020604]⟩,⟨2,0x1003533,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13702012e020704]⟩,⟨2,0x5bfad8e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,0x54817f2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4b39be8,0x110101210100,[.raw 2 0x35ddddf 17 0x53705320a31052d082002150f0d013902]⟩,⟨2,0x2bdf6cc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7516.length) := [(12304,0,0),(23151,0,1),(23732,0,2),(23488,0,3),(23370,0,4),(23208,0,5),(23108,0,6),(23687,0,7),(23866,0,8),(23178,0,9),(23578,0,10),(23230,0,11),(23762,0,12),(12110,1,1),(23907,1,2),(23283,1,3),(23389,1,4),(23605,1,5),(23557,1,6),(23488,1,7),(23483,1,8),(24077,1,9),(23049,1,10),(23705,1,11),(23419,1,12),(12278,2,2),(23506,2,3),(23156,2,4),(23088,2,5),(23448,2,6),(23444,2,7),(23790,2,8),(23985,2,9),(23173,2,10),(23361,2,11),(23637,2,12),(12163,3,3),(23697,3,4),(22999,3,5),(24530,3,6),(23092,3,7),(24105,3,8),(23267,3,9),(24189,3,10),(23993,3,11),(23175,3,12),(0x1143e977,3,14),(0x925762e,3,48),(0xb0129dbe,3,52),(0x23001d13,3,53),(0xcae00b84,3,58),(11892,4,4),(23792,4,5),(23606,4,6),(23597,4,7),(23456,4,8),(23224,4,9),(23616,4,10),(23768,4,11),(23392,4,12),(12174,5,5),(23010,5,6),(23932,5,7),(22894,5,8),(23623,5,9),(23301,5,10),(23467,5,11),(23701,5,12),(12454,6,6),(22989,6,7),(24248,6,8),(23378,6,9),(24174,6,10),(24232,6,11),(23002,6,12),(0x7f76b47,6,29),(0x1acd89a,6,39),(0x1360574,6,46),(0x20472c30,6,55),(11947,7,7),(23163,7,8),(23720,7,9),(23494,7,10),(23192,7,11),(23941,7,12),(12116,8,8),(23172,8,9),(23596,8,10),(23956,8,11),(23070,8,12),(12228,9,9),(23656,9,10),(23166,9,11),(24145,9,12),(0xc1681e8,9,52),(0x1b7c783b,9,57),(12543,10,10),(23278,10,11),(24145,10,12),(12120,11,11),(22787,11,12),(12258,12,12),(0x31d39e,14,54),(0xc10eb0,21,39),(0xa035705,21,49),(0x12d5bf4,22,24),(0x939cc59,22,49),(0xa65a58,22,58),(0x6205c72,23,29),(0x4a886e7,24,29),(0x5186e27f,24,46),(0x331cf660,24,51),(0xb88f210,24,52),(0x4e4d9d6,25,25),(0x17bceded,25,45),(0x25a6d6d2,25,46),(0x18a0f6f4,25,51),(0x523dd3d,29,29),(0x744f451,29,32),(0x61811d,29,38),(0x51ceac,29,39),(0x36d78c1,29,43),(0x2548d32e,29,46),(0x3f91bf,29,49),(0x3da1e3a,29,50),(0x2d44cdf6,29,51),(0x784146c,32,36),(0x381fec8f,32,46),(0x135bd737,32,52),(0xaa2bd92,32,55),(0xce5b172,32,57),(0x7996760,33,49),(0x32193141,35,45),(0x60564dcc,35,55),(0x26e0a60e,36,51),(0x95b046,39,48),(0xcc1cf3,39,51),(0xc0ef9fc,45,45),(0x5ac36c3,45,46),(0x6e4ba51,45,47),(0x1885bb6e,45,51),(0x201b92b0,45,59),(0x9558cbb3,46,48),(0xc8d235aa,46,51),(0xdf3bb3b,46,55),(0xa47a56,46,59),(0x14663fe8,47,55),(0x69c8ba0,47,59),(0x67e0f1e2,48,52),(0x1816d74f,48,57),(0x27e17477,48,58),(0x7074e4d,49,51),(0x95f026c,49,54),(0x10ef8ba5,49,55),(0x2b6ca2f8,49,58),(0xca7c753,50,59),(0x4ab85351,51,51),(0x39230691,51,55),(0x26e6bd9e,51,59),(0x193925f3,52,58),(0x3b959d12,55,55),(0x53f121e2,57,58),(0x3b47bbd,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x561357f,![2,1,4,0,-2,-3,0,-1,2,2,0,-1,1]),(0x6cfa9,![19,8,40,4,-21,-29,0,-6,16,15,-3,-12,8]),(0x4abd5,![40,-20,-6,-5,2,-3,-16,4,13,-33,-16,-1,-10]),(0x49ff64a,![1,-2,-1,1,0,0,0,0,0,0,4,-2,2]),(14554,![12,-20,-10,8,1,-5,2,4,-3,1,40,-17,23]),(0xd6f6d,![5,6,5,-30,-5,20,-40,19,-25,16,-14,-24,23])]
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
theorem conclusion : AffineWireTree.Solves t7516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7516

namespace W113Vega13.C00.N7518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x56d1b0620adcbfaa28,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fe544109307498ec74,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53b053a05390a3305300a240818020f1411012c02]⟩,⟨2,0x570bd22443e7f91a100,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x5dad700472932fe3384,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x404e1b1517fce4cdbc,0x110021001011,[.raw 2 0x35fdf75 21 0x13a02030405330a310a2d021d0418021502110f0f]⟩,⟨2,0xa2de50ffbf8fa1e6f4,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x5e0f5cc54247163278,0x1201100111100,[.raw 2 0x1f5f55f 27 0x14370530142e041d021a0a180216021206110210020f2317013a02]⟩,⟨2,0x464aa37ee2c208c0f4,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x3f47adbb0d096417d70,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x49a4cbc628052694d20,0x110021000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x4af66bae7dfba73f04c,0x110001020011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xcdacb3912e44adf558,0x1020110101100,[.raw 2 0x1fd775f 8 0x13502013b020904]⟩,⟨2,0x1a4941003a7b23197e8,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d02013b01330131020902030a]⟩,⟨2,0x161535af8aeb7b4f9e8,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x1ef162e85d19c6d5814,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020904013502]⟩,⟨2,0x3a6ead548cb5668c78,0x110210001110,[.raw 2 0x35f7f57 8 0x131020304013202]⟩,⟨2,0x5073794df51f28de24,0x120001010011,[.raw 2 0x37fddf5 8 0x13b020135020904]⟩,⟨2,0x40160e5053388f0094,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,0x22298be075bce486190,0x110101010120,[.raw 2 0x35ddddf 12 0x13b01330131020908013902]⟩,⟨2,0x538b9970b03d918cf4,0x110101210100,[.raw 2 0x35ddddf 17 0x53705320a31052d082002150f0d013902]⟩,⟨2,0x163acf8f94d1d6a82e8,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,0x5995e454aea35c47e0,0x210001010011,[.raw 2 0x3dfddf5 28 0x13b024b3a19394b374b30642e012a04270a1f641828120a0e01af17]⟩,⟨2,0x8711dd25ed37f51f7c,0x1001010101021,[.raw 2 0x1f7777d 12 0x13902013b01330131020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7518.length) := [(0x19d4148cd23047fbb70,3,40),(0x1b3367832ebdb3f3b14,9,39),(0x3b28407c8ab89b4cd48,13,55),(0x125733bd4e457af2688,14,14),(0x1246c4f761fcdadb62b4,14,52),(0x4c6ab0986609b32c556,15,46),(0x427c9e847e1f9d072c0,16,46),(0xab1c9686cd6ea802070,16,51),(0x4a1fe2eb507793301f8,17,29),(0x23db18a6a6b72539ee0,17,46),(0x2106bd8042f20f94fc0,18,24),(0x66a26973ee2e3964eec,19,46),(0x9fb4ed3b5020abb3a80,19,59),(0x778c15a2d7af72ddd0,20,48),(0x37d9924f3929fb13dc,20,56),(0x22c700da28b5b56a5e0,21,29),(0x58d577296990bbb75c,21,39),(0x4332e7b03024fb133f4,21,57),(0xc30a1761c4098982a44,22,48),(0xfb177104b17c2c0234,22,55),(0x5e3c41d854f143100c,23,47),(0x8acd8a30b4f2254e7fc,23,53),(0x105c4cc734724e99c68,24,24),(0x15ce88a1195acd1b330,24,31),(0x9733fa6c74241880e2,24,46),(0x131c0ef49868716be654,24,50),(0x4c081293e4b8bfe97f8,25,25),(0x6c7c6de1a6be270c38,25,29),(0x5ea6faeaa6c4d35bb9c,25,59),(0x79b3a4be7ca841a810,26,29),(0x159e561314b1d20c4d3c,26,46),(0x2a4179b2313e8b1ef4,26,52),(0xa9f80e415ff0ea41ca8,26,55),(0x6e6a089aabb5510877c,26,57),(0xfed378bbcda5652ab0,27,27),(0x15d1fcc943a74990890,27,29),(0x1f542b7914b0536f370,28,29),(0x15ea05adaf5725d38f4,28,51),(0x61e30480d23fa748e08,28,52),(0x1d0f133c5e3b57b6510,29,31),(0x4db12198dee03e3ae00,29,32),(0x161e71ea52869939bb8,29,44),(0x7f3783ccc781e3359ce,30,46),(0x22b96cd4218cdbe3b10,31,31),(0x21abb96011bed63d792,32,46),(0xebf55e3d8c03ec1e74,32,51),(0x3359f706a88035bcfb4,32,52),(0x1171680ba11e51a71a0,33,33),(0x1dc0dc1ed2f33926c04,33,46),(0x9ca1acf27aac4a189d0,33,52),(0xe29c338b8658c6d6ea,38,57),(0x11fbda06d59f92eefc,39,44),(0x59ff22aef242f090ff,39,46),(0x1064d17e89f90ee474a,39,51),(0x544aa17b3fbacead7a,39,59),(0xc5a1662ae46ae1d2e2,40,45),(0x29d79565c82d8815e,40,51),(0x159f87005f6d42c7348,40,59),(0x1c47cb71d4243d757a,41,45),(0x83f8e822716c70c896,41,51),(0xfc1c9b3fd8c5d6abd0,41,59),(0x4c742edac3a5fbab62,42,46),(0x8c05d6d794973dafce,42,48),(0x2b9bbe14621e2df694,42,50),(0xbaf480e65ccf8818242,43,51),(0xd9b8c0ad3185cbd6eab,46,51),(0x9c2703b81fb77498c18,49,56),(0x3af70404dbac21fbd54,52,54),(0x594ce4d77cbf9698cbc,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7518

namespace W113Vega13.C00.N7520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b97b89b2f76a62,0x110101010002,[.raw 2 0x35dddff 8 0x13c020139020204]⟩,⟨2,0xba68cac5f0dcfc,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x1527e6a56525340,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x40f140cee03820,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0xce99446f7889c,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201330131012d020308]⟩,⟨2,0x3c10cf943d304c,0x1001010101112,[.raw 2 0x1f77757 8 0x139020204013c02]⟩,⟨2,0x50e7b680126462,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x108e1b1ceee8684,0x1001210101100,[.raw 2 0x1f7775f 8 0x13b02013c020104]⟩,⟨2,0x6c805713797400,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x539d6d77763258,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,0x19f072bb2aed8a,0x1201001010011,[.raw 2 0x1f7ddf5 17 0x13702053a19301e2e01280a1e0c18370d]⟩,⟨2,0x1fc0a4cdaa60b4,0x110021001011,[.raw 2 0x35fdf75 21 0x13a02030405330a310a2d021d0418021502110f0f]⟩,⟨2,0xf3dad7295f1e20,0x110021000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xc4a35a3e2632e,0x210011000011,[.raw 2 0x3df5ff5 27 0x13a0214370f2e0a2b041d0a180416021204110210020f020e2317]⟩,⟨2,0x9b93cda0e0dc74,0x1001010201011,[.raw 2 0x1f77f75 17 0x13902053705320a31052d082002150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7520.length) := [(0x2365c280d633548,3,15),(0xb88c1bb94b07d4,3,16),(0xb7c967938ab98,3,40),(0x92cd3b2c658368,3,52),(0xd82ffb8ffefa04,10,18),(0x1b19389b7377f08,10,23),(0x11b8c7cc2a1c1a5a,10,59),(0xc48a764b8b06d0,13,46),(0x103a75624206b6c,13,54),(0x2ff771056f50ce6,13,57),(0x1ce396b67dd9010,13,59),(0x223c560fd259f6a,13,60),(0x7f0e45433f18d4,14,14),(0x958a2a435caab0,14,20),(0x295c9b834fb154,14,22),(0x13f3bfc24101f8,14,39),(0x17755ed39d46198,14,54),(0x42cb9f861617b2,14,55),(0x198eab2ca1a2a1e,14,58),(0x49e7860c61c984,15,51),(0xef44c8e8584108,16,48),(0x5eb7f1d97fd2f8,16,51),(0xe222ae2c2b3010,17,51),(0xadc7f98b069f28,19,32),(0x106f10a2eebac24,20,24),(0x19fb5ac67c45102,20,51),(0xe233a76515e9c,21,29),(0x164c3bd61afc2,21,39),(0x8d9e38603883fc,22,22),(0xb9a069b1529b4,22,39),(0x1b61059af0242b8,22,48),(0x26fa06ebada800,22,53),(0x749a62245e10b0,22,57),(0xaaf82164d8d708,22,58),(0x1c0c6eee4c9be8,24,25),(0x3824015a3dfca,24,41),(0x14c78d6d1b1f1d4,24,45),(0xf06515392bc63c,24,52),(0x11c8f90174e9a7c,24,53),(0x4b4c7439f76c88,24,57),(0xe0803c2b5430d4,25,29),(0x6aebae1479311e0,25,35),(0x46a5510276a48c,25,43),(0x19f089c3ec4cede,26,43),(0xf85ffe4542ec7a,26,48),(0x5008584a2b170e,26,51),(0x1d74a9124c51e0c,26,55),(0xfd7ab7fc485350,26,57),(0xb98bdb9da8e774,28,51),(0x22d71d7e8a29f2,28,58),(0xa54366d8920afc,29,29),(0x16c2b8cd347c08,29,32),(0x1d380fc79d6474,29,39),(0x1c93d8852c81eea,29,49),(0x18c3c1d65a5d07e,29,51),(0x35ed5502d8bb1b8,29,60),(0xb9042cb6982fb0,32,43),(0x446fb2363e28426,32,46),(0x144e1c2a39b3c86,32,49),(0x2e48f05c60ea01e,32,57),(0x22eb131bbccccd8,33,46),(0xa391689228ffd4,33,48),(0x3e7bf68979588a0,33,51),(0x110d20b5fad86e6,33,52),(0x5084a266a6d75f8,33,58),(0x253a24f02f3806,38,51),(0x591ef6fda157a9,38,58),(0xc0b9bec2e1d58,39,48),(0x8dda073f6ca51,42,48),(0x1e615baf2ea8283,48,52),(0xffde4301aa1103,48,54),(0x1419ca2079e3b70,52,54),(0x7df45a44ae0c5c,54,54),(0xcee986de02c48e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7520

namespace W113Vega13.C00.N7521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x17fe906e50482a,0x1001010201110,[.raw 2 0x1f77f57 28 0x13c025a3a5532052f5f2e5a2d03290a2420212420041d041901b417]⟩,⟨2,0x2a529c53360a9e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,0x2cb32197e20cf0,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x1fe99b7756784c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x302f1d6f53e1fc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x81c02b1a607fc,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x5a69c3f783868,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x356c4366285a3c,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x250ce9a859484a,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013802]⟩,⟨2,0x32b4a6806b4f78,0x110101210001,[.raw 2 0x35dddfd 28 0x5a3a5532052f5f2e5a2d03290a2420212420041d041901b417013c02]⟩,⟨2,0x38652073d2f998,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,0x10f6b97b2c665e,0x1201001010011,[.raw 2 0x1f7ddf5 17 0x13702053a19301e2e01280a1e0c18370d]⟩,⟨2,0x6b8b6732dfbfc,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d02053c053a05331e2e01270a21021d0a191e11]⟩,⟨2,0xfafc65ca5bcc,0x1001010201011,[.raw 2 0x1f77f75 17 0x13902053705320a31052d082002150f0d]⟩,⟨2,0x273bce8f46883e,0x110101201110,[.raw 2 0x35ddf57 21 0x53c053a05331e2e01270a21021d0a191e11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7521.length) := [(0x3aa26c59a48754,3,23),(0x270b93f025c734,3,40),(0x167b67db97983a2,3,47),(0x3790833e5a37bc,10,47),(0x7d5cb2ae7eced6,13,46),(0xe130dca2baef0,14,14),(0xaae935e7ee438,14,22),(0x5a0ea810cfe4f2,14,52),(0x1853a6a4cda28e4,14,58),(0x35d7920b2fb066,16,51),(0x1399679823486,16,55),(0x2bd054cd7966c0,17,29),(0x3b0269ef1ce9ea,19,48),(0x16e7cc05f55288,19,51),(0x233301085b70c,21,21),(0x3e9255703eaf1c,21,29),(0x2cb4719595659a,21,60),(0x8d8ea4870ad9c4,22,47),(0x1cb310252df4d8,22,48),(0xb10629da3a55a,22,49),(0x3c18ad4d7f4e56,22,53),(0xee7fe10def2e2,22,59),(0x3f4781dd9ab934,23,29),(0x1a067b8b461a00,24,29),(0x224d338ec4ab7c,24,33),(0xf3d59e86c4c3d8,24,46),(0x4f14ff5524b874,24,47),(0xb9ff01507f190c,24,51),(0x3ef58569afbc52,24,52),(0x8952d8732581a4,24,53),(0x12020d27290354,25,29),(0x17da0b5d8a5de,25,45),(0x56e48a62a923c4,25,46),(0x65d0c4d95afc60,25,55),(0x10add37ead824c,26,46),(0x334a6a01565a8e,26,51),(0x42df96a455b7e,26,55),(0x23a63e08257be,27,51),(0x12f0418b3900d8,28,29),(0x62f5d206bbdac4,28,51),(0x8c1d8840070018,28,58),(0x7a4e47a312e04,29,32),(0x8ff62409cba56,29,38),(0x79f95f4a08bfa,29,39),(0x285350dff0756,29,42),(0x136f8e536621b68,32,36),(0x335115996d0ce4,32,43),(0x1a3ca79a72a202a,32,46),(0xb743f947f5bd42,32,50),(0xbb4e2cd7cc8d92,32,55),(0xa36727241684be,32,57),(0x1523869d782174e,32,58),(0x346715383c5d28,33,33),(0x16c9b830076d9a,33,43),(0xf69b0103e12008,33,46),(0x609d0556e96eee,33,47),(0x25b638ab1905fe,33,54),(0x118bd88591b9dc,38,51),(0x3040c6f50da11,39,51),(0xbfa1f77c84816,40,45),(0x57cbd70dfb1ff,41,51),(0x83f44e33239f2,42,51),(0x4530c8f2133fcc,43,48),(0x384ad930afa4ce,43,51),(0xa77b4756800e5b,43,55),(0x220b59f93470a7b,45,45),(0x145306ae9f6bf60,46,48),(0x12a0fbac9db056f,47,54),(0x136e7604cf6747d,48,52),(0x46fa51fd71d5eb,48,56),(0x3f8db9b3a67ee1,48,57),(0x1550aeecc2ff76c,48,59),(0x34bef8295be13a,49,55),(0x25e51c968572ef,54,54),(0x14f921411c5b2c0,55,55),(0x2980dfb0103479d,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7521

namespace W113Vega13.C00.N7522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xe0a94ea754943395ec36,0x1001010121000,[.raw 2 0x1f7777f 19 0x138020304193805330530012a1421021d1e0d]⟩,⟨2,0xb0f4ade4467c303ffb1fc,0x1001010120000,[.raw 2 0x1f777ff 20 0x13802012a01290128012701265a21141a01af0f]⟩,⟨2,0x226e3abdc141c8cb6025a,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13802012a01290128012701261421461f141a01af11]⟩,⟨2,0x45891000d65d7170c4f1e,0x1000120111100,[.raw 2 0x1fdf55f 29 0x1938053505340f330530052b14240221061f041a0618020f2819012c02]⟩,⟨2,0x28db27390bf65c84daec0,0x110101020111,[.raw 2 0x35ddfd5 19 0x193805330530012a1421021d1e0d0138020304]⟩,⟨2,0x1f6011354daa9f1ae7ec4,0x110121000111,[.raw 2 0x35ddfd5 32 0xa3337314130372f042a142412211620421f1e1b2c19121802a7190138020304]⟩,⟨2,0x1bc3aa83941994511266a,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x8066085fc39d1858e9cb2,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013802]⟩,⟨2,0x99377e14e7ba2d6801f0e,0x2001010110000,[.raw 2 0x3f775ff 25 0x1380205370f340a330530052e0221021b02180216020e1415]⟩,⟨2,0x223fe5baf78e60ba4c682,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0x865296099f0cf0b7af4c,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0xe94c1f690c26853b4108,0x1201101110000,[.raw 2 0x1f5d5ff 32 0x7d3832373233192f192e322b022a03270a1f1e1d141232060196190130020304]⟩,⟨2,0x74458abeb0d30e835dd36,0x1001010121100,[.raw 2 0x1f7775f 25 0x13802030202060538053405300a2402210220041d02190f11]⟩,⟨2,0xbb471f5ee59bd7f37792,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370135012b06012c02]⟩,⟨2,0x63688445db676dc30a64,0x1200100110100,[.raw 2 0x1fdf5df 29 0x14381937193305320a311930052f1e2e0a24061804132317012c020304]⟩,⟨2,0x320e444561db2416889aa,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,0x46943bd1e82ed61ee9982,0x110101020011,[.raw 2 0x35ddff5 25 0x538053405300a2402210220041d02190f1101380203020206]⟩,⟨2,0x4a0f0ce4a12b8257ee7dc,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b0205381e34192d1e2c01270c0e0a0d550f]⟩,⟨2,0x4c4a3cfcb67e0fd57fb36,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053805350534052e052c021d0419021602150a060f15]⟩,⟨2,0x7a780a30f17687945a2ba,0x210010000111,[.raw 2 0x3df7fd5 32 0x1300201af3801e13601af3301af2b0229072810271420461d14185a1204f117]⟩,⟨2,0x43d9c8ad5d0be8d7ec7fe,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013502]⟩,⟨2,0x14592a7da930a9e79973e,0x1200100110000,[.raw 2 0x1fdf5ff 16 0x1380137012e022408012c0203020206]⟩,⟨2,0xbd43f9cc49b08bd36830,0x10110121100,[.raw 2 0x3dd775f 19 0xf380533052e0221041f021d0216050f013702]⟩,⟨2,0x28c3ffa76f612d99c285a,0x110101201100,[.raw 2 0x35ddf5f 23 0x12e020604053805340531052d0a22021d041a04191411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7522.length) := [(0x2bf6cc538abd299b1e2e0,3,40),(0x11a6e7406c48ae5fdddae,3,42),(0xc594a1e3a2917352159f8,13,22),(0xe3517fc6eb6ec010479e0,13,52),(0x1b65e905e41659ee7e3724,13,55),(0x18bc2e1fa857f98c6cc5c,14,31),(0x10da9a26cee0b8edeb5d0,15,22),(0xf30fd8be5472897d78650,15,46),(0x3c9dca0e6fc24318d53fa,16,55),(0x112f342f53eb58e998f880,17,46),(0x82106c3fbd152755ed50c,17,55),(0x18f6c44af996847f63ddc,19,32),(0x111d96fe499b8b96ecaf48,19,35),(0xcbdfbec73dbfe27aecf54,19,51),(0x1437188896eeaefef13fd2,19,55),(0x2b1dc7c2a4916c69eb6e8,20,21),(0x576b94142d5226b626454,20,22),(0x280273725bf4659f30e34,20,32),(0x1cdc8f692972513607896e,20,51),(0x6044af5a64b291c1ccba0,21,29),(0x211be83a2e457990f7350,21,31),(0x13dc7440ce9b044fd068,21,52),(0x2981aad10122579d382b8,22,25),(0x5dad2285dc77ba4d471a8,22,26),(0x145f6b7573313b663cf10,22,41),(0xaf51596c0a4d1fb25f268,23,56),(0xc65fe926689cdb51e52a,24,38),(0x2384b78e3a60a779b7198,24,46),(0x45249428acc1718c37afe,24,56),(0x375af013b19b1bdf35a4c,25,25),(0x57ba5a32c29ff487be4c4,25,29),(0x324f755b8b4a1426b0f678,26,46),(0x88cc8e3fc0c125e515ba2,26,51),(0x12191fd6a3f5eee0c1b8fa,26,55),(0xf91fb1e8e49007983292e,26,56),(0x20e47ec0b7e20647a8bde,27,39),(0xb585310bfc0069be4efe2,27,56),(0x354aba30f7658ea84be5c,28,29),(0x669c072149fe7481dc64a,28,51),(0x6ce8ea7d323211071f01a,28,52),(0x9eecc5bfade417a83d730,29,29),(0xbf91fd67d8715dce453d0,29,32),(0x7889cc6ac33203acd510,29,39),(0xe65349a68a7605341a62,29,41),(0x473da59bf1f59bb57f54a,29,50),(0x7fb116a356c342f154176,29,52),(0x2109f9437abefed3a1c5de,31,44),(0x166c642534692d193d366,32,43),(0x42722926ca38e9ad3ac8e,32,50),(0xd0e849560931ef52a0d04,32,52),(0x46f1a74de4554bb118a844,33,46),(0x1bf7807802cdf5ed58b9ec,33,51),(0x111ebc435e13a36c245990,33,52),(0x288fb7794854f2d68b6e0c,33,55),(0x12ed97319d1382a6578bc,38,46),(0x3093bc1bbabef04668d2,38,50),(0xd104ae35ef25f4baea46,38,52),(0x556e9cdd27faaa0f853d,38,54),(0xb19ceee09d63aec8dd9a,39,43),(0x2e3d4d2cfade5c14a7e2a,39,46),(0x2cf2bfcc00d14c70b60fa,39,48),(0x37978537d4aa78746151a,39,51),(0xf78c09fd2a8d658fad9c,39,55),(0x19072222b0ed920b444d5,40,50),(0xef98021a5390cf42ed4f,40,56),(0x3b1a56f481b3be7ad7497,41,46),(0x2d6d9a9ce05e2f0454c10,41,51),(0xb3e570bffee81720fa8,42,48)]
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
theorem conclusion : AffineWireTree.Solves t7522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7522

namespace W113Vega13.C00.N7526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a424,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38568,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,42395,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,75505,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,60072,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,17959,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,91881,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,8389,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,29015,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,38114,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,86601,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,19916,0x10210100100,[.raw 2 0x3df77df 8 0x136020137020c04]⟩,⟨2,25945,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,16716,0x10110200100,[.raw 2 0x3dd7fdf 10 0x1360201370223020c06]⟩,⟨2,6640,0x1101201011011,[.raw 2 0x177dd75 8 0x137020c04013602]⟩,⟨2,63533,0x1010210100100,[.raw 2 0x1df77df 8 0x136020c04013702]⟩,⟨2,13467,0x1101001211011,[.raw 2 0x177dd75 10 0x1370223020c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7526.length) := [(2818,0,0),(4359,0,1),(5588,0,2),(5354,0,3),(5006,0,4),(4340,0,5),(4915,0,6),(5255,0,7),(5209,0,8),(5034,0,9),(5317,0,10),(5005,0,11),(5511,0,12),(3619,1,1),(5989,1,2),(4784,1,3),(5161,1,4),(6181,1,5),(4944,1,6),(3682,1,7),(4608,1,8),(5739,1,9),(4132,1,10),(5614,1,11),(4908,1,12),(4026,2,2),(5163,2,3),(3978,2,4),(3764,2,5),(5503,2,6),(4395,2,7),(5087,2,8),(6171,2,9),(5325,2,10),(4709,2,11),(5081,2,12),(60849,2,39),(0x25cf0,2,46),(0x553dd,2,49),(0x182851,2,52),(2622,3,3),(5143,3,4),(4745,3,5),(4931,3,6),(5294,3,7),(5011,3,8),(0x15996b,3,9),(5312,3,10),(5127,3,11),(0x2043fc,3,12),(0x483f2,3,13),(0x2e8e7,3,20),(0x19abc,3,22),(0xd38fb,3,24),(18759,3,39),(44944,3,43),(0x365365,3,46),(0x4e40c9,3,48),(0x1b63b9,3,52),(0x1dbf17,3,56),(3182,4,4),(5876,4,5),(4149,4,6),(4739,4,7),(4585,4,8),(4522,4,9),(4467,4,10),(5781,4,11),(5361,4,12),(3450,5,5),(4695,5,6),(4335,5,7),(4797,5,8),(4919,5,9),(4091,5,10),(5711,5,11),(4941,5,12),(3165,6,6),(5714,6,7),(5724,6,8),(5393,6,9),(5754,6,10),(4268,6,11),(4572,6,12),(0x18318a,6,29),(3287,7,7),(5530,7,8),(4678,7,9),(6210,7,10),(4492,7,11),(4996,7,12),(2796,8,8),(5167,8,9),(5466,8,10),(4588,8,11),(4858,8,12),(2896,9,9),(4925,9,10),(4987,9,11),(4920,9,12),(20468,9,39),(0x12e0d6,9,52),(3099,10,10),(4482,10,11),(5024,10,12),(2936,11,11),(5342,11,12),(2695,12,12),(0x94d11,14,49),(0x56d85,14,52),(39292,20,43),(0x52692,20,56),(4739,22,39),(99400,22,43),(0x2c22c,22,49),(7153,22,52),(9214,24,39),(0x3e1a9,24,44),(0x8d100,24,46),(0x27692,24,56),(89800,25,35),(0x2c488,25,51),(14631,27,29),(77327,29,31),(0x46a13,29,43),(97625,29,44),(0x2128a,29,48),(90736,29,54),(0x3b33c,29,55),(0x69b7b,29,56),(0x1a71f,31,46),(0x3e926,33,46),(0x3492f,35,35),(0x12e6d8,35,43),(0x29f21,35,52),(0xf1760,36,51),(19503,39,51),(14535,39,54),(6974,39,57),(0x4379a,43,46),(0xe5ab0,43,51),(0x6aca4,45,52),(0xbf03d,46,48),(38540,46,49),(0x132648,46,51),(0xcc6aa,46,54),(0x124b81,46,55),(0x6a973,46,56),(0xcdac4,46,57),(0x4e0af,48,49),(0xa1d09,49,51),(0x47fbe,49,56),(0xc92b8,49,57),(0x863b4,51,52),(0xc88b3,52,56),(0x462bf,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9044,![1,1,4,0,-2,-2,-1,-2,0,2,-1,0,1]),(1390,![13,6,40,1,-16,-17,-5,-19,2,23,-11,3,6]),(471,![29,-40,4,10,-1,-35,-6,21,2,-15,23,-9,13]),(49155,![2,1,-3,4,3,-1,4,-3,0,1,-2,0,3]),(1127,![2,32,40,0,-1,-6,-3,-21,-13,7,-2,1,1]),(592,![3,11,-26,1,35,27,-40,-25,-20,-13,-27,30,15]),(62,![6,13,-8,-21,-14,40,23,-28,26,-4,-22,-25,-5])]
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
theorem conclusion : AffineWireTree.Solves t7526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7526

namespace W113Vega13.C00.N7527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x7111bf078df4070b7f8ea,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x22156065b51f1adba14178,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020196397d341930192f7d2c042a01270a1d0a193c0e1e0d02f717]⟩,⟨2,0xc85eac7b4fd33f5c7a004,0x100100211100,[.raw 2 0x37dfd5f 41 0x12b0203db3903db3605ee3402932c03290b280b270390231e2001be1d02ca19018c16039a150eba1b]⟩,⟨2,0x98dac21a1634d7e187f06,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x1b73e00144ec76957398a,0x1201101111000,[.raw 2 0x1f5d57f 27 0x14390a380534052f0a2b0127041d04190213081204112d17013002]⟩,⟨2,0x1cb6a1c818d9f8a447b50e,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3914330f302824021f021a02190a18040f3213012c02]⟩,⟨2,0xb27f760b792baf0c4bc6c,0x110101020111,[.raw 2 0x35ddfd5 30 0x733332317330322f032a32211e20421d1e1a14190a180a0e028919013902]⟩,⟨2,0x1cb8488f33702be021c9e,0x110101200111,[.raw 2 0x35ddfd5 27 0xa370534193319304b2e022a0e21021f081d1a1904154617013902]⟩,⟨2,0x13a24a8ea35d410a3f5b62,0x110121000111,[.raw 2 0x35ddfd5 38 0x37366e3301a53101a53001a52f372b0a2a3821162001d21f01901b019019220f07e31b013902]⟩,⟨2,0x6bc82a742a2e013461b6,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x32b78c4faf80e1c706a3c,0x120010000111,[.raw 2 0x37f7fd5 23 0x130021439053805360a340a33052e061d04150a090f13]⟩,⟨2,0xbf869dcd02784a1f5218,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x423e314337a218c83f520,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300214390a380534052f0a2b0127041d04190213081204112d17]⟩,⟨2,0x4936544645f7ed87498fa,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0xc296b43d2345d836a5a88,0x1001010121100,[.raw 2 0x1f7775f 23 0x1390202040539053405330a300a240220061d02190f11]⟩,⟨2,0x15017495163935552a3150,0x110101020011,[.raw 2 0x35ddff5 23 0x539053405330a300a240220061d02190f110139020204]⟩,⟨2,0x5c6343d6cbe1515a7256e,0x110021000111,[.raw 2 0x35fdfd5 27 0x1300206041e3905360a340a31052b041d06180617021402132815]⟩,⟨2,0x1a617b57351ce65dd8afa2,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x1424cad509dda6591d578a,0x1001010211000,[.raw 2 0x1f77d7f 27 0x139020a370534193319304b2e022a0e21021f081d1a1904154617]⟩,⟨2,0x28931da17ac6f586bd50a,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,0x18957b34482b4eca9639fa,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0x71f417f6005937f80e17a,0x1010210100100,[.raw 2 0x1df77df 8 0x136020c04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7527.length) := [(0x8242b782dad700aab9e18,1,39),(0x97103847babefad3a0c52,2,39),(0x140459753d6fdf7fa12dc,3,40),(0x464119ce0a7b4b33d9360e,13,52),(0x213483a8c7ff406674c5bc,14,14),(0x118c9e242ccdea59dd8ee0,14,27),(0x25fed1399e78b109e43d0,14,31),(0x29478d585100fc3b06ee8,14,55),(0x4afbe46d103bdd731aea2,16,43),(0x1c35cab2a72a07d954edc8,17,24),(0x161b2f748490c34343d9d8,17,43),(0x1fea90970cf667f94a777a,17,46),(0x10fc34e0b3925947fcceee,17,49),(0x612dd68469bbcd6404100,18,33),(0x1cd09049e9209b60ae5fc,18,51),(0x1d6ef3628abc4a1af89926,19,43),(0x2c4eaa589df4c21c86274,19,51),(0x277b7b61842c24229ffad0,20,51),(0x8f138b8e40ed83daf5750,21,29),(0x136f55d8e1ffde42fb7ba,21,39),(0x1cbd642f3052a6d1a74b7c,21,52),(0xfbbdbffa5632965f688ec,21,55),(0x7f576b88c7e17c3f90c4c,22,25),(0x55b104472304eb58ba668,22,31),(0x2a190a4efd5bd4cf3525d4,22,49),(0x46e6772d2bb66320c0a062,23,54),(0x3c3fba83862dd066756da0,23,57),(0x1c11356d6d26ea886f83fe,24,56),(0x19ba7a385b1472246866cc,25,25),(0x123f988fc311aef8038784,25,29),(0x66459ed2bc4d765508f8c,25,46),(0x2667f18db7eff0afafbfc2,25,52),(0x2fc63c2bd2e2f37d396aa0,25,55),(0x303cf73ed61be41e3fa9de,26,43),(0x3f48e788e1ca6d503c60e2,26,46),(0x219e6148efcfff52221b56,26,48),(0x41f4bb6ab7dfb955237b72,26,52),(0x78c3c83fdabbea6066e998,26,57),(0x531de0e6cbdbeb1f4532c,27,44),(0x14e043d1db817145156c06,27,54),(0x25546287de92b1acb3fe9c,28,52),(0x1b191e62872d21c9b4d454,29,29),(0x22c38d2f27d9fcaa74c610,29,32),(0x12bf9ea46d67c983c1252,29,38),(0x211c0164e0bd0b69b9b96,29,39),(0x748d954a152c0af83f7e8,30,46),(0x17e6eef01246d2be2a3ce,31,44),(0x144810114d6a5a6dc0a9de,32,50),(0x10a16f926645d7d09a29e8,32,51),(0x1462b92ca959eb3eb8f3a6,32,54),(0xb9a496fc12051075cc74bc,33,46),(0x8c8809a768616857c682da,33,52),(0x1005c59d7b82ceccee086a,38,46),(0x5444208ba17c29976a43c,38,50),(0x92098d0f566f142059a33,38,52),(0x3430bb07e2457a73493e,39,42),(0x11ebaf7f3d53fce27d536,39,46),(0xa032f12b42eebdc030599,39,48),(0x532b17865a83a25f0c921,39,51),(0x58b4bc21e37b6092a7d27,39,54),(0xbb1129316f1fdf3c17ee,40,50),(0xf52d5f00b6e0a357996,40,52),(0x5a596cd3eac0100381841,40,57),(0x8801abea2338684c55d7c,41,51),(0x418482cb6a7f7e7579d64,41,55),(0x5c8e4469901d7bbaac2ac,42,46),(0x3b7d4d3cb6a472feb5c07,42,55),(0x74e115db38445f890c515,42,57),(0xc75ba3272ba4c6f10f9a8,47,56),(0x430645a5cd944f93908705,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7527

namespace W113Vega13.C00.N7532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4a499f17b47,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x41b13326f8c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0138012c06]⟩,⟨2,0xaee37472adc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x42a98734340,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x56667acbf72,0x110101210100,[.raw 2 0x35ddddf 23 0x53c053b05360a2b0220021d0415020d0f110138020304]⟩,⟨2,0xa69b6b118ea,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x5630cd468f9,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x4f442dd116,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13c0138013006013b0209020306]⟩,⟨2,0x19733f163d8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0138012c06012b02]⟩,⟨2,0x60ae23bb39c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53c05380531052d052b021d041604150f11013b020304]⟩,⟨2,0x1848bc80d8e,0x1211010000111,[.raw 2 0x1d77fd5 14 0x13c01380130020908013b020304]⟩,⟨2,0x1789cf0e9d2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x25b22306ea2,0x1001010201011,[.raw 2 0x1f77f75 23 0x138020304053c053b05360a2b0220021d0415020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7532.length) := [(0x8d5fc7de7b64,2,49),(0x1ad5fca6aa94,2,52),(0x41f498557f2,2,56),(0x32326ee5b2ee,3,13),(0xa53c364e576,3,14),(0x88932829dee,3,20),(0x2fe738cb7b0,3,21),(0x1f78875e9e02,3,22),(0x3ce4d6e10d3c,3,29),(0x40c3fa0c9028,3,33),(0x4ea6eea0c81,3,38),(0xda850d0fcb,3,40),(0xb770bac8edc,3,60),(0x6828e3419140,4,45),(0x375f9ef8ccdc,9,49),(0x1a19a75d1648,9,58),(0x132d086c4ad8,13,51),(0x16515259e3cc,13,57),(0x116347feae0,14,44),(0x95b9f7250e8,14,48),(0x24eafaa3624,16,51),(0xb1942110650,20,48),(0x251641348ba,20,51),(0xa9a588568b0,22,48),(0x10fabb4e76b0,22,56),(0x1cd09cf307e4,24,43),(0xcea439cd1fc,24,46),(0xcba8bbeb8e0,24,48),(0x3cab4331d5be,24,51),(0x1e85511247a2,24,52),(0x2b546b79c9e0,24,56),(0x43dc5fec804,24,57),(0x21f30d6c5b16,24,58),(0x54e04b4024,25,29),(0x8ae18649ec4,26,29),(0xf4c1faed966,26,56),(0x160a4af9aa4c,29,29),(0x35cf8bbb10,29,33),(0x17906635344c,29,35),(0x1f56a826d4a0,29,51),(0x1dbc7043108,29,54),(0x148a5d846ad8,29,57),(0x7d2906e1a1c,29,59),(0x136ba4f861dc,32,54),(0x186d7ec742c4,32,57),(0xe966527358a,32,58),(0x984e314b6f0,32,59),(0x2e9f4cba9f22,32,60),(0x2b8a1b7ea9ac,33,46),(0x2e6be2ed874a,33,56),(0x68f94b567658,35,57),(0x3e69601fdfda,35,58),(0xdc5187d78b,39,48),(0x1b04ce42fb6f,43,51),(0x41fbc71634b0,44,54),(0x7529cb99b087,44,60),(0xe08cda17ed3,46,48),(0x15934bf235ed,47,48),(0x6b4f776d3cab,48,52),(0x2756d5bd67,48,58),(0x101f9e22a943,49,51),(0x70adcb107a18,51,52),(0xc59702658ce,51,59),(0x132d1213016c,54,54),(0x46dc869656,54,57),(0x46dc869656,59,60),(0xa86ae34fdca,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xab64fa132d0,![1,1,1,0,-4,1,1,-2,1,2,2,-2,0]),(0x9c55110f444,![1,1,-2,0,0,0,-1,0,0,3,-1,1,-4]),(0x40346c81a84,![0,0,1,0,-3,-1,1,0,-2,4,0,2,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7532

namespace W113Vega13.C00.N7534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb5af787cc0ff588c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x3e3b5d67be6326d76,0x110201010011,[.raw 2 0x35fddf5 18 0x13d013c01330130012f02030c013a020904]⟩,⟨2,0x94f5fd55a461063e,0x110101010120,[.raw 2 0x35ddddf 12 0x13d01330130060138020304]⟩,⟨2,0x11e2091ef75c24e90,0x110101011120,[.raw 2 0x35ddd5f 12 0x13d01330130020308013802]⟩,⟨2,0x520f5cd81a7afb876,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x30d188e47e493ab6,0x1001210101100,[.raw 2 0x1f7775f 18 0x13a020904013d013c01330130012f02030c]⟩,⟨2,0x28e757d904f38a01e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xe7614f853b452fdc,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x7697ecf71c947852,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13a02053c052c022102200218040d0a0d]⟩,⟨2,0x4af4d0ca2ef2e1e,0x110101200110,[.raw 2 0x35ddfd7 33 0x143d053c1e3b05390538053428332830232e0127081d0e153201461b012d020304]⟩,⟨2,0x84e92eadfa989942,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d020304013d0133013006]⟩,⟨2,0x41f1b75fd19ffac6,0x110021000111,[.raw 2 0x35fdfd5 16 0x1330130012c06013d013a012d020308]⟩,⟨2,0x6c2a7291da5b0336,0x110021001111,[.raw 2 0x35fdf55 16 0x1330130012c020308013d013a012d06]⟩,⟨2,0x27b57ca5c70233a4,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c04013d0139012d020308]⟩,⟨2,0x1ac16c9f501e075e8,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0xa3a573a7848cca9c,0x1001010200111,[.raw 2 0x1f77fd5 12 0x138020204013b020a020306]⟩,⟨2,0x838afd7d31a9f2f8,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53d05380a360533052f1422021d041a06160215060e1e17013b020304]⟩,⟨2,0x6c6bd3a94f588d7a,0x110121001110,[.raw 2 0x35ddf57 12 0x1330131012c020308012d02]⟩,⟨2,0xc79300a7518afe40,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c020906013b020304]⟩,⟨2,0x1241b7624c18f9aca,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x1507feca4961eac82,0x1001010100021,[.raw 2 0x1f777fd 12 0x13802013d01330130020308]⟩,⟨2,0x123b7787d969c94de,0x1001010101021,[.raw 2 0x1f7777d 12 0x138020304013d0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7534.length) := [(0x1b5ade71687dbf5d28,3,13),(0x176c78fdae3eb8e34,3,26),(0x27b5fe174dce80b42,3,38),(0x16dedf5cd594b70ac,3,40),(0xcd892c139d998ba38,10,54),(0xdbb129c56395f828,13,33),(0x4d8acf7efc37e691a,13,45),(0x213f3cf575f81211e,13,47),(0x233160a10e82db718,14,14),(0x5a36fe0cb028ceda,14,39),(0x811ab3f6fc7c91d6,14,44),(0x19e3f984fa51ebb8c,14,48),(0x40f2c6084c0c699f6,14,52),(0x1b881ec4e2bbc9b7e,14,54),(0x1f2c7fbf1220ca50,16,48),(0x278ed76688ec8ad0e,16,51),(0x17be4816a4e18290,18,35),(0x1f1a61981dfc13aa4,19,51),(0x1f1a61981dfc13aa4,20,51),(0x65a4e6939c8798,22,31),(0x3253e4ee0eccab66,22,39),(0x3023a812d43dc815c,22,52),(0x4842143822b4ed140,22,58),(0x7ada6d76e4d9727d4,22,60),(0x42531f36acafe1c0,24,38),(0x12d03a9e7fd36b44,24,39),(0xbe7710749f45e7c,24,40),(0x558a1f1b1124de6ee,24,46),(0x4c2f9c967dc40eaa6,24,47),(0x626390776a40f828c,24,54),(0x65e1f726415f69d88,24,58),(0x1079aef5b88f70410,24,61),(0x4d17c2e627ca57a8,25,29),(0x2988de965e4fafe4a,25,45),(0x7cf6adc8a69eda7a8,26,43),(0x2ce97d0da15f33f62,26,52),(0x213f3cf575f81211e,26,60),(0x93427cfa768f4cc4,28,51),(0x472a01859ec808ca0,29,29),(0x14655d5ec0e16d02e,29,54),(0x1486f82acceb324e4,29,60),(0x13daf05b11f32e65a,31,48),(0xb9b322bb45b1b80,32,40),(0x7ba982b26974a0c0c,32,46),(0x15ef981e219696834,32,47),(0x76bda6e0932840d7c,32,52),(0x35693f5367b5dd646,32,54),(0x52b483b16e09d4fea,32,57),(0x43af64c16fe9c9e6a,32,58),(0x3707da61fa7ba83e0,32,59),(0x95133ba4fc23bdefe,32,60),(0x761540e22b86a8c4,33,47),(0x6cece32985f3c767a,33,52),(0x101d182bf5279371e,35,57),(0x10850cc81c784a2a,39,48),(0x257a6865177970f,40,45),(0x649829933380dcd3,40,48),(0x858d0de38f5be50d,40,51),(0x967ac0b270396d,41,51),(0x26ed91b71f7666e7,42,48),(0x6e46fe83ee9f19e77,45,59),(0x475d69faee192d9db,48,48),(0x16a8bc8f8d610dd00,48,49),(0xf6ca14bb717797f66,48,52),(0x195ea150fe2737610,51,52),(0x3707babe11406daf2,51,61),(0x18792f2221e6bc5f53,57,61)]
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
theorem conclusion : AffineWireTree.Solves t7534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7534

namespace W113Vega13.C00.N7535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8f8edde514b920,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x33f4903c3f8a38,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x408c0615ac0398,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0xf9b7d819ab710,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401330131012d06]⟩,⟨2,0x1c516480388068,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x10f72a7b0a3db0,0x100101211100,[.raw 2 0x37ddd5f 21 0x53b0a3902210220021a0218020d0f0f0138020a04]⟩,⟨2,0x3c994376d4c1f0,0x110101210100,[.raw 2 0x35ddddf 33 0x53b0f360a3305310530052f0f2b0a230820061d06150411060d281b0138020304]⟩,⟨2,0x82de931db7c1c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x160e4a1d3a8104,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x163f75feb8c964,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5330531052d0a22021d04160215020e0f11013b020304]⟩,⟨2,0xd9d01fb604030,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013b02]⟩,⟨2,0x109fae41a07c28,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c020906013b020304]⟩,⟨2,0xa86019691a18c,0x1001010201011,[.raw 2 0x1f77f75 33 0x138020304053b0f360a3305310530052f0f2b0a230820061d06150411060d281b]⟩,⟨2,0x7211b4851b700,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040133012e012c06]⟩,⟨2,0xef4eacccc83f0,0x1011010210011,[.raw 2 0x1d77df5 10 0x12d020a020106013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7535.length) := [(0x756b919f61c238,2,20),(0x28f9e16017570,2,39),(0x11c2849ad012ac0,3,13),(0x441e4e61b6f754,3,38),(0x4c0f84578b4d4,3,40),(0x67e6efb7f2ac,3,41),(0xd629a6371d1d10,3,47),(0xcebfb56bf5a050,4,59),(0x60848b58d21af2c,4,61),(0x22e4ddcb89ddb78,9,29),(0x1e831a14986e038,10,54),(0x8b7ccfec2b144c,10,57),(0x29a03c9ffcd8b88,10,61),(0x16805264ad300c0,12,26),(0x6dd7b3020b760,13,25),(0x3ec15caa87f4ae,13,51),(0x149ca3dce4e040,13,60),(0x39b4eab9be5478,13,61),(0x286f648c2c6e40,14,14),(0x3ccdb9b1e0a14,14,39),(0x1d4d732d63e678,14,49),(0x16477c7f558a80,14,54),(0x62c0a4fe8ac278,16,48),(0x2e6e671d8561ca,18,51),(0xedda897b382d4,19,51),(0x30c2e25489c7d0,20,22),(0x7bd1692aab4ace,20,51),(0x7265e3aee089b8,22,33),(0xb4cbf5fd0a860,22,49),(0x15c380937c97e0,22,51),(0x1981c098b463f8,22,58),(0x15dd94114748898,22,60),(0x37b10c171c78,24,46),(0xa5a06f039604c,24,52),(0xc85d93546f1b6c,24,56),(0x99a9858de657e8,24,58),(0xd3892d0579450c,24,59),(0x469f8c50dcb1f4,24,60),(0x356cf56814977c,26,43),(0x385be4326a3b8c,26,52),(0xc3fd159687ac40,29,29),(0x81c2cc1a1ee108,29,33),(0x29db315b8d62470,29,35),(0x746af280f1fa2a,29,51),(0x259e5bca697578,29,57),(0xdcfb88fed563ac,29,60),(0x38e6ef90d1cc30,32,44),(0x8533f533291be8,32,49),(0x17c4ddf4db4d78,32,51),(0x326e4c3ba6900,32,54),(0x5bf4620cb9fb54,32,57),(0xdff8dc23cd7ee4,32,59),(0x3e4b4b91fa83e8,33,35),(0xa0edb4aa492e7c,33,46),(0xa7974830383314,35,57),(0x32a20bf59d4948,35,58),(0xa5e1ca55e8fc90,35,59),(0x14d01e4ffe6c5c4,35,61),(0x194d2dc84a6f24,39,48),(0x19aa0185109ae4,39,51),(0xe299494397f66,40,48),(0x1601907e8b7743,40,51),(0xf6e19c7c5ae62c,46,51),(0x1703e08689fb558,47,48),(0x11cea8ec3df4143,47,51),(0x6e0c0fee3f5534,48,52),(0xb67642a6cbd638,48,53),(0x9d1d8a29629a62,48,61),(0x2821624df18dbe,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5c0b9d9e4a9950,![2,2,1,0,2,0,0,-1,-1,1,-4,0,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7535

namespace W113Vega13.C00.N7536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x33f47bf4c04a643da42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e4ce233cbb1aa0475a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x197c3b4ce3e8ad5375e,0x110101001112,[.raw 2 0x35ddf57 32 0x1913b01e6391e381e3673341e30012a6621161f2e1d0a160c1503c719012d02]⟩,⟨2,0x3f27df0aa12295a998,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020138020a020606]⟩,⟨2,0x1e0b2c38482d8b5a0a8,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13a020530052c0220021d02190218020d0a030a11]⟩,⟨2,0x16a37b5f07cc65f4196,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x10450a6bbb74145276,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6f720595a774ae73b8,0x111021010011,[.raw 2 0x357ddf5 21 0x530052c0220021d02190218020d0a030a11013a02]⟩,⟨2,0x12c036a0b9dedd5fb5c,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0xe3a5fe16ed9b6d6226,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x16bfe3734f54fc0fa3c,0x1001010110002,[.raw 2 0x1f775ff 32 0x12d0201913b01e6391e381e3673341e30012a6621161f2e1d0a160c1503c719]⟩,⟨2,0x569582b93735c0e47a,0x1001010111002,[.raw 2 0x1f7757f 25 0x12d020304053b0a390538053605340f330f30081d020e1413]⟩,⟨2,0x10a4d43b116eb259410,0x110101210100,[.raw 2 0x35ddddf 25 0xf360a330a300a230620041d02130411040d19130138020304]⟩,⟨2,0xfbb57a78a24a7b078c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x305500c810a3afb5c,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401330131012d06]⟩,⟨2,0x1a9292320a3cd968646,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0xc38f1b0dd01bbd9522,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x487eb7e41e3222ca64,0x110101200110,[.raw 2 0x35ddfd7 31 0x14390f3805360a3437332d310f300a2e01275a231a1d06154619012d020304]⟩,⟨2,0xcfaee7eeafdb68e1b6,0x1011011200011,[.raw 2 0x1d75ff5 10 0x138020a020606012b02]⟩,⟨2,0x2e81df78a81075daf8a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7536.length) := [(0x1f9aa14c4ab99d7751c,3,38),(0xe92283e42dc65d777c,3,40),(0x4c5789ce6ecf1ce6ae,3,41),(0x12afe62760881989d88,13,13),(0x158286cb5120a218102,13,47),(0x5f66299549f02fc754,14,14),(0x4ede262e7773e8c292,14,39),(0x288f2e82221bda46a3e,14,48),(0x2d917ab0d06da2856e,14,49),(0x5a306d99ca142f39298,14,59),(0xc338c0005fd12ba794,16,51),(0x38f649c7224e0884c2,16,59),(0x54e90095b589d21922c,17,43),(0x6795f1d36705d0ede4,17,48),(0x20be4794f3c9820d1c4,17,49),(0x254f5d2b8dfb12441e,18,48),(0x30b20b87908f3bb4db8,18,51),(0x7037de214a9a80e4f4,19,59),(0x7932966ee778b24f88,20,24),(0x5a0af63ce275a3df5a,20,59),(0x3161cdad9ad20445cc,21,29),(0x167d5164b3f9417f462,21,55),(0x1db49e27fa997f5c804,21,56),(0x744b7ea069677abfd4,22,29),(0x1d1bb8c4dd2fd92f534,22,49),(0xb3acee39d68b6e8e04,24,29),(0x176bb0b3188c763f47e,24,46),(0x2a7ac8e31a18ef74e50,24,52),(0x3b3d016cf0b1af8cf36,24,56),(0xb3bf944199b8b2596c,25,25),(0x4b9cca59fcfb4c79f8,25,28),(0x4f35a6056162c8bc090,25,29),(0x52ed812f3000606c08,25,32),(0x8f62a0bb5b861bb16c,26,29),(0x3b90a24d9d30c90ea30,26,46),(0xcf38e6c0c9f5cf5cd66,26,56),(0x103a9d7595f13e8c3de,26,57),(0x500c15b39ae4d32922,26,59),(0x1ad915de41c5ec4689e,27,59),(0x6f63f7ba0602e8fa408,29,29),(0x354fa2ce7a20504994,29,39),(0xaa55aec725f131a172,29,44),(0x15df825325a01b596de2,29,57),(0x63eebfd34c97bdeced2,29,59),(0x174e2c5d64f4b6e2b4,30,54),(0x702f0c557f695382388,31,59),(0x13bd9ecd2a4111acaa8,32,32),(0x14c4a758673e2c951c,32,39),(0x1832f9776ec7d407a8,32,40),(0x1fd6f5adf49f384004a,32,44),(0x8ac6b20b4c8d12ca30,32,57),(0x7c464e510bc03bc008a,33,46),(0x15486a747bbf3bdf0fe,33,59),(0x98c25aa35f71172792,35,38),(0x211cd07b96ddb726ba,35,39),(0x65b80a98b422aa58ba,38,57),(0x8e8711fea281caf95,39,48),(0x1616afa70a60158f1d0,39,51),(0x712364cecf94feb6a0,39,54),(0x3518a7312240e111a2,39,57),(0x8200ddea22401f4d13,39,59),(0x59412c4912615f1210,40,51),(0x54fc4953cd39cada06,40,54),(0x5c7ee5c65f75bac4b9b,43,43),(0x1de08e8f246418476eb,46,48),(0x31825f33b25924f7ed8,46,49),(0x38a2ffaa37972b2e1e2,47,47),(0x10ab57d2e30956a72f19,48,52),(0xb5adf45843b1fb9e2b3,49,57),(0xc946a132da0485ee45b,54,54),(0xeac3ed4545d778cdf1f,55,59),(0x71ad11d9128860d3770,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7536

namespace W113Vega13.C00.N7537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xadf1b40dddce1d46ea,0x1000110121100,[.raw 2 0x1fd775f 12 0x1330131012d020308013a02]⟩,⟨2,0xe3d11a26cc549f2aee,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x120677dfbfdd425136a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xddd7b92d2e6332d2d0,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013502]⟩,⟨2,0x364c92819f8341e4da,0x111001020011,[.raw 2 0x357dff5 12 0x13a0201330131012d020308]⟩,⟨2,0xb6d32327f25785dc0,0x121001011011,[.raw 2 0x377dd75 10 0x13a0203040136020c04]⟩,⟨2,0x1910ea03b6d2289886,0x1000110120100,[.raw 2 0x1fd77df 12 0x1330131012d06013a020304]⟩,⟨2,0x7ec50192478c746802,0x1000110101120,[.raw 2 0x1fd775f 12 0x13801330131020308013a02]⟩,⟨2,0xcbe2ff55887c5bda38,0x110101010120,[.raw 2 0x35ddddf 12 0x13a01330131060138020304]⟩,⟨2,0x2d67c619263f323210,0x110101011120,[.raw 2 0x35ddd5f 12 0x13a01330131020308013802]⟩,⟨2,0x733f7590395901f5ec,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x1931e979da0c04edc,0x1210110100,[.raw 2 0x3f775df 19 0x53a053905360530021d021906180a0f013402]⟩,⟨2,0x7be06bdaaa5eab0bba,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020a390f380536053401270a2308210a20021d02161e012817]⟩,⟨2,0x62e855aab07e9e8a44,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013a01330131020308]⟩,⟨2,0x2fda41f6685086355a,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d020304013a0133013106]⟩,⟨2,0x33c7128e6cf04b50be,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0xf961b70f72f5a87bca,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x72c1b1c163bbc90008,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x75d22d3e88ce63c42,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201330131012c020308]⟩,⟨2,0x1f31c6c0d7b4135a5c,0x110121001110,[.raw 2 0x35ddf57 12 0x1330131012c020308012d02]⟩,⟨2,0x1ceeade5bf7c461f48,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13a013801350133012c0a012b02]⟩,⟨2,0x1f16a84d513496e7ba,0x1101001211011,[.raw 2 0x177dd75 27 0x53a053805370a34052b1423021a02190411020d0a031417013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7537.length) := [(0x1a03bde7712307f3184,3,13),(0x66a7f3a2d9fd8325abc,3,21),(0xe908dcce3c4d926248,3,33),(0x140c21ebf2ac63b2edc,3,40),(0x5f71fbd15b48e82938,13,52),(0x14f1e51d973b818b68,14,14),(0x7952fb4b412a013544,14,20),(0x14afdcc244b80004a0,14,46),(0x3dc3cbd982fe412b5de,14,48),(0xa4ea058ffa076eabd8,14,49),(0xca386b18e4764d740c,14,52),(0x2a6bb442e2e7c5ff88,15,52),(0xacad5f133326024b28,15,57),(0xe90b0d9f95b665953a,16,46),(0x17feef2b4a325a60006,16,51),(0x31a1d0b430f77adbe2,17,46),(0x4286bf69151876304e,17,48),(0x21fe6af877cc8d6f3b0,18,51),(0x14c295da137c59e8e6,19,57),(0x69420a98f4623000f0,20,20),(0x677302bed426ea0ec8,20,22),(0x19be60230f479f056,20,39),(0x4e4ad62374e8365890a,20,57),(0x2e3476591200f0cf00,21,56),(0x1dd2ab38611400d1a80,22,24),(0x2130b945741ede69598,22,48),(0x37a051740d21eb05e6c,22,49),(0x269ddcbb650f90648c8,22,52),(0x1f8886d8c48d03cb4ba,22,56),(0xbf6966aed27b98bf02,23,54),(0xc072413cd99f077678,24,29),(0x32269d52ad87db67530,24,48),(0xb3dec60514929bfdc,24,57),(0xc46ddfdee80c94982e,24,58),(0xc4114983928027bb44,25,45),(0x13b9466ddb33ef84f7e,25,54),(0x4ad67b48a591c8ba42,26,52),(0x204221cbe0ab92a4290,26,57),(0x2bc792752266380c31c,29,29),(0x13a8bd6131a857d61a8,29,57),(0x16259aabac77bc9a26,32,47),(0x27cf13fb35f32f3f6ac,32,52),(0x884baa336766c5b64,33,33),(0x4da163ef074ad953b2,33,43),(0xf355ba654798f0764a,33,46),(0xa55344799c3fd4eae4,33,57),(0xd8aad4b62f84086d4,35,40),(0x817841328d31c543ea,39,51),(0x43e0c72aa47129ef6,39,56),(0x510094852a33a9f632,39,58),(0x49240f7e73ca1f7f83,40,51),(0xe5200e1acfde72c04,40,54),(0x23693e289ddb484a3a,41,51),(0x106cebf06179a01214,42,57),(0x685ef67eebceb5ccf31,43,43),(0x3b72f514aaee5c8d443,43,51),(0x118bce367f64727390e,43,57),(0x1c29e6e1c7ff1d650a7,45,45),(0x2dbd2e30d485ed284b0,46,48),(0x25c04cf5eabc47e0639,46,49),(0x1536a6c4be698128f13,47,47),(0x10b23c5fe6fea18e55e,47,57),(0x6982c75406ffad7eba1,48,52),(0x523b68ea3870156f3d5,49,51),(0x3d0bba56b5ea708cf81,49,57),(0x12adddee63fb5864458,49,58),(0x4260988df05a1d59291,51,56),(0x5d2b7bdb33f848e41ac,54,54),(0x393c1e80733db8d4436,54,57),(0x176a533c549f3d7fad4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7537

namespace W113Vega13.C00.N7539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,60164,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x215cb,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf3a0539052b0221022002190218020d0f11012c02]⟩,⟨2,69352,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,26231,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,1909,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,51834,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,7713,0x110101201110,[.raw 2 0x35ddf57 12 0x133012e012c020108012d02]⟩,⟨2,0x1c229,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1be6e,0x110101210100,[.raw 2 0x35ddddf 33 0x5390f3605330531052f0a2b0a230c20041d041902130211060e231b0138020304]⟩,⟨2,36203,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x1d57d,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,38889,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d020133012e012c020108]⟩,⟨2,4237,0x110121001110,[.raw 2 0x35ddf57 12 0x1330131012c020308012d02]⟩,⟨2,88551,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,88008,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,36447,0x1001010201011,[.raw 2 0x1f77f75 33 0x13802030405390f3605330531052f0a2b0a230c20041d041902130211060e231b]⟩,⟨2,4093,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201330131012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7539.length) := [(6662,0,0),(12929,0,1),(12737,0,2),(12953,0,3),(13384,0,4),(13254,0,5),(12929,0,6),(12199,0,7),(13927,0,8),(13328,0,9),(12336,0,10),(12570,0,11),(12534,0,12),(6312,1,1),(13550,1,2),(12951,1,3),(13173,1,4),(12695,1,5),(13426,1,6),(12860,1,7),(13442,1,8),(13547,1,9),(13055,1,10),(12587,1,11),(12519,1,12),(6658,2,2),(12961,2,3),(13027,2,4),(13246,2,5),(13394,2,6),(12018,2,7),(14091,2,8),(14055,2,9),(12389,2,10),(12171,2,11),(12603,2,12),(6493,3,3),(12941,3,4),(12963,3,5),(12988,3,6),(12968,3,7),(12960,3,8),(12975,3,9),(12978,3,10),(12979,3,11),(12970,3,12),(0x3b0e4,3,15),(24035,3,16),(0x2a931,3,18),(0x22de5,3,23),(0x18e9e,3,26),(0x36358,3,30),(2579,3,39),(0x2ab53,3,55),(6143,4,4),(12722,4,5),(12201,4,6),(13829,4,7),(12201,4,8),(12490,4,9),(13270,4,10),(13342,4,11),(13138,4,12),(6262,5,5),(12663,5,6),(13736,5,7),(12142,5,8),(12502,5,9),(13440,5,10),(13416,5,11),(13145,5,12),(6092,6,6),(14064,6,7),(11306,6,8),(12117,6,9),(13555,6,10),(13753,6,11),(13719,6,12),(0x1a928e,6,46),(0x98a80,6,57),(5788,7,7),(13837,7,8),(13079,7,9),(12521,7,10),(12765,7,11),(13163,7,12),(5881,8,8),(12677,8,9),(13023,8,10),(13847,8,11),(13192,8,12),(6703,9,9),(12778,9,10),(13232,9,11),(12930,9,12),(0x1e125f,9,48),(0xe6c76,9,52),(6462,10,10),(12914,10,11),(13316,10,12),(6079,11,11),(12512,11,12),(6403,12,12),(79072,13,46),(0x2bfd3,13,51),(25551,14,14),(0x4a6bb,14,44),(30036,14,48),(10165,18,57),(2420,22,44),(90896,22,52),(27496,24,43),(0x34a9b,24,46),(0x53ae7,24,56),(0x1ee5e,24,58),(20147,25,57),(0x8eff0,26,56),(0x2a123,26,58),(70448,29,29),(58640,29,33),(0xcac7b,29,35),(0x6e3a9,29,43),(73120,29,45),(0x3a72e,29,51),(0x4742b,29,55),(0x31991,29,56),(0x4828a,32,46),(31016,32,54),(0x208d6,33,56),(0xaf39e,35,58),(48336,39,51),(57192,40,51),(0xb99bb,43,46),(0x1ef161,43,51),(0x5e621,43,58),(0xb554a,44,46),(0x3e42f,44,54),(4881,44,57),(45479,45,57),(0x19a0b,46,47),(0xd6ffa,46,48),(0x6edf7,46,49),(0x1dff8,47,54),(0x4d173,47,57),(0x1159cb,48,52),(0x70ff6,48,56),(15005,48,57),(0x9b0e1,48,58),(0x81e78,49,51),(0x1e726,49,54),(0x67291,51,52),(4834,51,56),(0xe009f,51,58),(0x2aa70,52,54),(0x5060d,54,54),(0xa3392,55,57),(90134,56,57),(0x1581c2,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(562,![4,28,40,0,-16,-6,-5,-20,11,31,-13,-6,0]),(436,![40,-2,-1,0,13,2,-28,-12,3,-18,-21,2,-1]),(313,![0,3,-32,0,-3,16,-6,9,40,20,-11,-38,-33]),(258,![1,-40,0,0,11,-15,17,30,3,-1,22,-12,-21]),(1575,![5,-13,-15,0,40,5,-21,-5,-8,-28,-12,8,0]),(349,![27,3,-10,0,-3,-3,-40,7,35,27,-23,-17,-38]),(894,![19,9,17,0,-25,-17,-40,39,-36,-15,11,17,4])]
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
theorem conclusion : AffineWireTree.Solves t7539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7539

namespace W113Vega13.C00.N7540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2df32,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330131012d020308012c02]⟩,⟨2,4828,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,47491,0x110101021110,[.raw 2 0x35ddf57 12 0x13a01330131020308012d02]⟩,⟨2,0x2a9ef,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,68420,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013a01330131020308]⟩,⟨2,46135,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d020304013a0133013106]⟩,⟨2,9081,0x111001020011,[.raw 2 0x357dff5 12 0x13a0201330131012d020308]⟩,⟨2,28225,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a020c040136020304]⟩,⟨2,91070,0x110101210100,[.raw 2 0x35ddddf 31 0xa3a0539143605330531052f0a2b0e20041904130211060e28190138020304]⟩,⟨2,7503,0x110101011120,[.raw 2 0x35ddd5f 12 0x13a01330131020308013802]⟩,⟨2,34668,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,71525,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,69060,0x1000110121100,[.raw 2 0x1fd775f 12 0x1330131012d020308013a02]⟩,⟨2,6611,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013502]⟩,⟨2,73218,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,17261,0x110121000110,[.raw 2 0x35ddfd7 12 0x1330131012c06012d020304]⟩,⟨2,30233,0x110101020110,[.raw 2 0x35ddfd7 12 0x13a0133013106012d020304]⟩,⟨2,28576,0x110101010120,[.raw 2 0x35ddddf 12 0x13a01330131060138020304]⟩,⟨2,3310,0x1101201011011,[.raw 2 0x177dd75 8 0x137020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7540.length) := [(6799,0,0),(14783,0,1),(14115,0,2),(14474,0,3),(14627,0,4),(14946,0,5),(14970,0,6),(14253,0,7),(14381,0,8),(15337,0,9),(14568,0,10),(14858,0,11),(14550,0,12),(7116,1,1),(14984,1,2),(14559,1,3),(14404,1,4),(14199,1,5),(14253,1,6),(14668,1,7),(14320,1,8),(14450,1,9),(14735,1,10),(14733,1,11),(15233,1,12),(7467,2,2),(14564,2,3),(14346,2,4),(14507,2,5),(14649,2,6),(14312,2,7),(14658,2,8),(15178,2,9),(14497,2,10),(14607,2,11),(14583,2,12),(7309,3,3),(14522,3,4),(14605,3,5),(14574,3,6),(14576,3,7),(14622,3,8),(14575,3,9),(14567,3,10),(14571,3,11),(14603,3,12),(0x22a1b,3,15),(0x185e7e,3,24),(21950,3,40),(0xc518c,3,45),(0x1d9ac1,3,48),(0xd50cc,3,49),(0x1916a1,3,52),(0x1603f1,3,56),(7330,4,4),(14541,4,5),(14587,4,6),(14642,4,7),(14504,4,8),(14430,4,9),(14615,4,10),(14635,4,11),(14627,4,12),(7256,5,5),(14392,5,6),(14793,5,7),(14525,5,8),(14057,5,9),(14672,5,10),(14550,5,11),(14786,5,12),(7157,6,6),(14747,6,7),(14451,6,8),(14187,6,9),(14618,6,10),(14532,6,11),(14786,6,12),(0xa3089,6,57),(7217,7,7),(14560,7,8),(14714,7,9),(14545,7,10),(14577,7,11),(14389,7,12),(7172,8,8),(14682,8,9),(14725,8,10),(14765,8,11),(15111,8,12),(7040,9,9),(14517,9,10),(14393,9,11),(14631,9,12),(0x764af,9,49),(7219,10,10),(14390,10,11),(14152,10,12),(7141,11,11),(14084,11,12),(6728,12,12),(0x63c8e,12,56),(8368,14,39),(0x1896c,14,48),(0x42f93,14,49),(0x5b29b,17,46),(82904,17,56),(9564,22,39),(6850,22,44),(0x2d519,22,49),(0x1d41a,22,52),(16744,24,46),(0x39ee7,24,54),(0xaaef4,24,56),(0x325d3,25,51),(0x37afd,26,52),(78629,27,46),(97181,29,29),(0x86d9a,29,43),(64673,29,49),(0x1ba29,29,51),(16505,29,54),(4988,29,55),(0x20dff,30,46),(0x487a7,31,46),(6546,31,54),(0x32bef,32,46),(0x209b4,33,46),(0x21d82,33,49),(0x91992,36,51),(185,38,46),(22165,39,46),(0x21376,39,51),(24593,39,56),(64173,39,58),(17381,40,51),(0x6634c,43,46),(0x3875ad,43,51),(72764,43,56),(0xebaf4,43,57),(0x1a6da,44,58),(0x121b55,46,48),(0xe8c02,46,49),(0x4e587,46,55),(31605,48,48),(0x933a0,48,52),(0x1fd585,48,56),(0x88dea,49,51),(99348,50,54),(0x125c3a,51,52),(26345,51,56),(0x1601fb,51,57),(0x794b7,52,54),(20461,52,56),(0x1b1f7f,52,58),(0x638f4,54,54),(0x204ef,54,55),(0x28aea,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1194,![2,-18,-40,0,13,20,6,10,-6,-23,6,1,-8]),(714,![27,16,6,0,3,-4,-1,3,21,-19,-13,-21,-40]),(728,![40,-27,18,0,-5,-24,-22,16,-9,-33,10,3,30]),(0x250cc,![0,0,0,0,3,1,-4,-1,-1,0,-3,1,0]),(55082,![0,1,0,0,-4,3,-2,3,-1,1,-1,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t7540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7540

namespace W113Vega13.C00.N7543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4f22fa7566409ff206,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0xd15b041a7dc92ff64,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x3a5d96fb0f1716c4be,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401330131012d06]⟩,⟨2,0x61dac34387673a232e,0x110101001112,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x4265aa012c1dbe4496,0x110101001102,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x20addcf5d9249ce8d2,0x1020010101100,[.raw 2 0x1ff775f 24 0x137020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x373f8fb54bf58420c2,0x1021010101100,[.raw 2 0x1f7775f 27 0x13702090203060538053705340530052b0a24081d021914030f13]⟩,⟨2,0x42d56a716a86a8704a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2276e72dab63e0354c,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0202c5377d3602de3401e12c06280e273220018c1d281c02ca19281701be16641509971b]⟩,⟨2,0x5d76a6e04e5fa2432,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x4fa69bc5c07082670,0x120101010011,[.raw 2 0x37dddf5 27 0x538053705340530052b0a24081d021914030f1301370209020306]⟩,⟨2,0x2c64d4bc15dee3742e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020104]⟩,⟨2,0xe43830bc3219a2ce,0x110121000110,[.raw 2 0x35ddfd7 10 0x131020604012d020304]⟩,⟨2,0xd2206b1c5f0e3ec9c,0x1010010201100,[.raw 2 0x1df7f5f 21 0x137020304052e052b021d021b041902120a010a0f]⟩,⟨2,0x91f8fa8ff937818fa,0x1010010200100,[.raw 2 0x1df7fdf 23 0x13702052e052b021f021d041902120a090a030a010a13]⟩,⟨2,0xe9b3cd3c46b1d332a,0x1021010100100,[.raw 2 0x1f777df 25 0x1370209040538053705340530052b0a24081d021932030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7543.length) := [(0x602674fe274df82460,1,14),(0x86f9d2fb2d4095e824,1,17),(0x1fc53cfac862a79828,2,39),(0x1132c885ae25d276df8,3,23),(0x4ca4f09d5af087e8d30,3,33),(0x2aa347b596a265e5cc,3,40),(0x3056fe60b5e3611516,3,41),(0x1253ad200f3b78dc65e,3,47),(0x55caf6fbbcc6e76cccc,3,53),(0x412951bff98b339914,9,39),(0x378dadbae0da6dc74,13,29),(0x6de4d329ce424df5c,14,22),(0x3f050ade3cc15c3cbe,14,48),(0xb8c356853d4b5bb7ca,14,52),(0x83514d5872d65470e,15,55),(0x200c93c9db83f6cbb8,17,26),(0x1a5ea66e188c162be6,17,43),(0x56854cc227c32256d4,17,46),(0xbedef900eddc88558,20,24),(0x68bd693b1dbba90f4e,20,49),(0xa0d7cc8c6ba207c422,20,55),(0x3505000bba8e594d84,21,49),(0xc677f9fab8426a116a,22,48),(0x2e828f6703235a974,22,49),(0x55936c26b9e50bd448,23,29),(0x3abcf1f81473154078,23,54),(0x3fb5515f305aed1d4,24,24),(0x86ad0cf35a332fa08,24,39),(0x3e6860421842bb31c4,24,51),(0x56f8701287f568feda,24,52),(0x3caf33f67f4618912,24,54),(0x38efa105df360d4aa0,24,55),(0x5e8bf10c71615be07c,24,57),(0x61e380bed65566d780,25,25),(0x2319e9b38636e7d430,25,29),(0xadad00a4a4ced1b28,25,43),(0xb0d9b5773077b6a4a4,25,44),(0x195b87ff2e4ac86f8dc,25,55),(0x7d3754c61a8af08c90,26,43),(0x187c390555597c688,26,48),(0xbbba59789c67ef3ca,26,52),(0xfcb6b1ecf863c16944,26,55),(0x670507555e5d5c950c,29,29),(0x48f00cc4367370202c,29,31),(0x26ebfb6ee8d6308a24,29,33),(0x66453415577959d0,29,40),(0x133175443999865422,29,54),(0x128aeaac91c1c3c90cc,29,56),(0x4d45449b4fc8b2d24,31,57),(0xab2ab0afaaaf98324,32,36),(0x7888d022037ed56a4,32,51),(0x75f65b0518ef8e6ef6,32,52),(0x6c41cad6a7bde3f698,32,55),(0x97bc0b77a2fdb1dec,33,33),(0x8248c869fe04505bc2,33,43),(0x17ad00552a0442f421a,33,49),(0x141f0b8158f8ebd302,33,52),(0xaad8f4426fa0de28ec,33,55),(0x356e278243f94247b2c,35,43),(0x1668eda5772036a21,38,55),(0x551ea88b97efa594,39,39),(0x3bcaddd2a6dbc05bf,39,49),(0x15e1a0c597555878ee,39,51),(0x8aff8aede74bb5f6e,39,57),(0x13f95c6d9233bcc6ca,40,55),(0x47f177e8c67d3e1c3b,44,50),(0x8cde0754d2058bd64,44,54),(0x155012b6d1112022fc,46,51),(0xb1d66a43bf86c0a91e,48,52),(0x298e688ff537acf762d,49,57),(0x178cb52428bef666c5,51,55),(0x1ce411de858184a8c4c,52,56),(0x10b086f29e4412b4ea4,52,57),(0xf0fa01b738e3a607f5,54,54),(0x1542e7c4911fb3e2843,54,56),(0x13eff76e94fe48553ad,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7543

namespace W113Vega13.C00.N7545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x973856e36077a8,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0xe9473814cbdc2a,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02012d02]⟩,⟨2,0x260a3a3f0a61ec,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x4acbdc15374c62,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053905370a340f2c02180212040e020d1911]⟩,⟨2,0x2f372fcba4f1ae,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0202c5377d3602de3401e12c06280e273220018c1d281c02ca19281701be16641509971b]⟩,⟨2,0x681d1a044326a,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201330131012c020308]⟩,⟨2,0x3fb181649143ac,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013a02]⟩,⟨2,0x2ec914e516ac0e,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401330131012d06]⟩,⟨2,0x6bde335818e0fc,0x1021010101100,[.raw 2 0x1f7775f 27 0x13702090203060538053705340530052b0a24081d021914030f13]⟩,⟨2,0x360e106597328,0x120101010011,[.raw 2 0x37dddf5 27 0x538053705340530052b0a24081d021914030f1301370209020306]⟩,⟨2,0x83ed83867bf4a,0x1010010200100,[.raw 2 0x1df7fdf 21 0x13702053a052c0a2b021d0419021402120a030a11]⟩,⟨2,0x78b44c74f33c8,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1370201040132012c012b020308]⟩,⟨2,0xbe2b653a0993a,0x1010010201110,[.raw 2 0x1df7f57 14 0x13702030201060132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7545.length) := [(0x47090e6db8e2f2,2,39),(0x2bc838580736908,2,57),(0x1aa286583742edc,3,16),(0x9a3acf869946a4,3,20),(0x186e141c267e464,3,22),(0x30de36744d89b28,3,23),(0x17808ddb15127e,3,40),(0x2e156d78cfc144,3,41),(0x49da0615cafd016,3,53),(0x914940e748709e,9,39),(0x4e1ae5c2886f6a,9,49),(0x3f68ae125e61230,9,52),(0x2059a247a84a04a,9,57),(0x39b3fb456e2ee4,13,29),(0x2bbc9b94333cfa,14,48),(0x29e0b6f008fee2,14,49),(0xf22c8cb7c747ce,14,52),(0x8b0f01e2cc29a4,14,57),(0xf54bfaa3fe1bb0,14,58),(0x13f073ad71fa38,15,29),(0x13b7b33f7a9c0c,17,22),(0x526219235525f4,17,26),(0x1611c576c301db6,17,46),(0x5d9d98a1789ad0,17,57),(0x6125e786af010a,18,45),(0x6892b0089177ac,18,46),(0x1e56dc7debcc9c,20,24),(0x1d66ab485398,20,33),(0x10f2b22f81f7830,20,55),(0x1958e60845a320,22,43),(0x1e66413d65971c2,22,48),(0xdc4bbefecdc05e,23,55),(0xf28777a9697854,24,29),(0x25e7875236c64,24,39),(0x8241cb84b7c8f2,24,49),(0x156ae3c49d39510,24,51),(0x4caf55b3d5071e,24,52),(0x8d1088c970464a,24,58),(0x845d928207252c,25,25),(0xfccaa7ab2ccaf4,25,29),(0x15a977894774d4,25,35),(0x8f9f1457b12cc8,25,55),(0xa610a2f77547ce,26,43),(0x1484ec046f250,26,46),(0x19ad8eadc272c84,26,55),(0xdb291d5346a378,26,57),(0x46b26f3fbee7f0,29,31),(0x47cac21741dd54,29,32),(0x21720bc75f85e,29,40),(0x2f4092ec4796ce,29,54),(0x8d15bd9859114c,29,57),(0x456740157e3b12,31,54),(0x6799bd28ed993c,32,36),(0x316b85712e3e78,32,51),(0x6f79294d19107c,32,52),(0x8dd6d20e8cc40a,32,55),(0x84f84d33b07f4a,32,57),(0xa0052ae30497ec,33,33),(0x185a19bb64d83aa,33,46),(0x30a7b22806718,33,49),(0x101b1b8393af7c8,33,52),(0x146c62f0c1b9e48,35,43),(0x914428b97d035e,35,45),(0x248e6a605498f0e,35,57),(0x2e8f0fce1a89bb,39,51),(0xb597a45b4c57a,40,55),(0x11e90c6f303227,41,55),(0x1d92388cb29e04e,44,50),(0x17cb45b818854a5,44,54),(0x105f8ef6b7c83b4,49,51),(0x458b9c1d635d249,49,58),(0x18e1f1305da860,51,51),(0x120cca3a96d0e08,51,54),(0xb98b79ddfb8aa,51,55),(0x253699ac0be03ec,52,56),(0x1bcd0aef871e158,54,54),(0x69561d4c3b412d,54,56),(0x279773743be02fe,55,57),(0xcae00b78b6358f,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7545

namespace W113Vega13.C00.N7546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x37571421f023bce3efde,0x120010001111,[.raw 2 0x37f7f55 36 0x13002030401963a01af37323401c83304270126018c1d141c14171e163209320301fa19]⟩,⟨2,0x5ff75154d8becae2da82,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x11f4e26e58042e0b798aa,0x210010000111,[.raw 2 0x3df7fd5 29 0x13002233a0a34052b012706210220021f041d02190a12061114032d19]⟩,⟨2,0x23cfbfdf52a66a9462ec,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0x2f5966d4e0afaef82e4e,0x1021101110000,[.raw 2 0x1f5d5ff 36 0x1963a01af37323401c83304270126018c1d141c14171e163209320301fa190130020304]⟩,⟨2,0x2a0bae497a2b48aa538,0x1201101111000,[.raw 2 0x1f5d57f 29 0x233a0a34052b012706210220021f041d02190a12061114032d19013002]⟩,⟨2,0x86bb10802ab107070d50,0x1001120110000,[.raw 2 0x1f5f5ff 27 0xf3a053605340531021d041802170213141101330130012c020308]⟩,⟨2,0xbc1094716ef26bd92c22,0x110101020111,[.raw 2 0x35ddfd5 27 0x14380f370f30012a1e21101d021a06180613020f4b15013a020304]⟩,⟨2,0x2aacfb67a4ec6bbf72f6,0x110121000111,[.raw 2 0x35ddfd5 34 0x3238193619313230192f032a02291e21461f1e1b0a190a180a1302ac1b013a020304]⟩,⟨2,0x2b206582c8d4014c00e,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013a02]⟩,⟨2,0xa3927b447b1acf15dfd8,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013a02]⟩,⟨2,0x2ab280234fb1302e27c4,0x110021001111,[.raw 2 0x35fdf55 27 0x1330130012c0203080f3a053605340531021d0418021702131411]⟩,⟨2,0xd82f71b2454fa4b8fc2a,0x1001010121100,[.raw 2 0x1f7775f 25 0x13a0203020206053a053405300a2402210220041d02190f11]⟩,⟨2,0x4801e9c582cf37cb734e,0x1001020111001,[.raw 2 0x1f7f57d 12 0x12d02030401330131012c06]⟩,⟨2,0x1240edbc15d716d910b04,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053a1e34192d1e2c01270c0e0a0d550f]⟩,⟨2,0x109f1dc96c480332109ee,0x1001010120000,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0x52ec61e10d9a87cb8c04,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x138a9f056d6c94a88070,0x101101210001,[.raw 2 0x375ddfd 14 0x132012c012b0601370203020106]⟩,⟨2,0x31fc9b84477520778b26,0x101101211001,[.raw 2 0x375dd7d 14 0x132012c012b0203080137020104]⟩,⟨2,0x599b13d1b08ce076e058,0x1001010120100,[.raw 2 0x1f777df 23 0x13a0202040a3a0534052e0421021f021d02190a030a11]⟩,⟨2,0x9e3e2e9ff3a867bcdd9a,0x100101211100,[.raw 2 0x37ddd5f 29 0x133012c012b06143a0a360f340530052e052c041d04190a1602131e15]⟩,⟨2,0x31bdbd207a3722680176,0x201100111100,[.raw 2 0x3f5f55f 17 0x12b020904013a013802340130012c020b]⟩,⟨2,0xc845e9996efdff866e38,0x110101020011,[.raw 2 0x35ddff5 25 0x53a053405300a2402210220041d02190f11013a0203020206]⟩,⟨2,0x12b5a2988f8761b39ea,0x110121000110,[.raw 2 0x35ddfd7 12 0x1330131012c06012d020304]⟩,⟨2,0x5256b48f0deb4415d672,0x1010010201100,[.raw 2 0x1df7f5f 21 0x137020304052e052b021d021b041902120a010a0f]⟩,⟨2,0x1d9752d664832b9d282,0x1020010100100,[.raw 2 0x1ff77df 17 0x13702012801270a21181d0a1a46033c0d]⟩,⟨2,0x1b1905e9a70d6b33d01a8,0x1020010101100,[.raw 2 0x1ff775f 24 0x137020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ad311aca4316c2fbf2a,0x1021010101100,[.raw 2 0x1f7775f 25 0x1370209020306053a053405300a2402210220041d02190f11]⟩,⟨2,0x48d706e0609162173e2,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7546.length) := [(0x14db267ab151b05c7914e,2,39),(0x11c40ef152cc047acc230,3,40),(0x94fd429d853bcd6d817a,3,42),(0x891cd4235021c76c1fc,13,22),(0xe5f770266b5ce68d93e8,13,52),(0x5c6cd0406d92546e9820,14,14),(0xd4aa1100f438a962ced8,14,24),(0x26b2a47941f830d20d3ac,14,48),(0x247550945afabb387e942,14,52),(0xaffae6f1123eeb7260e4,15,22),(0xf2f080c29b6526411556,15,46),(0x42d82ccdc10650bf0654,16,22),(0xc93353f7b41db24f8bee,16,46),(0x2664856fafa8daf43d23c,16,51),(0x92e673b193034df2f24,17,26),(0x3f5e5d50dbe13dfddbbca,17,43),(0x2ea2b1c36b6577737e3e,17,52),(0x70c8779130f0724d0,18,26),(0xb7b470dc1051eb28c16e,18,55),(0x44648df6d720450aac8e,18,58),(0x222027510de4ddc2c3d8c,19,35),(0x1d23b4fab53d15513658a,19,51),(0x5982c0edbf5ba134232a,22,55),(0x2fd6cb365b7a371b4afb2,22,57),(0x16f4ba282a133bde59e0,23,23),(0x3b652bfaa5ea8bb12bcc,23,54),(0x28b3f47d0df619e0332f6,23,58),(0x102a2d504f8026619884,24,38),(0xf5e819d656130603136a,24,55),(0x4601c1f8e261b217eb00e,24,58),(0x2d19e0581a5780695350,25,25),(0x2432c46bd0d191aa5a54,25,29),(0x35844387061785bf4a650,26,35),(0x1bc59aa6f3feba1069fd4,26,43),(0xbbd7a695da9ae048eeca,26,46),(0x101ac2a370f032a4d618c,26,48),(0x1e601fb3e0dc15089f6ce,26,55),(0x26bdc1811c19e030ad86,27,39),(0x235762c5616b3a86fdbee,27,44),(0x148471a0279c2ffe8254a,27,58),(0x25c4bb9b483b99e763694,29,29),(0xbfb09d26b46cbe4f9fec,29,32),(0x68e2058a78476c54c60,29,39),(0x108b5ff0ac3e33a010a7c,29,51),(0xf1c2ff5b47a0ede20212,29,57),(0x11dc14da9810e09f771cc,30,46),(0x630187842d874f230f90,32,46),(0x132a2c38fb7bd3f17ce5a,32,50),(0x15ef8ca4dc86e453bdd18,32,52),(0x92a6984270f06c93bac,33,43),(0x2fc65122142123ddb1d4c,33,46),(0x14f3179165ea59b0f7412,33,52),(0x93158e59cf093e3e135c,33,57),(0x1e68d43c1f8074279a97,38,52),(0x5d4605f7a26fd2dbe2,39,39),(0x1c76b9e81849e6adc6c7,39,46),(0x51ff8438defac56ca059,39,48),(0x811fa13819a06b57a844,39,51),(0x1631505ca413ab11b032,40,50),(0xa4caa4135cbeffe7a84,40,58),(0x260623c28768c4ad24bf,41,51),(0x2c82f75a3e9e82d16e38,42,58),(0x6291d16b657f14513919a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7546

namespace W113Vega13.C00.N7547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9b0b25e6f1206d7dc922,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1330131012d06012c020304]⟩,⟨2,0x115e820ebbaab8ed5ac6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15626769304e1f7fc3072,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020133020904]⟩,⟨2,0x1a7459cd29b309355570,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x1a2c5ba36ee41960746b4,0x110101001112,[.raw 2 0x35ddf57 12 0x13801330130020608012d02]⟩,⟨2,0x333248a63647f164b3a6,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0202c5377d3602de3401e12c06280e273220018c1d281c02ca19281701be16641509971b]⟩,⟨2,0xc856ece4ada3dabb00e0,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013801330130020608]⟩,⟨2,0x6b0c480f26c64e51c6c4,0x1000210110100,[.raw 2 0x1ff75df 12 0x1330131012d060138020604]⟩,⟨2,0x34ccd07c7e1ca4858c1a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf45016b5d26bfcb0aa8,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xdf14349779473f60954,0x111021001011,[.raw 2 0x357df75 12 0x12c02030401330131012d06]⟩,⟨2,0x5aa629e13981377016bc,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x2951a064cbe0468b89b4,0x1011010200011,[.raw 2 0x1d77ff5 17 0x1e381e3701290c190a16370b012b020604]⟩,⟨2,0x5ac4b469905954810ce2,0x1011011200011,[.raw 2 0x1d75ff5 38 0x2c5377d3602de3401e12c06280e273220018c1d281c02ca19281701be16641509971b012b02]⟩,⟨2,0x11246d5a45cfdf3cc67e,0x1020010100100,[.raw 2 0x1ff77df 17 0x13702193801260a21021d0a190a031e0d]⟩,⟨2,0xa4145640e6188f142570,0x110101201100,[.raw 2 0x35ddf5f 29 0x12e0206040a380a3705340531052d0a2b021d041a0a190218020d1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7547.length) := [(0x41dc19f810b9cfa31e2f4,1,17),(0x74e5f3e55fe1d82e079a0,1,26),(0x744de699d29663aced7e,2,39),(0x299a47f20e9d3ffcb0e88,3,22),(0x1ca6f058297a77e9d94c,3,38),(0xba63ae58a5f4e5309dd2,3,40),(0xa63c4c03658f064fe78c,3,41),(0x5223914d68cf0c130586,3,42),(0x5a6d8d07ee86b5d899ce,9,39),(0x4fb1f4e724c35cfc43c,13,13),(0x2e6b788ce79b2eea16a4,13,25),(0x11fa9a82db9f5c36a26c,13,33),(0x2163bc3dd899af739420,13,52),(0x7422e4d5ea3063ca1d70,13,55),(0xcefc4342165ddc53b12c,14,14),(0x596c10f7da953b713f8,14,31),(0x2deccea3c86a2ac8f5f2,14,48),(0x1ce906273c84226e3dee4,14,49),(0x15cabaecd9d3309c7197e,14,52),(0x151fc46629ca4c7c4ed60,14,56),(0xcd5dc4fea67facf7eac4,15,55),(0x1586c96717c2330c4d040,16,43),(0x1bb8192dd88ab6d14bf4,17,33),(0x24279bef3045571763208,17,43),(0x1585c3b7fb7f6808a1e30,17,49),(0x53820d8dab03e9713b40,18,29),(0x279ee0f40d98f55a788c,19,43),(0x883203dba0641b56e050,20,33),(0x261b8c219f6de9b4903ae,21,49),(0x8875baba2c3829e2238,22,33),(0x1802a7c335fca47bf779c,22,43),(0x6bbe7df9a3b9514717ce,22,48),(0x2cbd18c8ccc683704f4,24,25),(0x8a7fb9b448b1654552e,24,39),(0x1780a0ed899972925043a,24,49),(0x3cb0d688f293550a65e,24,51),(0x12e0a6fe2752a9bfa69d4,24,52),(0x12fba785369ffc35312c,24,55),(0x10ad8ba778019cd078280,25,25),(0x1127612f81571912dad28,25,29),(0x384a15cfba7aa39a0e0e4,25,45),(0x2496189dd84f6f9789eb4,25,55),(0x2531d594977fece89648,26,26),(0x662ad1d4eff075af0266,26,43),(0x60f174c8c9b1c88927026,26,55),(0x3e69aeb5ab190e3c3fb2c,26,56),(0x193b576c6e67a35696e96,27,56),(0x14252493c140b0ad2cff0,29,30),(0xcd5f80af13d1ae347f4c,29,32),(0x196652d94b1a1765be8,29,40),(0x32ad3952c57f7e7e6840,29,41),(0x2f3196b7941a79a81e62,29,52),(0x10debf19a9158e08fb0a,30,51),(0x28ddbf9be77ec59e266e8,30,55),(0x72878983060fd4b3289c,31,31),(0x22e263a2408443e10d238,31,54),(0x21a87d00fb402566b4e6,31,55),(0x1031c760c85a76b4ff1b0,31,56),(0x8588e7175a771da44de4,33,33),(0x2834a41194961e3ae3194,33,52),(0x9a3c97171488179ee4b6,33,56),(0x7e0e581d37cdac35e270,38,51),(0x1711846fa3b922ef80a3,38,55),(0x90ac6b2e85e8eed38bcb,38,56),(0x8ad7d80e830ee24344a6,39,44),(0x1ba501bf791d3972aff,39,49),(0xc50a29ae016aa1670a89,39,51),(0x321dcac14870e2cb993c,40,55),(0x453963df555f58779e43,41,51),(0x5bf90ec721fbb2f14307,41,55),(0x412fb0238fe3b6d52fe51,43,43),(0x93acbf02df26b3a6d24d,47,47),(0x436c8a58cc258171639a3,48,52),(0x29b44e14117536a75406b,48,56),(0x3ac3ca87a907ba534c725,49,51),(0x2973d54b6ebbda08a2231,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7547

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7547 : AffineWireTree.Solves t7547 goal := N7547.conclusion
theorem solve7546 : AffineWireTree.Solves t7546 goal := N7546.conclusion
theorem solve7545 : AffineWireTree.Solves t7545 goal := N7545.conclusion
theorem solve7544 : AffineWireTree.Solves t7544 goal := AffineWireTree.combine t7544 l7544 goal solve7545 solve7546
theorem solve7543 : AffineWireTree.Solves t7543 goal := N7543.conclusion
theorem solve7542 : AffineWireTree.Solves t7542 goal := AffineWireTree.combine t7542 l7542 goal solve7543 solve7544
theorem solve7541 : AffineWireTree.Solves t7541 goal := AffineWireTree.combine t7541 l7541 goal solve7542 solve7547
theorem solve7540 : AffineWireTree.Solves t7540 goal := N7540.conclusion
theorem solve7539 : AffineWireTree.Solves t7539 goal := N7539.conclusion
theorem solve7538 : AffineWireTree.Solves t7538 goal := AffineWireTree.combine t7538 l7538 goal solve7539 solve7540
theorem solve7537 : AffineWireTree.Solves t7537 goal := N7537.conclusion
theorem solve7536 : AffineWireTree.Solves t7536 goal := N7536.conclusion
theorem solve7535 : AffineWireTree.Solves t7535 goal := N7535.conclusion
theorem solve7534 : AffineWireTree.Solves t7534 goal := N7534.conclusion
theorem solve7533 : AffineWireTree.Solves t7533 goal := AffineWireTree.combine t7533 l7533 goal solve7534 solve7535
theorem solve7532 : AffineWireTree.Solves t7532 goal := N7532.conclusion
theorem solve7531 : AffineWireTree.Solves t7531 goal := AffineWireTree.combine t7531 l7531 goal solve7532 solve7533
theorem solve7530 : AffineWireTree.Solves t7530 goal := AffineWireTree.combine t7530 l7530 goal solve7531 solve7536
theorem solve7529 : AffineWireTree.Solves t7529 goal := AffineWireTree.combine t7529 l7529 goal solve7530 solve7537
theorem solve7528 : AffineWireTree.Solves t7528 goal := AffineWireTree.combine t7528 l7528 goal solve7529 solve7538
theorem solve7527 : AffineWireTree.Solves t7527 goal := N7527.conclusion
theorem solve7526 : AffineWireTree.Solves t7526 goal := N7526.conclusion
theorem solve7525 : AffineWireTree.Solves t7525 goal := AffineWireTree.combine t7525 l7525 goal solve7526 solve7527
theorem solve7524 : AffineWireTree.Solves t7524 goal := AffineWireTree.combine t7524 l7524 goal solve7525 solve7528
theorem solve7523 : AffineWireTree.Solves t7523 goal := AffineWireTree.combine t7523 l7523 goal solve7524 solve7541
theorem solve7522 : AffineWireTree.Solves t7522 goal := N7522.conclusion
theorem solve7521 : AffineWireTree.Solves t7521 goal := N7521.conclusion
theorem solve7520 : AffineWireTree.Solves t7520 goal := N7520.conclusion
theorem solve7519 : AffineWireTree.Solves t7519 goal := AffineWireTree.combine t7519 l7519 goal solve7520 solve7521
theorem solve7518 : AffineWireTree.Solves t7518 goal := N7518.conclusion
theorem solve7517 : AffineWireTree.Solves t7517 goal := AffineWireTree.combine t7517 l7517 goal solve7518 solve7519
theorem solve7516 : AffineWireTree.Solves t7516 goal := N7516.conclusion
theorem solve7515 : AffineWireTree.Solves t7515 goal := N7515.conclusion
theorem solve7514 : AffineWireTree.Solves t7514 goal := AffineWireTree.combine t7514 l7514 goal solve7515 solve7516
theorem solve7513 : AffineWireTree.Solves t7513 goal := AffineWireTree.combine t7513 l7513 goal solve7514 solve7517
theorem solve7512 : AffineWireTree.Solves t7512 goal := N7512.conclusion
theorem solve7511 : AffineWireTree.Solves t7511 goal := AffineWireTree.combine t7511 l7511 goal solve7512 solve7513
theorem solve7510 : AffineWireTree.Solves t7510 goal := AffineWireTree.combine t7510 l7510 goal solve7511 solve7522
theorem solve7509 : AffineWireTree.Solves t7509 goal := N7509.conclusion
theorem solve7508 : AffineWireTree.Solves t7508 goal := N7508.conclusion
theorem solve7507 : AffineWireTree.Solves t7507 goal := N7507.conclusion
theorem solve7506 : AffineWireTree.Solves t7506 goal := AffineWireTree.combine t7506 l7506 goal solve7507 solve7508
theorem solve7505 : AffineWireTree.Solves t7505 goal := N7505.conclusion
theorem solve7504 : AffineWireTree.Solves t7504 goal := AffineWireTree.combine t7504 l7504 goal solve7505 solve7506
theorem solve7503 : AffineWireTree.Solves t7503 goal := N7503.conclusion
theorem solve7502 : AffineWireTree.Solves t7502 goal := AffineWireTree.combine t7502 l7502 goal solve7503 solve7504
theorem solve7501 : AffineWireTree.Solves t7501 goal := AffineWireTree.combine t7501 l7501 goal solve7502 solve7509
theorem solve7500 : AffineWireTree.Solves t7500 goal := AffineWireTree.combine t7500 l7500 goal solve7501 solve7510
theorem solve7499 : AffineWireTree.Solves t7499 goal := AffineWireTree.combine t7499 l7499 goal solve7500 solve7523
theorem solve7498 : AffineWireTree.Solves t7498 goal := N7498.conclusion
theorem solve7497 : AffineWireTree.Solves t7497 goal := AffineWireTree.combine t7497 l7497 goal solve7498 solve7499
theorem solve7496 : AffineWireTree.Solves t7496 goal := N7496.conclusion
theorem solve7495 : AffineWireTree.Solves t7495 goal := N7495.conclusion
theorem solve7494 : AffineWireTree.Solves t7494 goal := N7494.conclusion
theorem solve7493 : AffineWireTree.Solves t7493 goal := AffineWireTree.combine t7493 l7493 goal solve7494 solve7495
theorem solve7492 : AffineWireTree.Solves t7492 goal := AffineWireTree.combine t7492 l7492 goal solve7493 solve7496
theorem solve7491 : AffineWireTree.Solves t7491 goal := N7491.conclusion
theorem solve7490 : AffineWireTree.Solves t7490 goal := N7490.conclusion
theorem solve7489 : AffineWireTree.Solves t7489 goal := N7489.conclusion
theorem solve7488 : AffineWireTree.Solves t7488 goal := N7488.conclusion
theorem solve7487 : AffineWireTree.Solves t7487 goal := AffineWireTree.combine t7487 l7487 goal solve7488 solve7489
theorem solve7486 : AffineWireTree.Solves t7486 goal := AffineWireTree.combine t7486 l7486 goal solve7487 solve7490
theorem solve7485 : AffineWireTree.Solves t7485 goal := N7485.conclusion
theorem solve7484 : AffineWireTree.Solves t7484 goal := AffineWireTree.combine t7484 l7484 goal solve7485 solve7486
theorem solve7483 : AffineWireTree.Solves t7483 goal := AffineWireTree.combine t7483 l7483 goal solve7484 solve7491
theorem solve7482 : AffineWireTree.Solves t7482 goal := AffineWireTree.combine t7482 l7482 goal solve7483 solve7492
theorem solve7481 : AffineWireTree.Solves t7481 goal := AffineWireTree.combine t7481 l7481 goal solve7482 solve7497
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
    have v7444 : Valid t7444 x := by
      refine push_valid 38 t7443 ⟨l7443, false⟩ x v7443 ?_
      change 0 ≤ evalLinear l7443 x
      rw [e7443]
      exact hpos 3462 (by decide)
    have e7444 : evalLinear l7444 x = signedMass w 3214 := eval_mask w 3214 l7444 (by decide +kernel)
    have v7480 : Valid t7480 x := by
      refine push_valid 38 t7444 ⟨negLinear l7444, true⟩ x v7444 ?_
      change 0 < evalLinear (negLinear l7444) x
      rw [evalLinear_neg, e7444]
      exact neg_pos.mpr (hneg 3214 (by decide))
    have e7480 : evalLinear l7480 x = signedMass w 4476 := eval_mask w 4476 l7480 (by decide +kernel)
    have v7481 : Valid t7481 x := by
      refine push_valid 38 t7480 ⟨l7480, false⟩ x v7480 ?_
      change 0 ≤ evalLinear l7480 x
      rw [e7480]
      exact hpos 4476 (by decide)
    exact solve7481 x (fun j => hw.nonneg _) (weights_mass w hw) v7481
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
