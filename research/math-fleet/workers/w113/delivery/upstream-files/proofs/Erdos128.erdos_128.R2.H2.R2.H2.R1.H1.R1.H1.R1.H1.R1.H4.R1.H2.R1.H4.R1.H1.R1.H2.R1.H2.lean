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
def t7548 := AffineClosure.negative t7480 l7480
def l7548 : Linear 13 := ![1,-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t7549 := AffineClosure.positive t7548 l7548
def l7549 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,-1,1,-1]
def t7550 := AffineClosure.positive t7549 l7549
def l7550 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t7551 := AffineClosure.positive t7550 l7550
def l7551 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t7552 := AffineClosure.positive t7551 l7551
def l7552 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7553 := AffineClosure.positive t7552 l7552
def l7553 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7554 := AffineClosure.positive t7553 l7553
def l7554 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t7555 := AffineClosure.positive t7554 l7554
def l7555 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7556 := AffineClosure.positive t7555 l7555
def t7557 := AffineClosure.negative t7555 l7555
def t7558 := AffineClosure.negative t7554 l7554
def t7559 := AffineClosure.negative t7553 l7553
def l7559 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7560 := AffineClosure.positive t7559 l7559
def t7561 := AffineClosure.negative t7559 l7559
def t7562 := AffineClosure.negative t7552 l7552
def t7563 := AffineClosure.negative t7551 l7551
def l7563 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t7564 := AffineClosure.positive t7563 l7563
def t7565 := AffineClosure.negative t7563 l7563
def l7565 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7566 := AffineClosure.positive t7565 l7565
def l7566 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7567 := AffineClosure.positive t7566 l7566
def l7567 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t7568 := AffineClosure.positive t7567 l7567
def l7568 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7569 := AffineClosure.positive t7568 l7568
def l7569 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7570 := AffineClosure.positive t7569 l7569
def t7571 := AffineClosure.negative t7569 l7569
def t7572 := AffineClosure.negative t7568 l7568
def t7573 := AffineClosure.negative t7567 l7567
def l7573 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7574 := AffineClosure.positive t7573 l7573
def t7575 := AffineClosure.negative t7573 l7573
def t7576 := AffineClosure.negative t7566 l7566
def t7577 := AffineClosure.negative t7565 l7565
def t7578 := AffineClosure.negative t7550 l7550
def l7578 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7579 := AffineClosure.positive t7578 l7578
def l7579 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7580 := AffineClosure.positive t7579 l7579
def l7580 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7581 := AffineClosure.positive t7580 l7580
def t7582 := AffineClosure.negative t7580 l7580
def l7582 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7583 := AffineClosure.positive t7582 l7582
def l7583 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,1]
def t7584 := AffineClosure.positive t7583 l7583
def l7584 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7585 := AffineClosure.positive t7584 l7584
def t7586 := AffineClosure.negative t7584 l7584
def t7587 := AffineClosure.negative t7583 l7583
def t7588 := AffineClosure.negative t7582 l7582
def t7589 := AffineClosure.negative t7579 l7579
def l7589 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,1,-1,-1,1]
def t7590 := AffineClosure.positive t7589 l7589
def t7591 := AffineClosure.negative t7589 l7589
def t7592 := AffineClosure.negative t7578 l7578
def l7592 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7593 := AffineClosure.positive t7592 l7592
def t7594 := AffineClosure.negative t7592 l7592
def l7594 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t7595 := AffineClosure.positive t7594 l7594
def t7596 := AffineClosure.negative t7594 l7594
def l7596 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7597 := AffineClosure.positive t7596 l7596
def t7598 := AffineClosure.negative t7596 l7596
def t7599 := AffineClosure.negative t7549 l7549
def l7599 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7600 := AffineClosure.positive t7599 l7599
def l7600 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t7601 := AffineClosure.positive t7600 l7600
def l7601 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t7602 := AffineClosure.positive t7601 l7601
def l7602 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t7603 := AffineClosure.positive t7602 l7602
def l7603 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t7604 := AffineClosure.positive t7603 l7603
def t7605 := AffineClosure.negative t7603 l7603
def l7605 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7606 := AffineClosure.positive t7605 l7605
def t7607 := AffineClosure.negative t7605 l7605
def t7608 := AffineClosure.negative t7602 l7602
def l7608 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7609 := AffineClosure.positive t7608 l7608
def t7610 := AffineClosure.negative t7608 l7608
def t7611 := AffineClosure.negative t7601 l7601
def l7611 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7612 := AffineClosure.positive t7611 l7611
def l7612 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7613 := AffineClosure.positive t7612 l7612
def t7614 := AffineClosure.negative t7612 l7612
def t7615 := AffineClosure.negative t7611 l7611
def l7615 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7616 := AffineClosure.positive t7615 l7615
def t7617 := AffineClosure.negative t7615 l7615
def t7618 := AffineClosure.negative t7600 l7600
def l7618 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7619 := AffineClosure.positive t7618 l7618
def l7619 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t7620 := AffineClosure.positive t7619 l7619
def l7620 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7621 := AffineClosure.positive t7620 l7620
def t7622 := AffineClosure.negative t7620 l7620
def l7622 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7623 := AffineClosure.positive t7622 l7622
def l7623 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7624 := AffineClosure.positive t7623 l7623
def t7625 := AffineClosure.negative t7623 l7623
def t7626 := AffineClosure.negative t7622 l7622
def l7626 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7627 := AffineClosure.positive t7626 l7626
def t7628 := AffineClosure.negative t7626 l7626
def t7629 := AffineClosure.negative t7619 l7619
def t7630 := AffineClosure.negative t7618 l7618
def l7630 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7631 := AffineClosure.positive t7630 l7630
def t7632 := AffineClosure.negative t7630 l7630
def t7633 := AffineClosure.negative t7599 l7599
def l7633 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7634 := AffineClosure.positive t7633 l7633
def l7634 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7635 := AffineClosure.positive t7634 l7634
def l7635 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t7636 := AffineClosure.positive t7635 l7635
def t7637 := AffineClosure.negative t7635 l7635
def l7637 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7638 := AffineClosure.positive t7637 l7637
def l7638 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t7639 := AffineClosure.positive t7638 l7638
def t7640 := AffineClosure.negative t7638 l7638
def l7640 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t7641 := AffineClosure.positive t7640 l7640
def t7642 := AffineClosure.negative t7640 l7640
def l7642 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t7643 := AffineClosure.positive t7642 l7642
def t7644 := AffineClosure.negative t7642 l7642
def l7644 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t7645 := AffineClosure.positive t7644 l7644
def t7646 := AffineClosure.negative t7644 l7644
def t7647 := AffineClosure.negative t7637 l7637
def t7648 := AffineClosure.negative t7634 l7634
def t7649 := AffineClosure.negative t7633 l7633
def l7649 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t7650 := AffineClosure.positive t7649 l7649
def l7650 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7651 := AffineClosure.positive t7650 l7650
def t7652 := AffineClosure.negative t7650 l7650
def l7652 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7653 := AffineClosure.positive t7652 l7652
def t7654 := AffineClosure.negative t7652 l7652
def t7655 := AffineClosure.negative t7649 l7649
def l7655 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7656 := AffineClosure.positive t7655 l7655
def t7657 := AffineClosure.negative t7655 l7655
def l7657 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t7658 := AffineClosure.positive t7657 l7657
def t7659 := AffineClosure.negative t7657 l7657
end W113Vega13.C00

namespace W113Vega13.C00.N7556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4820997e471a9130736419c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13b02012d020104]⟩,⟨2,0x1451fdaf072c60f1fd01a86,0x210101011100,[.raw 2 0x3dddd5f 33 0x13b02193a0a3655353c3323304b2d232b022778230a1a0e19141001a00c01911b]⟩,⟨2,0x2f0ab65047eb15dc007dcde,0x110101021110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩,⟨2,0x7a56cf2c0e0f1a2ac3ee3ee,0x110201010001,[.raw 2 0x35fddfd 12 0x139020136020c0202020108]⟩,⟨2,0x8feee393fbd0eb85405b8fa,0x110201010011,[.raw 2 0x35fddf5 12 0x1390201040136020c020206]⟩,⟨2,0x96ff3b5bb68c831325cdd8a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc9e20680f877620db27808,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x9c3eb858e7b6304a4cbcba,0x1112001010011,[.raw 2 0x15fddf5 8 0x137020136020204]⟩,⟨2,0x29a8a1496f9aaa7efea4684,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x3612b2386e7fc23e8b19336,0x1001012100011,[.raw 2 0x1f777f5 8 0x134020104013b02]⟩,⟨2,0x27bdfe71531d5e7c4e375d4,0x1001210100011,[.raw 2 0x1f777f5 19 0xf350f2d14240219021604140210140f013b02]⟩,⟨2,0x329c76d1c42cb1d1e37e9c2,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x8e539e63daa3faf3df5fd8,0x1001210101100,[.raw 2 0x1f7775f 12 0x136020c0202060139020104]⟩,⟨2,0x612f0b3f09e562d039f1b4a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3f46e76e6dc3f08022bc7aa,0x2110101100,[.raw 2 0x3fd775f 8 0x136020204013702]⟩,⟨2,0x104627c52d2b2dc6db16d62,0x1001120111000,[.raw 2 0x1f5f57f 12 0x136020c0204060130020604]⟩,⟨2,0x4e0aa4a37e09e739013634,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4688f1e3aefb8f8eed91126,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x25e1467d601c79a8d1e4166,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0xd5e0f7ee78ff18324a4ef2,0x110021000111,[.raw 2 0x35fdfd5 12 0x1300206040136020c020406]⟩,⟨2,0x2e61c2fd6e4614825c35d2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x205af19e1cf4bdfaaef47da,0x1200101011001,[.raw 2 0x1fddd7d 10 0x13a0201310223020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7556.length) := [(0x306ceae83e93f2d709ff4e0,1,39),(0x18af06e77c0428c4d939bc8,2,39),(0x1be4001db479f01cfef03dc,13,14),(0x687afbb000f86f3f533fc84,13,22),(0x499eb649c1b936bdf1d1f76,13,51),(0x15f3f782ed35d325213adb60,13,53),(0x3c01090b06c6b6251ed7a10,13,55),(0x1697860641333c787b2cce76,13,58),(0x4c25b463b52723bd76b0280,14,14),(0x30a0f43c18d910d891d0f0c,14,22),(0x340434973a30f467a3f0172,15,58),(0x4f4817ddbce43b47b494588,16,26),(0x13791cc8eb1e561c57fef20,17,24),(0x3f16a2084da54ea447c5828,17,43),(0x4c2f0edc6a08642c84f49a0,18,24),(0x136da5156ac81f1c6cfdffa,20,39),(0x11a939003419af64134e047c,20,52),(0x1ad4eb1ba1689bccc014c2,21,49),(0x24fd5ad2f1d9d2ca256e5ea,21,52),(0x515ec6d9e1d7e4e247722ea,21,54),(0x43828dcc66dc2588fff0c74,22,31),(0xba093887a4cbb9f9214bf2,22,40),(0xd4b1bebd0f6b6f0852de3e,22,47),(0x4b720ebe688981e31e5140a,22,49),(0x2927b24f4dca144b8008274,24,26),(0x58ea80be04c22f4de8f4b4,24,39),(0x54a44eadfe9a9ad781db722,24,52),(0x77b3308004519f84ad99a2c,24,54),(0x2a3f6afe5f87469629e3f16,24,58),(0xd3468ad3ca545739eb8d838,25,25),(0xe75f1ff4fd60632ecc26ae4,25,53),(0x4ba0180a63c27f13b17923e,25,54),(0xe6ef510bb50b229ec7bdf0c,26,43),(0xe74cf2a0f8ef754b510b6d6,26,51),(0x168515942849099cc69b82a,26,54),(0xa16fc020fe7c118b07bcf6e,26,58),(0x7a80c46c614b9366a6f1828,29,31),(0xe0df76d22e7b7663102eb6,29,44),(0x7817df854b122259663461e,29,53),(0x26c95f1016f373803d7fd9c,30,46),(0xba2a0b89a82ace273b27646,31,48),(0x9e5b93ec87b4b9eeff1914,31,59),(0x8d9fe562fa1c817e987d3f0,32,32),(0xc304d11962282c8419328d2,32,46),(0x14eef09aa694118eb844f972,32,53),(0x42b0fe131fdcbb51a6ee48,33,33),(0x971479c7a5b74519847d01e,33,46),(0x4186d9cabe90fa38d8a59c0,33,53),(0x2263dc48cba43dd40fa3c0a,33,58),(0xdb4c01409ca4182dbc28bc,35,39),(0x16ded0a0ba8135af8869fd6,35,41),(0x113136fa28b6df0f02ed9c,35,42),(0x7020efdc8996fcac6b4a41,38,46),(0xd207ead6e3fd4cc3af4415,38,52),(0x2ec52199517f1cea1936313,38,54),(0x75c6eff8cc2febe3fd3117,38,58),(0x32049c133672f823d70e925,39,49),(0x14d903ae984a05c5296522c,39,55),(0x1a68e9b5b5ae54870618615,39,59),(0x52f02ea42e4beeba8b824,40,47),(0x17f7f988b1f0d9edea116d4,40,48),(0xaa6e9c47e13fa9dd956ba4,40,58),(0x1a94358735df4e9cbcd6f7e,40,59),(0xfa51073674c5abe4a5aafb,41,52),(0x8d64658acc48742dc0718a,41,53),(0xa05b3dac6d05372c902ea8,41,54),(0x1b6eb127a93ca793a00cccd,41,58),(0x56d383d96f01153ad8e69e,42,46),(0x23fc848e4266c4ad900594,42,48),(0x232310879b6a029d7fd9fa0,42,59)]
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
theorem conclusion : AffineWireTree.Solves t7556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7556

namespace W113Vega13.C00.N7557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x104b389b5f6dbd,0x110101011102,[.raw 2 0x35ddd5f 8 0x138020304013b02]⟩,⟨2,0x3775faf6ee289,0x110101010102,[.raw 2 0x35ddddf 8 0x13802013b020304]⟩,⟨2,0x188998d315cba2,0x110201010011,[.raw 2 0x35fddf5 12 0x1390201040136020c020206]⟩,⟨2,0x3b546c7e9a4a,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013b020a04]⟩,⟨2,0x21cf201d18ac8a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x49bf70312f508,0x1112001010011,[.raw 2 0x15fddf5 8 0x137020136020204]⟩,⟨2,0x4e3f9199d1e8f,0x1001010100112,[.raw 2 0x1f777d7 10 0x13b0202040139020304]⟩,⟨2,0x4a76a1814cba1,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0203020206013902]⟩,⟨2,0x333bedf57d5c6,0x1001010101012,[.raw 2 0x1f77777 8 0x13b020304013802]⟩,⟨2,0x489f4b05e834a,0x110021000111,[.raw 2 0x35fdfd5 12 0x1300206040136020c020406]⟩,⟨2,0x184d07e038e328,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x4208d4dc1b2c8,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x7f618f54d5e66,0x1001210101100,[.raw 2 0x1f7775f 12 0x136020c0202060139020104]⟩,⟨2,0x91011b335f7d6,0x2110101100,[.raw 2 0x3fd775f 8 0x136020204013702]⟩,⟨2,0xce58523ec538e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7557.length) := [(0x111fae1c3091c,2,39),(0x73e043f2a160a,3,13),(0x1f17241900740e,3,15),(0x8538bb12adda14,3,22),(0x16850cb5de66d0,3,31),(0x3fe826c8b1cc6,3,38),(0x2527eef851f0c,6,14),(0xdb0e8c401df72,6,38),(0x584a05ffe62f4c,10,31),(0x7ad61f1a3bf8,10,40),(0x45f8c9cc5b490e,10,52),(0x351ab7136c1960,12,26),(0xfff22effe94,13,13),(0x6b6d461c8e6bc,13,14),(0x2e820e69d01b14,13,51),(0x481a4334758e4,13,52),(0x4d747d82baa40c,13,54),(0x11b63b53a1cd94,13,55),(0x63f9d6bcb0192c,13,58),(0x1483c40dbd2d24,14,14),(0x18d983479053c8,14,20),(0x2a5bb2bd0ea09c,14,49),(0x8754068bf9a84,16,24),(0x2d60c53b58cd0,20,22),(0x5ee78b2ccdc96,21,54),(0xabd0488d72216,21,57),(0x5ee78b2ccdc96,21,58),(0x19f91bc859f2b2,22,49),(0x10c8b501ea0eb8,24,24),(0x128b295d258af4,24,35),(0x22159e410109a,24,38),(0x17d1b14ae9bbe,24,39),(0x3e65b85910cbdc,24,46),(0x242cde683a858,24,48),(0x227f01a7fedf2c,24,52),(0x4284899e92b01e,24,54),(0x455c1dc88e53c8,24,58),(0x3fb8891b2fd18,25,25),(0x1d29ebbcaa4008,25,26),(0xfb249db814944,25,29),(0x9f4d56c3f78bc,25,51),(0x146bd8f94b93f6,25,54),(0x1ab7d32c6fc94a,25,55),(0x613af772c7ee2,25,58),(0x27cd15e230fdd0,26,35),(0x3c1d020cbf5cae,26,48),(0x3ed216fcbe590,26,49),(0x24fd5c096bb84a,26,58),(0x3c69a08b3648,29,55),(0x31834ee324b94,31,33),(0x7edd77df0d8c8,32,32),(0xb07657e9bd20,32,39),(0x2aba6af571e1f8,32,43),(0x250d7dcb9e8b14,32,46),(0x13f706e7a8400a,32,48),(0x3347e642f3450,32,49),(0x1db565fd5286dc,32,52),(0xd79d3af80a322,32,54),(0xd79d3af80a322,32,58),(0xd7e42126004c,33,39),(0x2d25cca8b52ae4,33,49),(0x1ae1d829d4e81c,33,53),(0x3e18686e66c7c2,33,54),(0x58fa40983bafde,33,58),(0x1ca8c73d6571,38,48),(0x1fc0d94dd0d7,39,48),(0xead54c5128d21,47,55),(0x3bf7c4f7a29ee2,48,58),(0x3b0dd49f56cb3,49,55),(0x319d5389964ff,55,55),(0x2de17843ec1975,55,58)]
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
theorem conclusion : AffineWireTree.Solves t7557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7557

namespace W113Vega13.C00.N7558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a44e8a36648409ae64ee164,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x421591077662ee3c874d134,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5178d18ec444595988ee4ae,0x1112001010011,[.raw 2 0x15fddf5 8 0x137020136020204]⟩,⟨2,0x1cccdf03d71533eaec0c8ec8,0x110201010011,[.raw 2 0x35fddf5 12 0x1390201040136020c020206]⟩,⟨2,0x7990bed2859638fc089912,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x12e2a15095d3145a1f16432,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040134020104]⟩,⟨2,0x75b2fae209af6299bd1cbcc,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x15ac803483a74d99660712e,0x2110101100,[.raw 2 0x3fd775f 8 0x136020204013702]⟩,⟨2,0x238034b2de4076ace9617e0,0x1210101100,[.raw 2 0x3f7775f 10 0x136020204012f020104]⟩,⟨2,0x1d029db6c1116cf9002a378,0x1001210101100,[.raw 2 0x1f7775f 12 0x136020c0202060139020104]⟩,⟨2,0x37f7ddaf22aa8f3d519dc4e,0x1001210101110,[.raw 2 0x1f77757 12 0x136020c0202020108013902]⟩,⟨2,0x6789f40acb41d5aa7bbac9e,0x110021000111,[.raw 2 0x35fdfd5 12 0x1300206040136020c020406]⟩,⟨2,0x3b67cb3e0f9a1d1293ccf6c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x9c138785f227d9bece4bc54,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3b46f1641ff5d2ea41cf97a,0x1021010101110,[.raw 2 0x1f77757 10 0x13a020c020306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7558.length) := [(0x6817cb0aa8ebe7e9c7c5465c,3,13),(0x2a3a9b8a59bc84678639a2c,3,15),(0x8784d4a1f14a1c3bdbd0d404,3,21),(0x212c2ced61a83b75dcf510,3,22),(0x9bd6db0f2373f9e2b5eddb0,3,25),(0x14f20e1accde60b15ee216ac,3,26),(0x8e9b5348fa3247260d0509c,3,31),(0x60dfef14a83d12bbce476690,3,33),(0x50b9b577a26b636e7b28608,3,40),(0x2e287f156a968762c9f2c0f2,3,45),(0x5f70b331aeefaeeb5a91dd2,3,47),(0x3ea3e059b84f68a1cb9069f2,3,48),(0x231d451c28b9ee1746fb6b3c,6,22),(0x39cfe05bd5b8930fa25882fc,6,26),(0xe0c74f0091c6f87584f03f5,6,53),(0x36e6cff3f7b897ea18f352e2,10,48),(0x2e8a2b697ae96a536673bb0,12,17),(0x70cc625fc4a22f157be22a7c,12,24),(0x55ebf416c176aa33722f78,12,38),(0x373036a9ba77dd0242fcaae,12,39),(0x56abcca96ec5cd546be2250,13,22),(0x8591a1f4c89f297806d1f18,13,33),(0x4b87403b96586002fc8d9ae,13,48),(0x31c4e458319b05efb4334e5c,13,52),(0x16c06a29990cbb08ce6df9eb,13,53),(0x2226c0ee54ce0a961879130,14,14),(0x663e05c9184a7d186b35968,14,48),(0xdab432c0893cd401f69294a,14,49),(0x83e406f7de5996059f5808,22,32),(0x255ba86cc023edd293bdbe38,22,36),(0x83842cd98264b81024812d6,22,49),(0x4fb91dc4a478aa9965f69ae4,24,35),(0xcff64046327d3ac2beb6ab8,24,43),(0x28ffd122ddfdd6094e386dc0,24,52),(0x57cf1a8678289bcfd78baaf,24,53),(0x29f5042c3c7c6491f696a056,24,54),(0xa8a16e9ce6d782eb11f30dc,25,43),(0xa631134da29234e9247f418,25,45),(0x1198f4b87f09d7ce514787f4,25,46),(0x8f1a5ff6ea728775144ae48,25,50),(0x1f13382b26f8bb30dfd72e0b,25,53),(0x15400c914cdd566f734e56a0,25,55),(0x1cd054041095205fd3799c38,25,57),(0xf36beb302b257d972e0c1ac,32,36),(0x1a6adf0e268950f77ea6fb92,32,43),(0xee816897c608472b6224e6e,32,46),(0x98d6895e14325969d81a28c,32,50),(0x78f0e9ba9638e8eb8efb9b0,32,52),(0x7ba920b48be58f8911c0fbd,32,53),(0x2c01ae0cd5f9091377acb8cc,32,54),(0xa7d97bfb48ad42d5d1fdc108,33,35),(0x6277725b45a60b7e3faa3b04,33,36),(0x21e060d3989df258f9d0e26,33,39),(0x1c1cd3213bbb1f7aa1c32eae,33,43),(0x12a1f022c4e21ce71f96fe56,33,47),(0x1a51e10a567988b249ca7ed8,33,48),(0xa6cfbde445ec7f6feb32098,33,52),(0x2b7fa49050f1daae141a9ea5,33,53),(0xfbe3d73a737841169b930dc,33,54),(0x51f8f1d07f6fc1dff7460cae,33,57),(0x14f19d67a54a381b4e3c089c,36,55),(0x999326024d1e3f23bccaf8d4,36,58),(0x17f052f039ecedce9e971b3,39,48),(0x64feee406a842b7435117370,48,55),(0x4b5506a37e0ba5a60423f8d8,48,58),(0x4e750629d332855de2a5db9c,52,57),(0x753aef1df1710a4ca425bf91,52,58),(0x1134e6674cfb90eae11ea756,53,55),(0x1751856654dceb435a31e5f2,53,58),(0x3a9047f9d3555b9e74229b6c,54,58),(0x8d7abdc33d9cf31e4d5a402,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10eac616d33e8c5d5a1f281c,![3,-2,-1,0,3,3,-3,-1,-1,-4,-2,0,0]),(0x23db72653457319c21dce0,![21,-5,-35,0,24,-40,-16,16,10,18,-5,5,0]),(0x18da47c3a45716181f1da0,![16,-22,-6,0,-11,-39,-12,40,23,-8,-7,3,0]),(0x20a2d27f91dfb40910ee58,![34,40,-17,0,15,-18,1,5,-21,7,-7,-4,-7]),(0xbe471f95b48a414550bc4,![5,6,4,0,10,-11,-3,-13,6,-14,9,13,40])]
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
theorem conclusion : AffineWireTree.Solves t7558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7558

namespace W113Vega13.C00.N7560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x134bdfa85fc71dcd4,0x1002010101110,[.raw 2 0x1ff7757 10 0x1390201380137013606]⟩,⟨2,0x2167cf544459ca55a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x89a290f9e52bcdb0,0x1001010201110,[.raw 2 0x1f77f57 29 0x1390237381e365530732f01aa2e01296e2422200c1d2c1c6619029817]⟩,⟨2,0xb093b3d941ddd164,0x1001010101210,[.raw 2 0x1f77777 6 0x13902013802]⟩,⟨2,0xa0072fb63cd64bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x166673e9bdbc0ac30,0x110101010201,[.raw 2 0x35dddfd 6 0x13802013902]⟩,⟨2,0xeec59e4fb828540c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x20f74385ace6adca,0x1112001010011,[.raw 2 0x15fddf5 10 0x1370201390138013606]⟩,⟨2,0x8578ef5082df0f2e,0x1002010111100,[.raw 2 0x1ff755f 8 0x13a020135020a04]⟩,⟨2,0x8ac020a77c839fee,0x1110201010011,[.raw 2 0x15fddf5 12 0x12f02010401390138013606]⟩,⟨2,0x13c9427e7ad5ad5e4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0xd5bbfe7b8b491ef0,0x1001011200011,[.raw 2 0x1f75ff5 10 0x134020104012e020404]⟩,⟨2,0x6205322463cd9552,0x1011011200011,[.raw 2 0x1d75ff5 10 0x134020a020106012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7560.length) := [(0x52c1fcbcc0297f014,3,26),(0x9727dba8dd984edb8,3,31),(0x131933748e93ffa226,3,48),(0x249bd3f238bba6b1a,13,47),(0x1062d448df75d31a,13,53),(0x203efd634025389e,14,39),(0x21139e39abc3e9b58,14,48),(0x2d5434d77745250e,14,49),(0xee018c0214b324e0,15,47),(0x3aa564da1ece329c2,16,58),(0x11f8a2993698ec1c,17,53),(0x5ec75b7a64c257878,18,58),(0xbe9eb3780b4b9242,19,47),(0x2947cb5de2b0e317a,20,49),(0x423e39919e1ba1720,20,57),(0x8d3c78fe2d02e64c,21,32),(0x13609f6db452c21f0,21,52),(0x7c9a3f37230d367a,21,54),(0x5ae708396c97a740,22,32),(0x4b54b79c53d43cd4,22,48),(0xe6f7dfd0f5551394,22,49),(0x374e5613744d76042,22,52),(0x693964db3161402fc,24,35),(0xe419476f2503b3c2c,24,36),(0x61f6821a19b3cc08,24,53),(0x425bcdcec5fc7eb06,24,57),(0x1432162b7d7f1b600,25,29),(0x16ae6c4d0d23bc940,25,33),(0x275645532a0bbeaa,25,46),(0x40a63d3a8f9c47380,25,53),(0xc9dccfd373ba136a,25,54),(0x57f9ade96deeec0a,25,56),(0xfd5f426034375828,25,58),(0x536b99d067f0622ec,26,47),(0x2ce16505f675fe56c,28,47),(0x130e0c4f137e5a4fc,28,54),(0x70b38b5b7a730c8,29,39),(0xccb3e4bd722b3c6c,29,47),(0x129405015f7bfdca0,29,53),(0x33a6a7641f6c792ae,29,54),(0x10327d4464dd728ee,31,48),(0xbbbd59e381fd9fca,31,52),(0x13e58b2aa0ae4e164,32,32),(0x2ed7061cb9f0d538,32,33),(0x40697bca775c06f40,32,36),(0x25136c98f7a5019d4,32,46),(0xc3f50a57cfa59764,32,50),(0x17ad288cfc84bab58,32,52),(0x4f9f7a0087dece246,32,54),(0x8a0a48cc61f1f1d4,33,36),(0x122ea3e7ae24cbc,33,38),(0x1f340690b21344fc,33,39),(0x6327ae494cc5325a2,33,47),(0x516d3712b94546e68,33,52),(0x9cb93ba4835bc76f4,35,56),(0x96b40100d27188dde,35,58),(0xbd4c643811d794c98,36,56),(0x58236a1c2207018,38,47),(0x26384adf86bc359c,38,53),(0x7467f6b9f2d626e7,38,54),(0x1a8a000d2d0c37f4,39,53),(0x23b490514bed7de8,40,47),(0x13fc3fa191ca418,40,48),(0x63587cca55bfdc78,41,47),(0x49c535c47d70b7c3b,43,43),(0x1915ccb07e89da4bd,43,45),(0x18dbf9145c6051ef0,44,52),(0x3120bb458c61d74fc,45,45),(0x91c4c92f98d965e7a,45,54),(0x3f1d2d5a75aa3635e,46,49),(0x92368fd30c38842e,47,55),(0x24cc0524508e56227,48,48),(0x3c9036349e89a4709,48,52),(0x1bae4e3794d0b32e,48,58),(0x83975a332cae9bc84,49,53),(0x272a8cc6654035b70,51,58),(0x5824a831096d0da53,52,52),(0x50c35f880b8c7e34,53,55),(0x423c15cb40bb27f0,54,58)]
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
theorem conclusion : AffineWireTree.Solves t7560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7560

namespace W113Vega13.C00.N7561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18805ee35b94,0x110201010011,[.raw 2 0x35fddf5 25 0x13a020404053a053905360534052e02210618020e0a0c0f13]⟩,⟨2,0x1b34615e632c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x7f704c6e0ee8,0x1001010101120,[.raw 2 0x1f7775f 8 0x13902013a020404]⟩,⟨2,0xdc7f3c3b53c8,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b027d3a64391934193304280127320e3c0d320c320302ac15]⟩,⟨2,0x4a1f618b1c68,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d02053a053905360534052e0821020e0a0c0f11]⟩,⟨2,0x7edc513056ae,0x110101011102,[.raw 2 0x35ddd5f 12 0x138020304013a0139012d06]⟩,⟨2,0x5c2ca65f23a,0x110101010021,[.raw 2 0x35dddfd 8 0x13a020404013902]⟩,⟨2,0x77e485d366ea,0x110201000111,[.raw 2 0x35fdfd5 14 0x13a01390138060136020c020406]⟩,⟨2,0x3fd487c4f864,0x1112001010011,[.raw 2 0x15fddf5 10 0x1370201390138013606]⟩,⟨2,0x79af00b45794,0x2110101100,[.raw 2 0x3fd775f 10 0x1390138013606013702]⟩,⟨2,0x2a4da98e6ac6,0x1001210111000,[.raw 2 0x1f7757f 14 0x136020c020406013a0139013806]⟩,⟨2,0x319b6ad24566,0x110021000111,[.raw 2 0x35fdfd5 12 0x1300206040136020c020406]⟩,⟨2,0x2cfd5ecb382e,0x1110021000111,[.raw 2 0x15fdfd5 12 0x130020c0206060136020404]⟩,⟨2,0x7635fb87f752,0x1211011000011,[.raw 2 0x1d75ff5 26 0x7d3a64391934193304280127320e3c0d320c320302ac15012b02]⟩,⟨2,0xb7568657e900,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13a0139012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x1ed2dfc54d7e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x1587afbde646,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7561.length) := [(0x7d8eef184ec,2,39),(0x48f8d04ef4348,3,13),(0x241868f3245c0,3,22),(0x1fb75ed469c1c,3,24),(0xfa5b66e24b38,3,26),(0x4476fb322405c,3,31),(0x5cbc6e1f49a0,3,38),(0x25f83779faa,3,40),(0x453959ddd9b6,10,38),(0x27641d27275e,10,39),(0x5f080c3568d8c,12,26),(0x489c79f77a0,13,13),(0x18e0a0537e18,13,14),(0x29eb519dd81e,13,47),(0x11e8d469d32a6,13,51),(0x226a220f927da,13,52),(0x13822b60aa4e4,13,55),(0x586c2af6a80,14,39),(0xd382aa8f7cde,14,47),(0x217b16c9db08e,14,49),(0xeedf443143b4,14,57),(0x17b07698f001a,14,58),(0x300044a6d568,16,24),(0x1b57395c5b60,16,48),(0xed53efbf358,17,24),(0x1a6732bb8fa6,17,57),(0x6220d0e0ac7e,18,48),(0x1c16e2d132262,21,54),(0x5ea825909c2e,21,57),(0x548e50c456b6,21,58),(0x1c0f6a63612f8,22,36),(0x16b5655797ddc,22,48),(0x109358498d15e,22,52),(0x27b09921b30,24,24),(0x3a0ed8549e30,24,32),(0xf4bd3d872b4,24,39),(0x139f703e8406,24,46),(0x26cde6ac2e252,24,47),(0x2d12ffb5cb634,24,54),(0x3b2544044544,24,57),(0x99f071335464,25,29),(0xb894657ab5f4,25,35),(0x56128e5c9508,25,46),(0xa571bd14ed4c,25,52),(0x9d2c846728ea,25,54),(0x182f10f53d3a4,25,55),(0x2ffa968ecf36,26,43),(0xcdbd1b0b832a,26,48),(0x23d55cfa88644,26,57),(0x7d5d2c9a15ec,32,32),(0x145d8650f033c,32,43),(0xa6327b354d88,32,45),(0x118b1afc505e2,32,46),(0x1900da5f3126,32,49),(0xfa7b261a4892,32,52),(0x6b817b44e04,32,54),(0x19325937a621c,32,57),(0x1690d69462126,33,47),(0x12932776710dc,33,48),(0x178dc3005182,33,53),(0x15837bdfa1da8,33,54),(0x1f18131bf1792,33,58),(0x13f2453a2f19,39,56),(0x9ae008b9329,42,57),(0x1f2a8c2ae9971,45,45),(0x13f6aabb6d77f,47,55),(0x2581091fd51,48,51),(0x4c70b2172595,49,55),(0xfd68ace1f060,53,55),(0x2e6e37e81e52,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7561

namespace W113Vega13.C00.N7562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x58e12b86ed210,0x1001210101100,[.raw 2 0x1f7775f 25 0x136020c02020605380530052f0a2402210220041d02190f11]⟩,⟨2,0x7005e0016cd34,0x110201010011,[.raw 2 0x35fddf5 25 0x5380530052f0a2402210220041d02190f110136020c020206]⟩,⟨2,0x89eb1de8e1174,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b023c381937232f232c012901280a1f220e019111]⟩,⟨2,0x1a14132ba3914,0x100101211100,[.raw 2 0x37ddd5f 27 0x12b0206040f380530052f052e0a2d0a24041d021604150a0a1415]⟩,⟨2,0x459458367a2c0,0x110101010021,[.raw 2 0x35dddfd 23 0x5380530052f0a2402210220041d02190f110138020204]⟩,⟨2,0x25613a0997332,0x2110101100,[.raw 2 0x3fd775f 8 0x136020204013702]⟩,⟨2,0xaae827f805d94,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1380132013006012a012901280127012614214620141a01af11]⟩,⟨2,0xbb468caa1c00,0x110101210101,[.raw 2 0x35ddddd 17 0x5320530192d012a0a210c201e0d013802]⟩,⟨2,0x4342b6640cb84,0x1211011000011,[.raw 2 0x1d75ff5 22 0x3c381937232f232c012901280a1f220e019111012b02]⟩,⟨2,0x5b2d1e1093b6e,0x110021000111,[.raw 2 0x35fdfd5 32 0x13002060478384136412f052d022818210220161d16194618160f020d01eb19]⟩,⟨2,0x1183d35c8112c,0x1110021000011,[.raw 2 0x15fdff5 29 0x1380130012f0206080a36053002210420021d021a02190618020e0f13]⟩,⟨2,0x5da346550e00,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x1a7052b7fc50a,0x1201101111000,[.raw 2 0x1f5d57f 39 0x79d3801af3502de2f01af2b092910265a21018c20461d461701a01202ac11460d0bdc1b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7562.length) := [(0x1d835495d67448,3,13),(0x22aaa12ac0bb4,3,23),(0x5cb9616faacd0,3,25),(0xb7223e0ffbe38,3,26),(0x1a01f376c80ac,3,31),(0x1e300fd535114,3,38),(0xfb33a3d895dac,10,14),(0x16a22b8a6a9f0,10,27),(0xb95c87572c1b0,10,31),(0x629a3fa552bb60,10,54),(0xef452707b8afc,12,32),(0x1ca586020edcc,13,33),(0x13271564844dc0,13,47),(0x230cce2c239a4,13,51),(0x140c9d94ba237a,13,52),(0xa34c3e6dbf360,13,54),(0xd1b409f4b02c8,14,14),(0x244c27a0afdd8,14,32),(0x333056e793fc,14,38),(0xc50a3dc9038a,14,48),(0x32c82cbe4c834,14,49),(0x2f672fb5f02,14,55),(0x1a0a5c0f59f076,14,56),(0xb8a49d57a4c2,15,48),(0x3fdc8f21e8e28,17,32),(0x3915f63b1d7c4,17,55),(0x301f21e49ff10,18,33),(0x1fa1ee361300c,19,33),(0x3428265747228,21,22),(0x44f68dd51c950,21,46),(0x8fbbe76d67df4,21,54),(0x2d080649b749c,22,24),(0x667d1d633124,22,31),(0xb3a08834d04d8,22,36),(0x12530ca5ab8684,22,47),(0x107edc46024084,22,56),(0x3c91ed69c38f0,24,24),(0xfceae7560eb0,24,38),(0x5d690055ff18,24,39),(0x5751b2142bba0,24,46),(0x11e31a69df5f7a,24,47),(0xe1472d961619c,24,52),(0x9b04c9449f53a,24,54),(0xae165aafb059e,24,56),(0x64b7aa81af198,25,29),(0x772a6a7e0ba9c,25,33),(0x4dc5dde83834a,25,45),(0x2a05b929b18e8,25,52),(0x3d6dd20515414,25,53),(0x85ef3a964b492,25,55),(0x37708dd9cf4a4,26,26),(0x55386f04035ec,26,45),(0xc19668c56ea92,26,47),(0x132f72a2e47ddc,26,48),(0x4a2a47586d146,26,52),(0x1ae64ea4249e08,26,56),(0x44c762dea6da4,31,33),(0x9d3ee7d4f7268,32,32),(0x53527162bca24,32,46),(0x191037224bee2,32,48),(0xdbb8f5b3321c0,32,52),(0x36974c57368,32,56),(0x8082380c10e4,33,40),(0xd946a894cf9b0,33,47),(0x1cef6377d94b62,33,48),(0x61a41510f3432,33,51),(0xe58415f6c02da,33,56),(0x11d4d4f9e5678,38,48),(0x5f882da49894,40,48),(0x1288750407fe09,45,45),(0xe69f85facc522,47,55),(0x26805b16d9d1f,48,48),(0x515abea99deae,49,55),(0x9638325b9a009,52,56),(0xc9c5cd651a93d,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7562

namespace W113Vega13.C00.N7564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1fc8ca08c,0x1111021010011,[.raw 2 0x157ddf5 22 0x2290128012701261421141a0a0e3c0d01af11013702]⟩,⟨2,0x83c3eb624,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b021e381435143414330530142f052c0127142304120a100e0e180d01871b]⟩,⟨2,0x58f0013ca,0x1211011000011,[.raw 2 0x1d75ff5 32 0x1e381435143414330530142f052c0127142304120a100e0e180d01871b012b02]⟩,⟨2,0x36238c56,0x1110201010011,[.raw 2 0x15fddf5 10 0x12f0201040137020904]⟩,⟨2,0x53658ad0a,0x110101001112,[.raw 2 0x35ddf57 31 0x19381937283519340f30282e01270a23362104160215020e500c7d1b012d02]⟩,⟨2,0x36edec718,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110137020c04]⟩,⟨2,0x48c320fa,0x1111201010011,[.raw 2 0x157ddf5 29 0x538142f02210c1d041a0614041304110210020e040d0a0c2d19013702]⟩,⟨2,0x53c0f970,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x45579518a,0x1001010110002,[.raw 2 0x1f775ff 31 0x12d0219381937283519340f30282e01270a23362104160215020e500c7d1b]⟩,⟨2,0x1af75c0e2,0x1210101100,[.raw 2 0x3f7775f 10 0x137020904012f020104]⟩,⟨2,0x1287faed2,0x110101201100,[.raw 2 0x35ddf5f 33 0xf38143714351434052f282e0127142308211c200215040e1e0c5f1b012d020104]⟩,⟨2,0x1373a63c,0x10210101100,[.raw 2 0x3df775f 23 0x137020a040a35052b0221021d02190218020d1e0c0f11]⟩,⟨2,0xc71f43c0,0x1010210101100,[.raw 2 0x1df775f 23 0x137020c020a060a35052b0221021d02190218020d0f0f]⟩,⟨2,0xcc1d9748,0x110201010111,[.raw 2 0x35fddd5 23 0x531052f052b0421021d021902150a020f110136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7564.length) := [(0x52f7d96a80,1,2),(0xb106b67a8,2,20),(0x20aed2b08,2,39),(0x24b6796,2,49),(0x4c77179904,2,53),(0xe4697035c,3,13),(0x541d993178,4,45),(0x27c5090118,4,46),(0x35ae2fc824,4,47),(0xa48dd0562e,10,55),(0x68d7ffd094,12,12),(0x2f4d60500,12,22),(0x1d663eefa8,12,33),(0x2778801084,12,46),(0xa4f5733ee,12,48),(0x206570580,13,29),(0xc6505404,13,33),(0x9b2fbeec2,13,46),(0x601062b40,13,47),(0x492778a94,13,56),(0xd1606880,14,24),(0x3643652b4,14,29),(0x90762fae,14,33),(0x4a641253a,14,48),(0x601062b40,14,49),(0x121fb7bb10,14,56),(0x24cd21a6a,16,48),(0x185ad1e80,16,56),(0xcf2b7a18,17,29),(0x52f1c2e4e,17,33),(0x4d235684,22,24),(0xa0bda736,22,48),(0x1284ff498,24,26),(0x439720992,24,48),(0x17194bb358,24,53),(0x663a04970,24,55),(0x13c61654ca,24,56),(0x92005903c,25,29),(0x60a4fae40,25,32),(0xe9e79b95c,25,35),(0x3fc93f468,25,46),(0x2054b0d49c,26,35),(0x8f0ad0d8,29,29),(0x6c245cdf0,29,32),(0x3ea70760a,29,33),(0x1f140d865c,29,35),(0x144b1e9222,29,53),(0x158c969e10,29,56),(0xc158c8dc4,31,56),(0xeee7b8ac,32,43),(0x192f387690,32,46),(0x223c71936,32,53),(0x194b53192,32,54),(0x87d71660c,32,55),(0x946e33c36,33,33),(0x1ca92f6c62,33,46),(0xb0a57f237,33,51),(0x5251877eb,33,56),(0x140e1b02,39,56),(0x4eab14fd,40,56),(0x4958483f4,46,47),(0x1de328f13,46,48),(0x4958483f4,46,49),(0x26c1583422,46,55),(0x5c00d4209,47,48),(0xce861e73a,48,48),(0x10b68e7b4d,48,53),(0x1eb239d43,49,56),(0x96b5fefc3,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7564

namespace W113Vega13.C00.N7570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xdb2adb0280,0x110101020110,[.raw 2 0x35ddfd7 8 0x13d02012d020304]⟩,⟨2,0xa7ce1b8dc0,0x110201011110,[.raw 2 0x35fdd57 28 0x13c02733b413732362835692d022a01290a1d1e1a0a18101401b417]⟩,⟨2,0x641ca833c,0x110101021110,[.raw 2 0x35ddf57 6 0x13c02012d02]⟩,⟨2,0x187d66b39e4,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b02373b37330327081f161908160812160e260d460301cd15]⟩,⟨2,0x242f610c34,0x1111021010011,[.raw 2 0x157ddf5 22 0x2290128012701261421141a0a0e3c0d01af11013702]⟩,⟨2,0x6f2ebf2ed2,0x111021010011,[.raw 2 0x357ddf5 19 0x537052c0220021d021a040d0a0d0137020c04]⟩,⟨2,0x549cd21d98,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c0137012d020c08012c02]⟩,⟨2,0x60722479f4,0x1001010111002,[.raw 2 0x1f7757f 34 0x12d020304693d01823b3c3846370182353c3001270a234a211c163015020e02de19]⟩,⟨2,0x18880b5d9a,0x111021001011,[.raw 2 0x357df75 14 0x12c020304013d0137012d020c08]⟩,⟨2,0x67def2a37c,0x1211011000011,[.raw 2 0x1d75ff5 26 0x373b37330327081f161908160812160e260d460301cd15012b02]⟩,⟨2,0x58252da,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020304013d02]⟩,⟨2,0x43db7b642a,0x110021001111,[.raw 2 0x35fdf55 18 0x13c01340130020308013d0136012d020c08]⟩,⟨2,0x6ccac05f9e,0x110201010101,[.raw 2 0x35fdddd 10 0x139020136020c020106]⟩,⟨2,0xb8902bc9c,0x1001010201111,[.raw 2 0x1f77f55 35 0x6e3b6e376e3505276e23061f01a61a32160612160e5003039f17013d0136012f022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7570.length) := [(0xcbb2de2924,1,24),(0x827ec4a56ac,1,32),(0x10a279454cb0,3,13),(0xf2bf979bec,3,26),(0x2422235032,3,38),(0x3748ddd9294,3,45),(0xadad1165ce,10,53),(0xaff515a1ef4,10,55),(0x96648c1edfc,12,57),(0x3ad712b520,13,24),(0xc412946770,13,25),(0x5483e5467e,13,58),(0x209acf9f10c,13,59),(0x8d8ab56c60,14,22),(0x15d176d9d0,14,29),(0x3d45ce60530,14,51),(0xadc2158fd6,14,53),(0x6429531668,14,54),(0x29e35332fe0,14,59),(0x3783e84eee6,14,61),(0xe5caab57e4,17,22),(0xcf2db54790,17,26),(0x1aa38026c4,17,33),(0xbb991de110,17,60),(0x8079d8c486,17,61),(0xf5bea98f2c,22,22),(0x6d02f0612,22,39),(0x525c4dc3e,22,53),(0x59625f9d916,22,55),(0x2ce73f04850,22,59),(0x4af507f5fb8,22,61),(0x566ab509c,24,25),(0x1536f166444,24,43),(0x75a791d90e,24,51),(0x112e635bf2a,24,53),(0x41cfe8241cc,24,54),(0x5309a7f2efa,24,59),(0x105cf714fac,25,29),(0x96c8b96510,25,32),(0x72ed7ccb2,25,45),(0x28494238f00,25,58),(0x4ca79f5f94,26,26),(0x48aee973d4,29,32),(0x1b395ba924,29,33),(0x2d452fbe55e,29,52),(0x1b885424f70,29,60),(0x6c145ec600,29,61),(0x433b17d61b0,32,35),(0x36cfc50fbba,32,43),(0x3d8daa2abe6,32,54),(0x24c0689252,32,56),(0x4199e1fa26e,32,59),(0x1125959a6ca,33,43),(0x426882d2410,33,46),(0x2ac0ef8b684,33,51),(0x15245fdb05e,33,56),(0x1cb73386266,33,59),(0xe8fa5349fc,35,50),(0x54fe664ab37,43,45),(0x10d810fba06,43,58),(0x58fc824a0d3,45,45),(0x8ad62e3af9,45,58),(0x2a85ded258,47,58),(0x15e9b288a7f,53,57),(0x627756bd89b,54,57),(0x45fb5b7a197,57,59),(0x5c804065d20,58,58),(0x81666e271ea,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7570

namespace W113Vega13.C00.N7571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x586f58fe0,0x111021010011,[.raw 2 0x357ddf5 19 0x537052c0220021d021a040d0a0d0137020c04]⟩,⟨2,0xc58c8f2d0,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02643d643b23352330412c08270e210c1f0e191a160c131a0e01840d03ef1b]⟩,⟨2,0xd3ba061c,0x110101021110,[.raw 2 0x35ddf57 6 0x13c02012d02]⟩,⟨2,0x7c98cbdf0,0x110101010102,[.raw 2 0x35ddddf 8 0x13902013d020104]⟩,⟨2,0x4e655e62a,0x110101012110,[.raw 2 0x35dddd7 6 0x13c02013d02]⟩,⟨2,0x62c2b0b42,0x110201011110,[.raw 2 0x35fdd57 28 0x13c02733b413732362835692d022a01290a1d1e1a0a18101401b417]⟩,⟨2,0x375071206,0x120111100,[.raw 2 0x3fdf55f 37 0x13c0137012d06643d643b23352330412c08270e210c1f0e191a160c131a0e01840d03ef1b]⟩,⟨2,0x4f3a5af52,0x120101100,[.raw 2 0x3fdf75f 22 0x1370202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x14e043442,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d02233d5a3b50375a3505275a23019a21081f281604110e0e02e817]⟩,⟨2,0x8c2ba5e8a,0x1211011000011,[.raw 2 0x1d75ff5 33 0x643d643b23352330412c08270e210c1f0e191a160c131a0e01840d03ef1b012b02]⟩,⟨2,0x49dd7e6f4,0x1001010201011,[.raw 2 0x1f77f75 31 0x13d020104193c19390196383231322f022903266e20141d14193c1502f717]⟩,⟨2,0x14c327ee4,0x1001010101002,[.raw 2 0x1f7777f 27 0x13d0273383c313c2f0229018821181d181916182e15160e02d915]⟩,⟨2,0x3ffa92338,0x1001010102001,[.raw 2 0x1f777fd 6 0x13d02013c02]⟩,⟨2,0xcc90411e,0x110201010111,[.raw 2 0x35fddd5 29 0x73383c313c2f0229018821181d181916182e15160e02d9150136020c04]⟩,⟨2,0x484a813c,0x1011010201011,[.raw 2 0x1d77f75 14 0x13d020a020106013c0138013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7571.length) := [(0x5b1479d50,2,20),(0x35c45c2908,2,29),(0xfe2a73aea,2,46),(0x2c348b9f9c,3,13),(0x6219d93a2,10,39),(0xd5f474ea44,10,55),(0xa4fa0cdec,12,26),(0x1715d4ae0,12,32),(0xf378fed50,12,33),(0xb48debc7c,13,13),(0x744ee9f78,13,25),(0x108972f0bc,13,58),(0x16745c305c,13,61),(0x5cae93484,14,14),(0x1b3d2f3d0,14,20),(0xf3db797d4,14,22),(0x14192c834,14,29),(0x1012170b34,14,49),(0xe4c6cb506,14,53),(0xe0559d3c4,14,59),(0x2ce60f45c,17,22),(0x2bc893ca8,17,35),(0x62637a650,18,60),(0x341c0c43c,20,32),(0x35ef5f6d4,22,22),(0x18f0708ec,22,33),(0x251358c8b0,22,55),(0x1ba2cbcf60,22,59),(0xfbe36309e,22,61),(0x20defe5ac,23,24),(0x3bfb7bd34,24,24),(0x5bbff51ac,24,27),(0x1142ad42e4,24,45),(0x3089a3ab6,24,48),(0x1989e1b804,24,53),(0x13c4be40a6,24,55),(0x21d73ab8a,24,57),(0x30e3dc190,24,58),(0x2474de2e6e,24,59),(0xbd6b766be,24,61),(0xcf0c540b0,25,29),(0x1300cc3c14,25,32),(0xe1026bba0,25,60),(0x9d70b4ef2,25,61),(0x267692270,26,26),(0x2d12d50c,26,29),(0xbbddc7846,26,43),(0x87c4d8,29,33),(0x271682865a,29,52),(0xfad33007e,29,60),(0x1ef1ba65f2,32,43),(0xe7606acc8,32,46),(0x112c5860be,32,54),(0xd08a7e58a,32,59),(0x1c6dff1dfe,33,46),(0x1b10190ade,33,51),(0xc9fa0d4ca,33,59),(0x33d1a4092,33,60),(0x10142c37ff,43,45),(0x728e262b6c,45,61),(0x51fd90a98,47,58),(0x7e8467270,49,57),(0xebc4cfbce,53,57),(0x28cca96218,54,57),(0x1ab3fa82eb,56,57),(0x3af4a1e9b8,57,59),(0x2b5ed3c0dc,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7571

namespace W113Vega13.C00.N7572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x52d03f85162,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b026e3c6e3b6e3509276e232e1f2e160212160e01ca0d640304e717]⟩,⟨2,0xe498bf14ce,0x111021010011,[.raw 2 0x357ddf5 21 0x533052c0221022002190218020d0a0f0137020c04]⟩,⟨2,0x30dea565fc1,0x110101011102,[.raw 2 0x35ddd5f 19 0x53c053a042102200218020e0a0d013c020104]⟩,⟨2,0x1fe1bbbcb78,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013c0202020106]⟩,⟨2,0x1d1eae0051b,0x110101010102,[.raw 2 0x35ddddf 10 0x13902013c0203020106]⟩,⟨2,0xb083d1ae92,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d02643b5537643504276423018c210c1f2e1606110e0e460302ed17]⟩,⟨2,0x741afacf649,0x120101100,[.raw 2 0x3fdf75f 22 0x13702012a01290128012701261421141a460d01af11]⟩,⟨2,0xbcfa6f28a4,0x1001010100112,[.raw 2 0x1f777d7 10 0x13c0202020106013a02]⟩,⟨2,0x2d6533848c6,0x1211011000011,[.raw 2 0x1d75ff5 29 0x6e3c6e3b6e3509276e232e1f2e160212160e01ca0d640304e717012b02]⟩,⟨2,0x4ffc90b02c3,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13c020104012a012901280127012614214620141a01af11]⟩,⟨2,0x11ada4b59f3,0x1001010201011,[.raw 2 0x1f77f75 35 0x13c020302010603c23801af3101af2f04290b26282102c020461d461901b41508b315]⟩,⟨2,0xebfdb082b1,0x1111021000011,[.raw 2 0x157dff5 31 0x6e3c6e3b6e3509276e232e1f2e160212160e01ca0d640304e7170137020404]⟩,⟨2,0xf669b05c45,0x110201010111,[.raw 2 0x35fddd5 31 0x73383c313c2f022a018821181d181916182e15020e140d02d9170136020c04]⟩,⟨2,0x8beff15864,0x1011010200011,[.raw 2 0x1d77ff5 12 0x13c020a020106012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7572.length) := [(0x1b572b82a3,2,39),(0x5a89564baf5c,3,13),(0x8a94f3718dc,3,20),(0x8dec0e1896,3,29),(0x2c3bc0e884f6,3,33),(0x16fdd6912789,3,58),(0x1eb202e720f2,6,29),(0x64f52077824f,10,55),(0xa8daaa40e2e,10,59),(0x78aff84b250,12,26),(0x4357d896ce0,13,13),(0xca38d495e8,13,25),(0xf227375d01a,13,35),(0x472bfbaec59,13,45),(0x2fc7a6c8e77,13,60),(0x5aeb275a4bc,14,14),(0x314b22f1ad6,14,20),(0x23131eb544e,14,29),(0x35ea7784fed,14,49),(0x9474ae9d9b,14,56),(0x35ea7784fed,14,59),(0xf09c38412,16,24),(0x3ceca006baa,17,32),(0x37a796e794c,18,24),(0x1b00ea0c012,20,33),(0x117dfe2b0c8,22,22),(0x613bb29818,22,39),(0x2caa12b990e,22,54),(0x5cd397fce0a,22,55),(0x5254792fe3e,22,59),(0x23d3789d944,22,60),(0x65a4ecf3642,24,33),(0x1c4f8805462,24,36),(0x9bf6b24596,24,39),(0xf02cf233cb,24,43),(0x2f44bae365b,24,53),(0x871ed4399b6,24,54),(0x88211456e65,24,55),(0x841cef4d8dd,24,59),(0x32a392186c0,25,29),(0x1c79170f198,25,35),(0x43b0c30f60c,26,26),(0xd4006840a0,26,43),(0x52eca9f04e,26,51),(0x1b669b9bea2,26,56),(0x276bfd5ff6,29,33),(0x1ec016f85a8,32,32),(0x3ebb48db3d,32,38),(0x41cca12b14,32,39),(0x470e07f32d,32,43),(0x29648c3fc63,32,46),(0x66cfbbd34f4,32,54),(0x768a3ad0a53,32,55),(0x450a669321e,32,59),(0x192e820e9,33,39),(0xdcfbc64d5b3,33,46),(0x495cd490068,33,49),(0x5f2cbf48936,33,51),(0x64f94a39357,33,53),(0xa88993d899e,33,59),(0x1d415b1b9040,35,35),(0x9371a1ca4cb,35,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7572

namespace W113Vega13.C00.N7574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19bdf8d5ac,0x1001010101112,[.raw 2 0x1f77757 29 0x19371e350a3414230221161a0e1602110410060e280c1e035519013c02]⟩,⟨2,0x2c9b9c1d90,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4b77c5f5c,0x1001210101110,[.raw 2 0x1f77757 23 0x5370f35012714240a1a061806140a0c0a012d13013c02]⟩,⟨2,0x15974f6548,0x110201010011,[.raw 2 0x35fddf5 27 0x13c0201040f370a360535052f0618041602140411040e140c2315]⟩,⟨2,0x76f309ae4,0x1110201010011,[.raw 2 0x15fddf5 10 0x12f0201040136020204]⟩,⟨2,0x217338ced4,0x110101010002,[.raw 2 0x35dddff 29 0x13c0219371e350a3414230221161a0e1602110410060e280c1e035519]⟩,⟨2,0xc240e711a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0137012f020c08012c02]⟩,⟨2,0x74584a3f0,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x1c0ffb231c,0x120101100,[.raw 2 0x3fdf75f 22 0x13702012a01290128012701261421141a460d01af11]⟩,⟨2,0x15bda1dc4,0x110101020001,[.raw 2 0x35ddffd 8 0x13c02013b020c04]⟩,⟨2,0x1346e9d12a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe51c2898,0x110021000111,[.raw 2 0x35fdfd5 14 0x130020604013b0136012f020c08]⟩,⟨2,0x272f4ba7e,0x1110021000111,[.raw 2 0x15fdfd5 14 0x130020c020606013b0136012f06]⟩,⟨2,0x2006e1692,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7574.length) := [(0x1ba734158a,2,39),(0x1116347695c,3,13),(0x4d1a70ac58,3,14),(0x10dc35077c,3,21),(0x2bb2a7d004,3,22),(0x82cf29f750,3,26),(0x1af8d14616,3,38),(0x9aab57760,6,22),(0x104646db00,10,39),(0x8bbc2b9ae2,10,52),(0x178c22df8c,10,53),(0x503ca8656a,10,54),(0x4a25620128,12,17),(0x1105f53910,12,22),(0x3902293764,12,24),(0x1027386105c,12,26),(0x56bd344324,12,33),(0x9de24643c,13,14),(0x2af2735894,13,48),(0x1fbb37f156,13,52),(0xcf6459ac2,13,55),(0xca92da950,14,14),(0x9f5713c70,14,22),(0xbd8dbfb0,14,39),(0x7da9ac6d0,14,51),(0xa916449c0,14,52),(0x5b9ce90d4,16,24),(0x924879b68,16,33),(0x18412c7738,17,25),(0x8217fcd8e,17,59),(0xe969f7420,18,32),(0xa13513ee8,18,33),(0x1e2403ad8,21,22),(0x172584bc46,22,52),(0x6f1a5819c8,22,55),(0x2489d84f90,24,25),(0x38be332e2a,24,43),(0x2789c82b92,24,47),(0x51fb3a24b8,24,54),(0x2998348944,24,55),(0x1cca5712fa,24,56),(0xe4ca72b1c,25,29),(0x11e6ce9458,25,32),(0x18d0f5ddb6,25,57),(0x23d1f94c56,25,58),(0x14bd0497a6,25,59),(0x1a5786c438,26,33),(0x163dfbb1914,26,35),(0x2930f1ef60,26,48),(0x16abfcc904,26,58),(0x2512b10094,29,60),(0x32313ee3d4,32,35),(0x9447351584,32,46),(0xc7705af7c,32,50),(0x15ebc9e4d2,32,52),(0x2d068dcd44,32,53),(0x95dedb1266,32,55),(0x16d8e53b14,33,33),(0x386513ec80,33,35),(0x2d590a9688,33,36),(0x9ec7e0a2c,33,43),(0xb7842c164,33,46),(0x23912bc0d2,33,55),(0x2a44e8396f,45,47),(0x1492e49093,47,56),(0xf0619f8b,47,58),(0x23b776f5c2,47,60),(0x4f2be5dd6c,52,59),(0x5ceddf9022,53,59),(0x1492e49093,55,59),(0x2652f1be95,58,58),(0x14e1c5f819,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7574

namespace W113Vega13.C00.N7575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x85f788c1c4f2,0x1001010101210,[.raw 2 0x1f77777 6 0x13c02013902]⟩,⟨2,0x5e1d9a90f1a0,0x2001010101110,[.raw 2 0x3f77757 6 0x13c02012f02]⟩,⟨2,0x64668231f874,0x1001010100112,[.raw 2 0x1f777d7 10 0x13c0132013006013a02]⟩,⟨2,0x193b24edb6c74,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23e7ad372a8a,0x1210101100,[.raw 2 0x3f7775f 10 0x136020204012f020104]⟩,⟨2,0xdeda396fecf0,0x120101100,[.raw 2 0x3fdf75f 22 0x13702012a01290128012701261421141a460d01af11]⟩,⟨2,0xcfbb9acebbc2,0x110101010201,[.raw 2 0x35dddfd 6 0x13902013c02]⟩,⟨2,0xbbd26bf56258,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013c0132013006]⟩,⟨2,0x20acfd2741e,0x120111100,[.raw 2 0x3fdf55f 12 0x13b0137012f06012c020c04]⟩,⟨2,0x547ff16252b2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0137012f020c08012c02]⟩,⟨2,0x17e689fd13fe,0x1110201010011,[.raw 2 0x15fddf5 10 0x12f0201040136020204]⟩,⟨2,0x5d9a87fd0f90,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0xc5fff17cb89a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd8709e75d1e,0x110021000111,[.raw 2 0x35fdfd5 14 0x130020604013b0136012f020c08]⟩,⟨2,0x14c8eb67c24e,0x100101210001,[.raw 2 0x37dddfd 29 0x193a1e380a350a34052f0f2e0a240a23041f0e1902122d17013c020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7575.length) := [(0x44bca69f274c4,3,24),(0x52633eec2aab8,6,29),(0x7996f74fdc08,10,39),(0xb8493fcd56cc,10,52),(0x7cb71ab48a4,13,13),(0x39e25e006e30,13,14),(0x9c72d10dd58c,13,48),(0x8b7d7c6db26e,13,52),(0x8130deb0c2ce0,13,58),(0x4bfd252bab6dc,13,60),(0x8bfd932480ac,14,21),(0x124f08d1876a,14,39),(0x6923c1f7a640,14,47),(0x1f6a726537fd0,14,48),(0x984f8754ba22,14,52),(0x23f68460c77aa,14,60),(0x2931ac54720,15,47),(0x18290b6195eb8,16,24),(0x5f5985443cc4,16,33),(0x1187732c93f70,16,57),(0xebe2e106d58,17,25),(0x132c064550e08,17,47),(0x6adaa638c0c8,18,32),(0x7b9504fd560,18,59),(0x73e2a1e3e7c,20,24),(0x365ef2076f84,20,60),(0x1f5b2c3f450c,21,58),(0x2991d6cf849c,22,22),(0x30a24b2167c,22,24),(0x343dd33605e,22,38),(0x2931ac54720,22,47),(0x3ddffb76f9b02,22,55),(0x18241f520ce38,22,58),(0x16eae4b4921b8,24,25),(0x1b67bf2f0d52c,24,36),(0x20e8dc9568206,24,53),(0x229f63569af1c,24,54),(0x1888ce39a73fc,24,60),(0x715f7e828470,25,29),(0x9062e1cd4c68,25,32),(0x8cf8874a93ec,25,45),(0x2ae37849ea70c,25,57),(0x22485863ca3c,25,59),(0x7a51173c2ac28,26,35),(0x7de883c949a8,26,43),(0x1b8f0b65a256,26,45),(0x35bb77d8716c4,26,47),(0xa9b909ee932,29,52),(0x534fe8e4813c,32,32),(0x34debabf48be2,32,46),(0x1f952795fb042,32,50),(0x11bf9bf339dcc,32,52),(0xe5ceff9bdb6,32,53),(0x5a5ec0048a548,32,55),(0x1462330c7c848,32,56),(0xa4d965b7aca4,33,33),(0x1c20028a504a6,33,43),(0x672a55a55e4c,33,46),(0x2f13da03dcf1c,33,47),(0x46577c8f935e,33,49),(0x153c71d0840e2,33,55),(0x14e0d60fca302,33,58),(0xa1ef2458b6ea,35,56),(0x1292694b509c0,36,57),(0x2144cde5a940,38,58),(0x1badb7e5760c,40,58),(0x20cb49a430f1e,45,45),(0x7b1b646c4922,47,57),(0x4db9ba190b4ed,52,57),(0x2e521ef1fdbd4,53,59),(0x3535dcdb1c156,55,58),(0x359a1e2acb0ad,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t7575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7575

namespace W113Vega13.C00.N7576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x100317e9eac,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a020536052f192e01280a230c210a191e0f]⟩,⟨2,0x10ba605f4ea,0x1001010201110,[.raw 2 0x1f77f57 35 0x13a02030419387337733001e62f01cd2e032914212e201a1d421c0180190a15038b19]⟩,⟨2,0x173afdebcae,0x1001010100210,[.raw 2 0x1f777f7 8 0x13a020139020304]⟩,⟨2,0x2110cf788de,0x120101100,[.raw 2 0x3fdf75f 22 0x1370202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x1dbc5743270,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18c9b643ff4,0x200100110100,[.raw 2 0x3fdf5df 10 0x13802012c020c020306]⟩,⟨2,0x31176abc456,0x110101010201,[.raw 2 0x35dddfd 8 0x13902013a020304]⟩,⟨2,0x2877547a80,0x111021010011,[.raw 2 0x357ddf5 21 0x533052c0221022002190218020d0a0f0137020c04]⟩,⟨2,0x1a4e5ace9fa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x310b5d8196,0x1000120110100,[.raw 2 0x1fdf5df 14 0x13a0137012f020408012c020304]⟩,⟨2,0x151f9e3001e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x137020c020406012c02]⟩,⟨2,0xdfc1d84d8e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7576.length) := [(0x18b5b31678cc,1,24),(0xa71ff3cef08,3,13),(0x111255b95938,3,14),(0x63d6f49903c,3,21),(0xe5b5a04da08,3,25),(0x8fbf8dbc4a8,3,26),(0x20409fa82a0,3,38),(0x6024a9b5e2c,6,29),(0x9110a39f0e8,10,14),(0xf29a0b8f28,10,39),(0x8719b49379c,10,52),(0x52202245814,12,24),(0x2c80d549bce,13,47),(0xa3474ba592,13,52),(0x5103ca9b0c,14,14),(0x109501ed8a,14,39),(0x12d9e85f788,14,44),(0x3773d4de7b8,14,47),(0x3d9b3270e1c,14,48),(0x4a9f2e9f48,14,51),(0x12d717c8a54,14,52),(0x714f530940,16,33),(0x2b2e809921c,16,57),(0xed59c6de9a,17,58),(0xd5f3831728,20,58),(0x569f23bf9c,21,29),(0x1b05241d7ec,22,46),(0x1a2e27fc386,22,47),(0x9db5ee05568,22,55),(0xfe32858420,24,25),(0xe600e1f348,24,35),(0x10c470880d20,24,36),(0x4cf17db47ce,24,46),(0x2ff564a1674,24,47),(0x488851cf874,24,53),(0x4a2fd9563e4,24,54),(0x2107259901c,25,29),(0x2c0017c0b00,25,32),(0x6b8ee7ac8d2,25,57),(0x7f460add5e8,26,35),(0xa3474ba592,26,43),(0x925d627707c,26,47),(0x139fe8b138c,28,32),(0x158c47bc74c,29,32),(0x618d9bdb12,29,58),(0x979b8ca540,30,57),(0x10658d94740,32,33),(0x251682d1fac,32,45),(0x78d450d26fc,32,46),(0xb7f3f7b6172,32,47),(0x370a652adb8,32,50),(0x494afc51a0,32,53),(0xe028c073090,32,55),(0x516fe891fba,32,56),(0x239acab4568,33,33),(0x4a48492453c,33,46),(0x3abc69e5596,33,47),(0x2be6cd776fc,33,48),(0x2d832db2088,33,56),(0x24a02b88c30,35,45),(0x3c101d17084,35,57),(0x6b111ddab62,36,57),(0x74e6b5eb80,39,58),(0x10b87b80989d,45,45),(0x2990ed11cdb,46,58),(0x6b663c0b735,47,57),(0x19b22c76f091,52,57),(0x34e0203063a,53,58),(0x2e9fe6fed94,54,57),(0x14731d1fa514,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7576

namespace W113Vega13.C00.N7577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa1fb1faa419d,0x1001010101120,[.raw 2 0x1f7775f 23 0x13902020405390530052f0a2402210220041d02190f11]⟩,⟨2,0x3cd6534c500b6,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b025539552f552c012a01270a1f0a160a12220e1e0d01f515]⟩,⟨2,0xa481e6b50326,0x100101211100,[.raw 2 0x37ddd5f 31 0x12b02060414390537053105300f2f0a2e0a2d061d0419061604150a0a1e19]⟩,⟨2,0x18471e6fd3495,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d020a39053705350a34052f0a2e0e210214040e1913]⟩,⟨2,0x1da1e02f2f9fd,0x1001210101100,[.raw 2 0x1f7775f 40 0x5390f37053605350a2f0618041602140411040e1e1505390530052f0a2402210220041d02190f11]⟩,⟨2,0xa19ed0a7784c,0x110101001112,[.raw 2 0x35ddf57 23 0xa39053705350a34052f0a2e0e210214040e1913012d02]⟩,⟨2,0x2f1204011400,0x1001010201010,[.raw 2 0x1f77f77 19 0x1390219380532053001280a2102200a151e0f]⟩,⟨2,0x4a4d44d7f55dd,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1390132013006012a012901280127012614214620141a01af11]⟩,⟨2,0x22b715c14ae79,0x110101010021,[.raw 2 0x35dddfd 23 0x5390530052f0a2402210220041d02190f110139020204]⟩,⟨2,0x1cd9859c1572b,0x110201010011,[.raw 2 0x35fddf5 40 0x5390530052f0a2402210220041d02190f1105390f37053605350a2f0618041602140411040e1e15]⟩,⟨2,0x6f1d346be1b5,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053905370530052f02210220021904180a0c0a13]⟩,⟨2,0x23bebd6b72780,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53905370530052f02210220021904180a0c0a13012c02]⟩,⟨2,0xff6cde81428c,0x110021000111,[.raw 2 0x35fdfd5 32 0x13002060478394136412f052d022818210220161d16194618160f020d01eb19]⟩,⟨2,0x135a108d76425,0x1211011000011,[.raw 2 0x1d75ff5 26 0x5539552f552c012a01270a1f0a160a12220e1e0d01f515012b02]⟩,⟨2,0xd40a8dfe4054,0x120101100,[.raw 2 0x3fdf75f 22 0x13702012a01290128012701261421141a460d01af11]⟩,⟨2,0x418723edcba0,0x110101211000,[.raw 2 0x35ddd7f 38 0x6873901af3701af3002de2f03291128642103e020018c1d4619088115013901320130020208]⟩,⟨2,0x733058c78ff2,0x110101210001,[.raw 2 0x35dddfd 35 0x19387337733001e62f01cd2e032914212e201a1d421c0180190a15038b190139020204]⟩,⟨2,0xa7d06e704464,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0xdb87b8d1f51c,0x1110021000011,[.raw 2 0x15fdff5 23 0x1390130012f0206080537052c0220021d021a04180a0d]⟩,⟨2,0x55d021bcd08a,0x110101201110,[.raw 2 0x35ddf57 17 0x539053502210420021502100a0d012d02]⟩,⟨2,0x26391d85e9b4,0x110121001110,[.raw 2 0x35ddf57 28 0x4b397d373231192f192c0327022646210a0e1e0d640601af17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7577.length) := [(0x15c6fa46c81104,3,13),(0x36df9d803d020,3,31),(0x106dbf456b17f,3,38),(0x498e8ffa4cb0,3,40),(0xf1f59be7e6f8,10,39),(0x1182eb96dd0ac,10,40),(0x180c330b5494,10,42),(0x551690219106a,13,46),(0x57b2be7189046,13,47),(0x75c158810404,13,48),(0x7a1e8ad0abdbc,13,52),(0x18dc5da4a5c89,13,54),(0x9aadc495f99,13,55),(0x5cd5b93ea8352,14,14),(0xfd2793d377b0,14,18),(0xfe92e395eac8,14,22),(0x22770f304a01e,14,31),(0x36bca53cb16,14,40),(0x3b57ca4e1529c,14,46),(0x132ba81f8fd03,14,47),(0xd22c40dee475f,14,57),(0xa2cb78ed27f4,16,33),(0xcb34715dc5b6,17,26),(0x2bbb0f5444a76,17,32),(0xae208e3fedde,18,33),(0x6ca0547770d4,20,24),(0xd8d508cc26ce,21,29),(0x14903cd6a064c,22,22),(0xd9cddf0801439,22,55),(0x8703d9b4dab6,24,24),(0x7586408e508,24,29),(0x52b7dfcb326b,24,39),(0x322daf9ac05b,24,42),(0x1dabe5270a94e,24,46),(0xcb855d72220fd,24,47),(0x785d84e44b3a9,24,54),(0x37b809cdb8544,24,55),(0x270a771ba64e6,25,29),(0x40b2a452b13e8,26,26),(0x1dabe5270a94e,26,43),(0xd57d7c1178e02,26,47),(0xe0882fd5d7cee,26,57),(0x13f54fbd808ac,31,33),(0x2c60ef11577d2,32,32),(0x1e4aa9e2c9a,32,39),(0x33d68e33da95f,32,46),(0x520208ec730c0,32,47),(0x3dd1b38a270db,32,52),(0xa3e5e07f002d7,32,55),(0x27a70a7d570ca,32,56),(0x3e7184e045e8d,32,57),(0x6d0f17ff3e7e,33,33),(0xb9d78d46e4dc1,33,47),(0x2313c94c6487e,33,48),(0x64a3c41a9da30,33,51),(0x1ca18b24e26b3,33,53),(0x2b9bfd4cc9e9e,33,57),(0xc1ce72d84300e,45,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7577

namespace W113Vega13.C00.N7581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc3ec036086656d660,0x110101001112,[.raw 2 0x35ddf57 19 0x53905350534052e0621021f0216140f012d02]⟩,⟨2,0x1c84ef0338726d6076,0x110201010011,[.raw 2 0x35fddf5 23 0x137020104053905350a340531052e081802160a031411]⟩,⟨2,0xb7204f5370174fd7c,0x110101010002,[.raw 2 0x35dddff 21 0x13702053905350a340531052b061a04160a031411]⟩,⟨2,0x26c3855924a33431a0,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b023739193537341e33192c01280a160a100a0e2a0d01b915]⟩,⟨2,0x52ac40bf6ececaff0,0x1001010101112,[.raw 2 0x1f77757 21 0x53905350a340531052b061a04160a031411013702]⟩,⟨2,0x10ed376feba36e4528,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053905350534052e0621021f0216140f]⟩,⟨2,0x73bad9c26f6bc6ba4,0x1211011000011,[.raw 2 0x1d75ff5 26 0x3739193537341e33192c01280a160a100a0e2a0d01b915012b02]⟩,⟨2,0x18397d4c134b154da,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5ef1cebceed72d9c,0x1001210101100,[.raw 2 0x1f7775f 23 0x53905350a340531052e081802160a0314110137020104]⟩,⟨2,0xb30f06815bf0bbdea,0x1001210101110,[.raw 2 0x1f77757 25 0x539053505340531052b021a0219021804140a030f15013702]⟩,⟨2,0x1c41d808227ca670a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1abf2405727490a02,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x45ad49e1655617a42,0x110101201100,[.raw 2 0x35ddf5f 23 0x53905350a340531052e082002160a031411012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7581.length) := [(0x4c8dd83d014b0eb30c,3,13),(0x8e9d8dc93d13dcfa04,3,14),(0x22f16f8cbd6080ac18,3,15),(0xa621d6533a5e781b0,3,22),(0x5f04e88b981b4d4118,3,33),(0x3288b9dbe81987018,3,38),(0xaf3d822448f012a0c,3,40),(0x1acba7bff12420f5ae,3,54),(0x2ca25ca77998cefa6,10,39),(0x5119c0d23d219ba54,13,29),(0x38c1a11d559b59430,13,45),(0x150d1ac8bd83bc29ba,13,47),(0x1c9bcb1953161e1ee,13,51),(0x7fb2feb6e1fe70ed6,13,52),(0x29c83c7e9925c4d1c6,13,53),(0x1c119d879177be988,14,20),(0x45f09e4b4207cc034,14,31),(0x1ca322edaa5ea87f4,14,36),(0x3b7dc72a24c27100b6,14,49),(0x24cefda36ad701021c,14,51),(0x5b565be08a8788202a,14,57),(0x4337cadae1d91a33c,16,24),(0x4d581538bd667b524,17,25),(0x1296ebc6902d57ec98,17,45),(0x7cb4618d1a2b77724,18,24),(0x102f089a7b87dac9bc,18,54),(0x354150f216b365774,18,55),(0x1a072426d02a6cacbc,18,56),(0x4d008c0717f4ce044,20,32),(0x4a1cbe6df71faf574,20,56),(0x55b6a6d91f3a83104,21,48),(0x1b20216144bf097344,21,52),(0x1edde47adee1fc0c,22,38),(0x111afe8df33c066714,22,44),(0x1f2d540c915da72254,22,48),(0x157e6069bc2a4924ee,22,52),(0x24037a9bcd6957c550,22,57),(0x123edfdf67c9769b2a,23,48),(0x28114941409e8bae,23,54),(0x1dd3deef75e14562c8,24,35),(0x5969d2047a1799e48,24,39),(0x26ec34e914aee561e,24,40),(0xa5b55c8241281aaa6,24,46),(0x995c70f6dde23a03e,24,57),(0x708e2521dd6b027a0,25,29),(0xe6e3fe5a7105f9590,25,32),(0x22d24433a953ebd430,25,35),(0xb60faee49f531337a,25,45),(0x19da773fd98ca11f92,25,54),(0x59a29e65eb3ff260a4,26,35),(0x195718189949ea1464,26,43),(0xec3012ab09c0daa,29,39),(0x686c6ded777892de,29,43),(0x10a4073765a0b408b8,29,49),(0x2f6381d3496c580bb8,29,52),(0x106987e8f09447693a,29,53),(0x3a7f4e750c6c9f7e,31,48),(0x127f166029b9e98fa,31,55),(0xc67fba96536a747ca,31,56),(0x5f5044be44f46de098,32,36),(0x291ff5da22208aa10,32,43),(0x8691f08dcc859caef8,32,46),(0x2e92882dced7002590,32,53),(0x7da91a916c6f9cb4,33,33),(0x779aafdac327d61dc,33,48),(0x329c7b86a9731164ce,33,55),(0x1b7d0465a075a323b2,33,57),(0x79cc085c96b57c6b3,38,52),(0x4b0b0ccb59ca3444d,39,56),(0x9ee63daabe078a6,40,51),(0x294b4d94cd6720d56,40,55),(0x28d73c88bb8e8bd896,43,45),(0x30dc837997bb08697c,43,54),(0x7791c8f6ea7da6f,47,51),(0x8ce99b2bb84caa1b7,51,52),(0x2d80a86bf3fe41dce6,53,56),(0x347f7d8d8d8123c94,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7581

namespace W113Vega13.C00.N7585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xd9b702e54c18b6d8972ecc,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0xa885e211c7ce77294ce5e2,0x110101021110,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x1547483a095a83bf54f95a4,0x110102011100,[.raw 2 0x35dfd5f 8 0x13a020134020104]⟩,⟨2,0x8f70dc7befd8620c218eb6,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053c05350534052c02160210020e040d1411]⟩,⟨2,0x1a275c01a3d0fde06525a6,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x5f6c0f9eb0814c3dc5e98e,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013a02]⟩,⟨2,0x326b9890745d7e688bf04,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x68311837c2f172e695137e,0x210010001111,[.raw 2 0x3df7f55 31 0x130020304233c233b2d35192e322d192b022728230a1d1419081806115519]⟩,⟨2,0x8933cd3add5361a78f530,0x210101011100,[.raw 2 0x3dddd5f 23 0x13a020a350a3414330f2b0a23021a04190410280c1913]⟩,⟨2,0x542c1572eccf788ec7a2f6,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa3c0a39053502190418021402100a030f110130020604]⟩,⟨2,0x2eb7b81942044bb08c4c32,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x47f1e24c0148627d94e80,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x5d97a6dbdd01f2888edcf4,0x110021000111,[.raw 2 0x35fdfd5 23 0x1300206040a3c0a39053502190418021402100a030f11]⟩,⟨2,0x1eccc4ecea095f3ba93a64,0x1010121011,[.raw 2 0x3f77775 10 0x1390203020106013b02]⟩,⟨2,0x237eb25640f4b8c66be5cc,0x110100210100,[.raw 2 0x35dfddf 16 0x13b0139012e02010801340203020106]⟩,⟨2,0x31bb459dc67f868e6ee99a,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0xa2051ef111d7aeed522a32,0x1010120111,[.raw 2 0x3f777d5 10 0x1390202020106013c02]⟩,⟨2,0x37359f527c01c7a6fd1c78,0x201101010001,[.raw 2 0x3f5ddfd 16 0x13a0135012d0601310223020c020308]⟩,⟨2,0x800daceeeb338f3bd0c1a,0x110121000110,[.raw 2 0x35ddfd7 10 0x131020604012d020304]⟩,⟨2,0x1208c486fb758886ece92,0x1001011201011,[.raw 2 0x1f75f75 16 0x1340203020106013b0139012e020108]⟩,⟨2,0x4bb2e0fe39d6b43d6822e,0x1001210100011,[.raw 2 0x1f777f5 19 0xf350f2d14240219021604140210140f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7585.length) := [(0x1e2ecd09cc2e651f03195a,3,38),(0x9b78586e8cb6764adf067c,3,41),(0x5f33d466e9016f325dbd8,3,42),(0x3f401cd4e5a54df7997c80,13,53),(0x64949afad29aab7df332b4,14,22),(0x126ac0a7b75512eaeb5ee4,14,33),(0xf6ea95aa8afb90bb33bf22,14,48),(0xb23c1c97632b797c5b6d88,14,51),(0xbc925264d6862e246a5a44,16,24),(0xc8963140099042f4750cf0,16,25),(0x1b24d968b63c8903b30924,17,29),(0x65623d36112606cbea248e,17,60),(0x1ebd59647b52477be6f5814,18,49),(0x1ea7e6c7df29359e4793c68,18,60),(0x8300f8c0517eb84714ac0,20,21),(0x39b7747c534eb2e70bfd74,20,22),(0x70c3d50e17d1bd5053ab74,20,31),(0x171fec78b79e3d4ef32dd6,20,39),(0x160fe9f2d89bd88fabc1b4,21,39),(0xde4ab27547f6d955441934,21,46),(0x7d40409b9ce8df278d453e,21,51),(0xa4c2ca14dd008c0cb93482,21,53),(0x271f7f58b22d2db4260f7e8,21,60),(0xf6a93fc67d862c36c1f4b4,22,24),(0x12392d1c412d0b862e9cd98,22,31),(0xb259d164f0cb8d8580a8ec,22,58),(0xb977fe1ccdf99ee5408790,23,24),(0x87234a2103d2f5dd19168e,23,49),(0x270ed8a1f884feea516894e,23,57),(0xa188660050bfb1c53afe68,24,26),(0x6df8685dbea47c690d7490,24,33),(0x187b00ea0a3a4bcc34c8f3c,25,25),(0x67d37a0d0adf4b79685f4,25,39),(0x108d2708156c81b5bf7b7a,25,41),(0xd28563919b42732653bd98,25,52),(0x204a94c999386688082b4e4,25,57),(0x542537b785860c3b2ac1fb2,26,43),(0x4a1a74104c373b5e7256a7c,26,51),(0x124f01cfda9ac9fb3ee27f6,26,53),(0x3d3a0cc7bdfa8cf3bdb6200,26,60),(0x593686736489d49650a360,27,53),(0x1365a28ee2e61f507ada4,28,58),(0xe87f555548b763b64edb8,29,32),(0x62d918e02eaec582b8a894,29,53),(0x23307ce479c8b48e8f417f2,30,49),(0x1d2f598543d3878ba812f4,30,57),(0x22f1a254d5d13378d5df082,31,48),(0x91b60e9d5545482ffbf1b6,31,51),(0x429f4fc16caa6859a14098,31,55),(0x9e7a8583f75f231e3a8fa,32,39),(0x25808779d92961687177436,32,46),(0xf2906fe6ef73610ef16042,33,46),(0xfe2254d3aac04770b80e4,33,51),(0x1846298ea8f90ec237004e0,33,53),(0x295207036fb25ab592db3cc,33,60),(0x1584cb2b0c7db620a8c3a2,35,39),(0x82b896cc816ebb9bd51f6b,38,46),(0x5210f4c2667150a7918d06,38,53),(0x8c24a01c8b604b1b55a0e,39,48),(0x4b3e2044c27a0ce1b451e,39,49),(0x37f10185ba7e2fbc6bd571,39,54),(0x1b174acaf8ecb5294a03b0,39,56),(0x51af2729f7605557da21bc,39,57),(0x319f500a072e5525657fd1,39,59),(0x5315e15f910dd7577b12a,40,48),(0x243cad90e5db4d2f3e828a,40,57),(0x8b725aa5ab7b3ae5e6f984,40,60),(0x23673cbf4faf5ff5e8120c,41,52),(0x5f33119fc4087d41f7da04,41,53),(0xa1539a7ace449bd69ff35,42,48),(0xdbf739361e08be68c4a5fa,54,60)]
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
theorem conclusion : AffineWireTree.Solves t7585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7585

namespace W113Vega13.C00.N7586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1917c308ed811756869f38,0x110101021110,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x5dfbfc63e4e19091634474,0x110101010002,[.raw 2 0x35dddff 10 0x13702013c020c020306]⟩,⟨2,0xce483c9d53ead035fca64,0x110101011002,[.raw 2 0x35ddd7f 10 0x137020304013c020c04]⟩,⟨2,0x145e1a18292aa03c8e1de8,0x110101011200,[.raw 2 0x35ddd7f 8 0x13a02013c020c04]⟩,⟨2,0x3a8328a5e55c13fbd2014,0x110102011100,[.raw 2 0x35dfd5f 8 0x13a020134020104]⟩,⟨2,0xfcb60099024d53c34b3bc,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x37957bd24b239d2e3c1248,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24cca45cba16c95495b9c,0x110100210100,[.raw 2 0x35dfddf 16 0x13b0139012e02010801340203020106]⟩,⟨2,0x83f7dafd7d64e33f5f9d4,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x92471ec9f586309cb7538,0x1110101020110,[.raw 2 0x15ddfd7 10 0x13b0201040139020304]⟩,⟨2,0xb0473c366728488331824,0x1010211001,[.raw 2 0x3f77d7d 14 0x139020304013b0134012e040108]⟩,⟨2,0xbf4f7cb24d95abf35f260,0x1001010101112,[.raw 2 0x1f77757 10 0x13c020c020306013702]⟩,⟨2,0x1444c07665dc078b934a4,0x1010121001,[.raw 2 0x3f7777d 10 0x139020304013b020104]⟩,⟨2,0x1c0f4dd41f969d29cc8458,0x1010211011,[.raw 2 0x3f77d75 16 0x1390203020106013b0134012e020108]⟩,⟨2,0xf943909d1ea7c9ef3f774,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xe0f9274b30f53f16c8640,0x110121000110,[.raw 2 0x35ddfd7 10 0x131020604012d020304]⟩,⟨2,0x147838c728abab836c782c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x22563caf1cce7c0c8d6170,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7586.length) := [(0xe529e7f1beb81f19dec478,3,13),(0x2e52181617e5ae48771d0,3,22),(0x6c3f13d42c2818515900c8,3,26),(0xf7adf9f4f04fddf0be570,3,40),(0x809e2df369626e9433ec8,3,41),(0x168be932085b81ce1cd542,10,39),(0xc0c3909584c2edd6798e0,12,13),(0xce5936be91d59fa96a94d8,12,14),(0x3f8138eb735654766e4c8,12,26),(0x9f77cd95afb7b2978404a0,13,53),(0x86e4aaec48986e40623d0,14,48),(0x57593e775cc1f81203bda0,14,51),(0x47f264187b7678529ae598,17,35),(0x1978e700339e10f51974a8,17,43),(0x6e5bc43a30eb9298ec42c,17,54),(0x791c9f1cdc36b49bed008,18,24),(0x18d3a3fec71157b509500,20,31),(0x1aaa4789e3b3ca62fe7630,20,32),(0x55f2f6ff8b0ec1b3a5de0,20,39),(0x1046246f4f0f6f2611dbbc,20,46),(0xa1135228aaa8f34dacc7cc,20,52),(0x4a1b2e46aceb74197fecd4,20,58),(0x4008a707bd49c7852bfce,21,39),(0x69f8968cdc4bcb252ac7d8,21,53),(0xb76a43090e191bb2033384,22,48),(0x1bc08d352b091aaba32044,23,51),(0x3973b4e25d5dffda38e38c,23,55),(0x54089b30079f4d04b1e638,23,58),(0xbbc74010d9aef8d835128,24,29),(0x20ed6c1415e42b4ae4750,24,40),(0x15454359396dd0afec8060,24,46),(0x4ff43819cf0ab624ee5e90,24,47),(0x6e54f6de017d0188bb5328,24,51),(0x306a1460ebcfcc55a85420,25,25),(0x87939c5d36c0411cd44f7c,25,53),(0x1038c4a67f97a993597830,26,26),(0x427855567668c0d649fb38,26,35),(0xa81c572a0ac084a1ecc70,26,43),(0x10f61b40aaa44be22268b8,26,51),(0x4cacee9c701ffb4a657688,26,53),(0x4ac299e6a237e1ce69e6d8,29,36),(0xe6fbe5b34788f736eb16,29,39),(0x35962913f48c40048dacd4,29,49),(0x4303a3dda1624a62303a2c,29,52),(0x9e948c6f9c14737fb2d61c,29,53),(0x1a13ebb7ea25dbe33b0de4,31,49),(0x70249b04258b02b94945e4,31,51),(0x1195875e67f252d1f72e10,31,59),(0x3401ace5b704aa87eed02,32,39),(0x37b2eae3a8cd50092adfcc,32,46),(0x4892229ab51c8291108844,32,53),(0x89e1476b54bc59c6148454,33,58),(0xe5d16cd4ab1a41d72eb58,36,38),(0xd1d2fdc0bd3b6a3216a78,36,41),(0xc3a92dd2910d100839192,38,53),(0x816bc8a12911b6e570444,39,48),(0x1d5183dec14903feb1bd3,39,49),(0x84e40cc5e2c06a53cbb64,39,55),(0x3a9a4e678acc96cb76a31,39,57),(0x780ac6ce3688ee50875d0,39,58),(0xa4ae5b4a623bcd6bb9a58,39,59),(0x7f5a29743b01f41319c6,40,51),(0x115ecf6f88235a45bae24,41,49),(0xa1cd4b9295b1f6ef69e62,41,58),(0x1064fd1900750706caa4c8,42,58),(0xc93f36dfa5b251782b4ff8,43,43),(0x1531ac4639a58b2cd3235c,47,58),(0xea3a8550a16d4c29ec2960,49,53),(0x2ce699e431c877155adf58,51,51),(0x12e4ae2191e292da0291bd6,52,57),(0x51b4a552f695f3498d4d58,53,56),(0x3cdc596c6a4a1206788d9e,54,54),(0x1a3a27b2da9ab7d3442367c,55,55),(0x1472e48590953f03d91e4a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7586

namespace W113Vega13.C00.N7587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2a832829b6116ab25c5f1a,0x110101021110,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0xe5c912e881855525759dc,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x1a14120bb4ab20c21ed942,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x481320cf281d5cb63f7d4,0x110102011100,[.raw 2 0x35dfd5f 8 0x13a020134020104]⟩,⟨2,0x8a32529499a83fba5a0ba6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1119eb437eb2759e9d7a224,0x110101010002,[.raw 2 0x35dddff 10 0x13702013b020c020206]⟩,⟨2,0x29689add3a7ded7298967c,0x1110101010002,[.raw 2 0x15dddff 8 0x12f02013b020204]⟩,⟨2,0x453d233b067efd3fb1614,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x8e2f0f4dffa08d6c3057c8,0x110101210100,[.raw 2 0x35ddddf 23 0x53605340531052e0420021d021902180a11013b020c04]⟩,⟨2,0x40214771ac26698e659250,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x6295b064492b416f179940,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x13fbcc9ce2ea2d15264bc4,0x1010101112,[.raw 2 0x3f77757 8 0x13b020204012f02]⟩,⟨2,0x24319308a6ee62299dac12,0x1001010101012,[.raw 2 0x1f77777 10 0x13b020c040137020204]⟩,⟨2,0x3333115d7b941c96a7ab1a,0x1011210011,[.raw 2 0x3f75df5 19 0x53b053905380220021b06190f0d012e020c04]⟩,⟨2,0x6125f284423fd018f7b5e4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7587.length) := [(0x449a30c847ad4970a28614,3,13),(0x2d3bf22ef6d08a3db7ce9c,3,14),(0x1baa1dd22ac9fa95f6402dc,3,26),(0xe389997652fb5ed2b86224,12,14),(0x77c6bb754875d39047c5c,13,13),(0xb1743b709500b114ff283c,13,24),(0x1d9faf6b7a08d8d9c3ad888,13,53),(0x6e9357965a11a610f1075e,14,48),(0x1446caae4a756af273118d2,14,51),(0x248c47fa7039ecaae7002a,14,54),(0xa6cae41b48c57f1555d5c,16,24),(0x42075bbfff05e27b13f214,17,54),(0x18b6c568ba5049cdb2ea26,20,39),(0x8790e61b5ed24f787a897a,20,46),(0x25228b5c21f9ebc66b19ad8,20,52),(0x1ba9b64caf88c6cbc4710,20,53),(0xd853b3ce54d5c45554cda4,21,46),(0x68ad8bb8cb93e138de9bb6,21,52),(0x110fc73515b2dac6812d0c0,21,53),(0x11e675d9ce7821a4344e38,21,59),(0x17ba7d936df3c3c7ddaa566,22,48),(0x1672d3082a8aadeb199e0e,22,59),(0x58764b9cf903006e32d08a,23,51),(0x12d6374b09866966759a70,24,29),(0x3089c26ab20310c5568ac,24,40),(0x56d107f34ce4fc91031cda,24,43),(0x73e3bc71b1b2b491b4886a,24,47),(0x270f37722998f716704aae,24,51),(0xdf4d8d2fc4e9a88d780360,25,25),(0xf40639b8d572f0a0d78f36,25,53),(0x6d2cd5ddd94011d68de88a,25,59),(0x743bee5698fc70a7e37ec8,26,43),(0xbc2f824a6d2b15c183ff86,26,53),(0x313937e1efe560846c3246,26,54),(0x122d4833d937f9894bc63d2,26,59),(0x1e9bb9c52aa23e7bd32180c,29,36),(0xa377ba8846255262af556,29,39),(0xea8d8179ccab4cd7777be8,29,49),(0xc72590d17c99db4f9297ae,29,52),(0x17d17b3581e2eeadf30f62a,29,53),(0xd55013c2f05647b6fb61ac,29,58),(0xbe3a8edb96833d72f96776,29,59),(0x629e5d8e8f9433e2458810,31,49),(0xa1cebabbd1061e1637d776,31,51),(0x586c8f09f9ee4deca6ee80,31,58),(0x43c7d36f75ff339eead1a,32,39),(0x65dfdfe26e9112ab1aa55c,32,52),(0xef346c05aefe8c93645bc8,32,53),(0x26a1f007558c24b8d0a1262,33,58),(0xb25e77c8970765e3a02ec,36,38),(0x5890e08f1af17c049145d4,36,41),(0xb8bc4c658f3528794ef47,38,47),(0x159150a4529388356513d9,38,53),(0x9ffea080073ec4ba2e1b,38,55),(0x281a04323adaf864a92744,38,59),(0xb266bb511e966ed51eeb4,39,46),(0x16956f68484e8a751d9be6,39,49),(0x2ff82d0dc82f65f24e2511,39,54),(0x2559f1bf6e8c0f7821f7ca,39,57),(0x5f0cd8920dfbc5a01aceee,39,58),(0xa734efb4cad40b399c9f,40,49),(0x6ab0e7adf35ba779729d1,40,52),(0xb4857d4efb1e7ade3370b,40,55),(0x387962f784e6a81fcc9847,40,58),(0x9d96e9a15bf8c28e9b793,41,49),(0xfbd79c8f41bd0ad3b5fbd,41,53),(0x436fbcd2ea3d5ef9649e2b,41,58),(0x68cf6a44fa8a2599d0c43,42,46),(0x47bf837723f2e2be1698d8,42,58),(0x3624ebb8d048fb899499ec6,43,43),(0x12226400272f0649a498bf1,46,46),(0xbae328de0eab1c7ee7be,49,53),(0x7038c2665fadcb26d4dc91,52,57),(0x3eb2adbcdb25e23b6308a1,53,56),(0xca3bdfc60d669232dfa563,54,54),(0x15eccf39d22e3cf6c180452,55,55),(0xc3fb55953fa693e44d703e,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7587

namespace W113Vega13.C00.N7588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,43390,0x110101011120,[.raw 2 0x35ddd5f 6 0x13802013a02]⟩,⟨2,52095,0x110101021110,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,30154,0x110101011102,[.raw 2 0x35ddd5f 10 0x1370203020206013a02]⟩,⟨2,0x2d631,0x110101010002,[.raw 2 0x35dddff 10 0x13702013a0203020206]⟩,⟨2,49559,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013a020a04]⟩,⟨2,81370,0x110101010102,[.raw 2 0x35ddddf 10 0x137020204013a020304]⟩,⟨2,53861,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ecb5,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0203020206013702]⟩,⟨2,0x233ba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x34aa2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,7074,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,4944,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,5487,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7588.length) := [(11250,0,0),(22534,0,1),(22549,0,2),(22340,0,3),(22249,0,4),(22273,0,5),(22194,0,6),(22522,0,7),(21914,0,8),(22269,0,9),(22398,0,10),(22399,0,11),(22373,0,12),(11167,1,1),(22685,1,2),(22374,1,3),(22359,1,4),(22275,1,5),(21730,1,6),(22528,1,7),(22062,1,8),(21927,1,9),(22542,1,10),(22417,1,11),(22329,1,12),(11424,2,2),(22366,2,3),(22017,2,4),(22359,2,5),(22141,2,6),(22546,2,7),(21720,2,8),(22279,2,9),(22441,2,10),(22380,2,11),(22453,2,12),(0x2a34f,2,49),(0x2bcb6d,3,3),(22307,3,4),(22355,3,5),(22330,3,6),(22352,3,7),(22358,3,8),(22364,3,9),(22343,3,10),(22348,3,11),(22367,3,12),(0x3c328,3,13),(0x1ed53,3,15),(0x14ced8,3,22),(0x94b4e,3,26),(0x71770,3,28),(29390,3,32),(0x1f3d2,3,38),(0xc27b0,3,46),(0x26f59,3,47),(0x508038,3,54),(0x1746e0,3,57),(11280,4,4),(22384,4,5),(22445,4,6),(22231,4,7),(22553,4,8),(22388,4,9),(22091,4,10),(22424,4,11),(22312,4,12),(11303,5,5),(22485,5,6),(21999,5,7),(22419,5,8),(22346,5,9),(22147,5,10),(22350,5,11),(22306,5,12),(11039,6,6),(22004,6,7),(23076,6,8),(21985,6,9),(22524,6,10),(22353,6,11),(22153,6,12),(0x1064fa,6,51),(11449,7,7),(21988,7,8),(22253,7,9),(22638,7,10),(22307,7,11),(22455,7,12),(11573,8,8),(22761,8,9),(22156,8,10),(22293,8,11),(22241,8,12),(11006,9,9),(22567,9,10),(22344,9,11),(22226,9,12),(0x3790d,9,52),(11287,10,10),(22223,10,11),(22405,10,12),(0x185fbf,10,49),(0x1aadbb,10,52),(0x32035,10,53),(11181,11,11),(22332,11,12),(11194,12,12),(61356,12,24),(0x6c8e9,12,48),(0x3c26f,12,52),(0x322035,12,54),(0x4baa0,12,57),(27087,13,24),(63838,13,25),(0x30ef5,13,52),(0x5bbf4,13,53),(0x5b9da,14,49),(56060,17,25),(1169,20,48),(0x2a35c,20,52),(0x89da0,22,49),(0x4eb9d,22,52),(0xb9455,24,35),(0x8aaf4,24,36),(23861,24,39),(0x27f6c,24,43),(0x6d86e,24,47),(65449,24,49),(71575,24,52),(0x65064,24,53),(0x2e1f5,24,58),(592,25,25),(37427,25,54),(65530,25,55),(0x53819,29,49),(0xc3b97,29,52),(70975,29,55),(0xcce10,29,56),(75175,32,32),(0x1ab68a,32,36),(9276,33,39),(0x3372b,33,49),(58439,33,51),(22273,36,38),(0x9db6d,36,54),(0x525ed,36,57),(9359,38,53),(65135,43,55),(92245,43,57),(0x425e6,46,48),(0xdd54a,46,56),(0x1e0be,48,51),(0x47b01,49,54),(0x5f10a,49,56),(0x6056c,51,52),(93586,51,55),(0x141fb5,53,55),(0xb1a2f,53,56),(12216,53,57),(0xb2ec8,54,58),(0x7db6c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(314,![8,14,1,0,24,8,-10,-15,-10,-11,-40,12,2]),(1699,![5,10,-34,0,32,-40,-15,40,13,4,0,1,5]),(23,![17,21,27,0,-14,-9,-21,25,-40,-7,10,1,8]),(728,![7,7,15,0,28,39,-12,-40,-30,-12,-38,11,-10]),(0x22d11,![0,0,4,0,-4,0,0,0,-1,0,0,1,0]),(736,![4,-26,4,0,2,3,-40,-5,20,-34,17,3,-7])]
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
theorem conclusion : AffineWireTree.Solves t7588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7588

namespace W113Vega13.C00.N7590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xcf4d08,0x110101011102,[.raw 2 0x35ddd5f 21 0x5380537042102200218020e0a030a0f0138020104]⟩,⟨2,0x3acb03f,0x110101010002,[.raw 2 0x35dddff 12 0x13702013802030202020108]⟩,⟨2,0xb43fa86,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x79fb070,0x110101011002,[.raw 2 0x35ddd7f 12 0x13702030401380202020106]⟩,⟨2,0x759cdd9,0x1001010101112,[.raw 2 0x1f77757 12 0x13802030202020108013702]⟩,⟨2,0x94f59e6,0x110101010102,[.raw 2 0x35ddddf 12 0x13702020401380203020106]⟩,⟨2,0x378b2a,0x110101010112,[.raw 2 0x35dddd7 34 0x5393c36463246313c30052b022a4a211620181d16191418021501fa1b0138020304]⟩,⟨2,0x178c120,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x3aef70d,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x434acd7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10b87ce,0x110101210110,[.raw 2 0x35dddd7 27 0x5360a31052b0820021d04190215021402130a0114150138020304]⟩,⟨2,0x6c36bb2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x22f1655,0x1011010200011,[.raw 2 0x1d77ff5 12 0x138020a020106012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7590.length) := [(0x8217f,0,0),(0x1043eb,0,1),(0x1043a2,0,2),(0x104386,0,3),(0x1042f0,0,4),(0x10420d,0,5),(0x104386,0,6),(0x10430e,0,7),(0x10441a,0,8),(0x104334,0,9),(0x1043d4,0,10),(0x1043e5,0,11),(0x10427b,0,12),(0x8207c,1,1),(0x10434d,1,2),(0x104326,1,3),(0x1044c1,1,4),(0x1048ba,1,5),(0x1040f5,1,6),(0x1041cf,1,7),(0x104029,1,8),(0x104253,1,9),(0x103f71,1,10),(0x10410e,1,11),(0x10456e,1,12),(0x72477ba6,1,57),(0x8229e,2,2),(0x104313,2,3),(0x104412,2,4),(0x10489e,2,5),(0x1040b2,2,6),(0x103fde,2,7),(0x103fd9,2,8),(0x1041e0,2,9),(0x103e9f,2,10),(0x1042ac,2,11),(0x104415,2,12),(0x361bd6aa,2,49),(0x82177,3,3),(0x10435c,3,4),(0x104341,3,5),(0x104336,3,6),(0x104341,3,7),(0x104306,3,8),(0x104334,3,9),(0x10431c,3,10),(0x104317,3,11),(0x1bc44330e,3,12),(0x3a367f84,3,13),(0x2a65013,3,16),(0x2b7de8,3,19),(0x40de71b0,3,22),(0x106c0e2e,3,26),(0x685381a,3,40),(0x1f1a61e,3,41),(0x364c6440,3,51),(0x58ab54ca,3,54),(0x8215e,4,4),(0x1041ab,4,5),(0x10435b,4,6),(0x1042b3,4,7),(0x104407,4,8),(0x10432d,4,9),(0x1043ea,4,10),(0x10444b,4,11),(0x104206,4,12),(0x672a473,4,56),(0x821e8,5,5),(0x10420c,5,6),(0x103dc1,5,7),(0x1042c4,5,8),(0x1041d0,5,9),(0x104081,5,10),(0x104784,5,11),(0x103fea,5,12),(0x8221a,6,6),(0x104617,6,7),(0x1043ba,6,8),(0x10442d,6,9),(0x104508,6,10),(0x10416d,6,11),(0x104474,6,12),(0x1a0a7f05,6,24),(0x40ee760b,6,29),(0x823ed,7,7),(0x10467d,7,8),(0x1044ce,7,9),(0x104858,7,10),(0x10429b,7,11),(0x104321,7,12),(0x8219d,8,8),(0x10441d,8,9),(0x1044a0,8,10),(0x104080,8,11),(0x10451e,8,12),(0x821d7,9,9),(0x1044c5,9,10),(0x1042bd,9,11),(0x10437b,9,12),(0x82366,10,10),(0x104063,10,11),(0x3dcd4069,10,12),(0x355584cb,10,36),(0x6933eb4e,10,49),(0x7859d806,10,53),(0x36380789,10,56),(0x82087,11,11),(0x104550,11,12),(0x820a2,12,12),(0x20f16416,12,29),(0x13183046,12,33),(0xd14a0f68,12,54),(0x28373962,12,57),(0x6b161cc,13,25),(0x128007f3,13,53),(0xe3c067e,13,55),(0x19ea74,13,56),(0x1b35a40b,14,49),(0x588c253,20,49),(0xe5e7747,20,56),(0x1c6aab7,20,57),(0x15dd5f,22,39),(0x140212dc,22,49),(0xd4d58a3,22,57),(0x3a0a33c,24,25),(0x1d125fd5,24,35),(0x2f924d9,24,36),(0x195b3e0,24,39),(0x26772409,24,43),(0x21925b68,24,47),(0x78550d8,24,49),(0x1cccbffa,24,52),(0x47d0c55,24,53),(0xe78cc12,24,55),(0xc5a909,25,25),(0x3bc97a9,25,29),(0x1b02607,25,55),(0x12b8fb5b,29,36),(0xc2086d6,29,47),(0x1879eb6,29,53),(0xa8f441f,32,32),(0x250c13,32,33),(0x3dba9af1,32,36),(0x49ec379,32,43),(0x23e92d5,32,46),(0x2826c5a,32,53),(0x4e506c,33,39),(0x143316e,33,43),(0x288c9e4,33,49),(0xc3a1900,36,54),(0xe306ac,39,57),(0x2cd84a9,46,49),(0x404a492b,47,49),(0xd8b51b1,48,54),(0x44bf8db,49,54),(0x1038c3b5,51,52),(0x1a44bd8d,51,56),(0x38fb7498,52,54),(0x487cc3a1,53,55),(0x38145847,53,57),(0x3d196fce,54,56),(0xc0def41,54,57),(0x40d989b,55,55),(0x2ec2a706,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf7eb5,![2,-20,-32,0,0,-35,20,40,21,13,37,-13,6]),(0x993f628,![0,2,-3,0,4,-2,-2,1,2,0,-3,1,0]),(0x2025c8,![10,-40,-22,0,17,40,-12,13,-22,-1,-16,-35,31])]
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
theorem conclusion : AffineWireTree.Solves t7590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7590

namespace W113Vega13.C00.N7591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x68823d5715af755a,0x100101211100,[.raw 2 0x37ddd5f 34 0x12b0206045a3901b4383c361e331e31012978230c1d3c190a163c1402ac0a02c519]⟩,⟨2,0x149eb42de64e212068,0x200100111100,[.raw 2 0x3fdf55f 20 0x12b024b391934022803271419320e280d01e10f]⟩,⟨2,0x417973dfb3a054292,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110138020104]⟩,⟨2,0x498a720af3af0762c,0x110101011112,[.raw 2 0x35ddd57 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x151595825a1283cbc,0x110101010102,[.raw 2 0x35ddddf 12 0x13702020401380203020106]⟩,⟨2,0x59b442dfb960a7220,0x110101011102,[.raw 2 0x35ddd5f 21 0x5380537042102200218020e0a030a0f0138020104]⟩,⟨2,0x149d53431755e4ef44,0x1001210110100,[.raw 2 0x1f775df 29 0x2838233605322d31012a0e200e1d0e193818021502116e170139020604]⟩,⟨2,0x75dfca0364ed382f0,0x110101001112,[.raw 2 0x35ddf57 10 0x1390206020206012d02]⟩,⟨2,0x69cd5caee30b45ef8,0x110101010002,[.raw 2 0x35dddff 12 0x13702013802030202020108]⟩,⟨2,0xdb0f24338a25a101c,0x110101011002,[.raw 2 0x35ddd7f 12 0x13702030401380202020106]⟩,⟨2,0xcbec892a422737e1c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x9fba77b482abf0e1a,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0x636b278635c547a8c,0x1211011000011,[.raw 2 0x1d75ff5 20 0x4b391934022803271419320e280d01e10f012b02]⟩,⟨2,0x4a7624dc27401ce66,0x1011010200011,[.raw 2 0x1d77ff5 34 0x5a3901b4383c361e331e31012978230c1d3c190a163c1402ac0a02c519012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7591.length) := [(0x5939515eab0c655140,3,13),(0x28fc46fb2b6abbbc08,3,14),(0x34a15a7fc87608a928,3,22),(0x6c6f173601a7f63494,3,29),(0xac1bac5d041475e4c,3,38),(0x8fac3e4511ebb54200,3,48),(0x1b9915593ab06c530,3,51),(0x6ec384cee901558faa,3,54),(0xccf7b642adf28c7d10,6,29),(0x768935c5355e70402,10,39),(0x7f55a455328388f0e8,10,49),(0xacbfa587e3e0b01108,10,52),(0xa3d94fd31b4966c24a,10,56),(0x6cdcce91873caf1f28,12,13),(0x29ad76996e9c0b2d08,12,26),(0x59bd7564c656689d00,12,33),(0xae9670c2813bef6700,12,48),(0x3fb2c7618cef7e605c,12,54),(0x69ac0c2a0f382be10,13,13),(0x139824b72b7e7153dc,13,24),(0x16a95e92c0f2143db8,13,29),(0x577f14691f7811bc0,13,47),(0x1425a13c49d063a7dc,13,53),(0x3df11e4dbc07b8e56c,13,56),(0x1d7e341b2c84e7cf5c,13,57),(0x30a8de08f28552098,14,14),(0x217ab3a30532b5f98,14,48),(0x3e94d0ce2c9afbfb60,14,49),(0x5ba7378b79ab948dc,15,24),(0x1a2baf5373f5b7d714,17,24),(0xd40d388612c7805aa,17,54),(0x13ef7d484ddd65498,19,24),(0x9857503f47bcae820,21,35),(0x46984ce71d5f8464,21,39),(0x16070d7c492ac0fcf0,22,48),(0xc0621e5f74d6faf0,22,49),(0x2d5df0702ac2b35dc,22,56),(0x1b3cf9113752edcbf0,24,25),(0x3cf8d07ccfd142a20,24,38),(0x2b2f5c3a607ec57e6,24,39),(0xed802f93e61943dd8,24,47),(0x431eb9745c913a6902,24,56),(0x8294958b72cc629d06,24,57),(0x86d4560d9ae85a9a0,25,25),(0x8346780dbda65ce50,25,29),(0x218305d8d5f7fe6410,25,35),(0x11a8874556efeb5cb8,25,54),(0xbb91e48b34291f390,25,56),(0x2bec1dd7e2ce9cae0,26,56),(0x2f103fb28bf6fb733c,29,36),(0x7b2e41148d8522f76,29,49),(0x1606f3417ebedca94,29,53),(0xc8722d76a3c903542,29,55),(0xfdc30e85d62378cfe,29,57),(0x1711e582323162faf4,32,32),(0x5aea87d07fd35a15b8,32,36),(0x6127ca6907cdfa0,32,39),(0x7f64b936e1ba46792,32,43),(0xbaebece9c6cb20322,32,46),(0x46c91bddcefb5af68,32,52),(0x28e0f869d0814199ee,32,53),(0x5d3b9faa9f4f832d0,32,56),(0x2b2ac40bfb88266f20,32,57),(0x4d43ec621643e05cc,33,56),(0x32e8e99d301843b83c,33,57),(0x1bd21543624d11c92,39,48),(0x220984c24e77729ab,39,54),(0x26f3dce5597d09a74b,43,54),(0x288a4971205b26650e,46,48),(0x378ade289d1306d8c0,48,56),(0x41417c5eee153e2031,52,54),(0xc3e3f595345b3a9fe,53,54),(0x9c1a3249f6266a6a9,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cd9d9d359c443a0,![2,2,-40,6,34,19,-15,-29,-20,19,-24,18,-9]),(0x5241e81630fed900,![7,7,-2,-40,-7,1,12,17,-18,28,-22,-9,21])]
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
theorem conclusion : AffineWireTree.Solves t7591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7591

namespace W113Vega13.C00.N7593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3a56a1bd5eb261db14fa,0x1001010100112,[.raw 2 0x1f777d7 10 0x1370132013006013802]⟩,⟨2,0x2149de4864784a39f270,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013802]⟩,⟨2,0x8e92090b1266aac4c2d0,0x1001210100110,[.raw 2 0x1f777d7 10 0x1370132013106013802]⟩,⟨2,0x2fa6382833853aebb3d8,0x1001010201110,[.raw 2 0x1f77f57 29 0x137023738053432323730052f412e052d02290a241820041d1a197819]⟩,⟨2,0xd587a98ce07c87e6dcca,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020137012f012c06]⟩,⟨2,0x480358fcee52d5ce2946,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x88a8a434f846b80cbf6e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x137012f012b06012c02]⟩,⟨2,0x2189abf66f368e9b4632,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013702]⟩,⟨2,0xc077d35a74fc9d2ec29e,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380201370132013006]⟩,⟨2,0xabd0da489375aef485a,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x4d56490b42b71fc04688,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x5535b08efeba391fe7a8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x137012f012c06012b02]⟩,⟨2,0x22636b5bcab1a9c3eba6,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013702]⟩,⟨2,0x2ffef4ece4efaada882,0x110121001110,[.raw 2 0x35ddf57 12 0x13801370131020608012d02]⟩,⟨2,0xb53969924da3c59d830,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201380137013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7593.length) := [(0x82aeb5a7cf6fe848934,3,38),(0xac5145261e75a2617174,6,22),(0x397b50ba7849fc51bdc98,6,29),(0x89bea114da4fd0418964,6,48),(0x9cf754bc83bffa6b0c04,10,48),(0x643c970e0a7224e7f5cc,10,52),(0x4b4d86fc907ed9c2d0620,12,24),(0x301a61f4dd3066b69e9a0,12,33),(0x6a79d1ea0d81618873032,12,54),(0x2d36345f62e1d8ef9642,13,52),(0x1e050fe1cb789373426f8,13,53),(0x8ceead005ec5cf32a1a0,13,55),(0x25e6341fa7260b6811562,14,49),(0x9a8fff2a48b743375f36,14,55),(0x9110453502c07ef6e368,16,24),(0x694f7970ea3f00997434,20,48),(0x1ade014c7f2f03243c854,20,55),(0x3380beba38bd09c49042,21,48),(0x1eb719bd473299946bb44,21,52),(0x186279d8e8d03e0f5368,22,25),(0x7a9da6d80a481e59f0da,22,49),(0x94795123986dcba1d5f2,22,56),(0x23246396471488df255e8,24,25),(0x4e7aca45dcd5b25d47018,24,35),(0x51d12c7da0f827664a828,24,36),(0x18fa8a5ae4e51a06e558,24,39),(0x1280d5beb7b5dceab84c,24,40),(0xd7112b85f8ff9dd6f724,24,43),(0x271e847ac8e21880a1972,24,46),(0xa78f6930767a2d56cb44,24,51),(0x12f56b739b5ec78570b38,24,52),(0x1507b63476e7221847bfe,24,53),(0x15d68364df4366878e604,24,55),(0x44100cc95d45e7defad8,25,29),(0x252c2badd36d7e9cc9a,25,46),(0x1c95989bcc18db5fc994,25,47),(0x5230907bc3c13f41dcc,25,52),(0x9d15123efd8ea31d943e,25,54),(0xc860c73101a70007e0ac,26,56),(0x25cf6bd7307c205a63d94,29,36),(0x1ecf9c74596c4ef6a8d4,29,49),(0x29753f935a6af256f9e,29,53),(0x3632cffb5b8d629233ce,31,48),(0x1f388152f6bec8a5e73c,31,56),(0x4f5ca3cd56c68899bc398,32,36),(0x3d05dd126b1689aed426,32,43),(0x25f5c979e048a5a63f5c4,32,46),(0x62fe2b2bd5dc916e174c,32,47),(0xea8172efe689546d1a26,32,52),(0xc4c7ecc83b312e9eb704,32,53),(0x8f071d651a975ff4fff4,33,36),(0x698cec4036dc9e650822,33,43),(0x4566d31d3f260d1634ec,33,47),(0x1ab2b404d03330352a1b8,33,49),(0x419e2ff2f9ca7b0622ae,33,52),(0x4aee4723402f9ed3c828c,35,54),(0x391fac62e3145acb2965a,36,48),(0x524720c85ae9905684ece,36,54),(0x33b366e64d603fe6c32d,38,56),(0x1dfd3e8481360321f433,39,54),(0xb2ae12c2096e776e906,40,56),(0xec3847ea5990165eab0d,43,54),(0x153fec3b056987f58d05a,48,52),(0x73890f13976536ec32cf,48,56),(0x1dce69b84e219e639cd59,49,52),(0x264f05be3360be1fc8528,49,55),(0x2a0e274934b6c94fbaca,51,55),(0x4b42723a99dae2d7d66af,52,54),(0xbf6fe84b734773affa8c,54,54),(0x58279cfe0d42d4e44eab0,54,55),(0x44b2eab36f0ede2a407e2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6cad2f632ac6b2f35034,![1,-3,2,0,-3,4,1,-2,-1,-3,1,-1,0]),(0x5e425b4a24649525d0,![17,-8,12,0,13,17,-13,-40,-23,3,-35,23,-3]),(0x113188e312930eaca14,![31,11,-8,0,17,-30,-27,8,-21,0,16,6,40]),(0x45678b468c2205f0c4b3,![3,0,1,0,3,3,-2,-2,-4,-3,-4,1,-1]),(0x96ab8501461ba7b8809,![3,4,3,0,-3,-3,4,0,-4,-1,0,3,1])]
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
theorem conclusion : AffineWireTree.Solves t7593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7593

namespace W113Vega13.C00.N7595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41c2e,0x1001010100120,[.raw 2 0x1f777df 8 0x138020139022404]⟩,⟨2,0x39d04,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39653,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x2ac38,0x110101011021,[.raw 2 0x35ddd7d 8 0x139022404013802]⟩,⟨2,30034,0x211001011011,[.raw 2 0x3d7dd75 12 0x1390201340131012b020c08]⟩,⟨2,41570,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,29178,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,87463,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,9161,0x110100211110,[.raw 2 0x35dfd57 10 0x12e0204020106013402]⟩,⟨2,31806,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,49812,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7595.length) := [(3512,0,0),(7131,0,1),(7033,0,2),(7084,0,3),(7257,0,4),(6756,0,5),(7111,0,6),(6964,0,7),(7047,0,8),(6948,0,9),(6658,0,10),(7148,0,11),(6788,0,12),(3526,1,1),(6854,1,2),(6825,1,3),(7240,1,4),(6765,1,5),(7130,1,6),(7043,1,7),(7042,1,8),(7157,1,9),(6417,1,10),(7131,1,11),(6635,1,12),(3780,2,2),(6913,2,3),(6573,2,4),(7757,2,5),(7044,2,6),(6962,2,7),(6393,2,8),(6197,2,9),(7913,2,10),(6578,2,11),(7608,2,12),(0x3be9cd,2,36),(3314,3,3),(6761,3,4),(7318,3,5),(7061,3,6),(7139,3,7),(6838,3,8),(7172,3,9),(0xbd418,3,10),(6763,3,11),(7013,3,12),(0x9b570,3,14),(0x29060,3,22),(0x2a8799,3,24),(0xa0e11,3,29),(0x88f44,3,33),(0x14cc91,3,47),(0x1e9622,3,57),(3741,4,4),(6127,4,5),(7163,4,6),(7623,4,7),(7147,4,8),(7603,4,9),(5712,4,10),(7331,4,11),(6521,4,12),(4005,5,5),(6685,5,6),(6839,5,7),(6422,5,8),(5921,5,9),(9118,5,10),(6395,5,11),(8235,5,12),(3498,6,6),(7198,6,7),(6928,6,8),(6952,6,9),(6754,6,10),(7078,6,11),(6976,6,12),(11067,6,22),(0x518af,6,29),(0x796cb,6,46),(92909,6,51),(0x929bf,6,52),(0x3c3cd,6,53),(3325,7,7),(7231,7,8),(7035,7,9),(6264,7,10),(7252,7,11),(6462,7,12),(3714,8,8),(7863,8,9),(6126,8,10),(7252,8,11),(6519,8,12),(4016,9,9),(5728,9,10),(7647,9,11),(6109,9,12),(4727,10,10),(5921,10,11),(8176,10,12),(0x13f6bb,10,36),(0x192b0,10,48),(0xf34fa,10,49),(0x27fc93,10,52),(0xb6f56,10,55),(3610,11,11),(6454,11,12),(3780,12,12),(0x7515c,12,54),(0x202ad,13,33),(0x6b52e,13,47),(0x53e5e,13,53),(0x1f8ac,13,57),(0x28114,14,36),(0x29673,14,49),(0x3c302,21,52),(25447,22,32),(0x1ef09,22,49),(0x61152,24,25),(0x16c9e5,24,35),(0x1615bf,24,36),(15219,24,39),(18593,24,40),(61779,24,43),(0x446d5,24,46),(0x7ee48,24,47),(0x4760a,24,51),(42509,24,52),(0x4a306,24,53),(37622,25,29),(0x1da3f,25,47),(40927,25,52),(0x242af,25,57),(50246,32,33),(0x87031,32,36),(0x7ce25,32,46),(0x2d5c6,32,52),(0x20104,32,56),(0x5f111,33,35),(82420,33,36),(0x77dfa,33,47),(0x9ccc5,33,49),(0x22f3d,33,52),(0x31a4a,36,52),(0x77b64,36,54),(0x24fa8,43,47),(0x4161b,45,47),(0x3e522,46,54),(0xf2269,46,56),(37149,47,47),(0x3af1c,47,53),(0x2d746,47,57),(0xca338,48,52),(0x84daa,48,54),(0xd1f60,48,55),(70607,48,56),(0xfe282,52,54),(0x16d0bd,52,56),(0xc189f,54,55),(67046,54,56),(0xe3681,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65295,![2,-2,2,0,1,4,-3,-3,-3,-4,-2,1,0]),(28,![9,8,1,-2,25,-19,11,9,-1,1,-40,10,-15]),(33861,![4,-3,-4,0,0,-1,-4,3,0,0,1,0,-3]),(106,![1,6,-28,0,14,-35,-2,7,25,38,-40,18,-26]),(1125,![1,12,-6,15,-19,-40,-19,38,3,9,35,7,32]),(24959,![3,1,-1,1,2,0,1,0,-4,0,1,0,-2]),(1007,![10,-15,-12,-40,-27,15,2,29,-15,20,-14,-19,5])]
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
theorem conclusion : AffineWireTree.Solves t7595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7595

namespace W113Vega13.C00.N7597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x28fdc2299f9e1720,0x1001010201110,[.raw 2 0x1f77f57 23 0x1370205390a300a2f0a2e0a240420021d061c08191913]⟩,⟨2,0x24d7bce46ecd7b8c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020137012f012c06]⟩,⟨2,0x2d5fc56f37f0e2d8,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x33dd03f14f7b908,0x1200100111100,[.raw 2 0x1fdf55f 10 0x137012f012b06012c02]⟩,⟨2,0x17a4ef0239287404,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1390203040533052c0221022002190218020d0a0f]⟩,⟨2,0x29fc1492a8d6248,0x111021010011,[.raw 2 0x357ddf5 21 0x533052c0221022002190218020d0a0f0139020304]⟩,⟨2,0x2a684ce326a4b10c,0x1000210100100,[.raw 2 0x1ff77df 17 0x13902012801270a21181d0a1a46033c0d]⟩,⟨2,0x4abc4a55f5815dc,0x2001010101110,[.raw 2 0x3f77757 6 0x13702012f02]⟩,⟨2,0x1f68ce8fd2579578,0x1002010111100,[.raw 2 0x1ff755f 8 0x13a020135020a04]⟩,⟨2,0x729d3d56226a0c,0x1010210101100,[.raw 2 0x1df775f 23 0x139020a0203060a35052b0221021d02190218020d0f0f]⟩,⟨2,0x1f2b92951e77ab10,0x1001011200011,[.raw 2 0x1f75ff5 10 0x134020104012e020404]⟩,⟨2,0x9eea621a3419520,0x1211011000011,[.raw 2 0x1d75ff5 10 0x137012f012c06012b02]⟩,⟨2,0x22efd3cb4f6c0ec0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x143dbd80ccb6e48,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013702]⟩,⟨2,0x31084cd07086655c,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12f020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7597.length) := [(0x11a7ddcaeda509ae8,3,15),(0x2f0dbe6ba0292028,3,26),(0x16404351752820b10,3,27),(0x2961d34353f5beec,3,38),(0x14f24f66e7d2f844,3,42),(0x84c22c6b8352d23c,13,46),(0x79d4fd887175db68,13,52),(0x8413f11b2c0581a8,14,48),(0xb9d30e8b5b48968,16,33),(0x37c8b095cdba4438,16,58),(0x24bf78cf225c28,17,25),(0x1e983a966615d7ac,17,57),(0x5cc83b837168d08,18,33),(0xd4adcc8043ce708,18,47),(0x2567078e553b9b48,18,54),(0x3a25f0a23a7841a0,18,58),(0x99621d749f046c8,20,53),(0x341926d78bc40460,20,56),(0x5bf96dabc54b9eb4,21,52),(0xfe61b4d2f8d6e94,21,57),(0x5a39a4a52c1b620,23,57),(0xdb4aaf82d2415070,24,35),(0x7a62475d43f1cb50,24,46),(0x891c3f41df92058,25,33),(0x202c9cb2fa72fc18,25,46),(0x1c35cfba96e3992e,25,52),(0x6ec9d2ac535645e0,25,53),(0x3dd1b0189d5f7c90,25,54),(0x122d55d10b8ecef04,25,58),(0x1b00bbaafd97f1a6,26,47),(0xc979566b26e6e1c,27,57),(0x2165b4a8d0a52ee0,28,32),(0x6ef2ff476d82b728,29,29),(0x5a5ddde9bca8fc78,29,32),(0x3f19e3b3c298d8,29,39),(0xb5c08f9d2d81d82,29,46),(0xc5aa315007c4879c,29,52),(0x594d5869342f9724,29,53),(0x114c181191e7d21e,31,46),(0xe82ac2dcc7631a8,31,47),(0x8143e4e5a1f2f5b8,31,52),(0x259849fa0677065c,31,54),(0x2b51ade814e98398,31,57),(0x4a72714b9556b08,32,32),(0x2431ce3cb3b06f08,32,33),(0xdd9a26e9761e2068,32,46),(0xb1349c0cdbde769a,32,52),(0x22f71f5ef9bf8088,32,53),(0xa1703a97974c1a0,33,33),(0x3d3cc4a0a879cf98,33,36),(0x3b9bbbaa8cfe34c,33,39),(0x23a23ffa5c011a10,33,46),(0x1620e621484de79e,33,52),(0x1dcf0d1bef01f630,33,54),(0x8b07148d2e65597,38,47),(0x28fc320e294ff40,38,51),(0x180b438d522db45,38,52),(0xa218c0b96f47bcc,38,57),(0x95898bee9e7c870,40,46),(0x9db5726cf3c6d9c,40,47),(0x23053798de8cc18,40,48),(0x86211403f415118,42,57),(0x17f7549a38d8b0f4,43,43),(0x5769ce6d705ec154,43,45),(0x3030f4b4db4afde,43,47),(0x7ee6b44d98139d04,43,58),(0x22f559f49a37104e,45,45),(0x19eb4379ba74178e,45,47),(0x283aed95973dc291,46,48),(0x607bed3cfcd96923,46,49),(0x8ebe71abb916827,46,51),(0x3bc3e94143817ad2,47,48),(0x299dd1c0d1a3f874,47,52),(0xbc237ae43971e715,47,58),(0x299441c043954702,51,58),(0x67cf40e1793dc9f8,54,54),(0x9a5dd9b2af02c5d6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7597

namespace W113Vega13.C00.N7598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xd2015831752e50ae,0x1001010101120,[.raw 2 0x1f7775f 8 0x13702013a020404]⟩,⟨2,0x25fd218df3e9968c,0x1001010110102,[.raw 2 0x1f775df 10 0x12d020204013a020304]⟩,⟨2,0x27dcb0e165f8eb6,0x1001210110100,[.raw 2 0x1f775df 41 0x58a3902c538048d36048d3002c52d1d2a08290d2601d22003d61d01d21909ec1815be19013a020304]⟩,⟨2,0x5102294cd284c7ea,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0204020306013802]⟩,⟨2,0xecfaffa5f12c9906,0x1000210100100,[.raw 2 0x1ff77df 17 0x13902012801270a21181d0a1a46033c0d]⟩,⟨2,0x12272daff71efd4c2,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b027d3a7d3719341933192f04280127320e3c0d320302ac15]⟩,⟨2,0x61f5e293688f33e8,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d020a3a0539053705350a340a2e0e210214040e1e032315]⟩,⟨2,0x8ff0daf30d7c018a,0x110101010021,[.raw 2 0x35dddfd 8 0x13a020404013702]⟩,⟨2,0x3a6ec3d6a3890b84,0x110101210100,[.raw 2 0x35ddddf 45 0x58a3902c538048d36048d3002c52d1d2a08290d260a9e2003d61d01d21901a01815be19013a0137012d020308]⟩,⟨2,0x7d50741cb52ecf7a,0x110201010011,[.raw 2 0x35fddf5 23 0x13a020404053905350534052e06180214020e14031411]⟩,⟨2,0x2b5cf68edb962f06,0x110101001112,[.raw 2 0x35ddf57 25 0xa3a0539053705350a340a2e0e210214040e1e032315012d02]⟩,⟨2,0x82b1a797838df7ba,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390204020306012c02]⟩,⟨2,0x22a7580ed60bc492,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040139020404]⟩,⟨2,0x50cdc94922d1a22e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x83ed20d12c347b52,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1390203040533052c0221022002190218020d0a0f]⟩,⟨2,0x5d0cb8026d4c43e8,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13a0137012d06012a012901280127012614214620141a01af11]⟩,⟨2,0xdd44c604fec076c8,0x1001010201011,[.raw 2 0x1f77f75 45 0x13a0137012d020308058a3902c538048d36048d3002c52d1d2a08290d260a9e2003d61d01d21901a01815be19]⟩,⟨2,0xa7d76c6eb81af1b8,0x1211011000011,[.raw 2 0x1d75ff5 26 0x7d3a7d3719341933192f04280127320e3c0d320302ac15012b02]⟩,⟨2,0xa8335d5c6701b42,0x1211010000011,[.raw 2 0x1d77ff5 12 0x1370133012f06012b020604]⟩,⟨2,0x37b445e2cfbcb5ea,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x332d2509cb6e0744,0x110101210001,[.raw 2 0x35dddfd 34 0x1963a1939193001af2d012a032901281e215a200a1c0a190a160a1201fa1b013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7598.length) := [(0x4a7a5003d8c04e64,3,13),(0x6c0ea8de2b062d7c,3,22),(0x473d8989ee9ce542,3,40),(0x9ec4c8a59cdff408,10,31),(0x7d919a7bbcc81428,10,39),(0x110a964dde545c6c,13,22),(0xeab10262b3afa14a,13,47),(0x219181a5a2f5813e0,13,52),(0x1bdfeec3cebfca7e2,13,54),(0x9a3f971f9ec11f4,14,14),(0x2e181bf0df00189c,14,31),(0x1f543b2748a98486,14,39),(0x1fc578255d2a6b6de,14,48),(0xf6005bc825d06304,14,58),(0x4876c90303e35eac,16,24),(0x391c266f9f8554c8,16,54),(0x3fb8fcfbad85a3c4,17,25),(0x89ef0765e2bd94f8,17,55),(0x58a6a1b23b4828ec,17,56),(0x27ee3dd555ca2c26,18,45),(0x625a72c85f45388,18,48),(0x1f3d80c972bab829e,18,54),(0xdc70366ce1236bb8,21,52),(0x15a7e2157158a43ac,21,57),(0x9fb494a702dd67a,21,58),(0x25535bf07133fa55a,22,48),(0x23e4be3f2eafb8b58,22,52),(0xf911682bc9eddc22,22,55),(0x9a49d333f4c91834,22,57),(0xeeb2355e734375e4,24,32),(0x204e70821cb16c7e,24,39),(0x1c05c19d87ccb260,24,40),(0xbeb47dd39539042,24,41),(0xc1b0b93acea5cec4,24,43),(0x21c0627e8d2c66b9e,24,47),(0x1fbee4425ed958a74,24,57),(0x18f1006f495ab0c94,24,58),(0xe6c3a51e8b37b28,25,29),(0x1c63f9b25b5755328,25,45),(0xdc70366ce1236bb8,25,46),(0x2c5d8a100d058bd4,25,53),(0x2ff75cdd9c85a7bc4,26,35),(0x882513668d57691c,26,55),(0x1737c84a8c0a1a4bc,29,29),(0x6eb4f86bc5a1b1c8,29,32),(0x2f4dd23c9445008ba,29,52),(0xac54d0564f92fd98,29,53),(0x5a00896e0aac3738,31,48),(0x91df18f56fe5bf52,31,54),(0x167a500affad3ea88,32,32),(0x6ceff1e6fb69968,32,38),(0xc8a79ff1d4b421c,32,39),(0x101839e9474f8d76,32,40),(0x2c95e568d49a79962,32,46),(0x1c93d94d47fd89b90,32,53),(0x15464905741a496aa,32,57),(0xe804c8755da6e662,33,47),(0xf3fb2f3c63099250,33,58),(0x4e249a25ac357391,38,52),(0x11a7fb5fcfa61d80,39,48),(0x1221e714a3438be,40,54),(0x67286f796f06139,41,52),(0x3b7528a15929b6722,43,45),(0x96a5101e8d49601d,45,45),(0x4896e6c44de3886ba,47,48),(0x42dcd58cbcfe6544,47,54),(0x359f345ad80b077f,48,58),(0x2b2214b775050b368,53,56),(0x1853ba4468b1c8c56,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7598

namespace W113Vega13.C00.N7604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x47ad8,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0203020106012d02]⟩,⟨2,0x2fea0,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a020104012d020304]⟩,⟨2,0x27839,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013a020104]⟩,⟨2,0x203b9,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b021937233623342333192c012901270a16180e0a0d019115]⟩,⟨2,92313,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0214360a3523340a330a2e0a24041e0a1d08190816081502143719]⟩,⟨2,50602,0x110100211100,[.raw 2 0x35dfd5f 21 0x535052e0a2b0220041d0216020f140f0134020104]⟩,⟨2,73362,0x210010000111,[.raw 2 0x3df7fd5 23 0x1300205380a360a3405330a2b02190214021204111413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7604.length) := [(8289,0,0),(17998,0,1),(18061,0,2),(17315,0,3),(17705,0,4),(17881,0,5),(17137,0,6),(17181,0,7),(17672,0,8),(17669,0,9),(17911,0,10),(16654,0,11),(17144,0,12),(8465,1,1),(17183,1,2),(17669,1,3),(16877,1,4),(16682,1,5),(17584,1,6),(17645,1,7),(17317,1,8),(17323,1,9),(17065,1,10),(17930,1,11),(17682,1,12),(0xc8596,1,14),(0x11ce8b,1,43),(0x19c9c9,1,48),(0x12b5d1,1,49),(0x1efe71,1,56),(8419,2,2),(17440,2,3),(17511,2,4),(17398,2,5),(16997,2,6),(16926,2,7),(16253,2,8),(17580,2,9),(16484,2,10),(18873,2,11),(18167,2,12),(8036,3,3),(18158,3,4),(18168,3,5),(17563,3,6),(16314,3,7),(17550,3,8),(17181,3,9),(17228,3,10),(17351,3,11),(0x3554fd,3,12),(0x33dc5,3,24),(24001,3,39),(0x5136b4,3,46),(0x164c2b,3,48),(0x7234f,3,49),(0x137aac,3,53),(0xbb068,3,56),(8165,4,4),(16325,4,5),(17718,4,6),(18335,4,7),(17777,4,8),(17308,4,9),(17542,4,10),(17329,4,11),(17592,4,12),(0x59481,4,54),(8036,5,5),(17951,5,6),(18506,5,7),(18046,5,8),(17163,5,9),(17597,5,10),(17049,5,11),(17375,5,12),(8474,6,6),(17323,6,7),(16740,6,8),(17481,6,9),(17285,6,10),(17639,6,11),(17584,6,12),(93041,6,20),(0x1bc3c7,6,46),(0x24c06f,6,54),(8279,7,7),(17239,7,8),(16990,7,9),(17288,7,10),(17321,7,11),(16879,7,12),(8000,8,8),(17332,8,9),(16708,8,10),(18514,8,11),(17954,8,12),(8769,9,9),(17066,9,10),(17921,9,11),(17593,9,12),(8420,10,10),(18121,10,11),(17589,10,12),(8034,11,11),(16962,11,12),(8542,12,12),(0x1f89e,13,54),(0x2563b,14,29),(0x51466,14,49),(0x71f50,17,46),(0x39113,17,49),(85992,17,51),(0x2391c,17,54),(0x23047,17,58),(96431,18,56),(0x65455,20,35),(22073,20,39),(0x3c871,20,48),(0x19e37,20,53),(0x4cddc,20,56),(0x1099da,20,58),(98588,23,54),(0x4917e,24,35),(23330,24,39),(0x4b8de,24,46),(0x5bff0,24,54),(0x2ddd6,25,46),(0x90e25,25,52),(0x36e0a,25,54),(0x7f55a,26,54),(0x68f4c,29,35),(4726,29,39),(0x446c1,29,53),(0xa03a0,29,56),(0x6a889,29,58),(11003,33,39),(0xf3d9b,35,45),(0xd98dc,35,51),(0xee7d7,35,52),(0x188e3c,35,55),(0x18248b,36,56),(14085,39,49),(585,39,56),(11130,39,57),(32976,39,58),(0x4866f,43,46),(0x71a12,43,51),(0x938a9,43,56),(0x4b3bf,45,52),(0x1f5a77,46,53),(0x54091,46,56),(0x126585,46,57),(0x44765,48,51),(0x83441,48,55),(85021,49,57),(0x21ca0c,49,58),(0x4b547,50,54),(0x145767,51,53),(0xd052c,51,56),(97685,52,52),(0xa5518,52,53),(0x17aca7,52,56),(0xc0eb3,53,54),(0x50f11,54,54),(0x41249,54,55),(35186,54,56),(0x11cae2,55,56),(0x1ae3fb,55,58),(0xa1b4d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1024,![4,11,40,0,-4,-18,-5,-25,-2,29,-11,23,20]),(1190,![20,-22,-6,33,-34,-40,8,34,2,-1,-3,9,14]),(399,![15,-7,-34,-1,8,15,-13,-8,-37,-6,-23,40,16]),(848,![29,-19,-2,-40,-7,-14,30,-20,23,-20,-14,13,-14])]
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
theorem conclusion : AffineWireTree.Solves t7604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7604

namespace W113Vega13.C00.N7606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x25a7a60dde58550f0c54,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020204013b02]⟩,⟨2,0x1429008e80dcec138a72c,0x110101020001,[.raw 2 0x35ddffd 8 0x13b02013a020204]⟩,⟨2,0x34ef1abaab9195f7016,0x110101020101,[.raw 2 0x35ddfdd 8 0x13b020204013a02]⟩,⟨2,0x2099a72c18f06152e7fe,0x1001010121010,[.raw 2 0x1f77777 8 0x13a02013b020204]⟩,⟨2,0xc959fa36c51aa1f0526e,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b021937233623342333192c012a01270a160e0e140d019115]⟩,⟨2,0xf75169b38f5c0305eec,0x110100211100,[.raw 2 0x35dfd5f 21 0x5350a2e052b0220041d021a020f140f0134020104]⟩,⟨2,0x1ed1e699f57fab266df0,0x110100211110,[.raw 2 0x35dfd57 23 0x5360530052b0a220420021d021a02140a010f13013402]⟩,⟨2,0x1a53fc78d128122e8d00,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x549d3811f5db7d0b1f6,0x1001120111000,[.raw 2 0x1f5f57f 34 0x283b01873a2338233746342333232e01280182240c1d42180e1401e6190130020604]⟩,⟨2,0x3779ce1208c0f650b1da,0x110021000111,[.raw 2 0x35fdfd5 34 0x130020604283b01873a2338233746342333232e01280182240c1d42180e1401e619]⟩,⟨2,0x1ca6b31ed78da002d1ce,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c0401380134012b020108]⟩,⟨2,0xd10d9bcbadfd959dad4,0x1001121111000,[.raw 2 0x1f5d57f 19 0x53805360534021e0219041802170f0f013002]⟩,⟨2,0x2b1a19b91f71db77b0e0,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x401745c4c2f75b83434,0x1211011000011,[.raw 2 0x1d75ff5 26 0x1937233623342333192c012a01270a160e0e140d019115012b02]⟩,⟨2,0x48603a54279b61763f2,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa3b0f3614340a33052e0220021e021d08190616061504142819012b02]⟩,⟨2,0x1b3f51149b4fe3f7e4f0,0x110121000101,[.raw 2 0x35ddfdd 25 0x193b14340a310530052e0220081f0618040e14022315013a02]⟩,⟨2,0xf23459dd6c471825e8,0x1200101011001,[.raw 2 0x1fddd7d 10 0x1370201310223020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7606.length) := [(0x448c99179b3f86e956be,2,39),(0x2cfdc65ddc211444c374,3,30),(0xf3df5ffe12eb128023c4,3,31),(0x47ebf4f1f9e4bfdf0918,3,32),(0xa08375a6b51984dab54,13,55),(0x16ea3254b618db1625d0,14,14),(0x9a7e41b004bca8d2b30c,14,22),(0x170b491ef4e8a5a68938,14,31),(0xf5e0f3a7bb547060fe4e,14,48),(0xafb51de8e498cd273baa,14,51),(0x1cdfc2be3d89d868afd18,14,55),(0x1150f74a9cb1b2c39a890,17,57),(0xaf86e7637d4171bc9ce,17,58),(0x6df4844aa92f49a6f164,20,49),(0x2b84d97cf4417d9ea91c,20,53),(0x41fbf713ec66114fdc5e,20,54),(0x535df1078e39751ce17a,21,52),(0x3584c619c9ddf8d49d04,22,32),(0x83f4510cbc6a4bf6735c,22,48),(0xb22162a8d111ad26263a,22,52),(0x2a799d025d3a1427d096,22,55),(0xc087fb76830379f66a16,22,56),(0x142a5c0e18eb0dbae800,24,25),(0xdb724da9f06577aebe98,24,35),(0x18b6b834c01bdc88bcf8,24,39),(0x95b5fd342486b86f3b06,24,58),(0x1bac65d8c771298345290,26,43),(0xa9f9fbd09e3e9d577caa,26,52),(0xc9bb1c577db40453f294,26,55),(0x1eeb5183d4ef55773fe42,26,58),(0x8453ee2b64c1ee445750,29,32),(0xb2646d984ab4c5014de8,29,46),(0xb03ded4f06ec034e9942,29,47),(0xa2f3cbfe85260691da4e,29,53),(0x88b8fd87d89798bb92c8,29,54),(0x415d9cef893c1fe20c74,29,56),(0xa6ce9a4d3632596ccc48,31,35),(0x27ea13f3690a14f7b53e,31,53),(0xae8805320b628d2baee4,31,54),(0x3c7d8c17b055d133324c,31,56),(0x21cc6e006a29efb3a314,31,58),(0x1e0fedb820f0d52e3d818,32,46),(0x1a3573de499e5bad543c0,32,52),(0x5c249443d8c70fc5e6fa,32,55),(0x1abebefcecb06ddec9fbc,33,35),(0x47cdbe3d2687f9cf7ae,33,39),(0x10e633b0e3052ebb3e654,33,48),(0x911ded9babdda747ed2a,33,52),(0xba0158435b1e9b86012,33,55),(0xe90f394e18e275ec208e,35,55),(0x48f178124924c43baa4f6,36,53),(0x1742c91ce8491f8a4a9,39,39),(0x9050a7c23fa38a8b345,39,49),(0x2a997774571558cd9208,39,57),(0x13094da9389a685d6f58,40,56),(0xfae0897fb7b5db53876,42,56),(0xfa287172cba3e62e2068,43,43),(0x3db3599beb82515dab88,43,58),(0x10dc1bfec8f1d6e3c15f8,46,46),(0x8c0040deca948b244eb0,46,47),(0x4ceb50e540a74d2d63125,46,53),(0x232eac02c3300c635db7,46,56),(0x837b0bccf69642522924,47,54),(0x2926a561b2df4cbd6fd4,47,56),(0x4600206f654a45922758,49,49),(0x31a824ab380d3ef249b95,52,53),(0xaee6b74ac0ef4a96d970,52,56),(0x378dffebc0208f84301ce,53,55),(0x131b4dfed8f62107465b,54,54),(0xe3912125376930af7837,54,55),(0x1044bc572bc89195ac980,54,56),(0x98c8c14767f6b86ef98e,55,56),(0x289744282b857c5b84da,55,58),(0x27bbf8c0289db59037b33,56,59),(0x19fdafa3e1091d494002c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7606

namespace W113Vega13.C00.N7607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x79172e00b8ff0269046f4,0x1002010101110,[.raw 2 0x1ff7757 10 0x13b0201380132013006]⟩,⟨2,0x1a6193ba5820facd6f3014,0x1001010201110,[.raw 2 0x1f77f57 31 0x13b021e3419326e30552f732e1e2d012901aa243820181d2c1c4419029819]⟩,⟨2,0xe17a714503874fffa331c,0x110100211100,[.raw 2 0x35dfd5f 21 0x5350a2e052b0220041d021a020f140f0134020104]⟩,⟨2,0x999ac2e7c82c4bfdb58c0,0x112101010001,[.raw 2 0x35dddfd 10 0x1380132013006013b02]⟩,⟨2,0x8c2f7d1e7ac94eaa2ac76,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x97f49d56a3c3daf24c3fa,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xb84c9cd64be7644e0d04e,0x110121010001,[.raw 2 0x35dddfd 23 0xf3805341430052f142402200419021802170f13013b02]⟩,⟨2,0x13fc667f89512b019ace94,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3b05390a371935053405310a2b3224021f04190e183c17012c02]⟩,⟨2,0x67df00a760c3962539ab6,0x1001120111000,[.raw 2 0x1f5f57f 34 0x1873a4b38233746342333232e282d012801d2240c1d42180e14028e190130020604]⟩,⟨2,0x2b67b8f4b90478a3bc51a,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13b013201300601380224022306]⟩,⟨2,0x97ad644798657e7a82ffe,0x110101211000,[.raw 2 0x35ddd7f 14 0x1380224022306013b0132013006]⟩,⟨2,0xf5c639ca29e26785dbec,0x1201101111000,[.raw 2 0x1f5d57f 30 0x233a23380a37193623340a2e192b01290127041310121811019119013002]⟩,⟨2,0x22f3c6589a01a87f3f658,0x210010000111,[.raw 2 0x3df7fd5 30 0x13002233a23380a37193623340a2e192b01290127041310121811019119]⟩,⟨2,0xbd2688e2065f6831ecfec,0x1211011000011,[.raw 2 0x1d75ff5 26 0x1937233623342333192c012a01270a160e0e140d019115012b02]⟩,⟨2,0x150f5e2dfc867ca146de2,0x1200101011001,[.raw 2 0x1fddd7d 23 0x137020a3b0a330a31052d0a230420021d021502110f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7607.length) := [(0xb469fd068215176f96560,13,55),(0x8d93198a19d53d35f2e74,14,48),(0x1b8da3a050666b636b458c,14,54),(0x89822057d0fad473a14b8,14,55),(0xa35f7ef4c651472993400,14,59),(0x12c96b0bd211db5e8c1584,15,55),(0x661caef985c069b0363b8,16,53),(0x5ddd5a0db416b8dd1242c,17,25),(0xb49627e4ca432996f45e,18,47),(0x30f23b40b1d98931334426,18,53),(0x52faaaf3fdbd41861d280,19,47),(0x7156b538cf7da445e42f4,19,57),(0x1cf81dc975d26d343fc920,21,49),(0x305e7e8144e690b78d76f4,21,52),(0x11d19840f5e450a0d860da,21,59),(0x13dec1d5e530febe337a18,22,48),(0x1a9cd44374d3e5babe1e2,22,52),(0x2850d1b1e3ec35ece259e8,22,53),(0x2166251144d042abda0f3c,24,25),(0xe1078eb4a667d15c03a44,24,29),(0xcf26137cc346cb8f13c6a4,24,36),(0x4b31d11ba417a986f31f92,24,46),(0x8efb0c64711da826f2a50,24,50),(0x416137f3365196aae41f1a,24,58),(0xf92fecd332c28224b1dc,24,59),(0xf28db587a6567643b0fbc,25,50),(0x410761caf31e74d669f47a,26,55),(0x112d14d6890a22ac517cce,27,52),(0x1311d7188904a90b85bb86,28,52),(0x9a05c6462d784c25b56bc,28,55),(0x8458af17b7eb84ae3fbcc,29,29),(0xb29d450db697872ae2ac0,29,32),(0x13122102999d28503becc,29,38),(0x2bc3cf4880a2228d58e8,29,39),(0x17f4767c16532498dde8e,29,41),(0x171a8230116ae36f296d5c,29,43),(0xbc05a1d65ab7ab53c7d4e,29,49),(0x14fd75fbf20bc2ef8a9204,29,50),(0x1da3e7845d69230007f294,29,55),(0x23224cebd31f997b21aa4,30,47),(0xbf5a4f17109b0af8425a2,30,56),(0x272f0eb4b8c5290b483354,31,46),(0x793f9ede7e7781f30c228,31,48),(0x1bc1bb0f8016a5411b9f5c,31,52),(0x15b86ca251f435080c82ac,31,53),(0x1781be0202c46328efcd8c,32,32),(0x19c1313b6ad7d9dfc07068,32,36),(0x319221c1cdfa2edb313a7a,32,46),(0x3282980f832488274f2afa,32,55),(0x4fddeca24ee6bc92a34da0,33,36),(0xe0b092689da355e9c85c,33,39),(0x365f35035bf34c7017c6fc,33,49),(0x1a703cabdffedbb08c86e6,33,52),(0x2834a1ff91f39d501f73d8,33,55),(0x5bc187c6a8bf9583a26f6,36,38),(0x36e1e3a7f9f27073fdf88,38,46),(0x1c337c8a3712143d16f3a,38,52),(0x14b101a42922ebaddaa48,38,55),(0x30a8dd053b9cb71eeb21c,39,49),(0x12ee44efd93544ed34078,39,53),(0xaea6cae2e5a0d9147757,39,56),(0x7da12332f5f37196baa57,40,47),(0x743ec98f908d1a5876df3,40,48),(0x3fc2c8b40c974c573ea64,40,52),(0x5a6032f6f4e135a9040b2,40,56),(0x321b63835d3149cc39da4,41,56),(0x3ddfb942265ae7fdea239,43,43),(0x7bcd6352eafe67d54ac281,43,45),(0x49365581a2666daf594cbf,43,47),(0x8833b7cabcc70c1a5b1ba,45,55),(0x11e29a6522b1de1e5dcd88,46,48),(0x286d90e82fb95a06dda74f,46,49),(0x5101ea0cdb208842714e8,46,53),(0x4a6b03aed42f4c16b1d7d5,46,56),(0x1b936b73be40f497c78de6,48,48),(0x250b0350ed7fbf20df7bf1,52,56),(0xf655f76fb0f5013f884ab,54,57)]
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
theorem conclusion : AffineWireTree.Solves t7607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7607

namespace W113Vega13.C00.N7609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd1e8bae1fe08e311ad0,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x126452351b8ee57986c,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0xdc7a4eae5fe75e4bf94,0x120101011100,[.raw 2 0x37ddd5f 12 0x13a02013901320130020108]⟩,⟨2,0xae357168b20451006a,0x1021010100011,[.raw 2 0x1f777f5 12 0x13901320130020108013a02]⟩,⟨2,0x40123ecf168c3e74d2e,0x1021010100001,[.raw 2 0x1f777fd 12 0x1390132013006013a020104]⟩,⟨2,0x3eebe19478847b969f4,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x758f863ec071ca0f4e2,0x110020001111,[.raw 2 0x35fff55 23 0x130020304053805360a3405320a310220041904180f11]⟩,⟨2,0x3d1424ece2b4365cd76,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013a02]⟩,⟨2,0x1fc4e61651cf3543f2,0x110102011100,[.raw 2 0x35dfd5f 8 0x13a020134020104]⟩,⟨2,0x3cb42947d34f409f752,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb173f64d4028cd1d478,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x1df5fb35fcaf7bc9b5c,0x120101010101,[.raw 2 0x37ddddd 12 0x13a01320130060139020104]⟩,⟨2,0x1403e4ea11d8b7b1cc6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xab319b5a4eb17011db4,0x210010000111,[.raw 2 0x3df7fd5 35 0x1300201af3901e1387d37643602932b02290d276e191418321378126e11140d079d1b]⟩,⟨2,0x35b5396f0ca9767b040,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c0401380134012b020108]⟩,⟨2,0x40a58df9e66727890c,0x211010000111,[.raw 2 0x3d77fd5 12 0x13302020401360134012b06]⟩,⟨2,0x856aa6134b53735708,0x100101210011,[.raw 2 0x37dddf5 25 0x537053405310a2e052b0221021d06190a010a130139020204]⟩,⟨2,0x57f7207643ef95f03ec,0x1200101011001,[.raw 2 0x1fddd7d 10 0x1370201310223020906]⟩,⟨2,0x359624753ffda7e348,0x100101210001,[.raw 2 0x37dddfd 27 0x5370a340530052e0a2b0a240220041d04190f1301390202020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7609.length) := [(0x26b63894aed4cc7235f4,1,17),(0x1b987d90705cd1fac37c,1,19),(0x4f9c632d06fa4440058,1,39),(0x9006da003df5105806d8,3,45),(0x3229e227cd7b433388c,12,39),(0x93ef8451d6d7e8dca6e,13,55),(0x1a0aa5fd368d3630544,14,14),(0x24d4cb59bda0756ba38,14,22),(0xf7eddb4c1036f1e8256,14,46),(0x3524539e802535c8098,14,55),(0x157a04575ee642f9890,17,17),(0x85c371de793a0dd0a4,17,20),(0x479b3c0a313881f4e74,17,29),(0xc29ef8ec136600170,17,46),(0x947ecc217f5939558c8,20,24),(0x6a17d9d4e6b3358723c,20,26),(0x123736e5c5ec77b15014,21,49),(0xca43279b5e76700095e,21,57),(0x190a54cc494faa43adc,22,39),(0x78f334acdc4877be250,22,49),(0x296a976293b831af32ae,22,55),(0x158680038ee79ab920,24,43),(0x1e913564e1bebf8e130,24,46),(0x930dd5f8539632f9344,25,25),(0x8efc7e78eb827993bb4,25,29),(0x51272cc4fd99b20392c0,25,36),(0x499d21c03bd86b3a190,25,43),(0x23088027fcf9138179aa,25,52),(0x79b6d9012a117bcd16,25,55),(0x927c2f91ca0dc0484d2,26,43),(0x68b488926047a0537fc,26,49),(0x4180b5f0f00528dd6090,26,51),(0x230ba2efbc2df9544cba,26,55),(0x64eec7a85410c9ea6fe,26,57),(0x4a9f958a36ecf337746,27,49),(0xae7d225fb42b13963a2,28,57),(0x39227e3335ba2af6f94,29,29),(0x42e034388e2f4337368,29,30),(0xf169e761b80ef7b05a4,29,31),(0x9b34581b4579ccaa85c,29,32),(0x78da4afbb14fb9af92,29,39),(0x159865aec02f413c6fac,29,44),(0x89ad567d776600163f8,29,52),(0xcea6adb957c12241380,29,55),(0xa5bf2be047adb6f6d7a,29,56),(0x418140b74b7123b5e1a,31,48),(0x40551137b021303b085a,31,49),(0x6a32fd24321b3abb10c,31,52),(0x2d3748b0acc48b78aaaa,31,57),(0xa74c3bfb51e0f37b06,32,43),(0xcf2ee00f7989f1b5ada,32,57),(0x26f0f244ee9b8dd3660,33,48),(0x1c3d0829ee35adcfa9ac,33,49),(0x894f8385b107d2e20a0,33,55),(0x1f27ae73be97d65f5ce,35,39),(0x2537f0b557cc781b82e,36,52),(0x8bcb7b4ba3487a034b,38,46),(0x3b100d83595ce4ef6a7,39,46),(0x29ab90843e6d550f56f,39,48),(0x230d42f081ccfb5411b,39,50),(0x94615f1eedfe80c2b1,42,57),(0x35f4aa3e8121793e9b60,43,43),(0x133945fd4fabe22450,43,53),(0x1f142626ba58d9cdb718,43,54),(0x44c4cf328eb2df6bbd7d,46,58),(0x3d415a35f89ac3df3611,47,55),(0x1d69fe80d33d90385a2f,48,55),(0x20e373cce07fb49e3d9d,48,56),(0x6c8067f37d13be16e5d5,49,52),(0x49603a5d6eb67f4a9189,50,56),(0x17aa704d074ae24ba93e,51,51),(0x22bd5cd47a13e7b7e9c8,52,52),(0x16107106dee95bdaa79d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7609

namespace W113Vega13.C00.N7610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7e7e0d2a6a5424fd1db44,0x110101011102,[.raw 2 0x35ddd5f 27 0xf380537053514340a30052f0a2e052d1021041814022317013a02]⟩,⟨2,0x83104072e4403f9a3b0a0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0xb0bb233138642b337c36,0x110121011100,[.raw 2 0x35ddd5f 25 0xa380537053505310a300220021f0219041814060f15013a02]⟩,⟨2,0x155cc3615fec0fab7652a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0xddeed5e42aed4c1b1edd8,0x1001010100012,[.raw 2 0x1f777f7 27 0x13a020f380537053514340a30052f0a2e052d1021041814022317]⟩,⟨2,0xdcf9df20e0f3af1a335e,0x1001010200111,[.raw 2 0x1f77fd5 31 0x13a0202042339143705360a33052e0f2b142402211420061e0a1d0c193c19]⟩,⟨2,0x31f3fec3e17a1a658c4f0,0x110020001111,[.raw 2 0x35fff55 23 0x130020304053805360a3405320a310220041904180f11]⟩,⟨2,0x65062e02980ffc6eb283c,0x210010000111,[.raw 2 0x3df7fd5 35 0x1300201af3901e1387d37643602932b02290d276e191418321378126e11140d079d1b]⟩,⟨2,0x28b44ce366a54faf5cc8c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa158be424901b124dd76,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x10c7e0341297b60b6feda,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c0401380134012b020108]⟩,⟨2,0x2241c8e58a904e3f23f10,0x1211011000011,[.raw 2 0x1d75ff5 30 0x2933a1939193701fa36192f02ac2c0928012701d20e0a0d06d215012b02]⟩,⟨2,0x585514cff02666aa255c0,0x1001120111000,[.raw 2 0x1f5f57f 27 0x53a0539053805360533052b0a2402190618021714150130020604]⟩,⟨2,0x6dc611de099bc8b1c5b2,0x110021000111,[.raw 2 0x35fdfd5 27 0x130020604053a0539053805360533052b0a240219061802171415]⟩,⟨2,0xee1a1cda509ddff40118,0x100101210011,[.raw 2 0x37dddf5 25 0x537053405310a2e052b0221021d06190a010a130139020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7610.length) := [(0x73a4e0e625a72b2f03140,2,39),(0x2cc81698bb1d5b663d598,3,13),(0x76575eef83ad7cfd1d408,3,14),(0x2c11c264b2a4ea9960f64,13,55),(0x324ff8c41243e981a09a8,14,14),(0x730f3935a90005d774d10,14,33),(0x4804b17b464ad1ac4004,14,39),(0xb1cced9a80dc49f597c40,14,51),(0x4bbf55977a3585b111858,15,57),(0x17010f2e46986ffec0a1c,17,17),(0x4ddd4d93f694006c9f800,17,29),(0xe749f68c52c034db6a338,17,43),(0x5e9e128437aae378f6744,17,46),(0xd28111d49f590f676cfe4,17,54),(0x270ca2d5721e323d1f8c4,20,24),(0x5276582dedcb8f8f33c4,21,39),(0x26a773faf3823e9789566,21,49),(0x5387c09fa4da413c571ba,21,55),(0x3a18a92336af557e19824,21,56),(0x1abeda6a2e476cc8c044,22,24),(0x5ad061dd2cdf8651aeefe,22,49),(0x5dd9c6a16bb2d1263b59c,23,29),(0x8a404333c1e5d17df93fc,23,36),(0xad094494afea386e2041a,23,49),(0x1fc523c3de14c2c460f2c,23,55),(0xf4600095fa7dba425ebd6,23,57),(0x66291481b8f2b19506f0c,24,24),(0x7ccb59900d211bbb6ed88,24,25),(0x5098e16c831c2efb9d9c0,24,26),(0x1002a645d8985b1bea25e0,24,33),(0x69326714cc1ac7fd507bc,25,25),(0xc550115a1ec3648013a30,25,29),(0xe34f923df81a90b8e3ad0,25,36),(0xf2d84f49b56a9c2feb46a,25,58),(0xdbdec498885a040fa64ba,26,48),(0x120d8e905f294ebbaf9f30,26,51),(0x4f446361fd6d73e46d878,26,54),(0x1aa9567d910c112603a798,26,55),(0x1172844c201b8f18f62d0e,26,57),(0xcd71ae4781d3eddb9d9e6,26,58),(0x15f0abd4444a801476abc,27,52),(0x75820b8cb3a3385d7195e,28,49),(0x77d862d6883dda75f2164,29,31),(0xc6336418abd2615f381a,29,39),(0x47399168078603eeda5a8,29,56),(0x19d684d653e2f4df420bc,30,57),(0x5967af457a58409032b5c,31,33),(0x4765ce35eb7540c301e76,31,47),(0x788f59b039e164d88812,31,48),(0x1a326ea1f60121c9006718,31,49),(0x1000ff0ae595f070e2162e,31,53),(0x7cb3eaa3832df0bc94580,31,57),(0x2058aab88e28aa7fd9078,32,49),(0x68e75664cf617578a4d24,32,52),(0xae8c864b7d1cbd38eb374,32,57),(0x7207f8826a761cac9d280,33,49),(0x62596e1a65d97eca0552e,33,51),(0x2a491282e037d8c0c5cc22,33,55),(0x1db82b4227efd42b2d3f98,33,56),(0x61433f2bd7e8fe949dc2,38,52),(0x34e6e635d375033079c4,38,56),(0x62b5aa9b020994911700,38,57),(0xf54939c20220d459a33f,39,47),(0xa2166bcdd1967bffb0c9,39,48),(0x1a3358a821cf38f9ebec1,39,53),(0x52caa4e913ea2b19cea7,39,54),(0x5e5ee9e3b48421cbae78,40,55),(0x12410d9808387cea0770d,40,56),(0x54c3a6d40a4196e79032,40,57),(0xe12fcac9688d871b2bb4,41,55),(0x58a22d687bd93ded71d4,42,56),(0x12d596b07baf57862b968,42,57),(0x2bdfa7585cc71d6890ca4,47,52),(0xd55888fafbaf77ba9a319,47,55),(0x1f028b9b59f5e11944ad21,52,52),(0x14727bf265cfc460f42d3e,53,55),(0x10bc3561043ffeb8749925,53,58)]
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
theorem conclusion : AffineWireTree.Solves t7610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7610

namespace W113Vega13.C00.N7613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x332823cb546c430d31e24,0x110101010002,[.raw 2 0x35dddff 10 0x13a0201380209020306]⟩,⟨2,0x4bfa01b546bc2a836a6f0,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a0203040138020904]⟩,⟨2,0x1a270be6af8fbc4a692fc,0x1001010101112,[.raw 2 0x1f77757 10 0x1380209020306013a02]⟩,⟨2,0x22d670eb57f6f6a523fb0,0x1001010100112,[.raw 2 0x1f777d7 10 0x138020904013a020304]⟩,⟨2,0x4a7bca984d512081093f8,0x110101020001,[.raw 2 0x35ddffd 10 0x13a0201390203020106]⟩,⟨2,0x2530a72ef21dfc7708db8,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a3a0f3614340a33052e0220021e021d08190616061504142819]⟩,⟨2,0x3a37cfdc7a114b0f773f4,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b021937233623342333192c012901270a16180e0a0d019115]⟩,⟨2,0x5869b87c8c0cd6d56cfc,0x110121001011,[.raw 2 0x35ddf75 27 0x53a05360a340a3305311424041f021e021d021932031917013902]⟩,⟨2,0x2342e7192c32dca2792f4,0x111021000011,[.raw 2 0x357dff5 23 0x12c0205380537053505310a240220021906180a031413]⟩,⟨2,0xdbe403e3af2b0f472f20,0x110121000011,[.raw 2 0x35ddff5 27 0x53a05360a340a3305311424041f021e021d021919150139020304]⟩,⟨2,0xb9aab308e4209e714a94,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa0c283d51f9becea5600,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5380537053505310a240220021906180a031413012c02]⟩,⟨2,0xaa542f413bc155b14ab0,0x1001020110100,[.raw 2 0x1f7f5df 27 0x13902053a05360a340a3305311424041f021e021d021932031917]⟩,⟨2,0xed0822f77a96b87a8e68,0x1001020111100,[.raw 2 0x1f7f55f 27 0x139020304053a05360a340a3305311424041f021e021d02191915]⟩,⟨2,0x326f8e29caed9f7024d5c,0x1001010120100,[.raw 2 0x1f777df 23 0x13902053a05360533052e0a240421021d04191e031413]⟩,⟨2,0x2a5e0d1bf59300967134c,0x1001010121100,[.raw 2 0x1f7775f 25 0x139020304053a0538053605330a2402210220041d02191413]⟩,⟨2,0x32688d3536cddbb32a74c,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a360a340533052e052b021d0219021804110a030f15]⟩,⟨2,0x76da816912d63ab97350,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xc4080bb007b3bc03e38c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0x254a9e2a0a4804c529fdc,0x1211011000011,[.raw 2 0x1d75ff5 26 0x1937233623342333192c012901270a16180e0a0d019115012b02]⟩,⟨2,0x5d3ecc2205d09f649678,0x110100210100,[.raw 2 0x35dfddf 37 0x463a01dc3901873823364b3532310f2f01f52e4b2b02292820681d02f21901340203020106]⟩,⟨2,0x31f09c480dfac3bdf9fc,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa3a0f3614340a33052e0220021e021d08190616061504142819012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7613.length) := [(0x16f7c2dc57dcf1fae9498,2,39),(0x865a5dec6062bbd36a4f0,3,16),(0x1f779c7f0ac4fc7acfd48,3,40),(0x86ac7846ec7a83d2d8388,13,55),(0x8890ebd41b1d890f5704,14,39),(0x79beadda45bddbc5c8ec8,14,48),(0x3abf9c65353e360d1bf8c,14,51),(0x49382e7fbb8fad6e72e20,14,55),(0xf0aa08545e980facfded0,14,56),(0x2b89bd31e7c06fb8b580,17,17),(0x42bd9c85cef8fc018f6c8,17,25),(0x891f278145c14c75ecd0,17,35),(0xe8de17b7be05043285760,17,43),(0x118ee209e8511ebf7310d8,18,54),(0xfa1bf1ee1a8a90e2488,20,24),(0x3676bcfbc3f38f0d14550,20,32),(0xf0b308c2c56686066c8,20,39),(0x358deb911557a0557ab00,20,46),(0x1054d92000663593268b34,20,49),(0x14c77969cfa55c4afda34c,20,52),(0x93a2e1891219a77059ff8,20,53),(0xcf5bcd8e412a3701af91c,20,54),(0x1cf179c504395e6adc20,21,39),(0x13f7cc00d66b73da67f184,21,52),(0x843c179c64472a513c4,22,39),(0x3046a2da4596ebfd93d50,22,54),(0x35f7522ac93570b3f1938,22,55),(0x465b30cf9cb89bb69c164,23,46),(0x126f7ab1e93924a1e9944,23,51),(0x3c798aa8f282c1bd2e210,24,24),(0x5557b7324c29b78d175b0,24,25),(0x5924a3604c6d22be8b8c8,24,51),(0x63b35846c02717fcb34b4,24,54),(0x30beccef860fd039621d8,25,26),(0x4c001f4696a0b9adb7a98,25,29),(0x2084c004ba717b7d6fc14,26,26),(0x16f32312ef99ae04ba8738,26,35),(0x31b6634da6b7bf92077e,26,39),(0x491ff3529f0a30fa72eb0,26,51),(0x8c746d54885bfefa7a36e,26,56),(0x282cd06843dbc0955d3e2,26,57),(0x5d81e00071f47b669092c,27,51),(0x90e54e55024c8960817c,27,52),(0x472d6c31e9ecfccf62664,27,54),(0x3761d24efd8353ae22ac8,29,29),(0x3da2f6f276d6394c4ebf0,29,32),(0x7611ab064496997a863c,29,39),(0x3bf0cfb61cfb6ad75850,29,40),(0x14c0453ed6dd104d3e7a0,29,46),(0x11322d29e2ba6927b2038c,29,52),(0xea8c6185ceb09f2c5d634,29,54),(0x33e9a94871f7fb6983c7e,29,58),(0x6ac8aeb4cc06e7d7a13c8,31,53),(0x73e6e0d90bb69a2ebf5a0,32,36),(0x10da77f59edb45de5db168,32,46),(0x12ce044ad5ffb05c5a1b0,32,52),(0x119f1847ca8b5a2aba585c,32,56),(0x13e04e0a45c56fea402e0,33,39),(0x70b058f4f599132fc0d4c,33,52),(0x927c6616d3acb45710154,33,54),(0xfe1390f077a99de2583ec,35,56),(0x39215fb36c6358684eae,38,49),(0x2573c345df13d12a86e80,38,52),(0xa22c2d52fa5407e5a86,39,39),(0x35c353d7f8723cd6553,39,56),(0x1eaaab8b8de32a76e6fcf,39,57),(0x705ee04c560e2e249ae4,40,46),(0x9c356813efa6b60d0fc6,40,51),(0x14975cbbb726b823d1f966,53,55),(0x176edcf6957ef2287442fc,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7613

namespace W113Vega13.C00.N7614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x479422c23a460dffba6,0x1001020111100,[.raw 2 0x1f7f55f 10 0x139020304012c022404]⟩,⟨2,0xd1141ee02a7fce9a7e2,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13902012c0224020306]⟩,⟨2,0x1ce909ab7ed5dfb7c41c,0x1001010201110,[.raw 2 0x1f77f57 29 0x13a02233805340a330a2f052e052d0128142414200e1d041c04193719]⟩,⟨2,0x1ccfad7b3929940a5e5e,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013a02]⟩,⟨2,0x2b0a37d29243f5dcc84,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b021937233623342333192c012901270a16180e0a0d019115]⟩,⟨2,0x1f1f7b05a8cd5f10d60c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53a05380a370f350531052b1e240220021f04190c182d17012c02]⟩,⟨2,0x6c5b1636961af8a3aee,0x2001010101110,[.raw 2 0x3f77757 6 0x13a02012f02]⟩,⟨2,0x4f83be1346bd3fa644,0x110020000111,[.raw 2 0x35fffd5 21 0x1300205360a3405310220021d0219041814030a11]⟩,⟨2,0xadc7adfae0a23fd9bd0,0x110100211100,[.raw 2 0x35dfd5f 34 0x535052e0a2b0220041d0216020f140f0a3a053805360f34052e021f041d04191411]⟩,⟨2,0x1303e9605dc280b4d592,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3a0538053605340a2e02210220021e041d0a060f15]⟩,⟨2,0x5019cc07bb6c1cf2e6e,0x110100011112,[.raw 2 0x35dfd57 23 0x53a0538053705350533052e0421041d02180a13013402]⟩,⟨2,0x1ca1ae0a319097c4a34,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x8f3f63860ba0c0d3ca0,0x1211011000011,[.raw 2 0x1d75ff5 26 0x1937233623342333192c012901270a16180e0a0d019115012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7614.length) := [(0x34ee6528d907117653c,6,39),(0x26d47d5e2f0262d456a6,13,55),(0x18512c2b59897954334c,14,36),(0x37ef07a0dba8d558c054,14,48),(0x2448ec9698884935b57e,14,51),(0x6e384fc16e38ee8b804c,14,52),(0x561ba1f6c24baf15a78a,14,54),(0x15a4b93b8b2af51fc9ee,15,46),(0x1e24135f00a2cee6d61c,15,55),(0x1c3fb1792f1af80bbfe4,17,36),(0xc34150893b29c9ef6c0,17,54),(0x39264ced7112749c96e0,18,53),(0x14f1c5cf35367bd4114c,18,57),(0xb5d7994875b363f3b14,19,29),(0x1df9950449677083c47c,19,57),(0x291a61eab5f0479a23a6,20,49),(0x143b40bdf7ed8a1daeb2,21,52),(0x29aa7e8619e6a9e11f22,22,48),(0x29b69a7e1c3d9f388154,22,53),(0x8623004e15150b06e0a,22,56),(0xf3470e85bd682dc248,23,29),(0x12c407aef66e6d8ea2d8,24,25),(0x7e1e314992fb6cf19b60,24,36),(0x1c9db1149d41c4d78f66,24,45),(0xe9807479e5b33fe9382,24,46),(0x321d1ace475e49d62c6c,24,54),(0x1f21ab6843ad2cebb6a0,25,46),(0xc23e97a92dbe38cc84c,25,50),(0x2c25acfad7dc30c3daec,25,57),(0x2ec50fee8dcd05662e28,25,58),(0x141c1ea744efe00554fa,26,46),(0x44ad60a4f01e1fd962f8,26,55),(0x3e6a6bf7a38dc2cc6f6e,27,46),(0x147621453db8aab43d7c,27,52),(0x39aeb62dff5a7a0469e2,28,55),(0x565a64df47ee25cecd4,29,29),(0xa096906eb03f8da2ce8,29,32),(0x32786d4250b7e59936,29,38),(0x1bf63689972bdc1c5ee,29,39),(0x5c5192b68bba4673a62,29,40),(0x1a27c6de8c0f1c12a48,29,41),(0x1391d27811196b97d1b6,29,50),(0x2c4545bd9b2b520c8f4,31,31),(0xc695d0204bfe0c00db8,31,32),(0x28e608a21d3e84763ec,31,33),(0xf0277ad211bacef87f0,31,46),(0xea7fe5f6c9861554914,31,47),(0x2ce68d6293c5f4829ed8,31,52),(0x2e1b09621a682b24af6,31,53),(0xb730222ac8795f9e928,32,32),(0x2bc9bb327b76064b4cf6,32,46),(0x3a63ba35982f413959f4,32,47),(0x7d0c5c20ddc56df73c,32,55),(0x38208e2ddacbc2ca0d14,33,36),(0x1c383e7a6b405117228,33,39),(0x31e5ae731ed2b5958a0,33,46),(0x333af0a1b02dae12d8c4,33,47),(0x280dc26d399a8f83a694,33,49),(0x31b6fa2c8d034ac2571a,33,52),(0x203a7976d830b1cdb18a,33,55),(0x17c78c12712356af23e2,33,56),(0x7e2007b48524a99752a4,34,57),(0xc19b84bb3b40e2f4d3e,36,38),(0x675058618591ee1cb8e,38,46),(0xd80d144dc648c9e923,38,49),(0x2a392de87462bb9efaf,38,51),(0x1f0a3937e564ef626ff,38,52),(0x1e1b7fd3c2568e44b4f,39,53),(0x6c86aa931f74b3e8d91,40,46),(0xce3a80e75d614c37fa6,40,52),(0x6410fd7c6c5aa24e365,40,53),(0x131e8a83321d4e2f23d,40,55),(0x362035e28b815cc6859,41,55),(0x11d7f85869c81ffdb14c,43,47),(0x26973e165414157a35de,43,55),(0x2224b81f64445fd9fe1,43,57),(0x2f511af81e0ed3cc36fa,46,48),(0x2e488f833710a54a4365,48,55),(0x231f479e44b225052942,51,51)]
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
theorem conclusion : AffineWireTree.Solves t7614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7614

namespace W113Vega13.C00.N7616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2db21,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b02193919370f3628342833012902270a161a0e1e0d01b415]⟩,⟨2,0x189e7,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0223390a3623352d340a330a2e012901270e1d12190a1612150414731b]⟩,⟨2,0x3cebd,0x110101001112,[.raw 2 0x35ddf57 8 0x139020204012d02]⟩,⟨2,0x32106,0x1001010121100,[.raw 2 0x1f7775f 25 0x13a02053905380537053605350a30142404200c1d04192315]⟩,⟨2,51846,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a360a340533052e052b021d0219021804110a030f15]⟩,⟨2,15539,0x110101020011,[.raw 2 0x35ddff5 25 0x53905380537053605350a30142404200c1d04192315013a02]⟩,⟨2,11703,0x1001010112100,[.raw 2 0x1f775df 6 0x13a02013902]⟩,⟨2,37197,0x110100211100,[.raw 2 0x35dfd5f 21 0x535052e0a2b0220041d0216020f140f0134020104]⟩,⟨2,72783,0x1211011000011,[.raw 2 0x1d75ff5 26 0x193919370f3628342833012902270a161a0e1e0d01b415012b02]⟩,⟨2,29287,0x1011011200011,[.raw 2 0x1d75ff5 31 0x23390a3623352d340a330a2e012901270e1d12190a1612150414731b012b02]⟩,⟨2,39042,0x1200101011001,[.raw 2 0x1fddd7d 10 0x1370201310223020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7616.length) := [(4474,0,0),(8957,0,1),(8177,0,2),(8574,0,3),(8621,0,4),(7589,0,5),(8890,0,6),(9206,0,7),(8362,0,8),(8680,0,9),(8450,0,10),(8013,0,11),(9329,0,12),(4474,1,1),(8032,1,2),(8426,1,3),(8597,1,4),(7625,1,5),(8939,1,6),(9179,1,7),(8266,1,8),(8655,1,9),(8435,1,10),(8078,1,11),(9342,1,12),(3909,2,2),(8420,2,3),(9283,2,4),(10681,2,5),(7715,2,6),(6867,2,7),(8134,2,8),(7579,2,9),(8463,2,10),(8844,2,11),(7126,2,12),(66955,2,39),(0x11fcf6,2,57),(4215,3,3),(8574,3,4),(8459,3,5),(8474,3,6),(8441,3,7),(8446,3,8),(8467,3,9),(8423,3,10),(8451,3,11),(8454,3,12),(0x279da,3,15),(0x5445d,3,43),(0xb2043,3,48),(0x14c2c1,3,49),(0x187a66,3,55),(3935,4,4),(6855,4,5),(8899,4,6),(9562,4,7),(8908,4,8),(9192,4,9),(8484,4,10),(8268,4,11),(9235,4,12),(3805,5,5),(8327,5,6),(8840,5,7),(9655,5,8),(9398,5,9),(8736,5,10),(9244,5,11),(7723,5,12),(4381,6,6),(8670,6,7),(8060,6,8),(8320,6,9),(8408,6,10),(8141,6,11),(9097,6,12),(0xe2986,6,20),(4181,7,7),(7619,7,8),(7862,7,9),(8296,7,10),(7931,7,11),(9211,7,12),(4124,8,8),(7971,8,9),(8431,8,10),(8681,8,11),(7838,8,12),(3954,9,9),(8360,9,10),(8397,9,11),(8395,9,12),(4241,10,10),(8589,10,11),(8307,10,12),(4422,11,11),(7680,11,12),(4899,12,12),(73021,14,20),(0x1dfe8,14,24),(0x1b85f,14,49),(0x3e936,14,51),(0x19510,14,57),(19793,15,57),(31886,20,21),(28006,20,48),(3044,22,39),(0x40427,22,49),(52256,22,52),(0x65c7c,22,53),(0x7e425,22,57),(79848,24,29),(23946,24,39),(0xf1814,24,46),(0x3b2ec,24,52),(0x3ec68,24,53),(0x4708c,24,54),(0x3c02c,24,57),(0x46cc6,24,58),(88678,25,29),(30498,25,46),(0x2ccb9,25,58),(3580,26,46),(0x57b46,26,58),(51047,27,46),(0x31b1c,27,57),(0x1bc7c,29,43),(0x8bcd6,29,45),(78713,29,46),(0x24fc8,29,51),(0x597b8,29,52),(0xb0ee1,29,54),(0x26ffe,29,57),(0x1e1cc,30,46),(0x28f5e,31,46),(0x32ad8,32,35),(0x19295,32,46),(26558,32,51),(0x3b2d5,32,54),(992,32,56),(20314,33,39),(0x893ce,33,46),(0x3e747,33,57),(0x24440c,36,58),(0xd502f,43,46),(36562,45,52),(45849,45,54),(0x2ba7b,45,58),(0x349ea,46,57),(0xfb74d,47,57),(11309,48,54),(0x18e13,50,52),(0x580a1,51,53),(0x73bff,51,54),(0x17e68a,51,58),(0x58db3,52,52),(0x8cc17,52,53),(51531,52,54),(0x74e44,53,54),(0x6d541,53,55),(0x5b872,53,56),(0x6671c,53,58),(0x831b7,54,55),(0xa3afb,55,58),(0x4bc8c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79755,![1,3,1,0,1,3,1,-4,-1,-1,-1,-1,1]),(1061,![9,8,40,0,-27,-28,-5,-1,-5,-9,-22,30,40]),(23015,![1,-2,-3,0,2,0,-3,-2,-3,0,0,4,1]),(677,![7,6,-36,0,30,40,-8,-26,-20,-24,-4,-4,-6]),(368,![23,23,-29,0,15,-29,18,25,-15,1,-5,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t7616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7616

namespace W113Vega13.C00.N7617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1eb2b,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b024b3a3235193402280327141d28191e16141501af13]⟩,⟨2,0x33a50,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b02193a19393237323432330129042714161e0e3c0d029315]⟩,⟨2,97997,0x110101001112,[.raw 2 0x35ddf57 8 0x139020204012d02]⟩,⟨2,49634,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a360a340533052e052b021d0219021804110a030f15]⟩,⟨2,28318,0x110100211100,[.raw 2 0x35dfd5f 21 0x535052e0a2b0220041d0216020f140f0134020104]⟩,⟨2,0x1e0d3,0x1211011000011,[.raw 2 0x1d75ff5 26 0x193a19393237323432330129042714161e0e3c0d029315012b02]⟩,⟨2,0x1a6ac,0x1001010110102,[.raw 2 0x1f775df 8 0x12d020204013902]⟩,⟨2,34564,0x1001010111102,[.raw 2 0x1f7755f 10 0x12d0203020206013a02]⟩,⟨2,26488,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x29005,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,6241,0x1001210110100,[.raw 2 0x1f775df 19 0x538053505340531041d041802110a0f013902]⟩,⟨2,20247,0x1200101011001,[.raw 2 0x1fddd7d 10 0x1370201310223020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7617.length) := [(1376,0,0),(2848,0,1),(3152,0,2),(2741,0,3),(2591,0,4),(2642,0,5),(3765,0,6),(2813,0,7),(2221,0,8),(3009,0,9),(2111,0,10),(3228,0,11),(3896,0,12),(1403,1,1),(2884,1,2),(2788,1,3),(2462,1,4),(2773,1,5),(3562,1,6),(3167,1,7),(2800,1,8),(2923,1,9),(2743,1,10),(2422,1,11),(2960,1,12),(1174,2,2),(2831,2,3),(2616,2,4),(2940,2,5),(2351,2,6),(3142,2,7),(3399,2,8),(2661,2,9),(3502,2,10),(1914,2,11),(1691,2,12),(7820,2,39),(0x2cc38,2,54),(1423,3,3),(2768,3,4),(2822,3,5),(2772,3,6),(2821,3,7),(2827,3,8),(2823,3,9),(2792,3,10),(2797,3,11),(2827,3,12),(0x296ac,3,15),(76813,3,19),(0x71821,3,22),(67221,3,26),(97934,3,28),(59919,3,47),(0x1312ad,3,51),(0x10b69d,3,54),(0xe1756,3,55),(1595,4,4),(2462,4,5),(2087,4,6),(3061,4,7),(3363,4,8),(2795,4,9),(3685,4,10),(2716,4,11),(1968,4,12),(1485,5,5),(3131,5,6),(3112,5,7),(3238,5,8),(2832,5,9),(3235,5,10),(2174,5,11),(2159,5,12),(2044,6,6),(3226,6,7),(2412,6,8),(2896,6,9),(2271,6,10),(1599,6,11),(3393,6,12),(0x20a05,6,20),(0x7834e,6,22),(1026,7,7),(1982,7,8),(2758,7,9),(1763,7,10),(3465,7,11),(3929,7,12),(1398,8,8),(2667,8,9),(2721,8,10),(3358,8,11),(2539,8,12),(1376,9,9),(2654,9,10),(2732,9,11),(2981,9,12),(0x3e917,9,24),(1324,10,10),(3641,10,11),(2596,10,12),(1348,11,11),(2068,11,12),(1834,12,12),(35639,14,20),(67526,14,22),(8023,14,39),(6429,14,54),(0x26684,14,57),(0x4ac29,14,58),(0x400f2,20,53),(0x1a12d,22,24),(0x22a14,22,48),(0x312b7,22,49),(0x35a12,22,52),(0x32803,24,29),(0x1ada0,24,32),(0x73618,24,35),(21849,24,39),(0xa4223,24,46),(0xabfc7,24,52),(0x92fe6,24,54),(0x43f05,25,29),(0x3981d,25,46),(0x7c478,25,53),(13506,29,29),(65246,29,32),(5455,29,39),(92279,29,43),(0x56d83,29,51),(0x9a828,29,52),(0x74571,29,54),(0x96bda,29,57),(97170,32,43),(0x49063,32,46),(5208,32,54),(27108,32,58),(0x4fd64,33,35),(7289,33,39),(0xbc612,33,46),(0x310f5,33,51),(0x3a4ad,33,52),(0x72402,33,54),(0x23e71,33,57),(0x413c6,33,58),(0x19bf2,35,53),(0x5ef24,43,46),(0x4484d,45,53),(78852,46,48),(0x4a100,46,49),(0xa5190,46,53),(76694,46,55),(0x44fca,51,53),(0x2d34e,51,54),(0x7e843,52,53),(0x27cef,52,54),(15222,53,53),(0x3942a,53,54),(23939,53,56),(0xeb4b6,53,57),(17609,54,55),(12012,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(655,![8,24,4,0,21,26,-13,-40,-20,-9,-23,10,10]),(789,![2,17,7,0,-1,26,22,-5,10,-3,8,-40,-27]),(38003,![0,2,4,0,-3,-1,2,1,0,-2,-1,0,2]),(0x30878,![0,0,2,0,-2,-4,-1,3,1,1,1,1,1]),(201,![26,8,-30,0,-12,-1,-11,22,16,-3,23,-40,-28]),(2371,![4,0,-21,0,40,-19,-7,4,-7,5,6,-2,18]),(744,![23,13,-11,0,-24,-4,40,18,-19,7,-24,-17,38])]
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
theorem conclusion : AffineWireTree.Solves t7617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7617

namespace W113Vega13.C00.N7621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26c01,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,52756,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,74071,0x110020001111,[.raw 2 0x35fff55 12 0x13002030401390132013106]⟩,⟨2,0x322ca,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,39140,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3d0aa,0x210010000111,[.raw 2 0x3df7fd5 23 0x1300205390a360a3405330a2b021d0214021204111413]⟩,⟨2,30592,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0x27b90,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020137020304]⟩,⟨2,10149,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,16327,0x11010200111,[.raw 2 0x3d77fd5 29 0xf37053405320530052d052b0221021f021d0416141501360134012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7621.length) := [(3201,0,0),(5510,0,1),(6189,0,2),(5005,0,3),(5040,0,4),(5864,0,5),(7113,0,6),(6136,0,7),(5323,0,8),(7179,0,9),(6267,0,10),(5656,0,11),(4368,0,12),(3419,1,1),(4813,1,2),(6171,1,3),(7828,1,4),(5112,1,5),(5505,1,6),(4946,1,7),(6861,1,8),(5843,1,9),(5439,1,10),(6434,1,11),(8152,1,12),(0x277d5f,1,46),(0x807c4,1,58),(3269,2,2),(6592,2,3),(5000,2,4),(5827,2,5),(4843,2,6),(7131,2,7),(5707,2,8),(5320,2,9),(6118,2,10),(5780,2,11),(5615,2,12),(2694,3,3),(5162,3,4),(7289,3,5),(5581,3,6),(6495,3,7),(6361,3,8),(5164,3,9),(5844,3,10),(4872,3,11),(0x233bd,3,12),(0x9918e,3,22),(0x5f878,3,29),(0x8c15d,3,45),(0x11150c,3,46),(0x9bf0e,3,48),(50604,3,51),(0x107d86,3,52),(0x32a446,3,55),(3794,4,4),(6663,4,5),(6647,4,6),(4373,4,7),(6659,4,8),(5493,4,9),(5251,4,10),(5666,4,11),(6739,4,12),(2133,5,5),(4742,5,6),(6128,5,7),(6454,5,8),(5909,5,9),(6109,5,10),(6673,5,11),(8322,5,12),(2372,6,6),(6846,6,7),(6246,6,8),(6582,6,9),(5380,6,10),(6025,6,11),(5902,6,12),(3016,7,7),(4744,7,8),(6127,7,9),(6635,7,10),(6069,7,11),(5064,7,12),(2947,8,8),(5218,8,9),(5638,8,10),(6197,8,11),(6910,8,12),(2588,9,9),(6046,9,10),(6013,9,11),(5245,9,12),(2960,10,10),(5765,10,11),(4931,10,12),(2644,11,11),(4761,11,12),(2262,12,12),(0x741e9,12,43),(0x1a3d75,12,58),(7253,20,43),(40495,22,29),(30103,22,43),(0x4000f,22,49),(47855,22,51),(0x41baf,22,54),(63435,22,57),(0x58531,22,58),(3615,24,39),(62963,24,46),(43415,24,52),(0x5f60b,26,51),(28301,29,29),(0x2ae08,29,33),(0x28dda,29,35),(14731,29,39),(0x45d02,29,46),(0x225d8,29,52),(0x37766,29,55),(0x26aab,29,56),(0x3c483,29,57),(0x80d80,29,58),(313,33,39),(0xcec8e,33,49),(0x69b49,33,51),(0x3ac4f,33,52),(0x39cb6,33,54),(0x759fc,33,57),(73105,33,58),(0x219d7b,36,51),(0x254160,36,52),(16940,36,55),(0x1601a5,36,57),(29050,36,58),(21882,39,46),(32813,39,55),(0x1b9ad,43,46),(0x425cb,45,52),(0x36952,46,55),(47690,46,56),(0x212a02,46,58),(0xaac3f,48,49),(78523,48,51),(0x11e4a3,48,54),(92494,48,57),(0x32c1f,48,58),(0x2f6d0,49,50),(0x1ec02b,49,55),(0x126045,50,54),(24243,50,58),(0xca755,51,51),(0x25041c,51,52),(0x4cd37,52,53),(0x22dd74,52,55),(0x7c0c6,52,57),(33323,52,58),(0x28b8e,54,56),(0x50891,55,56),(98485,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3746,![2,-2,-2,0,2,-4,-3,4,3,0,-1,-1,2]),(351,![16,-21,-16,-5,16,-40,-33,37,27,4,-5,-9,21]),(87,![16,10,-15,-28,-5,18,2,20,4,-40,-9,-21,-24]),(525,![33,-37,13,-1,-40,-14,8,24,-30,21,17,7,-36]),(80499,![2,-2,-1,-2,0,-2,0,4,1,-2,0,-2,-1]),(511,![24,-19,-6,-16,-5,-18,4,40,10,-20,-4,-25,-7]),(1316,![15,0,-12,11,11,3,-40,8,-6,8,-17,11,-15]),(988,![20,-16,-6,26,3,-28,1,-3,-14,-14,8,24,40]),(2100,![24,23,-40,-33,31,-16,24,-18,2,17,-11,6,3])]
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
theorem conclusion : AffineWireTree.Solves t7621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7621

namespace W113Vega13.C00.N7624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xf6af07a0e54f2df24e67f1a,0x120101010001,[.raw 2 0x37dddfd 10 0x13c020137020c020306]⟩,⟨2,0x1e1b4e14df69c7bcf66e6da,0x110101010002,[.raw 2 0x35dddff 10 0x13c02013a0203020206]⟩,⟨2,0x70f38b695ed72b09ec22582,0x110101011002,[.raw 2 0x35ddd7f 10 0x13c020304013a020204]⟩,⟨2,0x7fc6e7d38e1f79eb2bc5e5a,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0203020206013c02]⟩,⟨2,0x3bf6d74f805110d00fc0a6,0x110101011102,[.raw 2 0x35ddd5f 23 0xf3c053b0f380a350534052e0621021f02162313013a02]⟩,⟨2,0x18f5f9a3ceb6c276372ab24,0x1001010101012,[.raw 2 0x1f77777 10 0x13a020304013c020204]⟩,⟨2,0x4ce842128a0d87026ba5d78,0x1001010100012,[.raw 2 0x1f777f7 23 0x13a020f3c053b0f380a350534052e0621021f02162313]⟩,⟨2,0x8d5c3d6821cca2fc10fcf3a,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02193a1e3605340533192c0128160e550f]⟩,⟨2,0x16f7b7f19ea9545c1ec83ec,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b023c3c053a3c37733601aa340229161e161d161942161615029817]⟩,⟨2,0x3edb46200e8a77fd7abb4a0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0xb3af26516eb447b9df73184,0x210010000111,[.raw 2 0x3df7fd5 31 0x130020a3c0f3a193914360533052e052d0f2b0127061d02180c120c114b1b]⟩,⟨2,0x31620b1dc34f4dc5e6a7620,0x110020000111,[.raw 2 0x35fffd5 25 0x130021e390a360a3101270a240420061d04190a1812174b15]⟩,⟨2,0x59a9a6c16fd2266bf44568,0x110101210100,[.raw 2 0x35ddddf 25 0x53c05370531052f052b04200219021502110f13013a020304]⟩,⟨2,0xea5381ce4f461eaab9fb8,0x1021010100110,[.raw 2 0x1f777d7 10 0x137020c04013c020304]⟩,⟨2,0x412afafae45eb10fa057142,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x5283ce107ea3c14ebe21b06,0x1001120111000,[.raw 2 0x1f5f57f 27 0x53c0a3a0a3905360533052e0a24021d08180a0314150130020604]⟩,⟨2,0x10f932c00517f78d8e771b4,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0x2f58a4e6dc9bef153907c3c,0x1211011000011,[.raw 2 0x1d75ff5 19 0x193a1e3605340533192c0128160e550f012b02]⟩,⟨2,0x1245c420404096a3d53eca2,0x11010200111,[.raw 2 0x3d77fd5 35 0xf3c0a3a05382d3705340f320f30052b0221041f021c041a0816371b01360134012b06]⟩,⟨2,0x6360a7622acd9632716cca,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7624.length) := [(0x382d7f393cd2a3777a09816c,3,22),(0x5e45faee881fffe34a6be8c,3,40),(0x10a300e7942b0a9684e59cb6,13,56),(0x1241dce4d21b0a4b48f1e596,13,58),(0x73812468f3077ab5090fd24,14,14),(0x3585b82c0e50c03ab0112e8,14,33),(0xfff09d1964a47309be632a4,14,48),(0x51ddedd452477b4329d160a,14,54),(0x39a36953bd27a8b3cff1f54,16,59),(0x8a0681d82325471989179e0,17,17),(0x94ed00e21b8ab34f91ae1b0,17,35),(0x5fb856acbbf2388b3c243a0,17,43),(0x26d307daf8494420bc10d44,17,55),(0x16b2faeaf8884dfa88f53e2,18,59),(0x39c5d1c6d2efedb8986c996,19,54),(0xda9484ff50fe049a0fc224,20,39),(0xf0920dd5a26eec532113b22,21,52),(0x4f9d886db92c02cfd67858,22,39),(0x1001271c3a97a08525fc05aa,22,48),(0x923b2227f028c86bf18cb8,23,54),(0x603b4fc2407f45a6f89b15c,24,25),(0x453dbe700dbd606925df5f0,24,29),(0x27b7fac9a4e1567c04fcae8,24,30),(0xe5938b8f0b104b31c5c5480,24,36),(0x36663eb16db3db2fe6ff66,24,40),(0x8181c988405c63f06300fa6,24,49),(0xdd4cfcbe08b0abf4725edce,24,54),(0x1152cb22642df2fec63bda58,24,55),(0xc16f2e00042e8b132e663c4,24,57),(0x10fcd50cf1d96fe081d3e69a,24,60),(0x95ed9f8c1f3b1dc848df970,25,29),(0x13a76595b3275f45a64ff066,26,43),(0x27f3d22f756adbb3f75ae720,26,58),(0x59db2f3cbac4e547e23a928,29,29),(0x2a8309d78755329a7e3d8f4,29,36),(0x135e1924ce0907c4bc765aca,29,49),(0x1995556328c8aed8b6dfe544,29,60),(0x7888e1dea07aa8141d59086,31,48),(0x11cd80301b8258340df55048,31,49),(0x525a7ce79a0a806dac90c4a,31,51),(0xfe79b73b4a56e1f1dac8676,31,53),(0x167fe6161999d09d949cbf38,31,57),(0xe0ef9c5b928e2afa4fba0,31,59),(0xb6b039cf3759d52efd552b4,32,43),(0x269ff824bb067f27a30e80a,32,46),(0x6d1324a10293d130deb49d0,32,56),(0xccba2e15a0b2ea8def1954,33,39),(0x1a9946be459d5246fc08da32,33,49),(0x43fe56370b92655334ee84,33,51),(0x14a4a20657f7d6cc81bc6e0e,33,54),(0x1e797cd40bae47fc060f51e4,33,57),(0x23e9ea9bcd24165841ceb78,36,38),(0x4883872e445fac4d3c5cf7,38,46),(0x4c7a75def44cf12259acd40,38,58),(0xbdf134ad46204d20f3619,39,52),(0x575f98b73e9b5dd0dddc6df,39,55),(0x32d94dd2ed78dd7d8dfef76,39,59),(0xa3be6f0addabb17b0a6c1,40,48),(0x103e27a00bb3be60d5b9086,40,59),(0xed9e967a63f436e5bcf59f,40,60),(0x15a1fd518f938fe9e93506b,42,54),(0x1e96561b3e26365ea6eac2af,43,55),(0xb66708ded8cf59c95460cff,46,46),(0x1da75dbe8c2ef60bda6a2dae,47,51),(0xcf2e2f4416561c386806780,47,54),(0x46a38bc1bfed2f0a677ee147,47,57),(0x1496bd691af0c13cfdc4733a,50,54),(0x788ddacb59bf42101ce14c2,50,57),(0x65f91d45dc5eaaa054fe293b,52,55),(0x18146f59ad26dfafc7161a2d,54,56),(0x973dcffa1fe082501626eac,56,57),(0xfa708d95f71c851059db475,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7624

namespace W113Vega13.C00.N7625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3f93b,0x1001010201110,[.raw 2 0x1f77f57 31 0x13c021e3419326e30552f732e1e2d012901aa243820181d2c1c4419029819]⟩,⟨2,38026,0x110020001111,[.raw 2 0x35fff55 12 0x13002030401390132013106]⟩,⟨2,0x266b7,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,12974,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x19aff,0x210010000111,[.raw 2 0x3df7fd5 31 0x13002053a143919360a340533052e0a2d142b0127081d02180c120a114b1b]⟩,⟨2,79725,0x110020000111,[.raw 2 0x35fffd5 25 0x130021e390a360a3101270a240420061d04190a1812174b15]⟩,⟨2,0x2f979,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,41336,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,44626,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,65383,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7625.length) := [(11813,0,0),(23635,0,1),(22969,0,2),(23184,0,3),(22649,0,4),(22711,0,5),(22818,0,6),(22944,0,7),(23896,0,8),(23038,0,9),(23270,0,10),(22717,0,11),(23800,0,12),(11820,1,1),(22896,1,2),(23179,1,3),(22682,1,4),(22750,1,5),(22795,1,6),(22929,1,7),(23801,1,8),(23079,1,9),(23297,1,10),(22698,1,11),(23793,1,12),(11510,2,2),(23143,2,3),(23289,2,4),(23298,2,5),(23109,2,6),(23033,2,7),(22786,2,8),(23128,2,9),(23165,2,10),(23198,2,11),(22955,2,12),(0x11e3f3,2,49),(11555,3,3),(22902,3,4),(22983,3,5),(23066,3,6),(23152,3,7),(23411,3,8),(23057,3,9),(23102,3,10),(23019,3,11),(23340,3,12),(0x158d6f,3,47),(0x3b41e5,3,52),(11720,4,4),(23325,4,5),(23427,4,6),(23294,4,7),(22475,4,8),(23123,4,9),(22843,4,10),(23472,4,11),(22340,4,12),(11626,5,5),(23351,5,6),(23267,5,7),(22768,5,8),(23104,5,9),(22937,5,10),(23368,5,11),(22611,5,12),(11606,6,6),(23090,6,7),(22518,6,8),(23144,6,9),(23018,6,10),(23303,6,11),(22662,6,12),(11496,7,7),(22855,7,8),(23139,7,9),(23162,7,10),(23189,7,11),(23034,7,12),(12006,8,8),(23022,8,9),(23412,8,10),(22423,8,11),(24343,8,12),(11530,9,9),(23052,9,10),(23139,9,11),(22983,9,12),(11513,10,10),(22925,10,11),(23352,10,12),(11697,11,11),(22463,11,12),(12176,12,12),(50137,14,47),(68759,14,49),(22400,18,59),(0x30d6e,20,49),(5510,22,49),(65703,24,24),(0x22353,24,29),(48018,24,36),(0x2318d,24,43),(0x66e08,24,46),(21705,24,47),(0x3826a,24,48),(0x4f4e8,24,51),(0x79d78,24,53),(0xb1817,24,54),(0x7fe90,24,58),(0x33192,29,29),(0x2bb2e,29,36),(24826,29,38),(3937,29,40),(0x47d98,29,43),(0x55bac,29,46),(0x3a4e8,29,47),(0x27446,29,49),(0x209f3f,29,52),(0xbaf49,29,54),(0x2a606,29,56),(0x38881,29,57),(0x7e684,30,59),(0x74c55,31,46),(90568,31,52),(0x4c1c0,31,59),(0xbd9a8,32,46),(0x81b08,33,47),(0xf71f1,33,49),(0xa5d57,33,51),(0x7a041,33,57),(0x1e62eb,35,59),(0x93dc4,36,52),(0x7a6e9,36,59),(17312,40,59),(0x7bafb,43,53),(0x25906,46,48),(0x1948a,46,49),(0x176a88,46,51),(0x19e88a,46,52),(0x19536,46,53),(49382,46,57),(0x1d0c82,46,59),(0x68a3f,47,51),(0x56c29,47,53),(0x7bbf3,47,56),(0x7e5fc,47,57),(0x11cf30,47,59),(0x1aa3ec,48,51),(0x1f83eb,48,54),(0x33fc8,48,57),(0x364346,49,52),(0x10b938,49,55),(50909,49,56),(0x507ba,49,60),(0x41c22,51,55),(4286,51,59),(0x21064d,52,52),(0x2d38ac,52,53),(0xbd9ad,52,57),(0xc9e47,52,59),(0x7714b,53,56),(0xd7ad8,54,55),(0x16bf12,54,59),(0x8e41d,54,60),(99565,58,59),(5734,58,60),(94981,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65829,![1,-2,-3,4,0,-1,1,4,1,-1,3,-2,-3]),(375,![25,24,-7,8,-23,-15,-16,-5,37,-3,9,-21,40]),(77346,![4,-2,0,1,1,-1,-2,0,0,-2,-2,2,-1]),(450,![8,-6,-39,25,29,28,-29,-40,-38,7,33,-8,23])]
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
theorem conclusion : AffineWireTree.Solves t7625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7625

namespace W113Vega13.C00.N7627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x27fda01834044503a85dc0,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0203020206013c02]⟩,⟨2,0x283ab319e013ebce130022,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02193a1e3605340533192c0128160e550f]⟩,⟨2,0x91825bf4658efc8a7b950,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053c373b05373c360a34022802162a157311]⟩,⟨2,0x1ed00e3a50592a1dde72a,0x110101010002,[.raw 2 0x35dddff 10 0x13c02013a0203020206]⟩,⟨2,0x1ebf5775f2121d5f24157c,0x110101011002,[.raw 2 0x35ddd7f 10 0x13c020304013a020204]⟩,⟨2,0x4c3b88b65e4a510ff36cd8,0x120101010001,[.raw 2 0x37dddfd 10 0x13c020137020c020306]⟩,⟨2,0x88070400229e06f1c7370,0x110020001111,[.raw 2 0x35fff55 12 0x13002030401390132013106]⟩,⟨2,0x18de9779888aba037f5b32,0x1120111100,[.raw 2 0x3f5f55f 33 0x2d3b0a39053805370533053001260e210820041f041d2018461901360134013006]⟩,⟨2,0x15e302a24db5c19b93f514,0x1001120111000,[.raw 2 0x1f5f57f 30 0xf3c4b3b053955360f340a330a2e052d0228401814030196170130020604]⟩,⟨2,0xe8b8a7c7a7dd73275d4fe,0x1001010101012,[.raw 2 0x1f77777 10 0x13a020304013c020204]⟩,⟨2,0x29ee2c928d39754c8e723e,0x210010000111,[.raw 2 0x3df7fd5 32 0x13002323c01963b323901af361933192e192d032802270a181e12781102f719]⟩,⟨2,0x3a511c10eb20ab0940be0,0x110021000111,[.raw 2 0x35fdfd5 30 0x1300206040f3c4b3b053955360f340a330a2e052d022840181403019617]⟩,⟨2,0x46335cafde571decbb460,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x9ba2445981049a0b8f5fe,0x1021010101110,[.raw 2 0x1f77757 10 0x137020c020306013c02]⟩,⟨2,0x257b7bfae6530cb1843b16,0x1001010100012,[.raw 2 0x1f777f7 23 0x13a020a3c053805350534052e06210218020e0a031413]⟩,⟨2,0x276929caaf4dd5aabd60d8,0x1110021000011,[.raw 2 0x15fdff5 33 0x13601340130062d3b0a39053805370533053001260e210820041f041d20184619]⟩,⟨2,0x61c70be856bc4b802a23a,0x1011010200011,[.raw 2 0x1d77ff5 34 0x233c693a3c3723360a350a3405331e2f052e0128041d1a160214018c1b012b020604]⟩,⟨2,0x10fa555621c935e54b1f6a,0x110101210100,[.raw 2 0x35ddddf 25 0x53c05370531052f052b04200219021502110f13013a020304]⟩,⟨2,0x7f6e4e1f0fdbc73f602c2,0x120101011001,[.raw 2 0x37ddd7d 10 0x13c0203040137020c04]⟩,⟨2,0x15ee0e2f881285b0a44ffc,0x1211011000011,[.raw 2 0x1d75ff5 19 0x193a1e3605340533192c0128160e550f012b02]⟩,⟨2,0x15cc4d84709b0ec00ed62,0x1011011200011,[.raw 2 0x1d75ff5 21 0x53c373b05373c360a34022802162a157311012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7627.length) := [(0x6c1921468ac18cad1bf990,3,22),(0x15d068f0bc83a274b2e3dc,3,40),(0x17aff79bf3c912b88026e4,12,39),(0x15a7dc876eedbbdfce1d6e,13,56),(0x128d4d16f4ab1d639112e2,13,58),(0x2bee45d6cf04ab26ae3af4,14,14),(0xbd7efd3cebbae6f76ec10,14,31),(0x127f4bb6b0afee40997be,14,39),(0x70023363c5e9fb78f488a0,14,48),(0x3d87bbf46f1f5156684fba,14,52),(0x7aa40d5f34b117e742570a,14,54),(0x332f23c3186d6ad27d34a8,17,17),(0x30d3e6989350e4c29d2b3c,17,35),(0x3539e6e802f05d50c2cf5c,17,47),(0x2d1f10b95f098feee09708,18,53),(0x310f6d70724674d7cce7fa,18,54),(0x27fbc806c4ee676d2e532c,20,24),(0x2bc1102fbd3d7f964671c,20,39),(0x539ffc0b0d8c32c83aa90,20,49),(0x226d57b026d2a35abec30,21,39),(0x1ce58ac0055849683ddc02,21,52),(0x31a56be39844ca3e4295da,21,59),(0x983e1c9f270c8bdd77464,22,46),(0x1aa8db6637d0e8ce39c5e6,22,48),(0x1d47eed0d2e3d979f32248,22,52),(0x2516153ba831406b0d9ae2,23,54),(0x41e53b75c8663c4a9ba6a8,23,57),(0x33fa6c883788803a4c572c,24,24),(0x165c756d39bd5a447d3878,24,25),(0x4fa7f0475ae88726565890,24,36),(0x248fb979095211a97a213a,24,49),(0x29c81ccba242b2746a98ee,24,53),(0xd55132208f712600b44948,24,54),(0x8e1b926d113178672aa956,24,55),(0x580c0910dfc77c42055b3e,24,59),(0xc94de9026617954023a61c,24,60),(0x3b418afced00a10cfa7e60,25,29),(0x19179701c6e2b0b758b6e8,25,56),(0x4b05a504f997c0562c361e,26,43),(0x187d4168661d8ee2c50722,26,45),(0xd5fc19d8edc3d7a34b1d96,26,58),(0x2196798342d13f1bb2e8be,26,59),(0x44405631fdbd181b06b094,27,54),(0x190c5e0e329325bb910c50,29,29),(0x7afc2c0ecae3798a2cc81a,29,49),(0x2c7e2062edee9ee75c47f8,29,54),(0x32ff1b673dd8e4702bc4f4,29,59),(0xddfe005bfdaa4183881332,29,60),(0x42e33d145729189877b94,31,31),(0x8a9ba7a505c4e074c717c,31,33),(0x1bd9930777b8c98f126d44,31,48),(0x94e042870b33b52dccd5b6,31,53),(0xa3a82b1b8d9dbbed479ca,31,55),(0x4e540a76ce8373b19ea62a,32,46),(0x3337a95d6e6fdafeaa370,33,39),(0xbef2f14f6337a32388f0c8,33,49),(0x3d8fce879a2e29605aaf94,33,54),(0x9a56ac13e13976890c77ba,33,57),(0x55feabab2df5272250b14,36,38),(0x1dfae07e9f9246d7fbbc98,38,59),(0x6d2188ca7a942066e36b7,39,46),(0x108ce766f9ea9901577c8a,39,55),(0x7c3d53f15a60e7780ed61,40,48),(0xf32ebcf482a2fa53c390,40,51),(0x134a54b614879d578b74c,40,54),(0x43c75b4db9200501cec28,40,60),(0x1a4060dac81e776b4d148a,45,45),(0x5fe92e42b250ba3e580312,46,53),(0x22ee7e689889d66c08bf8,47,51),(0x1c059051bcacbe5c3226552,47,57),(0x1e463b424146067b20b7718,52,55)]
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
theorem conclusion : AffineWireTree.Solves t7627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7627

namespace W113Vega13.C00.N7628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5feca2148a96b6044872032c,0x1001010101120,[.raw 2 0x1f7775f 23 0x13c02053b05360530052f0a2402210220041d02191413]⟩,⟨2,0x2728af0533ddbf13398551da,0x110101010021,[.raw 2 0x35dddfd 23 0x53b05360530052f0a2402210220041d02191413013c02]⟩,⟨2,0x3d0513e7209658dccd07bf9a,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02193a1e3605340533192c0128160e550f]⟩,⟨2,0x1351cf23ac612b06de0ee4b0,0x210010000111,[.raw 2 0x3df7fd5 34 0x1300201963b4b390196361933322f192e192b032802270a1d0a181e126e1102f71b]⟩,⟨2,0x1092add72ba1f69f6de091a,0x201010101110,[.raw 2 0x3f77757 10 0x13c012c012b06012f02]⟩,⟨2,0x1ebaf36149656394ba23952c,0x1001120111000,[.raw 2 0x1f5f57f 31 0x323b0f392d3605340a330f2f0a2e01280a24021d281814035f190130020604]⟩,⟨2,0x4069e4062bb23065331c16a,0x110021000111,[.raw 2 0x35fdfd5 31 0x130020604323b0f392d3605340a330f2f0a2e01280a24021d281814035f19]⟩,⟨2,0x19a2f683fc7dd193c89b1238,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x1444c152f0b23e05a205d9b4,0x1211011000011,[.raw 2 0x1d75ff5 19 0x193a1e3605340533192c0128160e550f012b02]⟩,⟨2,0x93866fd98678fcf913fa896,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0xc58970785ad6cd6ed6c8c58,0x1110021000011,[.raw 2 0x15fdff5 33 0x13601340130062d3b0a39053805370533053001260e210820041f041d20184619]⟩,⟨2,0x9fac35cb8290d0e7c56fb54,0x11010200111,[.raw 2 0x3d77fd5 25 0x53b0a37052e0a2d0421021b02160215141101360134012b06]⟩,⟨2,0x269f47969308389c2c425c76,0x110101210001,[.raw 2 0x35dddfd 33 0x2893b01f02f322d032a0229032832210188200a190a160a130a0f02ed19013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7628.length) := [(0x104f412f7beb3a94e0dae3dc,3,40),(0x4c3fe1159bed3539f3bc7e92,13,47),(0x107c5025090f9409473eee10,14,31),(0x944c936089c0bab2ab488004,14,48),(0x141d4e3dd2da934b128bca26,14,51),(0x6329e79df45f7b393a7d861a,14,52),(0xb9d4a4c0519bdfe5a549db2a,14,54),(0x1bbd46b94a8d53642ec08c62,14,59),(0x20960c75595458a8e8a5594,15,47),(0x22cad83adb07cc0aff916036,16,53),(0x1cb1fba8e5f37af37f29ca8,17,17),(0x2fd5119018736d91c62e1d26,17,43),(0x29dcdf129a817d8d59ba40b4,17,54),(0x2d3e847e67bd3c6a990ccc9e,18,53),(0x1540c169ab488be097a8a5ac,19,57),(0x56b1de88085dbd4e4658ad0,20,24),(0x41b6b5f00fe39ab27f3a0cec,20,49),(0x19941f3c0865285ad5a4c1c,20,57),(0x3abf0a29d7664a80ca203554,21,46),(0x2d65a29c75dd95c56696ca6c,21,52),(0x7dc8824923e76f86f042424,22,51),(0x39eee04185c1affd1f466c9e,22,52),(0x303d4b39fc84b02dd6b56814,22,57),(0x728174a4a5f7ad1c280de16,22,58),(0x1e346eb82634c4de2c7aeac4,22,59),(0x2170fb8824021e6dc4fb8d94,22,60),(0x14768492218cea295dfc9a52,23,54),(0xd59678d6188b4bb63896ae8,23,57),(0x36047ac7d95d6276ef6a9b60,24,32),(0x6b1a3dd4b6379b4fd9ee92e8,24,36),(0x7578bdef341cf164d2cdf04,24,41),(0x573dae90cf4e86718d8f7c4,24,46),(0xd0812a86d7256ebfc277664,24,49),(0x4c2cc7c6dafaa0b6771dcde6,24,53),(0xb90f1936d0862e505452372a,24,54),(0x7905939b58085867bea9e5a2,24,59),(0x160a3cca7d75a3ca742195a0,25,29),(0x300f7855f56cfc72b0a83434,25,56),(0x45e5cf26a31ed40a60c61ca,26,43),(0x3124f37832bedc3a97bdd894,26,45),(0xe3aa0f99672f181599373ae,26,54),(0x1a75992f7c8378dc4243f7f2,26,57),(0x2fdc2b402cf05e01097b6946,26,58),(0x862b5fdb682577e6933f892,27,47),(0xace2730f1d17620a2fd94c2,27,52),(0x53df645f24a5e6557bfcd23c,29,29),(0xdac54240d734e180bf6c8b20,29,47),(0x13520753ad2d19e2e8d17165a,29,49),(0x9e21171704dd122e1919ce08,29,52),(0x9d6f716e75a3092528274672,29,57),(0x11f16f3a4d09064b441138ac,31,31),(0x94f57bcf61a3b0e51f53ca4,31,33),(0x12f5538c9304b3330210c77e,31,48),(0x8a31f9522a44d7b58eca8fcc,31,53),(0x1b158d30988fbba4d55310d0,32,32),(0x6d91e05f73aa78a67e04b4a6,32,46),(0x5bfaa8c50949af13693e746e,33,47),(0x56f332993f328ca1fb2fff24,33,48),(0x16ce87a178097417dbcc592e,33,49),(0x9c5181c3770d3f2699d166f2,33,52),(0x580fd72f99d365ff1d8b2438,33,54),(0xadfc40dd107503b8815b8ca,36,38),(0x271c0217e25a713d082aa30,38,46),(0x3975c26a35ac60d3fa3ae31,38,47),(0x1a2aa01390afdca0a40cfb72,38,52),(0x31e67e8172c11206cfef635,38,59),(0xad5097ee992a1023721712,39,52),(0x17f3ef5166e0ec6e9540a7c,39,55),(0x42688b376eb1dcf21d60584,39,60),(0x4f93eca7fad0dd0462982db,40,47),(0x7c869aaea48430f6ac782f0,40,48),(0x219889c44024f208fb7d097,40,51),(0xc8049142325bb4bf86a9b9,40,53),(0x44bc151a5f06565ac219623,41,56),(0x6b10a30cca668c4c03bfa92c,43,56),(0x68c7b0001049488aefc3b2b9,45,45),(0x127f9583f0029a068b61aceb,46,53),(0x19da273a79a98edad111e4ab,47,56),(0x9961631288b6586e5b6c8c3,54,56)]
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
theorem conclusion : AffineWireTree.Solves t7628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7628

namespace W113Vega13.C00.N7629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e19c,0x110101001112,[.raw 2 0x35ddf57 10 0x1390206020306012d02]⟩,⟨2,0x2723e,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300205370f360f3405330a2b021d0218021204110a031415]⟩,⟨2,0x18790,0x110101000112,[.raw 2 0x35ddfd7 10 0x139020604012d020304]⟩,⟨2,44589,0x110020000111,[.raw 2 0x35fffd5 21 0x1300205360a3405310220021d0219041814030a11]⟩,⟨2,21999,0x110020001111,[.raw 2 0x35fff55 21 0x13002030405360a3405310220021d021904180a0f]⟩,⟨2,20742,0x110100211100,[.raw 2 0x35dfd5f 21 0x535052e0a2b0220041d0216020f140f0134020104]⟩,⟨2,0x2350d,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b02553655345533012a01270a1f0a160a12220e1e0d01f515]⟩,⟨2,84509,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,97943,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390206020306]⟩,⟨2,75148,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040139020604]⟩,⟨2,15529,0x1011011200011,[.raw 2 0x1d75ff5 21 0x53705360a34052f021e021d021904160f11012b02]⟩,⟨2,36631,0x1011010200011,[.raw 2 0x1d77ff5 18 0x139013701360134012d02030c012b020604]⟩,⟨2,4782,0x110100210100,[.raw 2 0x35dfddf 14 0x137012f012b0601340203020106]⟩,⟨2,27394,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020137020304]⟩,⟨2,42230,0x1120101011001,[.raw 2 0x17ddd7d 8 0x12f020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7629.length) := [(804,0,0),(1533,0,1),(2708,0,2),(2294,0,3),(2033,0,4),(2619,0,5),(2992,0,6),(1803,0,7),(2661,0,8),(3120,0,9),(1579,0,10),(2579,0,11),(1591,0,12),(1152,1,1),(2867,1,2),(2297,1,3),(2882,1,4),(2948,1,5),(1453,1,6),(830,1,7),(1850,1,8),(2385,1,9),(1332,1,10),(3454,1,11),(1842,1,12),(0x15fe1f,1,53),(915,2,2),(2227,2,3),(2690,2,4),(1719,2,5),(885,2,6),(2511,2,7),(1783,2,8),(1959,2,9),(2476,2,10),(2266,2,11),(3021,2,12),(0x942c9,2,54),(0x12e62a,2,55),(1091,3,3),(2226,3,4),(2234,3,5),(2195,3,6),(2236,3,7),(2211,3,8),(2243,3,9),(2220,3,10),(2198,3,11),(2272,3,12),(0x7f4be,3,27),(0x18c05,3,29),(83217,3,38),(0x91499,3,45),(0x2244d5,3,51),(0x5eda2,3,53),(0x8683f,3,55),(0x70c84,3,56),(1668,4,4),(2783,4,5),(1636,4,6),(909,4,7),(1535,4,8),(2981,4,9),(1371,4,10),(2673,4,11),(2717,4,12),(1434,5,5),(2378,5,6),(1770,5,7),(1382,5,8),(2132,5,9),(2335,5,10),(1705,5,11),(3030,5,12),(1517,6,6),(3710,6,7),(2768,6,8),(349,6,9),(4087,6,10),(793,6,11),(1394,6,12),(48888,6,29),(1749,7,7),(3950,7,8),(1986,7,9),(2867,7,10),(1625,7,11),(996,7,12),(1674,8,8),(754,8,9),(3813,8,10),(933,8,11),(1894,8,12),(1333,9,9),(1494,9,10),(3298,9,11),(2208,9,12),(1507,10,10),(1242,10,11),(1321,10,12),(1651,11,11),(3595,11,12),(644,12,12),(67325,13,52),(90324,14,36),(64704,14,55),(0x41ebd,14,57),(0x2faf6,17,54),(85694,22,24),(41162,22,51),(82892,22,54),(41867,24,29),(0x4b795,24,32),(10357,24,33),(0x43d9f,24,35),(0x6fc21,24,46),(0x5324b,24,52),(55839,24,54),(0x41bd0,24,55),(61958,25,29),(6578,25,46),(8008,25,52),(0x1fc23,29,29),(76856,29,32),(49004,29,43),(0x64d21,29,44),(0x51e08,29,49),(0x8caff,29,52),(0x3f03f,31,55),(0x25e21,32,46),(0x41c4c,32,52),(91211,32,55),(1515,33,39),(0xa0302,33,46),(88605,33,49),(0x4e94d,33,51),(0x7d0fc,33,54),(0x4f147,36,53),(53535,38,57),(21982,39,55),(0x53116,43,46),(0x56e29,43,52),(0x353fa,43,53),(0x21c80,43,55),(0x3e2a2,46,53),(3111,46,55),(0x8397a,48,55),(0x6e753,49,55),(0x88c7c,49,57),(0x307aa,50,54),(0x7020b,51,52),(0x141bee,51,53),(0x190c0b,52,53),(0x5fe22,52,55),(0x1c99e9,53,54),(0xf3ef9,54,56),(0x3a819,54,57),(0x1a092,55,56),(0x5d1a1,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(262,![1,23,-2,0,23,19,-35,-38,-40,9,-24,32,15]),(537,![19,-4,-34,0,30,30,-40,-11,-33,-19,6,3,-10]),(361,![40,-13,7,0,-37,-31,1,37,-23,-36,5,25,-37]),(2052,![0,1,22,0,-39,-40,11,24,15,-1,-1,19,-2]),(412,![13,-15,-27,0,-25,20,40,16,-3,-38,28,-19,-22]),(481,![40,26,-30,0,1,-27,-18,30,-29,3,14,-18,40]),(42790,![2,1,0,0,0,-4,1,4,2,-3,2,-3,-2]),(441,![40,-5,-24,0,-1,-11,-21,20,-39,21,-12,9,2])]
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
theorem conclusion : AffineWireTree.Solves t7629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7629

namespace W113Vega13.C00.N7631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x529765b42c4368cfe,0x1001010121100,[.raw 2 0x1f7775f 21 0x1390203040538052f052b0221021f041d02190f0f]⟩,⟨2,0x58c64d9f99420f228,0x1001010120100,[.raw 2 0x1f777df 23 0x139020538053605340533052b0621021d02170a030f13]⟩,⟨2,0x1d132a80b02118eda,0x210010001111,[.raw 2 0x3df7f55 33 0x130020304053914380f36283405330a31052f192b0e1d041802131211020d371b]⟩,⟨2,0x3c39a48a1f6d34878,0x110101020011,[.raw 2 0x35ddff5 21 0x538052f052b0221021f041d02190f0f0139020304]⟩,⟨2,0x29027d4a7263270,0x110101021011,[.raw 2 0x35ddf75 23 0x538053605340533052b0621021d02170a030f13013902]⟩,⟨2,0x1d1759be4c41075e4,0x110121000011,[.raw 2 0x35ddff5 29 0xa3805360f3405330a31052f0a2b0a1f061d021902171e170139020304]⟩,⟨2,0x3da3bbf331a7940ee,0x110021001111,[.raw 2 0x35fdf55 29 0x13002060203060a3805360f3405330531052f0a2b061d02190c181915]⟩,⟨2,0x26323be60c15fad7c,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b023238553655346e330227141f0a1d0a170a161e124a0e280d02f219]⟩,⟨2,0x7f22c354a4322a9a,0x1001020110100,[.raw 2 0x1f7f5df 23 0x139020538053605340533052b061f021d02170a030f13]⟩,⟨2,0x4e3b1eda38c7bb82,0x1001020111100,[.raw 2 0x1f7f55f 29 0x1390203040a3805360f3405330a31052f0a2b0a1f061d021902171e17]⟩,⟨2,0x33920b22cb9b95aee,0x1201101110000,[.raw 2 0x1f5d5ff 33 0x53914380f36283405330a31052f192b0e1d041802131211020d371b0130020304]⟩,⟨2,0x5ecb7fb278077244,0x1201101111000,[.raw 2 0x1f5d57f 33 0x2338463650342333462b012801271c1d0a190e180a123411018c0301be1b013002]⟩,⟨2,0x1af184182c23c4572,0x100101211100,[.raw 2 0x37ddd5f 17 0x12b0206041e381e331e3201291616550b]⟩,⟨2,0x1482e79302ad511ec,0x1010010201110,[.raw 2 0x1df7f57 31 0x13802030202065034192d01822b012a0a202a1d0a1c141b1419141201b415]⟩,⟨2,0x6a3dc0eca1d992b0,0x1011010200011,[.raw 2 0x1d77ff5 17 0x1e381e331e3201291616550b012b020604]⟩,⟨2,0x1242b296e53f66d06,0x21010101110,[.raw 2 0x3f77757 8 0x137020304012f02]⟩,⟨2,0x270536502272cb504,0x11010200111,[.raw 2 0x3d77fd5 27 0xf37053405320a30052b0221021d02170416141301360134012b06]⟩,⟨2,0x76003b802bc1972,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020137020304]⟩,⟨2,0x9b2b89ab03506b9a,0x101101210001,[.raw 2 0x375ddfd 31 0x5034192d01822b012a0a202a1d0a1c141b1419141201b41501380203020206]⟩,⟨2,0x4ee839f11ce8e4a2,0x101101211001,[.raw 2 0x375dd7d 36 0x6934192c019b2b0127141f341d1e1c141a0a190a1714120a1101a00301e61b0138020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7631.length) := [(0x252421bf3b0729858,2,39),(0x3e02eea48580c88348,3,29),(0x34035c73f4cd4c634,3,40),(0x250d38af602c96ae,3,41),(0xa5425c5daea1884c2,12,47),(0x1a6d5d60ef2f30b36c,12,54),(0xd107464d52c65198,14,14),(0x4243fb29cb7f09dac,14,31),(0x7f202ea52d31f06,14,39),(0x8ad72f1da095cf00,14,48),(0x881df79394d19f82,14,49),(0x185ce3400304ba3f2,14,54),(0x290d4366deebd6e02,14,56),(0x1fa2d4200310d0da0,17,17),(0x200c65e7c99dcb2f0,17,19),(0xc623eb96e382bb6c,17,33),(0x801814dc1d4c6ef6c,17,43),(0x4cda7d562dc0c3314,17,52),(0x647302cf9beee9e9c,17,56),(0x6f012120213f4521c,18,29),(0x2a9c22382057dce18,19,35),(0x65361ac99021dce52,19,57),(0x113c6a53492245abc,20,32),(0x3f2e9392f3d25607c,20,55),(0x86f2043682865e3d2,20,56),(0x225e2ec6a02db9df0,22,25),(0xf8c9fd706d7f3494,22,29),(0x6b41e901abe30a394,22,43),(0xdc0f783d2e00aa6d4,22,45),(0x399cb5563d676beaa,22,48),(0x496c709c1e4421be,22,51),(0x104ffd16b877195994,22,56),(0xa062b61f9e033fc3a,23,46),(0x82535329580e5d264,24,24),(0x6049b52e27de105c,24,31),(0x3af43a1552d65e450,24,51),(0x1363876620cde0d664,24,52),(0x6be0491a970f7668c,24,53),(0x8a778983f79c6de36,24,56),(0x340280a3f4d61f5c0,25,29),(0xddaca8a00a143614,25,46),(0xc5b57c77e2b915b88,25,52),(0x3e5a4557c80cd53b8,26,35),(0x3090d10efb60965b2,26,47),(0xe36769d5446ff4ea,26,53),(0x7e91f05a6e9f4dc42,26,57),(0x38c4c902ee12028e0,27,52),(0x27c3b87e8a26fa0be,28,52),(0xb0f0b6d1bba4a5a5c,29,29),(0x5da5a09441c53cc,29,33),(0x1122167018698b5002,29,50),(0x1aa8044f1c4cc90b2,29,52),(0x1b479770f7c7a4a8ec,29,56),(0xa3c03a5e4d15bbe4,30,46),(0xf016185daa0627c4,31,57),(0x39ae5d3a8238fbf9c,32,36),(0x17141d05ca26da26c,32,43),(0x4ca212365048d90b0,32,46),(0x61cbe7783f263b1da,33,46),(0x1106bc95bfb7105bf4,33,56),(0x1a6fc4ff1985fa27aa,36,46),(0x8d7cc1135f2d9690e,36,57),(0x9f1e46fe1c23f9e6,38,52),(0x3740b6b4f9191a6d,41,46),(0x19cb5e496819cabd,42,52),(0x42b477fb06407d1d,45,51),(0x18bcfd93faa91b2d0c,49,55),(0x1ca92e6ef7ece3400d,50,56),(0x3aabf583aa336e711,51,52),(0x4ab82ae87aa2219ac,51,53),(0x5cb3fb84925f75ea9,52,55)]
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
theorem conclusion : AffineWireTree.Solves t7631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7631

namespace W113Vega13.C00.N7632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x887e82cf0196a74,0x110201001111,[.raw 2 0x35fdf55 27 0x1390202040a3805360f3405330531052f0a2b061d02190c181915]⟩,⟨2,0x4853e8074dadea0,0x110201001011,[.raw 2 0x35fdf75 21 0x139020537053205310530052f0219061802110f11]⟩,⟨2,0x1ec9a1d020e10b6,0x210010000111,[.raw 2 0x3df7fd5 33 0x130022338463650342333462b012801271c1d0a190e180a123411018c0301be1b]⟩,⟨2,0xc7a59a1c630109a,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0219391938053605341e3301270a170a12200e140d018715]⟩,⟨2,0x12bb7fd9e369e0a,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53805360a340530052b042106180a0f012c02]⟩,⟨2,0x19bb5355d18ab1c,0x110021000111,[.raw 2 0x35fdfd5 25 0x1300206040538053605340533052b021d061802170a030f13]⟩,⟨2,0x1cbb65cbb4e7780,0x1001120111000,[.raw 2 0x1f5f57f 25 0x538053605340533052b021d061802170a030f130130020604]⟩,⟨2,0x69f69dba0ff8ede,0x1011010200011,[.raw 2 0x1d77ff5 17 0x1e381e331e3201291616550b012b020604]⟩,⟨2,0x46b6a4ca9b9d3c6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020204]⟩,⟨2,0x947eaed0135462,0x1001010110102,[.raw 2 0x1f775df 8 0x12d020204013902]⟩,⟨2,0x2f8c5345f4bfb76,0x1001210110100,[.raw 2 0x1f775df 21 0x537053205310530052f0219061802110f11013902]⟩,⟨2,0x147b3d660d41f8,0x1011011200011,[.raw 2 0x1d75ff5 32 0x2c53902c53802291c280f27142101821d029819019616039a150dbd15012b02]⟩,⟨2,0x100981e94af1d4,0x100101211101,[.raw 2 0x37ddd5d 34 0x18734323001a02b022a4a211e200a1f141a0a19141714120a1101eb190138020904]⟩,⟨2,0x124ffcbe0d4b0f4,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7632.length) := [(0x41ce2d0ca1d2aeac,3,47),(0xa0819246153c9f0,3,51),(0x9b859d781727b70,12,26),(0x7599c9d16fc19b0,14,14),(0x2926d6daeb237f4,14,33),(0x27f0291bbe1a778,14,48),(0x943efbfef231bbc,14,49),(0xcb8c9255664e1d2,14,54),(0x4db6da7f075f10,17,17),(0x23fadcd78c13ec0,17,25),(0x1b437ca937cb734,17,26),(0x250993db2b9f8c8,17,33),(0x16499e73c31e9c7e,17,43),(0x30c697f544f4fc8,18,29),(0x531d723d89d1d86,18,53),(0x10cc29457c699b8,20,33),(0xb7a300a2bafda94,21,56),(0x6aab3ce11d8d044,22,26),(0xa0f4b231622384,22,29),(0x20e560b83129ac4,22,33),(0x49a569afc6886b6,22,43),(0x1f5f59739aeda5e,22,45),(0x34a16aee2862ff0,22,48),(0x55bad100ac93f6a,22,51),(0x5404dd4e025879c,22,57),(0x13a9254218c18b4,23,29),(0x8b275b81d0fb48,24,24),(0x3b8ce17696476d0,24,32),(0x20e021b6bad4438,24,38),(0x1176bf82da30aada,24,46),(0x10ea77d5e61f20,24,52),(0x206cd270a107d0c,24,53),(0x486a7e3eb6c730,24,55),(0x111d35fdbf8d8ba2,24,56),(0x7235a3a857fc60c,24,57),(0x62cad8c4219e044,25,29),(0x4c382620f30ef38,25,46),(0x34037715b61f3b8,25,47),(0x281eeb65f872ad4,25,50),(0x3c68c9c00a4e1d6,25,56),(0x1bc7ba9584b28d8,26,29),(0x497d079dcad229a,26,56),(0xaefbf0f011c7d1a,27,52),(0x3bab16a9cd915cc,28,29),(0x421d936efe472c,29,29),(0xa4b1adba42872b0,29,33),(0x7014965b9a4c3c,29,40),(0x1c2c9a6d00e740a,29,47),(0x6b3653d61e76478,29,54),(0x9595b942298e4d6,29,57),(0x6fedf631c7164e8,31,46),(0x334b0baf76df460,32,32),(0xf52d825935ce49e,32,43),(0x11739f1f107b9f78,32,52),(0x1962cdaa854d1722,32,56),(0x1168a2ec3f2b7ddc,33,46),(0x1c9187a4b1b26b38,33,56),(0xc75bc8469a1a384,33,57),(0x9350ef578c10af6,35,43),(0xe593ed7429223bc,35,45),(0x386e7fd5858c7e,36,55),(0x164551508a4001,42,52),(0x1b3e01fa6e3d90a,45,45),(0x2b52fb0a140d6311,45,53),(0xcbeed04f88ea7c8,45,56),(0xe51c18b091b780c,46,55),(0x3ea246061c900df,47,54),(0x412d65e92d13b88a,48,57),(0x1395418fe062325c,49,55),(0x143a9bab7f90e227,50,56),(0x19bed4659fe0261,51,51),(0x1eff332d7a647573,51,53),(0x508086658d02135,52,52),(0xd5edfe474c29481,53,54),(0xb65640a83e9b305,53,56),(0x39c7e317fd5b7431,53,57),(0xb5af9d2ddfb2d0d,55,55),(0x20c1fb50b8f5c17,55,57)]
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
theorem conclusion : AffineWireTree.Solves t7632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7632

namespace W113Vega13.C00.N7636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3873b,0x110101010002,[.raw 2 0x35dddff 12 0x138020136020c0203020108]⟩,⟨2,0x207bf,0x110101011002,[.raw 2 0x35ddd7f 12 0x1380203040136020c020106]⟩,⟨2,64620,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,86529,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,97355,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24b0e,0x1001010101112,[.raw 2 0x1f77757 12 0x136020c0203020108013802]⟩,⟨2,0x223e1,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,48339,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,5247,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,43087,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7636.length) := [(6268,0,0),(11918,0,1),(12331,0,2),(12357,0,3),(11852,0,4),(11759,0,5),(11975,0,6),(12952,0,7),(12290,0,8),(12595,0,9),(12442,0,10),(12300,0,11),(12522,0,12),(6533,1,1),(11436,1,2),(12346,1,3),(12790,1,4),(11402,1,5),(11987,1,6),(12852,1,7),(12635,1,8),(13553,1,9),(12398,1,10),(12326,1,11),(13028,1,12),(0x29253,1,13),(0x7ffd8,1,25),(0x17b105,1,49),(0x228178,1,52),(0x53b1c,1,53),(0x2320ab,1,55),(6316,2,2),(12271,2,3),(12650,2,4),(12299,2,5),(12215,2,6),(11701,2,7),(13243,2,8),(11390,2,9),(12015,2,10),(12608,2,11),(11298,2,12),(38149,2,39),(6143,3,3),(12298,3,4),(12233,3,5),(12316,3,6),(12248,3,7),(12268,3,8),(12247,3,9),(12287,3,10),(12323,3,11),(12255,3,12),(0xa8f42,3,13),(0x886a0,3,15),(0x18782,3,16),(37781,3,22),(0x1c1e51,3,26),(0x7eb86,3,29),(0xe14e9,3,32),(0x1dcd9,3,33),(0x234230,3,35),(0xd897d,3,53),(0x1fdd2a,3,55),(6824,4,4),(12058,4,5),(11328,4,6),(11790,4,7),(13110,4,8),(10953,4,9),(11947,4,10),(12613,4,11),(12482,4,12),(7165,5,5),(13700,5,6),(10880,5,7),(12435,5,8),(12201,5,9),(12063,5,10),(12057,5,11),(10770,5,12),(6778,6,6),(11969,6,7),(11525,6,8),(12999,6,9),(12474,6,10),(11948,6,11),(11915,6,12),(0x60065,6,24),(0xb7f65,6,29),(6797,7,7),(11627,7,8),(13539,7,9),(12618,7,10),(12220,7,11),(13386,7,12),(6295,8,8),(10236,8,9),(12049,8,10),(12500,8,11),(12160,8,12),(7287,9,9),(12891,9,10),(11685,9,11),(13791,9,12),(0x160af5,9,49),(0x9bbb1,9,52),(6196,10,10),(12235,10,11),(12493,10,12),(6228,11,11),(12369,11,12),(6706,12,12),(4431,12,25),(0x20e8f,13,54),(0x371da,13,57),(0x19055,14,49),(0x1ea90,14,51),(0x46070,14,52),(28867,17,49),(0x1df32,20,25),(56156,20,32),(2987,20,38),(0x2cab8,20,49),(38472,20,51),(0x280db,20,53),(23249,22,25),(8518,22,39),(61003,22,49),(0x2a6a6,22,52),(0x12a349,24,35),(0x2f979,24,44),(0x6aa67,24,57),(74715,25,51),(0x90865,25,54),(0x86d90,25,57),(0x28dad,26,52),(0x360f0,29,49),(0x72c1f,29,52),(0x84fea,29,57),(0x592ac,32,36),(0x23b60,32,57),(4781,33,39),(0x3b18e,33,49),(0x64062,33,51),(0x68e44,35,54),(0x1ea39d,36,55),(27371,38,57),(4592,39,46),(1324,39,48),(33863,39,53),(39411,39,54),(36335,39,55),(0x2ff15,43,43),(0x3a3bf,43,46),(78595,43,54),(0x5770d,43,57),(0x25cfb,49,54),(0x1a224,51,52),(95037,51,57),(0xa8aa9,52,53),(0xf1cbe,52,55),(0x1114a7,53,54),(0xbf647,53,57),(63742,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30ab7,![1,3,4,0,0,1,0,-2,-4,0,-2,1,2]),(1316,![25,1,4,0,-15,-40,-20,33,-12,3,7,3,22]),(49002,![0,1,1,0,4,-2,-3,-1,3,-4,-1,1,0]),(135,![2,-6,-12,0,-36,19,30,10,-28,40,9,-11,1]),(1483,![14,25,28,0,-15,8,-14,8,-40,-33,6,-8,24]),(1226,![6,-35,26,0,-9,26,8,-23,10,-40,-6,2,-36]),(73518,![1,3,0,0,-4,-2,4,1,0,1,2,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t7636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7636

namespace W113Vega13.C00.N7639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b5f009d6d6620455754,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b022d3b0f3441330530412f032728230221041902160213100e0a0101821b]⟩,⟨2,0xb80a012581363469974,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x1c1cf487e28367bf9ca6,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x5e9b432618c2a4d909a,0x1001010101112,[.raw 2 0x1f77757 12 0x136020c0203020108013802]⟩,⟨2,0x1b9d7bbed50ae738e182,0x1021010101110,[.raw 2 0x1f77757 10 0x139020c020106013802]⟩,⟨2,0x451140c74498cd05c52a,0x120101010001,[.raw 2 0x37dddfd 10 0x138020139020c020106]⟩,⟨2,0xcc812cb424773855134,0x110101011002,[.raw 2 0x35ddd7f 12 0x1380203040136020c020106]⟩,⟨2,0x109e4ee40506484d0a12,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013a02]⟩,⟨2,0xc3743a27dbd9d6a3a4c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x128ed438a2dcdab5a5e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x13e3e87273222fc64df8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x107fb12c4db7ee18100,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x21e176c5b479b983c1fe,0x1211011000011,[.raw 2 0x1d75ff5 32 0x2d3b0f3441330530412f032728230221041902160213100e0a0101821b012b02]⟩,⟨2,0x189985346b081057c0e,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x11a76b12527be19831ce,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7639.length) := [(0x6e52788dc427e1ca34e4,1,17),(0xe6de0f5e90258708b9a,1,39),(0x735f8250d86584fdfabc,12,14),(0x88331afe8297eb454b80,12,17),(0x13afd28d848a7c995508,12,19),(0x77b0658f083cd834ac44,12,26),(0x21e8ee56bac1e4a8a448,12,39),(0x3c111a436d9c4ee72c5c,12,54),(0x6322ae36feddaaf48d90,13,36),(0x3149a31f8a9bccdf3c5e,13,52),(0x3cf301ebb3934d26c788,13,59),(0x896b8a0caab3de053ebc,14,48),(0x16ab0b4c195328db8618,14,52),(0x48bece3ffd9eba9c01b4,14,59),(0x2c13a511da93bfa8952a,16,51),(0x6621935ca9c7f55a684,17,35),(0x2edf3377b0e7b75a46ba,18,43),(0xfe9940018539a6830b0,19,35),(0xdbe083fb3371038837c,19,43),(0x5bc729857aebd156e96,20,39),(0x2cc13254136fe8679c94,20,49),(0x402639c941e6ede2e7ba,20,51),(0x22e8bf0b511ce77cfd0a,20,52),(0x2f7c9fef60d9a448193e,20,59),(0x17920333233e73c85cc,21,39),(0x191b301eb46c72d4a06,22,39),(0x46a2c263766da9313f0c,22,48),(0x8f86f254f637f4585c02,22,59),(0x2d8f8ab1d8d5fac183f4,24,25),(0xa76caaff80abd6adec08,24,36),(0x6684e85e1e9a2fbe8d76,24,51),(0x21fda1df867757df2848,24,52),(0x6016ebe1b5668461730,24,59),(0x29ec6eb6a9755db5bea4,25,29),(0x1fd0d4c8b4ae4e69efc6,25,43),(0x2bf651f1289b2cf894f4,25,52),(0x5cab91ce656bd57b4c9c,29,35),(0x95ed629b09309798e34,29,36),(0x3200c35af5b59b9a538,29,39),(0x191f275312e472757cba,29,43),(0x9a6a4bf9350a7d3f2a1c,29,49),(0x81dfa68107183e159a1e,29,52),(0x6e4fe0faf1360cf4007e,29,56),(0x7af70e0deaad24a0a7fe,29,58),(0x5de67ee05bb8eb04daa0,29,59),(0x25efb8aa3b0c453d9eec,33,35),(0x1383822427df0067b7e2,33,58),(0x6e3eca5d398f5b036e22,35,43),(0x7268099dcdcb37625686,35,46),(0xd8a5487068230832602a,35,54),(0xcbc062998f3211bf8,36,38),(0x69272c9fbb4e235e2688,36,51),(0x31b80934642a409ebb60e,36,53),(0x8ce5167f7e262cc1b5f,38,59),(0x50855b9ddca49375e0,39,39),(0x9bb904d4d021a7a139d,39,46),(0xe74b371a41f4a0205ca,39,50),(0xd949412048ab1923523,39,54),(0x41a7e105298e6211eab,40,51),(0x8c0128d85df8d6aa1cd,40,59),(0x33043bf340e0a1458ef,41,59),(0x19b0a4f2aec76d603c41,43,47),(0x7c144652d5a99fc7b5d,43,53),(0x46ad60c5203f146f3cda,45,51),(0x5fcce137542f19cf652,46,46),(0x190b015eff50eed8d4d,46,48),(0x1662cfca56632001b5f93,46,53),(0x5b624a9a566f4ee5bdf0,46,55),(0x35b468863a6eedaf739f,46,57),(0x1a3cb5675192aaa528053,46,58),(0x6e7e79b2e75e5f102935,47,59),(0x2caa996dde6dad2ffca1,49,52),(0x2856169801e67a0de550,51,51),(0xff36fab6292232ba0b93,52,53),(0x10806f84b611bd677e7e0,52,57),(0x1c6962037b96c673186f,53,54),(0x2b77a7314b2800be36d0,54,57)]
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
theorem conclusion : AffineWireTree.Solves t7639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7639

namespace W113Vega13.C00.N7641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,11998,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,27535,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b021e3c053b192e01290c190a15370d]⟩,⟨2,98364,0x1001010101112,[.raw 2 0x1f77757 14 0x13c0136012b020c02010a013802]⟩,⟨2,66100,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a563,0x110121001110,[.raw 2 0x35ddf57 12 0x13c0131012b020608012d02]⟩,⟨2,71283,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,18272,0x1011021001011,[.raw 2 0x1d7df75 33 0x13c02019638643402933101af3003db2b022a012807260a1f018c19461803db17]⟩,⟨2,0x1bc5a,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13c02012b02]⟩,⟨2,0x2414a,0x120101010001,[.raw 2 0x37dddfd 10 0x138020139020c020106]⟩,⟨2,8914,0x1001010101102,[.raw 2 0x1f7775f 14 0x13c0136012b020c080138020104]⟩,⟨2,13757,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,67798,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,82322,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,7209,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,10298,0x110101010002,[.raw 2 0x35dddff 14 0x13802013c0136012b020c02010a]⟩,⟨2,10241,0x110101011002,[.raw 2 0x35ddd7f 14 0x13c0138012b060136020c020106]⟩,⟨2,23466,0x1001010100211,[.raw 2 0x1f777f5 10 0x136020c020106013a02]⟩,⟨2,27621,0x1021010101110,[.raw 2 0x1f77757 10 0x139020c020106013802]⟩,⟨2,85407,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002013c0132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7641.length) := [(5160,0,0),(10324,0,1),(10300,0,2),(10379,0,3),(10267,0,4),(10320,0,5),(10331,0,6),(10341,0,7),(10242,0,8),(10258,0,9),(10309,0,10),(10308,0,11),(10372,0,12),(5151,1,1),(10306,1,2),(0xd78ce9,1,3),(10348,1,4),(10289,1,5),(10335,1,6),(10268,1,7),(10328,1,8),(10319,1,9),(10326,1,10),(10365,1,11),(0x8209ad,1,12),(0x8e1e6,1,14),(0xc7e5a,1,17),(0x255d7,1,24),(0xaf8a4,1,25),(0x51b03a,1,49),(0x2d6af7,1,52),(0x26f4d,1,55),(5054,2,2),(10255,2,3),(10427,2,4),(10221,2,5),(10269,2,6),(10350,2,7),(10546,2,8),(10397,2,9),(10225,2,10),(10399,2,11),(10254,2,12),(0x2d1582,2,49),(5143,3,3),(10382,3,4),(10280,3,5),(10280,3,6),(10311,3,7),(10343,3,8),(10346,3,9),(10340,3,10),(10316,3,11),(10297,3,12),(0x7a4ce,3,53),(0x1b590b,3,55),(0x19cca7,3,57),(0x3ce270,3,59),(5120,4,4),(10345,4,5),(10336,4,6),(10346,4,7),(10207,4,8),(10225,4,9),(10312,4,10),(10285,4,11),(10382,4,12),(5135,5,5),(10291,5,6),(10347,5,7),(10367,5,8),(10382,5,9),(10272,5,10),(10319,5,11),(10317,5,12),(5226,6,6),(10250,6,7),(10359,6,8),(10297,6,9),(10362,6,10),(10367,6,11),(10276,6,12),(5149,7,7),(10268,7,8),(10293,7,9),(10303,7,10),(10294,7,11),(10313,7,12),(0xf56d4,7,60),(5107,8,8),(10255,8,9),(10441,8,10),(10297,8,11),(10302,8,12),(5173,9,9),(10370,9,10),(10311,9,11),(10369,9,12),(5158,10,10),(10372,10,11),(10272,10,12),(5154,11,11),(10294,11,12),(0x6221f8,12,12),(0x41ea1,12,17),(0x9c3fdd,12,43),(0xedf68,12,48),(0x25687b,12,49),(0x337f42,12,52),(0x17e924,12,54),(0xc5010,14,60),(0x3e99e,16,60),(21970,17,48),(0x31b81,17,49),(98138,17,51),(70925,20,25),(0x1b0ee,20,52),(0x5aca2,20,60),(6890,22,39),(94175,22,60),(94952,24,35),(11743,24,39),(60660,24,48),(0x4bc7f,24,52),(0x3fb31,24,60),(0x3c55a,25,29),(0x3efde,25,36),(0x27c82,25,51),(0x3d3fb,25,59),(33352,27,60),(8271,29,39),(0x8087a,29,49),(0x44e93,29,52),(0x53b90,29,58),(0x67c52,33,51),(0x9931e,35,36),(0xd567f,35,54),(0xcb29d,36,53),(0xca0bb,36,57),(0x35d828,36,58),(40057,39,54),(32741,39,59),(13850,40,60),(0x841f7,43,43),(0x5b30e,43,55),(0x1d3a4f,43,57),(0x93242,46,58),(0x85168,47,60),(0x81772,48,54),(0x56382,49,57),(0x2d4d0,49,58),(0x20bb33,49,59),(0x468f2,51,52),(0xe0c4e,51,58),(0x35f5c,51,60),(0x117206,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26402,![2,0,3,0,0,-3,-1,-2,-1,3,-2,4,2]),(1832,![0,4,40,0,-12,15,-1,-10,-33,-14,16,-10,5]),(0x7b7b9,![1,0,0,0,0,0,-4,3,-1,0,-1,-1,0]),(984,![7,-2,1,0,2,1,-40,26,-6,1,-10,-15,3])]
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
theorem conclusion : AffineWireTree.Solves t7641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7641

namespace W113Vega13.C00.N7643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2775e061a7a3b87d7caba54,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x46419ed29e2199a4d5e6ec,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0x1684d7ac0bfe4310ae932d0,0x110101010002,[.raw 2 0x35dddff 12 0x138020136020c0203020108]⟩,⟨2,0x4eecf0fe7e67237cd0f68c,0x110101011002,[.raw 2 0x35ddd7f 12 0x1380203040136020c020106]⟩,⟨2,0x7448e36d88de3f19d41160,0x110101011200,[.raw 2 0x35ddd7f 10 0x13a020136020c020106]⟩,⟨2,0x7c1fee8d2fd32bfabbc088,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x9002c3f01f939ba7628c4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b94e93ce406c497716acc8,0x120101010001,[.raw 2 0x37dddfd 10 0x138020139020c020106]⟩,⟨2,0x10448108b6e2f07d3c8d4d8,0x1001010101112,[.raw 2 0x1f77757 12 0x136020c0203020108013802]⟩,⟨2,0x3eb77aa032dce08dd7b8b8,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13c020c04012c020304]⟩,⟨2,0x3c833806882801a8a86760,0x1021010101110,[.raw 2 0x1f77757 10 0x139020c020106013802]⟩,⟨2,0xca0f8a66e3705f340ee70c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xbde1bfb5a068e90b7a194,0x110020000111,[.raw 2 0x35fffd5 27 0x130021e3d193905350531012714240220081d0e1908180a031e17]⟩,⟨2,0x51e6fde14b1c185189d260,0x110020001101,[.raw 2 0x35fff5d 33 0x13d01390130060a3d0f3a14350a310a2b04275a24201d38191c18021014017319]⟩,⟨2,0x85c33f6525147cd0d79190,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x306421d88bfba04b5eeaf0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xbd6b2b8965b1f304a45f78,0x1211011000001,[.raw 2 0x1d75ffd 12 0x1370134013306012b020104]⟩,⟨2,0x36f6b5a0faed369d9b3f6c,0x110100200100,[.raw 2 0x35dffdf 17 0x13b02012801270a210a1a181946033c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7643.length) := [(0x1577f0ef5e96bd385c9290,1,38),(0x4ec1fb9f726fb1826a0a92,13,39),(0x5903104cdf74f36f7539964,13,54),(0x89da58b621267166698676c,13,61),(0x454377982e7b43dec6659c,14,14),(0x1a143270c6ed29f62955ef0,14,22),(0x5fb950bc763a053f6ed230,14,48),(0x74d774c608fc615f3f4f88,14,54),(0xdbc32273ddeb109147f04,17,17),(0x28c74b17b572d5c4305de90,17,46),(0x80f44c964fab6e79515eec,17,54),(0x3f23e5e6ebc4b64d961f70,17,60),(0x79c0b912c2bd184428d740,17,61),(0xc0240b567495ff63f98040,18,60),(0x629aa69926385affaddc98,20,25),(0x3dfb48c261e78488d241ce,20,39),(0x15b93be3888d18f75910988,20,57),(0x1a4983dea5d5cf914c1fd30,20,61),(0x42ed7417cb11fbbc0e0d2a,21,39),(0x11874a19ed24dae83a9e50,24,24),(0x18838fc09295dff91ab7248,24,25),(0x137e8e6cac8acb023a944dc,24,52),(0x445636a6301ad16d735e618,25,25),(0x5bf75557fe973e9b7287798,25,29),(0x249d5ade9ffd5abf42218,25,40),(0x8b071e78af5752e0b6054,25,43),(0x1e49f8981717afee002c590,25,46),(0x71d9af42b9880672e1a47c,25,51),(0x26d7386eb8a3ed94121cb5c,25,59),(0x371b60af05fd70c1d96268,26,39),(0x61b108840a9e25d54c669b0,26,43),(0x6eb63a5d33b051672fa61d4,26,51),(0x6d44447cb276b4af8df5694,26,61),(0xb794a8b4ca902ebcb9e91c,27,51),(0x15aecfcb8271620a8881180,29,29),(0x24d3412c67bb0d691550a0,29,38),(0x4b8bee239ea8d6d02c8bd4,29,39),(0x6719c885f94eee877dca5c0,29,49),(0x15b2e517fac5288fcedffb4,29,51),(0x202e9f327b2ba343cac61c4,29,52),(0x3c352ce85fcda62e27b4b7c,29,56),(0x25571354c2c1a47ccd00760,29,57),(0x55c9268d773d797684da3a8,29,58),(0x38b3a2fc4f2174bc2228f38,29,61),(0x62d7e1ba62f673f701a34c,30,49),(0x1b18de35c99f599779efa2c,31,53),(0x26dd75a55603c5f5aa0184,31,59),(0xb4b45c05457d6cd228510,32,39),(0x152c3d2089e8aaf3a4167ac,32,59),(0x35ba4a5b961de10515b675c,33,55),(0xab77f1510b8243a701d5f4,36,38),(0x4bc8ea5bd0cf43f8ff06c,38,39),(0xa76130a30bfe6a5e7a9900,38,61),(0x11af5417a3095174c6fa1,39,41),(0x21002aa2913c45a4ff3f66,39,48),(0x675bf1e0ff221ff49b605b,39,49),(0x292383b04e143382ebc6ff,39,53),(0x2a1765a2641b1d578815e3,39,57),(0x781909f1a07177b2232954,39,60),(0x164929354e9aa391b99d0e,40,49),(0xa53fbceddeeb7d9ce6e2f8,40,57),(0x286119e0ec3928fb2429bc,41,49),(0x26ef774f7371a6f99a8a32,41,57),(0x12ef22585df5d52ffd5ad16,41,61),(0x4117c2f0f47615107afdc2,42,57),(0x2c1ac81e3cec0d86d180497,43,43),(0x13a5240f4039ea4acdef8e5,48,48),(0xe095424d416e6054249496,49,49),(0x77cecb4bfa00e6e01f8c890,49,56),(0x4c0afde1b858b3e4f7ca8a,51,51),(0x57fec04d0954ef6d1f4aca2,53,54),(0x57f067de245cb8356e9f4a,54,59),(0x1b0e9629d32a60d59c6a4b4,54,60),(0x64fed0192a0cc1fd73ba71e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7643

namespace W113Vega13.C00.N7645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x53805869e89034889b42,0x120101010001,[.raw 2 0x37dddfd 10 0x13802013d020c020306]⟩,⟨2,0x16861be0a91569fb3a8c,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e3e0a3401270a24021d0e18061714031911]⟩,⟨2,0x7f58e80f91dc9e2a50c,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b02373e6e346e3305271c1f161d06160612160e380d02ca0c500302e819]⟩,⟨2,0x24b2c8b1dfdb75f4a28,0x200100110100,[.raw 2 0x3fdf5df 32 0x13c02373e6e346e3305271c1f161d06160612160e380d02ca0c06a00302e819]⟩,⟨2,0x3f0b28b484cb7dbd58e4,0x110021000011,[.raw 2 0x35fdff5 28 0x13e01340131020308012a01290128012701261421141a461801af11]⟩,⟨2,0x1189f1c91b0d389acde,0x110021001011,[.raw 2 0x35fdf75 34 0x13e01340131040308373c053b1e311e2f012a0c1d0e1952181615020e0a0d01af17]⟩,⟨2,0x26cdd430ed2ba836d764,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x129d01c72e4b09ff4f8,0x100100210100,[.raw 2 0x37dfddf 19 0x13c021e3e053401270a170a1602140a031e0f]⟩,⟨2,0x18ef6530f838735f8fd8,0x110101011002,[.raw 2 0x35ddd7f 12 0x1380203040136020c020106]⟩,⟨2,0x12bcb91a6e42f9c85e4c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0x7fa933c0acf316142936,0x110001020011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x3737d713884857f56c84,0x210011000011,[.raw 2 0x3df5ff5 27 0x13e013401310203080533052e052b021d021a02180411140c0f11]⟩,⟨2,0x112044239256b2447360,0x210011001011,[.raw 2 0x3df5f75 31 0x13e01340131040308053d143c053b05360a33061d021a04180811460c2315]⟩,⟨2,0x32647abb011f5b3cd9e,0x1210011000011,[.raw 2 0x1df5ff5 33 0x13e01340131020c02030a053905360a33192b061d021a0218021408110a032315]⟩,⟨2,0x11540e2bbac684c2ad96,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x67389ead41eb20ab0d8,0x1110120100,[.raw 2 0x3f577df 21 0x53605310220021d021904180a0d013e020c020306]⟩,⟨2,0x5387ce839d4874bce8c,0x1001110120100,[.raw 2 0x1f577df 30 0x373c053b1e311e2f012a0c1d0e1952181615020e0a0d01af17013e020304]⟩,⟨2,0x33fae631f7c1f7a68e6,0x1010101102,[.raw 2 0x3f7775f 25 0x1360203040a3e052f14240221021d02140213020d1e0c1913]⟩,⟨2,0x1fcec2b47a8f5b59ca2,0x1010101112,[.raw 2 0x3f77757 10 0x1360203020106012f02]⟩,⟨2,0x33f629721505cc6ff646,0x20110101100,[.raw 2 0x3fd775f 12 0x139022404013e020c020906]⟩,⟨2,0x140b297fe6f9232c7a60,0x10110200110,[.raw 2 0x3dd7fd7 27 0x13d0224040f3e0a340533052e052d021a021206110a0c1e031415]⟩,⟨2,0x1abaf354d8b271c00cae,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390224020c06013e020904]⟩,⟨2,0x75a1cdc12528b86182,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x1be946ffa2280f98c266,0x1010100211,[.raw 2 0x3f777f5 8 0x136020104013702]⟩,⟨2,0x101b1291b0ac0028028a,0x1021010100110,[.raw 2 0x1f777d7 10 0x13d020c040138020304]⟩,⟨2,0x1d1df3bfa1816dcb7ca6,0x1010201101,[.raw 2 0x3f77f5d 32 0x13602030401cd3e283b1e350f2f05276e2410192618161412131012320c7d19]⟩,⟨2,0x6534322a3e3e066380e,0x1110001010012,[.raw 2 0x15fddf7 23 0x13e020c040f360a24021f021d02180214021214030f11]⟩,⟨2,0x1e22d65a25f74ee9830a,0x100101210001,[.raw 2 0x37dddfd 29 0xa3e0a3c0f340a2b1424021f021d021c021902121915013d020c020306]⟩,⟨2,0x214eb534e003b80e844,0x11011200011,[.raw 2 0x3d75ff5 23 0x53e05390534052e021f021d041902140a11012b020c04]⟩,⟨2,0xedbd338bb4b149dcdbe,0x110210000110,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x29fbf5d9516acbdf9c0e,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7645.length) := [(0x464f5c6cc85be1c126e6,3,40),(0x1eaf35faf49c5ac5e266,3,42),(0x142801a9906068706c60,13,52),(0x9603c5fb08487912ea74,13,62),(0x37df3c7e8010c4adfcfc,14,14),(0x1d5202be5b5b490c1f08,14,18),(0x3c1d26f6f5db775dd24,14,26),(0x700ad0acb0a1f07c3018,14,48),(0xdf61abff4ac0c36927e,14,51),(0x324a2be46c6c2525418,16,33),(0x2fbcc64eb35425f80334,17,17),(0x4ba8a8c169e2a9fb21c,17,18),(0x3506b6549707ca65f440,17,19),(0x1e80e64d8bffed7df356,17,59),(0x15d6cc1e8efa9b61026c,18,24),(0x210676f65d51354867dc,18,55),(0x420cedecbaa26a90cfb8,20,36),(0x1384bfa29d9587f66acc,20,39),(0x7d3891e819372cd70cc4,20,52),(0x16b3aca34c46644d38ac,21,31),(0x4a368e7e394da63a3eea,21,49),(0x189ce3f4ee30898d0ec,22,39),(0x50daeaee83afde425d76,22,49),(0x6176c4a8b6194618638,24,24),(0x1962e379275dff237dd4,24,50),(0x391b05d023ace224d524,24,54),(0xf376ce4053c8159b468,25,31),(0x6401ba80935fb2b5c656,25,52),(0x391017b89e7da23cb400,25,54),(0xa66a64c92fbe2709e4d6,26,48),(0x2031b10bf13d68931548,26,52),(0x20a38f5a7ea256a62b72,27,52),(0xa2cd14772ccc8f182d4,27,62),(0x4b366507aafe0e194cf0,29,29),(0x295950a8d4445684f04,29,62),(0x2d77dede5d4a91378ffc,30,33),(0x4697436ad7466ba9797c,30,54),(0x8e47d06edc2809fcb9e4,31,62),(0x8336d37b4735761a848,33,39),(0x4c96697fe93134e1d5be,33,60),(0x1702b1a81d611622237e2,33,62),(0x3a52f3c3080d074765f2,36,38),(0xae95b57daf5ab74737e,38,52),(0xd3834a3f1fbe968f5f5,38,54),(0x916854c30e75ab4caf,39,39),(0x2fc104ad02a25a29f38,39,46),(0x7e5f71f19d571df0364,39,52),(0x177045cd7d061bd989e7,39,59),(0x3369283a3c11d9adc42a,39,62),(0xb63c0a753cabcc0fc85,40,54),(0x109829e903a00b777135,40,62),(0xc2f1b1bda3901052a1f,41,52),(0x51fdfb412104ef94bb7,41,54),(0x9953d18471e6dc7ed21,41,62),(0x1baa2a7add8b0431d565,42,62),(0x4c8d92cdf4164a20bacc,51,51),(0xab7a32a00d1109571820,52,61),(0xafc1cec437c1addecb09,54,54),(0xac978a66e8a5da0d5293,59,60),(0x87b78326ecff0fc4957,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7645

namespace W113Vega13.C00.N7646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,61162,0x1001010101112,[.raw 2 0x1f77757 12 0x136020c0203020108013802]⟩,⟨2,96315,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,60398,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,42644,0x1001210101100,[.raw 2 0x1f7775f 8 0x13e020138020104]⟩,⟨2,77513,0x1001210101110,[.raw 2 0x1f77757 8 0x13e020104013802]⟩,⟨2,63141,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,843,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13c020c04012c020304]⟩,⟨2,54956,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,23653,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,84030,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x224d9,0x120101010001,[.raw 2 0x37dddfd 10 0x13802013d020c020306]⟩,⟨2,56628,0x110201010001,[.raw 2 0x35fddfd 8 0x13802013e020104]⟩,⟨2,60415,0x110121000110,[.raw 2 0x35ddfd7 10 0x131020604012d020304]⟩,⟨2,16883,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,97810,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,6170,0x1011011200011,[.raw 2 0x1d75ff5 10 0x134020a020106012b02]⟩,⟨2,4630,0x110120001110,[.raw 2 0x35dff57 21 0x131020304053a193719360534052d012816193c0f]⟩,⟨2,52304,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7646.length) := [(5716,0,0),(11737,0,1),(11905,0,2),(11727,0,3),(12044,0,4),(12123,0,5),(11588,0,6),(11388,0,7),(12018,0,8),(11725,0,9),(11817,0,10),(11916,0,11),(10945,0,12),(5709,1,1),(11803,1,2),(11823,1,3),(12331,1,4),(11634,1,5),(12053,1,6),(11497,1,7),(12092,1,8),(11646,1,9),(11687,1,10),(11944,1,11),(11900,1,12),(0x62e22,1,25),(0x2c0214,1,35),(97863,1,39),(0x27864,1,48),(0x1dacba,1,49),(0x27bcef,1,55),(0x4f7cb,1,58),(6364,2,2),(11819,2,3),(11499,2,4),(11804,2,5),(11351,2,6),(11827,2,7),(11292,2,8),(11597,2,9),(12015,2,10),(11899,2,11),(12170,2,12),(5930,3,3),(11751,3,4),(11859,3,5),(11847,3,6),(11834,3,7),(11839,3,8),(11866,3,9),(11808,3,10),(11815,3,11),(11867,3,12),(0x4dcd5,3,22),(0x35f7b,3,24),(0x1f7609,3,26),(0x90c03,3,45),(0x2a76dc,3,47),(45515,3,50),(0x103dd8,3,53),(0xb2c4e,3,54),(0x67c05,3,55),(0x175685,3,59),(0x63160,3,61),(5334,4,4),(11143,4,5),(11792,4,6),(12806,4,7),(11624,4,8),(12291,4,9),(12521,4,10),(11758,4,11),(11205,4,12),(5918,5,5),(12095,5,6),(12049,5,7),(11823,5,8),(11388,5,9),(12418,5,10),(11359,5,11),(11782,5,12),(5914,6,6),(12008,6,7),(11874,6,8),(12071,6,9),(11769,6,10),(11450,6,11),(11475,6,12),(5415,7,7),(12320,7,8),(11733,7,9),(11229,7,10),(12400,7,11),(11597,7,12),(5858,8,8),(12140,8,9),(11621,8,10),(11547,8,11),(12209,8,12),(5985,9,9),(11539,9,10),(12170,9,11),(12066,9,12),(5635,10,10),(11706,10,11),(12472,10,12),(5883,11,11),(12347,11,12),(4929,12,12),(12542,12,14),(0x21b7e,12,17),(0x41d16e,12,49),(0x8e0d9,12,54),(0x283366,12,62),(603,17,39),(381,20,25),(9984,20,39),(95023,22,49),(90163,22,52),(0x2f27c,24,51),(0x27076,24,52),(0x1a63d,25,29),(21489,25,50),(2734,25,54),(0x25b5c,25,59),(0x55f5b,25,62),(0x3ba6c,26,36),(0x22fd5,26,52),(0x1f472,29,49),(0x5f650,29,52),(0x21174,29,58),(30084,33,36),(9837,33,39),(0x562ee,33,49),(0x9f10c,35,36),(0x15b21d,35,62),(0x479f0,36,50),(1835,36,53),(0x1c4d9f,36,57),(0x235bc7,36,58),(0xae681,36,60),(17386,39,54),(18044,39,58),(5772,39,59),(78038,39,62),(0x240a25,46,58),(0x41a0e,49,50),(0x1070e0,49,54),(91933,49,62),(0xa94c3,51,58),(0x1ae76,51,62),(0xb3e4f,52,53),(0x26fb1,52,55),(0xafb91,52,57),(59493,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(210,![8,-4,21,0,-16,36,7,-19,-15,-40,26,-30,-1]),(437,![10,19,7,0,0,5,28,-40,-11,3,-7,39,1]),(789,![0,13,40,0,-19,-15,-28,12,-27,8,9,16,9]),(698,![24,-6,-9,0,-24,-40,33,14,4,-8,32,2,2]),(1435,![7,7,-3,0,7,1,6,4,-5,-2,-8,-8,40]),(622,![24,-4,36,0,-28,15,23,-40,-28,-24,20,17,-1]),(3232,![7,15,-19,0,3,-30,40,-1,0,11,12,12,3]),(2647,![5,25,9,0,-40,-10,-18,33,-22,17,17,-4,-4]),(1708,![22,-4,-2,0,7,-1,2,10,-16,-4,-14,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t7646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7646

namespace W113Vega13.C00.N7647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,7524,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28e08,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,51614,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x307f8,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0203020206013802]⟩,⟨2,0x1ca89,0x110101011102,[.raw 2 0x35ddd5f 17 0x5381e371e36012816210a033c0d013a02]⟩,⟨2,0x2d5e2,0x120101010001,[.raw 2 0x37dddfd 10 0x138020139020c020106]⟩,⟨2,0x29a05,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,7611,0x1011011200011,[.raw 2 0x1d75ff5 10 0x134020a020106012b02]⟩,⟨2,93459,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7647.length) := [(3848,0,0),(7912,0,1),(7537,0,2),(7361,0,3),(7438,0,4),(6683,0,5),(8072,0,6),(8104,0,7),(7964,0,8),(8345,0,9),(8400,0,10),(8082,0,11),(7023,0,12),(3746,1,1),(8529,1,2),(0x1ca2b7,1,3),(7554,1,4),(8387,1,5),(7446,1,6),(7434,1,7),(7090,1,8),(7271,1,9),(7478,1,10),(7692,1,11),(7617,1,12),(0x10e899,1,49),(0x57eb62,1,52),(0x25778,1,55),(5646,2,2),(0x89c475,2,3),(6462,2,4),(9160,2,5),(6546,2,6),(8018,2,7),(5548,2,8),(6351,2,9),(7429,2,10),(7527,2,11),(9027,2,12),(7419,2,39),(3766,3,3),(7308,3,4),(7620,3,5),(7748,3,6),(7799,3,7),(7751,3,8),(8037,3,9),(7963,3,10),(7927,3,11),(7766,3,12),(0x5c284,3,22),(0x18aaec,3,26),(0x63efd,3,29),(0x705fc,3,33),(0x3d8a9b,3,35),(0x14c42d,3,46),(0x44c31,3,50),(0x1d26ec,3,53),(0x29283a,3,55),(0xdc47c,3,57),(4052,4,4),(7430,4,5),(7814,4,6),(7422,4,7),(9116,4,8),(8237,4,9),(7739,4,10),(7847,4,11),(6815,4,12),(4548,5,5),(6506,5,6),(7710,5,7),(7759,5,8),(6822,5,9),(6814,5,10),(7668,5,11),(8849,5,12),(4453,6,6),(8331,6,7),(7819,6,8),(8592,6,9),(8484,6,10),(7714,6,11),(7294,6,12),(0x339d5,6,29),(76058,6,51),(3640,7,7),(7236,7,8),(7709,7,9),(8443,7,10),(7599,7,11),(6901,7,12),(4640,8,8),(7758,8,9),(7121,8,10),(7410,8,11),(7532,8,12),(4235,9,9),(8017,9,10),(7954,9,11),(7385,9,12),(4155,10,10),(7530,10,11),(7792,10,12),(3936,11,11),(8122,11,12),(3143,12,12),(0x12236f,12,52),(0xf80c4,12,58),(89819,14,49),(45674,17,25),(75571,17,36),(0x3e800,17,55),(5112,20,39),(0x65dcb,20,49),(9192,22,39),(8540,22,49),(78749,24,25),(0xb74ab,24,35),(24943,24,36),(33234,24,39),(0x3044a,24,48),(86033,24,52),(0x827d7,24,58),(0x6a345,25,29),(43887,25,33),(0x1478de,25,36),(0x314a8,25,54),(0x7dee6,25,55),(0xf2578,25,58),(0x4bbb2,26,36),(1182,26,39),(13240,26,49),(294,26,58),(0x295bb,29,36),(0x3ccef,29,49),(81014,29,52),(82468,29,55),(0x29578,33,35),(25592,33,39),(0x18d03,33,43),(0xd8fd3,33,49),(0x24de4,33,51),(0xe876b,36,43),(0x43d090,36,55),(0x33b347,36,57),(10669,39,54),(41728,39,58),(0x59db8,43,55),(0x18b49f,48,58),(0x5bc16,49,55),(0x7edfa,49,57),(0x3198d,51,52),(0x6d85a,52,53),(0x18e6bf,52,57),(0x58c11,52,58),(0x5f97f,53,58),(0x168811,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(143,![0,10,36,0,-20,37,0,-40,-26,-10,10,-5,3]),(644,![20,9,8,2,-4,-40,-8,23,-23,1,27,4,15]),(286,![34,-14,-16,16,40,-1,-6,-1,-7,-25,-16,-14,-1]),(1888,![4,-5,-40,0,16,-23,4,-4,20,24,-5,17,-9]),(22286,![2,0,0,0,-4,-4,4,3,-2,2,3,1,1]),(598,![16,-2,4,0,-40,-36,38,26,-24,24,33,6,13]),(1060,![13,-8,-5,0,17,-2,7,-4,-5,-7,-7,-4,40]),(1603,![19,-10,-37,0,20,-40,25,21,8,13,17,-7,-18]),(33731,![1,1,0,0,0,-1,0,2,-1,0,0,-1,4]),(32,![7,12,0,0,-3,-9,0,20,-11,2,-1,-9,40]),(775,![29,-6,-2,0,40,-1,-36,4,12,-37,-27,-12,-2]),(1638,![5,15,40,2,-20,-3,-3,5,-38,3,9,8,8]),(789,![4,-28,7,7,-21,40,5,-16,-6,-9,-10,-12,-12])]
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
theorem conclusion : AffineWireTree.Solves t7647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7647

namespace W113Vega13.C00.N7648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8b71a97589fd1056,0x1001010101210,[.raw 2 0x1f77777 21 0x138020a370f3605310a2f04210220021d02191411]⟩,⟨2,0xc0608dcc9e24b0f2,0x1002010101110,[.raw 2 0x1ff7757 23 0x138020537053605340533052f0220061d02180a030f13]⟩,⟨2,0x2a1cfb41e733624,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x6645cdb3c3d70dde,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x45a171a093ae2590,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012b06012c02]⟩,⟨2,0x6e28843cbdceb35e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x7b674adcb1e04cf8,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x8dcc57dfab9276fa,0x110101010201,[.raw 2 0x35dddfd 21 0xa370f3605310a2f04210220021d02191411013802]⟩,⟨2,0x9b034bea91d050a,0x110120001110,[.raw 2 0x35dff57 23 0x131020304053705360534052d022004190217020d1411]⟩,⟨2,0x38ae2189eee05724,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012f012c06012b02]⟩,⟨2,0x219110bfa079a978,0x1011011200011,[.raw 2 0x1d75ff5 10 0x134020a020106012b02]⟩,⟨2,0x25e75cbd44ea900,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c020138012f012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7648.length) := [(0x340dfd68cf2f8970,3,13),(0x57607849608d5944,3,14),(0x252d7e3fe74c5d090,3,31),(0xac9acd4e984e876a,3,38),(0x22beaf4d221dd878,3,40),(0x3be25692fa56ee0cc,3,48),(0x703acc11b977a14a,3,53),(0x3b53204590b3ebef0,3,54),(0x3adbc5d090fc33d8,13,29),(0x2b87db186dadad22,14,51),(0x106e6e6bfbbb36294,16,54),(0x26ec58b171da3f9e4,16,55),(0x1104b83b03ed1088e,19,55),(0x93003f8958402748,20,52),(0x783bc32aed856620,21,36),(0x5f823d8f8eb94aa,21,49),(0x43cff4b663ceb018,21,52),(0x139f49600ef7f8e46,22,51),(0x156c8f211e43d889a,22,52),(0x9f98514272b0898c,22,53),(0xaee7cad1880f9644,22,55),(0x147093c958222d58,23,47),(0x2e1df542a7632f60,23,51),(0x1d99d13601106b24,23,53),(0x802c97c2546353e8,24,25),(0x316480e5009e9f84,24,35),(0x18b1390eaf645c600,24,36),(0x22e0d7ab9065cde3e,24,46),(0x1b0dfd7d75ff69474,24,51),(0x119ec80f6e8b8b94e,24,56),(0x1187317a1de94b848,25,29),(0x3edc763658293fb8,25,47),(0xcf41b849ada2efb6,25,49),(0x13404aebbf2525db4,25,54),(0x1bfb298a79d5bf756,25,55),(0x24c546eeb4ba06656,26,47),(0x30cc7dff49ee35cc,29,29),(0x42bc6e8161b34e94,29,32),(0x842237d323c9d88,29,38),(0x150410d26d6faf84,29,39),(0x2f398c8ed266777e2,29,49),(0x16b3e775207615a0,29,51),(0x1d42929eb184f2afa,29,52),(0x7421b2d04074046a,30,52),(0x1424f553ada853d4,31,36),(0x1091fc60369d60612,31,47),(0x8caa930c09eab188,31,48),(0xcddac03ea24ae30,31,51),(0xbde1659dac30a008,31,52),(0x5f440f955db71e20,32,32),(0x12a91a989c729aeca,32,46),(0x1562fabbfc8d5ddb4,32,52),(0x1f682eee2760935b8,33,36),(0x194395d8dc752fe64,33,49),(0xb78358820193e4e8,33,55),(0x1f26afb2cdb3ba576,35,54),(0x5e6d69bf7cddf4f2,36,38),(0x4a2fdb8a24f9e79de,36,53),(0x5aa2eb5f17a68f60a,36,54),(0x98637fdcde8c140,38,47),(0x215e3c697ff66ced,38,52),(0x6356442f627eb5c8,39,49),(0x18a2edba0fb5a05a,39,52),(0x241fad5a20d0154f,39,55),(0x357f2a80b3d79340,43,43),(0x1565efd2e1cde575d,43,46),(0x5e99113c39e07a58,43,56),(0xd8ff0606967aed94,44,47),(0x16628769affaff915,45,45),(0x5b7a6dc4ebdd0d17,46,53),(0xc80133a14b15c9,47,53),(0x265a8643d784579ee,48,48),(0x5c78828cad87aec9,48,56),(0x2c94d2319d1f204b4,49,56),(0x2ae3a4bf14d7ceb4,51,51),(0x3aafd1fd269bc578,51,54),(0x733197717117e8d6,53,54),(0x4238f65ebf2b86889,54,56),(0x30a45b3bd0bfa6b25,55,56),(0x9e607c76d275f56a1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7648

namespace W113Vega13.C00.N7651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x36e3d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,57919,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,19656,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020106]⟩,⟨2,0x20dfe,0x1001010100112,[.raw 2 0x1f777d7 12 0x136020c0201060139020304]⟩,⟨2,71034,0x1001010101112,[.raw 2 0x1f77757 12 0x136020c0203020108013902]⟩,⟨2,27818,0x1001210100110,[.raw 2 0x1f777d7 16 0x13801340131020c02030a0139020304]⟩,⟨2,26272,0x1001210101110,[.raw 2 0x1f77757 14 0x13801340131020c04030a013902]⟩,⟨2,0x22f9f,0x110201010001,[.raw 2 0x35fddfd 14 0x13902013801340131020c04030a]⟩,⟨2,0x18b2b,0x110201011001,[.raw 2 0x35fdd7d 16 0x139020304013801340131020c02030a]⟩,⟨2,84515,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,29913,0x1011011200011,[.raw 2 0x1d75ff5 10 0x134020a020106012b02]⟩,⟨2,39661,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,39302,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7651.length) := [(3959,0,0),(8944,0,1),(9270,0,2),(8521,0,3),(7751,0,4),(9124,0,5),(8539,0,6),(8805,0,7),(7841,0,8),(8364,0,9),(8727,0,10),(8242,0,11),(8773,0,12),(4170,1,1),(8726,1,2),(8478,1,3),(9209,1,4),(7986,1,5),(8227,1,6),(8509,1,7),(8621,1,8),(8566,1,9),(7641,1,10),(9100,1,11),(0x1b5393,1,12),(4357,2,2),(8546,2,3),(8566,2,4),(8573,2,5),(8697,2,6),(8224,2,7),(8120,2,8),(7868,2,9),(8732,2,10),(8385,2,11),(8411,2,12),(16394,2,39),(4277,3,3),(8503,3,4),(8507,3,5),(8508,3,6),(8546,3,7),(8494,3,8),(8488,3,9),(8506,3,10),(8488,3,11),(8515,3,12),(0x28eec,3,13),(0x9267a,3,14),(0x92b0c,3,16),(0x158040,3,17),(43345,3,20),(79844,3,22),(0xdfa64,3,29),(0xc0f0a,3,33),(0x4d97f1,3,53),(4245,4,4),(8249,4,5),(9030,4,6),(8684,4,7),(8512,4,8),(9012,4,9),(8623,4,10),(8692,4,11),(8627,4,12),(4735,5,5),(8523,5,6),(7809,5,7),(7813,5,8),(7829,5,9),(8968,5,10),(8093,5,11),(8278,5,12),(4591,6,6),(7454,6,7),(9132,6,8),(7899,6,9),(8404,6,10),(9021,6,11),(0x32affa,6,12),(17536,6,29),(0x86a24,6,51),(0x2fd432,6,55),(4862,7,7),(8460,7,8),(9270,7,9),(7739,7,10),(8520,7,11),(8973,7,12),(4857,8,8),(8803,8,9),(8828,8,10),(8802,8,11),(8178,8,12),(4737,9,9),(7871,9,10),(8637,9,11),(8804,9,12),(4194,10,10),(8715,10,11),(8275,10,12),(4246,11,11),(8450,11,12),(53305,12,12),(0x156880,12,14),(0x115f0b,12,24),(0x179f50,12,25),(0x19ae9,12,39),(0x381c4,12,49),(0xd589a,12,53),(36590,14,25),(0x4d903,14,49),(31166,17,25),(0x9da65,17,36),(0x28c49,17,53),(8754,17,55),(0x1987a,20,49),(0x193c7,21,49),(0x2fe26,22,49),(0x2f3ef,24,25),(0x12cb1a,24,35),(0x9d405,24,36),(28499,24,39),(45712,24,48),(28565,24,49),(0x75535,24,55),(0x29b2c,25,29),(81994,25,33),(0x637a0,25,54),(0x48828,29,36),(0x89209,29,52),(21424,31,53),(0x39435,32,36),(3428,32,52),(0xab347,33,49),(0xa652f,33,52),(2793,33,53),(0xb128c,35,56),(0x2bff0c,36,53),(0x39c91,36,54),(0x55722,36,56),(0x411d3,36,57),(268,39,39),(2501,39,52),(68235,39,54),(18712,39,56),(0xa91ca,43,56),(10005,43,57),(0x1c459,46,52),(0x3214e,48,56),(0x31885,49,56),(0x11446f,52,53),(0x819c0,52,54),(0x37490,52,55),(0x818aa,53,54),(0xb4e1b,53,55),(0x2a8a3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1297,![10,-9,37,0,-20,40,9,-25,-30,-39,12,-6,-2]),(2316,![24,-40,-14,0,16,4,-16,-22,11,-7,-15,13,-8]),(359,![2,-22,-5,0,-40,-8,-8,17,23,-9,28,-6,-15]),(0x3bd15,![4,1,-1,0,-1,-2,2,0,-2,0,1,1,-1]),(822,![14,-8,-4,0,-9,11,-40,30,-34,14,-11,-17,15]),(1938,![19,12,-40,0,15,-28,2,6,14,12,11,-8,-8]),(349,![6,-40,-21,0,5,22,-4,-33,11,-7,6,0,-15]),(617,![1,-12,0,0,-40,-7,7,14,-4,0,34,-1,-14]),(0x1d46e,![3,0,1,0,1,-1,-4,1,-2,-2,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t7651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7651

namespace W113Vega13.C00.N7653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x28a44bafb9ebac,0x1001010201110,[.raw 2 0x1f77f57 30 0x13902019637323601af2f042901281e215a200a190a160a120a1001fa17]⟩,⟨2,0x4a6255788bf288,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013a02]⟩,⟨2,0x7f9a09fc67968,0x1001210100110,[.raw 2 0x1f777d7 10 0x1390132013106013a02]⟩,⟨2,0xd849632a4cd4c,0x2001010101110,[.raw 2 0x3f77757 6 0x13902012f02]⟩,⟨2,0x62c848bb826624,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13338eec129450,0x110101011102,[.raw 2 0x35ddd5f 29 0x193a0a3605350534052f052e0e21022006180211060e2d170137020c04]⟩,⟨2,0x5daa757e19244,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xbacf38c51312c,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013902]⟩,⟨2,0x262981a7e57990,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a0201390132013006]⟩,⟨2,0xa31adde187de8,0x1011010200011,[.raw 2 0x1d77ff5 12 0x137020c020a06012b020604]⟩,⟨2,0x13c5b40de468ec,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xba99c05186910,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xad82a0eb5e2e8,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7653.length) := [(0x51c1c1f033de0,6,39),(0x99d728c57d7710,12,14),(0x270b593006b6eb0,12,24),(0x2315a4f41b1860,13,13),(0x7dc08ce34faf8,13,14),(0x37ae238f60e168,13,29),(0x9661901445b284,13,57),(0x1c5363a5b29aa80,14,36),(0x3955654e3fc784,14,48),(0x916bf27f04f190,14,49),(0x3e34c75ca7d866,14,52),(0x19342d889858598,14,57),(0x56e50c50202dc4,14,58),(0x5ccb7010a3cd68,17,36),(0x7606bdfff02820,17,47),(0x6e399a361d13ac,20,49),(0x47db3366c5b4f0,21,52),(0xf040cd238a4e0,22,58),(0x1fff9c26bad0b0,23,47),(0xa8eab9d7057808,24,25),(0xc377d802762ad0,24,36),(0x191b40796cdcf4,24,39),(0x9e1da1409088e4,24,43),(0x3e98f6baa61034,24,51),(0x6d950851ff79ac,24,53),(0x1a4b332f6614478,24,55),(0x161d44fcdc2e8,24,57),(0x1ce2cb383fa3678,24,58),(0xacc0a0390ac98,25,29),(0x381a737331b724,26,47),(0x28c20c7fb16fd6,28,52),(0x1b13ebc44df9c,29,39),(0xbd14f01b0c72f8,29,49),(0xf91807fdf93ae6,29,52),(0x325ea79983904c,31,47),(0x6f5637cbbd3e4,31,53),(0x78ab927186d364,31,58),(0xb2a9ee6574e20,32,32),(0xfa21513b07a18,32,33),(0x94c58938e780a8,32,36),(0x78048be4e498cc,32,46),(0xf06d9221fb0f38,32,52),(0x6731b19a871128,33,35),(0x11e24c46e701360,33,36),(0x35586d2f3f3a4,33,39),(0x52ce0864792a9c,33,43),(0x3275084c6b307c,33,47),(0x13f3ec5eedfdd0,33,48),(0x70cd965b8bcefc,33,49),(0x1138c68dfcdaa08,35,52),(0x3d8a894d67a0f4,35,54),(0x335564fc8578c20,36,53),(0xd7b8d8b80d4f04,36,54),(0x13d398c6b052fc,40,58),(0x40b197e3e3ee1,42,52),(0xe87c3ce437d256,43,43),(0x690f3f8c05ac82,43,53),(0x5c879787339ec6,43,54),(0x4fa5c23df5734c,43,56),(0x6784f6181feda2,46,46),(0x565ecc8d9d8037,46,52),(0xaa4b9df9109f5e,46,53),(0x349aeadf383b52,47,47),(0x9558db03ac0f72,47,52),(0xbaf5dbf1eef7ea,47,53),(0x298840b10c33cc,47,54),(0xbdf92acfaeab9e,47,58),(0x42f0687f6b9c6e,48,48),(0x1e54e45da54130c,48,52),(0x5db19b3cfeebf6,48,53),(0x47b146cfbfe0dc,48,57),(0xefac2e34e90f76,48,58),(0x5bbb11a96f5c08,49,57),(0xae88994c00d7b,51,52),(0x5f178833576499,52,54),(0xfdaff6fa98fe78,53,54),(0x1e78b5b96ce834c,53,57),(0x19d3a19ec29ed5a,53,58),(0xb73c689a1f7a2e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t7653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7653

namespace W113Vega13.C00.N7654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x162e8011,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13a020537052f192e01280a2102200a190a031e11]⟩,⟨2,0x7466f75,0x1001010201110,[.raw 2 0x1f77f57 30 0x13902019637323601af2f042901281e215a200a190a160a120a1001fa17]⟩,⟨2,0x13ca124e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb61388,0x110100010112,[.raw 2 0x35dfdd7 14 0x1380130012f0203080134020304]⟩,⟨2,0x6d9a386,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x22dae58,0x110101211001,[.raw 2 0x35ddd7d 21 0x537052f192e01280a2102200a190a031e11013a02]⟩,⟨2,0x9e62c6,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7654.length) := [(0x272f3,0,0),(0x4dec9,0,1),(0x4dd73,0,2),(0x4e10c,0,3),(0x4dd2d,0,4),(0x4ddd6,0,5),(0x4e292,0,6),(0x4e8ed,0,7),(0x4da7e,0,8),(0x4e413,0,9),(0x4e79f,0,10),(0x4e2df,0,11),(0x4e074,0,12),(0x26de1,1,1),(0x4dda2,1,2),(0x4e126,1,3),(0x4e07c,1,4),(0x4dbf9,1,5),(0x4e06f,1,6),(0x4e772,1,7),(0x4e4c5,1,8),(0x4e40a,1,9),(0x4e92e,1,10),(0x4e528,1,11),(0x4da0d,1,12),(0x26e7f,2,2),(0x4e169,2,3),(0x4e375,2,4),(0x4dd8b,2,5),(0x4e16c,2,6),(0x4e6ff,2,7),(0x4e5ef,2,8),(0x4e6ab,2,9),(0x4e6de,2,10),(0x4e0b2,2,11),(0x4d944,2,12),(0x270b2,3,3),(0xc5f0f071,3,4),(0x4e16c,3,5),(0x4e139,3,6),(0x4e172,3,7),(0x4e167,3,8),(0x4e16f,3,9),(0x4e149,3,10),(0x4e14b,3,11),(0x4e16f,3,12),(0x108643eb,3,15),(0xbe4ce6,3,17),(0x415dd7f1,3,23),(0x882b8a2,3,24),(0x2cb01c2,3,27),(0x6adf7963,3,33),(0xa2c2c80,3,38),(0x83b3e8a4,3,43),(0x15c6c013c,3,47),(0x92d3410b,3,50),(0xf80d9a7a,3,54),(0x27179,4,4),(0x4e1b9,4,5),(0x4e0d5,4,6),(0x4ddbb,4,7),(0x4e6d1,4,8),(0x4de80,4,9),(0x4e0bc,4,10),(0x4e36c,4,11),(0x4e0d2,4,12),(0x27063,5,5),(0x4e46e,5,6),(0x4e68b,5,7),(0x4e415,5,8),(0x4e5e9,5,9),(0x4e46e,5,10),(0x4e048,5,11),(0x4da5a,5,12),(0x2714c,6,6),(0x4df51,6,7),(0x4e0b7,6,8),(0x4e05d,6,9),(0x4df01,6,10),(0x4dfdf,6,11),(0x4e148,6,12),(0x1cccdc5,6,29),(0x13e92c03,6,54),(0x67d8cbba,6,55),(0x26c1b,7,7),(0x4da04,7,8),(0x4da41,7,9),(0x4d9ed,7,10),(0x4e1bd,7,11),(0x4ec5b,7,12),(0x274e6,8,8),(0x4ddce,8,9),(0x4da9e,8,10),(0x4dfd4,8,11),(0x4e2bb,8,12),(0x26d2e,9,9),(0x4dbf2,9,10),(0x4e32a,9,11),(0x4e9fe,9,12),(0x26c6e,10,10),(0x4e120,10,11),(0x4eb48,10,12),(0x51e14bf1,10,52),(0x26ef1,11,11),(0x4e358,11,12),(0x26ae3,12,12),(0xe9498a51,12,53),(0xee3d41,13,24),(0x315c6f,13,33),(0x6bcc38a2,14,36),(0x9e8f607,14,48),(0x24f84656,14,52),(0xf0a42b5,20,43),(0x2951942,20,48),(0xa95c31a,24,25),(0x82f95e4a,24,35),(0x7dde9fe0,24,36),(0x2920c33,24,39),(0x5a65c812,24,47),(0x4e924ddc,24,55),(0xa05ca10,24,57),(0x8f69c57,25,47),(0xc7e8d9d,25,54),(0xc2fe737,29,36),(0x1f445b08,29,47),(0x1be5185b,29,48),(0xbf40e9c,29,49),(0x323b5242,29,52),(0x718a9cf,32,33),(0x1067236b,32,36),(0x49f6d039,32,47),(0x31d9101,33,35),(0x2b9294d2,33,36),(0xe503c6,33,39),(0x4c56e,33,43),(0x14d41150,33,47),(0x27f7610f,33,49),(0x9d4d20b,33,51),(0x1c4c4e4f,33,52),(0x169b17d0,33,53),(0x4f17c8e7,36,46),(0x59d82e7d,36,53),(0xe161a7e6,36,54),(0x63a44379,43,47),(0x2419db33,43,53),(0x31650844,43,54),(0x3c8fb005,45,47),(0x210090f6,46,52),(0x2e87129c,46,53),(0x409307e3,47,47),(0x161105fc,47,50),(0x5c737d1f,47,52),(0x4ff8e269,47,55),(0x3b12331,48,53),(0x3b4bb60,48,57),(0x1196b1fd,49,52),(0x3eea5804,52,53),(0x930fe23,52,54),(0xe44128d,53,53),(0x18953462,53,54),(0x4a48bf9,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb9fdc,![15,8,28,0,-10,24,-4,-39,-16,-33,-40,18,25]),(0x579ed,![2,-40,-9,0,-7,30,-9,-18,8,-5,2,2,-39]),(0xab8b5f,![2,2,2,0,0,2,-1,-4,0,-2,-2,-1,3]),(78380,![16,24,16,0,-3,20,-6,-40,-3,-20,-20,-14,32]),(0x2e3b448,![2,-2,2,0,-2,2,2,0,-2,-4,2,0,-3]),(0x6951101,![2,4,0,0,-2,-4,-1,3,-3,0,3,1,3]),(0x64a05,![24,40,3,0,-18,-38,-7,28,-29,-2,27,6,28]),(0x226a85,![2,-38,5,0,-15,20,3,-8,-7,-10,10,17,-40]),(0x88591,![30,-2,-6,0,-14,-16,-21,15,-40,9,15,18,11]),(0x2f64b3,![8,-14,-19,0,8,-13,-2,10,5,27,7,3,-40]),(0xce2c1,![1,6,-16,0,24,-40,-4,35,-8,30,23,2,1]),(0x5dbfd,![10,40,3,0,22,4,-4,-7,-14,10,-32,-30,22]),(0x176700,![32,-12,-12,0,-25,13,15,14,-40,5,1,-5,6])]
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
theorem conclusion : AffineWireTree.Solves t7654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7654

namespace W113Vega13.C00.N7656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,12409,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,14967,0x1001010100102,[.raw 2 0x1f777df 25 0x136020c040539052f0a2402210220041d021928030a011413]⟩,⟨2,0x3bb21,0x1001010101102,[.raw 2 0x1f7775f 25 0x136020c0203060539052f0a2402210220041d02190a011411]⟩,⟨2,7856,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b022d38193301270a1d0a1908140813120e080d0a0c7315]⟩,⟨2,0x2e864,0x110101011102,[.raw 2 0x35ddd5f 27 0x23381e36142f20210c200a1d101804160411020e55150137020c04]⟩,⟨2,91922,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,7494,0x1011010200011,[.raw 2 0x1d77ff5 27 0xa3905370535053405320a23041d02160414140c1415012b020604]⟩,⟨2,14190,0x1211011000011,[.raw 2 0x1d75ff5 25 0x2d38193301270a1d0a1908140813120e080d0a0c7315012b02]⟩,⟨2,28599,0x1011011200011,[.raw 2 0x1d75ff5 17 0x538052e021d0419021502140a0d012b02]⟩,⟨2,99101,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110139020604]⟩,⟨2,0x2ce81,0x110021000011,[.raw 2 0x35fdff5 24 0x139020604012a01290128012701261421141a461801af11]⟩,⟨2,0x197ff,0x1110101010002,[.raw 2 0x15dddff 10 0x12f0201360203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7656.length) := [(2833,0,0),(5186,0,1),(5317,0,2),(5160,0,3),(4546,0,4),(5456,0,5),(5162,0,6),(5705,0,7),(4438,0,8),(5589,0,9),(4661,0,10),(4427,0,11),(5194,0,12),(2608,1,1),(4984,1,2),(5103,1,3),(5043,1,4),(5241,1,5),(5105,1,6),(5317,1,7),(4967,1,8),(5350,1,9),(4943,1,10),(4948,1,11),(5211,1,12),(3412,2,2),(5175,2,3),(4730,2,4),(4827,2,5),(5220,2,6),(4713,2,7),(5510,2,8),(4309,2,9),(5859,2,10),(5145,2,11),(4848,2,12),(2570,3,3),(5206,3,4),(5148,3,5),(5094,3,6),(5130,3,7),(5172,3,8),(5124,3,9),(5136,3,10),(5105,3,11),(5119,3,12),(78386,3,14),(0x31624,3,15),(0xc91ae,3,16),(14589,3,22),(0x361ce,3,24),(14110,3,26),(0x1c4d8,3,33),(0x249cb0,3,43),(0x44e29,3,47),(0x144124,3,48),(0x51f55c,3,53),(3084,4,4),(4531,4,5),(4970,4,6),(4516,4,7),(5899,4,8),(4300,4,9),(5408,4,10),(6099,4,11),(5333,4,12),(2829,5,5),(5221,5,6),(5776,5,7),(4515,5,8),(6020,5,9),(4674,5,10),(4446,5,11),(5138,5,12),(2589,6,6),(5134,6,7),(5097,6,8),(5196,6,9),(5196,6,10),(5061,6,11),(5039,6,12),(0x9417c,6,29),(44057,6,39),(0x14a6e9,6,46),(0x3b60a,6,57),(3043,7,7),(4151,7,8),(6238,7,9),(4250,7,10),(4109,7,11),(5348,7,12),(3096,8,8),(4011,8,9),(5938,8,10),(6212,8,11),(5002,8,12),(3326,9,9),(4189,9,10),(4053,9,11),(5300,9,12),(0x46333,9,52),(0x100534,9,55),(2973,10,10),(5909,10,11),(4899,10,12),(749,10,39),(3144,11,11),(5005,11,12),(2661,12,12),(0x722fe,12,14),(0x4ca35,12,25),(0x4ca22b,12,53),(0x34d70,12,54),(0x18aad,13,52),(0x97aca,13,55),(98738,14,55),(13388,14,56),(0x5956c,14,57),(32485,17,20),(37218,17,52),(39109,17,55),(18197,17,56),(3750,20,24),(5592,20,39),(0x3e4a7,20,43),(22271,21,39),(0x24ab2,21,56),(2515,22,56),(2178,24,24),(0x4051a,24,29),(0x8a982,24,36),(0x2d3a0,24,53),(0x3a794,25,29),(92981,25,57),(0x19334,27,57),(0x43262,29,29),(0xd97b9,29,36),(24787,29,39),(0x82f2d,29,56),(0x4c1d4,29,57),(7794,31,57),(0x19ca7,32,49),(92244,32,56),(12390,33,39),(0x7c24e,33,56),(0x14fc27,35,52),(89856,35,54),(290,35,56),(0xd1f29,36,53),(0xd6b5f,36,54),(5282,39,52),(21858,39,53),(6477,39,54),(21051,39,56),(29321,39,57),(0x2928f,44,57),(0x833f9,46,49),(0xc3412,46,54),(0x7c342,49,53),(0x3e5fe,51,52),(0x37d2c,51,55),(0x3b857,52,53),(0xc9439,53,54),(0x18fea1,53,55),(0x4157a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83655,![0,1,1,0,-1,3,0,-3,-4,-1,-3,4,1]),(0x2cfda,![1,0,4,0,-2,0,0,0,0,-1,1,-1,-1]),(444,![13,-3,40,0,-20,1,4,-1,-4,-8,10,-12,-8]),(342,![21,15,20,0,37,-26,-25,21,-4,-24,-23,-17,40]),(2134,![20,6,-15,0,-24,23,1,33,-34,40,-28,-35,5])]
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
theorem conclusion : AffineWireTree.Solves t7656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7656

namespace W113Vega13.C00.N7658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x228a6,0x1210101110,[.raw 2 0x3f77757 12 0x13901370131020308012f02]⟩,⟨2,88724,0x1110201011001,[.raw 2 0x15fdd7d 12 0x12f02030401390137013106]⟩,⟨2,0x3f5b1,0x110101011102,[.raw 2 0x35ddd5f 37 0x2339018c3801a03623355a2f232e032601ac210620221d081c2a180e11039a1b0137020c04]⟩,⟨2,0x258f3,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,15777,0x1001120110100,[.raw 2 0x1f5f5df 12 0x1390131012d06013a020304]⟩,⟨2,0x40c8f,0x1211011000011,[.raw 2 0x1d75ff5 25 0x2d38193301270a1d0a1908140813120e080d0a0c7315012b02]⟩,⟨2,43625,0x1011010200011,[.raw 2 0x1d77ff5 23 0x53814370a35052e061d02150214280c1411012b020604]⟩,⟨2,5065,0x1011011200011,[.raw 2 0x1d75ff5 17 0x538052e021d0419021502140a0d012b02]⟩,⟨2,26623,0x110010000211,[.raw 2 0x35f7ff5 6 0x13002013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7658.length) := [(878,0,0),(1644,0,1),(1326,0,2),(1578,0,3),(2062,0,4),(1268,0,5),(1334,0,6),(1594,0,7),(1314,0,8),(1301,0,9),(1143,0,10),(1543,0,11),(2012,0,12),(780,1,1),(1399,1,2),(1514,1,3),(1827,1,4),(1432,1,5),(1406,1,6),(1467,1,7),(1451,1,8),(1443,1,9),(1253,1,10),(1517,1,11),(1703,1,12),(0x32899,1,54),(829,2,2),(1446,2,3),(1104,2,4),(1700,2,5),(1632,2,6),(1367,2,7),(1568,2,8),(1505,2,9),(1689,2,10),(1597,2,11),(1075,2,12),(743,3,3),(1559,3,4),(1439,3,5),(1483,3,6),(1517,3,7),(1478,3,8),(1533,3,9),(1485,3,10),(1450,3,11),(1563,3,12),(0x16f8e0,3,24),(0x9697c,3,29),(0x59fcd,3,32),(0x1148fd,3,33),(0x1fe752,3,36),(0x21beae,3,43),(0x2b24b9,3,49),(0x3aef4c,3,53),(0x26366,3,54),(0x15bce2,3,55),(0xaf711,3,56),(0x3cd73b,3,58),(1329,4,4),(1153,4,5),(1217,4,6),(1536,4,7),(1137,4,8),(1282,4,9),(641,4,10),(1506,4,11),(2346,4,12),(929,5,5),(1646,5,6),(1231,5,7),(1581,5,8),(1478,5,9),(1468,5,10),(1641,5,11),(977,5,12),(774,6,6),(1456,6,7),(1588,6,8),(1531,6,9),(1661,6,10),(1521,6,11),(1222,6,12),(0x18d474,6,29),(0xc501c,6,46),(870,7,7),(1528,7,8),(1653,7,9),(1725,7,10),(1313,7,11),(1818,7,12),(811,8,8),(1720,8,9),(1804,8,10),(1401,8,11),(1290,8,12),(980,9,9),(1808,9,10),(1174,9,11),(1597,9,12),(0x17cb26,9,55),(1253,10,10),(1282,10,11),(1087,10,12),(885,11,11),(1239,11,12),(1233,12,12),(0x7b374,12,33),(0x23069d,12,56),(0x1744a6,12,58),(0xc0a1d,13,55),(87843,14,20),(0x39cff,14,55),(67841,17,53),(51162,20,33),(0x39398,20,49),(0x4b509,20,54),(42393,20,58),(0x55117,22,56),(20552,23,29),(54101,24,32),(37859,24,33),(0x28081,24,36),(0x34172,24,46),(78214,25,29),(0x42e14,25,55),(70065,29,30),(55533,29,31),(37879,29,33),(0x9fc28,29,36),(0x34e61,29,43),(15618,29,53),(0x37182,29,55),(0x8f9af,29,56),(0x57926,29,58),(0x4df9b,32,36),(22477,32,46),(49444,32,49),(0x47801,33,36),(0xa8dd3,33,46),(82967,33,49),(90007,33,57),(0x5c6fc,35,55),(0x118d4f,35,56),(0x2b8062,36,53),(0x146a13,36,54),(45892,39,53),(1020,39,54),(51136,39,55),(27483,39,58),(0x52869,43,57),(0x6e715,46,58),(0x2c194,47,57),(33666,48,57),(72815,49,53),(95415,49,57),(0x76e8a,51,55),(0x57a98,52,53),(8247,53,54),(0x1cd658,53,55),(0x4e157,53,56),(0x355d5,54,56),(0x16c2e0,54,58),(0x6177b,56,56),(0xc34b0,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(659,![19,10,-8,0,37,-3,-8,-8,-15,-19,-40,12,17]),(24290,![0,4,1,0,-1,-2,0,1,-2,2,1,0,4]),(0x6a9df,![1,0,2,0,-1,-2,0,0,0,-4,2,2,-1]),(2189,![16,6,-17,4,24,-27,-9,20,-4,10,3,-16,40]),(52203,![2,-2,0,-3,-4,-1,3,1,-4,-1,3,2,2]),(0x19780,![4,-2,-2,0,3,0,-2,-2,-3,-1,-1,1,4]),(1804,![7,-40,3,0,11,38,-13,-37,23,-23,-9,-7,-38]),(1556,![12,-8,9,0,-25,-15,4,8,-12,-40,28,23,-13])]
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
theorem conclusion : AffineWireTree.Solves t7658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7658

namespace W113Vega13.C00.N7659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,46208,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x309d5,0x110101011102,[.raw 2 0x35ddd5f 33 0x1af3a01fa3802de3601af2f04280b260386211e201e1d1e1806eb150137020c04]⟩,⟨2,46190,0x1001010100012,[.raw 2 0x1f777f7 33 0x137020c0401af3a01fa3802de3601af2f04280b260386211e201e1d1e1806eb15]⟩,⟨2,0x2422b,0x1210101110,[.raw 2 0x3f77757 12 0x13901370131020308012f02]⟩,⟨2,46388,0x110101010112,[.raw 2 0x35dddd7 33 0xa3a05360f3105300a2f0c210420021d061902150213020e2319013a0138013706]⟩,⟨2,0x26537,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,68567,0x1110201011001,[.raw 2 0x15fdd7d 12 0x12f02030401390137013106]⟩,⟨2,0x33a37,0x1211011000011,[.raw 2 0x1d75ff5 25 0x2d38193301270a1d0a1908140813120e080d0a0c7315012b02]⟩,⟨2,38974,0x1011010200011,[.raw 2 0x1d77ff5 23 0x53814370a35052e061d02150214280c1411012b020604]⟩,⟨2,16159,0x1011011200011,[.raw 2 0x1d75ff5 17 0x538052e021d0419021502140a0d012b02]⟩,⟨2,21884,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020604013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7659.length) := [(3362,0,0),(5188,0,1),(5147,0,2),(4916,0,3),(7227,0,4),(3388,0,5),(3370,0,6),(5171,0,7),(4984,0,8),(2962,0,9),(4429,0,10),(4111,0,11),(5694,0,12),(2369,1,1),(4854,1,2),(4687,1,3),(4040,1,4),(5540,1,5),(4600,1,6),(4779,1,7),(4685,1,8),(4634,1,9),(4447,1,10),(4927,1,11),(4494,1,12),(0xa8c73,1,24),(0x6f1ac,1,56),(2943,2,2),(4866,2,3),(4672,2,4),(4602,2,5),(4674,2,6),(4611,2,7),(5061,2,8),(4186,2,9),(5390,2,10),(4646,2,11),(5006,2,12),(2445,3,3),(4827,3,4),(5019,3,5),(4906,3,6),(4731,3,7),(4880,3,8),(4699,3,9),(4814,3,10),(4954,3,11),(4756,3,12),(0xd3531,3,24),(0x4c005,3,29),(0xc2c6b,3,32),(0xa92ab,3,33),(0x3f30bc,3,36),(0x143c1a,3,43),(0x280c1,3,46),(0x253b0,3,49),(0xacdab,3,53),(0x1489a5,3,54),(0xb07e8,3,55),(3740,4,4),(4401,4,5),(3563,4,6),(4114,4,7),(4793,4,8),(2041,4,9),(3756,4,10),(4762,4,11),(4987,4,12),(2358,5,5),(5575,5,6),(5377,5,7),(4712,5,8),(6591,5,9),(5432,5,10),(5173,5,11),(5188,5,12),(3136,6,6),(4648,6,7),(4976,6,8),(6406,6,9),(5481,6,10),(5311,6,11),(4393,6,12),(0x1f0687,6,29),(0x21e22,6,32),(0x6fb0b,6,36),(48315,6,39),(0x12408c,6,46),(2563,7,7),(4936,7,8),(4913,7,9),(4393,7,10),(4644,7,11),(4437,7,12),(2596,8,8),(4749,8,9),(5034,8,10),(4572,8,11),(4803,8,12),(3663,9,9),(5057,9,10),(5442,9,11),(3782,9,12),(0x7fbc6,9,55),(2663,10,10),(5008,10,11),(4476,10,12),(2727,11,11),(4935,11,12),(2304,12,12),(0x26342f,12,56),(0xc0644,13,55),(0x2ae47,13,56),(0x4a331,14,55),(0x3c9fb,14,56),(0x31fba,17,53),(25719,20,33),(2788,20,49),(0x18d37,20,54),(8772,24,29),(0x3ca09,24,36),(63296,24,55),(0x2bbd7,24,58),(562,25,25),(66804,25,29),(0x1fcca,25,55),(30521,25,58),(26656,29,32),(0x1ca48,29,33),(0xa3c9c,29,36),(0x359dc,29,43),(26899,29,49),(4639,29,53),(0x5aa41,29,55),(0x5fc1c,29,56),(35105,32,32),(0x55773,32,36),(0x280ae,32,49),(0x499df,33,36),(0x31cba,33,46),(0xa4dcf,33,49),(40701,33,53),(0xab73e,33,56),(0x7bd81,33,58),(0x567a4,35,56),(0x27b6f4,36,53),(0x1a0364,36,54),(16003,39,49),(29673,39,53),(34839,39,54),(25518,39,55),(0xd9fca,43,58),(0x11617f,44,55),(0x6997e,46,49),(0x61143,48,58),(0x2e044,49,49),(0x36166,49,54),(0x5dbcc,51,55),(0x7abb3,51,56),(0x27ddb7,53,55),(0x1e271c,53,56),(0x62734,53,58),(0x6401d,56,56),(0xf80b2,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47,![14,-15,15,-2,-19,-15,12,15,36,0,15,-40,-14]),(1809,![25,-40,-2,-7,-10,34,5,-34,1,-35,-16,9,-30]),(170,![40,9,4,0,37,-23,-37,10,0,-40,-15,-15,15]),(70915,![2,-3,-3,-3,1,-1,2,-1,0,2,0,0,4]),(0x252cd,![1,3,0,0,1,-1,0,-1,-2,0,-2,1,4]),(2642,![0,7,40,-1,-18,-7,-4,-9,1,-13,24,-4,8]),(1099,![23,-27,4,0,34,0,1,-29,3,-40,-3,6,-6])]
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
theorem conclusion : AffineWireTree.Solves t7659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7659

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7659 : AffineWireTree.Solves t7659 goal := N7659.conclusion
theorem solve7658 : AffineWireTree.Solves t7658 goal := N7658.conclusion
theorem solve7657 : AffineWireTree.Solves t7657 goal := AffineWireTree.combine t7657 l7657 goal solve7658 solve7659
theorem solve7656 : AffineWireTree.Solves t7656 goal := N7656.conclusion
theorem solve7655 : AffineWireTree.Solves t7655 goal := AffineWireTree.combine t7655 l7655 goal solve7656 solve7657
theorem solve7654 : AffineWireTree.Solves t7654 goal := N7654.conclusion
theorem solve7653 : AffineWireTree.Solves t7653 goal := N7653.conclusion
theorem solve7652 : AffineWireTree.Solves t7652 goal := AffineWireTree.combine t7652 l7652 goal solve7653 solve7654
theorem solve7651 : AffineWireTree.Solves t7651 goal := N7651.conclusion
theorem solve7650 : AffineWireTree.Solves t7650 goal := AffineWireTree.combine t7650 l7650 goal solve7651 solve7652
theorem solve7649 : AffineWireTree.Solves t7649 goal := AffineWireTree.combine t7649 l7649 goal solve7650 solve7655
theorem solve7648 : AffineWireTree.Solves t7648 goal := N7648.conclusion
theorem solve7647 : AffineWireTree.Solves t7647 goal := N7647.conclusion
theorem solve7646 : AffineWireTree.Solves t7646 goal := N7646.conclusion
theorem solve7645 : AffineWireTree.Solves t7645 goal := N7645.conclusion
theorem solve7644 : AffineWireTree.Solves t7644 goal := AffineWireTree.combine t7644 l7644 goal solve7645 solve7646
theorem solve7643 : AffineWireTree.Solves t7643 goal := N7643.conclusion
theorem solve7642 : AffineWireTree.Solves t7642 goal := AffineWireTree.combine t7642 l7642 goal solve7643 solve7644
theorem solve7641 : AffineWireTree.Solves t7641 goal := N7641.conclusion
theorem solve7640 : AffineWireTree.Solves t7640 goal := AffineWireTree.combine t7640 l7640 goal solve7641 solve7642
theorem solve7639 : AffineWireTree.Solves t7639 goal := N7639.conclusion
theorem solve7638 : AffineWireTree.Solves t7638 goal := AffineWireTree.combine t7638 l7638 goal solve7639 solve7640
theorem solve7637 : AffineWireTree.Solves t7637 goal := AffineWireTree.combine t7637 l7637 goal solve7638 solve7647
theorem solve7636 : AffineWireTree.Solves t7636 goal := N7636.conclusion
theorem solve7635 : AffineWireTree.Solves t7635 goal := AffineWireTree.combine t7635 l7635 goal solve7636 solve7637
theorem solve7634 : AffineWireTree.Solves t7634 goal := AffineWireTree.combine t7634 l7634 goal solve7635 solve7648
theorem solve7633 : AffineWireTree.Solves t7633 goal := AffineWireTree.combine t7633 l7633 goal solve7634 solve7649
theorem solve7632 : AffineWireTree.Solves t7632 goal := N7632.conclusion
theorem solve7631 : AffineWireTree.Solves t7631 goal := N7631.conclusion
theorem solve7630 : AffineWireTree.Solves t7630 goal := AffineWireTree.combine t7630 l7630 goal solve7631 solve7632
theorem solve7629 : AffineWireTree.Solves t7629 goal := N7629.conclusion
theorem solve7628 : AffineWireTree.Solves t7628 goal := N7628.conclusion
theorem solve7627 : AffineWireTree.Solves t7627 goal := N7627.conclusion
theorem solve7626 : AffineWireTree.Solves t7626 goal := AffineWireTree.combine t7626 l7626 goal solve7627 solve7628
theorem solve7625 : AffineWireTree.Solves t7625 goal := N7625.conclusion
theorem solve7624 : AffineWireTree.Solves t7624 goal := N7624.conclusion
theorem solve7623 : AffineWireTree.Solves t7623 goal := AffineWireTree.combine t7623 l7623 goal solve7624 solve7625
theorem solve7622 : AffineWireTree.Solves t7622 goal := AffineWireTree.combine t7622 l7622 goal solve7623 solve7626
theorem solve7621 : AffineWireTree.Solves t7621 goal := N7621.conclusion
theorem solve7620 : AffineWireTree.Solves t7620 goal := AffineWireTree.combine t7620 l7620 goal solve7621 solve7622
theorem solve7619 : AffineWireTree.Solves t7619 goal := AffineWireTree.combine t7619 l7619 goal solve7620 solve7629
theorem solve7618 : AffineWireTree.Solves t7618 goal := AffineWireTree.combine t7618 l7618 goal solve7619 solve7630
theorem solve7617 : AffineWireTree.Solves t7617 goal := N7617.conclusion
theorem solve7616 : AffineWireTree.Solves t7616 goal := N7616.conclusion
theorem solve7615 : AffineWireTree.Solves t7615 goal := AffineWireTree.combine t7615 l7615 goal solve7616 solve7617
theorem solve7614 : AffineWireTree.Solves t7614 goal := N7614.conclusion
theorem solve7613 : AffineWireTree.Solves t7613 goal := N7613.conclusion
theorem solve7612 : AffineWireTree.Solves t7612 goal := AffineWireTree.combine t7612 l7612 goal solve7613 solve7614
theorem solve7611 : AffineWireTree.Solves t7611 goal := AffineWireTree.combine t7611 l7611 goal solve7612 solve7615
theorem solve7610 : AffineWireTree.Solves t7610 goal := N7610.conclusion
theorem solve7609 : AffineWireTree.Solves t7609 goal := N7609.conclusion
theorem solve7608 : AffineWireTree.Solves t7608 goal := AffineWireTree.combine t7608 l7608 goal solve7609 solve7610
theorem solve7607 : AffineWireTree.Solves t7607 goal := N7607.conclusion
theorem solve7606 : AffineWireTree.Solves t7606 goal := N7606.conclusion
theorem solve7605 : AffineWireTree.Solves t7605 goal := AffineWireTree.combine t7605 l7605 goal solve7606 solve7607
theorem solve7604 : AffineWireTree.Solves t7604 goal := N7604.conclusion
theorem solve7603 : AffineWireTree.Solves t7603 goal := AffineWireTree.combine t7603 l7603 goal solve7604 solve7605
theorem solve7602 : AffineWireTree.Solves t7602 goal := AffineWireTree.combine t7602 l7602 goal solve7603 solve7608
theorem solve7601 : AffineWireTree.Solves t7601 goal := AffineWireTree.combine t7601 l7601 goal solve7602 solve7611
theorem solve7600 : AffineWireTree.Solves t7600 goal := AffineWireTree.combine t7600 l7600 goal solve7601 solve7618
theorem solve7599 : AffineWireTree.Solves t7599 goal := AffineWireTree.combine t7599 l7599 goal solve7600 solve7633
theorem solve7598 : AffineWireTree.Solves t7598 goal := N7598.conclusion
theorem solve7597 : AffineWireTree.Solves t7597 goal := N7597.conclusion
theorem solve7596 : AffineWireTree.Solves t7596 goal := AffineWireTree.combine t7596 l7596 goal solve7597 solve7598
theorem solve7595 : AffineWireTree.Solves t7595 goal := N7595.conclusion
theorem solve7594 : AffineWireTree.Solves t7594 goal := AffineWireTree.combine t7594 l7594 goal solve7595 solve7596
theorem solve7593 : AffineWireTree.Solves t7593 goal := N7593.conclusion
theorem solve7592 : AffineWireTree.Solves t7592 goal := AffineWireTree.combine t7592 l7592 goal solve7593 solve7594
theorem solve7591 : AffineWireTree.Solves t7591 goal := N7591.conclusion
theorem solve7590 : AffineWireTree.Solves t7590 goal := N7590.conclusion
theorem solve7589 : AffineWireTree.Solves t7589 goal := AffineWireTree.combine t7589 l7589 goal solve7590 solve7591
theorem solve7588 : AffineWireTree.Solves t7588 goal := N7588.conclusion
theorem solve7587 : AffineWireTree.Solves t7587 goal := N7587.conclusion
theorem solve7586 : AffineWireTree.Solves t7586 goal := N7586.conclusion
theorem solve7585 : AffineWireTree.Solves t7585 goal := N7585.conclusion
theorem solve7584 : AffineWireTree.Solves t7584 goal := AffineWireTree.combine t7584 l7584 goal solve7585 solve7586
theorem solve7583 : AffineWireTree.Solves t7583 goal := AffineWireTree.combine t7583 l7583 goal solve7584 solve7587
theorem solve7582 : AffineWireTree.Solves t7582 goal := AffineWireTree.combine t7582 l7582 goal solve7583 solve7588
theorem solve7581 : AffineWireTree.Solves t7581 goal := N7581.conclusion
theorem solve7580 : AffineWireTree.Solves t7580 goal := AffineWireTree.combine t7580 l7580 goal solve7581 solve7582
theorem solve7579 : AffineWireTree.Solves t7579 goal := AffineWireTree.combine t7579 l7579 goal solve7580 solve7589
theorem solve7578 : AffineWireTree.Solves t7578 goal := AffineWireTree.combine t7578 l7578 goal solve7579 solve7592
theorem solve7577 : AffineWireTree.Solves t7577 goal := N7577.conclusion
theorem solve7576 : AffineWireTree.Solves t7576 goal := N7576.conclusion
theorem solve7575 : AffineWireTree.Solves t7575 goal := N7575.conclusion
theorem solve7574 : AffineWireTree.Solves t7574 goal := N7574.conclusion
theorem solve7573 : AffineWireTree.Solves t7573 goal := AffineWireTree.combine t7573 l7573 goal solve7574 solve7575
theorem solve7572 : AffineWireTree.Solves t7572 goal := N7572.conclusion
theorem solve7571 : AffineWireTree.Solves t7571 goal := N7571.conclusion
theorem solve7570 : AffineWireTree.Solves t7570 goal := N7570.conclusion
theorem solve7569 : AffineWireTree.Solves t7569 goal := AffineWireTree.combine t7569 l7569 goal solve7570 solve7571
theorem solve7568 : AffineWireTree.Solves t7568 goal := AffineWireTree.combine t7568 l7568 goal solve7569 solve7572
theorem solve7567 : AffineWireTree.Solves t7567 goal := AffineWireTree.combine t7567 l7567 goal solve7568 solve7573
theorem solve7566 : AffineWireTree.Solves t7566 goal := AffineWireTree.combine t7566 l7566 goal solve7567 solve7576
theorem solve7565 : AffineWireTree.Solves t7565 goal := AffineWireTree.combine t7565 l7565 goal solve7566 solve7577
theorem solve7564 : AffineWireTree.Solves t7564 goal := N7564.conclusion
theorem solve7563 : AffineWireTree.Solves t7563 goal := AffineWireTree.combine t7563 l7563 goal solve7564 solve7565
theorem solve7562 : AffineWireTree.Solves t7562 goal := N7562.conclusion
theorem solve7561 : AffineWireTree.Solves t7561 goal := N7561.conclusion
theorem solve7560 : AffineWireTree.Solves t7560 goal := N7560.conclusion
theorem solve7559 : AffineWireTree.Solves t7559 goal := AffineWireTree.combine t7559 l7559 goal solve7560 solve7561
theorem solve7558 : AffineWireTree.Solves t7558 goal := N7558.conclusion
theorem solve7557 : AffineWireTree.Solves t7557 goal := N7557.conclusion
theorem solve7556 : AffineWireTree.Solves t7556 goal := N7556.conclusion
theorem solve7555 : AffineWireTree.Solves t7555 goal := AffineWireTree.combine t7555 l7555 goal solve7556 solve7557
theorem solve7554 : AffineWireTree.Solves t7554 goal := AffineWireTree.combine t7554 l7554 goal solve7555 solve7558
theorem solve7553 : AffineWireTree.Solves t7553 goal := AffineWireTree.combine t7553 l7553 goal solve7554 solve7559
theorem solve7552 : AffineWireTree.Solves t7552 goal := AffineWireTree.combine t7552 l7552 goal solve7553 solve7562
theorem solve7551 : AffineWireTree.Solves t7551 goal := AffineWireTree.combine t7551 l7551 goal solve7552 solve7563
theorem solve7550 : AffineWireTree.Solves t7550 goal := AffineWireTree.combine t7550 l7550 goal solve7551 solve7578
theorem solve7549 : AffineWireTree.Solves t7549 goal := AffineWireTree.combine t7549 l7549 goal solve7550 solve7599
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
    have v7548 : Valid t7548 x := by
      refine push_valid 38 t7480 ⟨negLinear l7480, true⟩ x v7480 ?_
      change 0 < evalLinear (negLinear l7480) x
      rw [evalLinear_neg, e7480]
      exact neg_pos.mpr (hneg 4476 (by decide))
    have e7548 : evalLinear l7548 x = signedMass w 4833 := eval_mask w 4833 l7548 (by decide +kernel)
    have v7549 : Valid t7549 x := by
      refine push_valid 38 t7548 ⟨l7548, false⟩ x v7548 ?_
      change 0 ≤ evalLinear l7548 x
      rw [e7548]
      exact hpos 4833 (by decide)
    exact solve7549 x (fun j => hw.nonneg _) (weights_mass w hw) v7549
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
