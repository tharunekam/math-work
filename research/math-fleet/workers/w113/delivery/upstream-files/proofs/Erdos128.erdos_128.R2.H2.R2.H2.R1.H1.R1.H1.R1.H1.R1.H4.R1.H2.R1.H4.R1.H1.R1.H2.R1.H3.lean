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
def t7660 := AffineClosure.negative t7548 l7548
def l7660 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t7661 := AffineClosure.positive t7660 l7660
def l7661 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7662 := AffineClosure.positive t7661 l7661
def l7662 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t7663 := AffineClosure.positive t7662 l7662
def l7663 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t7664 := AffineClosure.positive t7663 l7663
def t7665 := AffineClosure.negative t7663 l7663
def l7665 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7666 := AffineClosure.positive t7665 l7665
def t7667 := AffineClosure.negative t7665 l7665
def l7667 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t7668 := AffineClosure.positive t7667 l7667
def t7669 := AffineClosure.negative t7667 l7667
def t7670 := AffineClosure.negative t7662 l7662
def l7670 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t7671 := AffineClosure.positive t7670 l7670
def l7671 : Linear 13 := ![1,1,1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t7672 := AffineClosure.positive t7671 l7671
def l7672 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7673 := AffineClosure.positive t7672 l7672
def l7673 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7674 := AffineClosure.positive t7673 l7673
def l7674 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t7675 := AffineClosure.positive t7674 l7674
def t7676 := AffineClosure.negative t7674 l7674
def l7676 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7677 := AffineClosure.positive t7676 l7676
def t7678 := AffineClosure.negative t7676 l7676
def t7679 := AffineClosure.negative t7673 l7673
def l7679 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t7680 := AffineClosure.positive t7679 l7679
def t7681 := AffineClosure.negative t7679 l7679
def t7682 := AffineClosure.negative t7672 l7672
def t7683 := AffineClosure.negative t7671 l7671
def l7683 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7684 := AffineClosure.positive t7683 l7683
def t7685 := AffineClosure.negative t7683 l7683
def t7686 := AffineClosure.negative t7670 l7670
def l7686 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7687 := AffineClosure.positive t7686 l7686
def l7687 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7688 := AffineClosure.positive t7687 l7687
def t7689 := AffineClosure.negative t7687 l7687
def l7689 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7690 := AffineClosure.positive t7689 l7689
def l7690 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7691 := AffineClosure.positive t7690 l7690
def l7691 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t7692 := AffineClosure.positive t7691 l7691
def t7693 := AffineClosure.negative t7691 l7691
def l7693 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t7694 := AffineClosure.positive t7693 l7693
def t7695 := AffineClosure.negative t7693 l7693
def l7695 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7696 := AffineClosure.positive t7695 l7695
def t7697 := AffineClosure.negative t7695 l7695
def t7698 := AffineClosure.negative t7690 l7690
def t7699 := AffineClosure.negative t7689 l7689
def l7699 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7700 := AffineClosure.positive t7699 l7699
def t7701 := AffineClosure.negative t7699 l7699
def l7701 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7702 := AffineClosure.positive t7701 l7701
def t7703 := AffineClosure.negative t7701 l7701
def l7703 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t7704 := AffineClosure.positive t7703 l7703
def t7705 := AffineClosure.negative t7703 l7703
def t7706 := AffineClosure.negative t7686 l7686
def l7706 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7707 := AffineClosure.positive t7706 l7706
def l7707 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t7708 := AffineClosure.positive t7707 l7707
def t7709 := AffineClosure.negative t7707 l7707
def t7710 := AffineClosure.negative t7706 l7706
def l7710 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7711 := AffineClosure.positive t7710 l7710
def l7711 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7712 := AffineClosure.positive t7711 l7711
def t7713 := AffineClosure.negative t7711 l7711
def t7714 := AffineClosure.negative t7710 l7710
def l7714 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7715 := AffineClosure.positive t7714 l7714
def l7715 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t7716 := AffineClosure.positive t7715 l7715
def t7717 := AffineClosure.negative t7715 l7715
def t7718 := AffineClosure.negative t7714 l7714
def l7718 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t7719 := AffineClosure.positive t7718 l7718
def l7719 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7720 := AffineClosure.positive t7719 l7719
def t7721 := AffineClosure.negative t7719 l7719
def t7722 := AffineClosure.negative t7718 l7718
def l7722 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7723 := AffineClosure.positive t7722 l7722
def t7724 := AffineClosure.negative t7722 l7722
def l7724 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,1]
def t7725 := AffineClosure.positive t7724 l7724
def l7725 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7726 := AffineClosure.positive t7725 l7725
def t7727 := AffineClosure.negative t7725 l7725
def t7728 := AffineClosure.negative t7724 l7724
def l7728 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t7729 := AffineClosure.positive t7728 l7728
def t7730 := AffineClosure.negative t7728 l7728
def t7731 := AffineClosure.negative t7661 l7661
def l7731 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7732 := AffineClosure.positive t7731 l7731
def l7732 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7733 := AffineClosure.positive t7732 l7732
def t7734 := AffineClosure.negative t7732 l7732
def l7734 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,1,-1,-1,1]
def t7735 := AffineClosure.positive t7734 l7734
def t7736 := AffineClosure.negative t7734 l7734
def l7736 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7737 := AffineClosure.positive t7736 l7736
def t7738 := AffineClosure.negative t7736 l7736
def t7739 := AffineClosure.negative t7731 l7731
def l7739 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,1,-1,1]
def t7740 := AffineClosure.positive t7739 l7739
def l7740 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7741 := AffineClosure.positive t7740 l7740
def t7742 := AffineClosure.negative t7740 l7740
def l7742 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7743 := AffineClosure.positive t7742 l7742
def t7744 := AffineClosure.negative t7742 l7742
def l7744 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7745 := AffineClosure.positive t7744 l7744
def t7746 := AffineClosure.negative t7744 l7744
def t7747 := AffineClosure.negative t7739 l7739
def l7747 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7748 := AffineClosure.positive t7747 l7747
def t7749 := AffineClosure.negative t7747 l7747
def l7749 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t7750 := AffineClosure.positive t7749 l7749
def t7751 := AffineClosure.negative t7749 l7749
def l7751 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7752 := AffineClosure.positive t7751 l7751
def t7753 := AffineClosure.negative t7751 l7751
def t7754 := AffineClosure.negative t7660 l7660
def l7754 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t7755 := AffineClosure.positive t7754 l7754
def l7755 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7756 := AffineClosure.positive t7755 l7755
def t7757 := AffineClosure.negative t7755 l7755
def l7757 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7758 := AffineClosure.positive t7757 l7757
def t7759 := AffineClosure.negative t7757 l7757
def l7759 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7760 := AffineClosure.positive t7759 l7759
def l7760 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t7761 := AffineClosure.positive t7760 l7760
def t7762 := AffineClosure.negative t7760 l7760
def l7762 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t7763 := AffineClosure.positive t7762 l7762
def t7764 := AffineClosure.negative t7762 l7762
def t7765 := AffineClosure.negative t7759 l7759
def l7765 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7766 := AffineClosure.positive t7765 l7765
def t7767 := AffineClosure.negative t7765 l7765
def t7768 := AffineClosure.negative t7754 l7754
def l7768 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7769 := AffineClosure.positive t7768 l7768
def l7769 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7770 := AffineClosure.positive t7769 l7769
def t7771 := AffineClosure.negative t7769 l7769
def t7772 := AffineClosure.negative t7768 l7768
end W113Vega13.C00

namespace W113Vega13.C00.N7664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xda071ce,0x110020000111,[.raw 2 0x35fffd5 24 0x1300203c23804290b2702de242821461d6e186e1705d511]⟩,⟨2,0x1cd42f,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x414c311,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11138c7a,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020137020904]⟩,⟨2,0x8377249,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x30baaf2,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x17e2d30,0x1021010100110,[.raw 2 0x1f777d7 8 0x137020904013602]⟩,⟨2,0x46a5ff6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x482472c,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370203040132012c012b06]⟩,⟨2,0x651303,0x101101211001,[.raw 2 0x375dd7d 12 0x132012c012b020308013702]⟩,⟨2,0x2a22fe7,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7664.length) := [(0x256d7,0,0),(0x4a9ea,0,1),(0x4aa45,0,2),(0x4ab3c,0,3),(0x4acb3,0,4),(0x4a8f3,0,5),(0x4a8d8,0,6),(0x4a919,0,7),(0x4a75d,0,8),(0x4a748,0,9),(0x4aa45,0,10),(0x4aca3,0,11),(0x4ab7d,0,12),(0x25566,1,1),(0x4aaec,1,2),(0x4aa43,1,3),(0x4a8a8,1,4),(0x4a9be,1,5),(0x4aa89,1,6),(0x4aa9f,1,7),(0x4ab24,1,8),(0x4aaff,1,9),(0x4ab07,1,10),(0x4aa12,1,11),(0x4abd4,1,12),(0x9936502,1,14),(0x36b2e9,1,17),(0x1d35754c,1,29),(0x28788f91,1,46),(0x594975e,1,52),(0x653dc9ba,1,53),(0xd2be360b,1,55),(0x34f77d9,1,56),(0x2555e,2,2),(0x4aa05,2,3),(0x4a8b5,2,4),(0x4a981,2,5),(0x4aa7c,2,6),(0x4aad9,2,7),(0x4aa91,2,8),(0x4ab60,2,9),(0x4aaea,2,10),(0x4aa53,2,11),(0x4ab91,2,12),(0x71362421,2,36),(0xbb4a038,2,39),(0x28ddaa09,2,46),(0x25545,3,3),(0x4aabb,3,4),(0x4aa76,3,5),(0x4a9dd,3,6),(0x4aa62,3,7),(0x4a924,3,8),(0x4aa13,3,9),(0x4aa41,3,10),(0x4aa90,3,11),(0x4aa54,3,12),(0xfd34440,3,17),(0x230ad9f9,3,24),(0x17db157b,3,29),(0x2f41e0bc,3,43),(0x3258047,3,45),(0x9a4648e9,3,51),(0x16c0a8b77,3,52),(0xc3cd4fdf,3,55),(0x7898f432,3,56),(0x25563,4,4),(0x4ab23,4,5),(0x4a7f2,4,6),(0x4abb0,4,7),(0x4a6ad,4,8),(0x4aafd,4,9),(0x4a994,4,10),(0x4ab36,4,11),(0x4a9af,4,12),(0x2561a,5,5),(0x4aa8a,5,6),(0x4aaf0,5,7),(0x4aa66,5,8),(0x4ab41,5,9),(0x4a910,5,10),(0x4a9e5,5,11),(0x4a740,5,12),(0x25585,6,6),(0x4ab35,6,7),(0x4ac2c,6,8),(0x4ac62,6,9),(0x4ab07,6,10),(0x4a8d1,6,11),(0x4ab34,6,12),(0x6890f9d,6,24),(0x2053632b,6,29),(0x254c0,7,7),(0x4ab2b,7,8),(0x4a969,7,9),(0x4a958,7,10),(0x4aab8,7,11),(0x4a864,7,12),(0x25742,8,8),(0x4ad1d,8,9),(0x4ac2e,8,10),(0x4a728,8,11),(0x4ac34,8,12),(0x25517,9,9),(0x4a93b,9,10),(0x4aa4e,9,11),(0x4a7a7,9,12),(0x39df7fbb,9,36),(0x25639,10,10),(0x4a8e0,10,11),(0x4adaa,10,12),(0x2564e,11,11),(0x4a995,11,12),(0x257f2,12,12),(0xfe917c7,12,53),(0x13340afb,14,51),(0xf5ff7b,17,22),(0xcb3f66,17,31),(0x3dc3ac,17,48),(0x93c9b8,18,24),(0xe644d2a,18,52),(0x4cb036,22,39),(0x161eba1a,22,51),(0x546c497,22,53),(0x1310cf8a,22,56),(0x32fe73c,24,25),(0x246136,24,31),(0x13f49c8d,24,36),(0x1c4b3c,24,39),(0xdbd4ff,24,46),(0x36fc400,25,52),(0x577041d,26,56),(0x55ec58c,29,29),(0xd69ed50,29,31),(0xa949f3,29,33),(0x4ea6040,29,36),(0x1ce503b9,29,43),(0x445d63,29,53),(0x23b91f2,29,54),(0x280fadd,31,52),(0x1b18523e,31,55),(0x141766cb,31,56),(0xa22e923,33,43),(0x39e4a8f,33,46),(0xded495c,33,47),(0x16091d30,33,51),(0x18a35bbc,33,53),(0x35e6326,33,55),(0x11e09c5a,33,56),(0xa4012f4,35,51),(0x5799c00b,35,53),(0x56921d65,36,56),(0x1395b63,39,46),(0x1f9b0405,43,46),(0x5884090,46,52),(0x47c3b1e,46,53),(0x36469ddf,46,55),(0xb28f6ae,48,53),(0x1aca1bb7,50,52),(0x1b79a869,50,55),(0x7656d77a,50,56),(0x1e52a8ea,51,53),(0x1da3c337,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2909b48,![0,3,1,1,0,1,-1,-4,-2,1,0,2,3]),(0xf931a,![28,-14,-12,10,28,8,-22,1,-40,-15,-13,14,-17]),(0x82bb8d,![1,1,0,-1,1,0,1,-1,0,-4,1,-1,1]),(0x18f3d7f,![4,-4,-4,3,4,-2,-3,3,0,-2,-1,-2,-3]),(0x40fa5,![23,6,5,2,-1,-23,-5,-10,-5,-20,20,2,40]),(0x87f9e,![14,7,13,-1,1,-12,-7,2,-25,3,-21,40,-11]),(0x3edf5,![12,-12,-15,-2,-38,4,-20,33,-21,40,7,-8,17]),(0x5d05c,![12,40,-36,-24,14,-32,25,-2,-1,27,20,-4,-18])]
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
theorem conclusion : AffineWireTree.Solves t7664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7664

namespace W113Vega13.C00.N7666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb8c71920da81c39e,0x110101001112,[.raw 2 0x35ddf57 10 0x1380206020306012d02]⟩,⟨2,0xaff66738db958bda,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e1f50edc83c91dc,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201370132012c020308]⟩,⟨2,0x1c616d7eb9e3830c,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380206020306]⟩,⟨2,0x1ed1704f0d2009ce,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020604]⟩,⟨2,0x7336f42e43ac214,0x110101021100,[.raw 2 0x35ddf5f 23 0x13902053805340533052d0a22081902180a0c0a031413]⟩,⟨2,0x3ad5756353659e1a,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x87920c9f253a7baa,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020137020904]⟩,⟨2,0x1accdcca5671400,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x4782eba9fee37368,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0xd4782e2aa074432,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x239f1c6d638346e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x53d2f31bab4ebd4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6a974ec18f3cc84a,0x1021010100110,[.raw 2 0x1f777d7 8 0x137020904013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7666.length) := [(0x1d33fdfa471dbc7e8,1,17),(0x1116a623049b58080,1,57),(0x38a63ebce2db724b4,2,56),(0x10edd135f2daffa2d0,3,12),(0x1a8d9ba477b3ae7f0,3,24),(0x46cbcad23642ea1a,3,38),(0xa857d95de14abf64,3,43),(0x32b90dd50eadcdbec,3,46),(0x8d574ea9d5cbe6202,3,48),(0x8a66a922be7de1480,3,51),(0x699884d740afdfd06,3,52),(0x6d55b9baf425f55e,3,55),(0x5af864222302fd274,3,57),(0x345134ad0fc02120,6,39),(0x25bb79cdc4b986654,6,46),(0x33a42acd868a9edbe,6,49),(0x191aba4fe6896be24,12,12),(0x14532a889efb87e4c,12,14),(0xec1ac86d79c66cac,12,17),(0x25c768f4abd93484e,12,51),(0x46f39ab738b35e0ec,12,52),(0xbb1a4fb0c5a2db4,13,51),(0x415b885cfe25708,14,14),(0x1627f47f225236ae,14,39),(0x578e58cfe57cab98,14,51),(0x38d2980d8b0a0f32,14,53),(0x6a82873fa72d21ce,14,56),(0x13ce4fe56924cfe,17,39),(0xc5aa571570268fc0,17,43),(0x790356df42f8620a,17,52),(0x39f057f0cb7df170,17,55),(0x7e3c6efee42b1f8,20,39),(0x5c47432124eb92be,20,46),(0xa364d4e87b5d994,21,36),(0x437a6dd9f009cd0,21,39),(0xaae2958044863afc,22,55),(0x109c8bb6fac378958,24,35),(0x9911d7f0f3894998,24,36),(0x2dfa95a067329bda,24,39),(0x162e2ef8ab71322ac,24,46),(0x351ad95a1d359300,24,51),(0x1d1494ee2737d3622,24,54),(0x4924d1e602e9184e,24,56),(0x7352f8149205b594,25,29),(0x771e9627850ab738,25,32),(0xababcb58e06606a,25,38),(0x12f5b2f5c5614a6c8,25,46),(0xd449d953e5166a4e,25,47),(0x981bb988ad7f6f5e,25,51),(0x156bb37ee7056b0f4,25,55),(0x5d543f7674d8fac8,25,57),(0x1ac7c1952ba054c4,26,55),(0x8c43457448ed81e,29,39),(0x4a57b9d197aeb90,29,49),(0x760d6436bce33656,29,51),(0xbefac7f5574ed558,29,54),(0x456fd21e40f3b66,29,57),(0xa22ace4f4f4d1860,31,55),(0x55038cb48f9ad26,33,39),(0x2e98147e96fcc29b0,35,43),(0xa342a7b52af0676ac,36,57),(0x5ff31110681937,39,39),(0x2cc5c6488344cf8,39,50),(0x344071dcdc4eea4,39,53),(0x488dfa00c55440b1,39,56),(0x498b1c041dd1b9cb,39,57),(0x1dd94bd34a62f719e,43,52),(0x48046ecffcc3b2bf6,46,46),(0xc7085f2cc0285f89,46,55),(0x41560bd2212ef8411,48,56),(0xf8f472e389d29470,50,55),(0x28509dfec7bfa4ad2,51,52),(0x255e03169e52b9a63,51,57),(0x146ce539eca449ba7,52,53),(0xa9d02d96498df6e4,53,56),(0x7dbf6a4076199aeee,54,57),(0xcbcc193d1acf36c3,56,56),(0x5c39c7a6c153818e4,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7666

namespace W113Vega13.C00.N7668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x436ff3e26f9c68e,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x88582332c18e6ca,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0xf68d56f26e985e2,0x110101000112,[.raw 2 0x35ddfd7 10 0x138020604012d020304]⟩,⟨2,0x28e7420eb47d0fde,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020137020904]⟩,⟨2,0x32fda9628d3a2c7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4b1981af631a4abc,0x110021000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x130b4cdec5045516,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020204013602]⟩,⟨2,0x1915837566903338,0x1021010100110,[.raw 2 0x1f777d7 8 0x137020904013602]⟩,⟨2,0x752acb177ea615e,0x110101210100,[.raw 2 0x35ddddf 31 0x537053505320f31052e0a2d1020041d041902150211020e23190139020304]⟩,⟨2,0x238e0e7a75f69aa,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x5d220fd25d464c0,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1355ad0a51da5eb0,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020604]⟩,⟨2,0x6eef76a932e67f8,0x110100210100,[.raw 2 0x35dfddf 27 0xa3705350533052e052d052b0420041d02180f1301390206020306]⟩,⟨2,0x80c1911b64943b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x91332613f14f420,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0xdc17165aa797d5c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7668.length) := [(0x1b8e6b3b295a1e1e4,3,13),(0x5fd6ec790aa61750,3,20),(0x31f2230beb61ce,3,40),(0x1fecd19b2db7fd896,3,52),(0x22fcb42cd7fe75cc,6,32),(0x55f08b62f166e38,6,39),(0x45903e1f32812260,12,13),(0x9411e4eec5bcaa4,13,29),(0x45d7d15a6f75af90,13,54),(0x15e4b80669e6d35a,13,58),(0x3d1520af86cfcdc,14,14),(0xa7510216c45bc48,14,29),(0x6e6b04c2978b574,14,39),(0x2dbc1d3c441abd32,14,47),(0x447dc0e31b271808,14,53),(0x742097ebad1b0556,14,56),(0x91a3cca2e1aab01e,14,57),(0x5379c3978dcf7ca8,14,58),(0xefdd46a3b96a41c,17,25),(0x4987115c3469ec50,17,35),(0x4d97ca2565d01274,17,55),(0x39afa44227d832bc,18,52),(0x60e3343413d87ba0,20,24),(0x1ccde6329a4fd48,21,39),(0xd13009f09ae600,21,46),(0x2678d58e2bf4d868,21,55),(0x21099a29b45fdd16,21,56),(0x603f9b1bee2dec,22,24),(0x2680030354d1a460,22,51),(0x271ef49739db3a0c,22,55),(0x1068108632cffda4,23,29),(0xaad46e4c284ab70,24,29),(0x4531f852c4a0b37a,24,46),(0x20eea81c04bb9c5c,24,47),(0x2f78622316457034,24,50),(0xb33e98a699055b2a,24,54),(0x1dbe78733f2215f8,24,55),(0x206547ac1c4f9f30,24,56),(0xbc941af4ed3d982c,24,57),(0x504cc764c998fcc,25,25),(0xed2f6d4ab7ab6f8,25,29),(0x3548ca271fffbc32,25,45),(0x26a5836477e282ec,25,47),(0x5aa0747f7f307834,26,57),(0x1900a44e5320a562,27,55),(0x27bea355efca6c0c,29,29),(0x7154d496e9332cc,29,39),(0xadb4cb6dc671efa,29,47),(0x3f80a751a7f249c2,29,53),(0x4c186e5dbef616f4,29,58),(0x52fdf4e0caba8dd0,31,55),(0x9ad543d7279ba35e,32,46),(0x2fc706350bbdf118,32,50),(0x195e950d96952c60,32,53),(0x4430640b1db10e58,32,57),(0x4245a25fbbbbfd38,32,58),(0xcd02b7936536a6,33,39),(0x2cabd9cd7a15c08,33,47),(0x3098ac6fac8a062e,33,53),(0x23e01ff6c6d74980,35,43),(0xfbe853ffcd8b4010,35,57),(0xac9298ddd37fd0a8,36,52),(0x63dec8ca24de100,39,55),(0x7dabaeeaa7d47d,42,55),(0x1c0a74a837a7f051,45,45),(0x2e191d6dbc874a27,47,52),(0x47a9d3c339941e4f,50,55),(0x8bf01051ed773898,52,52),(0x95d1c56bdd008ae,52,54),(0x461b046c0ac15535,52,57),(0xf103dabd08f4565b,54,58),(0x257993aaa62835d3,55,56),(0x2050f30ed57bd1bf,55,57)]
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
theorem conclusion : AffineWireTree.Solves t7668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7668

namespace W113Vega13.C00.N7669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b018295d99f8454,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1dc7ae47691df4a4,0x110010000211,[.raw 2 0x35f7ff5 8 0x13002013a020604]⟩,⟨2,0xa20917068dc822,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380206020306]⟩,⟨2,0xfdb709956492122,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020604]⟩,⟨2,0x11779d80e4520cc,0x110101000112,[.raw 2 0x35ddfd7 10 0x138020604012d020304]⟩,⟨2,0x1bbff4c1c1311cf0,0x110101001112,[.raw 2 0x35ddf57 10 0x1380206020306012d02]⟩,⟨2,0x1879cbe1ff66ea6,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x1c146cd4533ccda4,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020204013602]⟩,⟨2,0x2d4014597b0023e,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0x13a26135827f32b6,0x110201011001,[.raw 2 0x35fdd7d 12 0x13602013a01390131020608]⟩,⟨2,0x7503e6e5d0f3348,0x1021010100110,[.raw 2 0x1f777d7 10 0x13a0137012c06013602]⟩,⟨2,0xfe27397f3dfdefa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3dd247ed0afac5e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x7dc10cdd0fdf75e,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020604013a02]⟩,⟨2,0x11a2f34f96d96d62,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0xa1de4d28cf4df4c,0x120101011001,[.raw 2 0x37ddd7d 10 0x13602013a0137012c06]⟩,⟨2,0x1b4e923b8ea99f0,0x1001210100110,[.raw 2 0x1f777d7 12 0x13a01390131020608013602]⟩,⟨2,0xe32a9846d3e0cc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7669.length) := [(0x1d835c2918cce014,2,39),(0xbdd005b6070f58d8,3,13),(0xc994c4feae030af4,3,16),(0x2396661ec5747260,3,22),(0x58695aa8ec1d1558,3,24),(0x78ab798f43c08850,3,51),(0x1775f35c4fa7ced96,3,52),(0x1ff8c2f56559d7ac,6,27),(0x9afaf19a53a4dec,6,29),(0xdeec7f159791d5a,6,39),(0x1bca6c9fce23268d4,6,49),(0x89b69d554225b9ec,12,13),(0x9719635f5252ae70,12,14),(0x18336c4c70cec4fc,13,29),(0x4009d9a301e88268,13,57),(0xfc4eea0208faf6,14,39),(0x5001d47aacd416e,14,53),(0xdafc647c834cb80,14,56),(0x551a9970ee9a9ecc,14,57),(0x32a898af52802918,17,55),(0x1593c7a15b048e3c,20,24),(0x2db56897d660c6b0,21,49),(0x16a50cd50e810668,21,55),(0x2c4a886dff6ec49c,22,54),(0x1c038bda43ff22b0,22,55),(0x40e0f3ccf16968,23,24),(0x191fcb6b0efd41f2,23,51),(0x1449ca7d7eb8dde,23,55),(0x60316b4f18b1c9c,24,31),(0x19b9d7175fdeb270,24,36),(0x40450b6b5d08454,24,39),(0x18d64e4e97a31f10,24,46),(0xb1ec9999392fff70,24,54),(0x6feab92d24eb99d8,24,55),(0xacd853591a11369e,24,57),(0x6664e11f79528d8,25,25),(0x1f4f754fb419e7d0,25,29),(0x2df091eeb1f0b694,25,32),(0x5b0f767d8ed96132,25,45),(0x47982a7d8c658a56,25,58),(0x4e6c6f5da74ac3e,26,55),(0x4787ac76d32388,29,38),(0x5464066091c5c0c,29,39),(0x118115b1d728452,29,47),(0x241085b07fa7eee8,29,49),(0x11048c2a40027432,29,54),(0x5f712a01ac0d4b2c,31,55),(0x83f4f2f006eb2f00,32,36),(0x67221044ebb3cf30,32,46),(0x421d84324d9810a8,32,57),(0x470c65a7f5c40ff8,33,53),(0x1737b5961c30945ac,35,35),(0x3c9a326adb014876,35,43),(0x24c7ba250ec790aa,35,53),(0x48615a2993c691fa,35,55),(0xb8c0187ac380b324,35,57),(0x261fe361ae3d6a42,36,58),(0x2edf454c1ac9725,39,55),(0x10994a40e56c4c9b,39,58),(0x1bad288ab46f8a364,43,58),(0x6c8131345dc54b75,44,54),(0x57b21ba8e9c4c5b3,46,48),(0xc4c5bb572351c893,48,56),(0xa3df22f698989961,48,57),(0x2bc2b63c99e4acd,49,58),(0x2bc2b63c99e4acd,51,51),(0x4ea91d2e65bd129b,51,54),(0x534c912101c3ab9c,52,52),(0x367d5dc357e27e09,52,53),(0x1f01557ad821da68,52,57),(0xbb01c0a2fe43d7b1,54,54),(0x627963ac5c713ceb,55,57)]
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
theorem conclusion : AffineWireTree.Solves t7669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7669

namespace W113Vega13.C00.N7675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x356ad,0x110101021110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩,⟨2,0x3132e,0x110101021100,[.raw 2 0x35ddf5f 31 0x13b025a3878331e2d0129782401b4220c1d3a1a781930180c140c1303db19]⟩,⟨2,69004,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,11543,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x20cc1,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,72466,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x1c5e6,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,81348,0x201101011001,[.raw 2 0x3f5dd7d 29 0x137021e3c19380f3128300f2d022714246e2306190a180210060f5519]⟩,⟨2,94790,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7675.length) := [(6809,0,0),(13866,0,1),(13873,0,2),(13783,0,3),(13569,0,4),(13784,0,5),(13607,0,6),(13726,0,7),(13671,0,8),(13801,0,9),(13644,0,10),(13723,0,11),(13683,0,12),(6400,1,1),(12961,1,2),(13691,1,3),(13527,1,4),(13602,1,5),(13983,1,6),(14188,1,7),(14195,1,8),(13645,1,9),(14332,1,10),(13381,1,11),(14437,1,12),(0x1222a4,1,59),(6677,2,2),(13697,2,3),(14026,2,4),(13524,2,5),(13739,2,6),(13977,2,7),(13873,2,8),(13256,2,9),(14323,2,10),(13340,2,11),(14202,2,12),(0x708c5,2,51),(6837,3,3),(13896,3,4),(13658,3,5),(13661,3,6),(13648,3,7),(13635,3,8),(13587,3,9),(13691,3,10),(13686,3,11),(13641,3,12),(0x7eb25,3,14),(0x9f000,3,22),(0x110ebd,3,24),(0x4860da,3,45),(0x3fb082,3,46),(0x2c8849,3,56),(0x208e7e,3,57),(35619,3,59),(7060,4,4),(13649,4,5),(13486,4,6),(13743,4,7),(13542,4,8),(13088,4,9),(14191,4,10),(13440,4,11),(13860,4,12),(6855,5,5),(13746,5,6),(13741,5,7),(13776,5,8),(13775,5,9),(13732,5,10),(13689,5,11),(13804,5,12),(6941,6,6),(13708,6,7),(13717,6,8),(13883,6,9),(13565,6,10),(13872,6,11),(13445,6,12),(0x1be1db,6,29),(0x12f8f1,6,36),(0x370f0,6,39),(0x1c2fa7,6,56),(0x9a7d4,6,58),(6790,7,7),(13472,7,8),(13843,7,9),(13370,7,10),(13843,7,11),(13205,7,12),(6807,8,8),(14030,8,9),(13201,8,10),(14014,8,11),(13327,8,12),(7167,9,9),(13503,9,10),(13818,9,11),(13940,9,12),(6664,10,10),(13889,10,11),(13023,10,12),(6834,11,11),(14080,11,12),(6598,12,12),(0x94012,14,60),(99587,15,60),(0x1c9ea,20,35),(12840,20,39),(49725,20,48),(0x5eb57,20,55),(0x7971f,20,59),(0xb734d,22,49),(0x7edf4,22,51),(0x5aa0e,22,59),(0x5405c,22,60),(0x34c39,24,46),(0x65235,24,55),(0x3a74e,24,56),(34108,25,39),(0x187fd,25,46),(0x20b51,25,55),(0xcf27e,25,56),(73294,28,60),(0xcec47,29,35),(5743,29,39),(1121,29,48),(87935,29,55),(63660,29,59),(711,31,39),(0x1c8f3,31,59),(40091,32,60),(75087,33,51),(0x1c026,33,56),(0x6d913,33,59),(0x29591,33,60),(0x1eee46,35,46),(0x4681e,35,52),(84681,36,39),(0x651f9,36,45),(95665,36,56),(0xd8fd8,36,58),(10738,38,55),(8805,39,46),(17924,39,50),(10496,39,55),(0x55c8b,43,56),(0x9e08b,46,48),(0x43f84,46,49),(0x8bad7,46,52),(0x1f1883,46,59),(0x16e358,46,60),(0x4c263,48,51),(0x4439c,48,52),(0xc34de,49,60),(0x154a1c,51,55),(0x2e4e7,51,57),(0x6d388,51,59),(0xc2249,51,60),(0x12e937,52,60),(0x5ffb5,54,60),(0xcf9c7,55,56),(0x106077,55,58),(0x8c10d,55,59),(0x7b268,57,60),(34651,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16429,![0,4,3,0,1,0,-1,-2,-2,1,-3,2,-3]),(814,![5,-40,-29,1,-6,-5,8,20,20,-8,31,-17,34]),(51562,![2,-1,4,0,-1,-4,-2,2,1,2,0,-1,-1]),(905,![6,-11,2,-1,12,2,-33,-34,3,9,-18,11,40]),(369,![1,7,-19,-5,-40,8,10,6,17,40,-21,12,4]),(3132,![13,-10,-10,-40,19,-12,11,-6,5,4,-8,3,-12])]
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
theorem conclusion : AffineWireTree.Solves t7675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7675

namespace W113Vega13.C00.N7677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x305f3bc0f1da936d3b8cc,0x110101001112,[.raw 2 0x35ddf57 8 0x13d020104012d02]⟩,⟨2,0x217033c92717ebdad84e4,0x110101021100,[.raw 2 0x35ddf5f 21 0x13b02053c05380531052d021a0419021402131411]⟩,⟨2,0x3f828505c55e78752dce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x755133299fd40c5d0e50,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x63afd9ac83d33a38cda6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013d020104]⟩,⟨2,0xb38bc129555035050a46,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0x9b1c050a46222d749e68,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa37816d8b6f760d3b2,0x201101011001,[.raw 2 0x3f5dd7d 10 0x1370201310223020c06]⟩,⟨2,0x651275329b4767cdde62,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7677.length) := [(0x29235edce4b340a0ecbc0,1,24),(0x8df95a4752b124e339834,1,43),(0x1771c1733c2da4fbae444,3,20),(0x1098068f69308c4ee29b74,3,24),(0x1a89a2bdd8d2a144687a,3,38),(0x7d80624e411d80dd98998,3,46),(0x2081776ec2c2e87ce2654,3,51),(0x118b2cab17406dd264b430,3,56),(0x3ce96d3e88e1276e7dd6c,6,29),(0x19d167e8b7b35bf1bf7e,13,39),(0x3f44b57d3f869c1d70b8,14,29),(0x14feb5e21d0c10138a8ac,14,49),(0x155a6573cac3a9be6916,14,51),(0x2a9727fa0b37d4c7ece7e,14,55),(0xb6f063f21fd04075e526,14,56),(0x24d13ee654f0b1670761a,14,61),(0x39672b2c4fd08963014,15,39),(0x32cb1ed83f3452fa61fc,17,29),(0x2c7ac833c1f99fade2698,17,36),(0x33884f4949a3f7a47cfa0,17,46),(0xae51ab68285496d992e4,17,56),(0x21c56595c9da75d96ca40,20,48),(0x59bb4cc44c57faa13a8b6,20,59),(0x4c6e70f7e712b0d69ba7e,20,61),(0xe805519515f9e9a56b8,21,39),(0x20a1910dc029d591051c,22,39),(0x1f2e8b691f68f2b38146e,22,49),(0x6296de4dec1733b49022,22,51),(0x1f3f36744192691091c2,22,56),(0xfd094450deea3dc82c4,23,56),(0xcb893edb627191c24e38,24,29),(0xab00489d847d1d308198,24,36),(0x40f073efedc53af6df9c,24,39),(0xdecc09b86011f6e085aa,24,61),(0x18609bd0ffc7053d18abc,25,25),(0x154712f42072a746edca4,25,29),(0x34a87d2da00c1ee7210fe,25,46),(0x24b672f8700b26c8b5896,25,51),(0x579c16c0088cbf12c9dde,25,56),(0x6063e54b212246033379e,25,58),(0x1781bc13911d5ca69398a,26,46),(0xb36efd1fc5c855416e50,26,49),(0x281fb2b85dd5159011590,26,55),(0x557396b5002eb1aaa6096,26,56),(0xa68022f19505b109d1c,27,39),(0xc32748dbc5b87deb0d6,29,39),(0x5bf798db26e87abaf1ac,29,48),(0x928061f4705e11de7d1e,29,53),(0x1440365ced4457d9c327c,29,55),(0x14b399138e4c842993466,29,59),(0x1f1e3f9f622e35623633c,32,46),(0x67be64985317e84d4308,33,39),(0x9699870d509a183b6970,33,46),(0xab19b880e09e2af73ce2,33,55),(0x7e4718bf6fcd9723c29b2,36,59),(0xd5a3413788ab8efce2,38,39),(0x31229cb7061b6d3a986,38,54),(0x19884d460c9b88c956a2,38,55),(0x539e16776a4766a38053,38,56),(0xb4c46c40184fd75777,39,40),(0x8b837c0c0e1af5001fd,39,41),(0x5da650e01b7f81a2dc2,39,57),(0x105cd188013d7be01c78,40,54),(0xd3c31a390b3c5051f36,40,56),(0x544219393f2ab0b057edc,46,59),(0x1ea12ccc3d432df4d5c4f,49,57),(0x7bd0f81bcbc3a293deb13,49,61),(0x328e009babcd7d7624918,50,59),(0x246e2ff029c2b668bbf04,51,59),(0x195d1390aedbf6a2b58a9,51,61),(0x126a2c20cbc6ce6d08b14,52,52),(0xc9e6a1a5b852eb073f417,52,57),(0x1323a346e3a73af0a0f86c,52,61),(0xd6eff2f1aa80dc9549275,54,58),(0x508ecc2386abf3ce0b8ba,54,60),(0x1a99c4bc1fe3e331e8b23,55,57),(0x299e5ffd07ce8d5a0daf6,56,56),(0x7f1b06fd9f051eb3025c0,56,61),(0x3c4d57925d1d148b92558,58,58),(0x338b1fe9d2e9000e07a7,59,61),(0x16cc4d3336c1e4bca68b8,60,60),(0xe220e85a3cd910db79336,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7677

namespace W113Vega13.C00.N7678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2317c,0x110101021110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩,⟨2,68471,0x110101021100,[.raw 2 0x35ddf5f 21 0x13b02053c05380531052d021a0419021402131411]⟩,⟨2,0x1bef2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2fc2c,0x110101021001,[.raw 2 0x35ddf7d 8 0x13602013d020204]⟩,⟨2,53395,0x110101020001,[.raw 2 0x35ddffd 10 0x13a02013d0203020206]⟩,⟨2,0x363de,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013d0137012e020c02060a]⟩,⟨2,45170,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,66911,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,30228,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013b020104]⟩,⟨2,50147,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,4083,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,5634,0x1001010121110,[.raw 2 0x1f77757 10 0x13d0203020206013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7678.length) := [(24155,0,0),(49118,0,1),(49275,0,2),(48895,0,3),(48872,0,4),(48980,0,5),(48783,0,6),(48163,0,7),(48734,0,8),(48923,0,9),(48446,0,10),(49080,0,11),(48696,0,12),(24064,1,1),(47921,1,2),(48751,1,3),(48468,1,4),(48548,1,5),(48995,1,6),(49309,1,7),(49036,1,8),(48567,1,9),(49764,1,10),(48234,1,11),(48918,1,12),(0x1b3169,1,59),(0x34ada2,1,61),(23982,2,2),(48717,2,3),(48515,2,4),(48083,2,5),(49548,2,6),(49084,2,7),(49193,2,8),(48586,2,9),(50405,2,10),(48219,2,11),(48549,2,12),(0x6ef33,3,3),(48796,3,4),(48692,3,5),(48790,3,6),(48739,3,7),(48695,3,8),(48734,3,9),(48723,3,10),(48745,3,11),(48708,3,12),(0xb7763,3,24),(0x4a8924,3,46),(0x18fd9,3,48),(0x38956a,3,61),(24236,4,4),(48463,4,5),(48850,4,6),(49287,4,7),(48882,4,8),(48587,4,9),(49284,4,10),(48531,4,11),(48869,4,12),(24555,5,5),(48086,5,6),(49749,5,7),(48681,5,8),(48539,5,9),(48468,5,10),(48315,5,11),(49142,5,12),(24604,6,6),(48410,6,7),(48587,6,8),(48735,6,9),(48719,6,10),(49241,6,11),(48478,6,12),(0x7abec,6,20),(0x1797c0,6,29),(57453,6,39),(0x2049e1,6,50),(0x188d9,6,56),(0x19d6f0,6,58),(23735,7,7),(48659,7,8),(49176,7,9),(47841,7,10),(49007,7,11),(48565,7,12),(24289,8,8),(48872,8,9),(48130,8,10),(48980,8,11),(48505,8,12),(24391,9,9),(48849,9,10),(48578,9,11),(48481,9,12),(23676,10,10),(49816,10,11),(48568,10,12),(0xd25e7,10,55),(24231,11,11),(48819,11,12),(24734,12,12),(0x2efc7,12,53),(0x57f25,12,55),(65564,14,31),(0x1c5e1,14,36),(9021,17,39),(34070,17,61),(30983,20,39),(48137,20,46),(2317,20,48),(0x28503,20,55),(0x6517c,21,36),(23509,21,39),(64011,21,55),(0x1a2b8,21,56),(47842,21,58),(42647,22,31),(0x2e508,22,36),(26114,22,48),(6205,22,49),(0x2fae4,22,55),(0x7e3c6,22,56),(0x7232f,22,59),(0x1b3a4,24,55),(0x19eb2,25,61),(0x3305a,29,46),(6700,29,56),(0x552ae,31,51),(0x6a129,31,59),(20188,33,39),(0x38be6,33,56),(36841,35,36),(10356,36,39),(0x1ce2e1,36,59),(36667,39,46),(156,39,50),(23140,39,53),(27153,39,56),(48080,39,57),(18060,39,59),(0x25bdf,43,50),(64455,44,58),(0x50309,46,46),(0x19f3e5,46,50),(0x4795f,46,52),(50219,46,56),(0x1f3ea9,46,59),(0x100d26,46,61),(0x1496e7,50,55),(0x9b6c4,50,56),(0x76cb7,50,59),(0xe0257,50,61),(0x2c860,51,51),(0x25dc9,53,59),(0xfddfa,53,61),(0xa1a62,54,56),(0x1341ae,55,56),(0x174f7a,55,59),(0xb728a,55,61),(0x660e5,56,56),(0xe8080,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1271,![14,-25,-32,0,-14,-10,9,27,12,-7,40,-21,4]),(526,![11,5,16,0,-11,-23,-10,40,-11,-10,-18,6,4]),(1387,![6,1,28,0,2,-40,35,-16,2,0,25,16,-20]),(1557,![8,-9,-16,0,-4,-10,6,-2,-14,40,-8,15,13]),(306,![3,6,-1,0,4,-2,3,-10,-14,-20,12,10,40])]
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
theorem conclusion : AffineWireTree.Solves t7678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7678

namespace W113Vega13.C00.N7680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,78328,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,19919,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013b020a020606]⟩,⟨2,99068,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013b020a04]⟩,⟨2,45412,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x29d1a,0x110101020001,[.raw 2 0x35ddffd 10 0x13a02013c013b013406]⟩,⟨2,0x1a007,0x110101011002,[.raw 2 0x35ddd7f 8 0x13602013b020204]⟩,⟨2,54113,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,54117,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,42283,0x1001010100112,[.raw 2 0x1f777d7 8 0x13b020204013602]⟩,⟨2,20070,0x1001010101112,[.raw 2 0x1f77757 10 0x13b0203020206013a02]⟩,⟨2,0x19a99,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d1d2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,24144,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,24546,0x1000121111100,[.raw 2 0x1fdd55f 8 0x13c022404013302]⟩,⟨2,35844,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7680.length) := [(502,0,0),(1540,0,1),(3946,0,2),(2163,0,3),(231,0,4),(2519,0,5),(3199,0,6),(2768,0,7),(2349,0,8),(3071,0,9),(1398,0,10),(2114,0,11),(1511,0,12),(853,1,1),(2150,1,2),(2005,1,3),(1453,1,4),(2069,1,5),(2555,1,6),(2730,1,7),(2561,1,8),(2591,1,9),(1916,1,10),(1816,1,11),(2357,1,12),(1581,2,2),(2012,2,3),(2031,2,4),(873,2,5),(1276,2,6),(1672,2,7),(314,2,8),(2184,2,9),(2036,2,10),(2612,2,11),(2391,2,12),(40887,2,39),(978,3,3),(2126,3,4),(2037,3,5),(1995,3,6),(2058,3,7),(1990,3,8),(0xc7f7e,3,9),(2008,3,10),(1987,3,11),(2045,3,12),(0x7f4ff,3,22),(0x16d957,3,24),(0x1ec81,3,26),(0x2ac71c,3,35),(52779,3,38),(0x158d2d,3,46),(0xe201e,3,51),(98914,3,55),(0x1bd0cd,3,56),(0xd8bdf,3,57),(676,4,4),(3076,4,5),(3206,4,6),(2625,4,7),(3441,4,8),(2549,4,9),(1625,4,10),(1639,4,11),(1944,4,12),(932,5,5),(1371,5,6),(1519,5,7),(2129,5,8),(1283,5,9),(2637,5,10),(1957,5,11),(2216,5,12),(440,6,6),(1398,6,7),(1722,6,8),(886,6,9),(2723,6,10),(2213,6,11),(1723,6,12),(0x123a3c,6,24),(0x113655,6,29),(15930,6,39),(0x18946d,6,52),(0x1004a7,6,59),(848,7,7),(1602,7,8),(1420,7,9),(2290,7,10),(2292,7,11),(1847,7,12),(887,8,8),(1626,8,9),(2163,8,10),(1875,8,11),(2711,8,12),(465,9,9),(2671,9,10),(2491,9,11),(1303,9,12),(867,10,10),(1824,10,11),(2115,10,12),(1020,11,11),(2211,11,12),(536,12,12),(0x1ba3b,13,55),(8777,14,39),(0x4cbc7,14,59),(0x21c60,17,36),(0x30b1e,20,36),(12056,20,43),(73363,20,49),(99594,20,56),(0x1975e,22,49),(4137,24,36),(16232,24,39),(0x74979,24,43),(0x37b9f,24,55),(0x4058d,24,56),(0x10681e,24,59),(0x62f01,25,55),(0x1b9cb,25,59),(7189,27,39),(237,29,39),(0x24249,29,49),(0x3c57e,31,56),(0xc4044,32,36),(10046,32,39),(21641,33,39),(0x26b35,33,56),(0x5b5d2,35,53),(0xa8322,36,46),(0xe523c,36,52),(0x8ed6f,36,56),(0x228430,36,60),(2218,38,55),(813,39,49),(29190,39,52),(18942,39,55),(17125,39,60),(0x368ef,43,52),(19925,46,52),(0x1e98b,46,53),(0x2b1f0,49,55),(0x1b272,51,53),(0xf1322,52,55),(0x5f69c,52,56),(0x30e18,52,59),(0x9cce1,53,56),(0x9558f,53,60),(0x14c4c3,54,55),(0x33d8d,55,55),(0x2789d,55,56),(0x6a675,55,60),(0x106794,56,59),(0xc37bc,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(792,![18,-40,-18,0,-15,-27,-4,29,23,9,37,-17,19]),(1430,![22,-6,40,0,-23,-14,-8,0,-21,6,4,9,-13]),(273,![13,7,-11,0,-20,15,13,-5,14,-25,17,-8,-40]),(8975,![1,2,4,0,0,-1,0,0,-2,0,-3,2,1]),(755,![7,17,40,0,-1,-13,-1,-3,-19,3,-33,19,8]),(1923,![23,15,-8,0,-16,-34,7,40,6,7,4,-9,-4]),(1536,![5,-1,-25,0,14,3,14,3,-19,23,-13,-6,40]),(474,![40,15,-21,0,36,-22,-33,-23,-21,-30,17,8,-1])]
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
theorem conclusion : AffineWireTree.Solves t7680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7680

namespace W113Vega13.C00.N7681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x63050d9b9a6fe2dec94,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x549525c9684928fa44e,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013b020a020606]⟩,⟨2,0x4cbf2bf4e65d2658c0,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013b020a04]⟩,⟨2,0x4e2146c625dca27e664,0x110100001112,[.raw 2 0x35dff57 12 0x13c0203020206012d020604]⟩,⟨2,0x39cb918f6e2e12aa5ee,0x110100021110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩,⟨2,0x104c22c1ca03edf4f46,0x110100000112,[.raw 2 0x35dffd7 12 0x13c020204012d0206020306]⟩,⟨2,0xa13e5510901399af0be,0x110101010002,[.raw 2 0x35dddff 10 0x13a02013b0203020206]⟩,⟨2,0x6383fb76cf5d5404b20,0x110101011002,[.raw 2 0x35ddd7f 8 0x13602013b020204]⟩,⟨2,0x3c72a23ee7333659b24,0x110101210100,[.raw 2 0x35ddddf 17 0x53c042002190218020e050b013b020304]⟩,⟨2,0x1587ecbfa7fc8e87d76,0x110201000011,[.raw 2 0x35fdff5 24 0x13c020604012a01290128012701261421141a461801af11]⟩,⟨2,0x412c36bf0535061cbb2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x166384370c4dad225ce,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013c02060203020208]⟩,⟨2,0x28a759165a0b0a1cb66,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d020304013c0206020206]⟩,⟨2,0x72d82cfdbeae41d8eea,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0x113722ac4b6eadb090e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x11b7d0240bbca5a693e,0x1001210110100,[.raw 2 0x1f775df 19 0x53c022002190418020e050b013c0206020306]⟩,⟨2,0x348f72365ae3eec5e4c,0x1001010210011,[.raw 2 0x1f77df5 23 0xf3c0f380f3301291e22101a18190c186411012e020604]⟩,⟨2,0x136ecc1cd1262b68938,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xb478e6938bc02ff50,0x1001010201011,[.raw 2 0x1f77f75 17 0x13b020304053c042002190218020e050b]⟩,⟨2,0x36a7dd872a0b8a3efd2,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7681.length) := [(0xf2d5e181c1bddc0467c,3,22),(0x33255e49bfa6c5560988,3,26),(0x170c45ed107ec6334b8,3,33),(0x635e22f5e314a32732e,3,38),(0x254e79decde9955df5c,3,40),(0xfefaad0dd1f75b2a7b8,6,38),(0x934b2e09594c3f53eda,6,39),(0x14c3035d7bb3f0acdf2,6,40),(0x1bb7efb8e007219db78,6,42),(0xc74cb4f013224e61980,10,31),(0x7369c981684e5da8098,10,39),(0x8ea944548effbe7030,12,38),(0x1a2cfd5bbfa8b72c532a,13,55),(0xd15509000468e73a7a8,14,14),(0x450fdb5754786a9c6d0,14,24),(0x934b72f2262e5781ac,14,31),(0x366567496f68b27aa4,14,39),(0x56d6f4571523b776836,14,49),(0x604e2303c3cfeb47f0a,16,56),(0xc4365e1da316e6e544,17,17),(0x2447147347026ffe1e0,17,25),(0x15a9aae15a8d05917afc,17,43),(0x1af7223a50a58f4d6a4,17,56),(0x2f5c58a81aa6dd58edc,18,24),(0x6afc97700c8a376fc9c,18,56),(0x2d1383326c0a8381944,20,48),(0x12cf908fceb07109a4,20,60),(0x1a8ea456331a517cf5a,21,46),(0x7ae668c3fc7aff4691a,21,60),(0xf4522e162db055e68de,22,48),(0x40305534c826e65e2fc,23,32),(0x967c0d8eeaf67735cfc,23,56),(0xd6b73f6aa38135274e2,23,58),(0x124c20e5b4884218120,24,38),(0x295f5e94ff749610a8e,24,39),(0x19594b6d9693a44f88a,24,40),(0x81b171ec1952d0c957c,24,45),(0xea17406ab9b801f9554,24,51),(0x50f2c1cfb63a726e8d8,24,56),(0x8de2c6d676d737e8b64,25,25),(0x5d312c1e26a7a318200,25,29),(0xf160dfc7fcf1ad422c,25,32),(0x7a4588d1a934baa91a2,25,55),(0xbfe38c5e0453dc019c4,25,56),(0xd417b9ae857cbbcb932,26,56),(0x2795d4d324ef9b0b904,29,31),(0x14338e30951056e98656,29,60),(0x9c222168b489fd1fffc,31,52),(0x5b639e9bf7dad838762,31,54),(0x17506b00f5c6c3e5864,31,58),(0x8b70c6bbdca9a058fde,31,60),(0x49416e32c621375e5fc,32,32),(0xeb5ff6b2fa8c4a3ca48,32,43),(0x344cd84e267cc19004a,32,46),(0x1bfc4bd6491925f4f9e,33,55),(0x1b007a9804c75802de54,33,60),(0x6a30f54eba7c3078a,38,53),(0x1547615299ba57af58a,38,59),(0x8defe2c7fb4ad1235b5,38,60),(0x2bce623b30f080a9554,39,52),(0x2137377f599b358df4d,39,54),(0x49bdcd2f8b21bbe738,39,56),(0x365fb238dc8b02792a8,39,57),(0x2f2d4317d371d3d57d5a,43,57),(0xf7947b756df706da721,49,60),(0x1fe9ad27374862aee45c,52,53),(0x22dca6e43a5a868f6691,52,55),(0x3528d4f1ea8de6a360,53,53),(0x1d9301346603bc6fdb08,54,54),(0xaac33564132496d6b70,55,55),(0x18fcf921725c18af25c8,56,56),(0x15602bb5bc94de669050,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7681

namespace W113Vega13.C00.N7682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,99212,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x1de42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c374,0x110101011002,[.raw 2 0x35ddd7f 10 0x13602013a0132013006]⟩,⟨2,95605,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,11060,0x1001010101120,[.raw 2 0x1f7775f 17 0x13a0205380a240220021f041d02190f0d]⟩,⟨2,62540,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,49495,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x1abaf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,66785,0x1201000011011,[.raw 2 0x1f7fd75 16 0x13a01380137060131012e012d040608]⟩,⟨2,57783,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,23546,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x1d871,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7682.length) := [(2770,0,0),(6190,0,1),(5527,0,2),(5188,0,3),(5970,0,4),(5586,0,5),(5659,0,6),(5127,0,7),(5555,0,8),(5647,0,9),(5260,0,10),(5615,0,11),(4994,0,12),(2502,1,1),(5237,1,2),(6242,1,3),(5094,1,4),(4742,1,5),(5229,1,6),(6849,1,7),(5785,1,8),(5509,1,9),(6180,1,10),(5271,1,11),(6030,1,12),(3092,2,2),(5287,2,3),(5535,2,4),(6095,2,5),(5748,2,6),(5113,2,7),(5212,2,8),(5391,2,9),(5406,2,10),(5719,2,11),(5598,2,12),(0x88b3c,2,56),(2744,3,3),(5712,3,4),(5650,3,5),(5569,3,6),(5348,3,7),(5727,3,8),(5748,3,9),(5253,3,10),(5526,3,11),(5223,3,12),(52916,3,38),(0x85da0,3,46),(0x51096,3,55),(2818,4,4),(5354,4,5),(5640,4,6),(5757,4,7),(5579,4,8),(5431,4,9),(5868,4,10),(5545,4,11),(5792,4,12),(3019,5,5),(5677,5,6),(5517,5,7),(5285,5,8),(5301,5,9),(5764,5,10),(5643,5,11),(6138,5,12),(2776,6,6),(5501,6,7),(5450,6,8),(5483,6,9),(5568,6,10),(5573,6,11),(5700,6,12),(27474,6,17),(0xdefc5,6,25),(0x61657,6,29),(77445,6,32),(39959,6,39),(0x9b4c7,6,46),(0x308dad,6,49),(0x431c5c,6,50),(0x378b75,6,57),(2676,7,7),(5828,7,8),(5887,7,9),(5108,7,10),(5519,7,11),(4789,7,12),(2890,8,8),(5696,8,9),(5588,8,10),(5464,8,11),(5511,8,12),(2817,9,9),(5746,9,10),(5532,9,11),(5752,9,12),(2564,10,10),(5587,10,11),(5149,10,12),(0xb53e3,10,36),(0x91b80,10,55),(2814,11,11),(5730,11,12),(2754,12,12),(0x168fce,12,54),(31280,14,49),(0x44300,14,58),(63885,17,58),(9647,20,39),(6067,21,39),(0x43071,21,49),(11904,22,54),(5163,22,58),(0x2f759,24,25),(0x3e038,24,35),(0x18cd5d,24,36),(9371,24,39),(0x55022,24,46),(0x3e3f7,24,51),(0xbfa61,24,55),(0x2672e,24,56),(0xa1c61,24,58),(0x23d27,25,32),(0x1b5a9,25,53),(0x670df,25,55),(0x30858,25,56),(5280,29,39),(0x21b17,29,48),(0x1b310,29,49),(0x31ff4,29,55),(74977,31,56),(0x1a99df,32,36),(0xaf995,32,46),(0x67d07,32,55),(0xaaf7c,32,58),(44018,33,39),(0x63ade,33,48),(72424,33,56),(0xb28bc,35,50),(29147,36,38),(0x14dd06,36,56),(0xc0938,36,57),(4868,38,50),(37432,38,58),(25371,39,54),(0x460e1,43,50),(0x1a8c7,43,56),(52694,44,53),(0x10acd8,46,57),(0x5d039,46,58),(0xe04a4,47,54),(0xaf940,50,56),(95241,51,53),(12256,51,54),(0x64961,52,55),(0x44bda,53,56),(0x1f9b2,53,57),(0x12e66e,54,54),(0x96e2f,54,55),(0x8be11,55,56),(0x594f2,55,57),(0x116891,56,57),(0x2ce581,56,58),(53225,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(605,![21,-40,5,20,-17,-15,-4,33,-1,-9,25,-4,27]),(1431,![18,8,38,-9,-15,-11,0,16,-12,-11,-1,1,-40]),(767,![19,-9,-18,11,31,34,-5,14,-10,-31,-12,-40,-18]),(305,![4,37,-40,16,-1,-39,-13,34,24,14,3,-13,-19])]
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
theorem conclusion : AffineWireTree.Solves t7682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7682

namespace W113Vega13.C00.N7684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x75c4baa8cdc9a708,0x110021000111,[.raw 2 0x35fdfd5 12 0x13002060401390134012d06]⟩,⟨2,0xa6051925e9faea40,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0xb94515be13308090,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b02323a1939323832330228032714190a173c0e140d01fa15]⟩,⟨2,0x4ab210b1adebd640,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b021e3a23391e381e33052e01280a201a1924150a14140a7d17]⟩,⟨2,0x469cecfcb3668e30,0x110101001012,[.raw 2 0x35ddf77 8 0x13a02012d020204]⟩,⟨2,0x6717f95f6940d470,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020204]⟩,⟨2,0x2f05628a17f93a00,0x110200010111,[.raw 2 0x35ffdd5 10 0x1340132013006013902]⟩,⟨2,0x706d107a0564988,0x2110000010111,[.raw 2 0x35ffdd5 8 0x138020204013902]⟩,⟨2,0xb99c7f05ef53498,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x1f49d5ff44646448,0x1001120111000,[.raw 2 0x1f5f57f 12 0x1390134012d060130020604]⟩,⟨2,0x329ce415e9a72490,0x1211011000011,[.raw 2 0x1d75ff5 26 0x323a1939323832330228032714190a173c0e140d01fa15012b02]⟩,⟨2,0x23809483e8d73ecc,0x2110000010011,[.raw 2 0x35ffdf5 8 0x138020139020204]⟩,⟨2,0x1ceab1f5181a4960,0x1001010110102,[.raw 2 0x1f775df 8 0x12d020204013a02]⟩,⟨2,0xf551bb1ed5ce6a0,0x201101011001,[.raw 2 0x3f5dd7d 29 0x137020539143805350a310f3001270a24282302200219061802151e19]⟩,⟨2,0xfc5085296ace2d4,0x1210000010011,[.raw 2 0x1dffdf5 12 0x138020139012c012b020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7684.length) := [(0x241231eeee6050a0,2,17),(0xad55e9d3c2448648,2,39),(0x1bf11b5eb04d4590,3,22),(0x47e5bb115a1d6a6f0,6,29),(0xaab40c49cc01c440,10,22),(0x172aa80bbe37258d8,10,57),(0x4eff0e172bca317b8,10,58),(0x7324b7694269f1f4,13,56),(0x27547dedd8682630,14,14),(0x192f7e4cc521b7210,14,48),(0x488de8ed8349bf30,14,52),(0x1af70e95b6cbbe090,14,58),(0xbe01c4478f57cc80,17,35),(0x68dadf1172c9a418,17,48),(0x2e93e2853c26e524,18,56),(0x29737117bc094aa0,19,32),(0xcdc2f866c09a1e78,21,52),(0x10a9f37508edbd4e8,21,57),(0x72e50bf6e731380,22,24),(0x82adc3198b5da708,22,51),(0x3499a149b7d123b8,22,52),(0x110215966264bc90,22,54),(0x199f7e837db3a910,24,35),(0x322e1a819fd415200,24,45),(0x2f6df8449dbc55aa8,24,46),(0xe2092c7c472c868,24,51),(0x1268b90505d64bea0,24,54),(0x125bf3d11cd6784a8,24,55),(0x1506bf780cbb94320,24,57),(0x21fa42bc723992e20,24,58),(0x62487d567c12d520,25,29),(0x18ba84fd23bfbfe0,25,32),(0x423583ed5a551c0,25,35),(0xc9a17bac675fab18,25,46),(0x6873aa2cfe15c30c,25,56),(0xbc260378db5ee2c0,26,56),(0x102969c4ae363d40,29,29),(0x2ee42b368d20b7b0,29,32),(0x9836d087c33c5e20,29,35),(0x362d75d29103950,29,39),(0xe761a1159263370,29,52),(0x8709a676c44bf678,29,55),(0x24d7f1a90a34be98,29,58),(0x11f1129f7e1a06c28,32,46),(0x22b67dd693436938,32,49),(0x76aed4aad1223370,32,50),(0x447749cb3a8e6e70,32,56),(0xdf87fe028ca63f70,32,58),(0x1fbe5fd6f5aae7d38,33,46),(0xb13a4682bdd2858,33,52),(0x13d62ed3a54703baa,33,56),(0x3e753641e09fb99a0,35,43),(0x326c52a03828464,39,52),(0x1650aeadb94cab95,40,56),(0x98023d90657368b0,43,55),(0x6557bc34950916ac,43,56),(0xb412ed877ae40370,45,55),(0x25f80a51ac90fed10,46,48),(0x348e590feaac0cc34,46,52),(0x3c32c0b1f598900,48,53),(0x2406292c46a483cd8,48,55),(0x265e76e0d728e430,48,56),(0x22812aa1e343a73a0,48,58),(0x2b682284f73211a80,51,54),(0x1bbd7ea7f8979e3b0,52,52),(0xde318f2fbfd543d0,52,58),(0xa0c70e2d58bee910,53,55),(0xe0ab1fbce76344bc,53,56),(0x9e60b6e0371ed5d4,54,54),(0xa5f833aa6e198143,54,56),(0x59bcc3b799e8d42d8,54,57),(0x3bbfa76a092d6d838,54,58),(0x195f1d6d2efb16c38,55,55),(0x221040761494c8636,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa046e295f3271930,![2,-2,-2,-1,1,4,0,0,-2,-2,-1,-1,-2]),(0x6567b0044780b60,![2,0,-2,2,0,0,-2,0,-1,4,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t7684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7684

namespace W113Vega13.C00.N7685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x64010fb25e8eabfa0ad10,0x1001010121100,[.raw 2 0x1f7775f 19 0x13a02030405380a240220021f041d02190f0d]⟩,⟨2,0x392618e77c23d8d2e9f20,0x1001020111100,[.raw 2 0x1f7f55f 10 0x13a020304012c022404]⟩,⟨2,0x3fe4e32942a3bc91eedd0,0x110020001111,[.raw 2 0x35fff55 23 0x130020304053a0a390531052f0220021d041902180f11]⟩,⟨2,0x5da6d7563e56244a4dc30,0x110021000111,[.raw 2 0x35fdfd5 12 0x13002060401390134012d06]⟩,⟨2,0xd3f9a679618043135f4a8,0x110101021001,[.raw 2 0x35ddf7d 8 0x13602013a020104]⟩,⟨2,0x70388a61e19a6aa3164f8,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0214390f380a360a33052e0220021e021d081902160c1502142819]⟩,⟨2,0xc69abffafae9d9cccc3d8,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b0264397d3819334b2c02280327141f0a1d14190a160a12460e140d02de1b]⟩,⟨2,0x44d337c22d3f1f1262250,0x210010000111,[.raw 2 0x3df7fd5 33 0x1300202de3902de3801af37643401af2b0b270426461c6e190a12018c1105d517]⟩,⟨2,0x459b2b1d0f987f9260170,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x2dc57ba74d0e0e8b7d8b0,0x110101020011,[.raw 2 0x35ddff5 19 0x5380a240220021f041d02190f0d013a020304]⟩,⟨2,0x94fdd925d4d4077176a58,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x6fe7f80005cdc81573e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x39738d82139f55e08d900,0x1001020110100,[.raw 2 0x1f7f5df 25 0x13a020a3905380a360a330a24061f021e02190a030a011915]⟩,⟨2,0x1c94dbd9ab1aa6f4988d8,0x1001010120100,[.raw 2 0x1f777df 8 0x13a020136020104]⟩,⟨2,0x421fb3534236376325d98,0x1001010120110,[.raw 2 0x1f777d7 8 0x13a020104013602]⟩,⟨2,0x5727821f82676d5745f0,0x201101011001,[.raw 2 0x3f5dd7d 32 0x137025f3a0f396e380f357d301e2e07274624642312201e1906151e1001eb1b]⟩,⟨2,0x3d7e4ffbf36e5f765ca0,0x1201100111000,[.raw 2 0x1f5f57f 14 0x1390138012b0209080130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7685.length) := [(0x4475a3a14d7a467af1130,1,17),(0xb696514440f86ac1749a8,1,39),(0x1331c2b63d31baf6634bf0,2,39),(0x3de5e42fd11a37973a268,3,41),(0x23f4661ec17c8887b84e40,6,29),(0x89c152751af2a68ce968,6,42),(0xce8bc6418c66dc38499a2,13,56),(0x25e115b9f436c11d243800,14,48),(0x3e37db15f438207216a50,14,53),(0x87fdb01967a2a010425e,14,56),(0x82f0539eb0d2e9e8cb6e0,14,57),(0x6cebb532a22da744709d0,17,43),(0x1cd75234e773fd2c5bc48,17,49),(0x185e4555bafbdc66c191b0,17,56),(0x335d45f6da1c9261265e0,19,58),(0x3c5b9314d3ccf2fe69b50,20,22),(0xe5e3a67412dfc17fcca48,20,56),(0x2e16c0a26af7df5a15470,21,21),(0x319e37c56621d0e8d45e0,21,25),(0x410c4eda994e2e8876a10,21,33),(0x143324670a4f74598ff9b8,21,57),(0xbd7adfeab2156a04ae90,22,30),(0x7ea58a4bd2591509ec998,22,46),(0x110f4685b104165cb89048,22,49),(0x523d0d3108a43624336d8,22,51),(0x7ad147743de3813dfeb40,22,52),(0x2d682400acc5faf7774ce0,22,54),(0x183109b807ff603c83e98e,22,56),(0x1feed94a24df5b81e4d4d8,22,57),(0x7e8d5b532ed21142eae48,23,56),(0x2f1d2b61146bdb71f4290,23,58),(0x916c525b1d5784549850,24,24),(0xdd1262bcd3b11a88842d8,24,51),(0x28c5872dfa83476c86d380,24,57),(0x16fc4967d94e05d073fc0,25,25),(0x129fb659b08a244a6be70,25,29),(0xee64f0c943f886ecb8250,25,50),(0xae7f61e8b5b54f4dab0b0,26,35),(0x23825af70fb67f878248c0,26,43),(0x11f4a68f868842eca79ac,26,56),(0x1d8e93997ba53005dd6290,26,58),(0x4a4828f4ea95dcf4f95b8,27,57),(0xb72c7414613baf0d2fe20,29,29),(0xd19d172d8b139ed38c9a0,29,32),(0x2295fca2391e9f776c90,29,39),(0x16ab08b09c58ea79eda8ea,29,56),(0x2f569311a11dc8d1008948,29,57),(0xecfd399bb12aafa23bce8,31,46),(0x174314c9e1eee830831720,31,58),(0x4287c99fa33eac5503cc0,32,33),(0x159110797af02d57af2ce0,32,36),(0x211b11621268dba46d7540,32,46),(0x107ae0ec442112092c2468,32,50),(0x40056baae629f88fffa70,33,35),(0x275211d99632a5e4a9978,33,39),(0x2c84ecfb4d19241c7ccf0,33,46),(0x28d26b37d9b9ae0cd0129a,33,56),(0x335a01cfa7ce31d6f13d8,38,46),(0x1087e53f54c2392b2d40,38,51),(0x1b293ffac900cd74ce4fc,38,55),(0x3c7be6ca79a33214e788e,38,56),(0x8098a9ca53fa48c094644,38,57),(0x6d62bb26faca7e524ef0,39,46),(0x146587f4e70abfb3a48ac,39,48),(0x12b469975934eb5e6564,39,52),(0xdc30fc7a789241efc678,39,53),(0x25da8246e8fc3f854ae7,39,56),(0x1740358388ab663f6b7580,43,43),(0x21a9837fde06a706d84b08,43,58),(0x6049c2da736f00bd140a4,49,55),(0x2a3bf197e227e0e532c7dc,51,55),(0x5d2799571b938c2bac5a4,53,53),(0x2d48f331aacbc26c402078,54,54),(0x3537f15538d786bc7308d7,55,56),(0x398d74a49217c4c1e7454,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7685

namespace W113Vega13.C00.N7688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1fefbaaf94bb26298,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x43689c0f6333a8148,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x6526cdbfadeb46620,0x120101011000,[.raw 2 0x37ddd7f 27 0x13a0205350f340f310a2e1e2d021d0e16101502140413020e4117]⟩,⟨2,0x3d356f11e19b3e4a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a1da8cf5824960,0x110020001111,[.raw 2 0x35fff55 31 0x13002030401963a193819354b324b314b2d012a04273c1928180a1501c817]⟩,⟨2,0xf554bb96ba5d9c38,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x167e3b444952edb70,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6cae754029305bc98,0x110020000111,[.raw 2 0x35fffd5 22 0x1300201af3a64340b2704266e19461801961704a60f]⟩,⟨2,0x79f5c124bcb6f738,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x338294a9c4345f0ec,0x1001010120111,[.raw 2 0x1f777d5 27 0xa350f3419311e2d0a2b041d141a06190e15021304114617013a02]⟩,⟨2,0x17a81eab82945b69c,0x1021010100111,[.raw 2 0x1f777d5 27 0x5350f340f310a2e1e2d021d0e16101502140413020e4117013a02]⟩,⟨2,0xd710360cb8f6de98,0x1001010120101,[.raw 2 0x1f777dd 10 0x12d020204013a020104]⟩,⟨2,0x1eb090347db106f20,0x201101011001,[.raw 2 0x3f5dd7d 10 0x1370201310223020c06]⟩,⟨2,0x1013b87b4cd4621f8,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7688.length) := [(0x16b2031630f3b53730,1,19),(0x4b56e66c61507417a0,1,48),(0x20144c39563e3621f0,1,53),(0x515c26e614219250,2,39),(0x15aa78265002057610,3,20),(0xbfa52d7a8611072c0,3,24),(0x656b8effd570558020,3,45),(0x3497f680af30557d0,3,51),(0x8a446ee8c86a0dc150,3,52),(0x1192a852bf5d0b9a58,6,49),(0x20ef9d85b760329d30,12,18),(0x17ecd66773020c4970,12,22),(0x3bca86a8612405cc0,12,31),(0x1746fbb1a48cca1430,12,33),(0x198d976a39a1123918,12,53),(0xdbc99522a592c96b8,12,55),(0x3e45b20a38efbacf8,14,46),(0x191acfa8bd25fae40,17,46),(0x22682c0804c4a3c0,19,53),(0x10e5ac728bc5b1a60,20,55),(0x56a64f4ab287f9210,20,56),(0x1b0cf1a515ae5e35d0,21,36),(0x1bd1635a94274b8d8,21,39),(0x50c49e10cdc1311c0,22,36),(0x4e9a4812da191b8,22,46),(0x11232a81ee6f7f17a8,22,51),(0x78f8f7336f17cff58,22,55),(0x3c7de46c7721139e0,23,36),(0x28f7caa0866f76012,23,58),(0x1f86949c3174bb3f0,24,25),(0x19a9635f557ede0e50,24,36),(0xc8f18935d64763c8,24,39),(0xb5bdc7f194f16a0,24,56),(0xe7f944ba34823600,25,25),(0x3bb67ffc51c8eee20,25,29),(0x1fdb9c94b0ced7720,25,43),(0x48e19936c56572180,25,49),(0x8527e6d5ab38e9028,25,50),(0x353ce5f60a898fe80,25,55),(0x258b9baf2a5beba10,25,56),(0xacc6fee5b84a46810,26,36),(0x4019a36d80f72d90,27,58),(0x11d8bff029b41d4b0,29,29),(0x5f1d831ac50f46e0,29,39),(0x8ad37ee1632cd5d88,29,53),(0x328cc2e355ee954f8,29,55),(0xc5f7e88b15efef830,29,58),(0x787878bc8a264af70,31,51),(0x3760229ef6f96b906,31,58),(0x3bbc962f66658ca30,32,58),(0x367f13cc98233b730,33,36),(0x5379b1bb4ffaf4018,33,46),(0xa5a5c277aca065b58,33,49),(0x391cd2ef620373c8,33,51),(0x9b92927e56367b662,33,58),(0x7f2bc3f8dbb9a9e0,35,39),(0x1a66df2d9af1f5db0,36,40),(0x7c715433d8b1eda58,36,45),(0x71805505479449c0,39,46),(0x1e5c5ceb44b046084,39,48),(0x41e52a667423b0f0,39,49),(0x282ba428bae1447ac,39,52),(0x1491f8cc5327b82dc,39,53),(0x721e52fc2856cea5,42,58),(0x1534c523db26b0a6ec,43,43),(0x7b14a1780c800ff9c,45,55),(0x161031358faa4158b8,46,46),(0xcc21290896ee8de4c,46,57),(0x180e089098542be0c,47,53),(0x1cad5bdf3f8181bf8,47,58),(0x73d929c3b5663d904,48,48),(0x23f2676a38ecb9082c,48,53),(0x1ddb49f712446ce54,50,50),(0x1986776fc7de49e350,50,56),(0x227271f471913872bb,50,58),(0x28f591c72c194038e8,51,55),(0x47e093ca1b2bd6868,52,53),(0xcecd34be8bf54f09a,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7688

namespace W113Vega13.C00.N7692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2b49b,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,44441,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x375e4,0x110101010002,[.raw 2 0x35dddff 8 0x13c02013a020304]⟩,⟨2,0x1ef52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,51844,0x110121001110,[.raw 2 0x35ddf57 17 0x13d013901380131020c0201020d012d02]⟩,⟨2,0x1de4e,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013c02]⟩,⟨2,0x19120,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,42882,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,39106,0x1001010100211,[.raw 2 0x1f777f5 6 0x13a02013902]⟩,⟨2,48713,0x201101011001,[.raw 2 0x3f5dd7d 10 0x1370201310223020c06]⟩,⟨2,14295,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,2688,0x110021001011,[.raw 2 0x35fdf75 28 0x13d0201af3b7d3a1931322d012a04290a190182180a140a1302de15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7692.length) := [(1476,0,0),(3611,0,1),(4680,0,2),(3749,0,3),(3305,0,4),(3967,0,5),(3856,0,6),(4233,0,7),(3914,0,8),(3918,0,9),(4342,0,10),(3878,0,11),(3875,0,12),(2155,1,1),(4835,1,2),(4146,1,3),(3284,1,4),(5168,1,5),(3275,1,6),(5240,1,7),(2466,1,8),(3782,1,9),(2477,1,10),(2713,1,11),(0x16cf24,1,12),(0x30a0a,1,51),(0x37e510,1,59),(0xa5ebe,1,61),(3024,2,2),(3551,2,3),(3385,2,4),(2743,2,5),(3460,2,6),(3489,2,7),(2330,2,8),(2888,2,9),(4970,2,10),(4150,2,11),(3585,2,12),(0x26282f,3,3),(3986,3,4),(2674,3,5),(3753,3,6),(3104,3,7),(4819,3,8),(3697,3,9),(4999,3,10),(4247,3,11),(0x3b0cba,3,12),(0xca6b6,3,24),(0x30a39e,3,43),(0x4acbd1,3,46),(0x2f8a76,3,49),(0x2a3559,3,51),(2169,4,4),(4308,4,5),(4095,4,6),(3866,4,7),(4037,4,8),(4297,4,9),(3351,4,10),(3921,4,11),(4212,4,12),(1638,5,5),(4719,5,6),(2922,5,7),(4392,5,8),(3916,5,9),(4115,5,10),(4259,5,11),(4760,5,12),(1931,6,6),(3695,6,7),(3660,6,8),(4094,6,9),(2858,6,10),(3604,6,11),(3911,6,12),(2187,7,7),(4162,7,8),(3282,7,9),(4449,7,10),(3135,7,11),(4110,7,12),(2299,8,8),(4093,8,9),(2906,8,10),(3577,8,11),(3243,8,12),(2214,9,9),(3416,9,10),(3941,9,11),(4259,9,12),(44513,9,39),(1746,10,10),(3498,10,11),(2689,10,12),(2134,11,11),(3017,11,12),(2526,12,12),(0x2cdc87,12,36),(0x15a97e,12,53),(0x146f81,12,55),(0x2d54c4,12,56),(26441,14,61),(0x3e815,20,36),(1204,20,39),(0x27e57,20,53),(0x72d9e,20,61),(37399,21,39),(32436,21,61),(29516,22,36),(61356,22,61),(0x232f8,24,36),(37,24,46),(7925,24,55),(5433,24,58),(0x2d903,25,36),(0xea7a3,25,55),(8879,26,39),(10289,29,39),(46606,29,53),(0x2705b,29,61),(753,30,39),(5280,32,39),(0x2a9e8,33,61),(54688,34,39),(0x31e178,35,36),(25986,35,39),(53129,35,53),(0x38457,35,58),(10831,36,38),(0x7618f,36,57),(0x608e55,36,59),(2,38,39),(20633,39,51),(59732,39,52),(96811,39,59),(0x6138c,43,50),(0x3298f,45,55),(0x346f8,46,52),(0xd27fa,46,53),(0x5bbde,46,56),(0x2637a,47,55),(0x33649,49,50),(37298,50,61),(0x156e3c,51,53),(0x43d41,51,56),(0x7bf1e,52,53),(0x35859,52,55),(0xc2663,52,58),(0x1e15b9,55,59),(0x6ec76,55,61),(0x2024b,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93,![7,1,16,15,-12,-6,-24,40,-10,-11,1,-26,-11]),(1730,![3,30,1,-35,-4,-40,11,12,3,-7,23,11,-9]),(2408,![19,12,-16,22,-3,-13,14,10,-13,-2,-3,4,40]),(780,![12,-1,40,-5,-10,-8,-5,-11,-28,-1,15,7,2]),(877,![2,-24,15,25,-9,30,-21,40,-25,1,-35,-26,-4]),(1056,![10,0,-7,10,1,-2,12,3,-7,-9,0,-1,40]),(43832,![1,-3,-4,0,-1,-1,2,1,4,1,0,-1,-1]),(1358,![8,-28,-40,-2,-11,-6,22,13,35,6,3,-10,-6]),(1551,![7,1,6,-3,-8,-36,-2,-18,4,5,40,20,-20]),(263,![12,-2,11,-25,-21,11,0,14,0,-40,10,-6,-6]),(286,![19,19,-11,5,-5,-24,11,18,-14,-4,6,0,40]),(2292,![4,24,40,-10,-4,-8,0,5,-25,-25,8,2,-12]),(1436,![4,25,-4,-14,4,20,4,20,-20,8,-27,-23,40])]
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
theorem conclusion : AffineWireTree.Solves t7692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7692

namespace W113Vega13.C00.N7694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x397b1b5eef6ee1f5d99cc,0x110101020110,[.raw 2 0x35ddfd7 23 0xa3e0a3b05380f3405300220021d06191911012d020304]⟩,⟨2,0x1b29d563589d7b55e23e4,0x110101020100,[.raw 2 0x35ddfdf 25 0x13b02053d05340a33052d0a240a22021a08190a0c3c031915]⟩,⟨2,0x1b6e7116e93ca7c5b2328,0x110101021100,[.raw 2 0x35ddf5f 25 0x13902053d05340a33052d0a240a22021a08190a0c0a031915]⟩,⟨2,0xe885dd7330c7d10a3a78,0x110010000211,[.raw 2 0x35f7ff5 10 0x13002013d0206020306]⟩,⟨2,0x134e651c953574d5df79e,0x110121000110,[.raw 2 0x35ddfd7 10 0x131020604012d020304]⟩,⟨2,0x1ff90453a8c6fd88ed7e0,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x2909f6388b750fb8f4e6e,0x110010001211,[.raw 2 0x35f7f75 10 0x130020304013d020604]⟩,⟨2,0x3788fe01ca246ab2071ea,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x60800e6e589dfb100e56,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5f11703b1aadef8f5dee,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0xdf1442c9b05232ed795e,0x110101010002,[.raw 2 0x35dddff 8 0x13c02013a020304]⟩,⟨2,0x20bf655e29bdfcb606214,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x5815aea4a79ec2359f2,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x183ff31047728fde0c886,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x14f91df19378f99fe124,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0x616e8b50282d8b20ea04,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x17412e2b89298b75c3626,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013c02]⟩,⟨2,0x5a622423da73f1db9054,0x1001010210011,[.raw 2 0x1f77df5 27 0x53d05340a33052d0a240a22021a08190a0c0a031915012e020604]⟩,⟨2,0xaf5e809d5713801155a0,0x1210010100110,[.raw 2 0x1df77d7 10 0x1310223020c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7694.length) := [(0x24f2076165c4a49f3320a,3,38),(0x151e0adc41f0a7ccd65c2,3,40),(0x9aa20e3965080d2145504,13,55),(0x3f328657435cb7bc307e2,14,46),(0x57d5fada660213cb79e74,14,51),(0x9487fcc2b76251ff757be,14,62),(0x4f31003776b59f27bc4bc,16,62),(0x5f26ed75cfd345e4e4172,17,46),(0x100cfef33e7039f3ff196,18,51),(0x4f6e8336454608b53e50,20,38),(0x22719b4a6ffd1059880c,20,39),(0x3305890f1281516a4ea0a,20,48),(0x1e9f8a697acf3e1ae23e8,20,53),(0x2eac895cb93f780ee157e,20,56),(0x2c96eceb6e7980588f0aa,20,57),(0x62e7151f3e8f84ab1cc,21,39),(0x83a4157c23ced1f186316,21,49),(0xef44707b8569ccd2294,22,39),(0x83b38f9e3d406eb813c68,22,48),(0x5185eac7a532e67a801d4,23,51),(0xcbfbb6f9fe2ddebbcd796,23,54),(0x515efbe34e977a7f74832,24,45),(0x44532e5636ce6e88a3562,24,46),(0x63073f98d790b9976c024,25,25),(0x28f88c11e25d9782911e0,25,32),(0x8fbc0aabd261c29b3848,25,39),(0x1efca61f6ca3cc534351a,25,43),(0x39de0dbd4546515b77504,25,59),(0xa8700dc971bb3b27c691a,26,43),(0x788eba6ad11119f60ff22,26,62),(0x41a44e60cabcdd91db4ee,27,46),(0x172217e0227887a1044f8,29,35),(0x7db1eb2d12f4d6f404f6,29,39),(0x39aea721f22bc5619358,29,48),(0xf3faf7892512792ecdc0e,29,59),(0xc2ca2867971fd6d03cd4,29,60),(0x2b7bd9a16319e3fe80d00,30,62),(0x438ae564235374e28d802,31,46),(0x42240f7fe217ffa3c369e,31,49),(0xd7a9c50395138110e37f4,32,46),(0x22bd4f912c96add77fc16,32,56),(0x4140dd1f68e76a1b34da6,32,62),(0x4a332c4c3f1da0e70b7e,33,43),(0x4ade1d76f2ca689e8314,33,46),(0x12901793e6bac597b15b88,33,51),(0x13d51a03db5adffdcf9d50,33,62),(0xa702a7ca5bda62af7364,35,39),(0x476d3673562098e50b2b8,35,43),(0x230a6549526d236dd65944,35,52),(0x867722a5977ba1124128,36,40),(0x1b50e6a987ac43ed32e5e,36,54),(0x392dc7d745777877fc26c0,36,57),(0x10a8aa065db406efd4d994,36,59),(0x208c4dd679a8b037df72,38,56),(0x1238317a96616ff2d04a8,38,62),(0x1828a8a5b59127236dd,39,39),(0x270f3e3c7d0cbf0f2ce3,39,56),(0xd4c2f9f2d4119b8ee1e8,39,57),(0xbc384a7426012c578b48,39,61),(0x43217da3acafc96468d2,39,62),(0x366451941bb8aaa3c466,40,56),(0x88648b0ead1f0054d8a2,41,62),(0x1fe42fa7444da7495ddb,42,62),(0x4c8eda07b3061b43359c4,43,43),(0x2ad572dee513bbccc1679,43,52),(0x2dbdfbd818712eb3b85b7,43,61),(0x135508277b5dec349e9df,48,61),(0x3fc9aaeb16ba09cf41b51,49,56),(0x3f2363cdba2135f479227,52,53),(0x11bde8139e5523b1ede13d,52,55),(0x1b02cc7bd3db8d0a74354,52,62),(0x8876106fd2a98328033f8,54,56),(0xe6b5f36787c9a4ebf5ad,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7694

namespace W113Vega13.C00.N7696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xacd8b51c51e76b02,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x394dd89979b99b230,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11dca89e16700377a,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13f0135012e06012c020304]⟩,⟨2,0x3b68bf71cbf1b63a2,0x110101010002,[.raw 2 0x35dddff 8 0x13c02013a020304]⟩,⟨2,0x323bb413920350,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x11ad920299fd04db2,0x110101020001,[.raw 2 0x35ddffd 12 0x13c02013f013a0139020308]⟩,⟨2,0x7bf2246cb7b86048,0x110101020100,[.raw 2 0x35ddfdf 23 0x13b020a3f053605330a24041a02190216021214031413]⟩,⟨2,0x32aa495cda88f83d0,0x110101021100,[.raw 2 0x35ddf5f 27 0x13902143f0536053305300f2d1424021d061a0419041604133217]⟩,⟨2,0x1a3bf61c20fc0314,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x36072960a31d1cd9e,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013f0137012e020c02060a]⟩,⟨2,0x25fe4541f0994b990,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013f01380136020c08]⟩,⟨2,0xc8ed207ebf77fc58,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c04013f0137012e020608]⟩,⟨2,0x50421174ceb6f4c8,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0x93954b81b308c5ce,0x1001121111000,[.raw 2 0x1f5d57f 12 0x13f01380136020c08013002]⟩,⟨2,0xb22bec7240b51218,0x1001010121110,[.raw 2 0x1f77757 12 0x13f013a0139020308013c02]⟩,⟨2,0xec9503b18511bc58,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0xdce7ec428a7ac380,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,0xd11c57be9c795ddc,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x1244e9a8bfa9fd4a2,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7696.length) := [(0x25ac9d12ee7d100660,1,43),(0x381e66743c1b27f83e,1,53),(0x44db6ea0455163bf1c,1,63),(0x21a4b9a6343730e864,3,16),(0x24f155c5215eecd3c,3,19),(0xa1d6bb7b18b573438,3,22),(0x115586c8f1707c9044,3,26),(0xfd14bd8fe62ad140,3,28),(0x10eb85ec29e5d4472,3,41),(0x9881d991cb5374e7e,3,51),(0x4d478dfca272d758,6,29),(0x3da2a7f22c6be5bc0,12,14),(0xe470558ca38add508,12,48),(0x34aa06702327f65d02,12,53),(0x2600ba05f1fd6ccc64,12,55),(0x2d795a41614287c04,12,59),(0x546121355411227b0,14,51),(0x3bd43a5053cab337c,17,46),(0x4705fc308d3a76a34,18,35),(0xbd4861ac1c7571368,20,36),(0x65fdb9fb1079e658,20,39),(0xc412bb9d50cfd82a2,20,60),(0x73ef71c3e56bd09a,20,63),(0x568794142442c2e60,21,36),(0xe3555b2a166b5c3c,21,39),(0x2a0df39e7f9a0416,22,39),(0x1c00a454cb3c4c82,22,54),(0x7f8a2cc40c73027e,24,45),(0xa1c77edb460c31acc,25,36),(0x8096f7e56f409138,25,46),(0x664ccd812b1fa6a8,25,54),(0x15d40c40a2b1f2d16,25,55),(0x50d3ebf15f3986de0,25,63),(0x42ffe7b7101ef438,29,39),(0x58fa322224bf9c0e6,29,54),(0x983a6d00234ebcdca,29,55),(0x835d96451f7809886,29,60),(0x4711e9f216e51b8d8,30,36),(0x3cfdae2bf4ce25760,31,51),(0x58d8c50c97bdf11c,33,39),(0x1a9ce0c3e093fcc07c,35,46),(0x128b76c6b22c6d00ba,35,55),(0x1a4891db87bc636d2a,35,61),(0xe865b6025e5100ee,36,40),(0x464ecff6777f9d8ee,36,49),(0x363e15b91969b17e6e,36,59),(0xb4e67f666fd20ff50,36,60),(0x1c9cf239ab72623b82,36,62),(0xdc71180971ffe1b0,39,48),(0x1275f7f19f24cfe29,39,52),(0x102c0560ea8a1b4a6,39,59),(0xffbb60a2e63c98ee,39,61),(0xc2acb758cfbdafc2d,43,46),(0x6afcc2ea53568c7d0,43,61),(0x3d11b68e602fd8a4,45,56),(0x8ff3891cc6062d2b2,46,53),(0xb43aa70cde60f14a0,46,61),(0x482ea96ca9219a522,46,63),(0x147c2e9b0cbde9c685,48,48),(0x10e2c55779148e06ff,50,60),(0xf2904fc9dd72b3e1a,50,63),(0x6304ccfbe7161cb5,51,54),(0x21ed1afbbc5da15e7,51,57),(0x2949ae1b6efa730aa,52,55),(0x6e99998847b005434,55,59),(0x10c900e99f592ba5c7,55,63),(0x57defa67d120d6071,56,56),(0xa119246476cd4fe52,57,58),(0x233754bc58430b133f,58,63),(0x34cfc9fd41b953054,61,63),(0x176ba0aec6e6ffa49,62,62),(0x2b4a895d6de2afa30,63,63)]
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
theorem conclusion : AffineWireTree.Solves t7696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7696

namespace W113Vega13.C00.N7697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2925f,0x110101001112,[.raw 2 0x35ddf57 8 0x13f020104012d02]⟩,⟨2,1735,0x110101020110,[.raw 2 0x35ddfd7 10 0x13b020104012d020304]⟩,⟨2,18682,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x43f5d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,11171,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x218bb,0x110101010002,[.raw 2 0x35dddff 8 0x13c02013a020304]⟩,⟨2,43950,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,17609,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,64930,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,5435,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x202e1,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,48174,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,11633,0x110010001211,[.raw 2 0x35f7f75 10 0x130020304013d020604]⟩,⟨2,43145,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,17416,0x1001010101211,[.raw 2 0x1f77775 8 0x13a020304013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7697.length) := [(3183,0,0),(5628,0,1),(6563,0,2),(6570,0,3),(6136,0,4),(6724,0,5),(6872,0,6),(6062,0,7),(6858,0,8),(5755,0,9),(6641,0,10),(6185,0,11),(6115,0,12),(3326,1,1),(6355,1,2),(6384,1,3),(6742,1,4),(7244,1,5),(6024,1,6),(6532,1,7),(6382,1,8),(6323,1,9),(5721,1,10),(6063,1,11),(0x19225d,1,12),(0x2528e,1,35),(0x1b31d9,1,43),(0xf10cd,1,48),(0x19a930,1,49),(0xa1fb3,1,51),(0x4a02a,1,52),(0x2ccb15,1,59),(3402,2,2),(6258,2,3),(6201,2,4),(6594,2,5),(6395,2,6),(6321,2,7),(6100,2,8),(5978,2,9),(6380,2,10),(6242,2,11),(6275,2,12),(0x19dd6,2,39),(3122,3,3),(6487,3,4),(6331,3,5),(6390,3,6),(6343,3,7),(6271,3,8),(6353,3,9),(6328,3,10),(6312,3,11),(6349,3,12),(0x57a8d,3,15),(0x7484e,3,16),(0x4e334,3,28),(0x5682e,3,30),(0x1ca6af,3,35),(20764,3,38),(19205,3,40),(0x1fe866,3,54),(83922,3,62),(3509,4,4),(6304,4,5),(5706,4,6),(6500,4,7),(6300,4,8),(6777,4,9),(5805,4,10),(6375,4,11),(6517,4,12),(2712,5,5),(5746,5,6),(6706,5,7),(5655,5,8),(7113,5,9),(6356,5,10),(6850,5,11),(6927,5,12),(3513,6,6),(6238,6,7),(6486,6,8),(6311,6,9),(7167,6,10),(6661,6,11),(6579,6,12),(0x38f016,6,36),(0x142f0a,6,51),(3239,7,7),(6370,7,8),(6441,7,9),(6115,7,10),(6301,7,11),(6329,7,12),(3152,8,8),(6683,8,9),(6714,8,10),(6610,8,11),(6515,8,12),(3207,9,9),(5914,9,10),(6070,9,11),(6137,9,12),(3503,10,10),(6358,10,11),(6187,10,12),(0x2752a6,10,36),(3069,11,11),(6155,11,12),(0x6a191,12,12),(7121,12,25),(0xf7d55,12,36),(36650,12,39),(0xb0c59,12,51),(0x252229,12,52),(0x119431,12,55),(11323,14,39),(1815,17,39),(921,20,39),(0x24bb2,20,48),(20656,20,63),(13046,21,39),(10000,22,39),(30953,22,43),(0x1a738,22,48),(4918,24,39),(0x348f2,24,46),(63749,25,25),(0x55c99,25,35),(16315,29,55),(10767,29,59),(80208,29,63),(19306,33,39),(92019,35,46),(0x773b8,35,51),(0x335452,35,61),(62236,36,38),(0x2c5a3,36,45),(0x1b5fe,36,47),(46872,36,56),(0x2b9da8,36,59),(0x142985,36,61),(0x161cb4,36,63),(55250,39,57),(47750,39,61),(0x8f443,43,46),(0x7e6e6,46,46),(0x2edc6,46,48),(0x77407,46,56),(0x1e84a,46,57),(0x245ec,47,55),(0x20a31,48,51),(0xaed86,51,57),(0x3e4fd,51,59),(0x61ca2,51,63),(0xc8e84,52,55),(0x7b1b3,52,58),(0x663ed,52,63),(0x8e437,55,59),(0x7fa94,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2046,![23,11,6,0,-15,-40,-2,3,-13,15,18,18,13]),(373,![5,-8,-6,0,4,6,17,-6,-1,-10,1,-2,40]),(4119,![9,11,40,0,-10,9,-12,0,-25,-23,-4,-3,0]),(385,![35,-23,8,0,-31,-33,30,-11,4,-11,40,12,0])]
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
theorem conclusion : AffineWireTree.Solves t7697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7697

namespace W113Vega13.C00.N7698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,80186,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x264db,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,43664,0x110121000110,[.raw 2 0x35ddfd7 12 0x131020604013c0136012d06]⟩,⟨2,0x279e7,0x110121001110,[.raw 2 0x35ddf57 12 0x13c01360131020608012d02]⟩,⟨2,52479,0x110120001110,[.raw 2 0x35dff57 12 0x13c0136013106012d020604]⟩,⟨2,1842,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002013c0136013206]⟩,⟨2,9711,0x110010001112,[.raw 2 0x35f7f57 10 0x13c0136013006013202]⟩,⟨2,4429,0x110101020110,[.raw 2 0x35ddfd7 12 0x13b020104013c0136012d06]⟩,⟨2,80353,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013c02]⟩,⟨2,82969,0x112101010001,[.raw 2 0x35dddfd 15 0x13b013701330132020a020b013c02]⟩,⟨2,3484,0x110101210001,[.raw 2 0x35dddfd 21 0x53b1e3619321930232e012908200e193711013c02]⟩,⟨2,82074,0x1001010102110,[.raw 2 0x1f777d7 6 0x13c02013602]⟩,⟨2,87659,0x1001010120110,[.raw 2 0x1f777d7 27 0x373c2d3b0a3a193405311e2d0a220e1902140213020d3c17013602]⟩,⟨2,29852,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x1ab62,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,12719,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7698.length) := [(9987,0,0),(20602,0,1),(19676,0,2),(20804,0,3),(21501,0,4),(21753,0,5),(21028,0,6),(21288,0,7),(21048,0,8),(21260,0,9),(20918,0,10),(20367,0,11),(21007,0,12),(10383,1,1),(21688,1,2),(20910,1,3),(21633,1,4),(22285,1,5),(20756,1,6),(19028,1,7),(20130,1,8),(20074,1,9),(20436,1,10),(21321,1,11),(20829,1,12),(0xbcfa1,1,53),(0x17c6e7,1,59),(9178,2,2),(20900,2,3),(21833,2,4),(21025,2,5),(21324,2,6),(21988,2,7),(21702,2,8),(21636,2,9),(20940,2,10),(20251,2,11),(20795,2,12),(10463,3,3),(20799,3,4),(20891,3,5),(20904,3,6),(20882,3,7),(20923,3,8),(20869,3,9),(20892,3,10),(20885,3,11),(20856,3,12),(0xd9451,3,43),(0x2e5d4d,3,45),(0x2aa329,3,47),(9973,4,4),(19706,4,5),(20801,4,6),(20909,4,7),(20722,4,8),(20866,4,9),(20819,4,10),(21510,4,11),(20989,4,12),(9230,5,5),(20989,5,6),(21977,5,7),(21367,5,8),(21291,5,9),(20999,5,10),(21342,5,11),(20818,5,12),(10383,6,6),(20570,6,7),(20688,6,8),(20716,6,9),(20854,6,10),(20981,6,11),(20871,6,12),(0x1a42ac,6,47),(10039,7,7),(20342,7,8),(20294,7,9),(20944,7,10),(20565,7,11),(20833,7,12),(10293,8,8),(20523,8,9),(20948,8,10),(20936,8,11),(20866,8,12),(10240,9,9),(20812,9,10),(20854,9,11),(20829,9,12),(10526,10,10),(20743,10,11),(20805,10,12),(10470,11,11),(20839,11,12),(10414,12,12),(0x1c6ef,12,21),(0x20985b,12,46),(0x2700e1,12,47),(0xfaef9,12,48),(0x216e2,14,36),(18085,14,39),(44247,15,46),(0x382c2,15,54),(0x4281f,15,60),(0xbb499,16,60),(0x2a651,18,59),(5373,19,46),(0x3fa6c,19,59),(6858,20,39),(0x1977e,20,43),(23096,20,54),(0x1a4fd,21,36),(89301,22,46),(84566,22,47),(0x203b5,22,51),(0x2191b,23,46),(14931,24,45),(0x811ae,24,46),(0x9a533,25,59),(0xb3d57,25,60),(0x48154,29,35),(31189,29,39),(64968,29,43),(0x2063f,29,48),(0x59cd0,29,54),(18724,31,39),(0x55b2b,31,46),(28826,31,51),(0x7bb4d,32,46),(29588,33,39),(0x969a1,33,48),(0x503020,35,36),(0xb633d,35,50),(0x2b37b,35,55),(0x33a91,35,57),(8778,36,38),(0x9bcb3,36,45),(0x4c069,36,46),(0x1d65e4,36,47),(0x6b5f2,36,50),(0x93234,36,53),(0x1b879c,36,56),(0x430e61,36,59),(20972,39,46),(27070,39,55),(18181,39,57),(95371,39,59),(32857,39,60),(84034,45,45),(0x58726,46,46),(0x3d8bc,47,56),(0x1ff90,47,57),(0x5f2e5,48,48),(0x264d1,51,53),(0x1376be,51,59),(0xec480,52,53),(47813,53,54),(0xaa512,54,54),(0x5fee4,54,55),(0x1f0d6,54,57),(0xdb8ba,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(851,![8,-40,0,0,-13,-1,-3,26,7,7,13,-20,0]),(406,![30,9,40,0,-32,-38,-5,0,-5,-5,2,16,0]),(1017,![6,-38,39,0,6,39,-9,-40,-22,-22,-4,2,0])]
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
theorem conclusion : AffineWireTree.Solves t7698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7698

namespace W113Vega13.C00.N7700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6168fa8a99b6d1dd116448,0x110101021100,[.raw 2 0x35ddf5f 19 0x13902053b0a3405310f2d061902160213190f]⟩,⟨2,0xae257a20c91d388433ff4,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0xfe508ef13711ec3b05eb0,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02143c0a3b053805360f330f2e0a24021d0c190e1502142817]⟩,⟨2,0x615efccaeb79177989547c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x11633a4763c9a8b0ca8258e,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x75e2d74d2023f52b21f4b4,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b021e3c193b0533192c012a02190c0e080d5011]⟩,⟨2,0x49e05d58bea55c15283a18,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x3a9b6c256ad35b3f31347e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,0x11adcf05a97d0178831a48,0x110101211000,[.raw 2 0x35ddd7f 21 0xa3c05380536053405330f2e022008190f11013a02]⟩,⟨2,0xc7e2c47a0aea576240318e,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002143c0a3b05370a2d0f2b0127041d021c0619021208112d17]⟩,⟨2,0x3752f32d48f45a759deaa2,0x110020000111,[.raw 2 0x35fffd5 28 0x130027d3c193b64383234032802270a1e0a1d461932181417029317]⟩,⟨2,0x41c371bf55ab3eb52e5956,0x1001010101012,[.raw 2 0x1f77777 10 0x13b0201390132013006]⟩,⟨2,0x8e5b7cbe08a73e56cdf976,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013c01380130020108]⟩,⟨2,0x34cd77663b8cfa519978c2,0x110121001110,[.raw 2 0x35ddf57 12 0x13c01380130020108012d02]⟩,⟨2,0x41567a91f5439dfe506342,0x201101011001,[.raw 2 0x3f5dd7d 10 0x1370201310223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7700.length) := [(0x624312e9c5d66d8956c11c,13,53),(0x4bbf5e7c2ee540cac6895a,13,59),(0x2c246cd5ceb87c0da6adb4,14,14),(0x3b0f0734f2ee32da56012,14,51),(0x538f0a5e242637f3494650,14,53),(0x9988ce030efd12d701377e,14,58),(0x69cb16300a4fb5e481b270,15,59),(0x12effe2c9c0a5b4f7e882c,17,17),(0x4c0d3916c9131a79d70440,17,19),(0x6695f05cf769baf57a34a,17,43),(0x293a9fd0a22fd6072109052,17,52),(0xcd7e6d853965bc429c507c,18,52),(0x1cd09e8b037db4f4a1690c,21,39),(0x18ccadb087acc9c01e30438,21,49),(0xbd485893823f0a7b97990e,21,50),(0x12535799ead94fafef9b7b2,21,56),(0xcbdb00fcb7ccc19c0f75da,22,46),(0x1343802ec4bd54cd8a9e992,22,51),(0xac495623c1c56d01d9b54c,22,53),(0xb6edb4d3a70217fe32016c,22,55),(0x1cca1ec0c1b86dd4f7f4630,22,59),(0x769445d0c2a8a00ed7c0c2,22,60),(0x157e2c4ed44fdd27cbe4cac,23,60),(0xa9065e921ba07ea63dfac,24,26),(0x717324e7e7006fb82e4c4,24,30),(0x456cd3d49850d772a3e99c,24,31),(0x61f71e218ca6268326bc4,24,32),(0xa292bf5898c9aafc4f82d6,24,56),(0x16aff50c4bd09ba9cce2518,24,59),(0xb1e134bc6028f585b107dc,25,25),(0xc1aede152426f8aac46abc,25,29),(0x136760183f75604d2590e0a,25,43),(0x33d045127b9d7bf8c782e0,25,49),(0x5dfb7e3ead01742d1f782a,25,53),(0xa868a92d5aa2266bbf9e8,25,56),(0x1eacfb78069c59c5dcf428,26,43),(0x17edb811cf82dfb21a34e90,26,46),(0x297b0c1df3dec64b4c0065a,26,49),(0x1871226e641a9858c91998,26,51),(0x2a481182b520a596586192a,26,59),(0x1779492122ae84a9c05c5de,26,60),(0x6a1785d28c87ffac0c0bc6,27,60),(0x5b8cd006150376de766e08,28,60),(0xb101e9ce5c9ee9e31a464,29,29),(0x55d5c4e9def8e867003a80,29,31),(0x265312fbcb579cd064b688,29,33),(0x1bad5be84ccc25e2c46734,29,39),(0x1ed7d956a1bfe52c5242ca2,29,55),(0x32ed8c01166653174227c,29,56),(0x22323790e2a68faee03ce8c,31,36),(0x1fc83fee2c1dec4a55b6c60,31,49),(0x1e83e533f6f65d7f993f286,31,51),(0x9b4760369da8221f9d6434,31,60),(0xb43dd0d57dab85060aa01c,32,36),(0x2b5d80950809aa01b7bde8,32,50),(0xc60008b4c930886b8f6e0e,32,56),(0x4a72e743f28f88641246c8,33,49),(0xac04499def186e4c372d14,33,51),(0x33b31c2b4edecc5a77e79c4,33,60),(0x2596cec3a46ee7fed7251a,35,39),(0x74b956f8a44ba30d005fa,36,38),(0x5898c2eb8a4fc1bf71615,39,45),(0x52142fbc2ec0ac178adb49,39,46),(0x1962efd34c548d691c801e,39,49),(0x377e276e1c91bc3a2dd2b,39,50),(0x1b583f7499ff07ea56c8dd,39,53),(0x32a54b00f9b35aeaf9cfc4,39,60),(0x675b1a181e04726feb375,40,56),(0x16b137b736fee3d2c903af,40,60),(0x62bfd2c5299007d8653ea,41,56),(0x1b856a2ee5eb77e7bafc1c,41,60),(0xb8b9a0903ec4826fe8cd9,42,60),(0x1dd0284233a5827ad882288,43,43),(0x21051e1873071a7a1ca389,43,52),(0x39be1ee2357037642894487,45,55),(0x426b7051bec5f1119ce87e,49,56),(0xb2607ef18c0ec872965565,51,59)]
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
theorem conclusion : AffineWireTree.Solves t7700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7700

namespace W113Vega13.C00.N7702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1ae613fb9904d6e71b0,0x110101021110,[.raw 2 0x35ddf57 21 0xa3d0a3905381434052c0221022006191e11012d02]⟩,⟨2,0x1a18f7b2de6fef96515c,0x110101001112,[.raw 2 0x35ddf57 10 0x13d013c013606012d02]⟩,⟨2,0x1b213a432543ae38c874,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2073c423a44ea8cb0a4,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x48a30999cd70f05970,0x110101201110,[.raw 2 0x35ddf57 21 0xa3d053c053b052e0420021e021d02190f11012d02]⟩,⟨2,0xc224f493f8858c3675c,0x110101021100,[.raw 2 0x35ddf5f 19 0x13902053b053a0a340f2d021d06190210190f]⟩,⟨2,0x1d31b4430d02b5a1d28,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0xc66686604ee3c04aba8,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x3b13932eac3ab889a44,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d020a3d053c053b052e0420021e021d02190f11]⟩,⟨2,0x2022643c33f701cb2b4,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0x37ae0c4c451c1cad76c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0xe2f7e6bba2f1b26e630,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x41fd53cb47dcad0e6c,0x1010101112,[.raw 2 0x3f77757 8 0x13c020304012f02]⟩,⟨2,0x5480896d658e06d8764,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7702.length) := [(0xdcd6dbd7dda4fee7e62,6,29),(0xd3375e232ff6452decc,13,55),(0x73532445ff817242c10,14,24),(0x1732201c2a27c45ea8d0,14,51),(0xb1be7c6063fdabf08c,14,55),(0x28a0ec16719165eb28f8,14,61),(0x26aeb9d799d7b8ae50d4,15,61),(0x9c35f8e252678accbcc,17,43),(0x240ffde5b449721d3850,17,52),(0x8cf9449a9f77f6000a0,19,35),(0x104c4b28604a2a7f7bb0,20,54),(0xde62cd320829ddd5a98,20,56),(0x347a0cab8602dc236718,20,57),(0x1012899984b4dd810568,21,46),(0x272b4281f5956a743630,21,49),(0x3812ee911139e1a65d0,22,48),(0x21c0d01238793926a354,22,51),(0x9c35f8e252678accbcc,22,55),(0x96ab8b8dd738033cca8,22,59),(0x2144df6c53d574aec348,22,61),(0x4c7d5bf64a1eae3fd08,24,31),(0x15b8e08d2f8bc383fe68,24,35),(0x16c357cc69fc1ee9100,24,39),(0xd87bd655d8fce16400,24,40),(0x71be9b5a5c25dd523c0,24,44),(0x769a81540a80ef2b5a0,24,48),(0x38049e9b9b87bade96b8,24,54),(0x331591a59edcdb6903e4,24,59),(0x23f7f3d0b8e70eacf768,25,25),(0x105efea914ce94d77060,25,29),(0x5ad68cf1a2240e2c2e8,25,32),(0x4eecccf71989aaad9128,26,46),(0x175d9504282410e6dfc4,26,51),(0x7f32717293752eadad0,26,61),(0x2a766a8e477bc310a0fc,27,61),(0x8187e598d6b998caa34,29,31),(0x7d1ce6a9b95df3b0f42,29,35),(0xfb25106db63bf745ec,29,38),(0x216704bb9f66516bdd7,29,39),(0x4d5a8655a4a1db77182,29,44),(0x27e881be9c6626a8ab5,29,48),(0xad85d91e89f03fb7a1d,29,53),(0x1945f508520a2b785f53,29,54),(0x1168a91db3a37b3868d3,29,55),(0x64ba82de9accc83d855,29,57),(0x9d51685ed7f05f64b30,30,46),(0x5531ade17afe711cb64,31,49),(0x75bdfbc39af64b69df0,31,57),(0x3aebe68a85229b27f94,31,61),(0x125ea218af15e10c9500,32,36),(0x5983ef91d43ec385b58,32,43),(0x328dea5719ab9d024f7c,32,46),(0x24cf95524768fa13ff20,32,50),(0x3d964c8a807ca950edc,33,48),(0x1e4b8ec3cc2f5d411f08,33,51),(0x2d95a3256bd57383152c,33,61),(0x122ba5c2adc73e81714,36,40),(0x36938ec9fdebf603324,38,59),(0x22e6593a60c70f6d6fe,39,46),(0x2be2a90cd7eea27f49a,39,47),(0x27eec6593a4dd935876,39,50),(0x1686400d11d4acfbcee,39,57),(0x22e89e9bfe3fff8de2c,40,54),(0x5f9e5abef7b1332a64,42,57),(0x5e656f3a9fa8b687cba4,43,52),(0x4457d23e2da2609cb71a,46,56),(0x272aafff270418874ec2,47,55),(0x1aa51dc22b3b4dc128cc,47,59),(0x503ff8fd0d85cbaafde,48,52),(0x3428e4f894a68046cfb2,48,60),(0x2a6a47746d768b1e8bdc,49,56),(0x8d229c6ab5d9eabd99a4,49,57),(0xca5111be1abbb442d3a,51,55),(0x4df7a0f6f1d946221e62,52,59),(0x1040c6be287242c67a48,53,60),(0x94b6d2b291917f80ae1c,54,54),(0xfc4bf00d89d5f64a852,56,56),(0x7f5fe8e6a02e637cb56,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7702

namespace W113Vega13.C00.N7704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12dcec8567092e57e388,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x71ddd5311a54b4c3e00,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x1aea59318e706622afa2,0x110101021100,[.raw 2 0x35ddf5f 19 0x13902053b0a3405310f2d061902160213190f]⟩,⟨2,0x107d538f7acb4a6270c2,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x70eb5c5c986d632080e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x256f73f99d2590aea60a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x2a19f9b8ab80b2d4b1e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0xc857fe2ff0bfdc3aa3a,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x814ed1536be1bfef572,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x12faad0c7ca42fcabd9c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8a88d7dac99d359b7a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7704.length) := [(0x4ea135e1363d0c5b8ca0,6,29),(0x186fa00ad518ed2458c,10,56),(0x1fcc33fbd2e5290d9e084,12,60),(0x1c39b90cf616932a3cec,13,49),(0x258cb464c0564312530c,13,59),(0x783f60ee79aad6ecff7a,13,62),(0xeb72e02834b7a8e40c4,14,14),(0x161737a49e963cd78d02,14,60),(0x44e187ef64039e16530,20,39),(0x2d129626d289249b70e,20,46),(0x1d0d17c52fb5e95cfd2a,20,49),(0x51511c5aa0ab41576998,20,51),(0x37cd56c1d0b419fe8d6c,20,54),(0x6eb2fb56f0c1182df0b2,20,57),(0x43615619ca20b7782f74,20,62),(0x42a234f3b969f514748,21,39),(0x203d7c8ee1ca4a80b768,21,46),(0x28ce08aa840dddb56b20,21,49),(0x2843f920cb620892660,22,46),(0x7e0c6613b5bc77aff08,22,49),(0x2932e0e8793f03ca5f6,24,39),(0x3a37adf17747b9b38dda,24,54),(0x613c5369d9555705e156,24,59),(0x19602d54244c98c588f8,25,25),(0x3dc7b8c73ef1fe2c21d0,25,29),(0x1c8c9cd79f400936eba,25,39),(0x3b9015f89d28f3da3124,25,43),(0x37d7fcb000de7e3e87b6,25,49),(0xc2dfe2b4a632b2d7eea,25,61),(0x3de32035f5ee7979dc,26,39),(0x8fadb84788a8c5afd0,29,29),(0x26adf74aa5f58412120,29,31),(0x1a4e9fec994c5cddb26,29,39),(0x1461dc6bfa1ede5aa568,29,44),(0x10449106986666f98fac,29,56),(0x775d2fbb0855f77f07be,29,57),(0x11297a6d801560684cba,29,62),(0x4a3fc56f718b6b49b48,30,49),(0x211589a369cf06192e70,31,51),(0x66b33370b8101f13ce0,31,52),(0x53b36f1e1f4f3b03fa0,32,36),(0x288385fbda56dc07658,32,39),(0x1dbb249f1358f7be2738,32,46),(0x8c3b8f8f37f629d1626,32,49),(0x6725ef0bddd14a3e18,33,39),(0x57f6b11e50c6ae6f134e,33,46),(0x105db80c03ba53a37562,33,49),(0x388d7a51fe2920d86920,36,61),(0x2cc70da7a511cd0fb9,38,39),(0x13c43ac5f63cae12d6d,38,49),(0x5474e74535fba49be3,38,59),(0x5413d9664e72c683bd8,38,62),(0x2512107444deb84249,39,41),(0xe9ac89d2673f405a7b,39,49),(0x5ca80a2437171820a00,39,52),(0x6854f19b0df60921dca,39,61),(0x1e4086bc06ee5032fb9,40,59),(0x5d6fe385facf3cd16db,40,62),(0x2f367781c2b673ecb44,41,62),(0x9843650d240276cc83e2,43,43),(0x15cfcb73aa2a51b33446,43,52),(0x3b2a85c5d9d462d23a7c,45,59),(0x1a7c4e58e98d3f4ccc2f,46,56),(0x9c895a14b20971a0e8c3,47,56),(0x2d490fd72abdb67b0358,47,62),(0x103e9ad862045d1b9803,48,52),(0xe5cc305857af9009dee0,49,57),(0x6f51e752dd1465617333,51,51),(0x465c2ece842a0d4d5d27,51,55),(0xe68328f0b31333d0b1,51,59),(0x2c242a9e31f02860acad,52,52),(0x5fb33cc425e989bbbcf8,52,55),(0x9555bd640ee4e8091706,52,59),(0x266ca66bcba06aedd764,52,60),(0x934e7e81e29c44f0004b,52,62),(0x102ff233554f53dff2c0,53,53),(0xa5cc4fb59d31f4049300,54,54),(0x21ac4bb0c547ff82baa,54,61),(0x7fc2bce0126548c40aa,56,57),(0x97500002a98709d3fe90,56,61),(0x50b821c9a75c5dec5d8d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7704

namespace W113Vega13.C00.N7705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b0f9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,88093,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,84649,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013e013b012f020608]⟩,⟨2,0x1a83a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,28652,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x1a674,0x110121001110,[.raw 2 0x35ddf57 12 0x13b01390131020608012d02]⟩,⟨2,30459,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x1aebb,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x30d19,0x120101011001,[.raw 2 0x37ddd7d 8 0x13602013e020c04]⟩,⟨2,93240,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,12209,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002013b0139013206]⟩,⟨2,24879,0x110010001112,[.raw 2 0x35f7f57 10 0x13b0139013006013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7705.length) := [(1737,0,0),(1187,0,1),(1922,0,2),(3706,0,3),(5377,0,4),(4289,0,5),(2860,0,6),(2567,0,7),(3807,0,8),(2776,0,9),(1495,0,10),(2237,0,11),(3230,0,12),(762,1,1),(897,1,2),(4909,1,3),(4406,1,4),(5138,1,5),(3561,1,6),(3648,1,7),(4110,1,8),(3289,1,9),(3604,1,10),(974,1,11),(1157,1,12),(795,2,2),(4042,2,3),(3683,2,4),(3911,2,5),(3325,2,6),(5447,2,7),(3981,2,8),(3002,2,9),(4285,2,10),(323,2,11),(1128,2,12),(572,3,3),(847,3,4),(1173,3,5),(3733,3,6),(4041,3,7),(3237,3,8),(3688,3,9),(3937,3,10),(4475,3,11),(2978,3,12),(0x1b513d,3,43),(0xc78bb,3,45),(0x2abbe,3,46),(0x71fa1,3,49),(0xd7f1a,3,51),(1507,4,4),(1722,4,5),(3773,4,6),(1942,4,7),(3071,4,8),(3050,4,9),(1976,4,10),(4834,4,11),(4751,4,12),(723,5,5),(3802,5,6),(3560,5,7),(2598,5,8),(2971,5,9),(4304,5,10),(3682,5,11),(3599,5,12),(1136,6,6),(1488,6,7),(2793,6,8),(3798,6,9),(1877,6,10),(4271,6,11),(4019,6,12),(70402,6,25),(0x16df2b,6,29),(0x1c76bf,6,49),(0xcd205,6,52),(1280,7,7),(2147,7,8),(2982,7,9),(2994,7,10),(4314,7,11),(3977,7,12),(1208,8,8),(3034,8,9),(2940,8,10),(4300,8,11),(4216,8,12),(1704,9,9),(3385,9,10),(3511,9,11),(3041,9,12),(1538,10,10),(3724,10,11),(3003,10,12),(463,11,11),(1163,11,12),(971,12,12),(0xa6dc2,12,25),(0x16f03e,12,36),(72411,12,43),(0x59cec,12,53),(91150,12,55),(0x8eb27,12,57),(0x77d36c,12,59),(0x79897,13,36),(0x3ae92,17,36),(28744,20,39),(0x1d8a0,20,48),(0x65b77,24,36),(6175,24,39),(39476,24,43),(0x46548,24,54),(2717,24,57),(2727,25,39),(0x6cb7b,25,55),(54868,29,48),(93570,29,49),(0x390ec,29,57),(5463,33,39),(0x4c241,33,49),(0x37eee,35,36),(0xcbb9b,35,52),(0xa0763,35,53),(0x10d0e9,35,56),(0x120f3b,36,45),(25423,36,51),(0xca13f,36,62),(28919,39,52),(73320,39,53),(14770,39,56),(78885,39,57),(46878,39,62),(0x64e2b,43,52),(0x322e1,43,53),(0xbe36a,43,57),(0xe59d3,45,59),(0x4afbd,46,52),(0x389ca,46,53),(0x9b423,46,56),(0x2ed0c,46,59),(0x2f3f0a,47,57),(0xcc88b,48,52),(74196,48,59),(0x7c7eb,49,55),(0x18a66,49,59),(0xabc4f,51,59),(67790,52,53),(0x8976f,52,54),(0x24d1e,52,55),(0xb0ff2,52,57),(0x3c23b,53,62),(0x1b8e1,55,62),(0x366005,57,59),(0x1544ba,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(256,![10,-4,3,21,11,-3,-40,-5,8,-26,5,2,-3]),(437,![17,4,-12,-5,-11,-40,-2,14,6,17,20,5,-7]),(402,![12,8,40,-16,-19,-1,0,-4,-23,-12,14,-1,-5]),(137,![1,0,11,40,7,-10,-21,-12,-23,16,0,16,17]),(251,![3,7,-14,-5,10,-40,17,37,-6,6,19,-7,-1]),(456,![16,33,33,-34,-30,-27,-14,-5,-11,15,-12,40,22]),(466,![40,-19,-15,-26,39,-10,8,-15,7,-10,-31,-2,23]),(1448,![9,-1,18,-8,-25,-40,0,31,-13,17,18,9,0]),(494,![5,-39,21,30,6,1,-40,8,-3,5,-20,-1,6]),(2064,![9,0,-40,26,26,-32,6,-9,8,31,-5,20,-3]),(818,![24,30,14,-34,-29,-40,37,16,-14,-5,28,10,11]),(608,![2,-23,-40,-6,16,-18,21,34,11,22,11,-29,-30]),(38,![28,15,-22,22,40,-34,-15,-17,-9,-4,4,15,9])]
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
theorem conclusion : AffineWireTree.Solves t7705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7705

namespace W113Vega13.C00.N7708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,63566,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x2f28e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,51975,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,7808,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,316,0x1001010210011,[.raw 2 0x1f77df5 19 0x1e391e341e2d01290a1a0c19550d012e020604]⟩,⟨2,25688,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x39a33,0x110201010001,[.raw 2 0x35fddfd 12 0x13a02013901380134020c08]⟩,⟨2,37961,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,47363,0x1001210101110,[.raw 2 0x1f77757 12 0x13901380134020c08013a02]⟩,⟨2,63704,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,20475,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,90360,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,18772,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020204013602]⟩,⟨2,28904,0x1001010101112,[.raw 2 0x1f77757 10 0x1390203020206013a02]⟩,⟨2,43738,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,54178,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,15942,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7708.length) := [(1922,0,0),(3253,0,1),(3828,0,2),(3319,0,3),(2840,0,4),(3289,0,5),(3515,0,6),(3357,0,7),(2894,0,8),(3087,0,9),(3640,0,10),(3484,0,11),(3850,0,12),(1257,1,1),(3285,1,2),(3381,1,3),(3181,1,4),(3690,1,5),(3476,1,6),(3524,1,7),(3513,1,8),(3644,1,9),(3513,1,10),(2893,1,11),(91229,1,12),(1656,2,2),(3375,2,3),(3106,2,4),(3058,2,5),(3356,2,6),(3466,2,7),(3511,2,8),(3109,2,9),(3789,2,10),(3291,2,11),(2986,2,12),(1704,3,3),(0x63badb,3,4),(3394,3,5),(3365,3,6),(3392,3,7),(3398,3,8),(3418,3,9),(3408,3,10),(3417,3,11),(0x1969c4,3,12),(0xcc887,3,15),(0x258e3,3,21),(65989,3,23),(18835,3,38),(19866,3,40),(0x26c50,3,50),(0xfcb26,3,59),(1876,4,4),(3603,4,5),(3205,4,6),(3375,4,7),(3606,4,8),(3793,4,9),(2988,4,10),(3294,4,11),(3512,4,12),(1310,5,5),(3397,5,6),(3710,5,7),(3780,5,8),(3754,5,9),(3234,5,10),(3444,5,11),(3359,5,12),(1836,6,6),(3535,6,7),(3138,6,8),(3525,6,9),(3329,6,10),(3233,6,11),(3636,6,12),(0x45d5d,6,29),(0x3796d,6,39),(0xb3d8d,6,47),(0xa0af4,6,55),(0x26a854,6,57),(0xc4ac3,6,58),(0x19b852,6,59),(1554,7,7),(3091,7,8),(3079,7,9),(3362,7,10),(3402,7,11),(3255,7,12),(1658,8,8),(3440,8,9),(3017,8,10),(3605,8,11),(3451,8,12),(1595,9,9),(3182,9,10),(3336,9,11),(2798,9,12),(1758,10,10),(3576,10,11),(3718,10,12),(1548,11,11),(3132,11,12),(1240,12,12),(0x6eaf1,12,25),(0x5ff7f,12,53),(0x1d063,12,56),(0x207cae,12,57),(0x9c40c,13,36),(0x3a4ff,13,55),(98950,24,25),(0x99547,24,36),(20215,24,39),(7429,24,53),(94677,24,55),(0xb4dd2,24,57),(78375,25,25),(48421,25,29),(84236,25,36),(0x1fa25,25,55),(0x3cf91,25,59),(0x1dc5f5,32,36),(0x5bf30,32,43),(52096,32,53),(35833,33,49),(0xa91f0,35,52),(0x12f8ad,35,56),(0x49d80,36,45),(0x7ba39,36,48),(51435,36,52),(68623,36,53),(7524,36,58),(0x80bfc,36,59),(20140,38,57),(0x1f272,39,52),(3420,39,53),(45251,39,56),(60528,39,59),(77417,43,43),(0x315eb,44,59),(31605,47,53),(17984,47,56),(0x8866f,47,57),(0x50e69,48,55),(0xe2b0b,48,59),(0x367ca,49,50),(50470,49,55),(0x775de,49,57),(0xa9200,49,59),(0xb77a8,52,53),(0xbe94b,52,57),(80708,53,54),(0xcd543,54,55),(0xdd5d9,54,59),(0x53fe1,55,58),(0x1dd53,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(680,![10,-40,-21,0,-7,-24,0,28,31,21,17,-29,-5]),(1668,![1,26,0,0,5,-40,-2,13,5,11,-6,17,10]),(992,![40,-2,20,0,-37,-13,9,6,-22,-23,28,2,11]),(2078,![14,18,-16,0,11,-5,8,-4,9,-20,10,-3,-40]),(229,![5,15,-15,0,-1,10,40,12,-14,14,-8,-16,9])]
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
theorem conclusion : AffineWireTree.Solves t7708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7708

namespace W113Vega13.C00.N7709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x41a218d86808c,0x110101011102,[.raw 2 0x35ddd5f 8 0x136020204013902]⟩,⟨2,0x1299ed7554ee20,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x200fe7a0fa3602,0x110101011120,[.raw 2 0x35ddd5f 8 0x134020604013902]⟩,⟨2,0xa5fa75cc05f2e,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0xa46d554fe9a12,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0x8799136be8064a,0x110201010001,[.raw 2 0x35fddfd 12 0x13a02013901380134020c08]⟩,⟨2,0x85d096006b5350,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf643ad7dfb97e,0x1001010101112,[.raw 2 0x1f77757 10 0x1390203020206013a02]⟩,⟨2,0x36340a73451d2,0x1211010000111,[.raw 2 0x1d77fd5 29 0xa390a3514341433052f052e0a2d0418061602110210100e3219013b02]⟩,⟨2,0x4fb349106a476,0x110200010011,[.raw 2 0x35ffdf5 12 0x13a01390134060138020c04]⟩,⟨2,0x707be61d9729e,0x1001210101110,[.raw 2 0x1f77757 12 0x13901380134020c08013a02]⟩,⟨2,0x154d93978712a8,0x1011010200111,[.raw 2 0x1d77fd5 30 0xa390535413405300a2e462d022a021d181620150414020e019119013b02]⟩,⟨2,0x45574df1c968a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7709.length) := [(0x20ea6301470164c,3,14),(0x28fd721476d1b64,3,22),(0x1fdd3a45e4c40ac,3,24),(0x10bce2ac7142d4c,3,32),(0x1f142ed985a51c,3,38),(0x11e69137f685112,3,45),(0x71b6e1220ef930,3,46),(0x9d88c23aa0d5b6,3,47),(0x826e462ab632d8,3,48),(0x4aefef558d3c0e8,3,52),(0x48212ec12a4f8de,3,58),(0x386b7b32b939ac0,6,12),(0x1e27dfe7d7b4778,6,36),(0x5ca247fbf8f196,6,39),(0x583872407f64e2,6,47),(0xc7972b6a87c82e,6,49),(0xb555762af39e3a,6,55),(0x31c82c99f914d48,6,57),(0xc109ba1de6b0fc,10,49),(0x27a78ce41885644,12,14),(0x1290522076b1f54,13,36),(0x14e39d9af858d8,13,49),(0xe56fb10f514800,13,55),(0x7e79efb650c546,13,56),(0xac3a227c0c04,14,39),(0xe40a9ec224ccc8,14,49),(0x4e806b7ff0ff6e,14,55),(0x6a83e1f5a35d48,22,48),(0xd12f7b7d351a8,24,24),(0xb4419f8276d9c4,24,36),(0xfcd7d45eca6a8,24,39),(0x1e2fff0e06b46c,24,49),(0x78ab30be9b7f86,24,52),(0xb969a31512d96,24,53),(0x46627e13a5ec60,24,56),(0x13ac02e2408cd04,24,57),(0x123c8f3a013b4c0,24,59),(0x37ae0b97d6848,25,48),(0x2280e4257306de,25,53),(0x1ede791ee1b11e,25,59),(0x19be83b97443c4,26,48),(0x1c28f3985a5552,26,53),(0xd099de763c24d0,26,59),(0x76cca5694ef0dc,31,58),(0x131477d00b8488,32,33),(0x1be99cf0d3cb8c0,32,36),(0x783ce760b8f7c0,32,43),(0x2ef095b1abc69a,32,53),(0xa49c54b2bfa1f6,32,55),(0x4a4c3ca6a3d2ec,32,56),(0x15fc134a982975e,32,57),(0xdf29d51d5149be,32,59),(0x2b441b3a8bd264,33,48),(0x3faf75a47d0c0e,33,59),(0x9a1095f478813a,35,48),(0x1813f81e78f8a92,36,52),(0x2cfe47d8b5c9ad,39,52),(0x3c734e3b1c6b3,39,58),(0x169d90c0a4dd38e,45,53),(0x1905307994a5d0,45,59),(0x1abb0ca3dad259,49,58),(0xc25b213f5bc605,52,52),(0x15cd773ec68c7f3,52,53),(0x6549db28a20672,52,56),(0x1ab2c47da5e3891,52,57),(0xaf7f39b35a9d82,52,59),(0xd16f36e4991a72,53,54),(0xd62b69a6090afd,54,54),(0x5a2a3a2807c94d,54,58),(0x831ae937586736,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x38a3a0028a6d70,![2,4,-4,0,3,-3,1,1,-2,1,-2,1,1]),(0x3db605b90ea4e0,![1,1,-4,0,4,-1,-2,2,-1,2,-4,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t7709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7709

namespace W113Vega13.C00.N7712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,44310,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,98309,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,58002,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x24f78,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,17769,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,81743,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0x1cbf2,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,48390,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404012c02]⟩,⟨2,23234,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,51224,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x19ce3,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x1be4a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,34189,0x1201001011011,[.raw 2 0x1f7dd75 17 0x13b0201380231012f012e012d0223020d]⟩,⟨2,33524,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,20195,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7712.length) := [(16996,0,0),(33898,0,1),(33865,0,2),(33809,0,3),(34009,0,4),(33576,0,5),(33640,0,6),(34212,0,7),(34309,0,8),(33996,0,9),(33913,0,10),(34051,0,11),(33940,0,12),(17876,1,1),(34531,1,2),(33001,1,3),(32753,1,4),(32732,1,5),(34758,1,6),(34576,1,7),(33941,1,8),(34194,1,9),(34113,1,10),(34485,1,11),(33658,1,12),(16946,2,2),(33710,2,3),(33772,2,4),(33131,2,5),(33989,2,6),(34351,2,7),(34146,2,8),(34327,2,9),(33958,2,10),(34240,2,11),(33819,2,12),(17412,3,3),(34530,3,4),(34797,3,5),(33533,3,6),(33465,3,7),(33452,3,8),(34265,3,9),(33852,3,10),(33748,3,11),(34363,3,12),(0x91259,3,46),(0x9629e,3,47),(0x10a53d,3,51),(17327,4,4),(34975,4,5),(33449,4,6),(33573,4,7),(33874,4,8),(33635,4,9),(33860,4,10),(33448,4,11),(34307,4,12),(17716,5,5),(34234,5,6),(33766,5,7),(33955,5,8),(33822,5,9),(33869,5,10),(32957,5,11),(34192,5,12),(17610,6,6),(34376,6,7),(34021,6,8),(33718,6,9),(34127,6,10),(33517,6,11),(33692,6,12),(13286,6,24),(0x1631c0,6,29),(0x1b95f3,6,46),(0x4dd92,6,47),(0xf37c5,6,50),(16944,7,7),(33843,7,8),(33618,7,9),(34027,7,10),(34051,7,11),(33694,7,12),(17178,8,8),(33143,8,9),(34082,8,10),(33926,8,11),(33473,8,12),(17275,9,9),(33875,9,10),(34409,9,11),(34274,9,12),(17004,10,10),(33998,10,11),(33781,10,12),(0xbde8e,10,36),(0x94d6a,10,58),(17357,11,11),(33951,11,12),(17320,12,12),(34941,12,58),(49237,14,58),(8244,21,39),(4484,22,39),(85760,22,48),(0x2524e,22,49),(11657,24,39),(0x91949,24,57),(62559,24,59),(0x199ac,25,36),(49743,25,55),(0x1880c,29,36),(1083,29,39),(0x4c869,29,54),(29772,29,59),(0x186000,32,36),(0x45029,32,46),(3048,32,56),(0x21432,33,36),(11473,33,39),(1394,33,48),(0xbec70,35,53),(0x57f77,35,55),(0xbf81b,35,58),(0x9af57,36,47),(0xab8ec,36,50),(0xecb5a,36,52),(0x5158f,36,54),(0x3ab8bc,36,60),(22011,38,56),(34385,39,52),(2818,39,56),(0xe10d9,45,54),(12942,46,48),(0x126855,46,52),(0x9693e,46,53),(0x475ba,46,56),(0x4f5c8,46,58),(0x48501,46,60),(0x75d75,47,53),(0x27ae7,47,56),(0x1a38a0,47,58),(0xa1359,47,59),(0x2a201,48,53),(0x13dd07,49,54),(79832,49,56),(93300,51,56),(19144,51,58),(0x27ea3,52,53),(0x5066f,52,57),(0xe9298,52,58),(0x9665a,52,59),(0xf2f81,53,54),(0x793fe,53,57),(0x12a709,54,54),(0x2fe86,54,55),(0xc1a16,55,60),(49237,57,60),(0xefd9c,58,60),(0x11e991,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d56c,![3,-2,0,2,-3,-1,0,3,-1,-1,4,-1,1]),(517,![27,3,40,-7,-17,24,0,-38,-31,-32,4,8,-2]),(3576,![4,40,15,-26,-28,-35,12,14,4,3,3,16,-11]),(127,![7,-7,7,14,1,-26,-40,-12,-16,27,-5,30,16]),(1224,![7,6,-3,-15,11,-6,3,3,1,-13,-5,-4,40]),(402,![25,-22,-5,-21,17,-20,-31,-4,40,-37,2,8,-26])]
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
theorem conclusion : AffineWireTree.Solves t7712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7712

namespace W113Vega13.C00.N7713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x267b4c76c7406b0,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,0x2e1bd498cd2d274,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x6de9fee75d9e48,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x11be3963daaa511c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa973cbe951bb8cc,0x110101001112,[.raw 2 0x35ddf57 23 0xf3c053a05380535052e06210216020e14031913012d02]⟩,⟨2,0xc52a77a076f5810,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x150930dd0d7d954,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0x578594ff54a6980,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x5ce6426221225fc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x5426b306611ce90,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x28610e465bb1efc,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1afda21d7ad1298,0x1201001011011,[.raw 2 0x1f7dd75 17 0x13b0201380231012f012e012d0223020d]⟩,⟨2,0x1663639ff7b7df8,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7713.length) := [(0x29a466814869b010,3,22),(0x40abfaec6ff2beec,3,47),(0x3b85cd1c120fca14,3,48),(0x794864778e7469a0,6,29),(0x37b60fb260813fc,6,39),(0x16b763cc74623a0,13,24),(0xa5328338b3ba3b4,13,54),(0x338688763b784e4,13,55),(0x119a59bd67086540,13,59),(0x1bacb0c47b272d70,13,60),(0x5a28bf2ba1bbe18,14,14),(0x2f3746b7694d508,14,31),(0x141bc3eedec8e04,14,39),(0x7f0e76e7ea18908,14,47),(0xd8eef6402bc59e8,14,49),(0x1828b19a7efbb48,14,53),(0x8e7439444e8f0c4,14,54),(0xf4883cf52faabd4,14,58),(0x104fece4c78897f0,14,60),(0x2aa744b3c7eeac,15,54),(0x2320b32b25da290,16,24),(0x242dc9bf1010fc8,16,52),(0x77bb6177cff4c,19,59),(0x15e71d2708b02518,21,60),(0xfc12ba1ea65af8,22,38),(0x2c4c1b7b505f12c,22,47),(0x102aed8bb5b33184,22,48),(0x136692fb8371ee78,22,58),(0x27289c7258cd10,24,38),(0x3a4c9febc1fbe24,24,39),(0x68298a5320ed78,24,40),(0x163c1f1e346621a0,24,47),(0x3d1101b6841ac2c,24,48),(0xff4adacc56a9644,24,51),(0xcb1038945c90538,24,59),(0x5ffcba3f27d44e0,25,25),(0x273e5d62f9876f8,25,29),(0xb1c9c196ef759b8,25,32),(0x36a2700cd365760,25,45),(0x648ab5f68fc5140,25,59),(0x695656725aebd24,26,47),(0x41515a5f18d7d70,29,59),(0xa8b2aee688d07b8,31,54),(0x218404278cc45ce0,32,36),(0x28cf7a15c9dad10c,32,43),(0x1884386f14e4ac48,32,46),(0xe18c4c28ee71738,32,50),(0x7c2365b4e827dd8,32,56),(0x11bbcaf5402f1ef8,32,57),(0x19dcea922880bba0,32,58),(0x1ddf27ad28220980,32,60),(0x215c47f3e36a8334,33,46),(0x4277900889be5c4,33,47),(0xa9fb5e9036bf688,33,53),(0x18589cd1a173f854,33,54),(0x210294b09d06b1d8,33,60),(0x4f6427d3bc84696,38,54),(0x2bcc3154121c937,39,52),(0x3784f0e5f10b07a,43,59),(0x248d323bedfbc0a4,45,45),(0x31e0a2f5c7ad9568,45,59),(0x158005a33b25cc49,46,52),(0xbf625596ef15f10,47,54),(0x16a0643dfe8a03c,48,48),(0x6ebe44b448edaee,48,53),(0x6c6d7d771d9ad08,48,58),(0x683f7af08c2d85d,51,52),(0xd95a7d184243c59,52,55),(0x16e9d72080e8464e,52,57),(0x5f6a05367a5f9126,52,58),(0x20272320a4f2ff29,52,59),(0xba8a1824e72445f,52,60),(0x1ad33f7fe2c9a100,53,58),(0x11209a6a20709486,53,59),(0xc744179160cf21e,54,54),(0x964b4fd1170905a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7713

namespace W113Vega13.C00.N7716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb2a17d0c11eb9974523aa4e,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0xf9a6d572625c9236874928,0x110121001110,[.raw 2 0x35ddf57 12 0x13a01360131020608012d02]⟩,⟨2,0x1d93ba44badb9de2dccf1bda,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c012d012c06]⟩,⟨2,0x949e75a07597446989b6ac,0x10210101100,[.raw 2 0x3df775f 33 0x13b013a0136060f3c19390f370a350a340531052f061d061902180411020d2319]⟩,⟨2,0x542f4050d82cb2e2e78386,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x44bc213edd394597d4fe834,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013a01360131020608]⟩,⟨2,0x4cd7fbe98d9bd9fcc2102bc,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020f3c053a14390538052e0a2304210820041e041d1e15]⟩,⟨2,0x7581e0b92ca3f6be489d0d0,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x1b911820e455fac3f899a76,0x110121010001,[.raw 2 0x35dddfd 12 0x1360131012d020608013a02]⟩,⟨2,0x6048d95a75f662e554bcea4,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0x544e4a3d53ef466be1de8e,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c012d012c06012b02]⟩,⟨2,0x214e6d430a26b292ad2da30,0x1101201010011,[.raw 2 0x177ddf5 33 0xf3c19390f370a350a340531052f061d061902180411020d2319013b013a013606]⟩,⟨2,0x6d08b9867e33328baf557d8,0x2001010101110,[.raw 2 0x3f77757 6 0x13a02012f02]⟩,⟨2,0x1ede092ac04ed986ec09592,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020204013602]⟩,⟨2,0x43bbcaa70bbc17e5e9d28be,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0xf35d593f7a43896aa385fe,0x1001210100110,[.raw 2 0x1f777d7 41 0x3f43c06873b08fe3a058a397d3803903502f731042a012702b61d641902ac180196130cf21b013602]⟩,⟨2,0x373fc629c4c31863543fa5c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x139020a04012b020604]⟩,⟨2,0x3e1221be3b0db0d2cb8ba98,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x5142f3978f85a09add05cc4,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13d02012b02]⟩,⟨2,0x9889930f3568ad4ff349fae,0x110010000112,[.raw 2 0x35f7fd7 10 0x13002013a0136013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7716.length) := [(0x25cec8a2e879e6cce79058,13,29),(0x31fb88af7e45038a10d8f56,13,53),(0x1cee1ecec7bac86b0b301362,13,55),(0x40501aa58e32e45345e900,14,47),(0x3313f98989138130ea38542,14,53),(0x1379e4084e533a869aae7f9c,14,57),(0x1dd62636486c34018445b262,14,60),(0xa824fb8a32ed04e40c252e8,16,24),(0x16906f6944d94ce01a104692,16,52),(0x24142ee7cd2319ae93ac5ae,16,53),(0xde5bf6109fcf4d55295150,16,58),(0x677980d3d197935fda46458,17,60),(0x149930c84e39db380522366,19,58),(0x1cc72daaf8bf5a492bee7c6,20,55),(0xab94f01c48ad7f3d44b894,20,58),(0xd872b9ef6bd5ebb425a6b84,22,48),(0x3e953d2a08f7560b8a9596c,22,53),(0x16aacb3879adfc671bd9b6f4,22,54),(0x22eb3bfefc1ec9df6b58eabc,24,35),(0xbfacc66d4849c070b4ab8,24,39),(0x2ac493d2e048530a9872ab6,24,40),(0x127c28bd98ca62437665ad8,24,46),(0x168ee0d421553cfed47da6fa,24,57),(0x1de5b5eb4449104382d68,24,58),(0x124654a20f6ec370f898a68,25,25),(0x15176173f79da103ead84ee4,25,29),(0x35fd2a40ab5b3c7fdd50b48,25,32),(0xa2086b3656f344c4b2a8b4,25,38),(0x30d3f322a10185172899cc4,25,47),(0x1db2552fcd1870e6e878632c,25,50),(0xc620a1f09a990a45bc6a2c0,26,57),(0x3894eca71a1b755d09e2d3e,26,58),(0x15ef85f68d3ba317a33ae0f0,26,60),(0x6e93c5472c72422fcc94ca,29,39),(0x74c2e1fa258514ae5aa3c06,29,49),(0x1b34ad9c15f91677721f81ac,29,55),(0x2266de08c8e3e4cdb5c2c44e,29,60),(0xd985d1afe84bad28de51d46,31,47),(0x4c1ce9e5caa3c024080c92,31,52),(0x1b74f9419bb2a7642ddbf798,31,61),(0xbc821cb3176acb4d20945c4,32,32),(0x151b01b9fb866d1fc924a9a,32,39),(0x913dbb7cc09dbe1a16d634,32,43),(0x2c221a22a8f0ab14a92e10fc,32,59),(0x18fc0eb1d852663f2111d1d8,33,47),(0x4de41490c718c1df4312b56,33,51),(0xd520e9eeb20e659065fa5ba,33,54),(0x6065adc58208d6f5a07d466,33,60),(0x227ec41978625efa57a032,38,50),(0x536dfc5080511a8714c4acd,38,55),(0x90e0de115a5d68bb1c4b024,38,57),(0xfd57735119017ec52c9250,38,59),(0x5caa658eaac7c5b3c5fc272,38,60),(0x5513b333402223e22cc88eb,39,52),(0x287c4623f368fed9db1d73a,39,59),(0x3264c28679eaf2e47a5bba3,39,61),(0x7cc187a6bdffaf98b65dce,40,53),(0x7010259e9a1bbea0c445029,40,54),(0xdbd2422ed0a6f77642c651,42,60),(0x4ce6cab6829bc69efbb6c2e3,43,43),(0xa3cffae871e9562a02d5d38,43,46),(0x78f600fba1bd731051428c,43,52),(0x772e3be5e11c609e0f7bba6,47,53),(0xec8cbcf342ac1d0fa190db2,48,48),(0xbd0813706f1c0627558c2ab,49,55),(0x401aa4f259dd3f4bbbd753fb,49,61),(0x4e76dfd292bc1ca810d7cbc,51,55),(0x401ad325d44a2325e636c1c5,51,61),(0x9c7d29f88029bf493213f3f,52,55),(0x13768734989ed00425606668,55,59),(0x1cdd3f2f86fbba864c1617b9,56,59),(0x7b092f7d338a99af67a9e35,57,61)]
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
theorem conclusion : AffineWireTree.Solves t7716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7716

namespace W113Vega13.C00.N7717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa8b9dd29edeb54,0x110100211100,[.raw 2 0x35dfd5f 21 0x5340a2e052d0420021d021a020f140f0139020604]⟩,⟨2,0x1aa1e17b0b9ef64,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020139020204]⟩,⟨2,0x68756afeea654e4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c012d012c06]⟩,⟨2,0xd2e843089ad8e6,0x1001210101100,[.raw 2 0x1f7775f 37 0x13c013b013a0137012d0a143d193c143b05391436053414300f2f0a21121d141902105019]⟩,⟨2,0x8cb9c3a12d1d30,0x110101010021,[.raw 2 0x35dddfd 29 0x143d193c143b05391436053414300f2f0a21121d141902105019013a02]⟩,⟨2,0x294cee861f8886,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x2766e2e077fb45c,0x110201010011,[.raw 2 0x35fddf5 37 0x143d193c143b05391436053414300f2f0a21121d141902105019013c013b013a0137012d0a]⟩,⟨2,0x159376a33f4f1d8,0x110100021110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩,⟨2,0x76a05c1c9329e,0x10120101100,[.raw 2 0x3ddf75f 27 0x13b013a0136060a3d0f3a0a370a350531021f0619020e0a0d1e13]⟩,⟨2,0x16a11d108d15aa,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020204013602]⟩,⟨2,0x15ceeab1cdf09f4,0x1001210100110,[.raw 2 0x1f777d7 41 0x3f43c06873b08fe3a058a397d3803903502f731042a012702b61d641902ac180196130cf21b013602]⟩,⟨2,0xeaca6409bc8936,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053d0a3c053b19390538012714230c210820021d2315]⟩,⟨2,0xe969a706204c98,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013a01360131020608]⟩,⟨2,0x22a7a12fc7fe12,0x1101021010011,[.raw 2 0x177ddf5 27 0xa3d0f3a0a370a350531021f0619020e0a0d1e13013b013a013606]⟩,⟨2,0xaa4b486ba1a774,0x1211010000111,[.raw 2 0x1d77fd5 31 0xf390a3514341433052f052e052d041806160211020f100e3219013d020604]⟩,⟨2,0x9fbe560e10d204,0x1011010200111,[.raw 2 0x1d77fd5 32 0x53b0f3905355f340a2e5f2d032a021d24162a150214040e01c819013d020604]⟩,⟨2,0x1cbefc40a2da742,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7717.length) := [(0x460474b6a817430,3,47),(0x9fc191cea2e394,6,29),(0x60dddd5b788daa,6,42),(0x15d5dde128ed030,13,48),(0x24fd22f37c83090,13,51),(0xa2b2247960059a8,13,55),(0x1f7c85fdf6b9d32,13,57),(0x21bdfa3b114edd8,13,58),(0x3b89d8464077ece,13,60),(0x12d208f34b51c14,14,24),(0x3443f9ec0a5da38,14,31),(0x229264625a653c,14,40),(0x12b84f915bc43a4,14,47),(0xaa6b7cb46e6648,14,48),(0x37c92af97b66f26,14,49),(0x2fc39bb0231b1e,14,53),(0x213ffd4cadf9c24,14,57),(0xd38c4aec639e91c,14,60),(0x1318e0be18cd086,14,61),(0x135d77654e105f4,15,58),(0x2a632442b404eea,21,56),(0x3c82b94aedd2608,21,58),(0x3897e3f8a5728ce,21,59),(0x2a632442b404eea,21,60),(0x2a632442b404eea,22,48),(0x354888a9e4de014,22,54),(0x19a1a7556c2931e,22,58),(0x427f94aae4e7a0,22,59),(0x12c8f928fa94cd8,24,31),(0xc285d0df711156,24,39),(0xa588d4c6e69e00,24,40),(0x5eaee84e99eb72,24,46),(0x9471e1432aad66,24,48),(0x2e228acebf87f00,24,53),(0x1c3e1a0d2941f32,24,57),(0x2ef8da4365fbd74,24,60),(0xaf6aaadca35ecf0,24,61),(0x1bfda9eb63faf64,25,25),(0x4904d8bd65c1fd6,25,53),(0x1fd12479689d570,25,55),(0x3ba337f2139ecc0,25,61),(0xb5a6665df91198,26,35),(0x45f904a43e331f0,26,45),(0x1fdd9e744368d6e,26,53),(0x3f5e497212c9430,26,58),(0x140c8edd0645604,29,52),(0x32a9a42cbc82df2,31,52),(0x4ea70afd4340d8a,32,46),(0x97fd3849ee24e4,32,50),(0x3f0dd310b625120,32,53),(0x410662733f33b56,32,56),(0x14f99da1fdc11f6,32,57),(0x3f07875a55f34e4,32,58),(0x41bd607f4401266,32,59),(0x5f13f474ae926aa,32,60),(0xfa87cb70eb81416,32,61),(0x9f8e44a2f339004,33,54),(0x29293ce8ab1511c,33,59),(0x7125776c0a7a114,33,60),(0xaf49ceab04f4886,33,61),(0x271191bc98d0d8,38,58),(0x4cafe7f311e536,39,52),(0xc2d83b51aa3bc4,40,54),(0x26d5ed1a56814d4,45,48),(0xa7b24713e4c80f7,45,53),(0x1af8363793ecae,47,58),(0x237736ce0b10bd87,52,57),(0xa7b87e5bb80dc71,52,60),(0x561c72aa34415e1,54,59)]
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
theorem conclusion : AffineWireTree.Solves t7717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7717

namespace W113Vega13.C00.N7720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf420e0fd82654616,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x936b804c043237da,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d3a465e6813e42c,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0xba37f30d4f0c3da8,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x5dc4b4da6b5a2ae,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0xe416cc8521ff185c,0x110101011002,[.raw 2 0x35ddd7f 31 0x136020f3c0a3b373a2d3928350a300f2e0221081d021b061a02160a155a1b]⟩,⟨2,0x1f7276a3014a24f8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e013c013a022408012c02]⟩,⟨2,0x288eddcdd0bd40f8,0x10210100100,[.raw 2 0x3df77df 10 0x13b020137020c020106]⟩,⟨2,0x21a4f0cc56f4a810,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13b0201370223020c020108]⟩,⟨2,0x16b9dd9dc5b02d296,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x3b1bd0f3da44fef6,0x1001010201110,[.raw 2 0x1f77f57 29 0x13a022d3d053c053b0f3605300a2f142e022a1620021d1c1902134b19]⟩,⟨2,0xd7cee6cafa490070,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x2b36135f8e35b46a,0x110101210001,[.raw 2 0x35dddfd 29 0x2d3d053c053b0f3605300a2f142e022a1620021d1c1902134b19013a02]⟩,⟨2,0xe24c37673420ba04,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x25682c835ad6cf2c,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0x360e04a2997a26ec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x73f2106db700aa44,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7720.length) := [(0x1f0d6be5596884d5c,13,55),(0xb531b242db2a9090,14,31),(0x3846485f1cd5a6028,14,36),(0x12006927bcaa52e7c,14,48),(0x271df1e1f6cc4456c,14,57),(0x5837e7e4d62020852,16,58),(0x2aaff59f7e3a892ec,16,62),(0x128c309efbc10b984,19,62),(0xb753bbc1f8ca6fc6,20,58),(0x320189c9d855e2f4,21,59),(0x7976135e82951170,22,48),(0x71386333813ec3be,22,58),(0xa96138b47b70ad50,23,54),(0xa087a88a9d114ac4,23,59),(0x33fed16eb0545ccc,23,62),(0x1730c173512cb6c60,24,25),(0x93319b56a9282250,24,35),(0x28555667c4e4b9804,24,54),(0x57683ca15ab866854,24,57),(0x241cab0fffedb2280,24,61),(0x9cd492ce2de3cd90,25,25),(0xff810dc87e4e2050,25,29),(0xc383e14c70e83628,25,50),(0xba51900520075e9c,25,60),(0x1e3290ef5f35c9080,26,61),(0x5eb44d00e9ef810a,29,39),(0x1c8472f6500465618,29,49),(0x35cd9f2b93e91f18,30,55),(0x4b64362d6be88a7c,31,53),(0x1f97d7f00fda46d98,31,59),(0x1234d519de088fa7c,31,61),(0x78fb01d328a285c50,32,36),(0x6241c84fd3bad8c8,32,43),(0x20eb9e5ed38020488,32,46),(0x14b7c31b9383e3b04,32,50),(0x826bd94e58c483a8,32,53),(0x14bacb6a28c18edc,32,55),(0x9788e462d4568ab0,32,57),(0x774af8be1ac98194,32,59),(0x210af820265b14aa,33,39),(0xb78dec6a249994c0,33,47),(0x80cab9139177b77c,33,48),(0x972645f00ad4dc78,33,49),(0x2240aa0de993bf0e4,33,53),(0xf3145f3bcbdf2ed8,33,61),(0xb2f291de9a959eec,38,58),(0x1ad8885e883e07e,38,61),(0x4907139b988dabd9,39,53),(0x33d85c07f1ec6829,39,55),(0x344c2d98e09b229a,39,56),(0x5205559f8d5d1554,39,58),(0x1ece85d723abefae,39,59),(0x60ad90927b3148ac,39,60),(0x49e40d0bf3e3e158,39,62),(0x92bf3108a8a59d2c,40,54),(0x6f7f23f2da71fe6e,40,59),(0x131639ac9e342ea0,40,61),(0x64253a6698ee9be0,40,62),(0x1896b92c0fa1490f,41,58),(0xc03cd65d35d0b5a,41,62),(0x351965f20e588df8,42,58),(0x26ebbd061aab14f0,42,62),(0x4fabb7be1ae62c642,43,43),(0x339bc5e6e41f0df0,43,46),(0x33e15b052a6387ac0,43,55),(0xc2e1aeab62c42fdc,46,53),(0x158c15d398dfe7d44,46,59),(0x6dce10dba2a022db,47,62),(0xb7dd7a6ff9162e38,48,53),(0x197351eed8ae27fc,53,62),(0x9cbc765856bdbde2,54,60),(0x55c7c1be49c48635c,55,61),(0x3ebac58c776082fa,56,59),(0x3e830d2f6f3defd8a,57,60),(0x206741b73a9993f18,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7720

namespace W113Vega13.C00.N7721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9f3f0fc82efec7c4,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x18a2485f4b5aca5fc,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,0x29b29b635bcb47aa0,0x110100021110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩,⟨2,0x89f6fc54a1d7b5f4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e9b417ba059228,0x110101011002,[.raw 2 0x35ddd7f 25 0x136020a3e053a0a390a350534052e021a02180415020e1915]⟩,⟨2,0x3af937af817c65d28,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x8c02d2c3f9c9d928,0x110101010021,[.raw 2 0x35dddfd 12 0x13e0134012f020608013a02]⟩,⟨2,0x7ce7acde877e3af0,0x110101210001,[.raw 2 0x35dddfd 17 0x53e193d052f012a0c200a191e0d013a02]⟩,⟨2,0x19c1dcff9ee9a03fc,0x1001010101120,[.raw 2 0x1f7775f 12 0x13a02013e0134012f020608]⟩,⟨2,0x29bfe065cd0fde744,0x1001010100112,[.raw 2 0x1f777d7 25 0xa3e053a0a390a350534052e021a02180415020e1915013602]⟩,⟨2,0x57bacfa6f982bae4,0x1001210101100,[.raw 2 0x1f7775f 18 0x13b013a0137020c08013e0134012f020608]⟩,⟨2,0xfd8b8d0f007b934c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xc02ba087ad9ab030,0x1001011120001,[.raw 2 0x1f757fd 8 0x12d020604013402]⟩,⟨2,0x8add546a49ea5c18,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x19a74881c525510de,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0x19983b29be7ff5b06,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7721.length) := [(0xbef1c9cb414c3f10,2,39),(0x5823842aef87ba6c,3,60),(0xa616f93df07f9534,6,38),(0x1a084842830340ab0,6,39),(0x9950bc2fb937c592,6,40),(0xacc37fb968a894d0,6,41),(0x1a0683617df4c9795e,6,50),(0x6cf73aa234ec3048c,12,60),(0x90f25ed953661e120,13,55),(0x225ed5be5c2a1af6e4,14,36),(0x438f1c4e139888c4,14,39),(0x8b5a37d7ab73b39d4,14,58),(0xc2fd2a43df60314c,14,59),(0x1a1755314088714dc,14,62),(0xaabb4116214313c46,15,61),(0x4ad9009e69411bd88,21,36),(0x8fe8a688293b9548c,21,49),(0x24b960afc6c66ea48,21,58),(0x5b7d551ee2d18de4,21,62),(0xcd1135a6227a65c,22,48),(0x9b3cbd6ecec80820,22,59),(0x51d96aaffe438220,24,25),(0x214e8563d7d12cfe0,24,35),(0x1efd1db15f07afa3c4,24,36),(0x12f71bfff5f848228,24,39),(0xfc7a188f3dc13214,24,43),(0x1e2cd5879e3fe08dc,24,53),(0x54da375e175107102,24,54),(0x295d9402cb8a62ced8,24,57),(0xc04220b525122f4d0,24,61),(0x21906e51a60230990,25,25),(0x922dc21aee7528fb8,25,53),(0xac3cb2b8f3f32e0f4,25,54),(0xdbc9904dcc5edd17c,25,61),(0x10186792e9048d2100,26,58),(0x61fd14b01bcae3954,26,61),(0xe335fa9e891075fac,32,36),(0xb8393d2cac9ba72bc,32,53),(0x1053a211552f13862,32,54),(0x4d1ba75ea5043ea7c,32,55),(0x107f72587fa4ef1c5c,32,56),(0x662cb7d188d093f88,32,57),(0x24c596d756c0cb2504,32,58),(0x1d355cdf58f519cd46,32,61),(0x12d6e5eff9930ebe0,33,36),(0x42a265a85026c230,33,39),(0x3af8066b389841ea4,33,47),(0x5326cc9faa0cd3f80,33,49),(0x1060f7c33573e6185e,33,61),(0x21087fb01ddcfc1f54,35,59),(0x13b65033290b80a422,36,52),(0x9f613eed8c61eec30,36,60),(0xb3d8536a60242822,38,53),(0x4ab9dcb4e3fa72e6,38,58),(0x28051c661176f4344,39,52),(0x2a25d74b91d99a172,43,53),(0x305144b16bb67cc74,43,61),(0x26f5025ec5fb99e150,45,58),(0x3d07cd90bc7d08214,47,48),(0x764240b103acc00cb,47,54),(0x1daf4329fe8f3d096,50,54),(0x5705537eed5d4a352,52,53),(0x1376fab853442b35c,52,55),(0x131ff02861dbf67b28,52,57),(0xa102e426134629024,53,55),(0x36dbacdbddf626d26,53,60),(0x5b2ee9e84db280f14,54,59),(0xb3abb60c1cfa18428,55,60),(0x834213144ebf4ee8,58,60),(0x1d41d895cc91e90f9,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x469a310a66e0eb1c8,![1,3,4,0,-1,0,0,-3,-1,-3,-1,2,0]),(0x2e10a59935bcd85f8,![3,-3,2,0,-4,2,0,-1,0,-1,1,-1,0]),(0xe9a0fc1e695b7c528,![3,1,-1,0,-2,-4,0,2,-1,2,1,1,2])]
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
theorem conclusion : AffineWireTree.Solves t7721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7721

namespace W113Vega13.C00.N7723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7703497761bf0a1c26e,0x110101021110,[.raw 2 0x35ddf57 10 0x13d0136013406012d02]⟩,⟨2,0x1f5b15310e4e4ad3e2a2,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013d01390136020a08]⟩,⟨2,0x30fc13772d2b03053276,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15a546b44a5fccadf0ae,0x10210101100,[.raw 2 0x3df775f 16 0x13b020304013d013901370134012f0a]⟩,⟨2,0x126aaa0a10f99e051e46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7d5a738cf40c39a45e4,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x1ecba03c1546da1516a8,0x110101011002,[.raw 2 0x35ddd7f 31 0x136020f3c0a3b373a2d3928350a300f2e0221081d021b061a02160a155a1b]⟩,⟨2,0x6d1dc8332c16bc65786,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e013c013a022408012c02]⟩,⟨2,0x68d0e22b6ac89ce3ae8,0x1101001211011,[.raw 2 0x177dd75 12 0x1370223020c020108013b02]⟩,⟨2,0x28900dcbc771449b81e8,0x110121001110,[.raw 2 0x35ddf57 12 0x13d01360131020308012d02]⟩,⟨2,0x4ab573bd0b1be797d08c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x65f37a99ae0e098156,0x1001020111001,[.raw 2 0x1f7f57d 12 0x12d020304013d0136013106]⟩,⟨2,0x19c9f132581287293e88,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013d0136013406]⟩,⟨2,0xe87658369b9f5ecbb38,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013d0136012e020108]⟩,⟨2,0x14d83b0f7ef70722cc74,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013a02]⟩,⟨2,0x9666f03cf04b9f1529c,0x110121000110,[.raw 2 0x35ddfd7 12 0x13d0136013106012d020304]⟩,⟨2,0x29f7cabb745df776574,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13d01390136020a08012b02]⟩,⟨2,0x6a110d5cbe49701f568,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x6ca7970911af82496ec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xff778cbdda9ab8de8ac,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7723.length) := [(0x1fba4f69d878a214f016,3,40),(0x79666ce43cc1af7d7e02,13,55),(0x5bbdbce3419e794d6e0,14,31),(0x6e8820b411e57b531d60,14,36),(0x34c6e433ae536a40fe,14,47),(0x24a350ff70bd0c1460f2,14,48),(0xcf8ec65d765a1aa2da6,14,54),(0x677fe88bbb43bf9a1ab8,14,57),(0xa76e8ff8862f144cb8f6,15,58),(0xbdb19d6605d1c4d1ede,16,55),(0x319e438543d9b89922e4,16,58),(0x9f9da188b2503866acfe,16,62),(0x168c0c50ba2b481c5002,17,43),(0x10050be60991bf8f0686,18,55),(0x6c10b1df5d3c0d0be2d0,20,58),(0x3094741967350adc0052,22,48),(0x782893de9856b854992,22,51),(0xa7d094d522936fb493a,22,54),(0x1075dc65a5eb592081c0,24,25),(0x79fd919697ede8ce4240,24,54),(0xc32b49a999596a04a648,24,57),(0x331f167cfc230a8d58d8,24,58),(0x2447bc0b827dbb6483b8,25,29),(0x42f4bed55637593786b2,25,50),(0xf4cf16524eb16be5b72,29,39),(0x4fff5d17356ae6d1da68,29,49),(0x1773bd05388291197208,29,53),(0x6d7364b3f2daf25034c6,31,48),(0xa5bfd0088be642bac96,31,51),(0xf4f024963998eb6334a,31,59),(0x1bd03300fba4bb253192,31,62),(0x1188fa742a2e3ef1c71a0,32,36),(0x55829ce76b209a3f0fc0,32,43),(0x6e3e6b92deb5b0738da,32,55),(0x5ab2f9ad1228e64ffd0,33,39),(0x8ef0031e56bf2c2d8196,33,47),(0x13d4f8337bd577c394c,33,49),(0x5032a9f12ae95e1d3496,33,53),(0xb9004c24ddfa81cde2c,35,46),(0x3cf9040a6246de5336aa,35,50),(0x89c53d0929b68ffd35f4,36,60),(0x61f26301be37712e0ce,38,54),(0x901a6bc09c0883302ce,39,53),(0xd82cc855168845a8bb8,39,55),(0xb960c589271442a4940,39,58),(0xe857d9c23e161a61b23,39,59),(0x1ec5dd88f39c44d9b10,39,60),(0x1513b424181e27269f4a,39,61),(0x5867d8a91154e7c476,39,62),(0x12d0269ecf1286c737e9,40,54),(0x14f1b9e4d25a84395bdf,40,59),(0x116a51ec3d3e4dc462f4,40,62),(0x1c172371e62f829ac22,41,62),(0x8e914759d850fab2193,42,62),(0xd347ea2fb1a42141b165,43,43),(0x31009a91890f65f7fb29,43,55),(0x419e8f1217d56239bb58,46,46),(0x9c4d453351797e3c18eb,46,53),(0x369d5d01f1661ac56102,46,55),(0x292518206cd1ebdec9ba,46,56),(0x8cc447e0c77536ed31fd,46,58),(0x4585b2f9d910b754056f,47,62),(0xe8153b63b9b98c1bf160,51,58),(0x7d456fc73847c8bf3cf8,52,55),(0x1aa90c8450acc02c54e,53,53),(0x147e46c756246bb68b46f,54,55),(0x16568bb663b5212a0f547,54,59),(0x5fef579a6b76440998d8,56,59),(0x235f5bba6637e66e6054b,57,60),(0x1991a1a8cfd822ac2e3da,57,62),(0x94417de72811e4d61b37,59,59),(0x1596e110f18a1a059153,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7723

namespace W113Vega13.C00.N7726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,94110,0x110101021110,[.raw 2 0x35ddf57 10 0x13d0136013406012d02]⟩,⟨2,32303,0x10210101100,[.raw 2 0x3df775f 16 0x13b020304013d013901370134012f0a]⟩,⟨2,68238,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a012f012c06]⟩,⟨2,0x1fb2f,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a012f012b06012c02]⟩,⟨2,42940,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013d01390136020a08]⟩,⟨2,39395,0x100101211100,[.raw 2 0x37ddd5f 12 0x13d0136012b060139020a04]⟩,⟨2,26056,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013d0136013406]⟩,⟨2,0x18b2d,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,1545,0x110101010021,[.raw 2 0x35dddfd 14 0x13e013d01360134012f0a013a02]⟩,⟨2,75580,0x1000120111100,[.raw 2 0x1fdf55f 8 0x140022404012c02]⟩,⟨2,79847,0x1001010100112,[.raw 2 0x1f777d7 27 0x53e053b0a3a0a390a35052b021d021a02160215020e1917013602]⟩,⟨2,0x1f892,0x1001010101120,[.raw 2 0x1f7775f 14 0x13a02013e013d01360134012f0a]⟩,⟨2,29991,0x1101001211011,[.raw 2 0x177dd75 14 0x13a0137012f022302010a013b02]⟩,⟨2,0x18a07,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a012f012c06012b02]⟩,⟨2,20080,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,5621,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,23248,0x110121001110,[.raw 2 0x35ddf57 12 0x13d01360131020308012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7726.length) := [(13144,0,0),(26528,0,1),(26203,0,2),(25869,0,3),(25429,0,4),(25697,0,5),(25980,0,6),(25839,0,7),(25782,0,8),(25717,0,9),(26146,0,10),(26113,0,11),(25893,0,12),(13428,1,1),(26489,1,2),(25993,1,3),(25483,1,4),(25797,1,5),(25876,1,6),(25413,1,7),(25702,1,8),(25331,1,9),(25852,1,10),(26147,1,11),(25899,1,12),(13125,2,2),(25930,2,3),(25572,2,4),(25951,2,5),(25965,2,6),(25646,2,7),(25825,2,8),(25645,2,9),(25861,2,10),(26060,2,11),(26012,2,12),(12962,3,3),(25906,3,4),(25965,3,5),(26011,3,6),(25964,3,7),(25991,3,8),(26015,3,9),(25933,3,10),(25928,3,11),(26014,3,12),(0x1c0a7,3,38),(0x32c32,3,63),(13256,4,4),(26691,4,5),(25959,4,6),(25640,4,7),(26022,4,8),(26050,4,9),(25623,4,10),(25808,4,11),(25920,4,12),(0x48aca,4,54),(13586,5,5),(25915,5,6),(24833,5,7),(25855,5,8),(25487,5,9),(25189,5,10),(25898,5,11),(25891,5,12),(12957,6,6),(25951,6,7),(25966,6,8),(25907,6,9),(25946,6,10),(25925,6,11),(25969,6,12),(92488,6,29),(13655,7,7),(26211,7,8),(26701,7,9),(26663,7,10),(25836,7,11),(25948,7,12),(13032,8,8),(26135,8,9),(26011,8,10),(25889,8,11),(25981,8,12),(13219,9,9),(26238,9,10),(25786,9,11),(25915,9,12),(13178,10,10),(25931,10,11),(25981,10,12),(12996,11,11),(26002,11,12),(12971,12,12),(39444,13,61),(0x1d640,14,31),(0x7a5c8,15,58),(0x2b129,17,58),(75164,18,53),(4365,19,54),(0x2615f,20,58),(0x490a7,22,36),(20452,22,58),(0x26e5c,23,54),(0x1962b,24,35),(3691,24,39),(0x2cf05,24,54),(0xc5ec5,24,57),(0x90d4e,24,61),(0x284d6,24,62),(12165,25,53),(24263,25,61),(91856,29,36),(8955,29,39),(51111,29,53),(84991,29,54),(45386,32,32),(0x5ca4f,32,36),(0x33902,32,46),(0x523fa,32,53),(0x7dc9f,33,36),(35821,33,39),(0x845b9,35,53),(0x77ee1,35,55),(0x3d19a7,35,58),(0x49521,36,46),(0x105ff9,36,50),(0x18ef90,36,52),(0xd726d,36,54),(0x129327,36,59),(0x3ffa8d,36,64),(9460,38,58),(799,38,63),(2785,39,50),(15221,39,53),(23894,39,55),(29903,39,59),(9998,41,54),(0xaed1f,43,53),(0x91359,43,54),(0x14c570,46,58),(0xba29c,46,59),(0x4e35c,46,64),(0x1f3bd4,47,61),(0x5985f,52,55),(0x32176,52,63),(95853,53,55),(0x8cd1e,53,62),(0xcc8d5,53,63),(0x1c8f4d,54,60),(0x1ad8cf,54,63),(0x50b49,55,61),(0x296c1,55,62),(0x4ddfb,57,61),(87355,57,64),(0xe012d,58,64),(0xe7dcd,61,63),(0x63e00,62,64),(0x10ac69,63,63),(0x10b5b5,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1229,![2,13,8,0,11,32,0,-40,-7,-22,-21,4,-1]),(0x3353a,![3,4,2,0,-3,-3,0,0,-1,-2,1,1,0]),(484,![29,40,21,0,-32,-26,0,-5,-7,-17,11,12,1]),(53009,![3,-4,1,0,-3,3,0,1,-1,-2,2,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t7726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7726

namespace W113Vega13.C00.N7727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x9805963798b335f4,0x100101211100,[.raw 2 0x37ddd5f 12 0x13d0136012b060139020a04]⟩,⟨2,0x1594e9e2f386e678,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013d01390136020a08]⟩,⟨2,0x37e2fc8dbb5b3bd88,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a012f012c06]⟩,⟨2,0x745b9f91356f6c84,0x110101021110,[.raw 2 0x35ddf57 10 0x13d0136013406012d02]⟩,⟨2,0x8f919d001560afd0,0x110100211100,[.raw 2 0x35dfd5f 25 0x534052e052d052b0420021d0216020f1411013d0139013606]⟩,⟨2,0x9a8cb31b1a86b4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a012f012b06012c02]⟩,⟨2,0xc7252e927c268584,0x110101001112,[.raw 2 0x35ddf57 23 0xf40053a05380535052e06210216020e14031913012d02]⟩,⟨2,0x8cb96dbf6cb693c6,0x110101000112,[.raw 2 0x35ddfd7 10 0x140020204012d020304]⟩,⟨2,0x187bc689dba62d8,0x110100210100,[.raw 2 0x35dfddf 20 0x13d013c0134012f012e0a013d01390136020308]⟩,⟨2,0x3f840764355997a,0x110100021110,[.raw 2 0x35dff57 10 0x13402013d0136012d06]⟩,⟨2,0xcc3ea467ea9290e4,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d020f40053a05380535052e06210216020e14031913]⟩,⟨2,0xf88a5eabde40643a,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040140020204]⟩,⟨2,0x71ec61f774a1e9de,0x110201011001,[.raw 2 0x35fdd7d 27 0x136020540053d053b0a3a053905350531021d0418021402131417]⟩,⟨2,0x25ae342b8c876e9a,0x1001210101100,[.raw 2 0x1f7775f 34 0x13b023a0137012f083c400f3c0f362d340f311e2f012910210620061d1819019117]⟩,⟨2,0x16673c85913ff0932,0x110201010011,[.raw 2 0x35fddf5 34 0x3c400f3c0f362d340f311e2f012910210620061d1819019117013b023a0137012f08]⟩,⟨2,0xbc1b69e36854576c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a012f012c06012b02]⟩,⟨2,0xb4b9843b8fe0ac0,0x110101210001,[.raw 2 0x35dddfd 31 0x2f74004bf3f643e03db3c1b2a04290428502103cc2001e61908fe15013a02]⟩,⟨2,0x151a75c3ed8adf8,0x1001010101120,[.raw 2 0x1f7775f 28 0x13a023c400f3c0f362d340f311e2f012910210620061d1819019117]⟩,⟨2,0x6da5e726dd62a620,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x603eeb036ecf68c6,0x1001010120110,[.raw 2 0x1f777d7 10 0x13d0134012d06013602]⟩,⟨2,0x81f436221d3f677c,0x1001010100112,[.raw 2 0x1f777d7 27 0x53e053b0a3a0a390a35052b021d021a02160215020e1917013602]⟩,⟨2,0xbae82b545ae9872a,0x1011010200011,[.raw 2 0x1d77ff5 12 0x139020a04013d0136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7727.length) := [(0x126dad237cb9f6e7e,3,38),(0x7506eb2505a52148,10,39),(0x451efcfc9b938d18,13,25),(0x88ff351ccfb19f64,13,29),(0x49616e848a4c970e4,13,55),(0x400113e9d62e61f74,13,58),(0x362860aa83d0ef64c,13,63),(0x16f06bd6d38472a64,14,14),(0xab3548534ce19380,14,24),(0x1ad770d2c63c534e8,14,31),(0xc0890ce48de2c34,14,39),(0x38d841624954c44e4,14,49),(0x6d4d5f8b6477020a4,14,58),(0x2705813175e5aa48,14,63),(0xa7f96caf0aa0858be,14,64),(0x494474d3204b503c,17,25),(0x2f6b532013a117cc4,17,53),(0x1bcd33571a803a878,17,61),(0x92df118c3ea7960,18,24),(0x18a2610d942f768da,18,52),(0x2342cfe426f5d01a2,18,60),(0x1278659a11300d90,20,47),(0x19c244b45e16ec5ec,20,54),(0x269d09809ee4f5cdc,21,59),(0x70771e67b1e60ad6,21,63),(0x8075b35c499b5560,21,64),(0x1ee8f09f054e24,22,38),(0x4b89506bd407c884,22,48),(0x1a702cf9fd3ccb6ca,22,59),(0x3a9d77393675d8d4,23,32),(0xc2300658cde40526,24,39),(0x27823ee17812f91e,24,40),(0x3a91fcc55a3f78abe,24,46),(0x1e98ba4c0cc7df93a,24,48),(0x4e069a443ebf0fe7a,24,53),(0x755eb6b14f631ead4,24,62),(0x2c255d0499e98853c,24,64),(0x17a58f9272e065cfc,25,25),(0x110a1d42a45a8fd8,25,38),(0x244ad26401450b540,25,60),(0x944e95305fd56531e,26,58),(0x5a6c16180e6b06888,26,63),(0x34167507a4129dda0,29,61),(0x12891dc99b64e3102,31,52),(0xc28833becab47b22,31,63),(0x3a5319405c5679394,32,36),(0x76469969f14ef31e2,32,43),(0x26d5495f76d52a544,32,46),(0x14280b95351f652a8,32,53),(0x6a1fd417de79daf98,32,58),(0x52c7736d2080a1270,32,62),(0x30a38735930894b16,33,63),(0x77e180dd16721c878,33,64),(0x50e09af72fcc3655,38,47),(0x38af4991cc5bb60e,38,54),(0x1ec0353c7c274ab2,38,63),(0x6141a2551fd38619,39,52),(0x5a5f1b1ef2496593,39,54),(0x88407de7940abf19,39,61),(0x6c5704b1712f1ada,40,54),(0x1e401eacd0e00f89,42,54),(0xae1574d638a31e6a,43,60),(0x1c31c8a65939753c9,48,58),(0x655e410445a1267b,52,57),(0x2d89d3c5dc831f0e9,52,62),(0x3bd0f50f7f636aa74,52,64),(0x78bdebed2cb93ca,53,53)]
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
theorem conclusion : AffineWireTree.Solves t7727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7727

namespace W113Vega13.C00.N7729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,37907,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a012f012c06]⟩,⟨2,0x2f998,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a012f012b06012c02]⟩,⟨2,69069,0x10210101100,[.raw 2 0x3df775f 16 0x13b020304013d013901370134012f0a]⟩,⟨2,10127,0x1010210101100,[.raw 2 0x1df775f 20 0x13b013a012f020308013e013d01370134012f0a]⟩,⟨2,85594,0x110101021110,[.raw 2 0x35ddf57 10 0x13d0136013406012d02]⟩,⟨2,26589,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013d01390136020a08]⟩,⟨2,8543,0x100101211100,[.raw 2 0x37ddd5f 12 0x13d0136012b060139020a04]⟩,⟨2,609,0x110101020110,[.raw 2 0x35ddfd7 12 0x13f0134012f06012d020304]⟩,⟨2,13674,0x2110101010001,[.raw 2 0x35dddfd 6 0x12f02013a02]⟩,⟨2,2690,0x110101010021,[.raw 2 0x35dddfd 17 0x13f013e01360134022f0201020d013a02]⟩,⟨2,0x1f292,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,21545,0x1000120110100,[.raw 2 0x1fdf5df 14 0x140013a012f022408012c020304]⟩,⟨2,87456,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,72530,0x1001010120110,[.raw 2 0x1f777d7 10 0x13d0134012d06013602]⟩,⟨2,6264,0x1001010121100,[.raw 2 0x1f7775f 23 0x140013a012f020308013f013e01360134022f0201020d]⟩,⟨2,0x1f18e,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a012f012c06012b02]⟩,⟨2,3158,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013d0136013406]⟩,⟨2,32814,0x1101001210011,[.raw 2 0x177ddf5 18 0x13d013901370134012f02230c013b020304]⟩,⟨2,71457,0x110121001110,[.raw 2 0x35ddf57 12 0x13d01360131020308012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7729.length) := [(10224,0,0),(21707,0,1),(21366,0,2),(21700,0,3),(22600,0,4),(21638,0,5),(22084,0,6),(21552,0,7),(22134,0,8),(22313,0,9),(21371,0,10),(21910,0,11),(21669,0,12),(11072,1,1),(21861,1,2),(21667,1,3),(21607,1,4),(21693,1,5),(21893,1,6),(21425,1,7),(21675,1,8),(21616,1,9),(21538,1,10),(21843,1,11),(21726,1,12),(10725,2,2),(21662,2,3),(22278,2,4),(21649,2,5),(21414,2,6),(21630,2,7),(21687,2,8),(21877,2,9),(21447,2,10),(21824,2,11),(21719,2,12),(10845,3,3),(21702,3,4),(21723,3,5),(21714,3,6),(21704,3,7),(21681,3,8),(21723,3,9),(21667,3,10),(21710,3,11),(21727,3,12),(26508,3,15),(0x7f476,3,16),(0x26e9e,3,46),(0x69c79,3,50),(0x1a85f5,3,57),(0x1aef8e,3,59),(10314,4,4),(22109,4,5),(22118,4,6),(21338,4,7),(21671,4,8),(21043,4,9),(21975,4,10),(21586,4,11),(21645,4,12),(11323,5,5),(21488,5,6),(20841,5,7),(21564,5,8),(21370,5,9),(21163,5,10),(21696,5,11),(21732,5,12),(10477,6,6),(21762,6,7),(21418,6,8),(21623,6,9),(21629,6,10),(21766,6,11),(21679,6,12),(0x155fca,6,47),(0x134141,6,55),(11408,7,7),(21805,7,8),(22163,7,9),(22289,7,10),(21570,7,11),(21735,7,12),(10763,8,8),(21566,8,9),(21789,8,10),(21646,8,11),(21678,8,12),(10780,9,9),(22140,9,10),(21543,9,11),(21692,9,12),(10918,10,10),(21663,10,11),(21694,10,12),(10887,11,11),(21665,11,12),(10863,12,12),(0x3fb55,12,53),(5357,14,14),(0x21010,14,31),(0x1c962,14,48),(28149,14,63),(0x9fb4f,15,58),(0x84dee,17,58),(0x1d6cf,19,58),(0x6989e,22,36),(12651,23,54),(0x4dea5,24,35),(4200,24,39),(0x5411a,24,57),(83545,24,62),(0x656b9,25,47),(0xa2170,25,53),(0x6b7cd,28,54),(17489,29,39),(0x596c0,29,63),(84312,32,32),(0xc7ddc,32,36),(0x1c3f0,32,43),(17632,32,46),(0x35814,33,36),(23603,33,39),(0x2bd5c,33,48),(0xbaf55,34,58),(24192,35,59),(0x232ec6,36,47),(0x41232,36,50),(0x44fda,36,52),(0xeb7b0,36,59),(0x303109,36,64),(5990,39,50),(38493,39,52),(55581,39,59),(21652,39,63),(0x1018b5,43,54),(0x239a2e,46,53),(0x36435,46,59),(0x6782e,47,53),(0x11d8e8,47,55),(0x2e12f,50,53),(0x3edd6,51,54),(0xfc25f,52,53),(0xc656b,52,54),(0x21c9c,52,57),(0xa8efb,52,62),(0x18fb7,53,57),(0x5091c,54,54),(0x48684,54,59),(0x833c0,54,60),(0x4a7b5,54,62),(0x4cbdc,55,55),(0x5e0d9,55,63),(74118,59,63),(67292,61,61),(0xd4775,62,63),(0xda68b,62,64),(25891,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1610,![2,8,4,0,10,35,0,-40,-4,-17,-21,3,0]),(685,![38,-1,18,0,-40,5,3,0,-8,-21,14,-6,0]),(2895,![2,40,9,0,-1,-24,6,-8,1,-2,-5,13,0]),(490,![23,5,-12,0,18,-8,-40,4,-15,-6,-2,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t7729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7729

namespace W113Vega13.C00.N7730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x27f4ebf6d6fb10,0x110101021110,[.raw 2 0x35ddf57 10 0x13d0136013406012d02]⟩,⟨2,0x309cf87ff47ed8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a012f012c06]⟩,⟨2,0x2d43692f0fab14,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a012f012b06012c02]⟩,⟨2,0x2a344912745a54,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020140013f012d020a08]⟩,⟨2,0x4bb397a415028,0x1110101001112,[.raw 2 0x15ddf57 27 0x3c40143a053823350a2e0e210420061602150614080e5a17013c02]⟩,⟨2,0x1f9d748c49dec4,0x100101211100,[.raw 2 0x37ddd5f 12 0x13d0136012b060139020a04]⟩,⟨2,0x108c41029f8c30,0x110101020110,[.raw 2 0x35ddfd7 12 0x13f0134012f06012d020304]⟩,⟨2,0x161e11f2f4ccb0,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0xd54acd75d3d0c,0x110101011002,[.raw 2 0x35ddd7f 27 0x13602053e053b0a3a0a390a35052b021d021a02160215020e1917]⟩,⟨2,0x8017288b449f8,0x110101021001,[.raw 2 0x35ddf7d 10 0x13602013d0134012d06]⟩,⟨2,0x32ee0209ae0570,0x110201010011,[.raw 2 0x35fddf5 33 0x540053f053e05360a3405300a2f0a240220041d04191917013b023a0137012f08]⟩,⟨2,0x23e444df03b20,0x1010110002,[.raw 2 0x3f775ff 27 0x13c023c40143a053823350a2e0e210420061602150614080e5a17]⟩,⟨2,0x46911f0e05b36,0x1001010101120,[.raw 2 0x1f7775f 27 0x13a020540053f053e05360a3405300a2f0a240220041d04191917]⟩,⟨2,0x377f119a5b2810,0x1001010210001,[.raw 2 0x1f77dfd 28 0x12d027d407d3f373e2334232e03271e21502016161613161002a217]⟩,⟨2,0x332eba1214ed66,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013602]⟩,⟨2,0x343d054ee79a90,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a012f012c06012b02]⟩,⟨2,0x85c3d1511eee4,0x110121001110,[.raw 2 0x35ddf57 12 0x13d01360131020308012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7730.length) := [(0x30ab59fe129254,3,53),(0xf63df4121eb9ec,10,63),(0x318b40b6a154f88,10,64),(0x52ef9f1ae38590,13,52),(0x13c86d5a7ad537c,13,55),(0x1ab05a50d6fce8,13,63),(0x2ac92d2ae3db18,14,14),(0x2dae67df284f24,14,48),(0xa78057657bd04c,14,49),(0x3ce8edb90617c0,14,51),(0x2b0f318b405f0,14,55),(0x192095c2000230,14,58),(0xa1b159b8260114,14,59),(0x1dcead22533889c,14,64),(0x20e07995446a64,17,58),(0x4a5231bd6481de,18,58),(0x5184388da1608,22,54),(0x1adcd5e273bcc,22,58),(0x6f50a078d18e30,22,59),(0x1105be6c83260a,24,39),(0x777db278e2d28,24,40),(0x8795a00f6cca42,24,46),(0xecf95df73004b2,24,47),(0x9ac79294e6a436,24,51),(0x2f42558d3bd392,24,55),(0x412fd1b4b266e0,24,57),(0x66eaa5c9a49aaa,24,59),(0x7854cf07d1699e,24,64),(0xeb8f1e567f360,25,25),(0x10f9d7deca56000,25,47),(0x6a14fe37ceb1ca,26,58),(0x10d6a45cfbdcecc,29,63),(0x104e8c9818a25d0,32,43),(0x589b9b8b2cd5b0,32,46),(0x344c33c510dca8,32,53),(0x37a8503c68c718,32,59),(0x22747e5ccc4e64,32,63),(0x13c8e9f3fab4064,32,64),(0x27c78ad74cf1c,33,39),(0xdefea5cd472f38,35,53),(0x931f19752b8400,35,63),(0xbfe8542a8a350,39,52),(0x24e33da8399304,39,63),(0x1efca4c8db5965,40,54),(0xb3c68ee705bd1,42,54),(0x17fa7cfaf4b6cf0,43,52),(0x725f898cf62d4e,43,53),(0x28aa35f0fecc1df,45,58),(0xb10c4ae1cc0f8a,46,53),(0x61b0cdfc74a29d,46,54),(0x545fa89f9580de,47,63),(0x1a1c377ed80e9ce,47,64),(0xec599879345280,48,52),(0x716fe4ef09fd20,48,60),(0x238d0ec003299a,51,52),(0x12234a4365ea0e7,51,54),(0x12c399f17b072a6,51,58),(0x1ba26b96ab67e6,52,55),(0xdc04cd5b9e3108,52,63),(0x35012cf74bbfab8,52,64),(0x9b637659049056,53,53),(0x176b1312c432890,53,55),(0x11534f37a676bb5,53,58),(0x1515402ff11627a,53,60),(0x15e76b0a189cb3c,54,55),(0x1cdf7c8b7b7c3b0,54,59),(0x1b01570ac5d2f03,54,62),(0x149dab5c8b44940,55,58),(0x2bdd80a3870442,55,60),(0x141aa71812941c9,58,58),(0xe546190f946390,59,63),(0x47a16225c6e2fe,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7730

namespace W113Vega13.C00.N7733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,25077,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x2e278,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,38497,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x20946,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x2ec88,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x1a0e1,0x1200100111100,[.raw 2 0x1fdf55f 10 0x137012d012b06012c02]⟩,⟨2,0x20951,0x1001010200110,[.raw 2 0x1f77fd7 23 0x136020533052f1424142302210220041c02170a031413]⟩,⟨2,42837,0x1001010201110,[.raw 2 0x1f77f57 25 0x136020304053305320530052f052e0a240420021c04190f13]⟩,⟨2,80238,0x1211011000011,[.raw 2 0x1d75ff5 10 0x137012d012c06012b02]⟩,⟨2,59055,0x110101211001,[.raw 2 0x35ddd7d 23 0x533052f1424142302210220041c02170a031413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7733.length) := [(1410,0,0),(4593,0,1),(4617,0,2),(5048,0,3),(5307,0,4),(5791,0,5),(5562,0,6),(4835,0,7),(5036,0,8),(5404,0,9),(4905,0,10),(4078,0,11),(5402,0,12),(2385,1,1),(4674,1,2),(4707,1,3),(4700,1,4),(5076,1,5),(4895,1,6),(5130,1,7),(4401,1,8),(4853,1,9),(5072,1,10),(4619,1,11),(5117,1,12),(2297,2,2),(4723,2,3),(4642,2,4),(5002,2,5),(4844,2,6),(5300,2,7),(4445,2,8),(4997,2,9),(5132,2,10),(4583,2,11),(5193,2,12),(1972,3,3),(4990,3,4),(4814,3,5),(4808,3,6),(4771,3,7),(4776,3,8),(4718,3,9),(4541,3,10),(4715,3,11),(5224,3,12),(0xc42c3,3,14),(0x578b5,3,22),(0x63d59,3,24),(0x10838d,3,29),(0x19c18c,3,46),(0x5938f0,3,47),(0x7190f9,3,56),(1889,4,4),(4666,4,5),(5199,4,6),(5472,4,7),(4973,4,8),(4893,4,9),(5374,4,10),(4833,4,11),(4297,4,12),(1889,5,5),(3784,5,6),(4956,5,7),(5059,5,8),(4543,5,9),(4752,5,10),(5191,5,11),(4393,5,12),(2071,6,6),(4392,6,7),(5744,6,8),(4556,6,9),(4675,6,10),(5344,6,11),(3879,6,12),(30084,6,20),(0x2ce0f,6,29),(0xc624c,6,46),(0x2a57da,6,47),(0x5b74f,6,50),(0x333d3a,6,51),(1962,7,7),(4281,7,8),(4447,7,9),(4002,7,10),(4967,7,11),(5207,7,12),(2611,8,8),(4711,8,9),(4869,8,10),(5025,8,11),(4022,8,12),(2247,9,9),(4547,9,10),(5121,9,11),(4762,9,12),(2085,10,10),(4999,10,11),(4747,10,12),(2260,11,11),(5030,11,12),(2611,12,12),(0x306ef,14,51),(35234,18,24),(47821,18,56),(95703,20,53),(0x22387,21,36),(2208,21,51),(0x52b58,21,55),(2381,22,39),(82626,22,43),(0x319d3,22,49),(82770,24,25),(72917,24,36),(0x8b500,24,46),(0x2281e,25,32),(0x76aae,25,55),(0x95451,25,56),(0x3da1d,29,36),(93912,29,55),(0x95f5b,31,46),(0x316c8,32,36),(0xa240c,32,46),(0x24b78,32,47),(0x3085f,32,50),(0x25a6e,32,51),(85003,32,54),(0x74902,32,55),(0x1a62a,33,46),(68806,33,51),(0xd0ee0,33,55),(28122,36,46),(0xf956b,36,47),(0xb3922,36,50),(0x5f83c,36,53),(64807,36,55),(0x59875e,36,56),(38111,38,50),(0x40f3b,43,47),(0x33d0e,43,50),(0x3c953,46,47),(0xeff50,46,52),(9961,46,53),(0x46751,46,55),(0x95d6b,46,56),(31945,47,47),(26013,47,55),(0x49367,48,55),(17633,49,50),(0x56977,49,55),(0x385f2,51,53),(0x61df8,51,56),(0x25375,52,55),(0x136925,54,55),(0x44b4b,54,56),(33119,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10038,![2,-3,-1,1,-4,0,2,4,3,1,2,-2,-2]),(31515,![1,-4,-2,2,-1,0,-3,0,-4,3,3,4,3]),(68996,![4,1,1,0,-2,-2,0,2,1,-2,0,-1,-2]),(675,![6,-11,-11,-2,-24,24,40,7,-17,-1,14,-1,-2]),(1216,![25,-40,-29,11,36,2,13,-18,29,-14,-3,6,-19]),(42048,![1,-1,-2,1,-3,-2,-1,4,2,1,3,0,-1]),(309,![10,-9,-15,5,-26,-23,-9,40,19,10,32,-1,-11]),(25,![40,16,16,3,-5,-24,-31,-8,-11,-16,-13,17,-11]),(2499,![1,-12,2,10,-5,0,-15,9,-20,11,-1,5,40]),(421,![6,-19,-14,40,20,4,-1,-11,-4,-4,11,10,-12]),(624,![32,-27,-31,-40,27,1,3,3,-7,3,-2,-1,3]),(1110,![40,-4,-4,1,-36,-6,9,16,-8,-4,13,7,-14]),(132,![13,25,23,5,-4,-6,-40,5,-36,-12,-17,-1,23]),(765,![39,-20,-11,-40,30,-14,-5,-25,17,-36,-9,13,19])]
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
theorem conclusion : AffineWireTree.Solves t7733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7733

namespace W113Vega13.C00.N7735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1bca6,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206012d02]⟩,⟨2,32877,0x110101000112,[.raw 2 0x35ddfd7 10 0x138020204012d020304]⟩,⟨2,0x2fa56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,45982,0x100101210100,[.raw 2 0x37ddddf 18 0x1390138012b0601380136012d020a04030a]⟩,⟨2,51762,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28bce,0x110101010021,[.raw 2 0x35dddfd 23 0xa380a340530052f0220021d0419021714110136020304]⟩,⟨2,27640,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380203020206]⟩,⟨2,99216,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020204]⟩,⟨2,0x1ff0f,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,16355,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,31241,0x1001010100120,[.raw 2 0x1f777df 23 0x136020a380a340533052f02210220041902171e031413]⟩,⟨2,86514,0x1001010101120,[.raw 2 0x1f7775f 23 0x1360203040a380a340530052f0220021d041902171411]⟩,⟨2,971,0x1011010200011,[.raw 2 0x1d77ff5 16 0x1380136012d020a02030a012b020604]⟩,⟨2,761,0x1011011200011,[.raw 2 0x1d75ff5 16 0x1380136012d020a020602030c012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7735.length) := [(18448,0,0),(36956,0,1),(36982,0,2),(37154,0,3),(37133,0,4),(37304,0,5),(37120,0,6),(37148,0,7),(37251,0,8),(37091,0,9),(37218,0,10),(36917,0,11),(36922,0,12),(18564,1,1),(37016,1,2),(37120,1,3),(37237,1,4),(37258,1,5),(36990,1,6),(36936,1,7),(37009,1,8),(37163,1,9),(37006,1,10),(37153,1,11),(37110,1,12),(18401,2,2),(37112,2,3),(37117,2,4),(37341,2,5),(37288,2,6),(37078,2,7),(37316,2,8),(36999,2,9),(37340,2,10),(36871,2,11),(36796,2,12),(18557,3,3),(37112,3,4),(37114,3,5),(37107,3,6),(37076,3,7),(37118,3,8),(37057,3,9),(37108,3,10),(37108,3,11),(0x2834e6,3,12),(0xcc96a,3,15),(0x496c6,3,18),(0xfeb31,3,22),(98480,3,26),(0x20c79d,3,35),(0x84160,3,47),(18587,4,4),(37070,4,5),(36965,4,6),(36951,4,7),(36927,4,8),(37194,4,9),(36901,4,10),(37330,4,11),(37307,4,12),(18456,5,5),(36978,5,6),(37019,5,7),(36925,5,8),(37106,5,9),(36882,5,10),(37317,5,11),(37357,5,12),(18587,6,6),(37300,6,7),(37185,6,8),(37073,6,9),(37178,6,10),(37101,6,11),(37154,6,12),(15692,6,24),(0x15a0fa,6,47),(0x1cd027,6,51),(18684,7,7),(37358,7,8),(36993,7,9),(37324,7,10),(36825,7,11),(36870,7,12),(18592,8,8),(37058,8,9),(37185,8,10),(37040,8,11),(37128,8,12),(18556,9,9),(37075,9,10),(37124,9,11),(37055,9,12),(0x77d35,9,36),(18584,10,10),(37097,10,11),(37164,10,12),(36104,10,38),(9793,10,53),(18607,11,11),(37031,11,12),(18462,12,12),(0x3473d,13,47),(0x473d1,14,48),(0x2b9c4,14,51),(57852,14,55),(0xc6a5e,14,56),(33740,17,57),(0x5e972,18,57),(12487,22,38),(11112,22,48),(0x240b6,22,49),(0x51518,22,54),(91937,22,55),(0xf2c4b,24,35),(38207,24,38),(10496,24,39),(0x594a7,24,46),(0x44b93,24,47),(0x3380b,24,48),(0x33ef3,24,53),(0x32b21,24,55),(0x170a25,24,56),(0x207c5,24,57),(0x1ef26,25,32),(0x3b0af,25,47),(0x5bc82,29,36),(96321,29,43),(24749,29,45),(21760,29,53),(0x91259,29,56),(0x2d0c6,29,57),(3736,31,46),(68778,32,32),(0x78ce5,32,43),(0xb740f,32,56),(10499,33,38),(8640,33,46),(0x76003,36,46),(0x83cb3,36,52),(2965,38,47),(4831,39,47),(21044,39,57),(0x2895b,43,52),(0x3689c,44,47),(0x1d7e07,45,45),(0x18f8b,45,51),(0x16fbee,45,52),(0x35305,45,57),(0x7f8ae,46,48),(0x18e83,46,55),(0x5ca3d,46,56),(0x2c7e1,47,53),(0x1103ad,47,56),(12737,48,51),(0x7a9e3,48,55),(0x9f361,51,56),(0x29b94,51,57),(0x51bcd,52,53),(0x11b6da,52,56),(0x7d705,53,55),(0x11b39b,54,57),(0xf4375,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(660,![9,-21,14,0,-25,-14,18,40,26,-9,24,-27,-12]),(0x2eabd,![1,-1,2,0,-2,4,-1,-2,-1,-4,0,-1,0]),(327,![24,8,40,0,-19,-34,-13,15,-18,7,-19,20,33])]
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
theorem conclusion : AffineWireTree.Solves t7735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7735

namespace W113Vega13.C00.N7737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x26e7c05645a4,0x1001010100120,[.raw 2 0x1f777df 23 0x136020539053805340221022002190217020d0a030f13]⟩,⟨2,0x56efb2c289f6,0x1001010101120,[.raw 2 0x1f7775f 21 0x13602030405390531052f02210220021d04190f0f]⟩,⟨2,0x1f123376985,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x23df8c06ccac,0x110101011120,[.raw 2 0x35ddd5f 14 0x13402060401380136012d020308]⟩,⟨2,0x1c3052e15403,0x110101211100,[.raw 2 0x35ddd5f 28 0x12a012901280127012614214620141a01af1101380136012d020308]⟩,⟨2,0x9edcd995c108,0x111021000011,[.raw 2 0x357dff5 21 0x12c020f3a0534052d0221022002190218020d0f11]⟩,⟨2,0x3a2b0e2043b0,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206012d02]⟩,⟨2,0x1140b918215e3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4ef882273fc,0x200101111100,[.raw 2 0x3fdd55f 12 0x12b02060401370133012d06]⟩,⟨2,0x639d838974f,0x100101211100,[.raw 2 0x37ddd5f 16 0x12b02060401380136012d020a02030a]⟩,⟨2,0x88cd81a4920,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x1347f026a516,0x1211010000011,[.raw 2 0x1d77ff5 12 0x1370133012d06012b020604]⟩,⟨2,0x1f8037ff1398,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf3a0534052d0221022002190218020d0f11012c02]⟩,⟨2,0xaee8d7964af,0x1001210110100,[.raw 2 0x1f775df 42 0x3c236039035323203db31192f03c22d0e29012601aa2001aa1d0a19059e1801a0150dbd1b0138020304]⟩,⟨2,0xdb67a0d825f,0x110101011021,[.raw 2 0x35ddd7d 23 0x539053805340221022002190217020d0a030f13013602]⟩,⟨2,0x461b1c619cb1,0x110201010011,[.raw 2 0x35fddf5 21 0x5390531052f02210220021d04190f0f013a020904]⟩,⟨2,0x5e99d588edb1,0x1001210101100,[.raw 2 0x1f7775f 21 0x13a02090405390531052f02210220021d04190f0f]⟩,⟨2,0x51f357162109,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xe7b8098db90,0x110201001011,[.raw 2 0x35fdf75 42 0x13802030403c236039035323203db31192f03c22d0e29012601aa2001aa1d0a19059e1801a0150dbd1b]⟩,⟨2,0x1a90308c92e7,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x4cb248c86b2,0x1001010100021,[.raw 2 0x1f777fd 14 0x1380136012d0203080134020604]⟩,⟨2,0x8fd985077e72,0x1001010200011,[.raw 2 0x1f77ff5 28 0x1380136012d020308012a012901280127012614214620141a01af11]⟩,⟨2,0x38f8885c4cbb,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380203020206]⟩,⟨2,0x22dddee05635,0x110101210100,[.raw 2 0x35ddddf 38 0x196367d35019631192f01962d012a042902a2203c1d0a19321504bf1701380136012d040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7737.length) := [(0x63d6d2f6f6028,3,13),(0x28b797fc79e4,3,22),(0x2597410fa9c6,3,26),(0x20b10e7f608b,3,38),(0x28953e407404,3,40),(0xd4381a71328,6,27),(0x3583ed3bfcda0,6,29),(0x13df8b525b01,6,38),(0x13e3052a14a61,13,47),(0x7300ce491794,14,14),(0x8715ba1cf14,14,18),(0x326c123566e,14,23),(0xabea1be73fa4,14,31),(0x96410c9919b,14,39),(0xaa156290b55,14,40),(0x110b07a2224be,14,55),(0x153e18e0cb835,14,56),(0x8c4923e27d1f,14,57),(0x8e86a2d3ee1c,17,54),(0x8715ba1cf14,18,32),(0x24963ff11db0,18,33),(0x210a886e5e07,18,52),(0x1ee89b86e960,20,24),(0x6c97d1e2312,21,29),(0x6893c487972,21,44),(0xd2afd1c0306,21,54),(0x241e77afe40c,21,56),(0xc73b0712e9e,22,22),(0x26f429141484,22,25),(0x242d1276cb0,22,31),(0x543769963044,22,48),(0x569b6d347d76,22,54),(0x331d135009647,22,58),(0x2d4bc405c412,23,24),(0xc44a2f9c4f8,24,24),(0x179666d0f42b,24,39),(0x16e3548477ba,24,40),(0xa109040fcf4f,24,47),(0x1529e8060668,24,50),(0xd9861e52ae8f,24,57),(0x1add7c8b39fd0,24,58),(0x87ce2bab62d4,25,29),(0x2e35858a610d,25,53),(0x313dbcbc92b7a,26,35),(0x1d880db8ea4f,26,53),(0x3c5666bfd5ad,26,55),(0xe0deb5f008dc,32,32),(0xfac9c7c70b0,32,39),(0x9009f102f68,32,40),(0x9a04ee135f4b,32,46),(0x5d45546db4b9,32,47),(0x43d232939b4c,32,50),(0xc626f93c2cdd,32,56),(0x1f19b7855ba66,32,58),(0x22a3ddc9da8,33,40),(0x3388b8961fd5,33,47),(0xb5b93678d9c6,33,55),(0x34f3a53ad7e30,33,57),(0x1659eddb47584,33,58),(0x6ae08d489210,45,53),(0x6ae08d489210,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7737

namespace W113Vega13.C00.N7738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfd53b7277ca8,0x100101211100,[.raw 2 0x37ddd5f 16 0x12b02060401380136012d020a02030a]⟩,⟨2,0x5850566aaaf5a,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206012d02]⟩,⟨2,0x20634ff694880,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x57a62738cd17e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x43aebc594f8dc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8d362fc139b2,0x1001010100120,[.raw 2 0x1f777df 23 0x136020539053805340221022002190217020d0a030f13]⟩,⟨2,0x18cb5efea8bf6,0x110101011021,[.raw 2 0x35ddd7d 23 0x539053805340221022002190217020d0a030f13013602]⟩,⟨2,0x251a8b01f6ab0,0x110101010021,[.raw 2 0x35dddfd 21 0x5390531052f02210220021d04190f0f0136020304]⟩,⟨2,0x1c1ec09243598,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380203020206]⟩,⟨2,0x3508ebc03ff7c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x12eb880f7a4a0,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7738.length) := [(0x256e7ac2bb2404,3,15),(0x2f63f8c240008,3,17),(0x10b76477f1fdf8,3,22),(0x6b585bc73cf0,3,38),(0xbc125acf8afb8,3,47),(0x5fb4ea9d901b8,6,21),(0x77f4a8b798130,6,27),(0x273342fabb776c,6,29),(0x738411d890bc8,6,32),(0x1531c2d271b70,6,38),(0xa4a136474bafa,6,46),(0xeb29ea08d2f34,10,31),(0x1118bd64e5aec,10,39),(0x24f45a18040cfa,10,56),(0xb651c3ae457c,13,24),(0x47b162c789f8a,13,47),(0x177ecb0e586e6,13,57),(0x958cd00640f8a,13,58),(0x20c231c25f07e,14,14),(0x23cc3669490a4,14,24),(0x3b2a9c73c99b2,14,31),(0x35fb786a25c6,14,38),(0xb74be148e245,14,49),(0xca788f732e31,14,51),(0xb5d47faafbcf7,14,55),(0x652b5e601b63,14,56),(0x114bd57f419e50,14,57),(0x4baeccfdfc02,21,38),(0x52a903bea1d3e,21,48),(0x46f2304ded20e,21,49),(0x8534561d22c90,22,54),(0x135fde50b69f8,24,32),(0xde3283e57c4b4,24,35),(0x12860dd90d630,24,38),(0x4121e3a0d4b2,24,39),(0xb0aa02783ece,24,40),(0x686c1d7d28a18,24,48),(0xb2a9a28065df4,24,55),(0xf3a4d73a224de,24,56),(0x102aeda3e0cab0,24,57),(0x1d0f7ca35561c,25,32),(0xee5535470f17a,25,47),(0x5f3fda23c82e8,25,54),(0xf487ecc4ff284,25,58),(0x183d781058664,26,54),(0x25317dd3683ce,26,55),(0x3433749c02666,29,55),(0x8f4701566f224,32,32),(0x128864df7feac,32,33),(0x1a4c3faa6cdb30,32,36),(0x2467701fb3194,32,43),(0x8d5ab4b2698a8,32,50),(0x2e41939eeebaa,32,53),(0x19a87dacf39012,32,54),(0x7458691ab7c82,32,56),(0x1d9a599e59f358,32,57),(0xb2e5f182fb7c2,33,46),(0x231bfd7ac8dc8,33,55),(0xd1caf7162af9e,33,57),(0x37e047685a3ff8,35,35),(0x2cbc88ee33148,35,54),(0x1388e2388f488,38,58),(0x94f13195b8ef,40,47),(0xc5e96716d9634,43,53),(0x1948ff0736df4f,43,58),(0x1386a9939b65d7,45,45),(0x1008bdfd861a63,46,48),(0x40703096d1444,47,51),(0x53e2ce8f96af7,47,57),(0x8e3658c5c34d7,48,55),(0x1a751d60af36d,48,56),(0x427875c397de4,52,53),(0x5a269825b5732,52,57),(0xf4068fe54b206,53,54),(0xcea6895c9491b,53,55),(0x178db7fdc10e17,54,54),(0xbb5b53fbd4d8,55,58),(0xfdc4eb2dc7b79,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7738

namespace W113Vega13.C00.N7741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,98734,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x29459,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,88821,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,90082,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0x2740b,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x38851,0x1001010100210,[.raw 2 0x1f777f7 8 0x136020139020004]⟩,⟨2,15868,0x1001010201110,[.raw 2 0x1f77f57 32 0x1360203045a37019b2f01dc2e012a0229142124201a1f101d0a1c5819028e17]⟩,⟨2,30828,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,42519,0x110101011201,[.raw 2 0x35ddd7d 8 0x139020004013602]⟩,⟨2,44595,0x112101010001,[.raw 2 0x35dddfd 12 0x13901330132060136020304]⟩,⟨2,27222,0x112101011001,[.raw 2 0x35ddd7d 12 0x13901330132020308013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7741.length) := [(3306,0,0),(6419,0,1),(6741,0,2),(6392,0,3),(6026,0,4),(6237,0,5),(6283,0,6),(6463,0,7),(6181,0,8),(6366,0,9),(6444,0,10),(6418,0,11),(6534,0,12),(3233,1,1),(6512,1,2),(6369,1,3),(6259,1,4),(6284,1,5),(6418,1,6),(6384,1,7),(6394,1,8),(6353,1,9),(6435,1,10),(6463,1,11),(6369,1,12),(12563,1,47),(0x28f6fa,1,57),(3389,2,2),(6389,2,3),(6055,2,4),(6044,2,5),(6366,2,6),(6362,2,7),(6346,2,8),(6259,2,9),(6485,2,10),(6519,2,11),(6373,2,12),(3206,3,3),(6412,3,4),(6349,3,5),(6393,3,6),(6363,3,7),(6436,3,8),(6377,3,9),(6430,3,10),(6446,3,11),(6356,3,12),(0xafd62,3,14),(0x148064,3,15),(0x78028,3,22),(0x135c5a,3,24),(0xce1db,3,43),(0xd92c5,3,45),(0x3bcab,3,46),(0xe9de6,3,48),(0x1572f6,3,51),(0x7ebe3,3,52),(0x1f9fd0,3,54),(3339,4,4),(6807,4,5),(6345,4,6),(6439,4,7),(6356,4,8),(6561,4,9),(6234,4,10),(6226,4,11),(6510,4,12),(3289,5,5),(6414,5,6),(6342,5,7),(6442,5,8),(6419,5,9),(6285,5,10),(6281,5,11),(6319,5,12),(3239,6,6),(6398,6,7),(6490,6,8),(6407,6,9),(6465,6,10),(6453,6,11),(6387,6,12),(0x2bd53e,6,36),(3190,7,7),(6388,7,8),(6363,7,9),(6373,7,10),(6377,7,11),(6339,7,12),(3269,8,8),(6414,8,9),(6483,8,10),(6484,8,11),(6371,8,12),(3187,9,9),(6340,9,10),(6351,9,11),(6330,9,12),(3252,10,10),(6508,10,11),(6352,10,12),(3264,11,11),(6364,11,12),(3166,12,12),(0x1afe0,14,36),(8359,14,39),(63648,14,48),(47370,14,51),(0x2805e,15,46),(0x1d0f7,16,47),(0x67ab6,18,57),(21423,19,57),(21656,20,39),(87046,20,43),(22646,20,47),(72891,20,55),(0x504fd,21,36),(61033,21,47),(1696,22,39),(48758,22,43),(0x4e4ac,22,46),(0x52f23,23,46),(85622,24,46),(0x22bde,24,47),(0x2f7fe,24,55),(0x42343,26,47),(31807,29,39),(0x30742,29,51),(0x5fd46,29,57),(17116,31,39),(69095,31,47),(66750,31,51),(0x43631,32,46),(1411,33,39),(0x2ad51,33,47),(0x99828,33,48),(63897,35,46),(0xc7deb,35,50),(0x22b396,35,57),(0x4a127,36,37),(8037,36,42),(0x16cf59,36,46),(0x3a6b9,36,50),(0x19cac0,36,53),(0x1c6238,36,55),(0x5f313c,36,57),(16013,39,49),(45113,39,53),(90396,39,57),(0x3826c,43,46),(0x89148,44,57),(0x91a15,46,46),(0xbfd67,46,53),(0xaa577,46,54),(0x70257,47,53),(0x809e4,47,54),(0x8844d,47,56),(3599,48,53),(0x6641f,48,54),(0x972b7,49,51),(0x334e0,51,53),(0x21e90,51,54),(0x70d49,51,57),(0xaa6fa,52,53),(98144,53,56),(0x202cd3,54,54),(0x22a4e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48627,![1,-4,0,0,-1,0,0,3,0,0,3,-3,0]),(40021,![4,1,4,0,-4,-3,0,0,-1,-1,1,1,0]),(9,![37,9,40,0,-36,-33,-4,0,-10,-10,8,10,2])]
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
theorem conclusion : AffineWireTree.Solves t7741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7741

namespace W113Vega13.C00.N7743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1362446245170,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x129064a801f46,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1360205370a2f282e01280a210220021f021d10191e032815]⟩,⟨2,0x1fdf194108a2,0x1001010201110,[.raw 2 0x1f77f57 32 0x1360203045a37019b2f01dc2e012a0229142124201a1f101d0a1c5819028e17]⟩,⟨2,0xe0ed6b612dc,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,0x64167162def8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3623487769ee,0x1000120110100,[.raw 2 0x1fdf5df 18 0x13a013701360134012f02060c012c020304]⟩,⟨2,0x44effbf0fc36,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143a0538053705350a34022004190218020f1913012c02]⟩,⟨2,0x72964150c314,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0xff3dd3a6aac,0x110101011120,[.raw 2 0x35ddd5f 8 0x134020604013902]⟩,⟨2,0x4876e40dd3b4,0x110101211001,[.raw 2 0x35ddd7d 25 0x5370a2f282e01280a210220021f021d10191e032815013602]⟩,⟨2,0xd6cbcedf34,0x110121011001,[.raw 2 0x35ddd7d 14 0x1370131012f020604030a013602]⟩,⟨2,0x6250a2928ca4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6162805689a4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x3c35bd6ef4dc,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0x3660f7dbfffc,0x1001010201011,[.raw 2 0x1f77f75 27 0x13902030405371e3619351931052f142d012934200a1d0a156915]⟩,⟨2,0x30a25382b564,0x1001010100021,[.raw 2 0x1f777fd 8 0x139020134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7743.length) := [(0x1297dfa8d4918,3,13),(0x2b0f3003858c8,3,14),(0x4722d9fc1398,3,15),(0x4700033ffa260,3,24),(0x5712de2b1a2d4,3,26),(0x43fc1bc2e7a40,3,33),(0x1397d7141cb42,3,38),(0xb685d2ca5808c,3,47),(0x14f9e733cc14,3,53),(0x1df22b233d550,6,21),(0x15d4f78a72670,6,22),(0x2394aa9ad6b08,6,29),(0x3dad39a91b300,9,29),(0x7828eade10f8a,10,58),(0x1c5f74417a11c,12,52),(0x55aabfb9dd10,14,31),(0x19ea892f7030c,14,44),(0x27f6a08720fa8,14,58),(0x33542316a40,17,32),(0x886268126094,17,52),(0x18e86b3abb78,18,32),(0x464a318e5e4c,18,53),(0x2c5e2b1616d8,22,31),(0x84306d080490,22,36),(0x12f7c241ecb18,22,44),(0xaa2aadec1670,22,47),(0x1153af6cd56bc,22,57),(0x106e8186a812a,22,58),(0x1ba89ff644c08,24,25),(0x4b5d225ae8c8,24,29),(0x5aea792aa7218,24,36),(0xd40f4463584,24,39),(0x527cfbf7eef8,24,47),(0x9c7b8f33cb2c,24,51),(0x2d9d2bee40a58,24,57),(0x1d39cbd20bc76,24,58),(0xd2de94ab1ae4,25,53),(0x27bcb7cf7024,25,54),(0x5b62853a72a8,29,29),(0x3596b7883068,29,32),(0x2ae4ab2481ae,29,58),(0x6618fbbffcdc,31,53),(0xcfdf304eb398,32,32),(0x149266f95e61c,32,46),(0x1909f3ae1ef40,32,50),(0x1c7e2329b9384,32,55),(0x3bd224ee6952a,32,58),(0x5fa41bb8bdd8,33,33),(0x1eaf7b3cffd18,33,46),(0x125822ec49dbc,33,47),(0x378f6ed9b43c,33,50),(0x8d26ff73c40,33,53),(0xb5c94e1b78d0,35,55),(0x669ea66e2a48,38,47),(0x1898efc0c2a9,38,58),(0x333cd8d25b2a,40,55),(0x561913f6507c,44,55),(0x70db423ccb50,46,52),(0x427f79672feac,46,55),(0x38ec05b9a2b96,46,58),(0x3f969c1bf6986,47,48),(0x3e1d70c8fe4b8,47,53),(0x1927c9c20784c,47,55),(0x2386c59c1aca0,47,56),(0x1f2d1f549fe1,47,58),(0x8991a51652f4,48,48),(0x27961926f2083,48,58),(0x351584613e8e8,51,56),(0x3cc45140ec562,52,54),(0x1d1956143c7c6,52,57),(0x10052ac40d02b,52,58),(0x5067b796f1ec2,53,57),(0x38dd48aadedce,54,54),(0x119e991bf6612,55,55),(0xdb96fdf44f64,55,58),(0x3bb57fbcf8372,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7743

namespace W113Vega13.C00.N7745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,88150,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,45129,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a1e8,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,32303,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x371ba,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013a0224020306]⟩,⟨2,2469,0x1001010101120,[.raw 2 0x1f7775f 10 0x136020304013a022404]⟩,⟨2,81071,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,67100,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013602]⟩,⟨2,0x1b353,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,2633,0x110101211001,[.raw 2 0x35ddd7d 25 0x5370a2f282e01280a210220021f021d10191e032815013602]⟩,⟨2,0x20f5c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,13698,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,25463,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,8455,0x110010000211,[.raw 2 0x35f7ff5 8 0x13002013b020604]⟩,⟨2,18077,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,36298,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020604013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7745.length) := [(9114,0,0),(17496,0,1),(15159,0,2),(16935,0,3),(18556,0,4),(16358,0,5),(18092,0,6),(17504,0,7),(16413,0,8),(18131,0,9),(15969,0,10),(16309,0,11),(16848,0,12),(8455,1,1),(16809,1,2),(17033,1,3),(17772,1,4),(17252,1,5),(17224,1,6),(16718,1,7),(16075,1,8),(17039,1,9),(16183,1,10),(16823,1,11),(17760,1,12),(8884,2,2),(16957,2,3),(17035,2,4),(16709,2,5),(16529,2,6),(15991,2,7),(18090,2,8),(17332,2,9),(16494,2,10),(18280,2,11),(15853,2,12),(0x3f589,2,36),(0x156e51,3,3),(16946,3,4),(16922,3,5),(17007,3,6),(16958,3,7),(17026,3,8),(16976,3,9),(16998,3,10),(17062,3,11),(0x84b90,3,12),(0x251d3,3,24),(0x20f42,3,38),(0x2cddf7,3,45),(0x20b016,3,47),(0x3e3c87,3,48),(0x385468,3,52),(0x766b3,3,53),(0x127d5c,3,56),(0x535d0d,3,59),(8176,4,4),(17152,4,5),(17746,4,6),(17962,4,7),(15824,4,8),(16032,4,9),(17809,4,10),(15781,4,11),(17996,4,12),(8247,5,5),(17356,5,6),(17152,5,7),(18040,5,8),(17480,5,9),(16813,5,10),(16869,5,11),(16056,5,12),(9005,6,6),(17424,6,7),(16090,6,8),(16922,6,9),(16227,6,10),(15723,6,11),(18132,6,12),(0xe5b9e,6,20),(0x7901b,6,47),(0x64804,6,54),(0x101aa2,6,57),(8674,7,7),(16587,7,8),(17543,7,9),(16413,7,10),(16263,7,11),(17416,7,12),(8567,8,8),(16087,8,9),(17669,8,10),(17235,8,11),(17293,8,12),(7904,9,9),(18037,9,10),(16269,9,11),(17787,9,12),(8174,10,10),(17780,10,11),(16503,10,12),(9130,11,11),(16933,11,12),(7888,12,12),(0x32387,13,47),(0x501e0,14,36),(2771,21,39),(0x18a99,21,54),(3515,22,39),(79451,22,49),(0x7d56e,24,36),(0x61ec6,24,46),(0x3ad0d,24,47),(0x11cf4c,24,57),(0x2e2c8,25,47),(0x1166e3,32,36),(1454,32,39),(37461,32,43),(0x1c3e2,32,46),(0x247d5,32,59),(0x5b264,33,36),(12991,33,39),(0x12ed1a,35,54),(0xea4fe,35,59),(0x1d623f,36,48),(16447,36,52),(0x76ba4,36,53),(0xc4859,36,56),(0x41a02b,36,59),(19054,38,59),(8352,39,48),(13535,39,56),(14622,39,59),(0x88c5a,44,47),(0x4398b,46,46),(0x325fe,46,48),(0x3604a,46,49),(0x859a4,46,53),(0x1146f0,46,54),(0x2246d,47,49),(0x993e1,47,52),(0x605ac,47,53),(0xe3ddd,47,54),(0x8f968,47,55),(0x23c60,47,56),(0x4dea3,48,49),(0xb57a5,48,57),(0x19662,51,56),(61575,53,57),(0x11cab5,54,54),(0x3ac6a,55,57),(0x1d6e1,55,59),(0xbc536,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28927,![3,-2,2,0,-3,0,0,3,0,-2,4,-4,1]),(608,![32,25,40,0,-26,3,7,-32,-29,-33,-22,21,15]),(0x1ae42,![0,3,1,0,0,-4,0,1,1,0,1,0,0]),(152,![1,-33,-5,0,4,40,-2,-8,-14,-4,-12,-4,4]),(64,![20,20,-15,0,26,-1,40,16,-18,5,-21,-33,18]),(37230,![3,0,3,0,-4,2,-1,0,-2,-4,3,-1,3]),(354,![28,2,28,0,-37,17,-9,5,-24,-40,28,-12,30]),(586,![3,31,5,1,4,-40,-8,-2,-12,4,9,22,11]),(1502,![0,13,-7,-1,-15,-6,19,17,8,-12,24,0,-40]),(528,![40,1,-38,-1,12,-3,10,18,-20,10,-1,-16,7])]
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
theorem conclusion : AffineWireTree.Solves t7745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7745

namespace W113Vega13.C00.N7746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3c40ccd9b381fa2c06a,0x110101010021,[.raw 2 0x35dddfd 23 0x53b0534052f052e0a240221041d041914110136020304]⟩,⟨2,0x302638fe02a3ca302ec,0x110101011021,[.raw 2 0x35ddd7d 23 0x53b0534052f052e0a240221041d041928031413013602]⟩,⟨2,0x280ce34d737382ab43c,0x110101211001,[.raw 2 0x35ddd7d 27 0x53b05370a2f412e02280a2416210220041c1a191e034b17013602]⟩,⟨2,0x62c565511835990fa1c,0x1001010100120,[.raw 2 0x1f777df 23 0x13602053b0534052f052e0a240221041d041928031413]⟩,⟨2,0x346eb1549ae6efb443c,0x1001010101120,[.raw 2 0x1f7775f 23 0x136020304053b0534052f052e0a240221041d04191411]⟩,⟨2,0xb821d1c1c57d22a22a,0x110101210001,[.raw 2 0x35dddfd 31 0x323b4b3732324b2f01962e012a0329012828211e20281901e1170136020304]⟩,⟨2,0x695b2981974aad81024,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5ea058b61fb163a3d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x591cc6bf1e1a36098,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x5d51a68dfb28efa2260,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0x39c9ec62f1518edb18,0x111001010021,[.raw 2 0x357ddfd 10 0x13a0201360224020306]⟩,⟨2,0x9077ef177112cbd1df6,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xaaf555572400a4832c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x1295fc21ae7449875ec,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7746.length) := [(0x25030aac79fbd4a136a4,3,13),(0x225ef4b0cecefdaff9f8,3,22),(0xa8886faf82480249df0,3,26),(0x5b465012d32da436a8e,3,38),(0x34d018092d4005025e2,3,48),(0xb375ddebbf5b29b075c,6,21),(0x1bf1f1840ef52d16f76,10,39),(0x5f33f3e014526f3fdb2,13,47),(0x52f4fc9a8e1f4ecaad2,14,46),(0x1532f0d02bc31522189a,14,47),(0x218d7a5ba7df364fe61e,14,59),(0x6499879651384bb7d4,17,59),(0xa3c0002fc930d696d34,18,52),(0x36ef29cdca6bdb223f6,18,56),(0x855c58a63ad0f5a7a26,18,58),(0x373a9f94efc81f3dcb6,19,54),(0x865655ca71c29500d0c,20,24),(0x71d0c27975a747a2462,21,46),(0x1024e2e8a4c84522759c,21,54),(0x7f8122942f5d10cc020,21,59),(0x3f212f618eef475e378,22,22),(0x589564a81cb2c7056a4,22,24),(0x11bb5cd7ca79be3ae4a,22,46),(0x66e3cca61aea57494b6,22,53),(0x265675f2f2d3ffba846,22,59),(0x45aa06c1431ae714e8,23,32),(0xa2be56314c2804b217c,23,47),(0x17d52e1ae09a2dfe44c,23,55),(0x1effb615012e9cb30a0,23,56),(0x2fc4a4b3237c460e034,24,29),(0xbe9237ca41846ebc2a0,24,36),(0x17a2a663aae04ac7f7a6,24,47),(0x1189fd25a728c66a3e94,24,55),(0xaef5f91ab156729bd6,24,56),(0xf3e35cc2ca2792b6f46,24,59),(0x66aec6310827a3547f6,25,53),(0x388dc4a6ad6edd764a,25,54),(0x574e5b1c8b2b123b46c,25,55),(0xf43ee2210aea47ff9ce,28,59),(0x3f7554582beea7736a0,29,29),(0x4109939473256a2978,29,39),(0x102d8460255755c56432,29,47),(0x2168688cfada50e30ae,29,49),(0xcc7c64560ad8be866,29,52),(0xd68e043952c63702c04,29,56),(0x810c85b3dcd7aaa066,29,59),(0xb6a7474620f0b9d0924,31,47),(0x641a11bb4f8828de3aa,31,52),(0x56d0decac141efb7750,31,56),(0x19a3df702c3e752adbc,32,32),(0x49335f5d794af3528b4,32,36),(0xc52981207f1ab12467c,32,46),(0x6f9d20fff103d677a94,32,50),(0x2042f9422ebdafc6842,32,59),(0xb33d75f3747e7bb4870,33,47),(0x8ade3da714f1d66144c,33,53),(0x7e3950f9fab1172fa60,33,59),(0x2ad369ce5b55d45c36de,35,53),(0x16be496acfb0350175a,36,38),(0x3038a8f1c607c817da6,36,52),(0x3d49fa908ee87ece9de,36,56),(0x13d56fc79e7e1c520bd,38,46),(0x1d5664db47491bf75d0,38,50),(0x1bcd8f6763b595194bd,38,57),(0x70257413c011fe23f3,39,54),(0x6054525c47107b3be3,39,58),(0x4431992d7ba8b2ee85,40,47),(0xb2de195920affc914a3,45,45),(0x30be474cb4bf545fa96,46,56),(0x46a81a1a15eaa0f6b17,47,47),(0x54e24ff7ced8f63ac0b,47,53),(0x5ebb836c32ec4415c62,50,54),(0x1f7590e128bb0b992c8,52,52),(0x3c74d0823a620adc34d,52,53),(0x5ef4f5ccde4e3914df3,55,55),(0xdddacf800bf8cc17d57,55,59),(0x29be4fb532c585d92e1,56,57),(0x1628aaf7530672bba06,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7746

namespace W113Vega13.C00.N7748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1a23ca26a214d7a58dbf28,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x6db29c71344beec7a767a,0x110100021110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩,⟨2,0x83522940e81db6e6da538,0x110121010001,[.raw 2 0x35dddfd 19 0x1390137012f012c02240207020d0136020304]⟩,⟨2,0x2dac5c67535496729e130,0x110121011001,[.raw 2 0x35ddd7d 19 0x1390137012f012c022402070403020f013602]⟩,⟨2,0x25a082dee087de8970c4e6,0x112101010001,[.raw 2 0x35dddfd 12 0x13901330132060136020304]⟩,⟨2,0x17e74607340e0da323ca8c,0x110101010201,[.raw 2 0x35dddfd 31 0x19390a380f370a3505300f2f0421021f041d02180216061528190136020304]⟩,⟨2,0x1d9269f970b39a8a120f0,0x1200100110100,[.raw 2 0x1fdf5df 12 0x136012f012b06012c020304]⟩,⟨2,0x373ed73c556f0da31ae74,0x110101011200,[.raw 2 0x35ddd7f 23 0x1390205380a36053505330532021f021a021904161413]⟩,⟨2,0x10a39f6ebf06a396edac8,0x1110100020110,[.raw 2 0x15dffd7 14 0x1360134012f0601370206020306]⟩,⟨2,0x4abc13c9c33823103d348,0x1110101020110,[.raw 2 0x15ddfd7 14 0x1360134012f0206080137020304]⟩,⟨2,0x3013acedd87c8076fae95a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3ee35e92f0effcd17c1e2,0x1001010211001,[.raw 2 0x1f77d7d 14 0x12d0203040138020a0206020108]⟩,⟨2,0x15543e43b972e20dc7bdaa,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0xcc943774878aca0684a72,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d0201310206020306]⟩,⟨2,0x2e1347103e209888091b0,0x110120001110,[.raw 2 0x35dff57 10 0x131020304012d020604]⟩,⟨2,0xa27cfeec82defb2fd87ec,0x110121000110,[.raw 2 0x35ddfd7 10 0x131020604012d020304]⟩,⟨2,0xec2a3eb48c35f763a6bae,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x1f3e06ed484b5efda355c,0x120110100,[.raw 2 0x3fdf5df 16 0x13901370136022408012c020c020306]⟩,⟨2,0x13470e932f0098ceb9950a,0x120111100,[.raw 2 0x3fdf55f 16 0x13901370136022402030a012c020c04]⟩,⟨2,0x4c9a79e2696da84d0345c,0x1020110001,[.raw 2 0x3f7f5fd 12 0x137020131020c0206020308]⟩,⟨2,0x40833186b2c867d4f8808,0x1010121001,[.raw 2 0x3f7777d 14 0x13702030401360134012f020608]⟩,⟨2,0x1c7efc5c07515e568031c,0x1001010201110,[.raw 2 0x1f77f57 34 0x1360203041938783701d72f029d2e04291e213020261f121d141c72190a15038119]⟩,⟨2,0x1a4cb241e48b38767588a6,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13602013901330132020308]⟩,⟨2,0x6083d8e0400009e10b7f2,0x1010120110,[.raw 2 0x3f777d7 25 0xf3914371e360a340221021e021d04190a031913012f020304]⟩,⟨2,0x38d07c72a8b5657ec7436,0x110100200110,[.raw 2 0x35dffd7 14 0x138020a020106012d0206020306]⟩,⟨2,0x2b198022d79247caab7ee,0x100101210001,[.raw 2 0x37dddfd 29 0x283805370a2f01280a210220021f021d10191e0328150136020a020306]⟩,⟨2,0x335dacbe029c516f60260,0x111021010001,[.raw 2 0x357ddfd 14 0x139012d012c0601360224020306]⟩,⟨2,0x4e10dc3e9ba9511d6730e,0x1000210100110,[.raw 2 0x1ff77d7 14 0x136022404013901330132020308]⟩,⟨2,0x1c64e874af45ef9578e8a,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x132020131020304]⟩,⟨2,0x12c0e80c1347c2f60fa2cc,0x110100200100,[.raw 2 0x35dffdf 19 0x138020a04012801270a210a1a181946033c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7748.length) := [(0x4f25a65fe2e188db1c914a,3,38),(0x401bec670ec66f6b5758,6,39),(0x13e7155fe6b00cab166b4c,13,18),(0x15ee7eb379355e7139eb62,13,53),(0xaf9613e82c1b32478b224,14,14),(0x2847416656c1a18b50c858,14,47),(0x5ec47de92b872350834284,14,51),(0x288dbdcf7229874cd29ddc,18,52),(0x34dc07702e64875387ba5e,19,57),(0x3088f868d67dcfd6bcb50,20,32),(0x13f0c2a9b4f1e3627440a,20,38),(0x25bb0bc41a1eef2d6ae56,20,39),(0x2923c41fb2991c80792796,20,56),(0xf93ecbb30c70d60f54e38,20,57),(0x84affe64bc23ceb16730c,21,31),(0x222ab3bd0a4bef69479138,21,36),(0x87faa547bf5aec84aadf8,21,39),(0xf1bad0bf7de3af82dae96,21,47),(0xc3f73185418046fb29a10,21,56),(0x1abe12e790d2bc8c9a23b8,22,22),(0x40ebecc5b81de738b73cc,23,40),(0x26ace7a7e6c926d3fc03ac,23,55),(0x1791a954cc895093496840,24,25),(0x33470262de21d01a43129a,24,54),(0x121c8bdbc84bc96ef8f520,24,56),(0x374476923ea714400d8f04,25,25),(0x1fa14c10e832a787de46b4,25,29),(0x909144b997448a4ae62712,26,56),(0x61e29d88b3903800374e2,27,51),(0xc6a27128c8044da39fafe,27,56),(0x8c2cfec0a9a82aec4d6174,28,57),(0x9277e5143369284bfb2ac,29,29),(0x1ce55f358c86b4797e593c,29,32),(0x417065d73dc66c9e4eff4,29,39),(0x3c4af1b19ffd7b9c46ace,29,40),(0x1cb7941bcc26192db42e4,29,41),(0x2f4d212f5aa5ad6e3f3eb2,29,49),(0x15c393a2e1bab68d8ddc5a,30,56),(0x32bcbc4fd5327df6bfe4c,31,31),(0x31c1b56fc0b81fabb80c3e,31,48),(0x49efa62241a6561b66d9a0,32,36),(0x173370cd1f5a908d6ad04,32,50),(0x7c57797e713cf4152d10ee,32,56),(0x1d8abed9e0bf9da0813ae8,33,33),(0x6fc89a72571d5096d50912,33,47),(0x2902dc727ffdbe371e55da,33,52),(0x25dfad55e9559f954fdaf4,36,38),(0xbcea3e921d9273b96f45,38,50),(0xad0c6d45ccaa6dc8c5093,38,56),(0x46a472050835862477219,39,44),(0x6e1a96a6c9c119f712a36,39,47),(0x69432d6b31b5e36176a72,39,49),(0xa5525d7ff8d4f70ef57f,39,54),(0x8e01c16d613319158f887,39,57),(0xbfce96e4e9beab7ea3cd7,40,47),(0xefae6c520d47798d5bbef,40,55),(0xc6849cd676ba686c512f1,41,56),(0x148ee09813501c2807f9d1,41,57),(0x7eb9c856053ab1209147a,42,47),(0x3aae3fbb6067281506732,42,56),(0xf04917198485c5eef428a,42,57),(0xb9550c28984fb9d1ff8ff,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7748

namespace W113Vega13.C00.N7750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4b5c314c9772190d1949,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1360205370a2f282e01280a210220021f021d10191e032815]⟩,⟨2,0x903e0f5c51125fabbdf,0x1001010201110,[.raw 2 0x1f77f57 34 0x1360203041938783701d72f029d2e04291e213020261f121d141c72190a15038119]⟩,⟨2,0x5972515a16308431d48,0x110101011120,[.raw 2 0x35ddd5f 8 0x134020604013902]⟩,⟨2,0x6af5721eb783e7fa56e,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,0x5b86c42b58ff1e347e28,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x546012425c833f07d528,0x110101211001,[.raw 2 0x35ddd7d 25 0x5370a2f282e01280a210220021f021d10191e032815013602]⟩,⟨2,0x3265f30fea35eda26029,0x1000120110100,[.raw 2 0x1fdf5df 23 0xf3a0534052d0221022002190218020d0f11012c020304]⟩,⟨2,0x5effdf67db937c3cfb25,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3a0534052d0221022002190218020d1e030f13012c02]⟩,⟨2,0x43a31c4b12b6928e94ec,0x111021010011,[.raw 2 0x357ddf5 27 0x19370f34282c01260a21041e041d041a06190e0d4b15013a020304]⟩,⟨2,0xcf554d132ddedb97370,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,0xbdeda040d0405fab82c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x139020a04012b020604]⟩,⟨2,0x13287254ac9263ce3cd2,0x1001010201011,[.raw 2 0x1f77f75 34 0x139020304463a323701873664350f312330042901d820441d2815140f0e0d03c719]⟩,⟨2,0x497ae8a8ab4641b43eac,0x1001010100021,[.raw 2 0x1f777fd 8 0x139020134020604]⟩,⟨2,0xf1e1487498e9fcac502,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7750.length) := [(0x2751e975c8eb9f0c8a3e4,3,13),(0x1accd964c02457a2a761c,3,21),(0x22786d023c7f11f19d968,3,22),(0x53116810647de6459b2ea,3,24),(0x512786e36fdb05c9681a8,3,26),(0x22007250bdd6d9e5c9b42,3,29),(0x4c4344869aa6a212848b4,3,33),(0xf955446feb7a82df9a62,3,38),(0xbb5c986809ac548f4f12,3,48),(0x1c6959174528abbc2aa28,3,52),(0x6d0f8b7cf26dcb8afd3a,3,55),(0xc4922b40494101985618,6,14),(0x1260e2d5ed75239c5a3e0,6,21),(0x178a7eed47f6721262554,6,29),(0xb84ea3d88711e0781fc,10,23),(0xb604354c5b14b543507e,10,56),(0x23f3e207650434e462402,10,58),(0x9d04e01f40bf8b93c4de,13,47),(0x48d52709be6fb360a7cc,13,53),(0xe8659517761a5e4c4462,14,44),(0x2bee01a26dba67fcfd80,14,47),(0x71f4d14276ca7099bfac,14,56),(0x3282a61d7eff2e9669f8,14,58),(0x2cb907fb9a3774fb4c4c,16,55),(0x3291c3b7f15110287d2c,17,25),(0x3cd0ef3a741d55dbbf46,17,47),(0x159d21004dd5ab49f62c,17,52),(0x40a9283d5682f6dbfdc,17,54),(0x3e0d8662273673c9df10,18,55),(0x16613c94b97fa3d2fece8,22,58),(0x636859833e84fef95e60,23,32),(0x5f701f4e93b5450310f8,23,55),(0x467c9aa25aa3af3c14c,24,24),(0x12cd3d2885d2e6b7d6da8,24,25),(0xf00d4ef8eff402264144,24,29),(0x27d7bc42c319452dbc0,24,39),(0x113fa7c3c72091fd6c98e,24,52),(0x2082d42bc359eb4189ce6,24,56),(0x270134b4cec3ea604fee,24,57),(0x28aa3eb8bd6e133f60d22,24,58),(0x4dc5dbe8621c7bd53ec4,25,29),(0xb2cf55bbf99e1cdc634,25,32),(0x6565588452099d66dd48,25,47),(0x5f01878c818aadd43d60,25,52),(0x61550803e351418cf626,25,53),(0xd5e8d6861991aaaa634e,25,54),(0xb3055c9fc9b9e64b3cf4,25,55),(0xecfc0d4627572dd0956a,26,47),(0x59059bc0b1a2cf66d440,29,32),(0x2b7c70d3e71e570d2c82,31,47),(0x29db6623ff6a0f49151c,32,32),(0x1d18cb6ee6db10776c4,32,39),(0x76bd485861f865ffc3a,32,40),(0x8cada68d5a1148e777d8,32,47),(0x10dc138d80de01d7b0444,32,56),(0x11110ab7f3b1635177c98,32,58),(0x520300b1a345db936054,33,36),(0x7fa5781f4848003a0604,33,44),(0x16fa403e17ddfa51f087c,33,47),(0x1a34b11fb6ea6fcb0c70,33,51),(0x1506cea2b10a88a897d64,33,56),(0x16cb11a764f3102d8cb6,33,58),(0x13e20e13d5a807e68420,38,47),(0x78529b741bb058491cf,39,55),(0x189847ca5c6af51aa60b,40,47),(0x354ce16c404d2c41fee,40,55),(0xb65ffff4190dad860e28,47,53),(0x1432ec1e9b4ce2a718e57,47,55),(0xb87ddb6d64b672cbb9b8,50,52),(0x174e04bbc8fe55f187ad,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe265da8e8a3b6ea60,![37,29,9,0,-32,-19,35,-5,-40,-5,-38,31,18]),(0xa3ed65266733ee4bf4,![26,-36,-31,0,13,28,0,9,-40,9,0,8,-26]),(0x9eaaa9effa8ffd260,![35,17,-11,-1,-27,6,-9,-5,-40,-5,1,13,27]),(0x27489b27ea7dae7c6e30,![4,-2,2,0,-4,-1,0,1,1,1,3,-2,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7750

namespace W113Vega13.C00.N7752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xdc105000737eed92,0x110100021110,[.raw 2 0x35dff57 8 0x13402012d020604]⟩,⟨2,0xe9df5428bdcbff44,0x110101011021,[.raw 2 0x35ddd7d 8 0x13a022404013602]⟩,⟨2,0xc023e4a8767624fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1001e5f9489af9488,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x1027c15d9f691e618,0x1001010100120,[.raw 2 0x1f777df 8 0x13602013a022404]⟩,⟨2,0x3f36206b87aac20,0x1001010211001,[.raw 2 0x1f77d7d 14 0x12d0203040138020a0206020108]⟩,⟨2,0x2f55f950763e46e,0x1211001010011,[.raw 2 0x1d7ddf5 14 0x13a0136012f0601380207020306]⟩,⟨2,0x300ef007956888c,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,0x887d47b8164e09a,0x1110121001110,[.raw 2 0x15ddf57 12 0x131020c0206020308013702]⟩,⟨2,0x528502b4cc47567a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2d4feaac96e96ccc,0x1001010210011,[.raw 2 0x1f77df5 19 0x1e391e341e2d01290a1a0c19550d012e020604]⟩,⟨2,0xd4bdcbe57441240,0x1001010211011,[.raw 2 0x1f77d75 23 0x1e391e34052d01280a1a0c1946033c0f0138020a020606]⟩,⟨2,0x18c1b072f71bb7e2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7752.length) := [(0x3dd0477b3515a597c,3,13),(0x2469e70eaaaa5e654,3,21),(0x4276edfc9db688908,3,22),(0x28de69b8fc4707108,3,24),(0xb44324ed8143fd498,3,26),(0x406dbbab98dd59048,3,29),(0x6900b11d802f0d740,3,33),(0x278659de5a1b40fb4,3,38),(0xad04727711955b256,3,52),(0x738fce6a3fb9263a6,3,55),(0x3dad5327d1d91613c,6,21),(0x2032f54a3558ffbb6,6,51),(0x23b4af2ac0f87671c,12,33),(0xf7ef1362d29aabc,13,25),(0xba698689588d6148,13,47),(0xac3bf90f2fe2a250,14,36),(0x257d9e9f36b0dd14,14,39),(0x17e4d4bcf9640ad7a,14,48),(0x20544ea29b438e78,15,56),(0x68dd70052bd1bd2a,17,47),(0x173b74f4b3ec8708,17,52),(0x6c07d90c3d6cc3c0,20,20),(0x137f9c36173d90ec,20,24),(0xf4fc4e3867b33dfc,20,32),(0xe796d458338b734,21,36),(0x8e4f3539506e0946,21,46),(0xa1b573d208826e0,21,54),(0x10e139e9e998fe960,21,56),(0x13c605effd6bb4e0,22,36),(0x26293aaff08791e90,22,48),(0x20d9aa15fa28c0cd8,22,54),(0x7792094b156ac2f0,23,47),(0x15d97c6c61182854a,23,55),(0x43b6e31b5603d2a8,24,29),(0xf9ad3575b105a4fc,24,32),(0x4fb6900370a771a8c,24,36),(0x231452c67c88194,24,39),(0x1a71d71245a99a84,24,40),(0x23183e240e4e3f76,24,56),(0x3e86206fabd1f54c,25,25),(0x501b5041b89a69c8,25,29),(0xc26a2a0f3da46a2,25,47),(0x74282cdfb8d9a362,25,53),(0x1a6dfaaf20ab5e1c0,25,56),(0xace17c62a7b4f248,25,58),(0x3c77e7e032be01492,25,59),(0x3bad41669ee117f64,26,47),(0x380ca75dd5d24b374,26,56),(0x2aac47467e2c9f88,27,47),(0x5eabf2a0ec7c8dc,29,29),(0x5852a2b5f7dbfd6,29,38),(0x224a0f2e14e91e,29,39),(0x4b47b432e1ead0de,31,47),(0x3f26467ef9a5863c,32,32),(0x23ec41085fd80c8,32,33),(0x1faa1e28ac596b4d4,32,36),(0x3dc0427d71e3ed892,32,56),(0x3c164cf536d1e1504,33,36),(0x45dd84d7c4323c16,33,47),(0x98a60cc5faa6415c,33,52),(0x6c24449dc4454f0c,35,53),(0x7fff61f85f891942,36,52),(0x2adab6b5d5e479d34,36,59),(0x3b783e458e1fe7ab,38,47),(0x325fe7adc0c5a3e,38,50),(0x37b7f9b669e8af0e,38,56),(0x5c40be53203c81,39,49),(0x1d7ea053a52c57fb,39,55),(0x16ab39e80b93808e,41,47),(0xb4c28e799ba3852,42,56),(0x45b387695f0ee775,44,44),(0x2d0cab1ae4f1e3cd,48,56),(0x19be269fb1365d293,49,56),(0x5084a00784c18891,50,52),(0x23da5016c50cf02c2,52,52),(0x4a34f90d27b9839e9,54,54),(0x44c8606fd9c80c1f,54,56),(0xc18b2c98bf7abe77,55,56),(0x7914db2367018c75e,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7752

namespace W113Vega13.C00.N7753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x13c5c2e741b3be,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0xc3a26304f0efb,0x110101000112,[.raw 2 0x35ddfd7 19 0xa3b0538042102180215020e0f0d012d020304]⟩,⟨2,0x1937c8100def39,0x110101001112,[.raw 2 0x35ddf57 19 0xa3b0538042102180215020e1e030f0f012d02]⟩,⟨2,0xeff8c60d20f9e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x197d099cd4ec75,0x110101010021,[.raw 2 0x35dddfd 33 0x2ac3b4b3701e1344b3101962f0229032850211e201e1d7819058a170136020304]⟩,⟨2,0x406fba7f171db,0x110101011021,[.raw 2 0x35ddd7d 27 0x2d3b05372834052f01280c2102200e190217020d64035017013602]⟩,⟨2,0x35b6c64c54a0a,0x110101211001,[.raw 2 0x35ddd7d 23 0x53b0537052f372e022814210220161914033c13013602]⟩,⟨2,0x2c1038afaaa86c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x77232bc846f68,0x1001010100120,[.raw 2 0x1f777df 27 0x136022d3b05372834052f01280c2102200e190217020d64035017]⟩,⟨2,0x5286452fbe3c,0x1001010101120,[.raw 2 0x1f7775f 33 0x13602030402ac3b4b3701e1344b3101962f0229032850211e201e1d7819058a17]⟩,⟨2,0x38a794f0cd93a,0x1001010111002,[.raw 2 0x1f7757f 19 0x12d0203040a3b0538042102180215020e0f0d]⟩,⟨2,0x7a6b68ae689b8,0x1211001010011,[.raw 2 0x1d7ddf5 14 0x13a0136012f0601380207020306]⟩,⟨2,0x26743097959e4c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x3391de84265792,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1b37c63384888,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x2019adfd70f96,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x198735e8e7dee,0x1001010210011,[.raw 2 0x1f77df5 19 0x1e391e341e2d01290a1a0c19550d012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7753.length) := [(0x1a66462c08a6cc,3,14),(0x1ef40a6b376274,3,21),(0xc303af7197e84c,3,22),(0x197322a83788354,3,26),(0xa33d369530b838,3,32),(0x1f493d0f1ee39cc,3,33),(0x3e33076b427898,3,38),(0x2566c1b63beb534,3,48),(0xe036e7798b0ac4,6,20),(0x18b7f1788e6b350,6,29),(0x488dfc9510028,6,39),(0x122832e2a4ffb9c,10,31),(0x3aa36b4bc9812,10,39),(0x1024b884b550ae2,10,59),(0xfb308a4aee4570,12,26),(0xaa35e2cea90272,12,53),(0x1c842dbdf39548,13,24),(0x6850c3d224c76a,13,47),(0x5b86e88272624c,13,58),(0x1a56297cf3280c,14,14),(0x8040c31984878,14,24),(0x5484e1dfcb3a4,14,31),(0x380c8f5811b38,14,39),(0x329d11113d284e,14,49),(0x942897a047843a,14,59),(0x8eb26bfd26b7e,18,52),(0x39d37c10361570,21,36),(0x14100cbe669bdc,21,49),(0x10723e4bf7c0fc,22,24),(0x351fe6fb665de4,22,32),(0x47d6ab6f27e64a,22,48),(0x444377f26bfe44,22,54),(0x371154e235cf94,23,47),(0x5cc5a8bc36d8c,24,38),(0x3909b75b95164,24,39),(0x1c0d4e377ca62,24,40),(0x377944ed619bfc,24,47),(0x253c7da3162e2,24,48),(0x3fb5f789c33928,24,51),(0xb41841730e968e,24,59),(0x7e480765735c4,25,25),(0x316587d64a7618,25,32),(0x705031ce2da80,25,47),(0x4b961550d65956,25,55),(0x2774d7260d773c,25,56),(0x88bd6970bd4cbc,25,58),(0x271b2c5f1cee2c,26,56),(0x9205d8aa29160,29,58),(0x18ea696b7f3bea,31,47),(0x1d21332bde1f38,31,48),(0x3a25d0b8ebccb0,32,32),(0x1f0aeda84fcb8,32,33),(0x55aa9b5270c734,32,36),(0xa78a9ce9824f2,32,50),(0x3c58a5adb4da74,32,52),(0xa388d125bc6e8e,32,56),(0xd6a5ccb84e2af8,32,59),(0x1275a9c75ef94,33,36),(0xbe63144ec08166,33,56),(0x8548b880760262,33,59),(0x268fb9910c5a2,39,55),(0x31136635adeff,40,55),(0x476ad1d6878aa7,43,47),(0x6bebdb41eaeca9,47,58),(0x5ee74596369512,52,52),(0x19d464198a1545,52,56),(0x1755f2d59eca25,52,58),(0x9b26b36dc03ac2,52,59),(0x79c29f6f526b92,53,54),(0xb82cf7f83e4678,54,54),(0xb77cb37066cd,54,56),(0x4fb71c02c4c24e,55,56),(0x4864c26d3aec6,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7753

namespace W113Vega13.C00.N7756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4046a,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,6574,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,65118,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,69568,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x20871,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2737f,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020a35052f0a24021904150212020e0f0f]⟩,⟨2,30279,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,5151,0x1011011200011,[.raw 2 0x1d75ff5 19 0xa35052f0a24021904150212020e0f0f012b02]⟩,⟨2,17607,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020134020604]⟩,⟨2,46143,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1c396,0x21010101110,[.raw 2 0x3f77757 8 0x135020204012f02]⟩,⟨2,86808,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7756.length) := [(9269,0,0),(18288,0,1),(18318,0,2),(18474,0,3),(18418,0,4),(18572,0,5),(18816,0,6),(18612,0,7),(18732,0,8),(18495,0,9),(18432,0,10),(18456,0,11),(18305,0,12),(9322,1,1),(18390,1,2),(18270,1,3),(18824,1,4),(18966,1,5),(18648,1,6),(18100,1,7),(18348,1,8),(18773,1,9),(18206,1,10),(18578,1,11),(18291,1,12),(9065,2,2),(18273,2,3),(18876,2,4),(19109,2,5),(18873,2,6),(18164,2,7),(18453,2,8),(18749,2,9),(18090,2,10),(18460,2,11),(18103,2,12),(17795,2,39),(0x5aa20,2,46),(0x282c74,2,53),(0x3c8e85,3,3),(18458,3,4),(18661,3,5),(18783,3,6),(18637,3,7),(18684,3,8),(18569,3,9),(18334,3,10),(18426,3,11),(0x4002c0,3,12),(0x4bda9,3,14),(0xc9291,3,24),(0x49fde6,3,46),(0x1e4201,3,47),(0x14251a,3,48),(0x108025,3,51),(0x2c1f96,3,55),(9292,4,4),(18433,4,5),(18296,4,6),(18232,4,7),(18349,4,8),(18541,4,9),(18556,4,10),(18718,4,11),(18561,4,12),(9083,5,5),(17845,5,6),(18461,5,7),(18185,5,8),(18255,5,9),(18966,5,10),(18612,5,11),(19072,5,12),(8968,6,6),(18873,6,7),(18429,6,8),(18158,6,9),(19060,6,10),(18462,6,11),(0x283d62,6,12),(0x97e91,6,29),(0x19e8af,6,53),(9461,7,7),(18867,7,8),(18483,7,9),(18476,7,10),(18348,7,11),(18363,7,12),(9317,8,8),(18352,8,9),(18694,8,10),(18389,8,11),(18682,8,12),(9249,9,9),(18731,9,10),(18642,9,11),(18848,9,12),(9042,10,10),(18392,10,11),(18013,10,12),(9276,11,11),(18497,11,12),(8956,12,12),(0xc9956,12,25),(0x24cb4,12,48),(0x28b509,12,55),(0x2396b,14,36),(0x1a8fc,14,49),(0x4cd06,14,52),(0x63067,14,54),(0x244ea,17,43),(1858,17,48),(32441,17,49),(0x3f762,18,55),(43753,19,55),(47947,20,55),(0x6e651,22,36),(9397,22,39),(0x18923,22,48),(28916,22,49),(86790,22,51),(71503,23,53),(0x52e8d,24,35),(34883,24,39),(0x3d7f2,24,46),(0x33df2,24,47),(18933,24,51),(0x30d72,24,53),(0xb95f6,24,54),(19148,25,25),(57200,25,29),(0x44315,25,47),(11940,25,50),(0x70793,25,53),(0x1894c,27,53),(93,29,29),(76441,29,44),(0x7e3f4,29,55),(0x1ba7d,32,53),(0x6bb28,35,36),(0x2ae8a,35,43),(0x16162f,36,50),(0x5563b6,36,55),(65092,39,54),(25969,39,55),(0x9d663,43,43),(34895,43,46),(0x4879b,43,53),(50749,44,53),(0xb8393,45,53),(0x625e9,46,52),(0x67d60,46,54),(0x34b3a,46,55),(0x1db37,47,50),(0xb5d50,48,52),(0x55ff6,49,54),(0x6388f,50,51),(0x85df1,50,53),(0x697e8,51,55),(0xc36fd,53,53),(0xa9747,53,55),(0x112510,54,54),(0x5a9df,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(771,![17,-31,-19,14,-25,-20,17,40,27,-12,8,-14,-2]),(916,![12,-4,17,-3,-12,37,1,-10,-4,-40,8,-25,-3]),(334,![11,19,32,15,-10,-37,-40,11,-11,-19,33,4,38]),(711,![5,-12,-40,3,40,4,-10,-5,-8,-11,15,-13,23])]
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
theorem conclusion : AffineWireTree.Solves t7756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7756

namespace W113Vega13.C00.N7758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,20615,0x100101211100,[.raw 2 0x37ddd5f 32 0x12b02060401b43778353c341e3301962f1e2e3c2d0129161630150c1402c517]⟩,⟨2,0x45844,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,57528,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x20a8c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x2c205,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380137012c06]⟩,⟨2,34241,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,78239,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380137012b06012c02]⟩,⟨2,0x28077,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380137012c06012b02]⟩,⟨2,19710,0x1011010200011,[.raw 2 0x1d77ff5 32 0x1b43778353c341e3301962f1e2e3c2d0129161630150c1402c517012b020604]⟩,⟨2,26456,0x21010101110,[.raw 2 0x3f77757 8 0x135020204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7758.length) := [(1725,0,0),(3501,0,1),(3490,0,2),(4089,0,3),(3587,0,4),(3918,0,5),(4581,0,6),(3722,0,7),(4972,0,8),(3811,0,9),(4079,0,10),(3685,0,11),(2876,0,12),(1252,1,1),(4075,1,2),(3834,1,3),(3320,1,4),(5491,1,5),(3180,1,6),(3995,1,7),(3541,1,8),(2860,1,9),(3398,1,10),(3686,1,11),(4169,1,12),(60188,1,56),(1559,2,2),(2350,2,3),(4973,2,4),(3787,2,5),(3408,2,6),(3951,2,7),(2733,2,8),(5566,2,9),(3208,2,10),(3754,2,11),(5255,2,12),(39456,2,39),(0x4f544a,2,55),(0x158555,2,56),(2436,3,3),(4497,3,4),(3719,3,5),(5444,3,6),(3175,3,7),(4887,3,8),(3767,3,9),(4422,3,10),(3458,3,11),(2791,3,12),(0x16c2b7,3,24),(33131,3,26),(0x14dc54,3,35),(0xd1e35,3,43),(0x81a0b,3,45),(0x30e2fa,3,46),(0x2093ff,3,48),(0x405b4,3,52),(0x168455,3,56),(1641,4,4),(5216,4,5),(3454,4,6),(3385,4,7),(4092,4,8),(2074,4,9),(3514,4,10),(3798,4,11),(2883,4,12),(1407,5,5),(3934,5,6),(3450,5,7),(2839,5,8),(5070,5,9),(3746,5,10),(3844,5,11),(4722,5,12),(2173,6,6),(3960,6,7),(4062,6,8),(2761,6,9),(4494,6,10),(3724,6,11),(3938,6,12),(0x9152e,6,24),(0x1ceac8,6,29),(0x21d48e,6,46),(0xdcbb6,6,47),(0x165e28,6,50),(0x121552,6,53),(0x210d62,6,55),(0x1f8979,6,56),(1942,7,7),(4551,7,8),(4184,7,9),(3886,7,10),(4006,7,11),(2976,7,12),(24477,7,53),(1656,8,8),(3965,8,9),(4643,8,10),(3778,8,11),(5293,8,12),(1058,9,9),(3410,9,10),(4097,9,11),(3212,9,12),(0x643b1,9,36),(26831,9,39),(2167,10,10),(3748,10,11),(3202,10,12),(1932,11,11),(4054,11,12),(505,12,12),(90464,12,48),(0x114868,12,53),(0x95647,14,36),(65705,22,36),(2031,22,39),(0x1c47d,22,49),(80466,22,52),(0x489f7,23,53),(17913,24,29),(44795,24,35),(6671,24,39),(0xd795c,24,46),(0x84771,24,47),(0x742a7,24,53),(0x87aec,24,54),(0x3096e,25,53),(25762,29,29),(0x1b7ed,29,32),(0x416e3,29,48),(34116,29,49),(0x56600,31,56),(0x35298,32,55),(0x9e8e4,33,46),(0x1d7c3,33,55),(0x27d29,33,56),(0x106765,35,52),(0x94a66,35,53),(0x6028b,36,53),(0x1488af,36,56),(13672,38,53),(0xa1f94,43,56),(0x3efd9,45,47),(0x1e481,45,53),(0x1963d2,45,55),(0x40757,46,48),(0x58dbc,46,52),(0x5f8bb,47,48),(0x1badec,48,53),(0x1150ca,48,54),(0x6b8d2,48,56),(0xcb84e,50,52),(0x65d98,51,54),(0x2d363,53,53),(0x2bbbb,53,56),(0xcd8d5,54,56),(0x700cf,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1411,![4,1,11,-1,-40,-27,23,19,21,22,5,4,-4]),(1362,![17,26,-27,3,32,-40,4,3,-20,34,14,2,33]),(332,![5,16,-15,-23,9,-15,-5,-17,17,-10,28,7,-40]),(57,![29,-15,-16,1,-28,-40,-8,32,16,-2,28,11,2]),(1038,![7,-34,-40,1,7,29,5,-13,17,-18,7,-3,-23]),(2575,![2,18,20,-1,-12,-6,2,-12,18,-13,2,7,-40]),(0x24550,![2,2,0,0,-2,-4,1,2,0,1,1,1,0]),(2937,![20,20,2,-3,-18,-40,7,15,1,14,14,10,0]),(290,![27,-22,16,28,-24,5,-29,21,-22,-40,10,6,29]),(1080,![25,-7,-40,-11,26,-1,-5,10,-24,18,-10,-9,26]),(885,![16,-9,-32,40,8,-3,30,-9,19,-17,21,-7,-14])]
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
theorem conclusion : AffineWireTree.Solves t7758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7758

namespace W113Vega13.C00.N7761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26508192afd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c1adbbf61ae,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x94465848a2,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x3b4a97a8db4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x1451d49b9e40,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x393721b8d12,0x1210111100,[.raw 2 0x3f7755f 19 0x538052c0221022006180a0b013a0138012f06]⟩,⟨2,0x3f8cde96514,0x1011010200011,[.raw 2 0x1d77ff5 32 0x1b43778353c341e3301962f1e2e3c2d0129161630150c1402c517012b020604]⟩,⟨2,0x17528c97d074,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020137020204]⟩,⟨2,0x546f805fd4,0x1011011200011,[.raw 2 0x1d75ff5 26 0x4b3a3239193832374b35192f022903281e195015029315012b02]⟩,⟨2,0x13efad48811c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7761.length) := [(0xb1bd681cf0c,3,22),(0x56cc933402f4,3,47),(0x6fd8daf0a9ba,3,52),(0xc46c8ab0e79c,6,29),(0x26e5d9e1293c,6,32),(0x1ee31309b50e,6,46),(0x12b2b38a83a06,6,54),(0x45810f6900c,13,13),(0x6c0ec80263c,13,29),(0x15ad0a5e494,13,53),(0xd259ea3446a,13,58),(0x164c82a14804,14,14),(0x205293a2a25a,14,24),(0x4ca765376f1e,14,51),(0xc1f0fb888714,14,56),(0x49fedf00e9fc,14,57),(0xe70391bf6b76,14,58),(0x222131c2a640,17,25),(0x259770f484e,17,45),(0x9ae5f567d06,18,24),(0x2b2552157e06,18,52),(0xd0e10db0ba2,20,57),(0xedf941a8af6,21,48),(0x21b92e1f253a,21,49),(0x135ae5d88896,22,24),(0xc7efe28afbc,22,48),(0x9c66ec42cb2,22,57),(0x1188b881febe,22,58),(0x2ed72d656ca,24,31),(0x61f416d5246,24,39),(0x171047016f,24,40),(0x5620d6e3ba9b,24,44),(0x3dc7d11ce428,24,46),(0x89cee2498af,24,54),(0xbfab13e7d7d,24,56),(0x93a7bdc51022,24,57),(0x51e2d648861c,24,58),(0x3d08dcb6630,25,29),(0x2e00e7bad6b2,25,45),(0x5c0b3a5c41de,25,47),(0x774e261acc0,25,52),(0x4e7db9967604,25,53),(0x242f49532806,31,47),(0x22f0a13619ce,31,53),(0x7073c85768c,31,57),(0x3b78eaf2f50,32,32),(0x17c89762902c,32,36),(0xd7e529d8ec8,32,43),(0x48c1d0087778,32,46),(0x1cc69af1a7ac,32,50),(0x6b302a237de4,32,56),(0x5359ebfbe008,32,58),(0x13ca72f226,33,43),(0x24e15f4257c4,33,46),(0xecbc71c8b41c,35,35),(0x86660f13eaf6,35,45),(0x4a3db05140cc,36,53),(0xbea610a66b,38,57),(0x70a61ebf74,39,47),(0x47d72892aee,39,57),(0x5ff7c7e092f4,43,52),(0x5f330ca5633a,45,45),(0x38e35bf0a1d7,46,57),(0x10884179b9c5,47,56),(0x32bb1cc0705b,47,58),(0x19c5a98e9a7b,48,53),(0x3bc7dd6e9755,48,58),(0x11b5c4deb013e,51,57),(0x3fbb4eed5dc5,52,52),(0x3dc1ff5534d1,52,55),(0x6d5c5c103819,52,56),(0x5d302e595469,52,58),(0x35c57faa1d54,53,53),(0x286c978c8fe4,53,55),(0x1a9659e69d67,53,58),(0xe9fb654c2480,57,57),(0x1092c467089ed,57,58),(0x146fe976cd44,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7761

namespace W113Vega13.C00.N7763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f961,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,4427,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23a14,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,81823,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0202933901af3701af3501af2f04290b276e19281601b41505d513]⟩,⟨2,21868,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x1f064,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,92832,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,62624,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2b983,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020137020204]⟩,⟨2,74874,0x1001010100112,[.raw 2 0x1f777d7 8 0x137020204013902]⟩,⟨2,14641,0x110121001110,[.raw 2 0x35ddf57 10 0x1310206020306012d02]⟩,⟨2,419,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7763.length) := [(4098,0,0),(9559,0,1),(8498,0,2),(7696,0,3),(9428,0,4),(9319,0,5),(10125,0,6),(8668,0,7),(9306,0,8),(9403,0,9),(9051,0,10),(8620,0,11),(8864,0,12),(4417,1,1),(9419,1,2),(9043,1,3),(8577,1,4),(8768,1,5),(8514,1,6),(9275,1,7),(8769,1,8),(8760,1,9),(9084,1,10),(9041,1,11),(9169,1,12),(3793,2,2),(9116,2,3),(10004,2,4),(9015,2,5),(9015,2,6),(9321,2,7),(9022,2,8),(8579,2,9),(9698,2,10),(8523,2,11),(10683,2,12),(4563,3,3),(9226,3,4),(9399,3,5),(10099,3,6),(8485,3,7),(9832,3,8),(9211,3,9),(9056,3,10),(8879,3,11),(0x213b1d,3,12),(48046,3,38),(0x95891,3,45),(0x4b0f5c,3,47),(0x25cca0,3,48),(0x40f59e,3,52),(0x138fb6,3,53),(0x29abfd,3,57),(0x1370eb,3,59),(4103,4,4),(8812,4,5),(8873,4,6),(9118,4,7),(9105,4,8),(8713,4,9),(9085,4,10),(9088,4,11),(8674,4,12),(4516,5,5),(8602,5,6),(9108,5,7),(8754,5,8),(9047,5,9),(8893,5,10),(9116,5,11),(8748,5,12),(0x823a9,6,6),(9333,6,7),(8402,6,8),(8633,6,9),(8844,6,10),(9451,6,11),(9063,6,12),(0xb7736,6,24),(0x110bdc,6,29),(0x2e878,6,52),(76314,6,53),(4278,7,7),(9109,7,8),(9494,7,9),(8364,7,10),(9271,7,11),(8406,7,12),(0xcfb1b,7,53),(4445,8,8),(8683,8,9),(8996,8,10),(9259,8,11),(9327,8,12),(4352,9,9),(9603,9,10),(8690,9,11),(9282,9,12),(3902,10,10),(9793,10,11),(8004,10,12),(4219,11,11),(9619,11,12),(4211,12,12),(0x20cd4,12,48),(0x1cd1f6,12,51),(81732,13,47),(18807,14,14),(49194,14,36),(0x548b9,14,49),(0x6abfe,14,54),(26198,14,55),(76773,14,56),(78178,17,32),(0x294c4,17,35),(0x1fe9d,17,43),(0x2b5db,17,52),(9484,21,39),(3925,22,39),(31179,23,53),(0xcbe65,24,35),(0x728f5,24,36),(31140,24,39),(0x1fb6a,24,47),(0x1d8b0,24,52),(0x21496,24,54),(47078,24,56),(0x83a1a,24,57),(0x193eb,25,29),(0x702cb,25,47),(0x41903,29,47),(13945,29,48),(0x24204,29,49),(0x2af62,29,57),(0x3a729,32,36),(35745,32,43),(18401,33,39),(0x1ae5ec,36,46),(0x13795f,36,47),(0x83dab,36,52),(0x55608,36,53),(0x37276,36,57),(4645,39,47),(1697,39,53),(20912,39,57),(18348,39,59),(88832,43,46),(0x521ea,43,52),(0x219de,47,49),(0x662bf,49,53),(0x6d7ea,49,54),(0x66a35,49,57),(0x14e8e8,52,56),(0x79799,53,55),(68436,53,56),(0x28511,53,59),(0xa5410,55,58),(0x25eea6,55,59),(0x58170,56,58),(0x1e1fe,56,59),(0x4a130,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2280,![0,1,13,-5,12,40,-8,-19,-21,-31,-4,-11,0]),(13966,![0,2,-3,1,4,0,-2,-1,-1,2,-3,2,1]),(530,![1,-16,28,-10,-40,5,19,14,13,-15,34,-24,-5]),(327,![36,-16,-4,32,-12,-11,-40,21,-20,-18,11,4,16]),(72,![13,-6,40,3,-16,-6,-10,-12,-1,10,-29,21,-32]),(1287,![24,6,-19,-40,-12,7,-6,12,-24,17,-1,-9,-16]),(1559,![3,21,26,-30,1,-18,-9,2,2,-8,-8,5,40])]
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
theorem conclusion : AffineWireTree.Solves t7763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7763

namespace W113Vega13.C00.N7764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25868f79fee,0x100101211100,[.raw 2 0x37ddd5f 30 0x12b0206043c3b3c373c353c2f3c2d01293c231616181518140c0d01eb17]⟩,⟨2,0x9cda67d4ada,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x430578977eb,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x1fa32bf920d,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x75fb18092e4,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0xaa49aa95f2,0x110101021110,[.raw 2 0x35ddf57 8 0x134020604012d02]⟩,⟨2,0x75fb18092e4,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020137020204]⟩,⟨2,0x750930b0282,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd0d6d4428c,0x1011010200011,[.raw 2 0x1d77ff5 30 0x3c3b3c373c353c2f3c2d01293c231616181518140c0d01eb17012b020604]⟩,⟨2,0x2b54c1f22c2,0x110201000011,[.raw 2 0x35fdff5 24 0x13b020604012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7764.length) := [(0x8f914de4016,3,13),(0x773047312678,3,14),(0x2489bd41ed74,3,24),(0x1bcfbc5f08be,3,32),(0x419877a212e,3,38),(0x2997185e8949,3,47),(0xb7b357c8d959,3,52),(0xe9ef30191e64,3,57),(0x57a90ee5c72a,6,14),(0x1113efae306c,6,20),(0x42cfc5ffd656,6,29),(0x17c87b51e8ba,6,33),(0x885b1520a23,6,38),(0x134a5569ff07,6,47),(0x906299b6805,6,52),(0xe84cff11c3a,6,57),(0x8db191d4f9c4,6,59),(0x531226d6688,12,13),(0xcf2f417c91c,12,24),(0x1973ddecae7c,12,26),(0xe2d777abf4,12,32),(0x48c01ff6a24,13,13),(0x10e5088525c,13,25),(0x281bacf4e94,13,29),(0x1fd560fb7ca,13,57),(0xdf070ec2ca4,14,14),(0x15146538aac8,14,24),(0x4c94598baf8,14,49),(0x4c3428e01f98,14,59),(0x979ef89d64,17,24),(0x82f89f851b0,17,25),(0x63352b5085c,17,52),(0x419877a212e,17,58),(0x68b9a433524,21,36),(0x1fd9045d6bd,21,48),(0x5d52c99312e,21,49),(0x79600dfb59a,21,53),(0x5c97643b913,22,48),(0x1f0e512518,24,24),(0xd2723e3d40,24,38),(0x16e69743f12,24,39),(0xae60e9f908a,24,46),(0xc8f44e2ad76,24,53),(0x2e750901890a,24,57),(0x217143c47496,24,59),(0xe028000db2a,25,47),(0x20c97063bbe,25,52),(0x5c000b1ee1c,25,53),(0xd3724fb91f0,25,58),(0x11debd1813e,31,47),(0x28f916b53aa,31,53),(0x23d454f8e8,32,33),(0x30003be7b60,32,36),(0x13eb5e9a880c,32,43),(0x20ac8a88a66,32,46),(0x2fb0f4cc72a,32,50),(0x1a50fbe3b1e0,32,54),(0x7f3d6aff43e,32,59),(0x13d7b9abb68,33,36),(0x2fc314f964,33,39),(0x1810894fe96,33,53),(0x3dce439a54a8,35,35),(0x25d57710cb2a,36,47),(0x41e764260362,36,53),(0x9e6bd86292,39,52),(0x1c920f0154b,39,57),(0x23116cf91dc0,43,52),(0x1b774ef67ea4,47,49),(0x4591653d8d8,47,53),(0x6d9845fe79,47,59),(0x14120d1ca76d,48,53),(0x4ff569e1100,49,57),(0x1ff78de91caa,52,55),(0xd6e586be288,52,56),(0x40f8c27c3c4b,52,59),(0x12620cde74f4,53,53),(0x154110c179ea,57,57),(0x6cc0c89b97e0,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8aa399b5000,![2,-2,-4,0,1,2,-1,0,-1,0,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t7764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7764

namespace W113Vega13.C00.N7766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x273c2f41f5940,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x4895ed93f2a40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x230adc4d9570,0x100101211100,[.raw 2 0x37ddd5f 19 0x12b0206041e391e381e353c2f01291616550d]⟩,⟨2,0x3679775ce71a6,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x1bed411301356,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x356353922f244,0x1001010100120,[.raw 2 0x1f777df 14 0x1390201380134012f020602030a]⟩,⟨2,0x137158fb30268,0x1001010101120,[.raw 2 0x1f7775f 14 0x13902030401380134012f020608]⟩,⟨2,0x14b088e1c9bd8,0x110101011021,[.raw 2 0x35ddd7d 14 0x1380134012f020602030a013902]⟩,⟨2,0x1706e9f9d44d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x261f73c0a0fb0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0xae8660ed2b6c,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0xf224c88eb2f8,0x110101211001,[.raw 2 0x35ddd7d 29 0xa3805350a2f282e02280a241423162104200e19021702124119013902]⟩,⟨2,0x9621dbecf414,0x1011010200011,[.raw 2 0x1d77ff5 19 0x1e391e381e353c2f01291616550d012b020604]⟩,⟨2,0x95eac94bd060,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7766.length) := [(0x3834687cb6c794,3,3),(0x137c62c712631c,3,14),(0x17248a561bd714,3,15),(0x924e55848d2ec,3,31),(0x117ea97572136,3,38),(0x509964979a0e,3,39),(0x36cd2302d73754,3,52),(0x3628e15680f6b0,3,58),(0x26448cef1029f8,6,24),(0x2191baa71a47c,6,46),(0x1137d4a6e9e148,6,50),(0x11449f6c04ece4,6,56),(0x10cb93dc77a2bc,12,58),(0x935a860c7a5e6,13,47),(0x12abb758b1888,14,14),(0x4014e6996e7c0,14,31),(0x5961cd2ef8f8,14,39),(0x5d8abcfdc22e8,14,47),(0x1a85f96ca4690,14,53),(0x1492387d8797c,14,55),(0x274ca1e692cc8,17,25),(0x6ce53cc61838,17,29),(0x39ddf9924af94,17,43),(0xbd8aef31eda8,17,47),(0x49177253dde84,21,46),(0x581d9d27d6c88,21,57),(0xa2fb7a6222490,22,36),(0x2311e5c6ed6bc,22,48),(0x7bfd0707e5646,23,47),(0x95b57c5b689d4,23,53),(0xc25c7fd8635e8,24,36),(0x7aa2d1bbb788,24,39),(0x8abc4b8e12d38,24,46),(0x51b81576291d6,24,47),(0x51ec5e97724b4,24,49),(0x25d90e8bff224,24,54),(0x2e5f1eaaf0ac,25,25),(0x62212834a84be,25,47),(0x46d48cb149e40,25,53),(0x22a2009944f30,25,57),(0x8d611f986b570,26,47),(0x4c81efa07778c,27,47),(0x40220eda49c0,29,39),(0xaef2f64ad90c,29,44),(0x19fd26e7db5cc,29,47),(0x1b435cb6dd024,31,46),(0x29704a9ec3d0c,31,54),(0x12a7b0c63db94,32,32),(0x16e921a8fe49e8,32,36),(0x8c2e480d608,32,43),(0x4d91891567b10,32,46),(0x35c16cb316848,32,57),(0x50c12fbb87ad0,33,36),(0x32efa75ca34,33,47),(0x37c7235a287b8,33,57),(0x1d39134bc29d90,35,35),(0x6ebdf453cde0,35,57),(0xc53b1d491434,35,58),(0x101d978bff8598,36,46),(0x1f145c1bfde8,38,50),(0x4e76ca720710,39,54),(0xb3fdb66967e22,43,50),(0x27463f1528b3c6,43,58),(0x42498984b1861,44,47),(0xd8a62f583f2ee,44,53),(0x379fbdc848708,45,53),(0xab904bbbee5d7,46,46),(0x38cedabb2b9ba,46,54),(0x1015d7f1ad3b50,47,58),(0xf1018adc0177a,48,57),(0x2a898bbd6175e,49,50),(0xed3211e36b8b8,49,54),(0x18b7146a5e2a6,50,56),(0x5e9ea45dfdd5a,52,52),(0x243f952c69f9d6,53,58),(0x46fa3c87954a34,55,58),(0x4e8b1c058f831,56,56),(0x101048727eff0b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7766

namespace W113Vega13.C00.N7767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x59a3fd44737cd0,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x90a5190b1b954,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x773228efdfcc28,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x283ea7fd28ad00,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x118554b1dda30,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0xdf4e00c5d20c,0x1011010200011,[.raw 2 0x1d77ff5 19 0x1e391e381e353c2f01291616550d012b020604]⟩,⟨2,0x28b2d388ba6008,0x1211010000011,[.raw 2 0x1d77ff5 10 0x133020c04012b020604]⟩,⟨2,0x527b35d5a518b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd18636e72e10,0x1001010101120,[.raw 2 0x1f7775f 23 0x139020304053a053505310a2f052b0421021d04191411]⟩,⟨2,0x5abc528f915700,0x110101011021,[.raw 2 0x35ddd7d 25 0xa3a05350534052f052b042102190217020d14031415013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7767.length) := [(0x1baf8049cafb554,2,57),(0x85fa9aa5f704ae8,3,3),(0x269bea94db68fc0,3,14),(0x169d6f1beee3698,3,22),(0x21439dd41f6584c,3,24),(0x68fb465dd281d0,3,29),(0x51ad589c792fb8,3,32),(0x2e70d51411ceb78,3,33),(0x31172ff5fac9dc,3,38),(0x94a57f94b70237c,3,45),(0x21865b706e93878,3,47),(0xb6c10245eef5574,3,52),(0x3ea63c2fc3bcca,3,53),(0x20ce5f38da048b0,6,22),(0x3f7c4ffa56aae54,6,24),(0x14b2750ffc80028,6,29),(0x47bee3e47daff4,6,45),(0x19976ce6e691fb0,6,50),(0x21bfe93c305acda,6,53),(0xe28909e00f7fc,12,24),(0x1cdeb076f914c,12,52),(0x20986ab6a541a8,13,29),(0x9098f32f487154,13,45),(0x4059d1fbc90f74,13,47),(0x35fb2a41e43738,14,14),(0x5ec1958c011034,14,24),(0x50d9127b582318,14,31),(0x1170a99e4b17c4,14,48),(0xcd4fcb4ddce660,14,57),(0x1aec2d2fd2c24a8,14,58),(0x1d4542e9e745f8,17,25),(0x229e8e9401534,21,24),(0x411ae3d671b4,22,38),(0xd21cde248f4c14,22,48),(0x5ce543e221dac8,22,49),(0xb57394250ca0ac,23,47),(0x487dd0e80a3c76,23,53),(0x26fa543ac4c034,24,31),(0x1fbc19a96a0b316,24,46),(0x28a07a771e6ada,24,48),(0xbcaa4dab72762,24,57),(0x189c57e93a9a080,24,58),(0x24b4457b284508,25,29),(0x103bc86f85b7b70,25,45),(0x34c16b3506a2fc,25,47),(0x6a119d0993af40,25,52),(0xd5887862fc12e4,31,47),(0xc3fa84149af068,31,53),(0x2bc03321ef4a58,32,32),(0x114249a141496b8,32,36),(0x81819956181990,32,43),(0x189ad73a3b1770,32,45),(0x6722098450fd7c,32,53),(0x58789c96c827fc,32,56),(0x1e19babded15c50,32,58),(0x114249a141496b8,33,36),(0xd637999bc4820,33,38),(0x128c022940458,33,39),(0x17b2282902fe23c,33,43),(0x1543721febeb5c,33,47),(0x2b3c62b2b31f218,33,58),(0x6fc5f6d8c2da30,35,52),(0x25e5e49c227d934,36,53),(0x8e4de1667494,40,53),(0x999980a05505d8,43,47),(0x16d3a6e3b14198,43,53),(0xa344db51f16e30,44,47),(0x15f57a6e5a5ec1a,45,52),(0x15519cb766b6271,45,53),(0x8ffa97949b0b84,46,53),(0x1034c421d211664,47,48),(0x76fbbec171ec36,53,56),(0x1b816449eb7581,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a00a2391192d8,![1,-1,2,0,0,4,0,-3,-1,-3,-1,0,-2]),(0x220ca7b6ffa0,![17,-13,-28,0,31,-13,19,26,-9,26,-14,-6,-40]),(0x11a02e3a5a478,![6,38,5,0,-25,-13,31,-15,-13,-15,21,19,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7767

namespace W113Vega13.C00.N7770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4732469b7e5deb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x945f956110f7a4,0x110021000111,[.raw 2 0x35fdfd5 23 0x1300206040f3605310a24021d02180217021402121411]⟩,⟨2,0x380b4a33fe6d76a,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x14c7c9cc1df7778,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020a35052f0a24021904150212020e0f0f]⟩,⟨2,0x12ed859d788e562,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf3605310a24021d021802170214021214110130020604]⟩,⟨2,0x1159aca4790f0a2,0x1001010121000,[.raw 2 0x1f7777f 29 0x13602053705340a320a310530052f0a2b0821021d04190415020e1e19]⟩,⟨2,0x21c999ba7c3c16e,0x110101002111,[.raw 2 0x35ddfd5 6 0x13802013602]⟩,⟨2,0x47a2d3ba0fade0,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1380136013206013002]⟩,⟨2,0x183dfafe379b3bc,0x110020000111,[.raw 2 0x35fffd5 31 0x1300204a63703f43632340229212703c2245a1d01dc196e1802de170adf15]⟩,⟨2,0x11aa5c15f61fa2a,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201380136013206]⟩,⟨2,0xf1cb02510ebdac,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,0xadb4c8b16dec16,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013702]⟩,⟨2,0xb37c24c37a5e2a,0x110101020101,[.raw 2 0x35ddfdd 12 0x13701320130060136020104]⟩,⟨2,0x5c197cbbc496ca,0x1021010100011,[.raw 2 0x1f777f5 12 0x13501320130020c08013702]⟩,⟨2,0x29418dbb7b1f960,0x21010101110,[.raw 2 0x3f77757 8 0x135020204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7770.length) := [(0x3f388d63b38b1fc,1,25),(0x3705239f9b5250e,2,39),(0xd98a4dd790f932,2,46),(0x5410a7cc2a04b34,3,31),(0x4a4ed010a8e4d596,3,47),(0x2fbd958babd3414,6,29),(0xfa852134ce4e170,12,14),(0x17be98868c2cb40c,12,33),(0x16a9ac37aee11a98,12,48),(0x1c9096704e3ed50,14,29),(0xd7e1e03cc6a24c,14,51),(0x47e3a28b7b24746,14,52),(0x20fe77110a4a898,17,29),(0x352ad1ec80eaa44,17,46),(0xde73a0220eb16c,18,48),(0xc62fa86ca1d640,18,55),(0x8d7f7c104ca6ac,19,25),(0x237f78cccd93e58,20,36),(0x53e429f1019848,21,29),(0x569c6c11f2bc210,21,36),(0xa13645d07e056,21,39),(0x3735d606954587e,21,46),(0x416477e4d9c6936,21,53),(0x6b912448c7f41a6,22,43),(0x557d1a3131aba,22,54),(0x743d8a91314348c,23,36),(0xa1d814893dc3f0,23,47),(0x537c61e66324d9e,23,53),(0x4a1f09b16e172ae,23,54),(0x84563900ea359e,24,39),(0x4d69d30f4068432,24,46),(0x29d4c0e7c58171a,24,47),(0x63f80d5ddf0d7fe,24,53),(0x783bd7485ef5028,24,54),(0x24fba71d61bd58c,25,29),(0xe77a5aa655138e,26,43),(0x428a284cacc73c4,26,46),(0x123813e460f63f4,26,51),(0x2466301de8c4eb2,26,53),(0xa6c9c75d77537c,27,29),(0x19a30e40ec02bbe,27,53),(0x2d337d8dcff8e22,28,53),(0x12a2ff48cd6f8c4,29,29),(0x2be2f92ab10dbc2,29,50),(0x5211df0f9828f7e,29,55),(0x2605a3e057415bc,31,47),(0x11000e716ddf964,31,53),(0x68e27b59a207f40,31,56),(0x62375983c077ede,32,50),(0x609d5426481bf88,32,53),(0x5bdc79a21be512c,33,54),(0x4155869d357b2ec,35,43),(0x31c19f01bce2f04,36,47),(0x31b4d032dd9434ac,36,50),(0x528643580ed023e8,36,55),(0x2739420f7d2a1a,39,49),(0x1a06e4917ff8eb,39,55),(0x4da52ca9160d91,39,56),(0x1bd5ea5343b93387,43,43),(0x91dbd423b8c90e5,43,53),(0x6d8d67b94b4e72,45,53),(0x159f461c13d98832,46,55),(0xef1e590472bc1cd,46,56),(0x3063f3739a34351,47,47),(0x18fd09907c6f1ee1,47,54),(0x668965aa82c48bf,47,55),(0x486d137b7ab39ed,48,51),(0x251155fff81dc39,48,52),(0x1ff4008b2e93ef4,48,54),(0xd1fbc37bf8a0f0e,48,56),(0x12068565e69d54b,51,51),(0x20b79d7b80ce5fb,51,54),(0xb0aa8fbfabad80d,51,55),(0x7feb1edc0dd5a4d,52,52),(0x41ae3860c73cfd2,53,53),(0x8a9712e4ad7a889,54,54),(0xde05178ae88d969,55,56)]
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
theorem conclusion : AffineWireTree.Solves t7770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7770

namespace W113Vega13.C00.N7771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33d00286e2fbe224,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7bc87f498f888794,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a81725b360f52f0,0x110020001111,[.raw 2 0x35fff55 29 0x130020304233814370f3201271e24021f021d041b0819021804172d17]⟩,⟨2,0x2bd0f5f44591bf1e,0x110101021101,[.raw 2 0x35ddf5d 10 0x1370200040138020104]⟩,⟨2,0xc5475cb8598115ae,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x6295f11253586cc2,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013802]⟩,⟨2,0xa657a48c304e509a,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x42963d7eb34bb586,0x110021000111,[.raw 2 0x35fdfd5 23 0x1300206040f3605310a24021d02180217021402121411]⟩,⟨2,0x3e04439e29657810,0x110021001111,[.raw 2 0x35fdf55 27 0x1300206020306143805320a310a24021d02180217021402121913]⟩,⟨2,0xb7cada19a4224a5e,0x1001010120011,[.raw 2 0x1f777f5 23 0x53805340533052d0a24021a0419021602131413013702]⟩,⟨2,0x7e71309d4a98e478,0x21010101110,[.raw 2 0x3f77757 8 0x135020204012f02]⟩,⟨2,0x16e66aa2878483de,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7771.length) := [(0x312d9e7ff1c3036d8,1,1),(0x26ca90e13a2f2c2f0,1,14),(0x1499f2a174734de98,1,17),(0xd4c72222a990fb34,1,26),(0xe3f43ef6ce85a890,2,12),(0x3e4e8bb6ae913eb34,2,29),(0xb823cdd36c462de8,2,39),(0x582f11968a8ad34c,3,40),(0x76e6843fe4cd316b8,3,46),(0x7e0f3c21fcc61a406,3,47),(0x108c042c3dc8e7450,3,53),(0x715d49fa01de51d86,3,55),(0x243c1a1728aeaadd28,3,56),(0x5a068dc0b048e67ec,6,29),(0x57ddcf27bf5390210,6,50),(0x1745f4e8930bb0ad0,12,14),(0x7405dde44de92530,12,22),(0x919bd761d40faeac,12,26),(0x5207eaf7c64302e54,12,33),(0x1a92308b53eee5e2,12,48),(0x6d5212fff025d0,14,14),(0x5f7e3a534b91f354,14,29),(0xccef81d5590d42fc,14,48),(0x555098439adc2bea,17,43),(0x271c32c03ba81b728,17,46),(0x4c78e8bbd1a65794,17,48),(0x51c20384d652beae,17,52),(0x84c05924cf188782,18,50),(0x7de406c78a2d7f16,20,53),(0xc476e453f3ac578,21,29),(0x4d077e1e15639010,21,46),(0x6229dc6d48433ca8,22,35),(0xc7e9b1c90c2a48a,22,39),(0xec6173e70b4c84c0,22,43),(0xfa42d588fc695da,22,46),(0x5cef7495b871dc8e,22,52),(0x50fee2b594507004,24,36),(0x62e1b66b547572a,24,39),(0xd683a19a6efdfc64,24,46),(0x15904c29a219ac28e,24,53),(0x8c881ce2f9618ace,24,54),(0x294a4dc883993b96,24,56),(0x81d8cc45eab06470,25,51),(0x14ed9bd1cb5ec1e,26,43),(0xa6ff24d256ebf4d0,26,46),(0xc79de9ee7f7074d0,26,52),(0xe395746957b98026,26,56),(0x312d05198e6d2328,29,29),(0xb4899ae79dc60000,29,33),(0xff4ecaa8e382594c,29,44),(0xab2e8e435bbe08a,29,48),(0x26950012321f9d84,31,36),(0x6d4d658bf0d38f6,31,39),(0x1b29287b9e8414054,31,47),(0x1dcec2cf35eb02d2e,31,53),(0x51b0517feec7d26c,31,55),(0x70caafb8be8f6774,32,46),(0x1183db01a66967314,33,46),(0x47e102c575888112,33,51),(0x2f5f26e2876b6132a,35,51),(0x126e057d0ebaab60,36,39),(0xf09f17b08b24d8182,36,50),(0x288d22ad6e0540238,36,53),(0xb4e8d534a0ce67c2a,36,55),(0x4396a5c273e76796,46,46),(0x1b741f6cb04742aff,46,50),(0x402513b2c0c14b147,46,53),(0x65f37e6a24a3f983a,46,55),(0x1efded2305982105,47,50),(0x904690c5fc22bcb5,48,51),(0x5fbba418b331231c9,50,53),(0x31e8828361df2cbbc,50,55),(0xe61d75ccb71ded957,50,56),(0x1bd1dc95f4e0ecfbf,51,53),(0xdc84eb756f167fbf,51,55),(0x3546faa185c2a5784,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a61f5936060d004,![3,-1,1,1,1,-3,-2,-1,-2,-2,3,2,4]),(0x9a12e5219e000418,![2,1,-1,0,-1,-2,4,-2,-1,2,2,2,-1]),(0x815e5b039e3bb17c,![1,3,1,-2,-2,-2,-1,4,-3,-1,0,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t7771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7771

namespace W113Vega13.C00.N7772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2dc3664bea195a6,0x1001010121000,[.raw 2 0x1f7777f 21 0x1360205340a3205310530042102200219020e0f11]⟩,⟨2,0x2b698454af3fee,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x34b6647bd86c578,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x195274bd81de5e8,0x110021000111,[.raw 2 0x35fdfd5 23 0x1300206040f3605310a24021d02180217021402121411]⟩,⟨2,0x23c4a405f32ff4e,0x110101020111,[.raw 2 0x35ddfd5 21 0x5340a3205310530042102200219020e0f11013602]⟩,⟨2,0x6c00ba42a8bef0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x281dbb9733b0d9c,0x1001010100021,[.raw 2 0x1f777fd 8 0x137020134020604]⟩,⟨2,0x6d2f672e390558,0x110121000111,[.raw 2 0x35ddfd5 30 0x14322d312330192f022a0a210e202a1f0a1b18190a18040e01a519013602]⟩,⟨2,0x7e177c99dacf08,0x1011010200011,[.raw 2 0x1d77ff5 32 0x1b43778353c341e3301962f1e2e3c2d0129161630150c1402c517012b020604]⟩,⟨2,0xe4b4a5cdc7244c,0x110020000111,[.raw 2 0x35fffd5 29 0x1300202de360b27042602de242821461d281946186e1703f40604f115]⟩,⟨2,0x33e9ae516fed58,0x1011011200011,[.raw 2 0x1d75ff5 33 0x1af3705d53505d52f04280b276e1f01dc192816039015281346120c8e17012b02]⟩,⟨2,0xd90eae16e2f688,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012c02]⟩,⟨2,0x99f0607dd9660a,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f020135020204]⟩,⟨2,0x1076a37c1bff5be,0x21010101110,[.raw 2 0x3f77757 8 0x135020204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7772.length) := [(0x10937feaf1a21dcc,2,29),(0x271cf64abb568ca,2,39),(0x3f5a3aeba900bfae,2,55),(0x752025b54c6415d8,3,6),(0x3f10e846171431c,3,25),(0x84e7e5f749f6a70,3,31),(0xd98b973edf4a7c,3,32),(0x39e29661f7fa224,3,33),(0xe2b2906b2fd9b3c,3,44),(0x34a8d3772cf34a40,3,47),(0x451c8ec4e0367e06,3,48),(0x1546f6b7da4fbf20,3,54),(0x5a5534da10c566,6,39),(0x42bae225f181f0,12,14),(0x2b9066d5aa65fc,12,21),(0x2d6d2e0e0d0cb8c,12,22),(0x2005d66134cd0564,12,33),(0x652102d3f82f08,12,48),(0x91c978919f1e50,14,14),(0x104951d4df57b48,14,29),(0x21ce8d7cc8dcec,14,39),(0x418f53eade556b6,14,47),(0x3e7d51ab041ca0e,14,49),(0x11c8489e86617b4,14,51),(0x4b8e1e350695e24,14,55),(0x165cdc6ed1ab54,17,29),(0xb5c4625572f660,17,33),(0x2b7b1a0fa5a8b4,17,35),(0x2771ac2b33de654,17,43),(0x9c0d3222ec23ba,17,48),(0x35f53b983821f2,20,47),(0x3f4a04f0bcbe9c,21,29),(0x1c1a3a2ef2991e,21,39),(0x5faf0de28359bd2,21,46),(0x2d482ae18f184f0,22,52),(0x2741e42fc4f083e,22,55),(0xb3e2205b3b9e64,23,53),(0x88e4b24014e3b7e,23,54),(0x2318f3fc28ab3dc,24,24),(0x54ad9670c89c30c,24,36),(0x40621bf69dd5c2,24,39),(0x6e0013cd6aaad20,24,46),(0x4899d29e40b61d2,24,47),(0xb8af39348e0a0,24,49),(0x219e9d1b98f513e,24,53),(0x137784c6105aa00,25,29),(0x34b081b25cbcbcc,25,46),(0x2eeabdc7e46619c,25,50),(0x1417bb2f733f0d2,27,46),(0x1ba6a04424e5338,29,29),(0xcf88b73ae642e,29,39),(0x864460b3671a0e,29,43),(0x203e8118ff29926,29,53),(0x11c73d1bed392a,29,55),(0x2a4f8e1a778a324,31,47),(0x7ff5a2636c85e84,31,53),(0x18d6f813049a8fe,32,46),(0x6b863b03e39d26,32,50),(0x11b3883f9477616,32,53),(0x7de8930d008c4e,33,52),(0x3dfc5ae9f66ce6,33,54),(0x917aa17da1dff94,35,55),(0x18b5693210ccd624,36,50),(0xafd335859951266,36,53),(0x4e07f980f02ccb6,36,54),(0x4c8f52c905d32,39,48),(0x145ebdc8fca534da,43,46),(0x16a7fd98d29a467,45,55),(0x2584b1a463fbf5f,46,48),(0x842bce62325c7d4,46,53),(0x9a006992702a9bb,47,47),(0x175fb06cc130552,48,55),(0x287fa9a0caccd78,50,50),(0x10b5aae54e0bb310,50,53),(0x44ef8663df229d6,52,52),(0x2874bb1bd0b72de,53,53),(0xcdcef5a3dc5cc98,54,54),(0x22e4ae1d69d1f65f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t7772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7772

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7772 : AffineWireTree.Solves t7772 goal := N7772.conclusion
theorem solve7771 : AffineWireTree.Solves t7771 goal := N7771.conclusion
theorem solve7770 : AffineWireTree.Solves t7770 goal := N7770.conclusion
theorem solve7769 : AffineWireTree.Solves t7769 goal := AffineWireTree.combine t7769 l7769 goal solve7770 solve7771
theorem solve7768 : AffineWireTree.Solves t7768 goal := AffineWireTree.combine t7768 l7768 goal solve7769 solve7772
theorem solve7767 : AffineWireTree.Solves t7767 goal := N7767.conclusion
theorem solve7766 : AffineWireTree.Solves t7766 goal := N7766.conclusion
theorem solve7765 : AffineWireTree.Solves t7765 goal := AffineWireTree.combine t7765 l7765 goal solve7766 solve7767
theorem solve7764 : AffineWireTree.Solves t7764 goal := N7764.conclusion
theorem solve7763 : AffineWireTree.Solves t7763 goal := N7763.conclusion
theorem solve7762 : AffineWireTree.Solves t7762 goal := AffineWireTree.combine t7762 l7762 goal solve7763 solve7764
theorem solve7761 : AffineWireTree.Solves t7761 goal := N7761.conclusion
theorem solve7760 : AffineWireTree.Solves t7760 goal := AffineWireTree.combine t7760 l7760 goal solve7761 solve7762
theorem solve7759 : AffineWireTree.Solves t7759 goal := AffineWireTree.combine t7759 l7759 goal solve7760 solve7765
theorem solve7758 : AffineWireTree.Solves t7758 goal := N7758.conclusion
theorem solve7757 : AffineWireTree.Solves t7757 goal := AffineWireTree.combine t7757 l7757 goal solve7758 solve7759
theorem solve7756 : AffineWireTree.Solves t7756 goal := N7756.conclusion
theorem solve7755 : AffineWireTree.Solves t7755 goal := AffineWireTree.combine t7755 l7755 goal solve7756 solve7757
theorem solve7754 : AffineWireTree.Solves t7754 goal := AffineWireTree.combine t7754 l7754 goal solve7755 solve7768
theorem solve7753 : AffineWireTree.Solves t7753 goal := N7753.conclusion
theorem solve7752 : AffineWireTree.Solves t7752 goal := N7752.conclusion
theorem solve7751 : AffineWireTree.Solves t7751 goal := AffineWireTree.combine t7751 l7751 goal solve7752 solve7753
theorem solve7750 : AffineWireTree.Solves t7750 goal := N7750.conclusion
theorem solve7749 : AffineWireTree.Solves t7749 goal := AffineWireTree.combine t7749 l7749 goal solve7750 solve7751
theorem solve7748 : AffineWireTree.Solves t7748 goal := N7748.conclusion
theorem solve7747 : AffineWireTree.Solves t7747 goal := AffineWireTree.combine t7747 l7747 goal solve7748 solve7749
theorem solve7746 : AffineWireTree.Solves t7746 goal := N7746.conclusion
theorem solve7745 : AffineWireTree.Solves t7745 goal := N7745.conclusion
theorem solve7744 : AffineWireTree.Solves t7744 goal := AffineWireTree.combine t7744 l7744 goal solve7745 solve7746
theorem solve7743 : AffineWireTree.Solves t7743 goal := N7743.conclusion
theorem solve7742 : AffineWireTree.Solves t7742 goal := AffineWireTree.combine t7742 l7742 goal solve7743 solve7744
theorem solve7741 : AffineWireTree.Solves t7741 goal := N7741.conclusion
theorem solve7740 : AffineWireTree.Solves t7740 goal := AffineWireTree.combine t7740 l7740 goal solve7741 solve7742
theorem solve7739 : AffineWireTree.Solves t7739 goal := AffineWireTree.combine t7739 l7739 goal solve7740 solve7747
theorem solve7738 : AffineWireTree.Solves t7738 goal := N7738.conclusion
theorem solve7737 : AffineWireTree.Solves t7737 goal := N7737.conclusion
theorem solve7736 : AffineWireTree.Solves t7736 goal := AffineWireTree.combine t7736 l7736 goal solve7737 solve7738
theorem solve7735 : AffineWireTree.Solves t7735 goal := N7735.conclusion
theorem solve7734 : AffineWireTree.Solves t7734 goal := AffineWireTree.combine t7734 l7734 goal solve7735 solve7736
theorem solve7733 : AffineWireTree.Solves t7733 goal := N7733.conclusion
theorem solve7732 : AffineWireTree.Solves t7732 goal := AffineWireTree.combine t7732 l7732 goal solve7733 solve7734
theorem solve7731 : AffineWireTree.Solves t7731 goal := AffineWireTree.combine t7731 l7731 goal solve7732 solve7739
theorem solve7730 : AffineWireTree.Solves t7730 goal := N7730.conclusion
theorem solve7729 : AffineWireTree.Solves t7729 goal := N7729.conclusion
theorem solve7728 : AffineWireTree.Solves t7728 goal := AffineWireTree.combine t7728 l7728 goal solve7729 solve7730
theorem solve7727 : AffineWireTree.Solves t7727 goal := N7727.conclusion
theorem solve7726 : AffineWireTree.Solves t7726 goal := N7726.conclusion
theorem solve7725 : AffineWireTree.Solves t7725 goal := AffineWireTree.combine t7725 l7725 goal solve7726 solve7727
theorem solve7724 : AffineWireTree.Solves t7724 goal := AffineWireTree.combine t7724 l7724 goal solve7725 solve7728
theorem solve7723 : AffineWireTree.Solves t7723 goal := N7723.conclusion
theorem solve7722 : AffineWireTree.Solves t7722 goal := AffineWireTree.combine t7722 l7722 goal solve7723 solve7724
theorem solve7721 : AffineWireTree.Solves t7721 goal := N7721.conclusion
theorem solve7720 : AffineWireTree.Solves t7720 goal := N7720.conclusion
theorem solve7719 : AffineWireTree.Solves t7719 goal := AffineWireTree.combine t7719 l7719 goal solve7720 solve7721
theorem solve7718 : AffineWireTree.Solves t7718 goal := AffineWireTree.combine t7718 l7718 goal solve7719 solve7722
theorem solve7717 : AffineWireTree.Solves t7717 goal := N7717.conclusion
theorem solve7716 : AffineWireTree.Solves t7716 goal := N7716.conclusion
theorem solve7715 : AffineWireTree.Solves t7715 goal := AffineWireTree.combine t7715 l7715 goal solve7716 solve7717
theorem solve7714 : AffineWireTree.Solves t7714 goal := AffineWireTree.combine t7714 l7714 goal solve7715 solve7718
theorem solve7713 : AffineWireTree.Solves t7713 goal := N7713.conclusion
theorem solve7712 : AffineWireTree.Solves t7712 goal := N7712.conclusion
theorem solve7711 : AffineWireTree.Solves t7711 goal := AffineWireTree.combine t7711 l7711 goal solve7712 solve7713
theorem solve7710 : AffineWireTree.Solves t7710 goal := AffineWireTree.combine t7710 l7710 goal solve7711 solve7714
theorem solve7709 : AffineWireTree.Solves t7709 goal := N7709.conclusion
theorem solve7708 : AffineWireTree.Solves t7708 goal := N7708.conclusion
theorem solve7707 : AffineWireTree.Solves t7707 goal := AffineWireTree.combine t7707 l7707 goal solve7708 solve7709
theorem solve7706 : AffineWireTree.Solves t7706 goal := AffineWireTree.combine t7706 l7706 goal solve7707 solve7710
theorem solve7705 : AffineWireTree.Solves t7705 goal := N7705.conclusion
theorem solve7704 : AffineWireTree.Solves t7704 goal := N7704.conclusion
theorem solve7703 : AffineWireTree.Solves t7703 goal := AffineWireTree.combine t7703 l7703 goal solve7704 solve7705
theorem solve7702 : AffineWireTree.Solves t7702 goal := N7702.conclusion
theorem solve7701 : AffineWireTree.Solves t7701 goal := AffineWireTree.combine t7701 l7701 goal solve7702 solve7703
theorem solve7700 : AffineWireTree.Solves t7700 goal := N7700.conclusion
theorem solve7699 : AffineWireTree.Solves t7699 goal := AffineWireTree.combine t7699 l7699 goal solve7700 solve7701
theorem solve7698 : AffineWireTree.Solves t7698 goal := N7698.conclusion
theorem solve7697 : AffineWireTree.Solves t7697 goal := N7697.conclusion
theorem solve7696 : AffineWireTree.Solves t7696 goal := N7696.conclusion
theorem solve7695 : AffineWireTree.Solves t7695 goal := AffineWireTree.combine t7695 l7695 goal solve7696 solve7697
theorem solve7694 : AffineWireTree.Solves t7694 goal := N7694.conclusion
theorem solve7693 : AffineWireTree.Solves t7693 goal := AffineWireTree.combine t7693 l7693 goal solve7694 solve7695
theorem solve7692 : AffineWireTree.Solves t7692 goal := N7692.conclusion
theorem solve7691 : AffineWireTree.Solves t7691 goal := AffineWireTree.combine t7691 l7691 goal solve7692 solve7693
theorem solve7690 : AffineWireTree.Solves t7690 goal := AffineWireTree.combine t7690 l7690 goal solve7691 solve7698
theorem solve7689 : AffineWireTree.Solves t7689 goal := AffineWireTree.combine t7689 l7689 goal solve7690 solve7699
theorem solve7688 : AffineWireTree.Solves t7688 goal := N7688.conclusion
theorem solve7687 : AffineWireTree.Solves t7687 goal := AffineWireTree.combine t7687 l7687 goal solve7688 solve7689
theorem solve7686 : AffineWireTree.Solves t7686 goal := AffineWireTree.combine t7686 l7686 goal solve7687 solve7706
theorem solve7685 : AffineWireTree.Solves t7685 goal := N7685.conclusion
theorem solve7684 : AffineWireTree.Solves t7684 goal := N7684.conclusion
theorem solve7683 : AffineWireTree.Solves t7683 goal := AffineWireTree.combine t7683 l7683 goal solve7684 solve7685
theorem solve7682 : AffineWireTree.Solves t7682 goal := N7682.conclusion
theorem solve7681 : AffineWireTree.Solves t7681 goal := N7681.conclusion
theorem solve7680 : AffineWireTree.Solves t7680 goal := N7680.conclusion
theorem solve7679 : AffineWireTree.Solves t7679 goal := AffineWireTree.combine t7679 l7679 goal solve7680 solve7681
theorem solve7678 : AffineWireTree.Solves t7678 goal := N7678.conclusion
theorem solve7677 : AffineWireTree.Solves t7677 goal := N7677.conclusion
theorem solve7676 : AffineWireTree.Solves t7676 goal := AffineWireTree.combine t7676 l7676 goal solve7677 solve7678
theorem solve7675 : AffineWireTree.Solves t7675 goal := N7675.conclusion
theorem solve7674 : AffineWireTree.Solves t7674 goal := AffineWireTree.combine t7674 l7674 goal solve7675 solve7676
theorem solve7673 : AffineWireTree.Solves t7673 goal := AffineWireTree.combine t7673 l7673 goal solve7674 solve7679
theorem solve7672 : AffineWireTree.Solves t7672 goal := AffineWireTree.combine t7672 l7672 goal solve7673 solve7682
theorem solve7671 : AffineWireTree.Solves t7671 goal := AffineWireTree.combine t7671 l7671 goal solve7672 solve7683
theorem solve7670 : AffineWireTree.Solves t7670 goal := AffineWireTree.combine t7670 l7670 goal solve7671 solve7686
theorem solve7669 : AffineWireTree.Solves t7669 goal := N7669.conclusion
theorem solve7668 : AffineWireTree.Solves t7668 goal := N7668.conclusion
theorem solve7667 : AffineWireTree.Solves t7667 goal := AffineWireTree.combine t7667 l7667 goal solve7668 solve7669
theorem solve7666 : AffineWireTree.Solves t7666 goal := N7666.conclusion
theorem solve7665 : AffineWireTree.Solves t7665 goal := AffineWireTree.combine t7665 l7665 goal solve7666 solve7667
theorem solve7664 : AffineWireTree.Solves t7664 goal := N7664.conclusion
theorem solve7663 : AffineWireTree.Solves t7663 goal := AffineWireTree.combine t7663 l7663 goal solve7664 solve7665
theorem solve7662 : AffineWireTree.Solves t7662 goal := AffineWireTree.combine t7662 l7662 goal solve7663 solve7670
theorem solve7661 : AffineWireTree.Solves t7661 goal := AffineWireTree.combine t7661 l7661 goal solve7662 solve7731
theorem solve7660 : AffineWireTree.Solves t7660 goal := AffineWireTree.combine t7660 l7660 goal solve7661 solve7754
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
    have v7660 : Valid t7660 x := by
      refine push_valid 38 t7548 ⟨negLinear l7548, true⟩ x v7548 ?_
      change 0 < evalLinear (negLinear l7548) x
      rw [evalLinear_neg, e7548]
      exact neg_pos.mpr (hneg 4833 (by decide))
    exact solve7660 x (fun j => hw.nonneg _) (weights_mass w hw) v7660
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
