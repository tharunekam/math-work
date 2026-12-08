import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
def t8118 := AffineClosure.negative t7442 l7442
def l8118 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t8119 := AffineClosure.positive t8118 l8118
def l8119 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8120 := AffineClosure.positive t8119 l8119
def l8120 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t8121 := AffineClosure.positive t8120 l8120
def l8121 : Linear 13 := ![1,-1,1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t8122 := AffineClosure.positive t8121 l8121
def l8122 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8123 := AffineClosure.positive t8122 l8122
def l8123 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8124 := AffineClosure.positive t8123 l8123
def l8124 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8125 := AffineClosure.positive t8124 l8124
def l8125 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8126 := AffineClosure.positive t8125 l8125
def t8127 := AffineClosure.negative t8125 l8125
def t8128 := AffineClosure.negative t8124 l8124
def l8128 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8129 := AffineClosure.positive t8128 l8128
def l8129 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t8130 := AffineClosure.positive t8129 l8129
def t8131 := AffineClosure.negative t8129 l8129
def t8132 := AffineClosure.negative t8128 l8128
def l8132 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8133 := AffineClosure.positive t8132 l8132
def l8133 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8134 := AffineClosure.positive t8133 l8133
def l8134 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8135 := AffineClosure.positive t8134 l8134
def t8136 := AffineClosure.negative t8134 l8134
def t8137 := AffineClosure.negative t8133 l8133
def t8138 := AffineClosure.negative t8132 l8132
def t8139 := AffineClosure.negative t8123 l8123
def l8139 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8140 := AffineClosure.positive t8139 l8139
def l8140 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8141 := AffineClosure.positive t8140 l8140
def l8141 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8142 := AffineClosure.positive t8141 l8141
def l8142 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8143 := AffineClosure.positive t8142 l8142
def t8144 := AffineClosure.negative t8142 l8142
def l8144 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8145 := AffineClosure.positive t8144 l8144
def t8146 := AffineClosure.negative t8144 l8144
def t8147 := AffineClosure.negative t8141 l8141
def t8148 := AffineClosure.negative t8140 l8140
def t8149 := AffineClosure.negative t8139 l8139
def l8149 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8150 := AffineClosure.positive t8149 l8149
def l8150 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8151 := AffineClosure.positive t8150 l8150
def l8151 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8152 := AffineClosure.positive t8151 l8151
def l8152 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8153 := AffineClosure.positive t8152 l8152
def l8153 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8154 := AffineClosure.positive t8153 l8153
def t8155 := AffineClosure.negative t8153 l8153
def t8156 := AffineClosure.negative t8152 l8152
def l8156 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8157 := AffineClosure.positive t8156 l8156
def l8157 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t8158 := AffineClosure.positive t8157 l8157
def t8159 := AffineClosure.negative t8157 l8157
def l8159 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8160 := AffineClosure.positive t8159 l8159
def t8161 := AffineClosure.negative t8159 l8159
def t8162 := AffineClosure.negative t8156 l8156
def t8163 := AffineClosure.negative t8151 l8151
def t8164 := AffineClosure.negative t8150 l8150
def t8165 := AffineClosure.negative t8149 l8149
def t8166 := AffineClosure.negative t8122 l8122
def l8166 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t8167 := AffineClosure.positive t8166 l8166
def l8167 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t8168 := AffineClosure.positive t8167 l8167
def l8168 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8169 := AffineClosure.positive t8168 l8168
def l8169 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8170 := AffineClosure.positive t8169 l8169
def l8170 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8171 := AffineClosure.positive t8170 l8170
def t8172 := AffineClosure.negative t8170 l8170
def t8173 := AffineClosure.negative t8169 l8169
def t8174 := AffineClosure.negative t8168 l8168
def t8175 := AffineClosure.negative t8167 l8167
def l8175 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8176 := AffineClosure.positive t8175 l8175
def l8176 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8177 := AffineClosure.positive t8176 l8176
def t8178 := AffineClosure.negative t8176 l8176
def t8179 := AffineClosure.negative t8175 l8175
def l8179 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8180 := AffineClosure.positive t8179 l8179
def l8180 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t8181 := AffineClosure.positive t8180 l8180
def t8182 := AffineClosure.negative t8180 l8180
def t8183 := AffineClosure.negative t8179 l8179
def l8183 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8184 := AffineClosure.positive t8183 l8183
def t8185 := AffineClosure.negative t8183 l8183
def l8185 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t8186 := AffineClosure.positive t8185 l8185
def l8186 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8187 := AffineClosure.positive t8186 l8186
def t8188 := AffineClosure.negative t8186 l8186
def l8188 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8189 := AffineClosure.positive t8188 l8188
def t8190 := AffineClosure.negative t8188 l8188
def t8191 := AffineClosure.negative t8185 l8185
def l8191 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8192 := AffineClosure.positive t8191 l8191
def l8192 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8193 := AffineClosure.positive t8192 l8192
def t8194 := AffineClosure.negative t8192 l8192
def t8195 := AffineClosure.negative t8191 l8191
def t8196 := AffineClosure.negative t8166 l8166
def l8196 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8197 := AffineClosure.positive t8196 l8196
def l8197 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t8198 := AffineClosure.positive t8197 l8197
def l8198 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8199 := AffineClosure.positive t8198 l8198
def t8200 := AffineClosure.negative t8198 l8198
def l8200 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8201 := AffineClosure.positive t8200 l8200
def l8201 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8202 := AffineClosure.positive t8201 l8201
def t8203 := AffineClosure.negative t8201 l8201
def t8204 := AffineClosure.negative t8200 l8200
def l8204 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8205 := AffineClosure.positive t8204 l8204
def t8206 := AffineClosure.negative t8204 l8204
def t8207 := AffineClosure.negative t8197 l8197
def l8207 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8208 := AffineClosure.positive t8207 l8207
def l8208 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t8209 := AffineClosure.positive t8208 l8208
def t8210 := AffineClosure.negative t8208 l8208
def l8210 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8211 := AffineClosure.positive t8210 l8210
def t8212 := AffineClosure.negative t8210 l8210
def l8212 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8213 := AffineClosure.positive t8212 l8212
def t8214 := AffineClosure.negative t8212 l8212
def t8215 := AffineClosure.negative t8207 l8207
def l8215 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t8216 := AffineClosure.positive t8215 l8215
def t8217 := AffineClosure.negative t8215 l8215
def l8217 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8218 := AffineClosure.positive t8217 l8217
def t8219 := AffineClosure.negative t8217 l8217
def t8220 := AffineClosure.negative t8196 l8196
def t8221 := AffineClosure.negative t8121 l8121
end W113Vega13.C00

namespace W113Vega13.C00.N8126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3658b796b9c25fe02041e9a9261ea02e0,0x110101021100,[.raw 2 0x35ddf5f 10 0x138020204012d020104]⟩,⟨2,0x2a5870816666e26c4fafe05b3d54df80a,0x110121000111,[.raw 2 0x35ddfd5 25 0x5370534052e052b1424061f061b04190215020e1e15013602]⟩,⟨2,0x2a8a2d7bca4b60fe4d23f6613b878bcc8,0x110101020111,[.raw 2 0x35ddfd5 25 0x53705340a2b14240621061d02190415020e14021e15013602]⟩,⟨2,0x3975ccd2296ef803ba4776a06058e42de,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x9eed6d4bc5390113dc8426aee0ce14ce,0x1001010121000,[.raw 2 0x1f7777f 25 0x13602053705340a2b14240621061d02190415020e14021e15]⟩,⟨2,0x183d20ec25c32011fa46bea76ffdeb612,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1360205370534052e052b1424061f061b04190215020e1e15]⟩,⟨2,0x17aa5645899582c26d4cc90010a750e0a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10790046377d4331e6223c5d59951d4c,0x1001010120101,[.raw 2 0x1f777dd 10 0x12d0202040138020104]⟩,⟨2,0x3043aebff63086d895f9db0c0e5c90bc8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21f63d331cb4ebd27cc590bd3217a47ba,0x110101021000,[.raw 2 0x35ddf7f 10 0x13802012d0202020106]⟩,⟨2,0xa02d6d3537608e6ced3df2c10052b7d6,0x110101021010,[.raw 2 0x35ddf77 10 0x138020104012d020204]⟩,⟨2,0x3dfb3873966dfe882789b9f641d34b9a8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8126.length) := [(0x1d3c0bb4104086007255f37682653c9d1c,0,54),(0xa5b7b5b290a653f768fb0d95f4d837f24,0,55),(0xe29db3b4fac156ee3636337b955f68c7c,1,33),(0x14dd9c4a571780fa93439eb9ddda5fa2d0,1,43),(0x5ddbdd7e47a993f3e7a0ea00b71501b8c,2,39),(0xd273aef23648e14bbfe59a56bdd104e70,3,25),(0x5da672050780e32e2506abbf8a8cf1af64,3,45),(0x18662bc194301c0c927cc9859274cf9960,6,29),(0x7db2492d78f2f89eaaee7488290ef28ac,14,29),(0xc111275deb1f23aebaa45ef43d40524e,14,54),(0x560555226cd07aec3f3d80d3a510b2004,17,46),(0x233157cc34f91391fab593d1ba2101cc,18,25),(0xfe53676222d034eb14e903cd6ede3780,18,29),(0x17affada4c01571ae65f0adaddebc27b8,18,45),(0x16133a593ac20df83ba8087f0be562e6e,18,52),(0x2d32c8861f89dae803dbff54b0571df50,18,55),(0x831398a363b68dc1c1478a62df4e91f0,19,21),(0x126b3adee63cfb4c888af97b1c0e14984,19,22),(0x5295ecb12e81a48c6f391408fd6c86ee8,20,56),(0x3498caf8fe00dde94ab2dceb45bd2aa60,21,51),(0x3a34134cb78e322e20a3c884dfb86666,22,39),(0x3be945c54a370178fad5c949637d70892,22,43),(0x1213780533e475b4684f862c2846a22c,22,44),(0x6846ad0d262db875b07cc97cdf1d38526,22,46),(0x34efa95e592615f528479cc0b4b1a732,22,51),(0x823e9760ceef8aafde63e89c65ca17602,22,53),(0x2320fd823154156e3e9eb4bad2c73413a,22,55),(0x813a1f76bfad1f9c952ecdba577fb5f98,22,56),(0xea75374a8945ba1ba5e509869f7dc6c0,24,46),(0xef4f0c20ea53b49a8a7b458c11315ac4,24,55),(0x233a5716a333bd269b1d48b157a3f5c58,25,29),(0x697d29a9a8504d6bb40d8fe123f29dcba,25,48),(0x48a859bd0d02637400e1cf0dc5890bba6,27,46),(0x5a3c93677fd2290825e5891c4d72566a,28,46),(0x20d4bbeb9ef8c1fd3f07767bad9ac2d38,29,31),(0x4c182b22f9545dc4b0e22104335d29ef0,29,32),(0x321f532365a89d68ba03f36e0e733f66c,29,33),(0x60b44859a5a54471508d911a1062c8164,29,35),(0x15cf6c07daf212cf81631dc74ceaf9ffc,29,43),(0x75bd63034651d089fd97dfbd5bd5ad594,29,44),(0x1c76f163349aec0d5255209b1c29a638e,29,52),(0x54957096bcc0a71fa4e003fc1d82d0bce,29,56),(0x1c88bf7d641c3d067e92bc22235335258,30,36),(0xb722262b62c1d5775dac90e5426ffe7a8,31,36),(0x401eacfccfee583d32733f9fba44fc47e,31,54),(0x8fff47c6915cc44f0803ec1431aaf6720,31,55),(0x17e6c392cb7f1489b9c0ed844db3402600,32,36),(0x414b706f4d13dfcb96d8c6bc0880a5e0,33,39),(0x1350c72c8077a4af53aba6bb127916fec8,33,46),(0x4fdd148f51dd7c9497964675b9522b8c0,33,51),(0x77786415f317e6514266e5e0cce42371c,35,51),(0x30f1238e7cb0237fc4196af4fa5c6cc4,36,40),(0x2f05bac448c41b3c173761e87edd08f3e2,36,44),(0x1620d82552e3257b440d287d4d524dbc18,36,52),(0x87eb752d9d0c8a8b0741a59df1b39fa36,36,53),(0x308457bb5afd306cc79b5d79f1a683862,36,54),(0xed0f6bd5bcddab5f29e06c0ddb44772e,38,46),(0xc14853b03d562326da26747932cfa862,42,48),(0xb26ce968666c0f41e5fa289b0f154daaf,44,48),(0x5a95d35b50ac1a674ed7e2654b97f629a,45,53),(0x8feb834aa58e95f33b12e5cd5977824dc,46,46),(0x332bb8416dc55075d151f834eb8cfffe0,46,47),(0x1801d8d279ebc494accea771328da3bcfe,46,48),(0x72533f1f14cf0e0602e0d6caa7d63bfd2,46,51),(0x9d492f5debb7620601a37638d27e88c1,47,51),(0xb4a297ec6214379c5c4357ac9528be10e,47,53),(0x12b2c3eff6f2d217657224a6be26fea280,48,52),(0x1a5b078c579f12fb09e6b6098067096af5,48,54),(0x1177d1a1a2119aede6b62b2674cb5bb5e1,48,55),(0x1ed7b77fe102b0ae169b3f6b7259c6cad5,48,56),(0x14c32be6bc0c49d770de6a8b0b1491d862,53,53),(0x25feeacafe96556f24a02eea7e8a5273b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x15a48b4bf683e03b45694893c26557bdc,![3,3,0,2,4,1,-4,-4,-3,-3,-1,4,3]),(0xb6c49e4b4c776c3f7451787977ac7fc,![26,40,13,-14,-39,7,-5,15,-12,-12,18,3,-9]),(0x25ec17a77fd217d871fda623531e4e8,![10,-11,-19,-15,11,40,-4,-5,35,-3,-34,-20,-10]),(0x431ce8b9329f3cacd86a0e85d14a258,![40,10,-6,23,2,-7,-21,16,-15,-15,1,-3,-40]),(0x9cfa927c5794b0a778467e33937ba2c,![1,-12,-14,-2,12,40,-13,-4,15,15,-31,-21,-12]),(0x4db3a4fc59cb27018a3cc0d61abc594,![7,26,12,-16,25,16,-40,-13,-13,-7,-18,20,2]),(0x4c6b56db30df326ac240ad42e65835c,![40,16,2,21,-16,-17,-4,16,-22,-29,16,6,-17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8126

namespace W113Vega13.C00.N8127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x21fbf,0x110101020111,[.raw 2 0x35ddfd5 25 0x53705340a2b14240621061d02190415020e14021e15013602]⟩,⟨2,25405,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1360205370534052e052b1424061f061b04190215020e1e15]⟩,⟨2,0x3b4a1,0x1001010121000,[.raw 2 0x1f7777f 25 0x13602053705340a2b14240621061d02190415020e14021e15]⟩,⟨2,0x1c571,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25eec,0x110121000111,[.raw 2 0x35ddfd5 25 0x5370534052e052b1424061f061b04190215020e1e15013602]⟩,⟨2,0x47445,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,7760,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,21425,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8127.length) := [(4397,0,0),(7653,0,1),(8235,0,2),(9160,0,3),(8635,0,4),(8923,0,5),(9350,0,6),(8643,0,7),(9203,0,8),(8744,0,9),(8779,0,10),(7914,0,11),(9117,0,12),(0xd1ada,0,55),(4922,1,1),(9176,1,2),(8391,1,3),(8570,1,4),(9694,1,5),(9729,1,6),(8352,1,7),(9880,1,8),(9109,1,9),(7384,1,10),(7851,1,11),(7682,1,12),(0x2a8e8,1,21),(0xa4633,1,35),(0x32200,1,52),(4470,2,2),(8553,2,3),(8585,2,4),(9039,2,5),(9047,2,6),(8628,2,7),(9060,2,8),(8891,2,9),(8241,2,10),(8468,2,11),(8334,2,12),(0x3735d,2,29),(0x29bf85,2,55),(0x62dbe,2,56),(4492,3,3),(8600,3,4),(8536,3,5),(9338,3,6),(8533,3,7),(9063,3,8),(8508,3,9),(8848,3,10),(8435,3,11),(8531,3,12),(4253,4,4),(8883,4,5),(9551,4,6),(8541,4,7),(9616,4,8),(8847,4,9),(8384,4,10),(8121,4,11),(8243,4,12),(4461,5,5),(8653,5,6),(8239,5,7),(8628,5,8),(8535,5,9),(8380,5,10),(8836,5,11),(8161,5,12),(3473,6,6),(8341,6,7),(6775,6,8),(7848,6,9),(8971,6,10),(9688,6,11),(9387,6,12),(0x243440,6,46),(0x1974dd,6,54),(4512,7,7),(8412,7,8),(8877,7,9),(9051,7,10),(9134,7,11),(8940,7,12),(3440,8,8),(7921,8,9),(8837,8,10),(9793,8,11),(9210,8,12),(4264,9,9),(8843,9,10),(9336,9,11),(8849,9,12),(0x6d573,9,55),(4648,10,10),(8505,10,11),(9223,10,12),(3999,11,11),(8586,11,12),(4306,12,12),(0x2ffc5,14,29),(0x24564,14,55),(0x7b6e9,15,46),(22238,17,29),(16725,17,46),(7760,18,21),(17922,18,46),(34573,18,55),(8220,20,25),(0x1d25f,20,35),(73856,21,48),(0x1f809,21,53),(62881,21,54),(57470,22,43),(0x5a436,24,46),(55216,24,55),(0x40ddb,25,29),(0xccec0,25,48),(0x4fefb,25,51),(73576,25,54),(0x295b3,26,46),(3805,29,29),(0x6242a,29,32),(0x12f769,29,35),(0x57be9,29,47),(9327,29,48),(0x58cd5,31,55),(0x3fa04,32,46),(0x43be7,32,48),(0x411d6,32,56),(0x6cb75,33,46),(0x6fcdc,33,55),(64269,33,56),(0x1f6955,35,36),(12195,35,39),(0x28dfe9,35,48),(0x6298b,35,51),(0x31b206,35,53),(0x38f906,35,56),(0x1302ae,36,44),(0x202bf7,36,46),(55378,36,52),(0x263f1f,36,53),(0xad9d8,36,54),(8761,39,43),(20140,39,52),(90857,43,46),(0x2b459,43,56),(0x3afd3,44,47),(0x60efb,45,53),(0x1552e1,45,54),(0x4b221,46,47),(20583,46,51),(0x43f1b,46,52),(64006,47,53),(0x5794a,47,54),(0xb7143,48,52),(0x723bc,48,55),(0x90760,52,54),(0x12193b,52,56),(0x72213,53,53),(83569,53,55),(0x44799,53,56),(89547,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56,![40,-25,-18,30,12,-12,4,-2,-8,-33,17,-4,9]),(661,![4,27,16,-1,10,2,-36,-17,-40,5,7,24,16]),(921,![22,10,-14,15,17,1,-14,10,-8,-40,2,-6,-15]),(171,![17,13,14,1,-3,4,-19,-22,-40,9,22,14,19]),(581,![17,22,1,-26,14,24,0,-40,19,6,-13,-7,-22]),(2023,![33,9,-5,22,20,-11,-30,3,-36,-40,13,18,6]),(350,![3,-40,-15,-9,-10,-18,-5,17,0,8,23,6,15]),(77206,![1,-4,-3,4,3,-1,4,1,2,-3,-3,-1,-4]),(1480,![40,13,6,-26,-13,-26,18,-20,13,3,19,18,-36])]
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
theorem conclusion : AffineWireTree.Solves t8127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8127

namespace W113Vega13.C00.N8130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2709693bf531164efe1306,0x110101021100,[.raw 2 0x35ddf5f 10 0x138020204012d020104]⟩,⟨2,0x1a06ad9634a7c493bc1950,0x110101021110,[.raw 2 0x35ddf57 10 0x1380202020106012d02]⟩,⟨2,0x26ca90f7ec348f11433024,0x110101021000,[.raw 2 0x35ddf7f 10 0x13802012d0202020106]⟩,⟨2,0x77401589c93ec9170de14,0x110101021010,[.raw 2 0x35ddf77 10 0x138020104012d020204]⟩,⟨2,0x45f3d55c31c8279f2380ee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c34264f8f2eaafd1b9f00,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4bbe50e765052765a49d7a,0x1001020111000,[.raw 2 0x1f7f57f 23 0x136020534052e1e240221021f021e061b0419040e1e13]⟩,⟨2,0x1d0a8c40e8b3fa96655d48,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x401eb069cc3d6450ca94a0,0x110101012000,[.raw 2 0x35dddff 10 0x138020137020c020106]⟩,⟨2,0x18f14c212926d88f4ab6f2,0x110101012010,[.raw 2 0x35dddf7 10 0x1380201040137020c04]⟩,⟨2,0xa064d08b84c59d0532d04,0x110121000111,[.raw 2 0x35ddfd5 23 0x534052e1e240221021f021e061b0419040e1e13013602]⟩,⟨2,0x1d59b43f5a53cb354fcae,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x28e6abd45056851fa2a01e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x59820386419d86d409444,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x7678256017c1fba51e44e,0x1110101010012,[.raw 2 0x15dddf7 8 0x12f020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8130.length) := [(0x1608fd1f5e4206bfa336d2c,1,16),(0x9c00758b16aa39a2200a,1,39),(0x47fea27a1ad503e4e1ec0,1,41),(0x24af58de1ea1b5948a63de,2,39),(0x2b512f773865fa029a848c,12,14),(0x2a1647fea942ac6f8f3f34,12,39),(0x250902231af843297c482c,13,57),(0x83e54d42d8e081c1ba144,14,14),(0x620d086bef14488160254c,14,29),(0x7be5ada7684141ade7b86,14,39),(0x34aa711924460db1c62de,14,42),(0x9c9be51547187b7b4bc970,15,57),(0x33a45492c3acda2ecaa70,17,20),(0x3c3034eee9663af1d3abec,19,26),(0xdc95c96e3f9cba2aebd00,19,33),(0xd518c13c0109aa8b2acdea,19,43),(0x4f85a3a2d4ed67bca5de0,20,39),(0x4bde6bd5e3aee1482f993c,20,43),(0x5f5ed97bf5056468d1d046,20,55),(0x62b3663b64dbbc78007a8,21,29),(0x95e53a053aded461a1a450,21,36),(0x62d3e719eda6b357572e4,21,39),(0x2be079eaddce8b75aa9952,21,46),(0x9966296415ff61610f5d9c,22,46),(0x6c4ce964bd3aba458ac286,22,51),(0x8c726256ca0b01b57ae240,22,53),(0x8128a82f2ec7c72bab8a96,22,57),(0x439eb97d771c4aa9cf5b84,23,36),(0x3f026fc0921ab1683c7b1a,23,46),(0x4c734702f0fcf9f57a1ad4,24,46),(0x33d7b9f056787595228ae6,24,54),(0x78833789b6aababece8d48,24,55),(0x27c8d85132bb2c58cb9256,24,57),(0x2470ebb5e67ac46dcfc910,25,25),(0x14ce6c2bd047b68ff5331c,25,29),(0xb8b07bb3ed394c4bf481c8,25,56),(0xe2e34f1623b11b8f680730,26,34),(0xbdb92341be0405544bda,26,43),(0xcae745250f4d43e64ba58e,26,54),(0x490e594b8ef6e7b1df283c,26,57),(0x5040d344a788ee746f89c,28,29),(0x9750f4eadf09686c94e99c,28,36),(0x2df045d394a86c2c3018f0,29,31),(0x1fd7ca07f04cb3cb5cdf5c,29,32),(0x1a0e36b0a8fb6aaf94cde8,29,33),(0x7801de2c4a665c03d2f0,29,38),(0x9ad9609b3884292532e06,29,39),(0x799f54101fa9a88122852,29,40),(0xc901d628e910e464dc2320,30,36),(0x6902f06d7106d3c8354dcc,31,36),(0x6d08cf3a7695d565a5d5e,32,39),(0xcc260f39e173a2cd804c14,32,46),(0x54710ea13e79d33e95d4f6,32,54),(0xb18393fc002a3d346d6b02,33,46),(0x207c3f43d22f609071921c,36,38),(0x65effc15e1f82173b3e30,36,39),(0x236fc2f8904297427d410,36,40),(0xe4d324ef2f49173b04ba4,36,42),(0x8cc98a4c91f5f80fc7e2c,38,46),(0xc51c5c085600bf4970bac,38,48),(0x8f0c20ad7410573268f84,38,54),(0x1c126a3bf1339b377839,39,39),(0x1b521093b228d309e7b6ca,39,52),(0xb8eca102f457365d4f2e9,39,56),(0x133c0a1d51df7246901a9,40,56),(0x1383a50a70dd4dac865f63,41,48),(0xe710d4f7a7ab65db82c13,41,55),(0xc9d16e7f28eb75bebf947,42,55),(0x2ef53048c29c9b1efc254b,46,55),(0x3e48cee48ec303102b0d69,47,48),(0x7083841e0dec47bbe79e09,47,57),(0x5ea6b092521257c0468d7b,48,51),(0x144f072772b023a1e7e363c,52,55),(0x17c774365b890fa30ad89f7,52,57),(0xe2f7df206b2eac54032bb6,53,53),(0x64e7dae0378224df2c013,55,55),(0x5d2a179f963a7f74518d5a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8130

namespace W113Vega13.C00.N8131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2af2f4d33912358a77e02,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x722ca1842ec0de1bb272,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2f31803b20ba4eab10086,0x110101021100,[.raw 2 0x35ddf5f 10 0x138020204012d020104]⟩,⟨2,0x5c087f0f8ac8198f01a6,0x110101021110,[.raw 2 0x35ddf57 10 0x1380202020106012d02]⟩,⟨2,0x1044394bb755843498244,0x1001020111000,[.raw 2 0x1f7f57f 32 0x1360205391934052b012a782408210220101f081e021d141b0c190e0e018c1b]⟩,⟨2,0x2289ed0cfa0ccdc3bebb6,0x1001010121000,[.raw 2 0x1f7777f 23 0x136020539052f052b0a240421021d0219020e0a020f13]⟩,⟨2,0xdb183e35d97550006318,0x21010101100,[.raw 2 0x3f7775f 14 0x13901380137020c08012f020104]⟩,⟨2,0xa9f92a641e921f86c7fa,0x21010101110,[.raw 2 0x3f77757 10 0x1390135013006012f02]⟩,⟨2,0xf305e1e23f71ffeea0c0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0xcb2e418dbbb7ac96a490,0x110121000111,[.raw 2 0x35ddfd5 32 0x5391934052b012a782408210220101f081e021d141b0c190e0e018c1b013602]⟩,⟨2,0x15dc538467d781c9d8e38,0x120101011001,[.raw 2 0x37ddd7d 27 0x14380a3705350a2f0a240221021d02190216021219150139020c04]⟩,⟨2,0xd8cf12d27adc28c64f14,0x1001010102111,[.raw 2 0x1f777d5 10 0x137020c020106013802]⟩,⟨2,0x6d399f5d0635ca5d5152,0x1001010120111,[.raw 2 0x1f777d5 25 0x539052d052b0a24021d041a0219020e0a0c0a020f15013802]⟩,⟨2,0x22ca76f5d13b647f62a8,0x1001010120101,[.raw 2 0x1f777dd 10 0x12d0202040138020104]⟩,⟨2,0x244c0adce4d2e0f16d7e,0x120101011000,[.raw 2 0x37ddd7f 21 0x138020a39052f052d0a2406160213020e0a021411]⟩,⟨2,0x11320f4697b308b0458e8,0x1120101010001,[.raw 2 0x17dddfd 10 0x12f0201390135013006]⟩,⟨2,0xd15f95aa1a27ad0b8960,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x3766d36102aa00c1f578,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x6833b018db0bd4660d1c,0x120010001111,[.raw 2 0x37f7f55 10 0x1350201390130012f06]⟩,⟨2,0x1c318e17f5dee970f5bdc,0x1110120001100,[.raw 2 0x15dff5f 29 0x133020a390f38193705340a2b0221021f081e0c1d021a201902184119]⟩,⟨2,0x1ca58d718ee1878dc832,0x1021101110000,[.raw 2 0x1f5d5ff 10 0x1390130012f06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8131.length) := [(0x47d73138774e322cc0c2c,1,19),(0xc9e486f00054dd5b42aa,1,41),(0xf1565bfe28db2722d468,2,39),(0xdb8bb68ed2df779d43930,12,14),(0xc8508ff5a9783825fa14,14,14),(0x1062bb0ccbd3add783464,14,19),(0x25fa153c74e6e47244a4c,14,29),(0x2ce2ed76bb6b3890edd6,14,39),(0x401c5645d55e69c8e264,16,53),(0x48e28985a7c43abdea30,17,29),(0x5083b8dd229d8e7a18488,17,46),(0x2c4a93915a306f638af86,18,43),(0x32729a69a7a413944ed4e,18,51),(0x4385d16e73a07d3355938,18,54),(0x1897b6dcca74029e899c2,18,57),(0x14f9497acf10dc3dcabe0,19,24),(0x161e8f4f7be9ef4a56efc,19,26),(0x31b9f08a354a7a90aa726,19,43),(0x146ba4869c005d798a8a4,20,36),(0x2c0e9332416ed32d0d308,21,56),(0x1ffa9e291b49863247294,22,36),(0x456ccd3ec506e755abcea,22,43),(0xebabd44d38bfdd6362e6,22,53),(0xd7b4b83b1507c06f33a0,23,54),(0x2fc47b526898240f5f44c,23,56),(0x6037ec48e925767d251a,24,39),(0x55b4521fdfc094d936a94,24,46),(0xe2f36e734007baf8ee94,24,54),(0x4467a545a0ece1a0f866e,24,56),(0xc5eae6b00b47de2f8194,25,25),(0x2652da29d84703d24e5e4,25,29),(0x8ab7b373963a955996d74,25,48),(0x22a957212677c144ab63e,25,55),(0xb0c4beb0d8eaeac5a8c60,26,36),(0x31d751c9365c8a938b9dc,26,53),(0x6e7eb5022a88a68e3b074,26,54),(0xf51bb6b7de92792a190c,27,56),(0x23a8c40e0faadb027a09a,28,56),(0x13d5ae633d3c5190e8fd4,29,29),(0x56942496d80da9ec1794,29,32),(0x265edfa8344cb69cfbf2,29,39),(0x2b762928764e16f070f6,29,42),(0x28f411d29b80de875d9b6,29,43),(0x3ba7e4bbc86b0fcc70b82,29,56),(0xe4182f45dab32af072e0,29,57),(0x367baf90ffa28425e5be4,30,36),(0x65b1a1346d6557f25a3de,32,46),(0xaaa3b54b902fe0f3666d2,33,46),(0x15d0231af9c6680178ad0,36,38),(0xd425dfd30250801b2f12,36,39),(0x409f179498c75293cc3e,38,56),(0x2f747a0a1135c3dcc30,39,42),(0x443ae4bc8c5553ffa7df,39,46),(0x61ef077a5f9915bf7391,39,47),(0x8efb2751b58e70a99ed7,39,48),(0x18e5b51bec8f4c6727a66,39,57),(0x993e1e9410d8f6d1a46,40,55),(0x3cbf830de05b878f5a39,40,56),(0x962bb20675557aa1f5d0,41,55),(0x845c1bc38a7f9e1c2ba5,41,56),(0x15ef62a06bd87e8045b,42,48),(0x1012c03ba3be05997c352,42,55),(0x5b2ffe9e7a44eb2d681,43,46),(0x618094ef91ef53153df86,45,55),(0x100f993aecb7a6082228b5,48,52),(0xa84b192d6e4682888ff12,51,53),(0xc47be2ee5c5bc652e7747,53,53),(0x640fa3fc047ab72a1760f,54,54),(0xa670df2fd677c4e88cc59,54,55),(0x1c07eed8acda56cc360629,55,57),(0x66c10c58ab6db2c29c714,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8131

namespace W113Vega13.C00.N8135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4dc442d3e76486ab4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1695d437b72b7f89c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13202013b020104]⟩,⟨2,0x4d205bf1838b3cce,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x37541af8dcb733a20,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304013b02]⟩,⟨2,0x33ab9a3ca8a63771e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x15b070b3e94427b3e,0x110101020111,[.raw 2 0x35ddfd5 23 0x539053805340a2402210220041d020e0a010f13013602]⟩,⟨2,0x70b5ed4342e76b00,0x110121000111,[.raw 2 0x35ddfd5 25 0x53b053805341e240221021f041e061b0219040e2315013602]⟩,⟨2,0x2c20310b84926a8c,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013a02]⟩,⟨2,0xb732ee8271f68cf0,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3905360535053414240219061802101911012c02]⟩,⟨2,0xac0186e94ad3c8d2,0x1001010100211,[.raw 2 0x1f777f5 6 0x13802013a02]⟩,⟨2,0x241ab82884c5e20c2,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0xa48b72dd4a5668c8,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020132020104]⟩,⟨2,0x163195202cdd5485e,0x110010001112,[.raw 2 0x35f7f57 10 0x13502013b0138013006]⟩,⟨2,0x18f2695f04e4a770a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x135375d7904692564,0x110101020011,[.raw 2 0x35ddff5 8 0x13b020104013202]⟩,⟨2,0x1a7048975aaec55c,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13b0138013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8135.length) := [(0x20108cdd37ab8cf3c,1,17),(0x94db123651e14a5b0,1,19),(0x2510c6877365542a02,1,43),(0x1dd344fdeab58c762e,3,52),(0xdb71e9ebaa933373c,12,13),(0x71cfc37266283ec,12,14),(0x272e38faff06d76fc,12,18),(0x90fafed1f7a2746d4,12,19),(0x109d27a4ae86b7b818,12,33),(0x1b20af2a8e536af3c,14,14),(0x75e658b41372f248,14,39),(0xb17aa963e59351d3a,16,53),(0xc3fb41742c6101b3c,17,46),(0xc69afed9c9b93aef4,17,54),(0x3a0c5dda537fd466,18,46),(0x3e9cd1459ac3fa48,19,29),(0x29f605a9344f1427e,19,54),(0x29fc0e2228088413a,19,56),(0x2208dc9b422d09760,20,35),(0x260d26560ea94a0e,20,39),(0x24aada18aa6cf0aa4,20,44),(0x758c33ecc00c70f0,20,46),(0xebc962e141c319894,21,36),(0x5b7ac493a2810c54,21,39),(0x36e09fcc894114ca,21,48),(0x2bbe93fb303cc3178,21,55),(0x543c7dba8dde77fa8,22,46),(0xff7a88b292853f2,22,47),(0x2bd15d4e225ba8914,22,51),(0x43a373071df228ac0,22,53),(0x603bee3206189344c,23,36),(0xfc0961b995d648f5c,23,54),(0x35cca2d53ac260d3c,24,25),(0x102a50462e8e78b490,24,36),(0x972f4e1a10fd8a14,24,39),(0x93e05ca88db994460,24,46),(0x3dff7e4604a99b00,24,54),(0x539d2ae7c7bba1b7c,25,29),(0x6321ed1ec0534c21c,25,48),(0x7fbbd4d8ba6bb59e6,25,55),(0x1b42960c551ed6c36,26,53),(0x626756bb388d9ff0,28,46),(0x1649f98be81a241a2,28,54),(0x15bb09f3d934699da,29,39),(0xc0c17a7567c7a54,29,44),(0x19ef0388de2a24fffc,29,59),(0x109180661a8a2ada,30,54),(0x66f0b1b2b91f2c1fc,31,36),(0x149f830a1703e7c060,32,36),(0x8f8fd981ed4df4be0,32,46),(0xa01232f877c865d6,32,48),(0x2be24a65e0983c744,33,53),(0x54da1014c3b3ebe90,35,48),(0xde254aeb65dbed8c,36,38),(0x25faa61e7c456acd8,36,52),(0xbd4b62d6637f802,38,54),(0x3587a5896cdff362,39,54),(0x999b3151279827b6,39,55),(0x228c2947462938a39,39,57),(0x6f548e6a382ed1c9,39,58),(0xc631ae1457a2a87,41,48),(0x390e2ef9a5d06b00,42,54),(0x130d1ef8dc9fe2b98c,43,56),(0x1e1e3b22583731d2,44,51),(0x1d493c4e0fcac4e99,46,46),(0x40aed69b990a5930d,46,48),(0x7c1b52d3ccc3ba880,46,55),(0x43d5423039490a191,47,53),(0xf7ebbfe1725a46b1b,48,52),(0xcfe2fae5b2aa88fa9,48,59),(0x285669e81059713ab,51,53),(0x724e244ab170e9443,51,59),(0x5b5f1f4ea49874c5b,52,55),(0x2b11398c49bbd82af,53,53),(0x30e2dc8977049afa2,53,57)]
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
theorem conclusion : AffineWireTree.Solves t8135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8135

namespace W113Vega13.C00.N8136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b7bffaa6c161ce308fe8,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3905360535053414240219061802101911012c02]⟩,⟨2,0x1fd89d293bdad1c322712,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a8a4f817d7b53d49b94c,0x1001010121000,[.raw 2 0x1f7777f 23 0x136020539053805340a2402210220041d020e0a010f13]⟩,⟨2,0x12fc2778f662d4206e72e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x134db9a833f6abb127f52,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013b013a012c022408]⟩,⟨2,0x4b06fdb3b8b1e7365f1a,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x4541961eb15e47512966,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x10ea92a290b006678490c,0x110121010001,[.raw 2 0x35dddfd 12 0x1340130012c022408013b02]⟩,⟨2,0x617a3a8e5f9dcc884fbe,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x186f4cbc78b008a4da6ae,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x79ba893d349ad83567de,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013802]⟩,⟨2,0x2631fef085814b5b44602,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x266c58edadcf79f54c76e,0x2001010101110,[.raw 2 0x3f77757 6 0x13b02012f02]⟩,⟨2,0x33dd21ad2cc2530774b2,0x1000120101110,[.raw 2 0x1fdf757 12 0x13b02240401340130012c06]⟩,⟨2,0xc4db12d29714a0d28bca,0x110121001110,[.raw 2 0x35ddf57 12 0x13b013a012c022408012d02]⟩,⟨2,0x82725e8d16581085e648,0x1002010111000,[.raw 2 0x1ff757f 19 0x13602053b05390537052e0a24061d040e0a0f]⟩,⟨2,0x2a294d56b65a459b0e68,0x201010101110,[.raw 2 0x3f77757 10 0x13b012c012b06012f02]⟩,⟨2,0x9eca8433d8b78be89c42,0x1010101112,[.raw 2 0x3f77757 8 0x137020104012f02]⟩,⟨2,0xd5f34da07d8da92c102,0x1010101102,[.raw 2 0x3f7775f 8 0x13702012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8136.length) := [(0x28e1365f8331ae3d1e650,12,26),(0x3900d7325b5d4960f7bf2,13,47),(0x80f4453468a66a1c9ea0,14,22),(0x23dee010bc7c5dbfa9a8,14,29),(0x847618a332f51506d2f6,14,39),(0x2376ad05df0295cb9224,16,57),(0x1bab5eaabca7b317edbd0,17,29),(0x68b7c110e2ff99e2b53dc,17,36),(0xd363c47a18ff96dbf220,17,46),(0x5b5d249902f2ee1975346,17,47),(0x1ce38780574c958835664,17,54),(0xd75560406fb888eec19e,18,47),(0x5cac6b3f3b1f1e8922c58,18,52),(0xf65a2a864c12fbf0d26c,18,53),(0x2ba2b8eeb378886c74964,18,54),(0x14d7f234f71ecffda5158,19,29),(0x695fe959752b695b67e0,19,33),(0x2809d9bfe9efb705f0850,19,43),(0x13f316eda13ac02e32d4,21,39),(0x2390028efe0680c25c846,21,44),(0x1012b535fb48e2cb77fa6,21,55),(0x2809d9bfe9efb705f0850,22,43),(0x79484a2f417047b5ef0e4,22,51),(0x21bf81740e22e8444db0a,22,55),(0xa1d2cf943789f3f65f558,23,36),(0x46bd1e66991c1592e1e0c,23,54),(0x5dd675f61188926e0100,24,25),(0x4b7633b9db46df22ed134,24,36),(0x863fdd503e2566bdf4c4c,24,46),(0x1c966b5d9d320ed707a4,24,54),(0x43ec9e9da8f4eb5730c8,25,29),(0x3c6393a5512ce6828ac4a,25,48),(0x27405e737ca6b5cf163aa,25,51),(0x210074ecb09a0854a79d4,25,55),(0x2a0d1f5a1e83b4b6208ec,26,36),(0x1ffd6d6b695af19ff0aa,26,53),(0x1a79b52305852f0f1cfcc,26,59),(0x6631d49821fddfea80a7c,27,36),(0x299bcfd1637f749d7756e,27,44),(0xe6d1a7cb04c0c3b03042,27,46),(0x1776e586a0a69e77568a4,28,36),(0x70dcad74c247394c43a4,29,29),(0xc2642e99a5ae5d31288,29,38),(0x709925cc320304c96e2,29,39),(0x1e7aa59f222383bed008,29,42),(0xb839ec2efbf3dc9d41ba,30,55),(0x2b6867fdb539726efd598,31,36),(0x4371790ac421f03ab5196,31,46),(0x9db08dd84f52e76be200a,32,46),(0x3da2a858d03f763bb0052,32,48),(0x2e343cfc6178bb97f5c44,33,36),(0x7c5824fa5ce9409088788,33,46),(0xb6695d896750da53ea9ec,33,47),(0x13ec93dd9b5015be761fc,36,38),(0x52d2205a70b16a655f14,38,44),(0x91b4de2dd9bb851685e7,38,46),(0xc24cba5730841df3137e,38,48),(0x36a7e942730fed66d6ac,39,46),(0x66ff38c12774687eab35,39,47),(0x1d2dc5c5a22c6fac0fc6,39,48),(0x23508a13511b078f7bd9,39,55),(0x2d612c786e6b11d6e3cc,39,57),(0x82693f56e535cb611cb5,40,54),(0x2cd18db8bedd96ab4060,40,55),(0x659c293286f067d0bc90,41,48),(0x491a5ebc218f2e1bb50e,42,46),(0x42bdea433941932743ea,42,48),(0x1857445524851c59f56b67,43,59),(0x245ce6bc324947082ca4e,44,55),(0xd793c088c79a15ade58c4,47,53),(0x33d2e947aede89994810b,48,52),(0x245ae5fd812cfbe1a221d,52,59),(0x8b4a6347a965bbad6c261,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8136

namespace W113Vega13.C00.N8137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25e56728f133acb9068832,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3905360535053414240219061802101911012c02]⟩,⟨2,0xf5208d858940e0ae519dc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bcfd78afad2279270db2a,0x1001010121000,[.raw 2 0x1f7777f 23 0x136020539053805340a2402210220041d020e0a010f13]⟩,⟨2,0xbc80f29d1dccc0c7663e2,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a020a020606]⟩,⟨2,0x696eb9b9fcdd1ee64d3156,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6cac7fe76e98f8e40ed354,0x1001010211000,[.raw 2 0x1f77d7f 23 0x1360205390538192e0a240221021f041d0819040e0f13]⟩,⟨2,0x4d326034b258132e02c0aa,0x1001010100012,[.raw 2 0x1f777f7 27 0x13a0232370f340a3319302d2f012626210620021f021d040e6e17]⟩,⟨2,0x2edf7d5f8e96feac810068,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x32b776fccbfcc31801417a,0x110101011102,[.raw 2 0x35ddd5f 27 0x32370f340a3319302d2f012626210620021f021d040e6e17013a02]⟩,⟨2,0x51527c3be9e4c4befd23e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x14e6fa0d36606b8ff8802e,0x110121000111,[.raw 2 0x35ddfd5 25 0x53805341e240220041f021e021d041b0219040e1e15013602]⟩,⟨2,0x1dc5a1bcb99809801ab612,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x127b7214431f9a4915c4e4,0x110101200111,[.raw 2 0x35ddfd5 23 0x5390538192e0a240221021f041d0819040e0f13013602]⟩,⟨2,0x32d3acbf97e5a01de71ece,0x1010101112,[.raw 2 0x3f77757 8 0x137020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8137.length) := [(0x51ddd515b2dfc47f3428bc,1,26),(0x52e531acedfb5275ff218,1,39),(0x3409cada762b3b074bdf4a,2,39),(0x26b707f77e411a3510a248,13,33),(0xc76535608cfd01dfc498b0,13,51),(0x28a8b7c6a1423e5d30bc08,14,14),(0x33e459a7ca12d6880c8e9c,14,29),(0x1cf5cc707628ec013d3e4,14,39),(0x61f4b359684f1925bc4c2a,14,51),(0x1c5a191b1c3e37aeef7a8c,16,26),(0x1a0de26030dd6decb5cd2c,16,33),(0x14cf61c7274eefa4c436e8,17,29),(0x89662cf36da77b66c94bac,17,43),(0x12a8c80d787897056cb0e2,18,52),(0x1b1339dac99a6050e4e2c2,18,54),(0x2b792f3408850990e58fa6,18,57),(0xe0fa1d9da69cb3573dfb0,19,29),(0x22459175d90e9d01230f88,19,33),(0x8ba21b1f2d3c134192344,20,24),(0x87e9d6434f0db01645a34,20,27),(0x4c1d49902374c37dd62aec,20,43),(0x5c2da0f60f9bee31eee08,21,39),(0x4e346df2904b7b4df4f6a,21,46),(0x11db79e622820a4a7326ac,21,51),(0x47e07ed812cd4ed3e3caac,21,55),(0x12c843dd8da853db9dbf46,21,58),(0x3f1a691bf1b93cf889b958,22,36),(0x260979230e2bbaaa32d56,22,43),(0xeb24b25ba9a28e1b7fa12,22,52),(0x1bb269ccf07ad5d5b24c04,22,53),(0x19426c255264179ff5eba0,23,29),(0x8dcd586ad241657109ebc,23,36),(0x8c815c6ec3c63e423e4c,24,29),(0x15607fea6dfb1d403e5831a,24,46),(0x98e77174638184a5a3a32,24,48),(0x7b2d95ee1d3d8ac6c24952,24,57),(0x38de8fc8a31f9471318124,25,29),(0xaa07bc81f9afa806404bea,25,48),(0x2008ba987e8859cb00585a,25,51),(0x2723837c2364a4131fb538,26,51),(0x11d44760b70ea5257a71384,26,58),(0x2722c43ad470812bc41f0,27,29),(0x611b7245116ed2cfac5a3e,27,51),(0x4309acbbd7a701efb94914,29,29),(0x81df6de0c165df28d90f2,29,38),(0x196d82d0afd8ee4d3426c,29,39),(0x9b672a8a5becb26672272,29,42),(0x11576b9649fb7a61c57f0c,30,46),(0xf078a5091f14e752961f6,30,48),(0xb79ec96c8ccdf0b3ce73f0,30,55),(0x20e03158e2c57c68d55bd4,31,31),(0x68c01c31e049437c95a078,31,48),(0x157cf6a2aa8a97037d4510,31,51),(0xb556173288929910f6e2ca,32,46),(0x44907a4b483c1cecb9e54c,33,33),(0xeb576c050d1b0f3dda894,33,48),(0x15322dcb3cef08c4ce7be46,33,51),(0x11104189628a6e6fe61b6a,36,38),(0x21283707b0366ca61bb490,36,39),(0xa68df1da93e3462d22628,36,40),(0x83ecc05aef5bf66d55db7,38,46),(0x179613ab7759a61f46b2f9,38,48),(0x5034f70c7526fb6618151,38,51),(0x289d251c21a6c1fbdf048a,38,58),(0x180104951d07d36d296dc,39,39),(0x242d70e3adeb11db06bf9f,39,52),(0x13498209a60908b67ea8aa,39,57),(0x93caf938f771122f4f3ef,40,51),(0xafea64f84fe1bfbe1a30e,40,54),(0xb10fc0ac64e69608c83bc,40,57),(0xff66aba5a126fea0fd88,41,55),(0x43bad8fe8dc4b2260bd46,42,46),(0x7eb9569cefe96ae298880,42,55),(0xe368e616d44c3bed8a11d,42,58),(0x25048bd7efcd59e0ce4337,46,52),(0xb1e07127a796c1dad81c5f,48,52),(0x13a6c37d9d6dc13534b7ce2,52,55),(0x1984c01c6b970ce4081b82,52,58)]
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
theorem conclusion : AffineWireTree.Solves t8137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8137

namespace W113Vega13.C00.N8138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,8279,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x527d3,0x1001020111000,[.raw 2 0x1f7f57f 23 0x136020534052e1e240221021f021e061b0419040e1e13]⟩,⟨2,0x40a35,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ca8c,0x110121000111,[.raw 2 0x35ddfd5 23 0x534052e1e240221021f021e061b0419040e1e13013602]⟩,⟨2,36129,0x1010101102,[.raw 2 0x3f7775f 8 0x13702012f020104]⟩,⟨2,77989,0x1010101112,[.raw 2 0x3f77757 8 0x137020104012f02]⟩,⟨2,7765,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x1f0d4,0x1002101111000,[.raw 2 0x1fdd57f 8 0x130020139020204]⟩,⟨2,22632,0x1110101010002,[.raw 2 0x15dddff 8 0x12f020137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8138.length) := [(2129,0,0),(3648,0,1),(4270,0,2),(3314,0,3),(3631,0,4),(1588,0,5),(4036,0,6),(3483,0,7),(2849,0,8),(2456,0,9),(4109,0,10),(5602,0,11),(3862,0,12),(1601,1,1),(2697,1,2),(4044,1,3),(4513,1,4),(3190,1,5),(3161,1,6),(3313,1,7),(3110,1,8),(3095,1,9),(3958,1,10),(3809,1,11),(3810,1,12),(90411,1,14),(0x39da4,1,17),(0x79963,1,32),(0x31e5a0,1,35),(9591,1,46),(0x59342,1,47),(0x3bec2,1,48),(0x6bf24,1,52),(0x49374,1,54),(0x416df,1,55),(1714,2,2),(4386,2,3),(4382,2,4),(958,2,5),(4332,2,6),(3516,2,7),(2731,2,8),(2450,2,9),(4286,2,10),(5429,2,11),(4000,2,12),(0x1c07da,2,46),(0x860c9,2,56),(0x15c8fb,2,57),(1614,3,3),(2962,3,4),(1920,3,5),(4380,3,6),(4070,3,7),(3130,3,8),(2719,3,9),(3904,3,10),(5211,3,11),(3710,3,12),(0x7a3b1d,3,36),(1603,4,4),(4164,4,5),(2959,4,6),(3394,4,7),(3253,4,8),(3166,4,9),(3519,4,10),(3620,4,11),(3636,4,12),(2506,5,5),(1950,5,6),(3510,5,7),(4676,5,8),(4683,5,9),(3834,5,10),(3049,5,11),(3192,5,12),(2567,6,6),(3911,6,7),(3411,6,8),(3320,6,9),(3457,6,10),(4076,6,11),(3416,6,12),(0x1cc460,6,36),(0x4ad2c,6,46),(1855,7,7),(3604,7,8),(3681,7,9),(3451,7,10),(3104,7,11),(3520,7,12),(2256,8,8),(4689,8,9),(3058,8,10),(2256,8,11),(3031,8,12),(2444,9,9),(3173,9,10),(2511,9,11),(2990,9,12),(1631,10,10),(3283,10,11),(3698,10,12),(1670,11,11),(3921,11,12),(1955,12,12),(0x60537,12,24),(0x350e2,12,29),(0x311ac,12,33),(0x8790d,12,48),(19489,14,36),(0x401b0,14,57),(0x258e9,18,36),(69776,20,25),(28088,20,43),(0x18d79,20,48),(0x540ff,20,54),(0x2795f,20,56),(0x1f393,21,43),(42315,21,55),(0x230d0,21,57),(73446,22,43),(6000,22,54),(0x54831,24,25),(0x3c625,24,35),(0x101d55,24,46),(0x26d7b,24,48),(65233,24,56),(0x1ec64,25,29),(0x33348,25,33),(92803,25,46),(0x37879,25,48),(24065,25,51),(0x23e9d,26,54),(46524,27,46),(0x7e720,29,36),(11084,29,39),(0xa8e97,29,48),(0x45736,29,57),(0x4a4b6,30,46),(0x9e4b0,31,36),(0x6d135,32,46),(0xb800d,32,48),(0x2385f,32,56),(0x5a691,32,57),(15757,33,36),(23588,33,39),(0x6436c,33,46),(0x59f52,33,54),(5416,33,56),(84595,33,57),(0x2a8680,35,55),(32272,36,39),(0x154e2f,36,46),(0x16617d,36,48),(0x1a42ee,36,55),(53022,39,56),(0x24fa4,46,52),(0x46ce3,47,57),(0x178971,48,52),(0x802fc,48,54),(0xc5a34,52,57),(0x102b05,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1478,![8,4,-21,4,38,18,-40,-17,-18,-18,10,1,12]),(1393,![5,14,13,40,1,-1,14,5,-19,-19,-1,-11,1]),(2320,![10,-5,-8,15,40,18,-18,-17,-12,-10,-21,0,-6]),(813,![27,1,-4,-26,-7,0,5,-15,12,12,-10,12,-40]),(122,![34,4,39,16,4,-40,19,-7,-26,-28,1,37,7]),(24,![15,19,40,19,-22,30,10,0,-5,4,-22,-35,-7]),(378,![17,-15,-22,40,32,11,-16,-12,-15,-9,7,-26,10]),(42284,![2,0,0,0,-1,0,1,1,0,-1,0,-1,-4]),(627,![17,-4,8,11,-2,-40,10,8,-15,-22,21,23,19])]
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
theorem conclusion : AffineWireTree.Solves t8138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8138

namespace W113Vega13.C00.N8143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x52fb084b725099ba2e,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013202]⟩,⟨2,0xc9c8fae1094357b41e,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135013006012d02]⟩,⟨2,0x2ce59099011530a25c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x5e5e1003c6aaf53490,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x333312d5f126895472,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201360130012d06]⟩,⟨2,0x3a04063d1d0a73b814,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x9570be43031a1c802,0x110101020011,[.raw 2 0x35ddff5 12 0x13a0136012d020108013202]⟩,⟨2,0x54f66361b551f5db02,0x1001010121100,[.raw 2 0x1f7775f 12 0x13202013a0136012d020108]⟩,⟨2,0xb6607a4038099bed4a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa5be6d453a8ebc4050,0x110101020001,[.raw 2 0x35ddffd 12 0x13a0136012d060132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8143.length) := [(0x1f04427d154b669e47c,12,14),(0x16e06f5d7068314a010,12,18),(0x7088fd0cbb2f5a2d58,12,19),(0x117bd087572a0064c74,12,47),(0x42bb3284049517c24c,14,18),(0xeb13aef00cc518eea4,14,29),(0xbe497905b5286514c,14,39),(0x59f727a9104a618aec,14,51),(0x1868b7a25c707b4ee30,14,53),(0x738937b4711595cddc,14,55),(0x1891f6972c94b905994,16,53),(0xd8b2f1dd11451f8644,17,46),(0x701186869dc3de9fa0,17,54),(0x173690c5e91829f4fa0,17,55),(0x4236269bb033f08da8,18,29),(0xa4338f606c8d95503a,18,52),(0x16b8580268776edcba,18,55),(0x9adc83d551ccd9e04c,18,58),(0x421718dc8517fb094,19,29),(0x233b4c8cb40e405d07c,19,35),(0x52ae7b5d7d9d6e30b2,19,54),(0x5314f0247b008406b4,19,55),(0xb65f3c4c6fcac4242a,20,43),(0x11344288a2a08416878,20,44),(0x835c29014b3e93b78a,20,45),(0xa1f0e5cb8d792bbf6,20,52),(0xfe5f710770bb5306d0,20,58),(0x2d4b85b3c1f816682b8,21,36),(0x6f51c25fd067aee52,21,39),(0x15f759498ba51d768b0,21,44),(0x125abcad5c295715b36,21,46),(0x1756871e18620a1a60c,22,35),(0x552b1bcc89a1bca5f0,22,45),(0x1301815a4e123db904,22,46),(0x38a308833c2f138bb6,22,47),(0xa7ede1ca6254f89550,22,51),(0x5026ceeb59f123fa92,22,52),(0x56076b1213cd051da4,22,58),(0x1526c0e7f77106fdb12,23,58),(0xa591a7219dda9fbd8,24,24),(0x339c7b7c927cfe5bd2,24,39),(0xd5d388f13f76c6b68,24,51),(0x5c4792858e818267ec,25,25),(0xba3f1fc48a6171a9bc,25,29),(0x12cc04678de153c74e,25,44),(0x1cb9bcc9b7284a058f8,25,45),(0x5b86839784676ef404,25,55),(0xe879deed640b1cc4bc,26,46),(0x62e8bc01b32fa1208e,26,53),(0x452812e900491ca6a8,26,55),(0x13f230204913e90a568,28,46),(0x722e289fe82e674a1c,29,32),(0xd9e82899bfbe45e0a,29,39),(0x3d5a9ebcbaadf633e,29,42),(0xbba129d445621b4286,29,47),(0x1c744b56fa7e8c5d79a,29,58),(0x3568aae5899d916c5e8,32,36),(0x1048b44d67888ed4e76,33,46),(0x69968f492c4ae22634,33,51),(0xc96cb4186325f72ba6,33,53),(0x1ac875ba6b4d75cd74e,33,54),(0xfc301c4fb1ac19a70c,33,55),(0xee960dd859b9edda4,36,38),(0x204202b471024d92174,36,49),(0x2aa7637f10badb265,38,46),(0xbed0b3555ba0925d6,39,48),(0x39ad40c27813429d96,39,54),(0x45c1e79925fbfdd69,39,56),(0x3227a52f1c5a279792,39,57),(0x5089d3ae3fcd1f7e6,39,58),(0x2ce8be810042c88613,40,58),(0x433bf2f93fcaaea0f,42,46),(0x16b171e0e2bcd130cd,42,48),(0x802974585285e59c5,42,58),(0x1c7ee16bf177aea5a69,43,43),(0x1304424d7c63bd7d89,43,53),(0x16796470d1be58f3226,43,55),(0x210be124595bbfdc243,48,52),(0x28d2c3312df2cdbf0d,51,51),(0x12061a126c632734108,51,57),(0x4d5ecd907d3125eccb,52,53),(0x7bcdb74ebc7dbf770d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8143

namespace W113Vega13.C00.N8145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,52451,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25f66,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x275f2,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,72775,0x1001010121100,[.raw 2 0x1f7775f 8 0x13202013b020104]⟩,⟨2,52944,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,20416,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x1f0f6,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013b02]⟩,⟨2,6577,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x251c7,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,54918,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020137020204]⟩,⟨2,39914,0x110101011200,[.raw 2 0x35ddd7f 6 0x13802013a02]⟩,⟨2,76287,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,27729,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8145.length) := [(12738,0,0),(24769,0,1),(25902,0,2),(25949,0,3),(25294,0,4),(25447,0,5),(24642,0,6),(25378,0,7),(24858,0,8),(24744,0,9),(24724,0,10),(25004,0,11),(25969,0,12),(0x923ee,0,55),(12813,1,1),(26507,1,2),(25678,1,3),(24683,1,4),(25552,1,5),(25097,1,6),(25549,1,7),(25326,1,8),(25180,1,9),(24403,1,10),(24585,1,11),(25546,1,12),(0x290290,1,53),(0x1e510e,1,54),(12467,2,2),(25301,2,3),(26274,2,4),(25269,2,5),(24804,2,6),(24964,2,7),(25311,2,8),(24669,2,9),(24690,2,10),(25090,2,11),(23635,2,12),(0x6aa15,2,46),(12901,3,3),(26117,3,4),(25400,3,5),(24321,3,6),(25167,3,7),(24926,3,8),(24496,3,9),(24603,3,10),(25113,3,11),(24714,3,12),(0x3873a2,3,46),(0x2424ca,3,51),(0x1db4c1,3,52),(0x73252,3,57),(12443,4,4),(25543,4,5),(24700,4,6),(25678,4,7),(24927,4,8),(24745,4,9),(24594,4,10),(24754,4,11),(26135,4,12),(12638,5,5),(24881,5,6),(25167,5,7),(25090,5,8),(25004,5,9),(24991,5,10),(25261,5,11),(25022,5,12),(13062,6,6),(24988,6,7),(25541,6,8),(26055,6,9),(26012,6,10),(25594,6,11),(25417,6,12),(12458,7,7),(25115,7,8),(25139,7,9),(25250,7,10),(25574,7,11),(25023,7,12),(12677,8,8),(25589,8,9),(25449,8,10),(25363,8,11),(25404,8,12),(12938,9,9),(25945,9,10),(25507,9,11),(25080,9,12),(13046,10,10),(25528,10,11),(25727,10,12),(12532,11,11),(25517,11,12),(11859,12,12),(0xa028f,12,43),(0x114473,12,53),(0xa76f2,12,54),(15547,12,56),(3914,14,39),(0x2a8b0,14,55),(0x481a3,18,55),(0x21909,20,36),(12302,20,39),(33522,20,43),(0x26058,20,44),(0x29dd8,20,53),(0x25424,21,46),(47297,21,53),(65066,22,35),(0x41839,22,36),(62782,22,43),(0x30382,22,51),(20304,22,59),(77509,23,46),(0x3ba3c,24,36),(36944,24,39),(35689,24,48),(53751,26,55),(35965,27,46),(0x99658,29,35),(41619,29,39),(0x5976b,29,51),(0x8cf9e,29,59),(84632,31,46),(0xe59a1,35,46),(0x151202,35,51),(0x5c196,35,55),(0x14abfa,35,58),(0x11fc23,36,50),(0x19f6bf,36,52),(0x7a683,36,56),(0x12b0af,36,57),(5317,39,51),(18804,39,56),(95420,39,57),(0xd8c11,43,46),(0x4f329,43,54),(72358,43,58),(25157,44,49),(59389,44,51),(76972,45,48),(0x6c30a,46,46),(0x87edf,46,50),(0xc1022,46,57),(0xbb092,46,58),(95100,47,51),(75934,48,49),(0x5ccfe,48,52),(0x56cc2,48,55),(0x4ba05,48,57),(0x201380,48,59),(0x1160ef,50,55),(0xd687e,51,53),(0xa3f22,51,54),(0xb8956,51,59),(0x68207,53,54),(0x5e61e,54,54),(0xd0286,55,57),(0x34f1c,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(624,![7,-19,-14,10,-19,15,19,40,17,-8,-3,-38,-34]),(582,![18,-40,-25,8,12,0,-12,5,-12,-8,13,8,17]),(40879,![2,1,3,3,3,1,-4,0,-1,-3,-4,-2,-1]),(24,![24,15,26,34,25,13,-40,5,-14,-33,-38,-16,-6]),(2227,![19,20,-33,-14,29,-7,1,-13,3,-5,7,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t8145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8145

namespace W113Vega13.C00.N8146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x990ee21248284de38,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xa9a17567c4ad9c418,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0x1bacf3302ba4047a40,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53b14390a3705350a3405330a2d2824021e08182d15012c02]⟩,⟨2,0x2058ab4f56be148398,0x1001010101210,[.raw 2 0x1f77777 10 0x13b0201380136012d06]⟩,⟨2,0x1cbf584f5d6bca35a6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1aa7ccfccb7bc1c812,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013b0138012c022408]⟩,⟨2,0x5fd1dbf67a1c393e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x351669dcaa39493b8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0xf9440f02dc2e34b52,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0xf42098a1d70f75ec4,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x1f75a2e3a5cf4c3fa,0x110121001110,[.raw 2 0x35ddf57 12 0x13b0138012c022408012d02]⟩,⟨2,0x7d4c8ea27e0df187c,0x110101011200,[.raw 2 0x35ddd7f 6 0x13802013a02]⟩,⟨2,0xd1868c095b61d1332,0x110101010201,[.raw 2 0x35dddfd 10 0x1380136012d06013b02]⟩,⟨2,0x3cdf016deb7cb464,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x157287065f61467f30,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x999d0d7975692e06e,0x110121010001,[.raw 2 0x35dddfd 12 0x138012d012c022408013b02]⟩,⟨2,0x66fac95f5e16eae14,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8146.length) := [(0x3ec8fccfcc4a61946a,13,47),(0x401278bcc75aef20c,14,29),(0x1da48899bcb422462,14,39),(0x36146955ad4e2b8fcc,14,51),(0x164dfa1cf907870b88,17,36),(0x2d21093740a5ae86ce,17,46),(0x24b8746529f581698,17,47),(0x486010918fe269be0c,17,55),(0x4519bfac417b009c72,17,59),(0x87b6a8f111beddea2,18,43),(0x204e473aa16a582306,18,47),(0x73d22ac9c9bcb5278,18,51),(0x50db7b20a0fe579cae,18,52),(0xfd811350e2739674c,18,53),(0x1309e8770562bb4638,18,56),(0x7c082718bb8c1cd70,19,29),(0x965abd6a422d3bd20,19,57),(0xf7df714f1eed9bcd6,20,59),(0x3dfc05eb8dd00491f4,21,44),(0x87b6a8f111beddea2,22,43),(0x1d7c6e407720ce7b6c,22,46),(0x6580bd551b65216a28,22,51),(0x8aee0cd55be473a8c,22,53),(0x4c1c70f7d7a7083b08,23,36),(0x9c2a04ee1415360050,24,36),(0x321e41f56af04cc128,24,46),(0x1e14a9596ea8ec8a5a,24,55),(0x8ab9cb31641f11796,24,59),(0xdd43d18499b2f1644,25,45),(0x289e796e6ee7f98666,25,47),(0xae8215e1e42a25f80,25,48),(0x260b60e4b32df0be8,25,51),(0x54e04fd051933a4a3c,26,46),(0x149359b0c02ce5d082,26,55),(0x1ab6d09929eed17934,27,36),(0x1665faafbd69b4370,29,39),(0x54480063459e455338,29,43),(0x8b4d34fc50d3410ea,29,44),(0x7ead08380e4ba612e,29,53),(0x1edc9873623916bf0,29,54),(0x5b6edaf70bb3c0cc62,29,59),(0x3e26992c1c1c208534,31,36),(0x33238ab33fdfae69d4,31,46),(0x2a64fb5ca8456b434,31,51),(0xb83fbca784351911b0,32,36),(0x662dba85adc6ebd17c,32,46),(0xafc569f606ab7a257e,33,47),(0x6ec392b535bac57a,33,53),(0x9ac710520a11144260,36,52),(0x11f10869156d9f01a54,36,56),(0x8e878ad66dd896da3,38,46),(0xd3a0febcf80c3f90e,38,48),(0x4383818992b02e3de,39,51),(0x105b3955e2402827e8,39,54),(0x26a593144c7ec67d0,39,56),(0x3bfa1bb300d791f64,40,44),(0xa7d7bdb14569fde3c,40,48),(0xa48a7da78501823c,40,51),(0x2e9581f9ed5785449,41,48),(0xbc4401cbd2ab4ec7a2,43,47),(0x57b95a1a3940931e27,43,59),(0x20a4f7cb76b082b4f5,44,44),(0xdb5f7cb2b59b2e377,44,49),(0x150483536ee6ff07bd,44,51),(0x87b281c6051a9216c9,44,56),(0x46b585ba844eba960e,45,55),(0x263e183b7954db9c4d,46,57),(0x13b27a88670d3ae0c,47,53),(0x10e0e1694700472ab0,47,56),(0x44df552040c3b0c5b9,48,52),(0x9a2af6d402fdaec69,50,55),(0xa25fd4acc4e213de6,52,53),(0x9f11b4adbda4812200,53,53),(0x323c73413bc6b0500c,54,54),(0x2056f4279937cb2862,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8146

namespace W113Vega13.C00.N8147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x30d709ac3242f4082,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135013006012d02]⟩,⟨2,0x2f63a304f8c91445e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x76f7a2dc2e1ee5e52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x41086321b69427268,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0xf3ff7afa5d63445c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350130012d06013602]⟩,⟨2,0xca18c5d06a384b94,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360201350130012d06]⟩,⟨2,0x4c5ae2d9923c0052,0x110201000111,[.raw 2 0x35fdfd5 25 0x136020f390537053305310f30052b14240219061802171e15]⟩,⟨2,0x6b3cde0db8aae192,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013202]⟩,⟨2,0x2c25fec304a83f034,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0xbd10e31e8dd70e96,0x110101020101,[.raw 2 0x35ddfdd 10 0x1360134013006013702]⟩,⟨2,0x44c4e578b98add40,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0xb28b473c0968c540,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0xbc9d222a31a02890,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201360130012d06]⟩,⟨2,0x2e7d6b6361354a8c,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x1360130012d06013502]⟩,⟨2,0x84fecb325ce5bde,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x9a3de77f109546e4,0x1001101211000,[.raw 2 0x1f5dd7f 23 0x1300205390536053505340a2e052b0619021502100f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8147.length) := [(0xb5bb2a33965ddfbd4,3,33),(0xbb87176e9b1044d30,3,49),(0x9857f8f725790ba98,12,17),(0x24ca85250d91d19ec,12,24),(0x1dab1479b95aa76b0,12,29),(0x1bd266df4392e05998,12,33),(0xe51c527c7b880ea36,12,43),(0x13e6e2cb0309d855e,13,48),(0x26c163410f13dcb46,13,55),(0x263d49d900ba44fc,13,57),(0x16c9dd576087781e0,14,29),(0xdc6e1e5876eee085e,14,51),(0x8214b3b79fef7a4cc,14,57),(0x6a8a515ad3854214,17,29),(0x1560b7dcae5b5cca6,17,55),(0x148b506d4e31cc470,18,45),(0x2b747e37cc5be5894,18,47),(0x61755c9fd40e2868,18,51),(0x9668e92725c51739a,18,55),(0x153790e4903b6f12,19,43),(0x34bd098b2157cfdc4,20,35),(0x9f2a09db4a2b152,20,39),(0x23d4a59b9de10b9a6,20,53),(0x1401e328bf951fce0,21,36),(0x1396a39314e4162c,21,39),(0x153790e4903b6f12,22,43),(0x90e3b9187dd054fe4,22,51),(0x643f67dea8fa0c5c,22,53),(0x4e468e215e7036660,22,56),(0xd5545d7e588e4b2d4,23,36),(0x2f1a44ba47e55ba8e,23,57),(0x658aefc621607f33c,24,35),(0xc6b5ba82080500da,24,39),(0xf69299ad9ead2a93c,24,46),(0x148011a76418e86ba,24,48),(0x104a55b11a35ae380,25,25),(0x2386250c4bba59a34,25,45),(0x3742bbdd1b73a0b94,25,46),(0x290c5f6c33f4c7faa,25,49),(0x196e7b509245050c0,25,57),(0x3c1a1aedfd68b7dc6,26,43),(0x71804cc1d75f05136,26,46),(0x6044b230120c95d8,26,51),(0x528f12db5684d48b4,26,57),(0x62bfad81cbe290560,29,48),(0x19ccbfc963ea3268,31,31),(0x7888a184920233534,31,36),(0x2ad8785f84d84143c,31,46),(0x152313abca6ae64430,32,46),(0x73b9422d495cff4f0,33,46),(0xd7812179bd005292,33,47),(0x3ce2c76e55ff04c7c,33,53),(0x7266893ce432cffca,33,57),(0x46e96a12718714c26,35,49),(0x82d31e3dc03f6efc,36,38),(0x1a13f833ec5bab3a,36,39),(0xa64e6a39eff73136,36,40),(0x21b5f95a71472cfc6,38,48),(0x15060e88c61055dba,38,57),(0x22280b7b3eac78b16,39,54),(0x94577675a73c4bc2,40,48),(0x3057ad84503f3860,40,57),(0xa80164b18c8bc3c5d,43,46),(0xbc021428c0f7ff7bd,45,55),(0x7d6627b023d0f5870,46,52),(0x103fe0f033e672a7a,47,47),(0x1713bd7c81cdd52c9,47,53),(0x17b2d23fd10ff3d259,47,56),(0x2a1f5b9d20b6bb495,48,49),(0x1f61e485ef3bb565c9,48,52),(0x6632a1e5de866d80,49,55),(0x14d5f8a7f3cade9e2,51,51),(0xc141e8667c150d6ea,51,53),(0x15349c6e710380adfe,52,57),(0x26d10892067401a1f,54,54),(0x15ced32159f8085b35,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8147

namespace W113Vega13.C00.N8148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2bac1cd9b0fcf34c75a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360135013006]⟩,⟨2,0x1ddc1576c4508604e0,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350130012d06013602]⟩,⟨2,0x2f0f8c4e0ae0c7d3156,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0x4906ac50887892437de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x126a4464dcbaf149a4a,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135013006012d02]⟩,⟨2,0xfb32de05e6cc5ae62e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x14ad6700a774022d32,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x2092e826f3a035af910,0x110101011102,[.raw 2 0x35ddd5f 12 0x13601350134023008013802]⟩,⟨2,0x80aa02c68316a8d408,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013202]⟩,⟨2,0x1279057accc6f078270,0x1001010101012,[.raw 2 0x1f77777 14 0x138013501300601360134013006]⟩,⟨2,0x62a637c19a5e5c0f4e,0x110101020101,[.raw 2 0x35ddfdd 10 0x1360134013006013702]⟩,⟨2,0x79ac0eef441657277a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0xb554e78d574ce00194,0x110010020111,[.raw 2 0x35f7fd5 10 0x1370136013406013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8148.length) := [(0x3197ad329e96e298dbc,3,47),(0x16e94c17dbb8c655d5c,12,26),(0x2a91603c3f2f8b7a72c,12,33),(0x4609a994b226b79950,13,29),(0x265b281bbdb503dbae8,13,48),(0x188e00850cc69f45030,13,55),(0x1567db22c82632d8310,14,14),(0x21dff8372092593e1c,14,24),(0x1630899f9bb2e913344,14,29),(0xb56af3f49e88ee05af4,14,51),(0x1454d5d4452fd9f74d4,14,56),(0x632be2156efefc0319c,15,46),(0x5b8ea6776e4437b6214,15,48),(0x12e410eeadca4711bcc,17,29),(0x1c4636763fd01898de6,17,43),(0x4f035eddce09cfdbca,17,46),(0x7eeee916025c8cb9a2,17,50),(0x2426d17c5d90ab005aa,18,47),(0x5fa960b79746e975056,18,55),(0xa8300307a765a4cb0,20,31),(0x50ae5b5d280d7f25c0,21,31),(0xd55bc237d14cfd094,21,39),(0x4442fbc10521972452,21,44),(0x4bda7498298d3cf81c6,21,56),(0x1c4636763fd01898de6,22,43),(0x2f3a2a54b279b1ac57e,22,51),(0xe6093f555aef151e30,22,53),(0x4d77bc171d919aa7c7e,23,48),(0x11ed22f6abb50ada83a,23,51),(0x5937c80d572bf3710c,24,24),(0x3749036436606231f2,24,39),(0xcfe2996bac0f5005442,24,46),(0x2be731cde6825ccdd34,24,48),(0x1fc151eb4af1318a120,24,56),(0x72d1a5a95a963c1e80,25,29),(0x535c2757da1450b4380,25,46),(0x17541865aa6796f49a2,25,48),(0x683403d0318ed867418,25,56),(0xcba8a39e083a39399e,26,43),(0x55d8f79030cc3582ff8,26,46),(0x528ee7285b326d19320,26,55),(0xe130c69237d50de77e,26,56),(0x14572b1a19d43c87d8,27,39),(0xa39d949de8d06b84ec,29,45),(0x7d0bdcb7dbc31af18c,29,47),(0x1e6087cd745c490e752,29,50),(0x114eaf80949cb9c7c8e,29,52),(0x2e55b4a81243e397b16,30,46),(0x171ddcd86ef57930c0c,31,31),(0x1ee1c8eeab5d0cb4358,31,36),(0xdbb7c6d645db01732,31,39),(0x3ebdfb54896ad11603c,31,51),(0x5fe09544d66f92e63a0,32,46),(0x621b33eb31b98d75520,32,56),(0xeb8b0d8008e93e8190,33,33),(0x36a5ac02131a3a868b6,33,46),(0x4e3f4f97a40b1645986,33,47),(0x4b6d2ea53ca2b17db00,33,48),(0x6ac57452d3ffe6fab84,33,51),(0x25bf5858e52115b0e9e,33,53),(0x6122b902043f9df242,35,55),(0x6d1ef7be3e91615c8a,38,48),(0x7d794e836e59c0f7ac,38,56),(0x13640b5a8d337b1166,39,52),(0x37f4a93abf8609556e,39,54),(0xd11717e46023de5fe,40,49),(0x74df83c0847463ab1f,40,52),(0x876b12177d301a2957,41,48),(0x2808e4ef7c78192850b,43,47),(0x989bfebc900f7d1fc9,44,44),(0x1a5e234906bcdf994a8,46,52),(0x158eaef87c84ce071f5,47,53),(0x9945f2ba92278b7b765,47,55),(0x512c6c0c7faffbbb38e,48,52),(0xa001a90f1558463c15,51,51),(0x1afebfb3e05315db9fe,51,52),(0x73297053752e86a4ea4,52,55),(0x13728d63de45abd95373,52,56),(0x108e4dd02c54842d3da6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8148

namespace W113Vega13.C00.N8154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1cbd1cc2c1c5d2cc8232,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x6fc0d50430b23e7fbbaa,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x3e96f80f906929820626,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x4a3b7b83c7c10e6fe02e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x46fa4c7a79b99d47eb14,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x91c7796dd9ae3bebb580,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x267682f30396d7d39c4c,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138020104]⟩,⟨2,0x45581ddc8b4c785f6770,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0x250f0b15bd8520aef7a0,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x13ec806e9981184ee206,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31220f42a839b4cef770,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x6ebca2f2434c24b87e88,0x1201001010011,[.raw 2 0x1f7ddf5 21 0x13c020538053505330f2e0a2d052c061e04181911]⟩,⟨2,0x20114d701c5579b3c0e6,0x1200100111100,[.raw 2 0x1fdf55f 32 0x413c193b283905372833232e282d462b0216021202110a10040f018c1b012c02]⟩,⟨2,0x168fbbd1545c94669e,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x2ae4d33390ba4a54e064,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8154.length) := [(0x68f8e5f35846b646d5c,3,40),(0x7d796d886a2826dcc7bc,13,22),(0x14d45e862756e8e793cf8,13,46),(0x5eee4a48a18061850c6a,13,55),(0xff980e2b19ea570b3542,13,60),(0xb058585afa8a32afe28,14,20),(0x75ae1f1c86f18577e5cc,14,59),(0x31bffc16c63083d0cafe,14,60),(0x67414751809a3fd27544,15,60),(0x65ddf108439eacbb4f7e,16,55),(0xd408ea997ef8f5ad8ecc,17,59),(0x8d40ba87e979e24069aa,17,60),(0xed5d33b55bcb88a15278,18,49),(0x370de52809f329b9c300,18,53),(0x2c0da877d8e616166f46,18,57),(0x44a186c505ca59758b8,20,21),(0x11df5a6ad8040fd7900,20,55),(0xd9a7622667bb52a362b6,21,44),(0x28eeb14c0f5717e21b4c,21,53),(0x1f2d3916f02990705460,22,25),(0x1689d0b8df1e152f5b66,22,45),(0xb689e1f82f0feac6be0e,22,51),(0x113e8e41572aaabacd1d0,22,52),(0xf948b57055fe3ca6c36,22,53),(0x1135afaf0b7103aa24160,22,59),(0x684104ff00b5527fb718,22,60),(0x7301511cd9924c276be,24,39),(0x354c714ea5e52c3a32ae,24,60),(0xf4164b5002b6cc335e0,25,25),(0xcf53f1d55cbfc21ed7cc,25,35),(0xb2a06c2579aa2757c3be,25,45),(0x150b7a97c295d8951c0e,25,49),(0x40a46b4b027f568e6fac,25,50),(0x1ffba1edb1a61235e4878,26,46),(0xa67d4a484a93c4fdb19c,26,60),(0xe4b9f86515c75395eee,27,39),(0x1f2b48c98e17553ca5a8,28,53),(0x75f3e300e1dc71f58a20,29,48),(0xda7fc1c395d492162bfa,29,55),(0xeb9fcde1419051d882dc,29,57),(0xe52d278e1ad5601f3736,29,58),(0x4a4e8fd0471312f50ba8,29,60),(0x8a15fa17bcb925b2f3a,30,39),(0x1aeb14bfe6eb416614c8,31,31),(0xd3bcdce1627187bb96da,31,53),(0x30ce5a67c49f5fa57cae,31,55),(0x27a8232deb6984efa9d78,32,36),(0x4c7938475659c2915d7c,32,44),(0x1b07f4787c90feec4d8d6,32,46),(0x7df2ec43d0494b8883b6,33,46),(0x56e084748c1694345d66,33,48),(0x141d7e426c1ec8bc86c66,33,51),(0x49663b39bc142e96a910,33,53),(0x2f8a9329ad374507b390,33,60),(0x1ef85682d4a189b97b4e,35,41),(0xd8e472ed4e16d4a565c,38,46),(0x22c9d467b91d0686b721,38,48),(0x36765d18582ca32437,39,39),(0x85ee110dfbab4b65e2f,39,52),(0x6c7060e945974d4da66,39,53),(0x1330f0d8d251a9ecd6fc,39,55),(0xd07d354712dbbdbab50,39,59),(0x7319ec4f7fab6c6ec46,40,48),(0x51bc7400d706ab57f1b,40,49),(0x6bb4b81428e6af6a48,41,49),(0xdb47266c48e9e2d8be,42,53),(0x5fa83e60a091c630078d,43,43),(0xbec24dd6325710f2d359,43,50),(0x336305dccc04c842cf40,47,47),(0xd056919a00df3a1c378a,47,49),(0x60590a11d15bbb76bc23,47,60),(0x579233e202a8ecffd150,48,52),(0xcddec92df3cdc7c1f877,51,55),(0x2442848e41caf27c39f9,51,59),(0x15e0b849b1400adfb5828,56,56),(0x149515d5e353012d71f21,59,59),(0x17a72646988bc9d0f9db4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t8154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8154

namespace W113Vega13.C00.N8155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24b00d4f29c881ee010,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x1aba0c1a26f08b2e9b8,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138020104]⟩,⟨2,0x1569d505dc6320bea0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x8c5f7076dc18a6eab4,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x2235111cbdd80ce117c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x808022d5a05ef470c,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0xc99eb5355801a6303c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x1d17e033c4eacc1b1dc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x1d1daf9af9dfab52d48,0x1020110101100,[.raw 2 0x1fd775f 8 0x13c020c04013a02]⟩,⟨2,0x2c61dbc21cd6e0f84,0x20110101100,[.raw 2 0x3fd775f 8 0x13c02013a020c04]⟩,⟨2,0x580146a63dc9780c14,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x283da7c05b2cce858,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x5220e9d7343acbaa58,0x1001101110002,[.raw 2 0x1f5d5ff 25 0xa3b23371e30192d041d061902170216021404133215013502]⟩,⟨2,0x46481c69252837cd3c,0x121001010011,[.raw 2 0x377ddf5 8 0x13a02013c020c04]⟩,⟨2,0x6bc50dac8bc7327f6c,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020c04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8155.length) := [(0x23c9718d98c58039128,2,39),(0x25dd30dcd3743bac60,9,39),(0x14925cc1e01f55bff670,12,51),(0x2b8c95b956425bb5e0,13,48),(0x321a80980927497e124,13,53),(0x4ddb3313ad07434984c,14,53),(0x116f24332250f6e1d5c,15,48),(0x270f851178318d06a50,15,53),(0x60fcd694d2ba4da5868,16,35),(0x2f8cb8d3fb1783d8f98,16,55),(0x3223ec5158b5a64644,16,57),(0xe01fd9ac631df4cbba,16,59),(0x16be72d0cb0c6552468,17,59),(0xf37c1ea2df89a5c324,18,49),(0x1f8a85b9e441a49ca0,18,53),(0xf5a79783c43d3350f8,19,35),(0xd33b1e48e82c73d090,19,57),(0x144d2e138ff00679b34,19,58),(0x12a64b11dd2b5dbd526,19,59),(0xbba999cdb9a6ea5880,20,35),(0x10fc4a2ddd1b93ce96c,20,53),(0x4b90222095eb8c8fb20,22,36),(0x17e54b3f34e235449fc,22,43),(0x6d3b8caead9a8c5358,22,49),(0x265f167351d314bd1bc,22,51),(0x9bec6bcb0195a5b30,22,59),(0xdc914abd17451c5afc,22,60),(0x62a37c084637a6b794,23,46),(0x34fc1dad4ec8451c130,24,35),(0x1f0f17fc21a5e424688,24,46),(0xbbcc4e673d80ef6400,24,53),(0xbf1a33a6e1ace677c8,25,50),(0x3732a83340ff4089ac4,25,60),(0x1a68319c46e75b6ad68,26,59),(0xe9965e5c7b0436eb0,27,39),(0x3d173de4cd48d247db0,29,48),(0x378fdc9634a184fab74,29,55),(0x6d3cd802fbe6ff5c550,29,58),(0x37eaf03a5fa6eb0a480,30,48),(0x7ca2ca352fa374fa1c,30,55),(0x395b2d6c5c659632678,31,46),(0x4ad40d714cea24965c0,32,36),(0x1d1a962538bcc5db7b0,32,48),(0x64470c538cf4686a8,33,39),(0x417b6da4e22f6d67810,33,46),(0x89af20850a1f262c8ac,33,53),(0x2088fe641f69e8e88,35,41),(0x22deefe057d0bff88bbc,35,45),(0x60843e10f8e0a902c9a,35,59),(0x2b31ae0812892b65160,36,46),(0x3b65ebb75565068424c,36,55),(0x6dccb3b6c85e895dd4,36,57),(0x12ec605b52d8fcaa93c,36,58),(0x85e9798d54384dc936,38,48),(0x127deadc9f3c21b12,39,39),(0x7b0c7dd9a11e8a950,39,48),(0x27f1fba2a786d4c502,39,50),(0x68fc3d9ae6bb6d94a,39,58),(0x1efab45334c4b46102,39,59),(0x26a29c3f5196a33266,39,60),(0xeb8ec3df6d4506b6e,40,53),(0x1ea7b661f3d14a2fce,42,59),(0xc2b0146cdb418299046,43,46),(0x7f91cfdc01b026acae,43,55),(0x2600508aef94b061aa9,43,59),(0x442b3d0a72eb1fb9a44,44,60),(0x94720d5d7166b58a3a,46,57),(0x6c707616900c791dcca,46,60),(0xce0330b0f6dd181ac26,48,51),(0x1dce206520252ee1778,48,52),(0xe1d0df90a1f746e4da6,48,56),(0x2451420dd1283dfc69c,51,53),(0x274dc705a3a0ef434b6,51,55),(0x416984b380f2e6fff22,51,58),(0x1b016da9efaed86d556,54,60),(0x9c71f80b07a7d8cacd,59,59),(0x2e409f3ea06014b6cfe,60,60)]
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
theorem conclusion : AffineWireTree.Solves t8155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8155

namespace W113Vega13.C00.N8158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2110cb6793026c2520b5a8,0x110101000201,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x106f7b8fcad442c4dff274,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013202]⟩,⟨2,0x7b626557a52357d8a79fc,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x67867524bf458302a21d60,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x6569f8f56e70b336057888,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x9a33575d6094b03a12ab44,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x1770a3de556a2eab14eabc,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201360130012d06]⟩,⟨2,0x1405eb8cf6a181d3b21acc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x30989d1bb9f95bff2b3744,0x110102000101,[.raw 2 0x35dffdd 8 0x13702013c020104]⟩,⟨2,0x368e6fab090ce30662f50,0x111001020011,[.raw 2 0x357dff5 8 0x13a020132022404]⟩,⟨2,0x1bdbb724168da82e17ef60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb9583248c671564de73d4,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a3d0a3b0f3805370530052f052e01270a2410190c1604142819]⟩,⟨2,0x53b2decf610df52890d0a8,0x1001010121100,[.raw 2 0x1f7775f 15 0x132021e3d01293c240a210c1d550b]⟩,⟨2,0x6a96578217e24bd62072a8,0x120001010011,[.raw 2 0x37fddf5 23 0x13d0201af37323105280227032646183216641403a911]⟩,⟨2,0x85b3f2d1dc5b83df5f3e0,0x1021110101100,[.raw 2 0x1f5775f 23 0x1af37323105280227032646183216641403a911013d02]⟩,⟨2,0xe1cd5fe2d06941acfbf94,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x1309a10d1825ba791817f8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8158.length) := [(0x2e0c2b4bc80535a20a96f4,13,53),(0x49534745f62b94265c0e8,14,14),(0x7aaf834a0c5f7b5c0fe048,14,19),(0x3d7cc7f7a2e19a4ee0ec,14,51),(0x87f9dc3d6b848648bc0200,14,53),(0x62c7214c8b970ce94e920,16,16),(0xd956d5a9eb60110eb56ec0,16,22),(0x3a3b8d6ebfced4babca18,17,29),(0x5cfa94a54b441aa8e9bac,17,39),(0x47bb5afff3954012baca3c,17,43),(0x483f88e1754b45274adbb0,17,46),(0xc729c7d90fd70271855448,17,51),(0x4553e0fedd1d5000bbccf4,18,46),(0x54be5690b88a20ae432dec,18,49),(0x72e736fa65b82a91b2c02c,18,51),(0x189313de30d42685f2ecf54,18,61),(0x2e3a8aba06f7c8d3075b0,19,19),(0x2c987bdc9a7b6684dd0f40,19,22),(0xb2560f51931f8e30b6f00,19,26),(0x6c5252d68dfff3ce85f628,19,34),(0x349283e45ca16a3fd8f668,19,35),(0x4ecc6804146b261163214,19,39),(0xaf329b41f416147f1026bc,19,43),(0x5cb1a6c0c888334509fd78,19,58),(0x22fc84a804223cc4d7cfa8,20,25),(0x62d7014d9259387a69ed0,20,39),(0x132b6c8391eeeb46627b0b4,20,55),(0x8d9ac2c61231006eaada94,20,59),(0x5a16a191ce0b2df901c508,21,36),(0x36ab7087a082055eeb1030,21,51),(0x6dca23dfd5f83275c707e8,21,59),(0x61f3e1ca7fa7c66e18aa20,22,25),(0x61288b054497434973a514,22,51),(0x11610575c128bcf65d1092c,22,53),(0x12599f4c4c42b35d63198fc,22,59),(0x33e047e60fcf8aa21a20a4,23,59),(0x238783e5a49c278c00cf40,24,39),(0x4cf003518d60fde01c9b58,25,25),(0x10e3ed9a3eec613f1563224,26,43),(0x3e95222de2faa437f5ad20,26,61),(0x4205dec1d911fce04ba6c,27,39),(0x3bef2468e711427a00e82c,27,61),(0x4bc561f7d70b4dd35ed6e8,28,46),(0x848fb4eb6f6ef2b5b3d40,29,29),(0x258dfa0107b96427b3f24,29,39),(0xf65ebb391243bbba065e8,29,55),(0x3ff8084811ee9931a2260c,29,59),(0x34c4d7ddadcf8a0d71e15c,29,61),(0x9805bd7f9d5c5edb5b6fa8,30,36),(0x1e320bfc4e70734267e3b0,30,46),(0x25282e6e4cd3871a33bfe8,31,31),(0x15a0a5d5652ed71063af18,32,46),(0xe7b4f473508d476289366,33,39),(0xe81482f3d8c282e01cc290,33,46),(0x10163f2dd9202107ec23e00,33,51),(0x81c31b462f249ef0d93800,33,53),(0x1e9ae3649dd385b36bf5228,33,61),(0x206f7bfa28d9c2d888b8ac,36,38),(0x194234ce611f40da9a7eec,36,40),(0xf007ff3c48da9153f8ce6,38,48),(0x8ec0ad4233926fd19808,38,51),(0x7aeded54b4f2ce9f9bb8,39,39),(0x95da1946dd0e189a6291,39,42),(0x4482658785e3e6432a52,39,48),(0x1c2e3ae6dd57704d09ccfd,39,54),(0x77dd6cb7c20dc0c2a3026,39,57),(0x24c40da2b3fe4269a9a3d4,40,48),(0x5bacdda329221d80c3d94,40,55),(0x1574940f1d257ba4d42ba2,40,59),(0x11d18166cc54c6af65482c,40,61),(0xa921e552e861b901a8a22,41,48),(0xe367aa2b718b02d6dc964,41,61),(0xacd4cc1c6c04c0d8fdc22,42,46),(0xc809a3b77f9a30215e8d8,42,48),(0x2d58b34975e45ea3b81da0,42,61)]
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
theorem conclusion : AffineWireTree.Solves t8158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8158

namespace W113Vega13.C00.N8160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,84248,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,87561,0x110101021100,[.raw 2 0x35ddf5f 10 0x13e020304012d020104]⟩,⟨2,400,0x110101021110,[.raw 2 0x35ddf57 10 0x13e0203020106012d02]⟩,⟨2,0x1972b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a25d,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,54857,0x1002110101100,[.raw 2 0x1fd775f 6 0x13d02013a02]⟩,⟨2,40625,0x1001210101100,[.raw 2 0x1f7775f 8 0x13d02013a022404]⟩,⟨2,8681,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,49105,0x1001210101110,[.raw 2 0x1f77757 8 0x13d020104013802]⟩,⟨2,24037,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,56246,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201360130012d06]⟩,⟨2,60271,0x110201010001,[.raw 2 0x35fddfd 8 0x13802013d020104]⟩,⟨2,53701,0x110020001111,[.raw 2 0x35fff55 25 0x135020f3e053c0a3b0a300f2d01272824041d0a1908182815]⟩,⟨2,76901,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1b3da,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013e0203020106]⟩,⟨2,12199,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,68254,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8160.length) := [(654,0,0),(1350,0,1),(1573,0,2),(1443,0,3),(1470,0,4),(1094,0,5),(1336,0,6),(1013,0,7),(1264,0,8),(1599,0,9),(1343,0,10),(1770,0,11),(1762,0,12),(666,1,1),(1221,1,2),(1381,1,3),(1310,1,4),(1322,1,5),(1506,1,6),(1313,1,7),(1414,1,8),(1325,1,9),(1443,1,10),(1342,1,11),(0x19c8c8,1,12),(0x4a72c1,1,43),(0xbb2fe,1,48),(0x1aa8b8,1,54),(0xc0c72,1,55),(458,2,2),(1296,2,3),(1239,2,4),(1776,2,5),(1561,2,6),(1918,2,7),(1648,2,8),(802,2,9),(1440,2,10),(357,2,11),(543,2,12),(672,3,3),(1397,3,4),(1182,3,5),(1489,3,6),(1168,3,7),(1344,3,8),(1408,3,9),(1420,3,10),(1469,3,11),(1469,3,12),(0x50e56,3,43),(0x29e118,3,46),(0x22dca6,3,51),(0x87ae9,3,52),(0x106c39,3,62),(669,4,4),(1600,4,5),(1382,4,6),(1597,4,7),(1519,4,8),(1068,4,9),(1353,4,10),(836,4,11),(970,4,12),(846,5,5),(466,5,6),(1630,5,7),(989,5,8),(1621,5,9),(645,5,10),(1504,5,11),(1439,5,12),(868,6,6),(339,6,7),(1157,6,8),(1896,6,9),(1753,6,10),(2626,6,11),(2396,6,12),(753,7,7),(876,7,8),(1806,7,9),(556,7,10),(1807,7,11),(1685,7,12),(545,8,8),(1786,8,9),(1223,8,10),(2075,8,11),(1983,8,12),(356,9,9),(1788,9,10),(460,9,11),(561,9,12),(835,10,10),(2299,10,11),(2147,10,12),(45,11,11),(344,11,12),(225,12,12),(19953,12,39),(0x139fad,12,43),(0x2a7786,12,53),(0x31302,12,58),(6365,14,39),(32752,17,46),(0x2ddcb,18,49),(0x2e19a,18,60),(46503,18,62),(59420,19,60),(30131,20,39),(0x20093,22,36),(72658,22,43),(0x477fb,22,51),(0x36246,24,36),(9740,24,39),(0x2296e,24,53),(16475,26,39),(56570,26,53),(0x33a01,29,35),(8088,29,39),(97678,29,48),(0x31df7,29,53),(0x3aee0,29,55),(0x2adac,29,56),(29920,29,57),(15929,29,58),(0x1ab2a,32,46),(0xb9a18,34,48),(0x5348b,35,51),(0x6fdce,36,48),(0x110471,36,50),(0xd8b0b,36,55),(86567,36,57),(0x8133f,36,62),(15467,39,54),(6327,39,55),(29430,39,62),(0xa2b8e,43,46),(0x2b966,43,53),(0x31df5,43,57),(0x9bbff,43,61),(0x3160a,44,48),(0x54bcb,46,46),(27940,46,47),(0x7420b,46,52),(0xcfedd,46,55),(0x66d5b,46,56),(31276,46,57),(0x315c0,46,58),(0x21057,46,59),(0x4ee50,46,62),(0xb3e3d,48,62),(0x286d3,51,54),(0xb460d,51,55),(0x21cbf,51,57),(0x22e14,52,53),(0x8c857,53,53),(0x2116b,53,55),(35771,55,60),(0x845ee,55,62),(0xec450,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(745,![10,-2,-23,2,-11,12,23,19,18,-26,17,-40,-33]),(949,![11,3,-13,8,-5,-30,40,-30,9,0,32,18,15])]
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
theorem conclusion : AffineWireTree.Solves t8160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8160

namespace W113Vega13.C00.N8161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xefb19bad77ff31c34b816e4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0x58b75b47f2afde70b8c17e8,0x1001010101112,[.raw 2 0x1f77757 10 0x13e0136013206013802]⟩,⟨2,0x32cdd9022f12f65078d4bbec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x51716967bc1e3ead6f60c6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x4c065125fd4c5dfe169cf4c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x1f53aaabff31f07d253bea74,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0xdaf26a5da4bc0cd4d5782b4,0x110201010001,[.raw 2 0x35fddfd 8 0x13802013d020104]⟩,⟨2,0x115ae0c4ab3aeb087a8eeeea,0x110101010002,[.raw 2 0x35dddff 10 0x13802013e0136013206]⟩,⟨2,0x252ef48ab33f69ddfe3825a,0x1001210101110,[.raw 2 0x1f77757 8 0x13d020104013802]⟩,⟨2,0x196624815bd643b8bc53417e,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013c0136012e020108]⟩,⟨2,0x79ad1f7e43331baa30f173a,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d020104013c0136012e06]⟩,⟨2,0xab460ace6b44535e5498302,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x141905d5c18bf411158317e,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013202]⟩,⟨2,0x671b6f77ad54e1bcdbd0698,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013a02]⟩,⟨2,0xdd2490d42ab7c49b96c4ad2,0x1002110101100,[.raw 2 0x1fd775f 6 0x13d02013a02]⟩,⟨2,0x59feb87e75b39ea3e20e30c,0x110101201100,[.raw 2 0x35ddf5f 12 0x13c0136012e06012d020104]⟩,⟨2,0x6fdbe182269a4e86a7e6586,0x1001010101012,[.raw 2 0x1f77777 32 0x13e023739019b37018234322f012a282114202a1d14191e180a150a1102cf19]⟩,⟨2,0x11afba8d1aee423c7904fa6,0x110010001112,[.raw 2 0x35f7f57 23 0x13502053e0a390f370a300f2d041d0219021402131913]⟩,⟨2,0x1acc600f229dcac1f92843c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x61c6081fdc61934d2c78f42,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3a89ef024d630d1c4c5b14,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x5650c53318dab655253df54,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3ba00a731da0181e21b96fe,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8161.length) := [(0x26bf1b0c60a23ed0771d5e84,1,39),(0x5bf7619de85302aacd55e16,13,55),(0x2b4ce2efbfa99c43e0c55872,13,58),(0x453cc5a6f51798a31f58a88,13,59),(0x21c8729bab4747ab0d728838,13,62),(0xc0aa49056d86e7bf03376ec,14,14),(0x4fc086fbbd8ba7501411e0da,14,51),(0x8b5a7665126bcde72d9c5dc,15,46),(0x684d6537d1ec62c4df6d39a,15,62),(0xf412ac6b13dda689bf3859a,16,50),(0x152f80818aa45b4cc671b446,16,57),(0x299175ab4e11e9669fcca8d2,18,51),(0xede46de11342fecda245ede,19,43),(0x27d6d6d9f2e0bc0e5365ad2e,19,50),(0x1f9ca636151896efb19e3d80,19,57),(0x5c9a66ece2c6245c59d35bda,19,58),(0x31a81ec301e9c785bb09c7c,20,25),(0x1e3906d3a01faeb88db5500,20,39),(0xf31b27f2b582089e9a562fa,20,43),(0x2efb49b323c24cbfe1dfccbc,20,55),(0x269201d8dc9c6dc40c55ac54,20,59),(0x2727b174fec2bc9ad1215e8,21,25),(0x46e1f1a1f032247452230e0,22,35),(0x1325b6cd5d00c9be03ed36cc,22,51),(0x17a50015af7975847a32e992,22,53),(0x86d914906e11ecbcfe4dabc,24,25),(0x61d4727abd99bbb8e3172ce,24,39),(0x568a8c1656ef578c1772a5d2,24,46),(0xa5ad22f754c6fd754dbb5b4,25,46),(0x81bf819bfc4a8eb10fac3ec,26,35),(0x2a0f3196320d89500a21473c,26,43),(0x35de69904bc0041acf14e1c,26,46),(0x23843ef883599296f0bb16ee,26,57),(0x6344b208bc668b95a103ad02,26,62),(0x1d506adf6e8c21f0e5c1dc48,28,36),(0xfa50189ce0c9b43bd5e375e,28,57),(0x26f4a47199e45b54dd16b60,29,29),(0x18f704de8dcb026b447f8dae,29,56),(0xd98b5c66e1e072671cac400,29,60),(0x1e9630a1ffb4ac3f83a959c0,30,46),(0x9241d049667e9a010396e08,30,48),(0x1ad8d4bf1e3d7b4448c9f55a,30,55),(0x4d1fedab91a70283c598a3c,30,57),(0x2dfa0973f2ac0e510a4468e,31,39),(0x20ff046b5092d194180fd67e,31,55),(0x184f62c9e66ec02f2eef865a,32,43),(0x62629b9ef3d87089535b6940,32,46),(0x7debbea5e4e2ff9396aeffa,32,57),(0x9cfab68ff0bed0ceb3228e0,33,33),(0x89be1b28d5c526f994a06168,33,51),(0x1b8869893155fcd9caabe1ea,33,62),(0x10eb6361ed2aa078d9fc1b3,38,48),(0x28056245044323835bb8f1,38,55),(0x40192c006cd959676461c74,38,62),(0x1f4b2c4ab938eff61247ec,39,39),(0xe106812259e3d7fccda31e,39,50),(0x2620139ec08cf1b9e54e35a,39,53),(0x2f51aa6b32ea4d9dc3174f5,39,57),(0x5a38c6226e50208509b3a63,40,48),(0x1c4fc8ae9b466dd725ce2f5,40,51),(0x1a362fc2f0cf32a76da984f,40,56),(0x26bf4b46ef6fbce70cf02ad,40,60),(0x1fbc2b45096034082891c07,41,55),(0xd08d12c159d988a6c28a46,43,43),(0x46df3015ea40ad082a56a06f,49,62),(0x2bd35a01dce28e9ce667f995,51,51),(0x26b550634b7971e891ffefe8,51,59),(0xd5ac7f790e378956ed7369d0,52,62),(0x4ed764a9e559b509587b310a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8161

namespace W113Vega13.C00.N8162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb1572dfd359918efe,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x1a4aa872ff22c5854,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb936b5f4c918ba460,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10950c78ea8053b2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1ce6cd31f6a03780e,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138020104]⟩,⟨2,0x655cb028062661cee,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x7d3b74d2e64c02250,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x26e92884930d3d2b8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0xd73fb751f23644ae,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x6b379335c02fae2c6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x5a044f27994c6db54,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x2982513fed287254a,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8162.length) := [(0xd6015bbee3458c4e0,1,14),(0x22ac7045766276fa68,1,17),(0x628eb8bb8db13135e,3,38),(0x118ca498771ef0be76,13,48),(0x8ff68dc67bc0d7db8,13,58),(0x5268badba6d4dd5a,14,39),(0x7adc92d93c9123eec,14,51),(0x38114e414e145d2c4,14,60),(0x5443861c111e29f18,15,48),(0x995199a69db78db78,16,57),(0x13cc784e322ed910a,17,51),(0xcf1cd7d1cb63a2fe8,17,60),(0x5cf4458b5306528ca,18,49),(0x10ae73f2c1f8431ab8,18,50),(0xa3a2a604a12d022dc,18,51),(0x1bdecb6fadf6c3cd8,18,57),(0x2d4153dfc85e01734,19,58),(0x51ba807afa49d6132,22,43),(0x9b9052e325651770e,22,51),(0x3b04b079a3f3cbd30,24,35),(0x22d4c362d12edc9e4,24,39),(0x164a2073b5856faa84,24,46),(0x17b40b84988077ba4,25,35),(0x975f40f26f761b638,25,49),(0x2158693ed80f839bbe,25,50),(0x24f1d686d253b2b9e,26,43),(0xf2b061657d98ac36,27,39),(0x126d9542806271da6,29,58),(0x4eb2086e3a8db61cc,29,60),(0x1cd999f12cc26e9e,31,39),(0x388769579de8af1f2,31,59),(0xe462acc1fbd804a30,32,36),(0x157419e200e9a1490,32,46),(0x10560725cf94dfab32,32,48),(0x90474645a10b3518c,32,59),(0xface27b04a5a3b204,32,60),(0xb05a7f175f17f75a,33,39),(0x2485d8c2058432cde,33,46),(0x2d253788d004d3a928,33,48),(0x12c0f41b31ebe7b094,33,51),(0x202ab166270c6d30a4,33,53),(0x1e5954fe7e890ae330,33,60),(0x6cd31eaeabac628f76,35,43),(0x34cfbad0027a5cd026,35,49),(0x1a6b60a98708cb56c8,36,46),(0x13b0d6f617e7432c96,36,49),(0x1328a6743b1d9bbef6,36,57),(0x24e1156f35fbad4a6,38,48),(0x15ea921e08ddf1473,38,60),(0x121876065cc727ed,39,39),(0x9148df50310ad4cc,39,43),(0x12f0c27f0b93769e7,39,52),(0x89f50d300392d2e4,39,55),(0xc54782d9c74d45d2,39,57),(0x19c433e85b6e2af35,39,60),(0x1b4b4ef0fc148658f6,43,43),(0x267f73c3b713b983f2,43,48),(0x41785bf4a277f7867b,46,49),(0xd853a7d59cee79de9,46,52),(0x478563a6641695d61,46,56),(0x10ed593e1a20863e89,47,58),(0x622f20aef4c280c2e,48,49),(0xc08fdd5fe56426309,48,51),(0x1151b0713cbede7e14,48,52),(0x36fc3a42210439da6c,48,56),(0x11939d3e39480ca5ec,49,56),(0x83501031ce534a015,49,59),(0x2544b4432771360ffc,50,53),(0x287144e1a9956b1549,51,51),(0x1ef00fd098edb7e5ec,51,53),(0x556e7a0af1c705c2e,51,55),(0x29cb20619ff6583dee,51,58),(0xa5bbe157d2cfdd4db,51,59),(0x3a393d25440a40b29d,52,60),(0x15c70393d32adb0544,53,53),(0x26eec9bffe7c834ee1,56,59),(0x80846390d537128df,57,60),(0x9de0ba6bdb279e9ec,58,58),(0x21d60254e815238d3a,58,60),(0x2e508381d0c43d3f1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8162

namespace W113Vega13.C00.N8163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4b948cadf76fbda2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbc243c418a841b2,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3a0539053405330531052b0a240221041904180a011917012c02]⟩,⟨2,0x30a22b527c5a22da,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138020104]⟩,⟨2,0xac1ba1f6403faa0,0x110101001102,[.raw 2 0x35ddf5f 12 0x1370135013006012d020104]⟩,⟨2,0x23c4d39e535bf1ce,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135013006012d02]⟩,⟨2,0x26119ca95881c48,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x38dea2aa4d0e9dc6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1005c5b509d14d26,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360135013006]⟩,⟨2,0x17b4ee1b0a53a90e,0x110201010001,[.raw 2 0x35fddfd 10 0x13802013a0209020106]⟩,⟨2,0x1239db0e9b39fe60,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x70c52acd9c417f8,0x110101000102,[.raw 2 0x35ddfdf 12 0x1370201350130012d020108]⟩,⟨2,0x843aae939334820,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x6fdfeae19fda696,0x110210000111,[.raw 2 0x35f7fd5 23 0x193a053605350a34052c0a22081d020e14011413013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8163.length) := [(0x4ef433e2412a5c84,1,33),(0x21e91d115455392,1,39),(0x1e685817b519add8,2,39),(0x5fe33434f5b31c0,3,38),(0xf714320495174ee,9,39),(0x343b70745fc259a8,12,33),(0x9f69c13bdc33a832,12,51),(0x7809c7e031bc4106,13,48),(0x2b7a2dcb6b40154,14,14),(0x600392fe9c9531f2,14,51),(0x783dd441b36e7dd0,14,53),(0x471d1a8dc985f874,15,48),(0x93d26ae17cae0108,15,53),(0x2a203c439842b8ca,16,53),(0x91e5e38bf9a15b4,16,57),(0x1292e962cb6248f8,17,29),(0x24cd275ecb97ae94,18,49),(0x103fefb04155ffa6,18,51),(0x86bf3f66ed7013c,18,53),(0x1dc7b3f67d9199d6,19,43),(0x16dd5dfe376092d0,19,46),(0x36da1ad45a3c02d0,19,50),(0x84ae32fa1f2bbfa4,19,57),(0x4c204c26d188a4d6,20,58),(0x5ddae75ba66884,21,44),(0x142cd06ed3102298,22,32),(0x2952568e1e0068a0,22,55),(0x7e5f90c512547b8,22,56),(0x72d77361c721976,22,58),(0x143fb70b770df4b6,23,53),(0x6fc433bc42c798c0,24,35),(0x4e4491e7a11062a,24,39),(0x1e1716aaa62ca4ce,24,44),(0x51a017365dc51966,24,46),(0x6862cd291fa3a58a,24,58),(0x18d1db5305338364,25,32),(0x23897fa1e1f0f8c0,25,46),(0x3629451c55ca179e,25,50),(0xa65a0ebb0a7d9338,26,35),(0x259bafb050109840,26,43),(0x4c9d1cb5768db38c,26,46),(0x5cba40055832532,28,46),(0x5fe08630597f35c4,29,29),(0x62aba1ffbc47d18,29,32),(0xae8eeebc348bfd68,29,35),(0x138ef2bdd1b7b316,29,43),(0x9db37cd91bf3a04e,29,46),(0xc6956c0d7d269a0,29,48),(0x2b521b9b360d11f4,30,48),(0x1ff206dc15ec2462,31,53),(0x1d5aac0f9c400644,31,55),(0x124c7516801fe338,32,44),(0xe2bd7e34ea5d4c36,32,46),(0x10079f4fb887c7c4,32,48),(0xbaca364ab22da1d2,32,58),(0x6fea83c7f48291f6,33,46),(0xc0b8ab0c0049d33e,33,48),(0xa346218801d9ac1c,33,53),(0x1d16c493fe59e446,35,41),(0x58d0f44ab620ab60,35,52),(0x3c82a39b41d551d,38,48),(0xa64226964bc5bc8,38,58),(0x2959a2936d0bd7,39,39),(0xa9239e7a6035be2,39,54),(0x18d77bb506b57eb,39,58),(0x2825859ca4243e8,40,53),(0x241499fe7667e94,41,48),(0x2cad6343a8e83cc,42,53),(0x118da084c30f33db,43,43),(0x69988acb9e26ed8b,44,50),(0xcc588c7817b7e62,45,49),(0x922de76c6c099c7,47,47),(0x33bd0b8122bd1362,48,51),(0x13e9b2fcf2ccfff5c,48,56),(0xc8a426ee97563884,50,58),(0x64a3803e9f5e7bfb,53,57),(0x17d6bd79f8139fe3,54,54),(0x3a9488098220548a,55,55),(0x652c453241185656,55,56)]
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
theorem conclusion : AffineWireTree.Solves t8163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8163

namespace W113Vega13.C00.N8164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7aabb010fa5c60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x680e56aaaf8c20,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135013006012d02]⟩,⟨2,0x1f03e2e6220ed4,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350130012d06013602]⟩,⟨2,0x3bb75f4385b54c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0x2de6f777c65c48,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x22b3df794a1798,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x15e3eea0e0a64c,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013802]⟩,⟨2,0xce47bd704b36,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0xe5153b5a74f6e,0x110210000111,[.raw 2 0x35f7fd5 21 0xf3914360535053414240219061802101911013002]⟩,⟨2,0x110a50010b691c,0x1001201111000,[.raw 2 0x1f7d57f 21 0x130020f3914360535053414240219061802101911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8164.length) := [(0x13069923ff930,1,13),(0x11c52a23402bae8,1,14),(0x134d5b55c177150,1,17),(0x63a440a44e7888,1,29),(0x10296a25752010,1,32),(0x11c3eecd270ab3c,3,49),(0x1ea0cf1efbc0848,12,12),(0x10ec0f5c4e2efc0,12,13),(0xba16074c679098,12,29),(0x1df6b42f1344538,12,33),(0x656a25f6dd3290,12,43),(0x9181999835fb5c,12,49),(0x5a4e48e3a2df954,12,50),(0x48a1762ba1cb98,12,51),(0x13d4816143c845c,13,48),(0xe0f08877eaa818,13,57),(0x1d0e31b161809c,14,51),(0x1877095124e728,14,57),(0x1727171b18228c,18,49),(0x371fabbcdba074,18,51),(0x46f0d1a8c4ef8,21,53),(0x7888ab5822c4f0,22,36),(0x257cb0af84e9bc,22,43),(0x69d0bb46710340,24,35),(0x117b86adfa3844,24,39),(0x9fd57c34687178,24,46),(0x10fa5d7437bacca,24,48),(0x51295af22cee54,24,53),(0x380112fb5d9160,25,35),(0x201fc84650b90c,25,43),(0x13de33d946d7c4,25,46),(0xcbdb84f96ce0,25,49),(0x12ce63cde0c0b0,25,53),(0x8d463b583658f0,26,35),(0x4619ed31b49960,26,43),(0x731a667c705010,26,46),(0x1a486bb78f6468,29,46),(0x10474fc7920ec8,29,57),(0x25278c8e546f20,30,36),(0xba9779c49bdf8,31,36),(0x2ac975f4a5ce8,31,39),(0x2faedd05d15400,31,53),(0xb704ea50de6150,32,36),(0xe1937cc009245c,32,46),(0x10a323aba50ab9a,32,48),(0x383acef6ea8494,32,53),(0x88dec786f0b800,32,57),(0x7bca1339b615c4,33,46),(0x8ff8ac8dfa955c,33,53),(0x52f856f9876c70,35,36),(0x2131e1eadc9cabc,35,43),(0xb1fa4c0bab3624,35,45),(0x2ce8d921b625b68,35,49),(0xa50daad27d598,36,39),(0x1a80adc776133e0,36,49),(0xa52c4c59de1e18,36,50),(0x21d5d76fea13de8,36,53),(0x7eef8080f914,38,48),(0x8a9affed06dc,38,57),(0x84bb87a076a8,39,39),(0x33c657ca29420,39,51),(0x14f847cf39ce6a,39,54),(0x191e8d8fc986ba,39,55),(0x9799737a889eb4,43,43),(0x1e416edd8aed3a1,43,48),(0xaa3ea5cb47a428,46,52),(0x43bd5b8b4d7c6c,46,54),(0x21154a1ad467ec,47,47),(0x1d920d4ca6134a7,48,49),(0x1e783ea089bcb52,48,51),(0x9a48135fc170a5,48,52),(0x21f8a8fdb30349d,48,56),(0x14f247894d922,49,54),(0x81da38e255dd82,49,55),(0xf6ecd0e2636360,49,57),(0x226c982cb734fe8,50,57),(0x2d0ab7fe91aa684,51,53),(0x7b3e2c54cd3d88,51,54),(0xc736d69d38afb4,51,55),(0x10f73e2a62cb764,52,57),(0x1643016bf30f14a,55,56),(0xbc49c2ecdf3d82,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8164

namespace W113Vega13.C00.N8165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf9012f5cc876d28c,0x2001010101110,[.raw 2 0x3f77757 6 0x13802012f02]⟩,⟨2,0xeb0132cfa3c45196,0x1001010101210,[.raw 2 0x1f77777 25 0x138020a37053605340532052f02210220021d021902181415]⟩,⟨2,0x87bad2b85ae2d56,0x1000210101110,[.raw 2 0x1ff7757 23 0x1380224040a37053405310530052c061d021802121411]⟩,⟨2,0x18436ea679a63b6f4,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360135013006]⟩,⟨2,0x13d9b4a19cdfb6ea8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x5b6252f329166a7c,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x67d659a95630e40a,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135013006012d02]⟩,⟨2,0x82a28a664bbf3eec,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013602]⟩,⟨2,0xfcc27b45c3a5714a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1f8c3c3878a42aea0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3191a5b32e254d0c,0x110101001102,[.raw 2 0x35ddf5f 12 0x1370135013006012d020104]⟩,⟨2,0x4007852f51e6ade6,0x110101010201,[.raw 2 0x35dddfd 25 0xa37053605340532052f02210220021d021902181415013802]⟩,⟨2,0x578f12ab430a0a38,0x110121010001,[.raw 2 0x35dddfd 12 0x1340130012c022408013802]⟩,⟨2,0xee5713afb26d904e,0x112101010001,[.raw 2 0x35dddfd 21 0xa37053405310530052c061d021802121411013802]⟩,⟨2,0x633cbd182c6eeab8,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x40a5baa505bbaea8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x8a784c689ab8472a,0x110210000111,[.raw 2 0x35f7fd5 27 0x3c3819370a3519340533052e0f2d0f2c6424121d02103217013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8165.length) := [(0x17007d1cb3fb1f1c0,1,24),(0x31f329f91c5115c88,3,32),(0xcc65a9d589860ac,3,40),(0x97ed5ee947f93418,13,29),(0x4d86c252379b29b6a,13,51),(0x1c03a8cb8ac793b62,13,55),(0x96e2bbdf2d863fca,15,46),(0xd3318a1fd09a69ae,16,55),(0xb5b126f2fc199cf4,17,47),(0x2c72f06a077c2f9e0,17,56),(0x21501d7bf1f1378a0,18,43),(0x17165be25108dd260,18,47),(0x21501d7bf1f1378a0,18,49),(0x36af3c606797b8b6,18,51),(0x3181aa0d0b46e7dd6,18,52),(0x1c1dcc6edd32c8e4,18,53),(0x557556dad10d1998,20,56),(0x5b8609647241fb06,21,55),(0x2f343d3cca9c43b86,22,51),(0xe6e9347e87801090,23,25),(0xd1ef3226c1f266ac,23,53),(0x1de4327b6b5aa8ab0,24,25),(0x7daae2b073891228,24,29),(0xadff4bc1dbbfb376c,24,36),(0x89ba704c55eb202,24,39),(0x4583c2278e26a260e,24,46),(0xdff805cd470c96bc,25,25),(0x1383bc58ace426646,25,55),(0x3c1f3714416bd1d0,26,56),(0x10803a430f0b2dfc8,27,36),(0xe2b416d3df74fa24,29,29),(0x6213d79ae4601858,29,32),(0x3dc86223e45f1c3e,29,39),(0x2bc94976c422c82d0,29,43),(0x1b5390499403b4fb6,29,47),(0x523d58b2129dca18,30,36),(0x8321a4de8aff1934,30,48),(0x26c737e07031259d4,30,55),(0x2f525105f3f0faa8,31,31),(0x34faaa493d730af72,31,53),(0x198f36a6f46732186,31,55),(0x5f005b8cfccf60b6c,32,36),(0x11a5d662f08f10886,32,46),(0x11393feba1dca09f8,32,48),(0x509625205ac7025a,32,56),(0xc4195c90449b3df4,33,36),(0x11ee3bf6902e48166,33,43),(0x831d8ebc098b5aaa2,33,47),(0x318206773ddd6c06a,33,51),(0x1ac487571707e9fd0,33,56),(0xa7cd75cfaecffc4c,36,38),(0x13bd189d324bb163,38,44),(0x5ecc518057bc4856,38,46),(0x7db5acf4084cb46f,38,48),(0x7485e87fe133a033,38,56),(0x6493dc4ec83428d6,39,51),(0x70ac5939dd831272,39,55),(0x6df364d5d9c0e90b,40,48),(0x1ab51033013eb39a,40,49),(0x1e7824871eb05a4d,40,51),(0x7e49c25fd09618c3,40,55),(0x1eac9fb347042e5a,41,55),(0x157dcad5e819720a8,43,46),(0x4893e1b6e3606ea6f,43,47),(0x43e9d742bf6de2382,43,48),(0x3c3ef9cf2f5350d4f,44,49),(0x22dd48cc1c5bfaf82,45,45),(0x3c3ef9cf2f5350d4f,45,49),(0x364473153dcc39cd0,46,46),(0x378dd6b209f0d947f,46,49),(0x1b651c29c15c1e431,46,50),(0xbff467c5abbd377d0,46,52),(0x70377eb01fd9fa53,47,47),(0xd4fe89727d98bd20,51,53),(0xcc631723c7780384,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8165

namespace W113Vega13.C00.N8171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf221217,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0x8d90788,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x40653c9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe1c6c66,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x1f3233d,0x1001010120110,[.raw 2 0x1f777d7 8 0x139020104013802]⟩,⟨2,0x12ec432,0x1001010120100,[.raw 2 0x1f777df 8 0x139020138020104]⟩,⟨2,0x57d7d5c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x19621c4,0x110010021111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,0x6373857,0x1001101120000,[.raw 2 0x1f5d7ff 10 0x1350201340203020106]⟩,⟨2,0x110314d,0x1001100120010,[.raw 2 0x1f5f7f7 10 0x1370201340206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8171.length) := [(0x965d8,0,0),(0x12cffd,0,1),(0x12cb73,0,2),(0x12cc6e,0,3),(0x12c99d,0,4),(0x12cfed,0,5),(0x12cb6b,0,6),(0x12cc82,0,7),(0x12ce02,0,8),(0x12d09d,0,9),(0x12caf5,0,10),(0x12cb3a,0,11),(0x12c643,0,12),(0x503051a,0,51),(0x96847,1,1),(0x12cf28,1,2),(0x12cc52,1,3),(0x12cf5c,1,4),(0x12d0a8,1,5),(0x12c7dc,1,6),(0x12ca15,1,7),(0x12d03f,1,8),(0x12c374,1,9),(0x12ca08,1,10),(0x12c757,1,11),(0x12cad0,1,12),(0x18534f4,1,14),(0x16b27f7,1,39),(0x41cd2a70,1,46),(0x965a5,2,2),(0x12cc79,2,3),(0x12cc82,2,4),(0x12cd50,2,5),(0x12d374,2,6),(0x12cb13,2,7),(0x12c8f2,2,8),(0x12c7d3,2,9),(0x12cffe,2,10),(0x12cb85,2,11),(0x12cfc2,2,12),(0xd868e8b,2,44),(0x760d12b,2,54),(0x96638,3,3),(0x12cc8a,3,4),(0x12cc88,3,5),(0x12cc7c,3,6),(0x12cc8e,3,7),(0x12cc88,3,8),(0x12cc66,3,9),(0x12cc5f,3,10),(0x12cc69,3,11),(0x12cc4f,3,12),(0x1b6983e0,3,18),(0x51de9b91,3,22),(0x31a4da5,3,28),(0x1072fef7,3,29),(0xd7eb077,3,47),(0x8d148f15,3,52),(0x85dce019,3,53),(0x3daff071,3,54),(0x82980796,3,56),(0xc5181bec,3,57),(0x9626d,4,4),(0x12ce86,4,5),(0x12cbd0,4,6),(0x12d283,4,7),(0x12cb3c,4,8),(0x12d7ef,4,9),(0x12c9c2,4,10),(0x12cd85,4,11),(0x12c5ee,4,12),(0x962d1,5,5),(0x12cee6,5,6),(0x12cadd,5,7),(0x12cd2c,5,8),(0x12ca9d,5,9),(0x12cec6,5,10),(0x12cb5b,5,11),(0x12cf54,5,12),(0x96111,6,6),(0x12cf1f,6,7),(0x12d18d,6,8),(0x12c8a2,6,9),(0x12c770,6,10),(0x12cc37,6,11),(0x12cd32,6,12),(0x2ddc3f72,6,55),(0x9611d,7,7),(0x12d1dd,7,8),(0x12c226,7,9),(0x12d1a5,7,10),(0x12cb90,7,11),(0x12cfc1,7,12),(0x961c7,8,8),(0x12d255,8,9),(0x12ca69,8,10),(0x12cce6,8,11),(0x12cc64,8,12),(0x9610b,9,9),(0x12ce72,9,10),(0x12cbbd,9,11),(0x12cfaf,9,12),(0x9646d,10,10),(0x12cde5,10,11),(0x12ccd4,10,12),(0x966f5,11,11),(0x12ce3f,11,12),(0x96558,12,12),(0xa10c00ba,12,43),(0xc31a901,18,43),(0xaa435b4,18,49),(0xaa3b38f,18,51),(0x281d916,18,52),(0x7c5e2e1,18,58),(0xf9f09e,22,39),(0x1a3d1cde,22,43),(0x2568b04d,22,51),(0x1305e8c9,24,36),(0x13a3b3b8,24,46),(0x14b966b,24,54),(0x7f5ddc,25,43),(0x4bd7413,25,46),(0x19fdda3e,25,51),(0x86927d,31,31),(0x677a4f8,31,33),(0x330906a3,31,46),(0x1123bf08,31,58),(0x5394f1,33,39),(0x367331a,33,46),(0x21a4df0,35,39),(0xe2c5ed01,35,55),(0x20f6120f,36,53),(0x2d540959,36,55),(0x5a322e17,36,57),(0x5d13450,36,58),(0x15fd607,39,52),(0xd2817b,39,57),(0x164538d,39,58),(0xfa30325,43,46),(0xa1b1a63,43,48),(0x210a137,43,53),(0xa498546,43,54),(0x2927037c,43,55),(0xd14bd2,44,46),(0x93e52ba,44,53),(0x1c116309,44,58),(0x17aab3cc,46,50),(0x88045db,46,57),(0xaf2bba7f,46,58),(0xa706be9,48,49),(0x15063c41,48,55),(0xb01937,49,53),(0x2d16e2,51,53),(0x62f8eb9,51,55),(0x3b881095,54,58),(0x11c709c1,55,56),(0x56004410,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65840,![8,40,14,0,-8,13,9,4,19,-27,-6,-29,-15]),(0x5c4d4d,![3,-2,0,0,4,-2,-4,-1,3,-3,-1,-1,1]),(0x20818,![33,-20,5,0,40,-22,-38,-11,27,-31,-12,-11,13]),(0x224a991,![4,0,1,0,-1,-4,1,1,-2,-2,3,3,-3]),(0x30c7bc,![3,-40,-20,0,10,-4,9,16,17,7,-16,-2,-7]),(0x677fe,![12,3,-27,0,30,-1,24,-37,13,-40,21,-16,5]),(0x113ea0,![34,20,-21,0,11,-37,30,26,-40,19,0,-3,18]),(0x8bf19,![0,40,-2,0,-13,-4,34,-23,16,11,29,-20,-32]),(0x46c7e,![2,-15,-12,-2,-9,31,7,32,11,5,-27,-18,-40]),(0x2c39f8,![5,-40,-20,0,12,24,-8,20,-9,-9,-17,-7,3]),(0x57364,![40,13,-39,0,32,-15,-1,-17,12,16,-7,-16,-30]),(0x4b9b7,![6,7,-1,0,-8,-24,6,2,40,8,4,-13,-21]),(0x12ca3b,![9,-29,-21,0,21,16,-14,14,10,17,-40,-11,-11]),(0x8a622,![17,-22,-21,0,40,-17,14,-40,10,-27,12,3,12]),(0x3fd2d,![9,13,-34,0,5,-14,34,3,-28,40,6,6,-9])]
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
theorem conclusion : AffineWireTree.Solves t8171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8171

namespace W113Vega13.C00.N8172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xcda999f553917641cb5a,0x1001010120100,[.raw 2 0x1f777df 8 0x139020138020104]⟩,⟨2,0x29019910f8016d2cd0d00,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13902012c0224020306]⟩,⟨2,0x19e9c53a3435ac1e1a912,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b021e3a19380536053305300a2c01270c0e0a0d4113]⟩,⟨2,0x328ff32dfe87070dbdce6,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x120a05e97fa0fcf733fc8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a61cb4fb1de1eba3c7c,0x110101011002,[.raw 2 0x35ddd7f 8 0x13802013a020204]⟩,⟨2,0x167fefd9111304327acd4,0x110101021001,[.raw 2 0x35ddf7d 8 0x138020139020104]⟩,⟨2,0x29097c6dbb8330cabeb3c,0x1001010100012,[.raw 2 0x1f777f7 8 0x13a020138020204]⟩,⟨2,0x22550720c2cb010a780ec,0x1001010201011,[.raw 2 0x1f77f75 27 0x13a02030405370a3614350f34052e0a2b0820041e041b04152315]⟩,⟨2,0x1efff5fd1558f4cd183c,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x135020a3a05340533052b0221041f021d02140a030f13]⟩,⟨2,0x12e62e612043cb8237d8c,0x1000120110100,[.raw 2 0x1fdf5df 10 0x139022404012c020304]⟩,⟨2,0x2d31a5373ae66dcd76cc6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x178d71b2a0fdf3aa4da1c,0x110101210100,[.raw 2 0x35ddddf 27 0x5370a3614350f34052e0a2b0820041e041b04152315013a020304]⟩,⟨2,0x1bf282a98570f1ad2d614,0x110101011102,[.raw 2 0x35ddd5f 8 0x138020204013a02]⟩,⟨2,0x11398d7fee3fffc0132a,0x1211011000011,[.raw 2 0x1d75ff5 23 0x1e3a19380536053305300a2c01270c0e0a0d4113012b02]⟩,⟨2,0x2307ca7e78be02c8238a6,0x110210001111,[.raw 2 0x35f7f55 23 0xa3a05340533052b0221041f021d02140a030f13013502]⟩,⟨2,0xe60e546f7b0452e4efc0,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x4ddfcb375ff72449ec2e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8172.length) := [(0xa8e0927e0136fc5e20b2,2,39),(0xd9c7a23ddb91854ffe7b8,3,13),(0x1cf925c14947bd869bdbc,3,29),(0x7ded6a955c7cb6a321a,3,40),(0x951d52fc5ca63867b2878,13,48),(0x73ada0bc33411313442a,13,54),(0x62b6fe1b3fe9367b8d3f2,13,58),(0x136acb1400fd30600078c,14,14),(0x733a68e5aaacae1a39672,14,44),(0x83fc3f0603e0d1cdce4c,14,51),(0x1d4b563d7b4ba6e594864,17,43),(0x235ca54b082ffa8bb80dc,17,53),(0x8bfe58c12c59a245b6988,17,54),(0x308fc69c1e2d8ac58659c,18,52),(0x5b0281323edffde64362,18,55),(0x3f596d14b856f5f7f2b4,18,57),(0x9d1db6698ae38d2c9314,20,43),(0x315d48beeb510a03cfe42,20,58),(0x3dc43de3f10fd656cc852,21,51),(0xfa7842114842c19e69d0,21,58),(0xc1f330b2a80c94303f04,22,43),(0x12c37d08c8b6798a29a8e,22,51),(0x5d93155e9325d5a1340e6,22,58),(0x1f2fa9b647d08ab3b7cfa,23,52),(0x6428e0b78406966adaa10,24,36),(0x1e236e29590762dd0ef14,24,46),(0xe60bb45aaabc457b3a312,24,48),(0xd9097ddd6274eb9b10b2,24,54),(0x499a0771843a04637a8,25,46),(0x42e2122b04d01fab854ce,25,53),(0x5f3c4a8429ff998084f78,26,43),(0x9e4c948fdcb840ac53cc8,26,51),(0x15ae6d32969e4803fbb92,26,54),(0xe413eed7a4a2929c64ec6,26,58),(0x1b7a6458d2683cee959c,27,31),(0xc1494a52a6a6708dba16,27,58),(0x12b4929645fc357a25f78,29,29),(0x103fb0aea08006cac105c,29,48),(0xce26cb9e8ddb986de384,29,54),(0x3ecc310e48711661544e0,29,56),(0x205aee83c879bbd67da7a,29,58),(0xe9c20db2189209af5418,30,46),(0x708e0eae209c8d84563c,31,39),(0x2deb88bbe48e0a51422d0,31,46),(0x581cca411b0923d412f1a,32,53),(0x3713b06e7df037bd378,33,39),(0x10129907a6799a956834e6,33,51),(0x2c5e2dcd4166106ee9f88,33,55),(0x22d6be8933b5a6609159a,38,46),(0x37f70ac2ac7da2f9642b,38,48),(0x79bb013b4964ebe0561d,38,51),(0x280a2312bfa4ec49b35b,38,58),(0x730da8b44c7f269fe10,39,39),(0x200d0056cb43ad6e3884,39,46),(0x5f1e60fe29be3fcd0e20,39,55),(0x51682e794cef93272127,39,57),(0x18a48f38813d9ec7f18d,40,51),(0x5da0c1b2344f77700d1,40,56),(0x2799be69a0212934b662,41,58),(0x3ed14945b906fddcadb8,42,51),(0xd1510ff75c547b62350b,42,53),(0x5593b9165643d173f0603,43,48),(0x1261b37d4c479c07727be,43,49),(0x16be19def495901a9dd639,43,55),(0xfde7391b6fb9b095d4153,48,49),(0x66d12e4a6beae2ec1159f,48,55),(0x94a88a931e704dfbe10a4,49,54),(0x23b48040bdc90add779a9,50,54),(0xd44f268237301a46272a1,51,52),(0x176e004f53dd6127cd56c5,52,58),(0x8ccac58c4c1e5ba7c8160,54,54),(0x5dd1cba6cc05aa6b3dd36,54,55),(0x838a7c911582e81f80a0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8172

namespace W113Vega13.C00.N8173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6ab0ef77d8688a10a02aa54,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b021e3905370a360a33053205301e2d142c012702190e0e060d4619]⟩,⟨2,0x3fffd5cc55d1551dff00232,0x110101001112,[.raw 2 0x35ddf57 8 0x139020204012d02]⟩,⟨2,0x5f9eb55ccea7f71a2519d76,0x110101020001,[.raw 2 0x35ddffd 12 0x13901350134060132020104]⟩,⟨2,0x6a7dd5583cfd61605e946e,0x110201001011,[.raw 2 0x35fdf75 32 0x139027d377d3501b434062a1e240a21161e061b161901a018160e3c0203ae19]⟩,⟨2,0x4a38e8580cd79456a9b4d5c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020204]⟩,⟨2,0x2995844e173704d00f0e786,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x6328ecf1a916cade72e812,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x20d1c5aedf0e024f6a34f7a,0x1001210110100,[.raw 2 0x1f775df 32 0x7d377d3501b434062a1e240a21161e061b161901a018160e3c0203ae19013902]⟩,⟨2,0x163f50d6789d00b23a35bea,0x1001010121100,[.raw 2 0x1f7775f 25 0x132020a3905370a360a341e2402210220021e0a1d04192d15]⟩,⟨2,0x2be458d696993e02ce1af58,0x110010021111,[.raw 2 0x35f7f55 12 0x13901340132020108013502]⟩,⟨2,0x35d0d6b900f7e61ea5a7646,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1d7c6ea370abf0b8600f24,0x1211011000011,[.raw 2 0x1d75ff5 29 0x1e3905370a360a33053205301e2d142c012702190e0e060d4619012b02]⟩,⟨2,0x1d06bc00c94fd8576e68c4e,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x6daa987c1a93d6704e9644,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0xc44b2f52bfd93f37f59d70,0x1011011200011,[.raw 2 0x1d75ff5 35 0x2c53919371936193501fa31192e7d2d4b2c062a04276424641901aa1505a31b012b02]⟩,⟨2,0x68fbc0e9072246c9c87682,0x110101201100,[.raw 2 0x35ddf5f 23 0x12e02060405390a3705340a2d052c041a041902101911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8173.length) := [(0x1821d7cdb67dc1967c6dc30,2,39),(0x206c68db0761448ccef0fb8,13,54),(0xeb786c779143ca923898be,13,55),(0x43e14cc6f433e8e475c1be4,13,57),(0x366eae1b8bb847dd2f14648,14,14),(0x45258def2091be8ec0b64c,14,31),(0x8a4450fc492d292f009714,14,39),(0x60a8c82091095df521f2872,14,44),(0x5571be813d402159e23e5da,14,51),(0x1ce4b25d53354df56c35ce8,14,57),(0x1ab35da5b4178a21956a148,15,46),(0x2682bde03c4f0774f91ffc0,16,50),(0x7df2435c01d96d928724dc,17,29),(0x513377c89c8d2b67318b314,17,43),(0x23b9291d56017c4574fecd0,17,55),(0x1b697d19da622ae077b0538,18,29),(0x45edd4fa3e48b43cac39644,18,49),(0x9d4dc2676fb7e424e69aea8,18,50),(0x16d91bb69dcf92e053e06a,18,52),(0x45791553f28e4c2a9ee05de,18,54),(0x260f240822175e241963ed0,19,54),(0x16d80e817e7fae9a656ba6e,19,55),(0x205931337fd9e175df341c,21,25),(0xae7ae768dd7fda4171b07c,21,30),(0x58e7f8b54d55fdb4f793f76,21,57),(0x1cab1fecdf22eb274b3bf18,22,25),(0x1c46749be5b74daa6a7f16c,22,31),(0x3211dbfb7daf6c96f76f660,22,49),(0x3597f5bbdab47901c07cad0,22,51),(0xca8991e59e9d713b2a46f08,22,52),(0xbef478b2195148bbf33714,24,39),(0x133479edd3073d97b12ecb0,24,46),(0x4263acec6c49b2ab148d9e8,25,35),(0x19b4ff2514c0ac43e1d6dc,25,39),(0x979f83ae5cdd588d27e6d6,25,46),(0x27a5270c95be6bac5e9ca70,26,26),(0x8a035cd685e3fe439c8e1a,26,39),(0xa63c7c3381ed3e287882d8a,26,43),(0x4cc165f320ddcf2f22fb988,26,50),(0x92fb7bf0dbf6026bfcb99a0,26,54),(0x462018d7060ae2cc632dbee,27,57),(0x43e40c8744f9d9f2f2f500,29,29),(0x4f13949fe5ef35006e421a2,29,54),(0x6a2129c5f99d46556336cde,29,57),(0x8eefabc99d1a291c17558ea,30,46),(0xd390a8e9f83b8165d77808,31,39),(0x68bca4973fc33d68f8508f4,32,36),(0x4d5116d4cb0fffee8856406,32,46),(0xd730b8b5d12a0fd1e63e6e,32,53),(0x7a342b93e9ea491621a1e4c,32,55),(0x1bd7e83f5918298b0600fe,33,39),(0x8d69e3f3a9bc9d3b2e97450,33,46),(0xbf8d1f370b8008fe3392ffe,33,51),(0x57cdaedf43603a4528e776c,33,54),(0xfe487b3c13726e019e84ce6,33,57),(0x16e53612c927ad2ee216ec4,35,41),(0xda317074c6be920c679651,38,46),(0x64e5416c65c4d2f65157ca,38,51),(0x10555107e24133ae1af5c1b,38,53),(0x29258fc89c06fc5504b8732,38,57),(0x7324942e03e6620487a17c,39,43),(0x234b70ce1b568df86d3431,39,52),(0xb41ac087abb6a33f23a607,39,55),(0x6369df28a92b4935233c14,40,49),(0x8844e08684298ad36952c2,40,52),(0xa5920016f94305fc34f327,40,53),(0xa344a00fc610e03568bc1,40,56),(0x332fb6cdc1bb2e6074cb86,41,46),(0x982bb49b4658de4267ea11,41,53),(0xbeed030a08bbd18b7b00cc,42,50),(0x529c934902321a0fa0f5e87,43,55),(0x158916046a41f286770bf63,45,49),(0x61a86835843859d3c56582c,51,51),(0x4983767563ac118a67580a9,54,54),(0x25b6770497e326fa122e0d,54,55),(0x3d19ca75ef189d27a63c451,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8173

namespace W113Vega13.C00.N8174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x23cb5343ab980f6c,0x1001010200110,[.raw 2 0x1f77fd7 21 0x138020536052d14240a230220021f061c0a031411]⟩,⟨2,0x19d2962a0e7163a4,0x2001010100110,[.raw 2 0x3f777d7 8 0x13802012f020304]⟩,⟨2,0x1a649b3250060d68,0x1001010201110,[.raw 2 0x1f77f57 21 0x138020304052f0a2e052d0220021f021d04190a0f]⟩,⟨2,0x61bf5ba16baf43e2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8940e1744c58baf6,0x2001010101110,[.raw 2 0x3f77757 8 0x138020304012f02]⟩,⟨2,0x1273021dc3386864,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12f020304013802]⟩,⟨2,0x2850109b8bce6aa0,0x110121011001,[.raw 2 0x35ddd7d 14 0x1340130012c022402030a013802]⟩,⟨2,0xd1ccaa27ba939088,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a3805360a300a2e0a230221041f021e021d0f13]⟩,⟨2,0x47a20a3cd9e1d788,0x1000120110100,[.raw 2 0x1fdf5df 17 0x1380135013401320424020b012c020304]⟩,⟨2,0x748e37448d3279ba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1cbba96caf9a7540,0x110101210001,[.raw 2 0x35dddfd 21 0x52f0a2e052d0220021f021d04190a0f0138020304]⟩,⟨2,0x2fbd67ec1b2c6ff6,0x1001101210000,[.raw 2 0x1f5ddff 25 0x13502053805360534052c052b14231e22081f021614031915]⟩,⟨2,0x5396c3cd9ced600,0x110010021111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,0x2f2a191e6f00366,0x110121010001,[.raw 2 0x35dddfd 14 0x1340130012c0224080138020304]⟩,⟨2,0x2113b59890cd45a,0x2110101010001,[.raw 2 0x35dddfd 8 0x12f020138020304]⟩,⟨2,0x1e993cc6cdb75d34,0x110010200111,[.raw 2 0x35f7fd5 29 0x19380f361434282e0a2c052b1e220c1f021d0e1902160a002d19013002]⟩,⟨2,0x44f02f49ec0d9774,0x1001101120000,[.raw 2 0x1f5d7ff 10 0x1350201340203020106]⟩,⟨2,0x14c50fc71b40d0e4,0x110101200110,[.raw 2 0x35ddfd7 23 0xa38053605350a2e0220041f021d02190a11012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8174.length) := [(0x34f8cfcabd01acb8,0,25),(0x27759901859bca0,0,40),(0x2519c5fa008595f04,3,17),(0xaccd3e07af0c55c,3,18),(0xa195e98290f0ac8,3,38),(0x49a5f339b5e14014,3,39),(0xd6981660fba25a94,14,44),(0xaa14ab77d2710714,14,54),(0x616f9641fa0498ba,15,46),(0x6b8a672a47633fc,16,33),(0x10f84d073c2a0a0b4,17,36),(0x86ff29ceaac55f70,17,54),(0x3e144c43791fea54,18,43),(0xa9e517c266ce8c52,18,45),(0x1b1b765fc16c1a2b8,18,48),(0x3110b731653074850,18,52),(0xba24f12c6550110,22,36),(0x57b329c1596d1a1a,22,43),(0x18b3236b240685c44,22,45),(0x199edd7de04d2fc6,22,49),(0x8999f52e802cb5d8,22,51),(0xd63a579e1cd5edfa,22,52),(0x9b7131f67c10e6d4,23,45),(0x58a363aeedd03c56,23,48),(0x5c4fd30773576d26c,24,36),(0x551cf58c91a38484,24,46),(0x556378fcb271caf6,24,55),(0x8d9d9c947a38c900,25,33),(0x32aa35c2b7a1efe6,25,47),(0xde9d71e57d5bbfd4,25,51),(0x1061199c71af929da,25,53),(0x584b4af41fb9fd14,26,46),(0x3457573cc968fe,26,51),(0x142f8dae1492cd8fe,26,54),(0x259285bb3c8c61e0,27,31),(0x2afacff139aa554e,27,46),(0x1811a13e4a059850,28,36),(0x2ace215926135aa,29,40),(0x6f165d326bd1841a,29,43),(0x58f9c4ee270ab2f2,29,44),(0x6c3f9ffcdf8e40e,29,49),(0x14cb3f3aa206eeb0e,29,53),(0x189c38d9d387317d2,29,54),(0xf1cc85b9a3368692,30,46),(0x180c373cb6e3a09ce,30,53),(0x4e4b17ce53d7c4a8,31,31),(0x11fa36fbd8aa0818,31,32),(0xdbc1e84e05b473d0,31,44),(0x1cfbfb6801243bbe,31,46),(0xa05583e062cf1482,31,52),(0x99471117f1751782,31,53),(0x16f47f59efa4fdf7a,32,53),(0x52a0e64d6f3de09d8,33,36),(0xb15cef9a4a840610,33,43),(0x122269abf2a081574,33,46),(0xdf8cc177de7ed5fe,33,49),(0xc944d9edb5ea4f94,33,51),(0xa6c33d8403cb9812,33,54),(0xade8c0e7461302e2,33,56),(0x4afd301bad8401854,35,51),(0x621ff096f691a7166,36,52),(0x211172c325b9d428,38,46),(0x19ea411ec5ef1086,39,51),(0x16d7fbaeaed67ded,41,46),(0x19d311295fc4ba9,42,52),(0x1a4b0d57a60bfa516,43,55),(0x1c9acb392e189c584,45,45),(0x19f69362e1181e6d6,46,52),(0x398a2d4b1b3e9f6b,47,49),(0x8aae9e9f14d75c68,50,54),(0x29a7f989b05d7315b,51,54),(0x7d8ee6a88234c939,54,54),(0x9749bfb5afa066d4,55,55),(0x25adfd3e304d52cf1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8174

namespace W113Vega13.C00.N8177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x79716994a41348cbf1428,0x110101020011,[.raw 2 0x35ddff5 25 0x5390a3605340a2e1e240221021f0a1d06190a012815013202]⟩,⟨2,0x1e9ff567c7c813e600384,0x110101021000,[.raw 2 0x35ddf7f 10 0x13902012d0202020106]⟩,⟨2,0x21a883dcc5f6887e7b8b6,0x110101021100,[.raw 2 0x35ddf5f 10 0x139020204012d020104]⟩,⟨2,0x4080acadbad17c19cdcca,0x110101021110,[.raw 2 0x35ddf57 10 0x1390202020106012d02]⟩,⟨2,0x789a0f01aee86b1f0d5c6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b37be9cf8f1199035aa,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b027d39193832366435322e322d01962c022a032701c82446196416281502c51b]⟩,⟨2,0x2fb272e2ebe6ac7b22420,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x36b43cd247fcbdcb6b2ca,0x1001010121100,[.raw 2 0x1f7775f 25 0x1320205390a3605340a2e1e240221021f0a1d06190a012815]⟩,⟨2,0x1bed380d45124fdcff790,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x107bfa979fce7568a63f0,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,0x47b901c3eb5ba272b974,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x166d2a6393104bc96092c,0x110010021111,[.raw 2 0x35f7f55 25 0xf390538053714340533052c052b061a04163c011e15013502]⟩,⟨2,0x39b124237f528f62925c2,0x1001010120011,[.raw 2 0x1f777f5 10 0x12d0201040139020204]⟩,⟨2,0xa3215e9532e364e960e6,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x16195c968fa137bdbc8c0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020137020104]⟩,⟨2,0x42de850b0196439c40050,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8177.length) := [(0x612827bb95f9a41de98dc,1,39),(0x1b9463ef04549c596bde,2,39),(0x5b5fc21a6c727ac67afb4,13,22),(0x4078af2e862bffeea6cc0,13,51),(0xf33f15159e014a904af42,13,56),(0x47907e1b802927e949d64,14,14),(0x1611f11792a0f6b7a24ec,14,22),(0x4d5c01e9493d9d62f1c,14,26),(0xdfe839d1eda2efbefeba,14,39),(0x472caaab96bdd68200a42,14,51),(0x431cd1237396109128b40,15,22),(0x25fe598a132f694b8f562,15,56),(0x7e50a8aa474224fbcfc8,16,26),(0x1c7fd0cd786298de96744,16,54),(0xb1cadd9343937a96735c,17,22),(0x2e07fee04ad09af281cfa,17,46),(0x17a53330dc71f9ff50ac4,18,26),(0x29491e30105a632492cb8,19,43),(0x2291733fca1aca07d7948,20,31),(0x4bd933900e7ee388aa578,20,32),(0x15bae6d8c850b89226742,20,39),(0x2c462aaffe6429469af64,20,46),(0x2924d6891c37fee1a9c90,20,47),(0x7cf50caf2aac0619776f4,20,55),(0x95171a7d5a8a9b64cf3c2,20,57),(0xb602235a2476e5d4c414,21,27),(0x217d8091d56db0744e7f0,21,31),(0x1efd9ae8ef16ecc2de878,22,27),(0x3408e4da9da792dd3ef60,22,29),(0x10a718d19377b7640c440,22,33),(0x1c6c672ebaab30b508de,22,38),(0x41120d174b8f13f888280,22,51),(0x3190502a6dac2d2c4c4a,24,42),(0x1b736e44e491bd3fb8c8ec,24,45),(0x5d8b675988ed6336fd8f4,25,25),(0x6e681850d34f6ce15aa4,26,26),(0x6b8e1bfaff024f376cda,26,39),(0x97fd1a9ba3da5ebb95482,26,43),(0x3f10a9f8facbaf0cddfd0,26,45),(0x6c2c4581c6c6683c98864,26,51),(0x9c09c9f5b322a65aaf99c,26,56),(0x5355ec56959f39bbe0fcc,27,44),(0x38f026538e152cc7d5176,28,46),(0x2b8c02cef72f83cecbd48,29,29),(0x1a31be7924d9bcb51676c,29,31),(0x41bbe1b6f092105d7976,29,39),(0x1233e519a3e55ead8882de,29,54),(0x98a6d8776e78a53069b4e,29,57),(0xedf6b107a0a7416cf15c,31,31),(0x8dd83484e38c9d6162424,32,36),(0xa0f9022538c6e1e27a852,32,46),(0x35c3fdd1318f9f5b11b82,32,53),(0x1fca9abed033ecd0fad70,33,36),(0x152662400a69bef07d449c,33,46),(0x3df4dca2940554804ce6c,33,51),(0xa2d1d50278ac0e5a37526,33,54),(0x21ebb4ba031233e4a5e2f,38,46),(0x13407c7743cc4c742d209,38,51),(0x115f2e6c9676d315fbdb4,38,53),(0x4c439cb923ea6177a6aeb,38,56),(0xc221bfa092c60e939792,39,43),(0x1072fc03601b429ae193,39,50),(0x379d24e32a9217d0e338d,39,52),(0x2ccc74d4add75c5247e6b,39,53),(0x71b2049bbd8e782efb02,39,54),(0x9e0b7274fd74f42bd156,41,53),(0x531c31eeb04b72c55253,41,56),(0x10b9cd6fb5d9c7f786fb4,41,57),(0x9d7cee2b7c0b009ce4c7,42,43),(0x7051efc5b89ef839e8f2,42,46),(0x912ba62fe5842d4027a5,42,53),(0xe10c68ee953a0562ec32,42,57),(0xb9254356b0c52be454778,47,57),(0xa6bc86064e1502ce9904c,52,56),(0x11cf9c6049e86fd02196c0,53,53),(0xb05a6199efe944ceafe81,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8177

namespace W113Vega13.C00.N8178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b3e388b6c931d4d69e9a2,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020a04013902]⟩,⟨2,0x26349ce10a5bd1cad23c6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9f01d86325e4015914dbe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4f3dd9c4cfb9413358b08,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053705360a35052e0a2c0a240419041602140f13]⟩,⟨2,0x911d9e5ca5fd33c3b1906,0x100201011001,[.raw 2 0x37fdd7d 29 0x138021939053623352334052e052c01271e24061d021518141e014119]⟩,⟨2,0xd6eb142d931624fd87592,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x52934ca3570f166fd70ca,0x110010021111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,0x3f7979116aab3df9d47a8,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x8de75655cbbb80680b69e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x5dcb8086b7a1f1f17c91e,0x110101211000,[.raw 2 0x35ddd7f 23 0xa38053605350a310a2e0220041e021d02191413013902]⟩,⟨2,0x26268a013fa1583384730,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0x705a5e5d7e2970071a704,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x152b4ed1d8e976717d0e8,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x7c9bb8bfdcd07f0d0608,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8178.length) := [(0x5e35c5cfc2e2e206453ed8,1,19),(0x17af3204e1955116d29da4,1,20),(0x2c272b35b3b996c5f5226,1,39),(0x1158f31218b003de6fa4cc,3,29),(0xf1e73788e5b1b2e0d540,13,22),(0x6712168ff82ff23db4182,13,46),(0xc26b82472f9ebc986da9a,13,54),(0x4c5d1f753e82d4f286660,14,14),(0xf571612f1ce1deadaaf8,14,25),(0x2cddf73b25f13a820798,14,39),(0xf991abbb2ce6f9e616b84,14,44),(0x430e522f470b95476ffb1a,15,56),(0x2ba1d698f8f6608d44600,16,24),(0x12d0ad5cb9986fe644e0d8,16,33),(0x61a145858ece8ffacf304,16,43),(0x10227d422f416e89bb50bc,16,49),(0xdf01c23230003b645477c,16,50),(0xa792d3dca652309a2f630,17,54),(0x43eee7d4c44795d32b6e2,18,43),(0x17ea1f9fb41c60aa9fc8,18,49),(0x17d6eb3960480ef01c8f26,18,54),(0x28e1ac1c2a6a2eed685d7a,19,50),(0x66e8576654da2750a21b0,20,29),(0x2d5f6544700c855b006ee,20,39),(0xbf94bc4f484cedab8150e,20,43),(0x39ad46964bbaf11cd26f7c,20,49),(0x39581fb5838cc39818e52,21,44),(0x3668c4ef36d18e73be7370,21,53),(0x1b299ce78dafb314d7050,22,44),(0x8d0f03e82f385662d7e9e,22,51),(0x15617143c71f2f01b635c2,22,52),(0x1381dbc4e39bbd800ad942,24,48),(0x128eb92ea34dac94b5dfa,24,53),(0x5f210c1a5eb0969c4bc74,24,54),(0x35a106f192e19fffd7180a,24,56),(0x1177f4dc8bd0f7d447fd46,25,53),(0x11f3c4f1be143d98986d9a,26,43),(0x1591d283d67125c0da9208,26,49),(0x31f44b7781682059e6e00,29,29),(0x21d71a6b1aefb37ad7034,29,30),(0x3bc9276e2db2596ee0950,29,33),(0xbfae28aaeed0032aceb0,29,39),(0x10dc9aac822c21b70ce840,29,46),(0x234210c7c38a9eb4324e5a,29,48),(0xd43baa82b9f567b3dc2dc,29,49),(0x6d304cd5c9047346e3192a,29,56),(0xc7cdcd824d6354da5380c,30,46),(0x15400a8bcea2c4f95f8d7a,30,53),(0x2fb7db937e1c4b71809f64,31,36),(0x24211b9be06b54d03d2cd8,32,36),(0xc25d8b5df53b26d9d45dc,32,46),(0x2cdbc870373578843a624,32,51),(0x1d9d12d32754aa8157baa,32,57),(0x10933b348389418ae0cacc,33,34),(0xb40adaa5a6ec48016dc8,33,39),(0x15d4fc71370edc2e12188c,33,44),(0x1e3a9d70f1d8d78f5c466a,33,51),(0xe765b924935d0b73e618c,33,56),(0x4a3d78206e29665daea4e,38,46),(0x2cb2b222350f29b93fa82,38,53),(0x3fcb1958ccb9d8a4aa515,38,56),(0x545321c90646b0cd2bff,39,39),(0x4852cec9f5375b60576e,39,51),(0x9800bb922f0c8f687c677,39,52),(0x13e25759fa820a042d55b,40,56),(0x238d2abe09b4ab3c781aa,42,53),(0xf34fc4865323e7ddba21e,43,43),(0x663a6b5f2a7a29b91c1a40,43,48),(0x2f471a1cb38d40b020849,43,49),(0x3db40ba3060174ece45562,44,55),(0xacc88bd2711be0f286c84,46,52),(0x32bc3059861f7fe2e8586b,48,51),(0x1c1022344021fbc7ee98a8,49,49),(0x31b261b6b129c59c080b77,49,51),(0x670bd8aea142e96741046d,49,56),(0xa55ad15218b0f43560fab,51,54),(0xe48fb0208354042367ea0,51,55),(0x944bf5d678b177518e6625,52,57)]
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
theorem conclusion : AffineWireTree.Solves t8178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8178

namespace W113Vega13.C00.N8181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3f7d3,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02012d02]⟩,⟨2,50558,0x110101020101,[.raw 2 0x35ddfdd 12 0x13a01350134060139020104]⟩,⟨2,44175,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,24811,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x356ff,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020137020104]⟩,⟨2,45224,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1390205360534052b1e24041f021e081b02190215020e2315]⟩,⟨2,0x348a5,0x1001010121000,[.raw 2 0x1f7777f 25 0x139020538053505340a2b14240821041d02190215040e1915]⟩,⟨2,4122,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,7126,0x1001010112000,[.raw 2 0x1f775ff 6 0x13902013a02]⟩,⟨2,39366,0x110010021111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,90484,0x110010201111,[.raw 2 0x35f7f55 10 0x1370222020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8181.length) := [(2664,0,0),(5396,0,1),(5155,0,2),(5444,0,3),(5119,0,4),(5398,0,5),(5583,0,6),(5621,0,7),(5587,0,8),(5423,0,9),(5761,0,10),(5144,0,11),(5328,0,12),(2694,1,1),(5340,1,2),(5519,1,3),(5424,1,4),(5315,1,5),(5464,1,6),(5432,1,7),(5476,1,8),(5375,1,9),(5453,1,10),(5343,1,11),(5457,1,12),(0x9e560,1,33),(0x3aedc3,1,50),(0xa29e4,1,52),(0x87e16,1,53),(0x87895,1,55),(0xa0ad4,1,56),(3167,2,2),(5185,2,3),(5744,2,4),(5057,2,5),(5091,2,6),(4865,2,7),(4976,2,8),(6007,2,9),(4874,2,10),(6291,2,11),(5814,2,12),(2483,3,3),(4733,3,4),(6026,3,5),(5410,3,6),(5766,3,7),(5233,3,8),(5790,3,9),(5605,3,10),(5204,3,11),(4981,3,12),(0x2af9ba,3,36),(0x1c9e11,3,52),(0x1bd75,3,56),(2395,4,4),(5633,4,5),(5273,4,6),(5477,4,7),(4999,4,8),(6432,4,9),(5564,4,10),(5724,4,11),(5300,4,12),(2507,5,5),(5656,5,6),(5562,5,7),(5923,5,8),(4822,5,9),(5705,5,10),(4984,5,11),(5601,5,12),(2733,6,6),(5580,6,7),(5478,6,8),(5230,6,9),(5512,6,10),(5127,6,11),(5177,6,12),(2802,7,7),(5727,7,8),(4761,7,9),(5482,7,10),(4954,7,11),(5224,7,12),(2718,8,8),(5338,8,9),(5642,8,10),(4989,8,11),(5032,8,12),(2502,9,9),(4672,9,10),(6081,9,11),(5886,9,12),(2722,10,10),(4929,10,11),(5222,10,12),(3117,11,11),(5817,11,12),(2711,12,12),(0x1b99b,12,32),(0x9e64a,12,56),(0x32639,14,46),(44834,14,57),(86006,15,46),(86073,17,29),(0x4050b,17,46),(0x3797c,18,54),(0x24f0a,18,57),(11705,19,29),(0x4adbf,19,46),(0x4efdc,19,54),(0x3d073,19,56),(0x4d9fc,20,46),(23665,21,46),(7099,21,57),(49085,22,30),(1831,22,32),(240,22,39),(0x316d5,22,43),(0x48f85,22,44),(0x622fa,22,52),(0x46bd7,22,54),(0x23b3f,22,56),(0x33150,23,46),(0x9442e,24,46),(0x2a6a1,24,54),(0x33f67,25,29),(0x8b5ae,25,53),(0x3b2b4,25,57),(14912,26,39),(0x3b341,26,54),(85874,27,29),(3209,29,30),(54351,29,32),(0xd0c1c,29,35),(0x18b27,29,43),(0x1c82a,29,44),(0x61205,29,52),(0x54212,29,54),(0x3f942,29,55),(0x58de9,29,58),(0x1f608,30,46),(20626,30,53),(0x52285,32,51),(22379,32,58),(0xf4bbf,33,46),(0x78449,34,53),(0x17785b,35,51),(0x18b641,35,57),(0x13a68d,36,44),(0xd299c,36,48),(0x1d5dd,36,55),(16757,39,45),(8987,39,52),(0x57513,43,53),(0x1f871f,45,57),(0xe580f,46,48),(0x3ee33,47,57),(0x75c81,48,53),(0x21d69,51,55),(0x8eceb,53,53),(0x55926,53,57),(0xd1159,55,57),(0x188a3,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(369,![12,2,-40,10,-14,17,13,22,19,-28,22,-39,-17]),(1790,![20,8,-3,-25,2,40,-13,-10,-19,-10,-20,5,-19]),(503,![10,-40,-8,-20,-1,-4,7,-3,-6,-12,7,6,16]),(42727,![3,-2,-4,0,-2,2,1,3,2,-3,-1,-1,-3]),(1221,![20,-8,1,-40,13,28,-25,-28,-19,-18,9,-6,18]),(1017,![9,-2,-2,28,39,-19,2,-15,13,-40,-16,1,12])]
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
theorem conclusion : AffineWireTree.Solves t8181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8181

namespace W113Vega13.C00.N8182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ca42a43c071f62b8ba0,0x110101020111,[.raw 2 0x35ddfd5 25 0x538053505340a2b14240821041d02190215040e1915013902]⟩,⟨2,0x969b87599e9acdc49881c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020137020104]⟩,⟨2,0x531e2f1cc0de53ffc62b4,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013a02]⟩,⟨2,0x395403df84012a6c77d08,0x110101021101,[.raw 2 0x35ddf5d 27 0xf370a350534052f052e0a21021d0418021602121e15013a020104]⟩,⟨2,0x502786adaad7c8c361c96,0x110101020011,[.raw 2 0x35ddff5 21 0x53a0536052e0a240221021f041d02190f11013202]⟩,⟨2,0x21630e0a70265f92ca5f6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4073154a6d0c78517e94,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,0x39473073936d663fa6d4,0x1001010120100,[.raw 2 0x1f777df 25 0x13a02020405390536052e0a240221021f041d021914030f13]⟩,⟨2,0x6483853a2239868a2ffb2,0x1001010121100,[.raw 2 0x1f7775f 21 0x13202053a0536052e0a240221021f041d02190f11]⟩,⟨2,0x25772c59dfc9bf10155cc,0x110121000111,[.raw 2 0x35ddfd5 25 0x5360534052b1e24041f021e081b02190215020e2315013902]⟩,⟨2,0x2dfa5bbc6418ac054bbd6,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x6d5863caec6791460ab2,0x110010201110,[.raw 2 0x35f7f57 14 0x13a0137012e0401080135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8182.length) := [(0x6d5863caec6791460ab2,1,39),(0x6b2073caa80a6efa3954,2,39),(0xc8d26dfa94a6a4d4fa06,3,40),(0x1dddfda42952da8d2f540,14,14),(0x64079f63ac08955d06430,14,26),(0x9e84b32cedb308a4d984,14,39),(0xbbdd763ef76c71a2161e,14,43),(0x4b3ab84c1a5331e4a9174,14,57),(0x99a490b30d9411615e9c,15,46),(0x1e18b2c891339f67879b0,16,22),(0x7b4cb624132d1e76cd20e,17,51),(0x2cec597f755a29f10ff28,18,29),(0x454a9a40d6ee50761f2d8,18,32),(0x10258c4be280fdb8dd585c,18,35),(0x5cf275e73210a48285a0,18,44),(0x3c90694eccd21087e18b4,18,54),(0xf059318354d5d1a4546c4,18,58),(0x871f2284e9a86ca65eae0,19,35),(0xba24f9edb0e4fa5dac8a,19,53),(0xd70104de557096246efa0,19,54),(0xcc2c8d7a7447670f77b04,20,46),(0x64e1f4fbc65e0a77439da,20,48),(0x1332cc2fd3f4c872e660a,20,54),(0x1abf2d2c59eb0b50d518c,22,25),(0x8fc5f120c1eff0f9ed84c,22,35),(0x245ff3c35ad09120c8d4,22,40),(0x6f32ae3da609bb0acb04a,22,44),(0x12982404c840136155f0e6,22,54),(0x4f4f52a39a0ea4ea15fa0,22,55),(0x3ead74b3f126a0e30630,22,57),(0x18aebfff62e3006f10e6d6,22,58),(0x3aea2f4cb9f62c38a824,23,53),(0x3e062bec4e18daf95252,24,39),(0x764f5001b6edd1fcc53de,24,46),(0x9035996c3dd2c5644dda4,24,55),(0xfba47182d7a305a705c1e,24,58),(0x31e8b09e2d69f7c5c13e,26,39),(0x135b76f1355166949bf6d8,26,43),(0x837fdd8863331e09b0636,26,46),(0xe9d6a8083909ad1f413fe,26,58),(0x630a5176981069cffda4,27,39),(0x6ac105e533950ee02a890,27,44),(0x147e1a1db46114f90ddac,27,46),(0x1e5877d3513a371d5b986,27,57),(0x1a16fc85f4e3f434a4a60,28,29),(0x35fe3a71165706855106c,28,46),(0x2b54f1f91a2e09205a884,29,30),(0x12c4339e663949383b258,29,32),(0x1cdef0338be4288401860,29,33),(0x17d3cad7c338728b371130,29,35),(0x1a5b5e28ef997b03ee4e,29,39),(0x8be0f3f265b4b8e42c0c8,29,44),(0x1f84e6b81e2a3785725c2,29,46),(0x1966ba0568063b7c635dfc,29,54),(0x7b9c8e5188e874813a5f2,29,55),(0x14109bf1fe3091f4ca014,30,36),(0x545178fb07131926b16c,31,31),(0x160cf5409abfb3e7b6d9e4,31,44),(0x1d73b906139fabeeff8bf4,32,36),(0x2c8c4623604f916c75c54,32,51),(0x71e3d0446b7a3509d082,33,39),(0x135e8dce1729df618b1be6,33,46),(0x534a39705d20549a94ada,33,51),(0x27b4e6b734e61f07604d0,36,39),(0x58dc21a651ec72f4637c,36,40),(0xf9a055282e3399fe471f,38,46),(0x1692db7b03e83c4b95d4e,39,43),(0x5f6b68576dc38c05de1a,39,53),(0xee8c6e450ba6e7acb43,40,46),(0x7981b4bde57199463008,41,48),(0x1fafb7a5bb79990454a75,41,53),(0x22a1cca566ca1b20b38a6,42,46),(0xbc3c4ebcff2d76e2a43a,42,53),(0x1c0b97806b85fb4ac55f,47,48),(0x659a1154b9eeacb577b8,51,51),(0xe60ed4e2bb9136f051b0a,51,54),(0x1634e0546f55be6c7e6abb,51,55),(0x2ddd1ee145e465134fd19,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8182

namespace W113Vega13.C00.N8184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x44af53a8d7c5ce6989bf3a,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x12ad10ddf77ee06d5313c6,0x110101021100,[.raw 2 0x35ddf5f 10 0x13a020204012d020104]⟩,⟨2,0x2aaec6098c045957705860,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x5911cb2d333c2086cc00c4,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0139012d060138020304]⟩,⟨2,0x3e4186cda5d30347b5aeb2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020137020104]⟩,⟨2,0x1c35d26dc8a3deac03e772,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,0x3bc0eb32f39b981847c95c,0x1001010121100,[.raw 2 0x1f7775f 25 0x13202053a0a3605340a2e1e240221021f0a1d06190a012815]⟩,⟨2,0x202c48af7a9d31d5a6103a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10e5df5e7104f41a7d566,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0xa8272e05435a6e0736f08,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0xdabaa3905ac5508042e0c,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x7f7797f8f1f8e11a62468,0x110012001101,[.raw 2 0x35f7f5d 8 0x137020135020104]⟩,⟨2,0x2c60ec299c7a03dbfd3eda,0x1001010120011,[.raw 2 0x1f777f5 10 0x12d020104013a020204]⟩,⟨2,0x115f4055a2192572b8e872,0x110010201111,[.raw 2 0x35f7f55 10 0x1370222020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8184.length) := [(0x122ab830ee77be52cee8380,1,14),(0x1487c05b848fc45127f2734,3,14),(0xf9a5c85ee8c2bc7a629d0,14,14),(0x16fcb9df89449c20e13746,14,51),(0x3f0744793c4ddb5f9a1e42,14,54),(0xf7638fa7138bd4b68dde4,16,26),(0x42064bbe8c3b476ff5acd2,17,46),(0x2af7aac47c9b60a548ecfc,17,51),(0x9d4b4ff3a9d4ebd6c1883e,18,43),(0x681f0ac8e74b71d689e8ee,18,44),(0x36404d3ac6014431735e7a,18,45),(0x144908de407185af45436,18,49),(0x14590447b8c468ea5bf28c,18,50),(0xb48bdce3b28e47f13addf8,18,54),(0x602531d620eaf98cd13340,18,56),(0x66c77fbda44c2edee95854,18,58),(0x3b2033b58059f905585ee0,19,35),(0x7bf2e611e079f02302d44,19,43),(0x130ca643f11536a9520306,19,50),(0x5a890d677efc1342aeb31a,19,53),(0x43c86c050c4b279c087a12,19,56),(0x7da19e7f805fa5f7001ff8,20,35),(0x176298a8573b0318da688,20,39),(0x212d2f4f38c567df4dcc60,20,43),(0xd552627cda8d5d0dda35c,22,22),(0x6fae56d21f9a3e120c52a0,22,44),(0x3317af64a220a07c8b51c6,22,46),(0x633a88bc76d1174fa87e10,22,51),(0xabdc8f13f299dd2a0e942,22,54),(0x2e54089e99aa96f8106808,23,44),(0xa487156e1e49c5841b37c4,23,58),(0x4fa902a12e0a330541336,24,39),(0x2b5005dd31a1815c92ff4,24,44),(0xc6771e86f81816cb02ec0,25,29),(0x3bc056dde67bf494d1926,25,39),(0x17c1c5e99d118c187e62156,25,45),(0xd82260a73bf6223f60262e,26,43),(0xebe578ebf2a3225bd9cb42,26,44),(0xca3eab1aa3066506a0c7cc,26,51),(0x14d18e166ce9a58064ff26,26,54),(0x4bc815496f63771e60a4a,27,39),(0xbdaacaa254adf77f209b72,27,44),(0x15dddeb1da65f56d4ebf16,28,46),(0x446460d39fb5b9ed218638,29,35),(0x7e6257d134cf4bf803f852,29,43),(0x1e62c6d5ca7009eb3604aa,29,44),(0x4bfc9e4108b5e1debefed2,29,53),(0xeb5adc65981a58304ff2f4,29,54),(0x776c2be47977cff6b4951e,29,55),(0x8c815249ff8508b281f6fc,29,58),(0xc68496293b5019d464388,31,31),(0x28ff81e19a74a78aae1ec,31,55),(0x679c7e99e3e6cae4672d7a,31,58),(0x7cc4f5c2ec7f667aba07d8,32,36),(0x153a3d9884137faa47edc,32,51),(0x4b870f59045c3f3326676e,33,43),(0x287eb0af03cee5c9bb9f9e,33,46),(0x2af2ce268696920f4fb96c,33,51),(0x25fa1ea026b3947b5e128a,33,57),(0x111430d8faca888bc2c984,36,39),(0x1d99f1452194a4fbe16447,38,46),(0xf7d74550b6160124df393,38,51),(0x14b9794f83060d10857,39,42),(0x5144c7c4967299e6b288a,39,45),(0x79c268c9f7087376d4ec0,39,53),(0x4a4b0627eadebce7d1584,39,56),(0x839df57424b4f90f337f8,39,57),(0xd5dcdd9d21f33ce46a5f,40,46),(0x408bd062ae7f406fd893f,40,58),(0x88d82651045d981b874cb,41,53),(0x9d74aff4618c338692d31,42,58),(0x184955b79aa0ca99954751,45,45),(0x10e4574a9d0b37eb165a28,47,58),(0x83f5ad9f766b31ad10ae,51,54),(0x8cc7457617760b968b6827,51,55),(0xd926a42e6a3a541a075991,53,53),(0x25bd45a40f006dbd423e6e,54,54),(0x1b2f407c21d6508ff033ac,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8184

namespace W113Vega13.C00.N8187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2d1931b5f109b70c1d86c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x881cdb6dcee85034ff44,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x24b7594f29bebb66bc7a8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x1120c66bc3a9b82e60fc4,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0xb494f6c885a9f70de960,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x2a4667d8b3d82cb54ddfe,0x110201000111,[.raw 2 0x35fdfd5 21 0x13902233c233b05370535052d01280c190a183c11]⟩,⟨2,0x2b51ca13086d567f26aca,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02553c0a3a0a374b364133018c2c012a01270a1f1a19061606121a0e01cd1b]⟩,⟨2,0x66f209cce0d65308662,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x455fbe2a322a364aa9e6,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x13c020137020104]⟩,⟨2,0xdbde1acf09151a0d5b06,0x2001100111000,[.raw 2 0x3f5f57f 14 0x13c02013b013a0137013601350a]⟩,⟨2,0xcb4feadca7fe71158ce,0x1001210110000,[.raw 2 0x1f775ff 12 0x13b0135012d060139020304]⟩,⟨2,0x137d9914ebc7bd266c022,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d02013b020604]⟩,⟨2,0x912509dfb8c4134c8026,0x1001010210011,[.raw 2 0x1f77df5 25 0x53c0a3b053a05360a2d0a22021d021a06191913012e020604]⟩,⟨2,0x17cc822901e26cc6a95b4,0x110101211000,[.raw 2 0x35ddd7f 23 0xf3c053b05370536052e0a2c0a24062004190f13013a02]⟩,⟨2,0x2636072bf4f537d73e7aa,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x7f6034f5bd3ee8e4b918,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13a020f3c053b05370536052e0a2c0a24062004190f13]⟩,⟨2,0x370bb712019b1d1d0b648,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x202481e265ed79361d96,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x18eca101069d353324546,0x1001210110010,[.raw 2 0x1f775f7 25 0xa3c0f3b053a0a350534021d061902100f11013c0139013706]⟩,⟨2,0x10dbfb3d771ca8050d58c,0x110011002111,[.raw 2 0x35f5fd5 8 0x137020104013c02]⟩,⟨2,0xeb38fb35e7fe5c8934e0,0x110011020111,[.raw 2 0x35f5fd5 17 0x53b0534022102200419020e0a0d013c02]⟩,⟨2,0x8821c86caaafd4655e4c,0x1001201110001,[.raw 2 0x1f7d5fd 25 0xf3c143905370f350f2d022102190217021502121e15013b02]⟩,⟨2,0xab4746cfabb6e3669708,0x100101211001,[.raw 2 0x37ddd7d 25 0x193c0a390f370536052e0a2c0f2b0a24021f08190f15013802]⟩,⟨2,0x5e643895c81001f17894,0x110210001110,[.raw 2 0x35f7f57 25 0x13b020f3c143905370f350f2d022102190217021502121e15]⟩,⟨2,0x73210d822bf75ddeb5da,0x112101000011,[.raw 2 0x35ddff5 10 0x13c0139012c06013202]⟩,⟨2,0xc6d2f91c53c247f5a96c,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c02013c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8187.length) := [(0x26bbc5de0fcaa2038f1b4,13,14),(0x8cf7c84cb49ac7bc5088,13,22),(0x19a426711f000b7da9158,13,44),(0x4d217dccd2f37d63bf1de,13,54),(0xe3dc232495862a11c24c,14,14),(0x44da24c531a0bc1756b2,14,39),(0xa89be0d937ec59c83ada,14,44),(0x3495f738b531284096b6a,15,46),(0xdabbec2f3289a677d99e,16,50),(0xfca4ecb0615ed90df768,17,29),(0x218abdc0f2d2d1353ddf0,17,43),(0x36dd6cc10984faf547520,17,54),(0xe6e1693baaa9b57b8730,18,29),(0x164cc7819a3f04e9709e0,18,54),(0x13fb885ff2d655dad1538,19,43),(0xc00be228ac7d099516cc,20,25),(0x2c222649753d1e0dbd114,21,25),(0x19d36d5c1e2a9993c284,22,51),(0x4b1f05569a6226841cae4,22,52),(0x752145028970ab945a970,22,59),(0x4c2643a0f1838bbb91c7c,23,53),(0x149d8ea075599840f8718,24,25),(0x1a4a529e43f21527437a,24,39),(0xacb396a2050c2631a710,25,25),(0x5bdf988520806fe1e0d6,25,39),(0x133851d62b4a625bdef16,25,53),(0x2c6cf1706391f2ed57668,26,26),(0x2b9f7681b0f12ea97a110,26,43),(0x4d154cd49c2df7e7b3088,26,54),(0x1919ffbe927933558784,26,58),(0xebdef208ca0e3b54bb1a6,26,60),(0x1345ade0f0c77b523d42e,28,54),(0x8835cd3fa117793c2e70,29,29),(0x14124a44fc1e2dd7cc5a4,29,32),(0x2e80bdd82f6d8fdd6c08,30,32),(0x400249b0b08758a3df50a,30,53),(0x35c298f9dd67968422048,31,31),(0x79d46a6a7159b54ca9ac,32,32),(0x35f6e119f0ad22c2f611c,32,59),(0x56f5f124242dc46aac1e,33,39),(0x913e30955ec23addda4,33,40),(0x7b368318d498cbde0d11e,33,46),(0x66c15bf35e94a0dbaddcc,33,51),(0xd3bd00c7a4ed3ab2e7d82,33,54),(0x35315696141ea086c5b8c,33,60),(0xbea809e9265efc0b8a84,35,38),(0x4394c8f4200d05aaf34e,35,41),(0x18d083093ff94dbd9dcf1,38,46),(0x162970e026d0fab81ac3,38,59),(0x35e411aefdd2e883c2ea9,38,60),(0xa7a2c1a134943ee57bf3,39,50),(0x3d9729884a6ca04f577b,39,52),(0x21a0fa94cd8e5f5bc978,39,53),(0x6170fd5aa16137b46450,39,54),(0x90ed2adf42b807cfb950,39,55),(0x68107a89606c74e633fa,39,56),(0x15992044ab74e7f5f1e12,39,59),(0x58a568a57a67a4b3c981,40,54),(0xf777fce8fc63b5d88d06,40,55),(0x437df6aa669010b1e3d3,41,53),(0xad410ad3458e74f94d9e,41,55),(0x1de8a934814ef8847de70,41,60),(0x2da563aa166dcfe957d5,42,43),(0x356b340975e7142254cb,42,53),(0x80b3e288b611cbdaa97f,42,56),(0xf23f9e9ac639cc1714a6,42,59)]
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
theorem conclusion : AffineWireTree.Solves t8187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8187

namespace W113Vega13.C00.N8189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,86084,0x110101021110,[.raw 2 0x35ddf57 8 0x13d020104012d02]⟩,⟨2,0x41f16,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,34873,0x110101021100,[.raw 2 0x35ddf5f 8 0x13d02012d020104]⟩,⟨2,0x1ba28,0x110101011200,[.raw 2 0x35ddd7f 6 0x13d02013a02]⟩,⟨2,23559,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,73055,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,89638,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,0x18ed7,0x110210001111,[.raw 2 0x35f7f55 8 0x13b020004013502]⟩,⟨2,349,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,97780,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13a013601330130022b020b012c02]⟩,⟨2,0x1aad1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8189.length) := [(12081,0,0),(23758,0,1),(24279,0,2),(23520,0,3),(22640,0,4),(22813,0,5),(23492,0,6),(24319,0,7),(23233,0,8),(23106,0,9),(23971,0,10),(23452,0,11),(23190,0,12),(12019,1,1),(24107,1,2),(23544,1,3),(23268,1,4),(23149,1,5),(22780,1,6),(24009,1,7),(22859,1,8),(0x6c1b0,1,9),(23545,1,10),(24094,1,11),(23272,1,12),(0x8b692,1,43),(0x66fca,1,50),(0x3019e,1,51),(12901,2,2),(23558,2,3),(22352,2,4),(21973,2,5),(23311,2,6),(23326,2,7),(23377,2,8),(24191,2,9),(23598,2,10),(23953,2,11),(24113,2,12),(0xe49c2,2,46),(0x215472,2,54),(0x2dbcf2,2,59),(0x3dfeca,3,3),(23487,3,4),(23525,3,5),(23526,3,6),(23512,3,7),(23562,3,8),(23536,3,9),(23551,3,10),(23544,3,11),(23527,3,12),(0x58e3d,3,43),(0x2b71eb,3,45),(0x913ea,3,48),(0x21d94f,3,49),(0x48889d,3,51),(0x25573e,3,52),(12366,4,4),(24546,4,5),(23254,4,6),(22918,4,7),(23595,4,8),(23934,4,9),(22953,4,10),(23898,4,11),(23719,4,12),(12352,5,5),(23603,5,6),(23337,5,7),(23687,5,8),(23321,5,9),(23278,5,10),(23403,5,11),(23308,5,12),(12713,6,6),(22765,6,7),(24815,6,8),(23196,6,9),(23865,6,10),(22108,6,11),(23940,6,12),(12675,7,7),(22555,7,8),(22399,7,9),(24196,7,10),(23541,7,11),(22261,7,12),(12292,8,8),(23697,8,9),(23488,8,10),(22781,8,11),(24164,8,12),(12363,9,9),(22855,9,10),(24228,9,11),(24448,9,12),(11993,10,10),(23085,10,11),(23075,10,12),(12332,11,11),(23636,11,12),(12264,12,12),(0x3c987,14,29),(27144,17,29),(0x9a3ed,17,46),(0x1b610,17,54),(59222,21,46),(4361,22,39),(0x2b543,22,43),(0x1930e,22,44),(0x558e1,22,46),(0x211ee,22,59),(0x96cd4,26,46),(0x6aa73,26,54),(81190,29,29),(0x14d02a,29,35),(0x46507,29,44),(0x4b872,29,48),(0x6ac78,29,53),(0x5332e,29,55),(0x3bd89,29,57),(0x5e43a,29,61),(0x1eb2f,33,46),(41358,33,53),(0xdfdfa,33,59),(445,35,39),(0x7af51,35,51),(0x7e385,35,54),(0x3127ec,36,44),(0x222abe,36,46),(0xbaee8,36,48),(0x6ee46,36,49),(0x1e0361,36,53),(0xf86f0,36,54),(0xea47e,36,61),(13978,39,49),(50126,39,50),(45456,39,56),(0xe0bf9,43,48),(644,43,54),(21857,44,45),(0x3c247,44,49),(0x660a2,44,55),(0x8cd41,46,47),(0x11f2c9,46,48),(0x6f8ff,46,51),(0x784fd,46,55),(0x63de8,46,57),(0x2e835,47,54),(0xdaf22,48,54),(0xc24fb,48,61),(48243,49,57),(0x2dcee,50,54),(0xc6029,53,54),(0x111de6,53,55),(0x5202b,53,59),(0xb4528,54,54),(0x876f9,54,55),(0x9513b,54,58),(0xbc16f,55,59),(0x2722ba,57,59),(0xee076,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(230,![3,-9,-38,0,-3,20,23,28,3,-40,19,-31,-29]),(8599,![1,-1,3,0,-3,-3,4,-1,2,0,1,-2,1]),(746,![15,-10,31,0,-30,-27,40,-9,23,-4,11,-24,13]),(2423,![26,21,26,0,-26,-24,-27,40,-29,-14,13,12,-21]),(1023,![17,-28,-40,0,2,6,-5,28,11,-24,9,-5,-9]),(482,![1,-18,16,0,-20,-23,40,6,13,-9,-3,0,3])]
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
theorem conclusion : AffineWireTree.Solves t8189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8189

namespace W113Vega13.C00.N8190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x80e77ad9dd5d2bcccb42c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x512df1c23fca224cd9f20,0x110101011102,[.raw 2 0x35ddd5f 25 0xf370a350534052f052e0a21021d0418021602121e15013d02]⟩,⟨2,0x6c4f6453edbc10aa16528,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013d02]⟩,⟨2,0x60b9a89cbdc80a94ade68,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x1e7b5411980e5955c3de40,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x658ef9d62e438e10c10c,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02233d0a370f360f3514310a30052e081f041e061d0c153217]⟩,⟨2,0xeacdbab9be21962878548,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b0201963d7d366433643001c82c02280327141f0a1d0a160a12460e280d03f41b]⟩,⟨2,0x7ed070eedad735baf7e04,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x6e3677525664d167aae78,0x1001010101012,[.raw 2 0x1f77777 29 0x13d0203041e390f3728352334052f052e0a21021d0418021602123c17]⟩,⟨2,0x645ea5d7d5215483fb600,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x7443f02400cb8b80e2520,0x110201000111,[.raw 2 0x35fdfd5 10 0x13902013b0130012d06]⟩,⟨2,0x176d8da1c2dc49b89bfd8,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x7fc53ce818630bbe8b4c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013002]⟩,⟨2,0x18a8869e569c12a87d7ac,0x110210000111,[.raw 2 0x35f7fd5 35 0x2a73d01af3b028e3901f5341933192e012a019624301f441d44181c10049c19013002]⟩,⟨2,0x10154af26e54a78f555c6,0x110010021111,[.raw 2 0x35f7f55 23 0xf3b05360f340a230221021d041a02191e031913013502]⟩,⟨2,0xb5304cb1429c92f8e761e,0x110210001111,[.raw 2 0x35f7f55 30 0x6e3d373b053719343233322e01282221261f141d121a0c1801b419013502]⟩,⟨2,0x11c8e11be320fb8a07a754,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x854d9711ff5f84523c178,0x110121010100,[.raw 2 0x35ddddf 30 0x283c7d3b2d3701aa355034053201260e2102200e19020d7817013d020304]⟩,⟨2,0x58888af9201e2c4883fe4,0x1210001010011,[.raw 2 0x1dfddf5 16 0x13602013d013b01370135012b02090c]⟩,⟨2,0x4f238dea022507624c90,0x100101211001,[.raw 2 0x37ddd7d 25 0xf3d143705360f30052e142b1424061d04190a031415013802]⟩,⟨2,0x1ad8b26eaa84e35c72140,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0x3973de017139a0553d914,0x1011010200110,[.raw 2 0x1d77fd7 25 0x138020f3d143705360f30052e142b1424061d04190a031415]⟩,⟨2,0x1bbb6c1af3b7747f11978,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8190.length) := [(0x4481d23dbd38f103e08d8,13,49),(0x455f9c60b8a5510b7a308,13,54),(0xde28813d4bfbe55ea4ea8,14,14),(0xcc6f5f1ba60f69376d1c,14,39),(0x60a548dd567839a8ffc58,14,51),(0x6c401bc015f2c0a129de0,14,59),(0x7e9431d02a0aa19baebec,15,48),(0x89c12d41ef95407cb3728,17,24),(0x133f0999aa02bdf870c8a0,17,29),(0x3ad06839fc70070344506,17,53),(0x305e901bfb66cfd2bbf140,17,54),(0x2a4b9fe27c77421ff0b20,18,29),(0x4715c39a1d05a56d4762c,18,49),(0x10be141578c30b6e433700,18,54),(0x47efe7ca3dd37d52b5f48,19,29),(0x55bc2ada3036db49bf214,19,53),(0x170f3cb08bca400746144,20,43),(0x21170bb50cd64029713604,21,59),(0x34daf7311828da187a0a10,21,61),(0x30dd880de3ce9b98d2ebc,22,51),(0x21f36aab42f152c71924f8,22,59),(0x11746fc1668ada9f569f88,24,43),(0x14b50798ae9cfb67ab0c30,24,48),(0x1a6d34bc4a4bcacee79134,24,51),(0x653788476026b4297eac8,25,29),(0x65457873eac7c16307210,25,46),(0x63020367d3b6aa6885f80,25,48),(0x18c6f61c571da744e24df0,25,49),(0x31d11fe56007048e3ef254,26,43),(0x2dc8c9ab396faadf6c214c,26,46),(0x394f1686979cc1be78c38,26,48),(0x229c4624675c0a07722560,26,49),(0x84675babf21b3a65e02f4,26,51),(0x2fbfe4618f82d525f81b7c,26,54),(0x4335fc3d9e5ab3a51bed88,26,61),(0xe8d5e0a38b9631594e828,29,33),(0x61bccf2a8312b630cad34,30,46),(0xc8d875736508a23fd47ae,30,53),(0x10b4f7a0f514409cd8e890,31,51),(0x25cc0a21cc7905efbf6a78,31,55),(0x2c2f767b91c796da5b8106,32,53),(0x609382492ed9f39eacb0ac,33,51),(0xaa41d9119199247048b34,33,54),(0x35f090095a0277885f992c,33,59),(0xd243c057a759d9ca20b9c,38,46),(0x70f2c72e9b59eeacaedb4,38,48),(0x17c5b9eca7496437f5996,38,54),(0x30498995e8922524d17d6,38,61),(0x7977d6b1fa817cf110d4c,39,50),(0x2733f700dc1a8054f1c2a,39,52),(0x369a70b05fd315c0a90e2,39,57),(0x369d0c0c5298177c13992,39,59),(0x2373c018f701c9c36cdea,40,49),(0xfc9f6649230613e8f56a,40,55),(0x28cd6330c05e6efc3381a,41,46),(0x3a51d48f67c2c7b0e1bbb,41,53),(0x2bad9ba6292f17e7b3328,41,55),(0x122816217539fb7e3f0ef,42,53),(0x4d3f9f0305b15c742e1ba,42,59),(0x17aee03550f114ec9d874,42,61),(0x446b051dad329c68ec5e30,43,43),(0xcf861e8d92e4ed6198738,44,44),(0x1955a7c1354906bf2e03f8,44,55),(0x26ca6472c5367705cc1920,46,52),(0xb350ba00cb1d7594c1078,49,54),(0x9b60f98d1d2e402b7906,51,51),(0x4e1b16d42824ff075fda00,52,61),(0x3796e9b03acc1582621e64,54,54),(0x20a48f9a9e62121274a9be,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8190

namespace W113Vega13.C00.N8193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10a66c80b0d7c2296,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x66087ba35d988be42,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x2dbaba526965e10dc,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0xe2586430cafcbc4c,0x110101021110,[.raw 2 0x35ddf57 8 0x13c020104012d02]⟩,⟨2,0x6362b5a8c44caffe8,0x110101021100,[.raw 2 0x35ddf5f 8 0x13c02012d020104]⟩,⟨2,0xc275c74058025d940,0x1001010121100,[.raw 2 0x1f7775f 8 0x13202013d020104]⟩,⟨2,0x5855e58d3d95a02b4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x135020137020104]⟩,⟨2,0xcaf4fe467faeed034,0x120101010001,[.raw 2 0x37dddfd 8 0x13d020138020304]⟩,⟨2,0x709652edfd3bf5340,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013a013601330130022c020b]⟩,⟨2,0x4b47319690981ceac,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,0x2fab1671722848c40,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x4892e3f8164871d48,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1b5e76206d8be9d00,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x688a20056ebaf604,0x110010201111,[.raw 2 0x35f7f55 10 0x1370222020106013502]⟩,⟨2,0x71cc3def17bf6d294,0x110110201110,[.raw 2 0x35d7f57 27 0x53405310f2c142b0a241422041f061e0614041014012d17013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8193.length) := [(0xf0837b4723e4d1bc0,1,17),(0x697658602d877504c,1,39),(0x2ac991317fe3dc4780,1,51),(0x1140e8f3b1fccc962e,1,54),(0xa532633f00c5c4eec,1,55),(0xd5adbb12206f5a7cc,3,13),(0x1a6413c4923ed7caa4,3,15),(0xcab172ebfa2d1f9e8,3,38),(0x5705af3abc4726090e,3,51),(0x1a920d9cccb5159284,3,52),(0x1ad0f670fa9b84d468,14,51),(0x292d8bd17a06df334,16,59),(0x6f503b86239421668,17,43),(0x929fe5272b1e46e50,18,49),(0x8ab07da4bc0598dea,18,54),(0x1053711bc277fe52d4,19,43),(0x5a8cbd8101a55c6ee,19,54),(0x5e2fa812f93e214,20,39),(0x1c72ddb6d93eb0d46c,20,43),(0x45743e9ab1a50eda0,20,46),(0x7feeaabdd99c9a98,22,39),(0x7fe00c0e373f244c8,24,43),(0x12e3cde5d75d94fa00,24,46),(0xa11fdeafbbbe8eed0,25,35),(0x10d94594cd0c2ca194,26,54),(0x3bc42ee1af93f0a4,29,39),(0x6ca4f9544d5108004,29,43),(0x1c6c2089c936191e14,29,44),(0x10b999db4eff5c3194,29,46),(0x3081b276b97866f5b4,29,54),(0x59c91444860d5384,31,39),(0x91eb3fcf722e586c4,32,46),(0x28645b8ec40e8ea4ec,33,46),(0x1b390b2f0a4fdd850,33,54),(0x1e3a7d4dc0b9cd7c40,35,45),(0x5176e6fc291614c5b8,35,58),(0x383e8f1de501baa9c8,36,48),(0x6187ffed53f9b4d268,36,49),(0x1d14202f0174b68ec4,36,54),(0x7cc54eb8e86acc99c,36,56),(0x8c4aac00159dc14c84,36,60),(0x1a4fbf3da39d9d07e,38,46),(0x2df811006cd55dec,39,44),(0x15bcad0e9858cb880,39,46),(0x15bc7d8faa4151318,39,51),(0x1aa13e1a358f3ec8c,39,52),(0x3a5ec1221b67e54ee,39,56),(0x3bb4673af992320b4,39,57),(0x5e4944b98496148a,39,58),(0x12d65722df0c6f920,40,46),(0x23d30204e21e541fc0,43,43),(0x3620fc4d1c65f65cd,43,48),(0xe2622a1454e4a99d6,43,51),(0x271e5d406596904d9d,43,53),(0x2a295257c6d38c9c26,43,54),(0x1111230d9c6d1690c0,44,44),(0x5512d8810e2fa60447,44,48),(0x9395db2c52e5195a0,44,49),(0x352bbc8e1ed80d61f8,44,50),(0x16330d5c77317cda57,44,53),(0xc88bfa4030d4396f4,44,56),(0x10bfa05c63fe843ee0,44,60),(0xf5ebfd27bebac0b5e,45,59),(0x654efa7511b4a70a,46,48),(0x1233f40d2350b6eda,46,60),(0x3620fc4d1c65f65cd,48,49),(0x15e46fd1b7f366c0b0,48,54),(0x155598c067da497aef,49,53),(0x229dd17e9b8e5fabe2,50,51),(0x4104fa79cfcc430c0,51,54),(0x2c3f322c1cab48a8a0,51,56),(0x34690dab57675793c8,51,59),(0x1f19c1b7deb3578458,51,60),(0x91c711d0a5f01e6014,53,53),(0xe8a6a039e818c922e,54,54),(0x3dbd59768f9943438,55,57),(0x172caa7ee79560e3e0,57,60)]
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
theorem conclusion : AffineWireTree.Solves t8193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8193

namespace W113Vega13.C00.N8194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xa5a6a208a9249678ae6e,0x2001010101110,[.raw 2 0x3f77757 6 0x13d02012f02]⟩,⟨2,0x31a32dfd002ed3c9fca0,0x1001010201110,[.raw 2 0x1f77f57 33 0x13d027d3b7d347d2f03902e0429012801fa243220321f3c1d281c01a01903f419]⟩,⟨2,0x2e8362aad887d50ce00a,0x1001010101210,[.raw 2 0x1f77777 23 0x13d020a3c0a3b19390f34052f0220021d041802172313]⟩,⟨2,0x1506226c4babe0af14e3e,0x1002010101110,[.raw 2 0x1ff7757 37 0x13d0206d23b04d837643501af3402de334b2f03a92e1128032607981d641b028e1810cd19]⟩,⟨2,0x15d89f56b571d35d89e22,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x3241f3eaff3ef2a78cc,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x3b4a328cec1b4987bb5e,0x1000210101110,[.raw 2 0x1ff7757 39 0x13d02240406d23b04d837643501af3402de334b2f03a92e1128032607981d641b028e1810cd19]⟩,⟨2,0xa1b84de36dd0a24dafaa,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013d013c012c022408]⟩,⟨2,0xa1d830aea282697217fc,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013c020104]⟩,⟨2,0xed2f7e6b04203d7c0322,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a3d053b0539053605300a2e0221061e021d1413]⟩,⟨2,0x15ce6616f0fb89ad12afa,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x116ce43ca3709ee6eb888,0x110101010201,[.raw 2 0x35dddfd 23 0xa3c0a3b19390f34052f0220021d041802172313013d02]⟩,⟨2,0x1bb495347738bd94a92e,0x110121010001,[.raw 2 0x35dddfd 12 0x13c012d012c022408013d02]⟩,⟨2,0xa285a56e76ed9be97604,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x67aa0ae3696768e0b300,0x112101010001,[.raw 2 0x35dddfd 37 0x6d23b04d837643501af3402de334b2f03a92e1128032607981d641b028e1810cd19013d02]⟩,⟨2,0x284e7a65f54c9bd4ea0c,0x110101201110,[.raw 2 0x35ddf57 23 0xa3d053b0539053605300a2e0221061e021d1413012d02]⟩,⟨2,0x246c31a7d0d98faa785c,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3b05370536052e0a2c0a24041906140f11]⟩,⟨2,0xf3ea8dbecd4e2424c2a8,0x110101021100,[.raw 2 0x35ddf5f 8 0x13c02012d020104]⟩,⟨2,0xa20ebe2410592d95d0ce,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02233d233b193a37363c335a2c01270a240c1d0a177315]⟩,⟨2,0x300998abd84634b2be9a,0x110101011200,[.raw 2 0x35ddd7f 6 0x13c02013a02]⟩,⟨2,0xdfd3e7e5da16368c33a6,0x110112001110,[.raw 2 0x35d7f57 12 0x13d013c012c022408013b02]⟩,⟨2,0x58fb2078514ab7c73c7a,0x110012001111,[.raw 2 0x35f7f55 8 0x137020104013502]⟩,⟨2,0x66b168487354ad08ba40,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xc183f87eb171c34a67a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0x205db39e59912afc163a,0x101001210001,[.raw 2 0x377ddfd 27 0x13b012c012b060a3d053c0538053605313224021e041604141e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8194.length) := [(0x8accde04c5088163b9ea,3,38),(0x112e25a8ed01c17edbcd6,13,54),(0x318a750108e5a749795c,14,14),(0x1c964478cce558593ada,14,39),(0x393e8028de68be6924fc4,14,44),(0x1a2b7e83fbf266ab0e36a,14,54),(0xde4dbfbf574963f3af84,16,52),(0x33327355bc09046ec52e,17,43),(0x406ce266f16c34aa53c72,17,54),(0x1359141855256060e1c20,18,24),(0xb0be037c4ccc006c61d4,18,29),(0x1601b8186ae2f181c48a8,18,43),(0x1576a3ebb49e19958cd1c,18,49),(0x1f8438d49522cc69edbcc,18,52),(0x1853bf856213faf72f526,18,54),(0x6fece00f940056fce518,19,24),(0x7a63f8d12ef851072724,19,29),(0x11c0dc43db3bf220e8834,19,43),(0x25c68241902d9e99864c,22,25),(0x2dcae65ab1a0bbb7e9b8e,22,51),(0xbd2735ce160ab990f26e,22,52),(0x732be82e08ee15561f78,22,55),(0xeca320f8fecee5c626c4,23,53),(0x36511c5f68b855e1876,24,39),(0xeca320f8fecee5c626c4,25,59),(0x2991d7a6bd41ab5c56316,26,43),(0x5b8b8f93eb363afd6ae78,26,51),(0xaa7954f15b3b1addad22,26,54),(0x320185372a8cbaa9f7ebc,26,61),(0x15529ed11b1384d8ceb4,27,31),(0x148e609d2fbf2f1446c8,27,39),(0x76946519d836930f76bc,29,29),(0xd25e2ba51ca1d5016e64,29,32),(0x194ccab412524ed428a2,29,38),(0x831082cc27ca46a15da,29,40),(0x72ab09cd3c2c0e93ba0,30,51),(0x72ab09cd3c2c0e93ba0,30,53),(0x495507f8e47270a9a734,31,31),(0x1f00b44b21b3cd5b874ca,31,51),(0x1a2cc27fec8024f4aefb0,31,55),(0xcbb4fdcd8365583c75de,33,46),(0x76edff290b0b3c0281e3e,33,47),(0x22747f3b9f79a555771ea,33,51),(0x1ea4f9252bbd6c4446246,36,38),(0x15ffe11e95a35c574f29d,38,46),(0x7da69eafdeb160746577,38,48),(0x9189f29a7a3ba3ed7095,38,61),(0x1370af00db8aef22428,39,44),(0x487728df02541e971693,39,51),(0xee8353738f08bac0117,39,52),(0x13c31c23200c1445406,39,53),(0x1d0e23d0de3b7f0853cd,39,56),(0x1f276345ace9cb1c18e3,39,60),(0x2e989d04927a41f4cc8c,39,61),(0x5b0ef9831f4d83a31296,40,44),(0x5433cc34aba1fd2b07b3,40,45),(0x3b31dcdf1ce1ab4a321,40,49),(0x2ec9f548f677a8efcb01,40,51),(0x102403c2c8ca263df72b,40,54),(0x591ef54f50c64709888f,40,55),(0x56882d18211804a31f9f,40,59),(0x2f936ec15527944d8470,41,51),(0x9284380657a0bb2c5df4,41,53),(0x6703b97cd84b2ac1b689,41,59),(0x1a61a715daed220ff41a,42,44),(0x3a23a6c41a84a1a6bc6b,42,60),(0x13eb2e99e810f933a1cb,42,61)]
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
theorem conclusion : AffineWireTree.Solves t8194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8194

namespace W113Vega13.C00.N8195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x809684e1e54cae0d916de32,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x355a18e951994f08b1208e8,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0xdf20c0d4f970c80025c79b4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x983e751f01a9af2890dcc02,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b0201963c7d366433643001c82c02280327141f0a1d0a160a12460e280d03f41b]⟩,⟨2,0x34ada2b766d25fac7a084ac,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x56a1dce97c7a5213b68cd3a,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x3e64fc61cba9406d3fd4b3a,0x110101010102,[.raw 2 0x35ddddf 27 0x53b0f39053705350a34052f02210220021d04181915013c020304]⟩,⟨2,0x3e222d8e185b8e00bf7f3e0,0x110210001111,[.raw 2 0x35f7f55 23 0xa3c05340533052b0221041f021d02140a030f13013502]⟩,⟨2,0x34b7f311e900c34e12b242c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x124fb941ee96febf582e182,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x10da9f616329d9dc91504a4,0x1001010101012,[.raw 2 0x1f77777 27 0x13c020304053b0f39053705350a34052f02210220021d04181915]⟩,⟨2,0x97cdd1795dc2d2a2e661c74,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0xabf30ec9633151cbb6552f0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2c374146b21414b7c06e026,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x520722beea911194946dc4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0xa63b13864804acf2307f16,0x100101210001,[.raw 2 0x37dddfd 14 0x13b012c012b0224080138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8195.length) := [(0x147c70bf9557abbff99d7d2c,3,13),(0xc515933b75031f232eb1ef8,3,26),(0x34ac72fbb6173fa6269e6dc,3,33),(0x4f94d061021d75776c47d4,3,40),(0x602057bf52822a51b0d6388,13,48),(0x116aafab5a8af59818951f8e,13,49),(0x6dbbdf4250efa5f89772a9e,13,54),(0x240ea6eb94d736fe5f1efa8,14,14),(0xf442d544546f99c250a0bc,14,39),(0x4e4d1b7a8c06754afc294c0,14,44),(0xb6b5a0af31c485bd5ca0abc,14,51),(0xf7fefa55edbac578a333b9a,15,46),(0x16a3e2e8c2e39e98aa747de6,15,48),(0x7ab926575772cdc599ba4fc,16,43),(0x6c6c513bf816494c25672f8,17,29),(0x12f82ef84d23142e234aed2e,17,43),(0x4638db07f332f94e37c1802,17,51),(0x4af7f2e9dafb202af15631a,18,49),(0xa7826e4a3b366a664b249c6,18,54),(0x315652037aad9bd20d0c7e4,20,24),(0x2acc64da83a2f3a78ae94e4,20,26),(0x2300d07654b99e445de0b10,20,33),(0x4edcce5f1269af695070e16,20,43),(0xd4c294e3dc34fc19ce4cac6,21,51),(0x136d7831f73fc38238b6d5c,24,24),(0x3eff581a4873a4efa1c374,24,39),(0x2d071506d536c19ace295be,24,43),(0x220205b4e8618cd80e404778,24,46),(0xfd2b902b2959603494146f0,24,48),(0x1341db159cff5bea24f1da00,25,46),(0x86e104a8b9bc0da6b3617e0,25,48),(0x5439860da5d400d077d7030,25,49),(0x21e8dbc392d1d3ef46865a02,25,60),(0x1261df86d203b1235ea1c628,26,43),(0xe0badbdbad61a6cc8cb281a,26,49),(0x1003b37070ac6d3f1690daa,26,51),(0x25b1a1edd92dbe0b28803fe0,26,54),(0x258a1037644a9f495677c114,26,60),(0x27898cfbf0842fb5fb118c,27,39),(0x14526cea4a82cf5f73e2c5b6,27,60),(0x333382368e319cc58fb423c,29,29),(0x2becf52bea10a82f0326674,29,55),(0x7350a63269fef386ff9ae5a,29,59),(0x165a565f76c8a225e23a3ed6,30,46),(0x7b78ad2c4fda4705ac0d8fe,30,48),(0x139aefb94ed1e9f0a902778,30,60),(0x4ceb439b30abe7ed6fda6dc,31,31),(0x50aca5125af7f0af3ba07fc,31,51),(0xbf68aa8a846d2d916cd320a,31,55),(0x2d60c162c740749a76f88452,32,53),(0xcf440bd7fcd4c5fc7bcfc0,33,39),(0x9bb008b026c22bdbc17a7e0,33,48),(0x2bb5e74070555cceee4cf4a8,33,51),(0x7bc33a6bbc62403c97edb3,38,46),(0x3ad4be3516bc3c3cfe020f1,38,48),(0x10debf0f50772357c7476b8,38,51),(0x582b8eadcd0ef7c2995cc8e,38,60),(0xdb315178091fef6834d931,39,52),(0x115edb3b9c80c066fdaec6d,39,55),(0x18f4d1adfff2d3164c2a2c8,39,56),(0x17e5c3163a99381fa85e1a,40,49),(0xe9255129d956108f53184,40,54),(0x68ceeda443b7e86f6d804a,41,48),(0xf6defb29a256445c14bfe2,42,51),(0x4ae194fed29b7c1c7473bf,42,60),(0x3b78a3ced387e5e803c6a699,43,49),(0x11e818a8e0b6742ea2292c68,43,54),(0x164a4987b6b88684ca3e8502,44,55),(0x4143c9fcec857b17665a0f35,46,52),(0x20cee2464c805544b074af66,49,49),(0x2a2ec4ea8c3f53fb1094fe7,49,54),(0x9ec295886fe9a1971316204,51,55),(0x646f592d23a42901d2aa5ae,52,59),(0xadd4453c5081e9cff6c5aea,52,60),(0x152f9708ae7d3757d278e62f,54,54),(0xb646cc339cbd910f8bbf5cb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8195

namespace W113Vega13.C00.N8199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b070,0x110101021110,[.raw 2 0x35ddf57 10 0x1390202020106012d02]⟩,⟨2,45411,0x110101021100,[.raw 2 0x35ddf5f 10 0x139020204012d020104]⟩,⟨2,72446,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩,⟨2,93977,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ed9a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fb80,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201390202020106]⟩,⟨2,0x1b83a,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x2a500,0x1001101120000,[.raw 2 0x1f5d7ff 10 0x1350201340203020106]⟩,⟨2,4098,0x1110120001100,[.raw 2 0x15dff5f 25 0x1330205390f360534052e052c0a230421021d0e190a011915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8199.length) := [(1652,0,0),(3702,0,1),(4962,0,2),(5713,0,3),(3290,0,4),(4291,0,5),(3277,0,6),(3369,0,7),(3979,0,8),(4141,0,9),(4365,0,10),(4432,0,11),(3828,0,12),(0x2971a5,0,57),(2273,1,1),(4260,1,2),(3424,1,3),(3671,1,4),(4263,1,5),(0x36e873,1,6),(4369,1,7),(4516,1,8),(3450,1,9),(3543,1,10),(3700,1,11),(0x20c104,1,12),(0x1d44ff,1,14),(0x547d5b,1,35),(0x30559b,1,36),(0x5ce3b,1,46),(9854,1,53),(0x12e7d0,1,56),(1990,2,2),(2890,2,3),(3751,2,4),(2917,2,5),(4265,2,6),(5055,2,7),(3439,2,8),(3917,2,9),(4057,2,10),(3732,2,11),(4561,2,12),(0xd6377,2,36),(0x1a08fd,2,44),(0x416418,2,46),(0x3b6e8,2,56),(1806,3,3),(4815,3,4),(2207,3,5),(4878,3,6),(3809,3,7),(1936,3,8),(5276,3,9),(4788,3,10),(4315,3,11),(4795,3,12),(0x2ec21,3,22),(96055,3,24),(0x2a15dc,3,45),(0xc84f3,3,51),(0x15e90c,3,52),(0x5c86d,3,53),(2148,4,4),(4760,4,5),(3786,4,6),(2900,4,7),(4118,4,8),(4091,4,9),(3875,4,10),(4167,4,11),(3569,4,12),(2067,5,5),(4510,5,6),(4322,5,7),(4237,5,8),(3453,5,9),(3278,5,10),(3303,5,11),(3930,5,12),(1814,6,6),(3306,6,7),(4266,6,8),(4072,6,9),(3962,6,10),(4193,6,11),(3567,6,12),(2497,7,7),(5135,7,8),(2915,7,9),(3610,7,10),(3587,7,11),(3718,7,12),(2439,8,8),(2922,8,9),(3094,8,10),(3093,8,11),(3822,8,12),(2638,9,9),(4594,9,10),(4683,9,11),(3920,9,12),(2340,10,10),(4429,10,11),(4337,10,12),(2167,11,11),(4214,11,12),(2094,12,12),(0x260864,12,46),(82073,14,22),(0x197e6,14,51),(0x2467a,14,57),(0x69e30,18,45),(3047,18,51),(83475,18,52),(0x3f97e,20,46),(33204,21,46),(0x23b32,22,31),(0x21cc9,22,35),(0x78625,22,43),(0x48a97,22,57),(0x3d661,25,43),(0x4ae02,25,45),(0x8545c,25,51),(0x409d4,25,54),(0x457b5,29,31),(0x35933,29,35),(15877,29,39),(70803,29,57),(0x26aec,31,45),(0x3f597,31,51),(0xb552d,33,46),(0x4cb71,33,56),(0x123470,35,36),(0x788eb,35,45),(0x17461c,35,51),(0x2272bb,35,54),(0x2410fb,36,43),(61341,36,46),(0x199277,36,50),(0x5ce27,36,52),(0x4f404,36,53),(0x21b316,36,54),(0x383e2b,36,57),(5202,39,43),(0x5c3d3,43,44),(22605,43,56),(0x6f6cb,44,52),(0x761b8,44,53),(0xd94e5,44,54),(0x1e7d51,44,57),(0x59468,45,54),(0xbecc0,46,50),(0x1124ae,46,51),(0xb73ee,46,52),(0xb7d87,46,53),(0x16c142,46,57),(0xa6d0a,48,51),(0x16105a,50,56),(0x6938e,51,54),(0x8f1c4,52,56),(0xf3767,53,57),(0x699ab,54,54),(0x861d4,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1846,![6,-40,-23,3,8,-11,4,6,-2,2,12,-1,-2]),(212,![22,-2,3,-4,-2,9,-4,34,20,-34,-11,-40,-14]),(0x33396,![0,4,1,0,-1,-2,3,-2,1,-1,3,-1,-2]),(327,![16,-17,-2,40,7,-22,4,-29,-40,37,26,22,9]),(2933,![14,6,39,6,-37,-29,-13,40,-5,-8,15,2,19]),(721,![5,-1,-4,5,13,11,-8,-14,-5,-40,19,-2,37]),(2723,![30,0,-26,-40,17,-25,21,18,-19,5,0,-8,13])]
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
theorem conclusion : AffineWireTree.Solves t8199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8199

namespace W113Vega13.C00.N8202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,41497,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩,⟨2,10536,0x1001210101110,[.raw 2 0x1f77757 34 0x463a018c397838019136193301270a24121f1419081702162e14121002e31b013702]⟩,⟨2,0x22d83,0x110101021110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩,⟨2,55374,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2fbdc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,30425,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013702]⟩,⟨2,0x18b7e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013b020104]⟩,⟨2,53866,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,57125,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,58771,0x110101010002,[.raw 2 0x35dddff 8 0x137020139020304]⟩,⟨2,0x27095,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1350201390134012e012c02240223040302010211]⟩,⟨2,51772,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,41224,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8202.length) := [(1404,0,0),(1969,0,1),(3477,0,2),(3220,0,3),(2101,0,4),(3370,0,5),(2511,0,6),(3779,0,7),(3318,0,8),(3696,0,9),(3043,0,10),(3345,0,11),(2257,0,12),(1512,1,1),(3978,1,2),(1731,1,3),(2172,1,4),(3659,1,5),(3138,1,6),(2162,1,7),(5077,1,8),(1869,1,9),(4044,1,10),(2788,1,11),(1852,1,12),(0x9e707,1,46),(1344,2,2),(3204,2,3),(4030,2,4),(2085,2,5),(4466,2,6),(2542,2,7),(2495,2,8),(3489,2,9),(3290,2,10),(2088,2,11),(4462,2,12),(1942,3,3),(2549,3,4),(2425,3,5),(3355,3,6),(4102,3,7),(2492,3,8),(4366,3,9),(3195,3,10),(2567,3,11),(3716,3,12),(0xab728,3,14),(0xc6f29,3,29),(0x2948a4,3,45),(0x1799a3,3,46),(0x13fa85,3,50),(0x3d0adc,3,51),(0xaa088,3,52),(0x64125,3,53),(0xb1b30,3,54),(341,4,4),(3806,4,5),(1550,4,6),(5000,4,7),(3948,4,8),(3945,4,9),(2534,4,10),(4092,4,11),(1280,4,12),(1087,5,5),(3906,5,6),(3887,5,7),(3127,5,8),(3952,5,9),(2077,5,10),(2642,5,11),(3759,5,12),(1202,6,6),(2960,6,7),(3346,6,8),(2737,6,9),(3810,6,10),(3352,6,11),(1812,6,12),(0x26b5a,6,54),(304,7,7),(2713,7,8),(589,7,9),(4362,7,10),(3260,7,11),(3710,7,12),(1472,8,8),(2820,8,9),(2299,8,10),(3326,8,11),(3047,8,12),(366,9,9),(5095,9,10),(3207,9,11),(2975,9,12),(1155,10,10),(2388,10,11),(3826,10,12),(1476,11,11),(3638,11,12),(1400,12,12),(0x5cd1a,14,44),(6904,14,58),(0x28a86,18,49),(81490,18,54),(31884,18,58),(66536,20,31),(78372,20,46),(10021,22,35),(0x6dc18,22,43),(41974,22,46),(9326,22,51),(0x1a02e,22,59),(12047,25,43),(8926,25,51),(0x925f4,25,54),(98076,25,56),(0x1c6bc,29,31),(15240,29,39),(2613,29,56),(0x3a7a4,31,46),(18339,31,49),(0x26bbb,31,54),(0x56c3b,31,58),(21397,33,46),(0x225bb9,35,54),(0x179086,35,56),(0x21f5d9,35,58),(0x163fce,36,43),(0x51950,36,49),(0x1112dc,36,52),(0x9b3e6,36,53),(44922,36,54),(0x2c0dfe,36,59),(1030,39,49),(18857,39,51),(11478,39,54),(55399,39,58),(0x171819,43,53),(55866,43,56),(0x98ad2,43,57),(53609,44,51),(0x1bbece,44,59),(0x3d5d2,46,46),(0x5382f,46,49),(0x11f17f,46,52),(0xbf1a5,46,54),(48486,46,58),(0x272683,46,59),(75683,49,56),(0x16ef41,51,57),(0x4993b,52,56),(0x45b16,54,56),(0xba28e,55,56),(0x56cf9,56,58),(0x1c57b9,56,59),(0x7e899,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16,![15,-40,2,33,1,-7,6,-1,-20,22,11,-12,4]),(814,![3,6,-13,9,28,18,7,-40,-9,-8,0,4,-7]),(2545,![6,-40,-30,-4,16,5,13,13,17,-6,-10,-10,-13]),(0x1903a,![4,0,1,3,2,-1,-4,1,-1,-1,-3,0,-1]),(200,![15,5,-12,9,31,-3,13,-35,-7,-40,27,-3,21]),(70950,![1,-4,-2,1,2,1,-4,2,-1,0,-3,3,1]),(161,![9,-38,-25,7,18,7,-40,24,-11,-2,-28,34,15]),(1388,![4,-40,-14,-3,19,-5,18,-14,18,-7,9,-21,2]),(539,![4,13,-16,-23,15,12,-1,-14,21,5,-24,9,-40]),(605,![17,20,0,19,33,11,-7,-40,-20,-27,4,4,11]),(476,![17,34,-34,-9,34,-37,36,20,-19,40,-35,-20,37])]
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
theorem conclusion : AffineWireTree.Solves t8202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8202

namespace W113Vega13.C00.N8203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x18d80e6b11a80c54873afb2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3d52b8504be2a291b2a2e6,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x3b1986216758583b102fca,0x1001210101110,[.raw 2 0x1f77757 28 0x4b3b4b3a19394b384b36022a03271e1f141a1e181e1402ac17013702]⟩,⟨2,0x56982879ff56e72a96ff40,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013702]⟩,⟨2,0x79f718214989084a94338a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013b020a020606]⟩,⟨2,0x21f85f3251ec5aa463a78,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013b020a04]⟩,⟨2,0x56529e4a228f20623948da,0x110101011102,[.raw 2 0x35ddd5f 10 0x1370203020206013b02]⟩,⟨2,0x461fa6504a41f4f0cd744e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x10e369bfc534954ee83d0b8,0x1001010100012,[.raw 2 0x1f777f7 10 0x13b0201370203020206]⟩,⟨2,0x1e4463aeaa4fc9fdc9ce78,0x110201010001,[.raw 2 0x35fddfd 28 0x137024b3b4b3a19394b384b36022a03271e1f141a1e181e1402ac17]⟩,⟨2,0x10386da5666feb0ecda2e0,0x110101010002,[.raw 2 0x35dddff 8 0x137020139020304]⟩,⟨2,0x5d5c1ceb4d6b4378e1ab6e,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020304013902]⟩,⟨2,0x164f216e9d0dbf37379aa24,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x7effa2e14133ddeae88d28,0x1001010101012,[.raw 2 0x1f77777 10 0x13b0203040137020204]⟩,⟨2,0xd827ad56867bb044894a58,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x2586d098c2999859ddc832,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x22bf607f9ebb1fbbb4fe22,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x135020a3b0536053405330421021f021d02100a030f13]⟩,⟨2,0xf1d6d5edbf3bf7346cab32,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x659150f37ba7ab096e6986,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x1219a020f1be5341576be6,0x110010201111,[.raw 2 0x35f7f55 36 0x1dc3b6e34373101be2e01872c372b012803ea234c21621f401a36103c0303ea1b013502]⟩,⟨2,0x35ae18eb5c57979d850554,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x11d343688c94e446827afc,0x1201011010011,[.raw 2 0x1f75df5 12 0x13b01380134020608012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8203.length) := [(0x1302194ba3dbc9cdee67258,3,13),(0x2970dcb805ea1935c1116f0,3,26),(0x652997d5c16268d21bd874,3,38),(0x15e48ef6f25cc679da4574,3,40),(0x4c6d171f74cf18bf55010e,3,41),(0x1071e5bee57e7530486c04,13,31),(0xcfcd0190cb85b6a20b910c,13,51),(0x1289f3feaf66325753149e0,14,14),(0x7c1050bbfd7f5c0c1e41f0,14,31),(0xfc5b9126a73c9b67df86e8,14,44),(0x3e29fa45b0bd7d933920ac,14,51),(0x251a6b52c7ead45e708ed2,16,58),(0x4d0b2eb528c7654c8b26ac,17,43),(0x12efea41771397780a52eea,18,49),(0x3b1d866820baf22bbc6431e,18,50),(0x1cb099ea587c400c56d1074,18,52),(0x14adfff34e4502dfa2e6dc,18,56),(0x1234c7a5853e93dbb07beb6,19,56),(0xfe37ac2f3279e9320cee3a,21,51),(0x4aed14f675196efabcc128,22,51),(0x12e4c1341696f6b0e3b17cc,24,36),(0x9aa293b6b0f745b8dc27fa,24,58),(0x26c4acc4f0ad97dae0f2686,25,48),(0x209d23bdf708b4bbdff7f0,25,54),(0xda9b24b1f0895bde5bc43e,25,58),(0x1a62732a9cfa5952c225f06,26,51),(0x66c8a47637ac1c101a2848c,26,59),(0x251a6b52c7ead45e708ed2,27,51),(0x8165e91388a2f79a7452,29,39),(0x10508469b72434d5f3be492,29,53),(0x297cdfaa09d3c62e5cf3ea4,29,55),(0x114a5bdb212ff9ff874aa6,29,56),(0xe34fa7d1de46ea932bed6e,29,59),(0x15691f9d579c330d08c6288,30,54),(0x394587c2ad1b0431714610,31,31),(0x56e42001aea059a3052ca4,31,33),(0xddb086b1b6122388c871bc,31,49),(0x1246542bb35ed5b236c8354,31,50),(0x2b57eb6a71d8c55e3d1138,31,52),(0x50ff12ef684c19a985bc44,32,46),(0x101255f2cf2f34555889526,32,48),(0x4d834a1907f9e41430a4de,32,53),(0x4802a55a4648724e9f4c5c,32,54),(0x58e6ec91e3413222fda7cc6,33,51),(0x2ca84d9f53ac8a4ef06ca80,33,56),(0x3a57f8b1d32ee8476cf877,38,46),(0x18e76529584c90d4368208,38,51),(0x1908299eba80206f3a5b87,38,54),(0x3485c2d08ea8eea4955372,38,58),(0x64ccc3bf80a897e88e847f,38,59),(0x5fe11a65e3b8f45599ff2,39,39),(0x6d4d00963cfeb0c56d77f4,39,52),(0x1ddc0786bcdfb38134a11c,39,53),(0x2b59eaefc1fce872e1988d,39,54),(0x44a038af8d8903605ad876,39,58),(0x3b7173476779281d7ead1a,40,48),(0x3766b8fe924b35d8f2a97d,40,51),(0x2484f7520b722018dae131,40,55),(0x513c428dd53774ee8f335,41,48),(0x2297dea5c68034ec2a4b9,41,54),(0x104d068e760a8e807e80ac,41,56),(0x3652ca394f623da844d62a,42,53),(0x173a80431253a9e3fe5e8c,42,54),(0x2a302d47f08453d8284bbf2,43,43),(0x57d4e0260244a86f68e9d0,43,49),(0x3b07c26bc2dea91e47e8096,43,58),(0x4e665e3a38024475b40f82,49,58),(0xa09e5a6d3fc7c79c770048,51,52),(0x4642110cb4e467a6c1df039,52,59),(0x2ecdb375f00da85612503a5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8203

namespace W113Vega13.C00.N8205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x344dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24b1f,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013702]⟩,⟨2,23124,0x1001010121010,[.raw 2 0x1f77777 8 0x13b020137020204]⟩,⟨2,9874,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,25886,0x110101020001,[.raw 2 0x35ddffd 8 0x13702013b020204]⟩,⟨2,27028,0x110101010002,[.raw 2 0x35dddff 8 0x137020139020304]⟩,⟨2,0x200c8,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020304013902]⟩,⟨2,40128,0x110101020101,[.raw 2 0x35ddfdd 8 0x137020204013b02]⟩,⟨2,99124,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1350201390134012e012c02240223040302010211]⟩,⟨2,3967,0x110010201111,[.raw 2 0x35f7f55 21 0x1390134012e012c02240223040302010211013502]⟩,⟨2,51791,0x110121000101,[.raw 2 0x35ddfdd 10 0x13a0224020206013b02]⟩,⟨2,0x190da,0x1001101120000,[.raw 2 0x1f5d7ff 10 0x1350201340203020106]⟩,⟨2,0x1d749,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8205.length) := [(4271,0,0),(9078,0,1),(8395,0,2),(8645,0,3),(8758,0,4),(8682,0,5),(9043,0,6),(9219,0,7),(9230,0,8),(9027,0,9),(8811,0,10),(8567,0,11),(8325,0,12),(4860,1,1),(8721,1,2),(8587,1,3),(8770,1,4),(8486,1,5),(8821,1,6),(8371,1,7),(8376,1,8),(8951,1,9),(9425,1,10),(9121,1,11),(9923,1,12),(0x1a65e3,1,46),(5147,2,2),(8534,2,3),(8103,2,4),(9243,2,5),(9174,2,6),(8892,2,7),(9043,2,8),(8684,2,9),(8212,2,10),(8756,2,11),(8614,2,12),(0xfd0d1,2,46),(4465,3,3),(8829,3,4),(8883,3,5),(8694,3,6),(9080,3,7),(9287,3,8),(8618,3,9),(8982,3,10),(8612,3,11),(8174,3,12),(0x7f26d,3,45),(0x2b0ad9,3,51),(0x192bb8,3,52),(0x59f0b,3,53),(0x11398c,3,54),(0xb1066,3,59),(4591,4,4),(8696,4,5),(9013,4,6),(9203,4,7),(8968,4,8),(9225,4,9),(8483,4,10),(8581,4,11),(8383,4,12),(4534,5,5),(8843,5,6),(8907,5,7),(8953,5,8),(8700,5,9),(8555,5,10),(8773,5,11),(8521,5,12),(4550,6,6),(8652,6,7),(8359,6,8),(9180,6,9),(8206,6,10),(8948,6,11),(9220,6,12),(0xe1d13,6,54),(4301,7,7),(8382,7,8),(8791,7,9),(8628,7,10),(9036,7,11),(9056,7,12),(4219,8,8),(8416,8,9),(9141,8,10),(9207,8,11),(9340,8,12),(4676,9,9),(8200,9,10),(8820,9,11),(9011,9,12),(5229,10,10),(8956,10,11),(9222,10,12),(4310,11,11),(8492,11,12),(4348,12,12),(0x61514,12,46),(0x8e986,12,58),(0x25ba0f,12,59),(0x25859,14,58),(0x3008f,18,59),(0x1d409,20,56),(0x860a8,22,35),(28916,22,43),(86896,22,51),(4837,22,58),(0x19f58,24,35),(40994,24,58),(0x2e33c,25,43),(0x8e20c,29,35),(0x1e12a,29,56),(0x4a677,29,58),(0x29cc4,32,36),(0x30040,32,46),(0x5e3dc,32,56),(30924,32,57),(0x16ef59,33,36),(0x1eec8,33,46),(0x46389,33,56),(0x99740,33,58),(0x603fb,33,59),(0x142318,35,50),(0x52245,35,52),(0x32bc89,35,54),(0x1b7077,36,46),(0x5228e,36,49),(0x611f9,36,50),(0xed209,36,51),(0x31be09,36,52),(0x2c888b,36,53),(0x14d020,36,54),(0x125853,36,56),(0x3b9de,36,59),(1940,39,43),(9574,39,51),(23024,39,54),(15077,39,56),(91739,43,46),(0x1fdbd,43,48),(0x68a61,43,53),(0x2c845,43,57),(0x7b949,43,59),(0xfb888,44,51),(0x91565,46,46),(0xca802,46,50),(59527,46,51),(0xf87b8,46,52),(0x49de3,46,53),(98147,48,53),(59890,51,56),(0x65f72,51,57),(0x64e50,51,58),(0x110b8c,52,56),(0x1b74ce,52,57),(0xdea2d,52,58),(0x1531e3,53,58),(0x20b64,54,54),(0x32a5b,54,56),(0x30254,56,59),(0x10106a,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1080,![28,-21,12,20,16,4,-16,-26,-37,-6,0,24,40]),(0x2b089,![1,-3,-4,2,2,0,-1,1,0,0,0,0,-2]),(706,![10,-27,-40,18,25,-1,-14,9,3,-2,2,-4,-23]),(154,![0,23,-22,0,-5,-11,-11,-6,5,-9,40,3,15]),(1425,![10,29,-32,-18,25,-18,24,1,-21,40,-24,-3,17])]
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
theorem conclusion : AffineWireTree.Solves t8205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8205

namespace W113Vega13.C00.N8206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5c6416092a1675baeca4,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x1e98196f25da2666069ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xea84900b36e4956ceb82,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013b020104]⟩,⟨2,0xf30f8484e68fd35b2844,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x17197f3504092570cf7b0,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013b0203020106]⟩,⟨2,0x5134b21b1e963af1f27e,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013702]⟩,⟨2,0x15bd4c9652bc634408928,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x2f5d6d1ea5ca1e6c9313a,0x110101010002,[.raw 2 0x35dddff 8 0x137020139020304]⟩,⟨2,0x12a5d9f6d494d0738e02c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13202013b020104]⟩,⟨2,0x1e09c0ed370aac1109658,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0203020106012d02]⟩,⟨2,0x188abc7f76a8a22771e22,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x1d8e842f257b51ac6cfe,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x1022c7edb03e2c49ff02c,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1350201390134012e012c02240223040302010211]⟩,⟨2,0x1064da6b0b4a14738a614,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x19bb8a947ca0a6e6c622,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8206.length) := [(0x7a0dbd486100524209be,1,39),(0x1909ff2446c773b8ea184,3,13),(0x10ee0e8110a97e77db2d7c,3,52),(0x53abd9bc82ed544cf8cae,13,56),(0x4d7c12883647635d3311a,13,59),(0x3f1cecb5a2993254fb4,14,39),(0x3640c512e8ef44592368a,15,56),(0x2922ed79633adcb1a2b82,18,49),(0x2252a33319ce333fe64ba,18,51),(0xcb318c2ac11a8c04acc,20,39),(0x102d01cdb31079538f6a0,20,46),(0xed33d874b3c9ee107608,22,33),(0x4802cb9adfc610ee434f8,22,35),(0x8b3b21be696904a95ed4,22,49),(0x61eaeeb7be56b8425c712,22,51),(0xf3f6fc11a89d0f67e726,22,52),(0x107234b5223794ac349e8,24,35),(0x2516d53881d773bad76d8,24,46),(0x1fddb7fb148d34b68f27c,24,56),(0x18a7dad6efe7cff9770c,25,43),(0x4bc7e3e6aabe1ae151566,25,53),(0x4cee519c3923d71c2cb7c,25,54),(0x2446b898e12a965c321c6,25,58),(0x101621c5d75b790f4fb3ac,26,35),(0x390670740d35ca04d4e2e,26,46),(0x981aabb59f807c94ad9f4,26,56),(0x2dfafc129ebf77b451ec,29,39),(0x1dae7c95cc432b0da94a4,29,46),(0x1d6fa51fc57b9ff4b32c8,29,56),(0x7079dc0cdf2f8358688fe,29,59),(0x20b7f40ff2d3d91c8948e,30,53),(0x1618f50ad5ec87832ee40,30,54),(0x1838b07add5072580e50,30,58),(0x9993901a2f813d83188,30,59),(0x5d944cae93b4d238320ba,31,51),(0x7fb637af5dd06f2713ec,31,58),(0x121a04aad86d2bda560a00,32,36),(0xa9e2390b6fd6e202414dc,32,46),(0x331e47e420f3dddecbd7e,32,48),(0x20469fb7a32cefa3e6ca,32,53),(0x693162668426c45235d2,32,54),(0x658e2c5771f7dd51f0b4e,32,56),(0x232b972ebdcb93fb27966,32,57),(0x3c20f294e7ae9472c3a38,32,58),(0x1e1061537523d142a474,33,39),(0x22835b7d768d2cf42a848,33,56),(0x44f897d3c3c744c56e968,33,59),(0x701c753f503be491b82f2,35,57),(0x74d50d0b1c5f58c5bdfa,36,38),(0x532243d8cd1ccfc74fe3,38,46),(0x5210712d1122570e3504,38,56),(0x654b0709ca41866d67aa,38,58),(0x8165601bd336773ca15,39,39),(0x496d638d3e11d2a16502,39,51),(0x85ebb213dfe5c6de3f,39,52),(0xeec28b54b98a8911cec,39,54),(0xbe1d625a6280c6959a7e,39,59),(0x81946a22dda3faa37bd,41,53),(0x43eabc1f6440fdadbfe5,43,53),(0x4eba28c1f1fd8db11253f,43,56),(0x4486b0fb8e547bf6bd2be,46,49),(0xb8022f715115cc8336404,46,50),(0xd3d37698c659b0fe51127,46,52),(0x71d9ef32812fc6dd2365,47,51),(0x4fb4d5ea7dba8f9ba824b,48,49),(0x4606fbe905e4d53813d01,48,52),(0xac866207e9622184dd1b,48,55),(0x60f1ecebc2b4318b0ec77,49,58),(0x10182ff70ba0cdff6c6baa,50,57),(0xe3b3de65025f8dba46ca,51,58),(0x94e0908b41849d2fb6f61,51,59),(0xdfe1717c9405f770036bd,52,57),(0x53781ed8489752a1835fe,53,53),(0x1be8ed1b019ddd8847088,53,55),(0x2dcb0e63be25b4e9d1c17,55,58),(0x25beba7c59d31508da74,56,56),(0x71d9ef32812fc6dd2365,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8206

namespace W113Vega13.C00.N8209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x373ca95,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩,⟨2,0x7cd703a,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013a02]⟩,⟨2,0x2d91abe,0x1001201111000,[.raw 2 0x1f7d57f 27 0x13002233a053819360534052b1e24041f0c1d021902100a012d17]⟩,⟨2,0x21a5b1a,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x9c31774,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8643405,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x32d5851,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x72b2264,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013702]⟩,⟨2,0x160aea7,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x1822857,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13a020130012c012b06]⟩,⟨2,0x435e3dc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013002]⟩,⟨2,0xc41191,0x110210001111,[.raw 2 0x35f7f55 29 0x233a0a39053814360533052d0f2b1e240c1f0e1d04163c033719013502]⟩,⟨2,0x1d88d13,0x2110010001111,[.raw 2 0x35f7f55 8 0x13a020304013502]⟩,⟨2,0x1ce41aa,0x110101020101,[.raw 2 0x35ddfdd 19 0x5380a370535052b04210218040e0f0f013902]⟩,⟨2,0x1e858b9,0x110121000101,[.raw 2 0x35ddfdd 23 0x5380a37053605350533052b041f0219040e0f13013902]⟩,⟨2,0x17a5f49,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8209.length) := [(0x9db41,0,0),(0x13bca8,0,1),(0x13c097,0,2),(0x13baa4,0,3),(0x13b7df,0,4),(0x13bbc2,0,5),(0x13bae5,0,6),(0x13bd66,0,7),(0x13bb18,0,8),(0x13bef5,0,9),(0x13b861,0,10),(0x13bc3b,0,11),(0x13bd44,0,12),(0x3da01218,0,57),(0x9db1b,1,1),(0x13bc71,1,2),(0x13bde0,1,3),(0x13bb55,1,4),(0x13bb50,1,5),(0x13bb99,1,6),(0x13bea4,1,7),(0x13bb68,1,8),(0x13b99d,1,9),(0x13ba47,1,10),(0x13b7d5,1,11),(0x13bb88,1,12),(0x91ae6b47,1,51),(0x9d950,2,2),(0x13bab5,2,3),(0x13bf70,2,4),(0x13bab3,2,5),(0x13bbb4,2,6),(0x13b6da,2,7),(0x13bc8c,2,8),(0x13b707,2,9),(0x13c04a,2,10),(0x13bafa,2,11),(0x13b7ea,2,12),(0x9dc2d,3,3),(0x13babd,3,4),(0x13bbb0,3,5),(0x13baaf,3,6),(0x13b92f,3,7),(0x13bb99,3,8),(0x13bc66,3,9),(0x13bc1b,3,10),(0x13bd2f,3,11),(0x13b9a5,3,12),(0x9c0111a1,3,43),(0xb3727480,3,51),(0x3f2ddfd3,3,53),(0x2c63827c,3,56),(0x476b19cf,3,58),(0x9dbe1,4,4),(0x13bb56,4,5),(0x13bbb4,4,6),(0x13bd91,4,7),(0x13bb8a,4,8),(0x13bdd8,4,9),(0x13b9b6,4,10),(0x13bb84,4,11),(0x13bcbd,4,12),(0x9dd21,5,5),(0x13bcb1,5,6),(0x13ba03,5,7),(0x13baf4,5,8),(0x13bb59,5,9),(0x13bc64,5,10),(0x13bc6c,5,11),(0x13bc09,5,12),(0x9dc68,6,6),(0x13bd15,6,7),(0x13bc2b,6,8),(0x13bae8,6,9),(0x13b9ba,6,10),(0x13b946,6,11),(0x13b973,6,12),(0x385d3ef8,6,46),(0x9da33,7,7),(0x13ba03,7,8),(0x13bb74,7,9),(0x13bed8,7,10),(0x13c0ba,7,11),(0x13bafa,7,12),(0x9dc7e,8,8),(0x13bcb0,8,9),(0x13bab5,8,10),(0x13bde1,8,11),(0x13bd97,8,12),(0x9dba1,9,9),(0x13bd3d,9,10),(0x13b80b,9,11),(0x13b948,9,12),(0x9dba0,10,10),(0x13ba12,10,11),(0x13bc6a,10,12),(0x9da33,11,11),(0x13b930,11,12),(0x9db40,12,12),(0xa6e8549,12,56),(0x8cec2ea,14,51),(0xfeda444,14,57),(0x10d4f465,18,56),(0x51b9218,18,57),(0x9c6241b,19,57),(0x7abd7,20,39),(0x3566b38a,22,35),(0x868c2a,22,36),(0x65fc94,22,39),(0xaf530b4,22,43),(0x4ad298b,22,44),(0x11ff2730,22,51),(0x20746c69,24,35),(0x85452c,24,39),(0xce33e53,25,33),(0x49678a2,25,46),(0xf934d6a,25,50),(0x56832ff,25,51),(0x1692cc80,26,57),(0x241a0638,29,35),(0x7608420,29,53),(0xc5a468b,31,53),(0x5dadb96,32,54),(0x4ccce7e7,33,36),(0xeb7dc3,33,39),(0x142e038e,33,44),(0x15b42ba8,33,46),(0x2f99861,33,57),(0x3225ab1b,35,54),(0x574b385a,36,46),(0xf76677eb,36,50),(0x56867e84,36,53),(0x940d9f,39,50),(0xbdba59,39,51),(0x1a37892,39,54),(0x42525a,39,56),(0x429e0a61,43,46),(0x39cf09c9,43,48),(0x10583d0b,43,54),(0x6b5b66d,43,57),(0x1063089c,44,53),(0x2856af06,46,52),(0x67126395,46,55),(0x5d00bca,46,56),(0x1adfcc5c,46,58),(0x51fc318c,48,53),(0x105ee98c,50,58),(0x4daee24,51,58),(0x4b9acd95,53,54),(0x13986f22,53,55),(0x2027233a,53,57),(0x3afafeb0,54,56),(0x56f6d937,54,57),(0x28930209,54,58),(0x1d885169,56,58),(0x23f94ceb,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x395af35,![2,-2,-4,0,1,0,-1,-1,-1,0,3,0,0]),(66897,![20,-32,23,8,20,4,-5,-18,-40,12,-24,34,18]),(0x10382e,![37,-21,-40,13,23,-2,3,-2,6,-36,21,-24,-10]),(0x184db2d,![1,-1,2,1,4,2,-4,-2,-2,-3,-3,2,4]),(0x2cec5,![6,22,-20,-6,7,-11,19,-40,-11,6,22,37,11]),(12254,![12,-1,-1,-29,11,15,-17,-10,-8,7,-11,7,-40]),(0xfc0fb,![36,-40,-26,30,35,-23,16,-9,-21,3,4,9,-7]),(0x41441,![14,26,-40,-26,17,8,-20,-23,16,-11,17,2,-40]),(0x136b74,![10,-1,6,-40,0,4,-3,-20,-36,8,15,30,28]),(0xa4350,![2,-30,2,-24,-40,-21,36,-1,23,11,34,2,-24])]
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
theorem conclusion : AffineWireTree.Solves t8209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8209

namespace W113Vega13.C00.N8211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4228c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19198,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,79767,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,50996,0x1001210101100,[.raw 2 0x1f7775f 10 0x136020c040137020104]⟩,⟨2,72913,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013702]⟩,⟨2,55923,0x110101020001,[.raw 2 0x35ddffd 27 0x137020f3b1e3905380a360f32052b04210220021d02190a0e2817]⟩,⟨2,0x4a58a,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13a020138020c020b020108]⟩,⟨2,25813,0x110010201111,[.raw 2 0x35f7f55 12 0x138020b0203020108013502]⟩,⟨2,25180,0x1110120001100,[.raw 2 0x15dff5f 23 0x13302053905380a360a2c052b04210220021d0c191913]⟩,⟨2,11091,0x1101121000,[.raw 2 0x3f5d77f 10 0x13a020134020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8211.length) := [(13402,0,0),(26111,0,1),(26345,0,2),(26056,0,3),(26205,0,4),(26286,0,5),(25743,0,6),(25639,0,7),(25799,0,8),(26493,0,9),(25957,0,10),(26717,0,11),(26893,0,12),(13535,1,1),(25916,1,2),(25631,1,3),(26586,1,4),(26051,1,5),(26050,1,6),(26322,1,7),(25934,1,8),(26402,1,9),(25996,1,10),(25664,1,11),(26636,1,12),(13175,2,2),(26529,2,3),(25764,2,4),(26031,2,5),(25998,2,6),(26088,2,7),(26376,2,8),(25724,2,9),(26628,2,10),(26568,2,11),(25748,2,12),(13080,3,3),(25799,3,4),(26158,3,5),(26307,3,6),(25511,3,7),(26291,3,8),(26263,3,9),(26373,3,10),(26949,3,11),(26355,3,12),(0x161198,3,35),(0x3d7912,3,36),(0x2602e1,3,55),(0x35114b,3,57),(0xfc13a,3,59),(13425,4,4),(26358,4,5),(26114,4,6),(26418,4,7),(25743,4,8),(26634,4,9),(25442,4,10),(25430,4,11),(26688,4,12),(13128,5,5),(26102,5,6),(26103,5,7),(26011,5,8),(26272,5,9),(25961,5,10),(26094,5,11),(26335,5,12),(13241,6,6),(26574,6,7),(26391,6,8),(25874,6,9),(26240,6,10),(25714,6,11),(25472,6,12),(12726,7,7),(26093,7,8),(26725,7,9),(26202,7,10),(26338,7,11),(27042,7,12),(13249,8,8),(25887,8,9),(26572,8,10),(26409,8,11),(25733,8,12),(13032,9,9),(25784,9,10),(25430,9,11),(26039,9,12),(13298,10,10),(26612,10,11),(25510,10,12),(13369,11,11),(25286,11,12),(13021,12,12),(0x10fd50,12,43),(0x27c134,12,51),(0x131237,12,56),(0xfe8ec,12,57),(0x502220,12,59),(6506,14,39),(79506,14,46),(0x3fce4,14,54),(0x19a5e,14,57),(2828,18,43),(0x207e4,18,51),(0x3e315,18,52),(17198,18,55),(0x3bc45,18,56),(0x1add7,18,59),(0x351b3,19,51),(0x29a7b,19,59),(0x47b35,22,35),(0x5d44f,22,43),(0x5e92a,22,51),(0x4a88d,22,56),(21522,25,29),(43690,25,45),(29637,25,53),(0x31d55,25,54),(0xd3417,25,59),(0x5e261,26,57),(0x1e3344,29,35),(86806,29,43),(0x2d34c,29,44),(0x51b20,31,46),(0x2e562,31,59),(0xbfb75,33,36),(59934,33,44),(0x1d237,35,46),(0x24c8ca,35,54),(0x2f2b4,35,58),(0x4f366,36,43),(0x12bc26,36,51),(0x430d57,36,52),(0x1f00cf,36,54),(0x1235a3,36,55),(0x4158d,36,56),(0x443d74,36,58),(0x32eea1,36,59),(21077,39,51),(49764,39,58),(5109,39,59),(0x15e383,43,46),(0x88eac,43,48),(0x2b3ec,43,53),(32007,43,54),(0x192c77,43,57),(0x1653d6,44,51),(0x155045,44,59),(0x66036,45,56),(0x493b1,45,57),(0x1524d2,46,52),(0x83091,46,56),(0x2e98dc,46,59),(0x3303b,50,57),(0x410df,51,54),(0x9365d,51,57),(0x4f733,52,57),(40237,53,53),(0x125349,53,58),(0x83300,54,56),(0x94897,54,59),(0x897d1,55,58),(0xb7919,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1019,![40,-8,7,11,-1,7,-28,-9,-14,1,-8,21,15]),(803,![8,-1,-34,14,23,-6,1,-19,-2,-20,40,-5,8]),(61,![19,4,-8,24,0,2,-18,40,0,-24,-6,-26,-37]),(65473,![0,4,1,-1,-1,-2,-1,0,1,-1,2,0,0]),(2264,![4,40,11,-12,-12,-15,-15,4,5,-6,18,5,5]),(717,![6,32,-25,-21,40,8,-7,14,-23,23,-32,-39,33])]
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
theorem conclusion : AffineWireTree.Solves t8211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8211

namespace W113Vega13.C00.N8213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1fb79,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13a020138020c020b020108]⟩,⟨2,49418,0x1001101210000,[.raw 2 0x1f5ddff 21 0x1350201380133012c012b02230203040102000211]⟩,⟨2,0x2f9ed,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,80461,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013c0203020106]⟩,⟨2,1024,0x110101020101,[.raw 2 0x35ddfdd 19 0x5380a370535052b04210218040e0f0f013902]⟩,⟨2,8871,0x1001020111010,[.raw 2 0x1f7f577 25 0x13902053c053b053805370536052b1424021f0217060e1415]⟩,⟨2,0x1acef,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013702]⟩,⟨2,89213,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,8553,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,67742,0x110121000101,[.raw 2 0x35ddfdd 25 0x53c053b053805370536052b1424021f0217060e1415013902]⟩,⟨2,31677,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,25468,0x110010201111,[.raw 2 0x35f7f55 21 0x1380133012c012b02230203040102000211013502]⟩,⟨2,0x1ace3,0x110101021100,[.raw 2 0x35ddf5f 10 0x13c020304012d020104]⟩,⟨2,38299,0x110101021110,[.raw 2 0x35ddf57 10 0x13c0203020106012d02]⟩,⟨2,3535,0x1010010201111,[.raw 2 0x1df7f55 16 0x138020c02030201080135012c012b06]⟩,⟨2,51171,0x1110120001110,[.raw 2 0x15dff57 27 0x133020104193b193a0f380a360f340a2b04211619021702113c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8213.length) := [(8134,0,0),(13917,0,1),(13126,0,2),(16001,0,3),(16348,0,4),(15084,0,5),(14346,0,6),(14067,0,7),(13813,0,8),(13637,0,9),(15791,0,10),(15627,0,11),(15830,0,12),(7706,1,1),(15799,1,2),(14146,1,3),(14047,1,4),(14605,1,5),(15361,1,6),(15152,1,7),(15472,1,8),(15584,1,9),(14368,1,10),(14362,1,11),(14253,1,12),(0x19857f,1,46),(0x1865f6,1,51),(8224,2,2),(13631,2,3),(13478,2,4),(14382,2,5),(15930,2,6),(15129,2,7),(15921,2,8),(16155,2,9),(14199,2,10),(14207,2,11),(13858,2,12),(7859,3,3),(15933,3,4),(15117,3,5),(14211,3,6),(14404,3,7),(14026,3,8),(13994,3,9),(15422,3,10),(15412,3,11),(15579,3,12),(0x2e19a,3,29),(0xaea6a,3,43),(0x1782d2,3,51),(51342,3,53),(0x27b79b,3,55),(0x25c93d,3,56),(0xd042b,3,57),(7967,4,4),(15239,4,5),(13892,4,6),(14539,4,7),(13821,4,8),(13742,4,9),(15535,4,10),(15529,4,11),(15718,4,12),(7467,5,5),(14789,5,6),(14661,5,7),(14743,5,8),(14492,5,9),(15023,5,10),(14934,5,11),(15063,5,12),(7353,6,6),(15499,6,7),(15237,6,8),(15538,6,9),(14211,6,10),(14503,6,11),(14284,6,12),(7502,7,7),(15641,7,8),(14951,7,9),(14602,7,10),(14228,7,11),(14477,7,12),(7963,8,8),(15324,8,9),(14115,8,10),(13876,8,11),(14101,8,12),(8071,9,9),(14373,9,10),(14721,9,11),(14174,9,12),(7573,10,10),(15352,10,11),(15327,10,12),(7879,11,11),(15401,11,12),(7732,12,12),(0x9e5c4,12,31),(0x140759,12,35),(0x41143c,12,43),(0x270540,12,51),(0x127da6,12,56),(0x2b2e5,14,51),(83641,14,57),(0x19b2a,18,43),(0x2d643,18,51),(71768,18,56),(25977,18,57),(25233,18,60),(0x32adf,22,35),(13003,22,39),(94346,22,43),(0x5af9f,22,51),(0x2665a,22,57),(0x9b83f,24,36),(13629,24,39),(0x2d527,24,59),(0x22835,25,51),(0x2a94d,26,36),(0x73b3b,26,57),(0x858c0,29,35),(0x43a59,29,36),(10237,29,39),(18845,29,43),(0x411c2,29,59),(0x2fac6,31,46),(0x6a9eb,33,36),(0x83458,33,46),(0x1dc9c,33,59),(0x2a331,35,46),(0x1321d2,35,53),(0x3cb74e,35,54),(0x72875,35,57),(0x76d29,36,43),(0x68df5,36,46),(0x2342d,36,50),(0x4fd6f,36,54),(0x153992,36,58),(0xf586a,36,60),(26736,39,51),(17418,39,53),(11037,39,60),(0x12d61c,43,46),(20689,43,48),(0x3c607,43,54),(0xefcdb,43,57),(0x44099,43,59),(0x4fcc2,44,51),(0x7be45,46,52),(0xd80dd,46,56),(0x10e665,46,60),(0x10f689,51,54),(0xbf8cd,53,58),(92183,54,57),(0x49a47,55,58),(41985,57,57),(88333,57,59),(28611,58,60),(0x42433,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(458,![39,-24,-39,31,37,6,-17,-27,-40,-18,26,36,28]),(0x4424a,![0,4,1,0,0,-1,0,-2,0,0,1,2,1]),(1623,![19,4,21,-3,-18,10,-40,32,-6,3,-21,-7,-7]),(492,![26,-17,-33,19,25,10,-17,7,1,-40,6,-11,13])]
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
theorem conclusion : AffineWireTree.Solves t8213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8213

namespace W113Vega13.C00.N8214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2d5139516159b7c2ee938,0x1001010121010,[.raw 2 0x1f77777 19 0x1390205380a370535052b04210218040e0f0f]⟩,⟨2,0x2804ab447d9f726f3cdd20,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x399fe11b6a0b67054161a,0x1001010101112,[.raw 2 0x1f77757 8 0x13c020204013702]⟩,⟨2,0x17e3c4cea42b408834423a,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02013c01380135012c020c020a020602010211]⟩,⟨2,0x4d1e4f28f50e0b202adee4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x224207bd6331318acf4f4e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x3e3babdb06100c05d13da,0x1001210101110,[.raw 2 0x1f77757 17 0x13c01360135013302020401020d013702]⟩,⟨2,0x1577d0e49066aedb74d4de,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1993f75fa438f6173767ea,0x1001101210000,[.raw 2 0x1f5ddff 32 0x135026e3c05385034192e232c232b012a78232221021f141e0c160e1001af1b]⟩,⟨2,0x1bcf9184a2997007b6e05e,0x1001010101012,[.raw 2 0x1f77777 19 0x13c0205380a370535052b04210218040e0f0f]⟩,⟨2,0x7b5a3fd284ebee616e5ac,0x1001010201011,[.raw 2 0x1f77f75 31 0x13c020f383c3528340f2b012a0a242620021e061d021904100a0e5001691b]⟩,⟨2,0x2478e4e4b69cd89674869a,0x110101010002,[.raw 2 0x35dddff 8 0x13702013c020204]⟩,⟨2,0x1401e473d78c75f7e131a8,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x7d52408586e6352b02f04,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x108340e3b2a280f34ce81c,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x561b20bca6140aac14194,0x110010201111,[.raw 2 0x35f7f55 32 0x6e3c05385034192e232c232b012a78232221021f141e0c160e1001af1b013502]⟩,⟨2,0x430e8d6f1d1d69552e1b6,0x110010021111,[.raw 2 0x35f7f55 19 0x53c0f390f34052e0621021f020e140f013502]⟩,⟨2,0xa7292f3f40a6bb8eea310,0x110210001111,[.raw 2 0x35f7f55 21 0x53c05380a33052b041f041d021a0a010f11013502]⟩,⟨2,0x70793311ba297ef1bbef4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x14a09a78321563d1561da2,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8214.length) := [(0x1ccbe3ad21cab29ed0dbd8,1,39),(0x2a34ca5ca9d1a638c7b2,3,40),(0x4a86b0c8e3f18338397048,13,51),(0x53f29dbcbeca66cbe3e502,13,60),(0x37c007cb8b6abdc6d875e4,14,14),(0xf4d9f69f9cd0995a156a0,14,59),(0xfb4b3f55c5c2b12bdfe6c,15,43),(0x1b253dd0bdacc02afc623e,15,46),(0x1b82af62b10cdb9086bdc8,16,33),(0xd36f6f8f7f5c7756fe38,18,47),(0x3a2fa6b2d3e168ee263eda,19,43),(0x3e2bfa09d89c568bcd612a,19,57),(0x105b58ff8dc1c349f8500,20,36),(0xae671be2a4843a4fe818,20,39),(0x2571a102278d52732c1e10,21,51),(0x2093d221ae39cf8fe81630,22,25),(0x8cf900b42c5c34acdab110,22,35),(0x405238d519abd83870616c,22,36),(0x151a7b9830e2a6fe99303a,22,56),(0x3ef3d9736afb36b8d910,23,47),(0x1b2cf99978fede77c41730,23,56),(0x5adeaeda485e0ea87bfb18,24,35),(0x30fcb0e02ea185a47c5bd8,24,36),(0x5c5f423ffe3d05acf05de,24,43),(0x23886547351ed5f2bc8486,24,56),(0x1cb842aa68d5af0da9feb8,25,33),(0xfa505948e905ca719e13e,25,48),(0xd8c1df23df2388442296d4,25,58),(0x2cb1a88b46840385b43a4c,26,36),(0x58da67c278788f54b73f4a,26,43),(0x2d7134b07bbb14dcf040,26,47),(0x53cb72fbe525b46aa72b3e,26,51),(0xad788ff322430ecff65454,26,60),(0x14930d20e4899f05bf7984,28,51),(0x15d1962c1c9b51ced383e0,29,29),(0x4558fcc57661333477458,29,43),(0x890980f88554658bb22e3e,29,55),(0x15b5ab24b8df775e53b228,30,33),(0x518e78b083b67b4d4599c4,30,51),(0x2e0ebc1f9bcc39447f4e34,30,58),(0x84d6a9b542dff3f9d905ce,32,46),(0x29979825287d88b59004e,32,48),(0x373dc499940ba66a021416,32,58),(0x697487f308a5eeaaf8f9f8,33,35),(0x57091869a0aa7b6dac82c,33,39),(0x69c70cec70e4a39a5bc8be,33,47),(0x572f9d35ebc8162fc81ab0,33,51),(0x49818b3a0cacfa69030dc4,33,55),(0x57609d3cfa4e181d9940d4,33,57),(0x3bd06732c9a4445dd6caf8,33,59),(0x3e1cd26cc9c142425572c0,33,60),(0xbb39bc775bc174cd5a04,36,38),(0x35a2fe1d1b30a5b54266b2,36,49),(0x666cd52e503f73d575f3a,38,51),(0x7540216b20d77ecbee375,38,53),(0x4716577806776797b5b81,38,60),(0x29e6a3ed3bb8a4315995,39,39),(0x1077be19b40eca4a81adf3,39,54),(0x10419bb23ad446c1d0154,39,57),(0x10af841aa9e2e2b9f8480,39,58),(0x365d6907fd5b655f9f061,40,48),(0xd42f8fbce35cb183ba44e,40,51),(0x55ece6069a0439a0ef43c,40,58),(0x5bddda04c676cd5877f67,41,53),(0x15d59cedbf92e16db0d80,42,56),(0x162d17a74f171ffcb2,42,57),(0x5b17dc1efa2d98d8b6afce,43,43),(0x54ee49c17772b1be4b486e,47,58),(0xc0f94fc1e09f99e5ea6fac,49,60),(0x18683a9f165d3697abbcfe7,52,60),(0xab9d0a94d47defa9e189ca,54,56),(0x94dea3c7e04e5fdf7f655,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8214

namespace W113Vega13.C00.N8216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x36411de,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x6bba0a1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4b7c4e8,0x1001101210000,[.raw 2 0x1f5ddff 12 0x13502013a012c012b020008]⟩,⟨2,0x5c22007,0x120101010001,[.raw 2 0x37dddfd 8 0x13702013a020904]⟩,⟨2,0x3413209,0x110010201111,[.raw 2 0x35f7f55 12 0x13a012c012b020008013502]⟩,⟨2,0x456c6a9,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013702]⟩,⟨2,0x45cbab2,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390203020106]⟩,⟨2,0x3bdc3d3,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040139020104]⟩,⟨2,0x2ef1ae7,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0xa1ff30,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x7ac18,0x110101000112,[.raw 2 0x35ddfd7 10 0x139020104012d020304]⟩,⟨2,0x8f41058,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203020106012d02]⟩,⟨2,0xe6de6d,0x101101210000,[.raw 2 0x375ddff 12 0x135012c012b06013a020004]⟩,⟨2,0x2abbfeb,0x110010200111,[.raw 2 0x35f7fd5 10 0x138020b020106013002]⟩,⟨2,0x67ee73,0x1010010201111,[.raw 2 0x1df7f55 12 0x13a0200040135012c012b06]⟩,⟨2,0xb1cfe9,0x1010010200111,[.raw 2 0x1df7fd5 14 0x138020c0201060130012c012b06]⟩,⟨2,0x1e972a1,0x1020010101110,[.raw 2 0x1ff7757 29 0x13a02323905360f3405331e320a311430052d0a2c0128261d04126919]⟩,⟨2,0x755126,0x1010010201110,[.raw 2 0x1df7f57 39 0x13a0204f13904bf3804bf36019635322d05d52c0ea12b152a1326059e1d059e1905b212179f19]⟩,⟨2,0x3b6c458,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8216.length) := [(0x8e0b4,0,0),(0x11c535,0,1),(0x11c41c,0,2),(0x11c17c,0,3),(0x11c02b,0,4),(0x11bfdc,0,5),(0x11c130,0,6),(0x11beb8,0,7),(0x11c140,0,8),(0x11c10f,0,9),(0x11c214,0,10),(0x11c417,0,11),(0x11c136,0,12),(0x8dcd1,1,1),(0x11bd67,1,2),(0x11c161,1,3),(0x11c32a,1,4),(0x11c500,1,5),(0x11bd0d,1,6),(0x11c408,1,7),(0x11be9b,1,8),(0x11c0c3,1,9),(0x11c0e1,1,10),(0x11bf1c,1,11),(0x11c068,1,12),(0x4253a404,1,14),(0xf543b83,1,33),(0x47c23899,1,43),(0x20297bff,1,51),(0x77ef0995,1,52),(0x2ad2e924,1,57),(0x65b2f453,1,58),(0x8e002,2,2),(0x11c126,2,3),(0x11c287,2,4),(0x11c31a,2,5),(0x11be6e,2,6),(0x11c1ca,2,7),(0x11be6a,2,8),(0x11c259,2,9),(0x11c062,2,10),(0x11c1cf,2,11),(0x11c24e,2,12),(0x8e093,3,3),(0x11c188,3,4),(0x11c129,3,5),(0x11c141,3,6),(0x11c131,3,7),(0x11c13d,3,8),(0x11c166,3,9),(0x11c164,3,10),(0x11c150,3,11),(0x11c11f,3,12),(0xd5e1fd6,3,16),(0x357e68d,3,22),(0x84045ae,3,31),(0xad3e00b,3,33),(0x1f5eaa78,3,46),(0x3e39deba,3,49),(0xaab31f7f,3,51),(0x11044132,3,52),(0x84736798,3,55),(0x8e00c,4,4),(0x11c07d,4,5),(0x11c29d,4,6),(0x11c06f,4,7),(0x11c2e1,4,8),(0x11c0ae,4,9),(0x11c1cd,4,10),(0x11c18a,4,11),(0x11c0e1,4,12),(0x8dfaf,5,5),(0x11c31a,5,6),(0x11bfb2,5,7),(0x11c2c8,5,8),(0x11c177,5,9),(0x11c198,5,10),(0x11c26f,5,11),(0x11c110,5,12),(0x8e04f,6,6),(0x11c4b4,6,7),(0x11c020,6,8),(0x11c16b,6,9),(0x11c04e,6,10),(0x11be95,6,11),(0x11c264,6,12),(0x8e01e,7,7),(0x11c4ba,7,8),(0x11c097,7,9),(0x11c200,7,10),(0x11c00b,7,11),(0x11c014,7,12),(0x8dfe6,8,8),(0x11c0bd,8,9),(0x11c140,8,10),(0x11be9f,8,11),(0x11c18a,8,12),(0x8e19e,9,9),(0x11c003,9,10),(0x11c2c0,9,11),(0x11c331,9,12),(0x8e112,10,10),(0x11c071,10,11),(0x11bf80,10,12),(0x8e1e8,11,11),(0x11c251,11,12),(0x8e1ce,12,12),(0x666ca7cf,12,43),(0x19052e509,12,58),(0xd40c72b,14,46),(0xa858118,14,51),(0xe41f292,18,50),(0x699178b,19,58),(0x15901706,22,43),(0x14fab961,22,44),(0x148c3a04,22,58),(0xa485b9,25,53),(0x640a554,25,54),(0x4243cde,26,44),(0xe93216,29,31),(0xbef34c,29,39),(0x7a6447b,29,43),(0x9191cf2,29,51),(0xaa7b20c,29,57),(0xcfa2800,33,46),(0xe83b310,33,51),(0x1773734e,34,58),(0x16ac4cd8,35,45),(0x4aeb7f02,35,51),(0x318ac332,35,53),(0x12672ab5,35,54),(0x8b0e7957,36,43),(0x17b46f9,36,44),(0x5ea8f3d9,36,50),(0x117a567b,36,52),(0xe6b314,39,43),(0x140bce4,39,50),(0xd2699e,39,51),(0x2913712,39,54),(0x3adb840b,43,46),(0x5b8c66e8,43,48),(0x393a9c5,43,54),(0x8bc1e4e,44,46),(0x438f69e,44,51),(0xdc71d77,44,54),(0xb4fb811,44,57),(0xb8eb78a,46,50),(0x41fe3923,46,52),(0x38e08d,46,58),(0xf4687c0,50,54),(0x230900e8,51,54),(0x4f74a90a,51,57),(0xc011921,51,58),(0x8829581,53,53),(0x5caa4f82,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b786,![19,5,21,0,1,1,-25,-17,-36,24,-11,40,27]),(0xbe3c4,![16,-40,-20,0,8,16,-17,20,-6,-5,-5,-14,-7]),(0x20e2dc,![10,12,8,0,12,-2,-28,10,-40,9,-5,23,21]),(0x1ada75,![16,15,1,0,1,-4,-21,-4,1,-16,18,8,-40]),(0x6ae96,![16,16,40,0,-22,-5,-30,25,-12,31,-38,12,-13]),(0x181bafb,![2,-4,-2,0,2,2,-2,1,-4,1,-1,-1,2]),(0xc6157,![17,-40,-20,0,15,24,-23,10,-36,13,-6,-7,23]),(0x4976a,![40,27,8,0,12,-3,-27,-20,-28,-38,25,16,-10])]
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
theorem conclusion : AffineWireTree.Solves t8216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8216

namespace W113Vega13.C00.N8218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2548174,0x110101021100,[.raw 2 0x35ddf5f 8 0x13b02012d020104]⟩,⟨2,0x67668de,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390203020106]⟩,⟨2,0x2a7f8a,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040139020104]⟩,⟨2,0xc89a5f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8c1d67f,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x6a67554,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203020106012d02]⟩,⟨2,0x15a74c0,0x1010210100100,[.raw 2 0x1df77df 16 0x13801350133020108013a0203020106]⟩,⟨2,0x45f71e2,0x1010210101100,[.raw 2 0x1df775f 14 0x13801330130020108013a020104]⟩,⟨2,0x631cd40,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13502013a01380133020304010a]⟩,⟨2,0x26dbdba,0x1001210101110,[.raw 2 0x1f77757 10 0x136020c020106013702]⟩,⟨2,0x298f7bd,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0xbec656,0x110210001111,[.raw 2 0x35f7f55 14 0x13a01380133020304010a013502]⟩,⟨2,0x251a5ad,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0xdcc22e,0x101201010011,[.raw 2 0x377ddf5 14 0x13a020104013801330130020108]⟩,⟨2,0x1d3d6d5,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8218.length) := [(0x64703,0,0),(0xc8cf0,0,1),(0xc8f72,0,2),(0xc8ef0,0,3),(0xc8cd8,0,4),(0xc8da7,0,5),(0xc8da5,0,6),(0xc9039,0,7),(0xc8e2a,0,8),(0xc8e6c,0,9),(0xc8e77,0,10),(0xc8e6f,0,11),(0xc8e6e,0,12),(0x64ad2,1,1),(0xc8f48,1,2),(0x1a09ead6,1,3),(0xc8ffc,1,4),(0xc8ee5,1,5),(0x7203577,1,6),(0xc8bc9,1,7),(0xc9086,1,8),(0xc8bc2,1,9),(0xc8bad,1,10),(0xc8cb3,1,11),(0xc8ede,1,12),(0x4552bdc,1,39),(0xa6c710fb,1,43),(0x28490d93,1,51),(0x79a8000b,1,57),(0x196cd04b,1,59),(0x6499e,2,2),(0xc8e29,2,3),(0xc8ae6,2,4),(0xc8b1f,2,5),(0xc9085,2,6),(0xc9127,2,7),(0xc8f60,2,8),(0xc8d9e,2,9),(0xc8ceb,2,10),(0xc8d89,2,11),(0xc8a60,2,12),(0x64701,3,3),(0xc8edb,3,4),(0xc8e31,3,5),(0xc8e37,3,6),(0xc8e1d,3,7),(0xc8e25,3,8),(0xc8e68,3,9),(0xc8e23,3,10),(0xc8e31,3,11),(0xc8e1a,3,12),(0x2a6e20d8,3,13),(0xbe0c932,3,16),(0x1d4a4837,3,24),(0xdd881a0,3,26),(0x2f5498e9,3,33),(0x37c02a9b,3,50),(0x5c8b62db,3,51),(0x4bcfddd1,3,52),(0x6476e,4,4),(0xc8d7f,4,5),(0xc91af,4,6),(0xc8b67,4,7),(0xc8f6a,4,8),(0xc8e9e,4,9),(0xc920d,4,10),(0xc8e5d,4,11),(0xc90e0,4,12),(0x645a9,5,5),(0xc92b0,5,6),(0xc8bb6,5,7),(0xc8f7d,5,8),(0xc8ff7,5,9),(0xc93aa,5,10),(0xc8e70,5,11),(0xc8f9b,5,12),(0x64672,6,6),(0xc8e4a,6,7),(0xc8e6b,6,8),(0xc8b7b,6,9),(0xc876a,6,10),(0xc8d10,6,11),(0xc8f4b,6,12),(0x40fdbd80,6,46),(0x64817,7,7),(0xc8e71,7,8),(0xc8eb9,7,9),(0xc8f0e,7,10),(0xc8ef6,7,11),(0xc898f,7,12),(0x64747,8,8),(0xc8d38,8,9),(0xc8bdd,8,10),(0xc8db5,8,11),(0xc8e7e,8,12),(0x647a5,9,9),(0xc8e45,9,10),(0xc8f4b,9,11),(0xc8e8e,9,12),(0x64542,10,10),(0xc8ef0,10,11),(0xc9105,10,12),(0x64751,11,11),(0xc8f21,11,12),(0x6473c,12,12),(0x65a915a5,12,43),(0x11801aef,12,49),(0x5005020c,12,59),(0x52a7cb,14,39),(0x136b393d,22,43),(0xdd107c,24,39),(0x17f1f617,25,46),(0x3f633e6,25,49),(0x14e752a,25,54),(0x11b39bd,26,39),(0xeab752,29,39),(0x7ee69d6,29,58),(0x6389fa,33,39),(0x3f5112ec,35,45),(0x693cf5b,35,46),(0x4c093d84,35,51),(0x33c44be8,35,53),(0x7c269439,35,54),(0x2932a37,36,43),(0x255ad458,36,49),(0x1d30374b,36,50),(0x5048a57d,36,54),(0x19864cb,36,56),(0x9924aee4,36,59),(0x15b112,39,50),(0x14a430e,39,51),(0x13772b9,39,54),(0x435abf,39,58),(0xf78f994,43,44),(0x21db0724,43,46),(0x2f08219c,43,48),(0x11ebd978,43,53),(0x1254238,44,54),(0x6805a0d,44,57),(0x42d03e76,44,59),(0x35c6ef6,45,53),(0x496876a0,46,51),(0xc350d88,46,53),(0x1b2974e1,46,54),(0x6092a3c,46,56),(0x4c44be9,46,58),(0x7efa5dc8,46,59),(0xfe4ce50,48,49),(0x3ec9808,48,51),(0x547a3b3,49,53),(0x125c5d55,49,58),(0x16e0e88d,50,58),(0x2cb17950,51,56),(0x2d2098be,51,57),(0x6339280,51,59),(0x14bac65f,53,53),(0x106970f5,53,58),(0xcb8d7ba,54,54),(0x80b8712,54,58),(0x38e97274,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22f62c1,![1,0,4,0,0,-2,-1,-4,-1,3,-1,2,2]),(0x77078,![3,23,40,0,-18,-14,17,19,10,-14,-24,-9,-24]),(0x289568,![0,1,9,0,20,33,-35,9,-10,-11,-40,-1,7]),(0x4db2ea,![18,-2,-1,0,11,9,-4,-27,0,-11,6,7,-40]),(0x3b26e,![12,-40,11,0,-19,-11,-24,25,-10,12,7,7,-16])]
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
theorem conclusion : AffineWireTree.Solves t8218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8218

namespace W113Vega13.C00.N8219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x7c025211464810203512e0,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x53d8cf191ffe719ae4ab8a,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020139020104]⟩,⟨2,0xd54357287a1cf542cd1236,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390203020106]⟩,⟨2,0x223941ea7d385eb424d7400,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8ae90715f7d8ba790b52d0,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013b020a020606]⟩,⟨2,0xf2d367b1f8cf493d588fc,0x1001010100112,[.raw 2 0x1f777d7 10 0x13b0202040137020304]⟩,⟨2,0x13a983d6ada5cd4275d563e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x37ad9d25515d3c5beaac3e,0x1001010100102,[.raw 2 0x1f777df 14 0x13b013901320601370203020106]⟩,⟨2,0xa05279a0d6b2a29ded988e,0x1001210101100,[.raw 2 0x1f7775f 10 0x136020c040137020104]⟩,⟨2,0x1450453c594d04a27768dc6,0x110201010001,[.raw 2 0x35fddfd 10 0x137020136020c020106]⟩,⟨2,0x2b737db1ce9042875475bc,0x110101210100,[.raw 2 0x35ddddf 37 0x1939193801af35019634192b042a012778200a1d0a190a100a0e02ac0102c51b013b020304]⟩,⟨2,0x41c3c3e377f4cda417e43c,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0xa1cf756aed92f66375e64,0x110101011002,[.raw 2 0x35ddd7f 10 0x137020304013b020204]⟩,⟨2,0xe2837b433254c819844940,0x1001010100012,[.raw 2 0x1f777f7 19 0x13b021e39053419320530012816210a033c0f]⟩,⟨2,0x1023007407c1ed773185794,0x1001010101012,[.raw 2 0x1f77777 34 0x13b020304019b393735018234322f012a3e211420141d14191e180a150a1102cf19]⟩,⟨2,0xaa7ebdf55375cfd721e4a2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x30b80866fbe7074b2ba88,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b020604013b020a04]⟩,⟨2,0x44f70a669abb3c7820bd06,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xc1fa4212e5501c4d898d6,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x135020a3b0536053405330421021f021d02100a030f13]⟩,⟨2,0x176059ec005c48464c8c88,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x13dfc9b694ccf2069b23b5e,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203020106012d02]⟩,⟨2,0x4afa095189c5eec3326bc,0x110010020111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0xbb74bbd9905a933ce66006,0x110210000111,[.raw 2 0x35f7fd5 29 0x143b0f3905380a3614341433052b1424021f061d021b50012d19013002]⟩,⟨2,0x18a772d35ee2cd68e5a574,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x29791f6dc077e77bbea940,0x1010210100100,[.raw 2 0x1df77df 16 0x13801350133020108013a0203020106]⟩,⟨2,0x5c6fe06ca6e235bd90695c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8219.length) := [(0x1051325cb0019e00a67d352,1,39),(0x141c71e47d0f7763fe4f802,2,39),(0x274fc9509f21c684990a95c,3,13),(0x7f18709af857530560db32,3,40),(0xf9b60c2b850a368f31cb34,14,14),(0x292008681e5f477d4a4b67c,14,44),(0x404bd56b1db55402151ecfc,14,51),(0x2ba6d0dfbd70314d2b9bd98,15,43),(0xc03e603e7823448cb7cc1c,15,48),(0x79a21caa5c6ff88603efca,16,43),(0x3781d898b3f0d95a1543400,16,50),(0x2241f1748c96d33c1fb2234,17,43),(0x2401fbf58581d3061bb28a,18,49),(0x5002a8737ff25e9764d6de,18,50),(0xb249f9a05a1d23a66c5124,18,52),(0x164fcdfe2fa7b077fead4c8,20,36),(0x18d370ef170351b1fa5438,20,39),(0xcd6ca0bfaf890e5a720cf4,22,25),(0x400e5846c21bfb90f42c960,22,51),(0x1637bd129ccd52275e11e4,23,48),(0x48303097a0cc4abb83982,24,39),(0xeaeedda4d464be255b6b9c,24,43),(0x4ac3437fbccc0203018b78,24,53),(0x429f4fd3b79f2a68ff8ae0,25,48),(0x17133963778b384447a6562,25,49),(0x4eb58157119a19144fcd0,26,43),(0x63e43a6bd722b728a287572,26,59),(0x690333a2913bb33ff8d64c,28,51),(0x347c414fafabbbbdcb63ec,29,29),(0xcff86df481887a2a1e2dbc,29,57),(0xb52a2d801c65e35035aabe,29,58),(0x2aa2d183d2572ed1a0bb84,30,54),(0x6ed3722da512f58a3f38c8,30,56),(0x39aac6e7ca5dc7635c16ac,31,31),(0x31f6028f9d26a862508b8c0,31,51),(0x33e781e7a30a9bf9e33038,31,57),(0x10a50c9a042f662b83c133c,32,46),(0x111ec75cb13ab05324f7a64,32,48),(0x71f74a494a21737e498ae,32,49),(0x103949624c899ef5e6a8516,32,54),(0x119f73bfcd41cc12819be94,33,33),(0x6a2bf9f449dfe0720176c12,33,51),(0xd5444ce5e5f09857ea0034,33,59),(0xb94cd803b60dc7323e800b,38,48),(0x68bf460b676920a281378f,38,51),(0x7e365ffb6063b327eb98e,38,54),(0xabb2313be1fe5bc148a47c,38,59),(0xf2beabbe4077835388a1,39,39),(0x32094836d437cff4d53141,39,52),(0x10c07dc128fb7a4c9c9d2a,39,53),(0x5c1a1375ef885accd33107,39,54),(0x15b2b53fa373676fbce571,39,56),(0x32db4726d30de2c8f71d06,40,49),(0x65885e2ca055a31833264,40,51),(0xaa68587bcb2d79481e428,40,52),(0xe7b4ef836a64275f3eb6f,40,56),(0x3746261232ee5163ecbe,41,48),(0x19f0f0e9a14098591d6051,41,53),(0x3507fdfc132da52983d51,42,51),(0x31988979db41536e5d8459,42,53),(0xd6de0f8842c53591a43fcd,43,43),(0x20e647343c0f66976dd7643,43,49),(0x57c8abdbc5433610c95f50d,52,59),(0x260c4a19520c3f8fa7246c,53,53),(0x5833d6a0ad3d82ef0b87ad0,54,56),(0x325ae3e8e63465aab524619,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8219

namespace W113Vega13.C00.N8220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x361f1,0x1001010201110,[.raw 2 0x1f77f57 25 0x1370205360a34192f2d2e0a240420041f061d041c16192d15]⟩,⟨2,0x1bb57,0x2001010101110,[.raw 2 0x3f77757 6 0x13702012f02]⟩,⟨2,0x3d3fa,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020137012f012c06]⟩,⟨2,67694,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,51633,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,34930,0x110121010001,[.raw 2 0x35dddfd 12 0x1340130012c022408013702]⟩,⟨2,10881,0x110010201111,[.raw 2 0x35f7f55 23 0x1370134012e012c022402230203020102000213013502]⟩,⟨2,0x19bb5,0x1001101210000,[.raw 2 0x1f5ddff 23 0x1350201370134012e012c022402230203020102000213]⟩,⟨2,31235,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1b634,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8220.length) := [(8239,0,0),(19298,0,1),(19564,0,2),(21470,0,3),(18198,0,4),(19726,0,5),(20217,0,6),(18997,0,7),(19985,0,8),(19845,0,9),(19896,0,10),(19834,0,11),(18293,0,12),(0x4ffd4,0,46),(9522,1,1),(19898,1,2),(19676,1,3),(19220,1,4),(19910,1,5),(18771,1,6),(19079,1,7),(19461,1,8),(18775,1,9),(19126,1,10),(19212,1,11),(19803,1,12),(0x44fe6,1,43),(0x2f3332,1,51),(9120,2,2),(18470,2,3),(19586,2,4),(18187,2,5),(20259,2,6),(19846,2,7),(18998,2,8),(20309,2,9),(19694,2,10),(19526,2,11),(18438,2,12),(0x4fe922,2,36),(1864,2,46),(0x129afa,3,3),(20132,3,4),(18539,3,5),(18985,3,6),(19984,3,7),(18664,3,8),(19727,3,9),(19090,3,10),(18988,3,11),(19136,3,12),(0x28acd9,3,45),(0x22fa69,3,46),(0x1df675,3,47),(0x4582dd,3,48),(0x5be006,3,52),(65908,3,54),(9391,4,4),(19710,4,5),(19447,4,6),(19183,4,7),(19578,4,8),(19472,4,9),(19454,4,10),(19428,4,11),(18907,4,12),(8990,5,5),(20435,5,6),(19793,5,7),(18951,5,8),(20212,5,9),(19683,5,10),(19559,5,11),(18689,5,12),(8897,6,6),(19040,6,7),(19376,6,8),(18286,6,9),(18681,6,10),(18813,6,11),(20292,6,12),(0xf3dac,6,46),(9506,7,7),(19538,7,8),(18839,7,9),(19226,7,10),(19312,7,11),(19774,7,12),(9534,8,8),(19457,8,9),(19303,8,10),(19263,8,11),(19342,8,12),(9058,9,9),(18836,9,10),(19046,9,11),(20637,9,12),(9535,10,10),(19138,10,11),(19820,10,12),(9576,11,11),(19596,11,12),(8832,12,12),(0xcbe3f,12,43),(0x81ebc,12,52),(15779,14,44),(74253,14,49),(62341,18,49),(0x2f6b8,18,52),(0x2b081,21,51),(0x1b474,22,35),(0x994c1,24,36),(44811,25,33),(0x73186,25,52),(0x5d141,25,53),(0x404ba,28,53),(0x3495e,29,35),(0x20160,29,43),(0x31397,29,44),(0x255b9,29,53),(0x82633,32,53),(0xe58fa,33,35),(0x19c9da,33,36),(0xe5465,33,44),(439,33,45),(0x28f07,33,51),(18995,35,51),(0x21c2fc,35,54),(0x1c7fa,36,43),(0x18b63a,36,46),(0x3531c8,36,48),(0x1119cc,36,50),(0x4e0f8,36,51),(0x12ddbf,36,52),(0x1cfae,36,53),(0x2b67ab,36,54),(874,39,51),(0x3452a,43,46),(0x21926,43,47),(64774,43,48),(93237,43,53),(0x1ee9e2,44,51),(0x534b4,44,52),(0x1730a4,44,53),(0xb8507,44,54),(0x9c4aa,45,45),(0x6f1f2,45,47),(0x37004,45,48),(0x3e81f,45,52),(0xeacf8,45,54),(0x694a4,46,46),(0x1738af,46,48),(0x30dbd,46,50),(0x4d08c,46,51),(0x2e6e4a,46,52),(0x404ac,46,54),(0x961e6,47,47),(0x6dd5d,47,48),(0x482f7,47,51),(0xc6e91,47,52),(0x8fd8c,47,54),(0x375ca,48,48),(46478,49,54),(18120,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10275,![1,-2,-2,4,3,0,0,0,0,0,-2,1,-2]),(463,![40,-13,22,-15,12,21,-38,-7,-3,-32,-18,-13,37]),(50162,![1,0,-1,-2,0,2,-2,0,-1,2,0,-1,-4]),(2015,![40,13,-26,-31,24,-37,20,10,-15,8,3,2,8]),(92410,![2,-4,-1,2,-2,0,3,2,0,0,-1,0,-2]),(9716,![3,-3,-1,1,2,4,-4,1,-3,-2,2,-4,2]),(1564,![22,7,-16,-40,5,-8,-6,14,-8,17,-2,-6,-21])]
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
theorem conclusion : AffineWireTree.Solves t8220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8220

namespace W113Vega13.C00.N8221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x23e2d,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,26049,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340531052f052e0a2c0a240419021604151413]⟩,⟨2,0x42b8c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x43ad2,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d0205340a2e02210220021e0219020e0a010f11]⟩,⟨2,2968,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x36df2,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,39840,0x110101201110,[.raw 2 0x35ddf57 21 0x5340a2e02210220021e0219020e0a010f11012d02]⟩,⟨2,8907,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8221.length) := [(4591,0,0),(9446,0,1),(10897,0,2),(8558,0,3),(10690,0,4),(9830,0,5),(10141,0,6),(9146,0,7),(8330,0,8),(8055,0,9),(8121,0,10),(11332,0,11),(10086,0,12),(0xa0957,0,51),(5358,1,1),(9045,1,2),(10190,1,3),(8184,1,4),(8880,1,5),(10793,1,6),(9878,1,7),(10362,1,8),(9933,1,9),(9749,1,10),(8768,1,11),(10242,1,12),(0x8fe8e,1,33),(0x38b182,1,46),(0x1b31cb,1,48),(0x6d127,1,50),(5274,2,2),(0x16ebc8,2,3),(9907,2,4),(9417,2,5),(9112,2,6),(9714,2,7),(9655,2,8),(8330,2,9),(9012,2,10),(10021,2,11),(9828,2,12),(0x27290,2,51),(5654,3,3),(9324,3,4),(9113,3,5),(10699,3,6),(9432,3,7),(10048,3,8),(10521,3,9),(10069,3,10),(8942,3,11),(10002,3,12),(61812,3,14),(0x5c7e2,3,24),(0x8d049,3,29),(0x8de7a,3,50),(0x442ed,3,51),(5022,4,4),(9587,4,5),(9347,4,6),(10086,4,7),(8670,4,8),(9160,4,9),(9143,4,10),(9878,4,11),(9438,4,12),(0x5a5b7c,4,52),(5136,5,5),(8205,5,6),(9486,5,7),(10517,5,8),(9667,5,9),(9711,5,10),(9016,5,11),(8500,5,12),(5136,6,6),(10239,6,7),(9265,6,8),(10214,6,9),(9882,6,10),(8809,6,11),(11229,6,12),(46795,6,46),(0xb989b,6,51),(4689,7,7),(9514,7,8),(8921,7,9),(8799,7,10),(9996,7,11),(10136,7,12),(0xc0a1a,7,52),(4824,8,8),(10324,8,9),(9483,8,10),(9152,8,11),(8632,8,12),(5280,9,9),(10492,9,10),(9359,9,11),(9111,9,12),(5407,10,10),(10081,10,11),(8939,10,12),(4813,11,11),(9788,11,12),(5634,12,12),(38190,13,22),(9871,13,33),(43612,13,52),(11368,14,46),(0x7573b,14,51),(0x458f8,14,52),(15921,21,51),(0x1be10,21,52),(49816,22,44),(37997,22,45),(18253,22,47),(0x3f976,24,34),(0x2397f,24,35),(0x2590b,24,36),(0xa071a,24,45),(0xd865f,24,46),(0x268a1,24,47),(0x68b03,24,52),(0x7988f,25,46),(0x27edc,25,52),(44889,29,46),(0x35ba6,29,47),(65092,29,48),(14395,30,46),(0x1ba02,30,52),(0x585d4,31,51),(0x1e4bb,31,52),(0xa8238,32,46),(0x4d886,32,52),(0x101b46,33,35),(0xf594f,33,36),(0x1babd,33,43),(0xd1a12,33,45),(0x3bcc8,33,47),(56359,33,49),(0x260d0,33,51),(0x227dcd,35,50),(0x64ae8,35,51),(0x21a599,36,46),(0x3e41a6,36,50),(0x15cd14,36,52),(0x277ef,43,46),(0x4f0d4,43,49),(0x34f6e,44,51),(0x15a164,45,45),(0x5319b,45,47),(0x36d4f,45,50),(0x8537a,46,51),(61504,47,47),(0xb6cec,47,50),(4732,48,49),(0x3aa6b,49,50),(60029,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(167,![23,11,13,6,13,15,-4,0,3,-40,-15,-22,19]),(973,![5,31,24,11,-19,-3,-10,22,-40,21,-2,-7,11]),(60580,![1,-1,-2,1,4,-1,-2,-2,0,2,1,1,2]),(116,![40,-7,-10,-4,-23,-29,-18,24,21,24,3,-19,5]),(7,![9,21,14,3,-18,-37,40,4,-38,5,16,27,38]),(14,![40,-24,32,-37,25,0,-17,10,-18,-36,-23,15,8]),(605,![24,8,20,-22,-40,-4,-5,12,20,7,-32,9,-12]),(30275,![4,-1,-1,2,4,-2,-1,1,1,-1,-4,0,3]),(0x276a0,![3,-1,1,-1,-4,0,1,2,0,0,0,-1,-1]),(267,![27,-5,10,-7,-40,-1,12,20,-2,-1,3,-14,-7]),(449,![40,-8,-8,7,31,-5,-26,11,11,-13,5,-33,17]),(1996,![5,-21,-18,18,40,-6,-2,-6,-7,-2,0,6,9]),(6518,![1,0,-2,-2,2,2,-3,0,3,1,-2,-4,0]),(372,![16,27,-4,21,-4,-23,26,26,-3,-3,-26,-24,40])]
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
theorem conclusion : AffineWireTree.Solves t8221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8221

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8221 : AffineWireTree.Solves t8221 goal := N8221.conclusion
theorem solve8220 : AffineWireTree.Solves t8220 goal := N8220.conclusion
theorem solve8219 : AffineWireTree.Solves t8219 goal := N8219.conclusion
theorem solve8218 : AffineWireTree.Solves t8218 goal := N8218.conclusion
theorem solve8217 : AffineWireTree.Solves t8217 goal := AffineWireTree.combine t8217 l8217 goal solve8218 solve8219
theorem solve8216 : AffineWireTree.Solves t8216 goal := N8216.conclusion
theorem solve8215 : AffineWireTree.Solves t8215 goal := AffineWireTree.combine t8215 l8215 goal solve8216 solve8217
theorem solve8214 : AffineWireTree.Solves t8214 goal := N8214.conclusion
theorem solve8213 : AffineWireTree.Solves t8213 goal := N8213.conclusion
theorem solve8212 : AffineWireTree.Solves t8212 goal := AffineWireTree.combine t8212 l8212 goal solve8213 solve8214
theorem solve8211 : AffineWireTree.Solves t8211 goal := N8211.conclusion
theorem solve8210 : AffineWireTree.Solves t8210 goal := AffineWireTree.combine t8210 l8210 goal solve8211 solve8212
theorem solve8209 : AffineWireTree.Solves t8209 goal := N8209.conclusion
theorem solve8208 : AffineWireTree.Solves t8208 goal := AffineWireTree.combine t8208 l8208 goal solve8209 solve8210
theorem solve8207 : AffineWireTree.Solves t8207 goal := AffineWireTree.combine t8207 l8207 goal solve8208 solve8215
theorem solve8206 : AffineWireTree.Solves t8206 goal := N8206.conclusion
theorem solve8205 : AffineWireTree.Solves t8205 goal := N8205.conclusion
theorem solve8204 : AffineWireTree.Solves t8204 goal := AffineWireTree.combine t8204 l8204 goal solve8205 solve8206
theorem solve8203 : AffineWireTree.Solves t8203 goal := N8203.conclusion
theorem solve8202 : AffineWireTree.Solves t8202 goal := N8202.conclusion
theorem solve8201 : AffineWireTree.Solves t8201 goal := AffineWireTree.combine t8201 l8201 goal solve8202 solve8203
theorem solve8200 : AffineWireTree.Solves t8200 goal := AffineWireTree.combine t8200 l8200 goal solve8201 solve8204
theorem solve8199 : AffineWireTree.Solves t8199 goal := N8199.conclusion
theorem solve8198 : AffineWireTree.Solves t8198 goal := AffineWireTree.combine t8198 l8198 goal solve8199 solve8200
theorem solve8197 : AffineWireTree.Solves t8197 goal := AffineWireTree.combine t8197 l8197 goal solve8198 solve8207
theorem solve8196 : AffineWireTree.Solves t8196 goal := AffineWireTree.combine t8196 l8196 goal solve8197 solve8220
theorem solve8195 : AffineWireTree.Solves t8195 goal := N8195.conclusion
theorem solve8194 : AffineWireTree.Solves t8194 goal := N8194.conclusion
theorem solve8193 : AffineWireTree.Solves t8193 goal := N8193.conclusion
theorem solve8192 : AffineWireTree.Solves t8192 goal := AffineWireTree.combine t8192 l8192 goal solve8193 solve8194
theorem solve8191 : AffineWireTree.Solves t8191 goal := AffineWireTree.combine t8191 l8191 goal solve8192 solve8195
theorem solve8190 : AffineWireTree.Solves t8190 goal := N8190.conclusion
theorem solve8189 : AffineWireTree.Solves t8189 goal := N8189.conclusion
theorem solve8188 : AffineWireTree.Solves t8188 goal := AffineWireTree.combine t8188 l8188 goal solve8189 solve8190
theorem solve8187 : AffineWireTree.Solves t8187 goal := N8187.conclusion
theorem solve8186 : AffineWireTree.Solves t8186 goal := AffineWireTree.combine t8186 l8186 goal solve8187 solve8188
theorem solve8185 : AffineWireTree.Solves t8185 goal := AffineWireTree.combine t8185 l8185 goal solve8186 solve8191
theorem solve8184 : AffineWireTree.Solves t8184 goal := N8184.conclusion
theorem solve8183 : AffineWireTree.Solves t8183 goal := AffineWireTree.combine t8183 l8183 goal solve8184 solve8185
theorem solve8182 : AffineWireTree.Solves t8182 goal := N8182.conclusion
theorem solve8181 : AffineWireTree.Solves t8181 goal := N8181.conclusion
theorem solve8180 : AffineWireTree.Solves t8180 goal := AffineWireTree.combine t8180 l8180 goal solve8181 solve8182
theorem solve8179 : AffineWireTree.Solves t8179 goal := AffineWireTree.combine t8179 l8179 goal solve8180 solve8183
theorem solve8178 : AffineWireTree.Solves t8178 goal := N8178.conclusion
theorem solve8177 : AffineWireTree.Solves t8177 goal := N8177.conclusion
theorem solve8176 : AffineWireTree.Solves t8176 goal := AffineWireTree.combine t8176 l8176 goal solve8177 solve8178
theorem solve8175 : AffineWireTree.Solves t8175 goal := AffineWireTree.combine t8175 l8175 goal solve8176 solve8179
theorem solve8174 : AffineWireTree.Solves t8174 goal := N8174.conclusion
theorem solve8173 : AffineWireTree.Solves t8173 goal := N8173.conclusion
theorem solve8172 : AffineWireTree.Solves t8172 goal := N8172.conclusion
theorem solve8171 : AffineWireTree.Solves t8171 goal := N8171.conclusion
theorem solve8170 : AffineWireTree.Solves t8170 goal := AffineWireTree.combine t8170 l8170 goal solve8171 solve8172
theorem solve8169 : AffineWireTree.Solves t8169 goal := AffineWireTree.combine t8169 l8169 goal solve8170 solve8173
theorem solve8168 : AffineWireTree.Solves t8168 goal := AffineWireTree.combine t8168 l8168 goal solve8169 solve8174
theorem solve8167 : AffineWireTree.Solves t8167 goal := AffineWireTree.combine t8167 l8167 goal solve8168 solve8175
theorem solve8166 : AffineWireTree.Solves t8166 goal := AffineWireTree.combine t8166 l8166 goal solve8167 solve8196
theorem solve8165 : AffineWireTree.Solves t8165 goal := N8165.conclusion
theorem solve8164 : AffineWireTree.Solves t8164 goal := N8164.conclusion
theorem solve8163 : AffineWireTree.Solves t8163 goal := N8163.conclusion
theorem solve8162 : AffineWireTree.Solves t8162 goal := N8162.conclusion
theorem solve8161 : AffineWireTree.Solves t8161 goal := N8161.conclusion
theorem solve8160 : AffineWireTree.Solves t8160 goal := N8160.conclusion
theorem solve8159 : AffineWireTree.Solves t8159 goal := AffineWireTree.combine t8159 l8159 goal solve8160 solve8161
theorem solve8158 : AffineWireTree.Solves t8158 goal := N8158.conclusion
theorem solve8157 : AffineWireTree.Solves t8157 goal := AffineWireTree.combine t8157 l8157 goal solve8158 solve8159
theorem solve8156 : AffineWireTree.Solves t8156 goal := AffineWireTree.combine t8156 l8156 goal solve8157 solve8162
theorem solve8155 : AffineWireTree.Solves t8155 goal := N8155.conclusion
theorem solve8154 : AffineWireTree.Solves t8154 goal := N8154.conclusion
theorem solve8153 : AffineWireTree.Solves t8153 goal := AffineWireTree.combine t8153 l8153 goal solve8154 solve8155
theorem solve8152 : AffineWireTree.Solves t8152 goal := AffineWireTree.combine t8152 l8152 goal solve8153 solve8156
theorem solve8151 : AffineWireTree.Solves t8151 goal := AffineWireTree.combine t8151 l8151 goal solve8152 solve8163
theorem solve8150 : AffineWireTree.Solves t8150 goal := AffineWireTree.combine t8150 l8150 goal solve8151 solve8164
theorem solve8149 : AffineWireTree.Solves t8149 goal := AffineWireTree.combine t8149 l8149 goal solve8150 solve8165
theorem solve8148 : AffineWireTree.Solves t8148 goal := N8148.conclusion
theorem solve8147 : AffineWireTree.Solves t8147 goal := N8147.conclusion
theorem solve8146 : AffineWireTree.Solves t8146 goal := N8146.conclusion
theorem solve8145 : AffineWireTree.Solves t8145 goal := N8145.conclusion
theorem solve8144 : AffineWireTree.Solves t8144 goal := AffineWireTree.combine t8144 l8144 goal solve8145 solve8146
theorem solve8143 : AffineWireTree.Solves t8143 goal := N8143.conclusion
theorem solve8142 : AffineWireTree.Solves t8142 goal := AffineWireTree.combine t8142 l8142 goal solve8143 solve8144
theorem solve8141 : AffineWireTree.Solves t8141 goal := AffineWireTree.combine t8141 l8141 goal solve8142 solve8147
theorem solve8140 : AffineWireTree.Solves t8140 goal := AffineWireTree.combine t8140 l8140 goal solve8141 solve8148
theorem solve8139 : AffineWireTree.Solves t8139 goal := AffineWireTree.combine t8139 l8139 goal solve8140 solve8149
theorem solve8138 : AffineWireTree.Solves t8138 goal := N8138.conclusion
theorem solve8137 : AffineWireTree.Solves t8137 goal := N8137.conclusion
theorem solve8136 : AffineWireTree.Solves t8136 goal := N8136.conclusion
theorem solve8135 : AffineWireTree.Solves t8135 goal := N8135.conclusion
theorem solve8134 : AffineWireTree.Solves t8134 goal := AffineWireTree.combine t8134 l8134 goal solve8135 solve8136
theorem solve8133 : AffineWireTree.Solves t8133 goal := AffineWireTree.combine t8133 l8133 goal solve8134 solve8137
theorem solve8132 : AffineWireTree.Solves t8132 goal := AffineWireTree.combine t8132 l8132 goal solve8133 solve8138
theorem solve8131 : AffineWireTree.Solves t8131 goal := N8131.conclusion
theorem solve8130 : AffineWireTree.Solves t8130 goal := N8130.conclusion
theorem solve8129 : AffineWireTree.Solves t8129 goal := AffineWireTree.combine t8129 l8129 goal solve8130 solve8131
theorem solve8128 : AffineWireTree.Solves t8128 goal := AffineWireTree.combine t8128 l8128 goal solve8129 solve8132
theorem solve8127 : AffineWireTree.Solves t8127 goal := N8127.conclusion
theorem solve8126 : AffineWireTree.Solves t8126 goal := N8126.conclusion
theorem solve8125 : AffineWireTree.Solves t8125 goal := AffineWireTree.combine t8125 l8125 goal solve8126 solve8127
theorem solve8124 : AffineWireTree.Solves t8124 goal := AffineWireTree.combine t8124 l8124 goal solve8125 solve8128
theorem solve8123 : AffineWireTree.Solves t8123 goal := AffineWireTree.combine t8123 l8123 goal solve8124 solve8139
theorem solve8122 : AffineWireTree.Solves t8122 goal := AffineWireTree.combine t8122 l8122 goal solve8123 solve8166
theorem solve8121 : AffineWireTree.Solves t8121 goal := AffineWireTree.combine t8121 l8121 goal solve8122 solve8221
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
    have v8118 : Valid t8118 x := by
      refine push_valid 38 t7442 ⟨negLinear l7442, true⟩ x v7442 ?_
      change 0 < evalLinear (negLinear l7442) x
      rw [evalLinear_neg, e7442]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e8118 : evalLinear l8118 x = signedMass w 5816 := eval_mask w 5816 l8118 (by decide +kernel)
    have v8119 : Valid t8119 x := by
      refine push_valid 38 t8118 ⟨l8118, false⟩ x v8118 ?_
      change 0 ≤ evalLinear l8118 x
      rw [e8118]
      exact hpos 5816 (by decide)
    have e8119 : evalLinear l8119 x = signedMass w 4796 := eval_mask w 4796 l8119 (by decide +kernel)
    have v8120 : Valid t8120 x := by
      refine push_valid 38 t8119 ⟨l8119, false⟩ x v8119 ?_
      change 0 ≤ evalLinear l8119 x
      rw [e8119]
      exact hpos 4796 (by decide)
    have e8120 : evalLinear l8120 x = signedMass w 7564 := eval_mask w 7564 l8120 (by decide +kernel)
    have v8121 : Valid t8121 x := by
      refine push_valid 38 t8120 ⟨l8120, false⟩ x v8120 ?_
      change 0 ≤ evalLinear l8120 x
      rw [e8120]
      exact hpos 7564 (by decide)
    exact solve8121 x (fun j => hw.nonneg _) (weights_mass w hw) v8121
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
