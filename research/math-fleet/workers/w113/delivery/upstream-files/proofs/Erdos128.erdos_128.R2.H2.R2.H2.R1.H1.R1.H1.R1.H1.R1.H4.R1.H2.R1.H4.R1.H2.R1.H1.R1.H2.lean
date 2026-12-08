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
def t8222 := AffineClosure.negative t8120 l8120
def l8222 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8223 := AffineClosure.positive t8222 l8222
def l8223 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8224 := AffineClosure.positive t8223 l8223
def l8224 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8225 := AffineClosure.positive t8224 l8224
def l8225 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8226 := AffineClosure.positive t8225 l8225
def t8227 := AffineClosure.negative t8225 l8225
def l8227 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8228 := AffineClosure.positive t8227 l8227
def t8229 := AffineClosure.negative t8227 l8227
def l8229 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t8230 := AffineClosure.positive t8229 l8229
def t8231 := AffineClosure.negative t8229 l8229
def l8231 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8232 := AffineClosure.positive t8231 l8231
def t8233 := AffineClosure.negative t8231 l8231
def t8234 := AffineClosure.negative t8224 l8224
def l8234 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t8235 := AffineClosure.positive t8234 l8234
def l8235 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t8236 := AffineClosure.positive t8235 l8235
def l8236 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t8237 := AffineClosure.positive t8236 l8236
def l8237 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,1]
def t8238 := AffineClosure.positive t8237 l8237
def l8238 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8239 := AffineClosure.positive t8238 l8238
def l8239 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8240 := AffineClosure.positive t8239 l8239
def t8241 := AffineClosure.negative t8239 l8239
def t8242 := AffineClosure.negative t8238 l8238
def l8242 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t8243 := AffineClosure.positive t8242 l8242
def l8243 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t8244 := AffineClosure.positive t8243 l8243
def t8245 := AffineClosure.negative t8243 l8243
def t8246 := AffineClosure.negative t8242 l8242
def l8246 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8247 := AffineClosure.positive t8246 l8246
def t8248 := AffineClosure.negative t8246 l8246
def t8249 := AffineClosure.negative t8237 l8237
def l8249 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t8250 := AffineClosure.positive t8249 l8249
def l8250 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t8251 := AffineClosure.positive t8250 l8250
def l8251 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8252 := AffineClosure.positive t8251 l8251
def t8253 := AffineClosure.negative t8251 l8251
def t8254 := AffineClosure.negative t8250 l8250
def t8255 := AffineClosure.negative t8249 l8249
def l8255 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8256 := AffineClosure.positive t8255 l8255
def l8256 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t8257 := AffineClosure.positive t8256 l8256
def t8258 := AffineClosure.negative t8256 l8256
def l8258 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8259 := AffineClosure.positive t8258 l8258
def t8260 := AffineClosure.negative t8258 l8258
def t8261 := AffineClosure.negative t8255 l8255
def t8262 := AffineClosure.negative t8236 l8236
def l8262 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t8263 := AffineClosure.positive t8262 l8262
def l8263 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8264 := AffineClosure.positive t8263 l8263
def t8265 := AffineClosure.negative t8263 l8263
def t8266 := AffineClosure.negative t8262 l8262
def t8267 := AffineClosure.negative t8235 l8235
def l8267 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8268 := AffineClosure.positive t8267 l8267
def t8269 := AffineClosure.negative t8267 l8267
def l8269 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t8270 := AffineClosure.positive t8269 l8269
def l8270 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t8271 := AffineClosure.positive t8270 l8270
def l8271 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8272 := AffineClosure.positive t8271 l8271
def t8273 := AffineClosure.negative t8271 l8271
def l8273 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t8274 := AffineClosure.positive t8273 l8273
def t8275 := AffineClosure.negative t8273 l8273
def l8275 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8276 := AffineClosure.positive t8275 l8275
def l8276 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t8277 := AffineClosure.positive t8276 l8276
def t8278 := AffineClosure.negative t8276 l8276
def l8278 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8279 := AffineClosure.positive t8278 l8278
def l8279 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8280 := AffineClosure.positive t8279 l8279
def t8281 := AffineClosure.negative t8279 l8279
def t8282 := AffineClosure.negative t8278 l8278
def t8283 := AffineClosure.negative t8275 l8275
def t8284 := AffineClosure.negative t8270 l8270
def t8285 := AffineClosure.negative t8269 l8269
def t8286 := AffineClosure.negative t8234 l8234
def l8286 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t8287 := AffineClosure.positive t8286 l8286
def t8288 := AffineClosure.negative t8286 l8286
def l8288 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8289 := AffineClosure.positive t8288 l8288
def t8290 := AffineClosure.negative t8288 l8288
def t8291 := AffineClosure.negative t8223 l8223
def l8291 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8292 := AffineClosure.positive t8291 l8291
def l8292 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8293 := AffineClosure.positive t8292 l8292
def l8293 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8294 := AffineClosure.positive t8293 l8293
def l8294 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8295 := AffineClosure.positive t8294 l8294
def l8295 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t8296 := AffineClosure.positive t8295 l8295
def t8297 := AffineClosure.negative t8295 l8295
def t8298 := AffineClosure.negative t8294 l8294
def t8299 := AffineClosure.negative t8293 l8293
def t8300 := AffineClosure.negative t8292 l8292
def t8301 := AffineClosure.negative t8291 l8291
def l8301 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8302 := AffineClosure.positive t8301 l8301
def l8302 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8303 := AffineClosure.positive t8302 l8302
def l8303 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8304 := AffineClosure.positive t8303 l8303
def l8304 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8305 := AffineClosure.positive t8304 l8304
def t8306 := AffineClosure.negative t8304 l8304
def l8306 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8307 := AffineClosure.positive t8306 l8306
def t8308 := AffineClosure.negative t8306 l8306
def l8308 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8309 := AffineClosure.positive t8308 l8308
def l8309 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t8310 := AffineClosure.positive t8309 l8309
def t8311 := AffineClosure.negative t8309 l8309
def l8311 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t8312 := AffineClosure.positive t8311 l8311
def l8312 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8313 := AffineClosure.positive t8312 l8312
def t8314 := AffineClosure.negative t8312 l8312
def t8315 := AffineClosure.negative t8311 l8311
def t8316 := AffineClosure.negative t8308 l8308
def t8317 := AffineClosure.negative t8303 l8303
def t8318 := AffineClosure.negative t8302 l8302
def t8319 := AffineClosure.negative t8301 l8301
end W113Vega13.C00

namespace W113Vega13.C00.N8226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x538ff1453c5260ca3ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28d87f658c245f8df572,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5370a360a3405310a240219061802101411012c02]⟩,⟨2,0x16f69fccee19a0031ea8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24453d6d33d758578fba,0x100101011002,[.raw 2 0x37ddd7f 23 0x1370205360534052d0a22021d021602150214020e0f13]⟩,⟨2,0x99746a075a5fd79ab08,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x303d25ecaf3cf5b0994,0x111021000011,[.raw 2 0x357dff5 21 0x12c0205370a360a3405310a240219061802101411]⟩,⟨2,0xfbf47d606a12637d9ac,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2fe445012b6c87cb862,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360134012c06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8226.length) := [(0x44004328635ff404d6f4,12,14),(0x1430ae31bb37c301df76,12,50),(0xb3e1fff24b3ddc2fb0,13,22),(0xb5ca36cea69c9de1ecc,13,46),(0x3abf80d18a8d07b1a222,13,49),(0x22db6bb52bad115acaea,13,55),(0x160e437fafd64a97f100,14,14),(0x32f6f218b4e108d6b28,14,39),(0x1b72d5b74eb2368b473a,14,46),(0x2f05ec66321e7fd8854,15,49),(0x6d1f02cf722f2ef1ad0,15,54),(0x10fd7f75f4c866dc2bee,16,53),(0x20cfc00792714cf4e4c8,16,55),(0x652559fa54cf198d92,18,53),(0x1dbea62138c8b26d3ff6,18,54),(0x1081c9dc884927acad88,20,24),(0x11906d8a4b3d307dff08,20,30),(0x158c019c927e28862a4,20,32),(0x3dd1ad2970be8c842410,20,43),(0x211d0c4f4d157fe1e30,20,49),(0xaedb6b8dd312d41a2a0,20,52),(0x344f8e4b8b453268aa82,22,43),(0x210715d99bbf1e2d97be,22,50),(0xea35f6b8f061e3af310,22,53),(0xb3f0c278d315bf821d0,23,29),(0x194385f598590ad91268,24,25),(0xeaa14243d6f336002a4,24,29),(0xac2129ee739a04a5a558,24,36),(0x245963490e304875fac,24,39),(0x1ad6896c81f5ff2d2216,24,48),(0x5082f938917d150789a,24,51),(0x37ae8876e7b50e55eeb2,24,55),(0x3c58a4968d1d6cc001c,25,29),(0x39a3879ade3c500b648,25,48),(0x59679fcccd2e86639a2,25,51),(0x3a0a867c9aa3257c3bc,25,54),(0x27c8770e72894e3a984a,26,54),(0x4ed6e54825c83354cd00,26,55),(0x2df51a23019a2cbd9fc,27,46),(0x979877822bd35697318,29,36),(0x45d98873909bd1f5a3c,29,39),(0x12ced50142d727babb36,29,45),(0xcd2a8aa529bf9dc1cba,29,46),(0x17d269e557fe1744b4ba,29,49),(0x5fcfc49d6a18b024ee78,29,55),(0x1701bc9d2dff1ba844a8,30,55),(0x15bf36fd5873b0bc42da,31,55),(0xb160b6cc1f5f46a20d8c,32,36),(0x10ab0383805e0217d978,32,45),(0x91fb133c8d66e291c4,32,48),(0x31339cd4ec9428d71688,32,51),(0x106cdbb07a43f6f3dc26,32,54),(0x23d0139eae8a76892e70,33,46),(0x31c9aa58bedd496634e,33,49),(0xf47c78e99905f1900f6,33,55),(0xba19d4604524bf9d14d,38,46),(0x49ecb04d8369df8788d,38,54),(0x85f27d64a8d2ee53639,38,55),(0x151dd726466f8785cb,39,39),(0x8a65424a21bbabeb0eb,39,50),(0xe279834ef1fd4237cc,39,51),(0x5b10f5cb256b2b37517,39,52),(0x1ea8c4f11330aefd529,39,53),(0x4974f0ed028ad9c4962,39,55),(0x1536d7c4b912758a6c8,40,49),(0x115ec85a9f62d65b7fa,40,54),(0x1ab2d8034e07353b2b2,41,49),(0x1a21814b44b089f635c,41,52),(0xcd72f3bf82a9224fd7a,41,54),(0x2ebc0c4fbebced01196,41,55),(0xa4503949233fe4531fb,42,51),(0x693ec2ded3ed7115e9c,42,52),(0x96548f53f3c336d5ac21,43,46),(0x1cdff91e379da1a3edb6,43,48),(0x7ccb9c77b75891875c9b,43,55),(0xbf8e6d6e4161a7e08a2a,45,50),(0x9c7254ba972d35206cbf,45,52),(0x22990f55cc2c46c581e,46,53),(0x6c1754abfe15c3cee68,47,49),(0x16fb1ef5d091c0340546,47,53),(0x365c041023950d12e794,48,50),(0x7c55df92338517444c1,51,51),(0x344e276ab57d2d97c7a4,54,54),(0x9b5aee405aa56fcd5c5a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8226

namespace W113Vega13.C00.N8228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10695fdb7bd88b85b9e398,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x3c00ebca9792cd0852f9c,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa38053605340531052b0a24022102190418020d1415012c02]⟩,⟨2,0x93be5d94dd69050f20068,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4b179a7b7227bbadbcb94,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x1380219354b33322b012a0129012701b4231e202e1d0a1c1e160a13280d01d71b]⟩,⟨2,0x17e0ffb984ce750edbf14,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d023c367d333c2f7d2e0a2778233621161f1c1e02150212021002c019]⟩,⟨2,0x421a0408e7188bde2b87c,0x110210000111,[.raw 2 0x35f7fd5 27 0x1938053705360f350a34052d052b0e1d02190210020e1417013002]⟩,⟨2,0x18aaf4b0fbbaf923c8f78,0x1011011200011,[.raw 2 0x1d75ff5 18 0x1380137013501330130012f012c0e012b02]⟩,⟨2,0x3d93b16ade33099c05204,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x4b10e08c9529f192232b0,0x1010101112,[.raw 2 0x3f77757 12 0x13801350133020908012f02]⟩,⟨2,0x1064d3a8197f27ee21454,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4ff4d3546d33b9ef5e7c,0x111021000011,[.raw 2 0x357dff5 25 0x12c020a38053605340531052b0a24022102190418020d1415]⟩,⟨2,0x273ceb82ae156628d31ac,0x111001210011,[.raw 2 0x357ddf5 33 0x19354b33322b012a0129012701b4231e202e1d0a1c1e160a13280d01d71b013802]⟩,⟨2,0x30d8a16f414e6d3e36dd0,0x111021010011,[.raw 2 0x357ddf5 19 0x535052c0220021d02190218020d0a0f013802]⟩,⟨2,0xfb6dcda8b417cf9dc530,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x41de54464dc3005d52958,0x1110101010002,[.raw 2 0x15dddff 12 0x12f02013801350133020908]⟩,⟨2,0x1cece2badb0a9112942c,0x1011010200110,[.raw 2 0x1d77fd7 18 0x137020138013501330130012f012c012b0e]⟩,⟨2,0x161a2d061a905d00231ac,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8228.length) := [(0xae0a506f845c8d2bf9ae4,3,38),(0x1d76176dce862dbf2fabc,3,40),(0x3f0149ebae017f154178,3,41),(0x201f8f8d5d0780d0ecb64,3,42),(0x119866d5f3bc3f41cbd1c,14,39),(0x35f4a64575f5b266ce000,14,53),(0xac6cc924365f4d09a1a20,16,53),(0x13c07ad6dc0c585dc27b8,17,43),(0x17e8b3b95862891a9e1f8,18,33),(0x5b6089113187701e920c,18,43),(0x12ec80beefe389597bb0c,18,47),(0x14f454ccfc07d18335c2c,18,49),(0xcb9fadd944530ef7e4058,18,54),(0x742efa3fea21d99800f7c,19,50),(0xebb9fb353597eba27828,20,46),(0xf78ba25e63e221a492fc8,20,51),(0x2432945384bde2918f0a8,20,52),(0x2ebaacbc713b97c725f48c,20,56),(0xb0f4a163a7b59c82fa164,21,53),(0x1cb5562e4059d2a5bb9dc,21,56),(0xed3765007ba838683580,22,29),(0x5b4beab1b0edb3739048,22,31),(0xae7acb892b6d6b758550,22,33),(0x5a61952e3aa474b9cde88,22,53),(0x1e987ad4b5051e58839f78,24,46),(0xb295866bfad00d0a9d540,24,51),(0x2a7a6ebdbd2834c74e4604,25,50),(0xc0408b5bd089360622ed8,26,35),(0x6e87bcd39a5944ee30dec,26,51),(0x1b28123cddf47884d45c18,26,53),(0x679ce05732e04aac8c456,27,46),(0xf1b57510a6d57b7f3df0,27,48),(0xa8a8d9174c5ef486f9e3a,27,51),(0x6ecd04be8085d4eb2ec3c,27,52),(0x97eb26b1d57d4de88626,28,46),(0x22e027cffe038229d5cd32,28,51),(0x109eec5e81957fb02d2698,29,29),(0xfb3debe818253db039dc,29,39),(0x13a05f725560c8edb16b3c,29,46),(0x122ece64faab8267edaedc,29,48),(0xbb1a57e7f56007973f886,30,46),(0x4cf4ac2f70f8e72bd9faa,30,51),(0x6481b1d8868f7daef1e98,30,54),(0x1e2f6ff7f1b451f563978,31,33),(0x70c5e9ff5fbb238130f54,31,52),(0xec9585b8fc748561b24f8,32,46),(0x134834291be64035d7434,33,39),(0x5e103185e8b055072ccf2,33,46),(0x2944b4425d37282fc15476,33,51),(0x216f2038bb81ecf5206b0c,33,53),(0x106199d247c9b0f2e9a65,38,46),(0x191eae6ccdddfc942ff6e,38,48),(0xa32fdadfb888fd3f74a7,38,51),(0x35b33d1ab9e53105299e4,38,56),(0x2555ab0f103ac33c5a8,39,39),(0x97d87c7b816ea892143a,39,50),(0x2e0b0085267ecbea3ffe2,39,51),(0x1224b6328387724fd11e6,39,52),(0x24439cbfacb16c15aca1e,39,53),(0x1cb57824130a3dc2a772a,39,55),(0x1b9c611cc76cddb0b5e8,40,47),(0x34975676b89e79fc42fc,40,49),(0x12e9e928e19d1ffc836b8,40,52),(0x317a3b0ca8ccc9e5c6f12,40,53),(0x9f7e65f2e43830b2d356,40,54),(0x211a6a1e88a36f939f8a1,41,46),(0xdaa6b1906c6ea54dc666,41,48),(0x27965621fe622a9bb52,41,49),(0x6f558cb31c891dfc703e,41,50),(0x14d601fb547a1fcc071f5,41,51),(0x19dbe90d64bc85c0be048,41,52),(0x1a79ece943b029236f7ac,42,51),(0x54afc64feb70d39c5b04,42,52),(0x698fbccc1ef6f6d94a16,42,53),(0x13fac8f42e5f8f0eead386,43,43)]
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
theorem conclusion : AffineWireTree.Solves t8228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8228

namespace W113Vega13.C00.N8230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xdef407c,0x110101020011,[.raw 2 0x35ddff5 23 0xa390536053405330531052b14240221081d1913013202]⟩,⟨2,0x7fee761,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x97a22ef,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360134012c06013002]⟩,⟨2,0x9a0bc47,0x1001010121100,[.raw 2 0x1f7775f 23 0x132020a390536053405330531052b14240221081d1913]⟩,⟨2,0x8f62d1b,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x369152b,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201360134012c06]⟩,⟨2,0x107c29c,0x111001020011,[.raw 2 0x357dff5 8 0x138020132022404]⟩,⟨2,0x52abe0c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8230.length) := [(89022,0,0),(0x2b0f2,0,1),(0x2af08,0,2),(0x2b306,0,3),(0x2b5c2,0,4),(0x2b343,0,5),(0x2b0a8,0,6),(0x2b23c,0,7),(0x2b2af,0,8),(0x2b12a,0,9),(0x2b636,0,10),(0x2b443,0,11),(0x2b4f2,0,12),(0x620966cf,0,49),(0x2d63711f,0,53),(88766,1,1),(0x2b6bc,1,2),(0x2b386,1,3),(0x2b1e0,1,4),(0x2b359,1,5),(0x2b5a4,1,6),(0x2b442,1,7),(0x2b3b3,1,8),(0x2b536,1,9),(0x2b18a,1,10),(0x2b333,1,11),(0x2b264,1,12),(89271,2,2),(0x2b382,2,3),(0x2b080,2,4),(0x2b36f,2,5),(0x2b712,2,6),(0x2b3fa,2,7),(0x2b31b,2,8),(0x2b6b6,2,9),(0x2af66,2,10),(0x2b4bd,2,11),(0x2b2ac,2,12),(88542,3,3),(0x2b33a,3,4),(0x2b3bb,3,5),(0x2b37c,3,6),(0x2b382,3,7),(0x2b3bd,3,8),(0x2b3a4,3,9),(0x2b376,3,10),(0x2b379,3,11),(0x2b3aa,3,12),(88662,4,4),(0x2b369,4,5),(0x2b1bc,4,6),(0x2b2e4,4,7),(0x2b338,4,8),(0x2b1eb,4,9),(0x2b58a,4,10),(0x2b3db,4,11),(0x2b478,4,12),(88542,5,5),(0x2b343,5,6),(0x2b351,5,7),(0x2b386,5,8),(0x2b387,5,9),(0x2b361,5,10),(0x2b3ae,5,11),(0x2b3d7,5,12),(88830,6,6),(0x2b4be,6,7),(0x2b40c,6,8),(0x2b521,6,9),(0x2b172,6,10),(0x2b27f,6,11),(0x2b1c2,6,12),(0x34bc827c,6,46),(88810,7,7),(0x2b57f,7,8),(0x2b35a,7,9),(0x2b440,7,10),(0x2afeb,7,11),(0x2b0c8,7,12),(0x1084dd67,7,46),(88781,8,8),(0x2b2ec,8,9),(0x2b4bb,8,10),(0x2b037,8,11),(0x2b163,8,12),(88738,9,9),(0x2b110,9,10),(0x2b480,9,11),(0x2b37e,9,12),(88926,10,10),(0x2b0b7,10,11),(0x2b296,10,12),(89216,11,11),(0x2b711,11,12),(88882,12,12),(0x4ff55a,14,39),(0x793dfeb,14,43),(0xa9bf55f,14,53),(0x1824a223,14,57),(0x1cef71f,16,54),(0x503e2bf,17,46),(0x18e79d03,18,49),(0x3bfc305,18,51),(0x721b352,18,54),(0xc855e39,19,46),(0xc42e796,19,51),(0x7390bab,20,52),(0x67b7481,22,36),(0x1b533a3,22,39),(0x1e4a4741,22,43),(0x14e9d293,22,49),(0x1b527805,22,51),(0x5ae65f0,22,53),(0x214b6a76,22,57),(0x9edf24,24,24),(0x2138a4,24,39),(0xceff1e,28,51),(0x32232c0,29,29),(0x3c7794ab,29,46),(0x1a55adc1,29,48),(0x59aa0bc,29,49),(0x2431c6e2,29,51),(0x46aba00b,29,57),(0x46b47b2,30,46),(0xc68a358,30,54),(0x4daa003,31,46),(0x30c36cb,31,51),(0x867ad1e,32,48),(0x15c665a9,33,46),(0x12882c2,33,51),(0x7e3c0bb,33,57),(0x4f6f5f22,36,46),(0x3893917e,36,48),(0x78e06ffd,36,49),(0x31cf3ad7,36,52),(0x79641fce,36,53),(0x27e7da02,36,55),(0x1ebc0e29,36,56),(0x71be481,39,52),(0x2c0a513,39,54),(0xd33056,39,55),(0x12897fb,40,54),(0x3087be15,43,46),(0x76f5cbf9,43,48),(0xfc6d833,43,54),(0x82cdfec,44,51),(0x27eade12,44,54),(0x5a656538,45,52),(0x693b588,45,53),(0x5239905f,45,54),(0x2baedea,46,48),(0x26a5b86b,46,54),(0x2ffabcc6,46,57),(0xd502266,47,51),(0x1ca43868,47,53),(0x2479a4e6,47,57),(0x418ed0c6,48,48),(0xe7b625d,48,49),(0xcb86ed1b,48,57),(0xa497d2,50,54),(0x4bec21de,51,53),(0x35ac31d1,51,57),(0x383a6667,52,53),(0x146c64d,52,54),(0x33ab29e1,53,53),(0x25054d5a,53,54),(0x75bfd405,53,57),(0xb97804e,54,57),(0xd76d547,56,57),(0x3bc569d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x141033,![6,-3,6,0,2,2,-8,-25,-23,7,-17,40,27]),(0x637c4f1,![2,-4,2,0,0,2,1,3,-2,-3,-4,-1,0]),(0x4c942,![31,-23,-40,0,21,1,-26,-7,0,-21,25,-3,9]),(0x1190cbe7,![0,3,1,0,2,-1,1,-2,2,-4,-1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t8230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8230

namespace W113Vega13.C00.N8232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,2511,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,33039,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x3b7b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,44075,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,45324,0x1021010101110,[.raw 2 0x1f77757 10 0x1370135013006013a02]⟩,⟨2,93716,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013802]⟩,⟨2,8833,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020132020104]⟩,⟨2,44269,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x1fad0,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,15098,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x2de7c,0x120101010001,[.raw 2 0x37dddfd 10 0x13a0201370135013006]⟩,⟨2,53252,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d023c367d333c2f7d2e0a2778233621161f1c1e02150212021002c019]⟩,⟨2,32058,0x110101201110,[.raw 2 0x35ddf57 30 0x3c367d333c2f7d2e0a2778233621161f1c1e02150212021002c019012d02]⟩,⟨2,58648,0x110110201100,[.raw 2 0x35d7f5f 35 0x143a323537341e3101b92e322d6e2c1e2b01287824281e3e18141002bb1b0133020c04]⟩,⟨2,7768,0x1021101110000,[.raw 2 0x1f5d5ff 10 0x13a0137013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8232.length) := [(2516,0,0),(5367,0,1),(5091,0,2),(4922,0,3),(5772,0,4),(4921,0,5),(4719,0,6),(5401,0,7),(6606,0,8),(4524,0,9),(5089,0,10),(4382,0,11),(4109,0,12),(2002,1,1),(5352,1,2),(5481,1,3),(5609,1,4),(5378,1,5),(4082,1,6),(4456,1,7),(4161,1,8),(5525,1,9),(5450,1,10),(6017,1,11),(6272,1,12),(2700,2,2),(5053,2,3),(5027,2,4),(5632,2,5),(4456,2,6),(5856,2,7),(5073,2,8),(5365,2,9),(5116,2,10),(4195,2,11),(5074,2,12),(2478,3,3),(4982,3,4),(4985,3,5),(5215,3,6),(5455,3,7),(5608,3,8),(5306,3,9),(5511,3,10),(4972,3,11),(4899,3,12),(0x24b6fe,3,45),(0x19662e,3,47),(0xb7092,3,49),(3670,4,4),(4271,4,5),(4525,4,6),(3811,4,7),(6326,4,8),(4120,4,9),(4805,4,10),(5470,4,11),(4117,4,12),(3143,5,5),(4368,5,6),(6664,5,7),(4867,5,8),(5457,5,9),(4882,5,10),(3407,5,11),(5428,5,12),(2860,6,6),(5154,6,7),(5489,6,8),(5979,6,9),(6646,6,10),(6449,6,11),(5290,6,12),(3134,7,7),(3839,7,8),(5165,7,9),(4374,7,10),(4587,7,11),(6484,7,12),(2117,8,8),(4494,8,9),(4541,8,10),(6702,8,11),(5679,8,12),(2920,9,9),(5447,9,10),(5786,9,11),(6121,9,12),(2610,10,10),(6619,10,11),(5784,10,12),(3097,11,11),(3771,11,12),(2321,12,12),(0x5837f,12,46),(0x3aac4,13,48),(36112,13,51),(0x1df48,13,53),(13825,14,39),(59301,14,43),(78176,17,48),(0x43698,18,49),(24443,18,51),(0x6701c,18,54),(6987,19,48),(3117,19,54),(2058,20,39),(0x3640d,21,53),(17522,22,39),(0x2b773,22,43),(67041,22,49),(0x3fea4,22,53),(77346,24,51),(0x1cd7a,25,51),(0x657db,25,53),(0x98db1,25,57),(3645,29,39),(0x27c87,29,43),(64164,29,49),(31966,29,53),(11702,31,39),(0x3b3f5,31,43),(0x2ed4d,31,53),(0x12bed6,32,36),(0x38c41,33,53),(0xf4a1e,35,48),(0xf9a7f,35,57),(0x22c7f1,36,49),(0x75fc6,36,51),(0x277bae,36,52),(0x328ed6,36,54),(0x23762,36,56),(0x1b454f,36,57),(12230,39,46),(74168,39,52),(0x1b779,39,54),(48855,39,57),(0xf08b4,43,46),(6438,43,48),(0x4c3b2,43,51),(0xe1087,44,54),(0x1304d4,44,58),(46850,45,48),(0xe8b00,45,52),(0xc4fce,45,54),(0xa1261,46,50),(0xd32d2,46,56),(0x13bdcf,46,57),(0x2d1f2,47,51),(0xbf468,48,51),(0x2c181,48,56),(0x4f5d9,48,58),(0x336ab,51,58),(0x84ce3,52,53),(0x27fb7,53,54),(76040,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(366,![6,-1,5,1,4,-1,-3,-34,-21,3,-1,40,33]),(292,![6,-34,-11,3,4,7,-40,12,-20,29,19,-10,6]),(626,![24,-12,4,0,40,-5,-22,-14,7,-25,-20,-3,-17]),(3562,![20,16,-11,-40,5,-9,4,10,-17,3,0,-5,3]),(206,![9,-10,-1,0,-16,18,-2,40,8,-13,-14,-40,-12]),(281,![4,-40,29,0,-4,6,-5,6,-38,8,-19,10,23]),(31,![8,-40,-3,0,0,-17,24,2,24,-27,4,20,-13]),(1549,![20,3,13,0,40,3,-30,-21,5,-33,-24,-9,-4]),(2128,![1,8,-18,2,18,-33,27,-32,22,-5,13,40,-14]),(124,![31,-38,14,18,21,13,-2,-28,-40,-23,-29,31,31]),(80,![12,40,-5,6,2,7,26,-5,-24,13,-20,-8,-4])]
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
theorem conclusion : AffineWireTree.Solves t8232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8232

namespace W113Vega13.C00.N8233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3bb9e344d77d0465f0,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a020138022404]⟩,⟨2,0xda9bbf966e592ca68,0x1001010101210,[.raw 2 0x1f77777 30 0x13a026e396e3601f53401872f322d022a28211420361d14180a0e02c017]⟩,⟨2,0x334d8cde4a68bc62a8,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013802]⟩,⟨2,0x140036d12b26e3c498,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x56d9420dc10b7f600a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1570b0e355060e6bf8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0xb9766df113a2b9562,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0xa32cdcfbb8564122c,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x2a8afe15b49fccc1b4,0x110101010201,[.raw 2 0x35dddfd 30 0x6e396e3601f53401872f322d022a28211420361d14180a0e02c017013a02]⟩,⟨2,0x2cda1fb9b4d774c136,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x18c4e977525deb92,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0xc40f47bcbc2ea1914,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d023c367d333c2f7d2e0a2778233621161f1c1e02150212021002c019]⟩,⟨2,0x258cf1793b31a1da,0x110010200111,[.raw 2 0x35f7fd5 27 0xa370f3514340f33052d052b0a241422021d021306101e17013002]⟩,⟨2,0x18e317bff39703c062,0x110101201110,[.raw 2 0x35ddf57 30 0x3c367d333c2f7d2e0a2778233621161f1c1e02150212021002c019012d02]⟩,⟨2,0xbe6e73a728eac53c6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1933618290e47738ec,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8233.length) := [(0x8ada47b7b7282aadd4,3,26),(0x11f44d2adde2d60522,3,40),(0x9d612c9544c1ccb796,13,47),(0xad6d030e6db584a3a6,13,48),(0x607f6f925ef5520e1e,14,58),(0x17ce9a33728e9c3ee8,15,46),(0x6cd7c80244080dfa7e,15,53),(0x5a804693978d915e90,16,53),(0xb83db51b92e8575c28,17,46),(0x2f375f147208325722,17,48),(0x2f8f3930c026ec1a44,18,47),(0x15075ccb629e3dd39a,18,49),(0x5fb6d1846f8df83bf8,18,52),(0x3af85d5527eae1a382,18,53),(0xd00868b560aa072982,18,54),(0x342046dd4c10e98174,20,36),(0x19a0a9ccb76ecdc21cc,21,36),(0x459c5c7988cf8a1424,21,52),(0x6eef2b94724d03e20,21,53),(0x114f8f5853df837d74,22,35),(0x2162a3027adc81783a,22,43),(0xbdcdf8871774d2374,22,45),(0x7726414ded47387d16,22,46),(0x3669ffcddd7abf4bd4,22,49),(0x214d15c45230fb1c86,22,52),(0xc04ac40da306c02f2,22,53),(0xa0792f84a0831b0f3e,22,58),(0x3f94a6fb1c69412408,23,45),(0x2b437cf80f271b305e,23,52),(0x30db5b96e2aa55e4f94,24,36),(0x27854751a430f6cfe2,24,46),(0x13291e21bd5f5ae0e0,24,51),(0x286634c4e35b2aaa64,25,48),(0x4cff266b46f62a696,25,52),(0x556f77fd6ba0aed580,25,53),(0x1d5c395223a0979ee2,25,54),(0x171b9fe58fd68ac6180,25,57),(0xb36e4ff556ed725424,26,36),(0x1df68b540bb3d83bfc,26,53),(0x3116b4c58884274632,26,58),(0x1d5104724f69756adc,28,46),(0x25e09fc642c0219a98,29,29),(0x888ad40a13cf6c868,29,39),(0x1f103bb399b94913aa,29,44),(0x41bf4197965cc9d23c,30,36),(0x2407357de2aaa3d278,31,49),(0x450feb50075c289c38,31,52),(0x26ea1908d07587889c8,32,36),(0x1182ed97a45d178a4a8,33,36),(0x444e8a43bb7a47e9b0,33,46),(0x8d64571d574e6c528,33,53),(0x3245cd176a4a746b3c,35,47),(0x4336af75767bcaa586,36,57),(0xc2c3966a0cd5dc1d6,38,46),(0x2086a087c8d1bb1fe5,38,48),(0x1fc7f245d6c770185f,38,58),(0x14afdc8cdd2a1ec7b7,39,52),(0x104992e7f3998e4eca,39,54),(0x402494e1ff4026460,39,55),(0x1ac279a46709bb2c7,39,56),(0x82360954ef3ad0b34,39,58),(0xce15215eb1e13fe64,40,48),(0xb5dd89702f9d07f62,40,52),(0xcb7445e883f9a79,40,54),(0xbd62254fb68d0d3f8,40,57),(0x3d45782c5e4d291d5f,43,51),(0x1302dc4743d558afe1,44,57),(0xd0d45d2c29497cc42c,45,45),(0x78671dfffd6d8c59a2,45,48),(0x2db81f7d2e9730e09ca,46,57),(0x699ea6d2d6d786e20c,47,52),(0x127ec85d61f13ce1d34,47,53),(0x12bcc0064aa177c147d,47,56),(0x4da40a60c80b88ba5f,48,51),(0x4adf65919f0e8f00b,52,52),(0x5f17f095888273c96a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8233

namespace W113Vega13.C00.N8240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3372ab42559ef6b07343eca,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x38ab7cf9c6a5663ac229b6,0x111021010011,[.raw 2 0x357ddf5 23 0x5360a3505330220021e041d02190418060d1413013c02]⟩,⟨2,0xbaf9b305eab6efc81b7188,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x32835f83103ef7e95e66b58,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d677b32483bfdcf4f650,0x1000210101110,[.raw 2 0x1ff7757 33 0x13c0138013306053a0a360f34053305300a2f052e101d021c0818021602112d19]⟩,⟨2,0x25c12564dc66c12f2e42d56,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x17609959f181be908f5a336,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0xfdbdeffde868c58a93259c,0x1000120111110,[.raw 2 0x1fdf557 12 0x13801330132022408013602]⟩,⟨2,0x77a0cb3628c6f3013a04fa,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x1058b12d14eb47661a1f52c,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x13c02193501a5335a2e322b012a012901271e200a1d0a1c1e160a134c0d01d71b]⟩,⟨2,0xf6eb39b2afcbe6c3508d3c,0x111001210011,[.raw 2 0x357ddf5 33 0x193501a5335a2e322b012a012901271e200a1d0a1c1e160a134c0d01d71b013c02]⟩,⟨2,0x15725301666edf04096d748,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201380134013306]⟩,⟨2,0x1c08a3a5d57398d9970d906,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x1d65dc4c3fc55e9b65c728,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x301c7cf7160a0077ce0790,0x1110101010002,[.raw 2 0x15dddff 12 0x12f02013c01350133020908]⟩,⟨2,0x2247d95ed806b48b9eb860,0x110101201100,[.raw 2 0x35ddf5f 33 0x53c0a3b0a340a330530052f142e01270221062002160215281901380133012d06]⟩,⟨2,0x8f96bb7359a6e8fa9c4da0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xca4d0318d9c481ef79e81e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7ec4ffa970a05827a9b1c2,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13c0133012c020c020a0a012b02]⟩,⟨2,0x21624f03c645f21a81f900e,0x1010101112,[.raw 2 0x3f77757 12 0x13c01350133020908012f02]⟩,⟨2,0x6a69d3517b34a56e196268,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8240.length) := [(0x47fe0d6ee0878b4a8387464,13,14),(0x106a419608f542d66c71e0,13,39),(0x45e5d69dcc71c81f06199f8,13,58),(0x776efc872a969c37ef5552,13,59),(0x5a0c3e1c8d418198db7000,14,14),(0x107c3c42ad244c0279bdea8,14,29),(0x46ce36aa1ca47ecf64e362,14,39),(0x674db824e0a2a2aec9f688,14,44),(0x331a8369ad4a846257b33ec,15,46),(0x2467c11581589aafa17a08,15,53),(0x2022dccd7fd2826ec92fbda,15,58),(0x664e4ca44245b29ef23950,15,59),(0x6245d12f1acbe008c8facc2,16,50),(0x99e00dae503463afa044c,17,51),(0x7bab20d3ab858c38d603d8,18,33),(0x119685c2225365b0b1c512,18,49),(0x5ecdb61c8356e4bb2351724,18,50),(0x6fc3b969935a22eaa99f38,20,21),(0x4491913a721b5408bd094c,20,39),(0x27a3b6d668494385bbf0e9a,20,51),(0x38eb11607fba2238fdeab0a,20,52),(0x460826f1405b589f59c23dc,20,60),(0x184795181c4d88942abdcb4,21,53),(0x3ef2e6c72db7e5a1904808,22,24),(0x2c1882014ddb28d33d9fe0,22,29),(0xa69eef22a7c34eb6061964,22,31),(0x3f94b5c19c0fe33f60e0f54,22,33),(0x5e3623aa71438f93c6e302,22,53),(0x3c1feed1e384f961eb0cfd2,24,46),(0x9a913bca7e258846af3404,26,49),(0x660db40fd19796a7be389b2,26,50),(0xe550e962c895b0ce9730e24,26,51),(0x125d435c26f587800904c86,26,53),(0x1d2dc4ce22bcf945d6cea54,27,46),(0x2b539dba6ab82bf9ad5caf4,27,51),(0xfac00f3bb18930c9978fd4,27,52),(0x5f89e57cbc13482e2a67546,28,51),(0x2f13e47e2be2a9c2c66e1f4,29,29),(0x4b9505bbd16ab9ebbfb50e,29,39),(0x9f23fd6be1312455a327b3a,29,51),(0x5d37cbd10c2e8ef207e480a,29,57),(0x1f930d7c81d12bb49bd7bda,30,46),(0x2da9120a5c2e49f6d7b6d42,31,52),(0x1aed0c5e87f6a662f51db38,31,53),(0x44644170ac9969bf7adfbb2,32,46),(0x7ef3bd7f4f4199cf3c94d0,33,39),(0x4693e0821968b860027b730,33,46),(0x629b10f398443c4363cbe,33,51),(0xeb8c63f4ccd6ae9077ee7c0,33,59),(0x1f452579943684f8db2d984,38,51),(0xf3b062c5550d6d7c86240,38,53),(0x782c0015f0889ac52150be,38,59),(0x1c4f5bfa5c470d851035743,38,60),(0x54a44a644527aa9c3c90,39,39),(0xc79c04fb217a59898eb79,39,49),(0xb20ed035cb91cfd9550de3,39,50),(0x7b815a6377b33195b1fb,39,51),(0x75aabc47162958bde4922d,39,52),(0x789e5b7c894870e1da266e,40,49),(0x8cc2f96a5e6392f87e16ce,40,50),(0x31e2bac353ebe21aa9778d,40,53),(0x19bb7baf1ae7e3266471f,40,59),(0xdb35164d9bbb4db9eb6027,41,46),(0xa76f121fba3c5cbef6b607,41,48),(0xb1e893445970c331a7d56,41,50),(0x99f32937d49deb593c96d2,41,59),(0xf6111c1347f6d609e41d2b,42,51),(0xbc873d222197ea9b505b80,42,53),(0xa1e2acac3d5d1e32846949,42,60),(0x3a20f83577cb171eee17788,43,43),(0x2f6fbf29f2501b327616641,52,54)]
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
theorem conclusion : AffineWireTree.Solves t8240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8240

namespace W113Vega13.C00.N8241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1c79dbf7e83f8d2620,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x33568ad91be77ed489c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c7e38f5591dcdf8f52,0x110101020011,[.raw 2 0x35ddff5 8 0x13c022404013202]⟩,⟨2,0x1f73bf32c7079f0164,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201380134013306]⟩,⟨2,0x661c7db03bcdaf8c7e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x67b5ea448f30c3e988,0x1001010121100,[.raw 2 0x1f7775f 8 0x13202013c022404]⟩,⟨2,0x1d2efce5d99d1e0ae00,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0xc1ab06872daa750fc6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x6c7eadcb6ccbde26ba,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3b2333192e03271e241e2314210420041508105515]⟩,⟨2,0x69488d0ba80095c4d4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x614f83b5f05ae6cb92,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x163f6ac5b95583f08e,0x111001020011,[.raw 2 0x357dff5 8 0x13c020132022404]⟩,⟨2,0x1f6d97adb7636c5292,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380134013306013002]⟩,⟨2,0x5779365223d0ab5d4c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x32b5a19e3d4b7473b8,0x1001010210011,[.raw 2 0x1f77df5 31 0x1380133012d060a3b0f3405330f301e2e01270a240a230421042004153217]⟩,⟨2,0x337279e043e8e97e98,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8241.length) := [(0x67f54f7979b709518,1,33),(0xacc4ae1802ae495c44,12,17),(0xc2ea1474e8e2658504,12,26),(0x8bbafcf0a8da72ee28,12,33),(0xc94fc77333ef96836a4,12,43),(0x380f75f410a927403f2,13,58),(0xb19607e9509ec9bf54,14,14),(0xba09f734c70ab5a164,14,56),(0x60afdecc877c3599e4,16,46),(0x23e8af296dd616439a6,16,51),(0x117ca7e3dd13cc2fd0c,20,32),(0x188b4a0444b210caae6,20,46),(0x93cfb709ce84493d70,20,48),(0x6ab1985e0b942b9992a,20,52),(0x2047465bad28c0dd88,22,33),(0x22c7c51bfecca92bc6,22,43),(0x26ce6d72f8d70ff46,22,46),(0x2967269b771eec8b87e,22,50),(0x47f4d9e133fd7e777d4,22,56),(0x41fb7a7a6434d39e4e,24,39),(0x9160ee1a75eaeb8c004,24,46),(0x456c4b02a97dcb7d928,24,48),(0x3f7f253b669f7425d2,24,50),(0x3a70f3e13645a61647a,24,59),(0xb3ad4d4e58c156b8ca,25,48),(0x1aaabbea5271a4f68aa,25,49),(0x28aad4cd088a92d4176,26,46),(0xa2143bc461d0e4a9ac,29,29),(0x3c3c374432b5bec43e,29,39),(0x5a9cbd44420c6b8c70,29,47),(0x5e63991a0de6bdd774,29,60),(0x72604416c3eb64fe1b4,32,36),(0x2462d67515c11ce99a,32,39),(0x513782342440c54c93c,32,46),(0x4dc1e0b3541334f3270,32,51),(0x26ec3e2f6bf39721ed6,32,58),(0x323d18aee877de2fbf0,32,59),(0x60408102011b472232,33,39),(0x2b407c836368682bff8,33,51),(0xcf4692467a0800bcfe,33,53),(0x61c3c8c1fd3a2f86b20,33,58),(0xdc795a0085128d8658,33,59),(0xeea9df24b092a9b908,35,36),(0x11cde74b8b4a65bf29a6,35,43),(0x8220142195b9c9c49dc,35,51),(0x290e9c5f252f12119b0,36,36),(0x4e6073deb0b19e8a08c,36,46),(0xcff797b5677c89db09c,36,49),(0x1ba31c3e07d95e7187e,36,58),(0x1a3f44d89f62846eda,39,47),(0x5a86aca78724f00b78,39,48),(0x6165fb8177d5a8eec7,39,49),(0xa2a4dd611082cb2082,39,50),(0x783997eaeb90a1bf70,39,52),(0xc0fa162b94de537ad0,39,56),(0x3bf362b36e967133a7,41,48),(0x1fade5042e081fded2b,44,48),(0x157fe99f4c0df102b2f,45,48),(0x41a5aee032d5abb5566,45,49),(0xe8f39e4f668d4f1d241,45,50),(0x125663d50ec2f0c19b3,46,53),(0xc536edf86b31f13059,47,54),(0x240cf89afd51435ace3,48,56),(0xda531890461ee8f60b2,49,51),(0x1dccec6c5dc134cd0fa,49,54),(0xaa269d9419c5bed9daa,49,58),(0xcfd16b7c15e070af22c,50,59),(0x221b9c9442d8a2e5566,51,51),(0x49efa3f17212cf17606,52,54),(0x9bbe44cf7340d39856c,52,59),(0x1bf1921172a8193ea3c,53,53),(0x2408d23989b30314fa,56,58),(0x25bde2c2f1822c3fd3f,56,59),(0x27d491d79be503c8a4d,57,57),(0x4762ec7938b8dc062e7,58,59),(0x56f36cc5fcffa6ed6f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8241

namespace W113Vega13.C00.N8244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa50c633,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d013b012b06012c02]⟩,⟨2,0x36ede6d,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d013b012c06]⟩,⟨2,0x8a3c32f,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x4e75584,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x3b41199,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201390130012d06]⟩,⟨2,0x14fc814,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x72432a,0x110101201100,[.raw 2 0x35ddf5f 33 0xf3d0539233419331930322e0227142402210e20021f06165f1901380133012d06]⟩,⟨2,0x104a280,0x110101201110,[.raw 2 0x35ddf57 29 0x53d053919330f2e0227142414230c210420021e021604103c19012d02]⟩,⟨2,0xefab95,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0xa021945,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x35a4e3a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x279b247,0x1001010210011,[.raw 2 0x1f77df5 33 0x1380133012d060f3d0539233419331930322e0227142402210e20021f06165f19]⟩,⟨2,0x8d93e3,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013d013b012b06]⟩,⟨2,0x532fda2,0x101201011001,[.raw 2 0x377dd7d 8 0x13702013b022404]⟩,⟨2,0x1122932,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13d013b012c06012b02]⟩,⟨2,0x23ccd45,0x102101011001,[.raw 2 0x37ddd7d 6 0x13702013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8244.length) := [(0x80663,0,0),(0x100d8d,0,1),(0x100e28,0,2),(0x10084e,0,3),(0x1009f2,0,4),(0x100bf3,0,5),(0x100c95,0,6),(0x100d0d,0,7),(0x100ac3,0,8),(0x100c96,0,9),(0x100aee,0,10),(0x100b6c,0,11),(0x10094c,0,12),(0x80687,1,1),(0x100f44,1,2),(0x100d6c,1,3),(0x100b5e,1,4),(0x100fe3,1,5),(0x1008a9,1,6),(0x1010d2,1,7),(0x10095d,1,8),(0x1005db,1,9),(0x1008fe,1,10),(0x100778,1,11),(0x100bff,1,12),(0x806f0,2,2),(0x100f44,2,3),(0x100aa1,2,4),(0x100bdf,2,5),(0x100bd4,2,6),(0x100d8c,2,7),(0x100e1b,2,8),(0x1006df,2,9),(0x100b28,2,10),(0x100857,2,11),(0x100a1d,2,12),(0x80457,3,3),(0x10078f,3,4),(0x100a87,3,5),(0x100f90,3,6),(0x100b1e,3,7),(0x101285,3,8),(0x100b45,3,9),(0x100c68,3,10),(0x100ab1,3,11),(0x100da9,3,12),(0x1b0bfd77,3,56),(0x41ed441b,3,60),(0x806c7,4,4),(0x100dae,4,5),(0x100dbf,4,6),(0x1008f0,4,7),(0x100cd4,4,8),(0x100c3b,4,9),(0x100ab9,4,10),(0x100d3c,4,11),(0x100e75,4,12),(0x80412,5,5),(0x100e5f,5,6),(0x1005cf,5,7),(0x100fbe,5,8),(0x100e56,5,9),(0x100b8f,5,10),(0x100d8e,5,11),(0x100f38,5,12),(0x805b4,6,6),(0x100b53,6,7),(0x100c8d,6,8),(0x100a98,6,9),(0x10092e,6,10),(0x100a7d,6,11),(0x1007fc,6,12),(0x80654,7,7),(0x100a23,7,8),(0x101047,7,9),(0x100fb8,7,10),(0x100e3a,7,11),(0x100e63,7,12),(0x8085d,8,8),(0x1006f6,8,9),(0x100773,8,10),(0x1008e0,8,11),(0x1009a0,8,12),(0x80600,9,9),(0x100f07,9,10),(0x100c9b,9,11),(0x1008fc,9,12),(0x80737,10,10),(0x100d7f,10,11),(0x100c31,10,12),(0x80645,11,11),(0x100be7,11,12),(0x8090c,12,12),(0x2f3274ab,12,49),(0xce0af07,13,58),(0x12368aaa,14,51),(0x884c2ea,14,60),(0x14e82538,16,48),(0x8bcf94b,20,32),(0x8439bc0,20,60),(0x3284b74,22,60),(0xe629ba,24,56),(0x280743d,24,61),(0x193c156,25,46),(0x1e0a9c9a,25,48),(0x95e99a,29,29),(0x99e03b4,29,36),(0x10fbdaf9,29,51),(0x15baa18b,29,61),(0x14a1cedc,32,36),(0x13627d3a,32,51),(0x15d63ab5,32,58),(0x183c264,33,39),(0x117e7990,33,46),(0xb929205,33,56),(0x8fe33fc,33,58),(0x13f8e16,33,61),(0x1bc0c48,36,39),(0x37f41da5,36,46),(0xa40e6d3,36,56),(0xb11ba69,36,61),(0x115da3c,39,49),(0x6a4d66f,39,50),(0x34fcf99,39,52),(0x121689,39,60),(0xefa933f,43,48),(0x10b13e6b,45,48),(0xa0d8a1a,45,49),(0x24aabba0,46,49),(0x4615d8c8,46,50),(0x52c7de19,46,56),(0x3c9c46c2,46,60),(0x3e7ac7a2,46,61),(0x2580b3ea,48,49),(0x2c1e3469,48,53),(0x43842527,48,60),(0x36bc7c8a,48,61),(0x5c46fd51,49,51),(0x157f9b44,49,58),(0x19b93c61,49,61),(0x3e0e2800,50,51),(0x79339857,50,58),(0x4e4524e,51,52),(0x207ee436,51,58),(0x531edcf6,51,60),(0x4ac52c1,51,61),(0x1c5cf5eb,52,58),(0x38050c3,52,60),(0xd9e040f,52,61),(0xa42981e,53,56),(0x1197fd83,54,60),(0x895d1b,55,60),(0x1ff7959e,57,60),(0x6cc5e37,58,61),(0x2163514,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x37da3,![8,-23,-11,12,7,37,-9,22,-22,-40,-8,-14,-7]),(0xbafeb79,![4,0,0,0,1,-3,0,-1,0,-3,-1,3,-1]),(0x61eb3,![40,0,-2,-3,10,-30,1,-6,-3,-27,-9,26,-6]),(0x373ce6,![1,-17,-6,4,-16,-17,19,-5,19,20,14,5,-40]),(0x284ed,![5,24,18,40,-1,2,-5,-9,0,-7,-16,4,-20]),(0x1c301c,![26,24,10,-10,-21,-23,-16,32,-40,14,20,2,-10]),(0x50d76,![9,8,38,-2,0,-7,-7,-20,-29,19,-25,12,40]),(55896,![10,34,40,31,-14,2,7,-7,30,-33,-27,-24,-20]),(0x1a6e15,![0,30,-2,-32,-24,-31,40,-25,25,10,22,17,5]),(0x5dbd0,![40,16,-24,40,23,-34,-9,-13,-8,4,16,3,0]),(0x68aa5,![35,-2,-11,-36,27,18,19,-31,-18,-2,-35,-2,-40])]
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
theorem conclusion : AffineWireTree.Solves t8244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8244

namespace W113Vega13.C00.N8245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x98167f7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x44d18ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7c6054c,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x65c91a2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x627006a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x2439e9a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x8b4f6c1,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0xfbe0e8,0x110101201110,[.raw 2 0x35ddf57 25 0x5390a3305300a2e01270a2414230821021e02102315012d02]⟩,⟨2,0x99bfef,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201390130012d06]⟩,⟨2,0x3ffdaca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x125cba7,0x1101001211001,[.raw 2 0x177dd7d 12 0x1370223020c06013d022404]⟩,⟨2,0x32b077,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf5f42e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1650a75,0x1120101010001,[.raw 2 0x17dddfd 8 0x12f02013d020304]⟩,⟨2,0x1722b65,0x101201011001,[.raw 2 0x377dd7d 8 0x13702013b022404]⟩,⟨2,0x2c13795,0x1101201011001,[.raw 2 0x177dd7d 10 0x137020c04013d022404]⟩,⟨2,0x10dc34c,0x102101011001,[.raw 2 0x37ddd7d 6 0x13702013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8245.length) := [(0x2613e,0,0),(0x4b642,0,1),(0x4b435,0,2),(0x4bc48,0,3),(0x4c20c,0,4),(0x4b342,0,5),(0x4b4cf,0,6),(0x4b3db,0,7),(0x4b972,0,8),(0x4b67d,0,9),(0x4baa8,0,10),(0x4bec2,0,11),(0x4bd31,0,12),(0x25d4a,1,1),(0x4bc55,1,2),(0x4ba64,1,3),(0x4b328,1,4),(0x4bf39,1,5),(0x4c0a9,1,6),(0x4bb5a,1,7),(0x4b990,1,8),(0x4b828,1,9),(0x4b67a,1,10),(0x4b640,1,11),(0x4aef6,1,12),(0x1883b40b,1,33),(0x928153c,1,50),(0x5be49f39,1,52),(0x25f0a,2,2),(0x4b701,2,3),(0x4b2b9,2,4),(0x4bd2f,2,5),(0x4c040,2,6),(0x4bb18,2,7),(0x4baa5,2,8),(0x4ba1e,2,9),(0x4b777,2,10),(0x4b5e9,2,11),(0x4b51c,2,12),(0x25934,3,3),(0x4bdca,3,4),(0x4b1ca,3,5),(0x4b8ef,3,6),(0x4b48b,3,7),(0x4ba78,3,8),(0x4bde5,3,9),(0x4bbe2,3,10),(0x4bd84,3,11),(0x4c279,3,12),(0xa805dffc,3,58),(0x233b35c9,3,60),(0x9aa779e,3,61),(0x25fd5,4,4),(0x4b49e,4,5),(0x4b843,4,6),(0x4b62d,4,7),(0x4ba96,4,8),(0x4b60f,4,9),(0x4ba8a,4,10),(0x4bd94,4,11),(0x4b66b,4,12),(0x25abf,5,5),(0x4bf7b,5,6),(0x4b73d,5,7),(0x4bf42,5,8),(0x4c073,5,9),(0x4bbb8,5,10),(0x4b928,5,11),(0x4b8eb,5,12),(0x25ae4,6,6),(0x4b9d2,6,7),(0x4b583,6,8),(0x4b97e,6,9),(0x4b645,6,10),(0x4b6c5,6,11),(0x4becc,6,12),(0x25d1f,7,7),(0x4bba9,7,8),(0x4bf06,7,9),(0x4bcdd,7,10),(0x4b9f9,7,11),(0x4bd46,7,12),(0x2597c,8,8),(0x4b97f,8,9),(0x4b630,8,10),(0x4b826,8,11),(0x4ba25,8,12),(0x259c8,9,9),(0x4b84b,9,10),(0x4b4d7,9,11),(0x4b598,9,12),(0x25c8b,10,10),(0x4b8ca,10,11),(0x4b9e9,10,12),(0x25ce2,11,11),(0x4ba4d,11,12),(0x25787,12,12),(0x135949e7,12,48),(0x53550ba,12,56),(0x173701f1,12,60),(0xf56e4d4,13,46),(0x18e9ab96,13,51),(0x155cdb2f,13,58),(0x4a54152,20,32),(0xc765d1e,20,49),(0x94ded21,22,60),(0x28d2cc,24,39),(0xcb8df0e,24,46),(0x2e78c04,24,51),(0x2aaf193,24,53),(0x9da45b4,25,48),(0x184bb3e,25,58),(0xd012157,25,61),(0xbf72dce,29,36),(0xaed3f14,29,51),(0xfd7ea07,32,58),(0x28348c4,33,39),(0x830b799,33,51),(0xee37f5a,33,58),(0xa38e376,33,60),(0x62464433,35,48),(0x2cc9811d,36,43),(0x1a36d67c,36,46),(0x217f42f8,36,48),(0x4d1c4865,36,49),(0x31a3ebec,36,60),(0x692de38,39,50),(0x97f405,39,52),(0x43746,39,61),(0x6bf651,43,58),(0x4272a3d,43,61),(0xbda7cc1,45,48),(0x12c76355,45,49),(0x9c53f66,46,49),(0x10f04ec1,46,50),(0x20e66718,46,56),(0x4699b6bf,46,60),(0x108c78f,47,48),(0x1949c913,48,48),(0x4bd5734f,48,49),(0x354fda7,48,52),(0x525b08a,48,54),(0x6b768a7c,48,60),(0x3fa1003b,49,51),(0x30fcf33b,50,51),(0x60013a5d,50,58),(0x1321cf0a,51,52),(0x1a2a7d74,51,56),(0x57a4f8b0,51,60),(0x2b19b585,52,58),(0xcae7252,52,60),(0x38b49ed1,53,61),(0x5ba6cb4,54,61),(0x9ad82df,55,61),(0x8f3bb94,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c9110,![4,-10,-5,8,-18,-34,40,-3,30,15,10,6,-39]),(0xa75dc,![6,-22,2,40,-4,27,-6,10,-21,-13,-13,1,-40]),(0x21fde2,![40,4,-19,16,32,-19,-5,-26,-1,-14,-5,17,3]),(44962,![5,22,40,3,-2,-13,12,-33,-11,8,-19,11,29]),(0x7e38c,![5,20,14,40,11,30,-37,27,-18,-33,-21,-30,21]),(0x1d274f,![21,-18,-11,-17,12,2,-3,10,-40,22,-16,1,10]),(0x48768,![29,4,-5,1,37,7,-10,-37,4,-19,-16,7,-40]),(0x67f7a,![6,-29,-26,13,-10,20,17,28,8,-32,0,-18,-40]),(0x3bf8cd7,![2,1,-1,-2,-1,-4,2,-2,3,0,2,3,-4]),(83639,![38,-40,-32,16,33,-26,-25,-3,-10,-8,10,21,21])]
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
theorem conclusion : AffineWireTree.Solves t8245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8245

namespace W113Vega13.C00.N8247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,84005,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,54625,0x110101021100,[.raw 2 0x35ddf5f 10 0x13d0201380133012d06]⟩,⟨2,4118,0x110101021110,[.raw 2 0x35ddf57 10 0x13d0138013306012d02]⟩,⟨2,0x302f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,47238,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,95545,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,29660,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,4082,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201390130012d06]⟩,⟨2,43650,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,66498,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1b6b1,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x27929,0x120101011001,[.raw 2 0x37ddd7d 17 0x13d013a0136013302240203020d013b02]⟩,⟨2,9529,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,20471,0x1010110201110,[.raw 2 0x1dd7f57 25 0x13c013b013801330132012e0424020f01360133012b020c08]⟩,⟨2,68692,0x110110201100,[.raw 2 0x35d7f5f 34 0x2d362d35053405315a2e142d052b012932241a1e1c180210060f01a01b0133020c04]⟩,⟨2,131,0x101201011001,[.raw 2 0x377dd7d 8 0x13702013b022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8247.length) := [(8620,0,0),(17232,0,1),(17676,0,2),(16916,0,3),(16785,0,4),(16846,0,5),(17224,0,6),(16913,0,7),(17284,0,8),(17155,0,9),(17154,0,10),(17363,0,11),(16974,0,12),(8537,1,1),(17712,1,2),(16736,1,3),(16653,1,4),(16814,1,5),(17492,1,6),(16829,1,7),(17562,1,8),(17029,1,9),(17070,1,10),(17233,1,11),(16930,1,12),(0x290f42,1,43),(0xdbb3e,1,46),(9609,2,2),(16072,2,3),(15809,2,4),(16948,2,5),(17222,2,6),(16091,2,7),(17152,2,8),(16775,2,9),(16784,2,10),(17927,2,11),(17584,2,12),(8542,3,3),(17417,3,4),(17658,3,5),(17480,3,6),(17867,3,7),(17616,3,8),(16455,3,9),(17316,3,10),(16193,3,11),(16760,3,12),(0x78a4c,3,58),(0x13b8a8,3,59),(8970,4,4),(17005,4,5),(17673,4,6),(17430,4,7),(17625,4,8),(17442,4,9),(17291,4,10),(16580,4,11),(17033,4,12),(8264,5,5),(17174,5,6),(17799,5,7),(17348,5,8),(17589,5,9),(17562,5,10),(17041,5,11),(15986,5,12),(8349,6,6),(16323,6,7),(16336,6,8),(17969,6,9),(16672,6,10),(17809,6,11),(18372,6,12),(9432,7,7),(16755,7,8),(16356,7,9),(17669,7,10),(16280,7,11),(15857,7,12),(8057,8,8),(17769,8,9),(16806,8,10),(17711,8,11),(18028,8,12),(8308,9,9),(16705,9,10),(16736,9,11),(18233,9,12),(8616,10,10),(16835,10,11),(16870,10,12),(8634,11,11),(17667,11,12),(8809,12,12),(0xbdcac,12,56),(68703,14,46),(0x362bf,20,43),(0x62ebe,24,35),(0x40c4a,24,36),(33361,24,39),(0xa9f06,24,46),(42777,24,51),(82155,24,53),(72652,24,54),(56643,25,48),(0x1ab9e,25,58),(0x2685c,29,36),(1269,29,39),(0x1c94a,29,51),(60137,29,52),(99044,29,55),(0x517cb,29,60),(0x15f919,34,43),(0x52333,35,58),(0xfe1e5,36,43),(0x15e0ba,36,48),(0x1e818c,36,51),(0xaa3fb,36,58),(0x22f5f7,36,59),(0x2e99b5,36,61),(14277,39,43),(9499,39,46),(8212,39,51),(24068,39,57),(3226,39,58),(41428,39,59),(0x18cf3,39,61),(0x57dc9,43,46),(0x12d8f7,43,48),(0x61a8d,43,49),(0x15613a,43,51),(0x13e586,43,58),(0xf1541,45,48),(0x10a0cc,46,52),(0x5996a,46,53),(0x28674,46,56),(0xc3f44,46,57),(0xf76d4,46,59),(0x6b5ba,46,61),(0x190f7,48,48),(0x61ca3,48,49),(0xa9bd9,48,51),(0x62b72,48,59),(0x2216b,49,51),(0x1eac3,49,55),(0x96c19,49,58),(0x1b6c8,50,58),(0x88f2b,51,54),(0xafe37,51,59),(0xd75d0,51,61),(17613,52,56),(0x2dba0,53,56),(85548,53,58),(0x6d2c2,55,56),(0x27292,55,59),(0xff9f3,55,61),(0x82a11,56,57),(43425,56,58),(0xe28ac,56,60),(0x1656b0,58,61),(0x11f9ea,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(712,![8,11,37,-21,-16,-13,14,-40,6,10,-13,23,27]),(898,![5,8,-7,-17,4,40,-4,-4,-4,-38,-11,-15,33]),(524,![3,15,3,23,12,8,-36,-1,-40,19,-5,20,18]),(369,![13,12,40,-9,-36,5,-24,20,-12,-28,9,4,-32])]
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
theorem conclusion : AffineWireTree.Solves t8247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8247

namespace W113Vega13.C00.N8248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x46e0647549c77adeab2a0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x23429ee36e561a796a3c0,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf3d053c053a05370535053405330a2f052c0127040e080d2d19012b02]⟩,⟨2,0x5398b3d2ab2b5e494efc4,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f3d053c053a05370535053405330a2f052c0127040e080d2d19]⟩,⟨2,0x50246f05303504f6dec70,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x264403a84aee26c11e64,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d19bf1f55cd10681f2a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x8eb26215501e9ffdac68,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x1285e0515a729c172da10,0x1011011200011,[.raw 2 0x1d75ff5 34 0x193d04bf3c4b3b32363233322f04bf2e13290127642401f01901c81508fe19012b02]⟩,⟨2,0x2bc7ac66c500870de3e38,0x110101011102,[.raw 2 0x35ddd5f 19 0x53a0537053404210220021802150f0f013d02]⟩,⟨2,0x2e8820a16d55c5a4da720,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013d02]⟩,⟨2,0x1c03678b5a7ba07c58ed6,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380134013306013002]⟩,⟨2,0xaaf031c5edf63f89b660,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x10b174457d5500c1102cc,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x460b65aa3504aba9322e4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x12d7110c0bba9e191e078,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x10bffeb309d1543e215bc,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x109ac1b7b4b94133e78c8,0x1012010100110,[.raw 2 0x1df77d7 6 0x13b02013702]⟩,⟨2,0xc85aa4cd2b93f0444988,0x1010210100110,[.raw 2 0x1df77d7 8 0x13b022404013702]⟩,⟨2,0x1a12828f7eea7b97bc758,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8248.length) := [(0x15840c117a216e79b45d18,13,48),(0xa20f1958846404f2d075c,13,53),(0x70727fe1773fcc077b22c,13,58),(0x5172a67cb2c1fc5651488,13,60),(0xe6ac0f35663ca803edd5c,13,61),(0xeb5c656298905550cc00,14,14),(0x2245779d53fc30d1b354,14,39),(0x363799ed8216b3fc8ec68,14,53),(0x2a271c8e19d31b596ba64,14,54),(0xc77e32f0894ece48d06a8,14,56),(0x115eba2c8fd4e30621b98,14,61),(0x9f958919ea26053f461e,15,48),(0x17d5be10c82b124b8732c,15,58),(0x85d08a26afe358edebb0,17,29),(0x4af762a22489ae4694734,17,43),(0x21b5e8397312bfe621a64,17,56),(0x6367e950d8b44046ef628,19,43),(0xeca6ccf13e1b78cd273e8,20,36),(0x6b01592133c2cb3c46854,20,52),(0x3074b77680fb06fb7e76a,20,60),(0x89458dd36bb7a7265cd70,21,61),(0x49a9a8ca0be5dbc90a044,22,53),(0x1ec4c18b4aeeb8afe6bb0,24,24),(0x41efea701d3032ff3af0,24,39),(0x1f3cc918a44e06eb6b27c8,24,46),(0x9f0145ae209592dfb1e6a,24,48),(0x2b056a62da7e3da16024,24,55),(0x6205e11f0009c3d3a5be6,24,60),(0x1803071cca74aa1a0df5ec,24,61),(0x90d6b23248b936df0ee20,25,46),(0x6ddef38dec0280be1b7a0,25,48),(0xca012f700c0ee4496fd0c,25,51),(0x49233e837c8b782646300,25,58),(0x50b76a4c8c0ac6bfd6728,25,61),(0x3068270ea50475ae759cc,26,43),(0x5adacb8266c21d728f7dc,26,56),(0x5a813170ce40dda056878,26,58),(0x64d3219a3ca5e8d3ac1c4,26,61),(0x331a732882a4fc39036ba,27,60),(0x93d9ae7a86bddc212c4c,29,39),(0x477874468f9e5ab38a65e,29,48),(0xa164c4be1ed8077c768,29,50),(0x5270281f75fd00e1aaab4,29,52),(0x32bbd693ecdd94e629470,29,55),(0x44ff851d908b0dc0d0888,30,46),(0x14dbe29b8ec8634fc56a20,31,36),(0x97d449ec1fb0dbf11a2d0,31,46),(0x5cc127bced2756731d21e,31,60),(0xc550604dd7ed1fc59202c,32,46),(0x45c480c23b9de67d388d0,32,58),(0x87dc17014b21b4db47f0,33,39),(0x1553c8b8c78e8e529684d2,33,48),(0x39e6bec3aad578f91c74c,33,56),(0x83d5f8fcfa568a6d3175c,33,58),(0x1877cf7f4b5b43b605206,33,60),(0xe4a47f7f0073cbc3acfb8,36,46),(0x171f8e380df70867418b6,38,48),(0x145a1d85b07c014e89688,38,61),(0x8b988b5d6af403bf4f0e,39,50),(0x11434e40a144afd6c702a,39,52),(0x19602b6224c8ed766f24,39,56),(0x1144ab56c05855d470054,39,59),(0x20ca5432ebaa2357807a,40,58),(0xf6ca0b9fb09d846e691d,41,48),(0x4ff877e71a2294be465ff,43,43),(0x1a0f1591c30c84f07447e8,43,49),(0xa2076201a1367313ddb92,43,58),(0xdafec21e98bba29d01186,49,49),(0x65dac99884e208e7afc0e,49,51),(0x14d05b11158d38fc4c216e,52,54),(0x1b2cb83037ebb8d7e93aac,52,57),(0x2f0a00180cbfd494753e7,53,53),(0xff817891e2b84ca1d65,56,60)]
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
theorem conclusion : AffineWireTree.Solves t8248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8248

namespace W113Vega13.C00.N8252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7d7861f9a58ed878f88a,0x110101020001,[.raw 2 0x35ddffd 10 0x13d0201380133013206]⟩,⟨2,0x48598849acafcbf65aa4,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x3ad808f81aadddab4f96,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25a8103c1a0c58da780,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21d83811f3adff20910a,0x1001010121100,[.raw 2 0x1f7775f 10 0x13202013d0138013306]⟩,⟨2,0xb85075f1c3080804954,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x983873b3aa8c773a632,0x201101010001,[.raw 2 0x3f5ddfd 8 0x13c020138022304]⟩,⟨2,0xe6e836cdd841a3f2e4,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13002013b013a013901380134012d020d]⟩,⟨2,0x2799fa0447826311cfa0,0x110012000111,[.raw 2 0x35f7fd5 17 0x13b013a013901380134012d020d013002]⟩,⟨2,0xa6bc7b2211f680942a8,0x210100101100,[.raw 2 0x3ddf75f 16 0x12e02013c013b013a0138012d020c0c]⟩,⟨2,0xb0a1d673e57226c6ed8,0x1210100101100,[.raw 2 0x1ddf75f 16 0x12e020c04013c013b013a0138012d0a]⟩,⟨2,0x78b07f1c222b09caa1a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8252.length) := [(0x1ac18b963d7c697e5aa6,2,39),(0xf4736631f5313e0d8940,12,18),(0x5d92642e5d1ca92be3f0,12,19),(0x8ce33387379d4e2bd088,12,26),(0x217c34f732bfa5a56dd6,12,41),(0x2f5700b899a65be69f4,14,39),(0x2a298da81f08ea6e2ee0,14,53),(0x207860e3bd4f1cdfbafa,14,54),(0xfa576e91b93c301f9d2,14,56),(0xe0a679a4d7ab07591fc,14,59),(0x10b3c33aa129715d6e5e,17,46),(0x4d771d57f777151dfeee,17,56),(0xe01b473eafa68aaefa8,18,46),(0x46447e5c11ff7592888a,18,50),(0xb8a9323db70c24a0550a,18,59),(0x327610c79f4ea89823fa,19,50),(0x66ce9803d9393ebcc286,19,58),(0x26feb2a2bfd10c25e67c,20,36),(0x573d6ef5a513bf31756a,20,54),(0x9e0aba819003b6beddc,20,58),(0x491f8360841a99ec363a,20,61),(0x43ab49ff21f8a365d394,21,46),(0x4508dfe748912992c436,22,46),(0x2e11c912a8f65221eca8,22,47),(0x6b287e286269e2094de8,22,52),(0x226b25f9911dfa2c30de,22,58),(0x8a080592010db49e8c56,22,59),(0x143b098857a4d8d1852a,24,39),(0xb7916cb215f8e92d85ce,25,58),(0x974083ebbeb47d12790a,26,43),(0x60158334a94e27bdbfd6,28,46),(0x1eba67dcdb9634d9fd0,29,29),(0x850009bbf79beff876e0,29,36),(0x659334d321bb6f910b6,29,39),(0x2944a8d826a6d9dfdd20,29,47),(0x1b54465d2bca28e46ea8,29,48),(0x14c2a4eca05d2e471564,29,54),(0x19365f3bb4f43e701922,29,57),(0x9c194f297e40a3386fe0,29,59),(0x8045d5c6faac338d6fb6,29,60),(0x9aa94deba33427d9d4c,31,46),(0x838c91945d5ecd1c752c,31,56),(0x2c75c2fb2056037480b8,31,58),(0x6005bc305cbad46038d8,31,59),(0x277ddc17f37e9a0103358,32,36),(0x20a829d447c997cad5e,32,39),(0x45a0eba59adbaa22b0ee,32,46),(0x66095386399a46bd1d6c,32,60),(0x1c0173dd55bb2c86be0,33,39),(0x555ce54037d28cea1f00,33,46),(0x2f8717b225bc709f4782,33,56),(0xc92f8de6dd2eed9fe72,33,59),(0x28c8a05a261c960f7ebc0,36,49),(0x106335895de30417eb1fc,36,50),(0xefe67c00ef779f3b443,39,46),(0x12dcda202e25faf766,39,47),(0xa8de522b84ce66c8eec,39,48),(0x14a54e5b63c85e33ac,39,52),(0x14f02d76e94b90522196,39,57),(0x26c0766518e345bc977,40,59),(0x1277b3d7773c3589b04,41,59),(0x5f4943a769bfdc3388a,42,59),(0x6456a1ac4abd551724f9,43,43),(0xff116fdfa4d5bad0ad64,43,51),(0x2b7bcdb25778a512506a,46,46),(0xd2e7c54b8078f283212b,47,59),(0xb4e269e05d804d2ebc3a,48,49),(0xf8c119b49d71c3055b94,49,51),(0xba79eadf326c51cb9faa,49,54),(0x6456a1ac4abd551724f9,49,60),(0x281bc6a354f6b5fc098fc,50,53),(0xdadcdb3902567eaf6f3d,50,60),(0xd8612a935203e20f6c9,51,51),(0x16cf30584378e5c6c3f6,52,53),(0x44dc0a87e142a3e0607b,52,54),(0xcfa3df3fb3537bd52040,53,56),(0x1316064d94d23081bce54,53,58),(0x1d4dbcf080cef2b39b682,54,61),(0x9da572e8b47e3e2887c7,55,58),(0x90d6db09f8580488bc37,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8252

namespace W113Vega13.C00.N8253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xd1a90ae8801b79b346d8d06,0x110121010001,[.raw 2 0x35dddfd 21 0xa3b0f360a342824061d04190618040f1911013d02]⟩,⟨2,0x158d85938ca8f2e7839e7920,0x112101010001,[.raw 2 0x35dddfd 19 0x53c0536052f0220041d021802160f0f013d02]⟩,⟨2,0x41edef97d85928fd8ed21e8,0x110101210001,[.raw 2 0x35dddfd 38 0x2c534058a3302c52f05bc2e02f72d022a1c290f28058a2401aa2101962014190af819013d02]⟩,⟨2,0xe04efd339067cf3fdd01780,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa88e6ef89ff6125c7b755de,0x1001010210001,[.raw 2 0x1f77dfd 33 0x12d02413d413b01963969334130412e052710212a20221e081608122a1002e81b]⟩,⟨2,0x51d07f3b3e592657e8ef29c,0x1002010101110,[.raw 2 0x1ff7757 19 0x13d02053c0536052f0220041d021802160f0f]⟩,⟨2,0x10552a80cbeaaeb10cd31c96,0x1001010201110,[.raw 2 0x1f77f57 38 0x13d0202c534058a3302c52f05bc2e02f72d022a1c290f28058a2401aa2101962014190af819]⟩,⟨2,0x7e63e71bc45b40492e8af4a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013902]⟩,⟨2,0x2a9f81987e314600993c37a,0x1010210101110,[.raw 2 0x1df7757 10 0x13d0224020a06013c02]⟩,⟨2,0x16908d988613a89d1c6c81d0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x375b9eeeeb37f810d57e294,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x160e74556e24de1c7e47105e,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x66ba602cd66154bb4370448,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0x4765010dd6f127f542c19b6,0x101201010001,[.raw 2 0x377ddfd 10 0x13c02013d0224020a06]⟩,⟨2,0x564f8754f1c837c5e5263da,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x2dd9100d0900e973c1af126,0x1210010101110,[.raw 2 0x1df7757 8 0x138022304013c02]⟩,⟨2,0x160c90df9f8a0ca8eeea,0x110201000111,[.raw 2 0x35fdfd5 12 0x13902013d013c0131022408]⟩,⟨2,0x7b0ae94be7a5fdc3f9e677c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x32a2a4fb4b6876b23be2f3a,0x210001011011,[.raw 2 0x3dfdd75 16 0x13b02013c013a0138012e012d020c0c]⟩,⟨2,0x54cebcbf117dd759a43009e,0x1012101110,[.raw 2 0x3f77757 8 0x13a020304012f02]⟩,⟨2,0x29c2c42360e26fc7a7596,0x110012000111,[.raw 2 0x35f7fd5 17 0x13b013a013901380134012d020d013002]⟩,⟨2,0x2cbe7d17449b80c1c390cf8,0x1011011200011,[.raw 2 0x1d75ff5 23 0x53b0a360533052e0a24041902150414140c0f13012b02]⟩,⟨2,0xc5c9b29d59c66a27c37369a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x50f51c6b7ec008fa977e46c,0x110121001110,[.raw 2 0x35ddf57 27 0x1e3b233a2d380a360f3414300a2e1e24061f061d08183717012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8253.length) := [(0x1c5737706ba1b7ac9d48b320,13,47),(0x6e60eeccfd9885e4d4e92f4,14,14),(0xfee574aa2ffd1edee5ee228,14,56),(0x5411002cd86d631984344274,14,59),(0x28aa3db7b877491fcf1d4bbc,14,61),(0xf49d15da1b001215e87bbb2,15,46),(0x24bda50f4c6a4731f8aab2d4,18,47),(0x36a1a7d57959c036935f1cf4,18,50),(0x22ed4c876108262f61110f22,18,52),(0x21f176d93e52f8a8eaa82ac0,18,59),(0xdfb87174570983c8d1d40d8,19,43),(0xfb5977db12bbbe99ab4539c,19,47),(0xce90b945860cbfec9bdfb4,19,50),(0x4651b011226bb2435a35cb4,20,36),(0x2df21716ab129083d30e866,20,39),(0x65ed9d496b8df2916246950,20,48),(0x9a9206ffbb3e60875200e58,20,58),(0x20c732d4cfc2cf4fe2736d0,21,46),(0x2d55eca7bc28f118f79c3c24,22,52),(0x9736bd31e4c87cb0e9dc8c6,23,48),(0x18dcad46ed8fe6fc4d2d5a4,24,25),(0x2a52c10b5c2711a73723392,24,39),(0x70f6388a4e9de5f6a260f8c,24,48),(0x2c3b24686a86389fa305f842,25,51),(0x12fe10ad8c5681b1bada7fc4,26,43),(0x2413132c07ec9608ebc6027e,27,47),(0x12fbc57d82a699850b397aac,29,36),(0xe7baef1d82d98835bf3ec4,29,38),(0x40b75caecd5bba2d15972e4,29,39),(0x17e5201f0ed2e7630c43bcea,29,47),(0x1d9687a21fd7fb1c233d1066,29,48),(0x35bf4055a5cba4ad46d1c9b6,29,52),(0x5c040d8a7334f60c72c07bd6,29,60),(0xd66bbc0bb1c154366ac8402,31,46),(0x1a9225248d93788a872c5d8e,31,52),(0x145a0136628c496d000f62de,31,59),(0x14daf24593007e82f7547370,32,36),(0x40a95e7be0c24005015e6d68,32,46),(0x3f7f2192a844e3bca96bdc22,32,60),(0xeaed47a411d7a85e323a17e0,33,36),(0x49a08f5aa0de47e086bcb5f4,33,46),(0x1c9f628de0cbb540b1ee0e44,33,47),(0xfa83d4f2a1b0e9901e2212e,33,59),(0x292041321d26930bee609428,36,38),(0x46df0f0d38c7239bc55354f,38,46),(0x208393537c352a7091677dd,38,48),(0x726425d4c24427b65df5259,38,59),(0x4a16bccd09f9aba39b2137b,38,60),(0x8b18e104a67d8a1b5fc6ac7,38,61),(0x4813b95b86820f4ea70c2a5,39,47),(0x5eee67d4f7aace606085f64,39,52),(0x5bf7ef56e6d5280ff9dfa20,39,57),(0x521d7e1df337158219e0cbd,39,58),(0x68819be18ab40524eacbb6e,40,46),(0x26eb38798bfd86f855d84b0,40,48),(0x4c3a2f54ca4add83004b2e1,40,49),(0x63d3a36a0d82e5a506819b4,40,52),(0x53549b4ebf212711b50f22,40,54),(0x8351549dfbf0e7df4b65fb,40,59),(0x4dcef5aa7d84a718088c12d,41,47),(0x21e015ebec78ad40175ea39,41,48),(0x1348bc3b89b06e88efc89f0,41,51),(0x1c3a194cd3dc42711ebd527,41,60),(0x5d2218664b063a4b0c2e807,42,52),(0x476f984cf4b9249426a4e1,42,58),(0xfd319a4f9e52170db2d6593,45,45),(0x162c913771ec0c0cc4709dd8,51,58),(0x2e559ea32bca2292d9fd779f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8253

namespace W113Vega13.C00.N8254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x405cf9c79e6979a04be8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x1809d747cdbcff5eb5b46,0x110101020011,[.raw 2 0x35ddff5 25 0xa3c0a3b05390534052f0a2b28240e1d0419020d2d15013202]⟩,⟨2,0x34c152192af7ace3004aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17d305f5092eea3a04610,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x295cb034e3de558fb8f08,0x1001010121100,[.raw 2 0x1f7775f 25 0x132020a3c0a3b05390534052f0a2b28240e1d0419020d2d15]⟩,⟨2,0x324623eead18eac020620,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0139013706012d02]⟩,⟨2,0x147f40a20a2350ad262a0,0x101101210001,[.raw 2 0x375ddfd 31 0x2d3605342d330a2f052d502b022a0220101d06180e1708130812781b013c02]⟩,⟨2,0x1f779443d6592898e09b0,0x121101010001,[.raw 2 0x375ddfd 27 0xa3719360a340a331e2f0a2e0420181d0e18061602114b17013c02]⟩,⟨2,0x2659cd5f90a9f56a16e64,0x110012000111,[.raw 2 0x35f7fd5 27 0x53c053b0f3a143905380f351934052b0a240419060d3717013002]⟩,⟨2,0x528459f593357e4f6d70,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013202]⟩,⟨2,0x6bfaac07e8563d8959b8,0x1001010111002,[.raw 2 0x1f7757f 10 0x13c0137012d06013902]⟩,⟨2,0xb7a175d75f78a443f65a,0x1020010101110,[.raw 2 0x1ff7757 27 0x13c020a3719360a340a331e2f0a2e0420181d0e18061602114b17]⟩,⟨2,0xa430534d9b3834a186f2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa5d299b6b45e95d73d5e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8254.length) := [(0x187cbaa696231666b1126,2,39),(0x3ea79ef8ba618bda48e7c,12,14),(0x5592c448272ae4c288cdc,12,19),(0x294b3c45213a0b2e19ca,12,39),(0x81f30516c4e3cf5b9a10,14,53),(0x4b36dace620f10795007a,16,60),(0x8e97fb32d362ba072b10,17,43),(0x110967479e7896a63eb80,17,46),(0x3754a48b14573500fa468,18,43),(0xae0cca29b3e8956944b2a,18,59),(0x2211085b8a2067a5a5976,19,43),(0x3e260312d7d501cea0464,19,47),(0x369f7d549e72c12c3c7ca,19,52),(0x67ce5a7b84ef04a37cb0,19,59),(0x17039864dc77f6fbc94d8,20,54),(0x32b2a541c381312c74f9a,20,59),(0xcf593f7bc46fa864fb20,21,54),(0x2996384dedd9c2121c228,22,43),(0x2fad82c7092816a18183e,22,52),(0x1271944a5286619090740,22,54),(0xd3c492476e4172666f72,22,58),(0x2c380ca373db7bdc4fb58,22,59),(0x2dc34ede54dc8d2cc865a,22,60),(0x317bf1b7fc79a93b1502,23,54),(0x2c8b067093feacbb471e8,23,60),(0xb11dd30e2b4897e65795c,24,36),(0x6b5c5de4a42e1b28004c,24,39),(0x513890af783cedacbd484,24,46),(0x70c17bc9ce18242b6fbe6,24,54),(0x24e2ca9365feaec38f160,24,55),(0x273e06f6396798145ec54,25,45),(0x7c318c3693f298c1f662,25,52),(0x7356a15c734ba9bf0376,25,60),(0x6ebc7f28c1eb314cea92c,26,43),(0xd3bb2673a4bf2f4022ae,26,60),(0x121c9fad164411135d474,29,29),(0x4d8bba6d6d51e2a52f4c,29,46),(0x41c99b927a9848813adfc,29,48),(0x12ccf8abb84702f007a5a,29,51),(0x41a89d60bac2373a43d42,29,54),(0x4cbf4fc4dcfae59e4246,29,58),(0x9755a245414b192dec034,29,59),(0x1a2e3d753b92ddecd004d8,32,36),(0x6e684a9fd67af970b32aa,32,46),(0x31ce6ff4f7126f09c60b6,33,46),(0x74dce93b62dc1e8732c98,33,56),(0xd6e221a4dca8c9b1c0758,36,49),(0x1df604541de12517c2cc,38,51),(0x1806c904b22d14e3a42e,38,55),(0x3afdd2d8b46b03da2b2,39,47),(0x3c4612536390bbd978fe,39,48),(0x12c26d683428b1051ab68,39,57),(0x924d40e4b25c9ca3b03f,40,48),(0x14faf5dd43176b1c6bf7,40,59),(0x27e2476c66e73af799b9,41,51),(0xa84bfc1878d33ac0096,41,60),(0x3791c122dd226b33dc9d8,43,46),(0x57c6dc6ead8056cd60539,43,51),(0x4c9b569664029466a8ee,44,47),(0x9cdc25d7d5232f7f35223,44,52),(0x4ff62e32b4dcccb183b10,45,49),(0x4fe8ccb309f47c7f273d7,45,50),(0x4c43d6ef33582e28989d,45,51),(0x2c95554cc44624d0b37a,45,52),(0xace22a32e95849e9055d,45,58),(0x2b56fd44a9250c47d1c41,47,53),(0x20514e9dcb9dedcd84b16,47,55),(0x4517cfe106b6992caa9d4,47,59),(0x3dfe6c91b2c28dfe26f39,48,49),(0x21dff14d57922bf19432b,49,54),(0x30e630192b19d843135bd,50,55),(0x919d89f59b4326ac6ae36,51,51),(0x1024196cf204a9fd40c42,51,58),(0x16518f2d9ce0999307370c,52,53),(0xc2c0ddf8463d73e01270a,52,55),(0xbc9de35db1393d936bc5e,53,60),(0x100c1e85dd5d9221bef1f,54,54),(0xebc13c0a9f762488ea77,56,59)]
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
theorem conclusion : AffineWireTree.Solves t8254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8254

namespace W113Vega13.C00.N8257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,32862,0x110201010001,[.raw 2 0x35fddfd 12 0x13c02013b01380133020308]⟩,⟨2,2751,0x110101010002,[.raw 2 0x35dddff 14 0x13c02013b01350133020c02030a]⟩,⟨2,0x1d069,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,18491,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e972,0x1001210101110,[.raw 2 0x1f77757 12 0x13b01380133020308013c02]⟩,⟨2,79563,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,25530,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,23823,0x1001010121100,[.raw 2 0x1f7775f 10 0x13202013c0138013306]⟩,⟨2,11784,0x1001210101100,[.raw 2 0x1f7775f 12 0x13b020304013c0138013306]⟩,⟨2,64988,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1b439,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0201380133013206]⟩,⟨2,0x28056,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,1097,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201380134013306]⟩,⟨2,74459,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,42412,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,1782,0x1110010001112,[.raw 2 0x15f7f57 31 0x135020c040a3d233c1e3b0f370534373305300f2e14240618021702163c19]⟩,⟨2,0x18942,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8257.length) := [(1173,0,0),(2730,0,1),(2974,0,2),(2486,0,3),(2066,0,4),(2422,0,5),(2514,0,6),(3188,0,7),(2664,0,8),(2916,0,9),(2730,0,10),(2696,0,11),(2583,0,12),(1044,1,1),(2140,1,2),(1660,1,3),(2548,1,4),(2716,1,5),(3492,1,6),(2040,1,7),(3074,1,8),(2804,1,9),(2888,1,10),(2596,1,11),(2849,1,12),(0x6db87,1,56),(0x2bc334,1,58),(867,2,2),(1824,2,3),(2832,2,4),(2672,2,5),(3858,2,6),(1558,2,7),(3160,2,8),(2526,2,9),(3216,2,10),(2732,2,11),(2853,2,12),(587,3,3),(1984,3,4),(2204,3,5),(3044,3,6),(2844,3,7),(2642,3,8),(3882,3,9),(3568,3,10),(3090,3,11),(2669,3,12),(0x9549d,3,46),(0x11fdd9,3,49),(0x45f3f,3,56),(690,4,4),(2038,4,5),(2422,4,6),(3800,4,7),(2654,4,8),(3536,4,9),(3172,4,10),(2936,4,11),(2447,4,12),(729,5,5),(3002,5,6),(3230,5,7),(3293,5,8),(2815,5,9),(3180,5,10),(3140,5,11),(1903,5,12),(1165,6,6),(3034,6,7),(2648,6,8),(2042,6,9),(1624,6,10),(2160,6,11),(2851,6,12),(625,7,7),(2459,7,8),(2537,7,9),(2922,7,10),(2726,7,11),(2979,7,12),(1210,8,8),(2397,8,9),(2030,8,10),(2236,8,11),(3218,8,12),(1060,9,9),(2422,9,10),(2578,9,11),(2372,9,12),(910,10,10),(2340,10,11),(2717,10,12),(1185,11,11),(2823,11,12),(1029,12,12),(35790,12,39),(0x5019f6,12,43),(0x6a875,12,44),(0x1f038a,12,49),(0xbdd4d,12,51),(0xbf099,12,53),(0x38b46,12,56),(0x1ababd,12,61),(0x479f5,13,46),(0x47a46,13,51),(39845,14,55),(0x879c3,14,56),(1647,20,39),(65940,24,39),(0x4c63a,25,50),(5098,29,29),(3891,29,39),(0xd92ec,32,46),(85711,32,51),(0x3806a,32,55),(0x19402,32,61),(0x7ef85,33,36),(69424,33,54),(28156,33,56),(19496,35,46),(0x1874e2,35,59),(0x159039,35,61),(0x174eed,36,46),(0x11f975,36,49),(0x2c3962,36,50),(1313,39,50),(1956,39,61),(0x8130b,43,46),(0x2fa81,43,49),(0x2dd0b,43,61),(0x14fdea,46,53),(0x997aa,46,58),(0x12bc8f,46,60),(0x4c184,47,61),(0x1f784,48,54),(7539,48,61),(0x5f950,49,51),(22078,49,53),(0x4982f,49,55),(0x25bd1,49,59),(0x40867,50,53),(0xbe00b,51,52),(68113,51,56),(0x2326e,51,58),(0x2b2c2,52,53),(41288,52,55),(0x60e9c,52,61),(0x7e3cd,53,56),(64096,53,58),(0x6319c,53,59),(0x99cf7,54,61),(37209,55,56),(0x4ecc0,55,58),(0x11673e,56,57),(0x11fe88,56,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1343,![1,-2,-1,-1,-1,2,-1,2,1,-3,1,-4,0]),(172,![12,-17,-13,-6,-7,18,-7,20,10,-29,6,-40,0]),(1865,![1,-12,-7,25,17,12,-40,14,-31,17,-2,1,0]),(63,![14,25,-8,40,27,2,10,-23,-1,-33,5,-3,0]),(796,![1,-40,-23,8,-5,7,-3,32,6,-7,8,-34,-19]),(1713,![1,10,20,35,17,24,-40,13,-27,-5,-28,-13,8]),(0x196a9,![1,0,0,3,3,-2,1,-2,3,-4,-1,1,-3]),(380,![9,3,2,31,29,-17,6,-18,32,-40,-10,7,-33]),(54,![13,-21,-26,-2,28,31,9,-40,-9,-1,0,-6,20])]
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
theorem conclusion : AffineWireTree.Solves t8257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8257

namespace W113Vega13.C00.N8259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x214e7652bb70d847bca5d98,0x110201010001,[.raw 2 0x35fddfd 12 0x13c02013b01380133020308]⟩,⟨2,0x829f313735f99e7d5b6118,0x110201010011,[.raw 2 0x35fddf5 12 0x13c0138013306013b020304]⟩,⟨2,0xb9ffdd527d283475771170,0x1110101010002,[.raw 2 0x15dddff 12 0x12f02013b01350133020308]⟩,⟨2,0x26480fde7d7686ff1a9bb40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x79050239a924cc065bcbd8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xac10ffa11889a5b1f27a90,0x110101211000,[.raw 2 0x35ddd7f 35 0x283e053d283c19382d332d310a2e02271e241e230c2002105019013b01350133020c08]⟩,⟨2,0x11f74d0f5d0d2e713ed4820,0x100101011002,[.raw 2 0x37ddd7f 19 0x13e02053d0539052d041602150214020d0f0f]⟩,⟨2,0xaf52018e44a3af3905ad40,0x1100101011002,[.raw 2 0x17ddd7f 23 0x13e020c04053d05350a340a33052d021d021606140f11]⟩,⟨2,0x64d69bc342e481afe513c8,0x100201011001,[.raw 2 0x37fdd7d 19 0x13e020a3d053b0a24021d04150a14040d190f]⟩,⟨2,0x1348cc588fd46efaf5ca000,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2e027c24f8ad0d838aa9a0,0x1001210101100,[.raw 2 0x1f7775f 12 0x13b020304013c0138013306]⟩,⟨2,0x17a4bba40a01a2470ee4178,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x1872f1797f38ee1fcea138,0x11210100110,[.raw 2 0x3d777d7 21 0x53d0a3c0a3a0535052d021d08140f0f013e020c04]⟩,⟨2,0x10a184f81eed35233b6300,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x134c7bc811150c18cec65e0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x151c3f6cfa0b1f3d91890,0x1210010001111,[.raw 2 0x1df7f55 41 0x135020c0401e13e09973d01fa3703c23601fa3301e13103c23001282627012601be1d01be190b9119]⟩,⟨2,0x643a0ec67cba6ae9002d88,0x1010101112,[.raw 2 0x3f77757 12 0x13b01350133020308012f02]⟩,⟨2,0xeebf2dffd122f7eb0b4128,0x1001010121100,[.raw 2 0x1f7775f 10 0x13202013c0138013306]⟩,⟨2,0xf98af6705d228dce23ad30,0x1001010121110,[.raw 2 0x1f77757 10 0x1380133013206013c02]⟩,⟨2,0x8430453ce019a51e4585f0,0x1001010210011,[.raw 2 0x1f77df5 31 0x1380133012d060a3e0f3405330f301e2e01270a240a230421042004153217]⟩,⟨2,0x11c0b66f521af241d458a8,0x1010211011,[.raw 2 0x3f77d75 22 0x13e013b01380135023301310c013a012f012e020c08]⟩,⟨2,0x16b09cf701a4a9e0bb55db0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x21d9c50ed731e195b34f58,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380134013306013002]⟩,⟨2,0x2374e68b67110fd2881f80,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x19cc609171ab73a0f8f0dc8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8259.length) := [(0x208b71cc0cbb74486692a70,13,22),(0xcf66269981de718868e660,13,29),(0xffc7ac3138c1fbb03c8150,14,14),(0xff2a88c4c81b4463ed472,14,39),(0x450fa43761cb54baaf8a6d0,15,62),(0x1771f972fe665929145fe10,16,33),(0x65cd03b8d090f2d2b4aa8a0,16,50),(0xf3db12f2013514ab4a3740,17,25),(0x19bb9d9c9fe2ffbbf118878,17,56),(0x138c6c0f676719147118c30,18,49),(0x1ab70e9a81153c357069620,18,61),(0x61c751370140f28322f560,19,33),(0x11df36053238d253cb8e020,20,32),(0xbffaf2b9de3766d91d56d8,21,58),(0x73ec7e3147fb632859b1c0,22,32),(0x5422bb8da100dd6cb04450,22,49),(0x23aa0e0ba12cb7da478f140,22,50),(0x54bffef7576d6f4b30c4d00,22,52),(0x434cf6aaae9d0eb269aa260,22,56),(0xc6cce43f3be30f7ca54e40,22,61),(0x51dc96a03c61feb28724e0,23,61),(0x2276c1aed314463a337e3c0,24,25),(0x97678f7f3366c5e1fbc7f8,24,39),(0x69805c3990920217fa7240,25,29),(0x2f59b7589e015ce49ac0580,25,50),(0x5a441f64087f9c42dd99050,25,51),(0xa90364baa555c4982d7ca0,25,61),(0x4eda5809c817b97b8174b78,26,43),(0x12b2cbe2f94b2fc006adbe8,26,50),(0x6036e467b5603b615f57e0,26,62),(0x8354bc428bfc5301b82cd0,29,29),(0x926dd8a9acdbb7fc68c29a,29,39),(0xe7bc2bdea176afc30c61f8,29,47),(0x5e479ad16667e2f39a94600,29,62),(0xf42b84f15f559795808900,30,46),(0x1f88632a922e8a6caadabf0,32,36),(0xcd202adfae832266c1976e8,32,46),(0x4dc24c26a600fe2816fe8d8,32,51),(0x35c3ad8a6643ac06f3b0c8,32,58),(0x433de0435e9a84e3ba05850,32,59),(0x33f61ac70ce9e413a53668,33,39),(0x1246a2fb4860228b9130550,33,57),(0xb0502d1b84fbaf7925bc710,33,62),(0xabff94de4f9315341a1fd0,36,38),(0x2a8095009e0436013b3250,38,46),(0x4cf947d1ba6055f3e71274,38,51),(0xdb20bc625d82c326164b0,38,59),(0x13c493f70a400dec1baa434,38,62),(0x71e76fbf00702b8dc7eaf,39,47),(0x71d2e6f1075c4511876d3e,39,49),(0x3ebdcfff23f6d9f87af400,39,50),(0x9694a6b1c4b1fe64a4cddf,39,52),(0x13de9ac361be96bb794fcc2,39,56),(0x8da02249d3a46e45c9c5dc,39,58),(0xe09aae4a19705915fca6e,39,61),(0x4d77835a362e106a50cfa4,40,49),(0x4690b8c6ad3d6096cd98ac,40,62),(0xfe2e82bb27c46ebf05e08,41,48),(0x50e356852f3a38436959c,41,51),(0x32e707931af5c2cd9db98,41,62),(0x15433858551eb5066fc148,42,49),(0x5be3474e79768add3ebf20,42,58),(0x39d2a4eb1d68751f178ea8,42,60),(0x4286a7b782cfd760424eabc,49,59),(0x2881f389fb5d722ca47cfec,53,53),(0x64a20785d05632c3843d7e0,54,54),(0x1aa73164ac79e11716d9508,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8259

namespace W113Vega13.C00.N8260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x33b5b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,60506,0x1001210101110,[.raw 2 0x1f77757 12 0x13b01380133020308013c02]⟩,⟨2,30504,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x28d5b,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,10193,0x110201010001,[.raw 2 0x35fddfd 12 0x13c02013b01380133020308]⟩,⟨2,0x1d681,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,12599,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0201380133013206]⟩,⟨2,0x24626,0x120101010001,[.raw 2 0x37dddfd 8 0x13c02013e020304]⟩,⟨2,6307,0x1001010121100,[.raw 2 0x1f7775f 10 0x13202013c0138013306]⟩,⟨2,77258,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,58914,0x1012010100110,[.raw 2 0x1df77d7 6 0x13e02013702]⟩,⟨2,45401,0x1010210100110,[.raw 2 0x1df77d7 8 0x13e022404013702]⟩,⟨2,49776,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8260.length) := [(2610,0,0),(4463,0,1),(5075,0,2),(5050,0,3),(4978,0,4),(5379,0,5),(4801,0,6),(5601,0,7),(4983,0,8),(4814,0,9),(4910,0,10),(4682,0,11),(4973,0,12),(1831,1,1),(4850,1,2),(5077,1,3),(5161,1,4),(4508,1,5),(4600,1,6),(4642,1,7),(5566,1,8),(5893,1,9),(5735,1,10),(6121,1,11),(4028,1,12),(0x4ea7f,1,52),(2517,2,2),(5059,2,3),(5389,2,4),(4898,2,5),(4794,2,6),(4788,2,7),(5124,2,8),(5211,2,9),(4975,2,10),(5415,2,11),(4908,2,12),(2534,3,3),(5056,3,4),(5069,3,5),(5065,3,6),(5041,3,7),(5073,3,8),(5032,3,9),(5054,3,10),(5060,3,11),(5031,3,12),(19100,3,48),(0x18cb85,3,49),(0x6ace4,3,53),(0x34e81,3,56),(2482,4,4),(4803,4,5),(4785,4,6),(5407,4,7),(4599,4,8),(5966,4,9),(4582,4,10),(5422,4,11),(5665,4,12),(2829,5,5),(4968,5,6),(5850,5,7),(5048,5,8),(4245,5,9),(4859,5,10),(4239,5,11),(4874,5,12),(2699,6,6),(4860,6,7),(5530,6,8),(4939,6,9),(5883,6,10),(5049,6,11),(4326,6,12),(2601,7,7),(5370,7,8),(3409,7,9),(5019,7,10),(4215,7,11),(4548,7,12),(2415,8,8),(5305,8,9),(5001,8,10),(4765,8,11),(5494,8,12),(2836,9,9),(5404,9,10),(6444,9,11),(4989,9,12),(2682,10,10),(4862,10,11),(5339,10,12),(3142,11,11),(5777,11,12),(0x3ab5b5,12,12),(0xd9457,12,43),(0x84708,12,48),(0x33491d,12,50),(11778,12,52),(0xcf25d,12,53),(0x1efc59,12,54),(0x144fe0,12,56),(0x274c6f,12,58),(8347,13,51),(140,14,39),(49324,16,48),(2679,22,39),(55964,22,58),(0x1c3e4,22,61),(28416,24,25),(47078,24,39),(28479,24,54),(0x2c2d1,25,50),(3440,26,54),(5165,29,58),(41024,29,61),(0x20b98,32,55),(7367,33,39),(0x38c5f,33,54),(14723,33,56),(41461,35,55),(0xd92d8,35,59),(0x41ecb,36,48),(0x37fb9a,36,50),(0x62d24,36,52),(57565,36,60),(0x132e72,36,61),(12519,39,50),(22932,39,53),(19001,39,58),(8885,40,48),(0x477bf,43,46),(0x1c0949,43,48),(0x364bd,43,49),(0x7d69d,45,49),(0x6e31b,46,49),(0x110f5a,46,50),(0xf65be,46,52),(34273,46,53),(0x1e82e,46,56),(0xd568d,46,61),(0x8206d,47,48),(0x205fd,48,49),(1013,48,52),(0x65026,48,54),(0x77845,48,56),(32059,49,51),(0x8fb0a,49,59),(0x141cc0,50,51),(0xe45b5,50,53),(0x81de4,51,52),(62333,51,54),(0x490f9,51,58),(0xe9113,51,61),(0x26f47,52,55),(0xb6df0,53,53),(0x53e44,53,59),(91907,54,58),(0x29ce0,56,56),(0x24413c,56,57),(0x5a4a4,56,62),(0x9ba5f,58,59),(0x453b6,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(714,![14,-18,-7,0,-11,27,2,30,1,-39,-5,-40,-7]),(1638,![12,-10,10,0,26,8,-40,7,-13,-2,-38,12,14]),(852,![11,31,-1,0,29,8,1,-38,13,-40,5,0,-4]),(216,![6,40,7,0,-10,2,18,10,-18,6,-16,-15,34])]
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
theorem conclusion : AffineWireTree.Solves t8260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8260

namespace W113Vega13.C00.N8261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1662288c3006c8aa262a,0x2001010101110,[.raw 2 0x3f77757 6 0x13c02012f02]⟩,⟨2,0x1809b4bd5a581686a6,0x1002010101110,[.raw 2 0x1ff7757 27 0x13c020a3719360a340a331e2f0a2e0420181d0e18061602114b17]⟩,⟨2,0x26a4e6935ab27d03be18,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x2e4d6de6f6dcada89b8,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205390a3305300a2e01270a2414230821021e02102315]⟩,⟨2,0xe104905fe823ab6a5b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x556c632472f04ceffe6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x269360930766d470b14a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1697d0985278c6e205ee,0x110121010001,[.raw 2 0x35dddfd 27 0xa370f3628341e31142b7824041f0e1d08190618080d4117013c02]⟩,⟨2,0xc4830f80b54347b35b0,0x112101010001,[.raw 2 0x35dddfd 27 0xa3719360a340a331e2f0a2e0420181d0e18061602114b17013c02]⟩,⟨2,0x149089445f2c46c2d2c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201380134013306]⟩,⟨2,0xf677e568666594fedee,0x110101201110,[.raw 2 0x35ddf57 25 0x5390a3305300a2e01270a2414230821021e02102315012d02]⟩,⟨2,0x1ca3fa25c3521362eea,0x1000210101110,[.raw 2 0x1ff7757 29 0x13c0224040a3719360a340a331e2f0a2e0420181d0e18061602114b17]⟩,⟨2,0xa755aa149690583980e,0x1012101110,[.raw 2 0x3f77757 8 0x13a020304012f02]⟩,⟨2,0x92f6669e3b465be51e0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x26050fb7331bbfdf34,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x3b5b033978b0f3ce42a,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x5d8f5d1115b6cfbfba0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x72c3cbedcb5a175d934,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380134013306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8261.length) := [(0x5bb850bddbbb45e5339c,13,47),(0x51f82229553a377a01dc,13,48),(0x46de0f1f64f3391cba8,13,59),(0x370f917febe9165caede,14,56),(0xb732d20ec60fc4389fe,14,60),(0x49052eb22cf9515c24ce,15,46),(0x1626600806bfcf286ea2,17,47),(0x1913989b73f04d9f56d4,18,43),(0x4d3dc614b410a581a9aa,18,49),(0x130dd23056b9751ad828,18,50),(0x5257b1a366bc195904e4,18,52),(0x11b5a5756446657d8bfa,19,47),(0x43d9886e492857928f42,20,54),(0x27fe7eaf3b668213c18,22,36),(0xc16cafc0ff13453560,22,49),(0xdfa889c6184c2d7f124,22,52),(0x3403b0e41a3b1303298,22,53),(0x5ee83805ca8031438c2,23,49),(0x156c38177536cfb704ef8,24,36),(0x7995080b9a5cd607a0b8,24,46),(0x1b9bae613f20e7e88dda,24,48),(0x154075844a0763b8cb4a,24,51),(0x2ffddecffd14c22472cc,25,46),(0x6658e7872adc2af1b80,25,48),(0x2154b492f6207e49f348,25,51),(0x22009acee67fa1f2e732,25,59),(0x79b1d3744f7f7d042ee,26,48),(0x1002dd65accfb75b4230,29,29),(0x3b3490135d14e6e248,29,36),(0x510469a7cf17179291a,29,39),(0x4ef9a4f731b0149a4cc0,29,43),(0x41511e47a5702946fe88,29,47),(0x222ecb459e509415bd2a,29,48),(0x16fd137783af0ea66b04,29,54),(0x1af35426e7bc1472804e,29,58),(0x46a67360ad40af1fec4,29,59),(0x9f66e0dfeb48547040a,31,46),(0x5e95962586df6d9386e4,32,36),(0x1fd28703738e3183de8e,32,46),(0x7215026963321adc5990,33,36),(0x67a50366612c201ac29a,33,47),(0x8924048a702af34806,33,48),(0x64ef3d2b6041070810a,33,53),(0xc1b50ee6182cea13a92,33,55),(0x1876d22865733247f664,36,38),(0x865c99c26c2ec58b65b,38,46),(0x603fd1415bc129cb16c,38,51),(0x89c16288c9bf9353923,38,60),(0x7a22e5ce4b27b53530e,39,52),(0x23a74a59d533710b570,39,57),(0x75c6aceeffad1e10c8f,40,48),(0x2041f7c66edf8b32d3,40,49),(0x23e1e4fdf214fad6949,40,52),(0xdac10824ab61629bff,41,48),(0xcc2d40ac978ae110ca3,43,43),(0xb34567fb1990a2cc6697,43,47),(0xa9050b132b6bfab4ef39,43,51),(0x5908469f2c76db79994f,43,55),(0x7f4cd15feed9e70810df,44,52),(0xac271610cc035e2b3685,45,45),(0x4637f281f8011a47a8f,45,49),(0xebf4cbc62723ef0809,45,51),(0x1d5538c69f76c8792a52,46,49),(0x260348d14816057a7771,47,55),(0x1bad806f4e06cdc4f4a2,47,58),(0xe67a2832616fcc9fe7b,48,49),(0x19844b03f06b4901e43d,49,54),(0xf31e07c87e17db36bb56,50,60),(0x2fc94fc95a66a05348d2,51,59),(0x26765ce8d796b63ee854,52,53),(0x891e0789068b943c0795,52,54),(0x4376486bbd2b1677c9ed,53,53),(0x1abac74dc7e3a1fe23b5,55,55),(0x34ec17aae2df5e0eb92,56,60)]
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
theorem conclusion : AffineWireTree.Solves t8261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8261

namespace W113Vega13.C00.N8264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,6294,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1390205340a240221041b021902100f0d]⟩,⟨2,0x2546a,0x2001010111000,[.raw 2 0x3f7757f 6 0x13902013a02]⟩,⟨2,18386,0x1001010121000,[.raw 2 0x1f7777f 12 0x13902013b01380133020208]⟩,⟨2,0x37430,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201380133013206]⟩,⟨2,65529,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0138013306013202]⟩,⟨2,77652,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x30f96,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19e3c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201380134013306]⟩,⟨2,66245,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,38208,0x1001010121110,[.raw 2 0x1f77757 10 0x1380133013206013b02]⟩,⟨2,18801,0x110121000111,[.raw 2 0x35ddfd5 17 0x5340a240221041b021902100f0d013902]⟩,⟨2,23210,0x1210101000111,[.raw 2 0x1dddfd5 10 0x13a020139012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8264.length) := [(6236,0,0),(14846,0,1),(13234,0,2),(13681,0,3),(13655,0,4),(13839,0,5),(14129,0,6),(13932,0,7),(15009,0,8),(14034,0,9),(13554,0,10),(13429,0,11),(13777,0,12),(6379,1,1),(14034,1,2),(13697,1,3),(13881,1,4),(13481,1,5),(13371,1,6),(13496,1,7),(12583,1,8),(13842,1,9),(14060,1,10),(14167,1,11),(13715,1,12),(0x18d93c,1,46),(0x1916e5,1,53),(0x33e42b,1,55),(7512,2,2),(13089,2,3),(13859,2,4),(13784,2,5),(13323,2,6),(13777,2,7),(14156,2,8),(14322,2,9),(12248,2,10),(14337,2,11),(13716,2,12),(0x3f41b,2,39),(0x2cace,2,53),(7007,3,3),(13718,3,4),(13707,3,5),(14006,3,6),(13654,3,7),(13740,3,8),(13656,3,9),(14453,3,10),(13566,3,11),(13743,3,12),(6837,4,4),(13782,4,5),(13672,4,6),(13827,4,7),(13814,4,8),(13811,4,9),(13591,4,10),(13702,4,11),(13840,4,12),(0x10ebb8,4,46),(6817,5,5),(13656,5,6),(13602,5,7),(13478,5,8),(14031,5,9),(13900,5,10),(13980,5,11),(13756,5,12),(6934,6,6),(13655,6,7),(13331,6,8),(13564,6,9),(14479,6,10),(13678,6,11),(13752,6,12),(6781,7,7),(13453,7,8),(13987,7,9),(13887,7,10),(13959,7,11),(13700,7,12),(6198,8,8),(13775,8,9),(14124,8,10),(14251,8,11),(13716,8,12),(6582,9,9),(12992,9,10),(13526,9,11),(13721,9,12),(7515,10,10),(12865,10,11),(13746,10,12),(0x20a860,10,46),(0x12ba87,10,51),(0x19fd6e,10,54),(0x213415,10,58),(6844,11,11),(13748,11,12),(6851,12,12),(20899,12,39),(0x16dd4c,12,48),(0x2ee4bd,12,56),(39021,13,58),(0x1eb1b,14,36),(0x323fa,15,46),(0x3e2df,15,51),(0x27bad,15,57),(70487,16,57),(0x550dd,17,51),(0x554d1,17,57),(0x26036,17,58),(0x96196,18,57),(25682,19,32),(57445,19,33),(0x23053,19,57),(80856,19,58),(0x63cb6,20,36),(1973,20,39),(0x631ae,20,51),(0x37a42,20,52),(0x36fab,20,54),(0x4fab8,20,57),(0x865db,22,43),(0x501b0,22,52),(0x6a373,22,56),(0x321d2,23,57),(4884,24,39),(0x5a751,24,46),(49094,24,51),(0x5bae5,24,57),(0x9cbbd,26,51),(0x85893,26,57),(0x844e8,26,58),(0x2d08b,28,51),(0x38d79,28,58),(0xb5d14,29,36),(45026,29,46),(0x24915,29,47),(21970,29,48),(95784,29,51),(12910,29,58),(0x125db1,32,36),(3503,32,39),(0x35a5e,32,46),(19546,32,54),(0xb2c79,32,55),(0x1bd14,32,58),(0xda040,33,36),(0x4669c,33,51),(0x1469db,33,57),(0xaa9a9,33,58),(79917,34,48),(59052,36,39),(0x24378e,36,46),(0x3ed095,36,50),(0x105aaf,36,56),(0x5d459,43,46),(36441,43,53),(19533,43,55),(0xdcf80,45,48),(0xc027a,46,48),(0x7dbd4,46,51),(0x168099,52,55),(0x252cf,53,53),(0xb5384,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1708,![3,-1,-38,17,-3,-1,15,-1,-2,-12,40,-16,0]),(1881,![20,3,10,8,-2,14,-1,14,-1,-40,-15,-21,0]),(1888,![37,-33,9,0,2,-8,-12,-8,-40,2,13,13,0])]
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
theorem conclusion : AffineWireTree.Solves t8264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8264

namespace W113Vega13.C00.N8265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x52092050974b2ab2910df9e,0x2001010111000,[.raw 2 0x3f7757f 6 0x13902013a02]⟩,⟨2,0x77d761d8b883671a620f5a6,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1390205340a240221041b021902100f0d]⟩,⟨2,0x5b80765778e34d1d87bf804,0x1002010101110,[.raw 2 0x1ff7757 27 0x13b020a3719360a340a331e2f0a2e0420181d0e18061602114b17]⟩,⟨2,0x45ca498493dae4afc649da2,0x2001010101110,[.raw 2 0x3f77757 6 0x13b02012f02]⟩,⟨2,0x729c6d412774efed80a6f42,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2c28ebcb1729b724420b80a,0x201010101110,[.raw 2 0x3f77757 10 0x13b012c012b06012f02]⟩,⟨2,0xb5ed989f3a5b334e53fca4e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x554eb9dbb152c68652a9eca,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3a23330a30232e03271e2432231821081e04106915]⟩,⟨2,0x3467951be619d847e643c9e,0x112101010001,[.raw 2 0x35dddfd 27 0xa3719360a340a331e2f0a2e0420181d0e18061602114b17013b02]⟩,⟨2,0x1ead6ea4aadb23d8d13040c,0x1210101010001,[.raw 2 0x1ddddfd 10 0x12f02013b012c012b06]⟩,⟨2,0x7fccf14ee7ed1a94d6cec56,0x110101210001,[.raw 2 0x35dddfd 38 0x2c534058a3302c52f05bc2e02f72d022a1c290f28058a2401aa2101962014190af819013b02]⟩,⟨2,0x66b0df4ecd8b6c5a5e2d37a,0x110121010001,[.raw 2 0x35dddfd 29 0x1be39028934032803ae240a211e1f7e1d28191418280f02d415013b02]⟩,⟨2,0x5eea1adc93a4a52afea4c44,0x1000210101110,[.raw 2 0x1ff7757 29 0x13b0224040a3719360a340a331e2f0a2e0420181d0e18061602114b17]⟩,⟨2,0xeb6218b78e3523654800e8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201380134013306]⟩,⟨2,0x1af89ee0b437c5e0102416e,0x110101200111,[.raw 2 0x35ddfd5 23 0x53a05340f334b2e032a0a241c211a1902105513013902]⟩,⟨2,0x373cbd68b448d0ed3b12efe,0x112101000111,[.raw 2 0x35ddfd5 23 0xa3b0a3a05370a340533052e061d021802140f13013902]⟩,⟨2,0x34ba35c8a4f871d27b33e42,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x3e05feea5d623e3fb5f6200,0x1010110201110,[.raw 2 0x1dd7f57 16 0x13b0224020a0601360133012b020c08]⟩,⟨2,0x459c260ca6e3486ab9e910,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xca8b9dddc4d63654f5b7fa,0x1021110001,[.raw 2 0x3f7d5fd 25 0x5390a3605340f33052d0a240220021f021904181415013802]⟩,⟨2,0x373dff43c6fb26dbd60e5bc,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380134013306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8265.length) := [(0xfb989b4cd699bf79be1638e,13,55),(0x32aa07171b0c715592ed6de2,13,58),(0x24043ef57170f2897c46eb0,14,14),(0x6cb79aa37749518b3f4658e,14,59),(0xf08198013f561ad60c2384,15,46),(0xf954c1882400cb80a75f036,16,58),(0xb0c912a2134ed9d41bbf824,18,33),(0x23ea1286ab69ca52ebe19514,18,47),(0xaedcb43aa8c1daebd7c2366,18,51),(0x19de5c0a8cdf73b3eed8e5e2,18,52),(0x98754129018ec96effb550,18,53),(0x11766228b43897615c65152c,18,57),(0x864b0a32e5cc1f5a40cfec0,19,24),(0xeb42b78c9f82189b02d2240,19,43),(0x3fcf9c25948b5943e8ed9a6,19,50),(0x2df993b56a513e797034cd7c,20,36),(0x1975338a85a853078992f50,20,39),(0x531bc4fce5d83df0de7b13c,20,48),(0xf0ef60f1bfb8cb7d3858f2,21,46),(0x2b96b45d7153315abeaa8ec,22,22),(0xb09095b2e9f69bb15ac210c,22,36),(0x1a9f3c45a1c5096b443b781e,22,52),(0xe427dd5719feedd1ed23a1c,22,53),(0x7a9989054658f0588670452,22,57),(0x1560e4f8ea6df300c7c28fc8,23,57),(0x281b4f26f3d94a30915b0f8,24,29),(0x16fb56c0254236c94145730,24,39),(0x3d4447a37babc6b4fd4852,24,42),(0x2029dbee11f3bf4bff29ca06,24,46),(0x16f4bb57456cb77b03b4199a,24,51),(0x39ffd88e64e289da16a5fa2,25,55),(0x138bc51a7c326a2f311c36c4,26,57),(0x6a90b7fbe1139d8539f1f54,27,36),(0x1063dffb3a47eec214b4596,27,46),(0x1888c0f52c8b296bf8a33bac,28,36),(0x203a38709577ebe0503879a8,28,46),(0x1bdacee3f6f272f3f9a6b47a,28,47),(0x12fbb87e149114f2e7c717c4,28,51),(0xe38180f654d07895c6de220,28,52),(0xdaa839554a40a2bff690f4c,29,29),(0x10784b0d00e77c71e9f4832,29,39),(0xa45589d4d92dce96a82fde,29,42),(0x904673a127961d39c1a6b0,29,43),(0x1bc48c3a5c9a6189b49a5d84,29,54),(0x18fb1869aae07136932d7b0,30,48),(0x235a04abd6a78789a7b20bd8,31,52),(0x170ba96a6987404ee4ee707e,32,55),(0x3ac5e82d5065228b7b03c7cc,33,35),(0x77b0b6e8bfa17e5ccc43a280,33,36),(0x9e1fc591387700e602d144,33,39),(0x88e2180521776308f21ae9e,33,46),(0x122cb23521cbf5483b36f0c4,33,47),(0x96cb6d6c61f076763e0f9d8,36,38),(0x33a25c5a670228e6774cb18,38,46),(0x1a2fb17713cd1d0f02931d0,38,51),(0xdd23de2f0d75ceef92d6f0,39,47),(0x1a68034b4fe599d5d115f80,39,48),(0x4875ec956ddf050ea6672e0,39,52),(0x1033260eb4c20992d1dd34a,40,51),(0x264cbe38e1c0241cb3af1d1,40,52),(0x38a6bf797979cd2aa9632c0,40,57),(0x12dd9e808dc32ea8c03e75e,41,48),(0x190f69a6aec50e17f48fde2,41,52),(0x368fbade508103e1c82b9ce,42,46),(0x2e6b06efdf2c49b98b53d57,42,51),(0x16207a7da03eb43bc033b81,42,52),(0x4e0a652efa987725efc824c,43,43),(0x4fbe3df59d8b8981aaa2c59,45,45),(0xd65d1c91fe3c18244ae5ca1,48,49),(0xa35424e4fe599f043bfaeaf,49,55),(0x5043d58bdb3e4ee68f17efc,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8265

namespace W113Vega13.C00.N8266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a878,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27004,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1390205340a240221041b021902100f0d]⟩,⟨2,0x28309,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2f765,0x1110101020001,[.raw 2 0x15ddffd 10 0x12f02013a0202020106]⟩,⟨2,44464,0x1110101020011,[.raw 2 0x15ddff5 10 0x12f020104013a020204]⟩,⟨2,67271,0x1010121100,[.raw 2 0x3f7775f 10 0x13a020204012f020104]⟩,⟨2,0x1ab9e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,77950,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,73411,0x110121000111,[.raw 2 0x35ddfd5 17 0x5340a240221041b021902100f0d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8266.length) := [(3848,0,0),(7777,0,1),(7805,0,2),(7757,0,3),(7257,0,4),(7381,0,5),(7408,0,6),(7550,0,7),(6702,0,8),(6634,0,9),(6695,0,10),(7188,0,11),(7111,0,12),(4124,1,1),(8003,1,2),(7878,1,3),(7025,1,4),(7433,1,5),(7027,1,6),(7841,1,7),(6538,1,8),(6400,1,9),(6719,1,10),(7324,1,11),(6962,1,12),(0x78106,1,22),(68552,1,39),(0x2c868,1,48),(0x4a2408,1,55),(3740,2,2),(7631,2,3),(6851,2,4),(7572,2,5),(6907,2,6),(7972,2,7),(6547,2,8),(6339,2,9),(7236,2,10),(7386,2,11),(6929,2,12),(0x21ab0,2,39),(0xeca2a,2,57),(4277,3,3),(7321,3,4),(7557,3,5),(7267,3,6),(7217,3,7),(6479,3,8),(6347,3,9),(7151,3,10),(7090,3,11),(7668,3,12),(0x1b968b,3,36),(4104,4,4),(7303,4,5),(6873,4,6),(6250,4,7),(7622,4,8),(7792,4,9),(7241,4,10),(7635,4,11),(8274,4,12),(3731,5,5),(7199,5,6),(7258,5,7),(7109,5,8),(7043,5,9),(7020,5,10),(7336,5,11),(7512,5,12),(3969,6,6),(7678,6,7),(7207,6,8),(7125,6,9),(8003,6,10),(6848,6,11),(6766,6,12),(4308,7,7),(6787,7,8),(6565,7,9),(7104,7,10),(7037,7,11),(5958,7,12),(4116,8,8),(8453,8,9),(7962,8,10),(7556,8,11),(7633,8,12),(4350,9,9),(8066,9,10),(7608,9,11),(7767,9,12),(3845,10,10),(7042,10,11),(7225,10,12),(42050,10,39),(0x771e3,10,55),(3810,11,11),(7615,11,12),(4430,12,12),(0x1b59bd,12,22),(0x322a61,12,33),(0x9ec0c,12,50),(0x4b4190,12,58),(12008,13,51),(23457,14,20),(0x75a18,15,46),(0x456bd,15,51),(72872,16,51),(54025,16,58),(9955,17,46),(0x22f46,17,51),(10750,17,58),(0x8d4be,18,58),(1492,19,20),(8589,19,51),(2179,20,25),(0xa69c9,20,36),(11668,20,39),(0x79d6f,20,43),(0x41f79,20,51),(0x3b162,20,52),(3590,22,32),(0x5b25a,22,52),(0x2dd68,22,57),(0x2282a,23,46),(0x96cf4,24,58),(0x3a06b,26,36),(0x28065,26,46),(0x6b26c,26,51),(29559,26,58),(0x7b9bb,27,46),(31040,28,46),(0x46a61,28,51),(2436,29,39),(93468,29,48),(0x26f5b,29,51),(66703,30,46),(0x18ed0,30,51),(0x3564a,31,51),(0x14f556,32,36),(4119,32,45),(0x2777c,32,46),(0x69216,32,51),(22853,32,54),(0x8ab30,32,55),(0xe89ee,33,36),(0x6309d,33,46),(0x30620,33,54),(0x90138,33,58),(99909,34,48),(0xba49f,36,36),(0x1ad963,36,48),(0x227d74,36,50),(0x14dd55,36,56),(0x5d3a3,36,57),(0x7f604,36,58),(8187,38,46),(27666,39,52),(2841,39,53),(1811,43,58),(70758,45,48),(0xbc50f,48,56),(0xa5712,48,58),(0x119ef2,50,57),(0x68475,52,53),(0x1a9307,52,55),(88759,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31,![12,-4,-28,33,-3,-1,21,-4,-18,-20,40,-21,3]),(1831,![9,14,3,28,29,9,-27,-31,-10,-9,-16,12,40]),(388,![18,26,34,18,-20,9,3,28,-31,-40,-29,-6,-19]),(2130,![10,-3,-38,8,2,0,-3,-4,-8,-8,40,-4,4]),(3424,![12,33,8,6,-11,-13,-12,27,-13,-13,7,1,-40])]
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
theorem conclusion : AffineWireTree.Solves t8266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8266

namespace W113Vega13.C00.N8268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x2fcb67144f6482229df2a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x5d48990de2768627f0e8,0x1000120101100,[.raw 2 0x1fdf75f 17 0x1390205380535021e021d0218040d0a0d]⟩,⟨2,0x188d9c8c8b96c23fb64b6,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x13902193501a5335a2e322b012a012901271e200a1d0a1c1e160a134c0d01d71b]⟩,⟨2,0x21e03333465e770948c5a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1487e46a3257d168ce26c,0x1000210101110,[.raw 2 0x1ff7757 32 0x13902010419381937193623343c2f192e01263e1d081c1c180a16040e01be19]⟩,⟨2,0x28eacb529e8d4718d630,0x111201010001,[.raw 2 0x357ddfd 32 0x19381937193623343c2f192e01263e1d081c1c180a16040e01be190139020104]⟩,⟨2,0x6d82ab096a130723118e,0x111001210011,[.raw 2 0x357ddf5 33 0x193501a5335a2e322b012a012901271e200a1d0a1c1e160a134c0d01d71b013902]⟩,⟨2,0xb003477a6c29824553c0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x31d104b570d21b669a8e,0x111021010001,[.raw 2 0x357ddfd 25 0x538053605340531052b021f021d0218040d0f130139020104]⟩,⟨2,0x130c7d80277d2f5caaee,0x111021010011,[.raw 2 0x357ddf5 17 0x5380535021e021d0218040d0a0d013902]⟩,⟨2,0x6ca4d2338ee07694db10,0x1000120111110,[.raw 2 0x1fdf557 10 0x1320224020106013602]⟩,⟨2,0x140839bad2544f2c848ac,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d0205390f33052f0a2e01270a230821021e02101e13]⟩,⟨2,0xa6283c61b001fc30910a,0x1001010210011,[.raw 2 0x1f77df5 33 0x12d0201041e393c38143505341e2f282e04270a230e211020041f02160212731b]⟩,⟨2,0x2774479273fefc774c0c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0xd1b5973ef5f3dc96bd0,0x110010001112,[.raw 2 0x35f7f57 29 0x135023239283805371430232f101d041a0618041608150a13020e5019]⟩,⟨2,0x39d2bc0f04ba2572e6f4,0x1110010001112,[.raw 2 0x15f7f57 29 0x135020c04733901a5381933192e022a01291421381d1418141701d715]⟩,⟨2,0x429ce1c5d0bc0acdae42,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1390133012c020c020a0a012b02]⟩,⟨2,0x90269047b86f32a0896,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x160a4cd0576840f961d28,0x1010101102,[.raw 2 0x3f7775f 14 0x13901380135020908012f020104]⟩,⟨2,0x14549bd649b9afbd7ee46,0x1110101010002,[.raw 2 0x15dddff 12 0x12f02013901350133020908]⟩,⟨2,0x29aaaa97ceb7bf70ace,0x111021000001,[.raw 2 0x357dffd 10 0x1360201320224020106]⟩,⟨2,0x460471af6446a777a28c,0x1001101110002,[.raw 2 0x1f5d5ff 29 0x3239283805371430232f101d041a0618041608150a13020e5019013502]⟩,⟨2,0x24baa883adcecd79064e,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0xb787215e62ae1e85d28c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8fbf88170ec5fa0d11b0,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x404f1bdf9128641c2fac,0x1001020111110,[.raw 2 0x1f7f557 10 0x1320201040136022404]⟩,⟨2,0x88543a446e66de7bc5b4,0x110101200011,[.raw 2 0x35ddff5 14 0x133012e012c0224020c0a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8268.length) := [(0x2701d69e9a4c716d69402,1,39),(0x1af61d2424f08ef150b94,3,38),(0x7c169413ab4eb106a2ee,12,38),(0x8059dd55005b5f37928c,13,14),(0x4499db3cda1dbbcbb1c4,13,18),(0x3d8765636baf2c3cfbb0,13,39),(0x23b0c7a320346e72e5c94,13,53),(0xaa6b4f174aac3d34057a,13,55),(0x1807ab46104bd03edff4,14,14),(0x23a1034fb2f53f684738,15,53),(0xaaf5f639acd34b878e16,16,43),(0x3baa6e4aae5c6363ca60,17,25),(0xaaf5f639acd34b878e16,17,43),(0x2055c68aa407e3fd91f74,17,51),(0x20c0c176baa22c402304,18,32),(0x444481c7abe13a531407c,18,50),(0xccea2ee23f6d685f06ee,19,50),(0x5b423d850036ecce6e4e,20,39),(0xb63e46c384e025897748,20,52),(0x5aa08f7bb1d8486244710,20,56),(0x5d6dd7f4c8090820c0e40,20,57),(0x21e219a68c910e95c71c,21,56),(0xbfebe28ce986ad438774,22,25),(0x511324b5cfd810d90476a,22,53),(0x4cd546d895bb078a39bc,24,39),(0x73bce6492381e3595a5f4,24,46),(0xd6b144b899451c2ef628,24,51),(0x72222d9c2583b55f1132,25,48),(0x6dbfafb882b497a079c34,25,50),(0x975db3e4360ba0124890,26,26),(0xd5a38643158ea85f03a4,26,51),(0x35b23c99a9bb42f5b5d14,26,53),(0x961e4d4f3ad319b72fcda,27,56),(0x171037aa4515b4c877a84,28,33),(0x794b7466203052a428f6e,28,56),(0x4e2489a04cbd7f22010d4,29,29),(0x695cb03a3798549db4fe,29,39),(0x3929167fe41940b9e00c0,29,46),(0xb4fd0c614fe4f8d78d70,30,46),(0xc230768c75822be90c28,31,33),(0x487f519ca9b0446c3c3e6,31,53),(0x2f545d6b74284a75b404,32,39),(0x166b1c87eaa5561cac7c4,32,43),(0x5a9d39db8405f1acb7374,32,46),(0x174bc143ede1df6a5d0d0,32,55),(0x181f2468835796fb1fba,33,39),(0x6a025a99b1c660334c2,33,40),(0x120535956f82f559452a,33,42),(0x2a959b3f1b7eb68d08174,33,56),(0x18e9b04314280a14f627,38,46),(0xc1a11eeaa4dc61db7aa5,38,53),(0xf36674cf7d18e4a89fc6,38,56),(0x141030b295d0f043aabc1,38,57),(0x3575a60171234271ef6,39,39),(0x1359dcc1c0f1c57b2de75,39,52),(0x12396d79f3b003c0f254,40,49),(0x57a6bde40b14324eb780,40,53),(0x6d2377c546048812ef9e,41,46),(0x3b4302594392f335b152,41,48),(0x91fa1dd4cb635505a2e6,41,56),(0x456527ca8ca9edb30e78,41,57),(0x881d6e7afa9a21f00c22,42,53),(0x5ddbc9eb0097b686668,42,56),(0xfeb05dea7ea3eeb52d0,42,57),(0x195421e98811e4a381f02,43,43)]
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
theorem conclusion : AffineWireTree.Solves t8268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8268

namespace W113Vega13.C00.N8272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c9ca09a8ed691f2d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x56c806728dd1d611e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1cdfb330a19e770616,0x110101020011,[.raw 2 0x35ddff5 8 0x139022404013202]⟩,⟨2,0x8f3a56b3b1245c7cc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xb1028e790198f72a2,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020139022404]⟩,⟨2,0x6c511df1974f20046,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3c2333192e03271e241e2314210420041508105515]⟩,⟨2,0x172a69c4b7738e22c,0x111001020011,[.raw 2 0x357dff5 8 0x139020132022404]⟩,⟨2,0xd2acc1f35a0ed2edc,0x1001010210011,[.raw 2 0x1f77df5 29 0x12d0201040a3c05380a340a30192e01270a240a230421042004152d17]⟩,⟨2,0xb13cc3e512bc04d4,0x100201011001,[.raw 2 0x37fdd7d 17 0x13c02053b052e021d02190414020e0a0d]⟩,⟨2,0x1626942d20bdced8a6,0x100101011002,[.raw 2 0x37ddd7f 17 0x13c02053b0a22021d04160215020e0f0d]⟩,⟨2,0x3863c79437b3f0706,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x69a1bf7c622aa1e9c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8272.length) := [(0x45f1f06d8e753fd420,1,16),(0xc2867c67785a8c846c,1,46),(0x498ec139333d4dd760,1,47),(0xd0eeab02262f20194a,1,49),(0x760766570969260234,12,13),(0x98b937bdca5af285c,12,25),(0x37403e02e3c59884f4,12,26),(0xc2dec3e66e0aee7af4,12,33),(0xe405b82fdd11a030a0,12,43),(0x539c441456c8053bbc,12,50),(0x9d610ed4d6e692e1aa,12,59),(0x2cc5b46ca27f6cf84c,13,60),(0x192abda101ef1e2318,14,14),(0x5437e7da2c905150,14,39),(0x2270fd888e581614d0,14,56),(0x113bab91a4f58148a8,15,60),(0x10252f53b40011a1fc,16,33),(0xf9b76f38909121a36,16,48),(0x13ca235755751ab8,17,56),(0x6718861c6b3adcddc,20,32),(0x1cca3f17f34a863fc8,20,52),(0x441cd4e89e87a7f9f6,20,57),(0x175fd2e4c0bf69e9f8,20,59),(0x1340044ac1fb5a3fe8,22,43),(0x3fcc68ab6b713601a8,22,50),(0x278666e2ba30da1740,22,59),(0x7d9f7d80412ad542e,24,39),(0xb614d79017282dfce,24,56),(0x190eeacc8b2275a49a,24,59),(0x993c8e523fc9ceee5a,24,60),(0x143844df014fe255ac,25,33),(0x11d18c7b85c1be8c3c,25,48),(0x4ac57c5494dbc8b94,26,53),(0x365fa179afb5b3e8e8,26,60),(0x205cb54b88a7e5fa0,29,39),(0x125f097a88b1c9c726,29,47),(0x42cbac7b2d50372630,29,49),(0x1be18fae9807482e18,29,57),(0x304d4e3912227bade8,29,60),(0xd49d13c9277224110,32,36),(0x698d91a32b435fd0c6,32,46),(0xf505afe8f8d249ab6,32,56),(0x1e65c3350d3c0325da,32,60),(0x482873c5029294792,33,39),(0x126468cc6f801b7e2a,33,45),(0x3eaab1abad500dae78,33,56),(0x431842d53e802ad186,33,60),(0x4a70e0db14d43b578a,35,48),(0x54a8fe360bd2046252,36,43),(0x906c153e40d84ec136,36,49),(0xc244d69d6f77f0bc04,36,57),(0x14acf88d61f5a5adc,38,56),(0x6d6ed3f30d67c5423,38,60),(0x42ef9a5dd94fed87,39,39),(0xf5a2d08b6da57ee7,39,48),(0xaf9d9fae8c662c3a6,39,50),(0x2ac9659f618293742,39,52),(0x241f481c297b24fa,39,56),(0x5c2069ab3f6a54eb7,39,59),(0xc52b33ced559a59e8,43,46),(0x60088cb640f33857b8,43,51),(0x4ef765f8650658975a,43,60),(0x1b09f7f6e49d12be751,45,50),(0x15538d4acdd930125d,46,49),(0x8deeeee8e015e16721,46,50),(0x1a69100fd00ed5fb34,46,51),(0x8f12d4b0c2ea8c4464,46,59),(0x4827c447c2bd189367,47,49),(0x1f4e57f2df54b8a5bf,48,49),(0x2a723c98cd5cb4e137,48,59),(0x1ed75b3d8011f6f796,49,60),(0x2b0c44d669202f98ed,50,53),(0x3af90809b0356781e1,50,56),(0x62860a600f55968eaf,51,51),(0x35afe44b34fd89fd5e,51,57),(0x11aca7c896be2d18e6,52,54),(0x3e385f10785230420,52,56),(0x321f9d40e80dc22511,53,53),(0xbda1b9addab860deed,56,59),(0x63e3a46e3b24227ca7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8272

namespace W113Vega13.C00.N8274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x6fc6ec699004b0942596900c,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3d01293c240a210c1d550b013202]⟩,⟨2,0xabf98bbcfa8fc3e2a2619b00,0x120001010011,[.raw 2 0x37fddf5 35 0x13d02193832373736019b34503001822f692e012a022803265e183e1601ba1404ba1b]⟩,⟨2,0x6518ec64da057bbda2c14,0x110001021011,[.raw 2 0x35fdf75 37 0x13d02030401af3c04d83b01af3801af2b0a2a0729032601aa1d1e1a03c218018c0e0adf17]⟩,⟨2,0x3568b8b2df33573e19aed5f6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x50d162b1af72c774d385f3a,0x1201101110000,[.raw 2 0x1f5d5ff 35 0x1913d233c373b01a03a0f385a30142e6e2d552b0a270813021101f00c01eb1b013502]⟩,⟨2,0x3245f8b75798312110d7724a,0x210010001111,[.raw 2 0x3df7f55 35 0x1350201913d233c373b01a03a0f385a30142e6e2d552b0a270813021101f00c01eb1b]⟩,⟨2,0x216b7ad362b7a406b7339c2e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x57e8ab5147e5e8a2746f7ace,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4facf7ab3f29c6854f336f50,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x49e225d0b49894ce165f1200,0x101201010001,[.raw 2 0x377ddfd 10 0x13a02013c0224020306]⟩,⟨2,0x57640af444bca5e7df7b498,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1f9f2475301cf411de5f3d20,0x102101010001,[.raw 2 0x37dddfd 8 0x13a02013c020304]⟩,⟨2,0xac3a75ff42b5ef3671ca08a,0x102101011001,[.raw 2 0x37ddd7d 6 0x13702013c02]⟩,⟨2,0x16d21a9f7a6e3c47adbe909e,0x101101011002,[.raw 2 0x375dd7f 14 0x13702013c013801350224020c0a]⟩,⟨2,0x1a17ab8f6b4a30dc868ae16,0x21110101100,[.raw 2 0x3f5775f 21 0x53d05380536052e021f041804140a0f013d020c04]⟩,⟨2,0x592b04ad6a59165b4ced9c4,0x101101020001,[.raw 2 0x375dffd 12 0x13a02013d013c013b040308]⟩,⟨2,0x22a75c48fc65908ec4245888,0x1110010001112,[.raw 2 0x15f7f57 32 0x135020c043c3a01c3381933192e022a01aa240a21141d14181417181401f517]⟩,⟨2,0x18facaa40f3892a6ed2dca4e,0x100101210001,[.raw 2 0x37dddfd 27 0x53d0f380a3605340f2b282402190413021202101e15013c020304]⟩,⟨2,0x10dbd1676e557c6aba95c218,0x112010000111,[.raw 2 0x35f7fd5 10 0x13c013a013506013002]⟩,⟨2,0x15b8b7dc96f74111e5138264,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x1abfa6181994967611a0d28c,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x138020c0405350a22041e021d021802100f0d]⟩,⟨2,0x5fc8212fea1f911eb9828e8,0x110110201110,[.raw 2 0x35d7f57 19 0x5350a22041e021d021802100f0d0138020c04]⟩,⟨2,0x3ed1f21a84bedfbdb3673ac,0x1110110021110,[.raw 2 0x15d7f57 25 0x4b3d32350227322406210a1d2e180610060d640c4115013802]⟩,⟨2,0x1d884b4bbec9811dec895508,0x11011200011,[.raw 2 0x3d75ff5 25 0x53d05380a3605330a24021e0219021604140f13012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8274.length) := [(0x36798be7f9f9cae4dd7ad024,3,40),(0x1ab6011f96d3d38734c91554,12,38),(0x7b73dfdb63cab1cd31f684a,12,40),(0x3b7452c27c07794ad9a28cf4,13,14),(0xe07810700562846b1f5c996e,13,55),(0x305785431c67d0738bed3f34,14,14),(0x46b18b0aa8caf79bfb802d6c,14,26),(0xe73cbfbbc2689886a81c26c,14,39),(0x1bbfc30033b1097a62381ef4,14,53),(0xa9a9e71fbc27bd62ab428e84,15,53),(0x305745c0b14ff2866b3f3c98,16,33),(0x6e089ca801aca39598aaa254,16,46),(0x9beff8612dc0dd388243d20,17,17),(0x5fc4b02ff5bb32fe5137a3c4,17,18),(0x38294e203d0b42d900402250,17,43),(0x3f5a81e8d85e2cca79bd1f86,19,43),(0x229221502aef41b0e4384174,20,36),(0x1f0ec3b704b2b2386d762af0,20,39),(0xa940c43998b7bda00088e3c0,20,52),(0x3dd4849179b2d97dff06925c,21,54),(0x2c21bc6c30d51125bd8449e4,22,25),(0xfb577ea0b14456ea3909000a,22,45),(0x3766664e2f2e095377b86fd6,22,56),(0x192ca124542451a8bbbf4f58,23,24),(0x7bea27525836831f02245636,24,52),(0x5df95fb03210eed928b3fe8,25,26),(0x2f26b2d5b54be907d546eec,25,33),(0x69af3f2715e646dad1b5267e,26,52),(0x89a4408619dbc03c511ece94,26,56),(0x16456aea229587b8651d34b18,26,61),(0x64774122a915477362da1dba,27,52),(0x8104fa6327a3d009a8a0f9c,27,54),(0x87c95cfdd12602777e3084dc,27,56),(0x3e464d959f1721ba40862204,28,56),(0xd08bfb4af1c99be26cf2c06c,29,36),(0x95d6d5c25d2dfef3a7bc49e,29,39),(0x1690ba4b2ed013d9b4023c1a,29,52),(0xe34c5c66f5a8275c8f43e082,29,54),(0x53611ace3ab97cec4e92d198,29,56),(0x47d66e83b7f9ae531569700c,31,31),(0x13114cfdb14ea1b87a3e54ac,31,52),(0x8ced4a00d79e99518d4bf10,31,61),(0x121fbfd04b2bda83386b734e,33,39),(0x9309df1a42f3056aa80d1bca,33,54),(0x3c8b613c3fc589e60cf49142,33,58),(0x34d18669ee31a7b132e9fa6e6,33,61),(0x7503082d0c9669f874127b78,36,38),(0x603bfe3e4650f2d1f115c9aa,36,39),(0x52a46c1a5413df5f129204ce,36,41),(0x919a0d1f49b902749ef4d79,38,54),(0xda645aa9dfbf78d3d51ce21,38,55),(0x222d2b4af1d26d073a821913,38,56),(0xbd93c3a93b7b64950ab47fc,39,46),(0x2549ad93ed943eeb90e40a1,39,47),(0x1744403c1ecde966a60d6f1e,39,56),(0x20832f9224d4b43dae8e1053,39,60),(0x8f270ae3b9b6ffcbaf9cf,40,48),(0x2859f6d8e096e80b5d32ff4,40,55),(0x10b41fbc26df4243a8b20a1e,40,61),(0xce994a5eadceaa3a3c38a0,41,48),(0x11f2a77d10fe0b60aec52f77,41,56),(0x30b22879692ce69a95d3dd1d,41,61),(0x12d18b47f8cb9d5d8b20a06,42,46),(0x153a1ffd661bbae4ea1ff676,42,58),(0x3a4452b75c7ace9d98e52117,42,61),(0xfcf8f3d5696918a64685f858,43,43),(0x37fb41c14d3b473c9027d837,47,55),(0x24dc1f919eb1583d15f5f5c6,51,56)]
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
theorem conclusion : AffineWireTree.Solves t8274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8274

namespace W113Vega13.C00.N8277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xfb383c716e6a5493bfec,0x110101020011,[.raw 2 0x35ddff5 23 0x143f0a3b05340a33052f28240e1d0410020e3213013202]⟩,⟨2,0x2f055f846b6bccf7f4ce,0x110201010011,[.raw 2 0x35fddf5 23 0x143f0a3b05340a33052f28240e1d0410020e3213013d02]⟩,⟨2,0x9723caa16a100b2747b2,0x112001010011,[.raw 2 0x35fddf5 6 0x13902013d02]⟩,⟨2,0x17323d15363a5f147cf2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x3d62640e5ee13122c5c2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0xf8a979363f8a5f96561c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe7377b91f63eb92886a6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xb4397b5fb9850d86f70c,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x3395bbe4633ea16efe80,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02193f2333232e0f2b032732240e21041e0a15041104105f17]⟩,⟨2,0x588b31d26f3030008784,0x102101010001,[.raw 2 0x37dddfd 10 0x13a02013f013d013c06]⟩,⟨2,0xbd5166d1f008aa492478,0x101201010001,[.raw 2 0x377ddfd 12 0x13a02013c01350130022408]⟩,⟨2,0x14a0bc78db72556f886e,0x110021010011,[.raw 2 0x35fddf5 10 0x13f013b012c06013d02]⟩,⟨2,0x3cf4808b996c13aee494,0x101101010002,[.raw 2 0x375ddff 18 0x13a02013f013d013c013801350224020c0e]⟩,⟨2,0x2a2d58cb296ef5cf4f40,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b0201fa3f01963c02c53802c53602c52f04291a2706a0241e1d0284190284162815461408b31b]⟩,⟨2,0x4893f6eec0ddc47aa50a,0x1001121110000,[.raw 2 0x1f5d5ff 27 0x53f283b1e36233001271424021e081d0c190818020d4117013502]⟩,⟨2,0x2536e9046afe8d07e99a,0x1101110002,[.raw 2 0x3f5d5ff 32 0x3c3a01c3381933192e022a01aa240a21141d14181417181401f5170135020c04]⟩,⟨2,0xba7bc140a6f06c808fa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x71787142001f3d7519e,0x1110101010002,[.raw 2 0x15dddff 10 0x12f02013d0135013306]⟩,⟨2,0x284ad11903f1d55555f8,0x1101101010002,[.raw 2 0x175ddff 18 0x13a020c04013f013d013c0138013502240c]⟩,⟨2,0x5bea66b10956b75aac4c,0x1011011200011,[.raw 2 0x1d75ff5 40 0x1fa3f01963c02c53802c53602c52f04291a2706a0241e1d0284190284162815461408b31b012b02]⟩,⟨2,0x746af6440baae6937dc,0x11011200011,[.raw 2 0x3d75ff5 27 0x53f053c0f3805360a2c1424021e0219021604141415012b020c04]⟩,⟨2,0x12089ef5201bdee975e4,0x110110201100,[.raw 2 0x35d7f5f 41 0x2933b03a93604d835323107cf2e322d322b0b29092801c82402841e02841814100d8b1b0133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8277.length) := [(0x4c4338e269daada71f218,12,18),(0x13691a4955dc6054057f0,12,26),(0xabc19936bf3e57df65f8,14,14),(0x9373547655362b0deb8,14,39),(0x2624a10eccd84d0b2e71e,14,53),(0x194aa7ab160ac58ceb482,14,54),(0xea6dd30f8d0f8061b36,14,63),(0x19557a169d015ced6d000,15,36),(0x38811f159d5b1dbe088a,15,53),(0x215241217bb6e23f2948,16,43),(0x14c36084cbbfe8063acaa,16,46),(0x15ae26f326cad4f10d936,16,59),(0xcd14900f62174b2cb56e,17,58),(0x13798ce5b0538a327265e,18,43),(0x3a7e8c55c365e349fce2c,18,62),(0x3b7f47926938d1eddd2e8,18,63),(0xbf4ff0d396d6fc73e4,19,43),(0x12fb28343a618fafa7720,20,36),(0x22a50253d3e3fe3ebc9a,20,39),(0x143ad26c1ed882098d486,20,52),(0x164a47276ed186e5688d2,20,56),(0x6948cd71806ce9838ae8,22,25),(0x3e685ed5b3e215b3faade,22,63),(0x1586f0ab8b2c2e141a18,23,56),(0xf1aff75f258f2af9328,24,25),(0x4653aea9814aa3c239e6c,24,36),(0x13ea8906702254f489bf2,24,45),(0xb4ceb91b2c9d0c9b5b80,24,48),(0x21b6647fc3bfd4e43d16e,24,54),(0x1c574940fa45751555c9a,24,56),(0x21e6a262d2c14b9398adc,24,61),(0x24d88a8306d149d62448,25,26),(0x8ee2f47509ea274d982c,25,33),(0x2dd06fab3b0878d6dab0,26,36),(0x1f23f7df07fde080d40,26,52),(0x2f03a2c7bed991b962766,27,56),(0x24d93789155dbeff26a30,28,56),(0x2088847e5ff98c23cb38,29,29),(0x575b691e7e350c5b62ee4,29,36),(0x18824eefd24dad19aca2,29,39),(0x1c7a9f0b18e87841f6b16,29,47),(0x6c54a8bd75f424fcf62e,29,52),(0x168ca76748f94f89b75a8,29,63),(0x2c83db5af589aa3cc7334,30,36),(0x7df164aa6aedc573e9ba,31,53),(0x100976e74f3678764a420,32,36),(0x2a5c8c6ecc824f1d35038,33,36),(0x3af51ee813f979c84e68,33,39),(0xc8de61811cb8e707145c,33,43),(0xe6d20f28a5e71b7d2b0e,33,54),(0x1e046449e27fd46045454,33,63),(0xaee7ce74640bc9345b98,36,38),(0x6aad1420836c5b2f09a4,36,41),(0xc0e62b2adae919a7620,38,56),(0x12538a7f25073b1d00a,39,39),(0x11f48901b81ca0f50428,39,48),(0x7d94e71bb20cac27f8f,39,52),(0x1dde2f8ebea8e0f8f78e,39,56),(0x1c8e3bff567fe10c3346,39,60),(0x31406ceac544c1277557,40,63),(0x13a7dfd1eabc7997422b,41,56),(0x4666ee0caf51df0b28fb,41,63),(0x28733d4a8aec18c557af,42,56),(0xeaa8729731883b7eb53,42,63),(0x4599c58f8d756cd90a005,43,43),(0x5792381d0592bce8ca68,43,47),(0x2a53c83a6d806715e45bc,48,48),(0x28874a6d98afb73ffab99,52,53),(0x4175ec9c7a91fa964677,52,55),(0x1d2bc4bdf270715dd3949,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8277

namespace W113Vega13.C00.N8280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,55213,0x112001010011,[.raw 2 0x35fddf5 6 0x13902013d02]⟩,⟨2,63115,0x110201010001,[.raw 2 0x35fddfd 8 0x14002013d020104]⟩,⟨2,2890,0x110101011002,[.raw 2 0x35ddd7f 16 0x1400135013006013f01350133020c08]⟩,⟨2,32853,0x110101020001,[.raw 2 0x35ddffd 8 0x140020132020104]⟩,⟨2,0x2889b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,16379,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020139022404]⟩,⟨2,17083,0x1020110100110,[.raw 2 0x1fd77d7 12 0x13c02240401410135013006]⟩,⟨2,92611,0x1020110101110,[.raw 2 0x1fd7757 12 0x13c01350130022408014102]⟩,⟨2,39957,0x1002110101100,[.raw 2 0x1fd775f 6 0x13d02013902]⟩,⟨2,0x1c82d,0x120101010001,[.raw 2 0x37dddfd 10 0x14002013c0135013006]⟩,⟨2,9431,0x1021101110000,[.raw 2 0x1f5d5ff 10 0x140013c013006013502]⟩,⟨2,20951,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,3860,0x1001010120100,[.raw 2 0x1f777df 12 0x13e02013901350130022408]⟩,⟨2,9165,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13002013c013a013506]⟩,⟨2,81928,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,68603,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,15179,0x1001201111000,[.raw 2 0x1f7d57f 21 0x130020f3f053c053b1e3505341e24081d02131e11]⟩,⟨2,74009,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,46850,0x1001010210011,[.raw 2 0x1f77df5 33 0x12d02010437386e346e3001af2e07276e246e232c210820041f0415041202b119]⟩,⟨2,10665,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,56436,0x1011011200011,[.raw 2 0x1d75ff5 18 0x13c01360135013301300224020c0e012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8280.length) := [(2184,0,0),(4039,0,1),(3754,0,2),(3858,0,3),(4349,0,4),(3031,0,5),(4217,0,6),(3492,0,7),(3540,0,8),(4150,0,9),(3804,0,10),(4362,0,11),(4300,0,12),(2134,1,1),(3803,1,2),(3829,1,3),(4572,1,4),(3498,1,5),(3656,1,6),(3555,1,7),(3565,1,8),(3871,1,9),(3559,1,10),(4195,1,11),(0x54f9cd,1,12),(0xec035,1,52),(2103,2,2),(3796,2,3),(4003,2,4),(4585,2,5),(3153,2,6),(3524,2,7),(3446,2,8),(3466,2,9),(3588,2,10),(3808,2,11),(3946,2,12),(1900,3,3),(3851,3,4),(3799,3,5),(3817,3,6),(3832,3,7),(3792,3,8),(3788,3,9),(3792,3,10),(3824,3,11),(3808,3,12),(54367,3,62),(2714,4,4),(2964,4,5),(3716,4,6),(2673,4,7),(3273,4,8),(3983,4,9),(3473,4,10),(5133,4,11),(4949,4,12),(3045,5,5),(2394,5,6),(4113,5,7),(3521,5,8),(3127,5,9),(3709,5,10),(2883,5,11),(3861,5,12),(2554,6,6),(3981,6,7),(4323,6,8),(4479,6,9),(4159,6,10),(4099,6,11),(3371,6,12),(2672,7,7),(4036,7,8),(4182,7,9),(4008,7,10),(2494,7,11),(3314,7,12),(2441,8,8),(3392,8,9),(4424,8,10),(3756,8,11),(3452,8,12),(2432,9,9),(3558,9,10),(3708,9,11),(3574,9,12),(2047,10,10),(3628,10,11),(3148,10,12),(0x1daed0,10,53),(2629,11,11),(4138,11,12),(0x1ef029,12,12),(0x95614,12,13),(0x3166c,12,16),(0x47f2e,12,25),(0x5ab5a,12,32),(0x1bfd70,12,36),(0x2c634,12,43),(0x17cbfa,12,49),(0xad947,12,50),(0x1234e9,12,53),(0xd8a0a,12,59),(0x2b059,13,53),(0xb0f5e,13,56),(0x55655,15,53),(0x2cc0e,20,25),(8499,20,39),(31555,20,52),(25748,22,43),(0x41e13,22,53),(15568,25,33),(10010,32,48),(0x24cf9,32,56),(0x13d9d0,33,36),(41878,33,39),(17018,33,53),(0x82443,33,54),(0x51c0c,33,56),(20785,33,58),(36477,35,48),(0x120ecf,35,61),(0x3e9aa,36,46),(0x22e8ba,36,49),(0x1a6e5,36,50),(0x2c9bc,36,56),(0x176d88,36,62),(0x1a06d,36,65),(2724,39,48),(3778,39,60),(56817,39,62),(0x4d131,43,46),(0x9dd71,43,48),(27459,43,49),(0x108409,46,48),(0x5038b,46,49),(0x706d2,46,59),(81860,47,53),(0x84128,48,48),(0x8fd88,48,61),(0x545e0,49,55),(0xef033,49,56),(0x3541a,49,58),(17473,49,63),(41668,51,52),(0x53635,52,61),(42988,53,53),(0x7c8bf,55,62),(0x8e2b6,56,59),(0x60530,56,64),(0x1902a,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1467,![14,21,-6,0,40,-32,4,-16,-4,3,-10,25,18]),(95,![5,-8,-22,0,-17,-40,39,18,19,20,16,-2,-13]),(526,![22,-4,4,0,25,-15,10,-40,-7,-3,-7,34,0]),(654,![0,6,1,0,2,-7,4,8,-33,40,-9,-1,0]),(0x2933a,![3,1,-4,0,2,-4,3,-1,0,1,2,1,0]),(2148,![25,2,6,0,40,9,-12,-24,3,-27,-30,4,-30]),(1485,![39,-4,-3,0,6,2,-2,30,-40,15,-27,-32,22])]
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
theorem conclusion : AffineWireTree.Solves t8280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8280

namespace W113Vega13.C00.N8281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1d1e351b5b64c7478b8bde,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x861699f794874a728ef7e,0x1001010101112,[.raw 2 0x1f77757 12 0x13d01350133020c08014002]⟩,⟨2,0x3c4d5b3eb53c2d06f7fe48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7f5445406effd9d12ab5c,0x1000110101120,[.raw 2 0x1fd775f 6 0x14102013902]⟩,⟨2,0x2bea6a61a7a87944607774,0x1002110101100,[.raw 2 0x1fd775f 6 0x13d02013902]⟩,⟨2,0xe559566989a220d69357c,0x1000210101110,[.raw 2 0x1ff7757 27 0x141021440193a05380a360a2f052e01260221101d04180a164617]⟩,⟨2,0x4b7d0afa95e60968bc03d4,0x110201010001,[.raw 2 0x35fddfd 10 0x140020141013c013706]⟩,⟨2,0x731e52f198a99168c3890,0x200110101100,[.raw 2 0x3fd775f 12 0x1410136012b060139020c04]⟩,⟨2,0xb1c343a2e2d015d5827d6,0x1200110101100,[.raw 2 0x1fd775f 12 0x1410136012b020c08013902]⟩,⟨2,0x142e2c68bb00423783981e,0x112001010011,[.raw 2 0x35fddf5 6 0x13902013d02]⟩,⟨2,0x11c9770ebac5076ea059aa,0x120101010001,[.raw 2 0x37dddfd 10 0x14002013c0135013006]⟩,⟨2,0x31b6b216c3ff5cac3ec38,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1300201410139013406]⟩,⟨2,0x63e0c2a834edd09407620,0x1001010100112,[.raw 2 0x1f777d7 16 0x13f01350133020c0801400135013006]⟩,⟨2,0x5ed4be60b8f10f92f6c18,0x1021010100110,[.raw 2 0x1f777d7 10 0x13c0201400135013006]⟩,⟨2,0x80d9120129ddd7edaca78,0x110201011001,[.raw 2 0x35fdd7d 14 0x14001350130060141013c013a06]⟩,⟨2,0x1b928a2171df91446fdd64,0x120010001111,[.raw 2 0x37f7f55 10 0x135020140013c013006]⟩,⟨2,0x385336dbc4d40b23864ad8,0x1001010210001,[.raw 2 0x1f77dfd 33 0x12d024141018c33412f01872e0b27018223542102201c1e02150212041002de19]⟩,⟨2,0x5f97929daa1b657d336f6,0x112010000111,[.raw 2 0x35f7fd5 10 0x13c013a013506013002]⟩,⟨2,0xe0843ded240d8e1e97eb4,0x120101011001,[.raw 2 0x37ddd7d 10 0x1400135013006013c02]⟩,⟨2,0x4ad5e058bd13391ecfb44,0x1011011200011,[.raw 2 0x1d75ff5 14 0x14101360133020c020a0a012b02]⟩,⟨2,0xa712fd66fc895f5d354b0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1b09ef37399c40936ea8d0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x18a9473c831aa0c6cde14c,0x1010101112,[.raw 2 0x3f77757 10 0x13d0135013306012f02]⟩,⟨2,0x1235b6d69c802a04412d3a,0x11011200011,[.raw 2 0x3d75ff5 14 0x14101360133020a08012b020c04]⟩,⟨2,0x9a9d542edbd64a467e74,0x101201010001,[.raw 2 0x377ddfd 8 0x13a020141020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8281.length) := [(0x1bb5b648b63c2fa8b28852,3,38),(0x1e47ad5d51e227c257bd2a,3,40),(0xd750fd945f7570103b7184,12,13),(0x4c5790b76ba42f7e1aa7d0,13,14),(0x299804cf24f91f1805aae2,13,53),(0x45a2668e6ca8fd03825b84,13,55),(0x1e926172574375a921ae8,14,39),(0x2fda343607bae2d20f4330,14,53),(0x8945e199370dc5995f210,18,33),(0x135e1fd52c8469dfd0ef02,18,47),(0x8b8dc2c2debb9750e7e2aa,18,50),(0x79ec5518452d3467fb3df8,18,62),(0x4d858b57c79e891cdb632,20,39),(0xf5433b148f6026f8932e60,20,54),(0x3447539ce2255bfac367dd,20,56),(0x1726d4d9fbcd61779d83456,20,65),(0x13b639155da41fe91292d8,21,53),(0x3297691951c81836f94ed5,21,56),(0xa2540064111ec4d54a4dc,21,65),(0x6ed28e2ff50b07fbdb1fc,22,25),(0x323cb4ec2a4986c4023068,22,49),(0xac290a046f76bb2bfd6e60,22,52),(0x3b77f1ba9dbfc84902a38b,23,56),(0x531fd50498228cfb94528e,24,65),(0x6047c3e90fc44ee3a9f14,25,33),(0x9c9c577852b4eb0f86f78,25,46),(0x7349899d465b6aceacda,25,53),(0x4f0aee8ae5307f4f00014c,26,35),(0x869f0bdd9f4639aa7cab4,26,53),(0x3cf092f8c9354cd54dc577,26,56),(0x1193aca8058a112ecb09300,26,65),(0x5efedd4f465cd204566649,27,56),(0x247009ade7376ff772ef35,28,56),(0x120dee45903276eca01cc4,29,29),(0x1d7ab0c6208e03c832790,29,39),(0x2afb72556561d13ea452c6,29,48),(0x10044c60a993b4c5297b60,29,64),(0xe1aa9e3ab70eed6bd92ae,30,46),(0x24cefc9ca38777d4b53fa7,30,56),(0x1f53850d1b9ecfd17790c4,31,52),(0x8c0a4ef6421a8fbaaab7fc,32,46),(0x3f79dc588e8040bf46cd1c,32,58),(0x843ab4d6aaade4ea7dfef2,32,65),(0x74e7c2eac39b57425ab5c4,33,36),(0xdab61e5ef8fab3e03ec32,33,39),(0x8c08e337dcf8f50da8f38,33,52),(0x512e104b0e3afefc6667e,33,54),(0x2f857e08188f81958e8303,33,56),(0x77bdaabc459f6a93fc932c,33,65),(0x1acea198ab38510911dd0,38,46),(0x5e7df273d2745a6ed8642,38,53),(0x1d20cd267176d3c78fd7e3,38,56),(0x294f9bd0a7ae8cf140dfcb,38,65),(0x13dfa79c8bea71dad45ff,39,39),(0x22c9fd0bbf422901a74b5,39,48),(0x1881eba2f48234376ec93,39,60),(0x16c954088ac082d22a1d6d,39,62),(0x54911ea2b2f8d0a62ba15,40,47),(0x9e8d1c5b35d97c8ef52d6,40,53),(0x6fb6bfebe6cdaa24575b7,40,64),(0x94c5a3fb23fd24e9f3e11,41,56),(0x4919db290d0ff67446b5b,42,65),(0xa07ec0718e4140eb3b8123,43,43),(0x4c53153663936f98b6a11d,46,59),(0xeb58a42bc92779b53d43f,47,47),(0x20ae270f2336fcd89e0ccb,49,54),(0x75db9b6e8cc4c4aab25aae,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8281

namespace W113Vega13.C00.N8282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2f7a4b81d9a5c80424a0,0x1000110121100,[.raw 2 0x1fd775f 8 0x13b020304013902]⟩,⟨2,0x524280483c8a3ec31682,0x1002110101100,[.raw 2 0x1fd775f 6 0x13d02013902]⟩,⟨2,0x2c4fbb4d031fef0da278,0x1001010101120,[.raw 2 0x1f7775f 8 0x140020139022404]⟩,⟨2,0x832a88ff8f06b74b6eb8,0x1001010101210,[.raw 2 0x1f77777 28 0x14002233f3c3e0f3b2d385a345a2f2d2e012a4821181d101801e117]⟩,⟨2,0x2d02d668bc65a19e7f5a,0x200110101100,[.raw 2 0x3fd775f 14 0x1400136012b0224080139020c04]⟩,⟨2,0xcb5e2ef729a83c2ad754,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020304012c02]⟩,⟨2,0x42ec9f5edc0488147ea4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc031bdd0d688d5ae5802,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x595cfbe47fc7ac75352,0x110101010021,[.raw 2 0x35dddfd 8 0x139022404014002]⟩,⟨2,0x3141ce758341d9d0b9c0,0x110101010201,[.raw 2 0x35dddfd 28 0x233f3c3e0f3b2d385a345a2f2d2e012a4821181d101801e117014002]⟩,⟨2,0x4ab3289b6bc5e6a633ce,0x110101210001,[.raw 2 0x35dddfd 35 0x643b058a384b35643401af2f02932e1629082801962401a0211e20781006b919014002]⟩,⟨2,0x9c5825d8319b3b7c9c0,0x110020001111,[.raw 2 0x35fff55 10 0x13502013b0130012c06]⟩,⟨2,0x5c16b51cae6053fd9778,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x493600b82294ce89983e,0x110201011011,[.raw 2 0x35fdd75 10 0x1390224020306013f02]⟩,⟨2,0x40c14c6785cff0e4a07e,0x1000110201110,[.raw 2 0x1fd7f57 26 0x14002240432396938372e01293223141c140f140e0c0d019b13]⟩,⟨2,0x1472ce4420e243256996,0x1010101112,[.raw 2 0x3f77757 10 0x13d0135013306012f02]⟩,⟨2,0x3b8f431bb6de19ec3a38,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5316ea6ed7f0be39c85e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1aca089337f36f10acf0,0x1011011200011,[.raw 2 0x1d75ff5 16 0x13c0138012c0224020c02030c012b02]⟩,⟨2,0xcad7f9cfeb5c1fd02e,0x101201011001,[.raw 2 0x377dd7d 8 0x13702013c022404]⟩,⟨2,0x7963d4229c8730ab6418,0x1110101010002,[.raw 2 0x15dddff 10 0x12f02013d0135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8282.length) := [(0xc8e320c675172e0183a,3,40),(0x94c7a8ff9de91b9a9e74,13,14),(0x182d4d82c10a517e944f2,13,47),(0x345d75f06bff554d5284,14,49),(0x21bf81e2558e5ec3b7a20,14,53),(0xea3cc82c57a5cce08cc,15,53),(0x3d982b6c8fb42772f334,16,24),(0x629bcbebbf35265776f2,17,47),(0x9588ecaa36e0bbbad136,18,47),(0xb870d5089d3f287fa88,18,49),(0xcec0dfe634a52520c7a4,18,50),(0x14df0e020aad2649d23f4,18,62),(0x490c2017a960d956dcd4,19,43),(0x636df0c648c14733fa408,20,36),(0x206baeb652bf834a544e0,20,54),(0x110ecce3a6efc64894406,21,52),(0x415d5abf218df451a610,22,25),(0xb0f86d207d96acd71fc,22,49),(0x3ac9a30ff11a3a0cbe2e,22,52),(0x76f78de083ff4900ac72,22,53),(0x21c07bd0c0d7882e17908,22,64),(0x4c86c9f0e508b2ad49c6,23,49),(0x6acc58e9f16c77653c3c,23,56),(0x240be313e217c66080510,24,36),(0x27068ebe4ffc259cd4fc,25,33),(0x136b1aaea045edd162088,26,36),(0x13a466d686245751ddac0,26,64),(0x18be9ea2194b4624e8c56,27,56),(0x93c738d62ef4a07fe774,28,36),(0xb41757cf5f2ac4f8e58a,28,47),(0x1591db6fca8a0101c1cc,29,29),(0x3dcf4a9f8aba22fb5370,29,39),(0xc50545c68b3c06167386,29,48),(0x69e6eced0986fea21c6e,29,54),(0x10acd82617fb59f6caf0c,30,46),(0x1a2c120df156659a195c,31,32),(0x112b5c7004a3cc7a357b2,31,52),(0x544b7d7f5d018dd0e5c,32,33),(0x2dd9b31da11523624650,32,36),(0x1013bd21fe9e710c5ee80,32,46),(0x56b9a43f4006ca81a5c4,32,47),(0x4510774fab5efb40e3d2,32,52),(0x10aa08b6721ad712db0e8,33,35),(0x620212899b9c7eb7a75a8,33,36),(0x67fdbf7fbbd944e4d72,33,39),(0x175f36d65c831988af3d4,33,43),(0xa4de1ed09f5a8d81280c,33,47),(0x9d81d8c596ecd70f78fa,33,56),(0x15302273061555b54dde0,36,38),(0x27e30ad0e6abb656cfb4,36,42),(0x40562f4ec6a521e3968e,38,46),(0x6f1f8e38aa14d6b04542,38,48),(0x36d0c77eb6151baa98a1,38,54),(0x3b8712ec674de6c602a7,38,56),(0xbc58a805268ada162dd7,38,64),(0xc3cdf6525df1cf5446,39,39),(0x1124a94dbcc556a485e9,39,49),(0x4009b4598dcd8f107fd8,39,52),(0x1243922fab943424a19,39,60),(0x6047c4e61c56fe0d308a,39,64),(0x2d539002f655cff30f78,40,47),(0x97f3b04b337436c2e5b0,40,53),(0x653f7dadf9ba71cb37cf,40,56),(0x216ac73904a05a3fc61e,41,56),(0x3beba90e129749edab3,42,49),(0x56bdf82acf23d84ddac,42,56),(0x89f358c4cafe480bf43,42,64),(0x9969eb3158e320499f04,43,43),(0x155f3dad2c260623c9010,46,59),(0x4767b589d9f65744ac76,49,54),(0x23814bc040b29ead46ff6,49,61)]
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
theorem conclusion : AffineWireTree.Solves t8282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8282

namespace W113Vega13.C00.N8283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x152db378e0788619586a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xe8fb36521366e8c76b20,0x112001010011,[.raw 2 0x35fddf5 6 0x13902013d02]⟩,⟨2,0x23f64a115512fe4b1ecc2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9520e659319251b3eefc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11eef114707dd9c06fd72,0x1001210101100,[.raw 2 0x1f7775f 8 0x13d020139022404]⟩,⟨2,0xeebcf057fe602174288a,0x110201010011,[.raw 2 0x35fddf5 8 0x139022404013d02]⟩,⟨2,0x27485e7e1552c2350c516,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020139022404]⟩,⟨2,0x35f57f132ecb75a39f990,0x110101001112,[.raw 2 0x35ddf57 8 0x13e020204012d02]⟩,⟨2,0x7b15e2d5de267aa3be48,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x32d08075fd0c821485e0,0x111001020011,[.raw 2 0x357dff5 8 0x139020132022404]⟩,⟨2,0x95cecc2beb677ebdf30c,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02053e0a33052e052b01270a240a2306210220021502101e17]⟩,⟨2,0x8512ef571b22294632a6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013e020204]⟩,⟨2,0x41796be7563a9c616206,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1109245552209e748ec06,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x52ee970b9ef072bd1cae,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x25c78587814e92ff6fde,0x112010000111,[.raw 2 0x35f7fd5 10 0x13c013a013506013002]⟩,⟨2,0x1095b48b269d4092edab8,0x110101201100,[.raw 2 0x35ddf5f 31 0xa3e053814341430192e0a2b01270a240a230421042004153719012d020104]⟩,⟨2,0xc31bcf2c695cca39b212,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xdadd302d55121f1bb06a,0x1110101010002,[.raw 2 0x15dddff 10 0x12f02013d0135013306]⟩,⟨2,0x47559ea2dad895fd3474,0x101201010001,[.raw 2 0x377ddfd 12 0x13a02013e013c0132022408]⟩,⟨2,0xbafb6c6c7aa97ecb5c78,0x11011200011,[.raw 2 0x3d75ff5 35 0x693e503c01c33841364b3537341e31012946241e1e121d3c194014028e1b012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8283.length) := [(0x32a078f9e28232f7ce87c,12,13),(0x140758f2bdee5ffebe520,12,17),(0x277d9bd17ad2ba05e2b84,12,26),(0xbb5ab7df7a7539a2a0e,12,38),(0x385b0fcf6aeacd2a9b04,13,14),(0xab6edc32c5c287b6c7e8,14,14),(0x3ea7bdc255a121a88242,14,39),(0x3425c0daa123474a3f5de,14,53),(0x13c2ff9b512bdfaf414b0,16,33),(0x5001955d395f17f27e770,16,43),(0x6989192a4d3573ca1413a,16,50),(0x7d4a41e1184ec14b5a88,16,53),(0x2ffee2f482599a087b3c0,17,43),(0x1488a685490784da3af8e,17,59),(0xebc1906a5f9af6855f54,18,50),(0x347c3f070d6515ae1d10,19,33),(0x42cac5ef4caf23c6d770,20,20),(0x782bfc2e14495ad9a0e4,20,39),(0xa76412cbae83e5ff4914,20,48),(0x35fd5ef8000c54b3a1c9a,20,52),(0x34e326403885a0018b622,20,56),(0x430265c7e75f66eb48542,20,59),(0x7b24b6565551b5018e030,20,62),(0x14be002a28a4acd95b9fa,21,62),(0x8ab84bdc74f53887550e2,22,53),(0x4f07fa214209e224f1c74,22,59),(0x13fd2a4432ace6d075fb0,23,49),(0x3249fd1c123f4d74367d8,24,24),(0x5b0be0a546176f497a60,24,39),(0x1dbd8519816086bb8f92e,24,48),(0x82b2b58b1fe1d1fdcf5de,24,52),(0x189ce507eb79fa279a6e0,25,35),(0x278b8f2f80a9547bd0b4,25,43),(0x18cfa80d4d00b422d3c9a,25,46),(0x1089fab1de7d3892c8880,25,51),(0x21ca74cfbd2e765acb830,25,56),(0x2eb71e9057d645e13c430,25,60),(0x879f6638f90fa262df10,26,50),(0x99b32b72c57361acdfac,26,59),(0x2749f0912f583e88b522,29,39),(0x280dd775b29ab74eeeb80,29,56),(0x185868e11663b170009a,29,58),(0x18f18e4db44c4b88234aa,30,46),(0x27df2c8b1ef84c4f50e26,30,56),(0x26e1cd579a62aa31f0a0e,31,52),(0xa38e57b049d41a3da4f6,31,62),(0xee7efc5152335f86f4f2,32,43),(0x633a512350cd64e28f904,32,46),(0xd1f919dc6d4e74985a8e,32,56),(0x3e60df4846817a77c6b12,32,59),(0x1ed91386f0bebf32f8a6,33,39),(0x9be52565ab988115de8,33,42),(0x7fe71ff6d4e897251b556,33,46),(0xeaea62cb487c1ff03f894,33,62),(0x21deb0b88ce4ece98492,38,48),(0x184cfac2ec4cb73b7c8d2,38,62),(0x98e8900a206a0ea9b5fa,39,52),(0x45e29714d6176865c9b,39,59),(0x7beb8d2423c5bb9bcd83,39,60),(0x562564c4962aaa64379,40,48),(0x8418a43ee374fca1462,40,49),(0x774cbe6131e1bf24183,40,62),(0xd73fe2510b5f36b1d96,41,48),(0x6c89f52e943ad121fc86,41,56),(0x88f90a05b437ccee71cd,41,62),(0x264cbc97c165efd6271,42,62),(0x816ad025f051d1730108b,45,49),(0x1e070b2c73c571883ec94,51,51),(0x14c947bd4799d281b9a1f,53,53),(0x596bfdfbc7497fa76496e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8283

namespace W113Vega13.C00.N8284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8ea80c71bcc4a17f263e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x47b4c62f2e3c1313d20,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3b0a3605310a2f0a2e14240e190815061402102815]⟩,⟨2,0x5866b719e8339dd4ec40,0x110101020011,[.raw 2 0x35ddff5 8 0x139022404013202]⟩,⟨2,0x589c66f1610f5c05f1c,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x248eab282c24d02389c2,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013b0224020206]⟩,⟨2,0x52a8de20eeb7e28b733a,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020139022404]⟩,⟨2,0x5c6a7004ba7cc0c82756,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0224020206012d02]⟩,⟨2,0x12385a8327bfdafdd0ee,0x110101002011,[.raw 2 0x35ddff5 8 0x13b022404013202]⟩,⟨2,0x4f8cc92e88af485b11a,0x110101001012,[.raw 2 0x35ddf77 10 0x13b022404012d020204]⟩,⟨2,0x604e08fd8d47f41c636,0x111001020011,[.raw 2 0x357dff5 8 0x139020132022404]⟩,⟨2,0x1d1800f99508af7ee55a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xae117c678e41cc76a06,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x271e183c38fac81cf844,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x59d29d20bded6c402fc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x102b33ee904a6679f8de,0x110101201100,[.raw 2 0x35ddf5f 33 0x37386e346e3001af2e07276e246e232c210820041f0415041202b119012d020104]⟩,⟨2,0x1fc7fefee137231acafe,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xf8a7c09532ca1fc7cd8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xa385db27083950a58ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0xf9aceab24b9fdd53874,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8284.length) := [(0xc3ad81902d93f420164,2,39),(0x3f599e08b3a10d24ffd0,12,13),(0x81fce92cf36de77cf500,12,15),(0xdda847b638726decc7e0,12,17),(0x1eba369c2b52c95aefb1c,12,26),(0x16d9088afa69c5cfc860,12,30),(0x1cd7fb59b7373f3c464fc,12,33),(0x3df296eb07722f1fee0,12,38),(0x15235c6ea16d53ad8a94,13,47),(0xbde952215c49dd5128f6,13,59),(0xeb9e96ec94b05d5dfb0,14,39),(0xad489d2e002dc4e6fc40,14,52),(0x37cf41eb4a0758a2093a,14,53),(0x13e9575c7dd12f86ec8,14,59),(0x478f2f2c9df2047632a4,15,48),(0x15aa3b635b4cf6a477aa,15,59),(0x668e0da59ade97748c0,16,33),(0x59fec2b716ccc577870,20,32),(0x90d2a99d181d59b994e,20,39),(0x4c46a22cab2d279508a6,20,52),(0x15a08f0bcff954ac3a50,20,56),(0x1767c8d9c1a4f38e01450,22,36),(0x203fedccdcf88024b6a,22,43),(0xb64f87c436c0f03d971e,22,53),(0x525658598c7336f9c380,24,24),(0x1293026ef5044a5c273e,24,39),(0x71aaeaf201c459f21a2a,24,46),(0xa0cad58970b087898b22,24,48),(0x1e9a469a94b226b090d14,24,52),(0xaa1ad7c11252cbb034e6,24,59),(0x1f986662bf1f5ca9e762,25,46),(0x42c1760eb10a76c3c75a,25,47),(0x297d6ee3076c1163cc0c,27,59),(0x526680d77e662e54bd4,29,29),(0x1cfc7ccc83e907990030,29,36),(0x9619882c61c92c4125e,29,39),(0xe7a8a82beaf4fbe73570,29,47),(0x475f1767c6051803b2d2,29,48),(0x598e81b65843b525be6e,29,49),(0x9bb8d0376658021fd16,29,56),(0x425351d93dde18614e74,30,46),(0x15f9467cef49b9c110fa,30,56),(0x168bd5691f2153720ef6,30,59),(0xb0e527e7241a3997fb7c,32,34),(0x23de55e1c392d09615d28,32,36),(0xf50615c3daa7cc6d012c,32,46),(0x5558b64bf4e0df59448e,32,51),(0x1e1ea93e8b4487b57f52c,33,36),(0x5658dd0a92417b4e1b6,33,39),(0xb77cddcdbac56c174130,33,46),(0x1abd6ff400d5a20f7b64c,33,59),(0x7540af892f4de8b6554a,36,38),(0xb4339a8a75905b87ac12,36,57),(0x31e3158e4e64076109,38,48),(0x64891fa0db43db0677a,38,56),(0x28e7bfaaf0aa2adcd576,38,59),(0x111543f7475dc9e00d6,39,46),(0xa040615c606697d2eb0,39,56),(0x5f0342f6a2f842a3ad3,41,49),(0x2d48eb17f584c7c6d003,43,43),(0x10d140ec8f6ff3a8ab833,43,46),(0x21c19e00893f932a08126,43,50),(0x1354590007e6e0bb32578,45,49),(0x2685cb857f7fa31d2fcc1,45,50),(0x13e01087a3aaeb5217ed1,46,50),(0xda419fc9525b294ccd7,46,51),(0xbaf5b7ff3e46426a0ac,47,49),(0x9f23fba5d9aeeca7c473,48,49),(0xfc64ce4e920fb266896,49,49),(0x23ce7a7cf5e3e8619314f,51,51),(0x35990d44ce5a2da7185b,52,54),(0xf136ab7b4f74450e6dfe,52,59),(0x1fceaaee1e0cab84d264,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8284

namespace W113Vega13.C00.N8285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,17167,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a981,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,93103,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,83507,0x110010001112,[.raw 2 0x35f7f57 33 0x13502018c38193728300f2f022a01b424141d1a1810160613060e01dc0c01b419]⟩,⟨2,0x2c51c,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013902]⟩,⟨2,0x36e34,0x110101020011,[.raw 2 0x35ddff5 8 0x139022404013202]⟩,⟨2,0x2ff5a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,19397,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,20312,0x1010110201110,[.raw 2 0x1dd7f57 25 0x193a322404210219021702150e140410020f41130138020b04]⟩,⟨2,30111,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,2531,0x110101201110,[.raw 2 0x35ddf57 32 0x3c3a14345f330f2f502e0f2b0727282430210220101e0a13081201dc1b012d02]⟩,⟨2,22150,0x1020010101110,[.raw 2 0x1ff7757 30 0x13a0219381937193623343c2f192e01263e1d081c1c180a16040e01be19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8285.length) := [(12052,0,0),(25269,0,1),(24241,0,2),(24247,0,3),(23709,0,4),(25021,0,5),(25640,0,6),(24231,0,7),(25378,0,8),(24529,0,9),(25686,0,10),(24348,0,11),(23545,0,12),(12067,1,1),(25779,1,2),(24943,1,3),(25118,1,4),(24239,1,5),(24127,1,6),(25425,1,7),(24099,1,8),(25078,1,9),(22993,1,10),(24907,1,11),(25455,1,12),(48079,1,29),(12720,2,2),(24438,2,3),(23492,2,4),(25278,2,5),(25549,2,6),(23788,2,7),(24787,2,8),(25254,2,9),(23997,2,10),(25223,2,11),(24485,2,12),(12260,3,3),(24142,3,4),(24952,3,5),(25179,3,6),(24422,3,7),(25115,3,8),(24654,3,9),(25255,3,10),(24545,3,11),(24151,3,12),(0x8e666,3,55),(11772,4,4),(25092,4,5),(25899,4,6),(24336,4,7),(25894,4,8),(24207,4,9),(26857,4,10),(23883,4,11),(22940,4,12),(12205,5,5),(24163,5,6),(25206,5,7),(24285,5,8),(24884,5,9),(23689,5,10),(24791,5,11),(25344,5,12),(11716,6,6),(25215,6,7),(23572,6,8),(24911,6,9),(23030,6,10),(25306,6,11),(26221,6,12),(11820,7,7),(25093,7,8),(24416,7,9),(26041,7,10),(24747,7,11),(24148,7,12),(11938,8,8),(24649,8,9),(24086,8,10),(25096,8,11),(25900,8,12),(12474,9,9),(24121,9,10),(24949,9,11),(24756,9,12),(12451,10,10),(24316,10,11),(25624,10,12),(12258,11,11),(24148,11,12),(11554,12,12),(0x4841b,12,25),(84648,12,39),(0x11269a,12,43),(0xb320a,12,44),(0x2c6a4a,12,48),(0x25403c,12,49),(0x1a9715,12,50),(0x167e0e,12,54),(3676,12,55),(0x201ad,13,46),(0x30513,13,53),(0x23fda,13,55),(64943,13,56),(65306,14,48),(0x6c63b,16,56),(28756,16,58),(39251,19,58),(0xc900f,20,54),(0x8f518,20,58),(0xbf528,22,43),(53758,22,54),(0x20954,22,58),(0xa7380,23,58),(46274,24,25),(0xab975,24,36),(19256,24,39),(0xfebec,24,43),(0x9a7fd,24,56),(4760,25,33),(0x3f33e,25,56),(0x72ca7,26,58),(0x21a97,29,29),(0xc4ac3,29,36),(0x65b2f,29,51),(0x8c831,29,58),(0x40186,31,43),(0x19fb6,31,58),(0x153b2a,33,36),(19712,33,39),(34099,33,45),(0x19ca0,33,54),(0x1278c4,36,36),(0x290f58,36,43),(0x1bcc68,36,46),(0x2b604d,36,49),(0x40a21,36,56),(0x32229,37,56),(41724,39,43),(10701,40,56),(0xb1f5e,43,46),(0x1308be,43,48),(91019,43,52),(0x6006c,43,55),(0x18cc8,43,56),(0xc620d,44,56),(0x99a0a,45,56),(0x48ad8,45,58),(0x4a287,46,48),(0x31331,46,54),(0x12f282,46,57),(0x9a731,47,48),(0x8bb1f,47,51),(0xb9800,47,53),(21619,47,58),(0xb510b,48,49),(0x3d5dc,48,50),(0x26f37,48,53),(23279,48,54),(0xf0556,49,55),(0x1a49f,49,56),(0x77877,53,53),(0x50720,55,55),(0x1b7d1a,55,56),(0x41297,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2689,![6,26,-16,0,13,13,-8,-40,-17,-4,15,26,20]),(306,![3,-19,-34,2,24,-8,-13,11,5,-18,40,-15,-6]),(906,![27,-25,14,15,40,-18,-38,22,-28,2,-35,10,40])]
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
theorem conclusion : AffineWireTree.Solves t8285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8285

namespace W113Vega13.C00.N8287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3703034bfbad3b26,0x110101020011,[.raw 2 0x35ddff5 19 0x5380537052b0a24021f061d02190f0f013202]⟩,⟨2,0x6cfabba8d08e01c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x89f8ca335f985f0,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0xc676b71f0edf814,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x6373d335dca2a26,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ab666de5379daac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x55f00ec8eedf0e0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0xf6a0a5993b50478,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0xa2e57dab424ac9e,0x120010001111,[.raw 2 0x37f7f55 27 0x13502053823370f36053328300f2f0a2e02200e1d0a1804152d17]⟩,⟨2,0xcf4e6152ec5df1e,0x1001010121100,[.raw 2 0x1f7775f 19 0x1320205380537052b0a24021f061d02190f0f]⟩,⟨2,0x3564a5444905b76,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380537052b0a24021f021906180f0f012c02]⟩,⟨2,0x4aae0d4bd7afae8,0x1020010101110,[.raw 2 0x1ff7757 35 0x13701350130060a380f361934053305300f2f0f2e201d021c1218021602150412501b]⟩,⟨2,0x2c466ac6d89d222,0x101101210001,[.raw 2 0x375ddfd 35 0x2d3605342d330a2f052d502b022a0220101d06180e1708130812781b01370135013006]⟩,⟨2,0x575c62145e63738,0x101101211001,[.raw 2 0x375dd7d 19 0x533052c052b021f021c021804120f0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8287.length) := [(0x204e9fcae2eacc,0,39),(0x20c29819bbb76afd8,0,43),(0x939c861018b4e3b0,0,54),(0x7fdaa1acc0c1332e,0,55),(0xbabf1bedd5b0d67e,0,56),(0x1a4e6d738bb0f23c,1,46),(0x34e06c30e60538c,2,39),(0x35710f0a83be380ac,3,36),(0x134fdaeed8ea7b80,12,19),(0x119be69b9233d666,12,39),(0x192de6c31b01b8bd4,12,56),(0xf87a95c345a4274,13,51),(0xcffdf312fa0bb0,14,14),(0x168ff0f4658f046,14,39),(0x15958c663de2a22c,14,51),(0x481d36c7d6e9e32,14,54),(0x12f837abd2cac040,17,43),(0x4b75df4dce76fca2,18,43),(0x3aa89e15695f7846,18,50),(0x34050d9c66b2c6ce,18,51),(0x52402cfe1fb1f382,18,55),(0x52b796115afc9d40,18,56),(0x3ae6cf032972638,20,46),(0xdde247a118db800,22,25),(0xf7e107a5b92e04,22,39),(0x38a7987d11ff146c,22,43),(0xe43545d511aaa3c,22,45),(0x2321bc825afabcec,22,51),(0x18c56465b67c3b8a,22,53),(0x223bbd956b3dd6de,22,54),(0x559c8e86119f79ce,22,55),(0x33fccb429e301894,22,56),(0x6920477b70e2074,23,48),(0x1f4a97b472b154d6,24,43),(0x15c0ecb34f3235f0,24,48),(0x83f580a7608ff32a,24,54),(0x9bf3de646a0d264,25,33),(0x90da5766a046270,25,48),(0x16a07632d6ca4ef6,26,51),(0x2237a64b70e42cec,27,54),(0x1ca869c14e0aacd4,29,29),(0x13b41779e8af26340,29,36),(0x208a3dc4c1c4c62,29,39),(0xb2651e6e9f8ee4a2,29,44),(0x791087e7350d1488,29,46),(0x866bb94cdbcf765e,29,51),(0x27bf356e5c09a89e,29,53),(0x3ed71889492cc756,29,55),(0xab80195b0ca9ccb4,29,56),(0x57f74c36f4db9f68,30,36),(0x1b0a52ff1accf466,31,51),(0x675d18bc7ce2e0da,31,54),(0x7b1827e6e7249a6c,32,36),(0x6e81ca25d7005f70,33,36),(0x5ffc22427e39bd0,33,39),(0x271c51e7b34176e,33,43),(0x1d14c8e54c569ba,33,51),(0x6ed87b88d0afde,36,39),(0x76df07e64446a4d2,36,43),(0x131324b0e36d91d7e,36,49),(0x6e3fb600506de7f0,36,53),(0x18fba07a66d8f998e,36,55),(0x8fc4a42dfe74ade,39,46),(0x3f9f4644a05096,39,48),(0x482bdfd8fbb0ef5,39,51),(0xb1ca773bb0fe143,40,48),(0x27ca919650517e3e,43,46),(0x1a1d799377d8539a,45,48),(0x25df9f404b729ca2,45,53),(0x3afa4c4af17e307f,46,48),(0x206846b0d9e17680,46,49),(0x21dff4d614448000,46,55),(0x338d1674d7ff532a,51,53),(0x4bd237762d02c2c9,51,56),(0x62d133e3211c0121,53,53),(0x29452029d20b5dcb,53,55),(0xf0c32b32d1bf1d80,53,56)]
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
theorem conclusion : AffineWireTree.Solves t8287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8287

namespace W113Vega13.C00.N8289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,33735,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,8386,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18b54,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,33913,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x19bc7,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,79103,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013502]⟩,⟨2,0x1e453,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,5803,0x120010001111,[.raw 2 0x37f7f55 25 0x1350205390f37053605321430052f052e061d021802151415]⟩,⟨2,63022,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020139020104]⟩,⟨2,1356,0x1021010100110,[.raw 2 0x1f777d7 12 0x13702090401390135013006]⟩,⟨2,70908,0x120101010001,[.raw 2 0x37dddfd 12 0x13902013701350130020908]⟩,⟨2,0x2a0ed,0x110101020001,[.raw 2 0x35ddffd 8 0x139020132020104]⟩,⟨2,9489,0x110101020011,[.raw 2 0x35ddff5 8 0x139020104013202]⟩,⟨2,42101,0x1001210101110,[.raw 2 0x1f77757 12 0x13801350130020c08013902]⟩,⟨2,37469,0x1021101110000,[.raw 2 0x1f5d5ff 25 0x5390f37053605321430052f052e061d021802151415013502]⟩,⟨2,6108,0x10110200110,[.raw 2 0x3dd7fd7 24 0x13901380137013501300a0136013501330130012b040c0c]⟩,⟨2,34992,0x10110201110,[.raw 2 0x3dd7f57 20 0x13901380137023502300a01360133012b040c08]⟩,⟨2,70740,0x1010010201110,[.raw 2 0x1df7f57 36 0x137013501300632394b383236643401963301e12b062a0428461d1e191e185a1203c219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8289.length) := [(3014,0,0),(3777,0,1),(5932,0,2),(5494,0,3),(7744,0,4),(6341,0,5),(3242,0,6),(5545,0,7),(5378,0,8),(3770,0,9),(4175,0,10),(4896,0,11),(4153,0,12),(0x3d7e30,0,43),(0x19cb43,0,48),(0x105c69,0,54),(0x39ed45,0,55),(2555,1,1),(5755,1,2),(5397,1,3),(3799,1,4),(4886,1,5),(5769,1,6),(5094,1,7),(6871,1,8),(5619,1,9),(6722,1,10),(6487,1,11),(5878,1,12),(2173,2,2),(5378,2,3),(3576,2,4),(4325,2,5),(7932,2,6),(6249,2,7),(4483,2,8),(7445,2,9),(6103,2,10),(5458,2,11),(5984,2,12),(0x2e030f,2,48),(0x174df7,2,53),(0x8b69e,2,54),(2674,3,3),(5458,3,4),(5387,3,5),(5400,3,6),(5409,3,7),(5360,3,8),(5392,3,9),(5431,3,10),(5404,3,11),(5394,3,12),(0x180399,3,36),(0xb19ce,3,47),(0xda38f,3,51),(3463,4,4),(4733,4,5),(5556,4,6),(5839,4,7),(4276,4,8),(5400,4,9),(5689,4,10),(5028,4,11),(4800,4,12),(2273,5,5),(6781,5,6),(6100,5,7),(4537,5,8),(6529,5,9),(5892,5,10),(5573,5,11),(5751,5,12),(1748,6,6),(4983,6,7),(6802,6,8),(3896,6,9),(4089,6,10),(5614,6,11),(5159,6,12),(3277,7,7),(4773,7,8),(5331,7,9),(3746,7,10),(4645,7,11),(4657,7,12),(2920,8,8),(6039,8,9),(6739,8,10),(5662,8,11),(6332,8,12),(2604,9,9),(3963,9,10),(5646,9,11),(4664,9,12),(3121,10,10),(5873,10,11),(6388,10,12),(2609,11,11),(5199,11,12),(2682,12,12),(8669,12,24),(0xbfaad,12,49),(0x5ce36,12,50),(0x1ad214,12,51),(0xd76bf,12,53),(0x218a5d,12,55),(0x1dab8,13,46),(0x32c2e,15,48),(0x1f22f,18,50),(0x2e609,18,51),(9344,21,48),(0x22f9c,22,43),(53755,22,48),(0x5be60,22,53),(0x5a388,22,54),(0x4c0ce,24,25),(60668,24,36),(26297,24,39),(0x81a0d,24,43),(0x70616,24,48),(78436,24,54),(16732,25,33),(0x248ea,25,51),(0x86a0d,26,53),(17031,27,48),(0x43207,29,36),(0x432e6,29,43),(0x4928e,29,51),(22577,29,52),(76016,29,53),(0x4c999,32,48),(0x131f81,33,36),(16007,33,39),(0x1b8c4,33,43),(54284,33,53),(0x5b522,33,54),(0x3ff76,33,55),(0x1dc235,34,48),(0x11ba1b,36,43),(0x6508e,36,46),(0xf2aab,36,49),(0x20bdaf,36,50),(0x9dc9a,36,51),(0x22f2e6,36,53),(0xafbba,36,57),(0x12fef1,43,46),(0x23e41,44,52),(0xeb843,46,54),(0xaa785,46,55),(0x4ba89,51,54),(72732,52,54),(0x3303c,52,56),(0x87844,53,55),(0x16e213,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(250,![3,11,3,0,7,-1,-15,-33,-18,21,2,40,33]),(1072,![16,-10,-32,0,21,-8,-13,-19,12,-26,40,-6,3]),(552,![38,-33,-7,0,30,4,-9,20,-40,-1,-27,-4,4]),(79,![26,36,-30,0,-10,-12,40,1,-24,26,11,-21,3]),(4697,![2,1,1,0,2,0,-1,-1,-3,1,-3,3,4]),(1075,![16,11,12,0,16,4,-13,-6,-30,10,-31,27,40]),(209,![17,3,-14,0,24,-9,5,-28,12,-40,18,9,13]),(605,![29,-17,-16,0,35,-1,-15,8,-7,6,-21,-5,-40]),(806,![30,-29,-40,0,-17,-32,38,16,-20,30,25,16,19])]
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
theorem conclusion : AffineWireTree.Solves t8289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8289

namespace W113Vega13.C00.N8290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x205f1d370de52c1aa,0x1002010101110,[.raw 2 0x1ff7757 29 0x139020f360a340533053205300f2f0a2e0221101d0818021602122d19]⟩,⟨2,0x31bb42522fc772d6c,0x1210101110,[.raw 2 0x3f77757 10 0x1380135013006012f02]⟩,⟨2,0x163fc0761895e18d9c,0x2001010101110,[.raw 2 0x3f77757 6 0x13902012f02]⟩,⟨2,0x5031e25057deb10b4,0x1001010201110,[.raw 2 0x1f77f57 38 0x1390202c534058a3302c52f05bc2e02f72d022a1c290f28058a2401aa2101962014190af819]⟩,⟨2,0x240b7a4715ce65e9d4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x4c1f3b4e96d288d20,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x463514948e00865d8,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d0205370a330a2e01270a240a230821021e02121e13]⟩,⟨2,0x964caa61fdb8dd0b4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013002]⟩,⟨2,0x80dd47c89cd938840,0x110121010001,[.raw 2 0x35dddfd 25 0xa3605340531052b1e240221021d02190218020d0f15013902]⟩,⟨2,0xabd80ac9f35396cae,0x112101010001,[.raw 2 0x35dddfd 29 0xf360a340533053205300f2f0a2e0221101d0818021602122d19013902]⟩,⟨2,0x692ad57361c157b60,0x1010010201110,[.raw 2 0x1df7f57 34 0x13701350130063738053632341e33052f192d1e2b01280a20141d0a132012018719]⟩,⟨2,0x36fc765f4fb8f654,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x62fd7f59208936c22,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x60ce01923073860e6,0x110101201110,[.raw 2 0x35ddf57 23 0x5370a330a2e01270a240a230821021e02121e13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8290.length) := [(0xf8043938c483487cc,0,49),(0x83061baefa671a9cb6,0,55),(0x572da3b48d949a3db0,3,22),(0x445fb9e616602a2942,13,47),(0x6cc5f35ad94e68d3c,13,48),(0x19a393e0620c06cab2,13,57),(0x13bcb114699782848a,14,51),(0x29ede04b2c13b14612,14,55),(0x25fcf86c020695efb8,14,57),(0x12fc24d2a041b9fa4,15,53),(0x55434cc003aafdea0,17,57),(0x2ad2255962f3736456,18,43),(0x3cb6fbd076bdb1006e,18,47),(0x18ab36a773e8c1b526,18,51),(0x36d6dfad6815286410,18,52),(0xa58a8bce7b2af4e4,21,36),(0x55f2d7c7c49de2ae60,22,36),(0x25803f19e8c6b987d4,22,43),(0x5b8818b1e36d4b286,22,53),(0x387d4afd5d1701fec4,22,54),(0x1b8b7c74945fb18c5e,22,55),(0x12fc24d2a041b9fa4,23,53),(0x138652d9044285001e,23,54),(0x137d45537b12a3d458,24,25),(0x14239475d23d1029f70,24,36),(0x245c6e7c51fec58698,24,43),(0xf5fda3fd0fb46a906,24,45),(0x28d5ac0401695f9c4,24,49),(0xe28d5b92f6dd34c8c,24,51),(0x49a89f7df282ad9e2,24,53),(0x389dc63cc49afec08,24,55),(0x2647a0184e0c47d20,25,33),(0xdf60615a731cdb142,25,47),(0x1fed58edae3fd230c,26,36),(0x1f27e305df13235d58,26,47),(0x6e3cf9cf121094cafa,26,48),(0x631923895b14836b14,26,53),(0xaafa80addde82469a,27,51),(0x56c77962b93b7578a,28,47),(0xd4020cdedda346bde,28,48),(0x4be2f2d2ac47080d4,29,29),(0x4fe13cb0efd1e04bf8,29,36),(0x15c5ce8aac7705b88,29,39),(0x20e563e9a56b34c358,29,43),(0x251663940bb6b6c340,29,54),(0x85f3c3913cc751e78,29,56),(0x169acb30f815de6060,30,47),(0xa2d13ed097e0ed052,31,52),(0x1917bd7b6ae7460bb6,31,54),(0xecd409aec2d3c6a92,31,55),(0xb5115aa7d2dd8fc8d8,32,36),(0x638938043821f6252,32,46),(0xd839aed117a8c8bc,33,35),(0xa90c6e4b6a8d466a60,33,36),(0x3ddfa03c580aca7a90,33,43),(0x34dac37e1bbf718a28,33,47),(0x74b34aa5a97400b96,33,48),(0x247ed5021824ea7930,33,54),(0x2cb4b61ed94b435604,33,55),(0x13a0e48d9fcd62cbc,36,38),(0x67f04c47c4853593b,38,46),(0x616f53221af80ceb9,38,48),(0x70da93302eda90d92,39,52),(0x34592c2e0b9eedc20,40,46),(0x31daa994c3f40a200,40,48),(0x44a7e307f99853eb5,40,52),(0x6b856c78f1576d3b,42,46),(0xb12c003a40e2375b,42,51),(0x6d34b05806cc99e670,45,45),(0x3eee9139c7e6928b27,45,46),(0x278560f445196045e,46,52),(0x4967ab0a90371ccddd,47,53),(0x3eac8cdfbbdf275be9,48,49),(0x3d8677b0531ca10fb7,51,52),(0xa432ba2a1d83781d9,51,56),(0x6f4e4bf21b92bed5e4,52,53),(0x10c20f235bc534deda,52,54),(0x1c020374188cb59a3e,55,56)]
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
theorem conclusion : AffineWireTree.Solves t8290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8290

namespace W113Vega13.C00.N8296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3227896391b9e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x49276e973efe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbe8bc7fa02c8,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x46abdd452fcf0,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3a01293c240a210c1d550b013202]⟩,⟨2,0xedd74091daa0,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,0x1323db9f5de14,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0x6f759ac4ff86,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0xcebbf9a89cc6,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,0x1a562085de8e4,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x20613e472eee8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1399e4341b404,0x1021110101100,[.raw 2 0x1f5775f 21 0x5340530052f052e052c0418021604140f11013a02]⟩,⟨2,0x6e5147dba5c6,0x120001010011,[.raw 2 0x37fddf5 21 0x13a0205340530052f052e052c0418021604140f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8296.length) := [(0xaef825cf3ab32,0,52),(0xb982998159a86,0,54),(0xb67b24898342,1,39),(0x1483c08f6a713c,3,12),(0x2092ff4b0154c,3,14),(0x3f584a935caec,3,22),(0x20795959f1847e,3,47),(0x43f6032c9e6bb4,12,12),(0x2e9172b4b197c,12,18),(0x47c06cbbf7d5c,12,22),(0x673700b9a4e54,12,51),(0x32299675f6d78,14,14),(0x32fa6f1866b84,14,43),(0x464a967da892c,14,46),(0x44526e4cd37f6,14,51),(0x20b93bd9246b4,14,54),(0x4fc14024c0ce0,14,58),(0x10ad33b0c35ea,16,51),(0x17661b760af04,18,22),(0x4f5b97757e290,18,45),(0xc80c2a27910fc,18,46),(0x7b024a741c67e,18,48),(0x55f12c8cbe802,18,50),(0x5c39cc6864080,18,53),(0x6be225c9ca05c,18,54),(0xca4dbd4fc10e6,18,58),(0x2708d171dd6d6,19,53),(0xc68039f1d5e7c,20,36),(0x566bae3e904,20,39),(0xea5b2f054c14c,20,46),(0x2c4c925bb8130,20,51),(0x7f48d1822a1e0,20,53),(0x1becab33c5738,20,58),(0x86777ba264854,22,44),(0x23e0365dfbeae,22,45),(0x5ec8fde2ff84,22,52),(0x5fab2712e5fda,22,54),(0x7c27efe2138fa,22,58),(0x1a4c99ed49f8c,23,46),(0x80c6cc701b4e8,24,36),(0x39c7293e28cae,24,44),(0x3518844a904b8,24,45),(0x1272e2ea644fe,24,46),(0x445ce5ba12106,24,52),(0x3365ad6709ec2,26,43),(0x4b2aa4a906f5e,27,52),(0x699118ad7630c,29,36),(0x7b519531e704,29,39),(0x7857e02dd362,29,44),(0x31fe7c8046fbe,29,46),(0x43b2e9ebdeece,29,51),(0x9a3bfb3e389d6,29,52),(0x2ed70cf572e40,29,53),(0x1a0d40e49ecd6,29,54),(0x16143ba0536398,29,58),(0x6ef74c56e6ca4,30,36),(0x222866871204c,31,31),(0x277b091eb2394,31,46),(0x13aaf976e5d7a,31,52),(0x168ed775f38b2,31,54),(0x3511001caf250,31,58),(0x5fc65e9bd7418,33,46),(0x5d2448f818c78,33,54),(0x14e9e4407c89ae,36,49),(0x222dcf02bc9924,36,51),(0xea055ff408b8,36,54),(0x1a450262a3a232,36,56),(0x2220f9ea6be302,36,57),(0x30dcb6fb5796ac,36,58),(0x8a6679f43133,42,46),(0x923e2ba1c45d9,43,43),(0x26cb47fe235ef,44,51),(0x3b66ccba77753,44,53),(0x59b087eaf5cb3,45,53),(0x94dd343b522c4,46,47),(0x13eb6e79c35b4,46,48),(0x12e23b1cdfa7e,46,53),(0x1c491d4b616e3,53,54)]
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
theorem conclusion : AffineWireTree.Solves t8296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8296

namespace W113Vega13.C00.N8297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2130f,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,4512,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,73280,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,82339,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0x18b95,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,17912,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138020104]⟩,⟨2,53808,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013802]⟩,⟨2,0x350a2,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,16180,0x1001210101100,[.raw 2 0x1f7775f 8 0x13a020138020104]⟩,⟨2,3049,0x1001210101110,[.raw 2 0x1f77757 8 0x13a020104013802]⟩,⟨2,15463,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,14533,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x1fdbd,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,30642,0x110101201110,[.raw 2 0x35ddf57 30 0x55334b2e092701822401822340210420041e04150412081001f517012d02]⟩,⟨2,55961,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,47358,0x110010201111,[.raw 2 0x35f7f55 14 0x1360134012e020102000a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8297.length) := [(15503,0,0),(30984,0,1),(31612,0,2),(31025,0,3),(30979,0,4),(31158,0,5),(31089,0,6),(31328,0,7),(31275,0,8),(31041,0,9),(30497,0,10),(30967,0,11),(30922,0,12),(0x5cddf,0,46),(0x2879fe,0,54),(15581,1,1),(30086,1,2),(31183,1,3),(31263,1,4),(31030,1,5),(31195,1,6),(30560,1,7),(30889,1,8),(31153,1,9),(32231,1,10),(31425,1,11),(31398,1,12),(15127,2,2),(31197,2,3),(31157,2,4),(31335,2,5),(30897,2,6),(30862,2,7),(30668,2,8),(31181,2,9),(31885,2,10),(31117,2,11),(31695,2,12),(15560,3,3),(31028,3,4),(31078,3,5),(31078,3,6),(31161,3,7),(31119,3,8),(31074,3,9),(31040,3,10),(31082,3,11),(0xb4096,3,12),(0x26a54e,3,47),(0x38bdf,3,49),(0x98b53,3,50),(0xbaec5,3,52),(0x66c7d,3,57),(15620,4,4),(30975,4,5),(31150,4,6),(31045,4,7),(31176,4,8),(31022,4,9),(30970,4,10),(31136,4,11),(30937,4,12),(15572,5,5),(31041,5,6),(31239,5,7),(31112,5,8),(31099,5,9),(30823,5,10),(30975,5,11),(31070,5,12),(15550,6,6),(30979,6,7),(31054,6,8),(31078,6,9),(31282,6,10),(31152,6,11),(31087,6,12),(15527,7,7),(30926,7,8),(31139,7,9),(31323,7,10),(31033,7,11),(31337,7,12),(15461,8,8),(31100,8,9),(31486,8,10),(31154,8,11),(31264,8,12),(0x1d1cb6,8,46),(15549,9,9),(31016,9,10),(31062,9,11),(0x64f91,9,12),(15218,10,10),(31100,10,11),(30505,10,12),(40044,10,43),(15572,11,11),(30959,11,12),(0x2d8d48,12,12),(2880,12,26),(0x27937,12,29),(0x27f859,12,43),(0x90c71,12,45),(0xd78e1,12,54),(18687,18,49),(0x31549,18,50),(82853,18,53),(0x20852,18,54),(0x1c73f,18,55),(0x33b97,18,57),(33664,19,53),(29119,19,55),(15958,22,39),(0x3df98,22,43),(0x1dd5a,22,52),(0x1475aa,24,36),(0x32294,26,54),(11559,27,46),(0x83f75,29,35),(0x1c95e,29,51),(0x59404,29,52),(0x5f0c8,31,46),(29032,32,46),(0xb3bea,33,36),(0x461fc,33,46),(0x142fa0,35,58),(0x4b01d,36,36),(24516,36,46),(0xc0931,36,49),(0x8d5d5,36,51),(0x101685,36,53),(0xcc2a7,36,54),(0xf98a7,36,56),(0xaa8a8,36,57),(15851,39,50),(21463,39,55),(0x1424ef,43,46),(88203,43,49),(0x92412,43,51),(0x17ae3f,43,54),(9538,43,55),(0x50427,45,53),(31804,45,54),(77455,46,46),(0x2c96c,46,47),(0x170ce8,46,53),(0x971f4,46,56),(0x9f5c3,46,58),(0xa8fa3,47,51),(0x9c28b,48,54),(12934,51,53),(0xab433,51,54),(0x2b6a9,51,56),(0x55e79,51,58),(0x156880,52,58),(0xb8830,53,53),(0x506ba,53,54),(0x226da7,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39246,![0,1,4,0,1,0,-1,-4,-3,2,-1,4,4]),(1812,![15,-31,-40,4,6,7,-4,-15,-15,4,38,5,23]),(1760,![22,-40,17,-1,-8,13,-10,15,-5,0,-23,-14,7]),(61582,![3,1,0,2,1,-2,-2,3,-4,-2,1,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t8297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8297

namespace W113Vega13.C00.N8298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe7e3280b45737ae87d76a0,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138020104]⟩,⟨2,0x3caebd5daf668045da37e8,0x1001010101112,[.raw 2 0x1f77757 10 0x1390203020206013802]⟩,⟨2,0x98483d95c4ef2a6354072c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x13e3e722ce4f97f0aee16d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25c626c11053cdb956ab8,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0xb720fdbc8c77781c7bcbce,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0xbc07016c7eeff59c8cc4e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0xcde35b885c2ff55c697bfc,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020137020304]⟩,⟨2,0x100141fe6ba41e40d7c2a00,0x110101020001,[.raw 2 0x35ddffd 8 0x138020132020104]⟩,⟨2,0x33b0d3e106209413f26d6a,0x110101020110,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,0x2763433a9438d8c5fb16a2,0x110101021110,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩,⟨2,0x7c746ba7147fdde7f9873a,0x110101010002,[.raw 2 0x35dddff 10 0x1380201390203020206]⟩,⟨2,0x499f50810a294ac8c5d2f2,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380203040139020204]⟩,⟨2,0x19c7cf40f2c9121ff25c4,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x2f3645a1e80bffc0677eb4,0x1001010121010,[.raw 2 0x1f77777 8 0x136020138020204]⟩,⟨2,0xc47ac37e36b2c220f61484,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x10067bad7295ddaaf853e8,0x1001101210000,[.raw 2 0x1f5ddff 32 0x135025039503669341e2e322c4b2b0128642364223421141f1e16141001cd1b]⟩,⟨2,0x3a44011496621d3da35b88,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3114471d42ad4131822b3c,0x1011011200011,[.raw 2 0x1d75ff5 10 0x139020a020606012b02]⟩,⟨2,0x1620bcb701cea7b95bc6c0,0x1001010101021,[.raw 2 0x1f7777d 8 0x139020304013702]⟩,⟨2,0x2ff421d6f19306e8600fb4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x5f22becf973594af9eeb7c,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8298.length) := [(0x4e92e0040a7769ebbb3ba08,3,13),(0x9ec854ffe5df48fe678004,3,40),(0x5dcb5875369945fea54caf8,12,17),(0x1349c2288fc48c50a4a4368,12,26),(0x1128d72dce275c0085aaae4,14,14),(0x50ef363985309f408a9b0,14,39),(0x644cc14c119f6491e57af8,14,54),(0x35f82f26ca9761fbf9900,15,43),(0x1d8076b23c9a6b6057c2e0,16,24),(0x952992afa3b5fc9f43f1b0,17,43),(0x5b7a2fa42404fc5d41d080,17,46),(0x10ce2842e607f24a6551c,18,47),(0x1f57e12bd8c8f31e6a13d84,18,54),(0xe43a068550a15759bc0c58,18,55),(0x3982d7e8863e2c4c152a6b0,20,36),(0xd0654feb5c51ed3f7da68,20,39),(0x1e92d1b52b5374c15835da,20,53),(0xa2444e6cf6828880e05398,21,57),(0xe0049672aa471a041bd48,22,39),(0x1f698b340efdebc3900c5f0,22,52),(0x1037d1ed0ac16db69ba9758,22,54),(0x40ffdb55a1cc49fcfb3350,24,24),(0x3b0b884752e3ef6c092bc08,24,36),(0x16e2b70be4fd054bdf3508,24,39),(0x2e4ff8790ef9078e71b0014,24,46),(0x73e42aaa605e0393356eb74,24,52),(0x27b7872c5260b9c3add285a,24,53),(0x670f12c6ac4b1381f9cca44,24,54),(0x31bf1f60888d596899c378,24,57),(0x38b8de38c124266c8eb590,25,57),(0x1f34571ff6aa118d72677d8,26,43),(0x1ede7d515675e4774e3b244,26,54),(0x2462bf03a1703a2b16a2af4,26,57),(0x245ad4b4e52fe21805e8c5c,27,52),(0x3a262242e0162ce359aa4e,28,53),(0x4527578f0528fb16b13a4,29,29),(0x24f53c4ec7a4e8cb146b98,29,39),(0x11468cf6b2f05098f14c028,29,47),(0x15822fc3a0d41cccf45cbce,29,53),(0x19d332b0e3ea6249b438b68,29,54),(0x32cfd2a2d12bb9085643f6c,29,56),(0x14edb6caaf92e2d06823eec,29,57),(0x1d0f5984708f587d99e1ea0,31,49),(0xbdd1064331a7a7acf0b4e0,31,52),(0x1f6da0238217d89f07b89e8,32,36),(0x336863a635da6916039855c,32,46),(0x2295bb0bf83e2733abba6ec,32,48),(0xdb46326443ab9df6118f0a,32,53),(0xb9409b23d46ba066314278,33,33),(0x211146e382a565d9f0bbbc,33,39),(0x56fc141c571d7f0369399c,33,43),(0x45405777c1dee11afdb24,33,47),(0x2b782ebce5dcac2f26c65e,38,46),(0x21b2bdbff6aee010e43eb3,38,48),(0xafaf01d148afe704d21408,38,57),(0x1a2cf98aeb0358f8f3d648,39,51),(0x2d68de354442ef5efdf272,39,52),(0x48d49fa757a4fc119ad5bc,39,55),(0x28eaca1fb410e5288417b2,40,56),(0x25926fa86b72385f1997d2,41,53),(0x37aac6ae7937522016d9fe,42,46),(0x3f638ea0caa898e0d713e2,42,54),(0x10e18587d7cf030157cf632,43,43),(0x24974152eaf6ce3facc49e6,43,55),(0x29802a858178895d0d6a5a3,47,47),(0x2e0b908a64ab6e71e4180a0,47,49),(0x3b58a3f9c342357249cdd7,48,49),(0x20ffafcd0d08dd7b88787a0,51,53),(0x17fefa0445e46c2005363af,52,52),(0x24cf34805162cb5f636eec,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8298

namespace W113Vega13.C00.N8299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7ef6b3735f8dd15bba02,0x2001010101110,[.raw 2 0x3f77757 6 0x13802012f02]⟩,⟨2,0x1c3a3e1be0828606773cc,0x1001010201110,[.raw 2 0x1f77f57 38 0x1380202c534058a3302c52f05bc2e02f72d022a1c290f28058a2401aa2101962014190af819]⟩,⟨2,0x245698a9abea34f73e56,0x1002010101110,[.raw 2 0x1ff7757 23 0x138020a340530052f052e052d081d02180a090a031413]⟩,⟨2,0x27fac11a61bb3bd4a3da6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xa3d437d379ebfd1ce86e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x9281c4a7842cf224d5b4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0x5f639f037fb54f372500,0x110101210001,[.raw 2 0x35dddfd 38 0x2c534058a3302c52f05bc2e02f72d022a1c290f28058a2401aa2101962014190af819013802]⟩,⟨2,0xa293c70e97d89d6701c8,0x110121010001,[.raw 2 0x35dddfd 25 0x28364134052f052d01285a2402210220141d08183c15013802]⟩,⟨2,0x5967fd9e3869b188bf2a,0x112101010001,[.raw 2 0x35dddfd 23 0xa340530052f052e052d081d02180a090a031413013802]⟩,⟨2,0x6cdf1745d5a2a3dc798a,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x10a8d124edad0547389c8,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020137020304]⟩,⟨2,0x57e30f8bff8f7c2d5eb0,0x110101021110,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩,⟨2,0x25a8c9062d5f9bb7ebbe,0x201010101110,[.raw 2 0x3f77757 10 0x138012c012b06012f02]⟩,⟨2,0x271602166aa9cc37d5a8,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,0xb4c5cf2d111ea9e080c6,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x1ffedd09af757670288,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020304013702]⟩,⟨2,0x975163672e15e7e1882,0x110010201111,[.raw 2 0x35f7f55 14 0x1360134012e020102000a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8299.length) := [(0xb90f7d0e485210273400,3,33),(0x72eb4ec11488cb3c0cae,3,40),(0x400d4feb92a515390a8d4,12,13),(0x2410064b6b78d2d274eb4,13,47),(0x15c70fa194e07282abe6c,14,54),(0x5906cbcc512ff5fa7bc6e,14,56),(0x23891916fa9096d054c8,15,46),(0x94724fd588e722f1a41e,16,47),(0x1e0d9a68b9fcd77a10144,17,47),(0x888b19d1e70756a6768,17,51),(0x26b1e69b7763ec4abebf6,18,43),(0xc1852325253d75e60e3a,18,47),(0x4452962582ad9726db14c,18,49),(0x8362c21362f1f0bf6ec6,18,51),(0x9b910c1ac33a8423c3e8,18,52),(0xe49e40cd3441707e1662,19,43),(0x1d3188e2d2f77f197ea6e,19,47),(0x320f8c9753fa6cdf2ee,19,53),(0x23726395888132d2310f4,20,36),(0x2e88bf202e420c2fd81f2,20,46),(0x17a93aa34557104aec28,21,46),(0x102073d216686d5b46830,22,36),(0xe904b55d7029960ac2c,22,39),(0xa20cd5e5c2257c56dcda,22,47),(0x4ee519244536ed7e9aca,22,49),(0x2d264d2d5fe4ae5802468,22,52),(0x3b5af1306b31531cb1ad0,22,54),(0x859d5176aa7d9353aad8,23,48),(0x101186372273de6ab3278,24,25),(0x14f358c9951991bc168a74,24,36),(0x14e6c7a5e2cde6741597c,24,45),(0x4372ae7184b7edb4e30bc,24,46),(0x2bb5c33ce4a827ae14070,24,51),(0x5b0ff8ae232f5c854cb08,24,54),(0x5beded7948b7dc6df33b8,26,36),(0x12a785580a9a02578dc6c,26,47),(0x8b47c939330ee80f76d4,27,36),(0x19a8f5486e772cacc1f0c,27,46),(0x32f84946c945689e5f70,28,47),(0x38c14b22d992809656e4c,29,36),(0x5a44e39ef11904d4440,29,40),(0xd65cc3caa39468b369a,29,41),(0x2668024438957c8fec898,29,44),(0x43dbc5a2770e5fe7d9e,29,46),(0x7af8821f7d2439e31a6c,29,52),(0x28255fbdf35780b298718,29,53),(0x3744fa1c7ee878f071832,31,52),(0x5c4d418dc97b72f882b1c,32,36),(0xcaa57d3dcbb4d3bd5248,32,46),(0x33b170583ff7b90de0f96,32,47),(0x17fbe4a1a5ea9efc99820,32,48),(0x72171ecb188daf5222d9c,33,36),(0x16723b295e6c40bc59060,33,43),(0x1424de79a2931168047d2,33,46),(0x519dd375b2fcc996329c2,33,47),(0x7f9aa72df7af7f328474,33,54),(0x7bb9cb469e543a95d958,36,38),(0x84cc37f8b926f95494e8,38,46),(0x9e9ce271db16d8d0043,39,47),(0x4d49e2cda38a2bb1ede7,39,51),(0xdfe98ee9e096e98f1d0,39,53),(0x1c86b3e68e852025bdce,39,55),(0x5ac2fd7c57d36e927783,40,45),(0xa221bcaf6e9a6ee2854,40,48),(0x965a3a45619815f2f58d,40,52),(0x1117d0ad834865dd84e3,41,46),(0x533b043d4e7a80e49463,41,53),(0x467434766e4dfad2c361,42,52),(0x1a0530cb613d5c76cb269,43,43),(0x42b44cf9ad032f3fe59cd,43,51),(0x132373e56ab65aa40f668,46,55),(0x16ef662f341ffc76f0796,48,48),(0x1896b0ab34e8790dc7926,48,49),(0x2679fdd02714c1ac217b,48,51),(0x87f25675a0501a27efa06,55,56)]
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
theorem conclusion : AffineWireTree.Solves t8299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8299

namespace W113Vega13.C00.N8300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2186c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,64028,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2af45,0x1001020111010,[.raw 2 0x1f7f577 19 0x136021434052f052e1424061b021802171e0f]⟩,⟨2,0x33bb9,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x32dee,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,12141,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,58322,0x110101210110,[.raw 2 0x35dddd7 14 0x1350134012e020404010a013702]⟩,⟨2,75910,0x1001010201001,[.raw 2 0x1f77f7d 14 0x1370201350134012e020404010a]⟩,⟨2,24362,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13701350134020a04010a012b02]⟩,⟨2,31708,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8300.length) := [(5900,0,0),(11954,0,1),(12110,0,2),(11937,0,3),(11842,0,4),(12056,0,5),(12214,0,6),(12469,0,7),(12261,0,8),(12150,0,9),(12247,0,10),(12068,0,11),(11980,0,12),(5962,1,1),(12084,1,2),(11891,1,3),(12004,1,4),(12028,1,5),(12066,1,6),(12389,1,7),(12164,1,8),(12163,1,9),(12199,1,10),(12132,1,11),(12019,1,12),(5986,2,2),(12249,2,3),(12410,2,4),(12130,2,5),(12020,2,6),(12121,2,7),(11987,2,8),(12018,2,9),(12181,2,10),(12086,2,11),(0x17e9c4,2,12),(0x520dd5,2,36),(0x3564c2,2,55),(5649,3,3),(11461,3,4),(11945,3,5),(11983,3,6),(12704,3,7),(12406,3,8),(12425,3,9),(12236,3,10),(12089,3,11),(12031,3,12),(0x6402b9,3,36),(0x2344c7,3,51),(0x2df6c6,3,52),(0x32d109,3,54),(5476,4,4),(11874,4,5),(12642,4,6),(12685,4,7),(12589,4,8),(12498,4,9),(12187,4,10),(12056,4,11),(11990,4,12),(0xb0698,4,46),(0x6e55ec,4,53),(6002,5,5),(12226,5,6),(12331,5,7),(12177,5,8),(12230,5,9),(12167,5,10),(12120,5,11),(12073,5,12),(5747,6,6),(12023,6,7),(12005,6,8),(11998,6,9),(12109,6,10),(12220,6,11),(12212,6,12),(5720,7,7),(11874,7,8),(11925,7,9),(11876,7,10),(12189,7,11),(12304,7,12),(5964,8,8),(11942,8,9),(12109,8,10),(12127,8,11),(12142,8,12),(5984,9,9),(12116,9,10),(12092,9,11),(12147,9,12),(6000,10,10),(12207,10,11),(12196,10,12),(0x8cc21,10,55),(6035,11,11),(12061,11,12),(6013,12,12),(0xd55d6,12,14),(0x62489,12,16),(19569,12,29),(0x9476e,12,32),(0x117d95,12,33),(0x12eea1,12,43),(0x265880,12,50),(0x10f091,12,54),(68987,18,53),(89951,19,46),(47233,20,36),(2436,20,39),(0x37ace,20,47),(79104,20,52),(5152,22,39),(10295,22,47),(11941,22,55),(0x29061,23,46),(0x14e37c,24,36),(0xbedc5,24,46),(10085,24,47),(0x7c486,24,51),(0xb95a6,24,54),(0x82757,24,55),(0x1cf0d,25,46),(0x44324,26,46),(0x3c122,27,46),(35881,28,53),(16175,29,50),(33601,29,55),(42167,30,46),(0xb56b4,32,46),(41303,32,53),(0x12306b,33,36),(0x3ab43,33,46),(0x4fb03,33,47),(0x7527e,33,52),(0x57030,33,54),(0x41bbc,33,55),(4217,36,36),(4962,36,39),(0x1a4b09,36,46),(0x16768b,36,48),(0x62e7a,36,52),(0x207d4e,36,55),(42860,39,52),(95555,43,46),(0x57f40,43,53),(1494,45,53),(0x1417cd,45,55),(0x2ea2c,46,51),(0x30239,47,48),(0x93aa2,47,53),(0xa8f4b,47,54),(0x143021,47,55),(76168,48,49),(0x39d57,48,52),(0x92411,48,54),(0x2d24d,49,54),(0x54a98,51,53),(0x3c475,51,55),(0x1016f5,52,55),(90020,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9707,![1,3,3,-3,-4,1,0,-1,2,2,-3,0,-1]),(183,![8,-5,1,-25,16,3,-40,0,0,1,0,6,6]),(134,![23,19,6,28,22,10,-3,-40,-8,-6,-16,8,13]),(74965,![0,2,1,-2,-4,1,2,0,1,1,0,-2,0]),(1679,![3,19,15,-16,-40,8,20,-1,13,6,2,-16,-1]),(0x1e0a4,![0,0,1,-3,-4,-1,1,1,2,2,0,0,0]),(1697,![2,3,-14,26,40,9,-11,-13,-17,-17,4,-5,0]),(544,![10,-13,5,25,-3,-15,40,-13,0,0,-3,8,-2])]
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
theorem conclusion : AffineWireTree.Solves t8300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8300

namespace W113Vega13.C00.N8305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4248f5a6e318e2,0x110101020001,[.raw 2 0x35ddffd 17 0x13a01370136012d0224020b0132020104]⟩,⟨2,0x3c76f3b378984a,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013202]⟩,⟨2,0x203aff1bb6f69c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0x45417d203683a0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0xad1453aa9364,0x110101021110,[.raw 2 0x35ddf57 10 0x13a0202020106012d02]⟩,⟨2,0x2e31bebee88fec,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x1498a6dd765fe6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38fa648c623db2,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104013202]⟩,⟨2,0x215567742d3f24,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1d75503c23da92,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,0x1e03fcec166274,0x110121001011,[.raw 2 0x35ddf75 10 0x12c0224020306013802]⟩,⟨2,0x21e91735d6d680,0x110110201100,[.raw 2 0x35d7f5f 25 0x53a05380f2e0a2d052c041f021e0218021014130133020c04]⟩,⟨2,0x2ae7e4f44ef66,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8305.length) := [(0x15b3c9011555930,1,19),(0x133ad041fc70b3c,1,29),(0x8e4b310aba1980,1,31),(0x3d5baee4aabd0c,1,44),(0xfdfdc17fc5eaf8,3,13),(0x121f7c3156a686c,3,14),(0x16943d00a83bc0,3,26),(0x299701db9a39336,3,43),(0x1a395eba254cd38,3,58),(0x1073da18dab30b4,12,13),(0x20a980c8309d1dc,12,18),(0x9b208bdc6aa7ec,12,22),(0xf95225d1b64a0c,12,26),(0x10bde95490fdace,12,49),(0x1b0c10ddbcc1832,12,58),(0xbdcd1aa7859c0,14,14),(0x24960efb08c050,14,16),(0x4cf0c63268f880,14,29),(0x46133a56da8c,14,39),(0x3c8d1b597601f4,14,43),(0x3f8528cb20219c,15,46),(0x7eaae64c3e298,16,16),(0x563d9746285868,16,46),(0x170175f0234b338,18,35),(0x686f93c3a013d6,18,46),(0x6bb006a5b879a6,18,51),(0x2f2ad044e0a092,18,56),(0x16e3dd748aff20e,18,58),(0x33a73e59ff1fc,19,39),(0x5ecd45f55230e8,19,51),(0x4f971ef82c0d20,20,25),(0x398e337732226,20,39),(0x53723d0c2394c0,20,44),(0xba4061d9d5aeb8,20,46),(0x340f7ac5c59e04,20,51),(0x5f3794baa719ea,20,53),(0x5da62fb0c82d3a,20,54),(0x14f2e9717057abc,20,58),(0xff7f5cfdd9d5bc,21,36),(0x40926d9cf52ca6,22,44),(0x45ffcde44775be,22,45),(0x3bd046b474abba,22,46),(0xa0afbc903aaa6,24,39),(0x13f8b636b0b9ef2,24,43),(0x8ae3fc7db35838,24,58),(0x64e48bc8df00f0,26,46),(0x24180bbc368b8,28,46),(0x2adc9ca10399474,29,35),(0xa028bb52bbb94,29,46),(0x4e09c814d97310,29,52),(0xdbda082b7ab7d4,29,54),(0x160ca25784cd96,29,55),(0x18565407db6796c,29,58),(0x177361c37f0ec8,31,31),(0x71e1553387826,31,58),(0x1759b9615d15124,32,36),(0x18cb8aadf7399e,33,44),(0xd9435c59d5c8e8,33,46),(0x2e0eabdb35428b2,36,51),(0x19fd15d04bcff56,36,52),(0x1b0ec63125c5e36,36,56),(0xa28ee0b8f9aae82,36,58),(0x530094fd4938a,39,46),(0x13c53646d9ae68,39,54),(0xe19670c217a85,40,46),(0xf5224e1a8a78cc,44,51),(0x1f64a09224fc5b4,44,52),(0x12b8b8ee8b5160,44,55),(0xd49a3c812e7b51,44,56),(0x29a3b9b056c9a62,44,58),(0xd8d0857f9a7406,45,45),(0x11013256d8ec72f,45,53),(0x77bce2ccbe5332,45,58),(0x55634d1dec2f2,46,49),(0x21ab5a2ab6ca37,53,54),(0xf5b681bc0c1918,54,54),(0x41a7acb3e0dc08,54,58)]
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
theorem conclusion : AffineWireTree.Solves t8305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8305

namespace W113Vega13.C00.N8307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6d2fea7,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x78dbc3e,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013202]⟩,⟨2,0x4cca19d,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x78fe2bb,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,0x43bdffd,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b0a8d1,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x627d5d2,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,0x2319bcb,0x110101201110,[.raw 2 0x35ddf57 24 0x373b3733372e01270a210a20201e0a160a1301a013012d02]⟩,⟨2,0xaf996b,0x111001020011,[.raw 2 0x357dff5 8 0x137020132022404]⟩,⟨2,0x66d47b6,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020138020104]⟩,⟨2,0x16fa06d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x453dfef,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x4659502,0x110110201100,[.raw 2 0x35d7f5f 29 0x53405310f2e052d0a2c052b0a24021f021e0418021019170133020c04]⟩,⟨2,0x5199da,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8307.length) := [(0x259f5,0,0),(0x4b081,0,1),(0x4aa5c,0,2),(0x4afed,0,3),(0x4ae37,0,4),(0x4ab63,0,5),(0x4a9d8,0,6),(0x4ad23,0,7),(0x4a6c3,0,8),(0x4ab3f,0,9),(0x4b476,0,10),(0x4b29a,0,11),(0x4ac95,0,12),(0x1ae2c0f6,0,59),(0x259c5,1,1),(0x4aadb,1,2),(0xb8837568,1,3),(0x4adfc,1,4),(0x4af3a,1,5),(0x4aa05,1,6),(0x4ad2e,1,7),(0x4a80e,1,8),(0x4aa80,1,9),(0x4b16d,1,10),(0x4b10b,1,11),(0x4ad46,1,12),(0x11d0b2e1,1,46),(0x25a01,2,2),(0x4ac52,2,3),(0x4a835,2,4),(0x4ae31,2,5),(0x4ad16,2,6),(0x4b1a3,2,7),(0x4ab4f,2,8),(0x4b125,2,9),(0x4ab22,2,10),(0x4ad12,2,11),(0x4b097,2,12),(0x259fb,3,3),(0x4b264,3,4),(0x4af37,3,5),(0x4a9ff,3,6),(0x4aacb,3,7),(0x4a984,3,8),(0x4aa74,3,9),(0x4ad49,3,10),(0x4ade1,3,11),(0x4b27f,3,12),(0x5bd8417,3,29),(0x238b9eba,3,43),(0x693b760,3,49),(0x287cdc5f,3,55),(0xd80896a8,3,56),(0x25dee,4,4),(0x4af88,4,5),(0x4ae37,4,6),(0x4a1ba,4,7),(0x4b03c,4,8),(0x4a8e6,4,9),(0x4a78f,4,10),(0x4afc1,4,11),(0x4aefa,4,12),(0x2590a,5,5),(0x4abed,5,6),(0x4ab38,5,7),(0x4abd6,5,8),(0x4ac12,5,9),(0x4aa5b,5,10),(0x4acc9,5,11),(0x4b1fe,5,12),(0x2599d,6,6),(0x4ac35,6,7),(0x4b725,6,8),(0x4afe1,6,9),(0x4a988,6,10),(0x4a9d0,6,11),(0x4a92d,6,12),(0x25cd2,7,7),(0x4ab82,7,8),(0x4afa0,7,9),(0x4b307,7,10),(0x4aa89,7,11),(0x4ace0,7,12),(0x25fec,8,8),(0x4af60,8,9),(0x4a669,8,10),(0x4a48b,8,11),(0x4a71e,8,12),(0x258e7,9,9),(0x4ac95,9,10),(0x4ad07,9,11),(0x4ac0a,9,12),(0x25c64,10,10),(0x4b06a,10,11),(0x4aad5,10,12),(0x25b19,11,11),(0x4ad01,11,12),(0x25b66,12,12),(0x1c8b79a4,12,43),(0x1b1af1f0,12,51),(0x47a97d2,13,46),(0xd459828,16,51),(0x1fac7b3,16,52),(0x25e73172,16,59),(0x1ae6903c,18,49),(0x1beabed,18,51),(0x28c90f5,18,59),(0x2f9f13,22,39),(0x8346b1a,22,44),(0x5d9c5ea,22,59),(0x6bde3b1,23,59),(0x31a86a68,24,46),(0x1f3fb443,29,46),(0x1cc37961,29,51),(0x14160efc,29,52),(0x32878f4f,29,59),(0x13b8a420,30,46),(0x1591288c,31,46),(0x2313db49,31,59),(0x6b18ec,33,46),(0x4f2afb01,36,43),(0xbe2c04af,36,49),(0x950ed21f,36,51),(0xa1d7d1ef,36,52),(0x2371efb3,36,55),(0x67ec7c1d,36,56),(0x419935,36,59),(0x15a9832,39,50),(0x16f7c2a,39,51),(0x6b8727,39,52),(0x20de235,39,54),(0x1f91efb,39,56),(0x107f17b,40,59),(0x27212551,43,46),(0x7ea6069,43,48),(0x4be7ec5,43,54),(0x54a31c2c,43,58),(0x2875ef33,44,49),(0x2b334690,44,51),(0x69b6b5d,44,52),(0xfd76daa,44,55),(0x16bd6a9f,45,49),(0x4cb7f727,45,51),(0x11d99561,45,52),(0xc55ed59,45,56),(0x3f6952c,45,59),(0x1c1e3522,46,49),(0x8830c0e,46,55),(0x545a9634,46,57),(0x8f03d87,46,59),(0xee04f6,49,58),(0x2fd41290,52,58),(0xee37c44,56,58),(0x8a89aa1,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x47a2f94,![1,1,1,0,-4,1,-2,3,-3,0,3,-1,1]),(0xdf148,![9,14,11,3,-40,5,-17,32,-26,2,26,-12,8]),(0x5ffa4,![24,13,-7,-13,-1,-23,3,-8,-9,8,19,32,-40]),(67668,![4,-27,-15,0,-9,-26,17,19,40,1,20,-31,-16]),(0x1ccdd2,![8,-11,21,7,-22,-19,-14,40,-23,2,10,13,6]),(0x477eb76,![2,-1,0,2,2,0,-2,-2,-4,0,1,2,2]),(0x1ad0e,![21,-9,0,23,16,0,-17,-23,-40,3,12,22,25]),(0x6c21d,![10,8,-4,-30,-35,-8,-2,17,-22,12,40,20,-15]),(15079,![31,40,-33,23,28,12,-32,-11,-40,-40,29,19,12]),(0x6f081,![15,-40,-21,11,13,-36,7,5,10,3,27,18,-11]),(0x1b5346,![5,3,11,7,-21,-7,-11,40,-1,-18,10,-10,-9]),(0x3a4b7,![8,15,-22,-8,0,22,-9,-31,-40,8,37,17,16]),(0xcf5b0,![29,-2,-40,14,19,-30,9,-6,23,-10,31,4,-37])]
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
theorem conclusion : AffineWireTree.Solves t8307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8307

namespace W113Vega13.C00.N8310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,49024,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104013202]⟩,⟨2,0x372f4,0x110101020011,[.raw 2 0x35ddff5 19 0xa3d053b14240221021e061d1401190f013202]⟩,⟨2,62252,0x110101020001,[.raw 2 0x35ddffd 8 0x13c020132020104]⟩,⟨2,34479,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020138020104]⟩,⟨2,0x21e5d,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,33131,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,184,0x1001010121100,[.raw 2 0x1f7775f 19 0x132020a3d053b14240221021e061d1401190f]⟩,⟨2,0x1af8f,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013c02]⟩,⟨2,0x1ef68,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,23985,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020104]⟩,⟨2,818,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,62271,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,23108,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,36393,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,18490,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,53680,0x110110201100,[.raw 2 0x35d7f5f 37 0x193c7d3b193419317d2e192b02270326321f0a183210029317013d013a013301300201020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8310.length) := [(3182,0,0),(6817,0,1),(6363,0,2),(6714,0,3),(7290,0,4),(6692,0,5),(7082,0,6),(6149,0,7),(7420,0,8),(7235,0,9),(6566,0,10),(7170,0,11),(6036,0,12),(3187,1,1),(6766,1,2),(6775,1,3),(6605,1,4),(6669,1,5),(6695,1,6),(6874,1,7),(6989,1,8),(6538,1,9),(7109,1,10),(6673,1,11),(6463,1,12),(36946,1,29),(0xadfd9,1,54),(0x5667b,1,58),(2620,2,2),(6775,2,3),(6865,2,4),(7025,2,5),(7007,2,6),(6356,2,7),(8075,2,8),(6702,2,9),(8057,2,10),(5485,2,11),(6285,2,12),(0x63a13c,3,3),(6734,3,4),(6778,3,5),(6804,3,6),(6729,3,7),(6776,3,8),(6755,3,9),(6758,3,10),(6792,3,11),(6744,3,12),(0xc5a16,3,24),(0x2c24a6,3,36),(50935,3,39),(0x181cdb,3,43),(0x1c907e,3,45),(0x5c05e,3,58),(0x71a39f,3,61),(3011,4,4),(6962,4,5),(6368,4,6),(7585,4,7),(6176,4,8),(6409,4,9),(7258,4,10),(6012,4,11),(7500,4,12),(3058,5,5),(7260,5,6),(6635,5,7),(7340,5,8),(6695,5,9),(6492,5,10),(7012,5,11),(6246,5,12),(3058,6,6),(7199,6,7),(5776,6,8),(6581,6,9),(6894,6,10),(6616,6,11),(7474,6,12),(2872,7,7),(7551,7,8),(7282,7,9),(6435,7,10),(7555,7,11),(5725,7,12),(2209,8,8),(6659,8,9),(5948,8,10),(7446,8,11),(8276,8,12),(3150,9,9),(7251,9,10),(5967,9,11),(7129,9,12),(2526,10,10),(8582,10,11),(6762,10,12),(2083,11,11),(7496,11,12),(2520,12,12),(0x25521,12,39),(0x233025,12,43),(0x2085f2,12,51),(0x2a2706,12,61),(10046,14,39),(0x7f21f,18,49),(0x48b10,18,51),(0x3da58,18,56),(39043,19,51),(0x599b6,20,36),(13271,20,39),(0x438c1,20,43),(0x5b51f,20,44),(0x5aa1a,20,61),(9918,22,39),(14810,23,39),(21241,24,39),(56208,24,43),(0x367f7,24,46),(0x318c1,24,59),(61244,24,61),(24718,29,29),(27280,29,39),(0x23c1d,29,46),(0x41255,29,51),(0xf38a1,29,61),(20004,33,36),(4002,33,39),(0x224217,36,46),(0x1645af,36,48),(0x1e1901,36,50),(0x1412df,36,55),(0x132eef,36,61),(8971,39,47),(26894,39,48),(3064,39,54),(10026,39,61),(0xed70b,43,46),(0x105f1b,43,48),(0x4863e,43,54),(0x12dfd9,44,46),(0x63287,44,51),(0xf32f5,44,52),(0x29b73,45,50),(0x179b39,45,61),(0x7d829,46,49),(0x5e75e,46,52),(0x3ce22,46,53),(0x988ca,46,60),(0x7d541,48,59),(0x4c1ed,48,61),(0x5a849,49,58),(0xe85f4,50,58),(0x29eac,50,59),(0x8318e,53,59),(0x116384,54,61),(0x57a08,58,59),(85311,58,61),(0x1922a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1244,![6,5,36,0,0,2,-10,5,-40,6,-35,37,16]),(488,![13,-18,32,0,-13,-40,19,24,19,-20,-6,-3,-10]),(364,![24,-2,0,0,-25,13,-21,32,-29,-19,21,-39,40]),(0x3313d,![2,4,-1,0,-1,-2,0,1,-1,1,2,1,-2]),(322,![1,-40,4,0,-14,14,-26,0,-10,-8,27,23,-32])]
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
theorem conclusion : AffineWireTree.Solves t8310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8310

namespace W113Vega13.C00.N8313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbc6b5ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f0f171,0x110101021110,[.raw 2 0x35ddf57 10 0x13f0203020106012d02]⟩,⟨2,0xb5201bd,0x110101020001,[.raw 2 0x35ddffd 8 0x13c020132020104]⟩,⟨2,0x27e95f9,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x2bc9c5,0x110101010002,[.raw 2 0x35dddff 8 0x13c02013a020304]⟩,⟨2,0x10fcd8,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020104012d020304]⟩,⟨2,0x3a62218,0x1001210101110,[.raw 2 0x1f77757 8 0x13d020c04013c02]⟩,⟨2,0xcc1c75,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020138020104]⟩,⟨2,0x39cc60a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0x5f9c811,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x6a3f911,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,0x1c76340,0x110201010001,[.raw 2 0x35fddfd 8 0x13c02013d020c04]⟩,⟨2,0x263fead,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,0x11f82d9,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x33a40bb,0x110110201100,[.raw 2 0x35d7f5f 32 0x193f7d3b193419317d2e192b012802270226321f0a1832100293190133020c04]⟩,⟨2,0x1a3d917,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8313.length) := [(0x14264f,0,0),(0x2849d3,0,1),(0x284a12,0,2),(0x284a9a,0,3),(0x284951,0,4),(0x2849f0,0,5),(0x284a7f,0,6),(0x284c37,0,7),(0x28488c,0,8),(0x284a67,0,9),(0x284c68,0,10),(0x284908,0,11),(0x284b6c,0,12),(0x14232a,1,1),(0x2845d9,1,2),(0x284a5b,1,3),(0x284b24,1,4),(0x284ded,1,5),(0x284afc,1,6),(0x28492a,1,7),(0x284c04,1,8),(0x284a73,1,9),(0x284d73,1,10),(0x284737,1,11),(0x284abf,1,12),(0x233de33d,1,36),(0x2c57c672,1,43),(0x2a0c0b3e,1,46),(0x1ef1368b,1,52),(0x2d5820f7,1,62),(0x31a07108,1,63),(0x1422a2,2,2),(0x284aa8,2,3),(0x284bb1,2,4),(0x284e19,2,5),(0x284a49,2,6),(0x2848bd,2,7),(0x284a4f,2,8),(0x284be1,2,9),(0x284db8,2,10),(0x284906,2,11),(0x284ad0,2,12),(0x142543,3,3),(0x284a97,3,4),(0x284a6f,3,5),(0x284a83,3,6),(0x284a7f,3,7),(0x284a8f,3,8),(0x284a7f,3,9),(0x284a9a,3,10),(0xac60bac4,3,11),(0x284a72,3,12),(0x13d60a6,3,15),(0x1b0bc142,3,16),(0x16e9b9fc,3,26),(0xe9d6d45e,3,36),(0x55f5c15,3,43),(0x2263fb6b,3,45),(0xbce4d2,3,52),(0x5f006b4a,3,62),(0x1425b5,4,4),(0x284b1e,4,5),(0x28493c,4,6),(0x284a8e,4,7),(0x2849f2,4,8),(0x284bce,4,9),(0x284811,4,10),(0x284c6b,4,11),(0x284add,4,12),(0x14240a,5,5),(0x284ab7,5,6),(0x284a9e,5,7),(0x284be4,5,8),(0x2849d2,5,9),(0x2846fa,5,10),(0x284d30,5,11),(0x2848af,5,12),(0x1425d2,6,6),(0x284ab8,6,7),(0x284c13,6,8),(0x2848ee,6,9),(0x284bf5,6,10),(0x28483d,6,11),(0x284acf,6,12),(0x1425b8,7,7),(0x284946,7,8),(0x2849f8,7,9),(0x284c63,7,10),(0x28492b,7,11),(0x28497b,7,12),(0x1426ea,8,8),(0x284868,8,9),(0x284b40,8,10),(0x2847b8,8,11),(0x284b7b,8,12),(0x1426a1,9,9),(0x284823,9,10),(0x284eb7,9,11),(0x284b07,9,12),(0x142586,10,10),(0x28499c,10,11),(0x284a2a,10,12),(0x1426d9,11,11),(0x284d2e,11,12),(0x142396,12,12),(0x40e1f5,12,39),(0x4be451cc,12,43),(0x35f4e13c,12,48),(0x9531f372,12,49),(0xbfd53f8,12,51),(0x16b700cf,12,63),(0x256fc882,20,35),(0x1050e8de,20,36),(0xff6087,20,39),(0x1512343,20,52),(0x2cd4d1,22,39),(0x27b49a7b,24,35),(0x170a202,24,39),(0xe26e747,25,53),(0x16e5a6,26,39),(0x757d95,29,39),(0x319564,33,39),(0x4392a76,35,45),(0x1646b0a8,35,46),(0x2e4bfa73,35,53),(0x333f188c,35,59),(0x3d919fe9,35,62),(0x6016829b,36,46),(0x3cda7929,36,48),(0x2c376d9a,36,49),(0x5a93940b,36,50),(0x1fe7fab4,36,51),(0xc18e6c7e,36,63),(0x5d1a6,39,49),(0x103a57d,39,56),(0x16a45aba,43,45),(0x26bda312,43,46),(0x52acd76d,43,48),(0x15fb2605,43,51),(0x4d835115,43,58),(0x4d61228,44,46),(0x4206eefe,44,63),(0x167af602,45,48),(0xf47087e,46,46),(0x249a21b5,46,49),(0x1840e5d,46,52),(0x3770495,46,55),(0x3363cfac,46,57),(0x4e130d8,46,59),(0x6a6a8f00,46,63),(0x1d73ddc7,49,51),(0x3e172587,49,62),(0x172c9448,51,53),(0x36a29743,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54660,![5,-11,-17,0,-1,9,6,16,16,-27,12,-40,-18]),(0x19162,![13,-33,7,0,-26,-24,-4,40,-22,9,17,10,-7]),(0x14ce6d,![8,14,5,0,-22,-40,40,-22,3,14,33,21,7]),(0x100183,![16,-22,-18,0,-2,-10,8,9,22,-14,14,-17,-40]),(0x63f8ddc,![1,-4,-1,0,0,1,-1,-1,-2,1,2,0,2]),(0xe126d,![1,7,-36,0,40,8,18,-37,19,4,-9,-7,13]),(0x27737,![23,8,0,0,-34,-27,28,6,18,-23,40,-30,-6]),(0x99f1a,![6,36,40,0,-5,-33,2,5,2,-4,-24,26,-9]),(0xa64f63,![1,1,-2,0,1,0,0,-3,0,0,2,3,-4]),(92489,![10,7,-19,0,9,-1,4,-29,0,5,16,25,-40]),(0x3bae3,![29,-19,-1,0,-3,-16,-12,26,-40,11,9,9,-5])]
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
theorem conclusion : AffineWireTree.Solves t8313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8313

namespace W113Vega13.C00.N8314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1359be2c816eb1ff6414700,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020136020104]⟩,⟨2,0x3078192e2d24e8dcdc2a3bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7a1f607b7843ea64ccffa8,0x1001010101112,[.raw 2 0x1f77757 8 0x13f020204013c02]⟩,⟨2,0x56800821f615c4942dd646,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,0x461aa33af287cefc2c4af0,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013f01350134020a02010a]⟩,⟨2,0xa70b6b8b085531493d186,0x1210101110,[.raw 2 0x3f77757 6 0x13d02012f02]⟩,⟨2,0x2d98a096fe3f0d40a3e9f30,0x110201010001,[.raw 2 0x35fddfd 8 0x13c02013d020c04]⟩,⟨2,0xd2e9441a91745aa84bbf3a,0x110101010002,[.raw 2 0x35dddff 8 0x13c02013f020204]⟩,⟨2,0x31f47dcff8a2b9ba22dd36,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020138020104]⟩,⟨2,0xa5fb8da9a318784f1c8868,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3f0a3623330f2e03271e241e231421082008105515]⟩,⟨2,0x1b7655cf3304533249413e,0x1001010110200,[.raw 2 0x1f775ff 10 0x1380201360203020106]⟩,⟨2,0x14e12cb0d37efd0d60f150,0x111001020011,[.raw 2 0x357dff5 8 0x137020132022404]⟩,⟨2,0x13410175617955f7bb79bb8,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,0x45faaf397864be50443daa,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x594789ff3265cbfb913974,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x190245338d79a88b130fe24,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x4d43400ea117cfe6ede1a,0x110101000112,[.raw 2 0x35ddfd7 15 0x136020104013f01390132012d0209]⟩,⟨2,0x16d492c884b271f6ad7010,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013902]⟩,⟨2,0x1ecc92e3f8f68bce859a16,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,0x15a22bb6234df9460bbc94e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6b0a1fa692a5726b418ace,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x30c27f506753d19be126a8,0x1011210011,[.raw 2 0x3f75df5 19 0x53d053b05370220021f06190f0d012e020c04]⟩,⟨2,0x1d60c2967ef8aef38ba7c2,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x2ef7bd29fdde040455db0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x14d8128bc62dccf6f7491e4,0x1001010101012,[.raw 2 0x1f77777 20 0x13f023c3c3c3855360129012622210a1a01910f]⟩,⟨2,0x397537b36e4ff9c943cf72,0x110010201111,[.raw 2 0x35f7f55 25 0x53f053b05370534052e0a230221021f021a04100f15013502]⟩,⟨2,0x210091c39f33683e426c48,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13f01350134020a02010a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8314.length) := [(0xb26ff6bc7ce4ee604cfcdc8,12,13),(0x1ccbfffe8b939f27ce3a9e4,12,17),(0x8199c774d1049371fcd5e24,12,26),(0x189f5bfe09c7e64eac37220,13,14),(0x55e32027dd5d5771876ce24,13,62),(0x3901a9a6ea63389b6494b9a,13,63),(0x48e5d74fff42af8d33cab4,14,14),(0x1f7d3b148820998746f84a,14,39),(0xeafe096e5a51d25678c0ae,15,43),(0xc906d081f69a2171eab05a,16,50),(0xc7d89948108d79d29fef9a,17,43),(0x4b87b3a1e903733ed66b66,20,39),(0x20129397f6ec942b05b8b5e,20,52),(0x6fc70618678e53fcfbe38e,21,63),(0x5068a2289913affa6166ee0,22,36),(0x4ea2e8990947d9a912dba16,22,52),(0xd6d23c46a87038e1d3d70e,23,46),(0x2793aac10cc8831135c8030,24,35),(0x23ce965611de4061527810,24,39),(0x2e3ee2efe1a8eb4383e75fa,24,53),(0x2325702649c45883d8d114,25,43),(0x5b475d5a66c2a77a5be8e8,25,46),(0x184d921372e71ffc0e3ebe,25,48),(0x3543d5898bb0a6ef5532e88,25,51),(0x47b0e1548a7d7bc5b1ecc38,26,43),(0x5d89e925dd31e40e4d1f992,26,63),(0x513d0720875ac18b06330,28,36),(0x431590c003e34303b3a46c,29,29),(0xf26d9aeb3a3c9060864f04,29,47),(0x34e5a8a659bf87d8ffba422,29,53),(0x7d25defaf964b4ddcc31bc,31,31),(0xba175526e176f955a7638,31,39),(0x25b31c6f59d594d6b028e92,31,54),(0x7f98aad8a7ceed29632120,32,36),(0x41fa7711ec4d967623ac2e0,32,43),(0x4cd07615783c90e7be76752,32,46),(0x4580fc94ea8c45f5c90cdd6,32,48),(0x495ea81b4daccf1c448f81e,32,63),(0x2fe36d333186eaf5eecbbd4,33,36),(0x5fc8523997be727859d7a6,33,39),(0x1ed5555e6fc59584ceb72f8,33,47),(0x1f93c2b4c59218be27a370c,33,63),(0xc683daaf790947e4eba504,36,38),(0x47313718f7ded800020e37,38,53),(0x9b63c74762f54dd7af6ff5,38,63),(0x2e2279be5fd36f083baa8,39,39),(0x2c39774cd18658e2e88007,39,50),(0x7dcbac7301de06abb07bec,39,56),(0x4c02d858e85679d53ad924,39,61),(0x25b8615df2311d3db44bda,40,49),(0x442cfe520ddca5780752c8,40,52),(0x38596d140db7d26f49f06,40,60),(0x15dfefa7cc766e32505b89,41,53),(0x315369739f44281cbd81b3b,43,43),(0x15753b3e5ea6040e0772147,46,59),(0x16e05d63e93cdb6bf7976a9,47,62),(0x153ba6c18ec1a670313e647,49,59),(0xef6587ae602738dbb79d998,49,63),(0x12c6413cae9d3d48e6a595b,51,51),(0x3cfe928b42f386eccfdd3c9,51,53),(0xfb583efbe91549e6f0b91,52,52),(0x36924f34a92a003fc906b89,52,54),(0x370614a968f78cf1508baea,53,59),(0x2ebcb21a1571c46eef90432,57,57),(0x18546ada2cc5a8deb50563c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8314

namespace W113Vega13.C00.N8315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,41686,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020104]⟩,⟨2,31676,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x28887,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,12722,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,26549,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,42059,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,96027,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,33909,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020104012d020304]⟩,⟨2,23273,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,59326,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,13864,0x110101001211,[.raw 2 0x35ddf75 10 0x1360203020106013802]⟩,⟨2,25433,0x110101020001,[.raw 2 0x35ddffd 8 0x13c020132020104]⟩,⟨2,12130,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020138020104]⟩,⟨2,0x247e5,0x120101010001,[.raw 2 0x37dddfd 10 0x13c02013e0209020306]⟩,⟨2,67782,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,12018,0x110012001111,[.raw 2 0x35f7f55 10 0x1340203020106013502]⟩,⟨2,14666,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,7005,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,8598,0x110101200110,[.raw 2 0x35ddfd7 30 0x503e143c37363233322b04270a2102200c1e0c1d0c13018717012d020304]⟩,⟨2,30515,0x110010200111,[.raw 2 0x35f7fd5 14 0x13e013a0139012c012b0a013002]⟩,⟨2,10400,0x110010201111,[.raw 2 0x35f7f55 16 0x13e013a0139012c012b02030c013502]⟩,⟨2,10639,0x1020010100110,[.raw 2 0x1ff77d7 8 0x13e020139020904]⟩,⟨2,13502,0x1020010101110,[.raw 2 0x1ff7757 19 0x13e020304053605340531061d021802120f0d]⟩,⟨2,28076,0x110110200100,[.raw 2 0x35d7fdf 16 0x138012e012c0224080133020c020306]⟩,⟨2,62645,0x1010010201110,[.raw 2 0x1df7f57 21 0x13e0203040a3b0536021e021d0213021202110f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8315.length) := [(4099,0,0),(10401,0,1),(9030,0,2),(9063,0,3),(9054,0,4),(8830,0,5),(9616,0,6),(8182,0,7),(9406,0,8),(9276,0,9),(9513,0,10),(9582,0,11),(8861,0,12),(4698,1,1),(9823,1,2),(9060,1,3),(9557,1,4),(7529,1,5),(8801,1,6),(9715,1,7),(8645,1,8),(6993,1,9),(9428,1,10),(9807,1,11),(8850,1,12),(0xe467f,1,52),(4376,2,2),(8989,2,3),(9376,2,4),(8126,2,5),(9418,2,6),(9100,2,7),(10104,2,8),(7372,2,9),(10097,2,10),(8676,2,11),(8327,2,12),(4511,3,3),(9076,3,4),(9086,3,5),(9039,3,6),(9057,3,7),(9051,3,8),(9073,3,9),(9010,3,10),(9011,3,11),(9073,3,12),(0xd0854,3,16),(53448,3,19),(0x68a9f,3,27),(14369,3,39),(0x187b1,3,40),(0xb049b,3,61),(4579,4,4),(9106,4,5),(9068,4,6),(8540,4,7),(8014,4,8),(9788,4,9),(8825,4,10),(10224,4,11),(9493,4,12),(5116,5,5),(8910,5,6),(9026,5,7),(9111,5,8),(9893,5,9),(8693,5,10),(8016,5,11),(9531,5,12),(4387,6,6),(9430,6,7),(8568,6,8),(8944,6,9),(8773,6,10),(9270,6,11),(9085,6,12),(4381,7,7),(10157,7,8),(9319,7,9),(9159,7,10),(8718,7,11),(8791,7,12),(4577,8,8),(9537,8,9),(8139,8,10),(8612,8,11),(8722,8,12),(4210,9,9),(9445,9,10),(7310,9,11),(9256,9,12),(4232,10,10),(10207,10,11),(9316,10,12),(4948,11,11),(8835,11,12),(4413,12,12),(0x11de55,12,43),(0x1a2e6c,12,48),(0x15e47c,12,51),(0x9a021,12,52),(0x5fc17,12,56),(0x6bea36,12,62),(32846,13,46),(0x22e16,16,51),(0x1adfb,18,49),(74762,22,43),(4495,24,39),(0x44462,24,43),(0x59461,24,46),(75335,24,51),(0x26935,25,59),(7827,26,39),(36412,26,43),(0xa86c5,29,43),(0x315f7,29,46),(0x3f0f2,29,62),(0xe322d,33,36),(61012,33,46),(0x51b5e,34,43),(0x414fa2,36,43),(0x1d2395,36,48),(0x152a93,36,55),(0x2ec6a1,36,56),(0x14ec60,36,60),(0x1d3da4,36,62),(12834,39,50),(39700,39,54),(15943,39,61),(82465,43,45),(0xdfce5,43,46),(0x164816,43,48),(0xe5d3d,43,58),(0x120b35,44,54),(0x1215de,44,62),(0x52410,45,48),(0x83331,45,51),(0x45d5c,45,62),(0x42dff,46,50),(0x107efa,46,52),(0x12afcc,46,62),(0x1c08b,49,51),(0x2628d,52,58),(0x75822,52,61),(0x644c9,53,53),(0x1a61d,55,58),(16082,57,59),(29452,59,59),(0x18f970,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(714,![9,7,35,0,-13,-5,-7,-4,-26,27,-27,40,28]),(208,![38,-40,1,0,12,-3,-18,26,-23,-23,-8,-7,5]),(63051,![1,0,1,0,-1,-3,0,-1,0,-2,4,3,-1]),(210,![1,-14,-27,0,20,-12,12,-13,28,-40,25,-11,22]),(1525,![8,-15,-18,0,26,13,-2,-20,-40,12,1,25,26]),(453,![12,39,24,0,7,-35,3,-5,-12,-27,11,40,-2]),(0x2c5cd,![1,-2,2,0,0,0,-3,4,-2,-3,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t8315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8315

namespace W113Vega13.C00.N8316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x76a2b9554752766d5c4,0x1020110101100,[.raw 2 0x1fd775f 12 0x13c01360131022408013702]⟩,⟨2,0x316cc1950595edddebe,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,0x70341d1e216c543f146,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013c01390136020108]⟩,⟨2,0x9cba731cc41d5ee1d96,0x1001010101210,[.raw 2 0x1f77777 31 0x13c024b3b01af3801fa361934642f032902260182210a200a1d0a1803c217]⟩,⟨2,0x63d16a60c13ee434cd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15935ab00eb3f13eea2,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13502013c01390134020108]⟩,⟨2,0x667c6f4f19225189d0e,0x110101001112,[.raw 2 0x35ddf57 12 0x13c01390136020108012d02]⟩,⟨2,0x1a7fb07f63eb7726874,0x1000110120100,[.raw 2 0x1fd77df 12 0x138022404013c0139013706]⟩,⟨2,0x9329e3099fcd74f546,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104013202]⟩,⟨2,0x21bd2a8d2c1eeeeb0d4,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020138020104]⟩,⟨2,0x27730b56ac7690b4490,0x1001010120100,[.raw 2 0x1f777df 8 0x138020139020104]⟩,⟨2,0x51d9b183d84e68f00fe,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020136020104]⟩,⟨2,0xfaf16319c054c36f86,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013a02]⟩,⟨2,0x3c0a0a341126128ea26,0x110101010021,[.raw 2 0x35dddfd 8 0x137022404013c02]⟩,⟨2,0x11a11cdf9f76d92b5c6,0x110101010201,[.raw 2 0x35dddfd 31 0x4b3b01af3801fa361934642f032902260182210a200a1d0a1803c217013c02]⟩,⟨2,0x1bdd81d8120091f88a,0x112101010001,[.raw 2 0x35dddfd 17 0x53605340531061d021802120f0d013c02]⟩,⟨2,0x7290b38ddb73f7bece2,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3440c26a022886e56d4,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0x8c677b23786245af90,0x1010101112,[.raw 2 0x3f77757 14 0x23c013b0139013602010a012f02]⟩,⟨2,0xbce2beadd2a0001ec,0x111001020011,[.raw 2 0x357dff5 8 0x137020132022404]⟩,⟨2,0x3d6173622b8a66fa354,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0x113517acd34a1cbca6a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1717eeb763f308e5d24,0x1001210011,[.raw 2 0x3f7ddf5 28 0x133027d34322f4b2e032802273218141614126410140f320c02f717]⟩,⟨2,0x26dd59f76103bc9f246,0x1010210001,[.raw 2 0x3f77dfd 25 0x13b0205360a330530052e01270a24142308210410320c1e15]⟩,⟨2,0x1c8262016bc7abb1df6,0x110101200110,[.raw 2 0x35ddfd7 16 0x1350134012e040108013c0139012d06]⟩,⟨2,0x758465c189edf55140,0x11011200011,[.raw 2 0x3d75ff5 18 0x13c013601330131012c02240c012b020c04]⟩,⟨2,0x62451c3eb3deb0705c,0x101001210011,[.raw 2 0x377ddf5 14 0x133020b04013c01360131022408]⟩,⟨2,0xdf52f90b20cfd70776,0x1011011200011,[.raw 2 0x1d75ff5 18 0x13c013601330131012c0224020c0e012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8316.length) := [(0xbbf3bd3569a3dfcbc6,3,39),(0xafd9103aadcac5ca35c,12,26),(0x5ad54f19a0adfc3bbb4,13,14),(0x183788618146377aeaa8,15,46),(0x87c1a9e0d5b371b8d48,15,47),(0x4a3837905c1d836880,16,22),(0x7409787d6b5b8322c96,16,52),(0x8b96b110512b66c8408,17,47),(0x5508b2de27efd577854,18,47),(0x9309a1638be967eaa78,18,49),(0xe09f63ee791b3c3fc5c,19,43),(0x29916a1b73c6b27cd65c,21,36),(0x16f643b2b822fdd665ec,22,36),(0x3ba323e8a05f12a9b76,22,49),(0x979b6998ba4b7171384,22,52),(0x5ec20026b8424cb18f8,22,60),(0xb1fbd9cb298781f4d48,24,25),(0x346946ef0265184088c0,24,46),(0x1d86a3121185330d5d4,25,45),(0x6fb17a82c3d01b6485c,25,53),(0x7083e9dd812473b3b62,25,59),(0x17dbab725f12e3eaa176,26,60),(0x68f821679754353d59c,29,29),(0x1d1d151f4fb577eb4cc,29,39),(0x21383de7a5872caa726,29,52),(0xea419c5bc60960e5110,29,57),(0x1895b4d8a883ef178976,30,54),(0x12c4abbf7ca01f1f198,31,54),(0xbcd01fb5a9bbedc8fb8,32,36),(0xceebf9b856026a9833e,32,46),(0x5874d56ce6a32c2eafc,32,57),(0xf549e12ac4efdee7f34,33,36),(0x217470a24358faf00,33,39),(0x37ed8f2c9c8091a8838,33,43),(0x11cbed1a167c36921ff0,33,47),(0x20897815e42193dd394,33,57),(0x65df79c86b70a24e7fe,36,38),(0x3326227f7f1e62effa,38,46),(0x745ff685edb46b185c0,38,60),(0x5f6b6ca766fe8442bf,39,49),(0x13f686f5d504869574,39,51),(0x87066573f938447a6b,39,54),(0x335fa7b2e650fbe0cc,39,55),(0x1b1a5b2a7258623fba5,39,60),(0xf0e971b879d3aefb36,40,46),(0xb818bf5ba1578876fa,40,48),(0x1a1102a4ff0d80efe05,40,49),(0x13a66373df86f14b58,40,51),(0x1f22d39306228f6ba15,40,52),(0x6638ab857b8f52450d,40,53),(0xbc0f661907b544521e,40,57),(0xa093881304f497d4b9,41,48),(0x41896add3858492c56,41,52),(0x1c4c68bc6017b6cb756,41,53),(0xf092696294127c2db1,41,54),(0x14de1c987927ba59754,41,60),(0x220c6f126c34d7f9b9b,42,52),(0x3bba096ea86b19c6530,42,60),(0x1e0dfbbb45beed0cdd91,45,45),(0x1cec83af270e247651b1,51,53),(0x17fc5a9edb3a4d927fa0,51,59),(0x11452f1fbf088989a0f3,53,53),(0x12bf694d0c5bd794bc5,53,59),(0x67b96942bfd3062182f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8316

namespace W113Vega13.C00.N8317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x592699160dba30bdb2,0x2001010100110,[.raw 2 0x3f777d7 8 0x13902012f020304]⟩,⟨2,0xc92cb4f6256d762dde,0x1001010101210,[.raw 2 0x1f77777 31 0x139020304783801af363c343c2f3c2d02290a245c2118201a1d161802e317]⟩,⟨2,0xe3569257780e15155c,0x1020110100100,[.raw 2 0x1fd77df 14 0x139013601310224080137020304]⟩,⟨2,0xafc9fb5886ebd35924,0x1000110120100,[.raw 2 0x1fd77df 10 0x1380224040137020304]⟩,⟨2,0x2092ae4b4935e59822,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x91ec6aaeab75b2cf22,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x39630afb2840a863e8,0x112101010001,[.raw 2 0x35dddfd 19 0x53605340531061d021802120f0d0139020304]⟩,⟨2,0x5a59589c7786e335a2,0x110101010021,[.raw 2 0x35dddfd 10 0x1370224040139020304]⟩,⟨2,0x2c8fb76fc9f2719a4c,0x110101010201,[.raw 2 0x35dddfd 31 0x783801af363c343c2f3c2d02290a245c2118201a1d161802e3170139020304]⟩,⟨2,0x12e1a5bd9fbde6d15e,0x1001010120100,[.raw 2 0x1f777df 10 0x1380201370224020306]⟩,⟨2,0x4756bd75348fd1941e,0x1001010110200,[.raw 2 0x1f775ff 10 0x1380201360203020106]⟩,⟨2,0x5de4c1f95aefe75510,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020136020104]⟩,⟨2,0x9fa9af6e04d1d83914,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x18d2b8aa3ec76c8608,0x110101001211,[.raw 2 0x35ddf75 10 0x1360203020106013802]⟩,⟨2,0x5ed2dafd487d5bee18,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3623330a30192e03271e2432231821041e08105f15]⟩,⟨2,0x498b0dd225e334184e,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,0x72fbada5cbd57f2342,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020104]⟩,⟨2,0xb17b2ef6905f936c08,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1dd1a032dafb69ee14,0x110101200110,[.raw 2 0x35ddfd7 31 0x193914370a3605341433052f0a2e012732240221062004102819012d020304]⟩,⟨2,0x7dbf060bbdc8271172,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020104013002]⟩,⟨2,0xf97717edc20f0e764,0x1011210011,[.raw 2 0x3f75df5 25 0x5380f3305310a2c052b0a24041f041902181413012e020c04]⟩,⟨2,0x14b6496eb3e5cccd06,0x121001010011,[.raw 2 0x377ddf5 14 0x13702013901360131022402030a]⟩,⟨2,0x452f5d3f6334f41ba,0x1001210011,[.raw 2 0x3f7ddf5 26 0x133027d34322f4b2e032802263218141614127810320c02f715]⟩,⟨2,0x1acc20c6af9824b78,0x111001020011,[.raw 2 0x357dff5 8 0x137020132022404]⟩,⟨2,0x546409554b38e6a5a0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,0x1289a7d61a0a1e4208,0x101001210011,[.raw 2 0x377ddf5 16 0x133020b04013901360131022402030a]⟩,⟨2,0x2ff629f95cd25325ca,0x11011200011,[.raw 2 0x3d75ff5 20 0x139013601330131012c022402030e012b020c04]⟩,⟨2,0x3a23cb9f8cd5ae388,0x1011011200011,[.raw 2 0x1d75ff5 20 0x139013601330131012c0224020c020310012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8317.length) := [(0xb68623b2df86bfc030,3,38),(0x5456b76a4edb656af2,3,39),(0x7abeada2bbc99200dc,3,40),(0xb0b9f5fbcb7c939d8c,13,14),(0x7673d99bc2ec21bd6c,14,47),(0x25dd72a472b2684ea14,15,46),(0x1e76350ab683a632ca8,15,47),(0x165548ff116b43d6790,16,54),(0x1dd3e75ac69743ccdc4,17,47),(0x26b58d54eec88f8f70,18,47),(0xe433d60f5cd7c72e78,18,49),(0x10c617e2511ca868e34,19,43),(0x2b3be4816d78d07f3e,20,52),(0x619b8838cc6eaaa8770,21,36),(0x9481482153bfe13970,21,57),(0x129584b4eac08d9b888,22,36),(0xbab35e2b56251b3186,22,49),(0x11f579022e65ecd49a6,22,52),(0x2d901269f66fc85ce0,23,46),(0x1322c262cb80bddd638,24,25),(0x9d9f898e9a85923720,24,35),(0x5705ceb76cd0ce3b9f4,24,46),(0x174578aaebc2a39cdc,24,51),(0xa40edc585b7a6b7372,24,57),(0x168188f9bc249f70e1e,25,45),(0x4acc03e299b8f4924c,25,57),(0xcfd54e93eed074acba,26,47),(0x45c1bfabe24a7570e12,26,57),(0x12d2530e1616a027fb4,29,29),(0x1af12bddead54f5248,29,39),(0x590882f98fc54d45d0,29,52),(0x131bd1dbb2325509d7e,29,53),(0x21ca83a9d4e5bd7e3e2,30,54),(0x146ed0b5a531ca0cdc,31,31),(0x1db040bf7569b8bb52,31,52),(0x146a26901ddfb4ce2c,31,54),(0x2d901269f66fc85ce0,32,46),(0x1d4d76e58c947a4b55c,33,36),(0x77e03603be0aa554c4,33,43),(0xf3a97871e143c83c44,33,47),(0x9ce41439ed51f74014,36,38),(0xe82a98e8f87fc3e1c,36,42),(0x2302d14779bab76e63,38,46),(0x89a28acbca7169b2c7,38,57),(0x12ab896abbd082b827,39,49),(0x86d2af568a1eaea96,39,54),(0x6ab0d066f2c17d7b8f,39,57),(0x979a5a94d8c133f20,40,46),(0x210a9092c892b7de2c,40,48),(0x1d3cefdc3b583d2e7b,40,49),(0x2d5eb00f191393f405,40,51),(0x21c13f43dda8689139,40,52),(0x21ea05f27c090b59e8,41,46),(0x284ea5f297b19e04e9,41,48),(0x1a1a4778bfa9eb3645,41,52),(0x682a2517eff8376c8,41,53),(0x93a2551a5693b9f50,41,54),(0x17bf8d6613732cc175,41,57),(0x44c6e60882589d429e,42,52),(0x25a44d4c6495ec32ce,42,57),(0x135772613580ed742c0,43,43),(0x42ed9f76b2e9586861a,45,45),(0x3930fec2c176c02df0e,51,53),(0x1e72e0c6e8cd022ba0c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8317

namespace W113Vega13.C00.N8318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8cd4810f474566b368,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x99df983859b6b6472,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9da7420dc4c34066b2,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137022404]⟩,⟨2,0x188be1a5f19b4e457be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24caf8626a4bbeefda,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3805350531052d052c0219061502101411]⟩,⟨2,0x6dd490d19ce04d270,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013702]⟩,⟨2,0x1442a351c211ea1f336,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013202]⟩,⟨2,0xafe9d7825451740f30,0x110101001112,[.raw 2 0x35ddf57 8 0x138020204012d02]⟩,⟨2,0x66a499e6fc4ebe0ee0,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104013202]⟩,⟨2,0x115e5d246037e65eec,0x111001020011,[.raw 2 0x357dff5 8 0x137020132022404]⟩,⟨2,0x2ee9505e8fe76c13d0,0x1001010111002,[.raw 2 0x1f7757f 12 0x1380132012d060136020104]⟩,⟨2,0xba9588e19b5da562d0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020204]⟩,⟨2,0x3fb99c7792fa8c46e0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x98ebdf9453c93ed9b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa5cffb3117581abb4,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13502013801340132020108]⟩,⟨2,0x22c477acf34c9a4eca,0x110101201100,[.raw 2 0x35ddf5f 31 0xa380a360f3405330f300a2e0a2b01270a240a23082004163219012d020104]⟩,⟨2,0x191a2df5bbb955c73e,0x1001010210011,[.raw 2 0x1f77df5 31 0x12d0201040a380a360f3405330f300a2e0a2b01270a240a23082004163219]⟩,⟨2,0x1403fdd296d6ca12c0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x456d558ec39cc1570,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8318.length) := [(0x46e54c66ec884f0d90,1,39),(0x43f43dac6803772d3c0,12,13),(0x7e861571e2bc490414,12,15),(0x168353b4358155408dc,12,24),(0x383f0a6614c6880a618,12,26),(0x3448e26ad8deec10cd4,12,33),(0x2c7a2086fb96fe8f1e0,12,43),(0xfc14f73367b978101a,13,55),(0x462f36e3cda054a91f8,13,56),(0xd88e3cccb186605784,14,14),(0x193be637e2868d3482,14,39),(0xc41c7eed25fab172a,15,49),(0x10f6ee85c22538b7c0,15,53),(0x147d9ccaf9f679d6a8,16,33),(0xd0b6d8505d283bc988,16,50),(0x164bb6d674d55834dbe,16,51),(0x1f3a8da02933b97b82,18,43),(0x2257fde21ecd774895a,18,50),(0x18273ae9a2c6802bfa,20,46),(0xaa7dfdd5aad65b9bae,20,52),(0x111f65efcd581691016,21,56),(0x1d92fe4de79861ce418,22,36),(0x11bb87d48988b85480,22,52),(0xaff7bdbb61ff68d904,22,56),(0x4f74068602ffda85e6,24,39),(0x12cb54f50b81ff4b398,24,46),(0x273b0bea82f2316f906,24,48),(0x1e648903c2aa47838ec,24,50),(0x443afbaa652d636ac5a,24,52),(0x6d33091c363311d9ae,25,51),(0x17819f46681dbf3b600,26,35),(0x1688e2e030b3239808a,26,43),(0xa750a8e91df7514e52,26,46),(0x72b976bb5c7eef50ae,26,49),(0x43ed73424afb481cfa,26,56),(0xb42540db0f437a8558,27,52),(0x2a9010371c45280de,29,39),(0x18f218fadf69b1cb1f6,29,53),(0x25a99d39b745014e7a2,30,46),(0xd0639082ec8c74688,30,56),(0x24fce91f3757930ba94,32,34),(0x128c4c9364cf642da84,32,36),(0x1547d41bb9ae3017ed2,32,46),(0xd6412d3ddadb23c092,32,51),(0x26fdbe6a1f39f16a3aa,32,53),(0xf69f9f713d7dd1080,33,35),(0x989f79eeb83ecac00,33,39),(0x202ecb8e667edc2a124,33,46),(0x9f777df59aee2da168,33,49),(0x4d92f9bee2ffc070350,33,56),(0xaa6ad5b523adf224e,35,43),(0x5b22a006b476822dcfe,36,46),(0x70bf84b3fe2c617c1ba,36,48),(0x280348a3f94b3b1d884,36,49),(0x2986e3d9e943cdae66,36,51),(0x9021fd4f192a1901db,38,56),(0x15b3c590f8b1b7f18c,39,52),(0x741e4aecbc5c8c49b,39,54),(0x3f1ba191308b77a760,41,49),(0x2f6f88c08a53f3d809,41,53),(0x2dceb323c60aafb69,41,56),(0x2f27bbf1de00b668c74,43,43),(0x323851f19c63373ecdf,43,47),(0xcb8c17328a7927ae75,43,48),(0x174a500601659e38b14,43,49),(0x1869ea26f2ee07ac8ac,44,52),(0x478473b3026c029c8c,45,48),(0x19b07b300aa4711c931,45,49),(0x76518d767d69f2af6cc,45,50),(0x8704faacb26614966d,47,53),(0x36aa7178ce0a3123c06,51,51),(0x46508fc186202b1356,52,52),(0xc1b5d00847fb6f9224,52,54)]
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
theorem conclusion : AffineWireTree.Solves t8318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8318

namespace W113Vega13.C00.N8319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x29d0f4c6a61cffe,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x29aaf96b6df5514,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13702012c020404]⟩,⟨2,0x4020170ae45290c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x68f9abd88fbce0,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x13b9e8705730fe8,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360203020106]⟩,⟨2,0x12de22efe327d24,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020104]⟩,⟨2,0xadcc2602330340,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020136020104]⟩,⟨2,0x22ead41d6f43c4,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104013202]⟩,⟨2,0x6a63c3143af082,0x110101000201,[.raw 2 0x35ddffd 8 0x136020132020104]⟩,⟨2,0xa81f1ecc60c68e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x130020134020104]⟩,⟨2,0x55787bdec43fcc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4f7e8a77ed4fde,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201340203020106]⟩,⟨2,0x37480d46712a78,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1370133012c020c020a0a012b02]⟩,⟨2,0x26a84669026c7e,0x1001101210000,[.raw 2 0x1f5ddff 12 0x13502013402220203020108]⟩,⟨2,0x3e2a36d34881dc,0x111201010001,[.raw 2 0x357ddfd 19 0x53605340531061d021802120f0d0137020104]⟩,⟨2,0x107e3147554dc5c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x88b7d0e8721d68,0x111001210011,[.raw 2 0x357ddf5 25 0x322c012902842328203e1d141a141614130a0d01cd13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8319.length) := [(0xd32c119130ac738,3,13),(0x2d96ae1fb0b330c,3,15),(0x1cacafa0358a770,3,26),(0x157a40d5b09a7b34,3,33),(0x5df1191a57fb78,3,38),(0x1f33fd4c5af07e0,3,41),(0x69bb3ea398d8d48,12,13),(0x2daf19ba1567a14,12,15),(0x374a2972dce5ac,12,18),(0x9be6259e8d3574,12,19),(0x32768212c423b70,12,25),(0x65811147f89f668,12,47),(0x241e8e185831b28,13,49),(0x2999ef37deb2b3c,14,14),(0x8053360eeb608,14,20),(0xaeb4255026c10,14,22),(0x13c62fee10acdc0,14,29),(0x22e5b75fe22a330,15,35),(0x4cd9cf84b8c99ea,15,46),(0x35f4fb0b85fb73c,15,51),(0x194b02f914a8dbc,16,43),(0x194a2387e439894,16,50),(0x240ef1d457f710c,18,33),(0x2089ac78a6769b0,18,49),(0x87ee9c7fa2a7ea6,18,50),(0x2440d16ba23b4f4,19,43),(0x4388a0af6478ec6,19,51),(0xc6ed7c3db4d2c,20,39),(0x1220b38c1d50408,20,46),(0xdd0ee1a7234be4,20,51),(0x4d508cd204d8fc,22,22),(0x18ccd00fbd1b15c,22,33),(0x31b7a54a314c766,22,50),(0x30f15a9c4b57cce,22,51),(0x3cc9b0e912a8fb8,22,55),(0x3912856c55841e2,23,55),(0x21a8996724ee10,24,39),(0x9420dc4b3c84db4,24,46),(0x59ffd6a171c90d4,24,51),(0x12d4bd4b7357d9c,25,43),(0xebcfcb7876adb8,25,49),(0x426673318c6c00a,25,50),(0x9b9084a635f3d4,26,35),(0xd05ae1075cf828,26,51),(0x3ac5a540b037e92,28,51),(0x1251850082ba1a,29,39),(0xad788e2ce7dcc3a,29,51),(0x7c50573bfce228c,29,54),(0x2cb8c6e10bcd436,31,54),(0x21b325b31ad3154,32,46),(0x625d9d1c7988bce,32,51),(0x4d58095c9b28590,32,55),(0x314ae684c8a1f6,33,39),(0x1ecd0c542a4f8a0,33,44),(0x5ee4bd6a66fd332,33,46),(0x78051235a3b866,35,45),(0x38f5a37396d5f3a,35,47),(0x6c8bd21d7ff1ca4,35,49),(0x96de6a585fcb7c,38,55),(0x267008b7db8471,39,50),(0x7973047fc25e7d,41,46),(0x212811db530a2e,41,51),(0x512544a6fedb7a,42,51),(0x7656b1dc9bf07e,42,55),(0x35a6592c89e5a84,43,45),(0x542cc8984005240,43,47),(0x53ae8ccf970b6ad,44,50),(0x4138b482204aa08,44,52),(0x29d065fd86c1974,45,49),(0x63f2561e231705,45,50),(0x3cfa28e9e41d122,47,47),(0x3b2f6fd8918a8b,49,49),(0x1623c77de9eed37,54,54),(0xa2e1b7d82eeebcc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8319

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8319 : AffineWireTree.Solves t8319 goal := N8319.conclusion
theorem solve8318 : AffineWireTree.Solves t8318 goal := N8318.conclusion
theorem solve8317 : AffineWireTree.Solves t8317 goal := N8317.conclusion
theorem solve8316 : AffineWireTree.Solves t8316 goal := N8316.conclusion
theorem solve8315 : AffineWireTree.Solves t8315 goal := N8315.conclusion
theorem solve8314 : AffineWireTree.Solves t8314 goal := N8314.conclusion
theorem solve8313 : AffineWireTree.Solves t8313 goal := N8313.conclusion
theorem solve8312 : AffineWireTree.Solves t8312 goal := AffineWireTree.combine t8312 l8312 goal solve8313 solve8314
theorem solve8311 : AffineWireTree.Solves t8311 goal := AffineWireTree.combine t8311 l8311 goal solve8312 solve8315
theorem solve8310 : AffineWireTree.Solves t8310 goal := N8310.conclusion
theorem solve8309 : AffineWireTree.Solves t8309 goal := AffineWireTree.combine t8309 l8309 goal solve8310 solve8311
theorem solve8308 : AffineWireTree.Solves t8308 goal := AffineWireTree.combine t8308 l8308 goal solve8309 solve8316
theorem solve8307 : AffineWireTree.Solves t8307 goal := N8307.conclusion
theorem solve8306 : AffineWireTree.Solves t8306 goal := AffineWireTree.combine t8306 l8306 goal solve8307 solve8308
theorem solve8305 : AffineWireTree.Solves t8305 goal := N8305.conclusion
theorem solve8304 : AffineWireTree.Solves t8304 goal := AffineWireTree.combine t8304 l8304 goal solve8305 solve8306
theorem solve8303 : AffineWireTree.Solves t8303 goal := AffineWireTree.combine t8303 l8303 goal solve8304 solve8317
theorem solve8302 : AffineWireTree.Solves t8302 goal := AffineWireTree.combine t8302 l8302 goal solve8303 solve8318
theorem solve8301 : AffineWireTree.Solves t8301 goal := AffineWireTree.combine t8301 l8301 goal solve8302 solve8319
theorem solve8300 : AffineWireTree.Solves t8300 goal := N8300.conclusion
theorem solve8299 : AffineWireTree.Solves t8299 goal := N8299.conclusion
theorem solve8298 : AffineWireTree.Solves t8298 goal := N8298.conclusion
theorem solve8297 : AffineWireTree.Solves t8297 goal := N8297.conclusion
theorem solve8296 : AffineWireTree.Solves t8296 goal := N8296.conclusion
theorem solve8295 : AffineWireTree.Solves t8295 goal := AffineWireTree.combine t8295 l8295 goal solve8296 solve8297
theorem solve8294 : AffineWireTree.Solves t8294 goal := AffineWireTree.combine t8294 l8294 goal solve8295 solve8298
theorem solve8293 : AffineWireTree.Solves t8293 goal := AffineWireTree.combine t8293 l8293 goal solve8294 solve8299
theorem solve8292 : AffineWireTree.Solves t8292 goal := AffineWireTree.combine t8292 l8292 goal solve8293 solve8300
theorem solve8291 : AffineWireTree.Solves t8291 goal := AffineWireTree.combine t8291 l8291 goal solve8292 solve8301
theorem solve8290 : AffineWireTree.Solves t8290 goal := N8290.conclusion
theorem solve8289 : AffineWireTree.Solves t8289 goal := N8289.conclusion
theorem solve8288 : AffineWireTree.Solves t8288 goal := AffineWireTree.combine t8288 l8288 goal solve8289 solve8290
theorem solve8287 : AffineWireTree.Solves t8287 goal := N8287.conclusion
theorem solve8286 : AffineWireTree.Solves t8286 goal := AffineWireTree.combine t8286 l8286 goal solve8287 solve8288
theorem solve8285 : AffineWireTree.Solves t8285 goal := N8285.conclusion
theorem solve8284 : AffineWireTree.Solves t8284 goal := N8284.conclusion
theorem solve8283 : AffineWireTree.Solves t8283 goal := N8283.conclusion
theorem solve8282 : AffineWireTree.Solves t8282 goal := N8282.conclusion
theorem solve8281 : AffineWireTree.Solves t8281 goal := N8281.conclusion
theorem solve8280 : AffineWireTree.Solves t8280 goal := N8280.conclusion
theorem solve8279 : AffineWireTree.Solves t8279 goal := AffineWireTree.combine t8279 l8279 goal solve8280 solve8281
theorem solve8278 : AffineWireTree.Solves t8278 goal := AffineWireTree.combine t8278 l8278 goal solve8279 solve8282
theorem solve8277 : AffineWireTree.Solves t8277 goal := N8277.conclusion
theorem solve8276 : AffineWireTree.Solves t8276 goal := AffineWireTree.combine t8276 l8276 goal solve8277 solve8278
theorem solve8275 : AffineWireTree.Solves t8275 goal := AffineWireTree.combine t8275 l8275 goal solve8276 solve8283
theorem solve8274 : AffineWireTree.Solves t8274 goal := N8274.conclusion
theorem solve8273 : AffineWireTree.Solves t8273 goal := AffineWireTree.combine t8273 l8273 goal solve8274 solve8275
theorem solve8272 : AffineWireTree.Solves t8272 goal := N8272.conclusion
theorem solve8271 : AffineWireTree.Solves t8271 goal := AffineWireTree.combine t8271 l8271 goal solve8272 solve8273
theorem solve8270 : AffineWireTree.Solves t8270 goal := AffineWireTree.combine t8270 l8270 goal solve8271 solve8284
theorem solve8269 : AffineWireTree.Solves t8269 goal := AffineWireTree.combine t8269 l8269 goal solve8270 solve8285
theorem solve8268 : AffineWireTree.Solves t8268 goal := N8268.conclusion
theorem solve8267 : AffineWireTree.Solves t8267 goal := AffineWireTree.combine t8267 l8267 goal solve8268 solve8269
theorem solve8266 : AffineWireTree.Solves t8266 goal := N8266.conclusion
theorem solve8265 : AffineWireTree.Solves t8265 goal := N8265.conclusion
theorem solve8264 : AffineWireTree.Solves t8264 goal := N8264.conclusion
theorem solve8263 : AffineWireTree.Solves t8263 goal := AffineWireTree.combine t8263 l8263 goal solve8264 solve8265
theorem solve8262 : AffineWireTree.Solves t8262 goal := AffineWireTree.combine t8262 l8262 goal solve8263 solve8266
theorem solve8261 : AffineWireTree.Solves t8261 goal := N8261.conclusion
theorem solve8260 : AffineWireTree.Solves t8260 goal := N8260.conclusion
theorem solve8259 : AffineWireTree.Solves t8259 goal := N8259.conclusion
theorem solve8258 : AffineWireTree.Solves t8258 goal := AffineWireTree.combine t8258 l8258 goal solve8259 solve8260
theorem solve8257 : AffineWireTree.Solves t8257 goal := N8257.conclusion
theorem solve8256 : AffineWireTree.Solves t8256 goal := AffineWireTree.combine t8256 l8256 goal solve8257 solve8258
theorem solve8255 : AffineWireTree.Solves t8255 goal := AffineWireTree.combine t8255 l8255 goal solve8256 solve8261
theorem solve8254 : AffineWireTree.Solves t8254 goal := N8254.conclusion
theorem solve8253 : AffineWireTree.Solves t8253 goal := N8253.conclusion
theorem solve8252 : AffineWireTree.Solves t8252 goal := N8252.conclusion
theorem solve8251 : AffineWireTree.Solves t8251 goal := AffineWireTree.combine t8251 l8251 goal solve8252 solve8253
theorem solve8250 : AffineWireTree.Solves t8250 goal := AffineWireTree.combine t8250 l8250 goal solve8251 solve8254
theorem solve8249 : AffineWireTree.Solves t8249 goal := AffineWireTree.combine t8249 l8249 goal solve8250 solve8255
theorem solve8248 : AffineWireTree.Solves t8248 goal := N8248.conclusion
theorem solve8247 : AffineWireTree.Solves t8247 goal := N8247.conclusion
theorem solve8246 : AffineWireTree.Solves t8246 goal := AffineWireTree.combine t8246 l8246 goal solve8247 solve8248
theorem solve8245 : AffineWireTree.Solves t8245 goal := N8245.conclusion
theorem solve8244 : AffineWireTree.Solves t8244 goal := N8244.conclusion
theorem solve8243 : AffineWireTree.Solves t8243 goal := AffineWireTree.combine t8243 l8243 goal solve8244 solve8245
theorem solve8242 : AffineWireTree.Solves t8242 goal := AffineWireTree.combine t8242 l8242 goal solve8243 solve8246
theorem solve8241 : AffineWireTree.Solves t8241 goal := N8241.conclusion
theorem solve8240 : AffineWireTree.Solves t8240 goal := N8240.conclusion
theorem solve8239 : AffineWireTree.Solves t8239 goal := AffineWireTree.combine t8239 l8239 goal solve8240 solve8241
theorem solve8238 : AffineWireTree.Solves t8238 goal := AffineWireTree.combine t8238 l8238 goal solve8239 solve8242
theorem solve8237 : AffineWireTree.Solves t8237 goal := AffineWireTree.combine t8237 l8237 goal solve8238 solve8249
theorem solve8236 : AffineWireTree.Solves t8236 goal := AffineWireTree.combine t8236 l8236 goal solve8237 solve8262
theorem solve8235 : AffineWireTree.Solves t8235 goal := AffineWireTree.combine t8235 l8235 goal solve8236 solve8267
theorem solve8234 : AffineWireTree.Solves t8234 goal := AffineWireTree.combine t8234 l8234 goal solve8235 solve8286
theorem solve8233 : AffineWireTree.Solves t8233 goal := N8233.conclusion
theorem solve8232 : AffineWireTree.Solves t8232 goal := N8232.conclusion
theorem solve8231 : AffineWireTree.Solves t8231 goal := AffineWireTree.combine t8231 l8231 goal solve8232 solve8233
theorem solve8230 : AffineWireTree.Solves t8230 goal := N8230.conclusion
theorem solve8229 : AffineWireTree.Solves t8229 goal := AffineWireTree.combine t8229 l8229 goal solve8230 solve8231
theorem solve8228 : AffineWireTree.Solves t8228 goal := N8228.conclusion
theorem solve8227 : AffineWireTree.Solves t8227 goal := AffineWireTree.combine t8227 l8227 goal solve8228 solve8229
theorem solve8226 : AffineWireTree.Solves t8226 goal := N8226.conclusion
theorem solve8225 : AffineWireTree.Solves t8225 goal := AffineWireTree.combine t8225 l8225 goal solve8226 solve8227
theorem solve8224 : AffineWireTree.Solves t8224 goal := AffineWireTree.combine t8224 l8224 goal solve8225 solve8234
theorem solve8223 : AffineWireTree.Solves t8223 goal := AffineWireTree.combine t8223 l8223 goal solve8224 solve8291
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
    have v8222 : Valid t8222 x := by
      refine push_valid 38 t8120 ⟨negLinear l8120, true⟩ x v8120 ?_
      change 0 < evalLinear (negLinear l8120) x
      rw [evalLinear_neg, e8120]
      exact neg_pos.mpr (hneg 7564 (by decide))
    have e8222 : evalLinear l8222 x = signedMass w 3269 := eval_mask w 3269 l8222 (by decide +kernel)
    have v8223 : Valid t8223 x := by
      refine push_valid 38 t8222 ⟨l8222, false⟩ x v8222 ?_
      change 0 ≤ evalLinear l8222 x
      rw [e8222]
      exact hpos 3269 (by decide)
    exact solve8223 x (fun j => hw.nonneg _) (weights_mass w hw) v8223
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
