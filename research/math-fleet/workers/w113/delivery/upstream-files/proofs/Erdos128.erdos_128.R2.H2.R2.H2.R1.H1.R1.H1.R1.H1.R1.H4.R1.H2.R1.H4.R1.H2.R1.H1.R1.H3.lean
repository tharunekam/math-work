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
def t8320 := AffineClosure.negative t8222 l8222
def l8320 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8321 := AffineClosure.positive t8320 l8320
def l8321 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8322 := AffineClosure.positive t8321 l8321
def l8322 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8323 := AffineClosure.positive t8322 l8322
def l8323 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,-1,1,1,-1]
def t8324 := AffineClosure.positive t8323 l8323
def l8324 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t8325 := AffineClosure.positive t8324 l8324
def l8325 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8326 := AffineClosure.positive t8325 l8325
def t8327 := AffineClosure.negative t8325 l8325
def t8328 := AffineClosure.negative t8324 l8324
def t8329 := AffineClosure.negative t8323 l8323
def l8329 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t8330 := AffineClosure.positive t8329 l8329
def l8330 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8331 := AffineClosure.positive t8330 l8330
def t8332 := AffineClosure.negative t8330 l8330
def l8332 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t8333 := AffineClosure.positive t8332 l8332
def l8333 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8334 := AffineClosure.positive t8333 l8333
def t8335 := AffineClosure.negative t8333 l8333
def t8336 := AffineClosure.negative t8332 l8332
def l8336 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8337 := AffineClosure.positive t8336 l8336
def l8337 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t8338 := AffineClosure.positive t8337 l8337
def t8339 := AffineClosure.negative t8337 l8337
def l8339 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8340 := AffineClosure.positive t8339 l8339
def t8341 := AffineClosure.negative t8339 l8339
def l8341 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t8342 := AffineClosure.positive t8341 l8341
def t8343 := AffineClosure.negative t8341 l8341
def t8344 := AffineClosure.negative t8336 l8336
def t8345 := AffineClosure.negative t8329 l8329
def t8346 := AffineClosure.negative t8322 l8322
def l8346 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t8347 := AffineClosure.positive t8346 l8346
def l8347 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8348 := AffineClosure.positive t8347 l8347
def t8349 := AffineClosure.negative t8347 l8347
def t8350 := AffineClosure.negative t8346 l8346
def t8351 := AffineClosure.negative t8321 l8321
def t8352 := AffineClosure.negative t8320 l8320
end W113Vega13.C00

namespace W113Vega13.C00.N8326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x26c1405016f2cfc0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x59bedff4e85257290,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13a020f380f371e350533012a46240a21121f0c1b0419080e5a17]⟩,⟨2,0x11791a274af9db9b6c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22b4347a5cb7ecc34,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x10cf7ab4b0214d128,0x110101021001,[.raw 2 0x35ddf7d 10 0x1370203040135020104]⟩,⟨2,0x47c2032c541bb280c,0x110101020111,[.raw 2 0x35ddfd5 26 0x1e3741352333052e012a502432210e1d0c10100e018215013a02]⟩,⟨2,0x2f30ad1dea11789ac,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0xcab9475953d80921c,0x110121000111,[.raw 2 0x35ddfd5 27 0xf380f371e350533012a46240a21121f0c1b0419080e5a17013a02]⟩,⟨2,0x300de41e2b10a653c,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8326.length) := [(0x1b0173c87a0e7a1a6c,0,56),(0x59bcdde507651cc40,2,39),(0x1387bea895a81d6fc,2,42),(0xfd8aea824fbd77a30,3,25),(0x92f9037edb0201a90,3,47),(0x21509c2ca436a87e00,3,56),(0xcb93f10190cb4a0e8,12,26),(0x3dbcb3feb7f53018a8,12,33),(0x1154c9657bdf928d20,14,14),(0xbd6e839d13354ffa8,14,29),(0xa84e8fa27a452eef8,14,31),(0x701e985aa287dad30,14,36),(0xf19159cece792d0,14,39),(0x135f738319ce15a710,14,52),(0x2b1ad192e36468d818,17,36),(0x39de576e28383cfa0,18,33),(0x2b4afa3c1965ca640,18,35),(0x36fbe8124ea01ab28,18,55),(0x2463945ca1adb79a4,18,56),(0xfa717546b9d85b1e8,18,57),(0xbf445361ff7066070,19,51),(0x27cc449d2e5579618,20,51),(0xbb3f5edf3cc5d3f00,21,36),(0x580b398b81ad30d52,21,46),(0x8457ef669145770ac,21,48),(0x433529d28a11d9928,22,33),(0xcb64da9ed368c26d8,22,35),(0x1865bdd9a634d626b8,22,36),(0x2004ec833931db214,22,47),(0x2004ec833931db214,22,54),(0x6b0461168614c0edc,22,55),(0x2463945ca1adb79a4,22,56),(0x5256aa37d88b58658,22,57),(0x1c609a972c6e70a564,22,58),(0x41fa29f14f7c3109c,23,51),(0x29a9ecd3583cfdafc,23,55),(0xa3ea6ae5ab9225d8,24,39),(0x67ba7dcf4893c96a8,24,46),(0x110bd0a46fe352ae7e,26,46),(0xbfca6777ee1d4fef0,26,51),(0x75840c41b41550da0,27,36),(0xbf16c90dc84f734c,27,39),(0x10783fcbd722ac7fa0,27,46),(0x7c2d8af64ade0dbc0,28,36),(0x385f5f5a561f0c468,29,29),(0x10d3b2553ead84e518,29,48),(0x98e98d2910b14af24,29,55),(0x270522951a12973dc,30,51),(0x11910f125bfd352c0,31,31),(0xd0e11977a601df2d8,31,36),(0x1bd8412430cc8d88,31,39),(0xa527f8733fa719120,31,47),(0x54b9ea31f8feb8520,31,48),(0xc6fa0ecce93b5bde4,31,51),(0x816ec4c3c87b85e28,32,36),(0x12fc11261b8a54e66a,32,46),(0x97538cbc193dae864,32,52),(0x11563951a9ca84aa88,33,36),(0xdce056f620ace0290,33,46),(0x1169f2413bd090528,33,52),(0x2877a80f04697f0ca0,33,56),(0x2c3c7eecdf8e60984,36,38),(0x3ad544f04227039d8,36,39),(0xb6f8f12b4f951f3e,39,48),(0xed8b5471ae436e6,40,55),(0xbac86fd7a5003bea,42,43),(0x300ff843f02b5cff7,42,46),(0x11826147670f483313,43,46),(0x65a0db52d540c04d2,43,51),(0xf658782b76ddd4020,44,57),(0x4367a178db9dcce80c,45,58),(0x1285df3606da3a0dfc,46,51),(0x2045e66868ed1b7fd2,46,53),(0x95ad5dcb91639608,48,49),(0x44f975e54416ba03c6,48,55),(0x18041d0bd88fcfbf5a,48,56),(0xe2695b7b6d39afd2e,51,51),(0xc67aba8595ba52e28,51,52),(0x3316b19ee93df4f89c,52,53),(0x280a8a948a40de8a20,52,57),(0x282e1052743c8e82ee,55,55),(0x5bd02ece78951f2b6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8326

namespace W113Vega13.C00.N8327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c4e85550a0dbdd2d0850,0x110101000211,[.raw 2 0x35ddff5 6 0x13a02013202]⟩,⟨2,0x967701a62fe64623436e4,0x110101001211,[.raw 2 0x35ddf75 8 0x13a020304013502]⟩,⟨2,0x9b06f5ebe6fc798dc4a48,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304012d02]⟩,⟨2,0x7a97b5ab2c25da2077f0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x85f696ea24344532c3632,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013a02]⟩,⟨2,0x45a719228f5aa2e210d82,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013a02]⟩,⟨2,0x141a14faf4a30fcdc26ba8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6ddbbc204adc9136e9a06,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x7b26bf97d7e0bda97f6e6,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0xa6e8a9df53080795fbe4,0x1001010120110,[.raw 2 0x1f777d7 10 0x1350201040137020304]⟩,⟨2,0x85c487db2cb8d7063178,0x1001101211000,[.raw 2 0x1f5dd7f 25 0x13002193a14380a35142d0a2b0221021f02160215020e1915]⟩,⟨2,0xf8aa3bcb5632bd00fe32,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2c7349ec5070d94ffc86c,0x110010200111,[.raw 2 0x35f7fd5 25 0x193a14380a35142d0a2b0221021f02160215020e1915013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8327.length) := [(0x552d56bf3b13af40769f4,3,22),(0x14ae35de520eb3e2c94c8,3,31),(0xbe179a65bf3a904c6bbc8,3,33),(0x23a22ffd8c7220ae50332,3,40),(0x36c20a71908f82350bbea8,12,26),(0x416bc9f08485dead92f538,12,33),(0x4903851a80f3c043308ae,13,47),(0x6ada2f42334158213ec84,13,52),(0x686a7be8ee9bd2b65cd82,13,56),(0xd115077d8f19e112c1d58,14,14),(0x3a8dadf6757002e695784,14,29),(0x17eaf926b12ba288db2fc,14,31),(0x9de60cd50d1fcd579f8b4,17,52),(0x13cbbf828ae9581e25a60,17,56),(0x3cb396aff60c1c419a8c8,18,33),(0xbc8e1d4742ee1ae295c3a,18,50),(0x6a51a3c70ffcc3530ad4e,18,53),(0x12dd75611a7babb334e43a,18,56),(0xea07f4973f089556c25fe,18,57),(0x4578ae0bda75e4f19490,19,51),(0x81a9b6b9c15758ff2768e,20,54),(0x4a74279356c34d79a3124,21,36),(0x5371e541b65c7fddfc790,21,46),(0x17724748f0a984f774054,22,31),(0x48c73c5e0e62ec05b0b0,22,33),(0x3abef37654b019f36a3e,22,47),(0xaae508c1374d12f05f564,22,55),(0x4eb9de635ad071880f4aa,23,48),(0x569dc75d3de230bea0ef6,23,54),(0x21bb0ce4a12d58e8d1468,24,39),(0xf3f5fa604d9a02a4be9e6,24,46),(0xcd6f06a57aaefb4239ce2,24,48),(0x94ec25794a5d0e87698c2,25,51),(0x3428a8fbc963091ba04e,25,52),(0x685e3ddd7db13c579af70,26,43),(0x279cd6bb46a0fc7cfb55ac,26,46),(0x2039a5d2324271ba9af250,26,56),(0x108d140ce18e146c4b8e04,27,46),(0x7c58e77082d61d4abc50a,29,55),(0xdf1071351ae8cc3dfe52,31,39),(0x2d46f738a84621ec0a5be,31,46),(0x2d3944ce8c6313d8b1ff8,31,48),(0x30c70d37fc9d5d4521740,31,57),(0xa1b734b8fcac22edeea20,31,58),(0x4c43968a5e5ea8eec981f0,32,36),(0x307e403de0713e372807aa,32,46),(0xe358278afabea58d69836,32,52),(0x10f1388163d71506d536,33,58),(0xa46d3ed426759b1b00e5c,35,52),(0xac039483cddf076190a,36,39),(0x5800d19bcc6601a5e720,38,46),(0x10e643551fc1688f7ac2,39,39),(0x1bd4ee0fdcee91f91ea3d,39,53),(0x225d22f6e366175a2fc20,39,55),(0x1b32d8856aba1ac192e58,39,58),(0x22244208f784fd04bb3b9,40,55),(0x53a456976c9a18215ce6,41,48),(0x1a5a452fd243120e07827,41,51),(0x345c10bffc982374ea85,42,46),(0x437124a15aed4fa38c13,42,53),(0x1965e9f16b5ac13902f268,43,51),(0x2d9b18e9d29c23eaf72f6d,44,57),(0x4477cbf355dc61c6315cd3,45,50),(0x193bd1d0cf94cb8c7824,45,51),(0xe66b6cf17cb9a7e1265a0,47,47),(0x419b61aee417511ce3223,47,49),(0x2c31ca447d96db61833a84,48,55),(0x154f17e9c89badc64cceec,49,55),(0x1f669c7560a3ecfc89ec2c,49,56),(0x1566871957fc0d36c12ed9,50,52),(0x1f34621abad0896ce4c9cd,51,51),(0xc46c504b5975dfa44176,51,52),(0x60c9053c49745841b01d5b,52,53),(0xd0a250991c0156b3cebb,52,54),(0x287f27b8566608a3b0f8ca,52,57),(0x9d19b543ea97931bb7d0,54,56),(0x5966da65a2a19f0a8552d,56,57),(0x4482032bc8e827940fd27,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8327

namespace W113Vega13.C00.N8328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x77ba8a2368a02fc0,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13502012c0224020306]⟩,⟨2,0x41126a55899f198c,0x1001010120100,[.raw 2 0x1f777df 25 0x1350205390538053705340530052f0621021f020d0a031415]⟩,⟨2,0x28e822c048af034a,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x10ea2d27f15b1f0f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x106c468bd28134380,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x655e9e401455ec7c,0x110101010002,[.raw 2 0x35dddff 12 0x137020139020c0203020208]⟩,⟨2,0x203eb7792131530a,0x110101011002,[.raw 2 0x35ddd7f 12 0x1370203040139020c020206]⟩,⟨2,0x63b7a80a7d9912ba,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x6cebb6769e7fd38e,0x1001101211000,[.raw 2 0x1f5dd7f 29 0x1300214390f380f350f2f052e0f2b0a240621021f02160415060e1919]⟩,⟨2,0x8af8cc037d7aa578,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x13c417165741c44c,0x110101011102,[.raw 2 0x35ddd5f 12 0x13702030202060139020c04]⟩,⟨2,0x6d5f916f060e30ea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x20846ac3a7ba611e,0x110121001011,[.raw 2 0x35ddf75 10 0x12c0224020306013502]⟩,⟨2,0xa027199f2227894,0x100101211100,[.raw 2 0x37ddd5f 12 0x12b0206040139020c020a06]⟩,⟨2,0x25b67fc3c24dec68,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa390f381430192f0f2c021f061904160e1504143715012b02]⟩,⟨2,0x6f18c42a7a38658c,0x1001010100012,[.raw 2 0x1f777f7 12 0x139020c0401370203020206]⟩,⟨2,0x1759e0085c42a790,0x110010200111,[.raw 2 0x35f7fd5 29 0x14390f380f350f2f052e0f2b0a240621021f02160415060e1919013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8328.length) := [(0x6869af827fcc92428,3,13),(0x1a7bfd5a96c4d3ed4,3,22),(0x12d43f2eda90b7394,3,26),(0x322b79589e449de6,3,40),(0xdd51d71eb0fe7510,12,13),(0x425120056923de7d4,12,15),(0x9dbf4ce6b27dc5b50,12,26),(0x476a86ee4b413d30c,12,33),(0x164d5cd5b3ad6666,12,43),(0x3228ae95fef521384,12,49),(0x6dcc8c8165832d524,12,53),(0x7a98e0d0732e757e,13,52),(0x10899610ab38b7c54,14,14),(0x5aba3734a82191c,14,31),(0xa2d24457926272,14,39),(0x40045d8d2d50504e,14,54),(0xa5aab4343b131810,15,57),(0x65197503723ddc40,17,54),(0xb7ad9b17957af320,18,55),(0x2577f69362ee2814,18,56),(0x23a2c2e9325066554,20,36),(0x18be300865c41f5ac,21,57),(0x5e2f73a2bf44733c,22,31),(0x19477f8bc7d334862,22,46),(0x1a247d4186c69ac,22,50),(0x121bd79dee55a938a,22,54),(0x65945ab39059b8208,24,36),(0x48b0c0ece8a6cd8,24,39),(0x25efa6932eb52bce0,24,54),(0x6519625c68d2ea6,24,56),(0xc7b9422d4991bdb2,25,53),(0x1d3d583601bc140cc,26,43),(0x15e3119a107bfbc4,26,56),(0x269b6d7f9a9cae23c,26,57),(0x31960d5ecb9ee59a,27,57),(0x2248c989259c22658,29,36),(0x2f90725872f6b22c,29,47),(0x2059cfd0b9c66a49c,29,48),(0x11432a49a7859e8fa,29,56),(0x65d912fe91e55a7e,29,57),(0x1bf64b58c5a8dee4,31,31),(0x90747b9a5be9ee8,31,39),(0x3387155bec9371826,31,46),(0x579de5f59fd080db8,32,36),(0x294cb34718229bc08,32,46),(0xf9b7539073d06692,32,48),(0x7587e9ddf05a35f6,32,57),(0x1bb04f74aa3e3f8b8,33,36),(0x2fb7027f50adf4374,33,48),(0x6aa45f2028fad974,33,54),(0x134ff54cd78addbc4,33,57),(0x1e2fd987d28e76574,35,43),(0x3cc51647dfa99b102,36,51),(0x1d45dec1a2d39086,38,57),(0xd39add0de823af,39,39),(0x3a102e10fd88bed7,39,48),(0x2142867be1041a5,41,57),(0x25487c9134f7cee4e,43,43),(0xb72bca2efd124b41,43,47),(0x45e6c441c23e77271,43,52),(0xc3a8e1397c874016,43,56),(0x49e4ca61def4afe5,45,45),(0x54f12ac2fa9975b3,45,56),(0x228c2bfef3a30c38,46,46),(0x8c7fe744c644540fe,46,53),(0x3cbc2b64f7b80a8b4,47,49),(0x12639a7ce37d1cabe,47,52),(0x1b35b646118a1c064,47,55),(0x3da7f5d16483ebc19,48,51),(0x710e3fde48fb0f9d8,48,53),(0x13792e2e033671756,48,54),(0x385b56b4da3e3cc7d,49,57),(0x10909105da63bf53e,52,55),(0x1f34837b590eb159e,52,56),(0x3fdb043e6a69673f5,53,57)]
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
theorem conclusion : AffineWireTree.Solves t8328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8328

namespace W113Vega13.C00.N8331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x15cf5445653aaa4416d7b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x30ef7e3eb13154d8a6a1066,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa3fc2f3c624f75b067ea92,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,0x2420e0d2210362ec97023a2,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020a3a2333192e03271e241e2314210420041508105515]⟩,⟨2,0x51ca82449f9fe78ae0ea04,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩,⟨2,0x13498c556d8510952dd9162,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x7bc83dbe69ce1dec0687c2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xe45cf5374da424b471a50,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013202]⟩,⟨2,0xdae90f3ac86fd3f2df3f06,0x100101011002,[.raw 2 0x37ddd7f 19 0x13a0205350a240a22021d04160215020e0f0f]⟩,⟨2,0x5de209bb4eb2cd1e46bc4c,0x100201011001,[.raw 2 0x37fdd7d 19 0x13a020535052e0a24021d02190414020e0a0f]⟩,⟨2,0x1a23a86f4564593a236b430,0x200101011001,[.raw 2 0x3fddd7d 21 0x13a020a350534052e052c0a23021d0410040e0f11]⟩,⟨2,0x3e368d830fce2c6fdcc1da,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x43de84d5f834a33e87baaa,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x4e5940dbdc50d3c1813e96,0x1011210100110,[.raw 2 0x1d777d7 19 0x535052e0a24021d02190414020e0a0f013a02]⟩,⟨2,0x2a596cb9e21c46b35fb142,0x110100201110,[.raw 2 0x35dff57 28 0x12e02010401963a19373236193501962d012a042632193c1502c513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8331.length) := [(0xbfdefd6a4db85d8bb8be92,1,39),(0x1e68d4386a31133dc5d0a8,12,40),(0xa393bec222cdbf3a19326c,13,22),(0xde41d35f43efbd9fb2ff14,13,29),(0x29c81be2bb408367db5fe62,13,47),(0xe7f6e86a15ab5349e6e620,13,49),(0x2fe50882247ef7bbe31b8f8,13,52),(0x1e2f8af62ffc3ca08489984,14,14),(0xebfac79c5ccbd30f36ec90,14,22),(0x306cc6f008892b528b1f36c,14,57),(0x3bfac59ffd2efca94d78f76,14,58),(0x70dd2dbd8a30dc6e7680b0,15,52),(0x28f1c7eccdebea22afe70a,15,58),(0x22d3edd5da1224bfd38684,16,22),(0xb3508747631811cd7a1200,16,26),(0x49daa9345e6840b465273d0,16,50),(0x676d5c89eb437f3a317894,16,54),(0x2353bc8fe8a1ec940bd16ee,17,52),(0xcf35724e94cdc9eab1544,17,58),(0x5bb015e775c1f0c8ed2250a,18,53),(0x2f0e19e64d8942d4231934,19,33),(0x6a8302a9007397467089f2,20,54),(0xcf35724e94cdc9eab1544,20,58),(0x8295c41df6983bfb27d8224,21,53),(0x821baf8bd83a3c31cad8d0,21,55),(0x264fb598f1ccb823c44c43c,22,53),(0x55ea1ffe23f7202770ecd2,22,57),(0x1ad1c4a88d1fdf5a79ce66c,23,53),(0x290195cc47970f45fa21808,24,35),(0x1ff5681c55f035a77cbd806,24,52),(0x1452c1207c971ef2963c4ac,25,33),(0x3c62f7ff2d3225898fa0b2,25,43),(0x1518993f496aea8893649e0,25,51),(0x1795e7863c55b8df40feb02,25,56),(0x1faa0ed4265489be0a562c4,26,35),(0x2381e23d31064ae441b6712,26,43),(0x21061a0e076e1b45698f7da,26,52),(0x52d2abde750f49265e5cf24,26,58),(0x2b9ea88aca7554882daf68,29,29),(0x4263d832a48df4ae59da50,29,39),(0xa6af709e9f1a1e180f7e0e,29,49),(0x1a04d24527ca2e518f19d48,29,54),(0x6468792ac8c034b9ef3340,29,55),(0x159bb6582aa4649e003f0,30,39),(0x693c1cf86a19ca3a6dec58,30,51),(0x1efd1d3d0aa35c5334295ce,30,52),(0x101f6b7baf70fcb9bff885c,30,53),(0x22301de6af45e9bd39f0fe,31,39),(0x9fb250a6e90dc2b0f2d9ee4,32,36),(0x50f6e5dd11efa94070bead0,32,46),(0x423793a8154236edeb2626a,32,51),(0x6e2af2c762381acf359c7e,32,56),(0x59f0f95444fbc2936cbd7c,33,39),(0x721db270c040fb8d6d914,33,42),(0x1883de41b0c3266c335d85e,33,45),(0x32e0fe963c055b106f184ec,33,46),(0x45476178996c3c04d9f8440,33,47),(0x1c8314a397d16233a31ec4,33,51),(0x3e4027a31c7016045a907b4,33,52),(0x15cf0e668352e2e7cdf1a82,36,39),(0x539f57ba04c879d86880fc,36,42),(0x61f2fc0d065a2587a5646c,38,46),(0xff8842c76150f8fbf914e,38,52),(0xcde528a5eaf63e7ef35b31,38,58),(0xb6d115cee2341963dc2e1,39,39),(0x3626ec308642d8b91c750d,39,49),(0x12e28e4ea07669e23134100,39,53),(0x203ab4b0d5c623f6a79f8d,40,49),(0x44cfcdd5584d0a5d3570e,41,52),(0x2bb5e4b12a6bc1587995e7,41,58),(0x7f38433ad307e54036318,42,51),(0x3e29d8c16b059e8042ebc2,42,53),(0x1a533e7cedc890c86662e0,42,54),(0x6ad0b185567c0d55e8bc3,42,58),(0x18e2cf2328aaa423becbaf1,43,52),(0x12d667ee3fd9daee3f47403,47,49),(0x6316b870c196c6316b457a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8331

namespace W113Vega13.C00.N8334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x20019df1128da816f14792,0x110101021110,[.raw 2 0x35ddf57 10 0x13c0202020106012d02]⟩,⟨2,0xde96cd69fca3d1fb7439e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ed55f0009e398df379c5e,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,0x20a4ca70be8d2f236dc968,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x3cb27416aef7e1b6e69dea,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d020f3c143b0a3905380a35053301270a240221061f04192817]⟩,⟨2,0x43dfc7b19a9543eae59120,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31dedf224622e28a53dbdc,0x120101010001,[.raw 2 0x37dddfd 8 0x13702013a020304]⟩,⟨2,0x1d623b282e47f20c0e2dea,0x110121001110,[.raw 2 0x35ddf57 27 0xf3c143b0a3905380a35053301270a240221061f04192817012d02]⟩,⟨2,0x2aa4088c56426f191ad94,0x120101011000,[.raw 2 0x37ddd7f 32 0x13c02053b3c3a0538373705350a33052d022a14241422121a1e16060e01871b]⟩,⟨2,0x1c1673c5178262383d77b0,0x1001201110001,[.raw 2 0x1f7d5fd 21 0x13801330130012e012d012c0224020c0211013b02]⟩,⟨2,0xd8cdc8a4a326e01f024c,0x1001101210001,[.raw 2 0x1f5ddfd 23 0x13801330130012e012d012c0224020c0211013b022304]⟩,⟨2,0x2668fee852f80426674ca,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩,⟨2,0xa305adf1f6fe4f7dd194,0x110210001110,[.raw 2 0x35f7f57 21 0x13b02013801330130012e012d012c0224020c0211]⟩,⟨2,0x142c40668e8017f2d4a9f6,0x110120001110,[.raw 2 0x35dff57 21 0x13b02053805370a360a2e0a2d021f0619020e1411]⟩,⟨2,0xf8c82fa5906cced9a4098,0x110110201100,[.raw 2 0x35d7f5f 28 0x193c7d3b7d3502932e01af2d042801273c1f321e0390130133020c04]⟩,⟨2,0x4fb938926a6df4312a08a,0x1001100121010,[.raw 2 0x1f5f777 10 0x1340201390137013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8334.length) := [(0x10c557b2846a7548fd728,3,40),(0x1ae3432cd102fb7a6ff7e0,12,22),(0x4ff28a0e8f4b4ce9252240,14,14),(0x3cfc0e9ad20f769c056f04,14,18),(0x1659985ced45a76079049c,14,19),(0x1b5ccc25bf3493203c5f0c,14,22),(0x4a922c07b12bdf71d69fac,14,31),(0x16f697c16c96092d1fc2f6,14,44),(0x96171be5ef9a74d0a0e0b4,14,47),(0xa17df5974e4a3f68b1dbe4,14,52),(0x473be1339e3a73f7402bea,15,52),(0x44e992c8515ec8d2a09950,16,46),(0x5bdd0827218e1ae8b36148,17,36),(0x6bfd1ee17d2d86348d6674,17,46),(0x2b88a579c312561c850898,17,52),(0x3d0753816835ccb7a26b2c,18,22),(0x56e32430a4016b03a6a8f0,18,26),(0x1d45cdffdcccb79fd04e1e,18,50),(0x7b383b802a793dd6d5238a,18,53),(0x3d5272391a43a6bcc7f942,18,56),(0x275a8584813bb9c2fd83b4,18,59),(0x166254d585212d6a6a03d22,18,60),(0x989250c384867fcb160bee,19,43),(0x207ce27d28458fb721b4b4,19,51),(0xfe414912d432732f42314,22,24),(0x8138a07964e26e49e59aca,22,46),(0x17fb4206ecfc5cb955a478,22,56),(0x1781007a8e55988d90b24,22,60),(0x5854a0a752dbbae882660,23,24),(0x42cee6e3d5eaa200f3fd24,23,56),(0x1764233fdabd703c9f2cc0,24,45),(0x8159ef26c1531e26292a8a,24,46),(0xcba01c195bd9276a02a0c,25,25),(0x729469f014e94138febd06,25,52),(0x4d03de1f4db3184b7f10b8,26,36),(0x832c3b6694374bec83fae,27,46),(0x173e558ad9f8623907582,29,47),(0x47030589cc92b7c224c798,29,51),(0x945873baa3b61e55a7ffa6,29,60),(0x213c027bfcd89e63a38e8,31,39),(0x30d11f83ed745b5c46a6e0,31,46),(0x1f619c8e6a33f670228e26,31,53),(0x125e5a412ee6cf3e2945a8,31,59),(0x917a42f0e9b1b620f1efee,31,60),(0xf60cc435839d4f14d7ab00,32,36),(0xaa35377ecaa20a4c25694,32,52),(0x8ef3955da69b482248b72e,33,46),(0x4985a9338ce0910a5bb26,33,47),(0x139859d624dc21a18f2164,33,52),(0x83a6e0c2a7fcbc2f3234e,36,38),(0x15061f7afbd8aff822c54a,36,39),(0x5e550d3fa26863211ca090,36,53),(0xbf25467633132989421b3,38,46),(0xfa244bf8033d6e89e5de,39,39),(0x8e96aff97d123aa2cd8b1,39,46),(0x19f597b89acc43b0bcfe4f,39,51),(0x90a25548a7e0de333ace9,39,53),(0xa76392427d454c40a75b8,39,56),(0x13be18aa0f5bd03931360f,39,59),(0xcc9cc93596c331121ad62,40,60),(0x170eb04be49b97a526e2a,41,51),(0xe02b20180f2577a98603f,41,60),(0x539225f0d1a084d7e2e0e,42,46),(0x7c88ea6a00b7c2e466c5d,42,51),(0x31658a69c7955b729d0cf,42,52),(0x61a8792fd6bd6ac5a1255,42,56),(0x55692b0670184978506fe,42,59),(0xe60c5724352ff6baacf9e,42,60),(0x8420f7cd18dd66ec4838cb,43,52),(0xdcfe2e12543e1b75244d95,44,53),(0xefba91ef17284971da5937,45,54),(0x5e5bb78a1d32057066ffb,46,46),(0xac19b740a81aff482d7e4f,47,52),(0x205e1fe66c2214198b21bd,51,56),(0x1e8b5f413d2073c4c76228,52,56),(0x78a1d900030f11ccf5170f,57,59)]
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
theorem conclusion : AffineWireTree.Solves t8334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8334

namespace W113Vega13.C00.N8335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3771dfc,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,0x4ba857,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xded0920,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4b2150d,0x1021010101110,[.raw 2 0x1f77757 8 0x13a020304013702]⟩,⟨2,0xb426910,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x2b21f1f,0x120101010001,[.raw 2 0x37dddfd 8 0x13702013a020304]⟩,⟨2,0x54f6edb,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x5c6c34,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x1c17c73,0x110101201110,[.raw 2 0x35ddf57 30 0x55334b2e092701822401822340210420041e04150412081001f517012d02]⟩,⟨2,0x40400e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x173bd73,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d02013b020604]⟩,⟨2,0x9b6bd4f,0x1001201111000,[.raw 2 0x1f7d57f 10 0x13002013c013b013706]⟩,⟨2,0x46c4afd,0x110210000111,[.raw 2 0x35f7fd5 10 0x13c013b013706013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8335.length) := [(0xf0a3e,0,0),(0x1e0f7c,0,1),(0x1e0dc9,0,2),(0x1e13aa,0,3),(0x1e1175,0,4),(0x1e0aab,0,5),(0x1e08f1,0,6),(0x1e1123,0,7),(0x1e0fec,0,8),(0x1e050b,0,9),(0x1e1135,0,10),(0x1e121d,0,11),(0x1e0dff,0,12),(0xf0693,1,1),(0x1e11ef,1,2),(0x1e0dfc,1,3),(0x1e0ef7,1,4),(0x1e17e7,1,5),(0x1e0c77,1,6),(0x1e0a4b,1,7),(0x1e0cae,1,8),(0x1e0d7f,1,9),(0x1e0a8b,1,10),(0x1e0b7b,1,11),(0x1e0adf,1,12),(0xf093e,2,2),(0x1e0913,2,3),(0x1e0a10,2,4),(0x1e0f82,2,5),(0x1e0fb4,2,6),(0x1e11d2,2,7),(0x1e0971,2,8),(0x1e1218,2,9),(0x1e0e42,2,10),(0x1e0db2,2,11),(0x1e0f64,2,12),(0xf07de,3,3),(0x1e14ff,3,4),(0x1e0d71,3,5),(0x1e0f33,3,6),(0x1e0cd5,3,7),(0x1e0d0c,3,8),(0x1e0ef9,3,9),(0x1e0ccf,3,10),(0x1e0e39,3,11),(0x232c9c28f,3,12),(0x3629f4fc,3,43),(0x9ed8420b,3,45),(0x243fdde,3,53),(0x31a64014,3,59),(0xf095b,4,4),(0x1e0b24,4,5),(0x1e0a08,4,6),(0x1e0f7e,4,7),(0x1e1289,4,8),(0x1e0aba,4,9),(0x1e0fa0,4,10),(0x1e0fde,4,11),(0x1e0dcc,4,12),(0xf0a02,5,5),(0x1e0ad2,5,6),(0x1e0eb8,5,7),(0x1e0c10,5,8),(0x1e117d,5,9),(0x1e0ebe,5,10),(0x1e0c28,5,11),(0x1e0f86,5,12),(0xf0b1c,6,6),(0x1e0eba,6,7),(0x1e11eb,6,8),(0x1e12cc,6,9),(0x1e1056,6,10),(0x1e1072,6,11),(0x1e0b1c,6,12),(0xf06e1,7,7),(0x1e0dbe,7,8),(0x1e08d9,7,9),(0x1e0f88,7,10),(0x1e10b4,7,11),(0x1e1104,7,12),(0xf072c,8,8),(0x1e1168,8,9),(0x1e0e75,8,10),(0x1e0ddf,8,11),(0x1e1182,8,12),(0xf0a17,9,9),(0x1e0eb0,9,10),(0x1e103c,9,11),(0x1e106b,9,12),(0xf0661,10,10),(0x1e0c6e,10,11),(0x1e0c2a,10,12),(0xf06ea,11,11),(0x1e0b42,11,12),(0xf0739,12,12),(0xf3fddd8,12,50),(0x331dc8b0,12,52),(0x2e9ff757,12,56),(0x687b0d47,12,59),(0x4f1aa26,14,52),(0xe3e977,14,54),(0xeb0311a,16,46),(0xfcf86ad,17,52),(0x45efe59,18,49),(0x1b9ed224,18,53),(0x890b9a8,18,59),(0x5600add,22,43),(0xbbdeddc,22,45),(0xb35ae1,25,46),(0x25f9df5,25,49),(0x5cc40b0,25,53),(0x5281df4,26,46),(0x1a4a0c8,29,36),(0x1d999d5,29,54),(0x14eda282,32,46),(0x3aa67c3,32,52),(0x10d37e5b,33,36),(0x92d04d,33,39),(0x11e844b7,33,44),(0x324d773,33,46),(0x2e3a6e7,35,46),(0x31f8f606,35,52),(0x41af4d19,35,56),(0x2597e2a7,35,59),(0x265f61e3,36,43),(0x4116a7d4,36,46),(0x836ceda7,36,50),(0x4314bedd,36,51),(0x245c3fd6,36,53),(0x30e4de94,36,56),(0x104d55e23,36,59),(0x2be65ea,39,53),(0xb4059b,39,56),(0x379044c,39,59),(0xa200886,43,46),(0x3f65cdbb,43,51),(0x9191081,44,49),(0x1a510fdb,44,53),(0xc10d73e,45,51),(0x7661d7d,46,49),(0x32d551a3,46,50),(0x28ad4c69,46,52),(0x2b46c422,46,54),(0x2f5a31d3,46,59),(0x12c70212,47,51),(0x30b7a2cb,47,52),(0x24777c41,48,52),(0x21666a5,48,55),(0xe0a6619,49,52),(0x3a327418,51,52),(0xaa119d8,51,54),(0x1c4e063,51,55),(0x592b3a08,51,59),(0x25f85542,52,53),(0x565efc5,52,56),(0x23be449f,53,60),(0xe7c1930,54,56),(0x33c61d4f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe20dd,![40,5,5,17,27,-8,-40,3,-13,-28,-12,16,11]),(0xd5caa,![31,-3,-8,-3,10,14,-40,24,3,-36,-2,-26,-7]),(0x76d87,![19,-38,-32,20,39,-40,12,-8,26,-12,3,15,14]),(0x204527,![3,40,-15,9,-2,-28,-6,21,-2,6,9,7,-3]),(0x5cb3f,![28,1,-27,-40,23,2,22,6,-39,33,-17,-23,11]),(0x7320c,![12,-8,2,-4,-14,17,-24,33,7,5,-18,-39,-40]),(0x23ba4c8,![2,0,2,3,-1,0,-4,1,-3,1,0,1,2]),(71203,![23,34,-27,31,18,-8,4,-7,-5,-21,8,11,-40]),(0x218ee,![27,-40,0,2,33,-1,-3,-15,9,-16,-22,0,3]),(734,![23,-20,26,-17,-22,-40,25,35,-11,-28,17,21,-16])]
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
theorem conclusion : AffineWireTree.Solves t8335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8335

namespace W113Vega13.C00.N8338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3c2cfc7f34875ddd0428,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,0xf2fb3019abdc56986e6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x46db003acef744500d2,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020137020104]⟩,⟨2,0x6d077817b996ab8a281c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x201943a4be8a20bacb1e,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x51088e7635a9e244bce8,0x120101010001,[.raw 2 0x37dddfd 8 0x13702013a020304]⟩,⟨2,0xbe6cfbe279a89e8ca51e,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053c053b05390f33052f0f2e01270621041e02102315]⟩,⟨2,0x3b11aff4bb5b13eb8d5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcbe57fd6a12f9c3f7d2,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0xe63f4f0a4c204a70794,0x1201001011011,[.raw 2 0x1f7dd75 12 0x13d020135012e012c022408]⟩,⟨2,0x5ce67a7a222e474a6432,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020304013a02]⟩,⟨2,0x20f53fa7cd2dd3a5612,0x110101201110,[.raw 2 0x35ddf57 25 0x53c053b05390f33052f0f2e01270621041e02102315012d02]⟩,⟨2,0x2fe1f2c3a96336c4cf0c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2ba72d9511f1589f0cb4,0x110110201110,[.raw 2 0x35d7f57 27 0x53a05310a2c0f2b0a240a22041f021e021402100a011917013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8338.length) := [(0x3659fe8b537722af5e40,3,22),(0xc4aceb4af1d022f4b5f0,3,24),(0x26861a03f4950ec50456,3,40),(0x2964512ed57706c2ac526,3,45),(0x1c4a9ce878e88ca4b0d00,12,22),(0x54d1e1dda521631754a2,13,46),(0x752190c3443847f88032,13,61),(0x225fb297b726ffdee568,14,31),(0x79f7ef866aec744d3c40,15,36),(0x8ad729f79febf766cc2,15,46),(0x292e8957e2577f874460,15,61),(0xc70508f0f1e89fd93e02,18,53),(0x147cf5220c1829a92d9c,18,54),(0x351dd81559ac206028de,18,60),(0xaeb3b3f0bbe5be63f4fe,22,45),(0xdf9dec6f11ad9966144,24,24),(0x5b00dfe3e9236e31d874,24,56),(0x2a45b777a44d67788d5c,26,61),(0xa69b4340b5ff585e3ae8,29,48),(0x641a0ab94add0308b638,29,51),(0x18c470bd6c19e87ec43e,29,52),(0xc21a8349f3ec3e9744b0,29,54),(0x218c393ca35e7877b6de,30,46),(0x1e6e95a4eea0b99b59fa0,31,53),(0x4176dbef3fd7390a89c28,32,36),(0x7bcd2a41ec3088bfd0ba,32,46),(0x1b9d5824a75cd688c916,32,48),(0x8bd5aeaabde8120a7404,32,52),(0x2446c650032307d44b25c,33,36),(0x10f86d681d24b451e5b8,33,39),(0x1c34c89b0f98bc8b62d6e,33,46),(0x1588d939e544547bd5aac,33,61),(0x1c05d146bfe9446924686,35,61),(0x3340a73ae4508494bcedc,36,49),(0x7e3cf62a078694a237550,36,53),(0x3034b23d525986e99beea,36,60),(0x20a73208e2e7239e3bc1,38,46),(0x26c60f41189f2d74e01,39,39),(0x1a7798fbf12063ea5f7,39,46),(0x158004d5a88da224e6c5,39,51),(0xa969d120c266a98df77,39,53),(0x76c148f36e9e8df7940,39,57),(0x108923e7b800686a45ee,39,58),(0x250a308dec8f90e5895,39,60),(0x1f19259d1ed0f0ed5f23,43,48),(0x93f628e53b3e3b8e631b,43,51),(0x370e80c16d173c4e4e8d1,43,52),(0xb99b1200d1ed6956b37e,43,61),(0x2a9067317e2509c1bfdd,44,54),(0x5fbf9d633f5fd1ea3347,45,59),(0x3a47b6050f7c93862a2a,46,49),(0x51eb0140548376be32015,46,53),(0x17531f42929cb9a8defc8,46,57),(0x2f9f226273dbdf9cf7ef8,47,61),(0x3a59f39302fddcae5a8b,48,53),(0x181ae9435bf173741f835,48,54),(0x13d1b9ff61dcf4b9aba0,48,55),(0x1f4a102444507d43e8fdd,48,60),(0xc4215331d8c6ed1fd3fb,49,61),(0x6a8bc3b67adba1c6a9f9,50,59),(0x7f1b79af4a70106ce33f,51,55),(0x84c6822ab7f91613224c,51,56),(0x231480569e1cd6ddff28,52,52),(0x421e2001c9b57d0fbd4b,52,53),(0x190c30da421a2cd6c3584,52,55),(0x6753b84f8d0ed5dc6494,52,60),(0x72ec1c2750aeb4c215351,53,59),(0x25c641663690713e7dd9d,53,61),(0x2f12ee977e08300a11999,55,55),(0x1920818b701f45faac1f5,55,59),(0x42396d5cc627dd767c6a,56,56),(0x353aadfac1a28c86ac28,56,59),(0x4a8503057fa09a48161e,56,60),(0x2d7e7a8334a90ac84727a,57,59),(0xe95c69f07964da9d4d2a,57,61),(0x411e38030a806a458e10,59,59),(0x7e1e8b2d7c2653800ab6,60,61),(0xa86413106d983c9207d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t8338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8338

namespace W113Vega13.C00.N8340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b917,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,59786,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3b627,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x3a32b,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12d02373e3733372e01270a210a20201e0a160a1301a013]⟩,⟨2,0x2abe3,0x110101201110,[.raw 2 0x35ddf57 24 0x373e3733372e01270a210a20201e0a160a1301a013012d02]⟩,⟨2,25186,0x120101010001,[.raw 2 0x37dddfd 8 0x13702013a020304]⟩,⟨2,53571,0x110101020001,[.raw 2 0x35ddffd 10 0x1370201390135013406]⟩,⟨2,31386,0x110121001011,[.raw 2 0x35ddf75 10 0x12c0224020306013502]⟩,⟨2,945,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,15701,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,25354,0x110211000011,[.raw 2 0x35f5ff5 15 0x12c022404013801340132012e0209]⟩,⟨2,18460,0x110110201110,[.raw 2 0x35d7f57 27 0xa3d05340531052e0f2c0f2b041f061e041d061a0a102d17013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8340.length) := [(1890,0,0),(3125,0,1),(3635,0,2),(2961,0,3),(2799,0,4),(2869,0,5),(2156,0,6),(3043,0,7),(2525,0,8),(3032,0,9),(3033,0,10),(3292,0,11),(3739,0,12),(1340,1,1),(2672,1,2),(2926,1,3),(3456,1,4),(2990,1,5),(3311,1,6),(2462,1,7),(3282,1,8),(2905,1,9),(2944,1,10),(3037,1,11),(3010,1,12),(0x6062dd,1,62),(1466,2,2),(3033,2,3),(3236,2,4),(2604,2,5),(2667,2,6),(2690,2,7),(3498,2,8),(3081,2,9),(3170,2,10),(2953,2,11),(3210,2,12),(1074,3,3),(2883,3,4),(3105,3,5),(3061,3,6),(2815,3,7),(3031,3,8),(2948,3,9),(3198,3,10),(3063,3,11),(0x871829,3,12),(0x17ecc1,3,24),(0x198d00,3,43),(0x39a549,3,45),(0x328f52,3,47),(0x157f38,3,52),(0x64d84,3,56),(1278,4,4),(3068,4,5),(2795,4,6),(3534,4,7),(2626,4,8),(3029,4,9),(3106,4,10),(3149,4,11),(2920,4,12),(1330,5,5),(3145,5,6),(3184,5,7),(3645,5,8),(3084,5,9),(3188,5,10),(2911,5,11),(2492,5,12),(1824,6,6),(3529,6,7),(3101,6,8),(3066,6,9),(2995,6,10),(2844,6,11),(2253,6,12),(1059,7,7),(3231,7,8),(2848,7,9),(2860,7,10),(2857,7,11),(3158,7,12),(1075,8,8),(2948,8,9),(2796,8,10),(3013,8,11),(3285,8,12),(1500,9,9),(2975,9,10),(2920,9,11),(3122,9,12),(1428,10,10),(2993,10,11),(3274,10,12),(1624,11,11),(3061,11,12),(1594,12,12),(0x1b675,14,46),(35827,18,51),(68566,18,61),(43180,19,62),(0x2e4e7,24,59),(73468,27,46),(0xa1af0,29,62),(0x2e641,30,62),(0x4fc02,31,46),(0x568ab,31,54),(45100,32,62),(73221,33,36),(0x10a4c8,33,46),(70394,33,52),(0x214860,36,43),(0x2f3403,36,50),(0x1dff28,36,51),(0x168b8b,36,53),(0x229aaf,36,55),(0xa6f52,36,56),(0x252893,36,61),(68299,38,46),(63310,39,46),(4350,39,51),(26944,39,53),(22547,39,61),(2093,39,62),(42879,41,62),(0x55472,43,44),(0x45a4b,43,46),(0x26b875,43,52),(0xa4bc1,43,56),(0x3d326,43,59),(0x4bf20,43,61),(0x3959f,43,62),(31573,44,44),(0xd2019,44,46),(0x1ff838,44,51),(0x1232e9,44,54),(0x582ec,45,56),(0x393d7,46,50),(0xd7003,46,53),(0x9bd56,46,54),(0x698c1,46,57),(0x2404f,47,51),(0x71316,48,55),(0x59365,49,52),(0x61342,49,59),(0x204a69,50,52),(0x19da39,51,52),(0x890cb,51,54),(0x27ada,51,55),(0x76bfe,51,62),(0x20c8a,52,54),(0x15b0d7,52,55),(0x16bae5,52,61),(0x1925c,52,62),(0x1db8f1,53,59),(0x2e397,54,56),(0x1f088b,54,62),(0x83bab,55,55),(0xdffe7,55,59),(82938,59,59),(0xcc2c2,59,60),(0x1349cd,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(560,![40,0,27,0,0,-1,-40,-14,-23,-4,-1,18,39]),(88037,![0,1,-4,0,2,0,0,-1,-1,-3,2,2,0]),(535,![25,-25,34,1,-19,-17,-24,2,20,19,13,-40,32]),(786,![5,-14,-26,1,15,-21,12,-8,40,3,7,-8,-20]),(224,![10,-20,-1,-5,21,13,10,-40,-6,-9,-10,2,23]),(247,![4,0,-2,40,11,-1,-3,4,-4,2,-11,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t8340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8340

namespace W113Vega13.C00.N8342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x37f52,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,27731,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24b99,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a686,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2c430,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053c053b05390f33052f0f2e01270621041e02102315]⟩,⟨2,7153,0x1001010211001,[.raw 2 0x1f77d7d 39 0x12d02030402c53f323d01963902c53702933301e12e322c322b012a132732231e1e3c0e04a61b]⟩,⟨2,52844,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13d0203040133020c020b06]⟩,⟨2,74213,0x120101010001,[.raw 2 0x37dddfd 8 0x13702013a020304]⟩,⟨2,58239,0x1001101211000,[.raw 2 0x1f5dd7f 14 0x13002013f0139012e012d012c0a]⟩,⟨2,20694,0x110101200110,[.raw 2 0x35ddfd7 39 0x2c53f323d01963902c53702933301e12e322c322b012a132732231e1e3c0e04a61b012d020304]⟩,⟨2,25055,0x110101201110,[.raw 2 0x35ddf57 25 0x53c053b05390f33052f0f2e01270621041e02102315012d02]⟩,⟨2,4176,0x1021010100110,[.raw 2 0x1f777d7 8 0x13a020137020304]⟩,⟨2,9546,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013202]⟩,⟨2,51262,0x110010200111,[.raw 2 0x35f7fd5 14 0x13f0139012e012d012c0a013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8342.length) := [(3282,0,0),(6363,0,1),(6620,0,2),(6438,0,3),(6463,0,4),(6553,0,5),(5954,0,6),(6737,0,7),(5869,0,8),(6669,0,9),(6414,0,10),(6826,0,11),(6858,0,12),(0x43b6d,0,43),(34991,0,62),(3113,1,1),(6391,1,2),(6467,1,3),(6656,1,4),(6364,1,5),(6763,1,6),(6492,1,7),(7126,1,8),(6106,1,9),(6447,1,10),(6123,1,11),(6385,1,12),(3477,2,2),(6520,2,3),(6565,2,4),(6943,2,5),(5538,2,6),(7305,2,7),(5633,2,8),(6193,2,9),(5942,2,10),(6752,2,11),(6592,2,12),(3259,3,3),(6491,3,4),(6505,3,5),(6450,3,6),(6465,3,7),(6507,3,8),(6461,3,9),(6492,3,10),(6472,3,11),(6494,3,12),(0x65870,3,14),(0x4b3fe,3,22),(0x265cf0,3,47),(0x4b96ab,3,50),(0xce81c,3,52),(0x16a091,3,53),(0x63f57,3,60),(3074,4,4),(6438,4,5),(6543,4,6),(6220,4,7),(6250,4,8),(6930,4,9),(6677,4,10),(6659,4,11),(6597,4,12),(3315,5,5),(6323,5,6),(6772,5,7),(6441,5,8),(6411,5,9),(6053,5,10),(6211,5,11),(6345,5,12),(3703,6,6),(5917,6,7),(7101,6,8),(6483,6,9),(6962,6,10),(6652,6,11),(6172,6,12),(3462,7,7),(5825,7,8),(6633,7,9),(5953,7,10),(6383,7,11),(6477,7,12),(3229,8,8),(7041,8,9),(7199,8,10),(6965,8,11),(6430,8,12),(2897,9,9),(6321,9,10),(6131,9,11),(6260,9,12),(3529,10,10),(6414,10,11),(6556,10,12),(3129,11,11),(6492,11,12),(3300,12,12),(0xe3f74,12,51),(0xbad4c,12,60),(0x2060c,14,54),(16423,17,46),(0x4fd43,18,60),(0xdf8eb,24,46),(0x7a6eb,24,59),(0x3d5ab,25,46),(5874,31,43),(0xc0637,31,46),(0x39be5,31,54),(0x3d014,32,46),(0x20822f,33,36),(3963,33,39),(0x6049c,33,46),(0xbf67b,33,52),(0x2efe9,33,59),(0xd13c2,36,43),(0x6c73e,36,49),(0x45f573,36,50),(0x6381d,36,53),(0xc8c6f,36,60),(0x1bd991,36,62),(23949,39,50),(54568,39,60),(36519,39,61),(15493,39,63),(0xdd54f,43,44),(0x8501a,43,46),(0x1b870d,43,52),(0x40cbc,43,56),(0xaee2d,43,59),(47722,43,62),(0x6902c,44,54),(0x1c694,45,62),(0xf9686,46,53),(0x5d5f6,46,54),(0x2ff01,46,55),(0x391b5,46,56),(0x868d4,46,57),(10470,46,62),(58045,48,56),(0x5783c,49,59),(0xa85ba,50,52),(0x6d41e,50,59),(27365,51,52),(0xbd4e9,52,54),(0x1cfe1,52,57),(0x3f823,52,60),(0x13b22d,52,61),(0x7fd07,52,62),(0x6b04c,53,59),(0x37d72,54,56),(0x77456,55,59),(23717,56,59),(35289,56,62),(0x1ef5d,59,60),(41678,59,61),(0x3b020,59,62),(0x3cd31,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(441,![13,0,40,0,-18,1,1,2,5,12,-15,-27,-4]),(0x1e5d2,![3,2,-3,0,4,-2,2,2,-3,4,-4,-3,3]),(2712,![21,4,32,0,-12,0,-40,14,-16,5,1,-14,20]),(82014,![2,0,-4,0,2,0,-3,0,1,-1,2,-1,-2]),(1137,![0,34,-18,0,-13,3,-4,-19,-40,24,25,33,4]),(908,![9,-9,40,0,-7,14,-18,26,-15,-1,-32,-12,-4]),(757,![24,-9,-2,0,16,-9,-29,-2,-33,-12,12,40,21]),(763,![24,-14,-14,0,21,-2,-2,7,19,-40,-6,-16,-14])]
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
theorem conclusion : AffineWireTree.Solves t8342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8342

namespace W113Vega13.C00.N8343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3de71,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,0x30e0c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b72e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32886,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02013f023b023a01390134012c0424020f]⟩,⟨2,86076,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053c053b05390f33052f0f2e01270621041e02102315]⟩,⟨2,37521,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13f013d013c060133020c020b06]⟩,⟨2,87352,0x120101011001,[.raw 2 0x37ddd7d 10 0x13f013c013706013a02]⟩,⟨2,92448,0x110101021001,[.raw 2 0x35ddf7d 14 0x13f013c013706013c0135012c06]⟩,⟨2,16716,0x1011011200011,[.raw 2 0x1d75ff5 19 0x13f023b023a01390134012c0424020f012b02]⟩,⟨2,41692,0x1101001210011,[.raw 2 0x177ddf5 14 0x133020c020b06013f013d013c06]⟩,⟨2,13013,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13b02053e052c052b0221021e021404100f0f]⟩,⟨2,26109,0x110110201110,[.raw 2 0x35d7f57 19 0x53e052c052b0221021e021404100f0f013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8343.length) := [(7170,0,0),(13529,0,1),(13937,0,2),(14005,0,3),(14224,0,4),(13950,0,5),(13485,0,6),(14421,0,7),(13847,0,8),(13964,0,9),(13833,0,10),(13925,0,11),(14430,0,12),(7112,1,1),(13956,1,2),(14026,1,3),(13933,1,4),(13959,1,5),(13928,1,6),(14342,1,7),(14154,1,8),(14249,1,9),(13924,1,10),(14214,1,11),(13953,1,12),(0xe3c0d,1,43),(7084,2,2),(14044,2,3),(13971,2,4),(13899,2,5),(13826,2,6),(14082,2,7),(13958,2,8),(14195,2,9),(13968,2,10),(14302,2,11),(14375,2,12),(7030,3,3),(13949,3,4),(14041,3,5),(14078,3,6),(14030,3,7),(14054,3,8),(14015,3,9),(14048,3,10),(14042,3,11),(14033,3,12),(0x292830,3,45),(0x2ae6b4,3,46),(0x4cb1dc,3,60),(7032,4,4),(14070,4,5),(14021,4,6),(13985,4,7),(13919,4,8),(13964,4,9),(14029,4,10),(13901,4,11),(14060,4,12),(7052,5,5),(13935,5,6),(14221,5,7),(14105,5,8),(13916,5,9),(14025,5,10),(13839,5,11),(13884,5,12),(6698,6,6),(14962,6,7),(14124,6,8),(14235,6,9),(13776,6,10),(14134,6,11),(14197,6,12),(6464,7,7),(14064,7,8),(13661,7,9),(14348,7,10),(13688,7,11),(13343,7,12),(7079,8,8),(14003,8,9),(14072,8,10),(13954,8,11),(13805,8,12),(7077,9,9),(14037,9,10),(14271,9,11),(14030,9,12),(6985,10,10),(13964,10,11),(14053,10,12),(7242,11,11),(14275,11,12),(0x260463,11,43),(7179,12,12),(0xda153,12,46),(0x8f3230,12,60),(25627,13,59),(0x238ed,13,63),(0x7cfb4,14,59),(49248,14,63),(46295,15,63),(0x5bc3a,17,63),(48564,22,43),(15056,22,60),(0x30eaf,24,62),(76632,26,43),(0x24710,26,60),(5578,29,52),(0x6c2ee,31,54),(0x120884,32,36),(0x304f8,32,43),(0x28b55,32,63),(0x172302,33,36),(157,33,39),(0x9181f,33,52),(0x9ebba,35,43),(0x4622c,36,49),(0x46b2a,36,50),(0x230025,36,51),(0x709cb7,36,53),(0x35e371,36,55),(43923,36,61),(10036,38,46),(39731,38,63),(8814,39,46),(8740,39,50),(9679,39,51),(31036,39,53),(24186,39,56),(0x2c968,39,60),(35429,39,61),(0x31c90,43,51),(0x115649,43,52),(0x345aa,43,59),(0x2bd94f,45,60),(0x5f98d,46,46),(0x4f3ab,46,50),(0x86031,46,54),(0x18ed4b,46,56),(0x6bf8c,46,57),(0x210da1,46,60),(0x17b7eb,46,61),(0x1d2294,47,63),(0x5d48f,48,51),(0x8ea47,49,52),(0x8f287,49,63),(0x31267,50,52),(0x130fb7,51,52),(0x80494,51,55),(4716,51,59),(0x39469,52,53),(0x18f794,52,54),(0x21bbab,52,55),(0xab3aa,52,61),(0x4171d,52,62),(0x3902da,53,59),(0xc3bc4,53,63),(0x500ad,54,56),(0x115637,55,59),(0x172f5a,56,60),(0x11f329,57,59),(0x10c8bc,58,63),(0x895b9,59,59),(78354,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98803,![2,-1,4,0,-3,0,0,1,2,3,-3,-3,-2]),(405,![19,-11,23,0,3,-16,-10,-21,-17,12,-6,29,40]),(1143,![40,-34,-8,0,15,7,-14,4,-9,-27,3,-30,4]),(1197,![16,10,7,0,-2,4,30,-40,-1,-8,9,-4,-14])]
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
theorem conclusion : AffineWireTree.Solves t8343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8343

namespace W113Vega13.C00.N8344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,80006,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13801340132012e0209012c02]⟩,⟨2,4311,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x31b2b,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d02053b0a330a2e01270a240a230821021e02101e13]⟩,⟨2,62237,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x375be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2df6d,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x2b865,0x1001120110000,[.raw 2 0x1f5f5ff 12 0x13c01350134022408013902]⟩,⟨2,12360,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13b02053a05310a2c0f2b0a240a22041f021e021402100a011917]⟩,⟨2,16124,0x110101021001,[.raw 2 0x35ddf7d 10 0x1370203040135020104]⟩,⟨2,13913,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,14189,0x110121001011,[.raw 2 0x35ddf75 12 0x13c01390134022408013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8344.length) := [(2348,0,0),(3841,0,1),(4311,0,2),(4821,0,3),(3582,0,4),(4435,0,5),(2888,0,6),(4098,0,7),(3678,0,8),(3955,0,9),(4556,0,10),(3792,0,11),(4512,0,12),(2083,1,1),(3776,1,2),(3796,1,3),(4225,1,4),(3992,1,5),(4435,1,6),(4015,1,7),(4349,1,8),(3890,1,9),(4029,1,10),(4061,1,11),(3867,1,12),(0x7c98d,1,43),(0x4611e,1,56),(2403,2,2),(4239,2,3),(4159,2,4),(3884,2,5),(3797,2,6),(4103,2,7),(3337,2,8),(4832,2,9),(3517,2,10),(4241,2,11),(4301,2,12),(2128,3,3),(4291,3,4),(4023,3,5),(3459,3,6),(3978,3,7),(3610,3,8),(4133,3,9),(3962,3,10),(3886,3,11),(0xa24f3a,3,12),(0xbaefb,3,25),(0x718b6,3,43),(1746,4,4),(4276,4,5),(4080,4,6),(4227,4,7),(4238,4,8),(4054,4,9),(4358,4,10),(4166,4,11),(4169,4,12),(0x34aab6,4,52),(2014,5,5),(3853,5,6),(3974,5,7),(4030,5,8),(3849,5,9),(4127,5,10),(3907,5,11),(3978,5,12),(2714,6,6),(4136,6,7),(4712,6,8),(4123,6,9),(3786,6,10),(4424,6,11),(3684,6,12),(2010,7,7),(3997,7,8),(4125,7,9),(3906,7,10),(4094,7,11),(4022,7,12),(2382,8,8),(3468,8,9),(4280,8,10),(4002,8,11),(3693,8,12),(2473,9,9),(3443,9,10),(4379,9,11),(4271,9,12),(2184,10,10),(3720,10,11),(3924,10,12),(2114,11,11),(4016,11,12),(2080,12,12),(65154,12,26),(0x4442e,12,33),(0x4745f,12,50),(0x48b73,12,56),(71395,13,59),(23557,14,33),(65754,14,53),(0x263ff,14,54),(0x3c75f,18,53),(44437,20,43),(0x24f90,24,43),(0x621c3,24,46),(44014,24,52),(51878,25,59),(0x68976,26,43),(0x31e8d,26,59),(0x78403,29,52),(65577,30,43),(99458,31,52),(0x871f9,31,54),(0xa7f1c,32,36),(0xa6cd8,32,46),(0x48746,32,52),(0x820f2,33,36),(19929,33,39),(0x4cef4,33,46),(24050,33,52),(0xad562,33,59),(0x848ee,33,60),(0x7f65f,35,56),(0x2eb736,36,36),(0x22abaf,36,46),(0x11b084,36,49),(0xb243d,36,51),(0x33a2ba,36,52),(0x4bf861,36,53),(0xeb4c8,36,55),(0x22f15,36,56),(0xd754d,36,59),(945,39,39),(23688,39,46),(14187,39,50),(48905,39,53),(4772,39,56),(0x80a53,43,44),(18688,43,49),(0x3be4e,43,50),(0x407b4,43,51),(0x99600,43,52),(0x4a99e,43,54),(0x3cfc8,45,53),(0x90c8e,46,51),(0x29348,46,53),(0x958ca,46,54),(0x86f0a,48,51),(0x9cbdf,49,52),(0x9a113,49,59),(0x105418,49,60),(0x25939,51,52),(0x1d7ce,51,54),(80641,51,55),(0xde47c,52,53),(0x108702,52,54),(0x7b86b,52,55),(0x226f29,53,59),(0xe99e2,53,60),(0x95a3d,54,59),(0x3dd9e,54,60),(0xfb533,55,55),(8947,55,59),(0xf2434,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89392,![0,0,1,0,-2,1,-1,3,2,1,-2,-4,-3]),(1300,![37,-14,14,18,2,3,-40,-2,-26,6,1,-9,13]),(16,![19,3,-34,-2,7,8,-13,-6,20,-40,26,-18,-8])]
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
theorem conclusion : AffineWireTree.Solves t8344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8344

namespace W113Vega13.C00.N8345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x217ad2b4a0a6466,0x1002100111000,[.raw 2 0x1fdf57f 25 0x139020304053505330532052e0a2c0221021f021b040e1413]⟩,⟨2,0x50ee65ecfa139cc,0x1002100110000,[.raw 2 0x1fdf5ff 23 0x1390205330a32052e0a2c0221041f040e0a0914031413]⟩,⟨2,0x562365c1b207808,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13902012a01290128012701261421461f141a01af11]⟩,⟨2,0x4cccbb043a8cf2,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1390203040537053505330a24041f021b0210020e0f11]⟩,⟨2,0xa47d68c860d1924,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0xd079b90fbd3d6a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x701d8b7e52362e,0x1000120110100,[.raw 2 0x1fdf5df 10 0x135022404012c020304]⟩,⟨2,0xf6b18347c5cc96,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2d9f420efe85de0,0x110101020001,[.raw 2 0x35ddffd 8 0x137020132020104]⟩,⟨2,0x1d96cf8f1fc92f4,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13502012c0224020306]⟩,⟨2,0x31074283326a386,0x1001010120110,[.raw 2 0x1f777d7 10 0x1350201040137020304]⟩,⟨2,0x1e14f9d9927c4a,0x1001010121110,[.raw 2 0x1f77757 8 0x132020104013702]⟩,⟨2,0x13b1649431aa2da,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x133020c04012e020704]⟩,⟨2,0x11f745d6ef24b2,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8345.length) := [(0x71620ad3c5942ba,1,39),(0x319b1493938bdcd0,3,13),(0x3c6993a169558a4,3,26),(0x41dddf9da62eb2f4,3,33),(0x72b7fb8a079bade,3,40),(0x71817903a3101cc,12,13),(0x30f7a6b706da5340,12,33),(0x2bc0c5c0902b8bd2,12,50),(0x2646cb59bf921c0,13,13),(0x4c712393d4c314,13,14),(0x3d6365f0cdcf778,13,47),(0x64ddab7c004bfe,14,54),(0x4fb1c745a379dfe,16,43),(0x309124925e3ae0e,18,43),(0x1dee31d1daf89aa,18,49),(0x921d940e61ac464,18,50),(0xdb95d1400075c14,18,53),(0x2e41abc03cb6590,22,36),(0x12a2f2c08342464,22,43),(0x57f7023cd81dc20,22,45),(0x89971b036984b18,22,53),(0x16967e22af6ca8c,22,54),(0xa46df5b3e99c284,24,35),(0x40749ee6085933e0,24,36),(0xdcd82e36a964be0,24,46),(0x135ab3a9159b7f3c,24,51),(0x3fc9f30c4648040,25,33),(0x180e5d2827731cc,25,43),(0x82a280c49998c7a,25,51),(0xe8fd2a1b3277cf0,26,36),(0xb0cf8acc483ae88,26,45),(0x233ce30d59c22aa,26,57),(0x36939c24c0ac9cc,29,44),(0x245be1c3ff93998,29,57),(0x18b28310a4a16bcc,30,36),(0xc7429905207f17a,30,46),(0x7b724ac2a103d62,30,51),(0x496e532ad49b6b4,31,31),(0x5e12badda2bd258,31,36),(0x29c3c8a0a19d72c,31,43),(0xa299fe6351ada8,31,46),(0x23d57cce224e9a88,32,36),(0x90a752b1f4de6b2,32,44),(0x13d01599fce2213a,32,46),(0x3b55ed19a03a934,32,51),(0x45adc6b987598d0,32,57),(0x410a88b877705194,33,35),(0x1382efc5f51c00,33,39),(0xa47bf42e3806a56,33,44),(0x866f06e7eb317d4,33,51),(0xf80e5b205e44148,33,52),(0x1e76095768e2e08e,33,57),(0x302dd55584d0fe82,35,50),(0x17e9a5aff66f94a4,35,56),(0x69a610399e0eb1c,36,46),(0x21242a6c1361fcb2,36,51),(0x66a4503cea6c34,39,43),(0x7993a7ee2840c1,39,49),(0x359e3212dca0538,39,53),(0x22adf8e3a9b0d46,39,54),(0x20b3973f2b47f12,40,57),(0x16237dd1cdb39e0,41,57),(0x1647f00878524cf6,43,51),(0xe34e19db71500e4,43,52),(0x255b358dcf87d8d7,45,45),(0xd83dd80a703a430,46,49),(0x8d673a2b8bf3323,46,53),(0xb5890eb16ecb206,46,54),(0x80b04d04b9605db,47,47),(0x1d5eac5205625b9,47,54),(0x6e8958a558c9ba5,47,55),(0x5743f25b2cf8f33,48,49),(0xd714a509b8580ef,49,51),(0x523810cff8732bd,49,57),(0x13e82ad402ab04f3,51,54),(0xb69570488177a11,51,55),(0x22518954014f0275,52,57),(0x1b6443a847a78b7e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8345

namespace W113Vega13.C00.N8348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c5ef196a4f084,0x1001010121000,[.raw 2 0x1f7777f 25 0x139021e38233523331e2f052e012a14241a21021d040e4615]⟩,⟨2,0x418984441fa3e6,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13902193823351e33192f052e052c012a1e241a1f021d040e4617]⟩,⟨2,0xb96515377a56,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8720ef7445b66a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0xbcedeb92135dc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f91e6cd0aa392,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370201380133012f06]⟩,⟨2,0x4c0afb081c2200,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020604]⟩,⟨2,0x56a51820332662,0x110101020111,[.raw 2 0x35ddfd5 25 0x1e38233523331e2f052e012a14241a21021d040e4615013902]⟩,⟨2,0x24143d53766da2,0x110121000111,[.raw 2 0x35ddfd5 27 0x193823351e33192f052e052c012a1e241a1f021d040e4617013902]⟩,⟨2,0x253464a1ea3bae,0x110101210001,[.raw 2 0x35dddfd 23 0x1e331e2f1e2e1e2d052c01290a240c200a1f3c13013702]⟩,⟨2,0x22b9f4cda12244,0x110121001110,[.raw 2 0x35ddf57 8 0x138020604012d02]⟩,⟨2,0x27f1d55d57c724,0x2001010101110,[.raw 2 0x3f77757 6 0x13702012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8348.length) := [(0x556936fb6bb2f64,2,44),(0xa95f61ac9fad3c,3,31),(0x948ea7b11e64f4,14,14),(0xd48b848c3751c,14,18),(0x36bffed2005384,14,29),(0xb6c2029424fba,14,39),(0xad69a6e72f5e8,14,42),(0xad5a1df3fbf0e,14,44),(0x153c62bf819ac0,14,52),(0x27275875b7612,14,56),(0x2e193d8a99ebc00,17,36),(0x40f21d31dfd974,17,44),(0x64633b57c79b24,18,32),(0x1c6afce822c410,18,33),(0x9064a0fa5752de,18,47),(0x173ff4678729d58,18,57),(0x94beb4445f6800,20,36),(0x3d030c7a55d338,20,46),(0x2169c411e5c2bdc,21,36),(0x3aa7491ee96b16,21,45),(0x4afa88fbe0f064,21,46),(0x16ebf00fead2b8,21,48),(0x57de0d41caac2c,22,35),(0x6a8ef56be90d7c,22,47),(0x7111a5664bf0e4,22,54),(0x7c4ff9b525ee2a,23,57),(0x1e08ee1914576c4,24,36),(0x1a4b1aa43a4f0a2,24,46),(0x6b6932ebe48390,24,47),(0xfd93ab0d000a10,24,51),(0x1f7ebddf9f20d2,25,48),(0x3175a578f7c398,25,55),(0x13b4761716cbbc2,26,46),(0x1088f7da73df3ac,26,47),(0x1b65dd5d15cb1a8,26,55),(0x15448dd8f62c374,26,57),(0xdcebd1f87d48ec,27,36),(0x585226a8be953c,27,46),(0x43c93943693a98,29,29),(0xc18c7b0928f2,29,39),(0x989ce791827388,29,47),(0xbcfb2d97abb4fe,29,48),(0xd4ee64c096963a,30,46),(0xc4de4f3ffcdb04,30,48),(0x899769b020fe0,30,55),(0x43f550427bbbc4,31,31),(0xa329688e0a42e0,31,55),(0xe0f1ea1b4a427c,31,57),(0x45bc4504405cd6,32,45),(0xf58cecd9493d30,32,46),(0x118aea36659bc4,32,51),(0x85c9a95491355a,32,55),(0x4eaaf26961a7a88,33,36),(0x14fcbeb235d76e2,33,44),(0x2e8f50419b1c88c,33,46),(0x68b0ccaa98216e6,33,47),(0x284716b32972594,33,51),(0x5aa56a6475ef382,33,55),(0x3a8a4a5a092900,36,38),(0x5122c36b7f573,38,46),(0x18c91e2aefbbb3,39,48),(0x1e991c21aaf5b,40,47),(0x38502e192cb73,41,48),(0x269c8b7faa119f,42,46),(0x161cf42dfd8ebb,42,48),(0xc33536b795b9b,42,53),(0x7d14f4406700f9,43,52),(0x100f375e0c34d17,43,55),(0x13ab35ff2ba3e4d,45,53),(0xdcb87a3ca48962,45,54),(0x21339fe4d002978,46,53),(0x22c472fdf55341,47,47),(0x55b3f5b4b02b575,47,57),(0x1ced4e1f5e15f97,48,53),(0x9ce6bc6977bb96,48,56),(0xd04e60085133b7,51,51),(0x29e223d520ce2f,51,52),(0x544ee88ef1bed7d,52,53),(0x1e968adc7adfbba,54,57)]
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
theorem conclusion : AffineWireTree.Solves t8348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8348

namespace W113Vega13.C00.N8349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa1e4005d587b835d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4005ce71a939b842,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380130012d06013902]⟩,⟨2,0x8c99bbc8d15765cea,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370201380133012f06]⟩,⟨2,0x7f2585bf727c9da46,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x921c2b28f0f4a94c4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x7f3956ccb6777aa44,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x507e11358fb55fca,0x110101010021,[.raw 2 0x35dddfd 10 0x1380133012f06013702]⟩,⟨2,0x1ce64fe37812ecb5c,0x110101210001,[.raw 2 0x35dddfd 23 0x1e331e2f1e2e1e2d052c01290a240c200a1f3c13013702]⟩,⟨2,0x12480553633095b46,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020138020604]⟩,⟨2,0x2d72b4eacd319a22e,0x110201000111,[.raw 2 0x35fdfd5 10 0x1390201380130012d06]⟩,⟨2,0xcbf5800bd8318d42,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1300201390138012d06]⟩,⟨2,0x2e697ebcb796d7e4a,0x110210000111,[.raw 2 0x35f7fd5 10 0x1390138012d06013002]⟩,⟨2,0xf5e242e518cc215c,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x802831614b02be7c,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1390130012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8349.length) := [(0xc318d639745304840,3,13),(0x70919d91bdbedf54,3,15),(0x490534ee799da6d3c,3,18),(0x25b9804aff2c8c7d2,3,43),(0x1cf19ab232417b766c,12,13),(0x3b517a495a60ee3120,12,33),(0xde0783fb4855382e,13,47),(0xfd5833201b083354,14,31),(0xd2c885496914875a,14,39),(0x6c7eb98383e2333e0,14,44),(0x32fddb9593165425e,14,47),(0x74ea3f12e461d27d4,14,56),(0xfdfbf975c502b3c0,15,46),(0x598d61f6a10cedca0,15,55),(0x1847c33b78e62fc8e,16,55),(0x432b8ea3166b919e8,17,47),(0x3711a127cbcdab63a,18,49),(0x16bd843f2906b3f58,18,50),(0x2d5c147d27b0fe2de,18,56),(0x8ba18450044153290,21,36),(0x19c2a7a1c57c20780,21,44),(0x421527c95af6cdaac,21,46),(0x581c350c794912390,22,54),(0xd336155bc935eebe6,22,56),(0x3842dd39cb2a1b97d4,24,36),(0x4ff31e5819f95f94,24,39),(0x869cf3acaa5e14862,24,44),(0xea3566625035920fe,24,46),(0xce72eb335d8d0d3e,24,47),(0xba8eac5134f5c0028,24,48),(0x6d5d1e37931b3bed8,25,51),(0x2bc0b2c59c6d61cccc,25,53),(0x26da33de8372c1b0a2,26,46),(0x2107d2b007ce054a34,26,47),(0x23cc48f2679408c970,26,55),(0x6bb5362d6b047aa3c,27,36),(0x2cdd66401d0fc81a4,27,46),(0x34de3c8f36840ab54,29,29),(0x2e0e1af7382ba5594,29,36),(0x1369645e25766fcd42,29,47),(0x4ae027b406bf0151e,29,51),(0x2dde06ca8ca4d8d54,31,31),(0x44fe7a9f4a2281870,31,46),(0x17b82adb3b0e4f00a,31,56),(0x2bae928baf67d25154,32,36),(0x10e22ca9ef988b1bda,32,46),(0x140c9da1d1c93c3c6e,32,52),(0xa3d82635448e54c4,33,52),(0x7b73795ef972aae14,33,55),(0x8d6b2a1528ac53a86,33,56),(0x56b483e90c7270322a,35,45),(0x7f7725ed12fdbd74e,36,53),(0x3947451c03ec8c122,38,46),(0xcec67494d22f47e,38,47),(0xbf6c6e40f3e43ef5,38,48),(0x140d9761f247a9d58,39,48),(0xec212036b048bef2,39,53),(0x41c11ff78bab6b34,39,57),(0x142bfeb5bdc11775f,40,54),(0xc6b35c6d44d7fa7d,42,46),(0x89ac12e37d822c791,43,43),(0x1284993a43a65eff2,43,51),(0xd4df16c7a83c0ad9e,43,52),(0x1e4fab90ef3f35e002,44,53),(0x1430259173fd761a12,45,49),(0x292805913efd5ffd42,46,53),(0x1c30e766280e6d9d51,47,47),(0x2745090ddccb3645e,47,49),(0x16f12634954af342a0,47,50),(0x66bbd47810a0b412a,48,49),(0x4af1fc74319fd326f,48,56),(0x8244a50bf68789c47,49,55),(0x9eef9eee19938e576,51,52),(0x3f02a1f1139addd83,52,52),(0x3a8ab14f2eed58b4b6,52,53),(0x25ae29bcad3771da6,52,54),(0xf56ac07e9b815d7c,54,55),(0xf577480fe2e8a6d70,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8349

namespace W113Vega13.C00.N8350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,51803,0x1200100111100,[.raw 2 0x1fdf55f 10 0x137012f012b06012c02]⟩,⟨2,0x4b10d,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x2b75a,0x1001010201110,[.raw 2 0x1f77f57 23 0x137021e331e2f1e2e1e2d052c01290a240c200a1f3c13]⟩,⟨2,42725,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020137012f012c06]⟩,⟨2,0x1a057,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d0205380a330a2e01270a240a230821021e02101e13]⟩,⟨2,0x202b8,0x110101210001,[.raw 2 0x35dddfd 23 0x1e331e2f1e2e1e2d052c01290a240c200a1f3c13013702]⟩,⟨2,99505,0x1211011000011,[.raw 2 0x1d75ff5 10 0x137012f012c06012b02]⟩,⟨2,56472,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,25665,0x110110201110,[.raw 2 0x35d7f57 29 0x5350531052e0a2c0a2b0a240a22041f021e0214021014011919013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8350.length) := [(3264,0,0),(9573,0,1),(8920,0,2),(8884,0,3),(8892,0,4),(9627,0,5),(7377,0,6),(9618,0,7),(8472,0,8),(8468,0,9),(8067,0,10),(8136,0,11),(9728,0,12),(0x30da6,0,54),(3516,1,1),(9163,1,2),(7585,1,3),(6545,1,4),(8399,1,5),(9822,1,6),(10808,1,7),(9932,1,8),(9953,1,9),(9504,1,10),(7019,1,11),(8262,1,12),(4253,2,2),(8290,2,3),(8750,2,4),(8302,2,5),(9479,2,6),(8381,2,7),(8493,2,8),(8464,2,9),(8707,2,10),(9030,2,11),(9121,2,12),(4783,3,3),(9351,3,4),(8640,3,5),(8769,3,6),(8057,3,7),(8944,3,8),(8927,3,9),(8923,3,10),(8896,3,11),(7768,3,12),(67352,3,13),(0x6b9ad,3,31),(0x9b93d,3,33),(54865,3,35),(0x6495a,3,43),(0x5520e,3,45),(0x1cef0d,3,47),(0x1cd8fb,3,49),(0x3162eb,3,53),(0xea07c,3,54),(4205,4,4),(8915,4,5),(8365,4,6),(8620,4,7),(10092,4,8),(10076,4,9),(9227,4,10),(7830,4,11),(6340,4,12),(3990,5,5),(9798,5,6),(7778,5,7),(8789,5,8),(8811,5,9),(8925,5,10),(9157,5,11),(8467,5,12),(3026,6,6),(11341,6,7),(7657,6,8),(7649,6,9),(7890,6,10),(7837,6,11),(11259,6,12),(3091,7,7),(7351,7,8),(7372,7,9),(8766,7,10),(10764,7,11),(9245,7,12),(3933,8,8),(7853,8,9),(8115,8,10),(9846,8,11),(8661,8,12),(3924,9,9),(8120,9,10),(9838,9,11),(8681,9,12),(4133,10,10),(8953,10,11),(9564,10,12),(3448,11,11),(8570,11,12),(4105,12,12),(4808,12,51),(0x1c6bd,18,33),(0x18a27,18,49),(0x86a8d,20,36),(0x238b7,22,36),(96370,22,45),(0x2b3e0,22,55),(0x2a81c4,24,36),(0x39d31,24,44),(0x343c5,24,46),(0xa1bce,24,56),(0x5317d,29,36),(0x3f233,29,46),(0x38ee7,29,54),(0x37512,29,56),(0x92697,31,44),(0xa221f,31,46),(70275,31,47),(0xba7bb,31,56),(0x1cc3f,32,36),(0xa634d,32,46),(3375,32,47),(0x61456,32,56),(0x2cac43,33,36),(0x3519d,33,47),(81667,33,48),(0x63c05,33,55),(0x254be7,35,47),(0x221b4a,36,43),(0x13ea2f,36,46),(0x1f453a,36,49),(0x49aae,36,51),(0x248ec,36,52),(0x1aa8f2,36,53),(0x2e2bc,36,55),(0x2768b,43,46),(73463,43,47),(0x845f8,43,52),(0x989ed,43,56),(0xa7c47,44,46),(0x7ca1c,44,47),(0x3bb5a,44,53),(0x70a40,44,56),(0x50e67,45,46),(0x85177,45,47),(82317,45,49),(53052,45,50),(0x14ede1,45,56),(74094,46,47),(0xbb1a1,46,53),(0x3e828,46,54),(0x5271f,46,56),(0xa77f4,47,47),(0x8d217,47,56),(0x76d9d,48,51),(0x2e020,48,52),(0xddead,52,53),(0x49cd7,52,54),(0x23f62,52,55),(0xa8bfe,53,55),(0x9cc97,53,56),(0x75811,55,55),(73930,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2,![15,-40,8,-5,-34,-6,13,22,35,35,15,-34,-19]),(693,![40,-23,3,13,13,-5,-26,10,-11,-11,-3,9,-8]),(548,![19,2,8,-2,-40,3,35,33,-31,-31,14,6,35]),(750,![26,-4,-16,-8,13,-26,40,-30,5,5,6,15,-2]),(606,![8,-40,0,-4,-21,6,16,38,9,9,16,-18,-17]),(312,![40,-2,3,8,-7,-2,-15,17,-26,-26,9,9,26]),(473,![5,-34,-11,40,30,6,-20,-15,-2,-2,3,10,-24]),(713,![24,3,2,-3,-19,-5,40,-32,-10,-10,13,24,-30])]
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
theorem conclusion : AffineWireTree.Solves t8350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8350

namespace W113Vega13.C00.N8351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a5e37bb1149c2,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360132013006012c02]⟩,⟨2,0x715c7531748be6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,0x9144138de7a6d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb1c939a669024,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020136020604]⟩,⟨2,0x408a88b34443ec,0x110101001112,[.raw 2 0x35ddf57 10 0x1360206020306012d02]⟩,⟨2,0x23b72a27046780,0x1001201111000,[.raw 2 0x1f7d57f 8 0x130020136020704]⟩,⟨2,0x3ea66ff48b573a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360206020306]⟩,⟨2,0x6ecef77e03fcaa,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040136020604]⟩,⟨2,0x85903a3acc162,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d0255334b2e092701822401822340210420041e04150412081001f517]⟩,⟨2,0x50762b0ffe23b6,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020604012d020304]⟩,⟨2,0xde7d5b5daba2e,0x112010000111,[.raw 2 0x35f7fd5 10 0x1360132012c06013002]⟩,⟨2,0x7b257d6ee4496,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8351.length) := [(0x46587ae20fef9ec,3,3),(0xb4d421daa094810,3,12),(0x38c2aa316606d8c,3,16),(0x10d8b43d7d2e600,3,24),(0x161e07ed54ac3dc,3,43),(0x6b409bdefe6282,3,47),(0x36c358e56ffa940,3,49),(0x3ecdb103eec882,6,39),(0x2731246e7a5a2c0,12,12),(0x13de3941ab089cc,12,13),(0xb9838e2abca890,12,33),(0x15b082b809e06a0,12,43),(0x94bbc73eb00eb8,12,49),(0x18822ab3c620618,12,50),(0x10c1b423c317f8,13,47),(0x52ea9c14aad9a,14,39),(0x1961d795c0408,21,39),(0x5668b63323fb10,22,53),(0x3d9d0287829f678,24,36),(0x1c40f226615de0e,24,46),(0x1742fb217dd1ea4,24,48),(0x23c3fecbcb265c,24,54),(0x257360d52fca32,25,46),(0x819d114cb5f898,25,49),(0xd2bcf4b1f37efc,29,46),(0x1881ce1aa3cf9ce,29,48),(0x8d8ec97448882a,30,48),(0x36aab173d5d580,31,36),(0x5c4a1c6e87642,31,39),(0x1e9df90b503b464,31,46),(0xe2afc5c5abd59c,32,36),(0x9549ae146ee1b8,32,46),(0x4f12477fdda4a,32,48),(0x61d7788c90b3b4,32,52),(0x3be34ae7038de6,32,54),(0x140473bc38fbc,33,39),(0x63912be4a6ea00,33,47),(0x4e809ed84e7000,33,48),(0xedc9902d6cabfe,33,52),(0x17b0b912f4cb95c,33,54),(0x36228a356e6e4c,35,35),(0x81e09331c97e112,35,43),(0x3aedf73e5db3b08,35,45),(0x6da0087dcd0f396,35,49),(0x5806d5b6f0629c2,35,52),(0x3fcb6b26e84bf98,36,36),(0x3e3bff13de3a8de,36,46),(0x6c02e3bfecf9d4,36,49),(0x51e27091c46e8ca,36,51),(0xd5dc21a3268eb,38,54),(0x4422d9f197c5c,39,48),(0x4884a110dac531,39,53),(0x3340a2b0ad0b9e,39,54),(0x6d5cd16fe754e,40,49),(0xe65e858b5f8bff,43,45),(0x89ca2b676d47af,43,47),(0x15854f30fcf3f36,43,48),(0x1151feca410b285,43,52),(0x29958327d52366,44,44),(0x40e3acbee8f703,44,46),(0xab71976f82716a,44,53),(0x717ef02c7c944b,45,49),(0x9a45a40c283e6d,45,51),(0x1f5273b470883ce,45,53),(0x6c02e3bfecf9d4,46,49),(0x22eeb2f24640af4,46,53),(0xc98bc310c3b869,47,47),(0xb6eeeba86dc6b9,47,49),(0xf8d1e2155f3265,47,52),(0x804f2b8ff54b8e,48,49),(0x329ba00dd5b6737,48,53),(0x2ea7e0520a8da,48,54),(0x1151feca410b285,49,52),(0x2dd43f3623213,50,52),(0xa81cfcd5e9598e,51,53),(0x979ecc828aeb45,52,52),(0x17860da91ae404d,52,53),(0x69b9a0790339270,53,54),(0x266b1d28b1578cc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8351

namespace W113Vega13.C00.N8352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3ec4b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20d16,0x1000120111100,[.raw 2 0x1fdf55f 8 0x132022404012c02]⟩,⟨2,78178,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,68384,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13202012c022404]⟩,⟨2,0x2dc1c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020204]⟩,⟨2,6951,0x111021000011,[.raw 2 0x357dff5 8 0x12c020132022404]⟩,⟨2,97241,0x110101001112,[.raw 2 0x35ddf57 8 0x135020204012d02]⟩,⟨2,47649,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1df1f,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8352.length) := [(9786,0,0),(19434,0,1),(19344,0,2),(19947,0,3),(19680,0,4),(19534,0,5),(19892,0,6),(19890,0,7),(19694,0,8),(19782,0,9),(19862,0,10),(19744,0,11),(19622,0,12),(10269,1,1),(18516,1,2),(20083,1,3),(21294,1,4),(19950,1,5),(18811,1,6),(18718,1,7),(18472,1,8),(18470,1,9),(20008,1,10),(20788,1,11),(20664,1,12),(0xfaf77,1,48),(9197,2,2),(20709,2,3),(20048,2,4),(18788,2,5),(20599,2,6),(20412,2,7),(19852,2,8),(19844,2,9),(19992,2,10),(20254,2,11),(0x317841,2,12),(42459,2,39),(0x1cf17b,2,46),(9511,3,3),(19035,3,4),(20079,3,5),(19522,3,6),(19593,3,7),(19986,3,8),(19986,3,9),(19469,3,10),(19083,3,11),(19475,3,12),(0x308c7,3,36),(10236,4,4),(20904,4,5),(18252,4,6),(18368,4,7),(18784,4,8),(18744,4,9),(19604,4,10),(19904,4,11),(0x6cc2a,4,12),(9852,5,5),(19213,5,6),(19188,5,7),(18974,5,8),(18924,5,9),(19760,5,10),(20496,5,11),(20362,5,12),(10304,6,6),(20699,6,7),(20770,6,8),(20794,6,9),(19483,6,10),(18804,6,11),(18808,6,12),(49789,6,20),(14167,6,46),(10336,7,7),(20756,7,8),(20746,7,9),(19516,7,10),(18898,7,11),(18742,7,12),(10319,8,8),(20611,8,9),(19607,8,10),(19227,8,11),(18874,8,12),(10302,9,9),(19667,9,10),(19231,9,11),(18830,9,12),(9827,10,10),(19606,10,11),(19757,10,12),(9817,11,11),(20145,11,12),(10172,12,12),(0x1d931,12,14),(93399,12,32),(0x656e8,12,33),(0x2e40d,12,45),(0x3d252,12,47),(0x1b900e,12,50),(0x279d3,13,48),(0x657b5,13,53),(28411,14,14),(56044,14,24),(2557,14,39),(0x86389,14,53),(1447,20,39),(0x18de9,21,50),(32754,22,36),(1828,22,39),(26039,22,50),(20169,24,39),(0x4dc3f,24,46),(0x9f33b,24,53),(0x4f367,26,36),(0x3adb2,29,48),(819,31,39),(0x8c12b,31,46),(0x59333,32,45),(0x4f2ef,32,46),(0x46a2c,32,48),(0x4af02,32,52),(6548,33,39),(45620,33,48),(47639,33,49),(0xcc76d,33,53),(0x4b076,35,36),(0x3dcdd,35,47),(89362,35,49),(0x30e4f,35,51),(45880,35,52),(0x34cdc6,36,36),(0x294bb,36,45),(0x2f95f6,36,46),(0x6a022,36,47),(0x1eb102,36,48),(0x49962,36,49),(0x112a44,36,50),(0x23da1e,36,51),(0x1a0bb,36,52),(0x9e10a,43,46),(0x30bfb,43,47),(0x32194,43,48),(0x9a033,43,49),(0x58e1d,43,51),(0x5d922,43,52),(0x380ed,45,47),(0x7f628,45,49),(0x13b1a5,45,50),(0x4f522,45,51),(0x8116d,45,52),(0x1026b1,46,50),(0xe1f05,46,51),(0x4473f,47,49),(45474,47,50),(0x45667,47,52),(0x43d45,49,49),(14112,49,51),(0x61006,49,52),(0x2fa3b,49,53),(74401,50,51),(0x101bb2,50,52),(0x5d9c6,51,51),(0x591c6,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(426,![4,-40,13,5,-40,-24,38,38,35,36,-3,-22,-31]),(244,![10,22,40,-28,-21,20,-14,-10,6,6,-9,-22,-3]),(393,![25,0,24,12,2,-40,-13,3,4,-1,-26,16,27]),(668,![4,40,-3,9,-35,-22,9,3,-15,3,39,11,1])]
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
theorem conclusion : AffineWireTree.Solves t8352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8352

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8352 : AffineWireTree.Solves t8352 goal := N8352.conclusion
theorem solve8351 : AffineWireTree.Solves t8351 goal := N8351.conclusion
theorem solve8350 : AffineWireTree.Solves t8350 goal := N8350.conclusion
theorem solve8349 : AffineWireTree.Solves t8349 goal := N8349.conclusion
theorem solve8348 : AffineWireTree.Solves t8348 goal := N8348.conclusion
theorem solve8347 : AffineWireTree.Solves t8347 goal := AffineWireTree.combine t8347 l8347 goal solve8348 solve8349
theorem solve8346 : AffineWireTree.Solves t8346 goal := AffineWireTree.combine t8346 l8346 goal solve8347 solve8350
theorem solve8345 : AffineWireTree.Solves t8345 goal := N8345.conclusion
theorem solve8344 : AffineWireTree.Solves t8344 goal := N8344.conclusion
theorem solve8343 : AffineWireTree.Solves t8343 goal := N8343.conclusion
theorem solve8342 : AffineWireTree.Solves t8342 goal := N8342.conclusion
theorem solve8341 : AffineWireTree.Solves t8341 goal := AffineWireTree.combine t8341 l8341 goal solve8342 solve8343
theorem solve8340 : AffineWireTree.Solves t8340 goal := N8340.conclusion
theorem solve8339 : AffineWireTree.Solves t8339 goal := AffineWireTree.combine t8339 l8339 goal solve8340 solve8341
theorem solve8338 : AffineWireTree.Solves t8338 goal := N8338.conclusion
theorem solve8337 : AffineWireTree.Solves t8337 goal := AffineWireTree.combine t8337 l8337 goal solve8338 solve8339
theorem solve8336 : AffineWireTree.Solves t8336 goal := AffineWireTree.combine t8336 l8336 goal solve8337 solve8344
theorem solve8335 : AffineWireTree.Solves t8335 goal := N8335.conclusion
theorem solve8334 : AffineWireTree.Solves t8334 goal := N8334.conclusion
theorem solve8333 : AffineWireTree.Solves t8333 goal := AffineWireTree.combine t8333 l8333 goal solve8334 solve8335
theorem solve8332 : AffineWireTree.Solves t8332 goal := AffineWireTree.combine t8332 l8332 goal solve8333 solve8336
theorem solve8331 : AffineWireTree.Solves t8331 goal := N8331.conclusion
theorem solve8330 : AffineWireTree.Solves t8330 goal := AffineWireTree.combine t8330 l8330 goal solve8331 solve8332
theorem solve8329 : AffineWireTree.Solves t8329 goal := AffineWireTree.combine t8329 l8329 goal solve8330 solve8345
theorem solve8328 : AffineWireTree.Solves t8328 goal := N8328.conclusion
theorem solve8327 : AffineWireTree.Solves t8327 goal := N8327.conclusion
theorem solve8326 : AffineWireTree.Solves t8326 goal := N8326.conclusion
theorem solve8325 : AffineWireTree.Solves t8325 goal := AffineWireTree.combine t8325 l8325 goal solve8326 solve8327
theorem solve8324 : AffineWireTree.Solves t8324 goal := AffineWireTree.combine t8324 l8324 goal solve8325 solve8328
theorem solve8323 : AffineWireTree.Solves t8323 goal := AffineWireTree.combine t8323 l8323 goal solve8324 solve8329
theorem solve8322 : AffineWireTree.Solves t8322 goal := AffineWireTree.combine t8322 l8322 goal solve8323 solve8346
theorem solve8321 : AffineWireTree.Solves t8321 goal := AffineWireTree.combine t8321 l8321 goal solve8322 solve8351
theorem solve8320 : AffineWireTree.Solves t8320 goal := AffineWireTree.combine t8320 l8320 goal solve8321 solve8352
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
    have v8320 : Valid t8320 x := by
      refine push_valid 38 t8222 ⟨negLinear l8222, true⟩ x v8222 ?_
      change 0 < evalLinear (negLinear l8222) x
      rw [evalLinear_neg, e8222]
      exact neg_pos.mpr (hneg 3269 (by decide))
    exact solve8320 x (fun j => hw.nonneg _) (weights_mass w hw) v8320
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
