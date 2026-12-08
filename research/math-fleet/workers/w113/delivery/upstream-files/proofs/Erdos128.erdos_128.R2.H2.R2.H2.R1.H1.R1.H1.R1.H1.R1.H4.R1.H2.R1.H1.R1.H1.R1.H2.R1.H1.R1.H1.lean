import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def t3266 := AffineClosure.negative t3094 l3094
def l3266 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3267 := AffineClosure.positive t3266 l3266
def l3267 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,-1]
def t3268 := AffineClosure.positive t3267 l3267
def l3268 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,1]
def t3269 := AffineClosure.positive t3268 l3268
def l3269 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3270 := AffineClosure.positive t3269 l3269
def l3270 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3271 := AffineClosure.positive t3270 l3270
def l3271 : Linear 13 := ![-1,1,-1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3272 := AffineClosure.positive t3271 l3271
def l3272 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3273 := AffineClosure.positive t3272 l3272
def t3274 := AffineClosure.negative t3272 l3272
def l3274 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3275 := AffineClosure.positive t3274 l3274
def t3276 := AffineClosure.negative t3274 l3274
def t3277 := AffineClosure.negative t3271 l3271
def l3277 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,1,1]
def t3278 := AffineClosure.positive t3277 l3277
def l3278 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3279 := AffineClosure.positive t3278 l3278
def l3279 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3280 := AffineClosure.positive t3279 l3279
def l3280 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3281 := AffineClosure.positive t3280 l3280
def l3281 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3282 := AffineClosure.positive t3281 l3281
def t3283 := AffineClosure.negative t3281 l3281
def t3284 := AffineClosure.negative t3280 l3280
def t3285 := AffineClosure.negative t3279 l3279
def l3285 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3286 := AffineClosure.positive t3285 l3285
def t3287 := AffineClosure.negative t3285 l3285
def t3288 := AffineClosure.negative t3278 l3278
def t3289 := AffineClosure.negative t3277 l3277
def l3289 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3290 := AffineClosure.positive t3289 l3289
def l3290 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3291 := AffineClosure.positive t3290 l3290
def t3292 := AffineClosure.negative t3290 l3290
def t3293 := AffineClosure.negative t3289 l3289
def l3293 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3294 := AffineClosure.positive t3293 l3293
def t3295 := AffineClosure.negative t3293 l3293
def l3295 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3296 := AffineClosure.positive t3295 l3295
def l3296 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3297 := AffineClosure.positive t3296 l3296
def l3297 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3298 := AffineClosure.positive t3297 l3297
def t3299 := AffineClosure.negative t3297 l3297
def t3300 := AffineClosure.negative t3296 l3296
def t3301 := AffineClosure.negative t3295 l3295
def t3302 := AffineClosure.negative t3270 l3270
def l3302 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3303 := AffineClosure.positive t3302 l3302
def l3303 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3304 := AffineClosure.positive t3303 l3303
def l3304 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3305 := AffineClosure.positive t3304 l3304
def l3305 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3306 := AffineClosure.positive t3305 l3305
def t3307 := AffineClosure.negative t3305 l3305
def t3308 := AffineClosure.negative t3304 l3304
def t3309 := AffineClosure.negative t3303 l3303
def t3310 := AffineClosure.negative t3302 l3302
def l3310 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3311 := AffineClosure.positive t3310 l3310
def l3311 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3312 := AffineClosure.positive t3311 l3311
def t3313 := AffineClosure.negative t3311 l3311
def t3314 := AffineClosure.negative t3310 l3310
def t3315 := AffineClosure.negative t3269 l3269
def l3315 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3316 := AffineClosure.positive t3315 l3315
def l3316 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3317 := AffineClosure.positive t3316 l3316
def t3318 := AffineClosure.negative t3316 l3316
def l3318 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3319 := AffineClosure.positive t3318 l3318
def l3319 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3320 := AffineClosure.positive t3319 l3319
def l3320 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3321 := AffineClosure.positive t3320 l3320
def l3321 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3322 := AffineClosure.positive t3321 l3321
def l3322 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3323 := AffineClosure.positive t3322 l3322
def t3324 := AffineClosure.negative t3322 l3322
def t3325 := AffineClosure.negative t3321 l3321
def t3326 := AffineClosure.negative t3320 l3320
def t3327 := AffineClosure.negative t3319 l3319
def t3328 := AffineClosure.negative t3318 l3318
def l3328 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3329 := AffineClosure.positive t3328 l3328
def l3329 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3330 := AffineClosure.positive t3329 l3329
def l3330 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3331 := AffineClosure.positive t3330 l3330
def t3332 := AffineClosure.negative t3330 l3330
def l3332 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3333 := AffineClosure.positive t3332 l3332
def t3334 := AffineClosure.negative t3332 l3332
def l3334 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3335 := AffineClosure.positive t3334 l3334
def t3336 := AffineClosure.negative t3334 l3334
def t3337 := AffineClosure.negative t3329 l3329
def t3338 := AffineClosure.negative t3328 l3328
def l3338 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3339 := AffineClosure.positive t3338 l3338
def l3339 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3340 := AffineClosure.positive t3339 l3339
def t3341 := AffineClosure.negative t3339 l3339
def t3342 := AffineClosure.negative t3338 l3338
def t3343 := AffineClosure.negative t3315 l3315
def l3343 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3344 := AffineClosure.positive t3343 l3343
def t3345 := AffineClosure.negative t3343 l3343
def l3345 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3346 := AffineClosure.positive t3345 l3345
def l3346 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3347 := AffineClosure.positive t3346 l3346
def t3348 := AffineClosure.negative t3346 l3346
def t3349 := AffineClosure.negative t3345 l3345
end W113Vega13.C00

namespace W113Vega13.C00.N3273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xcb88974df2b06426c,0x110010000211,[.raw 2 0x35f7ff5 8 0x139020137020904]⟩,⟨2,0x140725c0b5f2e357e8,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f020a3905380537053528240a23022102200c1d04192315]⟩,⟨2,0x29f7e299e923e790,0x1001101111200,[.raw 2 0x1f5d57f 8 0x137020904013902]⟩,⟨2,0x62dbd3c16b86b9ecc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x78cb4fec427e1c4f8,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b0204d8387d2c082a0e2803271e1f01be1d018c1932171e163215501202fc0e0c8e1b]⟩,⟨2,0x63e6a67849bc567b0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x19390a381e370534052b2824021a041910180417040f4117012c02]⟩,⟨2,0x4fbd915e52d1660a0,0x110101010021,[.raw 2 0x35dddfd 25 0xa3905380537053528240a23022102200c1d04192315012f02]⟩,⟨2,0x888f5aa4cc426f60,0x1120101000110,[.raw 2 0x17ddfd7 8 0x131020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3273.length) := [(0x1649f00f722f360d48,0,14),(0x4a0d2cbae9e6e9d8d8,0,57),(0x25609e5131a3072f98,2,18),(0x1b0936f60f243c9f2c,9,18),(0x152664725077985b50,14,36),(0x8b5304abfdb7e7128,14,56),(0x13baee4f3433ede7c,15,55),(0x2a70da7d4f24fd4b14,16,55),(0x1433789d038a84a568,17,50),(0x5e1599c707aa8d244,18,29),(0x1906d4244d7d236e4,18,35),(0x20ab666f8d170ce73e,18,43),(0x2b221d94090d14ee6,18,46),(0x1d07590eb023ae1b36,18,47),(0xac85f372b8848d510,18,48),(0xa7102b8f6997673ae,18,52),(0xb7e5a5b896c76811e,18,53),(0x1ca7053d13ccf96b0,21,23),(0x510320a6c4a242ab8,22,23),(0x2f12a44d86733df40,22,31),(0x268b7187ae3508e650,22,35),(0x4ac1561e20cd6b20,22,38),(0x1b647b614f64b78c,22,39),(0xd1113812c08b7f90,22,40),(0xf4a6e0c35851144bc,22,43),(0xabeea900714506004,22,47),(0x148a7f7060bd553190,22,50),(0x5e2ee030b45e97cec,22,56),(0x3034cba8fd9f27a33c,22,57),(0x11639595fe206bbe8,23,23),(0xda97d6e1ec0bf3200,23,25),(0x4f09eeeac815209a8,23,31),(0xcfb111da55da990f0,23,52),(0x4bb8c61e150f88268,23,53),(0x5d81846d8f577e894,23,57),(0xcda5bf988ab34b550,24,25),(0x7cc748d211eb95658,24,28),(0x1453e7728c495b9888,24,29),(0x1d2442d2ae48923180,24,35),(0x7792a3adbce7557378,24,36),(0x11ce70acf6c9530a58,24,45),(0x1788d6d351f0afcf6c,24,50),(0x13bca624e3a62aa114,24,52),(0x11e781653fd7efa7a8,24,56),(0xd49099d7d9886a5fc,25,29),(0x15ace55d7a77b32a44,25,46),(0x1659593ff216711270,25,49),(0xe99e94cb58c57c54,25,53),(0xce5e3adf9418e1a5c,25,55),(0xe7a9c96e650a6c6e0,25,56),(0x1272d99de3488ac744,26,55),(0xd4a4c4f657b3a74dc,26,56),(0x102adbc8f3dac98ef4,29,29),(0xaf575de5033653f56,29,49),(0x1b48f278c69590c07e,29,50),(0x1500364a8a75c00662,29,56),(0x196cb18ebe29de2fbc,29,57),(0x10715da84652bcdcb4,31,45),(0x3fbc9d369c6eed6e,32,45),(0x2a94dd031799ed56c,32,50),(0x4b514534dbcfcf8264,35,47),(0x52e50464222cc9b80c,36,46),(0xe18912f2ef18138a8,36,53),(0x95d8cd09ddb838b540,36,57),(0xf6a848c26fae57f8,38,45),(0x23e195bf22751981,39,45),(0x561c49095f725e24,39,47),(0x10b306690f7f99090,40,55),(0xd66c039af1f699e70,43,43),(0x110c1373e24ec42b22,43,50),(0x1271222f29f9a3b306,45,45),(0x279ec4e198df320b88,45,50),(0x52fe3698a62b96d51,45,52),(0x295d218b6b352bef52,46,56),(0x4f25e21b412e3b03b2,47,47),(0x1582cb1f16d561d47e,47,50),(0x143ad9b0bc1772f22a,47,52),(0x1f43b9e80906d0dc2,49,49),(0x1a644bbcd6482922dc,49,53),(0x625adb4781aafd140,49,56),(0xc68ca09c497ba4de4,50,52),(0x1f5fe859423458d31a,53,56),(0x19f7ece0753db34a48,55,55),(0x1f08a8f7aa2ebfea,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3273

namespace W113Vega13.C00.N3275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4f477,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,40788,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53805370532052e052b021f041904180f11012c02]⟩,⟨2,0x20302,0x1001010102111,[.raw 2 0x1f777d5 8 0x12f020004013a02]⟩,⟨2,0x395ca,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f02013a020004]⟩,⟨2,24511,0x110101021000,[.raw 2 0x35ddf7f 17 0x13a020532052b021d041a0219020e0a0d]⟩,⟨2,62807,0x120101011000,[.raw 2 0x37ddd7f 19 0x13a0205320a22021d021a02160215020e0f0f]⟩,⟨2,89259,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b0204d8387d2c082a0e2803271e1f01be1d018c1932171e163215501202fc0e0c8e1b]⟩,⟨2,91111,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a39053805320a2c0a240a23021d0219021604150a001417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3275.length) := [(1924,0,0),(4357,0,1),(4293,0,2),(4403,0,3),(4054,0,4),(4448,0,5),(4232,0,6),(4038,0,7),(4796,0,8),(5440,0,9),(4715,0,10),(4781,0,11),(4748,0,12),(0x1157ae,0,25),(0x516e6e,0,47),(0x1c8a79,0,50),(0x109ca9,0,55),(2978,1,1),(4183,1,2),(4330,1,3),(5251,1,4),(3540,1,5),(4332,1,6),(4641,1,7),(5189,1,8),(4587,1,9),(3361,1,10),(4455,1,11),(4285,1,12),(2111,2,2),(4624,2,3),(4451,2,4),(4542,2,5),(4185,2,6),(4479,2,7),(4510,2,8),(5001,2,9),(4835,2,10),(4406,2,11),(4286,2,12),(0x4dacb,2,18),(0x1afbc3,2,36),(0x16efe6,2,56),(2173,3,3),(4201,3,4),(4609,3,5),(4670,3,6),(4277,3,7),(4491,3,8),(4484,3,9),(4569,3,10),(4656,3,11),(4732,3,12),(2271,4,4),(3991,4,5),(4503,4,6),(4167,4,7),(5061,4,8),(4785,4,9),(3891,4,10),(4762,4,11),(4782,4,12),(0x3846c,4,56),(2522,5,5),(4435,5,6),(4375,5,7),(4120,5,8),(4685,5,9),(5275,5,10),(4511,5,11),(4551,5,12),(2073,6,6),(4472,6,7),(4563,6,8),(5019,6,9),(4706,6,10),(4423,6,11),(4275,6,12),(2059,7,7),(4806,7,8),(4974,7,9),(4405,7,10),(4799,7,11),(4848,7,12),(2278,8,8),(3922,8,9),(3822,8,10),(4267,8,11),(4266,8,12),(1499,9,9),(4212,9,10),(4224,9,11),(4411,9,12),(2652,10,10),(4505,10,11),(4676,10,12),(2096,11,11),(4166,11,12),(2028,12,12),(27511,14,18),(5441,14,23),(0xf1711,14,36),(0x260c9,14,57),(73842,18,25),(49871,18,26),(0x7c947,18,35),(0x3dfcc,18,43),(0xaf8cd,18,46),(0xa5cc4,18,55),(0x50637,22,50),(0x1b33a,23,29),(0x2317c,23,44),(50362,23,45),(0xa15a2,23,46),(0x35424,23,58),(0x36732,24,25),(0x18bb01,24,34),(0xf79c0,24,35),(0x185995,24,36),(0x15b0ba,24,44),(0xd9eae,24,47),(0x4583f,24,56),(0xeafa8,24,57),(14665,25,29),(0x686db,25,36),(6100,25,43),(0xc4eec,25,56),(0xe55df,25,57),(98694,26,36),(29854,26,56),(0x30ca9,27,36),(92694,27,47),(0x8d823,29,36),(78078,29,43),(0x638b8,29,47),(73786,31,31),(20790,31,55),(0xfedb7,35,55),(0xdb62c,36,43),(0x121d81,36,46),(0x72d21,36,50),(0x14c372,36,52),(13307,42,47),(0x7d722,43,43),(0x7a496,43,46),(0x139763,43,50),(0x88229,43,55),(0xf496a,43,56),(0xa056f,43,57),(0xb338f,43,58),(0x4e23d,44,58),(12787,45,50),(0xb4702,46,47),(0x75b13,46,50),(0xc5df6,46,56),(0x1da26d,47,47),(0x1a719d,47,49),(0x3ef7d,48,56),(0x2160d1,50,55),(0x30c12,50,57),(0x129bfd,50,58),(84809,52,56),(0x6a32a,52,57),(0xe764b,53,56),(0x60267,54,56),(0x123d2f,55,55),(0xd3a94,55,56),(0x74246,56,58),(0x75b68,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1130,![4,-40,6,5,-20,25,2,-3,-19,0,32,0,3]),(61079,![1,1,-1,0,2,1,-3,-4,-1,-1,1,-2,4]),(46,![4,-10,-30,22,26,-6,-30,22,-3,23,16,-23,-40]),(757,![28,1,10,4,14,5,11,18,-17,-40,-6,-12,-9]),(22392,![3,1,4,-1,-2,1,-3,1,1,2,-1,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t3275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3275

namespace W113Vega13.C00.N3276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b6a1941d21f5ca98434,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d02053a0538052e0a22021d061902180f0f]⟩,⟨2,0x1adb4f975102829420d2,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53805370532052e052b021f041904180f11012c02]⟩,⟨2,0xe498cc33a55b1af4d5c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xefaee722d1370320b7c,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13a02053905380534052c14240a230620021d02121413]⟩,⟨2,0x2fe935b235b13f7b0d3e,0x1001010100121,[.raw 2 0x1f777dd 21 0x13a020a380a370534052d052b021f061d02190f11]⟩,⟨2,0x1e6366b812eff9eff82a,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b0204d8387d2c082a0e2803271e1f01be1d018c1932171e163215501202fc0e0c8e1b]⟩,⟨2,0x10d9097ebcd9aa9185ca,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a39053805320a2c0a240a23021d0219021604150a001417]⟩,⟨2,0x4e4ea1410f93b4e9ec8,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053805370532052e052b021f041904180f11]⟩,⟨2,0xd76e8aaf2753997c1cc,0x110101211000,[.raw 2 0x35ddd7f 23 0x53905380534052c14240a230620021d02121413013a02]⟩,⟨2,0x1a5b4b63aae5aba7004,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x597706e97931217d8e6,0x1211011000011,[.raw 2 0x1d75ff5 36 0x4d8387d2c082a0e2803271e1f01be1d018c1932171e163215501202fc0e0c8e1b012b02]⟩,⟨2,0x2219594f46bc8cc1f28,0x111012000011,[.raw 2 0x3577ff5 6 0x12c02013702]⟩,⟨2,0x1fe837004fc3bdfce3c,0x111010200011,[.raw 2 0x3577ff5 8 0x12c022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3276.length) := [(0x1eba6418feca77d780f0,13,25),(0x6e8c40849873271d1b8,13,29),(0x8e42a4c2147f8705bc4,13,56),(0x1e20907ee3ad0a97ac80,14,18),(0x28d24041ba0c0c1bda10,14,34),(0x79bb84e07b6ad26645ec,14,36),(0x102cfd2859345844afc8,14,50),(0x78a488d45da2921cf356,14,56),(0x187414b6c140f046ebd8,15,43),(0x280f11e94fcdd1a95dfa,17,43),(0x1290f425f9cb53d23842,18,45),(0x201c4412fd95f220f7d8,18,46),(0x1e13048aca4c7e96c328,18,52),(0x8d1fc472250b97bc0b0,18,53),(0xe61d81ca0dccb413bac,19,24),(0x1712c52730c0715730a0,19,43),(0x10d98147508916c088fa,19,46),(0x39053f073b4ce44ad74c,19,55),(0xfc9a75ba1133cc9ffc4,20,24),(0x16f78d682b1845ac959a,20,46),(0x7aa0131ae5d31b79eba,20,55),(0x1ef8fed8ee94e26d1348,21,50),(0xd5b979db7df65d80b44,22,24),(0x289050b8ea4a82724240,22,47),(0xc5ee5490a7d1f5b578a,22,55),(0x6d25ea276ff3611d416,22,58),(0x2d6bf804d68ed5619a4,23,24),(0x10a98ccab744bdbcc344,23,29),(0x1d60110f5ee795a34ebc,23,46),(0x1c4db58646d526105b48,23,53),(0xe62e688994d6d73091c,24,25),(0x1fca3b12a359294e541c,24,28),(0x12ce95bcd8db859f458,24,29),(0xf37bb3d7aa56be449ec,24,30),(0x1088c5bbe13346b1ac90,24,34),(0xd587b2dbe77570bad7f4,24,36),(0x30ee975177d5b3cc6f7e,24,56),(0xb23cdc0e18aa49c4a7c,25,25),(0xaa4a6a9ae3c6ff4e77e,25,50),(0x23c6c153a339fc5e04ec,26,43),(0x362f15b37ae4d2568154,26,50),(0x35072ff38d0098fcde3a,26,56),(0xe3b2c5f5c17a8a1c7f8,27,31),(0x57f03ae8f0f4d00fbf5a,27,44),(0x3be0864f4ca3e6d820a2,27,45),(0xb4469e8a1f381a35d50,28,45),(0x1aea1cef9c84dd38c8,29,31),(0x12dc7e4c0fb81bac8418,29,33),(0x2a435b9728ddf061bfaa,29,53),(0xb8ce3f41348f4fb43c8,29,55),(0x23e93b0a672a06cc896,29,56),(0x5c7f13a2473af13e6f2,30,43),(0x2b6c1e2fd33be5cfe3c2,31,45),(0x618d16c586ecd0646860,31,46),(0x2154f35ebf6d8fd912bc,31,50),(0x40a17f6022b456287b4a,31,57),(0x252d1e9cff4a0768550c,32,43),(0x7648fb60ea097c305242,32,50),(0x22d0c6380a580557c50c,33,36),(0x1e54cded944343a2c44a,33,46),(0x97cba4ebcb47cdf2da6c,33,56),(0x52746b001325428a7b84,33,57),(0xd9121b10fb82db6b64,36,38),(0x22f133da43964af05730,36,46),(0x872c772fd5274f7ced8,38,56),(0x8ee52510f9f453764ee,38,57),(0x241119801eb5a488f3f,39,45),(0x9c8c8914a7ea249b6e,40,44),(0x30fef1c5e3350252867,40,52),(0x151e1139aeb842ebd35,42,52),(0x477fbbeb4573f769ced,42,55),(0x32856b439c883301db8c,43,43),(0x7faf274ce2e7a61ce472,46,56),(0x3208c1839eaaf8cc918,47,58),(0xaceb2decd89f38b9b64,49,52),(0x25fda076adee2208544b,50,55),(0xd5c235433c0a5f6392d,52,56),(0x2b315539ca12e96ca325,53,56),(0x72bafac202ae6a81082f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3276

namespace W113Vega13.C00.N3282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x38b75,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,0x20284,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13901370133012b0209012c02]⟩,⟨2,4908,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19994,0x1201100111000,[.raw 2 0x1f5f57f 8 0x139020304013c02]⟩,⟨2,0x1f0a4,0x120101011000,[.raw 2 0x37ddd7f 19 0x13d02053c05390532021d021a041602150f0f]⟩,⟨2,0x2785a,0x110101021000,[.raw 2 0x35ddf7f 17 0x13d020532052b021d041a0219020e0a0d]⟩,⟨2,0x30541,0x210011000111,[.raw 2 0x3df5fd5 8 0x13c020139020304]⟩,⟨2,39239,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3282.length) := [(12040,0,0),(24802,0,1),(24917,0,2),(24584,0,3),(23599,0,4),(24759,0,5),(23604,0,6),(24488,0,7),(23339,0,8),(24459,0,9),(23558,0,10),(23831,0,11),(24991,0,12),(0xc252f,0,43),(0x27b5d5,0,61),(11675,1,1),(23724,1,2),(23509,1,3),(24988,1,4),(23365,1,5),(24747,1,6),(23114,1,7),(25307,1,8),(22853,1,9),(24879,1,10),(25439,1,11),(23047,1,12),(12350,2,2),(23492,2,3),(24475,2,4),(23685,2,5),(24241,2,6),(23120,2,7),(25029,2,8),(22515,2,9),(24696,2,10),(25803,2,11),(22959,2,12),(12014,3,3),(24817,3,4),(23673,3,5),(24706,3,6),(23447,3,7),(24694,3,8),(23584,3,9),(24600,3,10),(24634,3,11),(23978,3,12),(11757,4,4),(24808,4,5),(23639,4,6),(25119,4,7),(23046,4,8),(25384,4,9),(23365,4,10),(22928,4,11),(25391,4,12),(11737,5,5),(24759,5,6),(23231,5,7),(25072,5,8),(23053,5,9),(24908,5,10),(25182,5,11),(23264,5,12),(11904,6,6),(25014,6,7),(23248,6,8),(25353,6,9),(23557,6,10),(22987,6,11),(25180,6,12),(11680,7,7),(25492,7,8),(23363,7,9),(25077,7,10),(24984,7,11),(22855,7,12),(11442,8,8),(25578,8,9),(23221,8,10),(22873,8,11),(25115,8,12),(11791,9,9),(25225,9,10),(24680,9,11),(23025,9,12),(11764,10,10),(23156,10,11),(24906,10,12),(11855,11,11),(25048,11,12),(11975,12,12),(0x10fc8b,12,61),(14130,14,25),(22395,14,34),(0x2fc33,18,22),(26064,18,25),(0xde6b0,18,34),(0x44d72,18,48),(11775,18,55),(0x21f5d,18,57),(27413,18,61),(2289,22,24),(0xbcf4f,22,36),(7401,22,43),(62063,22,47),(0x622a3,22,50),(0x21d20,22,57),(0x1c103,23,25),(29906,23,29),(84521,24,25),(0x117894,24,34),(0x8cf42,24,35),(0x12e24f,24,36),(55648,24,44),(0x3b402,24,47),(78292,25,31),(61063,25,36),(0x4b8a4,25,47),(0x3c694,25,49),(75821,26,47),(0x8ef0d,29,44),(0x108603,29,47),(0x582c7,29,57),(0x33f71,29,61),(0x3374b,31,36),(0x274a8,31,52),(0x26684,31,54),(0x2b63f,32,61),(0xc5103,33,36),(0x3b793,33,47),(12321,33,61),(0x413d4,34,49),(0x19db2,34,50),(53430,35,57),(0x17ed68,36,46),(0x565cc,36,50),(19261,36,55),(0x1d75df,36,56),(0x35d68b,36,60),(0x20838,43,45),(0x1e912,43,51),(0x59e73,43,53),(0xd4961,44,46),(0x31fdb,44,50),(7317,44,55),(0x2cb5f,44,56),(0xa0508,45,50),(0x50548,45,54),(0x80de5,45,57),(0x180d28,46,47),(0x301ff,46,54),(0x56a27,46,61),(0xfc8fe,47,49),(0xdb116,47,50),(0x43ac7,47,54),(0xd89e1,48,61),(0x1b89c,49,61),(0x87bc2,50,61),(0x5f70c,52,54),(0x195ca9,55,57),(0x77219,55,61),(0x1ce6b,56,57),(0x2d383,56,61),(0x418a3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19305,![1,-4,0,1,-3,4,1,-1,-1,0,4,-1,-1]),(585,![8,-40,4,7,-34,39,5,-14,-10,1,35,-13,-6]),(45908,![2,0,0,2,1,0,1,-2,-1,-1,-1,0,4]),(1353,![19,-3,-4,19,11,3,5,-21,-13,-14,-7,5,40]),(54589,![3,-2,-1,3,1,-1,-3,4,-1,-1,1,0,-1]),(492,![11,13,40,-6,-15,7,-18,-8,-3,-27,-5,28,-11]),(0x3dabf,![2,-3,-3,-2,3,-3,3,-3,4,-4,3,3,-3]),(616,![20,-34,-28,-19,32,-29,27,-35,40,-37,29,35,-34])]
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
theorem conclusion : AffineWireTree.Solves t3282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3282

namespace W113Vega13.C00.N3283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c4ec,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,99975,0x120101011001,[.raw 2 0x37ddd7d 10 0x13b02013d0134013106]⟩,⟨2,0x27848,0x110101011002,[.raw 2 0x35ddd7f 6 0x13b02013d02]⟩,⟨2,52355,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b166,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13901370133012b0209012c02]⟩,⟨2,0x34ce0,0x210011000111,[.raw 2 0x3df5fd5 8 0x13c020139020304]⟩,⟨2,20818,0x1201100111000,[.raw 2 0x1f5f57f 8 0x139020304013c02]⟩,⟨2,90731,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3283.length) := [(969,0,0),(1173,0,1),(1140,0,2),(2761,0,3),(2568,0,4),(1637,0,5),(2168,0,6),(1472,0,7),(2556,0,8),(1205,0,9),(1719,0,10),(1648,0,11),(2562,0,12),(1610,1,1),(2280,1,2),(1163,1,3),(1173,1,4),(886,1,5),(693,1,6),(3494,1,7),(1374,1,8),(2672,1,9),(2052,1,10),(1845,1,11),(850,1,12),(1149,2,2),(2166,2,3),(1370,2,4),(2074,2,5),(1101,2,6),(1669,2,7),(1295,2,8),(2919,2,9),(1454,2,10),(1982,2,11),(2084,2,12),(550,3,3),(1757,3,4),(2750,3,5),(2790,3,6),(953,3,7),(1189,3,8),(985,3,9),(2029,3,10),(2069,3,11),(1720,3,12),(1191,4,4),(1815,4,5),(2637,4,6),(1563,4,7),(2249,4,8),(569,4,9),(2032,4,10),(1766,4,11),(2151,4,12),(1530,5,5),(1824,5,6),(326,5,7),(1440,5,8),(2279,5,9),(1437,5,10),(2000,5,11),(2885,5,12),(1032,6,6),(1399,6,7),(2451,6,8),(980,6,9),(2077,6,10),(1664,6,11),(2561,6,12),(1835,7,7),(2363,7,8),(2450,7,9),(1898,7,10),(1462,7,11),(246,7,12),(1279,8,8),(753,8,9),(2454,8,10),(1553,8,11),(1070,8,12),(1567,9,9),(1879,9,10),(1993,9,11),(955,9,12),(838,10,10),(1681,10,11),(1715,10,12),(1026,11,11),(2335,11,12),(1454,12,12),(44156,14,25),(16373,14,35),(0x7ef49,14,36),(83976,14,52),(0x18da5,18,35),(0x203b5,18,48),(0x1cd4d,18,52),(889,18,57),(1005,22,24),(2897,22,39),(0x6a6c3,22,43),(70039,22,50),(0x33e8c,22,57),(22938,23,25),(0x34981,23,29),(98990,23,35),(0x1d454,23,52),(0x4c91c,24,34),(0x14819a,24,35),(0xdacd1,24,36),(38842,24,45),(0xc6922,24,47),(11653,25,31),(0x1d800,25,45),(0x2e00e,25,59),(0xb98a4,25,61),(19881,29,39),(0x32db7,29,44),(0x476ee,29,47),(70927,29,55),(0x58bec,29,57),(0x26c27,31,36),(0x72dcd,31,52),(0x4a7de,34,55),(0x5cf3b,36,43),(0x158cc1,36,46),(0x153758,36,50),(0x6a494,36,53),(0x1d3f8b,36,55),(0x18a121,36,56),(0x1e115a,36,58),(0x17b2f0,36,59),(0x16bc79,36,60),(0x4f90e,43,57),(0xd9145,43,59),(0x45f64,44,45),(0xe9141,44,46),(0x5dfdf,44,48),(0x1e955,44,49),(0x37ebe,44,50),(0xd9ae0,44,61),(0x4525f,45,50),(0xf1dd6,45,54),(0x2f52e,45,57),(0x42011,45,60),(33339,46,47),(0x56d62,46,57),(0x53363,47,47),(0x78de5,47,48),(0x1c466d,47,49),(0xa8337,47,50),(0x302b3,47,54),(0x40df0,50,59),(0x2248b,50,61),(0x371fd,52,61),(0x566b4,54,56),(0x18d9e1,54,59),(0x1f76ed,54,61),(0x16a029,55,57),(0xd3061,55,59),(0x658a3,57,59),(0x1c78d,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80296,![0,4,-1,0,3,-4,0,1,1,-1,-3,0,1]),(337,![3,-3,4,5,9,10,8,-35,-15,-9,-14,17,40]),(520,![32,-24,-28,39,10,-16,25,32,-7,-33,27,-40,34]),(7123,![0,2,-1,-4,-2,0,4,-1,3,1,0,-2,2]),(1129,![10,-40,2,31,4,34,10,-35,-12,-11,2,1,21]),(8,![21,-11,15,-40,-7,15,15,2,-20,-21,16,6,-27]),(497,![5,-23,-1,24,-2,-6,-36,40,-14,-14,32,-12,-6]),(37958,![1,2,0,1,3,0,-1,-2,-2,-2,-4,4,0]),(510,![4,22,-6,8,4,-35,-15,40,-7,-13,11,-3,-12]),(1509,![24,14,11,-40,-20,9,21,5,-10,-16,6,1,-14]),(168,![23,-23,-26,2,28,-11,26,-6,29,-40,8,-6,5])]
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
theorem conclusion : AffineWireTree.Solves t3283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3283

namespace W113Vega13.C00.N3284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5cd9f0e6dd744592942b2d8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0138013606012c02]⟩,⟨2,0x265cb53ea08d3230e850ee94,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a3c053b0536053305320531142c04190212040e1915]⟩,⟨2,0x1175947fccfd8b63ed924aa4,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3c0a3b0f3205310a2d142c0a230a190616021502121e17]⟩,⟨2,0x1d53a3968aa022b63567c74c,0x1002100111000,[.raw 2 0x1fdf57f 10 0x13c0201380136012c06]⟩,⟨2,0xc7de172d6a04176c0818b5c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13c020532052b041f021d0219020e0a0d]⟩,⟨2,0x249f9630fd3bd8a38030d8f4,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013b02]⟩,⟨2,0x17e5996d38418774c65abe9c,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x6afa6535f6554fc8848ab18,0x110211000111,[.raw 2 0x35f5fd5 17 0x532052b041f021d0219020e0a0d013c02]⟩,⟨2,0x88bc5d1978b67ff659c43f0,0x112011000111,[.raw 2 0x35f5fd5 10 0x1380136012c06013c02]⟩,⟨2,0x50aceebe7ac8312050e17b4,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3284.length) := [(0xda7f7ec5e3787fcb00010b8,13,25),(0xdb34b93c61bfd33500758c,13,54),(0x17cfad58fb6ffdc7aeaf4c8c,14,44),(0x2977327102e36d8d06141b14,14,54),(0x1cf44373059d2fbe734a3f0,15,43),(0x1a11c56d6a3f0af0ea4f142c,16,52),(0x912081e0eb3f469aeb947d0,16,55),(0x1b40be114d4817addfcebe1c,17,54),(0x252f9cf327384dcd3bbc3c8,18,25),(0x35f0628ea6aeb6a125a9b750,18,46),(0xfa47de7801378781b012850,18,54),(0x46718c623535222b434e88c8,18,55),(0xc7f9b77079fbf9cc330ed40,20,25),(0x18c697272a202c7e5248328c,20,45),(0x113d3283341cbb3b2b39067c,20,47),(0x12c2ddd7523b7f7ce44b2a50,20,60),(0x3f5b7e4468a5fa570ff5e8b8,21,35),(0x6cfa3e15d439873d694bd38,22,35),(0x244955c1810c0ce278ddf0f8,22,50),(0x150a948f9db5d1db68b7d3cc,22,55),(0x1461063d9c36b3ac65d55dd0,23,25),(0x70955361bd720a3425abb668,23,35),(0x1c3e4a66c5ff74f410e07438,23,52),(0x8cef6529f8cb252f9a55514,23,54),(0x1d61a41c73865c84b526f9d8,24,25),(0x56ef1d832ce76ae06e221a14,24,34),(0x1147c4ddc81caabe1637703dc,24,36),(0x825fd0ff3decac2be79f4f60,24,44),(0x31211e7ee83f707dceae9024,24,45),(0xe3fdffeeefb1bb343ae2df0,24,47),(0xf0da43a39a9f429d47e0fba,24,54),(0x97b90a82f8da7b80af7be9c4,24,60),(0x8abfb82770ec513127ca068,25,26),(0x30d37ff723e9e55ad24a1938,25,29),(0x280acb28cb78b270c1624c5c,25,31),(0x5da0bd1680f5b0bf61df36,25,39),(0x2097a5099288e378a178ae6,25,40),(0xcc9f356ad2a77cd91a7ca00,25,53),(0x37eebc9d8cfab36ee1d61a08,26,43),(0x2bfc062572e7aa12040ccd08,26,47),(0x5c67c374183bfb2c93441d34,26,54),(0xcdb43f3dbdaff47d44cc3e4,27,43),(0x171f292b5749fb23bdddcdd8,28,43),(0xb5a7032d3fbefd6c0126e98,28,50),(0x53059b30b7c16d6296d166c8,29,44),(0x442cf721cd5019ed2a8c8b0,29,45),(0x97ca3dc689d9e22b876046f4,29,47),(0x241910ad5a1ad84e250ecb10,29,57),(0x2b09b1504cce2b2179777f60,30,43),(0x141e199a3a81781cc21613ce,31,46),(0x5f6850771a97657b771ae7f0,31,50),(0xe97ad801c753a75b3f79f18,31,52),(0x130cde13a0e8f35aed62a238,32,36),(0x1384fd610e1a73fb80e47a050,33,36),(0xe96971eea134b26129019e8,33,44),(0x278774617093602a127621c,35,38),(0x63836768b2839469e87a0c,35,40),(0xa0eba7f512977f0e96d9220c,35,46),(0x7c04e471833949c38fd18,35,55),(0x9a8e1547e35e4af073a5e51c,35,56),(0x49115d6b8872ab114b36ee0,36,38),(0x979257e5a4ce390e15fca8,38,43),(0x2fa933b73bcffd07ab85f14,38,60),(0x18ea4c2df7791234d074a4f,39,45),(0x8c03b1e38103d90a3e4adf,39,49),(0x2f2a5d3a4b8f7498c2fd2af,39,54),(0x388e3e54b67915a0990fe87,40,46),(0x182e539cdb6b6972f15080c,40,55),(0x2ebf27af231c487f18c1e9c,42,43),(0x13483bfef08535b9d418e6e,42,52),(0x18a7bba418fa8e6dfb59c9c,42,56),(0x32ef2202e260e33d87a6338,42,58),(0x55f65e3ab237bd5f9f9c7a80,43,43),(0xc1ad2e2cad6c5867006aee4e,44,46),(0x43c419379b399e028e376a0c,44,49),(0x17641a99789ae742fb03e9a0,47,52),(0x29900b9f0d8b70cb4bdd5016,50,52),(0x486db9ef2661b22b8a4dc200,50,56),(0x2d154c917a94bf6de07b8e90,54,54),(0x14f8df9233a59e32ad683de2,55,60),(0x13dfed4346759ec3c876a38d2,59,59),(0x49ed4a1d3eaff0de847f7124,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3284

namespace W113Vega13.C00.N3286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x461eb,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13b02053c0f350534052b502428230221021f0e1c02193215]⟩,⟨2,80022,0x1001010100210,[.raw 2 0x1f777f7 25 0x13b020a3c053a05380a370a35142e0220041f021d02172815]⟩,⟨2,0x2730a,0x110101011201,[.raw 2 0x35ddd7d 25 0xa3c053a05380a370a35142e0220041f021d02172815013b02]⟩,⟨2,0x30fb7,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13901370133012b0209012c02]⟩,⟨2,0x1c7d5,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩,⟨2,11863,0x1201100111000,[.raw 2 0x1f5f57f 8 0x139020304013c02]⟩,⟨2,0x22ed0,0x210011000111,[.raw 2 0x3df5fd5 8 0x13c020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3286.length) := [(3810,0,0),(7256,0,1),(6098,0,2),(7509,0,3),(7716,0,4),(6378,0,5),(7514,0,6),(7318,0,7),(7389,0,8),(7545,0,9),(6913,0,10),(7481,0,11),(6471,0,12),(48129,0,40),(0x1f7435,0,54),(3502,1,1),(7620,1,2),(6698,1,3),(5274,1,4),(7971,1,5),(7540,1,6),(8288,1,7),(6426,1,8),(6847,1,9),(7731,1,10),(6457,1,11),(7703,1,12),(3912,2,2),(6700,2,3),(6792,2,4),(7474,2,5),(6447,2,6),(6865,2,7),(7114,2,8),(7237,2,9),(6699,2,10),(6745,2,11),(8150,2,12),(4120,3,3),(8366,3,4),(6838,3,5),(6802,3,6),(6328,3,7),(7441,3,8),(7271,3,9),(6270,3,10),(7739,3,11),(6678,3,12),(0xd32b1,3,14),(0x1b993,3,18),(0x1399a4,3,24),(0x30ac52,3,50),(0x34656,3,53),(0x36358,3,55),(12834,3,57),(0x55ba8,3,58),(4242,4,4),(7807,4,5),(6867,4,6),(5407,4,7),(7406,4,8),(7244,4,9),(6540,4,10),(8273,4,11),(6012,4,12),(3486,5,5),(6081,5,6),(6545,5,7),(7294,5,8),(7240,5,9),(6069,5,10),(6861,5,11),(8474,5,12),(4127,6,6),(7989,6,7),(7192,6,8),(6954,6,9),(8209,6,10),(7051,6,11),(5982,6,12),(4578,7,7),(6666,7,8),(7177,7,9),(7967,7,10),(6305,7,11),(7265,7,12),(3574,8,8),(6936,8,9),(7300,8,10),(7419,8,11),(6537,8,12),(3420,9,9),(7028,9,10),(7051,9,11),(7290,9,12),(4324,10,10),(6970,10,11),(5734,10,12),(3860,11,11),(6230,11,12),(5061,12,12),(53071,14,25),(19979,14,29),(0x9d687,14,36),(0x2cbcc,14,52),(47225,18,29),(0x452b1,18,52),(71577,18,53),(0x57ea1,18,55),(97245,22,24),(3554,22,49),(0x19f74,22,54),(0x3c8bb,22,57),(59941,22,58),(0x4e2c7,23,29),(0x654f3,23,35),(0x1f520,23,52),(5308,24,29),(0x123986,24,35),(0x1b7afd,24,36),(0x3b9ad,24,52),(0x1dc34,25,46),(40841,25,50),(47921,25,53),(3215,29,31),(4204,29,40),(36280,29,43),(0x579d0,29,44),(0x39e69,29,54),(3537,29,58),(0x38f58,31,52),(0xa2d53,34,55),(0x8b496,35,45),(0x15ea89,35,46),(0x38720,35,50),(0x4a157,35,53),(12726,35,58),(0x24da3f,36,43),(0x18d755,36,46),(0x111b75,36,50),(0x807c4,36,53),(0x256ea0,36,55),(0x2e7dc4,36,56),(0x18f715,36,58),(0x206274,36,59),(0x1dbde0,36,60),(0x1bde5,43,45),(0xf61c0,43,53),(0x4866d,44,45),(0x145f2e,44,46),(0x3bf04,44,55),(0x791db,44,56),(0x733ca,45,46),(0x1e8db,45,51),(0x5f879,45,54),(67854,45,57),(0x77662,45,59),(64149,45,60),(50692,46,52),(0x3d4e7,46,57),(0x4185b,50,52),(0xdcd40,53,55),(0x2d168,54,56),(0x38dc8,54,59),(0x47303,55,57),(0x56598,56,57),(0x113448,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(922,![4,-40,10,-1,-24,39,9,-14,-8,1,14,9,-14]),(1286,![2,-40,7,-9,14,33,-10,-40,-2,2,-1,14,-5]),(2643,![40,-18,-1,7,3,1,12,14,-16,-24,13,-5,-3]),(1226,![16,4,-4,15,11,8,-20,4,-8,5,-37,-5,40]),(11873,![1,4,2,0,3,-4,-2,1,-2,-3,-2,0,1]),(873,![29,8,-17,-15,-20,-17,30,40,-12,-7,29,-10,-15]),(890,![26,-23,-21,28,36,-15,10,-15,8,-3,0,22,-40]),(901,![22,-16,2,8,5,14,35,-18,-7,-28,-3,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t3286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3286

namespace W113Vega13.C00.N3287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4c6f02a8d3cef6af905a5db8,0x1002100111100,[.raw 2 0x1fdf55f 27 0x193c0f3b053a053805370a2e0221021802160211020e2317012c02]⟩,⟨2,0x1c537d11f81466bfe514b7a90,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13002012c02]⟩,⟨2,0xad046f050c3b1b440072ff3ca,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02023c023b0136032e022c0224022202190411]⟩,⟨2,0x69faae7c50276bebf4fb22fae,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3c05350532052d0f2c14240a230419021604151415]⟩,⟨2,0x80852f06f97312a9732ae19ae,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a3c05360535053305320531192c0a2404190212040e1e17]⟩,⟨2,0x1d2c0bd4c033a69d2fa03d746,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13c02053b053805340a2c052b0221021f060e1411]⟩,⟨2,0x564629275d79b4b85c3ef2c14,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13c020532052b041f021d0219020e0a0d]⟩,⟨2,0x5734c0daf2438963285944246,0x110101011200,[.raw 2 0x35ddd7f 8 0x13a02013b020004]⟩,⟨2,0x2e6665b44a7188c0a4b3c85d0,0x110101021100,[.raw 2 0x35ddf5f 21 0x13a02023c023b0136032e022c0224022202190411]⟩,⟨2,0x7904bf1b900a742ffc11eeb5a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13b0214350534052e052c052b6e243c2302210220041f121c04194619]⟩,⟨2,0x22568297eae3f509f0d234676,0x110210000111,[.raw 2 0x35f7fd5 14 0x13b012e012c022408013c020604]⟩,⟨2,0x117e96d79f038635a22e5e58c,0x1002010100110,[.raw 2 0x1ff77d7 25 0x13b02143c0a3a05380a350a2e142c041f021d021c02172315]⟩,⟨2,0x1f9fb95368d19adc59407bd78,0x110211000111,[.raw 2 0x35f5fd5 17 0x532052b041f021d0219020e0a0d013c02]⟩,⟨2,0x6acbea68a289ea945e43a25e0,0x1001100211000,[.raw 2 0x1f5fd7f 33 0x13c02053b053841320f310f2e4b2c412b012a01dc231421201f1e190a0e018c1b]⟩,⟨2,0x1b22b30149ad472828448d0c0,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13b020004013c013a012c022402230a]⟩,⟨2,0x7188b5aff266c840e6ecf8ce8,0x1001010110021,[.raw 2 0x1f775fd 21 0x23c023b0136032e022c0224022202190411012d02]⟩,⟨2,0x4f4d389c70e77e75b280fa64a,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩,⟨2,0x10d418760eec11722ff84fba0,0x1101110201,[.raw 2 0x3f5d5fd 6 0x13802013602]⟩,⟨2,0xb3d0186d656351663e022494,0x1001010120011,[.raw 2 0x1f777f5 21 0x23c023b0136032e022c0224022202190411013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3287.length) := [(0x8d45654fe45a0f55501845b0,13,29),(0x3a58da510d7dabbeeec77d894,14,29),(0xd7b7c6b2d442f3b08868983e,14,53),(0xddafd5006918b419079f62422,14,54),(0x74fce2715a46fa40a39949b5e,14,57),(0xadadb1feefc8a0ed58a3897c,15,43),(0x1a38f8e78836ad96ea5fca6b0,16,24),(0x16f748e412366dc6e5bba3b66,16,46),(0x1c9f0f1b07e0db6d8f3bdcf00,17,49),(0x282a5eb16cec4df6ff410bebe,17,57),(0xf32d8a1eb05bd842d2b173fda,18,46),(0xa9617653f27cd08ec6331e4e,20,54),(0x483f028d682d64d6eaf3162da,21,50),(0x8f40db72238a10e5138f02fc6,22,50),(0x2bc08ed38f0d69eebe00a28a8,23,36),(0xa5ef958fa6526a40363a773ac,23,50),(0x6e8a672df12f4eff52b3a080,24,30),(0x2a6a1061f7efefc41b91d817e8,24,35),(0x75bdfa3fc5478e38b8d4c32de,24,45),(0x9b02084310cc7e6d5d5eaf314,25,25),(0x805d59ede72e923e529b14a0,25,40),(0x15e700c0c2ff8e8a756d31734,25,41),(0x6e8b0e40a1f2f899b075ec992,25,52),(0x3163a799120fb108e6b858228,25,60),(0x1917cc3f795b5a8dfc5006f8d8,26,34),(0xb9cfbb8bcdd24aae1a6d849c6,26,46),(0x27488c7b2588fb68638248be2,26,50),(0xd64414f026509d575e56f83d2,26,51),(0xe421aa245d79169b4140369c8,26,54),(0xaef8ec92b1b174c329fb1ae9a,26,57),(0xb1453e35220ce829d065ac388,27,44),(0x22bb40b68a8c21901ef5031cc,28,43),(0x23bd0ea69e44063f8c75a71f6,28,46),(0x10371eb54b0dbe7e59f374d08,28,50),(0x426f55bca114a637df8f83160,29,31),(0x193e744e27ad24bd98ae15a64,29,44),(0x1587f4f77ad2b6dca9bb014602,30,46),(0xd03ed2b93bcc0260d3abdd5e0,31,31),(0x1c64c76d025739e7df2f8a3470,31,50),(0x272f88dab0572ced63973af62,32,43),(0x66f2f7aa19b3c4debf23672c4,32,50),(0x4ad762f3bd5ab35d0260c202,32,56),(0x4b4b3de5d6aba2956aacb6270,33,36),(0x7ef9b9fd185e33b8cbc526b46,33,57),(0x62989c8bddd4c9226872595b8,35,38),(0x2f5bf76d553b9b3f5548b61c,35,40),(0x1cf7f7dd81d7572e5d417a346,35,42),(0x7f1065c7522a9585e70fa0e26,36,38),(0x17b3674fddba9cd2d283bf88e,36,39),(0x2cc60eda19cc2b0435cc4c9ad,38,44),(0x1c1170b7c35b7a84d82410b16,38,45),(0x6033b7117735073cde3d20e1c,38,60),(0x6639b0e8837ad525b415003e,39,49),(0x2417aca3de32d963af3d210,39,50),(0x184c921df19158405157e121f,40,46),(0x3b51693dd3011ad60a6b942f,40,52),(0x11e81106bb2264d4422fe8712,40,53),(0x5a69d73179aadbb979d07b06,40,55),(0xb46b5bd3ad92270456569f17,40,56),(0x2abf6d78f34fed738e3b6afec,40,58),(0x136357ce1146e237c6f52e6f6,41,43),(0x8dca8cba03684843aa9348a6,41,44),(0x24bd106e5246c55ce3130972,41,52),(0x1376a377881e8923fe721969b,41,56),(0x1f82dbe7dc81c639d907f1ca7,41,58),(0xca7bd5a1fcacf37d03c9f293,42,43),(0x1cfddd566d1dfe4738781ab0d,42,52),(0x2481920d0756b75c518445d1d,42,59),(0x1e1bea92878761d56f224ac1dd,43,43),(0x11cb3850ac3c4d888e8089b3d5,45,49),(0x6925e88da9062403a86490b99,50,56),(0xcbd5442f03dd3e6f09b6ac6b7,52,52),(0x8883f391911464edaca024983,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3287

namespace W113Vega13.C00.N3288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x345d975f732a26045d02,0x1001010110021,[.raw 2 0x1f775fd 32 0x4b3a05391e360a340a3205301e2e142b161d0c1a2a190618080f01871b012d02]⟩,⟨2,0xf54002cb5901630406ac,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13901370133012b0209012c02]⟩,⟨2,0x1b060f62f1aaf6ad26fce,0x110101001120,[.raw 2 0x35ddf5f 32 0x12d024b3a05391e360a340a3205301e2e142b161d0c1a2a190618080f01871b]⟩,⟨2,0x8acedd4d47df63d92826,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b025f3a143523341e3214314b2d052c03280a230e21041d1a19201501911b]⟩,⟨2,0x485c1ee6fa341c3f9f4a,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b0201963a19364b3564317d2c03280227141f0a171e0e320d039017]⟩,⟨2,0x28e77caa1eb01fe29bfc,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013a02]⟩,⟨2,0x169382640dde1a327a58,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0xad0b8e5916be68620876,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0xe656368bd5ef98141614,0x1211011000011,[.raw 2 0x1d75ff5 29 0x1963a19364b3564317d2c03280227141f0a171e0e320d039017012b02]⟩,⟨2,0x2db3139300cbecc4c206,0x1110010001120,[.raw 2 0x15f7f5f 27 0x136021e3a0f380a370a34142d0a2b0a2402210a1d061902172317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3288.length) := [(0x155a8e21f67d0a6b4a458,13,36),(0x19f0199619773d74020ca,13,53),(0x132d0ed3735105ad96c14,13,54),(0x1d03eab3cd68725555e8,14,18),(0x127efb2e2098a82db560,14,23),(0x58387c9b8167353211f0,14,29),(0xe7856c0ee26e8ab6dd34,14,45),(0x83c4a6e1ffde559e5c46,14,53),(0x559fa38c6cfa477ac992,14,57),(0x71955aa7ff48275ef74e6,14,58),(0xde78c7d82f4cd9394b74,16,46),(0x5713de339f08bdc28206,16,52),(0x134a2de050ae8931f6318,18,46),(0x29286b834eee64d44b8,18,55),(0x8764b2a4da0595ea73fc,20,46),(0x331c39f175948377e568,20,50),(0x123845e62ec8e786eb1dc,21,50),(0x3e99d9513c006a248e30,22,45),(0x132e4ede609a90a631a1a,22,46),(0x2afd2e9bbedd2092b41e,22,54),(0x114ea2ca4cdc9a9108652,23,44),(0x26fe042b56a9aa050b3f2,23,45),(0x49d167821226a7340866,23,50),(0x155d8e6fcf6ba381a979c,24,27),(0x9c607539c81c5bd8a360,24,31),(0x116b7a016c0bec162e74,24,39),(0x49d7fcb9d5202c63740,24,40),(0xb1c696e6e6c783af1a7c,24,44),(0x13494ce2413b85eac004e,24,45),(0x113644b0b7249f5edd93a,24,50),(0x455d0d22671171c74286e,24,53),(0x3a732997d496f50ae2764,24,58),(0xf71b82fd2ea73fc2fc10,25,25),(0x13004b810a0256c35e9d8,25,29),(0x27cbbe5e4599ef69362c0,25,50),(0x18d0d4f1ce081c9972c2c,25,52),(0x373353fa0c5f2ec6a5e6,25,54),(0x1b52a124e357835bbb33a,25,57),(0xe291fcffbdc271e8ff68,25,58),(0x281b3463bb8c17924ac0,26,46),(0x27c53126ed3d899e1fe4,26,50),(0x128404f32a8d2df2dfbf4,26,54),(0x3d25026cb59bf0cda7630,26,58),(0x8c0cbcd2368d721f1a36,27,44),(0xa647540597704606ebfa,27,46),(0x5103f4cf65a8501e392c,28,55),(0x9242cdce5fa5f8728de0,29,31),(0x3f7a3b7fdcd9e9b06b60,29,32),(0x2142d66c0b5178475902,29,43),(0x3185485f07558a6d55ea8,29,44),(0x726d9eb9d21607294046,30,50),(0x43500771c75729352f56,30,52),(0x17c82bd19d874da4f7aaa,31,44),(0x1c165af47cac879dea360,31,45),(0x1b018502c072afff08e0e,31,46),(0x19cc0a3dc148f7eb5a92c,31,50),(0xf73ddc099355a7bf694e,31,53),(0x99536347cc73db97c134,32,57),(0x122e50de7516a786244fe,32,58),(0xe202bce6555f41bb8964,33,53),(0x7201f7733ba12955d932,39,45),(0x329a1482cb50679c6c42,39,46),(0x30ab12e77eab223ebd5,39,55),(0x15ce0f9ef965ed97ca32,40,52),(0x257fa0a4756c10f9219f,40,55),(0xaccbe8b85cdeba51490,40,56),(0x7f2baab8d7b1c0c2fee,41,52),(0xf3ae055a2ede9d89a5b,42,45),(0x3f0448c29273f0a18a7aa,43,43),(0x453cf9e5ec94f662bd6f0,43,48),(0x130eee46313a68d0ca5c6,43,57),(0x21bab91a12814a88a6a52,45,56),(0xb5c3a46637b087faedff,46,46),(0x30994d43ee3ea5f4b2a3,48,48),(0x420481ea587dc3242d0ad,48,55),(0x1cc12fd997953c53b6d2,49,53),(0x18a664c23b927eb8fc982,50,52),(0xe624e5ddf41427dc090c,52,52),(0xd64885eb0585a57d365e,54,54),(0x4b2410e6a8a14bc3be09,54,58),(0x34bd6332daaee56cf0128,55,57),(0x7233b3ed607b1b70ec9d3,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3288

namespace W113Vega13.C00.N3291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1b5bc28d94fabec423b43aa,0x210010000111,[.raw 2 0x3df7fd5 17 0x13a020a3b053605340219021806120a0d]⟩,⟨2,0x2a50ae27ad6d4bd6b19aca6,0x210101000110,[.raw 2 0x3dddfd7 17 0x13b020a3a053605340219021806120a0d]⟩,⟨2,0xe0b9de691f9f9d69dcc4ba,0x110020000111,[.raw 2 0x35fffd5 19 0x13a020a3b0536053402190218041702120a0f]⟩,⟨2,0x59c3f1c2588b21be24d890,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩,⟨2,0x4fca2381d9123fd738031c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3f5847abdc547586db0fbc,0x100100121100,[.raw 2 0x37df75f 19 0x12b020539053605350532041d041902180a0f]⟩,⟨2,0x476468f942a0b2c91f512c,0x1101110201,[.raw 2 0x3f5d5fd 6 0x13802013602]⟩,⟨2,0x3ed7c4fd688c70de8e4352,0x110100021101,[.raw 2 0x35dff5d 17 0x12e020a3b053605340619021802120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3291.length) := [(0x429306a41a028445d2880c,0,40),(0x397fac71ddcb94fddc77c,13,22),(0x18bcea77c94e85745882220,14,29),(0x69733cd593d07e9f21c340,14,34),(0x7643792a74128c2b886ca6,14,47),(0x66b28e84b0b453f8534c78,16,35),(0x65fc342cf6e368b850c116,16,46),(0xd8ec8290e8b34ed4872baa,16,53),(0x1ed0df1c45e629f1760631c,16,58),(0x27483bd99f6e06f20f428ac,17,34),(0x1a8c956f936a803750d1aa4,17,47),(0xf23810e24e1a7848e8c398,17,48),(0xdaf40d11a2393c61cc2a38,18,18),(0x3f2bbedc83409d51dcfcb8,18,22),(0x71f65f726ae699fd534030,18,25),(0xa5f7088739376409bdadd4,18,29),(0x1787586892f479155a7ab46,18,48),(0x14c843d563893c7d4887098,18,53),(0x2310dac6eda861daa439e30,19,35),(0xf67e7d824eb3d6820137d8,19,53),(0x16ebcb1a11d583896643408,20,53),(0xf728db2daef107dafef06e,20,56),(0xe27b5f710ad22c6f199766,20,58),(0xb07a9159e0f08aabd1ed68,21,29),(0x6ee04fb426bd4543e09a678,21,36),(0x384feb4be3c6278bc53660a,21,47),(0x246869f1541e49c89b797e0,21,52),(0x2ee7109f465b4693bb5cc4a,21,54),(0x19af8604478c9d5fc357e8,22,24),(0x1274d36174916fe7c0f09b8,22,25),(0xeded3bad8ce6c11a2486,22,40),(0x1721fa137f9cc89d57b032c,22,43),(0xc8c958036e4761f65aa6c6,22,44),(0x38780bf487a4fd90a290fc,22,54),(0x1ecc53ae76bb33e8ae7514,23,23),(0x31490bf1b782ae0a219d40,23,25),(0x63881c88506883b5eefc28,23,52),(0x18d8a129c8303a82bfc2b74,23,57),(0x4ac1601e7d6b3313bc9aa8,24,24),(0x1cfffb65c40c711656760da,24,46),(0x2feb9813ea921d2b4de9136,24,50),(0x1e7d186d6254159ee39d84,24,57),(0x10a22f21ef1dee6a6c85784,25,25),(0xe0c849a3ef806de4759974,25,29),(0x4876912e76cf2b960a9708c,25,36),(0x65bf3f233384f27e0fbefe,25,52),(0xd25bf9ad470b1c4535ac8,26,26),(0x14380e089467727b3d223d8,26,29),(0x275fa97fbddead888e4bcec,26,34),(0xefed3c393cbf260e6b9bc,26,43),(0x24a4727f88d0f729008bf80,26,52),(0x1ff3d77bcf23ba23a271172,26,54),(0xe9ad5f762a0dd5dc768282,26,58),(0x6391fdb475b78ed62db344,27,34),(0x1a99e113ccd9a25146fd0,27,52),(0x9bcb714d9e59b68c712206,27,58),(0x1a8375f3a09cd4bd9cd430,28,29),(0x18e9a8d843589ea9e2297bc,29,32),(0xd3c28bfe34a4ae062966c,29,38),(0x35a52bd6173832ad1602dc,29,40),(0x16330497b63737a4a7610c0,29,56),(0x1116f768155f3ea2ecb1886,30,48),(0x33149d967a5f7098ddf80c,30,52),(0x76c6e2dc644f494481962c,31,52),(0x2ed2410cce1cc88308b9720,32,34),(0x1a04ca481d322cdd8e922c,32,43),(0x775aac370f13c9fcca6496,32,47),(0x1e288ff7b9ca591daf05c8,33,34),(0xea65f51fae820ef07f8efc,33,43),(0x782e809ead3575b628f346,33,48),(0x1cb11a6cd75cbb0fd629822,33,52),(0x2f2d0c50774933a6c25b55c,33,54),(0x351f4f71ae6ef7ed30411c,34,38),(0x27b66a228d3820c95c5f20,34,42),(0x14ae2e637f13664949efad0,36,56),(0x211b09452f213cb50a9e2b,38,47),(0x166a65e36f49290b505517,39,48),(0x6417e76ac1a98f97a1a2bf,40,50),(0x73069058eccf741ea09685,40,57),(0x3bf6ab83ee3960c1f860e6,41,46),(0x1cc2740fe9b4e5cb473116,41,57),(0x22f357cfd086468847a,52,56),(0x2a0c971783a707263ac509,52,57),(0x3a44288e3a4fad3dd6bb3cf,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3291

namespace W113Vega13.C00.N3292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x52ee85505beb6141fa4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x4093876f1ca8aee5bee,0x110010000211,[.raw 2 0x35f7ff5 8 0x13a020137020904]⟩,⟨2,0x10825d40df46d0ef1a6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x300927d2e03e099cb2,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3292.length) := [(0xb9367c13be2c199226,14,29),(0x5b73b977791a1433110,14,34),(0x5f4630c44cb32f9cbc0,14,36),(0xd0b60ab46b5e5b1854,14,45),(0xcd05760abdfc5b3084,14,47),(0x2fa0d1133a26f4d6d6c,16,35),(0x1278a9143e56395c286,17,29),(0xa918b3074712f672200,17,47),(0x12e42d887644a09ba48,18,18),(0x54f01a45498d458ea92,18,46),(0x539a71f1399afc1db10,18,50),(0x60fed3a44894a49f02,18,53),(0x8083781106b5d077a28,19,35),(0x2201a53a5416327a9b4,20,52),(0x43c729380ed765ab06a,20,53),(0x1afd369c6d106f5b392,21,29),(0x2aa6aa015f8d4bbc98,21,34),(0x39ca11e0b8561b39560,21,36),(0x3022c2ea1399de3a846,21,52),(0x149d428a98fb640a60,22,25),(0x1bf61d99a1186f778a2,22,50),(0x1b2d5124a9f64650d4e,22,52),(0x1da40a11924c2159f4c,22,54),(0xde01cb19fa7da21691a,22,58),(0x76acb75fdd138b22694,23,50),(0x185ea2978f958511b6,23,52),(0x25548184c0595c7ad14,24,47),(0x92ba686ceeace2aa1ae,24,50),(0x1553d6a96f5ead7c290,24,52),(0x22b3e252800c5b02768,24,53),(0x1117a6280752103a88,25,25),(0x23318fbe4e10704058,25,29),(0x4d6545050507236cf44,25,35),(0xacc7b0912c196d467c6,25,45),(0xd7b794e90fdc0d0844c,25,49),(0x4fc47dd460d797f4d72,25,52),(0x1a30c87cd51212c376a,25,57),(0x1d86d5b31ff1dd86d5a,26,29),(0x2d1ea417d406987dc6,26,50),(0x18b49bdd5cb2e7f4,27,29),(0xb89e6371ee711be37e,28,29),(0x15ad474ca4fadb905b6,29,31),(0xd51eeae4396beb313e,29,32),(0x218434c6bcfcf7b50f2,29,33),(0x67d9f26f43fd24b733,29,38),(0xc287c74757fcbfcce,29,42),(0x11abc847e063060fe35,29,56),(0x4458fdac20b2887ac7c,32,34),(0x2c419e14c6933eed310,32,36),(0x7e3fdb8a61f13c358be,32,45),(0xd52face0b31b1d6a30,32,49),(0xdb0c5a0ca811ec60762,34,56),(0x545161b7c1149d9bfe6,34,58),(0x3493fb81e4109236c96,35,49),(0xb378167753fda52318,36,53),(0x7ba123c968dcb954746,36,56),(0x14ed63b490fedd37c9f4,36,57),(0x9ab25d4d849dcbb443e,36,58),(0x12936235b409a7b0cf,38,45),(0x1161b061f1b7b331993,39,45),(0x80e87d9ea18a607271,39,48),(0x59a1f8f845c950428,39,49),(0x68bc447645356d351c,39,57),(0x193f68d06f27bfd0ab,40,50),(0x4adc99470337dfadad,40,53),(0x28fc9d0cac9d17463e,41,48),(0x61123a35a6748e031b,43,46),(0xfff48fdcbcba824aa96,43,48),(0x1711c6a5a8ef1f01cd8,44,45),(0xf503298ea63b9661674,45,49),(0x16ed8976c74cac000f9,45,58),(0x74e55d368f82fc5f3a5,46,54),(0x10e29ea3541bd2d3feb,46,58),(0x2b5f040a65aa8c2b7a2,47,47),(0x1a5e6a92b9b5578b96b,47,49),(0xa75cc0f93368f3ab2d1,48,54),(0x9084ef4111fc5f1ffeb,48,58),(0x100c46e25548e4de5149,49,49),(0x1f75bd304276ec5e7ae,49,54),(0x3f5167fb671e6d4c333,50,56),(0x10848fa38599f2471164,52,55),(0x3b0f6ec2ab41c8e633,52,57),(0x4f990320a2432b09c0a,53,54),(0x4c460eea4be69acf901,53,59),(0xb680f24f69d6337669b,54,56),(0x2b32fd0e32d61f8a8a9,54,57),(0x45478871d83dbb62fae,54,58),(0xf1e96c15dd4f39800c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3292

namespace W113Vega13.C00.N3294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xb6a381cbf309431c0,0x1010010002111,[.raw 2 0x1df7fd5 10 0x13b02013a012c012b06]⟩,⟨2,0x9b7267f4ae2bb6970,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b012c012b06013a02]⟩,⟨2,0x42071728fe719a070,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7a0e2e48c0f7d2230,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5390536053505320a2b1424041906181411012c02]⟩,⟨2,0x1444d41add4ff91f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x951c43dce176e238,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b0201c83b01e13a19397d3201c82c062a022802276424039023461d46191e1603a91b]⟩,⟨2,0x5dc857e55e12354d8,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a3b053a0539053705340532061d04190218020e060d1917]⟩,⟨2,0x2db8f00fe5c2908b0,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3294.length) := [(0xb9dd3d2a782ac9bc0,14,34),(0x44c88138d8b0b86a0,14,44),(0x29cc202bb0ce601718,14,45),(0x1bb9709ee4ffccac18,14,47),(0xbf661e11c3845670,14,58),(0x6963a475e657866c0,16,25),(0x7f0fa4fa072793000,16,29),(0x15977053a438100188,16,43),(0x941a292e745636d00,16,57),(0x18dc243edf83113f40,16,59),(0xb152ed46ec4bcb960,18,54),(0x1cbc8172defd94be8,19,50),(0x173a05348ec33ad20,20,25),(0xc9062baee40e77a00,20,43),(0x103b50e34fad534e0,20,50),(0x63f3f4c01cb1abba0,20,52),(0x7f28ead1c6e30190,20,57),(0x12b2a4d7edc810d90,21,47),(0xee2f36f8cb5d43140,22,44),(0x7ca1e327acdeac62,22,50),(0x22fd6e673169189d0,23,50),(0x67e0e7cbb1ecd010,24,25),(0x134c74334ecd74c7a0,24,36),(0x459650db9827bd2a0,24,45),(0x10344de1ab29dc7380,24,47),(0xbf9096ac6c95de360,24,52),(0x4e980297b79c1ab10,24,58),(0x400127815e31d55b0,25,25),(0xca4c7a767743f5420,25,36),(0x74d04699c6c621e0,25,41),(0x92d8360327f6a65c8,25,48),(0x29f2094a44f1c54b8,25,49),(0x5836cc5eeaac570e8,25,50),(0xda96da58ce8ae5a8,25,54),(0x2c58940c1a39f4470,25,58),(0x243ea711a3fee3cd90,25,59),(0x1ee7d16eed5b5e17a0,26,34),(0x154dc7407e2d95df60,26,36),(0x8719dc9b87db08b0,27,29),(0xc9daedc7ab4a9100,27,34),(0x227330cde16322a0,27,52),(0x3b98ad3ca8a2ab460,28,52),(0x463bd404e58c3f8c0,29,29),(0x6dc8b2f30d60dd950,29,30),(0xb116e18c1546d6830,29,34),(0x5298723187dcd638,29,41),(0x9eea0784b917e20a0,29,44),(0xcc31f38b4965bb248,29,50),(0x66909d4363c191f08,29,54),(0x148a678258582f7298,29,59),(0x235cacf200c9f382,30,50),(0xa413bf1189af1bdc0,30,52),(0x64e1c7a683a7a5098,31,50),(0x334e5b0ece3298fd0,31,52),(0x181368e382c6d3a2f0,31,59),(0x8a8a759a48a6fd160,33,34),(0x2fbd8289d325fa3ba0,33,36),(0x88f77ea5527d35060,33,52),(0x699d620076db205b0,34,46),(0x316523e67e06640c7e,34,50),(0x1ef8e2a427f2685980,34,56),(0x60b671d155c7bb4730,34,59),(0x29f4c5b8a73fe4f740,36,50),(0x6314d97dc9b7f42540,36,56),(0xe46b26209e7f66e40,36,57),(0x4e531572440252d40,38,58),(0x44afd47cb19ab070c,39,43),(0x36a800f8598ccac2b,39,50),(0x2f29f79fb14509ba0,39,57),(0x1aa61373a46ae51e0,41,59),(0x453934f8b9dd7190,42,50),(0x352608b99aaf9e5978,43,48),(0x2b406d1825f1d2d9a0,43,49),(0x1b96065e66b4c3cb8,44,53),(0x1e2c204978f5259a00,44,56),(0xcd160de399254dcb8,45,56),(0x111a30261fd89ccb0,47,47),(0x382e5f1950a9f2cb40,47,49),(0x10b9ac2a64294febc8,47,56),(0x4f09d6b38756c6983,50,57),(0x5d5db16e09eaaef50,52,52),(0xe3c13cf564a074220,52,56),(0xd7b9b57fc26a58a68,52,57),(0x337563589c60d564a0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3294

namespace W113Vega13.C00.N3298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5b8e307956a9a8990fbb28,0x210010001111,[.raw 2 0x3df7f55 8 0x13d02013b020c04]⟩,⟨2,0x1256bff55929a90877671d2,0x110020001111,[.raw 2 0x35fff55 21 0x13d02053e053b05320531052c0419041802170f11]⟩,⟨2,0x12fcdf8acac3000fbaeb72e,0x1010010201111,[.raw 2 0x1df7f55 19 0x5390a3305301e241423021908161e0f013b02]⟩,⟨2,0x6e225a673755d48d7dbafe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9412f7f112b8cda691482e,0x1210010001110,[.raw 2 0x1df7f57 8 0x13602013b020004]⟩,⟨2,0x48597a81302d977ee8cdc0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013c02]⟩,⟨2,0x59bf22acb1c74cf77b4ee8,0x120101011000,[.raw 2 0x37ddd7f 19 0x13e0205320a22021d021a02160215020e0f0f]⟩,⟨2,0xe6c4bcc0688ab1bebf576c,0x110101021000,[.raw 2 0x35ddf7f 17 0x13e020532052b021d041a0219020e0a0d]⟩,⟨2,0x6ada0866fb6f589859b82a,0x110101012000,[.raw 2 0x35dddff 8 0x13e02012f020004]⟩,⟨2,0x78cb7b3fad30c6a10fea14,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053e053d0531052e14240a23061d04191411]⟩,⟨2,0x8da37b9675febc4ed7b048,0x110101010021,[.raw 2 0x35dddfd 21 0x53e053d0531052e14240a23061d04191411012f02]⟩,⟨2,0x7d0992c3843f121ba42934,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013a02]⟩,⟨2,0xad14cdede0a160b8b8679e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9b99961ec153b8f24cf144,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f020f3e053c0a3b0f32052e14242823061d0219021228001e17]⟩,⟨2,0x251b087d00913bf24debea,0x100100121100,[.raw 2 0x37df75f 19 0x12b020539053605350532041d041902180a0f]⟩,⟨2,0x7f5a7c60bd5cd5e98ff44,0x110101210001,[.raw 2 0x35dddfd 27 0xf3e053c0a3b0f32052e14242823061d0219021228001e17012f02]⟩,⟨2,0xfb7e988f8364622924c2ce,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53e0a390a371e3614320f2e1e2b28241019121806175017012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3298.length) := [(0x13cf63d9e8e14d47a8d4c74,13,36),(0x7730e8bade2965a2ab42de,13,57),(0x4277d74fbe9dc46bfd4028,14,25),(0x1f7db63ca72e4ac97ece6ba,14,44),(0x1408695bf8095fcb27f64c0,14,45),(0x20a20ec211de1ebaa10872a,14,54),(0x13ea913cd680d6423f46bce,14,61),(0x5bdb8638d5b04fd064eb18,15,36),(0x19ccb9b18a81b6ecd31c622,16,46),(0x36de8c3fed675e46446c650,17,43),(0xd4b9e4e0fb1defa1987a5c,18,35),(0xf5b9fa2cbef4b04ab2685a,18,52),(0x332e52b40c54f45be1ce4b4,18,53),(0x92aed2f9ae8fdb7a64427a,18,54),(0xe1069bcfda734cc2f16848,19,24),(0x10f8aaa2bd6df546aad9774,19,25),(0x62162a578b6a0fd1693c70,19,49),(0x13dbf2b386787a4a16e90ec,20,43),(0x1a08fb8a37d021319e233ce,20,50),(0x82ee054816f987ac752fe4,22,34),(0x1547b983258c183db56a7e2,22,47),(0x11472d1d297f55f7ab119d8,22,52),(0x6f3bb3405328fa68710cb4,22,61),(0x124546cc8f4c1bc59314490,23,25),(0x59a3c754a712574b56896e,23,48),(0x331f52d9d11f1220656195c,23,50),(0xfc460d21fc5fcc0595285c,23,52),(0x1a77a43dbbded35581b8e18,24,25),(0x471ef345ee1ea1d0bc5384,24,29),(0x47dd546b6644dc770ed182,24,43),(0x13f300d78d086218e544690,24,45),(0x18601b2b0ac50d228d300c,25,25),(0xda4b9943272b231c86947c,25,26),(0x719da971c82ff08b802584,25,29),(0x342d4c7b812455f14490b0a,25,49),(0xae3db4cc020cc3f4e0168a4,26,36),(0x5d8f23faaa5e402678dbfe,26,47),(0x59ba97108e4f75adb2cdbe4,26,54),(0x84468406abe247daf43930,26,61),(0xcaf00ac77eb8e4f36f88e4,27,29),(0x405742879afd2d24beb68a,27,57),(0x129962ad8a8516832e9d15a,28,50),(0xd7d1d8d83e9b150a55c7c8,29,31),(0xba73892f6056d7ac5854a,29,41),(0x53f347228234eb97667660,30,46),(0x791b325377771d4d9827a4,30,50),(0x39bfaeebaa75c7402f665e0,31,50),(0x17f99d9f51e4e601e10323e,31,60),(0x7b41bc1ab3177d2e9b7a260,33,36),(0xbce32834fb72485c94a330,33,50),(0xb468e723364beb39a01580,33,54),(0x850fa614d6165690a3ad18,35,42),(0x75446bc19085f0b77d2f9c,36,38),(0x8b01ebaeaf30fba7c4006,36,41),(0x20ed2065c0fe3dfdb52a00,38,45),(0xcd8a403a61ddb5f99d0e22,38,47),(0x33d43954fb448219dcdf6e,38,57),(0x9e56d89c13dcb9f9ea809f,38,62),(0x35671817face75b2cab1f9,39,46),(0x13dd20a1465f56db9a083c,39,50),(0x4cb2789bab2f3fa0f162c2,40,46),(0x8319626ef1938ad3ccd11,40,57),(0x43aabe38e08fbfff8c81be,41,46),(0x1cd11bbc8c4cff949dc897,41,57),(0x8bc3423a3251dcd6b984,42,43),(0x754cd80ac86079602d3511,42,47),(0x259ea498a7d08ac72cfd19,42,49),(0x22bc4dc42f3fb589e7a1e65,43,43),(0x1219a99cfbc30cff4bd9d04,44,57),(0x3ff7771b1fbfdaf03a1fcb7,49,49),(0x1b309467a3c2b5774975070,50,55),(0x2d32c618408022e8bbf10a2,52,57),(0x469e28d1b27396edbd3a871,56,59),(0x359c8f0f2f2d02de296d43,57,60),(0x649bc5f81341b5b86ba838,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3298

namespace W113Vega13.C00.N3299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xacad5f1,0x110010002111,[.raw 2 0x35f7fd5 6 0x13d02013a02]⟩,⟨2,0x130aa68d,0x210010001111,[.raw 2 0x3df7f55 8 0x13d02013b020c04]⟩,⟨2,0x40a3afb,0x1210010001111,[.raw 2 0x1df7f55 6 0x13302013b02]⟩,⟨2,0x4245e65,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013a02]⟩,⟨2,0xd92713,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5390536053505320a2b1424041906181411012c02]⟩,⟨2,0x49c50c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4193348,0x100100121100,[.raw 2 0x37df75f 19 0x12b020539053605350532041d041902180a0f]⟩,⟨2,0xc080903,0x110101211000,[.raw 2 0x35ddd7f 17 0x13b01350134012d04240223020d013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3299.length) := [(0x60463,0,0),(0xc076e,0,1),(0xc0ac7,0,2),(0xc0c4f,0,3),(0xc08bd,0,4),(0xc0a33,0,5),(0xc0db9,0,6),(0xc06e2,0,7),(0xc083a,0,8),(0xc09f8,0,9),(0xc0ba4,0,10),(0xc0a92,0,11),(0xc09f5,0,12),(0x607fa,1,1),(0xc0aec,1,2),(0xc08ac,1,3),(0xc0af5,1,4),(0xc0bf6,1,5),(0xc09dd,1,6),(0xc0a5d,1,7),(0xc0932,1,8),(0xc09c0,1,9),(0xc06d2,1,10),(0xc08e6,1,11),(0xc071c,1,12),(0x6055f,2,2),(0xc09ea,2,3),(0xc0919,2,4),(0xc0ace,2,5),(0xc0aab,2,6),(0xc0a21,2,7),(0xc0949,2,8),(0xc0882,2,9),(0xc0a1c,2,10),(0xc0966,2,11),(0xc0758,2,12),(0x845022ae,2,54),(0x60672,3,3),(0xc079d,3,4),(0xc077e,3,5),(0xc0d4d,3,6),(0xc0bd5,3,7),(0xc0a8f,3,8),(0xc092c,3,9),(0xc0b5a,3,10),(0xc07e2,3,11),(0xc0756,3,12),(0x3cad947c,3,49),(0x60576,4,4),(0xc0ae9,4,5),(0xc07b4,4,6),(0xc0972,4,7),(0xc0a57,4,8),(0xc0ac7,4,9),(0xc0957,4,10),(0xc0ae7,4,11),(0xc0c1b,4,12),(0x605c3,5,5),(0xc06df,5,6),(0xc0a21,5,7),(0xc099b,5,8),(0xc09d0,5,9),(0xc0896,5,10),(0xc0a40,5,11),(0xc0968,5,12),(0x60621,6,6),(0xc0df6,6,7),(0xc0b16,6,8),(0xc0852,6,9),(0xc0a7d,6,10),(0xc068f,6,11),(0xc053d,6,12),(0x60427,7,7),(0xc08d7,7,8),(0xc0aac,7,9),(0xc096d,7,10),(0xc0a23,7,11),(0xc096d,7,12),(0x604d0,8,8),(0xc0b03,8,9),(0xc09df,8,10),(0xc0ab1,8,11),(0xc0bf4,8,12),(0x604e3,9,9),(0xc09c1,9,10),(0xc09eb,9,11),(0xc0c17,9,12),(0x605dc,10,10),(0xc0a26,10,11),(0xc0a62,10,12),(0x60597,11,11),(0xc0b90,11,12),(0x60880,12,12),(0x1ecea174,13,45),(0x7f60956,13,48),(0x44dd7c9,17,52),(0x5e673ed,17,54),(0xcb78766,18,52),(0x582fdda,21,54),(0x426ed2,22,52),(0x19031804,22,54),(0x165c4470,24,45),(0x6c3cb1f,24,47),(0x194a205,24,48),(0x1c290f85,24,52),(0x128519d5,24,57),(0x7613e92,25,29),(0x2321a647,25,36),(0xaeaca59,25,43),(0x956374a,25,48),(0x2cc06c9d,25,57),(0x33abc84,26,52),(0x849a33f,27,54),(0x103c592c,28,52),(0x486df7,29,30),(0x354cc4d,29,31),(0x1d78b4d1,29,35),(0x10b2874f,29,36),(0x83df3e,29,39),(0x11c3a07,29,40),(0x24f8cc7,29,42),(0x572e0cd,29,44),(0x1aecb708,29,49),(0x30c01335,29,57),(0x14ed40ba,29,60),(0x2bddda3,33,54),(0x13662697,34,36),(0x11b98bdb,34,49),(0xd046b312,35,36),(0x1d7d250a,36,36),(0x98532ec5,36,46),(0x14a4e7f2b,36,50),(0x10a95fc5e,36,53),(0xd7c9a0d2,36,57),(0xa44efe3e,36,61),(0x39065804,43,45),(0x30c9dea6,43,47),(0x534b9ac2,43,49),(0x1bc0e607,43,57),(0x31d2323a,44,48),(0x56e10624,44,57),(0x5fe4de49,45,46),(0x2caf1f48,45,50),(0x1146da01,45,54),(0x6fd45e12,45,59),(0x2415b14c,46,52),(0x17b4c60b,46,54),(0x2cf6f9a8,46,58),(0x184e45e4,47,49),(0xac265c90,47,50),(0xbd686c5,47,52),(0x31ead6ac,47,57),(0x28e04a50,48,50),(0xb7aede8f,48,59),(0x323888ef,49,54),(0x4a17ab88,49,58),(0xc047d191,50,57),(0x1a6c76eb,50,58),(0x39ba7f30,52,53),(0x7866dcc,52,56),(0x25690658,52,57),(0x3ed3684f,52,61),(0x3824d884,53,54),(0xb784ef,54,56),(0xcb6b70ad,54,57),(0x33d47eb1,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x398f9,![15,40,18,-26,13,20,-35,1,-9,-8,-13,-7,-16]),(4266,![20,0,11,15,-3,-36,-36,18,40,39,-1,-30,11]),(0x1f91df,![27,9,-9,-25,0,3,-40,29,18,-15,1,-8,-3]),(0x26071,![4,-1,-30,20,34,-10,5,-3,9,-21,1,-5,40]),(0x18b3e7,![13,-40,-2,9,-10,-4,8,-17,-3,-3,27,9,15]),(0x298554,![7,4,14,30,-19,-9,40,5,-9,-9,4,-17,-38]),(0xf18ec,![22,39,13,-13,23,-9,-40,29,5,5,-30,-17,-16]),(0xb8bf0,![2,2,-18,20,14,-26,7,7,15,16,-2,-20,40])]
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
theorem conclusion : AffineWireTree.Solves t3299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3299

namespace W113Vega13.C00.N3300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10ee0ddaf0ab2b770b3cc,0x110210001111,[.raw 2 0x35f7f55 12 0x12f012e012c022408013d02]⟩,⟨2,0x6cbdaebf9f43e6ba84b4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013d02]⟩,⟨2,0xab1b8a65597de66f51b4,0x1010010201110,[.raw 2 0x1df7f57 14 0x13d01390136022208013b020004]⟩,⟨2,0x34816d3458f4891ac3d2,0x2110010001110,[.raw 2 0x35f7f57 8 0x13602013d020004]⟩,⟨2,0x7c6f2df46a6758bb552e,0x1210010001110,[.raw 2 0x1df7f57 8 0x13602013b020004]⟩,⟨2,0xfc75d6a31e7f8376606c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013c02]⟩,⟨2,0x59f5d62474ba6440b1ec,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13d0133012b06012c02]⟩,⟨2,0x92da56293c472b1f3264,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013a02]⟩,⟨2,0x146977a1b9c73b8ce9b40,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d0133012c06]⟩,⟨2,0x24899e1c429be1ec3f18,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩,⟨2,0x30e6c36c189b365df580,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d012f012e06012c02]⟩,⟨2,0xc90f7ca8267cc842ed00,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53d05390a360532052e0a2b0a240419041802171415012c02]⟩,⟨2,0x110a2757db220f6bc9a74,0x110101010201,[.raw 2 0x35dddfd 10 0x13d013c012e06012f02]⟩,⟨2,0x3b6615399248e2bed900,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b022d3d0f39053605321431322c01283c243223041d0c191a165519]⟩,⟨2,0x85bc47240b1383be4798,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013d012e012c06]⟩,⟨2,0xc9c04c54919cad80108c,0x1020010101110,[.raw 2 0x1ff7757 16 0x13d01390136022208013d012e012c06]⟩,⟨2,0xcef5a90726c71a3576a4,0x112101010001,[.raw 2 0x35dddfd 10 0x13d012e012c06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3300.length) := [(0x85ee06e1dde925005908,13,29),(0x6fd3396795fc0ad196b20,13,36),(0x422043da1c857349395d8,14,44),(0x3ff09da321225e549740c,14,47),(0x1564d7ae261edf4bf606c,14,54),(0x6c75a8ea9a3954ced0ae0,15,36),(0x78e501bff37aba786b74,16,43),(0xc51e3da686957e2cf594,17,43),(0x9afe8fc2ce06b6b8edc8,17,54),(0x3c78b99073bf814ebe2b0,18,35),(0x285bce69e276ed08f331c,18,43),(0x3fb83d5985b783a29f64,18,46),(0x3fda5d950555bf5bf184c,18,53),(0x40f3414e1580eeabab4fc,18,61),(0x16dd26d65f17c0f53c118,19,50),(0x3532ebbad9310ec3cf16c,20,43),(0x14b40d711138fe8f5a39c,20,52),(0xf764e90f434dfc30d044,20,54),(0x1b76f9bd03fcfc46ba040,22,35),(0x24243b1de399182fbbfc,22,44),(0x3d04c73d3c174e28b300,22,47),(0x2877c35ba2de452197f94,22,50),(0x721b356ac232e311d470,23,25),(0x2964be1f93e63be9a421c,23,52),(0xcd5e24466181120fe008,24,25),(0x21b518841681f11d54500,24,34),(0x3b73ad30e02cf9bcff578,24,36),(0xf4fe8a31425f65fb5bd8,24,43),(0x30442a23b86d328fdc448,24,45),(0x33ea11e746a3fa14110c,24,47),(0x7e4ddd2e6a6e51ff4820,25,25),(0xf21b399bb30ac27c2970,25,26),(0x6f4c4eeeb7a7953895e68,25,36),(0x2f07f26e9e3330c484194,25,46),(0x4e1fea7d047dfb4105746,26,54),(0xa3ee5fb23ad2b14d0658,27,29),(0x86e0e9d2837d427014,27,57),(0x29f2b2f3cc4a3a35a4724,28,43),(0x13b2bf7abe755427b5c60,29,29),(0xf63ed9f9b1475d35578c,29,44),(0x15b89e88c0ae4dfd1c1ec,29,50),(0x31c3749cbc816a406358,29,54),(0x5db133a02f40cd457fc14,29,60),(0x21fa2b638b768ecad5560,30,46),(0x40bc99fdd0d9a44451cc,30,50),(0x117c9eaa79c8b8a251698,30,57),(0x59047ace1c98faef53fc,31,46),(0x1714f15bb4e2403aa1bc8,31,50),(0x578898f9a5e7d441abe8,31,52),(0x27f3c004f192989e747c0,31,57),(0x7828cae4ea3288a742250,33,36),(0x255bd9c75f9541b2ac7a0,33,43),(0x1d1349d7abdfbff5b2196,33,54),(0x465d261c7e7f94ec0a4,35,42),(0x243e5ee6926e0260a90,36,41),(0x88379eb4d19efca88c4,38,45),(0x45fb61b7b6cbbaf089a2,38,57),(0x396a7ef9102a8ed0caac,39,50),(0x34e061c1ea82f7a9b8f5,39,54),(0xf2fa7caa5100685428,39,57),(0x7673581c628e4cce96b8,39,61),(0x93123279e3128fa455de,40,46),(0x14d17de595e6378327d0,40,52),(0x647b76738ece50dc895e,40,57),(0x508c92317bb35e87ea0,40,61),(0x94375338aa2af3eb3c94,42,43),(0x7faf56612d42bdf83c20,42,57),(0x454c226f49e0f178f3090,43,43),(0x3627ab333b5b0752de720,44,46),(0x1e03a0837af97d8536260,45,50),(0x5621ae477e9ea7ddbdfe6,47,50),(0x105189056d9d8d79f65d4,52,52),(0x62b828398809218027696,53,54),(0x9ac850967ccc57cb0d7d,54,54),(0x622f717d9a8d259be09ca,58,61)]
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
theorem conclusion : AffineWireTree.Solves t3300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3300

namespace W113Vega13.C00.N3301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc2e2937d8587465a7479026,0x100200111100,[.raw 2 0x37ff55f 23 0x12b020f3c05390532052c0a24021f021d0219040e0a13]⟩,⟨2,0x3bf38f5f5d7636c295d801a,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b024b3c4b3919323231322c022a0129022864230a1d1e191416019619]⟩,⟨2,0x40a01074978ba3f076a7f24,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x82f001ddc0eb4984d5e298,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5390536053505320a2b1424041906181411012c02]⟩,⟨2,0x15ebdb3afb05cc2cb93320,0x1210010001111,[.raw 2 0x1df7f55 6 0x13302013b02]⟩,⟨2,0xcede10be2b5233f93ce96d4,0x20110101100,[.raw 2 0x3fd775f 31 0x13c01390132012c012b0a053c053605350531052e0a23041d0419020e0f13]⟩,⟨2,0xc585b00c26574758016f24,0x1110010002111,[.raw 2 0x15f7fd5 10 0x13302013c013b013906]⟩,⟨2,0x470cd2b53e3387c394f1f40,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13c02053b0a390534052c0a2b0a23021d061b021a0a0e2315]⟩,⟨2,0x7916187d10bc05511fce5c4,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013802]⟩,⟨2,0x79abb1bdebe6fa9080e5da8,0x1001100112000,[.raw 2 0x1f5f5ff 23 0x13c020a3905360535052c0a2b0a23061f0219020e1913]⟩,⟨2,0x3ccf303a3a1c87c0bc3fea4,0x110100021101,[.raw 2 0x35dff5d 19 0x12e02053b053605340531052d081902180f0f]⟩,⟨2,0x66edcf90f9bb18edd29c67e,0x1001100211000,[.raw 2 0x1f5fd7f 30 0x13c0205392d320531052e322c322b012a018c231021121f1419080e5f19]⟩,⟨2,0x256c03ed18c764984990a62,0x110011020111,[.raw 2 0x35f5fd5 19 0xa3905320f2b021d0219020e040d0a0f013c02]⟩,⟨2,0x2488e27fcdecf6943eb25be,0x110011200111,[.raw 2 0x35f5fd5 30 0x5392d320531052e322c322b012a018c231021121f1419080e5f19013c02]⟩,⟨2,0x528cd809acd140c21f628e8,0x1010010201110,[.raw 2 0x1df7f57 31 0x53c073907360134043202310130012f032d06230a2202190d19013b020004]⟩,⟨2,0xb202f72437dfee6818d488,0x1012011000111,[.raw 2 0x1df5fd5 25 0xa3c0a39053805360532021d0219060e0f11013c012c012b06]⟩,⟨2,0xb86ef3e02f4156751f10f2,0x1101110201,[.raw 2 0x3f5d5fd 6 0x13802013602]⟩,⟨2,0x1ebba15e06b765fe79da622,0x1121001010011,[.raw 2 0x177ddf5 31 0x53c053605350531052e0a23041d0419020e0f13013c01390132012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3301.length) := [(0x46b2c23b284632d7f832524,13,13),(0x597acbd2a5c0f1f8cae2d4,13,25),(0x156615d180baf3ffe026a148,13,54),(0xab617e018bf032864260e38,14,14),(0xab420946d426b3296075114,16,25),(0x18e2e0c650360f27cf75d80,16,26),(0x665a5acd09817c908ae1554,16,43),(0x10cd189386344f081cc6464,16,57),(0x10e37b5ffea019a8ebad5c02,18,55),(0xab910d5988030a368156af4,20,34),(0x8693ba3fd1842f35343d970,20,43),(0x989e8418c48c28404bb4194,20,50),(0x407003ff345da3542774b8,21,47),(0xae0ff03988ebab960985c08,21,57),(0x9f2f6590743dce74abd240,22,22),(0x17fed25793f858db0448a58,22,25),(0x248e969b4a4289455d76924,22,26),(0xcfad4ab5194d19f6d926520,22,50),(0x486d694708a7a1ffbe99c2,22,56),(0x1577b85a25d70e93ddcebcc6,22,57),(0x950fa4dae92b647dee6c55c,23,25),(0xf6991ec5e238c88ff5de6ec,24,34),(0x417065452e5bb226d8fae8ac,24,35),(0x3d4ee7124085f68cab5a8a0,25,25),(0xa59a5a0c08001467a65aee,25,39),(0xb77948b34ead95a8c5c6da,25,40),(0xfd92325da3e29e3b25caf2,25,41),(0x44d4bc2016193c5ef29fdf0,26,33),(0x68a94a3339996380e942e02,26,49),(0x21a08e2549aa7f42efe7002,26,57),(0x2c071664871725c2d9d68fe,26,60),(0x9b0b7acc94602c35285866c,27,29),(0x1f121437d968f2798a3667e8,27,35),(0x21bb33bc534b3f95b36386,29,38),(0x20c609c623f8d44286cf7ea,29,41),(0x4bf06d0a45256b24e4fc78,29,42),(0xf51dfe60316469fd6a837be,30,43),(0xc36e805bfe9b88f582f4228,30,46),(0x1a1418ecee1cd4c993bc6bee,30,50),(0x241663983e52b4eb804473e2,30,57),(0x60f36887d7334d38ba151b4,31,32),(0x17e4dc6dcde11dc448b959e,31,43),(0xb9df95c4a4feeae0291389e,31,48),(0x15150055b40f07bd901e33c,33,33),(0x11d5917bfc2c1eba724e2ef2,33,43),(0x12dc69bd98ae6b753b2b0aba,33,54),(0xcb04ccfaefc166f15ae47fe,33,57),(0x2acc828653dbc9c17a2dde,35,38),(0x1ba1987188f8c2a50469a6e,35,40),(0xe976465217410e66553578,35,42),(0x3213634cf059fc9cbe233c9,38,44),(0x1ae41db7f7c4611fa7c3ecc,38,57),(0x60d73e5c60d154029bb90ae,38,60),(0x224dca7cbf451543cf986ff,39,43),(0x188e2b519f3cd1eea0d0d8a,39,49),(0x1b80c8c58b5b1fa86d89e4,39,56),(0xa3f30cd4987591d5ad589f,39,57),(0x2a5c3560cd151e9ba945b3e,40,43),(0x2b879967d38414996a8e3fe,40,46),(0x224f81b1552f0877d3cbc4e,40,57),(0x3d254ce49f5fb55274efb00,41,43),(0x90ebd6c8687d1c1a5c2c62,41,50),(0x3ae80fa8ac1638ba77fedf,41,52),(0x2ba5b205450a032ea40002,41,54),(0x7f800c748630b1dc8cb36aa,41,57),(0x32a15f2cc6e4e49a37d0bd5,41,60),(0x32e392ed5e8144c186601ff,42,43),(0xb4ddae99d1dc79e7b524b8,42,44),(0xbe5cf3692d1fe3de81d06c,42,47),(0x12a191bc673de46b9e4ebac,42,50),(0x1e4a67f3ab14c722681272,42,52),(0x779aadc4afa05c1f6ba3c0,42,57),(0x93647cd98c114671bbc189,42,59),(0x5647f7e868f6999ded5985,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3301

namespace W113Vega13.C00.N3306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8a77e48fc2b4748ee1e286,0x110201000110,[.raw 2 0x35fdfd7 19 0x13b020a3705300a24021a0218041702120f0f]⟩,⟨2,0x1235b21388f38da569dec44,0x210101000110,[.raw 2 0x3dddfd7 17 0x13b020a38053605340219021806120a0d]⟩,⟨2,0x4edf010ce7bc18ad718bc6,0x110020000111,[.raw 2 0x35fffd5 19 0x138020a3b0536053402190218041702120a0f]⟩,⟨2,0x13c7eb31534c656e129860c,0x210010000111,[.raw 2 0x3df7fd5 17 0x138020a3b053605340219021806120a0d]⟩,⟨2,0x89689748aa6befa10c1696,0x110020001110,[.raw 2 0x35fff57 17 0x13a0205380532021d0219041702110a0d]⟩,⟨2,0x278c052ee40c080fb34a2c,0x1001210111001,[.raw 2 0x1f7757d 19 0xa3705300a24021a0218041702120f0f013b02]⟩,⟨2,0xdf73d2eecd75f6d608403c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x73b844791d05d7604a7cb8,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053b053a0535052e1e240a23061d04191411]⟩,⟨2,0x3063e2e2271bf2675deb98,0x110100021101,[.raw 2 0x35dff5d 17 0x12e020a3b053605340619021802120a0d]⟩,⟨2,0xfd87c8ec957bf9bf034566,0x110101010021,[.raw 2 0x35dddfd 21 0x53b053a0535052e1e240a23061d04191411012f02]⟩,⟨2,0xd698403813c072b47d4aa,0x1201101111000,[.raw 2 0x1f5d57f 17 0xa3b053605340219021806120a0d013802]⟩,⟨2,0xc5c16c98ac17a2bc44bc4,0x1001011120010,[.raw 2 0x1f757f7 17 0xa3b053605340619021802120a0d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3306.length) := [(0xc4dcf0b6441cd9eef6fc94,13,23),(0x506b7a5ab5eef29ab234c4,13,33),(0x297c103cc58667e6ba54e6,13,46),(0x67169e74a5519ae8462b74,14,20),(0xb236f270e2e4ba9cf970d4,14,29),(0x444a9451115fd0bb734378,14,36),(0x24b6648db8424fcdac1b2ba,14,54),(0x190cd8934621f1bd09797fa,14,55),(0xb8da468781c53cc96b7b92,15,46),(0x125ffe0273b36070bf8800c,16,35),(0x96c1ed5ddb4aa0c0ca7a9e,16,53),(0xb02cc700e864868b82e00c,17,18),(0x7e740407882cb39b197538,17,29),(0x17848fb5c5de602d1f0e9ac,17,47),(0x27ea029def73905463ef878,17,48),(0x447a40502cc969bc2b648c,18,21),(0x5538333c2b102ff9d4e4f8,18,25),(0x453d6f1d272d3787d9c142,18,49),(0xe6c31496e55bc4af4ea8d0,18,53),(0x721dbb48c6e2a4b714d48c,19,53),(0x748bcd4dcbe1588b94acd0,20,21),(0x3e71075ca95a6605c096a8,20,32),(0x26fd8f0818667677a5d8ea,20,50),(0x2be9f81563df48ffcf0cac,21,23),(0x259cf7b9f2f7d5eb4fff4b4,21,36),(0x3bd882a87a404d76b42770,21,47),(0x2321c3528e85723932b9e0,21,54),(0x28702355534f9a373080e2,21,55),(0xce4a2d64134fbf428b35bc,21,58),(0x1d4c0f54cbb592c93896018,22,35),(0x2084f12e1221d02597370,22,38),(0x1c64d3775206f9ddf92d52,22,40),(0xe70cfb644bf6b7dfaae050,22,43),(0x3924a2145e9b7df631086c,22,50),(0xbc920f8640fd6f5a77a30c,23,23),(0x11fea9abb450c80c9ac4fc,23,29),(0x1791c626583cbc58705a118,23,50),(0x21478a75dc5dd515030844a,23,52),(0xf4a0a7d1d2b859a32bfe84,23,53),(0x7b6dac82c59474cf3da8e,24,42),(0x192577951adae65b6060a62,24,50),(0xa805920d54d9c11ec33696,24,55),(0x99b43a66b036e9b16722b4,25,25),(0x51e8892f2c80f99fc0a3a8,25,29),(0x1cb5f5c498937a20ecfdd6,25,40),(0x28b7a09b9152cad265a22c,25,41),(0x35e552fa198a38e99ad9454,26,35),(0x69108166ae13240432a0b4,26,53),(0xac8b3caaf0c9ecc87cc2fe,26,54),(0x17b1667541878b93591f5c8,26,56),(0x1a0cf44a876ab669b75185e,26,58),(0x43ef052d0e41c0daa63bc8,29,32),(0x4d006d3e99e1259adbb94,29,38),(0xa58326d4e6fb1eb1bc0ee0,29,46),(0x295159d9ee2d6f9e0dd9654,31,36),(0x126a71df08bd2037fd71dc,31,48),(0xc1883b98ab187f62b75246,31,50),(0x40847fd81c7e8ee0c3b42e,31,53),(0xef49aad4a3a78ec5b48464,31,58),(0x13cedb3a405b231fea2fbc8,32,43),(0xae34130123d25574009a22,32,47),(0x3333ca0fab3209c31e0d8a,32,55),(0x2045a9cf41bee9ceb906f8,33,33),(0x36ca085ba39d68198227c,33,53),(0x34af29c3ae424e74f3e9ac,33,54),(0x9741a7102abaa97366b5b0,33,58),(0x7c1eee44f1cf3b83512702,35,39),(0x9016dfb9af8087495b0630,36,38),(0x2543b44a29a9a222ded8ee,38,45),(0x3a245a0760475e63d81732,38,55),(0x1f6a90acbf90266c7bacf6,39,53),(0xcf1917d03bec4100d531f,39,59),(0x54943bf893052a201ddc60,40,46),(0x2b99c9fe140e959c82ed03,40,59),(0x907f4fd0a15a7efa4fd03f,41,46),(0x8651c4ee7398dd5077053b,41,59),(0x24f82fccbc9fc7fbdeccbb,42,47),(0x1f9854041385d8337d8d2c,42,52),(0x21455d56a2fa89853eb6ea9,43,43)]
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
theorem conclusion : AffineWireTree.Solves t3306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3306

namespace W113Vega13.C00.N3307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2c02c767e2bfc3e32,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013b02]⟩,⟨2,0x9d1d0ffe7684e5d26,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x1d2b46b919ce1dbc2,0x210010001110,[.raw 2 0x3df7f57 17 0x13a0205380532021d0219041202110a0d]⟩,⟨2,0x2a24d3af53d8012ec,0x110020001110,[.raw 2 0x35fff57 17 0x13a0205380532021d0219041702110a0d]⟩,⟨2,0x634c8efbfa7077930,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x431d845b3c252733e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13b02013902]⟩,⟨2,0x2a67ea38d16b234f8,0x1211011000011,[.raw 2 0x1d75ff5 27 0x193714360f350a321e31232c0a19081702160612040e4b17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3307.length) := [(0x1b0fa329fbc1d8becc,2,18),(0xf10e50a41bbba7924,2,29),(0xbdbbc36477638bb6,13,48),(0x5b8bd15bcf8d97314,14,29),(0x1ef7fe71b5df9e782c,14,36),(0xc48a8ea7f5dd5e8ae,14,47),(0xcbee21db75b06b5ac,14,49),(0x15ff9ff01e3609f912,14,55),(0xb654e9a3b1c4dde,15,48),(0x16f430e61e1c152d2,16,52),(0xb0bfceaa920bd926a,17,47),(0x5892bbbce8e454390,17,48),(0x1c7a366384f0055f0,18,24),(0x50fc08b097f007c9a,18,46),(0x37c536fba1129bdd8,18,52),(0x48a26d4aca69aab82,18,53),(0x2fb178563b9677552,18,56),(0x7720e44e99742fa84,20,53),(0x362c2dfd2b5524a38,21,29),(0x236bff4254edb503c,21,36),(0x499b7a47cdd5cacac,21,45),(0x35711aacf5ee21c4e,21,47),(0x3909b7e39d8cab7a4,21,49),(0x695b3f33044042f20,22,24),(0x2091aa2c581296a18,22,32),(0x3e94ff315adf182a2,22,43),(0x92b43bb6c8564b3e0,22,50),(0x17a0b029d990991abe,22,56),(0x3dc57700823d0cc4e,22,58),(0x282abc141673be244,23,23),(0xc5adc9465d38713ea,23,50),(0x6657d2a3e0e8ada72,23,53),(0x108aa11a9471ccdfe2,24,50),(0x15757cb769ab04c4b8,24,55),(0xc51e82d6a7e542afc,24,57),(0x4720307f2f4810d60,25,29),(0x7abd4b667338e384c,25,34),(0x19562b3a1bc57e0e18,25,35),(0x1e6210e1799359e974,25,45),(0x2e5228e57cd94f350,25,47),(0x782fee6a87a129ff2,25,48),(0x6fdb58cd3f64cc924,25,49),(0x9746f120c407a44b4,25,52),(0x30b5991a20021ca5a,25,55),(0x2545eeb2e31e15596,25,58),(0x85177d11350a0624c,26,35),(0x8898ba4227083d82c,26,48),(0x10324cc4d6f92857c,26,55),(0x6a45b02269143e8,28,52),(0x584ad3b122ebd058,29,29),(0x46afacf68421401c4,29,32),(0x1a7ca22493f44b02e,29,45),(0x5d92503564e319010,29,49),(0x1169e482b54fb2d7c,29,53),(0x130bfc9ef511aed88,30,52),(0x7e127189ace14431c,31,45),(0x45d744f8a7a1c56d6,31,50),(0x11eaf13aaf62211a30,32,34),(0x16364b1b329a307440,32,36),(0x1aa5e22703ae2ccb78,32,45),(0xbd571630e215ec90c,32,48),(0xef78aedc0369da31c,32,55),(0xe3e7e872d3a0ba464,33,49),(0x139c2f1942bf5a91ce,33,55),(0xf9aee6cab3e076f04,35,43),(0x9b4f2be8d67168f64,35,47),(0xb7755af8c3b115a2c,35,48),(0x9fa741de86f09b97c,36,53),(0x15f50b996f1826e21,38,45),(0x7e5e5042e895ddde,40,52),(0x4d83f8240c5423ac,40,53),(0xacd6f577adef279,40,58),(0x132169e5d50cff5be9,43,43),(0xa76a164482b46b5f5,43,48),(0xf2e3b57fbc9c5e05a,45,45),(0x270b83073d7bb9af8,46,46),(0x3ab00cba2cd43f0d1,46,50),(0x26ac2fbb852da54d1,48,56),(0xf220462c2d72e922b,49,49),(0x7b3f82bdee3723d95,51,53),(0xbe13f66f923ce275,52,52),(0x2e4afe002014798d2,53,54),(0x2ab289a1dc2120c6e,53,55),(0x1e9c87044d4a4229c0,53,59),(0x12b008eee1544945b3,54,58)]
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
theorem conclusion : AffineWireTree.Solves t3307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3307

namespace W113Vega13.C00.N3308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc7d60b1b2b8fabb3b118c,0x110201001110,[.raw 2 0x35fdf57 21 0x12d02053a0a370532052e0a240419041802120f11]⟩,⟨2,0x5f55688467e3e1cf22b70,0x110010000112,[.raw 2 0x35f7fd7 8 0x13802013a020304]⟩,⟨2,0x41d49ac68efba8e39da24,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053a0a3705350a320f2d0a230619021702160f13]⟩,⟨2,0x3114d85ddfdc33c14752c,0x120010000111,[.raw 2 0x37f7fd5 12 0x13802013a0134012d020c08]⟩,⟨2,0x32221b30449737af78598,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x168b0e7c02f01d0d7d444,0x1001101111002,[.raw 2 0x1f5d57f 8 0x13a020304013802]⟩,⟨2,0x3779c7543f0b90f25fccc,0x1001010201110,[.raw 2 0x1f77f57 21 0x12f020f3a05380f3705351e240a23082002191411]⟩,⟨2,0x271b9e61844e357619800,0x1211011000011,[.raw 2 0x1d75ff5 27 0x193714360f350a321e31232c0a19081702160612040e4b17012b02]⟩,⟨2,0x1918b10b5321cea27f4a8,0x1011011200011,[.raw 2 0x1d75ff5 23 0x53a0a3705350a320f2d0a230619021702160f13012b02]⟩,⟨2,0x227ac2ab52982c8a1d144,0x1021010111000,[.raw 2 0x1f7757f 8 0x134020c04013902]⟩,⟨2,0x27f2f9aeb51fbda22dc74,0x110101210001,[.raw 2 0x35dddfd 21 0xf3a05380f3705351e240a23082002191411012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3308.length) := [(0xc1d47e5699b53b6df3a8,13,25),(0x8999dfe81e398c8ccb410,14,29),(0x1215355739a5220a6007e8,14,36),(0x2da879a830c9216651878,14,48),(0x8c2eb8197a8cfcf3f558,14,49),(0x11685fb2e37c1085c10800,14,55),(0x267532e02fc551859a90,16,52),(0x162126dddfefaef48f5bc,16,53),(0x2018580127bb735e66f8,17,25),(0x9cbf94b817da3ba40f6d8,17,43),(0x1fa55f3548dfdb04d96dc,17,47),(0x12f4682f3b6820d888654,17,48),(0xbcf303aede383a104fec,17,56),(0x58ece4d6c92fb2bf8d588,18,46),(0xab9f39c99eb502e64dd38,18,53),(0x3742e0d6cb2c2b0f234c,19,52),(0x44080ff8629daaa205a4,19,53),(0x1f4310660506d709088d0,20,25),(0x444abaf0c63ecdeb94ae0,21,25),(0xcb4445fec0c0ce3a26118,21,36),(0x37a993d04055a7df94bd0,21,49),(0x1b59716cdc07b56005324,21,50),(0x2c4fea1b4c2dab9dac3c0,21,54),(0x5ad93b6cdde822bd8a9f8,21,55),(0x6358c4c2ed719bb216f8,22,25),(0x80dbdb94f41418d63de68,22,52),(0xfe7bc40c30ea6d5c8f70c,22,56),(0x3c22c8da4238b267ed8a0,23,23),(0xce7a76abfe3658ae10c0,23,46),(0x8e22699db59f39055ec2c,23,50),(0x1048beabdbac206aee6e90,23,52),(0x81477bc183c41214a540,24,24),(0x48320ff3bf12ef20f8458,24,47),(0x43e8e91ea759e1ae8f2a8,24,50),(0x1a3086d3ff99fb5351948c,24,54),(0x299b263b6e06bfaec8fda8,24,55),(0x1b3017231263aaf960828c,24,58),(0x2f0485fb6eaa3d5c10e98,25,25),(0xc0d48889de6958d421fd0,25,29),(0x6aa3c34a179c4a13a53c,25,38),(0x16b717b12cf567db6670,25,39),(0x1e15c2715413b850f2710,25,48),(0xb11bb429107e027697e30,25,53),(0x1aa69a56c2ef0100fe488,26,35),(0x334deca95392b4319e72c,26,43),(0x8e75035046e05035d3dfc,26,47),(0xa99809b10f7dd19ed8474,26,48),(0xd58c25763ad2a3a89596e,26,49),(0x6b1c35d0adda069775a18,29,32),(0x1ffa6300219fc41ace8,29,38),(0x35739f51c38560755a8,29,39),(0x16a6c5e22473ad15e2f6c,29,44),(0x11089f695c189f0990a7c4,29,45),(0x22d9d28075a805da7c0cc,29,49),(0x327396d7a4b165f4671b4,30,52),(0xf2eca3f5bfd003fec15f0,31,50),(0x11498c54ff6e05178e3e4,31,52),(0x3bc95a06b27b0acfef318,32,36),(0x2512e1e167cc167d41830,32,45),(0x11aabd7f9ae6f4a219e33c,32,48),(0x118bf81e57588b198b1458,32,55),(0x1ec12a4539bca61884a400,33,36),(0xa3ccafecef7e5d3fc36f0,33,54),(0x127a5dc6d5282762184240,33,55),(0x35f8bc5b55440f99107ee8,36,53),(0x122467f3321e87039ca74,38,48),(0x2d126603c34a7e2321a4,39,48),(0x146112f2a703592ed2003,39,49),(0x31dbfc419bf72fc15b02,39,52),(0x19c43cad159e1a4e15a48,40,46),(0x4a5ec80f5bb56f26f312,40,52),(0x3979fc5f7a065dbde17a8,40,58),(0x164c329d2b841a279865c,41,45),(0x282678ee684148138790,41,52),(0x19a3777066acc76424dc0c,43,43),(0x1345abc0c5b7b0e3ba5875,47,49),(0x99e4d0a93f893a5ad9fc,48,54),(0x1ae3a2743e811f02b13dc,49,49),(0x1232e680ad9c6eb9297dfe,51,53),(0xef31c839b53dcd14e8268,53,54),(0x28526661be70976da150c4,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3308

namespace W113Vega13.C00.N3309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x94c6b16ab194091d4306,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020139020004]⟩,⟨2,0x6f3176e082746928408c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x6c7f0fe694485c6e26aa,0x110020001110,[.raw 2 0x35fff57 21 0x1390138012d0605380532021d0219041702110a0d]⟩,⟨2,0x190b4003def8dab5df6a,0x1201101111000,[.raw 2 0x1f5d57f 28 0x7d391931642d192b042801270a1d0a191e131412281101fa17013802]⟩,⟨2,0x8949d7c50796971455ec,0x110100021101,[.raw 2 0x35dff5d 21 0x12e02053905340a31052d052c052b081902180f11]⟩,⟨2,0x3b12a770fc657167e860,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139022d380a31012a012646240a2104200e1f121b0e1904177317]⟩,⟨2,0x2724105cf8f8d44500ae,0x1001010121000,[.raw 2 0x1f7777f 17 0x13902053805320421021d021902110a0d]⟩,⟨2,0x199ce54a33fcd4a15182,0x1001010112000,[.raw 2 0x1f775ff 8 0x13902012d020004]⟩,⟨2,0xc6ee22c50073943edeba,0x210010000111,[.raw 2 0x3df7fd5 28 0x138027d391931642d192b042801270a1d0a191e131412281101fa17]⟩,⟨2,0x6a7de6d83174606bff88,0x210101001110,[.raw 2 0x3dddf57 19 0x12d020a390f380532021d0219041202110a0f]⟩,⟨2,0x30f0da87bc542616446,0x1001011120010,[.raw 2 0x1f757f7 21 0x53905340a31052d052c052b081902180f11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3309.length) := [(0x22a961d2684aed3a4e2c,13,48),(0x27fe44407ac53125e21c,14,20),(0xfc03fd84e7d663fc42ee,14,45),(0xa72ade44df33d55d7c8e,14,47),(0x3e3aeeb4dbb2331da546,14,49),(0x19d67a625a2c1cae3f5b6,14,55),(0x689080ef3c156f2aed90,15,48),(0x132a4b15273ed3eee914,16,53),(0x677631d87c6b1e5c25fe,16,56),(0xd3534c076d5ed7a03c4,17,18),(0x1b0eb77562f1a36e0b98,17,22),(0x9d82aab89458b99575c4,17,29),(0xdaa330bfa87dd1ca18de,17,43),(0x234f96be6bfda669d4bf2,17,47),(0x1271ee7425ff152e0e7a0,17,48),(0xc2e29209209156b050d8,17,49),(0x388a8b59275d996b7670,18,21),(0x3f04fe39f99db48f2170,18,25),(0x3bee88a5444150e1561c,18,29),(0x598cf85e3df9b23662a4,18,48),(0x10f5f91f6505ed872e50,18,49),(0x11370f11f10a50cbaaeb2,18,53),(0x7a9fc0e303d006db378,19,25),(0x159d872290165483c4ac,19,29),(0x1b7dbbb34466a10f76bfc,19,35),(0x1328ba004c1cc0b90c2a,19,48),(0x6a615ecbbafbc2f0ab8,20,21),(0x323a93f6b25575c58590,20,53),(0x6ca11d40919c2fabc9a8,21,29),(0x266092886e56e338ae434,21,36),(0x7dfe99540ad6eb8a4814,21,55),(0x7034fc18ff5b0a6218b6,21,57),(0xbb8ea1b07287141b0120,22,32),(0x55d6cdfeae4e3eee9cc,22,38),(0x7183ae75945bf65217be,22,43),(0x372f46fe54f75811d6d6,22,46),(0x22baef30ce91e05dbbd0,22,49),(0x150d316d436de5d83c020,22,50),(0xc8f33293c94086d9c566,22,56),(0x79da1755a7a4cae50b4,23,23),(0xff4dfb660a8e492f60de,23,50),(0x5032acf97b8615ab8a98,23,52),(0x326bbc23a300dcff7f82,24,50),(0x8cc4fce444d0dd32b778,25,25),(0x21ae57c1bc7f2ab100b8,25,36),(0x1ed3894c063820b665b6c,25,45),(0xef51d628c381e94df430,26,35),(0x21fc40370a2a47348e8ec,26,48),(0x2fdfe452db07dc1e47ad0,26,55),(0x10bd145c9b6dbf11487e8,27,50),(0x294e6a005d01d78dabae,27,57),(0x63b820701c9d56702742,28,50),(0x3e8cda6d6400153cc2a8,29,29),(0x80a07c5851bd9651ebd4,29,32),(0x6da4ca4b37dc7002b22,29,42),(0x5825139abb9e47c5f9a,31,52),(0xa1861711f5406eaf1604,32,34),(0x20731c14197a49feed374,32,36),(0xb923a8159e1083448172,32,43),(0x240ded5363344d181289e,32,45),(0x26468e9b2e2e841e383c,32,55),(0x148987faa8adbb4493be,33,48),(0x129e3a03d3b3be3201c50,33,49),(0xe2f592120282986454fc,33,54),(0x1fad4fe2acaf3e272bc4e,33,55),(0x8071a433e896bf09dfb,38,45),(0x9c681021d827324bbb3,38,46),(0xe8507e99924bdc4116b,38,55),(0x273fb7e57759575eee4,39,46),(0x837c7d91a3c72269a54,39,50),(0xe7f2d0e1e49b48a193b,39,56),(0x250b3c34c551d801e052,40,46),(0x9daba0aed7390c14ff9,40,53),(0x8d3e15a29ef43e799d3,41,45),(0x17a5bf93a0598f3fdf44,42,45),(0x184d35721c2f63726733,42,57),(0x12f185016f23eb802471e,43,43),(0x6152617463e6bcf94bd4,46,52),(0xd111df37ca9e5276d41d,48,53),(0x10a7de80ec9791824a367,49,49),(0xb6089bb00bc186937e53,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3309

namespace W113Vega13.C00.N3312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x21b43598165057f20c,0x110201000111,[.raw 2 0x35fdfd5 21 0x13a020a380a370536053414240219061802121411]⟩,⟨2,0x13220426170e91703e,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x1554e83fb5b2e60826,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053a0a38053705350a32052d0a2c0a240a23061904161417]⟩,⟨2,0xd2809c9376e7fb776,0x1001210111000,[.raw 2 0x1f7757f 21 0xa380a370536053414240219061802121411013a02]⟩,⟨2,0x1787869b4bc1e98104,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0x1e6b330b2c68bb746,0x1021010111000,[.raw 2 0x1f7757f 25 0xa380a370f360a3519340a320a300619021802122815013a02]⟩,⟨2,0x1c2755d406c7d9b4,0x21010111001,[.raw 2 0x3f7757d 8 0x134020004013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3312.length) := [(0x5038c638f6faf91bda,2,55),(0x111f79d3f7aa0e36,3,40),(0x117c76e350deaf4774,13,56),(0x19a483026b84f9cd78,14,47),(0x25c077ca9a1947c260,14,54),(0x4eedcf6723aed0c344,14,55),(0x273c074f493aec5774,17,43),(0xbc1ec2339eddcb906,17,47),(0x2432a2743cda8d9f3a,17,56),(0xdebc9c5408cf26478,18,25),(0x315ddc7701103a7746,18,46),(0x88aad9a16852f17c0,18,56),(0xfab9def7cb6fa9dbe,19,48),(0x3e588943659a797788,21,36),(0x2276f6c7767f385f5c,21,45),(0x5db409d679c8db504,21,47),(0x16b43c42a22d8e3e74,21,48),(0x9f417c69a7f3a940e,21,55),(0x26d12e0a35a258378,22,22),(0x1720ef14a7964742a0,22,25),(0xe134ea626b1855a50,22,35),(0x2f1725f9e4dbfcc8a,22,46),(0x4238a183b09c63532,22,48),(0xf24a152707e6cb82e,22,58),(0x2e48d864d04e691f2c,23,52),(0x397b0cb7c0b2a8dfe,23,53),(0x5278db9ebf0c427f4,24,24),(0xa4eff5ee395f8cf70,24,47),(0x2b9ee8c02a04b7c004,24,49),(0x24f010e1f50b213baa,24,50),(0x20043a05070c8d7554,24,52),(0x4750c0b74958b8a036,24,54),(0x30156bd811f06da610,24,55),(0xb6140759f47c01c40,25,25),(0x540a242d64d053d4,25,28),(0xc34ab323b6c56a7a0,25,33),(0x6fa08ee7fee7f0efc,25,36),(0x7d7bb8bbc7e7aa74,25,40),(0x77b5632d5acb81dce,25,45),(0xb94d2742e0ca02a14,25,48),(0x4bfeeda676c54f0ea,25,53),(0xb0f393d86c14e0934,25,56),(0x1e494f8e93a48f2bb8,26,35),(0x275e3171b1d2f67c44,26,45),(0x1116869e56b0c05d20,26,48),(0xde2bf951e2a38641c,26,49),(0x58b492936a792cb6ba,26,55),(0x5655d9e1c3c5e0916,28,48),(0xc50be3920d311aed4,29,29),(0x3e8fff81ceef290d2,29,43),(0xe09b135e3aedd2c60,29,49),(0x1f36a88c6c5d69bab4,29,53),(0x8d9f890f9638611cc,30,48),(0x5685d59f70577c978c,31,36),(0x14c6395d6a7c2ec478,32,36),(0x2f557ec0bd23a12c56,32,47),(0x37004ea8317d6c3234,32,48),(0x72e72be499ca41c9c6,32,55),(0x7d49f74d6013bdb8a,32,56),(0xcae0076a1491c2a228,33,35),(0xa01171e29b5686c7dc,33,36),(0x50b75d7141c867bd90,33,45),(0x23081b44f52502792,33,48),(0xb7b435f2eb5a2abf4,33,53),(0x1e4303f02c05ed1ca6,33,54),(0x35fd52696d517f3750,33,55),(0x97cf38dfec38e27ee,33,56),(0xd91f6f462baec13dfa,36,53),(0x42eb06e5d281f6d524,36,57),(0x1585160a4b224e624,38,52),(0x29d8f78922c6f68d,40,46),(0x289a25653273119bb,40,56),(0x9b6fd5565dc6a3e7,41,48),(0x35b017c584347a028,42,45),(0x627415ab86ee49210b,43,43),(0x1899826b13a2b46707,43,47),(0x4d43eb112fc2594d61,43,49),(0x1c4439be1fbfe8b6c4,46,54),(0x4209612a466868389d,46,55),(0x157841ba91ee365d58,47,50),(0x1b0314223306585dbc,50,52),(0x85ff8f1d25adb7c46,53,53),(0x7497d0864fc4dd6671,53,54),(0x666e40eaa40ae38cf9,53,56),(0x366a7328a3d22c9c25,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3312

namespace W113Vega13.C00.N3313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x712be50f58626999ba43de6,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d02013a020004]⟩,⟨2,0xb0b68e5160660a05f8933c,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013a02]⟩,⟨2,0x6ecbb0b0349c0a2b86beff4,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x41f68eceb9b714d0adf594,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c39012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4d5c4be6ae0266c3a4e429a,0x1001010121000,[.raw 2 0x1f7777f 17 0x13a020532052b0421021d0219020e0a0d]⟩,⟨2,0x7541069b105e728b0ecf314,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a380a3705350532052d052c14240a230419021604151417]⟩,⟨2,0x8a43c82db72be3ec5d4ea8a,0x110100021101,[.raw 2 0x35dff5d 21 0x12e02053a05340a31052d052c052b081902180f11]⟩,⟨2,0x297057393e5bd1892ed9fa8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013902]⟩,⟨2,0x4d6a887c0e11b7885de33f2,0x1001010112000,[.raw 2 0x1f775ff 8 0x13a02012d020004]⟩,⟨2,0xc3f0d78ed75027d0f6272f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0x4783cef5e065e0b99823d42,0x1002101111000,[.raw 2 0x1fdd57f 8 0x138020137020204]⟩,⟨2,0x317634c3e0974feb1e53dc,0x1211011000011,[.raw 2 0x1d75ff5 27 0x193714360f350a321e31232c0a19081702160612040e4b17012b02]⟩,⟨2,0xcf0df68b5d9d41faebaa916,0x120101001110,[.raw 2 0x37ddf57 25 0x12d020a3a05380a3705350f320f2e0a23021d061902151415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3313.length) := [(0xaa7f3410c2d2147711a726,0,40),(0x4c4445fd0b1db54f688a7d2,13,45),(0x3799c633ab3dcb27b3a1b8a,14,49),(0x32faa31179752ed8b6e20bd8,14,55),(0x1c65fb09a6e3fe14257f53c0,15,46),(0x3e0c8ed5b1c319ed0ad2470,16,25),(0x1e2d21c67045d8b5dfb68f9e,17,43),(0x35a2b3bde007d3115c1802a,17,47),(0x6ee24617af8e17c3be50560,17,48),(0x228167d0011b6b53174aaf1a,17,49),(0xbd2865a87481a4c7392cbde,17,55),(0x413083c5eb1a3b36977cd4c,18,29),(0x41fadcfb7f7b0618c0ea936,18,48),(0x7bf6da5c648ce59dd9587e4,18,52),(0x4bcb2f0decaf56f4edbac24,18,53),(0x621e4260af72f9b35d81236,18,58),(0x2d6a77fc378f5d43358dd30,19,25),(0x2014f1aec8882af9d5eb08c,19,29),(0xced8088bd13baf3d9a297b4,19,53),(0x13ca0fc76430b46d3a6ffaa4,20,35),(0x4d29d840329381a53a54dce,20,53),(0x15adc9e888570d5e7eb0c68,21,29),(0x2c8ef25f70d55b063cdb8bc,21,36),(0x2f24bf5199cf147e458afa2,21,55),(0xabbf7df02f754f7ef15ae8,22,24),(0xaeefe778d1e671e9d834f24,22,25),(0x1d09778c4e391fdb5e44ab8,22,32),(0x4f43a95893c2cae17dc944,22,38),(0x174369e26abe752633d41e28,22,43),(0x1ba55078637beeebdf70aa44,22,46),(0x185699808cf530a83046bc2a,22,48),(0xbeca01f3b5ae1bdab3a3b9c,22,50),(0x5af3486e0df72de8d8f7f0,23,52),(0x154d865942c1c2f84ebbc812,23,58),(0x4b4c8a10ca7570ab4db178e,24,50),(0xeee841eac5bcb72c60761f4,24,55),(0x6628ddfe30258d3041e48bc,25,29),(0x1c7c34de2445c7336aa25dd0,25,36),(0x8a92e78a7590f209e2e1c0,25,41),(0x3b8cb9dca3f732dc080b2dc,25,45),(0x35ada2ea0a96d72dd1fc2e6,25,56),(0x2121124f4e3514fda7b039f8,26,35),(0x182d8a275b7914a46fe4ee2e,26,43),(0x12933363bc24775c223c2676,26,49),(0x33f778b94fd39719075d9ca,26,50),(0x60be59c79283251eba322ae,26,54),(0x2b386d14169af2d9be895cc6,26,55),(0x17ba0bc44066391acfa8dd9a,27,50),(0xfb2737d35a4ed072ad50c54,27,55),(0xe85cd0c6b89fac390b7ad8c,29,32),(0xefb4c98e0ba28514f077e40,31,50),(0x88d8a6275c1438006dd9824,31,57),(0x3d8d01d6c8f7f96454820bac,32,36),(0xe0fa9f968163a9d2e535cc4,32,43),(0xd7f54f1b3ea8ce5a3f515d6,32,45),(0x16d528e1bdbfb71f568fde6e,32,55),(0x3cb478b6ba16b6e87ee9278,33,35),(0x1c4224c940fd34b24df2f65c,33,49),(0x1ff56affdd8f015ae004f316,33,55),(0x1b6207689862c42c7b401ba,35,41),(0x2b0fecec77ac3c9b78e6798,36,40),(0x4d19aa98432a4d28f97d4e,38,46),(0x1d50a3ad6db170f440c91f7,38,47),(0x55f1ed511bfeabb3fa62bd,38,50),(0x18a8dbd58435fc4b478bf86,38,55),(0xc99c1ad668d48d497424bf,39,48),(0x197e82126d4d2affea3dd8a,39,50),(0x30d3a16c3b90af2cfb32bd3,40,46),(0x3001c2bde0fbeb0e63a8537,40,56),(0x178cc9daa30be3b3047b6a,41,45),(0x114cc348243e8334d75a8ad,41,56),(0x1081713944b8dbfbe33e77a,42,43),(0x1eab90f9113e9321eef05f95,43,43),(0x1126071f5f852306791f87b,46,51),(0xd5007cff15edfe75c62f01d,48,53),(0x7fd904ff6b955840277e293,48,54),(0x2613a5aed2f9542cbd49ab4,49,53),(0x5b0fee6cd971df4c123e4fa,51,54),(0x6646d7ad692cab85875c3a2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3313

namespace W113Vega13.C00.N3314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x143c941ba7266fd7d10cc6,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d020f391e370a360f3205300a2e0a2b0a24021d0a1a181904134119]⟩,⟨2,0xc1b4815cf0d1467788b6a,0x1001200111000,[.raw 2 0x1f7f57f 17 0x139020532052b041f021d0219020e0a0d]⟩,⟨2,0xad1f3eac4f680bee26fc0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012c020204]⟩,⟨2,0x3fac0cd6f602ba5d057e6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020204012c02]⟩,⟨2,0x152428f3234af1c803cadc,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3905350532052d0f2c14240a230419021604151415]⟩,⟨2,0x1e9854543375813953597c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02193714360f350a321e31232c0a19081702160612040e4b17]⟩,⟨2,0x139fe883302d0909c3a526,0x1001010110021,[.raw 2 0x1f775fd 29 0xf391e370a360f3205300a2e0a2b0a24021d0a1a181904134119012d02]⟩,⟨2,0x3dd0208fe9ae3ab62e8b4,0x110210000111,[.raw 2 0x35f7fd5 10 0x1370224020206013802]⟩,⟨2,0xbdf11459c474c6ff3aa9e,0x112011000111,[.raw 2 0x35f5fd5 8 0x12c020204013902]⟩,⟨2,0xe93889097b9492114af8e,0x120101001110,[.raw 2 0x37ddf57 23 0x12d0205390a370a3505340f320a2e052b081902151413]⟩,⟨2,0x97b1c96db8ee13ebb97d6,0x1211011000011,[.raw 2 0x1d75ff5 27 0x193714360f350a321e31232c0a19081702160612040e4b17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3314.length) := [(0xa4d408ebde54abc3446aa,2,42),(0xd2900f1a0f0549500df4,6,40),(0x3fe911879295e68163928,13,46),(0xb45dc340bce44f8b90a3c,13,53),(0x51b70f8289da33dda220a,13,55),(0x12c9fd81858b99931bf82,14,43),(0xed77f732e96f8b6e684ce,14,49),(0xa264abbbbaaac67511106,14,54),(0x6b595603f87050e433615e,14,55),(0x25e5427f77c235ac326ac0,16,46),(0x2e9d04b24a60649c26b1c2,17,49),(0x1b136b8865858baf01f624,18,24),(0x1d83e8ed844cbc19078730,19,46),(0xc10601d56be010e3d8fc0,19,54),(0x1e287d4788cf7270249ef6,21,50),(0x1cfbebb3964d81d771acd8,22,24),(0xf0ad5e10ba9c48cc0d27c,22,25),(0x96c0e67f7b173c8a20d70,22,33),(0x162012ce56659505116da,22,49),(0x74cc6a8e9822d820aa774,22,54),(0xc3dcaa0a463131bf1a604,23,36),(0x1923a89a125bca19b8dc62,23,56),(0x3d771760324d5570f1a434,24,35),(0xe78dec8c2fb53bd676896,24,50),(0x596fd49e9ae0f84d73a070,24,55),(0x19ca79ac4394746d9feca0,24,57),(0x72c6f5ab9ff7cf2853a8c,25,41),(0x15bb3da8d710b79537eb50,25,48),(0xd69e7154366ab3f312a56,25,53),(0x1b1314112fe63a53e0d55c,25,55),(0x8c18edf9e39cbceb0ecad0,26,35),(0x2b410d04a4214b7defae0,26,43),(0x1d5db8c5175dd07c483892,26,46),(0x39ec8dc4f858a0e2457a2,26,49),(0x76076db5395d5577bdae8,26,50),(0x10a7f1ca26d14fa739fbc6,26,54),(0x362df98ab17fd7153d06c,29,31),(0xc8c11dee9902fbccab518,29,32),(0x8daa3a20e2b89ede2980,29,33),(0x3e3b711520c1daeb387c34,29,35),(0xbd5bdfb2242768daf67ea,30,50),(0x33577f511513abe77640a,30,52),(0x959b0f955333d46da2b4,31,31),(0x337892a5da6fe6f03f655a,31,45),(0x4191daeab7ad0ce6b8c07c,31,46),(0x387b867ccd6e1a5f9f445a,31,50),(0x2dcfa0f70dd2e85a8ca74,31,52),(0x23f48dc17bfad26a380a5c,32,34),(0x716d14c9fc203bf7ecfc7c,32,35),(0x2b1dcc729264e43955e960,32,36),(0x4c67c9c6de6fc28d39714,32,45),(0x5584ab2b66d5e864427cc,32,50),(0x2e8399e10fb7c6aafacf0c,32,55),(0x225a78a7eb31e3383b4b94,33,36),(0xb5dfcb8c7f4d410d9512,33,40),(0x2159bd0a805c73768bf02,33,49),(0x62b91e548d14831c298f4,33,53),(0x3f9a3ad563c3e627b21e1a,33,55),(0x3bf7e33675a0f444d4dd92,33,57),(0x2420461d7ad9112f4e8d74,35,43),(0x81df702b10e27f1463e42,36,38),(0xef1bba13df56ca76e6b86,36,52),(0x6d1ec19652fc9415407f9,38,57),(0x33001503f46135600c445,40,45),(0x59575ecfa6fc19019e105,40,46),(0xd6ced1ef1e40e7eda09b,40,52),(0x41cc2554eaf546b8b2923,41,46),(0x26955e6003166383a0b1b,41,52),(0x19b8b498ced2b62121dc5,42,43),(0x254d7032a8f1af4f5fcf4,42,45),(0x10e37c9ba03cf7dac5ad3,42,52),(0x6d8c16d90ef35ff7181dc8,43,43),(0xbc265281d38cccf6d57ed,46,51),(0x2290edc69bc9f24556274b,47,50),(0x150f38b68c42ac5801426c,48,48),(0x3a43771cc7ec23dcba7a23,50,52),(0x2149bef49f4298c8815dab,51,54),(0x22d0e5cdc8f6e3eb381766,53,53),(0xb5f801fa004f6791ceb15,53,54),(0xb635d423b61950fef0fcf,54,54),(0x861ce1250cd06081f6820,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3314

namespace W113Vega13.C00.N3317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,22694,0x100100121100,[.raw 2 0x37df75f 29 0x12b021438143705340a320531052e0221041d10190218040e020d2319]⟩,⟨2,0x2bd79,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e407,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,29274,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0214380a360f320f31052f192c0a240a230c190e1604122817]⟩,⟨2,0x2d804,0x110101021000,[.raw 2 0x35ddf7f 17 0x138020532052b021d041a0219020e0a0d]⟩,⟨2,51927,0x120101011000,[.raw 2 0x37ddd7f 19 0x1380205320a22021d021a02160215020e0f0f]⟩,⟨2,7429,0x1001010102110,[.raw 2 0x1f777d7 10 0x12f0201380136013306]⟩,⟨2,47497,0x110101012000,[.raw 2 0x35dddff 10 0x1380201360133012f06]⟩,⟨2,1421,0x110101012001,[.raw 2 0x35dddfd 10 0x1380136013306012f02]⟩,⟨2,0x1bce6,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f02143814360f32142e0f2c28243c230613020e020d2815]⟩,⟨2,3424,0x1101112000,[.raw 2 0x3f5d5ff 10 0x1380136012f06013302]⟩,⟨2,34075,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x30769,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1330201380136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3317.length) := [(4924,0,0),(9101,0,1),(9731,0,2),(9839,0,3),(10126,0,4),(9372,0,5),(9825,0,6),(8678,0,7),(9049,0,8),(9239,0,9),(9314,0,10),(9388,0,11),(10997,0,12),(4953,1,1),(9354,1,2),(9128,1,3),(10313,1,4),(9098,1,5),(10015,1,6),(9518,1,7),(9611,1,8),(10519,1,9),(8414,1,10),(9698,1,11),(9329,1,12),(4362,2,2),(9694,2,3),(9554,2,4),(9887,2,5),(8854,2,6),(9898,2,7),(9513,2,8),(10281,2,9),(9804,2,10),(9176,2,11),(8278,2,12),(0x3f71a9,2,36),(4903,3,3),(10110,3,4),(9412,3,5),(9805,3,6),(8679,3,7),(9050,3,8),(9232,3,9),(9333,3,10),(9349,3,11),(10995,3,12),(0x501245,3,50),(5307,4,4),(8452,4,5),(8949,4,6),(9535,4,7),(9549,4,8),(8742,4,9),(9006,4,10),(9766,4,11),(10942,4,12),(5052,5,5),(9595,5,6),(9554,5,7),(9537,5,8),(8946,5,9),(10307,5,10),(9438,5,11),(9276,5,12),(4069,6,6),(10779,6,7),(9999,6,8),(9520,6,9),(10260,6,10),(9499,6,11),(7690,6,12),(0xfbdb6,6,50),(4625,7,7),(9601,7,8),(10235,7,9),(8686,7,10),(9771,7,11),(9387,7,12),(4822,8,8),(10130,8,9),(9050,8,10),(9637,8,11),(9021,8,12),(4088,9,9),(9658,9,10),(10133,9,11),(9705,9,12),(4966,10,10),(9193,10,11),(9858,10,12),(4776,11,11),(8927,11,12),(0x3fc712,11,54),(4977,12,12),(0x8c40a,12,54),(0x4a91c,13,47),(0xb51b1,14,36),(0x41732,14,47),(0x43303,17,47),(28282,18,24),(57402,18,25),(0x1ad23,18,26),(0x2b765,18,33),(0x25259,18,43),(0x5c1b2,18,46),(83784,18,52),(76694,18,54),(0x931c8,22,43),(43970,23,25),(0x23b61,23,56),(0x3dd8d,24,34),(0x71cc1,24,35),(0xf6862,24,36),(0xa3d54,24,44),(0x94db4,24,47),(7383,24,49),(0x6598c,24,54),(0xd4eff,24,56),(4402,25,25),(0x12b8cc,25,36),(0x20ae0,25,54),(0x18e1ca,26,36),(0xf964a,26,47),(0x287f3,28,56),(60249,29,31),(0x32f75,29,44),(0x4946d,29,56),(0x8a837,31,34),(0x1ed34,31,56),(0x99884,32,56),(60994,33,43),(0x116e97,33,44),(63205,33,56),(0xefcbb,34,43),(0x7b4d6,35,43),(0x249604,36,46),(0x1150a0,36,48),(0x1a668b,36,49),(0xf5f14,36,52),(0x6ca18,43,43),(0x48879,43,45),(0x317bc,43,48),(0xf8e02,43,49),(0x2d2e8,44,45),(42815,44,46),(2607,44,52),(0x19672e,44,55),(0x2529b,45,49),(0xe3003,45,50),(0xd756a,45,51),(0x116dd5,46,47),(0x5b684,46,51),(0x8c811,47,48),(0x14ecd3,47,49),(0x37665,47,53),(0x36f2d,47,54),(0x4028c,49,49),(0x9bca7,49,54),(0x532be,50,50),(0x1ee16a,50,54),(0x865a6,50,55),(20654,52,56),(0x249cb,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(519,![10,-39,4,10,-30,33,-3,-19,-17,-14,40,-18,7]),(22419,![2,1,-2,2,0,0,-4,2,0,0,2,-1,-3]),(649,![17,7,-24,17,2,0,-40,22,5,4,16,-6,-32]),(1964,![24,-2,-8,24,32,-13,-17,-15,-12,-9,-4,-6,40]),(2490,![2,19,17,2,-18,-12,-8,14,11,-40,12,11,12])]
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
theorem conclusion : AffineWireTree.Solves t3317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3317

namespace W113Vega13.C00.N3323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3ea9a,0x110101000210,[.raw 2 0x35ddff7 10 0x13902013d0138013506]⟩,⟨2,0x21163,0x110210001110,[.raw 2 0x35f7f57 8 0x13a020136020c04]⟩,⟨2,0x27a39,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x38166,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,40320,0x1110210001110,[.raw 2 0x15f7f57 8 0x13a020c04013602]⟩,⟨2,40563,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a0223020c06013602]⟩,⟨2,0x1bc79,0x110101210001,[.raw 2 0x35dddfd 14 0x13b01360135022402230a012f02]⟩,⟨2,21049,0x1120101011001,[.raw 2 0x17ddd7d 12 0x13502240401390138013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3323.length) := [(13128,0,0),(26303,0,1),(26303,0,2),(26078,0,3),(26116,0,4),(26216,0,5),(25825,0,6),(25808,0,7),(25548,0,8),(25832,0,9),(25910,0,10),(26302,0,11),(26106,0,12),(13019,1,1),(25680,1,2),(25899,1,3),(25871,1,4),(26329,1,5),(26456,1,6),(26131,1,7),(25999,1,8),(25577,1,9),(26147,1,10),(25907,1,11),(25935,1,12),(12530,2,2),(25356,2,3),(26092,2,4),(26386,2,5),(26754,2,6),(26149,2,7),(26540,2,8),(25779,2,9),(26157,2,10),(25619,2,11),(25757,2,12),(12178,3,3),(26974,3,4),(26112,3,5),(25902,3,6),(25543,3,7),(26442,3,8),(26650,3,9),(25736,3,10),(26026,3,11),(25749,3,12),(0xd1abd,3,14),(0x1c0cc0,3,50),(21841,3,52),(0x129567,3,53),(12730,4,4),(26096,4,5),(26396,4,6),(26389,4,7),(26004,4,8),(25514,4,9),(26288,4,10),(25880,4,11),(26145,4,12),(13087,5,5),(25767,5,6),(25793,5,7),(25555,5,8),(25840,5,9),(25910,5,10),(26332,5,11),(26073,5,12),(12602,6,6),(25635,6,7),(25557,6,8),(26511,6,9),(25737,6,10),(26511,6,11),(26171,6,12),(0x2e581f,6,52),(12916,7,7),(26101,7,8),(26544,7,9),(25868,7,10),(26136,7,11),(26002,7,12),(13032,8,8),(26558,8,9),(25992,8,10),(26136,8,11),(26207,8,12),(12977,9,9),(26354,9,10),(25606,9,11),(26022,9,12),(12949,10,10),(26156,10,11),(26018,10,12),(12909,11,11),(25898,11,12),(0x16ef66,11,57),(12976,12,12),(0x7767c,12,55),(0x1f557,12,61),(0x56b42,13,45),(487,13,55),(77561,14,29),(47705,14,34),(0xa4e00,14,36),(0x947f2,14,45),(95402,14,55),(0x5f4e8,18,46),(0x39880,18,53),(0x781d4,18,57),(10654,19,57),(0x743da,22,53),(4370,23,52),(7364,24,47),(0x5a634,25,44),(23424,25,47),(0xb5b39,25,51),(62503,25,52),(0x51fae,25,59),(85848,28,53),(8501,28,57),(0x104096,29,35),(0x4ff9c,29,53),(0x3b5d1,30,57),(0x18701,31,52),(49597,31,53),(0x1d5d8,33,53),(78558,33,59),(0x37d7e7,34,35),(0x2d7af3,34,43),(0x537f7,34,46),(2936,34,57),(0x4d6279,34,61),(0x176fc2,35,36),(78552,35,51),(0x1b8217,35,55),(0x215f17,35,57),(0x786a5,36,44),(0x4decf,36,50),(0x3c65bc,36,53),(36313,36,54),(0x6c66d8,36,57),(0x55bcdc,36,61),(29465,40,46),(39594,40,54),(0xa7b61,43,45),(0x7e2b2,43,52),(0x76008,43,53),(0x8c69d,43,55),(0x19d0e6,43,57),(0x1cd436,44,46),(93889,44,48),(0xe86d7,44,52),(0x2a39d4,44,57),(0x7b49c,45,50),(0x219d6,45,59),(0x102b31,45,61),(0xc0bc3,46,51),(70111,46,53),(83675,47,52),(0x31695,49,54),(0x58220,50,54),(0xb1df4,50,55),(0xc5656,52,58),(74100,52,61),(0x8c658,53,58),(0x76c38,53,61),(0x2393a,54,59),(0x32d3d6,55,59),(0x10bc42,57,57),(0x5f2c0,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52607,![3,-3,3,-1,-4,2,-2,-3,1,2,2,-1,0]),(459,![10,-18,-25,26,-28,12,40,23,16,-31,17,-22,-4]),(405,![35,22,2,-8,4,33,5,-18,-37,-40,-6,16,-3]),(5381,![7,-8,-28,-40,17,8,11,-7,15,5,-3,-7,-10])]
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
theorem conclusion : AffineWireTree.Solves t3323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3323

namespace W113Vega13.C00.N3324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9c9ceb38b2287c,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02013d013c013606]⟩,⟨2,0x11b294c6a96bff8,0x120101000110,[.raw 2 0x37ddfd7 27 0x13902143d283414330f320530192e0c1902180617041606123717]⟩,⟨2,0xcdcb0bc9f97744,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b027d3d233623345a32372d03280e1f161e081d50192c16081501ff19]⟩,⟨2,0x1436f1dae7ba70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02013d020704]⟩,⟨2,0x3298ada5c42330,0x1120010001111,[.raw 2 0x17f7f55 10 0x1330201360134013106]⟩,⟨2,0x576e7a309f8cf0,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x246cf5c560bcc,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13802013d0134012b022402060a]⟩,⟨2,0x934c1eda8f76f0,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13c02012c02]⟩,⟨2,0x10bd41982d53c8,0x1011011200011,[.raw 2 0x1d75ff5 30 0x7d3d233623345a32372d03280e1f161e081d50192c16081501ff19012b02]⟩,⟨2,0x128f6c633fc6dc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x13d020704012b02]⟩,⟨2,0x5e8286a98a2a10,0x110101211000,[.raw 2 0x35ddd7f 14 0x13d0134012b022402060a013802]⟩,⟨2,0xa1ce95d18f6a1c,0x110101210001,[.raw 2 0x35dddfd 34 0x283d193b69393c360f340a32692e192b0528018c2401c823021d261901a01b012f02]⟩,⟨2,0x38b629e49e44e0,0x1021010111001,[.raw 2 0x1f7757d 27 0x143d283414330f320530192e0c1902180617041606123717013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3324.length) := [(0xfd5bbfc6310b20,2,58),(0x86308ce332f1690,2,61),(0xc2ddc1389a4ff30,3,14),(0x2f2ccbc58bd8b58,3,25),(0x1e6c647658cf900,3,32),(0x5b046f888e281c8,3,52),(0x4892dca0d53fca4,3,60),(0x3032fb66e11b7a00,6,36),(0x811e6449123124,6,40),(0xec15ee0069b2818,6,61),(0x171989f2c36b8d0,14,36),(0x1344bfee743c724,14,54),(0xd8777f1ce94710,14,55),(0x93aadf6999dbe4,16,46),(0x262cba562f94ccc,17,43),(0x471282cbf25fa8,18,25),(0xe78a444d13c244,18,46),(0x1e9deb6d9de71a,18,52),(0x179ccde4e836494,18,53),(0xcd4ec47e19f99c,18,60),(0x63a9e0d32dc28a,22,52),(0x1ed60662342d046,23,52),(0x1acacc121e6ae0,23,54),(0x56c31c293f3730,24,24),(0xb00b61c9a2760,24,25),(0xc3ead6f9135fe0,24,47),(0x10ddae5b7de7708,25,25),(0x27853027b5cdd8,25,29),(0x17f5db63822f6b0,25,36),(0x15268a104eccb4,25,43),(0x11d307e1fa03ef8,25,46),(0x1025415538caff4,25,51),(0x1e59c1c97afee8e,25,52),(0x167d205d791419c,25,61),(0x2615524ff0e858,26,43),(0x1a75d27223c3fbc,29,43),(0x10f1425861db1ac,29,53),(0x21890e7cdda6c80,30,52),(0x78348f433fda98,31,46),(0x76279bb7c7e5d4,31,52),(0xb1f2a143bebac,31,54),(0x1026227eb168654,31,57),(0x48c5511b553f000,32,36),(0x81ecff274a2532,32,52),(0x35cade1dc25348,32,54),(0x18fe641098e562c,32,61),(0x1a8dc11291e7b3c,33,43),(0x4be563c7e41d4c,33,52),(0x3623f12af9af9c8,34,46),(0x4b01d7144f526d4,35,59),(0x47aa2225af30fdc,36,46),(0x540e312834e7118,36,53),(0xa9755391e2d72a8,36,60),(0x3c72752ad069da,40,46),(0xb8d7ebdbf17c7,40,52),(0x1b0d80ddfca28e,40,53),(0x25a4760a837940,40,54),(0x282cea6859c368,40,57),(0x930938b63f5e,41,46),(0x18ae74874953262,43,43),(0x1d2fcedc95b01fc,43,48),(0x448cca8fde30912,44,46),(0x91ba766d09ba5e8,44,57),(0x1931f9f56927c24,45,52),(0x283f8a9dbdebc60,46,51),(0x124955f21c6079c,46,61),(0x267a6444a2b9b04,47,60),(0x7c985a1083e670,50,50),(0x57c3f6dd91fe958,50,54),(0x4058a0f99cfeeaa,50,55),(0x11a420ca86d272c,50,57),(0x2a24db2744b938,51,52),(0xb1d6aba3f06bda,51,55),(0x2d1a2b8e2a03e0,51,57),(0x223192bbba08d75,52,53),(0x2454b02af7aef6,53,54),(0x25695ccf8ddbaa4,54,54),(0x47ba96ac4ef70ec,58,60),(0x1359c204ea158c4,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3324

namespace W113Vega13.C00.N3325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x23b2d0f6227052f214f8,0x110101000120,[.raw 2 0x35ddfdf 25 0x139020f3c05340533052b1424021a041904180a0c0a030a15]⟩,⟨2,0x454b1b8fe7915472698e,0x110201000110,[.raw 2 0x35fdfd7 25 0x13902143c05340a33052e1e240a2204190a18041702121415]⟩,⟨2,0xa5cc3fe9c3c393c09228,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x67d5a8beb43011ee21dc,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b0201af3c01af3202932d04290b2801b4196e16281504a611]⟩,⟨2,0x36f293aeb7276c82eb62,0x1120010001111,[.raw 2 0x17f7f55 10 0x1330201360134013106]⟩,⟨2,0x3b40b122ba93867de500,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6539e6fee9a0f2927906,0x110201000011,[.raw 2 0x35fdff5 24 0x13c022404012a01290128012701261421141a461801af11]⟩,⟨2,0x721cef52a17a02142ac8,0x110201001011,[.raw 2 0x35fdf75 21 0x13c02240203060532052b021d02190418020e0a0d]⟩,⟨2,0x1d0daa226db6b19d728c,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x6efae05cf896f7482154,0x1001010111021,[.raw 2 0x1f7757d 25 0xf3c05340533052b1424021a041904180a0c0a030a15013902]⟩,⟨2,0x15ce03a55e4b8e594344,0x1001210111001,[.raw 2 0x1f7757d 25 0x143c05340a33052e1e240a2204190a18041702121415013902]⟩,⟨2,0x2ac500f083f3d9f0f668,0x110210000110,[.raw 2 0x35f7fd7 10 0x13b020136020c020306]⟩,⟨2,0x20480df3184ef5f54f90,0x110101010021,[.raw 2 0x35dddfd 27 0x143c053905340530052e0a2b3c240421041d0619060d2817012f02]⟩,⟨2,0x842944c828c96ecc086,0x1112001000011,[.raw 2 0x15fdff5 27 0x13c020c04053c053905360a340a2b041f021b021a02190a181915]⟩,⟨2,0x774d7de2167a0e888006,0x110100201100,[.raw 2 0x35dff5f 28 0x13c0132012b020308012a01290128012701261421141a461901af11]⟩,⟨2,0x2734f69d9ae8ced39f90,0x1001011210011,[.raw 2 0x1f75df5 28 0x12a01290128012701261421141a461901af11013c0132012b020308]⟩,⟨2,0x28e2f3dfa22c2f557602,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13802013c0134012b0224020c02060c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3325.length) := [(0x77829f116177f96141d0,3,38),(0x161084ad96a0619ad292,6,39),(0x3f8da19c6ae4d2309896,6,40),(0x448d344d22b609bb064,6,41),(0xe628734fa65953f8e57e,13,45),(0xa368452b78183bfbf1c4,13,53),(0x41aa5182099e7382bf60,14,23),(0xc89034362711303553dc,14,24),(0x160a2d5b9bfa2f67e3b2c,14,36),(0x220e03a906c7ab5d95ca,14,47),(0x55e329e00e61cb3e22b2,14,49),(0xa1dce456a1593fd6c06a,14,55),(0xa071ccdec9b281627f58,14,60),(0x23aa652fd5e7217f49fa,15,53),(0x39749fee8f38c68de346,15,60),(0x10099dc1c799992952746,17,43),(0x44294fa56581dfff1148,18,46),(0x42387b0506ba370672da,18,53),(0x52974e4f06577ef37cd6,19,53),(0x479a0bba55b92afcebb8,20,25),(0x151908d076f93c81cb36,20,52),(0x3a97f2498e5eb6959582,21,50),(0x38d388c6a77ccc44484,22,25),(0x78145714505f74db864,22,50),(0x3e0f94e44c4a6c821d00,22,52),(0x142ec0f9d75e32158288c,23,25),(0xe42d8da1c057263761ba,23,50),(0x45e743ce8dad12f4e570,23,52),(0x27ad4b853c4e81b9a47e,24,38),(0x99c45362e8deae39108,24,39),(0x17496b5194cbb63a942e,24,40),(0x17b23d839709f32b3ea4,24,47),(0xe90cec48daf3ea7bbfc6,24,50),(0xb980f90b5e8bf27f2a8,24,60),(0x6c076b44c66292510098,25,25),(0x246d5f8a70a9675414e0,25,29),(0x6c0a49786e873981b08e,25,45),(0x9b0e62a8a6de8683c4c4,25,48),(0x2677ecf495782bd1282a,25,54),(0x25d27de02f68ed5600f0a,25,60),(0xd980d60ee4737e5b16be,26,51),(0x330fd8e7324c7c70aa14,27,50),(0x14f09999a0a27c18c606a,27,60),(0x94a272d0c003e5f4edf8,30,52),(0x12b3a6861a6b4c0d4c78,31,31),(0x917fb1cb1ecb3033395e,31,49),(0x7c74102018a4c4113814,31,50),(0xf255a09a36c97d7ec92,31,59),(0x4b9956a2ec895235f3da,31,60),(0x109b857d9ac3353acecb2,32,43),(0x15728366290864440d7d2,32,47),(0xe3fc2377a8d12d641c84,32,48),(0xf3ca0c02d14eb4ed5c6e,32,52),(0x442fe343c7c5b38bba650,33,36),(0x29aaeb287e76aa6d57e0,33,51),(0x259da97960db248468c5c,33,60),(0x99eae0be7a362289942c,36,38),(0x760f45e2c63af00ca6d,38,47),(0x79b5c7ea6731405cab65,38,60),(0x98b6d061ec54632013b,39,46),(0x2bc1ab5702d102fef72,39,50),(0xf440a42c417f13bfd0e,39,51),(0x45a90484b76a6538eb55,40,46),(0xa84d3581e851874349f,40,52),(0x69eb5498b5c5c8f8c1a,40,57),(0x16e4daee1df6793f7490,41,46),(0x40e2ad9e5b3ca681cce0,42,57),(0xd76d8779298a721073b0,43,43),(0x70d0579a860865c63e2e,43,48),(0x144fd80c3e70a226eb34c,46,60),(0xb4ac519300320c1f8847,50,52),(0x1124255a95dc22ca398d7,51,51),(0x13613d4d439bb802f4739,51,55),(0x1af56006de466f7dde11,52,54),(0x9bc0b6083c293ec28ec7,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3325

namespace W113Vega13.C00.N3326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3e32e,0x110102000110,[.raw 2 0x35dffd7 8 0x13902013b020704]⟩,⟨2,0x4ae66,0x110210001110,[.raw 2 0x35f7f57 8 0x13a020136020c04]⟩,⟨2,98835,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a36c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f733,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,29616,0x1120010001111,[.raw 2 0x17f7f55 10 0x1330201360134013106]⟩,⟨2,33913,0x1120101011001,[.raw 2 0x17ddd7d 12 0x13502240401390138013406]⟩,⟨2,39888,0x110101211000,[.raw 2 0x35ddd7f 14 0x13b013901340224020b0a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3326.length) := [(490,0,0),(486,0,1),(1201,0,2),(939,0,3),(709,0,4),(908,0,5),(807,0,6),(791,0,7),(1143,0,8),(1119,0,9),(1050,0,10),(807,0,11),(958,0,12),(1140,1,1),(267,1,2),(1359,1,3),(1431,1,4),(846,1,5),(1287,1,6),(1409,1,7),(119,1,8),(203,1,9),(506,1,10),(1213,1,11),(866,1,12),(550,2,2),(533,2,3),(733,2,4),(1001,2,5),(757,2,6),(648,2,7),(1282,2,8),(1271,2,9),(1069,2,10),(778,2,11),(839,2,12),(340,3,3),(1221,3,4),(977,3,5),(1008,3,6),(983,3,7),(671,3,8),(726,3,9),(749,3,10),(1020,3,11),(744,3,12),(0x5d110,3,50),(541,4,4),(837,4,5),(1063,4,6),(1121,4,7),(610,4,8),(612,4,9),(771,4,10),(1020,4,11),(984,4,12),(0xa5f70,4,52),(438,5,5),(906,5,6),(898,5,7),(952,5,8),(935,5,9),(955,5,10),(906,5,11),(959,5,12),(494,6,6),(1034,6,7),(688,6,8),(722,6,9),(786,6,10),(979,6,11),(893,6,12),(535,7,7),(630,7,8),(659,7,9),(779,7,10),(1074,7,11),(835,7,12),(0x1ae488,7,52),(674,8,8),(1319,8,9),(1137,8,10),(734,8,11),(933,8,12),(643,9,9),(1147,9,10),(756,9,11),(934,9,12),(508,10,10),(801,10,11),(952,10,12),(480,11,11),(955,11,12),(0x2f35e,11,46),(0x2f759d,11,57),(0x2b05a9,11,59),(411,12,12),(56657,13,55),(0x88ca4,13,57),(0x72604,13,59),(0x3defb,14,29),(0xfdf1d,14,34),(0x18a359,14,36),(0xb0ad8,14,47),(0x3a84b,14,55),(0x68734,14,57),(0x13e723,14,58),(0x400f5,15,57),(0x1d525,16,52),(0x4f549,16,57),(0x2b4c0,18,57),(0x6d8da,18,59),(0x484fa,20,52),(0xdaacc,21,57),(57791,22,52),(0x31f5c,24,34),(0x3db79,24,36),(0x57ad0,24,51),(0x36bd9,24,53),(0x10e499,25,34),(0x88d4f,25,51),(89339,25,52),(0x295b6,25,53),(36495,25,55),(91113,25,57),(0x1cf4a,25,58),(0x39a99,26,51),(15342,29,31),(0x553fd,29,43),(0x43dea,29,50),(95362,29,59),(36610,30,52),(0xd6868,31,36),(0x93032,31,52),(51786,31,53),(0x257db,31,58),(0x5f2632,34,43),(0x1d1b73,34,46),(0x38f9b,34,50),(0x108019,34,59),(0x1cd9e1,35,55),(0xea294,36,43),(0x1fad2,36,46),(0x3d2100,36,50),(35354,37,57),(67320,40,46),(57423,41,52),(11954,41,57),(0x2c8ec2,43,45),(0x7c7a6,43,47),(0x6691d,43,48),(0x5a4d2,43,49),(0xc4a92,43,55),(0xdb012,43,59),(0xeb5f9,44,46),(0x8224e,44,55),(0xe8ade,44,57),(0x1b6feb,44,59),(0x1c19e8,46,49),(72486,46,51),(0x21a34,46,53),(0x1007fe,46,58),(0x1cde5c,47,50),(90784,50,52),(0x32a80d,50,59),(0x92d45,51,51),(0x7012c,51,55),(0x78585,51,57),(0x145c60,52,58),(0x4072f,53,56),(0x1d48d7,53,59),(0x5b7dc,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2039,![12,-40,19,-12,-16,2,-11,-14,23,21,12,-9,1]),(2786,![15,2,-20,-40,16,10,-3,-8,-3,3,-2,4,-18])]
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
theorem conclusion : AffineWireTree.Solves t3326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3326

namespace W113Vega13.C00.N3327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x941fe16af7fb54221f0,0x110110001112,[.raw 2 0x35d7f57 12 0x12f012e012c022408013a02]⟩,⟨2,0x8c91d91db2be7603384,0x110110201110,[.raw 2 0x35d7f57 19 0x5380534052b021f021e021d04100f0f013a02]⟩,⟨2,0x11a26806b3463ee6f106,0x110101000210,[.raw 2 0x35ddff7 31 0x13902019b3a1e383c3441331e2e052c3c2b0128241f221a3218160e01d219]⟩,⟨2,0x4c923506c965331e23a,0x110112000110,[.raw 2 0x35d7fd7 10 0x139020704013a020304]⟩,⟨2,0x718d0f707f57e4f61b0,0x100100111200,[.raw 2 0x37df57f 25 0x12b02143a1439143705340532061f04190418040e020d1e15]⟩,⟨2,0x1afc89cac81f657eef14,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4cb8e7ee74c28782ba6,0x110110201100,[.raw 2 0x35d7f5f 14 0x132012c012b020308013a020104]⟩,⟨2,0xd1ed5ced7dce2e95e16,0x110101210001,[.raw 2 0x35dddfd 37 0x1fa3a643964364b3202932e01fa2c4b2b0829072806d22405bc2346203c1d05bc1b012f02]⟩,⟨2,0x916c688d7aefeaa0a8a,0x110101010201,[.raw 2 0x35dddfd 12 0x13a0139012e020708012f02]⟩,⟨2,0x2fc06528afcf90eef6a,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0x3ac56cd0d87e902206e,0x1120010001111,[.raw 2 0x17f7f55 35 0x1330201af3a0293397d3601fa3432324b300128042732243c1d0a191418141702f71b]⟩,⟨2,0x97b94481b63e2691c1e,0x1110010001211,[.raw 2 0x15f7f75 23 0x133020f3a143905360534052c052b021f021a06180f13]⟩,⟨2,0x72df912f995cae5ba62,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x58ab6155af7e3f8aede,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbb064a7ef06bf17e596,0x1001010201110,[.raw 2 0x1f77f57 37 0x12f0201fa3a643964364b3202932e01fa2c4b2b0829072806d22405bc2346203c1d05bc1b]⟩,⟨2,0x7713c1c203c6e6393c,0x1001012110001,[.raw 2 0x1f775fd 8 0x13a020704012d02]⟩,⟨2,0x858c15940ce4933e26e,0x1001010111201,[.raw 2 0x1f7757d 31 0x19b3a1e383c3441331e2e052c3c2b0128241f221a3218160e01d219013902]⟩,⟨2,0xe6856a45af5df1b2ae6,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1320203040f3a0533052f0a2d0f2c142b0a22041d06191413]⟩,⟨2,0x36e7760dda40a7d5d4e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3327.length) := [(0x14cf7bf067c7482d3d2c,3,38),(0x88ade6651614b17c90,13,25),(0x18c0ca74896c877ccbf4,13,45),(0xfa87f4a0195c9faeb00,13,47),(0x2cc6f457731e4ca8ad14,14,45),(0x14dc2755d9d32a40d6e4,16,43),(0x115c4b36511c6c10c5fc,16,58),(0xbd40a3a006bf081ff30,17,43),(0xc2b3394014b48d2506c,18,53),(0x2e87b6f630ecc4d6f2,18,57),(0x22403586c0bf0e792956,19,43),(0x95a1401b7efd43c8148,19,58),(0x6a9a189ca4b73bd4f7a,20,50),(0x20c4d0441ba7b049f8a,20,52),(0x84a32afaa6604ac0384,21,36),(0x469fb1c93421a2302056,22,43),(0x1c1739d75c1256459332,22,50),(0x1c99fe01f17288cf9214,22,51),(0xb3b35e322080fe5acfc,23,52),(0x1097949405cfef3f295c,24,29),(0xa26c02fb73fc581ef458,24,34),(0x27ed1a897778a97dc8c,24,39),(0xc7c2bea51da2dae9a14,24,44),(0x48a416b2d46c8f18494,24,52),(0x1c35eab15674d8a8dd60,24,58),(0x8b1bc5c0b08a2cedcb0,25,25),(0x141abd18ff3178417028,25,29),(0x28e8b3a7d061011214b2,26,51),(0xd951bbbc871088aec7c,27,44),(0x22303849b0921bdca37a,27,52),(0x4db500bb57fb9bbd17a,27,57),(0xdd05642e84a121b2126,28,46),(0x583947e948010e34bfa6,28,57),(0x956b1ac569bfa7db400,29,31),(0x490debc8342e923c01e0,29,43),(0x5773a8c40c5fd5d8281c,29,44),(0x1fb3304fa9efe7deb632,29,46),(0x2c3ac54a777bd9627e4,31,40),(0x2b267adaa2b3a6096354,31,44),(0x3af2ca019bb600a5cd0,31,46),(0x2e513c4b2f9f2a54a77c,31,50),(0x27553e65c63e274141c2,31,52),(0x71892b56d66a558c5e2,31,53),(0x15c770cb773675078028,31,57),(0xca89123e762de74bada4,32,36),(0x1001c9a4533da3835794,32,43),(0x43cecc78ae0b87b6360c,33,36),(0x308bc0b298838a0706e0,33,51),(0xb7ba7318b2bc6c75448,36,38),(0x2339b73d961d54b27f3,38,45),(0x539857916ff47c0cf47,39,52),(0x758ebf85a63b933f5fc,39,57),(0x1110cfb8ddb8e16c856,40,45),(0xb31bc0b1f3bd94a79cb,40,46),(0x3b40af36abf4179f5d8,40,52),(0x31b276fa52a636916f2,40,55),(0xc3fe402d93052a812d,40,57),(0x105d5c3706d8e555ddf2,40,58),(0x3d42b4b0fbdb0ca308f,41,52),(0x81850382f7dea4eea18,41,58),(0xf4636f9e7050519e49,42,46),(0x5c1412b76b7e379dcbf,42,57),(0x4bdf9a48159880b872a2,43,43),(0x60cb2f7e27b01bf158d9,43,48),(0x3612f111b793c5cbf50,43,49),(0x452a22e6a811a23a082f,43,53),(0xa1c99ce426f670ddbc40,44,46),(0x16bba267094fe85d454f,44,55),(0xa7d8893fc3783854633,47,47),(0x15105bfdcdb989c2c5d3,50,54),(0x5c0625a4ab5a6b418000,50,55),(0x1ecc4cfb4e857053255b,51,51),(0x4e5962af72ea803ca473,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3327

namespace W113Vega13.C00.N3331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3956c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x46183,0x110010001112,[.raw 2 0x35f7f57 8 0x13a020136020c04]⟩,⟨2,23156,0x1001010111002,[.raw 2 0x1f7757f 10 0x13902013a0136013106]⟩,⟨2,0x3044e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,33533,0x110101011200,[.raw 2 0x35ddd7f 6 0x13b02013802]⟩,⟨2,23319,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f02013c01360135022402230a]⟩,⟨2,68573,0x1110010201110,[.raw 2 0x15f7f57 19 0x13401330131012f02240223020b020f013602]⟩,⟨2,45702,0x1110210001110,[.raw 2 0x15f7f57 10 0x13c020c020306013602]⟩,⟨2,65269,0x110101210001,[.raw 2 0x35dddfd 14 0x13c01360135022402230a012f02]⟩,⟨2,20771,0x112101010001,[.raw 2 0x35dddfd 10 0x13c0136013506012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3331.length) := [(2532,0,0),(4153,0,1),(4560,0,2),(4592,0,3),(4490,0,4),(5046,0,5),(5033,0,6),(4663,0,7),(5102,0,8),(4582,0,9),(5111,0,10),(4584,0,11),(4451,0,12),(3104,1,1),(5223,1,2),(4525,1,3),(6243,1,4),(5361,1,5),(3708,1,6),(3732,1,7),(3901,1,8),(4359,1,9),(3636,1,10),(5789,1,11),(4476,1,12),(2640,2,2),(4672,2,3),(5174,2,4),(4804,2,5),(3967,2,6),(4280,2,7),(4393,2,8),(5056,2,9),(4335,2,10),(5156,2,11),(5058,2,12),(2652,3,3),(4284,3,4),(3942,3,5),(5105,3,6),(5550,3,7),(4812,3,8),(5245,3,9),(5023,3,10),(4342,3,11),(5234,3,12),(0x8f2b2,3,50),(2848,4,4),(5082,4,5),(3865,4,6),(4261,4,7),(3835,4,8),(4715,4,9),(3841,4,10),(5372,4,11),(5047,4,12),(2719,5,5),(4371,5,6),(4272,5,7),(4386,5,8),(4513,5,9),(4361,5,10),(4886,5,11),(4756,5,12),(3081,6,6),(5726,6,7),(5501,6,8),(4507,6,9),(5592,6,10),(3989,6,11),(4476,6,12),(0x3771f8,6,52),(2652,7,7),(5474,7,8),(4569,7,9),(5318,7,10),(4397,7,11),(4268,7,12),(0xbf1ff,7,49),(2624,8,8),(4969,8,9),(5495,8,10),(4092,8,11),(4960,8,12),(2496,9,9),(4817,9,10),(4896,9,11),(4717,9,12),(2787,10,10),(4189,10,11),(4650,10,12),(2625,11,11),(5159,11,12),(0x3f89c,11,49),(2208,12,12),(30925,13,29),(0x3f306,13,49),(1965,13,53),(0x8630b,14,36),(0x109a1f,14,45),(49204,14,52),(66489,14,53),(0x3a426,18,46),(0x36833,19,49),(53906,22,43),(0x2a03a,23,52),(67879,24,52),(86248,25,29),(0x769e6,25,36),(0x6eb4c,25,44),(0x302f3,25,49),(0x3162d,25,53),(0x5d87f,25,60),(0x221ba,27,49),(0xcb8f6,29,35),(0x3b5e1,29,43),(0x62454,29,44),(0x466fb,29,49),(0x5d009,29,50),(0x23006,29,60),(0x447a0,30,49),(64273,32,49),(0x1c3a3a,34,35),(0x216a3e,34,43),(0x734db,34,50),(0x3f9e02,34,59),(0x1729d2,35,36),(0x79b3f,35,45),(0x1b6f7c,35,47),(0x200c8a,35,55),(0xb7bba,35,58),(0x40413,35,60),(0x589df,36,49),(0x20379b,36,50),(0x9ff0e,36,53),(0x48f65e,36,59),(20613,38,52),(9309,40,46),(44123,40,54),(1107,40,55),(0x39c82,43,45),(0xbc651,43,49),(0x89285,43,52),(0x4da56,43,58),(0x1cca3d,44,46),(0x58437,44,48),(91237,44,52),(0x2103ce,45,59),(0xcfab1,45,60),(68748,46,53),(0x1931d3,46,57),(0x105ee8,47,50),(0x147cab,47,58),(0x915d5,48,60),(0x2b08a,49,59),(0x6ed0d,50,51),(0xfe9dd,50,57),(0x3abad,50,58),(0x24a10,52,60),(0x90dda,53,53),(0xa7616,53,55),(6997,53,58),(0x3fe3e,53,59),(0x13a353,54,60),(0xcf1a6,55,57),(0x330101,55,60),(0x93987,58,58),(0x1612dd,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(717,![9,-40,-17,14,-32,-15,34,26,25,2,28,-24,-4]),(355,![25,-36,30,-17,-25,15,-40,-33,15,29,14,0,15]),(1350,![24,3,-19,-40,-2,36,14,-10,3,-26,1,-9,-16]),(1213,![14,27,-4,-28,-17,-8,0,30,-23,21,0,-23,40])]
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
theorem conclusion : AffineWireTree.Solves t3331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3331

namespace W113Vega13.C00.N3333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xeb8e2bf8523718d6f5ebfc,0x110010000112,[.raw 2 0x35f7fd7 27 0x13d02193c05370a36053114240221021d02180417041406122d17]⟩,⟨2,0x3fb24340eab925088ad0206,0x120010000111,[.raw 2 0x37f7fd5 36 0x13d0202de3c02ac34193202ac3101c830192d0128092764246e1d141850170a1404a61b]⟩,⟨2,0x2c7c372ccb686cc64d5260,0x110101000112,[.raw 2 0x35ddfd7 29 0x233d0a3c05381e361e31052e142d0a24041f021d021602123719013902]⟩,⟨2,0x3b8ecc18c080ea6e9d7382,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201390131012b06]⟩,⟨2,0x1aea06a71dd70526f273134,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201390131012c06]⟩,⟨2,0xbf7ce20e07a10be365914e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390131012b06012c02]⟩,⟨2,0x9d8722042d6986fc558b8c,0x1010110200100,[.raw 2 0x1dd7fdf 25 0x132020f3c0a3a0534052f0a2d0a2c0f2b021d041904131415]⟩,⟨2,0x651223b928e53eade3b8ec,0x1001010111002,[.raw 2 0x1f7757f 29 0x13902233d0a3c05381e361e31052e142d0a24041f021d021602123719]⟩,⟨2,0x1636faf41a8b6d2f2b9a8ea,0x1020110100100,[.raw 2 0x1fd77df 21 0x132020f3c0a3a0534052f0a2d052b061d040d1411]⟩,⟨2,0x11c63585bcbff3215b90dec,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b0201af3c193401963232314b2d01c82c032902270196243223141d4619461602de1b]⟩,⟨2,0x171f041d725090384cc5a06,0x110101010021,[.raw 2 0x35dddfd 25 0xa3d0a3c05340531052d052b1e24061d0219020d1415012f02]⟩,⟨2,0x17d603b78baf4a22c0ea4a,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f020a3d0a3c05340531052d052b1e24061d0219020d1415]⟩,⟨2,0x1022441a654acb2eed6cf5c,0x110101210001,[.raw 2 0x35dddfd 31 0x643d4b3c323619321931192b0229032801962464231e201e1d01af19012f02]⟩,⟨2,0x2345faa29ebe688ab94dc8c,0x120101001110,[.raw 2 0x37ddf57 23 0x12d020a3d0f3c053905340f320a22041d0218040d1413]⟩,⟨2,0x13e43f9778ff70ea867d6e4,0x1010010201110,[.raw 2 0x1df7f57 33 0x13d013c01340131012f02240c0a3d19360a2c0f2b0525021304120211020d2313]⟩,⟨2,0x54b9c3f1cfc3b2051cd734,0x111001210001,[.raw 2 0x357ddfd 31 0x2d3d41362d3519341931052c142b0f256423061d0211020d5519012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3333.length) := [(0x23ee7da682c340c52db1ee0,13,51),(0x14ed106322baf32ea1959dc,13,53),(0x2023844d651c6a2b2be8a74,13,55),(0x117311fb47ce595624631e,14,39),(0x169851e5f8796efab397fc,14,49),(0x111526f952a00b71bcc147c,16,48),(0x33471cd62651be34a0636c8,16,60),(0x201f14cb5ece97b8e7df9c4,17,43),(0x172fc0aa5fd88c6f21a7ea2,18,43),(0x1cc706ccafcdacac6cdb840,18,53),(0x7942f956d3ab979eb0a9fc,18,61),(0x81e175ba976882df764d294,19,43),(0x1837609a86ff96a13beecf2,19,49),(0x141d897e6db352250d0d8c,20,25),(0x27538b9a0157edd4ecd0130,20,50),(0x321ca6be022e8f49982a3f0,20,52),(0x7bd67d8d1f45d4fd00932d0,21,36),(0x2d8341ce384d4dc54519c28,22,61),(0x5b91fd914528879446568,23,40),(0xe69fcd949d65b56d8be872,23,50),(0x240e2b174602bd8fd765874,23,52),(0x3bea11fd037c2ead69bd840,24,35),(0xa616c584ebb901470b057c,24,39),(0xe253ce8d44beba0901b8c,24,40),(0xcf078cd97bb5696d228e0,24,41),(0x212685a40707a67d5ef5076,24,52),(0x2da94055f934dfba06e58b8,24,60),(0x3696ebe202445d034562ca0,25,25),(0x19c752c2a6699e577f5ccd0,25,29),(0x27cb6fd398da6924726cc24,25,50),(0x29b8eed5498dcfb20808bb2,25,55),(0x115165283199815acf6d8b0,27,29),(0x34115ee8b5df2cb5935310,27,52),(0xe0c2793a8b34df2b86ed50,29,29),(0x1226d39ae4824f791877bd4,29,31),(0x50a82939071cda0b00f994,29,38),(0x5ac670732385ba669158e16,29,44),(0x2856f3b0f9444ed20ea8cce,30,50),(0x287caf105aaa4f60d914e04,30,52),(0xfbbdd52e922243f4c3af6,31,40),(0x2f6c2efa173f636368d2862,31,45),(0xab633ee6339b1b4582543e,31,49),(0x362bddccb02ac0d5500123e,31,52),(0x16ea046cde6b03fc838d1fa,32,61),(0x43dca42d03377a84283f810,33,36),(0x306316cecb13359bbafa68,33,61),(0x10aba8064db6659a5c9a590,36,38),(0x8ba2f5264584f7dc4c471a,36,40),(0x1643591cd759aaa5cb0598a,36,41),(0x4cc1cf703991c2920433ff,38,45),(0x2e828032bc671fddce506b,38,47),(0x1063550f20589b6e751d0e,39,45),(0x83c1ebb919b758a7427a64,39,47),(0x185e3a6426413fb1795f7f8,39,49),(0x19b5f0e374744ceb9d901c,39,50),(0x456392d32d047d4bf4edff,39,52),(0xbf08e472eec9a54b51fc93,39,54),(0xd131e1689a639f1cf3b86,39,55),(0x18d13346c862252860784ab,39,60),(0x1fa1e0ee090f562010f54ea,39,61),(0x65bc6ed501061b939012f,40,46),(0x99b7699ed8b5a154c045b7,40,54),(0x354f6d20395f760bd9bf49,40,55),(0x87a983aae7294eb05b718c,40,59),(0xf24254742ca11fdbce4598,40,60),(0x679717528c59acfc772282,40,61),(0x4ee17c38577bd9df1ca6c1,41,49),(0x1a778ff72edd7d4d9d1c15,41,54),(0x8be61b056e0d1c6aa7c3aa,41,59),(0x90c544eb9c5e31241729cf,41,60),(0x94a8597ee4c1974608a4,41,61),(0x51acd12548afbbfdc9b34,42,49),(0x211f51053c398a8ee8d3af,42,52),(0x93022da8900755017e2012,43,43),(0x65dd122f05a4fba5775fbd5,43,48),(0x876900a72b031b623162591,48,61)]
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
theorem conclusion : AffineWireTree.Solves t3333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3333

namespace W113Vega13.C00.N3335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa6184400516cefc08a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013d02]⟩,⟨2,0x8cfbb89ac00eabe03c,0x110010001112,[.raw 2 0x35f7f57 8 0x13a020136020c04]⟩,⟨2,0x17a19cec20625618390,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53e053b0533052b142404190618140f012c02]⟩,⟨2,0x90082e2dc8ae5efec6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb6b9b30d786e5eadd6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x8a604470e5096a32d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16990482777e978b9e,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0201af3e323c4b2d322c052a032802276424461d6419321602ac17]⟩,⟨2,0x66fee7c12ce4a687e,0x111021000011,[.raw 2 0x357dff5 19 0x12c02053e053b0533052b142404190618140f]⟩,⟨2,0xfd0b01b27e554d4f30,0x1001010111002,[.raw 2 0x1f7757f 10 0x13902013a0136013106]⟩,⟨2,0x1b96608c413e44e9e,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x897486fdac85c58562,0x120010001111,[.raw 2 0x37f7f55 21 0x13a02053d0a3c0a340f320a31061d021902111411]⟩,⟨2,0x125112920ee3bdaf7ac,0x110101210001,[.raw 2 0x35dddfd 29 0xa3e19360f350a320531052e142c142b46243223061d040d2819012f02]⟩,⟨2,0x4bf7465784b0a5fa2,0x1011011200011,[.raw 2 0x1d75ff5 29 0x1af3e323c4b2d322c052a032802276424461d6419321602ac17012b02]⟩,⟨2,0xcf4142355702143fd4,0x1020010101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa88bb65a95f8058912,0x1010010201100,[.raw 2 0x1df7f5f 19 0x13e020536052c052b021e021d021a04130f0f]⟩,⟨2,0x3780d93bf6b652099e,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0x1275a038c2c5d6b0de,0x101101210011,[.raw 2 0x375ddf5 19 0x536052c052b021e021d021a04130f0f013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3335.length) := [(0x1b06f8bdcdd9554f530,13,18),(0x14b037c1d94f709d48c,13,29),(0x112fa3ff6cbc1e6f1fa,13,51),(0xeb41181b620fc09168,13,57),(0x157eab604c9a07cd162,13,58),(0x49adc41101a89814bfe,13,60),(0x550b89c38e0f226584,14,18),(0x8574c03a914b8f43e8,14,29),(0x1a0be92df1e6ef3d8f6,14,47),(0x2b6407f2adecbf0e7b6,14,49),(0x172ea1429b4e527b898,16,25),(0x2b464280b66e27a1ec,16,59),(0x5c453c72e3d74632846,18,43),(0x1fdcf802dc5ac2501d6,18,59),(0x1fca52ff32336bbcc8e,19,43),(0x180af64387b7b8b024c,20,24),(0x3b250824f8e015d9dc0,20,43),(0x80462ba49d43e101be,22,44),(0xeab055a35801bd8e0c,22,49),(0x10e63a74bab392cd5b8,22,62),(0x41d83d1ef7ba5a8494,23,36),(0x58617047391539ddc4,23,54),(0x3c1d524840137cfc58,24,34),(0xf347da1cdc43607d70,24,52),(0xa54f0d8914ecdf5408,24,57),(0x22086b8714fa07d399a,24,61),(0x3ea7a1f203b62abf14,25,29),(0xee16ca2e74b154384,25,34),(0x16dbdfceda4c3e85218,25,36),(0xef0138cde8c1d96dc6,25,47),(0x3ca362783af1323b786,25,61),(0x18421adbdfe12b6f094,26,36),(0x2e4020e5451fbc55c4a,26,43),(0x22230ef86e414ba11c0,26,62),(0x12a441412b276d78f8,27,29),(0x253a02a0ebb945ae406,27,44),(0x416d45dc801fcb1874,29,31),(0x3875ac761247dd91ca,29,43),(0x1222ffc78b9ad8eb32a,29,44),(0x3e45cacab13a02e0388,29,59),(0x1081f71d5867ef0e3ac,31,44),(0x3bf2853455927638cc,32,36),(0xad351ed745943e1a5cc,33,36),(0xf2768c9a5c026bcb16,33,43),(0x12c25bef09578958e62,33,58),(0x241309c82b5c44ade06,33,62),(0x11bfde70f58fad36904,36,38),(0x4b23818d01d1edd0fa,36,41),(0x44c69f4318fce5d3a1,38,45),(0x875a89fe907bb5593,38,60),(0x1095cf6243c8b6b621,38,62),(0xbf7d755261e40d9e5,39,45),(0x3eb5b1a321e7ce7e1,39,47),(0x75228d7efb6c46b178,39,59),(0x41fa8ab040455ab722,39,62),(0x214a4520cfd2e27a8e,40,46),(0x5934db594911f148a7,40,54),(0x6a13935b495bc5f0b,40,57),(0x118a6d8f0270d07b30,40,58),(0x15e2268c4947a7eddf,40,59),(0x3ca0e0a51e87157543,40,60),(0xb9f87eaacf1750e0d1,40,62),(0x9c8ba2c7f6cbde685,42,54),(0x2513ba4c4b019aa9f26,43,48),(0x2d58737f938167d0279,43,53),(0x54807c4aeca38889f80,44,54),(0x6f31c1a512fb84903ef,44,55),(0x23deed2e23a4efa9bcf,45,52),(0x2293dd6bf0dd97b54cc,47,47),(0xd36a39a8928855499e,50,54),(0xe39b74d16dd119bf04,50,56),(0x62d10636c30cfa9a552,51,62),(0x31e079222a696b9a68,52,61),(0x12b184b5c2e432e682a,53,58),(0x2027b1a83ca990dd82,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3335

namespace W113Vega13.C00.N3336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,31419,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0136013106013902]⟩,⟨2,0x2a7e9,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013d02]⟩,⟨2,0x1a761,0x110010001112,[.raw 2 0x35f7f57 8 0x13a020136020c04]⟩,⟨2,0x287af,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,32267,0x1001010111002,[.raw 2 0x1f7757f 10 0x13902013a0136013106]⟩,⟨2,0x3488c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,50652,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,1838,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,7084,0x110101211000,[.raw 2 0x35ddd7f 16 0x13c01340131012c012b02240c013802]⟩,⟨2,0x34140,0x1010210101100,[.raw 2 0x1df775f 8 0x132020304013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3336.length) := [(2258,0,0),(2367,0,1),(2425,0,2),(3437,0,3),(4237,0,4),(3444,0,5),(3255,0,6),(3572,0,7),(3128,0,8),(2945,0,9),(3620,0,10),(3446,0,11),(2942,0,12),(890,1,1),(4824,1,2),(4844,1,3),(2470,1,4),(3123,1,5),(3300,1,6),(4087,1,7),(2717,1,8),(3018,1,9),(4061,1,10),(2969,1,11),(6895,1,12),(0x49a553,1,58),(2051,2,2),(3160,2,3),(2294,2,4),(4039,2,5),(3760,2,6),(3435,2,7),(2647,2,8),(3004,2,9),(2777,2,10),(3293,2,11),(4893,2,12),(0x8a41f,2,49),(0x17be39,2,52),(0x1b24c4,2,58),(1192,3,3),(3440,3,4),(3679,3,5),(3356,3,6),(2799,3,7),(3895,3,8),(3808,3,9),(2657,3,10),(3769,3,11),(1507,3,12),(0xaa3be,3,50),(1975,4,4),(3580,4,5),(3635,4,6),(3719,4,7),(3101,4,8),(2818,4,9),(3699,4,10),(3343,4,11),(2753,4,12),(1603,5,5),(2716,5,6),(3205,5,7),(3227,5,8),(3493,5,9),(3275,5,10),(3431,5,11),(4671,5,12),(1481,6,6),(2958,6,7),(4399,6,8),(4301,6,9),(3532,6,10),(3512,6,11),(2314,6,12),(1368,7,7),(4130,7,8),(4167,7,9),(2982,7,10),(3780,7,11),(1770,7,12),(1614,8,8),(2918,8,9),(4250,8,10),(2822,8,11),(3264,8,12),(1408,9,9),(3921,9,10),(2835,9,11),(4015,9,12),(1590,10,10),(3662,10,11),(800,10,12),(1544,11,11),(4642,11,12),(1528,12,12),(0x35c4c,13,45),(0x364cc,14,36),(0x38160,14,45),(0x4259d,14,47),(78319,14,52),(0x4ff2f,16,58),(24006,20,58),(0x11f7eb,24,34),(0x5e467,24,45),(0x5b2eb,24,47),(0x8f090,24,50),(0x3c15d,24,52),(25887,24,58),(0x7b388,24,60),(0x20736,25,29),(0xbed19,25,34),(0x27b25,25,45),(0x3704b,25,47),(0x82c00,25,49),(0x564da,25,52),(0x96e66,29,43),(0x3ee9e,29,49),(0x1b954,29,54),(16993,29,56),(68722,29,58),(0xa3736,29,59),(64481,33,58),(0x1468ee,34,43),(44657,34,58),(0x753e5,34,59),(0x7c1a3,35,36),(0x33dde6,36,50),(0xd6f9c,36,52),(0x12b741,36,54),(0x311231,36,56),(0x5642f7,36,59),(0x20cefc,36,60),(54920,39,59),(0x2a21b8,43,45),(0xe7865,43,50),(70300,43,52),(53047,43,54),(0xb0865,43,58),(0x2d47af,43,60),(0x102046,44,45),(0x3cfd0,44,46),(0xcd8c6,44,48),(0x1a65ae,44,54),(0x2a2b43,44,55),(0x6d5f3,44,60),(0xba953,45,49),(35453,45,50),(0x16c64d,47,50),(0x1e988e,47,59),(0xc7ecf,47,60),(0x9ae3a,48,58),(0x7713d,49,49),(0x3e499,49,52),(0x169e93,49,54),(0x3f471,49,55),(0x6f511,49,59),(0x5d51e,50,51),(0x2fc4f,50,58),(0xc954d,50,62),(0xbcd35,52,54),(0xe8ac4,52,59),(0x1e28d,52,60),(0x28355,58,58),(0x8e226,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(633,![4,9,27,-15,2,14,-25,-38,9,24,-34,40,-32]),(1252,![5,-40,24,16,11,-16,-28,-3,11,10,8,4,27]),(578,![10,40,9,-23,18,-8,-26,-29,21,27,-21,12,-33]),(1279,![40,-38,-37,2,36,-7,-5,4,4,-7,14,1,-35]),(0x211c3,![0,3,0,-3,-1,2,0,-1,1,0,-2,1,-4]),(485,![1,-28,-1,28,6,-16,3,10,-10,-3,23,-13,40]),(616,![12,9,22,-8,6,16,-29,-16,-18,-5,-27,17,40])]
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
theorem conclusion : AffineWireTree.Solves t3336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3336

namespace W113Vega13.C00.N3337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ebc9ea4766b89113ef748,0x110010001112,[.raw 2 0x35f7f57 8 0x13a020136020c04]⟩,⟨2,0x34233d71d6e020bc6cae4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x4fe73804eda72f87c5abec,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a3b053a0530052b021d04190218020d0f11]⟩,⟨2,0x3209843b62555211189b2c,0x1001010111002,[.raw 2 0x1f7757f 10 0x13902013a0136013106]⟩,⟨2,0x1371f5d757ebda71e275fc,0x110201001110,[.raw 2 0x35fdf57 27 0x12d02463b2d360f321e2e0f2b01284624021d1a18040e140d6417]⟩,⟨2,0x903ea4587dddda87c114,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x57804b0b3d7d62e9bdc2f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26f31aa52300ef286155c,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b0202b13b4b3a50354b3478320f31373002ed2d0c2828232e1d01821901801504ba1b]⟩,⟨2,0x260ec09cbb5b4859c12542,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9bca0e080ed95c94a6874,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11d87dcfa78e628dd2471a,0x120010001111,[.raw 2 0x37f7f55 27 0x13a020a3b1e360f3523340532323105300a240419041802122817]⟩,⟨2,0x970df67d6c43d68a87788,0x1001210110001,[.raw 2 0x1f775fd 27 0x463b2d360f321e2e0f2b01284624021d1a18040e140d6417012d02]⟩,⟨2,0xedd9214fde38d7a6a6630,0x110100211100,[.raw 2 0x35dfd5f 25 0x5340530052e0a2b0a220420021d0210020e1913013b020604]⟩,⟨2,0xe5256130333c1fbc5a09a,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013b02]⟩,⟨2,0x162cd708aa23f0340e6ed2,0x1011011200011,[.raw 2 0x1d75ff5 36 0x2b13b4b3a50354b3478320f31373002ed2d0c2828232e1d01821901801504ba1b012b02]⟩,⟨2,0xd69602f64454ce0e73416,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3337.length) := [(0x18587b09e83c97975b25ea,6,40),(0x7d86416c6395a6843bc524,13,53),(0x1a4bdb278ffed4db4d3774,14,14),(0x43fe77dfb390a5defff854,14,24),(0x559f44c5e967229fd424b8,14,29),(0x13aa28fa13868baa23e9eb6,14,59),(0x1ad99f707efd87b5eb89f4,15,48),(0x4851e4a39961edc532a49e,15,53),(0x67601a6fb6b20c6eb6c58,15,55),(0xc23df72042715262c6022,16,46),(0x8f0d04c115cd049cbc8,17,43),(0x6465beab650cf3b1f0280,19,49),(0xeb9781850b75a6d48ac2e,20,50),(0x723208d044561ab0d0482c,21,36),(0x29210b587d2f188c321424,21,50),(0x1171a4efd72d5331ed07f6,22,43),(0xf0750883886287f0dcbea,22,58),(0x951ccd51963337b8b0330,23,50),(0x4429627cfb788f390ae252,23,52),(0x29fbb92e9ed3df7f6e9d6,23,53),(0x41c475f9b3e6f2994e81a,24,39),(0xadc9171f4a001826d1554,24,40),(0x51ebf493fbc8f930d8976,24,42),(0xfcc82035237374a3c30cc,24,50),(0x3a7fc4fddd0da33615d948,24,53),(0x665e0730f87765b84754fc,24,55),(0x8b6182d1227019309277d8,24,59),(0xb3bf7436df6945a48cdd8,25,25),(0x3c8acdcbb649a47313365c,25,29),(0x3e2bfe41b80657e979f5c,25,40),(0x2c494404e7daf0cb3d689a,25,48),(0x98eb6f3c39a64342d0b1ce,25,49),(0xcae1cb8cfb4e793880b0,25,50),(0xa6676c6d73bdf801af73b0,25,52),(0x1853f57af284841fccd415c,25,59),(0x9b3f40f0b603d3f4ad50aa,26,43),(0x6d81cff0609c13df4e9d9c,26,49),(0x48fe8f3d8313beb09985da,26,52),(0x500709a0b9a04f305e32ee,26,59),(0xb96aaf0d47afc3df261a8,27,29),(0xc8597cb558a749d824312,27,49),(0x1f0413bbe680a6f861ec68,27,50),(0x26ef71500cb659e276f7c4,29,31),(0x33a3daf55f1480877b4bc,29,32),(0x36727e9de32f699b88264c,29,33),(0x19186c3dc164ac5aa73a8,29,38),(0x48d35e495afa04dabe871c,29,54),(0x4cd95142b462dd6996493a,30,52),(0x1591db0b6158dbe1a12bb0,31,31),(0x45490bd7b79161d369416a,31,45),(0x52533977c2391a122cbbda,31,50),(0x276abb71d7677625a22026,31,53),(0x4314a1477413b598700df8,32,43),(0x877326211c2bd389df30fe,32,52),(0xbb2181b29ef7f8391ceb5a,32,59),(0x14b0eb963817c3768a5f90,33,36),(0x15da1d9d1f787c42ef234,33,40),(0xac3ef87705276b488cb906,33,49),(0xd013218d89d981f10352a,33,50),(0x7d51de1f542b11be6b885e,33,59),(0xb18bab228e7c7acf3aca4,36,40),(0x2b3ccff20a8ed284b55a1c,38,45),(0x5afe40c9a8bd74d1df4f2,38,54),(0x1b9db955544292f913fb33,38,59),(0x3a54b6b218a1dc1003dd8,39,45),(0x10b401c62c0d16a649e0c1,39,46),(0x892e994434462283c29ec,39,49),(0x11f5434fa920af4c54a97f,40,46),(0x3d4ca845971ac08f7b1aa,40,53),(0xc81fcfd297c3ca510157,40,55),(0x8c7e9af5f7cd8122ed81e,41,49),(0x3c39d168a3b8b63f70f83,41,52),(0x188df96c13e0f89c8bc7abc,43,43),(0x1106dcf388225be840e4d7e,43,48),(0x5b101ee96f35f2a1f77ca7,48,52),(0x22ef0e6b66d382630671c12,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3337

namespace W113Vega13.C00.N3340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x375b5,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013a02]⟩,⟨2,75877,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,24524,0x110102001110,[.raw 2 0x35dff57 10 0x12d02013c013a013906]⟩,⟨2,15384,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013c013a013706]⟩,⟨2,66171,0x110210001111,[.raw 2 0x35f7f55 12 0x137012c012b022408013a02]⟩,⟨2,22929,0x1210010001111,[.raw 2 0x1df7f55 10 0x13302013a012c012b06]⟩,⟨2,0x298db,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39772,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,43334,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a3a05350532052d0f2c14240a23041906161413]⟩,⟨2,7426,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c02013a020304]⟩,⟨2,40062,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304013c02]⟩,⟨2,0x1a588,0x110101010201,[.raw 2 0x35dddfd 10 0x13c013a012e06012f02]⟩,⟨2,7821,0x1001012110001,[.raw 2 0x1f775fd 10 0x13c013a013906012d02]⟩,⟨2,11098,0x1011011200011,[.raw 2 0x1d75ff5 23 0xa3a05350532052d0f2c14240a23041906161413012b02]⟩,⟨2,7136,0x1010010201111,[.raw 2 0x1df7f55 14 0x1370224022306013a012c012b06]⟩,⟨2,26076,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013a012e012c06]⟩,⟨2,31981,0x110100201110,[.raw 2 0x35dff57 12 0x12d022204013c013a013906]⟩,⟨2,51757,0x112101010001,[.raw 2 0x35dddfd 10 0x13a012e012c06012f02]⟩,⟨2,23795,0x1000210101110,[.raw 2 0x1ff7757 12 0x12f022404013a012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3340.length) := [(2755,0,0),(5271,0,1),(5118,0,2),(5018,0,3),(5908,0,4),(5369,0,5),(5554,0,6),(4688,0,7),(5423,0,8),(5366,0,9),(5071,0,10),(5669,0,11),(5179,0,12),(30385,0,52),(2835,1,1),(5453,1,2),(5331,1,3),(4949,1,4),(5270,1,5),(5223,1,6),(5873,1,7),(5160,1,8),(5263,1,9),(5596,1,10),(5038,1,11),(5434,1,12),(2804,2,2),(5254,2,3),(5332,2,4),(5625,2,5),(5114,2,6),(5303,2,7),(5338,2,8),(5426,2,9),(4983,2,10),(5237,2,11),(5366,2,12),(0x4a8b1,2,52),(2067,3,3),(5548,3,4),(5751,3,5),(5772,3,6),(4685,3,7),(5798,3,8),(5756,3,9),(4681,3,10),(5411,3,11),(4528,3,12),(0x1a25fa,3,43),(0x2726f0,3,49),(0x219a09,3,50),(0x3f4b9d,3,52),(2335,4,4),(5189,4,5),(4906,4,6),(6182,4,7),(5111,4,8),(5054,4,9),(6423,4,10),(4953,4,11),(5647,4,12),(2638,5,5),(5009,5,6),(5472,5,7),(5221,5,8),(5195,5,9),(5464,5,10),(5368,5,11),(5609,5,12),(2771,6,6),(5932,6,7),(5289,6,8),(5226,6,9),(5983,6,10),(5105,6,11),(5533,6,12),(2091,7,7),(5692,7,8),(5648,7,9),(4149,7,10),(5923,7,11),(4693,7,12),(2632,8,8),(5281,8,9),(5614,8,10),(5214,8,11),(5591,8,12),(2611,9,9),(5651,9,10),(5225,9,11),(5509,9,12),(2125,10,10),(5948,10,11),(4852,10,12),(2531,11,11),(5574,11,12),(2415,12,12),(41475,13,29),(0x7ec7e,13,45),(0x28206,16,46),(36175,18,52),(0x28d2d,22,43),(0x268ba,23,52),(0x20030e,25,36),(2805,25,40),(0x37c24,25,49),(0x891e8,29,35),(0x846ed,29,43),(35122,29,51),(2530,31,49),(36207,31,52),(0xe2063,33,44),(69243,33,49),(0x117c41,34,43),(0xe2d75,34,50),(0x21f612,34,60),(0x9b6fd,35,43),(0x46664,35,53),(0x2de9d4,36,46),(0x377f0,36,48),(0x2476a6,36,50),(0x11acdc,36,53),(0xe279b,36,54),(0x6eb94,36,55),(99386,36,57),(0xf6cfc,36,58),(0x23b31b,36,59),(0x173743,36,60),(5971,39,46),(70943,40,46),(0x305c4c,43,45),(0x3bd6e,43,47),(0xc9881,43,48),(0x6f63a,44,45),(0xde53c,44,46),(0x465a4,44,49),(0x177683,44,55),(0x19785,44,59),(0x64571,44,60),(0x15eb24,45,49),(0x174267,45,50),(32031,45,60),(61978,46,51),(0x16b919,47,50),(0xd833e,49,54),(0x1ea450,49,55),(0x7789d,49,60),(0x44ec1,50,52),(0xa3e78,51,51),(0x65510,52,54),(0xd1107,52,55),(0x6c32f,52,56),(0x62e87,52,57),(0xc1df2,52,60),(0x3b125,54,58),(0x3cc1c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(412,![2,-40,-4,25,-28,12,38,-8,-1,-2,21,-10,-10]),(67,![3,-2,0,-2,1,3,-2,-4,-2,-2,2,3,1]),(1834,![6,3,-9,-40,-15,4,2,14,5,4,17,-11,-18]),(1841,![25,0,3,-24,21,8,-40,-9,-11,-11,7,14,12]),(688,![26,-40,-24,19,16,-1,22,-21,1,1,7,7,12]),(1960,![17,14,-35,-40,-3,-16,21,18,2,2,29,-2,-18]),(17,![15,-10,4,30,-29,-9,-19,40,-12,-12,39,-17,23])]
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
theorem conclusion : AffineWireTree.Solves t3340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3340

namespace W113Vega13.C00.N3341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x314ea8a54192e50d49144a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x305fef36f038da550fa04e2,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c013b013806012c02]⟩,⟨2,0x3723eb79d669eaccfae7aa6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x1fb9e58212f1ed0328e0372,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x1d9e51304db64b2c5e0305e,0x1002100111000,[.raw 2 0x1fdf57f 10 0x13c02013b0138012c06]⟩,⟨2,0x1a116345261f34c9e9c7fbe,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13c020532052b041f021d0219020e0a0d]⟩,⟨2,0x754e84d056677f6e8038dc,0x110210001111,[.raw 2 0x35f7f55 12 0x137012c012b022408013a02]⟩,⟨2,0x18615fe2266851cad32965a,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013a0137012c022408]⟩,⟨2,0x1d675d434b65a7c7bba99c4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013a02]⟩,⟨2,0x108d67103e5119f2afb3226,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13002012c02]⟩,⟨2,0x26a19d09a744a4b1f50b22e,0x110101011200,[.raw 2 0x35ddd7f 6 0x13b02013802]⟩,⟨2,0x81add82516697ec3f8b8aa,0x110101210001,[.raw 2 0x35dddfd 14 0x13a012e012c022402230a012f02]⟩,⟨2,0xdb3d336f3d0bf478f9e284,0x112101010001,[.raw 2 0x35dddfd 10 0x13a012e012c06012f02]⟩,⟨2,0x1e35b72b8b0ae3a32f0f4a6,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f02013a012e012c022402230a]⟩,⟨2,0x285961586e35b86076ef1a,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013a012e012c06]⟩,⟨2,0x7e9e064042bb338a93a26e,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa3c05350532052d0f2c14240a230419021604151415012b02]⟩,⟨2,0x55ccb72a9717494dd856,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013c013b013806]⟩,⟨2,0xe96325dd3fd6364f2d588e,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13a0137012c022408012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3341.length) := [(0x577c1639909d930c9aead22,13,44),(0x3e6d2beb96c74ef0ef284ce,13,45),(0x81a4bffaccc7af9d1b004,13,49),(0x194561a2402786253ca454a,13,51),(0x564d702674018b15407917c,13,53),(0x1a05ab4fdd66ab5e447f10,14,14),(0x72b3856846f6811bd63e642,14,44),(0x223800cb902418e66c09bb4,14,51),(0xdbe53dff96bba97931b568,16,33),(0x5e546995bce4de806ebfe2,16,59),(0x22cdc83d0742c165e16d734,17,43),(0x308d211176ac178db4785e8,18,46),(0x52e7afd2af64aa46bb432a6,18,50),(0x34021d4ec37f35c082bbf6e,18,59),(0x3d27873462064a997fc5c24,20,35),(0x1910b4cc86f30e584dc8ce8,20,43),(0xb3dff48cca3abf159814a0,21,44),(0xc19d12b9b2a2dbb2267d5c,22,35),(0x33b467e0c5ea465776914fc,22,43),(0xa470663709d9bdabec5297c,22,50),(0x21c67e984b23db195101924,23,36),(0x386a7dc3e53f0fc9034c86c,23,60),(0x5cb5d8fbd6be23cbb05b394,24,36),(0x1ff58f8f91c5c3f682ca0a8,24,44),(0x107d5b955c6b3f55012778c,24,60),(0x2399e4ea5d72a3ef3629ac4,25,25),(0x2316ee4e76b8e318535c93c,25,29),(0x84762afd40b80fe0dd4e2e,25,40),(0x40b399a105d8e16be79012,25,41),(0x120fc557bf3b3f31b1ac44c2,25,45),(0x13d8cbaec577bcb735d30a2,25,49),(0x5e8e044a495a32f3d2369e8,26,35),(0x7bbc4cffcbe9698d615890c,26,51),(0x12e6a7c2f572b9c74e41aeb0,26,60),(0x2dda726cfb35ccd540331d0,27,44),(0x18685a211cbdc0bc797980c,28,43),(0x115ab47081eaaa114fd89e8,29,29),(0x142380c5256afd148539496,29,44),(0x18aa5b5cc770049ed918784,30,52),(0x81890caa47693e3680c2b8e,31,50),(0x7f4ad62bfd539e9d88a2012,31,52),(0x7a4d5c0b9776f5bd229e8fa,32,45),(0xcf3ac464687eb61185da180,33,35),(0x2d32f4da1a5f8c71fc89c8a0,33,36),(0x3eae137261fc427f9b833d2,33,43),(0x21d22d8f978c5280b1333ca,33,44),(0x47767bfb2dfc3ef7b8e3c58,33,45),(0x1d6db04b9082f51ec302ab4,33,49),(0x51686816a1e033f3d25a1e,33,60),(0x238387c77dac23ea4547072,35,38),(0x44b8da2c7477abb33b621a8,36,38),(0x1e050bc5a7bd2cbd3a8d3f1,38,60),(0x23f0b2cdfa199260ebee2,39,43),(0x79ae32a0af37c00e86d9d,39,46),(0x7a353d91ffc10f29dbddf,39,49),(0x287ac16a8173ddf68e26c1,39,50),(0x105f221c2c02ee53db312d2,39,59),(0x17d7ae3cd9ee7e974f6b6ef,40,46),(0x461fcd090600628c5efb65,40,54),(0x21b854d56bc64df4e2a14e,40,57),(0x4c80bed6312d3a218e362e,41,52),(0x348e4e4c98201585a2a39f,42,43),(0xfb28061bed638f423cd99,42,50),(0x49c0404c62bd67d01c61291,43,46),(0x2e1915caa8eb572d0c83de6,44,46),(0x811f81329f8a9669ec23b84,44,50),(0x5bc8b7d7172efbb1cdb02c9,44,59),(0x113dfa475778d740f3569cf5,45,49),(0xf9eb42498c0b7f5e0d7debc,47,49),(0x6ba029e50adb4e0ede6f621,50,54),(0x8cdb363cf18afa24bfa9a9d,51,51),(0x81df1f07cb0d1b97bddd6e1,53,53),(0x1d5a356946440ef8fe8fbfa,54,54),(0xdb33b0e794a6e4903862094,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3341

namespace W113Vega13.C00.N3342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x306ff7696fb4fce8a93746,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a012f012e06012c02]⟩,⟨2,0x171c723ae0108c9a69432e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20215dc3b5cdb06da4c9b0,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b025f3b143523341e3214314b2d052c03280a230e21041d1a19201501911b]⟩,⟨2,0x14af9b247f95433ebfb44e,0x1001010110021,[.raw 2 0x1f775fd 27 0x193b0a340a310a2e0a2b0a24021d041a08190218040d2317012d02]⟩,⟨2,0xf3b0368adf0c08fc83eae,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x1257fc9010add7037cab02,0x110210001111,[.raw 2 0x35f7f55 25 0xf3b05340f330532052e052d0a2b0a1f061d04181e15013a02]⟩,⟨2,0x15e209676aca97d51d9272,0x110201001110,[.raw 2 0x35fdf57 27 0x12d02463b2d360f321e2e0f2b01284624021d1a18040e140d6417]⟩,⟨2,0x3268394c20ef36b1dcc932,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d02193b0a340a310a2e0a2b0a24021d041a08190218040d2317]⟩,⟨2,0x3d1b438bc2caed1b698d0,0x1001210110001,[.raw 2 0x1f775fd 27 0x463b2d360f321e2e0f2b01284624021d1a18040e140d6417012d02]⟩,⟨2,0x23c6a0079ee321773f06e0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x955d4a6fa5c4efe37108,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x13a020f3b05340f330532052e052d0a2b0a1f061d04181e15]⟩,⟨2,0x2790dfe4358d0098c4a36,0x1210010001111,[.raw 2 0x1df7f55 10 0x13302013a012c012b06]⟩,⟨2,0x472fae8e1ded771e5fba0,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013a012f012e06]⟩,⟨2,0xa67c02d4cabf63e907cf2,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013a0137012c022408]⟩,⟨2,0xc02974e2040027143ca2a,0x1001010201110,[.raw 2 0x1f77f57 14 0x12f02013a012e012c022402230a]⟩,⟨2,0x24a431ccfe3f53c50ad110,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x47aa58979bcea33071c58,0x1011011200011,[.raw 2 0x1d75ff5 32 0x5f3b143523341e3214314b2d052c03280a230e21041d1a19201501911b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3342.length) := [(0x18c5d0c4c6893e77eb4596,6,40),(0x1f8b7719cecb6a3e46d240,13,13),(0x1fbcaaa89c98ec1f888018,13,44),(0x237f31031296261ecf8fd2,13,53),(0xeca6621b3d8f6c1828c8c,14,29),(0x16900a1ae55e2a5472618,14,40),(0x2527e4c3f438e531bfbe48,14,49),(0x12c8b62e2271e3b998d5aa,14,53),(0x19b4677f9f4c87d81dcd17c,14,59),(0x2d3db037048f8e7eaeec08,15,52),(0xb8f4f55f7740f7c7d03ac,16,43),(0x184788194388807baa2242,16,51),(0x3f387332453c4ec75ad80e,17,49),(0x4a25b9a0b87e8d94a8ebac,18,24),(0x8834807bd276992a87e2c,18,46),(0xd60caa593a3c2bdc4b4dc,19,46),(0x179daa172df42810d8f83a,20,46),(0x14ed9a8f95cbe5f7138772,20,50),(0x396fd18c5b915424663bc4,21,36),(0x82517219c4cda36304972,21,49),(0x22aae518512e680e354a7e,21,50),(0x244d9956c1126622a3f54e,21,52),(0x2e6434025dc4136defece4,22,24),(0x426cd22250390ec95cd00,22,43),(0x1a9dd3e7b7dc9c65df5444,22,52),(0xc89ab984aa2480dde102c,24,31),(0x167d90d4f73689da17c8a,24,39),(0xd078bf8d2ab5f935a9cc,24,42),(0x2a3be37d48791bb971b86e,24,50),(0x5290bc637ccea9bd053db2,24,55),(0x88d58ba7b0c5b7f79273ba,24,59),(0x2f44c05de5be6fbb6eb840,25,29),(0x17847e119a9f07fac38cc,25,40),(0x203398745a64c666d1d19c,25,48),(0x2d633bfafae8178e341066,25,49),(0x1616659d528c473b159344,25,50),(0x8f068874c5e1af1edf72e6,25,52),(0x308def537d31058b89192c,25,53),(0x2bef8fe9cdbf2a960054b4,25,58),(0x18b0f6742c283aa82b77312,25,59),(0x118c897ce44a31f6424e88,26,43),(0x50fec8221b5be140e582ba,26,46),(0x5879b29697108623b9e4e,26,48),(0x5680e65859c8f6e639590c,26,49),(0x425c3f7943a03006dd61b8,26,51),(0xc3cfa7f307069a04b3c9c,26,59),(0x28694ac40cdcdc0992e18,27,36),(0x1fb37b996b6ad6a61048a8,29,31),(0x5fe03b3eba00e47596f4,29,33),(0x627d587b71f9427d42c64,29,46),(0x1805f1f96ed3ce027fe614,30,49),(0xbcbe11727d37054f58be4,30,50),(0x2c34fbf19749ce9e7e7db2,30,52),(0xe7338b8ae956a903b84e8,31,31),(0x1ab2133cd15c6d78a3a748,31,49),(0x4da94348dc1714d5ed6f10,31,50),(0x4bf18d88cb88e7eafa137c,31,55),(0xb3e2ee3defb1343652142,32,52),(0x4893f72b985676f579cb60,32,58),(0x4c4d3d2b6ecd55eb62443e,32,59),(0x6cddaf41ea15f5db38e192,33,49),(0x9526bbb8077a5c63eca01a,33,59),(0x21880fa74a35bad952098,36,38),(0x7bbd86b573f309dae49ab,38,45),(0x58d9a43a7cc651f030f7,38,53),(0x735adce596b4de40b1a3f,38,58),(0x247fd46aa6f457dc41d3b,39,45),(0x1c9aa22722c1cbe74266d,39,46),(0x275e7b1ffda2b897e0559,39,49),(0x1671f530242d523fbe60be,40,46),(0xdb6bad958943b60b9f5b,40,52),(0x469a5bb83b5f017254657,41,52),(0xabb559da3f062dc55cf71f,43,43),(0x5678cd0bfd690cafa511b0,51,51),(0x48137d6fa188e91f6ead9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3342

namespace W113Vega13.C00.N3344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf30a5688165d7c3e8538,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x210255c3d03df9962ab4,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0203db383235019632322c042a092911286423281d01fa1901be160298150aad19]⟩,⟨2,0x2fef86ce3a8b69587e1c,0x110101010021,[.raw 2 0x35dddfd 21 0x538053705330532052e0221041d04190f11012f02]⟩,⟨2,0x5d4e65ec055da632ac74,0x110101001020,[.raw 2 0x35ddf7f 15 0x1380205370532021d061a020e0a0b]⟩,⟨2,0x8b76b2e24a4116a7b42e,0x110201001010,[.raw 2 0x35fdf77 21 0x1380205370a360a330532021d021a0418020e0a11]⟩,⟨2,0xbacde2a85fbcfe26c76,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f020538053705330532052e0221041d04190f11]⟩,⟨2,0x1090d74a80ee5a7f61a6,0x100101211000,[.raw 2 0x37ddd7f 21 0x13702030405320a22021d021a02160215020e0f0f]⟩,⟨2,0x5065c79e5c3abdc53d5a,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020137020904]⟩,⟨2,0x48e04007c88271b69c2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x22b1f3320420e73e85b8,0x110100021101,[.raw 2 0x35dff5d 21 0x12e02053705340531052f052d06190218020d0f11]⟩,⟨2,0x18e12ec04357b79c8a16,0x1001210110101,[.raw 2 0x1f775dd 21 0x5370a360a330532021d021a0418020e0a11013802]⟩,⟨2,0xc41fef4d27f87364cb2,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5320a22021d021a02160215020e0f0f0137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3344.length) := [(0x72f669ff8b42874d4d74,2,42),(0x49b7ae084b13a1fe9374,13,13),(0xa884e20ab665ee406044,13,25),(0x1d3e3f3598db4371997c,13,31),(0x1a9b7a13976aeb4acacd0,13,46),(0x97a0719256fd4ec611f8,13,56),(0x8b79d195458e4feb4684,14,14),(0x99a9db9ca97f88331978,14,23),(0x7da289c7c47f4eae30a4,14,24),(0x1fefcbd7b0e736966c58,14,27),(0x1ac5fa0322ad78cab9c8,14,29),(0x10bbabd88b8d82d06dbc,14,31),(0x128ad94a117dd26c8fa,14,50),(0x285daa50899cf529526,17,50),(0x53b9c73420126c472a,18,49),(0x24654c460872df917afa,20,55),(0xfd38b48b4f5e670bc9e0,21,50),(0x8c662006c715630b1b9e,21,55),(0xeb426e763b1ef35e9f1a,22,52),(0xd3647c03028ef53d3a4,23,46),(0x8fbc3edc3efa06f28c34,23,50),(0xbab4aa78cd3dc95c906,23,52),(0x1ef39ccae7b4e788fdd0,23,53),(0x493f0c1d0148aa2349ac,23,55),(0xbc652f0882bbf04172c8,24,35),(0x424df93fd4cd1a28536,24,39),(0x280a246072668ac26c28,24,40),(0x72557be4025261e7d67c,24,43),(0x57cd987648b1a20f7d2a,24,50),(0x40c5522716e5ca99120e,24,51),(0x363b16157f685a9b380c,24,55),(0x1561bd5d7f6d7b603660,25,25),(0x1e59105193df79eb2ca4,25,29),(0x12b8374dcac06d14df98,25,40),(0x9121607bded03ec0fc,25,41),(0x797d6e97a768331dfa84,25,50),(0x4242fdd1d848c325fba,25,52),(0xd14e925299aca2a96544,25,55),(0x298fd0daf4d30f2c3eb8,26,50),(0x31ade9df18055adff6fe,26,52),(0x6f87ff64eca780e5f324,26,55),(0x4146304a1eff4d7bfe18,27,52),(0x74eb48a5e37a3a0d372,27,53),(0x5280458050529536bf66,27,55),(0x300d536242298241a39e,27,56),(0x18f2b305af713f0e5cbc,28,55),(0x79e28c8ceb1768d27112,29,54),(0x9a8d24167ffb1713816c,29,56),(0x223b73ed2d44b64bcbfc,30,55),(0x3ee86d8ada542dd9c076,31,46),(0x10447ff7d5680d0685350,31,50),(0x203032a9d12cdc799f08,31,52),(0x66756676eea5cfe01db2,31,53),(0xb76372d7a1d7c0c06eb8,31,56),(0x195f84bf3f25ebcf05190,32,34),(0x18d5a3ba150b2577eead0,32,43),(0x30eb0e662611876c225e,32,47),(0xd3df23fd78ffcb1313ca,32,54),(0xe0abfe7009487986f670,33,34),(0x74cd277c5be226a1682e,33,44),(0xae7e9396ccca6f39c552,33,50),(0x2c6edf25c645f19cac5a,33,55),(0xd56e47f7bd1f30921734,33,56),(0x95d15f963bc225ed96,38,50),(0x3e2ea15794513f50a09d,38,56),(0x11961e4e90b712856902,39,46),(0x43112b83721af8b8726,39,56),(0x50418d8029e823af5382,40,46),(0x12e45289d0835d6964d,41,46),(0x972bef6dbe0fa8ac530,41,55),(0x26d99209caeb10ac27c4,41,56),(0x53cc8c152ced22123d3,42,46),(0x8f235e83143d25a6837,42,52),(0x98cbf0e76c62a2229f3,42,53),(0x1df0fbaf656b09cda021,44,52),(0x7178c0017f40f12f2cb5,47,47),(0x98505a386dbadeb8e85e,51,51),(0xc31f678abb39af8275cf,52,54),(0x9fb1a9af5945e4546aae,54,54),(0x51d8b27e53eb7b8586b0,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3344

namespace W113Vega13.C00.N3347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x16df3b8a3693e0f3c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x67f9e5c4437a65568,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0x246ad1b1261b12114,0x1001010201110,[.raw 2 0x1f77f57 30 0x12f0201963a01fa3719327d2e012a042932230a1d0a1932162815029317]⟩,⟨2,0x57a7f23b33de5549c,0x110101001210,[.raw 2 0x35ddf77 6 0x12d02013802]⟩,⟨2,0x3360244fa9dc3fabc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14a630d8ef16ab788,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x46d3bed1d61c0860,0x110101210001,[.raw 2 0x35dddfd 30 0x1963a01fa3719327d2e012a042932230a1d0a1932162815029317012f02]⟩,⟨2,0x2d9a8b485ff6848a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x10c7f84ef6abfb248,0x100101211000,[.raw 2 0x37ddd7f 23 0x13a0137012f0605320a22021d021a02160215020e0f0f]⟩,⟨2,0x45a42a9113301b600,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020137020904]⟩,⟨2,0x4ea10c654c244f74,0x1001010110201,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0xc47873d5818cf040,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3347.length) := [(0x1001e9ec47fee9d5f8,12,25),(0x2072a164731b8f1160,13,36),(0xfcb1c7fae162af7fc,13,47),(0x109e35391211d8b38,14,18),(0x7c64e43c490eb64b0,14,29),(0x12cb43e9f69d288af8,14,36),(0x9d6fb2cc24777f5f8,14,44),(0x9cd13161778529cb8,14,51),(0x4cc2c358abe93690,14,53),(0xb8e1cd8c43786cc04,14,58),(0x92efc8b6d11a2e84,16,46),(0x674f4cb0575b76dc,17,49),(0x1bc978dd34ddc4d68,18,46),(0xf91b14648b61204c,18,49),(0x278b7a0de04769480,18,50),(0x53762c41b54b600f8,18,52),(0x4cceeb5171bf921b0,18,53),(0x26ff9bfb242564abc,18,55),(0x69a06db1bd09e7cd0,18,56),(0x929874fc7194f984c,18,57),(0x200641465a64c528,19,49),(0x27395d32e6b17852c,19,55),(0xbeb7b406eca5106f8,20,46),(0x783fbddf8d68f0fb4,20,55),(0x36538f1e154512048,21,44),(0x3caa1f436c9a18d58,22,35),(0x1258240aa198a8e94,22,46),(0x1045975bc5b1983c98,22,50),(0x6ee54308bdb39a40,22,54),(0xa2b9b7b41bde30544,23,50),(0x2ce311a2e99df6ea0,23,53),(0xb40066a02c3033e38,23,55),(0x8bbe637c5d911ef8,24,29),(0x1bf875b94fbf23aff8,24,36),(0x1e2208ac3159248982,24,47),(0x67cf6ae3896b7b550,24,49),(0xaeb8e1976e0a1a780,24,52),(0x4aa25468bf6620090,25,29),(0x412ee03f696b8d5cc,25,50),(0x97d043fb4ee643c10,25,51),(0x166ff0beceeea86d8,26,29),(0x79cfa53fdd4b83548,26,51),(0xaf3ab21bfa8384252,29,47),(0xd3fa34c40ff3b3414,29,54),(0xa668048ab58e57094,29,57),(0xa5d5d238038a4801c,31,50),(0x40d1d9d392eb24f34,31,53),(0x99f84d368af1f13c8,31,58),(0x42d6d14faf1941264,32,50),(0x5e481d5310a483cb8,32,55),(0xc39110af8d2f30d00,33,36),(0x7d6aeb4c4a1d73c8,33,51),(0x165d49f4ba9574f96c,33,55),(0x26d89061d809ecff18,34,43),(0xab80ea576251401c4,34,56),(0x849ace6c4ce68bc8,35,42),(0x1f26b405cdef38f0d8,36,56),(0x2562629b1f052cabc4,36,57),(0x1947332575a0c3108,39,45),(0x1369ebda2f24a8a4,39,55),(0xfb6ff5d61f464978,40,46),(0x23f4e57074539a34,40,54),(0x3279a0c35ac528de,40,58),(0x138f56de159232774,42,45),(0x5ec7cf0d4efb740a,42,55),(0xf4883ea535d1ff60,43,47),(0x1681bdf9357fb3398c,44,52),(0x871d308f50239068c,45,50),(0xf3b2ac80be6ca2743,47,49),(0x6c61dffabf111da5,47,50),(0x1c3008d9101a29e27d,47,52),(0xb9dcb90fcbeb0543f,47,56),(0x1c86faf91bfddcdce,48,55),(0x109eac8fab3c54a06,49,49),(0x32eea781b18651cc0,50,54),(0x2203cb85fc0e92ad0c,51,57),(0xe3155e98ae9e14dce,52,54),(0x2dceaf88f4442a252,54,54),(0x110b0e8effd67d3f7c,54,55),(0x30a58e8122680502d8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3347

namespace W113Vega13.C00.N3348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1aa44359be27a69efa44c,0x110101001210,[.raw 2 0x35ddf77 6 0x12d02013802]⟩,⟨2,0xb2615a4628104aeffa40,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013a02]⟩,⟨2,0xe20f1629bb0048562408,0x2110101011001,[.raw 2 0x35ddd7d 8 0x135022404013a02]⟩,⟨2,0x7ad7d9cecf6f94e9e050,0x1001010110201,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0xdc91d58bdb147171bda4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20b40ab044739cfa7018,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xfcc43e35fb583fef3cb8,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020137020904]⟩,⟨2,0x18faa3db169a7aaaf4bc,0x1110010001112,[.raw 2 0x15f7f57 6 0x13302013602]⟩,⟨2,0x5a8f82e6b18e1b4465ec,0x1001010100210,[.raw 2 0x1f777f7 8 0x13a02012e020604]⟩,⟨2,0xb6fda41dd6a1d909a16c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0xbee7a2194e74a49fbae0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a022d370a350534012814240c21021f021c10160a002d15]⟩,⟨2,0x34e31b8f7563c9d1f9c,0x21101110000,[.raw 2 0x3f5d5ff 10 0x1360134013106013302]⟩,⟨2,0x4a5e3c0af935624a3414,0x1110010201110,[.raw 2 0x15f7f57 23 0x53705340f3305310a2f142302200610020d1e13013602]⟩,⟨2,0x5de7e7e3b48e7026287c,0x211010000111,[.raw 2 0x3d77fd5 14 0x13a012e012c060137020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3348.length) := [(0x142d6f3d0f5e7a658565c,3,38),(0x54cac3aae795620ba3a48,12,25),(0xb000d07d02e4990fd334,13,51),(0x1ace1ec48ec114e851170,14,22),(0x1053223314904fae62580,14,29),(0x49af03d4523351ba0d400,14,36),(0xeeef3b5b9f97040a9b90,14,45),(0x1c894583a98a236c436c0,14,51),(0x158195880b59594ed4f88,14,53),(0x34855c053723cb33dc964,16,46),(0x3a0562f539ad1bb4475ec,18,46),(0x50a673aec94fdced047c,18,50),(0xfa3d1459179ee6a24530,18,52),(0x16ece02a8fed04afc40a6,18,55),(0x94e779f5fba8c50258e0,18,57),(0xcf95b60473f56f4eadec,18,58),(0x12b34cac1f5cf6dd3714,19,55),(0x111254d0dd92016e2c1c8,20,46),(0x22d60e2208a8be71736f4,20,55),(0x5be4024b2df5c73c8994,20,58),(0x289223d694e2e7c1320de,21,55),(0xdb4bd478dc7d2822e6dc,22,46),(0x3b63d6443e39b6e735230,22,50),(0x30c9b9962eb0adf6d807c,22,52),(0x14e0d649a9ef07adaac5e,22,55),(0x19835daf84bb6673c5df0,23,50),(0x22d3dfd23ce6b530b0db8,24,36),(0x23a8da2ded1b70b56bb54,24,47),(0x15ced7ef7c1b7f92e135c,24,51),(0x14c5ee3df6e593ce98c0c,24,52),(0x13778234d5f08b0f91880,25,29),(0x54461794f94041a3df1a0,25,36),(0x8af4b8ac844efbc9c10,25,40),(0x1970df62c259fb74f804,25,50),(0x1fcff38ae2efb108cabbc,25,51),(0x38bd4857ddac9ec76030c,26,51),(0x150ebcb8656e6a40cdfac,27,52),(0x4a04678fea2c5541ab5c,28,46),(0xc5434def61b9f62481c0,28,52),(0xae56ace20096aa62afe8,29,31),(0x2cb0ce480eb5bd5e170,29,33),(0x360221e75b70e81c90184,29,54),(0x4c51603ad123389fae59c,29,57),(0x25da7b7df9fc5b0599b74,31,44),(0x5fcbe3b4981d0ef93227c,31,50),(0x24b33367e6eba9e211d60,31,53),(0x3523f4623ae3ce12b9fe2,32,55),(0x6b35670652ce2463d1ec8,33,36),(0x233d7dd264f8eb35f597c,33,51),(0x1982958980e7c391f2f6c,33,53),(0x43a28dd627cd627943d08,33,55),(0x46174e872d1392bf5ec0c,34,57),(0x15c28a889009166f47aa4,36,38),(0x206a490f951a471b00ec,39,45),(0x35a09d12cb1d15dd4f4,39,52),(0x5cee98888b2e4233c708,39,53),(0x1b96b6f8145164bce32a,39,58),(0x28580c55f66bb21421c4,40,46),(0x358d8a5e9d4a10bc5f4a,40,53),(0x21e09decf660d18a22de,40,54),(0x204fd8ebb002b1e21b14,40,57),(0x11d03579315f6ee34ea2,41,53),(0x62f0362881ca9e06466,42,53),(0x40de69bc43f9037b1346,42,55),(0x24ad05375aece05904a76,43,52),(0x491a25b04016b7b82d0f0,44,44),(0x7e804f47a9a46408879c4,44,45),(0x7030d199f218c2b365422,45,45),(0x6212e1cf3a993eb2c29e4,45,50),(0x262fd9813c92a5b2137e,46,52),(0x1dc05a10b3788c2a21ea0,47,50),(0x8c01e17ae6ae1ee119fe4,47,58),(0x196f4e9143c2cdceace3,48,55),(0x9622efd18e5f217ce4e2,49,49),(0x854e22a9a7d8dfe478ac,50,54),(0x65419b6c02f735e4c0d6,54,54),(0x3b55d08f59302bcaa0a3,54,55),(0x3de8ad199a67f7a344860,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3348

namespace W113Vega13.C00.N3349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13c8db82101b6b7260da5e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x1a3f3373120c6bc906e6380,0x110101010021,[.raw 2 0x35dddfd 25 0xa3905340531052e052b0a240221021d0419020d1415012f02]⟩,⟨2,0x60c54e244a63f0d44a856a,0x1001210111000,[.raw 2 0x1f7757f 25 0xf390537053505340533052f021908180a1101390138012d06]⟩,⟨2,0x6edb0eb92a8579e09479b0c,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x46366125b98faa6ba13ef68,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15bab601f918b9e7505628,0x110101001210,[.raw 2 0x35ddf77 6 0x12d02013802]⟩,⟨2,0x689048d4f6a3883903896,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5eaea0f67d623cf06db4ae,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0201fa394b34193132300828072701821950166415140d04bf15]⟩,⟨2,0x188f7f86009119d55ee06d2,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f020a3905340531052e052b0a240221021d0419020d1415]⟩,⟨2,0x1a8a37a2ca9ee80556d43ba,0x110201001110,[.raw 2 0x35fdf57 23 0x12d0219390a380537053505340533052f021908180a13]⟩,⟨2,0x1b053bdcf3cf15337113c1c,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020137020904]⟩,⟨2,0x2ccbb49d9fe15d9a3063e18,0x110101211000,[.raw 2 0x35ddd7f 39 0x6e3901a5373735019b343730642d042812213e2028191212281001820303a41b01390138012f06]⟩,⟨2,0x7a676cae4b3618b13927d4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3bbb24c4628e763da9bee0,0x1001010200111,[.raw 2 0x1f77fd5 39 0x1390138012f066e3901a5373735019b343730642d042812213e2028191212281001820303a41b]⟩,⟨2,0x850bcb2204934654e56d06,0x110101210001,[.raw 2 0x35dddfd 29 0x1e39283705360532322e0129012814230a200a19061608155019012f02]⟩,⟨2,0x232946e37dbb607e835106,0x110100001121,[.raw 2 0x35dff5d 25 0x139012f012e06053705340531052f052d06190218020d0f11]⟩,⟨2,0xe8203a24b8d83eb273d324,0x1001210110001,[.raw 2 0x1f775fd 23 0x19390a380537053505340533052f021908180a13012d02]⟩,⟨2,0x6132517a09e25bd3e43840,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13602013302]⟩,⟨2,0x124212516fc5af348e71994,0x1021010110001,[.raw 2 0x1f775fd 12 0x13901380134020c08012d02]⟩,⟨2,0x8a4f65bb899401fb187804,0x110100211000,[.raw 2 0x35dfd7f 18 0x1390134012b020c0801390138012f020608]⟩,⟨2,0x18cd8038c49213825eacfa,0x1001011200111,[.raw 2 0x1f75fd5 18 0x1390138012f02060801390134012b020c08]⟩,⟨2,0xfc9fd61b3a249006b1c096,0x1001011110020,[.raw 2 0x1f755ff 25 0x53705340531052f052d06190218020d0f110139012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3349.length) := [(0x1d559e5f643ba575ffcb1bc,13,13),(0x136f7e821bc2582f50c7ae0,13,23),(0xdeb634de1eac8b8735ce48,13,29),(0x19071b5502e5aa53ebbb690,13,31),(0x2e4635d26e2c9199bb8a25c,13,53),(0x5f62c768ca58d64ebcc1394,13,57),(0x33de42fc2e08916fa8f1dc0,14,23),(0x2ac8b25dc9cb23a1c716d94,14,24),(0x24895f17dab058cfc68967c,14,29),(0x685d2fe1c7e4e1db345044,14,31),(0x34aaa5d97f7f7164332100,14,39),(0xc4627e61e67da1b138e0d2,15,45),(0x24439215f32bb67c3e084e,15,53),(0xe5e33145b85c4f2ee8f210,16,53),(0x30806ea29d902b8c9e77f74,17,55),(0x9935be8615ee169cd9e2e6,18,56),(0x8c9a490b7d41071894b700,19,25),(0x1a4258f1c4de6a01d69aec0,19,53),(0x130932885c5f3ca6dc894e8,19,55),(0x16b906981f2ade6eafc239e,20,50),(0x6841570e0ab7c52df75ccea,20,55),(0x4ff99ba7eb607854ee58860,21,57),(0x10ad5971e9816fff6e71f8a,22,48),(0x1ae7e8260f4ac197806fccc,22,50),(0x5cb2f899ec86b662570e616,23,50),(0x2f5e88abc3e597740a8e1bc,23,52),(0x4413f9cdf702a4e01a45e1c,23,55),(0xa300f4ae6ec7ae46715de4,24,38),(0xb4ff83173571fd50db4d6c,24,40),(0x3e96fe62c4096f6f272964e,24,55),(0x65441cbef010a40e86c2c,25,42),(0x397e678141dd628ef2bc75c,26,35),(0x19cef2649d4b0d879cf9aa2,26,47),(0xf89c1a7bf823f12b697422,26,53),(0x5d5152b452709bb2f3adca4,27,57),(0x748037004dc37165713a36,28,50),(0x5cf5ff6de8193a79df699e2,28,52),(0x2b177339f58447c66c502ba,28,55),(0x4e75e9e1f6af7a6889e7f2,29,57),(0x8eb75cf84dd5e8e54619b8,30,52),(0x299a94018a30c471b1286d0,31,50),(0x33309203d391d4eeba38130,31,51),(0x2db5d2cb5631cc82ae8af96,31,52),(0x28987e29ff9b7bb25a995fc,31,53),(0x7c089478d30cc5a75e678c6,31,57),(0x99d66b3b67015464f22bf4,32,32),(0x2d2784ea1ab5215fd2e6906,32,43),(0xd149409accf70a26c9823c,32,47),(0x5d0c47ea57c6143073157f4,32,55),(0x205dc69a5d2b57cd22a97e,33,39),(0x69ed66e0d8456a1e41829c,33,51),(0x8838872ff67a71586aa3008,33,53),(0xb8d6ca7c07169543264d63c,33,55),(0xff63824642e77f089828426,33,57),(0xcf7023e26eb2c75f06f88b,38,45),(0x828be95977222744e22042,38,51),(0xb1dab040848e637baad772,39,45),(0x787a9507eda2cc116e8dbf,39,46),(0x566dd589c6bd055c9a4a8f,39,50),(0xcf1c2519a0cddf90bb5d1,39,51),(0xc1b07ffcbc2e1d7220dfcd,39,52),(0x894fab74bd549698576c16,40,46),(0xcfe2eaec561173ed9dda7a,40,53),(0x129d97baa6221f19f4648a,41,49),(0xa5f7003a93bfb66c97826a,41,53),(0x1431cdb2af5fb358bb7cfa0,41,55),(0x32dfb2e59e51dd28161c00,42,49),(0x6486abb9cb09103626ee48,42,52),(0xc96701676f028065daca0e6,51,51),(0x16e34d5e514ebf959329477,52,54)]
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
theorem conclusion : AffineWireTree.Solves t3349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3349

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3349 : AffineWireTree.Solves t3349 goal := N3349.conclusion
theorem solve3348 : AffineWireTree.Solves t3348 goal := N3348.conclusion
theorem solve3347 : AffineWireTree.Solves t3347 goal := N3347.conclusion
theorem solve3346 : AffineWireTree.Solves t3346 goal := AffineWireTree.combine t3346 l3346 goal solve3347 solve3348
theorem solve3345 : AffineWireTree.Solves t3345 goal := AffineWireTree.combine t3345 l3345 goal solve3346 solve3349
theorem solve3344 : AffineWireTree.Solves t3344 goal := N3344.conclusion
theorem solve3343 : AffineWireTree.Solves t3343 goal := AffineWireTree.combine t3343 l3343 goal solve3344 solve3345
theorem solve3342 : AffineWireTree.Solves t3342 goal := N3342.conclusion
theorem solve3341 : AffineWireTree.Solves t3341 goal := N3341.conclusion
theorem solve3340 : AffineWireTree.Solves t3340 goal := N3340.conclusion
theorem solve3339 : AffineWireTree.Solves t3339 goal := AffineWireTree.combine t3339 l3339 goal solve3340 solve3341
theorem solve3338 : AffineWireTree.Solves t3338 goal := AffineWireTree.combine t3338 l3338 goal solve3339 solve3342
theorem solve3337 : AffineWireTree.Solves t3337 goal := N3337.conclusion
theorem solve3336 : AffineWireTree.Solves t3336 goal := N3336.conclusion
theorem solve3335 : AffineWireTree.Solves t3335 goal := N3335.conclusion
theorem solve3334 : AffineWireTree.Solves t3334 goal := AffineWireTree.combine t3334 l3334 goal solve3335 solve3336
theorem solve3333 : AffineWireTree.Solves t3333 goal := N3333.conclusion
theorem solve3332 : AffineWireTree.Solves t3332 goal := AffineWireTree.combine t3332 l3332 goal solve3333 solve3334
theorem solve3331 : AffineWireTree.Solves t3331 goal := N3331.conclusion
theorem solve3330 : AffineWireTree.Solves t3330 goal := AffineWireTree.combine t3330 l3330 goal solve3331 solve3332
theorem solve3329 : AffineWireTree.Solves t3329 goal := AffineWireTree.combine t3329 l3329 goal solve3330 solve3337
theorem solve3328 : AffineWireTree.Solves t3328 goal := AffineWireTree.combine t3328 l3328 goal solve3329 solve3338
theorem solve3327 : AffineWireTree.Solves t3327 goal := N3327.conclusion
theorem solve3326 : AffineWireTree.Solves t3326 goal := N3326.conclusion
theorem solve3325 : AffineWireTree.Solves t3325 goal := N3325.conclusion
theorem solve3324 : AffineWireTree.Solves t3324 goal := N3324.conclusion
theorem solve3323 : AffineWireTree.Solves t3323 goal := N3323.conclusion
theorem solve3322 : AffineWireTree.Solves t3322 goal := AffineWireTree.combine t3322 l3322 goal solve3323 solve3324
theorem solve3321 : AffineWireTree.Solves t3321 goal := AffineWireTree.combine t3321 l3321 goal solve3322 solve3325
theorem solve3320 : AffineWireTree.Solves t3320 goal := AffineWireTree.combine t3320 l3320 goal solve3321 solve3326
theorem solve3319 : AffineWireTree.Solves t3319 goal := AffineWireTree.combine t3319 l3319 goal solve3320 solve3327
theorem solve3318 : AffineWireTree.Solves t3318 goal := AffineWireTree.combine t3318 l3318 goal solve3319 solve3328
theorem solve3317 : AffineWireTree.Solves t3317 goal := N3317.conclusion
theorem solve3316 : AffineWireTree.Solves t3316 goal := AffineWireTree.combine t3316 l3316 goal solve3317 solve3318
theorem solve3315 : AffineWireTree.Solves t3315 goal := AffineWireTree.combine t3315 l3315 goal solve3316 solve3343
theorem solve3314 : AffineWireTree.Solves t3314 goal := N3314.conclusion
theorem solve3313 : AffineWireTree.Solves t3313 goal := N3313.conclusion
theorem solve3312 : AffineWireTree.Solves t3312 goal := N3312.conclusion
theorem solve3311 : AffineWireTree.Solves t3311 goal := AffineWireTree.combine t3311 l3311 goal solve3312 solve3313
theorem solve3310 : AffineWireTree.Solves t3310 goal := AffineWireTree.combine t3310 l3310 goal solve3311 solve3314
theorem solve3309 : AffineWireTree.Solves t3309 goal := N3309.conclusion
theorem solve3308 : AffineWireTree.Solves t3308 goal := N3308.conclusion
theorem solve3307 : AffineWireTree.Solves t3307 goal := N3307.conclusion
theorem solve3306 : AffineWireTree.Solves t3306 goal := N3306.conclusion
theorem solve3305 : AffineWireTree.Solves t3305 goal := AffineWireTree.combine t3305 l3305 goal solve3306 solve3307
theorem solve3304 : AffineWireTree.Solves t3304 goal := AffineWireTree.combine t3304 l3304 goal solve3305 solve3308
theorem solve3303 : AffineWireTree.Solves t3303 goal := AffineWireTree.combine t3303 l3303 goal solve3304 solve3309
theorem solve3302 : AffineWireTree.Solves t3302 goal := AffineWireTree.combine t3302 l3302 goal solve3303 solve3310
theorem solve3301 : AffineWireTree.Solves t3301 goal := N3301.conclusion
theorem solve3300 : AffineWireTree.Solves t3300 goal := N3300.conclusion
theorem solve3299 : AffineWireTree.Solves t3299 goal := N3299.conclusion
theorem solve3298 : AffineWireTree.Solves t3298 goal := N3298.conclusion
theorem solve3297 : AffineWireTree.Solves t3297 goal := AffineWireTree.combine t3297 l3297 goal solve3298 solve3299
theorem solve3296 : AffineWireTree.Solves t3296 goal := AffineWireTree.combine t3296 l3296 goal solve3297 solve3300
theorem solve3295 : AffineWireTree.Solves t3295 goal := AffineWireTree.combine t3295 l3295 goal solve3296 solve3301
theorem solve3294 : AffineWireTree.Solves t3294 goal := N3294.conclusion
theorem solve3293 : AffineWireTree.Solves t3293 goal := AffineWireTree.combine t3293 l3293 goal solve3294 solve3295
theorem solve3292 : AffineWireTree.Solves t3292 goal := N3292.conclusion
theorem solve3291 : AffineWireTree.Solves t3291 goal := N3291.conclusion
theorem solve3290 : AffineWireTree.Solves t3290 goal := AffineWireTree.combine t3290 l3290 goal solve3291 solve3292
theorem solve3289 : AffineWireTree.Solves t3289 goal := AffineWireTree.combine t3289 l3289 goal solve3290 solve3293
theorem solve3288 : AffineWireTree.Solves t3288 goal := N3288.conclusion
theorem solve3287 : AffineWireTree.Solves t3287 goal := N3287.conclusion
theorem solve3286 : AffineWireTree.Solves t3286 goal := N3286.conclusion
theorem solve3285 : AffineWireTree.Solves t3285 goal := AffineWireTree.combine t3285 l3285 goal solve3286 solve3287
theorem solve3284 : AffineWireTree.Solves t3284 goal := N3284.conclusion
theorem solve3283 : AffineWireTree.Solves t3283 goal := N3283.conclusion
theorem solve3282 : AffineWireTree.Solves t3282 goal := N3282.conclusion
theorem solve3281 : AffineWireTree.Solves t3281 goal := AffineWireTree.combine t3281 l3281 goal solve3282 solve3283
theorem solve3280 : AffineWireTree.Solves t3280 goal := AffineWireTree.combine t3280 l3280 goal solve3281 solve3284
theorem solve3279 : AffineWireTree.Solves t3279 goal := AffineWireTree.combine t3279 l3279 goal solve3280 solve3285
theorem solve3278 : AffineWireTree.Solves t3278 goal := AffineWireTree.combine t3278 l3278 goal solve3279 solve3288
theorem solve3277 : AffineWireTree.Solves t3277 goal := AffineWireTree.combine t3277 l3277 goal solve3278 solve3289
theorem solve3276 : AffineWireTree.Solves t3276 goal := N3276.conclusion
theorem solve3275 : AffineWireTree.Solves t3275 goal := N3275.conclusion
theorem solve3274 : AffineWireTree.Solves t3274 goal := AffineWireTree.combine t3274 l3274 goal solve3275 solve3276
theorem solve3273 : AffineWireTree.Solves t3273 goal := N3273.conclusion
theorem solve3272 : AffineWireTree.Solves t3272 goal := AffineWireTree.combine t3272 l3272 goal solve3273 solve3274
theorem solve3271 : AffineWireTree.Solves t3271 goal := AffineWireTree.combine t3271 l3271 goal solve3272 solve3277
theorem solve3270 : AffineWireTree.Solves t3270 goal := AffineWireTree.combine t3270 l3270 goal solve3271 solve3302
theorem solve3269 : AffineWireTree.Solves t3269 goal := AffineWireTree.combine t3269 l3269 goal solve3270 solve3315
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    have v3266 : Valid t3266 x := by
      refine push_valid 38 t3094 ⟨negLinear l3094, true⟩ x v3094 ?_
      change 0 < evalLinear (negLinear l3094) x
      rw [evalLinear_neg, e3094]
      exact neg_pos.mpr (hneg 2651 (by decide))
    have e3266 : evalLinear l3266 x = signedMass w 7311 := eval_mask w 7311 l3266 (by decide +kernel)
    have v3267 : Valid t3267 x := by
      refine push_valid 38 t3266 ⟨l3266, false⟩ x v3266 ?_
      change 0 ≤ evalLinear l3266 x
      rw [e3266]
      exact hpos 7311 (by decide)
    have e3267 : evalLinear l3267 x = signedMass w 1720 := eval_mask w 1720 l3267 (by decide +kernel)
    have v3268 : Valid t3268 x := by
      refine push_valid 38 t3267 ⟨l3267, false⟩ x v3267 ?_
      change 0 ≤ evalLinear l3267 x
      rw [e3267]
      exact hpos 1720 (by decide)
    have e3268 : evalLinear l3268 x = signedMass w 7769 := eval_mask w 7769 l3268 (by decide +kernel)
    have v3269 : Valid t3269 x := by
      refine push_valid 38 t3268 ⟨l3268, false⟩ x v3268 ?_
      change 0 ≤ evalLinear l3268 x
      rw [e3268]
      exact hpos 7769 (by decide)
    exact solve3269 x (fun j => hw.nonneg _) (weights_mass w hw) v3269
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
