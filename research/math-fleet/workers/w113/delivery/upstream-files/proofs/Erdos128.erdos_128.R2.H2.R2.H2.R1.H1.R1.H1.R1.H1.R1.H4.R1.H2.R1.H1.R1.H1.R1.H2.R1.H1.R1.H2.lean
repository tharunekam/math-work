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
def t3350 := AffineClosure.negative t3268 l3268
def l3350 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t3351 := AffineClosure.positive t3350 l3350
def l3351 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3352 := AffineClosure.positive t3351 l3351
def l3352 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3353 := AffineClosure.positive t3352 l3352
def l3353 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3354 := AffineClosure.positive t3353 l3353
def l3354 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3355 := AffineClosure.positive t3354 l3354
def t3356 := AffineClosure.negative t3354 l3354
def t3357 := AffineClosure.negative t3353 l3353
def l3357 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3358 := AffineClosure.positive t3357 l3357
def t3359 := AffineClosure.negative t3357 l3357
def t3360 := AffineClosure.negative t3352 l3352
def l3360 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3361 := AffineClosure.positive t3360 l3360
def l3361 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3362 := AffineClosure.positive t3361 l3361
def t3363 := AffineClosure.negative t3361 l3361
def l3363 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t3364 := AffineClosure.positive t3363 l3363
def t3365 := AffineClosure.negative t3363 l3363
def t3366 := AffineClosure.negative t3360 l3360
def t3367 := AffineClosure.negative t3351 l3351
def l3367 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,1,-1,-1,-1,-1]
def t3368 := AffineClosure.positive t3367 l3367
def l3368 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3369 := AffineClosure.positive t3368 l3368
def t3370 := AffineClosure.negative t3368 l3368
def l3370 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3371 := AffineClosure.positive t3370 l3370
def l3371 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3372 := AffineClosure.positive t3371 l3371
def l3372 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3373 := AffineClosure.positive t3372 l3372
def t3374 := AffineClosure.negative t3372 l3372
def t3375 := AffineClosure.negative t3371 l3371
def t3376 := AffineClosure.negative t3370 l3370
def t3377 := AffineClosure.negative t3367 l3367
def l3377 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3378 := AffineClosure.positive t3377 l3377
def l3378 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3379 := AffineClosure.positive t3378 l3378
def l3379 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3380 := AffineClosure.positive t3379 l3379
def l3380 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3381 := AffineClosure.positive t3380 l3380
def t3382 := AffineClosure.negative t3380 l3380
def t3383 := AffineClosure.negative t3379 l3379
def t3384 := AffineClosure.negative t3378 l3378
def t3385 := AffineClosure.negative t3377 l3377
def l3385 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3386 := AffineClosure.positive t3385 l3385
def l3386 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3387 := AffineClosure.positive t3386 l3386
def l3387 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3388 := AffineClosure.positive t3387 l3387
def l3388 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3389 := AffineClosure.positive t3388 l3388
def t3390 := AffineClosure.negative t3388 l3388
def t3391 := AffineClosure.negative t3387 l3387
def t3392 := AffineClosure.negative t3386 l3386
def l3392 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3393 := AffineClosure.positive t3392 l3392
def l3393 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3394 := AffineClosure.positive t3393 l3393
def t3395 := AffineClosure.negative t3393 l3393
def t3396 := AffineClosure.negative t3392 l3392
def t3397 := AffineClosure.negative t3385 l3385
def t3398 := AffineClosure.negative t3350 l3350
def l3398 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3399 := AffineClosure.positive t3398 l3398
def l3399 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3400 := AffineClosure.positive t3399 l3399
def t3401 := AffineClosure.negative t3399 l3399
def t3402 := AffineClosure.negative t3398 l3398
end W113Vega13.C00

namespace W113Vega13.C00.N3355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3145f6396c354a88b7a,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d02053a0539053705350534052b021d041904120a13]⟩,⟨2,0x168da4fea42e927e72,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x232de0471236d5f65ea,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0xa29886fa0c4716ad0,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53a05390a3705340a31142c0219021706121913012b02]⟩,⟨2,0x19f17c4488a124ceeac,0x111021000011,[.raw 2 0x357dff5 21 0x12c0205390537052b0a2402200219041802170f11]⟩,⟨2,0xec9d0bb480500da10,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5390537052b0a2402200219041802170f11012c02]⟩,⟨2,0xa7f234ca8ca2ade1c0,0x1200100111100,[.raw 2 0x1fdf55f 21 0x5390a3705310530142b0219021806121911012c02]⟩,⟨2,0x39cdc0a65df2e30566,0x1001010110021,[.raw 2 0x1f775fd 23 0x53a0539053705350534052b021d041904120a13012d02]⟩,⟨2,0x8312a8c532dde6ea7a,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013a02]⟩,⟨2,0xa2742c5cbc0abe3b8c,0x10010201110,[.raw 2 0x3df7f57 26 0x13901350134012d0223020b05380532021d0219041202110a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3355.length) := [(0x928d097271f12fb24a,6,40),(0x495707de1636068240,13,56),(0x2999e8c042a58562090,14,18),(0x96ddb8a2aa56e7dc80,14,29),(0xee629409c75c725ef8,14,44),(0x22cdd95bfe42954588e,14,55),(0x33453a95d3b24b9d70,15,57),(0x2c771c9ecb942addc6e,16,43),(0xdf678c5cb637c5bebc,16,46),(0x8cf1199c40b1226aa4,17,18),(0x8406bc1b365cb0d560,17,29),(0x12b916cc96267f15cda,17,53),(0x2310747494465d65230,17,55),(0x83452080ce3eb64354,18,23),(0x562df239bf635b001c,18,24),(0xf116be481cc592e474,18,27),(0x229422a07af46d7c4,18,31),(0x1a5dcc319c1ea49af58,18,32),(0x222dcbc90522befe7a,18,38),(0xb5e82afda4ce45db4,20,56),(0x3478caa0579522964c0,21,53),(0x20fd4b7cfc64b03d8f4,22,46),(0x2caac9c4235f7967a50,22,56),(0x389a0a87b5e436c8cb4,22,57),(0x21b9e1ff8bfb20862b4,23,29),(0x13b8a41b21b095336f6,23,50),(0xd5f22da10aca46f5a2,24,47),(0x29eee9cb976b2a1676,24,52),(0x270842b78ba58c5eb46,24,57),(0xb422504e40071fd850,25,25),(0x36d51063fb062dfebec,25,29),(0x11579e0144fdda2d2470,25,35),(0x1d93fec0ae14924a91e,25,48),(0x1573d355ac93e6ecda0,25,50),(0x84bdd9ca50297482e90,25,55),(0x295323144a9f0212bc,26,52),(0x1b23b0e2868307dadc6,26,57),(0x17b8cf3cab9332376c0,27,29),(0x8a79fc6e39e01f2d98,27,44),(0xfb48dd9d2491d68d4e,27,52),(0x2aa04f76f0d5898c93e,27,53),(0x52a64628953e042578,28,53),(0xb2ccf4a9ca0743df84,29,31),(0x288a70f9c1d7b1739a8,29,32),(0x34574c80f619be9e594,29,54),(0x59e97a23b86194d226e,29,56),(0x7966c9996f58c9d33e,31,52),(0x1e8794222398c0eb9f0,31,55),(0x21fbd311792e9cac1f2,31,57),(0x5eef9fb3f5fe4b84a08,32,35),(0x10f651f16c45da85e040,32,36),(0x1aea62b2367ddcbb3a0,32,45),(0x51afb8737ef95e9de14,32,52),(0x65e2d7fc756366194f4,32,55),(0x28a0407c8053dd9b118,32,57),(0x758e0fa38d807281f6,33,52),(0x28ac65c1848fc5728a,33,53),(0x23967775c78ba3a08aa,33,55),(0x22ef81c91d60259b4d8,33,57),(0x37d10faf285e37a2cee,34,46),(0x2867c9f7fa05fc31576,34,54),(0x2cfebb970f98803493,38,52),(0x8b8b7a65f1f6f15edb,38,53),(0x48cc5a8d188a9086b7,38,57),(0x1ee205c1055651ac2a,39,44),(0xd18e64a2ef911ba68,39,53),(0x29409357e786ef3c3e,40,44),(0x4c512e470f40f4a832,40,45),(0xa87b7d6d98c7dc0c03,40,54),(0x25673881940d814a01,40,56),(0x2b019ea7b2872a3a7b,41,43),(0x80258560ec100b807c,42,57),(0x56a8eae2146f4343259,43,48),(0xde3ddb5614929f8b6c5,45,45),(0x1419bb4d58e113da33f,46,52),(0x1380ad385bd42563e6a,46,57),(0x6faab41646c3b1b3a2e,47,58),(0x1f8b7c2e27fa435d169,52,56),(0x644ae59ee7488e9b301,53,54),(0x2ce3260c44f1d0540cb,54,55),(0x9899c6d06bbf6b61d9a,55,56),(0x110465363757ed7a06c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3355

namespace W113Vega13.C00.N3356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x74ef8d4a7486e1ca4db23f00,0x210010000111,[.raw 2 0x3df7fd5 25 0x13802143a0f3419310f2f052c021d061810120211040d3215]⟩,⟨2,0xb7cdd75f9cf2c342674a3f58,0x110020000111,[.raw 2 0x35fffd5 25 0x138020a3a0a340f31052f052d052c021906180a17020d1e15]⟩,⟨2,0x349458798e5f57abbb6ba73c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5320a22021d021a02160215020e0f0f013a02]⟩,⟨2,0x13d2b7118e406b70bd49ade2,0x1011010002111,[.raw 2 0x1d77fd5 8 0x139020904013a02]⟩,⟨2,0x662402af66d80e09caf3d542,0x1020010001111,[.raw 2 0x1ff7f55 19 0x13902053a05340a32052c0a23061d04110f0f]⟩,⟨2,0xaefafcf7307e655335b2227c,0x1001010101120,[.raw 2 0x1f7775f 28 0x12f02413a3c391e3805321e311e2e012932240a20301d1819019117]⟩,⟨2,0xe3ea51ffe3c0bc162266fe18,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8caa82ee9d8fc08505492b2e,0x111021000011,[.raw 2 0x357dff5 27 0x12c020a3a053905370a360532052e0a2b142406190c18020f2817]⟩,⟨2,0xa1065191f1b8839725f9adf6,0x211011000011,[.raw 2 0x3d75ff5 21 0x12c0205390a3705310530142b0219021806121911]⟩,⟨2,0x17cf3ca4491f8635575fdb40,0x110021001011,[.raw 2 0x35fdf75 21 0x13a0139012c0605380532021d0219041802110a0d]⟩,⟨2,0x8d03e895e38b9c56ac38de66,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3a053905370a360532052e0a2b142406190c18020f2817012c02]⟩,⟨2,0x7598f359ac690e3a27b01f9a,0x100101211000,[.raw 2 0x37ddd7f 19 0x13a0205320a22021d021a02160215020e0f0f]⟩,⟨2,0x7f15364b1adb1e8bb4f91ad6,0x100101112000,[.raw 2 0x37dd5ff 8 0x13a020139020904]⟩,⟨2,0x59d2766bd3fea3c8fb782cbc,0x110101010021,[.raw 2 0x35dddfd 28 0x413a3c391e3805321e311e2e012932240a20301d1819019117012f02]⟩,⟨2,0x16ff4b5929fcdf61992f64e34,0x1010020001111,[.raw 2 0x1dfff55 21 0x139020a3a053805320a2c021d0219041802110a11]⟩,⟨2,0x11b72305a4b1638b7449ac46,0x1210010000110,[.raw 2 0x1df7fd7 10 0x13702013a0209020006]⟩,⟨2,0xaaaa6e753c6f92d72b6a7a50,0x10010201110,[.raw 2 0x3df7f57 26 0x13901350134012d0223020b05380532021d0219041202110a0d]⟩,⟨2,0x7e57da0eed788a975255813a,0x110100021101,[.raw 2 0x35dff5d 27 0x12e020a3a0a370f340f31052f0a2d052c021d1419061802112817]⟩,⟨2,0x5c7a35dad9ffdb80ed3ef34,0x21010111001,[.raw 2 0x3f7757d 8 0x134020004013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3356.length) := [(0x11a9302b4c06ec5df1f76a3b4,2,39),(0x1a8cad977bcfe29f4a6cfe54,13,25),(0x2711f8a6f9116a751f392a66,14,39),(0x25cf2b516befffb85aaf56dc,14,40),(0x1f5219ea34c13102f9d542e78,14,44),(0x191bec129e0db1058ffbd99b0,14,55),(0xcd7c52115d4064bc19747e5a,15,57),(0x10fd8a87fe664b7a58d16d8b0,16,46),(0x374ed629569b6f89506597b0,17,18),(0xcf4907e59102028ac548351e,17,49),(0xcd3d92f20ea33f08de66b24c,18,18),(0xaef59e38e33f4811e09c350,19,19),(0x44aadc0b0b05d9f90187efb8,19,25),(0xb4983672be3e537e4c0e05cc,20,24),(0x223cd9129a4cf39030af76f1c,20,53),(0x2070db9a5c322dde4609c9f4,21,24),(0x4adfa88ffe5fd0f1146d66e,21,39),(0xa9fdd15ab785d2f3a04a97c8,21,53),(0x11cf2c6e863318e195d42b18,22,22),(0xee69794ffa4b276489e187c4,22,50),(0x2e691d388a9ae5e6888143100,22,52),(0x1b8b739a3b41926f78de91fd4,22,53),(0x826bc7ab2ad3ad545fff3f8c,23,24),(0x102de9e8c10f070429624f4d0,23,25),(0xc64033c3d8ae9e3440ec9b2,23,38),(0x1d0b5b48dfea88477d32860e,23,52),(0x6f56f50f4de4494838318334,24,25),(0x14a44c3f36cc74dfc9c11542,24,38),(0x4fd736ee31011b824d13ae,24,40),(0xda4191686b79e406dab2503c,24,48),(0x98930432d8006f0a1203eeba,24,52),(0x8d69b58010f2d641d16ec5d4,25,26),(0x190d4b9dd10571327e1d359d8,25,29),(0x25cd59ba936de7a54c172a28,25,31),(0xbd63cef539b9ccc8f09c07c,25,39),(0x22b53873145f06259a295cce,25,41),(0xaf8e959f6ba9b81c1c17655a,26,48),(0x902dad00b35c08af546f4ef6,26,50),(0x32c6f524eed4307ac98cb1f12,26,55),(0x1341a53c7b6278dd0e00b4fa0,27,29),(0x88060f661ec6ec8be912703c,28,50),(0x251957118d08d63bbe3b9444c,28,52),(0x1304763b3029a2fd3ef307fcc,29,31),(0x169f0c1fe261e214bd7a3594,29,33),(0x3b428acc337b73c86230f8dc,29,38),(0x1ced85015b512db336c5a4b2,29,41),(0x6fd6a640c747414bb5bbcabe,31,50),(0x1f7ceeaeb0d9c60ac3cfc4a72,31,52),(0x79df66da6c747d69d7e32fee,31,55),(0x1c412338c31c703a8a1ccadd4,31,57),(0x4f816353131e64d0418025e4,32,32),(0x687a7e6c99bc810773c133e0,32,43),(0x136001361e17b051871ed1eac,32,53),(0x9f2f4afc3426e2b3c5749ae2,32,58),(0x5a1171b730e17a809be47b80,33,33),(0x1fc8bd04eb97bb27bf102724c,33,48),(0x10088dfcb972128b8baa80a32,33,53),(0x1e58c46887f338d0ba67787cc,33,55),(0x2726a23e8d32b17b0ebeeaa,35,39),(0x336b8f756f427d0fad15eaed,38,45),(0x13720027ba3caa23e8da098f,38,52),(0x3ee8a4d925c1815d28ebe766,38,53),(0x94cc96e571d4dd3a271b673d,38,57),(0xc2f1de342dabe1c2876667d8,38,58),(0x66d54d38784532004b84e57,40,46),(0xf1731c206bb45f7da0e91df,40,52),(0x18d19d69884d69517cc66aad,40,57),(0x15622f8a97be3d5fda4b8b20,41,43),(0x810ca52f990176ed9a1b37b1,41,46),(0x6d590c6218a85d583e4f603e,41,53),(0x57fb0fdbe7ebcd3f05edaf66,41,57),(0x256c6b06f30472215d4ac720,42,57),(0x4db6322633f446b3fe220cdb,42,58)]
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
theorem conclusion : AffineWireTree.Solves t3356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3356

namespace W113Vega13.C00.N3358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2c316767ef113c,0x1210010001111,[.raw 2 0x1df7f55 6 0x13302013902]⟩,⟨2,0x1900edfdd01d1c,0x210010000111,[.raw 2 0x3df7fd5 21 0x1380205390a370a3405310f2d041904180c121911]⟩,⟨2,0x4f8960d1cb93a4,0x110020000111,[.raw 2 0x35fffd5 23 0x1380205390a370a3405310f2d041904180a1702121913]⟩,⟨2,0x5f2dd77d7f52c4,0x210010001111,[.raw 2 0x3df7f55 10 0x1380203040139020c04]⟩,⟨2,0x6b610aaa6ee098,0x1010010201110,[.raw 2 0x1df7f57 8 0x13a020139020004]⟩,⟨2,0x26a4fedf4e7718,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6cb035c74de24c,0x110100021101,[.raw 2 0x35dff5d 21 0x12e0205390a370a3405310f2d0e19041802121911]⟩,⟨2,0xd7d9fb6cb2f9c,0x101101210001,[.raw 2 0x375ddfd 8 0x139020004013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3358.length) := [(0x5e2efd520bab08a,2,45),(0x16bfcf1d857740,3,21),(0x4701a484307bbc8,3,24),(0x2f991fd859ad038,3,25),(0x2d697452735eb98,3,48),(0x31d730f00b269c8,3,54),(0x61e19ff34c5c350,3,56),(0x2435feb6324aac,13,29),(0xc7360d2728dd4,13,53),(0x9e42daac76fc60,14,45),(0x84b6f7c7108920,14,46),(0x18c7f63ed51cbc,14,47),(0xdc4c67af3a097c,18,48),(0x27dc6df2dbfce0,20,24),(0x4512311d5e178,20,52),(0x5c93b4c26398d8,20,54),(0x217972b6a0ee70,20,55),(0x20c2e24d6b17c4,20,56),(0xb27614ed5b8bc,21,53),(0xda941e83ddf20,22,25),(0x11bd26c7e77810,22,50),(0xd71c80b0889684,22,52),(0x3b0e38f555dfbc,22,54),(0x6a3f74e29c8a50,22,55),(0x7f4936a6b01a08,22,56),(0x14d6a7a622214,23,29),(0x1bffbe0c41162fc,23,54),(0x16dd4b0722e5c0,24,24),(0x2e36d33ccf18ac,24,29),(0x14d585626c6b1a,24,45),(0x7881c0ad620224,24,47),(0x1f0b72a66cd124,24,48),(0x6af70ff7316d84,24,52),(0x5dfe56ae7fbbcc,24,53),(0x66015e44893a14,24,54),(0xa7f2466019fac8,25,36),(0x15d31d8e02e3238,25,53),(0x55631422b3e160,26,29),(0x1d101b8eeeb587c,26,55),(0x51a81c2c0b2a38,27,52),(0x2878bdb7a60ce0,29,29),(0xea35326abac1a8,29,36),(0x52002acc63684,29,41),(0x6a24c930aeb7c0,29,50),(0x3a0f69e6ba81a2,29,51),(0x87148dfd84bc6,29,52),(0x639eca2344c06a,29,53),(0xef6bf20eea8e16,29,54),(0xa1c1e8450b2dea,29,55),(0x4a6e70e23a8f84,32,46),(0x50056cc3ef77b8,32,47),(0x6d2ea819b03544,33,53),(0x23bea1062cb8a0,33,55),(0x2379df311b1a6f8,36,48),(0x2026259eedb8748,36,54),(0x2729c171286f33c,36,56),(0x1706b9dc9d19e,38,46),(0x27d94b8b335e,40,54),(0x1b41b97fe4bd40,40,56),(0x3c33dadc0ecd75f,45,45),(0x24d5178d8bd0500,45,46),(0x48e5ce09f040f5,45,49),(0x2576d25bf9461e5,45,50),(0x2d8296d0a7ec757,45,52),(0x7665ba1ffa29da,46,49),(0x29ea62e693239e2,46,50),(0x30a74a2590cb3b8,46,52),(0x297c2d7aa690378,46,55),(0x37700c77001bd70,46,57),(0x2b6035ed236ce2c,47,49),(0x17b5d870cac55cc,47,50),(0x2f79409b0e14e00,47,57),(0x4af0176586f436,48,52),(0x122f3bc7780fcdc,49,55),(0x6f5214a4ae0b8,50,52),(0x22e4740155c5b12,50,53),(0x11b59144407aa9e,51,56),(0x100c2137adbf5be,52,52),(0x1828060747b2c2a,52,53),(0x2eef73c25ba9204,52,54),(0x2813c10e6e396ce,53,55),(0x56c42778ffa6620,54,55),(0x8853159e6b2e9a,55,55),(0xb312fe5763c77c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t3358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3358

namespace W113Vega13.C00.N3359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x1a906674e785c4508195b5814,0x110102001110,[.raw 2 0x35dff57 25 0x12d02233a0a3714360a340f3228230a190418021704122815]⟩,⟨2,0x1d33a237518b66b142361616,0x110201001110,[.raw 2 0x35fdf57 27 0x12d02233a0a370a340532282414220619041802170816140c1e17]⟩,⟨2,0x581c70731fec34e208f44d9e,0x110101010201,[.raw 2 0x35dddfd 23 0x143a0a38053605320a30022104200219020e1413012f02]⟩,⟨2,0xe09193c2d0d7ba338d319214,0x1002010101110,[.raw 2 0x1ff7757 23 0x12f02143a05370536053405320530041d041c020e1913]⟩,⟨2,0x10e1e183905d45f3ac797b3e0,0x1001010201110,[.raw 2 0x1f77f57 35 0x12f0201873a1e3832367332322e042803902404ba232020561d061c0c190c1202ca1b]⟩,⟨2,0x86f092c503b1d9f781987f9a,0x1010010201111,[.raw 2 0x1df7f55 23 0x5380536053305301e241423021908160a031e13013902]⟩,⟨2,0x1247d9cf1f5b9ef19fc2bd9ae,0x1012010100110,[.raw 2 0x1df77d7 25 0x53a0a3705340a320530142f0a23061d04151913013a020304]⟩,⟨2,0x1f9d789ab4490ca191b05a86e,0x210010000111,[.raw 2 0x3df7fd5 21 0x1380205390a370a3405310f2d041904180c121911]⟩,⟨2,0x4c25cea9ade08d94f10e9b64,0x110020000111,[.raw 2 0x35fffd5 23 0x1380205390a370a3405310f2d041904180a1702121913]⟩,⟨2,0xf5fb9c5f95fa538c3bc7e9f2,0x110101011200,[.raw 2 0x35ddd7f 48 0x463a233728361e341930282d142b0a2004190218021702114619143a0a3705360a350530052f0a230219061602120f15]⟩,⟨2,0xf9d771adc1758b09ef3bd550,0x110120001110,[.raw 2 0x35dff57 48 0x283a23373c3523343c333c2d01280a240a1d0a18021446035f19233a0a3714360a340f3228230a190418021704122815]⟩,⟨2,0x17b257a7d6681d228a8d0a662,0x100100120100,[.raw 2 0x37df7df 32 0x23a013701350130012b0223020d0a360534041d02190218020d0a0c14030f11]⟩,⟨2,0xd5ebd09745fe13be94bbefa,0x100100111200,[.raw 2 0x37df57f 23 0x12b02193a0a3714360534053205300f2f041d06151913]⟩,⟨2,0xbe0ad14a154430d2d0dd6574,0x1001010200111,[.raw 2 0x1f77fd5 46 0x143a0a3705360a350530052f0a230219061602120f15193a0a37053623340a310530192d3c243223021908122317]⟩,⟨2,0x3c8ded2374ed3c2c4a43c08,0x1010210100100,[.raw 2 0x1df77df 10 0x13202013a0203020106]⟩,⟨2,0x3b8c13824865d420cbe7ceb2,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x132020304053a0538052f052d052b1423041d041902120f13]⟩,⟨2,0x2c6d8e780d5c4676fbdb683e,0x1010120101100,[.raw 2 0x1ddf75f 29 0x132020304233a05380a370f340a330a2f0f2d0a2b041f0e19020d1e17]⟩,⟨2,0x1db9090ac07bd2f66c2b08820,0x1110010000210,[.raw 2 0x15f7ff7 29 0x13702283a0f360a3505340a300a2f052d052b06200419081602121419]⟩,⟨2,0xe74229eb6d8487350e652f6a,0x1110101020011,[.raw 2 0x15ddff5 42 0x53a14370a360a301e240a230a1d041906120a031915043a01370236013502340130022f012b02230213]⟩,⟨2,0x519e7c8018ea2f37670a45fa,0x101201010011,[.raw 2 0x377ddf5 10 0x13a0201040132020304]⟩,⟨2,0xbae488d13bd1763aabc81236,0x110100020101,[.raw 2 0x35dffdd 23 0x13a0138013006053705340a2d0619021802120a030a0f]⟩,⟨2,0xe9275d7192d5c4d87da6712,0x110100021101,[.raw 2 0x35dff5d 21 0x12e0205390a370a3405310f2d0e19041802121911]⟩,⟨2,0xce616b987d2cd5c5698bb92e,0x1002010100111,[.raw 2 0x1ff77d5 31 0x143a0a3705360a350530052f0a230219061602120f15013a0134012d020c08]⟩,⟨2,0xe32f1c853dda7a68cd7e3210,0x1110100021100,[.raw 2 0x15dff5f 38 0x13a01370130020308323a2d352834142f1e2c1e2310210820081f061c081a3219041501871b]⟩,⟨2,0x64d9969169723bd5e9fce146,0x101201010001,[.raw 2 0x377ddfd 29 0x13a021e360f350a341930052d3c240221021c0a190216161416107d19]⟩,⟨2,0x1bb53969765fd6f5b0b0f1ad0,0x101101010002,[.raw 2 0x375ddff 23 0x13a0205380536053305301e241423021908160a031e13]⟩,⟨2,0x4702a68dfa9597b4c67d2f58,0x102101011001,[.raw 2 0x37ddd7d 25 0x13a020304053a0a3705340a320530142f0a23061d04151913]⟩,⟨2,0x6df600c12fcd25de79e4bda,0x1102101010001,[.raw 2 0x17dddfd 27 0x13a020c04053a053805350f340f2f0a2d0220021d041602151915]⟩,⟨2,0x157f161c1486c2d353d9284b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf39d8de389530cb11d5c9cc2,0x1001010110201,[.raw 2 0x1f775fd 27 0x143a053805370536053205301423021a0219041802160f17012d02]⟩,⟨2,0x6f15c539a45761ba622e39e4,0x1001021110001,[.raw 2 0x1f7d5fd 48 0x233a0a3714360a340f3228230a190418021704122815283a23373c3523343c333c2d01280a240a1d0a18021446035f19]⟩,⟨2,0x2d0bd87695f1bd9a2e1d3d5e,0x101001210011,[.raw 2 0x377ddf5 25 0x53a0538052f052d052b1423041d041902120f130132020304]⟩,⟨2,0x47671c99ea2af879f7f5c27e,0x1010120100,[.raw 2 0x3f777df 39 0x33a01370136013501340130012f022310053a14370a360a301e240a230a1d041906123c031915]⟩,⟨2,0xc11b8e66b53c8680e31a3dc,0x1010100121100,[.raw 2 0x1ddf75f 27 0x13002233a05380a370f340a330a2f0f2d0a2b041f0e19020d1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3359.length) := [(0x13f7a6f7d00992bc0b598079c,13,13),(0x2048dcdd9f8d7523bf793a17a,15,43),(0x3cc5c77d0f3d492c45633cee,15,48),(0x2c5af35e644c1a5bc3c677e4c,17,18),(0x9a395c472aa2a76524c5a92c,18,18),(0x10c8c83101273cfe699a8ab48,20,25),(0x1a069d1517954075727bdca8c,20,52),(0x1d69f5411469eadcc12831fa,20,53),(0xa74df52b4f4a03456d43d008,22,22),(0x736f24423d47f20bd89860b2,22,52),(0x38dd08f80f2028e2c099675f6,22,55),(0x15538e3b0936cf5e166655804,22,56),(0x3c59d42f118d507edfeca774,23,25),(0x25f2d17cf18aab6820ec9a058,25,25),(0x88cf46909ba3e3798039798,25,41),(0x5557d1b9a4efda7edbfad556e,26,55),(0x44beecaa39b210be2e338e10,27,52),(0x9312b25357ebefefe9e0677c,28,56),(0x13c0783c5d93fc02511d9a3cc,29,29),(0xbab14aeabb12f4eb0d087fd4,29,32),(0x6f2e0cd98ebc2476c44542,29,39),(0xbad3bdcb8497fc94c220bec,29,44),(0x308d94bc87076893720d4f2c2,30,46),(0x4c52a021f563e8de6dfb312a,30,56),(0x6ce3e477db5ac7a73e55f1dc,31,31),(0x14406c57cb272c6d60d344928,31,33),(0x1352889f07fb71f4d33f29810,31,56),(0x156756744beb6ce5471a78c4c,32,32),(0x40df4fe20bd4f0d551bda5c0,32,53),(0x8fc8d62aab8da8a76c3b76914,33,55),(0xd57f753ad4b6719a085ac482,35,38),(0x1cc64942fadc10bb5e46e7fe,35,41),(0x4e074424aa1016e58fad222a,35,42),(0xdc3c82dcdb8982b8ff67fe4d,38,45),(0xce31673d08d136b8fa779dd8,38,48),(0x1842d45763bf5921f1d67a095,38,53),(0x335bf630262cdcdf963472f8,39,45),(0x3b72de39125c7abd32e701eb,39,49),(0x44cf4233ba156079132a24c0,39,52),(0x8a120dce97d473bc1057f05b,39,54),(0x61cc52c3aec9fe7ed8eb43e4,39,55),(0xd4b2a939d64cb5fbe5e9cd69,39,58),(0x54ba775156bc5ecedbf8579d,40,46),(0x1f6a9e06db2945f506c9684c,40,48),(0x19f798a86e6498bdb2c8ce5,40,50),(0x172c336a3a6061c9e30f36c24,40,52),(0x124048f18d448c2ac1443e301,40,54),(0x1417fb0c9f237d5854ef1fd9c,40,58),(0xb7c9a69e2b289ef42b3c419,41,48),(0x19924057ca640c895bbaccca,41,52),(0xb59214e65ee5e9208ee42af0,41,54),(0x1a22b1122877cb33a189e35ce,41,58),(0x7911da601d75cf0f8a210eba,42,45),(0xb71011d08c57582339c5874,42,48),(0x6458a9652bb79cbd4b7e0b16,42,50),(0xa199a305792732b8b40d81ec,42,52),(0x7382b2a435b74935f3db7b63,42,53),(0xa34a909e397ceb70c7b8e91c,42,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3359

namespace W113Vega13.C00.N3362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xf733ed4b8850a608b1e56b89a,0x110201011000,[.raw 2 0x35fdd7f 21 0x13a020535011d011801160112010e050c05000511]⟩,⟨2,0x5961d70b83600dd8b78bc42fc,0x110101021000,[.raw 2 0x35ddf7f 17 0x13a020532052b021d041a0219020e0a0d]⟩,⟨2,0xf01d249afb0d7753630a48b94,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9c5a513f7a423f3f9b2b029d4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0x3ad6884f812aff1ccb4fd6468,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x754e62aa0a1900f3b8d62c39a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020004013802]⟩,⟨2,0x56981e9f54b9b5177c3e92a62,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013902]⟩,⟨2,0x1b73530551d39b1f804cf369a,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f02053a053714240a230221061d02190a001411]⟩,⟨2,0x336b5d0647b0b54e114c5780e,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020a3a053905350a32052e1423041d021904120a000f15]⟩,⟨2,0x1c3108918ed4e86bafbd59e3c,0x1001201111001,[.raw 2 0x1f7d57d 27 0x138020004053a0a370a35052e052c011d011b0118011401120f15]⟩,⟨2,0x7c82d2b0383a019afc786b142,0x110101010021,[.raw 2 0x35dddfd 21 0x53a053714240a230221061d02190a001411012f02]⟩,⟨2,0x5f73ef006ce7423a6d68939b8,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a14370a360a350a30052e142b041906180a172815012c02]⟩,⟨2,0x365ef795bcf22d7f0be1dc094,0x2110010000110,[.raw 2 0x35f7fd7 8 0x137020138020004]⟩,⟨2,0x175323ae0fd9c9064385636f6,0x1001101211001,[.raw 2 0x1f5dd7d 38 0x138020004373901eb3701963537347d2c552b012a02a22301b42226200a1e161d0c16039a1b]⟩,⟨2,0xbbe6b20e456a11fe4bdd4794,0x110101210001,[.raw 2 0x35dddfd 25 0xa3a053905350a32052e1423041d021904120a000f15012f02]⟩,⟨2,0x3a217c42f9086c3e85decee2a,0x110210000110,[.raw 2 0x35f7fd7 27 0x53a0a370a35052e052c011d011b0118011401120f150138020004]⟩,⟨2,0x2cef54734d42acaf21ec7f52,0x1001210100110,[.raw 2 0x1f777d7 23 0xa3505320a2f041d02180212020e0a0c0f11013a020004]⟩,⟨2,0x6bd8e91781160632df8f107f0,0x1001210100111,[.raw 2 0x1f777d5 21 0x535011d011801160112010e050c05000511013a02]⟩,⟨2,0x432384237e0f9c4107242b530,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053a14370a360a350a30052e142b041906180a172815]⟩,⟨2,0x1734dbf6bd04a873144522740,0x1120101000110,[.raw 2 0x17ddfd7 8 0x131020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3362.length) := [(0xad1e1fc414a7693289a75d4d4,13,29),(0x192307208f29e30c8caeb346a,13,55),(0x1672c609b306c6b86cd0fff374,14,14),(0xf2cb6d906eef646b17218ad4,14,40),(0x162fa84f211473ffa7f4371126,14,44),(0x409fb8a62cb347c2e3e3ec464,15,54),(0x5105222abdf06f3a5ce301d84,16,26),(0x8730e9f938f6499f09522a5b2,16,46),(0x7befc4ae1d8be41576a33705a,16,55),(0x6a66810d54578784f8874eac4,17,18),(0xb7c1ff0337df517f58133756c,17,19),(0x6b644756fefd0330ac3d2daf0,17,35),(0x28a9106f86acd5f561476e46,17,39),(0x119c9bedb4618a8ae403f43180,18,29),(0x2a0582da010cfd0504e2839e,18,38),(0x2b00b4a7bf7c6f7dc0d18acd82,18,48),(0x65f9ae5393756e71a04d8e75a,18,52),(0xddaf57fd910d21a6ece6ab618,19,26),(0x4bb94f659584d444a037915a4,20,53),(0x26548e8dc379fa294e93ca8a8,21,31),(0x5ca12afa59e3ed419194a4c,21,40),(0xfd72daadc2f212315092d38,21,42),(0xe825e9e2479a74eb92b59f76c,21,53),(0xab7fc51285c0e7c9ee98c7ccc,22,24),(0x1defb1ad66c2c7a5fa09f2a44,22,39),(0xb17bf08541fe47726d316dc6,22,40),(0x4dc073ec47aef2ef7975fc4,22,42),(0xbb5d4e192a40cd9a21b05396,22,43),(0x123e046f6e97a5dd1069265554,23,25),(0x5ab9615cb534874d4265e7d96,23,53),(0x9f55bdf3c08ed6bbe844d103c,24,25),(0xe2d8d49995d0b53d2f2048602,24,53),(0x9d16880403bda2434d44d8cf2,24,54),(0x145385b119fccec06514a99e4,25,25),(0x729e380d8acd1c86faf6c1bcc,25,29),(0x18bca3b5532e4edb9d8e79d0,25,31),(0x12cbd8e5e2b57f7e06f6e990,26,31),(0x3b71eb3bb2a7bd404c1eb77532,26,51),(0x1064173a110a44d4750e8e347e,26,53),(0x1b72684fcb3a86d413a1edd176,27,53),(0x170e92cea0a4f8ced8aca83090,29,31),(0x24df34be902e883d4d2670017c,30,46),(0xa0a0710e4551d844f136807ae,30,53),(0x70e0e2c1ff4c4d084ac55919e,31,50),(0xa76322b3486959e2683bbb64e,31,54),(0x5793aea29d781163589d1f3da,32,43),(0xc395633ac1de26bee8a23478,33,33),(0x24d1a9747b235e659ccbac88dc,33,53),(0x1eee8d5bd5d1190b8697d33e18,33,55),(0xd6b434274473127200f78c44,35,38),(0x45476eba9def569503a7194a4,35,39),(0x415a1feceae3b467e7029863a,35,42),(0x626a2e5cb4917a070cff9021,38,45),(0xb7016e77113f4b6ca8fa3b25,38,49),(0x6ddd23b00410e01af7214ae6a,38,53),(0x1327af73d268b7bda486f34b,38,56),(0x3256c77570864db054a0c610b,38,58),(0x2c88486464b5bd68957f307d,39,43),(0x45c33f30f819852ddfbb67fb,39,46),(0x6ff28dc7160bf0ba5af68bcb,39,49),(0xa41f442ddc2b3b3658f172cb,39,50),(0xbcd0396fb5f68fd8c432a86f,39,55),(0x6865a4d44cfa0c6bebf2b05dd,40,46),(0x19b5f7922acf66bd896a18f9f,40,54),(0x1c0b6d6b36e1f962a2fd6b8cc,40,56),(0x2e5de66093d475471ed1f938e,41,53),(0x4bd784cb1e0a5698a8c03761,41,58),(0x47cd3130d276e965fd550ca0,42,50),(0x5b7c94fd3199462e4b41d693,42,52),(0x298e44ba9f0757d5d8a45c776,42,58),(0x16b51ca47f15b6d623976f11e8,49,49),(0xbed5e1d35e5a53874efd5bbf1,50,54)]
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
theorem conclusion : AffineWireTree.Solves t3362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3362

namespace W113Vega13.C00.N3364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbd86441ef9fd0bbd348b1a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0xc5a3949bf5958358213f6c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020004013802]⟩,⟨2,0xb8b35e6cb933f326978036,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1370200040138012c012b06]⟩,⟨2,0x620b1874d1beb43c378a2c,0x110101011200,[.raw 2 0x35ddd7f 8 0x13b020304013a02]⟩,⟨2,0xb6b477032396734c1cb43e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37d25ff3cd464125535462,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2089e51fdd1c0f123ad86e,0x2110010000110,[.raw 2 0x35f7fd7 8 0x137020138020004]⟩,⟨2,0x867844cac5daadac247fb2,0x110101010201,[.raw 2 0x35dddfd 8 0x13b020004012f02]⟩,⟨2,0x35b2cf49ccbdc93cfb2098,0x2001101111000,[.raw 2 0x3f5d57f 8 0x138020137020004]⟩,⟨2,0x61d6b9bb3c2f5c3d4dee16,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013902]⟩,⟨2,0x5c0e156618f992c97888c8,0x1001010100211,[.raw 2 0x1f777f5 8 0x13a02013b020304]⟩,⟨2,0xd149f88ef5cfa40e5b19f2,0x1001010101210,[.raw 2 0x1f77777 8 0x12f02013b020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3364.length) := [(0xaddaa3958f2e5e0a182cb0,13,29),(0xc5447ce973838094d50bc,14,29),(0x54421affb9fc9f2d0cf11cc,14,55),(0x2acfb1d250aaf1e7495f432,16,46),(0x99590a936edca02d45a3b8,17,29),(0x14701d376c1569fc6faa0c0,17,35),(0x17408cab174e2595c07575e,17,56),(0x3010e73f5f563197568494,18,18),(0xa0b69986a1912dd698d074,18,22),(0x713db1d5ae99163ffd71e4,18,49),(0x121e4c562d600ee5f4bd238,18,56),(0xf9936034edefe22614df9e,18,58),(0xc6dc23e05c9823cdf0c624,19,56),(0x201c186682c98c5e89fb97a,20,53),(0x17f287431dcb11373fc4604,20,55),(0x2c92537f579f972cb46a152,21,44),(0xfae70bc9c025e09923cd06,21,52),(0x6aa4ddc7032c93fdcd9b12,21,55),(0x2570aa14e666fcc26ca280,22,24),(0xd491e923cc4436e45a818,22,39),(0x66d590b8c1126f836c4b0,22,40),(0x224f9f02452047d76868d3a,22,47),(0x7f161a424af33e7ef2bf38,22,53),(0xd9beeeb351bdc8805a8564,23,25),(0xa7496d4aee0ffbb6e046e8,23,29),(0x19aaf179da57146f6e5f160,23,52),(0x3e1874694a94f7e32307b90,23,54),(0xf8e36aacbfeadd2a4daebc,23,55),(0x59e1bba656cae65dddfc90,24,25),(0x37f4160aa3772ecf1f8834,24,29),(0xa0b57949ccbb89250a2076,24,54),(0x382e9b51bfcc3830a15b10,25,29),(0x817399aee84f9249dc391b0,25,36),(0x13a8307d13f6f9dab795362,25,46),(0x11c3a7e649ca9fb9d71d6c,25,52),(0x10512e45cb348d15a7e7f8,25,56),(0x1a32b230c6d8efae6109eec,25,59),(0xfcce8b4c272fe3b4c04c74,26,29),(0x4b4d9ba101c468d41854ba,26,52),(0x251abb6964957f50dff772,26,53),(0x31425922ccebba319c9be76,26,55),(0x873035ca258c964d274ba4,27,52),(0x4aa9afb66b92027dbdff24,27,53),(0x1129a9a4606f60e0713badc,28,35),(0xd6e839c7e36fd357d7712c,29,31),(0x2f6d5750b47043d24d99a80,29,44),(0x20717e771210e022f8bb846,30,46),(0xe8d10dd355bb17558ab60,30,53),(0xada69f9f02933d2a100a,31,52),(0x86e908ab544967ad726f24,31,53),(0x16dc3be957d472f7edaef50,31,54),(0xdc60052be9a1f54b499cda,31,59),(0x2028590c6dfdce1ad1ac5c,32,35),(0x161e8e61c469084e423e6bc,32,59),(0x4336b1fd315454279267130,33,36),(0xac8daea31c2bc49f5f7de0,33,46),(0x493290c50721bd9bb0a8bc,33,52),(0x2091e9fa11d3ae585cba58e,33,55),(0x3a05bf328b57ec199c0f62,35,38),(0x3ddf72203e8b2b502aa748,35,43),(0x333d9a4f2718cab47f1df36,35,46),(0x64451baeb8de736d77d5c1,38,53),(0x2043d5c6b01bf8a4916473,38,55),(0x2855f67d809da4a7d6e0,39,49),(0x97aa26a267635bff415ba,39,53),(0x2b3d4411d3249ce08f3e13,39,56),(0x115c7e60f23c119061db0,39,58),(0x6f0e3f2b704a1e5e798253,40,46),(0x160fb9bfbaf3701861061d,40,50),(0x1bb7833063a7c024953f5f,40,54),(0x95b375c526aa7ceead3c5,40,59),(0x149e9d7ce985fc5da9261c,41,46),(0x1c2083088f0fce507d28de,42,53),(0x7250aa045920e3a8b2070d3,45,59),(0x223f7d4309cf012a93ae5b,46,52),(0x4cc9fcc4fd91f70c84d9a9,52,54),(0xb4809caa1e1c9551e80a60,52,57),(0x350439d65ff1f742479fbbb,54,55),(0xc6d45a0dcadfc16b83267b,54,59),(0x1d9d935f9517f0567e62942,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3364

namespace W113Vega13.C00.N3365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x52d2d424341b042585d8da008,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02143b05380f3705360f31192c0128041d021902120a0e040d4619]⟩,⟨2,0x66d46899315e17255c4f168ea,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0201cd3b1e384b362d34019b3255315a2d462c072801e623501d4419561503ea1b]⟩,⟨2,0x38f7823142fae82c3d2b91504,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0x4c3e5cfc1cfaed6e006161e6e,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1370200040138012c012b06]⟩,⟨2,0x3535013d4688ee94c7c367b1a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020004013802]⟩,⟨2,0xa3f06c3db2eaa5aa2fc9d3332,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d02053b0537052e0a22021d061902180f0f]⟩,⟨2,0xd3cc7098c60d03b3a37c3106,0x1211011000011,[.raw 2 0x1d75ff5 29 0x143b05380f3705360f31192c0128041d021902120a0e040d4619012b02]⟩,⟨2,0x6c34044894e1cef1a3a4637a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5380f370f3605340532052e192b1e2406190a1804172d17012c02]⟩,⟨2,0x2ae372a49d0f02f97a1497370,0x1001201111000,[.raw 2 0x1f7d57f 30 0x13802323b4b3701c835193301af2e012a0428141f281d0a19280e01fa17]⟩,⟨2,0x1961c05e48547ec4a874a798e,0x110100021101,[.raw 2 0x35dff5d 35 0x12e027d3801c8371935643401af2d192c4b2b022703261e1d01f0191e180a1103c21b]⟩,⟨2,0xecfb673dbb5f9e04f07a0d6e,0x111021000011,[.raw 2 0x357dff5 27 0x12c0205380f370f3605340532052e192b1e2406190a1804172d17]⟩,⟨2,0x603312a09545a5d9358eb4f6a,0x1001010201011,[.raw 2 0x1f77f75 17 0x13b020532052b0420021d0219020e0a0d]⟩,⟨2,0x4ce7976257c4b27eaf12522e,0x1011011200011,[.raw 2 0x1d75ff5 35 0x1cd3b1e384b362d34019b3255315a2d462c072801e623501d4419561503ea1b012b02]⟩,⟨2,0x1cf6938999d352061c72e5dc,0x111201011001,[.raw 2 0x357dd7d 12 0x138012e012c060135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3365.length) := [(0x3bee3913797fbf995b314b10e,9,42),(0x16d4181620280f37750d15f18,14,14),(0x3974739bd2064190d2b37a38c,14,29),(0xc9a8aac27265fa80c3c74bcbc,14,55),(0x1a797121b4dc7bbad1071d1c0,14,59),(0x5de28e837b1ebe471179aa038,15,55),(0x179c07527332709757166135e6,16,46),(0x3469cfe015bbd31ab0818a190,17,18),(0x2cdaf46f46b3763944eea5d0,17,35),(0xa5dc2a7c7a76be007ace1258,20,53),(0x254e1ae8017e1e581dac3f95e,20,54),(0xdc3bcc520de015eb5d17f734,21,29),(0x5213247ecf3ed7c804c234e9a,21,50),(0x76994e3c2769db16cb1033330,21,52),(0x8ee7ebcdc723fef893b080b18,21,53),(0x773e641b2b4c3c2e4f5f771d0,21,59),(0x39320add9aaf3998f50348e24,22,24),(0x2f7b19ae366d287d666ef6ae6,22,46),(0x7a0bbc81d4cb2200ad8a8c770,23,29),(0x59dc81137870d1a68d10be658,23,54),(0x6855b1fd74cdf9494f67c061c,24,45),(0xce90a1c44df85ea9981a4134,24,50),(0x64d9484dc4930438524c147c8,25,25),(0x9a83e6ad9dedc6bc3f88dc0dc,25,29),(0xf684f63d8521474d9b52eb6,25,40),(0x16fc1055aead27bcd56eb7ec72,25,50),(0x1c8f84c6d5b2364c6afaaf35e,25,52),(0xdd6a4b0aecf937e9f0da5efc6,25,55),(0x159d8351ada35192dc6c47f76a,25,59),(0x71ee67a72afdeedee8ce19330,26,52),(0x1d8d8786a700f13f09d9aedd86,26,55),(0x9871bc75cd71e455d30e6c8d0,26,59),(0x25221a37c6a3f950674d4338,27,29),(0x33af0d5b6d543448e255059f8,27,46),(0x63ab8cccfb326780159769944,27,52),(0x2a684057553b989fc25f27c60,28,29),(0x8b6abb815b3f426f178ed4ef2,28,43),(0x1e20c8c4328e99193842a8368,28,46),(0x524910e90f371504884f4528,29,32),(0xa7ecf082c5e2e915b995f81ac,29,33),(0x98d5d02a2ec5dca354845478,29,38),(0xf88d9a058e028313ee7850942,29,57),(0x1313d873db84ca90de325bc2c,30,46),(0x1b644787a565692380f052c9a,30,50),(0x7554ad692802a56f8c8b4800c,31,46),(0x7378ef7a2ba948d5166fdfa42,31,50),(0xa02bf0453d509e4051dd6ee9a,31,53),(0xd4d495f9fcd7ebb83e693df40,31,54),(0x830179753b5c468ce409f3eaa,31,55),(0x3bed50802dabe8ce700098986,32,43),(0xb2900f32db6473b320317df54,32,52),(0x5845594be1fb702db753169e0,32,53),(0x2e058184e6b76559731d38b0e,33,52),(0xddaa896e779068568c95ab1b2,33,55),(0x1344f6ec59493d791695257a98,33,59),(0xb32fb6db2668fe9f8e6ef2aea,36,54),(0xc20a28f7593f6eecac10081e,38,50),(0x1bf6df20b0ce19c31b162e72,38,52),(0x9e4a863d78cebbe74bed86fc,38,53),(0x7c39242da2f9549069eb2efe,38,55),(0x1bb311327d383b347e1ac741e,39,45),(0x1c05582e6bda8eb39da7a14ae,39,46),(0xc89566187aa71e528b460609,39,49),(0x100632827444cbeb9fb0b0afd,39,53),(0x89c29be062013700a8b20014,39,56),(0x1392fcc17593323b30d877ae4,40,46),(0xaa1326c38c7d012a2a5c1e00,40,52),(0x8b2500c7b13e2ee0df8c6d02,40,53),(0x252b404b6dd3038cb3e9100e1,40,54),(0x2940cfc05bea3f3b2dd06895,40,55),(0x4b65f524b3d55c4f1682df4b,41,46),(0x18aa7a738ee94ac0a5d4cc4a,41,52),(0xa852e4885d306ddb4ea0eec9,42,47),(0x650eaaa2f281164b13d5db6f,42,55),(0x12c482af338510f6d9ed0ada08,43,43),(0x51629b158fdb5ae5e6e1c09d0,50,54),(0x29418e6701467002540a3992c,52,52),(0xe5bf5a245a18158d4cca04b0f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3365

namespace W113Vega13.C00.N3366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x75d117196676958865f8e81e,0x1000120111100,[.raw 2 0x1fdf55f 29 0x5391437143605340532052e1e2b2824022008190e1806173c19012c02]⟩,⟨2,0x261de9cbadf8425c5b4fea68,0x1200100111100,[.raw 2 0x1fdf55f 29 0xa3919370a3605320a310530052e2d2b021a041902180c123719012c02]⟩,⟨2,0x1894e38d933588476c1997b26,0x2001100111000,[.raw 2 0x3f5f57f 10 0x1390201370206020006]⟩,⟨2,0xad7df9368212c756031685bc,0x1001100112000,[.raw 2 0x1f5f5ff 10 0x139020136012c012b06]⟩,⟨2,0x1650eca6b9657e9d44c55bca4,0x1001200111000,[.raw 2 0x1f7f57f 31 0x13902643732357d2e042a012801fa243220641f0a1d501b5a191e0e03f419]⟩,⟨2,0xd6f946f6c14e81a818577b36,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b027d394b3732364b334b3101fa2c012a04280a1d28191412280e02f719]⟩,⟨2,0x284d28a2e6201ae994a1fc72a,0x110101001120,[.raw 2 0x35ddf5f 37 0x12d0203903901e1370196354b3302c52e01fa2c032a022802ac22141d501a02b61905ee19]⟩,⟨2,0x586d8a834687f52c92923668,0x110011002111,[.raw 2 0x35f5fd5 10 0x136012c012b06013902]⟩,⟨2,0x21be5aff72fed5401a2cce6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020004013802]⟩,⟨2,0x11ea108b631b1d4f2278cb24c,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1370200040138012c012b06]⟩,⟨2,0x1685e1ccb609d416df85144f6,0x100200111100,[.raw 2 0x37ff55f 23 0x12b020f390a36053505320a2c0a24041d0217040e0f13]⟩,⟨2,0x8afed32c2bf7d7b62e1d9ea8,0x110210000111,[.raw 2 0x35f7fd5 27 0x5390a37373514331e2e052c0128021f0a1d0a0e14003c17013802]⟩,⟨2,0x2df496248cac3b103ced07ea,0x110011200111,[.raw 2 0x35f5fd5 27 0x14370f35232e142c022a78231020161f021a1619020e5a17013902]⟩,⟨2,0x62ecf78b57da56688255294a,0x1001010110021,[.raw 2 0x1f775fd 37 0x3903901e1370196354b3302c52e01fa2c032a022802ac22141d501a02b61905ee19012d02]⟩,⟨2,0xeb87c191011b12d11b4f394,0x1011011002011,[.raw 2 0x1d75ff5 10 0x1390136012c06012b02]⟩,⟨2,0x6b2dc71005637ed9bae41876,0x1011011200011,[.raw 2 0x1d75ff5 34 0x1c83901c83619357d324b2d01af2c062a042802de233c1d50191e16039019012b02]⟩,⟨2,0x31416bc43089dc5ee726be3c,0x1211011000011,[.raw 2 0x1d75ff5 31 0x7d394b3732364b334b3101fa2c012a04280a1d28191412280e02f719012b02]⟩,⟨2,0xdff2fdd3c94ed2c5cd5e6442,0x2110010000110,[.raw 2 0x35f7fd7 8 0x137020138020004]⟩,⟨2,0x1224cf74690aee12da139af56,0x1001010110020,[.raw 2 0x1f775ff 25 0xa390a3705350534052f052b021d0619020d1413012d020004]⟩,⟨2,0x13a475639fb23350f07b19c8a,0x1001010120010,[.raw 2 0x1f777f7 25 0xa390a3705350534052f052b021d0619020d1413012e020604]⟩,⟨2,0xbbcce0eb4d372480e9d707e0,0x110200011101,[.raw 2 0x35ffd5d 35 0x12e020196394b381937193601c8357d3101af2c01280427321928170a120a0e02ac1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3366.length) := [(0x88546d5ca2c8da8322a26fec,13,29),(0x53436fc5c183df935340d94d2,13,55),(0x1b9e8d7d03e7bf1f9376dd084,14,14),(0xce2ef03a06761e756964a2c0,14,18),(0x47ccb58b83e3b5c848d26d8,14,39),(0x322f78e34171cb6107fd90f0,14,42),(0xb6e62b2714c3980b5c7228a2,15,46),(0x4f31883f305e8a1513d16995a,16,46),(0x2021a2cc99c5c68967f586a2a,16,54),(0x1e62c6af106b309a60f6d4f0,17,18),(0xd6debd14a14931891e957644,17,29),(0xae6f39a5dc787177dcbacbde,17,55),(0x720294330dee26835b554a58c,17,57),(0x2b2b7091a6a04720dc8fe0434,20,53),(0x1bdaf6a3507701c9886cd6d04,22,25),(0x16abd0f1cbbef06d545e32288,22,26),(0x15968a9c4b012de2b0233d0ce,22,52),(0x4a5b50296e424bd0e04c4916,23,45),(0x41165ed3d7e5443221ba3158,23,50),(0x1586c2727dc2be91171c4acc4,23,53),(0x113bffc172bda1883b2648200,25,25),(0x4092e2afa1887a20d13f344,25,29),(0x66f0d3a42f9af4dbeb4e922a,25,41),(0x4cb7ac3d57fc90aa71a4689a,25,48),(0x688cd0b1ccfbedad0f81f548,26,29),(0x605efb41411228d1a68002290,26,35),(0x1a271469caca19de995525fe,26,52),(0x8e5af0f19f4987da98ffe07fe,26,55),(0x2578181051d88a89604e0ff02,26,57),(0x30c1768ba5ad716fe70eb428,27,32),(0x13f9f9afb9154464b3a195e42,27,50),(0x20274853fe5b18987eefe031a,27,52),(0x1401c250f118275a710175e24,28,29),(0x9fdc2ea92a0ebe8fe7e528a2,28,46),(0x1a3f52e55bf09255a651a5c8,29,39),(0xcac8487b3b6c8625d2bee772,30,53),(0x60460ccc6748779cde319bb2e,31,45),(0x1fbdbe6d619fe3d3c8f68eb94,31,50),(0x357ca34f885ba21cc355b814,31,52),(0xc297fcfb4fc813fbe4eff0c,32,40),(0xc5891ebd6c354fdde2913e2,32,42),(0x9aa8e1d6821f44f60623e0ea,33,52),(0xdd02bd952ea368490411ad86,33,55),(0x23c87569e8ed47845fdae03b0,35,38),(0x134040ecdc8b47458c39006,35,40),(0x3815f370e27f831e0ebb558a,35,41),(0x1448808b54c03104713bb13a,35,42),(0x95fc02f032802826001a3ce6,38,44),(0x15e1c696a2339ca74ed71f79,38,45),(0x31cac8008d7216b97c0534d8,38,50),(0x481d2824b3fb9cacb7d07f93,38,53),(0xc701fdabb0995986549ed0e,38,55),(0x1bfc96018b5e8b1f3cd500982,38,57),(0x1e235b61032f0807c11214f1,39,45),(0x2754a0edd3cd03939132d790,39,46),(0x3c06153abc061b4abbcb2dc8,39,49),(0x3c3cf8b02b640127359dab11,39,53),(0x55a526dd71edc32363a561b4,39,54),(0x78c353e97926bc95432bf5a3,39,55),(0x6f5364e42fb7bc32e5c124c,40,43),(0xb846c4be8cba59ce64f161b,40,45),(0x9c6d7c1cb5e29f4cd719825b,40,46),(0x3e739dd1f8c7273e8e86666a,40,53),(0xea935916794073fbd57982ad,40,54),(0x5b5bf889813a3f2e421ad683,41,52),(0x79c0f505ef9cbc3e5be39596,42,43),(0x1d95c7d1b0f57f3fd803086a,42,44),(0x4f126375489beede5d655862,42,52),(0x1448bc84676be865d1c3eb38,42,57),(0x3b22a369d38de62dcffff2125,50,53),(0x11e4d3616648e96713c9af4e4,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3366

namespace W113Vega13.C00.N3369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x50af5d12ff9d3a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4a3aaf1bac84918,0x1110020001111,[.raw 2 0x15fff55 8 0x133020138020904]⟩,⟨2,0x11b1def4c99ec48,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3250192a9104130,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3805360a3305300a2b0a24021908180a0c1e13012c02]⟩,⟨2,0xdc56024b4508a8,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205390536041d02190218020d0a0d]⟩,⟨2,0x76d8ab6ccb82158,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f0205390a38053205310a2e052c0a241e23061d04120a001417]⟩,⟨2,0xbc61dc70733768,0x1020010101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xbbcdf741c922a0,0x110121010001,[.raw 2 0x35dddfd 12 0x138012e012c020c08012f02]⟩,⟨2,0xf3465c81069b0,0x1011011200011,[.raw 2 0x1d75ff5 31 0x29339323632354b2d322c052a032802276e1d78193216281202de19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3369.length) := [(0x28f90bafa9480540,2,18),(0x51b2db46703cf550,2,36),(0x5ae46b7f6f864c70,2,53),(0x1e8b202e2a2e4b0,3,13),(0x1648d4fac0b8bf70,3,14),(0x1fb8aad502ecc958,3,24),(0x11268cc3d98167d8,3,56),(0xb5fc7efaf29708,12,24),(0x1cf7d31ddf756c20,12,25),(0x46345c6adb7abd0,13,52),(0x51a5de4a4393d60,13,54),(0x301f650fdf13080,14,18),(0x7b48b6dbbccbeb8,14,29),(0x9a9bdadc1040620,14,44),(0x681601691173510,14,45),(0x74be0c34a3d7818,14,53),(0x64c77207da538d8,14,57),(0xafd7445302cc30,17,45),(0x1954ec4a337a878,18,43),(0x77eb5d0e977b6b8,18,46),(0xc9ab5a898d47b1c,18,55),(0x14e1231726c95b2,18,56),(0x332256708c86c4c,21,53),(0x348135d23525dd0,21,57),(0x38bb9ea8705d2e0,22,56),(0x70882a18ec06450,24,25),(0xde9e0c8cf599eb8,24,29),(0x2a3ec829ea3e9348,24,36),(0xa25cfba5d7cad3c,24,47),(0x2a404edf1a7e010,24,49),(0x123233710aea6b98,24,57),(0x16c53952aed57d0,25,29),(0x10c731c4879128,25,47),(0x362d0a992aa28b0,25,51),(0x17718d9154b7c0,26,29),(0x3898f91ac9a57cc,26,53),(0x2ac1b235ff05ba8,26,57),(0xadf92410f12dcf8,27,57),(0x61e0226092ef4d0,29,29),(0x47a533adf68185c,29,46),(0xc8dad894dd04648,29,53),(0x160438462561dd80,29,55),(0x3b345dee5f921d8,29,56),(0xe4a158711931678,32,57),(0x64d96c1db202740,33,36),(0x5265703c58ec7cc,33,49),(0x434b8114a66ca32,33,56),(0x519e378353c0,33,57),(0x1f92a969f1413d48,35,46),(0xf55d78ad46dbe9c,35,55),(0xe809205c56a8330,36,43),(0x3cbeaead8d57d34,36,56),(0x1bd55b91a4946ec,40,46),(0xd6259782f3820,40,54),(0xbd9524c7487aee,40,56),(0x20a18c11bec94,42,55),(0x1c908401d6e046c,43,43),(0xc1331cfb6643ee0,43,45),(0x7a44a72735cd4ac,43,46),(0xf1b662f4b2a7dac,43,48),(0x108407ba0aaa5ae,43,49),(0xaccd52b1d1c2d6c,44,46),(0x6402ed0ca5cff70,44,54),(0x7899ea468099494,44,55),(0xfef4d951e6aef28,45,46),(0x7ed8190e7abeac,45,49),(0x51724e4c40dbcb0,45,56),(0x117f0736cdea0484,46,51),(0xb89cd8be08f17bc,46,57),(0x20fef395b445170,47,47),(0x596980e94837fe4,47,49),(0x547ecfec5ac1e0,47,53),(0x3ab34fd2eff4385,48,56),(0xecab9c972c0e062,49,54),(0x192240d9af09ca4,49,55),(0xbb03c22cdeb69fe,52,53),(0x9111c853ca75948,53,53),(0xed2ee9c5d1e82e,53,55),(0x20e3903ecd7ed3d,54,56),(0x1e6f793023092a4,54,57),(0x26385e8086b155a3,55,56),(0x3b7a6c2a2db428d6,55,57),(0x2d064c06cb671d7,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3369

namespace W113Vega13.C00.N3373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3f3f06d328fbd0063dfc0,0x110020000111,[.raw 2 0x35fffd5 23 0x13c02053805340531052f052d021804170212020d0f13]⟩,⟨2,0x22347c2d8dceb534e4f69c,0x110010000112,[.raw 2 0x35f7fd7 8 0x13c020137020c04]⟩,⟨2,0x220610784e16b510690efa,0x110020001111,[.raw 2 0x35fff55 12 0x13c0203040138020c020906]⟩,⟨2,0x6edcfeccc07971cc0d2ac,0x1001121111000,[.raw 2 0x1f5d57f 23 0x53805340531052f052d021804170212020d0f13013c02]⟩,⟨2,0x3a5686b94934cad161378,0x1021101111000,[.raw 2 0x1f5d57f 12 0x13701340131020c08013c02]⟩,⟨2,0x2d42ff3404eda9740ca84c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e10cd0a44a853e6ec37da,0x1010210101100,[.raw 2 0x1df775f 8 0x132020304013902]⟩,⟨2,0xd4b298dbad657b9a18782,0x1001020101110,[.raw 2 0x1f7f757 12 0x12f020138012e012c020c08]⟩,⟨2,0x12b708a7c51014c9c5a566,0x110121010001,[.raw 2 0x35dddfd 12 0x138012e012c020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3373.length) := [(0xf09886f88eac2e028a09c,13,48),(0xd7bb4858b8f1c3f8d4918,13,50),(0x6f4caa0963262858325cb6,13,54),(0x163c99fac6d627b093fa7e,13,55),(0x127da9c364ca08689ec338,14,49),(0x2ade84b2a22e6f52d0f7be,14,52),(0x2b5860b178e98fcc92dd7c,14,60),(0x41969b2c74f013d6397daa,16,46),(0x150688c082bdc8ebce3310,17,29),(0x1033b2123c8314c05803bc,17,36),(0x3f3b53926f8adf565a43b8,17,45),(0x1331080d2593644b864a98,18,25),(0x330406b8151c573c2a24f6,18,43),(0x4332848f9f40527c9fdd90,18,48),(0x6e6ae6ea3400a05a037ee,19,43),(0x1835b97b195a4edc44bc4c,20,56),(0xe82bfdd5e4eca83e1176,21,44),(0x49cefde4a357ca95068d0c,21,45),(0x3209ad1030b932ba0f4b8,21,47),(0x1e7fcdd0ff039fcd2fc734,21,53),(0xc66080632677ca90968f0,22,24),(0x4c5e8894985cefd78438,23,52),(0x219936b4626cb828950696,23,56),(0x5e8d46d0c0382835e8c958,24,35),(0x2e6464ba8b51e14428c0d0,24,36),(0x620223b89945c1cd0f826,24,45),(0x547bb0eb912f2425079a10,24,49),(0x36be188495e7f40a396620,24,50),(0x730d4db8cadb9ecd5d8114,24,52),(0x10caced38cb223615100a4,24,54),(0x88dd71dfc0a82a4b64e38,24,55),(0x21c3663eb80a58f022febc,25,36),(0x60b80642ecd1f0db7314,25,40),(0xe9755008d20d87bfd8142,25,55),(0x37b695452502df6f526154,29,29),(0x2746d5542b3bf81ddc285a,29,43),(0x1d602e1a5c9deb8aab4f88,29,52),(0x350e6e429e396a86301346,29,56),(0xf43f5876f24bd07d7f5fa,29,57),(0x130d2a5aaf6e79f2932c16,29,58),(0x1bf06cfddd77e387f51522,29,60),(0x26b2073edbfabd8ef7e45a,32,53),(0x1a3644f18ccb1c31ea205a,32,60),(0x2e14e1336eac45d7a85fb8,33,53),(0x1301a535be5d03311a01aa,33,60),(0x1a122cc8fa47ee0d90bd642,35,43),(0xa5231d7a999973814b1f6c,35,46),(0x9fa14790c213b85f087666,35,57),(0x59f687dd6fd9557801b39c,36,58),(0x19c55d1e0dddf876df67e,38,54),(0x5265f53d508c06b2997a,39,48),(0x488250d5b1ecd6828cea8,39,54),(0xce778317ae6162cd5934,39,55),(0x8f4767135afe40bf98053,40,46),(0x1cae48ea7c2b1c88f1b5b,40,48),(0x50629f1a73ec68995f28f,40,54),(0x3f0375a7c552711cb02d9,40,55),(0x501bca0e20c5e65cc65da,40,58),(0x408dc94400b1e67596931,41,55),(0x90555d0c96f3150553441,43,43),(0xd2acacd02c3b08ccc139a8,45,46),(0x20a745e8128a584bac03b,45,53),(0x9aab2b1582f363a226b6b6,45,58),(0x966e58304adcb9988c53a,46,52),(0x5efefb876e33c05505cc8b,47,48),(0x78b3af702d3041a69a98f4,47,50),(0xc68240ea13db91ba6d3adf,48,51),(0x1227153e9f8d4a06c70959d,48,56),(0xa676fb7d5e43d4ad0d147e,48,57),(0x2c7db4df65935386570434,49,60),(0xcb13192fe471e24c25669,50,52),(0x4dbaadf7d86af354f09bbc,50,54),(0x9a26cd0c1f436c63692ae,50,56),(0x1020d107031d2ccda170f7,52,52),(0x4a187ba0fc3f4028793ecf,52,54),(0x22bebc197deeceb2bf2fc6,52,55),(0x1f64dd3a830cc40673dfcf,52,56),(0x466f6f49bcf4019d731a5e,53,53),(0x6692256b8967b29c57d464,54,56),(0x46b91cbd221401dc7d62f0,55,56),(0x2a26b1aaa0f7314b07de71,55,57),(0x2af94db0b13279f2d5008f,56,56),(0x3395eb671d27f7ca6e7792,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3373

namespace W113Vega13.C00.N3374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xfa0e2c3,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013c02]⟩,⟨2,0x42d88a,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13b02013c012c012b06]⟩,⟨2,0x13498f24,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c013b012c06]⟩,⟨2,0x39d098,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53c053b0a3805360a3305300a2b0a24021908181e15012c02]⟩,⟨2,0x6288abc,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13c02013b02]⟩,⟨2,0x80096b6,0x1001020101110,[.raw 2 0x1f7f757 14 0x12f02013c013b0138012e012c0a]⟩,⟨2,0x7652193,0x1010210101100,[.raw 2 0x1df775f 8 0x132020304013902]⟩,⟨2,0x2a56bf3,0x110121010001,[.raw 2 0x35dddfd 14 0x13c013b0138012e012c0a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3374.length) := [(0xf03ba,0,0),(0x1e09e1,0,1),(0x1e052e,0,2),(0x1e0ce1,0,3),(0x1e0cf3,0,4),(0x1e0dd2,0,5),(0x1e04ef,0,6),(0x1e0676,0,7),(0x1e09ce,0,8),(0x1e0bba,0,9),(0x1e0137,0,10),(0x1e0296,0,11),(0x1e0789,0,12),(0x86f888,0,52),(0xf06c5,1,1),(0x1e065f,1,2),(0x1e0b74,1,3),(0x1e0d28,1,4),(0x1e0961,1,5),(0x1e051e,1,6),(0x1e029b,1,7),(0x1e0c2b,1,8),(0x1e0965,1,9),(0x1e0182,1,10),(0x1e0675,1,11),(0x1e0a10,1,12),(0xf005d,2,2),(0x1e068a,2,3),(0x1e0f05,2,4),(0x1e0ed3,2,5),(0x1e090d,2,6),(0x1e079e,2,7),(0x1e0a5a,2,8),(0x1e0b99,2,9),(0x1e03d7,2,10),(0x1e0538,2,11),(0x1dfe39,2,12),(0xc642930,2,36),(0xf0736,3,3),(0x1e0e8c,3,4),(0x1e0998,3,5),(0x1e03d0,3,6),(0x1e03db,3,7),(0x1e0c0c,3,8),(0x1e0940,3,9),(0x1e0011,3,10),(0x1e02ca,3,11),(0x1e100c,3,12),(0xefc58ed,3,25),(0x576ed0a2,3,48),(0xf0297,4,4),(0x1e0372,4,5),(0x1e0436,4,6),(0x1e05dd,4,7),(0x1e0905,4,8),(0x1e0654,4,9),(0x1e069e,4,10),(0x1e0739,4,11),(0x1e1660,4,12),(0xf022d,5,5),(0x1e0569,5,6),(0x1e0805,5,7),(0x1e05cd,5,8),(0x1e05ac,5,9),(0x1e0aa3,5,10),(0x1e0c00,5,11),(0x1e11b2,5,12),(0xf0733,6,6),(0x1e0b3d,6,7),(0x1e0797,6,8),(0x1e05b3,6,9),(0x1e0e84,6,10),(0x1e0c17,6,11),(0x1e04d2,6,12),(0xf0679,7,7),(0x1e0408,7,8),(0x1e07d5,7,9),(0x1e103b,7,10),(0x1e0c46,7,11),(0x1e017d,7,12),(0xf0603,8,8),(0x1e07d9,8,9),(0x1e03f5,8,10),(0x1e0638,8,11),(0x1e104f,8,12),(0xf03cf,9,9),(0x1e0905,9,10),(0x1e0934,9,11),(0x1e0eb6,9,12),(0xf087a,10,10),(0x1e0a8b,10,11),(0x1df800,10,12),(0xf046a,11,11),(0x1dfc73,11,12),(0xf040a,12,12),(0x95fe31e,14,29),(0xdac3348,14,45),(0x13afb2e,14,50),(0x793a1ba,14,52),(0x95efbd3,18,53),(0x1086016,22,24),(0xdace7c1,22,43),(0x640032,22,53),(0x171e1082,22,56),(0x27b77f3f,24,35),(0x1fedb593,24,36),(0x8f66b28,24,50),(0x6cae3b5,24,52),(0x2b2ce3e,24,54),(0x8cbba778,25,36),(0x1d2257,25,40),(0x11681e82,25,45),(0x3e82a83,25,52),(0xff29c73,25,60),(0x554d8d4,29,43),(0xe07f031,29,44),(0x181beee,29,45),(0x15103cdf,29,47),(0x1172a453,29,56),(0x5c3b412,29,57),(0xc06e2593,34,46),(0x31b29948,34,53),(0x63dcbf2e,35,43),(0x60ae6b0d,35,46),(0x442794d9,35,53),(0x18bd9c84b,36,46),(0x1243e71e,36,53),(0xa12349db,36,58),(0x2b67c77,40,46),(0x26e6a1b,40,53),(0x2cef02f,40,54),(0xbec22f,43,50),(0x605dffb5,44,46),(0x39049ad4,44,48),(0x88cfa36,44,49),(0xf63be29,44,53),(0x35bb50f5,44,54),(0x7e797e4,44,58),(0x793ac65c,45,46),(0x4d4f6bdc,45,53),(0x47988fe,45,58),(0x352aafce,46,49),(0x77ab1bb,46,50),(0x29b5ff27,46,52),(0x66fd2780,46,60),(0x3f12344,47,48),(0x4ded36b0,47,50),(0x49785b64,47,54),(0x365a238a,49,53),(0x494b054,49,57),(0x13fc76d,50,53),(0x1b57b1e5,50,56),(0x22a946cb,52,54),(0x180665b8,52,56),(0x30113017,52,57),(0x29dbec16,52,59),(0x1a9a3f7f,53,53),(0x26d89844,53,60),(0x327c48d1,54,59),(0x1271d2c9,55,56),(0x21415ea8,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8a86d,![15,15,16,18,3,19,-10,-40,7,-12,-39,17,21]),(0x1ec88d,![22,-2,-5,-5,8,19,-40,7,-26,18,0,5,-13]),(0x14a001,![2,9,40,-7,-24,-28,-31,5,-9,-33,36,34,15]),(0xd3084,![40,21,-29,-30,13,-39,30,-33,-9,30,14,39,3]),(0xae0489,![2,1,-1,0,1,-3,0,2,2,0,0,-4,4]),(0x1ce83,![4,28,-20,-17,5,-28,-19,38,-26,12,40,-2,-35]),(69167,![7,-16,13,40,0,10,-18,16,-28,-10,10,-9,10]),(0x614ac,![22,-2,32,-18,-30,-33,7,-5,-6,-28,30,40,31]),(24667,![19,40,-5,29,25,-2,-31,-23,12,9,-37,-22,30]),(0x145d97,![38,29,-7,-30,-1,-24,-40,28,-30,4,26,12,-4]),(0x4d672,![7,-13,-30,-13,34,26,-12,-14,-2,12,-12,9,-40]),(0xdb411,![0,6,6,-38,-22,-15,9,16,-26,-15,40,40,-39]),(0x24d41,![19,8,40,36,-21,-12,-32,-6,-31,-7,15,21,38])]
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
theorem conclusion : AffineWireTree.Solves t3374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3374

namespace W113Vega13.C00.N3375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,7403,0x1110020001111,[.raw 2 0x15fff55 21 0x13302053b0a3805350534021d02180212040e0f11]⟩,⟨2,0x412ce,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013b02]⟩,⟨2,0x537c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1144,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,94065,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13b02013302]⟩,⟨2,0x1eed7,0x1010210101100,[.raw 2 0x1df775f 8 0x132020304013902]⟩,⟨2,0x1ce0d,0x1001020101110,[.raw 2 0x1f7f757 12 0x12f020138012e012c020c08]⟩,⟨2,43511,0x110121010001,[.raw 2 0x35dddfd 12 0x138012e012c020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3375.length) := [(3836,0,0),(7892,0,1),(7955,0,2),(7561,0,3),(7395,0,4),(7394,0,5),(7257,0,6),(6996,0,7),(7743,0,8),(6427,0,9),(6981,0,10),(8082,0,11),(8104,0,12),(4205,1,1),(7927,1,2),(6459,1,3),(6859,1,4),(7116,1,5),(7975,1,6),(6480,1,7),(7785,1,8),(7021,1,9),(7111,1,10),(8722,1,11),(7506,1,12),(3740,2,2),(7334,2,3),(7880,2,4),(7223,2,5),(5935,2,6),(8235,2,7),(7183,2,8),(7050,2,9),(7742,2,10),(7345,2,11),(7587,2,12),(4195,3,3),(7972,3,4),(8781,3,5),(6431,3,6),(7697,3,7),(6649,3,8),(8184,3,9),(7058,3,10),(6859,3,11),(7349,3,12),(3584,4,4),(8380,4,5),(8000,4,6),(6543,4,7),(7352,4,8),(7545,4,9),(6730,4,10),(7889,4,11),(7603,4,12),(4008,5,5),(6879,5,6),(7331,5,7),(7631,5,8),(6965,5,9),(6596,5,10),(6929,5,11),(8477,5,12),(4228,6,6),(7471,6,7),(7763,6,8),(9286,6,9),(7691,6,10),(6748,6,11),(6711,6,12),(4323,7,7),(6933,7,8),(7238,7,9),(8851,7,10),(7144,7,11),(6754,7,12),(3680,8,8),(8294,8,9),(7239,8,10),(7858,8,11),(6985,8,12),(3693,9,9),(7497,9,10),(6762,9,11),(7820,9,12),(4568,10,10),(6989,10,11),(6553,10,12),(4027,11,11),(8050,11,12),(3742,12,12),(0x38fea,12,53),(0x355af1,12,54),(16512,14,45),(0x577e8,14,49),(0x4c341,14,52),(0xc6187,14,59),(0x1f17e,18,53),(88342,22,24),(0x40a41,22,43),(0x4d738,22,56),(0x2fbc3,24,35),(0xf4c65,24,36),(24028,24,49),(16612,24,59),(22769,25,34),(0x26592b,25,36),(3704,25,40),(0x1cc9e,25,44),(0x5791c,25,51),(38704,25,52),(51369,26,52),(0x3d71f,29,44),(0x51a56,29,47),(0x3f987,29,56),(0x2f42a,29,57),(51731,29,59),(12611,31,49),(0x31c3e7,34,46),(36480,34,56),(0x1f1f8e,35,43),(0x72034,35,44),(0x1d410c,35,46),(0x58da0,35,47),(0x234bf5,35,53),(0x8d371,35,57),(0x5f977d,36,46),(0xf5cd4,36,53),(0x23b3db,36,58),(18743,38,59),(49707,40,46),(23279,40,54),(82250,43,45),(0x3c100,43,49),(0x430f9,43,50),(0x30213e,43,59),(0x28aba7,44,46),(86881,44,48),(0xd92d6,44,49),(0x55164,44,52),(0xf62c1,44,53),(0x1a59f1,44,54),(0xefbb9,45,46),(50271,45,58),(0x1d462b,46,49),(0x12735a,46,51),(0x84243,46,52),(7807,47,48),(0xfba04,47,50),(0xb0bca,47,54),(0xc4f6f,48,51),(0x1680d7,49,53),(0x3738b,49,56),(0x1e367,49,57),(0xf7890,49,59),(0xeeff5,50,53),(0x1a64a,50,54),(0x8ad88,50,56),(0x19e14f,50,59),(0x253971,51,53),(0x52742,51,54),(0x4f859,52,52),(0x71916,52,54),(0x74d52,52,56),(0xb5f9d,52,57),(0xf10ab,52,59),(0x24c98,53,53),(0x17c98c,56,59),(0x9d91e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(104,![4,-25,31,-10,-40,33,18,-23,-23,17,-1,31,-27]),(655,![19,15,4,6,14,20,-21,-31,2,-14,-40,21,24]),(1223,![21,10,-22,-25,15,12,-34,9,-20,40,0,-4,-21]),(1285,![5,35,-10,-40,-7,-27,28,-19,18,5,-1,20,-5]),(73,![17,15,31,-17,-19,-16,-40,24,-10,-38,24,22,-2])]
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
theorem conclusion : AffineWireTree.Solves t3375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3375

namespace W113Vega13.C00.N3376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd6c430116b9a9a59dd4a7d3a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4eb320095a403b94e431b24e,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0202ac3a7d367d347d317d2d032907281420141d1e1c3219641503f419]⟩,⟨2,0xb388bf5f29b953876bddefca,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d020f3a05380530052b021d041a040d140f]⟩,⟨2,0xea1260cf645122df541688c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe6592e8e8a14a7bd46b4842,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x25b89a4d3a3c38ea9bdc95d2,0x1011011200011,[.raw 2 0x1d75ff5 31 0x2ac3a7d367d347d317d2d032907281420141d1e1c3219641503f419012b02]⟩,⟨2,0x1718805d3d0e9847507fce80,0x120111100,[.raw 2 0x3fdf55f 12 0x138012f012e06012c020c04]⟩,⟨2,0x497da9ad6d656355e69d3690,0x1110020001111,[.raw 2 0x15fff55 8 0x133020138020904]⟩,⟨2,0x88e25a8fe0e130468c720d6e,0x111021000011,[.raw 2 0x357dff5 23 0x12c020a3805360a3305300a2b0a24021908180a0c1e13]⟩,⟨2,0x81eefe68e1e03ce61733971c,0x1001010201110,[.raw 2 0x1f77f57 38 0x12f0202f73a03c238019637323603db31058a2e4b2c022a0d28089a232820781d141205bc1b]⟩,⟨2,0x42c59514f3986c14c82b00c,0x110101210001,[.raw 2 0x35dddfd 38 0x2f73a03c238019637323603db31058a2e4b2c022a0d28089a232820781d141205bc1b012f02]⟩,⟨2,0xa3809c8d9dbeda24b094662,0x1001010110021,[.raw 2 0x1f775fd 19 0xf3a05380530052b021d041a040d140f012d02]⟩,⟨2,0x43598e8888a25088492fa874,0x1001210110001,[.raw 2 0x1f775fd 31 0x3c3a19390f382832322e0128061d0c19141802170612020e040d5f1b012d02]⟩,⟨2,0x265f809a4e6d7bc7d85ceab0,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013a02]⟩,⟨2,0x46c3be1878cee19ac6128d42,0x1010210101100,[.raw 2 0x1df775f 8 0x132020304013902]⟩,⟨2,0x2e9d056f1e9232ce2b114dcc,0x1011010200011,[.raw 2 0x1d77ff5 41 0x7843a01963602ac3401963302ac3201e1314b300129092803c22301f01d01821608fe19012b020604]⟩,⟨2,0xb736619ef55ed4c24fcad44,0x110121010001,[.raw 2 0x35dddfd 12 0x138012e012c020c08012f02]⟩,⟨2,0x3c0ee20e586ff2d08059d1a,0x101201010011,[.raw 2 0x377ddf5 8 0x139020132020304]⟩,⟨2,0x277c83b19aacc566a41bb4c,0x101101010021,[.raw 2 0x375ddfd 14 0x13902013a013601340131012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3376.length) := [(0x1b040bb1650cc0257bef4062,3,38),(0x4945acd4b8e4d0fa771bd014,13,13),(0x7887018365fb26b4c171d220,13,54),(0x5d077b0582485df37a8fdec,14,14),(0x2eb751d9aa6f2b46099ff5bc,14,18),(0x4a2a9d0b6e0fad10fe00815c,14,29),(0x8a03d384daf53542ca4172f8,14,31),(0x97cb8de559891c43c7edbd8,14,40),(0x27d5b58b586554e3b9f79fca0,14,58),(0x2fbb7b10396d94fb8db1acd4,15,48),(0x7c98cc771acf4140cb3b688,16,43),(0x8370e0162fd1f9dd81e1246e,16,46),(0x34eddd74392581078d6ba994,17,18),(0x542278affee05071477c25a,17,40),(0x208c8d0ef52c2155fe5ab326,18,46),(0x6250b3f9691cba74d026c010,20,24),(0x7a04a1f1b83a3dbd6873272,20,49),(0x10fd34021eba16191682e94e6,20,54),(0x933d2bc7d7c02175c8ac9020,20,56),(0x420d2e0ca6458632b6c48300,21,50),(0xad990c7a32b9af5c94bc3cc0,21,56),(0x67c45852e74d903b8f6565aa,21,58),(0x165ad0893797f3a31616b51fa,22,46),(0x9773be27215874e8a0e7341c,22,53),(0x47ce77b8773208ab8175e82c,22,56),(0x18be442b0d08a641689b15f4,24,24),(0x14ab16cb7261dd401d9c452,24,39),(0x64b06c75dbbfc37c030dfb8,24,40),(0x3b4c5fa6f031bd80cfdd1018,24,49),(0x5ca0913e097c244acd60a138,24,58),(0x3c875b4cc6aaf01544b75930,25,29),(0xa94e1d20f25c559e20958402,25,52),(0x1c7664490c9817971f978f666,25,58),(0x13022cf594816f1a417cbb276,26,46),(0x2dc9d92498745de172a833c0,26,48),(0x1c7e06449ac5fe2de83ef69ee,26,49),(0xad1579440f96b7646f93bc12,26,52),(0x355959d707b2bd204260209aa,26,58),(0x3f0966da2750e7116c3aa474,27,45),(0x905e13dfdc4f27fc1637b6ce,28,56),(0x3b0dd2480ebe75dd534f3310,29,29),(0x1e272925dcb2016626ca3658,29,54),(0xa60a75ff2eb2c1479dd68712,29,55),(0x7662d2eaf702a9377d5958b4,29,56),(0x5a0bc5b108ce3e0c8de23f98,29,57),(0x85a7d624d9816e1115fe4274,30,52),(0x1201f34a6ae428de190ddd7fc,31,46),(0xa0efc98d518b209ab3baefb8,31,49),(0x5b710028d289c0ba21f5b8e0,31,52),(0x962f6b31c3017408071ffba8,33,49),(0x546cfb4a4d7bde77f1b2178c,33,52),(0x9f0c9b196b20e5ef9b225e0,38,45),(0x42d509705d410b21180a902,38,55),(0x51f590931acbe91d17edb263,38,58),(0x2c420ac1e7caf4f141f7cd2a,39,45),(0x1cf5c8227a526ef208e8c169,39,46),(0x1ebdc9df0a62cb875ac21d2,39,56),(0x4d559465002fc2c0168fce27,40,46),(0x961d02889542a2ba39a59ef,40,52),(0x1decf27e890be1263985b505,40,54),(0x24ff99a6f3a8b464b0112de8,40,56),(0x1242212f058a0905ac1906b9,42,45),(0xe1f6f077af8f290b8c571ed,42,49),(0x8e1288aa438a6ff39f597a3,42,55),(0x3ac6789becc9bdef55def9733,43,43),(0x4df9e82260505d84042564c9,43,48),(0x13f6ef4aa3fdc32edd7e5611a,46,51),(0x19fa1e0d37de14f0ebd661aa9,48,56),(0xa1105af24c7d0dc8a1d54ac2,50,53),(0x111cee385d02da1e6bd147b50,50,55),(0x5cf249160c2f1a4b83e9476,51,51),(0x6862453b9256e8321e33a0ff,53,53),(0x1462f0fdc17be7d203d01678e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3376

namespace W113Vega13.C00.N3381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bf9f80d09d2bd7e2d1d6773e8,0x210010000111,[.raw 2 0x3df7fd5 19 0x13902053c053a053405310219021806120a0f]⟩,⟨2,0x1f0f7dee42156a9e31dab4c2c2,0x110020000111,[.raw 2 0x35fffd5 21 0x13902053c053a0534053102190218041702120a11]⟩,⟨2,0x259655ceb9e7f842331d07f762,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020137020c04]⟩,⟨2,0x18abe5750da9e581d7425f0986,0x210010001110,[.raw 2 0x3df7f57 17 0x13a020532052b021d02190412020e0a0d]⟩,⟨2,0x19a27de9ee98c81ab38a286f92,0x110010001120,[.raw 2 0x35f7f5f 23 0x13a0205380537053505310530021d0419021702130f13]⟩,⟨2,0x2508c5f676fcd4263cc20245b6,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13a0137013206053c0538052b0a23041902130212020d0f11]⟩,⟨2,0x34a7033854dc7ae01196e5f81c,0x210101000110,[.raw 2 0x3dddfd7 19 0x13c02053a0a3905340219021806120a0c0a0f]⟩,⟨2,0x1b30b3510c84df7753569809fe,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0xabefcf9ae9c2b799855d57cf6,0x1110010002110,[.raw 2 0x15f7fd7 8 0x13a020c04013702]⟩,⟨2,0x3b2b334889a65e0fc507374e6,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x16d1485ec6776dad56e42cd1a2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d4775bc289ff15deb7686b68,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13a8eb030971e353923b5d8bd8,0x110100021101,[.raw 2 0x35dff5d 19 0x12e02053c053a053405310619021802120a0f]⟩,⟨2,0x1a753026144451871cf69f2bd8,0x1201010111001,[.raw 2 0x1f7757d 19 0x53a0a3905340219021806120a0c0a0f013c02]⟩,⟨2,0x27f542a34fca5d0a16d1adbe4,0x1101112001,[.raw 2 0x3f5d5fd 8 0x13702013a020c04]⟩,⟨2,0x49d7318adf6701cd76ba16d54,0x1201101111000,[.raw 2 0x1f5d57f 19 0x53c053a053405310219021806120a0f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3381.length) := [(0x188058da7e6aaf3c7a9712ad92,13,54),(0x10c67bd6721cee84eae0aacaac,14,29),(0x1a5020cfeccaf86f3303af61b6,14,54),(0x26c5cbf24ddb7cddc36b615a46,14,56),(0x625f4cc50eff3021893467f98,15,29),(0x2501dd9c9ff91805be26c0a378,15,48),(0x4b18ebc888aea26c46263d2a,15,56),(0x3a49ab8d2ada8f0260bff0c2c4,17,18),(0xc1deb88375df05d0c0fd76658,17,29),(0xcad7bc6ea73244529f1b5ae8,17,52),(0xf836a2c8454d8cd2556a0f680,18,18),(0x55f6a90a02abfbe24fac13bbc6,18,48),(0x2b8cd7b3e7d118e55f69622d20,19,25),(0x40943baeab14ac7cc276342084,19,43),(0x2049859f959e80ad816f0d37c,19,48),(0x1866a6a4198390bf336513ba06,19,56),(0x7f63208d9872445b38f328250,20,32),(0x36ef7235f9e4a41b99c80a8560,20,46),(0x559e48522bed9e3e3af49237a,20,57),(0x18dd04f1dc920aed187d8ad70a,20,59),(0x26bbb9a9e4756fee1a69a0b474,21,24),(0x2cc7e5f6fed86ab1686999110,21,36),(0x835757ac0cb549488120d606ea,21,53),(0x5f849deb17be003cb0bab317e,21,58),(0x61e01e2fc28e1a51603bc14ac,22,57),(0x27e64dc6c6e3907e4c0c34e5ac,23,25),(0x9dd657bba2b99800708d9cc3c,23,48),(0x4a0d8f4158e7275b722e7268a8,23,50),(0x5ffd1df83fc4aec10f53c777e4,23,52),(0x6d6bb4ae488f10c9223d6542,24,39),(0xe304209634e264d0240f4b73a,24,48),(0x17c65773a8ed8af49e112eaae0,24,50),(0x24e2039ac8d6a31512a6866ff4,25,25),(0x119a8e2f70e4f5aadfb63fe544,25,26),(0x6b4e2b6c8ae2056365282ad78,25,33),(0x77dfc7fe40677da0092e41248,25,39),(0x54b2499fbd93ef4c0051f205a,25,41),(0x13daa65802282c1204489f0690,26,26),(0xfdb4143720504b12e261db5c8,26,29),(0x5de2355b2cbda1b4374c2fb72a,26,48),(0x26a0da95fd179eead73cf7203a,26,52),(0x470e4b08ad198352a0b3f4eac2,26,56),(0xdd576b57f8527c44f89601e58a,26,58),(0x2921f125737ff74339faccadf8,29,32),(0x3a262c969d3d79267f131b960,29,33),(0x417dc48079d39e60831ec7bc4,29,42),(0x14d6446ae3b459293015a4264,29,46),(0x4e75b8a04730aa8998b3340944,30,48),(0x8c7b8239baf8393afcae62b74,30,52),(0x450d21b17699bc04b5b4f64f18,31,52),(0x4b450afa9d2a3d9c7b0bc9d458,31,54),(0x184769675d080817f64024d376,31,60),(0xfb86c198b947c4591a3d68328,32,43),(0x30531292adc98585bd2aaa23ea,32,48),(0x75a3e50996887ba3d9e3bfc2a6,32,58),(0x1cd7f23312572434bcbb71a7a6,33,56),(0x33b4ce799138bc6d9adea57f7e,33,58),(0x803910a4794739664368159f8,38,45),(0x57630f77a1332e83eeb760b99,38,48),(0xc63239c49907e1bd934ee18e8,38,52),(0x1406d44885307928f37bac3282,38,53),(0x152a237f7658f9339c5d501ac2,38,56),(0x5d21b8e4bf31780a6faf9981e,39,54),(0x7847946a1a3d4cbe68aee59b,39,60),(0x5f8cd0b8e2e93f6f811575e81,40,52),(0xb65f1e97437cbb99c9ad569ed,40,54),(0x7c45eaaff9a38c17150bbb022,40,55),(0xf51afcfbdad0e7123f41a6b06,40,59),(0xfd5dd573cf56b34c115f48e73,41,46),(0x5668f071d1e83dc73339d6306,41,48),(0xcef510710ba89a5bc7c692238,41,55),(0xa4078d43ce593f8100c36b5a7,41,56),(0x18db9d53edfb69421777f0047,42,50),(0x62c9368511c3cbcce6d3680a,42,52),(0x9834e1a8ea3ae35386f328be9,42,56),(0xa7b0222d556f5521c0c337ac0,42,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3381

namespace W113Vega13.C00.N3382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6aecb579a164b022e0150,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3c053a053805350532052b041d06190a0c0f13]⟩,⟨2,0x9da82838447783a0ec244,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020137020c04]⟩,⟨2,0x3185e476516f890fa88ca,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013c02]⟩,⟨2,0x61650bc7a45e4a25666,0x210010001110,[.raw 2 0x3df7f57 17 0x13a020532052b021d02190412020e0a0d]⟩,⟨2,0x46c4496179ab49333fd48,0x110020001110,[.raw 2 0x35fff57 17 0x13a020532052b021d02190417020e0a0d]⟩,⟨2,0x155d20b9631d2bbf3eec4,0x120010000111,[.raw 2 0x37f7fd5 12 0x13902013701340131020c08]⟩,⟨2,0x514992ea960c3a9141af6,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0x4f1eb08b01608a66a3b8c,0x10110201100,[.raw 2 0x3dd7f5f 31 0x13a0137013206053a0a380a310f2b1e23041d0c1904130612020e020d2817]⟩,⟨2,0xd97c6c22d0841a0c68fa,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x28bbd06c0c7066faf6cf8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e7241856fa866340d934,0x1001010111002,[.raw 2 0x1f7757f 10 0x13c0201390137013106]⟩,⟨2,0x2c8ea19d680c6ae476062,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc72242ca0320b2bb982,0x1021101111000,[.raw 2 0x1f5d57f 12 0x13701340131020c08013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3382.length) := [(0x1036b940cc4419db2d8c0,14,29),(0x4a548ff2e730f234dce0,14,49),(0x913f8f98c348fd332dcc2,14,56),(0xbd997e85d5027f3366464,15,56),(0x67cbf5aa890c4c728b6c8,17,19),(0x3b064e0b4d1823cafeaa4,17,29),(0x1f5b4ac0779c0c8a555d4,17,34),(0x1fb015d3ded7b7673aca8,17,36),(0x606613bac34a8c3afc486,17,56),(0x9d56fe469533fd455545c,17,58),(0xc000c4de457d94bff0ca,18,49),(0x1f2dcadcfa881318fa80,19,25),(0x15baa4173735eabe623f8,19,43),(0xb1f6f762e8e516f9fcf8,19,48),(0xa72b169e9d6ef62d3bbf2,20,59),(0x3df19c6217c5ed6c9a244,21,25),(0x33a8c90bb7be0ac3063c0,21,29),(0xc7f4ea55f6864731ca6be,21,53),(0x78cc20c206c904ddef806,21,58),(0x76701cd7f07f2d0b23e28,22,24),(0xac96e09132d1298112106,22,57),(0x99e6fd26b660bdca78714,24,50),(0x36aee227e6aeb30298e92,24,53),(0x57a5e6c7ae06b7b193408,25,25),(0x3d3761a07d1994fa41cd4,25,29),(0x9fe31d0cd0e8f2ee93c4,25,32),(0x948cbf5e53b37fd795360,25,48),(0x14fbd4f9fb3760fcc84d2,25,56),(0x3c76a7a11dd88346fe608,26,29),(0x185a8279be981f117de2cc,26,35),(0x745b7f4f711234fd17f30,26,48),(0x18b0bcc6caa42c3404a26,26,56),(0xd24239a4354687d937f8,26,57),(0xbb772820b90e20b50d7be,26,58),(0x69489004485251346444,27,29),(0xab4ed97cce6f700c62ce,27,49),(0x5be68e8de65e5af697dc,27,54),(0x80bba7b1d0244c1dd144,27,58),(0x158b7c14c3c4b1e90e1f0,29,30),(0x2f1be005d99969f05c12c,29,31),(0x182a3ab7162b3b0ce132c,29,32),(0x8a171d6869db948859784,29,33),(0x4e0cd662b345818698fe,29,38),(0x9028e58f813cee76a35c,29,42),(0x83cbf3ece97b4d9934f4,29,53),(0xabf3b29f3ef823fb1c92e,30,48),(0xe496f2508703e5d4d08,30,52),(0x3596cc73d4e01684b70a0,31,52),(0x8cbee54325256ad0c8d8a,31,54),(0x5fc05083f5e0420fc3a48,31,56),(0x73437dc824d162eca8740,32,48),(0x40cc3e5efddf343b63a,32,52),(0x13c01c232ddbeccc3c327a,32,53),(0xacf5853bde914691c3a4a,32,58),(0xea8ed5c946a058dca7050,33,48),(0x80af611ac1dd796584a60,33,53),(0x3f6df3adb7949ea3d18f8,33,56),(0xd3fb71713317bd177e56e,33,58),(0x4a0fb5a517ba843c98ca,38,52),(0x3a8d28a092e45aa257f8,38,53),(0x1bea745407527f3901771,38,58),(0xeed57d8d55940292d8d3,39,49),(0xb5f053642f63d9344318,39,54),(0x1a6532b1635644e78842a,39,55),(0x291d3b59e2079cb68b84f,40,48),(0x1e31fabbe53d464db2cf7,40,49),(0x193a39ed6520438d31e68,40,52),(0x1d4442a2766d8136c9d6a,40,54),(0x439ffc3dcc613ee848194,40,55),(0xb250c37f00df3bfed155,40,59),(0x3830c2f49ceb5b7c664b,41,48),(0x22d5351d41140b5155f9,41,59),(0x18492fee69dbb120cbc5,42,49),(0xa6940b8e15d5d162f1dd,42,54),(0x1226cdf0b8f0394741241,42,58),(0xa53506aa050b52c28ed9,42,59),(0x1cdcf17c0544b2bfae838c,43,48),(0x165a43b00edbca97c03e23,50,59),(0x657b697e8d671719f4f86,53,59)]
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
theorem conclusion : AffineWireTree.Solves t3382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3382

namespace W113Vega13.C00.N3383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x104cfcde0c44622947c13fd8bd8,0x110020000111,[.raw 2 0x35fffd5 25 0x13902053b053a0a340f31052d052c041904180a1702111915]⟩,⟨2,0x136fc4673c2f84e962c69c01902,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x855e604091c3f03f2e38c312a,0x1000120111100,[.raw 2 0x1fdf55f 30 0x4b3b19395f3619321931192e2d2b01265a2426194218080f01d219012c02]⟩,⟨2,0xa99f5aeea640844a1ce0622d6c,0x120010000111,[.raw 2 0x37f7fd5 12 0x13902013701340131020c08]⟩,⟨2,0xfcf6261811056a567193f7859c,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020137020c04]⟩,⟨2,0x210a2abf27d1d013a14ee84c8a4,0x100200111000,[.raw 2 0x37ff57f 29 0x13b020a380f375036143514320a31022a261d1e1808170214100e6919]⟩,⟨2,0xdd06413b1e9bc327dba72f9b3e,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3b0539053805330532041d0a19041802161413]⟩,⟨2,0x72000a0bc8a7871e2518d42c06,0x110100021101,[.raw 2 0x35dff5d 23 0x12e02053b053a0a340f31052d052c0e19041802111913]⟩,⟨2,0x7095f595a7d26292302f8340f4,0x100101211000,[.raw 2 0x37ddd7f 33 0x13b020604323964383234019632042a01296422281d461a0a191416461503a919]⟩,⟨2,0x6d6c486d61d3169482ed1b5f78,0x1001010101120,[.raw 2 0x1f7775f 29 0x12f023c3b1e39233619321e31052e01280a2412210220261d18197819]⟩,⟨2,0xc7d31c5b45588245e02d0e73a2,0x110021001011,[.raw 2 0x35fdf75 21 0x13b0136012c0605390532021d0219041802110a0d]⟩,⟨2,0x26467a77841617e105d077102e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x86486a453aeb4138653c10bde0,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f02193b0a370a360f32052e0a230220061d0419080e0f15]⟩,⟨2,0x29aae402135dba2585771c4f8c,0x111021000011,[.raw 2 0x357dff5 30 0x12c024b3b19395f3619321931192e2d2b01265a2426194218080f01d219]⟩,⟨2,0x62e7a196b7443cc9ef957f77cc,0x1210111001,[.raw 2 0x3f7757d 23 0x53b0a390538053705350534021d021806170f13013102]⟩,⟨2,0xf77803397a3ec9428100e2ca82,0x110101010021,[.raw 2 0x35dddfd 29 0x3c3b1e39233619321e31052e01280a2412210220261d18197819012f02]⟩,⟨2,0xd312605caf590827d42dcee1ea,0x10120101100,[.raw 2 0x3ddf75f 21 0x13a01370132060a3b0536021d02190218040e050d]⟩,⟨2,0x2d526f12a902cae6f268111cbe,0x110101210001,[.raw 2 0x35dddfd 25 0x193b0a370a360f32052e0a230220061d0419080e0f15012f02]⟩,⟨2,0x1cb0926d0ae547338aa00fc410,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3b0539053805330532041d0a19041802161413012d02]⟩,⟨2,0x4a2134a82f3d27439d49a3fb46,0x1001010111020,[.raw 2 0x1f7757f 27 0xa3b053a053605340a2f041d04190218140c0f1301390137013106]⟩,⟨2,0x334e7c5667367c619ffe6733c4,0x1011011200011,[.raw 2 0x1d75ff5 41 0x2de3b01fa3802de3701c83601af3403903203a93103f42c04280127028e1950163c1506871b012b02]⟩,⟨2,0xc41de6863af948faacf889172,0x1001011120010,[.raw 2 0x1f757f7 23 0x53b053a0a340f31052d052c0e19041802111913012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3383.length) := [(0xa2a69050773dd5db8d87fa0424,13,13),(0x4736467d86a7097957be74ccc0,13,18),(0x294d99ec9a671975ac84ebef24a,13,56),(0x9294a49877dae7be79c02f6484,14,14),(0xed43cda6247236e396d6e0880,14,40),(0x5ad5121ef02651d40fc96cc7f0,14,51),(0xbe73f160697e0304e9985c761e,14,56),(0xe289d03ebd876b533588a0a00e,15,46),(0x161dd60d4e0536ff011305220c4,15,48),(0xb8e24ad7d7c6d77c8a063c0dc0,15,54),(0xc8d717395a82da173fd4c4077e,16,56),(0x569faedabcec48b3d728beb7f0,17,49),(0x8f3ee3422f5ce17621a06e20e6,17,56),(0x21713deda156bdb1e6327637cd0,17,59),(0x218a6187527bdd64018df31b2c,18,25),(0x64e373bb832d1e09e0b1a1a5f4,19,25),(0x10b1e2d79a3beb8e90e40c6763a,19,49),(0x1457916e80b1f699e3c7e7e9ab8,20,24),(0xcdcbc48645c262560a4f3210f0,20,32),(0x16d1a1914dbf242803b9fa70338,20,53),(0x438e286d2d2a7466d2d19564ea,20,54),(0xa5ab63815b8695199a305ace18,21,24),(0x26eb822b7c0d96c316ef9b748b6,21,53),(0x56bb475536a26ae58ac50af58c,22,22),(0x481457ffa0877c533fdf787ac4,22,26),(0x1dfe9bd759fd6d25c6e2414b9c4,23,48),(0xeaa530bc3dccdbbd370aa8f4be,23,50),(0x2958216a170e3c20a46e53444f4,23,52),(0x4f16ebca04eb7a26195863770c,24,30),(0xbe4134b737cdea7bee01c3a26,24,39),(0x3119d8f2fb2222b7ed166ecd1c,24,41),(0x953b8661ababe773ff3accee58,24,52),(0x20f3d2294a3ab11f3739b860e80,25,25),(0xcb7c4988d5e748d97361d80d00,26,48),(0xda32731200106ea07b29f046a4,26,52),(0x8dbf9813e1587f38389c7ae9fe,26,56),(0x147aa3bbc74da4689bcd56a9036,26,58),(0x2c3983bb23c5177aed4b10d788,27,50),(0xaa8d2a29fdc5a73f9d89da612,27,58),(0xf45aa8b6565d8af00b3ba82b6c,29,31),(0x35ab1a1fdfe0b82fe0dbd87d3a,29,38),(0x43f4e362d96624a27cd598a9c,29,40),(0x3e9c8c67feef98e7261bb05e8c,29,41),(0x10dbcac9ad845811f8c105100e,29,42),(0xd1f6a479b8f0d9552f7139e26,30,48),(0x1e3988ee72b48fc7cb0433e4566,31,54),(0x1f171e090d743a1f273e2417f4,32,55),(0xd140c1f483007cdf9afd73bd74,33,33),(0x15056c14f35806637ef2199ccea,33,49),(0x16f4ba81dbd09bde4bf5545dcb,38,45),(0x815c868feb805390f7c7518a7,38,46),(0x1c0ecbefe115674c599ad0c4a4,38,53),(0x6ceecc3a561fd5d8d20ac13d66,38,54),(0x11cc925a595d16044cf3d76613,38,55),(0x67051eb346b1b584d8813da421,38,59),(0x8c2b1c52d7292627d59cf7553,39,45),(0x2ca9106338f8e78d77e8765151,39,49),(0x5041d85d1247f0e4db32100ae0,39,54),(0x1453ef40b524b35b63a2521058,39,55),(0xac30dab21a7382785ebd8e530,39,56),(0x47205b8588d72df2073bbbbf06,40,54),(0x4bc7bda81e91ee4e47d4aa21b6,40,55),(0x4aa4b0b5dfa9452ca6ab9420cb,41,46),(0x1b1e6ba0c2027317e9becfe9f9,41,49),(0x78689073bcc67667ed3ca2f425,41,54),(0x547a45405a86cad6568ac4403e,41,55),(0x467c079da074fbe11889d6f299,42,49),(0x726c13703eda4d1b1f797548c,42,50),(0x62d2de9000aa4bc2a495b22abd,42,52),(0x73817a72e6a335810447ffaa5,42,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3383

namespace W113Vega13.C00.N3384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x106f88609439cf60,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020137020c04]⟩,⟨2,0x5e5221481c29038,0x120010000111,[.raw 2 0x37f7fd5 12 0x13902013a0134012d020c08]⟩,⟨2,0xc2f8390ec523bf0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22ef9597092f710,0x110010201110,[.raw 2 0x35f7f57 17 0x13501340133012d0223020b020d013a02]⟩,⟨2,0x2539b08e2536460,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa4e9c7ae44437f0,0x120101001110,[.raw 2 0x37ddf57 12 0x12d02013a01390134020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3384.length) := [(0x6dbc8e63d9f16dc8,2,12),(0x7e34671ac33f13b0,2,36),(0x6a84b99c5e24a768,2,49),(0x6edcbd43a0ea31c4,2,53),(0x761a2c107e73f5f0,3,58),(0x2a96186a4077a42e,11,48),(0x361783f68ec120ea,11,54),(0x2113f883b453baf0,12,24),(0x910ee11dd2407ec,12,25),(0xf94dd18d60973d10,12,54),(0x80526279e04c498,12,55),(0xda74505200c86e8,13,29),(0xe3f123dd86a6c90,13,48),(0x85b57d770b561e0,13,54),(0x46c9312f5e38a76,13,56),(0xfa13a9981af888,13,58),(0x5a9bbfe0eb13da8,14,29),(0x15964dbc485451e8,14,53),(0xb724e1c8563aa70,16,48),(0x275ca4b7d58f7838,17,56),(0xf299ff7126f7410,18,29),(0x112a3f4d6f5f89d0,18,48),(0x495f3e9dce0c378,19,25),(0x19b0ef8975da650,19,29),(0x1baed902aa16d168,21,52),(0x946a974235fcb80,21,53),(0x30014c4a0c83634,22,52),(0x192408337edb28f0,24,36),(0x1be26b652f229540,24,44),(0x66fd5c06779c7f0,24,50),(0x1780632a0a03e808,24,52),(0x9d27137b449463c,24,53),(0x3f4bade1ef8a054,25,25),(0x4a5a1b2e269b30,25,29),(0x1b3cff7d401ede5c,25,36),(0x5a7a15398ef4720,25,49),(0x6ef1964df978d78,25,53),(0x14716801bee24ae8,26,52),(0x7f51bad942e831c,26,53),(0x1020e5ea959e86da,26,56),(0x27d5d07875a13c8,29,32),(0x16f9daac0d091f60,29,35),(0xf64284b568a128,29,39),(0x241a8bb73f05c60,29,43),(0x339886383f422ec,29,49),(0x20f06241c8aff0dc,29,57),(0x84777309325979a,31,56),(0x88fb88e8de7af10,32,49),(0xc730b1dcc41c48,32,52),(0xfabf338af69279c,32,53),(0x469f2cdb1b83046,32,56),(0x2abeba7befe51294,33,52),(0x1021071cd308b45c,33,53),(0x73a63c4b6a9842,33,56),(0x3d202a5d09b5a2a0,35,35),(0xb3245858220ddb80,35,43),(0x15ddc2c13b96d1f8,35,45),(0x2cb2b61508343200,36,43),(0x1b7aad2585c36750,36,46),(0x8896279fdd953f94,36,48),(0x9732a31af608d904,36,55),(0xdca60980681a1b,38,52),(0x3702ce404c798e,38,56),(0x3b01528afe0f74,40,54),(0x202832cdab4763c,40,55),(0x5841020bfc818e,40,56),(0x111d8aa5340c66a0,43,49),(0x17007f61ef016f6b,43,56),(0x2822358340dba103,44,48),(0x547250f5416f4575,44,54),(0x19f80d4942946740,44,58),(0x243144cac912d440,45,57),(0x48819033a18d19c,46,52),(0xd27f9242ab99a70,46,53),(0x1283f80ff17aec40,47,50),(0xf0743939e3b2d5c,47,58),(0x351c288bc45a6da,48,52),(0x4a428b848c4043d,48,57),(0x53b9a346c824c38,49,49),(0x578c80a62e12dfc,49,57),(0xf5882ff146f4ed5,51,56),(0x16e70051d9697c00,51,58),(0xb39577706980134,52,54),(0x1bdaf034ae3eef8a,53,57),(0x3c00c78710e9700f,54,57),(0x4a2c2464ebdde47f,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3384

namespace W113Vega13.C00.N3389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x10898d07047247da174,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013902]⟩,⟨2,0x529f35579440a21921c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020004]⟩,⟨2,0x4bad2e80ff86000593c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d3a3c12222a3ab4e20,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902013a02]⟩,⟨2,0x1b77e3249fc78a8ce24,0x110010200111,[.raw 2 0x35f7fd5 8 0x13a022204013902]⟩,⟨2,0xa808b883934408b2bc,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020004012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3389.length) := [(0x175199e98f45a059270,13,59),(0x368abac78bcf9e71a56,14,29),(0x363c4a4b6f3715abe28,14,44),(0x56d7353e4f8fce4ef8,14,49),(0x3147b0c6eadc8deb1dc,14,50),(0x19fe5761ce357d64c88,14,56),(0x545b83a130107967c94,14,59),(0x20cb39472f2fdb0c2f0,15,56),(0x4b52f2df36a1de6d20,17,29),(0x1c219eae7eabcfe8998,17,35),(0x150c201a7af357cb40,17,61),(0x4726f6713664e7db44,18,45),(0x2b623a9808e74b13d44,19,52),(0xd29a3b885cbe52ccd0,20,53),(0x928bdb9daf7f9e9ba4,21,50),(0x45527f95bf724452a44,21,61),(0x13ea58ce5ce7191052c,22,53),(0x136d0e6468e084ff37f8,24,35),(0xa4e956e071aacb0a0c0,24,36),(0x2513e7a03c006ab9d2c,24,53),(0x6585dec97f03273d670,24,56),(0xd8c828d74f44cb07d90,24,61),(0x1204af084eaf4a96800,25,29),(0x3ace6665a170eb5bc98,25,50),(0xa299a256371b21b0f88,25,59),(0x21f88def8d533381438,26,29),(0x1110de7b982c87d3f7a8,26,35),(0x4d129cf80af7fa2c03c,26,50),(0x2f76d91347fd73f9c18,26,56),(0x1ec41333e6cb1ade2ec,28,53),(0xac827ecee3403f57e6,29,30),(0x10b3ecd43dc17b06a68,29,31),(0x236cee2a1403bedce00,29,32),(0x2157399d6ac376756c,29,38),(0x3558781f59404fbc5,29,39),(0xe9733443f54e1d52e0,29,54),(0x428328c6314d2e91ad5,29,58),(0x18c769ffac904e8eadd0,32,34),(0x1e41e7eebbc4beabd68,32,35),(0x11ba43bd06b054ee8bf8,32,36),(0xf1ce0b8f480304e5d8,32,52),(0xa1c04e47bd15299468,32,53),(0x3acb4ba502dbe32cc,32,56),(0x3eeaabdabe12133f12c,32,57),(0x1650c4a9bb96051297c0,33,36),(0x272b70f59504e8087c4,33,52),(0x47b1df157f92358d5ec,33,53),(0xb1c6700717b3a657f74,33,56),(0x3a301c7adf2d0f45804,33,61),(0xbb01b38431904b760,35,38),(0x3bd5c06d782852ad278,36,54),(0xa4ffef7dea551c78424,36,60),(0x14a51855be4b054692,39,49),(0x7919ba6f11abbd276a,39,61),(0x18fefd4939fbf338aea,40,46),(0x7730c69472728a88aa,40,49),(0x421c1162fc035f8f12,40,54),(0x10b65873a1ca364c24,41,52),(0x11c940784fdccbaa42,42,49),(0x6b82a9f8039351da52,42,53),(0x8a4330565c13429c210,43,53),(0x10576005a7ecf6bc0216,43,56),(0x1420018a9de19e96e44c,44,46),(0x135a2bd0f448386c,44,49),(0x6fe0591dad9710c4d6c,44,54),(0x18051f479e78e7f7760,44,58),(0xe5b289c99a4572978a4,45,61),(0x8f3ab019d1321da044c,46,53),(0x110919e94bbed183bcc6,46,59),(0x814c7576a86d53713fe,47,50),(0x35c3ed4362cf98b366,48,52),(0x2b2c08c3844593b0d94,48,56),(0x33c03af1b91cce5019e,49,56),(0x149d48f8b5ee93abb78,50,54),(0xcac16464b749276fd6,50,55),(0x34458a7791de9b2ae5e,51,54),(0x3d96305e86babdb2532,52,52),(0x26b057b6e22ab047e44,52,59),(0xeaa73ca40755f4af9a,54,59),(0xc7334cbae5acfb1e07e,54,61),(0x51f50c6ffe22622e838,55,61),(0x9832091067e05a51190,56,56),(0x121c492d46c2644ecc0,56,60),(0x1aeda4b08adcbf6713a6,57,57),(0x4c67a9c2e8e978f9d24,57,61),(0x2a79b2a8caef82db0d8,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3389

namespace W113Vega13.C00.N3390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,50331,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902013a02]⟩,⟨2,0x51f1b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,49922,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404012c02]⟩,⟨2,0x1be8b,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020004]⟩,⟨2,0x244d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013902]⟩,⟨2,4391,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b023c3d0a39143619350a3419321431052d372c02280a230e165a19]⟩,⟨2,0x18969,0x110010200111,[.raw 2 0x35f7fd5 8 0x13a022204013902]⟩,⟨2,0x1de02,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x132020304013d012c012b06]⟩,⟨2,2015,0x1110010200110,[.raw 2 0x15f7fd7 19 0x13b013301320131012c012b0223020f013702]⟩,⟨2,71606,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020004012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3390.length) := [(6206,0,0),(12354,0,1),(12468,0,2),(12494,0,3),(12605,0,4),(12393,0,5),(12282,0,6),(12359,0,7),(12327,0,8),(12039,0,9),(12384,0,10),(12449,0,11),(12493,0,12),(6776,1,1),(11976,1,2),(12464,1,3),(13863,1,4),(11491,1,5),(11780,1,6),(12971,1,7),(11743,1,8),(11047,1,9),(12394,1,10),(12551,1,11),(12537,1,12),(6192,2,2),(12174,2,3),(11783,2,4),(12793,2,5),(12612,2,6),(12265,2,7),(12503,2,8),(13145,2,9),(12302,2,10),(12263,2,11),(12327,2,12),(0xf3132,2,53),(0x8db34,2,56),(5957,3,3),(12051,3,4),(12471,3,5),(12532,3,6),(12543,3,7),(12277,3,8),(13001,3,9),(12280,3,10),(12259,3,11),(12321,3,12),(34766,3,35),(0x2a7f3,3,49),(0xa39a2,3,50),(6879,4,4),(11632,4,5),(11837,4,6),(13064,4,7),(11448,4,8),(11396,4,9),(12151,4,10),(12446,4,11),(12562,4,12),(6474,5,5),(12635,5,6),(12040,5,7),(12696,5,8),(12840,5,9),(12427,5,10),(12358,5,11),(12384,5,12),(6318,6,6),(12105,6,7),(12847,6,8),(12737,6,9),(12532,6,10),(12399,6,11),(12287,6,12),(6225,7,7),(12152,7,8),(11770,7,9),(12295,7,10),(12402,7,11),(12426,7,12),(0x49420,7,52),(6426,8,8),(13294,8,9),(12497,8,10),(12314,8,11),(12198,8,12),(6309,9,9),(12777,9,10),(12476,9,11),(12250,9,12),(6171,10,10),(12331,10,11),(12311,10,12),(6186,11,11),(12398,11,12),(6257,12,12),(0x7efaa,14,56),(29818,15,52),(0x61642,16,53),(0x4b441,21,52),(0x2124f,21,53),(76976,22,52),(0x41b75,23,52),(0x58922,24,35),(0x4231e,24,52),(24189,26,52),(0x1f876,27,53),(0x5a42b,29,43),(0x42d26,29,44),(0x297b2,29,59),(0x21a33,31,53),(0x564d5,32,53),(29364,33,52),(92841,33,53),(0x993b2,33,56),(0x4116f,34,53),(0x1d1cff,35,43),(0x1fbd35,35,46),(0x75a8f,35,55),(0x3a436,35,57),(0x270fb9,35,59),(0x14c7db,35,60),(0x2ebad,36,45),(0x630ca4,36,46),(0x19a4da,36,54),(0x4d623,36,55),(0x45e2bf,36,60),(0x3bb151,36,61),(75286,40,45),(0x18eb9,40,46),(46652,40,61),(6117,41,52),(14634,42,53),(0x74d4e,43,45),(0xe9fd6,43,55),(0xb2fb9,43,56),(0x24139e,44,46),(0x1f7fd5,44,54),(0xc1a20,44,58),(0x999db,44,59),(0xb0a10,45,45),(0xd1f31,45,50),(0x57113,45,55),(0x53ea4,45,56),(88373,45,57),(0xc1fac,46,49),(0x131376,46,52),(0x1916c1,46,53),(0x118282,46,56),(0x393e4,46,59),(0x36a9c,47,50),(0x402b9,48,52),(80727,49,54),(58628,49,55),(34566,49,56),(72029,50,54),(39060,50,57),(0x1b504,51,56),(21272,51,61),(0x280bf,52,54),(95051,53,53),(37600,53,56),(0xac073,53,58),(0x1ad45,56,56),(0x5b21e,56,58),(0x1a6c36,56,60),(0x298aa,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(551,![4,38,-15,-4,40,-21,-16,16,-23,-30,-5,2,5]),(1128,![0,26,-17,30,12,22,-2,-40,15,11,-28,-14,-1]),(553,![24,-20,15,-9,6,40,-12,-4,-30,-14,-18,1,23]),(1682,![14,19,-22,-34,-10,2,8,11,-16,40,-13,-8,-1])]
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
theorem conclusion : AffineWireTree.Solves t3390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3390

namespace W113Vega13.C00.N3391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x49cbb517de8a77f86d7064750,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x217080bdca1a01eb598878bc6,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0201fa3c4b34193132300828072701821950166415140d04bf15]⟩,⟨2,0x21111bcdb4cb2b46be129373c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013902]⟩,⟨2,0x34ac87a60803f1b8ef4e03a86,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020004]⟩,⟨2,0x4446946a8f5f52df3df02ca,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2c40e7e0d1811a94dd06103cc,0x100200111100,[.raw 2 0x37ff55f 31 0x12b024b3c0f3b0a39053814360f340532041d02191618061702160e0e2d1b]⟩,⟨2,0x2e4c07a73a2b99f9624fd65c8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xcb6227dda1615385e98f2214,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902013a02]⟩,⟨2,0xa62c70139c88e2d537848f80,0x110010200111,[.raw 2 0x35f7fd5 8 0x13a022204013902]⟩,⟨2,0x7c7d8cd505786ac32e0bee2,0x1001201111000,[.raw 2 0x1f7d57f 25 0x139020a3c053b37351933232e052c0128081d02180c0e3c15]⟩,⟨2,0x108bfad7d4ce48e38bf45b630,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x1ff562d6d2794329cc3336bda,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f020a3c053b052e0a2402210220021d0219020d1413]⟩,⟨2,0x22f9c32c4ac3fdbe59ff7c530,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1c255053932703d75d4de8920,0x110101010021,[.raw 2 0x35dddfd 23 0xa3c053b052e0a2402210220021d0219020d1413012f02]⟩,⟨2,0x844a5debda9413102ff678b6,0x120101000011,[.raw 2 0x37ddff5 27 0x13c02053632342d30052b01260a230c1a06180211140e020d5a17]⟩,⟨2,0x108b97bfdc9259cda156c194a,0x110101210001,[.raw 2 0x35dddfd 27 0x1e3c05371432142e142b01281e230820061d0e19040e3217012f02]⟩,⟨2,0x8b4e335b558a7068105c0ea,0x1001100111020,[.raw 2 0x1f5f57f 19 0x13c023b023901380135012e0203020f013a02]⟩,⟨2,0x1af14b01eeec5421e8653d67e,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b020004012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3391.length) := [(0xd62209cd14922ed4297981da,2,40),(0x3a48189effef17141c4289744,13,13),(0x136b2e760eebfdda912146124,13,24),(0x42ec7489f93d0d27723aa2a4,13,29),(0x3955fade1f23ee41ea3e3f940,14,14),(0x2fa1dde23ad11efd32a1a9104,14,24),(0x19197c0e7aa7d8d5243425478,14,27),(0x13c71170f131a1996dc51532c,14,31),(0x27377d936bd1164b1697f628,14,40),(0x1714e08e2e2c336825b07469c,14,44),(0xfae7c53c26f0c941f3805eee,14,51),(0x259982b0320ba00265c11466,15,43),(0x71b6cd01f2e71826ff6a00daa,16,46),(0x2b11f127d82580d8214fb0104,17,18),(0x6240a6609d88c679ddf3d548,18,25),(0x392c10a653038d7c4607123ee,18,49),(0xa95adbe1b88f4501feb95e70,18,57),(0x1f294c7d72653fd762570a716,19,59),(0x47c8f81105931b25b4e80e84,21,25),(0x27d06fe901d0285fd7f76ae6c,21,35),(0xa588fa5b531c9c8e37bbff52,21,50),(0x665013174b3a7b3dd36738e78,21,53),(0x12f88ef74ebb7f42b4e58dc78,22,32),(0x856902af1a36688f7d9c256a4,22,35),(0x312d192ba0f27db388e763902,22,54),(0x172820252080fb4a0b6662674,23,49),(0x1b415d953e026db5402222c08,23,50),(0x7c7aea6cdd9f93a4935a9e204,23,52),(0xc606739f707ee610c7a54740,24,38),(0xc230c38b5e978577acbf6662,24,39),(0x58c066a5cbad7ad6c4f124b2,24,40),(0x2e2e4180379e019301ea0a5cc,24,51),(0x569aa0cc22bff645804ffa59a,24,58),(0x12527b0d67f764af24f3ec748,25,25),(0x39f8e05eab09f5d960f54abcc,25,29),(0x9476ce7d0bbd70cfc40b0206,25,40),(0x8781df65fb6467705f6e2ea50,25,48),(0x300ae72aba392e46a25aef220,26,51),(0x19f5c7887a8682606bc7da8ec,26,52),(0xa3d587a2d265fd5733b589aca,27,60),(0x1302d45a8f9acf2d6fb646974,28,35),(0x5e55a3b52ba38c885659b558,29,40),(0x15560e614ccdc9e5c35b0df2,29,44),(0x2b700f06122267d300b8facde,29,60),(0x393972d7fd643547023ba8204,30,52),(0x78fb64cc0e76b3938f1b27a8,31,46),(0x2a117b090889b4d355b919904,31,51),(0x76ffb19f0a2c737bd5735498,31,54),(0x7e8845a42ba76e1f9231db5e6,32,43),(0x1b27388ad2140d3a179973486,32,48),(0x1312f85d23911ee1c9ec7ef40,32,50),(0x2805e76399b01c9b3a5f559ba,32,53),(0x3e73f8a1e0e69835589f2d2e2,32,55),(0x48b3bce3d0f9239fa02e31986,33,51),(0x142fcd115e4b57637c530ba1c,33,52),(0x188ae799f6ff0a2a8055c751c6,33,60),(0xb3eaca1507c7455aa3a0eec6,38,43),(0x11cd447fea4ef2e06cc94f160,38,52),(0x8374b07d9e4b6b2d46f2d048,38,56),(0x4216417fc4374c43710f37508,38,60),(0x28b5a52c6558a9c66ef83503,39,45),(0x8ca9846a4cc30ea9f455e826,39,49),(0x1010ad939bfec350b30d1922d,39,54),(0x393afccaadf488953a83fbfe,39,56),(0xfc07a445ecf2255c596a763,39,57),(0x140c6d20b06e25d88a15ec5f3,40,46),(0x3b514126fd58ac76abd14da9,40,49),(0x1730d70c758b0e1cdc352bf8,40,52),(0x11547fb421d7d6074364e5f34,40,54),(0x78d113ebfd200dfaa152075e,40,57),(0x9d0d786a6929cc713a9611ce,42,52),(0x5e1601a94fb5dcaffad22bbf,42,53),(0x5ba5efb75edfe4afeb0ac028,42,54),(0x731a01e8d984cff1327b1c788,46,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3391

namespace W113Vega13.C00.N3394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x175f0887897ea0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013902]⟩,⟨2,0xe2d29a13deb20,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013d013a013906]⟩,⟨2,0x1733bce16e4ee0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb2f9ba5f92a60,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013902]⟩,⟨2,0x6f97863ae7b00,0x112010000111,[.raw 2 0x35f7fd5 10 0x13d012c012b06013902]⟩,⟨2,0x427360e84ea00,0x10110201100,[.raw 2 0x3dd7f5f 36 0x13c013b0139013501340132020d0a380a31052c0f2b1423021d0a1902130412020d1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3394.length) := [(0x11b55460ed8f40,13,29),(0x1aa96eeafd20b0,13,45),(0x5c6b9b703bc1c,13,53),(0x14c40e48989200,13,57),(0xb44149f6158c0,14,45),(0x1b9880dbbcece6,14,56),(0x1f15920c4aaba,15,52),(0x9e7c79f3c5c3c,15,53),(0x102a11c551c4ec,15,56),(0x196166ca819600,16,46),(0x42bfa982a50e0,16,48),(0x352ab4e3c4d630,17,45),(0x46214d84d6200,18,25),(0x154f0492908a40,18,29),(0x6744a84e669ca,18,56),(0x9fc7138fb860,19,25),(0x15eb68d7ffc454,19,56),(0x14c40e48989200,21,52),(0xbe4b7da192a08,21,53),(0x285ba81d83962e,22,53),(0x20d5f59e592b0,24,45),(0xfa5a0193bb1fe,24,52),(0x7fa4a790409c0,25,25),(0xe0eeb5cebbb0,25,33),(0x872831eb3ab480,25,36),(0x17f1c255849808,25,43),(0x4d8b9d92d70ba0,25,51),(0x10386133d18328,25,60),(0x2857ca5ccfc294,26,52),(0xf79d6e10712b4,26,53),(0xe49ceecad0e22,26,56),(0x31c5c78fb9f3e,27,52),(0x150d62c66e7ba2,27,53),(0x5c0a1bc94900c,28,52),(0x22946566396930,29,43),(0x397ec1cb5a9110,29,44),(0xb818ab32860c0,29,47),(0x147415789cf390,29,60),(0x13cf6041499678,30,53),(0x118fb048e32530,31,53),(0x188cabd4a7add0,31,56),(0x6909d0d42c372,32,52),(0x12b6f815dd1b4e,32,53),(0x40eaf0321734c0,33,35),(0xae4ff09e3a1f00,33,36),(0x93a3b20ededa8,33,49),(0x4242c1f224cf0,33,51),(0x31c042edbf6c84,33,52),(0x18795ae8450a4a,33,53),(0xda91050d0b5e4,33,56),(0x6896132e2eca30,35,43),(0x53aee8ca217a68,35,46),(0x29cc9637f78a0,35,48),(0x18971d239794700,36,46),(0x5d9a7fd0c5fc40,36,61),(0x6af2cd7d7b5c,38,53),(0x10a2688fac5f8,39,48),(0x564120fc70468,39,54),(0x1f48842a68950,40,48),(0x1ff4648e3f550,40,54),(0x3fdda6e6d15d8,40,57),(0x1f6deb033cbf6,41,52),(0x37a84657c824b,41,53),(0x915a8b8e0414,42,52),(0x3d5caa5073b1,42,56),(0x22837cbc6ad4f0,43,45),(0x65118504fd3ef0,43,49),(0x4f548fa7118313,43,56),(0x85a937f8c6e4a4,44,46),(0x1c34863aa8bf90,44,48),(0xb90fbff21a17a8,44,54),(0x81c95945b99080,44,61),(0xded10570bfed4,45,49),(0x8ac035025d5598,46,51),(0x48e7ac3f58a761,46,52),(0x268104bb6b2111,46,56),(0x146fda376a2080,46,57),(0xf1eca79c9ad80,47,48),(0x2ab29b09771bc8,48,57),(0x89a6fe65fe7ce0,49,61),(0x214bcd19ebb100,50,57),(0x29cc527ff9d6f8,51,54),(0x3907078297dbe0,51,61),(0x4ae6d65a2e399,56,58),(0x2162281b164006,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3394

namespace W113Vega13.C00.N3395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x652fbe8c54870e359ce8e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013902]⟩,⟨2,0x6ebb219ccdc3ae98e49be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4749063f9ea9d6c7c118,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053b0f390f380536053505340f32142c14241423021d08191919]⟩,⟨2,0x31e17a1c732fac0d0063a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013902]⟩,⟨2,0x2dce344a858ead4989776,0x10110201100,[.raw 2 0x3dd7f5f 38 0x13c013b0139013501340132020d053d0a3805310a2b1423021d081904130212020e020d1e17]⟩,⟨2,0x2863982b0aed4ca0471e4,0x110101210001,[.raw 2 0x35dddfd 25 0x193d0a3c0f3b23320f2e28230e1d0a190412020d2815012f02]⟩,⟨2,0x2df7b2752af8ee8376a48,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f02193d0a3c0f3b23320f2e28230e1d0a190412020d2815]⟩,⟨2,0x13df9cd02f7430fe713a4,0x1021010111000,[.raw 2 0x1f7757f 31 0x134020c04053c4b3b0f3a1438323505322d31142e1e23141d121902137319]⟩,⟨2,0xc8097094470275b12880,0x100101211000,[.raw 2 0x37ddd7f 19 0x13d0205320a22021d021a02160215020e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3395.length) := [(0x363747e988b54277fa4ed4,2,36),(0x1410eaa0f2d26911dd3822,2,61),(0x585068116e652e2f89334,12,24),(0x39b13bac956a2f488f200,13,25),(0x4cb06423dfe7c4cb28398,13,29),(0x4564515f05afa148a79d8,13,53),(0xb092ca9f07224874e69fe,13,54),(0xb8b656f7ba328c2636d8c,13,56),(0x70aba79ab918dd1a8ec7e,13,57),(0x6283835b4fbcb18f2172a,14,54),(0xa4defa09687ccd9ed484,15,53),(0x2ab936f3bcbdfd9f6538a,16,48),(0x35820eb20599c24ba158e,16,53),(0x464766022a81eff765070,17,49),(0x36a946586eaf7b33f2e4,17,61),(0x5713f394a8498fbf436fa,20,49),(0xce41f9dd026649f88ec0,20,52),(0x1686e5e3bb2fa53e94aae,21,49),(0x86a7b6c3aff11aeade748,21,52),(0x71270a78f6f6c15ce91ac,21,53),(0xc08e21b838d0b808d396c,22,46),(0x30dcd99816b3b08607a78,22,52),(0x354cdd83e5a203059bbd6,23,52),(0x3da4a133362b1504c2eb0,24,25),(0x721919efa1f1b0795ae04,24,36),(0x1242d1321c80af24146950,24,49),(0x171c078735e1bc56570bb6,24,52),(0x83720678b32e92aeea0a,24,54),(0x78542ccbca868811cc114,24,56),(0x387e0f86953ac3f918e8c,24,61),(0x902ee25a363d72234fca,25,40),(0xd6b22de925aacb44c77ce,25,51),(0xbe8e5a0afb1a4b94475e8,25,61),(0x146b3517f690caaa85fc1e,26,53),(0x20d945b866076f5f2e5b6,26,56),(0x5aa71a8402e1daa722f90,27,49),(0x33e4f3f55f977b10b550c,29,36),(0xd6324b5af32772020b6,29,40),(0x6d5eae0d99d5eaea7bb3e,29,44),(0x661fe998853e18c118ec,29,49),(0x57061f396af6499cf20e2,29,50),(0x2a11a6d089b4e98648470,29,58),(0x8ede62b34f465999f90b8,29,60),(0x549367997f1216d59be40,31,52),(0x28d48957e407ff1428c34,31,54),(0xd206a5b5b6e8b3ad5cc44,32,61),(0x20ede8198d714845d8f26,33,50),(0x7a6267c5d70a3fca5a1e,33,53),(0x14bc62eae7092ba51fa6,33,56),(0x64db157fdcbec8ff625a0,33,60),(0x395fa20ec8a046915c2e4,35,43),(0x389b3c120178a2eda87e2,35,46),(0x137590b507809a7bfd43a,40,46),(0x2a4014908d5a196139c3,40,48),(0x5499e3f3e8e37db5b51b,40,54),(0x81739d3554718e60729d,40,57),(0x2feae25fbfa91f2d2406,40,59),(0x1ba34cb6e75ca10b2db21,41,46),(0x502caeb5e4ec566c9da1,41,53),(0x3835c628cdb8e010cd9,42,52),(0x222d742016c3a0eddacba8,43,56),(0x122a4ba3f232a5049d11c5,44,46),(0x6d1307835f57a9936607c,45,49),(0x8d006b817eed37240d704,46,51),(0xccdf7c4ee05ccb7b74535,46,60),(0x25175aaf079fb735b663e3,46,61),(0x2a79c765611378892dd7e,48,50),(0x15fa4b10a4546bbb9288e,48,51),(0xcb9676cb0e4665828d98d,48,61),(0x7cc17cbf12cbe8026578c,49,59),(0xc589af24fe2e7e8d2bdb6,50,52),(0xf88ccfcbf5a31cd8ad30e,50,54),(0x1608862d09395ef0e928c1,50,59),(0x1d514e2bc99d20744f162,51,54),(0xbff8cd200ed23bba9ecc3,51,56),(0x1603d41f0a9ab24c6dd57,52,59),(0x6a37ff7dc4c7e0560c4f3,53,53),(0x9399852ca9770b29ded7b,53,58),(0x7259a8967e304aa5857ce,53,60),(0x22dc632851140c2e9e5fdc,54,60),(0x49b30b2291063821cbe15,55,61),(0x5ed6096792a7421e695c9,57,57),(0x4c1a717c86aa9d6a374af,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3395

namespace W113Vega13.C00.N3396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x30dc85870a4e57f340c48ea,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013c02]⟩,⟨2,0x5e52e088088df307525f8e,0x1210010001111,[.raw 2 0x1df7f55 10 0x13302013c012c012b06]⟩,⟨2,0x1bad4522f310534aa45a02a,0x110210001111,[.raw 2 0x35f7f55 29 0x143841350f343c33192e052c0128161f101d0818061214036919013c02]⟩,⟨2,0x4aa215f135b90bb8f82af30,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0133012c06]⟩,⟨2,0x18ee55b90a6851ee8a13486,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0133012b06012c02]⟩,⟨2,0x174a9b7c5aeb1cfeec783aa,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b0201873c2d360a340f322d31052d01aa2c022801c82401a0230a1d1e194a1601ff1b]⟩,⟨2,0x44949aa070303006c8beef8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013902]⟩,⟨2,0x4fc28d5e0e2e68e0c62ee86,0x10110201100,[.raw 2 0x3dd7f5f 36 0x23b013502340132012f0224030d0a380a31052c0f2b1423021d0a1902130412020d1e15]⟩,⟨2,0x95c1d00ab7fe76083482,0x21101110000,[.raw 2 0x3f5d5ff 25 0x1e3c0f3b053a0a351934053105300a23081d02152315013302]⟩,⟨2,0xb261149963fff8d2693da2,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13c012c012b06013302]⟩,⟨2,0x126e002fee59585ac62ba6c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c012f012e06012c02]⟩,⟨2,0x27680e5de42a89e228b68ec,0x110101010201,[.raw 2 0x35dddfd 10 0x13c013a012e06012f02]⟩,⟨2,0x3ce15e7b1a2930d945a7122,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013c012e012c06]⟩,⟨2,0x7ead72bd2961511699f44c,0x1120101000110,[.raw 2 0x17ddfd7 8 0x131020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3396.length) := [(0x16dd0cc3c871bc297f91ba,3,38),(0x5bf5016de040be0703dfaf0,13,25),(0xf3ce27f09e2ba2372e9b2c,13,31),(0x20e187504ee5df330936b08,13,44),(0x1823e1d05a3d5e3b2371a56,13,54),(0x77f50ea8a72a26ccb93b982,14,45),(0xbdb3e4920ee78f6872bb424,14,51),(0x1d6a155be9992b299c2ab7c,15,53),(0x1146e765d2c486ba3a5e9716,16,46),(0x2be298d42ff9db66c25c3c4,17,35),(0x246c929aba00a801ad0ac10,17,51),(0x2fc3e35b42ce98aa6411022,17,56),(0x71b860af8549eabe9a31bbc,18,35),(0x7de4ef9d22f5f80add0216e,18,43),(0x15c413d6f9b0f5bcb27c8638,18,60),(0x7189ea602cc6a1ced02c432,19,43),(0x5b5f1cfc1d69a52a088a840,20,53),(0x7f3b191779855896aa778e8,21,36),(0x712b535b02cf101a5180ff0,21,52),(0xc4808c756b1d300dbb61b34,21,53),(0x1289ea422047b3b788c71fe,21,59),(0x772e0a1b3cec469e9bb94,22,46),(0xc87b35ff6d2adeb36983e2,22,50),(0x6e2c1fbd0b9aaa118e37d0,23,25),(0x379a725fbeeff5da417242,23,49),(0x1b8ee34a20948ea09ad2e30,24,25),(0x106979b1f16b451c2e4ffd80,24,35),(0x6a8c12f5c6a8b0590372c7e,24,45),(0xa7c9cba1cb7075f1c2f2c98,24,49),(0xc8b95094c7181a8db75a482,24,52),(0x109ed400e7470d63b996470,25,29),(0x4b28feacb45c76fcef14ee,25,40),(0x1135faff004c3211f18b73c,26,45),(0xd2dd7ddaa035a671b6bfbd2,26,51),(0x5e37f7a419afddd4c0e9e8a,26,53),(0x454eac49cec5d45fd405934,29,29),(0x210f3a17439dbb93fa10818,29,53),(0x320098389c369160f104196,29,58),(0xc39d8caf9643b867b72c91c,31,35),(0x49c54f10d4b1e044f4217b4,31,52),(0x40b71f0e691e1ce127e45e4,32,35),(0x2f92a4679fe91eb74f51a82,32,45),(0x1b946b23b40d0ae55b66986,32,52),(0x41808bb7dc1956630b398d6,32,53),(0x475fe7d29e7adc45cfdfba8,32,54),(0x1f06e736d477a914e4f4b280,33,36),(0x638ff0cf5da03eb435ee10e,33,51),(0xabf92e87283d79c91bfe32,33,52),(0x1ee42380f7883ca8fb8cd2ac,35,43),(0xe9660e47a04b3053e9259dc,35,59),(0x172438ca4455237ae70b6ff,38,45),(0x670013920298819736481e,38,52),(0x18f38b7049437a9ce58076a,38,53),(0x679371e8aded1ba122522c,38,54),(0x107720c069ade95accd3af9,38,56),(0x81ad740f0fd45e7f62cace,39,54),(0xee6ede9e938fe90bf73c75,39,56),(0x650621bfead1b0434020ab,39,60),(0x23399e284065140ac18b7ab,40,46),(0x15a7150f36672a708549b6e,40,52),(0x16b92e777ff07b469496d0b,40,54),(0x1842dbf3111cf0b809177,40,56),(0xc3834b2cf8292fe832c650,40,60),(0x1bdfa20de1d79634913901,41,46),(0xb5f14c63d791201c502c8,41,53),(0x3ecc33e8fb926002db0d,41,54),(0x4f2566fc00a266eda21826,41,59),(0xa338737015fb47f01e56b77,43,43),(0x1f787398435d2a0bcd53e66a,44,46),(0x12d32f030d7509b7cefd1176,44,58),(0x19e968a22e59a42c85b04f,45,48),(0x684c0954a7eec12d8f1fa7d,46,52),(0x168c43b4b2f010fa1378599,49,54),(0x15d984eaf200dfc8af837f8,50,52),(0x82d03c2eb61e831879170d2,50,54),(0x36da536818230c91d039442,52,52),(0x534ac2f8f537351839f228f,53,53),(0x49344eb9415765b1ccbb38,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3396

namespace W113Vega13.C00.N3397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2baca07458f6bf76a3902a2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020204012c02]⟩,⟨2,0x7483c9664bdb1a5b6dc3730,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x329ca561b1575508459e396,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020f3a0a3505330a2e052c0a230619020e020d0f13]⟩,⟨2,0x1545979acb2337914cd09d6,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13a02053705350534052c052b0221080e0f0f]⟩,⟨2,0x435e1853c140eba4ebd1fb6,0x1001200111000,[.raw 2 0x1f7f57f 30 0x13a020196357d2e0429012801fa243220641f0a1d281b32196e0e03f417]⟩,⟨2,0x1abaf16b2da065f4d74c82e,0x110210000111,[.raw 2 0x35f7fd5 27 0x53a19350a330532142e0f2c0a24021d0212040e020d1e17013902]⟩,⟨2,0x21f11981d92b6fe4e5ae8b6,0x110011002111,[.raw 2 0x35f5fd5 10 0x136012c012b06013a02]⟩,⟨2,0x6edc46a2a4d9491d4fe37c,0x112011000111,[.raw 2 0x35f5fd5 19 0x53705350534052c052b0221080e0f0f013a02]⟩,⟨2,0xcbc538df93711e5298857c,0x1011011200011,[.raw 2 0x1d75ff5 34 0x1c83a01c83619357d324b2d01af2c062a042802de233c1d50191e16039019012b02]⟩,⟨2,0x420750bf25e3dda7d7558d8,0x1001010110021,[.raw 2 0x1f775fd 23 0xf3a0a3505330a2e052c0a230619020e020d0f13012d02]⟩,⟨2,0x656988d52661fe0a22fffc,0x1001211100010,[.raw 2 0x1f757f7 12 0x1390135012c020c08012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3397.length) := [(0x399ca220e95fc7f329fb830,13,35),(0x355d0993f1bf0444705ef08,13,51),(0x52200eb472904818b06e5ac,13,56),(0x4ce269ad25246f768655234,14,14),(0x511bfa1b791b76a4f2864dc,14,44),(0xde2f1816a38ba19c2b817c,14,50),(0x689dcc4ccb9de83cd969c4e,16,46),(0xc7507407b957a8dcd2885c,17,50),(0x18338fcd84d694c8244c6,17,56),(0xa7fe50e357423f821df85fe,17,58),(0x3c294bd6b9ed2b80c29f176,18,43),(0x326b930fc1cfea1ec4c7bd8,18,49),(0xd57ed255bcca06a002d64a,18,52),(0x451c317f89f446a6c692a92,20,46),(0x3bb95a5eca1e59dcbb3fd8,22,49),(0x4232b9efe9251bcdb11eb3c,22,53),(0x1c259968b1b5594d2aa4db4,24,36),(0x7b9490790b171a35751f800,24,44),(0x6bd5050c9d5514015b59488,24,50),(0xb284199e83017a137e0a8a,24,51),(0x2e9b5bdbe80b92c294bc14a,24,53),(0x6220e74f27ab6b1d32fac0c,24,56),(0xdf5c9796e5fe53589aea34,25,25),(0x50f9b32b5d26ff14ac8ac10,25,29),(0x9997093fe058f52d9aca178,25,35),(0xdf5a9e88604e7939a1a4a6,25,41),(0x4d8b093207fb8662dcb2c82,25,50),(0x6573bedfd7117db945a04ce,25,51),(0x3bc8574658df640c063ba6,25,52),(0x269d588976983665ebdeeea0,26,35),(0x6d40daa2fed3809dda5ef5a,26,46),(0x20cc4ad9803bd368727f0fa,26,50),(0x60bce10462878b129939070,26,51),(0x661ccc28a30bcb8e6c45690,26,53),(0x166f35f7654c16d682a0e866,26,58),(0x1f3f8e06086b16482655ba,27,46),(0x1bbbc086da9ff1a18f37abc,28,32),(0x43e20001fcd030f8f2bcfc8,28,46),(0x4bf56efb3366de4bd59cafa,28,49),(0xc2a87903adb8f5ec883bd8,29,29),(0x38a9746106bb3bcfc9aee4,29,32),(0x198d9e946b7ee26499b2508,29,35),(0x3e995d2bc79b805151836,29,40),(0x34645725641af10ac01afcc,29,44),(0x158cc5a6a9463423db11400,29,46),(0x67828f1bb780d689338296e,30,46),(0x6358f9d9cd8bc50bcbebdea,30,53),(0x5921e84d266d6201bee0496,31,53),(0x4ee534c6aeed6362c664de0,31,54),(0x31cadd87bd1b3bca7cc409c,32,35),(0xf98b9b020ed89188818c0,32,42),(0x7ac58aed67def9941387bfe,32,53),(0x1dd3609790548ea5919e30c,32,56),(0x1e079eb62bbb089a3f094b4,33,35),(0xcbcb3fb53c21720cc12c130,33,36),(0x57118bc3b5bc173818b552,33,40),(0x1780ea40712dd41c730a76,33,44),(0x70bec6b71509c95fbd44c5c,33,51),(0x449b437022e14aa07d28fe6,35,38),(0x3d45f47b016661d82fcdb4,35,41),(0x21b67c36e93cdf45ee380ee,36,38),(0x3a5494a6d932e52f7ca6fba,36,52),(0x10ef1ce37a684b5f7d76e25,38,44),(0x4cdcb6cf0be31cacc498d6,38,53),(0x3ce36937df7cad018ce8b1d,38,58),(0x209a8bc71acc17d409b7e,39,46),(0xe4b49cd58be9c8e4c6f02d,39,49),(0xcbff132b462371bf7557e8,39,54),(0xca4125436c0a1dbb7055da,40,46),(0x284fb297c99d8557cc865b,40,52),(0x9f3c09b9bcbe7f2f2f14bc,40,54),(0x77b54729fe8f337ac41aa6,41,46),(0xe479278ffea08d5b18aa40,41,52),(0x20197167948814fd836562,41,54),(0x14b2a7ec081f5959ed5e79f,42,43),(0x97c29ce2360cc61d97f07c,42,52),(0xbc278f91021960a94c8a8b,42,53),(0x155d8f6ada121fd6e0c4461,43,56),(0xc01c5a876d17aae30135395,49,56),(0x1ea00197f8ecd95809887de,52,54),(0x2aab383c7be7dd021868da8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3397

namespace W113Vega13.C00.N3400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2bc60,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020136020604]⟩,⟨2,0x67171,0x120101000110,[.raw 2 0x37ddfd7 10 0x138020134020c020006]⟩,⟨2,0x4b1c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,90799,0x201101110000,[.raw 2 0x3f5d5ff 8 0x136020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3400.length) := [(3126,0,0),(6229,0,1),(6152,0,2),(6718,0,3),(6685,0,4),(6530,0,5),(6270,0,6),(6612,0,7),(6078,0,8),(6595,0,9),(6557,0,10),(6273,0,11),(6408,0,12),(0x42a5dc,0,52),(3065,1,1),(6137,1,2),(6682,1,3),(6595,1,4),(6504,1,5),(6264,1,6),(6739,1,7),(6092,1,8),(6703,1,9),(6846,1,10),(6075,1,11),(6325,1,12),(3038,2,2),(6816,2,3),(6719,2,4),(6561,2,5),(6254,2,6),(6826,2,7),(5971,2,8),(6694,2,9),(6799,2,10),(5972,2,11),(6431,2,12),(0xf4f20,2,54),(3089,3,3),(5742,3,4),(5602,3,5),(6820,3,6),(6951,3,7),(6860,3,8),(5641,3,9),(6870,3,10),(6303,3,11),(6963,3,12),(0x133869,3,14),(0x5ad37,3,23),(0xf0e68,3,25),(0x5859e2,3,35),(82075,3,40),(0x1afe7,3,46),(0x2cc191,3,50),(0x69bf2c,3,55),(3006,4,4),(6312,4,5),(6553,4,6),(5747,4,7),(6965,4,8),(6320,4,9),(6002,4,10),(6914,4,11),(6127,4,12),(3108,5,5),(6287,5,6),(5519,5,7),(6728,5,8),(6875,5,9),(6143,5,10),(7203,5,11),(5599,5,12),(3163,6,6),(6864,6,7),(6041,6,8),(6462,6,9),(6873,6,10),(6185,6,11),(6518,6,12),(0x6df21,6,29),(0x4a115,6,52),(3850,7,7),(6443,7,8),(5124,7,9),(7283,7,10),(5880,7,11),(7591,7,12),(2872,8,8),(7088,8,9),(6627,8,10),(6330,8,11),(6023,8,12),(3136,9,9),(4972,9,10),(7123,9,11),(6123,9,12),(3125,10,10),(5756,10,11),(7773,10,12),(3155,11,11),(5978,11,12),(3413,12,12),(0x69e4f,12,14),(61822,12,23),(0x2661f,12,24),(0x1c7f62,12,25),(0x4e614e,12,46),(0xbce07,12,53),(0x108546,12,55),(97887,14,22),(0x1de69,14,29),(0xae8dc,14,36),(756,14,45),(0x77be7,14,51),(41068,17,52),(10362,18,23),(69842,18,52),(31357,21,54),(14181,22,23),(0x49aaf,22,24),(0x24261,22,25),(0xcf1a3,22,43),(0x54ef9,22,46),(0x3b6b0,22,55),(75754,23,29),(0x29983,23,35),(0x10540d,23,36),(1826,23,40),(71876,23,45),(0x45957,23,54),(0x27625,24,36),(14870,24,40),(59907,24,49),(14394,24,51),(0x29d8b,24,54),(71022,25,29),(4697,25,35),(0xe9831,25,36),(3158,25,40),(0x87a43,25,44),(0x2b5ad,25,51),(0x796be,25,52),(0x639d2,25,54),(68934,26,51),(0x147126,29,35),(28697,29,55),(0x4475b,33,52),(0x3695e9,35,36),(0x21e493,35,48),(0x21e34,35,52),(0x271c02,35,53),(0x9bf77,35,54),(0x6652c6,36,46),(0x2ae6b2,36,55),(17587,40,47),(0x9d66b,43,52),(0x1b83df,44,46),(0x46b49,44,48),(0x3003f,46,49),(0x167cd3,46,54),(72366,47,50),(0x8aed3,47,51),(0x69238,47,52),(0x2ec41,48,53),(0xb596f,50,53),(0x5878e,51,55),(0x15d87f,52,56),(0xaa1c8,53,54),(0x2f240a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(200,![11,-10,0,-1,-21,40,4,-36,5,20,-9,8,-25]),(72714,![0,0,1,2,-1,-3,1,4,0,-2,3,-2,3]),(1431,![2,4,6,16,-12,-26,9,40,-4,-25,33,-18,27]),(26581,![2,2,0,1,3,2,-1,0,-3,-4,-2,-1,1]),(359,![16,-26,-26,-14,1,29,21,13,35,2,-23,-40,27]),(56534,![1,-4,0,-3,-1,4,0,-4,3,3,1,-1,-1]),(2767,![6,-4,4,-14,-15,-30,2,11,5,11,40,5,-15]),(1622,![17,26,31,-29,-31,-18,17,-18,36,-40,-25,19,15])]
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
theorem conclusion : AffineWireTree.Solves t3400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3400

namespace W113Vega13.C00.N3401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x78a7e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x37882,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380131012c06]⟩,⟨2,0x235ab,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020136020604]⟩,⟨2,4169,0x1001020111001,[.raw 2 0x1f7f57d 15 0x13802013701350131012c0207020b]⟩,⟨2,7883,0x1000120111100,[.raw 2 0x1fdf55f 12 0x23801370135013108012c02]⟩,⟨2,0x1da81,0x201101110000,[.raw 2 0x3f5d5ff 8 0x136020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3401.length) := [(12923,0,0),(25650,0,1),(25765,0,2),(24808,0,3),(25371,0,4),(25276,0,5),(24772,0,6),(25629,0,7),(25943,0,8),(25610,0,9),(25756,0,10),(25258,0,11),(24986,0,12),(0x16dde5,0,50),(12799,1,1),(25613,1,2),(25174,1,3),(25411,1,4),(25428,1,5),(25198,1,6),(25541,1,7),(25653,1,8),(25574,1,9),(25574,1,10),(25380,1,11),(25304,1,12),(12835,2,2),(24977,2,3),(25408,2,4),(25344,2,5),(24933,2,6),(25618,2,7),(25809,2,8),(25645,2,9),(25663,2,10),(25301,2,11),(25171,2,12),(0x4503f,2,51),(0x203723,2,52),(0x1a58db,2,54),(13365,3,3),(25701,3,4),(25889,3,5),(26814,3,6),(25285,3,7),(24655,3,8),(25251,3,9),(25030,3,10),(25930,3,11),(26454,3,12),(43910,3,44),(0x30f193,3,50),(12765,4,4),(25537,4,5),(25719,4,6),(25452,4,7),(25387,4,8),(25432,4,9),(25431,4,10),(25581,4,11),(25619,4,12),(12855,5,5),(25928,5,6),(25320,5,7),(25211,5,8),(25439,5,9),(25304,5,10),(25618,5,11),(25749,5,12),(13484,6,6),(25225,6,7),(24611,6,8),(25170,6,9),(25004,6,10),(25976,6,11),(26472,6,12),(0xbec42,6,29),(0x360a86,6,36),(0x12ba95,6,52),(12845,7,7),(25613,7,8),(25457,7,9),(25621,7,10),(25371,7,11),(25395,7,12),(13037,8,8),(25670,8,9),(25819,8,10),(25225,8,11),(24830,8,12),(12781,9,9),(25584,9,10),(25410,9,11),(25250,9,12),(67184,9,52),(12853,10,10),(25348,10,11),(25138,10,12),(12845,11,11),(25784,11,12),(13133,12,12),(0x1b4551,12,46),(0x1f530,14,22),(0x925fd,14,36),(0x473e0,14,45),(0xa478a,14,51),(84867,14,52),(79906,17,54),(0x66b21,21,49),(0x68286,21,54),(30411,22,50),(0x20904,22,53),(0x124fc6,22,55),(0x45320,23,50),(0x2a5ab,23,54),(58516,24,35),(12910,24,50),(0x3d25e,24,54),(18368,25,29),(0x2a30c,25,44),(0x7f994,25,45),(0x736b0,25,49),(89097,25,51),(0x29c1d,25,52),(40461,25,54),(73484,26,50),(56220,26,51),(13112,28,54),(21234,29,29),(0x1b60b1,29,35),(0x6f59d,29,44),(0x31372,29,53),(28680,29,54),(0xbfe11,29,55),(0x65e63,32,54),(0x2d0c0,33,44),(0x73a3d,33,49),(0x3038b6,35,45),(0xf922d,35,46),(0xe1990,35,47),(0x1ad6ee,35,48),(0x60b3e,35,52),(0x44a96d,35,53),(0x349e8b,35,56),(0x39f62c,36,46),(0x4ac0a,36,53),(0x2d1d6f,36,55),(41900,40,55),(0x2f602,44,45),(0x8e8d9,44,48),(0x15eaf5,45,53),(0x3baaac,45,55),(0x96a01,46,47),(46287,46,50),(23908,46,53),(0x100e90,46,54),(0x2de860,46,56),(0x680e0,47,51),(0x5df0c,48,50),(9973,48,54),(0xb1155,49,49),(0x107029,49,53),(0xddc3c,49,55),(0xe6b59,50,53),(0x1835b3,50,56),(0x34148,51,53),(0xe2d99,51,55),(65710,52,52),(0x30b1f,52,55),(0x38085,52,56),(0xba927,54,55),(50483,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62083,![1,-4,-1,1,-3,-1,3,1,4,4,0,-1,0]),(1925,![2,-7,-2,1,3,-35,1,40,-2,-19,13,1,17]),(43016,![2,0,-3,-2,1,2,4,1,1,-4,0,-1,-3]),(1397,![20,8,15,-37,-6,-12,-40,7,25,8,14,-13,-28])]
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
theorem conclusion : AffineWireTree.Solves t3401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3401

namespace W113Vega13.C00.N3402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2676c4e85c9ff61e6,0x110201001110,[.raw 2 0x35fdf57 27 0x12d020f370a360a320f2e0a24021d041904180617020e020d1e17]⟩,⟨2,0x130491a0f314b8b9e,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d021e370f36053505340a30052e142402210a1a08190a0d3c17]⟩,⟨2,0x239a279fc539bdfd0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x96914317c54fac5c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201370130012c020608]⟩,⟨2,0x8a0ad94c8c3892e0,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020136020604]⟩,⟨2,0xdaa4cedb3035e73e,0x1001010110021,[.raw 2 0x1f775fd 27 0x1e370f36053505340a30052e142402210a1a08190a0d3c17012d02]⟩,⟨2,0x89b637d546c87360,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8beb699631a0274e,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013702]⟩,⟨2,0xcd8d95293c090ed0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xcf3070c06f0cd122,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3402.length) := [(0xba596e2ad71d91180,2,54),(0x10f5904f27b595ca8c,2,55),(0x285735399853aa65c,3,14),(0x6a317bdcf90e93db8,3,24),(0x5a54072462297f156,3,49),(0xacc3ec9f92e76f5dc,6,29),(0xe3c0a85524ad55b8,6,36),(0x1b83aa5a4957d7f02,6,40),(0x1fd31c45e357389aac,6,50),(0xb2ebb2465f70038e2,6,54),(0x120c7a24f8353b2be,12,51),(0x12ce0a07f194daa04,13,13),(0xeb86d6e6fe30536,13,40),(0x1cd911dd18324478,14,14),(0x4a4412fa924106a10,14,24),(0x7833779beed306c,14,40),(0xbd8e8d01a3498cba,14,44),(0x9e068021d145f663c,14,45),(0x214ab4fa482f4d0f2,14,46),(0x191f7fb19d07607e4,14,49),(0x18779b41f5ea4cf70,14,51),(0xbb2f100d249c3d5ae,14,55),(0x513a8338bba7772e,15,52),(0xb1a1d2de1a9f5ee2,17,43),(0x116b57cb65cc34c88,18,24),(0xd29a55d99f443afe,18,46),(0x61f8a1f4adfc4b6e,20,52),(0x36f1536de115d9d2,21,52),(0xdfceb1f7df3547d2,21,53),(0x3999c3621a950b38a,22,46),(0x1fcce4a34dcc4c066,22,49),(0x14c30dd2736d1327a,22,52),(0x1782cf3cae50628a,23,49),(0x8a6ad1c336b5c29e,23,50),(0x11fcac9d6c631b198,23,52),(0x454270c5907631d4,24,40),(0x4ee6bf48c6b194e84,24,45),(0x2c3056e58e2862698,24,46),(0x3a5339cdc35bec7a8,24,50),(0x149e50d46ba67989e,24,52),(0x12e24902924c222e4,24,54),(0x8d9d94df0179cf5a2,24,55),(0x435a65e2ec188e644,25,35),(0x93d0bcac8b4dcbe,25,40),(0x4da6c8310cadbf4d0,25,49),(0xf2bdd6bb04b1276c,25,52),(0x783ad9e959a55e40,25,54),(0x3494f1e9fab67cb5e,25,55),(0x13b0d8403d713452c,26,52),(0x1fa5e114bac70e46a,27,46),(0x2032cb76086a4036,28,53),(0xfd367fef1009ea4,29,32),(0x211f1892c6cb4bca8,29,44),(0xc7c44da0ed139efe,30,52),(0x310cee0d54d4c2436,31,46),(0x8cdb98bbd9bbbdea,31,50),(0x14ce43b509ee2bfd8,32,45),(0x1b7c1c310e293a1f8,32,52),(0x242249eb1634b403a,32,54),(0x715138ccc89b06e60,32,55),(0x37de95e6c92864cd8,33,49),(0x164d93000d788b462,33,54),(0x37931b85910a1a4bc,35,48),(0x3ebf20462e1c260da,35,53),(0x71423d3db934f7c4,38,45),(0x3a4cd252a7364648,39,45),(0x61841356437b562c,39,46),(0x9580018d90b953b4,40,46),(0x335eb5fb9d4eedb,41,52),(0x74afb87e13eb67011,43,43),(0xe3f2b478e8854e08,43,45),(0xd81a91d4406144d31,43,48),(0x1b4855305f937e0a0,43,54),(0x830b6bee21e43c3e5,45,45),(0x89b2c821c8ef4dede,45,53),(0xf88ff32f8b0d090d,46,46),(0x104a020f129077039,46,51),(0x2d6de5b0f83ca5562,48,48),(0x28c8a1072bb78c916,50,50),(0x321578a9b91fea898,51,51),(0x1ef1c9cc8204e3f53,52,53),(0x382d8bce6fac38e6f,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3402

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3402 : AffineWireTree.Solves t3402 goal := N3402.conclusion
theorem solve3401 : AffineWireTree.Solves t3401 goal := N3401.conclusion
theorem solve3400 : AffineWireTree.Solves t3400 goal := N3400.conclusion
theorem solve3399 : AffineWireTree.Solves t3399 goal := AffineWireTree.combine t3399 l3399 goal solve3400 solve3401
theorem solve3398 : AffineWireTree.Solves t3398 goal := AffineWireTree.combine t3398 l3398 goal solve3399 solve3402
theorem solve3397 : AffineWireTree.Solves t3397 goal := N3397.conclusion
theorem solve3396 : AffineWireTree.Solves t3396 goal := N3396.conclusion
theorem solve3395 : AffineWireTree.Solves t3395 goal := N3395.conclusion
theorem solve3394 : AffineWireTree.Solves t3394 goal := N3394.conclusion
theorem solve3393 : AffineWireTree.Solves t3393 goal := AffineWireTree.combine t3393 l3393 goal solve3394 solve3395
theorem solve3392 : AffineWireTree.Solves t3392 goal := AffineWireTree.combine t3392 l3392 goal solve3393 solve3396
theorem solve3391 : AffineWireTree.Solves t3391 goal := N3391.conclusion
theorem solve3390 : AffineWireTree.Solves t3390 goal := N3390.conclusion
theorem solve3389 : AffineWireTree.Solves t3389 goal := N3389.conclusion
theorem solve3388 : AffineWireTree.Solves t3388 goal := AffineWireTree.combine t3388 l3388 goal solve3389 solve3390
theorem solve3387 : AffineWireTree.Solves t3387 goal := AffineWireTree.combine t3387 l3387 goal solve3388 solve3391
theorem solve3386 : AffineWireTree.Solves t3386 goal := AffineWireTree.combine t3386 l3386 goal solve3387 solve3392
theorem solve3385 : AffineWireTree.Solves t3385 goal := AffineWireTree.combine t3385 l3385 goal solve3386 solve3397
theorem solve3384 : AffineWireTree.Solves t3384 goal := N3384.conclusion
theorem solve3383 : AffineWireTree.Solves t3383 goal := N3383.conclusion
theorem solve3382 : AffineWireTree.Solves t3382 goal := N3382.conclusion
theorem solve3381 : AffineWireTree.Solves t3381 goal := N3381.conclusion
theorem solve3380 : AffineWireTree.Solves t3380 goal := AffineWireTree.combine t3380 l3380 goal solve3381 solve3382
theorem solve3379 : AffineWireTree.Solves t3379 goal := AffineWireTree.combine t3379 l3379 goal solve3380 solve3383
theorem solve3378 : AffineWireTree.Solves t3378 goal := AffineWireTree.combine t3378 l3378 goal solve3379 solve3384
theorem solve3377 : AffineWireTree.Solves t3377 goal := AffineWireTree.combine t3377 l3377 goal solve3378 solve3385
theorem solve3376 : AffineWireTree.Solves t3376 goal := N3376.conclusion
theorem solve3375 : AffineWireTree.Solves t3375 goal := N3375.conclusion
theorem solve3374 : AffineWireTree.Solves t3374 goal := N3374.conclusion
theorem solve3373 : AffineWireTree.Solves t3373 goal := N3373.conclusion
theorem solve3372 : AffineWireTree.Solves t3372 goal := AffineWireTree.combine t3372 l3372 goal solve3373 solve3374
theorem solve3371 : AffineWireTree.Solves t3371 goal := AffineWireTree.combine t3371 l3371 goal solve3372 solve3375
theorem solve3370 : AffineWireTree.Solves t3370 goal := AffineWireTree.combine t3370 l3370 goal solve3371 solve3376
theorem solve3369 : AffineWireTree.Solves t3369 goal := N3369.conclusion
theorem solve3368 : AffineWireTree.Solves t3368 goal := AffineWireTree.combine t3368 l3368 goal solve3369 solve3370
theorem solve3367 : AffineWireTree.Solves t3367 goal := AffineWireTree.combine t3367 l3367 goal solve3368 solve3377
theorem solve3366 : AffineWireTree.Solves t3366 goal := N3366.conclusion
theorem solve3365 : AffineWireTree.Solves t3365 goal := N3365.conclusion
theorem solve3364 : AffineWireTree.Solves t3364 goal := N3364.conclusion
theorem solve3363 : AffineWireTree.Solves t3363 goal := AffineWireTree.combine t3363 l3363 goal solve3364 solve3365
theorem solve3362 : AffineWireTree.Solves t3362 goal := N3362.conclusion
theorem solve3361 : AffineWireTree.Solves t3361 goal := AffineWireTree.combine t3361 l3361 goal solve3362 solve3363
theorem solve3360 : AffineWireTree.Solves t3360 goal := AffineWireTree.combine t3360 l3360 goal solve3361 solve3366
theorem solve3359 : AffineWireTree.Solves t3359 goal := N3359.conclusion
theorem solve3358 : AffineWireTree.Solves t3358 goal := N3358.conclusion
theorem solve3357 : AffineWireTree.Solves t3357 goal := AffineWireTree.combine t3357 l3357 goal solve3358 solve3359
theorem solve3356 : AffineWireTree.Solves t3356 goal := N3356.conclusion
theorem solve3355 : AffineWireTree.Solves t3355 goal := N3355.conclusion
theorem solve3354 : AffineWireTree.Solves t3354 goal := AffineWireTree.combine t3354 l3354 goal solve3355 solve3356
theorem solve3353 : AffineWireTree.Solves t3353 goal := AffineWireTree.combine t3353 l3353 goal solve3354 solve3357
theorem solve3352 : AffineWireTree.Solves t3352 goal := AffineWireTree.combine t3352 l3352 goal solve3353 solve3360
theorem solve3351 : AffineWireTree.Solves t3351 goal := AffineWireTree.combine t3351 l3351 goal solve3352 solve3367
theorem solve3350 : AffineWireTree.Solves t3350 goal := AffineWireTree.combine t3350 l3350 goal solve3351 solve3398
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    have v3350 : Valid t3350 x := by
      refine push_valid 38 t3268 ⟨negLinear l3268, true⟩ x v3268 ?_
      change 0 < evalLinear (negLinear l3268) x
      rw [evalLinear_neg, e3268]
      exact neg_pos.mpr (hneg 7769 (by decide))
    exact solve3350 x (fun j => hw.nonneg _) (weights_mass w hw) v3350
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
