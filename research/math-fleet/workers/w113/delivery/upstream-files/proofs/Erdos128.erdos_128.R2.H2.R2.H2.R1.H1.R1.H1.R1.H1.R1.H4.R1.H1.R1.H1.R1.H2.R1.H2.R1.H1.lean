import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t185 := AffineClosure.negative t5 l5
def l185 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t186 := AffineClosure.positive t185 l185
def l186 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t232 := AffineClosure.negative t186 l186
def l232 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t233 := AffineClosure.positive t232 l232
def l233 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t234 := AffineClosure.positive t233 l233
def l234 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t235 := AffineClosure.positive t234 l234
def l235 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t236 := AffineClosure.positive t235 l235
def l236 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t237 := AffineClosure.positive t236 l236
def l237 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t238 := AffineClosure.positive t237 l237
def l238 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t239 := AffineClosure.positive t238 l238
def l239 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t240 := AffineClosure.positive t239 l239
def t241 := AffineClosure.negative t239 l239
def t242 := AffineClosure.negative t238 l238
def l242 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t243 := AffineClosure.positive t242 l242
def t244 := AffineClosure.negative t242 l242
def t245 := AffineClosure.negative t237 l237
def t246 := AffineClosure.negative t236 l236
def l246 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t247 := AffineClosure.positive t246 l246
def t248 := AffineClosure.negative t246 l246
def t249 := AffineClosure.negative t235 l235
def l249 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t250 := AffineClosure.positive t249 l249
def l250 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t251 := AffineClosure.positive t250 l250
def t252 := AffineClosure.negative t250 l250
def t253 := AffineClosure.negative t249 l249
def l253 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,-1]
def t254 := AffineClosure.positive t253 l253
def t255 := AffineClosure.negative t253 l253
def t256 := AffineClosure.negative t234 l234
def l256 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t257 := AffineClosure.positive t256 l256
def l257 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,-1]
def t258 := AffineClosure.positive t257 l257
def l258 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t259 := AffineClosure.positive t258 l258
def l259 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t260 := AffineClosure.positive t259 l259
def t261 := AffineClosure.negative t259 l259
def l261 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t262 := AffineClosure.positive t261 l261
def l262 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t263 := AffineClosure.positive t262 l262
def t264 := AffineClosure.negative t262 l262
def t265 := AffineClosure.negative t261 l261
def t266 := AffineClosure.negative t258 l258
def l266 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t267 := AffineClosure.positive t266 l266
def l267 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t268 := AffineClosure.positive t267 l267
def l268 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t269 := AffineClosure.positive t268 l268
def t270 := AffineClosure.negative t268 l268
def t271 := AffineClosure.negative t267 l267
def t272 := AffineClosure.negative t266 l266
def t273 := AffineClosure.negative t257 l257
def l273 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t274 := AffineClosure.positive t273 l273
def t275 := AffineClosure.negative t273 l273
def l275 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t276 := AffineClosure.positive t275 l275
def l276 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t277 := AffineClosure.positive t276 l276
def l277 : Linear 13 := ![-1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t278 := AffineClosure.positive t277 l277
def l278 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t279 := AffineClosure.positive t278 l278
def t280 := AffineClosure.negative t278 l278
def t281 := AffineClosure.negative t277 l277
def l281 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t282 := AffineClosure.positive t281 l281
def t283 := AffineClosure.negative t281 l281
def t284 := AffineClosure.negative t276 l276
def t285 := AffineClosure.negative t275 l275
def t286 := AffineClosure.negative t256 l256
def l286 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t287 := AffineClosure.positive t286 l286
def l287 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t288 := AffineClosure.positive t287 l287
def l288 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t289 := AffineClosure.positive t288 l288
def t290 := AffineClosure.negative t288 l288
def l290 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t291 := AffineClosure.positive t290 l290
def t292 := AffineClosure.negative t290 l290
def t293 := AffineClosure.negative t287 l287
def l293 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t294 := AffineClosure.positive t293 l293
def t295 := AffineClosure.negative t293 l293
def l295 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t296 := AffineClosure.positive t295 l295
def t297 := AffineClosure.negative t295 l295
def l297 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t298 := AffineClosure.positive t297 l297
def t299 := AffineClosure.negative t297 l297
def t300 := AffineClosure.negative t286 l286
def t301 := AffineClosure.negative t233 l233
def l301 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t302 := AffineClosure.positive t301 l301
def l302 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t303 := AffineClosure.positive t302 l302
def l303 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t304 := AffineClosure.positive t303 l303
def l304 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t305 := AffineClosure.positive t304 l304
def t306 := AffineClosure.negative t304 l304
def t307 := AffineClosure.negative t303 l303
def t308 := AffineClosure.negative t302 l302
def l308 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t309 := AffineClosure.positive t308 l308
def t310 := AffineClosure.negative t308 l308
def l310 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t311 := AffineClosure.positive t310 l310
def t312 := AffineClosure.negative t310 l310
def l312 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t313 := AffineClosure.positive t312 l312
def t314 := AffineClosure.negative t312 l312
def l314 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,1,-1,-1,1]
def t315 := AffineClosure.positive t314 l314
def t316 := AffineClosure.negative t314 l314
def t317 := AffineClosure.negative t301 l301
def l317 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t318 := AffineClosure.positive t317 l317
def t319 := AffineClosure.negative t317 l317
end W113Vega13.C00

namespace W113Vega13.C00.N240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2e98b,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020130020c04]⟩,⟨2,0x4220f,0x110010000211,[.raw 2 0x35f7ff5 10 0x13a02012c0209020606]⟩,⟨2,0x1a043,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x1cb92,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,64125,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,93565,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,34886,0x1010010201110,[.raw 2 0x1df7f57 10 0x1350201330132013006]⟩,⟨2,0x1da90,0x1020010101110,[.raw 2 0x1ff7757 8 0x135020133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t240.length) := [(12942,0,0),(25818,0,1),(25213,0,2),(25721,0,3),(25717,0,4),(25828,0,5),(25802,0,6),(25688,0,7),(25589,0,8),(25654,0,9),(26125,0,10),(25857,0,11),(25532,0,12),(13023,1,1),(25422,1,2),(25759,1,3),(25815,1,4),(25722,1,5),(25370,1,6),(25384,1,7),(25651,1,8),(25772,1,9),(25601,1,10),(26243,1,11),(26188,1,12),(13423,2,2),(25802,2,3),(25569,2,4),(25429,2,5),(25689,2,6),(25784,2,7),(26099,2,8),(25825,2,9),(24732,2,10),(25289,2,11),(25848,2,12),(12868,3,3),(25691,3,4),(25640,3,5),(25601,3,6),(25627,3,7),(25661,3,8),(25606,3,9),(25795,3,10),(0x19ea40,3,11),(25631,3,12),(0x7c852,3,13),(0x60ad1,3,16),(0x2a2413,3,36),(0x27e00,3,40),(0xb2e4f,3,43),(0x441a8,3,57),(12870,4,4),(25747,4,5),(25683,4,6),(25627,4,7),(25697,4,8),(25723,4,9),(25671,4,10),(25823,4,11),(25741,4,12),(0x210ea,4,25),(12881,5,5),(25744,5,6),(25730,5,7),(25631,5,8),(25684,5,9),(25993,5,10),(25785,5,11),(25646,5,12),(13022,6,6),(26050,6,7),(25707,6,8),(25662,6,9),(25931,6,10),(25235,6,11),(25300,6,12),(0x26178,6,39),(0x484b02,6,53),(0x13d277,6,55),(13024,7,7),(25749,7,8),(25682,7,9),(25901,7,10),(25251,7,11),(25308,7,12),(12864,8,8),(25727,8,9),(25382,8,10),(25460,8,11),(25714,8,12),(12880,9,9),(25509,9,10),(25693,9,11),(25844,9,12),(0x249a0a,9,48),(13465,10,10),(25784,10,11),(25254,10,12),(13191,11,11),(26212,11,12),(13165,12,12),(0x23e888,12,35),(0x69eb0,12,49),(0x13ac2a,12,52),(60177,13,18),(0x1aeab,13,25),(19790,13,29),(0x3815f,13,44),(0x86ea6,13,49),(40380,13,50),(1335,13,52),(3588,14,39),(0x58dcf,18,35),(0x2c114,20,48),(0x248d4,23,25),(1206,23,40),(0x3ff91,23,48),(0x4101e,23,55),(0x3490a,24,25),(2408,24,39),(0x6efb2,24,47),(7314,24,48),(25874,24,53),(50432,25,29),(15097,25,31),(0xb0e5f,25,36),(365,25,40),(2846,25,41),(0x629cf,25,46),(0x61216,25,51),(83945,25,54),(0x3e7e6,25,58),(45835,29,48),(0x3878c,29,51),(59645,29,57),(62585,29,58),(0x2f7ea,31,55),(0x158f58,34,35),(0x60376,34,57),(0x16fe89,35,44),(0x27fd9,35,53),(0x2f4745,36,58),(52577,38,44),(2396,38,47),(12299,39,44),(13423,39,47),(458,39,49),(2405,39,50),(50234,39,54),(59330,40,46),(12891,40,54),(2822,40,56),(39523,40,58),(0x56dfd,44,44),(0xae4c5,44,47),(0x8dbdc,44,48),(0x1865aa,44,49),(44390,46,48),(0x278b0,46,51),(0x2537c8,46,55),(0x1314af,47,49),(0x16405b,48,49),(48002,48,54),(0x14234a,48,57),(0xca016,49,55),(0x183906,50,53),(0x7a751,50,55),(0x25842,52,52),(0x6f4df,53,54),(0x1cd0fa,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(908,![3,31,-15,1,6,1,-27,-28,-7,2,-6,40,32]),(169,![14,-1,-34,3,-1,9,6,4,-9,-6,40,8,-13])]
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
theorem conclusion : AffineWireTree.Solves t240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N240

namespace W113Vega13.C00.N241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,78929,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0x2e65c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,21821,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x29888,0x110210001110,[.raw 2 0x35f7f57 10 0x13702013a0133013206]⟩,⟨2,1462,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,60314,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013602]⟩,⟨2,0x288ad,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,23250,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,9224,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,44505,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013802]⟩,⟨2,0x21be9,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013a02]⟩,⟨2,19667,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350133013206]⟩,⟨2,17414,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,58971,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350133013206013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t241.length) := [(14674,0,0),(29579,0,1),(28704,0,2),(27584,0,3),(27574,0,4),(27637,0,5),(27922,0,6),(29542,0,7),(27505,0,8),(29061,0,9),(29189,0,10),(28255,0,11),(28671,0,12),(0x40038,0,51),(15052,1,1),(28503,1,2),(27547,1,3),(27421,1,4),(27569,1,5),(27627,1,6),(30001,1,7),(27195,1,8),(29370,1,9),(29788,1,10),(27794,1,11),(28370,1,12),(14378,2,2),(28319,2,3),(27952,2,4),(28408,2,5),(28394,2,6),(28892,2,7),(28277,2,8),(28736,2,9),(28665,2,10),(28081,2,11),(28349,2,12),(14903,3,3),(29060,3,4),(29424,3,5),(28860,3,6),(27676,3,7),(29113,3,8),(27936,3,9),(27885,3,10),(0x4ca7e7,3,11),(28359,3,12),(0x32bb9,3,13),(9271,3,38),(0x2f465,3,40),(0x301329,3,47),(14602,4,4),(29371,4,5),(29020,4,6),(27546,4,7),(29652,4,8),(28034,4,9),(28099,4,10),(28187,4,11),(27661,4,12),(14507,5,5),(28901,5,6),(27303,5,7),(29041,5,8),(27663,5,9),(27416,5,10),(29211,5,11),(28945,5,12),(14423,6,6),(27746,6,7),(29095,6,8),(28049,6,9),(27863,6,10),(28717,6,11),(28419,6,12),(14833,7,7),(26978,7,8),(29052,7,9),(29137,7,10),(28651,7,11),(29249,7,12),(14726,8,8),(27532,8,9),(27224,8,10),(29395,8,11),(28820,8,12),(14362,9,9),(28696,9,10),(28860,9,11),(29163,9,12),(14424,10,10),(29072,10,11),(29394,10,12),(13523,11,11),(26794,11,12),(0x9659b,11,44),(0x2219fd,11,49),(0xe8cd5,11,52),(13519,12,12),(0xb39b9,12,43),(0x3e007,12,49),(0x4528a,12,57),(82494,14,57),(0xdca17,18,35),(43366,18,46),(96913,18,47),(0x4929a,18,52),(0x1b51a,24,34),(0x8be81,24,36),(41268,24,45),(0x46afa,24,57),(0x88a01,25,35),(0x85b1a,25,51),(0x23960,25,53),(0x19d9de,25,55),(0x86369,29,35),(3955,29,43),(0x2d9b2,29,55),(0x16b018,34,35),(44654,34,38),(39564,34,52),(0x1257c4,35,36),(0x12ac4c,35,47),(0xd5fd5,35,50),(0x284fb9,35,54),(0x11c3aa,35,58),(0x14e144,36,46),(0x24925d,36,52),(0x39156,36,56),(1564,38,49),(25753,39,46),(154,39,48),(9877,39,49),(24526,39,57),(0x5038d,43,44),(0x3f0bb,43,47),(79605,43,51),(4880,43,52),(0x8193d,43,55),(0x79bdd,44,47),(95342,44,51),(58866,45,45),(0x33acb,45,46),(0x78390,45,53),(0x13d8a3,45,55),(0xdeb75,46,55),(0x2d85e,47,49),(0x3766a,47,52),(0x21bf8,47,56),(85985,48,48),(0x2cbf7,50,51),(0x5cb67,50,53),(0xc1be7,51,51),(0x5a954,51,52),(0x7c7fe,53,54),(0x126083,53,56),(0x59c0a,54,57),(0x2c4ae,55,55),(0x32f5e,55,56),(0x700a4,55,57),(0x37357,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(760,![1,10,7,2,13,-17,-3,-12,-17,-14,-20,40,40]),(379,![9,11,10,-2,27,-8,11,36,-7,-40,-30,-18,-19]),(729,![7,-32,40,-6,-31,1,10,9,2,4,-21,-4,11]),(1012,![29,40,8,-26,-29,-28,-19,37,-35,21,26,-6,8]),(0x3e60c,![2,-2,-3,-3,3,2,1,0,-2,3,-3,-4,4]),(3600,![4,-6,-4,-40,5,-13,5,-7,15,0,-1,13,-12])]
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
theorem conclusion : AffineWireTree.Solves t241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N241

namespace W113Vega13.C00.N243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x195e7b6d333496b10,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350133013206]⟩,⟨2,0x53b318475c9e0818,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013602]⟩,⟨2,0x73e80e6dcf4c6d2c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x151e8de3dc19c96b4,0x110101020001,[.raw 2 0x35ddffd 10 0x13302013a0209020106]⟩,⟨2,0x3ab2ce9251728a29a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013902]⟩,⟨2,0x77737a13ab51b450,0x110101020110,[.raw 2 0x35ddfd7 19 0x1e3a0f3805310f2f01270421121d1e0f013902]⟩,⟨2,0x179fe05dfdf748c8,0x1001010121110,[.raw 2 0x1f77757 10 0x13a0209020106013302]⟩,⟨2,0x2af2bf8cf11656a08,0x1020010101110,[.raw 2 0x1ff7757 8 0x135020133020904]⟩,⟨2,0x125696c35a22f09a0,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x128ecc81b4bdf8eb8,0x1000110121100,[.raw 2 0x1fd775f 21 0x1e3a0537052f192c01290a1f0a1802173c11013402]⟩,⟨2,0x53f559df35671196,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0x17d83c46bda40ba32,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390201330132013106]⟩,⟨2,0x15f2f9abf37b814f2,0x1010010201110,[.raw 2 0x1df7f57 10 0x1350201330132013006]⟩,⟨2,0x1f49277f442a4d0f2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0xe86e530c21bd7da,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t243.length) := [(0x119988b71b68ac3384,11,18),(0x529657eb296ee5970,11,25),(0x1414b8a2fbe75c9ec,12,14),(0x1e9c108d1d51210f86,12,52),(0x9884d5d6419555e74,13,49),(0x22738384e57c5dbd8,13,55),(0x1f695182ed3e24ab0,14,18),(0x5e11debdf7596bc0,14,19),(0x2c2b1f2a6c9e34cd0,14,25),(0x3ecef240959c74dc,14,36),(0x4417970fda200df64,14,49),(0x555e1d0a953688c10,14,50),(0x650983af55c2e24a0,14,55),(0x66336ac9ce0d25338,16,49),(0xb994d564b561ff65a,16,58),(0x48f88667af6e92b88,17,55),(0x4414188c670daf2,18,56),(0xaaf1619ed85c2bce2,18,58),(0x18f7f816c4a62cc74,19,49),(0x8a50fe4975757144,19,55),(0x5d4f6cc4de314f3a6,19,58),(0x1ed3d6f86f5f618b0,20,35),(0xcea15ae9c2e30c8e,20,47),(0x4a96aad952af2e146,22,45),(0xc341aff71b2f2606,22,54),(0xfbe880ced6f5cb4c,23,35),(0x4ce4b24832d8c892,23,39),(0x3bbc8c6762d08682,23,43),(0x2e5ff248fa685914c,23,48),(0x7fe7c3b95366e6750,23,51),(0x44916c8b55459f82c,24,45),(0x44e8c52f108f9227c,24,47),(0x4ba295945171df66,25,39),(0xf815a05b6d39ec62,25,47),(0x8391c0473e1ead6dc,26,47),(0x188ea1558a73c36b8,27,47),(0x1a5a4de6e9d4b2a0,29,29),(0x1f34ac631de5979a8,29,43),(0x36b1041e8bd7f1b9a,29,47),(0x38ceebe003cc3a6bc,29,51),(0x750da0fe06ecdbb4,29,55),(0xcbbe6821c5580b18,30,47),(0xf91cfa1ed8a9bdc,31,39),(0x2ab55b06e65cf5d64,31,47),(0x80b98479f80b4fc4,31,51),(0x13d64f46c8b2ff4a6,32,55),(0x17872ec6b86d973ec,33,55),(0xa97c4a2b6a19d572c,34,54),(0x671dacc4698daffe,35,40),(0x128402026aa6f0f11c,35,44),(0xe8003dd0ca39ed936,35,54),(0xbee9f2123f97502b0,35,57),(0x37f270f17f04cd72,36,38),(0x37902f6dc87555044,36,48),(0xd4da9aa59d46921de,36,58),(0x79fbeda13d19745,39,39),(0x759df0795df8403a,39,45),(0x8c8bd8aa942fa3b1,39,46),(0x9514f4bbd989f9ac,39,50),(0x29fe4bef984b67d0,40,45),(0x8d3ed6f3897b445e8,44,58),(0x709163d61b3b34011,45,45),(0x68441a6d347a8062d,45,46),(0x71577119b0bcaad0a,45,48),(0xf4e11ee42bbfdd25b,45,57),(0x6b00e9ce50fc7203,46,47),(0xa82304a03fb5348f9,47,49),(0xafa45d325f48adbca,48,48),(0x549f1aa6f565162f,48,51),(0x94ca4250b43929beb,49,49),(0x96169f6db4d991aa8,49,51),(0xe5e4a15c1c7cc772,52,55),(0x6e1236c11be4e342c,53,53),(0x6462ffb797a64e586,54,57),(0x124227d525594c794c,55,56),(0xc719cf679950a825d,57,57),(0x115362ca9701237b8c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N243

namespace W113Vega13.C00.N244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21ee3,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013902]⟩,⟨2,0x200f6,0x110210001110,[.raw 2 0x35f7f57 12 0x13702013a0139012f020608]⟩,⟨2,0x304a1,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,7172,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,37030,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,54751,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,88800,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x1d61d,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013602]⟩,⟨2,33624,0x110011000211,[.raw 2 0x35f5ff5 8 0x13802012c020904]⟩,⟨2,38121,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013002]⟩,⟨2,14567,0x1021010101110,[.raw 2 0x1f77757 8 0x135020904013302]⟩,⟨2,25015,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350133013206013002]⟩,⟨2,39417,0x1020010101110,[.raw 2 0x1ff7757 8 0x135020133020904]⟩,⟨2,63750,0x111011000211,[.raw 2 0x3575ff5 8 0x138020904012c02]⟩,⟨2,9314,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t244.length) := [(17225,0,0),(34503,0,1),(34160,0,2),(34359,0,3),(34070,0,4),(33898,0,5),(34544,0,6),(34260,0,7),(34251,0,8),(34190,0,9),(34604,0,10),(34441,0,11),(34089,0,12),(17325,1,1),(34165,1,2),(34394,1,3),(33895,1,4),(33663,1,5),(34753,1,6),(34233,1,7),(34308,1,8),(34153,1,9),(34807,1,10),(34586,1,11),(33950,1,12),(0x18ad04,1,35),(17164,2,2),(34189,2,3),(34392,2,4),(34424,2,5),(34114,2,6),(34292,2,7),(34223,2,8),(34292,2,9),(34118,2,10),(34170,2,11),(34349,2,12),(17150,3,3),(34145,3,4),(34052,3,5),(34473,3,6),(34237,3,7),(34261,3,8),(34225,3,9),(34427,3,10),(0x1589db,3,11),(34168,3,12),(0x47c1b,3,35),(86246,3,40),(0x2fd9d5,3,43),(0xb41fa,3,47),(0x7251e,3,51),(0x255c2b,3,55),(17300,4,4),(34818,4,5),(33760,4,6),(34316,4,7),(34221,4,8),(34362,4,9),(33734,4,10),(33985,4,11),(34553,4,12),(17617,5,5),(33388,5,6),(34352,5,7),(34179,5,8),(34448,5,9),(33382,5,10),(33761,5,11),(34722,5,12),(17551,6,6),(34174,6,7),(34369,6,8),(34112,6,9),(35062,6,10),(34729,6,11),(33849,6,12),(17129,7,7),(34225,7,8),(34258,7,9),(34170,7,10),(34203,7,11),(34297,7,12),(19579,7,49),(17148,8,8),(34245,8,9),(34337,8,10),(34303,8,11),(34253,8,12),(17137,9,9),(34098,9,10),(34187,9,11),(34347,9,12),(17531,10,10),(34678,10,11),(33825,10,12),(17265,11,11),(34046,11,12),(0x194a7,11,25),(0x4a8bc,11,43),(0x407379,11,49),(0xf4189,11,52),(17252,12,12),(0x3fa261,12,35),(0x2b0a9,24,47),(69016,24,53),(0x4b26a,25,35),(0xbc4d3,25,51),(0x28e0e,25,52),(0x11da76,25,55),(27819,29,51),(5544,32,47),(0x22595c,35,44),(0x831e2,35,50),(0xb805d,35,54),(71226,35,55),(0x229582,35,57),(0xf2be6,35,58),(83894,36,38),(0x39c64,36,43),(78665,36,46),(0x194110,36,52),(2397,38,44),(8625,38,47),(13092,38,55),(37803,38,57),(29283,38,58),(18822,39,46),(9618,39,48),(34020,39,49),(10667,39,57),(12348,40,49),(79669,43,43),(88037,43,48),(0x183b76,43,51),(0x9856f,43,55),(0xd7386,44,47),(0x5ec64,45,45),(0x50a48,45,46),(0x74cbf,45,47),(0x1ccbe,45,54),(0xd6542,45,57),(3383,45,58),(0x78f2a,46,53),(0xa6637,46,55),(0xd4558,46,58),(0x1b6c41,47,49),(0x5b716,47,53),(0xcb64a,47,56),(0x2e5da,48,48),(0x1ba66,48,51),(0x187ee,49,55),(0x84dab,49,56),(0xc4e4a,51,51),(0x8f4e4,51,55),(0xbbfde,51,57),(0x1d3ca,52,57),(75573,53,53),(0x4b4e4,53,54),(0x224801,53,56),(0x8d253,53,57),(0x10a480,55,55),(0x184d81,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75313,![1,1,1,1,2,-2,-1,-1,-2,-1,-2,4,4]),(7375,![3,-4,2,1,-3,0,-1,-3,0,3,2,0,2]),(3416,![14,23,-8,9,-23,-40,38,-4,4,-7,37,21,-19])]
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
theorem conclusion : AffineWireTree.Solves t244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N244

namespace W113Vega13.C00.N245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xffe80e218948,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x1f1e9a2fb3878,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x95241dbdab9e,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,0x1503e2a4ac662,0x1001200111000,[.raw 2 0x1f7f57f 19 0x1380205330532052f041f021e021b020d0f0f]⟩,⟨2,0x122316357e17c,0x110210001110,[.raw 2 0x35f7f57 12 0x13702013801330132020608]⟩,⟨2,0x17e3c00075590,0x110201001110,[.raw 2 0x35fdf57 27 0x13102193805330a320f2f282d0a250a22061d12190418020d2d17]⟩,⟨2,0x4c890832104c,0x110210000111,[.raw 2 0x35f7fd5 12 0x13701330132060138020604]⟩,⟨2,0x108c963ccb19c,0x1001210110001,[.raw 2 0x1f775fd 27 0x193805330a320f2f282d0a250a22061d12190418020d2d17013102]⟩,⟨2,0x126ce8af117f6,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013602]⟩,⟨2,0x791d10fb9d52,0x110211000111,[.raw 2 0x35f5fd5 19 0x5330532052f041f021e021b020d0f0f013802]⟩,⟨2,0x259a31b436de,0x120101010001,[.raw 2 0x37dddfd 29 0x13302053805370f360f350f34052e0127142302190618041614032d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t245.length) := [(0x345209a7b158dc,3,11),(0xe388ee85c5d74,3,13),(0x2398c15e16af4,3,43),(0x685d4bffef072,3,47),(0x31df75303dab88,3,56),(0xf3ebeb348bd8,11,13),(0x863ce8f70c3c,11,14),(0x191959fc8a7c4,13,13),(0x67e878c265898,13,35),(0x5780692fdf3de,13,43),(0xc478da025e0,13,45),(0x7ce9b85795e8,14,14),(0x1ce44a9d19f26,14,47),(0x5a6301f09de40,14,56),(0x85559fb1603c,16,51),(0x7317463fe78a,16,52),(0x712342572264,18,35),(0x37354793137ee,19,52),(0xe8324d855e3b0,20,35),(0x93971da506ac,20,51),(0x195decaa5eafc,22,35),(0x6eff5452492e,22,51),(0xccd7ea3d30e4,22,54),(0x4cfa6f50b7988,23,35),(0x52b3e54e15e52,23,51),(0x111d6bd56f0a4,24,25),(0x4c50c38cde700,24,34),(0x4304e2b3f00a4,24,36),(0x2bbda9140650,24,42),(0x434101a7f36ec,24,45),(0x23332a0076568,24,50),(0x100c08c98ea7ea,24,56),(0x1261f31011048,25,25),(0xe79a82c47818,25,27),(0x3fe37841780c,25,30),(0x56558d303acc,25,32),(0x463b70eb4c9cc,25,46),(0x8cbf97e6ac268,25,55),(0x6059e2c228e88,26,35),(0x5f4819b3a3eac,26,45),(0x22cb837c25164,26,51),(0x1a459d43d4446,27,46),(0x497528b908020,28,51),(0x32745ebe4d8a0,29,49),(0xf1e917b47bfa,30,46),(0x500ece4b8cfa,31,51),(0x7fc9a6ce09c18,31,55),(0x2f3d0d7beb010,32,55),(0x568238c1bce1c,32,56),(0xb279a86b5f77c,33,35),(0x3fd1d708d386,33,43),(0x9607ab07560e,33,51),(0x51608fa9b4a06,34,52),(0xd483c3821f8da,35,44),(0x521823a1115d8,35,54),(0xa8cf00ab1ebda,35,56),(0x2eef981fd724,39,46),(0x957c8cc9042,40,45),(0x1a1838e11dfa,40,51),(0x2cb3dd42ce9,41,51),(0x20ec2cdc1170,42,46),(0x4eacc53471724,43,43),(0x7c6d441e7ee7c,43,44),(0xb1f8b01b59d87,43,49),(0xd2657bcd1644b,44,44),(0x3a98684eb1083,45,45),(0x3729aca3ec29c,45,46),(0x2c5ab9e53e717,45,56),(0xd2e89f41db2d,46,46),(0x35a657f1737e7,46,51),(0xa3f752c1099de,46,55),(0x8988bf5f485e5,47,49),(0xc069d8d31a172,47,52),(0xac041c16d0461,49,55),(0x9c39b46467536,52,55),(0xf695a03bc9087,52,56),(0x34161a5860d58,53,54),(0x365e3671db1a0,54,54),(0x41e85f18e2ed1,54,56),(0x63b59f192189b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N245

namespace W113Vega13.C00.N247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1fe99,0x1000110121100,[.raw 2 0x1fd775f 8 0x138020c04013402]⟩,⟨2,90591,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x243a2,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013702]⟩,⟨2,92022,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,81839,0x110102001110,[.raw 2 0x35dff57 8 0x131020137020704]⟩,⟨2,94781,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013602]⟩,⟨2,0x31b07,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201360135013006]⟩,⟨2,32511,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350133013206]⟩,⟨2,4511,0x1001012110001,[.raw 2 0x1f775fd 8 0x137020704013102]⟩,⟨2,78671,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013002]⟩,⟨2,42448,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t247.length) := [(978,0,0),(1503,0,1),(2447,0,2),(3235,0,3),(2798,0,4),(2794,0,5),(2057,0,6),(2527,0,7),(2583,0,8),(2729,0,9),(1606,0,10),(3139,0,11),(2261,0,12),(1014,1,1),(2434,1,2),(2980,1,3),(2079,1,4),(1383,1,5),(4558,1,6),(1596,1,7),(3734,1,8),(2040,1,9),(1697,1,10),(3122,1,11),(3052,1,12),(0xd3e84,1,51),(1031,2,2),(1496,2,3),(2809,2,4),(2416,2,5),(1592,2,6),(2326,2,7),(2609,2,8),(2104,2,9),(2867,2,10),(3478,2,11),(1202,2,12),(1277,3,3),(1252,3,4),(3024,3,5),(2102,3,6),(3958,3,7),(1497,3,8),(2272,3,9),(3591,3,10),(0x42f684,3,11),(2544,3,12),(0x1f83f,3,14),(0x52e8d7,3,35),(19686,3,38),(23298,3,39),(0x26136a,3,45),(0x19fae9,3,48),(0x1bc162,3,51),(0xd1382,3,55),(0x4e82a,3,56),(717,4,4),(3568,4,5),(445,4,6),(2725,4,7),(2357,4,8),(3151,4,9),(3266,4,10),(1331,4,11),(1271,4,12),(1090,5,5),(2577,5,6),(2350,5,7),(2712,5,8),(1429,5,9),(1134,5,10),(1843,5,11),(3054,5,12),(1419,6,6),(2962,6,7),(664,6,8),(4044,6,9),(4427,6,10),(2112,6,11),(2350,6,12),(1611,7,7),(2403,7,8),(1494,7,9),(1235,7,10),(1496,7,11),(3770,7,12),(514,8,8),(2860,8,9),(3461,8,10),(2822,8,11),(1237,8,12),(854,9,9),(1515,9,10),(1704,9,11),(3540,9,12),(318,10,10),(3183,10,11),(3563,10,12),(287,11,11),(2366,11,12),(0x4a059,11,43),(1221,12,12),(0x9486c,12,43),(0x25c34,13,45),(92081,13,49),(57578,14,34),(34121,15,49),(0xa0242,16,49),(0x315cd,18,43),(0x49628,24,35),(0x1cf81,24,43),(34346,24,45),(0x26fe1,24,49),(84055,25,47),(0x46d3f,29,35),(0x2cc8c,29,45),(5130,29,48),(0x5c71b,29,49),(6872,29,51),(81643,31,47),(221,31,51),(0x274c4,34,49),(0xd5cd8,34,56),(0x51a752,35,36),(29259,35,39),(0x2e6c1f,35,54),(0x1dfd2,36,38),(0x89141,36,43),(0x77eae,36,45),(0x3cd232,36,52),(0x18e6ba,36,56),(4139,38,50),(30310,39,49),(6234,39,52),(51141,39,54),(19859,39,55),(37041,39,56),(0x5d9f7,43,44),(9255,43,47),(0xe6461,43,49),(0x929b6,44,45),(0x2b2cc,44,56),(51241,45,45),(0xb1389,45,49),(0x3608c,45,51),(0xfe74b,45,53),(0xdeec4,45,54),(0x4330c,45,56),(0x1b5b4,46,50),(0x26f7b,47,50),(0x2c0b2,48,48),(0x24c88,48,51),(23980,49,53),(0x54b9e,49,54),(55295,49,56),(0x10c415,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24,![9,16,20,2,21,-26,0,1,-17,-29,-37,40,35]),(21822,![0,1,-2,1,4,-2,0,0,-1,-4,0,3,3]),(557,![10,-9,39,-4,-2,-20,11,-22,21,-36,-23,-40,37]),(396,![37,28,-11,-37,6,-1,-24,9,-21,-25,28,-40,-19]),(506,![6,-7,-13,40,-8,16,-1,38,-18,-1,-4,-29,21]),(1845,![15,-40,-13,-10,31,15,-17,1,13,2,-22,-5,-10]),(52827,![0,1,-2,0,2,0,0,2,-2,-2,0,4,0]),(1054,![9,-5,-14,-8,25,-9,9,-40,12,12,-3,13,-18]),(95,![13,-9,28,-4,22,0,-40,-2,9,-38,-12,-5,-16]),(54172,![1,1,1,0,2,-2,-1,-2,-1,0,-1,4,1]),(12,![14,21,-39,1,15,2,4,6,-10,-2,21,7,-40]),(196,![8,-40,-23,-5,34,-10,28,-14,40,-19,-26,7,-4]),(275,![2,1,-12,-22,-40,20,-8,13,6,25,36,-25,-16]),(899,![10,39,-40,-5,24,-6,-4,-6,-26,2,31,39,-27])]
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
theorem conclusion : AffineWireTree.Solves t247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N247

namespace W113Vega13.C00.N248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x219dc433f2074,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x2b6fb703e07fe0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x50bc043dd1d1c2,0x110102001110,[.raw 2 0x35dff57 8 0x131020137020704]⟩,⟨2,0x717c73cf26bafc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x1bbcdc31724b5c,0x1001012110001,[.raw 2 0x1f775fd 8 0x137020704013102]⟩,⟨2,0x2e54af887c85ac,0x1001010110201,[.raw 2 0x1f775fd 23 0x5370a360533052d0a2b0a2304190418020e0f13013102]⟩,⟨2,0x18e3c8f8baa032,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x18ad44f37579f4,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013702]⟩,⟨2,0xee2a747d19efa,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013702]⟩,⟨2,0x6ab44f9cf31ac8,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201360135013006]⟩,⟨2,0xae7795bca5456,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x3345fff6d0704,0x2111011000011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0x12119c889ff5d6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t248.length) := [(0x78595bf6599cbf8,1,35),(0x3cdf05c0dc79f4,3,3),(0x1ae59ea8e0993a4,3,13),(0xf2e6c8bc703348,3,24),(0xe0ddba2fa2528,3,38),(0x34356a9f320ca80,3,43),(0x453d038ffef7c60,3,45),(0x11d7da81ce557f8,3,51),(0x43e4a9ab9f2ab8,3,52),(0x3e08a4fbb0e547e,3,55),(0x3f2040f90985924,3,56),(0x291d8b1ce1e40,13,13),(0x5b47bd5e09a31c,13,25),(0xa6f03733c013c0,13,36),(0x1cc0b41ddde1a,13,40),(0x116eb7c3cef8fc4,13,43),(0xf570e6a19bae26,13,56),(0xadec848ade4a0,14,25),(0xd3c682b3078368,14,34),(0x1114249fb1fcc20,14,36),(0xe1a2f2226d4cac,14,45),(0x281cc5cfaa30,14,50),(0x10595b9b70c2062,14,56),(0xfbc178c38e3a4c,16,35),(0x7239ee21712256,18,43),(0x6e5db919d3ccc,20,35),(0xec0320e7cc4c58,24,34),(0x28e15e41515c030,24,36),(0x1692b9ec4d9726,24,39),(0x1b0695a0843475c,24,45),(0xd6202baaf92b0e,24,48),(0x98d296a3fd90f8,24,50),(0xf6d1674b9e7282,24,55),(0xa9ffbd2eb676a6,24,56),(0x2aa8fa46190adac,25,35),(0xbe47bc8a5fb2a,25,38),(0x26addef389262c,25,56),(0x2bb48b67a584ee,26,45),(0x6f351dc99fa462,26,56),(0x33034c46a7a3a0,29,35),(0x3d5862c927c650,29,43),(0x51118da44f43d8,29,51),(0x68812f9fa93cac,31,43),(0xa9ef84a7b3b8,31,56),(0xc0db2006afecdc,32,34),(0xc281eb2dd600f8,32,36),(0xbd700f391ec460,32,56),(0x2cd64fbe7d5da82,34,52),(0xa3bb22d59bf652,34,55),(0x5769ca0aa849870,35,36),(0x6123317ced52f6,35,39),(0x57bd5b4c671a972,35,45),(0x47249cf31cccaa2,35,56),(0x7fbfb67dcf0a58,36,43),(0x124c98e91ec900a,36,51),(0x1c759e72f63640e,36,52),(0x863f9bb295649,38,45),(0x8e307c345cbd,39,45),(0x2b1f125a06a075,39,49),(0x924522314780d,39,54),(0x146ce5e83636e9,40,51),(0xd22d9add604ec9,43,43),(0x12ed2d22d8e1b18,43,44),(0x300016655b4c98,43,45),(0x596ab7344553e4,43,51),(0x8425be0b4ed432,45,45),(0x26a418ea04c343e,45,49),(0x7913eadc0d3ae6,45,52),(0x2f1ec1f73b6c001,45,53),(0x10de249852ba3ad,46,48),(0xbfe1b0bd71ce82,47,47),(0x10329b54bdffb5f,47,49),(0x666479197b9069,48,51),(0x23cb42da3fe385,48,52),(0x228d7ddbf3121a4,49,49),(0xe7c6c2f248891f,49,56),(0x125e6a8f9f6a7c,50,54),(0x9d922f984f3826,52,56)]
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
theorem conclusion : AffineWireTree.Solves t248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N248

namespace W113Vega13.C00.N251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1cd79,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x30e8d,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x19463,0x110101020001,[.raw 2 0x35ddffd 8 0x133020138020104]⟩,⟨2,0x25dc1,0x100101211000,[.raw 2 0x37ddd7f 17 0x13602052f0a22021b04160215020d0f0d]⟩,⟨2,0x28124,0x1000110121100,[.raw 2 0x1fd775f 23 0x5360535052f052d052c021f02190418020d0f13013402]⟩,⟨2,0x2a022,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201380133013206]⟩,⟨2,302,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350133013206]⟩,⟨2,86434,0x1010010201110,[.raw 2 0x1df7f57 10 0x1350201330132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t251.length) := [(10260,0,0),(20392,0,1),(19385,0,2),(20660,0,3),(20368,0,4),(20527,0,5),(20654,0,6),(21112,0,7),(20064,0,8),(20436,0,9),(21387,0,10),(19980,0,11),(20248,0,12),(10161,1,1),(19629,1,2),(20401,1,3),(20475,1,4),(20392,1,5),(20784,1,6),(20968,1,7),(20482,1,8),(20558,1,9),(20963,1,10),(20208,1,11),(20005,1,12),(9792,2,2),(20933,2,3),(20923,2,4),(20342,2,5),(20779,2,6),(20307,2,7),(21382,2,8),(20437,2,9),(20940,2,10),(20117,2,11),(20054,2,12),(10028,3,3),(19703,3,4),(21106,3,5),(20428,3,6),(19336,3,7),(20861,3,8),(20477,3,9),(20489,3,10),(0x39eb4,3,11),(20036,3,12),(0x34444,3,14),(0xdb398,3,34),(0x353a7,3,37),(0x2bf83,3,55),(9623,4,4),(21203,4,5),(20220,4,6),(20792,4,7),(21134,4,8),(21331,4,9),(20319,4,10),(19412,4,11),(19916,4,12),(10024,5,5),(20343,5,6),(19757,5,7),(19721,5,8),(19628,5,9),(20508,5,10),(21111,5,11),(21065,5,12),(10032,6,6),(21116,6,7),(19748,6,8),(20550,6,9),(20197,6,10),(20346,6,11),(20936,6,12),(0x1911d8,6,55),(10149,7,7),(20729,7,8),(20330,7,9),(19725,7,10),(21476,7,11),(19479,7,12),(10021,8,8),(20217,8,9),(19228,8,10),(20974,8,11),(21574,8,12),(9986,9,9),(19849,9,10),(21328,9,11),(20624,9,12),(10210,10,10),(21017,10,11),(20974,10,12),(9516,11,11),(20018,11,12),(0x283b4,11,49),(9685,12,12),(15110,12,14),(0x69e1c,12,27),(0x2adf8a,12,35),(0x2d513,12,52),(86987,14,18),(83361,14,23),(98243,14,25),(0x946ad,14,36),(0x623fa,14,54),(31671,14,55),(51398,17,45),(5792,17,54),(26817,18,27),(0x478e0,18,35),(81810,18,45),(66225,18,51),(0x62e90,18,52),(0x1b1b8,18,54),(0xa9cdc,18,56),(0x527bf,19,54),(0x36dc5,22,45),(26888,23,47),(0x2f0f7,23,54),(2452,24,39),(0x63bd2,24,45),(0x97236,24,47),(0xa05b4,24,54),(2780,25,39),(0x6a57f,25,47),(0x21f60,25,54),(0x74780,25,55),(65774,27,36),(6604,27,39),(30777,27,54),(0x19c8d,29,47),(0x342bd,29,49),(14738,31,45),(0x44495,31,47),(0x6e1b9,31,54),(0x22186,32,45),(78472,33,45),(0x485088,35,36),(0x35ab8,35,50),(0x758e1,35,55),(0x19cbcc,36,51),(0x1357ac,36,52),(0x2619e8,36,56),(0x1de0c,37,49),(68827,39,49),(13481,39,55),(15662,39,56),(14102,40,45),(20056,40,56),(0xa323d,44,45),(0x1f799,44,47),(87636,45,45),(0x99cc6,45,49),(0x114872,45,55),(0x764bc,46,50),(0x2231a,47,47),(0x1acb1a,47,49),(0x556da,47,50),(0x6320d,47,54),(0x54f7d,49,51),(0xa5042,50,56),(0x379b6,51,54),(60154,53,55),(0x9cbd1,54,54),(0x85ef6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25154,![1,1,2,1,3,-3,-1,-1,-3,-3,-3,4,3]),(484,![12,12,16,13,33,-28,-9,-9,-34,-26,-25,40,31]),(441,![20,0,-8,19,-15,25,-2,-34,-31,-19,40,-7,10]),(75252,![2,-1,-1,0,2,1,-4,-1,-1,3,0,0,-2]),(9,![32,18,34,-39,-24,13,5,-40,10,2,-24,18,-22]),(421,![35,28,-28,-23,-5,-11,18,40,-30,3,13,9,-18]),(2745,![6,14,40,1,-32,15,-36,34,-27,19,-13,-29,32])]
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
theorem conclusion : AffineWireTree.Solves t251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N251

namespace W113Vega13.C00.N252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfe763ed12da19c,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x118ee246f11db4a,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x10541837b6fbf26,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x37eb19c738316,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f02090401380207020306]⟩,⟨2,0xd8b87a6366edbe,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040138020704]⟩,⟨2,0x153afd432108f8c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x16fb83d2ed02020,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013802090207020308]⟩,⟨2,0x2b1f8d22d32696c,0x100101211000,[.raw 2 0x37ddd7f 17 0x13602052f0a22021b04160215020d0f0d]⟩,⟨2,0x37f122fb2d6792,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0xd1ef66421425de,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x50a6a75c9ad5d0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x62f11d8bc865c0,0x1000110121100,[.raw 2 0x1fd775f 23 0x5360535052f052d052c021f02190418020d0f13013402]⟩,⟨2,0x423bae3db8515a,0x111001020011,[.raw 2 0x357dff5 23 0x1340205360535052f052d052c021f02190418020d0f13]⟩,⟨2,0x270523a72c5fa0,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52f0a22021b04160215020d0f0d013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t252.length) := [(0xcd023aec41aaaa4,3,13),(0x23d6f6296fb1bdc,3,15),(0x19ca2c4ba67ed90,3,26),(0x4c1f87107cf206,3,41),(0x31259e5a2df30670,3,43),(0x4b185c0264e2092,3,52),(0xb87d2b8bf2b4a2,6,39),(0x2fe580407eb38e0,6,56),(0xf7da25a253c3bc,7,39),(0xe801553b90012f6,7,56),(0x118ea3243bdf2bc,13,13),(0x70e84f63eef488,13,14),(0x1668d45afb07360,13,26),(0x24a2836ff4207d4,13,44),(0x1323b23ee27d00a,13,45),(0xe37b73e831acb9c,13,54),(0x1cacde62f77482c,14,14),(0x5b4ea5ce3846f18,14,44),(0x82093c482ae6afc,14,47),(0x21843c8377f9df8,14,51),(0x1203bf5c2bbb8b2,14,54),(0xb477de3a5470be,15,45),(0x681ee4bb74fe10,16,35),(0x3fab47a31b22cf4,17,54),(0x36a559f8fb95af4,18,52),(0x178bcd9178144cc,20,35),(0x3de4e7570264358,22,35),(0x309bf45ad446a92,22,52),(0x33ddf22482bb292,22,53),(0x27c86b39795bcd0,23,35),(0xbdf8dc44b7a4e4,24,27),(0x17eeb92732a2d3c,24,35),(0x1f71ca04e8ebf0,24,38),(0xfdcaa30957a64,24,39),(0x19dafc6d605298,24,40),(0x7faea555316f5a4,24,46),(0x27f3c9e567397a6,24,48),(0x450ef6198c57964,24,51),(0x1e7ae8109e010d8,24,52),(0x1f679023a1a0150,25,25),(0x10608ad93199948,25,27),(0xe609f42a2306b8,25,29),(0x2127aac99d9c87e,25,43),(0x68ba73a9a806e08,25,51),(0x28073c801770aa,25,52),(0x17ffd37cd13532,25,54),(0x38a2bb731bbab88,25,55),(0x1fbd93440ae6f14,26,35),(0x1706006d47e5c8c,27,54),(0x2be7248b0d1be2,27,55),(0x558557fc831e854,29,55),(0x538e2665c1a1e1c,31,45),(0x945f407c163b21a,31,54),(0x1f42923c58ee3f8,31,56),(0x849a592ba31eff4,32,56),(0x70586c4d9013c,35,40),(0xdaa48a930be8d70,35,44),(0x41998c1e7f2445,38,54),(0x14e10dd961fa62,39,46),(0x25d58914a297c8,39,49),(0x2f7fe6b1e11477,39,52),(0x15a7a05e3d42fb,40,45),(0x463a8c90ef7caf,40,46),(0x737e15eb3cd8f2,40,52),(0x23edb8340a2d2,40,55),(0x2d899cf0ae84b,42,54),(0xb0147dc9f37f0c1,43,54),(0x11f47efcc9299190,44,44),(0x597159c668c7689,45,53),(0x6a3944a56134695,46,50),(0x1719dcdc2ab4f267,46,56),(0x129c45fec5050646,47,54),(0xb6be7e21db99c,49,56),(0x2834776d72c5ae5,50,53),(0x24e25269ef0f1a1,51,54),(0x1ba25dfe75a77bcf,52,56),(0x689ad9d0ebe3186,54,54)]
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
theorem conclusion : AffineWireTree.Solves t252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N252

namespace W113Vega13.C00.N254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,63975,0x1000110121100,[.raw 2 0x1fd775f 23 0x5360535052f052d052c021f02190418020d0f13013402]⟩,⟨2,0x4a118,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x1c155,0x110102001110,[.raw 2 0x35dff57 8 0x131020137020704]⟩,⟨2,0x2970a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,228,0x111001020011,[.raw 2 0x357dff5 23 0x1340205360535052f052d052c021f02190418020d0f13]⟩,⟨2,44347,0x100101211000,[.raw 2 0x37ddd7f 26 0x1360237383734372f052a061d061a5e160615060f160d01fa15]⟩,⟨2,67549,0x110110201110,[.raw 2 0x35d7f57 29 0x1938193619351934322d02273222061e061d061a061046015a19013702]⟩,⟨2,68367,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350133013206]⟩,⟨2,0x187bd,0x110121100,[.raw 2 0x3fd775f 10 0x1380203040134020c04]⟩,⟨2,67097,0x1011010200111,[.raw 2 0x1d77fd5 26 0x37383734372f052a061d061a5e160615060f160d01fa15013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t254.length) := [(5776,0,0),(10604,0,1),(10912,0,2),(11007,0,3),(12116,0,4),(11298,0,5),(11135,0,6),(11319,0,7),(11356,0,8),(11290,0,9),(10915,0,10),(11537,0,11),(10850,0,12),(5806,1,1),(11466,1,2),(11433,1,3),(10906,1,4),(10966,1,5),(11593,1,6),(11225,1,7),(11648,1,8),(10840,1,9),(11579,1,10),(11201,1,11),(11754,1,12),(5822,2,2),(11745,2,3),(10594,2,4),(11490,2,5),(11191,2,6),(11501,2,7),(11050,2,8),(10826,2,9),(11537,2,10),(10679,2,11),(12318,2,12),(5776,3,3),(10847,3,4),(11284,3,5),(11232,3,6),(11426,3,7),(11269,3,8),(10990,3,9),(11162,3,10),(0x37220a,3,11),(0x27964f,3,12),(11462,3,34),(0x304671,3,35),(97978,3,39),(0x81704,3,45),(0x1cbfa,3,47),(0x1ea7fd,3,51),(0x8f379,3,53),(0x135cad,3,54),(6248,4,4),(11110,4,5),(11049,4,6),(10851,4,7),(10969,4,8),(11475,4,9),(11067,4,10),(12043,4,11),(10372,4,12),(5753,5,5),(11127,5,6),(11659,5,7),(11297,5,8),(11235,5,9),(10875,5,10),(10813,5,11),(11498,5,12),(5724,6,6),(11050,6,7),(11339,6,8),(11411,6,9),(11596,6,10),(11408,6,11),(11041,6,12),(5771,7,7),(10951,7,8),(11425,7,9),(11040,7,10),(11158,7,11),(11469,7,12),(5543,8,8),(11667,8,9),(11663,8,10),(11521,8,11),(10806,8,12),(5461,9,9),(11549,9,10),(10681,9,11),(11210,9,12),(5601,10,10),(11284,10,11),(10991,10,12),(5789,11,11),(11103,11,12),(6156,12,12),(0x253ebb,12,52),(0x4b868,12,55),(0xf2f04,13,54),(57094,14,18),(0x88a2b,14,36),(604,14,39),(81094,14,54),(50561,15,45),(11268,17,45),(0x1b128,18,35),(0x1a644,18,43),(3210,18,52),(0x27c27,20,49),(1019,24,39),(0x87d4a,24,45),(0x46df5,24,47),(0x396f1,24,50),(0xb3c97,24,54),(0x39875,24,55),(83807,26,45),(0x76ecc,29,35),(0x201d9,29,43),(0x5d9c4,29,52),(65965,29,53),(37437,32,45),(0x3ad0d,33,45),(0x406a8,34,49),(0x39d168,35,36),(21551,35,39),(0x9629b,35,50),(77335,36,38),(0xf950d,36,43),(0x9a5ff,36,49),(0x356a7d,36,52),(0x1c45bc,36,56),(665,38,39),(530,38,45),(19798,38,50),(1401,39,39),(33249,39,49),(27848,39,52),(30214,39,56),(0x5101d,43,45),(0xa6801,43,49),(0x8dde5,43,54),(0x5fe32,43,55),(0x5621b,44,47),(0x161d11,44,49),(0x2e120,44,54),(0x3a910,45,48),(0xb4fc6,45,49),(0x150b8d,45,53),(0x3d161,45,54),(0x22786,46,50),(0x59ec6,47,49),(0x78941,47,50),(0x1f252,47,55),(0x20b4c,49,49),(0x61bde,49,50),(0x16b076,49,54),(0x1ac312,50,53),(0x36eb7,50,55),(0x352a3,54,54),(0x16adaf,54,55),(0xf802f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(567,![10,19,8,3,25,-16,-10,-6,-22,-34,-17,40,31]),(692,![10,2,-30,9,-9,20,-7,-4,-23,-12,40,1,9]),(723,![4,22,16,11,-24,12,-7,-11,-27,40,-5,33,-21]),(11005,![2,-3,1,2,1,-1,0,-4,1,2,0,0,3]),(893,![19,-7,-32,-24,31,-11,5,-12,7,6,3,24,-40]),(330,![31,-40,-5,-5,9,39,-28,36,-24,6,-39,-5,2])]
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
theorem conclusion : AffineWireTree.Solves t254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N254

namespace W113Vega13.C00.N255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xcb42e46b6c67e6f19a13bce34450f2a,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020904]⟩,⟨2,0x47aa3e7671ecea2612c7d2650cac1c6,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x12520c0bc490e556fa5c0968bd54e274,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x4da751f87d03787c165dff3eebf0c38,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020138020704]⟩,⟨2,0x4936aac9f509e917cd47d3e6d746b70,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013702]⟩,⟨2,0x85721c9970e4cf5510a437b1351c29e,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013702]⟩,⟨2,0x9cab4cef03de947f4826f9a6870630,0x1000110121100,[.raw 2 0x1fd775f 23 0x5360535052f052d052c021f02190418020d0f13013402]⟩,⟨2,0x1826cddd81a619273e42bf3aff0bb3c,0x110101211000,[.raw 2 0x35ddd7f 24 0x7d36643519341933192e042801271e201e1d01e113013202]⟩,⟨2,0x1f8c84a22bb1fc12ab2f076a686cf12,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013702]⟩,⟨2,0xd03836098d80cb8a0380d71eb7d6f62,0x111001020011,[.raw 2 0x357dff5 23 0x1340205360535052f052d052c021f02190418020d0f13]⟩,⟨2,0x649f096876ba988f58668cf17e9ac84,0x1001012110001,[.raw 2 0x1f775fd 8 0x137020704013102]⟩,⟨2,0xb822b1c74c021b57072fe6d39f5cb56,0x100101211000,[.raw 2 0x37ddd7f 17 0x13602052f0a22021b04160215020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t255.length) := [(0x9d7a61b1c8b17539c0b005ff9b3fa32,1,52),(0x161ece91e6a8dcb1daa96701f4e8658,13,13),(0x756e7420f26d5be9ba8c8084ff48338,13,25),(0x20ce4c389c3405bcba657d5bb3298ada,13,54),(0x72881e0efbf3fe47328af1c96c697a4,14,25),(0x3683acce251f71cb2805eb0242f06ec8,14,36),(0x197ac7e36763e553ad16f0809955a5e8,14,44),(0x1c7361d3a2f7c48e77a8a6884a8ba302,14,49),(0x1ac74f0a38fa0c18d8ffc4bfc9bafcde,14,56),(0x3ff6224bbef85b8e0af1628f92d3d72,15,45),(0x4263c78de12792dd978b8bc8ea6df5ac,16,35),(0x114072857d05b0cac24731f24725ad18,18,24),(0x6fc356cdf514ac974e84c8ae830c076,18,54),(0x39c1fc23fe239f7f1e566062f0d9dd0,20,45),(0x25bccf8cafbc02778727ba84519b890,24,29),(0x40045b95f1ee914ba58ed4b53372c4,24,42),(0x37884af8534fa2ce2a3fa8e833b8552,24,43),(0x12b74be421082216e78f23cb3168782c,24,45),(0x2b20d85f90d3192b36ea56ce945e478,24,47),(0x2077dfc6637a5fd59448f19cf1e7ba5e,24,49),(0x5e07b99c3003e6f4794e6da64b5e6c2,24,50),(0x5dbad5abc996611bc5721b1199df934,24,54),(0x88de7a40bf4b70ce4712e856aa0e808,24,55),(0x8aa7c1faf7544b21d71db76a5baec08,24,56),(0x33d0bf70f9951383c55b6db599e2e9f0,25,35),(0x16ca1d4693486cbbaca261f5136b764,25,38),(0xf40b5022d217e694442bf8b969db4a8,25,52),(0x7854672c96152f82a61042cb84663f8,26,43),(0x31ae5cd6f85252a6fa0a9dbc7defcb10,29,35),(0x19e73a09554ca27a9efd20b71ede95c8,29,46),(0x1e00c3525d56e0f69336e78694b5d718,29,49),(0x28c5277968daba14068a416b1dfbc6ba,29,52),(0xc9d9481c9d8c0367dd247e0d6ec196,29,54),(0x1013a2a74ec9f3d04214608da2498816,31,43),(0xe536fa11cd584a43dc990804fbed62,31,45),(0xf6d9bf2ca0c58972324805cfe8ab14c,31,47),(0x11d4e8ed6353e9ceb23480e21b2f9b9e,31,56),(0x57f91eed55019d1f49c0b8434310cac,32,36),(0xdf2d221f5c78fef12941580dd01f1a8,32,47),(0xe0defc9e0b196ce636f4a22521598a8,32,56),(0x36a2470eac9d41ea84e51879a691dbaa,33,45),(0x2b43b1bb1a2ae77ff038131679f1a38,33,47),(0x29f4a9ded6d6b07275f2c32ddaad89c2,33,54),(0x2e94e51598a1d585883d21dbeade69c0,35,36),(0x26534dbd8dd591f65abce8261a1203ee,35,50),(0x97ce6e55f2d9e4e7f924f394ac1180d4,35,56),(0x16e4c429cedbf0ca10628e21586fefcca,36,52),(0x97f7a969922ba67004277d8076cd8f4,36,55),(0x3a55d4b5b41bef6f2f3e2bce31efcd9,38,45),(0x2cabd96e9838c81b888fe2499e2416f,38,54),(0x2eb79b3e713fe2d682b20ba160ffd4,39,45),(0x311600b13033cb483a22c8b44d20fd4,39,46),(0x4eac543768b4220c51ed423bbe058a5,39,49),(0x7ba3f0986fc9abc5c7f147ae2cfdb9,39,55),(0xc37224824828c175da9a288682c930,40,45),(0xe732730b20e5f060c44d6e8783029,40,54),(0x3b0c694613459f06e770d4569966af,41,54),(0x2562928944d5e341a6715651f40bc33,43,43),(0x43de2512926d8131bcc2fb6c85a1dc9e,43,44),(0x27c45d83d3cbf1305e09e6d5961da47c,43,49),(0x115a4c5f1e6e39dbed60732b9bfdcc1c,44,47),(0x59517077784619abc7e087f8a1bf32e6,45,53),(0x206cda8225a09dca9b767b75eaaac296,45,56),(0x344c4ffd1a74a8cf9b2c01affbb4be3e,46,50),(0x551260f7cbc701aedfb1b397412965,47,47),(0x41cc0082f64b882c42a7b591a5570455,47,49),(0x70ddfd50306f17e23d36248c09ecbd7e,47,55),(0x349471d40b1a77c585f316b6c0cb54d,49,50),(0xd6b558a2c1c971ef090a3c92ce867e8,50,52),(0xbd105ef08214293ca0e01c330ec4e0d,50,55),(0x4bd6201483513f02a48d37f33d3a3e3a,51,54),(0xa9e5bb13d222a7b38f04810c084263cd,52,56),(0x38934167fd2c111de0b43fcdcfb33b04,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x36b18b6a6e1bd2464038a07a7a88dcc,![0,2,3,-3,1,-1,0,1,1,1,-4,3,-2]),(0x4b365da1cfce61003c4ee1ec5a0bc,![40,-34,-30,-30,30,-10,-5,1,5,1,5,-5,3]),(0xb85a7d2d6251809d1030cd0b80e0,![6,8,-11,10,-12,40,-22,-10,-33,-31,21,-8,-10]),(0xee4aa1e7fdab5256673dbb8b4514,![15,-27,-9,40,-4,6,-4,-3,4,25,-4,-37,8]),(0x8cd4e8645c19e135f2f5e784542dffc,![0,0,0,2,1,-1,-1,-2,-2,-1,0,3,4]),(0x145f874218695792f054689255788,![14,15,24,-40,-3,3,8,-9,-9,-22,-21,34,-8])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N255

namespace W113Vega13.C00.N260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6d9cbfe32806e11b1e5e,0x20110101100,[.raw 2 0x3fd775f 8 0x138020134020c04]⟩,⟨2,0x132ffc13fa29c7e0009e6,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020c04013402]⟩,⟨2,0x1c632f724a18f29964fe,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380201350223020c020108]⟩,⟨2,0x137dd19e31026da5d6c76,0x110101001210,[.raw 2 0x35ddf77 25 0x1310205390535052f052d0a23021902180216020e020d0a15]⟩,⟨2,0xffb6b7c5b1823ec7ee20,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201340207020306]⟩,⟨2,0xee661a5de106de8e68fc,0x100111200,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x2e70adbe41fcc2f091f8,0x1101201010011,[.raw 2 0x177ddf5 10 0x135020c020106013802]⟩,⟨2,0xdbb9c528bf057f9199d0,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x4bed7e3100d76dcb9b06,0x1121001010011,[.raw 2 0x177ddf5 8 0x134020c04013802]⟩,⟨2,0x501a7e0445a7e2b524aa,0x1001010110201,[.raw 2 0x1f775fd 25 0x5390535052f052d0a23021902180216020e020d0a15013102]⟩,⟨2,0xb081ea616af9fb42bdb2,0x101201010001,[.raw 2 0x377ddfd 23 0x1350205380531052c0a240219021602140210020d0f13]⟩,⟨2,0x21510c7f8d21d7f84a2e,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350223020c060138020104]⟩,⟨2,0x869f648ec2093b87ba20,0x10210101100,[.raw 2 0x3df775f 10 0x138020135020c020106]⟩,⟨2,0x1347a49391e8a65961e6,0x1111011000211,[.raw 2 0x1575ff5 22 0x22a0128012701261421141a3c0e0a0d01af11013902]⟩,⟨2,0x1348eb5e3f3de27ed0f6,0x1111011020011,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460d01af11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t260.length) := [(0xb454c2ecc27a370df5fc,3,19),(0x63e47dff701267deee96,3,38),(0x5227b5f37fcfd4fed46c,3,40),(0x7dda60ae1754a7137958,3,41),(0x44fe3e63d5bfcc23f7d4,6,39),(0x127df8795150a301b113c,12,14),(0x6280913be5da4c909194,12,39),(0x7b36a9ca8d115a616a,13,40),(0x936c3951d96829b1de74,14,16),(0x13745c176c2d140633668,14,18),(0xaf714d192ac37c989314,14,22),(0x10d0d607231e2cdac06c8,14,36),(0x3dd969e0bb35afdd899a6,14,50),(0x526b708405da96566d54,15,45),(0xa4aa0baa0d17aa9341fc,16,25),(0x24952c3db8db1a4efd00,16,31),(0xb044053759fde999195d0,16,35),(0x238dca0122060d7d28b02,16,44),(0x2c99fa2bd9d7eeed98560,16,45),(0xdce8aafe3f6c1b683b80,18,26),(0x144a8b48d589c0120528,18,31),(0x30892884490ce14dbce68,18,44),(0xf0dfdaa40a17dd2d9782,18,45),(0x3d7f4694278f13ff7a8,20,40),(0x705a4930d39665182568,20,57),(0x241189ffa3667be098c36,21,53),(0x5c0a415c599176367800,22,22),(0x25586c71282ff4034344,22,24),(0xcaa5f13c33910b49c86,22,38),(0x8541456b6379e516cd8c,23,34),(0x2e7846a99844be2234180,23,35),(0x1437147a56309cf7121ac,23,52),(0xa52e8c318e28537f76c8,24,34),(0x287957b977fc69027b704,24,35),(0x197c45f3844a1fc5b953c,24,57),(0x1f1b02dbe935072ee9e0,25,30),(0x25ee1bf477b559fe5d1ac,25,34),(0x39b99d42d153a8047e1e0,25,35),(0x2503bc5ce40f947698e0,25,39),(0x15bc3921c9a29cceceb2,25,40),(0xd40e89d865bba6ec9e4,25,41),(0x328a8e0b9189e2ae28c,25,42),(0x16cd9acd452bd115ef0f8,25,43),(0x6b4a75a43c44c54dbb4,25,51),(0x1253ed9f05ba76be47da0,26,35),(0x1b87c848f2bdf851816a6,26,57),(0x570e7c1ab4a9691b4298,27,53),(0x3f1a6bbd003c604579b8a,28,53),(0x16472af05012035cd241c,28,57),(0x128faa631f3154b5bf108,29,49),(0x199dd972e0b87c343d20,29,51),(0x100f5f0540ec665727c7c,29,53),(0x658b39db1d53b591f48f4,31,35),(0x185132d9f20e0c5676902,31,51),(0x14d0f3a73f2b33d9ad10e,31,54),(0x670304ef875fb4da97994,32,36),(0x78b3ac2fe9809299a66a,32,53),(0xa071ca287e3890584714,33,53),(0x2af33d8738e4e905b6e6,34,38),(0x50748040bb16f4ba1066,35,39),(0x5402f9cfe5c7e3e4df2,38,53),(0x43867d4ee60a6310102,39,39),(0x1a24bd38b3b0910082a8,39,44),(0x3cbec9f71bee82108f35,39,49),(0x906a7527fded1b53707f,39,51),(0x189b632dcf4573eaa115,39,54),(0x3fd618de6cdaf9fa037c,39,56),(0x35aeb7c97002ccc3cf22,40,45),(0x298818f7f84accd8b3b0,41,53),(0x122cd5b497ea75008fa,42,45),(0x1c1fd3b6eba2cd08bf3e,42,54),(0x7236eb10006822da1374,42,57),(0x36c570eb51ed02ec99f17,43,43),(0x13e87ab068ad89737dec1,44,44),(0x396f9c18c5c07a9bf221b,47,47),(0x12e196630f80d286860c,54,54),(0x2fa73560a3bc4ed96df16,56,56)]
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
theorem conclusion : AffineWireTree.Solves t260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N260

namespace W113Vega13.C00.N263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x76de46f6c4c,0x20110101100,[.raw 2 0x3fd775f 8 0x138020134020c04]⟩,⟨2,0x10b29fcc136,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380201350223020c020108]⟩,⟨2,0x121579767c0,0x1020110100100,[.raw 2 0x1fd77df 12 0x1390138012f060134020304]⟩,⟨2,0x4bed75357fc,0x10210101100,[.raw 2 0x3df775f 10 0x138020135020c020106]⟩,⟨2,0x4e66966e4e4,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x1e6cdf51ec,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x3709fb872a6,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201340207020306]⟩,⟨2,0x2d552df0c68,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020139020304]⟩,⟨2,0xd254de7896,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x1dbcaed483a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x1997a6a95c,0x1000200110100,[.raw 2 0x1fff5df 14 0x12f02013901380135020302010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t263.length) := [(0x17cc8c58ece0,3,33),(0x29634387894,3,38),(0x4aa3491e45e,3,40),(0x18829425654,3,41),(0x66affad327c,14,14),(0x4dd08d9cb4,14,18),(0x15c88d26bcc,14,35),(0x46bd06cd34,14,40),(0x7dfb6b33c0,18,26),(0x2768016f000,18,35),(0xcf0b750f83e,18,44),(0x337eb00d1bc,18,47),(0xcf5ca6ed792,18,49),(0xb32a2cca508,18,50),(0xe0521b9e4b4,18,55),(0xe2310f5a730,19,53),(0x900b15c651a,20,49),(0x52fca2cee5e,20,53),(0x108beede474,20,54),(0x13cf3c880ee,20,56),(0x28890285900,22,22),(0x8cb97af973e,22,44),(0x87031ce0ce4,22,49),(0xba026685b4c,22,53),(0x525562091a,22,56),(0x98205c999c,23,54),(0x124f4de38344,24,35),(0x48ab24ee3104,25,35),(0xa81e7715c1e,26,35),(0x17de5601d5a,26,53),(0x2cfb2022338,26,57),(0x145a8a1ec334,26,59),(0x21586453056,27,56),(0x4879ca19b7c,29,49),(0xc94a3cea772,29,53),(0x19111a232f0,29,56),(0x18b2e878ee30,31,35),(0x1b487c0886a,31,49),(0x13cf3c880ee,31,56),(0x1212549ed7d4,32,53),(0x10b9c39a341c,32,59),(0x7bcc82d2788,33,49),(0x52fca2cee5e,33,53),(0x60b5ab2e244,35,39),(0x41ac4af375,35,42),(0x2e890350ed34,35,43),(0x8722d9028d56,35,45),(0x2270efaa799,35,50),(0x3c9d87b1d7,40,49),(0x234fb6c69d,41,53),(0x1d8b6716b38,42,44),(0x1288f9b50e8,42,49),(0xdc9c14701a,42,53),(0x1cfad1a7033,42,56),(0x17c50e78006,45,49),(0x2c5abe26a99,46,59),(0x57540e556cc,47,47),(0x199a4a533d80,47,54),(0x6bf486e7400,50,50),(0x15882be2238b,52,59),(0x1d2a5edb1500,54,59),(0x297537b1c1a7,55,56),(0x87852c861e4,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N263

namespace W113Vega13.C00.N264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe4ee94cb87cdc64c38f6c,0x110101000210,[.raw 2 0x35ddff7 21 0x13602053b052d052c0a23041a02180217020e0f11]⟩,⟨2,0x1d0ea39d20dca8867fb762,0x110101001210,[.raw 2 0x35ddf77 30 0x131025f3b32373c325f2f2d2d022846232c1a081912180a17220e01d719]⟩,⟨2,0xf42630364bdb0ff923b8e,0x20110101100,[.raw 2 0x3fd775f 8 0x138020134020c04]⟩,⟨2,0xa849416a3d9dbf8164dfc,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380201350223020c020108]⟩,⟨2,0x1e2bbd26a6e704fa0ce76,0x10210101100,[.raw 2 0x3df775f 10 0x138020135020c020106]⟩,⟨2,0x158d0bb608a2dd624a79c4,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x1edb2d601c7cd4b912bc0,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x96ba7bb717ff8d8780ff6,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020c04013402]⟩,⟨2,0x10a1a9768323a40e84448e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x6c3d14007ca219726ffb4,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x1ba28ba5dd1835cd662f0,0x101201010011,[.raw 2 0x377ddf5 10 0x1350201040138020c04]⟩,⟨2,0x2c118ddb162318e26c27a,0x121001010011,[.raw 2 0x377ddf5 8 0x134020138020c04]⟩,⟨2,0xa8fdcf4482ec4613efbb8,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350223020c060138020104]⟩,⟨2,0x4b631588b3ea4e0c6e6,0x1101201010011,[.raw 2 0x177ddf5 10 0x135020c020106013802]⟩,⟨2,0x4f5d8d668651d3a6b6146,0x1121001010011,[.raw 2 0x177ddf5 8 0x134020c04013802]⟩,⟨2,0xa5e1d7d332ae59359ee4c,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x126db5f6b9132e7b60f282,0x1110010001211,[.raw 2 0x15f7f75 25 0x13a020f3b0a380a3605350a320a3105300a2c061904180f15]⟩,⟨2,0x2afd821d6d3f106e6d7fc,0x1101110200,[.raw 2 0x3f5d5ff 25 0xf3b0a380a3605350a320a3105300a2c061904180f15013a02]⟩,⟨2,0x80b45c6788fa2b2101310,0x101101010002,[.raw 2 0x375ddff 23 0x135020a3a053805330531052c0a240a23041906161413]⟩,⟨2,0x1150ad1934ea55ef4ffa4c,0x1000100210100,[.raw 2 0x1fdfddf 16 0x12f020139013801350223020302010c]⟩,⟨2,0xae034820fdbb7e24f9ee0,0x101201010001,[.raw 2 0x377ddfd 23 0x1350205380531052c0a240219021602140210020d0f13]⟩,⟨2,0x90574cb79fea1a228719c,0x1001010110201,[.raw 2 0x1f775fd 30 0x5f3b32373c325f2f2d2d022846232c1a081912180a17220e01d719013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t264.length) := [(0x2415c034aa550ef4c6c75e,3,38),(0x71c775bb1ec4ba4908b32,3,40),(0x710805d6a11fbf92503ee,3,41),(0x15bca547d5e9f931d8c58,13,18),(0x2264cbcc4ed87a8c8bfc48,13,25),(0x104e21caa21dd0ac3e4bd0,14,18),(0x10cff870599c3d1865060,14,25),(0x2c18f918d3528e62133d8,14,39),(0x16e8770077e1e9725ea6d8,14,58),(0xb8c108f6b17566fa9d7a4,15,25),(0x160deaa64514040b659b0,16,25),(0xa0de1524f0aed08a2cc28,16,32),(0x5aebade1fe680bf022683c,16,35),(0xdd555624ef1fdd7d08bc,16,44),(0xf4dc73b94b36703aa11d2,16,55),(0x1d8ea040a4aea12e7d1fa4,17,53),(0x82040c3bfb338affabd74,18,26),(0x2c94e1b36b0fe97a0ec416,18,43),(0x1402d05d90fbed4090f8ae,18,58),(0xbdec51b3cb09857f67f3c,19,25),(0x451c42ba440042924abfb0,20,59),(0x30fc3004c6d65d4824460,21,53),(0x15b6c041f1f33869dc9b3c,22,24),(0x3ce0787e5c398d6483b08,22,26),(0x1fdb024c97e4f40a353a4e,22,45),(0x9dee07ec1f9d516e214c4,23,29),(0x29a699d9a98473327e2f54,23,59),(0x7c3c9ef0f81dce7d404fc,24,24),(0xcf8f63e4a71fbe15fee4,24,39),(0x292e3886a644cf2effa1e6,24,47),(0xaf77e5f5c7f9c40ee1c78,25,39),(0x1508bbb17ed351eb1c832,25,41),(0x4a271757562263c38b680,26,26),(0x5eddfd7c4565b4f3a60798,26,34),(0x6f7e6c3a30eae4ff6f13fc,26,35),(0x1667d8f721ecc6fe907dca,28,53),(0x444e10ce056b9ca7da2368,29,59),(0x147a5367748e12b88a7598,30,43),(0x359a672af4b628a489b5c8,31,35),(0x1425be2a1bc3addc3c507e,31,51),(0x133ff4ffbb205b6dafd85e,31,59),(0xa16414de7c328c50288d98,32,36),(0xb8f01136565c15d1e504e,32,43),(0x2b382727be9eacb41437ee,32,53),(0x1b1a313958065b149ff8a4,33,53),(0x12dcb93f3ca5df4a7b129c,33,54),(0xa638943441545b9bdd1ec,34,38),(0x740b98c6d987ac6569f80,35,41),(0x1895b170c8dde711ab58,38,44),(0x1fa66c321e7070137ebe6,38,53),(0xbd88190fc8fd367d85ad2,39,44),(0x126c5b2c486fac661992bf,39,49),(0x8e89e561c1ddd4a0c298d,39,54),(0x12dfd059aef1f9a9cb52c2,39,56),(0xcfa93137aa48592536ada,39,59),(0x161be4957f6a54528d01d,40,45),(0xbf526d9b92651c7df765,40,55),(0x140c4a6db669972618f5,40,56),(0x1d03c2c625e5fd5bff367,40,58),(0x31c6162a0d6486e21f2d,41,44),(0x66abb4a741c49bf4a88cc,41,49),(0xa5bb6d52a7a21701602e7,41,53),(0x824715a6241000af929aa,41,56),(0x6499026e62cfaf696d65,41,59),(0x23cea6d89d0768166d3d7,42,43),(0x2082f4737cae9e365aedc,42,47),(0x334956343cb037a82bc4,42,54),(0x2e4cee108f95988906e4e,42,58),(0x55ce27a71e20f84a920ae9,56,56),(0x725ee4d04da6f2a49ec01b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N264

namespace W113Vega13.C00.N265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x14a8fdc0cd78c345647e,0x1020110100100,[.raw 2 0x1fd77df 12 0x1390138012f060134020304]⟩,⟨2,0x23493a351871834fdca8,0x20110101100,[.raw 2 0x3fd775f 8 0x138020134020c04]⟩,⟨2,0x2abdd5dd71d5ad340d8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1380201350223020c020108]⟩,⟨2,0x146e416919bb962af93c,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13a02012d020c020106]⟩,⟨2,0x16cdd2b4f0035e9a5192,0x1101211000,[.raw 2 0x3f5dd7f 16 0x13a0203040139012f012d022302010a]⟩,⟨2,0x8816724ce47764884ca,0x1201111000,[.raw 2 0x3f7d57f 14 0x13a0203040139012f012d020108]⟩,⟨2,0x1b77958d3201b164a53c,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201340207020306]⟩,⟨2,0x156ac4484efa46c0ee6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1b4c76131dc004159dcc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0xd1be5b10a2e7bb755c,0x1000200110100,[.raw 2 0x1fff5df 14 0x12f02013901380135020302010a]⟩,⟨2,0x27b9b9ae15ab8c3ebd4e,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x3b4676afb90f8ffdac2,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x92a284ff8fdda5c705c,0x1101001210011,[.raw 2 0x177ddf5 12 0x1350223020c020108013802]⟩,⟨2,0x8fa705f6c2dc6dae5d4,0x1101201010011,[.raw 2 0x177ddf5 10 0x135020c020106013802]⟩,⟨2,0x80303479afc3eec72a4,0x110210001111,[.raw 2 0x35f7f55 10 0x12d020104013a020c04]⟩,⟨2,0x2a811615521c138e766,0x101201010001,[.raw 2 0x377ddfd 23 0x1350205380531052c0a240219021602140210020d0f13]⟩,⟨2,0x372a599c594af3f4fc,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350223020c060138020104]⟩,⟨2,0x3b2bff1b1e89c50a3a2,0x110210001101,[.raw 2 0x35f7f5d 10 0x12d02013a020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t265.length) := [(0x77f88227fdbb718b8fb8,3,13),(0x23344f676f9495a48a50,3,38),(0xc9c079827c4904286ca,3,41),(0x2eaa7de4560f49e76694,13,25),(0x23e5ca1b2348b304d5b4,14,14),(0x1d260d4040e16ccdefc,14,24),(0x1090c196a0208b1bdc2,14,39),(0x50d4438606f3f002d7d8,14,58),(0xcf8e101008dfe44cf6d0,16,35),(0x2583cf8cc239a7a14e1c,16,36),(0x2c47e2673aa89ee3b932,16,43),(0x303bf39085e6d2049cc6,16,51),(0xfa78d4f19f745845820,16,52),(0x23e03f8c59e23b100f8,16,55),(0x49d6c6a376e87fbecf8,18,55),(0xdfcf666e3c93e86090e,19,43),(0x2f57618af30a908b78,19,49),(0x52dd22cdb4deafa41efc,20,35),(0x5757beb4d8cd00253dd4,20,49),(0x40f28bbb6f4f05f4aae,20,54),(0x271b2a98d025a33ff36,21,50),(0x16b4e71204fcdca8492,21,53),(0x715f0d3561afb40d9d4,22,50),(0x177626a95f0fe5e3cf36,23,54),(0xdd165abaec946fd86eb4,24,35),(0x2c4c5448a27e7072f230,24,44),(0x2dab66d3223e5eaa9390,24,47),(0x18f6ffccf9f2c3931958,24,54),(0x1a62d11e6444a6fe63e0,25,26),(0x6c69fc87b89e9cba554,25,31),(0xeae081913b3deca9ec,25,39),(0x406ba948696b27f0737a,25,43),(0x1359c93485e935c1fe9e,25,45),(0x27978f53bb7b3658591c,26,43),(0x57160125aefdee21a0,26,49),(0xe8b272716bb76f30d6a,26,50),(0x2fdb5493f9aaffc52546,26,53),(0x2012c39b23856efb3ef4,29,36),(0x10c4ee1da7f18a66ad96,29,43),(0x2a9a04206c54ca53dd14,31,35),(0x5b7a5b29151af913eb96,31,43),(0x1e508bddcb4ca6defdc8,32,50),(0x68a979001702fb2ff5f8,32,53),(0xd22460d1677475f3c440,33,36),(0x178c636efad10345dde2,33,49),(0x18f9cd0cc239cd70dd06,33,50),(0x22733d74e8394965cfc2,33,53),(0xd97ca7674f549ad3a650,34,34),(0x2dddc984d96d83e6ca2,35,39),(0xdc0be6132beaa8cab4bc,35,45),(0x1a3667bc24d5ec6d6a540,35,50),(0xa1bcdf69f787f672808a,36,43),(0x714237f9d718a2674860,36,52),(0x4104ca43f4c725b1e46,39,44),(0x7aa63d600131b26452,39,46),(0x5e7ebe36404d95580b3,39,47),(0x26d56ada2cf466e31ac,39,51),(0x81218f9a6a8c9315011,39,52),(0x3bdd998169ffb6a2207,39,54),(0x79a2fbdc859816b8197,39,55),(0x6112bbdc8f0cfe358c9,40,55),(0x523bbe12c4758d83592,41,45),(0x7fca9ef7ffe2f44e689,42,47),(0x1753c708edc337677e1a,43,43),(0x188b630594c432167f87,44,44),(0x6c9aa82b1672afff72e8,45,47),(0x572d2e061bd7c87ff11a,46,53),(0xb55f0922d48ad3b088ee,47,47),(0x12e32b6925d1d8223d73,47,53),(0xe7882f31adaf1f8a618f,52,53),(0x1bba40c54f4fb203f5b6,53,58),(0x23d47f999e4a1c4fabfd,55,57),(0xb7121b73911539014522,56,56),(0x13213c1293a3f1d716232,58,58)]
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
theorem conclusion : AffineWireTree.Solves t265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N265

namespace W113Vega13.C00.N269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5ea642d1daf90c69258f2e,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x6661d055f3ae7764331a1e,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0xe4af25df73a169b63a9264,0x110101000210,[.raw 2 0x35ddff7 25 0x13602053b05350533052c0a23021904180216020e0a030a15]⟩,⟨2,0xa04cb69e2a62ffebabc63c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x83755acf471c99b2067de,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201390209020306]⟩,⟨2,0x895438c3a1c4e5512e2e4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,0x60939bb386753bed2e1b6c,0x110010001211,[.raw 2 0x35f7f75 10 0x13b02012f0209020606]⟩,⟨2,0x84885f603ea739593f9c3e,0x210010001111,[.raw 2 0x3df7f55 31 0x13b0203a93801fa3502ac3004a62f012a0b290b281527062601fa2307cf15]⟩,⟨2,0x4a8fd4091f936983636fbc,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,0x56cc6a387f1883c027a5a,0x1001010110201,[.raw 2 0x1f775fd 23 0x53b05350533052f0a23021904180216020e0a13013102]⟩,⟨2,0x21f4b9ab58f7b0f65d094e,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0x6f3e09741999d4b5d315e,0x201101010001,[.raw 2 0x3f5ddfd 12 0x13502013a0223020c020308]⟩,⟨2,0x25d0c9c66c1c83d77120b8,0x210110000110,[.raw 2 0x3dd7fd7 12 0x13a0201350223020c020308]⟩,⟨2,0x4981f2983d66ff8923f14e,0x1210010101110,[.raw 2 0x1df7757 12 0x13a0223020c020308013502]⟩,⟨2,0x313ef42292494540ff3cc2,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013802]⟩,⟨2,0xec903e99266b846d993e4,0x201001110001,[.raw 2 0x3f7d5fd 12 0x135022304013a020c020306]⟩,⟨2,0x2c573c82a2bf28e0788fea,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x21198cabde8fcbb6ac9b36,0x111001021011,[.raw 2 0x357df75 10 0x1340203040137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t269.length) := [(0x1148ae9a1140c02d321a7d4,3,38),(0xf0688bd26b1809bbe6910,3,40),(0x1346b82ab86af16255380a,3,41),(0xc83e3e84f4e47c803e9bc6,6,39),(0x5764305714f0ed3390932c,13,25),(0x2e76032f3b2367b27cfdf4,14,16),(0x952dab5bea1fab5ec632b0,14,20),(0x138a9c77f8eb26ce5ae5d4,14,25),(0x19d2c13d06fab78fd0757c,14,34),(0x974933e16b2b9601b2126,14,39),(0x61b8c841bdf024c14c4d08,15,47),(0xde7db6f65654254bcada4e,15,59),(0x1c3965de6beafd29d711f28,16,35),(0x39ff4f6751ed0b63b3a4,16,56),(0x17771d464fd526e32aab4c8,16,59),(0x762849fe0813d565ee90c,17,44),(0x1faafe8df0f477451409f1c,17,47),(0x14e1967bfd21151b639fa,18,46),(0xe15a9b4c1642ff5d9f9be,18,52),(0x1d467ab95e9ded6431c21fc,19,35),(0x1797f9caf211d8ca6d874f0,19,56),(0x6077f77cfc7ad869375a90,20,35),(0x62dcd167b4b4d1498379c,20,38),(0x7645f01f1dd81dd011ca74,21,25),(0x1dea477eb052c4926a29724,21,58),(0x335f73f4b982aeb1aec314,22,22),(0x2e60c028cc2175a3695950,22,24),(0x159001aecba0cefae48dc4,22,40),(0x82a55b1bb21f0f5162bbc0,22,47),(0x10e565102b778bad513260c,23,35),(0xed9dda39f5793431c4238,23,40),(0xb6bba04dd33e119312695e,23,46),(0x679b63d0e6eb29dd12cde6,23,52),(0x2deefe45d45be04464d86c,23,55),(0x1b53434376b9c7d52768d1e,23,58),(0x286fa8cf0ffc9f9c0ae74c,24,24),(0xf35c7baedb23a9e16ceab2,24,55),(0x8e41cfd5435902dc93e04,25,25),(0xfb27f3d61657163ee394,25,39),(0x3b11dc531be2dc754bb2,25,40),(0x473766c8fa7a3f1315a994,25,57),(0x2383858cb33868f4d2ea270,26,35),(0x19c8d489d0761824a2d514,26,47),(0x14310e20bc01b27dc221718,26,59),(0x503b223910d831e7a8ee16,29,49),(0x557a993eba612c2471b6,29,51),(0x17a816b3b991484c77943c8,29,53),(0x2973e3e30f5aee118aada54,31,51),(0x688c5dc97e0a158a9d2a8a,31,58),(0xf03b64842d1c335329ac4,31,59),(0xa1d5b80e7e1deec7aedc2a,32,54),(0xa66176eaa2829d797319a0,33,35),(0x40168dc9c6caafc4951ab0,34,38),(0xc3cb22e09ef9ee7a3f068,35,41),(0x40d91921b9f28e40c7b328,35,42),(0x5a3004a30ee81c8a96527e,36,38),(0x7b397b3fac146f46d463f,38,44),(0x11a88563d622e50d5454d2,38,49),(0x2a862bb8b85323565f739a,39,46),(0x1706bcaf0be3e673f0a61d,39,52),(0x2048f2768fce0cb1049d16,39,53),(0x1246138d38d450c7bf1c06,39,54),(0xfad66ac414add66ca7a52,40,46),(0x1facd8e853be353d52a96,40,49),(0x194bd14fb62fe621fab7ca,40,53),(0x143aaffc4dc0d779ea0736,41,49),(0x269652b6a6075f3b4e666f,41,51),(0x1735aa6a7f03081ee9b434,42,46),(0x525ad7ce3841a30464f5e,42,47),(0x57c4728eceb8a83bee461,42,59),(0xad978aeec7cd10a744886d,43,44),(0x330c24ff0ce46be1f4aec54,46,53),(0x2e5343bef6903d48fcbe54,55,55),(0xaac4deb4f82d27a0678d29,56,56)]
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
theorem conclusion : AffineWireTree.Solves t269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N269

namespace W113Vega13.C00.N270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xbf48dc2e2ab29536b94e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,0x11556799777d34ff59fca,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x9028dabc53ead10b4c48,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x88603767820127c3e56a,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x30041a201331f19c53fc,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201390209020306]⟩,⟨2,0xa342394e2c6b1f980566,0x110201010001,[.raw 2 0x35fddfd 12 0x13302013b013a0132040308]⟩,⟨2,0x8fdf8c3cf50cd7de05d2,0x210110100100,[.raw 2 0x3dd77df 14 0x13b013a012d0223080138020304]⟩,⟨2,0x5ac2f7305d73eb3b5c2a,0x210110101100,[.raw 2 0x3dd775f 14 0x13b013a012d022302030a013802]⟩,⟨2,0xae8733f8e11008aa1480,0x110101210000,[.raw 2 0x35dddff 16 0x13b013a0133022302030a0132020304]⟩,⟨2,0x1b5f439d951ffe4a7220,0x110210000111,[.raw 2 0x35f7fd5 29 0x193a05380f330f320a2d0a240a22041f021d021a02162817013b020304]⟩,⟨2,0x108b54231c4bec2022ff6,0x110012000111,[.raw 2 0x35f7fd5 8 0x13902013b020304]⟩,⟨2,0x66f4899220c2fdb559e8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b020139020304]⟩,⟨2,0x5ff9017204133f94b772,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304013902]⟩,⟨2,0x4dc049f5ff4c40b9621e,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x12f0209040139020304]⟩,⟨2,0xed3042083df7e0a4d58e,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13802013b013a012d022302030a]⟩,⟨2,0x70179b1844b8d342be2,0x1201001011011,[.raw 2 0x1f7dd75 14 0x138020304013b013a012d022308]⟩,⟨2,0x42216213c6c59a015f2c,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,0xc3e52e9492e24e1b9934,0x110210000110,[.raw 2 0x35f7fd7 25 0x13a02053b053505330531052c02190217041602120a030f15]⟩,⟨2,0x310216cfac4a6c9f3a7c,0x1001010100112,[.raw 2 0x1f777d7 8 0x132020133020304]⟩,⟨2,0x33010bfb370d085f33ea,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0x64874ff645b5c5599bd6,0x201101010001,[.raw 2 0x3f5ddfd 12 0x13502013a0223020c020308]⟩,⟨2,0x34e0bd618b734ca6dc98,0x210110001110,[.raw 2 0x3dd7f57 12 0x13a02030401350223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t270.length) := [(0x1502b7ace777ccf354ee8,3,40),(0x2747b912225b4c5b54b0,14,22),(0xfae8a3cb122bf04cab68,14,47),(0xcb1e5b61e442a5f44836,15,44),(0xc919d4d1305ace003dda,16,58),(0x3ee5ab16bc39eaeae8394,18,35),(0x3dbee32cd8a011727f072,18,46),(0x3fce4fa9d553f14aea6fc,18,49),(0x1e47f3fcc96e87a62c8a,18,51),(0x261d41b7dc88b33cbd74,18,52),(0x14e1bca6a97fc93856c8c,19,35),(0x40b9dd10da6c16a237a4,22,24),(0x56b71bf32a2833e0b34,22,38),(0x7531c0c4d0f5ddc3d748,22,44),(0x635ab4269f5dfc03e034,22,55),(0x1deb2b32019c205eb0cf2,22,56),(0x8f61b9d95be96b6b9e3e,22,57),(0x1e145309e4f3de1e9add0,23,35),(0x2a2c38262ea9656c90390,24,35),(0xa61403506eb41759c85e,24,47),(0x10cef302046cbfd3d2a6,25,39),(0x821fab9151eab9a7758,25,40),(0x193a70dd754fb76fb482e,25,45),(0xbc3fd9ea50d2ea617d98,25,46),(0xd245c291fdf0675f6046,25,53),(0x22c23bfce02d2a7981226,25,55),(0x1674ff663ec70ed13d3c,25,58),(0x19d69f81c55c0e66a14a8,26,35),(0x1b22354ed9513dd728720,27,35),(0x518a7ee5757680670d98,28,51),(0xe42b162d13ac5bee4f6c,28,53),(0x332011867f65bbc2a6128,29,36),(0x424602554ccecd1737610,29,53),(0x301c6af101d781775e9a,29,56),(0x1f84eb6c28637e9f42f5e,30,55),(0x1dcc999d4d2b24abfe6aa,30,58),(0x3edfa9284ac9b035ccfa8,31,35),(0x46221918efc78a65d336a,31,49),(0x2fd8ff63222e942241e52,31,55),(0x78d4f54a9f2ffb6a30d0,31,57),(0x2ede53874ddcbed133b06,31,58),(0x95acfbf8659e0888ea8,34,40),(0x64c4b55959fa97e77d58,35,41),(0xc4db08f913ad5c025818,35,42),(0x82ac71230f3bb1b541ee,36,40),(0x97763bcd3ede3d7cd35e8,36,46),(0xcd325eb316c3596a5ff14,36,52),(0x1a013c3e14093244d916,38,47),(0x9fb1ed64e2d9d335046,38,50),(0x14e952ccccf7b37e1b80,38,54),(0x537845337054d1a184a4,39,46),(0xe7a13fe852fed8a9a1b,39,49),(0x847861620add356ac781,39,52),(0x1d6209f2d8a2c7fffe10,39,54),(0x3bb586415d117fbffbed,39,59),(0x47b1b8450b847a40e96b,40,51),(0x29e1effeb6ea8216fb16,40,53),(0x8377f15bbf235bac13a,42,51),(0x983c8d2fcfd9bd09ee0,42,54),(0x232858d0ef8834b7eb2e8,43,43),(0xa72ff8b08de1877ac3ec3,43,44),(0x8da9af9b800af93daaa3e,44,56),(0x918c6260b466f576da26,45,46),(0x617f7b46945d6b0530c55,45,57),(0xbf87c267a5480910f2b2,47,47),(0x2310c3ea62feef8068002,51,53),(0x39c6ff21a0bd5e90bd4f7,53,59),(0x422060db01aa0d243eae1,55,55),(0xc200cb1c320e47d30c692,56,56),(0x1fcfd99ee193ec926f304,57,58)]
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
theorem conclusion : AffineWireTree.Solves t270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N270

namespace W113Vega13.C00.N271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1367dbb9315c29427761a,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013802]⟩,⟨2,0x17f333a07257e69ab03e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x343e1631b4ced3f37c5a6,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x72651c40602c83af9652,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x298d6210fb0ef98865418,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,0xa7a0fb52db290c24eb66,0x110101000210,[.raw 2 0x35ddff7 32 0x13602733a233719350a34232f732d02265a23421a1a180a16120e0e0d01ff1b]⟩,⟨2,0xa1563f533df957d71c3e,0x110101001210,[.raw 2 0x35ddf77 27 0x13102053a05380a370535052f052d0a2302180416020e020d0f17]⟩,⟨2,0x2cb4a16b958ac16d0d5ce,0x110102000110,[.raw 2 0x35dffd7 8 0x13602013a020704]⟩,⟨2,0x15e1f68ea3ae7bb8ba93e,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0xfa9b15d1de771bdc5b42,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,0x10c7bf75f29f2507fa502,0x110110200110,[.raw 2 0x35d7fd7 10 0x1360222020706013a02]⟩,⟨2,0xa8822ee9b86290dbc3ee,0x1001010111201,[.raw 2 0x1f7757d 32 0x733a233719350a34232f732d02265a23421a1a180a16120e0e0d01ff1b013602]⟩,⟨2,0x6517e7c93065a4790ca8,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0x2b97ba4c835e8273c5ac,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t271.length) := [(0xca8d85bd07a7f711011b4,3,13),(0x8b3b21bb5eb4a3ad11988,3,30),(0x209755d51d88e38b3901a,3,40),(0x1b060855bc90d49feae8,6,39),(0x31d7a1e2c53f763b08e0,9,39),(0xa6be0392bcf4e2124d98,10,39),(0xa351d422781f83d1a80ec,13,34),(0x4a97741aba68b8de0ab60,13,36),(0x7647d43b8e3b258fa5f54,14,34),(0x1a081d350988e20200d8,14,39),(0x3f6e218ff2ad52c0a84,15,45),(0xb84adab69c7f8f9c31b8c,16,35),(0x2b6c38f7245080e1b0fe2,16,45),(0x18bd74771d368a06dc866,16,49),(0x66822965eb484cea86690,19,35),(0x7065d10acaed722e69734,20,35),(0x35357749cdec4f1a765ee,20,45),(0x3c3ce8142cf1ddbcc6560,20,58),(0xad3f4cf2e59dd8d4e12,21,39),(0x3bb6ccd9d80de6ae19dc0,22,35),(0x3821fd6e1e923f13922c,22,38),(0x2563b8c338327a6271f38,22,45),(0x2b789289e76827829c6a8,22,47),(0xc95e5d36ec0eb663192,23,40),(0x9b42adfb0b4bb302e6d78,25,35),(0x2374fde23bfa757ff7a64,25,43),(0x3d56a66447b965477d144,25,53),(0x11b47e08eec708e6610fc,26,35),(0x15982fc808852dc580d88,26,43),(0x4503361891b40a8daba8a,27,45),(0x239b5647fe94c7a867c5e,29,53),(0x93fb4b65deb6468e49052,29,54),(0x5293fc3cb9df76f9495c4,29,58),(0xfecf18b6899ed99ca9cb8,31,35),(0x54cea2e078a9b7e63a0e,31,43),(0x48849f806a0ae977d6ac,31,45),(0x705f77b4319a65e82c18,31,49),(0x366e3f1991c48c78beff2,31,54),(0x3dfab3faf0be611525e6a,31,56),(0x2f9d649f9759115c01250,33,45),(0x369907a88374992da08a,34,38),(0x259bcb2df8b589531fa8c,34,46),(0xa27f96f4656a2c83a5c76,34,52),(0x6c1f876adbdb17f207c1c,34,57),(0x2a7bc6507ef549878b860,36,38),(0x1fcc7ebce0c3368e192b94,36,51),(0xe43600e69ccbf58e8767e,36,52),(0x6803024edaf52ff9596,38,39),(0x3ab4821f7c1c3f3086b8,38,53),(0x2d5e274e04289aee18ea,39,46),(0xcf01ac478ac9791ad32f,39,52),(0xe37a7e76a19546709678,39,54),(0xc83492d9efa98d415ea2,39,55),(0xe3976c89ac63e6e3c16,39,57),(0x5a28d6f48335a7f16c89,39,58),(0x1cb188daf761c5b47ed,40,40),(0xf9ad7b0876b26d35e672,40,53),(0x462adb46ca5c62adb29c,40,55),(0xd92cadbf403eab277e8,40,58),(0x4b4d5f23ed43f0aacbf1,42,45),(0x524abad3e9b16742bde0,42,54),(0xb48f88f7c425258339f51,43,43),(0x1203056f612c504b2a9c27,43,44),(0x597aea9e7d53859cf1e96,43,56),(0x67dd771f8d9b8ed92d9c,44,55),(0x8a8a94267ea5b9d4df43,45,45),(0x74e9295cb44961bf58b85,45,46),(0x74ba5d51d64d863e06641,45,54),(0x347d44f72c6364e2b1e1c,46,47),(0x10d95c7909d3d968b213f1,46,53),(0x300e104133846187b826,46,58),(0x1916a8bf51f207a240454,47,47),(0x15a84334791d9bfa8641d,47,55),(0x3ec4af82a208c41781c1b,49,56),(0x831bd25a5e1add9547812,50,52),(0x9b1e63cbbbc99e1e31607,53,55),(0x22b01fd2af5837b6ad2cc,54,54),(0xf21d8e8544c4ef29c9a4f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N271

namespace W113Vega13.C00.N272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x39986a10a16b84ec22df4c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1a0d83234bc29037ec0466,0x110201000110,[.raw 2 0x35fdfd7 17 0x136021e391e2d01290a1a02190a17370d]⟩,⟨2,0x42160f8897e83cd8fd6a8,0x210101000110,[.raw 2 0x3dddfd7 14 0x1360201390138012d022302070a]⟩,⟨2,0x1dcb2df9704644edf973a8,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13902413714341433042a02f2231221341f081908100c0e0a0d01c317]⟩,⟨2,0x2e54e0d6561d38fc8e2b9a,0x1001200111000,[.raw 2 0x1f7f57f 22 0x1390237370a360a330a32042a1221301f160d01af11]⟩,⟨2,0x4d33eb4be1daeb2e0d79cc,0x210100101100,[.raw 2 0x3ddf75f 14 0x1390136012d0223080138020704]⟩,⟨2,0x4b7d20f50a4975a90396ba,0x110100201100,[.raw 2 0x35dff5f 28 0x1390136012d022308012a01290128012701261421141a461901af11]⟩,⟨2,0x3128f6c3b81b92745925ce,0x1001210110001,[.raw 2 0x1f775fd 32 0x1e13932377d327d2f02ac2d022a03290528321d78191e18140d03a919013102]⟩,⟨2,0xcfe162d16f45084b21866,0x110201001110,[.raw 2 0x35fdf57 32 0x1310201e13932377d327d2f02ac2d022a03290528321d78191e18140d03a919]⟩,⟨2,0x1a7c7e8db63d68812a774c,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x21a5b28387097a61c6b7b8,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0xa02c19ca3fa551bfa3c7c,0x110201010001,[.raw 2 0x35fddfd 12 0x13302013901320131020708]⟩,⟨2,0x8022d92521444a08c496,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013802]⟩,⟨2,0x7da5722e7b836b5b3a532,0x110101210000,[.raw 2 0x35dddff 16 0x13901360133022302070a0132020304]⟩,⟨2,0x14e0cb54c7a9b2a6ea605c,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,0x17662a6836a038874d47b0,0x110110200,[.raw 2 0x3fd75ff 25 0x1370205390538053505330a31052c0a230416060e14030f15]⟩,⟨2,0xaa49844b82298a3e2c0b4,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020138020704]⟩,⟨2,0x1a7ac7967fb11a591e4d84,0x110011200111,[.raw 2 0x35f5fd5 29 0x413714341433042a02f2231221341f081908100c0e0a0d01c317013902]⟩,⟨2,0xfa353749197f3712fb1c0,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13202013901330131022302070a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t272.length) := [(0x3f34f5cc22d6dd709bc6f2,3,41),(0xff15a7c576ebbefd54938,6,40),(0x1d8611174cf2d46579f320,13,14),(0x129e924e0a01208213e6e4,13,31),(0x22c79187e26a3546d8d65c,14,14),(0x371de114dd9e68b6ea45e4,14,16),(0x265a0af74697d761215f2c,14,22),(0x35304911ea8c9eadbfaae,14,40),(0xf6c9f2c5912a644a331a,14,42),(0x5934a177bde137af66529c,14,56),(0x27a2bd0e0c9fa28db720a2,14,57),(0x69ccec62becb9d5b87a6b4,15,35),(0xcbcc1cdb101cd7f4a850a,15,44),(0x1205cc0b4f0662af9d1af6,15,45),(0xd297da63e75edbfa4598c,16,35),(0xd224e45a8df450ce4ddd2,16,44),(0x407058ba4f89120a4f6baa,16,49),(0x338c10217890362990e968,17,35),(0xc28db8bc8ab5d2b8ccac4,18,22),(0xe1f7cc64850d3a40b9222,18,46),(0xc2f4205f1fd628f6a2eb2,21,53),(0x7d944080adaafdc9247e6,21,57),(0x1974ba9b3faa9309857838,22,22),(0x2a7ddd3a8e2de1b121994a,22,45),(0x2d3f1a186151e0bc3753e,22,50),(0x38defd05adcb231409cafc,23,25),(0x2ccd9cc8139b4f4cad38ac,23,35),(0x304fda834b6ba5775d3548,23,52),(0x32b116fb9835bd3a2aae5c,24,25),(0x47e5d3011d603bc5613a20,24,35),(0x3c21b212fb496eb8fd3912,24,50),(0x4bf6536c93efc6513c2fb0,25,25),(0x11f1bc163f73c2b0e2648,25,39),(0x599230a0b8fc152e5ce30a,26,43),(0xc7aa834e4fe5b8190ef236,26,44),(0x78a12708dbc271e27f3050,26,45),(0x47a963e06c9e7cc6657d76,26,56),(0x1e350e114103c53f0749a8,27,55),(0x260e52194bde751b99918e,28,47),(0xc2f4205f1fd628f6a2eb2,29,53),(0x27a007bb86846792f5c1f4,29,54),(0x990512f7337786608c1b0,30,31),(0x3e407a5a80e8ffe49a948e,30,49),(0x21f1a6a18524c0d8cbe726,30,55),(0x2ef26ef482ecff2504baf0,31,31),(0x30533a15b6005c53f56048,31,32),(0x2e092cd3350da3a17e82f4,32,43),(0x467639a7a090905f2166b4,32,44),(0x93c1a5b844f5a16bc0b688,32,49),(0x7007aa817d45276ac6a406,33,43),(0x326c47c5b766df242d8660,33,49),(0x2e0218b59fc09c5c007d26,35,39),(0x1d41713bff4b50f09494bc,35,42),(0x12d3eb53ab40189904a89a,38,45),(0x634bc4b9620407accf25f,38,47),(0x2acb5325c866a2dbb62d,38,53),(0x3080849b47692d0896d4ab,38,57),(0x2de15a8d7050dcdb1c47e,39,46),(0x43c8fc41ba4032cc7ecb3,39,52),(0xb318b28150e1d0c47fb21,39,54),(0x22c5cb7ba97ec6d4659f8,39,55),(0x193ed56168b3454f195dfe,40,45),(0x36301a2ce3c40a5ce38f8,40,46),(0x1de9e9489d5769f8d7aec,40,55),(0x6e031cf252d9845a11e41,41,45),(0x1086e423147fc7e749c10e,41,49),(0x1779f4d89f9afc686b1306,41,53),(0xe76bece50485d5489871f,42,46),(0x43e50c3e6e887bdcefaf7,42,52),(0x14b4247c348c1eccacd8b0,42,55),(0x44586710a0361550aeb9fb,43,43),(0x123752af3b21386f15074e,55,55),(0x359d66c297a2ab22a56e1f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N272

namespace W113Vega13.C00.N274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a2230b7b6bb5d4dda0a2a,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x54815e57080a61a626bb0,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x2b43be3e2680e31d81983c,0x110101000210,[.raw 2 0x35ddff7 23 0x1360205380537052e0a2d052c0a2304190418020e0a13]⟩,⟨2,0x1e80d58763d63056c4e174,0x201001010011,[.raw 2 0x3f7ddf5 30 0x138027d2f02ac2d01af2c012a0c280527072602ac2301be103c0e068715]⟩,⟨2,0x146cffd5ce5ee1b491ce08,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x20102696604b0c3690896,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x305f67bae5aae0167e28c,0x1101001020011,[.raw 2 0x177dff5 10 0x138020c04012e020704]⟩,⟨2,0x143379044b312514206b2c,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0x6c4d0e6eafb4f72de0a46,0x1001010111201,[.raw 2 0x1f7757d 23 0x5380537052e0a2d052c0a2304190418020e0a13013602]⟩,⟨2,0x9b48ac261ebcbc237178e,0x110110001201,[.raw 2 0x35d7f7d 25 0x12d020538053705360531052f052e0a2304190418020e0a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t274.length) := [(0x363803e501cda08b3d3bd0,6,16),(0x1f5ce6ddc9baf800a90e1c,6,39),(0x14c9a0c502306ef30685a,6,41),(0x71c528607f1fd01cbaf68,13,23),(0xd7e46c2eb6c62d6c12a84,13,25),(0xc4811187489879ec2918c,13,35),(0x2a58611bcbeed8353fb56,13,39),(0x263c39099c9d0a8446280,13,40),(0x1183f4e2c9ff4a522163d0,13,55),(0xaa97ce7fc4557906ce430,13,56),(0x2e0c3f2a19ef83182a524,14,16),(0x12bb9fb28171780b34a184,14,34),(0x1bd7f8e27fb668144a247e,14,55),(0x5ee552e146a137e3d6d56e,15,44),(0x4cbf56f32aa443fcbac984,15,45),(0x419664ad6caf6bdb2a76bc,15,55),(0x1b70916fddf1c8008ea8e4,16,25),(0xa57f32b6bad95139eed130,16,35),(0x2d46123e6607d6a6ac5a72,16,45),(0xc24c9a1abd89f2d4b87b8,17,56),(0x228560958d00eeaa63d71e,18,56),(0x103a74a790489131bda414,19,35),(0x23047ebcf9449a9ca7f08,19,45),(0x57c00af9ec873a6e2c6d28,20,35),(0x1656615e5a2ce6c13dfc,20,38),(0x1fa5a19def303451fc331c,21,53),(0x13372de8dda67d29a41e20,22,22),(0x426f4ddc452672389f0f0,22,24),(0x143881b37ea2614a4f7d8,23,29),(0x2d4d40f4b98e326b34e1f4,23,34),(0x7630525b45630b4278e,23,38),(0x3a95b2d0821bd26c96eda,23,45),(0x1d7559b21f9beaa831b414,23,46),(0x4c256de257ecd595c1f68,23,47),(0x35d19058b8c7b8dfa08e40,23,51),(0x116c7f5dc347bee5344b44,23,52),(0x1c5ae9837d532d49e34c7c,24,24),(0x1998e86768bfd95692512,24,40),(0x26b4b49249ad8cb0f102e,25,38),(0x10bbc3922e776b5e0f59c,25,39),(0x124d222eeb1ed5372069c,25,40),(0xa0763139f672c1bc6b5f80,26,35),(0x2ccf65bf7af17069f9bbe2,26,45),(0x196b2a86d76afc83164c00,26,55),(0x5b57794c57490da206043c,26,56),(0xe97231e897a6ae0f6348,28,46),(0x83c5beb06990ac5a0b144,28,51),(0x308264cf22677d8770610e,29,53),(0x2f080685504dd36fb19628,30,51),(0xdb8c3ea726067d1dd7dec,30,54),(0x228a87a9e7f98a591cafa,31,40),(0xe0f3decb8d756444942d4,31,51),(0x45f1f6afcf69652e7500a8,32,36),(0xb13294ba5f48cbb1ff070,32,54),(0x22775849f3dd33fdd82988,32,55),(0x2fbc02dfbc16b46fe15374,33,35),(0xa32a492ee929bc4c64102,33,45),(0x1a0e55116906932fe8bcb2,33,47),(0x128b42c70488b348382176,34,38),(0x994cbc699b667f25ccee0,35,41),(0xdfe072575051e66d655a6,36,38),(0x15ab43507e21137768c6,38,39),(0x3627bba5b810a1c9fbc69,38,53),(0x8c57606aa6350466f58d,38,55),(0x84cdcfc39938fdcfc9763,39,46),(0x99447291b0c2bb6818604,39,49),(0x3aa2169810796a2ae666e,39,56),(0x1595f35bb3f1f2461b9d,40,45),(0x4ca5bad3dc83f2bdfb8d8,40,46),(0x23c78a2a41164efe16af,40,54),(0x78a435e7b9eee45424461,40,56),(0x2378b3dabe462ab1e0cfd,41,45),(0x46671dd750892752bbc1,41,53),(0x5af107aa230171476f7e,41,56),(0x297fd68d2254b16059615,42,45),(0x4d1ebaa44dbf55add8f1f,42,47),(0x23bd5ef945fcf62e6973a,42,51),(0x166ec40233de0c8ca3bdbc,43,44),(0x18359bcee939fd92debbe,46,46),(0x9f278e2b900b8debaf9557,46,53),(0x16c721e3595f96b06af9f4,47,47),(0x7be300fa8cdc302b02ef3,55,55)]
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
theorem conclusion : AffineWireTree.Solves t274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N274

namespace W113Vega13.C00.N279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1340f098f596387559e202,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1316aa047b097371243736,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x154ec6ed88002b71d3f6c,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0xbad959a4dc884da6db2ae,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x436b9a0a45e5ffffd68c,0x110101011200,[.raw 2 0x35ddd7f 8 0x13c020604013202]⟩,⟨2,0x9f504eeeddfe13ea603ee,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0x8bd621db9f7aa38789860,0x110101010200,[.raw 2 0x35dddff 8 0x13a020132020304]⟩,⟨2,0xe0c4cb467d12852512af6,0x110110201100,[.raw 2 0x35d7f5f 23 0x1390207040337013601350132012f022e012b02190411]⟩,⟨2,0x5c7d140156812252a99e4,0x101201010001,[.raw 2 0x377ddfd 21 0x13502053c053805310a2404190216021402100f11]⟩,⟨2,0x3495082ea08cb7d4c7088,0x101201010011,[.raw 2 0x377ddf5 8 0x135020104013802]⟩,⟨2,0x17b06365cf60cad4347faa,0x110101001210,[.raw 2 0x35ddf77 23 0x13102053c0535052f052d0a23041902180216020e0a13]⟩,⟨2,0x1506a9158d8095ffe6884,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x55645b4fcc68462deedd8,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013802]⟩,⟨2,0x3057e3e1ef6fea089584,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x17844e59f7344f77388e8,0x110100021100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x8bbf2bdc3596d3184b14e,0x1001010110201,[.raw 2 0x1f775fd 23 0x53c0535052f052d0a23041902180216020e0a13013102]⟩,⟨2,0x33899e49b318959fee8f4,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t279.length) := [(0xeda95c2aa72c74355b55e,3,40),(0x7903ccbed460a7a70772e,3,41),(0x92a03fe229e2897a3dbc,13,44),(0x1179a98608e535bad72cb8,14,16),(0x3bb9d38d32581beec6a3a,14,43),(0x3a9c9e353e2d31f067b212,14,55),(0x791b2fe5af5875e43b298,14,57),(0x2890b14781bdc65400dcee,15,45),(0x9182a72d211c982e4c6b4c,16,35),(0xb69cfd599f660c6060a82,16,44),(0xaeea1557364525f9eec46,16,45),(0x181f8ad2f45a0cc4a0910a,17,44),(0x1077e69e5830e0fc6608a,17,55),(0x1ea0cffd3151f7c75f3c72,18,60),(0x114d2396b24f2ee448fc10,19,35),(0x6eef179333b1fcc959722,19,44),(0x2df1f663a5b42257ce458,20,21),(0x473972723d37907ccaa3c8,20,35),(0x4db15fcbc019231a8863a,20,45),(0x8c4ea050e45aa51056de,20,59),(0xe62eee7cc94ba77e74138,21,25),(0xdcfc1fe06ad4fcaa8122,21,39),(0x2e9972209d2e3b17971efe,21,53),(0xfc4a7da048408b0bf8e74,22,22),(0xdd06fe703181b3de0248,22,40),(0x2937706bd7ce2408424a3c,22,45),(0x715d56219a9d60705ab8c,23,25),(0x2653b09f40af690a2b05c,23,29),(0x15746d632102f2c950ee36,23,54),(0xaf187f8f6632606af2d48,24,24),(0x7d8933986c8582d48076,24,40),(0x21f69c28d45e4005faeaf6,24,50),(0x49872fec721bf55c538a,24,53),(0x1635feb9db779f6ec4e180,25,25),(0x19940e893698842ab20ee,25,39),(0x23224899701ee65e4f9912,26,43),(0x3cabc71be6aa6b155f63c4,26,53),(0x11e741188365dc406fa48e,26,55),(0x591d527f8110a32af914e,27,53),(0x13dbd512f37025ac084f5a,27,57),(0x3879e5a8db151f3437baca,28,53),(0x170854e8007a0123f7d46,29,56),(0x145ff566b6cc495a7f6592,29,59),(0xa083cac513eb51a9f6050,30,54),(0x11fec620f2c84300f4c3a6,30,55),(0xce51f3f8a97c73fab648,31,31),(0x19f8538e69e32dda1a72c,31,36),(0xb0d3f848d46b502eef23e,31,51),(0x24bdba102337b06dd9d97c,31,54),(0x5c9250e2b2ce47de99dd64,32,36),(0x61dec079d4844ef5fc8c4,32,47),(0x48fe544c0518738feb570,32,53),(0x19f14dff66f49471390c9c,33,47),(0x60eea7f2b55f003a6eeae,33,53),(0xe8521bd53773c534dbb0c,33,57),(0x48b3a863662c9c6d92c58,36,38),(0x1ace01bd2a434e629a2c,38,53),(0x1e446d8065fac51aa1fd2,38,55),(0x4bd25ba145f242ebfe089,38,57),(0x5cad76fb8f1fd5624a8cc,39,46),(0x15dbda2276d635b4035e1,39,51),(0x7caa4a1ec042dfb791b2f,39,54),(0xfe3953e078294edfb090,39,55),(0x3dacb9fa0a237da594018,39,59),(0x53df4ca3b56cd3a532c8,40,45),(0x26c1743deb62aadbfeb87,40,49),(0x2a1a17465867d37da7a05,40,59),(0x24bdd0f0df1d0e0f5d30f,40,60),(0x113481785f6548ab13919,41,45),(0x4af64e97ce787c8c8e9a5,41,53),(0xb685029f5e2554b1bb6e,41,59),(0x3c992d375a9320caa6177,42,47),(0x198af3ee02a579ee72623,42,53),(0x494953a8c938be8da70c01,43,55),(0x1cdfaec00ab126ec80a56d,43,60)]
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
theorem conclusion : AffineWireTree.Solves t279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N279

namespace W113Vega13.C00.N280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x69000d191c4d5b9e9f8,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x7b30145f3f79ccbca96,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0xb6070806ac371631442,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0x3ffd8e9101f75077506,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x30d11a831f1698f9b74,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x54a2639e5ba92902628,0x110101010200,[.raw 2 0x35dddff 8 0x13a020132020304]⟩,⟨2,0x2722758434ce79e1154,0x110110201100,[.raw 2 0x35d7f5f 29 0x1390207040a3c19370a360a350f2f0f2e052b0a23021d041a0e192817]⟩,⟨2,0x62654ec713c086fd550,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013802]⟩,⟨2,0x1f2ea917192347fa350,0x1000100210100,[.raw 2 0x1fdfddf 23 0x12f02023c013b01340131012d02230222020902030213]⟩,⟨2,0x77ac68140ab340c2818,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x41414c281fe3c5cf88,0x1001001210011,[.raw 2 0x1f7ddf5 29 0xa3c19370a360a350f2f0f2e052b0a23021d041a0e1928170139020704]⟩,⟨2,0x217ca5caca24ab37ed8,0x110110001102,[.raw 2 0x35d7f5f 27 0x12d020a3c19370a360a350f2f0f2e052b0a23021d041a0e192817]⟩,⟨2,0x1bb0fa21281fa6d862,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0xe2ffdae016254360da,0x111011200011,[.raw 2 0x3575ff5 12 0x13c01390134020708012c02]⟩,⟨2,0x159bc12e2f961eca67e,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t280.length) := [(0x109f65a158c7fe5e7c4,3,40),(0x126fa96a14ab5814a2c8,13,43),(0x49b7ab2dc13e12e1816,13,44),(0x7a24818c608fc419aee,13,45),(0x226d7fd0b73f62fd127a,13,55),(0x2909fd4aa31a7b970230,13,60),(0x182c0748108e493efc,14,14),(0x19258e9f51f0f90891b8,14,35),(0x51be15908e8856bf716,14,43),(0xc428c22790947af17ae,14,45),(0x5b52c0db22096403da2,14,50),(0x87274c1d6edf1882ce8,14,55),(0x8ccc19a9805b735626e,15,43),(0x7b340dceaebf133d182,15,45),(0x10ead3f79f32a78c4390,16,35),(0x3c29315fdbcfb53d5e8,16,45),(0x91e5cfbc2fe7af73b3e,18,43),(0x42d602d6dd2a075816e,18,59),(0xbe9e2449f350129d0,19,47),(0x7a34547bd0aa4c0a00,19,59),(0x43670f09e566e174e28,20,54),(0x90cc332a8e2506698a6,20,57),(0x5816322d35dd0f36764,21,53),(0x1bd8d782cf9ce94d91ae,21,60),(0xe5effa9e74a3aa0f7b2,22,45),(0xe9f8f173d4211cdcfd2,22,57),(0x3cd92bc65c1b5ffbce0,23,25),(0x75334102a12a86f8c8a,23,46),(0xcb58a1810ebdfa4d004,23,54),(0x4726df5393d09e7e894,23,59),(0x1054e5288fc0d255fb6e,24,53),(0x29491f0e1c9a37a7ab0,25,25),(0xf7f2bd0ace756b59d0,25,44),(0x1476663a87e0fb893ee4,25,53),(0xd0fd62cc21eb4834410,26,43),(0xeb68b723f019b535662,26,53),(0x1685bda86f476f7f009e,26,55),(0x2c0e44ee02c8c08660de,26,60),(0xcef44f5df7210d8da4,29,36),(0xcc6e0bf4a361b7c9a20,29,49),(0x1cd7fe6823493bc2f4cc,29,53),(0x7f14050c128ce2df126,29,59),(0x13cee80e20d4ac7870ec,29,60),(0x41f156b8e87b4ae0d8,30,59),(0x29509cdd005b9c4be1a,31,59),(0x9828b1b790839f816b8,32,36),(0x69379710121748fa5fa,32,44),(0x642c570054153883cdc,32,45),(0x5d2e75371610d8bcb56,32,49),(0x1c36146cd803b9f3c470,32,53),(0x9158bd5ced17e7989b8,32,55),(0xb3d572a0164ebd9de18,32,60),(0x4e85290a719e7422a8e,33,44),(0x7814bb4b228850a8208,33,49),(0xf740ec96d908b8e942a,33,53),(0x496fdbf1bcc94452818,33,59),(0x365c637927be77aefc,33,60),(0x2caf5753193dede5e00,35,39),(0x19bcb8faeefe1a04a1dc,36,51),(0x6ebd9a060eb52eb0ac,38,53),(0x9aad0a30edc5114d9d,38,55),(0x83c642756b7b667e1e,39,45),(0x1f51fce209af552ba2b,39,46),(0x10c754784a2b343ef59,39,49),(0xb115677c04396c4abf,39,54),(0x203b5017c303101f727,40,57),(0xa635a024c6a79e05bc,41,44),(0x16e46a6e15b973d1baf,41,53),(0x166cd8d3edbbea69307,41,59),(0x13bcadab06695928ebd,42,47),(0x286460767abf0aa8232,42,54),(0x53ab4298f91d0a52701,43,43),(0x1751d6e3d8024e755b10,43,44),(0xe4324c7e6a379aeb8a2,46,53),(0x10d8729072cc7c3a6c61,46,60),(0x5c5daea64ac3d5f7777,47,47),(0x183e93e73b0a7bbff03,52,55)]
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
theorem conclusion : AffineWireTree.Solves t280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N280

namespace W113Vega13.C00.N282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d9961d69ed034752,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0xf41f02780de02b2e,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013802]⟩,⟨2,0xa1252b5de7c8540c,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201340207020306]⟩,⟨2,0x3c3127d3927e3b64,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x18261f24b71b64f84,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0xc909b1b37a8c983a,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x10417f0f1b12e0586,0x110110201100,[.raw 2 0x35d7f5f 19 0x139020704053b0537052c0220021d06190f0d]⟩,⟨2,0x17d3f22c86ebe564e,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0x15143dd3cbabdd284,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x4d7836e7b5861666,0x101201010001,[.raw 2 0x377ddfd 8 0x135020138020104]⟩,⟨2,0x316e2a2a5a733016,0x101201010011,[.raw 2 0x377ddf5 8 0x135020104013802]⟩,⟨2,0x1a1c38dcfea7d34b6,0x110011001211,[.raw 2 0x35f5f75 8 0x13c02012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t282.length) := [(0xa96f4cee7dea935a,3,38),(0x7d3dcc2c5ca41a10,3,41),(0x1844200be5037293c,13,43),(0x1beb926660b32abc0,13,44),(0x2b15a68588e3c7fa0,13,45),(0xe48aacbea6adace2,13,53),(0x4095bb975b721e6da,13,55),(0x5aa8b5a0feffa6ec,13,57),(0x11ea9ebf2df1f8bdc,13,59),(0x672a952fbdec2b9c,14,35),(0x41c373aff41c260,14,43),(0x2b71b0ffafcedcf7a,14,59),(0x1e94bd07d3052c3f8,15,45),(0x15cb6267e55d25042,15,55),(0x3bee8fc4bb7f0bd10,15,57),(0xf311bc55cd8860e6,16,45),(0x18794d2beae4d3f2a,16,47),(0x817e77e29ebb22e2,16,54),(0xad047c43fba2d6c8,17,43),(0x6acd8e7ffa15fc3e,18,55),(0x10e7885b99400f82e,19,44),(0x2a1ea2fa8d393b9a,19,49),(0x18d86ab0d066704e8,19,54),(0x6f751dca655754b8,20,49),(0x1a104ce20ddb8e120,23,25),(0x60589f472097310e,23,46),(0x135b2fba28f530f68,23,52),(0x1987989e9489bd0ec,23,54),(0x64f80647917903c,24,25),(0xdb7172ee7fc62068,24,43),(0x3419f481fc9c97b90,25,25),(0x23b59c41b971e45a4,25,31),(0x1bead193648931cd4,25,33),(0x99964bb824f59e7c,25,44),(0x137f516d5148b762a,25,53),(0x369199564228b57a8,25,59),(0x412d06863a018e928,26,53),(0x19b0183181393fbec,26,59),(0x44c783b703f9170e,29,49),(0x5c3092151ea51106a,29,53),(0x952e87ac6ae4e32a,29,57),(0xea933255e2b41890,30,45),(0xa3eab901abb77736,30,59),(0x33ce3be976483bd0e,31,46),(0x2d53b27c9b27e440e,31,51),(0x34415f47bad14b7a,31,54),(0x225a631ea79c83ac6,31,60),(0x41ac19aff2b2c86d4,32,53),(0x156d304812f30cab6,32,55),(0x4bad2d5170c9dc58,32,59),(0x1972c58dc5be2ab30,33,36),(0x2c833cead2aed5400,33,53),(0x4339dd29033ab5688,35,45),(0xe95df441f7f387a,35,55),(0xc331d80f950365bf6,36,58),(0x260ef4f88a9f0905,38,59),(0x18de46f0d39eaec4,39,44),(0x725d60724d496011,39,46),(0xc5eb5ffb145abd7,39,49),(0x7c8dca5140deda1c,39,52),(0x20013454241cb533,39,54),(0x372546e217d1fc58,40,45),(0x2f4e9435f90d296,40,55),(0x9050953398249a4,41,49),(0x794a55ccb6627776,42,54),(0x18cde7f6474d6e89e,43,43),(0x6731d419ef65a625d,43,44),(0x4ae19e4bd70bf9558,43,47),(0x8800cc4635f288b94,43,55),(0x2b7fedd5901ad76d6,44,52),(0x2a15d9cdadee0223c,45,57),(0x33d69b60e69ee0192,46,53),(0x2af410a8ffce23d6a,46,57),(0x5d48175016dd885d,51,51),(0x29b37576df93fbcb1,52,53),(0x1b586ef5af45f5b41,55,55),(0x9d9fee7e624be204c,55,60),(0x10fe202d026898505,57,57),(0x732156c22677abbcb,59,60),(0x598998600fab3f778,60,60)]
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
theorem conclusion : AffineWireTree.Solves t282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N282

namespace W113Vega13.C00.N283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x12707a0578b3a209d7ca6a,0x110201000110,[.raw 2 0x35fdfd7 19 0x136021e3c052d01280a1f0a1a02190a031e0f]⟩,⟨2,0x232016c3190b9182f69762,0x110201001110,[.raw 2 0x35fdf57 28 0x13102463c193b192f782d032901280a1d0a1a261914180a1701aa17]⟩,⟨2,0x1942d1235c4f0f755f13f8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x2463dbe501060f94c9f966,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0xa3c14e89be0a36c449eca,0x1001210110001,[.raw 2 0x1f775fd 28 0x463c193b192f782d032901280a1d0a1a261914180a1701aa17013102]⟩,⟨2,0x333e2ba88fee751187fbf0,0x110100200100,[.raw 2 0x35dffdf 23 0x13c0136012d022308012801270a210a1a181946033c0d]⟩,⟨2,0xef6dbfc251e6d031a2ae8,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x871aa5f569829bd63b362,0x1001200111000,[.raw 2 0x1f7f57f 21 0x13c020304193a05361932052d0129141f0219370f]⟩,⟨2,0x3adaed73d6bcc8e949afe,0x1001210110000,[.raw 2 0x1f775ff 25 0x13c0207040f3b0538053705330f3106210a1f021c02122d13]⟩,⟨2,0x105ce0c3bfe3795283291e,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013802]⟩,⟨2,0x907177300582480c9bcaa,0x110110200100,[.raw 2 0x35d7fdf 29 0x13c0136012d022302070a053b0a370530052e052c0221081914031411]⟩,⟨2,0xefc727ae52e3283a2602c,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0xdcaf81b88a5cb1dce8468,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0xc975ccea52b206c02e28,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x833325dd6541da851869e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x1c3ee8ea4a451b0f91f90,0x2111011001011,[.raw 2 0x3575f75 8 0x137020704012f02]⟩,⟨2,0x510ba88213f06bd807bd2,0x110210001111,[.raw 2 0x35f7f55 10 0x12d020104013c020604]⟩,⟨2,0x54b6c937cb2580973a7fe,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13202013c013301310223020702030c]⟩,⟨2,0x2d42b27d81e684723713c,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0xa630c723acd7c56dd150,0x110201001111,[.raw 2 0x35fdf55 25 0xf3b0538053705330f3106210a1f021c02122d13013c020704]⟩,⟨2,0x25852bdd2991b4e281d2a,0x110011200111,[.raw 2 0x35f5fd5 21 0x53a0a330f321e23041f041e020d140f013c020304]⟩,⟨2,0x6ac3b0a79dfe6a5fed20,0x110211000111,[.raw 2 0x35f5fd5 21 0x193a05361932052d0129141f0219370f013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t283.length) := [(0x2a655801e7807a68617734,3,38),(0x18dee0c65e57503334f9e0,13,14),(0xb7c2aa864478c70ba3222c,13,35),(0x62a46bd62629001263a8,13,39),(0x15f4242f5e70a6ad6cb792,13,55),(0x7155610d8e451e5606838,14,14),(0x1e036bef6cde50463f0a44,14,16),(0x39f7577c5fca7712b43a8,14,26),(0x9f5580646495865109bb8,14,43),(0x2ad6666fc2eb5bcb237e3e,15,43),(0x1674bcce306aef7b5b98e,15,44),(0x222aef4284d4cafa80ff64,15,45),(0x29acdf839150c3cd275644,15,57),(0x286803c8c33e99e6de43b8,15,59),(0x7a9fe98239017c6360e0,16,43),(0xb80849d8e61a22e058ac0,17,43),(0x1d86da0f9c822a510e90f2,17,47),(0x373e04587871274dbb974,17,59),(0x23acc24a6d2142a3de3b3a,19,58),(0x140738901489afc1b19944,20,57),(0xb80849d8e61a22e058ac0,21,53),(0x1324e4f0afd220121888a2,21,60),(0x127603738ab82856130fa4,22,45),(0x1511a6db8abbce7e6bc06,22,57),(0x3836c911f6c862df4ed18,23,24),(0x5b2c0099b9bb09fef75334,23,25),(0x382afe7ed36c847db7a30,23,53),(0x16b3e80abef2ef389228a4,24,25),(0xca05c5edf1871a331ad20,24,30),(0x18fc4792f3f963a7988d2,24,39),(0x1c08b378060013433d6bf0,25,25),(0x1bf803fae7b0eb0f64952,25,38),(0x49839ffe3527efee5511c,25,39),(0xeaebdb9fc3ea61fa7998,26,39),(0x171113639bd866b157e6aa,26,45),(0x36d5b29e9530e274ad05d2,26,53),(0x56c6801fc01ae3a3ce91e4,26,59),(0x13cd2666851d22e0a36642,28,53),(0x351970bfc6cce56cd8f054,28,60),(0x7f2348bd82fe2f0968350,29,31),(0x3c9bf19f574d8cc436adc6,29,53),(0x1984ab63e2840f3ea7a600,29,54),(0xf03ce68d0f498b6f5e0c0,30,31),(0x1bb6cd7a6d3899bdfba88a,30,54),(0x138570c00fddd9eb4fcdc,31,31),(0x392c6f64dc26fe52905d16,31,46),(0x9d7ce603ed3ca7b92ca8a,32,44),(0x3ca45b0ddbeb9086225880,33,43),(0xb8737e0d9f81c68eba8f0,33,57),(0x213ab6c034c4c701f1a25e,35,39),(0x2efcab46c9b599d023206,35,40),(0x3cf6fa270cf263f17c73c,35,41),(0x59d1299fd5f756b9bd5de,35,42),(0x67398b47d291156ba647,38,44),(0x17ea6ab984c6f9e9291ba2,38,45),(0x4199e05c05cd7b82f4dd3,38,55),(0x1e019741b7fc0233035944,38,60),(0xbc2bf25759e8d30b023c,39,46),(0x4cc101172b385defe8563,39,52),(0xf5b038aef60b783a43566,39,54),(0x5e52c0493afc1420a8531,39,58),(0xb710bb9911459e1d909ff,40,45),(0x5a3c786739f23d81927,40,46),(0x31a7411092b7e3d983e9b,41,45),(0x2ab58b1f70c24ebd8d70b,41,53),(0x9c54a8fd5c4ec4729e628,41,54),(0xcad7c8ec7a8f899ea35d6,41,58),(0x910d10ed7d40758b550f4,42,45),(0x6b3ca799ecd609f7b471e,42,46),(0x52026898e19d1158f2826,42,59)]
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
theorem conclusion : AffineWireTree.Solves t283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N283

namespace W113Vega13.C00.N284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x10561d4f9fb6e213230e,0x110201000110,[.raw 2 0x35fdfd7 25 0x13602233a0a33192d192c012901280a1d0a1a0e180a175515]⟩,⟨2,0x1c2874abefb2eb27f4,0x1000200111100,[.raw 2 0x1fff55f 16 0x12c02013a013801360135013402070c]⟩,⟨2,0x2456b6f5cb16645d85fa,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0x43482e9f5457f301ec,0x1000200110100,[.raw 2 0x1fff5df 16 0x12f02013a013801350134013102070c]⟩,⟨2,0x75838a11a2bd0f5f1c8,0x110101001120,[.raw 2 0x35ddf5f 12 0x13102013a0134012f020708]⟩,⟨2,0x517efbc2f493725cf06,0x1001010111021,[.raw 2 0x1f7757d 19 0xf3a052e052b022102190218040d0f0f013602]⟩,⟨2,0x3ce0ef8aa43ca43c114,0x1001210111001,[.raw 2 0x1f7757d 25 0x233a0a33192d192c012901280a1d0a1a0e180a175515013602]⟩,⟨2,0x3078f8b6ed1c8a39c762,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x23ceb06de6cf1d96440,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x2a67fb4ec6c04d8bb72,0x10100211100,[.raw 2 0x3ddfd5f 16 0x12e02013a013601350223020c02070c]⟩,⟨2,0xb9f7bca2b4f00d5d066,0x1000100210100,[.raw 2 0x1fdfddf 33 0x12f0201e13a01c8343230322e05280327022602de23461f141e1e1b320702c519]⟩,⟨2,0x17322ab14439d3a5336,0x111211000011,[.raw 2 0x3575ff5 16 0x13a013801360135013402070c012c02]⟩,⟨2,0xa82c7cd731fff4fb46,0x110101210100,[.raw 2 0x35ddddf 35 0x3236323305a32f192e192b0d29022605ee23048820028e1b0a1901820d0af819013a02]⟩,⟨2,0x4259b1a08f84a412254,0x110201000011,[.raw 2 0x35fdff5 26 0x13a0136013306012a01290128012701261421141a461801af11]⟩,⟨2,0x9e0fa0f02eef8807e50,0x110101010002,[.raw 2 0x35dddff 27 0x133020a3a053505320531052c0a23021f021a02180216020e1417]⟩,⟨2,0x327d9507fa4207d641c,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x63ff1c04acb2e5730e6,0x110201010001,[.raw 2 0x35fddfd 21 0x13302373a373601270a1f0a1a20180a140a136911]⟩,⟨2,0x1158a734d418fad0ef30,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a0134012f020708013102]⟩,⟨2,0x48787fe31a6a4ec5b1a,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x24441f9912c07cb53fe,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013802]⟩,⟨2,0x13cbc0dd81c223b47fa,0x1001210101110,[.raw 2 0x1f77757 21 0x373a373601270a1f0a1a20180a140a136911013302]⟩,⟨2,0x2a7792752ab8ae7e848,0x1001010101112,[.raw 2 0x1f77757 27 0xa3a053505320531052c0a23021f021a02180216020e1417013302]⟩,⟨2,0xa55109de4486a53d5a,0x1001010201011,[.raw 2 0x1f77f75 35 0x13a023236323305a32f192e192b0d29022605ee23048820028e1b0a1901820d0af819]⟩,⟨2,0x15f427973ea19ad1a22,0x1011010201011,[.raw 2 0x1d77f75 23 0x13a013801340601360135012f012b022302070206020f]⟩,⟨2,0x54ba910d0adfb1335a6,0x111011200011,[.raw 2 0x3575ff5 18 0x13a0138013601350134022302070e012c02]⟩,⟨2,0x2375f6a241e915492a6,0x1101211000011,[.raw 2 0x1775ff5 14 0x13a01360135020c02070a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t284.length) := [(0x3fadef4998c25c4cb48,3,39),(0x9f7d1559f949177bd64,3,40),(0x11801f65a4f33b4eb4e,6,39),(0x7c1eb5ee6fc2f38757c,7,39),(0x836cffad6013b4172bc,13,35),(0xb80796c49df22b8ff8,13,40),(0x5477289e7b7b90c02cd0,13,55),(0x41d192474c2b3fba595c,13,57),(0x25dc6a42eeffdf530cb4,14,14),(0x928cb94c80789e30748,14,16),(0x7c347ca0be9ba1c6970,14,18),(0xa2e96fdd12d8b404b18,14,31),(0xaceab94af43286a9954a,14,58),(0x1a58b4b2c6691f2afa70,15,43),(0x1bbf080be962d9089cec,15,45),(0x7a23d2407b4406b7108,15,47),(0x2966c83d91db4a571fdc,16,35),(0x141ccae7e1ae989d2be4,17,43),(0x91ce087dda6487a716e,17,47),(0x1692edd87cc8eac4898,20,35),(0x182c88dea8c3c7d53600,22,45),(0x52895422b7367b982e0,23,24),(0x1ec8af837dfc0a3e2a08,23,25),(0x51a29a942731b6a33b8,24,24),(0x1449fd5f6366a39b10e0,24,25),(0xecd0d450bb322b09f00,24,28),(0x11f1258822a358c4430,24,39),(0x1942a31a6ca80b690da,24,40),(0x36dfd4711e992e4881e,24,42),(0x12fbe4f0d660e1d89026,24,48),(0x2c86299e15eb73ba5b64,25,25),(0x1648f6bbff53eff2f054,25,53),(0x14b39056c2b45dacc2f8,26,43),(0xb5be416ada3302e0530,26,55),(0x35b4ab1a6c83f24e6c3a,26,58),(0xccfed43abce2f07a45c,27,53),(0xcefb4387612876dd2a8,27,54),(0x5392709bb65f8d103b6,28,45),(0xa67b938d4a340c8b704,29,32),(0x1b1e3bd9c029e97caa3e,31,54),(0xde4b6f6806e0c25252,32,40),(0x24724f5ff5815b4a5d7c,32,45),(0x621c5aee65368b0ddc9a,32,55),(0x4115798a92f402108220,32,58),(0x3abbf41224eab6c2c32,33,43),(0x13ed659569f53238f2ec,33,45),(0x2403b60676c6941926ec,33,53),(0xc42bff3eb5293cd3c90,35,39),(0x6763afe38d7c6264b16,35,40),(0x29c68382d28d23ab710,35,41),(0x488873ef5fdb051db7c,35,42),(0x22734e0ecebe7b79081,38,45),(0x5c691af74cb0a31dc09,38,47),(0xec4948808530eee828,38,53),(0x3047d427f70936640d7,39,46),(0x73610ad81e7e041c482,39,49),(0x614a54321cbb88469a0,40,45),(0x99a2c5d4f6990421d7,40,46),(0x50d4d7403ad7db718b,41,51),(0x48a5a69249f3cfa4c11,41,53),(0x4512adab99d96aa445f,41,54),(0x2c5c952044bc6b20913,42,45),(0x8bbc06db21bd61799a4,42,46),(0x4afa52a866102a2b521,42,53),(0x79d33bf2850734e0beb,42,54)]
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
theorem conclusion : AffineWireTree.Solves t284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N284

namespace W113Vega13.C00.N285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x16319030393a0ab8fd0ee02,0x110102000110,[.raw 2 0x35dffd7 14 0x13602013901380135022302030a]⟩,⟨2,0x119ebdc9f4b43aa94cf33fc,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c0201390136012d022302090a]⟩,⟨2,0x689bbc476157b7aa1a12e2,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201390138013406]⟩,⟨2,0x8a61a4c9e5bdeee9926126,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1a7b1ebdb1d43634b45e076,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x45a7a769508ef957f8b78,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x6e636e6d05b9d00f0a7976,0x110201000110,[.raw 2 0x35fdfd7 14 0x13602013901380135022202030a]⟩,⟨2,0xb63b4910d5069cde2275de,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013902]⟩,⟨2,0x6d03c07441e5d07075cbc4,0x110100121100,[.raw 2 0x35df75f 34 0x4b37193601c83402932e4b2d02932b022a032601c8221e2014103c0f058a19013902]⟩,⟨2,0x8c489f2d4fda71addd4c72,0x101201010001,[.raw 2 0x377ddfd 23 0x13502053905380531052e0a2402190216021404101413]⟩,⟨2,0x3797cc543ff807c7ab0382,0x1001010111021,[.raw 2 0x1f7757d 10 0x1390222020306013602]⟩,⟨2,0x5ef0171f0e8326e2a51732,0x1001012111001,[.raw 2 0x1f7757d 14 0x13901380135022302030a013602]⟩,⟨2,0x1742f5da4c254529abd63c,0x1001011010021,[.raw 2 0x1f75dfd 8 0x139020131022204]⟩,⟨2,0x1b45d7d73960ca2df484954,0x121001010011,[.raw 2 0x377ddf5 6 0x13402013802]⟩,⟨2,0x26c8d688132975bc069caa,0x110100200110,[.raw 2 0x35dffd7 16 0x136022204013901380135022302030a]⟩,⟨2,0x52cc341aec2f3aa299a0c8,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f020137020704]⟩,⟨2,0x421e3ef64b0f471a53eb88,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013402]⟩,⟨2,0xec2401956cd08b9355e048,0x1001010110021,[.raw 2 0x1f775fd 8 0x139022204013102]⟩,⟨2,0x5596ddcc8ceff197bf96b2,0x1001011210001,[.raw 2 0x1f75dfd 14 0x139013801350223080131022204]⟩,⟨2,0xdaca6f08c7d5a95b4d771c,0x110011000211,[.raw 2 0x35f5ff5 29 0x1390136012d022308053705350534053105300a2f052c061804161413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t285.length) := [(0x5387604929bb5e964468d6,3,38),(0x4c0cbaf214c736dd0f1694,3,39),(0x7848f9f502d79876671080,3,40),(0x690e528ae4b624dd9c4c84,3,41),(0x5bf0621aae1fde94a93314,7,40),(0x453791b3d048e640dde3f82,13,43),(0x26d707adf4efe5c70276d76,13,44),(0x24a8f3711c4bbdd7f1dd9a2,13,50),(0x623afe9bea2dd873a954534,13,55),(0x214e32c7da6dfbc3f8eea38,13,57),(0xa775e62e746e709e8961be,14,43),(0x9d8d989a3945154a89c9b6,14,50),(0xd443074386ecc484268d00,14,55),(0x1bcb30296f18cb933d798e2,15,44),(0x1fbf217c489bf862c21e0ae,15,47),(0x2310a13dfc8eef7abd564a8,16,35),(0x6d4e373495cb6bc6d7e78a,16,43),(0x21b5e976c713a4e6cf2ff40,16,45),(0x1a8d4af8290e47bd88a74e,17,43),(0x2d25c0fc5cd425e9c4761a,18,43),(0x64d5d467d7bb45665e07d3c,19,35),(0x5b7ba426be79c7910e80dcc,20,35),(0x2f9eec6ca3df4d8ca1c6554,20,46),(0xa2051f9ebd7f49cb27102,22,54),(0x6152e2e61100cccc6793e88,23,35),(0x152d2431b0ecbff7fa11ed0,24,50),(0x3fc2671402a20baf67a1f74,24,53),(0x4a22dc8576fffe44b96a44,25,40),(0x2d3a8b340d4db7e0274cb12,25,53),(0x63e0a5c9977d64a8f7b737c,26,35),(0x1a4168dc92d769d1c20fc04,26,43),(0x170f924840a61faa8e1b496,26,50),(0x27b81aaa31072fcb83f6ec2,26,53),(0x20693343e95b8f6de73715c,26,55),(0xb6608308d079dd17e2a86,28,46),(0x11f04d06ac1dec7586d76ba,29,46),(0x8d530af9879838ae5660cf6,29,53),(0x260b5e27d57be57ecaeb8c,31,35),(0x1eb1f26b37c38a3266ef190,31,45),(0x3474fd7ba3579c5131fb04,31,54),(0x19adb30c179c2835509459c,31,55),(0x2afa830162cfd59d701ec48,32,36),(0x73566df6d50d0b3bc9125e,32,55),(0x3585c41687dee17df3419f2,33,43),(0xf1933e71174f2e1aa9fb62,33,45),(0x1d393f37397ff58be3c7bf6,33,53),(0x30988f8267dc8d5dfec0158,33,55),(0x1088e947c5db08d2a29db8c,34,38),(0x86076ce180a18bd49b7df6,34,57),(0x5ec2c1b3df9e560f0ccd6,35,39),(0x228938211aa5b0e0135154,35,41),(0x71b60a60d7b57782c3a892,36,38),(0x3e4e71fae38612da23c8aa,36,40),(0x9d93542e27ddba2ef7389c,38,53),(0x71e1130494f15523ef0a65,38,55),(0x3b820be61d52eeca102c2,39,39),(0x7c0ad8d7f7c0f6ea24920e,39,46),(0x3699c326ac5b0de8a2212,39,49),(0x3a39b370a1a59e9a287513,39,57),(0x961abdd3e726ee646fee,40,40),(0x5185dd47b5efa2edd4e748,40,45),(0x30e2744d5942f2fcee7338,40,51),(0x27f214ff9e314370e4f8ed,40,56),(0x546110f49be58b0065f776,41,57),(0x6b575c65a33728bc092169,42,45),(0xb9a9220376be29b75d80ba,42,54),(0x9f59680988a7220c80e8398,43,44),(0xc8a9e6dd06274f8b7e2de2,45,47),(0x60c4d71e8c6920af903c2,45,56),(0x824148edce99a301b87c6d6,46,53),(0x33efbcdfe9c2850bb8c47a1,50,52),(0x19dec31161bd36c1176c971,50,57)]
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
theorem conclusion : AffineWireTree.Solves t285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N285

namespace W113Vega13.C00.N289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2e381ac8e04f7ce69a88,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0xbebdf620219d60759f92,0x110101010002,[.raw 2 0x35dddff 10 0x1330201360132013106]⟩,⟨2,0x310bd0daadd69878f9ec,0x110101011200,[.raw 2 0x35ddd7f 8 0x138020604013202]⟩,⟨2,0x94950fb4096e6f8f5d84,0x110101020001,[.raw 2 0x35ddffd 19 0x13302053905380531041902180216020e050f]⟩,⟨2,0xe262936dfccc12da52d8,0x110101020110,[.raw 2 0x35ddfd7 21 0xa3705341431142f0a2e021e021b060d1911013602]⟩,⟨2,0xe978e5f552cb9e333bb4,0x110100021100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x195ef26eac3a062bbac8e,0x210101010001,[.raw 2 0x3ddddfd 17 0x133020a390531021902180216040e050d]⟩,⟨2,0xe96e761ddcc2a2dac18,0x1000110120100,[.raw 2 0x1fd77df 12 0x12f02070401360134013106]⟩,⟨2,0x1d7fa30fdc1c0bf3414a,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x4fb7f748baca37e4a9fe,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0x9541b9691e46d7a6e74,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020137020c04]⟩,⟨2,0xf8e9a3bffa5442d27c42,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a380a370f36053505320f2f052d0a2302180615020e1917]⟩,⟨2,0x1e286cbec9c6f3a4a04e8,0x200100111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x120bec704da6f0eb35926,0x100100211000,[.raw 2 0x37dfd7f 22 0x13902012a01290128012701261421141a461501af11]⟩,⟨2,0x4038d35857138c731c2,0x1001210110001,[.raw 2 0x1f775fd 23 0x539053605350533052f052d04190414020e0a13013102]⟩,⟨2,0x73c40ab484ac5c752072,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩,⟨2,0x55786106b56f997348dc,0x1001010110201,[.raw 2 0x1f775fd 27 0xa380a370f36053505320f2f052d0a2302180615020e1917013102]⟩,⟨2,0x5dad190d1cc1b01f60c,0x1201010110001,[.raw 2 0x1f775fd 21 0x339023704360133022f01250422020e0511013102]⟩,⟨2,0x362d5362b22d3c80b3aa,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0xb181ee5174f7541fbbdc,0x1001010100112,[.raw 2 0x1f777d7 10 0x1320201360133013106]⟩,⟨2,0x47c89c55cbd7bf79c2e,0x1001010101112,[.raw 2 0x1f77757 10 0x1360132013106013302]⟩,⟨2,0x47f2b639afbd249d682,0x1101011020011,[.raw 2 0x1775ff5 8 0x137020c04012e02]⟩,⟨2,0x6a796e5e4d2cabc0f9ba,0x100100121000,[.raw 2 0x37df77f 19 0x13902053805330531041902180216020e050f]⟩,⟨2,0x179fc7519db4c4e1ade6c,0x210101001110,[.raw 2 0x3dddf57 21 0x131020339023704360133022f01250422020e0511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t289.length) := [(0x487fc894d6b726417768,6,41),(0xa315816c9897395d8062,12,38),(0x329ec034c1f043495d2dc,13,14),(0x107dab9533c96225909cc,13,17),(0xf8208e1b3feb5d26587c,13,18),(0x15850807abca6e30ad0c0,13,31),(0x9b21948d19da3ffe36f4,14,14),(0x7109ab187083eaebc108,14,16),(0x1c8baabb76aff5cfb06cc,14,20),(0x1e567e2b22246e6878b28,14,24),(0x2d99abf0fd490703f5dfc,14,26),(0x8066723e106dd399da70,14,31),(0x21021437c883d9607b710,14,33),(0x6d85c56bf5c68d05c788,16,31),(0xcee930e8e9a4f09bc962,16,56),(0xb79436ef9e39c184d940,17,44),(0x417df379830575cd7f88,19,25),(0x574e69fddca86cfea912,19,47),(0x2d2b071ba8708a44fb4a2,19,56),(0x25425c536d8a6f85b8f34,20,21),(0x94b3ea3e52df9069eaf4,20,32),(0x69f703f03830043cd776,20,38),(0xf866c7fb73f7131251c8,20,45),(0xe1bf439eb7d96e119f4,22,40),(0x2beae959c45922974c64,23,28),(0x17a8b602ff92588c0268,23,32),(0x5f3b6dd56f97bd8a5dc,23,40),(0x50d5edb27ec8db9f3910,23,57),(0x1805bdd4a493bbe811454,24,26),(0x6d185358b854a07bf1e0,24,27),(0xfa8c4eb999dc95339a,24,42),(0x394b97972cfc7aababa6,24,55),(0x20f0f732723b94834def8,25,25),(0x28582f06eeb057b700fc,25,39),(0x3a8ec34e1f993a7b62f0,25,41),(0x1e6297627e833e57b4764,26,26),(0x2647b425449d6423ced46,26,47),(0x13ce4946f8ef29325f0e0,26,56),(0xd3d3d0a329335ccd65aca,26,57),(0x1755fe69d2b67d215580,27,45),(0x1558b08881f620c3ecc4,29,31),(0x1755fe69d2b67d215580,30,47),(0x82f9fabd95d21b6d2da,31,40),(0x105d125130654201e2d7a,31,56),(0x143e2fe09b79d7372d09c,32,36),(0x6150ae4e6ac49472a4c6,32,44),(0xb8480699197640389b34,33,44),(0x13bb1b930ea18114fd68e,33,56),(0x1db91a7a459865306aa8e,33,57),(0x677334d7f968414a9716,35,39),(0x15b1b7b15aa38782a01f8,36,38),(0x19f64097e3aa4ca152bc,38,45),(0x622494795b232a057949,38,49),(0xca4fcce9676b22c14b9b,38,53),(0xf05027a9335dfe3fa9d4,38,57),(0x1c7c3a3082feba6f524,39,46),(0x288e77b64818ccc6585b,39,51),(0x3e2276c713508f4bd2fa,39,57),(0x4013ff7432a91ab0c7,40,40),(0xbf36d518cc0f728d787c,40,54),(0xa4e2fcd3f8181a4e7e6e,41,49),(0x598c4020d156425f69c2,41,53),(0x58178c1b512abfec03a4,41,57),(0xd663657a46886aad5d1,42,45),(0x22ee276179c353844d68,42,46),(0x24c91f4f380a11f84e4f,42,47),(0x379049f844a47a8c7c20,42,56)]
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
theorem conclusion : AffineWireTree.Solves t289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N289

namespace W113Vega13.C00.N291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4ac6adf96d572741203f38,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x88d15c618d99e055f7268,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x7c76aa688898a1728ad14,0x110101011200,[.raw 2 0x35ddd7f 8 0x138020604013202]⟩,⟨2,0x174e743c46ca872bb9c10a,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a370f36053505320f2f0a2e052d0a2302180215060e1917]⟩,⟨2,0x10fafc736ea1a823515502,0x110101020110,[.raw 2 0x35ddfd7 19 0xa380531052f021e021d0419020e0a0f013602]⟩,⟨2,0x7df9332551046d1118634,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x950f1a6a54ea15fb3e84a,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x5dabb6501d4dfefb6c550,0x1001010110201,[.raw 2 0x1f775fd 27 0xa370f36053505320f2f0a2e052d0a2302180215060e1917013102]⟩,⟨2,0x100e968facdf1a48a9e218,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0xcf7ccf8d526e15f40ff72,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩,⟨2,0xd398c12de26618b3fb3cc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x6f3faec52a8b5fb010084,0x1000100110200,[.raw 2 0x1fdf5ff 35 0x12f0201af39323801e1377d35019631192e7d2d0427012602ac233c1602de0302de19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t291.length) := [(0xa6ceee253cc27c1fe30a2,3,38),(0x9d2ca42e0ab72107292e4,13,34),(0x9b700ce88d3abac89585c,13,39),(0xd3c9ea02786f97e3a69bd4,13,49),(0x69c525362ad7ab08c876b2,13,50),(0x5df74062883c39b2fff548,13,54),(0x689104a0585b4623dfeede,13,58),(0xebcc32f47704cfb58fb98,14,22),(0x59cab130d4446e3bcb091c,14,34),(0x4d4d1fc1606ad738e2b994,14,50),(0x98778d0a3a13376a87884,14,54),(0x1339276599d8c3a3d4f3ac,15,49),(0x5f9bc12e138b774fb55f04,16,35),(0x1a8159645c982377ba633a,17,58),(0x21241f87ff418fbbf73de8,18,35),(0x9676ed6d4735117f256b4,18,55),(0x556aa6a9709ee827bfe1ac,18,56),(0x7a7d0b3b1eb2e99b1f3b34,19,35),(0x62bd96db85e816a27396,19,58),(0xa77344bbdfdc745eac7c40,20,35),(0x3607daea113039f1c2bc7a,20,47),(0x5ab0e4634f39bde5d13fba,20,53),(0x59e795e29bce7e718ef1c,20,56),(0xd96bdec34dec1042c205a,21,58),(0x6d81b3f9f758882888bdd0,22,35),(0xd6d547caafa85898944dc,22,56),(0x2adc6d7676bfe3448789d2,24,47),(0x312ebc87c2687787b2868,24,53),(0x21501316efaebf73011384,25,29),(0x8bf1a08f14b586799a4828,25,35),(0x6a2ef3d71f797345097a8,25,39),(0xbd219f8c1e7fb07960324,25,43),(0x1912fb3fd0233a5794b40c,25,53),(0x17231557ac8a41a1230210,25,55),(0x46350976e81631be7b255c,25,58),(0xac3e8bd1a963f329cc8cac,26,35),(0xff784b395df183cac310,26,47),(0x36d31594d225678f36e9ec,26,55),(0xec570241a31e2baf3e7c8,26,56),(0x3e3edf9b015e48cad88960,26,58),(0x6d469e78833d3a86005e0,29,29),(0x5d7743dd8962d2f1bcddc8,29,51),(0x79562e066f84d6a3e2fdc,29,53),(0x9b44016e942b9bee9779a,29,58),(0x5c6b4bf57df10fd26baa8,30,36),(0x7211becb17fd92affcaa2,31,39),(0x10241c1a8d90d2770c7b14,31,47),(0x2264ef017a15fa6be58edc,31,51),(0x1128d2cc94a33109523258,32,49),(0x36c246e67de355fdc120de,32,58),(0x12a21bde49b2dfea4ff22a,33,58),(0x14356a6f1737f4752bb8ea,34,38),(0xa57bc5d9a819f2922fa0a,35,39),(0x103efedb80b0cd3c92d95c,36,38),(0x1b04bfef8517f02a49bfb88,36,51),(0x29fa88c592374b054ecf,38,39),(0xed670d851bd443c51ce3b,38,53),(0x19b684b3825707002d6cf,38,54),(0x58eca98fbd99f591aa4fd,38,58),(0x90fc8045ce4af8761761,39,39),(0x5858fa8ad6343b0f1574,39,40),(0x187af4485b756874de4fc7,39,46),(0x68684b19c92e515301f1e,39,49),(0x4bfa6060808815d81f3b7,39,57),(0x3fb925821fadbbeddb5da,40,45),(0xd3e0ebb95a67e1d4d3bd,41,49),(0x94b2946b48124b62f7ed7,41,53),(0xbeda5d2ca81cb333f34fca,43,44),(0x6218c430ab3f6f75c8863f,43,49),(0xc1a4bedbdf17559d9a4b25,43,55),(0x20ea9f067c04b79162146e,44,55),(0x1d8d40ede4c3f392f707da,45,45),(0x17ae77a234457ff466ccbd,46,53),(0x7208fe38a92f9beb0d876d,47,49),(0x309ce2ab51fd2e8c488f3b,47,50),(0x477cdd85185247749dcef,47,53),(0xb5ffa292f68606df0f3efa,49,56),(0x1323c513c91fbaeb2983b9a,50,56),(0x1323f2be607dd5567b66f4,51,51),(0x1073361f05bf5a6317403db,54,54)]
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
theorem conclusion : AffineWireTree.Solves t291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N291

namespace W113Vega13.C00.N292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4f043,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x19c8f,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053a0538053705350a23021f021b0215040e1413]⟩,⟨2,41797,0x1000100121100,[.raw 2 0x1fdf75f 34 0x12c0201a03a02843755334b2e192d02290a210a200a1f141c0a1b0a157c0d03ef1b]⟩,⟨2,53947,0x120101010001,[.raw 2 0x37dddfd 8 0x13302013a020c04]⟩,⟨2,93553,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,86035,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,4476,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013902]⟩,⟨2,21434,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩,⟨2,30578,0x101201010001,[.raw 2 0x377ddfd 10 0x13502013a0224020c06]⟩,⟨2,7366,0x1101201010001,[.raw 2 0x177ddfd 10 0x135020c04013a022404]⟩,⟨2,23811,0x10110201110,[.raw 2 0x3dd7f57 12 0x13a02240401350223020c06]⟩,⟨2,0x193b9,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350223020c06013a022404]⟩,⟨2,22746,0x102101010001,[.raw 2 0x37dddfd 8 0x13502013a020c04]⟩,⟨2,45349,0x1102101010001,[.raw 2 0x17dddfd 8 0x135020c04013a02]⟩,⟨2,36289,0x111011020011,[.raw 2 0x3575ff5 34 0x1a03a02843755334b2e192d02290a210a200a1f141c0a1b0a157c0d03ef1b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t292.length) := [(1279,0,0),(2917,0,1),(5035,0,2),(3418,0,3),(3518,0,4),(2867,0,5),(2577,0,6),(987,0,7),(3108,0,8),(3100,0,9),(1328,0,10),(3164,0,11),(4352,0,12),(1551,1,1),(3800,1,2),(3158,1,3),(3114,1,4),(2887,1,5),(2862,1,6),(2342,1,7),(2926,1,8),(2999,1,9),(2539,1,10),(3075,1,11),(3523,1,12),(0x4460c,1,35),(1558,2,2),(2786,2,3),(3082,2,4),(1896,2,5),(3212,2,6),(3162,2,7),(1439,2,8),(2693,2,9),(3711,2,10),(3621,2,11),(3601,2,12),(1437,3,3),(2931,3,4),(2852,3,5),(3103,3,6),(3318,3,7),(2737,3,8),(2972,3,9),(3357,3,10),(3083,3,11),(2929,3,12),(0x4c8e2,3,14),(33778,3,47),(0x489b2f,3,56),(1532,4,4),(2786,4,5),(3023,4,6),(3088,4,7),(2707,4,8),(2940,4,9),(3139,4,10),(3171,4,11),(3161,4,12),(1653,5,5),(3224,5,6),(4046,5,7),(3299,5,8),(3031,5,9),(3778,5,10),(2816,5,11),(2170,5,12),(1483,6,6),(2818,6,7),(3352,6,8),(3111,6,9),(2723,6,10),(2957,6,11),(2993,6,12),(0xa6678,6,16),(0x7acd2b,6,34),(0x1a901,6,53),(1278,7,7),(4485,7,8),(3381,7,9),(2179,7,10),(2435,7,11),(2609,7,12),(1596,8,8),(2998,8,9),(4137,8,10),(2869,8,11),(1949,8,12),(1505,9,9),(3320,9,10),(2988,9,11),(2842,9,12),(969,10,10),(2588,10,11),(3052,10,12),(1590,11,11),(3454,11,12),(1881,12,12),(0x7ede79,12,35),(60228,12,45),(0x13e54a,12,51),(0xf3ee8,12,53),(0x172e6e,12,55),(0x21467,12,56),(0xa8d6e,12,58),(55134,13,51),(25247,13,53),(84865,14,16),(0x66932,14,34),(0x6b9b1,14,51),(0x3879b,14,54),(0x4e4c8,15,53),(0x2cecd,18,51),(50647,20,56),(0x39046,22,56),(3438,23,39),(0x41c4f,23,53),(0x2d053,24,47),(0x2e3b9,25,47),(0x1174e1,25,49),(0xd662c,25,51),(0xaa957,29,35),(76300,29,47),(5879,29,51),(9264,29,56),(13448,31,39),(0x32087,31,51),(0x3139c,32,53),(0x2c1fa,33,53),(0x4ed817,34,35),(0x3c6ead,34,56),(0x6785f0,35,36),(34967,35,45),(0x14df09,35,54),(0x10315d,35,55),(0xa4f0e,36,47),(0x4727b6,36,56),(16253,38,49),(62487,39,44),(4046,39,45),(11052,39,47),(0x18e4d,39,49),(59008,39,51),(48535,39,57),(95644,40,54),(0xdeb77,44,56),(0xde468,45,54),(0x2bc1d,45,56),(0x552db,47,53),(0x126d29,47,54),(10499,47,55),(0x7dac3,49,49),(0x408381,49,51),(0x8cdf8,49,55),(0x8fceb,49,56),(10122,49,58),(0x238e3,51,51),(0x194aa0,51,53),(0xbdf44,53,53),(0x87ecb,53,54),(0x61ef5,53,56),(89877,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47536,![1,-2,1,0,-2,0,-1,-3,0,4,4,-4,-1]),(1041,![40,17,40,1,9,-30,-4,-33,-36,-7,-14,17,38]),(40559,![2,-2,4,-4,-4,2,-4,3,0,1,-3,2,-2]),(14,![40,12,-30,-10,-7,-15,10,35,-26,-7,37,8,-11]),(1453,![14,-38,2,-14,24,-12,-32,6,30,-40,19,-14,20])]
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
theorem conclusion : AffineWireTree.Solves t292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N292

namespace W113Vega13.C00.N294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x150305d23580380e98102,0x110101010002,[.raw 2 0x35dddff 10 0x1330201360132013106]⟩,⟨2,0xcb795867565264345230,0x110101011002,[.raw 2 0x35ddd7f 10 0x1360133013106013202]⟩,⟨2,0xec2c986a6a8a3b7f3d74,0x110101020110,[.raw 2 0x35ddfd7 21 0xa3705341431142f0a2e021e021b060d1911013602]⟩,⟨2,0x26827146b967432bb2ab2,0x1000100210100,[.raw 2 0x1fdfddf 36 0x12f027d3901963801963701af34323132304b2e192d0828072701fa23501f641602f71b]⟩,⟨2,0x3b8ba7b373ac79ce265a4,0x210101010001,[.raw 2 0x3ddddfd 17 0x133020a390531021902180216040e050d]⟩,⟨2,0x1494b780a2bd19d9ec75a,0x110100210100,[.raw 2 0x35dfddf 23 0xf39052f0a2e021b0215040e020d0a0f01380136013106]⟩,⟨2,0x17776390f8691abccb38e,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a370f36053505320f2f0a2e052d0a2302180215060e1917]⟩,⟨2,0xc444cb947ded9f695a7c,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0x106bedce3fc9aff75aa08,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020137020c04]⟩,⟨2,0x5f63ffc60c240566ae18,0x1001010110201,[.raw 2 0x1f775fd 27 0xa370f36053505320f2f0a2e052d0a2302180215060e1917013102]⟩,⟨2,0x737da72ef3b061d69238,0x1201010110001,[.raw 2 0x1f775fd 21 0x339023704360133022f01250422020e0511013102]⟩,⟨2,0x924a332a61c8f5a97e78,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩,⟨2,0x2c58244b693a9163bf86a,0x200100111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x7188adb456533408f2fc,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x14ba2374bf11d941605fc,0x100100211000,[.raw 2 0x37dfd7f 22 0x13902012a01290128012701261421141a461501af11]⟩,⟨2,0x1e55f98e1f8d2cd457c66,0x210101001110,[.raw 2 0x3dddf57 21 0x131020339023704360133022f01250422020e0511]⟩,⟨2,0x5458a91f3af31a8219ce,0x1001010100112,[.raw 2 0x1f777d7 10 0x1320201360133013106]⟩,⟨2,0x1120f56ed2114b06715a,0x1001010101112,[.raw 2 0x1f77757 10 0x1360132013106013302]⟩,⟨2,0xb214f29bd5c3ca998554,0x1011010200111,[.raw 2 0x1d77fd5 19 0x52f0a22021b04160215020d0f0d0139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t294.length) := [(0x35c3b1cfdfb1995b3d1c,3,40),(0x1ddbe671c8ca8478e08bc,12,38),(0x23cc981e2534e4c99f4f8,13,14),(0x279dabd3da51abfc0175c,13,17),(0x101622accdd95a6208148,13,18),(0x1e63ad86d5cab6928141c,13,31),(0x1000c741249791b4a698,13,39),(0x228664da6681e1829a0a4,14,14),(0x2723062e85d2170e6a6d4,14,16),(0x22f86c4fc3a11fa703bd0,14,20),(0x47941ebcf99f1c52d3054,14,26),(0x19dd15f6a4b8c53811d60,14,33),(0x3826e82cf3249b408f9be,15,57),(0x137fd84a1ddae8031c202,16,55),(0x13bdaf65e516f3627bd8a,17,47),(0x43ab53371ec25fa8ec77c,17,57),(0xb561680873bd9153748e,18,46),(0x4772c2675c5843ecb65f8,19,55),(0x226cdf05fec47a9ca6b00,20,21),(0x237332cdc1431c7ad8900,20,32),(0x7022aef945fac9191d34,20,38),(0x113c34780194835f2c1ec,22,22),(0x1ef39e2523c5514d3ef14,22,24),(0x1a5574720b6de1b728f9c,22,45),(0x43895c4557348d0b3cb8,23,46),(0x115e446d5bbdd76fa89e,23,52),(0x104498331b5becc06240,24,24),(0x262453c14aa95dd4278a,24,38),(0x5e0fd2eb7033e8f4cea38,24,55),(0x395c1943580ac3650247c,25,25),(0x43573940970816b3a700,25,39),(0x11f219b03c27f159b7de,25,40),(0xbf36aedd139983fbea,25,42),(0x6fd1f7599cb3bcb6adba,25,56),(0x182b31f228e10b9658c74,26,26),(0x5386815b1947a09b11ece,26,44),(0x1c47b88f17aa61990219e,26,54),(0xf86cda0fc28089af8dda8,26,57),(0x632d48e3c9352340b940,27,27),(0x2423de1500b9071a216e,27,45),(0xd1d71431c6a7b9e20920,29,31),(0x400c4e6866a9a80ff2e2,29,53),(0x2de93d0bb0dbe7342e40c,30,57),(0xd3e10d0f7c1455eea298,31,31),(0x6e2a38a20da6058c214,31,40),(0x45253c92ac392e2f728e,31,52),(0xd897b22462452932164,31,55),(0x36149e78148120f5ea4f4,32,36),(0x18bffc94ac2220960080e,32,44),(0x570292fecac555cdeb48,32,47),(0x3ceea85aa113cc3dbbade,33,57),(0x12165f4b21754dcee13a4,36,38),(0xf76e07c57154c1f0adab,38,45),(0x63138fe007e71804487,38,47),(0x12d64f5332507b60a0034,38,49),(0x15990604b750b1220da54,38,53),(0x1662899b3baa2a04d6450,38,56),(0x15d3c4e86634caee07824,38,57),(0xd406ce6363e923a49b1a,39,46),(0x2d77f00af01c2d648172,39,47),(0x11812d06eb5988a9fba3,39,49),(0x2899ee04927741953594,39,51),(0x2318c5095f58c559a362,39,55),(0xbce10d15e274d95e2fb7,40,54),(0x33161144c77fcb092a75,41,49),(0x33410cecc3197f5a120b,41,53),(0x43646a7b408ef640f8e6,41,55),(0x465c4a2836c2f17e3993,41,57),(0xbe5883dde722c2b7e4b9,42,46),(0x369f00b78f20b2bddc75,42,47),(0x615664da964c46c0856c,42,49),(0xf6787473b4989285de5,42,55),(0x26d8824f33200419e0c36,46,53)]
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
theorem conclusion : AffineWireTree.Solves t294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N294

namespace W113Vega13.C00.N296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13279da1d5c0bbf6f41b0,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0xc2d529b60ee532030f36,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0xc39798f058e603080d14,0x100201010001,[.raw 2 0x37fddfd 22 0x13a02012a01290128012701261421141a461401af11]⟩,⟨2,0x833c09102d7f76c629dc0,0x100102010001,[.raw 2 0x37dfdfd 29 0x13a024b393231322e0427012664231e190a180a160a0d019603019617]⟩,⟨2,0x6341c74f5714b21946a8,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f02013901370131012d022302090203020f]⟩,⟨2,0x16b29601eb94c565c6d70,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201340207020306]⟩,⟨2,0x14ebdb56ac4702b691418,0x100100211100,[.raw 2 0x37dfd5f 8 0x12b020138020a04]⟩,⟨2,0x1d95e12a823ae1e1845a,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040134020304]⟩,⟨2,0x33ff69912e75f9473b02,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0x111bda784d16ba6631a2,0x110101200110,[.raw 2 0x35ddfd7 21 0xa3a0531052f1423021e021d0414020e0a11013602]⟩,⟨2,0x29803d38e3339f1ddcbe8,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013902]⟩,⟨2,0x44049a2eef0a2fb9d0072,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a370f36053505320f2f0a2e052d0a2302180215060e1917]⟩,⟨2,0x2a7ac7fff7f723aaa3ef6,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020137020c04]⟩,⟨2,0x3f068f5e6647f7d67b52,0x111001010012,[.raw 2 0x357ddf7 10 0x134020138012d012c06]⟩,⟨2,0xa624a23044b1878a896c,0x1001010110201,[.raw 2 0x1f775fd 27 0xa370f36053505320f2f0a2e052d0a2302180215060e1917013102]⟩,⟨2,0x2913fa3ba31df5e023be,0x110100211100,[.raw 2 0x35dfd5f 34 0x1af34322f7d2e4b2d192c01962b02280127022632230a200a16281002c51b013802]⟩,⟨2,0xcb1e563eb97ea30c26be,0x1101011020011,[.raw 2 0x1775ff5 8 0x137020c04012e02]⟩,⟨2,0x67428bf202d7fc361470,0x1011210100110,[.raw 2 0x1d777d7 19 0x53a052f0a23021b0614020d0a0d013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t296.length) := [(0x1c26cf2b64de1f62fe82e,3,40),(0x1eb322548576fea8544c,13,13),(0x374d31ae5ee5c1208fc5c,13,16),(0x480a97859da60e4070c90,13,18),(0x227d93b79dae81493e3a8,13,26),(0x9c246e640696bbd8b134,13,30),(0x9a3ff12804e99beaac54,13,31),(0x11ec9e823cac097f76e4,13,33),(0x341fd31210013cf00e69c,13,55),(0x7d714c0f811fbd305ce8,14,14),(0xb8d630b36cf9dba86a3c,14,16),(0x2d49fdf05e17062c237a0,14,22),(0x390ff4e33e3b6ae9f0c0,14,31),(0xba4daca3e3e4b6001d6,14,40),(0x59d1ee8c078d6e0e0b31c,15,43),(0xa7786d4348e2f6b04daa,15,54),(0x2be08ef248485dc9bad2,16,38),(0x49e012b77189127ee621a,17,43),(0x12311f7ec20ec2bdce0f4,18,35),(0x4beeb9dc7f6c5e41b84,18,38),(0x2bdee29a70d9c183ba60,19,35),(0x93ed65d48b26696795c2,19,55),(0x11772710b09cb9fa81558,20,38),(0x35fc518cd9de1ab659c74,20,46),(0x8f6464a92e27de158318,21,22),(0x171ce064d2795fe15ebfe,21,46),(0x39b4088dc28482620e8c6,21,47),(0x35c08f2cf2f8a09bd5618,22,22),(0x762e9d1ef798e68506f6,22,38),(0xd62798e75da1793c88454,23,35),(0x176e096adc162861ffbe8,23,52),(0x798ccdd5199933db66e2,24,39),(0xa0e09c42280e4fec28,24,40),(0x598a67b7d75e88c577f6,24,41),(0xa800b93bfaabeee64cc6,24,48),(0x8475b6b07652120fcd00,25,25),(0xb0ca3566385fe89ef4d4,25,29),(0x54f684a5817a6fc945e2,25,39),(0x68a1b6e5cc9b5277b580,25,41),(0x10f2d46a0ae4d2692b042c,26,43),(0x371055ad487bd9d4d9596,26,54),(0x2f60b961a818a43fbd4da,27,58),(0x7ac47b75fb3b18915b20,28,49),(0x56388c685a328db05a02,29,38),(0x1881a9c0abc21f2a3a046,29,46),(0x283171e75a04f7b4a222,31,39),(0x251a290e2603d101b230,31,45),(0x31b25bf28a78e14fd870a,32,44),(0xf02e39fd51bb96b2c22de,32,49),(0x58a3451b31a85e03a8010,33,35),(0x63be7dd924933a2e68c6,33,52),(0xe8fa86f979c89deda136,34,38),(0x193e495726a3fd9370a96,35,42),(0xc0c5eb8827f0498ced9,38,40),(0x7ece554e46a3fcb22839,38,44),(0x35a6f77070e355918bc7,38,45),(0x15d85103c20dab3f8de3,38,54),(0x2e7cdc879784da2e52722,38,58),(0x23e25f39f37e54ba8d9,39,39),(0x9688d92fc307e14d9df9,39,47),(0x170a8fa4d5c6eb7f22a4e,39,49),(0xf075bde93ad427c60383,39,55),(0x124d3085e7f81c8cae909,39,57),(0x2aca32c57a36e7743e36,39,58),(0x88d02ea909cac75cdfd3,40,46),(0x8bb1721502813aac08a5,40,49),(0x58ba7bd01a439127d974,40,55),(0x10931ef839d405f7de2b8,41,49),(0x8aa8602da72597f67032,41,55),(0x47623194ccec679dffe,41,58),(0x756a95d1d6b8468183fb,42,46),(0xac6e35fc03c83a0309f0,42,49),(0x1151017effcd67cfeb8ed,45,45)]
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
theorem conclusion : AffineWireTree.Solves t296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N296

namespace W113Vega13.C00.N298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2c856ae453203f22912,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x8c989c06f25f6c68c5a,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x81a87d151c4e5daa8d2,0x120101010001,[.raw 2 0x37dddfd 6 0x13302013a02]⟩,⟨2,0x7f66e1863072f963f0c,0x110101020001,[.raw 2 0x35ddffd 10 0x13302013a0137012c06]⟩,⟨2,0x29301dfaa080464453bc,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x8b207189284e5cdae84,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c02013a0137013306]⟩,⟨2,0x13a1eb55b20042ca1a76,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x4551d899b00273cb46,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a0138013306]⟩,⟨2,0x9c44c57e6949fb500c2,0x111011020011,[.raw 2 0x3575ff5 10 0x13a0137013306012c02]⟩,⟨2,0x4bb54c10fd3541cdc18,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a370f36053505320f2f0a2e052d0a2302180215060e1917]⟩,⟨2,0x47472d05c99c7637710,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x49de19254d5e48a1e0,0x110101020110,[.raw 2 0x35ddfd7 21 0xa3705341431142f0a2e021e021b060d1911013602]⟩,⟨2,0xba786f6745057fbcaba,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0x1d35e2a12f85f4e9699a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x122b5ef84cbc44ae9912,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013902]⟩,⟨2,0x8d40d7bee7fddf83034,0x1010110120100,[.raw 2 0x1dd77df 12 0x13a0133012f020708013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t298.length) := [(0x59085d9888abe0a8bd0,3,40),(0x6e001ddba6812327c3f8,12,14),(0x1e13f74f66d996e22e68,13,18),(0x5d13e2ddb4eb383fec24,13,35),(0x22558da9b3ef70d2a24,13,39),(0x1107292703074500f98,13,40),(0x1f7118ae10ebb33d9cba,13,45),(0x17ce262ef37481c2e1fa,13,49),(0x2dac35e53194e0f6266,13,51),(0x237ed5059558ae284128,13,56),(0x1b89dea43163f0ea1dae,13,59),(0x478543091ee4cfe5434,14,16),(0x4b660f47e16d74dc4d0,14,22),(0x10ec3afdf195eae7d7d4,14,35),(0x2587b408840859f95d4,14,44),(0x34e1d863608bdb00eed8,14,45),(0x2c67135cffe7d107a690,14,47),(0x2153ef8956185b182ad8,14,56),(0x22e271d5b212287bf0a,15,44),(0x106e86a870bd7b959816,15,45),(0x3b91266dfcf8d65e8e7c,15,47),(0x4cf30af57340d7a3e4e2,15,59),(0x13d4dd54893a818058f4,16,35),(0x700a356b42846d597a,16,38),(0x4eee33321f33b619aea0,16,49),(0x404f85a222c6768a7584,16,55),(0x2e7ebe3a2bb69b796d00,17,47),(0x587fddb22b2eb63912be,17,59),(0x339a9e7a7cc2ea10f00c,20,35),(0x8c26aec5402fc449fc04,22,35),(0x4bc3499cb835762e672,22,45),(0x572ace6d372d2156b5c4,23,35),(0x12afc9312dd8419525a0,24,45),(0x2cebf84ba577e9572368,24,53),(0x2dbd3a9eca66ec8d68a,25,39),(0x49590472fc8b0ef79360,25,53),(0xa9f7a8e069630b1b578,25,59),(0x7548332c98292208d47c,26,35),(0x45a91e64c3dfe238a624,26,47),(0x538fafa470c45b1d3f04,29,51),(0x2deaeb8ce0717b6afd3e,29,53),(0x9b54bea8828bd89db5a,30,49),(0xdaac2329e6356b00363c,32,36),(0x3e1db36f3537912e29f4,32,47),(0x325a59e0ba9f2ab7c226,32,49),(0x7a2c601311543c29cdc,33,47),(0x9ed65f5be608b236174,34,38),(0x970c296cfb44333d70,36,38),(0x125468a3eb15b3efb9fc,36,55),(0x9b3dddf08e03af8874,38,39),(0x2ec30b88b1fa9d8a51,38,40),(0xf58ff3295a7092599f7,38,45),(0xe5096fda17fa66af972,38,47),(0xac7c214d6bb66e24e,38,54),(0xd98df98202f5c5937cd,38,56),(0x8e423a406e7bf880196,38,59),(0x68de8ad77bf72de255,39,39),(0x12b7ec97e72c3fb18a36,39,46),(0x96ec56c7f33a2e30419,39,51),(0x46fa6ce94374d38a971,39,55),(0x7207f1097daaa903a5c,39,57),(0x5b16cdd3d737c213a99,40,46),(0x1db82d02322a2749b64,40,49),(0x17dc06011f517408e82,40,51),(0x9ef6fbabcc40c9a9ce,41,49),(0x2ce34e07c73320494,41,51),(0x693fc155974b316807d,44,59),(0x269066b96ddecebb18df,45,45),(0x60bcce4e86bd22ee9afd,45,54),(0x4c42384b06a06509a82b,45,57),(0xeff515c2973907140bdc,46,53),(0x20b7880018e587141fe6,47,55),(0x38491d3e32b157438ef2,52,56),(0x3878850816a7c2c569ee,54,54),(0x305b7205e9a6277ce9c5,55,56),(0x84729325d19ab4cb2476,59,59)]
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
theorem conclusion : AffineWireTree.Solves t298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N298

namespace W113Vega13.C00.N299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf7c68a1bea62d68,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c02013a0137013306]⟩,⟨2,0x2dbd331c500e3f4,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x1781e3440e43ae,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0x1120051a939b9a4,0x110101020110,[.raw 2 0x35ddfd7 21 0xa3705341431142f0a2e021e021b060d1911013602]⟩,⟨2,0x56a1fcded7a204e,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a370f36053505320f2f0a2e052d0a2302180215060e1917]⟩,⟨2,0x1057f7d72d11b0f4,0x120101010001,[.raw 2 0x37dddfd 6 0x13302013a02]⟩,⟨2,0x981e956fd4ec88,0x110101020001,[.raw 2 0x35ddffd 10 0x13302013a0137012c06]⟩,⟨2,0x12cf60f4437a6128,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x403df56df413f02,0x110201001110,[.raw 2 0x35fdf57 29 0x131020a3b19380a372d360f35232f192d01290a240a1d061806144619]⟩,⟨2,0x1859115f6c99258,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013902]⟩,⟨2,0x1583803bcfc24270,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020304013402]⟩,⟨2,0xf5e442236c726bc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x7bdec4aec6b84a8,0x1001210110001,[.raw 2 0x1f775fd 29 0xa3b19380a372d360f35232f192d01290a240a1d061806144619013102]⟩,⟨2,0x26e02b3e246870e,0x111011020011,[.raw 2 0x3575ff5 10 0x13a0137013306012c02]⟩,⟨2,0xbffc2ed505d40e,0x120101001110,[.raw 2 0x37ddf57 10 0x13102013b0136013406]⟩,⟨2,0x2c8d3801bc2c060,0x1021010110001,[.raw 2 0x1f775fd 10 0x13b0136013406013102]⟩,⟨2,0x44d7b2ca1075b6c,0x121001010011,[.raw 2 0x377ddf5 8 0x13402013b020304]⟩,⟨2,0x3a718ac5a471fae,0x111011001211,[.raw 2 0x3575f75 19 0x13901370131012d022302090203020f012f02]⟩,⟨2,0x1a53725cde7020,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13902012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t299.length) := [(0x745099482aa2482,3,39),(0x2fca37afc14bc240,6,34),(0x966d8d3fb200388,6,39),(0x47747a7f144aabb8,12,14),(0x14253d8a6ce444438,12,35),(0x393e4b977e9e1b4,12,38),(0xf4a5d95dc649c8a0,12,55),(0x400388ef656c3858,13,35),(0xd6f2a2610287288,13,45),(0x3b0feddb970e6e8c,13,49),(0x16623f124dcd557a,13,53),(0xb67a52760282918,14,14),(0x57aa0aa99de9d790,14,44),(0x1edbda007b9f26f8,14,45),(0x26f50ba098927d80,14,47),(0x7bf09b1d67da2bb8,14,54),(0xa96e7a4e58577a4,14,56),(0x54b0d33ca12f740,15,45),(0x8d752257949e9ca4,16,35),(0x25778936f556c41a,16,49),(0x11b3660ffb91707c,16,55),(0x28a081f5e8f87a18,18,55),(0x18604e182ac11160,20,35),(0x1199744cf63f6c88,22,45),(0x101f90e28ab8a772,22,54),(0x9acf1f3e89f6378,23,35),(0x68a571f244810388,24,34),(0x3495777dc8c7851c,24,35),(0xccfa38a5d7de198,24,53),(0xa77636eec122600,24,56),(0xe756752f3b1bcba,25,47),(0xb1a0ca94c52bdc8,25,53),(0x527db018347cf9bc,26,35),(0xb7b66c2b144e8a8,26,53),(0x363f7fdfb9e15c6,27,53),(0x1a216f3162ff4766,29,53),(0x35a3826ec7564668,31,35),(0x29635736d847f3e,31,47),(0xc9b60818ff626d8,32,47),(0x29da8e7533f805e4,32,49),(0xacbc74684ba23c8,34,38),(0x289d48bd8fde2b4,35,36),(0x8c7d6b63178d94c0,35,56),(0x9822aee04d4ba4,38,45),(0x971b3643518e6c3,38,49),(0x58cef81c38f4e65,38,53),(0x57a7348d2c5b705,38,54),(0x72285c75a58c331,38,56),(0x114ef5fc4db3f16,39,46),(0x855962ea8c996c8,39,59),(0x67e016bccbf6f40,40,44),(0xfefc448cc88620,40,47),(0x49928978e7d3570,40,51),(0x45e8cc4f501c63d,40,54),(0x1bb049f588704d6,40,59),(0x7fc3d565feafad16,43,44),(0x1212cc1eb570b3e9,43,49),(0x3fa5f6c4faac4fa4,43,51),(0x110415a7c00efa5e6,44,44),(0xb86817d3920ba10,44,45),(0x2b0b8cfed3c40f0f,44,54),(0xbc724352c56370dd,46,53),(0x114c472d88179d2d,46,56),(0xbdf40dca8732a1b,47,51),(0x995cb111c180a19,49,55),(0xedb6313e78c6304,51,51),(0x907183391c322f5,52,53),(0x4e2a1e61b251df60,52,56),(0xb1ec6dc94a2f345e,53,55),(0x5cf973c8c42f4d59,53,58),(0x70b44cb181ddeeac,54,54),(0xb7d0f27b246acf5,56,58),(0x1ee046b78f6589c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N299

namespace W113Vega13.C00.N300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x14f9cf7c120b00,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12f02013601340131020708]⟩,⟨2,0x49d92b74735620,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x244cef1d465be0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x61aac91c880460,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020704013402]⟩,⟨2,0xe2322100ddc46,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0xb862dad43b5e,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340131012f020708013602]⟩,⟨2,0x4f9ff532368dfc,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x3382ec3532dd5e,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩,⟨2,0x487b008d2e1102,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x1540948e12e7c0,0x110101011002,[.raw 2 0x35ddd7f 10 0x1360133013106013202]⟩,⟨2,0x21e941acadbb40,0x121001010011,[.raw 2 0x377ddf5 8 0x134020137020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t300.length) := [(0x2052a533d540440,1,46),(0x7abdcc21d084c0,6,16),(0x48a3a6e2255f60,6,39),(0x277ab8c6d80f60,7,39),(0x4e42478f68b93a0,7,55),(0x133c8c684220e00,11,14),(0x29b5094a08db80,12,14),(0xcbe2b545c5fb80,12,45),(0xf85da37b8ca6c0,13,35),(0x1b422402b2097a0,13,49),(0x69bd6ebed9c20,13,50),(0x57fc37f27bd070,13,53),(0x13ab24e6aa5d8e4,13,54),(0x11ef187c1fff00,14,16),(0x33c5dcf14d2020,14,45),(0x1d9a74b8be6ea20,14,47),(0xa7d4bc179c90a0,14,50),(0x183b811bcebc570,14,54),(0x3c42d80f523da0,14,55),(0xd05868ffeb9920,15,49),(0x7cd86f822e130,15,53),(0xcc699fad4c840,16,24),(0x3eb645db731c000,16,35),(0x5ad663694f2ec0,16,45),(0xb8b6c324af2a60,16,49),(0xf2cda8e318a900,20,35),(0x66a6a3bf13e6e0,22,52),(0x367f7365fe66c0,23,35),(0x324a1fa989034c0,24,34),(0xd0d517cc8ede80,24,35),(0xe97cbe7fb125c0,24,36),(0x1212964298e30e0,24,49),(0xce5b6ce4bf3ee0,24,50),(0x9f1413f3b808c0,24,53),(0xaa21ad26ecc760,24,55),(0x132ed1fca602b00,25,35),(0x25e008df2ad20,25,38),(0x1f4f29c0fa2aa0,25,43),(0x675ac9994f7c0,25,45),(0x378681eee48c60,25,46),(0x50d9b90b403a0,25,48),(0x510d9150248c00,25,53),(0x3706bb8b7f39e0,25,55),(0x2413a7ff7cca30,26,53),(0x752314ef97eb80,27,53),(0x5fff49eb00fe90,29,53),(0x57d03aa2d3d380,30,49),(0x4442c3d564e900,30,53),(0x1fe8f24e7d9800,31,45),(0x558f35abfbe1d0,32,53),(0x492f02aa71b0f4,32,54),(0x301092642e07c0,32,55),(0x683c7a3d829b80,33,49),(0x1ad918906311b20,34,46),(0x88ac92fda987cc0,35,36),(0xcb279493b5200,35,39),(0x445c5fae1462260,35,44),(0x1965c4442042480,36,45),(0x1a08f10c8e8936,38,54),(0x1a2a2f01d6ff0,39,45),(0x6ba425b663380,39,46),(0xbe2fbb0f0e920,41,53),(0x4528ec89493660,43,44),(0xb99b465869f20,43,49),(0x170c6ae0b8fb528,43,53),(0x2042ea517d2b487,43,54),(0x33d02f74141e440,44,44),(0x8068b28ad1da00,45,50),(0x1333f120f6d78b7,45,54),(0xd79038da61d9d0,45,55),(0x388e94d2a45cdc8,46,53),(0x1e6c841cd3eb240,46,55),(0x2478aadf996c5f0,47,49),(0xcf44a1a2c06117,47,54),(0x10abdda5cc52f10,49,49),(0x81707ad45619ef,51,54),(0xc1b41b2b241f00,52,52),(0x39463c59b612ce8,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7e57f92279580,![2,2,1,0,-1,0,-1,-2,0,3,1,-4,-4]),(0xbf3fdf22dda80,![1,-3,2,0,-2,1,-1,2,4,-3,-2,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N300

namespace W113Vega13.C00.N305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x343326503fb128ccc,0x110201000110,[.raw 2 0x35fdfd7 31 0x136024b3701c835372f142d08280e21161d581a4818581724162412049219]⟩,⟨2,0x52f80527e79fe8d2c2,0x110101001120,[.raw 2 0x35ddf5f 25 0x131020a370f350532052f1423021d061a06190218040d2315]⟩,⟨2,0x24ec80e5544c124e90,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013502090206020308]⟩,⟨2,0x2025f2b9d3ef858396,0x110101021100,[.raw 2 0x35ddf5f 25 0x138020a370f350532052f1423021d061a06190218040d2315]⟩,⟨2,0x327873b691f4d61d2c,0x1001200111000,[.raw 2 0x1f7f57f 26 0x137023735372f012a0a211620361f201b20190a0f160e01d715]⟩,⟨2,0x1aa6063bb0d8f25104,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x137020535052b0a230220021f02190215020e0a11]⟩,⟨2,0x1672a64c1efc8df1f4,0x110101011200,[.raw 2 0x35ddd7f 6 0x13802013202]⟩,⟨2,0x22c7d77b04ad110ff6,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x1590d968beb1f185c4,0x110201010001,[.raw 2 0x35fddfd 25 0x1330214370a3605350f340127021f021d041b0c1a02192315]⟩,⟨2,0x31d41326470b80133c,0x1001010110021,[.raw 2 0x1f775fd 25 0xa370f350532052f1423021d061a06190218040d2315013102]⟩,⟨2,0x195d329f8e4b12ea2e,0x110011200111,[.raw 2 0x35f5fd5 21 0x535052b0a230220021f02190215020e0a11013702]⟩,⟨2,0x51ec30d81f5626203e,0x110100201100,[.raw 2 0x35dff5f 28 0x1370136012d022308012a01290128012701261421141a461901af11]⟩,⟨2,0x4217fc234deabd786,0x110101210000,[.raw 2 0x35dddff 31 0xa3819371e36193505341e330530052e0126462302200a1932190132020304]⟩,⟨2,0x26de55de8952430ac,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13402012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x16696b71c37187ab34,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12f02013502230209020602030a]⟩,⟨2,0x3f143f7744c2f0be0,0x1001010100112,[.raw 2 0x1f777d7 8 0x132020133020304]⟩,⟨2,0x65b6d643b00c0eb58,0x1001010200111,[.raw 2 0x1f77fd5 34 0x1320201af387d377d35193432337d311930192e0428012702de230a20321901fa1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t305.length) := [(0x11bb299e1bc7c8ce898,3,16),(0x117e4afc3f9c192e1a,9,38),(0x432620ddc7daee49a8,13,14),(0x366d3626bf5ab61f80,13,18),(0x2461434b7ee143ef8a,13,43),(0x1b4d44b091d049a1b8,14,14),(0x2afe4111a5e9fc24f0,14,16),(0x7b7c9c32193036dc8c,14,22),(0xe945aaaba77c6d67e0,14,43),(0x10b8f1623d5864ef08,14,47),(0xa81fc4cb3d0195e3e,14,55),(0x6a8be1dffa36233ff0,15,43),(0x4cbd7b1eb1759dba,15,45),(0x1dc4268b8862ae1202,16,56),(0x4d42eda6155f106d62,17,53),(0x8596ed494234dec028,17,55),(0x1ae3805903295ab276,18,47),(0xb47b712bfb0a87d7a0,18,56),(0x1123c5e5826a87c29a8,19,35),(0x934860c9277be84204,20,35),(0x2fc995483d7b7fb70,21,38),(0x218670134631a58afa,21,48),(0xd2904f6ddb09590b0a,22,45),(0x4af843f09fb852cee6,23,51),(0x695d81c9a7f317aedc,23,53),(0x10dec565279c759684,24,35),(0x95d7c2a18f036ff62c,25,25),(0x346dfbae3518ac2c6c,25,27),(0x6c4f02b7abd802d42,25,48),(0x89d7e55eff7b2e9c50,25,52),(0xa0f777315d2361134c,26,35),(0xcfa24183dc8344a966,26,43),(0x110bc65670bec10d46,26,45),(0x11f596107823095882,26,53),(0x6d0f2017ee2950232a,26,55),(0x7104745c0c47cd160,27,27),(0xa6f5d24c4391237d60,27,48),(0x686b83a87bc20fc24,27,51),(0x8c5f0f6e5f193e68a4,27,53),(0xb2e0f497ffac0b488,27,54),(0x7d25913de4bd650c2,29,51),(0x43d05f3a25ff61094,29,54),(0x1eb1fb5426ec3a7db0,30,45),(0x1afe1ae480b1deb5a8,30,49),(0x913f8b050cb1cd82c,31,31),(0x8e559c659d58e8073e,31,53),(0x2ed48f7d2bd93e8e5a,31,54),(0xa5057c28dd19033df6,31,56),(0x5e8a99f6ced9deaa22,32,45),(0x7798181703865da5c,32,51),(0x7698999089b645ee48,32,53),(0x307f8a25a310065708,33,49),(0x557ebdf3ef76092130,33,56),(0x79ad688215984c378,35,38),(0x642b7d461e94fc952,35,39),(0x1aedbc13d98eafd740,35,40),(0xc35afcbaea298a02a,35,41),(0x2f1f6dae51ecf96ac,35,42),(0x51b3cdd8b768d4c66,38,52),(0x1008a3268710b88e51,38,54),(0x11d159678da6a0d6dd,38,55),(0xfdeb092e35c743a17,39,46),(0x20a013abc6167a619,39,49),(0x4e4f3bb3da7a2d4cf,39,52),(0x33f9452726881af4c,39,54),(0x52fbdc4e5be14ad6a,40,48),(0x74144864061292162,40,52),(0x104aaf70e95130e6e9,40,56),(0x7d394b05d8675f752,41,45),(0x7246c769e5f34e7d,41,52),(0x474c7c15adcf47edc,41,54),(0x4b40b3e72acf8e044,41,56),(0x930faa899b3b9fab3,42,54),(0xa0572d46070a492c9,42,56),(0x53d018302f7c1ddb71,43,43)]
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
theorem conclusion : AffineWireTree.Solves t305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N305

namespace W113Vega13.C00.N306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc9674a31cac450,0x110201000110,[.raw 2 0x35fdfd7 31 0x136024b3701c835372f142d08280e21161d581a4818581724162412049219]⟩,⟨2,0x477af102ac1628,0x110101001120,[.raw 2 0x35ddf5f 30 0x1310269380f371e350f2f2d2e2d2b0129061d221a1e190618240d01dc19]⟩,⟨2,0xe8393013512a38,0x110101210100,[.raw 2 0x35ddddf 37 0x19361935193305ee2f0d29022606a02304c4200a1d02a21b0a19018c0d0bdc190138020304]⟩,⟨2,0x1a656e18c70ec2c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020138020a020606]⟩,⟨2,0xa97e0ff3b033d2,0x1001210110100,[.raw 2 0x1f775df 35 0x5380f351e322d2f0a2e0a2b0226061d0c1b0a191c18080d6919013801330131020308]⟩,⟨2,0x59e8e6a153f690,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0xb8ccd6068d494e,0x110201010001,[.raw 2 0x35fddfd 21 0x133023738373101270a1f0a1a20180a140a136911]⟩,⟨2,0x121144a9ede0b1a,0x1001010110021,[.raw 2 0x1f775fd 30 0x69380f371e350f2f2d2e2d2b0129061d221a1e190618240d01dc19013102]⟩,⟨2,0x9587ad5c1ab298,0x110211000111,[.raw 2 0x35f5fd5 26 0x3735372f012a0a211620361f201b20190a0f160e01d715013702]⟩,⟨2,0x4bcbad06c440e4,0x1001210111000,[.raw 2 0x1f7757f 12 0x13702070401330132013106]⟩,⟨2,0xf5c1b4ca8d72fa,0x110100201100,[.raw 2 0x35dff5f 28 0x1370136012d022308012a01290128012701261421141a461901af11]⟩,⟨2,0x2bdc9abd7cea7e,0x10100211100,[.raw 2 0x3ddfd5f 27 0x12e020a380536053405300a23021f02190212020e020d0a0b0f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t306.length) := [(0x27d36a486d9cd2c,3,19),(0x738d84473be936,6,39),(0xa74c11cdbfdb82,6,40),(0x51198d6c02adf0,9,13),(0x6ad79ca2e27594,13,17),(0x150ad58545abc9c,13,18),(0x15fa8c307298c8,13,27),(0x4f876528a4186e2,13,43),(0xd1563e124e656a,13,45),(0xbafda011b08172,13,48),(0x24b313c7e25eac,13,50),(0x1b646ba42b891f6,13,55),(0x10a61538e3eedbc,14,14),(0x3c68e52b465874,14,15),(0x14c31f43639ac84,14,16),(0xbf78acf72aee14,14,22),(0x12db015c8d1f184,14,24),(0xa69d6ec73fbfe0,14,29),(0x17e43d215ef614,14,38),(0x408597e6a7f910a,14,43),(0x15bc1185bfbc480,14,45),(0x1b3fed763759218,14,53),(0x37a01117b447d88,14,55),(0x607d9be104ee16,16,49),(0xdf6fa8eeb8637a,17,43),(0x47ec394c455790,18,51),(0xbb2ac0ad73cb1c,19,49),(0xd985b3e70fa1cc,19,51),(0x1ad51d2146e3a84,20,35),(0x13ac69606eefcc0,20,54),(0xbdb9b60377bf9c,21,35),(0x119b7a4601886d0,21,46),(0x7f9024b6a23d1c,21,54),(0x143f4b7836c540c,22,35),(0x2aba994442bd4c,23,51),(0xc474e1908343a,24,38),(0x39f90bcc88921a,24,39),(0x31e0c31a3bb22e,24,40),(0xa624061ac9730,24,43),(0x108c762d3a5e306,24,45),(0x103df58ea96568c,24,53),(0x65f359a5aa3b634,24,55),(0xa103450cf265c50,24,56),(0x21a77e83b6c72dc,25,25),(0x119f8d21433542e,26,45),(0x234f98a81a0acbc,26,52),(0x234f98a81a0acbc,27,35),(0x607d9be104ee16,27,54),(0x6e130401b89166,30,49),(0x1b6ce9663e6cf3c,30,54),(0x28c4b6d4a84814,31,31),(0x21fced0a53c1494,31,45),(0x2b1499fcae09220,32,45),(0x234f98a81a0acbc,32,52),(0xf8767ba39c656a,32,53),(0x745a221bfffa3f0,32,55),(0x77e33ab5c2dc10,33,49),(0x68b62a66905e84,33,51),(0x12a4396b57bdcb0,33,54),(0x3311cf169128346,33,55),(0x707248a8ca296,35,39),(0x1d3f5403a37303,38,54),(0x2edbdeff7c82ae,39,46),(0x1d95e5ac1aeef2,39,54),(0x6bf9631d6cba07,40,46),(0x2dd8200b177c36,40,51),(0x397717b6823b96,42,51),(0x11d4a1505712b194,43,43),(0xa65724c3d7636b,43,45),(0x5c4dff56e582326,43,55),(0xfecd76b11bc27d,45,45),(0x58926b68a7cc298,46,56)]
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
theorem conclusion : AffineWireTree.Solves t306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N306

namespace W113Vega13.C00.N307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x339191409f16253e44c,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201340209020106]⟩,⟨2,0x11765e64504267e4c7fa,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0xf3e4007b64ee5eba990,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x8e108ca2e7e906841f2,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013502090206020308]⟩,⟨2,0x117db7902e07689a0258,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201370209020306]⟩,⟨2,0xf05df138622986d11b6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,0x1ad2c51be712f935ffcc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x1eb445399576c038a856,0x110201000110,[.raw 2 0x35fdfd7 19 0x136020535053302190418021602120a030a0f]⟩,⟨2,0x8dfdddc4b6e7698fd1e,0x1001010100112,[.raw 2 0x1f777d7 8 0x132020133020304]⟩,⟨2,0x12288cec4c54ee637d68,0x110011000211,[.raw 2 0x35f5ff5 8 0x13702012c020904]⟩,⟨2,0x45466b1989d97bddd76,0x1010010200111,[.raw 2 0x1df7fd5 27 0x5370536053505340533052f052c0a2302190616020d0f17013002]⟩,⟨2,0x64375e8d091d14d3718,0x101101211000,[.raw 2 0x375dd7f 27 0x1300205370536053505340533052f052c0a2302190616020d0f17]⟩,⟨2,0x6bf39c9fa2dda7df9ee,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t307.length) := [(0x4c1b7189a2a3480abbbc,3,15),(0x26693fbaa31d22da50e,3,38),(0x1115dcb8d3761498677c,3,40),(0x32d2cfd12d8e7e46006,3,41),(0x12134feedbed380afb58,9,28),(0xe788ab93cdcd96e496c,9,29),(0x20d968e56a8746a1d62,9,39),(0xef3fb29459e0e47246c,13,14),(0x116696154cfc74e0db80,13,17),(0x9bc9297dca1e8270c70,13,18),(0xa83e694f99e22840d78,13,25),(0x324fe9b9d13117b6c800,13,35),(0xa917392901719e47ef12,13,44),(0xee2796d4acd8b21f0e0,13,49),(0x13da0fefaf83750e09e4,14,14),(0xdb561b77829b1338b30,14,22),(0x6e0b9a1b0d2c8e9af0,14,26),(0x7bb64dc2f87678f31f90,14,35),(0x1227c9d5fa42343abf6,14,39),(0x2caca8dcf5e2d4bfeb3e,14,53),(0x2924601b8abc66d19522,17,43),(0x60b3012ac3ee5683d40,17,49),(0x24271ab26eb15ba78828,18,35),(0x4163993c915c549e0d92,18,55),(0x49ea05075ff83b49ef84,19,35),(0x463292668aaeca5a882,19,49),(0xdcba96d3c20a3d7920a,19,55),(0x3d80b173e69cbae5ab20,20,35),(0xbd2eee88330a665d1a4,20,46),(0x280e6ddf7fdd01bd83c8,21,35),(0x244f91b2088adeba77e0,22,45),(0x6c232351e46eb767d2c,22,55),(0x18f531d2674661cc0c24,23,35),(0x280195239e645b621ade,23,51),(0xa08400d4fa4e50a0d82,23,53),(0x22978d9680858a18600,24,24),(0x41b04dd213bc56ef8c0,24,52),(0x2e27789abc5b8dd7bb4a,24,53),(0x1730beb097037f79e84,25,25),(0xd3f9a8565bda25f498,25,38),(0x24c812dc91a394aa443e,25,52),(0x320fcd95c8954f22b2b0,25,55),(0x4c6e1409ae7b338ad1dc,26,35),(0x200bbd7e219e586eb2e6,26,43),(0x15a5a809f08ed36efdec,27,29),(0xbf90f88b17ee608526,28,45),(0x8d90c6fa735f982092c,29,29),(0x22e0607e5372605912,29,39),(0x31122efe37bae4edfc,29,46),(0x66c6248210b198e7ac7e,29,48),(0x1e12c48efd5bddf4a438,29,54),(0x2d5058df6c1fb9c2ef20,32,53),(0x721493e17ddb43a3c15c,33,35),(0x4c2c7733de741a9eeb26,33,49),(0x1452af7de23ec89ac8c4,33,52),(0x10e884fa3e36743e2270,33,53),(0xff8cd7f39669b35360e,33,54),(0x266390c428734ec0b58,35,38),(0x820b11bfe35b376349c,35,39),(0x78c87df8ba863f522ee,35,42),(0x50d15b6af1e8177e8ea,38,48),(0x5abf5f8674813af9328,38,50),(0x11b47c8952418663aa20,38,52),(0x89e602c6ac1e8c8ca1,38,53),(0x865be7ad35ec59ddac,39,46),(0x534f827e477d30b6a47,39,49),(0x193643b7c0ae735ea1,39,51),(0xe76e7f8216884b42f3,39,54),(0x280e0b2c719c902dc51,39,55),(0x6dcce2ebc2189dcd2e,40,46),(0x36556fb812c93b430b5,40,48),(0x63c1decf0bf20e60132,40,51),(0x62527059f7501a22dcc,42,46),(0x10074adcfae30ab06dc45,43,44),(0x100595a44c1edecd830c,45,45),(0xc140407c57bd439c925,46,53),(0x2a67cb898791ce63b860,47,47),(0x29053f01d0e5164fce6f,51,53),(0xfa85b359f335cd0c0beb,53,55)]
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
theorem conclusion : AffineWireTree.Solves t307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N307

namespace W113Vega13.C00.N309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5e9b0c7c2a9e1c,0x1001210101110,[.raw 2 0x1f77757 10 0x1340209020106013302]⟩,⟨2,0x2f3a8cbacd63f04,0x1000200110100,[.raw 2 0x1fff5df 14 0x12f02013601350131020902060a]⟩,⟨2,0x4e037144ae054ec,0x110101010002,[.raw 2 0x35dddff 10 0x1330201360132013106]⟩,⟨2,0x1ba2c01b1b0f38,0x110101011002,[.raw 2 0x35ddd7f 10 0x1360133013106013202]⟩,⟨2,0x27954445242778,0x1001210101100,[.raw 2 0x1f7775f 27 0x1340209040a350f330a310a2c0a230421061d06190210020d2315]⟩,⟨2,0x5710dd110056db0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0xb219f57e1ff1dc,0x1001010100112,[.raw 2 0x1f777d7 10 0x1320201360133013106]⟩,⟨2,0x68eaee9cefc06da,0x1001010101112,[.raw 2 0x1f77757 10 0x1360132013106013302]⟩,⟨2,0x2a4311d8a328f80,0x110121000110,[.raw 2 0x35ddfd7 12 0x13701350131020608013602]⟩,⟨2,0x5a1ea04406dcebe,0x110101001210,[.raw 2 0x35ddf77 15 0x1310201370136013301320202020b]⟩,⟨2,0x1b9851e041015c0,0x1001210110001,[.raw 2 0x1f775fd 28 0x19363c355a325a2f1e2d0528241d021a181924180c1701d217013102]⟩,⟨2,0x56c3f7a5347bee0,0x1000100210100,[.raw 2 0x1fdfddf 16 0x12f020136013501310223020902060c]⟩,⟨2,0x17d2ad3ea994a0a,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13402012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t309.length) := [(0xf3caf4ab12a28c,2,39),(0x2f09e52db7dcf20,6,39),(0x2846392af59ec920,9,22),(0xfefb2e6bc212f28,9,29),(0x2b871ed9ce1fcba,9,39),(0xe4d43a331e9569c,11,44),(0x2387e2e82f0b7cc,13,14),(0x3792b85f068b49c,13,35),(0x4fbb82baf357ec2,13,43),(0x770eb216ddc00b8,13,49),(0xd6f0e18e5df1c62,13,54),(0x18371bc40130c98,14,14),(0x85c90b16778e11c,14,16),(0x7d4ee40f63f30,14,22),(0x358186497097c44,14,25),(0x1a615cc0201c90c,14,26),(0x665205362e26f30,14,33),(0x1376febc39119fe4,14,35),(0x56e5c884f0eb2ec,14,44),(0x20d52ac4415ff52,15,52),(0xbb3685729568aea,15,54),(0x10ee0fb82a0b6d0,16,35),(0xd88a3425ed5c706,16,49),(0x35b149a216cf65a,16,54),(0x150f8b6c46138474,18,35),(0x5336ab0ed76602e,19,49),(0x12a9bb8959348078,19,55),(0x19069f52e0126ec4,20,35),(0x2dfac75d2fbc030,20,48),(0x748f6d0537d02c,22,35),(0x9fda1f7af64fe38,22,45),(0xdf41787f489784a,22,52),(0x79aef4c7cdda90a,22,55),(0x4fed0fbd7b27f1c,23,53),(0x1e41dbbd18cc0c2,24,48),(0x13eb6c2d5571be0,24,53),(0x14119aa42f586ae,25,49),(0x3f6a3eb0fbf74d8,25,55),(0x315dd9d6645febac,26,35),(0x7c482b4cbfa8b6e,26,55),(0xa44c9e67de88ace,27,48),(0xbd0cdaacc92bb4a,27,53),(0x466d4c34312a6e8,29,29),(0xaac8721688c9c8c,29,48),(0x1909ac6970b2a202,29,51),(0xb450f0825a109a,29,55),(0xa17a37ac8e04f18,30,49),(0x97c530fb9f92f62,31,48),(0x20d52ac4415ff52,31,52),(0x2f17e4f939c7fca,31,53),(0x701d2764796a13e,32,53),(0x125c5035cbf871a8,33,35),(0xe5f8cd8c74a76ea,33,52),(0x4bff550a86ea270,35,39),(0x12e61315f91cb16,35,40),(0x1e1a32aa1c84bf8,35,41),(0x7a47bbfb520cda,38,48),(0x2aff5c9579de3d0,38,52),(0x2a8d1cc6da805,39,45),(0x671f7d1ab36c65,39,48),(0x2a47f820138ac5,39,49),(0x3722d482d7ca11,39,50),(0x2c2e18d400b3cf8,39,51),(0x29f1843b1bad354,39,55),(0x4f2b35c8f29314,40,48),(0xe2af5eded79261,40,51),(0x9c3cfbf1957914,40,52),(0xa3ad3464b65d2,40,54),(0x437666527725eb,41,49),(0x46134832e804c4,42,49),(0xc7d0a759b3e3dc6,43,43),(0x114211aabc432a9e,43,44),(0xa612cf933ba461c,43,49),(0x18dd70cb07b149bc,43,54),(0x11848e27b2f8931b,45,50),(0x54ddb4f0bc8dd4e,46,48),(0x2627c0c4a8bd14b2,53,55),(0x118731e328a28b51,54,54)]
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
theorem conclusion : AffineWireTree.Solves t309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N309

namespace W113Vega13.C00.N311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2cee81531f70bc04c6,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370209020706]⟩,⟨2,0xe0ddff08359debeb4,0x1001210101110,[.raw 2 0x1f77757 10 0x1340209020106013302]⟩,⟨2,0x23d1ac68c979f0b6a4,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380137013306013202]⟩,⟨2,0xf81781c4456fa3dea,0x110101010002,[.raw 2 0x35dddff 10 0x1330201380137013206]⟩,⟨2,0x9c54388e0a909b582,0x1001010111200,[.raw 2 0x1f7757f 10 0x1380201330132013106]⟩,⟨2,0x29e4460c55e0dc764a,0x1001010101112,[.raw 2 0x1f77757 10 0x1380137013206013302]⟩,⟨2,0x55c847b20b343f23a,0x110101000112,[.raw 2 0x35ddfd7 10 0x1330132013106013602]⟩,⟨2,0x1c49be74f8d6ed6ea,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x2e28df7355e4c1cd90,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201380133013206]⟩,⟨2,0x5309f68e0d2a0a7fc,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩,⟨2,0xda2b1bd18754cfd5c,0x1001210110001,[.raw 2 0x1f775fd 34 0x4bf3602ac3503c22f01962d122a072801b41d0a1a781901b4183c17089a17013102]⟩,⟨2,0x6c4a16ef0d35317f0,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13402012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x4d81211672c9ce164a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x3eff3ee6540668473e,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013702230209020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t311.length) := [(0xba7589e5b23242b4,2,39),(0x17b0e7268a64b04aae,6,39),(0x4d85ed298111d69a9e,6,53),(0x651d66f3546c2ce6cc,9,27),(0x16fecdb3f6e965ddc70,9,29),(0x2f1d9e146105b92c0,9,39),(0x1ade55c2e1399b6459c,9,46),(0x5a76b9bec570f2a60,13,14),(0x31b6ca2aaeef5e07ce,13,43),(0x2fcdcb48ac17f5bf52,13,48),(0x96f24ce31d1d66da52,13,49),(0x859e46e70b025ea72c,13,54),(0x48624fe6a4fb474c40,13,56),(0x3b2e88b8abc2764fc0,14,14),(0x3a99984d1c0b8cca68,14,16),(0x2c8e9b6d811449d038,14,25),(0x19e1dcbdf90aec19894,14,35),(0x19ebdfe46024afb1aa,14,43),(0xa628c4e8f5a91fbbb8,14,44),(0xb21d6c3d54c066cfe,14,52),(0x4d1ade711ad1ed280a,14,55),(0x1f113ab23911fbba50,15,52),(0x80fb3f89219a24a3be,16,56),(0xb0909a3cd3a6c2d3f4,17,35),(0x684c2bed6780e8106,17,52),(0x1780b9736074685b8e,18,43),(0x8b03afaf6961680c46,18,56),(0x196bbadd14da50454,19,49),(0x10a80a0756bd5e909e8,20,35),(0x8ed99096b4059cab78,22,45),(0x26206c0c139b3882f0,22,52),(0x113569ca8225fe49f4,23,35),(0x1dbc815c3ec4eff7c6,23,53),(0x92e318be855952223c,24,35),(0x16a9bc44650b0bff6e0,26,35),(0x43d1183870df5798a0,26,52),(0x463c19f3eed5cf76f6,26,56),(0x2474691279fafeed98,27,27),(0x7dcfc7cbab0a23550,27,35),(0x6796551a7222c37376,27,48),(0x2b89766f2372e11ede,27,53),(0x1b0682c376f413b634,29,29),(0x3cdcc92a34106af846,29,48),(0x45259ed120c328b55e,29,51),(0x366c5d6ac2715ed79e,30,48),(0x14cfd341ca46c82080,31,48),(0x5824b0eab9c020aebc,31,52),(0x428aa51988c4b940dc,31,53),(0x10762a3a82e69c75b66,32,55),(0xa878e18c94580cdbc8,33,35),(0x697f12f39b9bcee7fa,33,52),(0xd854f465d6d593ee4,35,38),(0x5735d8992ac831578,35,39),(0x2588124c0d60f6e86e,35,41),(0xac38eebce62cb3706,35,42),(0x7691d6f3cf03adcc3,38,48),(0x2178f8e586c54987b5,38,52),(0x1f29ff9cb1c3098a1,38,54),(0x3708c8e4aa72c0c7f,38,55),(0x491f272be36bd2d7,39,45),(0x79be74c7e51f29369,39,46),(0x8043dceece22ef1a8,39,50),(0x7037a70ea436007d9,39,51),(0x1188fee1bfa1df0677,39,56),(0x706eff841acef5f5a,40,51),(0x5ab44b155b9529ba3,40,54),(0x711a39fb5d754338be,43,43),(0x67563b39dff2b9d1b0,43,44),(0xf82c421d6c47dc0865,43,54),(0xbcb37c5afee0070d29,43,55),(0xabdc099bce98481da1,46,48),(0x3a9b7b05e01572ff64,47,47),(0x4829a5e196007c564d,48,53),(0x472c0dc5def8ecdf42,49,53),(0x885558f58609cf1569,53,56),(0xe94c950fded30305b0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N311

namespace W113Vega13.C00.N313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2bc62aadcaa6e,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350209020606]⟩,⟨2,0x2a2d02ca51a019e,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370209020706]⟩,⟨2,0x590377d5fd5fc0,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201340209020106]⟩,⟨2,0x3d2200c93fd4d8c,0x110101010002,[.raw 2 0x35dddff 10 0x1330201360132013106]⟩,⟨2,0x23d43c8aa331d80,0x110101011002,[.raw 2 0x35ddd7f 13 0x1390137013601330209013202]⟩,⟨2,0x62fba5dcb267648,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x298b3eaf8e98f74,0x1001010111102,[.raw 2 0x1f7755f 10 0x1390136013206013802]⟩,⟨2,0x226a48a6ccf8230,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x1335cec093525f8,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13402012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x506dcc8903edfa4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x339a4fd9653d84,0x110101200110,[.raw 2 0x35ddfd7 26 0x19387d3101962f042a012702ac23321e321d0a1b029313013602]⟩,⟨2,0x592a210dbe930ac,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013702230209020708]⟩,⟨2,0x5b29cf1fe1a554,0x1001010100112,[.raw 2 0x1f777d7 13 0x1320201390137013601330209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t313.length) := [(0x647d17b971b774,6,53),(0x2bda8d1822442a0,9,22),(0x65423d60cdba640,9,27),(0x13cfd7892ba75278,9,29),(0x124c9ca8e8b9350,9,38),(0x352ed6d651ab4f4,9,39),(0x3359ba5ba5df5d20,9,46),(0x2eef65639148520,13,14),(0x17b967db54776ab0,13,35),(0x3b065155c3beef0,13,43),(0x7625ae1767427c0,13,48),(0x12f0aaed3ff6e246,13,49),(0x2e8bbfa322fbb8c,13,52),(0x9f2d6be79b1eaa8,13,54),(0x2a1b94e9af7be48,14,14),(0x2c792cfb6a2c018,14,16),(0x10a7ba08b062950,14,25),(0xc34443df2ae100,14,26),(0x17fb6080b463a08,14,35),(0x240cd5cbee3c34,14,39),(0x9fcbcd0a5f91670,14,47),(0x24331a350c016f0,14,50),(0x9461e272e7c4328,14,54),(0x263a9835be688e8,15,49),(0x5c6aaad880635e0,15,52),(0xd0b8d5f91e57f36,15,54),(0xe32325be7f65288,16,35),(0x667cbe67214b81e,16,49),(0x19aaa114ccffaf0,16,57),(0x71eb81e9098c358,17,43),(0x562a120e60231b2,17,54),(0xf1fe986c6d97370,18,35),(0x6193c8c1a0d6608,18,57),(0x573bf2a6a43a360,19,57),(0x8f58ae5abbe7d40,20,35),(0x80ebdfbe5e101f8,22,45),(0x133013333d91a700,24,35),(0x41ff4eb1b1817c0,24,45),(0x15e32445b3f9ec8,24,48),(0xa0234ebfb6a89c,25,39),(0xcd5508a667fd78,25,45),(0xa260011a4e619ec,25,48),(0x1a3a03913c68892,25,49),(0x6a5bdbfc186b4e8,25,56),(0x1fb112fb4009c4b8,26,35),(0x6d6c7dde2e4f5ce,26,49),(0xbd5198b970ee580,27,45),(0xb15e4e6e09c5b04,27,48),(0xd10b183a98c20c0,27,56),(0xe3bd55d82ad9e64,29,48),(0x909a18d2660e174,29,51),(0x6f7af9e44b6d52e,30,49),(0x5807186cec7fb18,31,35),(0x85373393aa2160,31,45),(0x8f0bc988e740900,31,52),(0xe16e0d6518555c,31,53),(0x1be000aee6f8f23c,33,35),(0x288519a2b42115e,35,39),(0x1767da6c87d9844,35,40),(0x412ed343e28b15c,35,42),(0x1565eaf37bab3e,38,48),(0x2dc765d5bef5cfa,38,52),(0x6a50293804c385,38,54),(0xf455c585288aee,39,50),(0x31c1da818ad7078,39,57),(0x684551a975fdd2,40,57),(0x23393217cbcd566,43,43),(0xd14fd918150a8d4,43,44),(0x1612117fc48485b4,43,49),(0x211742b186484fe7,43,54),(0x2464aa32d845c3e,43,55),(0x11d0477db108716,46,46),(0x151d63e5c14b44d8,46,48),(0x456e90e4216c184,46,51),(0x1c02856206ece0b2,46,56),(0x174fe89277fa3292,48,53),(0x2444c73f5265b816,54,54),(0x29ac0cace22c171e,55,57),(0xa8daf206cd976e0,56,57)]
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
theorem conclusion : AffineWireTree.Solves t313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N313

namespace W113Vega13.C00.N315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x28b95c8e0799c0ada4ac,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370209020706]⟩,⟨2,0x1bc3c2f1ca44cee69b20,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0x8c9db0c7dca93825360c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x34fe991017d08198da0,0x1001200110100,[.raw 2 0x1f7f5df 10 0x12f0209040137020704]⟩,⟨2,0x2cff661cc0e176b9dabc,0x1001010100112,[.raw 2 0x1f777d7 8 0x132020133020304]⟩,⟨2,0x5e2de95ed703422564e4,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x1de57de85dbc3d2d1f34,0x110201010001,[.raw 2 0x35fddfd 21 0x133023739373101270a1f0a1a20180a140a136911]⟩,⟨2,0x153545a4147b22a25fa4,0x100101210100,[.raw 2 0x37ddddf 14 0x13a0138012b060139020a020306]⟩,⟨2,0x9333f650005072bb71c,0x110102001110,[.raw 2 0x35dff57 15 0x13102013a0139013601330206020b]⟩,⟨2,0x4afeaa6769ff10496680,0x110101001120,[.raw 2 0x35ddf5f 29 0x131020196391e353c2e1e2c3c2b01290c1d221a24190c18300d028917]⟩,⟨2,0x1ecab594d33971433b5c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x1ee866df84da8e5aa880,0x1001010110021,[.raw 2 0x1f775fd 29 0x196391e353c2e1e2c3c2b01290c1d221a24190c18300d028917013102]⟩,⟨2,0x127c46ec47d4ccc8d46c,0x1001012110001,[.raw 2 0x1f775fd 15 0x13a0139013601330206020b013102]⟩,⟨2,0x75412ebedf74e9436d7c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x2f6e971d7d8b94bdcd34,0x1001210101100,[.raw 2 0x1f7775f 23 0x13402090405380535052c02210220021d0219020d0f11]⟩,⟨2,0x1c0756c1823ab4a01ffc,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013702230209020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t315.length) := [(0x35408b7d7b3ac96bd5c,3,39),(0x33970d99946a2a9aff52,3,40),(0xe3e20d86e78671296be0,9,22),(0x1208310ed3f4bc25a31c,9,38),(0x2254e6177a244fb4a4bc,9,39),(0x1592e4dfc6b54c0926a0,13,13),(0x1a169deb3f9daea32ba0,13,17),(0x4e05de1d6db93230bb48,13,35),(0x188eef5849829867910a4,13,43),(0xdcd8293d1ee4d7a928,13,48),(0x3a6f8dd573393a6dea90,14,14),(0x6cf8599d6531515439b0,14,16),(0x27f1c7b762d80845ae30,14,17),(0x757a799871ddb092160,14,22),(0x2c0a3a006851eba88958,14,26),(0x59f4970868183b62e608,14,35),(0xd5c73f4aabb07a8c0f84,14,43),(0x463fd89029f3b3a9c88c,14,44),(0x11d9ce6b563adb9726f10,15,52),(0x1237fe8bf9c2c7f2dcfa0,15,54),(0xfd95ba172d3a26dffd34,16,49),(0xb6ae7737b61c3b577e1c,17,43),(0x4acd4af2d37ff18ceb74,17,54),(0xb1ff10991fcb63c4a4,18,38),(0xa64687703e4061ba9b80,18,49),(0x2d5a67fca6448010e710,19,35),(0xcafb0d5b904a75053668,20,35),(0x85a23abbe56434d3fdb4,21,46),(0xc3f77473a47b4f8d9bdc,21,51),(0xfbcf06bab72edfe01260,21,57),(0x34fef14e69a4911dc1cc,21,58),(0x1b0a8f642375c2d32718,22,22),(0x3027e9efe67b5dfe6190,23,35),(0x12a04c11b1520a0e5cdd8,24,35),(0x7a0e9e5bcdead52ea8,24,39),(0xc99156e3274662d33b18,25,58),(0x28df0062e5cdf4cacbbc8,26,35),(0xe37b0e3683c548739c74,26,52),(0x7e20699e53bc9260d076,26,54),(0x632b11844d54669cadfc,27,45),(0x3c35df9603d177e42f8,27,46),(0x11fa38fc1d2b804c3600,27,51),(0x42567118997e5dd2601c,28,46),(0x3194cd16b756354c55f8,29,29),(0x87789fd1739b7e73bbf4,29,46),(0x13f8375a6e11a2c5914f8,29,48),(0x6a9e232b5c7740e1024c,31,49),(0x4d010c7a34f7e88cc8d4,32,52),(0x636e717d851480ca62b6,33,49),(0xd7e9b080f2844f27efc,35,41),(0x18b5a2f4de87924bac5e,38,44),(0x2512c3cb379d59b848a,38,45),(0xbae4c3db017d35bb8a8,38,48),(0xebed70e1bd678d96e9a,38,52),(0xe5d3cffcb0f0bdf2130,38,54),(0x8cfb50315f3f43dbd44,38,55),(0x24c461032893c7b2f48c,38,57),(0x163d6d8421ab3b8b0482,39,45),(0x2456d50d7723ee6cdda6,39,46),(0x1a4abef8466f4e415927,39,49),(0x44547c44b2e1784ddc10,39,58),(0xf61e72e6448511e60c,40,46),(0xb3fb87dff734eb78a67,40,49),(0x16ca49f36a12560c6b1a,40,51),(0x1aedc3b7516fbe53b544,40,58),(0xe70012701276a8c7f6,41,49),(0x427014b3263e554aa653a,43,43),(0x3aef06f81aed0af673c3,44,44),(0x967f5c2c8de10c86c22e,45,45),(0x1fdd64ab80cd368e8e7e0,46,56),(0x30e18186768fb8c0aef8,46,57),(0x5d19dd94877bb5b50bcf,47,47),(0x1d21c94fab7df4f1662b2,48,53),(0x5c363a1895ce853a7c0c,53,58),(0x1b292b55d677c58f6fc44,56,58),(0x4db5e8c7dcb4522fc0a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N315

namespace W113Vega13.C00.N316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x689d6719f4a458,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,0x2dd88e4fdc8c1c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x35640f96edfdd4,0x110101001120,[.raw 2 0x35ddf5f 30 0x131020f3a69390f350f2f2d2e2d2b0129061d1c1a1e190c18240d01cd19]⟩,⟨2,0x8692e2b981320,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040139020a04]⟩,⟨2,0x1068d23a0bcae0,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020204013602]⟩,⟨2,0x24aed275abb718,0x110201010001,[.raw 2 0x35fddfd 21 0x133023739373101270a1f0a1a20180a140a136911]⟩,⟨2,0x58dbe0cec8710,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xa5f4b3006b118,0x1001210101100,[.raw 2 0x1f7775f 30 0x1340209041e3a1e351e331e311e2f012916210c200c1d18190c0d019117]⟩,⟨2,0x18d3c500f2da8,0x110101200110,[.raw 2 0x35ddfd7 26 0x19387d3101962f042a012702ac23321e321d0a1b029313013602]⟩,⟨2,0x2b6086e12a9d8,0x110211000011,[.raw 2 0x35f5ff5 10 0x138020704012c020904]⟩,⟨2,0x36176856fe040,0x110100200110,[.raw 2 0x35dffd7 16 0x1350131012f022302090a0136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t316.length) := [(0x84a5123b9160,2,38),(0x740fd9dd6e0efc,3,43),(0x476290ae6afe6d4,3,58),(0x686b514891f808,6,39),(0x43c6d2bfd29618,6,53),(0x291cfa3aefa7c0,13,13),(0x2ce6ebb44480,13,17),(0x17bb0707c7c0,13,25),(0xe6698d197fc500,13,35),(0x97d7aa7d4f7300,13,43),(0x1a8b0f65955d98,13,48),(0xc46ee5d7416e0,14,14),(0x1a578e27e6fa60,14,16),(0x27f774d063b410,14,18),(0x9e45a76eb6b80,14,22),(0x56b214e6604ec0,14,24),(0xa3b7880745f70,14,26),(0xa13f03dc65f8,14,39),(0x6754dd49b4030,14,42),(0xa89bd5bc024708,14,43),(0x49067062dff558,14,45),(0x2ea9d38dfb12e0,14,57),(0x127e4cef12ecc28,14,58),(0x7d9ba177f7e784,15,49),(0x26f6afbda82520,15,54),(0x657392fa88ddd8,16,49),(0xc9658dc69a78,17,43),(0x10c28fcece8ac0,18,51),(0xeb9df41f4b5d50,21,46),(0x1fb612a2e78aa8,22,54),(0x5425e522b79450,23,35),(0xdb75688b7f29a8,23,51),(0xf493ab8bf60940,24,35),(0x19961c188ee8e0,24,38),(0x1b5474f35bf810,24,47),(0x5d1b9c8f624040,24,48),(0x5c5237019ba5c8,24,52),(0x6e5f5e62c78a88,24,57),(0x18a933543c96f98,24,58),(0x179549620fe6c0,25,25),(0x1bf78f197c0d60,25,35),(0xcc4c49896b6c0,25,52),(0x5e991ddcc2c48,26,38),(0x17e7eea44968e8,26,52),(0x2612e5dca5488,26,54),(0xb1bec036ec888c,29,49),(0xdc64accfea6d8,32,47),(0x324f8ed59411b0,32,49),(0x57233584d6fd60,32,51),(0xecec5046773498,32,58),(0x2c9ab8c8c2190,33,38),(0x70414d42ab40,33,47),(0x3b8ed108c11d8c,33,51),(0xff92a4107f048,33,52),(0x7500751541e38,38,43),(0x3628f5eeba110,38,51),(0x80142736e77d3,39,46),(0x31dbb616e716a,39,51),(0x7e11b212c92c1,40,46),(0xa010418a85c88,40,51),(0x2161d11a9874c,41,49),(0x20ff0170e7b6c,41,51),(0x335cfe9b4b209e8,43,43),(0x1febeb7d78c8e0,43,44),(0x223cf009cf2102,43,54),(0x17cbcddeed30d54,43,58),(0x433a811f3f4008,44,54),(0x21e3695fe94b0c,45,45),(0x1febeb7d78c8e0,46,52),(0xb04ccd5bc2f887,46,55),(0x1ce8b923c10d04,46,56),(0x2314f6a155b6fc9,46,57),(0x42ae2f7eabe9f8,47,49),(0x1954199a3ae528,47,51),(0x2b01957931c744,54,54),(0x642ff62a71165a,54,58)]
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
theorem conclusion : AffineWireTree.Solves t316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N316

namespace W113Vega13.C00.N318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3a00c9417fe59c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x25e0d982148164,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x2ac2f0b8c29d34,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13402012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x35f580af2def6,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020133020104]⟩,⟨2,0x23335f7e6151e8,0x1001010101112,[.raw 2 0x1f77757 8 0x132020304013302]⟩,⟨2,0x28b79f7747480,0x110101011200,[.raw 2 0x35ddd7f 10 0x1360133013106013202]⟩,⟨2,0x2679828093fec0,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201360133013206]⟩,⟨2,0x78975c385d06a,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360201330132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t318.length) := [(0x90e4233ece42c2,1,14),(0x2b94ee2e20e13a,1,43),(0xea23befdcf85d0,3,13),(0x21450fbf11f94c,3,14),(0x14530851b90cf7e,3,53),(0x2e43d450870df34,3,54),(0x39eb732bac5670,7,14),(0x2cd599c7353e024,9,29),(0xade06af137f4c,9,39),(0x16494986168a94,9,47),(0x3f11c61d397216,11,54),(0x56b411f9b743d8,13,14),(0x4bde3c18110548,13,35),(0x5a1dedefa774a2,13,43),(0x6d6913b18b91e2,13,52),(0x736fe20d2ed1e,14,22),(0xae7d931e93ff4,14,25),(0x164e336281733c,14,26),(0xcbf9ae12ed2dc2,14,35),(0x288b86fd5a7309,14,46),(0x13688238b3702d,14,49),(0x566cab6d2f8150,14,52),(0x1b8a7eb5f5caa6,14,54),(0x2756e5f9b30594,16,45),(0x3e1469517d02a,16,52),(0x5dc0b6bc7cedf4,16,53),(0x1c9111ff49c442,17,52),(0xb3b0a30b852114,18,35),(0x51154c90cee5e4,18,45),(0x1813474a12334e,18,47),(0x4b3fe8b47ef04,18,51),(0x11c6ffc540f6bc,18,53),(0x13abb1504430e8,19,53),(0xe04545ef776ea0,20,35),(0x4f1cd2ca931706,22,45),(0x17ed2c56b0284,22,47),(0x44a8dff22a7406,22,52),(0x258206c8d681a4,22,53),(0x10e0fc602cd8c0,23,35),(0x218e4cab53ca3a,25,43),(0xa86c982a88888,25,49),(0x6a57f8d22e756,25,53),(0x3230692df28b56,25,54),(0x1585ce25859f1c8,26,35),(0x65ab28731d813c,26,43),(0x1e638293bbef0,27,27),(0x5e7712a8d60020,27,35),(0x93e9a2e448a08,27,48),(0x12d9e7626af96a,27,49),(0x41df0421988cd0,29,35),(0x525983a64fa9d6,29,47),(0x9a199cf4a92be,29,51),(0x164cbfe0703638,30,43),(0x55afe76191c294,31,49),(0x24f02aa485ad70,33,35),(0xff1d4fac6282de,34,45),(0x1b0d1b22a9138c,35,39),(0x294ad55b450f0,35,40),(0x1060745dfbc310,35,41),(0xa247f7bfff32d,38,52),(0x22e03a9c6b9de,39,45),(0x56de12a92e716,39,48),(0x5ca9c8b6c3692,39,52),(0x2e60e152410e7,39,53),(0x12715ea8346d7,40,52),(0x96cf3b1357cb5,42,49),(0x27681c7e3849b3,43,43),(0x1b7cc48902ccd2,43,47),(0x6b2cab7471da42,43,49),(0xc0bc91ec81c413,43,54),(0x2457c65e097108,45,45),(0x2457c65e097108,45,50),(0x62d894e93a6fb5,45,52),(0x27681c7e3849b3,46,48),(0xafad1b4c00f9,47,47),(0x7a92eff29fcc6c,47,49),(0x70547b3eade6a1,47,50),(0x12fc2d2992a08dc,48,51),(0x1a50f7c6a55554,49,49),(0x7c485f66402600,49,51),(0x1c7827dab2a151,49,53),(0xaa0d833160ef43,50,54),(0xfb38bf14a13be8,52,54),(0x4815f7163f7cc4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N318

namespace W113Vega13.C00.N319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e756ee27835e8c,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201360209020706]⟩,⟨2,0x101147a4cf8742c8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x2667018745e1644,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020304013202]⟩,⟨2,0x765b078d35b8df8,0x110101010002,[.raw 2 0x35dddff 8 0x133020132020304]⟩,⟨2,0x3932e7a1baae74,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f02090401360207020306]⟩,⟨2,0x330e18b034916fc,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040136020704]⟩,⟨2,0x3f9f99f22aec17c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x1773fea24ab2f1c,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13402012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xf59a569442de54,0x111211000011,[.raw 2 0x3575ff5 10 0x1360209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t319.length) := [(0x4ac6f09f30414160,3,13),(0x2800b6175948d358,3,15),(0x1102c0baee3c5c08,3,26),(0x13b38f6c1c16b3c0,3,33),(0x51bdd39fe98c7744,9,46),(0x5e2902dbe5f4bf0,13,14),(0x7d04b7ceeee5c8,13,18),(0xeb2a1c383c5540,13,26),(0xe11acf17c3155e4,13,43),(0x16527a7d0b2dbd4,13,50),(0x1f8725c7532ca970,13,52),(0x41fda6a19189990,13,53),(0x40de5d036c346e8,14,14),(0x103eaa21f461f08,14,21),(0x183b4f2053682e8,14,22),(0x2232745801fb7ff8,14,35),(0x2acb3ca024d9728,14,46),(0x8f1ba7235390790,14,47),(0x71b31e6ceb0190,14,53),(0x20ad774145f1e994,15,52),(0x4b0e16c9c9da52c,16,43),(0xc7b9d3a7a5fdb90,16,53),(0x540cbc47ceac854,18,43),(0x46ed2f01057c038,18,53),(0x65d0db0be13ad50,19,35),(0xbc50988ab5d5878,20,35),(0x5d08a5688087318,21,45),(0x9b5fe3f1668a98,21,49),(0x11ab67418da69e4,21,53),(0x45a2297697f890c,22,45),(0x798b029cc349c34,22,49),(0x38d1c38cf7ce4f8,22,53),(0x3b2c6c2d122a7e8,23,35),(0xc154fe749ba4360,23,53),(0x5bdbd83d84888e8,24,35),(0x5a5cc090d2ba7cc,24,52),(0x3fcf175e170bfe0,25,31),(0x6b3fc90335fc38,25,53),(0x317a5e363cdbf3e0,26,35),(0x3a7986fcbdf3f8,26,43),(0xa2416457236fdc,26,53),(0x502745f77782d8,27,27),(0xb8a975ae9deef38,27,35),(0xa667544b124de30,27,48),(0xbc04e2aa2ee836,27,49),(0x41ed6c873f21bf8,28,45),(0x20c482fc5c5fae4,28,49),(0xd0639ba5f873c30,29,29),(0x7cab125224b29c,29,43),(0xdbd637d75665898,29,48),(0x15689b603fd38de,29,49),(0x3b2e8a9899895f0,31,31),(0x30a8f5055aafe1e,31,49),(0x124e4eaa84279100,31,52),(0x5684aecaa570680,31,54),(0x3bda8281dbb7598,32,48),(0x5f56db3a6e63008,32,54),(0x255d88c8f000f608,33,35),(0x12bade1939af8950,33,43),(0x44d6c6751b7de20,33,53),(0x12a96f75a401ce18,33,54),(0x2477713d5bb32e0,35,39),(0x2bc607864a8a768,35,40),(0x5167d65806a5a08,35,41),(0x760245c706e804,35,42),(0x78ab58e50aa926,38,52),(0x350e4277d13682,39,45),(0xd9a4342ea151e,39,46),(0x937b5ccf609b8c,39,53),(0x164463f8a5e31a,40,43),(0x5c03c4363bce50,41,43),(0x99571cb54ed0cd,42,49),(0x39b8dbfd262c10e,44,44),(0x26b406c357fa606c,44,53),(0x35ade1b34e29d4e,45,54),(0xd21fd6b384af4d2,46,48),(0x154109188dc0fee,46,50),(0x429d13786e385e8,46,52),(0x4d4bf211064f05ea,46,54),(0x748beed95b19919,49,54),(0x8f90863990135fe,50,51),(0x74639196ac809f6,51,54),(0x79f135ccbf4ffce,52,52)]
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
theorem conclusion : AffineWireTree.Solves t319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N319

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve319 : AffineWireTree.Solves t319 goal := N319.conclusion
theorem solve318 : AffineWireTree.Solves t318 goal := N318.conclusion
theorem solve317 : AffineWireTree.Solves t317 goal := AffineWireTree.combine t317 l317 goal solve318 solve319
theorem solve316 : AffineWireTree.Solves t316 goal := N316.conclusion
theorem solve315 : AffineWireTree.Solves t315 goal := N315.conclusion
theorem solve314 : AffineWireTree.Solves t314 goal := AffineWireTree.combine t314 l314 goal solve315 solve316
theorem solve313 : AffineWireTree.Solves t313 goal := N313.conclusion
theorem solve312 : AffineWireTree.Solves t312 goal := AffineWireTree.combine t312 l312 goal solve313 solve314
theorem solve311 : AffineWireTree.Solves t311 goal := N311.conclusion
theorem solve310 : AffineWireTree.Solves t310 goal := AffineWireTree.combine t310 l310 goal solve311 solve312
theorem solve309 : AffineWireTree.Solves t309 goal := N309.conclusion
theorem solve308 : AffineWireTree.Solves t308 goal := AffineWireTree.combine t308 l308 goal solve309 solve310
theorem solve307 : AffineWireTree.Solves t307 goal := N307.conclusion
theorem solve306 : AffineWireTree.Solves t306 goal := N306.conclusion
theorem solve305 : AffineWireTree.Solves t305 goal := N305.conclusion
theorem solve304 : AffineWireTree.Solves t304 goal := AffineWireTree.combine t304 l304 goal solve305 solve306
theorem solve303 : AffineWireTree.Solves t303 goal := AffineWireTree.combine t303 l303 goal solve304 solve307
theorem solve302 : AffineWireTree.Solves t302 goal := AffineWireTree.combine t302 l302 goal solve303 solve308
theorem solve301 : AffineWireTree.Solves t301 goal := AffineWireTree.combine t301 l301 goal solve302 solve317
theorem solve300 : AffineWireTree.Solves t300 goal := N300.conclusion
theorem solve299 : AffineWireTree.Solves t299 goal := N299.conclusion
theorem solve298 : AffineWireTree.Solves t298 goal := N298.conclusion
theorem solve297 : AffineWireTree.Solves t297 goal := AffineWireTree.combine t297 l297 goal solve298 solve299
theorem solve296 : AffineWireTree.Solves t296 goal := N296.conclusion
theorem solve295 : AffineWireTree.Solves t295 goal := AffineWireTree.combine t295 l295 goal solve296 solve297
theorem solve294 : AffineWireTree.Solves t294 goal := N294.conclusion
theorem solve293 : AffineWireTree.Solves t293 goal := AffineWireTree.combine t293 l293 goal solve294 solve295
theorem solve292 : AffineWireTree.Solves t292 goal := N292.conclusion
theorem solve291 : AffineWireTree.Solves t291 goal := N291.conclusion
theorem solve290 : AffineWireTree.Solves t290 goal := AffineWireTree.combine t290 l290 goal solve291 solve292
theorem solve289 : AffineWireTree.Solves t289 goal := N289.conclusion
theorem solve288 : AffineWireTree.Solves t288 goal := AffineWireTree.combine t288 l288 goal solve289 solve290
theorem solve287 : AffineWireTree.Solves t287 goal := AffineWireTree.combine t287 l287 goal solve288 solve293
theorem solve286 : AffineWireTree.Solves t286 goal := AffineWireTree.combine t286 l286 goal solve287 solve300
theorem solve285 : AffineWireTree.Solves t285 goal := N285.conclusion
theorem solve284 : AffineWireTree.Solves t284 goal := N284.conclusion
theorem solve283 : AffineWireTree.Solves t283 goal := N283.conclusion
theorem solve282 : AffineWireTree.Solves t282 goal := N282.conclusion
theorem solve281 : AffineWireTree.Solves t281 goal := AffineWireTree.combine t281 l281 goal solve282 solve283
theorem solve280 : AffineWireTree.Solves t280 goal := N280.conclusion
theorem solve279 : AffineWireTree.Solves t279 goal := N279.conclusion
theorem solve278 : AffineWireTree.Solves t278 goal := AffineWireTree.combine t278 l278 goal solve279 solve280
theorem solve277 : AffineWireTree.Solves t277 goal := AffineWireTree.combine t277 l277 goal solve278 solve281
theorem solve276 : AffineWireTree.Solves t276 goal := AffineWireTree.combine t276 l276 goal solve277 solve284
theorem solve275 : AffineWireTree.Solves t275 goal := AffineWireTree.combine t275 l275 goal solve276 solve285
theorem solve274 : AffineWireTree.Solves t274 goal := N274.conclusion
theorem solve273 : AffineWireTree.Solves t273 goal := AffineWireTree.combine t273 l273 goal solve274 solve275
theorem solve272 : AffineWireTree.Solves t272 goal := N272.conclusion
theorem solve271 : AffineWireTree.Solves t271 goal := N271.conclusion
theorem solve270 : AffineWireTree.Solves t270 goal := N270.conclusion
theorem solve269 : AffineWireTree.Solves t269 goal := N269.conclusion
theorem solve268 : AffineWireTree.Solves t268 goal := AffineWireTree.combine t268 l268 goal solve269 solve270
theorem solve267 : AffineWireTree.Solves t267 goal := AffineWireTree.combine t267 l267 goal solve268 solve271
theorem solve266 : AffineWireTree.Solves t266 goal := AffineWireTree.combine t266 l266 goal solve267 solve272
theorem solve265 : AffineWireTree.Solves t265 goal := N265.conclusion
theorem solve264 : AffineWireTree.Solves t264 goal := N264.conclusion
theorem solve263 : AffineWireTree.Solves t263 goal := N263.conclusion
theorem solve262 : AffineWireTree.Solves t262 goal := AffineWireTree.combine t262 l262 goal solve263 solve264
theorem solve261 : AffineWireTree.Solves t261 goal := AffineWireTree.combine t261 l261 goal solve262 solve265
theorem solve260 : AffineWireTree.Solves t260 goal := N260.conclusion
theorem solve259 : AffineWireTree.Solves t259 goal := AffineWireTree.combine t259 l259 goal solve260 solve261
theorem solve258 : AffineWireTree.Solves t258 goal := AffineWireTree.combine t258 l258 goal solve259 solve266
theorem solve257 : AffineWireTree.Solves t257 goal := AffineWireTree.combine t257 l257 goal solve258 solve273
theorem solve256 : AffineWireTree.Solves t256 goal := AffineWireTree.combine t256 l256 goal solve257 solve286
theorem solve255 : AffineWireTree.Solves t255 goal := N255.conclusion
theorem solve254 : AffineWireTree.Solves t254 goal := N254.conclusion
theorem solve253 : AffineWireTree.Solves t253 goal := AffineWireTree.combine t253 l253 goal solve254 solve255
theorem solve252 : AffineWireTree.Solves t252 goal := N252.conclusion
theorem solve251 : AffineWireTree.Solves t251 goal := N251.conclusion
theorem solve250 : AffineWireTree.Solves t250 goal := AffineWireTree.combine t250 l250 goal solve251 solve252
theorem solve249 : AffineWireTree.Solves t249 goal := AffineWireTree.combine t249 l249 goal solve250 solve253
theorem solve248 : AffineWireTree.Solves t248 goal := N248.conclusion
theorem solve247 : AffineWireTree.Solves t247 goal := N247.conclusion
theorem solve246 : AffineWireTree.Solves t246 goal := AffineWireTree.combine t246 l246 goal solve247 solve248
theorem solve245 : AffineWireTree.Solves t245 goal := N245.conclusion
theorem solve244 : AffineWireTree.Solves t244 goal := N244.conclusion
theorem solve243 : AffineWireTree.Solves t243 goal := N243.conclusion
theorem solve242 : AffineWireTree.Solves t242 goal := AffineWireTree.combine t242 l242 goal solve243 solve244
theorem solve241 : AffineWireTree.Solves t241 goal := N241.conclusion
theorem solve240 : AffineWireTree.Solves t240 goal := N240.conclusion
theorem solve239 : AffineWireTree.Solves t239 goal := AffineWireTree.combine t239 l239 goal solve240 solve241
theorem solve238 : AffineWireTree.Solves t238 goal := AffineWireTree.combine t238 l238 goal solve239 solve242
theorem solve237 : AffineWireTree.Solves t237 goal := AffineWireTree.combine t237 l237 goal solve238 solve245
theorem solve236 : AffineWireTree.Solves t236 goal := AffineWireTree.combine t236 l236 goal solve237 solve246
theorem solve235 : AffineWireTree.Solves t235 goal := AffineWireTree.combine t235 l235 goal solve236 solve249
theorem solve234 : AffineWireTree.Solves t234 goal := AffineWireTree.combine t234 l234 goal solve235 solve256
theorem solve233 : AffineWireTree.Solves t233 goal := AffineWireTree.combine t233 l233 goal solve234 solve301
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4404 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5255 := eval_mask w 5255 l5 (by decide +kernel)
    have v185 : Valid t185 x := by
      refine push_valid 38 t5 ⟨negLinear l5, true⟩ x v5 ?_
      change 0 < evalLinear (negLinear l5) x
      rw [evalLinear_neg, e5]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e185 : evalLinear l185 x = signedMass w 3406 := eval_mask w 3406 l185 (by decide +kernel)
    have v186 : Valid t186 x := by
      refine push_valid 38 t185 ⟨l185, false⟩ x v185 ?_
      change 0 ≤ evalLinear l185 x
      rw [e185]
      exact hpos 3406 (by decide)
    have e186 : evalLinear l186 x = signedMass w 3416 := eval_mask w 3416 l186 (by decide +kernel)
    have v232 : Valid t232 x := by
      refine push_valid 38 t186 ⟨negLinear l186, true⟩ x v186 ?_
      change 0 < evalLinear (negLinear l186) x
      rw [evalLinear_neg, e186]
      exact neg_pos.mpr (hneg 3416 (by decide))
    have e232 : evalLinear l232 x = signedMass w 3409 := eval_mask w 3409 l232 (by decide +kernel)
    have v233 : Valid t233 x := by
      refine push_valid 38 t232 ⟨l232, false⟩ x v232 ?_
      change 0 ≤ evalLinear l232 x
      rw [e232]
      exact hpos 3409 (by decide)
    exact solve233 x (fun j => hw.nonneg _) (weights_mass w hw) v233
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
