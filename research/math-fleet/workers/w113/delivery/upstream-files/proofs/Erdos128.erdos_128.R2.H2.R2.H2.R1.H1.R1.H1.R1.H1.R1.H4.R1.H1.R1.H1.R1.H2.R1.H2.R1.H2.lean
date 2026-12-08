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
def t320 := AffineClosure.negative t232 l232
def l320 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t321 := AffineClosure.positive t320 l320
def l321 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t322 := AffineClosure.positive t321 l321
def l322 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t323 := AffineClosure.positive t322 l322
def l323 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t324 := AffineClosure.positive t323 l323
def l324 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,1,-1]
def t325 := AffineClosure.positive t324 l324
def t326 := AffineClosure.negative t324 l324
def t327 := AffineClosure.negative t323 l323
def t328 := AffineClosure.negative t322 l322
def l328 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t329 := AffineClosure.positive t328 l328
def t330 := AffineClosure.negative t328 l328
def t331 := AffineClosure.negative t321 l321
def l331 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t332 := AffineClosure.positive t331 l331
def l332 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t333 := AffineClosure.positive t332 l332
def l333 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t334 := AffineClosure.positive t333 l333
def t335 := AffineClosure.negative t333 l333
def l335 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t336 := AffineClosure.positive t335 l335
def l336 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t337 := AffineClosure.positive t336 l336
def l337 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t338 := AffineClosure.positive t337 l337
def t339 := AffineClosure.negative t337 l337
def l339 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t340 := AffineClosure.positive t339 l339
def t341 := AffineClosure.negative t339 l339
def t342 := AffineClosure.negative t336 l336
def l342 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t343 := AffineClosure.positive t342 l342
def t344 := AffineClosure.negative t342 l342
def l344 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t345 := AffineClosure.positive t344 l344
def t346 := AffineClosure.negative t344 l344
def t347 := AffineClosure.negative t335 l335
def t348 := AffineClosure.negative t332 l332
def l348 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t349 := AffineClosure.positive t348 l348
def l349 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t350 := AffineClosure.positive t349 l349
def l350 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,-1,1,1,1]
def t351 := AffineClosure.positive t350 l350
def l351 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t352 := AffineClosure.positive t351 l351
def l352 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t353 := AffineClosure.positive t352 l352
def t354 := AffineClosure.negative t352 l352
def t355 := AffineClosure.negative t351 l351
def l355 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t356 := AffineClosure.positive t355 l355
def t357 := AffineClosure.negative t355 l355
def t358 := AffineClosure.negative t350 l350
def l358 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t359 := AffineClosure.positive t358 l358
def t360 := AffineClosure.negative t358 l358
def t361 := AffineClosure.negative t349 l349
def t362 := AffineClosure.negative t348 l348
def t363 := AffineClosure.negative t331 l331
def l363 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t364 := AffineClosure.positive t363 l363
def t365 := AffineClosure.negative t363 l363
def l365 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t366 := AffineClosure.positive t365 l365
def l366 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t367 := AffineClosure.positive t366 l366
def l367 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t368 := AffineClosure.positive t367 l367
def t369 := AffineClosure.negative t367 l367
def t370 := AffineClosure.negative t366 l366
def l370 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t371 := AffineClosure.positive t370 l370
def t372 := AffineClosure.negative t370 l370
def t373 := AffineClosure.negative t365 l365
def l373 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t374 := AffineClosure.positive t373 l373
def l374 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t375 := AffineClosure.positive t374 l374
def t376 := AffineClosure.negative t374 l374
def t377 := AffineClosure.negative t373 l373
def l377 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t378 := AffineClosure.positive t377 l377
def t379 := AffineClosure.negative t377 l377
end W113Vega13.C00

namespace W113Vega13.C00.N325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,42828,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201380132013106]⟩,⟨2,92146,0x110101010201,[.raw 2 0x35dddfd 12 0x1380131012f020008013302]⟩,⟨2,0x5fe0b,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205380a36052e021e021d0216040d140f]⟩,⟨2,0x1cfa8,0x1001010101210,[.raw 2 0x1f77777 12 0x1330201380131012f020008]⟩,⟨2,0x3b2c4,0x110101001210,[.raw 2 0x35ddf77 23 0x131021938053505340f32142f052d061a021702152313]⟩,⟨2,28134,0x110101011200,[.raw 2 0x35ddd7f 10 0x1380131012c06013202]⟩,⟨2,12645,0x110100120100,[.raw 2 0x35df7df 12 0x1380131012f022208013702]⟩,⟨2,32635,0x1200100101100,[.raw 2 0x1fdf75f 19 0x1350205380a36052e021e021d0216040d140f]⟩,⟨2,37830,0x1100100201100,[.raw 2 0x17dff5f 17 0x135020538052e021e021d041902160a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t325.length) := [(14659,0,0),(29214,0,1),(29147,0,2),(29063,0,3),(29509,0,4),(29180,0,5),(28520,0,6),(29540,0,7),(29567,0,8),(29932,0,9),(28861,0,10),(29361,0,11),(28577,0,12),(14621,1,1),(29439,1,2),(29047,1,3),(28855,1,4),(29617,1,5),(29531,1,6),(29474,1,7),(29320,1,8),(29227,1,9),(29082,1,10),(29119,1,11),(29181,1,12),(14727,2,2),(29472,2,3),(29454,2,4),(28957,2,5),(28594,2,6),(29437,2,7),(29085,2,8),(29409,2,9),(29130,2,10),(29328,2,11),(29374,2,12),(14507,3,3),(28524,3,4),(29759,3,5),(29831,3,6),(29339,3,7),(29781,3,8),(29638,3,9),(29393,3,10),(28922,3,11),(28944,3,12),(0x8a89b,3,35),(0x20774,3,40),(0x2cc8ad,3,45),(0x36941b,3,47),(0x2012a0,3,56),(14133,4,4),(30042,4,5),(30477,4,6),(29129,4,7),(29999,4,8),(29597,4,9),(29676,4,10),(28606,4,11),(28678,4,12),(14370,5,5),(28727,5,6),(29243,5,7),(28709,5,8),(28800,5,9),(29091,5,10),(29843,5,11),(29740,5,12),(14358,6,6),(29898,6,7),(29043,6,8),(29059,6,9),(28208,6,10),(30160,6,11),(28917,6,12),(0x720333,6,36),(0x1c47e2,6,46),(0x142e4c,6,53),(14342,7,7),(28834,7,8),(28496,7,9),(29927,7,10),(29217,7,11),(30073,7,12),(14328,8,8),(28660,8,9),(29724,8,10),(29563,8,11),(30149,8,12),(14375,9,9),(30311,9,10),(29227,9,11),(30459,9,12),(14230,10,10),(29400,10,11),(28390,10,12),(6508,10,22),(0x29137,10,23),(0x4a4cb,10,25),(0x2d8c03,10,35),(14512,11,11),(29132,11,12),(14002,12,12),(0x57bbdc,12,35),(60002,13,25),(2389,14,40),(0x6a632,14,53),(2495,20,39),(0x29c8c,20,45),(0x271fe,21,49),(0x1954c,21,53),(0x81f6d,22,35),(0x1cabb,22,45),(0x5a02f,22,56),(81781,23,34),(1660,23,39),(0x449cd,23,46),(18714,25,29),(0x4a05a,25,34),(0x213ce,25,45),(0x8f612,25,53),(0x1f1d6,25,56),(73592,26,53),(0x19b5a,27,46),(0x87e07,28,36),(6615,29,29),(2802,29,31),(0x1419e3,29,35),(0x17d96f,29,36),(5807,29,39),(5327,29,40),(0x1d1ac,29,45),(0x5294a,29,48),(0x85965,29,56),(0xa3d80,32,53),(0x23a26f,34,45),(0x1fea80,34,47),(0xd06b2,34,48),(0x264082,34,51),(0xdd800,34,52),(91267,34,56),(0x3cafe1,35,36),(69463,35,40),(0x54f79,35,49),(0x2e77ec,36,45),(0x27ebb4,36,47),(0x436a17,36,56),(1339,38,53),(1055,39,39),(2683,39,46),(6310,40,48),(38926,40,49),(46778,40,51),(2062,40,52),(37273,40,54),(2923,40,55),(88117,40,56),(0x78e04,45,46),(0x21ae6d,45,53),(0x9c6a8,46,47),(90628,46,48),(70905,46,56),(32881,47,48),(0x32347,47,51),(0x5d4c8,47,53),(0x7b921,49,49),(0x1343b0,52,53),(0x6464a,53,55),(33415,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(827,![16,9,-4,17,27,-23,-6,-22,-31,-34,21,11,40]),(451,![15,-6,13,-14,-33,19,40,-19,4,-11,30,-20,14]),(1066,![17,-12,17,2,-7,-10,-40,-10,7,34,26,-15,8]),(146,![40,18,-20,-28,-24,30,-23,9,-16,1,-16,26,13])]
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
theorem conclusion : AffineWireTree.Solves t325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N325

namespace W113Vega13.C00.N326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 2 → CachedRows.Data := ![⟨2,0xb2899,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020a04]⟩,⟨2,0x419a7,0x110101001210,[.raw 2 0x35ddf77 25 0x131020f361e34142f232d05250a22021d0a190615020d2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t326.length) := [(33576,0,0),(64981,0,1),(65109,0,2),(65263,0,3),(66822,0,4),(64706,0,5),(64491,0,6),(64632,0,7),(64716,0,8),(65389,0,9),(65088,0,10),(65344,0,11),(65762,0,12),(32636,1,1),(65621,1,2),(65509,1,3),(64817,1,4),(65934,1,5),(65815,1,6),(65750,1,7),(65854,1,8),(65614,1,9),(65429,1,10),(65319,1,11),(65224,1,12),(32751,2,2),(65759,2,3),(65311,2,4),(65356,2,5),(65069,2,6),(65425,2,7),(65271,2,8),(65404,2,9),(65572,2,10),(65664,2,11),(65878,2,12),(32673,3,3),(65002,3,4),(65604,3,5),(65687,3,6),(65438,3,7),(65626,3,8),(65672,3,9),(65330,3,10),(65349,3,11),(65263,3,12),(0x4ba51,3,22),(41865,3,29),(33226,4,4),(65317,4,5),(65298,4,6),(64964,4,7),(65322,4,8),(65365,4,9),(64868,4,10),(64874,4,11),(64830,4,12),(32680,5,5),(65483,5,6),(65716,5,7),(65375,5,8),(65119,5,9),(65753,5,10),(65683,5,11),(65583,5,12),(32845,6,6),(65926,6,7),(65529,6,8),(65050,6,9),(65967,6,10),(65794,6,11),(65572,6,12),(56200,6,39),(0x24851f,6,53),(0x2e473c,6,56),(32960,7,7),(65705,7,8),(65283,7,9),(65703,7,10),(65517,7,11),(65265,7,12),(32712,8,8),(65155,8,9),(65794,8,10),(65719,8,11),(65597,8,12),(76910,8,45),(32816,9,9),(65643,9,10),(65811,9,11),(66093,9,12),(0x1f9f0c,9,34),(15902,9,40),(32738,10,10),(65376,10,11),(65191,10,12),(0x34495,10,40),(32688,11,11),(65323,11,12),(32747,12,12),(0x8930f1,12,35),(94052,13,22),(27420,13,29),(0x8032b,13,35),(0x55d97,13,52),(4685,14,40),(0xa5c11,14,56),(72780,15,45),(14928,16,29),(0xb8857,16,35),(0x70603,18,45),(0x2a499,19,35),(0x39d27,20,45),(2668,21,40),(0x7881d,21,45),(0x1f0d4,21,46),(95337,21,53),(34274,21,56),(15797,22,34),(0x1b8cc,22,35),(144,22,40),(0x65e0f,22,52),(0x2d785,23,34),(0x5a514,23,46),(0x5d440,24,45),(85000,25,29),(0x95111,25,34),(11894,25,39),(8790,25,51),(22913,25,52),(998,27,39),(0x9bf45,27,56),(23887,28,46),(42825,29,29),(99129,29,30),(0x33090,29,35),(5039,29,40),(11241,29,51),(88264,29,54),(0x27794,33,35),(0x1a6ec3,34,45),(0x360f3,34,51),(12892,35,40),(0x18866,35,41),(0xb21c2,35,44),(0x4e924,35,55),(0x397e05,35,56),(96184,37,48),(359,39,39),(148,40,45),(46981,40,49),(27771,40,52),(0x282d2,40,54),(31223,40,55),(36664,42,46),(36352,42,48),(0x2d096,45,45),(0x111384,45,46),(0x629f1,45,47),(0x1ec0d8,45,53),(0xd1ee5,45,56),(0x8bc85,46,46),(0x12df41,46,48),(0x1530e1,46,56),(0x397dc,47,48),(95084,47,51),(0xef78a,47,52),(0x1bf16a,47,56),(0x5db6c,48,48),(0x2b543,49,49),(93955,49,53),(0x7af39,49,56),(0x975b2,52,52),(0x174dfa,52,53),(0x1d5e16,52,56),(0x52440,53,55),(0x1b48b5,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(321,![26,-31,30,-25,-38,32,37,-2,32,37,-30,-32,-40]),(85534,![1,2,-2,1,2,1,-4,2,1,2,-3,0,-3]),(142,![40,-13,12,1,3,-15,-27,-28,-15,26,-13,2,24])]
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
theorem conclusion : AffineWireTree.Solves t326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N326

namespace W113Vega13.C00.N327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1eed57829f2ca8fb15d0,0x110101001210,[.raw 2 0x35ddf77 31 0x131021e3728364b34372f5a2d0128061d0a1a201906181015060e060d731b]⟩,⟨2,0x11a512d860605eb59900,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020a04]⟩,⟨2,0x112db938f7c72c889e20,0x110100201100,[.raw 2 0x35dff5f 24 0x137020304012a01290128012701261421141a461901af11]⟩,⟨2,0x8d891ad51039fb71540,0x210100101100,[.raw 2 0x3ddf75f 10 0x1370203040136020c04]⟩,⟨2,0x1d5f59494ec647cc580,0x1001010110201,[.raw 2 0x1f775fd 31 0x1e3728364b34372f5a2d0128061d0a1a201906181015060e060d731b013102]⟩,⟨2,0x4af80689ce4bf99da20,0x110100200100,[.raw 2 0x35dffdf 15 0x13702193101280a1a0c190a031e0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t327.length) := [(0x986fb9e17af1b1ab6a0,3,13),(0x6fe613190e7880d7f80,3,14),(0x7918573b63531365220,3,38),(0xca9446dc76d4a730c40,13,13),(0xda674f9f5808db4a80,13,22),(0x3886ef4fee2689aa90,13,44),(0xff94950665678219d0,13,49),(0xc4ff761536cc3369c40,14,20),(0xc365cd6c83537a1cc2,14,29),(0x56be12adb60a36dea0,14,36),(0x1104792de96c209169f0,14,49),(0x284da8c8a4fc25aeec20,14,53),(0x120304a40364a1acf50,15,53),(0x300f4e230750f0d02390,16,45),(0x3033a4ba23f1f5bde020,16,52),(0x21288a561574b062bb0,18,52),(0x11d41348f2bf0fbbb770,18,55),(0x2e843aeaef39deb8d50,19,46),(0x51ddbb675c6274e0b20,19,47),(0x2be75bc5c861b90ef20,19,55),(0x3a7b74d45e61c8a0e0,20,25),(0x2c1dfd7fdc59ea141e0,20,32),(0x481069e846d794bf6a0,20,35),(0xa273e42ffc636f8df0,20,38),(0x12ff711cd3ddd0c32950,20,45),(0x2b53afaafcccb65a7f90,20,52),(0x1e0a8e2a93ec86f749e0,20,54),(0x2116f007e8ad2756be30,20,55),(0xc0c9c2a93c61b24a462,21,29),(0x517b15b3d811ffc96380,21,36),(0xd1bc5b7aacaa0df0820,21,49),(0x65248d4fbd2a2be9ba0,21,51),(0x449bd7cc2797e97d1e0,22,22),(0x565f79573c5cfd6d840,22,34),(0xcff821c81c9d75a5fa0,22,45),(0x102c7056eb6928d615c0,22,52),(0xa9519572cd0f4639960,23,23),(0x22462fd5df37dadb640,23,24),(0x74f063553b40322dbe2,23,29),(0x11e129fa490f58a2130,23,55),(0x5773aed455ff186180,24,40),(0x1b47ce48fae11c757840,24,45),(0xf52e5ffb2fdc0a88b40,24,55),(0x3bf6a7ec18f664af5a0,25,25),(0xc4b58c0635f53fe3336,25,29),(0x5609e33f557ec9b348c0,25,36),(0xac3b064477f357bb54f0,25,51),(0xf925d60ec55075a62e8,26,29),(0x454cce677a3b88a0360,26,34),(0x50fb37883c58879c7ed0,26,45),(0x1b288b2855a6b6887710,26,47),(0x35fabfc72e86ff429d90,26,52),(0x97b18443b39d9742a50,26,53),(0x8c5f64a6b7be85eb490,26,55),(0x40368d8904699ac6710,28,55),(0xb1344205c3a9ee6f1c2,29,32),(0xa273e42ffc636f8df0,29,38),(0x12c84c9ad4d8ed9fc6a,29,40),(0x2aba3e0bb83da0fd5be1,29,45),(0x4904de4b2d51e0a9255,29,47),(0x126fbe48754a1434a9b1,29,52),(0x19aa95bbcf4f3c570d85,29,54),(0x2870b7d10dd16e690360,30,36),(0x8904477923a4ac76490,30,55),(0x33c669c9e2068fd7a50,31,55),(0x2ad872d10ac2732d7c60,32,36),(0x1cd80e18270c36c541b0,32,53),(0x306a127e49c48399f40,33,55),(0x11ea797345478d043c0,36,38),(0x4c29b794cf4a72e840,38,53),(0xc76727a1e5f150f80,39,40),(0x1ee98fcd42f1a3c6170,39,46),(0x536029ae51cfb9f44a0,39,49),(0x114e4f5218513944ed8,39,55),(0x492339b440b5c1d20c0,40,45),(0xed5e73413998f63a88,40,49),(0x1eda5d78362b6847f48,40,51),(0xf5f329c316ec1bc960,40,52),(0x62f438cbb14b20d398,41,46),(0x3651e751add74aa280,42,46),(0x314b1a148b705b3a8f48,44,52),(0x559dc7f2a5366b56370,45,45),(0x17a3117fc6743e1ae6a8,45,51),(0x3a37ae696ecfbcc471b8,45,53),(0x292be94386fb62043038,52,53),(0x37922c5367b905023a40,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N327

namespace W113Vega13.C00.N329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x6c419,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x27b6b,0x1001000111200,[.raw 2 0x1f7f57f 17 0x134020537052f041f021b0219020d0a0d]⟩,⟨2,0x5766e,0x110101001210,[.raw 2 0x35ddf77 27 0x1310237340532232f412d05252823041d0a1b1a190218080d4117]⟩,⟨2,15342,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,20576,0x110111000211,[.raw 2 0x35d5ff5 17 0x537052f041f021b0219020d0a0d013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t329.length) := [(1748,0,0),(4503,0,1),(4279,0,2),(4176,0,3),(3755,0,4),(3995,0,5),(4665,0,6),(4646,0,7),(4132,0,8),(4630,0,9),(4724,0,10),(4681,0,11),(4309,0,12),(2092,1,1),(4314,1,2),(4117,1,3),(4408,1,4),(4052,1,5),(4052,1,6),(3939,1,7),(4192,1,8),(4170,1,9),(4229,1,10),(4256,1,11),(4356,1,12),(2059,2,2),(4287,2,3),(4221,2,4),(4340,2,5),(4326,2,6),(4255,2,7),(4308,2,8),(4164,2,9),(4123,2,10),(4192,2,11),(4012,2,12),(2078,3,3),(4270,3,4),(4127,3,5),(4177,3,6),(4220,3,7),(4155,3,8),(4337,3,9),(4364,3,10),(4343,3,11),(4503,3,12),(67944,3,40),(0x234e2a,3,47),(0x202607,3,52),(1939,4,4),(4208,4,5),(4520,4,6),(4555,4,7),(4219,4,8),(4444,4,9),(4434,4,10),(4439,4,11),(4204,4,12),(2030,5,5),(4234,5,6),(4285,5,7),(4120,5,8),(4440,5,9),(4489,5,10),(4470,5,11),(4638,5,12),(1931,6,6),(3931,6,7),(4183,6,8),(4055,6,9),(4049,6,10),(4042,6,11),(4390,6,12),(0x291808,6,36),(0x1e5d7,6,51),(0xda92b,6,53),(1986,7,7),(4220,7,8),(4062,7,9),(4062,7,10),(4021,7,11),(4391,7,12),(2068,8,8),(4339,8,9),(4355,8,10),(4352,8,11),(4461,8,12),(1973,9,9),(3903,9,10),(3898,9,11),(3995,9,12),(1910,10,10),(3823,10,11),(3913,10,12),(1911,11,11),(3904,11,12),(1825,12,12),(71935,13,13),(0x5e351,13,45),(0x7b83a,13,49),(0xe8508,13,52),(0xc654d,13,55),(0x37276,14,29),(0x186e33,14,36),(0x26d48,14,49),(0xa7c70,14,51),(32231,14,53),(37531,14,54),(21096,15,29),(0x263d6,15,45),(0xb3808,16,45),(0x39ab2,16,52),(0x1b00c,21,29),(0x6279d,22,45),(0x1ccfb,23,36),(18633,24,25),(25509,24,40),(0x2f652,24,45),(0x6cb90,24,52),(0x30159,24,55),(7979,25,29),(0x114211,25,36),(0x19360,25,47),(0xc414b,25,51),(83441,25,54),(55293,27,54),(0x34a2f,28,45),(0x774d2,29,35),(11969,29,38),(35466,29,40),(0x4059d,29,43),(0x1a2df,29,45),(0x8795c,29,47),(0x256d4,29,50),(0xc819a,29,52),(0x206f6,29,53),(14648,32,53),(0x3333c,32,54),(0x1726eb,34,45),(0x2eb6e7,34,52),(0x1c3230,35,51),(0x17be8e,35,53),(0x11ab35,35,54),(29711,36,40),(0xdf4ee,36,47),(0x28646,37,54),(5391,38,49),(24840,38,53),(17112,38,54),(9388,40,45),(30210,40,49),(17058,40,51),(14293,40,53),(13792,40,54),(0xc8634,43,47),(0x1c867,43,52),(0x650b9,44,47),(0x9b156,45,45),(0x1a7ae7,45,52),(0xf6fa1,45,53),(0x34a69,45,55),(0x23510,46,52),(56051,47,48),(0x21b953,47,51),(33474,47,53),(0xb32b1,47,54),(218,48,54),(0xd5015,49,49),(0x244a22,49,55),(0x1baeba,51,52),(0x2f3d4,52,52),(0x3cfc1,53,55),(0x7816c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30563,![2,-1,1,-1,-4,-2,4,0,2,1,-2,-2,2]),(31164,![1,2,1,-3,-2,1,-4,1,1,3,-1,-1,-1]),(686,![40,-7,-6,6,23,15,-17,-19,8,-24,-28,-28,-17]),(874,![13,-23,14,-15,18,-19,-23,-21,-12,5,10,9,40])]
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
theorem conclusion : AffineWireTree.Solves t329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N329

namespace W113Vega13.C00.N330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2203e,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12f0201370131012d022302090a]⟩,⟨2,36921,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,92859,0x1001000111200,[.raw 2 0x1f7f57f 19 0x13402052f052d021f021e021d0219020e0a0f]⟩,⟨2,40879,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013702]⟩,⟨2,0x29cb4,0x110100121100,[.raw 2 0x35df75f 23 0x534052e052d052b0a230220041d0210020f1413013702]⟩,⟨2,0x2b131,0x2110100101100,[.raw 2 0x35df75f 39 0x6873606873501e13402932d08280127012604a6235a2001c81d01b410500e780d0bdc1b013702]⟩,⟨2,0x25fc3,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x1fa46,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,26565,0x110101001210,[.raw 2 0x35ddf77 27 0x1310237340532232f412d05252823041d0a1b1a190218080d4117]⟩,⟨2,30635,0x2101011010011,[.raw 2 0x3775df5 8 0x137020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t330.length) := [(8937,0,0),(16878,0,1),(17236,0,2),(16701,0,3),(17694,0,4),(16931,0,5),(16168,0,6),(16488,0,7),(16744,0,8),(16984,0,9),(16844,0,10),(16863,0,11),(17136,0,12),(8549,1,1),(16986,1,2),(17129,1,3),(16902,1,4),(17042,1,5),(17227,1,6),(17152,1,7),(17176,1,8),(17024,1,9),(17128,1,10),(17069,1,11),(16974,1,12),(8561,2,2),(16947,2,3),(17158,2,4),(17023,2,5),(16797,2,6),(16932,2,7),(16933,2,8),(16990,2,9),(17006,2,10),(16968,2,11),(17106,2,12),(8578,3,3),(16773,3,4),(17061,3,5),(17419,3,6),(17257,3,7),(17136,3,8),(17097,3,9),(17095,3,10),(17121,3,11),(17021,3,12),(43358,3,45),(0xcb971,3,52),(8815,4,4),(16965,4,5),(16333,4,6),(16612,4,7),(16777,4,8),(17002,4,9),(16882,4,10),(16891,4,11),(17150,4,12),(0x18c573,4,54),(8549,5,5),(17138,5,6),(17138,5,7),(17043,5,8),(17073,5,9),(17034,5,10),(17076,5,11),(17071,5,12),(9022,6,6),(17618,6,7),(17450,6,8),(17145,6,9),(17265,6,10),(17228,6,11),(16855,6,12),(8676,7,7),(17269,7,8),(17126,7,9),(17184,7,10),(17188,7,11),(16980,7,12),(8577,8,8),(17073,8,9),(17054,8,10),(17073,8,11),(16943,8,12),(8519,9,9),(17052,9,10),(17053,9,11),(17032,9,12),(8533,10,10),(17073,10,11),(17016,10,12),(0x184272,10,53),(8522,11,11),(17034,11,12),(0xc9695,11,29),(8575,12,12),(0x5930e,13,53),(24344,13,54),(24722,14,29),(6244,14,51),(75936,14,53),(0x4769d,14,54),(0x2b4d7,15,45),(93635,16,45),(0x4bd01,16,52),(92138,20,45),(0x4ba4a,20,54),(63828,22,53),(30278,22,54),(0x1e845,23,34),(0x1277db,24,35),(0x42795,24,45),(0x2ae2e,24,52),(41643,24,54),(11266,25,34),(0x7e094,25,48),(0x4ecfa,27,34),(83757,27,48),(0x69819,27,51),(19155,27,54),(0x1ebb8,28,29),(0x47d01,28,45),(66942,29,29),(0x40cc2,29,35),(26849,29,38),(18437,29,39),(49016,29,43),(0xbf312,29,45),(0x76871,29,46),(0x9b86b,29,49),(0xf5339,29,52),(0x655df,30,54),(0x74883,31,34),(0x95788,31,53),(81572,31,54),(0x5c82c,32,45),(0x3f4db,32,51),(0x55524,32,54),(0x47a7c,33,45),(0x204c64,34,47),(0xb4cae,34,51),(0xbdb6a,34,55),(0x88923,35,43),(0xf2d9c,35,51),(0x2df8db,36,48),(19016,38,53),(0x1dedb,39,45),(39936,39,48),(16469,39,51),(9330,39,52),(9463,40,43),(9433,40,46),(0x1897b,40,52),(0x17143c,43,52),(0x943d1,44,45),(0x120bf7,45,45),(0x9c9a0,45,53),(0x6bfb0,46,54),(0xc6e30,47,47),(0xe3880,47,48),(0x6553e,47,51),(44881,48,48),(0x635e3,49,51),(0x12b53f,49,53),(0x160ae2,51,52),(0x6b03a,52,52),(0xe2e81,52,53),(0x40d59,52,54),(0x4aaa6,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33146,![4,0,1,-2,-3,4,1,0,4,0,-4,-4,-4]),(26637,![3,-1,1,-1,3,0,-4,-2,-2,-1,-1,-1,1]),(1254,![34,-8,11,-13,26,-3,-40,-20,-16,-5,-9,-9,8])]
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
theorem conclusion : AffineWireTree.Solves t330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N330

namespace W113Vega13.C00.N334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x78e61338f7006121024c,0x1000120101100,[.raw 2 0x1fdf75f 8 0x138020135020b04]⟩,⟨2,0x5ab3592cb32c4c5cf56ec,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x125c1abc42e0c7206c520,0x100121100,[.raw 2 0x3fdf75f 22 0x1370202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x1ce1c7f3b830574e3780a,0x100111200,[.raw 2 0x3fdf57f 22 0x13702012a01290128012701261421141a460e01af11]⟩,⟨2,0x3223bfd58d33290191886,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xaa77c4f025c1e1231d6,0x1100120101100,[.raw 2 0x17df75f 8 0x138020b04013502]⟩,⟨2,0x565d0ec9c7ab538a730a,0x1100100120100,[.raw 2 0x17df7df 10 0x12f020b040135020304]⟩,⟨2,0x1c7aa00ee3496777da83a,0x1001010110201,[.raw 2 0x1f775fd 27 0x37340532232f412d05252823041d0a1b1a190218080d4117013102]⟩,⟨2,0x139fb8ff56f326ea5ad04,0x110101001210,[.raw 2 0x35ddf77 27 0x1310237340532232f412d05252823041d0a1b1a190218080d4117]⟩,⟨2,0x50d9b6746ecc4036de38,0x110201001110,[.raw 2 0x35fdf57 19 0x131020f380534052d0a23061d0219020d050f]⟩,⟨2,0x65fa8b318ff4d8faffd0,0x1111211000011,[.raw 2 0x1575ff5 17 0xf380a23061d020e020d0a03050d013702]⟩,⟨2,0x23ec18ab676614091b3fa,0x200111100,[.raw 2 0x3fff55f 17 0x137020f380a23061d020e020d0a03050d]⟩,⟨2,0x923b673ad5ad4245d83e,0x110210001101,[.raw 2 0x35f7f5d 19 0x12d020f38053405310a23061d0219020d050f]⟩,⟨2,0x23dca7b15a421d9bee26,0x1001001110210,[.raw 2 0x1f7d5f7 21 0x53405330531052f0220021d0419020e0a11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t334.length) := [(0x35bd082c584dfaa42d714,3,15),(0xbd5dd886d8db309e8504,3,38),(0xe2d2e2b48d0cbe2975de,3,41),(0xbb2356dfb143953490,13,13),(0xe5c709c8ed75c88c1b0c,13,35),(0x6eda111812eafa76a42a,13,40),(0xf92e8e9ad61cc9b003ac,14,14),(0xd46d8bf5f81cfd410830,14,18),(0x33c43c534036eb412a22,14,39),(0x1fe3e469deaf0beec80,14,40),(0xff0064ae5479cc0ab24,16,16),(0xd7580ecf98c71f5dad6c,16,31),(0xd36ac14a4021a8f2985c,17,18),(0xbe1bc8ac3b696cce34b0,18,22),(0x2a3a8b4452268c68875a4,18,26),(0xacba1d938f56a714e614,18,28),(0x254a0d8f0860822eda30c,18,32),(0x6f74b18edc04bf2480b4,18,33),(0x1fbd9c4326b62193c6be,18,38),(0x78363684a356cf90656d0,20,35),(0x1ae9fd63e2e6e036096f0,20,55),(0x1302af5e076e0ae16c8c,21,39),(0x321dc681b0c2c3ba59c20,22,26),(0x46743d57c1064dbeeb2,22,40),(0x3f438a8c497011c87eb58,24,35),(0x36e11ab7a49c173774a6c,24,52),(0x38600d0a54d8ce7987b84,24,55),(0x227a5079ca846252cd7c,25,25),(0x642f99c3259bcf86b484,25,29),(0x3b9f909373be1d0ad758,25,39),(0x2bec7aa8e6af1893beac,25,41),(0x6a8adb1617992cb5f25c,25,53),(0x57c5c5f86275661bf5318,26,35),(0x63e613cda5a25babf9392,26,45),(0x271b42483a9db3b3328c8,26,51),(0x3057c47e8787c1ada0c0,26,52),(0x13c58dd0073998b3ab734,27,28),(0xa271f887c0e00f78654,27,42),(0x7793ac2af3c7d07e32f4,27,55),(0x579e7db2b4782c2a18cb4,28,29),(0x4903a671fc525a101becc,29,29),(0x34f0449078c78ef8c1ee,29,39),(0x5d96a074f6750e720982,29,42),(0xf339846912c34ffff47aa,29,55),(0x510c0d2b6b38db991820,30,31),(0x14bbc7c0e5d89b6568d4,31,32),(0xa2938fc633cab6c5cf2,31,40),(0xe36c216869b129d68300,31,54),(0x2503a7634eadcfbe4d90,32,49),(0x41ac1e13175ebb61771c6,32,56),(0x1478fada89a625ba812ac8,33,35),(0x5670584be3f50201c32de,33,54),(0x1fcc28ae91b9e15d0bca0,35,38),(0x6b01d8896449ca28dd1c,35,39),(0x3318a78dd1a8de24fbe70,35,41),(0x5a7402a80d0d0069bae8,38,45),(0x5db178f850d7be6849dc,38,51),(0xd9dc3195eb552dc9acca,38,54),(0x7e0bbc903ff204375fed,38,56),(0x2a349eb427119a3ff92e,39,47),(0xca51a1b63c95b9dcb194,39,49),(0x9073051c4fb429b1729d,40,45),(0x348fa07b6ce977865927,40,51),(0x251012a104e16b903249,40,52),(0x5506d261c16dd7dc0d11,40,53),(0x109b2d1a392a2eb59e473,40,56),(0x23bc2d6c6d25f19fc6eb,41,49),(0x12e2a077a90f7defc0494,41,52),(0x116a096fc04f9b8c5cc7,41,54),(0xd9409aceb342c690aed,41,56),(0xa5809cf17eb18de5333d,42,45),(0x317fc3723a0ec7256e5c,42,50),(0x4126c76574bebfd92b19,42,51),(0x13e842ae92bd9694096b,42,53),(0x258b4f551a071a2a8e7a,42,54),(0x98724b42aa319ba7eff8,42,56)]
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
theorem conclusion : AffineWireTree.Solves t334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N334

namespace W113Vega13.C00.N338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb45a0d076a09bb2ed1dbe,0x110101001210,[.raw 2 0x35ddf77 25 0x13102143b0a3714340f2f0128061b041a06190217040e1e15]⟩,⟨2,0x91eb1a7230cf6b64c7e,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,0x763528c2c62dea49ae7ea,0x110010000211,[.raw 2 0x35f7ff5 28 0x13b021e355a345f313c2f01270a210c1d0c1830171815241101d217]⟩,⟨2,0xe25405947cdff3670d4fc,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b020130020c04]⟩,⟨2,0x82bd9b73a5735cf40134c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04013002]⟩,⟨2,0x1b1e1762c5604ce70185da,0x120010000111,[.raw 2 0x37f7fd5 39 0x13b0201af3a02933601c83504a63404a63101fa2f4b2c26280c27781d01b4190a15280d05a31b]⟩,⟨2,0x4c695095628b5df95029a,0x201101111000,[.raw 2 0x3f5d57f 8 0x13002013b020c04]⟩,⟨2,0x9ddfbece1703ad9308e9c,0x120101001110,[.raw 2 0x37ddf57 32 0x1310202933b4b3a64364b3501e13419337d2f10280427321d50190a0d01fa19]⟩,⟨2,0x208aba3ada6dae8d8d4b1c,0x100211100,[.raw 2 0x3fdfd5f 33 0x1370201af3b01af31092a0a290728092703f423141f46195a165a12640d05a319]⟩,⟨2,0x50ea072b1cbb52a0ef9e2,0x110121100,[.raw 2 0x3fd775f 10 0x1370207040138020c04]⟩,⟨2,0xfaed208b6750fa8145542,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013502]⟩,⟨2,0x61e8e4c0debbe76be92ae,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13b020c0401370209020606]⟩,⟨2,0x1d0cab7705a7b74ac5f26a,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x25631cd61bbe232eee65a,0x1111011020011,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460d01af11013702]⟩,⟨2,0xa722400e1afde19c0e48,0x1010010200111,[.raw 2 0x1df7fd5 34 0x1af3b01aa3a018236552f012902ac233419221510131010180d640c02d919013002]⟩,⟨2,0x70d6b962576b40896869c,0x110101010201,[.raw 2 0x35dddfd 31 0x143b053a0538233705310f2f01280221061d02120a0e020d28061e1b013302]⟩,⟨2,0xa36e147e26cdf4a86a1fe,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013302]⟩,⟨2,0x379229d173688d576ae3e,0x1021010110001,[.raw 2 0x1f775fd 32 0x2933b4b3a64364b3501e13419337d2f10280427321d50190a0d01fa19013102]⟩,⟨2,0x3b3c9876cd0fa7da43ee6,0x1111001020011,[.raw 2 0x157dff5 10 0x138020c040137020704]⟩,⟨2,0x48f6be5fa588622b6cdea,0x1011011020011,[.raw 2 0x1d75ff5 35 0x1af3a323601c83564346431192f4b2c022803271e1d5a190a1501820d03c21b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t338.length) := [(0x19217c4d57be33c0a3198,6,39),(0x148400897e9158b5c90848,13,13),(0x560dcf7a26e7ea7e12384,13,14),(0x84557fa0225cb202998a4,13,25),(0x8a038e020aaef421e655e,14,39),(0x193161d3730b41a80ac980,16,18),(0x1f5c08da933ae063591f44,16,22),(0x9f9588057789119eab644,16,23),(0x29bee5eb1da86b6aafac8,16,26),(0x63ef9bf54b8e4d99a7f80,16,32),(0x1c7480126f518cd689bdee,16,58),(0x9a99ef226198e1f737504,18,18),(0xc37d59eacd79e9324360,18,19),(0xe64f75c6f0da56b827360,18,32),(0x19e0db0d6f462a8a9cbfec,18,52),(0x1d5066da9266dafa2e8f74,19,52),(0x161c42d0fc718666182d10,20,25),(0x7e561a3a1f0d685495d0,20,40),(0x5ca81bf0ce1ce19e66630,20,55),(0x3b080e359ae4a9c94f767a,20,59),(0x202a5ad807cc512fd7d2c4,21,25),(0x7200b96d0a7d754a4fde,21,39),(0xbcfdeab717c8ba501020,21,40),(0x44aff9c220b6f24334f658,21,57),(0x2f6a441f0b4782976833a,22,40),(0x27b2118ec5f285bb624c60,22,51),(0x189bb05a19251be686dfe,23,39),(0x37d3df5810d68d9203ba2,23,40),(0x170ba3ce85428c3c89560a,23,54),(0x131ee57c1ea213c3c381da,23,55),(0x738e2cd9290ff96c10c6,24,40),(0x9f748cba88a1a5119e0a2,24,51),(0x5b9632bc33e535bad086fa,24,55),(0x54894c2c328a0d1c1ac70,25,25),(0x332538cd6a11c2e416e82,25,41),(0x23a81724cf41ad3182b120,25,58),(0x427d2eb841ab96d69064,26,40),(0xf7fbaaf657f24b9d1716,27,39),(0x2fea3c7dea50afa122d0c,27,40),(0x16f8af4f481380172b26a8,28,47),(0x9e226968ab38a0547801c,29,29),(0x14f6fd9bd2adfcdf2a09c,29,39),(0x1b87d8b39815553aa6178,29,42),(0x228af8875080b49d9815f2,29,48),(0x5060bd73366fc9bcfe9f1c,30,36),(0xe02f3fbe31b27024647e,31,40),(0x2b4a558bbda23c70ef2302,31,54),(0xec15b55b411ec48156dfc,31,57),(0x132331fe76d0b5e9e82068,32,49),(0x677d1e74ca7e15910802c,32,57),(0x24aafa2e544bb9e72a7e,33,40),(0xe4a4774a70d9ff12bab88,33,59),(0x79ce32ac7ff0489e27e06,35,41),(0x2b8270666cbcbea5b7590,36,38),(0x27a55031362f07c551a1,38,48),(0x66f7766f49652f444beea,38,54),(0x5f6b341e019a7eb3ce3c,38,59),(0x6205e9f20f9858afcb7f,39,39),(0xa98cb6fef7d589e56e13,39,49),(0x87a0736196ad7f636120f,39,52),(0x1747c4faf91b87bace575,39,53),(0x1b9190208806e413a52e11,39,55),(0x1fde1e8290c44595c2bb,40,41),(0x1b88ce6c292dd3f02ed70,40,46),(0x4d968537b7e21b62e8e55,40,53),(0x12c55faa1341f3dcbbbbe,40,58),(0x9cb74e529f4165cd7ef5,41,47),(0xb914ef18821be4e2fffa1,41,49),(0x5578134bc13695fb9951f,41,55),(0x7da32417cbb46b6610dc,42,47),(0x218735b1660ca291e12bd,42,54),(0x15eb41842cafe65125532,42,55)]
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
theorem conclusion : AffineWireTree.Solves t338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N338

namespace W113Vega13.C00.N340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x260d550d139b1b1a33541a3a,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,0x1c9dd24b5ecd3c2bfa0a4a0c2,0x1020110101100,[.raw 2 0x1fd775f 12 0x13c013b013a022308013802]⟩,⟨2,0x103304e630dc84adeadc941b2,0x110210000110,[.raw 2 0x35f7fd7 25 0x13c020f3b0a3a05380a37021f021d04190216021508121e15]⟩,⟨2,0x6f7adf795bcb978bdae76946,0x110210000111,[.raw 2 0x35f7fd5 15 0x13c01380132012d0224020b013b02]⟩,⟨2,0x861796a39846cfbe63061f5a,0x1001201111000,[.raw 2 0x1f7d57f 15 0x13b02013c01380132012d0224020b]⟩,⟨2,0xf7658e4bb9bd9b7af3a59cd2,0x100100121100,[.raw 2 0x37df75f 32 0x12b022d3b503a1e3664351e342331192f0421021d2019081506144e0d01f51b]⟩,⟨2,0x25a5871a215ede0341df08252,0x100111200,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xbb7deed0abe6c6d46ffc63e,0x1001010101210,[.raw 2 0x1f77777 12 0x133020138012f012d020608]⟩,⟨2,0xdd6feabd9c27095c81aaedb2,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020138022404]⟩,⟨2,0xae16f1174d7696bf49929a42,0x110101001210,[.raw 2 0x35ddf77 36 0x131024b3c02de3804bf3402ac3203c22f06d22d04280b266423281b02f219140e06eb19]⟩,⟨2,0x4afdc82941ef6ae3049375c,0x1001201111001,[.raw 2 0x1f7d57d 25 0xf3b0a3a05380a37021f021d04190216021508121e15013c02]⟩,⟨2,0x3564ab8afda5bc323c8a1896,0x1001001111201,[.raw 2 0x1f7d57d 27 0xa3a0a380f3714340a23041f041902150612040e14061917013c02]⟩,⟨2,0xfd1428ed179deb83d8d8936e,0x120110000110,[.raw 2 0x37d7fd7 12 0x13c02013b013a0138022308]⟩,⟨2,0x263f1537daeee813eb906664,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013502]⟩,⟨2,0x517ca188985f891ade19c41e,0x1001010110201,[.raw 2 0x1f775fd 36 0x4b3c02de3804bf3402ac3203c22f06d22d04280b266423281b02f219140e06eb19013102]⟩,⟨2,0x3e68156deaebe793959d7676,0x120010100110,[.raw 2 0x37f77d7 12 0x13c022304013b013a013806]⟩,⟨2,0x84fbc16b49291330171095e4,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013302]⟩,⟨2,0x357b322c8fac63d2f06496e2,0x1010010201101,[.raw 2 0x1df7f5d 25 0x13a0223040a3c053305310f30052f0a23041d041902131413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t340.length) := [(0x4884254253b1fc61feb467ef8,3,15),(0xc8a796ae78073a83dd239300,3,16),(0x94eab7c89f918e4482b0fa82,9,40),(0x24e16f89a16ec471c245a88c,13,13),(0x1c7fc87eaf42b45fd65d081d4,13,57),(0x1080a4ba0e6842945bd8e493c,14,18),(0x4ff14e86b704e72618ae7232,14,39),(0x32f167cba5f6a1ebd577034c,14,40),(0x12426b73782a5ac537a1c807c,15,51),(0x1917ed93fde165cf77acb924,16,16),(0x4cb3c1b21df52b8c20cb79538,16,35),(0x19259098d4add6a6dd19ecc8a,16,44),(0x1b6668fab174fb46723fa321a,16,52),(0x18a51c99e50d4d86ee4d4feae,16,58),(0x85ee7e589bc87310cb4e655c,18,18),(0x48d8f1b429c3b29d35d81fa,18,42),(0x1425b31e02b1ed056801fd32a,18,45),(0x3dba0ff2db0cd646bf21b075e,18,47),(0x3196647279af52392305247d6,18,49),(0x666d5ce9ad63a5b532990973e,18,52),(0x436c40feb7172c8b4a4d0afc,18,58),(0x1365353f464606e6ce161d2cc,19,45),(0xdaa0a13b70e2ab8dd592125a,19,52),(0x224a6648e4c0391fb4ea7ce08,20,35),(0x51a7fc93f846d9764c600e36,20,55),(0x4e79b636ddca170de42661bc,22,25),(0x27ec88b8462acce6bba8f47b2,22,45),(0x63f6982205aceab236f7208e,22,47),(0xfd0a70b28bdb6d156506825c,22,50),(0x29d1b7bd2c059836b3f549768,23,35),(0x12377d922252ef4fb4c211f2e,23,52),(0x3d9dfb99180a6233e9f1ca7c,23,55),(0x5268338def43d384391defd8c,24,35),(0x1e7a820ab4fa82e9e06811384,24,54),(0x22100dcef8cbed1706d6c9fea,24,55),(0x32711ec118020af691bc630,25,38),(0x220d75d90fcf2d70ef32bc3a,25,40),(0xcc3b87c4f9892e748382ac14,25,53),(0xa48ca8c13583b2c7c3a43235c,26,35),(0x8e6a52c7a43f67fdae270c1c,26,47),(0x1abeb58ca260b4e4d1c2e4452,26,58),(0x8b5e58027c6b726380a27ace,26,60),(0x59c575bf0ad6bcacec366d8a,28,45),(0x1754f6edc0e106dfeb0bc83be,28,55),(0x10f2ab72b7a4648da02dbd5dc,29,29),(0xd4f27880b87fe933eb733f0,29,40),(0x2f0004883580d5639ba6df312,29,48),(0x997a9a8e8b09d3392a5758ce,30,58),(0x63c32b31be32a5da198c159c4,31,35),(0x14ae5ee2feacbe342a509e2a6,31,49),(0x5e111b1bc787eda1a3e98a428,32,36),(0x30ecd91535a2cc877171e05e,33,43),(0x3025bb60f4b826d3ea9cf8bf6,33,45),(0x17f1baf7e15afc29a766649ca,33,55),(0x193604e402ec27882835a382,33,60),(0xe1e8d68ff0ce434186a76128,35,39),(0x5b8b62359eb74ebf549c3a1a,35,41),(0x487986e7535140dc51cd0a5d,38,54),(0xac6cf71a38e53eebb4e86665,38,55),(0x1bc9af10b109a40a5659497,39,39),(0xf4adae41b34841b67a9eb6e,39,49),(0x22ee7642de45b3bb9c5be222,39,59),(0x52c46d3d7f3dca6f7de7fa4,40,40),(0x12384bc9af8221ba2a4fcb2a,40,52),(0xac8da08e404d5a3b53eb5e3,40,53),(0x547e000bb7b82d5c2e2e51de,40,58),(0x4c2f404415abf74b8b2d142f,40,59),(0x65bc960b11a211cb0259054b,41,55),(0x357f2ccd6d699d7cc84df83,42,42),(0x1da8383ad21fa45508d20849,42,45),(0x22b2757ad343c86bc1c0428f,42,49),(0x31b9537db2e4746daaab5989,42,55),(0x21162dc212b35ed5379c6910,42,58),(0x131137aa0a721c91be0831b4,42,59)]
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
theorem conclusion : AffineWireTree.Solves t340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N340

namespace W113Vega13.C00.N341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5848a9710306f697fc032,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053905380a350530052d052b0a23021b0219060d1915]⟩,⟨2,0x35592a765efb42a9cd30a,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013502]⟩,⟨2,0xcc3007fec94e60cc6221c,0x100100121100,[.raw 2 0x37df75f 32 0x12b022d3b503a1e3664351e342331192f0421021d2019081506144e0d01f51b]⟩,⟨2,0x3c4187dd440ed14e1ba94,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053b053a0537053605350219080e0f0f]⟩,⟨2,0x1a02663d4f146d758175e4,0x100111200,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x263701c458b6d5df33a922,0x110110002110,[.raw 2 0x35d7fd7 6 0x13902013c02]⟩,⟨2,0x177b29ed049bbffb2dc148,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x34abcf84eb118f6b24a46,0x110101001210,[.raw 2 0x35ddf77 27 0x13102143819340532192f2d2d05251423021b12190618040e2d17]⟩,⟨2,0x6e1ffab20d59edb3d4aa6,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020138022404]⟩,⟨2,0x105d3b24c2e82ec22c572c,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13c02013902]⟩,⟨2,0x16b8bccf043557dd75174,0x110101010201,[.raw 2 0x35dddfd 12 0x138012f012d020608013302]⟩,⟨2,0x4a874e24d750e365745a8,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t341.length) := [(0xa1dc4545ee9ef1b58f08c,3,40),(0x582cedfb89989038f8f80,13,35),(0xea3531422f58781eea18,13,40),(0x109f8b07ac2a13ee25ca2c,14,18),(0x15395ef5b70ecd5f39c48,14,39),(0x40e1edf47f846022334218,14,60),(0x127bbaf9bec855595399cc,15,35),(0xe6a93f59a12888155944e,15,55),(0x21867e08e1dedd53f083b6,15,58),(0x65166c6733eabe2fb876d4,16,35),(0x3848a60463fa7bb5c30522,16,52),(0x7170783d3a485c94a8c23e,16,57),(0xd4e77beed5c7d73009c28,18,29),(0x36c9103952cc5c121c76d2,18,45),(0x48c2a754927d201b916a7a,18,47),(0x6df7f390b46e12ccda8f90,18,52),(0x1020f285e9e9ca22b2ad72,19,47),(0x95a2b16e61d418ffccb90,20,35),(0x128aa5414465608a3b6c4a,22,47),(0xaa8b8b4e577798b4a1816,22,55),(0x27956b3398cc1f8b87e748,23,35),(0x6dc959157e80c7d5a905b4,23,55),(0x2cb4208681a64c025304d2,23,60),(0x742f059a132126908c5a90,24,35),(0x32dacde98a4cb871457c0,24,54),(0x3cafc0754cee772972d17c,24,55),(0x5d5743d50339bb3ed37aa8,25,35),(0x2e2987a01b7f1a9023fd6,25,39),(0xe398e4a70529c607b2d4,25,40),(0x2d908e32987678ebcf890,25,52),(0x2001a99f4d650fbd2b310,25,54),(0x137e9cb27fc97872d693ee,25,58),(0x4f972e1e070b52f8606630,26,35),(0x13831e92428a101035dac,27,39),(0x18b22cb15f4cc13fa5ff6e,28,47),(0x2124fc9d2313e9ac2d120,29,29),(0xc1f4376302977e766ce0,29,40),(0x1782e95233fc9cd78c846,29,42),(0x1464b07e684a9f92da03a4,29,45),(0xebe2fb1d65e886b2ac32c,29,47),(0x995f7a03df43ff5c9894,29,48),(0x54a3fb6f1d63f8575f30,30,54),(0x196a2f25ce206f8948f8f4,30,58),(0x9f2c3e3dad81303f18fd4,31,49),(0x43e2c38db314ee0180b8f6,31,60),(0x1bd6f29a3b4fd012b96184,32,55),(0xec3abaae35f406dca7510,33,35),(0x7ec3631f1e513a8ca9bdc,33,45),(0xa494f98a3e0d77a323586,33,47),(0x340217fa6311d1d3e2c40,38,54),(0xf0e282a3865ef737e97b,38,60),(0x1c42b0d1acea30916fe6,39,39),(0x5307209d4611d9041a34,39,42),(0x206c51e6fc58e47ad6f73,39,45),(0x2cb1d15e311936783e10a,39,54),(0x81d7b314c17cf861584d0,39,60),(0xf25f4265f33817a29ec,40,40),(0x104e79ecf6cb824314571,40,53),(0x450e564aeff61e553c84,40,55),(0x6d7a1cc94026aadcffe4a,40,59),(0x62c570688e8ce6d644168,40,60),(0x12902704ebaa50b7d417,42,42),(0xa69e29639b2f533841ee7,42,45),(0x2e254ec4aa338f772846a,42,47),(0x16b7acb9053c1fb29a19f,42,49),(0x15c7d745cbaeb30dde4b0,42,54),(0xf651f0863b853d1350ca,42,55),(0x8581800e1c32a016c16f7,42,60),(0x97c9b52ecbe253ba46eef,43,47),(0xe098dc96e227ef8e9e4d99,43,49),(0x10a3dc559e56e98152fed6,45,54),(0x5a3f5b629f8a4aeec2126b,45,58),(0x18d5fdc8f103e7889144b0,45,59),(0xa5f81cd4e07a7575b9eb52,45,60),(0x56ca83661d1d938784c0,47,47),(0x3a8e91cde918e6335dd34e,47,54),(0x2207a3e7efd33526dc3303,50,52),(0x14f0c0adaf938fe997f2c7,50,58),(0x55cd234bccd6437a4a2782,51,58)]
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
theorem conclusion : AffineWireTree.Solves t341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N341

namespace W113Vega13.C00.N343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x31b19fdbb11fabe777b6,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,0x806f7db5647a2160a090,0x110110001120,[.raw 2 0x35d7f5f 19 0x13902053b05360534021d061902120a0c0f0f]⟩,⟨2,0x6dfc622f4089f0b722c4,0x110110001210,[.raw 2 0x35d7f77 31 0x1390202de3b02ac3401e12f03280226281c321b141a46195a17280e039017]⟩,⟨2,0xcac18363c7e5c9d8df16,0x110110201100,[.raw 2 0x35d7f5f 28 0x1390137012d01250223020b053b05360534021d061902120a0c0f0f]⟩,⟨2,0x6f745ea7f09762eeaa6e,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013502]⟩,⟨2,0x8596f9c4b973b3ac5290,0x100111200,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x52e09138a91b65e91bba,0x110121100,[.raw 2 0x3fd775f 21 0x137020704053b05360534021d0212060d0a0c0f0f]⟩,⟨2,0x65ecd06c667f244d96,0x1100111200,[.raw 2 0x3f5f57f 12 0x137020904013b020c020706]⟩,⟨2,0x37b199e771e23a5f6858,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040138020304]⟩,⟨2,0x6c9e6664666b9b079a02,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x8811c9fc068f3ed88964,0x110101001210,[.raw 2 0x35ddf77 31 0x13102193a643819350196347d3201962f02932d0128042664190a0e029317]⟩,⟨2,0x1404333fe4c23288d8d0,0x1111001020011,[.raw 2 0x157dff5 21 0x53b05360534021d0212060d0a0c0f0f0137020704]⟩,⟨2,0x101778554a1c1292c80a,0x100211100,[.raw 2 0x3fdfd5f 30 0x13702643b643a062a082801270a1f0a1e28193c1614122810320d02c519]⟩,⟨2,0x13793ea485122b4f63d4,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x64fe7ff1e2119ff651e,0x1001010110201,[.raw 2 0x1f775fd 31 0x193a643819350196347d3201962f02932d0128042664190a0e029317013102]⟩,⟨2,0x821af35c2d5edfc49016,0x1001010201110,[.raw 2 0x1f77f57 24 0x1330201963b019637012a072907280a210a200a1a01af11]⟩,⟨2,0x2b6d54ea7a5e70d47a62,0x110101010201,[.raw 2 0x35dddfd 31 0x1963b4b374b2f192d0428012614210a1d141b14180a171e0d019619013302]⟩,⟨2,0x1ee03474938a6c987a74,0x1001001110201,[.raw 2 0x1f7d5fd 31 0x2de3b02ac3401e12f03280226281c321b141a46195a17280e039017013902]⟩,⟨2,0x3239467dc56818eb4a7c,0x1110001000211,[.raw 2 0x15fdff5 27 0x13b020c040f3a14370f350a33142d021e041c041b021912183215]⟩,⟨2,0x4fdfc7e7c595dee71de6,0x120001000111,[.raw 2 0x37fdfd5 23 0x13b020a3905360a3505340a330a2f0128021d0a0c0f13]⟩,⟨2,0x5b01adf192dcab1dda46,0x1001001110021,[.raw 2 0x1f7d5fd 19 0x53b05360534021d061902120a0c0f0f013902]⟩,⟨2,0x7f05eff3acb1420d9298,0x110101210001,[.raw 2 0x35dddfd 24 0x1963b019637012a072907280a210a200a1a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t343.length) := [(0x5121f21b237258c2600,3,38),(0x555fd42bf1b9dc83e4,12,41),(0x1ba7c2e7943ed864f55a,12,42),(0x204072ecf36a6e2508,13,13),(0x290e898c4d597105b8a0,13,40),(0x50a11f50608a135c94,13,58),(0xd6b3998284275e85646,14,39),(0x37c9465833e21afa21a,14,40),(0x5bb7f053ed51643218a6,15,45),(0x6288b7e4e7d606eabfc2,16,45),(0x1870851e4555e49a17cd2,16,52),(0x65ecd99ddffe185a0044,17,45),(0x17a204e459a252f6d54c,18,18),(0xd8083f9437ffca9c70c8,18,29),(0x3fcaabd7101a2276abf4,18,32),(0x7845c56444a64413dde8,18,33),(0x1033d10ce4ca2d0740eb6,18,45),(0xb98d7ce724ce0faf98aa,18,47),(0xf397ba0ccc0061ec5196,19,47),(0x27cf294257938fe117a2a,19,52),(0x3b150c3ae015cf69153e,20,58),(0x144e748603f43a5bf7c2,21,40),(0x1fa73489c2f4624bf960c,22,45),(0xdfa00a1282e209a60170,22,51),(0xfc00551deffb1146d52c,23,55),(0x8384992ad9e9438610fa,23,58),(0x2356473fc29dc60e8b08,24,54),(0x11870c975a2fe0f0db94c,25,25),(0x114cdf75adc8e7f77980c,25,53),(0x1630916bfe5b110a6bb58,26,47),(0xa494d902246b9237fd7a,26,52),(0x442c5d24b89ca42ca6a,27,39),(0xb6edfe4ab50f625ef32,27,40),(0x8dc6b1ca2db4879fb142,27,47),(0xc3e5091d88e71358302e,27,54),(0x152d5cf4378d827b40564,28,36),(0x13be40db0779e23f458e,28,40),(0x117c2a02c781b939ba7f2,28,47),(0xade3bacc663bf6fa3000,29,29),(0x184e2b045db88dc95336,29,39),(0x3ec7e768b43fdeb4446,29,40),(0x5a029d27d28760cf7a2,29,41),(0x1965c515f0012c35eb6c,29,49),(0x9e3886ab80a6c15967d4,29,58),(0xc45bbfbcf6d17618a16,31,40),(0xcfd96502a23ed11b2eca,31,47),(0x1717cc064012029455b6,31,54),(0x14f5511493d0241470484,31,59),(0x92bac0f8d06c84fd8d42,32,45),(0x20e0280cf630f4d289f2,32,57),(0x1dcb59e3153d8888487e,33,40),(0xd473b6bad63f0d69b27a,33,45),(0x445bade678f7955cade58,33,59),(0x97f0421b338544abe8f6,36,38),(0x31d110dca88ad6f89bb,38,40),(0x456af54c24b467f9ce8c,38,51),(0x937808a9df471a0eaa70,38,55),(0xb33e2197cf9942b15ac,38,57),(0x37c008a909c96f8163ca,38,59),(0x1d102dd109c3fb301aa,39,39),(0xc0eedbe8d443adda5c,39,40),(0x385d7b997c861ab355,39,42),(0x18917ff4ade1ad11b65f,39,53),(0x2070d3306aaa0be5de63,39,59),(0x320db131fff3b896539,40,40),(0x69ab2cc59d4132d105c,40,53),(0x327cb05785959d004546,41,52),(0x33d2adbcf30576f8e050,41,54),(0x88ed3726df1d888c64f6,41,59),(0xeca957bf952390f8691,42,47)]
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
theorem conclusion : AffineWireTree.Solves t343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N343

namespace W113Vega13.C00.N345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26c47e20b715769282794,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,0x118260bd72e0fd886727e,0x100121100,[.raw 2 0x3fdf75f 22 0x13702012a01290128012701261421141a460d01af11]⟩,⟨2,0x4d7c8eb18ebd950e79b22,0x100111200,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xa3cdf9912629d7b144c84,0x110100201100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x1ad21408354bf54351d34,0x120100101100,[.raw 2 0x37df75f 8 0x13c020135020c04]⟩,⟨2,0xa5bbd31381c388fc71d00,0x110101001210,[.raw 2 0x35ddf77 31 0x13102193a643819350196347d3201962f02932d0128042664190a0e029317]⟩,⟨2,0x17e7a7b0bb8f9429c809a,0x110121100,[.raw 2 0x3fd775f 10 0x1370207040138020c04]⟩,⟨2,0x17dd7a8d609c2f1e158d2,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x16fcfe136446e1e77c8be,0x110101010201,[.raw 2 0x35dddfd 12 0x138012f012d020608013302]⟩,⟨2,0x37058c9c17b5d6974fce0,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020138022404]⟩,⟨2,0x13b21914849967e85ba3e,0x1001010101210,[.raw 2 0x1f77777 12 0x133020138012f012d020608]⟩,⟨2,0x88ed92b38bf65b5125c6,0x110110001201,[.raw 2 0x35d7f7d 31 0x12d023c3a1e350196344131782f04272221061d061b42190c15180e01e119]⟩,⟨2,0x20fc4ef79bfc60ae27ce4,0x210110001101,[.raw 2 0x3dd7f5d 8 0x12d02013a020c04]⟩,⟨2,0x8e0716735fe423ae6876,0x1111011000211,[.raw 2 0x1575ff5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t345.length) := [(0xe5558660034634437ed0,6,39),(0x4f3be2a2a843f4c861350,12,13),(0x6b3d858d986456a3aa728,14,18),(0x3a76237d2b0139b86178c,14,29),(0x61d7a63b7937def7e6da,14,39),(0x2ee152e3c9e7011bfc88c,14,49),(0x7f506d1d852d3f4c9d7a4,14,54),(0x7b6c2bd4aa48af35552f2,14,57),(0xb6aabddb6aa697a4eea8c,15,45),(0x2e79382cad647d43931a,15,51),(0x78745f94ee648e4590530,16,45),(0x2264edf2f17515849a714a,16,52),(0x20fba3da92b87ba048eac,17,60),(0x7a17c6d97a1a34ec87b8,18,18),(0x99970b373c9bcb679870,18,29),(0x68871955fbc942c6dec6,18,40),(0x32702548c27f19d47b6de,18,47),(0x367eb5389c86edc000b76,18,58),(0x9f95de97f9d7b645e6270,19,47),(0x320be6c3c51bcc7b15d2c,21,36),(0x1b00a48a3bee8339a128,21,39),(0x1905f361e28de63d8ae96,21,51),(0x564aab8bdb46ab8c8beca,22,45),(0x88dcd316f4aa6eda35286,22,47),(0xa55aa2755d293968a2dec,23,25),(0x140363e2affd530e7ff280,24,55),(0x59b96d67afb2af16131cc,24,60),(0x5ceae54664b2e734b3b40,25,36),(0x99008df7eb6fb1973ef80,25,47),(0x1d2fabe4c86801923c3006,25,51),(0x671260424d05d03bda49c,25,59),(0x1b0e800b81c3107f6da64e,26,45),(0x316af5353cb3aea060cc4,26,47),(0x75e39467991c1c2269fd4,26,51),(0x1889ceeccc40a8ded971e,26,52),(0x10b21d725e6e2d2c7b7dca,26,60),(0x1f71e9d6af0a69c77b02,28,47),(0x3b88de6971028cde89d88,28,55),(0x2240f26f4abccf54da9b8,28,60),(0x1fde00a3eefeebb1900d8,29,29),(0xb24acfaec338fe83ac9a,29,40),(0x78eb3db5a946e21ed7580,29,47),(0x2b375ab93eba3b7f66e66,29,48),(0xc4273e7d814e167eb7c80,29,52),(0x672d8d95ecb946ca6fa8,30,45),(0xeb4027b570e7d08e06a20,31,36),(0xdb8fbfc5fe4abfdea9a,31,39),(0x87e43e9e820f864cdb620,31,47),(0x213915b3d018e2fdee5d30,32,36),(0xe3709ff576f4b624455f8,32,49),(0x4e2242cb5ff4dcf9b664e,33,47),(0x2c7d78c3d87a9f294e74e,36,38),(0x121424111d558090a9388,38,51),(0x280985696a7ca395ab0f,38,54),(0xc2fd6e2fb3d420b19ac5,38,59),(0x6c91a94e018a7cce083f,38,60),(0x10af1e6ed485153b0091,39,40),(0xcd67fc488497714d41e,39,42),(0x13578a497a272fb56da69,39,45),(0x1651231f404f90f4ea63c,39,49),(0xae84839e6da280abc8b4,39,60),(0xa137a296643b1285c64,40,40),(0x3a1a93a619f66a9afc27b,40,45),(0x2efa579db7a5f05275c1,40,47),(0x1b2eef33d5c17cfbccd1d,40,49),(0x29ed4b10e9e430bd156b0,40,52),(0x123d7b10d53fdb42c4edd,40,54),(0x100a3b5f44834a78831a,40,59),(0xcd769dd95c24f99ead91,42,45),(0xe099d5390c97eda60507,42,54),(0x8545933b356377cea784b,43,60),(0x4aa18ac497d23a8f7ed64,45,45),(0x2d8f4cce9beb977e787ba,45,60),(0x718f071ecfb7d6f954a50,50,51),(0x1835b2b81bc21d1bde13ee,52,52),(0xdd1d515e7346eddc69823,52,59),(0xb7ee0eba7b038f0c66ce5,54,58),(0x2d403d18f0c38b3058b0,60,60)]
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
theorem conclusion : AffineWireTree.Solves t345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N345

namespace W113Vega13.C00.N346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x437ac87df37c7e1fd522,0x100100121100,[.raw 2 0x37df75f 8 0x12b02013c020a04]⟩,⟨2,0x21ec9743f5a7f8899f82c,0x100111200,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x4ca864bc2068dce0567a,0x110100121100,[.raw 2 0x35df75f 25 0x5380534052e052d052b0a220420021d0210020f1915013c02]⟩,⟨2,0x31c0d6bb041d1f24561b0,0x110120101100,[.raw 2 0x35df75f 15 0x1390137012d01250223020b013c02]⟩,⟨2,0x1b4b1f991d55db529357a,0x110101001210,[.raw 2 0x35ddf77 31 0x13102193a643819350196347d3201962f02932d0128042664190a0e029317]⟩,⟨2,0x12c08c99937320fd35c00,0x110101001120,[.raw 2 0x35ddf5f 8 0x13102013c022204]⟩,⟨2,0xda6749d89d396d80ce3a,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020138022404]⟩,⟨2,0xcc3aaa947112cefc2a5e,0x1001010101210,[.raw 2 0x1f77777 12 0x133020138012f012d020608]⟩,⟨2,0x14ca58f1002b4f5d483e,0x1000110121100,[.raw 2 0x1fd775f 31 0x1963c7d3732334b2f322d192c032802273223141f0a101e0f01c819013802]⟩,⟨2,0xf986d6c43ab3d000c000,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x73b449e46cecfa5945fc,0x110101010201,[.raw 2 0x35dddfd 12 0x138012f012d020608013302]⟩,⟨2,0x84d86b3ab9ed66d41e10,0x1111011000211,[.raw 2 0x1575ff5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t346.length) := [(0xde8a80b676d466d3861c,12,14),(0x13ddcf85ba14dc76012f8,13,49),(0x21c7f09f714b78ce8e1c,14,29),(0x3aff584cf31e8b732caac,14,54),(0xca91ab9775d41e2bb3adc,16,45),(0x1dacb0f33e5c12bf85306,16,47),(0x1b87b6d2df8624cb2c6e6,16,49),(0x5a91a410435c3d12ca3d4,16,52),(0x14313b2600f2e89699778,16,55),(0x9ca3a45a20aa8eddcbe,17,54),(0x511ee979b85fa3060a5c,18,32),(0x7e1c7087c60f32b43a878,18,35),(0x21427bbfd9dfc68e0a98,18,39),(0x2d904fa39c9fef2e0b94,18,40),(0x35c55a723d383fd5a882,18,42),(0x4ba1b972b6b9cce5b460e,18,45),(0x313e82c97fefe82115952,18,47),(0x310280c4e03bf909674e8,18,49),(0x611ed52fe0872d725abf4,18,52),(0x10c2457f4f9c327a79cea,18,55),(0x2d85fa555f9097a01c68,19,47),(0x236f7feffb7c42f001d26,21,51),(0x254a8bccc3b9e8765fe2,22,60),(0x1572d6f869d47be923b04,23,47),(0x3a033c232122ba9df8dee,23,54),(0xda7872bcca7e5115a8d4,25,25),(0xb5ccf756b283a1aa46c,25,39),(0x2ed2ec1692f39e8be5038,25,51),(0x35a788e9bb4e2d701bd86,25,54),(0x43747cebab4b70b5f9794,26,45),(0x3f337c41af3aa547020c4,26,47),(0x2d00d5f11fd6df80c6b42,27,45),(0xbb9a1ceab314064ec0c0,27,54),(0x7c470e1ed06aa55f0514c,28,45),(0x9d3e827eda274a9e5e2,29,39),(0x12f57eaa831d17033930,29,40),(0x3dc2eada8dc2a333c0af2,29,47),(0x1cbcc59d1e5a4eb59a50c,29,49),(0x1f799642f545e5e55db2e,29,58),(0x1ddaf307089e02659ddcc,30,36),(0x1ecd1b80e545eaffd5302,30,47),(0x46f4e2cfad48f137884fc,31,36),(0x35ebfd8663303f1b2826,31,45),(0x292ba6f542028ec7c824,31,47),(0xbb0244194c9a5e2bb2774,32,36),(0x1328669283e0391e3b341e,34,55),(0xa0f355729a1c823639e74,35,51),(0x78b0c5200ad5721626f3a,35,59),(0x1b0e3c004a303359a3831c,35,60),(0xaec0d60fc1fc8eddaa7a,36,39),(0x4ccf5bade73edc0a8dc2,38,54),(0x160c30bcd19e835de23f,38,57),(0x3d40542b3fcbc43c44c,39,39),(0x7825e88c8a20785a467,39,40),(0x2b52ad88c4e38d76a2e,39,42),(0xac45b43ef1c6df6848d6,39,45),(0xffa78414f89492d07ef,39,50),(0x805fc02bea616b74c99d,39,54),(0x8f5ee75e236dfd3d05f0,39,58),(0x1bf60209140a00880d11,39,59),(0x37154028eeebbabba12,40,40),(0x3b1f94c7b5be8d46b9ba,40,45),(0x53f2b9501ee7c3069cd9,40,49),(0x21891d8addc361aa743b,40,52),(0xd025e5290b57923d345d,40,55),(0xa3f0bc93c29d37b9b64,40,59),(0x1668b7ced9a9408e3dab1,40,60),(0x17e15abf82d713ff9fc,42,42),(0x755d44cdcc05e9243a6,42,45),(0xc1dcf4193c474df776a,42,51),(0x1e2742554dc0622c7d2c5,43,57),(0x4dca20bc9aef697849488,47,54),(0x5b9628199913dafee8ae9,49,49),(0x2f44e8a552f7e8bab8b42,51,51),(0xdd715b0d3ee15432bd1b5,52,57),(0x5c7c08cd6cf3a0de415e4,52,59),(0x39ccc9027dd9e5d67dde4,54,60),(0xbb2f49c2a47a22f02e80f,55,55),(0x3e601c454911aef3d0884,55,58),(0x187991ae151aa652a7db,58,58)]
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
theorem conclusion : AffineWireTree.Solves t346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N346

namespace W113Vega13.C00.N347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x156e3ec433b0a091ae3fc,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,0x62c14fabbe657db7f140,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013502]⟩,⟨2,0x20ee66e5709410ac449a4,0x100111200,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x16d58964b3cc52a7e10b0,0x100121100,[.raw 2 0x3fdf75f 22 0x13702012a01290128012701261421141a460d01af11]⟩,⟨2,0x5bf62f1c25fd12231464,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1390205350533052d052b0a22041e021d04101411]⟩,⟨2,0x1c4461111348a27990e6c,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x139020131020704]⟩,⟨2,0xaed212817d986dab5c78,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13902012d020104]⟩,⟨2,0x43318675b3a0320700c0,0x110110201110,[.raw 2 0x35d7f57 21 0x5350533052d052b0a22041e021d04101411013902]⟩,⟨2,0x4afb0622a5ec1e47d62c,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013902]⟩,⟨2,0xd6e3950e49b3f89df310,0x110102001110,[.raw 2 0x35dff57 8 0x131020139020704]⟩,⟨2,0x10b43567f7cea70c0e5ac,0x1001010110201,[.raw 2 0x1f775fd 29 0x14390f35053414320f2f192d0f2b142302190818040e060d2d19013102]⟩,⟨2,0x1c8767251bb243f0e1f50,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013902]⟩,⟨2,0x2a34dcf07bfd3acfd5a98,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x65c0b74c9efde22c11f0,0x1001010101210,[.raw 2 0x1f77777 23 0x1330205390537052f052d0220021f021d020e020d0a13]⟩,⟨2,0x97f10523a78095564a04,0x10110201110,[.raw 2 0x3dd7f57 10 0x1360207040139020b04]⟩,⟨2,0xb0ab67d2c0153022c5a8,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013302]⟩,⟨2,0x10e39e4e68a5a84a3db6c,0x110101010201,[.raw 2 0x35dddfd 23 0x5390537052f052d0220021f021d020e020d0a13013302]⟩,⟨2,0x433c51903f4d726defd8,0x1111011020011,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460d01af11013702]⟩,⟨2,0x389bed985dae88ed2ef4,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t347.length) := [(0x1ed2a07c5eb948d4bb088,3,38),(0x10862445bea916cd976c0,11,29),(0x640fc0d959de031face0,13,13),(0x4c01a380385519b7cda8,13,16),(0x500646348863e2e8e280,13,18),(0xb1af2a1d502a585c020f8,13,35),(0x13ccceccaecfec6b45b8,13,56),(0x534f68d9bb9f8ef99b50,14,18),(0x21473e68a8d511a2d3e0,14,40),(0x13e4f6b23b33a88542a48,16,16),(0x847abb1401e83dce5db0,16,22),(0x6b46bb3e5a3f8fc5b0564,16,52),(0x1f03d1a7431c8f9f5d898,17,45),(0x2f7b519b24582eaaf7214,18,43),(0x396275db9439b5e4a2e18,18,45),(0x113d615d1f08535ee4bc0,18,49),(0x30682f9de1b04d65d2e24,18,52),(0x303a59310a27162bc080c,19,47),(0x563e7b8ab79bce4db3808,19,52),(0x1e62987abdee23a710a8,20,35),(0x1f16af0206b2cd802cc98,20,45),(0x334818d458d55265e0d50,21,51),(0x11ab584a5a88499e3a78,22,40),(0x5417bce0d4af5d068c1f4,22,45),(0x1ade8176cbd35d2cb40e0,22,47),(0x3a5ddab599cb2439f3b0c,22,51),(0x3ce7791f4284c0bbca170,23,35),(0xcb7e192f7404a5034b6,23,40),(0xc4da7accd2ff5e2efb7c,23,55),(0x3120f8f9bad2c69aa7980,24,35),(0x5449075bf061581bcf920,24,45),(0x8f69d7b63d647913a6bd4,24,55),(0xa3196ef2e46bf1062ce,25,40),(0x540fbc262ae7ec27604c,27,39),(0x11ffa5304f856d75f1f6,27,40),(0x10c9b8893677135d96034,27,49),(0xd6cdf570f56bfa1522e8,28,36),(0x795268ef066e9c6a03940,28,47),(0x1f51c6586409ef9235a00,29,29),(0x1f356dcffc17952c818,29,39),(0x2c5e581219ac6387bcc0,29,40),(0x205bcc523140e94e1ab00,29,49),(0x49351eecb20a7bb10e04c,30,55),(0x1e619c7d0e0ac6705896,31,40),(0x4cbe13bfffb2c5442c980,31,45),(0x2d989cde8e8826e2701dc,31,49),(0x6747956978abbc92ba10,31,52),(0xb0234b699d98cd4649340,32,36),(0xe2fb7e5745fed66e52b0,32,49),(0x7cefbc9fc7baa3d4b8b64,33,45),(0x233ca20e1d882209e1ec,34,39),(0x91af47f57ae321f21f40,35,39),(0x7b4eb68f4cc468ac5f74,35,41),(0x3264f4416069e3b89244,36,38),(0x52b193573666cebc7096,38,51),(0x3554e2d1bbeed0e558a8,38,54),(0x725bbda2594b857eb9ec,38,55),(0x41b01e996fc35317786,39,39),(0x72db60a585a9143ef91c,39,45),(0x2b6d0482181de497e29c,39,48),(0x13267c639aadfaa006ca,39,51),(0x48f31b47d3bb23d66752,39,54),(0xe6e575844a1cd2b3b50,39,57),(0x9c0aaeed58ef4ebf564,40,40),(0x87a324a5b0de3ea58f2b,40,51),(0x2314d8b77910933da86c,40,53),(0x179e2ace0303b2e7e651,40,56),(0x7ccd60fd62d39b78ff08,40,57),(0x54bb1053007ef3b4f650,41,57),(0x438622a43a97aa1f4700,42,47),(0x20621e435ebde7129f2a,42,52),(0xdeb3185c04e29166d0a8,47,54),(0x136857a3d3184c4400d28,48,49)]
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
theorem conclusion : AffineWireTree.Solves t347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N347

namespace W113Vega13.C00.N353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x85c7b6ca0ece65b73ac0,0x110101000210,[.raw 2 0x35ddff7 24 0x13b0232385a34192f282d03280a1b281a06190a17018c13]⟩,⟨2,0x2653843aef12855341b0,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0205390538143505330a300a2d0a2b1423041d021b02190c0d2d19]⟩,⟨2,0x17f751dbace84147f690,0x1100100121100,[.raw 2 0x17df75f 28 0x323c372f372b0421041a0213181204110410060f020e018217013502]⟩,⟨2,0x2a837bf93dced3b4dc70,0x110110001201,[.raw 2 0x35d7f7d 32 0x12d0201873b018734192f02270a210a200a1d141a40190a150a110a0d01b919]⟩,⟨2,0xb47d32b5459b3044e0,0x10100201110,[.raw 2 0x3ddff57 25 0x136020a3a053805340f30052f0f2d0a190412020e040d1915]⟩,⟨2,0xa36df44143130d25710,0x1010010020111,[.raw 2 0x1df7fd5 12 0x13c0135012f020008013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t353.length) := [(0x3f02e8374b82ad3d720,13,40),(0x569f3cedf39c407318d8,13,60),(0x14b6d84bd7f2f59b2a30,14,29),(0xaa4cd3530c4b8af9e70,14,34),(0x5758ebff4beed772da0,14,60),(0xc9246c0b4d035ee80a12,16,52),(0xb47d32b5459b3044e0,18,18),(0xa88348c566a295cc910,18,43),(0x363ace5898f889eb6e48,18,45),(0x2a4d60c6d3b9ceb79670,18,48),(0x8104065a322246baa998,18,52),(0x305a8bd1c97e4b129f78,18,58),(0x2edcb18eac58a57d01e0,18,59),(0xa19004c42d02b20b0040,19,35),(0x1759d411ec89fbab2340,19,58),(0x28f0de3689f7ffe1f50,20,40),(0x4ebb3c709421e272e7d8,20,52),(0x6e74ca765ff30c946a0,21,29),(0xf41c07a6ff9d3ae8d0,21,47),(0xe51922c114a2abe56bf0,22,34),(0x12efefec987aa631f068,22,58),(0x705da8a086b858aaa010,22,60),(0x12f89dcb9cdee23d2200,23,29),(0x1f9794d521a124bf29a,23,40),(0x485fd6ce92e514bfa890,23,54),(0x9343d7d7f9195aa14188,23,58),(0x186169c79432420b4a6,24,40),(0x329f3f3971185b1dde48,24,45),(0x2871827bb1dd5bb4e4a2,24,52),(0x264ba51e1a4fa5d48e30,25,25),(0x2d00dacc6d3cae40150,25,29),(0x3e9d2dc3a576b11d9d0,25,39),(0xfb634e27b59b1261e8,25,41),(0x71c18b4712b41e19a2b8,25,54),(0x39a0b30ac25f73826b58,25,59),(0x3ee9692b34e14669d4d0,25,60),(0x46e135f32ad9d75a3ac0,26,29),(0x13b604857178e820d7a0,26,58),(0x7e657aca5440d71d2438,26,60),(0x3a0e3698d8870b5f78a0,27,47),(0x12601c7ca7f27788d6b0,28,29),(0x1e20abd1d2c8babc6620,28,47),(0x9021d381dd676204ea8,28,60),(0x1c776218f597f3ba1aa0,29,32),(0xd3465289121059fb830,29,33),(0x95d4bf7c6af2b7a3bb8,29,40),(0x540ea5d18e427eaa6210,29,52),(0x142fd6aa45d93d62ddf8,29,53),(0x562af710c3177c493420,29,56),(0xa9852b1957ae1c19178,31,40),(0x346f59d12f053c40d618,31,54),(0x6b1f886a37625bd980b0,32,36),(0x36b014049b8c7bc1cad0,32,54),(0x84705bdfcdaed733f368,32,60),(0x1d4b17958fbd72368060,33,34),(0x30b98813a453007226d00,34,45),(0x2218d3961c4966988a710,34,52),(0x17fb906b3277f384ffa88,34,53),(0x44c9b0673b3cf5f38c0,35,39),(0x172fe478e3c0b49eb130,35,41),(0x26f740aa22a0f2ed7c,38,40),(0x1f202a4082228d3e4,38,47),(0x88f441701f4a140e7c0,38,54),(0x43d6fb070d00d93ffc,39,40),(0xb463cac3f7810eb5788,39,49),(0x37cbbe7e64909308854,39,53),(0x4bb52d3d5a8511dbb8,39,55),(0xfdc2ea8a594d322ecd4,39,59),(0x11aadd0a8ef7a7eb597,40,49),(0x81da19a4e87fe3003c8,40,53),(0x1363d646203aa7ba5f5,40,57),(0x943aecb9c6439556099,40,59),(0x49a13e53630de54103c,42,45),(0x58289d483fa85ec205f4,45,45),(0x8d6dcc95f3650c9f89b4,45,47),(0x13afb6ca9579de2ca572c,45,50),(0x639b2a17bbeb3f39dc4,47,47),(0x141373075b24c854a6edf,47,52),(0x880df14e23b6e0396ddc,47,53),(0xcf7e730ed68d3e4dd8e4,47,58),(0x10fe1312430afbff9ea07,51,52),(0xa1a58c6874e9d18be810,51,53),(0xb859547e252170ac3037,52,57),(0x16b84abb98be51b913a4c,54,56),(0x209cf718ba15261d5c3ac,56,60),(0x1bdffc93ecbc16c661a50,59,59)]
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
theorem conclusion : AffineWireTree.Solves t353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N353

namespace W113Vega13.C00.N354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x182e2a233b892680e42876,0x110210001110,[.raw 2 0x35f7f57 8 0x13902013c020c04]⟩,⟨2,0x5a99ac3c598d415fd6962,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0205390538143505330a300a2d0a2b1423041d021b02190c0d2d19]⟩,⟨2,0x148f04dff4a0298055491e,0x110101000210,[.raw 2 0x35ddff7 32 0x13b027d3c02de3803db347d2f01fa2d1328012602ac1a28183217320e07cf17]⟩,⟨2,0xefca9f8c5da9029f03a46,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013702]⟩,⟨2,0x3a6abd5cd1ddff7d6e096,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x60d0e084c9748ee33c81e,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1390137012f06013c020304]⟩,⟨2,0x8c3992010a2fabdbd1b46,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x12f020a380a3705350f340a330530052d061f021d021c1415]⟩,⟨2,0xec00162084fb5b3cdfdd4,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0x1137428a6568f9ea5f8ee8,0x1001010201110,[.raw 2 0x1f77f57 33 0x13302143c0a3b2d380a36372f142d0428642401b42306210420221d041201821b]⟩,⟨2,0x2d7e2fde1e0224f669a6,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13a020104013c020304]⟩,⟨2,0x63da4ef435ff9a537934,0x1110010201110,[.raw 2 0x15f7f57 10 0x1390223020c06013c02]⟩,⟨2,0x15accb4c1a74e4ceabbca,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x13c020c04013902]⟩,⟨2,0x1dca208f74d1219d9f5dc,0x1001010110201,[.raw 2 0x1f775fd 27 0xa3c053a05380a340532052f0a2d021a02190218040d1417013102]⟩,⟨2,0x33cb9956f44a2ca1810e8,0x10100201110,[.raw 2 0x3ddff57 25 0x136020a3a053805340f30052f0f2d0a190412020e040d1915]⟩,⟨2,0x1feca51c99d6c1971afe6,0x1201111001,[.raw 2 0x3f7d57d 12 0x13c02030401390137012f06]⟩,⟨2,0x6df087e30cf8630eef22a,0x110110001210,[.raw 2 0x35d7f77 12 0x13902013c01380134020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t354.length) := [(0x2e917766d1e6c5cde2380,0,18),(0x7c05e0b22c79ddfc3fd30,3,38),(0xc68abe66b72daf606e054,13,13),(0x5d17c53ab6928a5fed2a4,13,16),(0x1dd2ddb0ca94251791e5ec,13,25),(0x418bb0231c72fbd653e9c,13,54),(0x11d363338871d75eb52754,13,55),(0x332c05550a4a4c0ed34970,13,57),(0x15ea7f6365c484e468c618,14,18),(0x1124411f2e66566873f0bc,15,45),(0xd3368dd1f69379b8ab3cc,16,25),(0x1c7a04e857df7433e8d386,16,52),(0xe4992037cc0166db4eff8,16,53),(0x2ada710cb2f29ee5c6640,16,58),(0x679732ade8945943021d0,18,18),(0xac240816e5d1e35b76b08,18,29),(0xb824db923f84bc0cdb96c,18,33),(0x3959f83112298829232e32,18,45),(0x10a9a21961b0007b11dad4,18,47),(0xb1423e2c5a01423596f74,18,52),(0xf0b1b5c29c15ef0705a32,18,56),(0x2fb83308580a32cc8b5c66,18,59),(0x475fdb18198f8a2c38d2a,18,60),(0x676f4269d5d227e5496172,19,52),(0x11446edadc86005d415d98,19,58),(0xa29ea17d895fea893532c,20,25),(0x26862ea38b2a557a9841f4,20,58),(0x1a6ea856abf8c9e1bdbd4,22,29),(0x17d45aa11f4d857e8ff14e,22,45),(0x1be042cb1f6b9ec597e8e,22,47),(0xdeb6a685800d8347462ca,24,45),(0x120dd295555216c24f2722,24,58),(0x1177e5506aceee5401feba,25,57),(0xd45a74303d868e1d40a04,26,34),(0x496a99f24f21e73a51c02,26,44),(0x1c3f625b915123ca8fb4cc,26,45),(0x101654d65c32a5b5e01434,26,52),(0x4410d2b598b6617870f8d6,26,54),(0x8d25bfac5f99e4e554c8a,26,57),(0x7d48624d548929b03aebc,26,58),(0x26f065069c36506d5602bc,27,54),(0xe13aa9e14ee640a6e01aa,28,47),(0xd32d28ea4711ff6564de4,29,29),(0xebdd56f9c16c26bcb74b4,29,35),(0x62799e5d6741a9299ee2,29,40),(0x8f020e947a8f649967854,31,36),(0xddc210e9d2512b98058b6,31,49),(0x427174c4bd3d2f9c35c4ac,32,36),(0x1b8481255e8368a828d1ae,32,54),(0x17c8096a9e16c2bd3bce68,33,36),(0xd340928f4dd6b5168bc7e,33,45),(0x93ca924b30558a7a7d624,33,54),(0x6e4d2b4ee3748f405e508,33,55),(0x3a043e76047fe70eed6c7a,33,58),(0x5543c548a7b651394ebb1,38,54),(0x19078644192d7f66fbfb5,39,56),(0xa574a9648a9f5a9906cc,39,58),(0x3e38bffa1aaee355cf7b2,39,59),(0x63c5834abbebf9355d14,40,40),(0x38da02b6fd1cf55fe94dc,40,44),(0x27c2678e86cfb419cf88a,40,45),(0x60e20097a63fb4f207fb8,40,49),(0xa01f2b3df2f6f3496172f,40,52),(0x27e42ed5eb4c4d31d2912,40,53),(0x6e051eabe2543567a86a4,40,60),(0x818c914f026c1754ab87,41,54),(0x3b6310be31c109c01933f,42,45),(0x2827cf03a3adc6d7c702,42,47),(0x1dc418a9b6aaf8552f656,42,59),(0x164818c1093b4eefeec53b,43,47),(0x14d54f0db2a1401d74cfaa,43,52),(0x1c97d6d348267a8aa83118,49,56),(0x2f50ba42b85603d5826c52,53,57),(0x54745f5f52a367cf980d23,57,57),(0x244090dd3d08fb8022370d,59,59),(0x524d6254820e18746951d6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N354

namespace W113Vega13.C00.N356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ac1f7acc33928804ada176,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x20620ba66a60ab4cecbb8f8,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13c02053b053905380a350530052b0a23021d021b060d1915]⟩,⟨2,0x197a6d34c0be235ce00301a,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x136a8903d0816c6ca8eee0c,0x110101001210,[.raw 2 0x35ddf77 27 0x131023c3b0a3a1e381e342d2f021d021c121b021a0419020d4117]⟩,⟨2,0x11f678014d319ce335b5b98,0x110201001110,[.raw 2 0x35fdf57 27 0x131027d3c01af3b193a4b2f4b2d032a02295a1d28191e1801fa15]⟩,⟨2,0x26002904ad5eedad2aab8d6,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013702]⟩,⟨2,0x88c0a6f21dc7ddad0432e4,0x110101020110,[.raw 2 0x35ddfd7 23 0xf381e3523312d2f1e2b01270421061d0c0d3c13013b02]⟩,⟨2,0x947490d381036c43543e94,0x2001010111001,[.raw 2 0x3f7757d 10 0x13b0201370131012f06]⟩,⟨2,0xffe982bc2b5a2b3653efa2,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13b013801370136012f0a013002]⟩,⟨2,0x6c7ecf36d0e1b14e650ed4,0x1001010110201,[.raw 2 0x1f775fd 27 0x3c3b0a3a1e381e342d2f021d021c121b021a0419020d4117013102]⟩,⟨2,0x2f9ae441d2841ec13c3efe,0x1001210110001,[.raw 2 0x1f775fd 27 0x7d3c01af3b193a4b2f4b2d032a02295a1d28191e1801fa15013102]⟩,⟨2,0x387133cc2b28a3b3e60bbe,0x110210001101,[.raw 2 0x35f7f5d 25 0x12d020a3c05370536053405310530052f041d0419020d0a15]⟩,⟨2,0x62ba20cd351589cc04c756,0x1110010200100,[.raw 2 0x15f7fdf 23 0x13a02053c053b0a360a340530061f061d061902120f13]⟩,⟨2,0x16a02fc4ace403aeabed32,0x1001201110010,[.raw 2 0x1f7d5f7 25 0xa3c05370536053405310530052f041d0419020d0a15012d02]⟩,⟨2,0x7db5d4702489991dd096de,0x110110001201,[.raw 2 0x35d7f7d 21 0x12d020f381e3405310f2f01270421061d0c191e11]⟩,⟨2,0x8936d46ea50714017224c2,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x3a24ef5ecba93383679cdc,0x1001001110210,[.raw 2 0x1f7d5f7 21 0xf381e3405310f2f01270421061d0c191e11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t356.length) := [(0x3026bddee0c644f71527c4,13,13),(0x1fe29969f7e9df5c8f4d32,13,40),(0x9f491be9d2c31c24c56e142,13,55),(0x76b7bd89259d85d142ce50,14,14),(0x13f56a2941e5a96520a3064,15,45),(0x33c411227dc3ac5507583c,16,33),(0x2b205d30c8b2964bf0a59de,16,44),(0x6aa3551f5ad4673c055d872,16,52),(0x741283eaec964fd1990d092,16,56),(0x24f2bde5350cb1ef840664,17,18),(0xeae224e54a4afe8e417a4,18,24),(0x3cdc8dbb6ff62c40e1b94da,18,43),(0x39a7fe3c6f630299ba5614,20,58),(0x1d995e47e64529570c96608,22,26),(0x1edfcdc6e5a9b50a14ad5c,22,33),(0x39420dd7a8fffc174613ec6,22,45),(0x1114ceb1f834a36b71ccd46,22,47),(0x2b2bee6d84be605a91cabd8,22,56),(0x10f79ade11efcb3d9bca914,24,28),(0xea26cea105fb3bd0126f4,24,52),(0x54fda1476219dafc785d14,24,54),(0x7a352561bc0133c89c5744,24,58),(0xba01df4ff5593e7e07e83c,25,25),(0x9483306e5b7965cd6bf9a4,25,29),(0x2bdb089d19b14bced20e3e,25,39),(0xa8a1e65842377435f4686e,26,45),(0x4e0c86a60aa5a9ce75c3c92,26,52),(0x26594e96ac8fa48da8f9670,26,58),(0x54484e78f2f3b848ce20c,27,28),(0x2957bc69686eb01ca25d1a,27,48),(0x1744ca5c55b1be96d798074,27,54),(0x2d95f73c1de5048a74e8dd0,28,29),(0x1550f29f2fe9be9ec0789e0,29,29),(0x1d42608dc4507b4d974ada4,29,32),(0x92eccbf1e5f43b3eb08c12,29,42),(0x222f92d4555e215b89f822e,30,54),(0x12ef81717339f88160fccb6,31,56),(0x234f7f94599630b8ccdd3de,31,58),(0x7120eed7607412695ba1fa,32,57),(0x8c8cd4166421f8e05856e8,33,33),(0x993856aca548eb704f0d818,33,35),(0x2591cb2eb3e438d365ac016,33,54),(0xa5a714fee75c733f10d3f6,33,58),(0x1442f354f92ca803fe60daa,35,38),(0x2378a5c0eb79b696bd1f5be,35,41),(0x55fde6b4f35f468fc4b09f,38,48),(0xfce93f70c243e8279cee4,38,51),(0x1c42e593feffeed99ad0b8,38,52),(0x3a8ca2166173c272de4e6c,38,54),(0xfffaf50cf649c1b5570c1,38,59),(0xde661c42690e47956b466,39,47),(0xb89e4e20da3777378d71ca,39,49),(0x921bc3c1bc4d35fa10f6b8,39,52),(0x4749c6014d01127ee79fa,39,53),(0x53a62ac6473f78160c9a18,39,56),(0x6a91770d9953918bbad6b1,39,60),(0x4c44e28a4aad064cf5f6f2,40,45),(0xb44b30cda8f61a4f68aae,40,52),(0x1b1eabd962964059cfc57d,40,53),(0x17d6b9fde745121b6a07f2,40,56),(0x4ceed40e348d5e879e59e7,40,59),(0x133389dd48cf0781ef1797e,40,60),(0x4b4e36ff18b61c96574bac,41,49),(0xdd9d941bb2ba264463e306,41,52),(0x90c6b50f6725a9eb31e014,41,54),(0x828080380fad75def8c8c6,41,56),(0x9fb40d9c3fb6c7f05afef4,41,60),(0x5e7743841528e9bc2109cc,42,45),(0x2257e3c2960316ad4b1996,42,48),(0x34bd18eedd300188e43d57,42,51),(0x6e65bfedafce61a8c2d6d9,42,52),(0xfe9ffa5e4a3a8f4021466,42,53),(0x1965aea7160e3820e208eb,42,56),(0xff62746e4add4381e8cef7,42,60),(0x215839a0e13e0d9eadb1757,46,54)]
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
theorem conclusion : AffineWireTree.Solves t356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N356

namespace W113Vega13.C00.N357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11b04956d19ea114af39760,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013b02]⟩,⟨2,0xb51d7923419731d0f6514a,0x110101001210,[.raw 2 0x35ddf77 35 0x13102503c04b03b503a01f03801d73403a92f01260a1c01a01b141a20190a0e04c919]⟩,⟨2,0x10c3d95163e1f9843ff9cc,0x110011000211,[.raw 2 0x35f5ff5 19 0x138020534052c011d011b0118011401120a0f]⟩,⟨2,0x1df811b52e8fcd1e9aeeae,0x1001010121001,[.raw 2 0x1f7777d 29 0x13b02193c19390f38053523312d2f052b01260421061d0a19020d3c19]⟩,⟨2,0xbd771fe5f4ab9484f141b0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013c02]⟩,⟨2,0x6c97c494997ef92d264a02,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013702]⟩,⟨2,0x1b54ba4c65f6bb91170334,0x110101020110,[.raw 2 0x35ddfd7 29 0x193c19390f38053523312d2f052b01260421061d0a19020d3c19013b02]⟩,⟨2,0x11a3ffb8e5665e809eefc68,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013c022404]⟩,⟨2,0x50149fa3a08e317f677dc0,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013c02]⟩,⟨2,0x34e9530261588f5cf438f0,0x110101010201,[.raw 2 0x35dddfd 12 0x13c012f012d020608013302]⟩,⟨2,0x71b053ef045187306c3fa,0x110101010021,[.raw 2 0x35dddfd 8 0x13c022404013302]⟩,⟨2,0xfa82b1938599500cfa850,0x101101211000,[.raw 2 0x375dd7f 14 0x13002013b013801370136012f0a]⟩,⟨2,0x317dbe18344f60250a5422,0x1001010101210,[.raw 2 0x1f77777 12 0x13302013c012f012d020608]⟩,⟨2,0x1e7cd7530324051295fd22,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x3e9c74af0b1123cac2ed32,0x110110001201,[.raw 2 0x35d7f7d 21 0x12d020f381e3405310f2f01270421061d0c191e11]⟩,⟨2,0xb9266524b8c7d7db4ec1c,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13b013801370136012f0a013002]⟩,⟨2,0x255382c9b94eb9dd1c5660,0x10010201111,[.raw 2 0x3df7f55 14 0x13b013801360601370130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t357.length) := [(0x40c0fdbe00cdb5be61c24,13,25),(0x27a62ae27ae46593a924702,13,49),(0x3026dbd36840b63d6fb26e4,13,55),(0xb49ec506c40d025e4b9ac8,14,29),(0x594acc07a5676c3cf8eabc,14,36),(0x4b06b1b074dc6c984dc330,14,54),(0xdd7ab300e30a982664d4b8,16,45),(0x4fa0b43ccab64fde046c4a,16,47),(0x64ba9bbdd3b9ddc909b859a,16,52),(0x4e049def4bf518f59c43744,16,56),(0x1c6d8ce2c009bb061dee7e,16,58),(0x4dabfac4a9368d78fa48,18,40),(0x7bdfd9acde95c898eb6966,18,43),(0x1011dec29f99e16d39c72f2,18,45),(0x272ba3a3a2ed5538c53c5a,18,52),(0x7a6f3ded30e9bfa6d0b94e,18,58),(0xd3b2543da1becacefc08ac,19,47),(0x2396f0802c2b3a5c642aa8,19,58),(0xcc054f5bd693b3c0d37060,20,45),(0xa1f01543d2919962ba63c8,20,54),(0x1a7e4055232d493a4561ffc,20,58),(0x14ad68989839bcc9a3af99c,21,36),(0x24f6761980e09bce7ec8ce,21,54),(0x8733daaf72c595b83c147a,21,57),(0x10675460959831d52440080,22,59),(0xafd1f07fb0aa91637ea12,23,39),(0xc95ee5802afa2b6ee6deb0,23,54),(0x1041bc19aba0524b9a172ae,23,58),(0x1063a0f4a143ebebe4a6108,24,34),(0xa7175b6de24ad02ca97106,24,43),(0xf7ad8a2504141e7e00762,24,51),(0x465644d8d599a9e92ad69c,24,54),(0x2c3ac2b36422486cbe4efbc,24,59),(0x85750dfc488b424c8f4898,25,29),(0x16ab875d0585e153537170,25,39),(0xefcee06060461be9ce1638,25,49),(0xd5fb137396c4df47e99e2e,25,55),(0x5be6e08723265559ba9e54,26,47),(0x2b98041f4a3f41da5e45566,26,58),(0xfa168a3ba9d31925c3b85a,26,59),(0xdb96c76bf5ceb51f42b028,27,54),(0x49eef6f32c646c5588014c,28,47),(0xca5e968596997cd14bde80,29,29),(0x232e730e551e900ff4804,29,40),(0x1f8b0b0fd18f1e03187dcf8,29,47),(0x235b117d3de976685028c4,29,58),(0x8b27681dd4c470797f9606,30,47),(0x4c97b03ec8461c0b045edb4,31,36),(0x672350d184fa2cb8f38d9a,31,54),(0xd00d6e48cdda1300abafd6,31,58),(0x2a24278c26f671d480b5e60,33,36),(0x12d3ce3bcd19650dd8b3ac,33,49),(0x128531a5435d13fbcafdf96,33,58),(0xafb5b1bb06cf2c65bf3058,36,38),(0x23999ff0263aafb96f27c,39,39),(0x82dd145f7dc239df13a3,39,40),(0xc965835998bba026e033,39,42),(0x39f0ea289930a8210ec7e,39,45),(0x12005840c76f4a1dc6b21a,39,47),(0x40b3fc69f73713283887d5,39,48),(0x242c598749557df6a8b1ed,39,54),(0x42fd7e9475dd9c65defb4,39,56),(0x1129550f7e319ced122d06,39,58),(0x1995a99534d504421cbf9,40,40),(0x2270df96e566cadcd5f4,40,42),(0x12caefa1e47da7d1fe0de5,40,45),(0x15f127e8fd1d43d486dabd,40,48),(0x1c57c3e455006b68f06839,40,52),(0x139e24206b67535f536440,41,52),(0x159345f17a43b277692bd0,41,58),(0x20e33c5f624d7196500f71,42,45),(0x16b8267005848022d62e9dd,45,45),(0x23965140fc6668e757e767,45,54),(0x5603521fb2e5484b7582354,45,59),(0x5ac7c237b65eca9369960a7,49,49)]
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
theorem conclusion : AffineWireTree.Solves t357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N357

namespace W113Vega13.C00.N359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x263a2e258fefdf8fa5c6,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a380535053405330530052d0a23021d041b040e1915]⟩,⟨2,0x126531135caab4c319b44c,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013702]⟩,⟨2,0x3499892b9bf1336b19187a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x13a3f2f39c0a434b332afc,0x120100101100,[.raw 2 0x37df75f 8 0x13b020135020c04]⟩,⟨2,0x2101c1090da3e2503791b6,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x170275f0462659f7e2d0,0x1000200110100,[.raw 2 0x1fff5df 33 0x12f024b3b643a32396437193501af3319304b2d08280227461f461d1e1902c51b]⟩,⟨2,0x15cf45a9db41d4e968cd60,0x110110001120,[.raw 2 0x35d7f5f 12 0x13902013a0137012f022308]⟩,⟨2,0x5b38b08ef04058f05286c,0x20100111100,[.raw 2 0x3fdf55f 6 0x12e02013702]⟩,⟨2,0x2d4975d9300bb25b7b09b2,0x110101001210,[.raw 2 0x35ddf77 25 0x131023c34232f412d05251e230a22021d0c1b1c19080d4115]⟩,⟨2,0x3368379a1837d3c372d36,0x1120100101100,[.raw 2 0x17df75f 8 0x13b020c04013502]⟩,⟨2,0xeef372f94bde039009c6a,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x13a0137012f022308013902]⟩,⟨2,0x1ac218cddbfa25f8cd8c20,0x1001010201110,[.raw 2 0x1f77f57 25 0x133020f3b053a0f380f2f01280a2414230221061d04191915]⟩,⟨2,0x41d1f6e43a05219c725c4,0x110101010201,[.raw 2 0x35dddfd 27 0x143a41381e340a31372f142d0228022104200e1d040e3c17013302]⟩,⟨2,0xaa95038799ea2cfdd5bfa,0x1110110000120,[.raw 2 0x15d7fdf 12 0x1390137012f06013a022304]⟩,⟨2,0x1762abc3564c1c12df79d8,0x110200101100,[.raw 2 0x35ff75f 12 0x13b02013a0137012f020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t359.length) := [(0x855df8d1a3fdc598e7ab0,13,13),(0x200b8b045019bd714907c,13,49),(0x7939712c270190bd7162e2,13,55),(0x6a2648276e846f9b6bf8c,14,16),(0x21b8cc64a0e8b0aac9dc,14,18),(0x4c4afd43a26976bb999844,14,55),(0x23b5299b7c805d07022d18,15,47),(0x1a50e5e5fa4eff19710ee2,15,58),(0x1f2acb0ba8fb00383600f4,16,45),(0x71f59f856bed4015a31e8,16,47),(0x702827e5f9525b68b289ae,16,52),(0x49ac16ffe1956d37943d6,17,59),(0x1d780933270892163b4bc,18,18),(0x888460ca087a30d1102f4,18,33),(0x33f54e9e9ae0b6a4e89774,19,45),(0x5ab74847d35ce4a6f3cec6,19,52),(0x1dc720074e544827d64480,20,51),(0xbff8ca1aff489e28463be,20,57),(0x303e9882192d3520c3f44,21,25),(0x62239d7554f6ccff9e628,22,26),(0x446737102871119ce4b30,22,43),(0x7310aa672a7ca04fedc714,22,45),(0x575ec694da8e9e9a9809a,22,50),(0xcacc62666bdaf3d111b0e,22,52),(0x11db6d03cd11544c38eb68,24,24),(0x3c25f8a0e64d24d40d80c,24,40),(0x38eeac52fe8c10de0c0bc,24,51),(0x3d0ed67ae709bda87a8354,25,25),(0x1a5ca99c6ad2601b2ffc,25,39),(0x154acac56cecbdb4dc9b2,25,42),(0x43912095eba163406af534,25,54),(0x2a061e004d4f9bb13c4a46,26,45),(0x22795dc60c6c220cc1c44a,26,47),(0x19729e422634ac2c8e86f0,26,52),(0xa69a967ec8f6cc995f308,26,54),(0x5b152c74e0111f11d74e6,26,58),(0x45f2942f33cf90415d54d2,30,47),(0x3567fc2736deffad44dee,30,58),(0x1ae99c909c991bc61890f4,31,31),(0x182e90a5b154881479409a,31,47),(0x150d520c3b6a3c431c7f0,32,36),(0x42a55e81a102085047538,32,40),(0x10086af8d23cc7d85feabc,32,49),(0x33219004aa57007a307a0e,32,58),(0x574ac2fab101fa9fcbafbe,33,45),(0x19f29f58a6cd90a4691998,33,47),(0x1a2290b057fb05d115807c,33,49),(0xd78345781e4b4727c3c30,36,38),(0x4a4acd9eb82f1a6d4750,38,40),(0x9010179e941f987a3e8bf,38,54),(0xd0953ce0fcbce71c411a9,38,55),(0x9d21ea82691474533ef8c,38,58),(0xb1ae53bfae29154e3a0bc,38,59),(0x214c6745a520c28d946f,39,39),(0x11b7232befe83286d33f0d,39,56),(0x2c6a455e9244249e478af,40,43),(0x1c73c6aa3ce6cdbb08ed2,40,44),(0xc3d270d2bdee62f27a004,40,45),(0x402526df51482aaa1bd03,40,47),(0x96ae6b68432a56aa8025,40,49),(0x14f53db6d0776c04067dc,40,52),(0x187e4e9411263eb275fd9,40,53),(0x190e5b824054fb3053abe,40,56),(0xfcc94e0945d0792faa14,40,57),(0x395f735b83e35e0d37b24,41,45),(0x39e0afed6e0230ba85f30,41,47),(0x3a9265e1ebcf3849b032d,41,52),(0x9dbb3c37ae23b94fb2807,41,58),(0x33241dd6035841b0514df,41,59),(0x2addc5a7cb2ccf43b9a66,42,43),(0xfd8d8b559323712373a7f,42,47),(0x34cb6b8bb2adf4452305a,42,51),(0x427f7227c512f02d7178b,42,56),(0xedb09a36fdd7bd3959501,42,58),(0x108388345d8b2860fa4701,42,59),(0xd2c2fd74edae502b6d9f,43,54)]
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
theorem conclusion : AffineWireTree.Solves t359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N359

namespace W113Vega13.C00.N360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,23395,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a380535053405330530052d0a23021d041b040e1915]⟩,⟨2,0x2f478,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a380f3505330a30052d052b0a22021d080d1e13]⟩,⟨2,0x21679,0x110100121100,[.raw 2 0x35df75f 23 0x534052e052d052b0a220420021d0210020d1413013b02]⟩,⟨2,62308,0x110101001120,[.raw 2 0x35ddf5f 8 0x13102013b022204]⟩,⟨2,56840,0x110100101120,[.raw 2 0x35df75f 8 0x136020b04013b02]⟩,⟨2,0x3975f,0x110110001120,[.raw 2 0x35d7f5f 12 0x13902013a0137012f022308]⟩,⟨2,53822,0x1001100111200,[.raw 2 0x1f5f57f 27 0xa3a3c340a2d2d2c012a02210e1d10180a14061204117817013802]⟩,⟨2,79635,0x101101211000,[.raw 2 0x375dd7f 16 0x13002013b01370136012f012d02230c]⟩,⟨2,74907,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b022204013102]⟩,⟨2,67252,0x1010010200111,[.raw 2 0x1df7fd5 16 0x13b01370136012f012d02230c013002]⟩,⟨2,16002,0x1110110200100,[.raw 2 0x15d7fdf 19 0x1390137022f012d01250223020d013a022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t360.length) := [(4436,0,0),(9299,0,1),(8959,0,2),(9756,0,3),(9662,0,4),(8618,0,5),(9630,0,6),(9599,0,7),(9491,0,8),(8984,0,9),(9171,0,10),(9062,0,11),(9477,0,12),(4640,1,1),(8954,1,2),(9389,1,3),(9877,1,4),(9117,1,5),(9053,1,6),(9362,1,7),(9040,1,8),(8943,1,9),(9696,1,10),(9417,1,11),(9572,1,12),(4638,2,2),(9301,2,3),(9097,2,4),(9493,2,5),(9465,2,6),(9742,2,7),(9366,2,8),(9319,2,9),(9272,2,10),(9049,2,11),(9218,2,12),(4477,3,3),(9286,3,4),(9616,3,5),(8754,3,6),(8809,3,7),(8965,3,8),(9242,3,9),(9501,3,10),(9608,3,11),(9287,3,12),(0x3037e5,3,45),(0x60ac4,3,55),(4932,4,4),(9116,4,5),(8608,4,6),(8965,4,7),(8735,4,8),(8686,4,9),(9715,4,10),(9500,4,11),(9567,4,12),(4302,5,5),(9886,5,6),(8987,5,7),(9979,5,8),(9632,5,9),(8853,5,10),(9286,5,11),(9133,5,12),(0x1062a9,5,47),(4598,6,6),(9201,6,7),(9183,6,8),(9630,6,9),(9057,6,10),(9216,6,11),(8925,6,12),(38527,6,39),(0xa3056,6,57),(3938,7,7),(9586,7,8),(10009,7,9),(9074,7,10),(9959,7,11),(8958,7,12),(4551,8,8),(9345,8,9),(9164,8,10),(9037,8,11),(9002,8,12),(4679,9,9),(8871,9,10),(8672,9,11),(9047,9,12),(4699,10,10),(9301,10,11),(9454,10,12),(0x60672,10,54),(4391,11,11),(9439,11,12),(0x3af48a,11,49),(4705,12,12),(0x2dbe40,12,35),(0x10a1cc,12,45),(69605,13,52),(0x93906,13,55),(0x41946,14,45),(0x1f5c5,14,47),(0x57216,14,54),(90186,15,45),(0x9a0ea,15,52),(0x56538,16,45),(92598,17,52),(0x5f75d,18,46),(0x57dad,18,49),(40533,18,52),(15489,19,47),(0x1d88d,19,52),(0x5e648,20,45),(0x52f72,20,52),(65439,21,45),(0x466a7,21,54),(11571,22,45),(0x2bb61,22,47),(65495,26,47),(6847,27,40),(0x36715,28,47),(6292,29,40),(19062,29,49),(10744,29,52),(16685,29,54),(0x52d8d,30,47),(36112,31,47),(12947,31,52),(48945,32,45),(0x43797,33,45),(0x3800d,33,47),(62760,33,52),(37657,33,55),(0x3553f,34,49),(88973,35,40),(0x73b81,35,47),(0x28df5b,35,51),(0x130121,35,55),(0x194978,35,58),(0x1b0e89,35,59),(362,37,40),(91908,37,54),(375,38,40),(20531,38,54),(47045,39,49),(6782,39,52),(4948,39,59),(38672,40,45),(44818,40,48),(37280,40,53),(30910,40,56),(54831,40,57),(2644,41,54),(18253,42,52),(0x546e3,44,55),(0x4951f,45,45),(0xdfc5e,45,49),(0xc0535,46,54),(0x20b18,51,56),(0xd7ffd,53,54),(0xd0c3d,54,56),(0x2257a6,54,57),(0x2a05c,55,56),(0xc7d2a,55,59),(0xd4f37,57,58),(0x60f61,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(637,![8,25,-12,12,40,-17,-25,-11,-19,-30,23,11,20]),(924,![19,3,10,-18,-6,2,-11,-40,1,19,3,25,-6]),(1217,![25,-3,-6,-18,-11,40,-20,19,-26,-8,10,-7,-1])]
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
theorem conclusion : AffineWireTree.Solves t360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N360

namespace W113Vega13.C00.N361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4a8e74f21ea8d143f6ce,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a380f3505330a30052d052b0a22021d080d1e13]⟩,⟨2,0x1b80347742bca36c4e2e,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013702]⟩,⟨2,0x20f559e357341febb722,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x229037c2ffff7688c85e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0x1c167bb9bbbf50d268a,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013502]⟩,⟨2,0x31c9aae60a6f2a99d182,0x110110201110,[.raw 2 0x35d7f57 21 0x5350533052d052b0a22041e021d04101411013902]⟩,⟨2,0x12452868817988dbd52e,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013902]⟩,⟨2,0x2a4612ba080a8b71f248,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x139020131020704]⟩,⟨2,0x239888db9161446bca72,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013102]⟩,⟨2,0xc11e29d6ed6921ebbce,0x10110201110,[.raw 2 0x3dd7f57 10 0x1360207040139020b04]⟩,⟨2,0x23da412d816b9cfe92,0x1001010110201,[.raw 2 0x1f775fd 27 0xf390a38053505340a32052f0a2d052b0a220618040d1917013102]⟩,⟨2,0x3661044e8e04479d1cdc,0x1001010201110,[.raw 2 0x1f77f57 31 0x133027d3901e1387d36642f7d2b02290d280196240196230a21461d02c517]⟩,⟨2,0xfd51167cdf868352df2,0x110101210001,[.raw 2 0x35dddfd 31 0x7d3901e1387d36642f7d2b02290d280196240196230a21461d02c517013302]⟩,⟨2,0x68ee17e3d52b5a79c90,0x110101010201,[.raw 2 0x35dddfd 27 0x463937380a351431412f462d0a2b02261221161d040d7817013302]⟩,⟨2,0x1f876d936229423dc71c,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013902]⟩,⟨2,0x18f6c3d42159f35c5376,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t361.length) := [(0x1fc85792231e7b1d75444,3,13),(0xc8ddfc618a622567900,3,38),(0xcfd86ae899824ff3a1e4,3,56),(0x33f3452bd8227bff484,13,13),(0x5af321fd6ea7649d6e0c,13,16),(0x631dd4d8430e0cc66a70,13,34),(0x62605b133e9dc00c7934,13,51),(0xb352b20ee43e8a7f0e76,13,55),(0x28adc12bf575db9031ca,15,54),(0x1c7935abd360daf643f4,16,29),(0xc02bf9e4179978872280,16,34),(0x5f0dbf2277b565a67968,16,45),(0xa0e7d0eefe1c6ceedbb0,16,52),(0x2f80a9cca5bf8db6882,16,53),(0x642560d504bb2a32e16,16,54),(0x5fcb2a5c113ca2e966e,18,43),(0xe45b705f56a84ffa8fda,18,45),(0xe57cf6586569d730f78e,18,47),(0x5731e30b2014a4f2cdd0,18,49),(0xd87c8fd028e8c4df9dd8,18,52),(0x7a11ec23c9dd3c070a6,18,56),(0x81232aa724097af2518e,18,57),(0x6da990f54cb2289320f0,22,45),(0xed8cf1d02b1ff235488,22,47),(0x5b9924df47919937dc44,24,34),(0x20ad4e4faa07ff1369c,24,51),(0xaed9bb5c05ace0a63b54,24,54),(0x2ceeb8ae189b08fc9340,29,29),(0x2df2c038eb35f9371de,29,39),(0x913d71bfaea0c2fc0a14,29,43),(0x651811e0bd63ed8e4580,29,49),(0x3535462adad216b25496,29,55),(0x5589c0320408531bee88,30,54),(0x8ab153f028d50c439056,31,45),(0x6b1a9abdf86e7926fd68,32,36),(0xf744ed8cdbaf73501f8,32,45),(0x49273797cdfc59ddb5c2,33,45),(0x297afc81289aad29b3a4a,35,44),(0x1995eb5147701ba220d8,36,38),(0x40cc04578595aa6e415e0,36,52),(0xbee4b08c6d8b6305d4ac,36,53),(0x4788f5916942c3f62c70,36,56),(0x83a7f108dd0dede9207,38,51),(0x4e140b522690bec400,39,39),(0x6c4ecd656090bd1c49d,39,43),(0x197c8c8727ec65204e55,39,45),(0x34cd02e03e0f33ebc66,39,48),(0x4b394baa1a19ce74780,39,49),(0x6c812b407584fc0dffc,39,51),(0x5b3ec78badd0b4411bb,39,52),(0xde8cd33369515b7a138,39,54),(0x176ef664cc210087b521,39,57),(0x6d3169046f7b3560a6,40,40),(0xdbf986ebb3b9af81a5a,40,43),(0xe26a0991aebdefc43b7,40,45),(0xa78da869c4540a2d950,40,48),(0x256d2837f7755d08ce12,40,53),(0x162ec96050c5a926b091,40,57),(0x20899139d8fbdb51cd7,41,54),(0x18498ebfddf7dcc3b8c42,43,49),(0x8ae8f2f9407aa951b903,43,52),(0x6142451551cd4a50b8da,43,54),(0x21b59b1a82db5c6c4bdc6,44,45),(0x7e0f7d45aab44b14c387,44,56),(0x95b23c4b461302690cb9,45,45),(0x1939b3dc9d5188e67cbd7,45,49),(0xa85471adcae5361d275e,47,50),(0xd065c0a7d66d9c04ed25,47,54),(0x4bbe4f81a80362eaf01d,47,57),(0x10aa4f33d369bbc72a0aa,49,49),(0x112aa264499a1591fc5f4,51,51),(0x871b67e66b9fe6203b58,51,53),(0x1e8db0e514c5c47ab909,51,56),(0xe92a1726d895f35c6c56,53,54),(0xd0791986d970faf1f5ca,54,56),(0x2396044ed7b2b7518c1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N361

namespace W113Vega13.C00.N362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xed52d68bbd37db65f80e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370135012b06]⟩,⟨2,0x4677d716a0b664a8ac10,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201370135012c06]⟩,⟨2,0xe2d3f2348ea099c7bc16,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13802052f052d021f021e021d0219020e0a0f]⟩,⟨2,0x10c33e5b9e9343935320a,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013702]⟩,⟨2,0xe216f646c6d36d44304,0x1001010110201,[.raw 2 0x1f775fd 27 0x37340532232f412d05252823041d0a1b1a190218080d4117013102]⟩,⟨2,0x8ff362376b52cb8693a0,0x1001210110001,[.raw 2 0x1f775fd 27 0x373805340f32282f642d19251422101d2c190618040d6417013102]⟩,⟨2,0x7670f8d760ed4d166c06,0x1120100101100,[.raw 2 0x17df75f 16 0x13801370131012f012d02230c013502]⟩,⟨2,0xae2152f14228c3e4fe64,0x110101001210,[.raw 2 0x35ddf77 27 0x1310237340532232f412d05252823041d0a1b1a190218080d4117]⟩,⟨2,0x1b2dccb890c0fab598ac,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13802052f052d1423021f021e021d0219020e0a11]⟩,⟨2,0x443257235b60fe9d81e8,0x110201001110,[.raw 2 0x35fdf57 27 0x13102373805340f32282f642d19251422101d2c190618040d6417]⟩,⟨2,0x4a7926904c53aba8b880,0x120110001101,[.raw 2 0x37d7f5d 16 0x12d020138013701350131012f02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t362.length) := [(0x6c443b0ec376b4a4e8a34,3,13),(0x3d4032dc28578592cee0,13,18),(0xef45250a3fa23af09378,13,36),(0x38ec2f0a6b825575b6ef6,13,55),(0x148ae9a3d198a3830b064,13,56),(0x3582a615db6c626406b8,14,51),(0x26e57d27839c01a26fcc,16,33),(0x1885bd4924829aa0c57d4,16,35),(0xbf3133ed8429882a8f08,16,52),(0x26ed850faf93d33302fc4,17,35),(0x123e344379a1531cb6466,18,47),(0x875ab8af98ddedc017d8,18,52),(0x8e0b5584b884c2cf1b4c,19,47),(0xe1c3c569268bee6b3d00,19,52),(0x69aa6a709a6ea1010b0,19,53),(0x2ec7766e2193ec533c0d0,20,35),(0x5624dadcccfba8e00238,21,35),(0x264f24f9c94ebfb29b0,21,43),(0xb095aa29ba24a61675c,21,45),(0xa4f44b47d95c6e986900,21,51),(0xa289a0676d7d9cd9c356,21,56),(0x662f1e3871ef3a4a649c,22,35),(0x1b84ca542b49dc280c5c,22,45),(0x20a27a0f1359559313d48,22,47),(0xb06c20e6e4553e3128dc,23,35),(0xdcd659085096d6092a18,23,45),(0x5db50f3103859e8f17a8,25,25),(0x32ee506093085272ff60,25,30),(0x16e3f313850da6e7fa58,25,41),(0x76c89a2d2c8adb0f3964,25,48),(0xa8bb4a6a3647c39f112c,25,54),(0x540a48de8fca32259920,26,34),(0x4eae5462e6049aacfc004,26,35),(0x41622893fcefe4f2a4de8,26,45),(0x4cc2d45a0747fc200eb88,26,56),(0x1a77b3e1299fced99988,27,27),(0x107b8eed0fa9edb904a,27,39),(0xaeff1df2d825ba479d08,27,45),(0xbd830702557b35100dec,27,48),(0xd0c64545c6033e625f78,27,54),(0x33a5244a737dc8124d22,28,47),(0x21acca9484d6da72f6ca4,28,56),(0x26e57d27839c01a26fcc,29,29),(0x1b664fe1bbb4ad418749e,29,43),(0x223c8353ca4b96a8bb8c,29,48),(0x13f4783b0c84ac7639778,29,53),(0x91ed73f4165a69a6ae58,30,31),(0xb5b4c34cf84120e1554e,30,48),(0x9830f8715ceeafededd2,30,54),(0x93788e7b1a5c724d428,31,45),(0x56f094f3dd05d2d855c40,32,36),(0x575b3745da741fd40dbc,32,54),(0x4c3f53bce3d0e1deab34,33,34),(0x71f4672c6718c8d7b0f30,33,35),(0x1e0c26a33a5397500e6dc,33,36),(0x5b77fed3b7b17f99cec2,33,43),(0x12bd1f7492ab956daaf1a,33,56),(0x6238fd107f62d0c9843a,35,38),(0x339a445f9a5781ee5ce6,35,39),(0x1c06b788e3f537cd77af6,37,48),(0x19ed0dacdd873291a220,38,45),(0x1b7f0bd0d1c02332fb00,38,54),(0x6a93948ce62d624c3db8,38,56),(0x4b3b177ccb57812792f0,39,47),(0x9b03c588be9624f8e2e,39,48),(0x2a1142abbd854fc05712,40,45),(0x18d0beadd8f8fd6f69de,41,45),(0x313bab108750670025d0,41,53),(0x3292ed7742f95836a69f,42,45),(0x164b52ccb97fae583dc5,42,48),(0xcc678641a77b4103ab,42,51),(0xfb246b6cdf02f93b345,42,53),(0x1b651fb798c834dd121f9,43,47),(0xb2f612b1c226a6243775,47,48),(0x3ac5b06a0c3ada452658f,47,50),(0x23f39a9c43f1aa00d1eec,47,52),(0x167efe689f95971c11f0,48,48),(0x34c37aee04b49f36e164b,49,49),(0x149d4df860b3fecea1908,50,51),(0x6e044e0a67df53e1153c3,52,55),(0xe784db46b612405490a1,52,56)]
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
theorem conclusion : AffineWireTree.Solves t362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N362

namespace W113Vega13.C00.N364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x248b0fab960b08e8b48,0x110101010201,[.raw 2 0x35dddfd 16 0x137013601350131012f02000c013302]⟩,⟨2,0x2634c9142645be3cbec,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013701360135013201310a]⟩,⟨2,0x8ecedad142b1f8c2988,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x2f63a5e95f90decdaf0,0x210100101100,[.raw 2 0x3ddf75f 8 0x137020136020104]⟩,⟨2,0xd9d8c2d9adcc3c2f48,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a350533052d052b0a23021e041d040d1413]⟩,⟨2,0x99398e3e4400a77cbb0,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201360132012e06]⟩,⟨2,0x160350e13ed0c5f9450,0x210101001110,[.raw 2 0x3dddf57 8 0x131020136022204]⟩,⟨2,0x3bc7b9c185855227174,0x1001010101210,[.raw 2 0x1f77777 16 0x133020137013601350131012f02000c]⟩,⟨2,0x14094651da7eedd59c0,0x1100120101100,[.raw 2 0x17df75f 12 0x13701360133022408013502]⟩,⟨2,0x8f8d59d1399bf9041c,0x110110001201,[.raw 2 0x35d7f7d 19 0x12d020a340531052f021e021d0419020e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t364.length) := [(0x2fc391ba3393f57a6d8,3,54),(0x14c20a1787a429b4a6c0,12,13),(0x1e951412e52bc735d8bc,12,53),(0x1573fed385b9f6af5c80,13,45),(0x106b0628367997903c74,13,49),(0x1106b4dd093a905af30c,13,52),(0x2307f78da7f6f4bced8,14,22),(0xbc6caa82ba99b1713e8,14,36),(0xb2174352e3c434f413c,14,49),(0x16d3d92d3c641341862,15,29),(0xe6583d32da4d790fd98,15,45),(0x44b35fc2fba5b29c7c,16,45),(0x6a140e5406ed4d8c9ac,16,47),(0x11dcb504ee1fae3fb664,16,52),(0xe69dccd73c79c5c24d0,16,54),(0x5b81f9176319ec3b2fc,18,45),(0x1408072a86cd358c808,18,52),(0x2959c03f7d1fa0eb5a4,18,53),(0xdd55cfff4222fd80204,18,54),(0x123e256a8330bee56378,18,55),(0x1a6c5d96798757bd218,20,47),(0x7d02268c962f63ebb1c,20,54),(0x128688a460382afbdfb4,20,55),(0x27a34326c62f3dafeee,21,29),(0x19255b121575144b6960,21,36),(0x1214fc28d575de9ac98,22,22),(0x158a1ae1bb0281384c64,22,45),(0x54971adaeb3e5322084,22,55),(0x300939feb3b09f6bbc8,23,23),(0x41ded204b10a28870c,23,40),(0x65502a1691b4e8e9820,23,47),(0x357a09515a97ad060,24,40),(0xd60a8cf0750408cc15c,24,51),(0xa38d114124233f7f8,24,54),(0x139c3e10b2d1acaae36,25,29),(0x385feb8a407f6725b22,26,29),(0xd6824a84805668e8c30,26,47),(0x269b38adf0450530240,27,29),(0x37e15d11e4fcec97044,28,55),(0x1e6d3f3639f8a995b82,29,32),(0x608cd348333d528cab,29,38),(0x1544b32b71829ed1dc,29,42),(0x494c720f53b720c1e93,29,45),(0x3eb0f7f25822ce2037d,29,47),(0x61c139351153a75e28e,29,53),(0xab5a6b972d1b4ab7f39,29,54),(0x2a4f20d781c575763a8,30,47),(0x2011c65e367ed5860b10,32,36),(0x8eb8f160fb9353731dc,32,49),(0x96110ccc02ac293895c,33,47),(0x10374f61dd68a2c83e4,33,49),(0x79fb2ff333951d9f73a,33,55),(0x342508dfc74a0aa4ff44,34,52),(0x176ef27468132660354,36,38),(0xb4d777470a7c0d2e2,39,39),(0x3b11c3df3c71a57a56,39,53),(0x1f8247d2f7c331d93f7,39,55),(0x11e4496c1071ab8fd80,40,45),(0x55b392bd5ec8936900,40,47),(0xd0d8325afc522affa,40,48),(0x190b57bdd771478d026,40,49),(0x1145d265c34adfbc300,40,52),(0x16e5a93e089da5addf2,40,53),(0x333edd98e7cac5a87e,41,47),(0x1722b871087f20284,41,51),(0xd91ff6cda2e86803be,42,51),(0x37356473b8debf353536,43,45),(0x45eae77a7b95964869a,44,54),(0x87ee73482f9eaa4db8e,45,45),(0x3b6206fa40dda351b0c,45,52),(0x5bf531e3ddedde679ce,45,55),(0xced03b461b2b0f5ef26,47,48),(0x668b9e00f1182ddced4,49,49),(0x74cc74bf2f78c51baac,49,54),(0xb7ebd44abe0265bd167,49,55),(0x10140e0152452316efc,50,50),(0x154c5676f1343eb12708,50,51),(0x30b90d87974d1428a1d2,51,53),(0xff462cd87813f88526c,51,54),(0x22bf343d2de99b35b67c,52,52),(0x848556506ecd0efb680,52,55),(0x25816761d5474f7479e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N364

namespace W113Vega13.C00.N368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5c7f4bf3b2f09291636536,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013a02]⟩,⟨2,0x11bbb2319c93edd4f721ade,0x1001010101120,[.raw 2 0x1f7775f 23 0x13302053a05380531052f14240a23061d0219020d1413]⟩,⟨2,0xe7e1bae9028f71456a3e6e,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x3a9ac71e991aaac6a9dd34,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013702]⟩,⟨2,0xb06257d007edc5a4fb546a,0x110100121100,[.raw 2 0x35df75f 31 0x1e3950385034502e502b012a01aa224220361d0a1c0a102a0f039519013702]⟩,⟨2,0x44061a4ac49d2df633ed9a,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053805360535053405311423081b020e1911]⟩,⟨2,0x2f065b96100d90c51bcbc4,0x110101010021,[.raw 2 0x35dddfd 23 0x53a05380531052f14240a23061d0219020d1413013302]⟩,⟨2,0x2c72f997ba1836234cd4fa,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩,⟨2,0x8beefc24e9007b6b4b106,0x110101011002,[.raw 2 0x35ddd7f 6 0x13a02013202]⟩,⟨2,0x11c34c3e335556b20125a2,0x1001101110200,[.raw 2 0x1f5d5ff 38 0x4b3608b3344b300ca72f1727072602ac1d02ac1b461901c8176415281110e6060fd01b013802]⟩,⟨2,0x8720dc4df02d9fcc52c27a,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,0x6b695e71b1ef10abbfaba6,0x110010001211,[.raw 2 0x35f7f75 38 0x138024b3608b3344b300ca72f1727072602ac1d02ac1b461901c8176415281110e6060fd01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t368.length) := [(0x39a56d5c9129fb6c846ca2,13,54),(0x11b1a2cecd5042ace1df2f0,14,29),(0x2ba8e2a9c3a904f80d023a0,14,34),(0x41f1c5b96a414133726aa,14,41),(0x13274dd332396b3691a0df8,14,56),(0x1d1a196897096e91137c918,14,57),(0x815950cb293a0e2cd830c6,15,47),(0x12d55b0d27a5eff821f2fcc,16,52),(0x5a17bd9149d09331769004,16,54),(0x54db8f83c85f5ed9c61030,18,32),(0x1eb23b20e34e1c72ee3e388,18,35),(0x920c66ed9c421e20955258,18,49),(0x6eddae191612065ad5358a,18,53),(0x39fe37ab57879dc1130818,18,56),(0x1eec6478be797942f96f18c,18,57),(0x149f25a62b5488ae3127f62,19,54),(0xea32b28b95f2053196a36,20,39),(0xda565d84171ae7626c4d1c,21,34),(0x498bae26626506f2bff830c,22,35),(0x88b83a3d384ab016277d0e,22,43),(0x7d1afbd4dfdb4af79fefd2,22,47),(0x525c720c66ebd47215ccca,22,54),(0x8b491ddf3f2a649bf6c17a,22,56),(0x126a00090671a7479abb59a,22,57),(0x1309c4545edd335898878e4,23,35),(0xb0480416a105883c0ab1c,23,39),(0x6559ee016b65b1787aa7c,23,40),(0x41d1e6b26a0a9893b33c39c,24,34),(0x24583bdc96205403031e58c,24,35),(0x39103111451e52a0079478,25,29),(0x91dc10646cfe40e9f6658,25,42),(0x232a309da3b9dbde352e0f0,25,54),(0xf02841ee306034ac425aa8,26,35),(0x110602bfe308b81ed1a0970,26,47),(0x2a86f0d0aa137322fcdc1a,26,56),(0x2d75cdd4c88c76880d2a28c,27,34),(0x4d8ac4d4dc3dd87cd0f209c,27,36),(0xbefacc3a5beb1cc1bd444,27,39),(0x967f74cd2c9313e092b362,28,47),(0xd0fc22431e7e136281f520,29,29),(0x31cc9bfbc403fc37f8ec6,29,39),(0x3c852dc6b36843909c2c82,29,54),(0x5ef10ca257cc1dce08b286,30,45),(0x6b909c5f88b54f02c4d182,30,47),(0x7f879efd89e96f7d456b8c,31,56),(0x979f6832d3d6a4ef82e8b0,32,36),(0x310d763e6ab61ce0627b98,32,47),(0x1e816b31b05323e6df0a3aa,33,47),(0x3874015efaaea7f1ab4f678,33,57),(0x19bce3a3e029b263a6cfff2,34,52),(0x218dc08ad4db5a3069d716,35,42),(0x3622b92974d1ca3cdc1f9e,36,38),(0x4b39f43f807e866b4b0c4,38,47),(0x2c33cdcb4d4ab6ef43cfe,39,39),(0x2018bfd5db308c06e507d,39,40),(0x338c1a71a975fef0a95d8,39,46),(0xf24fb42e8f725a782a6c6,39,47),(0x176d0d2d88eff3411b064f,39,52),(0xef46c51faea3bdef0256a,39,53),(0x60ff2c4379557110b44aa9,40,45),(0x923226c1973a57469127d,40,47),(0xcb94bfe5935adf8321f87,40,48),(0x2e49889f94c66d7948beb2,40,52),(0x23bd2d34eb8c4df91830b0,40,53),(0x2ac8a5799221c5b578b892,41,47),(0x201517173201914a6d6c9a,41,52),(0x40c0d9a2c0e58de24e496,41,54),(0xc55f32891f0312655532d,41,55),(0xae9cb0f46fe8182256f30,42,49),(0x1597597097c27f8ad1cb55,42,53),(0xf9f8fe3ad93b4f536cec4,43,44),(0x749dfba3ba84479b4b90f5,43,49),(0x2e151841a7456f9a444ebc4,43,52),(0x3e84b121ac6d5f81af68de,44,45),(0x1acb2c32823f3b09fb27c68,45,46),(0x4a63e4bb3f10c7dfde6832a,45,49),(0xd1d784cce3f0148c595626,45,58),(0x265b13be75c23d1431fc3e2,50,56),(0xc566496bdfecde121cc38b,56,56),(0x1298ee482be9f7ed9f8f341,57,57)]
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
theorem conclusion : AffineWireTree.Solves t368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N368

namespace W113Vega13.C00.N369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ca4b9e03df03a2c49114a2,0x1001010100210,[.raw 2 0x1f777f7 12 0x13a0201360131012e020008]⟩,⟨2,0x29da43af4b76f45384c0a0,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201360132012e06]⟩,⟨2,0x7acee0baf58ccbf1d12034,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x5fed01dcb0ae91562135a0,0x210101001110,[.raw 2 0x3dddf57 8 0x131020136022204]⟩,⟨2,0xc8c3e32ce0d7b7f2287ba2,0x110100121100,[.raw 2 0x35df75f 31 0x1e3950385034502e502b012a01aa224220361d0a1c0a102a0f039519013702]⟩,⟨2,0x7657bfd5219622f0c5df7c,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013702]⟩,⟨2,0x399cf72180366b67fa643c,0x110101011201,[.raw 2 0x35ddd7d 12 0x1360131012e020008013a02]⟩,⟨2,0x78c8b11785f2cb63d7c010,0x1001101110200,[.raw 2 0x1f5d5ff 38 0x4b3608b3344b300ca72f1727072602ac1d02ac1b461901c8176415281110e6060fd01b013802]⟩,⟨2,0x9dc269dda09d5fdca13732,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,0x1e7e162e255329d7d8b30a,0x110010001211,[.raw 2 0x35f7f75 38 0x138024b3608b3344b300ca72f1727072602ac1d02ac1b461901c8176415281110e6060fd01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t369.length) := [(0x2bdee5f3b95ee6e336be9e0,12,13),(0xd25904b8e7238be989f30,13,13),(0x9c5ccaa90217b0453a3294,13,29),(0x78315579015156d6b00f2a,13,57),(0xffaaf02dac00d7c507db00,14,36),(0x1964c4160ac60f7599fdc2c,14,56),(0x50965d4ff78421bc1c0028,16,29),(0x389a2febc7fb7e918f681b8,16,45),(0x3ecb0ab68374159407723bc,16,52),(0x45c99a21630fd4e6d1f4cc,16,53),(0x174c83b78fdd0ffdbb0a8a0,16,54),(0xbdfb016d02521d3e672b0e,16,57),(0x5e25912c413f8cddc1cbb4,17,29),(0xca95ec9f8d7827e35cdd4,18,29),(0x2ed80ddf436747b9a6cb20,18,43),(0x38662d79f02c09800063ba,18,46),(0xdd13d48ec3e6800f0db338,18,53),(0xe28befc123b051a77a25a0,18,54),(0x15e479ac24eed8e2836e8c6,18,57),(0xa7626f8d2423960d8c8db2,19,54),(0xa60d4516ca16b6450b075c,19,57),(0x1447d16b1ca4c3ef7a5bfe,20,52),(0x2450086dc694103a1c04dac,21,34),(0x207fe2e4b563d7a86b4850,21,35),(0xc936e12557c2041d7bd80,21,40),(0xa34c6b24d728a5df9f6780,22,43),(0x530a000749e5cf75690b94,22,56),(0x13a59c2deee39b6115bdbfc,22,57),(0x19bbfbfa02d628be57ced0,23,29),(0x517df0fe4a6823f41d60864,23,35),(0x521ad982dccf568c4ea68,23,39),(0x1549ad5eb98c3064d51878e,23,47),(0xee3e405ab31022eb679fdc,23,48),(0xf2481ef68fd8ff36697fc8,23,58),(0x6567521b5e7827c91122c,24,29),(0x1b894a9c318d4a5057e600,24,40),(0xd80a58d25083f1482a84b2,24,58),(0x12fcb05c0126ab99b88f994,25,29),(0x22f7c788da083fea4d81046,25,54),(0xcb183f0060bb41a3d5c964,25,57),(0x5815fe7ab47f455a4482d8,26,29),(0x964626c75751edbc9f042,26,40),(0xee492d5c9ec47ff31403a0,26,47),(0xe4d6c5accfe3a0040ab7d0,27,34),(0x26547bbf80c913c526b6e0,27,35),(0xc0d06e1ea1d04e28866b84,28,45),(0x4065f020db1c7922e4b534,28,46),(0x174a61351c6c19c4151626,28,48),(0x2213775d24354680378f96,29,39),(0x39fc20c72f1bf23a9bb3fc,29,48),(0x342828148317d9c42c1650,29,55),(0x6f042444289b8f60f0ec6,30,40),(0xff46a98428136a58708628,30,45),(0x1492e5efc0870884a46df2e,30,47),(0x41a1a950a9ef6f014dc6de8,31,36),(0x176c15a79b504c516e41b8,31,40),(0x67eacc71dbd87e2f93d03a,31,49),(0x1668e0ceb7ba8757c72f50c,32,36),(0xb9eaf0c6c90572d7c66b8,32,40),(0x200c825ef3f3b3a3d8723a6,32,47),(0x397e7a265a336c25e36bc14,33,47),(0x1e68db08f66d3723422c90a,33,56),(0x16f57ef471593eb07a46ccc,33,57),(0x1666dd94c649db6d4e4dad0,34,45),(0x81e024422d21dac119b53f2,34,52),(0x1f76d9a4f9bf3437ae4d2,38,47),(0x3b132281f995330ab6cfc,39,39),(0x106beb3c611f61f9303a2,39,45),(0x15062f3b43efc45710fab1,39,53),(0xfa66117a1addaeedd453,40,42),(0x9afdacd70844d4e937316,40,44),(0x11fba6c05d12354f24505a,40,46),(0x1855aec5a0ed44a7fe4ab4,40,47),(0x101c301eb81be321438f7f,41,47),(0x1e7c19b6b0e2cc7df8aca3,41,52),(0x1e1e28a0bba4d73714faa4,42,46),(0x1856cc881799e3f002782d,42,47),(0x170b5284331478fb1d3c452,43,52),(0x17f8aefa137c97e8e0f9335,49,49),(0x98294a0a84a32a99bfb76d,49,57),(0x2e174d9109aa90b023a1e9b,52,52),(0x89897787542590030027ce4,58,58)]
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
theorem conclusion : AffineWireTree.Solves t369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N369

namespace W113Vega13.C00.N371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1720dac322806b072573b8,0x1110010001120,[.raw 2 0x15f7f5f 33 0x13a0203db397d337d2f192d642b042a012701fa24281f018c1d5a17281404bf19]⟩,⟨2,0x117550b36a5eaa974d90a28,0x1001010101120,[.raw 2 0x1f7775f 27 0x133020f3a19390f38053605350f31142f012828240a1d020e2317]⟩,⟨2,0x11c1a439f1665b456d87d22,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x41c700a21bcff479559510,0x110100121100,[.raw 2 0x35df75f 30 0x1e3a19381e34372e052d372b012a46221a20181d0a1c160f01cd19013702]⟩,⟨2,0x142ff51dbe6a8bce834ecac,0x1110010001210,[.raw 2 0x15f7f77 27 0x13a0255392d341431412f2d2d012806201a1b0e17060e14065517]⟩,⟨2,0x452867992f9a3d746dc8bc,0x100100121100,[.raw 2 0x37df75f 31 0x12b022d3a0a394137373505341e31322f032802210c1d0c160815020e691b]⟩,⟨2,0x11f85295eda9ca5896a2c68,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053805360535053405311423081b020e1911]⟩,⟨2,0xde0ed8073a2acc86b4486,0x1001010110201,[.raw 2 0x1f775fd 10 0x1360132012e06013102]⟩,⟨2,0x11f78e9a699270bab1b896,0x1001101110200,[.raw 2 0x1f5d5ff 29 0x4b394b34323101af2f02270326141d141b28171e0e320601c817013802]⟩,⟨2,0x5ba0811d5b2b33f075e3c,0x110101021100,[.raw 2 0x35ddf5f 12 0x1360131012e060137022204]⟩,⟨2,0x2c833acbef477285f55b1a,0x1001010121100,[.raw 2 0x1f7775f 46 0x53a053605350a340533052d0a2302200219061819150f3a19390f38053605350f31142f012828240a1d020e2317]⟩,⟨2,0x259835ed1588a21c58557e,0x110101011200,[.raw 2 0x35ddd7f 10 0x1360131012e06013202]⟩,⟨2,0x1fc9c8a21727d894449030,0x210101001110,[.raw 2 0x3dddf57 8 0x131020136022204]⟩,⟨2,0x22651681bb899d5a20de90,0x1101110201,[.raw 2 0x3f5d5fd 27 0x55392d341431412f2d2d012806201a1b0e17060e14065517013a02]⟩,⟨2,0x65e2478f647f581db842d2,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,0x937f827f5a7a002e0e322,0x110101010021,[.raw 2 0x35dddfd 27 0xf3a19390f38053605350f31142f012828240a1d020e2317013302]⟩,⟨2,0x6c4b5fb61bfd332576496a,0x110101010201,[.raw 2 0x35dddfd 31 0x4b392338373614355a31732f232e3c2d032802210220081d180e641b013302]⟩,⟨2,0x32ca5d2775c0c00878e8,0x1001010100211,[.raw 2 0x1f777f5 10 0x1320201360131012e06]⟩,⟨2,0x10a461f5bd021fc927cc70,0x110101020011,[.raw 2 0x35ddff5 46 0xf3a19390f38053605350f31142f012828240a1d020e2317053a053605350a340533052d0a230220021906181915]⟩,⟨2,0x621d5fec5823886a971b4,0x111001021011,[.raw 2 0x357df75 27 0xf3a1439143805370a35143414310128081d04122315012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t371.length) := [(0x4c3e911d8d4df21d8b14f0,6,40),(0x307e5df97cfadf9cc0c66a,13,47),(0x1d97d74c753f2f41e185b8,14,18),(0x11b9c8421a573f5ff09ec60,16,45),(0xa55292b54ef1f3440d1d5e,16,52),(0xdd0b4e92ea320d93630114,16,57),(0xe25a2662a145f1777fda44,18,32),(0x16c1bbfa4337e8ca2a1bf8,18,35),(0x167aeca640a5f3647aa358e,18,54),(0x68d4e789d2aac0cc403a8a,18,58),(0xbc472992e52a46da21c00,20,38),(0x1154964f9eee2a2236af7d4,20,45),(0xccf2458453a38a28d7ba8,21,23),(0x6f18ed8d8b24e8246a0e7c,22,25),(0x4fd85b16d0bc011c2043030,22,35),(0xd92df64e581a84f157b1da,22,43),(0xceea55dd1ff56dbad43350,22,45),(0x6c6bd410b2ff4b97e56684,22,50),(0xcf5e97b0700fb867833716,22,51),(0x8e80d415b244b1565283b4,22,54),(0x2a1a664d7fb5c44cc02036,22,56),(0xa1d49b617e532fedf4c7e,23,40),(0x92dabdac83327728b8f4de,23,47),(0x26a567f98236318755160dc,24,35),(0x239617cc7fb10db9d1570,24,40),(0xd2cee0190b79f4aeb081fa,24,46),(0x42e343a6ed49ecf5a1baec,25,25),(0x1683805fd782ae3cc6d4190,25,47),(0x1f083436756bf5d98be5fc4,26,47),(0x1fecc6159b4dca01e5875be,28,45),(0x9d35193e3b274022695728,29,29),(0x54954ffa69712d50ed2934,29,31),(0xa77a7114059c5c5b496f00,29,32),(0xcf4122a65e7a4537af03a,29,41),(0x14d5dc80984b58306e10a0,29,42),(0x4a2bb98ff71fa62af10206,29,54),(0x1441c260615ac2056379626,30,45),(0x3b50c84ce65a0c5925b9a20,31,36),(0x13ef316ba2cc88dc9e0772,31,40),(0x1441c260615ac2056379626,31,47),(0x983d55ba937e72ab56304,31,49),(0x1c4cf679cbce0954183df3e,33,45),(0x1d9e79ea36a7495f0b8aea6,33,47),(0x858687cd9fcad5e3684464,34,38),(0x152e8fb9b81e9b0297abaca,36,38),(0x52d1a0866d4bd1ba89f89c,37,39),(0x64e4a2d613328f4cabb06,38,47),(0x4726cabc62089f3cb5c90e,38,57),(0x2682c06cb91ff28030311,39,39),(0x1837ea5e3e81d5fe44d66,39,40),(0x2cbe28e911419ad582741c,39,45),(0x99630fc3b6a8386335e60,39,46),(0xf9648bec1e0c7f8c65966,39,47),(0x27e9d81538f3b15b156863,39,52),(0x2ff35c081ca981f16da757,39,53),(0xe5f42f0df39ebf47883b4,39,57),(0x3b0f0310ae29cf6746d725,40,45),(0x903e2b326592359564769f,40,52),(0x66241b63525d2f87f143ba,40,53),(0x1c494541a6b0a7ed263da5,40,54),(0x13f4f506a0c8678ed3dbbf,40,55),(0x51c28c9445b01b50c73b7a,41,47),(0x34e8c24ae44d44ff2bf3e,41,52),(0x1e8ed257082032770ac401,41,54),(0x648c69438ff5ee1297fd,41,55),(0x8e486475221794559addc2,41,57),(0x26f54e36b0bae1d8161ae5,42,45),(0x2e57e4e5a46c9423549057,42,51),(0x2737562f07bc0a567e94df,42,56),(0x2783a263c10c05a3aca1bc,42,57),(0x83f99e0ee7431d91141f29e,43,52)]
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
theorem conclusion : AffineWireTree.Solves t371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N371

namespace W113Vega13.C00.N372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x130c6b230d9d28810e4,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013702]⟩,⟨2,0xc033d0f34f538d4e5a,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0x1097fa05daf2e522bcc,0x110100121100,[.raw 2 0x35df75f 25 0x5380a34052e052d052b14220820061d0210040f2815013702]⟩,⟨2,0x120f2d1013d27832c,0x1001010201110,[.raw 2 0x1f77f57 29 0x13302053a0539053605350f31142f0f2d0128282446230a1d020e2319]⟩,⟨2,0x17a3942c3a79e5b40fe,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c0232396438193664351930322b0229012702260a1d0a1b280d01e119]⟩,⟨2,0x7b00aeac35aeb85730,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x15c47ebbbceb0bf3e40,0x1001010101210,[.raw 2 0x1f77777 31 0x133024b392338373614355a31732f232e3c2d032802210220081d180e641b]⟩,⟨2,0xc20d5f3b9dc9a914fc,0x110101210001,[.raw 2 0x35dddfd 29 0x53a0539053605350f31142f0f2d0128282446230a1d020e2319013302]⟩,⟨2,0x251d1bb74d8e368f7f6,0x1110010001112,[.raw 2 0x15f7f57 8 0x138020c04013a02]⟩,⟨2,0x4131efaa70c675cf08,0x110101010201,[.raw 2 0x35dddfd 31 0x4b392338373614355a31732f232e3c2d032802210220081d180e641b013302]⟩,⟨2,0x7a19a6cab3df4250d4,0x1001101110200,[.raw 2 0x1f5d5ff 34 0x1fa3a01af374b3401af3102de2f03270726281d2818501550111e0e04f119013802]⟩,⟨2,0x9ece6e0a6e4e5777f2,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t372.length) := [(0x97e8728e6c4a0024b2,3,38),(0x124278d33194f11f999e,3,54),(0x768bdea6fed16b7562,6,40),(0x24c9edef83f3cf9d7c,12,38),(0x7d931729d2f2629d278,12,54),(0x6e8f3ba52c5d5426ea,13,55),(0x4b0b184bf93c611bb6a,14,49),(0x42a8432226272c29d0,14,56),(0x8abfbc020c4b563dea8,16,45),(0x147f681b7214a983c2e,16,49),(0x38cfa246b1b9e5d8f94,16,52),(0x69913a146013ea2a5c4,18,47),(0x49a6ae86a35626dcd80,18,49),(0x340e2a94bbb8146f2,18,53),(0x150f93c315c477d888e,18,54),(0x5ce10bf7286f026d42c,18,56),(0x5585f3eacd320a1dc4,20,35),(0x37b3bc0a1925d4fba,20,39),(0x28d7f7b21b6b85d41b4,20,47),(0x13343dd3c59f08fbf0c,21,36),(0x1d646fbb2ac4a911f7c,22,43),(0x888ea22a9bbe94dde0,22,46),(0x37510bd4a9e392dd83c,22,56),(0x4bca152a4beea71a37e,23,56),(0x37d5ec340f8aa66c70,24,47),(0x3e9454ee26472ae602a,26,47),(0x1b6172197a9f8922cb2,28,47),(0x123d1816f8b0b599318,29,29),(0x776d003017d05ebabc,29,35),(0x60c3d017ac8cbd62c2,29,39),(0x6942298744d0190ec6,29,43),(0x45fd963a845c1d3ce4e,29,48),(0x14a674cf708795db39e,29,53),(0x217a67432828acb0d2c,29,54),(0x60a1d7b026c3c030478,29,56),(0x119193a8886fbe85d1e,29,57),(0x190f07e1753aa4d8d32,31,47),(0x3c8f564a4d6e03d7ca0,32,36),(0x11af244608f21c103fa,32,45),(0x5055adc02532279d138,32,49),(0x458c612a7dc51c4edec,33,47),(0x9a0685fdc7a202e660,33,56),(0x1085fd71271417f18d4c,34,53),(0x12b2ebc0ddd7b60e6b44,34,58),(0x7a2c262ee7323cb6ed0,35,44),(0xb89e2933ac2043c2c0e,35,45),(0x8f75c5fe4bf9cb2c44,36,38),(0x119cf64771e3ccafbb7c,36,53),(0x242421b12ee8e2f84c,38,51),(0x4a2f78e5dfe45bc72,39,40),(0x61894f0b1c50445b40,39,44),(0x17e3b602bf70dd92f1,39,45),(0x9bc0ad8d8de28ed421,39,46),(0x1384a0ef219668ae6d,39,47),(0x1746adef46e49e48485,39,51),(0x7a6a6664b9766d3ff,39,52),(0x92ca6628eabb357c84,39,58),(0x982e586902f1676f5,40,40),(0xf16dca773b7b1e6cb3,40,45),(0x105ad46b94dc4143163,40,49),(0x1058c07c40a4532eddc,40,52),(0x36ab8057ce4bb9e172,40,53),(0x286d3b097ef2369fe3,40,54),(0x494e07bb2ce0b4dcca,40,55),(0xdf350df8c8d24a4ed3,40,57),(0xb14126ae22693f8bb9,40,58),(0x7d26262f2027199851d,43,47),(0x1e954207f1899965899,43,52),(0x51ad99f1ea34320ddeb,44,49),(0x56b29f0f52d01147f9a,45,46),(0xb3481ff722b079c16d3,45,49),(0xdbc532c322fd25f5ab9,45,56),(0x272a7765bd6ebd45dfe,47,48),(0x87fe1c6ccc85116d976,47,58),(0x32c2a04edf7f1f6d61b,49,49),(0xfd72d1ad277e11a6bcf,49,56),(0x44ad905056b3772bf3a,51,54),(0x9355a7425794a646f63,52,52),(0x14fab96306cc627443be,52,56),(0x873f048830703652fb,54,55)]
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
theorem conclusion : AffineWireTree.Solves t372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N372

namespace W113Vega13.C00.N375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1a9ad6fa69839c222e9e6,0x10210101100,[.raw 2 0x3df775f 35 0x13a020196394b3732364b337d2f4b2d022a0327019624501d14130a1202ac0c02931b]⟩,⟨2,0x62a5f31a8a2f55e6a6318,0x10110102100,[.raw 2 0x3dd77df 8 0x13a020139020c04]⟩,⟨2,0x716ad4ce3a8cab9bec418,0x10110201100,[.raw 2 0x3dd7f5f 17 0x13a020539052c14230613020e020d140d]⟩,⟨2,0x60317fa744f5c49fde6a0,0x1100100121100,[.raw 2 0x17df75f 21 0xa39053605340f2f052d0220021206101411013502]⟩,⟨2,0x2c44d5fa224355a2c2c60,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0x25c9c49406db60163930a,0x110100121100,[.raw 2 0x35df75f 23 0x534052e052d052b0a230220041d0210020f1413013702]⟩,⟨2,0x47fca46c994e9878dc494,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380201370131012d022308]⟩,⟨2,0x1e3b3f3f28300598b9ef6,0x100111200,[.raw 2 0x3fdf57f 26 0x13a0139012f06012a01290128012701261421141a460e01af11]⟩,⟨2,0x1b420b7ada8d9ada3af96,0x100121100,[.raw 2 0x3fdf75f 26 0x13a0139012f0602290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x4dbaed2e6dff2ba49806,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201360132012e06]⟩,⟨2,0x12c5fe5a85faaf1a0be84,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13802012d0223020106]⟩,⟨2,0x378b2fc0ac9feefb65178,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩,⟨2,0x2e5bd5739ae18f73fae18,0x1101001012011,[.raw 2 0x177ddf5 8 0x139020c04013a02]⟩,⟨2,0x5084e9ea0daadadeccaae,0x1001010110201,[.raw 2 0x1f775fd 10 0x1360132012e06013102]⟩,⟨2,0xc4013cdd4c4afc164932,0x1201010110001,[.raw 2 0x1f775fd 8 0x136022204013102]⟩,⟨2,0x29b8ce7cf34f6d85e14c0,0x101001021011,[.raw 2 0x377df75 30 0x13902018c3a7d3502d42f01290228141f0a1b1e151414500f380d038617]⟩,⟨2,0x50373c39d04e3fa4d710e,0x100211100,[.raw 2 0x3fdfd5f 35 0x13a0139012f0632391931022a04290328012732240196230a1914160a101e0e01af19]⟩,⟨2,0xd8052baa1fe0f3355960,0x1111011000211,[.raw 2 0x1575ff5 26 0x12a01290128012701261421141a460e01af11013a0139012f06]⟩,⟨2,0x5ad845a4201983b8388a,0x1001010100211,[.raw 2 0x1f777f5 10 0x1320201360131012e06]⟩,⟨2,0x232a77b4f2984e841a2ca,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0223020106013802]⟩,⟨2,0x1df3c3e3d9de7bf332d6c,0x110012001111,[.raw 2 0x35f7f55 12 0x1370131012d022308013802]⟩,⟨2,0x15711ca5419f8606e2d32,0x1011010120100,[.raw 2 0x1d777df 41 0x6873a6436048d3505a33404f12f192b04271026642307e822281d01dc0e02980d09971b0139022404]⟩,⟨2,0x8098155430f4bfb61de2,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13702013a020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t375.length) := [(0x2f6fc64e4524518b04c6e,6,39),(0xdc96be3e031779eaa4a30,13,22),(0x41880f1c076b6eeefbcc,13,40),(0x8b2760a55c04461525700,13,57),(0x1286fd134b22cfd3c4d7c,14,39),(0x739ba766f87d318c9126,14,40),(0x8aa865b38350b5737deb2,15,45),(0x2c312fe053122d712b270,16,22),(0x1cc0e0be981ae7f8db1806,17,47),(0x14a1adfa91cba3bf5f298a,17,57),(0x430796855c1efe54188a6,18,52),(0x8e367e6ffb3dd2663d76e,19,47),(0x102e863c36dee40d945202,19,57),(0x221cfb21f414fe25ee45c,20,22),(0x544f44c349e3bf661bcc,20,29),(0x2bdf82ccb02675f93ea,20,40),(0x1a419531044c97a3797b26,20,47),(0x1e1847b7e06d45755f92,21,39),(0xc2e941350b17db52f2eb8,22,24),(0x7e69fc5321f4db5fc74e,22,41),(0x11fea9ea65703a45dd0c4e,22,45),(0x15a8b3236f2a1b9a209688,23,34),(0x4b5ce1ad4e385a3dae2b8,23,35),(0x42f002a5c83571a4398cb4,24,35),(0x83d705b8760c077a3808c,24,52),(0x3de526363e166ebb82200,25,25),(0x16566bcf01ff97ba47b44,25,57),(0x193f46a19c63eb93eceef0,26,57),(0xbee8b4c35dd074c29f058,28,36),(0x262e8a8d7929b0f3b9678,29,29),(0x16ce1f5d7620d6dbd42ea,29,40),(0x23749dee4f96901dac7e4,30,57),(0x10a68214002d13dfe61550,31,34),(0x3d61e182d0944adfbd73a,31,45),(0xda168bb539977d4981352,31,57),(0x9cbde74cb56659c4c052,32,39),(0x63f7ce1283319697824e6,32,45),(0x6425abce750828ebc9e10,32,47),(0x6d572ef173fc387685ecc,33,34),(0xe1778e581f8d344968ff0,33,45),(0xa49bdd05eb8f51fef44e,34,42),(0x2055bd4af19a02aac6b36,36,38),(0x1655bcdd8e95acc808f3a,36,41),(0x2a6e999d0291cd786a744,36,42),(0x1836e70ddabe1dfe233ef,38,45),(0x1595400b65a5f3d0796b,38,49),(0x5e507742fdcefdd7c9d,39,40),(0x1daf1ed00ead1a55b765b,39,49),(0x116bdc22230b8b26f4c49,39,52),(0xc261a3359393b8493bee,39,53),(0x7787a414231fece57176,39,56),(0x273381edfa7630fdd9f7b,39,57),(0x37d4a051fc801ae0ae265,39,58),(0x2dfe5ecf463141daeddfd,40,52),(0x1436e09182a9ea0ab0c1a,40,54),(0x3f12c9b19560c711f8ef8,40,55),(0xdbb07fd564dddbdb388c,40,56),(0x3d5dd4b9fa74a4f511624,40,58),(0x62225cf65435968e0592,41,47),(0x403c0c81a70293bc91e7,41,49),(0x1dcbba6d2228c27fa07d3,41,57),(0x3416ea8638d5dbb1a46d,41,58),(0x168e0332e45edf284efa,42,45),(0x112a8df8e8733ddcfe50a,42,47),(0x3b82f227b850f7d5d173c,42,50),(0x83612d3b1a95e03fa42,42,51),(0x2fe49fa5e920e2f167ace,42,57),(0x1da65661c0c60c655070c5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N375

namespace W113Vega13.C00.N376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,1747,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013702]⟩,⟨2,0x1b8ec,0x110100121100,[.raw 2 0x35df75f 23 0x534052e052d052b0a230220041d0210020f1413013702]⟩,⟨2,44687,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,16397,0x110101010201,[.raw 2 0x35dddfd 18 0x13a013801350131012f022d02230e013302]⟩,⟨2,0x1a960,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a350533052d052b0a23021e041d040d1413]⟩,⟨2,77601,0x110102001110,[.raw 2 0x35dff57 12 0x1310201380137012d022308]⟩,⟨2,57339,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x337c5,0x1001010101210,[.raw 2 0x1f77777 18 0x13302013a013801350131012f022d02230e]⟩,⟨2,48600,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13802012d020104]⟩,⟨2,37227,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380201370131012d022308]⟩,⟨2,0x2744a,0x1101001020011,[.raw 2 0x177dff5 8 0x13a02012e020704]⟩,⟨2,33176,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013a02]⟩,⟨2,63065,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,8805,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩,⟨2,17858,0x110012001111,[.raw 2 0x35f7f55 12 0x1370131012d022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t376.length) := [(4898,0,0),(8591,0,1),(8072,0,2),(8023,0,3),(9562,0,4),(8317,0,5),(8764,0,6),(8489,0,7),(8869,0,8),(8340,0,9),(8004,0,10),(9487,0,11),(8436,0,12),(4442,1,1),(9201,1,2),(9066,1,3),(8755,1,4),(8806,1,5),(9013,1,6),(8400,1,7),(8216,1,8),(8223,1,9),(8419,1,10),(8944,1,11),(8511,1,12),(4893,2,2),(9315,2,3),(8246,2,4),(8851,2,5),(8484,2,6),(8395,2,7),(8109,2,8),(8708,2,9),(8752,2,10),(8671,2,11),(8626,2,12),(4496,3,3),(8105,3,4),(8811,3,5),(8216,3,6),(8742,3,7),(8630,3,8),(9335,3,9),(9147,3,10),(8268,3,11),(8965,3,12),(0x217b84,3,45),(0x383ee,3,47),(4649,4,4),(8297,4,5),(8566,4,6),(8565,4,7),(8897,4,8),(8576,4,9),(8150,4,10),(9419,4,11),(8502,4,12),(4396,5,5),(8515,5,6),(8934,5,7),(8844,5,8),(9185,5,9),(9125,5,10),(8363,5,11),(8933,5,12),(3910,6,6),(8799,6,7),(9241,6,8),(9634,6,9),(8802,6,10),(8782,6,11),(8908,6,12),(4516,7,7),(9050,7,8),(8999,7,9),(9159,7,10),(8216,7,11),(8967,7,12),(0xd58b0,7,35),(0x1da25e,7,56),(4562,8,8),(8559,8,9),(8963,8,10),(8458,8,11),(8819,8,12),(4089,9,9),(9132,9,10),(8125,9,11),(8798,9,12),(4802,10,10),(7797,10,11),(9114,10,12),(0xe2f82,10,45),(4814,11,11),(8325,11,12),(4451,12,12),(0x9ae85,12,46),(0x11c067,14,34),(0x1bdd0,15,45),(36846,16,45),(94831,16,52),(62355,20,45),(0x25c7f,22,34),(5761,22,39),(4197,22,43),(0x23b74,22,45),(0x48584,22,47),(15368,22,52),(0x6c606,24,35),(0x1285b2,29,36),(0x29068,29,51),(0xe488e,30,45),(0x1041ab,34,47),(0xad028,34,52),(0xe224a,34,53),(0x128992,34,55),(0x16ffc0,34,56),(0x6786ce,35,36),(11786,35,39),(45743,35,40),(0xe1ceb,35,43),(0x2970fa,35,46),(0x84fa9,35,48),(0x1ddc03,36,45),(0x223554,36,47),(0x10225a,36,49),(0x39baa2,36,54),(0x204d45,36,56),(15677,39,45),(6193,39,46),(27491,39,51),(12482,39,52),(9011,39,53),(35886,39,56),(24739,40,45),(13533,40,46),(3391,40,48),(641,40,51),(31034,40,52),(44974,40,53),(17230,40,56),(21027,40,57),(0x1d765a,44,45),(0x80419,44,47),(0x85ded,45,45),(0x1e946b,45,46),(0x10d741,46,47),(0x88acb,46,49),(0x1a393c,46,56),(0x4f651,46,58),(0xf290a,47,49),(0x92303,47,51),(0xa9547,47,57),(24349,48,56),(0x110fbe,49,49),(0x68878,49,53),(44747,49,54),(0x29f8d,49,55),(0x2b1d5,49,57),(0x76d2e,51,56),(0x41aeb,52,52),(51754,54,57),(0x7c016,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(706,![4,3,-10,14,20,-19,-14,-14,-15,-14,29,8,40]),(214,![0,17,0,-18,-8,-11,-40,-1,13,36,0,5,6]),(370,![40,4,-16,-27,32,-18,-1,-16,0,-19,-37,39,-15]),(403,![13,-24,-40,-14,8,3,8,20,30,6,15,-14,8])]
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
theorem conclusion : AffineWireTree.Solves t376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N376

namespace W113Vega13.C00.N378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf2eb5e5d6162258b8dae,0x110100101120,[.raw 2 0x35df75f 8 0x131022204013702]⟩,⟨2,0x11a6411544b6b119a9cec,0x110100121100,[.raw 2 0x35df75f 23 0x534052e052d052b0a230220041d0210020f1413013702]⟩,⟨2,0x46cac30e277478a55e20,0x110100201110,[.raw 2 0x35dff57 14 0x13102220401380137012d022308]⟩,⟨2,0x2df968666942d5374713c,0x1001010101210,[.raw 2 0x1f77777 18 0x13302013a013801350131012f022d02230e]⟩,⟨2,0x364febcd45b8c8fac9caa,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,0x7cd446e63df8d203ec36,0x1001010110201,[.raw 2 0x1f775fd 10 0x1360132012e06013102]⟩,⟨2,0xce377770fc35a26f676,0x110201001110,[.raw 2 0x35fdf57 12 0x1310201380137012d022208]⟩,⟨2,0x7c9ca5fe89f7c106a698,0x110102001110,[.raw 2 0x35dff57 12 0x1310201380137012d022308]⟩,⟨2,0x113edb249052cc1cc7730,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x15abce31d70e7463e8964,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a350533052d052b0a23021e041d040d1413]⟩,⟨2,0x16f4c35537720e8445ea6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0xee6e3dd4143563003074,0x110101010201,[.raw 2 0x35dddfd 18 0x13a013801350131012f022d02230e013302]⟩,⟨2,0x4a33b19b16d4aadfc0d9a,0x2010110101100,[.raw 2 0x3dd775f 8 0x139020304013a02]⟩,⟨2,0x121d8d154676345964628,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380201370131012d022308]⟩,⟨2,0x8a2cc46d128b113b7c8a,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13802012d020104]⟩,⟨2,0x11174daf06633f453df56,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020139020304]⟩,⟨2,0x39a93e5a026e37172ada,0x110101011200,[.raw 2 0x35ddd7f 10 0x1360131012e06013202]⟩,⟨2,0x263b8f17f7a8f64d70de,0x1001010100211,[.raw 2 0x1f777f5 10 0x1320201360131012e06]⟩,⟨2,0x16cb7a50350c5d3ad5a40,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t378.length) := [(0xe9d3e57bb2422f5d4f8c,3,38),(0xfba69a8438d6401ef5a0,3,40),(0x86c3e4e1d81b726fb66fc,13,35),(0x829458008135b56b8fd6c,13,58),(0x6f5e76f10d334d56d3b34,14,36),(0x6fdf1184499e6a570b5b6,15,45),(0x361144b5f24c6352f41a6,16,45),(0xd66079c6fd3148226e80a,16,52),(0x599b194f0e45764782d3e,18,43),(0x38507a74c6e3fff7f523e,18,52),(0x3f36e983a803da708ec2c,18,54),(0x92c1fac92c17d4b29dbaa,20,45),(0x2b53735a07adcfb389ec,20,52),(0x4e93368781eef82dd4a4,20,56),(0xc94830a499bc0989800b4,20,57),(0x8ddd8e61d23e744a843c,21,43),(0x18ae7e2fc5711bc08e774,22,24),(0x21f8b4d5c3c912078dc02,22,53),(0x1ffe22b187ecb8cea2b78,23,56),(0x26b8b29d417ff0e8c8888,23,57),(0x213d1d4e63ddd193615e0,24,29),(0x103a54307bf20583d6c5c,24,34),(0x1c88f6bc6965ae83732a90,24,35),(0x603c461a806f89b6cff76,24,52),(0x3806ddf37bc7bc6543fc,25,25),(0x15f64ab7e8b6cdde03e3dc,25,34),(0x3050040a46e5df6f3a462,25,47),(0x68eee04ccba76bf9cfb5e,25,54),(0x20d02313a94c1e46fe3b8,26,52),(0x3bee56f4c295047baca60,27,34),(0x2944123b34a2c9791bd26,27,51),(0x2bd8064173f03c22238e,29,39),(0x1358bfdaa97da273358ca,29,44),(0x70fb290464f035abc0e3e,29,46),(0x162681de2e1a6f14af5a6,29,49),(0x66df5d554edaf437c2d8c,29,51),(0x208a54e2897df3fba52a2,29,57),(0x318fe88d86f3a41ecacb4,30,45),(0xb9eaaa9c2ff4ebc88eed0,32,36),(0x23eb843170a6584abcf60,32,44),(0x2ff6b88fdcaec28b7066e,32,47),(0xd5a777f8922ee1d46cb1e,33,45),(0x2f077ec8850dbcfba1e5a,33,47),(0x3dac76455c90647fc60,35,41),(0x142b5d9960abfd6df085a4,35,54),(0x25741c9178cb913d1588,38,49),(0x54e83fd2b891eb9eef9,39,45),(0x5bcf20dd69628dfb3e6b,39,49),(0xcfd35d90222f5c6ab9f0,39,51),(0x6541902a0520768266c,39,53),(0x63b098beae129d97f3e3,39,56),(0x688c4affe62e320bb7,40,40),(0xdc12db14cc3bc5aa5da7,40,45),(0x875376abc8084c191d08,40,46),(0x39635da840f7b7f4232a,40,49),(0x31b079594d94a96c68f1,40,52),(0xbd5aacd1ebcd9de0e557,40,53),(0x7677643d43ddf5dace0a,40,56),(0x6b53fae94c4bd790b897,40,57),(0x29861516737fc31f815e,42,43),(0x31c5a2abb65fa1053762,42,48),(0x196e59818e816d6e7fee,42,51),(0x3678fac3c2cc02a25e98d,43,47),(0xb51a1426fc17ad2338a29,43,50),(0x270baa1b2c5c882952ddc,44,52),(0x1fbb8d7d5502facd6ddf2,46,46),(0xb3af17c1baeb807609aea,46,56),(0x81b7b3d8ff74f81522c8e,47,47),(0x90c4278075f70603415be,48,56),(0x57115e4540f23a2fe77ae,49,49),(0x6dfe0ec99bfb7c635673c,52,52),(0x5587d1797b98fd1d36c3e,54,58),(0x4be171a633f4aa58a2ace,58,58)]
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
theorem conclusion : AffineWireTree.Solves t378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N378

namespace W113Vega13.C00.N379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7f01bcf54cfcdcee06,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020136020104]⟩,⟨2,0x1101a0fa4f411fc408,0x110100121100,[.raw 2 0x35df75f 23 0x534052e052d052b0a230220041d0210020f1413013702]⟩,⟨2,0xe94c9ca610d1a628,0x110120101100,[.raw 2 0x35df75f 8 0x13a020b04013702]⟩,⟨2,0xb29d9fab4de9a829e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0x1b5e139ddb16450,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a350533052d052b0a23021e041d040d1413]⟩,⟨2,0x38b4d7f4865f2b6c0,0x1001012110001,[.raw 2 0x1f775fd 17 0x13a01380137013602230200020d013102]⟩,⟨2,0x6dca30c4e89aae982,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f020536053505340a330531052d0a23041f021d021c020e0f17]⟩,⟨2,0x1f793dd1ad142cfb34,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380201370131012d022308]⟩,⟨2,0x147a51f8c06957ab3e,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201360132012e06]⟩,⟨2,0xefc77ad0e790a9f00,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020137022204]⟩,⟨2,0x1dafe1c82751997332,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013102]⟩,⟨2,0x4cd70673a99ddfcfa,0x1001010100211,[.raw 2 0x1f777f5 10 0x1320201360131012e06]⟩,⟨2,0x122dffc3e7037f2670,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t379.length) := [(0x4a18f21079b67ccaa0,3,13),(0x2d4378ccef3e6dce8,3,38),(0x5ab35307e7b3106dec,12,13),(0x1a6eb255e40560fecc,13,13),(0xacdc197d899db4f888,13,52),(0x2b9abc2335a8a191ee,13,54),(0x4f0107b8046be5cff2,13,55),(0x1fddb50240808d0898,14,29),(0x48d6a16ab0842c1a86,15,52),(0x4d0c1f209436e88970,16,52),(0x53440f31b8dbbe9d0a,17,52),(0x566522776b7ffa44,18,39),(0x30f109d5d88356abfa,18,48),(0x3fd9d5b22b2bb92cfe,18,52),(0x3e83d1a46e82e7954a,18,58),(0x577085b18f87a7d0f8,19,35),(0x5f3d9f2ab2b04398a,19,43),(0x30f146e6037b406f0,19,52),(0x623a19c87b11499ffc,20,45),(0x2fa064d3b623faf186,20,52),(0x5b6ded3a312209526,20,58),(0x4c388c79c5ecd44b4,21,29),(0xc08ac11e3f6d7c8aee,21,51),(0x72e840466d9d7d0a10,22,29),(0x9a81958947b8932390,22,36),(0x3771621a3c61990026,22,44),(0x6fd9347e0dcfb54928,22,45),(0x1cd4627b563d45829e,22,47),(0x797041d7bbe6a88608,22,51),(0x693af2ac15bb52a526,22,54),(0x26b65af4d830ab38a,22,55),(0x2da3a9f5902963787c,23,58),(0x3e2f5e90684535a6ec,24,34),(0xa99ad18e786e1cd21c,24,35),(0x1e605c0d1aca8ddf2,24,58),(0x9c0e8a0394a7b24cc8,25,34),(0x567cd549f4124b9e68,25,43),(0xf274ce5cbc39acac0,27,45),(0x70a4146e5dcf13dd4,28,47),(0xc21fd7cd6f63368e4,28,51),(0x424dc974a1312ba64,29,31),(0x6428c7e0aaea598b18,29,32),(0xd42855772ff8c2e,29,38),(0x3cbca542106579ed6,29,45),(0x28f587b30cb66d5c24,29,52),(0x70a4146e5dcf13dd4,29,53),(0x1187d8b73e00532fd4,29,54),(0x23838d5377522e9298,29,58),(0x1e1f3e103b6bf5da2,30,51),(0xb7eda9d36b0a623ac,31,43),(0xe295f15e505fd3fa54,32,36),(0x6be9c41d3fba130fac,32,51),(0x7ece31f616af0fac36,33,45),(0xa11b1006055e9cd70,33,54),(0x36c2653334ce33a06,35,39),(0x22b80d3593df485f7fc,35,51),(0x4dafc193cca2f91b39e,35,54),(0x1cee5c756912eb27864,35,55),(0x13bac83abcacc1fdba,36,42),(0x11a3fbbfb287876b66,38,45),(0xd908f354c612471e3,38,49),(0x3d6745997350a9d96,39,49),(0xaac3d8971fe994133,40,45),(0x8659fd991a59eeb3e,40,47),(0x2d1b182d6d20428cc,40,49),(0x611bbc0fae45dc76c,40,55),(0x3cbcfee4421fb220d,40,56),(0x11d45a07cf5be2f23,42,43),(0x434f231ac94fb2d07,42,47),(0x99194b19db7368ae7d,43,43),(0x13290d25afc624b6efa,43,50),(0x87d9886ea0d963f3c6,44,46),(0x51661123fb7b613b0a,44,52),(0x319c412163550af76,45,46),(0x947c07e8c6082f28b0,46,47),(0xa1407f4d1de1900201,51,58),(0x10d9534499c5e2fda75,56,56),(0x66182039feb84b3202,56,58),(0x72be39290e46f430f2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N379

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve379 : AffineWireTree.Solves t379 goal := N379.conclusion
theorem solve378 : AffineWireTree.Solves t378 goal := N378.conclusion
theorem solve377 : AffineWireTree.Solves t377 goal := AffineWireTree.combine t377 l377 goal solve378 solve379
theorem solve376 : AffineWireTree.Solves t376 goal := N376.conclusion
theorem solve375 : AffineWireTree.Solves t375 goal := N375.conclusion
theorem solve374 : AffineWireTree.Solves t374 goal := AffineWireTree.combine t374 l374 goal solve375 solve376
theorem solve373 : AffineWireTree.Solves t373 goal := AffineWireTree.combine t373 l373 goal solve374 solve377
theorem solve372 : AffineWireTree.Solves t372 goal := N372.conclusion
theorem solve371 : AffineWireTree.Solves t371 goal := N371.conclusion
theorem solve370 : AffineWireTree.Solves t370 goal := AffineWireTree.combine t370 l370 goal solve371 solve372
theorem solve369 : AffineWireTree.Solves t369 goal := N369.conclusion
theorem solve368 : AffineWireTree.Solves t368 goal := N368.conclusion
theorem solve367 : AffineWireTree.Solves t367 goal := AffineWireTree.combine t367 l367 goal solve368 solve369
theorem solve366 : AffineWireTree.Solves t366 goal := AffineWireTree.combine t366 l366 goal solve367 solve370
theorem solve365 : AffineWireTree.Solves t365 goal := AffineWireTree.combine t365 l365 goal solve366 solve373
theorem solve364 : AffineWireTree.Solves t364 goal := N364.conclusion
theorem solve363 : AffineWireTree.Solves t363 goal := AffineWireTree.combine t363 l363 goal solve364 solve365
theorem solve362 : AffineWireTree.Solves t362 goal := N362.conclusion
theorem solve361 : AffineWireTree.Solves t361 goal := N361.conclusion
theorem solve360 : AffineWireTree.Solves t360 goal := N360.conclusion
theorem solve359 : AffineWireTree.Solves t359 goal := N359.conclusion
theorem solve358 : AffineWireTree.Solves t358 goal := AffineWireTree.combine t358 l358 goal solve359 solve360
theorem solve357 : AffineWireTree.Solves t357 goal := N357.conclusion
theorem solve356 : AffineWireTree.Solves t356 goal := N356.conclusion
theorem solve355 : AffineWireTree.Solves t355 goal := AffineWireTree.combine t355 l355 goal solve356 solve357
theorem solve354 : AffineWireTree.Solves t354 goal := N354.conclusion
theorem solve353 : AffineWireTree.Solves t353 goal := N353.conclusion
theorem solve352 : AffineWireTree.Solves t352 goal := AffineWireTree.combine t352 l352 goal solve353 solve354
theorem solve351 : AffineWireTree.Solves t351 goal := AffineWireTree.combine t351 l351 goal solve352 solve355
theorem solve350 : AffineWireTree.Solves t350 goal := AffineWireTree.combine t350 l350 goal solve351 solve358
theorem solve349 : AffineWireTree.Solves t349 goal := AffineWireTree.combine t349 l349 goal solve350 solve361
theorem solve348 : AffineWireTree.Solves t348 goal := AffineWireTree.combine t348 l348 goal solve349 solve362
theorem solve347 : AffineWireTree.Solves t347 goal := N347.conclusion
theorem solve346 : AffineWireTree.Solves t346 goal := N346.conclusion
theorem solve345 : AffineWireTree.Solves t345 goal := N345.conclusion
theorem solve344 : AffineWireTree.Solves t344 goal := AffineWireTree.combine t344 l344 goal solve345 solve346
theorem solve343 : AffineWireTree.Solves t343 goal := N343.conclusion
theorem solve342 : AffineWireTree.Solves t342 goal := AffineWireTree.combine t342 l342 goal solve343 solve344
theorem solve341 : AffineWireTree.Solves t341 goal := N341.conclusion
theorem solve340 : AffineWireTree.Solves t340 goal := N340.conclusion
theorem solve339 : AffineWireTree.Solves t339 goal := AffineWireTree.combine t339 l339 goal solve340 solve341
theorem solve338 : AffineWireTree.Solves t338 goal := N338.conclusion
theorem solve337 : AffineWireTree.Solves t337 goal := AffineWireTree.combine t337 l337 goal solve338 solve339
theorem solve336 : AffineWireTree.Solves t336 goal := AffineWireTree.combine t336 l336 goal solve337 solve342
theorem solve335 : AffineWireTree.Solves t335 goal := AffineWireTree.combine t335 l335 goal solve336 solve347
theorem solve334 : AffineWireTree.Solves t334 goal := N334.conclusion
theorem solve333 : AffineWireTree.Solves t333 goal := AffineWireTree.combine t333 l333 goal solve334 solve335
theorem solve332 : AffineWireTree.Solves t332 goal := AffineWireTree.combine t332 l332 goal solve333 solve348
theorem solve331 : AffineWireTree.Solves t331 goal := AffineWireTree.combine t331 l331 goal solve332 solve363
theorem solve330 : AffineWireTree.Solves t330 goal := N330.conclusion
theorem solve329 : AffineWireTree.Solves t329 goal := N329.conclusion
theorem solve328 : AffineWireTree.Solves t328 goal := AffineWireTree.combine t328 l328 goal solve329 solve330
theorem solve327 : AffineWireTree.Solves t327 goal := N327.conclusion
theorem solve326 : AffineWireTree.Solves t326 goal := N326.conclusion
theorem solve325 : AffineWireTree.Solves t325 goal := N325.conclusion
theorem solve324 : AffineWireTree.Solves t324 goal := AffineWireTree.combine t324 l324 goal solve325 solve326
theorem solve323 : AffineWireTree.Solves t323 goal := AffineWireTree.combine t323 l323 goal solve324 solve327
theorem solve322 : AffineWireTree.Solves t322 goal := AffineWireTree.combine t322 l322 goal solve323 solve328
theorem solve321 : AffineWireTree.Solves t321 goal := AffineWireTree.combine t321 l321 goal solve322 solve331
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v320 : Valid t320 x := by
      refine push_valid 38 t232 ⟨negLinear l232, true⟩ x v232 ?_
      change 0 < evalLinear (negLinear l232) x
      rw [evalLinear_neg, e232]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e320 : evalLinear l320 x = signedMass w 4668 := eval_mask w 4668 l320 (by decide +kernel)
    have v321 : Valid t321 x := by
      refine push_valid 38 t320 ⟨l320, false⟩ x v320 ?_
      change 0 ≤ evalLinear l320 x
      rw [e320]
      exact hpos 4668 (by decide)
    exact solve321 x (fun j => hw.nonneg _) (weights_mass w hw) v321
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
