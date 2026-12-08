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
def t380 := AffineClosure.negative t320 l320
def l380 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t381 := AffineClosure.positive t380 l380
def l381 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t382 := AffineClosure.positive t381 l381
def l382 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t383 := AffineClosure.positive t382 l382
def l383 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t384 := AffineClosure.positive t383 l383
def l384 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t385 := AffineClosure.positive t384 l384
def t386 := AffineClosure.negative t384 l384
def t387 := AffineClosure.negative t383 l383
def l387 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t388 := AffineClosure.positive t387 l387
def t389 := AffineClosure.negative t387 l387
def l389 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t390 := AffineClosure.positive t389 l389
def t391 := AffineClosure.negative t389 l389
def t392 := AffineClosure.negative t382 l382
def l392 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t393 := AffineClosure.positive t392 l392
def l393 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t394 := AffineClosure.positive t393 l393
def t395 := AffineClosure.negative t393 l393
def t396 := AffineClosure.negative t392 l392
def l396 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t397 := AffineClosure.positive t396 l396
def l397 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t398 := AffineClosure.positive t397 l397
def l398 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t399 := AffineClosure.positive t398 l398
def l399 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t400 := AffineClosure.positive t399 l399
def l400 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t401 := AffineClosure.positive t400 l400
def t402 := AffineClosure.negative t400 l400
def t403 := AffineClosure.negative t399 l399
def t404 := AffineClosure.negative t398 l398
def t405 := AffineClosure.negative t397 l397
def t406 := AffineClosure.negative t396 l396
def l406 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t407 := AffineClosure.positive t406 l406
def l407 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t408 := AffineClosure.positive t407 l407
def t409 := AffineClosure.negative t407 l407
def l409 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t410 := AffineClosure.positive t409 l409
def l410 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t411 := AffineClosure.positive t410 l410
def t412 := AffineClosure.negative t410 l410
def l412 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t413 := AffineClosure.positive t412 l412
def t414 := AffineClosure.negative t412 l412
def t415 := AffineClosure.negative t409 l409
def t416 := AffineClosure.negative t406 l406
def t417 := AffineClosure.negative t381 l381
def l417 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t418 := AffineClosure.positive t417 l417
def l418 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t419 := AffineClosure.positive t418 l418
def l419 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t420 := AffineClosure.positive t419 l419
def l420 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t421 := AffineClosure.positive t420 l420
def l421 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t422 := AffineClosure.positive t421 l421
def l422 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t423 := AffineClosure.positive t422 l422
def t424 := AffineClosure.negative t422 l422
def t425 := AffineClosure.negative t421 l421
def l425 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t426 := AffineClosure.positive t425 l425
def t427 := AffineClosure.negative t425 l425
def t428 := AffineClosure.negative t420 l420
def t429 := AffineClosure.negative t419 l419
def l429 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t430 := AffineClosure.positive t429 l429
def t431 := AffineClosure.negative t429 l429
def t432 := AffineClosure.negative t418 l418
def l432 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t433 := AffineClosure.positive t432 l432
def l433 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t434 := AffineClosure.positive t433 l433
def t435 := AffineClosure.negative t433 l433
def t436 := AffineClosure.negative t432 l432
def l436 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t437 := AffineClosure.positive t436 l436
def t438 := AffineClosure.negative t436 l436
def l438 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t439 := AffineClosure.positive t438 l438
def t440 := AffineClosure.negative t438 l438
def t441 := AffineClosure.negative t417 l417
def l441 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t442 := AffineClosure.positive t441 l441
def l442 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t443 := AffineClosure.positive t442 l442
def l443 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t444 := AffineClosure.positive t443 l443
def l444 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t445 := AffineClosure.positive t444 l444
def t446 := AffineClosure.negative t444 l444
def t447 := AffineClosure.negative t443 l443
def l447 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t448 := AffineClosure.positive t447 l447
def l448 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t449 := AffineClosure.positive t448 l448
def l449 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t450 := AffineClosure.positive t449 l449
def t451 := AffineClosure.negative t449 l449
def t452 := AffineClosure.negative t448 l448
def t453 := AffineClosure.negative t447 l447
def t454 := AffineClosure.negative t442 l442
def l454 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t455 := AffineClosure.positive t454 l454
def l455 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t456 := AffineClosure.positive t455 l455
def t457 := AffineClosure.negative t455 l455
def t458 := AffineClosure.negative t454 l454
def t459 := AffineClosure.negative t441 l441
def l459 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,-1]
def t460 := AffineClosure.positive t459 l459
def l460 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t461 := AffineClosure.positive t460 l460
def t462 := AffineClosure.negative t460 l460
def l462 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t463 := AffineClosure.positive t462 l462
def t464 := AffineClosure.negative t462 l462
def t465 := AffineClosure.negative t459 l459
def l465 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t466 := AffineClosure.positive t465 l465
def t467 := AffineClosure.negative t465 l465
def t468 := AffineClosure.negative t380 l380
def l468 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t469 := AffineClosure.positive t468 l468
def l469 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t470 := AffineClosure.positive t469 l469
def t471 := AffineClosure.negative t469 l469
def l471 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t472 := AffineClosure.positive t471 l471
def l472 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t473 := AffineClosure.positive t472 l472
def t474 := AffineClosure.negative t472 l472
def t475 := AffineClosure.negative t471 l471
def t476 := AffineClosure.negative t468 l468
def l476 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t477 := AffineClosure.positive t476 l476
def t478 := AffineClosure.negative t476 l476
def l478 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t479 := AffineClosure.positive t478 l478
def t480 := AffineClosure.negative t478 l478
def l480 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t481 := AffineClosure.positive t480 l480
def t482 := AffineClosure.negative t480 l480
end W113Vega13.C00

namespace W113Vega13.C00.N385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x268c2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x34931,0x110101000210,[.raw 2 0x35ddff7 29 0x13702053919380536193519331e2c0128061a04190218081702163219]⟩,⟨2,54950,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x1ac65,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,69790,0x110101210001,[.raw 2 0x35dddfd 29 0x539053705351e341e2f052e01283c230421041d041c0a002d19013302]⟩,⟨2,91075,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,37973,0x1000210100110,[.raw 2 0x1ff77d7 12 0x1340133012f060139020a04]⟩,⟨2,0x1ce5b,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020130020c04]⟩,⟨2,0x21d84,0x1010210100110,[.raw 2 0x1df77d7 12 0x1340133012f020a08013902]⟩,⟨2,6318,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t385.length) := [(5395,0,0),(10358,0,1),(9973,0,2),(10167,0,3),(10578,0,4),(10704,0,5),(10449,0,6),(9689,0,7),(9738,0,8),(9694,0,9),(10060,0,10),(10065,0,11),(9559,0,12),(5385,1,1),(9545,1,2),(10217,1,3),(10690,1,4),(10342,1,5),(10209,1,6),(10883,1,7),(10426,1,8),(9742,1,9),(10086,1,10),(9525,1,11),(10267,1,12),(5275,2,2),(10218,2,3),(9839,2,4),(9995,2,5),(10158,2,6),(9812,2,7),(10125,2,8),(10768,2,9),(10158,2,10),(10703,2,11),(10347,2,12),(5093,3,3),(10133,3,4),(10177,3,5),(10166,3,6),(10184,3,7),(10185,3,8),(10162,3,9),(10244,3,10),(10213,3,11),(10181,3,12),(5285,4,4),(10536,4,5),(10303,4,6),(10165,4,7),(10030,4,8),(9578,4,9),(10102,4,10),(9793,4,11),(9813,4,12),(5350,5,5),(10412,5,6),(9696,5,7),(9782,5,8),(9669,5,9),(10111,5,10),(10094,5,11),(9605,5,12),(5146,6,6),(9850,6,7),(9990,6,8),(10009,6,9),(10153,6,10),(10180,6,11),(9834,6,12),(0x3b93f4,6,34),(37375,6,40),(0x8ea92,6,52),(0x3c61ca,6,55),(5793,7,7),(10960,7,8),(10127,7,9),(10373,7,10),(9576,7,11),(10928,7,12),(5324,8,8),(10315,8,9),(10317,8,10),(9990,8,11),(10743,8,12),(5437,9,9),(10312,9,10),(10715,9,11),(10553,9,12),(5129,10,10),(10233,10,11),(10371,10,12),(5375,11,11),(10098,11,12),(5414,12,12),(0x6556b,12,13),(0x7c97fe,12,35),(20117,12,38),(0x20cb5,12,48),(31131,13,13),(20305,13,25),(30250,13,35),(0x7dac3,13,36),(0x931a8,13,44),(0x18f6f,13,49),(425,14,55),(0x47fe0,16,35),(7414,20,44),(23635,21,40),(0x28cf8,22,48),(79268,22,54),(0x70c80,22,56),(24698,23,40),(0x80aaf,23,55),(0x51435,23,56),(99421,24,44),(3654,24,47),(0x302e3,24,55),(14486,25,40),(49853,25,47),(0x59924,25,56),(56354,26,47),(0xb5535,29,35),(0x6ef98,29,56),(0x37a6a,29,57),(0x2a514,32,52),(0x4907b,34,35),(0x23d52,34,38),(0x52931,34,44),(0xb8789,34,47),(0x18743f,34,56),(0x183a4e,34,57),(118,35,40),(0xc06f7,35,44),(0x7c70f,35,47),(0x15814b,35,52),(0x204599,35,57),(0xcca51,36,46),(0x2c52f,36,54),(0x185aad,36,56),(55975,38,52),(8419,39,46),(64443,40,44),(71316,40,46),(54573,40,51),(26532,40,53),(12871,40,54),(0x1b8c4,40,56),(0x1a1bf,40,57),(0x1dadd,43,47),(0x9676e,44,44),(0x13b28a,44,47),(0xd29fc,44,54),(0xf52a2,45,55),(0x112271,46,51),(0x36109,46,54),(0x115485,46,57),(0xa111e,47,51),(0x71369,47,57),(0x8babb,49,53),(0xa3a29,49,55),(0x1ccee3,51,51),(0x19d35e,51,56),(0x62ea8,53,55),(0x21c01,54,54),(0x30653,54,57),(0x49c5d,55,55),(0x16e7b8,56,56),(0xe9525,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1006,![2,-12,2,0,-10,7,-19,4,19,22,10,-28,-40]),(617,![35,-1,-9,0,21,33,16,-40,-29,-25,-8,0,-39]),(657,![8,40,-33,0,24,8,-1,40,14,-32,-1,-38,4])]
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
theorem conclusion : AffineWireTree.Solves t385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N385

namespace W113Vega13.C00.N386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x13ec8204,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020130020c04]⟩,⟨2,0x8c18e51,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,0xa7b3d97,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201360209020606]⟩,⟨2,0x5858d28,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x5e9ff36,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,0x84c1511,0x1010010200110,[.raw 2 0x1df7fd7 8 0x139020130020004]⟩,⟨2,0xb5daa5,0x1000110101210,[.raw 2 0x1fd7777 10 0x1340133012c06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t386.length) := [(0x1da42,0,0),(0x3b32c,0,1),(0x3b369,0,2),(0x3b43e,0,3),(0x3b3b9,0,4),(0x3b330,0,5),(0x3b544,0,6),(0x3b3f0,0,7),(0x3b414,0,8),(0x3b487,0,9),(0x3b413,0,10),(0x3b544,0,11),(0x3b2df,0,12),(0x1d6ea,1,1),(0x3b7db,1,2),(0x3b3f6,1,3),(0x3b5f7,1,4),(0x3b4f0,1,5),(0x3adea,1,6),(0x3b506,1,7),(0x3ba4c,1,8),(0x3afc1,1,9),(0x3b2c7,1,10),(0x3b068,1,11),(0x3aefd,1,12),(0x1d9b4,2,2),(0x3b3c6,2,3),(0x3b44c,2,4),(0x3b488,2,5),(0x3b620,2,6),(0x3b18e,2,7),(0x3afdf,2,8),(0x3b6b7,2,9),(0x3b226,2,10),(0x3b4cb,2,11),(0x3b691,2,12),(0x1d9ec,3,3),(0x3b43a,3,4),(0x3b3ce,3,5),(0x3b3eb,3,6),(0x3b3d8,3,7),(0x3b3d7,3,8),(0x3b3eb,3,9),(0x3b3c3,3,10),(0x3b3e2,3,11),(0x3b3db,3,12),(0x62c5d8b,3,24),(0x3dce93ef,3,45),(0x2335d1ad,3,50),(0x1d7be,4,4),(0x3b435,4,5),(0x3b677,4,6),(0x3b543,4,7),(0x3aed1,4,8),(0x3b5c8,4,9),(0x3b644,4,10),(0x3b5ed,4,11),(0x3b6ca,4,12),(0x1da20,5,5),(0x3b46b,5,6),(0x3b321,5,7),(0x3b2c6,5,8),(0x3b417,5,9),(0x3b353,5,10),(0x3b3fa,5,11),(0x3b46c,5,12),(0x1d758,6,6),(0x3b57a,6,7),(0x3b911,6,8),(0x3aad7,6,9),(0x3b693,6,10),(0x3b108,6,11),(0x3b23f,6,12),(0x1d937,7,7),(0x3b7bf,7,8),(0x3b70f,7,9),(0x3b077,7,10),(0x3b4a0,7,11),(0x3b245,7,12),(0x18c471a6,7,29),(0x1d856,8,8),(0x3baa4,8,9),(0x3b520,8,10),(0x3b4e3,8,11),(0x3b6f4,8,12),(0x1d500,9,9),(0x3b885,9,10),(0x3aeca,9,11),(0x3b2b6,9,12),(0x4150267,9,49),(0x1d7df,10,10),(0x3b6ad,10,11),(0x3b156,10,12),(0x1d970,11,11),(0x3b3a9,11,12),(0x1d7b7,12,12),(0x735d635,13,29),(0xb610f6d,13,34),(0x20058e8a,13,35),(0x208b25a0,13,36),(0x1bf5ef6b,13,44),(0x1bf304ff,13,47),(0xabac93,14,57),(0x1d8bbb77,18,48),(0x7186712,20,48),(0x625d48e,20,49),(0x14645dc,21,40),(0x56eda7,22,40),(0x1a3e091f,22,48),(0x14731f17,22,57),(0x15938303,23,48),(0x9927ef8,23,57),(0x32fa538,24,35),(0x12062e8,24,49),(0x14d22c9f,24,57),(0x207bb97f,25,36),(0x6138ac,25,39),(0x17d2a70,25,40),(0x2a836d41,25,52),(0x5ac778,25,55),(0xc570cb1,25,56),(0x6ac4d00,28,48),(0x55c77c5,28,55),(0x31787,29,43),(0x1a7cdab0,29,48),(0x42fe5cf,29,51),(0xdf7f53,29,52),(0xeeb900,29,54),(0x949bba,29,56),(0x1b891062,29,57),(0x1993650b,30,55),(0xd6b7e07,31,57),(0xb7c73,35,39),(0x2dad597,35,40),(0x51a468d8,35,47),(0x13e34d1f,36,48),(0x6dc87e7,37,55),(0xc4f5e3,38,52),(0x13dc2cf,38,55),(0xf44936,39,46),(0x1edf863,39,54),(0xcc11e1,39,56),(0x48353,40,51),(0xa94c49,40,53),(0x44d5009,40,54),(0x13cf26b,40,55),(0x1561ff1,40,56),(0x44d454,41,55),(0x20dbc4f,42,49),(0x15255921,44,44),(0x88b7d288,44,48),(0x417007ad,44,57),(0x28826f6d,45,48),(0xaf1e2e0,45,57),(0x125ce2bd,46,51),(0x664fb452,46,52),(0xbbb1706,47,47),(0x28e4cbb1,47,48),(0x1637c7e8,47,57),(0x60e2e1,51,54),(0x721abcaf,51,56),(0x88908572,51,57),(0x2a352c26,52,53),(0x29300b69,52,54),(0x6e23f324,52,56),(0x2be958bc,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5ba96,![12,20,-12,0,13,5,15,-37,-24,-17,-4,20,40]),(0x2c3915,![4,-4,2,0,29,-2,-19,-4,17,-40,7,-17,-2]),(0x712df,![24,40,-7,0,-20,-16,-3,38,-16,-16,19,-15,9]),(0x32571,![11,5,-3,0,21,9,22,-26,-16,-40,-10,5,27]),(0x1b0eac,![4,-40,18,0,13,6,-34,-4,30,-38,3,-9,-14]),(0xdd825,![33,-25,-40,0,-1,-17,24,13,18,-3,22,23,-4]),(0x528ee,![7,14,5,0,-26,0,-14,33,-18,-28,40,-15,25]),(0xe7732,![8,-5,7,0,18,6,0,-40,-34,-20,3,24,24]),(0x488ac,![8,4,1,0,19,4,28,-40,-24,-22,-1,-2,37])]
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
theorem conclusion : AffineWireTree.Solves t386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N386

namespace W113Vega13.C00.N388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1c4126c5d93aab7065e4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x630d2706ec41600d7ec,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x1390219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0xd567edff0b9a6d64616,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0xbc4bd1e8031a5f2fbe0,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201350134012c06]⟩,⟨2,0xa93de6fe89afa506d0,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013801360134020908]⟩,⟨2,0x2dbf72533d45d6bc0d2,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x42a7d9825d1dd7bdbd0,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,0x25841c205a77b81007a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013802]⟩,⟨2,0x922ebc27b036ba4fa92,0x110010001211,[.raw 2 0x35f7f75 23 0x136020a38053705350a2f021b02190218021502111413]⟩,⟨2,0x60c2cd149a6208b4de8,0x110010001121,[.raw 2 0x35f7f5d 19 0x136020a3805370533052f041d041902100f0f]⟩,⟨2,0x272dbe51179c461ab9a,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12f02013801360134022302090a]⟩,⟨2,0x19323e35116424b90e8,0x110210000111,[.raw 2 0x35f7fd5 23 0xf360f340a33142f0a2d0a22041d041b020d1e13013802]⟩,⟨2,0x271f1e1c226f86a170,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13802013602]⟩,⟨2,0x1f9443b80d4fbb91a6,0x1001101110200,[.raw 2 0x1f5d5ff 23 0xa38053705350a2f021b02190218021502111413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t388.length) := [(0xbfc988e63550f52c910,3,38),(0x5b0acd94f1720aa5740,3,40),(0x22ba6cc8db167c812ba,6,40),(0x2592bfc8742ae467a20,13,13),(0x99d7f4655f095672aa8,13,14),(0x683241e866c233645ac,13,25),(0x3f43530e094fcc9e5af8,13,44),(0x8f46f3ccdbe5b357b64,13,56),(0x1b9e1869053945e3378,14,14),(0x4472bfef23a2383b3940,14,35),(0x63aa27b293727d4b972,16,53),(0x3d515833f992ec29df4,18,18),(0x2b3c42ec09532946b538,18,35),(0x15490b000b8d956eed52,18,47),(0x14efb9bc7ae78f0e70ce,18,54),(0xe4411f17c91557b11e2,19,55),(0xf5160f3ef8bfa3fbd28,20,35),(0x11acd8750befd08cc58,21,29),(0x17b9b9e7e5774e94e2,21,40),(0x14f1b13b38048eeb2982,21,52),(0x145a9268671a5b44d59a,21,54),(0x8c17667dbc94539e24c,22,34),(0xa5da25b17ea8e7e348,22,38),(0x994b5c81efef4e68ae2,22,43),(0x29436771c03eda579d0,22,45),(0x947c96a08b261ddceee,22,54),(0x8b1a153d19d3c9feed0,23,25),(0x1747437605e51f2bb87c,23,52),(0xcdea5d596b09b97e0ac,23,57),(0x22ee5e33be1bb5be1400,24,35),(0x10063c19f38f2bffa504,24,46),(0xbc4d415a1cdb49b93c0,24,51),(0xda3455ee43d26b4e8c,25,31),(0xe26cbec8570cf7798e,25,38),(0x2c1b767d9e9a032a9c,25,40),(0x193c49891dccb33d2992,25,46),(0x13194850bfe7c36c9a1e,25,53),(0xcd7d6ae3221775403c4,26,35),(0x2014220b2810c23ca300,26,57),(0x105a1b4fdae138fbacd8,27,29),(0x16d976c4f68b480f672a,27,46),(0x1c5937be4ce80d0b42dc,27,55),(0xa4d8271664f49724e4a,27,57),(0x16b507b22c5378ad19d4,28,29),(0x3bf64599dc8409d0d38,29,29),(0x270076200bef5b925e,29,42),(0x157e1a0a6113580a0648,29,46),(0x44639da1ad09ae1e59a0,29,48),(0x101398e40f38aee9f8c2,29,50),(0x120a3b4575b39415023e,30,57),(0x637e240c0a6a09c47b8,31,31),(0x698d7770f686cd54144,32,33),(0x37d90e5ccd1999ebfcc0,32,44),(0x625bff26a1a7ceb9b800,33,35),(0x1b6d765602ed04a1f2b8,33,47),(0x3a5709f8af231170c52,33,53),(0x3357746c8613cfbea012,33,54),(0x3af18201bbb8f01a6e8,33,55),(0x6b215f5988a7621c8fe,35,38),(0x8fa0cec173754724978,35,40),(0x75991678f207615cb90,35,41),(0x5237ba228af5b446d02,35,42),(0x297fb09f5a8cd0f05d1,38,49),(0x40be92d1a5d25967e0f,38,56),(0x83e1c0bcd31a7e0ff1f,38,57),(0x2b89d290aa9a7e44fcb,39,51),(0x50c43f65a151a511033,39,53),(0x6fa3764a53062f0cd3,39,55),(0xa811832afe32b4829e,40,49),(0x44b84eb5d9ec5fb28c3,40,53),(0x59985cbe66a437ab190,40,54),(0x51daf9d20ba770b0335,40,57),(0x21ae500d077751bfe62,41,46),(0xa6ca59ecdb7d35c62,41,53),(0x150e266066589b65a9b,41,57),(0x1f82a62ab79af0cf68d,42,51),(0xa5b9596118410aee124,48,50),(0x458232a61a3b1752826e,50,51)]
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
theorem conclusion : AffineWireTree.Solves t388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N388

namespace W113Vega13.C00.N390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x311190a49565186b988,0x110101000210,[.raw 2 0x35ddff7 23 0x13702053a05360535052d052c0a230419041802120f13]⟩,⟨2,0x235ca08fffa1db22c22,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013902]⟩,⟨2,0x82064852f6dab43d64,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x73b0e1546091eaed94,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x19c7e982908fbc196c,0x1001010111201,[.raw 2 0x1f7757d 23 0x53a05360535052d052c0a230419041802120f13013702]⟩,⟨2,0x7f53f51533d2d35304,0x1001010201110,[.raw 2 0x1f77f57 16 0x13302013901380134012f012d02230c]⟩,⟨2,0xdb644812c1010c6612,0x110101010021,[.raw 2 0x35dddfd 10 0x1390134012c06013302]⟩,⟨2,0x10828b148f3bb36be94,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,0x12a56761cd10acfe6f4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013802]⟩,⟨2,0x7bdee695a5408f84f2,0x1000110101120,[.raw 2 0x1fd775f 10 0x1340133012c06013902]⟩,⟨2,0xe7b9f0963032d580a,0x1001101110200,[.raw 2 0x1f5d5ff 23 0xa38053705350a2f021b02190218021502111413013602]⟩,⟨2,0x2c59780d4df2d80a5e,0x1001201111000,[.raw 2 0x1f7d57f 23 0x138020f360f340a33142f0a2d0a22041d041b020d1e13]⟩,⟨2,0xa9d8b94392a1deba26,0x111011000211,[.raw 2 0x3575ff5 10 0x1350134013306012c02]⟩,⟨2,0x2925b37de19f509cf8,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13a0134012f022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t390.length) := [(0x6cc808409e82a51146,6,39),(0x82b71d4ce0dc580cb48,12,13),(0x46b90b10275ae70530,13,18),(0x50453fa7e10baa05d0c,13,35),(0x3f1f0c6355fcb8633ca,13,49),(0x6c22d7d150666be4656,13,54),(0x25afa3727475a3992f0,13,56),(0x3b023ce7f16598b698,14,34),(0xb79ce206c64345e4a2,14,49),(0x43a06fae9fe726a583e,14,54),(0x430fa1fa39eaabdb434,14,55),(0x14fec205d08770f1c04,15,54),(0x110e0c7393a94f8d67a8,16,35),(0x39b652c9758553e1dc,16,53),(0x51a3f602fb2362c75c8,17,47),(0x3c7e41712ecfaa8398,18,40),(0x4073c7c66967563f8e,18,43),(0x5c475ffabb6a4bacaf2,18,54),(0x1ddb6add55d515c86c8,18,55),(0x6df3c4a7b1db7b4aea8,18,57),(0x46252f39b8a46717a8c,19,35),(0x1b01321cd8a13cccaa8,20,35),(0x89b4d5b170acc3935c,21,51),(0x19d42e60ef3ea06473a,21,55),(0xadca83799277079318,22,51),(0x65306ec167f07310,23,39),(0x4ca407c0fdb426495e,23,40),(0x138e50ec8954ec6ae9c,23,47),(0x793271c2d3b8808204,23,52),(0x5a6c1bad808e524aed4,23,54),(0x40b79eea1fdcdbdd47e,23,55),(0x1a9888d0101b0902766,24,51),(0x12a91d87d54e916d2ac,24,52),(0x263faf5b99fa98608cc,25,35),(0x209e4de50c25c3d9dc,25,40),(0x2e5610748322ff27228,25,52),(0x645ab19e99f2068955c,26,47),(0x324bcd6eb4418c433fa,26,54),(0x21fb1cfcfed8672c04,29,35),(0x2024c79e787a9ac26e,31,40),(0x31283c6fae1ef1d7820,31,47),(0x6638b72ca271e366614,32,52),(0xa0ad6c78c4d66a74c,33,47),(0x2cbc66f22a386f988d2,33,54),(0x13205915b73cb09a950c,34,53),(0x7e9e4265bebad7db68,35,44),(0x12b088eae209abdf9666,35,49),(0x864a319b4fb9907d730,35,56),(0xa10b0a9ef16a763618c,35,58),(0x5cc8b271099efcbde0,36,38),(0x26e2ad7327e12280a7,38,44),(0x629705b3e50921d7e7,38,47),(0xb67c5399f571f621ab,38,56),(0xcc4c4de7b4e01897e4,39,45),(0x1793bf17d15f9eeb0e,39,51),(0x990c7037775c106221,40,47),(0x15e528d3cb4c29eed3,40,50),(0x6dd9af7185b8766a6e,40,51),(0x75c54c30f9383d2c48,40,53),(0x94570ca00e0e3bbbcc,40,58),(0x72ee3ea27864e04a4a2,43,44),(0x9258a591955b0bb7f48,43,45),(0x7c7cb25294bd5e5bd7,43,56),(0x6f49153d435e7613641,44,44),(0x8595b6ba9c08388a07,44,47),(0xba5df1d0444349afcb6,44,54),(0x2e5119f6215c78f9814,45,45),(0xc789b76856bd983291a,45,46),(0x1145570f73f1b1413dfd,45,51),(0xcc8d6cfe2eac32ba72a,45,52),(0x3abdfd25b8f5bd37f05,46,52),(0x16135d0357cc5180b39,48,48),(0xb3cbaa2dea538049497,48,56),(0x3cd9e3beb80bbf6f838,49,49),(0xc5452852929f6ae4125,49,55),(0x117348237d8209801f08,51,51),(0x3468a0e35391d2633fc,52,53),(0xe31555110bca122cae1,55,56)]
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
theorem conclusion : AffineWireTree.Solves t390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N390

namespace W113Vega13.C00.N391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9407380cc04126f30cc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x2a72b29df8e8fdc94330,0x110101010021,[.raw 2 0x35dddfd 10 0x1390134012c06013302]⟩,⟨2,0x3bb85ddfabbba9c4012,0x1000200110100,[.raw 2 0x1fff5df 14 0x12f020139013801340133012d0a]⟩,⟨2,0x4344792220ea7edb75c,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12f02013901380136020708]⟩,⟨2,0x19fd4da637171c01b7e,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013902]⟩,⟨2,0x12d4f0600216f692c38a,0x1200110101100,[.raw 2 0x1fd775f 12 0x13a0133012d020c08013902]⟩,⟨2,0x1919fe5131b853f49498,0x210010001111,[.raw 2 0x3df7f55 10 0x13602013a020c020906]⟩,⟨2,0x109ea508382e60faa730,0x110010001211,[.raw 2 0x35f7f75 23 0x136020a38053705350a2f021b02190218021502111413]⟩,⟨2,0x2964b7d4a4189d11f3e,0x110010001121,[.raw 2 0x35f7f5d 19 0x136020a3805370533052f041d041902100f0f]⟩,⟨2,0x18f2205010cf4c30af28,0x1000100210100,[.raw 2 0x1fdfddf 16 0x12f020139013801340133012d02230c]⟩,⟨2,0xf3d9b50ae04d77779c4,0x200101110000,[.raw 2 0x3fdd5ff 12 0x13a0201390133012d020c08]⟩,⟨2,0x8cdde2ea8e73005c960,0x100101211000,[.raw 2 0x37ddd7f 21 0x13a0138013606052f0a22021b04160215020d0f0d]⟩,⟨2,0xa0c34d83126d6fad2ae,0x1001010201110,[.raw 2 0x1f77f57 31 0x13302193a19390a370f362834372f0a2e0228322306210c1c061528005a1b]⟩,⟨2,0x6d0b94c7b27f79ecd58,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330201390134012c06]⟩,⟨2,0x31cabd338794795aac8,0x1011010201110,[.raw 2 0x1d77f57 10 0x133020a04013a020004]⟩,⟨2,0x33cc6d6817fbb4cf592,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a01380136020a08013202]⟩,⟨2,0xc2a2bd9ed36775adf8,0x111001021011,[.raw 2 0x357df75 12 0x1390138013606012f020704]⟩,⟨2,0x1fc5223a4c40771a370,0x200110101100,[.raw 2 0x3fd775f 12 0x13a0133012d060139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t391.length) := [(0xe5e0807bb1dc6b60c04,0,40),(0x1d1646a8acc1c88844e8,3,38),(0x2273dae8a591bdd23a68,13,14),(0x13f06e7d830433b7b3a8,13,18),(0x6656bd89413a69d2404,13,25),(0x269d6993c739ca1372c0,13,31),(0x591327b192eb2fd1b63e,13,44),(0x4f5481ad9aedb62fc08,13,54),(0x2b64ef700d2c8cd1d016,14,44),(0xb3c78bee9f5d0d0e632,14,49),(0x3531b634c98d75df9da,14,54),(0x1dda513a1f72f55fa68,15,54),(0xafbd90289739140ee60,16,35),(0xfa7e482cd6ff14f5c0c,16,53),(0x11546358aba697cf0278,16,54),(0x2a3426b68ca97ee9a4ae,17,49),(0x1db7943a4abebae8230a,17,58),(0x281d766a2832ac8d3d80,18,35),(0x13ab8268a3514d4cc354,18,58),(0x19c34c326c4e1ff24de4,19,47),(0x2b087d4906774cb13e10,19,58),(0x9708c5ca16242f1518c,20,45),(0x3ea13ae7411629e1820a,20,58),(0x372a1e826721b6cb408a,21,51),(0x115e6286b840f1dcbc,21,54),(0xbea8a01e160779b7428,22,22),(0x5839c858df50a0b487a,22,39),(0x278d192fe2ed646d223e,22,47),(0x9e5463d16e2ecbd5b2a,22,51),(0x2e08b00e36140463838,23,24),(0x22d947e6830ea5e49ec,23,25),(0x3448633c4df6f9da686c,23,46),(0x2f6715405b53042dde32,23,54),(0x1e301d634fb162112e0c,23,58),(0x7bcd2d26f43a9c0f204,24,25),(0x19fb66dfb0cc98f8e7a8,24,46),(0x12917f9f0ae154af0c32,24,52),(0x1cda86a60723f72aee78,24,58),(0x921c9976cc7ae6c6880,25,25),(0x7cb46014c88f59141624,25,52),(0x152635a04376f50da53c,26,47),(0x133f6c38b21142e9c4d6,27,46),(0x210b85f6631f9214b0b4,27,52),(0x192201fa3ca200e5941a,27,55),(0xbc528a04f8bf22c976,28,40),(0xa25ad8a0dbeaa114576,28,47),(0x4309ca99f32f76c504,28,56),(0x377326e78484d3b7e16c,29,29),(0x1768ac7ac2004a6be1e,29,46),(0x31efc4ecd70fdc948c2,29,58),(0x38f218afd0cd4113f40c,30,45),(0x4f48a604a376b438200,31,31),(0x2a18aebf1246fd0d26c,31,49),(0x19f4ead4bc52eec8a0de,31,52),(0x79ffd30f9396ea3e550a,32,47),(0xf900d05796b9277f4ce,33,49),(0x1d7c95c64d38c271dd68,33,54),(0x4a08fe4d7c5c795d0cc8,33,58),(0xfbc326803a5ab8a222,35,40),(0xa2e9df9312b709ada07,38,52),(0xdd0299137d820304733,38,56),(0x69e77b816a2c18e581,39,47),(0xb24bddacbbd6bacf78,39,51),(0x1c5bfdb742ba20b63c9,39,53),(0x59352223c570dd47ad0,39,55),(0x440311a26feda7780d7,39,58),(0x14300c90f7bfdb46abd,40,53),(0x56e03d4ba20ae2ec181,40,54),(0x489772004c1280806ac,40,57),(0x1090f52c895c0cfe605,41,47),(0x11484c77f1efbb15571,42,46),(0x1e8c6f8ea7ea4d4b27,42,58),(0x1f77e3c0976bb1bf1e3c,45,46),(0x124d15ecb9a45c3678256,46,52)]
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
theorem conclusion : AffineWireTree.Solves t391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N391

namespace W113Vega13.C00.N394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6a9be3eca101001e9a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0xc48f678307c48db9ee,0x110101001120,[.raw 2 0x35ddf5f 19 0x1310205380a370533052f041d041902100f0f]⟩,⟨2,0x858b03ded7c928f80e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0xacf4adb5803848bb84,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013902]⟩,⟨2,0x29a9976e285ac79ba0,0x1000110101120,[.raw 2 0x1fd775f 10 0x1340133012c06013902]⟩,⟨2,0xafafc84e12ff5bfb2,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201350134012c06]⟩,⟨2,0xa723e146655f00011a,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330201390134012c06]⟩,⟨2,0x2dddce06ee03b30f98,0x110101010021,[.raw 2 0x35dddfd 10 0x1390134012c06013302]⟩,⟨2,0x5ebdaa26994a91020a,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,0x20c2bae8126bbe8918,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0x326a013e50bb8c3e0c,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020130020c04]⟩,⟨2,0x436881993274277d84,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04013802]⟩,⟨2,0x2f548bda143a65cbaa,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04013002]⟩,⟨2,0x4b9fa5fd34c4109104,0x111011000211,[.raw 2 0x3575ff5 10 0x1350134013306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t394.length) := [(0x967296b043cc0cb56,0,40),(0x61dde8af6538dc671e,3,38),(0x6208ec2862420203b8,6,16),(0x8dec85a5a71081fbcb4,6,34),(0x8dc2e497dffdc378d8e,6,52),(0x60df1242d0d4314ae78,12,13),(0x57dcbd1811901324bbc,12,35),(0x1bbf869c4e6d62d4c8,12,56),(0xb4ba50c478ec2ac7f6,12,57),(0x367aa18a487fc6f260,13,18),(0x436de24bb6fabfa37a0,13,35),(0x912909aaa4f74e3792,13,49),(0x59040c69a50f40f6dc,13,56),(0x284a7a2d692601ad20,14,49),(0x1a13be44c47904022e8,14,56),(0x171e175a4db1ec74274,16,35),(0x140f10dfa397f8b4ae,16,47),(0x30287b37c5d2fb61b8,16,56),(0x2b80cb24d69bffa3da0,18,35),(0x79ae5c2442f495788,18,40),(0x34c1adc36b8f000548,18,43),(0x2aebaedb5d9631e892,18,47),(0x1d252580c27e5c5174,18,48),(0x225eb74603e5d1f3aa0,18,49),(0x89c92df3140c317632,18,57),(0x2d46d6308bd4b4f55c,19,56),(0x2c30ac52d6425677518,20,35),(0x51e6d3442e0d5c56bc,22,48),(0x3199b1450137b36808,22,56),(0xc2dc75fb26bb4d606,23,39),(0x13f557a520e29799e2,23,40),(0x1d0ca098935668efa9c,23,56),(0x20f5b5316b9bdc8df0,25,35),(0xdd70e6c39f59c52e1a,25,56),(0x409c7eb4f3d8d45fdb4,26,47),(0x3e432562682eeeb62e,27,52),(0xb3225d18ae38bc54d0,29,48),(0x42b869f10832f9645c,29,49),(0x2857bfcd3c895bd786,30,47),(0x13a36c43d1b9702d70,31,56),(0x2201827a4d5223541f4,32,47),(0xddc4eec1cef9c8956c,32,52),(0x17fc006a7a87420aab0,33,49),(0x2c47812707c3ac7e05c,34,48),(0x692af1575dd3e713d1c,34,53),(0x382482db70912f7e40,35,39),(0x8ee2272fa6be2bece98,35,51),(0x7a363c4086faf9afb42,35,55),(0x12b51498b7a0be14ec0,36,45),(0x5089270f2f415d22e6,38,44),(0x4be4e4df4af89e14b,38,49),(0x3908a205137e275a27,38,52),(0x4a081b72cc26b5892f,39,45),(0x2ecd434f9b3b2d16ca,39,46),(0x1900a8e406f5cf2bb7,39,47),(0x198752171ee380849e,39,49),(0xe9796f177b053e9df,39,50),(0x75fa041a5916891225,39,51),(0x29554c4252e12206d2,40,44),(0x292ad92597a9d0fc35,40,49),(0x2add0db801da264919,40,50),(0x3b3fef7e9d1c7e8932,40,53),(0x153ad7f31f8ee78c81,41,49),(0x656b8fd2278807a54d,43,44),(0x12a3ef0fab1fd8574ba,43,45),(0x1c3afe43e47474e0397,43,47),(0x434fa13aba6c754fe6a,44,44),(0xc5c218a7beac950eb11,44,54),(0x3059008e85788ed536e,45,46),(0x49f38154d81038b95df,45,51),(0x31cedbf35eb218319e5,45,52),(0x4d0fb958609f45e0e58,45,55),(0x32fcf898deaaa03498c,46,52),(0x174e5ba7fa5991d8263,52,53),(0x2b3b342a1d7b1cdf6d7,52,56),(0x7c32c71830a6862f094,54,54),(0x3d77171122f8c08adff,55,55),(0x3453f0ccd991c35455,57,57)]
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
theorem conclusion : AffineWireTree.Solves t394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N394

namespace W113Vega13.C00.N395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5083312ab5f49509a9c46e,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201350134012c06]⟩,⟨2,0x1569cc5f905ee66857660e,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013701340131020908]⟩,⟨2,0x140e07e66ff5cd8c5055094,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xb8b9c2c4d826bad72aa16c,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x1390219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0x66c3cbcf6a3524a8658b5a,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,0x5297a850ce9b8ee3d7cda4,0x110101020110,[.raw 2 0x35ddfd7 21 0x5380a31052f0220021d02190218020d0a11013702]⟩,⟨2,0x66cc6b14d0bdf63bc0cbd2,0x110101001120,[.raw 2 0x35ddf5f 19 0x1310205380a370533052f041d041902100f0f]⟩,⟨2,0xb09d89e8a91c2a2ecf7874,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12f02013701340131022302090a]⟩,⟨2,0x166a1e2be0137e54e68eea,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013802]⟩,⟨2,0x1ae0a73983c789865d56ce,0x1001010121001,[.raw 2 0x1f7777d 21 0x1370205380a31052f0220021d02190218020d0a11]⟩,⟨2,0x6d5128136272ffcbe55048,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04013002]⟩,⟨2,0x2805dba9e0ac714d5d1a98,0x110010000211,[.raw 2 0x35f7ff5 10 0x13802012c0209020606]⟩,⟨2,0x4d20bd7f87982f39683a0c,0x210010000111,[.raw 2 0x3df7fd5 8 0x138020130020c04]⟩,⟨2,0x79169736c2587f6edeec5a,0x1001010110021,[.raw 2 0x1f775fd 19 0x5380a370533052f041d041902100f0f013102]⟩,⟨2,0x2b3f2ae5a72512278ea00,0x111001210011,[.raw 2 0x357ddf5 29 0x19350129039a231420141e5c1d0a1c141a14161413140d029817013902]⟩,⟨2,0x15bfefe9950b30d5a4557e,0x111011200011,[.raw 2 0x3575ff5 10 0x1340223020906012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t395.length) := [(0x3d7323c8a8bdd5c3c20988,3,40),(0x101417a8edd8bddaf44fe9c,6,40),(0xf78b40062e50b8a8c25020,13,14),(0x27d49484057ab3b3fd41d8,13,18),(0xd70293470dc1f026a9cb4,13,21),(0x49478a91ac31c800a7cef4,13,25),(0x908caf5d0f159d54d66dd0,13,35),(0x1e7e96a28c197b7a5c2274a,13,44),(0xc788907cf8a077f476eb8,14,16),(0x1e08b009eb37cd5e45c930,14,25),(0x179dea4de14bfb0f5b37354,14,54),(0xea5603d30dd50181130808,15,35),(0x47d80fa023c4b6e4432b16,15,44),(0x11a6a5fdf4e7b65784cdc9c,15,54),(0x1e9f882832615f7d16f268,16,49),(0x18197a6733d7d1ca2ee176,16,53),(0x4e70464866b41035c74a4a,16,54),(0x1de302e6b48adfa231c274,17,18),(0x96386993ecc91b5efb3f64,17,44),(0x1a646b4f949e94b192a524,18,32),(0xdefd23144b4c0da44924,18,38),(0x80ed02a399b5c05ba61c0e,18,43),(0x6e7084442cf9b947fb756a,18,44),(0x5ab1e9b90d23f6f99cd33c,18,54),(0x239877ae01f2c79af322f34,19,35),(0xce51ea681ae8bf2e20107a,19,53),(0x1a4186c5e98761b843962f0,20,35),(0x14aefabddd7e080f648abe4,21,52),(0x4966972a8a3171b62bc708,22,26),(0x13391ea6f54b5574426366,22,38),(0xcba489e45d10ef71228230,22,43),(0x21357d555a48525ee8e03c,22,51),(0xffa627849c8c7e4206d1a,22,54),(0xf8c80f4c54cdfe05935c54,23,56),(0x3554d42b9e9e4c559c5cd0,24,28),(0xa11317587b68bc6e10c4ca,24,48),(0x4f7b06ea422a49cba6c72,25,39),(0x285afc776481776b6cc9a,25,41),(0x3e30a0b236e5e19e949dec,25,47),(0x256c27e7da5a18d39627828,26,35),(0x77a6a3fec116b408dcab54,26,56),(0xdddc2df7ed7c8bab363964,27,29),(0x1bdd952259019d0bb290130,27,46),(0x1509e21113cdd4809960130,28,29),(0x21e64fa53cdb6ee56e0cf8,29,29),(0xb161315a0743827c278da4,29,32),(0x205f55479bae14e2002116,29,39),(0xe528c6bf3a03c90ea48090,29,46),(0x2d9591c54c8f7af42a42614,29,48),(0xd9eb7af3fbd32b70240604,30,57),(0xf80625fba7d95f65e7d8ce,31,56),(0x27f49664631346cd636af4,32,33),(0x44bac081dbf1a7b44e0afa,32,44),(0x25c497a16814d21d069e6d4,33,35),(0x257c981a7f55c80d27db1b6,33,49),(0xa139a35ab8748a5715e946,35,38),(0x404d0f8717e5823d91a5f6,35,40),(0x78629ed3bb9ec6f88fa946,35,41),(0x1b840f74afced996470a10,38,47),(0x97298cd3bf8618efc356d,38,49),(0x5b3f1ac9fc6275a1168628,38,57),(0x31fb1417588627f98ba201,39,49),(0x5e03324192a65d2ef4eb44,39,51),(0x4a0ed0d7245c610873e629,39,53),(0xc10a3620c1e8b4d3117fb,39,56),(0x41c4f1a7150157824c893b,39,57),(0xb456480a91171315adb4,40,40),(0x3055d9afa859f0de53e45,40,46),(0x3a8f1ebef3254f6413048e,40,54),(0x47ad62533f8cd03dcd9ea,40,55),(0x2c2e7a44583149cdc2dfad,40,57),(0x6bb02262686c118f8e5e7,41,47),(0x13150b6ecac7ca8b0c53f7,41,53),(0x19bebe899537590bf8e98a,42,49),(0x23354e7dd9c7af7c020665,42,51),(0xd5bcd6a45ac34e2d20132,42,56)]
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
theorem conclusion : AffineWireTree.Solves t395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N395

namespace W113Vega13.C00.N401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x241e355245630a83a35390,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13902053c053705340a240a230420021d021c02120f13]⟩,⟨2,0xc878d58e7454ddb695eae,0x1001010100210,[.raw 2 0x1f777f7 12 0x13902013801360135022408]⟩,⟨2,0x117ee08278da5b8449127e,0x100100111200,[.raw 2 0x37df57f 14 0x12b02013c01390138013501340a]⟩,⟨2,0x1edb40e1a2164e666b727a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9f131fc70e758dfa56216,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d0219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0x37bd90fe53ec533ddd5d6,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013801360134020908]⟩,⟨2,0x6a8307a7bdb9824ab66e4,0x110010001211,[.raw 2 0x35f7f75 32 0x13602053d0539019b386935323101c82f0227281b281912181215121102ac19]⟩,⟨2,0x7c7b25002b7c2ef6fe08,0x1011011000211,[.raw 2 0x1d75ff5 14 0x13c01390138013501340a012b02]⟩,⟨2,0x90e43104e37de5a8f487c,0x110010001121,[.raw 2 0x35f7f5d 19 0x1360205390a380531052f041d041902100f0f]⟩,⟨2,0x200d6304c361f3558158,0x1010010001121,[.raw 2 0x1df7f5d 27 0x13c0219390a340f3123300a2f0f2b0a230e1d0a190410020d3217]⟩,⟨2,0x3063c2ef09ba4d7b302aa,0x1010010200111,[.raw 2 0x1df7fd5 32 0x1963c19397d3601963402932f0429012802ac230a1d32163215039017013002]⟩,⟨2,0x78019da4e6beb516196e,0x110210000111,[.raw 2 0x35f7fd5 25 0x193a053937361e341932372f1e2d01290c1d0a1b6e15013802]⟩,⟨2,0xb6c1c8ff00d5b3b5c3930,0x110101001120,[.raw 2 0x35ddf5f 19 0x1310205390a370536052f041d041902100f0f]⟩,⟨2,0xfca8d6a678584c01ff96a,0x1001010211001,[.raw 2 0x1f77d7d 27 0x137020a390f343c310530322f052e022a6e2302200e1e121d6917]⟩,⟨2,0x31668ebf3c56d320bf178,0x1001010121001,[.raw 2 0x1f7777d 21 0x137020a3a05350a310a2f0220021d0419020d0f11]⟩,⟨2,0x8c4824d04c8f0524bb46c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0x6aa6218c2c0ba42c1144c,0x1001010110021,[.raw 2 0x1f775fd 19 0x5390a370536052f041d041902100f0f013102]⟩,⟨2,0x437750fb594aafee1e3e0,0x110101020110,[.raw 2 0x35ddfd7 21 0xa3a05350a310a2f0220021d0419020d0f11013702]⟩,⟨2,0x9f131fc70e758dfa56216,0x111001210011,[.raw 2 0x357ddf5 29 0x19350129039a231420141e5c1d0a1c141a14161413140d029817013d02]⟩,⟨2,0x1c2f3ab43802bce352fc,0x111001010211,[.raw 2 0x357ddf5 24 0x3c395a35053301273c232421181d0a1a0c0d019613013d02]⟩,⟨2,0x2f1464d8af747a6752e50,0x101101211000,[.raw 2 0x375dd7f 32 0x1300201963c19397d3601963402932f0429012802ac230a1d32163215039017]⟩,⟨2,0x27e4f3a5450569dc891b2,0x111011200011,[.raw 2 0x3575ff5 10 0x1340223020906012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t401.length) := [(0x1b52cb4d9707ea3fed702,6,42),(0x64cb5ee47cead847fc9e0,13,13),(0x4037f7c6d3964dfa8744,13,14),(0x29b06260b0d0cecfe1ed0,13,17),(0x332a358081ba28bc9d63fc,13,18),(0x542cebecc555bf34c9e88,13,26),(0x1ee4af6fda416deec6722,13,39),(0x28227388a06692c45a0de4,13,59),(0xd5c9c35e81920439f0c4,14,18),(0x6f09efc6a9dea39f8b8bc,14,33),(0x2dcd3352b580c3e4f3f80e,14,54),(0x240a84fad3548693146532,14,60),(0x61101a0d9f30e360f6340,15,18),(0x292d5e18f60ac3397d7038,15,44),(0x29ad2f39a6c305b0796468,15,60),(0x30bab8e38f6484ae96024,17,17),(0x16385f8adb76e9bb818488,17,43),(0xc6d388ecbec5b068921c8,17,44),(0x11241d40d2a15dce484760,17,47),(0x1349814157a9030571ce2,18,38),(0x3f80a7191d60471884bc66,20,57),(0xf8f64a0056f85dedfc10,21,25),(0x611c3f95d2fa856627270,22,25),(0xae21e52be8aac6a24b658,22,54),(0x17bc657d7331ea93b2b78,23,40),(0xf88466222c7979ef7c03c,23,57),(0x52cc15f448e0e5be726c2,24,43),(0x1f7fae062543baa537a32,25,39),(0x2212d03996d3b4d989630,25,40),(0x5a87aec51daa19053458,25,41),(0x18b1e1a424d95be7eab12,25,42),(0xc17083403a384011b7a20,26,57),(0xb761a0afe8d53a2e41920,28,29),(0x147c792b9f8e03ba2d4d8,28,40),(0x184c3fc606a0ef14459538,29,29),(0x250a4f4632d5060c084a88,29,32),(0x4347be00e72c403ffb68c,29,39),(0x116b3d4f7a39da03552d2e,30,47),(0x21a7800c46ca918b75c9f6,30,60),(0xc5b72c697b491845d4398,32,33),(0x12c357adb11f9e95d06616,32,60),(0x31edb21517737b3fc01bfc,33,47),(0x3ecb011b8d5cdfb2fe482a,33,54),(0x25217c7a50552365a7581c,35,38),(0xd7459d177a2445b12be,35,41),(0x140e55e24cbe6932bf8e1,38,48),(0xefe5f6733d93c6a580192,38,49),(0xc221b364c2c993c36d62,38,51),(0x26490e821a4ebe2fb5c6,38,56),(0xce5b6b58581a4c4c47cb8,38,61),(0x5d22f2c211198c5d999e1,39,49),(0x439c6713262d452b18858,39,52),(0x35ed1ea216440205173,39,57),(0x306639b9e087c08a37fea,39,58),(0x38367bcf07237d9e6c345,39,61),(0x1490ba571e01c4a2ccfb,40,40),(0x726ca6e5f414fd8882e29,40,45),(0x7d9ba27fc1c7e420a00ea,40,46),(0x33abfc9b65b2094399b5c,40,52),(0x2b8925bd86e11671a2120,40,53),(0x73464b08fabf2e87f5528,40,61),(0xfe07e59b420a98fd6f53a,41,53),(0xc625e072e9e4bc48eac,41,56),(0xb3b291dd5ffb8b74e2d25,41,57),(0x19297fe9657bbd9f82a39,42,46),(0x9ea446567ac36639ef9d,42,49),(0xbabe06814bdac47d63f6,42,52),(0x253a504f8229babc51604,42,56),(0x346883350955017d8ed37,42,60),(0x1e1cc5fca730f4d1cdc26,42,61)]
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
theorem conclusion : AffineWireTree.Solves t401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N401

namespace W113Vega13.C00.N402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x447ae9155381a1590a4,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13c02013002]⟩,⟨2,0x10ed68e6d22fa78fe20,0x1010010001121,[.raw 2 0x1df7f5d 27 0x13c0219390a340f3123300a2f0f2b0a230e1d0a190410020d3217]⟩,⟨2,0x907edbbde03a7da708,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0xcf62580893a0aee4a96,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,0x661dc10550558f32684,0x112010000111,[.raw 2 0x35f7fd5 10 0x13d0139012d06013802]⟩,⟨2,0x6bf7ee04ed771d98c,0x1001201111000,[.raw 2 0x1f7d57f 25 0x13802193a053937361e341932372f1e2d01290c1d0a1b6e15]⟩,⟨2,0x929c2de1c9f9a3f1e0,0x110010001121,[.raw 2 0x35f7f5d 19 0x1360205390a380531052f041d041902100f0f]⟩,⟨2,0x9a9bbad00f91ac4bb9a,0x110010001211,[.raw 2 0x35f7f75 32 0x136021e390196384b352d3101aa2f0126021f261b1c19081812151211028919]⟩,⟨2,0x6af07c37684c3b90c14,0x100100111200,[.raw 2 0x37df57f 14 0x12b02013c01390138013501340a]⟩,⟨2,0x2840a74d2a81f3b389c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0xbbbc206d0f2a3f947f4,0x110201001110,[.raw 2 0x35fdf57 27 0x13102019639019637193401962f7d2d042901283c1d3217029313]⟩,⟨2,0x8a25e7d9cb1b8e9de54,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013d02]⟩,⟨2,0x5250acac866b6be6920,0x1001010100120,[.raw 2 0x1f777df 12 0x13902013d01380136022408]⟩,⟨2,0xf6c21abbed5ab043df4,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13902053c053705340a240a230420021d021c02120f13]⟩,⟨2,0x7afaf821fb174d5eff2,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013d02]⟩,⟨2,0x6c90423fe33523d0ccc,0x1011011000211,[.raw 2 0x1d75ff5 14 0x13c01390138013501340a012b02]⟩,⟨2,0x9fb863f8d42f19d026a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0xea8577a031092358ee,0x1001210110001,[.raw 2 0x1f775fd 27 0x19639019637193401962f7d2d042901283c1d3217029313013102]⟩,⟨2,0xe6054da0ef09bf3dd0,0x1001010110201,[.raw 2 0x1f775fd 23 0x5390a370f350a320a2f0a2d06190218020f1e13013102]⟩,⟨2,0xb6ebfb5fcbc946d9a4c,0x1001010110021,[.raw 2 0x1f775fd 19 0x5390a370536052f041d041902100f0f013102]⟩,⟨2,0xd8ac125e5151c875114,0x110101011201,[.raw 2 0x35ddd7d 12 0x13801360135022408013902]⟩,⟨2,0x21d44359bf962ce90ba,0x110101010021,[.raw 2 0x35dddfd 8 0x13d022404013302]⟩,⟨2,0xfca2120e0cdf384a86,0x111001020011,[.raw 2 0x357dff5 8 0x13d02012c020704]⟩,⟨2,0x11980d03b1e6f472e42,0x111001010021,[.raw 2 0x357ddfd 8 0x13d020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t402.length) := [(0x325400abbc02fb7bd42c,13,18),(0x122135bd683db80825bc,13,35),(0x37927582bf32708fbc9e,13,61),(0x180eeb8c0bc31e7fd268,14,35),(0xd31120232684612d648,14,54),(0x17859873772e3fab5990,14,59),(0x35b855c6fc0a4ec770e0,14,60),(0x41d66105a01b57f10090,15,54),(0x1171cba68e5a1b1c6cba,15,60),(0x4dd975e71117ef451ae,16,53),(0x3ebae39cbef5c78bc64e,17,47),(0xb63a34ccdef75e50f6a,17,54),(0x1026194b5ed8d9a8172,18,38),(0x110ea1931ccaeeefe280,18,43),(0x2d1e08d1de488243e378,18,54),(0x1443c0b6d86cb1a424da,20,48),(0x16b8fd711faadfad6104,20,54),(0x2b73ca9a44e7d6e38e90,21,52),(0x21efb9452488d52814e,22,54),(0x2097ab5fe1cd81a61fb4,22,55),(0x35e7b0e8191961b4e2fa,22,57),(0x5a276d8b243f1109406,23,40),(0x3c5b2d2cecfacb28fe,24,39),(0x8988ada4334d9bde6b8,24,48),(0x1a3b8c2c1dba73338228,24,51),(0xcb41c6c9d7edd983760,24,55),(0x4ad06f90ee9307ee3e,25,39),(0x2a68bae2e4b3c34b9a6,25,46),(0xbaad12c9fd173a1f03e,25,57),(0x41e76b28214b781d9182,26,47),(0x84676492fd00ac791c,26,54),(0x404ba6961f006485e70,26,60),(0x170b193a26b1a47260ea,27,52),(0x1afdfb813b5dc76630,29,32),(0xe70b7869dd4d05d4882,29,52),(0x108e5ef5ba9ca273d98e,30,47),(0x23d56445fdaba637b728,30,60),(0x5b407770e982dfa7c,31,39),(0xe604b468a3615b63e4,32,40),(0x2ec44a0dc55ba1fd3df8,32,47),(0x14315f4cb3870fbd6f6,33,49),(0x7ae6edb365209d1ff42,34,38),(0x6c12b639d0e8711f290,35,38),(0x3b935c04fc4553aa6b2,35,40),(0x20e4278d38457d90dc6,35,41),(0x3c6e294d9cb637e12b6,38,44),(0x1fbaf07b55703e8d5,38,47),(0x6c5efff518ada2bcb41,38,49),(0x78b5e5b79eaa04fc78d,38,52),(0x3adfc2c880c4146c774,38,56),(0x60041a7357322f55ea6,38,57),(0x4bb55295ea6e7578fc0,39,48),(0x252d39b9f111f6a2479,39,49),(0xa0df73e6913ca6bb68,39,52),(0x4e25f4c03e0d1901157,39,57),(0x26ce5dee42633dfbca1,40,45),(0x4cdc83724d4f2ff12a3,40,46),(0xce0abdac60277e5403,40,47),(0xbfc70a450cd0dcaffb,40,48),(0x77ec539897a5654e762,40,53),(0x47b1d0c214d91240ba5,40,57),(0x14cb3805fcc367b275b,41,47),(0x49c78e05b3d3e21a261,41,57),(0xc828c48f6846b68156,42,47),(0x5ac21eef8bc93436ec,42,57),(0x43976571388e12897d,42,60),(0x804cdd9551466c2a5e1,46,46),(0x28bd3a61e61636da4788,46,52)]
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
theorem conclusion : AffineWireTree.Solves t402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N402

namespace W113Vega13.C00.N403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4af7c4e72dc7e2ad4,0x210010001111,[.raw 2 0x3df7f55 8 0x13602013c020c04]⟩,⟨2,0x31a9a6aa548f4f014,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013802]⟩,⟨2,0xc0fd941566bd975b8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x3a6a034aeec53ee58,0x110101001120,[.raw 2 0x35ddf5f 19 0x1310205390a370536052f041d041902100f0f]⟩,⟨2,0x1b0881bfd2bef57f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0x2e08941be52c73d0,0x1001201111000,[.raw 2 0x1f7d57f 25 0x13802193a053937361e341932372f1e2d01290c1d0a1b6e15]⟩,⟨2,0x144dcefacb3dffda0,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x13c020c04013602]⟩,⟨2,0x11da4de606c464808,0x110101011201,[.raw 2 0x35ddd7d 12 0x13801360135022408013902]⟩,⟨2,0x5932e876cc9d371a4,0x1001010100210,[.raw 2 0x1f777f7 12 0x13902013801360135022408]⟩,⟨2,0xc55e1b9ca901a538,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0x594091bfe31e60544,0x1010010201110,[.raw 2 0x1df7f57 8 0x13b02013c020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t403.length) := [(0xc00382f7f7208d08,3,38),(0x1a6006630e4ee610,6,40),(0x31b2fc04a38ae8d3a8,12,13),(0x4695629d86e1d55950,12,60),(0x1c1141b7a93a60658,13,29),(0x1dafbde63c8f48c49c,13,44),(0xc1f2d8d03562a23dc,13,49),(0x2d2b37f9efdf0de964,13,54),(0x75654cd7777ad5df4,13,59),(0x15773af8d3fd604988,14,35),(0xfbaf21e2cf89a4a98,14,57),(0xef5510ac0d00563b0,14,59),(0x1cb5d5aa3784c54dc,16,54),(0x19110d86fbd4474800,18,35),(0x43e5046c0e8fbf6bc,18,47),(0x34908ee2fa2d68c8c,18,54),(0x73f8c3325d598adb8,18,60),(0x3eb89cf4196fdd4a8,21,52),(0x3ebff207b96867c04,22,58),(0x3a89b78118e62b0d8,22,60),(0xd2827d7d51d918,23,40),(0x159bca2a4c05c1524,24,52),(0x5c7226da3229c869c,24,54),(0x5b27b3ac42a6c3ac,24,58),(0x1d35b610609743a4c,24,59),(0x1eed6e65c95bb97d0,25,29),(0x146a4cef39c5bea08,25,40),(0xcc061d0c60abafd68,25,47),(0xb04e07b2ca2017d88,25,52),(0x147d2276354e08ed0c,25,58),(0xf432cba829dd94eb0,25,59),(0x2469e2e5efa34b188,26,47),(0x4fb25b5e50b2f848,29,38),(0x801088a25bf1cbbc,29,47),(0xc488c9f8d0bc4fec8,29,57),(0x154c51fcd2c8321e0,29,58),(0x89303a59cf9b8814,29,59),(0x669653fa89de57978,29,60),(0x8fe879794928e7810,31,52),(0xe7e27171dc2e9d888,31,58),(0xc7d18d9ae8dd76b64,32,47),(0xc0dc89fd4e56735cc,33,47),(0x355df488f7010dff8,34,38),(0x13e73428baa8a46838,34,53),(0x381fa43ac21f84679c,35,45),(0x2ab629d4a39309e00,35,47),(0x72fc97e745eeebbe,38,49),(0x5a0b32236f000fda,38,52),(0x6198994ec1013ff62,38,56),(0x19d907a40af70409c,39,45),(0x269de5b8b71c82191,39,49),(0x1ba5f14c64f62b5c,39,53),(0x36de55fdf32daa65c,39,54),(0x5129abddfda60e3,39,57),(0x94e8f36ff0a64f42,40,50),(0x1e3913f94e8012cb3,40,51),(0x110184f3ef3b4e45c,40,53),(0x102951431a3bea862,40,54),(0x27bd9629bbe2e60d,40,55),(0x74109008249d68aa4,43,49),(0x3c5ed2829d0f21d652,44,47),(0x88f336459793eba5a0,44,54),(0x2ebc6cc4ec96577c78,45,45),(0x1450cefff9975b972,45,48),(0x20b58d9fbdd54cf36,45,52),(0x1800816d25b91cad32,45,60),(0x1829de33f0a838f63e,46,52),(0x1a6746889351c3fd4a,46,55),(0x4e3876a9bd26d2a52,46,57),(0x3dd616b1adfbf9d4b0,46,58),(0x3cc1180a36bdb449a2,46,59),(0x2b33a3d31e2c9d95e8,47,48),(0x4112517182aa194c2,47,55),(0x1ad2303b6e33c436f6,47,56),(0xc3f14f76662749a26,47,59),(0xfd063756253afaa5,49,49),(0x108b4d9a6215939b08,52,52),(0x2848ce89ef1d404a0e,52,53),(0x4a7da8efbfd824204,53,57),(0x78fed8fd0f1ea8c0c,53,59),(0x4dbfc0f97841b960c3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N403

namespace W113Vega13.C00.N404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x19de3c49e9b59c,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350224020306013902]⟩,⟨2,0xa0c6a9de8471e0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x3ad7a4736c93d6,0x110101001120,[.raw 2 0x35ddf5f 19 0x1310205390a370536052f041d041902100f0f]⟩,⟨2,0x33696dd0a28364,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0x187d64fb8e51fc,0x1110010001211,[.raw 2 0x15f7f75 14 0x136020c04013b0139012e020608]⟩,⟨2,0x62ff2465695750,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13902053b0531052e0128282432230621021d041c0a030a002817]⟩,⟨2,0x29026d1a6c47f6,0x1002010101110,[.raw 2 0x1ff7757 8 0x13302013b020a04]⟩,⟨2,0xe542aece58a8c,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13802013b01390136020a08]⟩,⟨2,0x3c0e623cf253f0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13802013602]⟩,⟨2,0xf00b3e8ca1a04,0x1001010110021,[.raw 2 0x1f775fd 19 0x5390a370536052f041d041902100f0f013102]⟩,⟨2,0x123d95f388f61c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0x134b4b1d9454c8,0x210110001110,[.raw 2 0x3dd7f57 10 0x13a02013b0223020c06]⟩,⟨2,0x1b8d8ecb639f58,0x110101211001,[.raw 2 0x35ddd7d 27 0x53b0531052e0128282432230621021d041c0a030a002817013902]⟩,⟨2,0x2b933b059e93d4,0x1010210101110,[.raw 2 0x1df7757 12 0x1340133012e020c08013b02]⟩,⟨2,0x2ffa11d951540,0x1012010101110,[.raw 2 0x1df7757 8 0x133020a04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t404.length) := [(0x5ac18d0c1e55e4,6,40),(0x14728c34eb37040,6,52),(0xa0c5f105155cf4,10,57),(0x1c313d04000dbe0,12,13),(0x799a8592e9e7e58,12,35),(0x4e75c028077594,13,13),(0x16c6273c18324d0,13,35),(0x19ffdfb452138f8,13,44),(0x9f23dec442f336,13,51),(0x1c99410c3289d2,13,55),(0x76d5dffe4d9718,13,56),(0x59dc71d6e9b67c,14,35),(0x19e26bd85fffc4,14,52),(0x204d8d9f6ebda2,14,54),(0x20faac170c750e0,15,54),(0x40866b536f6aaa,16,54),(0xaaf58837be680,17,47),(0x9d07e1292b4a12,17,54),(0xfee9343e91ef3c,18,35),(0x6defb6ad95fc38,18,47),(0x37aa7c912dd44a,18,54),(0x5602f5c19922c0,20,35),(0x13e040ca29d86,21,40),(0x1825b4425bbfba0,22,35),(0xcdbc3e83119c24,22,54),(0x41fd63498f7aa0,22,58),(0x3971f6e9844bcc,23,35),(0x379d04df588186,23,47),(0x371b5b857489a6,24,47),(0xfe6378034fbf4,24,49),(0x1009334b0d371a,24,54),(0x2c45b21782ddfa,25,47),(0x10c31bd65854d80,25,58),(0x194c26ec905312a,26,47),(0x7c0043e5b7aa84,29,35),(0x7d3cd5938d3790,29,59),(0x89b129386a23bc,31,49),(0xb271af322f8f4,31,54),(0x24717a0ea344428,32,47),(0x1ee546facf4938,33,47),(0x64e9aee3d9e7f0,34,38),(0x26a567e59be59d4,34,59),(0x1539e935666bfa,35,40),(0x3f6aed358a60bba,35,59),(0x5a46437c6b6a5,38,44),(0x2ef9828914bf8d,38,49),(0xf73668c084d88,38,51),(0x30ccf69e837e1e,38,52),(0x4f8d3d40e9d4a1,38,56),(0x13db63911cae76,39,54),(0x184774801e41a1,40,45),(0x248626fde56a9f,40,46),(0x1a2375ef5a07eb,40,53),(0x31fdca7e19d8d0,40,55),(0x19b2fe5d4a9cb5,40,57),(0x30bacefffd3da6,40,59),(0x56812bd9c3675c,43,44),(0xb5b786d872c4ce,43,55),(0xc21cede395a352,44,44),(0xd2ed75aa798fbb,44,54),(0x18f7bb81cc2113c,44,55),(0x9b5cb963aa4532,44,58),(0xc6dd6029b2882d,45,54),(0xc751a0334bd948,46,51),(0x1b03e47f0e79afa,46,52),(0x34eae34e129548,46,55),(0x87226130de4dac,46,56),(0x128bb7630098d92,46,58),(0x46d16b8f5008b7,49,58),(0x24e8191f2506fa8,49,59),(0x2a2f3b7868d75f8,52,52),(0x19649d13cff931e,52,53),(0x14160db8ed0d79a,52,57),(0xc987a85e0997ac,54,54),(0x1cbafd2faa299ba,56,58),(0x2ccc87fb2cadab8,57,57),(0x257b5df1c789a0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N404

namespace W113Vega13.C00.N405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x445df,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,15563,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,42866,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,84326,0x110110201110,[.raw 2 0x35d7f57 25 0x5391e3605340530052e192b01290a1e0a1402103c15013a02]⟩,⟨2,0x1d14e,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013a02]⟩,⟨2,0x41674,0x1001010200110,[.raw 2 0x1f77fd7 31 0x139020a3a0a362d340a312d2e052c052b022850230e21021d021910125a1b]⟩,⟨2,20290,0x1001010110021,[.raw 2 0x1f775fd 19 0x5390a370536052f041d041902100f0f013102]⟩,⟨2,14672,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0x193c2,0x110101211001,[.raw 2 0x35ddd7d 31 0xa3a0a362d340a312d2e052c052b022850230e21021d021910125a1b013902]⟩,⟨2,51214,0x1101001210001,[.raw 2 0x177ddfd 12 0x13a020b0401340133012e06]⟩,⟨2,664,0x1010010200111,[.raw 2 0x1df7fd5 16 0x13a013601340133012f020a0c013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t405.length) := [(8093,0,0),(15967,0,1),(16215,0,2),(16240,0,3),(16095,0,4),(16174,0,5),(15841,0,6),(16564,0,7),(17040,0,8),(16608,0,9),(16608,0,10),(16214,0,11),(15924,0,12),(8647,1,1),(15878,1,2),(16813,1,3),(17332,1,4),(16013,1,5),(16860,1,6),(16715,1,7),(15909,1,8),(15421,1,9),(15563,1,10),(16275,1,11),(16827,1,12),(8158,2,2),(16011,2,3),(15654,2,4),(16545,2,5),(16054,2,6),(16405,2,7),(16521,2,8),(16799,2,9),(16581,2,10),(16291,2,11),(16209,2,12),(8295,3,3),(16943,3,4),(16086,3,5),(16671,3,6),(16626,3,7),(16132,3,8),(15764,3,9),(15956,3,10),(16092,3,11),(16502,3,12),(0x54099,3,38),(709,3,40),(8980,4,4),(15735,4,5),(16762,4,6),(16785,4,7),(16129,4,8),(15223,4,9),(15541,4,10),(16305,4,11),(16683,4,12),(8279,5,5),(16045,5,6),(16232,5,7),(16340,5,8),(16782,5,9),(16532,5,10),(16444,5,11),(16231,5,12),(8260,6,6),(17301,6,7),(16515,6,8),(15733,6,9),(16125,6,10),(15593,6,11),(16441,6,12),(8150,7,7),(15600,7,8),(15412,7,9),(15990,7,10),(15606,7,11),(16594,7,12),(8018,8,8),(16272,8,9),(16484,8,10),(16152,8,11),(16105,8,12),(8659,9,9),(16794,9,10),(16926,9,11),(16052,9,12),(29580,9,40),(8376,10,10),(16078,10,11),(15994,10,12),(0x6ac04,10,57),(8803,11,11),(16440,11,12),(0x93adf,11,49),(0x21f41e,11,58),(8277,12,12),(0x10a15e,12,13),(0x1deb15,12,35),(0x1b184,12,46),(27572,13,16),(0xcb832,13,35),(0x93fa5,13,44),(0x26831,13,54),(0x30990,13,55),(59923,13,56),(0x34e59,15,49),(0x922eb,16,54),(6969,17,40),(0x41a63,23,47),(5260,24,40),(0x711ef,24,54),(40129,26,47),(0x4f55e,27,49),(10375,29,40),(0x19e60,29,48),(0x32c48,29,49),(0x41eb8,29,54),(0x46645,31,54),(0x5b50a,32,47),(594,33,40),(0x61094,33,54),(60932,34,38),(0xc0649,34,45),(0x48607,34,48),(0x1b084d,35,45),(95203,36,38),(0x7d796,37,49),(6393,38,49),(20792,38,51),(91004,38,52),(65155,40,45),(77014,40,46),(18097,40,48),(4934,40,49),(86039,40,53),(18188,40,56),(77205,40,58),(0xa51a5,43,44),(0x3badf,43,47),(0x52199,43,49),(0xcf574,44,44),(0x64e2c,44,47),(50192,44,54),(38441,45,48),(0xf59c2,45,49),(0xfa4c9,45,52),(0x1aa787,45,54),(0x1a51a6,45,58),(0xa149c,46,47),(0xb62c0,46,51),(0x6c480,46,52),(0x4e608,46,56),(0x999b5,46,57),(0x13a626,47,53),(0x7a898,47,54),(0x1deb9,47,55),(0xb2592,47,56),(0x1e70a,48,52),(0x9bd7b,48,58),(0x11311d,49,53),(0x3b909,52,53),(0x132174,52,58),(0xd3317,54,56),(0x963e2,57,57),(0x261ea,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(909,![6,-9,6,0,-13,0,15,15,6,-9,13,-40,-8]),(102,![9,-33,14,-19,-40,14,-21,-21,9,35,21,12,-13]),(0x2a74b,![1,2,0,-4,-1,-1,1,0,0,-1,0,0,0]),(512,![40,-17,-22,-2,33,-28,-12,-19,33,-10,7,0,-28]),(1517,![31,-6,14,0,2,7,28,-40,-37,-14,-4,-2,6])]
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
theorem conclusion : AffineWireTree.Solves t405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N405

namespace W113Vega13.C00.N408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x57c3f,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330219390f360a340f31192f0a230e1d0a190410020d3215]⟩,⟨2,0x1b373,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013202]⟩,⟨2,57176,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013302]⟩,⟨2,26263,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0x3bb3d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,8248,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013802]⟩,⟨2,48278,0x1001201111000,[.raw 2 0x1f7d57f 23 0x138020f360f340a33142f0a2d0a22041d041b020d1e13]⟩,⟨2,89771,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13802013602]⟩,⟨2,54761,0x1000210100110,[.raw 2 0x1ff77d7 12 0x1340133012f060139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t408.length) := [(3398,0,0),(6614,0,1),(7014,0,2),(6829,0,3),(6665,0,4),(6338,0,5),(7245,0,6),(6790,0,7),(6558,0,8),(6197,0,9),(6464,0,10),(6770,0,11),(6975,0,12),(3402,1,1),(6476,1,2),(6645,1,3),(6857,1,4),(6778,1,5),(6611,1,6),(6858,1,7),(6802,1,8),(6773,1,9),(6628,1,10),(6720,1,11),(6635,1,12),(3557,2,2),(6713,2,3),(6611,2,4),(6134,2,5),(7465,2,6),(6410,2,7),(6390,2,8),(6229,2,9),(6500,2,10),(6994,2,11),(7326,2,12),(3367,3,3),(6710,3,4),(6711,3,5),(6430,3,6),(6515,3,7),(6755,3,8),(6874,3,9),(6867,3,10),(6745,3,11),(6665,3,12),(3398,4,4),(6837,4,5),(6352,4,6),(6597,4,7),(6703,4,8),(7018,4,9),(6761,4,10),(6753,4,11),(6664,4,12),(3695,5,5),(6157,5,6),(7052,5,7),(7136,5,8),(7133,5,9),(6966,5,10),(6298,5,11),(5892,5,12),(3728,6,6),(6015,6,7),(5893,6,8),(6468,6,9),(6513,6,10),(7079,6,11),(7872,6,12),(3676,7,7),(6876,7,8),(6881,7,9),(6708,7,10),(6392,7,11),(6529,7,12),(3537,8,8),(7181,8,9),(7006,8,10),(6496,8,11),(6158,8,12),(3457,9,9),(6861,9,10),(6481,9,11),(5860,9,12),(0x10de74,9,35),(3451,10,10),(6544,10,11),(6195,10,12),(3527,11,11),(7129,11,12),(0x19a6c2,11,47),(3825,12,12),(0xbc115,12,13),(87692,12,54),(0x224157,12,59),(0x1d932,13,25),(4982,13,47),(0x149ffc,14,35),(86527,14,49),(0xa6d06,14,52),(58371,14,57),(37486,17,47),(0x9a114,18,59),(92080,22,58),(66234,22,59),(0xc74f6,24,52),(0x416b6,25,47),(0x24043,25,48),(79363,26,47),(0x36528,27,47),(0x706ef,27,52),(96924,27,58),(0xbcccd,29,58),(0x3082e,29,59),(0x59f60,30,47),(0x21a81,31,47),(0x145fc5,34,51),(0x2b3f6,34,55),(0x87f2d,34,59),(0x14e835,35,37),(0x499564,35,45),(0x361f02,35,51),(0x136ea0,35,55),(0xbb6bf,35,58),(0xfeec5,36,54),(0x135b50,37,56),(13527,38,56),(12066,39,45),(54685,39,51),(739,39,54),(11994,39,55),(16529,39,56),(32754,39,58),(17112,40,43),(43689,40,45),(1289,40,48),(35513,40,51),(0x3dd9e,43,47),(0xd3ffc,43,52),(0x12470d,43,56),(0x32ba72,44,59),(0xf3a3d,45,52),(0xccdf7,45,56),(85040,45,58),(0xd50af,45,59),(0x2a551,46,58),(0x5115f,47,48),(0x866b7,47,53),(0xbe681,47,59),(0x968c4,48,55),(22214,48,56),(0x293b4,49,49),(0x5bfbf,49,52),(0xa917b,49,54),(92981,49,58),(64570,51,51),(0x28f2f,51,52),(0x67af3,51,58),(0x29bd79,51,59),(0x4798e,52,54),(0x130af4,52,59),(0x2d5ed,53,56),(0xaef72,53,58),(0x3b907,54,57),(0x168a7a,54,58),(0x159bf2,54,59),(0x56e67,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(318,![16,-38,17,6,-40,18,20,-1,0,-8,24,-38,-14]),(231,![16,-5,27,-3,-6,-30,38,-17,-24,-24,-14,17,40]),(1072,![29,4,8,-20,-19,8,-40,-18,-20,34,13,2,27]),(1099,![11,-8,28,33,-10,-39,-40,1,32,-18,9,15,-8]),(31,![9,9,0,-10,-11,0,-9,40,-1,-14,-14,-11,12])]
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
theorem conclusion : AffineWireTree.Solves t408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N408

namespace W113Vega13.C00.N411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xcc216ed93907175b95f0b4cc,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013b01380136020708]⟩,⟨2,0x14a99ab8f940eb6146f3e6e6a,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013c013b013501330207020b]⟩,⟨2,0x13e312d18e0e9189d68d092e4,0x110201001110,[.raw 2 0x35fdf57 25 0x13102053d0a3b4b372834282f012a0c1d02191018020e4b15]⟩,⟨2,0x8ea8bbe2f30e7e79cad620d2,0x110101001120,[.raw 2 0x35ddf5f 23 0x131020a37053605340a330a2f0a22041d0419020d1413]⟩,⟨2,0x4032b8d8d271f7a5b9a0a362,0x110101001210,[.raw 2 0x35ddf77 27 0x13102053d0a3c193719351932142f0a2d08190818020f020d3c17]⟩,⟨2,0x19ca1d888838a640bba5236b2,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c013b012c06013702]⟩,⟨2,0x7e7710ca38ff8813f0dbdde2,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013302]⟩,⟨2,0x2e9f7808c70f55c8e9cf32076,0x110100201100,[.raw 2 0x35dff5f 26 0x13d0138013606012a01290128012701261421141a461901af11]⟩,⟨2,0x24651d0b07a66dade7c13db02,0x1000100210100,[.raw 2 0x1fdfddf 27 0x12f02053c0a3b05390a3714360530052e01270a23041c08191917]⟩,⟨2,0x59636c92d098201cc86f0e8a,0x110100200100,[.raw 2 0x35dffdf 15 0x13d021e39053301270a1a0c191e0b]⟩,⟨2,0x129ca907c89cabef254058e74,0x110101010021,[.raw 2 0x35dddfd 25 0x53d19390f3605340f31142f0c1d0c190410020d2d15013302]⟩,⟨2,0x4ff0c6cf6c8505910f6a5478,0x1001010101120,[.raw 2 0x1f7775f 25 0x13302053d19390f3605340f31142f0c1d0c190410020d2d15]⟩,⟨2,0x1d282ae7b702423d40e82c150,0x1001010201110,[.raw 2 0x1f77f57 15 0x133021e3d053901280a210c191e0b]⟩,⟨2,0x15c5aa20d3a55ab7ef5ae64bc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013802]⟩,⟨2,0x12d75894a754feefc3769d606,0x1001010110021,[.raw 2 0x1f775fd 23 0xa37053605340a330a2f0a22041d0419020d1413013102]⟩,⟨2,0x81e28eb95c1787ed6fbe191e,0x110101210001,[.raw 2 0x35dddfd 15 0x1e3d053901280a210c191e0b013302]⟩,⟨2,0xab26b2949b3ef4742e0f3e,0x111011200011,[.raw 2 0x3575ff5 23 0x323d323b643619351930192e022803273c196413012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t411.length) := [(0x1680ef5db618369ecbcf7920c,13,14),(0x34b95271569a71477194d924,13,16),(0x2e7f953ed831ad62c2893aeac,13,17),(0x4faf12693f8905576c5ab3cc,13,18),(0x37dfeea13a05a69c290f4710,13,22),(0xa7ffa7a14131075b8a6997e,13,39),(0x76fc9d83ea1e79ae55cbdaf20,13,44),(0x182b2e3463cf12c88a8f10a4,14,14),(0x7cff20052aaf5c4cd12b1790,14,16),(0x10a14d1fe28dc01ec95e5360c,14,22),(0x1792ba591e069f6599edcc0b0,14,54),(0x3c0915a276d4e37c532d096b8,14,61),(0x63ff4bd41ffa959fced771a60,15,54),(0x43dd49a22143be158048f722,16,49),(0x40dbae8c77708786256ee9e22,16,53),(0x3e6249954b4c6b6a91a2c4920,17,44),(0x2cb75042cb7a006131f21d71c,17,54),(0x4f33ff923d98084de8bb96070,17,61),(0x4481298174b4d3b5aafb0d24,18,18),(0x1340415f39f2ac72206836be2,18,43),(0x6ca3b1921a4bb72a6d03f044,18,53),(0x1335a848b5e297d85611b91b4,18,54),(0x130fa737cf6dadc4bb49ba1c,20,48),(0x1199189a265fc7812965a068,20,60),(0x46f8ca7fe09f5510eef34b198,20,61),(0x3ea4f995210fe53e6ac9830ea,22,54),(0x1cc37567f73812aa376ad52a0,22,58),(0x102627dcb767a136ffc8d3370,23,25),(0xeacbe10b5a3c92d263be81bc,24,24),(0xce0577148e8a58e13e2275f4,24,25),(0xdf4833112e154606af52ba4c,24,30),(0x15c97661be3e83a6058be41ec,24,48),(0x311e4af1bd72d8466c911b7dc,24,61),(0x2355a23b437ace07a1437d1e4,25,25),(0x2057a509b14b8b392e387434e,25,56),(0xe4ca3b1b3ffebb069d43f9ba,26,61),(0x7fa70cc11ddf5a53e1235c04,27,29),(0xeae924a98607cf9f60039134,27,45),(0x83f5c8d9fc54fd79314906b30,27,52),(0xb2820c891f940ae6d3c93a36,27,59),(0xf5bb6548f40af269e1784640,27,61),(0x4e3d890b2785e4cb10265894,28,45),(0x816d2d712b7597af36b7fc7c,29,29),(0x1c059387af667829ff1c4c058,29,48),(0xaa64bdc4bdaab4a3efa623bc,30,47),(0x1b7f3679b7061975f6fcb25d6,31,52),(0x36633366d994d990039347bce,32,45),(0x840f4a3e85722a035b1686bde,32,47),(0x341995e68d01d32462f325cc8,32,58),(0x4476e5629327b6a07e719e4e4,32,59),(0x47f9a37db4d491667f9b20be4,33,49),(0x6f3361bfcac0041dc8df76f2,33,58),(0x108de696899a95f7f9c623f0e,33,61),(0x48998fa26e1dea7bf2f9e61c,35,39),(0xf36e9f37cf62af6fc5689ec6,35,40),(0x565f5348685fcd7d2ad8590,38,40),(0xa03c9ba9b0dc15a141757379,38,44),(0x535be4a8dcd199b2db388ac5,38,51),(0xdac3a33c9bbaa671250ef445,38,52),(0x4e7edee2b0ff9de7d40250a0,38,55),(0xf973c6b2dee7cf21513ec0b1,38,59),(0xf5a66a8963c414289fd34c0,38,61),(0xa38dae5f38cd0f6379e00a,39,39),(0x2161d821273d1dd1375bcf37,39,46),(0x6ef16ed3b450fc57bdb0ed11,39,49),(0x8b70b0a5a606b957bd5de148,39,51),(0x2a03a02e8626b8004d677146,39,56),(0x6b64d68345cb9c866c12b2ca,40,46),(0x40907bc22195dfc2ef429eb7,40,53),(0x4a3a5c037311beefe29085c2,40,56),(0xfac7725ccf6a0b94cf58b74b,40,57),(0xce2463d58cb681c6f295623,40,61),(0x7f3c7c8387f2d478d42c0bc,41,49),(0xf8552954421fe641a9e93ba9,46,52),(0x7b41297497126068a689783c8,53,59)]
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
theorem conclusion : AffineWireTree.Solves t411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N411

namespace W113Vega13.C00.N413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb7409d7bccdcef4b75fcc4,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x1daec5d1f4f18abc78c87da,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x220953f2374602546d5f52,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,0xb85bff21c36ef683b984a8,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330219390f360a340f31192f0a230e1d0a190410020d3215]⟩,⟨2,0x4ad8ffbebd28d90607ac86,0x1001010201110,[.raw 2 0x1f77f57 27 0x133027d3c7d3901963402932f0429012802ac230a1d641c039013]⟩,⟨2,0xdd8d6e7ccf9bc002498ee4,0x110101001120,[.raw 2 0x35ddf5f 23 0x131020a37053605340a330a2f0a22041d0419020d1413]⟩,⟨2,0x937c0a1ac3f7fe6847bb6e,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013302]⟩,⟨2,0xfd1d9c1c6a1963fd709ed8,0x1101001010021,[.raw 2 0x177ddfd 10 0x13e0201340133012e06]⟩,⟨2,0x75f7d8310c84bec65feaf0,0x110101010021,[.raw 2 0x35dddfd 25 0x19390f360a340f31192f0a230e1d0a190410020d3215013302]⟩,⟨2,0x1f4c4e948836a3046a40be,0x110101000112,[.raw 2 0x35ddfd7 17 0x13c013b013901320131012f020d013702]⟩,⟨2,0x46313f78471a61dd7f2efa,0x210010001111,[.raw 2 0x3df7f55 13 0x13602013e0130012f01250209]⟩,⟨2,0x126aa11b20bb1adc43b302,0x1101001020011,[.raw 2 0x177dff5 8 0x13e02012e020704]⟩,⟨2,0x816cc453307d8134e3f7f6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013802]⟩,⟨2,0x3f3a65cff89efa07d3cc94,0x1001010110021,[.raw 2 0x1f775fd 23 0xa37053605340a330a2f0a22041d0419020d1413013102]⟩,⟨2,0x47ff8f7cc0cdef5c894742,0x10110101120,[.raw 2 0x3dd775f 10 0x1340133012e06013e02]⟩,⟨2,0x1aa907dcc5b5256172dcfc,0x110011000211,[.raw 2 0x35f5ff5 8 0x13c02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t413.length) := [(0x9b817f878543c98bf84c,13,14),(0x3394b8701bca86f2e980126,13,44),(0x14d21a9727ed99a0c0eda50,13,47),(0xad1d811c12326fe2f1907e,13,57),(0x3d7aa82cd544be25ea28742,13,62),(0x45cccfce5cfc5b376923f04,14,35),(0xa3986fe94a2e289fed70b2,14,46),(0x31b651d97dd67bdc5c1adc6,14,54),(0x1c8881a645bbec8b37e28c4,15,44),(0x194ffd3f371f5db2cbee0e8,15,55),(0x120d4ab2def81b760b3478e,16,54),(0x104a612f2a0ae2bb7201b32,16,61),(0x9572c885a1884dad33f772,17,47),(0x16e69aaf659a90a7c20cc82,18,46),(0x160326d4a2ddcb4221bafcc,18,54),(0xaa5d6a5ff91b3003d6dfc0,20,45),(0xd582b55e5a2214b23dc584,20,53),(0x690f35d9e356da63857c8,21,39),(0x10f0fbb1803e5841dd8c20,22,39),(0xa0a49ad4c44da56222082,22,40),(0x408e5cfd0521f4560f4ee4,22,54),(0x5935edb0f62f8dc711cc74,23,29),(0x1848fff3185b4aaf8814768,23,35),(0x310bb3f0a4467356d1a520,23,46),(0x4364e0d7bdc5d337522ed6,23,48),(0x25470e78653ef9bad37997c,24,35),(0xe5110b240ea6d74ecad18,25,29),(0x51a8d27e66cf80310cb3f8,25,43),(0x1ccbaf4fa1ff5a9f03da90,25,45),(0x930580e9fe46be3b14bbc,25,59),(0x3b3a90f08029d7a9db54f44,26,35),(0x1c7188191223e213c55b8e0,26,47),(0xf47a631a86d96d22a06248,26,54),(0x49f19ed7ef11875964044,27,35),(0x64dd82f547ccdc563b53dc6,27,52),(0x1ed8baa427a4e8b60ccf3fa,27,59),(0x1765300888f59970349b2c8,29,47),(0x1fbf2345c6cf68dda27a6e0,29,56),(0x903ac53d202e8bcc6d2dfa,29,59),(0x1cd9ffce14d00ad6e45cac,31,35),(0x1f7409bd465cebce6702d18,31,54),(0x410e7fd90c4bfbe96c7d6ac,32,57),(0x364153ad697027712b5e3ec,32,58),(0xf0029f7b537902506f5932,32,62),(0x1ef1f50b176249578ffa05e,33,47),(0x28b0b86f42151e8052dce8,35,40),(0x859c80ebab1ec065453214,35,41),(0x8c9d8f8774cec038b20b56,35,42),(0x599b2defae2fd8245c118c,38,47),(0x45f63866b9e5ab36fa6e12,38,51),(0x65c1262c6c8900a60aaeea,38,52),(0x219b06475276eed1395c4f,38,55),(0xd85c8c3e2448fa277830a,38,56),(0x67b6bb99c86d925b83a42c,38,59),(0x1b4f2202a79569b9ff8c5,39,39),(0x267d75d6922fb18a36973f,39,45),(0x73527c09839e6f765f08ae,39,46),(0x7b97c074c99e475c182af,39,49),(0x5a386b7c4a8916d65b3192,39,51),(0x10824c233775a52d1f96e6,39,53),(0x1f5a43975d0a605cc2957,39,59),(0x1c34e55a804950d133a07,40,40),(0x31405ca1c11ffef07f1567,40,46),(0x22425bd05586030e1b4306,40,53),(0x248238f80368792df310d,40,54),(0x29f986a00037bd731e84f,40,55),(0x4160b8ec936da118395844,40,60),(0x6aef54b8a0ec0d0fca972d,40,61),(0xb2334cc6d3f417973feab,42,46),(0x15f555aacd694a513e3447e,43,43),(0x49fff79409fdfc1cc05f0d,43,58),(0x37dd644d4f76ef9a9ebefc7,45,46),(0x1eab2d926ff93f905ae5bba,48,48),(0x26feb5b697d2b822970e65a,48,52),(0x65b7de9a6efc00f36d8eea,52,53),(0xdba68a520f9e5b506a2e1d,54,61)]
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
theorem conclusion : AffineWireTree.Solves t413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N413

namespace W113Vega13.C00.N414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1032e82c6859d5cc6dd3bd5e,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02053e0a3c053b05360a350a330530041b0219020e020d1e17]⟩,⟨2,0xaa2de4ec4f43407fa3e69de,0x1000200110100,[.raw 2 0x1fff5df 31 0x12f02193e323d4b3b3236193401c833193009280127501f501d0a1802ac19]⟩,⟨2,0xd67389283420e3a7297df82,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,0x307ea6aeaaaa5532dea621a,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330219390f360a340f31192f0a230e1d0a190410020d3215]⟩,⟨2,0x3bb95768d09e2309b29567be,0x1000100210100,[.raw 2 0x1fdfddf 27 0x12f02193e193d323b01fa361930012809276423501c5a19029315]⟩,⟨2,0x248bada7344bfb216bc1e7bc,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13e02013d013b012f0223020b0a]⟩,⟨2,0x1309ac17d4f1e04cbb8b2768,0x1001010201110,[.raw 2 0x1f77f57 27 0x133027d3c7d3901963402932f0429012802ac230a1d641c039013]⟩,⟨2,0x36a89ee0072826002229380,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0x6caab96bad4e0cd745de786,0x110101001120,[.raw 2 0x35ddf5f 23 0x131020a37053605340a330a2f0a22041d0419020d1413]⟩,⟨2,0xda86d4801ca3a85844640c6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013c02]⟩,⟨2,0x1e18f7a9ac354ee085c750e2,0x110110201100,[.raw 2 0x35d7f5f 19 0x13e0136012b01250209013d013b012f022308]⟩,⟨2,0xdf4bee3c471fab55347c17c,0x110201001110,[.raw 2 0x35fdf57 23 0x13102053b1e370f340532142f0525041d021b04181e13]⟩,⟨2,0x6314b8299b8525ffaf3201a,0x1000210100110,[.raw 2 0x1ff77d7 12 0x1340133012f060139020904]⟩,⟨2,0x18afff370437d4de9be9c4d6,0x110101010021,[.raw 2 0x35dddfd 25 0x19390f360a340f31192f0a230e1d0a190410020d3215013302]⟩,⟨2,0x711d7a46e541f54861cf4ac,0x110101210001,[.raw 2 0x35dddfd 27 0x7d3c7d3901963402932f0429012802ac230a1d641c039013013302]⟩,⟨2,0x220198b18f5aedd113767bc,0x110101200110,[.raw 2 0x35ddfd7 26 0x193c323b7d3101af2f042a012702ac233c1e321d02ac13013702]⟩,⟨2,0x4f60265ce682105be364100,0x1101201010011,[.raw 2 0x177ddf5 12 0x13d013b012f020b08013e02]⟩,⟨2,0x2e21032439e802954cdfa8,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013902]⟩,⟨2,0x11ea3eac7938393d7068a2ca,0x1001010110021,[.raw 2 0x1f775fd 23 0xa37053605340a330a2f0a22041d0419020d1413013102]⟩,⟨2,0x591d7c298dff7981833f584,0x110010001211,[.raw 2 0x35f7f75 30 0x13602053c5038323505331431642f0127141b1219081808150811019119]⟩,⟨2,0x857aef1478240e3b7a02756,0x110010001121,[.raw 2 0x35f7f5d 23 0x136020f380a340f3305310f2f0a23061d0219020d1413]⟩,⟨2,0x58f0ca280a0ecf594346724,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t414.length) := [(0x14d90a3d9933e46b65f98ab4,12,38),(0x316943a046869287cb02fe0,13,16),(0x1e4616ab87b70a8b1445970,13,18),(0x311c8df935064a7da2484fc,13,40),(0x1d839fab3d73527d40215e7e,13,44),(0x2f9ed988f5421fd24d21d610,13,58),(0x320558f760e8ea71e25e500,14,14),(0x11c1ce29039d92851680afb8,14,22),(0x91b4774fe05ee0b6bb6df20,14,25),(0x920247003d3a9c7effaa3df4,14,35),(0x2fd90c473e14a45c07c96394,14,54),(0xd6ed7dfbade36a1e94f3326,15,44),(0x9a4f3aa0669eea9a7baed88,15,54),(0x6a10694085239892ab3f9a0,16,49),(0x1e495a3d4212489b1a9d458a,16,53),(0x21563f5af98479d3771066b2,16,54),(0x1adb0d436ef5994ca877c1c4,17,47),(0x1161df693929267814aa3d10,18,18),(0x780896f1c0d618e1b369d89c,18,35),(0x5789a19f44bc3d664968267a,18,43),(0x31475c26771378c07b9a468a,22,54),(0x26424578cda8c4a5cdcddff0,22,58),(0x1571453801dd95be13f5628,23,35),(0x10820e8819ccbfbcd3713c20,24,29),(0x178f46adf0bab4d991b83b9ec,24,35),(0x2b00a7b7bed80d8eff3d4ce0,25,25),(0x2fa6f5c71bcfd3d2095ff2c,25,27),(0x90d1176d33bc427210936a,25,42),(0x42044a245e695c729c18cee,25,52),(0x50e2a9dfb0167aa922d989a,26,47),(0x763b1eb8d150216e1f5e18ee,27,59),(0x2ccdd52291f934b8839aa856,28,47),(0x89b2f4da2e8404466777b80,29,29),(0x11551cca1393031d486dce1c,29,47),(0x2027eb77aa94523dafaa67c4,29,48),(0x7122fa985f3a38e99014be0,29,52),(0x3453debe9651a816dce580b4,29,62),(0xff07f28d172ba362b5464f8,31,35),(0xdc3afba6f876678cd059c02,31,60),(0x28b3a024701345dbec00f410,32,45),(0x501817e9fb93c4be2bd50672,32,52),(0x26424578cda8c4a5cdcddff0,32,58),(0x2436bacbcbdcaec5436f6a9e,33,49),(0xdcc54674a60a85f3b094948,33,54),(0x5a530b37195ddee7aa882a2,35,39),(0x6e8f2e726b6476fedada4a8,35,40),(0x3b3f6df634d04b8bb8460a0,35,42),(0xaa8f36e5c1f42b00ed8c4f8,35,58),(0x28f346b581deba71110aa36,38,44),(0x1d282524399821647103807,38,49),(0x181eb956729ac24a44ffd0d,38,51),(0xacb02365419199e150300be,38,59),(0x7688a69f31c6962eb775ac1,38,62),(0x1980a1b8fd258b1cabd4ab,39,39),(0x6298b3841eaf747392d9cd,39,49),(0x6445e98edf4ba5d168e58f8,39,51),(0x91b2664a4a1ba18041a3774,40,46),(0xa3e1bd59ac643f350a7cf34,40,53),(0x3e3a76fe2c8fb550461a7b6,40,54),(0x2ced9295fceec9947b55417,40,55),(0x86d631da5f4ec3a14dde35e,40,57),(0x80f1b7de4b98adca506fd73,40,61),(0x93738fb402049ee418f6a67,40,62),(0x471ca1bff5731809715858c,41,48),(0x78be67fe6843c4198221d5,41,51),(0x7bd55dce29ceeaac3ec8e1,41,61),(0x11f4594d8dc9e9d801d6f7a,42,49),(0x9aa0ba67356468964efa58f9,52,53),(0x15ebd3abe0996a4013bc72ea,53,58),(0xe0fbdff83ec3e4d20cce22b1,62,62)]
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
theorem conclusion : AffineWireTree.Solves t414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N414

namespace W113Vega13.C00.N415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x572cf46697ffb1f0ba266,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x115d0aed6b50a80dd7028,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013b01380136020708]⟩,⟨2,0xea1b34c45d78ce50c5a0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13c024b36193401962f032a02291e206e1f3c1b1e191e0d02f715]⟩,⟨2,0x3168048b26209baf94f9c,0x110101001120,[.raw 2 0x35ddf5f 25 0x13102143c193605340a320a2f1e22041d10190418060d3215]⟩,⟨2,0xf04961e6371d58f2f0e2,0x110011200111,[.raw 2 0x35f5fd5 25 0x193605350534052f012a14230820021f021e0a192315013c02]⟩,⟨2,0xcb50beeb2db4f9eaa022,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013302]⟩,⟨2,0x1c39ada181249c680772,0x110101000112,[.raw 2 0x35ddfd7 12 0x13b0136012f020608013702]⟩,⟨2,0x2d89bbcc61c7a899ac30,0x110201001110,[.raw 2 0x35fdf57 23 0x13102053c1e370f340532142f0525041d041b02181e13]⟩,⟨2,0x2c5001c930d07c5f26b0,0x110201011001,[.raw 2 0x35fdd7d 23 0x13902053c0f341e330532142f0525041d041b02181e13]⟩,⟨2,0x27a6d5f4cc860ed8151a8,0x1001010110021,[.raw 2 0x1f775fd 25 0x143c193605340a320a2f1e22041d10190418060d3215013102]⟩,⟨2,0x10203b803959f95cd0eec,0x1002010101110,[.raw 2 0x1ff7757 10 0x13302013c0135013406]⟩,⟨2,0x924438dd330b73905fee,0x1001010201110,[.raw 2 0x1f77f57 34 0x1330203c239643601af3505bc3406a02f042a0b29089a23282001fa1c281909e217]⟩,⟨2,0xf84c06ad188c5d155144,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330219390f360a340f31192f0a230e1d0a190410020d3215]⟩,⟨2,0x1f761162a7a73598b5b0,0x112101010001,[.raw 2 0x35dddfd 10 0x13c0135013406013302]⟩,⟨2,0x145cc9e3641ef6e80a2a,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t415.length) := [(0x1eb5c700af06c438e4608,13,13),(0x28266d8050ba55e22941c,13,14),(0x15728ea4db38537d82e70,13,18),(0x4dc63a406b5ee8ac03a0,13,32),(0x159b8b8aea17cf2f66ed70,13,35),(0x12a867b270db5018ea88b2,13,44),(0x32520df8da76b6dc8c2c,14,14),(0x2e5ed13f7c12743b512,14,39),(0x2a875c9c817503f5b0bb8,14,54),(0x2fc104cc27b8001c2db0,16,54),(0x507e5ba59d664702e714,17,47),(0xbc3a65065778ba827b7e,17,54),(0x30e1f63ba51ec9e2a623e,17,60),(0x4bc6e607eee06d7211da,18,43),(0x4b7759dae85d990d53a,18,53),(0x4be1d9874008814f1023c,18,54),(0x11d8e5b91b28b66d02ae,21,39),(0x3e08dc11207bf62366e6,22,38),(0x5807f8dd4432d2e0a78e0,22,54),(0x4bc6e607eee06d7211da,22,58),(0x2fc104cc27b8001c2db0,23,43),(0x35e8952612e45eb328d6,23,46),(0x104d61a6479d7ef239fd8,24,28),(0x111cb930484b1adaa13c,24,30),(0xba33e27493933a62935cc,24,34),(0x3c505bf12bf1c7af3dbe4,24,35),(0x82a44dffb72f5fec3d42,25,40),(0x4b322ba3982a4e46beaa,25,41),(0x2f340b4b6726535066658,25,60),(0xb34887e0685b801659150,26,35),(0xab8d5cd1d71a4bf82f0ce,26,47),(0x768dacc3c573ef4ef1752,26,54),(0x3ea94a2a65500c25bcb9a,26,60),(0x7497acb4816c643ec190,27,27),(0x6187822f0faf5a1f6c8,27,39),(0x2fc104cc27b8001c2db0,27,45),(0xcecd54d9539e39759a1f8,27,52),(0x13460a816aecabafb4bee,27,59),(0x49817f73664f8238c401c,27,60),(0xf9c0d49bef50b557b856,28,47),(0x47f39b04f7fad3766d8e,28,60),(0x1c850235b644f55d791a4,29,29),(0xc25db6483e756582b9e,29,40),(0x5155a811d7edd6838306,31,39),(0x2735c2533850c07a6cddc,31,45),(0x31a5f93bce7df17b1090,32,40),(0x7721945f5ab8281a1c278,32,44),(0x15b8ad88270c0eceb480c,32,47),(0x363aec6024d4a4a7bba3c,32,57),(0x30e1f63ba51ec9e2a623e,32,58),(0x35ce2108c659671c10aa6,33,47),(0x5ea1518a905303a14a254,33,54),(0x476ffe98414e891e238e,33,57),(0x14ca999c5391378fa6ff2,33,58),(0xcc23a2c3152ac5ba175a,35,38),(0xd737cf322781374a8ea4,35,41),(0x23354c29fc27ea4c97116,35,42),(0x5fa713df494a8d86f1da,38,47),(0x4f5ad9fcdd50f49ad046,38,50),(0x6041e71bd78646b2df97,38,51),(0x1683c820b5d76d2346a3c,38,52),(0x80746311f3afa1144d31,38,58),(0x4da1eaa620796a9a17c9,38,59),(0x24d7215b9941caa39bba6,38,60),(0x363cbe0486a8d3c283d,39,39),(0x23794de74b92b22fc652,39,51),(0xa0cce438d328ae999339,39,53),(0xa2044e0d375fac921e82,39,54),(0x340d52a322852c1b517e,40,46),(0x445070f56045a5069334,40,49),(0xa565db804cc205fcbae0,40,53),(0xe5163c2048defeb6ecec,40,54),(0xa2bdde985750b73f2505,40,57),(0x1899f7c6f80ce1f00e2c,42,48),(0x2026ff9da161b049dbac,42,51),(0x8780d3df0b601b344454,42,53),(0x28236c159397f9cd4eb3c,46,52)]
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
theorem conclusion : AffineWireTree.Solves t415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N415

namespace W113Vega13.C00.N416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2ab1317241290de,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0x1c953db85113170,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013a020c020706]⟩,⟨2,0xfe32978a8cc88e,0x110101001120,[.raw 2 0x35ddf5f 23 0x131020a37053605340a330a2f0a22041d0419020d1413]⟩,⟨2,0x2e1b8918bf72902,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c020704013a020b04]⟩,⟨2,0xa1eecdaea5db30,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a3a05360530052b0a23021d021b060d1e071913]⟩,⟨2,0x121c2000d705eb2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0xf555ce28aba06c,0x111011020011,[.raw 2 0x3575ff5 23 0xa3a05360530052b0a23021d021b060d1e071913012c02]⟩,⟨2,0x11e93cb45dab61e,0x1001201111000,[.raw 2 0x1f7d57f 23 0x138020f360f340a33142f0a2d0a22041d041b020d1e13]⟩,⟨2,0x8e77b268439d8a,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13802013602]⟩,⟨2,0x8f780bf18084a,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b04013a020704]⟩,⟨2,0x16466bdfe13fb4a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013202]⟩,⟨2,0x1b8166adcb3e72,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330219390f360a340f31192f0a230e1d0a190410020d3215]⟩,⟨2,0x1dbba4a075dc9ea,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,0x16294af5ed1844e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013102]⟩,⟨2,0x7a276034259b90,0x120010001111,[.raw 2 0x37f7f55 30 0x1360202ac3a323802c52f03290c280c27032614210a1d14160a1502f717]⟩,⟨2,0x1048453477991f8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013802]⟩,⟨2,0x17f0a23b2ab846,0x110010001211,[.raw 2 0x35f7f75 30 0x136024b38323505331431642f0127141b12190818081508110a06019119]⟩,⟨2,0x27cb642b45eab06,0x110101010021,[.raw 2 0x35dddfd 25 0x19390f360a340f31192f0a230e1d0a190410020d3215013302]⟩,⟨2,0x433e96ef0844ce,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013302]⟩,⟨2,0xefb36237a4385e,0x1100110101120,[.raw 2 0x17d775f 12 0x1340133012c020b08013a02]⟩,⟨2,0x118fd99ac28fd7c,0x1120110101100,[.raw 2 0x17d775f 30 0x7d2f02ac2d01af2c012a0c280527072602ac2301be103c0e068715013a02]⟩,⟨2,0x198537d66ac669e,0x1010010200111,[.raw 2 0x1df7fd5 18 0x13a01340133012f012d0223020c0e013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t416.length) := [(0x235515ce3a7766e,6,39),(0x35a9771827a81c,6,40),(0x69672d9b2fd8b94,12,13),(0x45705e676d6b998,13,18),(0x5801fc35534f7d4,13,35),(0xc14eb85fcabe2b0,13,49),(0x813a51ef83a488c,14,34),(0x3867b78347a0f38,14,35),(0x6cbefc8d0e5900,14,40),(0x1365aa2d1b62ca30,14,54),(0xdb22e7f31124d20,16,35),(0x4f7a2050b1fd8f4,16,54),(0xac6534dc243522c,17,47),(0x2a3148ad1fdc46,18,39),(0x4352cba402f7672,18,43),(0x3292dfeba0aa38,18,58),(0x12bbe35c9952358,19,35),(0x209c550e0a051c,19,58),(0xf16544342a262ec,20,35),(0x2971e5d8bde19f8,22,54),(0xae6aa4d0eabf9e0,23,35),(0x80f3967fe92b01a,23,47),(0x1ac1ea58a8ce1a4,24,35),(0x1ccd480ab28f658,25,52),(0x947f4e740dd3714,25,54),(0x2e82dc80e53fb30,26,35),(0x1ecd6ee8a918668,26,54),(0xef3592b74596a0,28,47),(0xbdf7dd91b6d8e7e,30,47),(0x3e6c62960afd220,30,52),(0x15729bd104818e,31,39),(0xc063b42dcf6dc10,31,52),(0x3086d9b925b391a,31,54),(0x966efb5a58faa42,33,47),(0x231f532c34f6590,33,54),(0x1133a4c5be66a90,35,40),(0x555d3b216c8ad6,35,41),(0xd9468127a53570,38,47),(0x18de427db6666da,38,51),(0x1d2ac094e5aff64,38,52),(0x3e2c256b7fd118,38,55),(0x19a73d6e173e278,38,56),(0x9eacf7b5cf524e,39,45),(0x1d905c2df26422e,39,49),(0xd95d7e8287eb45,39,50),(0xe3924d1129a700,39,51),(0x7e868940f5b65c,39,52),(0x15e17df2dd334c4,39,58),(0x22bad6b2f36f51d,40,45),(0x2ad9f4fc8ccc51,40,47),(0x775cdeda6d2611,40,51),(0x9b7c8f43fe7983,40,56),(0xe69a9c225ed40,41,47),(0x94513046fabb10,41,58),(0xd0cec63caaf940,42,47),(0x18af3bce37706d,42,58),(0x11bda76b9da69c8d,43,45),(0x2198465a65a4d1d8,43,49),(0x2d59167bda2e6c7c,44,54),(0x1ed8b0fe61de2c06,45,46),(0xcc982be211e82b3,45,48),(0x2145954515a33742,45,51),(0x195381bf1a35ee3c,45,52),(0xd24c0e102a6b505,48,48),(0x2e9a70eaf87a419,48,58),(0x8b82bc8d9872b7d,49,49),(0x566703e46e61ad5,49,57),(0x157d1837c6c8c91,52,52),(0x2198465a65a4d1d8,52,58),(0x15e6e71435243a47,57,57)]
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
theorem conclusion : AffineWireTree.Solves t416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N416

namespace W113Vega13.C00.N423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd50cb7d2a17034791dc3c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0xc562156e21b0867ec2b28,0x200111100,[.raw 2 0x3fff55f 19 0x13b02053c0534021d02140212020e020d0a0f]⟩,⟨2,0xa616503235e5bf6ca68de,0x100121100,[.raw 2 0x3fdf75f 22 0x13b02012a01290128012701261421141a460d01af11]⟩,⟨2,0x9cace99ed6db93b8a16a0,0x100111200,[.raw 2 0x3fdf57f 22 0x13b02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xf0fc960fbfd28e469a5ba,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13c0219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0x2c21b4368ced076cac2d0,0x1001010201110,[.raw 2 0x1f77f57 25 0x13302323b643719353234322f022a03290196230a1c019613]⟩,⟨2,0x21e53813b6398d86e8778,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0x37450cf4dadaf6b81e996,0x110101000210,[.raw 2 0x35ddff7 27 0x13802053b143a05390a35052f0f2d041a06190217041604122817]⟩,⟨2,0xd3ef7ffbeb5d36ca2a8a8,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0x59e4536b3d285603652dc,0x1001010120110,[.raw 2 0x1f777d7 23 0xa3b053a0a38053305320a2202190218060d0f13013702]⟩,⟨2,0x5709c29492775e947503a,0x1110010001211,[.raw 2 0x15f7f75 14 0x13902013b01360135013401330a]⟩,⟨2,0x4f1afc82bd80a799b096,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13602053b0539053405330a2d021f041d021a02101413]⟩,⟨2,0x64d075935b4b34811c79c,0x110101010021,[.raw 2 0x35dddfd 27 0xf3b0f390f3819370a340a2f0a230e1d0a190410020d3217013302]⟩,⟨2,0x17de53ac5d91ba3b2528a,0x1001010111201,[.raw 2 0x1f7757d 27 0x53b143a05390a35052f0f2d041a06190217041604122817013802]⟩,⟨2,0x5e36ff6380742c94c12c,0x110210001111,[.raw 2 0x35f7f55 23 0x53b0539053405330a2d021f041d021a02101413013602]⟩,⟨2,0x730a70650a193146b8d6,0x1001101120000,[.raw 2 0x1f5d7ff 21 0x136020f3b05390533052d0a23021f021d060d0a11]⟩,⟨2,0x1b3091d60812107f6ad8,0x1111011000211,[.raw 2 0x1575ff5 22 0x22a0128012701261421141a3c0e0a0d01af11013b02]⟩,⟨2,0x21dbc40a43879c96a39ca,0x1001010100211,[.raw 2 0x1f777f5 10 0x13202013a0138013706]⟩,⟨2,0x16ae619597c56f6a8cdfa,0x110210001101,[.raw 2 0x35f7f5d 19 0x12d020a3605330531052c041d041902100f0f]⟩,⟨2,0x2b625d10cc41434fd6a7e,0x1111001010201,[.raw 2 0x157ddfd 12 0x135020c04013b0134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t423.length) := [(0xf6899dbaaf67ac8a75a68,13,25),(0xed1cfdd65c75144fe37a,13,39),(0x2c1e9c15f7037884bad62,13,40),(0x8000aae64600b973ec40c,14,16),(0x968b6234fed6fbeefd38,14,21),(0x1fb42fbb5c57786df1cb8,14,22),(0xb00f3ef0ac1339572a528,14,25),(0xa3042cf575cba4b7f77a,14,39),(0x1e2001f8a2fa00c47be0e,14,57),(0x40d1c152a95b5f744fd54,15,18),(0x1ddf36d28f440160e8c70,16,25),(0xaaa54bf6938ed148ab454,16,26),(0x6daa770b0b02b13149374,16,31),(0x430702a7f749795ae7f78,17,18),(0xc7306b061e2f619bf538,17,25),(0x12a0a68441d3a6c99ea08,18,21),(0x34cd0766aaed674be526c,18,26),(0x74976450930ea6467b80,18,32),(0x41e7bea4c19ea5ffa52ac,18,33),(0x4fc016b2c2fd2327a75a,18,38),(0x3896feff63533e21b7a6,18,40),(0x27fccc508e2c921731088,20,25),(0x2c1feabf8d166f7e5d06,20,39),(0x78ffe65945a68e6b37598,20,48),(0x2d74fb4144f9c30c350ec,21,31),(0xa9c4721897625bb73dcc,21,39),(0xdfc82505f452d2db6b670,21,60),(0x3a5a52f91c0dd00b042a,22,39),(0xd2dde152ea8aeb88852c,22,40),(0xc16d264c069725d7ac,22,42),(0xb8533114718b53a457486,22,45),(0xb7a9e8b4a2618f4d58a86,22,50),(0xc8ad1fd55dc5064102dc,24,25),(0x1cb467f47507d49be9a768,24,35),(0x7cd5349c9f1aa0a88b68e,24,59),(0x4b3b1fe741f210a0586d4,25,26),(0x329a4624f48320d88a6a30,26,35),(0x12529da9b730e4f5f120f2,26,51),(0x9855065ac1f4d9e4ab644,27,35),(0x5f8fa842e292050d89d30,28,29),(0x114f5b51bd3f3eb3c5ab74,29,29),(0x1c52d62d740a3d84b1848,29,32),(0x21335e2220e850d3b822e,29,38),(0x21343bc86243a23ed5594,29,39),(0x194607c435146d98cbc46,29,40),(0x3b4424a1f8b82a329387a,29,48),(0x68ce0b0709240436c1d26,30,57),(0x1ca17292d75808a62f714,31,32),(0x1094559a3bf98f65a3868,33,52),(0x10da9b915c191b500d2700,35,38),(0x168e39f2528358e47768a,35,40),(0xa5bfe27254b5caa0a7730,35,42),(0x47b0304388938135e69b8,38,49),(0x4b4aefd07fa87a1fd2349,38,51),(0x2d5eec9aba7d54ebbebc8,38,52),(0x37b5ad4528bad316d4812,38,59),(0xb6df2691f5b7efd71bc92,38,60),(0x8e2fa4ea61043f0c127c,39,49),(0x90eff9c3b28af193ff27,39,54),(0x6d3313f0b4be5053a558,39,55),(0x35858a280b29c57b6876,40,40),(0xa8d87864410be956fbff,40,53),(0x6af7234f613ed75bd8a7,40,57),(0x764440aa756c39f076f0,41,48),(0x2529954a01c686f7fc106,41,51),(0x24460ec9119b54ca1e4d9,41,53),(0x78eba679caf004726235c,41,59),(0xca3bc04787343e50e4b8,42,45),(0x389397eecc5131281724f,42,50),(0x1fac31b6aaa26214287bd,42,56),(0xcdbe1bee02af223f5975,42,60),(0xbab316a3ff69089daedbc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N423

namespace W113Vega13.C00.N424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x72a38f0cba81898bf9d28,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013c02]⟩,⟨2,0xa6dff0c103b48cb9114cc,0x100111200,[.raw 2 0x3fdf57f 22 0x13b02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x4b1ec467008dcadd695ca,0x200111100,[.raw 2 0x3fff55f 27 0x13b02053646341e33052d0128141d081808140812120e640c5f17]⟩,⟨2,0xdc63812bfcb1388e8895c,0x110101000210,[.raw 2 0x35ddff7 27 0x13802053b143a05390a35052f0f2d041a06190217041604122817]⟩,⟨2,0x53606ec5afa56b8d204,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13602013902]⟩,⟨2,0x196b5b0ef73934308d206,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0x141300c3006ff465f413c,0x1101110200,[.raw 2 0x3f5d5ff 14 0x13b01360135013401330a013902]⟩,⟨2,0x6cd1031843cdbde2391b0,0x110101010021,[.raw 2 0x35dddfd 25 0x53c053b053905380a370534052f041d041902101415013302]⟩,⟨2,0x3a0d8ce22b57aca8d489e,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x550f89712fadd02e48f0e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013602]⟩,⟨2,0x3f5e57bbe2d1130c43c22,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13602053b0539053405330a2d021f041d021a02101413]⟩,⟨2,0x960b5c46a842a1e3c9acc,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013c02]⟩,⟨2,0x16655e38be853dfd3ef58,0x110121100,[.raw 2 0x3fd775f 10 0x13b020704013c020c04]⟩,⟨2,0x3f2d364a8c581cb47638e,0x1110010001211,[.raw 2 0x15f7f75 14 0x13902013b01360135013401330a]⟩,⟨2,0x260496d69554656980462,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x39dbebfbb138bd5bd9e2c,0x1110010001121,[.raw 2 0x15f7f5d 14 0x13902013c013b0136013401330a]⟩,⟨2,0x2227d9553ef05c3b0f502,0x1111211000011,[.raw 2 0x1575ff5 27 0x53646341e33052d0128141d081808140812120e640c5f17013b02]⟩,⟨2,0x79550c1b92366a01fb5c,0x1101110020,[.raw 2 0x3f5d5ff 14 0x13c013b0136013401330a013902]⟩,⟨2,0x3750afbb36bd49aa9e41e,0x1111001020011,[.raw 2 0x157dff5 10 0x13c020c04013b020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t424.length) := [(0x3229309c0963df402533c,3,39),(0xcfd46eed4e8fe5fb3c94,3,40),(0x1707216399497900b20800,11,22),(0x2788531f7624a863df458,13,18),(0xf66dc79082fe71a6386c,13,25),(0x67d2163cfb44af39b79d4,14,22),(0x366e97293637f2bba34b4,14,39),(0x4e40cfe498b06e275add0,15,18),(0x3ed31b71100e7a54cb9ea,15,51),(0x228ffc95870c06f5e819ac,15,59),(0x2a0fb02668cc76101150,16,18),(0x55042f290cb108390c2834,16,35),(0x13e9bc2bbf4a043b7079b0,16,45),(0x9611d0e72ae8585039e1a,16,51),(0xcd68dea119a8b448f6962,18,43),(0x152fd3844f5cec4366562,18,46),(0xadbbddfa7903d258658da,18,47),(0x1529705218e8232f87d468,18,60),(0xdd7b568e4846829bc4fc8,20,35),(0x17ac64e9d1dde594d37728,21,52),(0x191172fb872539a59702,22,39),(0xe54bf1f54c18ac226086,22,40),(0xdf644ec5cd75f2184c332,22,45),(0x23705be2e36b35b846ed8,22,47),(0x1380d3423a93ed3e83f5d8,22,51),(0x16a106af8a675638f1536,23,39),(0xd91d2657f045dd408044,23,40),(0x1e6228cb02471b1e9028a0,23,47),(0x125aa6ec6371e234f63f6,23,52),(0xd6aebc8a86db3154f2a12,24,51),(0x276fb3eadd92037b1b2190,24,59),(0x40fb886caa7183d8aaa8,25,41),(0x4546b49a430d972fccd34,25,51),(0x25d59315b394b0e1e8b358,26,35),(0x863943af3bc150b9d6524,27,35),(0x6e3bc6db5b6277c6adf14,28,47),(0x9a4ae8cd9a58f7af0cb12,28,56),(0x1ea09297b68d2245f7585c,29,35),(0x23ae5754170dded4e17a,29,40),(0x1e8f837852f6f7c8736a,29,48),(0x6f86c774e67ef31f95358,29,54),(0xf348f13bca27830b02474,29,56),(0xd19058d10549d2824030,30,52),(0x1ec4585149ab8105fa5f4,31,40),(0x462cce4dd6a0a653647ee,31,47),(0x1382a788d73f7cc0268846,31,52),(0x206d5f273ad97f7cdfd378,31,59),(0x43c69d20e7eecb35dde24,32,45),(0x2715f08137bf3a3f705de,32,55),(0xf120d55408abd884f466c,32,56),(0x5e9ba66a6aad415f833d8,33,35),(0xc6263c24a0e3a1ea8e2ca,33,43),(0x1c21603d9be00f3f82fb22,33,52),(0x3ae49182076a8b459d114,34,42),(0x3aa84b1033860986c3ef6,38,51),(0x4eec19faf37f53e63663a,38,52),(0x118279764329878a4ba12,38,55),(0x34fed9cc5c63e2696775b,38,59),(0x36cc83423a7cf3b6b0e4e,39,49),(0x288e86e4d98cc043e6ec4,39,54),(0x4a9c501986b0ba41dbc30,39,59),(0x2b21e8c25ad16552a146,40,40),(0x11df241d32a4a2d5a3f21,40,45),(0x2b54a66d23f5d13a5fc4a,40,51),(0x6e3d2f78fc5caf00387a,40,53),(0x8debe431f3a933f73b4e,40,58),(0x2b7eec106389b5499f735,40,59),(0x32a37807d60c424165f61,40,60),(0x7843ea6596495ce70610,42,45),(0x439d5fc2a9a4bbac3a43,42,47),(0x12dd70f54a6ab89f9d3f1,42,59),(0x83fdc79c0b132cbff164f,43,55),(0x209bc8e1f1cf703b3cbc97,57,57)]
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
theorem conclusion : AffineWireTree.Solves t424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N424

namespace W113Vega13.C00.N426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x15b1f61242f64ca,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013b02]⟩,⟨2,0x97c11ec21ccbad8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013b02]⟩,⟨2,0x3e91cd6dbc8c894,0x110101000210,[.raw 2 0x35ddff7 21 0x138020a3a05350a2d052c021a0419021602121411]⟩,⟨2,0x355cfdc8e3d80c2,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013602]⟩,⟨2,0x3d4f912f3d8714c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0x1143e7110086c8e,0x110101010021,[.raw 2 0x35dddfd 23 0x53c053905380a37052f0a240a23061d04191413013302]⟩,⟨2,0x22d267840b2fbb6,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x65af82710ab8444,0x1001010101120,[.raw 2 0x1f7775f 23 0x13302053c053905380a37052f0a240a23061d04191413]⟩,⟨2,0x5242cf462396320,0x110210001110,[.raw 2 0x35f7f57 10 0x13c0201370136013206]⟩,⟨2,0x20fde7c3fdfff6,0x1001010111201,[.raw 2 0x1f7757d 21 0xa3a05350a2d052c021a0419021602121411013802]⟩,⟨2,0x19501d2f0077046,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13602013902]⟩,⟨2,0x26ba40e33906ac,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13602053c053905330a2d0a240a22041f041d021a1913]⟩,⟨2,0x1508f514cc4ef18,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x7b1a56dc5b2002,0x2111011000011,[.raw 2 0x3575ff5 6 0x13b02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t426.length) := [(0x9fe36e9e128b8e2,3,38),(0x1bc0d2f5e3c79c4,13,25),(0x2e52fd43d80dc1a,13,55),(0x106680d2645680a,13,57),(0xa465d2340d77c22,13,59),(0x2b049f6a8c6f0dcc,14,35),(0x458ed65bb6a7a1e,16,56),(0xc72d77bb47667be,17,47),(0x9f05ad05385ceb0,18,35),(0x4b0f9509a316e3a,18,59),(0x1083d92772874f90,19,35),(0x2f8458c31a9d9ec,20,47),(0x3f18fab15c77ab4,21,47),(0x1a042b99c882b47c,22,35),(0xfa14019ddc04c6,22,40),(0x9e4f26b1337f140,22,45),(0x12b7d58ce0d3740,22,47),(0x5f9c5d0451cfb76,23,47),(0x30d1d5b5f87b59e,24,47),(0x5515f951e20ace,25,40),(0x1064ed90d7257b80,25,52),(0x1dad9278331e9958,25,60),(0xcd888c9973da94,27,47),(0x56924f51a601042,28,47),(0xce55920f0cf491c,29,35),(0xad378510823b1b2,29,43),(0x1de47c1e83565b6,29,57),(0x16a31d48d6315510,29,59),(0x8fe4f7a9457412,30,56),(0xea6aec00450822,31,40),(0x1174e013ce3079f4,31,56),(0x31128bddaa90180,33,47),(0x4c0d8b9dfe8cc1bc,34,43),(0x2097c1b3ea9ef332,34,45),(0x5e2483544917e1b8,34,58),(0x1b6e53687d94c95c,35,35),(0x137594441a9a292,35,39),(0x69caa1e9fc3d22de,35,51),(0x354afb09a947ee,38,54),(0xbaa3804e5d9da,38,55),(0x29cff024079dfc,39,45),(0x356e501d59e7da,39,46),(0x8999656b9b193e,39,51),(0x6d15727b5a39ce,39,53),(0x1963507c59f1255,40,45),(0x5d1bae62ebd325,40,46),(0x686426c59b6f0,40,54),(0xb15c8ec2429ff,40,55),(0x62966286d8c520,40,56),(0x21c2967fb381076,42,56),(0x673ffa6c83afcfd,43,49),(0x34d3ece784cb5352,43,55),(0x18171aa80eed56de,43,57),(0x2c14652ebca7aa4,43,59),(0x1e0a7e23215d8a2d,45,49),(0x10fc2bd6af7932a9,45,54),(0x7f03a2a87ffc04c,46,47),(0x15c2cbe92a9ff5c1,46,51),(0x3f4f2e502c3f4033,46,52),(0x13c39d3ea7358b3,46,60),(0x2425489773b483e9,48,54),(0x144b3ba7b3df5b01,48,55),(0x1568aac692ce5f46,49,60),(0x872f899d73b300f,51,53),(0x99ed3816d4bbdff,51,57),(0x1e35c48301db25d0,51,58),(0x2064e7fd1314d0e8,51,60),(0x1690b505f1bfee17,52,53),(0x7b9b0fbeee165e3,52,55),(0xcbea9993248a2cf,52,56),(0x41199e30fc45dd4d,52,58),(0x125b94f41516ad12,54,54),(0xf083a8819d4774d,54,58),(0xf8b30071cc86e3,56,57),(0x143465290617495e,57,57),(0x14a9832b87a5a449,57,59),(0x23ab9ba6baf24f24,60,60)]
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
theorem conclusion : AffineWireTree.Solves t426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N426

namespace W113Vega13.C00.N427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x703d9cc896f72f400710,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013b02]⟩,⟨2,0x59b3ef9a5647ff188348,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013b02]⟩,⟨2,0x24054c31319c99cfd10,0x110102000110,[.raw 2 0x35dffd7 12 0x13802013c01370133020708]⟩,⟨2,0x26cb2a9513a829fe9b38,0x110101000210,[.raw 2 0x35ddff7 15 0x138021e3c053a1e2d0126161a3c0b]⟩,⟨2,0xed4e4a94d5a36bb1328,0x1001010111201,[.raw 2 0x1f7757d 15 0x1e3c053a1e2d0126161a3c0b013802]⟩,⟨2,0x25b017068e2023866ce8,0x2110101010001,[.raw 2 0x35dddfd 10 0x13b0137012f06013302]⟩,⟨2,0x8fe9694c6d90a7a0eb8,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x2d7c7a55e3362d4d66e0,0x1001010201110,[.raw 2 0x1f77f57 28 0x133026e3c23375a34232f372d032946236e2208212c200e1d01c817]⟩,⟨2,0x56172e8e4b7f23e171f8,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0x452142781775bf6e3008,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x31ece2cccedad16fe188,0x110110201110,[.raw 2 0x35d7f57 25 0x5340a33052e052d052b0a22041e021d0210020d1415013c02]⟩,⟨2,0x3024e2b3fff1854c30a8,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013c02]⟩,⟨2,0x11ae66392d7ac190a268,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13602013902]⟩,⟨2,0x1f14709eeba38bf32ae8,0x10110201110,[.raw 2 0x3dd7f57 14 0x1340133012e06013c013b012b06]⟩,⟨2,0x317d4e79834f1162958,0x1001012111001,[.raw 2 0x1f7757d 12 0x13c01370133020708013802]⟩,⟨2,0x607f9483f92b3575178,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13c020131020704]⟩,⟨2,0xb4e73f542b90ee52a50,0x1001002111001,[.raw 2 0x1f7f57d 12 0x13c01370133060138020704]⟩,⟨2,0x2d8943b1e9041a740,0x1101001210001,[.raw 2 0x177ddfd 14 0x13c013b012b0601340133012e06]⟩,⟨2,0x400621872f2ba11a49c0,0x2111011000011,[.raw 2 0x3575ff5 6 0x13b02012c02]⟩,⟨2,0x235bdf7e07fee8b5cb8,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13c013b01340133012e0a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t427.length) := [(0x5eb6d774f3df9a0eba30,3,38),(0x2a88fa10bc58336477e60,13,51),(0x16af0547e89f5eeadaa28,13,52),(0x8b50231400e558039ca0,13,55),(0x12119c7ce8083a51ca798,13,59),(0xad09907bfd36222dc0,14,40),(0xd4e0006704980da35f68,14,56),(0x9df27fda8e890b2689d8,14,60),(0x112568b1160bc119394a8,15,55),(0x3076908bc898e70bb5d8,16,43),(0xafb738cde1878d798dd0,18,43),(0x434831c3a3e3053c9288,18,47),(0xf811a027a59886ba0388,18,56),(0x7abdd4267ce565c83250,18,60),(0x2f226893f4252fcb5660,19,35),(0x2851ea2ba6ddce33d78,20,47),(0x753d71e4462218b15858,20,51),(0xb78bd9c00467a6a9af70,22,35),(0x93614f6bd3d57b8a370,22,43),(0x10f83ea2505a784f90450,22,45),(0x3c64c0c3c4c922095eb8,22,47),(0x373d2938de69d30a2930,23,47),(0x98439cf31dcec114c2c,24,40),(0x83e0f5546f2ddfa65150,24,47),(0x4c19b7834f213d9db4c8,28,47),(0xbf550214c93a78bfc9c,29,40),(0x7c6f0fe94de667041db8,29,43),(0x1f29f11dd87ca172c010,29,44),(0x51492ebeb59db991e8a0,29,57),(0x7f35df606daefeb1e9b8,31,45),(0x4dccd69bbc5f89665710,32,52),(0x2b3aa3ab9c63d4c64470,33,56),(0x10d603394e378b4d2b08,34,38),(0x101b999d79c405cb32b60,34,43),(0x73d71c18a134f549b71f8,34,58),(0x2e99a1d813d258bde9a0,35,42),(0x2814d3baeba7f2e4fab50,36,45),(0x7abf498cb223075b6e8,38,49),(0xe80db919f9559066771,38,51),(0x16cb0aa93100d9c4b65c,38,52),(0x1c557055faa3f1ed5414,39,45),(0x1ee5fff975228edb9e48,39,46),(0x3e905935b08dcebd393,39,56),(0x4d8ce7d6534e5cd3b80,40,44),(0x1c3ae686e7b3f24d3efe,40,45),(0x174c2ba1c7359ca1003f,40,49),(0x4306dba3f50dd9470c2,40,53),(0x1c324f69f65064b51af5,40,55),(0x33df89fc6fc5c29feeee,40,60),(0x2db01e66b0506511ea4,42,47),(0x152c219c6053ac777b08,42,56),(0xbfcdd04945d87ee90e28,43,55),(0x1769bd90e9486a025f04c,43,57),(0x4ce53d8bea7cc13e92b0,44,45),(0xc39a688da2f2f000d478,44,46),(0xd2536a8eefb9451dc7e4,44,47),(0xaf1671cce6ab5a4563c,45,45),(0xc385b69f6e73015fd584,45,49),(0x2361f92110862d3534f9c,45,60),(0xc1e25c5898f50fca1fc4,46,51),(0x4b20a3f262b68c8cb1e0c,46,52),(0x7dd3718b01aee4a04384,47,53),(0x1ecdd66bbd59cbe53b8c,47,60),(0xb3ab01cfaf2d4a9ce8f,51,58),(0x1c5ce94425c583e6223ac,52,53),(0x4136f43309b33af68218,53,60),(0x12f3ba237263a0d3f2278,54,54),(0xf815e6f3beee885453e8,55,55),(0x15042313bb741a081a855,56,56),(0x182e0216bbb0a9d18654c,57,57),(0x10167aa3c0096ac9ebb58,59,59),(0x71262f5ec8fb368f1d38,60,60)]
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
theorem conclusion : AffineWireTree.Solves t427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N427

namespace W113Vega13.C00.N428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3993d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x53d8e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x1f85a,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c020704013a020904]⟩,⟨2,79224,0x1001010101210,[.raw 2 0x1f77777 19 0x1330205373c351e343c2f01280a210c1f5a0f]⟩,⟨2,23500,0x110101010021,[.raw 2 0x35dddfd 23 0xa3a0534052e052c052b0221021d0219040d1413013302]⟩,⟨2,38804,0x110101210001,[.raw 2 0x35dddfd 25 0x143a0a370535142f142d01291e230820061c08193215013302]⟩,⟨2,0x1a7dc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013602]⟩,⟨2,41575,0x110201010011,[.raw 2 0x35fddf5 27 0xa3a0534052e052c052b0221021d0219040d141301360133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t428.length) := [(24827,0,0),(50633,0,1),(49309,0,2),(50055,0,3),(50635,0,4),(50215,0,5),(49081,0,6),(50101,0,7),(50157,0,8),(50010,0,9),(50287,0,10),(50218,0,11),(49900,0,12),(24678,1,1),(51012,1,2),(50218,1,3),(48772,1,4),(49942,1,5),(51580,1,6),(50002,1,7),(49996,1,8),(50447,1,9),(49426,1,10),(49795,1,11),(49669,1,12),(24626,2,2),(50060,2,3),(51084,2,4),(50024,2,5),(48592,2,6),(50043,2,7),(50106,2,8),(49269,2,9),(50478,2,10),(50451,2,11),(50435,2,12),(0x11872f,2,35),(25162,3,3),(49822,3,4),(49997,3,5),(50630,3,6),(49939,3,7),(49981,3,8),(49869,3,9),(49604,3,10),(50329,3,11),(50049,3,12),(0x10f87a,3,13),(56648,3,38),(0x38ba6,3,40),(0x1a9bc3,3,46),(0x1e46e2,3,47),(0x52b20,3,53),(24695,4,4),(49754,4,5),(51192,4,6),(50006,4,7),(49788,4,8),(50191,4,9),(49840,4,10),(49615,4,11),(50341,4,12),(25075,5,5),(50182,5,6),(50017,5,7),(50124,5,8),(50423,5,9),(50023,5,10),(49879,5,11),(49563,5,12),(24548,6,6),(50026,6,7),(50140,6,8),(49137,6,9),(49872,6,10),(51119,6,11),(50543,6,12),(0x1ecc02,6,46),(0xadf5d,6,56),(24996,7,7),(50024,7,8),(50109,7,9),(50087,7,10),(49958,7,11),(49979,7,12),(0x73b4f,7,25),(29551,7,40),(0x3d17d0,7,45),(0x1fc1eb,7,54),(0x42a73f,7,58),(25059,8,8),(50383,8,9),(49989,8,10),(49847,8,11),(49557,8,12),(25367,9,9),(50453,9,10),(49814,9,11),(49022,9,12),(0x10a389,9,45),(25164,10,10),(49411,10,11),(49851,10,12),(25116,11,11),(50378,11,12),(25801,12,12),(0x39f3be,12,35),(8923,13,40),(0x5faa0,13,44),(0x20e9c,13,55),(0xfe174,14,35),(0x30851,17,51),(0x61743,19,35),(0x90f22,20,35),(50710,25,40),(0x367a8,25,46),(0x93a73,25,48),(0x78e5e,25,52),(0xa5b03,27,51),(0x56827,29,43),(0x1054e7,29,58),(0x2db53,30,51),(5804,31,40),(0x1098bd,31,58),(0x54066,32,51),(0x9e5f6,33,51),(13725,34,43),(31518,35,42),(0x46eb6,35,44),(0x1402a8,35,45),(0x14830e,35,47),(0x6498f,35,56),(0x24b715,35,57),(0xda686,35,58),(308,38,45),(32509,38,51),(70062,39,45),(7270,39,49),(17310,39,53),(79095,40,43),(57548,40,46),(30646,40,49),(56326,40,53),(20615,40,55),(0x7a28c,43,46),(13668,43,54),(0x4d456,43,55),(0xd645c,43,58),(0x7121b,44,44),(0x112920,44,47),(0x9cddd,44,57),(0xc74e7,45,45),(96670,45,46),(0x9c253,45,48),(0x69aa5,45,53),(19954,45,54),(0x147593,45,56),(0xf3a87,46,48),(0x121aba,46,52),(0x3ff8a,46,55),(0xd4b06,46,58),(0x125620,47,55),(0x6d59f,48,48),(0x8bbda,48,53),(0x3ae8e,48,56),(0x683da,48,58),(0x33e0f,51,56),(0x2aac15,53,58),(0x115dd1,54,56),(0x15b771,55,57),(0x1f605,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1909,![7,0,-7,-9,-8,11,-18,2,11,31,13,-17,-40]),(735,![21,-33,33,-4,-30,-5,40,-1,-5,13,-10,-15,-3]),(533,![0,37,-24,35,-19,11,40,-5,11,6,-37,31,-33])]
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
theorem conclusion : AffineWireTree.Solves t428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N428

namespace W113Vega13.C00.N430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2ad3e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x2218b,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13902012d020c020106]⟩,⟨2,0x23382,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012d0223020c020108]⟩,⟨2,0x1bff9,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c0205391e341e33052d01280c1d081b020e3711]⟩,⟨2,54734,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,17439,0x1001210100110,[.raw 2 0x1f777d7 29 0x193901963402c53301af2f192d042a01283c1d28180a0e029315013702]⟩,⟨2,79349,0x110101000210,[.raw 2 0x35ddff7 25 0x138020a3a0a3705350a330a2d052c021a0419021602121415]⟩,⟨2,96485,0x1000210100110,[.raw 2 0x1ff77d7 12 0x1340133012f060137020904]⟩,⟨2,0x1e71d,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,2839,0x1110210001111,[.raw 2 0x15f7f55 10 0x12d020c020106013902]⟩,⟨2,50432,0x111211000011,[.raw 2 0x3575ff5 21 0x5391e341e33052d01280c1d081b020e3711012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t430.length) := [(851,0,0),(1903,0,1),(2978,0,2),(2148,0,3),(1533,0,4),(1952,0,5),(2043,0,6),(1614,0,7),(2085,0,8),(1826,0,9),(2483,0,10),(2315,0,11),(1847,0,12),(1441,1,1),(837,1,2),(1925,1,3),(2998,1,4),(2114,1,5),(2528,1,6),(2167,1,7),(2404,1,8),(1983,1,9),(1581,1,10),(1887,1,11),(2572,1,12),(1475,2,2),(2449,2,3),(1551,2,4),(2135,2,5),(805,2,6),(2644,2,7),(1821,2,8),(1728,2,9),(2552,2,10),(2273,2,11),(1940,2,12),(1074,3,3),(1925,3,4),(2104,3,5),(1747,3,6),(2122,3,7),(2034,3,8),(1790,3,9),(2220,3,10),(2117,3,11),(2148,3,12),(0x19bcd9,3,57),(1358,4,4),(2097,4,5),(2406,4,6),(1909,4,7),(2454,4,8),(1393,4,9),(1856,4,10),(1890,4,11),(2844,4,12),(977,5,5),(2140,5,6),(2006,5,7),(2032,5,8),(2258,5,9),(2037,5,10),(2222,5,11),(2013,5,12),(1578,6,6),(2049,6,7),(1961,6,8),(3361,6,9),(1432,6,10),(1772,6,11),(1610,6,12),(834,7,7),(2250,7,8),(1476,7,9),(2376,7,10),(2200,7,11),(2239,7,12),(0x17805e,7,52),(1106,8,8),(1713,8,9),(1941,8,10),(1886,8,11),(2611,8,12),(1882,9,9),(1841,9,10),(2057,9,11),(489,9,12),(1143,10,10),(2112,10,11),(2205,10,12),(1069,11,11),(1881,11,12),(0x445fe,11,55),(1769,12,12),(0x846d01,12,35),(0x33f52,12,45),(80097,13,18),(0x49738,13,44),(0xf35a9,13,51),(86375,13,52),(0x29523,13,55),(0x37267,13,57),(0x194ef,16,25),(0x34373,16,45),(0x91d92,16,51),(0x4f8d6,18,35),(8907,18,45),(0x8bf0a,18,55),(0x1e5bd,18,56),(0x6023b,18,58),(0x198a1,22,43),(61628,22,45),(0x26dc4,24,52),(16837,24,57),(9703,25,40),(0x3d1fd,25,56),(48950,25,57),(0x1a8159,29,35),(0x39e0f,29,43),(0x77828,29,52),(83881,29,55),(49893,31,52),(0x360567,34,35),(0x536c3,34,43),(0x19f5ce,34,45),(0x106b93,34,58),(6317,35,39),(28975,35,40),(0x3078aa,35,45),(0x1a9fd,35,47),(0x4b4c8,35,51),(0x11defb,36,43),(0xeafc0,36,45),(0xdb384,36,56),(0x80aed,36,58),(44832,37,55),(12019,38,55),(16108,40,43),(4395,40,45),(38013,40,46),(52563,40,56),(17179,40,58),(0xc7a15,43,44),(0x1593b2,43,51),(0xa8237,45,49),(0x21b62,45,51),(0x9fa81,45,52),(0x593bd,45,54),(0xc49f8,45,55),(0xe001e,46,51),(81534,46,52),(50357,46,57),(0x51f0d,47,49),(0x1327d2,47,55),(0x44d8a,47,56),(0xacd99,47,58),(0x5bdee,49,52),(0x83c40,49,57),(0x98a5e,51,57),(0xa2e9d,52,53),(0x7f7cd,52,56),(0x404df,52,58),(0x1d9f9,54,55),(0x10a27e,55,55),(0x46b51,55,56),(0xe4983,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(660,![4,2,-15,0,9,-13,9,6,-8,40,-14,9,-11]),(1424,![8,-27,10,-2,-28,-3,15,-5,-10,40,5,-5,-33]),(117,![9,-25,40,10,-19,2,-33,3,-2,-29,21,8,3]),(1207,![3,-6,0,0,-11,0,9,-4,-15,40,-7,14,-36]),(2390,![36,-14,-40,0,18,12,-11,32,-6,12,-14,-13,7])]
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
theorem conclusion : AffineWireTree.Solves t430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N430

namespace W113Vega13.C00.N431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36d107ad13f1706bc66e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x17b494e6e995470c02f2,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c0205391e341e33052d01280c1d081b020e3711]⟩,⟨2,0x2a8afcb4837e0043342,0x1000100210100,[.raw 2 0x1fdfddf 23 0x12f02053a05391e33052d01283c230a1f0a1d020d1e13]⟩,⟨2,0x207272801242d2001ac,0x1101210000,[.raw 2 0x3f5ddff 31 0x13902193a0a370f2f192d052c50230c1a02190216021210100a0e060d3c1b]⟩,⟨2,0x46163b776b54fff4744,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0xc610ca2a738054aed30,0x1001210100110,[.raw 2 0x1f777d7 29 0x193901963402c53301af2f192d042a01283c1d28180a0e029315013702]⟩,⟨2,0xa159b205361de64df20,0x110101010201,[.raw 2 0x35dddfd 19 0x5373c351e343c2f01280a210c1f5a0f013302]⟩,⟨2,0x75119e87fefe39a7a88,0x110101210001,[.raw 2 0x35dddfd 36 0x5ee3702c5350a94340af82f642d042a152910e6232821282003ae1c281911ca19013302]⟩,⟨2,0x74d2b7edd16a95309f8,0x110101010021,[.raw 2 0x35dddfd 23 0xa3a0538052f052e052d052b021d0419040d0f13013302]⟩,⟨2,0x47746376b94a43ffc8,0x111011000211,[.raw 2 0x3575ff5 10 0x1350134013306012c02]⟩,⟨2,0x3caa2590e66cb8acd70,0x1110210000111,[.raw 2 0x15f7fd5 33 0x143a05340a330f32232f192d021f041d02180610040e0c0d281901390137013306]⟩,⟨2,0x10326d23b691058a58c,0x1001001110210,[.raw 2 0x1f7d5f7 25 0xa3805360a350f3305310f2c0a23021d0619020d1415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t431.length) := [(0x539b0d9344d778aeff0,7,40),(0x1c8573034d49b5b7f368,13,16),(0x12399ffb18e7536c5c84,13,18),(0x47e842867502498e7e6,13,40),(0x1036d8f31a788873a7e,13,41),(0x2c51733b6f059329f228,13,44),(0x2bebf99372b85b1db9b2,13,47),(0x39b17edb91bd57978efc,13,58),(0x1b49b9c6b6a5f946d3c8,14,14),(0x628649670139eaf61c88,14,35),(0x1de893a7a5e86f94dcb8,15,25),(0xc08d1105be50a742174,15,43),(0x1ff0051ff7665912479c,16,43),(0xec92b7d2839fd4d6216,16,46),(0x3d7def5ebc4f7726a70,17,25),(0x498a9720b3eae21d6930,18,35),(0x11ed2e2f83bd313d28da,18,55),(0x12fbb37621dba0a2a848,19,35),(0x1662aaf5941e1a242e4,20,35),(0x24bad6ef2cd1575fe268,20,51),(0x1393fd4c5da4fb9afce2,21,56),(0x1393fd4c5da4fb9afce2,22,45),(0xae605fbcd57e9adc054,23,25),(0x3915e5fb75ba0b26a4d8,23,35),(0x5b201fe77c84a11dce94,24,43),(0x91e15575addd813078c,24,58),(0x7806d8cfd2672a2a734,25,25),(0x221c3087bc0abcfbc60,25,33),(0x1bb7f82780c5812b63e,25,38),(0x2ca60dbb511e03cc4b34,25,44),(0x5433f43c0c60465c2e28,26,58),(0xb3132eee6d547148244,27,45),(0x11b3944a21b69c542d0c,27,51),(0x5677a428099822decb42,27,57),(0x1ccbf71c38afee5f11da,28,51),(0xcccd2f2ba5aadf8c60c,29,35),(0x1d2faab32b11663906fa,29,43),(0x72435d118a028d1e201a,29,52),(0x3469b6091ff2ad674590,29,57),(0x724c31a69dbf01c9f14,29,58),(0x291690d8808feb0b67ca,30,45),(0x2583a2279fc0b74d29e0,30,58),(0x3298f130dde93359c58,31,31),(0x9cb8908d0234a329ec,31,39),(0x154f8fb315931173d12,31,40),(0x3a573f0b85d8c1161dd0,31,52),(0x76cf390a394c0a9326f0,32,47),(0x65bb341ad6d7c31966f8,32,58),(0x20094712d9dd9a11a498,33,43),(0x216a077c5d87526a2476,33,47),(0x4fe66d150d1a81c86de,35,38),(0x239f78e752c92d8ac0c,35,40),(0x12e7152964ad329a0688,35,42),(0x280557dbab4925059c2,38,44),(0x91f43c12fccae1fbd0,38,47),(0x50a31fb1a4eba2641c0,38,51),(0x57e4161d218bc29a86,38,58),(0x590ec295c0807027742,39,45),(0x5bac2749226c7ab5b18,39,49),(0x70c9fe9770d58788cea,39,51),(0x299113a3de2cd98443f,39,53),(0x5674a393fa5f5641462,39,57),(0x3dd1de0a28712ee724c,40,43),(0x3bcbb3e8f0ded1617ac,40,45),(0xa17c2c3e0a36229c627,40,46),(0x4c82391a0c215020694,40,53),(0x9169e49130370cbe7fa,40,55),(0x5cf275bc0c61f805112,40,56),(0x662345005fd51b31208,40,57),(0xdbc0e05ee25f8fe8483,41,51),(0x3746c5c19874c95a588,41,57),(0xa84ef0676b1dd1534fe,42,45),(0x101fec6e22e1cfd6c37,42,51),(0x39ba33b57ce096ea35,42,56),(0x1006853d39af4c22de,42,57),(0x3df72d7b5d4e4caed20d,43,55),(0x1f022f595f49b958d07,46,52),(0x35a9d1bf02e6da7e9f80,52,57),(0xb1a0aa5b6b63300c0687,53,58)]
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
theorem conclusion : AffineWireTree.Solves t431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N431

namespace W113Vega13.C00.N434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2b89705c34786e83ef8c84,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xce282a1c63c96f51f5bda,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13a020a3905350a23021d021c0413020d0f0f]⟩,⟨2,0x149fa28ffa5c9a846294a,0x1001010201110,[.raw 2 0x1f77f57 36 0x1330205ee3702c5350a94340af82f642d042a152910e6232821282003ae1c281911ca19]⟩,⟨2,0x50b6b040620411c8bc38c,0x1001010101210,[.raw 2 0x1f77777 19 0x1330205373c351e343c2f01280a210c1f5a0f]⟩,⟨2,0x2e1667a5d0642439a18d8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013802]⟩,⟨2,0x8dc1ab6223e7d1734c760,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013202]⟩,⟨2,0x5d59cfb61ae79693e37ec,0x110101020110,[.raw 2 0x35ddfd7 25 0x539053505340f310a2f052b021d02190218040d0f15013802]⟩,⟨2,0x3ab6d4493feabb9a85180,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013801340131020908]⟩,⟨2,0xe9897cb08714ac1797932,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0x4ca7cf81beb1953af7a4a,0x1001010120110,[.raw 2 0x1f777d7 25 0xf3905351e33192f0f2b041d041b061904180c0d2815013702]⟩,⟨2,0x159f3d9a3466fd6ddbe46,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0xf11d944303ddcf422b48,0x110101001210,[.raw 2 0x35ddf77 23 0x1310205380a350a320a2f0a2d0a2304190418020d1913]⟩,⟨2,0x983420de8f424f7129dbe,0x1000100210100,[.raw 2 0x1fdfddf 19 0x12f020f39053805340530021d0412040e0a0f]⟩,⟨2,0x14f3a50a438038ccc49ea,0x110201001110,[.raw 2 0x35fdf57 23 0x13102053a19380a3405320f2f0525061d021b02181913]⟩,⟨2,0x103e74cc16b9c3b9b2a24,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x223eda7af92b9f87c9f34,0x110101010201,[.raw 2 0x35dddfd 19 0x5373c351e343c2f01280a210c1f5a0f013302]⟩,⟨2,0x230b79bfac384689bdb7e,0x1001010211001,[.raw 2 0x1f77d7d 31 0x138021939193464314b2f192b042a01270196230a200a1e1e1d0a1901af19]⟩,⟨2,0x73c356036445c14db0300,0x1001210110001,[.raw 2 0x1f775fd 23 0x53a19380a3405320f2f0525061d021b02181913013102]⟩,⟨2,0x257f76af7259eea7133a6,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13202013901370136020b08]⟩,⟨2,0x2c7051bc5970523dfa310,0x111011200011,[.raw 2 0x3575ff5 10 0x1340223020906012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t434.length) := [(0x84d269fc7b7e938f2d5a8,13,13),(0x47d5504fc0a7f6f064888,13,14),(0x75142e7edcfc2310bb57c,13,18),(0x1379b18b2fc1f9273a9fc,13,32),(0x4179aad68026a35d735ac,13,33),(0x331aaab711ce528bdfd1f4,13,35),(0x9006d684a2854df5125b8,13,44),(0x16e41b3fdfe861ce0b9b28,14,16),(0x63e6e72f83770e9feebb0,14,22),(0x1ac5a40b687dd405d1f954,14,25),(0x9c224fc9724a138c1cc98,14,26),(0x15a58010d369ef98be3d0,14,32),(0x516e02e3baec60d1c5b10,14,33),(0x3dce823fb724086da9d0c,15,49),(0x18f0d9a7d41ec1a7d31d5a,16,49),(0xd65c3ede77c9dae92da2c,16,53),(0x37e30ffd8adbd038a56a8,17,47),(0x95ac7c319e3da6b252ba,18,38),(0x7f740f6cbfb8d0ea4602a,18,43),(0x1145e4e10ce6f9e8fba78,19,25),(0x864133c5c102bf7761696,19,47),(0xbfbd62ea52ba6657062a8,19,53),(0x1b7e60e73806e87cce1ec4,19,57),(0x17eeceb815850753fdba9c,20,35),(0x142b23a6ffa7410efeb3de,20,57),(0xa403b6939be5a0d4f544,22,43),(0x65c0fe4bcf3b59fa7abbe,22,53),(0x4a0517d0e5b90616818ba,23,43),(0x5f5b04cb55067f4edd98,24,25),(0x2d59385082de795a610438,24,35),(0x1d9ba3205be39c09009e4,25,25),(0x346b2fd060d937f007f92,25,50),(0x16c78782111055026cadbc,26,35),(0x394ec89b92957f9d7b50b2,26,43),(0x2286177d387e645e22428a,26,51),(0x74f2c4be9b9344d6a0a02,26,56),(0x1c045e8f39c61b324b997e,26,58),(0x4e93bcec0c4bdb58b222a,27,52),(0x239cf5bf7c0062c6aba2f0,27,57),(0xfa15eb836dfd28e825900,28,29),(0x37f079d063fba6b63e4b98,29,29),(0x26661bcbe1c5c473c2ac,29,42),(0x46817abc4eab71b6a894c4,29,48),(0x205c61f88a89c48bf8dc30,29,54),(0x1ca2070a862516bac53b80,29,57),(0x5445533a1f776023d0dfe,31,45),(0x40641b6e99a3fcad6253c,32,47),(0x2d2f372567c41957d3a892,32,49),(0x2cff8b1475b7bea99ccfc8,33,35),(0x8d20444c743adf4c96564,33,43),(0x366c828921e8d3aeeae8,33,57),(0xd459370c8f8135bfb4e2c,35,38),(0x12ec9f476a630ba2f83e92,35,41),(0x162f71fb80f3c62fcb95e,38,49),(0x2d547763faade15dc3b2a,38,51),(0x9ba889089d75b42497197,38,58),(0x16a7d20d6eee67dab1c38,39,48),(0x475144d487c0c3aa578,40,43),(0x11ae0dcf91fbe1c29d0ed,40,45),(0x135b6a02cb4fcc3c2536f,40,48),(0x234cf5be91ed16b1c3864,40,55),(0x75a45031c1304b414225b,40,56),(0x6865cef679758b30e1af,41,43),(0x128b04553aa7f01b85031,41,49),(0x59cbd92571a0704c16d02,41,51),(0x53bd35c015f72be054eaa,41,53),(0x10e866bcb8df175e7e5083,41,58),(0xd3b96d7ac33065cd62d7,42,43),(0x21d18c42bc7789574e764,42,48),(0x2d44802e1da00565e3740,42,50),(0x52308d3cd908f3c1bbeed,42,53),(0xa7caef77d1d156eebe6a5,50,50)]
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
theorem conclusion : AffineWireTree.Solves t434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N434

namespace W113Vega13.C00.N435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xab8537dc81f157dcea4,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390136012d020c08013a02]⟩,⟨2,0x7e67898599e91b80afe,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013a02]⟩,⟨2,0xa0064d8609d2efbacee,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0xa1cddfc31caeb47b468,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x151aeb1670886e439c64,0x20110101100,[.raw 2 0x3fd775f 12 0x1390136012d06013a020c04]⟩,⟨2,0x828190ae2bfedffb36e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013802]⟩,⟨2,0x14ffdf0a12a2602e23a,0x110101020110,[.raw 2 0x35ddfd7 25 0x539053505340f310a2f052b021d02190218040d0f15013802]⟩,⟨2,0x694d88ce5caec972be,0x1000100210100,[.raw 2 0x1fdfddf 23 0x12f02053a0f3905380a3405330530021c0412040e0f13]⟩,⟨2,0x7e0063a172f8327e918,0x110101001120,[.raw 2 0x35ddf5f 14 0x13102013a013801340133012f0a]⟩,⟨2,0x262ee02c71d210a71ea,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0xc381f0c071375558eac,0x1001010101120,[.raw 2 0x1f7775f 15 0x13302013a01370134012f0201020b]⟩,⟨2,0x1a64dbea82bcea58004,0x1002010101110,[.raw 2 0x1ff7757 10 0x13302013a0136012d06]⟩,⟨2,0xb56959dc7f42932f9e,0x1001010120110,[.raw 2 0x1f777d7 25 0xf3905351e33192f0f2b041d041b061904180c0d2815013702]⟩,⟨2,0x142c5b1554f44d7b7f38,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0xf3ff7f31cc4e415a614,0x110101210001,[.raw 2 0x35dddfd 36 0x5ee3702c5350a94340af82f642d042a152910e6232821282003ae1c281911ca19013302]⟩,⟨2,0x33953f8a4f515fb25fc,0x1001010110021,[.raw 2 0x1f775fd 14 0x13a013801340133012f0a013102]⟩,⟨2,0x77b19b981aa55eba276,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802013102]⟩,⟨2,0xf33ff58eb6a375b7f8,0x110101201100,[.raw 2 0x35ddf5f 20 0x1360131012d022308013a013801340133012f0a]⟩,⟨2,0x26734ea9de4446ffef4,0x112010001111,[.raw 2 0x35f7f55 10 0x13a0133012d06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t435.length) := [(0x55ef6ab66724f9dfac00,12,14),(0x57c42873ef34e6189c0,13,13),(0x10cf1eea21394351cb54,13,14),(0x1d23ce48734a6fa71474,13,49),(0x21f21f1b88437ffe0c56,13,55),(0x6b4883b579d366cc330,14,16),(0xd18bab07b91402ee4c,14,22),(0xc3e5d01111390a0f11a,14,56),(0x199d1c2dc7deeef6aaf0,15,44),(0x18d9548ea227bf250cf2,16,43),(0xbceade1bbd0d7807474,16,53),(0x877b4a2915a6992ea88,16,57),(0x16ba611196f124993802,17,47),(0x25106bda6e44a4287bc,18,38),(0xed2776a005dd1e82924,18,53),(0x26348a6fdacc60d47c2,18,57),(0x1a877e2f3fea87c97696,19,43),(0x165f020c245ab07a35c,19,45),(0x18243588423dc1bc2ed4,20,43),(0x4a7039ec711320eb94e,20,53),(0xa22e1e76c3f49e2a2d0,21,45),(0x16908ddde5c6ebf2ee0a,22,47),(0xb2e9d4e8fffb889428a,22,56),(0x15b5b54bc8135f867228,23,35),(0x7db28d84a69e74f0d6f0,24,35),(0x304ad8900d3de0f3d7c,24,47),(0x102e721c4d6a0c905cb4,24,57),(0xa07f6cc64807cc46ab8,25,43),(0x14b390cdbd0e38f0daa0,25,45),(0x1b6cc6fb55b74a73e6ea,26,43),(0x1f39f31cd1b343fc45e6,26,47),(0x5d5d943c4bcf4a0db1a,26,51),(0x24dcb53f839194b058e8,26,56),(0xaeef42cee0ab13c0f36,26,57),(0x5015adf2edcf1ae6e96,27,52),(0x2252ddb1b8753ccacdee,27,54),(0x2fb688ba5e1bf03b7976,28,45),(0x8a8b9d1fcbef2922b6c,29,29),(0x65fff5488aaee5efc8c,29,48),(0x8307457ba8475aa7928,29,53),(0x4b99af98a036603ee432,29,54),(0x5ee8a9377fcba273896,30,52),(0x6d26e798ea83e21e342,30,57),(0x3629eb3218404a8d79c4,31,43),(0x5e9d265c940a70b454a,31,49),(0x2363e904a2d02a6e4292,31,52),(0x2b69d977f2df7553a344,31,57),(0x397c5b85baba9f0d96ec,32,45),(0x20ca0012e3c44aa6c30a,32,47),(0x2b16ae5175d029f0a248,33,49),(0x1d538bed31553de0e90,35,40),(0xb481d38e82505757a5e,35,41),(0x1b11d67a6aff5ad3bcf,38,44),(0x5788f57fa9513a875cb,38,51),(0x3888e30b23735556d6f,38,55),(0xae2500a7b1727f143d,38,56),(0x8a2cda2d7e910a1f2f,39,45),(0x15a20e949ee9b78b8c7,39,48),(0x118a2dee01ab4872591,39,51),(0x77edf4178fb6564be48,39,54),(0x775d21d0f4edb54bdee,39,57),(0x1abae1cb5eee3d597bd,40,56),(0xa116acc7f3dd2bff46,40,57),(0x6d5bcb613a47115aec,41,45),(0x4fd3f2cf8ede029c521,42,45),(0x309d8e778f652b6452,42,47),(0xdd10e332636664f53f,42,51),(0x3789d9f95d167155539,42,57),(0x8f4555713c16bd3d927,47,47),(0x6f26fec27e521c21649,48,52),(0x5ac672d49261ad59b807,52,53),(0x4616c9d402c4f89716f1,54,54),(0x2575e520494a84be2a09,55,55)]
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
theorem conclusion : AffineWireTree.Solves t435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N435

namespace W113Vega13.C00.N437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc03e3e696b7a418e60c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x4444d03ed1832871fa6,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0xc08e796704439beb06,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013801340131020908]⟩,⟨2,0x4e8a337bba85aec2bca,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013802]⟩,⟨2,0xf29913f737858d276a,0x1001210110001,[.raw 2 0x1f775fd 23 0x53a1e380f340532142f0525041d041b02181e13013102]⟩,⟨2,0x3e1700d408a80c47f5e,0x110201001110,[.raw 2 0x35fdf57 23 0x13102053a1e380f340532142f0525041d041b02181e13]⟩,⟨2,0x29a1a8cbff9122c7928,0x112101010001,[.raw 2 0x35dddfd 10 0x13a0135013406013302]⟩,⟨2,0x2e100f861f85f005294,0x1002010101110,[.raw 2 0x1ff7757 10 0x13302013a0135013406]⟩,⟨2,0x199fa91efa6a51fe07e,0x1001010201110,[.raw 2 0x1f77f57 36 0x1330205ee3702c5350a94340af82f642d042a152910e6232821282003ae1c281911ca19]⟩,⟨2,0xdbaaf32c49857db674,0x110211000111,[.raw 2 0x35f5fd5 27 0x5350f3405320a2f0221061f021e041b0219020f020e2317013a02]⟩,⟨2,0x79415a7ff027534812,0x10100211100,[.raw 2 0x3ddfd5f 12 0x12e02013901340133022308]⟩,⟨2,0x3bed4f5ed673f2d7e6,0x1101011200011,[.raw 2 0x1775ff5 12 0x13901340133022308012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t437.length) := [(0x158ccded93ab74d6374,12,13),(0x5c3853d745bc619b028,13,13),(0x12051132f30808e4ea4,13,14),(0x212ca3ffafe1cce8400,13,35),(0x2d7939c075443e41ff9e,13,44),(0xaef3b460870e19097de,13,55),(0x65d4ba42c049c4f845c,13,57),(0x2f69738dc3a9cdd4f22c,14,35),(0x966943bd88b6f7ff112,14,51),(0x11b4994dccfc9195ef04,15,35),(0x9a58f6fb416181f8782,15,44),(0x3e6384fc3c6008ed0fe,15,49),(0x86d7871c741cfd10028,15,55),(0x82848764eb7eb177f92,16,49),(0x9deb028406e8fef7334,16,51),(0x5b1464e3e9889f63a0,17,43),(0x1d1b10ea00a8380adc0,17,45),(0x2b3ffe2c8243307b436,18,43),(0x8aa059ae0c4803c1298,19,35),(0x3f8eb089823f1c95994,20,35),(0x5b87b888601f33c7534,22,45),(0x11aaa703ba46a6af31d4,23,35),(0x7fb43842893d3a16bc,23,43),(0x41f4862abf0e4eb6dc,23,46),(0x34b1ebb75a74b10b57c,24,43),(0xbc198fce0e019b1f502,24,45),(0x18750e4304432e8e50fe,24,58),(0xb175093eac36e2e7fc,25,39),(0x98480b662a8bc82424,25,47),(0x8c0a5834f7fa11d7dda,25,52),(0x1687f258ee3456285908,25,58),(0xd653888a46a659d9638,26,35),(0x32d0828cdcaa101783c,26,43),(0xbd5f2ad5dfb5418dd26,26,45),(0x35036affd8d3bd82296,26,47),(0x55a21ed4b201e1a06c4,27,45),(0x18e5a90bfdaed6288bca,27,52),(0x499ee360056404110d2,28,45),(0x1de34768fb68d71fc74,29,29),(0x643afcd394a2d314d28,29,48),(0xd9f113d73770ec41ffa,29,52),(0x35abd1333a288544444,30,49),(0x5ff4b0ac31c00c967da,30,52),(0x1068f67c00d448676b6,31,43),(0x9932afece7e1fab7f52,31,47),(0xc330a1656d5026e847a,32,47),(0x143b232c53bcbd3fa806,32,58),(0x26d1edecee422c1c7390,33,35),(0x317912cff031f8b89c6,35,38),(0x8b7685065dca6de5e,35,39),(0x2145b8e435624b8169e,35,40),(0x24e981082e1dd1e47ec,35,41),(0x2adf79d2a10d370465,38,45),(0x496d1a493d64fefcf2,38,50),(0xdefdd6e097e889f679,38,51),(0x48de71f0bb4172a4ce7,38,52),(0x2c0145e39ab2273f613,38,58),(0x188116e700e7c74523,39,46),(0xda63509323773d0614,39,51),(0x2ab59539ee960ddb899,39,53),(0x1d6835f56d5ce9134e3,40,45),(0x735e960af6b25b9e99,40,55),(0x52f6fa6ec668f63b5a,40,56),(0x5e34c538e5dae4d2f6,42,45),(0x2d4df83f489447d224,42,46),(0x15041a739cfadecb94a,42,53),(0x120f60b17459f090e8ee,43,44),(0xa15bd09152de398b3e3,44,44),(0x13f428ca657191138d6,45,45),(0x105b0f5a366883229290,45,53),(0x134a1fe4cbb9739d6467,46,52),(0x62f61a129a400769da4,46,54),(0xe2f2562c30aef78dfc5,46,58),(0x840cbbf4b70a6cb2f9c,47,56),(0x133149832903fcad405,48,48),(0x189121f9941b79b8e39d,48,52),(0x379bae65d6248f676e9,48,54),(0x1ee9288b9368bcf9e79a,49,49),(0x3580766c763886ffd917,53,58),(0x8596923065946e3d3b9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N437

namespace W113Vega13.C00.N439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x661ae7ede4f050da13eaa1e,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053b0f3a053805350a330530041d021b040e1913]⟩,⟨2,0xd2a0afaedf5992247b57886,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b0201390223020106]⟩,⟨2,0x72a74ae627ee5da2a026e1a,0x110101210001,[.raw 2 0x35dddfd 27 0x7d3a7d3701963402932f0429012802ac230a1d641c039013013302]⟩,⟨2,0x2ba64f7d55b994eaa83c606,0x110100201110,[.raw 2 0x35dff57 12 0x131022204013a0138013606]⟩,⟨2,0xb48f75d8fc3653912f18cd4,0x1000100210100,[.raw 2 0x1fdfddf 25 0x12f02053b05380f340a3305301e23041d021c040e1e031415]⟩,⟨2,0x32dd72f66ee4fe32096aa98,0x10210101100,[.raw 2 0x3df775f 8 0x13b020139020104]⟩,⟨2,0x614db33e8274e270b0bf37e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602013a020304]⟩,⟨2,0x3b8ce051f254827a369fc26,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020304013a02]⟩,⟨2,0xeb3af4d569225847d6c1a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802013102]⟩,⟨2,0x5439f00e01ed54bfc35cf5a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013802]⟩,⟨2,0x2c04e44f14e7e995bf0b352,0x1001010101210,[.raw 2 0x1f77777 21 0x133020f3a05371e352d2f012804210c1f061d3c11]⟩,⟨2,0x68c184ae3b18a56006f5e26,0x1001010201110,[.raw 2 0x1f77f57 27 0x133027d3a7d3701963402932f0429012802ac230a1d641c039013]⟩,⟨2,0x1adf3fdce303ca12d2fa7f6,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0x18773850b4fbad8e0726726,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020104013b02]⟩,⟨2,0x31e9efe62f50ffba19a54de,0x1001012110001,[.raw 2 0x1f775fd 10 0x13a0138013606013102]⟩,⟨2,0x27670ba99911fbdb75a015a,0x110012000111,[.raw 2 0x35f7fd5 8 0x13a020136020304]⟩,⟨2,0x2e7c6a0a57754c7471b2de,0x111011200011,[.raw 2 0x3575ff5 25 0x53b053805360f340a330530052d2823061d040e1415012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t439.length) := [(0x148ff3c048e4a032456c0,12,38),(0x3db62295a89d47e35bc830c,13,16),(0x4aa604c76c97de363c68288,13,22),(0x6478cddae93ebf6bed98aa,13,40),(0x997801db264ef1cd0c93132,13,44),(0xe8d75e39bfe7df518249c92,13,56),(0x211b6e55381928aa6dbb238,14,14),(0x3df7d65c823096dc2b4dbc,14,22),(0x1d6ab797126252246a30eb8,14,35),(0x484d30ca12f14a27394ce2a,15,44),(0x29c9ee98baf6de6d74e91fa,15,49),(0xa867700d2109d74cb3697a,15,55),(0x1578c3b85307b87dcd574dc,16,24),(0x43b8df9a99c5392bf5b9e8,16,38),(0x29729fd2015d2ec2bc00c0c,16,43),(0x524faa971c702a91c7c0f28,16,53),(0x81f0ec398e5aac9d023af84,18,35),(0x91c04313c787b7b05c64ebc,18,43),(0x8088f7c882cde85e1384408,18,47),(0x15465b2e3332309aceed97b4,19,43),(0x23f6cdd17f0b5b099f99dde,21,57),(0x3761f2015e112734901f9a4,22,45),(0x8560c58f099e36d78d49c90,23,35),(0x14222d0189d1845bcfbefcc0,24,34),(0x448e5df4c0b450eb72fa7c44,24,35),(0x3575cfa21406a3033c25f98,25,25),(0x67a24c9f62b2456d37be9d4,25,43),(0x962f9a75608597a8db8fa48,25,48),(0xf682a285c2133f29a8adeca,25,57),(0xc7bbb80b960385cf147f964,26,43),(0x35bb6d480125cc6abc26ffa,26,51),(0x8280dc1121fc98bc2a7cedc,27,52),(0x605120e4c64fdfa1e681cb0,28,47),(0x1798188191af157bc135311c,28,57),(0x2a87d77a531f8004fb958ac,29,29),(0xd97df7b758d4c503945900,29,39),(0x37db99ceda1701717adfd0,29,42),(0x9b3ab1a143cdefc3a80f50a,29,49),(0xa9efae6e69078a16550dca6,29,52),(0x3d23f8db3af8648f20c5126,29,54),(0xcf85f07e96c6409b43ce108,29,59),(0x2e7d03b87b14503fc3a060a,31,43),(0x6ff1847d056d45591a44cee,31,58),(0x56c8dc84c4b4b4e656a8962,32,45),(0xdc2fc9690def7b3da2bb6ec,32,49),(0x38188a3e605c567e0997758,32,52),(0xf8df19b89b1dc5beb927be,33,47),(0x6d176567a66cbdfb175b6,33,49),(0x13a5727d641fefa05d3cba4e,33,55),(0x2be5ddf5f0fc0ff8015412e,35,40),(0x409173652f71888bdf5ed14,35,42),(0x357e54f28c19c4b59f01e0ea,35,57),(0xd88bc3f50811f6c700028,38,44),(0x92e9c7eea73cd9c077243,38,47),(0x2399d77a32a023a236f739,38,49),(0xd301640ec6a74650a2a4ad,38,55),(0x7ebe8a834f2e00bb0f6809,39,48),(0x13574214a61334fa318f3c4,39,51),(0x212bcf4f1f4b310eec04db,39,54),(0x113154e187484d757e833a9,40,47),(0xf97c2ef76307488d806cc2,40,53),(0x17cfe78ede31fee37c8350,40,54),(0x4179a3ff6fdfeca00bb0dab,40,55),(0x21953936a75819c46694cd6,40,56),(0x24d8131b554bf05be9efcd4,40,59),(0x16f6ca56e0aff23e4fc40fb,41,51),(0xad92a9cbd25c33d21735c3,42,53),(0x5019e08d7ff799f55d941e7,43,43),(0x108c5dc8d05c91d3e167f304,45,53),(0x8efb89447623ee1156832dc,46,49),(0x20e184c143979f3f7a0b133d,48,52),(0x2df3707a1704a6b33af0adc8,52,53),(0x2f13d97f9eb863a18aaf8908,52,58),(0x11edbdf5da5c36955d6cbe62,54,54),(0x59348cf1eb2d989017b16b37,59,59)]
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
theorem conclusion : AffineWireTree.Solves t439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N439

namespace W113Vega13.C00.N440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8341952878d3973e7428,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013b02]⟩,⟨2,0x643e62ae15beeb7db4,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,0xb9e4992b0cb97402e020,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0xd0a5bca669d37214c52e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x1e27c72e2c9bb64aa6aa,0x110100201110,[.raw 2 0x35dff57 12 0x131022204013a0138013606]⟩,⟨2,0x4facd5b427062e667c36,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0134012e06013302]⟩,⟨2,0x5bb448798a0c060f6f9a,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x199ad9090830b4db02da,0x110101210001,[.raw 2 0x35dddfd 27 0x7d3a7d3701963402932f0429012802ac230a1d641c039013013302]⟩,⟨2,0x8636d1f8c4850e6f1e38,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013802]⟩,⟨2,0x1e40940e4b3f79a1900a,0x110102001110,[.raw 2 0x35dff57 10 0x13102013a0138013606]⟩,⟨2,0xdfed5c715d947e21f780,0x1001010101120,[.raw 2 0x1f7775f 10 0x13302013b0134012e06]⟩,⟨2,0x2025a73ac6d22bc4c412,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020304013a02]⟩,⟨2,0x1b23d8e79efef53a6078,0x1001010100112,[.raw 2 0x1f777d7 6 0x13202013702]⟩,⟨2,0x15b324d7ee88797e2d4e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0xf4fa2da2e38fbe0b044a,0x1101001010021,[.raw 2 0x177ddfd 10 0x13b0201340133012e06]⟩,⟨2,0x10e8af86fc8158ccf636,0x1001012110001,[.raw 2 0x1f775fd 10 0x13a0138013606013102]⟩,⟨2,0x3843f406e994a077fd36,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602013a020304]⟩,⟨2,0x7ce0a386c39964e6ae12,0x110012000111,[.raw 2 0x35f7fd5 8 0x13a020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t440.length) := [(0x4ee42cfa901af96549c,13,22),(0x36d8810b4982e2b468020,13,44),(0x211527d0adcf0033ac380,13,59),(0x17774c551b61ddd46fd4c,14,34),(0xe850675f0640b7e565c0,14,35),(0x18e0329e002b99d697a26,14,46),(0x1749464dd8f4c2c06168,15,35),(0xece85ea2165733ed956e,15,44),(0xd71c32cc1a3a3493db9c,15,55),(0x8cf36a90a3d7c20bddbc,15,56),(0x7bb23b9c453a48a8be20,16,35),(0x8495e4ec167abfb8f074,16,59),(0x388ac276221f205b31bc4,17,35),(0x7a69735a9062bf0e1ae,21,39),(0x1ad0f3b3c58a1c8f42c0,21,45),(0x463e94ad5388b192c2e,22,38),(0x5db79b398903ad6c374,22,39),(0x179753b72356014e96dde,22,45),(0x315fe6ea80f969752d30,22,51),(0x2f3d67c82bd183021134,22,56),(0x100c6a0a128887972e4b0,23,35),(0xbc6b6ca1481c1a58e544,23,46),(0x25f65a9e6361f171599b0,24,35),(0x2b4d3caf23925fe5b054,24,46),(0x24a00de71b360e8541c,24,47),(0x7dd107847dd60f33200,25,40),(0x551bd1a8d227f6e45350,25,43),(0x9f1bf1cb85efeac571f4,25,45),(0x3de2ea47809a7c7c74e44,26,35),(0xbc8add5c08064b1fb0e6,26,45),(0x74cf6eb1d28b8157945c,26,47),(0xa304778226e0db2807c4,27,45),(0x31a8e31ceb62131c9298a,27,52),(0x27c24012bd196b3489e24,29,54),(0xfdd1f8ad894bb71d4630,30,45),(0x1443c0649170eb8d4fa72,31,43),(0x914b18f0fa2cd4d309a,31,45),(0x33f4e0fa20b35520727c,32,49),(0xcd5a2586e2d37501702,32,55),(0x5d8b5f8d4d0303db51e0,33,35),(0x2691b825dcd7c28ab13e,35,39),(0x35aacf3ba0b47377b3e4,35,42),(0x3c66d4d5465d4bbc0679,38,45),(0x3dde0df49000dee13880,38,52),(0x1976c4daa0fd8c4a0b78,38,54),(0x20f95cb22ac6074ff8,39,39),(0x5dc5c344f071aadb1707,39,46),(0x6be1847db9ee52dff12,39,49),(0x55caf61e7acb9e26afdd,39,51),(0x22bea6d270d4508f44e1,39,58),(0x281834183557e9b403e0,40,46),(0x1aa4a95609cfe3090094,40,51),(0x36ee6aa24b90b7b6eab1,40,56),(0xab930a15d3681202b0f,41,51),(0x2420322baf0cc19457c2,42,46),(0x4087cdda0554fff7e71,42,51),(0x4f39ae0acfe510e5d6f,42,56),(0x35beede19fed0fde7d917,43,43),(0x10f647844cff6bed624c6,43,44),(0x25ca1d0440e33535033c3,43,59),(0x5f0fa2df0cd2f43b8dde7,44,44),(0x377ced8e28db3a0d3cf16,45,46),(0xac3c5cc7d4002ff2fb28,46,47),(0xddb7addb46ada65c0a6c,46,57),(0xd74f6be59a14b718c160,48,48),(0x492a7dff143728b313aed,48,52),(0x3f7befd71e9ed6a902354,48,54),(0x1e86fbbcfa0fc17b1af0a,49,49),(0x3461795eb5ac408e607b3,52,53),(0x696155f3fbca4b169682a,52,58),(0xc298258b78de644bde40,54,54),(0x3454107f46f52cc2a3bcc,55,55),(0x2db2eee5796842f5bb3c7,55,59),(0xb68b5c1185e98097e826,59,59)]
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
theorem conclusion : AffineWireTree.Solves t440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N440

namespace W113Vega13.C00.N445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,38309,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,97387,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,6726,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013501340133020308]⟩,⟨2,0x1a870,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x319ac,0x110101000210,[.raw 2 0x35ddff7 21 0x13802053a05350a2d052c0a230419041802160f11]⟩,⟨2,10333,0x10110100120,[.raw 2 0x3dd77df 10 0x1370134012e06013a02]⟩,⟨2,56469,0x10110101120,[.raw 2 0x3dd775f 10 0x1340133012e06013b02]⟩,⟨2,91407,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0134012e06013302]⟩,⟨2,5221,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0134012e06013702]⟩,⟨2,0x257f5,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020a390534052e052b0a241423021f061c02191913]⟩,⟨2,17574,0x1001010201110,[.raw 2 0x1f77f57 25 0x13302053905360a340a2f0a2d1e230220041d021c02191415]⟩,⟨2,36083,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,18385,0x1101001010021,[.raw 2 0x177ddfd 10 0x13b0201340133012e06]⟩,⟨2,10704,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,32787,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013b02]⟩,⟨2,0x1ba26,0x1101001020011,[.raw 2 0x177dff5 8 0x13b02012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t445.length) := [(5722,0,0),(10804,0,1),(11491,0,2),(11470,0,3),(12058,0,4),(11587,0,5),(11316,0,6),(11043,0,7),(11671,0,8),(11221,0,9),(11574,0,10),(11669,0,11),(11724,0,12),(5277,1,1),(12647,1,2),(11316,1,3),(12072,1,4),(11847,1,5),(10698,1,6),(10613,1,7),(11969,1,8),(11103,1,9),(11090,1,10),(11075,1,11),(11620,1,12),(5938,2,2),(11397,2,3),(11289,2,4),(11172,2,5),(11620,2,6),(11624,2,7),(11187,2,8),(11310,2,9),(11267,2,10),(11624,2,11),(10985,2,12),(5793,3,3),(11560,3,4),(11561,3,5),(11517,3,6),(11585,3,7),(11546,3,8),(11543,3,9),(11562,3,10),(11527,3,11),(11560,3,12),(0x1d878,3,38),(0x93eb3,3,53),(5687,4,4),(10985,4,5),(11046,4,6),(12117,4,7),(10955,4,8),(11733,4,9),(11720,4,10),(11455,4,11),(12282,4,12),(5724,5,5),(12010,5,6),(11806,5,7),(11384,5,8),(11803,5,9),(11932,5,10),(11487,5,11),(11343,5,12),(0x159369,5,45),(5376,6,6),(12367,6,7),(12007,6,8),(12187,6,9),(10817,6,10),(10676,6,11),(12122,6,12),(0x262eda,6,34),(81371,6,46),(0xaee23,6,49),(0x1a2aa5,6,52),(0x2684ad,6,56),(4871,7,7),(11732,7,8),(10916,7,9),(12693,7,10),(11856,7,11),(10919,7,12),(5683,8,8),(11749,8,9),(11945,8,10),(11470,8,11),(11347,8,12),(5620,9,9),(11677,9,10),(11922,9,11),(10825,9,12),(4920,10,10),(11507,10,11),(11582,10,12),(5465,11,11),(12545,11,12),(5458,12,12),(52674,13,22),(0xa9819,13,44),(4438,13,57),(1624,15,35),(11620,16,25),(0x736d3,16,35),(0x48701,16,45),(0x3cd77,17,35),(77990,18,45),(0x3bc31,22,35),(1408,22,38),(0x28991,22,45),(0x69f1f,22,51),(9734,22,55),(55457,23,56),(0x3b038,24,35),(8658,24,40),(7878,24,49),(49340,24,56),(0x8e73b,25,34),(25847,25,40),(27860,25,57),(0x25722,28,45),(0x394c7,30,35),(39643,30,45),(84922,31,35),(0x4169a,31,45),(0xa7546,33,35),(0x87d83,34,45),(0x9adf3,34,53),(0x1fd4e,35,44),(51165,35,45),(0x174db0,35,47),(0x436a4,35,50),(0x1119f6,35,51),(24946,36,38),(0x1845b8,36,45),(671,38,46),(38688,38,52),(18944,39,46),(1334,40,40),(33245,40,46),(17627,40,48),(41120,40,53),(27225,40,55),(0x2192f,43,44),(0x35733,43,54),(0xfe210,44,44),(0x1be6c,45,45),(0x263d22,45,46),(70475,46,51),(0x21c1a2,46,54),(0x64257,46,58),(0x438b5,47,51),(0x1e815,48,48),(0x4c7be,48,52),(0x74e5b,49,54),(77884,51,56),(0xed1bb,52,53),(62306,53,57),(12353,54,55),(0x24867,54,56),(0xa9594,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(668,![21,8,-1,0,40,-23,-31,-10,-23,-22,-1,19,32]),(665,![1,2,-10,0,15,8,4,11,8,-13,-40,21,-25]),(2623,![16,40,-16,0,-16,-17,17,18,-17,4,9,10,-7]),(581,![6,0,0,0,-13,2,-28,40,2,19,-26,-18,23])]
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
theorem conclusion : AffineWireTree.Solves t445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N445

namespace W113Vega13.C00.N446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1127059e7c2c96b4736fac,0x10110102100,[.raw 2 0x3dd77df 6 0x13b02013a02]⟩,⟨2,0x28f3aa7936f57fd6db102e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13b02193a05380535052f052b5a23021a02191a13040e060d5f17]⟩,⟨2,0x17ed4e1fab8d146e4ba626,0x110101000210,[.raw 2 0x35ddff7 21 0x13802053a05350a2d052c0a230419041802160f11]⟩,⟨2,0x680cc11685672c3fbe542,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,0x3e257a333520de870552e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0xef42f178941578aa28672,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013501340133020308]⟩,⟨2,0x1a5514be20da3a082dd8d4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x9e1a7f409ee775d29ba72,0x110101010201,[.raw 2 0x35dddfd 23 0x5391e351434192f052d04210220021f02172d13013302]⟩,⟨2,0x4a71a336d5f1eb9752d42,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013a0134012e06]⟩,⟨2,0x54c32fbc994cdd862a636,0x2001010100110,[.raw 2 0x3f777d7 6 0x13702013902]⟩,⟨2,0x1744f7924e80e44acc13d2,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020a390534052e052b0a241423021f061c02191913]⟩,⟨2,0xd156335931a561a347fa0,0x1001010111201,[.raw 2 0x1f7757d 21 0x53a05350a2d052c0a230419041802160f11013802]⟩,⟨2,0x90f4bd0744a771f9eeea2,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013402230209020308]⟩,⟨2,0x98a322415606982f7c9fc,0x1101201010011,[.raw 2 0x177ddf5 23 0x3c3a053705361e341e2f052d012a0c1d0a183c13013b02]⟩,⟨2,0xaecfab7741659e518ebec,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0xc0c0322b7629c0694ff8a,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x10bd47b9612f20d1581776,0x110101211001,[.raw 2 0x35ddd7d 23 0xa390534052e052b0a241423021f061c02191913013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t446.length) := [(0x1c33f8a1ed9937b2dee33c,3,38),(0x10b905e596651e25aac258,13,22),(0x15b1bb18590c428768564,13,40),(0x1feca5277167345c435a16,13,44),(0x2a2bd94323f4d148679162,13,51),(0x1e3902334843fed98ce042,13,57),(0x4456b7b86332c49bcaf8e,13,58),(0xa2c598523550f4a28654,15,35),(0x348af7940c321bb07d2ed6,15,44),(0x8231ef3b874ed67e46320,15,58),(0x2448dd20672acd4f64258,16,25),(0x13f9cf8d7fe1c389d69782,16,43),(0x3d799832794885ea2b24f2,18,43),(0x371cbfb818ecff694c880a,18,53),(0x13819217796bd42e16a0a,19,45),(0x4a4303dad87651d757ecaa,19,58),(0x2a900cffaf9bbbb2fb6622,20,59),(0x1030d8381c891cd1282c58,21,58),(0x9bada1d56437d99f57a64,22,24),(0x2bf83dfc309671a05c0170,22,45),(0xb1db6685cb3960fafa30,22,58),(0xa2a4ab7092ccf7746570,23,29),(0xaec37172d698db11a052a,23,56),(0x74f791fd3e16a7aecc0a50,24,34),(0x98888c3cde4253de4e6b18,24,35),(0x3074466d0d85668e38b00,24,46),(0x1153e7fcadcd9b68742fca,24,59),(0x17502525ac059cadbfc298,25,35),(0x312afe9d22b1c49ae54dc,25,40),(0x2846bc9a476a8b2442d9c,25,41),(0x7556478043a0e98d1b5b36,25,43),(0xb0c327d7c089c7e34c798,25,47),(0x2a461e2abc7d9824d98f82,25,52),(0xec54a233d6a2faa39149a,25,55),(0xcb91769f992b9e0a13d86,26,47),(0x69966376996030efa7c17a,26,58),(0x4a30c04339f5a4b7a096f0,28,45),(0x3801cb19cf43f92b1ded8,29,29),(0x1972830daa493bd8aae6fe,29,48),(0x1ac7e2331cc26415e8db36,29,51),(0x7cbbfce1a0692d55063012,29,54),(0x347254448adf8a503c7466,29,59),(0xa30cab6052035fde9f0f70,31,35),(0x3b18e63b4f217c1daf41da,31,52),(0x4f4319d8a11f8fc2b132a2,31,56),(0x1db00c281c193670966864,32,47),(0xc06b22771857c72046a74,32,52),(0x1f8d3ccfb2ffa0c4ef85c8,32,57),(0x3cbb69e85743198e87aa8c,33,45),(0x56df2268ce7e45dec8f5a,33,47),(0x207b1a9e5e042c59ef3a8,35,38),(0x5d0bed7f6ebf7d21a19bc,35,41),(0x101a586edaa7b8e465c58c,35,42),(0xa31f838bbec6bad3ad85,38,49),(0x36228612a970fc6441ac0,38,57),(0x34de6788ec4f956fd591e,38,59),(0x4e33666c17f89fa9f115a,39,48),(0x813ed8e040f10ed56f272,39,56),(0xd18c35694e667580eadb,40,48),(0x47a08414198fcc8e57b5f,40,53),(0x592c775424d3d64653d20,40,59),(0xc0fd9d3f9e8c35316ddf8,41,45),(0x9bc58d3ad37a32ddd85c7,41,58),(0x62130badca17c754e886,42,45),(0x4fad26feb1f53a9cd048,42,53),(0x1dc61d9a001ad3df90cea,42,55),(0x6c5ced57416d24d7cdff38,43,43),(0x2f98ba797f2286fc88c5ea,43,52),(0x35274bb1b6fa2d10367e26,47,47),(0x63dd50981906d43a34a8f2,47,53),(0x10f55b925b26ebef0964230,52,53),(0x2bd4adf0668120b7df2696,53,57),(0x9536b4e8503d72636108b0,54,54),(0x81ffb213a84ff0771e0ddc,55,55),(0x3878b3e051d28216a4482,57,57)]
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
theorem conclusion : AffineWireTree.Solves t446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N446

namespace W113Vega13.C00.N450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3b1306aff6ac7b19f004,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2badf1b16be7ae170a,0x1001010100210,[.raw 2 0x1f777f7 21 0x1370205390a35052d052c04210220021f02171911]⟩,⟨2,0x1008df473dfcf66d5d06,0x1001010201110,[.raw 2 0x1f77f57 25 0x13302053a0a39053514340f2f052b1e23021d061c02191e15]⟩,⟨2,0xb5a6ef193c09e45a618,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f02013c013b013006]⟩,⟨2,0x100f3ed88eb484190698,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d0219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0x1b932e3c727f46bd135e,0x1001010101210,[.raw 2 0x1f77777 23 0x1330205391e351434192f052d04210220021f02172d13]⟩,⟨2,0x93b8c4f0b1d24c7d104,0x110101010201,[.raw 2 0x35dddfd 23 0x5391e351434192f052d04210220021f02172d13013302]⟩,⟨2,0x12f7180fe5a2322d991c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602013c020304]⟩,⟨2,0x15e3193270c188443206,0x2001010100110,[.raw 2 0x3f777d7 6 0x13702013902]⟩,⟨2,0x4a5cadbef2804d5c79e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013b01360134022308]⟩,⟨2,0xa210a10e6ceeb46c006,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f02013b0134013006]⟩,⟨2,0x8f107b68508594b2a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x194189e6ff1820fa22ea,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013b01340130022308]⟩,⟨2,0x10322056041ed50a04e2,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c020136020304]⟩,⟨2,0x12ee69090f11e404726,0x110012001111,[.raw 2 0x35f7f55 8 0x13c020304013602]⟩,⟨2,0x328d57e6b87a86001b4,0x100200111100,[.raw 2 0x37ff55f 10 0x12b02013b0136013406]⟩,⟨2,0x2660e2892afac659086,0x111001010211,[.raw 2 0x357ddf5 24 0x3c385a35053301273c230c21181d221a0c0d019613013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t450.length) := [(0x182b48f64b69f6215b62,3,38),(0x147cf3ea0c7228e36e98,3,40),(0xb1b3e8ca33745a52232,3,41),(0x1c20cf887cb0d56807cc,13,13),(0x289b2868f6d6fce54ce0,13,55),(0x2520e12cff62f7ed08c,13,61),(0x71141574a99f22c274e4,14,35),(0x5aa488b9468f009dae6,15,43),(0x1b7893da8e6921cfaeac,15,44),(0x1697c6da4d03cd759258,15,60),(0x3afea274ed3ef63a884c,15,61),(0x7e5964f87feb4b65ea0,16,44),(0x3313463fb5c3b35f1a92,16,53),(0x6ecf67225b80fad1364,16,59),(0x2e8987a7e7a97959bec,18,18),(0xf646f1195fbf88ddf0a,18,53),(0x19373d066bbffb2412a,18,57),(0xe885f5c2045203f17c2,19,44),(0x938bbff4056eb67a104,22,59),(0x70778b33c8c76746ae0,23,25),(0x42bdb270620ae4062768,23,35),(0x6a5184067cf6751f08e,23,52),(0x8e36c61d793dc3fa046,23,58),(0xc153614d00be6b74ba60,24,35),(0x2181420d9e3144559cee,24,51),(0x6d2268fa597ab46edcde,24,52),(0x3c0cc3d0354371a988,25,32),(0xd942494fbbf9d296d94,25,33),(0x1cbb05a1daaacdde81e,25,40),(0x18f74155276f4d73b0b0,25,57),(0x26d92e1c114b73bd6464,25,58),(0x28a221d85b77db752b14,26,34),(0xe5cad7116aa4ce7eeba,26,43),(0x1c4d24ee5d362711a63e,27,58),(0x3844bdf32a5e12f995c0,28,29),(0x9f3f97294c3d1f6e9d6,28,58),(0x121c75656102b331bc60,29,29),(0x111caef8f219d638ab2,29,39),(0x911de6ad7afcaed4f954,29,48),(0x1c854c3aeaa381c9ec5c,29,49),(0x6b681218294cae0c27dc,29,58),(0x2a30d4b8f2a372ebbf7c,30,45),(0x4743fe3c0843f6950e4,30,47),(0x3229450ecb449e0af4dc,31,31),(0x6dd5c38f630c4e6639c,31,46),(0x796599438055aff8f3e,31,58),(0x25bc94d5321f33826e98,32,47),(0x2cb44dc7f6ac4d87bcac,32,57),(0xaed4ada03a02a9dfb4e0,33,35),(0x8cb776f5d76964c5e62,33,43),(0xf83c256c5ffac93724a,33,44),(0x2df38bb57a3120df5416,33,60),(0x17496315ab13b85123be,35,38),(0x22df348dd6af037d4038,35,40),(0x1b19d268ad910c913152,35,42),(0xc0a626ca93b4974e73b,38,61),(0x76c9c4523acb710feb9,39,55),(0x1ac61d5e4a869f81606,39,56),(0x687aa7bdcd2763eebb,39,59),(0x35a8739ace85c0fbaf2,40,44),(0x33cff48042d897d98aa,40,45),(0x25e1f3e8f4015c100d7,40,46),(0x2bd0f8009407bdc2268,40,53),(0xa2803ae6388b5008496,40,61),(0x26df1f5e3a84677343a,41,44),(0x10dbb325959a00b8009,41,45),(0x59a1be378f0f8372a2,41,53),(0xb0ce9197f35b2b1d83,41,61),(0x4c9279c8546e78bd06,42,53),(0x195917c12d036a4bce19,47,60),(0x885f2c5a7305616c20df,52,53),(0x4bfbce13c111261963e3,53,57),(0x239003d0c75e2e0cd24f,57,57),(0x1bee7f934fbeb93e7a8,57,60),(0x10dcd8c1761cbc861e2a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N450

namespace W113Vega13.C00.N451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6823ffba9f8d39c4e,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a0139013306013d02]⟩,⟨2,0x64a9c0c9c60f07cfc,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013c013b013606]⟩,⟨2,0x821fbda9e916a52c2,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013b01360134022308]⟩,⟨2,0x172df658839b058dd0,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f02013d0207020306]⟩,⟨2,0x3b426f31b46dd36220,0x20110101100,[.raw 2 0x3fd775f 12 0x13a020304013d0139013706]⟩,⟨2,0x1b3715c26c318b4242,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602013c020304]⟩,⟨2,0xbb6b7b3ea2bfb58ba,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020304013c02]⟩,⟨2,0x86350510f0e818cb2,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f020704013d020304]⟩,⟨2,0xc4438ee7fc2803e10,0x110210000111,[.raw 2 0x35f7fd5 19 0x13d01370134012f022d0201020d0136020304]⟩,⟨2,0x1e37a53f8af4a22f4e,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013b01340130022308]⟩,⟨2,0x317c7be667b960efe,0x1001210100100,[.raw 2 0x1f777df 14 0x1370136012d06013d0224020306]⟩,⟨2,0x11166985c117c45344,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c020136020304]⟩,⟨2,0x164bc755e8a97eea32,0x110101010021,[.raw 2 0x35dddfd 8 0x13d022404013302]⟩,⟨2,0x9dbddead744fd8e80,0x110101010201,[.raw 2 0x35dddfd 23 0x5391e351434192f052d04210220021f02172d13013302]⟩,⟨2,0x641b9628bcf9ffd16,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020a390534052e052b0a241423021f061c02191913]⟩,⟨2,0x5be33353add6bccdc,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13702013d0136012d020308]⟩,⟨2,0x8013baa284e903a,0x1001010100210,[.raw 2 0x1f777f7 21 0x1370205390a35052d052c04210220021f02171911]⟩,⟨2,0x232c47207b64198bee,0x1001010101210,[.raw 2 0x1f77777 23 0x1330205391e351434192f052d04210220021f02172d13]⟩,⟨2,0x246651a42849a33ea,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013d0224020306]⟩,⟨2,0x7e7e93dede5e6f2ec,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13b0134012f022308013002]⟩,⟨2,0x431a0c4786829f84,0x110011000211,[.raw 2 0x35f5ff5 10 0x13c02013b0136012b06]⟩,⟨2,0x6d37d089316981fd6,0x111011201011,[.raw 2 0x3575f75 12 0x13b01340130022308012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t451.length) := [(0x2d21dc7ef2ba73648,0,40),(0x7484b20d44399a614,3,38),(0x26e45483a6d77538a8,3,40),(0xd23edace9b91fcf80,3,41),(0x1ca225433c6c75089c,13,13),(0x163e6b94dddfbeb63c,13,25),(0x13b150cba091204e92,13,45),(0x1846f95cec8e757706,15,47),(0x3b308e002dc0ca53f4,16,45),(0x2f18cf3087ccda30cc,16,53),(0x12a8142d8ab0baaf86,17,47),(0xdfa52a7046a3ec3c4,17,56),(0x1a51d4c40aa6bb2a8,18,40),(0x8e61f7013b0b2df58,18,47),(0x121f5427fb2b678706,18,54),(0x32e9038d94925c4094,18,58),(0x21b784d4d8b59d9016,19,43),(0xb61a54ca57de70528,22,47),(0x36e9c0ff18bb9f5858,22,51),(0x16dccf9702d36a1e92,22,55),(0x11aebf32665410cf978,23,35),(0x1995dd013fbf40a722,23,49),(0xc33f8a769b3ade144,24,25),(0xf6d8e7a8309b8f65c0,24,35),(0x11b040ee8314808076,24,43),(0x571bec9cb7c1385160,24,52),(0x3487e6627ce6a9a8b8,25,43),(0x2f8bdb482b2a6513bc,25,45),(0x6ffa6d0418a2e702e8,25,52),(0x2f441250e24afe00bc,25,58),(0x1f605f7569d73a2aec,26,47),(0x23d4701b3116cfb00,27,43),(0x2b983225996cdeba5e,28,58),(0x397543a58b31843b3c,29,48),(0x5644ccd3aa8d2f6eda,29,52),(0x384ed257d58f4205ac,30,45),(0x1cac4a13f6e7251b24,31,43),(0x230f6297238395d10c,31,52),(0x1ef010c0f67c70bf4a,31,58),(0x92f7f1424b19befeba,32,44),(0xbb164a92588f5dd72,32,45),(0xd7370262cfe1bc712,32,51),(0x4c2688800f4d95a24,33,45),(0x669fec3fea035f2376,33,52),(0xfaf0e8ef8412574b4,35,39),(0x92a661a11d301b1ac,35,40),(0xa5e37bc003fba3912,35,42),(0xae6c5cab4fd514792a,35,45),(0x31a30beb9f6a2d1b50,36,46),(0x24d713067e66466b3,38,51),(0xdd9364f9c48890d6,39,51),(0x304d0cb65126e53,39,53),(0x5fc38a122c1c5eebc,39,55),(0x7ebb19456a0f298c6,39,56),(0x1c8577a6c53e6162,41,43),(0x58bf586aaa6f841120,43,43),(0x56ed8c9913f78019f,44,44),(0x1117c09d1e4dc91c19,45,60),(0x130ba5b7191099c4dbd,46,52),(0x28034712da61232321,48,48),(0x220d5290ade04ca59f,48,56),(0x68aa8d953255bab14e,48,58),(0x6bfc52e58c3095c380,50,58),(0x80216dd1d671a3b19,51,58),(0x5c0184b1d7209d4294,52,53),(0x32ae929f76da14c698,53,57),(0x732174ec4572d7fe99,54,54),(0x722688ee019a7aa719,55,55),(0xdb5f5a985f00681d47,58,58),(0xcbd315452ae086e403,60,60)]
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
theorem conclusion : AffineWireTree.Solves t451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N451

namespace W113Vega13.C00.N452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2d8ed38e46a2a6eef388,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013b01360134022308]⟩,⟨2,0x10a947daee0909e6990ca,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013501340133020308]⟩,⟨2,0xb329ea00c7ed4e551b4a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,0x276ddd0f2cfe71eeb8798,0x110201000110,[.raw 2 0x35fdfd7 17 0x138021e3c1e2d01290a1a02190a17370d]⟩,⟨2,0x14063e5d5022a0dc57904,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f02013b0134013006]⟩,⟨2,0x25ad250e351da8865a998,0x110101001210,[.raw 2 0x35ddf77 27 0x131020a3c1e3728350a33282f322d01280a230a1a1419020d4b17]⟩,⟨2,0x651321ef2622078e32f50,0x110100201100,[.raw 2 0x35dff5f 28 0x13c0138012d022308012a01290128012701261421141a461901af11]⟩,⟨2,0x12ed66ac5fffb8f48f11c,0x1001010111201,[.raw 2 0x1f7757d 27 0xa3c28352833322d282c01280a230a1a1419020d0a034b17013802]⟩,⟨2,0x1897c3423dc3ceac6d1a8,0x1002100111000,[.raw 2 0x1fdf57f 10 0x13c0201350134013306]⟩,⟨2,0xad51eaeb87710ab1e2b4,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13c020f3a05340f2f0f2b012a0621161f061b0619020e0a0d4b17]⟩,⟨2,0xfb9ea731ba7c99134c0a,0x100200111100,[.raw 2 0x37ff55f 10 0x12b02013b0136013406]⟩,⟨2,0x1fa0ed5c329595e1951a,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13702013c01350134020308]⟩,⟨2,0x2422cf4b10a55422808b6,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020a390534052e052b0a241423021f061c02191913]⟩,⟨2,0x239f1f7753dc21ae5bfe,0x1001010100210,[.raw 2 0x1f777f7 21 0x1370205390a35052d052c04210220021f02171911]⟩,⟨2,0x39905af9bc66d51df308,0x1001010101210,[.raw 2 0x1f77777 23 0x1330205391e351434192f052d04210220021f02172d13]⟩,⟨2,0x9b1612959b019addc0b2,0x110101011201,[.raw 2 0x35ddd7d 21 0x5390a35052d052c04210220021f02171911013702]⟩,⟨2,0x129167defd39330ac8dfe,0x2001010100110,[.raw 2 0x3f777d7 6 0x13702013902]⟩,⟨2,0x8362649110d6cb2cb004,0x110210001111,[.raw 2 0x35f7f55 10 0x13b0134012b06013602]⟩,⟨2,0x22476ea8db3a7c36a176,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13602013b0134012b06]⟩,⟨2,0x22ac89567c9319547bce,0x110201000111,[.raw 2 0x35fdfd5 10 0x138020004013c020704]⟩,⟨2,0x4ddc29372c8c3bb239a0,0x112101010001,[.raw 2 0x35dddfd 10 0x13c0135013406013302]⟩,⟨2,0xf87bec706b55e59dce6,0x1001011210011,[.raw 2 0x1f75df5 28 0x12a01290128012701261421141a461901af11013c0138012d022308]⟩,⟨2,0x6faef0ba0d6b1a68e78c,0x111011200011,[.raw 2 0x3575ff5 10 0x1340223020906012c02]⟩,⟨2,0xb2a139dc525e3104f4de,0x1011211000011,[.raw 2 0x1d75ff5 10 0x13b0136013406012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t452.length) := [(0xd31c5b1821ae2361b4f8,3,41),(0x94ee3278d1dc69656148,3,42),(0x2a8b25a62558c77a5d860,13,14),(0x99f490a8bd50b667478,13,17),(0x7bc27ac5d940ae68bc38,13,33),(0x9e073e009c3ab0ac2b2,13,39),(0x2a047c4ebc98bdcc3d430,14,16),(0x9f5c5715c0e1464e4390,14,22),(0x403c0bf7b76de22ad0a3c,15,43),(0x5c81e4650789ab721ecea,15,44),(0x4318b4a2316fee64b0bb6,15,45),(0x514bdff8ab1628cbb5d9e,15,59),(0x1766b71f485208cc54542,16,44),(0x40fece5254da3bf3cf59e,16,53),(0xefc7a3ed0a621428bf8,16,59),(0x6ab2989a13964a003680,18,44),(0x28facde15e5239b10dbc4,18,53),(0x6493030c6684fec2cb4,20,25),(0x515748ce2409619d9b00,21,35),(0x90fb8923335ebdbf3ed80,23,25),(0x107dba1f09cb718d1124,23,29),(0x309e14606e9b56a03770,23,58),(0x223b1a037eaa0558507fc,23,60),(0x9252bc3c2a1dc3d5b878,24,26),(0x19a5e34208ab2a6494b20,24,43),(0x98f8e30477ce8a08dcda,24,45),(0x6bf4828eb2064879df08,25,25),(0x9d954cb83692e0690f24,25,29),(0xdceeb8e31ba012d16970,25,54),(0x2a738f1026ee4f237bb78,25,58),(0x2e4351a69bdfc3e1da7f2,25,60),(0x50707991941972831319a,26,45),(0x24158a5d0e54044bfe2fe,26,47),(0x43b5105883d100064a300,26,59),(0x18b7d5ad133eb0dc65298,26,60),(0x361b58638395a13e4576c,27,58),(0x6727bb5b916429c91dd56,28,45),(0x1c7b195bab0d8ccb50434,28,58),(0x7927d259b87fe4ca1d68,29,29),(0x1e4731c290d7b0437d702,29,48),(0x352f27e887347618e0b5a,30,49),(0x15ff1e11c5edf26c9c6a6,30,56),(0x2a880696423d58dcaacea,30,58),(0x12b6bc9923804ac0406e8,31,31),(0x29b9e11f8ee5f02e15438,31,52),(0x87c93e18e6fe3d3304760,32,57),(0x78d97fc717833af550a,33,43),(0x262321dd82e02e54dafb6,35,38),(0x4ededaa1c89552dcbc9c,35,39),(0x31088d50f3760d0caea0,38,43),(0x3ee6ea471d0043342d70,38,45),(0xb426bccbc9b46c115dd3,38,49),(0x1a69d283e2edb4f382a16,38,52),(0x26467775a1ff928ee3477,38,60),(0x2bf2d75e495a83abe450,39,49),(0x39c1a7ef794c9757c20c,39,51),(0x34a649edddd0c8d0e83a,40,44),(0x1d0c2dbc2e7afbdcf9e65,40,45),(0x110a7e2a04a28c9a1c45,40,46),(0xbf3338e3637a9697f924,40,49),(0xd34de44a9a293682134b,40,53),(0x43a4ea98f461c4139308,40,59),(0x159afdd376d38a7ca49e0,40,60),(0xcd1ae07fc634b31a41a,41,49),(0x3694a90eb4359402b3f1,42,45),(0x4bcdd16d39f082c1ee65,42,53),(0x1cb6ffa1bce2b604f147,42,58),(0x23979547272f126aae424,58,58)]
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
theorem conclusion : AffineWireTree.Solves t452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N452

namespace W113Vega13.C00.N453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x292f6,0x110101011201,[.raw 2 0x35ddd7d 21 0x5390a35052d052c04210220021f02171911013702]⟩,⟨2,46670,0x2110101011001,[.raw 2 0x35ddd7d 6 0x13902013702]⟩,⟨2,50130,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,25923,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013501340133020308]⟩,⟨2,0x38926,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201350134013306]⟩,⟨2,43276,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0x1f5b6,0x1001010101210,[.raw 2 0x1f77777 28 0x13302053b053a0a395a352d34502f052d012810210e1f0217018717]⟩,⟨2,5741,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13702283b0a390534052e052d01280a230c21041c02190e160a033219]⟩,⟨2,0x1ce4e,0x1001010201110,[.raw 2 0x1f77f57 32 0x133025a3b5a3a5a3919353234322f032901e6231421101d1e1c01b400029819]⟩,⟨2,69482,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,96011,0x100101210000,[.raw 2 0x37dddff 22 0x13b02012a01290128012701261421141a461601af11]⟩,⟨2,15567,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0223020106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t453.length) := [(24586,0,0),(48000,0,1),(49172,0,2),(48812,0,3),(49162,0,4),(49239,0,5),(47761,0,6),(47939,0,7),(48168,0,8),(49094,0,9),(48769,0,10),(49791,0,11),(49636,0,12),(24251,1,1),(48477,1,2),(48788,1,3),(47900,1,4),(48980,1,5),(48909,1,6),(48681,1,7),(48887,1,8),(49972,1,9),(49617,1,10),(49427,1,11),(48824,1,12),(24650,2,2),(48823,2,3),(49342,2,4),(48889,2,5),(48003,2,6),(48338,2,7),(48343,2,8),(48480,2,9),(48207,2,10),(49684,2,11),(49900,2,12),(24414,3,3),(48845,3,4),(48839,3,5),(48820,3,6),(48816,3,7),(48822,3,8),(48823,3,9),(48830,3,10),(48825,3,11),(48812,3,12),(0xc17a3,3,16),(0x2a9217,3,24),(44054,3,29),(0x131b17,3,45),(0x21cba0,3,47),(0x44067,3,52),(0x55c81e,3,57),(24632,4,4),(49216,4,5),(47608,4,6),(47835,4,7),(48104,4,8),(49022,4,9),(48543,4,10),(50023,4,11),(49960,4,12),(24413,5,5),(48827,5,6),(48925,5,7),(48803,5,8),(48353,5,9),(48620,5,10),(48381,5,11),(48603,5,12),(24919,6,6),(49276,6,7),(49440,6,8),(50051,6,9),(50020,6,10),(48368,6,11),(47721,6,12),(24449,7,7),(49142,7,8),(49905,7,9),(49768,7,10),(48924,7,11),(48317,7,12),(24613,8,8),(49500,8,9),(49467,8,10),(48548,8,11),(48204,8,12),(23935,9,9),(48691,9,10),(47075,9,11),(47492,9,12),(24656,10,10),(47258,10,11),(47287,10,12),(24374,11,11),(49687,11,12),(25204,12,12),(0x3c5a4,12,58),(0x2d7a9,13,18),(30367,13,25),(4786,13,40),(0x179042,13,44),(0x5869b,13,51),(0x147cbc,13,52),(0x47d86,13,54),(65871,14,34),(0x1cf81,17,59),(0x91d9c,18,58),(0x5b17d,18,59),(16840,19,59),(0x37ceb,22,45),(89368,23,29),(0x18acd,23,46),(0x4b2b2,23,59),(0x334fe,24,34),(0x7b305,24,59),(3502,25,29),(0x1d69c,25,34),(0x75aeb,25,45),(0x70f96,25,57),(0x6d51c,29,51),(19593,29,52),(0x3ad30,29,59),(10735,30,45),(0x62dee,31,45),(0x8e0f4,31,59),(12291,32,59),(46822,33,57),(0x58958,33,59),(0x353ef,34,53),(0xf965a,35,35),(19508,35,40),(0x18244e,35,45),(0x1130cf,35,57),(0x15e3c8,36,45),(0x1a06db,36,46),(3446,40,46),(12769,40,53),(0x1193c0,44,44),(0x5d63b,44,49),(0x61d2f,44,59),(0x929bc,45,46),(0x807fb,45,49),(0xdf909,45,52),(0x6ed00,45,57),(0x6e30a,45,58),(0x536b6,46,47),(0x963e2,46,52),(28344,46,54),(0x24517,46,57),(0x60b04,47,58),(0x2bd15,47,59),(46923,49,49),(0xb5ef9,49,52),(0xbe234,51,55),(0xbaf22,51,58),(0xdc872,52,53),(0x193cde,53,57),(0x67c29,54,58),(0x5e5f8,55,58),(0x53f37,56,56),(0x1d418,56,58),(0x7c811,57,59),(0x51fb5,58,58),(0x40b59,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66393,![1,-2,2,0,-2,1,4,-2,-2,-2,0,-1,1]),(858,![20,27,5,0,21,-13,14,20,7,-40,-23,-32,-12]),(265,![40,-24,-9,0,25,31,-19,-19,-19,8,24,-31,-34]),(722,![21,-11,24,0,27,2,-34,-20,-20,-22,-30,27,40])]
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
theorem conclusion : AffineWireTree.Solves t453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N453

namespace W113Vega13.C00.N456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2df2b564c7cf5637078be03c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2ad58ba8b8478f5152168dc2,0x1000120101100,[.raw 2 0x1fdf75f 32 0x13b02233a6e390a34052e232d052b032828231a21121d1019380d4603019b1b]⟩,⟨2,0xbc131add49d50b1d528d4da,0x1000100120100,[.raw 2 0x1fdf7df 33 0x12f02233a6e390a34052e232d052b032828231a21121d1019380d02fc03019b1b]⟩,⟨2,0xe9e1d001d2037ef65eaca02,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12f02053905350533041f021c020e020d14030f11]⟩,⟨2,0x1b92a2646081c8206e603c2,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13b0219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0x1391cddeb24f2ffab2e52510,0x1001010101210,[.raw 2 0x1f77777 8 0x133020135022404]⟩,⟨2,0x16c7028d44677b2ff170f2a,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f02053b0539053414330128081f0c1d020e1e031e13]⟩,⟨2,0xb193d04fdb56ea07c26169c,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f023239193432330428012701fa23281f281d0a160a120a0d019603019619]⟩,⟨2,0x515bd372daea3f358bc5b08,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x5e8fbddfab4cf23c0589ec4,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0x7656b07fcb2435afd8fac62,0x110101010201,[.raw 2 0x35dddfd 8 0x135022404013302]⟩,⟨2,0x1a99325f1e475bb42cbdefb6,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013a02]⟩,⟨2,0x2d1f0023a541d93b2a6235a,0x111011200011,[.raw 2 0x3575ff5 36 0x9c9390bdc34042a0b2711ca23501e03ea1c01be1601be1201960e02fc0d139217012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t456.length) := [(0x122d66fb431e52525fadd2a0,3,38),(0x5b57cbc8fa5c971269000c6,3,39),(0x1a173357a81a9f41446d2c0e,3,41),(0x55ac39ba0e1fa8f776d6af8,12,38),(0x2592b97168aabfc82a3e8778,13,13),(0xdcf9d96374a4808234e65c6c,13,35),(0x9197da1022149029e5a458,13,39),(0x814c23989f0ed1cda7e29a4,14,14),(0x4ad7574691590d23f8cbbdc,14,18),(0x9c6c2cb8263a84ee186c1e0,14,22),(0x74b90f34865dff6e2c91920,14,35),(0x6d81d84cdf6c4d3a64214a,14,39),(0x81370e922e0c45f4c63adb0,15,44),(0x1aee9247494b47cfb67ceda,16,43),(0xdff83fcf2c00fda76b62668,18,18),(0x1f251b7f84968140df132b58,18,22),(0x150c5d23a447d1120211990,18,26),(0x17227dc27b1f630c5846e34,18,28),(0x32e0836f548db45343f3740,18,29),(0x6442b64f0a16fb007363b46,18,43),(0x1088ebdef2cafcbdb3e931be,18,57),(0x7c5ae9d362ab8c8a943dec,19,45),(0xb309f83cc8709b0c97b7402,19,53),(0x16a5b7316547a7eeb3e91146,19,57),(0x3dcf73756b34368df1c4a0d6,20,57),(0x18ea1d5f2bc3106cb759b08,21,59),(0xea3ec8d64c91186657a86d4,22,22),(0x5df17f178c492483621bb14,22,31),(0x86f6f733898cfb98d32480c,22,45),(0x2e45d07a1bdf7aac2accdd4,23,25),(0x9e8d3c772aaa485cac320,23,40),(0x6a2b9e0857bd1aa71903094,23,57),(0x290dfe450fc757cd1e105074,24,57),(0xd09a8118a27287abb36556,25,38),(0x8e9d1b788ef9fa7e217d16c,25,45),(0xb6197fe43657d265c1efea,25,53),(0x28f4089bbb77f5a5a6badac,26,26),(0x585c2a745337055fdb54e548,26,35),(0x1a08824629a0dc02d115f76a,26,45),(0x2b98c4de3033d731da272456,26,59),(0x24a4de664cf4f69254893960,27,35),(0x58e46b385aa8ec24c69d50ba,27,59),(0x37253d7861f9f55aa88ac3f0,28,29),(0x1a3d1f921c561cca7329c46e,28,52),(0xa08b91c00f4330f93a4a88c,29,29),(0x755aebd3611298dc9d636e,29,39),(0x17f9d686f9a25650e54475ea,29,54),(0x44cf6d6c57bbded05a2da4e6,29,56),(0x9ab9cda04ce1c84e04f1c0d2,29,57),(0x1e6082cff55050ee31d628e2,30,45),(0xe8e32f64f6f5f0ad37541f0,31,31),(0x1f336490b547e0ade3f12870,31,35),(0xb69358f86e5d5fafa846680,32,33),(0x48ad96a2f50b2ceb76f5aeec,32,36),(0x2407e6466cc5d874fc7ff40c,32,47),(0xf6791c189059b24b057a4f4,32,52),(0x7fd6c8de9e41daccacace2c,33,33),(0xfcd64725b42d2d0cdd53dc,33,35),(0x268f0f7c241a2178cfbc9d4e,35,38),(0xb4154f3f98602054c503f6c,35,42),(0x6162782ffd227d858172ef6,38,44),(0x99a2ba1da85b5b43faa5427,38,49),(0x1666bf40f5e835478493187,38,54),(0xdb4b6cea81d54efc379c934,38,59),(0x8af5f84f95957cd6f9322d,39,49),(0x2821955381add7bebd72da2,39,53),(0x1a84cfc8e7f8277b68997f0,39,57),(0x44e8b4eb8f8c2c0bce338b,40,40),(0x29e94d8d466d09ed7d402bb,40,46),(0x781e64bc80a4455909c1131,40,57),(0x20641fad637e52dbaccd3f3,40,58),(0xb4aaeb345417a8112d55e7,40,59),(0x4e1f5031c4bfcbf4e2cb149,41,44),(0x18e6611148599c749697b0c,41,45),(0x8615be8145e0e8a21081068,41,53),(0x84a6da54440e1102dba3557,41,59),(0x8aa28d2dfa3398171abab5,42,45),(0x429eb6b6f1c8107c6ba1477,42,57)]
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
theorem conclusion : AffineWireTree.Solves t456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N456

namespace W113Vega13.C00.N457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,52910,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c0219397d346433192d042801273c1d1e1b0a170a0e01fa15]⟩,⟨2,30411,0x1000100120100,[.raw 2 0x1fdf7df 31 0x12f020a3b053a1e39052e052d052b01280621041f021d0419100d64032d1b]⟩,⟨2,95636,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c020a3b053a1e39052e052d052b01280621041f021d0419100d0a032d1b]⟩,⟨2,0x1d4ba,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12f02193b053919352d330128141f020e14033711]⟩,⟨2,0x246d8,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x29d81,0x1001201111000,[.raw 2 0x1f7d57f 19 0x136020304013b01370134012f022d0201020d]⟩,⟨2,0x2f1b2,0x1000110100120,[.raw 2 0x1fd77df 10 0x137022404013b020304]⟩,⟨2,1194,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013b02]⟩,⟨2,21368,0x110101010021,[.raw 2 0x35dddfd 8 0x13b022404013302]⟩,⟨2,81915,0x1002010101110,[.raw 2 0x1ff7757 10 0x13302013b0136012d06]⟩,⟨2,46472,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013b022404]⟩,⟨2,36554,0x110210000111,[.raw 2 0x35f7fd5 19 0x13b01370134012f022d0201020d0136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t457.length) := [(7108,0,0),(12571,0,1),(12747,0,2),(13167,0,3),(13173,0,4),(13466,0,5),(13414,0,6),(12444,0,7),(13414,0,8),(13500,0,9),(12420,0,10),(13251,0,11),(12126,0,12),(10932,0,49),(7057,1,1),(13719,1,2),(12973,1,3),(13138,1,4),(12896,1,5),(12475,1,6),(13107,1,7),(12996,1,8),(12707,1,9),(13079,1,10),(13150,1,11),(12993,1,12),(7191,2,2),(12992,2,3),(12572,2,4),(12877,2,5),(13237,2,6),(13068,2,7),(13007,2,8),(12701,2,9),(12966,2,10),(12541,2,11),(13068,2,12),(6602,3,3),(13194,3,4),(13201,3,5),(13177,3,6),(13150,3,7),(13211,3,8),(13189,3,9),(13194,3,10),(13189,3,11),(13212,3,12),(0x2e187,3,45),(0xe190b,3,52),(6721,4,4),(13262,4,5),(12807,4,6),(13135,4,7),(13162,4,8),(13333,4,9),(13167,4,10),(13512,4,11),(13071,4,12),(6643,5,5),(13133,5,6),(12921,5,7),(13283,5,8),(13268,5,9),(12953,5,10),(13253,5,11),(12901,5,12),(6966,6,6),(13298,6,7),(13123,6,8),(13308,6,9),(13262,6,10),(12783,6,11),(13400,6,12),(7027,7,7),(12885,7,8),(13014,7,9),(14042,7,10),(13033,7,11),(14300,7,12),(0x958cc,7,44),(6626,8,8),(13236,8,9),(12925,8,10),(13231,8,11),(12829,8,12),(6678,9,9),(13060,9,10),(13265,9,11),(13024,9,12),(7020,10,10),(13129,10,11),(14310,10,12),(6791,11,11),(12965,11,12),(0x11dce4,11,35),(7398,12,12),(73023,13,13),(3983,13,16),(0xe8bcc,13,35),(7599,13,40),(0x3c62f,13,52),(1644,13,55),(0x7afd0,15,44),(0x2be04,15,47),(2686,16,25),(0x8936e,16,35),(75528,16,57),(22384,18,40),(76062,18,45),(2011,18,46),(85476,18,56),(0x536b4,19,47),(96082,20,57),(0x36855,22,35),(23316,22,40),(2102,22,43),(36275,22,44),(78975,22,45),(0x4d8be,22,47),(89991,23,44),(92033,23,45),(0xd1ff1,23,57),(11527,24,40),(4173,25,40),(46737,25,43),(0x4fa06,25,47),(0x9f5d9,25,52),(0x3d5e1,26,44),(0xc47bf,28,47),(0xce5b4,29,35),(0xd26ef,29,57),(98265,30,47),(0x2bcf1,30,57),(0x3c3e4,31,57),(0x22b34,34,35),(0x3a9fb,34,58),(0x68c13b,35,45),(0x155e66,35,47),(0x58be9,35,50),(0x563161,35,51),(0x18cdfc,35,55),(0x2922b,35,59),(3395,38,57),(37952,39,57),(2671,40,40),(9596,40,53),(44695,40,54),(33606,40,57),(73270,40,59),(42158,41,44),(30072,42,57),(99158,43,46),(0x161bcd,43,52),(0x2c7dce,44,45),(0xcbde8,44,47),(0xd4081,45,45),(0x1a6b29,45,49),(0x2fea9,45,51),(0x4473cd,45,52),(0xbfa96,45,54),(0x16470a,45,57),(0x1aa5d4,46,52),(0x1e241a,47,57),(3431,51,55),(0x157a16,52,52),(0x88d0c,52,57),(0x157f00,52,59),(0x1d6418,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(245,![15,-24,25,0,-25,-1,40,0,-1,2,-4,-27,3]),(251,![30,-5,-6,0,4,9,-3,-30,9,7,-29,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N457

namespace W113Vega13.C00.N458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3485be7a961a97082060,0x1000200110100,[.raw 2 0x1fff5df 27 0x12f02053a053914330a31052d0128081f0a1d0217020d0a031e17]⟩,⟨2,0xa93630c4b1c5f4324b0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020539052d0220021d0219040d0a030a0f]⟩,⟨2,0x2d1e9eca808b6707e8b0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0219390f350a1f021e061c021b021a0c0e060d3c13]⟩,⟨2,0x1d639d8bf7f6877a10,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a020a020606]⟩,⟨2,0x29fa6133d90568530200,0x1000100210100,[.raw 2 0x1fdfddf 27 0x12f02233a19391433193101284623121f041e161c120d32035017]⟩,⟨2,0xc718c909865fe91c4d0,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x37abf3d2f1aec922b050,0x1001010110021,[.raw 2 0x1f775fd 25 0x193a05340a2e052c0a2b021d041a04190218080d2315013102]⟩,⟨2,0x6360aa111e0b3cf0430,0x1001010111021,[.raw 2 0x1f7757d 27 0x193a05340a2e052c0a2b021d041a04190218080d46032317013802]⟩,⟨2,0x20712061f32181ac090,0x110010200111,[.raw 2 0x35f7fd5 38 0x1be3a01be39018738193401872f02fc2d052906c823322262211610460d03cc190136020304]⟩,⟨2,0x383500342830b75e680,0x110210000111,[.raw 2 0x35f7fd5 27 0xa3a0f390a340f2f192d0621041d0410020e040d23150136020304]⟩,⟨2,0x2ecda08d0adf39f2ce0,0x110010201111,[.raw 2 0x35f7f55 27 0xa3a0a390534192d46230821021d021a0610020d14032817013602]⟩,⟨2,0x7e643050a1be267c580,0x110100211100,[.raw 2 0x35dfd5f 35 0x19383235643101af2e322d322c01af2b03280227322301fa223c0d02de19013a020604]⟩,⟨2,0x52ce3a82e91ab9de2a60,0x110201000110,[.raw 2 0x35fdfd7 28 0x13802503a23342d2d502c0528241d241a201816170410460301d717]⟩,⟨2,0x76b78f3854d008dea80,0x110101011201,[.raw 2 0x35ddd7d 12 0x1350134012c020308013702]⟩,⟨2,0x2a993ecd3128424a310,0x1010200110,[.raw 2 0x3f77fd7 34 0x1390201af3a01af3801c82c0129182803902301aa210a150a120a1003900c03a917]⟩,⟨2,0x3dc459d24cf4130e3da0,0x1001010100210,[.raw 2 0x1f777f7 12 0x1370201350134012c020308]⟩,⟨2,0x272142f9421db7288070,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201350134012c06]⟩,⟨2,0xe39dc263964aa32400,0x1010201110,[.raw 2 0x3f77f57 37 0x13902030401dc3a01dc3802ac2f172802ca23018e210a150a120a10160e200d3c0c02e319]⟩,⟨2,0xc37f47dd715a2dcad30,0x10100211100,[.raw 2 0x3ddfd5f 10 0x12e02013a020b020606]⟩,⟨2,0x15562499af0a1f3288c0,0x111011200011,[.raw 2 0x3575ff5 21 0x53a053905340a23021e041c020e020d0f11012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t458.length) := [(0xdfe736f18f7ebff8d00,3,41),(0x9ba577ec151a7a32b00,6,39),(0x49f4da51fb3618cd49c0,13,13),(0x134a33d150cfca5b5d40,13,16),(0x2bffd5d4ab2ed0b8fa80,13,18),(0x8769e5a22f0ee15b340,13,19),(0x2829cbd6a34f6e34a940,13,22),(0x52c3cc3db1c554f498e0,13,32),(0x8fdd890705044917e90,13,39),(0x2dcabf1574a760a7320,13,44),(0x4f8bce666a4b086d560,14,14),(0x172b818a84baca264e60,14,18),(0xecdec1a3ef2dd65d5a0,14,22),(0x1334a870fae6dd6e26a0,15,15),(0x25ed2c8a8b9167641b00,15,35),(0x73ab3cfe2b7f0a95010,15,43),(0x747cbdaae791cefef190,15,44),(0x9bb857f9cf67a1127f90,16,53),(0x341333fba779a1e393e0,18,43),(0x1ad356710049b34d0b90,18,53),(0x1398a2a11d91c2a3bb80,20,57),(0x2c66a43f30f74e93b10,21,49),(0xcbafcf7e83b2cd44f0,22,38),(0x4d570cbea216ab648010,22,45),(0x269fe71609f4dc700a0,23,29),(0x11c6c83b9df474bed30,23,40),(0x2bb1785233f0a46e9680,23,49),(0x130558200a5779aa1f20,23,56),(0x3f946022d6cdeb885d10,23,57),(0x102d07e1f4940b91c660,24,28),(0xe94d5ddc3dabdc7fed8,24,40),(0x10d2385d2a824dba8070,24,43),(0x27a74de1c5f99b87e610,24,53),(0xa31056d0df7fac0c99a0,24,57),(0xe1aaf2617c6620c7400,25,29),(0xad16ab73110731ef720,25,40),(0x4451908740729c25f10,25,56),(0x29c83a4fa1c8c5e6522,26,40),(0xcc405f77fd131d52e1f0,26,58),(0x3850cba186d1c1ae4470,27,57),(0xfc9cf04441401488720,29,29),(0x17d9eee76c042c42370,29,38),(0x127bc8f3122d28b2332,29,40),(0xa4e315dfb608707d9bd0,29,52),(0xb567095beee1e5e6dec0,29,57),(0x80a54d5162bdffc7dff0,30,45),(0x69c19a06b0b53e4957a,31,40),(0x677f0478031b5ca30290,31,45),(0x64bc29f4234e629e4040,31,49),(0x35efe9dd48670735d380,31,52),(0xaf5cf2ddc3dd6bafefa,32,40),(0x5ebfd0e1bd694b0a4dc,33,40),(0x14aaa1051b99775537f0,35,42),(0x10c7a142dd5e8754884,38,40),(0x27404c6ded4ceb970418,38,44),(0x577a585886aacd7f428,38,46),(0x2b6d7d85d1466fec5fe0,38,49),(0x52089eaefeddfadb5b8,38,53),(0x4fde2163b37ce9cbf0d0,38,58),(0x1680e4310430dc8f1e58,39,49),(0x603f040852c3c45a240,39,53),(0x1e9a8b369b85280235f0,39,57),(0x18e9c49d87269c78453,40,40),(0x264a7751bd49688e898,40,46),(0xccb886801250d0a61ac,40,53),(0x12476b00b8dddf019e7f,40,57),(0x2d36d6eb3e3c5cb188,41,49),(0xaea9d85bd55588505d8,42,45),(0xf7270aa4e2ac5f29fb0,42,58),(0x17facb613379e8aaf8f0,43,43),(0x3a653054d7fe25d41e38,47,53)]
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
theorem conclusion : AffineWireTree.Solves t458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N458

namespace W113Vega13.C00.N461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d5f6,0x200111100,[.raw 2 0x3fff55f 29 0x13a02053814372834142d0127121d081706140612080e060d5a0c5019]⟩,⟨2,99362,0x100121100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,79947,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02012a01290128012701261421141a460e01af11]⟩,⟨2,3245,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13602012d0223020106]⟩,⟨2,0x4efd1,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x341f6,0x1001010100210,[.raw 2 0x1f777f7 14 0x137020138013501340131012c0a]⟩,⟨2,7571,0x1001010211001,[.raw 2 0x1f77d7d 32 0x13802193a1939323403903102f72f0d2a022706a023781e01961d0a1505ee17]⟩,⟨2,14771,0x110101200110,[.raw 2 0x35ddfd7 32 0x193a1939323403903102f72f0d2a022706a023781e01961d0a1505ee17013802]⟩,⟨2,47992,0x110101211001,[.raw 2 0x35ddd7d 25 0xa3a0a340531052f01281e230621021d021602121915013702]⟩,⟨2,89770,0x110200110,[.raw 2 0x3fd7fd7 29 0x13a013701340619380f351e31052c01283c23081d021602123c0c2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t461.length) := [(8527,0,0),(17387,0,1),(17045,0,2),(17733,0,3),(17406,0,4),(18067,0,5),(18010,0,6),(17530,0,7),(18150,0,8),(18570,0,9),(17731,0,10),(17170,0,11),(17969,0,12),(8589,1,1),(17498,1,2),(17956,1,3),(17297,1,4),(17895,1,5),(17689,1,6),(17883,1,7),(17774,1,8),(17699,1,9),(18060,1,10),(18107,1,11),(18268,1,12),(8602,2,2),(17937,2,3),(17081,2,4),(18038,2,5),(18121,2,6),(18379,2,7),(17937,2,8),(18057,2,9),(17736,2,10),(17571,2,11),(17434,2,12),(8755,3,3),(17715,3,4),(17519,3,5),(17501,3,6),(17471,3,7),(17518,3,8),(17549,3,9),(17494,3,10),(17513,3,11),(17484,3,12),(0x2cbb45,3,13),(0x3f7b0,3,45),(0x1a9323,3,46),(0x1ebe62,3,52),(0xfe574,3,57),(8803,4,4),(17899,4,5),(17946,4,6),(17646,4,7),(17994,4,8),(18244,4,9),(17741,4,10),(17408,4,11),(17849,4,12),(8676,5,5),(17383,5,6),(17514,5,7),(17363,5,8),(17121,5,9),(17535,5,10),(17812,5,11),(17413,5,12),(8597,6,6),(17118,6,7),(17376,6,8),(17318,6,9),(17673,6,10),(17836,6,11),(18051,6,12),(8341,7,7),(17517,7,8),(17642,7,9),(17833,7,10),(17704,7,11),(18579,7,12),(0x982f8,7,35),(8681,8,8),(17134,8,9),(17508,8,10),(17789,8,11),(17412,8,12),(8293,9,9),(17541,9,10),(18190,9,11),(17213,9,12),(54011,9,40),(27749,9,57),(8635,10,10),(17323,10,11),(16962,10,12),(8489,11,11),(17265,11,12),(0x2d08c,11,35),(7896,12,12),(0x75b8c,12,13),(0x2344d,12,40),(0x3c812,12,46),(2570,13,16),(0x9ebee,13,34),(0x5b53f,13,35),(53350,13,44),(0x15ad0e,13,52),(0x7ed9c,13,54),(48860,13,56),(0x6efaf,16,35),(2496,16,56),(0x79c7b,16,58),(8066,18,40),(31367,18,45),(0x1b669,18,58),(24041,21,57),(0x31af0,22,35),(0x1b14e,22,56),(0x1e23a,22,57),(0x22fd8,23,58),(85388,25,29),(0x1d922,28,35),(0x21960,28,56),(0xdf184,29,35),(15111,29,39),(7600,29,40),(0x3059b,29,47),(0x5159f,29,52),(0x241ce,29,55),(72390,29,58),(0x20d4a,30,56),(0x810a2,31,49),(0x7d75d,31,58),(0x83dc7,33,58),(0x55b24,34,35),(5647,34,39),(42296,34,40),(0xc3355,34,44),(0x19cc5d,34,47),(0x1caaa,34,52),(18974,35,39),(0x579cd3,35,45),(0x8e874,35,52),(0x2e7bb,35,57),(1602,39,40),(12046,39,51),(23943,39,55),(4910,39,56),(248,40,40),(6547,40,47),(44991,40,53),(7036,40,54),(66832,40,58),(0x17ccc2,44,45),(0x51882,45,49),(0x410d68,45,52),(0x186ca,45,54),(0x2a70a,45,57),(0x2c905,46,56),(0x44078,49,52),(0xb736e,51,56),(0x8b0a4,51,57),(0x4ea39,52,52),(0x12ae2a,52,58),(0x22488,53,57),(0x8a918,54,57),(0x242db,55,55),(0x57ce2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42494,![3,-3,2,0,-4,0,1,0,0,0,1,-3,-1]),(613,![15,-13,19,0,10,-8,-22,-28,-8,-16,15,23,40]),(1037,![37,-4,-1,0,22,-16,-2,22,-16,-40,-8,19,-36])]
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
theorem conclusion : AffineWireTree.Solves t461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N461

namespace W113Vega13.C00.N463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x224788470f14b9a0b8d0a6,0x1001010100210,[.raw 2 0x1f777f7 10 0x1370201350224020306]⟩,⟨2,0x1786b0442860aefc81d9b0,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0xd6ac7bc721282e437c20,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x1bcbee9b787a4b1ba4456e,0x1000110200100,[.raw 2 0x1fd7fdf 23 0x13b020f3332230621081d081c02190210040d1e032313]⟩,⟨2,0x1549107cdd328ef3239fba,0x1000210100100,[.raw 2 0x1ff77df 15 0x13b02193301280a210c1d0a031e0b]⟩,⟨2,0x40572dfb6ce698ae4594c,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xddcc8c7f889d62f945a9a,0x110201001110,[.raw 2 0x35fdf57 15 0x131021e3b053801280c1d0a1a1e0b]⟩,⟨2,0x8e2f6e075786c9a8691d0,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x11c29aa033d1cd94fa29e2,0x1001010211001,[.raw 2 0x1f77d7d 19 0x13802053b1e31192f012a3c230a1e0c1d370f]⟩,⟨2,0x3671e027fafafdea005b2,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0xfec1f1148f51db1f8a00,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0xfef3643cfb0f05772e0c,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13602012d0223020106]⟩,⟨2,0x272cfb83e7a39a9dbbe4,0x111001210011,[.raw 2 0x357ddf5 31 0x19350129039a231420141e5c1d0a1c141a14161413140d029817013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t463.length) := [(0x6c2dc0f99e43c685d1ee8,3,41),(0xf8f7bf3ecae21bac40074,13,14),(0x1d9d27e6a8ad0f7750708,13,16),(0x2988c1801f10b581095c72,13,58),(0x1a98335a423a4ec3710c18,15,35),(0x390e44659e8b3f95bb0658,15,44),(0x90c471b2d6e2e1d06993e,15,49),(0x6744f3715429c5f34cf5c,16,33),(0x505b3139f35439554622,16,43),(0xe01dd7a62e50d55f2c2ec,16,53),(0x41b0e4306278a94fc140,18,24),(0xd7875dfa03094f657580,18,25),(0xef64653f7c4c3d1f0f28,18,26),(0x113c1d24231b6938cc05e2,18,43),(0x1ca7739b714430d285f9e,18,46),(0xa15b886f80f1f8041612,18,47),(0xa11e187776b2bb8b915c2,18,55),(0x1ac8d13e10a2ccda96ec98,19,53),(0x87d861c94e11219b1c546,20,53),(0x946b8bac68cdccd91684,22,24),(0xad14651b80a17db546b80,22,26),(0x987479b625435ae8d9420,22,43),(0x10ae4b020b3c5a949006cc,22,53),(0x5ea5e4f09b2f07d161224,22,57),(0x134db93a53c0561721b1e8,24,29),(0xa413e3d90683452a76127c,24,35),(0x10b9a5cdc36a3811ac3992,24,55),(0x522f6f460cc838f77e78,25,40),(0xa62da37a996aee560e8ea,25,45),(0x2207291b35d0c91025cce8,26,34),(0x1276458fdf9350974a2d3e,26,47),(0x11a1dfe16251b8ab84f44,27,29),(0xf29815cb467fc5a1d7be2,27,59),(0x5962ab2e0aed479d04f34,28,29),(0x16e0590dd80a403e422a0c,28,46),(0x134b6a9a69e1ba23f16ad0,28,57),(0x104fcc30e63e962b07789c,29,29),(0x366b99db933b5ea563e12,29,39),(0x263bd1fe0d00e8fa3fe0f8,29,46),(0x2925770bb418551994dbe2,29,48),(0x1f15e6746adc69177afe02,29,54),(0x1d636732e0f0441ad0945a,29,55),(0x1027812590c2f3b04633a6,30,45),(0x1502424c65cc9c3cf6fc9c,31,35),(0x24506839a85d812e6509b6,31,45),(0x6b41c747f637e404de6e8,31,47),(0x660e80211509ad0e4dcc,32,40),(0x26183ec7c9cec05213b09c,32,49),(0x118159d9f7fecf57e221cc,32,52),(0xd5fc3664a5dc17f2236a0,33,33),(0x74b00c0ec62d041f775280,33,35),(0x1421313cf63dd1fd9fd336,33,49),(0x1008f183585e35f0af31a0,35,38),(0x53196b085c0b85d033dae,35,40),(0x994ea15d5d14a0c17a606,35,41),(0xcd43d9282c978208674f1,38,49),(0xda844c5393fb504e146c7,38,56),(0x2f5215127e050d55a1976,38,58),(0xa78724da30f1ffff336bc,38,59),(0xed1b16e022bbe3302cdc,39,46),(0x3cd7d03cea54e11ee67bb,39,49),(0x24de0111f089c444893df,39,51),(0xe8dd12bd5f7f57c9e961,39,53),(0xad3dc439c0fbb4e867e1f,39,55),(0x1b0a4125994343d1420c7,40,44),(0x13c40f9d970158459246d,40,46),(0x1af9df58062df16f71a5d,40,47),(0x734b870d6330b19a059f,40,54),(0x4a89c75169b4b77ca7a0f,40,56),(0x279fab317a549d83b668c,41,45),(0x624fb3c7f66620a959791,41,49),(0x4c7af98793f23a419584f,41,53),(0x17a4b96776b6179069ef4,42,46),(0x12fd445ea5525d5f931ef,42,47),(0x116d52d6a86868c54fa83,42,53),(0x7e3d4c27dfa921bb85fc6,42,56),(0xc9ed1215fe810669589c,42,57),(0x355f6c53fbef4ab3bfdb3,42,59),(0x25a11ff5115a9e726ed68a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N463

namespace W113Vega13.C00.N464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7ae7abb1e7e8fb60,0x1001010110021,[.raw 2 0x1f775fd 14 0x13b013801370134012f0a013102]⟩,⟨2,0xe0309aeda6f0d4ec,0x110101011201,[.raw 2 0x35ddd7d 17 0x13b0135012d012c02240206020d013702]⟩,⟨2,0x3a0dbe5b00fe676c,0x1001010211001,[.raw 2 0x1f77d7d 31 0x138021939193402933101e12f192e092a012703f423461e5a1d0a1903db17]⟩,⟨2,0x1a08d8c01cd1b926a,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x18160f585091df3c8,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x1aa5998bee0f8cebc,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x70e00e727db10c56,0x1000110100120,[.raw 2 0x1fd77df 8 0x137022404013b02]⟩,⟨2,0x1555501ab456f6f6e,0x1200110100100,[.raw 2 0x1fd77df 8 0x139020c04013b02]⟩,⟨2,0x1287de3ba4a993a8a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013802]⟩,⟨2,0xb057a014f6c9885e,0x110101001120,[.raw 2 0x35ddf5f 14 0x13102013b013801370134012f0a]⟩,⟨2,0x13bb8f0126cf7b0fe,0x1001010101120,[.raw 2 0x1f7775f 10 0x13302013b0134012f06]⟩,⟨2,0x115384597b4ee451e,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13702013b0136012d06]⟩,⟨2,0xa6ead21e5c3043ac,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13702013b0136012d022402230a]⟩,⟨2,0x52740252ae2b6b9a,0x1001010100210,[.raw 2 0x1f777f7 17 0x13702013b0135012d012c02240206020d]⟩,⟨2,0xb41916bb2e9ba440,0x110101200110,[.raw 2 0x35ddfd7 31 0x1939193402933101e12f192e092a012703f423461e5a1d0a1903db17013802]⟩,⟨2,0xb9854c509697d7c4,0x200110101100,[.raw 2 0x3fd775f 12 0x139020304013b013a012f06]⟩,⟨2,0x9b5cf09b643b3306,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13602013b0137012d06]⟩,⟨2,0x5913eef48143a65e,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13602012d0223020106]⟩,⟨2,0x64d1bbb83158f694,0x111001021011,[.raw 2 0x357df75 8 0x13b02012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t464.length) := [(0x12b7cf58d91e066b4,3,38),(0x16178b0ab62a01164,13,35),(0x371c0fd68915ec842,13,44),(0x28b8bc35bc229950a,13,49),(0x6b82ead49239f0e96,13,58),(0x332211166add94448,14,35),(0x6d1c6eecdd21f22e0,14,47),(0x26c360f174fbe9dc0,14,58),(0x9492217b39fbb31c,15,44),(0x27b814fd21b062412,15,56),(0x94faf294f33be0984,16,35),(0x64d77e03960d0dcbc,16,44),(0x202f0eca073c8e880,16,57),(0x22b9c9540892f539a,18,46),(0x175d1be31163d0bfa,18,47),(0xe60a5fd47706dc8,19,47),(0xa474bbe6482c5124,20,56),(0x178b0411105782518,20,57),(0x83d2cfcd3390ebe8,22,35),(0x1fc8310de39091100,22,45),(0x4309b9837960114be,22,46),(0x3521abb47b7da9740,22,51),(0x273f966792f34872,22,56),(0x4515e4217f87e4cc,22,57),(0xf97428168fb01b2,23,46),(0x68b15761739ffd918,23,57),(0x8cc52e807a252308c,24,35),(0x1052fe59299b125a,24,56),(0x52b717e2853501400,26,47),(0x19f05bb50a7c95d8e,26,57),(0x1bd0680dd0868bbba,28,47),(0x8d5aab2aa1db62a8,29,35),(0x4d9a2068bedfd7c26,29,49),(0xcc32d65e088e8424,30,47),(0x34c07da2a3ccf2384,31,45),(0x1cd5edd32fed3653a,31,49),(0x63a1489dbecaf3f24,31,52),(0x19319a4baf8ef1db0,31,57),(0x2cc7d92e9c46e2e9e,32,49),(0x728526693cdea364,34,38),(0x135ad5b1bb386ed302,34,53),(0x292ca6913cc6a2971c,35,45),(0x17861ee67816ec208a,35,55),(0x5c6bb186a1ace67aa,36,45),(0x6f69a4498264b543,38,49),(0x86acf663694c163d,38,52),(0x56778807d2494699,39,45),(0x2f6cbe6126e43840,39,47),(0x6538c88795705648,39,49),(0xc83c575628eefb55,39,55),(0x282e52eb2b831337,40,45),(0x525ee734ffc5b3e4,40,51),(0x7e2694a0140b28c5,40,53),(0x9e8e43813d38f36d,40,54),(0x419121c128630,40,55),(0xacf9f4f4402dd05b,40,56),(0x6b1abf54c078560e,41,57),(0x3f20c7b214ba1346,42,47),(0x6ae72114f5d3fda1,43,43),(0x6583c1a05759d637f,43,47),(0xe6f23295dc236ff49,44,45),(0xb36bb5a186c55c2bb,44,46),(0xc28532bfc6ae1c2,46,51),(0x13cf772542fb58303c,46,52),(0x102b4c2ee66138115e,46,54),(0x37781c90a9a1ad8ed,46,56),(0x5b7e85e7f8a0d1b5b,46,57),(0xf8e4a08c53e873d1,47,57),(0x8aa38010c8235f3d9,52,53),(0xaa7fa4e8508d627d8,54,54),(0xb939599e03a6cffa,56,56),(0x49af312ff40acd39a,57,57),(0x3ce1dd2c1f5f75e94,59,59)]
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
theorem conclusion : AffineWireTree.Solves t464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N464

namespace W113Vega13.C00.N466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9db83b2c7cc9e935efa3d0,0x1001010200110,[.raw 2 0x1f77fd7 27 0x137020a3905381434052f052e052d052b14230420021c04121917]⟩,⟨2,0x19bd370f65a40eca191ce76,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201390134012b06]⟩,⟨2,0x33316f2f388313ff27c0d7a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x586c611def148a03f14ab2,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12f02013801350134013301310a]⟩,⟨2,0x7466d17d5617327a5d5bbc,0x1001010101210,[.raw 2 0x1f77777 10 0x1330201350134012c06]⟩,⟨2,0x1a0ac85af2a7021f0224afe,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a0219350129039a231420141e5c1d0a1c141a14161413140d029817]⟩,⟨2,0x35fb92c3f102aa3f090fe6,0x100100111200,[.raw 2 0x37df57f 14 0x12b02013a01390137013501340a]⟩,⟨2,0x1b7c0e56e42252ff972b7e,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0x3a9680f445021b74cb6c8c,0x100100211100,[.raw 2 0x37dfd5f 16 0x12b020139013701360134012d02230c]⟩,⟨2,0x7a443a79970e0e483bf218,0x110101001210,[.raw 2 0x35ddf77 23 0x131020a3805370f350a320a2f0a2d06190218020f1e13]⟩,⟨2,0x6c85e0350a9fa371c4aa9c,0x1001210110001,[.raw 2 0x1f775fd 28 0x4b3a7d3819374b2f4b2d022a022901283c1d1e19141801c817013102]⟩,⟨2,0x5a69873a9207a1b02e6ad2,0x110101200110,[.raw 2 0x35ddfd7 27 0xa370f343c310530322f052e022a6e2302200e1e121d6917013802]⟩,⟨2,0x1016bd848f7a8fbf98f0974,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0xb378aba0e1dcbb8f397f38,0x1001010211001,[.raw 2 0x1f77d7d 27 0x138020a370f343c310530322f052e022a6e2302200e1e121d6917]⟩,⟨2,0x1230ef58fc76c1afa0fcd36,0x100200111100,[.raw 2 0x37ff55f 14 0x12b020139013701360134012d0a]⟩,⟨2,0x4e01ba2ad5ed99ebedfbd4,0x110101010201,[.raw 2 0x35dddfd 10 0x1350134012c06013302]⟩,⟨2,0x1a95dbdead231955027dc2,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390134012b06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t466.length) := [(0x1c00b551cf7c4714dfbe85c,13,13),(0x54940c5626ac7f60813744,13,16),(0x119a4094b793de74e047900,13,18),(0x339812cd975d2959247037c,13,35),(0xd4173e83973f0ce96a780c,13,43),(0x1610fb88c0ec6608ffcbcd4,13,44),(0x1400a2d2fed52ece2cfdfc,13,57),(0x95f6705a94872a8f2b16b4,14,33),(0x63d667ff7e9572fe97da1c4,14,35),(0x624cef1b689ece073307a2,15,43),(0x1176f8b22e9f7b758336342,15,44),(0x1617a9dd37f523e3f9874b4,15,45),(0x6cbeda481d642124a87f5e,15,49),(0x3eaa16da9c69ee6328bebe,15,57),(0xa8d7556049e92413abfdc4,16,53),(0x6a8432c0e4ddd0f6cabe1e,16,57),(0x25332380261f40f8b90a08,18,24),(0x90d57e27b06caf8d9de8e0,18,55),(0x15f8081fb934360c5dcd498,19,51),(0x23f6ee1ee0f363cd1f89a7a,19,53),(0x1a6cc39e66348b7700fa88,19,55),(0x1f1094faaeeeb8643066428,19,58),(0x4432bb2c8ec232852134264,20,35),(0x896c47b274ab9efdf3d976,21,52),(0x752d01e88a0436e996d918,22,22),(0x106b428045118ce5aade114,22,25),(0x2b100e463965170e6985e0,22,53),(0xa74ddaa9cbc94aa64bed12,22,55),(0xd7d35bf352eec088ff28430,24,35),(0x2be57f5afd814030398f200,24,56),(0x4db8b17b469fa886c1dde0,26,35),(0x33b1c7e1c26b0e3f7832c6c,26,44),(0x24e8924f587cf618a3dac7a,26,45),(0x6113d8cb70de8f58b10986,26,47),(0x100b9d52631a6561c2d8420,27,52),(0xe7ad3f2f0c9849d0b03ac,28,29),(0x11b6e1d50dc93a5962a07ca,28,46),(0x31e74f4351d96e4f6bf3ffc,29,29),(0x1cb81479829237473dc174,29,39),(0x5c99b8f6d06a394c362ca0a,29,46),(0x67ad2ce40e3a8a98643ac28,29,48),(0x37de9c056cf950bae6bca4c,29,54),(0x104c2102e43eb72ab36bc28,31,31),(0x457340cc517a310b9c2c50,31,32),(0xd3e0fbb97bd65eba40065c,31,45),(0x2111b9d4cfb03dae52ffe4,31,53),(0x2450a4d24de51fa18fd72c,32,45),(0x4cb3c758e0a69f1c1821cc,33,33),(0x7c7a269b394a2dd1c8ed1e4,33,35),(0x165894432870584abbff93c,33,44),(0x18e2fd1e73a9c21113a43f6,33,49),(0x7568d86cc1a54015a91c,33,53),(0x10f4e952db9b507c3c79880,35,38),(0x11e6411ba2bfd51bc5d259c,35,41),(0x506cb46a5b6f68f50ef,38,40),(0xf1223ae43d497452ddcc43,38,49),(0x3ece13fccdc4aa7df1f513,38,56),(0x3a9680f445021b74cb6c8c,38,57),(0x136f256855621aa7710ae7e,38,58),(0x8511f0577c8ac6888e8b01,39,55),(0x12d5c37595312197b5a0,40,40),(0x12c24326cb6b3bbf5bbb19,40,45),(0x4437ed48c48f99ede359bc,40,53),(0x32b4cadaa9cd5c40c5a4bd,40,54),(0x73835ebefaeb9bbfb79e6c,40,56),(0x28cc60ee106f1f11d5327c,41,49),(0x5fcc0e3102d552a6427903,41,51),(0x85bb8f746cdad0a9d41b77,41,53),(0x4357926a9485456ec7c1fc,41,55),(0xdd37dae63deb5615550099,41,58),(0x51f9bc021952df92679b79,42,46),(0x2aa6516b7dcbef5dce8c08,42,53),(0x4001f538145085a52f50c7,42,56),(0x2de38afe10342f38062d57c,44,44),(0x19da239cddf316e3d2ce25,45,45)]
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
theorem conclusion : AffineWireTree.Solves t466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N466

namespace W113Vega13.C00.N467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1ba7e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x28d1d,0x110101001120,[.raw 2 0x35ddf5f 17 0x13102013a023801370134012f0201020d]⟩,⟨2,18465,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802013102]⟩,⟨2,5,0x1001010110021,[.raw 2 0x1f775fd 17 0x13a023801370134012f0201020d013102]⟩,⟨2,62844,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013a02]⟩,⟨2,81638,0x1000110101120,[.raw 2 0x1fd775f 10 0x1340133012c06013a02]⟩,⟨2,0x27216,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,27500,0x1001201111000,[.raw 2 0x1f7d57f 21 0x1380136013106013a01370134012f022d0201020d]⟩,⟨2,15185,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201390134012b06]⟩,⟨2,2114,0x110101011201,[.raw 2 0x35ddd7d 19 0x13901350134012d012c012b0206020f013702]⟩,⟨2,64182,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13702053a0f390a382834052f142e0a2d052b282308200c123217]⟩,⟨2,75405,0x1001010100210,[.raw 2 0x1f777f7 19 0x13702013901350134012d012c012b0206020f]⟩,⟨2,30231,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390134012b06013702]⟩,⟨2,15316,0x111011000211,[.raw 2 0x3575ff5 10 0x1350134013306012c02]⟩,⟨2,52873,0x111011020011,[.raw 2 0x3575ff5 8 0x13a020704012c02]⟩,⟨2,18892,0x1011011200011,[.raw 2 0x1d75ff5 16 0x139013701360134012d02230c012b02]⟩,⟨2,26774,0x1002101111000,[.raw 2 0x1fdd57f 14 0x1380136013106013a0137012d06]⟩,⟨2,67823,0x111001020011,[.raw 2 0x357dff5 8 0x13a02012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t467.length) := [(1300,0,0),(2735,0,1),(3504,0,2),(4350,0,3),(2731,0,4),(4504,0,5),(4097,0,6),(3603,0,7),(3911,0,8),(4641,0,9),(3470,0,10),(2908,0,11),(2925,0,12),(1472,1,1),(2437,1,2),(3325,1,3),(1540,1,4),(4356,1,5),(5448,1,6),(4392,1,7),(4573,1,8),(5556,1,9),(3789,1,10),(2467,1,11),(1726,1,12),(2404,2,2),(4402,2,3),(3637,2,4),(4429,2,5),(2445,2,6),(3557,2,7),(3590,2,8),(2677,2,9),(3164,2,10),(3100,2,11),(3255,2,12),(1409,3,3),(3919,3,4),(3142,3,5),(2458,3,6),(3959,3,7),(3804,3,8),(2003,3,9),(3562,3,10),(3542,3,11),(3455,3,12),(60885,3,38),(0x2c6b46,3,43),(0x17e16c,3,45),(1492,4,4),(4654,4,5),(4111,4,6),(3386,4,7),(4898,4,8),(4408,4,9),(3325,4,10),(2127,4,11),(2432,4,12),(1324,5,5),(2015,5,6),(3538,5,7),(2638,5,8),(1791,5,9),(3683,5,10),(4535,5,11),(4836,5,12),(1994,6,6),(3486,6,7),(3133,6,8),(3672,6,9),(3821,6,10),(4609,6,11),(4496,6,12),(0x349093,6,34),(1767,7,7),(2587,7,8),(3774,7,9),(3639,7,10),(4107,7,11),(4126,7,12),(0x60c9d,7,52),(1303,8,8),(3048,8,9),(4024,8,10),(3738,8,11),(4875,8,12),(1367,9,9),(4081,9,10),(4593,9,11),(4386,9,12),(1456,10,10),(3640,10,11),(3029,10,12),(1911,11,11),(2905,11,12),(940,12,12),(0x52fd6,12,35),(0x5a2db,12,43),(0xceeea,13,35),(2427,14,34),(55977,15,55),(0x8674f,16,35),(1803,18,38),(71197,18,43),(0x1df3a,18,46),(0x274fc,22,55),(58113,23,45),(4548,24,55),(48537,25,45),(0xd9484,29,35),(45115,30,45),(68829,32,49),(0x19a3b2,34,35),(52336,35,40),(0x364769,35,45),(0x189f66,35,47),(0x2ce76a,35,55),(0x143c9c,35,56),(0x93e72,35,57),(12044,36,38),(0x3cd4f6,36,45),(0x30888,36,53),(9043,38,52),(20109,38,56),(5345,40,53),(15207,40,56),(5308,40,57),(0x465bf,43,49),(0x2494b,43,51),(0x851e4,43,52),(0x4b287,44,55),(0x93434,45,46),(0x5194c,45,48),(0x7ab6a,45,51),(88609,45,52),(50946,45,54),(45181,45,56),(0x46791,46,47),(0x9031d,46,49),(0xed678,46,52),(0x17ac8b,47,48),(0x5dfd9,47,51),(0xb098c,47,53),(0x22a75,47,54),(0xd0080,47,55),(0x74b43,47,56),(0x77faf,49,52),(0x23a78,51,55),(0xad813,52,53),(0x1e0c1,52,58),(0x6a373,53,56),(0x38786,55,56),(0x18a70,56,56),(0x55071,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90,![14,38,5,0,32,-25,-24,-15,-25,-21,-9,38,40]),(34,![20,24,-5,-13,-6,-2,-9,40,-2,-26,0,0,-31]),(1263,![3,10,-28,-40,11,-13,32,-14,7,3,4,12,-1]),(125,![5,-6,0,-1,-14,17,5,9,24,3,-25,-13,-40]),(210,![4,37,-40,-24,-18,-18,36,17,-3,28,9,13,-8]),(706,![25,21,6,-5,28,-19,-6,-21,-40,-35,29,8,33]),(749,![18,14,14,-7,-21,7,-21,40,-10,-26,-4,10,-21]),(2790,![13,36,-40,-12,-13,-20,36,20,-17,31,10,9,-9]),(427,![4,3,-2,1,-5,3,2,11,20,2,-1,-40,-35]),(986,![28,13,11,-40,-4,-24,-21,26,7,-37,4,11,-4])]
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
theorem conclusion : AffineWireTree.Solves t467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N467

namespace W113Vega13.C00.N470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2962312055a27c8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201370209020606]⟩,⟨2,0x30160366ba5a1aa,0x210010000111,[.raw 2 0x3df7fd5 8 0x137020130020c04]⟩,⟨2,0x58875d300bd56c,0x110010000211,[.raw 2 0x35f7ff5 10 0x13702012c0209020606]⟩,⟨2,0xba06cb5b689cc2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013702090206020308]⟩,⟨2,0x3942a7d5e3bc794,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,0x567c43cae61d6c8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020c04013002]⟩,⟨2,0x45a980ea8dafbac,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t470.length) := [(0x113139800ba3caa8,0,53),(0xdac18673b837998,3,33),(0x349e7256f7a9424,3,40),(0x88779957e43170,3,41),(0x47036d07d06c824,6,21),(0x77d7a877bdfbb8,9,39),(0x347c1c626f500c0,10,25),(0x17df20f19a7e758,13,13),(0x119a89715d58fec,13,14),(0x1af8f8545c5becc,13,22),(0x484b5e6a39714bc,13,25),(0x9161441f043038,13,29),(0x252e3509db0f5948,13,44),(0xe67482c497c5de8,13,55),(0x1f2c8e0110a21dc,14,14),(0x24d503ecbb094b0,14,25),(0x43faa2be496c366,14,49),(0x9326b869793ed0,16,55),(0x90e2ee5db0a32bc,17,35),(0x329a46931ceb24a,17,49),(0x184ae581eee65ac4,18,35),(0x299a4bd87dcad08,20,25),(0x68cd8ad3ea03e38,20,35),(0x438f8dea2dffa50,20,55),(0x1a719b5ce6387e8,21,25),(0x151656bf7b3d524,21,49),(0x839707c41a8c9b4,21,52),(0x904ed8fb5226592,21,55),(0xae83d82f3793f4,22,32),(0x7ee143b22892940,22,35),(0x98c539c5b5576,22,38),(0xfea4301df1e5d70,22,54),(0x3e5b92e9e52d28e,22,55),(0xd65e1036dec5f8,23,23),(0x24f2f31f0068892,23,53),(0x93c0e60fcc7164e,24,46),(0x8fdc543f9f54bc,25,29),(0xb5d2fa6a8b96d2,25,40),(0x2a5c7314cb6c9a6,25,46),(0x2bd31a6675a461a,25,49),(0xb1e438a158c801e,25,53),(0x3a5a948775f495c,26,29),(0x18671fa152dc95a,26,46),(0x2887754b9cc5550,26,49),(0x60c06276b8f2dfc,26,53),(0x704803fe3976734,27,46),(0x32aac23a5c839ce,27,49),(0x59d1f32437549e6,27,53),(0x3fcd555b2cd350,28,28),(0x5e8fcc84deb5710,28,29),(0x346e1edc09a0e6e,28,46),(0x1dea252949f218,28,48),(0x24bd213fe0b9a6e,28,49),(0x1a69bc526231aa2,28,53),(0x33de6445f8a6ab8,29,29),(0x9bf108dad7b00,29,33),(0x15331060de4f16,29,40),(0x68de8ac9d232816,29,46),(0xc9c1183d2cc2544,29,48),(0x8390be36482f412,29,54),(0xa38a40fa71c820a,30,46),(0x341e4bc6ca75cea,31,49),(0x19041d0f67488cc,31,52),(0x3c60f557d6a152a,31,55),(0x5454fab39e3ee68,32,49),(0x10338d8a3b16b2b4,33,35),(0x11439f83143a57f6,33,53),(0x48649f5c8518d2,35,39),(0x1e9a1fedef4c76,35,42),(0x1556bb547249781e,35,44),(0xb2a4b9a2dcbd7f,39,51),(0xdfb6c5bdc271ca,40,46),(0x179a7ce4129ffd1,40,55),(0x2f360a5b7348fe2,43,47),(0x2617d2533370d046,44,44),(0xdfe2d07ba170200,45,52),(0x1cbe5a1c60f0850,46,48),(0xb75c0ff1e41d778,46,53),(0xd4cb455fbe18836,47,51),(0x5270e5aa4085d89,47,54),(0x1cbe5a1c60f0850,48,48),(0x2a778e82c809021,48,49),(0x1207cee00f22bd7f,48,50),(0x10df7b8c4c4d465a,52,55),(0x19ab3c54c1681737,53,55)]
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
theorem conclusion : AffineWireTree.Solves t470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N470

namespace W113Vega13.C00.N473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x96fbe,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x1bf65,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013202]⟩,⟨2,3471,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13602013402]⟩,⟨2,45908,0x1001010100211,[.raw 2 0x1f777f5 6 0x13202013902]⟩,⟨2,41481,0x101101211000,[.raw 2 0x375dd7f 12 0x1300201380134012f022308]⟩,⟨2,0x2b031,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1380134012f022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t473.length) := [(2996,0,0),(5768,0,1),(5545,0,2),(6153,0,3),(6253,0,4),(5416,0,5),(5732,0,6),(5297,0,7),(5531,0,8),(5035,0,9),(5697,0,10),(6315,0,11),(6430,0,12),(0xdbfcb,0,53),(0x739a5,0,56),(3099,1,1),(4915,1,2),(5055,1,3),(6187,1,4),(5949,1,5),(5754,1,6),(5335,1,7),(5808,1,8),(5243,1,9),(5361,1,10),(6549,1,11),(5638,1,12),(3048,2,2),(6296,2,3),(6144,2,4),(6059,2,5),(5163,2,6),(5225,2,7),(5898,2,8),(5779,2,9),(5278,2,10),(6086,2,11),(5867,2,12),(0x63419f,2,35),(3527,3,3),(6073,3,4),(5346,3,5),(5719,3,6),(5777,3,7),(5362,3,8),(5585,3,9),(6317,3,10),(4887,3,11),(6655,3,12),(0x18e94f,3,13),(70929,3,14),(18822,3,38),(28262,3,39),(0x16c20c,3,45),(0x1460ff,3,47),(2907,4,4),(5150,4,5),(5457,4,6),(5461,4,7),(5233,4,8),(5184,4,9),(6189,4,10),(5441,4,11),(6972,4,12),(2924,5,5),(5834,5,6),(6098,5,7),(5846,5,8),(6321,5,9),(5507,5,10),(5692,5,11),(5310,5,12),(3372,6,6),(6803,6,7),(5843,6,8),(6151,6,9),(6439,6,10),(4741,6,11),(4868,6,12),(0x214130,6,35),(3390,7,7),(6118,7,8),(6447,7,9),(6080,7,10),(5042,7,11),(4328,7,12),(2939,8,8),(6351,8,9),(5532,8,10),(5709,8,11),(5321,8,12),(3403,9,9),(5608,9,10),(5396,9,11),(4222,9,12),(3194,10,10),(5150,10,11),(6057,10,12),(3354,11,11),(6195,11,12),(3683,12,12),(0x477f31,12,35),(0x200da,13,25),(8697,13,29),(0x1f70d,14,25),(51658,14,31),(0x32c81,14,35),(69773,14,43),(0x41de6,14,45),(0xa4d1e,14,46),(0x6f43c,14,51),(4772,18,45),(0x1af23,18,51),(0x1e979,18,54),(23660,18,56),(16373,20,35),(0x4f80c,22,45),(62026,24,35),(0x5ecb8,24,49),(0x54d54,25,29),(15384,25,39),(31616,25,40),(0x59f9d,25,45),(0x274b5,25,53),(0x38a55,26,53),(0x2fb1b,27,35),(0x4edf0,27,45),(0x508e7,27,49),(14385,28,45),(10542,28,49),(0x31f8b,29,31),(0x36659,29,45),(0x45f2b,29,54),(0x43939,29,57),(0x3f0f5,30,49),(2281,31,39),(15614,31,40),(0x356bc,31,53),(0x2f653,32,49),(0xb79b9,33,53),(0x9c430,35,47),(0x4a3c8,35,50),(0x221710,35,53),(0x17dfe1,35,56),(17662,39,45),(89176,40,43),(39806,40,46),(13791,40,47),(913,40,51),(48236,40,54),(10341,40,57),(0x43cd6,43,49),(0x5cbcc,43,56),(0xd7db6,44,53),(0xad6ee,44,56),(0x22bd3,45,51),(0xc50ba,45,52),(6040,46,53),(0x14ebc1,47,53),(0x3330e,47,56),(14307,48,49),(17852,49,54),(12286,50,56),(0x1e96eb,53,54),(0x6ca43,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7170,![2,1,0,1,2,-2,-1,-2,-2,-3,-2,3,4]),(83,![19,11,0,13,17,-16,-9,-21,-16,-31,-16,31,40]),(881,![5,33,-38,-40,7,2,10,-1,2,-12,7,6,-10]),(1534,![12,2,-6,15,25,-15,-5,-19,-15,-34,26,-8,40]),(0x38d8b,![4,4,-2,0,-2,-1,-2,2,-1,1,4,-1,-3]),(0x24515,![2,-1,3,0,0,-1,0,-2,-1,-2,0,-1,4]),(526,![2,5,-28,-2,-8,2,40,40,2,7,20,-25,-37]),(50,![0,22,-4,-40,-18,12,-14,-4,12,2,-14,25,-28]),(1644,![14,30,31,-14,-40,-19,-5,23,-19,21,3,-22,28]),(1119,![7,11,-12,-24,-13,14,-2,12,14,7,17,-17,-40]),(1112,![3,3,40,-12,-16,3,-24,-19,3,8,6,-25,13])]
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
theorem conclusion : AffineWireTree.Solves t473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N473

namespace W113Vega13.C00.N474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x68006,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,32889,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201380134013006]⟩,⟨2,0x447ba,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020139020a020606]⟩,⟨2,4442,0x1001200111100,[.raw 2 0x1f7f55f 8 0x12c020904013402]⟩,⟨2,0x222cf,0x1001010110021,[.raw 2 0x1f775fd 29 0x28390535052f0f2e052d0f2b061d081a0a190218020f0c0d4119013102]⟩,⟨2,1476,0x110201001110,[.raw 2 0x35fdf57 34 0x1310203db3904bf2f04bf2d042a0829172801e61d501a01be1901e618281709e217]⟩,⟨2,51568,0x110101001120,[.raw 2 0x35ddf5f 29 0x1310228390535052f0f2e052d0f2b061d081a0a190218020f0c0d4119]⟩,⟨2,63147,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1380134012f022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t474.length) := [(50874,0,0),(0x192da,0,1),(0x18ee2,0,2),(0x18e06,0,3),(0x19402,0,4),(0x192ac,0,5),(0x19115,0,6),(0x18f60,0,7),(0x191d9,0,8),(0x190aa,0,9),(0x19189,0,10),(0x190b6,0,11),(0x19276,0,12),(51716,1,1),(0x18d1a,1,2),(0x19500,1,3),(0x19412,1,4),(0x1903c,1,5),(0x1914f,1,6),(0x192ca,1,7),(0x19047,1,8),(0x18f26,1,9),(0x19019,1,10),(0x192d2,1,11),(0x18eaa,1,12),(52124,2,2),(0x18d2d,2,3),(0x18dfe,2,4),(0x192e7,2,5),(0x190db,2,6),(0x18f38,2,7),(0x1927e,2,8),(0x1938e,2,9),(0x1936b,2,10),(0x18f54,2,11),(0x194f0,2,12),(51002,3,3),(0x1951a,3,4),(0x191d6,3,5),(0x190d3,3,6),(0x18ede,3,7),(0x19183,3,8),(0x18fea,3,9),(0x1909b,3,10),(0x1922e,3,11),(0x191a8,3,12),(0x76545,3,13),(0x36626,3,38),(40593,3,40),(0xacb20,3,43),(0x9dc6b,3,44),(0x20e936,3,47),(0x1bcd5f,3,49),(0x23ef9e,3,56),(51521,4,4),(0x18f72,4,5),(0x1915d,4,6),(0x192ce,4,7),(0x19019,4,8),(0x18fb0,4,9),(0x18feb,4,10),(0x19324,4,11),(0x18f54,4,12),(51338,5,5),(0x191ef,5,6),(0x19274,5,7),(0x1916a,5,8),(0x1922e,5,9),(0x191ac,5,10),(0x19071,5,11),(0x19074,5,12),(51648,6,6),(0x193a7,6,7),(0x191fc,6,8),(0x1924b,6,9),(0x192a4,6,10),(0x18e3b,6,11),(0x18d73,6,12),(0x14669c,6,47),(0x8cfcb5,6,49),(0x2a3af2,6,57),(51559,7,7),(0x1926b,7,8),(0x19222,7,9),(0x19267,7,10),(0x18e20,7,11),(0x18cdc,7,12),(51393,8,8),(0x1921b,8,9),(0x191b5,8,10),(0x19084,8,11),(0x1905f,8,12),(51582,9,9),(0x19261,9,10),(0x18f34,9,11),(0x1909e,9,12),(0x208422,9,45),(51683,10,10),(0x18d9f,10,11),(0x1902d,10,12),(52143,11,11),(0x194f6,11,12),(52409,12,12),(29132,13,13),(619,13,40),(0x4ec1e,13,46),(0x35a8b,13,48),(50048,13,53),(0x4e7ac,14,46),(0x73fae,24,35),(0x63fb9,25,35),(96370,25,40),(0x2934c,25,49),(0xab832,25,56),(0xb850e,25,57),(0x60d87,27,57),(29954,29,29),(0x3c948,29,35),(771,29,38),(0x1bdac,29,45),(0xaf956,29,46),(0x9fa63,29,48),(0x449a8,29,52),(0x5106a,29,53),(0x26114,29,54),(0x387be,29,57),(0x26211,31,49),(38084,31,56),(0x11f321,31,57),(982,32,40),(0x2aadb,32,53),(9694,33,40),(52987,33,57),(0x7dda9,35,43),(0x5fd52,35,44),(0xc6457,35,46),(0x13a065,35,47),(0xed9b0,35,53),(0xe2af0,35,54),(0x4238e,35,57),(41134,39,46),(55768,40,43),(89729,40,45),(57643,40,46),(0x244a5,40,54),(0x6af9c,43,53),(0x7c921,43,54),(0xa6132,43,56),(0xd15b6,44,44),(0xc110f,45,45),(0xbb21c,45,46),(0x342f8a,45,49),(4342,45,55),(0xd8bc9,46,49),(0x42512,46,52),(26608,46,56),(0x22ca94,46,57),(0x12dfdb,47,53),(0x1348a1,47,54),(0x37a8d,47,55),(0x11351e,48,49),(0x231d0,48,56),(0x33dbe,49,52),(0x32504e,49,54),(0xecb51,49,56),(0x1c8f06,49,57),(0x68147,51,56),(0x357bb3,54,57),(0x13ed16,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2035,![3,3,-3,9,5,-8,-25,-26,-8,-14,-19,39,40]),(2187,![18,12,-6,11,14,-13,-3,-16,-11,-18,40,-36,25]),(0x1d673,![1,3,-4,2,2,-1,0,1,0,-1,-1,1,-3]),(885,![5,31,-40,16,25,-7,4,9,-5,-14,-11,10,-26]),(170,![40,-12,14,39,-21,-14,0,20,-9,0,-4,7,-7])]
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
theorem conclusion : AffineWireTree.Solves t474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N474

namespace W113Vega13.C00.N475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x67a24,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x35e72,0x1001010201110,[.raw 2 0x1f77f57 27 0x133020f380f3405310f2f0f2e012828230221061d040e28002817]⟩,⟨2,45609,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,0x3841d,0x100101211000,[.raw 2 0x37ddd7f 19 0x138020304052f0a22021b04160215020d0f0d]⟩,⟨2,56432,0x110101210001,[.raw 2 0x35dddfd 27 0xf380f3405310f2f0f2e012828230221061d040e28002817013302]⟩,⟨2,22259,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13602013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t475.length) := [(28800,0,0),(56874,0,1),(56646,0,2),(56821,0,3),(57081,0,4),(57294,0,5),(0x2429f1,0,6),(56454,0,7),(56765,0,8),(56956,0,9),(57532,0,10),(56368,0,11),(57111,0,12),(0x189764,0,54),(28566,1,1),(57006,1,2),(56843,1,3),(56889,1,4),(56691,1,5),(57125,1,6),(56904,1,7),(56918,1,8),(56870,1,9),(56876,1,10),(57056,1,11),(56755,1,12),(28506,2,2),(56963,2,3),(56918,2,4),(56561,2,5),(57498,2,6),(57061,2,7),(56954,2,8),(56814,2,9),(56629,2,10),(57389,2,11),(56798,2,12),(28488,3,3),(56911,3,4),(56878,3,5),(56986,3,6),(56911,3,7),(56861,3,8),(56811,3,9),(56753,3,10),(57027,3,11),(57074,3,12),(0x296cf0,3,13),(0x8293a,3,14),(0x1fdfe,3,18),(0x2837f,3,29),(0x1bf92d,3,44),(0x3b8b1f,3,45),(0x6e237,3,49),(0x378e48,3,55),(0x6c71f2,3,56),(28461,4,4),(56995,4,5),(56683,4,6),(56803,4,7),(56861,4,8),(56855,4,9),(57010,4,10),(56810,4,11),(57026,4,12),(28643,5,5),(56415,5,6),(56814,5,7),(56971,5,8),(57144,5,9),(57351,5,10),(56473,5,11),(56899,5,12),(28931,6,6),(57371,6,7),(56942,6,8),(56741,6,9),(56065,6,10),(57541,6,11),(56780,6,12),(0x28f23,6,13),(0x4fc79,6,14),(0x395d2c,6,35),(0x1005aa,6,44),(0x247283,6,45),(70005,6,47),(0x7fe59,6,56),(28627,7,7),(57050,7,8),(57042,7,9),(56609,7,10),(57051,7,11),(56683,7,12),(0x11fc42,7,29),(28495,8,8),(57063,8,9),(56897,8,10),(56783,8,11),(56739,8,12),(28617,9,9),(57150,9,10),(56524,9,11),(56613,9,12),(0x67a88,9,29),(0xd8180,9,45),(28801,10,10),(56222,10,11),(56850,10,12),(28768,11,11),(57162,11,12),(28710,12,12),(0x197800,12,46),(0x185df3,12,54),(51578,13,13),(16975,13,40),(35509,13,49),(16675,13,53),(0x35935,13,54),(96062,13,55),(0x6d1bc,13,56),(0x35c83,14,25),(0xcab03,14,44),(0x1d1e6,14,46),(0x4a298,14,49),(4819,14,53),(23744,14,54),(0x96cde,14,56),(0x25a78,18,46),(49825,18,54),(0x7a459,23,35),(84993,23,45),(0x52400,24,35),(0x417dd,25,29),(11866,25,40),(64618,25,51),(0x60479,25,53),(0x8d20b,26,53),(1008,29,40),(0x4c3fa,29,46),(0x587b6,29,48),(0x38a66,29,51),(0x660e4,29,52),(91639,29,53),(0x1abac,31,53),(6500,33,40),(0x29ceba,35,45),(0xf6699,35,46),(0x15d426,35,54),(0x41ae6,35,55),(27492,40,44),(23288,40,46),(40376,40,47),(14538,40,54),(0x14d9f0,44,44),(0x2eec2,44,49),(0xbfced,45,45),(0x4ff22,45,46),(0xfa508,45,48),(0x1e9a93,45,52),(0x8a85b,45,55),(0xc6a67,46,53),(0x7b7b1,47,53),(1888,49,49),(0x147abc,49,53),(90138,49,56),(0x9bec0,51,52),(0x4e1ad,51,53),(0xe2faf,52,56),(0x2297fe,53,54),(0x1cee91,55,56),(0x193839,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2046,![15,-2,1,10,9,-8,-10,-24,-18,-30,-7,21,40]),(42229,![1,-1,2,-1,-1,0,4,-1,2,-3,1,-4,2]),(851,![33,-5,-19,-5,7,21,-40,-16,-1,10,34,-30,1]),(33974,![2,-4,-4,-2,2,1,1,2,2,-1,-2,1,0])]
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
theorem conclusion : AffineWireTree.Solves t475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N475

namespace W113Vega13.C00.N477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd43c9c66024f7c369e76,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340209020306]⟩,⟨2,0x1c69bcb6ae2a4c7265e6a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,0x106ce4a8cfb4f9eaaf352,0x110011000211,[.raw 2 0x35f5ff5 8 0x13702012c020904]⟩,⟨2,0x23bad2f66a77c8a7fa60,0x111011000211,[.raw 2 0x3575ff5 8 0x137020904012c02]⟩,⟨2,0xfef1a03969fdab29b714,0x1001010101120,[.raw 2 0x1f7775f 27 0x13302283605350a340a2f142e142b0a21061d06190217100d4b17]⟩,⟨2,0xb48b9c0cadd1a9e8c62,0x1000210110100,[.raw 2 0x1ff75df 12 0x12f02070401360209020306]⟩,⟨2,0x4ef938ca57aa390dc3c6,0x1000210111100,[.raw 2 0x1ff755f 23 0x5370535052d0a2c022002190418020d0f110136020904]⟩,⟨2,0xc0e8c996a32f0ed45dce,0x110101010021,[.raw 2 0x35dddfd 27 0x283605350a340a2f142e142b0a21061d06190217100d4b17013302]⟩,⟨2,0x1bfacdff01219884da48,0x110101210001,[.raw 2 0x35dddfd 33 0x1af3701963601af2f4b2e4b2b0329072864230a21461c1e190a0d02de19013302]⟩,⟨2,0x244facd00df4819da822,0x1010010200111,[.raw 2 0x1df7fd5 27 0xf370a360a35192f052e0a2d142302190a160215060d2317013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t477.length) := [(0x1e055ba5c543ffaed2eac,3,33),(0xdaa1ddba39da784f2904,3,40),(0xe975428467db6b57ecdc,9,39),(0x1022eb1aa32f791e835fc,13,13),(0x9034f76ac4a861b0d4c,13,14),(0x4a53272397d6414b5978,13,18),(0x4344b362906e13e135e8,13,25),(0xeac8a2f3964da794568,13,40),(0xc1221b1a64410f8bfffec,13,44),(0x13c1fce824600b0a6820,14,14),(0x6fd4c994e5662345cc400,14,35),(0x44455f7b89a257ecaaaf8,17,35),(0x3ec3323afd12f412cdf2,17,45),(0x11805718a43e4cd6a52b0,18,35),(0x1a4d429d7b34b01672de,18,43),(0x10a0127652ab2d3ec2d74,18,55),(0x1627984a0679b9fe24768,19,35),(0x298ca7af4959e9ac511a8,20,35),(0xf52bee78809395fac04e,20,45),(0x320ca65fcf617eef4bf1c,22,35),(0x1603341dd789ea8e5fb0,22,43),(0x2886273603f44a252fc56,22,55),(0x37edc8e71e0cb3094ae4,23,46),(0x65fed14de516bf8c389c,23,53),(0x2590310c423fc2cfc9cbe,23,55),(0x48989cfd08d825def98c,24,24),(0xa15fe67696a2ad7d3ee0,24,29),(0x2c19c64531fccc47657c,24,40),(0x2df5e1faa71fd9ddbc7ea,24,46),(0x14af99f9185e1e4e69958,24,48),(0x1be7c367beee724cad9cc,24,53),(0x69bfe8e1b3714fe24fba,24,54),(0x8623ef71f83367ed33f4,25,29),(0x4bff34bca67c8113d2a,25,40),(0x7a30e4d6c1c92956944a,25,46),(0xe1abafac6da8055a3584,25,53),(0x10df0fed23b1406d4e7a4,26,35),(0x114872b3c95fa3bf1d9be,26,45),(0x27f4d6bef7abf0f58f534,26,53),(0xb581f4a1c1357dc1c70c,27,45),(0x6308a6350d8dbb132b10,27,46),(0x5bb98b51d3fe0b0ace7a,27,54),(0x9f2ed4776c2aaacd86a,28,45),(0xb12f7d550119981e9f68,28,53),(0x157cf5a5cb2e5daa79bb0,29,29),(0xb9301e123dd3565c1b2,29,40),(0x1bb0a38af5af27126ba84,29,45),(0x1ba83beab60be80905d1e,29,48),(0x339319e48779ba4488152,29,52),(0xe0d81e248fead45291c6,29,54),(0x2e788c8b53443741401f4,31,55),(0x1c1ea5cd8788d3d4ea766,32,44),(0x110ccf4ef4f34642daba4,32,53),(0x1a24000b58108fddf676,32,54),(0x51e83842291939bd32698,33,35),(0x95808a63ddcbb68b9c0,33,45),(0x1520bb8ba02c9e5ecf792,33,54),(0x116b71f5947bfa07c580,33,55),(0xb85e8386e97dd6063c22,35,40),(0x1807b4ef8c5589746f9c,35,42),(0x1793eae98b3e850af126,38,45),(0x171cbfac662d12f3ab48,38,47),(0x18c902bf32ab44cd9b8,38,50),(0x4d353a31220f545bb35,38,51),(0x87c4ce4b58878445c34a,38,54),(0x35a8f930fa727e0888e9,39,51),(0x3d8a77c4fa8b2c0af53a,39,55),(0x2a3d6589286541a83322,40,46),(0x13a6f3f9fab95d0ca472,40,48),(0x4c692ba698655c63be47,40,55),(0xef34109fc945f0df60,42,45),(0x1315962ff644b760026c,42,46),(0x99c4606775498bb1262ec,43,44),(0x48a45a9b21aa1a811bac2,44,44),(0x6a8d3ff0cda62c1ed3af4,44,49),(0xbdc5c5e87dc9775bc764,46,46),(0x446c83d4d55a6ef53e925,46,53),(0xfd650601177bef02be52,48,48),(0x1264100bcf0f8cb152987,49,49),(0xdd3a8e9862f67d44e68c,53,55),(0x7a752e2f7f10d9dd34145,54,55)]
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
theorem conclusion : AffineWireTree.Solves t477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N477

namespace W113Vega13.C00.N479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x26ff8bd1cd514b733a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020904]⟩,⟨2,0x3ca45e6d7671eff7ba,0x1001200111000,[.raw 2 0x1f7f57f 21 0x137020534052f052d0221021e021b0219020e0f11]⟩,⟨2,0x99c8a12cfd06daff0,0x1001210111000,[.raw 2 0x1f7757f 10 0x1370207040136020204]⟩,⟨2,0x4032a789b4b746deac,0x1001010111120,[.raw 2 0x1f7755f 19 0xf33052e052b022102190218040d0f0f013602]⟩,⟨2,0x5db61d02c19a5206e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x36656db36a3721b822,0x1000210111100,[.raw 2 0x1ff755f 29 0xa380a350a2f052e0a2d052c052b021f02190218040d19170136020904]⟩,⟨2,0x501c2559f7712e5e6,0x110201000111,[.raw 2 0x35fdfd5 10 0x1360202040137020704]⟩,⟨2,0x1f66cf249ac61c5d60,0x110211000111,[.raw 2 0x35f5fd5 21 0x534052f052d0221021e021b0219020e0f11013702]⟩,⟨2,0x26adab88cba760394,0x1001010101120,[.raw 2 0x1f7775f 27 0x13302283605350a340a2f142e142b0a21061d06190217100d4b17]⟩,⟨2,0x131e28fd0fcdd6c340,0x110101010021,[.raw 2 0x35dddfd 27 0x283605350a340a2f142e142b0a21061d06190217100d4b17013302]⟩,⟨2,0x1ff7c23b27fe870dee,0x110201001110,[.raw 2 0x35fdf57 27 0x1310232370f32232f552d14250a230a220e1d24190618040d5517]⟩,⟨2,0x1168c847ae987278f8,0x10100211100,[.raw 2 0x3ddfd5f 23 0x12e020537053605350530052d052b0a230419060e0a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t479.length) := [(0x3da2e76eb3f254a63fc,3,13),(0x94cdceecba947978ec4,3,44),(0x5a9933644b08216a2c,3,47),(0xbe7dc4217ff6ef68,9,38),(0x29e1160d0b4829af78,13,13),(0x2f31c3527d27396b18,13,14),(0x13ecf8ee1536c4fcb00,13,35),(0x315eeeeeb6c19c3e2,13,40),(0x188ecef0593ebdaebbc,13,44),(0x2b66cccdea425cdac4,13,53),(0x1bdcf1226b961e06e6,13,54),(0xd0c141c85f3f8b1740,13,55),(0x13f96e24d4c3df8580,14,17),(0x10f27694db2ad617c,14,38),(0x3f4757fe2b604fdce8,14,43),(0x27c57b4981d43d9a02,14,44),(0x2bea3f0061fd403a62,14,47),(0x4dd92b22d24686b194,14,51),(0x5bec735398900747e2,14,53),(0x5b70ecf82092f60e0,14,56),(0x1ded5c8271a83f17b4,15,35),(0x1b471445e2970b4e7a,15,45),(0x831db8fee83bba5168,16,35),(0x2f680d3e7243cf0574,16,45),(0x169b04e7fa6f76c5200,17,35),(0x570be96668fa3c5cd8,18,43),(0x1355a4a97fa57e7b660,20,35),(0x4863059a82b8e83218,22,45),(0xcaeb013016ca16a9cc,23,35),(0x570d21dacce7eeed04,23,45),(0x1c875957cbbea4a90,24,35),(0x2d4297f06f640ec38,24,45),(0x4e28e8daca2d68092a,24,55),(0x35d04a1e9a585692,25,39),(0x5f128a9b40dc7293e,25,53),(0x5172b9b3aebca35e8e,25,54),(0x2164d96ce05a262c240,26,35),(0x2720694c1f057c3618,26,53),(0x29fa3effae30b166d8,29,29),(0x3879594020c345d72,29,38),(0x4df6ae885ec064f5d8,29,48),(0x5982059d5c0e4d0ac4,29,54),(0xc70d48aaa277bcf66,30,51),(0x645dd3061b28bdbe68,31,45),(0x29cad90e3dab801fdc,31,49),(0xb9325c3ad2eee53cd0,31,53),(0x3fd75b3a2188daf1a0,32,45),(0x17233e8156b8a974fd8,33,35),(0x2a1f19e60fa71ebc70,33,49),(0x1582e3770f958acff4,35,38),(0x5491e92ddae1f42e0,35,40),(0x217f7f228bb8ec4b,38,47),(0x64d9c735f1bb88197,38,50),(0x402028f1d1b46e2cf,38,51),(0xcc5d4d7775fa5fe3d,38,55),(0xb524abc3987664444,39,46),(0x6cba0c1345a6fe8fd,39,47),(0x41d49a875a976cd6b,39,51),(0x2f107930a110aa614,40,43),(0x4b43dd0bbb18588b8,40,46),(0x1d81a26a6e41c0255,40,47),(0x181dbd5089a7f9c391,40,56),(0x155b38db3f1b65a084,43,44),(0x416b84e197c765c288,43,49),(0xfe1b5a5573b61cb0df,43,53),(0x10ed2e46be0e846d15,43,55),(0x2c62970ee489803749c,44,44),(0x19ef61c56c6b0ce506,44,45),(0x1eeb00d82c20b37eb7,45,45),(0x24a6397dbfa3526ae0,45,46),(0x508ddedbc5f085eac7,46,53),(0x817d2f73551996a414,46,54),(0x50fed8d87b60b54ea1,46,55),(0x58dd10786ffffd3071,47,49),(0xe644e1c3cba3c32653,47,55),(0x694c1c7b2a9c3007dc,49,49),(0x1e4ee63b13a7154eb2,51,51),(0x1d940e318b13d3f2121,53,56),(0x435a843a64675fd55c,54,56),(0x1b9b18c0c45dd81b776,55,55)]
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
theorem conclusion : AffineWireTree.Solves t479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N479

namespace W113Vega13.C00.N481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc930e75a6bd69dd4f30c,0x2001100111000,[.raw 2 0x3f5f57f 27 0x13702553919361435462f0f2c0128142302190210220e0e0d6e17]⟩,⟨2,0x70d45ee0c1f1bb9ebe90,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013901370134020908]⟩,⟨2,0x197205ee083572d62d522,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x12f020139020904]⟩,⟨2,0x2befc7c4084d53f7180e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x137021e3905341e2f01290a1f0c1b3c0d]⟩,⟨2,0x1c30d7a5179e674ae64c,0x1001210111000,[.raw 2 0x1f7757f 10 0x1370207040136020204]⟩,⟨2,0x239a9642a03c8e00854b0,0x110101001120,[.raw 2 0x35ddf5f 17 0x1310205380a22021a04190218020d0f0d]⟩,⟨2,0x327cf545f075f65a1382,0x110201001110,[.raw 2 0x35fdf57 25 0x1310219380a32192f0a2d0228041d061b061a0e190e183c15]⟩,⟨2,0x27d419efe92eac1c65c26,0x2110011000111,[.raw 2 0x35f5fd5 27 0x553919361435462f0f2c0128142302190210220e0e0d6e17013702]⟩,⟨2,0x13ce1fbde0b58543bfa4,0x110011001211,[.raw 2 0x35f5f75 8 0x13902012f020904]⟩,⟨2,0x1cc41960a26310b2c652,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f02090401390137013406]⟩,⟨2,0x135585d29730b4746f700,0x1000210111100,[.raw 2 0x1ff755f 25 0x5390535052f052d052c022002190418020d0f130136020904]⟩,⟨2,0xf7084e84e0db82a09274,0x1001010101120,[.raw 2 0x1f7775f 25 0x13302143805350a340a2f0a210820061d06190217080d3715]⟩,⟨2,0x48549a726c7e1d8d34,0x1001010110021,[.raw 2 0x1f775fd 17 0x5380a22021a04190218020d0f0d013102]⟩,⟨2,0xa6e89db5ff0f94d1492c,0x110101010021,[.raw 2 0x35dddfd 25 0x143805350a340a2f0a210820061d06190217080d3715013302]⟩,⟨2,0x186db33cc870835b729a6,0x10100211100,[.raw 2 0x3ddfd5f 36 0x12e024b380536019635053201a0300a2f502d412b012a01e62358191c1201880e02a71b]⟩,⟨2,0x1c1a609991c799dc415a,0x111011200011,[.raw 2 0x3575ff5 10 0x1340223020906012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t481.length) := [(0x108bc6b8db538c6da7d84,2,39),(0x58369576cf4bbc7b844c,6,39),(0x8786b4c5c07668017156,6,40),(0x310d793fd4b330d51dc6,9,38),(0x58504feb1db9084a715e,9,39),(0x1046eecaa089c3787b540,13,13),(0x1af4a8dadd9677256d954,13,14),(0xfd70e971cdd13afbf3e4,13,18),(0x5fde8fd31a876ed79a54,13,32),(0x9045a5c2955712f9b464,13,33),(0x29396d65fe036ba7a1604,13,35),(0x164b7e3f8f4789b06e408,13,43),(0xc89dc4587d4f24be31a,13,44),(0x74c162ada969a0d3fac9e,13,47),(0xd0f745ea74d17af25468,14,14),(0x89f77035f88da4e99531c,14,35),(0x3f350fba2257abd8cf10,14,39),(0x10504f50c5099de731dfe,14,43),(0x5873287be47c4c73e73c,14,51),(0x132b9846e6719663c1baa,14,57),(0x294f294ec9619d6caa4f4,15,44),(0x1f0bce3e64e48cfb9efe4,16,35),(0x1b4af5fbca739b8833cd4,16,47),(0x681a68524c541a7a7b382,16,57),(0x4fd820ba8800655fa23fa,17,43),(0x6e7d6c34a64d5dd2e924,17,49),(0x93553c4084734bf36ecc,17,51),(0x17b6ba3aec7a9a0ea0c8a,17,55),(0x10b0fda28febb5f60314,17,56),(0xec909c8ab5d5599da132,18,43),(0x1b1604011c3cfe2d15530,19,35),(0x1b8355acb6d4d5cfc0b12,20,46),(0xc731bfea1d2ece5eb06,21,38),(0x3ac672748b6a3f3812b9c,21,56),(0xab28843d6affba855f88,22,24),(0x24e5c7e8d0f23720c9ca4,22,45),(0x1e02b55234a873f5cfc6,22,51),(0x18a3aa0253848adf53462,22,57),(0x15abe255edc64915c6bcc,24,24),(0x2c32be4f20cb1f4cba8ce,24,53),(0x5ccbd8020eb2c64d887c0,24,56),(0x1782942e9e2a7fb0077d8,25,25),(0x4f5c3e61ab1746dd3cc8,25,29),(0x484bff28b3fab6cc625c,25,38),(0xf3633cf04955dd1d7882,25,52),(0xd1e3a3017a798500d7c70,26,35),(0x1c22f9403491d387a9f1c,26,47),(0x3266156b7d55e243ff49e,26,56),(0x8a627a36c3ca6f6c8eb4,27,27),(0x1cc1deb4286b90dbcabe0,27,46),(0x48384ad9d9027bf29b2fa,27,56),(0x1cc1deb4286b90dbcabe0,29,48),(0x252f2dc8f7ef9fa9a410c,29,52),(0x1ef79d21ec52a25bfd504,29,54),(0x27364ccee2d8b71480f2,30,46),(0x1b99dbf7efbcba4ab63b6,32,53),(0x7de12b6085b6d9425fb20,32,54),(0x1715e67121dee119d0a14,32,56),(0x191ef708aa9857eb00358,33,35),(0x49bbfe47217b2b5235ea2,33,56),(0x34d2ae2630363471f4f78,33,57),(0xd1afa2149b2c7b9c0de4,35,42),(0x6fc38d841639938fc429,38,45),(0xf4f1642f4472ee5e23d1,38,46),(0x1e6a4aaeb4b1a5f58ad8,38,50),(0x177c6da98e548ad85e4c,38,56),(0xa38048de6533904b25c,39,46),(0x970fea6db8161ab79d4,39,49),(0xfcd7bfc1cb999818fed,39,51),(0x5098a02b21c80e6c374b,39,57),(0xbb1feaf2df86664c3463,40,57),(0x56596b3f3669d5b2d2fa,42,48),(0xa63041a4244350f9d07,42,51),(0x790671150f4a75eb855f,43,55),(0x1f9b28b38931148dc0e7a,44,44),(0xc3577a351789a5a7105,47,53)]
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
theorem conclusion : AffineWireTree.Solves t481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N481

namespace W113Vega13.C00.N482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7f0280a3768,0x110101001120,[.raw 2 0x35ddf5f 17 0x1310205380a22021a04190218020d0f0d]⟩,⟨2,0x41d94b5bf80,0x110211000111,[.raw 2 0x35f5fd5 21 0x538052f0220061f041b0419020f020e1411013702]⟩,⟨2,0x7949c730bee,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x592dc346126,0x1001210111000,[.raw 2 0x1f7757f 10 0x1370207040136020204]⟩,⟨2,0x1367a8e2a92,0x1001010110021,[.raw 2 0x1f775fd 17 0x5380a22021a04190218020d0f0d013102]⟩,⟨2,0x1fab8118608,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013902]⟩,⟨2,0x258029f52ba,0x110100201100,[.raw 2 0x35dff5f 28 0x1390131012d022308012a01290128012701261421141a461901af11]⟩,⟨2,0x157fca259ae,0x10100211100,[.raw 2 0x3ddfd5f 36 0x12e024b380536019635053201a0300a2f502d412b012a01e62358191c1201880e02a71b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t482.length) := [(0x6e317b6ae30,0,13),(0x1c160fdeb5c,2,38),(0x5b939994a1a0,3,13),(0xe80a127659a,3,38),(0xc0a59943ec,3,40),(0xb544a86c81d8,3,44),(0x6f92f0fa6d68,3,45),(0x67791d570582,3,47),(0x307b92a51c,3,53),(0x3fca7258592c,3,56),(0xd9055954370,6,6),(0x73b6cab7e54,6,13),(0xd925583f078,6,31),(0xc3bd525432,6,47),(0x7ebdb0d4dbda,6,49),(0x38f9f4df6692,6,53),(0x2682ce7e73b4,7,14),(0x39d01c29266c,9,13),(0xec1a2a24f5c,13,14),(0xe8efe0af48,13,21),(0x13ae98edb04,13,26),(0x1fd4eb86a3e6,13,35),(0x141f26471450,13,44),(0x759bb39a78a,13,46),(0x53dad8716ae,13,55),(0x58944da8644,14,24),(0x1aac98f7f7b0,14,35),(0x9b49ddfcf4,14,38),(0x1424bcffd3dc,14,43),(0xd1cba83d478,14,46),(0x11f9c120c8f4,14,47),(0xb246550f3cc,14,53),(0x2ad8263a65a0,14,56),(0xf55e9205230,14,57),(0xa2df5428da8,17,35),(0x5800b6cf6c,18,32),(0x172a14b5742,24,38),(0x2aadd8c0c41,24,47),(0x32f576df234,24,53),(0x1a7f7872c5a6,24,56),(0xa80ae95034c,24,57),(0x6bd0890ac6,25,45),(0x3b6a5990c6b8,26,35),(0x7f7644074,26,38),(0xfa0a6436f7e,26,45),(0xbb79aa0ff57,26,47),(0x5dd65a700e2,27,35),(0x46eb4fd5042c,31,35),(0x1e797fe45ba8,31,45),(0x33a79869046a,32,35),(0x2b43ca4063,32,44),(0x8b33d3a1d82,32,54),(0x3a966d1719,32,55),(0x20df17297f22,32,56),(0x3718c5e38c39,32,57),(0x1f12e53677fe,33,35),(0x5da34f9fe75,33,47),(0x22933f26f9cc,33,49),(0x52602967a37,35,38),(0xa0a2843692,35,40),(0x1888562ab0a,35,42),(0x21caf20e748,35,43),(0x1cded918dd62,43,44),(0x907afb390a1,43,49),(0x3f0a2794721,43,54),(0x1dae510faa56,43,55),(0x182a27ae4be7,43,56),(0x11a295925d6c,45,46),(0x39e465d93a68,45,49),(0x124b59e1aabc,45,51),(0xe0068e2d8be,46,46),(0x3624642212d,46,51),(0x1cded918dd62,46,53),(0xc1e6c30fefd,46,56),(0xb08a2e394c2,49,49),(0x3e5bafccc821,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb2db42a2104,![3,4,-3,0,0,-1,0,-2,-1,-2,0,1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N482

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve482 : AffineWireTree.Solves t482 goal := N482.conclusion
theorem solve481 : AffineWireTree.Solves t481 goal := N481.conclusion
theorem solve480 : AffineWireTree.Solves t480 goal := AffineWireTree.combine t480 l480 goal solve481 solve482
theorem solve479 : AffineWireTree.Solves t479 goal := N479.conclusion
theorem solve478 : AffineWireTree.Solves t478 goal := AffineWireTree.combine t478 l478 goal solve479 solve480
theorem solve477 : AffineWireTree.Solves t477 goal := N477.conclusion
theorem solve476 : AffineWireTree.Solves t476 goal := AffineWireTree.combine t476 l476 goal solve477 solve478
theorem solve475 : AffineWireTree.Solves t475 goal := N475.conclusion
theorem solve474 : AffineWireTree.Solves t474 goal := N474.conclusion
theorem solve473 : AffineWireTree.Solves t473 goal := N473.conclusion
theorem solve472 : AffineWireTree.Solves t472 goal := AffineWireTree.combine t472 l472 goal solve473 solve474
theorem solve471 : AffineWireTree.Solves t471 goal := AffineWireTree.combine t471 l471 goal solve472 solve475
theorem solve470 : AffineWireTree.Solves t470 goal := N470.conclusion
theorem solve469 : AffineWireTree.Solves t469 goal := AffineWireTree.combine t469 l469 goal solve470 solve471
theorem solve468 : AffineWireTree.Solves t468 goal := AffineWireTree.combine t468 l468 goal solve469 solve476
theorem solve467 : AffineWireTree.Solves t467 goal := N467.conclusion
theorem solve466 : AffineWireTree.Solves t466 goal := N466.conclusion
theorem solve465 : AffineWireTree.Solves t465 goal := AffineWireTree.combine t465 l465 goal solve466 solve467
theorem solve464 : AffineWireTree.Solves t464 goal := N464.conclusion
theorem solve463 : AffineWireTree.Solves t463 goal := N463.conclusion
theorem solve462 : AffineWireTree.Solves t462 goal := AffineWireTree.combine t462 l462 goal solve463 solve464
theorem solve461 : AffineWireTree.Solves t461 goal := N461.conclusion
theorem solve460 : AffineWireTree.Solves t460 goal := AffineWireTree.combine t460 l460 goal solve461 solve462
theorem solve459 : AffineWireTree.Solves t459 goal := AffineWireTree.combine t459 l459 goal solve460 solve465
theorem solve458 : AffineWireTree.Solves t458 goal := N458.conclusion
theorem solve457 : AffineWireTree.Solves t457 goal := N457.conclusion
theorem solve456 : AffineWireTree.Solves t456 goal := N456.conclusion
theorem solve455 : AffineWireTree.Solves t455 goal := AffineWireTree.combine t455 l455 goal solve456 solve457
theorem solve454 : AffineWireTree.Solves t454 goal := AffineWireTree.combine t454 l454 goal solve455 solve458
theorem solve453 : AffineWireTree.Solves t453 goal := N453.conclusion
theorem solve452 : AffineWireTree.Solves t452 goal := N452.conclusion
theorem solve451 : AffineWireTree.Solves t451 goal := N451.conclusion
theorem solve450 : AffineWireTree.Solves t450 goal := N450.conclusion
theorem solve449 : AffineWireTree.Solves t449 goal := AffineWireTree.combine t449 l449 goal solve450 solve451
theorem solve448 : AffineWireTree.Solves t448 goal := AffineWireTree.combine t448 l448 goal solve449 solve452
theorem solve447 : AffineWireTree.Solves t447 goal := AffineWireTree.combine t447 l447 goal solve448 solve453
theorem solve446 : AffineWireTree.Solves t446 goal := N446.conclusion
theorem solve445 : AffineWireTree.Solves t445 goal := N445.conclusion
theorem solve444 : AffineWireTree.Solves t444 goal := AffineWireTree.combine t444 l444 goal solve445 solve446
theorem solve443 : AffineWireTree.Solves t443 goal := AffineWireTree.combine t443 l443 goal solve444 solve447
theorem solve442 : AffineWireTree.Solves t442 goal := AffineWireTree.combine t442 l442 goal solve443 solve454
theorem solve441 : AffineWireTree.Solves t441 goal := AffineWireTree.combine t441 l441 goal solve442 solve459
theorem solve440 : AffineWireTree.Solves t440 goal := N440.conclusion
theorem solve439 : AffineWireTree.Solves t439 goal := N439.conclusion
theorem solve438 : AffineWireTree.Solves t438 goal := AffineWireTree.combine t438 l438 goal solve439 solve440
theorem solve437 : AffineWireTree.Solves t437 goal := N437.conclusion
theorem solve436 : AffineWireTree.Solves t436 goal := AffineWireTree.combine t436 l436 goal solve437 solve438
theorem solve435 : AffineWireTree.Solves t435 goal := N435.conclusion
theorem solve434 : AffineWireTree.Solves t434 goal := N434.conclusion
theorem solve433 : AffineWireTree.Solves t433 goal := AffineWireTree.combine t433 l433 goal solve434 solve435
theorem solve432 : AffineWireTree.Solves t432 goal := AffineWireTree.combine t432 l432 goal solve433 solve436
theorem solve431 : AffineWireTree.Solves t431 goal := N431.conclusion
theorem solve430 : AffineWireTree.Solves t430 goal := N430.conclusion
theorem solve429 : AffineWireTree.Solves t429 goal := AffineWireTree.combine t429 l429 goal solve430 solve431
theorem solve428 : AffineWireTree.Solves t428 goal := N428.conclusion
theorem solve427 : AffineWireTree.Solves t427 goal := N427.conclusion
theorem solve426 : AffineWireTree.Solves t426 goal := N426.conclusion
theorem solve425 : AffineWireTree.Solves t425 goal := AffineWireTree.combine t425 l425 goal solve426 solve427
theorem solve424 : AffineWireTree.Solves t424 goal := N424.conclusion
theorem solve423 : AffineWireTree.Solves t423 goal := N423.conclusion
theorem solve422 : AffineWireTree.Solves t422 goal := AffineWireTree.combine t422 l422 goal solve423 solve424
theorem solve421 : AffineWireTree.Solves t421 goal := AffineWireTree.combine t421 l421 goal solve422 solve425
theorem solve420 : AffineWireTree.Solves t420 goal := AffineWireTree.combine t420 l420 goal solve421 solve428
theorem solve419 : AffineWireTree.Solves t419 goal := AffineWireTree.combine t419 l419 goal solve420 solve429
theorem solve418 : AffineWireTree.Solves t418 goal := AffineWireTree.combine t418 l418 goal solve419 solve432
theorem solve417 : AffineWireTree.Solves t417 goal := AffineWireTree.combine t417 l417 goal solve418 solve441
theorem solve416 : AffineWireTree.Solves t416 goal := N416.conclusion
theorem solve415 : AffineWireTree.Solves t415 goal := N415.conclusion
theorem solve414 : AffineWireTree.Solves t414 goal := N414.conclusion
theorem solve413 : AffineWireTree.Solves t413 goal := N413.conclusion
theorem solve412 : AffineWireTree.Solves t412 goal := AffineWireTree.combine t412 l412 goal solve413 solve414
theorem solve411 : AffineWireTree.Solves t411 goal := N411.conclusion
theorem solve410 : AffineWireTree.Solves t410 goal := AffineWireTree.combine t410 l410 goal solve411 solve412
theorem solve409 : AffineWireTree.Solves t409 goal := AffineWireTree.combine t409 l409 goal solve410 solve415
theorem solve408 : AffineWireTree.Solves t408 goal := N408.conclusion
theorem solve407 : AffineWireTree.Solves t407 goal := AffineWireTree.combine t407 l407 goal solve408 solve409
theorem solve406 : AffineWireTree.Solves t406 goal := AffineWireTree.combine t406 l406 goal solve407 solve416
theorem solve405 : AffineWireTree.Solves t405 goal := N405.conclusion
theorem solve404 : AffineWireTree.Solves t404 goal := N404.conclusion
theorem solve403 : AffineWireTree.Solves t403 goal := N403.conclusion
theorem solve402 : AffineWireTree.Solves t402 goal := N402.conclusion
theorem solve401 : AffineWireTree.Solves t401 goal := N401.conclusion
theorem solve400 : AffineWireTree.Solves t400 goal := AffineWireTree.combine t400 l400 goal solve401 solve402
theorem solve399 : AffineWireTree.Solves t399 goal := AffineWireTree.combine t399 l399 goal solve400 solve403
theorem solve398 : AffineWireTree.Solves t398 goal := AffineWireTree.combine t398 l398 goal solve399 solve404
theorem solve397 : AffineWireTree.Solves t397 goal := AffineWireTree.combine t397 l397 goal solve398 solve405
theorem solve396 : AffineWireTree.Solves t396 goal := AffineWireTree.combine t396 l396 goal solve397 solve406
theorem solve395 : AffineWireTree.Solves t395 goal := N395.conclusion
theorem solve394 : AffineWireTree.Solves t394 goal := N394.conclusion
theorem solve393 : AffineWireTree.Solves t393 goal := AffineWireTree.combine t393 l393 goal solve394 solve395
theorem solve392 : AffineWireTree.Solves t392 goal := AffineWireTree.combine t392 l392 goal solve393 solve396
theorem solve391 : AffineWireTree.Solves t391 goal := N391.conclusion
theorem solve390 : AffineWireTree.Solves t390 goal := N390.conclusion
theorem solve389 : AffineWireTree.Solves t389 goal := AffineWireTree.combine t389 l389 goal solve390 solve391
theorem solve388 : AffineWireTree.Solves t388 goal := N388.conclusion
theorem solve387 : AffineWireTree.Solves t387 goal := AffineWireTree.combine t387 l387 goal solve388 solve389
theorem solve386 : AffineWireTree.Solves t386 goal := N386.conclusion
theorem solve385 : AffineWireTree.Solves t385 goal := N385.conclusion
theorem solve384 : AffineWireTree.Solves t384 goal := AffineWireTree.combine t384 l384 goal solve385 solve386
theorem solve383 : AffineWireTree.Solves t383 goal := AffineWireTree.combine t383 l383 goal solve384 solve387
theorem solve382 : AffineWireTree.Solves t382 goal := AffineWireTree.combine t382 l382 goal solve383 solve392
theorem solve381 : AffineWireTree.Solves t381 goal := AffineWireTree.combine t381 l381 goal solve382 solve417
theorem solve380 : AffineWireTree.Solves t380 goal := AffineWireTree.combine t380 l380 goal solve381 solve468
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
    have v380 : Valid t380 x := by
      refine push_valid 38 t320 ⟨negLinear l320, true⟩ x v320 ?_
      change 0 < evalLinear (negLinear l320) x
      rw [evalLinear_neg, e320]
      exact neg_pos.mpr (hneg 4668 (by decide))
    exact solve380 x (fun j => hw.nonneg _) (weights_mass w hw) v380
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
