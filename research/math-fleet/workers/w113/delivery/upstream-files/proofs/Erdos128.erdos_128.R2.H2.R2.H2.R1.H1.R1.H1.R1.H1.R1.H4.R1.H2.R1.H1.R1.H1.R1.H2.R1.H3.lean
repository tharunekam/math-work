import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
def t3570 := AffineClosure.negative t3266 l3266
def l3570 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3571 := AffineClosure.positive t3570 l3570
def l3571 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3572 := AffineClosure.positive t3571 l3571
def t3573 := AffineClosure.negative t3571 l3571
def l3573 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3574 := AffineClosure.positive t3573 l3573
def l3574 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3575 := AffineClosure.positive t3574 l3574
def t3576 := AffineClosure.negative t3574 l3574
def t3577 := AffineClosure.negative t3573 l3573
def t3578 := AffineClosure.negative t3570 l3570
def l3578 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3579 := AffineClosure.positive t3578 l3578
def l3579 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3580 := AffineClosure.positive t3579 l3579
def l3580 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3581 := AffineClosure.positive t3580 l3580
def l3581 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3582 := AffineClosure.positive t3581 l3581
def t3583 := AffineClosure.negative t3581 l3581
def l3583 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3584 := AffineClosure.positive t3583 l3583
def t3585 := AffineClosure.negative t3583 l3583
def t3586 := AffineClosure.negative t3580 l3580
def l3586 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3587 := AffineClosure.positive t3586 l3586
def t3588 := AffineClosure.negative t3586 l3586
def t3589 := AffineClosure.negative t3579 l3579
def l3589 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3590 := AffineClosure.positive t3589 l3589
def l3590 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3591 := AffineClosure.positive t3590 l3590
def t3592 := AffineClosure.negative t3590 l3590
def l3592 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3593 := AffineClosure.positive t3592 l3592
def l3593 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3594 := AffineClosure.positive t3593 l3593
def t3595 := AffineClosure.negative t3593 l3593
def t3596 := AffineClosure.negative t3592 l3592
def t3597 := AffineClosure.negative t3589 l3589
def t3598 := AffineClosure.negative t3578 l3578
def l3598 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3599 := AffineClosure.positive t3598 l3598
def l3599 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3600 := AffineClosure.positive t3599 l3599
def l3600 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3601 := AffineClosure.positive t3600 l3600
def t3602 := AffineClosure.negative t3600 l3600
def t3603 := AffineClosure.negative t3599 l3599
def t3604 := AffineClosure.negative t3598 l3598
end W113Vega13.C00

namespace W113Vega13.C00.N3572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x71c06c3d008dbcac,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13502012c020404]⟩,⟨2,0x1334bbc2ebaa7a358,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x1755a47d695b95940,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x169d530a675d5de8c,0x1002010101110,[.raw 2 0x1ff7757 12 0x12f020133012e012c020c08]⟩,⟨2,0x43628b58165c51e4,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f020133012e012c02240223020c0c]⟩,⟨2,0x1de396561f21ad74,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0x205593d4e19146090,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13502322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x29f02e2bf870a078,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13302012f012e012c0224020c0a]⟩,⟨2,0x34928f85fd2c3844,0x110101210001,[.raw 2 0x35dddfd 16 0x133012e012c02240223020c0c012f02]⟩,⟨2,0xc1d4b971e012da0c,0x1101210000,[.raw 2 0x3f5ddff 16 0x13302012f012e012c02240223020c0c]⟩,⟨2,0x609cb8a74392c386,0x1110010201111,[.raw 2 0x15f7f55 16 0x12f012e012c02240223020c0c013302]⟩,⟨2,0x3406d43f0e124e2,0x1110210001111,[.raw 2 0x15f7f55 14 0x12f012e012c0224020c0a013302]⟩,⟨2,0x3f84e36fa530ce08,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020404]⟩,⟨2,0x733d6768f4a6eb0c,0x112101010001,[.raw 2 0x35dddfd 12 0x133012e012c020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3572.length) := [(0x1fe9011e5d491d848,3,38),(0x48d22e6936de9ac,3,40),(0x102f5391aa1124100,13,13),(0x12428d26fc6818e58,13,14),(0x5e7e770203de680,13,18),(0x1d5b9f410745fffdc,13,44),(0x1381be16dc974500,14,14),(0x43b104cb70982f08,14,18),(0x46a4f88380b72248,14,22),(0x782be94c0c2b684,14,39),(0x16142d0ef6b8f04a0,14,45),(0x74fb3a99ff39e380,14,47),(0x6b9c8b5f87c67738,16,26),(0x1fb9886dad55b2800,16,46),(0x15ee7810e0a010a0,17,25),(0x2f3f3b8101ef340,18,24),(0x2f3f3b8101ef340,18,32),(0x3319d9d561766968,18,33),(0x761e14c284d6020,18,46),(0x2b4f3d961fd7c8b0,19,26),(0x761e14c284d6020,19,52),(0x1f8ff79c13920b98,21,31),(0x13d98712e39f40628,21,53),(0x12fa8458d0811d60,22,25),(0x285b49de0fb8d570,22,26),(0xa82a543a5555c538,22,31),(0xc3437413c2834338,23,25),(0x21debdea88337620,23,53),(0x49178d6ec5c9e3d0,24,25),(0x6c784445ae6b20480,24,35),(0x258a1d3fb78a3518,24,45),(0x286e0993c07548fa8,24,52),(0x6ddb20348578848,25,31),(0x8a89f6b9bb540260,25,33),(0x1fd7b7c88378fad4,25,38),(0x22b0f131b2d794d4,25,39),(0xf4921b472b85af88,26,26),(0x4885780d1f7d84108,26,35),(0xd02c3e2e710b3dc8,26,45),(0x114b25dda9e895938,26,47),(0x7c1c95618c4ee604,26,49),(0x282fb210b73e7d6e4,26,53),(0xc369048521b97170,27,35),(0x92545f72ed61e0f8,27,45),(0xc369048521b97170,27,51),(0x61b4824290dcb8b8,27,52),(0x36e94280949261044,28,46),(0x4568ea0229b8cd63c,29,51),(0xf408e1b57e3e99b0,30,46),(0x442e7d4fdeafc440,30,53),(0x1fa6b48ed60df2e8,31,33),(0x7f3a87354309ad30,31,53),(0xfcbbd1a5e3db2a68,33,33),(0x4a113170e8cff81f0,33,35),(0x173911d02929b8284,33,43),(0x7afc680700ce928,33,53),(0xa5af2a32f18ade20,35,38),(0x8caac7a9c11f3320,35,40),(0xaf70093e5fd680a0,35,41),(0xd62fb542d041f7c0,35,42),(0x9b8cb30e71014fd6,38,53),(0x465183e6f0707e5a,39,46),(0x32c36c0364bc1d9d,39,51),(0x6b280b779474ece4,39,52),(0x9b528fde2c3ab78,40,46),(0x22a32c205d21a78b,40,51),(0xa3e6334e5906897e,41,46),(0x29d85dc555617478,41,51),(0x2f24c304e2fae562,41,52),(0x339cfc24448ed91c,42,45),(0x441705019a5ec83c,42,46),(0x21b2ca2cc372b1bb,42,51),(0x475272b9ba87de983,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3572

namespace W113Vega13.C00.N3575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3ed72,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f5ec,0x110201000110,[.raw 2 0x35fdfd7 8 0x134020136020704]⟩,⟨2,0x1febd,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304013502]⟩,⟨2,53562,0x1001210111001,[.raw 2 0x1f7757d 8 0x136020704013402]⟩,⟨2,32449,0x110012001111,[.raw 2 0x35f7f55 8 0x137020133020c04]⟩,⟨2,15864,0x1102110000,[.raw 2 0x3f5f5ff 8 0x133020137020c04]⟩,⟨2,53444,0x1101210000,[.raw 2 0x3f5ddff 10 0x1330201370222020c06]⟩,⟨2,51373,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404012f02]⟩,⟨2,40415,0x110101210001,[.raw 2 0x35dddfd 16 0x133012e012c02240223020c0c012f02]⟩,⟨2,19624,0x121001010011,[.raw 2 0x377ddf5 8 0x135020132020304]⟩,⟨2,28210,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020c04013702]⟩,⟨2,61480,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135022404]⟩,⟨2,38399,0x1110010201111,[.raw 2 0x15f7f55 10 0x1370222020c06013302]⟩,⟨2,82022,0x112011000011,[.raw 2 0x35f5ff5 12 0x12c020133012f012e020c08]⟩,⟨2,6525,0x112101010001,[.raw 2 0x35dddfd 12 0x133012e012c020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3575.length) := [(5945,0,0),(11018,0,1),(11728,0,2),(11087,0,3),(10936,0,4),(11412,0,5),(10840,0,6),(11009,0,7),(11054,0,8),(11000,0,9),(10565,0,10),(11511,0,11),(12193,0,12),(5727,1,1),(10690,1,2),(11069,1,3),(11958,1,4),(11388,1,5),(11382,1,6),(10865,1,7),(11208,1,8),(11072,1,9),(10875,1,10),(11235,1,11),(11101,1,12),(0xc3979,1,52),(5884,2,2),(11165,2,3),(10670,2,4),(11548,2,5),(10878,2,6),(11275,2,7),(11084,2,8),(11194,2,9),(10773,2,10),(11207,2,11),(12053,2,12),(5634,3,3),(11216,3,4),(11276,3,5),(0x55405c,3,6),(11245,3,7),(11240,3,8),(11202,3,9),(11263,3,10),(11165,3,11),(11133,3,12),(0x2a309,3,14),(0x77d59,3,24),(25720,3,25),(0x23f33,3,32),(47891,3,38),(37966,3,49),(0xc21ab,3,55),(5827,4,4),(10650,4,5),(11598,4,6),(11177,4,7),(11181,4,8),(11145,4,9),(11433,4,10),(11373,4,11),(10661,4,12),(90333,4,44),(5387,5,5),(11172,5,6),(11525,5,7),(11095,5,8),(11223,5,9),(11365,5,10),(11289,5,11),(11377,5,12),(5674,6,6),(11025,6,7),(11285,6,8),(11177,6,9),(11347,6,10),(11137,6,11),(10693,6,12),(5597,7,7),(11269,7,8),(11287,7,9),(11282,7,10),(10920,7,11),(11034,7,12),(5615,8,8),(11246,8,9),(11415,8,10),(11167,8,11),(10973,8,12),(5658,9,9),(11391,9,10),(10993,9,11),(10935,9,12),(5910,10,10),(10860,10,11),(10302,10,12),(5748,11,11),(11584,11,12),(0x7779c,11,46),(6299,12,12),(0xa6121,12,46),(0x472d1,12,54),(59436,13,36),(0x48e02,13,44),(91119,13,46),(0x365be,14,36),(34833,16,55),(78921,18,46),(0x2d901,22,43),(0x126af4,24,35),(0x910f2,24,36),(0x5fbaa,24,54),(0x5fd6d,25,36),(12458,25,40),(0x3d172,25,44),(0x3aa86,25,54),(18221,31,50),(0xf569f,32,36),(0x159ecf,34,43),(67657,34,52),(0x37027c,34,55),(0xb1988,35,36),(0x1331da,35,45),(0x60d47,35,46),(0xeebe2,35,47),(0xd08c0,35,50),(0x3e5dc,35,52),(0x66c69,35,54),(0x1a6b0a,36,46),(0x13a957,36,48),(0xb1986,36,50),(0x861d3,36,51),(0xcf1c2,36,52),(26626,40,46),(4842,40,51),(0x5ae14,43,45),(0x37f9f,43,47),(0x4b64b,43,48),(46656,43,50),(0x938d6,43,51),(0x35be6,43,52),(0xab338,43,54),(0x1e55f4,44,46),(0xeb855,44,48),(0x2b86e,44,50),(0x110d7a,44,51),(0x298e4,44,55),(0x4975d,45,52),(0x3f3d6,46,46),(45071,46,49),(4993,46,55),(0x2374d,47,47),(0xf3bb3,47,50),(62034,48,52),(0x89e32,48,54),(0x4c340,50,50),(0xb5df6,50,54),(0x653b6,51,51),(0x5e9cd,51,52),(0x42d49,52,52),(0x1ce07,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(299,![28,-8,26,-2,-19,6,-14,-3,-6,-6,-23,10,40]),(415,![2,-40,-28,24,9,-7,36,16,0,-6,11,13,31]),(568,![10,40,-23,-4,38,-12,12,-21,-5,-18,-27,25,13]),(3585,![13,27,6,4,-25,-40,10,23,-7,2,19,12,-1])]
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
theorem conclusion : AffineWireTree.Solves t3575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3575

namespace W113Vega13.C00.N3576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ca8e7c0a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c662114,0x1002100111100,[.raw 2 0x1fdf55f 12 0x137012f012e020608012c02]⟩,⟨2,0x10488904,0x110201000110,[.raw 2 0x35fdfd7 8 0x134020136020704]⟩,⟨2,0x2da5fb8b0,0x110201001110,[.raw 2 0x35fdf57 10 0x12d0201370207020006]⟩,⟨2,0x31142a2e,0x1001210111001,[.raw 2 0x1f7757d 8 0x136020704013402]⟩,⟨2,0x730330c6,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13302012f012e012c020c08]⟩,⟨2,0xa9162586,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13702030405340533052e0a2c0a23021f021a0218040e0f13]⟩,⟨2,0xe0e7e984,0x1001210111000,[.raw 2 0x1f7757f 12 0x13702070203060134020004]⟩,⟨2,0xba67d248,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404012f02]⟩,⟨2,0x29cc5a6e,0x112011000111,[.raw 2 0x35f5fd5 25 0x5340533052e0a2c0a23021f021a0218040e0f130137020304]⟩,⟨2,0x97f5e608,0x112011000011,[.raw 2 0x35f5ff5 12 0x12c020137012f012e020608]⟩,⟨2,0x22e9cac0,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f012e012c020c08013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3576.length) := [(0x515ff2f7a,1,52),(0x841531e7c,2,43),(0x1670c7af48,3,13),(0x34002f074,3,15),(0x20f1d86dc,3,25),(0x845701cd0,3,26),(0x15134c0c70,3,32),(0x6d8969e8c,3,33),(0x1da07518,6,13),(0xc9148c68,6,16),(0x3582cd750,6,36),(0x7e127d560,6,55),(0xb1df7094,12,14),(0x1d8068e34,13,13),(0x64a7251c,13,14),(0x2925c91c,13,31),(0x70ab73a,13,40),(0x96226a78,13,44),(0xa2241e20,14,35),(0xd3551ca6,14,50),(0x71dfcf48,18,25),(0x11caf8634,18,46),(0x66b887cfc,21,35),(0xd3551ca6,22,52),(0xf0105498,24,31),(0x34ea61660,24,35),(0x2abcfca8,24,36),(0x22ae169c,24,40),(0x5aeda5756,24,44),(0x409195b24,24,50),(0x8154b3c9c,24,54),(0x36f37248c,24,55),(0xad957ce78,25,36),(0x1161ca2,25,40),(0xad80f9226,25,44),(0x19bee188e,25,45),(0x4479a1b4,25,46),(0x319264a,25,53),(0xf6e3c26b6,25,55),(0x11d671b2bc,26,35),(0x726a7efe,26,43),(0x1d673fdde,26,45),(0x87a56cc,26,51),(0x36d366dd2,28,46),(0x57b2550,30,46),(0x5b2dc1ac4,31,35),(0x4775c380e,31,50),(0x37d7f3656,31,51),(0xf9dd01b8,31,53),(0x119888f104,32,35),(0x20ec7319e8,32,36),(0x2626f21d8,32,43),(0xdb9923a26,32,44),(0x136c6e54ea,32,55),(0x68d7b3714,33,35),(0xd4677f9e0,33,36),(0x14197f990,33,43),(0x7a5789612,34,46),(0x4cbac3440,34,52),(0xac09889ae,35,51),(0x782401,40,46),(0x27bee6b9,41,46),(0x53d6e391,42,46),(0xd9644a478,43,47),(0x2ba02f23a,44,46),(0x66db6df41,45,47),(0x77c820e5,46,51),(0x1108b8880,47,47),(0x8be390d57,47,50),(0x93ef04460,47,52),(0x83bba77cb,52,52),(0x14810c3303,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3576

namespace W113Vega13.C00.N3577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f8d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,90059,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x211a0,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404012f02]⟩,⟨2,18192,0x110101210001,[.raw 2 0x35dddfd 16 0x133012e012c02240223020c0c012f02]⟩,⟨2,31154,0x1110010201110,[.raw 2 0x15f7f57 14 0x1360222020c0203080133020004]⟩,⟨2,36797,0x110210001111,[.raw 2 0x35f7f55 14 0x12f012e012c0224080133020c04]⟩,⟨2,49689,0x1110010201111,[.raw 2 0x15f7f55 16 0x12f012e012c02240223020c0c013302]⟩,⟨2,38599,0x112101010001,[.raw 2 0x35dddfd 12 0x133012e012c020c08012f02]⟩,⟨2,8113,0x110012000111,[.raw 2 0x35f7fd5 12 0x1360200040133020c020306]⟩,⟨2,36461,0x1110012000111,[.raw 2 0x15f7fd5 12 0x136020c0200060133020304]⟩,⟨2,31285,0x1102111000,[.raw 2 0x3f5f57f 12 0x1330203040136020c020006]⟩,⟨2,40760,0x1101210000,[.raw 2 0x3f5ddff 16 0x13302012f012e012c02240223020c0c]⟩,⟨2,70039,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304013502]⟩,⟨2,51129,0x1002010101110,[.raw 2 0x1ff7757 12 0x12f020133012e012c020c08]⟩,⟨2,33391,0x1001010101210,[.raw 2 0x1f77777 14 0x12f0201360133012e020c02000a]⟩,⟨2,8689,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x133020c0401360203020006]⟩,⟨2,91185,0x1001102111000,[.raw 2 0x1f5f57f 12 0x133020c0203060136020004]⟩,⟨2,18202,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135022404]⟩,⟨2,15901,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f020133012e012c02240223020c0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3577.length) := [(9459,0,0),(18415,0,1),(18273,0,2),(18497,0,3),(18657,0,4),(18689,0,5),(18273,0,6),(18894,0,7),(18337,0,8),(18354,0,9),(18209,0,10),(18261,0,11),(18300,0,12),(30605,0,43),(10138,1,1),(18842,1,2),(18486,1,3),(16982,1,4),(17738,1,5),(18256,1,6),(20103,1,7),(18282,1,8),(18273,1,9),(18910,1,10),(18174,1,11),(18397,1,12),(9537,2,2),(18415,2,3),(17642,2,4),(18090,2,5),(18826,2,6),(18773,2,7),(18042,2,8),(18021,2,9),(18678,2,10),(18614,2,11),(19379,2,12),(9217,3,3),(18445,3,4),(18461,3,5),(18472,3,6),(18444,3,7),(18433,3,8),(18456,3,9),(18496,3,10),(18480,3,11),(18484,3,12),(0x56360,3,23),(0x332ff,3,24),(5947,3,38),(0x1fb15,3,40),(0x17a32d,3,45),(0x11eeb7,3,46),(0x11bc24,3,50),(10007,4,4),(19178,4,5),(18282,4,6),(17231,4,7),(18932,4,8),(18913,4,9),(18042,4,10),(18604,4,11),(17679,4,12),(9455,5,5),(18390,5,6),(17983,5,7),(18543,5,8),(18560,5,9),(18178,5,10),(18486,5,11),(18265,5,12),(9369,6,6),(18225,6,7),(18221,6,8),(18240,6,9),(18432,6,10),(18528,6,11),(19175,6,12),(10162,7,7),(18053,7,8),(18048,7,9),(18683,7,10),(18009,7,11),(18492,7,12),(0xdcf46,7,36),(9446,8,8),(18886,8,9),(18458,8,10),(18438,8,11),(17647,8,12),(9432,9,9),(18491,9,10),(18465,9,11),(17672,9,12),(9334,10,10),(18438,10,11),(18495,10,12),(9285,11,11),(18627,11,12),(0x25608,11,46),(10203,12,12),(0x14c832,12,46),(0x515fc,13,44),(0x1e012,13,46),(0xdc461,15,36),(15024,16,51),(0x5e3fd,18,43),(0x5e325,18,48),(0x293e2,18,54),(0x18767,20,54),(0x4da75,22,43),(21446,23,53),(0xc9174,24,35),(67433,24,45),(2386,24,53),(39692,24,54),(0xcb3dc,25,36),(21656,25,40),(68511,25,44),(0x44058,26,36),(0x1e8b9,27,54),(0x1d180,29,44),(0x29b68,29,54),(0x19d8d,31,54),(0x54289,32,36),(0x5c64f,33,36),(0x1e920a,34,36),(0x2b41a0,34,46),(62515,34,51),(0xaaf92,35,43),(0x98b82,35,46),(0x333467,35,47),(0x1ce69,35,50),(0x3f2edf,36,46),(0x4f91a,36,48),(60,36,50),(0x34e4f8,36,51),(0xaefd7,36,53),(0x11d311,36,54),(31001,40,46),(17430,40,48),(30964,40,51),(0xb2659,43,45),(0x4bb04,43,48),(0xa0145,43,51),(28687,43,52),(0x2611b8,44,46),(0xe21d4,44,51),(0xe7ed1,44,54),(0x80d48,45,50),(56081,45,54),(0x14c5aa,46,54),(0xabd09,47,50),(0x36965,47,54),(0x59a68,50,50),(0x1f77f,50,51),(0x8fe06,51,51),(0x931d2,51,54),(84356,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94180,![0,3,-1,0,4,-3,0,0,0,0,-3,2,2]),(658,![7,21,-17,0,2,-1,-18,20,13,13,2,-9,-40]),(241,![40,-12,-5,0,15,21,-5,27,-20,-20,-22,-9,6]),(2110,![0,39,19,0,-40,-18,4,38,-14,-14,9,-6,21])]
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
theorem conclusion : AffineWireTree.Solves t3577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3577

namespace W113Vega13.C00.N3582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xbb45c09a060c2d8,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x1340133013106012f012e012c022408]⟩,⟨2,0x28589599a3a6cea2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x37dcda0693de303c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x1a11798e096769e6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x61227b9c29efb68,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,0x1746fce40bd1497a,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13401330131012f012e0a012c02]⟩,⟨2,0x28a3e68ade4ef894,0x1101210000,[.raw 2 0x3f5ddff 27 0x13302053805350534052e0f23031f011601120410010e05000f17]⟩,⟨2,0x212522a777256fd0,0x1201111000,[.raw 2 0x3f7d57f 14 0x1340133012d0601360224020b06]⟩,⟨2,0x2278bf63b1027bd4,0x110201001110,[.raw 2 0x35fdf57 32 0x12d0205373c362835733432332d32372c322b012a01b4240c1d0e1806127d1b]⟩,⟨2,0x18c915dd9c9d8e,0x1002100110100,[.raw 2 0x1fdf5df 18 0x136013401330131012b0a0134012d012c06]⟩,⟨2,0x45b96575b8318dbc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x2dac2a18e9b8d172,0x110210001111,[.raw 2 0x35f7f55 16 0x12f012e012c02240801340133013106]⟩,⟨2,0x1f79f63345fe4d4a,0x110101010021,[.raw 2 0x35dddfd 20 0x138013501340133012e012d012c022410012f02]⟩,⟨2,0xda4ac9d51485b50,0x1110210000111,[.raw 2 0x15f7fd5 14 0x1360224020b0601340133012d06]⟩,⟨2,0x555ba571047a4e0,0x1110210001111,[.raw 2 0x15f7f55 14 0x1360134012d0224020b0a013302]⟩,⟨2,0x145deefc3a3d5786,0x1112010000111,[.raw 2 0x15f7fd5 12 0x136020b0401340133012d06]⟩,⟨2,0x34da6c434b09b4c2,0x1001010101120,[.raw 2 0x1f7775f 20 0x12f020138013501340133012e012d012c022410]⟩,⟨2,0x13b62f09d1e6cd1c,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f0214351e330f320531232e192c0128642464230420061d02151400411b]⟩,⟨2,0x1214d8034b448204,0x110101210001,[.raw 2 0x35dddfd 31 0x14351e330f320531232e192c0128642464230420061d02151400411b012f02]⟩,⟨2,0x80b12c8643ffe14,0x1101001010021,[.raw 2 0x177ddfd 20 0x13502013801340133012f012e012d012c022410]⟩,⟨2,0x2e04859e867e79b8,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1350201340132012d012c012b0a]⟩,⟨2,0x2d39a64223af7596,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0x92b897303612ef2,0x1020110101100,[.raw 2 0x1fd775f 22 0x1340132012d060138013501340133012e012d012c0e]⟩,⟨2,0x167b0e08ab8f2c10,0x1001001210011,[.raw 2 0x1f7ddf5 24 0x138013501340133012d02000c01340132012d012c012b0a]⟩,⟨2,0x14016d47fe2245e4,0x1011011200011,[.raw 2 0x1d75ff5 18 0x138023401330131012d012c02000e012b02]⟩,⟨2,0x3634a18af7c9744,0x110110000121,[.raw 2 0x35d7fdd 20 0x136012c012b0224080138013502340133022d0a]⟩,⟨2,0x34c3e1b634a2e90,0x1001001111020,[.raw 2 0x1f7d57f 20 0x138013502340133022d0a0136012c012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3582.length) := [(0x8074083afb9d780,3,38),(0xc3f42ef7c27ca5a,13,44),(0x2b3755f59bd0f5f4,13,46),(0x33078543afb9e81e,13,51),(0x5518ec13363caf7c,14,29),(0xf7a1c139fc31b32,14,44),(0xb9d76b0064d38c02,14,52),(0x175dbc0338b31b92,14,54),(0x128126265c3fd216,15,52),(0x34b39ef597fb6af4,16,31),(0x15086cd97040d55c,16,46),(0x57644caee5e890e4,16,52),(0xd4f2a8fb021ff13a,16,56),(0x5a506045541627a,17,45),(0xb1a48b94dba174f4,18,24),(0x2026ed664bef1dbc,18,52),(0x1553cfc3bd29f8376,18,53),(0x17e592ac6125e3db0,18,56),(0x1bb2f8cd8c6f38f8,22,24),(0x5051622b2c7c724,22,31),(0xdb870fdaf108112a,22,43),(0xba5709e58732ac20,22,52),(0x1266746132636e878,24,35),(0xb0ee728f6685ca20,24,36),(0x14667e57c1df58d8,24,50),(0x1ff253abbfacc328,24,52),(0xafee05a0533a5ace,24,56),(0xa52eb66a59d66886,25,44),(0xad6d78e8d6810b0c,25,54),(0x44ea2163c2d6632c,26,36),(0x1672be3a849c0300,26,52),(0x1c77ae149315f2d6,28,53),(0x236a82c1c6ab89dc,29,46),(0x42e618f3b61b5f4e,29,56),(0x3efa68aa2bb62e80,31,36),(0x5d3235f73706140,31,40),(0x9874f5ac6b2d6462,31,44),(0x3726d61c2a588700,31,50),(0x477c5e4d78fb5bc0,31,54),(0xbe9346368fad7a88,32,36),(0x1b6a484fdfcef366c,33,36),(0x3f670c5105902f28,33,44),(0x341c55a9ef51db16,33,50),(0xb76dab000553eb86,35,55),(0x153aca8d7d6a5981,38,45),(0x11a3569ae7cd3b9f,39,51),(0x14ffad59743d6e26,39,56),(0x291aa87d1663d34d,40,46),(0x2cb3408ac0bc0367,40,51),(0x2166379063770d96,40,52),(0x16fcce62841a221a,41,46),(0x6d5ff7b23602f32,42,46),(0x5fc283ea448dd,42,52),(0x6f67a43cea5c4af,42,56),(0x217efada34c1b7b86,43,43),(0x8135d2a61669b0b3,43,45),(0xc9b5b7e6f8e39551,44,44),(0x17d988511759128,46,46),(0x3ca60ed50231538a,50,54),(0x2bfa89c4105d0d79b,51,51),(0x2acf0d2f52fb5206,51,55),(0x168cfcc4239aded15,53,53),(0x32a6c6ac9abbed01,54,54),(0x1caee40d47df7fac9,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3582

namespace W113Vega13.C00.N3584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x173ee55d07526ac6646a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x8af0a1a168d588e84fa,0x2101110000,[.raw 2 0x3fdd5ff 14 0x1330201340131012f012e012c0a]⟩,⟨2,0xf4f64110656fd676684,0x1101210000,[.raw 2 0x3f5ddff 21 0x133020a3505340532052e1423041f021604100f11]⟩,⟨2,0x19c6c27bea31476519e0,0x1001010110021,[.raw 2 0x1f775fd 25 0xa370a3605350a34052b0a241422021f021d06191e15012d02]⟩,⟨2,0x12128ba9c91716f7a678,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0xa86605aeeaa78f855cc,0x1001210110001,[.raw 2 0x1f775fd 33 0x5f3832373c360a3573340f3364320a2c372b022a018224121d101901a01b012d02]⟩,⟨2,0xbd6afc126d3a84d7576,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x8cec9ac3839a0996dea,0x110201001110,[.raw 2 0x35fdf57 33 0x12d025f3832373c360a3573340f3364320a2c372b022a018224121d101901a01b]⟩,⟨2,0x131947538ad1d5731baa,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x1837c7fa0ab7ff4b9356,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x5e9b7f3d989dd0805e6,0x1002010111001,[.raw 2 0x1ff757d 27 0x134021e3605351e330531052e192d0a2c192b0127061d060e3217]⟩,⟨2,0x11d597cae32b021b8b2,0x102101111000,[.raw 2 0x37dd57f 36 0x6873803a93702933301c82d02932b0828112704a6233c201e1e1e1c1e1208e519013602]⟩,⟨2,0xa70006665814335a32,0x110210000111,[.raw 2 0x35f7fd5 18 0x136012c012b022408023401330131012d08]⟩,⟨2,0x58fbf9414110f72abb4,0x1112010000111,[.raw 2 0x15f7fd5 12 0x136020b0401340133012d06]⟩,⟨2,0xeb33fb8cfb979d49fe,0x1110210001111,[.raw 2 0x15f7f55 23 0x5380a3605350a340531052e0a24041f06101413013302]⟩,⟨2,0x18abacb2749eb3dfcd0,0x1012010000111,[.raw 2 0x1df7fd5 36 0x1360206873803a93702933301c82d02932b0828112704a6233c201e1e1e1c1e1208e519]⟩,⟨2,0x64072246cb55b89ad8,0x110101200110,[.raw 2 0x35ddfd7 34 0x5371436193355320f3101c82d0f2c692b042a3c2401fa23241d201901dc1b013402]⟩,⟨2,0x1164001d1d8219f2555e,0x100101111002,[.raw 2 0x37dd57f 10 0x1380224022306013602]⟩,⟨2,0x77804055d0c4d70c58,0x12110101100,[.raw 2 0x3dd775f 18 0x13401330132012f012e012d012c0e013502]⟩,⟨2,0x15eeee810c292e5b3832,0x210110101100,[.raw 2 0x3dd775f 14 0x1340132012d012c012b0a013502]⟩,⟨2,0x103a45c3e1c635344a8c,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0x1864c96a1bad39008c46,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f020f351e330f320a31232e192c01285a2464230420061d02191e00411b]⟩,⟨2,0x1f16bbd1cc02affe24,0x1001001210011,[.raw 2 0x1f7ddf5 26 0x136013501340133012d022402230e01340132012d012c012b0a]⟩,⟨2,0x2c47a3c291f585e3d36,0x110101210001,[.raw 2 0x35dddfd 31 0xf351e330f320a31232e192c01285a2464230420061d02191e00411b012f02]⟩,⟨2,0x1c48e9097faf355391d2,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0x7ab1c48157e7656bd26,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1350201340132012d012c012b0a]⟩,⟨2,0xfffb5fa6b1951146854,0x1002010101110,[.raw 2 0x1ff7757 23 0x12f02053605351e3305311e2e0a2c0128061d060e3213]⟩,⟨2,0x833476718e56256e18,0x1110210000111,[.raw 2 0x15f7fd5 31 0x5381936193505341432052e0f2c0f2b2824041f0610231701340133012d06]⟩,⟨2,0x439dff2e4b12a1f8d8a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,0xd23a099c9882a53a47c,0x1110010201111,[.raw 2 0x15f7f55 21 0xa3505340532052e1423041f021604100f11013302]⟩,⟨2,0x4936ab35e6941290730,0x1011011200011,[.raw 2 0x1d75ff5 20 0x136023401330131012d012c0224022310012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3584.length) := [(0xad8ec67dd20807dd8a8,3,38),(0xb06215464a1921db66,13,40),(0xc224459714282336c4,13,44),(0x28ec29ede54a34130552,13,52),(0xb38cce7c4bc108123cc,16,57),(0x20dcffe8eb94eac2ee2,17,55),(0xdb5f27dfe91cb0e1912,18,55),(0x7d0d6f080d268df5d0ee,18,57),(0x268466b734be89f89342,21,52),(0x1757db9379d746470b10,21,55),(0x149e821067342a852bb2,22,52),(0x123db8355e327c0349dc,22,54),(0x32cace1ff8143b09d750,22,55),(0x7f01c38277a3d73512a4,22,57),(0x95d3288c822145d968e8,24,35),(0xc455ba5141a9589ffd80,24,36),(0x10213f2323e09a469a24,24,48),(0x24a1d2dfd2c1c47c30f4,25,47),(0xb4ad1000d814c7934064,25,50),(0xdd99da1d2ac97cec570e,25,56),(0x1ee23fa8dc34ce9e2fb4,29,35),(0x14edd4d9345152c1dfa,31,40),(0x4b7cc9d187e149de6f00,31,44),(0x42f80c94a9f7380f505e,31,45),(0x23f69cb36177764fb064,31,50),(0x2565a87a0be06d8d299c,32,34),(0x9ca117d2a51047dc0ddc,32,36),(0x26d09e3fa327a8e9c2,32,40),(0xad57e5babbaa1e81388,32,44),(0x538b93e8d8485496dcc0,33,50),(0x3f1faf73e71ff19c101a,33,53),(0x11657d75c622f420c7e7c,34,46),(0x241a6d166b6034b8a9554,34,57),(0x16a98424e589e48540348,35,55),(0x28d7aa09cb3bdfcf57d4,35,56),(0x15e797d43a71d92dde4,38,52),(0x43c7356c88ff64d8974,39,51),(0x3c2008c92be53f6788f,39,57),(0x16f705cdb42f23bcda7b,40,46),(0xf9c351966a6792099df,40,51),(0x9a865d6804f04376fb6,40,52),(0x4909055c79518110e03,40,54),(0xf3ea00536c2375de83,41,54),(0x90865887ae5ebd51c9e,42,54),(0x4edb34807956bc2a35e4,43,43),(0x42cd69350c93665c7849,43,47),(0x652925d730344af72797,44,44),(0x71715e4809b3b11a2384,45,49),(0x413617c6c06b42d02dfc,46,46),(0x432fac7c3663108ae004,46,53),(0x4d880a87b808ba41a4a,48,51),(0x3e572bd3bae284e6c5ba,49,51),(0x3adee1d9610975328d63,49,57),(0x35b91c980e9a360cf431,50,51),(0xdb5ab2553afc0880f7,50,54),(0x3ed269a6f366e13368a7,50,55),(0xfd701e66bba1705df483,51,51),(0x289c1095615fa38c628d,51,55),(0x187052c74a610fabfd6d9,53,53),(0x884f37429b85abd4cd3a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3584

namespace W113Vega13.C00.N3585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x227cd35ce43aef6,0x1001010110021,[.raw 2 0x1f775fd 25 0xa370a3605350a34052b0a241422021f021d06191e15012d02]⟩,⟨2,0x26c50e333071b2c,0x1001210110001,[.raw 2 0x1f775fd 27 0x5393c381e371e3637343c321e2b012a3c240a1d0c195517012d02]⟩,⟨2,0x12c0f894b714f2,0x1001210111000,[.raw 2 0x1f7757f 18 0x138013701340132012d0a01390224020206]⟩,⟨2,0x5e10f1f25ef9b6c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x1bd0293d458ac50,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x6482295e8692f6,0x110201001110,[.raw 2 0x35fdf57 27 0x12d0205393c381e371e3637343c321e2b012a3c240a1d0c195517]⟩,⟨2,0xdb4460fb3c64fc,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020a370a3605350a34052b0a241422021f021d06191e15]⟩,⟨2,0xf12d9e40ee1570,0x1002100111100,[.raw 2 0x1fdf55f 21 0x23801360135013301320230022f012b0311012c02]⟩,⟨2,0x7afd3e8a25d16e,0x1001201111000,[.raw 2 0x1f7d57f 18 0x23401330131012d080136012c012b022408]⟩,⟨2,0x15ff8ae323d812a,0x112011000011,[.raw 2 0x35f5ff5 21 0x12c02023801360135013301320230022f012b0311]⟩,⟨2,0x1520eaf00bd61fe,0x110201000011,[.raw 2 0x35fdff5 24 0x139022404012a01290128012701261421141a461801af11]⟩,⟨2,0xd63a3a427bd0ae,0x1112010000111,[.raw 2 0x15f7fd5 12 0x136020b0401340133012d06]⟩,⟨2,0xa1a03fea6eafa,0x1012010000111,[.raw 2 0x1df7fd5 32 0x1360232397d384b3732343233192d4b2b012804271e200a1e0a190a1201e11b]⟩,⟨2,0x65f6ac09f7cd82,0x102101111000,[.raw 2 0x37dd57f 32 0x32397d384b3732343233192d4b2b012804271e200a1e0a190a1201e11b013602]⟩,⟨2,0x66298a39dd1832,0x102100111000,[.raw 2 0x37df57f 20 0x1390138013701340132012d012b0e0136020604]⟩,⟨2,0xc04dbed606d88,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0x30d6be915a02126,0x110100201100,[.raw 2 0x35dff5f 30 0x13901340132012d012b0a012a01290128012701261421141a461901af11]⟩,⟨2,0x1460f73859b3d28,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1350201340132012d012c012b0a]⟩,⟨2,0x7aa1be21e3257c,0x1102001010011,[.raw 2 0x17fddf5 18 0x13502013401330132012f012e012d012c0e]⟩,⟨2,0xea5d552458afac,0x112001000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x533079cece371a,0x110210001111,[.raw 2 0x35f7f55 29 0xa39053705360534052e052b0a24061f021802100f1501340133013106]⟩,⟨2,0x40cc097ee1db00,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0x3432c9d4e76df80,0x110100001121,[.raw 2 0x35dff5d 14 0x139012f012e0224080137020604]⟩,⟨2,0x97e29bd32e7ca0,0x1011011200011,[.raw 2 0x1d75ff5 26 0x1af3901af3202932d04290b2801b4196e16281504a611012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3585.length) := [(0xc5b63b9ee89001c,13,36),(0x1d3edef2c7f4a0,13,40),(0x427cf00a1997aea,13,49),(0xd3250c9d86defca,13,52),(0xc2d1ee13f6f8240,13,57),(0x328a5c870de7b4,14,31),(0x157c9b410306ba,14,50),(0x920ee7b520ad8a0,14,54),(0x58cbdd435e356ee,14,55),(0x137343d20ea2a1c,15,35),(0x266b2d74f67376,15,54),(0xb66143dfc65800,15,55),(0x157eedfb5af85dc,16,31),(0x57af0972d01538c,16,32),(0x18771886a5a23ae,16,43),(0x6b8c145d9fd5382,16,46),(0x161065af563b038,16,54),(0x475422b105a58cc,18,24),(0x170227e059c39ae,21,55),(0x7266e5619926a4,22,24),(0x1e014e57b1850e0,22,46),(0x140f54876892c72,22,55),(0x2fb8c82fc390ac0,23,24),(0x1c49cda726c3e08,24,24),(0xd8874dc7bd788,24,39),(0xfd5c30adecc2ae,24,47),(0x45cbe66e4fdb0dc,24,48),(0x7770758ec49d232,24,50),(0xcfa4d09a660ee8e,24,57),(0x13decb5da0b0538,25,25),(0x11edd810b8cfbc0,25,48),(0x82d541beb4838ee,25,50),(0x99bcd6e2353c754,25,51),(0x88a78f0b71a2c38,25,52),(0x5ce1ee84a298d4c,25,57),(0x56d2c300ab283f0,26,43),(0x9e2048a1df0dba,26,47),(0x57ce3eeed5c6ed4,26,48),(0x1621d1d6125672e,26,50),(0xc3fcd4bf465974,26,52),(0x2f10059ac11a4d2,26,55),(0x11e065c6f7e9d68,31,31),(0x1e89851611a53e4,31,54),(0x35bd52f4636cea6,31,57),(0x72e92650ffb9884,32,36),(0xec15ee9742aa08,32,43),(0x1d193f4882e8ee6,32,48),(0xa82f8129bc094b8,32,51),(0xaf6fa155af2acea,32,57),(0x2f156787a751394,33,36),(0x5ea0c4a0b1bcc4e,33,48),(0xfeb4371305d176,33,53),(0xba840a9eb4d0d44,33,57),(0x11ffaa6bd6cb5356,35,55),(0x9da7348de4249f,39,45),(0x2057059a6456fc9,40,46),(0x23473fbc4ec65b,40,54),(0xda9f7bce2cd80,42,54),(0x89c2c8dda7d1633,43,43),(0x570f16be9676d2d,43,47),(0x7cd84a082a93d2e,45,49),(0x981055acdfc771,48,55),(0x6a05b0ec2007026,50,55),(0x130154e2a5278f4e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3585

namespace W113Vega13.C00.N3587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x275ded7b81e4f7fcbca,0x210110101100,[.raw 2 0x3dd775f 14 0x1340132012d012c012b0a013502]⟩,⟨2,0x1705518225cca66c7a6,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0x1675d2595e7eab644e2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x228685a34881de94dbc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x16d038a4ded5b4ad246,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x1f12a6f7a3d4d995ca,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x14181fb25db478b2354,0x1001010111002,[.raw 2 0x1f7757f 23 0x134020137023601350133012d012c012b042402230213]⟩,⟨2,0xbdf5c84f4e80e4c192,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x13e72a8af7f077cec26,0x110201001110,[.raw 2 0x35fdf57 32 0x12d0237362d35733432332d32372c2d2b012a01b4240a220c1d101804127d1b]⟩,⟨2,0x2c0796d8ede3b73624,0x110101000112,[.raw 2 0x35ddfd7 23 0x137023601350133012d012c012b042402230213013402]⟩,⟨2,0x1a85b38688cd6f7a9dc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x14af7b318ec49561a0a,0x1201010110001,[.raw 2 0x1f775fd 14 0x13501340132012c012b0a012d02]⟩,⟨2,0x27addb3222f883ab594,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0x984c5ea93216debdf8,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1350201340132012d012c012b0a]⟩,⟨2,0xe85752860fd27c483e,0x1001001210011,[.raw 2 0x1f7ddf5 26 0x136013501340133012d022402230e01340132012d012c012b0a]⟩,⟨2,0x8907c9ba47299b7218,0x1001010201110,[.raw 2 0x1f77f57 35 0x12f0201fa374b3502c5334b3202c52e4b2c0c29032806a024089a231e1d320d058a19]⟩,⟨2,0x11860a167814021224c,0x1002010101110,[.raw 2 0x1ff7757 23 0x12f02053605351e3305311e2e0a2c0128061d060e3213]⟩,⟨2,0x834a87516e37f41980,0x1110210001111,[.raw 2 0x15f7f55 27 0x5370a360a350a34052e052d052c1424021f021806101417013302]⟩,⟨2,0x1fc9a33d3e480f2b7c0,0x110101210001,[.raw 2 0x35dddfd 35 0x1fa374b3502c5334b3202c52e4b2c0c29032806a024089a231e1d320d058a19012f02]⟩,⟨2,0xa54877eba64879b4e,0x110210000111,[.raw 2 0x35f7fd5 18 0x136012c012b022408023401330131012d08]⟩,⟨2,0x69b89d368e4fa7ec26,0x1110010201111,[.raw 2 0x15f7f55 23 0x537053605350534052e1423021f021906100f13013302]⟩,⟨2,0x16f3c5a83732f71ba2a,0x1012010000111,[.raw 2 0x1df7fd5 39 0x1360203db3503903406a03303db2f06a02d03902c06eb2b202803261e1e1e1d1e1c1e170ac61b]⟩,⟨2,0x67a0a21b016513486e,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,0x3efbe91af6acf6dc0,0x102101111000,[.raw 2 0x37dd57f 39 0x3db3503903406a03303db2f06a02d03902c06eb2b202803261e1e1e1d1e1c1e170ac61b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3587.length) := [(0x3d68b4212cda7264470,13,36),(0x5f7ee9879c0992e2b94,13,44),(0xa1f67d47a5b149df68,13,50),(0x47d23872c3f1906f508,13,55),(0xf471337f979a67012f4,14,36),(0xaabcbd3778023794da,15,55),(0x7923f665bf1dc6aef0,16,46),(0x753b4bf6defb4cfcc0,16,55),(0x1d2abaa24a41c00ebdc,16,56),(0xe2410845e3675c3990,18,25),(0x5ec39f8cb24ad8f9816,18,56),(0x1601a298cbc6c3d9492,19,51),(0xb4ddc1b6e111e30be0,20,51),(0x213976a81462ab091dc,20,54),(0x2bfb7219ab8d83d8698,21,52),(0x649346ccbbd9b59088,22,24),(0x557ec54f2ad4418d580,22,54),(0x96770b91106e2ded368,22,56),(0x52ecc0b55728953c0a8,24,35),(0x3929b98f26c8f845c20,24,50),(0x5a20da7a4f29b8cd1e,25,40),(0xcbce299223ae159a46,25,47),(0xde1570d192c4cbf9d4,25,52),(0x4455b314949c28c4864,25,55),(0x2538ca95c0cfc625e9e,26,43),(0x1871925c912115ee7ec,26,53),(0x1d9c046966860bca548,27,35),(0x8fa90514cece022ef8,29,32),(0x3dced0ee89e02aadaba,29,54),(0x8c6c587a5637fabf9ba,29,55),(0x1b54160b62314c47534,31,35),(0x2f65f8a5977553cb398,31,44),(0x1606be9a6712bfd1e850,32,36),(0x2bbc03d747bfe3b4f0c,32,43),(0x70b5b705e4ed550ff90,32,44),(0x500f65721324b10614c,33,49),(0x17ed50a3f14cab79f30,33,50),(0x1db0e33d4d7d6f5fc98,33,55),(0x2c41df472c17a59c0fb8,34,56),(0x60f2f4dad8a000dfad8,35,43),(0x8b1299dbf6ac858582,38,52),(0x426bb09aa672ae094f,39,45),(0x9321fb97e590d4abd0,39,51),(0x7c626a303b28e16798,39,56),(0x1e49c727b454ad20d1f,40,46),(0x663d2b04d6d8ce9fb5,40,51),(0xe28df9e2a6bb569cd7,40,52),(0x133f93379382e415b4,40,56),(0x10bb808a2bab873244,41,46),(0xa6bf91c37095158e66,41,51),(0x4e0264b25e5b985ce,41,54),(0x25070a30eb96dbdb32,41,55),(0xacc04e548ceee29dfc,42,54),(0x43f15408f0ee710ea9b,43,43),(0x7ba47c6bf80d49e8439,43,53),(0x9cd49ba5af35253d6a,43,55),(0xf6bab64ae4ed8c40012,44,44),(0x81209db019e89f154f,44,50),(0x1743538e93a9e66033c,45,49),(0x20206bfb50e4f217a05,46,46),(0x1743538e93a9e66033c,46,48),(0x289a8034e67544fdfb7,46,50),(0x38252414171e6a2c44,48,51),(0x50de1678d2f48e50f05,48,53),(0xe212936c4cf19927e49,51,51),(0x25c9d986e603e7604ae3,53,53),(0x3d983a117c5a1eee32a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3587

namespace W113Vega13.C00.N3588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2ab835a89a29b5c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x2e7950e5fbd0e74,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x8c09552fd4de5a,0x1002100111100,[.raw 2 0x1fdf55f 29 0xa38053705360a350a330f300f2f052e052b0a24081802121e19012c02]⟩,⟨2,0xc51e672159eea,0x210110101100,[.raw 2 0x3dd775f 14 0x1340132012d012c012b0a013502]⟩,⟨2,0x20a54825368d54,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013501340132012c012b0a]⟩,⟨2,0x11e39cbb5ffb1d8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x55e6cb2143c8ac,0x112001000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x43354caaa435142,0x110100201100,[.raw 2 0x35dff5f 30 0x13801340132012d012b0a012a01290128012701261421141a461901af11]⟩,⟨2,0x73db3c211a0ca,0x210100101100,[.raw 2 0x3ddf75f 16 0x13801340132012d012b0a0135020704]⟩,⟨2,0xac770f76453c48,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1350201340132012d012c012b0a]⟩,⟨2,0x71855eb539be84,0x112011000011,[.raw 2 0x35f5ff5 29 0x12c020a38053705360a350a330f300f2f052e052b0a24081802121e19]⟩,⟨2,0x235d9a92757ad00,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0x9421c54072b224,0x1201010110001,[.raw 2 0x1f775fd 14 0x13501340132012c012b0a012d02]⟩,⟨2,0xdbfced0af9e180,0x1021010110001,[.raw 2 0x1f775fd 12 0x13801340132020408012d02]⟩,⟨2,0x652f0b1a8e40d6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x1a2d24983c7bc7e,0x110201000011,[.raw 2 0x35fdff5 24 0x138022404012a01290128012701261421141a461801af11]⟩,⟨2,0x1b516b8ea03c2c4,0x110201001011,[.raw 2 0x35fdf75 23 0x1380134012d0224080532052b021d02190418020e0a0d]⟩,⟨2,0x13d307eda40e1c,0x12110101100,[.raw 2 0x3dd775f 18 0x13401330132012f012e012d012c0e013502]⟩,⟨2,0x34dd5977e6be72,0x1112010000111,[.raw 2 0x15f7fd5 12 0x136020b0401340133012d06]⟩,⟨2,0x32bbb0a18db086,0x110210000111,[.raw 2 0x35f7fd5 18 0x136012c012b022408023401330131012d08]⟩,⟨2,0x3cfb1daac1d6f8,0x110210001111,[.raw 2 0x35f7f55 16 0x12f012e012c02240801340133013106]⟩,⟨2,0x63e65d872ae67e,0x1012010000111,[.raw 2 0x1df7fd5 39 0x1360203db3503903406a03303db2f06a02d03902c06eb2b202803261e1e1e1d1e1c1e170ac61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3588.length) := [(0x26362f4636d0f4,13,40),(0x1e20013a0f52200,13,49),(0xc9672e791c9ab6,13,50),(0x4d968974c7b424,13,54),(0x9aea60285cb0b7a,13,56),(0x1287b53985f072c,14,31),(0x839714211129ee4,14,36),(0x1ff097215b42a58,14,43),(0x47174fa775a60c,14,46),(0x41fc324af7c29b8,14,53),(0x331bdd733b9be1c,15,46),(0x120e60e0d3116c2,15,52),(0x34f8e998add20fc,16,32),(0xccf673c46e38d0,18,25),(0x161449a6054438,19,25),(0x398ca0cf027836,19,55),(0x63bae09eaddda4,20,25),(0xbc7775f8027180,20,54),(0x7dcc12489c0820,22,25),(0x176b86e08faa36a,22,46),(0x7abef1566c9b332,22,54),(0x2c00f422c202d54,23,25),(0xa55bdaa59f5970,24,38),(0x35890225b98a18,24,40),(0x45de0579dbb3668,24,48),(0x6def68a18e8f372,24,50),(0x59cfa689a43ee92,24,51),(0x530f497b65e75c2,24,52),(0x223166795c44950,24,53),(0x6de2fbd152004ae,24,55),(0x88662987f903a9a,24,56),(0x11637619f7f4956,25,45),(0x4ffa69c96af40,25,47),(0xb39d5c3e056d04c,25,51),(0x63addb4c4b3f08c,26,43),(0x19b489be1f74100,26,50),(0x1186c2407c3e0e6,26,53),(0x15d6fa508984254,26,55),(0x9e9c4dfcee94e16,29,55),(0x1da2ab98d8be4e2,30,45),(0x19a24d2605497f8,31,31),(0x4cc2dfa4eb04f04,31,35),(0x2383946da530a68,31,49),(0x2383946da530a68,31,56),(0xbd439a00e4216d0,32,36),(0x4c946f6c9bfc42e,32,43),(0x1c3752ff685e368,32,45),(0x4154b1e6ea33ec8,32,48),(0x304a210dd11d7b6,32,51),(0x1228307cd70b4442,32,56),(0x2bedcdcd3effe90,33,35),(0x4567197215b7c9e,33,49),(0x84f0ade95bebf6,33,56),(0x12e671060f96990,40,46),(0x419c874e00d53,40,55),(0x212091ae402767,41,45),(0x14d3294bf5a391,41,54),(0x301f97f746e9d2,41,55),(0x1d2b05f3ab464f,42,54),(0x1d92262651b44f9,43,43),(0x141c2da24e65042,43,55),(0xbb4642396b2e8d6,46,52),(0x4043585b4ea2280,52,52),(0xa036622da10b5ce,53,53),(0x982554f3b88d81,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3588

namespace W113Vega13.C00.N3591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x232703b021b28176b6,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x8d7e6c369aa1a968426,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x391e0583680ad5a0d52,0x110101010021,[.raw 2 0x35dddfd 20 0x138013501340133012e012d012c022410012f02]⟩,⟨2,0x519d181bd63766f890e,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13401330131012f012e0a012c02]⟩,⟨2,0x29a25279303812db704,0x110201001110,[.raw 2 0x35fdf57 20 0x12d020135013401330132012f012e012c022410]⟩,⟨2,0x2cd4b591aa77b890fdc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x280d4aa8cb25dddb298,0x110210001111,[.raw 2 0x35f7f55 16 0x12f012e012c02240801340133013106]⟩,⟨2,0x10bb01da1f521ace6e0,0x1201110000,[.raw 2 0x3f7d5ff 16 0x1330201340131012f012e012c02240c]⟩,⟨2,0x1e419f467049d932c3a,0x1101210000,[.raw 2 0x3f5ddff 27 0x13302053805350534052e0f23031f011601120410010e05000f17]⟩,⟨2,0x1039876835d414fec62,0x1001010121001,[.raw 2 0x1f7777d 23 0x134020f380a350f330a2e0a2d052b041f0218040d0f13]⟩,⟨2,0x2bd7a1f420d142241c8,0x1001010101120,[.raw 2 0x1f7775f 20 0x12f020138013501340133012e012d012c022410]⟩,⟨2,0x5c97997067ef0f7546e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x7261caf4d3375d14e8,0x2101111000,[.raw 2 0x3fdd57f 18 0x1340133012d0601350132012f012e012c0a]⟩,⟨2,0x4a9379e751f75eb272,0x100100211100,[.raw 2 0x37dfd5f 18 0x12b020138023401330131012d012c02000e]⟩,⟨2,0x18831aabb1701285828,0x110101210001,[.raw 2 0x35dddfd 29 0x32383c3614351e330f3205312d2e192c0128061d061564004119012f02]⟩,⟨2,0x123fc8cf36d86f04dea,0x1001010110021,[.raw 2 0x1f775fd 20 0x138013501340133012f012e012c022410012d02]⟩,⟨2,0x20d55af64fc6c6f8080,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f0232383c3614351e330f3205312d2e192c0128061d061564004119]⟩,⟨2,0x1a3532d90214b744eec,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0x18be6e9555e64ac14c0,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0x40c157fd46b03fffaf8,0x1020110101100,[.raw 2 0x1fd775f 22 0x1340132012d060138013501340133012e012d012c0e]⟩,⟨2,0xd01601aec5a532a82,0x1102001010011,[.raw 2 0x17fddf5 18 0x13502013401330132012f012e012d012c0e]⟩,⟨2,0x10d8691da6a80ddac42,0x1101001020011,[.raw 2 0x177dff5 25 0x13502143805360f340f330f2e0a2d052c041f0418020d0f15]⟩,⟨2,0x1bb05ff0d4d55c0988c,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x1340133013106012f012e012c022408]⟩,⟨2,0xd1bc824be028f25500,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013401330131012e012c0a]⟩,⟨2,0x1e3d42d85c41390b3a0,0x1112010000111,[.raw 2 0x15f7fd5 18 0x1350132012f012e012c0a01340133012d06]⟩,⟨2,0x6e6e6fbb013b03bca4,0x1110010021111,[.raw 2 0x15f7f55 23 0xf380a350f340a2e0a2d052b041f0218040d0f13013302]⟩,⟨2,0x18053f2016ffdf71b0a,0x200101111000,[.raw 2 0x3fdd57f 14 0x1360201350132012f012e012c0a]⟩,⟨2,0x27c87e33122aa5a92f6,0x100101211000,[.raw 2 0x37ddd7f 29 0x1360201c83864344b33642e092a0126321d321a50160a151e0e03a917]⟩,⟨2,0x2151e122c4ddfd935b0,0x1001001210011,[.raw 2 0x1f7ddf5 24 0x138013501340133012d02000c01340132012d012c012b0a]⟩,⟨2,0x47576e4b069c38cf68,0x110110001121,[.raw 2 0x35d7f5d 20 0x12f012e012c0224080138013501340133012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3591.length) := [(0x479a98588f513e63e6,13,40),(0xa9118d9cbed1f1fb452,13,44),(0x49bc92f7c7beac4ad76,13,53),(0x3ea1f7c043debef6f74,14,29),(0xa4685009654196093a0,14,36),(0x6998c0ac40584e7e40,14,40),(0x129067da2f28fcd4a2c0,18,24),(0x14eeb4ba07dd37ebad0,18,43),(0xbd7c460023281682460,18,53),(0x126ecd19b0e0b5a34388,18,56),(0x2ffc5cccde8bf7ec60,19,54),(0x95b190ecd19d5505a08,20,56),(0xd33d28fc5fde8099828,22,24),(0x13c62767b9d7851bbfb4,22,43),(0xaa38c359a221e699890,22,46),(0x5f639ecb422d042c966,22,52),(0xf6f277862cb2f5cabd6,22,56),(0x1109c1ff27b543538ee,23,54),(0x4a236cc6ccf000f0808,24,36),(0xe57076960d130413358,24,50),(0xa46a58532eaa96bfae8,24,54),(0xca74709d43e1b19cd50,24,56),(0x3095cec0dc74422a7d6,25,44),(0x4dab45e578c6df83048,25,55),(0x128e428cb11ed058650,26,36),(0x4334b3ed7fe27f71322,27,56),(0x311b2e2dae30e47040c,28,46),(0x1618da012401a7c8d98,29,31),(0xc35e5c12abebe5b456,29,46),(0xbb218925476dab12c1e,29,51),(0x2023f74c1d389e1340,31,31),(0x466935389a7b22f014,31,36),(0x3aa0c5b769f3d9505c,31,40),(0x176c4f4eb36fcd94db0,31,50),(0x32638ef28c1a1bc5bc2c,32,36),(0xdec0c572cdbf6ba0638,32,55),(0x26354011dc57d23175dc,33,36),(0x187214ccb93555cca4c,33,46),(0x267e3360f84e6ffe562,33,49),(0x64256b23f5528638964,33,53),(0x46d95b4726df5546e38,33,55),(0x1cc5d56f8c8327e4891,38,45),(0x35f5c8ccedf1a6a4f9,39,51),(0x176003a800f74eb6a62,39,54),(0x171e93d2f70305f1f8e,39,56),(0x3019f8196b862f35510,40,46),(0x298fa86772d0da4128f,40,51),(0x30a66cdb349e0568472,40,52),(0x1e57862e737cd9d49fc,41,46),(0x759c4e14f503a7c2bf,41,51),(0x3a1e8395bf80df04b6,42,46),(0x4cb77c64fc69e02b9b,42,52),(0x5d3d14d928b812576b,42,56),(0x2d0ae8d61fe28e912d91,43,43),(0x435f6e059bc24a3d19e,44,44),(0x5432de37336607dd102,45,45),(0x58c69f0342ad401b77d,45,49),(0x19990676faa02084c16,46,46),(0x2a6d95ad506d2ace42db,51,51),(0x1409525c23b07288d247,53,53),(0xa4796056f903c16517e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3591

namespace W113Vega13.C00.N3594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2e037384c010a2397aa302,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x98673ceff0c5a9d7ca0b2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020204012c02]⟩,⟨2,0xc90affdca5eb278720378,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x18c39c4da56ef96f073e96,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0xcd9fa104a2cfb22685168,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013501340132012c012b0a]⟩,⟨2,0x18083e5c8eabee70e298c,0x1201010110001,[.raw 2 0x1f775fd 14 0x13501340132012c012b0a012d02]⟩,⟨2,0xac5a5237829bfae9eaabe,0x110101210001,[.raw 2 0x35dddfd 31 0xa3614351e331e3205311e2e192c0128462464230621061d1e00411b012f02]⟩,⟨2,0x17f36d5f3d86db8583ef0c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012c020204]⟩,⟨2,0x501585cd37f5f8338b42,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13302012f012e012c020c08]⟩,⟨2,0x669398da742c7e6b43af0,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13302012f012e012c0224020c0a]⟩,⟨2,0x7264a852ecc4b0f2bd5be,0x210110101100,[.raw 2 0x3dd775f 14 0x1360132012f012e012c0a013502]⟩,⟨2,0x14ad8dd370d76118a2abea,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0xabc2d9ce0152edd0f7f70,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f020a3614351e331e3205311e2e192c0128462464230621061d1e00411b]⟩,⟨2,0x1a0d3c54c0fc0b4b61401e,0x1002010101110,[.raw 2 0x1ff7757 19 0x12f0201380135013301320130012e022c020f]⟩,⟨2,0x4d099c5231b5fe07ab12a,0x1102001010011,[.raw 2 0x17fddf5 18 0x13502013401330132012f012e012d012c0e]⟩,⟨2,0x146478973737594156e44,0x200101111000,[.raw 2 0x3fdd57f 14 0x1360201350132012f012e012c0a]⟩,⟨2,0xb55f525537a4a2df00a70,0x100101211000,[.raw 2 0x37ddd7f 19 0x1360205320a22021d021a02160215020e0f0f]⟩,⟨2,0x5fae337184076d3fc798a,0x112101010001,[.raw 2 0x35dddfd 19 0x1380135013301320130012e022c020f012f02]⟩,⟨2,0x1a9d9a4d2cdd00d638976,0x12110101100,[.raw 2 0x3dd775f 18 0x13401330132012f012e012d012c0e013502]⟩,⟨2,0x8e0729e93ad8e392177f2,0x112101000110,[.raw 2 0x35ddfd7 14 0x1330131012f012e012c0a013402]⟩,⟨2,0x198af8be0640f96f2cdce,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x133020c04012f012e012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3594.length) := [(0x17467c0ca4761e8f6b0610,13,14),(0x4c1aa687db1b7a2670bf44,13,44),(0x109c135076877197dc9c2e,13,45),(0x2e784e0dea67e37159a99e,13,53),(0x46a1ccabb53414ae2713e,13,56),(0x69fec08e88ee6ca6a4500,14,44),(0x199d29b4356196714b527a,14,53),(0x16b099960b17aeea476800,16,25),(0x7dd4f283349d2c576e855c,16,58),(0x1160d0e450f658e71f5aaa,17,54),(0x310eca34188332ded91e4,18,25),(0x12da0825ef5fad5e7e66e6,18,43),(0x128ebef4ad28e975386f6,18,52),(0x31f036a79aa5a8f9e00fa,19,54),(0x423b87060c78ac7447e59a,20,50),(0xf9b5094d86a617395e090,22,24),(0xaf788eaba47e9bb31eb1c,22,26),(0x40455d0f5fe838ca57ae8,22,43),(0x2a55a2c1c5060c755cbdd2,22,46),(0x37425526c68c4bbf01c04a,22,50),(0xab21f898625845b8d063a,22,58),(0x67c7dc8aa04134a5d9880,23,50),(0xb5eb3bcc3b5deb7cfc150c,24,35),(0x82c27ed2d687e24505fe2,24,52),(0x5917f0a7dc0651c9519ad0,24,57),(0x4a8bbb635b73b184aba3c,25,57),(0x99b0438f4c968533af8e4,26,35),(0xdaf61ada5918e03542844,26,36),(0x5df3926b8c8913f36538c8,26,43),(0x32611b8ffe3ccd4dea97c0,27,35),(0x3fc20df2d5cac250d31e58,27,50),(0xf476b38cdecbef5be7620,28,36),(0x1dbd6d1d49a995ac05c75c,28,46),(0x39bbce39fd3a35e276878c,28,50),(0x3229b27db228da256e8884,29,51),(0x34fecdc0b99350c11abff0,29,58),(0x198f310c863f5b54bc7f2c,31,43),(0x318d4d1d09e94a8885bb2,31,46),(0x3363a9740f6aeed25be308,31,50),(0x1fe93af375a79c5a6fabd0,32,36),(0x444fb18035e648a7c88ee,32,51),(0x40a9303142979b7f560438,32,54),(0x6c5e756b46ad6a6ff64234,33,36),(0x18fe82f4ae4929521a851c,36,38),(0x6e1b8245bab009588c2e2,36,40),(0x9a1a420b4f6d864dc05a,36,42),(0x3714582df6f7cd3174342,38,44),(0x70af19069e8b797b86e3,38,57),(0x6fcfa483b7d26a536f84,39,50),(0x60f9c643aa2be5c32d7ff,39,58),(0x6a4b7060bf4b1a5719529,40,46),(0x5798deffbd88caa3dbc06,40,51),(0xf35cd3d0ac7acfdbf1a28,40,52),(0x1982252ccd7854e7bab20,40,53),(0x66ae949ccff25a27360d6,40,58),(0x3b379ed5bb362877a4db9,41,46),(0x3caf2391844b6ad399d67,41,51),(0x9f3e015438eec683b7684,42,43),(0xab32b672f8ece1ef2dc7,42,46),(0x8443878229baf8fa9504,42,50),(0x29b17db820e766f778c62,42,51),(0x15447a10357636ea6d87,42,54),(0x41f0f3db723dba59f502d8,43,43),(0x44ac4ef838848e5d183ba3,44,44),(0x738218b1196f289eb569e0,44,51),(0xd4246b7ef1c679f7a1cef,44,58),(0x5e5bf0f6bfbaf747c49513,47,47),(0x1181c9efd946fabf87d125,49,49),(0x4bdecc0e53164ade494728,51,51),(0x17251ced2c10e3ffdeef8e,53,53),(0x3488a0c4027f2e357a2a4f,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3594

namespace W113Vega13.C00.N3595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa88062848d58,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020204012c02]⟩,⟨2,0x213592e0fca20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9ca60a262cd8,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a020404012d02]⟩,⟨2,0xbdaef27c8fee,0x1001210110001,[.raw 2 0x1f775fd 36 0x5a33a04bf384b3304d83204d82e192b13290128642401dc1901e618280d09b019012d02]⟩,⟨2,0x5298b362e1c2,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x2ee5e2eeba0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0xb3b6092c5966,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013501340132012c012b0a]⟩,⟨2,0x65c34d7e9340,0x110101011102,[.raw 2 0x35ddd5f 8 0x12e020604013a02]⟩,⟨2,0x8da10e42a184,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x1ebf88a5ce34,0x110101201100,[.raw 2 0x35ddf5f 14 0x1380132012d022308013a020404]⟩,⟨2,0x7c4db5f76a00,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13902012c020204]⟩,⟨2,0xf920f4b266a,0x110101211000,[.raw 2 0x35ddd7f 12 0x1360130012c06013a020204]⟩,⟨2,0x3ba0f8dea2fe,0x1001011200011,[.raw 2 0x1f75ff5 12 0x13a0206040130012c012b06]⟩,⟨2,0x569e176a8f90,0x1001010210011,[.raw 2 0x1f77df5 14 0x13a02040401380132012d022308]⟩,⟨2,0x2506502e9fac,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13a02020401360130012c06]⟩,⟨2,0x2fb424749020,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020139020204]⟩,⟨2,0x69770b48173c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xfef782348fe,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12c020c040133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3595.length) := [(0xa1880f3f898,6,40),(0xcbad8c38b610,7,22),(0xcc77acded488,13,25),(0x414cc9054554,13,40),(0x602f6379cd16,13,52),(0xc50cbd197f5a,13,53),(0x818af6de311a,13,54),(0x28d40559f054,13,56),(0x4a32f4c80fe8,13,57),(0xa1e763b9912c,14,14),(0xd7a69790e14,14,29),(0x561d6e715f52,14,46),(0x210c37dc56ae,14,49),(0xb7b5dca8d064,14,50),(0x65680222a338,14,51),(0xc30cbc8927cc,14,58),(0x354feb5c44530,15,35),(0x3140f9e7bb488,15,45),(0x14e572af703e8,15,52),(0x1db3affa0804,16,32),(0x4eed1d59ade0,16,33),(0x12a24dc592ef6,16,46),(0x1211a70af9f7c,18,24),(0x1fb164f4afdd2,18,46),(0x1b49f6d2a2fc,22,24),(0x15f82b81f7c28,22,46),(0x16661816e60,24,28),(0x39d1d1a02458,24,40),(0x164017383ff8,24,42),(0x19877286b3378,24,46),(0x1d6d353ffa6dc,24,50),(0x42ce6d28d84ae,24,57),(0x9926b6c7f0468,24,58),(0xf2cd06d6c074,25,29),(0xf9ebd86c2c8,25,40),(0x9b93972b81aa,25,54),(0x33a9fa05ea5b0,25,57),(0x7eb43bfafff50,25,58),(0x2bf2ff492ae38,26,43),(0x18b63217c83c6,26,46),(0x8b7bb416219e,26,48),(0x15fdc1e566d7c,26,50),(0x6d2170177f60,31,31),(0x296a9e6767f7c,31,46),(0x110d3983abe70,31,48),(0x1d6dae908984a,31,50),(0x2e7ae814356ba,31,51),(0x15b1f45dd0cdc,32,34),(0x11b239a87216e,32,43),(0x42c90bfc279c,32,44),(0x3f6dfd42f0252,32,50),(0x5800355ac2104,32,51),(0x393721650b148,32,54),(0x45ac376fd6446,32,57),(0x39807ef37a572,32,58),(0xffacbadca066,33,52),(0x249a231d79f6e,33,53),(0x9e0c4f6bb74c,33,54),(0x396e1ae0d2c10,33,57),(0x52f2b94668cf,38,45),(0x1c85b595bf62,39,46),(0x44bfcf6443ed,40,46),(0x4515c7e507f,42,46),(0x36fa64bd811b6,47,47),(0x4655adb944d1,47,48),(0x1cb46a7a608fa,48,52)]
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
theorem conclusion : AffineWireTree.Solves t3595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3595

namespace W113Vega13.C00.N3596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xcde9ec1e0f7a7927b160,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x2d601f9fc002921c8e490,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0xcf71214a3099d6ca3554,0x1002100111100,[.raw 2 0x1fdf55f 19 0x1380135013301320130022f012e020f012c02]⟩,⟨2,0xa24f56090ed7817765c4,0x110101010201,[.raw 2 0x35dddfd 17 0x139013501330132022e0206020d012f02]⟩,⟨2,0x1881c7b579b5dcbc2e92c,0x110102001110,[.raw 2 0x35dff57 17 0x12d02013901350234013301320206020d]⟩,⟨2,0x172b6965aaa38c5be601e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0xa80af1323c2cd0e6330e,0x110101210001,[.raw 2 0x35dddfd 29 0xf39053514330a320531142e01283c2450230a1d02120a003219012f02]⟩,⟨2,0x141e7066eeef3d0964b8e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x682ddd35e562d3e26da,0x1001012110001,[.raw 2 0x1f775fd 17 0x13901350234013301320206020d012d02]⟩,⟨2,0x13fdb103513b6a5e82194,0x210110101100,[.raw 2 0x3dd775f 14 0x1360132012f012e012c0a013502]⟩,⟨2,0x147bca4313ae5970a5cee,0x112101010001,[.raw 2 0x35dddfd 19 0x1380135013301320130012e022c020f012f02]⟩,⟨2,0x17ca6fcdf7adf4b719a2,0x12110101100,[.raw 2 0x3dd775f 18 0x13401330132012f012e012d012c0e013502]⟩,⟨2,0x17e50865964cdd5dd7b20,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0xca3311afd190ceedb87e,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020f39053514330a320531142e01283c2450230a1d02120a003219]⟩,⟨2,0x8ab92b8b4b20abc64b22,0x1002010101110,[.raw 2 0x1ff7757 19 0x12f0201380135013301320130012e022c020f]⟩,⟨2,0x9a4c7c9352678966a924,0x1001010101210,[.raw 2 0x1f77777 17 0x12f020139013501330132022e0206020d]⟩,⟨2,0x1ebedc00f266466f6efa,0x112101000110,[.raw 2 0x35ddfd7 14 0x1330131012f012e012c0a013402]⟩,⟨2,0x13431697b2e234676bea0,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0xdc706108c8d3a38b0a9e,0x1101210000,[.raw 2 0x3f5ddff 27 0x13302143905360a350f3405310a2e0a241423081602120a102317]⟩,⟨2,0xdac25d3d7999893d0c84,0x1001102111000,[.raw 2 0x1f5f57f 12 0x23401330131012d08013902]⟩,⟨2,0x23e3763db6939c8cb7ca,0x110100201110,[.raw 2 0x35dff57 19 0x12d022204013901350234013301320206020d]⟩,⟨2,0xebd6f9d9604a28a350e0,0x1110010201111,[.raw 2 0x15f7f55 27 0x143905360a350f3405310a2e0a241423081602120a102317013302]⟩,⟨2,0x13dca89ac9f95224c798,0x200101111000,[.raw 2 0x3fdd57f 14 0x1360201350132012f012e012c0a]⟩,⟨2,0x5d4373b7e056bff53294,0x100101211000,[.raw 2 0x37ddd7f 19 0x1360205320a22021d021a02160215020e0f0f]⟩,⟨2,0xa0195a00badf5f6cfd78,0x110012000111,[.raw 2 0x35f7fd5 12 0x13902023401330131012d08]⟩,⟨2,0x7e5c7cc05322c324a9e,0x110210001111,[.raw 2 0x35f7f55 16 0x12f012e012c02240801340133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3596.length) := [(0x3080c21e5a4d2e8b9ec2,13,40),(0xe1f763bc095926cd463c,13,44),(0x4294f5959dc6862574dc,13,45),(0x6cd5423139ffda4215c50,13,56),(0x2de927a39afe704784caa,16,48),(0x596c53c13a345c3ff2500,16,57),(0x1fa53113c14e2ea0f5e82,17,54),(0x282afb9b313d311473e40,18,43),(0x2fd98fd9a4dcd4b6a9c2a,18,48),(0x8a0eca38e420976c79dc,18,54),(0xf4c798951094ee28e532,20,50),(0x35ab5ccda5ab2828da6fe,21,43),(0x27a37ed716e41310e61f0,22,24),(0x24b651f9ed6b3005be118,22,43),(0x6f0aae3b8e9afb9e32c9a,22,46),(0x13309649fce98af241d52,22,57),(0x60cb0c9bee3877c1ff422,23,50),(0x607cf4d8f36b617277adc,24,34),(0x73d5ee467abcbc8298b94,24,35),(0x13ec0aeb0e7b44614c368,24,50),(0x22d22ed063d8bdc4e0328,25,54),(0x10a18699c0a7adcacd84,25,56),(0x7a1f86c936ed8de819e4,26,35),(0x369ce53332d08055b96d0,26,50),(0x16f3a7405c544b1635bca,26,53),(0x3142601148d1563897404,26,54),(0x42f5c7c9cf85f2a31eeaa,29,50),(0x5e99409cec9994e49a202,29,57),(0x1946801c98afb84ea6ff4,31,46),(0xf1254be15829cc605b0c,31,50),(0x912a392ab8e6e6c4928,31,57),(0x17d193c5a30e5d2cfbc304,32,36),(0x2cdd444b96509828b62ec,32,44),(0x1ee39b92055586339b41c,33,36),(0x44ffe6d2f22c53c500ef2,33,46),(0x2b1100d74b19e8545f216,33,49),(0x126cbb76c9c56d56ac2b6,33,54),(0x4e2114c0a6db7a8a9bde0,34,57),(0xa1217bc5c44119b037cc,35,43),(0xcd093c8c5ad51e678cb4,36,38),(0x5d29bbf3a9903acb3c66,38,44),(0xecbbb10e8da882f4ab98,38,45),(0x7a088a19fa919d757a34,39,48),(0x47d18ae6b2b42e49df87,39,51),(0x123b60608c9f411957b29,40,46),(0x2d80525ce71635a316a6,40,48),(0xd153880863364f212999,40,51),(0xe9a90cac7575bc940a21,40,52),(0x1d34f4d3febca594b680,40,57),(0x3bc71c8e1897f1ebf312,41,46),(0x477080a51b0cdd060ce,41,51),(0x457baee3ee3ca113924,41,52),(0x42bca5fead6967afeca0,41,57),(0x309cba43b2bf5f440ac2,42,46),(0xb2ea6777901bc5267a7,42,51),(0x1793cf46ea74e3e626da,42,54),(0x86f69e95d8898ef03fe,42,57),(0x13c1eff224f558d985f4b8,43,43),(0xac5eced5f341c119cdbd0,44,57),(0x2f6e5b5bf56639e70e88b,45,45),(0x74e05bbe3c271dbafe6e6,47,47),(0x798cb8842de4612ff9872,48,55),(0xd57e50d6ff6a748c03e30,51,51),(0xaef749649d183ec1a069,51,55),(0x129f2b7d7c86f913d23ce0,53,53),(0xf49d8c1638f671bb25675,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3596

namespace W113Vega13.C00.N3597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x36ab176607289f72699dfd14,0x100100111200,[.raw 2 0x37df57f 23 0x12b020a370f3405330a31052d021d02180216040e0f13]⟩,⟨2,0x195d87d4d02f9cf40730cb5c,0x2010110101100,[.raw 2 0x3dd775f 10 0x1340132012d06013502]⟩,⟨2,0x1b5cf970fe828b2edf1f3234,0x110102001110,[.raw 2 0x35dff57 29 0x12d023c370a362335463423332332192b0128012614190a120e0e7819]⟩,⟨2,0xd0742d0a9fcca715bad4138,0x110201001110,[.raw 2 0x35fdf57 20 0x12d020135013401330132012f012e012c022410]⟩,⟨2,0x369e43bb3c8885325d49400,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x69b5ae4e2969381354f028c,0x1100100111200,[.raw 2 0x17df57f 12 0x1340131012b060137020904]⟩,⟨2,0x6ede87af8a99489b5f8e42c,0x1102001010011,[.raw 2 0x17fddf5 18 0x13502013401330132012f012e012d012c0e]⟩,⟨2,0x3a045c695093c2ae28ad904,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1350201360132012f012e012c0a]⟩,⟨2,0x35dd647b6ab563601e48cbb0,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340132012d06]⟩,⟨2,0xd6f82cb03aad583ff0c2e94,0x101201010011,[.raw 2 0x377ddf5 20 0x1350133012f012e012c02240c01340132012d06]⟩,⟨2,0x15193c57b8fbae7f0037fb28,0x1010210101100,[.raw 2 0x1df775f 20 0x1340132012d0601350133012f012e012c02240c]⟩,⟨2,0x222c668fdf23781ef72b714c,0x110101010201,[.raw 2 0x35dddfd 25 0x7d37323664353233323201af2e022a03260a1301af13012f02]⟩,⟨2,0xe9611561eb05fee06e8509c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x179f8bc7c45979a9c838c610,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x3bbd1472aa09c7f90056fdc,0x112101000110,[.raw 2 0x35ddfd7 14 0x1330131012f012e012c0a013402]⟩,⟨2,0x2652f7be5f2be68c415927fc,0x1002010111001,[.raw 2 0x1ff757d 14 0x1340201330131012f012e012c0a]⟩,⟨2,0x3b0897e43b2f89f7925c397c,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013401330131012e012c0a]⟩,⟨2,0x573171dff7e94f23d753d8,0x1001100111200,[.raw 2 0x1f5f57f 33 0x13401330131012f012e0a1e370a360a3505340532052e0f2c0f2b0410060e2315]⟩,⟨2,0xc8e626adb949fb09dac1960,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f021e371e3605351e32192e012832230a220c1d081302123717]⟩,⟨2,0x7b6466241612f72331e7e1c,0x112011000011,[.raw 2 0x35f5ff5 14 0x12c02013401330131012f012e0a]⟩,⟨2,0x271d9ad192740a2ba274b550,0x111012000011,[.raw 2 0x3577ff5 18 0x12c0201370136023401330231012f012e0e]⟩,⟨2,0x139f10a7ff0a7f9ba44dfd8,0x1001012110001,[.raw 2 0x1f775fd 29 0x3c370a362335463423332332192b0128012614190a120e0e7819012d02]⟩,⟨2,0x112d81b6bb2abdf568980954,0x1102110000,[.raw 2 0x3f5f5ff 23 0x133020f370a3605351e340a31052e0f2d0410060e1413]⟩,⟨2,0x240b32d9de9d724343245ecc,0x1101210000,[.raw 2 0x3f5ddff 27 0x13302053705350534052e0f23011f011601120610010e05000f17]⟩,⟨2,0x4ffd99d3e1800cf0433b8b4,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205370a360f34053305320f310a2c021d021906160f15]⟩,⟨2,0x1462163e850751e24656edd0,0x1102111000,[.raw 2 0x3f5f57f 27 0x1340133012d060f370a360a350a3405320531052e0410060e1413]⟩,⟨2,0x290e79c0f148ba5dae1b63a,0x1110210001111,[.raw 2 0x15f7f55 16 0x1340131012f012e012c02240c013302]⟩,⟨2,0x3fd94856cd0f7695408d6cc,0x1001102111000,[.raw 2 0x1f5f57f 31 0x23401330131012d081e370a360a3505340532052e0f2c0f2b0410060e2315]⟩,⟨2,0x86ad4dc11984edd33a564c8,0x110012000111,[.raw 2 0x35f7fd5 31 0x1e370a360a3505340532052e0f2c0f2b0410060e2315023401330131012d08]⟩,⟨2,0x8a86a939e461d08b502f2d8,0x100102111000,[.raw 2 0x37df57f 23 0x136020a370f3405330a31052d021d02180216040e0f13]⟩,⟨2,0x10babe5034b2081155d19d20,0x1000110201110,[.raw 2 0x1fd7f57 31 0x12f0224040f352833053205310530282e192c01286e23041d0216060e3c19]⟩,⟨2,0x8872fafd572b4dccc0be0a4,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5370a360f34053305320f310a2c021d021906160f15012b02]⟩,⟨2,0x16f126850d088bd704a1bd8e,0x1110010201111,[.raw 2 0x15f7f55 27 0x53705350534052e0f23011f011601120610010e05000f17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3597.length) := [(0x59f3a56c38600101f8c4110,3,40),(0x1672f9859416b15c16fbb090,13,18),(0x83968d85b4845b1435918f74,13,44),(0x3440c19c83abc7a0f6689b68,14,29),(0x6104edd0a7367c1812e70268,14,53),(0x6573b9489574e8f9dd80c064,15,46),(0x1725db9be7556ee0e420dd50,16,46),(0x4a12b07f5fba8e2a477d462c,17,53),(0x380c23d9d4d309df8beaad2c,17,54),(0xa0b822e3e0c2cd38c256595c,18,48),(0x78de7b94fdea91d4dd5dc00c,19,43),(0x758cd89860748acce46cf4d8,19,53),(0xd5964231b3a140edf1b8df08,20,50),(0x2049c283801cd8c7a7568c24,20,55),(0x560b2763652b3cd64189cbc0,22,24),(0xe9714efccc59b7805b9f230,22,31),(0x1bf9a2d05ce2debdc2ea86a8,22,50),(0x10c3a95120b394ca2ba4261c,22,55),(0xc1933494b14a43e79b4278,24,34),(0x1133a9c9cedf3d71995de1170,24,35),(0xbc5635dcd957adaee27f090,26,50),(0x3352084191e09f846e00b80,29,31),(0x4bc247ae551f7b5221223e8,29,40),(0x57aff519bada44ede958d64,29,42),(0x1821235ddeef4a673b1e13e0,29,44),(0x7e57567ea2162620e48fd570,29,54),(0xae26522464e6970dcc51d508,29,55),(0x9dd11791d67179e559a4ce78,30,46),(0x2a30c88e5c0903ab76b58a88,32,36),(0xa2099f828c5d835755ea8d4,32,46),(0x4d2afa0ad3d187e9a4fed318,33,36),(0xeac31a02c107e28fe14e5b0,33,46),(0x881002f809f774a8e262e0,34,38),(0x34686e1104f21a4d0db99c4,34,42),(0x246b230e0bce87b53549194,35,39),(0x24805e9dd81d957fc6f85f94,36,38),(0xd969daf6e6145ce13292948,36,41),(0xfbdf6164d3d0dbf96dc5b64,36,42),(0x64b8d1673c6118fddfc0abe,38,45),(0x7b83d2129f6ba8d5b8fee9a,38,54),(0x1ce830d7e81c3c7eff57c304,39,47),(0x6206f5146a93b92b3999aeb,39,51),(0xe47aca31e84a71969eca0a,39,53),(0xcaa57d830ce32e54ef7bd12,39,55),(0x3e36ccedc1d92f1d8a288c,40,40),(0x2e4a8055bacc1f9afbc8272,40,48),(0x356b2cbbcbfcd6c7cec085a,40,50),(0xf722e210d278cf6cde179cb,40,51),(0x17107e3b7fedf81a7406bd66,40,52),(0x420e73d46719aefaeecf42a,40,54),(0x122f66758204153ce9afde2e,40,55),(0xa518120312f9647a460045c,41,46),(0x1d7aa945c893f32a29dacb2,41,50),(0x3f16c548a7fc014c7d45d6c,42,47),(0x4753b653e94c78055110339,42,51),(0xb78f74951240c123fe5484e,42,53),(0x1b3296367474b61bfb9778ce,42,55),(0x67cdc1fc9dc38efd91a094ac,44,44),(0x252ea5d2abde6eb89483354ef,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3597

namespace W113Vega13.C00.N3601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x11ed084bcc104a04ea8,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013401330131012e012c0a]⟩,⟨2,0x354e0aaaf38fd43ca64,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13802053505330a2c052b0221021a060d0f0f]⟩,⟨2,0x1e5cb53348e1c41a7b4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x37461b41295ff68ad40,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x384f837e8b642b82bc0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x5e4bc8c309a256ba50,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x347c7da489475968e4,0x1001010201110,[.raw 2 0x1f77f57 18 0x12f02013401330131012e012c022402230e]⟩,⟨2,0x12cc3efae35aae4db24,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020a380a340532052b061d0219020e0a0f]⟩,⟨2,0x15b57d5b82cdb6e25c4,0x110101210001,[.raw 2 0x35dddfd 18 0x13401330131012e012c022402230e012f02]⟩,⟨2,0x1f0c893206bee0ac57c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x3d3ec9512d9524676c,0x1201110000,[.raw 2 0x3f7d5ff 16 0x13302013801340131012e012c02010c]⟩,⟨2,0x2146fd0ceece2378a64,0x1101210000,[.raw 2 0x3f5ddff 18 0x13302013801340131012e012c022302010e]⟩,⟨2,0x13a60d8de31deb357e8,0x112101010001,[.raw 2 0x35dddfd 14 0x13401330131012e012c0a012f02]⟩,⟨2,0x904d1c8ae0d4d99324,0x110101200100,[.raw 2 0x35ddfdf 18 0x13801330131012e012c02230c0134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3601.length) := [(0xdc140787f2adbba0b8,3,38),(0x27bbe9fc71893d24878,13,13),(0x42c6bed6775835cd6c8,13,14),(0x2b896c9f472713c8a18,13,18),(0xcc07e22d675b63de80,13,44),(0xb86595ba2ea2f44448,14,18),(0x1c4b826b929f75fb670,14,22),(0x1004eead11b1e6d5260,14,29),(0x427b15aa3a5aff718,14,40),(0x3d3d7dded9dfb8a4fd0,14,44),(0x53a51477c0d065cf8ac,15,45),(0x4dbacb178648fffd48,16,43),(0x303b143d9f75967a248,16,46),(0x13b0922af94dda08f0,16,49),(0x14d48c84d82b65f5b0,18,24),(0x105ee34d047c5899530,18,25),(0x124135eed551e3a2648,18,26),(0x1f077e1a711bf855f48,18,50),(0x5b93c47ad5f2adbaf14,18,55),(0x25e9579dfbb272a39d8,19,43),(0x1eca28c83ed99b43430,19,46),(0x19c01b539d234619bc8,19,51),(0x6e1d9838a967a4da90,20,43),(0xa230f784c5d423c0c8,20,49),(0x107160dcf19647fa724,21,45),(0x3451c1136ba36d994d8,22,26),(0x123da794d8acb4a9bd0,23,25),(0x8f079ec208abd05d08,23,35),(0x3d06b73a0bb5c920336,23,51),(0x10b6e0e59ae5513b0538,24,35),(0x1a03761f0109bc8c10,25,39),(0x34135f4c1c6c7ee638,25,54),(0x221ca692df28987e10,26,26),(0x3bbd76fa1c0a5ec670,26,33),(0x9fb8375a76caca1a824,26,43),(0x277e2c2af4eea81484c,26,47),(0x63b2fb22cb2b80ff48c,28,46),(0xbdccb3acbc10406732,28,51),(0x2ac01cc60e64ebe2140,29,32),(0x9a71345da8515813610,29,51),(0x422ca1bf04daf481ad0,30,45),(0x34135f4c1c6c7ee638,30,56),(0x34135f4c1c6c7ee638,31,50),(0x1f8518c121e92ca6a70,32,33),(0x4e61001aed845c3fa0,32,45),(0x916bccb6a9a032408,33,33),(0x53ede39e6bbb6d31918,33,35),(0x16f3ccc67523d7d7394,33,43),(0x2b79d10ae9dc065c38,33,47),(0x21a0298652590a07270,33,49),(0x1db8c4c6c755fe13bfc,35,38),(0x76f3af8a78c9fb6e34,35,40),(0x31b8361b5f343c2ad14,35,41),(0xf3c0da03ad4c18d69c,35,42),(0xc7d87368cc221a7c8,36,42),(0x4913d3228000dea880,38,44),(0x117f63c6f140e37866,38,52),(0x16c30344a7c48aa209a,38,56),(0x175c2149a789d156e6,39,43),(0x1b82a30aa463017d92,39,46),(0x7183bc05897966b27c,39,49),(0xe46aa4c61cbda72709,39,51),(0x177093dae9574c5ad8,40,44),(0xf74863822aa0213612,40,46),(0x3db32b48884f42f3d1,40,51),(0x6a223761d9c0825122,40,52),(0x1e5de57bdbe98d9276,40,56),(0xc1d20ec8a8e33fb6e0,41,45),(0x9ee81fe81a14be4d96,41,46),(0x35f7580d8a9339120,41,49),(0x5c4bd21c296e9ea0fe,41,51),(0x1969828c6562860ef2,41,56),(0x12fc3e744a3c6e41d54,42,46),(0x8f8ccd07cbe3442a6f,42,51),(0xffe702130ef2f700a,42,53),(0xafa637e2700cd6db50,42,56),(0x8895074a1808769d93,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3601

namespace W113Vega13.C00.N3602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7d53de398b253bc4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x4e47a4df27b35dee,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x644d016d081e83da,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350134013106013802]⟩,⟨2,0x9bae2f9a21ba0084,0x20110101100,[.raw 2 0x3fd775f 10 0x1350201380134013106]⟩,⟨2,0x465e8b5471fda1e4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402012d02]⟩,⟨2,0x1c9b7fef8671bf72,0x1002010111001,[.raw 2 0x1ff757d 14 0x1340201330131012f012e012c0a]⟩,⟨2,0x7f87e641ef641656,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0xde803d31d9fab2e,0x1001010211001,[.raw 2 0x1f77d7d 27 0x1340205350a331431052d052b1e231422041f021d021b02191917]⟩,⟨2,0x5ad219c5fa8eb70,0x112101000110,[.raw 2 0x35ddfd7 14 0x1330131012f012e012c0a013402]⟩,⟨2,0x526492683de0478,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13401330131012f012e0a012c02]⟩,⟨2,0x751d2f84279ca4fc,0x1101210000,[.raw 2 0x3f5ddff 18 0x1330201340131012f012e012c022402230e]⟩,⟨2,0xbac9b30a13cef36,0x1110210001111,[.raw 2 0x15f7f55 16 0x1340131012f012e012c02240c013302]⟩,⟨2,0x5abdcfa446564b00,0x110101210001,[.raw 2 0x35dddfd 18 0x13401330131012e012c022402230e012f02]⟩,⟨2,0x2ad8e65380a16132,0x110210001111,[.raw 2 0x35f7f55 16 0x12f012e012c02240801340133013106]⟩,⟨2,0x32ab1dca39906a4a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138022404]⟩,⟨2,0x1a2aeada04ad3b24,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013401330131012e012c0a]⟩,⟨2,0x101cdf654d3314e,0x1112010001111,[.raw 2 0x15f7f55 14 0x1340131012f012e012c0a013302]⟩,⟨2,0x2a412091de34ef42,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404012f02]⟩,⟨2,0xc50d39233a05b0,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340131012b06]⟩,⟨2,0x33259cb0c617781a,0x112011000011,[.raw 2 0x35f5ff5 14 0x12c02013401330131012f012e0a]⟩,⟨2,0xf0215b1a6d54488,0x112101010001,[.raw 2 0x35dddfd 14 0x13401330131012e012c0a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3602.length) := [(0xebb538bc58311cdc,3,24),(0xc54cd110fc805d90,13,45),(0xb0a2e8cd21582b2e,13,46),(0x3c04a3aff179f368,14,22),(0x428151695ed7df5c,14,29),(0x1899d9bbe9d586ce8,14,36),(0x1b867e44cee3e36,14,40),(0x7e57e84a55031b9c,14,44),(0xced40925ef7eb94c,14,46),(0x798e03e718ad5d08,14,52),(0x3f72296851e70a92,14,53),(0x4039a7c782a02704,16,54),(0x2ae7995531ff330,18,24),(0xc82d47ba72d397c,18,25),(0x3d8d072f7475b028,18,43),(0x17daf34c8eec47e98,18,50),(0x380a72194925adb6,18,51),(0x893aa1cb5b4d5260,18,52),(0x36aa814aec8d060a,18,54),(0x219aadfae445604ee,18,55),(0x29b3ad59b076a54a,19,43),(0x3b512b20a82a4cf4,19,46),(0x2af75e08db294b3c4,22,43),(0x15f18fdf6e02e0f92,22,50),(0x490eb0e8690e13084,24,35),(0x15c6a2d6546a0ea2e,24,49),(0x48a4d58ffe8ffa7e,24,52),(0x13df7eea433bea08,25,36),(0x13cac3cf2af9780f6,25,45),(0xa9052c1e6ae9b1d8,25,46),(0x6977b4031b10c4b8,26,36),(0x7285d314efd9db02,29,46),(0x7e87b47f235a9652,29,55),(0x32b4693f8af052a5c,31,34),(0x55c46cca1944ee08,31,35),(0x26eab03052653e9a,31,44),(0x3a74190669588ffe,31,56),(0x6147db203697edf18,32,36),(0xdefb1265981428b0,33,36),(0x65ec5096bb88ef1e6,34,43),(0x3379896ee598d2d2,35,39),(0x1c3f495c9ba5cfde,35,43),(0x9bbdc4f5f393636,35,47),(0xf0c9291f16611ebc,35,53),(0xa7db6c40efbf35cc,36,43),(0x2fd9c3504253319b8,36,49),(0x139f2febc8d865a08,36,56),(0x15c82c201be5c082,39,54),(0x193d49318fffe6b5,40,46),(0xb0aaf5504d2e94d,40,51),(0x57a1974e43a3869,40,55),(0x2c799810883e476,41,46),(0x2b658c5a37119a07d,43,43),(0x17628ad0a63349d0f,43,51),(0xa2bb5039427188cc,43,54),(0x188a54c72d1ae88b3,44,44),(0x3677f7a76be906fc,44,53),(0x3c812cd664863dec7,44,55),(0x28cac06b50b740601,44,56),(0x22a6dcb1cc176d467,45,47),(0xa2b5174e3c8d1cc,45,50),(0x5d14aebe1806fc655,45,55),(0x82b05f003f8e75c5,46,46),(0xdd4e46989fcc4269,46,52),(0x1c2467a55dae4c28a,47,47),(0x33c3872ce5a88b27,47,48),(0x7630e2d6d20b7cdb,47,50),(0x80d836390d9d1bf8,47,53),(0x3bc18c623fe052b69,51,51),(0x5ab17b9cd32d2df58,52,52),(0x34aa3b175158360df,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3602

namespace W113Vega13.C00.N3603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5599fd1d4be077450a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x129c8898897a5223d68,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0xcde8e55c24bf1550,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13401330131012f012e0a012c02]⟩,⟨2,0xc5dd079c112a496756,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013701360130022c08]⟩,⟨2,0x26d65660186fb45ca0,0x2100111100,[.raw 2 0x3fdf55f 14 0x133012f012e0601340131012c06]⟩,⟨2,0x157e479a1c5ed7139f2,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x92d1a581fcb87226,0x110201001110,[.raw 2 0x35fdf57 34 0x12d02028e370191330a3201f02e0a2b032a0528028e242a195c18100e2e0d02ed19]⟩,⟨2,0x332520d9f13bfaa366,0x1201110000,[.raw 2 0x3f7d5ff 23 0x133020a370a340a310a2e052d041f02180210020d0f13]⟩,⟨2,0x130460e6e824345f06,0x110210001111,[.raw 2 0x35f7f55 25 0xf3705350a2e0a2d052b041f0218040d0f1101340133013106]⟩,⟨2,0x7fb4c3518ef2fb5fb4,0x1001210110001,[.raw 2 0x1f775fd 34 0x28e370191330a3201f02e0a2b032a0528028e242a195c18100e2e0d02ed19012d02]⟩,⟨2,0x5191d8a33215688e48,0x1001010201110,[.raw 2 0x1f77f57 34 0x12f02323702933301c83103a92e01c82c012a092804d82405ee230a1d3c1903c217]⟩,⟨2,0x61dfd45334c457c1d2,0x1002010101110,[.raw 2 0x1ff7757 14 0x12f02013401330131012e012c0a]⟩,⟨2,0xbb44eba729d50f8700,0x112011000011,[.raw 2 0x35f5ff5 14 0x12c02013401330131012f012e0a]⟩,⟨2,0x1af3a19760de7dd6c4,0x112101010001,[.raw 2 0x35dddfd 14 0x13401330131012e012c0a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3603.length) := [(0xb4814ff38c5a790f8,7,40),(0xc5f43b77270648ad08,13,13),(0x64c8d22f21051752b4,13,16),(0x1225bfda6ec8a9b5d20,13,29),(0x19a0903d22960df4acc,13,35),(0x27dcc660663619eae0,13,40),(0x50485f12c9ad900afc,13,53),(0xcc6679d03852f03b08,14,24),(0x1437c0c475bd6576bc4,14,36),(0xb47f7c928beac52ae,14,40),(0x2515523027377a8b2,14,46),(0x140392a8e48c8c0e97a,14,49),(0x2eecc6df400ff997f8,14,50),(0x7ce1e5f6e6a6ab8d896,14,55),(0x41afe412e6c45289c2,15,52),(0xd272b989b747807938,16,43),(0xb20b650d01fb97f694,16,46),(0x59cbac3519c9040390,18,24),(0xfae84483daf1887fe8,18,46),(0x49afdad733bfa0014c,18,54),(0x6f082f2e971d2da7c4,19,43),(0x20e382c4a73e0c383e6,20,53),(0x6226fc4d85c2bf2564,20,54),(0x1a647ecb7865fccf8c,21,46),(0x5eabff11ad6ffeedb2,21,53),(0x433a6f4e2cc9a8d83e,22,43),(0x18091b8f9b3f298feec,22,46),(0xb87afd5e90d0472ed0,22,53),(0x329e91c5055a4c87e0,23,46),(0x4b280ae4153dbaa4a,24,40),(0x141bc06d5a19f2fb6b2,24,45),(0x9cc168bd112a318cfa,24,52),(0x53e70856ba1e68dbf4e,24,55),(0x77bb1661d0ffc62790,25,29),(0x38d4fae41f6d75316fc,25,48),(0x55c9608bf2873b6e710,25,55),(0x3cb7c4042d604d4672,26,43),(0x60d6b7c873a92cf176,26,50),(0x11b1ac744541a4a07ee,27,45),(0xe1eb98e7db23d3674,27,53),(0xb7ccd5e265e47082bc,28,43),(0x7ac5ceb5c30f393b2,31,40),(0x320de73ee84c9c6e6e,31,45),(0x20444e7c0ee635630c0,31,46),(0x4a2c6d9214baba2ee0,31,50),(0x886ff188ed175ca7fc,31,51),(0x43809cf24d4871fd8e,31,53),(0x1198a0bacd49c21f214,32,36),(0x4e141666c02ee1b7a2,32,48),(0x27844cc1e41e71ccaa,32,51),(0x3aa12eec4e9e17818ee,32,55),(0x166a60480b3e3e37fae,33,49),(0x7aed69a5ccbe74bac8,33,55),(0x9cba5697294df62384,35,48),(0x17cf17e6b9cf3d1153,38,45),(0x292e6e622be84e18a4,39,45),(0x2575961fa7a33766d5,39,46),(0x3d64824f93b96c0ead,39,54),(0x4e2d4d054d909cc45a,40,46),(0x37051dafeac04c45f1,40,51),(0x19708f0f537c7994d7,40,53),(0x3fcc7d482d078ec6b1,40,54),(0x175c8e697337599deb,41,45),(0x11367e2bc320022679,41,51),(0x24acd16550b397a69b,41,53),(0x283c96eff777c61f0d,42,46),(0x19e063fefd8269bbcc,42,51),(0x4199b5a40021bd894f4,43,43),(0x2bb40c0a4f2aea72114,43,48),(0x10aef9aef1c18c37ca6,45,49),(0xdaf235a6b9370d995a,46,54),(0x2e4027603ab5c1a3730,48,54),(0x4a0ebcbc0a69d07736,49,51),(0xb37325d4e20c814655,49,54),(0xd4ccdcf56390c01422,50,52),(0x35fee1775f8e4c4d329,51,51),(0x10d8201c2a829a1dfc6,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3603

namespace W113Vega13.C00.N3604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3edb866dfb1a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,0x23a603d7938a,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020f360a3405330a310530052b0a24041a06191413]⟩,⟨2,0x306d68d5ecd2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013402]⟩,⟨2,0x1086aef22074,0x110201001110,[.raw 2 0x35fdf57 27 0x12d020a360534053305320531052e0a240419041802120a000f17]⟩,⟨2,0x25988063114c,0x1001010110021,[.raw 2 0x1f775fd 23 0xf360a3405330a310530052b0a24041a06191413012d02]⟩,⟨2,0x1c786a36b3ac,0x1002101111000,[.raw 2 0x1fdd57f 14 0x23401330131012d080136020204]⟩,⟨2,0x5e0eff0a0ce,0x1001201111000,[.raw 2 0x1f7d57f 16 0x23401330131012d0801360224020206]⟩,⟨2,0x13f67df8917a,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13401330131012f012e0a012c02]⟩,⟨2,0x1b36866d78fa,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340131012c06012b02]⟩,⟨2,0x16c37078bcc,0x1112010000111,[.raw 2 0x15f7fd5 31 0x1936053405320f310530052e052b061a021802120a0e231701340133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3604.length) := [(0x2b47c2f3f540,0,24),(0x2c974ce45ee8,6,23),(0xe809fa90348,6,40),(0x73c4047ae220,12,13),(0x3632ef3a56a8,12,33),(0x1cd7317a4ad8,13,25),(0x2283d842de10,13,36),(0x634e9a754f1c,13,45),(0x55c2092d7d5c,13,48),(0xf22d05c25d2e,13,52),(0x5df0043f37d2,13,54),(0x3c7577724d4,14,25),(0x5d1f426cf1ec,14,36),(0x489d9e167cc,14,47),(0xbe98630daf24,14,49),(0x4bbdc61395a,14,50),(0x4290e016700c,14,51),(0x1261796f631a8,14,54),(0x135d46751be0,16,46),(0x1aab6ed139fc,17,45),(0x5f8f240feafc,18,24),(0x16e263afb8c4,18,32),(0x7e462d39d70c,18,46),(0xc1e08de2ea4,19,32),(0x34901b2de9d0,22,24),(0x4ebfae341d24,22,46),(0x29501257130,22,53),(0x1942e560d682,23,46),(0x36a602f9a54,23,53),(0x25939ee625d8,24,36),(0x4a15dd0f24bc,24,50),(0x38a13f45c086,24,51),(0x59b2f58cdd8e,24,54),(0x290f43b6d5f8,25,29),(0x1161a9c6440c,25,32),(0x9c582c25445c,25,35),(0x1136089c8b24,25,48),(0xb08497c225e6,25,49),(0xaa12ad19848e,25,51),(0xe473a22cd4f4,25,54),(0x32ab52f8cf8,26,26),(0x15db0f4bff668,26,35),(0x33a0f0d1e6a0,26,43),(0x4f04fa351b84,26,46),(0x3b4d92960148,26,47),(0x53ad5057703c,26,49),(0x61701057bf2a,26,50),(0x3b1a49007118,31,36),(0x3b6267bf0144,31,46),(0x3eba42bd322,31,48),(0x1b1e5205b212,31,50),(0x4bbe6ae4c8c4,31,51),(0x404a48153a88,32,34),(0x1b5d93d23ad84,32,36),(0xb6cda9e184ac,32,48),(0x738b15920f90,32,49),(0xd4e60d84c452,32,51),(0x18ffdfefd9688,32,54),(0x188af9c1d62,33,48),(0xf392ff997a6,33,49),(0x244b7618909e,33,54),(0x9fe1d51ad07c,35,35),(0x216910cf24d82,35,43),(0x438716efbc0e,35,48),(0x10a60f4f426,38,45),(0x4b68cbb9a55,39,45),(0x55d292fe6d6,43,43),(0x84fcc63a873c,43,48),(0x1f8ea18348d5,43,51),(0x3f8bdc37a2dd,43,54),(0x16ba9ec94a76b,45,45),(0x55619dda378a,46,54),(0x4db05155ba05,47,50),(0x72a8bf0b2bdf,50,52),(0x75fe52e5ea72,50,53),(0x6a14a56cc22,52,53),(0x32cc7471afc,53,53),(0x501c0a664ee8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3604

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3604 : AffineWireTree.Solves t3604 goal := N3604.conclusion
theorem solve3603 : AffineWireTree.Solves t3603 goal := N3603.conclusion
theorem solve3602 : AffineWireTree.Solves t3602 goal := N3602.conclusion
theorem solve3601 : AffineWireTree.Solves t3601 goal := N3601.conclusion
theorem solve3600 : AffineWireTree.Solves t3600 goal := AffineWireTree.combine t3600 l3600 goal solve3601 solve3602
theorem solve3599 : AffineWireTree.Solves t3599 goal := AffineWireTree.combine t3599 l3599 goal solve3600 solve3603
theorem solve3598 : AffineWireTree.Solves t3598 goal := AffineWireTree.combine t3598 l3598 goal solve3599 solve3604
theorem solve3597 : AffineWireTree.Solves t3597 goal := N3597.conclusion
theorem solve3596 : AffineWireTree.Solves t3596 goal := N3596.conclusion
theorem solve3595 : AffineWireTree.Solves t3595 goal := N3595.conclusion
theorem solve3594 : AffineWireTree.Solves t3594 goal := N3594.conclusion
theorem solve3593 : AffineWireTree.Solves t3593 goal := AffineWireTree.combine t3593 l3593 goal solve3594 solve3595
theorem solve3592 : AffineWireTree.Solves t3592 goal := AffineWireTree.combine t3592 l3592 goal solve3593 solve3596
theorem solve3591 : AffineWireTree.Solves t3591 goal := N3591.conclusion
theorem solve3590 : AffineWireTree.Solves t3590 goal := AffineWireTree.combine t3590 l3590 goal solve3591 solve3592
theorem solve3589 : AffineWireTree.Solves t3589 goal := AffineWireTree.combine t3589 l3589 goal solve3590 solve3597
theorem solve3588 : AffineWireTree.Solves t3588 goal := N3588.conclusion
theorem solve3587 : AffineWireTree.Solves t3587 goal := N3587.conclusion
theorem solve3586 : AffineWireTree.Solves t3586 goal := AffineWireTree.combine t3586 l3586 goal solve3587 solve3588
theorem solve3585 : AffineWireTree.Solves t3585 goal := N3585.conclusion
theorem solve3584 : AffineWireTree.Solves t3584 goal := N3584.conclusion
theorem solve3583 : AffineWireTree.Solves t3583 goal := AffineWireTree.combine t3583 l3583 goal solve3584 solve3585
theorem solve3582 : AffineWireTree.Solves t3582 goal := N3582.conclusion
theorem solve3581 : AffineWireTree.Solves t3581 goal := AffineWireTree.combine t3581 l3581 goal solve3582 solve3583
theorem solve3580 : AffineWireTree.Solves t3580 goal := AffineWireTree.combine t3580 l3580 goal solve3581 solve3586
theorem solve3579 : AffineWireTree.Solves t3579 goal := AffineWireTree.combine t3579 l3579 goal solve3580 solve3589
theorem solve3578 : AffineWireTree.Solves t3578 goal := AffineWireTree.combine t3578 l3578 goal solve3579 solve3598
theorem solve3577 : AffineWireTree.Solves t3577 goal := N3577.conclusion
theorem solve3576 : AffineWireTree.Solves t3576 goal := N3576.conclusion
theorem solve3575 : AffineWireTree.Solves t3575 goal := N3575.conclusion
theorem solve3574 : AffineWireTree.Solves t3574 goal := AffineWireTree.combine t3574 l3574 goal solve3575 solve3576
theorem solve3573 : AffineWireTree.Solves t3573 goal := AffineWireTree.combine t3573 l3573 goal solve3574 solve3577
theorem solve3572 : AffineWireTree.Solves t3572 goal := N3572.conclusion
theorem solve3571 : AffineWireTree.Solves t3571 goal := AffineWireTree.combine t3571 l3571 goal solve3572 solve3573
theorem solve3570 : AffineWireTree.Solves t3570 goal := AffineWireTree.combine t3570 l3570 goal solve3571 solve3578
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
    have v3570 : Valid t3570 x := by
      refine push_valid 38 t3266 ⟨negLinear l3266, true⟩ x v3266 ?_
      change 0 < evalLinear (negLinear l3266) x
      rw [evalLinear_neg, e3266]
      exact neg_pos.mpr (hneg 7311 (by decide))
    exact solve3570 x (fun j => hw.nonneg _) (weights_mass w hw) v3570
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
