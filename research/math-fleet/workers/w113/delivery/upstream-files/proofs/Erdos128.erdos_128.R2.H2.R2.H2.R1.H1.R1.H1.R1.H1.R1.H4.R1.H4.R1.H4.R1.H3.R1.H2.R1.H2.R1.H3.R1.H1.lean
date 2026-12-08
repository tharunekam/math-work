import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17625 := AffineClosure.negative t17513 l17513
def l17625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17626 := AffineClosure.positive t17625 l17625
def l17626 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t17627 := AffineClosure.positive t17626 l17626
def l17627 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17653 := AffineClosure.negative t17627 l17627
def l17653 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17977 := AffineClosure.negative t17653 l17653
def l17977 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17978 := AffineClosure.positive t17977 l17977
def l17978 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17979 := AffineClosure.positive t17978 l17978
def l17979 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17980 := AffineClosure.positive t17979 l17979
def l17980 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t17981 := AffineClosure.positive t17980 l17980
def l17981 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17982 := AffineClosure.positive t17981 l17981
def l17982 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17983 := AffineClosure.positive t17982 l17982
def l17983 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17984 := AffineClosure.positive t17983 l17983
def l17984 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17985 := AffineClosure.positive t17984 l17984
def t17986 := AffineClosure.negative t17984 l17984
def t17987 := AffineClosure.negative t17983 l17983
def t17988 := AffineClosure.negative t17982 l17982
def t17989 := AffineClosure.negative t17981 l17981
def l17989 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17990 := AffineClosure.positive t17989 l17989
def t17991 := AffineClosure.negative t17989 l17989
def t17992 := AffineClosure.negative t17980 l17980
def l17992 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17993 := AffineClosure.positive t17992 l17992
def l17993 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17994 := AffineClosure.positive t17993 l17993
def l17994 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17995 := AffineClosure.positive t17994 l17994
def t17996 := AffineClosure.negative t17994 l17994
def l17996 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17997 := AffineClosure.positive t17996 l17996
def l17997 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t17998 := AffineClosure.positive t17997 l17997
def t17999 := AffineClosure.negative t17997 l17997
def t18000 := AffineClosure.negative t17996 l17996
def t18001 := AffineClosure.negative t17993 l17993
def l18001 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18002 := AffineClosure.positive t18001 l18001
def l18002 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18003 := AffineClosure.positive t18002 l18002
def l18003 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t18004 := AffineClosure.positive t18003 l18003
def t18005 := AffineClosure.negative t18003 l18003
def t18006 := AffineClosure.negative t18002 l18002
def l18006 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18007 := AffineClosure.positive t18006 l18006
def t18008 := AffineClosure.negative t18006 l18006
def t18009 := AffineClosure.negative t18001 l18001
def l18009 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t18010 := AffineClosure.positive t18009 l18009
def l18010 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18011 := AffineClosure.positive t18010 l18010
def t18012 := AffineClosure.negative t18010 l18010
def t18013 := AffineClosure.negative t18009 l18009
def l18013 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t18014 := AffineClosure.positive t18013 l18013
def l18014 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18015 := AffineClosure.positive t18014 l18014
def t18016 := AffineClosure.negative t18014 l18014
def t18017 := AffineClosure.negative t18013 l18013
def l18017 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18018 := AffineClosure.positive t18017 l18017
def l18018 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18019 := AffineClosure.positive t18018 l18018
def t18020 := AffineClosure.negative t18018 l18018
def l18020 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t18021 := AffineClosure.positive t18020 l18020
def t18022 := AffineClosure.negative t18020 l18020
def t18023 := AffineClosure.negative t18017 l18017
def l18023 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18024 := AffineClosure.positive t18023 l18023
def l18024 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t18025 := AffineClosure.positive t18024 l18024
def l18025 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18026 := AffineClosure.positive t18025 l18025
def t18027 := AffineClosure.negative t18025 l18025
def l18027 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18028 := AffineClosure.positive t18027 l18027
def t18029 := AffineClosure.negative t18027 l18027
def t18030 := AffineClosure.negative t18024 l18024
def l18030 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18031 := AffineClosure.positive t18030 l18030
def l18031 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18032 := AffineClosure.positive t18031 l18031
def t18033 := AffineClosure.negative t18031 l18031
def l18033 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18034 := AffineClosure.positive t18033 l18033
def t18035 := AffineClosure.negative t18033 l18033
def l18035 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t18036 := AffineClosure.positive t18035 l18035
def t18037 := AffineClosure.negative t18035 l18035
def t18038 := AffineClosure.negative t18030 l18030
def l18038 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t18039 := AffineClosure.positive t18038 l18038
def t18040 := AffineClosure.negative t18038 l18038
def t18041 := AffineClosure.negative t18023 l18023
def l18041 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18042 := AffineClosure.positive t18041 l18041
def t18043 := AffineClosure.negative t18041 l18041
def l18043 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t18044 := AffineClosure.positive t18043 l18043
def l18044 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18045 := AffineClosure.positive t18044 l18044
def t18046 := AffineClosure.negative t18044 l18044
def t18047 := AffineClosure.negative t18043 l18043
def l18047 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t18048 := AffineClosure.positive t18047 l18047
def t18049 := AffineClosure.negative t18047 l18047
def t18050 := AffineClosure.negative t17992 l17992
def t18051 := AffineClosure.negative t17979 l17979
def l18051 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18052 := AffineClosure.positive t18051 l18051
def l18052 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t18053 := AffineClosure.positive t18052 l18052
def l18053 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18054 := AffineClosure.positive t18053 l18053
def t18055 := AffineClosure.negative t18053 l18053
def l18055 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t18056 := AffineClosure.positive t18055 l18055
def l18056 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18057 := AffineClosure.positive t18056 l18056
def t18058 := AffineClosure.negative t18056 l18056
def l18058 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t18059 := AffineClosure.positive t18058 l18058
def t18060 := AffineClosure.negative t18058 l18058
def l18060 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t18061 := AffineClosure.positive t18060 l18060
def t18062 := AffineClosure.negative t18060 l18060
def t18063 := AffineClosure.negative t18055 l18055
def l18063 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18064 := AffineClosure.positive t18063 l18063
def t18065 := AffineClosure.negative t18063 l18063
def l18065 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18066 := AffineClosure.positive t18065 l18065
def t18067 := AffineClosure.negative t18065 l18065
def t18068 := AffineClosure.negative t18052 l18052
def l18068 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18069 := AffineClosure.positive t18068 l18068
def t18070 := AffineClosure.negative t18068 l18068
def l18070 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18071 := AffineClosure.positive t18070 l18070
def l18071 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18072 := AffineClosure.positive t18071 l18071
def t18073 := AffineClosure.negative t18071 l18071
def l18073 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18074 := AffineClosure.positive t18073 l18073
def t18075 := AffineClosure.negative t18073 l18073
def l18075 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18076 := AffineClosure.positive t18075 l18075
def t18077 := AffineClosure.negative t18075 l18075
def t18078 := AffineClosure.negative t18070 l18070
def t18079 := AffineClosure.negative t18051 l18051
def l18079 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18080 := AffineClosure.positive t18079 l18079
def l18080 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t18081 := AffineClosure.positive t18080 l18080
def l18081 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18082 := AffineClosure.positive t18081 l18081
def l18082 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t18083 := AffineClosure.positive t18082 l18082
def t18084 := AffineClosure.negative t18082 l18082
def l18084 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18085 := AffineClosure.positive t18084 l18084
def t18086 := AffineClosure.negative t18084 l18084
def l18086 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18087 := AffineClosure.positive t18086 l18086
def t18088 := AffineClosure.negative t18086 l18086
def t18089 := AffineClosure.negative t18081 l18081
def t18090 := AffineClosure.negative t18080 l18080
def t18091 := AffineClosure.negative t18079 l18079
def l18091 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18092 := AffineClosure.positive t18091 l18091
def t18093 := AffineClosure.negative t18091 l18091
end W113Vega13.C00

namespace W113Vega13.C00.N17985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9f3a98f,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13c020130020704]⟩,⟨2,0x77eb5f5,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013002]⟩,⟨2,0xc8dca94,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013a020004]⟩,⟨2,0x6f798fc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013c02]⟩,⟨2,0x17d5306,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013602]⟩,⟨2,0x496d34d,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4fb88a3,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x216f290,0x1010012000111,[.raw 2 0x1df7fd5 23 0x53d193c1e380535142b14240a23080e020d2d13013402]⟩,⟨2,0xf9c646,0x1010210000111,[.raw 2 0x1df7fd5 8 0x132022404013402]⟩,⟨2,0x21f51eb,0x1010010200111,[.raw 2 0x1df7fd5 23 0x53d193c1938142b1e2414235022080e020d2d13013402]⟩,⟨2,0x6634d36,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17985.length) := [(0xa42d9,0,0),(0x14858a,0,1),(0x147f86,0,2),(0x1480c2,0,3),(0x1485c6,0,4),(0x148149,0,5),(0x1480c5,0,6),(0x148368,0,7),(0x147e9b,0,8),(0x148621,0,9),(0x148005,0,10),(0x1481e5,0,11),(0x14827c,0,12),(0xbd8566d,0,61),(0xa4418,1,1),(0x147d94,1,2),(0x147e76,1,3),(0x1483fe,1,4),(0x1480bc,1,5),(0x148531,1,6),(0x147f18,1,7),(0x147c98,1,8),(0x148629,1,9),(0x1480bd,1,10),(0x1486c3,1,11),(0x148456,1,12),(0xa4359,2,2),(0x148537,2,3),(0x148044,2,4),(0x14832b,2,5),(0x147fed,2,6),(0x1484a2,2,7),(0x1486df,2,8),(0x147ef9,2,9),(0x148415,2,10),(0x147e75,2,11),(0x148146,2,12),(0xa4220,3,3),(0x14816d,3,4),(0x148349,3,5),(0x14807d,3,6),(0x1483ad,3,7),(0x1485e9,3,8),(0x147f94,3,9),(0x14838f,3,10),(0x147f53,3,11),(0x148187,3,12),(0xf2410ba,3,16),(0x70bfb5,3,24),(0xdd2aeb4,3,34),(0x1e71ab1,3,40),(0x31f37652,3,47),(0xa4319,4,4),(0x148193,4,5),(0x147fb1,4,6),(0x14840c,4,7),(0x147ef3,4,8),(0x1485d7,4,9),(0x147fb9,4,10),(0x147fdf,4,11),(0x14830c,4,12),(0xa416e,5,5),(0x14821d,5,6),(0x148299,5,7),(0x148466,5,8),(0x1480d6,5,9),(0x14835d,5,10),(0x148228,5,11),(0x14816e,5,12),(0xa4461,6,6),(0x147df9,6,7),(0x147f8d,6,8),(0x14831e,6,9),(0x14823a,6,10),(0x148874,6,11),(0x148505,6,12),(0xa4287,7,7),(0x14836f,7,8),(0x1481af,7,9),(0x1481f3,7,10),(0x147c15,7,11),(0x1482fc,7,12),(0x5d24e60,7,40),(0x122feae,7,46),(0xa4613,8,8),(0x147b02,8,9),(0x14879f,8,10),(0x148170,8,11),(0x147c1e,8,12),(0xa43c4,9,9),(0x147e3a,9,10),(0x148166,9,11),(0x1486f5,9,12),(0xa42d4,10,10),(0x1484ae,10,11),(0x147df7,10,12),(0xa458e,11,11),(0x1481f5,11,12),(0x3c86c291,11,53),(0x4a62d298,11,56),(0x8522e29,11,61),(0xa43a3,12,12),(0xb8f0f9,13,40),(0xb319812,13,57),(0x2521f4a0,14,34),(0x1c1ff4b,14,61),(0x8036c86,15,46),(0x14f63481,15,61),(0x8dd4828,16,46),(0x6e3298c,16,61),(0x1fef828c,18,34),(0xb3b7d2d,18,35),(0x48af767,21,61),(0x5a6dbbe,22,61),(0x17136b94,24,46),(0x27f70,25,40),(0x954249,25,57),(0x96aec73,25,61),(0xed3527d,26,61),(0x225900a,27,57),(0x64c2d73,28,53),(0x46dd3e07,29,35),(0x135467a,29,40),(0x1acab2c,29,56),(0x169ccd49,29,57),(0xab21f1,30,40),(0xe3c0d83,30,57),(0x221bcf1c,32,34),(0x2354a770,32,36),(0x17087d15,32,53),(0x2617c85,32,57),(0x73a3aab,34,35),(0x5df2023,34,40),(0x49244739,34,46),(0x5251cf97,34,56),(0xba84f363,34,58),(0x1cb5276,35,36),(0x5a758f54,35,43),(0xda6e8da0,35,47),(0xffddcf6,35,61),(0x453af7bd,36,51),(0x320c75fb,36,56),(0x655e10c7,36,58),(0x1dd4d39,39,56),(0x43435e,40,43),(0xff4d11,40,46),(0x12f3467,40,47),(0x176e5c8,40,51),(0x117011c,40,52),(0x20e1c9,42,61),(0x20e267ad,43,45),(0x2909abaf,43,48),(0x255379d,43,51),(0x19ab6f8d,45,57),(0x3a801dd8,46,57),(0x138b4e20,47,58),(0x2483f3b3,47,60),(0x27aa487,48,53),(0x2bcfd361,50,53),(0x2b0730d,51,57),(0xefc7d9a,52,57),(0x1002395a,53,58),(0x156fe077,53,59),(0x21ea63a1,56,61),(0x1d1852ba,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3e5b876,![2,2,-2,-1,4,-1,-2,-1,-1,0,0,0,-1]),(0x3fa87,![8,-15,8,-3,8,-1,-9,-11,-9,-7,1,-40,35]),(0x70e3b,![4,-22,17,12,5,6,-37,17,40,-24,17,-19,-36]),(0x1e258a,![22,37,-31,-21,12,-6,7,-15,-14,14,0,40,-19]),(0xd6289,![35,-15,10,-12,16,6,-40,-5,27,-20,3,0,-28]),(0x10468c,![28,5,-7,-6,32,-8,-24,18,-34,29,-26,-40,23])]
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
theorem conclusion : AffineWireTree.Solves t17985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17985

namespace W113Vega13.C00.N17986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,10264,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13c0201340132012d06]⟩,⟨2,0x21b8a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13c020130020704]⟩,⟨2,32766,0x1100100111200,[.raw 2 0x17df57f 10 0x13b0201380134013206]⟩,⟨2,0x1bd63,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013002]⟩,⟨2,10816,0x1100110121100,[.raw 2 0x17d775f 8 0x13b020704013302]⟩,⟨2,11733,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,2648,0x111011020011,[.raw 2 0x3575ff5 8 0x130020704013c02]⟩,⟨2,0x1f819,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013c02]⟩,⟨2,7495,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013602]⟩,⟨2,86778,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013a020004]⟩,⟨2,27528,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x238be,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13d02012d020c020306]⟩,⟨2,41919,0x1102111000,[.raw 2 0x3f5f57f 10 0x13d020304012d020c04]⟩,⟨2,35351,0x1101210000,[.raw 2 0x3f5ddff 12 0x13d02012d0222020c020308]⟩,⟨2,28530,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,283,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013d02]⟩,⟨2,0x24031,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,29595,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17986.length) := [(966,0,0),(1444,0,1),(1062,0,2),(1090,0,3),(973,0,4),(992,0,5),(861,0,6),(1343,0,7),(1685,0,8),(895,0,9),(978,0,10),(1435,0,11),(388,0,12),(921,1,1),(1396,1,2),(917,1,3),(995,1,4),(648,1,5),(925,1,6),(1125,1,7),(1145,1,8),(671,1,9),(1292,1,10),(1956,1,11),(928,1,12),(805,2,2),(999,2,3),(623,2,4),(902,2,5),(1025,2,6),(1221,2,7),(1206,2,8),(646,2,9),(1458,2,10),(1674,2,11),(930,2,12),(567,3,3),(1147,3,4),(1221,3,5),(1127,3,6),(1104,3,7),(1078,3,8),(1205,3,9),(1029,3,10),(904,3,11),(1121,3,12),(0x66d93,3,16),(0x152657,3,36),(0x1ffe4,3,40),(0xd5b28,3,45),(0x21bf5e,3,47),(32595,3,53),(0x2574a,3,56),(0x1ac3c8,3,58),(0x1fc265,3,59),(833,4,4),(1128,4,5),(1148,4,6),(978,4,7),(772,4,8),(1489,4,9),(847,4,10),(708,4,11),(1523,4,12),(761,5,5),(1527,5,6),(720,5,7),(933,5,8),(1634,5,9),(593,5,10),(598,5,11),(1004,5,12),(837,6,6),(233,6,7),(551,6,8),(1676,6,9),(518,6,10),(1315,6,11),(1093,6,12),(1208,7,7),(1886,7,8),(368,7,9),(1953,7,10),(491,7,11),(1141,7,12),(0x736eb,7,34),(7997,7,40),(0x1b0050,7,43),(924,8,8),(692,8,9),(1446,8,10),(891,8,11),(587,8,12),(976,9,9),(280,9,10),(617,9,11),(1175,9,12),(1043,10,10),(1210,10,11),(1328,10,12),(1478,11,11),(681,11,12),(49057,11,18),(0x2a09d6,11,34),(0x1879f6,11,36),(0xc9f88,11,43),(0x23fc9,11,56),(1045,12,12),(0x5c082,13,34),(1412,13,43),(39603,15,34),(0x61052,18,35),(17497,18,45),(0x31fc9,24,34),(0x483a5,24,35),(72782,24,46),(0x795ba,24,53),(0xbd8ed,29,35),(0x4f193,29,53),(76352,29,56),(0x1b41ad,32,36),(36690,34,40),(0x39259,34,45),(0x15864d,34,46),(0xb513a,34,50),(0x2de0d4,34,58),(62808,35,39),(56808,35,40),(0x35f62,35,57),(34524,36,46),(0x89427,36,48),(0xc7f0f,36,50),(0x2269d,36,58),(37250,39,46),(10291,39,56),(1830,40,46),(33752,40,47),(16025,40,51),(24252,40,56),(14039,40,57),(12145,40,61),(0xf4e61,43,48),(8326,46,57),(0x1e502,46,59),(0x1849c8,46,60),(0x187bb,46,61),(0x588d7,47,47),(0x1cef32,47,56),(0x117359,47,60),(0xa70f4,50,53),(0x10d1ed,50,56),(0x35fd9,53,60),(0x6b710,56,59),(0x2aa85,57,60),(0x1be4a,57,61),(0x5db30,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63555,![4,1,0,0,3,-2,-2,-1,-1,-1,-1,0,3]),(59,![36,4,-2,0,-7,9,3,-6,19,7,-24,6,-40]),(503,![11,-3,3,0,-7,-9,-26,40,29,-22,24,-20,-6]),(1560,![3,12,8,0,-11,-40,32,-5,6,-18,14,18,-5]),(460,![21,30,-24,-4,40,-22,-20,12,-7,1,-6,-3,17]),(2379,![6,21,-29,-12,2,8,15,-26,6,18,3,4,-40]),(1729,![27,-8,5,-5,-4,-1,-16,21,40,-17,-4,-25,-26]),(789,![8,22,16,-5,-13,-18,-4,1,4,-22,15,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t17986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17986

namespace W113Vega13.C00.N17987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1edbf6f,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x5e92f0a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013c02]⟩,⟨2,0x3aa6170,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013c02]⟩,⟨2,0x3954c81,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013002]⟩,⟨2,0x96ade70,0x110101000210,[.raw 2 0x35ddff7 10 0x13602013c013a013706]⟩,⟨2,0x8b44c99,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x5d5a203,0x211011000011,[.raw 2 0x3d75ff5 6 0x13c02013b02]⟩,⟨2,0x254917b,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x2274df8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x26b5584,0x111021000011,[.raw 2 0x357dff5 8 0x13c02013a022404]⟩,⟨2,0x734e95a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x39244cd,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2e0fd6d,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13b0138012b022208013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17987.length) := [(0x8d97d,0,0),(0x11b545,0,1),(0x11ba25,0,2),(0x11b67c,0,3),(0x11b1d8,0,4),(0x11b34f,0,5),(0x11b3f3,0,6),(0x11b3d4,0,7),(0x11bb81,0,8),(0x11ad07,0,9),(0x11b771,0,10),(0x11b1b7,0,11),(0x11b37d,0,12),(0x8d907,1,1),(0x11b1a0,1,2),(0x11b397,1,3),(0x11b563,1,4),(0x11b64a,1,5),(0x11b5ad,1,6),(0x11b747,1,7),(0x11b57d,1,8),(0x11b7ba,1,9),(0x11b392,1,10),(0x11b448,1,11),(0x11b170,1,12),(0x314bf2,1,40),(0x8d668,2,2),(0x11af37,2,3),(0x11ba91,2,4),(0x11b548,2,5),(0x11b565,2,6),(0x11b5f3,2,7),(0x11b41c,2,8),(0x11bac1,2,9),(0x11b2c6,2,10),(0x11b4d4,2,11),(0x11b13e,2,12),(0x8d824,3,3),(0x11bb90,3,4),(0x11b54f,3,5),(0x11b5fb,3,6),(0x11af28,3,7),(0x11b628,3,8),(0x11b71c,3,9),(0x11b4b7,3,10),(0x11b245,3,11),(0x81a0fee3,3,12),(0xda299b4,3,15),(0x5dec6f82,3,35),(0x1157d4302,3,36),(0x44f4d11,3,40),(0x70671182,3,47),(0x2a3c1e1c,3,53),(0x57f10520,3,56),(0x39bbcff6,3,58),(0x1a7c1729,3,59),(0x8d77e,4,4),(0x11b443,4,5),(0x11b401,4,6),(0x11b79e,4,7),(0x11b53d,4,8),(0x11b0eb,4,9),(0x11b70f,4,10),(0x11b25b,4,11),(0x11b84f,4,12),(0x362f1ab5,4,34),(0x8daa3,5,5),(0x11b4e5,5,6),(0x11b420,5,7),(0x11b23b,5,8),(0x11b5c8,5,9),(0x11b50a,5,10),(0x11b6e5,5,11),(0x11b5d9,5,12),(0x8da29,6,6),(0x11b595,6,7),(0x11b2ed,6,8),(0x11b54e,6,9),(0x11b59b,6,10),(0x11b735,6,11),(0x11b55d,6,12),(0x8d5bd,7,7),(0x11b99a,7,8),(0x11af63,7,9),(0x11b651,7,10),(0x11b4c5,7,11),(0x11b3a3,7,12),(0x8d7f9,8,8),(0x11b75f,8,9),(0x11b33e,8,10),(0x11b67f,8,11),(0x11bac2,8,12),(0x8d735,9,9),(0x11b8ef,9,10),(0x11b50d,9,11),(0x11b4aa,9,12),(0x8d7d6,10,10),(0x11b2e2,10,11),(0x11b5d0,10,12),(0x8dbe7,11,11),(0x11b0c6,11,12),(0xbfa32d4,11,57),(0x8d60d,12,12),(0x6ab65e6,13,34),(0x5a78d47,13,60),(0x28a81740,15,36),(0x20929fe4,16,35),(0x198e60be,16,56),(0x248fd9dc,18,34),(0x18910173,18,35),(0xac469f3,18,53),(0x3d658cc,18,57),(0x18393c02,22,34),(0x18464e77,23,34),(0x1d39f058,24,34),(0xe2d78c5,24,36),(0xe90d53,24,53),(0x1bf76548,26,34),(0x5d22259,29,36),(0x26aad1,29,53),(0x15b6c5f1,29,56),(0x10e76965,29,60),(0x7226ab3,31,34),(0x31dd5d47,32,36),(0x2a13d77,32,57),(0x1971a40,34,40),(0x76a74f7e,34,50),(0x963b1cf5,34,58),(0x7243a8a7,34,59),(0x1b80944,35,40),(0x2d1388a,35,43),(0x455764d2,35,47),(0x30ab1595,35,57),(0x23da42f,36,40),(0x57ef176,36,50),(0x3c2ea542,36,51),(0x72d2ed3,36,55),(0x172e9930,36,59),(0x2c8ae5,40,43),(0x14a14f3,40,46),(0x23bc2,40,47),(0x7bbcc8,40,53),(0x1345bae,40,54),(0x1717eb5,40,57),(0xb9934d,40,60),(0xab0abf,43,43),(0x35eed291,43,51),(0xe7d8f28,43,55),(0x4aa1ba5d,43,58),(0x208de9a,44,57),(0x2b193ff,45,57),(0x4dedb53c,46,57),(0x2dab7bd7,49,53),(0x535b23b3,50,53),(0x53a81f27,50,56),(0x4f6be74b,51,53),(0x200342f3,53,57),(0x4eb91261,53,59),(0x22300dfc,54,57),(0x4a1d10d,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22ed2fc,![1,2,-1,-1,4,-2,-2,0,-1,-1,1,0,1]),(0x84050,![17,-9,-7,-13,18,-3,-6,19,20,8,-31,-4,-40]),(39811,![9,4,28,23,-22,-18,-25,40,15,-31,21,9,-11]),(0x837d0,![24,34,8,-21,33,-19,-19,-40,-16,-15,5,29,27]),(0xe7752,![13,-16,-40,-30,30,1,1,-8,16,10,19,0,-37]),(0xfae10,![8,-7,-5,19,17,-6,-6,-9,2,-1,12,-40,19]),(0x6732b,![39,0,19,3,-4,-28,-28,40,30,-33,6,1,-16]),(0x6edb5,![36,-7,-23,5,7,-6,-6,40,-38,40,-15,11,20])]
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
theorem conclusion : AffineWireTree.Solves t17987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17987

namespace W113Vega13.C00.N17988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1b624,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a022404013b020b04]⟩,⟨2,94330,0x1100120111100,[.raw 2 0x17df55f 10 0x13a0224020b06013b02]⟩,⟨2,34534,0x110101000211,[.raw 2 0x35ddff5 8 0x136020004013a02]⟩,⟨2,59623,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013002]⟩,⟨2,98070,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013a020004]⟩,⟨2,0x41e95,0x11021000011,[.raw 2 0x3d7dff5 10 0x13b02013a0224020b06]⟩,⟨2,13570,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,4965,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013a02]⟩,⟨2,0x1f5d1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2cff2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17988.length) := [(1319,0,0),(4418,0,1),(3343,0,2),(3034,0,3),(3888,0,4),(4412,0,5),(4551,0,6),(2892,0,7),(2912,0,8),(4321,0,9),(3706,0,10),(3883,0,11),(4767,0,12),(1351,1,1),(4039,1,2),(4300,1,3),(2820,1,4),(4102,1,5),(4077,1,6),(4158,1,7),(4232,1,8),(3757,1,9),(4094,1,10),(3717,1,11),(3331,1,12),(1697,2,2),(3120,2,3),(4027,2,4),(4173,2,5),(4190,2,6),(3221,2,7),(3715,2,8),(4436,2,9),(3309,2,10),(3690,2,11),(3782,2,12),(1235,3,3),(4183,3,4),(4394,3,5),(4458,3,6),(2727,3,7),(3643,3,8),(4920,3,9),(2884,3,10),(3527,3,11),(0x161d46,3,12),(5838,3,16),(0x42f99,3,24),(0x298804,3,35),(0xecaaa,3,36),(45415,3,40),(0x19d133,3,47),(0x3a274a,3,53),(0x17ec6f,3,55),(0x37cd07,3,56),(1240,4,4),(4444,4,5),(4447,4,6),(3884,4,7),(3627,4,8),(3792,4,9),(4338,4,10),(3719,4,11),(3945,4,12),(1516,5,5),(2962,5,6),(4533,5,7),(4210,5,8),(3205,5,9),(3969,5,10),(3976,5,11),(3603,5,12),(1440,6,6),(4586,6,7),(4279,6,8),(3162,6,9),(3972,6,10),(3957,6,11),(3532,6,12),(1393,7,7),(3390,7,8),(4725,7,9),(3218,7,10),(3631,7,11),(4029,7,12),(1423,8,8),(3856,8,9),(4171,8,10),(3981,8,11),(4965,8,12),(1395,9,9),(4612,9,10),(4128,9,11),(4176,9,12),(1459,10,10),(3531,10,11),(3119,10,12),(0x3c33a0,11,11),(3460,11,12),(0x1bf441,11,36),(0xb1574,11,47),(1130,12,12),(0x2df137,12,51),(0x1e2b79,12,53),(0x80deb,12,55),(0x2f6db,12,58),(0xe35a2,15,34),(0x1ecf5,15,36),(50227,15,47),(0x423c3,16,55),(0xf4106,18,35),(0x89996,18,46),(0x5692b,18,53),(0x1f9a1,18,57),(0x26818,18,59),(0x318c7,23,34),(0x7f698,24,36),(0x39197,24,55),(0xd993d,26,34),(55125,29,36),(11610,29,48),(6937,29,51),(0x4c131,29,55),(63341,30,34),(0x2786b,31,57),(0x1f154,32,34),(0x14cb46,32,36),(0x576b8,32,53),(90253,32,57),(19164,34,40),(0xc7547,34,45),(0x87f06,34,46),(0x14bd89,34,53),(0x36962,34,55),(52165,34,56),(0x332e41,34,58),(0xc60a2,35,47),(0x1b8a95,35,50),(0x246d6d,35,57),(0x2ce5bf,35,59),(0x5c5ae,36,55),(0x4f84a,36,58),(6688,40,46),(40320,40,47),(7493,40,51),(30893,40,53),(6938,40,55),(1190,40,57),(6926,40,59),(0x4adc2,44,59),(0x58594,46,54),(0x107307,46,57),(7299,46,59),(0xcf26f,47,47),(0x663db,47,58),(0x157220,50,53),(0x66c88,50,55),(0x1ae241,50,56),(0x20ee8,51,51),(0x17a634,51,53),(0xfbc25,53,57),(0xb1858,53,58),(95419,54,54),(69144,55,59),(0x528a7,57,57),(0x115ff2,57,59),(0xd1b88,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(597,![9,-37,2,4,-40,21,21,-1,6,8,5,-7,-13]),(706,![19,-3,-7,-14,15,-7,-9,-1,29,15,-26,-10,-40]),(332,![34,-13,23,40,-3,-25,-28,38,17,-33,21,6,-9])]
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
theorem conclusion : AffineWireTree.Solves t17988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17988

namespace W113Vega13.C00.N17990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x121e7321e5cfc06fea6,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x57c5be10a3ea7e394e,0x1100100121100,[.raw 2 0x17df75f 8 0x13b020133020704]⟩,⟨2,0x1671272f7ab8642ee5c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x58ecacd2c95c90ff7a,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013a02]⟩,⟨2,0x471d8ea6feda4c8a32,0x1100110121100,[.raw 2 0x17d775f 8 0x13b020704013302]⟩,⟨2,0x3e8327ee5d14b1a032,0x11001020011,[.raw 2 0x3d7dff5 8 0x13302013b020704]⟩,⟨2,0x3cd91fb905dc6a9d1a,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xa2cc07e2f8eb42027e,0x110101000021,[.raw 2 0x35ddffd 8 0x13a02012f020404]⟩,⟨2,0x8cd0e12da365ebd660,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4394313a0434583394,0x110201001011,[.raw 2 0x35fdf75 21 0x13a020304053a05320a2c052b0a220818020d0f0f]⟩,⟨2,0x397b222efa6a86f7f8,0x110101210001,[.raw 2 0x35dddfd 38 0x4bf3a02de3802de3701e13302933004bf2c0829252801962306d22250203c0f09fb19012f02]⟩,⟨2,0x52733456678303f30c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x957a288120e79f3db6,0x1001010201110,[.raw 2 0x1f77f57 38 0x12f0204bf3a02de3802de3701e13302933004bf2c0829252801962306d22250203c0f09fb19]⟩,⟨2,0x361fe505d2eb8c444e,0x1010012000111,[.raw 2 0x1df7fd5 8 0x138020c04013402]⟩,⟨2,0x402cc648aa214a646a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17990.length) := [(0x57fc7f72a9afcf6c998,3,13),(0x239ce7edccb673ffa50,3,15),(0x5255a2bfd850e19b04,3,16),(0x333ab586cd19bc4ee9c,3,22),(0xf9c0f00532c1bd2938,3,25),(0x26f74cf563f18b579b8,3,32),(0x23942aa8a8b7e56628,3,33),(0x358a862926887e74f8,3,40),(0x502078724e403484b70,3,53),(0x417f1c5c0e3af305bac,7,15),(0x3828d4bf35a4869a27c,7,29),(0x1bc7dc9d80d20f8cb44,11,18),(0x1d2f2625bccf8f1efec,11,24),(0x1bd3962c9a2e82d1f54,11,31),(0xebbafb441270bb0828,13,51),(0x19a3a1a32f1eb47a05e,13,56),(0x282727ad6dd0761d28,14,14),(0x1c9bed8a502a275a54c,15,34),(0xc50fa0e031b59b5f4,15,36),(0x5db811355ed89c8b9e,15,56),(0x5ebe9f209765a1f1d8,16,56),(0x3de38dcc088a8bd50e,17,53),(0x1b1e17fc263f435546,18,52),(0x128c584a760bbceae6e,18,53),(0x27a7662790a7fb50a10,22,35),(0x18f896615dfcfc7a6b0,22,47),(0x7057686eb1d20b17286,22,56),(0x4a22381e327db08c8ac,23,35),(0x13ad6cb9e3420a395dc,24,34),(0x32d53d5777edd02460,24,40),(0x14e94fcadd512d73fcc,24,52),(0x28148f155f26f5835e8,25,51),(0xd72e6f5d932e8c481e,25,57),(0xd751e778119d4ea38a,26,58),(0xaa6b97466c841fea16,27,58),(0x921fd838a78d0ec1e2,28,53),(0x27cbc673903ad6dd0f8,28,58),(0x122c3f4aedd4d1baafc,29,58),(0xb2456a1341a7da4f4,32,40),(0x2cc3d1e35a6a670c7c,32,53),(0x11881e3f10d27d4f4dc,32,56),(0x3af07307db76b6af6,33,56),(0x2aa067e8bdd513fc758,33,58),(0x42edfdaceb23136cf50,34,34),(0x4942816d8b4623da56,34,40),(0xbd7afbe6197ebda1700,35,43),(0x2f06826a69615898220,35,49),(0x5d8cd9d80071b2c7b26,35,51),(0x1ff343c8bd958a5b282,35,55),(0x1ef4cb039a9cb86a5dc,35,57),(0xe6dc90b0b7c2a3bfe,38,46),(0x5feadd0da66403fd32,38,58),(0xddb2c361449a8666b,39,46),(0x39a24b66750c2b06b,40,40),(0x8751fc430b436432c5,40,51),(0x130dde5a69ff8becf1,40,55),(0x8cf7a03d76f04c2a6a,40,56),(0x70c299b4abddbcf506,40,57),(0x29f388cc0e16ee35c7,40,58),(0x496c381dc2d6fdad03c,43,43),(0x2aff0d7e7553aef1cd4,45,45),(0xc1d543be674c24d0e5,45,55),(0x2d32e81a58d6fb06427,45,59),(0x3bbab9119d81a374148,46,54),(0x31652766172da6853fe,47,49),(0x4fc6394f836df5e7c04,47,51),(0x1dd8d3537a5aa2ee1fd,47,57),(0x5dd1f1e7a5828852030,50,53),(0x3159f2bfee2684ffb50,51,51),(0x27128c43bed4372b8da,51,53),(0x797cf2cb7294206596,51,56),(0x75ef05b3cf66b59b668,51,58),(0x1f2f65d6dd0233ba705,52,52),(0x16b0c4d942636b52d98,53,55),(0x124e6924c9a56f30acb,53,57),(0x523a915a12f49a94bc8,56,57),(0x898bf9adfe26027d1d4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17990

namespace W113Vega13.C00.N17991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x568ab,0x11012000011,[.raw 2 0x3d77ff5 21 0x13b020538053705360f35052d021a0611020f1911]⟩,⟨2,85032,0x111012000011,[.raw 2 0x3577ff5 27 0x13b020b040a390f380a37143505330a23061804110a0c0a031e15]⟩,⟨2,32762,0x1100102111100,[.raw 2 0x17df55f 21 0x538053705360f35052d021a0611020f1911013b02]⟩,⟨2,0x1f5d4,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x2fc44,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,91,0x1000102111100,[.raw 2 0x1fdf55f 27 0xa390f380a37143505330a23061804110a0c0a031e15013b020b04]⟩,⟨2,95913,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013a02]⟩,⟨2,22595,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,17493,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,12265,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,37655,0x1010012000111,[.raw 2 0x1df7fd5 8 0x138020c04013402]⟩,⟨2,17598,0x110101210001,[.raw 2 0x35dddfd 38 0x4bf3a02de3802de3701e13302933004bf2c0829252801962306d22250203c0f09fb19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17991.length) := [(18720,0,0),(37916,0,1),(37674,0,2),(37582,0,3),(37249,0,4),(38186,0,5),(37874,0,6),(38219,0,7),(37897,0,8),(37947,0,9),(37738,0,10),(37832,0,11),(37717,0,12),(18888,1,1),(37852,1,2),(37776,1,3),(37981,1,4),(37788,1,5),(37909,1,6),(37747,1,7),(37868,1,8),(37911,1,9),(37811,1,10),(37877,1,11),(37707,1,12),(18848,2,2),(37772,2,3),(37633,2,4),(38041,2,5),(37890,2,6),(37867,2,7),(37906,2,8),(37901,2,9),(37757,2,10),(37868,2,11),(37645,2,12),(18701,3,3),(37677,3,4),(37918,3,5),(37963,3,6),(38125,3,7),(37852,3,8),(38107,3,9),(37714,3,10),(37848,3,11),(37509,3,12),(0x1c9721,3,35),(0x47d3f9,3,45),(0x50bf5,3,46),(0x292b6c,3,53),(0xc5f92,3,55),(0x1ef45,3,58),(18347,4,4),(38391,4,5),(37727,4,6),(38516,4,7),(37914,4,8),(37692,4,9),(37981,4,10),(37838,4,11),(37970,4,12),(0x28e1b0,4,58),(18726,5,5),(37855,5,6),(37579,5,7),(37762,5,8),(37832,5,9),(37915,5,10),(37851,5,11),(37877,5,12),(18883,6,6),(37892,6,7),(37800,6,8),(37753,6,9),(37921,6,10),(37806,6,11),(38049,6,12),(18720,7,7),(37825,7,8),(37826,7,9),(37844,7,10),(37881,7,11),(37884,7,12),(18900,8,8),(37827,8,9),(37849,8,10),(37807,8,11),(37900,8,12),(18795,9,9),(38071,9,10),(37875,9,11),(38178,9,12),(18813,10,10),(37820,10,11),(37631,10,12),(18903,11,11),(37891,11,12),(0xa383b,11,19),(56743,11,21),(0x3d896,11,25),(0x205918,11,35),(0x189693,11,48),(18717,12,12),(0x17a0f0,12,55),(6344,13,32),(34357,13,34),(2405,13,40),(26651,13,52),(0x3f4f1,13,58),(0x7428e,13,59),(38297,14,47),(51335,15,15),(0x2c10d,15,35),(0x29ccf,15,58),(0x96e83,17,53),(55144,17,55),(1741,18,26),(0x1bc51,24,35),(0x46fc8,24,58),(0x3faad,25,48),(8590,26,40),(0x3a0c9,26,50),(0x19c21,32,45),(0x6b263,32,53),(0x46023,32,56),(67213,34,40),(0x8fac0,34,45),(0x25d468,34,56),(0x15f1d6,35,45),(0x1f8dc0,35,47),(0x1d723d,35,53),(0xae1ad,35,54),(0x26d745,35,55),(0x211c2,36,40),(0x375d0,36,50),(0x8c6c7,36,51),(0x86132,36,58),(3842,40,46),(11489,40,56),(98115,44,50),(0x5f7bb,44,51),(0x2db46,45,48),(0x196439,45,50),(0x30f7b,45,51),(0x19fc65,45,58),(0x49d6e,45,59),(0x20c3e,46,50),(0x62776,46,51),(0x3c0c2,47,47),(0x7d948,47,50),(0x73ab5,47,54),(0x50e63,48,53),(0xed40d,48,55),(0x285467,50,53),(0x122a86,50,56),(0x1cc294,51,53),(0x7c55f,51,55),(0x93e7e,53,54),(0xbe7c0,53,55),(0x91390,53,58),(0x91cb4,54,54),(0x15fe09,54,55),(0x173e7a,54,58),(0x1fec9,55,55),(0x11d82b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64336,![0,1,-3,1,3,-1,-2,4,0,-1,2,0,-2]),(971,![11,10,7,32,-20,0,-16,0,-2,-32,26,0,40]),(78273,![2,0,1,1,4,-2,0,-2,0,0,0,0,0]),(510,![24,-5,8,12,40,-21,1,-23,-3,0,1,0,3]),(967,![0,7,-40,36,0,31,6,-29,7,3,-22,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t17991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17991

namespace W113Vega13.C00.N17995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,43151,0x1100120111100,[.raw 2 0x17df55f 14 0x13b01390136022402030a013c02]⟩,⟨2,0x2d2dd,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,27876,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390138013106]⟩,⟨2,86885,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,17994,0x110101000210,[.raw 2 0x35ddff7 27 0x136020f3b193914380f3705330a32052e021c0418041128032d17]⟩,⟨2,90819,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224020306013002]⟩,⟨2,61917,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13b0224020306013c0139013606]⟩,⟨2,0x268df,0x11021000011,[.raw 2 0x3d7dff5 14 0x13c02013b01390136022402030a]⟩,⟨2,0x19f22,0x11012000011,[.raw 2 0x3d77ff5 21 0x13c02053b053805370f35052d0221061102101911]⟩,⟨2,2981,0x111021000011,[.raw 2 0x357dff5 14 0x13c0139013606013b0224020306]⟩,⟨2,31736,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x26634,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,29340,0x110101000211,[.raw 2 0x35ddff5 10 0x136020004013b020304]⟩,⟨2,819,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1380222020c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17995.length) := [(1232,0,0),(1776,0,1),(1785,0,2),(2373,0,3),(1870,0,4),(1387,0,5),(1411,0,6),(2929,0,7),(2372,0,8),(1366,0,9),(2038,0,10),(1923,0,11),(1235,0,12),(0x98f2b,0,54),(1241,1,1),(1977,1,2),(1413,1,3),(2486,1,4),(1685,1,5),(1681,1,6),(1563,1,7),(1476,1,8),(1964,1,9),(1846,1,10),(2119,1,11),(2363,1,12),(958,2,2),(1746,2,3),(1845,2,4),(2000,2,5),(2064,2,6),(1642,2,7),(1793,2,8),(2033,2,9),(1841,2,10),(1870,2,11),(2008,2,12),(502,3,3),(1953,3,4),(2140,3,5),(2142,3,6),(1568,3,7),(2735,3,8),(2375,3,9),(1109,3,10),(1758,3,11),(648,3,12),(0x1d7170,3,35),(0x8a5e3,3,46),(0x79adb,3,47),(0x3bdbf7,3,53),(0x22a6ec,3,55),(0x205dd5,3,56),(0x14df75,3,59),(1416,4,4),(1304,4,5),(1288,4,6),(2197,4,7),(1648,4,8),(1424,4,9),(2108,4,10),(2475,4,11),(2387,4,12),(1206,5,5),(2426,5,6),(1407,5,7),(1575,5,8),(2184,5,9),(2085,5,10),(1602,5,11),(2434,5,12),(1166,6,6),(1455,6,7),(1524,6,8),(2155,6,9),(2051,6,10),(1584,6,11),(2442,6,12),(1367,7,7),(3072,7,8),(1652,7,9),(1357,7,10),(1970,7,11),(178,7,12),(1250,8,8),(1301,8,9),(2059,8,10),(1868,8,11),(1196,8,12),(956,9,9),(2339,9,10),(1740,9,11),(2760,9,12),(721,10,10),(1881,10,11),(1507,10,12),(1105,11,11),(2002,11,12),(0xf9cbb,11,54),(0xec883,11,57),(1365,12,12),(0x29d601,12,51),(0x5eadf,12,55),(0x58e5b,12,57),(0x197f3,15,34),(43622,16,47),(0x1b4d8,16,55),(36759,17,53),(0x38eee,18,35),(68728,18,51),(0x65c83,18,53),(0x8c05b,24,36),(94349,24,53),(48796,24,55),(0x988b8,26,34),(0x2844e,28,36),(33924,29,36),(0x1c1b9,29,51),(68583,29,53),(73559,29,55),(0x20dac,29,56),(60130,29,57),(0x44185,31,34),(0x86a77,32,34),(0x193f81,32,36),(17306,32,53),(51361,33,50),(61999,34,38),(0x3b8e8,34,44),(0xf6a86,34,47),(0x1723b7,34,53),(0x9e732,34,55),(0x70db9,34,56),(0x17b2d7,34,57),(0xe69f4,34,59),(0x4071b,35,47),(0x22dfa0,35,49),(0x22b776,35,50),(0x11a3a5,35,60),(20138,36,40),(0x23431d,36,50),(0x4dbed,36,51),(0xa8d03,36,54),(0x6fca4,36,55),(22941,38,53),(11071,40,46),(34149,40,47),(4161,40,58),(66871,43,59),(0x804fc,44,50),(0x192e3,45,50),(0x783ec,46,54),(0x1ddf8,46,60),(0xd555a,47,47),(0x41fa4,47,55),(0x7692d,50,53),(0x5dfe8,50,55),(0x7b369,50,56),(0xa812f,50,57),(0x1b6aa,50,59),(0xfea5b,51,53),(89999,51,60),(0x4da12,54,54),(95734,56,60),(0xb4ba2,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(777,![2,25,-2,-14,40,-21,-21,1,-9,-10,0,21,13]),(1916,![10,-4,-3,-40,12,7,7,-23,15,20,-26,0,-27]),(607,![27,-11,-6,12,3,-18,-18,40,30,-18,-4,2,-40])]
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
theorem conclusion : AffineWireTree.Solves t17995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17995

namespace W113Vega13.C00.N17998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x10464ee3007a89502e4,0x1100100121100,[.raw 2 0x17df75f 8 0x13c020133020704]⟩,⟨2,0xf1001e628a9d55f420,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x62c0f73c6ee20d29bc,0x1001010111201,[.raw 2 0x1f7757d 27 0xf3b193914380f3705330a32052e021c0418041128032d17013602]⟩,⟨2,0xb3de97dc702b2dca60,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390138013106]⟩,⟨2,0x5e018ff9d498f6b728,0x110101000210,[.raw 2 0x35ddff7 27 0x136020f3b193914380f3705330a32052e021c0418041128032d17]⟩,⟨2,0xe7b5f8a0829f59ad7c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x318545c9778214c778,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x3462cb437775459fc4,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224020306013002]⟩,⟨2,0x703e4f0f735d293334,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13e02013102]⟩,⟨2,0x8a8162bf8f06a0d138,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13e02013402]⟩,⟨2,0xb1dbcf5856f7147900,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3be720f64a654cd4e0,0x111001020011,[.raw 2 0x357dff5 10 0x13002013b0224020306]⟩,⟨2,0x694958f2377326e474,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17998.length) := [(0x45d0bda9ca75c84bd80,3,16),(0x79066d4612d367672c,3,40),(0x20331cd980764d287ac,3,53),(0x12a22409b4b9b686d8d0,3,56),(0x4e6fdad4939624d9d58,7,18),(0xb579b0bbe4ecacbd8c,7,40),(0x191593744ea0dc80a0,7,62),(0x2dcdef26952f98c7510,11,62),(0x3bf99963a0a274ab60,15,46),(0xdaa87ba7770ccc3e98,16,46),(0x24d160fb16d12399720,16,56),(0x182b57d2e9f00a45a68,18,47),(0x18893624ab2994db67c,18,53),(0x3a2565beb1dfe46a28,18,59),(0x9b32f313a4c7aab04,20,40),(0x2af44683bc58e8104,20,56),(0xbf9fe37e7bc4f42070,24,36),(0x32be724c0bf98569304,24,46),(0x27b05e9e7df56f24948,24,62),(0x2591a2cc7b6ad44f408,25,51),(0x445b7c6e49da99fff8,27,34),(0xcab8bd15258c1ff3f8,29,29),(0xf563e35be6ee59ba50,29,46),(0x8bc60de8cb9a3940c8,29,57),(0xd0517200b67f513cc,31,61),(0x2407f19db4d624cdfb8,32,36),(0x56d72e1b8e91b5b78c,34,38),(0x9216ff27a268404658,34,40),(0x5a10a3e15f4f0da5464,34,46),(0xa380c97f6c2fe1e520,34,48),(0x2977a78b581fcfd84d0,34,51),(0x11f72e444bf6998d77f8,34,56),(0x563841f734c62370cc,34,57),(0x3bf0373011b7e55bf44,34,59),(0x4411c9b385d3ef50444,35,43),(0x11a1fcf851647f82c8a4,35,47),(0x11ad2f213b757bc61ac,35,51),(0x7795f99de6c5397a8c,36,40),(0x640a5f53c5909408528,36,50),(0xe785bb026ecd787294,36,56),(0xf1af9ab3cc8d9ed77b0,36,59),(0xb13966693c82d744308,36,61),(0x197c0f8d8da8750df,39,39),(0xaa88c16fb5031cb3,39,40),(0x3eb97c8713500d087c,40,43),(0x3926826510bae219d8,40,46),(0xc9490bef079d32d9f,40,47),(0x3397d8bf8ac5dfcfa6,40,51),(0xfd08564ea164ca6fb,40,54),(0x1285110687563b9250,40,56),(0x22fda93cb5dd898d3e2,43,43),(0x7a1d61461daa956cba,43,47),(0x5d9bc74d175a5792118,43,51),(0xd09d1639a45568369f0,43,56),(0x213887396efe3f8c296,43,59),(0x290be9520b094c4ae4a,46,51),(0x236bd0cc81010c708d6,46,54),(0x1288b3c30377fac0ddc,46,60),(0x2ae66ec25a6a9d56ece,46,62),(0x76534ddfd2fbbd7a70f,47,47),(0xc7fee01b084c49fd6,47,50),(0x1c94b5725a0d57e8246,47,55),(0x3c599ea31fe78640654,47,62),(0x7fd64dad9baaea39c56,48,62),(0x4ec4c72bf953de37244,50,53),(0x428874cc5aa507431a8,51,53),(0x5004700bf610d63d9d4,51,57),(0x373d7df1100bb4aca54,53,55),(0x75ee572494a1e08ca4,53,57),(0x8ce902e26849ee67f6,53,59),(0x5de40344dc7cc316b01,54,54),(0xa10fa6f4909a3a7f95c,54,56),(0x13f309557e14af71da2,54,59),(0x16ab7076cfff0600cde,55,59),(0x2b623b6f292a9df6c9c,57,62),(0x247ceb2de6be406da48,59,62),(0x538145781063e96c58,61,61),(0x60645fbb42634f8f744,61,62),(0x381f9819c23241c67c,62,62)]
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
theorem conclusion : AffineWireTree.Solves t17998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17998

namespace W113Vega13.C00.N17999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2c06c,0x1100100121100,[.raw 2 0x17df75f 8 0x13c020133020704]⟩,⟨2,0x1f80b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,38956,0x1001010111021,[.raw 2 0x1f7757d 12 0x1390133012f022408013602]⟩,⟨2,37853,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390138013106]⟩,⟨2,69293,0x110101000210,[.raw 2 0x35ddff7 27 0x136020f3b193914380f3705330a32052e021c0418041128032d17]⟩,⟨2,3831,0x1001010111201,[.raw 2 0x1f7757d 27 0xf3b193914380f3705330a32052e021c0418041128032d17013602]⟩,⟨2,0x20377,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,36100,0x111001020011,[.raw 2 0x357dff5 10 0x13002013b0224020306]⟩,⟨2,99561,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224020306013002]⟩,⟨2,0x1c77d,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13d02013e02]⟩,⟨2,94313,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13e02013d02]⟩,⟨2,47722,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,14440,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17999.length) := [(6762,0,0),(14437,0,1),(13388,0,2),(14623,0,3),(14468,0,4),(14631,0,5),(14640,0,6),(14530,0,7),(12320,0,8),(15432,0,9),(13495,0,10),(12870,0,11),(15940,0,12),(8075,1,1),(14745,1,2),(13980,1,3),(14277,1,4),(13692,1,5),(13803,1,6),(12809,1,7),(14861,1,8),(12591,1,9),(14154,1,10),(15239,1,11),(12689,1,12),(7080,2,2),(12699,2,3),(12622,2,4),(14575,2,5),(14670,2,6),(13338,2,7),(14542,2,8),(14672,2,9),(15953,2,10),(15312,2,11),(12636,2,12),(6884,3,3),(14965,3,4),(14500,3,5),(14463,3,6),(14219,3,7),(12829,3,8),(15457,3,9),(13870,3,10),(13761,3,11),(15585,3,12),(0xa81ba,3,16),(0x264316,3,35),(0x76138,3,36),(0xdeb5c,3,56),(7308,4,4),(14467,4,5),(14456,4,6),(14878,4,7),(13052,4,8),(15048,4,9),(14001,4,10),(13538,4,11),(15158,4,12),(6911,5,5),(13791,5,6),(14361,5,7),(14951,5,8),(13405,5,9),(13886,5,10),(14315,5,11),(13859,5,12),(6846,6,6),(14322,6,7),(14899,6,8),(13341,6,9),(13831,6,10),(14302,6,11),(13830,6,12),(7498,7,7),(13181,7,8),(15327,7,9),(13561,7,10),(13176,7,11),(15908,7,12),(11368,7,18),(0xaf70f,7,43),(0x2799e,7,55),(0x31f72,7,62),(6428,8,8),(15635,8,9),(14668,8,10),(13905,8,11),(14637,8,12),(6378,9,9),(13344,9,10),(13983,9,11),(14093,9,12),(6795,10,10),(14069,10,11),(13947,10,12),(7071,11,11),(13900,11,12),(0x1facb,11,51),(7277,12,12),(5551,16,55),(0x3765a,16,62),(16385,20,46),(0x46b96,24,34),(0x3189d,24,36),(81,24,40),(0x6e490,24,46),(71704,24,53),(11070,29,51),(24537,29,56),(0x116c15,32,36),(0xa1f1f,34,34),(46246,34,40),(0x2e57bc,34,50),(0x22988,34,55),(0x477fb8,34,56),(0x1b3e9c,34,57),(0xcf103,34,59),(0x2c5be,34,61),(0x1bdab2,35,47),(0x35a24,35,60),(0xab3b9,35,62),(10302,36,38),(47836,36,40),(0xc6e6a,36,46),(0x895bc,36,50),(0x9dd87,36,56),(0xf82b2,36,59),(0x25c035,36,61),(12206,39,56),(13693,39,62),(58921,40,47),(21775,40,51),(35130,40,56),(67757,40,62),(0x2f2b3,43,43),(0x1208b0,43,51),(0x193e48,43,56),(0x2af3c,43,58),(0x39fb9,43,59),(59455,46,49),(0x88278,46,50),(0x125793,46,54),(0x4e43f,46,60),(0x301f2,46,61),(0x1b17a,46,62),(0x953f9,47,47),(0x95a30,47,55),(0x47e51,47,61),(0xaea6e,49,56),(0x1ddfe9,50,53),(0x71dd2,50,56),(51369,51,53),(39637,51,57),(0x78b83,53,55),(0xa2dc0,53,62),(0x57f8b,54,54),(0x8b5ac,54,56),(0x1bf70,54,61),(0x80c1b,54,62),(0xa90a1,56,61),(0x10b2ec,59,61),(0x1189f4,59,62),(0xe31b5,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(899,![21,40,-26,-1,24,-3,-3,-21,-14,-7,-9,12,0]),(397,![32,-36,-38,29,30,-2,-2,40,-15,16,-18,-24,39]),(292,![23,15,11,-36,40,-12,-12,-40,-12,-13,-33,7,22]),(2545,![29,8,-40,-11,6,1,1,-2,3,8,21,23,-16]),(561,![30,-20,14,24,14,-19,-19,17,40,-40,-10,8,-20])]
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
theorem conclusion : AffineWireTree.Solves t17999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17999

namespace W113Vega13.C00.N18000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,95434,0x1100100121100,[.raw 2 0x17df75f 8 0x13c020133020704]⟩,⟨2,75914,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390138013106]⟩,⟨2,14941,0x110101000210,[.raw 2 0x35ddff7 27 0x136020f3b193914380f3705330a32052e021c0418041128032d17]⟩,⟨2,1250,0x1001010111021,[.raw 2 0x1f7757d 10 0x13a0222020306013602]⟩,⟨2,9404,0x1001010111201,[.raw 2 0x1f7757d 27 0xf3b193914380f3705330a32052e021c0418041128032d17013602]⟩,⟨2,0x2a97a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c8c6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13d02013c012d012b020308]⟩,⟨2,12220,0x11011020011,[.raw 2 0x3d75ff5 8 0x133020704013c02]⟩,⟨2,0x2676f,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x228a5,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224020306013002]⟩,⟨2,65852,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,4207,0x1100110101120,[.raw 2 0x17d775f 12 0x1390136012f022408013302]⟩,⟨2,0x18f34,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13d02013901360132020308]⟩,⟨2,28163,0x1110010201111,[.raw 2 0x15f7f55 14 0x13c012d012b022202030a013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18000.length) := [(483,0,0),(800,0,1),(1766,0,2),(2455,0,3),(741,0,4),(2935,0,5),(2520,0,6),(2670,0,7),(2367,0,8),(2027,0,9),(2728,0,10),(949,0,11),(1405,0,12),(228,1,1),(1664,1,2),(2309,1,3),(571,1,4),(3193,1,5),(2796,1,6),(2728,1,7),(2585,1,8),(2023,1,9),(2760,1,10),(615,1,11),(1141,1,12),(590,2,2),(2257,2,3),(1305,2,4),(2512,2,5),(2151,2,6),(2570,2,7),(1849,2,8),(2187,2,9),(2916,2,10),(1919,2,11),(1605,2,12),(674,3,3),(2662,3,4),(1632,3,5),(1810,3,6),(1433,3,7),(2669,3,8),(1486,3,9),(1151,3,10),(2320,3,11),(0xc582c,3,12),(0x30e0b9,3,35),(71784,3,40),(0x13eba4,3,47),(0x1a351e,3,53),(0x30f813,3,56),(0xb6faf,3,59),(0xfb24b,3,60),(183,4,4),(3157,4,5),(2706,4,6),(2891,4,7),(2055,4,8),(2359,4,9),(3311,4,10),(828,4,11),(1524,4,12),(417,5,5),(1282,5,6),(1274,5,7),(1377,5,8),(1891,5,9),(1085,5,10),(2966,5,11),(2821,5,12),(808,6,6),(1463,6,7),(1430,6,8),(2078,6,9),(1582,6,10),(2563,6,11),(2638,6,12),(738,7,7),(2433,7,8),(1387,7,9),(956,7,10),(2631,7,11),(1781,7,12),(10744,7,40),(0x7719e,7,43),(312,8,8),(2460,8,9),(2495,8,10),(2662,8,11),(3216,8,12),(861,9,9),(1355,9,10),(1886,9,11),(1644,9,12),(179,10,10),(2443,10,11),(2019,10,12),(418,11,11),(1258,11,12),(0x7c68a,11,51),(243,12,12),(0xaa166,12,57),(31353,15,46),(38926,16,50),(73400,16,55),(98394,16,57),(67542,20,56),(0x13f105,24,34),(0x36edb,24,36),(0x1cc67,24,46),(0x4d33d,24,53),(11813,24,56),(12000,24,57),(0x566f7,29,36),(18025,29,51),(0x19e13,29,56),(3154,31,34),(0x12ea58,32,36),(83448,34,40),(0x18c483,34,46),(0x1689ed,34,50),(0x1130c6,34,56),(30746,34,57),(44898,35,43),(0xa6338,35,47),(0x5fbc6,35,50),(0xdbe72,36,51),(0x4c165,36,54),(0x1a3cc6,36,56),(0x122eed,36,59),(14790,36,60),(24987,39,56),(2273,40,43),(35039,40,47),(944,40,51),(25669,40,56),(13093,40,57),(14866,40,58),(8471,40,61),(0x155aa3,43,51),(0x1b77b,43,59),(0x2d106,43,61),(0x2af55,46,53),(0xc337d,46,60),(0x49d78,46,61),(0x9f591,47,47),(0x24c45,47,50),(0xa15f1,47,56),(0x410bb,47,60),(0x185851,50,53),(0x28b13f,50,56),(0x4d2ff,50,57),(0x93951,51,57),(0x3dbff,53,55),(36124,53,58),(81468,53,61),(0x1b2e2,54,55),(0x396c2,56,61),(50266,57,60),(0x1eb0a,57,61),(0x5ce89,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(421,![30,36,17,-16,40,-32,-19,-24,-6,-8,-33,29,16]),(1811,![7,-3,24,27,-12,-11,-23,40,6,-17,-3,12,7]),(52974,![3,-3,-4,1,3,-2,3,1,4,-3,0,-1,-1]),(1662,![12,17,-40,-14,7,7,5,-12,-1,8,22,20,-21]),(36299,![2,1,1,-2,4,-2,-2,-2,0,-2,-1,2,1]),(566,![6,14,-5,23,-6,-11,-13,17,-40,16,21,15,35])]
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
theorem conclusion : AffineWireTree.Solves t18000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18000

namespace W113Vega13.C00.N18004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xeee37e6ee794c05f6164b0,0x111021000011,[.raw 2 0x357dff5 8 0x13e02013c022404]⟩,⟨2,0xf66bace15a83b570b3339c,0x111012000011,[.raw 2 0x3577ff5 17 0x13e02013c01380137013601350131020d]⟩,⟨2,0xf2469e01611159b2528f3a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013e02]⟩,⟨2,0x546bc5e03e34cb411a40ba,0x110201000110,[.raw 2 0x35fdfd7 38 0x13602643d048d3b03a93a7d3901fa37193201fa2e03291b28322404d822321d02e818089a1b]⟩,⟨2,0x2c8a5df724d207735f811a,0x110101000210,[.raw 2 0x35ddff7 29 0x136020a3d2d3c233919381e370a330f2e0221061c0a180412080e5a19]⟩,⟨2,0x831f8b6b797558bd4f1ac0,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,0x8c20f1a7841cc94d989efc,0x110101000211,[.raw 2 0x35ddff5 10 0x13e0137013606013c02]⟩,⟨2,0xb4c4a7d9313ba80bdcd654,0x111001020011,[.raw 2 0x357dff5 8 0x13002013c022404]⟩,⟨2,0x562489cb4842ae06d816b6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x8ab40a47cabfa42e5258b2,0x1001010111201,[.raw 2 0x1f7757d 29 0xa3d2d3c233919381e370a330f2e0221061c0a180412080e5a19013602]⟩,⟨2,0xa3d1417750c50124da3324,0x1100110121100,[.raw 2 0x17d775f 12 0x13c01390136022408013302]⟩,⟨2,0x5d21f7cfd31ed05e73d5f4,0x1010010001211,[.raw 2 0x1df7f75 10 0x13d0201340132012c06]⟩,⟨2,0xe1c3b268e61d0b64d5569a,0x1010010001121,[.raw 2 0x1df7f5d 12 0x13d02013a01360134022208]⟩,⟨2,0x96c0bc3ed08a75521328e0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x43c41332ce2da17fb9f568,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3c60413f6082c088ea0dc8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9c69d1fd5a9c0e8c24255e,0x1100110101120,[.raw 2 0x17d775f 12 0x1390136012f022408013302]⟩,⟨2,0x45cbad6aec1591a893a0f2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18004.length) := [(0x2262ddf14fe6ec720149a8,7,40),(0x29d564d120b3f3ba8e30570,13,35),(0x16beb9afac01598ce63cc4,13,57),(0xb8c1422ebeab25915e6454,13,59),(0x270afd8ca3b4f1add90e49c,13,61),(0x1b5e72908cab0953d9a420a,14,53),(0x15e8724399fb62621d19cbe,14,58),(0x56645d03a4042cd23c70a4,14,59),(0x24e2476c329998d51e0eca,14,62),(0x2bc93c8ef7786df6ce4f098,15,34),(0x8888991639adcf64be9b88,15,35),(0x106ba3c493c1c4408a3977e,15,61),(0x6501b8853f100490de98168,16,35),(0x1f8ae706d349636d98d67d6,16,44),(0x10a50220674a1e532ab3ba8,16,55),(0xa4ee1c09f4fdcee7b0d558,16,56),(0x50b4623e498821e08e6434,16,61),(0x4d94482051b85678366e07e,17,53),(0x541e68f3d87dec62c23c28,18,25),(0x78d14a5b6a9a1f869f38ba,18,47),(0x13d96ff07c45de80554236,18,51),(0x226186518de22d32b5e48be,18,58),(0x8c3a71e61bd99b60a444ac,19,51),(0x17e9f52d6ec1dfb947d96cc,20,44),(0x3a95c649b11174d30df90e,20,46),(0x37325fe27b6c588c700990,20,56),(0x7cb88819f24fbb6635d4484,23,34),(0x2af861a5f315d37e88dd2bc,24,24),(0x2e1d74cfe8d48e249cf3c4,24,32),(0x36d5950ed0b2d1a6e07a7c,24,40),(0x46a1417452a102f15c970e,24,46),(0x7e4dcf9de6a3db7e0b5cc,25,40),(0x388bbf311264870b35c65a,25,50),(0x3a621358c26b35aec209448,25,51),(0x79b8bd2a5afb20893394fa,25,57),(0x23cde531baafd4089e5d08c,26,35),(0x2dbb52ab7370f4178e51ff8,26,61),(0x48c23ee36b778d1a223f64,27,54),(0x15cc24c372a3142b4a391fc,28,36),(0x144352f707d7c14868fc650,28,53),(0x2c1489c5b481a51a60fb834,29,44),(0x193df8fa0734c7b97a70e82,29,53),(0x1355ce0719fe5ff1a6f7776,30,61),(0x13d8b36d358d7bbf2db3e38,31,61),(0xf4ad3e9a2c906dc4087b8,32,34),(0x27a7ee7495c0b5f9abd2274,32,36),(0x6a1aec56872f71976d4f19c,33,34),(0x292480bd4164c1046142d44,33,54),(0xcae71bc5b778ccb5353ce8,33,59),(0x206976bb7c8124c1274dd84,33,61),(0x5213b10611c9b48a92aa18,34,38),(0xd1886a512a3d5d6415772,34,40),(0x3171f3f9da6fee7cc2e854,35,38),(0x1a19ffa92b3682727de046,35,41),(0x220d800625b6310c583850,36,40),(0x1849e9944b3b3426c9e594,36,42),(0x54dbaf47876bd8e0812cb,38,54),(0x2f1b5d412c8f1f7450b15c,38,56),(0x578f943b4781daef8b6079,38,59),(0xe20e5a1793bf34a784fdf,39,46),(0x690fe355e00b581c6904ee,39,47),(0x1674762ed47ae3c3066316,39,54),(0x5908dc17c386985d67639a,39,56),(0x22fe7ddc05ac52ea44eb38,39,59),(0xca1618fca4395f30122e,40,40),(0x72d3265e32ba9b26bae5f9,40,56),(0x305f0f53a3d2ed24fc371,40,57),(0x8db105c6753385f83f4ec7,40,59),(0xe71476ffc923245147994,40,61),(0xc23ae4cd0685309c6514b,41,44),(0x25cfd19a58fc0358f934d3,41,51),(0xf0c4773ab71d6c4221a85,41,56),(0x44ac21e9c9f3d0a2af86b0,42,46),(0x2dbc9db8c5d033fe7ac8027,62,62)]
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
theorem conclusion : AffineWireTree.Solves t18004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18004

namespace W113Vega13.C00.N18005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xcad31de457e22853ca90bc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13e020130020704]⟩,⟨2,0xe01053068d2e2caa6493e4,0x1100100121100,[.raw 2 0x17df75f 12 0x13e01390136060133020704]⟩,⟨2,0x7d557b2a8ae8e5fb869d7c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13e0201340132012d06]⟩,⟨2,0x1a20c19403635335530e11e,0x1100100111200,[.raw 2 0x17df57f 14 0x13e013901360601380134013206]⟩,⟨2,0x390c3129d742b2a1bb01472,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13e0201390136012b06]⟩,⟨2,0x57138e26df1e84f5844102,0x2100100111100,[.raw 2 0x37df55f 10 0x13e0139013606012b02]⟩,⟨2,0x1c22435081cba93db5f40e,0x2111011000011,[.raw 2 0x3575ff5 10 0x1390136012b06013e02]⟩,⟨2,0x2198215434f2b97187bb31a,0x111011020011,[.raw 2 0x3575ff5 8 0x130020704013e02]⟩,⟨2,0x106d2886b66d7ced7a80dd8,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c022404013002]⟩,⟨2,0xe2597b1f66f2097068d798,0x111011000211,[.raw 2 0x3575ff5 10 0x1340132012d06013e02]⟩,⟨2,0xb6e76823d7600cbd8e4834,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390138013106]⟩,⟨2,0x2160833bb2337771a3b49bc,0x110201000110,[.raw 2 0x35fdfd7 34 0x1360201963e643d01c83b4b3a6439193701af2e04290b28281d0a19018218039019]⟩,⟨2,0xbc2310734d233849f3666e,0x110101000210,[.raw 2 0x35ddff7 29 0x136020a3d2d3c233919381e370a330f2e0221061c0a180412080e5a19]⟩,⟨2,0x176f819fb03b01f3ea24bf8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3507b724f912acdb88e512,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013e0134013206]⟩,⟨2,0x1738282505cae0df5e8d82,0x1001010111021,[.raw 2 0x1f7757d 12 0x1390133012f022408013602]⟩,⟨2,0x1c1210c6e9d8ab538363750,0x1001010111201,[.raw 2 0x1f7757d 29 0xa3d2d3c233919381e370a330f2e0221061c0a180412080e5a19013602]⟩,⟨2,0x5e10512c9f61952d48c3e4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c732a0c913175c58591fe8,0x111001020011,[.raw 2 0x357dff5 8 0x13002013c022404]⟩,⟨2,0x21631fbeb0f1734821eab00,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13d02013402]⟩,⟨2,0x113c7db76ae9a2235081028,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xa3c11d4d82fa362793036e,0x1010010001211,[.raw 2 0x1df7f75 10 0x13d0201340132012c06]⟩,⟨2,0x8352c64c39ace69ca0a972,0x1010010001121,[.raw 2 0x1df7f5d 12 0x13d02013a01360134022208]⟩,⟨2,0xb9f24c29bcd5be4af9a020,0x101102111000,[.raw 2 0x375f57f 23 0x13402143e053d193805350f2b14240a23080e020d2813]⟩,⟨2,0x10d3c64066edc1554c829a4,0x1100110101120,[.raw 2 0x17d775f 12 0x1390136012f022408013302]⟩,⟨2,0x15131651818025ef63cd69a,0x100102111100,[.raw 2 0x37df55f 10 0x13e0134012d06012b02]⟩,⟨2,0x20ece66aeac29459700040,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x12ebbb7d88a5bcb2aac9156,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13a0201360222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18005.length) := [(0x1fdbeadff3bf3de7d84c4d8,7,40),(0x269ba9f56d2aee76aec9790,13,13),(0xe11fd98efa085e2269363c,13,57),(0x230e4f42ebf794331a6ab84,14,47),(0x54488a936a698d2d8cfe9ea,14,61),(0x3c9d1ead2139a2ae6da1040,15,34),(0x24108103a1c3cb9f9f41ae,15,62),(0x1f7656fd989e8667f7a96d0,16,32),(0x3f5ca8e1e12f1edd157fccc,16,56),(0xb242aea6721a6d9399a80c2,17,53),(0x100dde68245ce2aedbaf56c,18,57),(0xb0de9ade4545f4493a75c86,20,46),(0x3ea8fee25040d282230b258,22,53),(0x1fea3b3a40a74b8be88bdd6,22,56),(0x73c3ebc397970971d5e2a98,23,34),(0x496034f18b53b666d4efd58,24,24),(0x13c106342ab3d0ed2fd8f2e,24,40),(0xefe661c56bf7942d1c2c396,24,44),(0x4f1060e52b61871bd3489b0,24,46),(0x174b8825f22f30c2b47834,25,40),(0x7d4d4d4ac32436e804fc428,25,48),(0x76391d2cc95228f4f9be9a2,25,51),(0x12f153873acd2976c9aa0,25,57),(0x1d7d4a3d01abcff2ff7076,25,61),(0x423ddf31e3ff8187fe0ed22,26,57),(0x8d1f60c1ad63cc40011b5a6,26,61),(0x40cd4eade837d60db695c8a,27,54),(0xed110926eaeab0eb57001c,29,29),(0x1f7044fb815aba946137404,29,52),(0x4356fe4b4dadd6065a8b720,29,56),(0x1b64873fe48b0f9ae67e94,30,34),(0xce2d417bf904a5ca4746d2,30,50),(0x48a681be252a22203514cf8,30,59),(0x54adc36a865665213b0ba8,30,61),(0x86e336fa7a667a2e1832978,31,34),(0x77eae09a713fe0332efb998,31,59),(0x151b30fb424bbb182d3dfc1c,33,34),(0x660ba8236aef53e8dd08776,33,59),(0x13d473e16ab30cdc30457bc,34,38),(0x11678687d632ab394720c04,34,40),(0x8747b275d72dd6052b6a42,34,41),(0x1084a8d7da628c58877b570,35,39),(0x1b7c93a7697ed6665b534be,35,41),(0x1cd907d1b0f7da4506cbaf,38,46),(0x9c2dd68c70a128b9acaf0,38,53),(0x9f3ebef9f9f0c6256bff77,38,54),(0x2961a1726d2895612211470,38,59),(0x8a4b60fbd133dfbb022ac9,39,47),(0x7d78d207cd95c2a51c5345,39,51),(0x778486335f9d269080bee8,39,54),(0xa67004ffca3b9ec7ed845b,39,56),(0x17ce378e9c4454aea72a508,39,60),(0x37bc120a989835de95bd9,40,40),(0x141c8a9155122a5023f43ed,40,51),(0x15afbf6aa526dd1772d481,40,52),(0x1283dbdd76cbdebc11ceb0b,40,56),(0x78ff1274e6f40433bf92e6,40,57),(0x157a0596ecd1af16cb424d9,41,59),(0x93a1f81a5191914b575717,42,46),(0x8bdbb84d6c97950c41a27c,42,56),(0x2b559d199dcac94ea7335e,42,60),(0x44bcbcf7b01b543376bc1bd,44,62),(0x3890e98e62d968097528221,45,61),(0x7d710cfd3a7234a5557cda1,57,61)]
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
theorem conclusion : AffineWireTree.Solves t18005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18005

namespace W113Vega13.C00.N18007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9551131d97d3ce2d49816,0x11021000011,[.raw 2 0x3d7dff5 12 0x13e02013c01390136022408]⟩,⟨2,0x40f1f4be7230b59d00094,0x11012000011,[.raw 2 0x3d77ff5 21 0x13e020538053705360f35052d021a0611020f1911]⟩,⟨2,0x131f2d1399268cdfe048,0x1100120111100,[.raw 2 0x17df55f 12 0x13c01390136022408013e02]⟩,⟨2,0x24d570c91f09be4c748a2,0x111001020011,[.raw 2 0x357dff5 8 0x13002013c022404]⟩,⟨2,0x2d014d7b0b9141b1ce28,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,0xdd1944cca9bd28ceeb14,0x110102000110,[.raw 2 0x35dffd7 25 0x136020f3e233c05391e3805370a3501280a190c1232034115]⟩,⟨2,0x3958e6cc09764d0351354,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,0x2e3a091a3e0589fcd45ee,0x1001010111201,[.raw 2 0x1f7757d 27 0x53e193c0f39053814370533052e021f021c0218040e2817013602]⟩,⟨2,0x1277872207ebba85b00de,0x1001210111001,[.raw 2 0x1f7757d 36 0x643e01e13b7d3a7d390196371932322e03290728322401c8220a1d01a01803c21b013602]⟩,⟨2,0x8322ca23c787f92b3a9c4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c022404013e0139013606]⟩,⟨2,0x3bfab3ad9da76deb67a2a,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c022404013002]⟩,⟨2,0x75d9a1be3764da26cc1c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x888d0a895a6bc0497756a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x19ba7219248d1ad9632d0,0x1001010111200,[.raw 2 0x1f7757f 17 0x13c02013d013b013701360132012d020d]⟩,⟨2,0x35aa6cf32ceb19389752,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x325b1b868062d21e0d198,0x101101210000,[.raw 2 0x375ddff 12 0x13d02013202240223020308]⟩,⟨2,0x1d8db6a6b42ef847f1d8c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x476b67ee14565d876d71a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1bbcdccfe3d70f171eac2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xc0377e9ae209ae8c1350,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18007.length) := [(0x1157cdbc869126f74ca08,13,34),(0x5f3c69ab3c200230530f4,13,35),(0x426965f511feca0b1ebc6,13,48),(0x6f1cd6be41bff69776bb4,13,55),(0x83123e3a74d7017baaec0,13,57),(0x2821a8c1f8d8b13f3a6ee,13,59),(0x1263861994dc2ffd21350,14,14),(0xd04913b996874dd88d9c0,14,35),(0x9b4d3cc0bc923a106066a,14,47),(0x25ba8ce49fe041faf63a2,14,50),(0x46be452c52891121d251c,14,59),(0x13cd018518656b19a52e8,15,15),(0x166b37262820721613e480,15,34),(0x254db62d3ea17bd9228bf8,15,36),(0xa5adbdf1ca86f5a293390,15,55),(0x111c2df0175c469ffa2d6,15,57),(0x57d74b0fb4bff8aacdb62,17,47),(0xbbd1fd9d89f5b42af3e80,17,53),(0x669a7c34bb1eb36cc72c6,18,53),(0x37d37fa98ff2ac8dbd402,19,53),(0x55b7442555bf52016f7fa,21,59),(0x2bb6b3b4741802212d7374,22,35),(0xbb9a3b66e953c528f343a,22,53),(0x75b59d8dd7e3681e1d1d0,22,56),(0x2b63b4da4b410cb7c6d4,22,57),(0x9981c9111252def5e904,24,24),(0x980b4aea59cd45cf0c6f6,24,46),(0xe8bb3f295e24d36207b8c,24,55),(0xf3fe314d0e355a48f4748,25,34),(0x32aa8453ebcdc91106178,25,50),(0xf3cc85e6a03e50bbffc36,25,51),(0xce1744634076cdd2cbfc2,25,59),(0x7e98698792e98dd139cc2,26,55),(0x77d7209b23179dae6587e,26,57),(0x290d7ff1ead25868d3e48,26,59),(0x310843c72b9fc08c43592,29,44),(0x9fcdf6cc66f42e70914ee,29,51),(0x1349d7884c664925b5ccae,29,55),(0x1a5f1d901d5e108db3426,29,56),(0x7d956d6fefbb6633ea8d2,30,59),(0xc60808db2e43995afc414,31,34),(0x669fe1c631bbc8c79742e,31,54),(0x2f924d81451c3c39062450,32,36),(0x22f6d488bd491bb7cdad20,33,34),(0x13344fbdbf4fc4a45f6de8,33,59),(0x2e35c3c8c69c54cadc5b0,35,39),(0x9c1ae17f7349341de372,36,38),(0x18077b72a3c4c02b06b98,36,40),(0x58be8df88a363f3f134b,38,46),(0x16de52bbe6845153ff4dc,38,59),(0x4ba0d14325467ff8b81d,39,46),(0x2818ef061160998fe369,39,47),(0x235cd84d98aaef21082c,39,56),(0xfbe7e4fa9aee5807627,39,59),(0xd4743499cd276ad44fbc,40,56),(0xb1129729c288df9a1087,40,58),(0x565b2cd5b0f47054be82,40,62),(0x5202c67f79ecf462ae0d,41,55),(0x11946d9c6564985925bf,42,54),(0x3cbd0bef6f291443108,42,56),(0x30635c90702340d5d10199,45,50),(0xa41912d54902f50905c3b,46,46),(0x7f7c6db0766dcdc9f9d1d,47,47),(0x2a1ad8fbc1927d7735ad42,48,53),(0x951eabbf6ae5b56542295,48,58),(0x4f4e80912e0644e15f938,50,56),(0x4955f38a747d4002d5d26f,51,53),(0x156f51ee6a0b075f8a3680,51,55),(0x14b61fdf3677bc3e4e78df,54,54),(0x11f2629d4113756bfc29b9,57,57),(0x1b713b4fabbd59a0d410be,61,61),(0x2a2d603e1b403c7e0a5e90,62,62)]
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
theorem conclusion : AffineWireTree.Solves t18007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18007

namespace W113Vega13.C00.N18008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc189d6c2a26f54531b4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013e02]⟩,⟨2,0xbb6faa43d1d8218e7776,0x2100100111100,[.raw 2 0x37df55f 6 0x13e02012b02]⟩,⟨2,0x93b3e11787bcbde8af3e,0x1100100121100,[.raw 2 0x17df75f 8 0x13e020133020704]⟩,⟨2,0x5e4216d2d9f89a6ab426,0x11011020011,[.raw 2 0x3d75ff5 8 0x133020704013e02]⟩,⟨2,0x98e5e2a51d862ff26eae,0x110201000110,[.raw 2 0x35fdfd7 35 0x1360201af3b018c3a2d3946370a332332462e0928462401d2220a1d061a701802d41b]⟩,⟨2,0x3fd4ffbe466bd4779c86,0x110101000210,[.raw 2 0x35ddff7 29 0x13602193c0f390a380f3705330532052e021f021c02180212020e2819]⟩,⟨2,0xad46ee5d3fa65c261ed6,0x11011000211,[.raw 2 0x3d75ff5 10 0x1380134013206013e02]⟩,⟨2,0x3f91e1df8ec84cf61fe8,0x1001010111021,[.raw 2 0x1f7757d 12 0x1390133012f022408013602]⟩,⟨2,0x2a85f5acaf232ba27148,0x1001010111201,[.raw 2 0x1f7757d 29 0x193c0f390a380f3705330532052e021f021c02180212020e2819013602]⟩,⟨2,0x138c2f5d6c02d2ce9e64,0x110101000211,[.raw 2 0x35ddff5 17 0x13d013b013701360132012d020d013c02]⟩,⟨2,0x5c9bbb552aa2417390d0,0x111001020011,[.raw 2 0x357dff5 8 0x13002013c022404]⟩,⟨2,0xc6d203b03eb2a08ca49c,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c022404013002]⟩,⟨2,0x47ccabeb79645f446af4,0x1001010111200,[.raw 2 0x1f7757f 17 0x13c02013d013b013701360132012d020d]⟩,⟨2,0x818b433072cc3c35c52c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf13f0d2b838f2b85c436,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2bacc2da62695f5cfee6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x31c5df396fa11b6ca972,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x7154ef38ef5b23adc7c,0x1100110101120,[.raw 2 0x17d775f 12 0x1390136012f022408013302]⟩,⟨2,0x6dbeb139af16434cf178,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xe588792d3c39f5dcdb2,0x1012010001111,[.raw 2 0x1df7f55 8 0x132020304013d02]⟩,⟨2,0x14de0f25546c9f5a6588,0x1010010201111,[.raw 2 0x1df7f55 12 0x13202240223020308013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18008.length) := [(0x1766ea3c7fd7fa5a1de1a,13,57),(0x2fd735dc02433fa621748,13,59),(0x4eae6f1da22baf1d1166,14,47),(0x1aab26ac06180ee92cc0,14,58),(0x347c508d2138dfeeaf120,15,34),(0x3b2ee5ecfb991c3fb359c,16,56),(0x1710849ec430ab6d3194a,16,57),(0x3824f041f7e4f83352b6,17,53),(0x1c7119c66ff212408d672,18,47),(0xadf3e2d1d1ff9a728482,18,53),(0xeececdc0932d6a2fafe,20,46),(0x91f23d02e52baea86a50,20,56),(0x2a3c4fcb9fca21ec98964,22,35),(0x9f13de228574167f0918,22,47),(0x2acad589130536662c91c,22,56),(0x3bc1dc84505964360e84,24,40),(0x27fde51124bfad4026b72,24,46),(0x1229cc8616fe7786cf7f0,24,57),(0x183d8ef0f146f591170ea,24,61),(0x1109cf4fa44a02f461822,24,62),(0x2408ee0c8bd5152579384,25,35),(0x12681a91e5e172dd61d44,25,50),(0x4f72e9293c1bbd9a0ebd0,25,51),(0x1c93e369c121d57496044,25,59),(0x10f9413ccaa022b95a0a4,26,59),(0xe2e0020bd9058000f480,27,46),(0x7c07fdb52bd9ddfc2406,27,59),(0x22f10eb3543714e86b1e4,28,36),(0x504a9ce7ea12ea4c4cc4,28,46),(0x2e5b155a5fcc74e36f95a,28,59),(0x4aadf1f8884ff6bf2398,29,36),(0x23958d097e9d986e1fe10,29,59),(0x1004be8f1173bd56d6aa6,29,61),(0x1418e3f809627401269b4,30,34),(0x119ef5c78e50754b11668,30,59),(0x4ae16954c5cd27f38f50,31,50),(0x1a8a0c82d85b21102a4ac,32,34),(0x2a696244c4df793837060,32,36),(0x2636cdce8a5f4b467a412,32,59),(0x1cccb7476481d9ca04340,33,34),(0xa3a6a3d4f1ebeba0a32,33,59),(0x2e8f7d5f93c44b53fadc,34,40),(0x5502918a213ca2f9979b0,35,43),(0x89842e0d043bd2dbb0cde,35,49),(0x1abae05fed634506b9620,35,51),(0x40d45c374b413bb2367a,36,38),(0x28920ab5640c2cb4994e,36,40),(0x3f84b3c54a7033aa8504,36,48),(0x26f0c64e5d7a13de4817,38,59),(0x4f563b23fd80cee8c82a,39,47),(0xe04cd467d340f936f93,39,56),(0x20c1f4ae8e6383afd49,40,40),(0xa3b1170dd6b7457658c,40,43),(0x1d32daee53285bf7c18d,40,46),(0x53dc69a045cec44e953e,40,51),(0x658fb45d949ec6e3ea41,40,56),(0x61551a9ae3ab7fa363,40,57),(0x171c572a8528b608910c,40,58),(0x7c917fc58ffe139b440,41,51),(0x309bdaba32772286e6c,41,57),(0x1b86f51c2c4f3feae465,42,56),(0x1ed07cf1bcbbef9c18fee,43,43),(0x1544372a2b124269e9dd8,45,50),(0xe4de06ce4f0ac3c271a2,46,46),(0x103081a49e93a1a2f8fc0,51,59),(0xb28b5071b3a2722af20b,54,54),(0x40ce6ec9878b56ed35a4,55,57),(0x3db259493eca5969bbf2c,57,57),(0x20122d45d4f35f9f623b,57,58),(0x39b49cf62dcfe5e934c67,61,61),(0x1ad1767fc31ad6ea0a2fe,62,62)]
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
theorem conclusion : AffineWireTree.Solves t18008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18008

namespace W113Vega13.C00.N18011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x37fbda4f25a03c2350,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd671e499fb8d248e2,0x110102000011,[.raw 2 0x35dfff5 27 0x13c02053e283d1e39323805352d2f022610200818061704114b17]⟩,⟨2,0x18d2d98782a195356,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x6dbb49418071841a2,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0x3a03ee5047429a820,0x1001010111120,[.raw 2 0x1f7755f 23 0x53e053d05330a2f0220021a02180210020f0f13013c02]⟩,⟨2,0xdd3b36ea19a0d7b60,0x110101010021,[.raw 2 0x35dddfd 29 0x143e0f3d373c05351e33052c282414220a21081d0419120f6419012f02]⟩,⟨2,0x11e4d696d774a7bd54,0x110201001011,[.raw 2 0x35fdf75 19 0x13b02053c05320a2c052b0a220818020d0f0f]⟩,⟨2,0xd5f9d43371d6f7128,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4cd74e34eefb0411d6,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13d02013602220207020308]⟩,⟨2,0x3d0d30018c596f4da,0x110101210001,[.raw 2 0x35dddfd 37 0x4bf3c4b3802de3703f43302932d04bf2c0829252801962306d22250203c0f09fb19012f02]⟩,⟨2,0x343fd60fcc72f55bd4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1cd66816d7da9d098,0x1001010201110,[.raw 2 0x1f77f57 37 0x12f0204bf3c4b3802de3703f43302932d04bf2c0829252801962306d22250203c0f09fb19]⟩,⟨2,0x3d829c36cd12e0dcc,0x1001010101120,[.raw 2 0x1f7775f 29 0x12f02143e0f3d373c05351e33052c282414220a21081d0419120f6419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18011.length) := [(0x12f4b64492586cefac,7,40),(0x1950f96b4834071a5c,13,56),(0x1d9668fab8f9effb68,13,57),(0x63b374e5136c93b2d2,13,60),(0x1db854242549966ec0,14,15),(0x582c32346ec21a662c,14,62),(0x89b75277804530810,15,18),(0x8a85af9f6f2053365a,15,50),(0x42ec5c6124de0473e8,15,56),(0x12df4c03300b3a7420,15,57),(0x3b67302c9c9bca30,15,61),(0x3ff3dddd7f30752e4a,16,46),(0x8b15a6c520cc450660,16,50),(0x9f5df0859340a7052,16,59),(0x7fd4d69ecf20a5a3c,16,60),(0xfb6d8f4bae37bc0fa,16,61),(0xd5ecf37a95879dfa,17,61),(0x1129600953dc9f0b5f4,18,34),(0x828cda73656c117b3a,18,62),(0x534ee485ec04a6b7c2,20,57),(0x48d921bacb82385602,20,60),(0x76513c074b07644e18,22,56),(0x5accf52c79911cf10c,22,57),(0x3df7ebdb138c780ea0,24,35),(0x9bbf1e78280155068,24,38),(0x2eeaf17284f922ffe,24,40),(0x50d8a50466db894b16,24,43),(0x6bcd05d25db218ddfc,24,61),(0x31e40ea12e5694dc62,26,61),(0x1cd26e16da1b37b680,27,56),(0x590c1852f92b7cb10,29,53),(0x3b413f18c5b40b741e,29,56),(0xb202b8b7d33b4b85aa,29,61),(0x27210e98b5a481452c,30,46),(0x1a460f34794efca5c4,30,59),(0x4a6e7d5d63bdcd244,30,60),(0x4b00781df5aeb4cb7c,31,60),(0x18c9918ad49e966c40,32,32),(0x25505c353fb6cbde94,32,59),(0x14e4bcc6db4eac9e86,33,57),(0xa573b1b60407a6dd8,33,60),(0x20ab22b9d5e79e9912,33,61),(0x21cdc24a0a1d63f97a,34,40),(0x4133e2751e08d4d3aa,35,46),(0x24d43470fa78be409,38,56),(0x60724359f750532c,38,57),(0x10bf7fbbf33a3da6a1,38,60),(0x876fcc23eb8fe18c2,38,62),(0x6e2c7a2da82d56bc2,39,46),(0x9f74135610709d0c8,39,47),(0x4bfbdf46d1efa0df0,39,59),(0x59b7f5256b7a57870,39,60),(0x2e224c1175e2e4529,40,51),(0x695a7a162fbb705f0,40,56),(0xa8723c0e0af9b4a2d,40,59),(0x16873e3c72e2929ec,40,60),(0xb0d9948adf1cc660b,40,62),(0xb9d699df81a1923cf4,44,51),(0x120ab050080f00a3b4,46,47),(0x66866fc5f216b71747,46,51),(0xd3c409a8c9a4b1908c,46,54),(0x63ba6cac62ef4f37a9,46,56),(0x6117cd886dafdb34c2,46,62),(0x2736fa313bfda88d98,47,47),(0x8ab61d53cdae31645,48,55),(0x2de28d8cd424a13c31,48,56),(0x476c32949d7fc282eb,50,50),(0xaba77960f8eab129a0,50,56),(0x2dc68e5132c3208c2,50,57),(0x3385a84ece0e91dc46,50,58),(0x79f08726a92ae1f762,50,61),(0x3df722dd6594cd9fea,51,53),(0x1f04f00b8a70dfaf597,51,56),(0x435001167a342deb79,51,57),(0x2ccfd5daf7910ed987,52,52),(0x9dd4e45d9595381aa,54,55),(0x189c243f74a1469fcbc,57,61),(0x352060009d5444ca94,59,59),(0x7cc18d9c4409d0cdfb,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18011

namespace W113Vega13.C00.N18012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x178b5dfdd2dfaa5cf28d4,0x2001001010011,[.raw 2 0x3f7ddf5 12 0x13d02013e01390136020708]⟩,⟨2,0xe86c4f52ffe8c6ad5010,0x2101001010011,[.raw 2 0x377ddf5 12 0x13d0139013606013e020704]⟩,⟨2,0xc13eebd220a714f185e8,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13d02013602220207020308]⟩,⟨2,0x126387dad644ae3b168c8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x194d611e59d64f19588a8,0x1020110101100,[.raw 2 0x1fd775f 8 0x13e020704013002]⟩,⟨2,0x24583d4270772511b46f8,0x1001200111100,[.raw 2 0x1f7f55f 25 0xf3e0a3d0a390a3605340530052e022108181413013c020704]⟩,⟨2,0x69f52ac271fcb0f65e30,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0xf1066cdeec5965f5c,0x1001210111001,[.raw 2 0x1f7757d 29 0xa3d193c0f3b0a39053305320a2e02281e240a220c1a16183c19013602]⟩,⟨2,0x32d892735d22cf05ce12,0x1001010111201,[.raw 2 0x1f7757d 29 0x53e0a3d283919380a3705330f320a2e06200a18041114033219013602]⟩,⟨2,0xdcb4487ec14f457d46b0,0x110201000110,[.raw 2 0x35fdfd7 29 0x136020a3d193c0f3b0a39053305320a2e02281e240a220c1a16183c19]⟩,⟨2,0x5d1ee5631c199f272b50,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013a022204]⟩,⟨2,0x15946c118542363772f54,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0x52a4216a8a7ba4153c54,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xedb91e97a045a3129a1c,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020f3e0a3d0a390a3605340530052e022108181413]⟩,⟨2,0x625e7973f890dffc7e04,0x10011000211,[.raw 2 0x3df5ff5 23 0x138020f3e0a3d1e391e3605340530052e022108181413]⟩,⟨2,0x4b717906554237bee96,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x590c5869534a5cbc5e8c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x4c6707b1b96726116f62,0x110101210001,[.raw 2 0x35dddfd 37 0x4bf3c4b3802de3703f43302932d04bf2c0829252801962306d22250203c0f09fb19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18012.length) := [(0x4fa3048125c4373b6534,4,40),(0xe76a892e44fec13d2f34,7,40),(0x1038333b75cc22e28ddbc,11,14),(0x996c09ea2f7d45b31b18,13,56),(0x3057c82df9af2a8e725e4,13,61),(0x1316cf5568b2792fec7cc,14,15),(0x19c6c5e304de9571f21c,14,16),(0x2367a437ca2364abe7748,14,34),(0x95898360641db9985f1a,14,47),(0x2a7af17c739b88ba24c88,14,57),(0x139aaf66cc9aba89d0736,15,46),(0x812ebe04a55419682c68a,15,57),(0x502908051b2ced891ac76,15,62),(0x2f401cc18faaa6b8256f2,16,46),(0x140e910d3e701298d4732,16,47),(0xaf51dbb557924d4bb846,16,56),(0x1952f55d5c45d0b81defe,16,59),(0x58b60a2bc1813f2fecacc,16,62),(0x1239e5af1011a964a5888,17,34),(0x31e6f5c0566b925ee53e,17,57),(0x4ca0b96ad53681946c880,17,61),(0x24e492cdd8f5d35b250,18,61),(0x5fa1552890ee222793b6,20,46),(0x68af7c2610ff59317f08,21,57),(0x10ebcafb822b95ed2f4f6,22,56),(0x41af5a34f24e005addf98,22,61),(0x3be812669c97f9eac0084,23,35),(0x21a457231aff3de75f9b8,23,57),(0x7d999853f9f8e2a996c8,24,34),(0x6a82d08ddc343d38530,24,38),(0xf1b8298e299b9f62ac0,24,40),(0x7856642181c0152cb798,24,46),(0x2932703544f299e8a627e,24,51),(0x1be153078ba4747d324,24,52),(0x569f1cd551cb412ebfe72,24,62),(0x3fe68d3fadd6d029885d8,25,35),(0x3a412628dca5de75e754,25,57),(0x1f51942d2583ec0d4eaaa,26,56),(0x4542f6e8334bc06206712,26,57),(0x3a7a80ac66842cf7eaf42,26,62),(0x36fffa6e836c2a8d0ccf0,31,35),(0x23a70307cfa882ee8618c,31,56),(0xd3a731f65dca13dadca0,31,57),(0x2410a2c43194aec060c2c,31,59),(0x304d18f908e685a371e38,31,60),(0x40d23b4046bb1b44589e0,32,60),(0xb14fc86816fd44cb3998,33,57),(0x22199d47eba6d6fac5d44,33,60),(0xfadb2d81ee1ce4d91b04,34,38),(0x42f7cf37bddf19757dc4,34,40),(0xe3818640e8e1876c8a4e,36,40),(0xa087d622eaff8b6ceed,38,57),(0x25e5ae54537df7528df8,38,60),(0x568354b95223aea319b4,39,47),(0x40cd0441d1b691e5e8f,39,60),(0x1912e4daec58ebc4a59c,39,61),(0x11cece741057bbce011c0,40,51),(0x82858308f013d9b9f02a,41,46),(0xe29592e6df95df2ac28,42,47),(0x4ba1fe722af063425ef96,44,51),(0x1866021843144c6c962c8,44,52),(0x9cc82229b8de0428f108,44,62),(0x86bb5eb0a3c9b39ab2d33,45,59),(0x2544fee28797a1f4a3358,46,46),(0x9f3521140ed97bcbbc5,46,62),(0x523bd9e8dce13057d0d4,48,53),(0x308ea6d4cb9cf37e61971,51,56),(0x39cfa641e976dfe364455,52,52),(0x1c15237ead40b54397da1,52,53),(0x292b1cd38500f4618662b,53,57),(0x275d505e1963602276e3,55,57),(0x66d20da9dcce8dfbf5ef4,56,56),(0xfee7b60ed8148de667f4,58,62),(0x21c793c58eae0710bf9af,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18012

namespace W113Vega13.C00.N18015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x28847407112c25aff436,0x11012000011,[.raw 2 0x3d77ff5 21 0x13f020538053705360f35052d021a0611020f1911]⟩,⟨2,0x372e11497ffca3f99c0c,0x11011000012,[.raw 2 0x3d75ff7 10 0x13f0201390137013606]⟩,⟨2,0x394ca486dda9b552c38,0x110201000110,[.raw 2 0x35fdfd7 25 0x136020a3f053e373c0a39053702280a240a22121a1a184115]⟩,⟨2,0x27e158b7a9f77212154,0x1100100111102,[.raw 2 0x17df55f 10 0x1390137013606013f02]⟩,⟨2,0x1d7bb38141ea605ec55e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x2d2aaff054f483daaca6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xed9a659ac71065be55a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013e013d012c06]⟩,⟨2,0x1d79e8da99c9cd57ecce,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x9a82757ae272cff6f72,0x1001012111100,[.raw 2 0x1f7755f 30 0x553e37397838412f1e2c062628230e200e191a1804170e1101c319013c02]⟩,⟨2,0x5930db80c1514e8e7d4,0x120110101100,[.raw 2 0x37d775f 8 0x13d020133020c04]⟩,⟨2,0x1453ce657946b080ceec,0x110120101100,[.raw 2 0x35df75f 6 0x13d02013a02]⟩,⟨2,0x124c15853ed4e2e51564,0x21001010011,[.raw 2 0x3f7ddf5 8 0x13302013d020c04]⟩,⟨2,0x490cbabe306e109754a,0x100102111100,[.raw 2 0x37df55f 10 0x13e013d012c06012b02]⟩,⟨2,0x1e63456cd65d955c47a0,0x110102000011,[.raw 2 0x35dfff5 30 0x13c02553e37397838412f1e2c062628230e200e191a1804170e1101c319]⟩,⟨2,0x2f9735063682c7bd55c8,0x10012000111,[.raw 2 0x3df7fd5 8 0x138020134020c04]⟩,⟨2,0x2bfca86a4804945a7b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x11a5731eb5795dd9ad8,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a022204013e013d013606]⟩,⟨2,0x18e37ebe88e70bce7e40,0x110101210001,[.raw 2 0x35dddfd 38 0x4bf3c02de3802de3701e13302933004bf2c0829252801962306d22250203c0f09fb19012f02]⟩,⟨2,0x9e031abddb2f0ae7ef0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x10c1dff9ebe6713b3d92,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013e013d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18015.length) := [(0x5c827fc4ac2f7a22d6ce,13,55),(0x696b08588354a0328766,13,57),(0x218cf104e3cc18313dac,14,54),(0x64a33658bd7b68740b8,15,32),(0x4d7c5c5820995f1dfaa0,15,45),(0x8affa541c736671774c0,15,55),(0x10e0ae1f582389328a0c,15,56),(0x6595ce5bb21dd9718b52,15,59),(0x816605953405d2fca9c,15,61),(0x53693a920a5cc7df7ab6,16,50),(0x11e5ad8983d1b8f2968a,16,55),(0x16cb7ddeb5464657047e,16,59),(0x3efdb864335e7ef677d2,16,61),(0xf8f2972c516d00792ac,17,34),(0x229c424a430f54d57888,17,44),(0x967e311a7bc477bf23f0,17,53),(0x464a939fa99d07ff5296,17,54),(0x49be894a639e283d1688,17,62),(0x14a677a2716176943e938,18,34),(0x76a46428c833310c32a6,18,62),(0x43dc0135a9c3ca6fbb32,19,62),(0x1ed0881c019973864d3a,20,57),(0x5f4525ba49799494f54e,22,53),(0xd269c145267011e3b8fa,22,56),(0x15f8ad872b3202ccd13c,22,57),(0xf4feb0578d37ecba04c,23,34),(0x1c3887082ff8200e0d34,24,24),(0x1078a9d4b59eed6070e,24,38),(0xe565744ca45abb4fd3d4,26,35),(0x3685983762c2f582a5e0,26,57),(0x4e35471734560f88f128,27,57),(0x4bb4ed3d53cebed8f58e,29,44),(0x26c91c1ab658bfd737c4,31,35),(0x36fc38948a62ccc981b4,31,48),(0x32fd2e4ede2f337335aa,31,50),(0x315855e4469668dc8a30,31,51),(0x5082fd144df9436f314,31,57),(0x10b2ae560411ec84f57a,31,60),(0x329fc95788478df8aa48,32,53),(0x394f2c32d3f6a1c4bb5e,32,55),(0x4a6f2667b627b71d605a,32,56),(0x40d3cdf4e058aab3fee2,32,62),(0x191674a63aba10e71da6,33,45),(0x22e5417b7af4594f72f6,33,56),(0x5261876308ae12ac4236,33,60),(0x3138211c5213a1a8cd0e,33,62),(0x12babfad0be05e3e9f52,34,38),(0x6f3b5e72577675ea42a,34,39),(0x1073a9a3d83580d5e95e0,35,55),(0xf55a9d3471e72ceb8ae,36,38),(0x20412515bb0e53df7a2,36,40),(0x3433b94ffb8b028fa8f,38,44),(0x62716c9d9f55df20bbe,38,57),(0xb7c9f8ce788b9433450,38,60),(0x6440e34fe261233a48b,39,60),(0x71645c68955482d3c2d,40,51),(0x1053d3f887e2121afb6,40,56),(0x6c6e21d96d71b4a3a42,40,57),(0x6ec8dd00136a3267853,40,58),(0xa3d1903ce885101e2f6,40,60),(0x6796888dcefb75f30cc,41,60),(0x8fc89b38cfacb7e4b82,42,54),(0x4979ab5207ef78f1fb5,44,50),(0x1157e78bc38ed8c6f5799,44,51),(0x55b347ced12098fce5e1,45,50),(0x33f239ace1394687a263,46,46),(0x1343b02111efeee2c5bd4,47,47),(0x1722b850aacd0cd12f32b,50,58),(0xd7787ba78b688271333a,51,53),(0x25a5cbe2294b60c390d,51,56),(0x1befeba9d886fcb72f9c2,51,58),(0x38ec1ba3dbb4e088c638,62,62)]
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
theorem conclusion : AffineWireTree.Solves t18015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18015

namespace W113Vega13.C00.N18016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x5eead4d124c1858541448,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013f02]⟩,⟨2,0x27a5d92cec7e32faa223e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13f02012b02]⟩,⟨2,0x13714809a9eea369ebe256,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013f013d013306]⟩,⟨2,0x68bbff4e9dd769678c59c,0x1100100121100,[.raw 2 0x17df75f 8 0x13f020133020704]⟩,⟨2,0x2f507570de281a30a774,0x1100100111200,[.raw 2 0x17df57f 10 0x13f0201380134013206]⟩,⟨2,0xe48f9a06aa031013ca798,0x11011020011,[.raw 2 0x3d75ff5 8 0x133020704013f02]⟩,⟨2,0x515c9ef94c869cdbbc606,0x120100111100,[.raw 2 0x37df55f 10 0x13f013d013306012b02]⟩,⟨2,0xba2dbde919a06ff935e82,0x11011000211,[.raw 2 0x3d75ff5 10 0x1380134013206013f02]⟩,⟨2,0xf3de032130034ee9b7fae,0x110201000110,[.raw 2 0x35fdfd7 29 0x136020a3e233c053b0a39053305320a2e02281e240a220c1a16183c19]⟩,⟨2,0x16d01e4607d4523d8fa5a,0x110101001120,[.raw 2 0x35ddf5f 12 0x13e013d013606013a022204]⟩,⟨2,0x1455ab5df299bca90e21d4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xc3d319dc318d607ce80b6,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a02013f013d013306]⟩,⟨2,0x5e0248e1b9134dcaa2fe8,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x213f025ada0a2f22e22c8,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xed8de873ce9ba624369ea,0x120110101100,[.raw 2 0x37d775f 8 0x13d020133020c04]⟩,⟨2,0x12ef5ea5fcab88a8744f02,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0xfbb01b93c87bfe580d6a,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x133020c04013d02]⟩,⟨2,0x9fa2c6472cf027e2cee56,0x110101000021,[.raw 2 0x35ddffd 8 0x13c02012f020404]⟩,⟨2,0x538a85d3257f851377762,0x101102111000,[.raw 2 0x375f57f 8 0x134020138020c04]⟩,⟨2,0x38dfd8483ef69cf3e1b46,0x100102111100,[.raw 2 0x37df55f 10 0x13e013d012c06012b02]⟩,⟨2,0x21d52305e5964ac33673e8,0x110102000011,[.raw 2 0x35dfff5 30 0x13c02553e37397838412f1e2c062628230e200e191a1804170e1101c319]⟩,⟨2,0x472ae78f802cceae8f634,0x110101210001,[.raw 2 0x35dddfd 38 0x4bf3c02de3802de3701e13302933004bf2c0829252801962306d22250203c0f09fb19012f02]⟩,⟨2,0x61d81519f1f1be585fb14,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x72da53b0b8f6ab536e528,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a022204013e013d013606]⟩,⟨2,0x37eeda2892bd9161f3356,0x1010012000111,[.raw 2 0x1df7fd5 8 0x138020c04013402]⟩,⟨2,0xd59af6b7f3f5926347032,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xece548bed6dab16203634,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013e013d012c06]⟩,⟨2,0x4960e720e5be33fa845ba,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x11ed5fb91bbb919b9455ea,0x1001010201110,[.raw 2 0x1f77f57 38 0x12f0204bf3c02de3802de3701e13302933004bf2c0829252801962306d22250203c0f09fb19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18016.length) := [(0x1eec6ed528f2dbc18af61c,13,14),(0x10ba6f9c45397ff18e7fa8,13,31),(0x10438af25b7b31223a413e,13,50),(0xb7ce0791a442009fb3614,13,57),(0x4e44f12f3eef10e13deba8,13,62),(0x94e112488df454d8e81cc,14,50),(0x25a0b6f369751bb694b260,14,57),(0x2aa4d502d91088c4bdc2ce,15,57),(0x386dc35afbd9e8c46c9714,15,61),(0x1cdde317ecc98b4efdd358,17,62),(0xcbd23479035798d066b9c,18,57),(0xbfefa4618ac6cfac7e940,18,62),(0x314d9e7ae52715077afe20,20,35),(0x172004e8744f3c851126ec,20,56),(0xb6dc7dd374db5f91725bc,22,22),(0x173bef3c85f528e5b9b45c,22,35),(0x1924320a2dac4b4939a61a,22,47),(0xd5e7b15e5699567256bb4e,22,56),(0x8448839edaef1f98003324,23,35),(0xe1e8bd24dbde111e39954,24,25),(0x88e6800911e4331a5639e,24,38),(0x7f8b7073c36060950bac,24,39),(0x5ab970634ab7bdbc790e6,24,40),(0x13852a1898e8ee1d6aa62,24,41),(0x1d14820adb87137bd1440,24,42),(0x417d9b022d0d7a9f81a1ea,24,57),(0xc9c49995c6e03f24586fb0,25,51),(0x2437f271504c44556ccafa,26,57),(0x69544bb8ba2263706800c,26,62),(0x3471def0dd97df877d955e,27,60),(0x15255ffbd08b45b8f5e804,28,53),(0x212d627c4f567f6a3ae262,28,60),(0x1b478ca278cc78003d10e,28,62),(0x1946143fd1c83f62533060,29,45),(0x36f141958f1bbdb506ac9e,31,48),(0x20bf6f5efea6961260814,31,60),(0x1341dd3e1cdf54b6ca4564,32,32),(0x3ccfeeb8c188b398825330,32,56),(0xa932f86d1c23e1805c984,32,59),(0xe2c8115edea7087c10d62,33,57),(0x289d5570105927b1f91f3c,33,59),(0x14b7cd974d8857f113888c,34,40),(0x19585515ed4c6a24cfb30,38,51),(0x2142bd4c2448301601db3a,38,60),(0x8747de7b18b0ac0cb6463,39,46),(0x89e37ad214a60e245c9e3,39,47),(0xfb7b88a00b0aef3e8a5,39,51),(0x7b7cb15f7eccedde9d64a,39,62),(0x3f01401471bd5af3785c,40,40),(0x38e338c558bff8af9404,40,47),(0xf4ed8ec471f759eedae9d,40,51),(0x807a38749e7a08ffe7c39,40,56),(0x56cab45916a6595e607f4,40,59),(0x48f3033066ba29cab0d63,40,61),(0x45e5030005cc35362a5ba,40,62),(0x2db297e01ee360de315a3,41,56),(0x130c528bca53733581d94,42,47),(0x36e61d335054b13382081,51,56),(0x52e4a974d24aefc2973d42,52,52),(0x2b6ce1e79234b7760a6e13,53,55),(0x4aa5fee21780817b11cb0d,57,57),(0x603d3709dbfb2dc579bc3,62,62),(0x73b23b66f385f824fd37c1,63,63)]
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
theorem conclusion : AffineWireTree.Solves t18016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18016

namespace W113Vega13.C00.N18019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x31a5e47ae6d23a5567254e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x321ed28fa97cad7618458c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x357ba3c3b1734b12c4c774,0x110101010021,[.raw 2 0x35dddfd 21 0x5400a3c05330a240221021d0219040f1411012f02]⟩,⟨2,0x6368f48f22398f76f02ba,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x3071996d7b2ec14e567798,0x101002010011,[.raw 2 0x377fdf5 14 0x14002013d01380135013201310a]⟩,⟨2,0x893baa7bf09e75fdaf710,0x101001020011,[.raw 2 0x377dff5 19 0x140020538053305310a2402180216060f0f0f]⟩,⟨2,0x40f06c512cf033954bd442,0x201001010011,[.raw 2 0x3f7ddf5 10 0x14002013d0135013206]⟩,⟨2,0xa7928beb5368dc4738b12,0x102001010011,[.raw 2 0x37fddf5 10 0x14002013d0132013106]⟩,⟨2,0xb0d8e7b2ca582c50ad066,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4b3caf30cd046ae18f1878,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xc5996b4a669e4d2ff1d56,0x111011000012,[.raw 2 0x3575ff7 10 0x140013d012b06013702]⟩,⟨2,0x149695526b3d1e5435e0a,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390138013106]⟩,⟨2,0xae3a407205f059480d506,0x110201000110,[.raw 2 0x35fdfd7 31 0x13602193c193b143a0a390a37053305320a2e02280a241e22081a1a18461b]⟩,⟨2,0x90dc26e70f776459c72da,0x110101000210,[.raw 2 0x35ddff7 31 0x136026440643964387d374b32192e01280426642332180a1601960301fa19]⟩,⟨2,0xa9ab14b9e9925bcd7c4f2,0x101101210000,[.raw 2 0x375ddff 16 0x140013e013106013202240223020308]⟩,⟨2,0xe1c433d1ecff062e6404c,0x1001010201110,[.raw 2 0x1f77f57 37 0x12f0202ac4002de3e02de3c7d3803db3701af331029132802ac2301be2014190a0d07b619]⟩,⟨2,0x4d1d0188e46ca5b0ded8a2,0x110102000011,[.raw 2 0x35dfff5 33 0x13c0232401e3f1939018238193719353231322f06263c23081a18183c03019b1b]⟩,⟨2,0x173aed0008096f1f88cf32,0x110101210001,[.raw 2 0x35dddfd 37 0x2ac4002de3e02de3c7d3803db3701af331029132802ac2301be2014190a0d07b619012f02]⟩,⟨2,0xcb9f9b11e8f88258ea9a0,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x2402d5bc736ae3edb29748,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x6104924c98c9658dde6fe,0x1001021011011,[.raw 2 0x1f7dd75 8 0x13a020304013e02]⟩,⟨2,0x172c69f20ef8fe279ce376,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x8d728c452fd3577b707b8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x418f8fd7623f7a4164fa92,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x553a02b40559d0ba83592,0x1100101210001,[.raw 2 0x17dddfd 18 0x140013e01370135012b0a013d0133012f06]⟩,⟨2,0x4a13027a73b2e605bfaae,0x111011200010,[.raw 2 0x3575ff7 18 0x140013e013d01350133012f012b0e013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18019.length) := [(0x4565e3448d61c67809b518,13,14),(0x12bd8c963047e7694e4074,13,31),(0x1e6485f85cc68f024c4ec8,13,56),(0x96fb9c6b41e5c63aec86c4,14,15),(0x3e1194b3fe2cd5109b2708,14,58),(0x3b79e04b27526dc89a0458,15,31),(0x60e90bc12daf055886d66,15,40),(0x2522f335238f1be2c8b312,15,45),(0x92b9078c2403259354ebd2,15,55),(0x9cc93067eb2d3e3ec3272c,15,56),(0xc0cc9cbdf0d75b7a0872b8,15,61),(0xf69af27a9f5af8189ad17a,16,55),(0x359652ad9bc28e02d06b4,16,56),(0x88c8a112b0736c0f3b7da2,17,64),(0x168043ebcafd0edc105e72,18,51),(0xe3d746c5af37af0e29efb6,18,53),(0x4223b1929df131bc873c2e,18,64),(0x1df2b2ce748203ac454b0,19,64),(0xc5e4ddbe2949f89df5190,22,22),(0x2880eac92d603912ee1002,22,46),(0x86a300a94a79ffbc7c066a,22,56),(0x61b9477a67260a01bab57e,22,61),(0x2a5a9d0d6af8def71389b8,23,34),(0x31e4c51f733408973f6af0,23,35),(0xc6e2e1c1ba63de8143f762,23,51),(0x406dd62e1c8e42268c54c2,23,64),(0xe176b127a223a9e2de5ac,24,25),(0x16bcd6919256072697e054,24,38),(0x218b2512b3cb609853c24,24,39),(0xba24199957591c9667c58,24,40),(0x89ac2edbd137d01de9dc2,24,63),(0x23dfdec8a86cec969b7f74,26,35),(0xeb71cccdf7ff9811127de,26,55),(0x3ab974f583271e14c4f0d2,26,57),(0xaa7d6553e97ab899335d00,27,56),(0x26c280855e840876536b78,28,35),(0x44a1dc70e2ad1bc1749802,29,53),(0x624b96b8221fe21b376b76,29,56),(0x28e452d263dd677d05d54,30,62),(0x1e90431521616621d3e24c,31,45),(0x1d858ab92e5e0634e42f5c,31,59),(0x8712da5e86f68af31a91c6,31,60),(0x501c474b85a5194ed15fec,32,32),(0x4821db1588fea499ef3542,32,61),(0x54030353ad75869ad08c9c,33,35),(0x199127486b99e92a15ef72,33,57),(0x8330dc165239a302e7734,33,59),(0x262ce968666fe933945ccc,33,60),(0xff7b860c9a0dcac938299a,33,64),(0x130796706d045951dbe39e,34,40),(0x39414dc14ca5796df02bae,36,38),(0x3b375f1ccaeddef908181a,36,40),(0x334095d6128c2288d3ce34,38,60),(0x170daa6d9dbe1ddfa613b0,38,64),(0x216da64b662de49ff3e556,39,47),(0x19823c58267c17ba9a6ba0,39,60),(0x2c0232b0c23c1abdf97a44,40,51),(0x6439b7f8bcc86ae40d7e6,40,53),(0x1453443fa78c993d95a065,40,57),(0xfd685af6ff97aad6ab894,40,58),(0xd40bee8915bd8b2926ef0,40,59),(0x237c84d5128a569bd80b2,41,56),(0xc72bbd24ac06ba3f56c58,41,60),(0x388f88f99644ff959aaf0,41,62),(0xab3d579995b87065c62f7,42,51),(0xd770f58414472e9d267b6,42,64)]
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
theorem conclusion : AffineWireTree.Solves t18019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18019

namespace W113Vega13.C00.N18021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1b6dbd7739d6adb98b0,0x11012001011,[.raw 2 0x3d77f75 8 0x14102012c020c04]⟩,⟨2,0x16acea4e6c1305aa7aa,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,0x426015ab42fa9e51430,0x111011000012,[.raw 2 0x3575ff7 10 0x141013f013e06013702]⟩,⟨2,0x19c1afe4470cf1703e4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13f02014002]⟩,⟨2,0x30c9750df9723c3b74e,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0xc6986a7b8086c7803c,0x2010110101100,[.raw 2 0x3dd775f 6 0x14002013f02]⟩,⟨2,0x2e74c87332da5495e0c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13f02013d02]⟩,⟨2,0x153b2ef98ad097645b4,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0xaa4efacb78cd7f5ca,0x1001010201110,[.raw 2 0x1f77f57 35 0x12f0201e13e02933c323901e13764337d30322c0129092832235a2046190a0d03f41b]⟩,⟨2,0x477849d9481847e076,0x10110101102,[.raw 2 0x3dd775f 10 0x141013e013706013f02]⟩,⟨2,0x29cc6b4bfb54acf9170,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x438ee5169717eac43a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x2d5a9542c3193a360c,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0x2198625326e87854df0,0x110101210001,[.raw 2 0x35dddfd 35 0x1e13e02933c323901e13764337d30322c0129092832235a2046190a0d03f41b012f02]⟩,⟨2,0x2e5af33320cbf9b8a3c,0x110102000011,[.raw 2 0x35dfff5 25 0x13c021941233f3c38193502264623061a1c180a1114035515]⟩,⟨2,0x286a0daeaaf38817ef8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xcdbd5bb0b565f5890c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1bd4c29eba0dca06006,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18021.length) := [(0x54c8647875b012c6b38,13,55),(0x185d62b64bc411157f34,14,34),(0x1057585d0902e870ceb4,14,36),(0x96b90a7c0d256e99c1a,14,63),(0xb834179236b65636d6,15,45),(0xa4cfa086415ee433250,15,55),(0x2a872b5899856a8962a,15,56),(0x879396cbf78f9f37d94,15,57),(0x71de1c47271915d7b6e,15,59),(0x7de851903cec601a3f2,15,61),(0xd021cfeedeb2fb3208,16,55),(0xb7a1732ef1c344226a6,17,63),(0x17b2b502532c6b89898,18,34),(0x449a5c5d241b00438,18,51),(0x1cf267025757dc3a8d2,18,53),(0x230d2f4553c255b4554,18,63),(0x3d579b1e2914ed6ae5e,22,56),(0x33daf945ba5caa01a18,22,60),(0x42ff503c26cef373db8,24,24),(0x107472abdbafa5c746,24,40),(0xc750624f75558134eac,24,51),(0x47a295aabd95690b8ec,24,62),(0x14432068e2a127f55eac,26,35),(0x4ab220b9c7673ae500c,26,60),(0x532837bcab180daf6e6,28,53),(0xd8014c1375aedf6f9e,28,60),(0x1fda23f941c76177570,29,62),(0x9192e87b0ef1eb0761a,29,63),(0x7af5cab113706dbe0fe,31,51),(0x1de53cd74ef7d448768,32,33),(0x1c051895ab45b69632c,32,36),(0x4c908044a0d8feeafb4,32,44),(0x2ef6174004ff0ca20c6,32,53),(0x13fa51b7333cfdce566,32,57),(0x1390453f6b27a9d1330,32,59),(0x8397c0b559da93c9852,32,60),(0x62abfe441b048e90f98,33,56),(0x26bb8bb65e452c8f68a,33,57),(0x138fb09dad81606bf14,33,60),(0x3d4ea84e178d5c7f886,33,62),(0x67a2bd9822837c9d44,34,40),(0xaab7a7d44745de8459a,35,46),(0x6164ebc69a1e45682e2,35,47),(0x42a8c4178586b60515c,35,53),(0x34f488e52489388aa8e,35,55),(0x1b81d9ea09c0dc8fc58,36,38),(0x179f87649fc987b3b70,36,40),(0x61503972644afff8136,36,50),(0x60c1cf9ac88ba30cd6,38,60),(0x21c6dfdb537a988b533,40,51),(0x13e6ef535c1e8c241a,40,57),(0x763887a72130d7ec11,40,58),(0xe554091149440751bd,41,60),(0x516d55d4180edeea478,44,44),(0x20f6ae9d22945417e1ac,44,51),(0xf13fcb2434775ef57a,44,63),(0x114df669e16cb7288367,46,49),(0x913737d0f2b6d698197,47,47),(0x891b4f30ab013bbec42,48,55),(0x33160eb340c8abfaeff0,48,56),(0x20fbec96f1912c619078,50,56),(0x26a3ea31d5689b80734c,50,58),(0x1076606743928aae54a8,51,53),(0x12631285ef72d47f3d81,51,57),(0x3220ddb32fc184cc7b4,54,55),(0x8768856e389360e7f3,55,62),(0x20b09c3769167e8ebf,55,63),(0x116d1de46e7f854d9ea2,56,57),(0x376ea2e15f0bb649967,56,59),(0x26cf6ef989e75c5334e2,56,61),(0x14e97c0bba5a6d358b3c,57,57),(0xc8ec78c3e0e9f300eeb,62,62),(0x6b3892f68a15cc3f4cd,63,63),(0xa3d9872f99acd71af4d,65,65)]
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
theorem conclusion : AffineWireTree.Solves t18021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18021

namespace W113Vega13.C00.N18022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x34fc538ae175a5f0acd4e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020141020304]⟩,⟨2,0xb22bbd2909434e2d7cd8,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b020141013d0133020308]⟩,⟨2,0x234d2259d5263c569e50,0x1100100111200,[.raw 2 0x17df57f 10 0x1410203040138020904]⟩,⟨2,0x26691f0c589ff03e82e56,0x2100100111100,[.raw 2 0x37df55f 8 0x141020304012b02]⟩,⟨2,0xd6031df177f5adbfa8a2,0x1100200110100,[.raw 2 0x17ff5df 23 0x141020a3d143b053a05340a33052e0f2b021f08181413]⟩,⟨2,0x330d8f96d849b2fdddd4,0x1100100121100,[.raw 2 0x17df75f 12 0x141020304013d013a013306]⟩,⟨2,0x1ad91d79c9d905591a702,0x1001010201110,[.raw 2 0x1f77f57 34 0x12f02644101c83e02ac3c643901af3701c8334b2d022908286e201e1c501904a619]⟩,⟨2,0x14508d43b96934d13d654,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13a020141013d0133020308]⟩,⟨2,0x2f7754a91d109f83894a,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0x92062e4d023fec7a8dba,0x1001010111021,[.raw 2 0x1f7757d 12 0x1390133012f022408013602]⟩,⟨2,0xa5ce5ac89e94c4c74e82,0x120100111100,[.raw 2 0x37df55f 12 0x141013d0133020308012b02]⟩,⟨2,0xcf9c79fba7065b41b640,0x2101001010011,[.raw 2 0x377ddf5 6 0x13f02014002]⟩,⟨2,0x5a6bd8d5faedf639c37c,0x1101001010021,[.raw 2 0x177ddfd 12 0x13f02013d0133012f022408]⟩,⟨2,0x118c26339b8297694dc90,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013a022204]⟩,⟨2,0x1caeabcc8faab545e7c20,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0xa77691335bb1da380f52,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x9bf2fba7cd82ab4f1c98,0x10110101120,[.raw 2 0x3dd775f 12 0x13d0133012f022408013f02]⟩,⟨2,0x505916d4b034c884ccb2,0x1101002010011,[.raw 2 0x177fdf5 10 0x13f0201400138013406]⟩,⟨2,0xbe3dba185af92d35cd84,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x1b7992628a10d9b45a02,0x120110101100,[.raw 2 0x37d775f 8 0x13d020133020c04]⟩,⟨2,0x51de0af5c7cea0580482,0x10112101100,[.raw 2 0x3dd775f 10 0x1400138013406013f02]⟩,⟨2,0xee73501afa4852b77674,0x110101000021,[.raw 2 0x35ddffd 8 0x13c02012f020404]⟩,⟨2,0x15b798bd8ab4d8aa97492,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2464ac688df7c4e0e214e,0x110102000011,[.raw 2 0x35dfff5 31 0x13c02193f143a05394138053505340a31052f0226502318180a1150035a1b]⟩,⟨2,0xfda5e3f28b3180b9c0e6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x11d03b6ecedb9c530abec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xcd9b6495d26335af1fe4,0x110101210001,[.raw 2 0x35dddfd 34 0x644101c83e02ac3c643901af3701c8334b2d022908286e201e1c501904a619012f02]⟩,⟨2,0xa7f9a0e493a7c66122a8,0x1010012000111,[.raw 2 0x1df7fd5 8 0x138020c04013402]⟩,⟨2,0x251ef2874da385712fbc,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0xb5240fefaed4d9ccc636,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1aebe6f3d5364b592f008,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18022.length) := [(0x2aea10d72b2d6d739dbf8,13,14),(0x1e58dc9759682c38da62c,13,31),(0x15ff5a034f1aafe94e85c,13,57),(0x1e6ed28a88bff1a23dff6,14,57),(0xc6378e38b4c4313744312,15,57),(0x1419bac1dc21a83738b1c,15,61),(0x3e72dcfcd212f5040dda4,16,55),(0x7b58d1fe38ebd6149200,16,57),(0x3f78b4a15c9942152a71e,17,57),(0xb5d88b0a82edc191dcf4,18,47),(0x1112dcdadbf4da2b052b0,18,53),(0x7b76e7e98c3c6bc603e8,21,35),(0x5d5a10bbde7c2fb74ebb8,22,35),(0x31e33f1fafe3260756430,22,47),(0x1355ed0f43bfb473eda824,22,56),(0xf4bee6777e24f9a2ca2,22,64),(0xcf602c6313d324d300750,23,35),(0x1fa89c030322a992250f8,23,51),(0x1c6ce689839bd93f6ca8,24,24),(0xe4aaf60ab28480bcb146,24,38),(0x6b0353de331dae6783dc,24,39),(0x97a2262df15a120eb384,24,40),(0x4ad79a4f63964f2408f06,24,57),(0x6c471e1dd07da5ff3b0a,24,62),(0x649e7c77da5de63569ec4,24,65),(0xca5b413b3574434922b7c,25,51),(0x310b5c5a28c2839519fd6,26,57),(0xa2aee39f5f0a684c4f54,27,57),(0x340162a6d980acac9f8f2,27,60),(0x89f495d0d983ddfe75e8,28,53),(0x2347a46e46300e89b4c2c,29,56),(0x12dc7209ab8407e031b82,31,45),(0x2f804385edc2eaa563808,31,48),(0x11a29260fe0db39ff0400,31,59),(0x444bee206e4cfb330eaa,31,60),(0x5d7157756547c871877da,31,61),(0x2eb777bf71bd3d5a62d70,32,32),(0xc2e11333c8d43ded088,32,53),(0x10f9d0a6fa434592b4950,32,56),(0x469b27ae46c80603ce1a6,33,59),(0x3502b9ad1554893ff0af2,33,60),(0x12e96346a60eb627c5502,34,40),(0x119156e1ec8f3c3eb4d12,38,56),(0x396dcd8fc33995b21f97f,38,60),(0x48dfedf98d6f40165c7c,39,46),(0x125b09913580fcd161765,39,47),(0xb557e0838e62057d8aa4,39,51),(0x5c8a1ab69efed9bc712,40,40),(0x2806192cbc0b8b8754ee,40,47),(0x22de42702c37f3674cd43,40,51),(0x4fac167099b459aea72a,40,56),(0xf451b6247faf5b6a34c9,40,59),(0x17fe2a57d411d97f2b3,40,61),(0x10c0f373b57743091bc4,41,46),(0x61e1402b51bf260d7f42,41,56),(0x9bbf666cd717aa0ba5fa,42,60),(0x3f36ee6f0876e6719b5b9,51,56),(0x72cf855aab5bbb2b8b83e,52,52),(0x4dc2a2f8a40cd1029f526,57,57),(0xc126c8d31d521180698db,63,63),(0x310cfead22847db3b3189,64,64)]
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
theorem conclusion : AffineWireTree.Solves t18022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18022

namespace W113Vega13.C00.N18026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3f59d8ffce460ca4477023c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201420131012c06]⟩,⟨2,0xab3a835380fc1144430d3e,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x655994d98e9a897eff7d83a,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x5095672e56fa32131aff24,0x1020110101100,[.raw 2 0x1fd775f 10 0x13f0135013206013002]⟩,⟨2,0xa2e32ca12b13b5728b3c96a,0x100102111100,[.raw 2 0x37df55f 10 0x1420131012c06012b02]⟩,⟨2,0x6ac59fafeb6b23bc0426a10,0x120010001111,[.raw 2 0x37f7f55 14 0x14202013e01350133013201310a]⟩,⟨2,0x1c62c521f9806a1f3d62100,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9abe06fc2936a1a1107574c,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x25a26bea7f98f1b58fc5194,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350132013006013f02]⟩,⟨2,0x2d6f59748d6a18d24b2eb42,0x110101010021,[.raw 2 0x35dddfd 29 0xf420f3c053a053705360a350f33052c14240a1d0419060f2d19012f02]⟩,⟨2,0x1d63d4ef919ee4fbe22d602,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,0x68e00f1445721460590e672,0x210101000011,[.raw 2 0x3dddff5 6 0x13c02014102]⟩,⟨2,0x3b6152579e5ba39502d365a,0x1100110121100,[.raw 2 0x17d775f 25 0xf4205410a3e0a3a053705360f3506180213020f1915013302]⟩,⟨2,0x3d472cf065717765fcfd866,0x1001010101120,[.raw 2 0x1f7775f 29 0x12f020f420f3c053a053705360a350f33052c14240a1d0419060f2d19]⟩,⟨2,0xa2df3eae6c065a14f5aeba,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x230f9e06eebadc870c00e88,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0xac29807e02238a3a863a26,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f021942193e323c32373233322c0229032832230a207d15]⟩,⟨2,0xa3f3891d031d082f8edd12,0x1021101110000,[.raw 2 0x1f5d5ff 14 0x13e01350133013201310a014202]⟩,⟨2,0x461e41cbec2bc6a3b5fcb8a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201420131012c06]⟩,⟨2,0x501b008f41c7ca561d663f4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x25227d82c87901dc5ff5750,0x11001020011,[.raw 2 0x3d7dff5 25 0x133020f4205410a3e0a3a053705360f3506180213020f1915]⟩,⟨2,0x9ced6c7c597e3f54941040,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401420131012c06]⟩,⟨2,0x3775d9a35a7306132e023c,0x110101210001,[.raw 2 0x35dddfd 25 0x1942193e323c32373233322c0229032832230a207d15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18026.length) := [(0xd283d752b7c6cb47d297b50,13,14),(0x1d5a19fa934c3b4f949e4f0,13,18),(0x1faba765d33b607dd937d4,13,40),(0x57939c8c8287c5d9aab88e0,13,58),(0xe361c87a882e68808f7bcc,14,16),(0x110faee8b0d967d056f5b4c,14,24),(0x31d01456975b6a0588151d8,14,58),(0x1f1e2fa7a5c00709f8de6,15,40),(0x35f6d8e47571349aad99dac,15,55),(0x74166058e8a03f57c54bd42,15,56),(0x635924da18ed0cbb98e17b8,15,66),(0xb20d79349e88a5b64604b0,16,18),(0x47014ca97725e008d46eaa8,16,55),(0x348c394a91cfd67add3c026,16,56),(0x60ef54f916ba140a96360b4,17,34),(0xce260cb83861c17f7a35d04,17,47),(0x6d0028b24d2263c5dc3d7bc,17,52),(0x45d864415e55354c123428c,17,53),(0x121027220ce1dd760b02810,18,29),(0x108921706683ba5cde7bba3c,18,34),(0x7aa794c513271db36b684f0,19,53),(0xb76acdc00027ce7d4066026,20,56),(0xb0417b1156a0f85b8b492be,22,62),(0xcbb8d31fe937df1638c4a74,23,35),(0x34fe0d8f8e086e128e378e4,24,38),(0x1b7226801e1be3777df12cc,24,40),(0xeb69a7daf9502432926efa,24,42),(0x3315f90aa16e247f4d2c0180,26,35),(0x1225b16fedfad1e7e1cf0cba,26,53),(0x839059ed1553c9baf8ff0,26,65),(0xb4c4341f1c85867d36fa1f6,28,53),(0x3cce0a35d35f3492ba0ae84,29,48),(0x142cb499d7bd6cecf3566d2,29,51),(0x9cbbd6bf811eac6f064ce4,30,35),(0x2bebc1528bbe70278a8ce960,31,35),(0x4ec0673a29875e2fd4505b4,31,51),(0x12699d06edb54e255290ab18,32,44),(0x995b2c4b1fc2138765796a0,32,52),(0x66d240d5a62a8cf89fa209a,33,53),(0x17678eb55b8dbf3e55c5b06c,33,54),(0x1c8c14164ee47f1f1327481a,33,66),(0x47d12a7634d9acaa8ec8b19,38,53),(0x7d3fbac15ff0c4e85c8c9e,38,58),(0x38f7a7960b6f94d5f93c78d,38,60),(0xb1a6433e1265f500bfc006,38,63),(0x3812cfb5e1db1560ce13615,38,66),(0x2f0874d1325982d56ec196,39,44),(0x1706b6db27337b8565faba2,39,46),(0x3677eaa9f5c66e7973e9d9,39,47),(0x1eaacf663aa76ea53f3fa7,39,53),(0x9328f3b6a3019678d90d9a,39,54),(0x2fcaad16333adbe81b79ca6,40,51),(0x1734cf789fc26d6de67fc0f,40,53),(0x2436cfc33fcf911580a47ad,40,58),(0x47cd7701588038cd62a7f61,40,60),(0xe1d40c533928d9cc306ccc,40,63),(0x252e8b5496f0de171ed5d76,40,66),(0x3bbf9876300142ef14d1930,41,51),(0x81a38d05af2f3eaca043a4,41,55),(0x13f473753299145fe53c80a,41,56),(0x8efb172f8735a64c3fdcfb,42,53),(0x985b70b66d0ba28de7c976,42,54),(0x158f9b1c15d2b707ff46633,42,60),(0xa89aa0c297d3e4a80cfd56,42,62),(0xff3f9a4e96cc7b4b4270be,42,66),(0x68e2bcb55b0116649227db3,55,62),(0x3f5dfe041a5e6ce63524dba,56,56),(0x6dd9a5f3596929d362fb07e,57,57),(0x280da6153fd7c7aa92ef28f3,63,63)]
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
theorem conclusion : AffineWireTree.Solves t18026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18026

namespace W113Vega13.C00.N18028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x31f88d4f4f46b478cee50,0x11021000011,[.raw 2 0x3d7dff5 8 0x143020141022404]⟩,⟨2,0x902c703132cca710b49a,0x11012000011,[.raw 2 0x3d77ff5 23 0x14302053805370f35052f052c02210411020f020e1913]⟩,⟨2,0x8084c9b892f8bc9ef678,0x1100120111100,[.raw 2 0x17df55f 8 0x141022404014302]⟩,⟨2,0x97c9c1f50d9c387d8dce,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x29713aa1634a050ceba6,0x210101000011,[.raw 2 0x3dddff5 6 0x13c02014102]⟩,⟨2,0xe2b1a4f32755c8686a68,0x110101000021,[.raw 2 0x35ddffd 8 0x13c02012f020404]⟩,⟨2,0x247ddc1ca19a94ecbd08,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0x9e6bfe52cd553254c22e,0x110101000120,[.raw 2 0x35ddfdf 12 0x136020140013a0135022208]⟩,⟨2,0x197e3a2b04ac9f6769b8,0x110101001120,[.raw 2 0x35ddf5f 12 0x1400136013506013a022204]⟩,⟨2,0x179619a6aadcd14fb47d2,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x8478937dd202cda0e04e,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f022d3e373c05392d370f3323300a2c02280a2310201019020f6419]⟩,⟨2,0x35368247104ef30ed5a0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x2523ea42e000a30e93f2,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0xc42438ea88dbf330f35e,0x21001010011,[.raw 2 0x3f7ddf5 10 0x13302013d0135013206]⟩,⟨2,0xabd4360b53822d395a0c,0x11001020011,[.raw 2 0x3d7dff5 8 0x133020141022404]⟩,⟨2,0x5a130fe86ddaa1d290b6,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a02220401400136013506]⟩,⟨2,0x51321134f7bf60897ebc,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x142020141013b013806]⟩,⟨2,0xab58d008dd96d546d84,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x5ffa85ea9f539c933b42,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201400135012c06]⟩,⟨2,0xb121fcde6ca11d709738,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0xdf050aefba42c5551996,0x1001012111100,[.raw 2 0x1f7755f 10 0x1410138013106013c02]⟩,⟨2,0xc58e8f496b50e7511174,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x10ac04e600a58d8ea5e2a,0x10012000111,[.raw 2 0x3df7fd5 10 0x1380201350134013206]⟩,⟨2,0x7a80e2f9d9165ed1e9ee,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x88edf4eda46f76be43e,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13202013f0135013006]⟩,⟨2,0xfdf53d200181892bcf0e,0x100102111100,[.raw 2 0x37df55f 10 0x1400135012c06012b02]⟩,⟨2,0xd45bb8399a81d344aeba,0x110101210001,[.raw 2 0x35dddfd 29 0x2d3e373c05392d370f3323300a2c02280a2310201019020f6419012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18028.length) := [(0x15a89ba2daf388c836700,13,14),(0xf5660de6e6a60240e39c,14,58),(0x82647a4095784f12940,14,64),(0x1094361d3b4c1f6ba4f98,15,15),(0x1f06a006cf6e2a985f452,15,45),(0x33a6c2bb07743b6ced776,15,55),(0x113e9216b27177099f60e,15,56),(0x1d6a9777fa565fc692852,15,57),(0xf780c395bdd049f8b6c4,15,64),(0x45d35ad9ab4c693cdfc92,16,55),(0x1452fd8b1f65addabdcb6,16,64),(0x29fa7fb4f2f880bceee8,17,24),(0x3716c4e4ff397597f572,17,46),(0x2e97f51ecdac7e59d404,17,47),(0x1f90412564212e963428c,17,53),(0x8da79f5b60668feabcd6,17,57),(0x8750c31c0b14570054d4,18,24),(0x2d2717e50a2d2c649bb86,18,51),(0x328c6102859328456d62,18,52),(0xb217d486f81464fca986,18,57),(0x579917d2bcd83c7ecad8e,22,53),(0x9d5361abf74a0e2dd1814,22,56),(0x2802cfb67d01da86b9fb0,23,35),(0x4642b797cad6105705358,23,51),(0x15929a7b1194d8d0381d2,24,52),(0x26b54702da24719279478,24,57),(0x1aa75b94fd9c1974f0da0,24,62),(0x560833fd2871c3edf500c,25,51),(0x3a512c8b0ad611a3996f0,26,35),(0xfb975bc5b9b894982f04,26,55),(0x552d6b7de4da98581adc6,26,57),(0x246de8e8b5f4a15aaec86,26,65),(0x56ab90827167fbb701b66,28,53),(0x208be01e3c7fb9081a842,29,44),(0xe49c5cdde00d6fbc580e,29,57),(0x1e97530ee3781f5db77d8,31,48),(0xb042c0376fd9d5774520,31,51),(0xbb43d74545b81fb8322c,31,60),(0xb51d2ac697df30120dc0,31,62),(0x767188d350cb2a0d2df4,31,64),(0x163e3ae2605c5aae184ca,32,55),(0x22d762e30b571d0db97f4,32,56),(0x3e91585077296180cec0,33,33),(0x2325d676d26ad86d8311c,33,48),(0x72f9a966a0d39ac3d0f94,33,60),(0xff6fcaca22bfe1433582,36,38),(0x2697dcb2f4bcc7975d26,38,53),(0x2a21f8ab13fea23afa50,38,56),(0xc24a371c73a6ee32c9da,38,60),(0x408708a3c970f8302adb,39,46),(0xa71678b5d2cff1e2dfe4,39,47),(0x4e6e100de02d9131780d,40,56),(0x633d0fa7dcb7633e6fee,40,57),(0x8d52887d889bc6ae9070,40,60),(0xa1f0157573e332db6c7,40,63),(0x3ec3090b8f1bd9cd5704,40,67),(0x8d21678b2fef8d7fba2f,41,60),(0x747a6c7c0da0535207e1a,45,64),(0x3a9a87616513f1ed9371d,46,46),(0x68555634bfac87d62360,48,55),(0x418ac1c22c6b960c75041,56,56),(0x534421dd9b4d3c660b67c,57,65),(0x31630457d24914b84a53c,62,62),(0x29f98b1eea7da2b5454a6,63,63),(0x1f151e65f0391e954b182,66,66)]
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
theorem conclusion : AffineWireTree.Solves t18028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18028

namespace W113Vega13.C00.N18029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x4f2047e8a6ed5518b0e9d2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014302]⟩,⟨2,0x84612e81e00843cc37a60c,0x11011000211,[.raw 2 0x3d75ff5 36 0x1fa42048d4006a0384b3402f73302932e04270b266e1b28172811018c0e0bf519014302]⟩,⟨2,0x1895287507ce899bd15ba,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020143013f013006]⟩,⟨2,0x4aa2e293b19e097be7e842,0x2100100111100,[.raw 2 0x37df55f 6 0x14302012b02]⟩,⟨2,0x230d0326c33c2a70b8f04e,0x11011020011,[.raw 2 0x3d75ff5 10 0x13f013a013006014302]⟩,⟨2,0x15aa7ed8cfab8353c03f0a,0x1100100111200,[.raw 2 0x17df57f 36 0x1430201fa42048d4006a0384b3402f73302932e04270b266e1b28172811018c0e0bf519]⟩,⟨2,0x9454dd60203640434c1214,0x1100100121100,[.raw 2 0x17df75f 10 0x14302013f013a013006]⟩,⟨2,0x3b1a74e4222dcc142b88c2,0x1100200111100,[.raw 2 0x17ff55f 30 0x143021e40783f7d3c5a3a23341e2e5f2b0127221d0c1b1a180a1701d219]⟩,⟨2,0x6f1025bce8da736f02e29a,0x120100111100,[.raw 2 0x37df55f 10 0x143013f013006012b02]⟩,⟨2,0x8ca505262f67833c32e2,0x1000110121100,[.raw 2 0x1fd775f 10 0x143013f013a06013002]⟩,⟨2,0x96425f02efb67385be3b36,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0x996eeb44be9e95c91fa352,0x111001020011,[.raw 2 0x357dff5 10 0x130020143013f013a06]⟩,⟨2,0x45cdba50595485df58576,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x13e4195d3489c4fb8f6e74,0x20100111100,[.raw 2 0x3fdf55f 12 0x143013f013306012b020b04]⟩,⟨2,0xa6a719075290bcdce00b42,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x771fa9a6782d645ba42224,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f022d3e373c05392d370f3323300a2c02280a2310201019020f6419]⟩,⟨2,0x6d792173d504e94b00104c,0x110201000110,[.raw 2 0x35fdfd7 27 0x136020540193c053b053a0539053701280a22061a02190e182317]⟩,⟨2,0x7b8f0a4ab7218011185ea6,0x110101001120,[.raw 2 0x35ddf5f 12 0x1400136013506013a022204]⟩,⟨2,0x3d20b57f0b9c2ebf43c308,0x1001010111021,[.raw 2 0x1f7757d 21 0x143013f013b023a01390133012f02220211013602]⟩,⟨2,0x20fc72c59e40ff839ed4f2,0x1001010111201,[.raw 2 0x1f7757d 23 0x5400f390a380a3705330a2306180211020e1913013602]⟩,⟨2,0x39b943984c35d403474dfc,0x110110200100,[.raw 2 0x35d7fdf 31 0x13e02143b05380a3723352d331e2f0a23081a0619041608120211020e411b]⟩,⟨2,0x3a726ae96389d62da55978,0x100102111100,[.raw 2 0x37df55f 10 0x1400135012c06012b02]⟩,⟨2,0x2ad8bafb14dc93c9d33828,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x250b97331426de0cbdc82c,0x101102111000,[.raw 2 0x375f57f 10 0x1340201380135013206]⟩,⟨2,0x88737cf5099b565b1e126,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x142020141013b013806]⟩,⟨2,0x19d7dd9483b05a9a3f737a,0x101101211000,[.raw 2 0x375dd7f 12 0x13402013801350132022208]⟩,⟨2,0x42116e1a1cdbd8d24bf616,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a02220401400136013506]⟩,⟨2,0x47077becf776587649658a,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x45fa04d9a30a3ad12b2d84,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x5f3702c2e3a365e3d285b2,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a020143013f013006]⟩,⟨2,0x30e04f4887a8bdb8e95d64,0x110101001021,[.raw 2 0x35ddf7d 14 0x13b020143013e013a0133012f0a]⟩,⟨2,0x64716c6b4f6fd9b8ae63a8,0x210101000011,[.raw 2 0x3dddff5 6 0x13c02014102]⟩,⟨2,0x581d5b06699f3bc8e9159a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201400135012c06]⟩,⟨2,0x4726eb62d0ed8f36acf59a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xc9a965cc37fb0d9abf5fec,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201430142014006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18029.length) := [(0x134806140c2d19ff796220,13,13),(0x1827144e6bf634f0b695698,13,14),(0x2f89260765f4d24c570bc,13,57),(0x936af17b9ada8d7411779e,14,58),(0x1203aaa955ac29b862f6888,15,57),(0x1060f305cae95fdabbf7274,15,64),(0x24027872324b0a7cd8d82fa,15,67),(0x2283b8657d4a94774195956,16,55),(0xe6da8b05d2410e143a2b4e,17,53),(0x12d4db94c1e527df0ee24,18,52),(0x3cfe704d7f0b0d3f22f112,22,47),(0x41f7c063e6746f47ccb0ca2,22,56),(0x4860e9e9e837bb35c5f07b4,23,35),(0xc057a652ffcd3b4139d856,23,51),(0x7a7fe35d4dfe8b6d47973c,24,24),(0x13c51af47e43a52d945b04,24,38),(0x45ba2361601990cd5ff34,24,39),(0x1ed9a210834c9615b23f6c,24,40),(0x29db79bedccad132ac4a05c,24,46),(0x11ef1c26554911fe41c58fe,24,62),(0x7ac6bf2797847d87f2b284,25,46),(0x2e2db9a20d6254689c8df4c,25,51),(0xb8dd6ecd496fd73e2e9b76,25,66),(0x31753810d7f92566359ff34,26,57),(0x18bf57e925728300ce95f44,27,60),(0x62f7b2370c1383a5cda316,28,53),(0x11fbbaec0b17526788f88,29,40),(0xbe0e0616cc5de171d62340,29,52),(0x4e83380092c7c404663582,31,45),(0x3b26bfe5101781769fe3484,31,60),(0x1d70afef395607be04faaba,31,64),(0x32eade8bc0bf3614075786,32,55),(0xc6c055d31180227122f63e,33,59),(0x585e355487e90ba38340b8,33,60),(0x19be31d5577370dc14216f,38,57),(0x1a332c3a4c4fc9b1ae5e64,38,59),(0xe8760984c1253a4b1de3aa,38,60),(0x592727a3c6503a31ca2a8d,38,63),(0x5e46f184f83e3d795e1c6d,38,67),(0x6c99da70ee791cbd31e9b,39,46),(0x80772fb8277a027192409c,39,47),(0x33cf819495f25d92c52948,39,51),(0xd8a350b3b6afa0fbc4eae,39,58),(0x24d4db0a9de5bd7e71ca4,40,40),(0x1e74a18bc9770742d26f23,40,51),(0x64c38409293dbae139d1cd,40,58),(0x11f95de4b04f0a40eb9ba9,40,59),(0x20cd4443de60d5e190a07b,40,60),(0x4dd0ab081112fe60d7c44b,40,63),(0x212425fc2dc2c684ac6c85,40,64),(0x46963aa98f98b79f143332,41,51),(0x1897ac352669523ba35eb8,41,56),(0x1c1727c8e57373e1bdbd30,41,64),(0x2cfc79d55d29923571e1c7,42,46),(0x23982a96523c7fe94f8d2c,42,60),(0x160159fc292bf758a95698,42,63),(0xdde82f89e4c020317148cf,66,66)]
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
theorem conclusion : AffineWireTree.Solves t18029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18029

namespace W113Vega13.C00.N18032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x641a76be6c80af199e,0x1001010201110,[.raw 2 0x1f77f57 38 0x12f02194301964102ac3e01e13c4b3902ac3702c5304b2c02290d283223018220641905bc1b]⟩,⟨2,0x53315dfa911ec4e292,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0xc8a11634b52fb2785e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x36fab64d1468dba004,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020541193c053901280a1a0c181e0d]⟩,⟨2,0x35830070d7ff1abdf6,0x110101000120,[.raw 2 0x35ddfdf 12 0x136020140013a0135022208]⟩,⟨2,0x2ee45f2ad0dfce3f10,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1e590bb1291186b7f4,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350132013006013f02]⟩,⟨2,0x1dcd140e8d49753040,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x212cdb43845a6465cc,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x7f56547b36984616c,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0x40cf743d0a9540331c,0x1020110101100,[.raw 2 0x1fd775f 10 0x13f0135013206013002]⟩,⟨2,0x735ca69ee168d5f79c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0xa20f488a71910d10d4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201400135012c06]⟩,⟨2,0x2ca0bc246e580853ee,0x2110010000111,[.raw 2 0x35f7fd5 6 0x14302013102]⟩,⟨2,0x2aa9a102459b8d7a24,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x5c5910469fea57c8c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3b8beef6b1edca2ee0,0x110101210001,[.raw 2 0x35dddfd 38 0x194301964102ac3e01e13c4b3902ac3702c5304b2c02290d283223018220641905bc1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18032.length) := [(0x9902e0c70983fa9ff8,13,64),(0x2fe8726edef0be9c5f4,14,34),(0x181a11c426df410e34,14,51),(0x1704cb25f4dadee5370,14,58),(0x62fdc96125c2780fe6,14,62),(0x85345d782597b32a30,14,63),(0x47cac619a1ef817a3a,15,65),(0x8aede598ab809128aa,15,67),(0x4eff1b7eac890aa6a22,17,53),(0x1d39a273117f07e93fa,17,58),(0x30719cf217fb9fe1bc0,17,62),(0x24dd401c9acc9e69ae6,17,63),(0x9fda98c32eb98a7078,18,62),(0x4503c960895ba1b556,18,63),(0x5b3d09108f935922fa,22,53),(0x144d50fc2f2a492742e,22,57),(0x6ff7d4d848e4d57e14,24,35),(0x9c6010d7be387870,24,40),(0x2937085cecb34b8ba46,24,47),(0x611ce85bc788c8dedc,24,51),(0xdad0cbcf8b96434e50,24,64),(0xfe0452596bf6b5a444,24,65),(0x128362779f3b8fc9be2,24,67),(0x27c87088f54cb69450c,25,47),(0x1051349f67eedfa78d0,25,65),(0x26e2135754379bd1980,26,67),(0x4a5d5f5d51505a6b66,28,57),(0x4eee3331fafad76aa30,31,35),(0x3cece79e6126bb44a0,31,51),(0x133d85ddbba40e75824,31,64),(0x1e4fe8001c7234f4a9c,31,65),(0xc2c54b4f961d90f976,31,66),(0x10251a342314aa5eb2c,31,67),(0x18b52418729672b66cc,32,53),(0x1fdab65bc41c11d568,32,57),(0x61eea29b1982461bce,33,65),(0x2bee5b6643f543b1eec,34,56),(0x1dc531b2266db063ce4,35,44),(0x4f84d6f89aa00e749e,35,46),(0xe6f554cd77224f248a,35,56),(0x1fd385e252956d3885a,35,57),(0x2a012839cb8aba16e98,35,58),(0x153d28018d541b564a,38,47),(0x1ba5ede8cb9e174d35,38,57),(0x5d882f084857d56416,38,58),(0x1469f45e3adbd35a68,38,62),(0x28c0069d4ba1e45ee3,38,64),(0x24a4a6c7d4c45a23fb,38,65),(0x3050b2a7c888b2de55,38,67),(0x21cba8101a0f2ddc2d,39,67),(0x199ea0c9840e9dd802,40,57),(0x49ca59e67ae1bd17a9,40,58),(0x22e7463588610bc583,40,63),(0x804ae91da356e9a0f,41,65),(0x2cb0f245461ae6c97,42,67),(0x244ba397f811757989f,44,48),(0x696bf4cdeba87b242,44,51),(0x1f77cc3131d29364038,44,59),(0x20f3c28f6b1dcbce8c8,44,64),(0xa53eef87f0064e9c81,46,51),(0x42b5402917e91ae438c,47,47),(0x86ad18b88e2377b58a,47,53),(0x11e3ff446d8eefc80d5,47,58),(0x19df4f897c6eab81b6a,51,57),(0x8d28a7755e72cb48de,52,52),(0x2825c00e06151490e93,53,55),(0x59b7854353a5e17823a,53,64),(0x18763d36910d4a6ca12,53,66),(0x31522b972cc3baaf21c,54,54),(0x3a912e86bca81434f45,54,64),(0x21933444fe58e815ef6,56,65),(0x45559145c11dfed5611,56,66),(0x204bf740bcfadcafb8f,62,62),(0x7491486174e1e1e8287,63,63),(0x22e1f57ebd147455d6b,66,66)]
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
theorem conclusion : AffineWireTree.Solves t18032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18032

namespace W113Vega13.C00.N18034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x139b8be7f78045956,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0xe4aec2e21c042c66,0x1020110101100,[.raw 2 0x1fd775f 25 0x4b444b41323e19371935322f0128042632220a187d15013002]⟩,⟨2,0x8770cd675b63492,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13f02023501320130012e08]⟩,⟨2,0x290454842edb99a2,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020541193c053901280a1a0c181e0d]⟩,⟨2,0x1311eba283a9b840c,0x1001010201110,[.raw 2 0x1f77f57 36 0x12f02644101e13e01af3c323901e13701e130322c0129092832235a2046190a0d03f41b]⟩,⟨2,0xe253d69883b26b4,0x1001010111102,[.raw 2 0x1f7755f 23 0x5400f390a380a3705330a2306180211020e1913013c02]⟩,⟨2,0x137d29f7729772dd0,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x20f96804d9985336e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x867439dad9a3671c,0x10120101100,[.raw 2 0x3ddf75f 10 0x13f02013a0139013606]⟩,⟨2,0xf585456a2acac884,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201440134012c06]⟩,⟨2,0xec5179f98e88f4be,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xefc7edccb8e8c8ac,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x596d322ce381bb24,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1390136013206014302]⟩,⟨2,0x26582c5975adf90,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x296e57c277fccce2,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x149ae6288115fec18,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xa9054cb0eef76bde,0x110101210001,[.raw 2 0x35dddfd 36 0x644101e13e01af3c323901e13701e130322c0129092832235a2046190a0d03f41b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18034.length) := [(0x1444ec44af2f648f8,13,57),(0x35e1663a3ee354554,14,47),(0x1c7545dbcc0825b8e,14,51),(0x36cc0dcd1e63fef06,14,58),(0x18d44c94c42171904,14,62),(0x2f77e320b78eb66e8,15,68),(0xc167b17e1f0df6696,17,53),(0xa195a7983358c70c6,17,62),(0x121dd24cbff954cd8,18,51),(0x78909069ce6ab1ce2,18,58),(0x47884280346bbc20a,18,62),(0x174114e2f88f75eb8,21,68),(0x3652a68832cac2b6e,22,57),(0xfb1a31d990575ad8,22,62),(0x71fd921a94ca4bde,23,62),(0x1e4f0e80410691cc4,23,65),(0x2f77be9c0d1805d08,24,34),(0x8a6cb5de552f01184,24,35),(0x828bf6378a7394bee,24,47),(0x5123bfd5b30496840,24,51),(0x70b1c6c0429030da,24,68),(0x64c2fd2a6a0d5ae58,25,47),(0x432bb1caf53d1dce,26,57),(0xb9b6c7219e509f36,26,68),(0x4bb5cc183e30dd50,27,65),(0x1582b421cb040dd44,29,65),(0xb9076809bf5dba5dc,31,35),(0x16e9a8caeabb41004,31,54),(0x41b7195ef37149d6,31,62),(0x4554d2d9b47025f6,31,65),(0x761b61e198634d604,31,68),(0x240bac55321ce304c,32,53),(0x34795bff434da974c,32,57),(0x25974913208025bfc,32,65),(0xc5b1c550032b1dae,35,46),(0xd0c57b5e964a16958,35,53),(0x172796fb2cf6d51ba2,35,56),(0x5415630d7bfff9402,35,57),(0x5cd10db723787f6,36,38),(0xff956ca313b3a75,38,57),(0xc832288da98d1339,38,58),(0x92996f135f293123,38,62),(0x2096d6ae4c68d340,38,65),(0xa1e1fcf062038380,38,68),(0x6cff889b9cf2fed6,40,57),(0x53bf8900389131c,40,58),(0x7873029459fbbde7,40,67),(0x5a43c50848e60a1b,42,62),(0x6e10392cb206db70,42,68),(0xb645e4d04600b390,44,48),(0x2d30ee9993f4b3a56,44,51),(0x8e9f0af6602a2a94a,44,59),(0x34ea7ca999405d772,45,64),(0x471ffc0139156b00,45,66),(0x37fadda9930faf9ae,46,51),(0x2301caf906fee5cb1,46,53),(0x929c040fff1734081,46,62),(0xb3a796ab58b876eb8,47,47),(0x5aaaf70ef9e39d0a6,47,53),(0x29559076c9d6067ea,47,55),(0xdd4a279d80224434c,53,55),(0x89985007188200a5,53,63),(0x1122072e5b147bcf8c,53,64),(0x1b79256307e6da0e2,53,67),(0x5dd63bb938f83cda2,54,54),(0x32127f01a3102effe,54,64),(0x5e2222ae4d0fdd0f1,55,68),(0x3d5b252bb174cb174,56,62),(0xe8ebc4c711444e4b,56,66),(0x514c50fb76b2dc9ac,56,68),(0x161f64f93dd63aeb5,60,64),(0x81307651c5fc4e2fa,62,63),(0x36d1fbba25746f4e3,63,63),(0x782f5fcea6b3199cb,65,67),(0x19310bbb3aea268eb,68,68)]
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
theorem conclusion : AffineWireTree.Solves t18034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18034

namespace W113Vega13.C00.N18036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9be97ed01f39640e2004,0x111011000012,[.raw 2 0x3575ff7 6 0x14502013702]⟩,⟨2,0x2a7bf15580d05a9fa66c,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x8e663f7d0607e9275b20,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x16156ad46e7b47e20504,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1528fc0ca8c824778644,0x1001010111102,[.raw 2 0x1f7755f 23 0x5400f390a380a3705330a2306180211020e1913013c02]⟩,⟨2,0x578f48b3e555d532ef8,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0xa24e7542ac6d9d2c76c,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350132013006013f02]⟩,⟨2,0x294a1eae3ed26358a6c4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xb2c341c02c96e0792e0,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,0x2edee539a6bb1996f58,0x110101000210,[.raw 2 0x35ddff7 23 0x1360205400f390a380a3705330a2306180211020e1913]⟩,⟨2,0x23fbf123b9f2424cf360,0x1020110101100,[.raw 2 0x1fd775f 10 0x13f0135013206013002]⟩,⟨2,0x3ceca8536cba5369d92c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x589abd141fd4ff88ab4,0x1001010111201,[.raw 2 0x1f7757d 23 0x5400f390a380a3705330a2306180211020e1913013602]⟩,⟨2,0x2aa6765692ef956eb1c0,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f022d3e373c05392d370f3323300a2c02280a2310201019020f6419]⟩,⟨2,0x1ec6e1995f5ccbf195cc,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201400135012c06]⟩,⟨2,0x1cbe0204300c92ebdb10,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x432c9931ea8bf45fd570,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x134f837727007fd8f050,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201400135012c06]⟩,⟨2,0x6af8d1a94d3d8bf1988,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013f0135013206]⟩,⟨2,0x13b769a861b91d3dd898,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13702014502]⟩,⟨2,0x106d39a4a3e45852f788,0x100102111100,[.raw 2 0x37df55f 10 0x1400135012c06012b02]⟩,⟨2,0x5cc2586364b478d26894,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2148ecad1a6f88640940,0x110101210001,[.raw 2 0x35dddfd 29 0x2d3e373c05392d370f3323300a2c02280a2310201019020f6419012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18036.length) := [(0xbe7017bb4be34984e20,13,48),(0xa4eee7f7a468dc8974fe,13,51),(0x17dc067a71122bd6efe8,13,55),(0x54048adf20e91781a0f4,14,66),(0xbc90c8454b60241e098,15,32),(0xb91d14056681517d2f0c,15,56),(0x14852309c3ec38a70f8b0,15,66),(0x136d3dbeae0710ef9f88,16,44),(0x4dbdad7e3c6fdedbd190,16,55),(0xec0e4ad85c9dacb8ae4c,17,53),(0xaf3ab862bcf8b5bd3a10,17,58),(0x12116281b7409d4117830,18,53),(0xfce6c2a168f38bc57f44,21,66),(0x12265cb626ff3671b7764,22,44),(0x2748c421dd319fb01914,22,53),(0x158d8717bdbf1f72049c,22,56),(0x12df541561a12ce566038,23,34),(0x110748cbd35d9c9ee27e6,23,51),(0x12d080da5935abe478d4,23,65),(0xd528bf602fb5c585468,24,38),(0x30ad203e47e74df39c8,24,39),(0xa518ff591c9c5145df8,24,40),(0xc178bfbdf6fc3ab07044,24,63),(0x97bca255e2382aa77a88,25,35),(0xf3036dfc8808c422d0b0,26,35),(0x396dad1cc4470593ab8,26,66),(0x8f2a202fc4ed5c985608,27,65),(0xc0b666e2f154e21089b8,28,53),(0xb651a21f662feff42d48,28,65),(0x1015f4801259dfbbe33a4,29,44),(0x817bc7d056b90ffec70c,30,55),(0x49c90b32a33fa2b6cb84,30,66),(0x8158c1da4bdbd2ac71f8,31,34),(0x1f03ce6c84d885175cd30,31,35),(0x12877b3add59dd4b59330,31,51),(0x77c387ae04d785b531dc,31,65),(0x8a55d081ef2b02977f08,31,66),(0xca3036ff066850536aac,32,44),(0x233a5c02866f07c915e0,33,51),(0x2e01fa3f95471fc6db70,33,53),(0xa1b4afee8f6abf5e67b8,33,54),(0x5884371711f6fe53d040,33,60),(0x9df158844f4b781cdfc,33,65),(0x151e0483a3300091f9dc4,33,66),(0xcf73d2de6e6a6fe3d2c,35,42),(0x20665fec47ec30eba294,36,38),(0x18bad80a4f9261fbe750,38,44),(0x8a8c2f72bc907a9ce02,38,62),(0x10ff3cc1d830e30be41a,38,65),(0x27920b68a297cd17108,38,66),(0xbe71aa0b7a965a93a2,39,44),(0x1aedf07c9b0a1ab1eca4,39,47),(0x171501c3f3b1aaba1102,39,65),(0x14a330a3520d4550ed55,40,51),(0x19367082e5099eba1074,40,57),(0x528d0eb53db067aed78,40,63),(0x95984116bb1723f8928,40,64),(0x14f019ac6290081efdaa,40,65),(0x1a9c5a12b0fed6a129fe,40,66),(0x83bb2115686e8fbd4bc,41,44),(0x14a3aa35ced087f23afa,41,65),(0x1076b3c242ba1c637412,41,66),(0x692f9fb1ed9ec0edb2a,42,62),(0x320ae4e577399c0a4ac,42,65),(0x377125ffc43cc786056,42,66),(0xe8eb65b69dfc9603ad78,47,47),(0x1a3b3af856eb2790f39f8,50,58),(0x11ac927ff7d4956eddecd,51,58),(0x12924f09dd0b16f146968,63,63)]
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
theorem conclusion : AffineWireTree.Solves t18036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18036

namespace W113Vega13.C00.N18037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x2c829e01ae8a0dd47bfc500,0x2000100111100,[.raw 2 0x3fdf55f 8 0x14502012b020b04]⟩,⟨2,0x406ef16504af12b2d795e6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04014502]⟩,⟨2,0x4a52aa1e2c0f6dbdc3cd52,0x1000100111200,[.raw 2 0x1fdf57f 29 0x14502694069347d30692e01e62d0526081e081c3a1b101a640e04dd17]⟩,⟨2,0xf423074827e458c0ec9e92,0x1100100111200,[.raw 2 0x17df57f 31 0x145020b045a4305415a4001b4385a33322e0226221b12181015380e039517]⟩,⟨2,0x2baffafdabc41d26237f68e,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x145024b3c643b02933003c22e642d062912280b2703c223461e320d05d517]⟩,⟨2,0x1b44818b3ceaa81819bd0b6,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x4c28fdf0ef827d09423324,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0x1de68414961c843f20e8552,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f022d3e373c05392d370f3323300a2c02280a2310201019020f6419]⟩,⟨2,0xfac4b488672910b6c8a9ac,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a020145013d013006]⟩,⟨2,0xe2e6b2339c0b7645c4c6ac,0x1101011020011,[.raw 2 0x1775ff5 12 0x13a020b040145013f013006]⟩,⟨2,0xc9a385f4c52a2d9375badc,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x8f3e47ae3ee6fa04431330,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020541193c053901280a1a0c181e0d]⟩,⟨2,0x68e9f6431a3eb05fa35bfc,0x10101020110,[.raw 2 0x3dddfd7 17 0x145013f013a023601330204020d013902]⟩,⟨2,0xc41d25294246ec5beb9e88,0x110101001120,[.raw 2 0x35ddf5f 12 0x1400136013506013a022204]⟩,⟨2,0xb92186b392a27a0845bc54,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x592673b3d6cf3b16831d2,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0xb7a947e39b53c7c266b272,0x10101001012,[.raw 2 0x3dddf77 14 0x141014001350601390132012c06]⟩,⟨2,0x8a438299339bdde7d4b5ec,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201450134013206]⟩,⟨2,0x9353156f95a81b2ae1af2,0x1001010111201,[.raw 2 0x1f7757d 23 0x5400f390a380a3705330a2306180211020e1913013602]⟩,⟨2,0x10dc90b1ca75a54af8243a8,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x44db93957207641b644960,0x20101000011,[.raw 2 0x3fddff5 30 0x1410214450a4223400a3e2d3923325a302d2f042646230a11260f01a019]⟩,⟨2,0x13ea042b8c9279df21ec79a,0x111001020011,[.raw 2 0x357dff5 10 0x130020145013d013a06]⟩,⟨2,0x1790632f761cb0969ece0e2,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a02220401400136013506]⟩,⟨2,0x4b0a833ebfcf6af3908c92,0x1120010001111,[.raw 2 0x17f7f55 38 0x1420202f745058a4403c241643f02933e06eb330b28182601fa2328191e1828166e1408fe1b]⟩,⟨2,0x154d8e1a7cb2a324b926fbe,0x1102111000,[.raw 2 0x3f5f57f 23 0x1430205450f420a3c0f380a35052c0419040f0c0e2813]⟩,⟨2,0xea038333c6479f55328a1e,0x1110010001121,[.raw 2 0x15f7f5d 21 0x14202014503440141013f013a0133012f04010311]⟩,⟨2,0x658bb7d353ef766fdaa85e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201400135012c06]⟩,⟨2,0x12fcd597a08f37d4861c7a2,0x1111010000211,[.raw 2 0x1577ff5 19 0x132020b0401450143014001380135012c020d]⟩,⟨2,0x3c15c3d0cf1bae814cafda,0x10100201110,[.raw 2 0x3ddff57 44 0x145013f013b01360133012f0222020f0a450f440541053e0a3a28390a380535142c01280a2308190e0e411b]⟩,⟨2,0x650e294b6cac46689734c,0x1001200110001,[.raw 2 0x1f7f5fd 22 0x14501440141013901320a0142013f013a013601340a]⟩,⟨2,0x3dc49195c6c25104a35ce8,0x1001200111001,[.raw 2 0x1f7f57d 18 0x1450143013c013901320a013d013a013606]⟩,⟨2,0x459e422c12af26742f3cfe,0x100101111200,[.raw 2 0x37dd57f 10 0x1400135012c06013202]⟩,⟨2,0x140a3e83b885ac7f25f1ee,0x1001011210001,[.raw 2 0x1f75dfd 27 0x145014401390138012b0a0145013d013b01360130012f0222020f]⟩,⟨2,0x726fab0014a0a5a4b7c00a,0x20101111000,[.raw 2 0x3fdd57f 12 0x13f01350133060132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18037.length) := [(0xdf4526970cf093f2c0a970,13,13),(0x6ac63daa67f30c2ea0bd4e4,13,14),(0xf25779eb49857bf4bfd44,13,18),(0x1b14e7bfb5a5d98f7183a60,13,25),(0x2715e02de6ebeddc0cb79a,14,39),(0x49417ed7bc03621be34798,15,15),(0x2a3dfef85e00811689c6fc,15,40),(0x22c94b654b4baba9f2add6,15,55),(0x24506f1e0c891f0a61c9a0,15,57),(0x1368998f4cf44382b3fdf8e,17,53),(0x20275096ebf7fa239705ba0,20,56),(0x10ef2d09717db70352e3cec,22,26),(0x1764af419a63b0faa8d8a4a,22,66),(0x13db527b38fe830d51603a8,24,25),(0x1639377406d8bdf386027bc,25,25),(0x428e53413b224586c53d622,27,65),(0x604c65d927b67f0f0491f8,29,32),(0x9d4787b91db8f5d227de08,29,68),(0x1de1abdfa47d32eca03176,30,64),(0xaed2acd297a58aeeb79a3c,31,32),(0x36d03c97870317c6cc942c,32,40),(0x3e147ea49047cd351857e,32,62),(0x13804e924cff4b46739ce8,33,40),(0xb428465aaafa62d46da7982,33,60),(0x7770ab759d04b960d252ca,35,41),(0x354a9c3c68517f0e573ace,35,42),(0x4421a0a386ac259c0e8212,38,47),(0x175e39a8d855757baac1216,38,52),(0xf25f2051d7cbf4c00dfaad,38,57),(0x320b606cc6e46bc9046547,38,60),(0xc3ef4e3a9e23b0196b963b,38,62),(0x20591469f9e07702c7677fb,38,65),(0x1139f72e893bcba058e14c,38,68),(0x1a95865ddfa48d1bd54e269,38,69),(0x2592389ac05a9595069ea8,39,44),(0xc49e678d4e1e9a05001c39,39,47),(0x44cc43aafc1786845a894e,39,48),(0xc13701e943916a61edf6,39,51),(0x4d1dbbe03d23808d70aede,39,54),(0xa35cc44019bd1c297c7e48,39,56),(0x7888cdabcf191709b4a8a1,39,64),(0xbb907e1d13541b3d005a30,40,56),(0xa841701ad17955a7b0759f,40,57),(0x1196e0f61ceed963db77ea4,40,64),(0xbb9226f7c5237b2cb345,40,66),(0x819d9c4f6cc48f6e2de5da,40,69),(0x72df6cc9a65f2bb47a4d4c,41,51),(0x10d1e135e351475df1bd28a,41,57),(0xea2c23251854c2e1726148,41,65),(0x109fd9b3eeb11dd6e855a13,41,67),(0x871cecc1ecea5c8f1ff520,41,68),(0x53b7a3362e402bd1f3c456,41,69),(0xa064b58c027365070d1181,42,46),(0x18273a0f19e1b9b5a17415,42,54),(0x1b7694a3b3270749b11b1b,42,56),(0x7a0299aab2bcf4c5be82f6,42,62),(0x615eac05bd521bf2df7c55,42,64),(0x44071864ae5204e53a20d4,42,69)]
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
theorem conclusion : AffineWireTree.Solves t18037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18037

namespace W113Vega13.C00.N18039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e7cb2f2edba776a4e88eca4,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x12c14031a982ce973bff7578,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020541193c053901280a1a0c181e0d]⟩,⟨2,0x1022aa26aacd036e79a4864,0x110101000210,[.raw 2 0x35ddff7 23 0x1360205400f390a380a3705330a2306180211020e1913]⟩,⟨2,0x14f9b4b1c7b0de3511a3c078,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x1efef76cddb338d1a1b00b0,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0x7d077d41310cf0fdfb5fff8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x23c1bada4a0c3987168be74,0x110101001120,[.raw 2 0x35ddf5f 12 0x1400136013506013a022204]⟩,⟨2,0x13eafcd8d45842d5b99e1890,0x1121001000011,[.raw 2 0x177dff5 8 0x14302013f020404]⟩,⟨2,0xd2783cf9d5f6fce9fb3ee5c,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a02220401400136013506]⟩,⟨2,0x2d52d50d84998bb299cf0b0,0x20110111100,[.raw 2 0x3fd755f 8 0x13f020404014302]⟩,⟨2,0x106aeabbcf053e1fd03e076c,0x20110101100,[.raw 2 0x3fd775f 25 0x13f020f4305370536053505330a30021a0218020f040d1915]⟩,⟨2,0x58124f85ced9c4c4016d1a8,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013f0135013206]⟩,⟨2,0x13c87ec252e2b56ce90153c,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13f020a4305350530052c0a23041a021904130a0b1913]⟩,⟨2,0x16664bab567f4785d9f97b60,0x1001010111102,[.raw 2 0x1f7755f 23 0x5400f390a380a3705330a2306180211020e1913013c02]⟩,⟨2,0x84485db5e9fcedddc86f64c,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020f412d3e283c05392d3732300a2c02280a2310201019020f6419]⟩,⟨2,0x5c792e32b369d152eff3344,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x5cb11d5bf97a847ee544020,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x13429d90c95606d991eb925c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201400135012c06]⟩,⟨2,0xc8b46c1fd99e6cf130c5c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xfccc31ccc3875c53a21658,0x1012010001111,[.raw 2 0x1df7f55 12 0x14001350132060142020b04]⟩,⟨2,0x157504ace04d2e6805151dac,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4852059fff597f46c9546d4,0x110101210001,[.raw 2 0x35dddfd 29 0xf412d3e283c05392d3732300a2c02280a2310201019020f6419012f02]⟩,⟨2,0x44e6d2092330a8b91873208,0x2101110000,[.raw 2 0x3fdd5ff 12 0x14202014001350132020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18039.length) := [(0x7c0065a3161a3ceac2c8c48,13,14),(0xdf9d8aefd9628fbdaceb9c8,13,18),(0x20798a6eee3e360fad950364,13,56),(0x1d2faf0bc4a825de00428f4c,13,64),(0x662307e8d5f6fafefa6b040,14,58),(0x1acbd8a503b5c253382349f0,15,55),(0x10d43904392ab2a227015570,16,44),(0xf91549f54c2553a450763b0,16,56),(0x6540100bc849e56cf4d73ee8,16,67),(0xa80030b606b4228c99119bc,19,67),(0x287275ce0edec217b2a5958,20,65),(0x1823e78787f027b836650e94,21,57),(0x2fbc8f47ec3c592b8e11590,24,38),(0x1c6506d6c36bde6399ca01c,24,62),(0x2d6f4fb8b75c81c9f96239c0,24,67),(0xeffe50cd8f4429ab30db840,25,64),(0x24395ac5575b58e410c78850,25,66),(0x7d80db24b9334a74dbd22230,26,35),(0xea01e26f1a4f9d49c4bbc80,26,56),(0x25751943154f6bbde55c7a28,26,57),(0x1077e0c5c679fce27d8c5e94,27,65),(0x2e44a87bf9e703b7ca1f9b88,28,53),(0xa5a3d22ce931b77c3237270,29,53),(0x2a3caa72df9d00cf074cbc60,29,65),(0x77f801c181b3c72056865050,29,67),(0x2b4d41e5698c8fa324c53950,30,56),(0x65edd72ce2b98e5e94d7c218,31,35),(0xd2872074bbdd08a6fe0c4a0,31,45),(0x26cb59040d33c8f2a3e89e70,31,60),(0x29be191d9b30a080d0ed630,31,62),(0x19fb5022b12c990f52686b0,32,32),(0x35780bdfeaf69f841783c40,32,33),(0x1bec2422c471c5afe91d35b0,32,48),(0x1579040c2a54eef144f49fec,32,52),(0x1783f27f8277ba40d3cf35fc,32,57),(0x2def1bc58cbb945021f980c,33,48),(0x131f6bf12d49f4e202170964,33,59),(0xaa552d64b94ff206f9e3980,33,60),(0x566ce7432ab6dd78537e428,33,65),(0x10b0c4e3b12acd2a21178c8,34,38),(0x8b2bf2f6f58e72901de0244,38,57),(0x8cbf406350170199f2b434,38,58),(0x7da7f765029e862b3f31ffc,38,65),(0x61394dc9d90faade9757a6,39,46),(0x8bcb4afde8037fa3ae7a0ca,39,47),(0x12efbd2cbfce1f1598dd3a0,39,54),(0x2c93b597c66fcc1ffceceb4,39,62),(0x8660bfdcb35a1b1c189860,39,65),(0x421b34484f77d217a1c2f48,40,51),(0x5d9c2b0d98f00c92e1864e2,40,57),(0x38df9595e3e0cbdb181d8ea,40,64),(0x55be4349bda83a7f38af9a6,40,65),(0x410e8b9fc7ec92448f826c8,41,56),(0x4e3bd4dda843b94959738f6,41,57),(0x163563d57d7341202f335ce,42,47),(0x27cdbe30056ec58fbba0332,42,57),(0x19fbf87fe4c5ece8db6cf82,42,62),(0x1978f909507166c42ecb7e,42,65),(0xc0b26bc6a4afd990be74930c,44,48),(0xb242a5214c908f48ef931614,45,64),(0x131d901b683e79b6f96903d2,48,52),(0x11e69a4e9d180f9485e4e2,50,50),(0x49baaba11bf6683ee77c4088,51,58),(0xe8f848bfedd9b512a789609,52,52),(0x41782ca578b70bf198cefb2,53,64),(0x126d155f10928ef40509b2a98,58,67),(0x5363fdcd0b91e5e59406f197,62,62),(0x5f81c4d20917907a2065e32f,63,63),(0x71c85cb3e5f46596eb97fc9f,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18039

namespace W113Vega13.C00.N18040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1d35ca34637990f43c486,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201400135012c06]⟩,⟨2,0x75a25e763adb82ce8236,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x85514123bd0b0fa1f32,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x18f32b57155fe6f64a024,0x1001010101120,[.raw 2 0x1f7775f 27 0x12f020a4305410f3c0537053605350a30021d021a020f040d1917]⟩,⟨2,0x4b8bf00567f001f012d0,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020f412d3e283c05392d3732300a2c02280a2310201019020f6419]⟩,⟨2,0x234f107adbfce83e14188,0x120111100,[.raw 2 0x3fdf55f 8 0x14302012b020b04]⟩,⟨2,0x4ce1bf04cd768f76bb50,0x100120111100,[.raw 2 0x37df55f 8 0x143020b04012b02]⟩,⟨2,0x637b996ac8d86cbba952,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0xb524381c31104d52b958,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0x3a5f3e11965464e3e74,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x11a985436aec27f2b5d10,0x110101000012,[.raw 2 0x35ddff7 23 0x13c0205400f390a380a3705330a2306180211020e1913]⟩,⟨2,0x327d53cdc3d12d984f6e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201400135012c06]⟩,⟨2,0x1194ac8df488817efaf0a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x12d2040ea48aa2ea8b1c,0x101101210000,[.raw 2 0x375ddff 31 0x142020b040a410a3b05390a38053705350a320a2f1423021a0216060f1919]⟩,⟨2,0x311d6d215d7887d57a86,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x32df511fd23bbaa70a44,0x110101000210,[.raw 2 0x35ddff7 23 0x1360205400f390a380a3705330a2306180211020e1913]⟩,⟨2,0x5af5d1a64101fa7901b4,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020541193c053901280a1a0c181e0d]⟩,⟨2,0x4e01ab7ae14c9b43d6ba,0x10101200110,[.raw 2 0x3dddfd7 29 0x54219410a360a320f2f0a2c0a220a2004190215021402102319013902]⟩,⟨2,0x411a25181604018dd5aa,0x110101001120,[.raw 2 0x35ddf5f 12 0x1400136013506013a022204]⟩,⟨2,0x4825a7dbd30eba0ccc4c,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a02220401400136013506]⟩,⟨2,0x53e3c75581e2e39297ca,0x210111100,[.raw 2 0x3ff755f 12 0x14302013c01350134023208]⟩,⟨2,0xf90e55092e75cda194da,0x111001020011,[.raw 2 0x357dff5 10 0x1300201430135013206]⟩,⟨2,0xb6a6cefe9c6531a85b26,0x10012000111,[.raw 2 0x3df7fd5 10 0x1380201350134013206]⟩,⟨2,0xaa49078fddf501424adc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3d3f6abf853c8105c544,0x1101010121001,[.raw 2 0x177777d 14 0x13902014301360135013301320a]⟩,⟨2,0xe468fe0ccb547806c676,0x110101210001,[.raw 2 0x35dddfd 29 0xf412d3e283c05392d3732300a2c02280a2310201019020f6419012f02]⟩,⟨2,0xa2892908707f73a286a,0x2101111000,[.raw 2 0x3fdd57f 12 0x14201400135060132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18040.length) := [(0x1aed48a0eb8384713f048,13,14),(0x2b403d51412e56412c2c,14,16),(0x3119ff215ae8158a5981e,14,45),(0x1cc8f71915486497317b4,14,62),(0x1596770056fd6b8ae8b58,15,45),(0x2b5d51d1ae2202bf27df6,15,55),(0x1ae00afb416c062e31af0,15,56),(0x17ccfc2af6def614d7064,15,62),(0x24dbf851639591478b3c8,15,64),(0x1c3f5ba5776c1ea2a69c2,16,55),(0x10a2b55c5e9803a7938ee,16,64),(0x2053df920deba3528b644,17,34),(0xe66cd4cb081359ae37ca,17,47),(0x4c4e0e9053d7f863d965a,17,53),(0xd5faa9a87f9f01445b54,18,34),(0x1fd61af0a60e41c27dfa,19,57),(0x1b43b2b66ddec830dc0e8,20,65),(0x490a2081043437d2bd09c,22,56),(0xaa1eabda2d657c27b718,22,67),(0x1dc0559ad629791423f94,24,24),(0x2cbda1a95b17bc62209c4,25,51),(0x1891d216a06494d38a46c,25,57),(0x33707359776acdd689764,26,35),(0xb3e464daec977f10af32,26,46),(0xcbe4942128bc34058dc,26,55),(0x233ac5dc7d098a4233538,26,57),(0x236cea1ed361fd7d0924c,27,65),(0xb3e8c2d9a89433111b5c,28,35),(0x55ceae9071df047c63d0,28,53),(0x2dd3aaf60260145080de,28,65),(0x50ebecfa529eb6484e9bc,29,44),(0x21132592359a134c10138,29,53),(0x1a8ed3fae152ffd75e082,29,65),(0x36bf028b11863de16254,30,35),(0x197e51e01d69d944de3c8,30,64),(0x203b71f95a70cab65ad6c,31,35),(0x88300a4ecc78b73499c4,32,32),(0x40efb41870437c25b3c02,32,67),(0x1cc71b1510957d198d176,33,48),(0x67b7c5561c6b8db1f3636,33,60),(0x9cff1a9438efcbccf420,35,39),(0x414422cb01c341bf8d52,35,40),(0x30765dad9f6a2903467e,35,41),(0x5211c68c991ab0508a9,38,45),(0x628855b0ae71b8f9aef3,38,57),(0xb8d418857628c40df7cc,38,60),(0xd348e1ae26df2d309e6,38,62),(0x87359eeee73366470c55,38,65),(0x2382ce047ff4b19289b8,38,67),(0x7ab00706f11f9263f0f3,39,47),(0x14b6b7c313f53c52d01b,40,56),(0x9ef85aceabf08ce08c14,40,57),(0x14d7a8a08461991b0239,40,64),(0x9fd229bbbef61d96be9d,40,65),(0x1ff9f315e52185be3522,41,57),(0x1001aa98c2e64fdb2c90,41,64),(0x5c2098ad5df13d4f53a3,42,47),(0x7fa44a9e9cd4f5aa40f,42,62),(0x6011b7ecb876fbe32aaa,42,65),(0x21c91c7d474292fc42e44,56,56),(0xf55f145fb714b4eb8bf3,56,64),(0x476612ef2e7516e025bad,62,62),(0x341fe194526102ed0c77,62,63),(0x15e40b75ca25230e2c51,63,63),(0x32cd29bc9f5aa9d2e090f,66,66)]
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
theorem conclusion : AffineWireTree.Solves t18040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18040

namespace W113Vega13.C00.N18042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d87a6500a9170c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0x88990d77bd6308,0x1001010201110,[.raw 2 0x1f77f57 42 0x12f0201fa4105d53e08e53c03903905d53706a03303902c0d292028019623038620461c01e61910b41b]⟩,⟨2,0x12fad4779e7471c,0x1020110101100,[.raw 2 0x1fd775f 8 0x13f020c04013002]⟩,⟨2,0x154cfbc43832340,0x110201000110,[.raw 2 0x35fdfd7 27 0x13602053f283c053b0f3905370533052b01280a1a021914182d17]⟩,⟨2,0x291dfcf9a23638,0x110201001110,[.raw 2 0x35fdf57 29 0x13602030423411440463c0f390a3723331e2e02280a2208192e184b17]⟩,⟨2,0xca4f646947c1bc,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,0x2277352c2e630,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x2fdf48d8a2ac914,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x820d46c11441d0,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0139013606013f02]⟩,⟨2,0xbca34c60c9a540,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x174a85604e7128,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x73401ec3415d40,0x2110010000111,[.raw 2 0x35f7fd5 6 0x14102013102]⟩,⟨2,0x222806a10295b18,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1a6d300413405e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3ca7b64a7d6e48,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013f02]⟩,⟨2,0xa354753e207f48,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xb697815cfafbb0,0x10120101100,[.raw 2 0x3ddf75f 10 0x13f02013a0139013606]⟩,⟨2,0x1b9c1664448e478,0x110101210001,[.raw 2 0x35dddfd 42 0x1fa4105d53e08e53c03903905d53706a03303902c0d292028019623038620461c01e61910b41b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18042.length) := [(0x316c167062f60d70,3,53),(0x9d9753174988534,3,55),(0x54bfd618db203f8,3,56),(0x59ceaf5c389bc,3,64),(0x3cc16785af62198,14,34),(0x41747e6b0fa27fc,14,51),(0x5764fb62dd67bcc,14,57),(0x789bea1e17116b4,14,58),(0x8b54739bef4874,14,62),(0x12a98455094e6ddc,14,63),(0x1b16a36ef8d442c,14,64),(0x62663e060789634,14,65),(0x63616c88c7613b0,17,58),(0xb9ca575a8cf41ec,17,64),(0x64cbb1d0c99bc18,17,65),(0x3ecb7978c707224,18,51),(0x52ee3f9673e1610,18,57),(0x9a8c8dca8bb3bb8,18,63),(0x14d175ee2346c4,21,57),(0x192732ebb69882c,22,57),(0x2a48a1893ba1ae4,22,64),(0x37efbc21679e338,22,65),(0xe8fd1368bbdec6,23,47),(0x665d471de7ebf90,24,35),(0x73b70f609e6b48e,24,47),(0x572cf1eee1da908,24,51),(0x87932d0d780e88,24,65),(0x333895bac7b6228,26,65),(0x6246d2a758135a8,31,35),(0x1019f1d22b8fdb8,31,51),(0x3b69005e786a510,31,65),(0x28f3557cad8fa20,32,59),(0x276760cd92437fc,32,60),(0x549acf4cd0276ec,33,65),(0xbbd334de852eea0,34,56),(0xfc36af0b8f88518,35,57),(0x867b7688b2a038,36,38),(0x2407c53faac8fc,38,46),(0x5065d111bdd7c8,38,57),(0x74d8447b02df78,38,58),(0x46ca1478130aa4,38,62),(0x11e1c505e49f90,38,63),(0x21beb2f039ee,39,57),(0x363a9397065a40,40,47),(0x39856ec27bdaf8,40,57),(0xf24471116cef8c,40,58),(0xa2f00c5a903e0,40,63),(0x1f6f55f29133da7,43,47),(0x38bacc9f5ff7bca,44,51),(0x99f1c92c0c6fd6e,44,59),(0x1d379e44c31f847,46,47),(0x60c943bfb52e24c,46,51),(0xecd950ee2bd9f18,46,64),(0x1cfff18e8ce23433,47,47),(0xd3b27dde0a39ca0,47,56),(0x1558ca229563895,47,64),(0xcc2fcd351cfc7fe,48,60),(0xffdb53111cafe4,50,58),(0x848473a607bb63c,50,64),(0x15cc65e5b5bfa3a0,51,56),(0x4c17b055ca613d0,51,57),(0x9819e1242524432,52,52),(0xb305625bc92a676,52,60),(0xbade41aec732310,53,55),(0x8539ae3fb8c271c,53,56),(0x12a1ae77ae38b02,53,59),(0x6e5cf9cdc75b3f6,54,54),(0xd37a5ef7eb8405e,55,63),(0x26574a32c704e68,55,65),(0x11b1f1cfd351b956,56,59),(0x3755a167267a6a,56,63),(0x7d9828074b3803c,56,65),(0x281de6e6bcca646,62,62),(0x1d2309dc7cf4534c,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18042

namespace W113Vega13.C00.N18045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x23d3b553b98f79a9adcde60,0x11021000011,[.raw 2 0x3d7dff5 8 0x143020142022404]⟩,⟨2,0x72a29818bc582efc18f7b8,0x11012000011,[.raw 2 0x3d77ff5 23 0x14302053805370f35052f052c02210411020f020e1913]⟩,⟨2,0x6d20693e5f9660137ee106,0x1100120111100,[.raw 2 0x17df55f 8 0x142022404014302]⟩,⟨2,0xccde4b298fa8e7a53860c,0x110101000120,[.raw 2 0x35ddfdf 10 0x13602013a0222020306]⟩,⟨2,0x1509a84b9889689b83b1f30,0x1001010201110,[.raw 2 0x1f77f57 36 0x12f020f4001b93e01c33c1939053801af372d330191300a2c07280a234620401902f71b]⟩,⟨2,0x12bc324544b6cedee635dca,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x53c795656848293898c38e,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x8c8b4a5750a07a26f207e4,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0x16595b9dd254c4842299006,0x110101000021,[.raw 2 0x35ddffd 8 0x13c02012f020404]⟩,⟨2,0x5ecf224fd712adc9cf904a,0x210101000011,[.raw 2 0x3dddff5 6 0x13c02014202]⟩,⟨2,0x6c5e5db4dedc1a63bbac40,0x11001020011,[.raw 2 0x3d7dff5 8 0x133020142022404]⟩,⟨2,0x80fb9d0493ce1474e06216,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4e90b28480d4d04dff8c8e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x6ba4c1ed7aed0996556f0,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0x12be72da0069177e17a666,0x1001012111100,[.raw 2 0x1f7755f 10 0x1420138013106013c02]⟩,⟨2,0x767810df20e812b670188a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x19fafa273f0d7a1d3dcc3c,0x1102111000,[.raw 2 0x3f5f57f 10 0x1410201350132012d06]⟩,⟨2,0x65b5410b914c77d0b78fe6,0x101102111000,[.raw 2 0x375f57f 10 0x1340201380135013206]⟩,⟨2,0x3871d5a6ee98d0b0eb3752,0x21001010011,[.raw 2 0x3f7ddf5 10 0x13302013d0135013206]⟩,⟨2,0x4516ec53d8a943e78aa8,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x14101400132060142013b013806]⟩,⟨2,0x57fbb10ccaba60e9b5fa90,0x10012000111,[.raw 2 0x3df7fd5 10 0x1380201350134013206]⟩,⟨2,0x77cd1401be40bac2bd1202,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0xd031e0e159cb84a4c9fec0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xda3382ac1f6ab4e796e76,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x268ec713f413aff08064f4,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13202013f0135013006]⟩,⟨2,0x6fe0c5f1d6aaf8ed93828e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x62990c54fe4f4341d9e07a,0x2101111000,[.raw 2 0x3fdd57f 8 0x141020132020b04]⟩,⟨2,0x26fe200aeaa743ff856892,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18045.length) := [(0xa2904ec4fe815b8f740f74,13,14),(0xc8d4b99312930f1f0f6298,14,56),(0x2e97e3f0f258ba2a44ae3a8,14,58),(0xad529426cd4a1f59e051cc,15,15),(0x91c6c3cbccfeadda2c6c64,15,33),(0x13a62bf04949d83a17bea04,15,55),(0x185428fc3298833c477ad9c,15,57),(0x20ef0a378aeff307535eb2c,16,55),(0x62aae02f5e91328c93f55a,17,64),(0x1a73c6054765c41b7d438c4,18,53),(0xf68d92198f296ec441b79a,20,64),(0x1d6ebe6ce3b3ad94ca6edf6,22,53),(0x41d13a76f6b4195ed076748,22,56),(0x4f6aea715a2fcafe82d9cec,23,51),(0x8114b10fd007688308398,24,40),(0x220beb51599761c15667adc,24,57),(0x1f0bb1b01bfee66fb95e02c,24,62),(0x40e87d13aefe5685e3f5be6,24,64),(0x21e0c1e64d4f983e1ff211a,25,50),(0x353786d68401d76b0eaee34,25,51),(0x116f12ffe71158a3525e86,25,55),(0x40e7d4f4eb699739780ca40,26,35),(0x3a34198f5f99d94c50cd2ae,26,57),(0x186164c7197b742575ca0fa,26,66),(0x6c7403d4bcd69c220c7d7a,27,62),(0x1c4e2c4f71948cf1a6f562a,28,57),(0x34f88f7f938ec2e7e8ba940,28,64),(0x1cba7003a97ad1d1104573c,29,64),(0x9c201bdc8f9e043339fa0c,31,48),(0x102c216c2201d1b6338928a,31,50),(0x4328068cf471afc3486368,31,51),(0xfa9f11a13394542666dcbe,31,60),(0xcd747008e7ade84f64fd74,31,62),(0x152495fce1d356f9a56150,32,33),(0x1f602539e2c1c7bc2648d82,32,55),(0x305669287885c13e6c448b8,32,56),(0x7f9dce520fb29a3f3cef04,32,59),(0x667ec514e9e726187ac8e0,33,33),(0xdba426c0440755166d1852,33,48),(0x1ac2176a52ed9bedeba760c,33,59),(0xd8c2004d524e0be2dce624,33,60),(0x13e86b135c67764f0543a8,36,38),(0x15642539344ec77714c808,36,40),(0xd79030ca1ce5fd5ef53788,38,60),(0x2a8d79f6a63744aec025ee,38,64),(0x1f9da10abd4c0eed936714,39,46),(0x6af437de96c78fd415a5d5,39,47),(0x1d6baa577b0d27e1223ae2,39,56),(0x329e02515bc0be14164c4a,40,56),(0x3af2599670dd17b181eb7c,40,57),(0x1719ec125391d28a7f4d4e,40,58),(0x1e39d1720462c04efc3a8a,40,59),(0x47971d3ec94988c7515255,40,63),(0x3706bf73f4a6ff2dd020e0,41,60),(0x196c51d13b16a7850d5e7,42,56),(0x1d510fa7534c5acdedea648,46,46),(0xf529f2e5628d50d6064974,47,47),(0x69e29a1d6f27fcec006f4d,49,64),(0x47d5151346960c54e2fa559,51,64),(0x11e15e1a7827b06c51d0e66,53,55),(0x5dd2e50eeb5247596bec9a,62,62),(0x44fffbd5ba6b4648e55ac98,63,63),(0x49d1cbc1435fe790a21912f,65,65),(0x36acfaab4a95d0313452a90,66,66)]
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
theorem conclusion : AffineWireTree.Solves t18045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18045

namespace W113Vega13.C00.N18046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x1255dc14ed6937f56a65382,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02014302]⟩,⟨2,0x81cbca72070b3a4ae8b1e4,0x11011020011,[.raw 2 0x3d75ff5 10 0x13f013a013006014302]⟩,⟨2,0x96e9f4ad5e70b75b5c6d04,0x11011000211,[.raw 2 0x3d75ff5 21 0x541053f05380a33052e021f0218060e1411014302]⟩,⟨2,0xd6baf55f7d1786026cefb8,0x2100100111100,[.raw 2 0x37df55f 6 0x14302012b02]⟩,⟨2,0x3c5cd9df11aea2c702022,0x1100100121100,[.raw 2 0x17df75f 10 0x14302013f013a013006]⟩,⟨2,0xc0b0daa3d0ee892cbe309c,0x1100100111200,[.raw 2 0x17df57f 21 0x143020541053f05380a33052e021f0218060e1411]⟩,⟨2,0xf4aa29468972c6a81c463c,0x1100200111100,[.raw 2 0x17ff55f 25 0x143020f3f0a3c053b0a3a0534052e0f2b041d021b04181915]⟩,⟨2,0xacada5d3e95358361f4b32,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020143013f013006]⟩,⟨2,0xa87ae1ea3a0402361edfc8,0x110201000110,[.raw 2 0x35fdfd7 27 0x13602053f233c0a3b0f390537053305320128081a041914182d17]⟩,⟨2,0x80c2d48e6f323e4b7e84da,0x110101000120,[.raw 2 0x35ddfdf 21 0x136020143013f013b023a01390133012f02220211]⟩,⟨2,0x13f1d79ee8f3dc883444ad8,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013a022204]⟩,⟨2,0x11bf370265431ea559bf93a,0x1000110121100,[.raw 2 0x1fd775f 10 0x143013f013a06013002]⟩,⟨2,0x146dbda606c653c8bf3a852,0x110101000021,[.raw 2 0x35ddffd 8 0x13c02012f020404]⟩,⟨2,0xbd3c4e947604a386915ccc,0x210101000011,[.raw 2 0x3dddff5 6 0x13c02014202]⟩,⟨2,0x1b764462185e8947b891da6,0x1001010201110,[.raw 2 0x1f77f57 36 0x12f020f4001b93e01c33c1939053801af372d330191300a2c07280a234620401902f71b]⟩,⟨2,0x11eeffc3bf8f51de323d278,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c020404]⟩,⟨2,0xc5d2426b0c5f3c52ada512,0x120100111100,[.raw 2 0x37df55f 10 0x143013f013006012b02]⟩,⟨2,0x1065927390d0f816bab04a4,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x3d4f41a8142320b86a1c70,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13f020a40053c0a30052f0a23041a02130212020e1413]⟩,⟨2,0x1b0f4f67a26787f1614f004,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x7acd8215eac01963446ed6,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0x1750b8f48c381c0898878a2,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a020143013f013006]⟩,⟨2,0xb9e649ef04e3450a14b7be,0x111001020011,[.raw 2 0x357dff5 10 0x130020143013f013a06]⟩,⟨2,0x1ec67c5d9f56b14fd61e51e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201430141013206]⟩,⟨2,0xe089650cad08065f094dbc,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0xaa93a07ed333f3c5064bfe,0x1001010111201,[.raw 2 0x1f7757d 17 0x14201410139013801370132020d013602]⟩,⟨2,0xf2388e58f53c2efebfdf44,0x1102111000,[.raw 2 0x3f5f57f 23 0x141020a43053c053914380a3505320210060e020d1913]⟩,⟨2,0x4280ac375b1e90796d9cee,0x1000210111100,[.raw 2 0x1ff755f 14 0x143013f013a06013c0134013206]⟩,⟨2,0x300149071d2c748ed409f4,0x1101011200011,[.raw 2 0x1775ff5 35 0x324001af3c7d3964351934642f7d2e192d0228032732193c0e02ac190143013f013306]⟩,⟨2,0xe646b91179dd99fb916010,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x8e1e6a7f860f991873a3a6,0x100102111100,[.raw 2 0x37df55f 17 0x14301420141013b0138012c020d012b02]⟩,⟨2,0x70795c51fcf92a8d5cf12,0x10100211100,[.raw 2 0x3ddfd5f 35 0x143013f013306324001af3c7d3964351934642f7d2e192d0228032732193c0e02ac19]⟩,⟨2,0x2e48db28a5d68be84b9d06,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x122861544f4d51606e03c62,0x1011010000211,[.raw 2 0x1d77ff5 17 0x13202014301420141013b0138012c020d]⟩,⟨2,0x31086b1a4e26188d70b22c,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04014102]⟩,⟨2,0x1814bada8e2e6ef84532d9a,0x2101111000,[.raw 2 0x3fdd57f 8 0x141020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18046.length) := [(0xb63c8e110aaea5b0c6c5a4,13,13),(0x519d61ef2bf0fbf46db78f8,13,14),(0x558dfc0a55e46763d5c8cde,15,55),(0x1d28bae1c61b59c769afe80,15,57),(0x2d28dcd46972915791eef36,15,67),(0xebafb484350d5128659150,16,55),(0x3093279332250b6f370b8f6,17,64),(0x6b5f3229931aca619fd5da,20,46),(0x170c4a61af3537d55993a8e,22,47),(0xc3ad44c50ca4f47daf32bc4,22,56),(0x2a2211871f672f1e105b9f0,23,35),(0x39edde3af348670e005a194,23,51),(0x4779f1941f9afda9963be04,24,35),(0x7b735923c836a8a6de5048,24,38),(0x32b546330cfa0c3564de306,24,62),(0x4865fcf71ba03eecd9dd78,24,64),(0x12af785830e11f37adb2cc,25,43),(0x58847568793480bc53688a,25,47),(0x1d6a1663a30ee93d54cf214,25,50),(0x2ec675476e695d0026cdade,25,51),(0xdd39a33415711b5512699ae,26,57),(0x6668b2de94e61cf7ec1d506,27,60),(0x2a1de940497dfacade94b9c,29,64),(0x10e787ace43fe30998d77f0,31,56),(0x41f40e4c737468905e2a470,31,60),(0x740a99fd2aaadba25ebc44,31,62),(0x121a875d5621794fc81c7b8,32,33),(0x4c3a9b9c285461ae6b0afd0,33,59),(0x2ad7b67e945ee5ab0724320,33,60),(0xcb3cd4bdee81e104e29582,38,57),(0x2931cdf279673b6820b42c,38,59),(0x280b3f75fcdc962579d4b65,38,60),(0xcb559bd665159bbe52d141,38,63),(0x5a0b7b9966b94646733a17,38,67),(0x1468ff6e73bab69ecb05d22,39,47),(0x63d76fa73148a11e7cc64a,39,51),(0x3f9bb5437fa7f42260767b,39,55),(0x20488c028889c71f42a046,39,56),(0x12555cb886ae00fdeb435,40,40),(0x8cb9274f478a341a5d8aa9,40,51),(0x278acc02824010a7ba0c3e,40,56),(0x793153ce739e42ceb8336a,40,57),(0x145d3bb9335dd0204d217c,40,58),(0x307055926c0bf08ea9fd51,40,59),(0x6f1953ef06e3e500076ed5,40,60),(0xad1028f1500b6448325aed,40,63),(0x22cbf3f9c90335ce32a3d2,41,46),(0xb3c85dbe505cd74f441f80,41,51),(0x1d13925f2c45bd086c5e4f,41,56),(0x22523eb4edc1526002070f,41,57),(0x5616f0e617f7bf4601699b,41,65),(0x7eaac5234c102b4f525cea,42,46),(0xa4c6a1bf0e795e45331f1,42,56),(0x231a299e11b5570677296d,42,63),(0x6eb7c8386a3b6a3e755cca7,63,63),(0x66ae72b0fd710bc9ed385cb,65,65)]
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
theorem conclusion : AffineWireTree.Solves t18046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18046

namespace W113Vega13.C00.N18048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2451c5d063a45f3e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x114b3a7a8b0d279a,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013c02]⟩,⟨2,0x10d5f1c052cba24e,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020542193c053901280a1a0c181e0d]⟩,⟨2,0x6ce610c65ae87c8,0x110101000120,[.raw 2 0x35ddfdf 10 0x13602013a0222020306]⟩,⟨2,0x1a4882e87b5298e,0x1001010111021,[.raw 2 0x1f7757d 10 0x13a0222020306013602]⟩,⟨2,0x2ebef449793dbc6,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x101779b085f7d632,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020404012f02]⟩,⟨2,0x156903f27f5b7700,0x20110101100,[.raw 2 0x3fd775f 25 0x13f020f43144005330f3214300221021a0218020f020d2315]⟩,⟨2,0x10d2159ff90c5868,0x1121001010011,[.raw 2 0x177ddf5 25 0xf43144005330f3214300221021a0218020f020d2315013f02]⟩,⟨2,0x4f5639cc4328856,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x251fec6a6afcc656,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xc28ba54d6dc7d22,0x110101210001,[.raw 2 0x35dddfd 36 0x2d420f4001b93e01963c1939053801af3701be300a2c07280a234620401902f71b012f02]⟩,⟨2,0xfd75ccfeb154728,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xd8950bdede6848,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18048.length) := [(0xbd58e375f92f4464,1,67),(0x69766b36d4d9ef8,11,32),(0x6cdc5df3a9a4408,13,24),(0xf24869c9ef57d74,14,51),(0x47ba5deae06fd030,14,58),(0x214226a3c70d04fe,14,62),(0x117cad78b4dcbc58,14,63),(0x227b78f18a85dc60,15,55),(0x2f3e14ce6af12196,15,67),(0x305ba11098890636,16,56),(0xaeb50b43eb5a7a0,16,67),(0x36843c8f2eeb33b8,21,57),(0xae8ca2b005a1160,22,57),(0x104fffd029ab338c,24,24),(0x21e6bf5b0da129a0,24,47),(0x2088d6c9d37dac54,24,62),(0x43d8945f8664442,24,63),(0xa9bbfe1f8e80bf26,24,64),(0x8988f15ef3b3fb4,25,57),(0x197ecea20c0aa284,26,35),(0x13d9b31514e3f1a6,26,56),(0x15ec06e9c00b0a38,27,66),(0x12cdf66ee329a0f8,28,57),(0xa0c865c07feb2d0,30,57),(0x959a54b2ccdc8fd0,31,35),(0x2314a99c42adbde8,31,66),(0x16abd95c6797a5f4,32,44),(0xc2ac0bb363c6d04,32,57),(0x74d8fa71c404e3c6,32,59),(0x16c875024431c8d4,33,44),(0x334eaa191ec2b5c4,33,57),(0xcf833803ac010dca,34,44),(0x3e40543a47a5af06,34,55),(0xb0a759414d3eefa,34,64),(0x93a32f065d55793a,35,44),(0x52750133836ed9a6,35,46),(0x1bf379d174789c30,35,47),(0x76112e0c7f834398,35,53),(0x13c844a063ca8757a,36,67),(0x44af601208b9858,38,47),(0xb3a3c8188023566,38,57),(0xde59377f55bff9,38,58),(0x353e44972df3b28,38,66),(0x717a6048a428c85,39,62),(0x31ab59dfaad5cf0,39,66),(0x432c56a3f6a48dd,40,47),(0x3ddaa61f3bc1a95,40,58),(0x3ce45d1ae0327eb,40,62),(0xb91af1eb1ff11,40,66),(0x155fe1844d1d19a,41,57),(0x16da6a66357f2,42,66),(0x4ce0e48fa4b7048,43,63),(0x3992457047a2bc5,44,48),(0x4fa1dfefb6a70ed7,44,54),(0x31f7444160fed3fa,44,59),(0x479d9cb2df650ce8,44,60),(0x1308c71edf4f811c,46,56),(0x1d8466d72a00caee,46,62),(0x2815fce690c18b10,46,64),(0x125d2112ead3e2570,47,47),(0x98c276415f78f36c,50,58),(0x2e710368b98c90f,50,63),(0x20f03a4064217303,51,56),(0xf26122ac2d0bc3c7,51,64),(0xc1f65be73990509e,51,65),(0x17ef439510062de1,53,55),(0xd6d00ee69b59f01e,54,54),(0x3f2109dbb26cc265,54,55),(0xedd5cf20781591f,54,60),(0x10c5a5f6afc649c3,54,67),(0x3901adfe30d988bd,55,59),(0xfcb15d06831629ee,56,63),(0xe4e823107ed04f4c,58,67),(0x109a4a9e1f8c50f2,62,65),(0x25e697f513fc709,62,66),(0x7b2e44cb97f931bf,63,63),(0x5c625c0181e8db07,64,65),(0x46bf2dbc1bd1046f,65,65)]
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
theorem conclusion : AffineWireTree.Solves t18048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18048

namespace W113Vega13.C00.N18049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1dc0b4c5e0ff5324d4a44a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1fc3966eac2930c6bbbf1c,0x120111100,[.raw 2 0x3fdf55f 10 0x143020304012b020b04]⟩,⟨2,0x69fcfba87e16c44bb728a,0x1001010101120,[.raw 2 0x1f7775f 25 0x12f02054305420a3c053505300221021d021a020f020d1415]⟩,⟨2,0x21053c845c79bfc39da7b8,0x1001010201110,[.raw 2 0x1f77f57 42 0x12f0204d84301af4204d83e0cd93c03a9380cd9370bdc3004d82c2e2954280e8823039a20321c1e8a1b]⟩,⟨2,0xdbc7fd841f64cef372c78,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xc76d375c24b82faf00018,0x20110101100,[.raw 2 0x3fd775f 10 0x13f0201350132013006]⟩,⟨2,0x4fe602425c3dea07a82b4,0x1102111000,[.raw 2 0x3f5f57f 10 0x1410201350132012d06]⟩,⟨2,0x14ba013ebf9b571c8dcbac,0x111001020011,[.raw 2 0x357dff5 12 0x13002014301350132020308]⟩,⟨2,0x97a010e44638f5518c1ca,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1410140013206012d020304]⟩,⟨2,0x429401a75d1dbeaaef5d4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x6c72403cacb2b8494e366,0x110101010021,[.raw 2 0x35dddfd 25 0x54305420a3c053505300221021d021a020f020d1415012f02]⟩,⟨2,0x1e9ce4ad2dce75648d7b8,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350132013006013f02]⟩,⟨2,0x2cd01ce2ad3d0bf8d7a86,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013a022204]⟩,⟨2,0x1c180d3814d0f6a57d172,0x110201000110,[.raw 2 0x35fdfd7 17 0x136020542193c053901280a1a0c181e0d]⟩,⟨2,0x595432b2eab36bbab5d80,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1340bd5211d802aa6e5cb0,0x110101000021,[.raw 2 0x35ddffd 25 0x13c020543053505330530142f0221021a0218020f020d1415]⟩,⟨2,0x9204119ccd60e5f0b9942,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013d02]⟩,⟨2,0x24d648c43a220fdb56d00,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020b04013f02]⟩,⟨2,0xadb07b4ed11de6fe1afc8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x4011f9035fec931429a86,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13202013f0135013006]⟩,⟨2,0x13953783c357c62e085b12,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x8f2c1a4301d11dfdd076,0x10012000111,[.raw 2 0x3df7fd5 10 0x1380201350134013206]⟩,⟨2,0x7f0aa1bc91a90105a02fa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xa074f94a6d3b70f4c45f4,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222040136020304]⟩,⟨2,0x56efac08e70b781b561d0,0x10101200110,[.raw 2 0x3dddfd7 31 0x54314420a400f3605330a2f052e052c08200219041602150414231b013902]⟩,⟨2,0x7aacd576aaaeffc3e9f9e,0x1101010121001,[.raw 2 0x177777d 16 0x139020143013601350133013202030c]⟩,⟨2,0x102b74848ec9e07ab4214,0x1000210111100,[.raw 2 0x1ff755f 16 0x14301350132020308013c0134013206]⟩,⟨2,0x33e91903ec9ff19904fa6,0x10120101100,[.raw 2 0x3ddf75f 8 0x13f02013a020b04]⟩,⟨2,0x3ac039540ba11c5abff24,0x110101210001,[.raw 2 0x35dddfd 42 0x4d84301af4204d83e0cd93c03a9380cd9370bdc3004d82c2e2954280e8823039a20321c1e8a1b012f02]⟩,⟨2,0xdce88fd87b2eb1af3b64,0x2101111000,[.raw 2 0x3fdd57f 8 0x141020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18049.length) := [(0x1f955d98cc86c19c0c50e0,13,14),(0x385bbc19628428469ba50,14,16),(0x2306bc203605a884f4df94,14,45),(0xa52a703ae258bd12018b2,14,62),(0x6d0f97eeb67126224f5ec,15,45),(0x232338ec5481fb2fa0bd44,15,55),(0x311239b4b09cb4aa835b3e,15,56),(0x1ea88cf160ed8492b2322,15,57),(0x106a0583890a3687770d54,16,46),(0x1836eef0e4340f5cceba6e,16,50),(0x122e9c35610124cbdfb6a,16,56),(0x22ac2610659cd038cbc7ac,17,47),(0x1e681ad24322b99623b8a,17,57),(0x3cd411dcc076572f61d0b6,17,64),(0x6644d2619c08d2342434e,17,67),(0x15e2aea3bc0ace0a694e7c,18,64),(0x43c75ecec48714746b6f4,19,51),(0xa0c3695b51ba67b157500,22,56),(0x2fbdcba2ab90ddd97674f2,22,67),(0x6d0d85a45cfebf260248ac,24,64),(0x24370f8454992df924843a,24,67),(0xf988f02022ab140ae84d4,25,46),(0x1e8d5dfe959cbd7e6b0b4a,25,47),(0x5740b8b4be5c6a0f12db14,25,51),(0x162cead2ba3e9db06ccc70,26,55),(0x3817f553f95f2fce2aec44,26,57),(0xe48bda61b291c91dad8d6,27,54),(0x76f291c651a3cf20df0ce,27,66),(0x37e1c686c522379512bab8,28,67),(0xf143d0773b0e38d1b7090,29,51),(0x37205ac3a435203c9b6ea4,29,64),(0x23c9d88b0a68b5dbd8c6ce,29,66),(0xd42a6522547a2b2e99918,29,67),(0xe8cee5c20cbe88ac0d65a,31,50),(0x82f12a1b74022db9cb82e,31,56),(0x1e2a3e7c7bed85a1d7cba8,32,32),(0x4dfdb1e6ce6bc2d7d48376,32,59),(0x18cee0b2ee633e3791f1da,32,61),(0x3d750594668647dd74f4c4,32,67),(0x3d245d02a3b45c35929bfe,33,59),(0x6880d9b4f55a12a6196b0,33,60),(0xc95cbd9d2cf37f49dc4b4,38,57),(0xd5a0f5cac5ded27062ce,38,62),(0xfd1d0911067f62c2f4fab,38,66),(0x26178b2537f6e2f40e62a,38,67),(0x8b0fa1babfe98633ca4aa,39,47),(0x1ef565ee0d90aa02f9495,39,56),(0x32b40d944f9059b46d60e,39,57),(0x3acb6f9c0146b3c87f90b,40,56),(0xfb80071fce3898032862f,40,57),(0xc4031fd06116280dccdc4,40,66),(0x2004936dadee85b5023e9,41,46),(0x1cef35888cd17ef837994,41,57),(0x4e3751c92a74ce54611a3,42,47),(0x6f204a42d778a321fc4,42,50),(0x81f2dfa045a72f6a062a3,42,66),(0x84938dc1b0fefd02426,42,67),(0x4fb0e133d09a6b9f494c89,50,56),(0x117e875d30082eaecd5ea4,55,55),(0x24246b911673c0438d80ce,62,62),(0x23ba74e3734a04c760010c,63,63),(0x3072b57adc24b4c3671eb0,65,65)]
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
theorem conclusion : AffineWireTree.Solves t18049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18049

namespace W113Vega13.C00.N18050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e28b,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,0x21009,0x110101000210,[.raw 2 0x35ddff7 23 0x13602053a193914380a370a330532052f061804111e13]⟩,⟨2,8470,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,0x25267,0x1120110101100,[.raw 2 0x17d775f 27 0x1e3a0a3905380a350f2b142406180410040f060e0a072817013302]⟩,⟨2,95560,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,34837,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,47120,0x1001010111201,[.raw 2 0x1f7757d 23 0x53a193914380a370a330532052f061804111e13013602]⟩,⟨2,0x1e3f9,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x25281,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020404]⟩,⟨2,66583,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,57500,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,2965,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f02013a01390133012c012b02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18050.length) := [(2227,0,0),(2460,0,1),(2910,0,2),(3283,0,3),(4346,0,4),(3054,0,5),(4133,0,6),(3382,0,7),(3719,0,8),(4026,0,9),(4026,0,10),(3529,0,11),(1092,0,12),(1674,1,1),(3179,1,2),(3742,1,3),(3632,1,4),(3841,1,5),(3777,1,6),(2854,1,7),(4146,1,8),(4037,1,9),(2862,1,10),(2807,1,11),(3965,1,12),(1693,2,2),(3259,2,3),(2652,2,4),(3893,2,5),(3479,2,6),(3493,2,7),(3708,2,8),(4721,2,9),(3411,2,10),(2609,2,11),(3433,2,12),(1992,3,3),(3558,3,4),(3916,3,5),(3588,3,6),(3425,3,7),(3249,3,8),(2678,3,9),(3260,3,10),(3012,3,11),(3842,3,12),(0xf471a,3,13),(0x64603,3,24),(0x1b4a52,3,34),(30172,3,35),(0x194a04,3,53),(1321,4,4),(3992,4,5),(3675,4,6),(3852,4,7),(2745,4,8),(1864,4,9),(4264,4,10),(3407,4,11),(4096,4,12),(1748,5,5),(3359,5,6),(3411,5,7),(3331,5,8),(3272,5,9),(2981,5,10),(3315,5,11),(3472,5,12),(1665,6,6),(3731,6,7),(2956,6,8),(2071,6,9),(3795,6,10),(3846,6,11),(3777,6,12),(1668,7,7),(3744,7,8),(4819,7,9),(3436,7,10),(2921,7,11),(1913,7,12),(71677,7,18),(0x69719,7,55),(0xbffde,7,56),(1529,8,8),(2533,8,9),(3676,8,10),(4362,8,11),(4987,8,12),(1593,9,9),(4141,9,10),(3863,9,11),(4674,9,12),(1816,10,10),(3691,10,11),(1693,10,12),(1853,11,11),(3843,11,12),(0x144f62,11,51),(2603,12,12),(0x326ef,13,46),(2240,14,46),(0x3b4f5,15,57),(0x30f39,16,56),(0x9da04,17,36),(56493,18,29),(0x3390b,18,36),(0x53def,18,47),(0x3bb56,20,58),(0xb0fe6,24,34),(0x10dce0,24,36),(0x35100,24,43),(0x61979,24,46),(8585,24,47),(0x4d7c8,24,51),(89967,24,53),(0x1b757,24,54),(0x46c4a,24,58),(8254,26,58),(0x2648e,29,44),(0x32d18,29,53),(0xc5cf6,29,56),(0x3db47,30,58),(0x55517,31,51),(0x70303,31,58),(0x26f17,33,58),(0x105bd6,34,53),(0x63f1b,34,56),(0x9daac,34,57),(54955,35,46),(0xa93c5,36,44),(0x127dbe,36,51),(0x2c9ef3,36,53),(0x3a7a1,36,55),(0x5129be,36,56),(0xb55c2,36,57),(0x3fdf9b,36,58),(2719,38,46),(6719,40,53),(94589,44,46),(0xbad15,44,58),(0x97d03,46,51),(0x195e7,46,53),(0xaae36,46,58),(0xd1a28,47,47),(0x18abd,47,49),(0x14007e,47,53),(0x1d803,47,55),(0x2da011,47,56),(0x148bfd,47,57),(0xdce47,47,58),(0x74851,49,58),(0x6b1b5,50,57),(20591,51,52),(0x37d1f,51,53),(84478,51,54),(0x61dfd,52,53),(54424,52,58),(0x30c49,54,57),(0x10300f,55,57),(0x5c0d1,55,58),(0x438f3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(281,![7,13,30,15,40,-19,-12,-1,-17,-18,-1,8,-13]),(748,![8,15,33,-4,29,-27,-11,13,-7,-3,-15,40,-32]),(511,![10,1,-5,29,29,15,10,4,-20,-40,0,-33,-28]),(574,![22,19,24,-8,-40,6,-30,38,-38,-31,21,0,26]),(15195,![2,4,3,-1,3,-3,-4,-2,0,-2,-1,3,1]),(518,![4,-16,7,9,30,4,-12,13,9,-34,-2,-40,0]),(1429,![27,-23,-31,-4,36,-18,27,-18,18,-6,11,25,-40]),(538,![36,-7,22,-15,-19,-6,-19,37,-29,7,27,-5,-40])]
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
theorem conclusion : AffineWireTree.Solves t18050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18050

namespace W113Vega13.C00.N18054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x33f32,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1569,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x254cc,0x110101000120,[.raw 2 0x35ddfdf 10 0x13602013a0222020706]⟩,⟨2,21666,0x110201000110,[.raw 2 0x35fdfd7 32 0x136021e3b463a05382332282e06280196240182220e1f021d041a2a18019619]⟩,⟨2,0x2fec1,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x29a77,0x101001020011,[.raw 2 0x377dff5 23 0x13b0205330532052b14240a2302200418040f0a030f13]⟩,⟨2,68874,0x101001010021,[.raw 2 0x377ddfd 23 0x13b0205330a2f052b1e240220021602140210020f1413]⟩,⟨2,10858,0x1001010111021,[.raw 2 0x1f7757d 10 0x13a0222020706013602]⟩,⟨2,64864,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,42489,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,57212,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18054.length) := [(14360,0,0),(28754,0,1),(28822,0,2),(28679,0,3),(28713,0,4),(28716,0,5),(28669,0,6),(28756,0,7),(28687,0,8),(28734,0,9),(28726,0,10),(28703,0,11),(28544,0,12),(0x7be1c,0,24),(13862,1,1),(27928,1,2),(28994,1,3),(29095,1,4),(28646,1,5),(29137,1,6),(28798,1,7),(29195,1,8),(28870,1,9),(29278,1,10),(29231,1,11),(28480,1,12),(13841,2,2),(28968,2,3),(28949,2,4),(28569,2,5),(29094,2,6),(28850,2,7),(29153,2,8),(28746,2,9),(29090,2,10),(29189,2,11),(29312,2,12),(0x175068,3,3),(28502,3,4),(28709,3,5),(28545,3,6),(28838,3,7),(28632,3,8),(28672,3,9),(28576,3,10),(28683,3,11),(28644,3,12),(0x1c582,3,13),(0x24f3e,3,15),(60729,3,16),(0x84e710,3,35),(0xb742aa,3,36),(42571,3,45),(0x54c31,3,51),(0x9f8f9,3,53),(14344,4,4),(28804,4,5),(28599,4,6),(28501,4,7),(28429,4,8),(28616,4,9),(28455,4,10),(28360,4,11),(29099,4,12),(0x101ef5,4,59),(14381,5,5),(28754,5,6),(28617,5,7),(28693,5,8),(28724,5,9),(28658,5,10),(28611,5,11),(28991,5,12),(14273,6,6),(28628,6,7),(28507,6,8),(28670,6,9),(28523,6,10),(28472,6,11),(28614,6,12),(14510,7,7),(28767,7,8),(28800,7,9),(28734,7,10),(28969,7,11),(28322,7,12),(72557,7,40),(0x3486c,7,46),(0x3a9b87,7,50),(0xd631d,7,59),(14272,8,8),(28644,8,9),(28487,8,10),(28612,8,11),(28555,8,12),(14363,9,9),(28624,9,10),(28727,9,11),(28780,9,12),(14222,10,10),(28555,10,11),(28844,10,12),(14410,11,11),(28243,11,12),(13942,12,12),(11165,13,46),(64846,13,59),(0x7be2c,14,34),(0x24801,14,36),(80900,14,59),(0x300f6,16,46),(60972,18,34),(0x20c07,18,51),(0x51444,23,59),(0x32f1b,24,34),(0x77e24,24,35),(9443,24,40),(0x4b7c7,24,43),(0x3908c,24,54),(0x216f6,24,55),(5762,25,40),(89039,25,59),(68731,29,59),(0x35592,31,59),(0xadbfe,32,36),(0x18b99f,34,44),(0x25af49,34,45),(0x1b264,34,53),(0x18b9cf,34,55),(0x19823,34,58),(58278,35,40),(0x2afae4,35,43),(0x881ea,35,46),(0x1bdd49,35,51),(0x28415,35,52),(0x2d2e4,35,54),(0x47360b,35,56),(10566,36,38),(0x5a841,36,40),(0x1ea77f,36,46),(0x206236,36,50),(0x52f137,36,54),(5359,36,56),(0xaac44,36,59),(51074,40,47),(49206,40,51),(294,40,53),(24868,41,59),(72936,43,46),(0xe7c60,43,50),(0x1ac09,43,58),(0xd504c,45,45),(0x14f723,45,51),(0x74532,46,47),(0xcfb9f,46,51),(0xadd74,46,53),(0x1fb81,46,56),(42678,47,55),(0x32100,50,57),(0x66799,51,54),(0x5189a,51,55),(19605,51,58),(0x17908a,54,59),(0x4367a,55,56),(0xf2d6d,56,58),(0x7d031,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53105,![4,-2,3,0,4,-3,-3,2,-3,-2,1,2,2]),(3162,![5,18,-13,-2,-13,-6,0,6,-3,-5,-13,5,40]),(102,![5,12,0,16,-30,-15,-7,40,12,7,1,39,-27]),(2217,![4,-38,-40,10,15,-3,17,4,19,5,17,17,12])]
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
theorem conclusion : AffineWireTree.Solves t18054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18054

namespace W113Vega13.C00.N18057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25b1d,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1f329,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,20628,0x110201000110,[.raw 2 0x35fdfd7 29 0x136020f3d193a05381432192e03285a242822021f021d041a12184b19]⟩,⟨2,53778,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013b013a0139022208]⟩,⟨2,64191,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,38474,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a0139022208013602]⟩,⟨2,22996,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13c02013b0138012d06]⟩,⟨2,64543,0x1001001010021,[.raw 2 0x1f7ddfd 14 0x13c02013b01390136022202030a]⟩,⟨2,0x31d17,0x2101001010011,[.raw 2 0x377ddf5 10 0x13c0138012d06013b02]⟩,⟨2,73568,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,81873,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,93710,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18057.length) := [(3328,0,0),(6041,0,1),(5923,0,2),(6985,0,3),(6913,0,4),(7361,0,5),(7253,0,6),(6278,0,7),(6791,0,8),(6526,0,9),(6948,0,10),(6020,0,11),(6087,0,12),(0x27a5d,0,24),(0x23a13e,0,57),(3104,1,1),(6985,1,2),(6615,1,3),(7207,1,4),(6832,1,5),(6069,1,6),(6278,1,7),(6805,1,8),(6464,1,9),(6047,1,10),(7517,1,11),(7147,1,12),(3310,2,2),(7216,2,3),(6458,2,4),(7390,2,5),(7191,2,6),(6079,2,7),(6773,2,8),(6236,2,9),(6698,2,10),(5162,2,11),(5774,2,12),(2546,3,3),(6798,3,4),(6475,3,5),(6894,3,6),(6391,3,7),(6482,3,8),(6531,3,9),(6826,3,10),(6954,3,11),(5688,3,12),(23241,3,40),(3048,4,4),(6851,4,5),(7448,4,6),(6591,4,7),(6536,4,8),(6483,4,9),(7266,4,10),(4990,4,11),(5496,4,12),(2763,5,5),(6171,5,6),(6970,5,7),(6367,5,8),(6498,5,9),(6965,5,10),(6759,5,11),(6931,5,12),(3041,6,6),(6587,6,7),(6399,6,8),(6350,6,9),(6846,6,10),(6958,6,11),(7050,6,12),(3367,7,7),(6865,7,8),(7012,7,9),(6195,7,10),(7705,7,11),(7133,7,12),(3256,8,8),(6779,8,9),(6545,8,10),(6987,8,11),(6924,8,12),(3522,9,9),(6288,9,10),(7720,9,11),(7459,9,12),(3521,10,10),(6092,10,11),(6076,10,12),(3537,11,11),(7610,11,12),(3404,12,12),(0xaa4fc,14,34),(0x5f6cf,14,36),(63983,14,60),(0x1b5d8,15,46),(0x31cd9,17,34),(0x7d48d,18,34),(0xbf6b2,18,36),(42156,18,51),(716,24,34),(0x6ebb4,24,35),(14764,24,40),(15316,24,46),(81399,24,54),(0x22885,24,55),(0x188f9,24,59),(0x23a53,32,36),(63171,34,40),(0x80394,34,45),(0xfd6f7,34,55),(0x66c575,34,59),(0xcff57,34,61),(33057,35,40),(0xa82cb,35,50),(0x144ccc,35,56),(0xa3f18,35,60),(0x213138,35,61),(0x1e592,36,40),(0x1b5260,36,46),(0x12de50,36,50),(0x2521e2,36,54),(81540,36,55),(0xc18ba,36,61),(32663,38,60),(344,40,40),(30352,40,47),(60001,40,51),(74079,40,57),(12788,40,58),(10254,40,61),(67194,43,57),(0x1164ca,43,60),(0x1eaa7,44,51),(0xf103d,44,61),(0x13cdc5,45,50),(0x775a5,45,51),(0x40db3,45,57),(0x6275f,45,61),(0x1a7686,46,47),(0x190ea0,46,51),(0x9db88,46,53),(0x5d284,46,54),(0x9d909,46,56),(0x3ca25,46,57),(0xa3a8a,46,61),(24789,47,60),(0x162e77,50,57),(0x6a9b2,50,60),(0x1c69b,51,54),(0x36364,51,55),(0x1c1e0c,53,61),(93203,54,54),(0x6b8e8,54,57),(0xc402e,54,61),(0xd1d27,56,58),(0x17af25,56,60),(0x6142b,58,60),(0xa95d2,59,59),(0xd9b21,59,60),(41177,60,60),(0x33c74,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(490,![19,-12,40,-15,30,-29,-31,-3,-11,-11,-1,32,16]),(3988,![2,-1,2,1,3,0,1,-2,-1,-2,2,-4,-3]),(806,![16,-12,18,9,25,3,8,-20,-7,-23,22,-40,-32]),(3667,![7,9,0,40,-3,-16,-12,12,-3,-1,5,-18,24]),(354,![19,-22,-25,-16,2,-40,23,27,20,5,32,2,-2]),(1129,![9,40,22,-22,-27,-20,1,10,-11,4,2,-15,-14])]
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
theorem conclusion : AffineWireTree.Solves t18057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18057

namespace W113Vega13.C00.N18059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x255a3e1f06982f4932c40718,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13c02013b0134012d06]⟩,⟨2,0x71d6ff0373765039f212ef4c,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13c02013b0138012d06]⟩,⟨2,0x88342d299885397a9a868510,0x112001000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0xa355135d8d645192364ec760,0x121001000011,[.raw 2 0x377dff5 17 0x13e020a3b0533022102190218040f0f0d]⟩,⟨2,0x4895864924a64be43dca3222,0x111002000011,[.raw 2 0x357fff5 21 0x13e02053c053b0535052d0220021f021904180a11]⟩,⟨2,0xd2e496a8f986d3f82d4e78e,0x110201000110,[.raw 2 0x35fdfd7 34 0x136021e3e6e3a2839053814372d32322e082801d22401d222121f021d421801dc1b]⟩,⟨2,0x30b6bbe01234fc3b8f3023b6,0x110101001120,[.raw 2 0x35ddf5f 14 0x136020304013c013b0139022208]⟩,⟨2,0xd007b78419cf44c5a15800e0,0x120101000011,[.raw 2 0x37ddff5 23 0x13e0224040a3e053b053a0533052d0a230618040f0a11]⟩,⟨2,0xde9068eb2fb687fea5624b4,0x1002100111100,[.raw 2 0x1fdf55f 25 0x53e053c0538053705360220061802160f11013e013b013906]⟩,⟨2,0x667c2ae91e98a2a0f786447e,0x1001010110021,[.raw 2 0x1f775fd 14 0x13c013b01390222080136020304]⟩,⟨2,0x1777d49253ab89ee5a66aa04,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a0139022208013602]⟩,⟨2,0x18b1d6439809b2d7aa758626,0x1001210110100,[.raw 2 0x1f775df 32 0xf3d053c053905383732052e3c2c0229021d3218020d018217013e0224020306]⟩,⟨2,0x4c98e6a309aae13d06e04dca,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d02053e053c0538053705360220061802160f11]⟩,⟨2,0x4d0b7e98eb89cde713abfa4c,0x1001010201110,[.raw 2 0x1f77f57 41 0x12f020baa3e4b3d079d370baa33079d2d0bf52c1329652819802403c22311fc2201dc20780f1afa1b]⟩,⟨2,0x7a86964d9d7908d8b4c6c82,0x1000112111100,[.raw 2 0x1fd755f 21 0x53c053b0535052d0220021f021904180a11013e02]⟩,⟨2,0xa6bddc072b8793c979b41f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x17d6d3f0bbf1c88a2e371a22,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x18f9342e10cf6341cdb0b370,0x1020110100100,[.raw 2 0x1fd77df 8 0x13d020130020304]⟩,⟨2,0x5c2df8b2866ac932fbdfd8ce,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d013c013406012d020304]⟩,⟨2,0x3116453f81cc15d9ce51afc2,0x110102101100,[.raw 2 0x35df75f 16 0x13e013b012c020308013c013b013906]⟩,⟨2,0x26ce7017af97038c35744d92,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x27cd047b4c7d4e5b311aeabe,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x36a6e87a3a1185a7b56c2a0,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x323b263e800f789fc8488496,0x110101200100,[.raw 2 0x35ddfdf 16 0x13e013b012c06013b013a0139022208]⟩,⟨2,0xb54311b041073371e14bd82,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c013b012d06013402]⟩,⟨2,0xd0df1b4e847460d7b7928c6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x205e00509187bf9b0bb60,0x2010011000111,[.raw 2 0x3df5fd5 10 0x13c013b012d06013802]⟩,⟨2,0x7405ee79718b7d0cb4d9b76,0x112110101100,[.raw 2 0x35d775f 19 0xf3e053b0534052e021f0418040f0a0f013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18059.length) := [(0xb87f36d4c86d8a16ef0d3ab8,13,14),(0x2febc5a2f858467565375e24,13,55),(0x74676bc951f830d3e6d9cdd0,13,58),(0x5179545634927c945ada078,14,22),(0x13a08505de1f9d9cbeb2dbb4,14,26),(0x5809b58cda5d9e6bc5a6d7f8,15,15),(0x806850a3c76cee85e6e4c6e,15,40),(0x195bb7a75f26889e1a38b036,15,45),(0x2acdc579436655c6a7d27285e,15,55),(0x379a0fe7fbc3f41d34085cf4,16,16),(0x929a3ff3f496defbc52db86a,16,45),(0xcc7741929f5d9309bbb1b300,17,53),(0xe4502f33f875490cda9c21c,17,56),(0x3ea8d0717444f2a11eae6278,19,53),(0xd8b296c8d8d011583a110f84,19,60),(0x4306c075a5b1e2dd00ea3ac0,22,26),(0x7d9eba6071fc0247247c566,22,45),(0x4883b50be6f72e27f108129c,23,46),(0xf665855336a4b44b23205a5c,23,51),(0x1acf8e1738db88e78d1fee14,23,52),(0x86e64c769850a2d9dcc23e78,24,24),(0x1106042d31ce611054e4a1ca0,24,25),(0x173a1f6c17d9a5423045a4cc,24,39),(0x37e8aadfa158f5b1d4dcee0,24,40),(0x154795d0ab01d076e0d4c532,24,46),(0x899dcea3c904dda3c4e4cc,26,26),(0x1f6c002050bfb3b9bccbaca24,26,35),(0x7f429dc0c18a60d1032350fe,26,55),(0x77f5afee12eafc58a79f488,28,53),(0x4198868ec480c42844a09d16,29,44),(0x50ab7e0a54461ecffed9e73c,31,31),(0x1f14ed69f14a9bb18a0e272,31,40),(0xb2e72d33a32d26a53522728,32,32),(0x6e788bcd8e8c8a2be12b1de,32,38),(0x62996c2bfbc02b1e44ff844,32,40),(0x270162611776c5e761f85f6,32,44),(0x18f098eaae062a1414ba16848,33,45),(0xc70d89fc68fb254876bfee76,33,62),(0xe8ba5f9d34890299eb0f1e6,34,38),(0x2e497e8a913784ec408e08,34,42),(0x146c2d7b2dffad846f558c6c,35,38),(0x862debf8aa6739b35680c01c,35,41),(0xb25eaa63159ac5c1c9c7b5b2,36,38),(0x1aeb6b66096b0c0d02b56348,36,39),(0x5096584087e361ad37e6ab8c,36,40),(0xd337fd82dc97fb991ceb9d1,38,46),(0x2d0fd88c1fb7a7acd8b7197,38,53),(0x42bf0f18dd7bfe60670cc5f3,38,62),(0x16d64997882799eb490f35b,39,46),(0xd23e4a467cbbe7674511071,39,54),(0xf7b53590e295de592a71fe,39,61),(0x12d620a346099c82244b5a84,39,62),(0xb90f2ceefe415d05845f17,40,40),(0x241bf345b2da4f3974a9d866,40,51),(0x2b0729cfedec185f37187392,40,57),(0x614adc5874a07a0cec5c193,40,59),(0x85dac87150d577f620803a,41,44),(0x179ac9d5f8fe783c11a18691,41,45),(0x28f2d110c2fdc6b6a70cd0c7,41,60),(0x1db679f70d80623801a79fef,41,61),(0x8856da4cf4b1a4a2d3d63a9,41,62),(0x1097bad735a4eda88f44392f,42,46),(0x796b1d6755b77dd293692f8,42,57),(0x2c5312a2128697e0497c6c6,42,62)]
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
theorem conclusion : AffineWireTree.Solves t18059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18059

namespace W113Vega13.C00.N18061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2745d0d7b1d67a3cc5a938,0x111021000011,[.raw 2 0x357dff5 6 0x13f02013e02]⟩,⟨2,0x378211fafa0e8b320b2d68,0x111012000011,[.raw 2 0x3577ff5 10 0x13f02013b013a012c06]⟩,⟨2,0x432a100c10928e53665c38,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13e02013f02]⟩,⟨2,0x14f3df85c243da8f7e3fb4,0x1001010110021,[.raw 2 0x1f775fd 17 0x13e013c0139012b0422020b0136020304]⟩,⟨2,0x7527f10abf89088dc8556,0x1001010111021,[.raw 2 0x1f7757d 10 0x13a0222020706013602]⟩,⟨2,0x208c41532bb8f16e95b842,0x110201000110,[.raw 2 0x35fdfd7 29 0x13602143a0a39053805370f32142e02283c241e22021d0c181e033719]⟩,⟨2,0x26a8b3ca8539fc1b3f2e18,0x110101000120,[.raw 2 0x35ddfdf 10 0x13602013a0222020706]⟩,⟨2,0x476e44846a15f7a2f8df62,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1eb13b4a282f96dfd98dbc,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13b013a012c06013f02]⟩,⟨2,0x1e292ff92ecb6c9811e324,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x14e946744c99ae11878e2c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d013c013406012d020304]⟩,⟨2,0x1c193f3328a456542ac878,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x271fba31102e3d352bc4c,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13c02013602220207020308]⟩,⟨2,0x5701e77c09f1a6ffdfe5e6,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13c02013b0138012d06]⟩,⟨2,0x262de6a6b55a2792119ac4,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13c02013b0134012d06]⟩,⟨2,0xb5fe110fa40add2b23d7c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x8d7cac917e572f7b3c1f8,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013b02]⟩,⟨2,0xafaa500095209f52b744a,0x121001011011,[.raw 2 0x377dd75 8 0x130020304013d02]⟩,⟨2,0x285f57b30d60e4928610be,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x3f515f4b5fecd851d9c206,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xaf3ceb4b6c74f5424609c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18061.length) := [(0x6016563efdfe20f3dbe18,3,31),(0x2d0dd9e59ed9a8953d5bd6,3,39),(0x111250867209f3388db1ea,3,40),(0x6dacb5eab27fec8e7d9cf0,13,45),(0x27d674a9d4b4b7054955554,14,34),(0x538f634fcb17ea4df811c2,14,60),(0x2ba1f3aa1c97c52aecb080,15,35),(0xa7330dd39d6dd24f10d2,15,40),(0x5f6cde9cf85bb6c69d63cc,15,50),(0x1c66a8876ff17635cf5a548,15,55),(0x3c8121c9be74ac9b204918,16,35),(0x60dd8e21e74216724a9ac,16,55),(0x5809f35b962d4a72b0b108,16,59),(0xa24c96c9352e19302f8298,17,36),(0x10bd7c52c01494c2acaeb3a,17,60),(0x7ad73075bbfa080994db02,20,46),(0x5526a5544e29fe2ab86e90,20,61),(0xa9355ef0c70b2b7d995bc,21,34),(0x7dcb333b331f1999399844,21,60),(0x203d1b6c54cf8d77847e01c,22,35),(0x59541e5f07c7aa902ae8da,22,58),(0x16c88bd2a7b98af01f0080,22,59),(0x1369c01fdba2ebed60d858,23,51),(0x140b3f4e7821e4a05162896,24,34),(0xf637efc8723ee3cf55c62,24,35),(0xc647105d4ba024a1666f7,24,40),(0x3962b814e3d7d93caf4657,24,51),(0x252d1241726953bbf303,24,54),(0x3ddef13f276608179c0811,24,59),(0x416bd11fd2a59d3533034,25,46),(0x12fc0587006d9f451702544,27,36),(0x2a9faf16d4d97bc082ace0c,28,36),(0x129d9736fb151a414b1f56,29,46),(0x1e6c44654477757ce888b6,29,61),(0x9ee847325048e91e8d8e74,32,36),(0x4f514a3f25bd4b96e85dc,34,38),(0x1a4380e9ba91087035521cc,34,55),(0x190edfd041b3718dcbf70,35,39),(0x1ed8d8b1819239f084e47e,35,40),(0x323cfd46f959fc16527db48,35,56),(0x7d42e0de36e3bd71ff628e,36,55),(0x3d3173de51c0ab24926f0,38,60),(0x17d174741ef13613b1c3f,39,47),(0x4fb13d30f4d804f81a3b3,39,53),(0x3da436a1a0c0ac8c84f3,40,40),(0x2e0068e6bda03da7bf5dea,40,51),(0x8027ee842c49e6107cab0,40,56),(0x242a6d92ebe3d5c524bf0d,40,57),(0x6d80d8422fb6faeccb121,42,60),(0xd524a45d95f8c3528f387e,44,51),(0x14589f7fe3e49fe9ebee2e,44,54),(0x1cb8a2f669b92a00a427b09,45,50),(0x1d2fbb4724dba84171b167,45,56),(0x19da6efe91f1bb6caa42579,45,63),(0xe22734e757ae10db520a86,46,46),(0x204206562ad1412dc7d0ff7,46,49),(0xedddf168601018d1dbcb50,46,52),(0x5dd42554aa1ec8a97bc965,51,55),(0x10cef18227cf3b5fe278597,51,60),(0x112df191997b5b2902c0532,51,61),(0x8436c15e1b8a8485e7a137,52,52),(0x53f4480c0499a213724da,53,54),(0x2fea4896f2ce1835879f247,53,56),(0xea469f6ee4dad3a654cffd,54,54),(0xe7c095c83f6d0f343cd871,54,57),(0x135f2920e79abbae15eaaa2,55,58),(0x8077302add59de3b81c36c,55,62),(0x2580551a859496c59157a4,56,59),(0xa2fcd8dd82d5fe6b233543,58,58),(0x131dfa795a72ac4aa71e086,60,60),(0x67358a1c2afe820d262c5c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18061

namespace W113Vega13.C00.N18062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x513d82dd63ff7259a4090c,0x111011020011,[.raw 2 0x3575ff5 29 0x196397d3319323230192e192d032802260a1f1e10140f01e117013f02]⟩,⟨2,0x766eed4c957ceb89490164,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13f0201340132012d06]⟩,⟨2,0xbaf4f6956770cc48df2c98,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13f020196397d3319323230192e192d032802260a1f1e10140f01e117]⟩,⟨2,0xe8992234e35a04540bde38,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13f020138012d012b06]⟩,⟨2,0x248e57442acf2cf9e44026,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0134012d06]⟩,⟨2,0x234628a0691b2a6d797090,0x1001010110021,[.raw 2 0x1f775fd 17 0x13e013c0139012b0422020b0136020304]⟩,⟨2,0x1b02f228138e127e98b736,0x111011000211,[.raw 2 0x3575ff5 10 0x1340132012d06013f02]⟩,⟨2,0xb6cc563ef80d61515ae1d4,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d013c013406012d020304]⟩,⟨2,0xc7077d6799db89a153440,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x41a44a2e980bfc3074575a,0x110201000110,[.raw 2 0x35fdfd7 29 0x13602143a0a39053805370f32142e02283c241e22021d0c181e033719]⟩,⟨2,0x48cca2deb725f335ab42a2,0x110101001120,[.raw 2 0x35ddf5f 17 0x136020304013e013c0139012b0422020b]⟩,⟨2,0x13155fb84736e8601fd8128,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x84ff23dea4da35580387c8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x96e599be15da85899bb710,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0xbaafc99a82d3851a528392,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13c02013b0138012d06]⟩,⟨2,0x841cf27479d3361154ba36,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13c02013b0134012d06]⟩,⟨2,0x78ad1352ac0633aef20d1c,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13c02013602220207020308]⟩,⟨2,0x42b18dc5259111e274d5d2,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013b02]⟩,⟨2,0xe0ad8f7f7c4e13fb7656c,0x121001011011,[.raw 2 0x377dd75 8 0x130020304013d02]⟩,⟨2,0xe0744c814877de063c632,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013f0134013206]⟩,⟨2,0x131f137e1dfc4da8b4d902,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13d013a012d022208013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18062.length) := [(0xbcc88eabb4f18ca8d22db4,3,26),(0x2bfeeffe3a5dadaf6bc0ca,3,39),(0x5a002ad6b70aa79a6e54b0,3,40),(0xe6140b52be104a9aed6ba,13,40),(0x187beca09a7a6408135b7ce,13,50),(0x451d3a4401ada7fa4b4e9da,13,60),(0x591a2cd0010e922a82dae30,14,34),(0x414ed6895e59e47ea9eb3ac,14,35),(0xea6aea94c7794f2a1fde7c,14,58),(0xc4ee2d1eef42b375b7f688,15,34),(0x2bfbd8cec5349dfe67d22e,15,40),(0x54bd5598c98cfc9ebf53c8,15,55),(0x1098a584d70e8fb2d555c0,16,56),(0x66611edb9e0e7e20025c80,18,57),(0x8878e4cfcf10189b1d9aea,20,46),(0x2de9902b4f29561cac644a,20,61),(0x10ae8b4e04093650592a848,22,34),(0xc002bbd97f35148fc5262c,22,35),(0x25435d1a4e43871a6ef88,22,40),(0x21f9bb2519b7c9ecc35e60e,22,47),(0x1ac7c7c36547c223ba0978a,23,46),(0x5df76ddf2104fe10a7d4ac,23,51),(0x11037ca01061a46395be45c,24,34),(0x231dacec69322a9063ff684,24,35),(0xed83114c8ad6b9d975a46,24,40),(0x4098ba566523f3f2df6192,24,63),(0xa444c6cfeb695361fd780,25,54),(0x7a29b35fac6433a8ed4916,25,60),(0x2763bc6f5a1d6d39f32088c,26,34),(0x15a361388b2cff7b66a8e6,26,40),(0x26ca20969a1a294250d853c,27,36),(0x61090ac8a650ae7cee18b20,28,36),(0x947981da5e7d0d766c7f7c,29,36),(0x580ed7517b73fd0a8c018c,29,46),(0x1dc680edbedcae67077ad4,29,51),(0x10240708565ba8a8c4c95d0,29,61),(0xbffe49231b651e10f02556,30,46),(0xeea6a209b9da74cc182fec,31,31),(0x14fcdc7d4a8c808f7b4ce32,31,57),(0x24a640bf39bb71271fa1c62,32,43),(0x181581c15694ae34cd0f3a,34,42),(0x1006d04d533f59b48c78a8,35,39),(0x35435ad063e486c69a870e,35,40),(0x6eeb69e7996388caf44f600,35,50),(0x51485f13903df674609df26,35,56),(0x93280413f583b126c8a284,36,38),(0xfb6651cf04ca13db4de36,36,39),(0x309a794f7c668c9679ed4,38,43),(0x37023875e19513e4cd4c58,38,60),(0x75454afdac5aa5d9f627d,39,43),(0xee919bf5937bc7448a6c4,39,47),(0x12cf44659644a464984a8,39,54),(0x1f05c6c04701706e8c6e3,40,40),(0x1fbcef7ad588484f136bea,40,47),(0xc6566c582c5982987f657f,40,51),(0x1a909b6b258b783c9481eb,40,56),(0x60a27f8719090c9f4f95d9,40,57),(0x3abe84b2e1d1a93f48c728,41,46),(0x56b71ddc69568c79f1446,41,61),(0x4a12b155b2c07ffb830142,43,51),(0x5c853a5360aa8c3bd96e066,45,50),(0x2d282bd4f16a5ad976f672d,45,56),(0x6cc3a825d213bd41e8b5d26,46,49),(0x41c5b1b635f7bcfa3abb853,46,51),(0x578fccee99f00c30d91c8de,51,54),(0x51c69373346ba625a9481a5,52,52),(0x7034b50bb1031e11f52d610,53,56),(0x3f58ec0566bec1435390c2a,54,57),(0x6fc2f6a13761ce1a2448f6f,55,63),(0x597887d65ea54bbeb545670,60,60),(0xef2dc6fa39ec94b3fbef35,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18062

namespace W113Vega13.C00.N18064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13f9781dc62b427f746,0x12011000011,[.raw 2 0x3df5ff5 8 0x13d020138020204]⟩,⟨2,0x21c550bee04d77dd42,0x11012000011,[.raw 2 0x3d77ff5 27 0x13d02193a1e3705362335052f1e2d192c01260c110810020f5a17]⟩,⟨2,0x6a585dc161987ce07c,0x110201000110,[.raw 2 0x35fdfd7 31 0x13602283d053c053a0a39283819370a320a2e02284624021f0c1a0a184b1b]⟩,⟨2,0x19b481535f02a34488,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013b013a0139022208]⟩,⟨2,0x4c2c383bf0bcedd97e,0x1100102111100,[.raw 2 0x17df55f 27 0x193a1e3705362335052f1e2d192c01260c110810020f5a17013d02]⟩,⟨2,0x8d03585a9e38c4c54,0x1001012111001,[.raw 2 0x1f7757d 25 0xa3d143a05370a35052e142d01281e230a1802172315013602]⟩,⟨2,0x2fd06977955b856aac,0x1001210111001,[.raw 2 0x1f7757d 31 0x283d053c053a0a39283819370a320a2e02284624021f0c1a0a184b1b013602]⟩,⟨2,0x650c8189969ae3afbe,0x120110101100,[.raw 2 0x37d775f 8 0x13c020133020c04]⟩,⟨2,0x7aa45135b376db51e,0x110110201100,[.raw 2 0x35d7f5f 27 0x13c020a3a143814371e360f330532052e0a2b2823101904123717]⟩,⟨2,0x25c147f3bbb3695e2a,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013b02]⟩,⟨2,0x92507acec95984fca,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x3e1a9b4b1417027bb2,0x110102000110,[.raw 2 0x35dffd7 25 0x136020a3d143a05370a35052e142d01281e230a1802172315]⟩,⟨2,0x1f848f90303d4e68a6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x33dda343c4de2c4040,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x133020c04013c02]⟩,⟨2,0x4d68fdd4275e338bce,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x21a5b46e82a20f3a6e,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa3a143814371e360f330532052e0a2b2823101904123717013c02]⟩,⟨2,0x7aebd881fb58c560a,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x2e21ef3b74200c9728,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020c04013c0135013306]⟩,⟨2,0x85f8272083eb547e2,0x110101211000,[.raw 2 0x35ddd7f 12 0x13c0135013306012e020c04]⟩,⟨2,0x2b4385e01251958bac,0x1001100111020,[.raw 2 0x1f5f57f 12 0x1380133012f022408012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18064.length) := [(0x17a54aa70742a9a20a2,13,50),(0xaee52c1295bfc500d0,13,55),(0x12513d096e0f7c2e74,13,58),(0xb6a3410301435a8fc4,14,46),(0x470ec5204a42eeb5f2,14,56),(0x6cf5c807c0b0351c60,14,57),(0x19930da6954c7405d78,14,58),(0x1a8e1e426d752b6f6dc,15,45),(0x775da8136aedeef6e0,15,50),(0xc5ad3dce9cb87c2bb0,15,55),(0x14779d04a1d6edf34ec,15,61),(0x11880e90b33c18ae7dc,16,35),(0x88168f683facd6d2b0,16,47),(0xc203b428446528249e,16,50),(0x15e36c4b82705e26be0,16,58),(0xac014c961d1d2d28da,16,60),(0x2e4cb5d3a62acc8fc4,17,46),(0x1ff188e782d2c14afe,17,55),(0x6b42f0ba7d328ff170,17,56),(0x16d80208fe6a7577e48,17,58),(0x1025970cbf37a5f3d0,18,24),(0x51d1c285f1e9ec7be6,18,44),(0x16ac8b379117918540c,18,56),(0x12f9eeae9039c182b06,19,55),(0x113320d6d2c8bc8e47a,19,58),(0x8978d4ca95b20f36e4,20,35),(0x19dbd55a3d8fad94aa8,22,35),(0x4a09a549d50dec06d80,22,36),(0x956abbdcbae2d91562,22,58),(0xe0f3cd691ea83b978c,24,34),(0x4305cd53ffc311e37e,24,54),(0x10cb33b84bed31b055e,24,55),(0x134b31a07ea213da1ba,24,56),(0xd74f599c5a9307f2e6,25,51),(0x66db053f4b14b53bc4,25,54),(0x10b9be1d766bc7563f2,25,56),(0x3b762cfb89d0cbba9a,26,55),(0x922826ca4d4d0aa3b6,26,58),(0x39f9d7cf85ac39e072c,28,36),(0x1470186a63c6712b730,29,45),(0xa744a6da94bdda24dc,30,35),(0x169c3935f1ea4d07418,31,34),(0x5096c674fd47ff3130,31,50),(0xf3c88f11c59626552a,31,56),(0x8a3e9c953419d38c70,32,36),(0x1072366e4a0fa13d398,32,53),(0x102ac0db47d9ba4d6c2,32,58),(0x95b8f9985246baf30a,33,45),(0x4215acd3fbf659825e,33,58),(0x868749a2c1f5e423de,34,38),(0xa0f595833b9c6c97e,34,39),(0x3bbbcef2e84b68762,35,39),(0x44056928a12e79356,36,38),(0xa8360734263edb6eb,39,46),(0x3b008a146d5a2c79e,39,54),(0x54efe8a7c9b26c579,39,58),(0x16d76c0c0e79967dd,40,51),(0x45650b0a82307aca0c,40,61),(0x75bb8e318e7946d44,42,46),(0xf3819dc6f62126688e,44,54),(0x26bb90f0863636d6b6d,44,56),(0x1674d86d3f677e6cc91,45,50),(0x317065b8871261c5ac0,46,46),(0x130674e68832278d571,46,54),(0x6e34f62e83f117947b,46,56),(0xcdb978bd57b1848430,48,57),(0x13936f332a753687dd3,48,58),(0x1a564404b000e70c223,50,55),(0x11ea4aa2c95e3580e76,50,57),(0x7775d387955e11e78d1,51,61),(0x5d6947c0384dd1e1e4e,54,54),(0x59a735f1f656baa60ba,56,57)]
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
theorem conclusion : AffineWireTree.Solves t18064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18064

namespace W113Vega13.C00.N18066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c852,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,98603,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,19863,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b3f7,0x110201000110,[.raw 2 0x35fdfd7 29 0x13602143e143a05381432192e032864241e22021d041a121802164b19]⟩,⟨2,66604,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013b013a0139022208]⟩,⟨2,28,0x1100100121100,[.raw 2 0x17df75f 10 0x13d02013b0139013306]⟩,⟨2,60286,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1d5ef,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,70727,0x1020110101100,[.raw 2 0x1fd775f 6 0x13b02013002]⟩,⟨2,23420,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a0139022208013602]⟩,⟨2,76846,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013b02]⟩,⟨2,39954,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa3a143814371e360f330532052e0a2b2823101904123717013c02]⟩,⟨2,10162,0x101001210011,[.raw 2 0x377ddf5 21 0xa3e053905350a2e052c2823061d04132311013b02]⟩,⟨2,0x1d1c8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18066.length) := [(4171,0,0),(8765,0,1),(8255,0,2),(9081,0,3),(8155,0,4),(9165,0,5),(9021,0,6),(8552,0,7),(8412,0,8),(8458,0,9),(8597,0,10),(7886,0,11),(8330,0,12),(27992,0,24),(3882,1,1),(8262,1,2),(8454,1,3),(8986,1,4),(8414,1,5),(8320,1,6),(8779,1,7),(8883,1,8),(8717,1,9),(8690,1,10),(9085,1,11),(8885,1,12),(4000,2,2),(8760,2,3),(8408,2,4),(8958,2,5),(9018,2,6),(8487,2,7),(8903,2,8),(8847,2,9),(8562,2,10),(8475,2,11),(8615,2,12),(4723,3,3),(8652,3,4),(8644,3,5),(8110,3,6),(9065,3,7),(7904,3,8),(8226,3,9),(8656,3,10),(8641,3,11),(8943,3,12),(4072,4,4),(8952,4,5),(9030,4,6),(8345,4,7),(8600,4,8),(8584,4,9),(8514,4,10),(7975,4,11),(8243,4,12),(4092,5,5),(7988,5,6),(8929,5,7),(8138,5,8),(8280,5,9),(8682,5,10),(8921,5,11),(8823,5,12),(3971,6,6),(8743,6,7),(8485,6,8),(8361,6,9),(8646,6,10),(9067,6,11),(8737,6,12),(4310,7,7),(8314,7,8),(8434,7,9),(8545,7,10),(8192,7,11),(8506,7,12),(4374,8,8),(8674,8,9),(8446,8,10),(8734,8,11),(8439,8,12),(4289,9,9),(8490,9,10),(8762,9,11),(8533,9,12),(4273,10,10),(8385,10,11),(8477,10,12),(4038,11,11),(8288,11,12),(4243,12,12),(93426,14,34),(46713,14,36),(78709,14,51),(0x1d99d,17,36),(0x7a5ba,18,36),(0x184730,24,34),(0x5a1f0,24,35),(31960,24,40),(0x2e5d5,24,43),(56243,24,46),(0x40569,24,54),(9405,24,62),(0x2195e,29,62),(0xa3d5e,32,34),(0xc44d5,32,36),(49013,32,43),(0x2792d,32,46),(17266,34,38),(0x1a680,34,44),(0xf498b,34,45),(0x445df,34,50),(0x115038,34,54),(0x36438d,35,43),(0x17e164,35,46),(0x283bc,35,50),(0x8854b,35,51),(0x36f9d5,35,56),(0x266741,35,58),(0x214175,35,59),(18895,36,40),(0x20e1f3,36,50),(0xf4c47,36,54),(0xf7e2c,36,55),(37418,36,59),(0xe2076,36,60),(0x10905d,36,62),(226,40,40),(4884,40,44),(62221,40,51),(5448,40,52),(274,40,53),(10640,40,56),(7495,40,62),(0x10df43,43,51),(0x49cb9,43,55),(0x11af64,44,62),(0x7acaa,45,50),(0x62969,45,51),(0xe47bc,45,60),(0x44d53,46,46),(0x35768,46,50),(0x3d8c2,46,51),(0x241a2,46,54),(0x8ab74,46,55),(0x44f7a,46,59),(0x1f54b,47,55),(40964,47,58),(52376,47,59),(0x6d668,50,57),(0x9bc26,50,62),(0xd8db6,51,54),(0xea7b4,51,62),(0x5fc95,53,60),(0x15842f,55,56),(0xa29cd,56,62),(0x113ecf,57,62),(0x7ce84,58,58),(0x1753ad,58,59),(38528,59,59),(0x4807d,60,60),(0x851c4,60,61),(0xad818,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42541,![3,-2,2,-2,3,-4,-4,2,-1,-1,1,4,2]),(160,![34,-21,22,-18,33,-36,-40,16,-8,-9,6,38,18]),(793,![37,-20,-30,-40,26,8,25,9,-3,-15,25,-31,-29]),(2079,![17,-9,-7,40,0,17,-5,19,-23,-12,6,-9,10])]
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
theorem conclusion : AffineWireTree.Solves t18066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18066

namespace W113Vega13.C00.N18067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb2ed8c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x301a150,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x767fdb2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x971eb,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a0139022208013602]⟩,⟨2,0x77ee4b5,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013b013a0139022208]⟩,⟨2,0x338eece,0x110201000110,[.raw 2 0x35fdfd7 29 0x13602143a0a39053805370f32142e02283c241e22021d0c181e033719]⟩,⟨2,0x35b2b93,0x1100100121100,[.raw 2 0x17df75f 10 0x13d02013b0139013306]⟩,⟨2,0xb6da443,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1415673,0x1020110101100,[.raw 2 0x1fd775f 6 0x13b02013002]⟩,⟨2,0xb511cd,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3c11081,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13e013a013906013c02]⟩,⟨2,0x1c7164c,0x1001001210011,[.raw 2 0x1f7ddf5 21 0xf3e193a0a33052e052c1e23021908132811013c02]⟩,⟨2,0x37d032b,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x17caabb,0x2101001011011,[.raw 2 0x377dd75 10 0x13a0138012d06013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18067.length) := [(0x2d9a9,0,0),(0x5b0aa,0,1),(0x5b1e1,0,2),(0x5b199,0,3),(0x5b196,0,4),(0x5ae74,0,5),(0x5af79,0,6),(0x5b20f,0,7),(0x5b256,0,8),(0x5aecb,0,9),(0x5aef1,0,10),(0x5b2b6,0,11),(0x5aded,0,12),(0x2d8d6,1,1),(0x5b139,1,2),(0x5aefb,1,3),(0x5b078,1,4),(0x5af14,1,5),(0x5b02f,1,6),(0x5af6f,1,7),(0x5b12a,1,8),(0x5b0ad,1,9),(0x5b023,1,10),(0x5b136,1,11),(0x5b08d,1,12),(0x2d99d,2,2),(0x5b434,2,3),(0x5afdf,2,4),(0x5ad53,2,5),(0x5adce,2,6),(0x5b266,2,7),(0x5ae8d,2,8),(0x5b010,2,9),(0x5b05a,2,10),(0x5b311,2,11),(0x5b500,2,12),(0x2dbe9,3,3),(0x5abe3,3,4),(0x5b1f6,3,5),(0x5ab2f,3,6),(0x5b812,3,7),(0x5aad0,3,8),(0x5af7d,3,9),(0x5b2f0,3,10),(0x5b205,3,11),(0x5b7c2,3,12),(0x153bf127a,3,35),(0x27f63d69,3,53),(0x9b0ff77f,3,62),(0x2d971,4,4),(0x5afd1,4,5),(0x5b0f6,4,6),(0x5aef1,4,7),(0x5b345,4,8),(0x5b076,4,9),(0x5b037,4,10),(0x5b23c,4,11),(0x5aafd,4,12),(0x2da52,5,5),(0x5b2ec,5,6),(0x5afcb,5,7),(0x5ae70,5,8),(0x5b1ba,5,9),(0x5b1c1,5,10),(0x5ac2a,5,11),(0x5b315,5,12),(0x2d977,6,6),(0x5ae38,6,7),(0x5b334,6,8),(0x5b190,6,9),(0x5b054,6,10),(0x5ae17,6,11),(0x5acf6,6,12),(0x2dae4,7,7),(0x5accd,7,8),(0x5af10,7,9),(0x5b100,7,10),(0x5b1d3,7,11),(0x5b556,7,12),(0x2dae1,8,8),(0x5b0f0,8,9),(0x5ae2b,8,10),(0x5afce,8,11),(0x5ac5b,8,12),(0x2d886,9,9),(0x5b07e,9,10),(0x5afa3,9,11),(0x5af54,9,12),(0x2d90b,10,10),(0x5b059,10,11),(0x5b1a6,10,12),(0x2da58,11,11),(0x5b079,11,12),(0xcc77f98,11,62),(0x2dafa,12,12),(0x14fdb329,14,34),(0x607d39d,14,36),(0x188c556e,17,34),(0xb875194,18,34),(0x4f173b70,24,34),(0x319a16b4,24,35),(0x12387e7c,24,36),(0x146f673,24,40),(0x1ac08e5d,24,43),(0x28f10f3,24,45),(0x48d03e9,24,54),(0x42b2570,24,58),(0x11088046,25,58),(0x56babea8,32,36),(0x60f0e5e,32,43),(0x285a41b9,32,56),(0xb6cb8ed,34,46),(0x135b8108,34,50),(0x11c8f651,34,55),(0x13db6e84,34,62),(0x981ab4,35,40),(0x8b5b396d,35,43),(0x7ae94cc0,35,46),(0x2ed5e339,35,50),(0x300d77a9,35,56),(0x4816a266,35,58),(0x63bec4d,35,59),(0x52f42d,36,38),(0x2344a6b,36,40),(0x9629997e,36,50),(0x721d48b,36,60),(8277,40,47),(0x16c4c60,40,51),(0x175f18,40,53),(0x1ae3225,40,57),(0xc120ab,40,58),(0xacc3bc4,43,44),(0x5b07ef4b,43,51),(0xc44d47c,43,62),(0x58b0da65,45,51),(0xe17634f,45,60),(0x83c4762,45,62),(0x4a9815c,46,47),(0x88cedd8,46,51),(0x1333afe1,46,53),(0x188f6100,46,54),(0x412f71,46,56),(0x11d40ada,46,59),(0x12ca2dcc,46,60),(0x1ac2935d,46,62),(0xea81b92,47,58),(0x26d71b4,50,57),(0xe4c82d0,51,53),(0xce66fd2,51,57),(0x1dc4925,53,58),(0xc9c225b,54,57),(0xb8583b8,55,56),(0x2c6cf,55,57),(0x494669a,55,60),(0x24a99ca0,56,58),(0x19ac6ed0,58,58),(0x10793d65,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xabecb,![5,-12,-4,40,-10,10,1,31,-14,-11,6,-3,11]),(0xa63f4bd,![1,1,1,-2,1,-3,-1,1,0,1,-1,4,-1]),(0xc4d1d,![13,-5,-13,-7,15,13,14,-11,17,-1,-19,-5,-40]),(0x1161a9,![7,-7,-18,-40,8,4,-3,-8,-9,15,20,-4,8]),(0x30242cf,![4,0,1,0,2,-4,0,1,3,-2,-3,3,-2]),(68488,![40,2,10,1,22,-40,-5,12,32,-17,-25,26,-24]),(0x11d818,![10,5,18,40,-13,-5,-19,14,-13,-10,0,3,28]),(0x278de,![21,-6,-40,19,35,-22,27,-21,-9,7,1,-19,34]),(0x3d320,![14,0,1,-18,29,-25,-18,-4,-20,1,26,40,-18]),(0x8c8a2,![6,-3,-36,-40,19,7,25,-29,17,8,7,-23,-17]),(0xce8b8,![7,-25,-26,7,9,29,-6,16,-40,10,28,-14,28])]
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
theorem conclusion : AffineWireTree.Solves t18067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18067

namespace W113Vega13.C00.N18069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36c4e,0x12011000011,[.raw 2 0x3df5ff5 8 0x13b020138020204]⟩,⟨2,20044,0x11012000011,[.raw 2 0x3d77ff5 23 0x13b02053705360f35052d0220021a02180211020e1413]⟩,⟨2,0x2a52a,0x110201000110,[.raw 2 0x35fdfd7 29 0x13602283b0a39283819370a320a2e02284624021f0c1a0a180a034b19]⟩,⟨2,87093,0x1102100111100,[.raw 2 0x17df55f 8 0x138020204013b02]⟩,⟨2,28061,0x1001210111001,[.raw 2 0x1f7757d 29 0x283b0a39283819370a320a2e02284624021f0c1a0a180a034b19013602]⟩,⟨2,80423,0x120110101100,[.raw 2 0x37d775f 10 0x13a0203040133020c04]⟩,⟨2,56901,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x18827,0x1100102111100,[.raw 2 0x17df55f 23 0x53705360f35052d0220021a02180211020e1413013b02]⟩,⟨2,53117,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1d2cc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,40925,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1350133012e020c08013a020304]⟩,⟨2,15857,0x110101210001,[.raw 2 0x35dddfd 14 0x13b013a0137013501300a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18069.length) := [(7006,0,0),(15160,0,1),(14566,0,2),(15302,0,3),(14509,0,4),(15098,0,5),(15046,0,6),(14578,0,7),(14345,0,8),(14221,0,9),(16004,0,10),(14376,0,11),(16416,0,12),(0x1d06d,0,24),(0x480f0,0,51),(6852,1,1),(14215,1,2),(15037,1,3),(14600,1,4),(15333,1,5),(14796,1,6),(16087,1,7),(15052,1,8),(14626,1,9),(15098,1,10),(14676,1,11),(14403,1,12),(6973,2,2),(14292,2,3),(14423,2,4),(15797,2,5),(15580,2,6),(14718,2,7),(15088,2,8),(14738,2,9),(14869,2,10),(13728,2,11),(14584,2,12),(7117,3,3),(15459,3,4),(14447,3,5),(14994,3,6),(14262,3,7),(15089,3,8),(14834,3,9),(15082,3,10),(14627,3,11),(14932,3,12),(0x30beb,3,15),(56231,3,24),(0x205272,3,34),(0x96fab,3,36),(0xb0a10,3,44),(0x79fce,3,47),(0x146aa5,3,50),(0x38e797,3,53),(0x15ca12,3,54),(0x21597,3,56),(0x7bf63,3,58),(7296,4,4),(15070,4,5),(14765,4,6),(15369,4,7),(14455,4,8),(14205,4,9),(16002,4,10),(14631,4,11),(15981,4,12),(7226,5,5),(14714,5,6),(14249,5,7),(15127,5,8),(15593,5,9),(13383,5,10),(15410,5,11),(13601,5,12),(7242,6,6),(15160,6,7),(14959,6,8),(15271,6,9),(13920,6,10),(15439,6,11),(13932,6,12),(6599,7,7),(14656,7,8),(14774,7,9),(15349,7,10),(14503,7,11),(15914,7,12),(7281,8,8),(14786,8,9),(14890,8,10),(14689,8,11),(15210,8,12),(7403,9,9),(14696,9,10),(14254,9,11),(14824,9,12),(7746,10,10),(15979,10,11),(15171,10,12),(6861,11,11),(15971,11,12),(0x20ae7,11,32),(0x35b6b,11,44),(0x1d6067,11,51),(0x1737ba,11,57),(7175,12,12),(0xcc8d6,12,57),(33067,13,51),(61960,14,34),(0x40c16,14,55),(0x42961,15,45),(0x2efcc,15,55),(0x541bf,15,59),(29254,16,55),(10930,17,34),(0x7fd06,17,55),(0x48ff4,17,56),(7400,18,55),(79693,23,56),(0xe109d,24,34),(0x2214b,24,36),(0x23be9,24,53),(0x8d1b5,24,56),(0x6f32a,24,59),(0x6518d,26,55),(51614,30,55),(0x3dbfc,31,55),(0x1c206a,32,36),(0x349b3,32,56),(5818,34,38),(89654,34,54),(0x19223,34,58),(57605,35,38),(24628,35,39),(0x208f2a,35,47),(0x13f82d,35,54),(0x2960cf,35,55),(48378,35,58),(0x26b35f,35,59),(0x24a85f,36,50),(0x99c79,36,54),(485,42,55),(0x52b39,43,51),(40792,44,55),(0x79252,44,56),(0xcac33,45,51),(0x18894e,45,56),(0x7f87c,46,54),(0x334d7,46,58),(90717,47,47),(0x5d6f3,47,53),(0x539a2,47,54),(60907,47,56),(49013,48,51),(0x20d9d,50,53),(0x161202,51,53),(0x1d385e,51,59),(0x5319b,53,54),(0x9f064,53,55),(0xd114d,53,56),(0x1eced,53,57),(0x1232ea,54,54),(0xcb962,54,57),(76811,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(536,![35,1,23,0,23,-32,-25,16,11,18,-29,40,-39]),(1254,![7,-34,-14,10,-11,17,-3,40,4,-6,5,-3,-14]),(490,![19,2,-16,9,23,-26,-15,12,-4,-16,40,13,32]),(1818,![25,-10,-40,-40,24,-5,15,-18,22,3,1,-23,-18])]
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
theorem conclusion : AffineWireTree.Solves t18069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18069

namespace W113Vega13.C00.N18072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1478f234de3747d585fe42,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x180ab6d8645ef7c7b9c1d2,0x110201000110,[.raw 2 0x35fdfd7 33 0x136023c3d0a381437053319321e2e282b04280196244622041a2218018203781b]⟩,⟨2,0x1bd923a5f879496af15ec6,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13b02013d013a012b020308]⟩,⟨2,0x1b0d8f087a9b059f1bd8,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xd9255a18c8f64657ad446,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2c4c9e02e70ae71207e8c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x28c5a3fee9732daf7f250,0x120100111100,[.raw 2 0x37df55f 12 0x13b013a0133020308012b02]⟩,⟨2,0x19773fc41c061d9d598590,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1aed45fc10e1e1be1d1204,0x1001010201110,[.raw 2 0x1f77f57 32 0x12f02643d643a7d3764366433192d0229082801c82401c8230a200a1c01fa19]⟩,⟨2,0x536f2d7b3b6de31646b20,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x17b4a9e80f0a57b979bea,0x1001201111000,[.raw 2 0x1f7d57f 14 0x13102013d013a0132022402030a]⟩,⟨2,0x16f676b8317890174a26d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x11bbaee167f7b219ff6128,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x460d7add2909618af73bc,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x1918da270612cd7e1c8e32,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13d02013a020c020306]⟩,⟨2,0x18e9ffc6651e7acc3d41fa,0x101001020011,[.raw 2 0x377dff5 23 0x13d0205330532052b14240a2302200418040f0a030f13]⟩,⟨2,0x3e718ca7423a0d8101af8,0x110101210001,[.raw 2 0x35dddfd 32 0x643d643a7d3764366433192d0229082801c82401c8230a200a1c01fa19012f02]⟩,⟨2,0x55addd9a3d5594007ec04,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x637caa9e36eebf1ee1d0c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x31d2fe7ebeb0d3b9a5b8c,0x201001011011,[.raw 2 0x3f7dd75 10 0x13d020304013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18072.length) := [(0x248ceb4dcbbccd607ef5b8,3,15),(0x69f096da2cc31f5a5d62c4,3,31),(0x31117c1b43c9c562c8fe60,3,32),(0x7f19506194e6464c2e6f0,3,40),(0x59c6deb3924f12c266f3be,3,45),(0xc3ed91223597218403778,13,50),(0x26b583e7f5b7833df56274,13,61),(0x1ae29368b0ee7a07667a78,14,34),(0x4bdeb1b3de0b9900c775c,15,31),(0x1440b3badd5f41314aaaa,15,40),(0x6a7d951f4ff13b0c428bf8,15,45),(0x403822885550342126b862,15,55),(0x10c641be7f6ac4083dc736,15,61),(0x8ef2c04699e5140a1c1b2,16,55),(0x2fff55b7dfa7247c92e974,17,34),(0x4265938f1403247fd8dfd0,17,36),(0x74efc38851e5d9684eb1a8,18,35),(0x10e8636d92a99c01957d08,18,36),(0x17bcb756eace3372d92dbc,18,47),(0x28d07ddf51a9edb70671dc,20,35),(0x25491ee13378a58774d7ee,20,43),(0xa9d39c9208f45f23dc1f0,20,46),(0x17b3c044de40e9d91acf7c,22,47),(0x5e68d0a6b83d533c3ce60,23,36),(0x15e1c864551aa1296abc5c,23,51),(0x8d6f59858dfcc7eab30e98,24,34),(0x7a46904945609efe7894a,24,40),(0xed85c4e70215ddfe76b1a,24,43),(0x13f9fd54a4ca7461b49d18,24,46),(0x44b81ee9fcf781755578a0,24,58),(0x2a75cb52b82b3cce1f29b0,24,61),(0x1af35ee583f1e8d7c7e6b4,25,54),(0x68fe4a52b3b75a20787a,25,55),(0x60fd4608580fbfcddf6b68,27,36),(0x7e383c082d4e67f446963c,27,61),(0x1808ba428f72383da0d658,28,35),(0xabfc1b63fb9cc396c547d8,28,36),(0x1d17130047c8d94b053cb0,29,61),(0xe6829a3ac975bef4bef3bc,31,36),(0x152402799dde758724b9a8,31,45),(0x4d14879fae2dbca8014ea,31,51),(0x7abfce556b8732bc0f2ce8,31,58),(0x4a8bf80f21107ea15a8172,31,61),(0xea64b2c82593f0855e138,32,36),(0x10b09378787e6ef83ffab76,34,55),(0x84f2e1960a004fe35c10fc,35,54),(0x52d0b6631ce6061d437002,35,55),(0x87472fc13fdffa2943208a,35,56),(0x156bb67f23faff4ba4415a,36,38),(0x483c01e416bf25c7c2abe,36,42),(0xdc9ca79fb5ea897db479,38,61),(0x40155902ebc80906199c3,39,54),(0x959c461bad40ec622390,40,40),(0xc112656fa195506c7a49e,40,45),(0x27f87fa504d842399d9c5a,40,51),(0x6417147c311d63fb38acc,40,55),(0x101a8460350e26737520b,40,58),(0x2d28b29f7a1a3881314d2c,44,51),(0x13b802e194d1d28702efd4,44,56),(0xab70cf51f9aeb559cae555,45,50),(0x5a521ad1c4c99f7fe4d6d,46,46),(0x42a02c200b108a5abca4dd,46,47),(0x154c67cd555380e24119828,46,51),(0xf7e9c18cf03ab7cb90338,47,47),(0x63cbee9e5ff42a179eb51d,47,54),(0x1f138f8662625f92084fe5,49,49),(0x1d9bb20556d2df907c0b7cb,51,54),(0x61f705c1747f2764c80fe7,53,55),(0x114f1f1ac2ec3dc34ed14d7,53,56),(0x1e7fc9af5a5d745478e2c6,55,55),(0x20da2190d7841db49c43c7,57,61),(0xaa1fcf13a28e0f7377c36e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18072

namespace W113Vega13.C00.N18074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x260529412c28507c497fe8786,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x14a109b00f616e2dd48ccf6fc,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020a3e053b0a3a0a3805370f330620021802101913]⟩,⟨2,0x288f75f8f894314b54529fb38,0x110101000120,[.raw 2 0x35ddfdf 23 0x136020f3e053d0f380a33052f0a24021a061902171413]⟩,⟨2,0x1393ca81de25a9349c315bad4,0x110201000110,[.raw 2 0x35fdfd7 29 0x136021e3e28380537143314320f2e01283c240a2204190a1812174b19]⟩,⟨2,0x4bf8f32eb411dc3c6d2ffa816,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x36d2a46397f5fb507afcc7c6a,0x120100111100,[.raw 2 0x37df55f 23 0xa3e053b0a3a0a3805370f330620021802101913012b02]⟩,⟨2,0x102a2857134514399996ac64a,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x95d86c60aaeb4c291d735d34,0x110010001121,[.raw 2 0x35f7f5d 23 0x13e02143805371e360a330a310a240e19021804142313]⟩,⟨2,0x555a8cd07425238794eb47f82,0x120010001111,[.raw 2 0x37f7f55 14 0x13e02013a01350133013201310a]⟩,⟨2,0x139043f70d8d7e0ec78b0c536,0x1101001020011,[.raw 2 0x177dff5 25 0x13c02193e0f3d0f3a0a3505341e331424042004190c181e15]⟩,⟨2,0x4af8f8c7c988e31ad9df56ec4,0x1100100121100,[.raw 2 0x17df75f 10 0x13b02013d0139013306]⟩,⟨2,0x111542d955fb27146cd35d688,0x110101010021,[.raw 2 0x35dddfd 23 0x1e3e1e3c053a05352333012978240a200c1d5a13012f02]⟩,⟨2,0x1dd2949add7454d8fe0f49096,0x1001010111021,[.raw 2 0x1f7757d 23 0xf3e053d0f380a33052f0a24021a061902171413013602]⟩,⟨2,0x33efc63bba28658a074cb5144,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f02053e053c463a19371e354b33192d012846243223061d10125a19]⟩,⟨2,0x2873c95d742643ef3f3bb2f88,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013d02]⟩,⟨2,0x183dd1d89758716c6d9c752b0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013d02]⟩,⟨2,0x83982a44705480fb6fbab9aa,0x110001021011,[.raw 2 0x35fdf75 31 0x13e01350133060a3c0f3a0537053605331932192c052b012902191e184617]⟩,⟨2,0x835ca64f25f42f995ed24cd8,0x1010120101100,[.raw 2 0x1ddf75f 6 0x13d02013902]⟩,⟨2,0xbe402255a78f0c670b03504e,0x1001001210011,[.raw 2 0x1f7ddf5 38 0x143c14370f360a3514330f31052f0a2e0f2b1e231422081902133c1b013e013d013a01340209]⟩,⟨2,0x8c047d5845fedd977d09d812,0x110101210001,[.raw 2 0x35dddfd 29 0x53e053c463a19371e354b33192d012846243223061d10125a19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18074.length) := [(0xa80d8fbffe6e91f1a4d30e88,13,14),(0xbcc18d5ae9ee63b42fff4fe8,13,31),(0x965f82a3fc3eb6bf23417c466,13,60),(0xcc73d6c4778e2d1b0cf1710c,14,62),(0xc43277bc900f75c9dda73a37e,15,62),(0x34375c22157d2489d3e55103e,16,55),(0x113ef81f34f64af089ac6db6,17,53),(0xf9db2658b38457f4a41a3bfb4,17,56),(0x659c7f3b25845c253c11ac1e,18,57),(0xedde15c192337f3b2d636874,19,44),(0xaa7d87e8e69de0e87ea91414,20,58),(0x26f24986a46c76bd8c832100a,21,47),(0x3414f565e4b3e0089f6c7a9b4,22,25),(0x1093e208dce1c3bf6bf0a2a44,22,61),(0x17e2d540757c7b8f7d957702c,23,25),(0x321fb4f2e920b97c1689fcef8,23,35),(0xe0336ba16bc8a449d5ae38e,23,39),(0x450a6c98b6bd948cbfe0b7ffe,23,51),(0x6a7d4f4882b8658e97dc4bc8,23,58),(0x2ec44e8a8fdea7a87ac28148,24,25),(0x42dedb23ca3fb44f1b91a944,24,35),(0x531b975b6d2f9b53112c7f04,24,39),(0x68b28705f95e504f89e067ca,24,40),(0x19cd86dc63c7777d6bdf894c,24,42),(0xefc4577e561f93e4b1a43bf50,24,58),(0x14e6de7ba39e820bd72405dc,25,39),(0x3ae823269e776aa9ceb0611f0,25,46),(0xc147e321d26f28934e21a674,25,49),(0x1bd35c85b22caf628a8d92052,28,44),(0x3ef9f582020db6aa615d735d4,28,53),(0x6f0db64ba362d0903da89bac,29,31),(0x8235338b25b2ff9e7165d78c,29,44),(0x998b33f950ff6a4d2013c430a,29,54),(0xd5058833314fe5ccc9a2a133e,29,57),(0x1043b6acace73a760cfbbf410,30,32),(0x49e62acb9adf7d0f12706ec8,30,52),(0xe3ede85ba8045ecfd7c564e4,31,56),(0x99c58a9ee1780cfae0cd5caa6,31,58),(0x1283ebb6e9c2747573d146118,31,62),(0x20f24833e98e6e58331de3cd8,32,32),(0x2d2808e464b444b38cb8ccee6,32,52),(0x26605880bae5f5bb28918d93a,33,54),(0x21463c5c5d6b55c030c3b360a,33,57),(0x1969a57732a870cfb0acb5960,34,38),(0xb7cc3d5e4df91a6b575a07a,35,38),(0x24cd1cd953f0aac5c4cc8ad3a,36,38),(0x3dc9e9f627c40644435c4ef8,36,39),(0x3d0d7bdf09d82c36a2a9638a4,36,40),(0x1b6380e54b8351dcc11856962,36,42),(0xbe1ab99aa1dbb47dc55c2f8b,38,46),(0x6bb14f9b59011ec8088a7824,38,51),(0xf4f955f5e95cc503fbc66057,38,53),(0xdb0ecc028bcde02f01d67fcc,38,62),(0x2da78bd83c74fe4758b8227a4,39,43),(0x41b62f95b2c054653af36249,39,46),(0xd7a73e3abe48640cea6344c1,39,51),(0x9afe30ef495dd2334dcdda35,39,54),(0x183a6a5d1c52e1cdaa174d06,40,40),(0xe672f1779dffe17cc6658a53,40,43),(0x3cc167d937e8a1494174aaea1,40,51),(0x5f7f9ee2a1a75523ccaeeb94,40,58),(0x67c1c8acb015544cedcc131e,40,62),(0x18558ff823af9ebefdf88b106,41,46),(0x19c016091b47779df686da6db,41,51),(0x1d7ddcac3278d7d524961ba80,41,55),(0xc3690efb4be9f2afdf8f5667,42,51),(0x1e91dc56f113b8698614d3bae,42,54),(0x622fd8b6c6ea1928580ba132,42,56),(0x4113a0874a93af8259077f7f,42,58),(0x119210c6a63200584311a839a,42,62),(0x10281a80236ae796e22a5947a0,44,56),(0x38e7de81c226fd08635fc7f4c,55,58)]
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
theorem conclusion : AffineWireTree.Solves t18074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18074

namespace W113Vega13.C00.N18076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3bcdf1f3bd2dae63e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x37269406c2432a966,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x523a08d6fd9f316dc,0x2110010001111,[.raw 2 0x35f7f55 6 0x13f02013e02]⟩,⟨2,0x19365841ceba6136,0x1120010001111,[.raw 2 0x17f7f55 15 0x13f02013e013d013a01340233020b]⟩,⟨2,0x222531e9d7583ad8,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13e02013f02]⟩,⟨2,0x260df15607880c1e2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x817716de886f5d40,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x6c1cdfe696413c22,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13e02012d020304]⟩,⟨2,0x22691233c9fcaf2ee,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x358e0686619f7dd28,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13c02013a020304]⟩,⟨2,0x2736039847eea704a,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013a01350133020008]⟩,⟨2,0x2cca9d2eae7ac3d4e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013d02]⟩,⟨2,0x13f3d84084a9492d4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xbb584d5441f45e72,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18076.length) := [(0xfccf5a19483658ed0,3,14),(0x117ce9f6b11bcb4298,3,32),(0x46d485e2a4027e02,3,39),(0xc78b9bbfb9b002062,3,45),(0x90e9758dbe5a45056,3,53),(0x66e5f6a871719b72a,3,54),(0x5796d7e73d575068a,14,51),(0x41f8ea228db1a8724,16,46),(0x673ef29a12b7bb844,18,36),(0x9c0a86c2fa8f2e2d2,23,51),(0x752117b819c0f13ac,24,35),(0x2f3dac87ae46785b28,24,36),(0x428a2982e9447f50c,24,47),(0x1121fd765c45a34ce,24,57),(0x26917ae27e1322956,24,58),(0x6f086822310a2be66,25,46),(0x228da784ce0aab180,27,36),(0x3ac11fb3312c5fb78,27,57),(0x521e60ef506b9285c,29,57),(0x1c285d8370616a80a,29,63),(0x165404ec01f5ef7994,31,35),(0x724cecb299d7312fc,31,36),(0x3f5898531bac34e0e,31,51),(0x23f788e3350d228d4,31,53),(0xa586ba0b9bc497e08,31,57),(0x80aa59c0f36e7060a,31,58),(0x24634514351a2825a,31,63),(0x10acdfec176ef02dc8,34,50),(0x38bdeca7158c7ac3ae,34,55),(0x1227782a2cdb64f6c,35,40),(0x50a134bae0c8259ba,35,46),(0x83be9445200b7087c,35,50),(0x63c8be1989654e596,36,40),(0x4abe170396fb4b4582,36,50),(0x78a9999d6ed342205c,36,54),(0x1e26a3c9c741eafda2,36,55),(0x2db5b54a5aa32865,39,46),(0x1a2edccb1ce76cd,40,40),(0xe21c9c92528054a1,40,51),(0xb827130e50e127c3,40,57),(0x61de04cea7dac0c7,40,58),(0xa93b489264dd01b,42,51),(0x1671db71491d61f9f5,43,43),(0x34632fbb8f22da774c,43,47),(0x443ec2b9e70df3eec4,43,51),(0x2631f43a7148c7279e,43,55),(0x4b7d402c3accf4e6b,43,61),(0x21ae91c5ff374ce81c,45,51),(0x11acd5614f65e29b91,46,47),(0x192206f67025868f12,46,53),(0x268ea5cc28fab8d5db,46,54),(0x436244b67733d82c5,46,56),(0x1c416091fddf713725,46,58),(0x175de3b021ff0cb1fe,46,62),(0x7c4e3a9b3f12d1c3,47,47),(0x7c9a1065c1b06e3d5,47,50),(0x265ad450134ed7f8,47,54),(0x15547acd0d213506d,47,55),(0x3af5ea6167cece1ff,50,51),(0x1bb77c539bb25183df,50,57),(0x39fbe07c3da1a8879,50,63),(0x3459085eccea5fcc,51,55),(0x39ff9976f800eb71fb,51,58),(0x926b3d5d4da521c5b,53,54),(0x1b560adc1f991417d2,54,54),(0xf53e68652cb044ac8,54,60),(0xc38138ba09a9f9c69,54,63),(0x6c3fc9fe997c3f207,55,56),(0x186ab9b97e344d3a20,55,57),(0x12fea752bd68791a59,56,60),(0x202b08df62e27edc4,56,63),(0xe686cddc97568d756,57,58),(0x7c9908bf6cc7772b0,58,58),(0x3c41f507bda07aa331,58,63),(0x1fb660f2aef7573dff,60,60),(0x2b7f6b250dd819435,61,61),(0x1c96509f3acc734f5c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t18076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18076

namespace W113Vega13.C00.N18077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x22499,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,49919,0x1100100111200,[.raw 2 0x17df57f 12 0x13b02013f0132012d020308]⟩,⟨2,49224,0x1100100121100,[.raw 2 0x17df75f 8 0x13b020133020704]⟩,⟨2,32052,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,18930,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13f02012d020c020306]⟩,⟨2,16681,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13f013b0132020308012d02]⟩,⟨2,15436,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,16002,0x120100111100,[.raw 2 0x37df55f 12 0x13b013a0133020308012b02]⟩,⟨2,4468,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,25694,0x1101210000,[.raw 2 0x3f5ddff 12 0x13f02012d0222020c020308]⟩,⟨2,12320,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13f0201380132012d022402030a]⟩,⟨2,98388,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,32372,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013f013b0132020308]⟩,⟨2,7879,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013f020304]⟩,⟨2,23539,0x1110210001111,[.raw 2 0x15f7f55 14 0x1380132012d022402030a013f02]⟩,⟨2,0x23795,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013d02]⟩,⟨2,61533,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13c02013a020304]⟩,⟨2,0x338db,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,27773,0x110101210001,[.raw 2 0x35dddfd 12 0x13a01350133020008012f02]⟩,⟨2,10884,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18077.length) := [(1888,0,0),(2876,0,1),(3794,0,2),(3568,0,3),(3396,0,4),(3018,0,5),(3241,0,6),(4081,0,7),(3864,0,8),(2223,0,9),(4050,0,10),(4411,0,11),(2675,0,12),(1356,1,1),(4616,1,2),(4450,1,3),(2578,1,4),(4653,1,5),(2959,1,6),(3625,1,7),(3491,1,8),(2189,1,9),(3750,1,10),(4117,1,11),(1953,1,12),(1822,2,2),(4070,2,3),(2572,2,4),(3184,2,5),(3245,2,6),(3295,2,7),(2185,2,8),(4330,2,9),(3262,2,10),(2519,2,11),(4207,2,12),(1477,3,3),(2324,3,4),(3168,3,5),(3227,3,6),(3457,3,7),(2468,3,8),(3663,3,9),(3892,3,10),(2293,3,11),(4213,3,12),(0x3eed2,3,24),(0xa1fbf,3,35),(0x626248,3,36),(58885,3,45),(0x13e97a,3,46),(0x14f84c,3,47),(0x27cd34,3,53),(0x138645,3,55),(0x1770f2,3,58),(0x13a96f,3,61),(2393,4,4),(2673,4,5),(4127,4,6),(2989,4,7),(4782,4,8),(2676,4,9),(3164,4,10),(4731,4,11),(2441,4,12),(1909,5,5),(3189,5,6),(2733,5,7),(1991,5,8),(5333,5,9),(2801,5,10),(1045,5,11),(5220,5,12),(2027,6,6),(2678,6,7),(4321,6,8),(2618,6,9),(2969,6,10),(4640,6,11),(2208,6,12),(2378,7,7),(2754,7,8),(3743,7,9),(4153,7,10),(2614,7,11),(4612,7,12),(2117,8,8),(3546,8,9),(2805,8,10),(4307,8,11),(3262,8,12),(1316,9,9),(3765,9,10),(3110,9,11),(2586,9,12),(1856,10,10),(2923,10,11),(4409,10,12),(2805,11,11),(2496,11,12),(1768,12,12),(0x6b043,14,36),(0x52e21,18,35),(0x56b34,18,36),(0x2eb20,18,51),(0x34fb1,18,57),(0x132ca8,24,34),(0x4d9bb,24,35),(0x743f3,24,36),(31332,31,34),(0x4d6a8,31,35),(0x6d9eb,31,36),(0x41337,31,51),(0x49f65,31,57),(0x15fc87,34,55),(27730,35,40),(0x66f30,35,46),(0x189b61,35,50),(11093,36,40),(0x31cb07,36,50),(0xe527f,36,54),(0x112713,36,55),(0x304388,36,58),(0xd66ea,36,63),(7292,40,47),(50083,40,51),(8620,40,57),(8059,40,59),(0x9c2bb,43,46),(0x1152ed,43,47),(0x2233d7,43,51),(0xd5f85,43,55),(0x4ffc2,43,57),(65031,43,59),(19921,45,56),(0xc3631,46,47),(0x6ca85,46,51),(0x7da9d,46,53),(0x3cd3f,46,54),(0x104e5e,46,58),(40480,46,61),(30790,47,51),(58393,50,57),(0x3d6c7,51,53),(0x42ac2,51,56),(0x1446ba,51,58),(0x4b170,51,60),(0x69d68,53,55),(62780,54,57),(32105,55,56),(0x7421e,55,57),(51387,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23567,![0,2,1,-1,1,-1,-1,-3,2,0,-2,4,-3]),(722,![16,-16,-15,-7,7,-13,-22,40,-1,2,22,-8,30]),(2426,![17,15,16,-6,0,-30,-1,-1,-2,-17,3,40,3]),(1462,![6,25,34,21,-40,10,-12,4,-31,-4,15,-20,14]),(8,![31,-6,13,16,-5,-29,-13,36,-18,-22,40,0,35]),(93,![22,-5,-18,-3,34,-39,25,-8,29,-24,-4,40,-17]),(337,![16,25,-32,2,18,-28,11,-12,-13,40,-21,-23,39]),(2572,![15,1,12,19,-19,-7,-16,40,-9,-8,23,-10,9]),(1849,![9,9,14,-10,-5,-17,2,3,5,-16,8,40,-29]),(162,![6,35,8,-40,-15,-23,6,-9,-17,13,8,-16,16])]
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
theorem conclusion : AffineWireTree.Solves t18077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18077

namespace W113Vega13.C00.N18078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,79794,0x1100100121100,[.raw 2 0x17df75f 19 0x13b020a3c05390f33021f02190218040d140f]⟩,⟨2,92419,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x1b6dc,0x110201000110,[.raw 2 0x35fdfd7 14 0x13602013c013901380137012b0a]⟩,⟨2,0x1c821,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,81531,0x20110101100,[.raw 2 0x3fd775f 10 0x13c02013b0130012b06]⟩,⟨2,79003,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13c02013b01350130012e012b0a]⟩,⟨2,25982,0x10210101100,[.raw 2 0x3df775f 14 0x13c020139013801370136012b0a]⟩,⟨2,0x25bc6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,21840,0x1001210111001,[.raw 2 0x1f7757d 14 0x13c013901380137012b0a013602]⟩,⟨2,37715,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,99760,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,76246,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,22027,0x110101210001,[.raw 2 0x35dddfd 12 0x13a01350133020008012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18078.length) := [(7566,0,0),(14024,0,1),(14275,0,2),(13730,0,3),(14148,0,4),(13965,0,5),(13305,0,6),(13381,0,7),(13681,0,8),(13919,0,9),(12910,0,10),(14138,0,11),(14846,0,12),(0x2cb8d,0,60),(7313,1,1),(13717,1,2),(13874,1,3),(13942,1,4),(13059,1,5),(14211,1,6),(13653,1,7),(13375,1,8),(14281,1,9),(13878,1,10),(14298,1,11),(14142,1,12),(7346,2,2),(13780,2,3),(13535,2,4),(14135,2,5),(13166,2,6),(14052,2,7),(14084,2,8),(13267,2,9),(13775,2,10),(14067,2,11),(13867,2,12),(6938,3,3),(13793,3,4),(13785,3,5),(13964,3,6),(13944,3,7),(13825,3,8),(13880,3,9),(14032,3,10),(13880,3,11),(0x2fed99,3,12),(0x7c713,3,15),(69486,3,24),(0x8a20a,3,25),(0x57601,3,26),(0x458682,3,35),(0x1e25b8,3,43),(0x2861ef,3,53),(0x84143,3,55),(59213,3,56),(0x435421,3,60),(7374,4,4),(13814,4,5),(14053,4,6),(13185,4,7),(13953,4,8),(14264,4,9),(13078,4,10),(14006,4,11),(13580,4,12),(7545,5,5),(13339,5,6),(13714,5,7),(14343,5,8),(13418,5,9),(13401,5,10),(13198,5,11),(13938,5,12),(7299,6,6),(13787,6,7),(13573,6,8),(14391,6,9),(14173,6,10),(13834,6,11),(13711,6,12),(7357,7,7),(13919,7,8),(13450,7,9),(14793,7,10),(13873,7,11),(13547,7,12),(7186,8,8),(13504,8,9),(13792,8,10),(13740,8,11),(13242,8,12),(7237,9,9),(13648,9,10),(13938,9,11),(14105,9,12),(7570,10,10),(13836,10,11),(13442,10,12),(7253,11,11),(13682,11,12),(0x79d96,11,60),(7830,12,12),(0x2467c,14,34),(0x436e2,14,36),(0x221a7,14,57),(28191,17,34),(43050,18,35),(13310,18,46),(0x1a5975,24,34),(0xdb47b,24,35),(0x869ce,24,36),(0x30320,24,43),(22851,29,51),(288,31,51),(0x5108e,31,59),(0xa9527,32,36),(0xdd345,34,45),(0x86ace,34,51),(0x4bab0,34,54),(0x1f9dd,34,55),(0xa79b2,34,60),(0x18c99d,35,43),(0x1ae198,35,46),(40676,35,51),(0xb0ead,35,54),(0x33155,36,44),(0x13579b,36,45),(0x25e8cc,36,51),(0xcffac,36,54),(0xb5516,36,55),(45141,40,51),(1006,40,55),(0x47e44,43,46),(0x144376,43,51),(2909,43,55),(50179,43,57),(0x5d756,43,59),(0xec3a7,43,60),(82472,44,46),(0xa27c7,44,56),(0xbbfb6,45,50),(0x2bb20,45,51),(0x686af,45,57),(0x94a44,45,60),(78150,46,46),(99040,46,49),(0x1b565,46,51),(0xb2e88,46,53),(0x2277d,46,55),(0x40a7a,46,60),(0x3182c,51,53),(0xc92e3,51,54),(0x77cbc,51,57),(0x9261a,53,56),(0x3939a,54,54),(0x67d53,54,57),(0xc4bea,54,60),(0x9cc75,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16629,![2,-1,1,0,4,-3,-4,2,0,-1,2,3,-1]),(84059,![1,-2,-1,0,1,0,1,3,-2,-1,1,-2,4]),(51413,![2,-4,-4,0,1,2,1,2,3,1,-1,-1,-3]),(232,![39,-5,15,-6,14,21,-22,-23,3,-2,-40,-1,26]),(1707,![11,15,25,0,9,-29,-13,5,8,-10,-2,40,-35]),(30232,![3,-4,-3,0,2,-1,0,4,0,1,1,1,0]),(359,![29,-40,-28,0,18,-14,-3,38,2,13,14,7,-1]),(178,![17,11,19,0,-35,-13,-13,21,-17,-11,20,7,40]),(705,![16,38,-29,0,22,-40,30,-25,-31,39,-13,17,27])]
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
theorem conclusion : AffineWireTree.Solves t18078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18078

namespace W113Vega13.C00.N18083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,92683,0x1001010111021,[.raw 2 0x1f7757d 8 0x13b022204013602]⟩,⟨2,0x2c3da,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0224020306013002]⟩,⟨2,0x213eb,0x2100100111100,[.raw 2 0x37df55f 8 0x13d022404012b02]⟩,⟨2,96584,0x110101000210,[.raw 2 0x35ddff7 10 0x13602013a0203020006]⟩,⟨2,41430,0x110101000120,[.raw 2 0x35ddfdf 8 0x13602013b022204]⟩,⟨2,0x191f3,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013c022204]⟩,⟨2,54831,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,39348,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,66191,0x1001010110021,[.raw 2 0x1f775fd 10 0x13c0222040136020304]⟩,⟨2,54276,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013d022404]⟩,⟨2,22106,0x1001100111200,[.raw 2 0x1f5f57f 23 0x53d0539053705360533052f021d061802121413012d02]⟩,⟨2,48505,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,28324,0x110101000211,[.raw 2 0x35ddff5 10 0x136020004013a020304]⟩,⟨2,17726,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020704]⟩,⟨2,3598,0x2001011010011,[.raw 2 0x3f75df5 10 0x13c0201390138012d06]⟩,⟨2,7899,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02053d0539053705360533052f021d061802121413]⟩,⟨2,6220,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18083.length) := [(10803,0,0),(21181,0,1),(21698,0,2),(21465,0,3),(21818,0,4),(21181,0,5),(21008,0,6),(21657,0,7),(21059,0,8),(21245,0,9),(21382,0,10),(21441,0,11),(21684,0,12),(11003,1,1),(20819,1,2),(21198,1,3),(20891,1,4),(21654,1,5),(21917,1,6),(20618,1,7),(21560,1,8),(21568,1,9),(21573,1,10),(20926,1,11),(20997,1,12),(11145,2,2),(21713,2,3),(21868,2,4),(20881,2,5),(20602,2,6),(22449,2,7),(21023,2,8),(20795,2,9),(21294,2,10),(22197,2,11),(22004,2,12),(10750,3,3),(21679,3,4),(21202,3,5),(21041,3,6),(21798,3,7),(21178,3,8),(21174,3,9),(21283,3,10),(0x208b6e,3,11),(21637,3,12),(0x63e7fa,3,34),(63028,3,40),(0x10b792,3,45),(0x2410ac,3,47),(0xa0eb7,3,59),(0xe2d9e,3,60),(0x1dafa4,3,61),(11217,4,4),(20953,4,5),(20652,4,6),(22053,4,7),(20571,4,8),(20967,4,9),(21416,4,10),(21453,4,11),(22290,4,12),(10877,5,5),(21775,5,6),(21016,5,7),(21772,5,8),(21638,5,9),(21307,5,10),(21054,5,11),(20829,5,12),(11094,6,6),(20411,6,7),(21877,6,8),(21901,6,9),(21476,6,10),(20955,6,11),(20706,6,12),(11541,7,7),(20982,7,8),(20712,7,9),(20929,7,10),(22080,7,11),(22125,7,12),(0x37dc28,7,35),(67326,7,40),(0x34e33b,7,57),(11053,8,8),(21750,8,9),(21261,8,10),(21372,8,11),(20587,8,12),(10907,9,9),(21493,9,10),(21142,9,11),(20893,9,12),(10762,10,10),(21163,10,11),(21388,10,12),(11084,11,11),(21595,11,12),(11175,12,12),(0x27196,13,46),(1224,15,40),(0x4d541,15,46),(11020,16,40),(39796,18,34),(0x2d99a,24,35),(2725,24,40),(0x46710,24,57),(0x19939,29,46),(0xb8b91,31,57),(5578,32,43),(0x53df2,32,56),(0x1dee78,34,35),(0x116f2b,34,51),(0xc83cd,34,53),(0x173e42,34,55),(0x286af,34,59),(0x16d8cf,34,61),(0x3059c5,35,43),(0xf10fc,35,47),(0x227a2b,35,58),(93328,36,40),(0x6ae73,36,45),(0x104c65,36,46),(0xf5f21,36,51),(0x13354b,36,52),(0xc0e59,36,54),(0xe212c,36,57),(0x3bb5e7,36,61),(6179,39,57),(0x1965d,40,51),(35577,40,53),(29198,40,56),(16900,40,57),(6416,40,58),(11666,40,59),(0xa99dd,43,45),(0x6305f,43,51),(0x20c8d,43,57),(0xf070f,43,58),(0xaefbf,43,61),(0xd5429,45,56),(66340,46,50),(0x6fc04,46,51),(0x33393,46,54),(19863,46,56),(0x3e3f2,46,57),(0x17f073,46,58),(0x5eb8f,51,53),(0xb7d68,51,56),(0x59250,53,57),(52854,53,58),(91556,54,57),(0x1ae0e1,56,58),(0x1ab94e,56,61),(0x751e9,57,57),(0xda093,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1192,![18,-13,9,-11,-12,-1,-9,-28,23,20,8,17,-40]),(0x4c2eb,![0,1,-1,-1,1,-1,1,-4,-2,1,2,-1,1]),(1075,![3,9,-14,-6,10,-13,11,-40,-18,9,22,-12,14]),(4206,![2,-2,4,1,4,-2,-4,4,-3,-2,0,2,4]),(782,![16,-23,37,13,35,-23,-35,40,-27,-22,-3,21,35]),(1402,![11,12,-16,3,26,8,-9,-8,-18,-3,4,-40,7])]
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
theorem conclusion : AffineWireTree.Solves t18083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18083

namespace W113Vega13.C00.N18085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1ffc1ab7c324d8aea6185fc50,0x1120010001110,[.raw 2 0x17f7f57 40 0x13e02048d3d06873903903710b433058a2e06872c202a102934286e20321d02f21c02f21814c11b]⟩,⟨2,0x63eec8b146f3e55ed0f61a6f4,0x1110020001110,[.raw 2 0x15fff57 32 0x13e02463d1e3c0f3428336e2e5f2c06280621041f0a1d04192018101701be1b]⟩,⟨2,0x5d0e5072678500df66fb729b8,0x1110010001120,[.raw 2 0x15f7f5f 25 0x13e02053705340a330a310f2e1424021e041d021902131915]⟩,⟨2,0xe4ccf41d09eb7d6ae5ebcf40,0x1120010001111,[.raw 2 0x17f7f55 41 0x13e02000406d23d09fb3a079d3904a63609b03409b0334b2e06291c28062704a6225a205a1d0def1b]⟩,⟨2,0x3eac1ad2901af60f4ec7d7ea8,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013d013a0138020308]⟩,⟨2,0x3de2ce61292e4c223c7a00650,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d02053e05390538053705360a33052e0618021202111415]⟩,⟨2,0x4ae8c1b4b53baadc631804586,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x56ce57afcfb099636daceadda,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a0203020006013602]⟩,⟨2,0x4e54d7291a26f9e2f7544998c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x5b37de0818d3d2596aa891894,0x110201000110,[.raw 2 0x35fdfd7 32 0x136022d3e733d053c2d3b783869370532642e0928041f141d1e1a2c18029d1b]⟩,⟨2,0x436a1e4c4e99a4cf4ca0fd654,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a0203040136020004]⟩,⟨2,0x1bb1bb7b597b9fd4c3f2496a2,0x1010010200110,[.raw 2 0x1df7fd7 27 0x63e043d053a053904360133012d0423082202190a150134020004]⟩,⟨2,0x636f15e36f0a88e7331a3c624,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0224020306013002]⟩,⟨2,0x17d7f03bdfbfc1597b25e0cd8,0x11211000011,[.raw 2 0x3d75ff5 17 0x13d0134013206013e01380137012c0209]⟩,⟨2,0x31ccfd1fdb478c298bd9fdf58,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x487f49417d0b44feed292596,0x1100200111100,[.raw 2 0x17ff55f 17 0x13e01380137012c0209013d0134013206]⟩,⟨2,0x8f0a0f8ddbca6d3a480f2b2b0,0x1100100121100,[.raw 2 0x17df75f 15 0x13e01380137012c02090133020704]⟩,⟨2,0xe688600880f4d0eb2a867e80,0x1001010100121,[.raw 2 0x1f777dd 33 0xa3e053c053a0a390532192e0a24021902130412020e1e17013e01340133022408]⟩,⟨2,0x13229bc48443067642ef642e2,0x1020110101100,[.raw 2 0x1fd775f 31 0x643e643d553a01fa39322e0428141f141e1a18141706151a0f02ed19013002]⟩,⟨2,0x508fb61583d190da6ca47bde,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x8a7ff26fc7ec1572a115f2d46,0x1001010110021,[.raw 2 0x1f775fd 10 0x13c0222040136020304]⟩,⟨2,0x4a9a478e592294477a301bb90,0x111001020011,[.raw 2 0x357dff5 10 0x13002013a0224020306]⟩,⟨2,0x2ebdaedf4c8c3ff5ce9ee632,0x1001100111020,[.raw 2 0x1f5f57f 12 0x1380133012f022408012d02]⟩,⟨2,0x1b20b218f057c03f15bd598,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x12b050e15d6da0d6ff744d58e,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x11c9844533488fc34e92aab5a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3c5a1698d08d017e027c31b90,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x1d974df98df7020410861b5f8,0x110101010020,[.raw 2 0x35dddff 34 0x13e013d01380133012c0a3c3e373b3c375a2f782e052b012a0c1f22162412028915]⟩,⟨2,0x40353f2d4561388ef62564d8c,0x110101011020,[.raw 2 0x35ddd7f 33 0x13e013401330224080a3e053c053a0a390532192e0a24021902130412020e1e17]⟩,⟨2,0x5b45e2fdce050766b0f8874a8,0x1001011010021,[.raw 2 0x1f75dfd 27 0x13c020a3e033d0839033603350834082e02230c220221021d0d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18085.length) := [(0x25b8a5f660fcd22b4dd4908ec,3,41),(0xae13feac19b26e6852333cbb4,13,18),(0x13d0fadf3b7d85de8858399ee8,14,62),(0x7c3abeb5b2018e3366ef3268,15,22),(0xd8800ac368343acd3cece1d9e,15,55),(0x929ee9cf15c2855ea4e59e76,17,53),(0x840c810c4878410a5d3211ca6,17,56),(0x7daa749b5e17a01f6ccbc344c,18,19),(0xc9607b0307372bdc0a26ce94,18,25),(0x2825e70ada848eb2735ffb49a8,20,46),(0x1c7b9f58b1270ced42dcb2490,22,22),(0x2b9f3c5e5419137d6e6d8b0a8,22,26),(0x1a8084badf10209df43d561990,22,62),(0x1a5c2e37561e98c6e5ea3dff42,23,57),(0x477bcc9e5424f9c38c440c6cc,24,24),(0x20e8e67c872d891d71e86d0ce,24,40),(0x45b6e0b42ffc457967fb8220,24,42),(0x58257c7e941111b378c509da0,24,58),(0xb1c522f3bacd960e8938fca54,25,25),(0x18f995a2d83b03e5d085e27a,25,43),(0x32223f100001ece0b6fc60ed4,25,49),(0x6e5a91fb81980f71498d72750,25,57),(0xad4236482ab0e70a827d83d2,26,40),(0x2efa4718bcd56ef891eecbcf2,26,57),(0x1ca501c6b4a109b5429a8c4166,26,58),(0x53bc10944d450bb83f97eec3c,27,61),(0x151ca1c115b4e3443deeae44,28,32),(0x395266658dbb90459c8a1b4fc,29,29),(0x353b42a96332f19807c2c10d4,29,32),(0x6d2b0a05036a1bbdc2949e24c,29,52),(0xc3b8ea8fae448fd74da15467e,30,57),(0x43cb517db0ad1c2f6c0dd71d0,31,31),(0x179138bc5cc5cd6cac5435e0c,31,40),(0x14b928ee1550d3d482f4050784,33,62),(0x602b9b9c5d4daca01dca831aa,35,38),(0x2262ff1eb9549776e308df81d,38,46),(0x1fa5607f4843b3dafa784c8ab,38,53),(0x4f5829f457c511db7e2b501f8,38,56),(0x32767934e070f8a07e0f2df18,38,57),(0x2eaba336a8ed536e202d1b815,38,61),(0x3997222c3025c96270981b9f,38,62),(0x1931116fb223c278bc849ca1e,39,44),(0x13990b721ad4a16566345275f,39,51),(0x22b3f33a7b513bc44091a9c6b,39,54),(0x193790d9ba6f3793644a391e9,39,61),(0x301716dd1044bc28e5424505a,39,62),(0x325bb155c39a89e41ef62e2d,40,40),(0x56e08ffca166a6eae95d1324b,40,46),(0x455900c46a597ac1710d1bac6,40,51),(0x125552ce15083c39c4276bd35,40,52),(0x9d9e2a960aad39f9af96db41,40,59),(0x2c9d427b6e6153e8ec7d60321,40,61),(0x3a9e5693ec376998c810b40a2,40,62),(0x2909053a2e306ead932947c36,41,46),(0x7cd77c32edc3a62dbfe8bb3a1,41,51),(0x204d0ab2a22914a67ea5c38a,41,52),(0x208e7a7f19310b3a6783af979,41,57),(0x20400753f98675582d322290d,42,44),(0x39f16797b551faebc3673f7cb,42,46),(0x293ac5c9aee5ef87bc9ef6a4a,42,61),(0x33d47bbbf7e00dc786741f076,42,62),(0x8dc152b3595c078a85441b1a,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18085

namespace W113Vega13.C00.N18087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x92e466f32ccb4b5b9933554,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13f020138012d012b06]⟩,⟨2,0x42ff22026d4e9778913de14,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13f0201340132012d06]⟩,⟨2,0xd72486ea83a07906f0cb28,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13f020130020704]⟩,⟨2,0x138afdc22dd3ca2f230fb50,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a0203040136020004]⟩,⟨2,0x495cac3158f18dc99307248,0x110201000110,[.raw 2 0x35fdfd7 14 0x13602013d013a0138020302000a]⟩,⟨2,0x3a12dcab2de4cdfd85cb8d0,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013c022204]⟩,⟨2,0x500619535b7cf232cc64fc8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x78f3dfc061ef73e6d960bc,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,0x31f0d0388fa311d48ae48f8,0x1001010110021,[.raw 2 0x1f775fd 10 0x13c0222040136020304]⟩,⟨2,0x7b942c36e068821e53e0f6,0x1001210110001,[.raw 2 0x1f775fd 14 0x13d013a01380200080136020304]⟩,⟨2,0x4f8bc8acf2f7afe5ca3dc2,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013a020304]⟩,⟨2,0x42c3ed6f59321ce321fc0c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0134012d06]⟩,⟨2,0x29cb1af011468cd9aa0506,0x11211000011,[.raw 2 0x3d75ff5 14 0x13d0134013206013f0138012d06]⟩,⟨2,0x84b5adb7ae0bb6d473ff66,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013f0138012d06]⟩,⟨2,0x352008687b0a11c6b4d1e2,0x111011000211,[.raw 2 0x3575ff5 10 0x1340132012d06013f02]⟩,⟨2,0x1d585a19929b0ff616f0cde,0x111011020011,[.raw 2 0x3575ff5 8 0x130020704013f02]⟩,⟨2,0x8b85b1f2d84b9df3b5b34e,0x111211000011,[.raw 2 0x3575ff5 14 0x13d013801340132012d0a013f02]⟩,⟨2,0x278ba5c520e289386b8ae00,0x101102111000,[.raw 2 0x375f57f 10 0x13402013c0139012d06]⟩,⟨2,0x17f3b326c08b1ef8d69920e,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020704]⟩,⟨2,0x1784f4e31bbe66ab5b0508,0x10211000111,[.raw 2 0x3df5fd5 21 0x53f0f3d05330a320a2c061f021802151911013802]⟩,⟨2,0x419dea0bbe252302275d2a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x56ff147dd64b37192edd12,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x492c7682c41bd02679b252,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013f0134012d06]⟩,⟨2,0x7695a199c5f0c9e083b744,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13c0201360222020306]⟩,⟨2,0x1223996395d706b305970,0x1010010200111,[.raw 2 0x1df7fd5 19 0x13f013d0132012d02230222020c020f013402]⟩,⟨2,0x23db0ac2bb712a37181974,0x21001010011,[.raw 2 0x3f7ddf5 12 0x1330201390138012d020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18087.length) := [(0x114438b1bfe83ab549043b4,3,39),(0x45c79c9f236c39250e6a668,3,40),(0x67020abd5d93ce47a630348,13,13),(0x11b5df88c179a04104cd3610,13,35),(0x72c3b657b1981f4ec4f152,13,53),(0xea9fc11ad5e55d50c969de,13,59),(0x1f42f0ccaf8611a5c85d848,14,14),(0xc58ae4065a641e87161989c,14,35),(0x52169ce52381a3c407883e8,14,45),(0x87f345f52388bc7cb3fdb02,15,55),(0x24ae6c48435ca172514595c,16,31),(0x23a2c3d7cbe560f61b75244,16,45),(0x45032eafab485d7bc200d88,17,56),(0x35eb0f1ca857eb33c18b20e,20,46),(0xb05ed4ad8ae30ff5902c0de,22,45),(0x28f3e3513090fd08be29960,22,47),(0x22dd533e7798e85522104e4,23,46),(0x10224d646671d3051ee67fbe,24,46),(0x1a602ce90bf5949913664e,24,61),(0x7d60bb76b971ae6c796d90a,25,51),(0x8445318d39f59e8c12e157e,25,56),(0x2ad81347ea7621e96b79740,26,34),(0x1a7879b678781ae116a11920,26,35),(0x89a95e6e57b9768290a33c,26,40),(0x635fa47f0011c6ddb3f7cc4,26,56),(0x7f3b0ee687f24362fe6b84a,26,57),(0xf8f6add6c48d177da04a3c,27,61),(0x313251103dfe7eedcb17a28,28,46),(0x3e6821b00e83467197a02cc,28,61),(0xc1bf3a8bcdb61de7c4b0db6,29,61),(0x1cdd92379e6ea16c27a7048,30,46),(0x54c30c8b57a8225ea2dac14,31,31),(0x7b704f364bf2bd87777bbda,31,57),(0xf051631d319b0c9c1a83ae8,32,56),(0x76dd07fa3aec25253b1e76e,32,61),(0xe7403ba931d220475492168,33,56),(0x2732dc7e98134efa3e48ce6,33,57),(0x262595d1c7f45183dd005e2,35,38),(0x34aecb1bca3de89cd16e892,35,39),(0x787360c1b7f04f55f84a70,35,40),(0x1c0c32ad28ea6f464bc826e,35,41),(0x1c513e74b98250df50f3e3,38,53),(0x45e98ee91fcd64436c8ff6d,38,56),(0x1b0f30327821315f2beed90,38,57),(0x42ef9b6933a3d05639de4e0,38,61),(0xa04b10351819670261afc8,39,45),(0x963026c82b69545372088e,39,47),(0x1f0eaee5d113fba2523579,39,51),(0xdaa30a6e3d905a7461bbf,40,40),(0xc0b904b97373ca851ce2e1,40,45),(0x8a2d35de1f2c83a2b97f43,40,46),(0x7a4d970d1c62700be9475e,40,48),(0x16e46ebd7e2399e4363d1d,40,55),(0x1b18bd5c25123d7e676d522,40,58),(0x1b477ae413090921ed43b2,40,59),(0xcb70ed1041f9a859eabc77,40,63),(0xb8206f30d574a36643efcd,41,46),(0x6205ffd5ae0f908c5164af,41,51),(0x4386481e72d786d03af805,42,46),(0x51963553d7e69866daccbb,42,63),(0x7c3e5d7d0a2632f12cf78d,46,46),(0x134db5bab3cc665ac197a44,47,47),(0x379e11488e32f44f4597f0d,54,54),(0x419428d8cba85368d4462db,55,55),(0x340f11f015073c458fde644,61,62),(0x44da04ffac3bc2df6a62959,62,62)]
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
theorem conclusion : AffineWireTree.Solves t18087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18087

namespace W113Vega13.C00.N18088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x30425529b14bb942276f66,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306013f02]⟩,⟨2,0x32be398832585da54119a,0x1001010111200,[.raw 2 0x1f7757f 12 0x13a020304013f0137013606]⟩,⟨2,0xb5f9bfaafb5e7dadabeaa,0x1001010111201,[.raw 2 0x1f7757d 12 0x13f013a0137020308013602]⟩,⟨2,0xd2a0d4ba2cc331b411746,0x110201000110,[.raw 2 0x35fdfd7 16 0x13602013f013d013a0138013702030c]⟩,⟨2,0x96bf04507f2041ba07216,0x110101000210,[.raw 2 0x35ddff7 12 0x13602013f013a0137020308]⟩,⟨2,0x1d9d1e2d17d71dd5fe0210,0x110101000120,[.raw 2 0x35ddfdf 8 0x13602013b022204]⟩,⟨2,0x10b805b02cc6ed79a59500,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13b0139012c06013f02]⟩,⟨2,0x108ac51fa3856cffcc622c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xeab1228d4ecfbacb3a2a8,0x110101001120,[.raw 2 0x35ddf5f 10 0x136020304013c022204]⟩,⟨2,0x8e516f63d7bb8d1b6f854,0x110101020011,[.raw 2 0x35ddff5 10 0x130022404013a020304]⟩,⟨2,0xf69720b9795baaccca294,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,0x1c2c0c3a1ac75bf6f77d9c,0x1001010110021,[.raw 2 0x1f775fd 10 0x13c0222040136020304]⟩,⟨2,0xec3317691bec178f28344,0x121011000011,[.raw 2 0x3775ff5 21 0x13f020f390537053605350f33021a0218060f1911]⟩,⟨2,0x17bb1c69357a648e6f09cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9673cb80ae6e214887d5e,0x111021000011,[.raw 2 0x357dff5 10 0x13f02013a0224020306]⟩,⟨2,0x17ab95fbcb5522490d94c,0x111012000011,[.raw 2 0x3577ff5 10 0x13f02013b0139012c06]⟩,⟨2,0x1ecb4e9fcdd4f0e351126,0x111001020011,[.raw 2 0x357dff5 10 0x13002013a0224020306]⟩,⟨2,0x1265c7de075cdc946e95c4,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020704]⟩,⟨2,0x9cd9919451e5333262012,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18088.length) := [(0x4206f9b309ffa0ac717dd8,3,16),(0x3b9bc82801d69fb5a5e458,3,31),(0x4d443d75ede99d7d2d71c,3,40),(0xf3a6a6d61d7f8462fbca0,13,13),(0xf46bde72af10be4f6700b4,13,35),(0x7bf16de29bbef3c481904,13,51),(0x28e8d808274c13bb9c4d5a,13,55),(0x22062320a2e2e09b78ae84,13,59),(0x136777b40995590ecd6336,13,60),(0x25350435c3dfcd85a3ef32,14,45),(0xb54b2ddd7c8ed2e1c1644,14,47),(0x944cef4b32e7f383bc5d7e,15,55),(0x2e0179e38d5639108f05e8,15,57),(0x5ff2fbb3b49859aba0d5d0,16,35),(0x6d9b217c2b2ad53a5a3546,16,45),(0x438c845ebdd346e212e9a,16,57),(0x47edb664ce42282f90b092,17,56),(0xd51cbbbf18620746815ee,18,53),(0x1252da3eb017e84f1b76a0,18,56),(0x14284db3254492a451f1c0,21,57),(0x8a0fdf4d364fc05a64110,22,45),(0x181168d3c26baf3da4b0f2,22,53),(0x86d119e597b159f2f403c,23,57),(0x5579d41d3f598811f31c70,24,34),(0x3125ba521cd600a032c552,24,46),(0xf894460e75575a3253e90,24,61),(0x8444f1a6b2f02612b777c0,25,35),(0x2301fc73ef8c59b59f2b7e,25,51),(0x52b41672d599259732af8a,25,56),(0x34b064144232734bee8ece,25,57),(0xc0eae03b4d7752145ab20,25,58),(0xa1da42ca1e4ebdb63c6f58,26,35),(0x270ce88e8d13d75d5b5ab0,26,55),(0x1a693bd4c49534c3217376,26,56),(0x22498235b8f8748a6b1380,26,57),(0x29602beb98f7dc02778656,27,46),(0x1a5e710f9e1a6f54cb695a,29,51),(0x29fd2754f870d99af568c6,30,57),(0x9354e921f4e997527c8a0,31,31),(0x3ecaa903423c8b295d8796,31,57),(0x3d2129ace1854b71a8b2ec,31,63),(0x52eab82bc66c8c60c0594,32,34),(0x4625855a5f67710d37b028,32,36),(0x99d11717eeb971f630787a,32,56),(0x339d0dab9e7c422f1d8b78,32,61),(0x2483ca65d350b22f604f90,33,55),(0x5601163e594b6eabaad9f2,33,56),(0x9da753c706be1297070d4,34,38),(0x11351a4165bdbb2914eb79a,34,58),(0x4cd5e41435fb3fe597bf2,35,39),(0x2c5dc96c6c179532a2816,35,40),(0x452f3dc80da4d8292ad4f,38,56),(0x6a94c892f80d8da361d9b,38,61),(0x44ac00f963418927490f3,39,53),(0x637b2236d0d476fe3485a,39,57),(0x431224311075dab692c,40,40),(0x320c7643cd37a05930baa,40,51),(0x57e5a593a5ed3941aba3e,40,58),(0x76411ebf0847c93ab37a,42,57),(0x2fbec14dfc3958ca8cb008,44,61),(0x1fc2fc1ca7b2e53922c3b9,46,46),(0x3c6e1e3dae4dd405dbfeda,47,47),(0x1767c23fff38b4e02aadc,51,51),(0x183d8f18c9b32d10457d94,51,53),(0x4ea1ab6fdaea3162ffd90d,51,55),(0xe5c13e92b7e49f0b98aa7,51,60),(0x47a3f760d45aa4082bbe1a,52,61),(0xf8ca2426b7ffbb3f416e8,53,53),(0xa30a3546c1ed0506f91643,54,54),(0x227a1474e59d4e75d5a9b9,55,55),(0x40e049a01ebefaa2ff25a5,61,62),(0x268a674ff4ef2dd2356ef6,62,62),(0x8388a5758f57b497bb63db,63,63)]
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
theorem conclusion : AffineWireTree.Solves t18088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18088

namespace W113Vega13.C00.N18089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa628e6ea718d67f2,0x110101000210,[.raw 2 0x35ddff7 12 0x13602013c013b013a020008]⟩,⟨2,0x48e190d4b545613b8,0x1000110121100,[.raw 2 0x1fd775f 12 0x13c013b013a022408013002]⟩,⟨2,0x3c9f45e42fb5e3cf0,0x110101000120,[.raw 2 0x35ddfdf 8 0x13602013b022204]⟩,⟨2,0x308400a07a27a78e4,0x120100111100,[.raw 2 0x37df55f 8 0x13c020404012b02]⟩,⟨2,0x2179ada8ba065225e,0x1001010110200,[.raw 2 0x1f775ff 12 0x13a02013c013b0136020008]⟩,⟨2,0xf12cd3b20c774b8c,0x110101001210,[.raw 2 0x35ddf77 12 0x13c013b013606013a020004]⟩,⟨2,0x6db1192028c67382,0x120100110100,[.raw 2 0x37df5df 16 0x13c013a0130022408013c013b012b06]⟩,⟨2,0xd9eda7fae0964166,0x110101020011,[.raw 2 0x35ddff5 12 0x130022404013c013b013a06]⟩,⟨2,0x13dc928b42ab3ced6,0x110110201100,[.raw 2 0x35d7f5f 14 0x13c02070401350133012e020c08]⟩,⟨2,0x238ff85ec475bbd2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013c020404]⟩,⟨2,0x85ca3a4c6b55e9ec,0x1020110100100,[.raw 2 0x1fd77df 16 0x13c013a012b022408013c013b013006]⟩,⟨2,0xc94f223e59123e4c,0x100102111100,[.raw 2 0x37df55f 10 0x13c013b012c06012b02]⟩,⟨2,0x1a947bfbf39e72278,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x133711a2ef0c189a6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x11bebef08ace5fc58,0x1021011010011,[.raw 2 0x1f75df5 19 0x5330a2b022102190218020f020d0f0f013c02]⟩,⟨2,0x8986a27d5a21be80,0x1001011010211,[.raw 2 0x1f75df5 10 0x13b0132012c06013c02]⟩,⟨2,0x2ff26aae82b011362,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18089.length) := [(0x132621c47c2b6572c,13,45),(0x24d2dd9f07d18c2ec,13,55),(0x3fd89cf77f7a420ee,13,59),(0x1172cd929000e14c8,14,47),(0xbb94ae93dc1bd8416,14,56),(0x75ea2f30e3982e1f8,15,58),(0x182df24e0205b73d0,15,59),(0x5527e8108ede2ad72,16,45),(0x3c97dd55c334ed8d8,16,53),(0x5d88f711db8543896,16,55),(0x6b1294245413ca74,16,58),(0x3c9638aea0ce2de46,16,59),(0x6b530e3b29bbccc80,17,36),(0x426a9ebf9af30d28e,17,56),(0xf06b1bb3be227be9c,18,36),(0x32747cd7651570d6c,18,51),(0x7c25ec7ec26d23112,20,60),(0x2afb574ac1690b64c,22,59),(0x1aab7a370cd1d4ee0,23,46),(0x149ac205923b3112,23,51),(0x157842712cfeb39a,24,40),(0x8d9e63350e7210a3c,24,46),(0x1604c42ea1831d3b2,24,58),(0x321e467c9ccc3d03c,24,60),(0x3f2054c2896fce5e4,25,46),(0xab17a70cb2435bf92,25,51),(0x12ca5e12dfe24e14d8,26,35),(0x31960f2a4e87e3e0,26,45),(0xf458ff4c862ef692,26,59),(0x2c252b537745d598a,26,60),(0x64d7b8f7ca8dff7f4,28,60),(0xece91f5f638a3c238,29,51),(0x53bd19bfe39d85474,30,60),(0x83285b023042bb302,31,45),(0x1e76d46509abea9268,32,36),(0x721c4447537d8342e,32,46),(0x1a3cf0362d0fc32ee,32,60),(0x82b33407994768216,33,56),(0xa58285472849fd870,33,60),(0x1467935897fd5176b8,34,55),(0x2414141006b6d6d08,35,47),(0x166de20e68db4b4660,35,56),(0xb20920fbc9accf424,35,59),(0x10f414c9c3a9b9541a,36,44),(0x9189333d58782e86,38,60),(0x999eb187ea2e6d03,39,43),(0xcad0df7bd0a0f3d,39,46),(0x49e35d90c972020b,40,51),(0x5556cc97fe4b7d6e,40,59),(0x14f6c2595971dc372,41,60),(0x745a4726de8e127dd,43,43),(0x14532b1ecbc8db273,43,49),(0x15af63dc713bb7861,43,52),(0x8c4363377088858f0,43,54),(0x45e1617d283085d2d,44,46),(0x2c2fd5a25d1f60d60,45,45),(0x139c9079985e2dff7c,45,50),(0x338ab44738c486e0a,46,46),(0xe8ed72c436c36a90c,46,54),(0x3bdfadf20f39e3c8e,47,47),(0x4b7acef44241fb6a5,47,53),(0xecfe8c61b2a5eb05,47,57),(0x174894bb001f9dda6d,48,56),(0x1de140432e6ba0444,49,52),(0x492fdfa6790c023f8,51,52),(0x299b29d24b16da85b9,51,53),(0x188e2c326a7dc04ed1,52,53),(0x35d4e7e8cf4dede75,52,57),(0x729cd060a4f71fbe4,53,53),(0x96a5991db8f812120,53,56),(0x20a60aa90061d2e93,53,59),(0xadf6bbba9593450e9,54,54),(0x4ca9df8656fbdbacf,55,56),(0x94f375f38fc02c62c,55,59),(0x111168f6fb514fffe6,56,58)]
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
theorem conclusion : AffineWireTree.Solves t18089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18089

namespace W113Vega13.C00.N18090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x156348233b2f9a394,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0224020306013002]⟩,⟨2,0x25dfe7e05d7dac36,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a0200040136020304]⟩,⟨2,0x1817af1d589ac121a,0x110101001210,[.raw 2 0x35ddf77 10 0x136020304013a020004]⟩,⟨2,0x8e4067f7158f5560,0x1001010110200,[.raw 2 0x1f775ff 10 0x13a0201360203020006]⟩,⟨2,0xb7f9bc37f6e4e1ac,0x120100111100,[.raw 2 0x37df55f 10 0x13b0204020306012b02]⟩,⟨2,0x6b8a36e505efa36a,0x110110201100,[.raw 2 0x35d7f5f 16 0x13b020702030601350133012e020c08]⟩,⟨2,0x6f5d62df36c23ac4,0x120100110100,[.raw 2 0x37df5df 10 0x13b020404012b020304]⟩,⟨2,0x39271872b4c36dc2,0x1020110100100,[.raw 2 0x1fd77df 19 0x13b013a0139012b02240207020d0130020304]⟩,⟨2,0x701b5e469178d0b2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x66f3e8295fd8a5a8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xeb68ae7c2b342f4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd7f829d7eaffa16,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020304012a01290128012701261421141a461901af11]⟩,⟨2,0x16071802917b8608,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x125c81da4448bfbc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x44e748657e5669f0,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013b020304]⟩,⟨2,0x1a145c83dd45249e,0x1021011010011,[.raw 2 0x1f75df5 21 0x5330a2b022102190218020f020d0f0f013b020304]⟩,⟨2,0x37b4b5e5d0a69e18,0x110101210001,[.raw 2 0x35dddfd 31 0x283b05370a350f330530052e0a2d052c022814240a220c210c19371b012f02]⟩,⟨2,0x107c3a5162c004516,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18090.length) := [(0x686ead105895249f0,3,15),(0x4352b1dc54b3d8d48,3,20),(0x142d6a8faf5b4dbc,3,33),(0x129ba9bdd2321293e,3,40),(0x318cc3383b53da82,3,41),(0x4045706803f6afc5a,3,55),(0x26bf1210df8249f92,7,55),(0xd499e00bdfe567f0,7,57),(0x1338fe9fe8ec97d3c,13,55),(0x44f684558b13d2fb0,13,56),(0x6bc75ddabfc3b3a8,14,56),(0x1429fa81e4c440d9a,15,58),(0x260391edcc90420f8,16,45),(0x28a63aa68e94e51a,16,55),(0x2511739a301a4f3c4,16,58),(0x43d01d732a5b0ca88,18,36),(0x1c9072d1f834944e4,18,56),(0x25d33c705661f6c7c,20,59),(0x33817247c006112e4,23,36),(0x1b04a52afaa544f22,23,59),(0xba8dd3ecb7a51430,24,35),(0xe5db43c7debc7bc,24,40),(0x231af50b5887c6502,24,46),(0x70517be70bc520da,24,59),(0x13b0861cd8538e052,25,46),(0x43cb88220a09ec29e,25,51),(0x3721ab7b785e89c,25,53),(0x4edaee8c7f1a7bb4,27,59),(0xc6c90d83ce24866a,28,59),(0x276bbe5a3c0c10e02,29,51),(0x405e461497160f8e2,29,59),(0x16819c3534973208e,30,46),(0xdf2689e4e8570a46,30,59),(0x9e86ff1d34b6eef2,31,57),(0x4f4ce896d9894a910,32,36),(0x1328e2186ff312ca2,32,59),(0x18d1c113eeefe0f68,33,59),(0xf262edbf615328e44,34,55),(0x12109e9805ad1128ba,34,58),(0x1418520e76a1e2e434,35,36),(0xb1a25607474a2704a,35,56),(0x24e23d66d5e24b268,36,44),(0x6713fc878f8544a02,36,45),(0x51952217376880092,36,55),(0x5118d923fac508c2e,36,58),(0x2b0a6b82686f9099,38,59),(0x3b4762517daec3,40,40),(0xb9184565dc86122,41,59),(0x684961b70e30a35bc,43,43),(0x180273e080ff35e55,43,52),(0x2e5ed7b07d0584034,43,54),(0x3e01a3061b802d279,44,47),(0x2baf75b8fee9a3bd7,44,53),(0x596077b69b36b987a,45,45),(0x57ae5d38b093da47d,45,50),(0xa0497e5beebe535e,46,51),(0x204b2f84a27b8132a,46,52),(0x381395e2d77eb8221,47,47),(0x3ec69ca58580dcb2,47,49),(0x3a2beff933e33a5aa,47,53),(0x44a4e958297e6a66c,47,57),(0x2f03722222652e98e,48,56),(0x257fe6fc8cde01105,49,53),(0x2a7f9ce742fd63ba,51,51),(0x38a34d20923447607,51,52),(0x87156102d9c5d775e,51,53),(0x2df56cb51d5823702,51,56),(0xe88dcbcc933c2632,51,59),(0x359bd360e2b54a71b,52,53),(0xdf534f34631625e6,52,57),(0x94fa9f102fd02c300,53,54),(0xe56ea1973976b15c,54,54),(0x52bb51f9ec2c32849,55,56),(0x243a372d4ee47b525,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18090

namespace W113Vega13.C00.N18092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b4ea5b90db2ce435550,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13b020130020704]⟩,⟨2,0x25fb1c2727a3241835de,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13b02012d020904]⟩,⟨2,0x634f43f335a7ba1b6608,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x148aed8babe692cb606c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013b02]⟩,⟨2,0x7e5f0e66d72c38b8b54,0x1100100121100,[.raw 2 0x17df75f 10 0x13b020b040133020704]⟩,⟨2,0x13c979b26dd028a8f950,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,0x7f56c6800ce2f9d961a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2b3f511c71f22b4cad0a,0x111001020011,[.raw 2 0x357dff5 8 0x13002013b020704]⟩,⟨2,0x53021305f06573b5664c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x98ad140afe1bac25be8,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d020f3b053a0a390f380f330a320a2e02210a1808113215]⟩,⟨2,0x364992e09c2160a49ac8,0x121001010011,[.raw 2 0x377ddf5 8 0x130020139020704]⟩,⟨2,0x13d17ae1d87490bd92c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13b012d012b022208013402]⟩,⟨2,0x23e24dcd52ee565c2f8c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x14408286bfa22887701a,0x11001020011,[.raw 2 0x3d7dff5 10 0x13302013b020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18092.length) := [(0xb9f00972874089c26614,3,16),(0xd535ad78451ae05d6814,3,25),(0x7b708f930806edb85ea,3,41),(0x47415f67bca75b9d667a,7,40),(0x2405c945160273cbb5b8,13,13),(0x28f0b048acdd1f331510,13,35),(0x2a825ca4b1ab118600a,13,40),(0x2cc36cf56e674cf4c7d8,13,51),(0x1ed0ee9bb47527d4423c,13,58),(0x50595c2a63b494d0648,14,14),(0x1f1680ed1ef5873020458,14,35),(0xc993314897acee8ca956,14,45),(0x42421e85f78c49acfe9a,14,47),(0xb0edcb3d49d3068db24,14,58),(0x10f1cc28e22e2f6b0e8,15,40),(0x2f1e6837a60afa093088,15,53),(0xe20f0f40853ee35cf56,15,59),(0x2a7d53f2e331fff68d50,16,35),(0x1050330ca6b21b68f975a,16,45),(0xafd2327c6f546698d536,16,59),(0x3a77377fe86f1c944e04,17,47),(0x87969c37960e9122b974,17,53),(0x4dd7fca7939a919e59ba,18,47),(0x470d02ed9a6be45ace20,18,56),(0x56d00eff9c52a237af34,20,46),(0x52831756a2f6e9ac4560,21,58),(0xa1f15ffe0e741f4eba68,22,35),(0x48291479630e8136e2e0,22,45),(0x2d3b0b8f5380a1c17a0a,22,47),(0x7f3edcafef8c3b319028,22,53),(0x8955e3dead4b5720804,22,58),(0x20b2294f802371eada20,23,46),(0xa5c63a077c22cd854e4,24,24),(0x13f098254dc8ba1e78144,24,46),(0x7aaf1b6cf51f4edaeb88,25,35),(0x149fe28f7e918e54e718,25,48),(0xaa99e6048bab46f84984,25,51),(0x43f6372f6b9c8b8de53a,25,56),(0x1528f4f156f9ad9e1ebc,26,35),(0xb4a9e9c0d755bce9c7c4,26,58),(0x227e936f191cb726e5a4,27,58),(0xb34476d563276b469e68,28,58),(0x7c59ea49d79b201aa912,29,51),(0x418a22da912509090334,29,52),(0x1ed31681ebb05f470a74,29,56),(0x36b7f9b617336d4bdf6,29,58),(0x81dbae2692d9ad2aa07a,30,46),(0xc6c7c854ea21c67685c,31,31),(0xc68e5e49a15593c67de8,32,36),(0x1a79ceffe1682a1746a8,32,46),(0x1c07a0171ab2cc684164,32,56),(0x771c26ca35670d71cde2,33,46),(0x8670823fff2f9ca9d704,33,58),(0x4bf1fc4d97a87858cf4,35,39),(0x289ddbd6f14d074bdc2c,35,40),(0x84e1da763ac4c8c5b8,35,41),(0x1114f51e78900fce8022,36,40),(0x1206bcabb8fdbd57efa,38,53),(0x11f04aa4d14ab5e60ec5,38,58),(0x632d29a7a47b3f413eb,39,47),(0x135b8031964396673038,39,51),(0xe4e45ce56b33762e6fa,39,57),(0x7db2ae7b1716dc9dda0,39,58),(0x8262ee2e4cba2bec8ae,40,45),(0x12fbed85f607b6c87a3f,40,51),(0x2612fc4aea9f8f5c9586,40,59),(0x1172af2185989b27c791,41,46),(0xdcd42915f3d7c85eaf2,41,58),(0x316934562830bb4bc3b,42,46),(0x7d0def24d22dd1f4db32,44,44),(0x2cd1e718cf0cbd4f79a9,44,54),(0x80d63f64f198510659bf,46,55),(0x100993514d024d489fab9,51,56),(0x12efff118f98a303f1db,52,54),(0xca1a16c623d26a4ae76,52,57),(0xd65308cc0a66a32cf75a,53,56),(0x27a5668d0001d935ee5e,54,54),(0x2138d8e4905e4c0a30b9,56,59)]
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
theorem conclusion : AffineWireTree.Solves t18092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18092

namespace W113Vega13.C00.N18093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2850c,0x1020100111100,[.raw 2 0x1fdf55f 21 0xf390537053605350f33021a0218060f1911013b02]⟩,⟨2,0x3386a,0x121011000011,[.raw 2 0x3775ff5 21 0x13b020f390537053605350f33021a0218060f1911]⟩,⟨2,32573,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,0x323c0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2cd50,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,39746,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2793b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18093.length) := [(2325,0,0),(3707,0,1),(2169,0,2),(3473,0,3),(2431,0,4),(1719,0,5),(2303,0,6),(4307,0,7),(1464,0,8),(3694,0,9),(3064,0,10),(2316,0,11),(2148,0,12),(2149,1,1),(3394,1,2),(1882,1,3),(1918,1,4),(1702,1,5),(3114,1,6),(3498,1,7),(885,1,8),(3895,1,9),(2863,1,10),(3437,1,11),(1679,1,12),(2577,2,2),(2734,2,3),(1150,2,4),(2746,2,5),(2679,2,6),(3406,2,7),(1475,2,8),(1752,2,9),(3097,2,10),(4159,2,11),(3217,2,12),(2869,3,3),(4026,3,4),(2966,3,5),(2413,3,6),(2724,3,7),(2239,3,8),(1092,3,9),(2579,3,10),(3159,3,11),(5329,3,12),(0x15d0fa,3,36),(0x1932db,3,46),(56512,3,50),(0x1dd8b,3,56),(0xd2cbe,3,57),(1985,4,4),(3529,4,5),(3099,4,6),(2682,4,7),(3521,4,8),(2193,4,9),(1767,4,10),(2689,4,11),(3707,4,12),(1800,5,5),(3039,5,6),(1444,5,7),(3571,5,8),(2012,5,9),(2367,5,10),(3027,5,11),(3546,5,12),(2070,6,6),(1991,6,7),(1722,6,8),(2898,6,9),(1933,6,10),(4259,6,11),(2680,6,12),(2427,7,7),(1649,7,8),(2800,7,9),(3333,7,10),(2437,7,11),(2385,7,12),(3212,8,8),(2166,8,9),(3124,8,10),(316,8,11),(2941,8,12),(2756,9,9),(2702,9,10),(2094,9,11),(337,9,12),(1885,10,10),(1818,10,11),(2300,10,12),(2854,11,11),(3512,11,12),(0x16f388,11,54),(2889,12,12),(0x7813b,13,36),(18168,13,46),(0x26782,13,55),(0x3571d,14,51),(37452,14,58),(0x3a9e6,15,36),(0x2577f,15,46),(54095,15,57),(93448,16,46),(92946,16,55),(97779,16,57),(28061,18,51),(31495,18,54),(0x19eaf,24,34),(0x1d5cb5,24,35),(0x1c0014,24,36),(31025,26,53),(36189,31,35),(0x160cd7,33,36),(0x225439,34,45),(0x1be033,34,53),(0xc1f8d,34,55),(0xd51aa,35,43),(0x13127d,35,45),(0x6096f,35,46),(0x66f6f,35,47),(0xd0261,35,53),(0x2d6721,35,55),(0x151aa9,35,57),(8368,36,38),(22380,36,40),(0x57ec2,36,48),(0x195e17,36,51),(0x59eed,36,55),(0x8ef90,36,56),(40704,38,58),(3060,40,54),(9942,40,58),(18717,43,51),(80178,44,54),(0x1e770,44,56),(0x74f48,44,58),(0xbefdc,45,47),(0x109eff,45,54),(0xe1a50,45,57),(0x95239,45,58),(0x23b20,46,47),(0x4a887,46,51),(0x1a138,46,54),(0x896de,46,59),(0x11da8e,47,57),(0x2660a,47,59),(37709,48,58),(0x4f3d3,50,53),(0x1c3d4,50,58),(0x160152,51,53),(0x7dba7,51,56),(0x53a6a,51,58),(0xc5957,51,59),(0x1085c5,53,54),(0xf60d0,53,55),(0x10397f,53,56),(0x1366ad,53,57),(0x7de7f,54,55),(6372,54,57),(17477,57,57),(0x9038b,57,59),(0x2266c,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(301,![5,17,21,22,4,-12,7,1,-26,-18,-8,23,40]),(79365,![2,-2,2,-2,3,-2,-1,2,2,-4,1,1,-1]),(895,![26,-2,23,40,6,-10,-12,36,-30,-32,8,18,25]),(737,![11,-6,12,-26,40,-22,10,-16,-1,-14,10,4,2]),(503,![24,-3,-31,6,18,-15,-18,24,20,7,6,-40,-2]),(1528,![15,1,-40,27,31,9,25,-15,-24,24,-33,22,4]),(856,![31,35,5,-22,-22,-27,7,16,-40,34,14,5,-37]),(1156,![7,-9,-11,-40,18,-17,-13,-9,38,16,11,-29,-30]),(959,![8,11,2,17,-40,4,-30,18,-2,31,1,-19,-10]),(592,![3,-23,-18,40,0,11,-13,-29,26,-15,20,-25,25])]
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
theorem conclusion : AffineWireTree.Solves t18093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18093

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18093 : AffineWireTree.Solves t18093 goal := N18093.conclusion
theorem solve18092 : AffineWireTree.Solves t18092 goal := N18092.conclusion
theorem solve18091 : AffineWireTree.Solves t18091 goal := AffineWireTree.combine t18091 l18091 goal solve18092 solve18093
theorem solve18090 : AffineWireTree.Solves t18090 goal := N18090.conclusion
theorem solve18089 : AffineWireTree.Solves t18089 goal := N18089.conclusion
theorem solve18088 : AffineWireTree.Solves t18088 goal := N18088.conclusion
theorem solve18087 : AffineWireTree.Solves t18087 goal := N18087.conclusion
theorem solve18086 : AffineWireTree.Solves t18086 goal := AffineWireTree.combine t18086 l18086 goal solve18087 solve18088
theorem solve18085 : AffineWireTree.Solves t18085 goal := N18085.conclusion
theorem solve18084 : AffineWireTree.Solves t18084 goal := AffineWireTree.combine t18084 l18084 goal solve18085 solve18086
theorem solve18083 : AffineWireTree.Solves t18083 goal := N18083.conclusion
theorem solve18082 : AffineWireTree.Solves t18082 goal := AffineWireTree.combine t18082 l18082 goal solve18083 solve18084
theorem solve18081 : AffineWireTree.Solves t18081 goal := AffineWireTree.combine t18081 l18081 goal solve18082 solve18089
theorem solve18080 : AffineWireTree.Solves t18080 goal := AffineWireTree.combine t18080 l18080 goal solve18081 solve18090
theorem solve18079 : AffineWireTree.Solves t18079 goal := AffineWireTree.combine t18079 l18079 goal solve18080 solve18091
theorem solve18078 : AffineWireTree.Solves t18078 goal := N18078.conclusion
theorem solve18077 : AffineWireTree.Solves t18077 goal := N18077.conclusion
theorem solve18076 : AffineWireTree.Solves t18076 goal := N18076.conclusion
theorem solve18075 : AffineWireTree.Solves t18075 goal := AffineWireTree.combine t18075 l18075 goal solve18076 solve18077
theorem solve18074 : AffineWireTree.Solves t18074 goal := N18074.conclusion
theorem solve18073 : AffineWireTree.Solves t18073 goal := AffineWireTree.combine t18073 l18073 goal solve18074 solve18075
theorem solve18072 : AffineWireTree.Solves t18072 goal := N18072.conclusion
theorem solve18071 : AffineWireTree.Solves t18071 goal := AffineWireTree.combine t18071 l18071 goal solve18072 solve18073
theorem solve18070 : AffineWireTree.Solves t18070 goal := AffineWireTree.combine t18070 l18070 goal solve18071 solve18078
theorem solve18069 : AffineWireTree.Solves t18069 goal := N18069.conclusion
theorem solve18068 : AffineWireTree.Solves t18068 goal := AffineWireTree.combine t18068 l18068 goal solve18069 solve18070
theorem solve18067 : AffineWireTree.Solves t18067 goal := N18067.conclusion
theorem solve18066 : AffineWireTree.Solves t18066 goal := N18066.conclusion
theorem solve18065 : AffineWireTree.Solves t18065 goal := AffineWireTree.combine t18065 l18065 goal solve18066 solve18067
theorem solve18064 : AffineWireTree.Solves t18064 goal := N18064.conclusion
theorem solve18063 : AffineWireTree.Solves t18063 goal := AffineWireTree.combine t18063 l18063 goal solve18064 solve18065
theorem solve18062 : AffineWireTree.Solves t18062 goal := N18062.conclusion
theorem solve18061 : AffineWireTree.Solves t18061 goal := N18061.conclusion
theorem solve18060 : AffineWireTree.Solves t18060 goal := AffineWireTree.combine t18060 l18060 goal solve18061 solve18062
theorem solve18059 : AffineWireTree.Solves t18059 goal := N18059.conclusion
theorem solve18058 : AffineWireTree.Solves t18058 goal := AffineWireTree.combine t18058 l18058 goal solve18059 solve18060
theorem solve18057 : AffineWireTree.Solves t18057 goal := N18057.conclusion
theorem solve18056 : AffineWireTree.Solves t18056 goal := AffineWireTree.combine t18056 l18056 goal solve18057 solve18058
theorem solve18055 : AffineWireTree.Solves t18055 goal := AffineWireTree.combine t18055 l18055 goal solve18056 solve18063
theorem solve18054 : AffineWireTree.Solves t18054 goal := N18054.conclusion
theorem solve18053 : AffineWireTree.Solves t18053 goal := AffineWireTree.combine t18053 l18053 goal solve18054 solve18055
theorem solve18052 : AffineWireTree.Solves t18052 goal := AffineWireTree.combine t18052 l18052 goal solve18053 solve18068
theorem solve18051 : AffineWireTree.Solves t18051 goal := AffineWireTree.combine t18051 l18051 goal solve18052 solve18079
theorem solve18050 : AffineWireTree.Solves t18050 goal := N18050.conclusion
theorem solve18049 : AffineWireTree.Solves t18049 goal := N18049.conclusion
theorem solve18048 : AffineWireTree.Solves t18048 goal := N18048.conclusion
theorem solve18047 : AffineWireTree.Solves t18047 goal := AffineWireTree.combine t18047 l18047 goal solve18048 solve18049
theorem solve18046 : AffineWireTree.Solves t18046 goal := N18046.conclusion
theorem solve18045 : AffineWireTree.Solves t18045 goal := N18045.conclusion
theorem solve18044 : AffineWireTree.Solves t18044 goal := AffineWireTree.combine t18044 l18044 goal solve18045 solve18046
theorem solve18043 : AffineWireTree.Solves t18043 goal := AffineWireTree.combine t18043 l18043 goal solve18044 solve18047
theorem solve18042 : AffineWireTree.Solves t18042 goal := N18042.conclusion
theorem solve18041 : AffineWireTree.Solves t18041 goal := AffineWireTree.combine t18041 l18041 goal solve18042 solve18043
theorem solve18040 : AffineWireTree.Solves t18040 goal := N18040.conclusion
theorem solve18039 : AffineWireTree.Solves t18039 goal := N18039.conclusion
theorem solve18038 : AffineWireTree.Solves t18038 goal := AffineWireTree.combine t18038 l18038 goal solve18039 solve18040
theorem solve18037 : AffineWireTree.Solves t18037 goal := N18037.conclusion
theorem solve18036 : AffineWireTree.Solves t18036 goal := N18036.conclusion
theorem solve18035 : AffineWireTree.Solves t18035 goal := AffineWireTree.combine t18035 l18035 goal solve18036 solve18037
theorem solve18034 : AffineWireTree.Solves t18034 goal := N18034.conclusion
theorem solve18033 : AffineWireTree.Solves t18033 goal := AffineWireTree.combine t18033 l18033 goal solve18034 solve18035
theorem solve18032 : AffineWireTree.Solves t18032 goal := N18032.conclusion
theorem solve18031 : AffineWireTree.Solves t18031 goal := AffineWireTree.combine t18031 l18031 goal solve18032 solve18033
theorem solve18030 : AffineWireTree.Solves t18030 goal := AffineWireTree.combine t18030 l18030 goal solve18031 solve18038
theorem solve18029 : AffineWireTree.Solves t18029 goal := N18029.conclusion
theorem solve18028 : AffineWireTree.Solves t18028 goal := N18028.conclusion
theorem solve18027 : AffineWireTree.Solves t18027 goal := AffineWireTree.combine t18027 l18027 goal solve18028 solve18029
theorem solve18026 : AffineWireTree.Solves t18026 goal := N18026.conclusion
theorem solve18025 : AffineWireTree.Solves t18025 goal := AffineWireTree.combine t18025 l18025 goal solve18026 solve18027
theorem solve18024 : AffineWireTree.Solves t18024 goal := AffineWireTree.combine t18024 l18024 goal solve18025 solve18030
theorem solve18023 : AffineWireTree.Solves t18023 goal := AffineWireTree.combine t18023 l18023 goal solve18024 solve18041
theorem solve18022 : AffineWireTree.Solves t18022 goal := N18022.conclusion
theorem solve18021 : AffineWireTree.Solves t18021 goal := N18021.conclusion
theorem solve18020 : AffineWireTree.Solves t18020 goal := AffineWireTree.combine t18020 l18020 goal solve18021 solve18022
theorem solve18019 : AffineWireTree.Solves t18019 goal := N18019.conclusion
theorem solve18018 : AffineWireTree.Solves t18018 goal := AffineWireTree.combine t18018 l18018 goal solve18019 solve18020
theorem solve18017 : AffineWireTree.Solves t18017 goal := AffineWireTree.combine t18017 l18017 goal solve18018 solve18023
theorem solve18016 : AffineWireTree.Solves t18016 goal := N18016.conclusion
theorem solve18015 : AffineWireTree.Solves t18015 goal := N18015.conclusion
theorem solve18014 : AffineWireTree.Solves t18014 goal := AffineWireTree.combine t18014 l18014 goal solve18015 solve18016
theorem solve18013 : AffineWireTree.Solves t18013 goal := AffineWireTree.combine t18013 l18013 goal solve18014 solve18017
theorem solve18012 : AffineWireTree.Solves t18012 goal := N18012.conclusion
theorem solve18011 : AffineWireTree.Solves t18011 goal := N18011.conclusion
theorem solve18010 : AffineWireTree.Solves t18010 goal := AffineWireTree.combine t18010 l18010 goal solve18011 solve18012
theorem solve18009 : AffineWireTree.Solves t18009 goal := AffineWireTree.combine t18009 l18009 goal solve18010 solve18013
theorem solve18008 : AffineWireTree.Solves t18008 goal := N18008.conclusion
theorem solve18007 : AffineWireTree.Solves t18007 goal := N18007.conclusion
theorem solve18006 : AffineWireTree.Solves t18006 goal := AffineWireTree.combine t18006 l18006 goal solve18007 solve18008
theorem solve18005 : AffineWireTree.Solves t18005 goal := N18005.conclusion
theorem solve18004 : AffineWireTree.Solves t18004 goal := N18004.conclusion
theorem solve18003 : AffineWireTree.Solves t18003 goal := AffineWireTree.combine t18003 l18003 goal solve18004 solve18005
theorem solve18002 : AffineWireTree.Solves t18002 goal := AffineWireTree.combine t18002 l18002 goal solve18003 solve18006
theorem solve18001 : AffineWireTree.Solves t18001 goal := AffineWireTree.combine t18001 l18001 goal solve18002 solve18009
theorem solve18000 : AffineWireTree.Solves t18000 goal := N18000.conclusion
theorem solve17999 : AffineWireTree.Solves t17999 goal := N17999.conclusion
theorem solve17998 : AffineWireTree.Solves t17998 goal := N17998.conclusion
theorem solve17997 : AffineWireTree.Solves t17997 goal := AffineWireTree.combine t17997 l17997 goal solve17998 solve17999
theorem solve17996 : AffineWireTree.Solves t17996 goal := AffineWireTree.combine t17996 l17996 goal solve17997 solve18000
theorem solve17995 : AffineWireTree.Solves t17995 goal := N17995.conclusion
theorem solve17994 : AffineWireTree.Solves t17994 goal := AffineWireTree.combine t17994 l17994 goal solve17995 solve17996
theorem solve17993 : AffineWireTree.Solves t17993 goal := AffineWireTree.combine t17993 l17993 goal solve17994 solve18001
theorem solve17992 : AffineWireTree.Solves t17992 goal := AffineWireTree.combine t17992 l17992 goal solve17993 solve18050
theorem solve17991 : AffineWireTree.Solves t17991 goal := N17991.conclusion
theorem solve17990 : AffineWireTree.Solves t17990 goal := N17990.conclusion
theorem solve17989 : AffineWireTree.Solves t17989 goal := AffineWireTree.combine t17989 l17989 goal solve17990 solve17991
theorem solve17988 : AffineWireTree.Solves t17988 goal := N17988.conclusion
theorem solve17987 : AffineWireTree.Solves t17987 goal := N17987.conclusion
theorem solve17986 : AffineWireTree.Solves t17986 goal := N17986.conclusion
theorem solve17985 : AffineWireTree.Solves t17985 goal := N17985.conclusion
theorem solve17984 : AffineWireTree.Solves t17984 goal := AffineWireTree.combine t17984 l17984 goal solve17985 solve17986
theorem solve17983 : AffineWireTree.Solves t17983 goal := AffineWireTree.combine t17983 l17983 goal solve17984 solve17987
theorem solve17982 : AffineWireTree.Solves t17982 goal := AffineWireTree.combine t17982 l17982 goal solve17983 solve17988
theorem solve17981 : AffineWireTree.Solves t17981 goal := AffineWireTree.combine t17981 l17981 goal solve17982 solve17989
theorem solve17980 : AffineWireTree.Solves t17980 goal := AffineWireTree.combine t17980 l17980 goal solve17981 solve17992
theorem solve17979 : AffineWireTree.Solves t17979 goal := AffineWireTree.combine t17979 l17979 goal solve17980 solve18051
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17625 : Valid t17625 x := by
      refine push_valid 38 t17513 ⟨negLinear l17513, true⟩ x v17513 ?_
      change 0 < evalLinear (negLinear l17513) x
      rw [evalLinear_neg, e17513]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17625 : evalLinear l17625 x = signedMass w 5767 := eval_mask w 5767 l17625 (by decide +kernel)
    have v17626 : Valid t17626 x := by
      refine push_valid 38 t17625 ⟨l17625, false⟩ x v17625 ?_
      change 0 ≤ evalLinear l17625 x
      rw [e17625]
      exact hpos 5767 (by decide)
    have e17626 : evalLinear l17626 x = signedMass w 1619 := eval_mask w 1619 l17626 (by decide +kernel)
    have v17627 : Valid t17627 x := by
      refine push_valid 38 t17626 ⟨l17626, false⟩ x v17626 ?_
      change 0 ≤ evalLinear l17626 x
      rw [e17626]
      exact hpos 1619 (by decide)
    have e17627 : evalLinear l17627 x = signedMass w 5255 := eval_mask w 5255 l17627 (by decide +kernel)
    have v17653 : Valid t17653 x := by
      refine push_valid 38 t17627 ⟨negLinear l17627, true⟩ x v17627 ?_
      change 0 < evalLinear (negLinear l17627) x
      rw [evalLinear_neg, e17627]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e17653 : evalLinear l17653 x = signedMass w 1671 := eval_mask w 1671 l17653 (by decide +kernel)
    have v17977 : Valid t17977 x := by
      refine push_valid 38 t17653 ⟨negLinear l17653, true⟩ x v17653 ?_
      change 0 < evalLinear (negLinear l17653) x
      rw [evalLinear_neg, e17653]
      exact neg_pos.mpr (hneg 1671 (by decide))
    have e17977 : evalLinear l17977 x = signedMass w 3398 := eval_mask w 3398 l17977 (by decide +kernel)
    have v17978 : Valid t17978 x := by
      refine push_valid 38 t17977 ⟨l17977, false⟩ x v17977 ?_
      change 0 ≤ evalLinear l17977 x
      rw [e17977]
      exact hpos 3398 (by decide)
    have e17978 : evalLinear l17978 x = signedMass w 4413 := eval_mask w 4413 l17978 (by decide +kernel)
    have v17979 : Valid t17979 x := by
      refine push_valid 38 t17978 ⟨l17978, false⟩ x v17978 ?_
      change 0 ≤ evalLinear l17978 x
      rw [e17978]
      exact hpos 4413 (by decide)
    exact solve17979 x (fun j => hw.nonneg _) (weights_mass w hw) v17979
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
