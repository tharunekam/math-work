import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t4607 := AffineClosure.negative t3355 l3355
def l4607 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4608 := AffineClosure.positive t4607 l4607
def l4608 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4650 := AffineClosure.negative t4608 l4608
def l4650 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5114 := AffineClosure.negative t4650 l4650
def l5114 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5118 := AffineClosure.negative t5114 l5114
def l5118 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1]
def t5142 := AffineClosure.negative t5118 l5118
def l5142 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5156 := AffineClosure.negative t5142 l5142
def l5156 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,-1,1,1,1]
def t5157 := AffineClosure.positive t5156 l5156
def l5157 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t5158 := AffineClosure.positive t5157 l5157
def l5158 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5159 := AffineClosure.positive t5158 l5158
def l5159 : Linear 13 := ![-1,1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t5160 := AffineClosure.positive t5159 l5159
def l5160 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5161 := AffineClosure.positive t5160 l5160
def l5161 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5162 := AffineClosure.positive t5161 l5161
def t5163 := AffineClosure.negative t5161 l5161
def l5163 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t5164 := AffineClosure.positive t5163 l5163
def l5164 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,1,-1,1]
def t5165 := AffineClosure.positive t5164 l5164
def t5166 := AffineClosure.negative t5164 l5164
def t5167 := AffineClosure.negative t5163 l5163
def l5167 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5168 := AffineClosure.positive t5167 l5167
def t5169 := AffineClosure.negative t5167 l5167
def l5169 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t5170 := AffineClosure.positive t5169 l5169
def t5171 := AffineClosure.negative t5169 l5169
def t5172 := AffineClosure.negative t5160 l5160
def l5172 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t5173 := AffineClosure.positive t5172 l5172
def l5173 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5174 := AffineClosure.positive t5173 l5173
def t5175 := AffineClosure.negative t5173 l5173
def l5175 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5176 := AffineClosure.positive t5175 l5175
def t5177 := AffineClosure.negative t5175 l5175
def l5177 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t5178 := AffineClosure.positive t5177 l5177
def t5179 := AffineClosure.negative t5177 l5177
def l5179 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5180 := AffineClosure.positive t5179 l5179
def t5181 := AffineClosure.negative t5179 l5179
def t5182 := AffineClosure.negative t5172 l5172
def l5182 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t5183 := AffineClosure.positive t5182 l5182
def t5184 := AffineClosure.negative t5182 l5182
def l5184 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5185 := AffineClosure.positive t5184 l5184
def l5185 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1]
def t5186 := AffineClosure.positive t5185 l5185
def l5186 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t5187 := AffineClosure.positive t5186 l5186
def l5187 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5188 := AffineClosure.positive t5187 l5187
def t5189 := AffineClosure.negative t5187 l5187
def l5189 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t5190 := AffineClosure.positive t5189 l5189
def t5191 := AffineClosure.negative t5189 l5189
def l5191 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5192 := AffineClosure.positive t5191 l5191
def l5192 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5193 := AffineClosure.positive t5192 l5192
def t5194 := AffineClosure.negative t5192 l5192
def l5194 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5195 := AffineClosure.positive t5194 l5194
def t5196 := AffineClosure.negative t5194 l5194
def t5197 := AffineClosure.negative t5191 l5191
def t5198 := AffineClosure.negative t5186 l5186
def l5198 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5199 := AffineClosure.positive t5198 l5198
def t5200 := AffineClosure.negative t5198 l5198
def l5200 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5201 := AffineClosure.positive t5200 l5200
def t5202 := AffineClosure.negative t5200 l5200
def t5203 := AffineClosure.negative t5185 l5185
def t5204 := AffineClosure.negative t5184 l5184
def l5204 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t5205 := AffineClosure.positive t5204 l5204
def t5206 := AffineClosure.negative t5204 l5204
def l5206 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5207 := AffineClosure.positive t5206 l5206
def t5208 := AffineClosure.negative t5206 l5206
def t5209 := AffineClosure.negative t5159 l5159
def l5209 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5210 := AffineClosure.positive t5209 l5209
def t5211 := AffineClosure.negative t5209 l5209
def l5211 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t5212 := AffineClosure.positive t5211 l5211
def l5212 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5213 := AffineClosure.positive t5212 l5212
def t5214 := AffineClosure.negative t5212 l5212
def t5215 := AffineClosure.negative t5211 l5211
def l5215 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t5216 := AffineClosure.positive t5215 l5215
def t5217 := AffineClosure.negative t5215 l5215
def l5217 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5218 := AffineClosure.positive t5217 l5217
def t5219 := AffineClosure.negative t5217 l5217
end W113Vega13.C08

namespace W113Vega13.C08.N5162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x14134d4da374414d242deb99c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x203e80f941bb05a48c552b1e,0x110011020111,[.raw 2 0x35f5fd5 32 0x643a643901af3601af3002932f062b01265a1e0a0e280d03f40602ac17013b02]⟩,⟨2,0x604211dc7952c381d413ccfe,0x110211000111,[.raw 2 0x35f5fd5 19 0x19391936012b012a141f0a1e141b640f013b02]⟩,⟨2,0x2c0a0c0fcafe336b904a744c,0x112010000111,[.raw 2 0x35f7fd5 27 0x23351e30192f0220021d041b041a0216020f0e0e4615013b020604]⟩,⟨2,0x9af0f22072f909474ed67b04,0x110210000111,[.raw 2 0x35f7fd5 23 0x14351430142f012b50240a1b0a10080e4111013b020604]⟩,⟨2,0x866b2a70ad690f473f76ea10,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xa9ec22f1d741571093fda49e,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13b0219391936012b012a141f0a1e141b640f]⟩,⟨2,0x38fb332ed8e554ff1afbf0fa,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13b021e33192f012b02200a1e021b021a0a110c0e3c13]⟩,⟨2,0x260af61cd3a03cc4db06d738,0x2101111100,[.raw 2 0x3fdd55f 14 0x13b0130012f0406080135020c04]⟩,⟨2,0x9c01993af70c85f28e2ab2a6,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13b02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x43a2368a90aaf730270fbbae,0x10110102100,[.raw 2 0x3dd77df 6 0x13202013a02]⟩,⟨2,0xd223542cf0ba893c35d2a4c,0x1101000210011,[.raw 2 0x177fdf5 27 0xf3b053905370f350a340f30052d14230619040e14150132020604]⟩,⟨2,0x1f211768e08ceb19b76410f6,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013202]⟩,⟨2,0x15cf66e7bd93701076ed2bc0,0x1101001011021,[.raw 2 0x177dd7d 10 0x13a0201390135013206]⟩,⟨2,0xc8d0f66e797ec1dfc1f22bdc,0x1121001010011,[.raw 2 0x177ddf5 21 0x53b0a37052e021d02160211020e020d1411013202]⟩,⟨2,0x970ca80c73e4fff734938e56,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x31ad2a43db2f520ea2f5416e,0x1101001021011,[.raw 2 0x177df75 15 0x13a02193919351932012b0126190b]⟩,⟨2,0x6acd08e69876476661e0c866,0x100200111100,[.raw 2 0x37ff55f 25 0x13002193b05370a3305320a2f1e24021f0219060e14060f15]⟩,⟨2,0x90644803cdeb246698a70e82,0x110201010001,[.raw 2 0x35fddfd 31 0x1370132012d06053b0a3a0a390a380f351e31052f021f041e021902142317]⟩,⟨2,0x2a8b471067bc8b1bdc36ce46,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4b66b6e9953eb3d5a1b68cc0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5162.length) := [(0x18fd3c25aa436446dbcd3eb2,3,40),(0x7426e1625031d5aceb3a3c10,6,40),(0xc0cfe39d2ae9f496434c3e80,13,53),(0x383bf4999c4c18d05ea646806,13,58),(0x10c29573f3c0518b643c8c10,14,14),(0x894ab6a55e6a91060a17c2e0,14,31),(0xcacbe27071efa267a95a48e,14,43),(0x2c85a4b064239be80ead7566,14,53),(0x58e05d2ecf4ab91f6d5a800,14,54),(0x49598a403193f9a054e09a0e,14,55),(0x13fc09bc58f8a108c68ed0f2c,14,58),(0xadce296a85d5147a915fa5c4,16,16),(0x19b936938f547e1d827c3a0,16,26),(0xb4e20363d341211af541250,16,33),(0x1d04ca35276313480071e682,16,43),(0x448dac5f768bef8bf5d7dea2,16,56),(0x49b793ef43468653786d1220,17,48),(0xe7cee17b59b2612f0bc5fad8,18,32),(0x3fdf94ecfd00fb92db454814,18,43),(0x7851b5c71d2b5929db9d9732,18,57),(0xf49cc64fac8c7dda7bec5eaa,18,58),(0x7774c9ff830b8d8e31d6d36e,19,57),(0x17409fc8b785112179541ca64,19,58),(0x48e727111ac5f59fcbad6ae8,21,25),(0x8edfc8aed4fad38cf67a418c,21,53),(0x3437fe4d8f6c7b6085a35998,22,22),(0xd723fa5e8b1f7fafe10cb9d4,22,56),(0xd02dbb84066aea822859378,23,32),(0x131259ca1ebd946d3f73edb78,24,25),(0x7ad02c187df8f4f5e8c6035c,24,35),(0x4f30e1533c326cbf4cc5b9e4,25,27),(0x10ff96b638c6434dcff02cd0,25,28),(0x849770786033f7500a9f3e8c,25,29),(0x64a6bb5b3e7ad0f3397e530,25,38),(0x1abaf20ea21e99f7c27eade8,25,43),(0x12265ac545d07c5df6adfb01c,25,47),(0x1a044caab239b961dcf36146c,26,55),(0x11af4a76c6ee094046ca2ebf8,27,55),(0x1624ad6f9f330d75bd3c9e7a4,28,57),(0x862e6a7c9cf0c8a1df25d690,29,45),(0x25102f9dd428324281e362aec,30,30),(0x10f5571bca3479f78e49e8808,30,31),(0x1695679f68e0609e98429ee,30,42),(0x6a9959e7a25eff2a76bbfcec,30,43),(0x20fd01d4b36d3c67e0051150,31,31),(0x253f4eb34a116422c6ce12d8,31,43),(0x29ad34e38ab516da57dde4700,31,53),(0xd298c99853e2dc05690f257c,31,54),(0x1c30ea8edbff3b5b7d90b8010,32,45),(0x7c12ad80ed9ca680096ce536,33,53),(0x6bbf1017f7c969a564bc95d0,33,54),(0x3be77a57756eac3addcd6cd2,33,55),(0xdd3fabdee508b97ab8aac76,35,38),(0x128d3bc0042b75fa5c71296e,35,43),(0x7c627e59645e32012c2d446,36,38),(0x1ea0ed448964e6de3920d086,38,50),(0x3b9a7e32ad0b06e4468e75e0,38,53),(0x1fdf77a3ee38b99a0269b9d,40,43),(0x1e7f8a6d0723556cd7d3d84f,40,47),(0x1698dc6557ef6ca518c3f093,40,50),(0x329f1313280a2a77fca741a3,40,55),(0x4277baf28975bb8fafa5de6f,40,59),(0x899ed2a8c70cd83db2aed6,42,43),(0x462afb245e9386bea0d8be00,42,47),(0x16a725a0a2e7fe6f5b5765c,42,48),(0x51275b6545f110d7c51f115c,42,51),(0x9b0c7e203c3df2da747dc51,42,57),(0x2cbd30ceddec5c44c2db8d3,43,43),(0x8b13ebdb92c8b54f830135d4,43,53),(0x4d8c87f2ac944a49aceae3a6,43,54),(0x1d61490c711dab04cc7b0c5e9,48,57)]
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
theorem conclusion : AffineWireTree.Solves t5162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5162

namespace W113Vega13.C08.N5165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7b7b67e,0x120101010001,[.raw 2 0x37dddfd 23 0x1370132012d06013d023c013a013501310130012f020f]⟩,⟨2,0x3ba6767,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x6423f2a,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3a0a3705350530052e3223021a041910130411040e4117013202]⟩,⟨2,0x564f92e,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d053a0a37052e021d02160211020e020d1913013202]⟩,⟨2,0x573af55,0x20110101100,[.raw 2 0x3fd775f 23 0x13202053d053a0a37052e021d02160211020e020d1913]⟩,⟨2,0x327314,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x3d2be6e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x132020a3a0a3705350530052e3223021a041910130411040e4117]⟩,⟨2,0x72b9eb3,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x4a069b7,0x100100111200,[.raw 2 0x37df57f 14 0x13002013c01370131012f012d0a]⟩,⟨2,0x7244291,0x120011000111,[.raw 2 0x37f5fd5 10 0x13b02013d013a013206]⟩,⟨2,0x65b9b53,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1bcac9d,0x1001010101112,[.raw 2 0x1f77757 18 0x13a0131012f022402230a01370132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5165.length) := [(0x6c30b,0,0),(0xd88a3,0,1),(0xd8884,0,2),(0xd85a6,0,3),(0xd887e,0,4),(0xd8a74,0,5),(0xd8319,0,6),(0xd8758,0,7),(0xd84ea,0,8),(0xd851d,0,9),(0xd830b,0,10),(0xd873d,0,11),(0xd886a,0,12),(0x6c430,1,1),(0xd82c9,1,2),(0xd8813,1,3),(0xd87ff,1,4),(0xd8c3d,1,5),(0xd881e,1,6),(0xd8a61,1,7),(0xd8559,1,8),(0xd8828,1,9),(0xd83e4,1,10),(0xd8478,1,11),(0xd85cd,1,12),(0x6c20f,2,2),(0xd89ea,2,3),(0xd8a1d,2,4),(0xd87c8,2,5),(0xd888b,2,6),(0xd87a6,2,7),(0xd8634,2,8),(0xd85ef,2,9),(0xd87a1,2,10),(0xd88b3,2,11),(0xd8475,2,12),(0x6c309,3,3),(0xd8519,3,4),(0xd8299,3,5),(0xd8453,3,6),(0xd83d6,3,7),(0xd899b,3,8),(0xd87f9,3,9),(0xd899f,3,10),(0xd8d93,3,11),(0xd8629,3,12),(0xaa263791,3,35),(0x65bb0f96,3,53),(0x6c3db,4,4),(0xd8525,4,5),(0xd89f9,4,6),(0xd869e,4,7),(0xd8797,4,8),(0xd86ce,4,9),(0xd87d6,4,10),(0xd810c,4,11),(0xd88f0,4,12),(0x6c3c4,5,5),(0xd89d7,5,6),(0xd89c9,5,7),(0xd87fe,5,8),(0xd8ad3,5,9),(0xd855e,5,10),(0xd7d86,5,11),(0xd8b5b,5,12),(0x6c44b,6,6),(0xd82fb,6,7),(0xd8603,6,8),(0xd8188,6,9),(0xd87b4,6,10),(0xd8cda,6,11),(0xd874b,6,12),(0xaed002d8,6,53),(0x3429acd3,6,56),(0x6c480,7,7),(0xd85de,7,8),(0xd8814,7,9),(0xd82db,7,10),(0xd862b,7,11),(0xd8acc,7,12),(0x6c387,8,8),(0xd855f,8,9),(0xd88a7,8,10),(0xd8ce9,8,11),(0xd858d,8,12),(0x6c342,9,9),(0xd8437,9,10),(0xd8c95,9,11),(0xd871a,9,12),(0x6c5c3,10,10),(0xd9048,10,11),(0xd847a,10,12),(0x6c460,11,11),(0xd818a,11,12),(0x6c615,12,12),(0x7ce5c0d,12,43),(0x42953830,12,56),(0x129b87b6,13,58),(0xa881816,15,58),(0x662faa6,17,58),(0x5a2fbf4,18,47),(0x8c5635c,18,58),(0x5b52795,18,60),(0x1538ccec,19,58),(0x7635059,24,35),(0x7b6d3db,24,36),(0x3fdd34,24,45),(0x420ef5,25,31),(0x242edb90,25,35),(0x12c1f6ff,25,45),(0x56e6d8c,25,49),(0x21896ed,25,52),(0xb350c0c,25,58),(0x1592121,25,60),(0xefa088,26,58),(0x5e7abed,30,58),(0x2f0d1fc,31,53),(0x61dfb8,31,61),(0x16d51cfe,32,36),(0x2b61020,32,58),(0xf16563b,33,58),(0x1aed090,35,47),(0x2b05b08a,35,50),(0x6d9c91d1,35,56),(0x11b7e720,35,60),(0x419c505,36,43),(0x806defb4,36,44),(0x4d98f5db,36,46),(0x37f35117,36,48),(0x568885b4,36,53),(0x502fe11a,36,55),(0x6cffed3e,36,56),(0x556865dc,36,60),(0x24abb713,36,61),(0x65ba8,40,43),(0x282cba8,43,44),(0x193823,43,45),(0x101f08d,43,53),(0x215ca20,43,54),(0x5c62c2,43,55),(0x4b30ed0e,44,45),(0x22c70eb0,45,53),(0x121f70f7,45,54),(0x3a841f9f,45,56),(0x11f7d95d,45,60),(0x3310fdd9,47,53),(0x3682adba,47,55),(0x2f1376c,49,50),(0x2a3f0690,49,53),(0x6a1609eb,49,56),(0x2f9741af,49,60),(0x2014c51d,49,61),(0x14cc596d,50,50),(0x8ccc904,50,53),(0xbf4beac,50,54),(0x1812e533,51,56),(0x197769e9,52,60),(0x12c4963d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60245,![17,11,7,0,-21,-19,3,-28,24,28,29,-40,14]),(56692,![7,-30,1,5,8,-12,-27,9,-7,-5,4,-2,40]),(0x1dba8,![24,-40,-35,36,7,10,28,30,-3,11,5,-34,-25]),(9909,![12,33,-6,-7,-21,24,-29,36,-13,28,-40,-27,12]),(0x6dfa9,![15,26,17,-7,-33,-40,21,0,26,35,23,-40,8]),(0x33def,![11,-19,-4,2,9,-14,-40,8,6,10,-8,-11,26]),(0xc72a5,![4,40,15,-30,-11,-19,-32,-12,-8,-23,9,31,7]),(0x227e6,![1,-22,-2,35,-17,-29,-16,-4,13,16,20,40,-39]),(0x8823d,![14,-16,-11,-40,16,-11,8,-11,14,6,-8,4,-19]),(0x2d6c6,![16,24,-19,-2,-18,6,-2,4,16,23,5,-40,12]),(0xb98e8,![2,-7,14,1,1,-5,-38,3,-5,-1,-11,-1,40]),(0x33e19,![26,-40,-25,3,36,28,3,19,-18,-12,-23,-30,-5])]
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
theorem conclusion : AffineWireTree.Solves t5165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5165

namespace W113Vega13.C08.N5166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e651afa685186eb9f8da5a4,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013202]⟩,⟨2,0x67b147ff0b69d43fbe255b082,0x110201010001,[.raw 2 0x35fddfd 31 0x1370132012d060f3d053a0a390f380f351e310a2d052c04190e1402103717]⟩,⟨2,0x44b3d693dab77fe213bceac50,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x191dba3060bb64b1c2c2887b0,0x110101010002,[.raw 2 0x35dddff 36 0x1370132012d06373d143a1e380f350a345a31142f052d012b3c230a1924160c1301a01b]⟩,⟨2,0x347a4f971c51a307641682c12,0x10210101100,[.raw 2 0x3df775f 27 0x13202143a14390a370f3505340f311e2d142404140213040d2d17]⟩,⟨2,0x10bf2af413e7dd7269d872f8e,0x1010210101100,[.raw 2 0x1df775f 31 0x13701320131060f3d053a0a390f380f35282d052c0a1d0419041402103717]⟩,⟨2,0x8818c2d1cd24850dc2860fde,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370131012e06]⟩,⟨2,0x11c70e26263e0f2dee0bc9e08,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x1e73d0b27318e10425557048,0x101201010011,[.raw 2 0x377ddf5 31 0xf3d053a0a390f380f35282d052c0a1d041904140210371701370132013106]⟩,⟨2,0x1ac1d7d2a9e747feb3ad6c2a4,0x1010010101112,[.raw 2 0x1df7757 36 0x4b3d01e13c19373236323419320b2b012a03c22401c82301dc160a12321005bc1b012d02]⟩,⟨2,0x326e659b5695eda82c8755a0,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x12683e468e2fe9ee4a750780,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x758feb99e891ff1a7a75245e,0x2110001010011,[.raw 2 0x35fddf5 6 0x13702013102]⟩,⟨2,0xdf6ca81f0cf27b429c3af5d0,0x100100111200,[.raw 2 0x37df57f 14 0x13002013c01370131012f012d0a]⟩,⟨2,0x14b977bc262d5a57b19913392,0x1211010000011,[.raw 2 0x1d77ff5 29 0x13701350131060f3d053905320f30052d052c0a240a20041906113215]⟩,⟨2,0x976b7cbc44160379dd2d9b8c,0x1101001021011,[.raw 2 0x177df75 15 0x13a02193919351932012b0126190b]⟩,⟨2,0x7e73744efb08072ca82e476e,0x100101111200,[.raw 2 0x37dd57f 29 0xf3d053905320f30052d052c0a240a2004190611321501370131012f06]⟩,⟨2,0x23be348f58fa1c65661012be2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1e25021d1b17cbbefedbeb4b6,0x111020000011,[.raw 2 0x357fff5 23 0x13502053d0f3c053905360a2d0a240220061802171413]⟩,⟨2,0x3f9d9591624705b6c5f2d15c,0x101101010002,[.raw 2 0x375ddff 36 0x12d024b3d01e13c19373236323419320b2b012a03c22401c82301dc160a12321005bc1b]⟩,⟨2,0xfb9df976803c0d2382178850,0x1001010101112,[.raw 2 0x1f77757 36 0x373d143a1e380f350a345a31142f052d012b3c230a1924160c1301a01b01370132012d06]⟩,⟨2,0x1728f973eb819994f2d8fc1d4,0x1100101111200,[.raw 2 0x17dd57f 25 0x53d053c053905370536053205300a24021208111915012f02]⟩,⟨2,0x6650e19d6a8e3de442a80af0,0x101101011002,[.raw 2 0x375dd7f 18 0x13a0132012d0601370131012f022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5166.length) := [(0x5354fd0633da434e726e5de04,13,58),(0x47bcde4cfcdd1fa71baa5cae4,13,61),(0x54827be879e232f01be28ee0,14,47),(0x4a44b3465036ee602cc5fe4de,15,61),(0x88e1d1169087c608c9511e60,16,16),(0x6772e65bdb42e3e7db871e82,16,56),(0x32d0a2b6434034ba544d2268,17,17),(0x2da2e224214f088ba299ddda8,17,25),(0x2da3b64d15d457f8dd4d04c38,17,44),(0x45251b9ca492089416f4fa4be,17,56),(0x2a1dc2e32a9aaac670877c2ba,17,57),(0x1524fc39f8a62cbc3984ec102,17,58),(0x641108d650841864402f7192,18,43),(0x4214897bfdba7f83e26a137d6,18,55),(0x9067e86dd0eb3b3f0d8498be,18,58),(0x10a1ff5c4ab5cc4298d01837c,19,25),(0x118624c415137f31ad55117a4,20,60),(0x7cfee8d9c7faef4a17d783e8,21,23),(0x65eaf23130e3194f22b2b7654,21,47),(0xa502458e650186cfac7b50b94,22,61),(0x17a5bb75bc9d8884646ae8cb4,23,32),(0x48aaa6504fc8cefa3c7eca824,24,25),(0x3671e1c2ba6c48a6762bd094,24,32),(0xf3c83a9328b748f97b652cf0,25,25),(0x85ded99e4ce4a615485fc3c,25,26),(0x15b83b918c2620738fc09ebc,25,42),(0x51adc60733bccaa67af07a0,25,43),(0xacf8722c5c6ed50dfd7dfecfa,25,44),(0x21b54087f3b490c709aebae8a,26,61),(0xa982109693fc1767a5089346,27,60),(0x1d93bda985eec74cffb6b66fa,28,61),(0x1897a61e7783649ccbf1b7d6c,29,29),(0x13c2bc6f6040a5f6b9bda49e2e,29,45),(0x5fbeab70e881482dec5e15b84,30,61),(0x62204856585b5f6b15bf9b482,31,55),(0x109afe3cf26d2fd5745b440b4,31,60),(0x113f19466dad1409b2e97650dc,32,36),(0x7a2987c6d9fc8a890da09878a,32,61),(0x31d0760b7fc66572bb9e1407c,33,61),(0x2341501713139c01fad6ddeda,35,43),(0x5c0a70ba6acb7383c0455cca,36,38),(0xf56e0d023682971b2fadd14,36,42),(0x36a93c5fa9cd956724a4885,38,45),(0x8a28d2a4d4f33127023649b0,38,49),(0x1229e96246888141bf3fe7d48,38,61),(0x11f7b8a52260bdd43983728,40,40),(0x7606f7197b70f14d2547d9,40,43),(0x35af049acf16e4704b5cc1e1,40,45),(0x1b55010a4b3f7117988e39f7f,40,50),(0x307281796ae3de65c8f51989,40,54),(0x9020e9e2e80f237b41266aa6,40,55),(0x3d07f848055d124373cb1c26,41,49),(0xec45a5c1c7260637f10f84f6,41,61),(0x2c348d5c35e593fca5515a22,42,47),(0xd360bbaa91be54a56de376d0,42,50),(0x92159edb2bbe7b60fc8dede,42,53),(0x1aaf0cf6ba1aa8d3de5742320,42,55),(0x81fc3dd1aade02ebd687d5ad,42,60),(0x23140e3e1cc81f51060e478f,42,61),(0x13eba1430fc3a79356392c26e,43,45),(0x12d056e8eb4609c54e1d9cbfb,43,54),(0x63407418d91e91477b3f6e17,43,55),(0xfeb5b085d0b810f20928ae67,43,60),(0xee5a7b45ea7cdee7816de944,43,61),(0x4cb09990fce0501f40e6553de,44,44),(0xb3489ae8742ecb7d9d95983c5,48,48),(0x1bf05de47b2bf19ba69f92eb9,52,55),(0x5f5bd6d335a6797c68561d0f6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5166

namespace W113Vega13.C08.N5168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbea604b83306296fcdc,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370131012e06013202]⟩,⟨2,0xad7a3d99f6b34dfb288,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3a0a3705350530052e3223021a041910130411040e4117013202]⟩,⟨2,0x550bc7ad7b3fbfb982,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x6eca3c3636ec0d79528,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x6e824b76aee5774d6de,0x110101010002,[.raw 2 0x35dddff 18 0x1370132012d06013a0131012f022402230a]⟩,⟨2,0x9681e0abf7b347017d8,0x10110201100,[.raw 2 0x3dd7f5f 27 0x132020a3a0a3705350530052e3223021a041910130411040e4117]⟩,⟨2,0x3ce151aa4238fdb6340,0x10210101100,[.raw 2 0x3df775f 28 0x13202373c5a3a2d391e2d01290a256424041d04191014120e018717]⟩,⟨2,0x4ef63c59a35f5ccc8,0x1101000210011,[.raw 2 0x177fdf5 33 0x233c053a1e381e371e351431502304190216061304110210020e3c1b0132020604]⟩,⟨2,0xee6f1e13d9236de782,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x70f5f7d1c634df40f82,0x100101111200,[.raw 2 0x37dd57f 21 0x13d013a013901320130012c020d01370131012f06]⟩,⟨2,0x6854465670c8694ccec,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0xabe2455530d22e3cdc,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x8c4c8820f92a54e66e6,0x210010000111,[.raw 2 0x3df7fd5 14 0x13d013801350601370131012c06]⟩,⟨2,0x52c503a869809d0c0c6,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13d01380137013501310a012c02]⟩,⟨2,0x33d8062784cd8932a36,0x110011000201,[.raw 2 0x35f5ffd 31 0x13d02193c193a018238322f192e192c012b021d021a0a192a14201101b919]⟩,⟨2,0x3f3c7142cf0c69beb4e,0x1001010101112,[.raw 2 0x1f77757 18 0x13a0131012f022402230a01370132012d06]⟩,⟨2,0xc105e2ae23f22adb4a,0x1010010100112,[.raw 2 0x1df77d7 18 0x1370131012f022402230a013a0132012d06]⟩,⟨2,0x17435e501274d3e3f72,0x1010010101112,[.raw 2 0x1df7757 27 0xa3d0a3a0a380a3705350f32053114240a23021908161917012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5168.length) := [(0x1f1f4385a86864de5f4,3,40),(0x3700e9c3a4c2397e434,3,43),(0x4ebb7d6362a60426e204,6,29),(0x453051c1a92414c7190,6,32),(0xa73bfb56a9667cfaad4,12,43),(0x2440320744fb7781eaa2,13,58),(0x258197a2dc97209c2dc,14,25),(0x21704548644e0fa8c510,14,58),(0x83e5cf38e971a3dd354,16,25),(0x240c1843ffa6a0a2f4d6,16,56),(0x5ab6e1ed94700cfa20c,17,25),(0xd59b59e4bed4a0b8298,17,57),(0xf78875177c2eb757f5c,18,58),(0x4c5d0b60377da5f2c6e,18,60),(0x1c8165fc2ece0ebaec8e,19,58),(0x441f6414cd45a24b99c,20,47),(0x1e054cd33329f70811b8,20,49),(0x27ea23c25a6f1586de0,21,58),(0x36d6be0b432881edfc6,23,55),(0x6a372dbeac509954b90,24,49),(0x20a71dcd933ca19eea52,24,61),(0x737abe30f28608d29c0,25,25),(0xcca3fe5aebf42f75ec,25,26),(0xaf3873ac154a35dc6a8,25,35),(0x57304afb6931cea736,25,42),(0x1e62a9c38663a770200,25,43),(0x12277ca9b55ca71a5a54,25,48),(0x15e1a1d90d4046eab2c,25,57),(0x8ef123a5f4dd2690870,25,58),(0xf10024b1eaf03cd50f4,25,61),(0x237c3e4da4160bddf7ac,26,58),(0x31769a8aaa9ae3e07a68,29,36),(0x1d7df1d5b57b976801b6,29,45),(0x27113703f2567f21a80,30,30),(0x7d7c962f8d1aef1b696,30,57),(0x24fb27ad7e48abbed4c8,30,58),(0x48c21085abc26b245002,30,61),(0x14b0cbbee1c02941e892,31,53),(0x68faa4ffbafeb3de1d2,31,55),(0x20ad2c2f33aedee7d92c,32,36),(0x21a27b8dc768f92bb78,32,50),(0x2c2893b6d7986b92e2f6,32,58),(0x6368e8ccb76f61dd5518,35,36),(0x175e83b543b03c0abc,35,43),(0x17137ee4e3613fdb422,36,43),(0x3a74a01179009c434c36,36,53),(0x7d23decda4519ab24a3e,36,55),(0x315bcae22be958ad6da1,37,47),(0x9e60b0f3de93c2890e3,37,57),(0x279b06c265f798725e3,40,50),(0x31e97b1afab6dd06c3f,43,44),(0x20258a29e66e5950648,43,49),(0x20b531afc9f95ab5674,43,54),(0x11cd96d1a71807a6c71,43,58),(0x2cf9684b5796f85760a,43,61),(0x2ade14850663c3443ca0,44,44),(0x2f30b7b6a950c509433f,44,45),(0x356b9b3a2d6c64fbb6ce,44,50),(0x2b7ea38739ce721a5a91,44,56),(0x167560e86c4f12932081,44,57),(0x2f484bd52a0f222e4732,47,51),(0x20c35fb07538f847b9ff,48,48),(0x1b7c57077c01cd242fac,48,61),(0x5dcebee0b79e6bca821b,49,55),(0x577be14f3fba6ffc44e7,49,56),(0x39ac6a3dc5bf11e6a432,50,50),(0x23acba2bd83116878eaf,52,55),(0x20f7bd793f00283c1183,53,56),(0x2a24f2a6db48b2060108,54,61),(0x7b6047cd9dafd2674ab,55,58),(0x4afd4c69e79e22383d07,55,60),(0x758673200c5a639ba01,56,61),(0xfdb99b4289849761f86,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5168

namespace W113Vega13.C08.N5170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x114e800c8a434b741e7cec14e,0x1121001010011,[.raw 2 0x177ddf5 26 0x193e193d4637192e0126121d08160811140e080d018c15013202]⟩,⟨2,0xecb90991699b7933da925798,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3a0a3705350530052e3223021a041910130411040e4117013202]⟩,⟨2,0x10ad24f514bb560fc66fa7d62,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x3cf163b3087953bdc819605fe,0x110011000112,[.raw 2 0x35f5fd7 33 0x13b0202933e323d7d3c4b3964346432022b012a0128141d3c1728141e1203db1b]⟩,⟨2,0x23bd3c91c7fa5cb521cdf40ac,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x1527c3f20770647705f5165b2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x83abe9e1f06b1c063a9790e2,0x110011001112,[.raw 2 0x35f5f57 21 0x13b013a013206023e013c0139012f01250224020d]⟩,⟨2,0x256f64ccc1a33c9b473061ec,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13e0219391936012b012a141f0a1e141b640f]⟩,⟨2,0x256f047fdfba54368b25c9de0,0x1001000211001,[.raw 2 0x1f7fd7d 35 0x13e02193c4b3b02ac3902933532321930072b0a2a02290a260a2001d21e0a1904f11b]⟩,⟨2,0x6305820776e6cb08a0ff0cf8,0x1001100111002,[.raw 2 0x1f5f57f 33 0x2933e323d7d3c4b3964346432022b012a0128141d3c1728141e1203db1b013b02]⟩,⟨2,0x338f9451c95537b53fc9eb7e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x132020a3a0a3705350530052e3223021a041910130411040e4117]⟩,⟨2,0x678b273cb5ec0cb7ccecb6a0,0x20110101100,[.raw 2 0x3fd775f 26 0x13202193e193d4637192e0126121d08160811140e080d018c15]⟩,⟨2,0xd5f5af4df9480e496ba84166,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132013106012e02]⟩,⟨2,0xf3c06e0774533adfcb1950f0,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x13f940b1579fd8134865c28,0x1211010000011,[.raw 2 0x1d77ff5 12 0x13701350131060130020604]⟩,⟨2,0x1478742af5157887997b32b40,0x110201010001,[.raw 2 0x35fddfd 31 0x1370132012d060a3d053a05390a380a351e31052f021f041e0219020e2317]⟩,⟨2,0x5da4fc718ae0e01106244d4c,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x62261fb7547342ad241bc5c,0x1101001021011,[.raw 2 0x177df75 15 0x13a02193919351932012b0126190b]⟩,⟨2,0x1068e9fcb332ced3faa688f5c,0x1101001011012,[.raw 2 0x177dd77 11 0x13a021932012b012a1907]⟩,⟨2,0xa3d8379bff300dbefe1e646,0x110110200110,[.raw 2 0x35d7fd7 38 0xaad3902ac360dd63505d53208b33002de2f182a0e290c2602b61e01be1011e317013e020604]⟩,⟨2,0x8f942fea91af0742797db6b6,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0xa21a29768e1bfabc7bbe96f8,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012f060130020604]⟩,⟨2,0x2d032d70630f9e4b488194a4,0x1120001010011,[.raw 2 0x17fddf5 27 0x13702053e05333c321931322f192c0126021d081c0a1402116917]⟩,⟨2,0x47f3f353397b124bc3c34210,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x58f58cb7bda723b6883842da,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x3e6ae0bc2d5c59369560460,0x1001010101112,[.raw 2 0x1f77757 33 0x1e3e193b0a3a0a390a380f351e31052f021f041e02190216231901370132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5170.length) := [(0x9ac05ede423fbc5c4637c782,6,41),(0x2f9831e1bb692b0711592c74e,13,58),(0xa70d816e66f1dbb3ba1511d8,14,14),(0x30c7814919543b861f4635e10,14,47),(0x26059313282fbcc40e7645ebe,14,54),(0xe93a159f9f20305cf4b154d0,14,55),(0xb54648f7d73c285ffc57986,16,43),(0x79a0df34cd0a667cec18235da,16,56),(0x443e75e814677027e3f9be66e,17,48),(0x9d9a9cb5fccda53400fce886,17,58),(0x886d4862e082c0befa36b0fd6,18,55),(0x110676d47f1ba7832274e9aac,21,60),(0x23053ce652b32dcaf9e5d51d2,22,55),(0xd5d78d95b7abf85ca06aa66,23,47),(0x43e044c80591456b8f74c0a4,23,60),(0x4b636ec1e77c2fbab11dc690c,23,61),(0x5e0d5338deed570156ca938d6,23,62),(0x299f119a2537d5520cc5b3874,24,25),(0x3a80e6d55e8e328648f24ace2,24,53),(0x1d40aeaeb22c8a56ac6126c54,25,29),(0xfc30da2f679edb8f9aa4900,25,32),(0x205998200b6eb857e218ca4,25,43),(0x1a0ccd70b52aae1a185d9c96e,25,45),(0xefdeb931d0d949e1ab221006,25,62),(0x5e2a2b5dc43e83f9c698014b4,28,36),(0x21cd3bf9c0e3c57d80b224d12,28,45),(0x11eb45d379aaf215d5dc3ae40,28,57),(0x6e0fda04cce77b76a923e3ace,29,45),(0x5fb2818080a3a6e07c856aea2,29,51),(0x22f718a3610c989ad4145409c,30,32),(0x86c5170c62471f152e9931a,30,60),(0x12152b231d1289fb85bc547b0,31,47),(0x14ba5e95200cee3b84568610c,31,54),(0x16a93248a7c295464fc167386,32,44),(0x930ac564c306d691f2e44da4,32,48),(0x5160e096b072229f08b585298,33,53),(0x2c358dc78fb1bf1e469019800,33,55),(0x192cf78f799677bdce4cb7a98,33,58),(0x4121945b126700fbd1962794,33,60),(0x72ac182a7feed9f4fbf8295c,35,43),(0x48178061e3ec42094a957f8e,36,38),(0x5c1460d291a345b656461e98,36,43),(0x3c0ec5c4a769adea022da813,38,53),(0xe22e46171e42ef5d453c2d8,38,54),(0xddca23f92b89d57b6bc97b6,38,59),(0xce18edc727dad7aa50b2581f,40,50),(0xd64014c06911cad27643c86,40,60),(0x61cf50be0631742450c3c84a,40,61),(0x67f03d1ebf3cb2ccf1015e2,40,62),(0x575ef38a1e8aa5eb9027cfa,41,45),(0x6ec7c6d095b0ae0c1422d65b,41,62),(0xde7a4f63ea8ae7751f6eaa75,42,47),(0x6bfca69cdfc0109e8b55a71d,42,56),(0x599b642cd8b9650a7a38f93f,42,57),(0x2c3c4ad7f96ed20f0647295a,42,61),(0x78e803c3658d15efb2001af9,43,44),(0x162a1fa9768d387921b440a3,43,48),(0x4f0c1c16fb4836552e9eef8b,43,49),(0x107afac3e92937d0ccbebe907,43,54),(0x17fb9ca90fc64ac66ac6c41,43,58),(0x3716f9cfc1ba11b3dd5dff5d,43,62),(0x695cf5181927de5a6d1b36a17,44,57),(0x2714bdb15aa524ec5c3421b9b,48,48),(0x161684d841f489601bc2e0718,52,54),(0xf5c168ebbe379dacace62758,52,58),(0x59ae6d93c5517428ed60e620c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5170

namespace W113Vega13.C08.N5171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,88050,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,39600,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401370131012f06]⟩,⟨2,75977,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370131012e06]⟩,⟨2,14003,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,76897,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x23f73,0x110101010002,[.raw 2 0x35dddff 18 0x1370132012d06013a0131012f022402230a]⟩,⟨2,0x200c1,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3a0a3705350530052e3223021a041910130411040e4117013202]⟩,⟨2,17465,0x1101021010011,[.raw 2 0x177ddf5 21 0x53e053c0a3a0536021e04190218020e0f11013202]⟩,⟨2,71833,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370131012e06013202]⟩,⟨2,15167,0x110201010001,[.raw 2 0x35fddfd 31 0x1370132012d060a3d053a05390a380a351e31052f021f041e0219020e2317]⟩,⟨2,0x1be8c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x18c29,0x110011000121,[.raw 2 0x35f5fdd 6 0x13b02013d02]⟩,⟨2,30147,0x1001010101112,[.raw 2 0x1f77757 18 0x13a0131012f022402230a01370132012d06]⟩,⟨2,46428,0x210111000110,[.raw 2 0x3dd5fd7 16 0x13e02013c013a01370132013102230c]⟩,⟨2,30118,0x210111001110,[.raw 2 0x3dd5f57 16 0x13e013a013206013c01370131022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5171.length) := [(1314,0,0),(3002,0,1),(2674,0,2),(2919,0,3),(2657,0,4),(2685,0,5),(2525,0,6),(2668,0,7),(2355,0,8),(2259,0,9),(2512,0,10),(3572,0,11),(1223,0,12),(2351,1,1),(2860,1,2),(2711,1,3),(643,1,4),(1983,1,5),(3885,1,6),(2480,1,7),(3166,1,8),(3604,1,9),(4262,1,10),(2000,1,11),(2233,1,12),(1712,2,2),(3204,2,3),(1905,2,4),(1973,2,5),(2109,2,6),(3054,2,7),(2650,2,8),(3092,2,9),(2718,2,10),(2668,2,11),(3443,2,12),(1728,3,3),(2244,3,4),(2038,3,5),(1810,3,6),(3071,3,7),(2315,3,8),(2650,3,9),(2812,3,10),(2968,3,11),(0x1c3804,3,12),(0x4527f,3,25),(2197,4,4),(3252,4,5),(2336,4,6),(2471,4,7),(2627,4,8),(2193,4,9),(2191,4,10),(2289,4,11),(3434,4,12),(1611,5,5),(3262,5,6),(2209,5,7),(2935,5,8),(2729,5,9),(3043,5,10),(1699,5,11),(3620,5,12),(2152,6,6),(2327,6,7),(3037,6,8),(2813,6,9),(3053,6,10),(2015,6,11),(1982,6,12),(0xab50e,6,25),(19259,6,45),(0x1c2200,6,53),(0x253b17,6,60),(1499,7,7),(2594,7,8),(2968,7,9),(2572,7,10),(2600,7,11),(3069,7,12),(1404,8,8),(2613,8,9),(2174,8,10),(3043,8,11),(2022,8,12),(1301,9,9),(2080,9,10),(3245,9,11),(1990,9,12),(1301,10,10),(3654,10,11),(623,10,12),(857,11,11),(3945,11,12),(1623,12,12),(6758,12,43),(58588,12,56),(0x58193,12,61),(0x7358b,13,58),(50639,17,36),(46302,17,58),(0x1da9d,18,58),(0x63075,19,58),(0x86beb,24,36),(2300,25,43),(79678,25,52),(18054,25,56),(67801,25,58),(51550,26,58),(0x3ad25,28,36),(0x19039,29,36),(0xa1865,32,36),(0x6949f,32,58),(30411,34,36),(53691,35,43),(0xc6679,35,47),(0xfc82b,35,56),(0x75323,35,57),(0xbb7bd,35,58),(0xc5238,35,61),(2488,36,43),(0xb1aa6,36,44),(0x3a04c,36,46),(0x59b386,36,55),(0x8251b,36,60),(0x4fc34,36,61),(30650,43,44),(79269,43,49),(44667,43,53),(18455,43,54),(23005,43,60),(9740,43,61),(68989,45,45),(0x2be5d,45,55),(0xeeefe,45,61),(10849,46,58),(0x227cb2,47,49),(0xa16b8,47,53),(0x31fc65,47,55),(0x1889e,47,60),(0x121ffd,49,50),(0x1084b5,49,55),(0x19c75,49,56),(0x1cfee2,49,61),(0x30a61,50,53),(61073,52,61),(0x34552,54,56),(60807,54,58),(0x109de7,55,58),(0xb6dfd,55,60),(0x7c9ca,58,58),(0x23291,58,61),(0x49607,59,61),(0x3f1e5,60,61),(0x7a71a,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71861,![1,-3,-4,1,2,1,2,0,1,1,0,-1,-4]),(3243,![1,-1,-1,2,1,4,-3,0,-4,-2,1,-2,2]),(265,![22,-11,-9,-3,-14,-18,4,-12,17,21,40,-36,37]),(696,![3,33,-14,-12,-13,3,40,-4,8,7,16,-10,-40]),(1370,![0,35,33,23,-40,-25,-14,24,-7,11,1,7,4]),(949,![4,18,-4,16,5,27,2,7,-40,-28,22,-18,13]),(730,![14,28,-3,-5,-34,-8,13,-20,12,12,40,-10,3]),(48,![24,37,20,15,-17,-4,-37,36,-21,-21,-11,-22,40]),(8748,![1,-2,0,2,-2,-2,3,4,2,2,-1,-1,0]),(822,![26,-8,-4,25,0,-22,-27,1,-9,-9,18,16,-40])]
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
theorem conclusion : AffineWireTree.Solves t5171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5171

namespace W113Vega13.C08.N5174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x974e54f89c579f1b298653c,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13c021e33192f012b02200a1e021b021a0a110c0e3c13]⟩,⟨2,0x148b2fe5b2d7168a5aac39f8,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13c0219391936012b012a141f0a1e141b640f]⟩,⟨2,0x10b397d6a762f97a7fbf1b7c,0x1001201110000,[.raw 2 0x1f7d5ff 36 0x13c013b012d0601c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719]⟩,⟨2,0x17ac24d1349c159f5c7bceec,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13c02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x119da382e9aa188232663204,0x110211000111,[.raw 2 0x35f5fd5 19 0x19391936012b012a141f0a1e141b640f013c02]⟩,⟨2,0x88fbdd7a8c8eeb33305dd08,0x112011000111,[.raw 2 0x35f5fd5 23 0x1e33192f012b02200a1e021b021a0a110c0e3c13013c02]⟩,⟨2,0x7f8ed5fe6aa0a53fbc3f180,0x100100111200,[.raw 2 0x37df57f 23 0x13002373c1e3b1e2f012b02210a1f0217180e32063c13]⟩,⟨2,0x4efa3afbfa2c0806b03ade4,0x1002100111100,[.raw 2 0x1fdf55f 27 0x373c0a3b0f380f340a31282f012b06200818021516116417013302]⟩,⟨2,0x1d207010bd962243d252426c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x5fbb2e9392298ba45737f08,0x1002100110100,[.raw 2 0x1fdf5df 29 0x503c0f3b193a193905352330142f0f2d012b0411180e41170133020304]⟩,⟨2,0x9514821f490c7a32b307638,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013c02]⟩,⟨2,0xa58d0754936f2665df2d1ac,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x7e411c8ac87a84f6bba4ac,0x1101000210011,[.raw 2 0x177fdf5 27 0xf3c053905370f350a340f30052d14230619040e14150132020604]⟩,⟨2,0x1a5b8dffdbd62de1eb2383a8,0x100200111100,[.raw 2 0x37ff55f 25 0x13002193c0a3b05370a330a2f052d1424041f0217040e0f15]⟩,⟨2,0xa5c60cea0662cad776645ac,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x60fbde7ebea4666aca16ae0,0x1020100110100,[.raw 2 0x1fdf5df 25 0x283c2d3a14381937012b082002140211100e2d130133020304]⟩,⟨2,0xcccca6ead475c7c480bc944,0x20110100100,[.raw 2 0x3fd77df 27 0x13a020f3c1437142e02210216021402120211060e040d50032d17]⟩,⟨2,0x5b0ac9c651e5d2990f5b538,0x120101010001,[.raw 2 0x37dddfd 33 0x1370132012d06233c233b19381e35232f012632230814021102100a0e78035519]⟩,⟨2,0x1748f3d48c0e87b4ee241a60,0x1121001010011,[.raw 2 0x177ddf5 21 0x53c0a37052e021d02160211020e020d1411013202]⟩,⟨2,0x6447342c0638b6db548a940,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x426090043dd0ea00433aa5c,0x1101001110002,[.raw 2 0x177d5ff 14 0x12d0223020c06012f0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5174.length) := [(0x19101af947174423a7ae4f48,3,40),(0xcf9b852f3a4a81d5ab905a4,3,41),(0x7e2b93890eb88fb3bf4b588,6,40),(0x54675133fa51787487c7488,13,31),(0x118f1fc66882a96750bc278,13,43),(0x3df4c1ebf488b189bd46a4dc,13,55),(0x1c534ee5613419aee910faa0,14,14),(0x1ac72c57118450900d085fb4,14,53),(0x250689aa3d542ae040bab850,14,55),(0x77ffdea6edca68072ad7650,16,16),(0x25d453a0b8522e3789298a0,16,30),(0x75b7aca1cbe2a2cd13ca064,16,43),(0x51aecb60c0f430b8a74bac7c,16,56),(0x21a91c3c1649c0542fa818,18,43),(0x1025f3ef6d01760da502b178,18,57),(0x4a0fe98f3e50bf7868b6704,19,43),(0x20cc4699f3a2c8d1200f190,20,25),(0x15948ed5a02c42e440b6ac00,20,35),(0x203d49402a020b86e85c34b4,20,59),(0x1048b53b5f3d3ba84d07706c,21,53),(0x1d9be350a62eaf15d913258,22,22),(0x31459d7d4eac71d16911d58,22,26),(0x5462ba437029d7f1de1828,22,43),(0x96099daf0f0014cee724434,22,47),(0x20a026869f57a1712e8bf830,24,25),(0x3fde447e314320be4118ce8,25,26),(0x286e0e09be0bfdc01b2f8068,25,29),(0xf4d4d4196d2a96059d1cb0,26,43),(0x914f22a77b391da67767a58,26,55),(0x4cce7a7ba7eb29f9399cd280,26,59),(0x198e7d05c83d0fec0580fa80,27,55),(0x2e4b3e269921c66e906fdc,28,43),(0x4346726792dac051a42fde38,28,57),(0x5412868388de31d51175d60,29,29),(0x991f9c5932ca77bf8203164,29,45),(0x13bb434743958aa9d67a3310,30,30),(0x5763fcf7290dbc3f20f7c810,30,31),(0xc8cfdcb560f198ac03063e0,30,32),(0x512bcf59b926631800ef5b4,30,43),(0x2f21f72cde807a7e3bf18e2c,30,58),(0xb431ecdbaaa316d8fbcd4c8,31,32),(0x50705bd8c3e40a7a127ea34,31,43),(0x76b714d1e24fc89aa0ff3f08,31,53),(0x1fa1cf8e98fcf7fbd25f1f74,31,55),(0x1a89fd3f578c1b9c662658d0,32,45),(0x57a1539ff6143b8b2290530,33,55),(0xecdf1a85317578aec8992c,35,38),(0x36988c14adbda3727e49024,38,48),(0xb23407738b6c6c24aedbcca,38,53),(0x79744fea3fe064563e3f142,38,55),(0xca80ad9acb47c780f156762,38,60),(0xe45940fd38079c8ce2f892,40,43),(0x19f02c3b57e1c7c1b233298,40,44),(0x3dddd4a1dbb97b88a033aa6,40,47),(0x4e2134313e0693542ce813e,40,59),(0xa2cf555c3164710a2f5622,40,60),(0x72e0e0641fd1ea353f4f75c,41,44),(0x205fc35a76b0e2805d543a,41,46),(0x1a1947f990c93a56090b834,41,47),(0x575ab4c7c62ac9d583b9676,41,53),(0x4959ce893897519da857a32,41,59),(0x820997a5bcfd3e819e60a4,41,60),(0x383c78fecdbeefe37afb763,42,44),(0x5b107af9a5eadc0a5bbc216,42,47),(0x6a1ee3ea9b1a5e2923e5a7b,42,48),(0x15a7027335051dcb492fd39,42,53),(0x76ea1cc131b26eea2e93f58,42,59),(0x33053b583ceb93c8b4ec441,42,60),(0x6e0572bce61a239ac7596c,43,43),(0x78c401b5c76de40c3163d80,43,53),(0x956779266aaea37fd5338548,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5174

namespace W113Vega13.C08.N5176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,4189,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x47eac,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,18820,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,59000,0x1101001210011,[.raw 2 0x177ddf5 29 0x53d0a38053705350a3305300a230219021302120211020e1419013202]⟩,⟨2,43597,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,27038,0x1001210100110,[.raw 2 0x1f777d7 16 0x139013501310601370132012d020308]⟩,⟨2,0x308b6,0x1121001010011,[.raw 2 0x177ddf5 25 0x53d0f370535052e021d021802140211020e0a031415013202]⟩,⟨2,0x1f65a,0x110011001112,[.raw 2 0x35f5f57 20 0x13c020304013d01380137013501320131012d0e]⟩,⟨2,49894,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013d02]⟩,⟨2,5816,0x110110000112,[.raw 2 0x35d7fd7 25 0x143a14381435142d012b081f021b0a10080e2d13013d020304]⟩,⟨2,82955,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,24264,0x1001001211001,[.raw 2 0x1f7dd7d 28 0x13d0203045f3a5f3901873501a530462f05292c1e2c10160e02bb13]⟩,⟨2,17795,0x1001001111002,[.raw 2 0x1f7d57f 25 0x13d020304143a14381435142d012b081f021b0a10080e2d13]⟩,⟨2,3857,0x1001100111002,[.raw 2 0x1f5f57f 20 0x13d01380137013501320131012d020310013c02]⟩,⟨2,40763,0x110201011001,[.raw 2 0x35fdd7d 16 0x1370132012d02030801390135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5176.length) := [(14457,0,0),(28981,0,1),(28778,0,2),(28901,0,3),(28941,0,4),(29020,0,5),(28964,0,6),(28930,0,7),(28980,0,8),(28963,0,9),(28991,0,10),(28798,0,11),(28834,0,12),(14538,1,1),(29125,1,2),(28903,1,3),(28750,1,4),(29025,1,5),(29055,1,6),(28671,1,7),(28887,1,8),(28962,1,9),(28926,1,10),(29007,1,11),(28777,1,12),(0x1d07b3,1,45),(14277,2,2),(29007,2,3),(28961,2,4),(29240,2,5),(29114,2,6),(28846,2,7),(29120,2,8),(28919,2,9),(29201,2,10),(28568,2,11),(28462,2,12),(14492,3,3),(28895,3,4),(28905,3,5),(28925,3,6),(28946,3,7),(28926,3,8),(28889,3,9),(28952,3,10),(28940,3,11),(28891,3,12),(0x8e6ef,3,15),(0x427ef,3,18),(0x4449c,3,26),(0x1fd82,3,28),(0x6b879,3,33),(2086,3,41),(0x1d0757,3,46),(0x11fd3d,3,51),(0x220185,3,54),(0x59c68,3,55),(0xa8891,3,60),(14516,4,4),(28605,4,5),(28755,4,6),(29255,4,7),(28875,4,8),(29020,4,9),(28766,4,10),(29091,4,11),(29385,4,12),(14603,5,5),(29060,5,6),(28484,5,7),(28834,5,8),(28869,5,9),(29025,5,10),(29062,5,11),(28592,5,12),(14558,6,6),(28622,6,7),(28888,6,8),(28969,6,9),(28951,6,10),(29002,6,11),(28722,6,12),(0x21644b,6,53),(14706,7,7),(28928,7,8),(28919,7,9),(28665,7,10),(29002,7,11),(29496,7,12),(14418,8,8),(28949,8,9),(28817,8,10),(29070,8,11),(29070,8,12),(14487,9,9),(28882,9,10),(28901,9,11),(28955,9,12),(14445,10,10),(29097,10,11),(28869,10,12),(14323,11,11),(28728,11,12),(0x36058,11,56),(14669,12,12),(92951,12,43),(0x8559f8,12,56),(0x16be37,12,61),(31777,13,53),(0x3e69b,14,47),(73568,14,52),(0x723ce,14,55),(0x88067,16,56),(0x11f5a9,24,53),(0x33ee1,24,55),(0x14c0c2,24,61),(70178,25,29),(0x274c3,25,50),(61847,25,52),(0x3854d,25,53),(0x21bc9,25,55),(0x4b3f6,25,56),(0x71604,25,61),(0x699c8,29,36),(0x35c1c,29,53),(0x61c26,29,61),(49946,31,47),(0xe68b0,32,36),(0x5d4cf,35,56),(0x1ca0b,36,43),(0xab6f6,36,44),(0xa158a,36,45),(0x1df5a0,36,47),(0x86c8f,36,48),(0xd6cbf,36,53),(0x1269ad,36,58),(0x59be8,36,61),(46683,43,44),(18138,43,49),(3588,43,53),(0x13c3a4,44,45),(90041,44,48),(0x148bfa,44,56),(27305,44,61),(0x94734,45,51),(0xfd4a3,45,53),(0x117893,45,55),(0x37a79,45,59),(0x267e3,45,61),(0x679d4,47,52),(0x12957d,47,53),(0x3fe8e,47,55),(0x38110,47,59),(0x123918,48,55),(0x8ad3b,49,56),(0x2499a0,53,55),(0x569a6,53,56),(22405,53,57),(0x4ce97,54,56),(0xe9fc7,55,55),(0x24ec52,55,61),(0x826d7,56,60),(0x2f6cf,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(521,![13,-8,40,0,-15,-12,-7,-11,-17,0,-18,31,20]),(15487,![0,2,2,0,-2,3,2,-4,0,0,1,0,-4]),(855,![4,16,16,0,-25,30,18,-40,-3,-2,13,1,-39]),(1327,![12,-37,-15,0,-3,28,-33,-3,-14,-40,18,7,2])]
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
theorem conclusion : AffineWireTree.Solves t5176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5176

namespace W113Vega13.C08.N5178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x47c56f1a3bcd19f4,0x20110100100,[.raw 2 0x3fd77df 12 0x13a0201370131012e020308]⟩,⟨2,0x22171166345b7f668,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370131012e06]⟩,⟨2,0x35c36331727345e82,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x33ac274df60308294,0x210011000111,[.raw 2 0x3df5fd5 10 0x13c02013e0131012c06]⟩,⟨2,0x827515f43d5ebcb0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13e013c013106012c02]⟩,⟨2,0xa0b55afe75e28eb4,0x1121001011011,[.raw 2 0x177dd75 12 0x1370131012e020308013a02]⟩,⟨2,0xeddef73fc2208116,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0xe36fc487ba0aac0e,0x1101001210011,[.raw 2 0x177ddf5 25 0x5380537053505340533052d14230419021304111415013202]⟩,⟨2,0x7c94023df25aa540,0x1101001211011,[.raw 2 0x177dd75 27 0x5380537053505340533052d142304190213041128031417013a02]⟩,⟨2,0x2afd1bab86616a08,0x1201100111000,[.raw 2 0x1f5f57f 10 0x13e0131012c06013c02]⟩,⟨2,0xdc16f7c9665d7836,0x210110001110,[.raw 2 0x3dd7f57 12 0x13d0201370131012d022308]⟩,⟨2,0x24b5cb80c8962950a,0x120101010001,[.raw 2 0x37dddfd 20 0x1370132012d06013e013b0131012f012c02030c]⟩,⟨2,0x4e809214cb03a916,0x120101011001,[.raw 2 0x37ddd7d 20 0x1370132012d020308013e013b0131012f012c0a]⟩,⟨2,0x1193777791b367bec,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1ab07a07fe88ecce,0x10210100100,[.raw 2 0x3df77df 16 0x13a020138013701330131012d02030c]⟩,⟨2,0xb75f27901fed9262,0x1010010200111,[.raw 2 0x1df7fd5 33 0x643e643c7d3b01c83a01c8346431062b012a01c823501932160a1003c219012c02]⟩,⟨2,0x3d5d593e59b23d8,0x1010210101110,[.raw 2 0x1df7757 21 0x53e053b05380532021f0217041402101411012d02]⟩,⟨2,0x7759a6c03ce4ca48,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5178.length) := [(0x1c354a282b152ae3c,3,14),(0x197c876868eedab164,3,27),(0x2db074e9dd9ce463a,3,40),(0x273ebc14286910d0,3,42),(0x335808bd48df08c38,3,43),(0xdceb80dd606300f1a,3,53),(0x27bda8557f89af078,6,25),(0xb94345361fdd78bc,6,29),(0xc6f83d0d8cbeedf1c,6,51),(0x2940fbdaec3791bbee,6,53),(0x10867327de9fed698,13,45),(0xf7896148f465570,14,53),(0x2cf4c76afa1c2ca5a,14,62),(0x13b6a0c542b70116,17,53),(0xfdc92b4498ae89f2,17,62),(0x9e8582dd5a784a3c4,18,56),(0x5f69ec6c7ee219e0,20,47),(0x421a9b487b71ccda8,20,56),(0x2244305930987a608,20,59),(0xc09f69e9b7f85974,24,31),(0xa4f92643f17c283e,24,60),(0x176e5804deb61888,25,31),(0x47a45334eed566fe,25,43),(0x6217178a89170dbe,25,50),(0x366542f9e4de4cab8,25,59),(0x7bf4d1c4bdc6735a6,25,60),(0x3dd0dcfdce445f374,26,62),(0x13e8924edfd5c5c90,29,29),(0x5c1ab07a21428ab74,29,45),(0x7ac7091f01f428c2,29,59),(0x57158f12d52589fd6,31,44),(0x5706431d9a886f3c0,31,59),(0x6c0ee3d3a5fc13004,31,62),(0xd80356a1565e0b6c,32,36),(0x2253dce4355839e788,35,36),(0x1f2c6a916296c41996,35,44),(0x2018b87b3ea42fc25a,35,49),(0x2068b4f767f8a926e,36,43),(0x2b8f0cb994f1415e0e,36,44),(0x50da6fc6a35da386,36,46),(0x1f739637ad03431e56,36,47),(0x78f82bf7c8eed20c2,36,59),(0xec10b3704673341e,39,59),(0x24166c318e2ac61e,42,62),(0xc026bb5a36cd4f55,43,44),(0x3d42cdb65f70094b,43,50),(0x102fc3912d44f0f04,43,53),(0xcc387a2a56dba7fe,43,54),(0xffed11d7e0abf1e6,43,59),(0xa1bc97644b8032f4,43,62),(0x7430eae460b7bebd1,44,45),(0xaaf4039d5ddd43ea1,44,56),(0x6caadd4287d53c6bf,45,45),(0x12c5fa9bf8749fe0d,45,61),(0x142c7f390de781d155,47,49),(0x128c364cebd8fc2e3a,47,51),(0xb2f6fe662c14e03a4,47,53),(0x9a98506d203cc867,47,59),(0x38973b9ccbaf40ec0,48,62),(0x3fd1a62d3b24a47f6,49,52),(0xe8db54bbbfdb89065,49,56),(0x16a8a464d9fe2ed33,49,62),(0x498cf2a6576f93bcb,50,50),(0xa2ce950b69d17ba,52,56),(0xc8c268d5ff5940a15,52,59),(0x7496e09fa1d5ad347,52,62),(0x84cfaf68e5839e90,54,61),(0x271ba89c702c6afd,56,56),(0x3bf86c2680494471a,56,59),(0x5334a154ca36285bd,56,62),(0xd657e1c7f5a8673e2,58,58),(0x3a6ce6ab82d6c98,58,59),(0x17901d4479634d9c94,60,61),(0xa3a4f69ec9a0cc013,61,61)]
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
theorem conclusion : AffineWireTree.Solves t5178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5178

namespace W113Vega13.C08.N5180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,56000,0x100100111200,[.raw 2 0x37df57f 12 0x13002013e0137012f020c08]⟩,⟨2,5434,0x100101111200,[.raw 2 0x37dd57f 12 0x13e0137013006012f020c04]⟩,⟨2,67990,0x20110100100,[.raw 2 0x3fd77df 10 0x13a02012e020c020306]⟩,⟨2,0x1f309,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,40247,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x19303,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,85612,0x1101001210011,[.raw 2 0x177ddf5 27 0x538053705350534052d052c1423041902130211020e1417013202]⟩,⟨2,0x45dd7,0x210010000111,[.raw 2 0x3df7fd5 8 0x13f02012c020c04]⟩,⟨2,30762,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,43803,0x1001210100110,[.raw 2 0x1f777d7 16 0x139013501310601370132012d020308]⟩,⟨2,342,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,11703,0x10210100100,[.raw 2 0x3df77df 12 0x13a02012d020c0203020108]⟩,⟨2,10537,0x210110001110,[.raw 2 0x3dd7f57 10 0x13d02012d0223020c06]⟩,⟨2,18249,0x1010210100100,[.raw 2 0x1df77df 12 0x13a020c04012d0203020106]⟩,⟨2,0x1a312,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,4950,0x110201011001,[.raw 2 0x35fdd7d 16 0x1370132012d02030801390135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5180.length) := [(9798,0,0),(19770,0,1),(19191,0,2),(19376,0,3),(19150,0,4),(19551,0,5),(19518,0,6),(18813,0,7),(19941,0,8),(19825,0,9),(19753,0,10),(18995,0,11),(19601,0,12),(9715,1,1),(19075,1,2),(19402,1,3),(19076,1,4),(19777,1,5),(19340,1,6),(18785,1,7),(19961,1,8),(19667,1,9),(20047,1,10),(18781,1,11),(19653,1,12),(0x1d8bcb,1,55),(9830,2,2),(19425,2,3),(19689,2,4),(19301,2,5),(19373,2,6),(20144,2,7),(18819,2,8),(18952,2,9),(19060,2,10),(19888,2,11),(19216,2,12),(9727,3,3),(19375,3,4),(19447,3,5),(19410,3,6),(19449,3,7),(19452,3,8),(19433,3,9),(19449,3,10),(19457,3,11),(19458,3,12),(0x11ef64,3,13),(0x952f1,3,27),(0x6a1a0,3,31),(18249,3,40),(9528,3,42),(93289,3,43),(0x95e99,3,52),(0x45ca6,3,53),(0x28209,3,54),(9994,4,4),(19093,4,5),(19392,4,6),(20259,4,7),(18589,4,8),(18991,4,9),(18669,4,10),(20123,4,11),(19223,4,12),(9796,5,5),(19419,5,6),(18816,5,7),(20033,5,8),(19854,5,9),(19765,5,10),(18973,5,11),(19644,5,12),(9658,6,6),(19289,6,7),(19487,6,8),(19457,6,9),(19535,6,10),(19325,6,11),(19571,6,12),(0x1aba61,6,53),(0xcfe79,6,55),(10519,7,7),(17918,7,8),(18512,7,9),(18274,7,10),(20726,7,11),(18930,7,12),(10387,8,8),(20260,8,9),(20537,8,10),(18259,8,11),(19920,8,12),(9899,9,9),(20130,9,10),(18612,9,11),(19576,9,12),(10147,10,10),(18552,10,11),(19772,10,12),(10201,11,11),(18996,11,12),(9671,12,12),(0x23fade,12,47),(0x3a9d34,12,56),(0x2b9ed,14,55),(0x1f4b8,14,59),(0x6f476,24,35),(55059,24,52),(0x5a840,24,59),(42786,25,25),(0x30eeb,25,35),(14129,25,43),(0x57358,25,47),(74525,25,56),(0x1cb00,25,59),(38977,25,62),(0x6d1c2,25,63),(0x32f1f,29,45),(0x4b65e,29,62),(0x61cc2,31,59),(0x1dc3da,35,36),(0xb9ee4,35,44),(0xa2cc9,35,61),(0x30b94,35,62),(63550,36,43),(0xb4865,36,47),(0x146941,36,48),(0xc0792,36,52),(0xc919f,36,56),(27013,43,44),(23127,43,50),(38715,43,53),(7128,43,54),(26325,44,47),(0xe7203,44,52),(0x23d452,44,56),(0x17fd14,44,62),(0xb06c1,44,63),(0x56a89,45,45),(0x7ddcc,45,51),(0x80d1c,45,53),(0x14c7bc,45,55),(0xbfd14,47,49),(0x67499,47,53),(63349,47,54),(0x2790c,47,59),(0x1d1a8e,47,61),(0x63bf0,49,56),(0x47ffd,49,59),(0x6a500,52,55),(0x56932,53,56),(0x36dd1,53,61),(0x4bb61,54,63),(0x23bb5,55,55),(25007,55,61),(0x37e3f,56,59),(0x2912c,57,59),(0x4ffc5,58,58),(76109,59,61),(0x3c963,59,62),(0x9e158,59,63),(0xd1091,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(404,![14,17,-16,0,-22,15,3,-40,37,23,29,-32,12]),(1016,![20,-40,-23,0,6,28,-3,6,-8,-28,15,-17,-11]),(951,![0,11,-3,0,4,1,14,2,7,-6,-4,-4,-20])]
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
theorem conclusion : AffineWireTree.Solves t5180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5180

namespace W113Vega13.C08.N5181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x30ddbda407604a76a380b509f2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013f02]⟩,⟨2,0xacb9356480f50e693d8a5e3ca,0x110210000111,[.raw 2 0x35f7fd5 11 0x193d012b012a1907013f02]⟩,⟨2,0x20f911f357878098764e6542e,0x110011000211,[.raw 2 0x35f5ff5 12 0x13c02013f0130012f020c08]⟩,⟨2,0xbb1d0f03693617647b81966a6,0x100100111200,[.raw 2 0x37df57f 27 0x130023c3f1e3b05360a34322f012b0a1f02190218180e0a0c5017]⟩,⟨2,0x278062b01c53469dd99b88a35a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x15800ce150db03c7118843760,0x100100121100,[.raw 2 0x37df75f 27 0x13002283f053d0f3b05370536192f012b061f02190414100d3217]⟩,⟨2,0xdf2151686c5fd8343a0b6c1be,0x1001120111000,[.raw 2 0x1f5f57f 31 0x1b93f4b3d32365535193228311930022b1e191c1804170e1001c319013c02]⟩,⟨2,0x1ac201465cd01440a1d33ea7e,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13f0130012f020c08013302]⟩,⟨2,0x6b126843d20ddf1f7a3f40b98,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e0138013606013302]⟩,⟨2,0xe897f3b16911137bb30127306,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xe162e9f5daa67dfa10825b490,0x100200111100,[.raw 2 0x37ff55f 29 0x13002463f0a3b0537053623350534232f5a24041f021902170c0e2d19]⟩,⟨2,0x21e51883b7a87d278e1fc009e,0x112011000011,[.raw 2 0x35f5ff5 12 0x13302013f0130012f020c08]⟩,⟨2,0x28934f7be5971b8d3f51285a4,0x10110200100,[.raw 2 0x3dd7fdf 27 0x13a020538053705350a34052d0a2c142306190211020e1e031417]⟩,⟨2,0x21f4e9e005956ce927b69e76e,0x1101001210011,[.raw 2 0x177ddf5 27 0x538053705350534052d052c1423041902130211020e1417013202]⟩,⟨2,0x72d7a5382954754972d61e656,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193f012b012a1907013d02]⟩,⟨2,0x8e51e86951d4832882d19afe4,0x1001210100110,[.raw 2 0x1f777d7 16 0x139013501310601370132012d020308]⟩,⟨2,0x832766dc7c3ef090f82578328,0x110120001110,[.raw 2 0x35dff57 39 0x13d0203f43f04a63e323b02933a03f43632311c2b082804a6230386195a12281101f00e0ca71b]⟩,⟨2,0x1f58ffc90f152ccc454c1137e,0x1121001010011,[.raw 2 0x177ddf5 27 0x193f37371935192e012b021d02160a140c110a0e020d5517013202]⟩,⟨2,0x1a5443dedb7fab61a5a80ec116,0x120101010001,[.raw 2 0x37dddfd 18 0x1370132012d06013f013d012f0223020c0a]⟩,⟨2,0x174ad00fffdc497bf88ae63744,0x1001020111001,[.raw 2 0x1f7f57d 33 0x4b3f4b364b35019631062b01280196230a1a1e1902ac0301fa15013d013b012d06]⟩,⟨2,0x138cfa5364fbd4e6ff7565599e,0x121001010011,[.raw 2 0x377ddf5 17 0x12e02013f013b0136013402320131030d]⟩,⟨2,0x1392bde113f435e2678a32bc,0x1011011200011,[.raw 2 0x1d75ff5 27 0x143f0a3b0a3719350a320a24021f04190216081504122317013002]⟩,⟨2,0x1a4e4e19c910dd663fbcd95aa,0x10210100100,[.raw 2 0x3df77df 27 0x13a020a3f0a3d0538053705350a340f2d06190211020e1e031417]⟩,⟨2,0xcf5b56e78ba205d97140af5e6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5181.length) := [(0xcf2b03411f09b3c318ac25bcc,3,41),(0x116afafddbeafb7294cbb8f7a,13,43),(0x25c9b9d1125eabafc7dc899514,14,14),(0x2d18482ea9d38b1d86bd9c135c,14,53),(0x8c0707571aac9b1f6f6de6cbc,14,55),(0x45300955bda71403a301854ee,16,43),(0x30201b6e0609ee0d21252b73b8,16,56),(0xf063ecd52f973a1c749ea2be2,16,61),(0xb03cb7d267c5ec0c3ffc0c880,17,19),(0x5ecb11638cc9b8c4c8b95d31e0,18,55),(0x12dd8a32befa8653b19d0d142c,18,63),(0x1e9590eb942c0a2f564d3c98e4,19,48),(0x73d0b7da175e36480b362de54,19,56),(0x3a924a8d593ffd7fe8e76ee0c,21,53),(0x99bdf3912e8d41bbbfc7675a8,22,25),(0x6589da529e4c3b4ec70ab4fc0,22,26),(0x658c9617e9ee76853684f59d6,22,47),(0x2f7432c76a798092de130acb94,22,59),(0x55e72c507fe4aa1ed8add7e89a,22,61),(0x935bd8032cbb77ea6929aa79c,25,25),(0x5c0c5925da89b8cc020caa274,25,29),(0x38a995fc7a2dc7a5fe047435e,25,43),(0x301e74fa1822c88b241907eb56,25,47),(0xa34221169ab570523bf6c841c,27,55),(0xbbba7d50b4123100dd2b268a0,28,56),(0x4bf5b36e4cc831b9767130893c,28,63),(0x2c522db50d6bd8182089f73a2c,29,44),(0x1443aa6f0a8d2abe9cc6845256,29,45),(0x50934c6a0229057fb4db3ae3c,30,30),(0x18ffbab30c98564de728a672f8,30,31),(0x253fceda57e986d5bf106527a,30,43),(0x259e41800c9bfa7d6c3aaeafd2,31,53),(0x379bbc3e1263e439769e7e20d6,31,54),(0x3c9e223d2ea639b5741294ffa,31,55),(0xc3bb72f2d12781dc647bf4990,31,59),(0x20f4697fb091178ba38a338810,31,60),(0x16dfb26ff1ea60b20c7a6129a0,31,61),(0x2346d154d4b6250ad0a4cad888,32,48),(0x2a41f74b30746b736a5a37e8a2,33,53),(0x23d52cce54baa31fe8c4f86290,33,55),(0x10b66ceea085fcf636f50aab0a,35,38),(0x1858df581155273e39935e1d52,36,38),(0xb138a17ada010a3c925f81a5,38,52),(0xbb123d0a7433c17cc179b3b74,38,53),(0x2c7b610975e38fd986bc985e0,38,55),(0x9887f6fc8785e2915703a86c,40,43),(0x47e38ae18d9537b756b73db23,40,47),(0x32d5be73e25302f5adb986e5f,40,55),(0x360fed386428a35798a63471f,40,59),(0x7c43d96df6fe20017d9483a01,40,63),(0x4c4484e88ad6ef49820ffb34f,41,47),(0xab31bc0173d05ed98acca5fc8,41,53),(0xa19177dbbc0b57086e6e4ff7b,41,56),(0xb31205857289e4ec43d31c694,41,63),(0x4d08a32338362f00bfe72a628,42,47),(0x4a8e70314f5ce903882517640,42,53),(0x1098782053950659b2f5d35d6,42,55),(0x533ad17b185240ce9b56186a5,42,59),(0x4f496bd065ff3fb1c6246b795,42,61),(0x6bf730ad93bfa6a1044a4a0a,43,43),(0x41f0fc35fdccc3578e0f65acb,43,44),(0xeb480d7637a7ac7114d329e04,43,53),(0x30ac02456bb2557ff4a1c5334,43,54),(0x38a7a434dab00978c33566f85,43,55),(0x5b1d80848fec89ff9cefdbaf,43,61),(0x339079ae62a2d30058d5d0b103,50,50),(0x1172d0e54793bc42c9029eaf7c,52,54),(0x4786972d0008e2691d9603fb2f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5181

namespace W113Vega13.C08.N5183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x50f8f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x19aa3,0x1101001210011,[.raw 2 0x177ddf5 23 0x53b0538053705331423021904130211020e1413013202]⟩,⟨2,44076,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,52379,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,66312,0x1121001010011,[.raw 2 0x177ddf5 21 0x53c0a37052e021d02140211020e020d1411013202]⟩,⟨2,84222,0x1121001011011,[.raw 2 0x177dd75 23 0x53c0a37052e021d02140211020e020d28031413013a02]⟩,⟨2,48485,0x110110000112,[.raw 2 0x35d7fd7 25 0x143a14381435142d012b081f021b0a10080e2d13013c020604]⟩,⟨2,74585,0x110111000112,[.raw 2 0x35d5fd7 19 0x19391936012b012a141f0a1e141b640f013c02]⟩,⟨2,43489,0x1001001211001,[.raw 2 0x1f7dd7d 35 0x13c02060403db3a03db3905a33506b93002de2f0b2a0e2901dc1e01dc106e0d0ca715]⟩,⟨2,10870,0x1001000211001,[.raw 2 0x1f7fd7d 35 0x13c0203a93a02ac3903c230192f7d2e182a01290a2003e01e3c1b3c1901f00d0bdc19]⟩,⟨2,99323,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,39474,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5183.length) := [(9501,0,0),(18317,0,1),(19062,0,2),(18285,0,3),(17863,0,4),(18026,0,5),(18363,0,6),(18030,0,7),(18349,0,8),(18561,0,9),(18428,0,10),(18414,0,11),(18756,0,12),(9220,1,1),(18111,1,2),(18398,1,3),(18636,1,4),(18417,1,5),(18414,1,6),(18529,1,7),(18370,1,8),(18332,1,9),(18391,1,10),(18349,1,11),(18259,1,12),(9913,2,2),(18343,2,3),(17435,2,4),(18424,2,5),(18341,2,6),(17148,2,7),(18326,2,8),(18402,2,9),(18270,2,10),(18760,2,11),(18762,2,12),(0x1a175,3,3),(18416,3,4),(18481,3,5),(18400,3,6),(18383,3,7),(18425,3,8),(18357,3,9),(18363,3,10),(0x2f7b09,3,11),(0x3514d1,3,12),(0x61e04,3,59),(9513,4,4),(18503,4,5),(18414,4,6),(19143,4,7),(18361,4,8),(18303,4,9),(18505,4,10),(18199,4,11),(18089,4,12),(9463,5,5),(18419,5,6),(17962,5,7),(18328,5,8),(18122,5,9),(18282,5,10),(18672,5,11),(18102,5,12),(9222,6,6),(18411,6,7),(18391,6,8),(18417,6,9),(18359,6,10),(18417,6,11),(18357,6,12),(0x1527f0,6,25),(0x546fc,6,29),(0x1ebec1,6,44),(0x13bb60,6,46),(0x16f731,6,51),(0x1f4147,6,53),(9896,7,7),(18545,7,8),(18591,7,9),(18558,7,10),(17854,7,11),(18340,7,12),(9225,8,8),(18475,8,9),(18402,8,10),(18328,8,11),(18457,8,12),(9265,9,9),(18444,9,10),(18262,9,11),(18543,9,12),(9187,10,10),(18294,10,11),(18414,10,12),(9327,11,11),(18288,11,12),(0x2310e,11,55),(9341,12,12),(0x22d8f,12,43),(0x1ab8ea,12,56),(22801,14,14),(0x1e97d,14,55),(2495,14,57),(1425,17,57),(0x2e975,17,60),(53336,18,55),(0x80f72,24,36),(0xfb2b2,24,60),(13711,25,45),(73374,25,49),(0x21a66,25,50),(0x2ded5,25,55),(1342,25,59),(0x6c1bd,25,60),(0x892f8,26,55),(2024,29,43),(59722,29,45),(0x3b9bc,31,55),(0x119227,32,36),(0xbf6d8,35,56),(32133,35,59),(63365,36,43),(0x30c28,36,44),(0x15aa4f,36,47),(0x2413e8,36,48),(84569,36,56),(0x62f4c,36,59),(0x957b3,36,60),(47122,42,56),(42877,43,44),(14773,43,45),(21580,43,49),(57232,43,53),(21906,44,48),(0x838b2,44,56),(0xd8bdd,44,59),(0x18a72,44,60),(31678,45,45),(0x1f196,45,51),(0xde5cf,45,57),(42500,47,47),(0x157a6e,47,49),(0x21718e,47,51),(0x64ef3,47,52),(0x2126a,47,53),(0x56aff,48,60),(0x8febc,49,56),(0x3039e,49,57),(0x1ef032,51,57),(0x37fcdd,51,59),(0x27d53,52,56),(0xbed6c,52,57),(0x7850b,53,55),(0x2a473,53,56),(37873,53,57),(70089,54,60),(0xbce60,55,55),(0x98cf7,55,59),(0x1c7de6,55,60),(0xd63f2,56,60),(0x5eefb,57,57),(0x3eb60,59,60),(0x4651e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(930,![18,-7,40,-1,-26,3,-1,-37,-2,-1,-4,12,8]),(1297,![26,-22,-8,2,-10,5,-2,-3,-7,-17,40,-26,-34]),(590,![28,-6,6,-5,-15,-40,-3,27,8,22,6,-20,28])]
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
theorem conclusion : AffineWireTree.Solves t5183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5183

namespace W113Vega13.C08.N5188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xb2b087d7f24273430428a2,0x210010000111,[.raw 2 0x3df7fd5 30 0x6940283f1438143228315530412f012b02101a0e01821501370131012c06]⟩,⟨2,0x21e6e328733a4c20f51f8,0x1210010000111,[.raw 2 0x1df7fd5 23 0x2840283f1438143228311430012b02101a0e4113012c02]⟩,⟨2,0xb85876a73314024e03bca6,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x1f47233d66196b1668bc0e,0x1011010001112,[.raw 2 0x1d77f57 35 0x1370131012f0203083c40053e283a19390a3819301e2d052c012b1e2302191a125519]⟩,⟨2,0xa773b3e94a839e692e5aac,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0xe59dbd88b075c67e39d5ca,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x51e2be47a477be2bd7d58,0x20110100100,[.raw 2 0x3fd77df 10 0x13a0201370209020306]⟩,⟨2,0x6b674a47fc10dcb3e76f6,0x10110200100,[.raw 2 0x3dd7fdf 21 0x13a020540053d0538053502190216021204110a11]⟩,⟨2,0x4f1bdd4c65218951ac4b80,0x1010010200111,[.raw 2 0x1df7fd5 32 0x78403c3f503a6438143628346431052b7823081642151210080e02891b012c02]⟩,⟨2,0x2e0bdb0e5bfd1f98fe8704,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132013106012e02]⟩,⟨2,0x6fdaf8f1318cff431e3698,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x5d551a6c6049628a4efa14,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x2f085cbccfc1ccb3ba8b2,0x1110001010021,[.raw 2 0x15fddfd 14 0x13702014001380131012f012c0a]⟩,⟨2,0x87ed78d0bb6bf25f9eea20,0x210001011011,[.raw 2 0x3dfdd75 37 0x13d02018c4001b93f323c01823a0f3901873502fc317830412d022a2e1966111a0e02b61b]⟩,⟨2,0x1575542c9aadfa1a830b7c,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0205400a3805370a32021704140210020e1411]⟩,⟨2,0x2968746fd4a766f496ef04,0x1010210100100,[.raw 2 0x1df77df 16 0x13a013701310601380133012d020308]⟩,⟨2,0x7bbe6ca52e100ac55c5c4c,0x100201010011,[.raw 2 0x37fddf5 12 0x1400138012d060131020a04]⟩,⟨2,0x12624bbac3778b2af513978,0x210011000011,[.raw 2 0x3df5ff5 36 0x1400203db3f02de3b02de3503db30092b0e2a5a1a6418321601e61405bc115a0f0ed319]⟩,⟨2,0xaa2af3f86bd92d318e8bc6,0x110021000011,[.raw 2 0x35fdff5 26 0x14002012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x12c82a54c0d413eb9a7a0c,0x1110020000011,[.raw 2 0x15ffff5 23 0x140013f013106052f052c0220021f021904180a060a0f]⟩,⟨2,0x4530989afefbedd550a0ac,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x7529dafebb28f6c0ce1788,0x1100100111200,[.raw 2 0x17df57f 12 0x1370131013006012f020604]⟩,⟨2,0x2a5120d2ce276603ec983e,0x1100101110200,[.raw 2 0x17dd5ff 41 0x14f34008fe3f0aad3a0cc039029336323409b0317d30342b072a32230a120da41118831b012f020304]⟩,⟨2,0x41228f664a787fd71296c,0x1102101111000,[.raw 2 0x17dd57f 10 0x1370131012c06012f02]⟩,⟨2,0x14d03deb9a4e92502a763a,0x1001010101112,[.raw 2 0x1f77757 24 0x140013801370231012f012d022302031001370132012d06]⟩,⟨2,0x5a52eb3080fc85694e1148,0x1001010100112,[.raw 2 0x1f777d7 24 0x140013801370231012f012d02230e01370132012d020308]⟩,⟨2,0xf62293bc58ba34580381e,0x110100210000,[.raw 2 0x35dfdff 24 0x13f013a012c060140013901370231012f012d0223040310]⟩,⟨2,0x2c2c8e44dbc6edbef693dc,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x8b88d9883d2ec8e5e8a07c,0x100101010012,[.raw 2 0x37dddf7 22 0x1400138012d06023701320231012f012d022302030e]⟩,⟨2,0x45eaaa942d2fa53ee9f05c,0x100101011012,[.raw 2 0x37ddd77 22 0x1400138012d020308023701320231012f012d02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5188.length) := [(0x5e207d943776349d2f9288,3,41),(0x689e5e5bab60c63f7abafc,13,52),(0x114f5c87eb5cbabce250938,14,14),(0x2c2f25286de9ccc03f5254,14,22),(0x7b9c35ccc3e8ac1c1123c8,14,63),(0x87c25838f68a9fe8a0c5c,15,43),(0x5136858c96e8ad9b09464e,15,56),(0x5d5edd1cb90ef9cb2db20,16,16),(0x3da540644a2d590804b8d8,16,31),(0x18d7ff95743687c00d068c,16,43),(0x101e9bd4c387787f50e59c0,17,18),(0xe5298501e71a2ea3c779dc,17,19),(0xe056972e6720abac951eba,17,57),(0x3f4f86d6a814cf3dd17774,18,25),(0xdc3827802a03230cad0138,18,29),(0x21019179c7a3b09ac3f238,18,55),(0x8dae7c79eef3d526c14b5a,19,57),(0xc82d4802041862f6f2200,20,42),(0x3dd9e53f3a4246b8179b40,21,21),(0x361c529d85d559341445f8,22,22),(0xf8acb1fda296c93d73b0,23,43),(0x75b866de8ba232cf074498,23,58),(0x9547cee0510f31f795ab2,24,43),(0xe7e34cf2143cddde2900fa,24,58),(0xa4d41006ec380d6aedf4,25,25),(0x18428414556b6548ed9ce6,25,42),(0x36876cb74910f7c0ae7574,25,43),(0xc2fa012858f101dad4d02a,26,64),(0x274602fb4babc416c37c654,27,64),(0x3faa1ddef808cb2bf95c846,29,45),(0x751e5c24774a1f765d116c,31,31),(0x3decbacb52956b43f5e992,31,53),(0x599f1c2c305619a5f934c8,31,61),(0xeba54a2bd387b7889c5e44,31,63),(0x69744516e7f8c1867d1b14,32,32),(0x4b8f1d39e914c9350acec,32,43),(0x21cf47ba0ef1010f57f6c2,33,61),(0xf4864bad58fbac0defeda4,33,63),(0x1f82f5e675185a0fa8d241a,33,64),(0x5216e68aaa5f4266b3d5,38,43),(0x59f76be1d124db18ce4c8e,38,49),(0x28593fe141f401f81ab620,38,50),(0x24212aaa85b9a9da0c84a,38,59),(0x128751546baf6dc17eb268,38,62),(0x34f9d6dfcea972663322dd,38,64),(0x557c27bd390139a357c15,40,43),(0xaa4bb20f578e79cd5dd60,40,45),(0xf24b44f1eb72fe42414a6,40,47),(0x3362afb1b2b1b5b5e798ae,40,61),(0x10d428f8941511cee24809,40,64),(0x67638a05028a18d3ddd7cc,41,49),(0x8e2a3f22a7b5024b8aff47,41,64),(0x2b6437f25eb991980516fc,42,47),(0x1bf5bfa696cc872e6117a6,42,50),(0x1f10908e143e2dc3e87d12,42,56),(0x3370058951b8b246cac648,42,57),(0x5d2fddae37ee3e0c1fd05e,42,58),(0x834ea4c6bbbc3d2889110e,42,61),(0x139a5e18a2318be87daae8,42,63),(0x2b4c81aa279d630ce5b24e,43,48),(0x26ff4717ebc741e989eaf0,43,54),(0x1b6c5db6e0b5e3d78e6ea1,43,64)]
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
theorem conclusion : AffineWireTree.Solves t5188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5188

namespace W113Vega13.C08.N5190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x20b6583cb451673d57b03926,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x3f607ac2ef39b94f9bb564fe,0x210010000111,[.raw 2 0x3df7fd5 12 0x1410130012f06012c020c04]⟩,⟨2,0x466ba7031bfd18f26440882,0x1101001210011,[.raw 2 0x177ddf5 25 0x53f0a3d053b05380535282306190c130611060e3215013202]⟩,⟨2,0xa78ef655d0a1379e379cd36,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020904013202]⟩,⟨2,0x457860aac081735b149208cc,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x300a51f67a4f65890b0a375a,0x110010000211,[.raw 2 0x35f7ff5 12 0x1410130012f060140020604]⟩,⟨2,0x2430ad96e4ec75c94cf74a0e,0x110011000211,[.raw 2 0x35f5ff5 12 0x1410130012f020608014002]⟩,⟨2,0x1aaf0221700ce1610e44f77c,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x108c985205264fee63ece56a,0x20110101100,[.raw 2 0x3fd775f 8 0x132020137020904]⟩,⟨2,0x19add1bc9d5d5c60903f332c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xbb900cc149fe751c440e924,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x10b8ff3cf3eb54245ff69fc0,0x210001011011,[.raw 2 0x3dfdd75 27 0x13d020a41053f0a3a05390f3514310a30052d02190611020e1417]⟩,⟨2,0xc66dcbde0ebf7d220413fec,0x110001021011,[.raw 2 0x35fdf75 29 0x13d02053f0a3a37393735052d022b022a0226021930180211020e7819]⟩,⟨2,0x29eee748012445ddce50aa8c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013302]⟩,⟨2,0x724b31683c0e416c168fb5a,0x1002101111100,[.raw 2 0x1fdd55f 8 0x140020604013502]⟩,⟨2,0xb939210ddbe40fabc2c931a,0x1101000210011,[.raw 2 0x177fdf5 27 0xa3f053e053b05380a350531142304190213041114150132020604]⟩,⟨2,0x179c37f68dcc385a08bf226,0x1020110100100,[.raw 2 0x1fd77df 10 0x13a020c04013d020904]⟩,⟨2,0x83bfdd2f2c7f0ba9f7cbf68,0x1101000210001,[.raw 2 0x177fdfd 14 0x13f0131012d0223080127020604]⟩,⟨2,0x53e655fcc78437649dce10a,0x1110000020011,[.raw 2 0x15ffff5 19 0x13f02052f052c0220021f021904180a060a0f]⟩,⟨2,0x193a987e05632fe2845bfed2,0x1001010100112,[.raw 2 0x1f777d7 22 0x14101380131012f012d02230c013d0132012d020c08]⟩,⟨2,0x6e85e76025cb0c3c20ed7b6,0x1100201010011,[.raw 2 0x17fddf5 19 0x1410138012d0601320131012f012c020a020b]⟩,⟨2,0x2ce6a9fb1e792e208eaf14,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x3211b7481fa4fd3fe2f61a68,0x101201010001,[.raw 2 0x377ddfd 27 0x12d020f41143805370f320527021f021702150a140210020f3217]⟩,⟨2,0x10ace697afb72ba7cf60d78c,0x1100101010012,[.raw 2 0x17dddf7 20 0x1410138012d060132012f012d0223020c02030c]⟩,⟨2,0xfbeb9621b69a7763dadbc94,0x10110200110,[.raw 2 0x3dd7fd7 19 0x13a0139013501270209012d0223020c020308]⟩,⟨2,0x8ce2ba560721a2ec0d6b0e,0x1100100011012,[.raw 2 0x17dfd77 20 0x141013b0138060132012f012d0223020c02060c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5190.length) := [(0x1480190fcdfea2ceb2ade618,3,41),(0x22d4b950e32ef59675127310,14,53),(0x8dea5653350053f4d43b913c,14,65),(0x584c12c91ea4015a281f2b6c,15,56),(0x1047f56e23f455dcd5dceb24,15,61),(0x13429029b3d49396960fffac,16,31),(0x936a6920723286a6275e9018,16,56),(0x1c2b4e3a652d73f24864cf88,17,17),(0x2aff843d7e8e32600abc83d4,17,18),(0x1633f88c6d50b306c3206458,17,56),(0x151c4d5fffdb1d27dec1ca3c,18,29),(0x2f9f6245adf03ae1dc701c1a,18,63),(0x42d9bb766098a78243d3ab26,19,45),(0x21588f029b05ca6511b8fb90,19,57),(0x19413983a567ee08dd465ee4,21,25),(0x453ee48abd48ae004c40bd72,21,53),(0x23c65fb9dc60fdfeed69aad4,21,58),(0x204fad660b07332e40b99d8,22,25),(0x11c20fe14ce3a3f9fe259bf8,22,47),(0x43bb848ceea6396043d41b60,22,65),(0x29f408a63d026a213ccbcafe,23,25),(0x7bc65405cd3d4a1bf6e94384,23,58),(0xfd07ba2a27003d0a13a1d4a,24,25),(0x749b0d0c0ef4a12c4f0129a,24,43),(0x1c9f6ed725840d888d93b6,25,25),(0xb753a21672b00280eaa0cfe,25,26),(0x220bd99dc2fa7b96a1014710,25,28),(0xa833a4ad76d989cc41d630,25,41),(0x1544ef15b2b408badc46061,25,42),(0x35c5193e0cc37f6ce8ea1b9,25,43),(0x7329c6468ca13446e19b4784,29,45),(0x115704302e17fe5cbfe06bc,30,30),(0xd047c26bc0e4847f46fbdc0,30,31),(0x1f9e8d1545479ee374154116,30,57),(0x577e94c48ef4d095964554b6,30,58),(0x80fca36192a94953038f012a,31,61),(0x225af7734be958f3d634d66e,31,63),(0x1cad79cdf02dadd6974cd43e,31,65),(0x6635f50f4ead7d5567f6ffa,32,57),(0x7ddb800af66473c02280cba,35,43),(0xd2a6873ad21b2ceb33ccf6e,38,49),(0x10c0971278725e4c2f86725e,38,50),(0x6bad035b2d1863b53eec2e8,38,56),(0x19aef4169b1fb27a7663a57,38,59),(0x7b8e404f2a531b9c812637c,38,65),(0x2fb690f421b3d3fb21fe90,40,43),(0x450756a0d4906ab2c632456,40,47),(0x694bcf5d0ad344374c9d74c,40,58),(0xc701fe3ad5f4735e8ad2fc7,40,59),(0x1559a732add27437ffc7bc93,40,61),(0x27a5f4ff56e285050058117,40,65),(0x44aea605105809757ae6ef6,41,59),(0xce27ac43ac23f23c9b0340f,41,61),(0x54dce42344a70bb42656625,42,47),(0xad5cc8ec4ef21d0f05c1c6e,42,58),(0x77da26bd26313e8ba5ce773,42,61),(0x11cab0cbf51b039eaaacc3f2,42,65),(0x8b38e31c6c08eadb5787635,43,44),(0x1ce69ade8957484b1c169808,43,48),(0xc7ccf62f27cb4195ea0f536,43,50),(0x103f8925c3edaea79afe13b6,43,53),(0xfd3d72820cb75aff292c48,43,54),(0xe1adeee5b902fd0767f7837,43,59),(0x3527ad9ac101adf594a66fb8,43,65),(0xa4ce318edc0c44273c1d57e5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5190

namespace W113Vega13.C08.N5193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x14bf59bddbc0c049acd5d2,0x20110100100,[.raw 2 0x3fd77df 12 0x13a02013d01370231012e08]⟩,⟨2,0x1212e996bf8641039b1f8e,0x10110200100,[.raw 2 0x3dd7fdf 21 0x13a020a3d05350a340531052c0a23061904110f11]⟩,⟨2,0x149fa4698743932ee17fc8,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13202053f0a3d053b05380535282306190c130611060e3215]⟩,⟨2,0x5eb431d8972bf68754f0ac,0x210010000111,[.raw 2 0x3df7fd5 17 0x143014201390135020901370131012c06]⟩,⟨2,0x382202548e31411e00ac1a,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0205380a370a320531021f0219041402101411]⟩,⟨2,0x6bc21f1da2bd3730748ce,0x1101000210011,[.raw 2 0x177fdf5 27 0xa3f053e053b05380a350531142304190213041114150132020604]⟩,⟨2,0x162c6076aa9b314d50aa4,0x1101001210011,[.raw 2 0x177ddf5 25 0x53f0a3d053b05380535282306190c130611060e3215013202]⟩,⟨2,0x1a02ef27b4685a44fbdfe4,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x2cfe8d9055162cb85e9180,0x100101110200,[.raw 2 0x37dd5ff 16 0x1430139012c06013d01370231012f08]⟩,⟨2,0x30d81bc52a8734a87c5d26,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x4aaa1a771672d06438baa,0x1100100110200,[.raw 2 0x17df5ff 20 0x143013f01390131012c0a013d0131012f020608]⟩,⟨2,0x11fc54893d810401ac90f4,0x1121000011011,[.raw 2 0x177fd75 14 0x13f013d0231012e08013a020604]⟩,⟨2,0x19b6ca4f5ab2fbec7346c0,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370131012e06013202]⟩,⟨2,0x33af7689e27d4d319bfa2,0x1001210101110,[.raw 2 0x1f77757 12 0x13102010401370132012d06]⟩,⟨2,0x28fc4d399c5a874a04ff8c,0x101101010002,[.raw 2 0x375ddff 27 0x12d020543053d05380a3705340a320a310a23021f041904161417]⟩,⟨2,0xc13455160b03004a2e842,0x112010000011,[.raw 2 0x35f7ff5 8 0x135020140020604]⟩,⟨2,0x179db347e534fea856effc,0x110010000211,[.raw 2 0x35f7ff5 15 0x14301420139013502090140020604]⟩,⟨2,0x31454730ac47dd4a1cedc8,0x110011000211,[.raw 2 0x35f5ff5 15 0x1430142013901330206020b014002]⟩,⟨2,0xc0ee02eaf0be32a2bafe2,0x1110010000211,[.raw 2 0x15f7ff5 23 0xa430a3f05380531021f02190210040e14110141020604]⟩,⟨2,0x9c7add2b949c69f05a46e,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x156a3b588b3c43e089217e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x17115e134a7524d60cae78,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x2ccd55c7342a7c4f8e7fa6,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5193.length) := [(0x4c3d9fab4e0efcf41ca8e0,3,43),(0xd0eadcca163e3f3916d2,6,42),(0x414f86ddfd696671eeb162,13,47),(0x355346c487776ac08324c2,14,63),(0x1a4e45aeb73c18961b4834,16,36),(0xcc121c2d075233a5c16e20,16,56),(0x34cc9df4edfe0d33a7dfe4,16,63),(0x1669bbaa93b3a6d461751c,17,45),(0xc7c84db57fdd33ad96aaec,17,57),(0x339ff3d250c7a6cb2b3ae4,17,63),(0x56657c43dd643172f3046,18,56),(0x15a170421fa161b9be0cae,18,59),(0x13525a5b0711508dd52a4e,18,61),(0x4e8d444c0448ae569219e6,20,47),(0x200dcc57458e585356e4f8,21,25),(0x4b2ef361fb7ea190a6680c,21,49),(0xaa21ce66c3ddee1e407a72,21,53),(0x1d7f8e76a1b677dd71b4e4,21,60),(0x21c94cb83c37a73c01f80,23,25),(0x7d0c6298a5b1a7ae8a3b8,23,35),(0xbcc9f62a715c98bc71528,24,24),(0xd7a537733c81ca17e7c58,24,58),(0x566e738d6a1c696eb6b24,24,63),(0x146495fb6a455344a29634,25,25),(0x1f3018e7535886e4b66b68,25,27),(0xb434337264f9dee19ca24,25,28),(0x164f8d3e0a199cd2bdcbbc,25,30),(0x7d5a2d9ba274471ab9aa0,25,31),(0x4e78975a9afb688b4c64e,25,42),(0x12d6ee06d3c874f1f340ce,25,43),(0x59b56dfe71fbf1488c88e0,25,47),(0x41ace869f3bde75fd0c18e,25,58),(0x2a11f4f0fa1dc5e3fc5b42,26,61),(0xfeaa926b2900341c6aab6e,29,45),(0x4c105c33e3cc1fb78a7b9a,29,65),(0x1bfca5fe5e597b704fe8e90,30,36),(0x7b99e05f8f05899b67ca78,30,61),(0x35cd22408f56c870da9da8,31,35),(0x369e98a89ae315faebbdd4,31,58),(0xd1128ad80167440335ca7c,31,61),(0x1714fa6f1b59d3cab28830,31,63),(0x6fe731330debc106044436,31,67),(0x1e54860286238b0c905d30,32,36),(0x2e5d5c8a555d16487b7810,36,42),(0x1db1b08291fa7a19bd29f6,36,43),(0x69717b165270613b9334f8,36,67),(0x71c06521c27f99129c4bd,38,57),(0x65ede06647bf919c5fb6b,38,58),(0x18ad5311bd93164783eaf9,38,61),(0xb2cfffb203f91786872b,38,65),(0x3340df9e1697a7146e518,40,56),(0x4ee6e709e04b6c05a78f0,40,61),(0x154c7515f1654433473c9e,41,61),(0x13ace718cacb87886a46c5,42,61),(0x2c8689e5510cc9f5ec0fce,43,44),(0xc65953139577d74cd9aa0,43,49),(0x9b22ac455fb498502c103,43,50),(0x918e7ebf3e7268c047602,43,53),(0xe95659c121bf4922855b4,43,54),(0xaa01df175e758c5fef670,43,60),(0x2dcd45ace10653cbe26cdf,43,63),(0x956c0c0d52cc9b1003f2b5,44,57),(0xd462fd8baba9ec22a18333,44,65),(0x96c5bd3dd29771e7d8958f,47,60),(0x15fd0d359a89cf86aaef8e7,50,58),(0xf0d6f990e432d282146ea,52,63),(0xd7456eb90058f8e68b6181,58,58),(0x5bc8d5f3673df43159b290,58,67),(0xac6a8bcf25ba02b0e39a0e,67,67)]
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
theorem conclusion : AffineWireTree.Solves t5193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5193

namespace W113Vega13.C08.N5195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x41c7b35999a78db31fa49b6c,0x210010000111,[.raw 2 0x3df7fd5 10 0x1440201370131012c06]⟩,⟨2,0x39af38aea4bcdaabfdccb7e8,0x110010000211,[.raw 2 0x35f7ff5 8 0x144020140020604]⟩,⟨2,0x11244f0b37c29fbc1568955c,0x110011000211,[.raw 2 0x35f5ff5 8 0x144020604014002]⟩,⟨2,0x10c42eee39c8edabcf8adf9c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x1ad97c75ea9206d0dbd71214,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013302]⟩,⟨2,0x3f2ce04be6cc03ed16afff8a,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0xb5bbc4abff2787e2240b1f2,0x2101111100,[.raw 2 0x3fdd55f 12 0x14102060401370135013106]⟩,⟨2,0xe5e375dec991ab5da24e898,0x20110100100,[.raw 2 0x3fd77df 12 0x13a02014001370133020308]⟩,⟨2,0x210c010e9f81c0975dafd5ee,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13a0205430542053d053505340a230419021204110f13]⟩,⟨2,0x71da4046e7792f353adc9ba,0x101201010011,[.raw 2 0x377ddf5 14 0x1440143012d0601370132013106]⟩,⟨2,0x2dc8684762a2ddccf9e5a20,0x1101000210011,[.raw 2 0x177fdf5 27 0xa3f053e053b05380a350531142304190213041114150132020604]⟩,⟨2,0xd4a0acc872146b623afe280,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x7f798046f5321b72e129322,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x1968ae775f4d4b6a2d37d4da,0x1121001010011,[.raw 2 0x177ddf5 10 0x1400137013306013202]⟩,⟨2,0x31ea5730f87a5be4061a5b0,0x210111000110,[.raw 2 0x3dd5fd7 12 0x13c02013b01370131022308]⟩,⟨2,0x1a9ece96a68695feb970a4a6,0x1201000110001,[.raw 2 0x1f7f5fd 14 0x13f0131012d022308013c020304]⟩,⟨2,0xe4d926deee5ac5686cad50a,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0205380a370a320531021f0219041402101411]⟩,⟨2,0x1573467253842318d518f6bc,0x101101010002,[.raw 2 0x375ddff 16 0x12d0201370131012f0224022302030c]⟩,⟨2,0x8339bd5d945662d6578c552,0x101101011002,[.raw 2 0x375dd7f 16 0x12d02030401370131012f022402230a]⟩,⟨2,0x187b70042156075bf89649e,0x1010010100112,[.raw 2 0x1df77d7 16 0x1370131012f022402230a012d020304]⟩,⟨2,0x1db3e3cd088cd7112c043f36,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x44501225a0c764dfb29d4c4,0x1110000020011,[.raw 2 0x15ffff5 32 0x13f02194201c841193c19331932192c012b06263c1f46191e1801c80601fa19]⟩,⟨2,0x6a693e09e445e2c4c84d890,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f14104f1331a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5195.length) := [(0x6cc7aa12bbcdd99cc230cce,3,41),(0xc19d0ab1df0c555ccd89c84,3,43),(0x5e5389ce1316b95cd5cf534,6,40),(0x5d993cd8bde93453c8d3a14,14,14),(0x371349da834a60aa7fc0fb36,14,63),(0x5534d60e82e2a3b51bbac50a,15,61),(0x50a9f92f00271b664179846,16,43),(0x4e57c6dafb23ba33f2ae1b94,16,56),(0x6a4c45662e00e8af8018a20,17,17),(0x313d1ac37b3fe38e41349440,17,44),(0x130f912c5b2b58746d0e6d0c,17,61),(0x60ca0cbcf10ea1076fe71bbe,17,67),(0x63d4ae61f0f4b7c80c34b60,18,18),(0xc8ac0c4ff4a6b8c856cb838,18,45),(0x679e930f1b65c1db93ef3e4a,18,63),(0x31dddb9ea0d315bce02ff0de,19,45),(0xcf9a1e41dd20914f599edf2,19,59),(0x627f95100ee1047a8768d6c,19,61),(0x5c56aadda40e76a524152e66,19,67),(0x391f5fe737ae77612651ebc,20,20),(0x30029be86b08039da4af6a08,21,49),(0x4e1233c0f83f6628d82792a2,21,53),(0x109943faf0ba54842ec54622,21,58),(0x32edab01c4f519cd8250b068,22,25),(0x6aab324baac1246210a30c0,23,58),(0x3f210cc032169ee26a829cf2,24,56),(0x6b557a84b92067539fa18f8,24,61),(0x241e072c791bb5df5b2285f8,25,25),(0x16b31f9bb8479aaee3e162f0,25,31),(0x581db8ab504e63c98389796,25,43),(0x24cbbcae5e3ae4e01a603d16,25,47),(0x127cd7a65e02b8d07fd5ab62,26,61),(0x272fc3a2f79a2a86017cf50a,26,63),(0x7346d4c4d5a8d9cebb11798,26,67),(0x1f57c6e88f3a3021ecac6240,28,67),(0x2acd5d25cb197ac757b3a90e,29,45),(0x1fe8bf523f67c998f80e7a4c,29,67),(0x7694c25ea68eb48f14af62,30,43),(0x709877f62f8f0f1b1751e8d0,30,50),(0x4afaf899f30064b460dfa0c6,30,57),(0x22234b1c86f7995ae40aa6c8,31,31),(0x1a6acf935f15d6c1bd324cc4,31,53),(0x86fe4b5c8a595fc38bca36d0,31,61),(0x25fd35f7bc1a3ff33215fb3a,31,68),(0x818b8a93f5a55ded855462c,32,44),(0x21d1d3ae8f5f63d4d3811238,32,59),(0x18872cc7a08ecfa8762268b4,36,43),(0x96c441ed80168570cda95e4,38,49),(0x74ca6668dff58c24e8d8d1a,38,56),(0x46237a47604ce643f25515f,38,57),(0x771a25b6791a9db753c581f,40,47),(0x2eea2faa6603bab8d2da05f,40,50),(0x80cdb906ac232bc68884ea6,40,58),(0x5b5673fce2825a421179e07,40,61),(0xacff0fc93b45c009fb79b14,41,61),(0xfb8275ee57ec4e612541cc,42,51),(0xf21d68e29451bb4999ec5e2,42,55),(0x8a57bf35ca280cbd24da8fb,42,58),(0x92b1b6770f3a8414e19f66,42,61),(0x20d78142f76a7921ca602d80,43,44),(0x3efeb8bc0179c2f1f172366,43,50),(0xc7b5c840134c06fd5855103,43,53),(0x13dc27fe4584c693e35120e8,43,54),(0x473ef4359af297e8f4fd5e,43,61),(0x743be602ef6bfa929d7fca0,44,57),(0x8fd43a4f7358bffb4bdebcc6,48,56),(0x428393270139ebc794a8f0ef,48,57),(0x47b9f92b3dfa77c1daaf80c6,52,63),(0x9f157c6b4164992652a895ef,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5195

namespace W113Vega13.C08.N5196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x79e3717a3ea9445a0fdd3fcc,0x110010002111,[.raw 2 0x35f7fd5 6 0x14202014402]⟩,⟨2,0x37d0b8380a46da708ed9ae4a,0x110210000111,[.raw 2 0x35f7fd5 24 0x643e643c6435092b042a281f0a1b2818321002c513014402]⟩,⟨2,0x2f5ef144a337e38746d4d302,0x1002101111000,[.raw 2 0x1fdd57f 24 0x14402193e69353730372f01260a200a1b141a200e01b913]⟩,⟨2,0x33f54db45d29a0fabe530cee,0x110020001111,[.raw 2 0x35fff55 21 0x142020f440a3c053a0536052d0525061904181911]⟩,⟨2,0x6fd8027ff0e26d59aa562886,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x50bc28a6d2098288ce909426,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013302]⟩,⟨2,0x4abcf909f84917a29090ea7a,0x120010001111,[.raw 2 0x37f7f55 21 0x1420241441e3f233a052e01260a1d0a15020e3c11]⟩,⟨2,0x1a92b5653518ef86a4e9072,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401370131012f06]⟩,⟨2,0x1749318a75cc9fc6bdecb59e,0x1001010111002,[.raw 2 0x1f7757f 36 0x7d44323b01af367d3502ac310c2b022802de235a191418141605bc0304bf19013e020604]⟩,⟨2,0x3f4cff7616b89a86526cd150,0x1100101111200,[.raw 2 0x17dd57f 12 0x13701310130020608012f02]⟩,⟨2,0xc506c878ae89a109562956a8,0x1001020110001,[.raw 2 0x1f7f5fd 33 0x2344143f193a2336283550310f2d032b5023181902180411040e7d1b013c020304]⟩,⟨2,0x3384fa41a398890034aa6b9c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1e894da6e6f965d7bb41ab5c,0x20110101100,[.raw 2 0x3fd775f 23 0x132020544053f0537052e021d02160211020e020d1413]⟩,⟨2,0x6013eff23fedfc5f7d0f2a00,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13a0205430542053d053505340a230419021204110f13]⟩,⟨2,0x16a2246882931f18b2385e7e,0x1011011200011,[.raw 2 0x1d75ff5 27 0xf44053f053a05371433053114240a230219041604151917013002]⟩,⟨2,0x196481b3b0ab4f62c24c87bc,0x110201000111,[.raw 2 0x35fdfd5 31 0x13e0206041944053c05380a3614350532053105300a240419061814031e19]⟩,⟨2,0x200d0863472fb4d9549521fc,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302014002]⟩,⟨2,0x578618305831d240677fd166,0x1121001010011,[.raw 2 0x177ddf5 23 0x544053f0537052e021d02160211020e020d1413013202]⟩,⟨2,0x19212df2a0bd7ab9fe9a976e,0x110101000112,[.raw 2 0x35ddfd7 36 0x13e0206047d44323b01af367d3502ac310c2b022802de235a191418141605bc0304bf19]⟩,⟨2,0x1a45ebdf9fa667608b8150e6,0x110101001112,[.raw 2 0x35ddf57 35 0x13e02060203062344143f193a2336283550310f2d032b5023181902180411040e7d1b]⟩,⟨2,0xa5518fc3d5418193640c1d42,0x120101010001,[.raw 2 0x37dddfd 22 0x1370132012d060144013f013c0131012f022302030e]⟩,⟨2,0x94910c78d77c6a94c9e9e888,0x100200111100,[.raw 2 0x37ff55f 25 0x130022d440f3f0a3a0f3505310f2f1e24081f0419080e1915]⟩,⟨2,0x1a6676bf9e7cf5b457a0dcd6,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x123c6a247caa0d3a92d93dd8,0x1001200110001,[.raw 2 0x1f7f5fd 39 0x2f744194101c83f01963e323b643a4b3501fa31322d0c2b072a019623281903901b013c020304]⟩,⟨2,0x13ebfe868a7e2b92d74bfb4a,0x1101000210001,[.raw 2 0x177fdfd 31 0x13f0131012d0223080f440a3d0a3914320a2f041f081e04190214020e2315]⟩,⟨2,0x1054374afbcfe39bc38d7738,0x1101000111002,[.raw 2 0x177f57f 16 0x13b01370131022308012f0224020606]⟩,⟨2,0x28398682e66d04b977ed14b4,0x210111000110,[.raw 2 0x3dd5fd7 12 0x13c02013b01370131022308]⟩,⟨2,0x2694e64eb4b650fb8b629408,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0205380a370a320531021f0219041402101411]⟩,⟨2,0x2fcb8c41054867ab2cbf91d6,0x101201011001,[.raw 2 0x377dd7d 23 0x12d020304053f0a3a05390a24021904140210020e1411]⟩,⟨2,0x5be932bbead5cd07163d778,0x1210110000110,[.raw 2 0x1dd7fd7 14 0x13f013c013106012d0223020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5196.length) := [(0x2296a8285a170241d32cce20,13,14),(0x106164aa570638818a2b1dae,13,53),(0x941498172a677e6cfc809464,14,14),(0xebb35870b44118753d74e720,14,53),(0xae632b1d8b9e639d070d1a6a,14,63),(0x872351b2f26e8d7e2e795514,15,63),(0x58a106dfc9a58dfdf6f8da50,16,16),(0xb8ba0fcb6a00ee198afb4b40,17,19),(0xe228fa1b5efab38fa82c5de2,17,59),(0x463cddaa196800d54db4749a,19,48),(0xf624eb05f86fdbadd1e9a2e4,21,24),(0x5e6fd0cd804f033d34c285c,21,25),(0x918d8851f6a0765079e71352,21,53),(0x2c2cf5bf67e1413a9d76d444,22,25),(0x547edd6c20c88676d140a2f2,23,58),(0x3200eef2f22e091b16e33c8,24,42),(0x62a95999ce1283087d2f4a0c,25,25),(0x95b2ae54d23dbac285ffa38,25,28),(0x3d10187f1411d2d69c50d458,25,29),(0x48842a1fdef9294a8034006,25,40),(0x678d983165f2109de71c9c6,25,41),(0x74c8a65d486b244c989a3c2,25,42),(0x12207ccfbd577e3c4b1fbf10,25,43),(0x1322d020c476337f4c591e82a,26,63),(0x3971bfb572c5a0246de66ab0,27,61),(0x5b05a8686c8c261179b308ce,28,60),(0xebe58b850940c7606ddacc00,29,45),(0x162a25b65a13a5d65d34a40b4,30,58),(0x1a4ab9fd7cd90f8b4ed0376c8,31,61),(0x4aeb7234c0be7165f1c58c6,33,53),(0xeb91ca86b73b24a67855b374,33,63),(0x5716068398738bd22848191a,36,38),(0x215e518acb5a0550b85fed00,36,43),(0x1979377b80f7901bf2c96ab,38,50),(0x902bd76c3f1407c4d918abc,38,59),(0x1f86d2935149012a6bdd2a24,38,61),(0x227747e47050868eb2f3d01,38,62),(0x8140f6232455d79c9d6aab96,38,68),(0x320f85f8603a8a962c7c4816,40,47),(0x10324591972762889f18d433,40,54),(0x928ad2f20e3e14ab178e96c,40,63),(0xad803c03bdd7b9e18c8374,40,68),(0xf5c518fa88b10f53c345856,41,47),(0x4aceb3c1b0041b1f535c0f32,41,61),(0x37938d8e8864d5ce68147db,41,65),(0x359432af434fa0239460e92e,41,68),(0x5c4ed4b6805b5800688bf506,42,47),(0xfb13766ffe133588defe323,42,56),(0xcccaefade013ef3a53e29b8,42,58),(0x6806ad4b66d39a30fd4510a9,42,60),(0x2ebef82692d843befe3215d1,42,61),(0x3d180063e7eafbda99fa4f41,42,63),(0x402a7e0f1f38aad079775300,42,68),(0x31a87c965f80136904e9a267,43,44),(0x31d65b479e115fad9e8dd1e,43,45),(0x46e8dca2c75a2900c0d28f06,43,53),(0x35b317c58020ce4e50f259cb,43,54),(0xac49c46a4cc0e723cce3da0,43,59),(0x229108fbf023a2a14d97b555,43,60),(0x3a533f14964513816181756a,43,63),(0x5f2816fc200df1d4e261f14f,43,68),(0x1e15ea60fbbed157059318bdc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5196

namespace W113Vega13.C08.N5197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x64749f88ef3ce25487038c7a,0x110210000111,[.raw 2 0x35f7fd5 28 0x643e643c6435092b042a281f0a1b2818321002c5130142013d013106]⟩,⟨2,0x507c377b9b26f990730bd27e,0x1002101111000,[.raw 2 0x1fdd57f 28 0x142013d013106193e69353730372f01260a200a1b141a200e01b913]⟩,⟨2,0x2b970af4c602ea3a194fb51e,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x7a03ddcd04b6b4f3f4ad0fbc,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x3009c4ce93613b4a8905bbbe,0x1002100111100,[.raw 2 0x1fdf55f 6 0x14002013302]⟩,⟨2,0x31691e8f23cac4822b13297a,0x100100121100,[.raw 2 0x37df75f 23 0x130020a420a3d0536052f021f021902180214020e0a13]⟩,⟨2,0xa32432a84eecbe499e9ad42,0x1001010110002,[.raw 2 0x1f775ff 42 0x48d4204bf3604bf3507e8312e2b042a022808fe2301fa195018141614120ea119013e013d0131020608]⟩,⟨2,0x1719006d23ff9443b08bf9f4,0x1001010111002,[.raw 2 0x1f7757f 36 0x7d4203db3d323b01af367d350687310c2b022802de235a191418141604bf19013e020604]⟩,⟨2,0x1dc028e57b0e277d88f5e82e,0x1001101120000,[.raw 2 0x1f5d7ff 31 0x142023c3d193c23360f352330232f012606210a1f1a1a04180410020f641b]⟩,⟨2,0xe8831fbdeba8e44815fe482,0x2100111100,[.raw 2 0x3fdf55f 10 0x1410201370133013106]⟩,⟨2,0x515289400d93abf1ed8d1e10,0x112010000111,[.raw 2 0x35f7fd5 28 0x193e69353730372f01260a200a1b141a200e01b9130142013d013106]⟩,⟨2,0x7b4e5962ff5acaef6bf41ae,0x1001210110000,[.raw 2 0x1f775ff 35 0x1942053d053c05380a36143505320a3105300a24041906181e19013e013d0131020608]⟩,⟨2,0xc3ddad0051004328f19d90c4,0x1001020110001,[.raw 2 0x1f7f5fd 40 0x48d4204bf3604bf3507e8312e2b042a022808fe2301fa195018141614120ea119013d013c013106]⟩,⟨2,0x1e6247b88b100788815d21b8,0x102100111000,[.raw 2 0x37df57f 20 0x142013d0135013101300a01370131012f020608]⟩,⟨2,0x36931a796f9a0077fd4b8e1c,0x110201000111,[.raw 2 0x35fdfd5 31 0x13e0206041942233d053c05380a3614350532283105300a24041906181e19]⟩,⟨2,0x1f062f5f2f4add42f8ab55fe,0x110101000112,[.raw 2 0x35ddfd7 36 0x13e0206047d4203db3d323b01af367d350687310c2b022802de235a191418141604bf19]⟩,⟨2,0x345eeb736a6407d83fa9533c,0x1001200110001,[.raw 2 0x1f7f5fd 42 0x3c24201e13f01c83e01e13b01e13a01e1310b2b012a50195a160a140a135a1205bc1b013d013c013106]⟩,⟨2,0x2410a5f30f094f232ac2a902,0x10110200100,[.raw 2 0x3dd7fdf 21 0x13a020f3d053505340a310a230419021304110f11]⟩,⟨2,0x31a68d54199b6a0bd0b1a292,0x20110101100,[.raw 2 0x3fd775f 21 0x132020542053f053d021d02160211020e020d0f11]⟩,⟨2,0x21a920d85a20efc05c9261de,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x2eb3f19f34ce0228c2cd4d7c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x7d17185233005de892f670ec,0x100200111100,[.raw 2 0x37ff55f 25 0x130021942053f0a3d0f370a35053219310a2f081f02190f15]⟩,⟨2,0x2cbeebf7462ff72066087484,0x121010000011,[.raw 2 0x3777ff5 12 0x13502014001370132020608]⟩,⟨2,0x372e562fd64e9e223f08b410,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302014002]⟩,⟨2,0x1963b676aa6bca445604e46a,0x1100100111002,[.raw 2 0x17df57f 16 0x13b01370131022402230a012f020604]⟩,⟨2,0xb5f63fb23ed098f797442bf6,0x120101010001,[.raw 2 0x37dddfd 22 0x1370132012d060142013f023d013c0331012f02230e]⟩,⟨2,0x222b8d597e463fb05e720136,0x120101011001,[.raw 2 0x37ddd7d 33 0x142033d0136013402320131022d020603110142013f013d013c0231012f02230e]⟩,⟨2,0x3a641aeab0d18ebe6b275c2,0x110211000110,[.raw 2 0x35f5fd7 31 0x13c023c420f3f143d323b05381e3428321e31012b0a230e190e160a125f1b]⟩,⟨2,0x4fe428524f3ad3d3990c2bc2,0x110101020110,[.raw 2 0x35ddfd7 38 0x141013c0137067d4203db3d323b01af367d350687310c2b022802de235a191418141604bf19]⟩,⟨2,0x2806355c6f773f6813d6437a,0x1110210000110,[.raw 2 0x15f7fd7 38 0x13f013c01310601d2420a410f3e693d553b19325f31282f022b01c8233a1f0a19081601871b]⟩,⟨2,0xebdbdeadd917267748be552,0x1200110001,[.raw 2 0x3f7f5fd 41 0x1c342054101963e01c83b0a3a018c322d2f022b01be23021c3e19021601ff19013d013c0137023108]⟩,⟨2,0x5d6d33461fdd8cb29ab2c65c,0x1121001010011,[.raw 2 0x177ddf5 21 0x542053f053d021d02160211020e020d0f11013202]⟩,⟨2,0xdde8687506f9684457c9b00,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf420a3705340f330a3205310a23021f041904161415013002]⟩,⟨2,0x198c239c46f767271f11ad4,0x10210100100,[.raw 2 0x3df77df 23 0x13a020a420a3d0a3b05380531021f02190210040e0a13]⟩,⟨2,0x1c434738a699b00fea30c676,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0205380a370a320531021f0219041402101411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5197.length) := [(0xc7c70b7edf4a1f6cf0496d34,14,14),(0x1ae132a2fd5fc4bd58a8eee42,14,53),(0x1cd0acdc14d2e4b9d189d4268,14,63),(0x4863c0ec18c0b46fe379e6d8,15,63),(0xc07a6b64c5c3ab2725046690,16,16),(0xbfadc10d667de07116a5b38,16,43),(0xa3eff8f977ad4796f613a738,17,19),(0x5092eb146891f703ae481418,17,59),(0x26e94daf2e68e05b7b33a9a4,17,63),(0x43aa42c3a2f1fb56130addde,19,48),(0x1bea79fb00a9aaf6cfb7eef4,22,22),(0x24e3adf13c85708a69564758,22,25),(0xa070bcaadf9dc5e36baae654,24,25),(0x1d11de02652eb163562a8f74,24,42),(0x1db7900968e2a0a982655910,25,25),(0x12ecd229a6427a4566823d7c,25,40),(0x24e6c3410d1d9ff83ecd922,25,41),(0x8c5b7bec3b38ee112d0537c,25,43),(0xa328601c41c1c07080a3113a,25,47),(0x11318943bd8144a16cd572922,26,63),(0xe64df4cee40da78d1fa0b110,27,61),(0x5548f2ec19f1dcad7b040b9e,29,45),(0xf3a4d663ca720e88ed796c4e,30,47),(0x1858f643ac1e0f295ad15594a,30,58),(0x32a45e164a19d8ae9fb4a21e,31,54),(0x2c89bd32de064602a2da12462,31,61),(0x174a8015ac65bfa8723dc18ce,33,48),(0x3b1138dd1eed19410d7d1c4a,33,61),(0xb29fe1267fd8b3023baa918e,33,63),(0x4ff5568e3992421da1ca3432,36,38),(0x7d99bcc73d725c616cc43b8,36,43),(0x16d59781de9ce793cd71a2a9,38,50),(0x2df8841727db5695e935e31f,38,59),(0x1d8a3d0d11e770eb231fa639,38,61),(0x6819aa8f9054cd60b7923e8,38,62),(0x1563bde706bb099d250c31e9,38,66),(0x193b9de685945b05bb7af094,40,47),(0x217c1488a3ca39343bb10fde,40,49),(0x1187294150d5e20730b2b54a,40,54),(0x12b3e85484e97a1618382628,40,66),(0xc03b17c26c3c51c9ce7dc36,41,59),(0x89df7ae731ecd6612271af40,41,61),(0x3d34af7e68d4364b210b1e7f,41,66),(0x691f6200d8d7916c77c58c06,42,47),(0x161c847ea8d78aa7569dcd79,42,56),(0x6bd580a57f0fd95a91338581,42,60),(0x210af33902dec21f05309768,42,61),(0x1c0e75ee42ae3e93e6b7d931,42,63),(0x12e7fbf7e04c1d498937b909,42,66),(0x39d3f85b1cece38bd630f222,43,53),(0x31027ae9e00573db40133578,43,54),(0x412790ab86fd24abfaa1b41,43,55),(0x2997bf8c0eef0d8138c98296,43,59),(0xe877963dbe1b832d87aae33,43,61),(0x118b429453ceee42445f46ef,43,63),(0x314768b30f93196d9f8be856,43,66),(0x1b6d7523ee1711ae2dcc74000,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5197

namespace W113Vega13.C08.N5199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x42966f3222aeb8ec1d83c1ca,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x3a54174f1bb8cfe3bdb4ed46,0x110101010002,[.raw 2 0x35dddff 22 0x1370132012d060140013801370231012f012d02230e]⟩,⟨2,0x1b78dbada40326783c960600,0x12010000111,[.raw 2 0x3df7fd5 10 0x12f0201370131012c06]⟩,⟨2,0x6d1f4a76cdd220d0898f3d66,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x26a8ad743dbef1d88ff39098,0x110100011002,[.raw 2 0x35dfd7f 22 0x13b01370132060140013901370231012f012d02230e]⟩,⟨2,0x587dec06d97df4fe9c2e518e,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x4b79ef437e48bfa7ec315d4a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x740a47843d48854295a09bdc,0x100100111200,[.raw 2 0x37df57f 12 0x13002013f02370131012f08]⟩,⟨2,0x11e0b317c2e3a4628a0fc89c,0x100101111200,[.raw 2 0x37dd57f 14 0x13f013701300601370131012f06]⟩,⟨2,0x3bad67187e7444ddfd33a4c,0x1100100111200,[.raw 2 0x17df57f 14 0x1370131013006013f0137012f06]⟩,⟨2,0x3202960491c48f196e883560,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x2d7c83f5bea4ae7db2e91e60,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x222aaf7825afa28f71d34496,0x1110001010021,[.raw 2 0x15fddfd 10 0x13702013f0138013506]⟩,⟨2,0x1a746f93e79402ff3b2e285e,0x10210000111,[.raw 2 0x3df7fd5 12 0x12f02240401370131012c06]⟩,⟨2,0x2b2dca5097005a00c0ac66f8,0x10210101100,[.raw 2 0x3df775f 27 0x132020a4005390f3814370a350f311e2d021904140211020e1917]⟩,⟨2,0xdca96ccde0e53330ae41458,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13202053d053b0538053705351e23041908130411040e2315]⟩,⟨2,0x3fb30333c1595894e8d9b10,0x1010210101100,[.raw 2 0x1df775f 14 0x137013201310601380133012d06]⟩,⟨2,0xe565e47b7d6bb8ff9d28b50,0x1101001210011,[.raw 2 0x177ddf5 25 0x53d053b0538053705351e23041908130411040e2315013202]⟩,⟨2,0x49ec3e93f080cba7868a994a,0x110021001011,[.raw 2 0x35fdf75 33 0x14002323a01af39193601af35062b062a05260a1d0a1901a01814110a0e039019]⟩,⟨2,0x6772a27b3108cd9b0f4c708,0x101201010011,[.raw 2 0x377ddf5 14 0x1380133012d0601370132013106]⟩,⟨2,0x2e941bc4a60cab866396cc52,0x111020000011,[.raw 2 0x357fff5 15 0x13502194019391931012b0126190b]⟩,⟨2,0x6279940bd5771b90280360,0x1010110001112,[.raw 2 0x1dd7f57 16 0x1370131012f022402030a012d022304]⟩,⟨2,0x1b44d1b0558fccf7b9e6d94,0x1001010101112,[.raw 2 0x1f77757 22 0x140013801370231012f012d02230e01370132012d06]⟩,⟨2,0x53d294f081e9a7424372b412,0x110011001012,[.raw 2 0x35f5f77 29 0x14002283b283a233837373731142f1e2d012b1e23101502130a113c19]⟩,⟨2,0x2ce83029344b6992d53efa84,0x101201010001,[.raw 2 0x377ddfd 25 0x12d020f400f390a380a3605340f32021702150c1404103215]⟩,⟨2,0xd9ae1e7810eee37ef5746c8,0x101101010002,[.raw 2 0x375ddff 40 0x12d0202e34002d93801aa3601a03401af3201a031082b02b6234e16019015021208110c1005c11b]⟩,⟨2,0xe069d3faf3ba6612c3b7e0e,0x100101011012,[.raw 2 0x37ddd77 20 0x1400138012d06023701320231012f012d02230c]⟩,⟨2,0x1e94cf3a2d94b792031957dc,0x1010010101112,[.raw 2 0x1df7757 40 0x2e34002d93801aa3601a03401af3201a031082b02b6234e16019015021208110c1005c11b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5199.length) := [(0x5eaa93d49b6bfc66462d3044,14,14),(0xbb8d1d54a9e62a8d432788,14,20),(0x207abbebdf33c19ff7a55fc4,14,22),(0x1396a93874d410e1f7e16aa4,14,52),(0x3dd555032fa401f0c176a320,14,55),(0x1abb523453bcdeb9d8d9a0c0a,15,56),(0xf286bfbb0ad2134a155b7f90,15,64),(0x605eddd5c7b6700b6eb2d7e,16,43),(0x8cac19ee7bbf3d8bee882ec4,17,18),(0x1b51dea3b286191b354f4980,17,19),(0x6e11051e9c3b518ea5cba55c,17,25),(0x8273b6c64e840cbd52a8bf8,19,25),(0x88957ab04a9d85095ca72c38,19,57),(0x2ec1e872d495db2694c201b8,20,25),(0xb5c28f9b204afa0c88e97aa8,20,58),(0x53ca37b880714dcec080e53a,21,47),(0x8a15d35c123a0dbdd34662ba,21,58),(0x43af63a797bca4e8b080d3b6,22,64),(0x34bde5ceeea6930aa4f886c,23,35),(0x2587e26cdd6044ecc6fb17c4,23,53),(0xecde573897219731c8056dd8,23,58),(0x92dad3963b9493cf691c394,24,25),(0x6c2b5ee80b0ca5d1e392088c,25,25),(0x179736ad9fb4dd20959db078,25,28),(0x7fcfe8143e2c6555e183628,25,29),(0x955982f0efd4252c6a87342,25,43),(0x1080314be41376d96130e25f4,28,64),(0x1dc7e2bb7c5ac59f65fcca054,29,45),(0xd0799805df307229bf0dcab6,31,53),(0x277d325bad29c08d6d140478,31,55),(0xc9248cdda4aa2232e55de2ce,31,61),(0x3b7f246a3306806eab0a0b46,31,62),(0xd66c195e5bf3bcfe4012bdc0,32,57),(0x7c5f2c53166fbf26a41e9158,32,58),(0xd027a6e5d43ab763e7ada20,33,55),(0x10b196101ecd7fc0ff19308c4,33,64),(0x1dfe37ea37a292b7e6385b5a,34,43),(0x38ae123550fe9f040d28086,35,40),(0xb3c876c4c57b1ad53c1c85c,35,43),(0x14eb728d01a7f3ac1d3717dc,36,38),(0x1e8163e16e357d28b72593e3,38,49),(0x93fab4e19f72800d1e9f73a,38,56),(0x297af0f8f640ca47787572c8,38,58),(0x25d31a36aea001d2d928b644,38,59),(0x3719a82e423152e3dc9bafed,38,64),(0x1e3df0f364c439477d3175e,40,43),(0x1e343cccc804238a2fd2d48,40,55),(0xed44170a9b9cb5ae4300d,41,43),(0x7c9a940083415924d03d06d,41,56),(0x1e8b40cb59d34c9cfce58e0e,41,57),(0x3cded43374dea2f1ed49c84a,41,59),(0x6aeb76a8daca1e0bc09bdd4,41,63),(0x285210eb4b79d9555eb84acf,41,64),(0x3442d8b6869299497954337a,42,47),(0x426630fb079c48e10d03ab33,42,50),(0x3f0959188469fb4eac45d997,42,55),(0xd12ecc5b487c573fced820,42,56),(0x273106db2181d0a4c8770379,42,57),(0x378627e97d92aa3ed21665d,42,61),(0x8f1a44c53e4a1c3116a4fe,43,43),(0x10ee1ebe5c82bc670476b38e,43,48),(0x993c9238229bc80c3d9eae6,43,54),(0xa79b9b7345ad39585e5bed9,43,58)]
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
theorem conclusion : AffineWireTree.Solves t5199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5199

namespace W113Vega13.C08.N5201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x7fd41ca4cb6cf9692b8e264c,0x1002100111000,[.raw 2 0x1fdf57f 30 0x141020304193f37331930192f192e012b0c200a1e0c1b0c1a2a0e01a017]⟩,⟨2,0x67800ab00af9bfdbc05fc8c,0x2101111000,[.raw 2 0x3fdd57f 21 0x141013f013d0605400a350534021a020f060e140d]⟩,⟨2,0xe7c36f39f69724e4d45a09fe,0x1001200110000,[.raw 2 0x1f7f5ff 29 0x14102012a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17]⟩,⟨2,0x4a2e9ea0d7a33afcaa2e9270,0x1001100210000,[.raw 2 0x1f5fdff 29 0x14102193d062b012802ac230a20321f641e141a1e161e12320e02ac17]⟩,⟨2,0xcb549014e99e0f0cb87f9ce,0x102100111000,[.raw 2 0x37df57f 19 0x14101350130012c0203020b012f020c020606]⟩,⟨2,0xd5b727d95ed2e67e440e4de,0x1001010110002,[.raw 2 0x1f775ff 45 0x5d5414b3f05d536058a350cd9314e2b052a0d280a260da423048819500e17b819013f013e013d01340206020b]⟩,⟨2,0x6b2eba4823d8faf2bdf77756,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x5e440b8c89d6c377a4e2eee,0x1002100110100,[.raw 2 0x1fdf5df 8 0x140020133020304]⟩,⟨2,0x385d88ee09ddf8423cf649f4,0x1101121000,[.raw 2 0x3f5d77f 33 0x141013f013d06143c143814370f361430142f022b081a0a100a0f120e0a0d5519]⟩,⟨2,0x591cbe8201cce585dc612566,0x1001020110001,[.raw 2 0x1f7f5fd 38 0x5d5414b3f05d536058a350cd9314e2b052a0d280a260da423048819500e17b819013c020304]⟩,⟨2,0x4957ea23ae5b4e53316f8818,0x1001010210001,[.raw 2 0x1f77dfd 46 0x5d5414b3f05d536058a350cd9314e2b052a0d280a260da423048819500e17b8190141013f013d013c013402230c]⟩,⟨2,0x506c5641969520c3b829a8c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13f0138013606013302]⟩,⟨2,0x39f5c76903d8de0e4107244c,0x1110010020111,[.raw 2 0x15f7fd5 33 0x143c143814370f361430142f022b081a0a100a0f120e0a0d55190141013f013d06]⟩,⟨2,0x372101797117e75dfb393982,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x47ee7e3b969615b545a8f566,0x101201011011,[.raw 2 0x377dd75 27 0xa41053f0a3d0a3b0a380533052c041f0219040e0f15013a020c04]⟩,⟨2,0x45cd88ce564bac550b8ea756,0x20110101100,[.raw 2 0x3fd775f 21 0x132020541053d0537021d02160211020e020d0f11]⟩,⟨2,0x162ee0b969e30b0897f41ace,0x110200000111,[.raw 2 0x35fffd5 24 0x13e022341053f1e3c053601260c190a170a060182033c13]⟩,⟨2,0x84ad9fec32263b3d854fab9a,0x110101001112,[.raw 2 0x35ddf57 45 0x13f013e013d01340206020b05d5414b3f05d536058a350cd9314e2b052a0d280a260da423048819500e17b819]⟩,⟨2,0x15aeb544a56f1ebdfa7606ac,0x121010000011,[.raw 2 0x3777ff5 14 0x135020140013d0132020c02060a]⟩,⟨2,0xa9336047a153af3d717d15e0,0x100200111100,[.raw 2 0x37ff55f 25 0x130021941053f0a3d0a3305320a2f081f0219320c0a060f15]⟩,⟨2,0x257f72a534aa7bcc6fc13cea,0x120101110000,[.raw 2 0x37dd5ff 14 0x13a0137012c06012f020c020306]⟩,⟨2,0x1649ee5852a787ec24a329fe,0x120101111000,[.raw 2 0x37dd57f 25 0xf41053f143d0536053205250420041e02121913012f020c04]⟩,⟨2,0x2a15ca7d9eafbcf9c3a43b34,0x110100020001,[.raw 2 0x35dfffd 36 0x141013e013d01360132012d020d0541053f0a3d053c05380a2302190418040e0a030a15]⟩,⟨2,0x33cc5a6632c8e497c4fc583a,0x112010000011,[.raw 2 0x35f7ff5 12 0x135020140013f013d020c08]⟩,⟨2,0x4798672e42385717d4af2b10,0x112011000011,[.raw 2 0x35f5ff5 8 0x133020140020304]⟩,⟨2,0x5aa33b4ceabd2f24c5d48eaa,0x120101010001,[.raw 2 0x37dddfd 20 0x1370132012d060141013c012f0223020c04030c]⟩,⟨2,0x2424b4ab0e11ae7a773ff404,0x1121001010011,[.raw 2 0x177ddf5 21 0x541053d0537021d02160211020e020d0f11013202]⟩,⟨2,0x1a6c8527e3768d28c451f45c,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f0138013606012e02]⟩,⟨2,0x2ef5159c8348ae230ed7d738,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x266bd5338d9ad4c4a0ef91d6,0x101201011001,[.raw 2 0x377dd7d 36 0x13f013d013b012d020c020b0541143a053905380a37052f1424041906140610040e2817]⟩,⟨2,0x18516ac877c5998168c3ae12,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x4387654c483d43af508a3be0,0x1011011200011,[.raw 2 0x1d75ff5 27 0x1e410f3f193d28330a3228241423041906160a15460c3217013002]⟩,⟨2,0xb00b1cc80902feb322f4d14,0x101000111002,[.raw 2 0x377f57f 14 0x13b022304012f0224020c020608]⟩,⟨2,0xc73ab759034beb75ad120f0,0x1101000111002,[.raw 2 0x177f57f 14 0x13b0223020c06012f0224020606]⟩,⟨2,0x29dfb8242af0fc9127590266,0x1101001110002,[.raw 2 0x177d5ff 14 0x12d0223020c06012f0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5201.length) := [(0xa0165f61a4aedb25672e0288,13,14),(0xc6fdac45795285385606428,13,43),(0xfc4d5b7c8e9da040e2a98e9c,14,14),(0xb3c5f3100d9a77174f4ab2b4,14,53),(0x1081211679340126fc21d1bd0,16,16),(0x3ebc2500b3c70ab38ae3cdc4,16,31),(0x1e5b61f84c692fe0d34a0ffc,16,43),(0xb7a4757840d1447d5e00a6a0,17,19),(0xc90f9b0281a826339b4591c,18,43),(0x45e0c0acc888c602a5d5130,19,25),(0x18db3959af9ff870914c88a,19,43),(0x536d841ce04115d3ecb2452c,22,22),(0x7d39a173e2d3e8d0914f68e8,22,25),(0x1159b1f668e1e032497afa80,22,26),(0x11532a550ab7b4c4fadfe6b3c,23,65),(0xb48862be3a1df72dd00b3dc0,24,25),(0x6724c3fa0e242ad71802f76,24,40),(0x42aad2e0ce401f2ad365a1e,24,42),(0x2ec9b7d0d053559210718da,25,40),(0xfec3118b83d391707ef81a6,25,41),(0x28af2975be95a1cc8b05e9a6,25,42),(0x9d723ebe2ce3da39b912bd4,25,43),(0x6cc968a0068b7745e04d2c90,26,55),(0xccb88bdd42d6071756222d5c,27,61),(0x101df4cb5a46220cc2699b1b6,30,58),(0xc4b97818db9bcadb74575930,31,31),(0x15ad1897d4fb08592d0ea1588,31,32),(0x9cab97fb87efe39c5b35d782,31,54),(0x85f99a9dd16cd73406fa99d6,35,38),(0x91533a65fcfdb1f3a06f1330,36,38),(0x72a6c9b33bb93a3bf2e5eef,38,50),(0x29f16187200c89d263f8346,38,53),(0x6c638f98137ea1ed4a08256,38,59),(0x1d63487ed70b1c5c7211257d,38,61),(0x5c6bd2270dbe86b74a8e16f4,38,65),(0x1f44bcd4046d9245c8600647,40,47),(0x2afcaa94dcbc7bcf2017cf85,40,54),(0xa1f81bc4cb3fb48c0f1375b,40,60),(0xa5055dbaebf80ffdaa72efc,40,63),(0x31c0ebf3e476e3cb9702cc3,40,65),(0x15f0f87ecc8caf12f834c50,41,43),(0xfbadcd69d2bb6d3a4dae82b,41,47),(0x14d1b9b8cc80bc2d06b16481,41,56),(0xcbb8a0138fa0b2d5d85cf525,41,61),(0x37eb2ff88d71d72fd516f40a,41,63),(0x2a8a6f0d74330b037108ae19,41,65),(0x3d40c9ed9a9571db21f608fa,42,47),(0x13230c76531eac44ca7bc934,42,54),(0x15999b40cb5b08de6703c6f9,42,58),(0x590981156d25057422431ed6,42,60),(0x38dc976d11d9a4f7c06c512b,42,61),(0x6847f97c6b15bfb9fca4ae9e,42,65),(0x12963843fdba5d5393e435a,43,43),(0x1a66b9dfb2404727425ddef6,43,53),(0xdbcfcd983c2ac57d4af86aa,43,55),(0x1cf966548ced5224c24f243a,43,61),(0x146dc741dad9f603daddeabfe,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5201

namespace W113Vega13.C08.N5202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd7ae807fe7ce07c351292,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0xa5caabddb8f7bd5e5406e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x185ba56d5b1bd8bb5b2026,0x20110101100,[.raw 2 0x3fd775f 8 0x132020137020904]⟩,⟨2,0xe0221b3e25cf610611876,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13202053d053b0538053705351e23041908130411040e2315]⟩,⟨2,0xb797899f91d015884500a,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x13e1aa5e95c9b2be7562b6,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x688c3aff041a8a6f2a8b4,0x1101001210011,[.raw 2 0x177ddf5 25 0x53d053b0538053705351e23041908130411040e2315013202]⟩,⟨2,0x33979f4b74eda74cfe145c,0x110011001211,[.raw 2 0x35f5f75 6 0x14102014002]⟩,⟨2,0x46841286f656610ee86e0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x140020304013302]⟩,⟨2,0x77364ab6c623edbf566b6,0x112011000011,[.raw 2 0x35f5ff5 8 0x133020140020304]⟩,⟨2,0x132ece914d1e0d80a03814,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x108036d1263ca22c0e120,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xe0ff82880aca7b0cacea4,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020904013202]⟩,⟨2,0x111771cca6eeafc9d9d694,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xbdd9d7204236b9c93fb0c,0x210111000110,[.raw 2 0x3dd5fd7 10 0x13c02013b0223020c06]⟩,⟨2,0x112944298618970606461c,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053805370a32021f0219041402100a0c1411]⟩,⟨2,0x1f79c5c91e6bade797c78a,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5202.length) := [(0x57f4d0a46aafe550e8a16,3,38),(0x24ab006a081dd824caa9ae,3,43),(0x4492bd54093d818ac60954,14,47),(0x60140ec64c1bb79b626106,14,55),(0x12f2f25b5dcd2c31f95d68,14,62),(0x585acc0301e70fa50cc018,16,56),(0x67e001ded8b5b0a7445bc,17,25),(0x31d96bc1446842e4ef0414,17,59),(0x2777c9b5928a9c5e9c330e,17,61),(0xe504f64aefd91f4198cc,18,43),(0x1bc780cbb453f007d7b746,18,45),(0x40e87a142a340b065e539a,20,53),(0xab5f3a16bc7878e126c24,21,36),(0x103762266670c2a825c602,21,62),(0x2a31eacf4a72e089b5bcc8,22,49),(0x3e3971ce63499179844db4,22,58),(0x1edbf76954b8b2bef8d048,23,53),(0xbfbe15b471ae14bf42040,23,58),(0x4a050db296d8e504e3e096,24,56),(0x1f860a29b4dbac73bcdc,25,28),(0x16ea5a6ce5e84a644fd190,25,29),(0x82b699fe458dcde0e804,25,32),(0x4896ec90d67b395c22964,25,43),(0x1fcfbe15fb81e88db17b12,25,56),(0x1cc346109018f0b66b5798,25,57),(0x8672dab74d0eb254cdae4,25,64),(0x13f532afafbc78cb3f69de,29,45),(0x9c667c13c4f05c1668fc8,29,59),(0x36006f40bab0af8474f83a,30,61),(0x4da4959664cb0a4acb4880,31,35),(0x213fa0356e2b00423c2dca,31,45),(0x220b6a00f71bbe647fe838,31,55),(0x9c4ca6e609717ad1776e,31,58),(0x71300c55091e81171847ba,31,61),(0xb880099b17f7ffadb12cc8,32,36),(0x2b37def585f9182db87b98,32,59),(0xa7340d42d2fa1155b68a,32,63),(0x1898b2119961d5946d3020,35,43),(0x6688286251ff0a7e5179be,35,63),(0xb6c30669b82be0360a10,36,40),(0x122c5ef4ec43b2347963d0,36,42),(0x1dfe96cd1fdc87f1a16d3a,36,43),(0x469e5d947c39faa5b2b,38,49),(0x482260426729e7cba752f,38,56),(0x506438d6507ffbd0920e5,38,59),(0x447cf600d224b6272c171,40,49),(0x1115275564564abd92175a,40,61),(0x295a328d1f3638c1a2d35,40,63),(0x100ca10df5586761946,41,61),(0x7e1aae64b877e1909da1c,42,55),(0xb16967907b00181cc702e,42,61),(0xaa913500d99f05ff344c,42,62),(0xc5322613e7ee5e55a7b5d,42,63),(0x1416b47d6c161870b8a48,43,50),(0x79240cf7a82f84e46d57,43,51),(0x119d36f62e12fc860ed847,43,53),(0x4c2e2178b19a5d17807d1,43,54),(0x411c7994ffd0e1c7d9dda,43,55),(0x6f0353bc39cfa36cad7a2,43,61),(0x10cf0126bbf0cc7cf2ced7a,44,56),(0x8eae71e65fd22ad3bfeef9,45,45),(0x3d0fb760d0b0d26fcf6d63,45,61),(0x37e037330ca888330d6702,48,56),(0x10fb3b247e5138b70244b1,48,61),(0x9576ebed6405838ccfe121,49,54),(0x1365a2fc211a6051a4afce,50,50),(0x41e603db94cc5f10437ce,50,54),(0xc680572f4c6307f16c7057,50,58),(0x54ef73f564c17a4d7f2e1b,51,63),(0x39b125c79f78026feaf4f0,52,55),(0x2198b4d2253028f28d8e64,52,62),(0x2d575bc632b707312f1ae8,53,63),(0x2f2772c57483fc27d77e68,56,64),(0x54308b3dc666552784bbf0,58,63),(0x3986d7b1f93029f861a941,62,62)]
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
theorem conclusion : AffineWireTree.Solves t5202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5202

namespace W113Vega13.C08.N5203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x17771995d0eefbf238,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x7c005d5b835b99848,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201370131012f06]⟩,⟨2,0x915c49cdf92846258,0x1100101111002,[.raw 2 0x17dd57f 14 0x13e0134012d022402230a012f02]⟩,⟨2,0x1230db87ec8c5bbfbc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x98f2797da30744ec,0x1101001210011,[.raw 2 0x177ddf5 25 0x53d053b0538053705351e23041908130411040e2315013202]⟩,⟨2,0x263a71ce6cfda5570,0x1101201010011,[.raw 2 0x177ddf5 14 0x13b01390137013301310a013202]⟩,⟨2,0x8b5f05b8ea9f929d4,0x1101201011011,[.raw 2 0x177dd75 14 0x13e013b0139013401330a013a02]⟩,⟨2,0xa428535c6c5f585a0,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0205380a370a320531021f0219041402101411]⟩,⟨2,0x328325f9c492f013a,0x1201000111001,[.raw 2 0x1f7f57d 12 0x13b01370131022308013c02]⟩,⟨2,0x48f2eb64e777e8f4c,0x20110101100,[.raw 2 0x3fd775f 21 0x13202053e143705350531052f041d021604111411]⟩,⟨2,0x84a7c61d86e323fc8,0x10210101100,[.raw 2 0x3df775f 14 0x13202013b01390137013301310a]⟩,⟨2,0x438d390965d147130,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13202053d053b0538053705351e23041908130411040e2315]⟩,⟨2,0xe61b916daf4faaa08,0x110101020001,[.raw 2 0x35ddffd 37 0x1370132012d0601ff3e193c02b13801a5355a30732f192e03260a1e321a0a112e0e02e319]⟩,⟨2,0xa7a78383804b4a314,0x1121001010011,[.raw 2 0x177ddf5 21 0x53e143705350531052f041d021604111411013202]⟩,⟨2,0xbda7e419210495e8a,0x1001020111001,[.raw 2 0x1f7f57d 31 0x1e3e143b0a3605350a340a320f31012b14230819061602120210371b013c02]⟩,⟨2,0x9fd54d784b60ae094,0x211011000011,[.raw 2 0x3d75ff5 10 0x1330201370131013006]⟩,⟨2,0xd8f11c79d5dc6805c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x9cdb739b802f7c23c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x12394a742cf928b4b0,0x110120000111,[.raw 2 0x35dffd5 39 0x6b93c02c53b4b3a4b3802ac350196340196314b3002c52f342b1b2a6e1f02a2100ca71b013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5203.length) := [(0xb07e3ea6ffd007ad4,12,43),(0x6cea044a4e52a1c30,14,14),(0x1eff9de9f12d3902c8,14,60),(0x6d4dc26d9b02d1d9f8,16,36),(0x305e24ff792e94d978,16,56),(0x67d465fe476d87cce2,16,59),(0x46124b6bb856897006,16,62),(0xc41fcee81d91c37e0,17,56),(0x33cab94b6492d455b8,18,36),(0x336b8e9de5d9ded23c,18,45),(0x35f996955ff9fdd34c,18,47),(0x444d15bfd2423013dc,18,56),(0x104b8aede6e53bb096,18,59),(0x22090182bfe61230d6,18,62),(0x1912e4405f551dbff0,19,56),(0x10bdfee30da23e7b90,20,55),(0x1973801e869da37650,22,55),(0xb3fdd663dacffb7d4,22,56),(0xc6fb46087ea7c53a,22,62),(0xc6919bc35efc198e0,25,29),(0x10fbdc6fe1c54db480,25,56),(0x4f7d880be01d5d8d2,25,59),(0x1f7e2fd4c735db8852,25,62),(0xc7fb883f9dcca389a,26,62),(0x212e0474a5d681a8c8,28,62),(0x62084bf3496f9eac20,29,45),(0x4ef99ba0c6b255c0,30,59),(0x100a026e97f517e284,30,60),(0x37081962b935c4b860,30,61),(0x156c6bf8a6150bb4ee,30,62),(0xbb2858ae2d7543034,31,48),(0x40fd676c44b732eb60,31,53),(0xc20d61a2917ff999a,31,60),(0xd35705180dc56ee5b8,32,36),(0x13d812b9f3413a8468,32,59),(0x97a879107144345d8,35,43),(0xdb0d5601b65eaf6ba8,35,56),(0x172815b9a5898045fc,35,59),(0x58da223615e7b0f1c0,35,60),(0xbdfc540b3bfa6c48,36,40),(0x15076ae54ad97c7294,36,44),(0xf7b0aa5dadc6d2c088,36,48),(0x41b8085fc6e3c42b8,38,61),(0x1b7404c76357216c5,40,59),(0x30a630d7c5dc4514e,40,61),(0x1256f4108b7457372,40,62),(0x2851a511ddb2cad72,41,61),(0x2bc4b1d27fd3dfaa,43,52),(0x8a72d206ed162ba1e,43,53),(0xa237e9e57eec21828,43,55),(0x4e646bbf2d86f622,43,58),(0x6b61f56dbda7312a3,43,59),(0xcf1c10f5533515a7a,43,62),(0x9622950a27dd377f0,44,61),(0x4d565ce9b22eb1dc6,45,61),(0x340ea1455c61201ad4,47,52),(0x38c742db02bad4393a,48,48),(0x261d96a586b99de16b,48,59),(0x37b438c0fbd2c3fe70,48,61),(0x11cdd394d4057f66f3,48,62),(0x12b7b9dce5cf9be496,49,57),(0x5659bff63de24a69d4,50,55),(0x862a1f0474e5d52572,50,58),(0x1c099e07687df1a4cc,51,57),(0xe64eb0bbbdfa5d0c82,52,55),(0x51ee4032a50f3cb57e,52,60),(0x2cfce74a61b36f4486,53,60),(0x2553eaef8edd47a30,55,58),(0x19739f8db646d61ebd,55,59),(0x125c2d1cd88e336660,56,56),(0x79186ca377345639aa,58,58),(0x3b4fc07af20762892c,58,61),(0x19368de21303c000af,59,61)]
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
theorem conclusion : AffineWireTree.Solves t5203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5203

namespace W113Vega13.C08.N5205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1e20fe14b1e64e37cf674,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x1bafa91e39b025f0cee4,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13e013701310130012f0a012c02]⟩,⟨2,0x37dc49945cdefd8b97070,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x240f8feed0469cf445524,0x1121001011011,[.raw 2 0x177dd75 12 0x1370131012e020308013a02]⟩,⟨2,0x369e38fa45260bdc404ec,0x210010000111,[.raw 2 0x3df7fd5 14 0x13e0130012f0601370131012c06]⟩,⟨2,0x9ea564aff26d5e7a03e8,0x210010001111,[.raw 2 0x3df7f55 16 0x13e0130012f020308013d0137012c06]⟩,⟨2,0x922715ca6240e48869c4,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x1c74b5985225fe293c89c,0x1101001210011,[.raw 2 0x177ddf5 23 0x53b0538053705331423021904130211020e1413013202]⟩,⟨2,0xbcef6e1c9e39efd345c4,0x1001010100112,[.raw 2 0x1f777d7 22 0x13e013b01390131012f02230c01370132012d020308]⟩,⟨2,0x20c08245b59402ebaa72c,0x1001010101112,[.raw 2 0x1f77757 22 0x13e013b01390131012f022302030e01370132012d06]⟩,⟨2,0x49abdc446e0989d75a5e8,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x25d06d860851deb635e34,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x1070592f1bdc8dcfab6b8,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x1047314584f516757ebac,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401370131012f06]⟩,⟨2,0x197ff89e4c8c501d3d10,0x1101000210011,[.raw 2 0x177fdf5 27 0xf3d143b1438143714353223021904130211020e23150132020604]⟩,⟨2,0x2a4a4dbbbf2ba3780314,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x1156f979919f7eada9730,0x1010210100100,[.raw 2 0x1df77df 16 0x13a0137013106013b01390133020308]⟩,⟨2,0xff5e76cc2caa3013b14c,0x1110021000011,[.raw 2 0x15fdff5 30 0x13e0204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0xdda2ef40fbc2aa086d20,0x1110021001011,[.raw 2 0x15fdf75 32 0x13e0203040f3d1e3c413a73305f2f1e2d0f2c0226141d021b2e192e1801c319]⟩,⟨2,0x33111ba7203879f56a08,0x101201010001,[.raw 2 0x377ddfd 29 0x12d020f3e05390f3805370f320527021f021702160a140210020f3219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5205.length) := [(0x3d4bd1df44bfee5f82474,3,38),(0x3affbbc2ef3b59dd26ac8,3,41),(0x16c1adfb22e0382b3ad44,3,43),(0x31c572dd2b368427c3ee8,13,47),(0x65e55c2a4184d24802708,13,62),(0x8a9e89ba326dd128b5494,14,62),(0x591726d8d75f04da13102,15,56),(0x1a53d745d731bb737253e,16,56),(0x10ea9bf7a5e24cbc44280,17,25),(0x10523aa744d65e3c1c350,18,25),(0xcc5730f79f018e6c9ebc8,18,56),(0x6c6e900f0bc42a9d9774,20,45),(0x11d2882ff8b1883b1cbf88,20,47),(0x374c71124470f4cc9830,20,57),(0x8925aee5a3e17d6e6f04,20,61),(0x4ff0c705d2c50be5a76ac,20,62),(0x588a7f002b0cbacae424,21,58),(0x3043973f55202e09dd80,23,25),(0x7cbd27455a66e8b14b58,23,47),(0x15dbf11a8285bbb55b27c,23,56),(0x129592f633c7edef0c328,24,25),(0x33eb6785e8a4a13f2f308,24,47),(0xcd349eaa80cb7d71edb8,25,27),(0x1c9a96b44c2b34ae46d28,25,28),(0x16296a5b8e81014339cc0,25,29),(0x58d46436302bc8fdcbf8,25,38),(0x45eb1ef989514ae88084,25,41),(0x2b7b6bed6c1bad9cf844,25,42),(0x937eb1500d6f2fd7a05a,25,43),(0x70e5637c8f743dc1e9000,26,56),(0x114bf70a25bbaaef5670,26,62),(0x66f90f49c7707cd07397c,27,62),(0x22737e5d2977b990d6f68,29,29),(0xc0809a970f16f2cb5a6e8,29,45),(0x8cf436c85dac0f015948,29,57),(0x80f625e375eb823f861c,29,62),(0xbfcb309fedc3666ed638,30,30),(0x4e2447b81fb8438bc6048,30,60),(0x1f476c118a43146bbad0c,31,47),(0xaaee3465b43ecd8ec1b4c,31,53),(0x1fa3c9f50ef63598c3d70,31,60),(0x1dba66f7b7167ade8287c,32,44),(0x6f773dc23b7070a82f3b8,32,50),(0x7723ad381bbdf80b0cf50,33,62),(0x344bef241f159ee64c34,35,43),(0x942981168333b3ae1aae,38,47),(0x27f8b3c229e247193cd4,38,50),(0x6e21b823819a313ac6e1,38,56),(0xaf25c707cc12749d2776,38,59),(0x17c9c3b89e3bd35c3b6c0,38,62),(0xaa520745a903f1c0979c,40,50),(0x1bc789cabce3b53bf212,40,56),(0x632a5b455203d2f35e2a,40,58),(0x1469b3316b67bce0d6aba,40,59),(0x49d194b5920ee70ec0ac,41,56),(0x35718f809b746de3c392,42,56),(0x532142bb40b1f0d3a6a8,42,57),(0x211510d904c281ad2ba,42,58),(0xdc06a998881df16d2fe7,43,44),(0x18ab7de6e3a9ead1b733c,43,50),(0x12e78da62f2275728ac98,43,53),(0x4d71a658f06c18814c68,43,54),(0xfabad7c3926213f2d51,43,55),(0x2a6d6ab291f73afd9e6d,43,59),(0x274b170a2a1e37eaf2870,43,62),(0x43dab83bb253c4d0dc5d4,44,44),(0x1051031c85c123518187b0,45,46),(0x1119326ee8d0c9afd2e8,48,48),(0x4530c89ec3cb7c4751b96,52,56),(0xda7d9740d48e98259af1e,55,59),(0x1272a7fb30e0a77bbc0d16,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5205

namespace W113Vega13.C08.N5207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x31dc8,0x110011001211,[.raw 2 0x35f5f75 10 0x13f02013e013d013706]⟩,⟨2,20514,0x20110100100,[.raw 2 0x3fd77df 10 0x13a02012e020c020306]⟩,⟨2,95021,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,70107,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13202053b05380537052c142302190413040e1411]⟩,⟨2,40396,0x1101001210011,[.raw 2 0x177ddf5 21 0x53b05380537052c142302190413040e1411013202]⟩,⟨2,72848,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x18fc6,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,19935,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13e013d013706013f02]⟩,⟨2,38284,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,85166,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,50499,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x28322,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,36014,0x1201000111001,[.raw 2 0x1f7f57d 10 0x13b0223020c06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5207.length) := [(2926,0,0),(5710,0,1),(5881,0,2),(6047,0,3),(6144,0,4),(5859,0,5),(5765,0,6),(6032,0,7),(5927,0,8),(6336,0,9),(6076,0,10),(6119,0,11),(6430,0,12),(2282,1,1),(5515,1,2),(6063,1,3),(6296,1,4),(6187,1,5),(5257,1,6),(7066,1,7),(5609,1,8),(5576,1,9),(6218,1,10),(5529,1,11),(6952,1,12),(2806,2,2),(6034,2,3),(5939,2,4),(6384,2,5),(6112,2,6),(6453,2,7),(6058,2,8),(5423,2,9),(6265,2,10),(5804,2,11),(5739,2,12),(2979,3,3),(6020,3,4),(5923,3,5),(5957,3,6),(5947,3,7),(5956,3,8),(5951,3,9),(5947,3,10),(5975,3,11),(5939,3,12),(0x7aa6c,3,16),(0x8c9b9,3,22),(0x1fff8,3,34),(0x70af1,3,35),(59364,3,43),(0x2250b0,3,48),(0x28e07e,3,49),(0x6ffc2,3,50),(0xad3a6,3,53),(0xa4db6,3,54),(2843,4,4),(5777,4,5),(6214,4,6),(5370,4,7),(6427,4,8),(6646,4,9),(6194,4,10),(6117,4,11),(6398,4,12),(2707,5,5),(5468,5,6),(5743,5,7),(5950,5,8),(6725,5,9),(6023,5,10),(6042,5,11),(6925,5,12),(2507,6,6),(6305,6,7),(5587,6,8),(6370,6,9),(6097,6,10),(5856,6,11),(7390,6,12),(0x2301a,6,25),(0x1142c5,6,31),(0xa3a31,6,35),(0x49cf7a,6,36),(0x12daea,6,53),(0x27ca3,6,59),(2599,7,7),(6463,7,8),(6552,7,9),(6052,7,10),(6189,7,11),(5756,7,12),(2771,8,8),(5717,8,9),(5737,8,10),(5948,8,11),(6007,8,12),(2483,9,9),(5606,9,10),(5651,9,11),(5014,9,12),(2862,10,10),(6141,10,11),(5368,10,12),(2914,11,11),(6055,11,12),(1841,12,12),(0x10ec1f,12,47),(0x36798,24,56),(71692,25,25),(0x46718,25,35),(0x37eeb,25,44),(31773,25,45),(0x19d83,25,50),(0xa8320,25,55),(0x35340,25,59),(88708,25,62),(40522,29,59),(0x5cd72,31,45),(0xe8535,31,55),(41480,32,59),(0x45cd4a,35,36),(90844,35,43),(0x12050c,35,47),(0x13b1e3,35,55),(0x11878d,35,60),(0x1a62ed,36,36),(2152,36,43),(0x368f31,36,47),(0x46bab,36,52),(0x1b4f5f,36,55),(0xa863f,36,58),(0x1a6d6a,36,59),(28,40,43),(2880,43,44),(30434,43,49),(36488,43,53),(7674,43,54),(23408,43,59),(0x147104,44,56),(0x13e1ab,44,59),(0x54d23,47,52),(0x17334b,47,53),(0x37fbf,47,61),(0x75827,47,63),(64129,48,56),(0x1c9487,49,53),(0x11ce72,50,50),(0x2751a,50,59),(0x3f936,52,53),(0xf0c0b,52,55),(0x57559,53,57),(0x360e1,53,62),(0xbbd50,54,56),(0x701ae,54,59),(0x175fb9,55,59),(23912,55,61),(0xccd6c,56,56),(3950,56,59),(0xd08c0,56,60),(0x18d456,56,61),(0x903cb,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(313,![8,-23,-13,0,-16,-8,-14,-2,17,11,23,-15,40]),(42,![6,18,40,0,-11,-29,-6,-17,-6,11,-9,15,19]),(835,![4,-4,2,0,0,-2,1,1,-3,-4,3,1,-2]),(497,![10,40,2,0,-18,10,35,-28,22,1,0,5,-39]),(787,![16,-21,-18,0,19,22,14,20,-7,-40,-8,-10,-30]),(70,![2,-13,40,0,-8,-32,-5,-3,-7,-31,20,31,-19]),(28,![5,9,3,0,40,-8,40,-30,-38,-5,-19,21,28])]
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
theorem conclusion : AffineWireTree.Solves t5207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5207

namespace W113Vega13.C08.N5208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3b9e055689b39a91b5bf050,0x1001100210000,[.raw 2 0x1f5fdff 27 0x13f02032b01dc230a202c1f321e0a1a14161412140e0a0d01b915]⟩,⟨2,0x334f789e2d36bc5dc62d504,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13f0203040533192f192c012b02200a1e021b021a160e3c13]⟩,⟨2,0x5b511555330470357ba8bf0,0x1001200110000,[.raw 2 0x1f7f5ff 20 0x13f02022901260a214c1f0a1a0a160a1101a50f]⟩,⟨2,0x1acd52e23d007f128c4c392,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x7adbaa5e343de9839bef888,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x53bf35d6d62c4d8eaeee686,0x1002100110100,[.raw 2 0x1fdf5df 32 0x2c53f01963d01af3801af2f072b012a01263c2046113c0e03f4150133020304]⟩,⟨2,0x11ad6b3fbf04dbf438ac036,0x112011000111,[.raw 2 0x35f5fd5 25 0x533192f192c012b02200a1e021b021a160e3c13013f020304]⟩,⟨2,0x31538bc0c613e19e636cc1c,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013f020304]⟩,⟨2,0x304eaaeb8c7c104d9bbc0fe,0x110210000111,[.raw 2 0x35f7fd5 44 0x1963d08e53c04bf3b4b3a4b3802ac350196344b3004bf2f4a2b272a01be1f03ea1012951b013f0206020306]⟩,⟨2,0x4611f948cc2566e13ecee84,0x1121001010011,[.raw 2 0x177ddf5 27 0xa3f053b1e37192e0217021604140411060e020d0a033217013202]⟩,⟨2,0x3dacea866a13d5bc1f14e08,0x100200111100,[.raw 2 0x37ff55f 25 0x13002193f05370a3305320a2f081f02191e0c140614030f15]⟩,⟨2,0x12236180e46ffd9dbe29de,0x121010001011,[.raw 2 0x3777f75 40 0x13502030402c53f01af3903c237193404d83201962f072b02260a200a156e113c0e058a0603f41b]⟩,⟨2,0x309130c156498a784b0df06,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013e020c04]⟩,⟨2,0x1a7ad9c94fc95dde9ca20b0,0x1001200110001,[.raw 2 0x1f7f5fd 21 0x413f022b012a081f081602140a12460f013c020304]⟩,⟨2,0x3bfa4450e325bfd71e9af72,0x1201000110001,[.raw 2 0x1f7f5fd 14 0x13d013b0137022308013c020304]⟩,⟨2,0x49d6c3b8e075dd16d675d56,0x1001020110001,[.raw 2 0x1f7f5fd 34 0x7d3f323d7d367d350293310f2b0428012602de2364190a18140e04d819013c020304]⟩,⟨2,0x1a49f57deb32b11fde59ac,0x1001010120001,[.raw 2 0x1f777fd 38 0x7d3f323d7d367d350293310f2b0428012602de2364190a18140e04d819013e013c0137020308]⟩,⟨2,0x62dd7150119f0314658c256,0x20110101100,[.raw 2 0x3fd775f 27 0x132020a3f053b1e37192e0217021604140411060e020d0a033217]⟩,⟨2,0x27b1d1b048d1b55bd6f87c,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13a02053b053805370a340f2c14230619040e14031413]⟩,⟨2,0x2108561fc63ba6197084bea,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x10f67f437d79757235c6204,0x1001210100110,[.raw 2 0x1f777d7 16 0x139013501310601370132012d020308]⟩,⟨2,0x1cbcfe8f718a570a4f586ce,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x9da9f54f45abe7e536f448,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x17a2042f66ade65881aef58,0x1101000210001,[.raw 2 0x177fdfd 14 0x13d013b01370223080127020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5208.length) := [(0x68ba975d159ec83b6e0e428,3,38),(0x30faccbc4486aea401d7ff4,3,40),(0x4da3556556fddc32884759e,3,41),(0x2091e3c1e7c747935622730,6,40),(0x1c7f075b517080954aee118,13,13),(0xb34ed7c4f4bb46d149ae64,13,14),(0x99c8727bb7e188d9a53cfe,13,43),(0x10dfaa46c11f5dbd441fbe7e,13,53),(0xd1ad784479f3af736ea89cc,13,55),(0xb7950201251b023a2be6df0,14,14),(0x4711375ca8ff6117220b7a0,14,55),(0x172134887fbbedb2a19c258,16,16),(0x15d40cf9aed399b96667e86,16,43),(0x46cd3312e7c021e43e9cb44,16,56),(0x4c1a35ed6723d00a727b00,17,17),(0xee281e4ce514d5c916df44,17,55),(0x13ac835e0508ec457dd75178,17,63),(0x5c3604a474ead22a50a9b86,18,55),(0x34c0fd63d35bb27cd40e414,19,32),(0xa70853b5d7195e2db3498c,19,43),(0x7e250cd0c611804ece6962c,19,63),(0x5e8810bd9ab7996206bbd60,20,25),(0x84acb041925c70022c0e82,20,50),(0x4d762fddaa56d98fd5274dc,22,26),(0x39d369e07d76670f40eb562,22,56),(0x34d17111b3541c129fb4394,24,25),(0x1a8bdcf26c455eb5f8c132,24,43),(0x1822d3d64d9fdefe61c1c58,25,25),(0x20cd74c3fcf789d923bdcbc,25,26),(0x2cf2f5e6f111f2cfa9353ac,25,28),(0x3ea981df4e6a45b92c6c7dc,25,29),(0x3862594a31475f275f1d3c,25,38),(0x8a3b3e40aa475abb61d04,25,40),(0x6b87afaa5f153b2e5fb92,25,43),(0x7521903fd49d37b6a790c4,26,26),(0x9c6cd11ff4d719675947e,26,43),(0x20e078cc5ea9e3de6a07668,26,55),(0x56096eef22f829cd19f7d30,26,56),(0x3c0927ddd6c2ed2defe4856,28,57),(0x28e57905227daf84a48280c,29,29),(0x925f6e81aa5c77748697850,30,30),(0x3f8078b732f6dfae6797144,30,31),(0x11d6db10a9264f9fa4eb8c64,31,32),(0x8e14d6acff0766e2d0374dc,31,53),(0xfe4659f30bddbbdeb59a13e,31,54),(0x891009b483d764b5f97e3d0,35,38),(0x16777e45f51f3defb70f366,35,41),(0xab011d0bb7113ed252b4a4,35,42),(0x2835dc9c79696d979e06b0,36,38),(0x3c245fdba1f96a86de78d,38,54),(0x230b928a04c3bf5ecb0423e,38,55),(0x61bcff69b0aa7b993961e5,38,59),(0x570f4d3644162d238ef3f20,38,63),(0x1543aa522201ba966cbae5,40,43),(0x21488c9255947586408f904,40,47),(0x555ae7dd8f64be56901f4f,40,60),(0x4e2f89148577ebc544e5c5,40,63),(0x126b3c271aec0cdacca571,41,43),(0x16fbab425ba23e4102b48f,41,47),(0x13e95dcc7e0a29fb3cdbbd0,42,47),(0x7770346d45caef8022bac8,42,48),(0x27d18b404d641e0a017986b,42,56),(0x13a74d558af3f95443cbf3f,42,60),(0x82ca23080ea641937e114b,42,63),(0xc52897f4ce3895c3e3a02,43,43),(0x1347551f2fcfce1a1dbef90,43,44),(0x27cf6e6217f961736c64e0,43,56),(0x27b3155884c7a663e89341e4,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5208

namespace W113Vega13.C08.N5210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4c60c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,18250,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,24660,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,51422,0x1101000210011,[.raw 2 0x177fdf5 27 0xf3a0f38053719350a300219021202110210020e14150132020604]⟩,⟨2,40561,0x1101001210011,[.raw 2 0x177ddf5 27 0x53805370535052d14230219021302120211020e0a011417013202]⟩,⟨2,26810,0x1200101111100,[.raw 2 0x1fdd55f 10 0x130020c020606013502]⟩,⟨2,5417,0x211010000011,[.raw 2 0x3d77ff5 10 0x135020130020c020606]⟩,⟨2,17627,0x1211010000011,[.raw 2 0x1d77ff5 10 0x135020c040130020604]⟩,⟨2,0x298b9,0x1121001010011,[.raw 2 0x177ddf5 25 0x53a053905380a37052e021d02140211020e020d1415013202]⟩,⟨2,93842,0x110110001112,[.raw 2 0x35d7f57 30 0x233937352d342d30052b561f0e1d0e1b0e1a121812142e1002a719013a02]⟩,⟨2,22178,0x110111000112,[.raw 2 0x35d5fd7 31 0x19380d2b012a0129012604a624141f781e781b780e04f115013a0139013806]⟩,⟨2,58756,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13a027d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0x1c767,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,40880,0x110200010011,[.raw 2 0x35ffdf5 16 0x138013701350132012d0a0131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5210.length) := [(9637,0,0),(18642,0,1),(19712,0,2),(19041,0,3),(18571,0,4),(19129,0,5),(19042,0,6),(18477,0,7),(18889,0,8),(18883,0,9),(18980,0,10),(19358,0,11),(19184,0,12),(9778,1,1),(18428,1,2),(19033,1,3),(19531,1,4),(18885,1,5),(19039,1,6),(19537,1,7),(19187,1,8),(19359,1,9),(18874,1,10),(18824,1,11),(18788,1,12),(10255,2,2),(19002,2,3),(18008,2,4),(18848,2,5),(19018,2,6),(17930,2,7),(18862,2,8),(19071,2,9),(18769,2,10),(19783,2,11),(19631,2,12),(9505,3,3),(18991,3,4),(19013,3,5),(19033,3,6),(18997,3,7),(19020,3,8),(19022,3,9),(19015,3,10),(19023,3,11),(19000,3,12),(0x10653b,3,25),(52544,3,38),(0x7bb87,3,44),(0x321bd,3,45),(0xa90d9,3,54),(9883,4,4),(19244,4,5),(19046,4,6),(19484,4,7),(18952,4,8),(18993,4,9),(19116,4,10),(18654,4,11),(18319,4,12),(8940,5,5),(19055,5,6),(20156,5,7),(19680,5,8),(19261,5,9),(19004,5,10),(18380,5,11),(20307,5,12),(9488,6,6),(19007,6,7),(19023,6,8),(18997,6,9),(19012,6,10),(19004,6,11),(19031,6,12),(83400,6,23),(0x60069,6,27),(39241,6,28),(0x4ae53,6,29),(0x18b83b,6,44),(0x9cb7f,6,47),(0x151ad7,6,51),(9521,7,7),(18574,7,8),(18601,7,9),(19478,7,10),(18818,7,11),(17527,7,12),(9346,8,8),(18815,8,9),(19132,8,10),(19230,8,11),(18239,8,12),(9671,9,9),(18734,9,10),(19472,9,11),(18500,9,12),(9657,10,10),(18562,10,11),(19219,10,12),(9675,11,11),(19815,11,12),(0x111764,11,57),(8949,12,12),(0x1fabc,12,43),(0xafa82,12,47),(0x591a7,13,56),(0x67367,13,57),(60304,14,14),(0x40f64,14,55),(0xdb54c,14,56),(0x1a34a,15,56),(0x2a11e,15,57),(0x390c2,16,56),(0x2b494,17,45),(0x21d16,17,55),(0x3c3b0,17,56),(0x3034e,17,57),(0x10bb49,18,56),(0x301d3,18,57),(0x82e91,19,56),(0x29e4e,19,57),(11069,20,43),(0x21b3b,23,57),(73005,24,25),(0x1b385,24,36),(0x95a3e,24,58),(8294,25,25),(70468,25,36),(0x5def1,25,45),(0x5b00d,25,55),(0x263f9,25,58),(0x5db85,26,55),(81909,26,57),(0x17fdf6,32,36),(0x1c413,32,58),(0x80a6c,33,57),(0xf7136,34,56),(0xac28f,35,55),(0x25abf,35,58),(0x1d34b,36,43),(0xf14fe,36,47),(0x199ee2,36,48),(6437,38,58),(36326,43,44),(54043,43,53),(3913,43,57),(0xacd7f,44,45),(9717,44,48),(0x84b10,45,45),(0x2a94d6,45,51),(0x161ebc,45,55),(0xa2c3a,47,49),(0x14201e,47,51),(0x7d30c,47,52),(22159,48,55),(0x31b15,48,58),(1323,52,56),(0xe09e1,54,58),(0xd7615,55,55),(40403,55,56),(0x2b5a5,55,58),(0xe0114,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(622,![18,-17,40,0,-27,-6,0,-27,-3,2,-7,20,19]),(8470,![0,0,0,0,0,4,0,-3,-2,-1,1,1,-4]),(373,![5,-4,2,0,5,-36,0,28,19,12,-6,-14,40]),(68113,![3,3,1,0,-1,-1,0,-2,1,1,2,-4,-2]),(189,![7,-31,-1,0,-12,16,0,10,-1,-40,33,-27,13])]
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
theorem conclusion : AffineWireTree.Solves t5210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5210

namespace W113Vega13.C08.N5213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,9886,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04012c02]⟩,⟨2,0x1e032,0x20110101100,[.raw 2 0x3fd775f 19 0x1320205390f37052f021d0219021404110f0f]⟩,⟨2,15389,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,22937,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13202053b0a380a33052d14230219021302120211020e1415]⟩,⟨2,0x4905c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,16358,0x210011000111,[.raw 2 0x3df5fd5 12 0x13c020604013b0131012c06]⟩,⟨2,78198,0x1101000210011,[.raw 2 0x177fdf5 29 0xf3b053914380f350a310f2d2823021904130211020e1e170132020604]⟩,⟨2,40491,0x1101001210011,[.raw 2 0x177ddf5 25 0x53b0a380a33052d14230219021302120211020e1415013202]⟩,⟨2,5483,0x10211101100,[.raw 2 0x3df575f 16 0x132020604013b013801330131012d0a]⟩,⟨2,19129,0x1121000010011,[.raw 2 0x177fdf5 21 0xf3b0539052f021d0219021404110f0f0132020604]⟩,⟨2,0x1e678,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,76711,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,6387,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,4639,0x1101200010011,[.raw 2 0x177fdf5 16 0x13b013801330131012d0a0132020604]⟩,⟨2,3963,0x1010211101100,[.raw 2 0x1df575f 14 0x132020c02060601380135012d06]⟩,⟨2,31624,0x1001210101110,[.raw 2 0x1f77757 14 0x138013301310601370132012d06]⟩,⟨2,58467,0x110200010001,[.raw 2 0x35ffdfd 16 0x13b0132012d06013801330131020608]⟩,⟨2,63773,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5213.length) := [(6328,0,0),(12362,0,1),(12232,0,2),(12456,0,3),(12312,0,4),(12696,0,5),(12483,0,6),(12263,0,7),(12686,0,8),(12636,0,9),(12676,0,10),(12214,0,11),(12600,0,12),(6651,1,1),(12624,1,2),(12484,1,3),(12386,1,4),(11890,1,5),(12469,1,6),(12465,1,7),(12756,1,8),(12952,1,9),(12430,1,10),(12402,1,11),(12192,1,12),(0x3fe60,1,45),(6425,2,2),(12495,2,3),(12512,2,4),(12087,2,5),(12427,2,6),(12949,2,7),(12253,2,8),(12274,2,9),(12352,2,10),(12610,2,11),(12582,2,12),(6252,3,3),(12450,3,4),(12458,3,5),(12413,3,6),(12471,3,7),(12488,3,8),(12460,3,9),(12490,3,10),(12524,3,11),(0x9ac9c,3,12),(0x135b4b,3,13),(0xacfe6,3,19),(7677,3,40),(6412,4,4),(12560,4,5),(12493,4,6),(12657,4,7),(12152,4,8),(12290,4,9),(12062,4,10),(12692,4,11),(12158,4,12),(6572,5,5),(12409,5,6),(12005,5,7),(12479,5,8),(12324,5,9),(12513,5,10),(12501,5,11),(12376,5,12),(6238,6,6),(12444,6,7),(12481,6,8),(12449,6,9),(12489,6,10),(12479,6,11),(12451,6,12),(56538,6,28),(48149,6,41),(6591,7,7),(12049,7,8),(12053,7,9),(12307,7,10),(12583,7,11),(12679,7,12),(6467,8,8),(12892,8,9),(12779,8,10),(12245,8,11),(12534,8,12),(6503,9,9),(12618,9,10),(12292,9,11),(12316,9,12),(6440,10,10),(12216,10,11),(12898,10,12),(6393,11,11),(12124,11,12),(6633,12,12),(0x29eb64,12,47),(0x2dbead,12,56),(90150,13,56),(25819,14,59),(32319,15,57),(0x54a6c,16,56),(41389,17,56),(0x559ea,18,56),(45025,18,57),(44557,19,56),(71577,20,47),(0x2a9c5,20,56),(32452,21,57),(0x3965f,22,57),(79825,23,57),(0xb0452,24,35),(28166,24,36),(88384,25,25),(0x594f9,25,35),(32830,25,36),(18789,25,43),(0x8816f,25,47),(0x2ec56,25,52),(83101,25,55),(57136,25,56),(0x1bb4d,25,59),(0x888bf,25,60),(45064,28,57),(0x36e94,29,45),(56877,31,44),(0x2036e,31,57),(0x473a8,31,58),(13480,33,57),(0x2abef4,35,36),(0x127f28,35,44),(0x44f92,35,55),(0x8358a,35,57),(0x10cd4f,35,58),(0x1b5ca,36,43),(42638,36,47),(42497,43,44),(32452,43,50),(2688,43,55),(37231,43,57),(46707,43,59),(0xcc028,44,45),(0x851e9,44,47),(0xff408,44,52),(0x1637c8,44,56),(0xc7733,45,53),(0x8ff48,45,59),(0xb5282,47,49),(0x1b6043,47,58),(0x580a4,49,50),(0x1c7f0,49,55),(0x469e7,49,56),(0xdb22c,49,59),(0xd9e70,50,50),(0xb527c,52,55),(0x85b15,52,59),(0x59011,55,57),(0xe68a5,58,60),(0x126000,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(436,![23,7,-27,0,-27,16,0,-40,38,32,29,-25,12]),(473,![5,-40,-10,0,3,31,0,-7,-9,-20,5,2,10]),(292,![3,-5,14,0,-14,-17,0,23,0,-9,18,-17,40])]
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
theorem conclusion : AffineWireTree.Solves t5213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5213

namespace W113Vega13.C08.N5214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x600f442b556cd8fda5fe5c,0x100100211100,[.raw 2 0x37dfd5f 21 0x130020a3c053b053905350a24021e021906150f11]⟩,⟨2,0x1f6a375f942de6ed388e154,0x100100121100,[.raw 2 0x37df75f 21 0x130020a3c0a3705320a2f021f02190218040d0f11]⟩,⟨2,0x22d4a95197ca1df5dcbbd98,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x63d475e9879941c33b536bc,0x200100111100,[.raw 2 0x3fdf55f 21 0x130020a3c053b05390a330a2402190210060e1411]⟩,⟨2,0x5629db32ad502b722ae5fe4,0x110210000111,[.raw 2 0x35f7fd5 11 0x193a012b012a1907013c02]⟩,⟨2,0x3c1d529073e1b5cc438ffdc,0x112010000111,[.raw 2 0x35f7fd5 25 0x23351e30192f0220021d041b041a0216020f0e0e4615013c02]⟩,⟨2,0x2d82efc98e4b4d13a4d13c4,0x1002100111100,[.raw 2 0x1fdf55f 25 0x3c3c283b14383c3114303c2f012b0820021412116915013302]⟩,⟨2,0x16d42b3c68f4c3eeaaae80,0x1101001210011,[.raw 2 0x177ddf5 25 0x53b0a380a33052d14230219021302120211020e1415013202]⟩,⟨2,0x1c2080161e227904570831c,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13202053b0a380a33052d14230219021302120211020e1415]⟩,⟨2,0x2d36015e0e85fb5185fc610,0x1001021110001,[.raw 2 0x1f7d5fd 38 0x643c193901c8364b3201e13101af2d072b022602ac23018c1928150a0e03f40604bf1b013a02]⟩,⟨2,0x28a8e50f870f84f5efc297c,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013a02]⟩,⟨2,0x1a0850522b5748d7a7174e4,0x100200111100,[.raw 2 0x37ff55f 23 0x13002193c053b05390a330f2f322402190214060e1413]⟩,⟨2,0xbe70d89fc3f1e288651e68,0x120101010001,[.raw 2 0x37dddfd 31 0x1370132012d061e3c0a3b143a05390a380a3205310f2f28230219080e1917]⟩,⟨2,0x1d8a322159652c840cb798c,0x1121001010011,[.raw 2 0x177ddf5 23 0x53c053b0537052e021d02160211020e020d1413013202]⟩,⟨2,0x5a54fb488e04ce93f109a4,0x11010000211,[.raw 2 0x3d77ff5 10 0x12f020130020c020606]⟩,⟨2,0x303f793a9b94b1ffb69e1e0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x3ae37af95818576951b2380,0x1001200110001,[.raw 2 0x1f7f5fd 20 0x13c013b0131012f012d022402230e013a020604]⟩,⟨2,0xd65b829ad4298903177314,0x210110001110,[.raw 2 0x3dd7f57 10 0x13a02012d0223020c06]⟩,⟨2,0x255fa4d30e391f124a9d48,0x110120001110,[.raw 2 0x35dff57 38 0x13a02643c193901c8364b3201e13101af2d072b022602ac23018c1928150a0e03f40604bf1b]⟩,⟨2,0xcf56f3fb27447265db3400,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x82cfc218b4c5fd221c15e8,0x110100021110,[.raw 2 0x35dff57 46 0x13c013a01370130012f0a643c193901c8364b3201e13101af2d072b022602ac23018c1928150a0e03f40604bf1b]⟩,⟨2,0xe0ae22e05270df99d9a20,0x101201010011,[.raw 2 0x377ddf5 12 0x1380133012d060132020c04]⟩,⟨2,0x2055e043507d4f0d95ad5a8,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053805370a32021f0219041402100a0c1411]⟩,⟨2,0xaf868e1a2d7843747eb9b8,0x1000200111110,[.raw 2 0x1fff557 36 0x1380201af3c019639193602ac3302ac327d2f03a92d012a04287d2504a6246e0e05bc19]⟩,⟨2,0x2b2271fc795a3b2909ec1d8,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0xfacebc03bdafdbb002df7c,0x1110000010012,[.raw 2 0x15ffdf7 32 0x13b022d3c05380a324631232f372d012b1424018223201f021904151e064b1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5214.length) := [(0x67e6040d770b2e42b590fd0,13,31),(0xbed908e4e5c4e6ddc637238,13,57),(0x3a91bf0e2230ba0c94b4c70,14,14),(0x799b1dc169f866114ae958,14,31),(0x82fe6ac1933aa4fa5cc2b60,14,57),(0x34f80623508c49d29eeb3c8,14,59),(0x77670f787f0207f8581388,16,43),(0x672178ab495f00a0d8f0004,16,58),(0xbe7ed2c1fd2c4d5e8328c64,16,59),(0x44508b8865b023294b257c8,17,18),(0x1cd37042e7797d9fb12d960,17,19),(0x460f0497eab228c51722608,17,45),(0x213268cc7d65a1136a1fec,18,43),(0x58e2a0e961e55ef57ad7574,18,59),(0x7028975f5dcd5f05379ab04,18,60),(0x5b701a06130ad07dd575a8,20,25),(0x4a6d1813da3bc9057dfab00,20,35),(0x27d2f3da5a4651b5a9b23e4,21,47),(0x605156e51c4cdbdb219b80,22,22),(0x392b1c98f02d7882eb54e70,22,24),(0xdb10d26299c421e586f020,22,26),(0x14a0df555653b745306fa98,24,25),(0x6de1339de83f9ba43922490,25,25),(0x5516d319ade6d9248a605e8,25,29),(0x859744ddc72dbed9e61edc,25,38),(0x9ac09878ec063e8902d57c,25,43),(0x7e1669dc35dacb563833b7c,26,56),(0xbc0c5ac286cc5168426919c,26,59),(0x35287dd7bedac764dcfc9a4,29,44),(0x57e1254129ec081306a9ac,29,45),(0x526ff2c40ea7bfec9f6fdf8,30,30),(0x2352cd504b60f1ae572f30,30,32),(0x52cdca84431c98f0773510,30,43),(0x1fbdb0eeddcc27c8fc99598,30,47),(0x77ce9b50d87c59cd0c3f9fc,30,50),(0xb64af23c3d72930a980d820,30,58),(0x274acde57f8674d85c305c8,31,31),(0xea3a6e2a8212fb47a343a2,31,43),(0x133de4c3b398e4f65d6174,32,42),(0x30547862bcd59a8d8ee9ec8,32,45),(0x93a14959b977a13748f2934,33,53),(0x736127ca559b0016bd34004,33,59),(0x1c7a7372cec500a2f1f0870,35,38),(0x29acdd35831fb88cb5ec26c,36,38),(0x22e543538a7930c9659adf6,36,43),(0xf63e18c7b1681937998f2a,38,56),(0x160b1299876437e2e8da85,40,43),(0x216324e9c6c08652338f842,40,47),(0x54840b59e16380576e0dfc,40,57),(0x24ef7a079a71d9558cfb10,40,59),(0x23e06aa00d93fd169a2093c,40,60),(0x902748b44c5d1a04fdcc4,41,47),(0x57a2413ed81bd9d8779a46,41,57),(0xc81b4c449e8638084b879e,41,59),(0xb9f191ec00e554af56f338,41,60),(0x1dab1faa1696089f539d4d8,42,47),(0x964692141a7c35bdf013b2,42,56),(0xb7c69c528e80406a5f9b92,42,58),(0x17659181d788eabf3207ad6,42,59),(0x122f3869d38120e329589de,43,44),(0x165498abf4b3e033b80473a,43,53),(0x69b1e288d5ff27ecaf5eef,43,55),(0x14c350797938d37ce4abe1d,43,57),(0x1aa62be91dbc79da8450a27,43,59),(0x4fda9fd2183b58f3ed6840,43,60),(0x12217b150871bf0ae38ab124,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5214

namespace W113Vega13.C08.N5216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3c0c8be705167dc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x11aadba7d9014f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x4baca079b1300c,0x20110101100,[.raw 2 0x3fd775f 23 0x13202053c0f370535052e021d021802140211020e1413]⟩,⟨2,0x8541d4f5698ac8,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x38fd60901493d0,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0xc5d6ff48ba0fc0,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f020c04013b0137013006]⟩,⟨2,0x1f797ed4e0dd598,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x122132755ffe0d8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0138013606013302]⟩,⟨2,0x14c66b6a3a1b6c0,0x1000121111100,[.raw 2 0x1fdd55f 12 0x23b01380137013608013502]⟩,⟨2,0x15dda80bba7d9cc,0x1101001210011,[.raw 2 0x177ddf5 27 0x53c053805370535053305300a23021904130211020e1417013202]⟩,⟨2,0x228615e34ed4b00,0x1121001010011,[.raw 2 0x177ddf5 23 0x53c0f370535052e021d021802140211020e1413013202]⟩,⟨2,0xa5f0f4cf015fec,0x100100111200,[.raw 2 0x37df57f 12 0x13002013b0137012f020c08]⟩,⟨2,0xd7fd47d2ca0f0,0x100101111200,[.raw 2 0x37dd57f 12 0x13b0137013006012f020c04]⟩,⟨2,0x2381dc30a69afc4,0x110120001110,[.raw 2 0x35dff57 21 0x13a02053c053b0a360531052d0220061902151411]⟩,⟨2,0xd63267e03b007c,0x1001021110001,[.raw 2 0x1f7d5fd 21 0x53c053b0a360531052d0220061902151411013a02]⟩,⟨2,0x1c151b70c510e14,0x1001001111002,[.raw 2 0x1f7d57f 11 0x13c02193a012b012a1907]⟩,⟨2,0x1dbdcad1b6562ac,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5216.length) := [(0xdf65af3ab80ee74,1,45),(0xbe1352a45305fc,3,45),(0x3dc56f5bf5c29bd8,6,53),(0x3384fed1282e44,12,43),(0x79930741b555090,13,60),(0x21ead31ef6b11d0,14,14),(0x77e615db1143854,14,49),(0x31516d3a1b8c7cc,14,56),(0x2f0fe5b6ed62638,15,57),(0xffcb47a4c4bc1d4,16,56),(0x92e1086c2481e90,16,57),(0x8ed1ee3cc3bc3f0,17,56),(0x11d2e168edc4748c,18,56),(0xa13d50d414b1270,18,57),(0x20c5cc4d8ae96d0,19,55),(0x47254825589274,20,43),(0x3159e9e4d0f1200,20,47),(0x5359223a5390b8,23,57),(0x503fe1f803520b8,24,25),(0x9761ab725004ee0,24,36),(0x29d00a9ca2b7668,24,57),(0x1170122099be66c,25,25),(0x10b2d08d11a50d0,25,29),(0x19ac381d20a5862,25,44),(0x1fbcfe52480dabe,25,45),(0x9dfca88e68839ca,25,55),(0x76f1960dd9e0c00,25,56),(0x55e891d455fe232,25,57),(0x1de2c11e952f8f8,25,58),(0xc4131e78dc1c214,26,55),(0x9e5b3c97a4e0e8,29,45),(0x1292d5084cfdd8,29,47),(0x76c81a4fcb29440,29,59),(0x1b56153be3326f4,29,60),(0x6a690f8a307c5b8,31,55),(0x26a2e5323aac83f0,32,36),(0x9d5ff7378b01ec,32,48),(0x4263d3895180b70,33,55),(0x6ba8faa94d17e2,33,60),(0x1e02bd240af2a24,36,43),(0x1e7893a670fb82b8,36,47),(0xf8cdb986123ae8,36,50),(0xc6d14a433e66788,37,56),(0x93d3893d481103,38,60),(0x12efc8785e4a8,40,57),(0x321bbc31c72a5a,43,44),(0xffed727bdfd582,43,49),(0x760d9219f6d2a,43,57),(0x1578f033940fda0,43,60),(0x566fa70e0fbc568,44,48),(0x17e9942dc19aa9a,44,58),(0x158b7be9bae7940e,45,45),(0x137144d001b4a6a0,45,51),(0x1dd8583e8c7402c0,45,55),(0x1cbc7e208fa6df72,45,58),(0xded063efb88ef1f,46,60),(0x3aa8984ce8a343e,47,47),(0xd7ded2e29a06b60,47,52),(0xf51ff0fd30ca2e0,47,53),(0x6f2749f7a6bd00,48,48),(0x4549c59d3a31778,48,55),(0x32b1ddbeb3ecfde,48,57),(0x69ba82879dc8818,49,49),(0x182e2de3108b4450,49,56),(0x2e9e2aa56a518ae,50,50),(0x1d6c5fd41de616a,51,56),(0x13f126986f10fb84,51,58),(0x54a4d331f35a9a0,51,59),(0x3496fbabbd332ae,53,59),(0x7271af77d1ef4b6,54,57),(0x241e2e66fafab37,57,60),(0xb47fde138b0c3c6,58,58),(0x1943981d2968d00e,59,59),(0x181e02350480fcb6,59,60),(0x13bb78321eb22d1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5216

namespace W113Vega13.C08.N5218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x2e4c46043c571c47400ce6b6,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x1c1030e3876834457def8a68,0x110101010002,[.raw 2 0x35dddff 22 0x1370132012d06013d013801370231012f012d02230e]⟩,⟨2,0x1d1d8523f506cbe49cc6ca6a,0x10210101100,[.raw 2 0x3df775f 14 0x132020138013701330131012d0a]⟩,⟨2,0xa29ec5aa40da78a158c11da,0x10120101100,[.raw 2 0x3ddf75f 25 0x13202053d053c053905380537052d041902180211020e0a15]⟩,⟨2,0x51b14bb7a15d81309c6ad648,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x237828929723a70ccec4785c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x112bb3d8040601de644a4626,0x1011010000211,[.raw 2 0x1d77ff5 14 0x1370131012f06013b0137013006]⟩,⟨2,0x13352c7e7d2d6cb02dfea514,0x12010000111,[.raw 2 0x3df7fd5 10 0x12f0201370131012c06]⟩,⟨2,0x379663eee401e4a40710c854,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1885e18ce958be564ec018de,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0xe3e91a5b7c1245d4fd981fe,0x1121001010011,[.raw 2 0x177ddf5 19 0x5390f37052f021d0219021404110f0f013202]⟩,⟨2,0x1c8218359e613727476bd000,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x109c726f15be81f26c814f8c,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0xdd5924681f4f24fb560b1c8,0x1101001210011,[.raw 2 0x177ddf5 29 0x53d0a3914380a370535052e0a2d322306190c130611060e3719013202]⟩,⟨2,0x276dc46f0d9b7560471e76f0,0x100100111200,[.raw 2 0x37df57f 12 0x13002013b02370131012f08]⟩,⟨2,0xbee48e5f4774bd9b551416c,0x100101111200,[.raw 2 0x37dd57f 14 0x13b013701300601370131012f06]⟩,⟨2,0x35d6971f4ee587b2c46953c,0x1101021010011,[.raw 2 0x177ddf5 25 0x53d053c053905380537052d041902180211020e0a15013202]⟩,⟨2,0x1a3929862499c04d2332fb94,0x210110001110,[.raw 2 0x3dd7f57 12 0x13a0201370131012d022308]⟩,⟨2,0xca114cf93a326a1e8753270,0x110120000110,[.raw 2 0x35dffd7 37 0x13c02193d01fa3b7d3902f73701fa310b2b062601fa236e193c170a160a1103f40304a61b]⟩,⟨2,0x22b921ec2bf001ada62f5fc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0138013606013302]⟩,⟨2,0x12b5e8b1db0fc78f5e0e9b26,0x1100101111200,[.raw 2 0x17dd57f 12 0x13b02370131013008012f02]⟩,⟨2,0x11656dcb0ea95ae64c46f5f6,0x1001010101112,[.raw 2 0x1f77757 22 0x13d013801370231012f012d02230e01370132012d06]⟩,⟨2,0x119070eae16a0f80d3acb6ae,0x101201010011,[.raw 2 0x377ddf5 14 0x1380133012d0601370132013106]⟩,⟨2,0xc4ca8bb5841ccc52c3e0228,0x111020000011,[.raw 2 0x357fff5 12 0x13502023b01380137013608]⟩,⟨2,0x3abec784f2362f5aa393ec84,0x110011001012,[.raw 2 0x35f5f77 18 0x13d020138023701320231012f022d02230e]⟩,⟨2,0x3f469ff6149f664ff4ddd68,0x101201010001,[.raw 2 0x377ddfd 25 0x12d02053d0f380a3714320a240219021708140410040e2815]⟩,⟨2,0xe35fdf81e81080d2a6e2b5c,0x1010010101112,[.raw 2 0x1df7757 40 0x2e33d02d93801aa3601a03401af3201a031082b02b6234e16019015021208110c1005c11b012d02]⟩,⟨2,0xa0a873335bdfb99dc4888dc,0x1001020111001,[.raw 2 0x1f7f57d 36 0x53d643932382d3705362831022b642316191a1814170416041201a51b013c013b013706]⟩,⟨2,0x6313cd86f5e32b8103b212,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x1370131012d022308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5218.length) := [(0x59c31c2d911461248df90190,13,57),(0x5636d92fb18add3da0c1dca6,13,61),(0x15353506a1751b5db6d0c764,14,14),(0x58678f5c25554023d76fd928,14,47),(0x54af7aa0521e45f61de07f8e,14,52),(0x2f9f79a9ec84ba2bd5fb42ac,14,55),(0x8a3eaae08fce483eaf16089e,15,56),(0x433bb37b7f73d88f6ca86bee,15,61),(0x6ef263c61c7f824bf1384d5c,16,61),(0x133042fa5621834238daa4e4,17,17),(0x274efc02fc41bc5d0d791204,17,19),(0x17af76b46fca352eb646dd7c,17,25),(0x304c657c339aeee9dc761434,17,48),(0x2507d2dadccd493b19b36a9c,18,56),(0x2f83be0055896ecdd63b474c,19,56),(0xb17479405c01eaa0f30038,20,43),(0x211ae68ecfd022c3f7a0562a,20,47),(0x3a24d04c7be009dc5a96eaa2,20,57),(0x4702ef4515b34e11629f61a,20,61),(0x13a6bd32505f5051553952c,21,42),(0xb04bc7fbf75bb42c80bfff8,21,59),(0x1c3bc326aa2041cfdc022,22,43),(0x274948ce192051d7fc165fe4,23,35),(0x2c3bb4b11e9666cdd4a40c50,24,25),(0x270527b2210a05d1be6736b4,24,57),(0xc8230d50a69880b2ae32950,25,25),(0x19a91a5161769485f04c3900,25,26),(0x168c948cc76aeb5f67b2002c,25,28),(0xf2529a0f292d48938ef995c,25,32),(0x2a8394bde47e7283e3853a8a,25,44),(0x2e5ba959b8acd6158046264e,25,59),(0x6c3c1e04cf612c2df1881002,26,56),(0x66b8311bbe8fd7d5b950a9e4,26,61),(0x14d2fdd41f9f278f0c8568e,28,59),(0x4a6e115a5648e150b8f608a8,28,61),(0x10c029e72fe29ddb5129d5b64,29,45),(0x8645ee5d59823ecca434eb50,29,61),(0x641441aacf6dce7d849567d6,31,57),(0xe34e431771a0eaca733b9850,32,36),(0x3cbad6e1c25da8e101fddba2,32,48),(0x44c5179284bdd13c2e273940,33,55),(0x859b053e56d1cc8631ff3884,33,61),(0x13eac4e549b7ac6b38b89c24,35,43),(0x14af36e013722743e0af6daa,36,38),(0x5fabb584add2abe416197aa,38,45),(0x1706c21ae93760327093a8c8,38,49),(0x60456a6c5de9aabd921a79d,38,56),(0x152d829d9d7ac606c46aa70a,38,61),(0x16105a40b6602d470a85e3c,40,43),(0x36c9bf32ce55b576c7ff46,40,50),(0x1c40eebdf9d22e8aa925a70f,41,45),(0x10f4c1b23d73f0eac50bfdbc,41,56),(0xd9f84077fde3c30466b887c,42,45),(0x2a1d41156536c4ce07a8bc67,42,47),(0x1f3d7949377a0956d139ef8e,42,50),(0x36dc96bac6602e457321f39b,42,55),(0x286f9a3cb50dd874cf74c6bc,42,56),(0x138e154707804feffcfe3db1,42,59),(0x8c8e0028ce6d44a2dc4c034,43,54),(0x113093bfe0fb91e4db1a83bc,43,56),(0xa4e98a0494cc07eb75f479a,43,57),(0x59fd11755743e4e601e6ef89,48,48),(0x1ead33e98ea2cc0c890419ea8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5218

namespace W113Vega13.C08.N5219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xdc299b,0x20110101100,[.raw 2 0x3fd775f 19 0x1320205390f37052f021d0219021404110f0f]⟩,⟨2,0x43390e0,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x18864fc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0xa5eb5b2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x996d3fc,0x110120001110,[.raw 2 0x35dff57 31 0x13a021e3d553b19395a372336143223310f2d012b28232019021504126e1b]⟩,⟨2,0x24286cc,0x110121001110,[.raw 2 0x35ddf57 44 0x13b013a01370608fe3d08e53905bc366432058a3119301b2b022a06d22407e8230196220682191e12148f1b]⟩,⟨2,0x55a3bb4,0x100100111200,[.raw 2 0x37df57f 12 0x13002013b02370131012f08]⟩,⟨2,0x34acaf6,0x1101000210011,[.raw 2 0x177fdf5 20 0x138013701350131012d02230c013b0137013206]⟩,⟨2,0x3a779bb,0x1101001210011,[.raw 2 0x177ddf5 25 0x5390a3805370533052d1423021904130211020e1415013202]⟩,⟨2,0x45a2b78,0x1121001010011,[.raw 2 0x177ddf5 19 0x5390f37052f021d0219021404110f0f013202]⟩,⟨2,0x622f829,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020304013302]⟩,⟨2,0x1e17aee,0x1002101111100,[.raw 2 0x1fdd55f 12 0x13d013b0137020308013502]⟩,⟨2,0x181d2af,0x1001210101110,[.raw 2 0x1f77757 14 0x138013301310601370132012d06]⟩,⟨2,0x3318974,0x110201010001,[.raw 2 0x35fddfd 14 0x1370132012d0601380133013106]⟩,⟨2,0x16c1ef9,0x1001021110001,[.raw 2 0x1f7d5fd 31 0x1e3d553b19395a372336143223310f2d012b28232019021504126e1b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5219.length) := [(0x62463,0,0),(0xc4ae3,0,1),(0xc4bfa,0,2),(0xc49e7,0,3),(0xc479b,0,4),(0xc477b,0,5),(0xc49c9,0,6),(0xc499c,0,7),(0xc4bd2,0,8),(0xc4918,0,9),(0xc494f,0,10),(0xc4c70,0,11),(0xc4a26,0,12),(0x6235f,1,1),(0xc453f,1,2),(0xc4996,1,3),(0xc4d4c,1,4),(0xc4d58,1,5),(0xc49b4,1,6),(0xc4bfb,1,7),(0xc45ff,1,8),(0xc4a4f,1,9),(0xc46fa,1,10),(0xc4665,1,11),(0xc4c3b,1,12),(0x62452,2,2),(0xc498d,2,3),(0xc4c3d,2,4),(0xc4800,2,5),(0xc49a3,2,6),(0xc434c,2,7),(0xc4fa8,2,8),(0xc4a1d,2,9),(0xc4a89,2,10),(0xc4a2e,2,11),(0xc45cc,2,12),(0x624cd,3,3),(0xc49df,3,4),(0xc49b6,3,5),(0xc49ad,3,6),(0xc49c7,3,7),(0xc499b,3,8),(0xc49c5,3,9),(0xc49a3,3,10),(0xc49bf,3,11),(0xc49b2,3,12),(0x3f035a5,3,17),(0x734d42ec,3,18),(0x306e263,3,25),(0x1a969ace,3,48),(0x7923bfa8,3,49),(0x5d09a8ce,3,54),(0x622f4,4,4),(0xc4981,4,5),(0xc49a0,4,6),(0xc4f61,4,7),(0xc4651,4,8),(0xc47d4,4,9),(0xc494e,4,10),(0xc4b19,4,11),(0xc4dc9,4,12),(0x62588,5,5),(0xc4998,5,6),(0xc4dac,5,7),(0xc46a8,5,8),(0xc4a57,5,9),(0xc45e6,5,10),(0xc4c39,5,11),(0xc4aba,5,12),(0x624e9,6,6),(0xc49b9,6,7),(0xc49ad,6,8),(0xc49bd,6,9),(0xc49ac,6,10),(0xc49b1,6,11),(0xc499b,6,12),(0x622de,7,7),(0xc480c,7,8),(0xc5021,7,9),(0xc46d3,7,10),(0xc480c,7,11),(0xc43dc,7,12),(0x62644,8,8),(0xc45a7,8,9),(0xc50a9,8,10),(0xc4700,8,11),(0xc4b42,8,12),(0x6240b,9,9),(0xc4737,9,10),(0xc49c0,9,11),(0xc4f63,9,12),(0x623ea,10,10),(0xc5091,10,11),(0xc477b,10,12),(0x62036,11,11),(0xc49e2,11,12),(0x111b87d7,11,55),(0x6216c,12,12),(0x783a6b6a,12,47),(0x138dbaac6,12,56),(0x5e609b97,12,59),(0x21aaf689,14,55),(0x8d382e,15,56),(0x739b8a4,17,36),(0x965c7f3,18,47),(0x1da0ef6d,18,56),(0x166cc311,19,55),(0x378f3d7,19,57),(0xbe1c2a,20,43),(0x5299bef,20,47),(0x10bab11,20,59),(0xe2b0d35,21,56),(0x2b13d9,24,35),(0x1c9ab43,24,36),(0x973ba81,24,59),(0x38cf06,25,43),(0x6d14eaa,25,45),(0x6fc95fd,25,55),(0x599364b,25,61),(0x1b26b801,26,55),(0xaab8c2,27,57),(0x45cd68,29,43),(0x39ee274,29,45),(0x1b59145,31,56),(0x5cbb1556,32,36),(0x5c1a091,32,56),(0x636d09a,32,57),(0xaeba87b,33,57),(0x29ee8438,35,45),(0x6f51748d,35,47),(0x687d2ed,35,56),(0x1195431d,35,58),(0x5eed4546,36,45),(0x600752af,36,47),(0x14a4f246,36,57),(0x711548d,36,61),(0x1dd32b8,38,57),(0x13249e4,42,56),(0x1d90068,42,57),(0x5f9074,43,44),(0x13438e8,43,55),(0x2e975bc,43,57),(0x125f7b4c,44,59),(0x5fbdeac,45,45),(0x2cc2c763,45,55),(0x1cb836d,45,57),(0x5a24c60e,47,49),(0x5642fe83,48,56),(0xacb301e,49,56),(0x12bbcfad,50,56),(0x3b71e383,52,60),(0x451488d9,54,56),(0x1dbc01a9,54,57),(0x2651fb18,55,57),(0xe1ad4a2,57,60),(0xecaaa6b,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2144221,![3,-3,1,0,0,0,0,-1,0,0,2,-4,1]),(0xba201,![14,-16,21,0,-15,-20,0,-6,8,14,-7,2,40]),(0x1b8cb4,![11,-27,-2,0,7,18,0,15,-24,-19,21,-40,17]),(0x21dbea,![7,-40,-39,0,33,12,0,-10,9,10,-37,12,7]),(0xa43f7,![17,38,-15,0,4,3,0,11,-21,40,-23,-28,9]),(0x16030a,![1,0,-2,0,3,1,0,-4,0,3,2,-3,-4]),(0x3bae2,![10,2,-18,0,26,15,0,-40,1,30,16,-30,-38]),(0x740b3,![6,-11,29,0,-16,-27,0,-26,40,-17,27,9,-16]),(0x2669e,![15,7,-37,0,24,9,0,4,2,13,-2,-40,-14]),(0x43f04,![7,-4,12,0,-12,5,0,18,-25,6,14,-28,40]),(0x1bd5fd7,![3,0,2,0,0,-2,0,-4,1,3,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t5219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5219

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5219 : AffineWireTree.Solves t5219 goal := N5219.conclusion
theorem solve5218 : AffineWireTree.Solves t5218 goal := N5218.conclusion
theorem solve5217 : AffineWireTree.Solves t5217 goal := AffineWireTree.combine t5217 l5217 goal solve5218 solve5219
theorem solve5216 : AffineWireTree.Solves t5216 goal := N5216.conclusion
theorem solve5215 : AffineWireTree.Solves t5215 goal := AffineWireTree.combine t5215 l5215 goal solve5216 solve5217
theorem solve5214 : AffineWireTree.Solves t5214 goal := N5214.conclusion
theorem solve5213 : AffineWireTree.Solves t5213 goal := N5213.conclusion
theorem solve5212 : AffineWireTree.Solves t5212 goal := AffineWireTree.combine t5212 l5212 goal solve5213 solve5214
theorem solve5211 : AffineWireTree.Solves t5211 goal := AffineWireTree.combine t5211 l5211 goal solve5212 solve5215
theorem solve5210 : AffineWireTree.Solves t5210 goal := N5210.conclusion
theorem solve5209 : AffineWireTree.Solves t5209 goal := AffineWireTree.combine t5209 l5209 goal solve5210 solve5211
theorem solve5208 : AffineWireTree.Solves t5208 goal := N5208.conclusion
theorem solve5207 : AffineWireTree.Solves t5207 goal := N5207.conclusion
theorem solve5206 : AffineWireTree.Solves t5206 goal := AffineWireTree.combine t5206 l5206 goal solve5207 solve5208
theorem solve5205 : AffineWireTree.Solves t5205 goal := N5205.conclusion
theorem solve5204 : AffineWireTree.Solves t5204 goal := AffineWireTree.combine t5204 l5204 goal solve5205 solve5206
theorem solve5203 : AffineWireTree.Solves t5203 goal := N5203.conclusion
theorem solve5202 : AffineWireTree.Solves t5202 goal := N5202.conclusion
theorem solve5201 : AffineWireTree.Solves t5201 goal := N5201.conclusion
theorem solve5200 : AffineWireTree.Solves t5200 goal := AffineWireTree.combine t5200 l5200 goal solve5201 solve5202
theorem solve5199 : AffineWireTree.Solves t5199 goal := N5199.conclusion
theorem solve5198 : AffineWireTree.Solves t5198 goal := AffineWireTree.combine t5198 l5198 goal solve5199 solve5200
theorem solve5197 : AffineWireTree.Solves t5197 goal := N5197.conclusion
theorem solve5196 : AffineWireTree.Solves t5196 goal := N5196.conclusion
theorem solve5195 : AffineWireTree.Solves t5195 goal := N5195.conclusion
theorem solve5194 : AffineWireTree.Solves t5194 goal := AffineWireTree.combine t5194 l5194 goal solve5195 solve5196
theorem solve5193 : AffineWireTree.Solves t5193 goal := N5193.conclusion
theorem solve5192 : AffineWireTree.Solves t5192 goal := AffineWireTree.combine t5192 l5192 goal solve5193 solve5194
theorem solve5191 : AffineWireTree.Solves t5191 goal := AffineWireTree.combine t5191 l5191 goal solve5192 solve5197
theorem solve5190 : AffineWireTree.Solves t5190 goal := N5190.conclusion
theorem solve5189 : AffineWireTree.Solves t5189 goal := AffineWireTree.combine t5189 l5189 goal solve5190 solve5191
theorem solve5188 : AffineWireTree.Solves t5188 goal := N5188.conclusion
theorem solve5187 : AffineWireTree.Solves t5187 goal := AffineWireTree.combine t5187 l5187 goal solve5188 solve5189
theorem solve5186 : AffineWireTree.Solves t5186 goal := AffineWireTree.combine t5186 l5186 goal solve5187 solve5198
theorem solve5185 : AffineWireTree.Solves t5185 goal := AffineWireTree.combine t5185 l5185 goal solve5186 solve5203
theorem solve5184 : AffineWireTree.Solves t5184 goal := AffineWireTree.combine t5184 l5184 goal solve5185 solve5204
theorem solve5183 : AffineWireTree.Solves t5183 goal := N5183.conclusion
theorem solve5182 : AffineWireTree.Solves t5182 goal := AffineWireTree.combine t5182 l5182 goal solve5183 solve5184
theorem solve5181 : AffineWireTree.Solves t5181 goal := N5181.conclusion
theorem solve5180 : AffineWireTree.Solves t5180 goal := N5180.conclusion
theorem solve5179 : AffineWireTree.Solves t5179 goal := AffineWireTree.combine t5179 l5179 goal solve5180 solve5181
theorem solve5178 : AffineWireTree.Solves t5178 goal := N5178.conclusion
theorem solve5177 : AffineWireTree.Solves t5177 goal := AffineWireTree.combine t5177 l5177 goal solve5178 solve5179
theorem solve5176 : AffineWireTree.Solves t5176 goal := N5176.conclusion
theorem solve5175 : AffineWireTree.Solves t5175 goal := AffineWireTree.combine t5175 l5175 goal solve5176 solve5177
theorem solve5174 : AffineWireTree.Solves t5174 goal := N5174.conclusion
theorem solve5173 : AffineWireTree.Solves t5173 goal := AffineWireTree.combine t5173 l5173 goal solve5174 solve5175
theorem solve5172 : AffineWireTree.Solves t5172 goal := AffineWireTree.combine t5172 l5172 goal solve5173 solve5182
theorem solve5171 : AffineWireTree.Solves t5171 goal := N5171.conclusion
theorem solve5170 : AffineWireTree.Solves t5170 goal := N5170.conclusion
theorem solve5169 : AffineWireTree.Solves t5169 goal := AffineWireTree.combine t5169 l5169 goal solve5170 solve5171
theorem solve5168 : AffineWireTree.Solves t5168 goal := N5168.conclusion
theorem solve5167 : AffineWireTree.Solves t5167 goal := AffineWireTree.combine t5167 l5167 goal solve5168 solve5169
theorem solve5166 : AffineWireTree.Solves t5166 goal := N5166.conclusion
theorem solve5165 : AffineWireTree.Solves t5165 goal := N5165.conclusion
theorem solve5164 : AffineWireTree.Solves t5164 goal := AffineWireTree.combine t5164 l5164 goal solve5165 solve5166
theorem solve5163 : AffineWireTree.Solves t5163 goal := AffineWireTree.combine t5163 l5163 goal solve5164 solve5167
theorem solve5162 : AffineWireTree.Solves t5162 goal := N5162.conclusion
theorem solve5161 : AffineWireTree.Solves t5161 goal := AffineWireTree.combine t5161 l5161 goal solve5162 solve5163
theorem solve5160 : AffineWireTree.Solves t5160 goal := AffineWireTree.combine t5160 l5160 goal solve5161 solve5172
theorem solve5159 : AffineWireTree.Solves t5159 goal := AffineWireTree.combine t5159 l5159 goal solve5160 solve5209
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v4607 : Valid t4607 x := by
      refine push_valid 38 t3355 ⟨negLinear l3355, true⟩ x v3355 ?_
      change 0 < evalLinear (negLinear l3355) x
      rw [evalLinear_neg, e3355]
      exact neg_pos.mpr (hneg 6520 (by decide))
    have e4607 : evalLinear l4607 x = signedMass w 2364 := eval_mask w 2364 l4607 (by decide +kernel)
    have v4608 : Valid t4608 x := by
      refine push_valid 38 t4607 ⟨l4607, false⟩ x v4607 ?_
      change 0 ≤ evalLinear l4607 x
      rw [e4607]
      exact hpos 2364 (by decide)
    have e4608 : evalLinear l4608 x = signedMass w 3155 := eval_mask w 3155 l4608 (by decide +kernel)
    have v4650 : Valid t4650 x := by
      refine push_valid 38 t4608 ⟨negLinear l4608, true⟩ x v4608 ?_
      change 0 < evalLinear (negLinear l4608) x
      rw [evalLinear_neg, e4608]
      exact neg_pos.mpr (hneg 3155 (by decide))
    have e4650 : evalLinear l4650 x = signedMass w 6739 := eval_mask w 6739 l4650 (by decide +kernel)
    have v5114 : Valid t5114 x := by
      refine push_valid 38 t4650 ⟨negLinear l4650, true⟩ x v4650 ?_
      change 0 < evalLinear (negLinear l4650) x
      rw [evalLinear_neg, e4650]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e5114 : evalLinear l5114 x = signedMass w 4412 := eval_mask w 4412 l5114 (by decide +kernel)
    have v5118 : Valid t5118 x := by
      refine push_valid 38 t5114 ⟨negLinear l5114, true⟩ x v5114 ?_
      change 0 < evalLinear (negLinear l5114) x
      rw [evalLinear_neg, e5114]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e5118 : evalLinear l5118 x = signedMass w 752 := eval_mask w 752 l5118 (by decide +kernel)
    have v5142 : Valid t5142 x := by
      refine push_valid 38 t5118 ⟨negLinear l5118, true⟩ x v5118 ?_
      change 0 < evalLinear (negLinear l5118) x
      rw [evalLinear_neg, e5118]
      exact neg_pos.mpr (hneg 752 (by decide))
    have e5142 : evalLinear l5142 x = signedMass w 4476 := eval_mask w 4476 l5142 (by decide +kernel)
    have v5156 : Valid t5156 x := by
      refine push_valid 38 t5142 ⟨negLinear l5142, true⟩ x v5142 ?_
      change 0 < evalLinear (negLinear l5142) x
      rw [evalLinear_neg, e5142]
      exact neg_pos.mpr (hneg 4476 (by decide))
    have e5156 : evalLinear l5156 x = signedMass w 7313 := eval_mask w 7313 l5156 (by decide +kernel)
    have v5157 : Valid t5157 x := by
      refine push_valid 38 t5156 ⟨l5156, false⟩ x v5156 ?_
      change 0 ≤ evalLinear l5156 x
      rw [e5156]
      exact hpos 7313 (by decide)
    have e5157 : evalLinear l5157 x = signedMass w 7251 := eval_mask w 7251 l5157 (by decide +kernel)
    have v5158 : Valid t5158 x := by
      refine push_valid 38 t5157 ⟨l5157, false⟩ x v5157 ?_
      change 0 ≤ evalLinear l5157 x
      rw [e5157]
      exact hpos 7251 (by decide)
    have e5158 : evalLinear l5158 x = signedMass w 4414 := eval_mask w 4414 l5158 (by decide +kernel)
    have v5159 : Valid t5159 x := by
      refine push_valid 38 t5158 ⟨l5158, false⟩ x v5158 ?_
      change 0 ≤ evalLinear l5158 x
      rw [e5158]
      exact hpos 4414 (by decide)
    exact solve5159 x (fun j => hw.nonneg _) (weights_mass w hw) v5159
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
