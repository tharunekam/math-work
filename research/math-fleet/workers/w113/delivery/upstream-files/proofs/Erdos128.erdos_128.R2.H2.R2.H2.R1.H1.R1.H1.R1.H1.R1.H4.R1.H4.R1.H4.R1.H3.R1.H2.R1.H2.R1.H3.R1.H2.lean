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
def t18094 := AffineClosure.negative t17978 l17978
def l18094 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t18095 := AffineClosure.positive t18094 l18094
def l18095 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t18096 := AffineClosure.positive t18095 l18095
def l18096 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18097 := AffineClosure.positive t18096 l18096
def l18097 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18098 := AffineClosure.positive t18097 l18097
def t18099 := AffineClosure.negative t18097 l18097
def t18100 := AffineClosure.negative t18096 l18096
def l18100 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t18101 := AffineClosure.positive t18100 l18100
def l18101 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t18102 := AffineClosure.positive t18101 l18101
def t18103 := AffineClosure.negative t18101 l18101
def l18103 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t18104 := AffineClosure.positive t18103 l18103
def l18104 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18105 := AffineClosure.positive t18104 l18104
def t18106 := AffineClosure.negative t18104 l18104
def t18107 := AffineClosure.negative t18103 l18103
def t18108 := AffineClosure.negative t18100 l18100
def t18109 := AffineClosure.negative t18095 l18095
def l18109 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t18110 := AffineClosure.positive t18109 l18109
def l18110 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t18111 := AffineClosure.positive t18110 l18110
def t18112 := AffineClosure.negative t18110 l18110
def l18112 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t18113 := AffineClosure.positive t18112 l18112
def t18114 := AffineClosure.negative t18112 l18112
def l18114 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t18115 := AffineClosure.positive t18114 l18114
def l18115 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t18116 := AffineClosure.positive t18115 l18115
def t18117 := AffineClosure.negative t18115 l18115
def t18118 := AffineClosure.negative t18114 l18114
def t18119 := AffineClosure.negative t18109 l18109
def l18119 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t18120 := AffineClosure.positive t18119 l18119
def t18121 := AffineClosure.negative t18119 l18119
def t18122 := AffineClosure.negative t18094 l18094
def l18122 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t18123 := AffineClosure.positive t18122 l18122
def l18123 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18124 := AffineClosure.positive t18123 l18123
def t18125 := AffineClosure.negative t18123 l18123
def l18125 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t18126 := AffineClosure.positive t18125 l18125
def t18127 := AffineClosure.negative t18125 l18125
def t18128 := AffineClosure.negative t18122 l18122
def l18128 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18129 := AffineClosure.positive t18128 l18128
def t18130 := AffineClosure.negative t18128 l18128
end W113Vega13.C00

namespace W113Vega13.C00.N18098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf49f84df5ddbd8ae50,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1a2000de84b5e62840,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1f68f82719ee731d070,0x110101000021,[.raw 2 0x35ddffd 25 0x13b02053a0539053705350a33052f0220081a061804101915]⟩,⟨2,0xe0e2a0feb1591eb7c0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x5c7ceb044813da62b0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xce09ce5fee389f9230,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x660f1134c32c661ea0,0x1101001010021,[.raw 2 0x177ddfd 23 0x13a020f3b0539053805330a241423081802160a030a13]⟩,⟨2,0x39cb9ee3dded0602a0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x22c1e2baf8d98f48c0,0x110101001021,[.raw 2 0x35ddf7d 25 0x13b020304053a0a39053605331422021a021906180a0c0f13]⟩,⟨2,0xfd85b7ecaa9b4b370,0x1101001011021,[.raw 2 0x177dd7d 23 0x13a0203040f3b0a3905330a240a230a22081802160a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18098.length) := [(0x12f43b3f5684094cc60,3,22),(0x2aace0ff1583422b60,3,23),(0x73ab688ba258bdf4a80,3,26),(0x517b8ebad9966006e0,3,31),(0x9f6626cfa5ee3f30,13,45),(0x9c0a2a94a0a7de8200,13,51),(0xeafd60019131d83e40,14,34),(0x18efdac89c94dc6a6d0,14,56),(0x9c6b8765555f592870,14,57),(0x53e85f437e40ea07e0,15,26),(0x4964736b216f02f5e0,15,33),(0x1898d376ead4b7b4100,15,36),(0x3e14b1243daf3624c20,15,45),(0x1741a46bf5f9687a65a,15,50),(0xe2f354902b33e870,15,51),(0x829a3e1a50b44089c0,17,34),(0x69b6fcfa1dc44bf6a0,17,53),(0x7a4af1bb94f99a8b10,18,53),(0x8f0311389b02d5ce00,19,59),(0x1da952a353a2bca860,21,35),(0xf7420812edf8bb4780,21,57),(0x8dd9045381b96078a0,22,57),(0x189a1771efeb3fc6240,23,55),(0x1d8b4e1c6f3f44b41d0,23,59),(0xc1512039346f966788,24,50),(0x7bab9cf0263c574650,24,53),(0xe03099961ed1ab0410,24,55),(0x755566b665a6fb910,25,40),(0x346225fd0f25a9836f2,25,50),(0xe2f354902b33e870,25,51),(0x431731ef35f21c2020,25,58),(0xb2735dde09146e26960,26,35),(0x2d01027e571f288c70,26,40),(0x206c500afd991e31276,26,50),(0xa6e492f29b1ca98260,26,51),(0x2773a334bbd17f64c60,26,57),(0x28ba5e25e3f4fba4c00,26,58),(0x80895f3bcf8cfcc6e0,27,35),(0x1913b429b7ec570ef00,27,57),(0x61d36fb2512cb5e440,27,59),(0x46297aec914491a080,28,35),(0x18190ef2f71da577410,28,59),(0x48a69f7ec8c46a1db0,29,57),(0x1a1a712aadeb0890580,30,35),(0x165a4ace61a1e0c72a0,31,35),(0xb1f82a448d751312a,31,50),(0x4ff5a81bad3da053e0,31,56),(0x103af76b73688ac8550,31,59),(0x264cb2cecaf0c353980,32,34),(0x30a51c35a7af5b2650,32,53),(0xe1734fa4904a713490,32,57),(0x73143ae74f4c087100,33,35),(0xfeeb78dead61d13890,33,51),(0x117bd0b850694e61fd0,33,56),(0x10ea268237a35f04b40,33,57),(0x3933a6d042425a5560,33,58),(0x3e0e36cd4cbed34c70,34,38),(0x17284a196ab2f6fe130,35,46),(0x5263e7cf2fb2b479a0,36,40),(0x9c1eba0a16138cb660e,36,50),(0x2f0b89788709bce5b0,39,59),(0x2be5f53397bbae400,40,40),(0x1241c1879925d940a8,40,43),(0xa096fff5ec8e77d28,40,46),(0x192523664d46345863,40,50),(0x38ba0328023fc8d570,40,51),(0x1d3a5cd0b6d00d6d60,40,56),(0xcf7331a3590b30288,40,58),(0x24b1af1d9285d23a00,41,59),(0xa2ebe77781155e30,42,59),(0x28860794f0ad8aa7b48,44,51),(0x13bb00da3cdc525d448,44,55),(0x761b61578c48a83f80,44,58),(0x125004ee15573548de0,45,45),(0x18165fcea67e9af9b0c,45,50),(0x43d62432726c6b10bc0,45,51),(0x84d905717b18b91ac8,46,55),(0x509cd6c336576951aa8,50,50),(0x2003a9627c215894a14,50,56),(0x2c00928bb7da8ca58f7,50,57),(0x26e922a686b4b1166f0,52,53),(0x35af1890517cd9b6ed8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18098

namespace W113Vega13.C00.N18099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8380cf5,0x111021000011,[.raw 2 0x357dff5 10 0x137020004013b022404]⟩,⟨2,0xfb5aa8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1312bfb,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xe612b56,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013b020004]⟩,⟨2,0xb52003d,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x180a5f0,0x111001020011,[.raw 2 0x357dff5 8 0x13002013b022404]⟩,⟨2,0x9d25db9,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5185036,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4b3a0e8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x264160d,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224040137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18099.length) := [(0x5a6d0,0,0),(0xb5562,0,1),(0xb4fd2,0,2),(0xb55ee,0,3),(0xb560a,0,4),(0xb5601,0,5),(0xb5276,0,6),(0xb53a3,0,7),(0xb5717,0,8),(0xb5348,0,9),(0xb4c7e,0,10),(0xb50f8,0,11),(0xb595b,0,12),(0x218815e54,0,34),(0x3631c943,0,55),(0x5a91b,1,1),(0xb5762,1,2),(0xb556c,1,3),(0xb5276,1,4),(0xb53db,1,5),(0xb538c,1,6),(0xb4fe1,1,7),(0xb5433,1,8),(0xb5220,1,9),(0xb5452,1,10),(0xb59d4,1,11),(0xb53b5,1,12),(0x5ab1e,2,2),(0xb5abc,2,3),(0xb561e,2,4),(0xb525b,2,5),(0xb51f4,2,6),(0xb52c9,2,7),(0xb53dd,2,8),(0xb5028,2,9),(0xb4fe6,2,10),(0xb5378,2,11),(0xb565d,2,12),(0x5acfe,3,3),(0xb5658,3,4),(0xb5595,3,5),(0xb4df8,3,6),(0xb4fa3,3,7),(0xb500d,3,8),(0xb4f96,3,9),(0xb54b4,3,10),(0xb55c2,3,11),(0xb5691,3,12),(0x8f1963ea,3,34),(0x111637fec,3,35),(0xc240f752,3,53),(0x4405aed2,3,57),(0x966bad0b,3,59),(0x5a834,4,4),(0xb5427,4,5),(0xb556a,4,6),(0xb4e7b,4,7),(0xb569f,4,8),(0xb51fa,4,9),(0xb5358,4,10),(0xb5a98,4,11),(0xb52fb,4,12),(0x5a6c6,5,5),(0xb5550,5,6),(0xb55ba,5,7),(0xb59cf,5,8),(0xb4fe1,5,9),(0xb533b,5,10),(0xb565f,5,11),(0xb530f,5,12),(0x5a98d,6,6),(0xb55e7,6,7),(0xb4f69,6,8),(0xb5717,6,9),(0xb5548,6,10),(0xb4d60,6,11),(0xb516f,6,12),(0x5aa89,7,7),(0xb4f53,7,8),(0xb5906,7,9),(0xb58cf,7,10),(0xb557d,7,11),(0xb51f0,7,12),(0x5ab1c,8,8),(0xb5356,8,9),(0xb4f1e,8,10),(0xb4cfe,8,11),(0xb5378,8,12),(0x5aafe,9,9),(0xb56c5,9,10),(0xb5371,9,11),(0xb50d2,9,12),(0x5aa14,10,10),(0xb51a2,10,11),(0xb579b,10,12),(0x5a461,11,11),(0xb5683,11,12),(0x98c2fcac,11,36),(0x5aa83,12,12),(0x4642819,12,35),(0x134c0ac,13,58),(0x1659ece8,18,36),(0xb3de075,18,53),(0xab1377e,23,34),(0xa887ebc,24,35),(0x1696d5b9,24,36),(0x9bc6818,28,36),(0x2b4e511e,29,36),(0x60af9a87,32,36),(0xde3a316,33,36),(0xab6a9ca1,34,35),(0x20e7e988,34,43),(0x8de5222,34,45),(0x2b406fd5,34,51),(0x3baa0953,34,53),(0xd3f7bee,34,58),(0x1b8730520,34,59),(0x307b95d1,35,50),(0x14f8d5bf,35,51),(0xeba8050e,35,54),(0x2a92e652,35,56),(0x9789b8c,35,59),(0x25b571d,36,40),(0x109984b8a,36,50),(0x1fb54c8e,36,56),(0x1bf28e0a,36,59),(0xa573a9,40,43),(0x6d71f2,40,50),(0x1f56d88,40,51),(0x12bf8f1,40,55),(0x38a56a,40,56),(0x1cecdb4,40,57),(0x2fca054,40,58),(0x1fc218a,43,46),(0x5dd381e,43,55),(0x712c245,43,58),(0xdae213a,43,59),(0x1598afd7,44,55),(0x53ec800,45,55),(0x2eccccc0,45,56),(0xd4a2d0,45,58),(0x24ee066f,46,53),(0xb829424,46,55),(0x152f84c,50,55),(0x206ccb83,50,57),(0x2961fcdc,50,58),(0xf98919c,51,55),(0x226b1e20,51,57),(0x33c4c5b3,51,58),(0x55cb68f,51,59),(0x1c73f6bf,53,53),(0x3b20978c,54,57),(0xb645a1b,54,58),(0x729479b,55,58),(0x17c2f3c,55,59),(0x1395ec8,56,57),(0x492aab0,56,58),(0x3d549559,57,58),(0x2b293f4a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28d7f,![21,-16,28,2,-4,-7,-6,-18,-2,-2,15,40,-3]),(0x40237,![6,9,14,29,22,-16,-28,14,-21,-21,22,16,40]),(0x8a22c,![25,-14,-30,-20,-6,-12,-2,40,7,7,23,-7,5]),(0x3a109,![11,-22,6,-30,-32,22,15,-40,19,14,10,28,-27]),(0x3161b,![27,8,23,40,1,3,-7,-17,-12,-19,-3,27,-5]),(0x44669,![40,8,-11,-7,-1,-30,3,14,10,-6,28,-12,-25]),(0x23e29,![21,7,15,-19,14,36,-27,-17,-36,10,9,-40,-9]),(0x64a97,![8,-5,7,-7,-11,0,8,-18,12,8,-20,40,-28]),(0x143f90,![14,4,40,27,2,-16,-26,1,0,-10,1,3,-2]),(0x423b3,![29,-12,14,11,-31,3,23,-17,4,-2,3,40,-27]),(0x3566d,![40,-11,7,-5,18,-26,-23,32,-2,-26,38,17,16]),(0x892a3,![23,7,-23,-40,6,-1,7,-15,7,9,10,-13,-16]),(69144,![22,2,6,8,14,15,-21,-28,40,-24,-27,-3,14])]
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
theorem conclusion : AffineWireTree.Solves t18099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18099

namespace W113Vega13.C00.N18102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f0cb8d2d11b1263cc02d4,0x111021000011,[.raw 2 0x357dff5 8 0x137020004013b02]⟩,⟨2,0x1ac43c7fc9d78a07836516,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x212f0dc1f2619a332b4482,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020130020c04]⟩,⟨2,0x180bc1a5bb4faaf4f74c20,0x111001020011,[.raw 2 0x357dff5 6 0x13002013b02]⟩,⟨2,0xa4ea9a7c234a95c0eef8e,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13a0201350130012e020c08]⟩,⟨2,0x1b286289a4e5a68e1e437c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020137020004]⟩,⟨2,0x515e87d0f14dcbfba45f2,0x1000110121100,[.raw 2 0x1fd775f 6 0x13b02013002]⟩,⟨2,0xa7d9dc47a6b65e5c88b90,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x19e7a2772f79aee0e6d4f0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x21e09dc8c11ba31245c56,0x110101011020,[.raw 2 0x35ddd7f 12 0x1380135013306012e020c04]⟩,⟨2,0x7437539e7ace6b7d39306,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1ad39056fa4b0b3e6b2d36,0x110110001120,[.raw 2 0x35d7f5f 12 0x1380201350133012e020c08]⟩,⟨2,0x8075f029b20a1419f5e8c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xdd421912dbb456b60fb42,0x110101211000,[.raw 2 0x35ddd7f 29 0x53c0a3a0f380a3728351e33052e01280a241e220c203c17012e020c04]⟩,⟨2,0xab452ff8101349aa90588,0x1011010000211,[.raw 2 0x1d77ff5 13 0x13202013c013b0134012c0209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18102.length) := [(0x7d955857cbaa50ff4b37c,13,13),(0x194e3c39887a1f24564e38,13,45),(0x55db76600c9397b8f1abe2,13,60),(0x42e8785bf2ab9d1887a606,14,60),(0x1693a3b18b376b0cea87144,15,36),(0x1ef9834ab78aad3f6a4aae,15,60),(0x4405a34ab6593277f31b0,16,50),(0xa3bbf87c808dc2ebb9f7e4,16,60),(0x4237cecc0b4f1b92f8c92,17,55),(0xb570fab22b2252e0d33e0,18,29),(0x3918d0feb7d6fed0f84344,18,34),(0x6b664278476f25503c22e8,18,47),(0x27665b4958093309288c7b,18,49),(0x3fefdc5fefecf19444c02c,18,51),(0x3bcedd8f9866981a04cc06,18,53),(0x3be3ad33f8baa6fb252361,18,54),(0x44f143350f823825ffb1b,18,56),(0x1a1af1ed56f5ef85d190c7,18,60),(0x26a20a1cbba8660ae6154,21,46),(0x15b57b572d20507a9c1796,21,55),(0x7d6e03995c892dbb3de288,24,36),(0x1279255c7f0b75a0e3006e,24,51),(0x15c6198dfc636490221de8,24,56),(0x6d72d42759070e936c298c,25,35),(0x1694998629ba071df295a4,25,46),(0x2ab1a899554e5f4b8d59ac,25,50),(0x537e525541c21043b29be,25,57),(0x23917d69ff8d43237ee50c,26,34),(0x4d75d1df6371fe1406d2ca,26,59),(0x1b8d4bcfcd2e1134dd88e4,26,60),(0x4a8e0e6fcc78ce043ab4f2,27,60),(0xa8044a1c7d95fbf0721e5c,28,36),(0x115acf61dbc0c2317f1192,28,60),(0xd83e6c27f6639d2cc41c50,29,36),(0x3a435bbfd1400d023d9474,29,51),(0x3bfb4ed0045d4384bdcff2,29,53),(0x210457606d414155e8bc38,30,34),(0x2d826bd1c997ab25f1fba2,30,60),(0x32dfe2816625f2475d6df8,31,34),(0x791a7830e9295e983afe80,31,51),(0x2ddf726522a7f7bbcfdf8e,31,60),(0x582c6983c133f21ea4bb28,32,36),(0x1309db12daf7fffaeae05c,33,34),(0x4ff8be42f79004fa624c8,34,39),(0x9ffd8802e0d740f563e4a,35,40),(0x418192d889035b60b5f2e,35,55),(0xc725102936d9dd33cd7e6c,35,57),(0x6d76de2736286c3a6f0e6,36,38),(0x363977f7818679dc5a21e,36,40),(0x68edfb2ece8f68f996814,36,42),(0x295d0ed66e564ff3b6723,39,46),(0x116fdd0132703b58fccca,39,47),(0x300ced5934929da56b07,39,55),(0x365443f4cef35f9ebd68,39,60),(0x4cb835db4dd36d5dfdff,40,40),(0x5b8f6c8961a3b6a106bb,40,51),(0x1d5f017051f1f97f06be9,40,57),(0x2c2a0564fa2936aa9d3d6,40,59),(0xb0535c408b2ac59bba660,40,60),(0xb061976e31352ab47e24,42,43),(0x3c938bbea3edc7bdee22f,42,46),(0x6e43773f5728bbfe2b0c26,43,50),(0x54190c01a876ba150099fc,43,55),(0x915f305fba9d0fa7a22da,43,58),(0x2741dad877ea47145d9b2d,44,51),(0x2116799f306caaa871d07d,46,46),(0x35e71d63612524e2ebe8,47,54),(0xa559330840401a3d303c81,47,58),(0x2ed3dfc0ebcca48785fdf4,49,54),(0x5aa539e4f0d6dc49839bd4,49,55),(0xa73de3fbf5d7163fdbab9,50,57),(0x986c22dee0da6af7977cc7,50,59),(0xb40a82647da1bca5733530,54,54),(0x77837f264ccc0b9c565ed,56,60),(0x4b64ca708be92f6bdbfd2b,57,57),(0xbe346a64f5b858845dd183,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18102

namespace W113Vega13.C00.N18105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3d253449813364b02,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602013c0203020006]⟩,⟨2,0x11eeed17be76409f2c,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x19f8f6b2cc981e97cc,0x110101000021,[.raw 2 0x35ddffd 21 0x13e020537053605350533052f061a0218020f0f11]⟩,⟨2,0x15bf56168aea11fdc4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4913ec0d6ce0e0ba,0x110021000111,[.raw 2 0x35fdfd5 8 0x12d02013c020304]⟩,⟨2,0x3bc7f1d456442b902,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x2de42c509408dde9a,0x111001020011,[.raw 2 0x357dff5 6 0x13002013b02]⟩,⟨2,0x18c6f752f494741ecc,0x111021000011,[.raw 2 0x357dff5 8 0x137020004013b02]⟩,⟨2,0xa3c450a89e3d9f758,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x1753d3f484e9ab1862,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xe8275e3e2bb51556,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1254adba408b535c32,0x110101211000,[.raw 2 0x35ddd7f 36 0x143e233a0a393c3805376e350f345a330328282346222220021901be1b01350132012e06]⟩,⟨2,0xd1bf448bc67761914,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6734e878c8fa2b6e0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x25439a8786da6d75a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x9fde696e8827e8e04,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020137020004]⟩,⟨2,0xe201c70b5c9c08a,0x1000110121100,[.raw 2 0x1fd775f 6 0x13b02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18105.length) := [(0x64231f3c58490ceafc,3,15),(0x738e065caef795870,3,16),(0x77936b559b357bd01c,3,26),(0x4d445ec339c6144688,3,33),(0x61fd967d3abb0bdec,3,40),(0x48dddc557b1d78370,12,16),(0x3154d82cb8498bd78,13,13),(0x1b098659668cea1fc2,13,43),(0x2355c207efac8eb9f6,13,45),(0x7af8d519bcd8b8ba8,13,50),(0x1e0df36cf21ff1e602,13,51),(0x1d319286d08c7bf9c0,14,56),(0x7e93683d53d8e8e8e,14,57),(0xfa4a43ec187b1daec,15,33),(0x2fd0ae56ad7ea526da,15,45),(0x3296ca76a135972d96,15,50),(0x308f1c11ee349f1180,15,53),(0x3785b3ecbbffd95c60,15,59),(0x1c94885810d73f83a,16,50),(0x12483ed39c76b1baf0,17,35),(0x2f70da80e9c7fe630,17,47),(0x412cfc061162583f3e,17,53),(0x39fc5918a81539fc0,17,55),(0x2c50ca4491a4b86de,18,47),(0x498ef306b796d6a72,18,53),(0x1af10ed4cb82dba370,18,55),(0x3994731eafcbdcf20,20,62),(0x4531bff692a28cbe70,22,35),(0x15f73bd4985e488514,22,53),(0x15392ac60b8cfa49ee,23,55),(0x2c40ae808f89a7883e,23,62),(0x9b61e0ffadfd104f8,24,24),(0xeca4975e3c6b2232e,24,58),(0x29069f2b42ea4d4a28,24,60),(0x20014827c5f639ecbe,25,50),(0x35c4672cfa1163724,25,55),(0x8fb1ce23154e9a0f4c,26,35),(0x7f07a83857fc69a8a,27,62),(0x2935ba6778fd01e004,28,53),(0x14783b3e3d3023537a,29,57),(0x713c1d162379530b74,31,35),(0x26c760b217ed0eb176,31,50),(0xcd6cb45c923347d86,31,51),(0x2de0476a23da558e68,32,34),(0x28877a2329d0034200,32,57),(0x11fbdf2974d99f6276,33,56),(0x18abdcb79aaed71314,33,57),(0x6f136dc84ee33b1e66,33,62),(0x35dbaad85a7ea8c12,35,38),(0x274ee1ecd67550a9a,35,39),(0x303813b358ee6dd0f,38,58),(0x65bf0d6f1b7848c03,38,62),(0x31138f20ce34e885e,39,57),(0x178bb4ea50f9992e9,39,62),(0x1e3b544fabdbcac5,40,40),(0x24b36c54e97b77a52,40,51),(0x1405888686d2a0551,40,59),(0x32c15259cfcda95b7,40,62),(0x12223c162e012de6f,41,51),(0x2dbb9eabaf518246e,41,62),(0x363cc9b6f4e3df3fe,42,62),(0x6cef0e452dd0b0989,43,60),(0x4678cb19ecc3829d13,44,51),(0x11690507c1b7e09ac,44,58),(0x410e46a9cff696419,45,51),(0x158ac090051c571252,45,56),(0x4f84e0d88af13eac83,45,61),(0xa2df0b30a8a8f5c6f2,48,53),(0x12365dea69d1f525d2,49,55),(0x169367b09767c1f933,50,59),(0x2a8dfb785f79a63196,51,60),(0x189dd7fd789334f00c,54,54),(0x16539fb3e0f433767d,57,61),(0x4ffc03f969456c5f05,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18105

namespace W113Vega13.C00.N18106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,10198,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x29f60,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,66226,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602013c0203020006]⟩,⟨2,0x30bde,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013e020004]⟩,⟨2,1360,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1c266,0x20110101100,[.raw 2 0x3fd775f 10 0x13a0201350132013006]⟩,⟨2,10075,0x111001020011,[.raw 2 0x357dff5 6 0x13002013b02]⟩,⟨2,48525,0x111021000011,[.raw 2 0x357dff5 8 0x137020004013b02]⟩,⟨2,49306,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,72527,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,86140,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,83497,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020137020004]⟩,⟨2,85327,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18106.length) := [(1467,0,0),(2600,0,1),(2718,0,2),(2351,0,3),(2615,0,4),(2340,0,5),(2426,0,6),(2058,0,7),(2651,0,8),(2132,0,9),(2502,0,10),(2658,0,11),(2303,0,12),(0x8193f7,0,34),(31489,0,40),(0x11643f,0,55),(1337,1,1),(2602,1,2),(2491,1,3),(2667,1,4),(2258,1,5),(2420,1,6),(2400,1,7),(2288,1,8),(2325,1,9),(2560,1,10),(2462,1,11),(2767,1,12),(1490,2,2),(3015,2,3),(2073,2,4),(2519,2,5),(2194,2,6),(2308,2,7),(2633,2,8),(2163,2,9),(2552,2,10),(2622,2,11),(2305,2,12),(1812,3,3),(1848,3,4),(2697,3,5),(1994,3,6),(2781,3,7),(2479,3,8),(2233,3,9),(2483,3,10),(2557,3,11),(2578,3,12),(0x4c0874,3,35),(66363,3,53),(17962,3,57),(0x43604,3,58),(0x213bcc,3,59),(0x9fba6,3,62),(961,4,4),(2585,4,5),(2920,4,6),(1921,4,7),(2801,4,8),(2641,4,9),(2185,4,10),(2277,4,11),(2408,4,12),(1250,5,5),(2288,5,6),(2659,5,7),(2410,5,8),(2446,5,9),(2532,5,10),(2553,5,11),(2241,5,12),(1301,6,6),(2446,6,7),(2316,6,8),(2553,6,9),(2492,6,10),(2419,6,11),(2500,6,12),(1517,7,7),(2277,7,8),(2671,7,9),(2388,7,10),(2264,7,11),(2893,7,12),(1313,8,8),(2272,8,9),(2546,8,10),(2643,8,11),(2035,8,12),(1361,9,9),(2401,9,10),(2358,9,11),(2475,9,12),(1209,10,10),(2412,10,11),(2427,10,12),(1290,11,11),(2299,11,12),(1812,12,12),(3662,12,46),(51657,13,50),(0x39deb,18,34),(29578,18,35),(0x458cf,18,36),(0x299ba,18,53),(0x1c3bb,18,57),(0x1cc41,24,35),(0x20da0,24,53),(85709,25,50),(22286,25,55),(2375,26,40),(0x5b969,26,50),(0x21978,31,53),(0x1a7340,32,36),(0x2e29c,33,53),(0x27019,34,43),(0xe89c0,34,44),(0xb75e8,34,58),(0x553197,34,62),(0xfee18,35,36),(65925,35,46),(0x1bbca1,35,47),(0x30e8c,35,49),(0x15f267,35,54),(0x12efed,35,55),(0xb5c5d,35,58),(0x2538e4,36,50),(0x8082f,36,58),(0x5ef35,36,62),(15223,40,50),(3085,40,51),(7602,43,46),(11849,43,60),(0x568b0,43,61),(0x2bdae,45,50),(0x2998a,45,55),(0x826dd,45,56),(3255,46,51),(0x5e007,46,53),(0x539df,46,54),(0x22b0a,46,58),(0xcba1c,47,53),(0x21114,47,57),(0x4baa7,47,58),(0x60e85,48,57),(0x40a85,50,56),(0x85ba8,50,57),(0x4d3a0,51,53),(0x25f66,51,55),(0x8b4db,51,57),(60577,51,58),(0x457b2,53,53),(24742,53,54),(0xe883e,53,55),(0x79fc2,54,57),(0x3b7cf,54,58),(0x230a9,56,57),(0x2173d,56,62),(0x816c9,57,61),(0x425b8,58,58),(44312,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(588,![4,-1,9,5,40,-16,-12,7,-13,-13,12,6,8]),(654,![4,23,40,36,-12,2,-18,-33,2,-5,-8,16,-3]),(687,![8,2,2,7,-17,-3,-1,21,-6,-1,-6,8,40]),(935,![11,19,10,9,26,-21,-7,1,-15,-20,10,0,40]),(26781,![4,-2,-3,2,0,-1,2,3,-1,0,2,2,0]),(863,![5,3,-20,-40,18,-10,17,-13,-2,9,-2,-3,2]),(472,![40,0,25,-3,13,-5,-7,-34,24,-27,6,20,-34])]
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
theorem conclusion : AffineWireTree.Solves t18106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18106

namespace W113Vega13.C00.N18107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,58320,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020c04013a0135013006]⟩,⟨2,36628,0x1001010100121,[.raw 2 0x1f777dd 12 0x12e020c0401380135013306]⟩,⟨2,0x2d0b3,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020137020004]⟩,⟨2,0x1995f,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602013c0203020006]⟩,⟨2,0x1b896,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,58163,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2913a,0x111021000011,[.raw 2 0x357dff5 8 0x137020004013b02]⟩,⟨2,7511,0x111012000011,[.raw 2 0x3577ff5 10 0x137020004013d020204]⟩,⟨2,10286,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020130020c04]⟩,⟨2,13984,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020c04013002]⟩,⟨2,0x2101a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,11850,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,36382,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13d0202040137020004]⟩,⟨2,27172,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,24181,0x110101011020,[.raw 2 0x35ddd7f 12 0x1380135013306012e020c04]⟩,⟨2,9992,0x110101211000,[.raw 2 0x35ddd7f 12 0x13a0135013006012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18107.length) := [(2894,0,0),(6951,0,1),(6208,0,2),(5671,0,3),(7176,0,4),(6387,0,5),(7949,0,6),(6860,0,7),(6118,0,8),(7412,0,9),(6933,0,10),(6968,0,11),(6948,0,12),(0x94f5d,0,34),(0xa03b2,0,55),(0x94658,0,60),(3143,1,1),(6685,1,2),(6806,1,3),(6911,1,4),(6824,1,5),(6895,1,6),(7459,1,7),(6880,1,8),(6781,1,9),(6980,1,10),(6685,1,11),(6601,1,12),(3194,2,2),(6093,2,3),(7092,2,4),(6598,2,5),(7535,2,6),(7130,2,7),(6470,2,8),(7267,2,9),(6813,2,10),(6742,2,11),(6638,2,12),(0x235c7b,2,34),(0x982a6,2,56),(2802,3,3),(7273,3,4),(6419,3,5),(8011,3,6),(7031,3,7),(6174,3,8),(7570,3,9),(6758,3,10),(6733,3,11),(6655,3,12),(0x75781,3,50),(0x1bd15e,3,53),(0x8c1c1,3,56),(0xb08a4,3,57),(0xa154e,3,58),(0x1976ba,3,59),(0x18ce9d,3,61),(3373,4,4),(7006,4,5),(6594,4,6),(6762,4,7),(6979,4,8),(6613,4,9),(6971,4,10),(7038,4,11),(7074,4,12),(3370,5,5),(7292,5,6),(6930,5,7),(6605,5,8),(7140,5,9),(6800,5,10),(6782,5,11),(6811,5,12),(2832,6,6),(6785,6,7),(7805,6,8),(6464,6,9),(6585,6,10),(6560,6,11),(6525,6,12),(3093,7,7),(6787,7,8),(6726,7,9),(6933,7,10),(7280,7,11),(7404,7,12),(2948,8,8),(6785,8,9),(7488,8,10),(7596,8,11),(7776,8,12),(3023,9,9),(7503,9,10),(7566,9,11),(7810,9,12),(3042,10,10),(5999,10,11),(5683,10,12),(2866,11,11),(5352,11,12),(2442,12,12),(0xffd5d,12,51),(6209,13,54),(61374,14,34),(0x1b4f9,15,34),(0x5ac6f,15,61),(0x2f5aa,17,34),(0x4d4c7,17,61),(0xe38eb,18,35),(0x1c000,18,46),(0x18b0b,18,55),(0x296b3,18,61),(37560,22,61),(0xbe6d2,24,34),(0x8d173,24,36),(0xa4a91,24,61),(0x3b60a,26,50),(0x25095,26,61),(2644,29,51),(0x8eb45,32,34),(0x464da,32,36),(54261,32,56),(0x395b2,32,61),(0x5678f,33,36),(0x1d62d,34,35),(0x55f64,34,44),(0x22430,34,58),(0x289e22,34,59),(0x10a2d5,34,61),(25650,35,35),(11646,35,40),(0x1f4ae7,35,47),(0x289a53,35,50),(0x1e4115,35,55),(0x30be5,35,61),(0x1087e2,36,44),(0x186387,36,51),(5556,40,51),(0x2145a,46,47),(0x38512,46,50),(0x30c00,46,54),(0x40e3b,46,58),(0x70eb7,48,53),(81219,50,53),(0x2926e,50,55),(0x75826,50,56),(0xe8e20,50,59),(0xba365,50,61),(0x22438,51,53),(17593,51,54),(0x24bbc,51,55),(0x32ae8,51,60),(0x64806,51,61),(60502,54,55),(0x10e09a,54,57),(95809,54,60),(0x921b2,56,59),(0x1bc27,58,58),(0x5c182,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23401,![0,0,1,0,4,-2,-1,0,0,-1,0,0,0]),(969,![10,-40,-9,3,1,1,2,39,-5,-14,17,-2,-2]),(42014,![2,1,2,3,-1,1,-1,-1,-1,-3,2,3,4]),(732,![17,5,17,26,-10,10,-13,-13,-5,-29,22,29,40]),(240,![35,-2,19,34,-7,13,-40,3,38,-3,-20,-24,-31])]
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
theorem conclusion : AffineWireTree.Solves t18107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18107

namespace W113Vega13.C00.N18108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4df83bfd8671da9e436,0x110201000011,[.raw 2 0x35fdff5 24 0x13b022404012a01290128012701261421141a461801af11]⟩,⟨2,0x25aee5e7a41a0c39ed6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x730c33c113286052ba0,0x110101000021,[.raw 2 0x35ddffd 23 0x13b0224040539053505330530052f041a041802100f11]⟩,⟨2,0x83e0ac01fc0fccef94,0x110012000110,[.raw 2 0x35f7fd7 8 0x139020131020004]⟩,⟨2,0xf28064ad0678a9df5e,0x1001010111120,[.raw 2 0x1f7755f 23 0x539053505330530052f041a041802100f11013b022404]⟩,⟨2,0xda62177701436d6028,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2edbb12dd116b58078,0x110101011020,[.raw 2 0x35ddd7f 12 0x1380135013306012e020c04]⟩,⟨2,0x3939324ac896e7dc216,0x112001000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2d135b0e06350565c14,0x111001000021,[.raw 2 0x357dffd 25 0x13b020539053805360a350a331e24081a0219061804101915]⟩,⟨2,0x28bdadb7bdf8b92bdaa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8080f16af33fe23900,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3c5a9aefee8413a86,0x1001210110100,[.raw 2 0x1f775df 41 0x643b3237193301fa3202932c0329022801fa24019622141901dc18140d640c03db1b013b0224020306]⟩,⟨2,0xdf613636ff97c30e3c,0x110101211000,[.raw 2 0x35ddd7f 29 0xf3b193a0a39283855353c330a2e02283222162002197317012e020c04]⟩,⟨2,0x97e244212d097cf59c,0x1010200111,[.raw 2 0x3f77fd5 23 0x12e02053b053a23351e3301280a200a10020f3c0c3c13]⟩,⟨2,0x93f61b2ba893cfb68a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x249f9e2f5365e71ce40,0x11010200110,[.raw 2 0x3d77fd7 29 0xa3a05390f370f360f330a320a2e1e231e220818021428170135020004]⟩,⟨2,0xb6cb2a593f9725d97a,0x1000110111120,[.raw 2 0x1fd755f 25 0x539053805360a350a331e24081a0219061804101915013b02]⟩,⟨2,0x2aba2077db7091a1b6,0x20110111100,[.raw 2 0x3fd755f 10 0x13a020404013b020c04]⟩,⟨2,0x19a4664c041df3aa10a,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013a020c04]⟩,⟨2,0x3d218b5c9c6ee567e6,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x28adb8d1c9415cf448a,0x110011000120,[.raw 2 0x35f5fdf 23 0x13902143b053505331e240a22041a06180a0c0a030a13]⟩,⟨2,0x6e178b8a72500e4f14,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x53160a782dc22fa274,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18108.length) := [(0xdf9c1b0b01d171781e,0,40),(0x16f1701910effca9f54,3,26),(0x58dd84baf32806ad7c,3,40),(0x14f45c74e9edc81be68,3,41),(0xf01aaab3c0ea283e0,13,40),(0x556906c7daa77676338,13,43),(0xd382cbd02f05d9d0c8,15,22),(0x1040a313d4d193fecc8,15,33),(0x1377174661e4702d2ba4,15,45),(0x64dd429e66d1b516a1a,15,53),(0x7acebb4312dd42d8ae8,16,50),(0x4a18640a24471f7b240,16,53),(0x9a557c7f87cbbbe0a38,17,53),(0xcf4c2c124828764254,17,59),(0x3d524bf9ef3deea94d4,20,53),(0x7b1a67ffca4baa15582,20,57),(0x502713aa52851da6c32,20,58),(0x40cddede8cc622d602c,22,26),(0x23bd587b43b7b45f578,22,35),(0x1268d17cc9732d2b6,22,45),(0xf003f220ad96f130a6,23,55),(0x3e50c7a1a7a4e66acae,23,59),(0x8611b770fdc099e3be4,24,24),(0x302c50cf21b528d8bf4,24,25),(0x350a52693339b307ce0,24,49),(0x2275bc306ffa5f52ab04,26,35),(0x11bfb2714685bc3a2d52,26,45),(0x9f564b07991c59f6282,26,53),(0xedf0554e65797267e3e,26,59),(0x3cd9ba7aa3d730da286,27,59),(0xab7dc02941502916b2a,28,53),(0x413d9182485a6a87c7c,29,51),(0x256bbad3cf11cd4266c,29,53),(0x523259b70f9d5189ce,29,57),(0x556906c7daa77676338,31,51),(0x108c204aa3212afce04,31,59),(0x710060105230e825e5c,32,34),(0x22417cc01eec7401804,32,58),(0x1c529c77948f60baec0,33,33),(0xbceb03ea4d729332868,33,35),(0x4d24825428cdab26414,33,45),(0x710619f02b2ab19c4e0,33,53),(0x8f117071164ed9099b4,33,56),(0x171bacf6ad08a76b020,33,57),(0x41b411104d319e43c2c,33,59),(0x194bf7d0966751f2856,35,38),(0x1d06f11b4b95e4a69fa,36,38),(0x2243409a3da9dde90ba,36,40),(0x4f6ec9a9b78e45fc5b0,36,42),(0x8af0e83e74f93a6b6,38,51),(0x445d44a18ac14988a7,38,53),(0x421fb5ab74ddc2b8e,38,58),(0xac6e008632789553ba,38,59),(0x275de85a423710f3f1,39,59),(0x542b5dea8ef71c33,40,40),(0x3d49eaf0362dbfe7a1,40,43),(0xafc622dcb1bc9efc8,40,50),(0x146db9cc2443662994,40,51),(0xd17ad8661c3d7fdb6,41,50),(0x14e5971c08d358aa64a,41,51),(0xc3abae4867f37d01a,41,53),(0x4932c5b6882097d85,41,58),(0x53aa43d5de15e7b777,42,53),(0x106fe0b84a2a5e201de,42,57),(0x3a29ad2915830cd6bd,42,58),(0x25ceb5c88704d6aff90,42,59),(0x5a2e5391323135cb48e,51,55),(0xbc3c08f23cb49b3daa1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18108

namespace W113Vega13.C00.N18111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3dde801487fa89fc7cff6,0x111002000011,[.raw 2 0x357fff5 25 0x13b02053a0a3505330f2d0a240a23081802170a0c0a030f15]⟩,⟨2,0x3cc42e69ba5902c003434,0x121001000011,[.raw 2 0x377dff5 23 0x13b02053a053305320a240a2302180217060f0a030f13]⟩,⟨2,0x4cafd11bdafdfbd646656,0x112001000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x3cb7469636e45f8cdc550,0x110201000110,[.raw 2 0x35fdfd7 8 0x136020139020704]⟩,⟨2,0x24fdd30d273398faa427c,0x110201000011,[.raw 2 0x35fdff5 24 0x13b022404012a01290128012701261421141a461801af11]⟩,⟨2,0x44189d2dd187689763f8,0x110201001011,[.raw 2 0x35fdf75 41 0x13b0224020306643b193a193701e13201fa2c0329022801c824019622141901d2181e0d320c03c21b]⟩,⟨2,0xcafd36bb0aaa7650c09a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x738ce1ed6fc8cc93bba90,0x110101000021,[.raw 2 0x35ddffd 23 0x13b0224040537053605350533052f061a0218020f0f11]⟩,⟨2,0x339f48b26e2090060293e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02013902]⟩,⟨2,0xa4878c069c5d193ae72,0x110211000110,[.raw 2 0x35f5fd7 32 0x693a69386e37052d692c022a7824281f14191618140f160e140d02c01b013902]⟩,⟨2,0x1207ed7c90b57df458188,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x165a62e8369d7424247ca,0x110101011020,[.raw 2 0x35ddd7f 12 0x1380135013306012e020c04]⟩,⟨2,0x6cbddc47dc4f22959baa,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0xbe75ea4761e9b3c2a46a,0x1020110111100,[.raw 2 0x1fd755f 23 0x53a053305320a240a2302180217060f0a030f13013b02]⟩,⟨2,0x2859430595dc1c7b83076,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x284f4947059f7cef9d51c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x19560414c560420266b42,0x1010200111,[.raw 2 0x3f77fd5 27 0x12e020f3b193a41351933012804200a1604120410100f040d4b17]⟩,⟨2,0x558b73c4c313ddfa1d92,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x19176370501d900ffc5b0,0x110210001110,[.raw 2 0x35f7f57 10 0x138020139012c012b06]⟩,⟨2,0x586d4f0c4113f3b1fd50,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18111.length) := [(0x4162068cfff023272424,3,38),(0x25e0e53817398574376c2,3,39),(0x41b71c8efd066f1aa6050,13,13),(0x27d176696b99da8d29cac,13,26),(0x145b249d7a0079d67eddc,13,33),(0x1d0bf518c894b0ec14df8,13,51),(0x2aed5e0a30a8ee2672c4,14,55),(0x2083e8004fa94f2a29e6,14,59),(0x301d4494f0139a0ece748,15,22),(0x62829368ec6c03430c14,15,26),(0x44ac2675d9c4891b1930,15,33),(0x17b11b2a537302fab1b008,15,36),(0xa717e3f4281da3dd33910,15,45),(0xe2abdb9faad072f451cf6,15,53),(0x45b9aa2b5bd6006a551b0,16,35),(0xb448d27b0ba66d8ad6e30,16,45),(0x6ef4cd9221034ea49b534,16,50),(0x25d7646921fe468befabc,16,53),(0xc01ab80824f6e6c7507ac,17,53),(0x278d9ea5db3962f84880,18,51),(0x6b0b5b6f195b869cb7d8,19,51),(0x65823fdadb165ab27baba,19,59),(0x577d76cfed79dce58fa44,22,35),(0xa14c2586c6d1a2fdb95be,22,45),(0x9c35943958b762cfd737a,22,53),(0x209a5f20722e788067678,23,24),(0x1ddbf80d2959bf3c8630,23,40),(0x368fbb1036fab379b5c76,23,55),(0x35a2e12a2de287d833294,24,24),(0x2d346d3b690348a76f3b8,24,55),(0x8494962cab0ce7aa1a61e,24,58),(0x29fdccc78a51a40d73e8,25,50),(0x3c3f8f8437ed40e2663be,25,57),(0x2db2ef823b877e0145cc04,26,35),(0x63258a69e2fa58dcf2c1c,26,45),(0xb5091d56b70c896fb7ae,28,45),(0x2a9e52d40e65e1813deca,29,45),(0x5ab258147610bb68eb4a0,29,53),(0x6891940bac403adefc8a6,29,58),(0x61b6da7bb73133e9c972e,31,51),(0x822d60d49225699d1e82c,32,34),(0xeb2c64f2e283d86b2f2a,32,53),(0x6110a5a65c203d21ea40,32,56),(0x2f705ed70993dccbc77fc,33,33),(0xa07762e0ca0bd45f18708,33,34),(0x6b930f14673a2504e71d4,33,35),(0xc405d67448f3226c76144,33,45),(0xe7257f6ad9e589c59d836,33,53),(0x7f303a6a11c499694376a,33,56),(0x4d4009d81da66f1f88a92,33,59),(0x2886032a54b89877028e8,35,38),(0x13363a57aeecb862d56a6,35,39),(0x457a1806fad332dc28c10,36,38),(0x18d31a616b72444a203f4,36,40),(0x1cc467fe7897ce1c5ea0,36,41),(0xf75edb38ba1598ac2060,36,42),(0x115ec9b6e7176cdac068,38,53),(0x5f87d48064c96eb8bfb8,38,55),(0x430d2bec816e9547946d,38,59),(0x70fabfb5c365ed0053fa,39,58),(0x31427387d7ce3d5ef5bd,39,59),(0xa964345e2f2bf2acfb1,40,40),(0x255bcc52c3979a4a4fa3,40,46),(0xe2020b4d2be83cdbc5c6,40,51),(0x14698ad6af06ef4fa3a3d,40,57),(0xee388095256f9e768f7a,41,45),(0x140dd0a1cc65ac2b1f31d,41,53),(0x1aecf77e3cc08f95fc4b9,41,58),(0xf50cfaf3e6678747faa1,41,59),(0x7d9cd5f7e130f53f846a,42,45),(0x10f1a24a733bc426864a6,42,59)]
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
theorem conclusion : AffineWireTree.Solves t18111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18111

namespace W113Vega13.C00.N18113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20e6e,0x110201000110,[.raw 2 0x35fdfd7 8 0x136020139020704]⟩,⟨2,0x3128f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020137020004]⟩,⟨2,5544,0x1100120111100,[.raw 2 0x17df55f 12 0x13b020b04013c0139013706]⟩,⟨2,41206,0x1001210111001,[.raw 2 0x1f7757d 8 0x139020704013602]⟩,⟨2,20561,0x1100102111100,[.raw 2 0x17df55f 12 0x135020204013c0139013706]⟩,⟨2,0x3e815,0x11021000011,[.raw 2 0x3d7dff5 12 0x13c0139013706013b020b04]⟩,⟨2,0x1ccbc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1e403,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,47719,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,50969,0x110101011020,[.raw 2 0x35ddd7f 12 0x1380135013306012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18113.length) := [(1094,0,0),(3912,0,1),(3982,0,2),(4142,0,3),(2938,0,4),(3634,0,5),(2776,0,6),(3309,0,7),(3655,0,8),(3469,0,9),(3449,0,10),(3813,0,11),(2871,0,12),(0x147306,0,51),(2062,1,1),(3814,1,2),(3600,1,3),(3310,1,4),(3368,1,5),(3336,1,6),(2613,1,7),(3155,1,8),(3041,1,9),(3741,1,10),(3545,1,11),(4489,1,12),(1711,2,2),(3116,2,3),(3512,2,4),(3304,2,5),(3724,2,6),(2705,2,7),(3244,2,8),(3386,2,9),(3411,2,10),(3345,2,11),(3951,2,12),(0x2971d0,2,34),(1510,3,3),(2968,3,4),(3463,3,5),(4156,3,6),(2527,3,7),(3299,3,8),(3688,3,9),(3381,3,10),(3151,3,11),(0x1be7a3,3,12),(0x126ec0,3,34),(0x1f4efb,3,35),(0x938ac,3,45),(0x2b2dc2,3,53),(0x2925e,3,54),(0x84aea,3,56),(0x24fe70,3,57),(0x1c0cd8,3,60),(2719,4,4),(2862,4,5),(2570,4,6),(4469,4,7),(3540,4,8),(3174,4,9),(2991,4,10),(3587,4,11),(2755,4,12),(0x2796c,4,57),(1791,5,5),(3756,5,6),(3089,5,7),(3394,5,8),(3540,5,9),(3499,5,10),(3290,5,11),(3551,5,12),(1541,6,6),(3729,6,7),(3468,6,8),(3348,6,9),(3691,6,10),(3611,6,11),(3311,6,12),(2119,7,7),(3732,7,8),(3882,7,9),(2758,7,10),(3113,7,11),(2182,7,12),(1680,8,8),(3378,8,9),(3428,8,10),(3338,8,11),(3436,8,12),(1616,9,9),(3630,9,10),(3419,9,11),(3574,9,12),(1698,10,10),(3400,10,11),(3440,10,12),(1662,11,11),(3645,11,12),(71723,11,33),(1702,12,12),(0x7de98,12,47),(0x338669,12,53),(0x9a09d,12,56),(21060,13,57),(0x532b2,14,35),(0x1c141,15,36),(0x2c018,15,53),(0x2a9d0,15,56),(0x5bef9,15,57),(0x782f8,18,46),(15504,18,55),(21129,24,36),(0x3c1ce,24,53),(0x4a5d6,24,57),(0x45f2c,24,60),(0x15e2a5,32,36),(0xb353f,32,53),(51936,32,56),(0x2324d,32,60),(0x51d58,33,34),(0x1a73c1,34,44),(0x1ef2a8,34,59),(0x1d0c90,35,35),(3889,35,38),(4686,35,39),(65889,35,40),(0x29fe0a,35,47),(0x319955,35,50),(0x1bf710,35,55),(0x21cfc7,35,57),(0x8351e,35,58),(7158,38,57),(19893,40,46),(5397,40,47),(33964,40,51),(1164,40,55),(1551,40,57),(60525,44,55),(0x46a32,46,54),(0x47b7a,46,55),(0x9db83,46,58),(0x5b1be,47,53),(0x68325,47,58),(94865,50,53),(0x1f2d0,50,56),(0x4d766,50,60),(53671,51,51),(0x235c2b,51,53),(88280,51,57),(0x14dfe9,51,58),(0x3f048,51,60),(0x124dc6,53,55),(0xce734,53,57),(0x5a98c,53,58),(0x36b04,55,57),(12879,55,58),(0x77455,55,60),(0x40793,56,58),(0x6392d,56,59),(0x631f1,56,60),(0x156f99,57,59),(25116,58,58),(0x9f384,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50604,![0,3,2,-1,4,-1,-2,-2,-1,-1,0,1,1]),(545,![2,31,17,-7,40,-15,-19,-17,-5,-13,-2,8,15]),(405,![7,23,11,15,-40,10,8,-38,-6,-1,13,3,25]),(715,![22,-21,6,19,0,3,-15,36,-12,-29,23,1,40]),(2212,![40,-8,-20,-26,11,-7,27,-13,-5,4,-3,-13,15])]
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
theorem conclusion : AffineWireTree.Solves t18113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18113

namespace W113Vega13.C00.N18116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x45102148804dd423456,0x110201000110,[.raw 2 0x35fdfd7 8 0x136020139020704]⟩,⟨2,0xa3093f8a3feafd00178,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0201390137012d06]⟩,⟨2,0x3bced24b8bca5b95e16,0x1000110121100,[.raw 2 0x1fd775f 6 0x13b02013002]⟩,⟨2,0x35c53f0a75e83c9318,0x1000210111100,[.raw 2 0x1ff755f 12 0x13b02023901370136012d08]⟩,⟨2,0x1835bd83bd10fa47058,0x1001210111000,[.raw 2 0x1f7757f 14 0x13b013901370601390136012d06]⟩,⟨2,0x249802ba6feae46a186,0x110210001110,[.raw 2 0x35f7f57 10 0x138020139012c012b06]⟩,⟨2,0x83e07f23e068db907a,0x110211000010,[.raw 2 0x35f5ff7 10 0x1370224040139020204]⟩,⟨2,0x8496d031e149edffa10,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1005acc1b39d3e78408,0x1020110101100,[.raw 2 0x1fd775f 10 0x13e013b012b06013002]⟩,⟨2,0x10fb37c4c150aaa4644,0x1001010100121,[.raw 2 0x1f777dd 14 0x1350132012e0601380135013306]⟩,⟨2,0x8efbc300629a27d30d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x413fbbc404ea9fb9b88,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2e45f0ac4f0eb61ad70,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x31dbcb4360d4d196d1c,0x110101211000,[.raw 2 0x35ddd7f 29 0x1e3e053d053b143819351e33052c0128042008192d1501350132012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18116.length) := [(0xbb8b6640bb81b507b2,3,40),(0x1a742449134ca77ce36a,13,53),(0x6229186f67afc569394,14,35),(0x75dc20f49ef9ce5545a,14,50),(0x1e07f60c44f05d6a80a,14,60),(0x8ca98e81769aac70b1c,14,61),(0x97d701880e32ac974ec,15,57),(0x22d05f5dbb6f03f1f8,15,61),(0x6bd17c6e5d590125a8c,16,50),(0xf1d1e9daafd374b1f6e,17,53),(0x10546edb448a63836d06,17,60),(0x149864e30413c27b0c18,17,62),(0x1d15685584e41cbfc528,18,35),(0x10302f6aa98240c3b784,18,51),(0x2e97a02c8ad3c354b00,19,58),(0x62a76e3e9e0109702ec,21,62),(0xf306fb659792d21815c,22,35),(0x7026489dce142389a8,22,50),(0x1382e71fd96e2c962e7a,22,61),(0x1c4d8feb4cdb66aca12,22,62),(0x26cf33646971cf148678,24,36),(0x2187a31b92f6efd67e,24,40),(0x7966be182a2cff96a34,24,46),(0x67380afa4d7f87b25ea,24,51),(0x51e8bc4685f9d5574d0,24,62),(0x5c832cd458bbddf9952,25,57),(0x234029f60933ce19cce,25,58),(0x150fde5d3088de63b1c,26,26),(0x1a7ec23c17f3d23e308,26,36),(0xe05ac7c43d43bf12f2c,26,45),(0x9a8b66a921f6b731212,26,53),(0xf349373e0727c4f7daa,26,62),(0xc82e024604a5096da50,27,62),(0xb10baa64a110a19b89c,28,62),(0xb9e6d08e72362d8f554,29,51),(0x951a56bd3714cf8f1b8,29,58),(0x970bd128a5f2eee564,31,35),(0x296487b51b990dff366,31,61),(0x68fc55171f7dd4b945b8,32,36),(0x52c63d6d06d555646,32,62),(0x5e7e7a07b6717f31cc,33,33),(0x7058565edded0b29014,33,34),(0x2513562586e5c0de133c,33,36),(0x8612114a919a9b3524e,33,48),(0x6f2f8648a4ceb5f1c7a,33,53),(0x584c9dd7d56a09439c8,33,56),(0x16f33bce3ea2a7e7af62,33,60),(0x221a23a19b76baf13d8,35,39),(0x2c162a50074973577418,35,47),(0xe9bcf012c4b0fc987b,38,61),(0x2f6680ec2c9fcfa583,38,62),(0xe5121d3eb88a2388c,39,51),(0x17060534239d07299ce,39,62),(0xee852137957f54318,40,40),(0x11ec9c543b360f19da3,40,51),(0xb656190cb19c8678a1,40,57),(0x429d170eabb7146285,40,59),(0xacc4862da74eded1df4,43,43),(0x1b79177727167753a93,44,44),(0x10535a0016b195b51d9e,44,51),(0xa609b6da0d46e0f1e99,44,56),(0x17d137e313d7754d373,44,60),(0x23533a8247ecbaeb3b02,45,45),(0x1e8e351c34eac19f7d9,45,50),(0x11ae796f02d375aa4963,45,56),(0x7ce4a32bad28b572c4d,46,58),(0x187b212cdaec0cff5d7a,46,59),(0xf94541dfa8382349b3d,51,53),(0x3a035b9c83142615b3d,51,58),(0x7084b187ef4aad77739,51,60),(0x1739fb159faa877b79,51,62),(0xd406d504338ff9c00eb,53,58),(0x3820d8c4a94cf82d93,55,57),(0x1786720633513f27e1a9,55,58),(0x7982965f36c757bd357,56,59),(0x29b29a2492e3655f8cc,58,58),(0x1a27f53feaabc7d8b475,59,59),(0x8debeb40bb33f76bd00,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18116

namespace W113Vega13.C00.N18117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x409e4,0x110101000120,[.raw 2 0x35ddfdf 10 0x13602013e0222020306]⟩,⟨2,78046,0x1001010111021,[.raw 2 0x1f7757d 10 0x13e0222020306013602]⟩,⟨2,91759,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2a38f,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0201390137012d06]⟩,⟨2,55881,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,44482,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x24c66,0x111021000011,[.raw 2 0x357dff5 10 0x1390137012d06013b02]⟩,⟨2,16678,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,67652,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,53054,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,4198,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x139012c012b06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18117.length) := [(3339,0,0),(8342,0,1),(7635,0,2),(6840,0,3),(7506,0,4),(6246,0,5),(5835,0,6),(6051,0,7),(6126,0,8),(6134,0,9),(6221,0,10),(6347,0,11),(7300,0,12),(0x11c383,0,34),(0x1b9c7b,0,36),(0x6db73,0,48),(0x3818b,0,60),(3639,1,1),(6393,1,2),(6306,1,3),(7522,1,4),(6695,1,5),(7100,1,6),(5065,1,7),(6597,1,8),(6467,1,9),(6001,1,10),(8495,1,11),(6062,1,12),(2588,2,2),(5073,2,3),(6551,2,4),(6641,2,5),(7546,2,6),(7026,2,7),(6473,2,8),(7039,2,9),(6754,2,10),(7232,2,11),(7967,2,12),(2520,3,3),(6100,3,4),(6189,3,5),(7841,3,6),(6873,3,7),(6524,3,8),(8203,3,9),(7195,3,10),(6385,3,11),(6820,3,12),(0x7b7215,3,35),(0xdb207,3,56),(0x25abc2,3,59),(0x3d6d7,3,60),(3477,3,61),(3594,4,4),(6354,4,5),(7045,4,6),(5613,4,7),(6443,4,8),(7101,4,9),(6255,4,10),(7037,4,11),(5462,4,12),(0x24e2a4,4,57),(3252,5,5),(6463,5,6),(7337,5,7),(6516,5,8),(6979,5,9),(7123,5,10),(5655,5,11),(7264,5,12),(3042,6,6),(6356,6,7),(6702,6,8),(6581,6,9),(6655,6,10),(6211,6,11),(6123,6,12),(3984,7,7),(7300,7,8),(6870,7,9),(7502,7,10),(5464,7,11),(5539,7,12),(3283,8,8),(6838,8,9),(6974,8,10),(6100,8,11),(7389,8,12),(2789,9,9),(6269,9,10),(7507,9,11),(7101,9,12),(3308,10,10),(6560,10,11),(7039,10,12),(3014,11,11),(7113,11,12),(0xd76ca,11,45),(0x21dec,11,57),(2410,12,12),(0x243c1,12,55),(15937,12,56),(0x6d845,14,36),(1082,14,55),(57079,15,61),(5468,18,51),(0x2fc10,18,55),(77206,23,60),(0x173cf3,24,34),(0x4233d,26,35),(0x4ef6a,32,34),(0x255b19,32,36),(0x15d73f,34,45),(0x6305e,34,50),(0x97d67,34,58),(0x12c38f,34,59),(0x66d9eb,35,35),(60919,35,40),(0x249133,35,50),(0xfd337,35,51),(71605,35,55),(0x137c44,35,56),(0x2c3793,35,60),(0x215ccf,35,62),(7489,36,45),(0x24abb5,36,50),(55922,36,54),(0x64158,36,58),(13661,40,47),(18672,40,51),(4109,40,57),(14364,40,58),(6449,40,60),(5383,40,62),(26150,44,55),(0x3b0b3,44,57),(0x96994,44,58),(0xaaa03,44,60),(0x12c183,45,55),(0xa8f66,46,58),(0x5cea7,46,60),(0x3217a,50,50),(0x1cd44,50,59),(0x5c42f,50,62),(0xc2107,51,53),(68604,51,54),(32708,51,58),(0xe771d,53,55),(0xa0f21,53,56),(0x15a897,53,57),(0x7a1f3,53,60),(0x98024,55,58),(2924,56,59),(0xec655,57,59),(0x66eea,57,61),(0x2efed,57,62),(0x71393,58,59),(0x5cf09,58,60),(0x43ac3,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(813,![2,-16,-6,-5,-40,15,19,5,17,18,-21,-4,-25]),(867,![20,10,17,-5,-17,0,-6,-40,4,7,-1,34,10]),(29866,![2,1,-2,0,-1,-1,2,2,-1,0,-2,1,4]),(654,![35,-28,0,-14,-22,16,10,-24,16,10,8,36,-40]),(192,![21,40,-2,-6,36,-15,3,-34,-15,-4,-18,18,-6]),(37350,![1,0,-4,-4,0,-1,3,1,-1,2,0,0,2]),(297,![11,-2,-40,-40,-1,-9,25,12,-9,18,5,-1,23]),(791,![7,-17,-15,22,15,17,14,19,4,-40,-18,39,25]),(153,![40,7,26,-37,-4,19,-31,16,-5,-30,5,-14,14])]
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
theorem conclusion : AffineWireTree.Solves t18117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18117

namespace W113Vega13.C00.N18118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb5afb98,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0201390137012d06]⟩,⟨2,0xa846cf6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x7a0dd21,0x110201000110,[.raw 2 0x35fdfd7 8 0x136020139020704]⟩,⟨2,0x1c868ea,0x1001210111001,[.raw 2 0x1f7757d 8 0x139020704013602]⟩,⟨2,0x2487567,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6e5e0dd,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xa8cfd62,0x111021000011,[.raw 2 0x357dff5 10 0x1390137012d06013b02]⟩,⟨2,0x1bd3dcc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x6273958,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xb2509c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18118.length) := [(0x199237,0,0),(0x333975,0,1),(0x333731,0,2),(0x332f02,0,3),(0x33399b,0,4),(0x333330,0,5),(0x3334cf,0,6),(0x33322a,0,7),(0x33344a,0,8),(0x332d4f,0,9),(0x3335e6,0,10),(0x3328ca,0,11),(0x333146,0,12),(0x32bbb9e6,0,55),(0x19987e,1,1),(0x3330b4,1,2),(0x333773,1,3),(0x333776,1,4),(0x333384,1,5),(0x333126,1,6),(0x3335ed,1,7),(0x3332b4,1,8),(0x333592,1,9),(0x333535,1,10),(0x33347f,1,11),(0x33365d,1,12),(0x19995b,2,2),(0x33395f,2,3),(0x3334e8,2,4),(0x33350e,2,5),(0x332fb8,2,6),(0x333877,2,7),(0x3333d0,2,8),(0x333582,2,9),(0x33329f,2,10),(0x33325b,2,11),(0x3336d9,2,12),(0x5be66f02,2,36),(0x1998dd,3,3),(0x332ec5,3,4),(0x333565,3,5),(0x333613,3,6),(0x333044,3,7),(0x333483,3,8),(0x332fdf,3,9),(0x333338,3,10),(0x3332b8,3,11),(0x3332f0,3,12),(0x10dde983f,3,35),(0x166eaff,3,40),(0x1c78eb07,3,47),(0x3aa07174,3,53),(0x82661bc,3,56),(0x72bdd550,3,58),(0x31940c4b,3,59),(0x788bf9,3,60),(0x199c30,4,4),(0x333147,4,5),(0x33366c,4,6),(0x332ce9,4,7),(0x3331c3,4,8),(0x332e9e,4,9),(0x333759,4,10),(0x33399f,4,11),(0x333165,4,12),(0x199a8d,5,5),(0x33332d,5,6),(0x33352d,5,7),(0x333416,5,8),(0x333473,5,9),(0x333217,5,10),(0x333310,5,11),(0x333452,5,12),(0x1998ef,6,6),(0x3337fb,6,7),(0x33334b,6,8),(0x3337ec,6,9),(0x33338f,6,10),(0x333267,6,11),(0x333559,6,12),(0x1996ce,7,7),(0x33358d,7,8),(0x333161,7,9),(0x3333b8,7,10),(0x333762,7,11),(0x33301e,7,12),(0x199a60,8,8),(0x333561,8,9),(0x333241,8,10),(0x333484,8,11),(0x33338c,8,12),(0x199a11,9,9),(0x333297,9,10),(0x3333cb,9,11),(0x3330a3,9,12),(0x199aa0,10,10),(0x333450,10,11),(0x33367a,10,12),(0x199508,11,11),(0x33324c,11,12),(0x199a89,12,12),(0x782c816,12,51),(0x2f9a4629,12,53),(0x52cbe320,14,35),(0x1c09303e,14,36),(0x163787c,14,53),(0x1ea47a7b,18,35),(0x7cef10,18,55),(0x11b38004,22,35),(0x2878342,23,61),(0x736cc2d8,24,35),(0x131724de,24,36),(0xb404f4,24,57),(0xd4ba545,24,61),(0x4131561,26,58),(0xa40fe21,26,60),(0x25115d0,28,53),(0x2145039,29,53),(0x294b70e2,31,35),(0x73258fc8,32,36),(0x4031aa0,33,53),(0xd015b5,34,58),(0x144a5b728,35,35),(0x3218e8b,35,40),(0x4eb6c2d2,35,47),(0x68809e9a,35,58),(0x9c00011c,35,60),(0x5106c07c,36,44),(0x5966c584,36,50),(0x7ab4862,36,51),(0x667212d4,36,59),(0xd65ca0,40,46),(0xc334e,40,51),(0x8dd858,40,53),(0x1f253e6,40,57),(0x194beef1,44,56),(0x2b21c457,44,61),(0x49edab78,45,51),(0x4a2d10db,45,55),(0x28ebecb,45,61),(0x295a52ed,46,58),(0x1d78971,46,60),(0xd2a6c7b,48,53),(0x60ee5a11,51,53),(0x8431f7c,51,54),(0x709e31d,51,55),(0x1a59c164,51,58),(0x5ee172a4,51,61),(0x77a458b,53,54),(0x2ce59d04,53,55),(0x50fb6b4,53,56),(0x36abec5b,53,60),(0x2632d25d,55,58),(0xb7e5b10,55,59),(0x21039872,55,61),(0xe355dc8,56,58),(0x2b68d3ca,56,59),(0x91da0e9b,57,59),(0x3b53290f,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12cc019,![1,-1,-1,1,-4,1,2,1,1,1,-1,-1,-1]),(0x122e9ce,![3,4,1,0,-3,0,-1,-4,0,0,-1,4,3]),(0x7626b,![14,-1,-18,10,-4,-9,3,31,-8,-6,7,-6,40]),(86663,![40,-14,7,1,-21,10,9,-31,3,5,6,37,-26]),(0x20836,![11,-18,-40,-26,27,-35,1,26,20,20,3,24,-12]),(0xae1701,![3,-2,2,0,3,1,-4,2,2,-4,0,0,0]),(0x895fc,![40,0,-3,7,-21,-3,4,-2,-3,-1,4,32,22]),(0x9c9c0,![20,10,0,-21,40,-9,4,-23,-9,-16,5,18,-26]),(0x143321,![10,6,35,18,3,9,-22,0,9,-40,0,-11,6]),(0x76283,![9,21,-8,-4,31,-18,-1,-6,-18,-24,30,-9,40]),(0xb134f3,![4,1,0,-1,0,-1,1,-1,-1,0,-1,4,0]),(0xf311f,![36,7,3,-12,-3,-6,8,-12,-6,-2,-11,40,-2]),(0x56582,![39,-33,-34,34,17,-3,-26,40,-3,36,-5,3,20])]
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
theorem conclusion : AffineWireTree.Solves t18118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18118

namespace W113Vega13.C00.N18120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf86097497d77a89b4,0x110201000110,[.raw 2 0x35fdfd7 32 0x13602143a3c3923380a330a32192e02284624061a04190e180e17060d01821b]⟩,⟨2,0x58b99ed8ee4cb5b126,0x110201000011,[.raw 2 0x35fdff5 24 0x13b022404012a01290128012701261421141a461801af11]⟩,⟨2,0x2b71c7f119c43118cc,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013a0133012f022408]⟩,⟨2,0x35d0e2b09360b8c940,0x110101000021,[.raw 2 0x35ddffd 23 0x13b0224040537053605350533052f061a0218020f0f11]⟩,⟨2,0x1f2c4e99e5b271c8f4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x328be4385be385e30,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2dbd741401df48028c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2d127c81f40cf64f24,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02013902]⟩,⟨2,0x2bbbb98b4c96ba90fc,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x100feae9956afbd262,0x1001010111120,[.raw 2 0x1f7755f 23 0x537053605350533052f061a0218020f0f11013b022404]⟩,⟨2,0x91ea39f996f72e56,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af11013b022404]⟩,⟨2,0x33bbf1a07fcb9b77c6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x405a7ddfd5d399fe82,0x112001000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xc810a74ae35f9b97c,0x121001000011,[.raw 2 0x377dff5 23 0x13b0205330532052b14240a2302200418040f0a030f13]⟩,⟨2,0x302e6afa08f1c25b28,0x111001000021,[.raw 2 0x357dffd 25 0x13b020538053605350533052f1424041a02190218020f0f15]⟩,⟨2,0x100c1dd1c4bf875a66,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xe2e61ade42a4eeebe,0x1010200111,[.raw 2 0x3f77fd5 21 0x12e02053b05390f3505330a2b04200210040f1411]⟩,⟨2,0x5e6e84ab1934ca3ae,0x102101110000,[.raw 2 0x37dd5ff 12 0x1390137012c060132020304]⟩,⟨2,0x4380f4c2025c8ac42,0x1012010001111,[.raw 2 0x1df7f55 12 0x13202030401390137012c06]⟩,⟨2,0x4462daa144edc6630,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x42f8ac43cc37ec45c,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x139012c012b06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18120.length) := [(0x4c5d138537de59c628,3,16),(0x568c93cbd24693ad8,13,26),(0xfcfd3cf263e347c6,13,33),(0x79cfc5209cae170dfc,13,50),(0x7d7106beba794706c,13,51),(0xa1adfb0ffbbcc455f0,13,53),(0xf4a8c98fc80f3b474,14,56),(0x3047cbbcdd0db271fa,14,58),(0x8bc9e8cf871552e2d4,15,45),(0xc81332764ff5638b2e,16,45),(0x5e1bd147a7de04b6ae,16,50),(0x6d9e326844749b94de,16,53),(0x8053d595e0f0a5b886,17,53),(0x1ab99050eb74ea0528,17,55),(0xa5b359ea1d7112482e,17,59),(0x1338fca8c67f2b2d2a,19,51),(0x3ffc23cabbdfe4b572,19,53),(0x19e73de1d02dd3d3ee,20,53),(0x57017af49d8e412fbe,21,56),(0xe52e839929dae22644,22,35),(0x237a56ca6069e69ab4,22,45),(0x1f681810eb47ccdd68,22,56),(0x44d4012d7db86274,23,40),(0x6fe86a62e0e6cc8f2,23,51),(0x7fbb53a1e195497864,23,55),(0x8db93f3d3bfa9a9798,24,24),(0x56002160f29b2e5db8,25,50),(0x5002f44e6f7fd466cc,25,51),(0x2052c7e0d9d6d781f94,26,35),(0xb9e7e98f6e7bb8417e,26,45),(0xb34489d9b5f544e1f0,26,53),(0x6360e9f657e96f514,26,58),(0xb4e2377deb3a93de8e,26,59),(0x97df7bfec5c9d31504,27,59),(0xb8d911fe45de989128,28,53),(0xc68a39a83921178a62,29,45),(0xe1f68215d51f5794e,29,53),(0x3b328a0b6a480568c8,31,50),(0x51a3f61af5a8d1e224,31,51),(0x54acef778d57714d8,31,59),(0x3cb11f9699bc089ec0,32,32),(0x56687adf08914dc29c,32,34),(0xa5999a769747cc01b2,32,46),(0x5c71ddfe2c1d8834cc,32,56),(0x259e6afddfdc0c4d0c,33,33),(0x11525adfaab79dbc82a,33,35),(0x1ada545ad9cee900560,33,36),(0x6674a7da60b201f7be,33,51),(0x5c721fa6882e4120e9,33,53),(0x939a026c94a029cac1,33,56),(0x932f0dfeae4c420481,33,58),(0x3dc1e3a5c3c283fc93,33,59),(0xa538979e6e62939b8,35,39),(0x1401ef3ab92865549a,35,40),(0x30af8978fe6a16face,36,38),(0x32eb0235368a1da68a,36,40),(0x1ab5f032cf16be0874,36,41),(0x27c94affdd097daaf8,36,42),(0x1adbacfa3aa6e3cb6,38,59),(0x9e2a236c1487e70b,39,53),(0x56cf914b4fa31394,40,40),(0x5e4cfa8689cfc98a3,40,43),(0x104d1e1b98f2f8d021,40,51),(0xf8d0a305f57e939ab,41,51),(0xdc936c8aeb0c7070a,41,59),(0x2f619e41980b438cc,42,59),(0xc90695247648cbe5b,44,44),(0x1c041671735d2de060,45,46),(0x178aa0b11aa03ce74fb,45,50),(0x75462debc549b849ec,45,58),(0x150f389d89ce7bd271c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18120

namespace W113Vega13.C00.N18121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,61358,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,3753,0x1001210111001,[.raw 2 0x1f7757d 31 0xf3b0a3a2d39193805330532142e01281424021904180a17060d501b013602]⟩,⟨2,91198,0x1001010111021,[.raw 2 0x1f7757d 12 0x13a0133012f022408013602]⟩,⟨2,39363,0x110201000110,[.raw 2 0x35fdfd7 31 0x136020f3b0a3a2d39193805330532142e01281424021904180a17060d501b]⟩,⟨2,0x3323e,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013a0133012f022408]⟩,⟨2,0x1e45c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,68518,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1ca25,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020137020004]⟩,⟨2,96128,0x111021000011,[.raw 2 0x357dff5 8 0x137020004013b02]⟩,⟨2,15125,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x22529,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,21018,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,10723,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,1480,0x111001020011,[.raw 2 0x357dff5 6 0x13002013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18121.length) := [(2549,0,0),(3639,0,1),(3145,0,2),(3058,0,3),(4109,0,4),(4294,0,5),(3752,0,6),(3518,0,7),(4187,0,8),(4700,0,9),(3293,0,10),(3949,0,11),(3465,0,12),(0xc29d7,0,55),(1812,1,1),(3772,1,2),(3675,1,3),(2984,1,4),(3741,1,5),(4461,1,6),(4173,1,7),(4392,1,8),(3739,1,9),(4000,1,10),(4476,1,11),(4110,1,12),(2228,2,2),(4449,2,3),(3526,2,4),(3819,2,5),(4194,2,6),(3955,2,7),(3877,2,8),(3259,2,9),(4520,2,10),(4020,2,11),(3878,2,12),(2885,3,3),(3689,3,4),(3940,3,5),(3142,3,6),(4960,3,7),(3675,3,8),(3662,3,9),(4107,3,10),(3239,3,11),(4239,3,12),(0x229045,3,34),(0x127877,3,35),(0xc11f8,3,36),(8175,3,44),(0xc423b,3,53),(0x145eab,3,58),(1464,4,4),(4901,4,5),(3610,4,6),(3911,4,7),(4245,4,8),(4895,4,9),(3626,4,10),(3574,4,11),(3614,4,12),(2386,5,5),(3429,5,6),(3064,5,7),(3158,5,8),(4305,5,9),(3960,5,10),(3068,5,11),(3689,5,12),(2083,6,6),(3623,6,7),(4304,6,8),(3779,6,9),(3729,6,10),(4281,6,11),(3786,6,12),(2544,7,7),(4080,7,8),(3504,7,9),(3759,7,10),(3961,7,11),(4575,7,12),(1922,8,8),(3373,8,9),(4057,8,10),(4375,8,11),(3684,8,12),(2134,9,9),(3749,9,10),(3643,9,11),(3704,9,12),(1932,10,10),(4034,10,11),(3884,10,12),(1977,11,11),(3792,11,12),(2804,12,12),(0x26f807,12,36),(0x13ab14,12,46),(0x1054c1,12,51),(0x10db82,12,55),(0x2d54bc,12,58),(82998,14,36),(0x36871,15,35),(99708,17,36),(0x14038d,24,34),(0x74ed6,24,35),(0x37fb4,24,57),(58882,29,53),(0x32838,32,34),(0x678a6,32,35),(0x21e15c,32,36),(0x6397e,34,35),(0x329429,34,45),(0xf72cb,34,51),(0x71ceb,34,53),(0x2acac3,35,47),(0xe17f8,35,51),(0x781cf,35,55),(0x5fa40,35,56),(0x2a58dd,35,57),(0x1a23e2,35,58),(19123,36,38),(0x3f72a2,36,50),(0x60dcd,36,55),(0x59a9d,36,58),(16185,40,46),(3022,40,51),(2291,40,55),(0x2297d,43,50),(0xf8b8d,43,55),(0x8b465,43,58),(0x3bc93,44,54),(0x1260d8,44,55),(0x125cc1,44,57),(45245,46,53),(0x53d95,46,54),(0x2be6a,47,50),(0x72b85,50,58),(50407,51,51),(0x5874e,51,53),(0x72850,51,57),(0x6601a,51,58),(1202,52,53),(0x38882,53,53),(0x2a273,53,55),(0x8766d,53,56),(0x11839f,53,57),(97526,55,57),(0x8934e,56,59),(0x1d1864,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61864,![2,-1,1,-2,1,0,-1,-2,1,1,0,2,-4]),(783,![21,-11,9,-18,14,1,-10,-22,7,8,5,18,-40]),(532,![20,3,-37,-25,14,-22,40,-13,7,-10,20,-10,11]),(346,![0,23,14,8,40,-13,-10,-11,-16,-15,1,-1,3]),(104,![40,-18,-9,13,5,-11,2,14,-4,-14,17,34,-10]),(995,![21,9,-8,-35,-1,-5,7,-13,0,0,3,6,40]),(307,![4,2,15,-22,-4,11,14,-40,7,-8,9,12,-35]),(18557,![1,-1,-1,0,1,-2,-1,0,4,0,0,-2,-1]),(338,![11,-5,-9,-3,13,-25,-7,-4,40,2,-4,-20,-8]),(82,![31,-21,-22,0,26,40,-19,-16,-22,30,-10,-25,-9]),(29803,![3,2,3,-1,4,-2,-1,-4,-2,-1,-1,4,3]),(9501,![4,0,-4,-4,0,-2,2,0,2,1,-1,2,-2]),(583,![37,1,-36,-40,-3,-16,23,1,20,11,-13,16,-17]),(1011,![17,7,-22,-2,27,-4,11,19,-40,-5,18,-30,9]),(298,![37,-12,2,40,-4,-21,-18,38,9,-15,8,23,-5]),(865,![17,24,23,-23,-25,-25,-30,9,18,14,9,-40,18])]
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
theorem conclusion : AffineWireTree.Solves t18121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18121

namespace W113Vega13.C00.N18124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a1a3,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224040137020004]⟩,⟨2,15775,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013602]⟩,⟨2,0x2d6f7,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013a020004]⟩,⟨2,56790,0x1001102110000,[.raw 2 0x1f5f5ff 27 0xa390f380a370a3505320a240a22021d061802121415012d020304]⟩,⟨2,0x1ecc9,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,44094,0x111001020011,[.raw 2 0x357dff5 8 0x13002013a022404]⟩,⟨2,0x2ee32,0x111021000011,[.raw 2 0x357dff5 10 0x137020004013a022404]⟩,⟨2,20705,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013002]⟩,⟨2,0x2cf8a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,67212,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18124.length) := [(5179,0,0),(10722,0,1),(10684,0,2),(10582,0,3),(10840,0,4),(10611,0,5),(10643,0,6),(10471,0,7),(10525,0,8),(10499,0,9),(10521,0,10),(10576,0,11),(10458,0,12),(5285,1,1),(10632,1,2),(10614,1,3),(10386,1,4),(10609,1,5),(10621,1,6),(10605,1,7),(10694,1,8),(10654,1,9),(10655,1,10),(10608,1,11),(10634,1,12),(35812,1,56),(5285,2,2),(10588,2,3),(10646,2,4),(10513,2,5),(10577,2,6),(10679,2,7),(10621,2,8),(10619,2,9),(10669,2,10),(10630,2,11),(10682,2,12),(5304,3,3),(10710,3,4),(10593,3,5),(10575,3,6),(10667,3,7),(10573,3,8),(10603,3,9),(10593,3,10),(10612,3,11),(10634,3,12),(0x5f71b2,3,35),(0x87e35,3,36),(0x119ef9,3,45),(0x10bf23,3,47),(0x15f4f6,3,53),(0xf13c5,3,55),(0x12c2ce,3,57),(0x230a49,3,58),(4920,4,4),(10879,4,5),(10839,4,6),(10497,4,7),(10770,4,8),(10736,4,9),(10645,4,10),(10634,4,11),(10574,4,12),(5250,5,5),(10501,5,6),(10760,5,7),(10568,5,8),(10611,5,9),(10628,5,10),(10623,5,11),(10725,5,12),(5213,6,6),(10780,6,7),(10559,6,8),(10602,6,9),(10608,6,10),(10579,6,11),(10737,6,12),(5203,7,7),(10624,7,8),(10574,7,9),(10542,7,10),(10601,7,11),(10433,7,12),(5273,8,8),(10584,8,9),(10565,8,10),(10586,8,11),(10601,8,12),(5275,9,9),(10593,9,10),(10612,9,11),(10549,9,12),(5286,10,10),(10585,10,11),(10539,10,12),(5295,11,11),(10608,11,12),(0x2fd7a8,11,45),(0x190e4f,11,51),(0x4beaf,11,53),(5227,12,12),(0x125125,12,51),(0x7d7ec,12,53),(0x26789,13,51),(60438,13,56),(0x317cd,15,36),(77816,15,50),(55459,15,51),(0x379ff,17,36),(3896,17,53),(0x5f656,17,56),(0x17f1ee,18,35),(0x244cd,18,36),(0x2247d,18,53),(0x58797,18,55),(35274,19,56),(0x1c97d,20,56),(0x32f88,24,36),(42476,25,56),(33572,26,56),(0x7557e,28,36),(21068,28,55),(0x8dfec,29,36),(0x50a0d,29,56),(0x14be07,32,36),(0x265cc,32,53),(78866,32,55),(59950,32,57),(0x36cb47,34,35),(0x45f80,34,36),(63633,34,40),(0x1d0bd,34,45),(0x12958c,34,46),(0x76dc0,34,47),(0x31f1ee,34,53),(0x51c9c1,34,58),(10828,35,40),(0x4406ee,35,50),(0x3ac3d,35,54),(0x1d64e7,35,55),(0x2add88,35,57),(38406,36,38),(0x6755b,36,48),(0x2cb1cc,36,50),(10744,40,47),(3237,40,50),(2836,40,58),(8658,44,56),(0x320a1,44,57),(0x26ddc,45,48),(0x9ca5e,45,55),(0x45b14,46,55),(0x60b6c,46,57),(69505,48,53),(50070,48,55),(0x30c9f,48,56),(90231,53,53),(15960,53,54),(0x178f63,54,55),(0x98707,55,55),(0x126737,55,56),(0x29ee5,56,57),(0x9d385,56,58),(0x31aa0,57,57),(46819,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(890,![11,-11,3,6,-40,15,13,-9,9,6,1,1,-4]),(91121,![1,2,1,0,0,0,0,-3,-2,-1,1,4,3]),(0x2486b,![4,0,0,-3,1,-1,0,-2,2,-1,1,1,-4]),(2,![40,-10,-16,-2,-9,-18,-23,38,8,14,16,5,36]),(44015,![1,2,3,-4,-2,2,-3,2,-2,0,-2,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t18124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18124

namespace W113Vega13.C00.N18126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,51312,0x1001010111120,[.raw 2 0x1f7755f 21 0x537053605350533052f061a0218020f0f11013a02]⟩,⟨2,0x2ff5e,0x110101000120,[.raw 2 0x35ddfdf 10 0x13602013b0222020406]⟩,⟨2,94488,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1a717,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,4668,0x110101000021,[.raw 2 0x35ddffd 21 0x13a020537053605350533052f061a0218020f0f11]⟩,⟨2,94802,0x111012000010,[.raw 2 0x3577ff7 12 0x13702013802240203020208]⟩,⟨2,98892,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,65705,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x38cfe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,5067,0x1001012001011,[.raw 2 0x1f77f75 29 0x13b02053a05390a38053732330532052e3c2c022a1a20021d1a0f7d19]⟩,⟨2,47607,0x11001010021,[.raw 2 0x3d7ddfd 10 0x13302012f0224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18126.length) := [(2788,0,0),(5754,0,1),(5629,0,2),(5591,0,3),(6049,0,4),(5489,0,5),(5581,0,6),(5419,0,7),(5454,0,8),(5630,0,9),(5605,0,10),(5757,0,11),(5709,0,12),(0x59e17,0,55),(2549,1,1),(5075,1,2),(5503,1,3),(6225,1,4),(5495,1,5),(5655,1,6),(5695,1,7),(5784,1,8),(5956,1,9),(5675,1,10),(5475,1,11),(5281,1,12),(2129,2,2),(5400,2,3),(5794,2,4),(5571,2,5),(5729,2,6),(5560,2,7),(6253,2,8),(6377,2,9),(5212,2,10),(5292,2,11),(6074,2,12),(2377,3,3),(6258,3,4),(5379,3,5),(5433,3,6),(5566,3,7),(5715,3,8),(5845,3,9),(5760,3,10),(5374,3,11),(5974,3,12),(0x878eca,3,35),(0xb2c08e,3,36),(0x2bd58f,3,45),(0x60041,3,59),(3344,4,4),(5211,4,5),(5341,4,6),(6020,4,7),(4759,4,8),(4805,4,9),(6502,4,10),(5770,4,11),(5524,4,12),(2872,5,5),(5635,5,6),(5550,5,7),(5825,5,8),(5811,5,9),(5355,5,10),(5489,5,11),(5784,5,12),(2753,6,6),(5820,6,7),(5639,6,8),(5457,6,9),(5783,6,10),(5484,6,11),(5790,6,12),(2490,7,7),(5639,7,8),(5939,7,9),(5158,7,10),(5980,7,11),(5648,7,12),(0x268627,7,55),(2785,8,8),(5308,8,9),(5541,8,10),(5698,8,11),(5537,8,12),(2499,9,9),(5913,9,10),(5579,9,11),(5527,9,12),(2711,10,10),(5957,10,11),(5594,10,12),(2658,11,11),(0x31495a,11,12),(0x22638,11,13),(0xd70eb,11,26),(0x13329c,11,36),(0x60191,11,47),(0x345903,11,50),(0x4e082,11,54),(0x504c1,11,58),(0xc4b4e,11,59),(2331,12,12),(0x3f995,12,46),(58389,12,56),(0x5a2fa,13,56),(0x22bb6,13,58),(0xcf8fc,14,34),(0x6625e,15,34),(0x9b892,15,45),(0x4f8cb,15,46),(0x2c4d4,18,58),(62808,19,58),(47207,21,55),(36173,23,55),(50316,25,55),(22250,25,56),(0x35319,25,58),(0x6e30e,26,56),(70201,27,55),(5954,28,58),(9662,31,55),(0x5cfc0,31,58),(0x86f5f,32,34),(0x68464,32,36),(0x1defc,32,53),(0x78b2f,34,35),(7692,34,38),(0x12b688,34,45),(0xf0337,34,50),(0x174914,34,56),(0x61d41,34,57),(0x5638b,35,35),(0x1bb203,35,46),(0x94cc9,35,47),(0x3a132,35,57),(0xd296c,35,59),(23547,36,40),(0x71af2f,36,50),(0x17613d,36,55),(0xae195,36,56),(34095,38,53),(7642,40,51),(13203,40,53),(4434,41,55),(28990,44,57),(0x26a6b2,44,58),(65944,45,48),(0x15fef7,45,50),(0x120911,45,51),(0x60661,45,58),(48121,46,50),(0x38e7c,46,55),(0x2213c,48,59),(0xac752,50,55),(0x24e722,50,59),(0x34345,53,56),(0xb7528,53,58),(0x935e0,55,59),(46123,56,57),(0x93351,56,59),(0x786d9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(458,![14,-30,-11,19,-2,6,6,21,7,1,9,-12,-40]),(0x2316f,![1,1,-1,1,4,-1,0,0,-2,-1,2,1,0]),(38,![9,9,-6,8,40,-13,-4,2,-15,-8,16,5,-2]),(1301,![10,0,-16,-28,-14,-4,-22,40,5,-15,35,-35,32]),(2265,![4,13,-30,40,-14,2,4,5,-2,-4,-6,4,20]),(323,![2,18,40,18,-22,6,-6,11,-20,-30,14,5,-11])]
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
theorem conclusion : AffineWireTree.Solves t18126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18126

namespace W113Vega13.C00.N18127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x46d80,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,25521,0x120100111100,[.raw 2 0x37df55f 8 0x13b020304012b02]⟩,⟨2,30816,0x111012000010,[.raw 2 0x3577ff7 12 0x13702013802240203020208]⟩,⟨2,0x4123e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b020304]⟩,⟨2,0x228bd,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,7616,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,5267,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2ce03,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,22579,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,25848,0x110101210001,[.raw 2 0x35dddfd 29 0x323b373a19380f2e0a2d03281e240a2308210c20061a0a196419012f02]⟩,⟨2,51,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18127.length) := [(12399,0,0),(25259,0,1),(25425,0,2),(25444,0,3),(25439,0,4),(25811,0,5),(25624,0,6),(25286,0,7),(25100,0,8),(26094,0,9),(24883,0,10),(25266,0,11),(25980,0,12),(0x15adbd,0,55),(12610,1,1),(25214,1,2),(25447,1,3),(25960,1,4),(25530,1,5),(25375,1,6),(25575,1,7),(25207,1,8),(25755,1,9),(25372,1,10),(25357,1,11),(25559,1,12),(12201,2,2),(25463,2,3),(26250,2,4),(25273,2,5),(25890,2,6),(24751,2,7),(25785,2,8),(25653,2,9),(25480,2,10),(25578,2,11),(25493,2,12),(0x1591a3,3,3),(25430,3,4),(25465,3,5),(25445,3,6),(25438,3,7),(25440,3,8),(25431,3,9),(25441,3,10),(0x2746b,3,11),(25427,3,12),(0x1deb6,3,16),(27216,3,26),(0x32457,3,31),(0xd79c3c,3,35),(0x89e03a,3,36),(43876,3,40),(0x20dda4,3,45),(0x195fff,3,46),(0x46be99,3,53),(0x2fdd17,3,58),(11641,4,4),(25569,4,5),(25506,4,6),(25303,4,7),(25933,4,8),(25233,4,9),(25054,4,10),(25405,4,11),(25941,4,12),(12594,5,5),(25471,5,6),(25281,5,7),(25796,5,8),(25057,5,9),(25743,5,10),(25572,5,11),(25133,5,12),(12412,6,6),(26290,6,7),(25105,6,8),(25334,6,9),(25672,6,10),(25303,6,11),(25242,6,12),(12083,7,7),(26044,7,8),(25454,7,9),(25199,7,10),(25660,7,11),(25644,7,12),(12322,8,8),(25870,8,9),(25279,8,10),(25206,8,11),(25496,8,12),(12315,9,9),(25915,9,10),(25648,9,11),(24866,9,12),(12458,10,10),(25311,10,11),(25953,10,12),(12664,11,11),(25610,11,12),(0xdceb1,11,13),(45556,11,15),(0x7fa9b,11,35),(0x4df86e,11,36),(0x8a1fa,11,53),(12406,12,12),(0x19b362,12,47),(0x5f974,12,50),(0x1647dc,12,56),(0x22519,13,50),(0x54db4,13,58),(0xd060a,14,58),(0x439fd,18,55),(0x3ec88,18,56),(0x285c2,19,55),(0x2aeef,20,55),(0x554b7,24,55),(0x5a276,24,56),(0x60207,24,58),(0x48a03,25,50),(70311,25,58),(0x88cc2,26,50),(61180,26,56),(0x1100c5,26,58),(0x198be,29,55),(0x201a7,29,56),(40849,32,34),(23354,34,40),(0x107c7a,34,55),(0x1d33d3,34,56),(0x14ebb7,35,44),(0x4b743,35,45),(0x1dfd0f,35,46),(0x1b5b7,35,54),(0x10e303,35,59),(0x4e8768,36,59),(6470,40,47),(54591,40,50),(15497,40,51),(5878,42,55),(0xe6254,45,48),(0x10a290,45,50),(0x95068,45,51),(35972,45,57),(0x13635c,45,59),(0xfb99c,46,53),(0x5cb55,46,55),(0x1f732,46,59),(0x134eab,47,50),(0x2b057,47,56),(0x2ec31,47,58),(0x1ab2e,48,53),(0x9cc1c,50,53),(0x274c8,51,51),(0x94e80,53,56),(0x1e7bd,53,58),(0x66ad3,55,57),(5916,55,58),(66309,55,59),(0x3f4c7,56,56),(0x2059c4,56,58),(0x99967,57,58),(0x2a6732,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(585,![13,-6,-7,0,40,-8,-12,16,-8,-9,19,2,-21]),(662,![19,-15,-40,0,-15,-11,-23,30,30,19,11,-9,31]),(45444,![3,4,0,0,2,-2,0,0,-2,0,-2,3,4]),(2391,![15,10,40,0,-33,1,-26,36,-5,-19,9,-3,-10]),(866,![28,16,-11,0,-17,-23,14,-29,40,-36,18,15,-19])]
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
theorem conclusion : AffineWireTree.Solves t18127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18127

namespace W113Vega13.C00.N18129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,32727,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004013602]⟩,⟨2,0x30f8b,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,37511,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,0x1ef50,0x110101000210,[.raw 2 0x35ddff7 8 0x13602013a020004]⟩,⟨2,78523,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1e406,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224040137020004]⟩,⟨2,0x26e27,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x23109,0x111021000011,[.raw 2 0x357dff5 10 0x137020004013a022404]⟩,⟨2,19935,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,77110,0x111001020011,[.raw 2 0x357dff5 8 0x13002013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18129.length) := [(6595,0,0),(13383,0,1),(13525,0,2),(13943,0,3),(13157,0,4),(14256,0,5),(13645,0,6),(13991,0,7),(13375,0,8),(13538,0,9),(12984,0,10),(14084,0,11),(13809,0,12),(0x6b5d0,0,45),(6575,1,1),(13276,1,2),(14042,1,3),(13432,1,4),(13975,1,5),(13574,1,6),(13594,1,7),(13593,1,8),(13664,1,9),(14053,1,10),(13417,1,11),(13376,1,12),(6959,2,2),(13623,2,3),(12892,2,4),(14288,2,5),(13917,2,6),(13496,2,7),(13297,2,8),(13468,2,9),(12981,2,10),(14499,2,11),(13550,2,12),(6495,3,3),(14099,3,4),(12398,3,5),(13415,3,6),(13553,3,7),(13968,3,8),(13695,3,9),(13952,3,10),(12586,3,11),(0x490485,3,12),(923,3,15),(0x627f5f,3,35),(0xb5bad,3,53),(0x2e0287,3,58),(6921,4,4),(13494,4,5),(13375,4,6),(14256,4,7),(13719,4,8),(13808,4,9),(13845,4,10),(12721,4,11),(13788,4,12),(6069,5,5),(13716,5,6),(13571,5,7),(14263,5,8),(13758,5,9),(13409,5,10),(12633,5,11),(13565,5,12),(6836,6,6),(13434,6,7),(13515,6,8),(13504,6,9),(13254,6,10),(13944,6,11),(13574,6,12),(6098,7,7),(13330,7,8),(13419,7,9),(14909,7,10),(13871,7,11),(12810,7,12),(6526,8,8),(13371,8,9),(13541,8,10),(14439,8,11),(13571,8,12),(6729,9,9),(13562,9,10),(13944,9,11),(13594,9,12),(6372,10,10),(13080,10,11),(14489,10,12),(6290,11,11),(13529,11,12),(0x1fcc5,11,36),(0x14d96a,11,51),(0x668bb,11,55),(6515,12,12),(0x1ff2f,12,47),(0x37eed,12,53),(59672,13,56),(0x39ee0,14,55),(0x62497,17,36),(0x2f137,17,56),(0x1246b2,18,35),(0x220b8,18,45),(55146,19,56),(0x19fdf,20,56),(0xe47c6,24,34),(0x2e334,24,36),(68683,24,53),(0x808e8,24,56),(0x7bf05,28,36),(37761,28,55),(0xcfd1f,29,36),(48879,29,45),(45294,29,56),(0x20895,29,57),(0x1d694,30,55),(0x19406,31,55),(0x5620b,32,34),(0x1df26e,32,36),(14528,32,55),(0xe9ae9,34,35),(18431,34,38),(0xcaa0c,34,45),(0x16ca8c,34,47),(58981,34,53),(0x67ee3,34,54),(0x1a070e,34,56),(0x173074,34,58),(332,35,39),(0x3cf15,35,47),(0x3a2730,35,50),(0x128e2b,35,55),(0x266f1,36,48),(0x2ccb82,36,50),(0x261e07,36,57),(8102,38,56),(193,40,45),(4449,40,46),(419,40,54),(0x487c9,43,50),(0x3e1d5,43,57),(0x54b49,45,50),(0xd9e9a,45,54),(0x1a976,46,55),(2425,46,57),(694,47,53),(30461,48,51),(0x7202c,48,55),(0x1b1b24,48,56),(0x9b29b,49,53),(0x5733f,50,53),(0x3aa0e,50,56),(0x6ccaf,50,57),(0x6339d,51,54),(0x33438,52,55),(0x3b923,54,54),(0xa29dd,54,55),(0x506d2,54,56),(0x281d6,55,55),(0xc66fb,55,56),(0x24843,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46,![6,40,1,-13,33,-13,-12,-8,-19,-19,-21,33,17]),(521,![21,-27,6,-26,27,-20,-19,29,15,15,-21,7,-40]),(261,![9,-13,33,-15,-39,22,19,-14,-3,-3,-29,40,-8]),(78,![15,-3,5,-6,12,-2,0,-40,-3,-3,35,8,-24]),(0x26ca3,![2,1,0,-1,3,-2,-1,-1,-1,-1,1,4,1]),(1564,![14,10,10,-24,5,-40,-1,6,20,7,3,-37,2])]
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
theorem conclusion : AffineWireTree.Solves t18129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18129

namespace W113Vega13.C00.N18130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x112e7e127929c4b8,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x14c18dab8e0294fa,0x110101000021,[.raw 2 0x35ddffd 21 0x13a020537053605350533052f061a0218020f0f11]⟩,⟨2,0xae044a3c923eff4,0x1001010111021,[.raw 2 0x1f7757d 12 0x1390133012f022408013602]⟩,⟨2,0x1725b37cd9c0a35c,0x110101000120,[.raw 2 0x35ddfdf 12 0x1360201390133012f022408]⟩,⟨2,0x4eea3f156065b98,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013a020404]⟩,⟨2,0x2ce594c51e84c99e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3759f57b096c1728,0x110101010021,[.raw 2 0x35dddfd 8 0x13a020404012f02]⟩,⟨2,0xd3d63fecf91da3c,0x1001010111120,[.raw 2 0x1f7755f 21 0x537053605350533052f061a0218020f0f11013a02]⟩,⟨2,0x3476e9ca2cbe6a32,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x180d3d23898faac,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x5b978ea3547eb904,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x31a26e073b5f694,0x11001010021,[.raw 2 0x3d7ddfd 10 0x13302012f0224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18130.length) := [(0x4b9beab5244f86ec,3,3),(0xaf00cba945368d2fc,3,35),(0xa4e34b7f9ab68d118,3,36),(0x5e9cc5daf3e46c6,3,40),(0x39e429a0a528fd47a,3,45),(0x598df2ebfdc927ef6,12,47),(0x1239250c033a599a2,12,56),(0x267b80806b66ceda,13,56),(0x8c2b276af0827afa,13,57),(0x24beb88935c6e008,13,58),(0xb4bec45e3a125478,15,36),(0x370929d4b211e676,15,45),(0x330918bcb272f8a8,15,46),(0x210db31aeb4ffa0a,15,51),(0x35e8b8edd1a8fb7e,15,57),(0x55990d60cd2f65d2,17,57),(0xc16f79e37eea5bc,18,55),(0x52acb5e5a35dbdb0,22,55),(0x59b8fb8b3dc99844,22,57),(0x1b68c90794c1d214,23,55),(0xb9a40de37b7d334,24,32),(0xce77ee62b5472834,24,55),(0xd316d9da5da02dfe,24,56),(0x5499b2203320d840,24,57),(0x37cb5467f18982c,25,56),(0x6fe2aa62b3f4e3be,25,58),(0x27d440e8afc04098,26,53),(0x16fdd94230c8de66,29,53),(0x2bd8d30cf6431b3a,29,58),(0x10cf61de5aadb8e0c,31,35),(0xaf1d79a984f9dc8,32,32),(0xc5b038bf9b5dc0c8,32,34),(0xa31e3249539acc62,33,58),(0x15d5c79f831533172,34,44),(0x1445071cba7208954,34,56),(0x28783a3dfd897e280,35,35),(0x210cf8b51a1e23294,35,36),(0x8f763c9802deda,35,40),(0x1cc86e3b89c7c76fc,35,43),(0xae5d7336965c4a94,35,45),(0x2562415f2c0611e54,35,46),(0x5274f648310b73fe,36,40),(0x124cbc9df5be900c,36,45),(0xbc1b9d9fb02dfb778,36,50),(0x793b86cf1187e710,36,51),(0x33e55b3bdd8e5c,38,57),(0x183df16284c8a2,40,40),(0x63bdc83ca2a285,40,45),(0x88eaa1c12f8ff1e,40,55),(0x869680d1adc8449,42,55),(0x520b043378053414,43,50),(0xcce58f385e2f6ace,43,55),(0x45b3b7807555271e,44,44),(0x4cc0d1801fbde60a,44,48),(0x318ff6ff423b5b7e,44,51),(0x143d49dfee806dd1e,44,54),(0x21f89f52c577ef5bc,44,58),(0x24c31930e16545b00,45,50),(0x8cb0582f92f38d95,45,51),(0x8140c5e5cb59deb6,46,55),(0xd10598c9f5bba3da,47,50),(0x14a235e9f5e42f4d,47,55),(0xb97242c01a54aa62,47,57),(0xa7f57bd61c829ac7,48,53),(0x15210c3df01a611a4,48,57),(0x1104631bed7ecfd5f,50,50),(0x1c1e9df7de9fc1d5b,50,55),(0x13776212f7f715128,50,56),(0x18878cc7ab9787f6e,50,57),(0x14b5f6fcef9229cd0,51,51),(0x16d921cbf1bdd5b3d,51,53),(0x5df99f6d824d12e1,51,57),(0x43a2b77d708c2db5,51,58),(0xaf4a4d92b86e0f2c,53,53),(0xbfb4cd796bc16426,53,58),(0x60948f1b97100f4,54,58),(0x8770df83909f9610,55,58),(0x8d1af2d2ebb5bbda,56,56),(0x11533de0e0c97012f,56,57),(0x34448be2a37d85b3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18130

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18130 : AffineWireTree.Solves t18130 goal := N18130.conclusion
theorem solve18129 : AffineWireTree.Solves t18129 goal := N18129.conclusion
theorem solve18128 : AffineWireTree.Solves t18128 goal := AffineWireTree.combine t18128 l18128 goal solve18129 solve18130
theorem solve18127 : AffineWireTree.Solves t18127 goal := N18127.conclusion
theorem solve18126 : AffineWireTree.Solves t18126 goal := N18126.conclusion
theorem solve18125 : AffineWireTree.Solves t18125 goal := AffineWireTree.combine t18125 l18125 goal solve18126 solve18127
theorem solve18124 : AffineWireTree.Solves t18124 goal := N18124.conclusion
theorem solve18123 : AffineWireTree.Solves t18123 goal := AffineWireTree.combine t18123 l18123 goal solve18124 solve18125
theorem solve18122 : AffineWireTree.Solves t18122 goal := AffineWireTree.combine t18122 l18122 goal solve18123 solve18128
theorem solve18121 : AffineWireTree.Solves t18121 goal := N18121.conclusion
theorem solve18120 : AffineWireTree.Solves t18120 goal := N18120.conclusion
theorem solve18119 : AffineWireTree.Solves t18119 goal := AffineWireTree.combine t18119 l18119 goal solve18120 solve18121
theorem solve18118 : AffineWireTree.Solves t18118 goal := N18118.conclusion
theorem solve18117 : AffineWireTree.Solves t18117 goal := N18117.conclusion
theorem solve18116 : AffineWireTree.Solves t18116 goal := N18116.conclusion
theorem solve18115 : AffineWireTree.Solves t18115 goal := AffineWireTree.combine t18115 l18115 goal solve18116 solve18117
theorem solve18114 : AffineWireTree.Solves t18114 goal := AffineWireTree.combine t18114 l18114 goal solve18115 solve18118
theorem solve18113 : AffineWireTree.Solves t18113 goal := N18113.conclusion
theorem solve18112 : AffineWireTree.Solves t18112 goal := AffineWireTree.combine t18112 l18112 goal solve18113 solve18114
theorem solve18111 : AffineWireTree.Solves t18111 goal := N18111.conclusion
theorem solve18110 : AffineWireTree.Solves t18110 goal := AffineWireTree.combine t18110 l18110 goal solve18111 solve18112
theorem solve18109 : AffineWireTree.Solves t18109 goal := AffineWireTree.combine t18109 l18109 goal solve18110 solve18119
theorem solve18108 : AffineWireTree.Solves t18108 goal := N18108.conclusion
theorem solve18107 : AffineWireTree.Solves t18107 goal := N18107.conclusion
theorem solve18106 : AffineWireTree.Solves t18106 goal := N18106.conclusion
theorem solve18105 : AffineWireTree.Solves t18105 goal := N18105.conclusion
theorem solve18104 : AffineWireTree.Solves t18104 goal := AffineWireTree.combine t18104 l18104 goal solve18105 solve18106
theorem solve18103 : AffineWireTree.Solves t18103 goal := AffineWireTree.combine t18103 l18103 goal solve18104 solve18107
theorem solve18102 : AffineWireTree.Solves t18102 goal := N18102.conclusion
theorem solve18101 : AffineWireTree.Solves t18101 goal := AffineWireTree.combine t18101 l18101 goal solve18102 solve18103
theorem solve18100 : AffineWireTree.Solves t18100 goal := AffineWireTree.combine t18100 l18100 goal solve18101 solve18108
theorem solve18099 : AffineWireTree.Solves t18099 goal := N18099.conclusion
theorem solve18098 : AffineWireTree.Solves t18098 goal := N18098.conclusion
theorem solve18097 : AffineWireTree.Solves t18097 goal := AffineWireTree.combine t18097 l18097 goal solve18098 solve18099
theorem solve18096 : AffineWireTree.Solves t18096 goal := AffineWireTree.combine t18096 l18096 goal solve18097 solve18100
theorem solve18095 : AffineWireTree.Solves t18095 goal := AffineWireTree.combine t18095 l18095 goal solve18096 solve18109
theorem solve18094 : AffineWireTree.Solves t18094 goal := AffineWireTree.combine t18094 l18094 goal solve18095 solve18122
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
    have v18094 : Valid t18094 x := by
      refine push_valid 38 t17978 ⟨negLinear l17978, true⟩ x v17978 ?_
      change 0 < evalLinear (negLinear l17978) x
      rw [evalLinear_neg, e17978]
      exact neg_pos.mpr (hneg 4413 (by decide))
    exact solve18094 x (fun j => hw.nonneg _) (weights_mass w hw) v18094
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
