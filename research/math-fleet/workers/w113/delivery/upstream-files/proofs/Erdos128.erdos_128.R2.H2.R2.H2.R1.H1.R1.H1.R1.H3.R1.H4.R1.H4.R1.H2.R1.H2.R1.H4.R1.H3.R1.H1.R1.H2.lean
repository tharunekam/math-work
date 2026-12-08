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
def t5220 := AffineClosure.negative t5158 l5158
def l5220 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t5221 := AffineClosure.positive t5220 l5220
def l5221 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5222 := AffineClosure.positive t5221 l5221
def l5222 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5223 := AffineClosure.positive t5222 l5222
def l5223 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5224 := AffineClosure.positive t5223 l5223
def t5225 := AffineClosure.negative t5223 l5223
def t5226 := AffineClosure.negative t5222 l5222
def l5226 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5227 := AffineClosure.positive t5226 l5226
def l5227 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5228 := AffineClosure.positive t5227 l5227
def t5229 := AffineClosure.negative t5227 l5227
def t5230 := AffineClosure.negative t5226 l5226
def l5230 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5231 := AffineClosure.positive t5230 l5230
def t5232 := AffineClosure.negative t5230 l5230
def t5233 := AffineClosure.negative t5221 l5221
def l5233 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5234 := AffineClosure.positive t5233 l5233
def l5234 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5235 := AffineClosure.positive t5234 l5234
def l5235 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5236 := AffineClosure.positive t5235 l5235
def t5237 := AffineClosure.negative t5235 l5235
def l5237 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t5238 := AffineClosure.positive t5237 l5237
def l5238 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5239 := AffineClosure.positive t5238 l5238
def t5240 := AffineClosure.negative t5238 l5238
def l5240 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5241 := AffineClosure.positive t5240 l5240
def t5242 := AffineClosure.negative t5240 l5240
def l5242 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5243 := AffineClosure.positive t5242 l5242
def t5244 := AffineClosure.negative t5242 l5242
def t5245 := AffineClosure.negative t5237 l5237
def l5245 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5246 := AffineClosure.positive t5245 l5245
def t5247 := AffineClosure.negative t5245 l5245
def t5248 := AffineClosure.negative t5234 l5234
def l5248 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t5249 := AffineClosure.positive t5248 l5248
def t5250 := AffineClosure.negative t5248 l5248
def t5251 := AffineClosure.negative t5233 l5233
def l5251 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t5252 := AffineClosure.positive t5251 l5251
def l5252 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5253 := AffineClosure.positive t5252 l5252
def t5254 := AffineClosure.negative t5252 l5252
def l5254 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5255 := AffineClosure.positive t5254 l5254
def t5256 := AffineClosure.negative t5254 l5254
def t5257 := AffineClosure.negative t5251 l5251
def t5258 := AffineClosure.negative t5220 l5220
def l5258 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5259 := AffineClosure.positive t5258 l5258
def l5259 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t5260 := AffineClosure.positive t5259 l5259
def l5260 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t5261 := AffineClosure.positive t5260 l5260
def t5262 := AffineClosure.negative t5260 l5260
def t5263 := AffineClosure.negative t5259 l5259
def l5263 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5264 := AffineClosure.positive t5263 l5263
def l5264 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5265 := AffineClosure.positive t5264 l5264
def t5266 := AffineClosure.negative t5264 l5264
def l5266 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t5267 := AffineClosure.positive t5266 l5266
def t5268 := AffineClosure.negative t5266 l5266
def t5269 := AffineClosure.negative t5263 l5263
def l5269 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5270 := AffineClosure.positive t5269 l5269
def l5270 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5271 := AffineClosure.positive t5270 l5270
def t5272 := AffineClosure.negative t5270 l5270
def t5273 := AffineClosure.negative t5269 l5269
def l5273 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5274 := AffineClosure.positive t5273 l5273
def t5275 := AffineClosure.negative t5273 l5273
def l5275 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5276 := AffineClosure.positive t5275 l5275
def t5277 := AffineClosure.negative t5275 l5275
def l5277 : Linear 13 := ![1,1,-1,1,-1,1,1,1,-1,1,-1,-1,1]
def t5278 := AffineClosure.positive t5277 l5277
def t5279 := AffineClosure.negative t5277 l5277
def l5279 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5280 := AffineClosure.positive t5279 l5279
def t5281 := AffineClosure.negative t5279 l5279
def l5281 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5282 := AffineClosure.positive t5281 l5281
def t5283 := AffineClosure.negative t5281 l5281
def l5283 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5284 := AffineClosure.positive t5283 l5283
def t5285 := AffineClosure.negative t5283 l5283
def l5285 : Linear 13 := ![1,1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5286 := AffineClosure.positive t5285 l5285
def t5287 := AffineClosure.negative t5285 l5285
def t5288 := AffineClosure.negative t5258 l5258
end W113Vega13.C08

namespace W113Vega13.C08.N5224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19d68c51e4ae3b368228,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x24e14a932a06d951304,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x1cd6ea6cf849c14a7056,0x1101001012011,[.raw 2 0x177ddf5 6 0x13c02013202]⟩,⟨2,0x9c3b5e3858fb1e7a090,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x3c9c08d2f9b637573730,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x2ecd465e1bc6431a47a6,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x12bcb6eb7031ae36c948,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x19bd181482f22bb0cdd8,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x25f7751c82ba07e17420,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x333717f1460bb830020,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x115df26938969ef326ee,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xf71722cb43a8d08ebd4,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x64a751fef07c7e1dfb8,0x1001010101112,[.raw 2 0x1f77757 18 0x13c0131012f022402230a01370132012d06]⟩,⟨2,0x17f39a359d2252cbd1a2,0x1101001011012,[.raw 2 0x177dd77 11 0x13c021932012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5224.length) := [(0xb4f8981ea146c7facbc,6,42),(0x3b71321d79756833a362,13,49),(0x5d7ec59fd93541528398,13,59),(0x1eb8a39b3425774ec06e,13,60),(0x58b4ab3db383902e50,14,14),(0x20da8ab2542cd26db38a,14,47),(0x1e6df487f64d9098ea40,14,55),(0x237f4027a234d63fc7b4,14,60),(0x79e0efd6ed42e21732dc,15,36),(0x3193ad23ac888557224,15,59),(0x2e9aa8ac9a4c097573b8,17,25),(0x3ee3c368c9be4ce7748,17,45),(0x4e33aee72ce1ff886c8,18,43),(0x4b330beb40a0d3c2e000,19,36),(0x6157b4657b834d214246,19,60),(0x270d6d503873a1ee6bc,20,25),(0x50129da25412979f8026,20,47),(0x4a83353367a315ac14d4,22,36),(0x1ddba2c2ff35f81eb630,24,25),(0x11f55b204f8a13c5151f0,24,49),(0x8343588b1bdeb71fa0e8,24,53),(0x392afb23463bf66444b6,24,59),(0xbf8c1b9585aec73a130,25,25),(0xf529cf0c3efc856ee68,25,26),(0x294a8ccb247ef06433b8,25,29),(0xc6cd15efe26996394c8,25,32),(0x3dda1e017ab614d0184,25,33),(0x3a6d44be81f754e7aee,25,43),(0x87d92b90fd7db0308e20,25,44),(0x1004911ca43ff8018b3e,25,48),(0x3b50c1b9b6f1527cfbf8,26,36),(0x8f064d190a2023be8518,29,45),(0x1edf15cfd5f8aca33e42,29,49),(0x1cb2fad4cb1cfe987878,29,59),(0x344a424ad44c04aefef4,29,60),(0x194f0ef2e0eb196457ae,30,48),(0x3612d74977fd0c1e386e,30,59),(0x2abe980ff435f4649876,31,60),(0xf0dde608305b9eef4060,32,36),(0x41caa9c196c933eee200,32,45),(0x7ae7d20e990581128550,32,48),(0xe06099b9e97445635c8,33,59),(0xce5ad43e726036411a0,35,43),(0x9d6f755008145f3acb6,36,38),(0xec57c3e563dd1fc9ca4,36,41),(0x1c48eb7cb54be42aae6a,36,42),(0x29cea0b38813daa022c,36,43),(0xd43befb84590f2845ebe,36,46),(0x1898181e97d1b0530268a,36,53),(0x40d9510e619d9a0cd97,38,49),(0x117918e9e20a0ae46113,38,59),(0x16ba0db0bb3a0cae2a3c,42,47),(0x85ad55ab330db99b43c,42,57),(0x1266c2199c52595e627,42,60),(0x1b0793edb7a53b94b4,43,43),(0x7512b69858f9f39792e,43,49),(0x10cc69a1e3e4c449d32c,43,50),(0x41970149a35a9461002,43,53),(0x8010b42b770c226aafc,43,54),(0x16eb36824f0dd9ae30da,43,55),(0x1a28135bbc27bda6a02,43,56),(0xc05270a4fceb13e3a43,43,59),(0xeef5aa50b65122ab21b,44,48),(0x3a828593c76b9b92a154,45,55),(0x912e532b8cb7710431c2,45,56),(0x14ca504ee91b8c18b2030,47,55),(0x146a108feea86c6fccd7b,47,56),(0x312f84da15661f7b8eaa,48,48),(0x416f8bc32db3fce85b7e,48,50),(0x1abbbb265ee4e2d80e9,48,57),(0x1a6e3625cc98fb0d49618,49,55),(0xaf92a21d8dc709e91f14,49,58),(0x8beae9a9d6a1d4869f78,52,60),(0x357b16e3843ad1557360,53,57),(0x7e299078c32649a7a7c2,53,59),(0xd6cc98c05cd9eb539bf1,58,59),(0x18343c3eee70040bb6f0,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5224

namespace W113Vega13.C08.N5225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x347a8e99324679a0,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x788ac0915b076998,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0xdc0f4d3a97a3cce8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x54437f59cac64180,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x181f372905a3f010,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x6739a1912142ae7e,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0xeb9f862cb8487c08,0x110021001011,[.raw 2 0x35fdf75 21 0x13b020a3c05370530021d02190a180213040e1411]⟩,⟨2,0x4dd1c2f73000ed80,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x56d2786ac8104710,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x2e74d59de6d867c2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xfab48a94e20b2aa,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0205a3391b2b012a012909e22414210a180a170492140298100fd015]⟩,⟨2,0x294a2c0340eb1efe,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0x1cc3b4d0f50e6d38,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5225.length) := [(0x6ccc7b4c0454ba4d8,1,1),(0xae9e1291e8c98a18,1,14),(0x8650f8997d7d152e8,1,52),(0xf0a4807fc5d68c488,3,53),(0x96046f904503bd78,13,59),(0x7e3220efaa165830,14,47),(0x18f5a6e54e3aca8f0,14,59),(0x7b6a28f6d6f1a78,16,59),(0x9c6e5bf03c382708,17,59),(0xc1e20dcbecb6b18,18,25),(0x830322281f2e4a60,18,45),(0x11a23506945e2c020,19,25),(0xbab7bbc1911cdd70,19,45),(0xc110b4d2f0d0490,19,59),(0x16febf634e72a26e,20,43),(0x5d616396e3cbfb64,20,47),(0x4f889492ef752350,20,49),(0x15ac05b3789d542a,24,43),(0x3b5d99146ab520420,24,49),(0x14b0b9692f50a020,25,25),(0x3459b39121aa96e8,25,29),(0x551c04f1a8abb5e8,25,35),(0x59dd34f0bdecc54,25,43),(0x1b9e11e78a3dd5b4,25,44),(0x1f7f76f8a06236b6c,25,45),(0x2cec6b4740dd75898,25,55),(0x39d5192907603d58c,25,58),(0x1047663f91f93a9c0,25,60),(0x7ea227025701e298,29,45),(0x59daba564c53bc40,29,47),(0xd17cc98c13498970,29,59),(0x4001865ec3f643d88,30,36),(0xa41d1d73a4f9a820,30,59),(0x399d263d0f925600,31,55),(0x26c1bdb4f2766aae0,32,36),(0x9d0119ce5e192014,32,47),(0xc709237bf10cdd0,32,59),(0x6d47457c131722100,35,36),(0x141cc571f69d0932,36,38),(0x358b7959ad140ea6,36,40),(0xbb217f2daee26ca,36,42),(0x174c4e825c679f1b2,36,44),(0x46ab4a4675e45b284,36,48),(0x37b7e38d815e3b4bc,36,53),(0x25acaa2452601efca,36,56),(0x196df4451b755f87e,36,60),(0x1a32761876bdd7a0,38,59),(0x5c3df9b7c59ac214,42,47),(0x58e87c4d67af60,43,44),(0x9c331d093a04c6,43,50),(0xa5d32a782277c2f,43,53),(0x38fd9a8e29536e97,43,54),(0x2560ef8515a7d04,43,56),(0x1f8b0916b11f9b33,43,58),(0x1d7a655c8f70abf5,43,60),(0x205b2ed8dbcbb2c44,44,58),(0x2540033e8a13d74e4,45,45),(0x49acf9653fc3d2908,45,52),(0x7463380e9db1b0280,45,55),(0xa2ccfc0c0aba9e88,45,58),(0x1236a354d4cddf452,47,47),(0x703cad010baadc490,47,55),(0xd7235e40bc4a884a,47,57),(0x2713b33e2435ffab6,47,60),(0x2e63a5552b989e7b4,48,55),(0x9d2a2ce61dcf310c,48,57),(0x8a629335a33b5b3e4,48,58),(0x522e4a56200ade58,48,59),(0x26244375183f80de0,49,53),(0x64355a4129127d300,49,55),(0x81b8591a2c59ae28,50,60),(0xdd0d285e6d931026c,52,55),(0x6a825910eb5da3f30,55,57),(0x191d3ba0ee7e95004,55,59),(0x7b008e03947ff30cc,56,58),(0x1bd9a614b6174844,57,57),(0x1284e057a095f3084,57,60),(0x132c1b2d6219ec40c,58,60)]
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
theorem conclusion : AffineWireTree.Solves t5225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5225

namespace W113Vega13.C08.N5228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1eea21f7a0ef8ed88cdbc4,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d053a0a370535021d021802140211020e0f13013202]⟩,⟨2,0x1152fc91bdc9eb2c53ea04,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0xe68c78d0f35d09acc8174,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x142ca124a9a489a3b88bbc,0x110211001011,[.raw 2 0x35f5f75 10 0x1330224020306013b02]⟩,⟨2,0x1f5e13cffd9d3acea61818,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013b020304]⟩,⟨2,0x1730d88ebdd2e5cefa7414,0x110211000011,[.raw 2 0x35f5ff5 10 0x133022404013b020304]⟩,⟨2,0xfdc50b1ee6a4f333ea388,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x8528b770d9774dc24ce94,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x105fa89aefd82b3f681cc,0x110001021011,[.raw 2 0x35fdf75 17 0x13a020a3b0536021e021b021904180f0d]⟩,⟨2,0x34844bb2b547af3d560fe8,0x100100111200,[.raw 2 0x37df57f 14 0x13002013c013801370131012f0a]⟩,⟨2,0x17e9b01c8da311e8170634,0x20110101100,[.raw 2 0x3fd775f 23 0x13202053d053a0a370535021d021802140211020e0f13]⟩,⟨2,0x3b1ecd55207dec08ed92c,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13202053d053a05370a35053405301423061906130611020e0a012319]⟩,⟨2,0x270587cb88ec886bca94c,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370131012d020108013202]⟩,⟨2,0x2c10e9f2675061e3e407dc,0x120101010001,[.raw 2 0x37dddfd 16 0x1370132012d06013b01390135020308]⟩,⟨2,0xfc968b1197520b3a83484,0x1101001210011,[.raw 2 0x177ddf5 29 0x53d053a05370a35053405301423061906130611020e0a012319013202]⟩,⟨2,0x46c3884adc1393d732d84,0x1101001210001,[.raw 2 0x177ddfd 25 0xf3d0538053705350a300219021202110210020e1415012702]⟩,⟨2,0x1eae4c264a88a9f6754f2c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013302]⟩,⟨2,0xbcaa050bb7e0461c2bbf0,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201370131012f06]⟩,⟨2,0xeb6b9ba25d3b23d8fd464,0x110110000112,[.raw 2 0x35d7fd7 23 0x14351430142f012b50240a1b0a10080e4111013d020304]⟩,⟨2,0x375d83048148285553eab0,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013d02]⟩,⟨2,0x1e791a037b297a762c838,0x102101010001,[.raw 2 0x37dddfd 12 0x12d02013b01390135020308]⟩,⟨2,0xefa408d80c17b1b09341c,0x101201010001,[.raw 2 0x377ddfd 32 0x12d02323c068739212b012a012901280baa24141f05801402c0100a0f12c717]⟩,⟨2,0x6541460b8e5ba78f1b554,0x101201010011,[.raw 2 0x377ddf5 12 0x12d02010401370132013106]⟩,⟨2,0x1e25e18ea8ad203dbc7510,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1f485447cd86cd24da36fc,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13d027d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0xde16f4e539787b6025d8,0x10210101100,[.raw 2 0x3df775f 12 0x1320201370131012d020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5228.length) := [(0xfd099d8b6afa2064a32f4,3,38),(0x10b3c728a30fba8cbf1e48,3,43),(0x10cfe9321c08cdb5d2b63c,12,43),(0x1d1a66b267eb4b14e05e7c,13,58),(0xb744b23c438fd70a0e4e0,14,14),(0x2e54aeb68c407608d64a88,14,47),(0xa69c101b538021c746ce74,14,52),(0x717a3ab687da6a0a8ad3e8,15,36),(0x252420ffdafee3163bb734,15,58),(0x40e4ee032d28ecb0e48360,16,36),(0x5172c75dd185093c79628,16,52),(0x6fd7157c86759f4172e1dc,17,45),(0x2be5fd804cd842a66007dc,17,52),(0x8e5d3a3cafb51e4780ffc0,17,58),(0x5d2c781f6c2318fc52ec00,17,60),(0x287e2999aebbf5abc1744,20,57),(0xe56a71516ae5801c439068,24,49),(0x1a1457aa728ae3cb5f8868,24,58),(0x1c541412c83fdb1871da98,25,25),(0x26cd932f3d5aa9006ceb4,25,43),(0x3aafaf5b6004b5b8cfa75c,25,47),(0x1f1e3af3e3fd6dd0125026,25,53),(0x31705c1c95431c130c838,25,55),(0x4f2dce0177df2d2ed4ae3c,25,56),(0x3ab7b745bd4cba00829f5c,25,58),(0x973bc40eb1e2801961cd34,25,61),(0x57ccf58b1f82d5fbd1fb28,26,36),(0x12fce7b4173ccd23146bf4,26,55),(0xc0d96f522f024546de94f0,26,58),(0x984437cb4ded7d7963d9d8,29,45),(0x5603d37e10397fb17f2b20,30,47),(0xaf520bb917e43acc8656e,30,53),(0x52132c44eae661742c27c0,31,47),(0x144a858738a6a604b275e2,31,53),(0xfba1651b08b54e3620e4e0,31,58),(0x120efb1d58b557fb03119c0,32,36),(0x312e028ba7bdd1434899ac,32,45),(0xbf93dc5ebd617bf1c14cf4,36,48),(0x26742b41354fff50897eb2,37,47),(0x3d3aac57b11ec7f13dffe,38,45),(0x4e90863597c0bb09e6b70,38,58),(0x2f3220f1889007b572274,38,61),(0xde852383691a7862cbdae,40,58),(0x10c38a8ebce2cb8516726e,41,58),(0x6ec2752f5bf78be838458,42,47),(0x50c6dccdf45184f12ca96,42,57),(0xc58fd9c2624f608ba75b4,42,60),(0x50f1babadd0827d1290d6,43,44),(0x5e5ff90dc5342e66b0556,43,45),(0x6188b6fad2f8d81f7b126,43,49),(0x6122c92d672c1daf34370,43,53),(0xe940015cd7a5eead1f698,43,54),(0x84a9fb67e68ea2850a08a0,45,46),(0xdd027fb2a706aa14dd559e,47,56),(0x802c3c060d302b7bd9b278,47,57),(0x4c79ec88ab1cb0d97c6cca,48,48),(0x88826095cc4d693180d120,48,58),(0x85dca4305b17124df509f2,48,60),(0x16447ce7fcc1d2d470d0134,50,50),(0xb82b044bb1f3d13a7b16c,52,52),(0x6f00fb6ea0cdb4a5b0fcff,53,55),(0x5eabaf9cd90e94886b05c,53,57),(0x6d7a06b56dc94d835ca6bf,53,60),(0x11ba34eec5cc88fdf2e614,56,56),(0x8b5d504aefeb8396ee2374,56,61),(0x3e3ba334aa41cef7daabe8,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5228

namespace W113Vega13.C08.N5229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x27d6d3136ad248794d7a,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x2b8de372fd5adb5b7b88,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x14e3b139fcdbd8ca6c5e,0x1101001210011,[.raw 2 0x177ddf5 23 0x53705350534052d14230419021304110a011413013202]⟩,⟨2,0x172f9a8adfd13a2847ee,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13202053705350534052d14230419021304110a011413]⟩,⟨2,0x1bb8550bfab3d91bf3e6,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370131012e06]⟩,⟨2,0xa57716b53bca55f6772,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370131012d020108013202]⟩,⟨2,0x419a37f2c63ad2a343bc,0x210110001110,[.raw 2 0x3dd7f57 12 0x13d0201370131012d022308]⟩,⟨2,0x436300fca80903c8eb8a,0x110120001110,[.raw 2 0x35dff57 41 0x13d0202f73b04a639079d3802de3602de3201c831242b062a3224058a19018217501202981110e61b]⟩,⟨2,0x512501a9df89861fa15e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x5e86f66525af063c6372,0x100100111200,[.raw 2 0x37df57f 14 0x13002013c013801370131012f0a]⟩,⟨2,0x6b0445ff8adb88671184,0x120101010001,[.raw 2 0x37dddfd 16 0x1370132012d06013b01390135020308]⟩,⟨2,0x1d0530c504a0cfb75f90,0x120101011001,[.raw 2 0x37ddd7d 16 0x1370132012d020308013b0139013506]⟩,⟨2,0x199b82d4e78645a9173e,0x1001021110001,[.raw 2 0x1f7d5fd 41 0x2f73b04a639079d3802de3602de3201c831242b062a3224058a19018217501202981110e61b013d02]⟩,⟨2,0x11fcc47c56bf2dc54054,0x110211000011,[.raw 2 0x35f5ff5 10 0x133022404013b020304]⟩,⟨2,0x3fa11cdd50645a517f32,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013b020304]⟩,⟨2,0x1cbf5b35d0cdeb1e786e,0x110211001011,[.raw 2 0x35f5f75 10 0x1330224020306013b02]⟩,⟨2,0x1d66b5304e886a511a6c,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370131012e06013202]⟩,⟨2,0xb530bf273f319b7f6bc,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201370131012f06]⟩,⟨2,0x2c0132671b032eb6cbc,0x101201010011,[.raw 2 0x377ddf5 12 0x12d02010401370132013106]⟩,⟨2,0x11a760f75d76b86a9354,0x100101211001,[.raw 2 0x37ddd7d 16 0x12d02240223020308013b0139013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5229.length) := [(0x2ee246dbc1cc8b3e52b8,3,38),(0xd6b75b3edfbf3a063e0,3,43),(0x2f04d661dec4030fbbd2,13,56),(0x2657c08b89bf558ee17c,13,58),(0x3457a82c62abfe6afa8,14,14),(0x40f71a084c170b49877a,14,49),(0xeddbdf49f59f8f58d8d4,14,52),(0x2151619c681c7b652b2c,14,56),(0x16935a8154b3a45529d6,14,57),(0x34476fd6553de97439a,16,61),(0xc698cedaa885cabc8908,17,45),(0x1b06df36c52d8f53159c,17,52),(0x18dc69f8443f5e2478f2,17,60),(0x4fb1a578ffcc656cbbe,18,47),(0x353774a8e22cc7eec5d6,18,58),(0x59d8c7d3147b72b5b830,20,36),(0x3bb19bf6b7865d765604,20,56),(0x30c8c8739b46e22e6a90,21,57),(0xf390ee3af305ccba5432,22,49),(0x4474d1ae1a8a58bad714,24,36),(0x3494edfe3e17bb50ae2,24,43),(0xdc7d06f7ff9d2dcee50a,24,49),(0x574e5818735f9b0bc90,25,25),(0xba67b4389aba34487b2,25,43),(0x534bf7a617817268e2d0,25,58),(0x10a2d9b3d4db5d60cf770,26,58),(0x257b1e0d84d73db7c16c,27,58),(0x7b7bab63a4443ae2cc86,29,45),(0x10ee1cb5d0db0eea22a8,29,48),(0x3925c599492cb7d68f68,31,53),(0x9a4b287387a5defcee90,31,55),(0x12f191e72df7ceeefbea4,31,58),(0x7208725c3a30a263884a,31,61),(0x1398899a961a22e7bc1f8,32,36),(0x79d38d77432c7b875ea,32,47),(0x132ff70310af5b6992fba,35,60),(0x443e3ede9189ac9e99b2,36,38),(0xb73fd614bd11189abc,36,43),(0x19067e623abec7a8c4c70,36,48),(0x31bc845874eacf1f0f03c,36,53),(0x215ad6f7787c3f58c5f5e,36,59),(0xcd00a15aef0791ff348,38,45),(0xca744b18977917873d,38,56),(0x17fe2830c23860389195,38,58),(0x16ca5a51c71cfe7c0750,40,58),(0x14ca7b9f7bc11c255665,41,58),(0x2734de991c0f96c42968,42,47),(0x771df6ae44993b6e770,42,57),(0x11a7e390ff81d5b14973,42,58),(0x1e726f537cea93899b5d,42,60),(0xd65f926f101300611,43,43),(0xc079d068605ee047a91,43,50),(0x30ea4c198770bd11392,43,53),(0xffb90301c8b70728b1e,43,54),(0x19d0c9f3aa8786e96bab,43,58),(0xb080bcc2579610668e39,44,45),(0x56b470792b1a0e78e469,45,46),(0xd8660fccbc636a44444a,47,55),(0x37cbaef61f6d22bf08243,47,56),(0x1e441edabdacf9a97a03f,47,57),(0xdee58da74285e88d0464,48,52),(0x1a2d0e0313eea67d351b4,48,58),(0x4feb1537da521caeaca1,48,60),(0x6b512c335016247877f0,48,61),(0x4a46f89218b764a5fea6,49,54),(0x543ec2327145212009a4,49,57),(0x294b7367bf667d0a45a7c,50,50),(0x1205cc362f0efea10ca83,52,55),(0x2380e1d84a9de6fc5fb84,53,61),(0x575d42241ab8835a8257,54,61),(0x4ba761bf5a8917cd0abe,56,57),(0x5c7ab26bf709f81b0749,61,61)]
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
theorem conclusion : AffineWireTree.Solves t5229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5229

namespace W113Vega13.C08.N5231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x120bd336053697b0ab806bc,0x100100111200,[.raw 2 0x37df57f 14 0x13002013901370131012f012d0a]⟩,⟨2,0x153842d80482d89d7f0da4,0x100101111200,[.raw 2 0x37dd57f 14 0x1390130012d0601370131012f06]⟩,⟨2,0x8bb9aebe74d2f8c1dc8e150,0x1100100111200,[.raw 2 0x17df57f 14 0x13701310130060139012f012d06]⟩,⟨2,0x13bfc88e5f0e9aa8a7d019a,0x1100101111002,[.raw 2 0x17dd57f 16 0x1370131012d0224022302030c012f02]⟩,⟨2,0xc56c3f78c6a6f23745bb520,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1292859bc6ccde51be7a84a,0x100100121100,[.raw 2 0x37df75f 25 0x130020a3d0a390a370a2f052d0a24041d02180217020e0f15]⟩,⟨2,0x25c7c3de083f50420fc1b82,0x20110101100,[.raw 2 0x3fd775f 17 0x13202053d0a37041d02160211020e0f0d]⟩,⟨2,0x2247ef13e02a7fbd40ef14c,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370131012d020108013202]⟩,⟨2,0x64abc20955a3f15e4262e5a,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x1a9517385958040d77f8d12,0x1010210000111,[.raw 2 0x1df7fd5 12 0x1370131012f022408012c02]⟩,⟨2,0x10bd2846ae2cc4287c33fe62,0x120101010001,[.raw 2 0x37dddfd 29 0x1370132012d060a3d053b053a0f390a3505340a2f0a23061404111e15]⟩,⟨2,0x120ddc895699900b3ce7640,0x110101020111,[.raw 2 0x35ddfd5 23 0x1963b7d37062b012946213c1e321b0a0e02ac11013d02]⟩,⟨2,0x168a6bcb053ee884a3fe9ec,0x101201010011,[.raw 2 0x377ddf5 12 0x12d02010401370132013106]⟩,⟨2,0x140f6581fec874293e7fa5c,0x110120000111,[.raw 2 0x35dffd5 25 0x14351430142f012b50240a1b0a10080e4111013d0139012d06]⟩,⟨2,0x4970373394af664f5b7b0f0,0x110121000111,[.raw 2 0x35ddfd5 29 0x193b19370b2b012a03f4241e1f6e1e781b0a190a0f640e04d817013d02]⟩,⟨2,0x1bdca6567f54f0ae9fbafe8,0x10110001112,[.raw 2 0x3dd7f57 16 0x12f022402030601370131012d022308]⟩,⟨2,0xb20169b75320af6141cb2a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x3f3fe0149468c63d966feee,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x283a9fcaab375c6e3eb9c7e,0x10210000111,[.raw 2 0x3df7fd5 12 0x12f02240401370131012c06]⟩,⟨2,0x4794d15da958de6410ac31e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013b020304]⟩,⟨2,0x1362932385176270b30205a,0x1121001010011,[.raw 2 0x177ddf5 17 0x53d0a37041d02160211020e0f0d013202]⟩,⟨2,0xdd026979fefa603c751a4c,0x110011021011,[.raw 2 0x35f5f75 29 0x2f73d03a93a102b012801a01f01aa1e0a1a0a1801aa0d06b913013b02]⟩,⟨2,0x27e84552ddd4ab8c53438c4,0x10210101100,[.raw 2 0x3df775f 12 0x1320201370131012d020108]⟩,⟨2,0x14a6379cd668e188da58714,0x10210101110,[.raw 2 0x3df7757 10 0x1270201370131012d06]⟩,⟨2,0xc929ddd30b7d28f230b3802,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13d02193b19370b2b012a03f4241e1f6e1e781b0a190a0f640e04d817]⟩,⟨2,0x2cda243243f3867dfc40f04,0x1001010121000,[.raw 2 0x1f7777f 23 0x13d0201963b7d37062b012946213c1e321b0a0e02ac11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5231.length) := [(0x49d2f035c93d1d0515508bc,14,14),(0x1969d9b1dfe5b174d648ea24,14,52),(0x2f49570fd93cbd46614baaa,14,55),(0xf8ccfeea9bd79ffc1899318,14,58),(0x2e645592224b2f44e7a2876,15,61),(0x743d8f0d6ddcc76c191d50c,16,31),(0x64005f79739c21725154916,16,48),(0x114ec88f315a5d278d53e9c,17,17),(0x1215b03787b7a7b62026549a,17,45),(0x7b791df4a1c7be621176f6e,17,55),(0xfc8a2363e98d6f9878823d0,18,25),(0x3761aa48d1d8980e388863e,18,48),(0xd2e7e25da5e7dea1ee2f75e,18,58),(0x1868e2217f3900c77b95dd98,19,45),(0xec8efd09fb62f4b65c675d2,19,58),(0x118d3bcce9eeb1e438f9a5f8,20,36),(0x63dde7603f20b2f02a659ee,20,47),(0x84df7a2df716b548e1344,21,25),(0x5e86d7aafadaa34326c90,21,47),(0x13ad6d0b86762116e3377c0,21,60),(0x14df83a77c1eb70b3b892f0,22,25),(0x1b5d8c1409716db0a8234a10,22,57),(0x3bbe2d414092729dbb2e5ac,22,61),(0x4d66940b80bb02a892218,24,61),(0x9c20f13320001c5db5fc7c,25,35),(0x88be2f94804894e1e7df5a,25,42),(0x155194c04c41fa95f40ab3b4,26,36),(0xd9e1a00644df8879c0f8af4,26,55),(0x12613e5a138c6851ad04796,26,57),(0xd77365fd53bb30a6a8b8d98,26,61),(0xd9af22100d2645a0b9c2734,28,36),(0x2e57b19eefe6ffb135a8f4c,29,29),(0x5ae8c61d4380e0152e8b240,29,60),(0x5d9e25d811c83a5bed1e88,30,30),(0x2b5f0187949495fe90c28b0,30,44),(0x16ff2371702ad070c549c5fe,30,58),(0x8529e08f31d91d8efece548,31,35),(0x6695a83212bc25deca253e,31,48),(0x14e7ebd5298ea05d18abca8a,31,58),(0x12bf6d1b55314feca055f664,31,60),(0x39bf98751834f3ecb8280c98,32,36),(0x145936c58972728afd27aec4,32,45),(0x54fd78fb063782400d7573c,32,61),(0xf9aff619469c9d9c8668454,33,55),(0x201ca0fc63f50c96bcc997c,35,43),(0x3b115d498661a521d62eeaa,36,38),(0x14e0b4f81e0a73bd118f83,38,61),(0x18c25db69f985d900055dec,40,58),(0xf763b8377adef816c8cabb,40,61),(0xa34a161a9157fc0c74111,42,45),(0x49e0774332188fba586220b,42,47),(0x19c5d1d65f48e38583685da,42,57),(0xb3031b05c6e181ec4a5813,42,58),(0x1ba62b4d6c8236f3c92ca07,43,52),(0x7aa8da94386e5f49695c85,43,53),(0x35dc295a0ba21550b68610a,43,55),(0x32883474c103c34ede708d5,43,58),(0x2846717918371e777908f59,43,60),(0x6e675bf8631ad879173556e,43,61),(0x8ee149ecf88e1d6f12477bc,45,55),(0xc558142e36a405e1b7186cb,48,48),(0xed379ae0d1597b6580f56e0,50,50),(0xee810199e24189f1c3ce482,51,56),(0x5a43cae04d9c1f41a3eb5a5,52,55),(0x96a57223b601a8afc4a510d,53,57),(0x1d90dd501624c1bd22ca5d5c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5231

namespace W113Vega13.C08.N5232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4a29a672af629482810,0x110101001112,[.raw 2 0x35ddf57 31 0x13d020304233c233b193605321931012b14241e230a221a1902123c035a19]⟩,⟨2,0x1c6a7101b9f4091d57e,0x20110101100,[.raw 2 0x3fd775f 25 0x13202053c053b0f37052e021d021902140211020e14031415]⟩,⟨2,0x6cd97c8a176958a18a,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370131012d020108013202]⟩,⟨2,0xb75a4ccaae8b1419a2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x2098d35fc9b197da674,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x9cda598a5ccff8f864,0x1101001210011,[.raw 2 0x177ddf5 23 0x53705350534052d14230419021304110a011413013202]⟩,⟨2,0x28b06a47f6d1c667d98,0x120101010001,[.raw 2 0x37dddfd 16 0x1370132012d06013b01390135020308]⟩,⟨2,0x19c21d3f4fce4d3a4f6,0x100100111200,[.raw 2 0x37df57f 14 0x13002013901370131012f012d0a]⟩,⟨2,0x693d5201fcc5b63120,0x100101111200,[.raw 2 0x37dd57f 14 0x1390130012d0601370131012f06]⟩,⟨2,0x27f08f1c82d95a2806,0x1001010111002,[.raw 2 0x1f7757f 30 0x233c233b193605321931012b14241e230a221a19021201f0035a19013d02]⟩,⟨2,0x361bd3fb17380365ece,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013b020304]⟩,⟨2,0x255530284f6c7a764e6,0x110211001011,[.raw 2 0x35f5f75 10 0x1330224020306013b02]⟩,⟨2,0x1ec209abec769df698c,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201370131012f06]⟩,⟨2,0x168f2305f5f13e64d1c,0x1121001010011,[.raw 2 0x177ddf5 25 0x53c053b0f37052e021d021902140211020e14031415013202]⟩,⟨2,0x1303147ef202d79eb6e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x44a0b160b50301c596,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5232.length) := [(0x1c2f6dc81157c61cbc8,1,32),(0x25ae1e49af09154d374,1,33),(0x1fbd408b733908cf91a,13,45),(0x566c24758f175faad7c,13,58),(0x589f782d4c86650ebde,13,60),(0x7204f0407b54d3b9884,14,52),(0x59d00ed03125d6a7b30,14,55),(0x76d8c06ea80b966c930,14,61),(0xdc8686ac299ccd84fce,15,58),(0x1e8057a210c854bc46,16,48),(0x225697bbc73b5a64216,16,58),(0xd505ec4c3b8b92dba66,17,45),(0x29edf19e9ea0a3c2b2a,17,58),(0x8ed73d91d0fa4925ef0,18,58),(0xc3f2e8d2933f795e60,19,45),(0x40f268a57ae86e11630,19,58),(0xec22e3976285218870,20,47),(0x15eea40e9014456fbee,20,56),(0x32614332c14abed80e4,20,57),(0x2a1ce3f042b950adec8,23,49),(0x2cbfc2cfccfc6ff7820,24,36),(0x20719b986f5a63b9c06,24,49),(0x18f65971d1c7d85903c,24,52),(0xb0c356dd4004fcb3e4,24,60),(0x492dd3550bfd69df650,25,25),(0xfe6762a4f2c03ce0f4,25,32),(0x7d1524da9d0a2bfc030,25,35),(0x1e63f05582aef7674,25,43),(0xaf4bc6faaecfe9d398,25,48),(0xb0f4e5dac67776dd0ca,25,55),(0x106acf871c2b52475304,25,60),(0x8d234670a068a74cb4,26,36),(0x426cb439b5561d54b44,26,55),(0x5b3a7137c2a77b720,27,58),(0x16a6d2e739b0b2151e4,28,36),(0x66662df083bbed45e8,29,29),(0x160f730ac683862e5a18,29,45),(0x3bc1c385b608c3c14e4,29,47),(0x12d6e7607d8fd2fb2b0e,29,57),(0xc2420287bffd303102,29,61),(0x4630c6327e52cf58768,30,36),(0xcc106af76441d510b2,30,45),(0x1a777b7aaf3ee675a74,30,53),(0x2a99ff08555fdf54604,30,61),(0x69bcb52a5f5b0339396,31,48),(0x7077f2c6d086554364a,31,53),(0xe231aa0d4d9994de98,31,55),(0xd11eb60728be493b6cc,31,58),(0xbbaae8d80792a5dd95c,32,36),(0x11a5bbfe29a9a2105ac,36,38),(0x51d82ce2f9d4de7dbe,36,40),(0x11db5c67cdb30a9f00a,36,41),(0x799abb11a7e71f979e,36,43),(0x695ab13f0d005fbb0,38,45),(0x629d606f5c00d0d25,38,60),(0x20b2cc1ba4a2bb76f,40,60),(0x1e284ca37bd8eba99e,41,58),(0x6a7d6ec405d227e302,42,57),(0x58789ea515829169d,43,44),(0x2c51387f80e87797cf,43,53),(0x525ad4c0d167b89ddd,43,55),(0x7bc96597c5eec9fcf5,43,60),(0x1b14d415e591a94789e,44,50),(0xbae9966e4e7dc20f3e7,45,55),(0x884059092a5ac1afcf0,47,51),(0x10ba004b4c977cf6a13c,47,57),(0x32539d51071130b6627,48,48),(0x8e1c0ecca570de6da68,48,58),(0x381f6157bf3296346c8,49,49),(0x873cb49b5d26c7283bb,50,50),(0x347b68dc59a33a48248,50,56),(0x9c06945663c83c22e4d,50,60),(0x2204468b75bfe803861,57,59),(0xd5278c6000b62505e4,57,60),(0x10e298b5171c43ce8369,58,60),(0xb8f0a923ad806656620,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5232

namespace W113Vega13.C08.N5236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa8f7ddc4b879bcfb4932f44,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d053b0a3705360a2e021d04140211020e1913013202]⟩,⟨2,0x286d3f3968fe028d43ab090,0x1011011020011,[.raw 2 0x1d75ff5 30 0x323c323919384b37322f012b012632241e1d141928180a0d019619013002]⟩,⟨2,0x1a6e59d356e002b350e538a,0x1211011000011,[.raw 2 0x1d75ff5 23 0x1e3d1e3c233a1e382337233301290c100a0e7813013002]⟩,⟨2,0x802791667e61ab0604900be,0x200100111100,[.raw 2 0x3fdf55f 23 0x130021e3d1e3c233a1e382337233301290c100a0e7813]⟩,⟨2,0x910f4a55e19ef5007447000,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x1940184413d210f4ae874ca,0x100100111200,[.raw 2 0x37df57f 25 0x130020a3c053b0f3a0f390a370f2f0a2d04210218040e1e15]⟩,⟨2,0x341b154016205e053ec5c78,0x1011010000211,[.raw 2 0x1d77ff5 14 0x1370131012f0601390130012d06]⟩,⟨2,0x31cc88146be40eac824d12,0x1101001210001,[.raw 2 0x177ddfd 32 0x323d783b37380a3728360a354130022a462304190e131411061001c81b012702]⟩,⟨2,0x2c769cc9a1edfcec2def8dc,0x1001010101112,[.raw 2 0x1f77757 18 0x13d0131012f022402230a01370132012d06]⟩,⟨2,0x58233ab29b40d4e798159c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x5ec9e47fbfc2fb3696697de,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013b02]⟩,⟨2,0x1988bd650ccc6cc47d0392c,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x6331eeaa65c1d6078cda752,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13b027d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5236.length) := [(0x812f396d97de136be83b12,3,43),(0x175853548cca2386d7d730f8,13,61),(0xcfbd9c60fd7558bc61f162a,14,47),(0x3a403b9fdecf5d719c26fc4,14,60),(0x10b03c9be775f700c313c23c,14,61),(0x14c00ca3d704f7bce73f6c84,15,36),(0x3c2c589c08cdab4b7efe,16,43),(0xbafc43c0d8b9bfe787544,17,25),(0x15ca4d81b029d2710b953e90,17,61),(0xae8022b9978b9d3385818e2,19,55),(0x50b026711136b540b3300fa,20,58),(0xf6693f20fa9357e21f00ce2,20,61),(0xe5c38aabf46e1d4ff6654e0,22,36),(0x162c8a352bba30a33e8099a,22,55),(0x47e72511e5ef9916a61f982,22,57),(0x18b42977dd4ad29a1b67c8,24,31),(0x8a90271056ca3ccb14904cc,24,35),(0x15fca413fd41e10229317cd2,24,53),(0xe60aa62fc4cbffad4ab3c0,24,56),(0x23faa0713a705d00ca9f321c,24,58),(0x42c87b7806987be7f6509ae,24,59),(0x29e4ab70ab9b94177ccabcde,24,61),(0x20cf8f452717efbaf73708c,25,25),(0x5a5751d3c9abaa2d8d00f54,25,32),(0xc231a466f7a200c880f6ce,25,38),(0x5215ea051bc2538cf8a11f4,25,45),(0x1400415c9b7812a5631bec8,25,46),(0xb8ac6159f97a96fb5fc38f8,25,47),(0x9c82fd6e20d863197f6b398,25,59),(0x62d09bca7ca8508a8296980,26,57),(0x16fba10cecee5e0f90df43e8,29,36),(0xf948191624acee4a9ee4d12,29,45),(0x3813e48aaf029ace0386262,29,56),(0xbb705c9265c667906aaa9a2,29,58),(0xe27f533a4a5317fc88ea540,29,59),(0x560c176e10cc4cb935e5ce0,29,60),(0x63039e1d548e0be9c78f7f2,29,61),(0x62ecc4b2d2352bd78b457ec,30,45),(0x4c92aa2c4e8eef0aab083ec,31,32),(0x3880e19fa89648b1d723748,31,33),(0xafd03cc9e100b08bfee66,31,38),(0xe067cffaacf2da061276a70,31,47),(0x5b19c6b0eb185be226a77fc,31,60),(0x1cf2c49686fd99c8778cd976,32,48),(0x2d301585382314b47930f94,32,50),(0x1871bc95d77c149d883662a2,32,56),(0x8854137613f6119ee4da3fe,32,59),(0x8805bd3e44f3d9c8a06bc38,33,61),(0x1dc8d43b1bddc3b3466d900,35,43),(0x7952993c532078c064187ee,36,38),(0x69025f6e9200c8d0e98eb0a,36,43),(0x117fad5fb94d980a1cf4410,38,47),(0x7f1164eb52691e56100753,38,56),(0x15bbc95ba6c2f921b80a3aa,38,61),(0xb498c7dca8a3a2ac807c8a,40,47),(0xee5c5fdf5062bcc18dd769,41,47),(0x1dccbabecc22633e33ba95a,41,61),(0x16e60816fd41e54271b0a63,42,47),(0x17ebd2a532f68b0e9b9f306,43,49),(0x48c145a249050c6fb87124,43,52),(0x20133e3969b0caa5c4159a1,43,54),(0x30bdbf0ed3019045a222884,43,56),(0x174cfaa7506eb98052a31a,43,57),(0x2e307124a4bbac6c7dd38de,43,59),(0x6506469aafb4516c3ab92a,43,60),(0x4fa2834061abe0704edca37,43,61),(0x8d325d02c14c002cc3e980f,44,56),(0x1de4ca250c32a624c69824cc,44,57),(0xfc40e9e0cc6a90dc7971fe,47,57),(0xc3b6eb747e4e487ab0e7534,48,48),(0x17430393a8ff748df686c8a5,50,50),(0x8a92dab073805123b67f040,52,52),(0xf7b0d6bb7bb3f488ed606b4,52,55),(0x2353a2fa83118228bcb1e30,53,54),(0x2ccd01c61b878909ecf8c36e,53,55),(0x2741578dcf58fff618774429,55,58),(0x241affe287775987d5cbca56,56,60),(0xc9968ad00979b09e0afedf2,59,59),(0x48637a5ef32a94e8e9ef984,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5236

namespace W113Vega13.C08.N5239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x81b6878,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0xe0b773,0x1011011020011,[.raw 2 0x1d75ff5 29 0x143d283c283923370f2f0f2d012b121d08191818020e100d6419013002]⟩,⟨2,0x148c14cd,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa3c053a05380a370535052d052c02190410040e1915013002]⟩,⟨2,0x5c2c456,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0xb04e5c,0x1001210101110,[.raw 2 0x1f77757 34 0x13102010402ac3f02c53d7d3803db3704f12d062b012804a62401b4200a1f079d15]⟩,⟨2,0x1d95636,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013b02]⟩,⟨2,0x3e04bef,0x120101010001,[.raw 2 0x37dddfd 40 0x2ac3f02c53d7d3803db3704f12d062b012804a62401b4200a1f079d15013f013a01390130012e0a]⟩,⟨2,0x65d5736,0x110111001112,[.raw 2 0x35d5f57 20 0x22901260a214c1f0a1a0a160a1101a50f013e02]⟩,⟨2,0xb88893b,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13e02022901260a214c1f0a1a0a160a1101a50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5239.length) := [(0x3822c,0,0),(0x701b0,0,1),(0x6ffd5,0,2),(0x6fda8,0,3),(0x702ee,0,4),(0x70274,0,5),(0x6ff80,0,6),(0x70220,0,7),(0x6fea5,0,8),(0x702ba,0,9),(0x6fe12,0,10),(0x6fe56,0,11),(0x700e3,0,12),(0x380c9,1,1),(0x70209,1,2),(0x6fe56,1,3),(0x70356,1,4),(0x701f0,1,5),(0x47fbd436,1,6),(0x702e2,1,7),(0x6ffef,1,8),(0x70358,1,9),(0x6ff7a,1,10),(0x7000a,1,11),(0x6ffab,1,12),(0x16dbc07a,1,31),(0xac298e43,1,48),(0x65c810d7,1,49),(0x9f1b9472,1,56),(0xb53549dd,1,60),(0x380d7,2,2),(0x70069,2,3),(0x7008e,2,4),(0x701bb,2,5),(0x702aa,2,6),(0x70276,2,7),(0x701b5,2,8),(0x70324,2,9),(0x700e9,2,10),(0x7018a,2,11),(0x7010e,2,12),(0x37e2a,3,3),(0x701a7,3,4),(0x70724,3,5),(0x7003f,3,6),(0x70567,3,7),(0x6fea0,3,8),(0x70707,3,9),(0x6fccc,3,10),(0x6fd67,3,11),(0x703fd,3,12),(0x38027,4,4),(0x70106,4,5),(0x70098,4,6),(0x7003e,4,7),(0x700d8,4,8),(0x7004a,4,9),(0x70119,4,10),(0x700fd,4,11),(0x701a1,4,12),(0x37ed0,5,5),(0x7022e,5,6),(0x6fd4e,5,7),(0x70447,5,8),(0x6fbf6,5,9),(0x705c2,5,10),(0x704fa,5,11),(0x70147,5,12),(0x38059,6,6),(0x70326,6,7),(0x700d8,6,8),(0x702ac,6,9),(0x70135,6,10),(0x700df,6,11),(0x700bf,6,12),(0x2f43e1c4,6,47),(0x7ed0abc,6,53),(0x37f87,7,7),(0x70410,7,8),(0x6fde8,7,9),(0x70539,7,10),(0x704cd,7,11),(0x6ffbf,7,12),(0x37fff,8,8),(0x704b0,8,9),(0x6ff46,8,10),(0x6ff93,8,11),(0x7021e,8,12),(0x37dfa,9,9),(0x7069f,9,10),(0x705e7,9,11),(0x6ff11,9,12),(0x37edc,10,10),(0x6fe4f,10,11),(0x702c3,10,12),(0x37f7d,11,11),(0x70215,11,12),(0x3817d,12,12),(0x18e116a,12,47),(0x6dc1f7ed,12,63),(0x88f708e,14,47),(0x2b4f6f23,14,63),(0x19eda8b,15,57),(0x1701cbd2,16,57),(0x13fa9fbb,17,25),(0x6a7d10c,17,31),(0xb0b3c8,17,47),(0x36dee11,19,57),(0x10a16972,24,25),(0x1b0ddbfe,24,31),(0x12f9ce28,24,36),(0x32e2b581,24,48),(0xc6412e0,24,53),(0xf457d5f,24,55),(0x1c49924,24,57),(0x27ab05a8,24,58),(0x4add7c0,24,62),(0x3729ec2d,24,63),(0x8f3d4a9,25,29),(0x2385e382,25,47),(0x62772c55,25,55),(0xed7e017,25,57),(0x25b65ba6,25,58),(0x5e2ba80,25,61),(0x2a9c9cbb,25,62),(0x4a935c2c,25,63),(0x5525bef,26,57),(0x2fdcd7e,29,57),(0x44a7cc8,31,33),(0x51d95e8,31,45),(0x22e2b92c,31,47),(0x9efa562,31,63),(0x3bce44b,33,48),(0x9ab99b3,34,57),(0x1becc48,36,43),(0xa42ba319,36,47),(0x122235a41,36,48),(0x119f857b1,36,55),(0x17cf400a,36,59),(0x1fd724,36,60),(0x1ff69,38,43),(0xd2604b1,39,57),(0x2d87769,43,44),(0xde09b0,43,48),(0x2e3aa17,43,53),(0xb1e9a6,43,55),(0x1cbe95b,43,56),(0x36f47e6,43,57),(0x5ecbc0,43,61),(0x1fc4e191,47,48),(0x1ed2069d,47,54),(0x43daf9e2,47,55),(0x23000a8,47,56),(0x1192e594,48,48),(0x9b25bba7,48,55),(0x41e8f083,48,57),(0xc273a9df,48,62),(0xb953a26,48,63),(0x16c9588a,49,63),(0x5d98b196,54,63),(0xa08aa5,55,58),(0xa07b04a,57,61),(0x1ceae4fb,57,62),(0x130f25e1,58,58),(0xdfa13d6,58,62),(0x2714c270,58,63),(0x109a11b0,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42861,![1,28,19,-15,-21,-28,30,21,9,20,8,14,-40]),(0x104c5cae,![0,0,2,-1,-1,-1,0,-1,-1,1,-1,3,4]),(0x1bb556,![18,13,5,39,-3,-36,9,-29,21,-40,33,28,-11]),(0xe06c8,![2,18,-19,-5,-7,-3,40,-2,12,16,-7,4,6]),(0x2807d3,![6,-40,-14,8,-1,-1,14,1,-1,-7,5,-7,17])]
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
theorem conclusion : AffineWireTree.Solves t5239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5239

namespace W113Vega13.C08.N5241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x498c1,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,21501,0x1021011001011,[.raw 2 0x1f75f75 28 0x13c02283f413e323d32374b30412f022610201a1d1a10060f019b17]⟩,⟨2,3218,0x1012011001011,[.raw 2 0x1df5f75 10 0x13c02013a0130012e06]⟩,⟨2,6612,0x1011011020011,[.raw 2 0x1d75ff5 27 0x1940193d323c1937192f012b01260a1d0a190a18140d6417013002]⟩,⟨2,28634,0x1011011200011,[.raw 2 0x1d75ff5 33 0x2f73e193d02f73c193b32391935022a0d29018c1e0a1d0a19781505ee19013002]⟩,⟨2,58421,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa3c053a05380a370535052d052c02190410040e1915013002]⟩,⟨2,87960,0x1101001210011,[.raw 2 0x177ddf5 27 0x53b0537053505300a23021904130211020e0a030a011417013202]⟩,⟨2,87146,0x211011000011,[.raw 2 0x3d75ff5 10 0x1330201370131013006]⟩,⟨2,15328,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013b02]⟩,⟨2,16358,0x1001210100100,[.raw 2 0x1f777df 27 0x13a02193c283714352d2c012b142750241221081d021046036917]⟩,⟨2,25822,0x1121001011011,[.raw 2 0x177dd75 33 0xf3e463c73371e352834642e192c01260a1a0c180614181101d20301c81b013d02]⟩,⟨2,87069,0x110110000112,[.raw 2 0x35d7fd7 30 0x193f323a37351e30372f042b78241e1f141d2810160e01b917013b020304]⟩,⟨2,9376,0x1101001210001,[.raw 2 0x177ddfd 29 0xa3f1e3e193814370f301e23081902130c1208110210080e5019012702]⟩,⟨2,1686,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1dc22,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13e02012a0229022801261e21018e1e1e1a0a140a110a0e02ca15]⟩,⟨2,0x1f2f0,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5241.length) := [(3877,0,0),(7931,0,1),(7428,0,2),(7867,0,3),(7993,0,4),(8150,0,5),(7906,0,6),(7868,0,7),(7911,0,8),(7837,0,9),(8027,0,10),(7627,0,11),(7607,0,12),(3859,1,1),(7937,1,2),(7872,1,3),(7758,1,4),(7819,1,5),(7893,1,6),(7823,1,7),(7944,1,8),(7770,1,9),(7926,1,10),(7838,1,11),(8054,1,12),(0x1d7caf,1,45),(0x9da32,1,64),(3338,2,2),(7865,2,3),(8016,2,4),(8586,2,5),(7996,2,6),(7954,2,7),(8127,2,8),(7637,2,9),(8517,2,10),(7263,2,11),(7027,2,12),(0x15a3de,2,62),(3919,3,3),(7875,3,4),(7867,3,5),(7867,3,6),(7901,3,7),(7862,3,8),(7900,3,9),(7860,3,10),(7870,3,11),(7886,3,12),(0x31997,3,50),(0x248bc8,3,53),(0x1fc23a,3,54),(0x242ea6,3,56),(3941,4,4),(7739,4,5),(7847,4,6),(7831,4,7),(7834,4,8),(7925,4,9),(7849,4,10),(7915,4,11),(8044,4,12),(3696,5,5),(7802,5,6),(7860,5,7),(7728,5,8),(8022,5,9),(7531,5,10),(8251,5,11),(8341,5,12),(3941,6,6),(7922,6,7),(7849,6,8),(7883,6,9),(7813,6,10),(7925,6,11),(7999,6,12),(3899,7,7),(7930,7,8),(7782,7,9),(7847,7,10),(7939,7,11),(7905,7,12),(3886,8,8),(8015,8,9),(7679,8,10),(8053,8,11),(8043,8,12),(3843,9,9),(8117,9,10),(7683,9,11),(7757,9,12),(3707,10,10),(8264,10,11),(8300,10,12),(3757,11,11),(7502,11,12),(3587,12,12),(0x21bfdf,12,62),(0x2536d,13,60),(0x2e29b,14,53),(0x41c54,14,64),(55717,16,48),(0x20897,17,60),(11149,17,62),(15235,17,64),(0x4664b,18,48),(0x2acf2,20,62),(0x305be,22,48),(0x23de3,23,60),(79287,24,25),(0x170d9d,24,36),(0x2f422,24,53),(0x1adbd,24,56),(0x61c65,24,57),(0x556a5,24,60),(0x20215,24,62),(48529,25,29),(0x3cb55,25,45),(0x53c19,25,47),(0x72ab3,25,55),(0x42341,25,60),(0x35334,26,60),(0x3e0e8,26,62),(0x22eb4,29,31),(0x27bc1,29,56),(0x23e8f,29,57),(0x2ff87,30,45),(0xaca82,31,47),(0x2ae2b,31,48),(0x1935ad,31,55),(10329,31,60),(0x73e30,32,36),(0x43828,33,60),(0x2fd01b,35,64),(33169,36,43),(0x299f72,36,47),(0x193f0a,36,48),(0xd6c2d,36,50),(0x155226,36,55),(15525,42,48),(72307,43,44),(4099,43,53),(29208,43,58),(45474,43,62),(0xc8fb1,44,45),(0xfca71,44,64),(0xd54bd,45,45),(0x91c05,45,47),(0x5f279,45,53),(0x9ac5c,47,49),(0x138a05,47,53),(0x10cd0e,47,56),(0x4f224,47,58),(0xaef0f,48,54),(0x1f824,50,56),(0x175571,52,64),(0x13f500,53,55),(0x3de19,53,64),(0xbfbbc,54,62),(0xb46c2,55,55),(0x2956b2,55,62),(27529,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1021,![14,-2,40,0,-5,-24,-4,-2,-9,9,-22,21,28]),(47991,![1,0,2,0,-3,1,1,-4,1,3,0,-1,-2]),(501,![10,-40,4,0,-18,-7,-2,-9,19,-29,26,-18,24])]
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
theorem conclusion : AffineWireTree.Solves t5241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5241

namespace W113Vega13.C08.N5243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xe22b2a89c51470cd9eae380,0x1001020111000,[.raw 2 0x1f7f57f 26 0x14102193f193d3237012b012a281f1e1b0a190a180a10019615]⟩,⟨2,0x1826dc8bafe9604052f142c,0x1011010020011,[.raw 2 0x1d77ff5 34 0x5041143c143a64371435502f032b5024101d10181e14160d01af19013f013c013006]⟩,⟨2,0x697ad0880eb73298428403e,0x1000120111100,[.raw 2 0x1fdf55f 28 0x2841053f28391e30022b019624021f2218021104100e0e7d17013302]⟩,⟨2,0xd4f5a5547d907b460deda2,0x1101021010011,[.raw 2 0x177ddf5 23 0xf41053a0a3705300a2d041f0219040e14010f13013202]⟩,⟨2,0x93e29a92c644394e6ff7a44,0x200100111100,[.raw 2 0x3fdf55f 25 0x1300205410a3c053a05380a370a33052d02130410040e1e15]⟩,⟨2,0x3d01de3f0243eead8bae4e2,0x100100121100,[.raw 2 0x37df75f 29 0x130020f3f143d373c193923370f2f012b121d08191818020e100d6419]⟩,⟨2,0xaad519afce5b1befcdd06,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0xbdfb86a168471f92408ec,0x20110101100,[.raw 2 0x3fd775f 25 0x132020a3e053c14370534142e021d04140611020e060d3215]⟩,⟨2,0x1bbbe4911a44b961133ad7a,0x211010000011,[.raw 2 0x3d77ff5 25 0x135020541053f053e0539053705300a24041f06110a0c1415]⟩,⟨2,0xe03d3509d9a9dfb0ae4f00,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb7cab048e7257e3f894749e,0x12010000111,[.raw 2 0x3df7fd5 25 0x12f020a410a3c0f3a14370534232c0a240212061102102d15]⟩,⟨2,0x3bad9533d9acab38338d0a,0x12010001111,[.raw 2 0x3df7f55 14 0x13c0130012f06013a0137012c06]⟩,⟨2,0x59e9f59b52a86c03306846,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0x157cba4bdb3665843037bae,0x101201011011,[.raw 2 0x377dd75 14 0x13c0130012d020108013d020c04]⟩,⟨2,0x11692fd6a185e63ba4259cc,0x11011020011,[.raw 2 0x3d75ff5 33 0x5a41413f0f3d373c19391937412f012b0a24101f221d061902185f1b0130020c04]⟩,⟨2,0x19bb895cbe28a5311436470,0x1010210000111,[.raw 2 0x1df7fd5 32 0xf412d3c7d3a14397d373c3401a52f012b02f224081f1218021001e619012c02]⟩,⟨2,0x4d39b25837a7ef03f6026d4,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13e02012a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17]⟩,⟨2,0xed2423076ceb31ad1acab7e,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13e02022a0129012802261e21018e1e1e1a0a140a120a0d02ca15]⟩,⟨2,0x5b08c778a0be22c6688b3ae,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13b027d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0x13a18102f602397cc4a7f7b4,0x120101010001,[.raw 2 0x37dddfd 29 0x1370132012d060a41053e14390a35053405300a2f052e061404111e15]⟩,⟨2,0x1a10fbca7c2b8765cd5200,0x1120100010001,[.raw 2 0x17dfdfd 18 0x141013d01370134012d0a0139012f012c06]⟩,⟨2,0x413d63e21d0b11aff3edfe8,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x347d1c4810cae6ca1b33a0a,0x1121001010001,[.raw 2 0x177ddfd 25 0xa40053e0a3c053a1437052f052d0420021804111415012702]⟩,⟨2,0xf18b5f9160fc6968cb5712,0x1000110121100,[.raw 2 0x1fd775f 28 0x2841053f28391e30022b019624021f2218021104100e0e7d17012e02]⟩,⟨2,0xc43766abc12f5a3184c44,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0xab3581bd81e14c4fbc4ea8,0x1001010120110,[.raw 2 0x1f777d7 48 0x2341193f143a0539193705301e2f021a04180211020e50012d1905410a40053e143c05370a300a2d1e24042106201915]⟩,⟨2,0xcb001bfb9a635d413b02b06,0x1001010211000,[.raw 2 0x1f77d7f 27 0x141020a3f283e053b05390a34052f012a0821041f101e041d2817]⟩,⟨2,0x2f5c2a264f8fd40e8a71174,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013b02]⟩,⟨2,0x3994e9306964f37d2af29a8,0x10210000111,[.raw 2 0x3df7fd5 27 0x12f0224040a410a3c0f3a14370534232c0a240212061102102d15]⟩,⟨2,0x228a7ca498ca871ce818822,0x1010120110,[.raw 2 0x3f777d7 31 0x141013f012f0201080a41143c053b05370a360f340f2d1e24082002111e15]⟩,⟨2,0x25e1f1bd292cfe479fc8a4a,0x1110120100,[.raw 2 0x3f577df 38 0x4bf3f02933d02933503c22f01962c062b01293c1e6e1d6e1903cc1808fe17013c0137013006]⟩,⟨2,0x1d5b1847da1b3e8f7bf0e8,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013f013c012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5243.length) := [(0x86515aaed246dc9aef3bdba,1,41),(0x24901d3bb894f943a2300e,1,43),(0xb2ab105960277d7840c6a2c,13,60),(0xb6938af0fe01968c948447c,14,14),(0x9ce1252bcc2789ae154936c,14,60),(0x62bf62c59e7fe2dda1da654,14,64),(0x542968d0b5adbff3ea83c58,15,52),(0x3449f43ac5dc9f9dd6c3ba0,16,16),(0xf04999f77f615ee1874b0fe,16,52),(0x156026effa66e0eb0771625c,17,19),(0x26baa972d7c365a3d4eeaa4,17,25),(0x314909bab256f4a244f3ee,17,41),(0x535f58d4c5367a66026532,17,43),(0x17f76627216a2ea27f802398,18,55),(0x57330f4f4c25ec2c5ccdf44,18,65),(0x2a97ad33f2133505136112a,20,61),(0x22c386079ad53a766b77448,22,25),(0x13a5aeeefa40499f2b934b3a,22,57),(0x1bf00c5c301bdaa9c0ae88,25,26),(0x47a0a6dce28d87f3c9c6af4,25,29),(0xd96327326413aed6fcce258,25,44),(0x46388dc37f983b37da58f4,26,55),(0x50e37512951c62ecbdc0664,26,62),(0xeeb066e464e83d845e8cca,26,65),(0xf2ec80ec1123397bd859c4,28,55),(0x4e47eb18e6c6d3c21588ce6,28,63),(0x78394812c69315ae446c624,29,29),(0x16125f650429623f801018a,31,55),(0x19d398be9d4990958120e18,32,32),(0x124cf683315b3651f1a9ce26,32,61),(0x112f815def6898a115074f9c,33,55),(0x71941c97293bcabcd2fd764,36,38),(0x2e663375aa6677d3641bdfc,38,44),(0x181604d9b3f46c74724a62a,38,45),(0x19ded935df9f20d0ab33fcc,38,48),(0x258d12ff368c2e4168fc35a,38,62),(0x237caac617240217c9d7fcb,40,55),(0x2e7a5278e4e94a4df07858,40,57),(0x1fd17ebb076f28620aa2c52,40,60),(0x1a64ae877a04e76dc336230,40,65),(0xc26a149bdfd6635280e730,41,45),(0x282d10961f90b593064457,41,59),(0x330be4e675ab1e1857fb85c,41,62),(0x6ac755738ec29d1b8348e1c,42,47),(0x3077e42cd4c874baf7b71b,42,55),(0xae38ed149d79b081c44505,42,57),(0x3aae30a7ecc6c7d35c8b30,42,58),(0x13fff3928a9d5e3793cdd2b,42,60),(0xdd94587006c20eab70c1ab,42,61),(0xd156ffa1629ee41206f646,42,62),(0x3be59228aca0aa36b439279,42,65),(0x28442943395f4e1e9122b27,43,45),(0x1c035d3bdbe1d76f460548,43,46),(0x5d08685c3e8cea2773b979c,43,48),(0xd9c933ceff2f04e4d3867e,43,52),(0x17428d23567e42375f8d006,43,53),(0x325f6c6e8358dcc87d771f8,43,55),(0x7f563e1782c382cfbaca0bb,43,60),(0x906cc9080f530d912e518cb,43,62),(0x1c9d449ae9288e1cca3286e,43,65)]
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
theorem conclusion : AffineWireTree.Solves t5243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5243

namespace W113Vega13.C08.N5244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x87036345eeea73a5574,0x1001010110002,[.raw 2 0x1f775ff 39 0x2934002933e02933a7d36102b0b2801fa233c1a01dc19641832100a0f09c9190141013c013006]⟩,⟨2,0xb5b0f70c63836b9472,0x1001010111002,[.raw 2 0x1f7757f 34 0x4b404b3e01963c1939193601af30012b0128141a1e19141814170a1001e11b014102]⟩,⟨2,0x2b61990ed762dd29c3f,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa3c053a05380a3705350533052d021902110410020e1917013002]⟩,⟨2,0x40dad88ca9bae0cb6c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x1e1cb375dfb533310c6,0x200100111100,[.raw 2 0x3fdf55f 27 0x130020a3c053a05380a3705350533052d021902110410020e1917]⟩,⟨2,0x53681f43e72d7705e,0x100100111200,[.raw 2 0x37df57f 25 0x130020a3f143c053b0f3a05390a370f2f04210218040e1e15]⟩,⟨2,0x379900db278287b2cfc,0x110101000112,[.raw 2 0x35ddfd7 34 0x141024b404b3e01963c1939193601af30012b0128141a1e19141814170a1001e11b]⟩,⟨2,0x4659b2ceea37896ec3d,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x2d16b8d4e36e6b5d50,0x20110101100,[.raw 2 0x3fd775f 25 0x132020a3e053c14370534142e021d04140611020e060d3215]⟩,⟨2,0x27899c95fbe0d9c97e,0x1001210100100,[.raw 2 0x1f777df 27 0x13a023c3c2837143523302d2c012b142750241221081d02106917]⟩,⟨2,0x1120d13d5aa9525c6af,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x162a76676358f262c61,0x1121001010011,[.raw 2 0x177ddf5 25 0xa3e053c14370534142e021d04140611020e060d3215013202]⟩,⟨2,0x3df3739851eb40f70f2,0x1121001010001,[.raw 2 0x177ddfd 25 0xa40053e0a3c053a1437052f052d0420021804111415012702]⟩,⟨2,0x71ca1f4333dae2782e,0x1101001210001,[.raw 2 0x177ddfd 23 0x540053f053e05370a23021904120211020e1413012702]⟩,⟨2,0x253fb1b0a25b314925e,0x1101001210011,[.raw 2 0x177ddf5 23 0x53705350534052d14230419021304110a011413013202]⟩,⟨2,0x18177f9acf41ac1b2de,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1cf3284e9525a1db74,0x110110000102,[.raw 2 0x35d7fdf 40 0x1af4101e1407d3d02933a01af364b347d30082b03260a21781f0a1b04d819013c013b0130020108]⟩,⟨2,0x345eb3476eaf0637d28,0x110110001102,[.raw 2 0x35d7f5f 35 0x2c5404b3601c83401c83201c8314b300d2b032601d21f3211140f05d517013b020104]⟩,⟨2,0xcd2af3c34a69abfb28,0x110110201110,[.raw 2 0x35d7f57 28 0x7d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5244.length) := [(0x2967fa76b4aabaceac2c,1,14),(0x1275a986072f8bc6386,1,38),(0x2fab887b22fb90577e,1,42),(0x19973a4827c5184fb16,3,38),(0xa1f41d7b35880ebc54,3,40),(0xd5d3e0d560a3a02d0dc,13,60),(0x236a7fceaf4fc67b9ca,13,62),(0x18b5c4a4456d2f96e6c,14,14),(0xf72fc68619cb0e444,14,24),(0x860ce930e045402d48e,14,45),(0x7dc8e796301c26d0bec,14,47),(0x4d186e0e63cf1f1b038,14,58),(0x636921992b2702722a,15,48),(0x54df8efba6bb0fd2ba,16,43),(0xe1a16fead5c469cae90,16,48),(0xb50958a15b95079d0c,17,17),(0x7e5789fead304ca081a,17,45),(0xafbe7b815bdd72316de,17,55),(0x9a3e23fd9bcb680640e,20,57),(0x67cadb226ee9354a93a,21,55),(0x3f02ddd671d532629e8,22,55),(0x2a4b9b7af1d9ace4fe0,24,31),(0x3f3daf234defc8daad4,24,35),(0x993045ea3f689e988ce,24,49),(0x4743febcdb271a06fa,24,52),(0x10b72d8595e45510e42,24,57),(0x1b8c6d03645eeacced2,24,59),(0x1c2a6181dc3f60e04700,24,60),(0x360e7e6c196930671614,24,62),(0x1cd6add3e884df61fbfe,24,65),(0x17feef5f48f458061256,25,44),(0x37646856aab6c8de6b4,25,46),(0x150da4a11a4a9234008a,25,53),(0xa31c479484458348fec,25,57),(0x21270a507866caa8183e,25,62),(0x61df1a16b3b18b7c35a,27,60),(0xe70302eb8ded4e90810,29,45),(0x1af30a149c6f3a54ad4,29,63),(0x13b5c0300d20df99dce,30,61),(0xa8ee460439df77b0532,31,47),(0x128a7e511376afbbf08,31,52),(0x99083563425c3277de8,31,60),(0x6f37cd19262f76576b2,32,44),(0x37646856aab6c8de6b4,32,55),(0x9e8cb294607e1c1eec0,33,45),(0x2e8ac6aea8aae33b33e,33,65),(0x1f8341e8d1797994af,38,48),(0x2cc66575a06a1e7ba8,40,48),(0x4cbdf84a719fe473f4,41,57),(0x8509d3e8473cbdab7f,42,55),(0x293b3bbc00b912e433b,43,44),(0x120dc91684d712ab7ee,43,52),(0x282341d4a828b80f045,43,55),(0x227be97c01143581978,43,57),(0x65e47cba67e7a0dedc,43,62),(0x1be4cd6e50aeeb4dc07,43,64),(0x4341949438da833865,43,65),(0x398b2a57290dc6cdb2f,44,44),(0x5cf70156cb7ba22acd9,44,60),(0x70883e3922ffe41ca62,45,45),(0x1cc5269d9b823dd1279c,45,47),(0x12b9f8375504759ee3a3,50,64),(0x11ecebb09b1191a2e607,51,60),(0x698f3ed74058763ad40,52,52),(0x188dde7c1275d491b8a3,52,55),(0xa07b3828f169418ceb5,53,60),(0xc9607de7ceaa0fb5b09,54,62),(0xc5d0852857e2299e212,55,55),(0x19d9a6bee9e04962d213,55,62),(0x713e9e43e9abdf14ee5,57,62),(0x45f488f00f0348baca3,60,60),(0x18cbb70b5f6fee151dff,61,61),(0xf0283942504f33fbc9,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5244

namespace W113Vega13.C08.N5246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x1c24a916e38a49df357fae,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x3338752f43965047d1bec,0x110201011001,[.raw 2 0x35fdd7d 16 0x13c013701320130012d0a013a020104]⟩,⟨2,0xb7110ccc1154c546bb284,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x13034cf6cf65f546c66464,0x110021000011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x454df93f813b850434352,0x210011000011,[.raw 2 0x3df5ff5 25 0x13f020f3b0f3737350f341e30022b0c18101430110a106e15]⟩,⟨2,0x46538323b433ff3db0c1a,0x210011001011,[.raw 2 0x3df5f75 27 0x13f013c013006413a283714352830192e012b0814121102104113]⟩,⟨2,0x18fc9866f3095d809bdc5c,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x6760e5d3c0e639d00e960,0x110020000111,[.raw 2 0x35fffd5 37 0x13f0130012f020c08143f0a3d3c3c053b0a3a0f3919370a2d4b2c01265a240e192618731b]⟩,⟨2,0x15ee85015d985088dbc92e,0x210010000111,[.raw 2 0x3df7fd5 14 0x13f0130012f020c08012c020c04]⟩,⟨2,0xbf419a1842ffee25ab932,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xae8b3f38d7314985c6a82,0x200100111100,[.raw 2 0x3fdf55f 29 0x130020f3f143c0a3a0a370f3505250213021204110210060e040d3719]⟩,⟨2,0x282a8feffc7c28b142ab6,0x100200111100,[.raw 2 0x37ff55f 25 0x130020f3d693c323a0f37012a78241e1d06190a18060e7815]⟩,⟨2,0x3629194f636a2f085ccca,0x100100121100,[.raw 2 0x37df75f 40 0x130024b3e01af3d03a93c01c83903903701962f0b2b062601b41d01821901d218280e500d07b61b]⟩,⟨2,0x70091be9df083854b61e6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x920a95a38d8b47764581a,0x1011010000211,[.raw 2 0x1d77ff5 12 0x12f020c0401390130012d06]⟩,⟨2,0x232730defeb8ceb9e3f280,0x110011000012,[.raw 2 0x35f5ff7 39 0x13f0202de3b01af3404a63101af3001af2d352b082a01962101961602ac14501201e6110a9419]⟩,⟨2,0x2ae0b67a8f9cde5dea606,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x76c95503eee17c21aa4e,0x1002110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x39a7167229f5f2921aa32,0x1001210100100,[.raw 2 0x1f777df 27 0x13a020a3f323c14372330192c012b0a2728240a210c1d06104b17]⟩,⟨2,0x7d014eec1e0007ce26130,0x1020110100100,[.raw 2 0x1fd77df 12 0x13d020c04013c0130012e06]⟩,⟨2,0x156db3bca4217e68ab276,0x20110101100,[.raw 2 0x3fd775f 30 0x13202143c143b64372835282e012b081d061812141a11080e020d019119]⟩,⟨2,0x600fb6e57d8d284913546,0x1010010200111,[.raw 2 0x1df7fd5 32 0x143f323d323a28391e3746341e2f032b64231419041606150e1001911b012c02]⟩,⟨2,0x51d35f66ca31f237077fe,0x1011010200011,[.raw 2 0x1d77ff5 29 0x1963f02ac3b019635062b01290a1678143c1002c51101390130012d06]⟩,⟨2,0x48398c672f3527b9b4ae0,0x110021010001,[.raw 2 0x35fddfd 13 0x193f012b012619070131020104]⟩,⟨2,0x273c4f1375e8a0ab37c6a,0x1000110121100,[.raw 2 0x1fd775f 23 0x143f14390f30012b28241818021102101e0c3c13012e02]⟩,⟨2,0x1a2aad584493120c7144a,0x10110200100,[.raw 2 0x3dd7fdf 27 0x13d02053f143c053b0537053514300a23021a041304110a011417]⟩,⟨2,0x1a4438376c2b713cc6f300,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0205a3391b2b012a012909e22414210a180a170492140298100fd015]⟩,⟨2,0xe32cd215428f41e5eb5c8,0x100101111200,[.raw 2 0x37dd57f 12 0x1390130012d06012f020c04]⟩,⟨2,0x6f575a48f3abf85b149e4,0x102100110100,[.raw 2 0x37df5df 10 0x13a0130012e06013c02]⟩,⟨2,0x32f0790d7c9f7a0d56d86,0x1001010100102,[.raw 2 0x1f777df 37 0x13f013b01310130012f020c0c0a3f323c14372330192c012b0a2728240a210c1d06104b17]⟩,⟨2,0x16324bdaa43f3331690e40,0x1001010101102,[.raw 2 0x1f7775f 34 0x13f013c013b01310230012f020c0e019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x62472b3967172dd2245b8,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13b027d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0x97ea08c13092ecb667b62,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13b02013e02]⟩,⟨2,0xec2f8c2bcfa5d69aa1c24,0x1001020110001,[.raw 2 0x1f7f5fd 38 0x323d03903b02c53602c535193202f7314b300c2b0228642301fa2201b419641808b31b013e02]⟩,⟨2,0x2d53e5acc90374040fa5c,0x1001011200001,[.raw 2 0x1f75ffd 27 0x13f013b01310605370a30052e05270220021d021a021402100f13]⟩,⟨2,0x13b9008b2337a8fea258,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5246.length) := [(0xe481e005bb0db48081e94,1,38),(0x4aa19db813d68b4b61a82,1,41),(0x53aba539111e133910154,1,42),(0x1568f4d520a542f5518812,3,38),(0x1a06933db55685550699a6,13,52),(0x1aaf89381e38821728c956,13,53),(0x5c100b3261bde5354db122,14,47),(0x2942104edaf10d93307168,15,52),(0x19f4ef8fb06d75d8c6d690,16,16),(0x5d3a21ad3734e0f49b6e8,16,52),(0x23ad15296ca57af29caa84,17,17),(0xd689ba0ca7cae71d4998,17,43),(0x150594923ab63af034ffa0,17,59),(0xd81fb159cb902a63c53a4,18,29),(0x711f6755913fbdbd0f3fe,18,43),(0x1a59d87faccf67587dd414,18,59),(0x345b369ea3b9aca9e93cd0,19,55),(0x1b873835a08407e24b04c8,20,25),(0x98d217f749106ebcfacf4,22,60),(0x4cf318ded8eff78b40b2c,23,29),(0x49baa8392146a638ab64,23,61),(0x2db1c32e8aa5461f7248c0,24,24),(0x23ca0a061bde959e57ac0,24,43),(0x1edf596ecd2f32263cbc1e,24,58),(0x22bc93ad0c1ba97f6ed64,24,61),(0x110debd07e7d90268f4840,25,26),(0x182ff5dd9db4a733596fe,25,43),(0xb18f2eda9531cf438768,26,26),(0x344d1219fc01a596fc932,26,43),(0x81f375eeebb7f07b39a14,29,29),(0x8526be3c7564a61c5204,29,40),(0x61e1ee283ede7338680100,29,45),(0x1ff91c02b19bbe03dc1ad6,29,63),(0x175e5ea4e836057cbdce14,31,55),(0xbd117c1d8f9aa6200ca72,33,52),(0x103dfb94b10bb506bfa0b2,33,55),(0x4f3a3b9423417a85388f8e,33,63),(0x1138155c961dca621218bc,36,38),(0xbb58ac7df9fa379de81e,38,39),(0x4dea1fc266e673970beb0,38,47),(0x1505d3b9ca75499f3d40bb,38,48),(0x247af850bee743d7f943f,38,49),(0x161788737c17aa965a8f3b,38,59),(0x186c95613cb65ef0b59c7c,38,63),(0xad927820ff33e3441cbb8,40,47),(0x74a9b97e491ca2a38e42a,40,60),(0x612dab56ae298449fe598,41,59),(0x3254bfe889a7f5e56b3f5,42,55),(0x15c20b1a6b38f9d8bbf4e,42,57),(0x88043add8d852a6a20b6,42,60),(0x47cb7d11e4895edcd04c6,43,48),(0x2a953a2bc2217cb85dac3,43,49),(0x6dc72b230b6e0fb3e311,43,53),(0x67e53282a96547a58edb6,43,54),(0x13edded7fdb16173c5b2f5,43,63),(0x580a0db583005eddb869fd,61,61)]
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
theorem conclusion : AffineWireTree.Solves t5246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5246

namespace W113Vega13.C08.N5247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe3289,0x2011011001011,[.raw 2 0x3d75f75 10 0x13c02013a0137013006]⟩,⟨2,0x8a114d,0x1012011001011,[.raw 2 0x1df5f75 10 0x13c02013a0130012e06]⟩,⟨2,0xaad20c,0x1011011020011,[.raw 2 0x1d75ff5 40 0x4b3e01af3d03a93c01c83903903701962f0b2b062601b41d01821901d218280e500d07b61b013002]⟩,⟨2,0x1e22de0,0x1011011200011,[.raw 2 0x1d75ff5 31 0x1fa3c03a93b01af3901af35072a0d2901af271e1e1e161e1505ee15013002]⟩,⟨2,0x6e0a56c,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa3c053a05380a370535052d052c02190410040e1915013002]⟩,⟨2,0x627be5b,0x200100111100,[.raw 2 0x3fdf55f 25 0x130020a3c053a05380a370535052d052c02190410040e1915]⟩,⟨2,0xe82c06,0x100100211100,[.raw 2 0x37dfd5f 31 0x1300201fa3c03a93b01af3901af35072a0d2901af271e1e1e161e1505ee15]⟩,⟨2,0x2631ec3,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x3def5b7,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013302]⟩,⟨2,0x4b24089,0x120101010001,[.raw 2 0x37dddfd 14 0x1370132012d06013f0139013506]⟩,⟨2,0x338c8b4,0x110112001110,[.raw 2 0x35d7f57 6 0x13e02013b02]⟩,⟨2,0x1325c44,0x1101001211011,[.raw 2 0x177dd75 27 0x193c053b053705351e300a23021904130211020e0a011417013d02]⟩,⟨2,0x323bf4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x7887102,0x110211000011,[.raw 2 0x35f5ff5 8 0x133022404013f02]⟩,⟨2,0xd385a1b,0x1001020110001,[.raw 2 0x1f7f5fd 38 0x323d03903b02c53602c535193202f7314b300c2b0228642301fa2201b419641808b31b013e02]⟩,⟨2,0x6ba148,0x110201011001,[.raw 2 0x35fdd7d 16 0x13c013701320130012d0a013a020104]⟩,⟨2,0x5c6d41e,0x110201011011,[.raw 2 0x35fdd75 27 0x3c3c2837143523302d2c012b142750241221081d02106917013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5247.length) := [(0x3fa45,0,0),(0x7f520,0,1),(0x7f980,0,2),(0x7f5b9,0,3),(0x7f420,0,4),(0x7f4c2,0,5),(0x7f2c2,0,6),(0x7f8a0,0,7),(0x7f4ac,0,8),(0x7ef9e,0,9),(0x7f888,0,10),(0x7f43a,0,11),(0x7f82e,0,12),(0x3fdb5,1,1),(0x7fae4,1,2),(0x7f5c5,1,3),(0x7f6b6,1,4),(0x7f44a,1,5),(0x7f82c,1,6),(0x7efd6,1,7),(0x7f54e,1,8),(0x7f722,1,9),(0x7f3dc,1,10),(0x7f724,1,11),(0x7f910,1,12),(0x1dbc4bf4,1,25),(0x4f7ac9,1,43),(0x4f0140c8,1,55),(0x879a941d,1,56),(0x806dc77d,1,57),(0x83bbd21,1,62),(0x3fa8d,2,2),(0x7f57b,2,3),(0x7fb6c,2,4),(0x7f328,2,5),(0x7f5e8,2,6),(0x7ee6a,2,7),(0x7f36e,2,8),(0x7f9e6,2,9),(0x7f282,2,10),(0x7f8ce,2,11),(0x7f78c,2,12),(0xae558ae,2,48),(0x3faba,3,3),(0x7f59d,3,4),(0x7f5a3,3,5),(0x7f59d,3,6),(0x7f5b7,3,7),(0x7f5a5,3,8),(0x7f5c7,3,9),(0x7f5ad,3,10),(0x7f599,3,11),(0x7f5b9,3,12),(0x4431156,3,15),(0x31faca8,3,26),(0xee00f06,3,33),(0x502e9b8,3,43),(0x21508e31,3,55),(0x27fe9c45,3,61),(0x3f988,4,4),(0x7f48a,4,5),(0x7f234,4,6),(0x7f84a,4,7),(0x7f467,4,8),(0x7f115,4,9),(0x7f84c,4,10),(0x7f52a,4,11),(0x7f8ca,4,12),(0x3fc5b,5,5),(0x7f81c,5,6),(0x7f736,5,7),(0x7f673,5,8),(0x7f6e1,5,9),(0x7f4be,5,10),(0x7f41e,5,11),(0x7f214,5,12),(0x400a7,6,6),(0x7f3f4,6,7),(0x7f8fa,6,8),(0x7f562,6,9),(0x7f72c,6,10),(0x7f572,6,11),(0x7ed1a,6,12),(0x3fc64,7,7),(0x7f4d1,7,8),(0x7f571,7,9),(0x7f3bc,7,10),(0x7f42e,7,11),(0x7f2aa,7,12),(0x3fbd0,8,8),(0x7f865,8,9),(0x7f5b5,8,10),(0x7f68d,8,11),(0x7f199,8,12),(0x3fb5c,9,9),(0x7f801,9,10),(0x7f465,9,11),(0x7f8c7,9,12),(0x3f944,10,10),(0x7f6a2,10,11),(0x7f48a,10,12),(0x3fadb,11,11),(0x7fa04,11,12),(0x3fd35,12,12),(0x113e3d6a,13,60),(0xf962c26,14,60),(0xed305f3,15,60),(0x47436c,16,60),(0x2f3d27e,20,60),(0x2577312,22,60),(0x34798673,24,36),(0x25fff2c7,24,53),(0x3b323d94,24,59),(0x31ad31c,25,29),(0x14e9f99d,25,36),(0xdfa4718,25,47),(0x1490e4e5,25,53),(0x8a2eea7,25,55),(0x1461dc8,29,48),(0x625d3e4,29,59),(0x605f818,31,47),(0x1e8571e1,31,55),(0x8073ade,31,60),(0xd8e856f,32,48),(0xac5163b6,36,46),(0xb4329123,36,47),(0x4156b818,36,48),(0xceba6631,36,55),(0x734ca591,36,62),(0xe0ec2a,41,48),(0x111718,43,45),(0x194390d,43,53),(0x1fa761c,45,45),(0xcb3e576,45,55),(0x1306464a,45,59),(0x13eaf150,46,53),(0x311f422a,46,59),(0x3584d936,47,53),(0xd04fb6d,47,55),(0x49d4319c,47,56),(0x2dabc3eb,47,59),(0x5932cb81,48,55),(0x193e0b51,48,61),(0x475248b,49,55),(0x7b77ec6,52,55),(0x5d8f0afd,52,62),(0xb0109f97,53,55),(0x1674c677,53,57),(0x8300d4df,53,62),(0x10e05d8a3,55,59),(0x57fcdc36,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f6b5,![5,5,40,0,-7,-24,1,-17,0,23,-19,14,24]),(0x45e85,![2,2,18,0,-15,8,40,-24,-4,4,13,-4,-36]),(0x8db35,![25,0,25,0,20,-22,-40,1,-25,-13,-9,-1,32]),(19804,![13,-4,31,0,-9,-28,22,-28,-22,31,2,40,-24]),(0x712019,![4,0,-4,0,4,-2,2,-1,1,-2,-1,0,-2]),(0x852ae,![6,-25,-26,0,7,18,-7,37,-5,-40,8,-26,-11]),(0x6e012,![20,-8,-8,0,16,-27,-40,2,-11,-7,1,22,22]),(38738,![6,-40,-21,0,-1,-14,6,1,23,31,-10,-1,-10]),(0xc6e91,![4,-7,-15,0,-4,2,36,1,7,-13,10,2,-40]),(0x78cd0,![1,31,40,0,-1,-17,26,-25,-1,-6,1,12,5]),(0x129f1e,![22,13,-16,0,10,-18,-22,-10,-17,27,-5,40,-26]),(0xc768e,![4,-20,-18,0,17,6,-38,28,0,-24,-9,-24,40]),(0x2189a09,![0,4,2,0,1,0,-3,-1,-2,1,-1,1,2]),(0xfe736,![27,-15,-40,0,33,-5,6,-21,0,31,-28,6,-5])]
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
theorem conclusion : AffineWireTree.Solves t5247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5247

namespace W113Vega13.C08.N5249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x517ea5284b4c30bbcbe20,0x110010000112,[.raw 2 0x35f7fd7 25 0x13d0130012f060f3b052d0a24022102170414021214031411]⟩,⟨2,0x974c7810079e055cc1d0c,0x200100111100,[.raw 2 0x3fdf55f 25 0x130020f3d053b05350533052d04140211020e020d0a031915]⟩,⟨2,0xc58b62b2d0e518e02020,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c01370131060133020304]⟩,⟨2,0x140b9d8a86648ed5e3dc6,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf3d053b05350533052d04140211020e020d0a031915013002]⟩,⟨2,0x1017834dbc5e267ed7238,0x110010001112,[.raw 2 0x35f7f57 31 0x13d0130012f020308233b0f3a0534142402210220061d0617021402132d15]⟩,⟨2,0x1a64f1bc5866d1624970a,0x100100210100,[.raw 2 0x37dfddf 31 0x13c020f3d143b0a390f330a27021d021c021902170416061402123203281b]⟩,⟨2,0x11132d1045e36fa1de35a,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x9f0c7e8d010e15786ef46,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0xc021760b4f4b90cda4622,0x210010000111,[.raw 2 0x3df7fd5 14 0x13d0130012f0601370131012c06]⟩,⟨2,0x37d2d9dd0f7e6dc2d9cd4,0x1121001010011,[.raw 2 0x177ddf5 25 0x53b0f370535052e021d021802140211020e0a031415013202]⟩,⟨2,0x1270dda93046c759d0c1c,0x1210011000011,[.raw 2 0x1df5ff5 21 0x13d0205350f30052f052c021d0218021604111411]⟩,⟨2,0x5bfffd1911360250ea80,0x1001210100100,[.raw 2 0x1f777df 28 0x13a023237192c012b19272d2401210a1f141d011701100191036417]⟩,⟨2,0x3214905c86df089b71ca8,0x1000120111100,[.raw 2 0x1fdf55f 23 0x283d28392330022b5024021e3218021102107d13013302]⟩,⟨2,0x58486feb58ff1f0c642,0x1001210100110,[.raw 2 0x1f777d7 14 0x13a02010401370132012d020308]⟩,⟨2,0x1569f8f2452b96e1f3ea6,0x1010010200111,[.raw 2 0x1df7fd5 33 0x1c33d019b3c553b733a50394b3728342d2f062b019b274c160c1502d919012c02]⟩,⟨2,0x3419013656cfa87eb9eb2,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013102]⟩,⟨2,0x10fe47e9f940694b80af8,0x112001011011,[.raw 2 0x35fdd75 8 0x12e020304013a02]⟩,⟨2,0x1f3f63e232e770f09f530,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13202053d0a3b05370535053305300a23021a0413041114011917]⟩,⟨2,0x4972f68e604152292fe08,0x1001010101112,[.raw 2 0x1f77757 22 0x13d013b01310130012f020302010e01370132012d06]⟩,⟨2,0x21fef5b72a1a3686e7e26,0x100100110200,[.raw 2 0x37df5ff 16 0x13c02013901370131012f012d02030c]⟩,⟨2,0x8cbee2bee8e317ad7004,0x1101001210001,[.raw 2 0x177ddfd 34 0x323d733c01c33b1e383c371e366e35012b01e623181952124211240e03e51b012702]⟩,⟨2,0x2e97901f2e5533dce1dfa,0x1001010101102,[.raw 2 0x1f7775f 32 0x13d013b01310130012f02030c019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x1b5c8957fec76f39ae4da,0x210010001111,[.raw 2 0x3df7f55 16 0x13d0130012f020308013a0137012c06]⟩,⟨2,0x3b67c4ea86d7935c4f602,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370131012d06012702]⟩,⟨2,0x31275d376161bd768cd92,0x110110200100,[.raw 2 0x35d7fdf 26 0x193d643c193632356432032a02260a1e01af11013b0203020106]⟩,⟨2,0x11ce9d0a89ec82f5e84e,0x10210101110,[.raw 2 0x3df7757 10 0x1270201370131012d06]⟩,⟨2,0x2d569cddfcf3faa9480c8,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x13b0203040a3d413c0535322f02290527161e041412107313]⟩,⟨2,0x9a42545c001a32ce7240,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0205a3391b2b012a012909e22414210a180a170492140298100fd015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5249.length) := [(0xc90efe502e2eb92c02648,1,20),(0x96640cf76f008dc442f98,1,30),(0x40faaa304465c53621812,1,42),(0x11ed048797d04821f5456,3,38),(0x3f390db3b6af814ac8020,3,40),(0x910ccc500a0a8ede3db0,3,41),(0x3f60b8cb8587211478cae,3,43),(0x72876dee7e4631a9198b6,14,47),(0x7c03c003b428bb4e54e3c,14,61),(0x64640f1ef1c8f31391ff2,17,47),(0x9e309754d67e45147ff76,18,55),(0x2c5571405e0e332cacfae,19,55),(0x7fc725fd7e5d24d7b493c,20,36),(0x19191d9e5158887c69d83a,20,59),(0x8cb67565ceab109616b0,24,43),(0x542c805eaa57467428c32,24,47),(0x18c9a1541c21bd7c502522,24,49),(0xd2b097dd29786959b72de,24,59),(0x17cfc59d40038c962f666,25,43),(0x98aac6fd8433a781c4728,25,47),(0x101d1f41c3970014de6ec4,25,57),(0x358585bc35210d725a3ef8,29,36),(0x1958b1f9a098a3512fb458,29,45),(0xeaaf97e2223e84ff7cff2,29,53),(0x9b798cf694c50dc2bd3ea,29,59),(0x59fd11097c1f07983e376,29,61),(0x4a03106666e9f16099c6c,30,47),(0x712b84604fe9a22f0e182,30,57),(0xe01831204d854538a2fe,31,53),(0x2228bab1ab7c55f6c55582,31,57),(0x50d477e958ea8e60a0f6a,32,48),(0x548cf6c7d3b15c6ccdf80,32,60),(0x19d86f623f1a924ba92720,33,44),(0x138c06b30500f883e6b042,33,53),(0x2cd7b94cf6f8e7565b5d0,33,61),(0x1bfa89a7f2e24cca869d8,36,40),(0x3a73b4dad7ceada9d44b6,36,43),(0xab1c8a9dbc25bb9d0366,38,45),(0xc01e5a77496935d12194,38,47),(0x248c3e58f80badca334e9,38,61),(0x38c83d337138ef913a5e2,39,53),(0x9b56a0b894aba2865444,40,59),(0x1e34169e541c18f0b3fe,43,43),(0x1e03411d124fd75338ec9,43,44),(0x535cfd41cc85422b79d9,43,50),(0x14143531027a0d68fcf6e,43,53),(0x4276f49612627c21631b,43,59),(0x771b3c1ba449cef93e894,43,61),(0xd289706fd05c6e8ea4586,44,52),(0x6fe1759694b2cfe0985df0,44,59),(0x2159f8ca711f3c1618bc91,46,61),(0x196cab994dca2b8a2411f0,47,56),(0x3173a3b9ff38a264797ec1,47,61),(0x3271ef53afbd0c838f3318,48,48),(0x19a6c8d0824e25aadca042,48,57),(0x4855ec235c90042b9e29cd,49,55),(0x3f153f736bb6b390dc30b2,50,50),(0x19d8efe876bb9e0414e3b3,50,53),(0x451b02657dfce2c808b73e,52,55),(0x166021a082549df88836fa,55,59),(0xdf183525f7926ed58b15c,55,61),(0xd36217ae939afa61725de,57,60),(0x20eb97ba8e7ad076049f2b,59,59),(0x9a7dd549b19c390db9255,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5249

namespace W113Vega13.C08.N5250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,41862,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,14748,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,39519,0x112011000011,[.raw 2 0x35f5ff5 10 0x13302013d0137013106]⟩,⟨2,23161,0x112011001011,[.raw 2 0x35f5f75 12 0x133020304013d013a013706]⟩,⟨2,0x1b959,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,2410,0x110211000011,[.raw 2 0x35f5ff5 12 0x133022404013d0137013106]⟩,⟨2,55495,0x20110101100,[.raw 2 0x3fd775f 25 0x13202053b0f370535052e021d021802140211020e0a031415]⟩,⟨2,94840,0x110110001112,[.raw 2 0x35d7f57 32 0x1c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719013b02]⟩,⟨2,63790,0x1101001210011,[.raw 2 0x177ddf5 27 0x53b0537053505300a230219021302120211020e14011417013202]⟩,⟨2,3190,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0137013106013302]⟩,⟨2,29627,0x1001001110002,[.raw 2 0x1f7d5ff 32 0x13b0201c83564344130082b0e2101a01f0e1c0e1b0e1a36181a144410049719]⟩,⟨2,0x1b15f,0x120101010001,[.raw 2 0x37dddfd 18 0x1370132012d06013d01390137013501310a]⟩,⟨2,37584,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x187aa,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13b027d357d30052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0x1f36a,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13d013a0137060133020304]⟩,⟨2,630,0x1001210100100,[.raw 2 0x1f777df 28 0x13a023237192c012b19272d2401210a1f141d011701100191036417]⟩,⟨2,75933,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,65167,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5250.length) := [(780,0,0),(2465,0,1),(1557,0,2),(1805,0,3),(1894,0,4),(1895,0,5),(1477,0,6),(1865,0,7),(1404,0,8),(2664,0,9),(1437,0,10),(1888,0,11),(1701,0,12),(439,1,1),(1979,1,2),(1789,1,3),(1010,1,4),(1019,1,5),(2255,1,6),(2144,1,7),(1972,1,8),(1350,1,9),(2532,1,10),(1276,1,11),(1949,1,12),(0x5bea5,1,17),(0x62a33,1,45),(0x1d4d03,1,48),(64373,1,49),(0x26aeb,1,59),(775,2,2),(1804,2,3),(2329,2,4),(2304,2,5),(1606,2,6),(1678,2,7),(1635,2,8),(1621,2,9),(1294,2,10),(1941,2,11),(1582,2,12),(884,3,3),(1759,3,4),(1776,3,5),(1770,3,6),(1770,3,7),(1789,3,8),(1747,3,9),(1768,3,10),(1763,3,11),(1748,3,12),(0xc1556,3,18),(67648,3,33),(48562,3,43),(0x1d2d14,3,44),(0x2ec67,3,45),(0x1fcd8f,3,54),(0x28fe51,3,55),(0x6c24c,3,60),(594,4,4),(935,4,5),(1959,4,6),(1705,4,7),(2592,4,8),(1166,4,9),(2401,4,10),(1708,4,11),(2185,4,12),(627,5,5),(2588,5,6),(1578,5,7),(2619,5,8),(1007,5,9),(2654,5,10),(1605,5,11),(1610,5,12),(841,6,6),(1470,6,7),(1199,6,8),(1887,6,9),(1698,6,10),(1983,6,11),(1288,6,12),(1017,7,7),(1477,7,8),(2441,7,9),(1614,7,10),(1701,7,11),(2074,7,12),(712,8,8),(1300,8,9),(1223,8,10),(2138,8,11),(1735,8,12),(1066,9,9),(2189,9,10),(1242,9,11),(2123,9,12),(586,10,10),(1985,10,11),(1182,10,12),(817,11,11),(1767,11,12),(1146,12,12),(21401,12,43),(0xa1b4f,12,60),(4879,14,53),(2278,20,60),(0xddf66,24,36),(0x43a33,24,59),(5903,25,43),(70692,25,45),(0x9d107,25,55),(0x451c7,25,59),(49873,29,48),(0x854a4,31,55),(30150,31,61),(57184,32,53),(29902,33,53),(0x130c61,36,47),(0x2560d,36,48),(0x3de714,36,55),(0xac486,36,56),(7888,36,57),(0x1b801d,36,60),(0x52b051,36,61),(11492,43,44),(4470,43,49),(40670,43,56),(12943,43,57),(30700,44,48),(0x9541a,45,45),(0x5c16a,45,48),(0x1a5fcc,45,55),(0x6ad0d,47,52),(0x1dd70,47,53),(0x1ea82,47,58),(0x56cf6,47,59),(0x5afd9,48,53),(0x30ece,48,59),(0x81b99,48,61),(0xbc790,49,61),(0xd5894,52,55),(0xbdeaf,52,57),(0x5c9c0,52,60),(48112,52,61),(0x1c9a75,53,55),(40026,53,57),(87078,53,60),(0xa8043,53,61),(18383,55,55),(0x1c17d3,55,59),(0x9dc37,56,61),(0x1b9c7,57,59),(0x106915,59,60),(0xe7caf,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e522,![0,1,4,0,-1,-1,1,-3,0,2,-1,1,1]),(608,![4,-6,6,0,12,-17,-36,10,0,-1,-13,3,40]),(328,![26,-40,9,0,-24,-29,19,11,14,-26,27,-17,8]),(49786,![1,-4,-1,0,2,3,3,-2,-3,1,-2,-2,2]),(3295,![21,12,-15,0,-14,-17,5,22,-23,40,2,-14,0]),(1010,![0,10,-21,0,4,7,40,5,7,19,-10,-13,-39]),(20547,![1,0,-2,0,4,3,-2,1,-4,-1,-3,0,0]),(95,![9,1,-24,0,37,33,-22,8,-40,-10,-27,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t5250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5250

namespace W113Vega13.C08.N5253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5248ce,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0xeb0f3f4,0x200100111100,[.raw 2 0x3fdf55f 27 0x130020f3d053c053a0f380f370a350a2d041902110810060e2d17]⟩,⟨2,0x3c7e0c6,0x100100111200,[.raw 2 0x37df57f 29 0x13002283d053c3c3a37392337372f232d012b0821022006110c0e6419]⟩,⟨2,0x88d0652,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x2c76806,0x1011011000211,[.raw 2 0x1d75ff5 29 0x283d053c3c3a37392337372f232d012b0821022006110c0e6419013002]⟩,⟨2,0x7f04249,0x1101001210011,[.raw 2 0x177ddf5 23 0x53705350534052d14230419021304110a011413013202]⟩,⟨2,0xa103168,0x110210000101,[.raw 2 0x35f7fdd 40 0x2c53b05a33a04f13803903701e13401e13202de307d2f182b042a01fa2414205a1f07841b013c02]⟩,⟨2,0x3fd9eb7,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d053a143705350a2e021d0218021604111913013202]⟩,⟨2,0x1ce3eee,0x110120001110,[.raw 2 0x35dff57 27 0x13b027d3a01963901963819310d2b012a07260182193c1203db13]⟩,⟨2,0x2e34dbb,0x1001021110001,[.raw 2 0x1f7d5fd 27 0x7d3a01963901963819310d2b012a07260182193c1203db13013b02]⟩,⟨2,0x2cb9f0f,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5253.length) := [(0x5561f,0,0),(0xaad10,0,1),(0xaab85,0,2),(0xaae1a,0,3),(0xaad64,0,4),(0xaae94,0,5),(0xaad05,0,6),(0xaadce,0,7),(0xaae66,0,8),(0xaacad,0,9),(0xaaeee,0,10),(0xaacd8,0,11),(0xaad12,0,12),(0x556a4,1,1),(0xaad93,1,2),(0xaadd0,1,3),(0xaad86,1,4),(0xaad26,1,5),(0xaad77,1,6),(0xaae18,1,7),(0xaad7e,1,8),(0xaaced,1,9),(0xaad64,1,10),(0xaad9c,1,11),(0xaada0,1,12),(0x2a79185e,1,55),(0x55412,2,2),(0xaaf93,2,3),(0xaae3d,2,4),(0xaafdf,2,5),(0xaad7a,2,6),(0xaabf5,2,7),(0xaaf5d,2,8),(0xaac40,2,9),(0xab07f,2,10),(0xaac49,2,11),(0xaabc7,2,12),(0x554c9,3,3),(0xaac94,3,4),(0xaae84,3,5),(0xaab9f,3,6),(0xaadd8,3,7),(0xaabc5,3,8),(0xaae2e,3,9),(0xaae2c,3,10),(0xaaaa8,3,11),(0xaadfc,3,12),(0x4d2fc50,3,25),(0x3be7295,3,36),(0x7a9b3900,3,45),(0x17f132dc,3,53),(0x55651,4,4),(0xaadd2,4,5),(0xaad05,4,6),(0xaad96,4,7),(0xaad58,4,8),(0xaae07,4,9),(0xaad9c,4,10),(0xaad1e,4,11),(0xaad9c,4,12),(0x55558,5,5),(0xaae87,5,6),(0xaaeb0,5,7),(0xaace8,5,8),(0xaad2f,5,9),(0xaaaa0,5,10),(0xab00a,5,11),(0xaae50,5,12),(0x5560f,6,6),(0xaadfd,6,7),(0xaace7,6,8),(0xaad20,6,9),(0xaaea3,6,10),(0xaab69,6,11),(0xaada9,6,12),(0x8e81a57d,6,53),(0x55540,7,7),(0xaae1a,7,8),(0xaaeeb,7,9),(0xaae16,7,10),(0xaacee,7,11),(0xaac52,7,12),(0x55625,8,8),(0xaadad,8,9),(0xaacb2,8,10),(0xaacf8,8,11),(0xaae0a,8,12),(0x555e1,9,9),(0xaadd9,9,10),(0xaad97,9,11),(0xaad8b,9,12),(0x55539,10,10),(0xab00a,10,11),(0xaae50,10,12),(0x554d2,11,11),(0xaad06,11,12),(0x55657,12,12),(0x380edda,12,43),(0x6fa4446,13,61),(0x97fadc5,14,47),(0x1fd9be9,14,52),(0xb111b84,14,61),(0x9b84a5,16,43),(0x57c31d4,17,53),(0x71d88f,19,61),(0x663292,20,43),(0x6149e6f,21,61),(0x25d6e5,22,43),(0xfbd1280,23,61),(0x1deb8926,24,36),(0x1d6b5254,25,45),(0x7cdbc31,25,47),(0x125938df,25,48),(0xc6645e8,25,52),(0x18eca531,25,55),(0x1107da3,26,61),(0xa89bdae,27,61),(0x975904b,31,45),(0x1c5db887,31,55),(0x6d79c68,32,36),(0x19f9db6,33,53),(0x604f73d,35,43),(0x7a0fd05,35,45),(0x5e4d0db9,35,59),(0x1038f4f,36,43),(0x1a7b7b7e,36,45),(0x7898c871,36,47),(0x8e34f162,36,48),(0x2277fc6b,36,50),(0x3d3729de,36,56),(0xbd87085,36,59),(0x261e78,40,43),(0x179cdbd,43,50),(0x2a62529,43,53),(0x24b1e31,43,54),(0x2ee72b7,43,56),(0xfb8cb1,43,58),(0x354f7327,45,45),(0xba7d763,45,52),(0x993ff72,45,53),(0x4a0bc85d,45,55),(0x68a53e6,47,53),(0x7b1bbfa,47,55),(0x1f74f682,47,56),(0x1be2c26a,47,58),(0x6038680,47,59),(0x2bfa6617,47,61),(0x17373341,48,53),(0x10bcd353,48,60),(0x2ca9647,49,53),(0x362b16d5,50,50),(0xc6e40a6,52,52),(0x3a2263d0,52,55),(0x55a9691,52,58),(0x5d0f7db9,52,59),(0x253a09c3,53,59),(0x55c2d1c,53,60),(0x10860cb5,54,61),(0x1d7d176a,55,58),(0x8b8dd1,56,57),(0x11758089,56,58),(0x54ebdf9d,56,59),(0x23d4c936,58,58),(0x3defb9a7,58,59),(0x14ef8b91,58,61),(0x1cf52782,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5a522,![14,-2,40,4,-3,-32,11,15,-10,4,-34,29,14]),(0x6c1e928,![0,1,-1,1,1,0,-4,-1,1,1,-1,0,4]),(0x31eb12b,![1,1,1,0,-1,1,1,-4,0,3,-1,0,-1]),(91481,![12,11,6,0,-8,7,12,-40,3,33,-7,3,-9]),(0x1015d5,![5,3,27,-40,-13,9,-18,7,-17,9,6,-26,8])]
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
theorem conclusion : AffineWireTree.Solves t5253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5253

namespace W113Vega13.C08.N5255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x11f080b39ddfbe6cb50f440e,0x210010000111,[.raw 2 0x3df7fd5 18 0x13e013701310130012f0a01370131012c06]⟩,⟨2,0x749b26cb562b4d3d59768ec,0x110201011001,[.raw 2 0x35fdd7d 14 0x1370132012d020308013a020104]⟩,⟨2,0x3435260f257c87900b163a6,0x210010001111,[.raw 2 0x3df7f55 20 0x13e013701310130012f02030c013a0137012c06]⟩,⟨2,0x4ccfbff4d2084aafb2a4b34,0x110020001111,[.raw 2 0x35fff55 25 0x13e013701310130012f02030c193e193c193a012b0126190b]⟩,⟨2,0x1189f983ebe6b8f3097815c2,0x200100111100,[.raw 2 0x3fdf55f 21 0x130021e3e1e3c053823371e3523310128160e5a11]⟩,⟨2,0x35aba7cd7ccc2750045a77e,0x100100210100,[.raw 2 0x37dfddf 32 0x13d023c3e463c2d392338053705340128041d041c0c172c160215061201911b]⟩,⟨2,0x9ff4becc45543fd80565654,0x100100110200,[.raw 2 0x37df5ff 16 0x13d02013901370131012f012d02030c]⟩,⟨2,0x2710491c41bd3c57a864a3c,0x1011010001211,[.raw 2 0x1d77f75 16 0x1370131012f020308013d0139012d06]⟩,⟨2,0xe30c4cb72e84c06ac720898,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x725e45d3052b124ef4acb24,0x100100121100,[.raw 2 0x37df75f 23 0x13002053e053c053905380f370a2f021d061802170f13]⟩,⟨2,0x7bbc350e7b73258c0dfe5a,0x1100100110200,[.raw 2 0x17df5ff 16 0x13d01370131060139012f012d020308]⟩,⟨2,0x65bf58eda1757cd86ca72b2,0x11010001112,[.raw 2 0x3d77f57 29 0x12f0203041e3e193d053c233a0f391e37012b28240220021518124117]⟩,⟨2,0x3adb35a79b845463b8a6f6c,0x1110001010021,[.raw 2 0x15fddfd 14 0x13702013e013c01310130012f0a]⟩,⟨2,0x2a737b0859d592ecf56e3dc,0x1120001010011,[.raw 2 0x17fddf5 21 0x1370205380f320a2f052c021c0218041402111911]⟩,⟨2,0x5d20fbe9ff39e1cf5ae5da,0x1120001011011,[.raw 2 0x17fdd75 12 0x137020304013a0132012e06]⟩,⟨2,0x2a4749782a97ae21c1c58e2,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x3f8b5bbc58016dc735db5be,0x1121001010011,[.raw 2 0x177ddf5 23 0x53c053814370535052f021d0218021604111413013202]⟩,⟨2,0xd35522bd11c6cd273c2a82a,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x6600cf984848839fe65f5a0,0x101201010011,[.raw 2 0x377ddf5 12 0x12d02010401370132013106]⟩,⟨2,0x6b631677675ce30971048c,0x101201011011,[.raw 2 0x377dd75 14 0x12d0203020106013a0137013206]⟩,⟨2,0x281b9d7aba3c44f8a7b11e8,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13202053e053d053c05370a350f34052e052d1e230a19021308112319]⟩,⟨2,0x397892639e0fc964823632a,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x7e4e2d58501399957b3baa,0x1101001211001,[.raw 2 0x177dd7d 29 0x1370131012d022302030a013e013d013c013a01370132012f01270211]⟩,⟨2,0x6adaea49cddcb8428f53382,0x101101010002,[.raw 2 0x375ddff 27 0x12d020a3e053d14390a3405320531012b02190a16021204102817]⟩,⟨2,0x3400c9cf5edfe665e56192,0x101101011002,[.raw 2 0x375dd7f 33 0x12d020304193e143d053c1e3a0f3919370a340a32012b052702190e160215321b]⟩,⟨2,0x6f6671677941018232947e,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0205a3391b2b012a012909e22414210a180a170492140298100fd015]⟩,⟨2,0x1fe2eae05a52472f44f997c,0x1100101110200,[.raw 2 0x17dd5ff 31 0x193e323d323a2d393237142d012b3c24022002192011020e6919012f020304]⟩,⟨2,0x9c00980af88985689e8d24,0x201100111100,[.raw 2 0x3f5f55f 25 0x5350f30052f052c021d0218021604111411013e0137013106]⟩,⟨2,0xef1ddf8a7a9165bcf238a2,0x10210101100,[.raw 2 0x3df775f 12 0x1320201370131012d020108]⟩,⟨2,0xf4e9282fb3359e5686d1c8c,0x110011000021,[.raw 2 0x35f5ffd 14 0x13e02013c013701310130012f0a]⟩,⟨2,0x61ca8db6a34cf4fcb05c8b6,0x1001121111000,[.raw 2 0x1f5d57f 33 0xf3e193c05390f3805360a2402200c18041702112315013e013701310130012f0a]⟩,⟨2,0x180e26f6dd3a55628ee7dc8,0x1010010101112,[.raw 2 0x1df7757 27 0xa3e053d14390a3405320531012b02190a16021204102817012d02]⟩,⟨2,0x3e3d32e3ec3fec5a1230a4a,0x1001100111120,[.raw 2 0x1f5f55f 14 0x13c013701310130012f0a013e02]⟩,⟨2,0x2700f2430cc0fa5a9fe8458,0x1001021110001,[.raw 2 0x1f7d5fd 29 0x7d3a01963901963819310d2b012a062801260182193c1103db15013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5255.length) := [(0x7b03985c5103201bbbd157e,3,40),(0xee0a95f2cfe6758c0ed2d5a,13,47),(0x23de4c1945ff8aa368798d38,13,52),(0x2d7f237d285dab36d6907a0,14,47),(0x1789d236d54bf4572c9a9258,14,53),(0x1334b6fd8ffd40adab721d70,14,55),(0x143ba7106d486a6f64c0fd0a,15,48),(0x19152f5199d06931fbe6c58,16,16),(0x39ba9fb3e281a946d71271e,16,43),(0xbc5d73533b00ce7dc23cc28,16,48),(0x22bae2a36ff1a2bb9fc5624c,16,52),(0xc1c5cebb019440ec7227ec4,17,17),(0xcc27dd239709c903acbfea0,18,29),(0x158c2beedece5d33484758,18,43),(0x37c3575bfc402df8ab335af6,19,60),(0x61445ecc0089ba2123897c,20,25),(0x30dea33a1a4f2ecf309ab7b0,20,57),(0x15855666165fa92b0bd905e2,21,47),(0x15b4fe0c0c0f367f91f3e1e8,22,62),(0x3cdb0673e04fa112476593e,23,60),(0x7da0e38b1930058b7f41154,24,24),(0x83ebf510872d1f556869332,24,58),(0x2e88bc1256f823f4c6d3370,25,43),(0x910c7b5b0af19d75dc8ab28,25,60),(0x1b244da2a5c76d9b9a53d046,27,62),(0x17986ec3dd031f4d3a30eeae,28,60),(0x4f278d9b1933e52649f1ae0,29,31),(0x1cd803cab33880c5f42dc6d6,29,45),(0xb6cc1a777113936ca79d698,29,62),(0xc6cff2d72ff989926a18d2e,30,39),(0x490fc4214396130fad881c,31,33),(0xf4449982077ebb6d9c1d0ec,32,32),(0xd0ddda85905d14303584a,32,43),(0x1d0a6237e546d6b80dd5b0cc,33,62),(0x25a4a9d5b4f756f76325268,36,42),(0x258ea298c9e87cc9690f9d,38,43),(0x6fa139830f5bf5d920544c,38,49),(0xd057e309640eab80bc2dc1,38,52),(0x626f4cf3af427921b535774,38,58),(0x83f5308f42e85c15fb6e371,38,60),(0xc8bc88b753fdb73678825c8,38,62),(0x84bd86e326e1aa7fd32dae,40,43),(0x294de2489541efe1bed6200,40,47),(0x2f4d25357ad370271937525,40,50),(0x3eaa72bb14fd55a37b20f1,41,43),(0x34725bb64dcebccdc52350d,41,60),(0x3387395c1f27cc3ce743e40,41,62),(0x41e7568c395179ef54dbed5,42,47),(0x3c05ce7a02c5dfd11beb347,42,50),(0x14ac1664ff417357ab1d1ee,42,55),(0x6922c72487441b9a94a4325,42,60),(0x335b73b4c6a3655326c881b,42,61),(0x2ba1c087b0c839e46f49540,42,62),(0x32dd19104adce2f272ac9ec,43,44),(0x28f42d9adccafa3d504e2cc,43,55),(0x207d49d2fafce593050466b,43,60),(0xf7b9a12bdb5193fabc897a,43,61),(0x320b18d2a4688ff49080480b,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5255

namespace W113Vega13.C08.N5256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6c3c3b5,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x1ddada2,0x1012010001111,[.raw 2 0x1df7f55 16 0x1370131012f020308013d013c013806]⟩,⟨2,0x60d6cf,0x200100110100,[.raw 2 0x3fdf5df 25 0x13d020a3c0f3814370a350f31021f02190210040e3c031e15]⟩,⟨2,0x7de8560,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020a3c0f3814370a350f31021f02190210040e1e13]⟩,⟨2,0xc8785f,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13d01370131060133020304]⟩,⟨2,0xc6de6a,0x1011011000211,[.raw 2 0x1d75ff5 14 0x13901370131012f012d0a013002]⟩,⟨2,0x5793624,0x100100110200,[.raw 2 0x37df5ff 16 0x13d02013901370131012f012d02030c]⟩,⟨2,0x69e543b,0x110210000101,[.raw 2 0x35f7fdd 38 0x1b43d193b01eb3a01f538018c3601a53455325f2f062b01822410205a1f0c1d03fe1b013c02]⟩,⟨2,0x6c6513d,0x120101010001,[.raw 2 0x37dddfd 14 0x1370132012d06013e0139013506]⟩,⟨2,0x3a8ecdb,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13e02013302]⟩,⟨2,0x52ef596,0x110120001110,[.raw 2 0x35dff57 29 0x13b027d3a01963901963819310d2b012a062801260182193c1103db15]⟩,⟨2,0x5df76cc,0x1101001210011,[.raw 2 0x177ddf5 23 0x53705350534052d14230419021304110a011413013202]⟩,⟨2,0x3d00ae,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x1370131012d022308013b02]⟩,⟨2,0x17f4b6a,0x1001021110001,[.raw 2 0x1f7d5fd 29 0x7d3a01963901963819310d2b012a062801260182193c1103db15013b02]⟩,⟨2,0x2d5f3c8,0x1121001010011,[.raw 2 0x177ddf5 25 0xf3e053c0538193705350f2e02140212040e020d2815013202]⟩,⟨2,0x27f0aba,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x842640,0x110201011001,[.raw 2 0x35fdd7d 14 0x1370132012d020308013a020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5256.length) := [(0x7b580,0,0),(0xf6a99,0,1),(0xf6cc2,0,2),(0xf6d6f,0,3),(0xf6857,0,4),(0xf6e40,0,5),(0xf71ec,0,6),(0xf6e72,0,7),(0xf69fc,0,8),(0xf705d,0,9),(0xf6c07,0,10),(0xf6a63,0,11),(0xf6cf1,0,12),(0x7ba65,1,1),(0xf7197,1,2),(0xf6bcd,1,3),(0xf6cde,1,4),(0xf6e29,1,5),(0xf6469,1,6),(0xf697d,1,7),(0xf6b15,1,8),(0xf6860,1,9),(0xf6e8a,1,10),(0xf69fa,1,11),(0xf7118,1,12),(0x4f5c5dd,1,55),(0x7b7a0,2,2),(0xf6bb0,2,3),(0xf6cd7,2,4),(0xf6e54,2,5),(0xf66e6,2,6),(0xf6a0c,2,7),(0xf6a21,2,8),(0xf6982,2,9),(0xf6f77,2,10),(0xf6875,2,11),(0xf6f13,2,12),(0x7b611,3,3),(0xf6d4d,3,4),(0xf6c24,3,5),(0xf6c4f,3,6),(0xf6c55,3,7),(0xf6c10,3,8),(0xf6c33,3,9),(0xf6c41,3,10),(0xf6c31,3,11),(0xf6c37,3,12),(0xbd9fbaa,3,17),(0x1e213ed9,3,23),(0x6f94e9d,3,27),(0x5be448,3,43),(0x50b8815,3,45),(0x542e7115,3,52),(0x460d8fac,3,58),(0x7b55a,4,4),(0xf6d97,4,5),(0xf6eaf,4,6),(0xf6d8d,4,7),(0xf6d16,4,8),(0xf6dfb,4,9),(0xf697e,4,10),(0xf6e00,4,11),(0xf6cd6,4,12),(0x7b82c,5,5),(0xf6d6c,5,6),(0xf6d24,5,7),(0xf65d1,5,8),(0xf6d74,5,9),(0xf6a71,5,10),(0xf6611,5,11),(0xf7105,5,12),(0x7b77a,6,6),(0xf6f3e,6,7),(0xf6805,6,8),(0xf7018,6,9),(0xf6aeb,6,10),(0xf67fd,6,11),(0xf6f1f,6,12),(0x427fa46a,6,53),(0x4d5381e2,6,56),(0x7b6d5,7,7),(0xf6b1e,7,8),(0xf6cf9,7,9),(0xf6c19,7,10),(0xf6a81,7,11),(0xf6b47,7,12),(0x7bb68,8,8),(0xf67da,8,9),(0xf6e5e,8,10),(0xf7630,8,11),(0xf666b,8,12),(0x7b8f8,9,9),(0xf68a3,9,10),(0xf6abd,9,11),(0xf6e1c,9,12),(0x7b8fe,10,10),(0xf6be4,10,11),(0xf6a94,10,12),(0x7bbd7,11,11),(0xf6774,11,12),(0x598e800,11,55),(0x7b70c,12,12),(0x5ca8670,14,55),(0x61bd049,19,55),(0x4984096e,24,36),(0x2b5a8,25,43),(0x10e411b0,25,45),(0x6374520,25,47),(0x2377ad8b,25,55),(0x1fd3e04,25,60),(0x6068edc,26,55),(0x3c5add,30,43),(0x18a1254f,31,55),(0x56cb242,31,56),(0x24b90691,32,36),(0x3ca4982,35,43),(0x3380066f,35,59),(0xc750dd,36,43),(0x4873e1bf,36,47),(0x2fa9f5c9,36,48),(0xf61921d,36,56),(0x30d40fee,36,57),(0x38f77f7b,36,59),(0x4ed30843,36,61),(0xb0f05,40,43),(0xba140,43,43),(0xea2069,43,44),(0xea664f,43,50),(0x1c464df,43,53),(0x1fe27a8,43,54),(0x3ea6097,43,56),(0x70bed8d,44,45),(0x17df5bdc,45,45),(0xcbe0170,45,53),(0x4eccc247,45,55),(0x228b38b0,45,59),(0x26c55357,45,60),(0x318e917a,47,52),(0x3451e917,47,56),(0x2ef84adb,47,57),(0x50944b4a,47,58),(0x7f1286f,48,48),(0xdc94d8e,48,55),(0x1390535,48,60),(0xadd758b,50,56),(0x7f46d7,50,61),(0x490ba805,52,55),(0x757ab0b,52,57),(0x2c73a13d,52,59),(0x85d9091,53,55),(0x15b99dd8,53,59),(0x3fc8dc6,55,58),(0x2c57030,55,61),(0x51c92b9,56,56),(0xee4d5ee,56,57),(0x53f6f966,56,59),(0xd46d349,57,57),(0xa99e0e9,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x934ac,![5,-12,25,0,-2,-30,-11,17,-4,7,-24,19,40]),(0x4984d,![14,-34,-29,0,7,4,-40,14,0,-16,29,-32,29]),(0x3456a,![9,23,30,0,-24,18,6,-8,-40,18,16,-36,23]),(0x1502fd4,![3,-2,3,0,-3,-2,-1,0,0,0,0,0,4]),(0x82a00,![9,-18,-8,0,-9,-2,-5,13,6,-25,40,-28,-6]),(0x25004,![12,-40,-23,0,-6,-31,15,1,26,17,1,37,-28]),(0x6a3c7,![29,-37,-24,0,15,19,37,18,-40,28,-23,-35,13])]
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
theorem conclusion : AffineWireTree.Solves t5256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5256

namespace W113Vega13.C08.N5257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x23a9494,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13202053705350534052d14230419021304110a011413]⟩,⟨2,0xf1ed9b,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x11ce971a,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c020104012c020c04]⟩,⟨2,0x32b63ba,0x210010001111,[.raw 2 0x3df7f55 14 0x13c0203020106013a0137012c06]⟩,⟨2,0x87f4a3,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x1fa07e3,0x1001210100100,[.raw 2 0x1f777df 31 0x13a02053b6937322c022b37275a240221141f281d0217021202a20301cd19]⟩,⟨2,0x1aace44,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x6e17f9a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x1bdafac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x68fe7d9,0x1101001210011,[.raw 2 0x177ddf5 23 0x53705350534052d14230419021304110a011413013202]⟩,⟨2,0x2b1bbe6,0x110120001110,[.raw 2 0x35dff57 32 0x13b02193c01963a0196390196380d2b072801260196190a170a15461104a617]⟩,⟨2,0xb00881,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x20b5945,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x321db78,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x5f63e4c,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x128a727,0x110201011001,[.raw 2 0x35fdd7d 14 0x1370132012d020308013a020104]⟩,⟨2,0x6a8c7f,0x110201011011,[.raw 2 0x35fdd75 31 0x53b6937322c022b37275a240221141f281d0217021202a20301cd19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5257.length) := [(0x6a5cd,0,0),(0xd4835,0,1),(0xd47aa,0,2),(0xd493e,0,3),(0xd47d7,0,4),(0xd48de,0,5),(0xd4a64,0,6),(0xd49a4,0,7),(0xd498c,0,8),(0xd4a86,0,9),(0xd4c4f,0,10),(0xd484c,0,11),(0xd4870,0,12),(0x6a58d,1,1),(0xd4bcf,1,2),(0xd497d,1,3),(0xd4b5c,1,4),(0xd4811,1,5),(0xd4903,1,6),(0xd4a53,1,7),(0xd48f3,1,8),(0xd4831,1,9),(0xd46a6,1,10),(0xd4bb5,1,11),(0xd4a2f,1,12),(0x1e667ae4,1,25),(0x46feca5a,1,48),(0x2db6349b,1,49),(0x57bc11dd,1,58),(0x6a6ab,2,2),(0xd49a8,2,3),(0xd4bf9,2,4),(0xd46fa,2,5),(0xd4819,2,6),(0xd4b3e,2,7),(0xd488a,2,8),(0xd473e,2,9),(0xd452b,2,10),(0xd4c9c,2,11),(0xd4b18,2,12),(0x6a4cf,3,3),(0xd4960,3,4),(0xd499b,3,5),(0xd4976,3,6),(0xd49ae,3,7),(0xd49a8,3,8),(0xd497b,3,9),(0xd49a2,3,10),(0xd499a,3,11),(0xd4997,3,12),(0x1413fcac,3,13),(0x846f8af,3,17),(0x1fdd97e2,3,19),(0x25c266d0,3,23),(0xb0eda61,3,25),(0x815517e,3,45),(0x2c9f2ed2,3,46),(0x921a53f5,3,53),(0x4e14d31,3,58),(0x6a5d6,4,4),(0xd490b,4,5),(0xd4825,4,6),(0xd487d,4,7),(0xd49af,4,8),(0xd49dd,4,9),(0xd4644,4,10),(0xd4a35,4,11),(0xd4c71,4,12),(0x6a72f,5,5),(0xd49c8,5,6),(0xd4683,5,7),(0xd4afa,5,8),(0xd4b7a,5,9),(0xd4b32,5,10),(0xd46a3,5,11),(0xd498f,5,12),(0x6a57f,6,6),(0xd4914,6,7),(0xd49d7,6,8),(0xd4a64,6,9),(0xd4b8e,6,10),(0xd491b,6,11),(0xd480c,6,12),(0x2432968f,6,25),(0x6483e4ec,6,44),(0x6a4cd,7,7),(0xd4a55,7,8),(0xd4b0e,7,9),(0xd4a2f,7,10),(0xd4960,7,11),(0xd4ba0,7,12),(0x6a45f,8,8),(0xd47e0,8,9),(0xd4980,8,10),(0xd49f7,8,11),(0xd479b,8,12),(0x6a382,9,9),(0xd49c9,9,10),(0xd49e8,9,11),(0xd45ee,9,12),(0x6a72d,10,10),(0xd47b5,10,11),(0xd4593,10,12),(0x6a5ac,11,11),(0xd4b9a,11,12),(0x6a49e,12,12),(0x4812f65f,12,47),(0x3b48874,20,47),(0x1cb63017,24,47),(0x1de926ca,24,57),(0x9f95754,25,25),(0x7bba5e7,25,35),(0xadb66,25,43),(0x999f0b0,25,45),(0x3a934860,25,47),(0xa32f59a,25,48),(0x1559ffc5,25,52),(0x3d72fb77,25,55),(0xf8e213a,25,60),(0xc95536b,29,35),(0xc79441f,29,45),(0x1e434,29,49),(0x649b1dc,29,52),(0x2381f9a3,31,55),(0x2a29d9a6,35,55),(0x16fe091e,35,59),(0x2ccd31c,36,43),(0x5b81cfd3,36,44),(0x6487baed,36,47),(0x3d2279ef,36,50),(0x2ebe20c4,36,53),(0x57e3597f,36,59),(0x3cb7f03,43,44),(0x1b185f9,43,50),(0x11d3e70,43,53),(0xd0405a,43,54),(0x1f38c17,43,56),(0x1d90ba4,43,57),(0x33800d,43,58),(0x7a037a7,44,45),(0x2a7f0f10,44,47),(0x248d127a,44,48),(0x41fbd144,44,52),(0x13a5bb2d,45,50),(0x227c9ef7,45,53),(0x3ea796fc,45,55),(0x2b8d57f0,46,57),(0x18af24a,47,54),(0x31852044,47,55),(0x740db460,47,56),(0x21fbcde,47,57),(0x9c8316e3,47,59),(0x1baaafcb,48,55),(0xa8f3317,48,59),(0x288429de,50,57),(0x838c01b8,52,55),(0x1b034a22,52,59),(0x29b3818e,56,57),(0x14e67022,57,57),(0x5c5c27af,57,59),(0x3fd19a68,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x102496,![6,-8,-13,0,14,15,2,26,-24,-40,-14,15,-36]),(0x4a4f3,![18,-23,-37,0,-24,23,15,-7,5,12,40,-23,-24]),(0x279569,![18,-27,3,0,3,-6,-40,18,-4,-14,4,-29,21]),(0x95a8d,![16,3,6,0,-17,-40,9,19,-4,-1,15,11,-8])]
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
theorem conclusion : AffineWireTree.Solves t5257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5257

namespace W113Vega13.C08.N5261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,76089,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,71378,0x1101001210011,[.raw 2 0x177ddf5 23 0x53c05390537053314230219041304110a011413013202]⟩,⟨2,4938,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,4351,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x18b18,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,99174,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x1f2b1,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,34867,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,88278,0x1010010001112,[.raw 2 0x1df7f57 11 0x13c02192c012b012a1907]⟩,⟨2,19964,0x110101020001,[.raw 2 0x35ddffd 16 0x1370132012d06013c013a012c020108]⟩,⟨2,23773,0x1001010121110,[.raw 2 0x1f77757 16 0x13c013a012c02010801370132012d06]⟩,⟨2,91222,0x1121001010011,[.raw 2 0x177ddf5 21 0x53c053905380f370a2e0219041404111411013202]⟩,⟨2,82913,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,45547,0x1001010121100,[.raw 2 0x1f7775f 26 0x13c013a012c06019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,55070,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,30981,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c013a012c022408013302]⟩,⟨2,42646,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13b013a012c022408013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5261.length) := [(4847,0,0),(9760,0,1),(9695,0,2),(9680,0,3),(9706,0,4),(9706,0,5),(9681,0,6),(9699,0,7),(9762,0,8),(9639,0,9),(9697,0,10),(9656,0,11),(9739,0,12),(0x22101f,1,1),(9660,1,2),(9670,1,3),(9715,1,4),(9701,1,5),(9673,1,6),(9751,1,7),(9632,1,8),(9647,1,9),(9708,1,10),(9737,1,11),(9663,1,12),(7483,1,14),(51352,1,20),(0x8b6e8,1,51),(0x1372bb,1,55),(4818,2,2),(9674,2,3),(9773,2,4),(9780,2,5),(9683,2,6),(9672,2,7),(9721,2,8),(9650,2,9),(9666,2,10),(9760,2,11),(9690,2,12),(4834,3,3),(9721,3,4),(9728,3,5),(9744,3,6),(9680,3,7),(9719,3,8),(9736,3,9),(9701,3,10),(9735,3,11),(9694,3,12),(0x8a9f3,3,24),(0x27a44,3,43),(0x154e2b,3,49),(0x13f426,3,54),(0x18ecd9,3,55),(0x172115,3,59),(4824,4,4),(9618,4,5),(9745,4,6),(9701,4,7),(9676,4,8),(9807,4,9),(9701,4,10),(9676,4,11),(9621,4,12),(4790,5,5),(9847,5,6),(9691,5,7),(9700,5,8),(9880,5,9),(9726,5,10),(9673,5,11),(9699,5,12),(4757,6,6),(9716,6,7),(9674,6,8),(9492,6,9),(9661,6,10),(9702,6,11),(9784,6,12),(0x257380,6,36),(0x29c05f,6,44),(0x878a2,6,53),(4842,7,7),(9758,7,8),(9685,7,9),(9704,7,10),(9679,7,11),(9808,7,12),(4732,8,8),(9736,8,9),(9758,8,10),(9790,8,11),(9482,8,12),(4699,9,9),(9637,9,10),(9720,9,11),(9787,9,12),(4855,10,10),(9676,10,11),(9750,10,12),(4814,11,11),(9811,11,12),(4765,12,12),(0x1a3957,12,25),(0x3a4c7a,12,48),(0x17af6a,12,57),(0x1a5f2,12,59),(0x32dd86,12,60),(45445,13,25),(0x2a299,14,25),(11313,14,55),(0x8ff50,14,60),(41437,16,60),(19685,17,17),(7031,17,25),(47919,17,55),(0x29d98,17,60),(0x35767,18,25),(81215,18,57),(18255,19,25),(90785,19,57),(0x374da,20,25),(0x39571,20,57),(0x5611c,20,60),(52944,24,35),(0x2a6b2,24,44),(11479,25,25),(0x76435,25,45),(0x54c50,25,46),(27883,25,57),(0x91165,25,58),(0x7f6ea,25,60),(0x4873f,29,36),(16520,29,53),(0x20971,29,56),(0x20cb3,31,55),(0x6360e,34,60),(0x3c08aa,35,36),(0x246412,35,55),(67831,36,43),(0x1269d6,36,44),(0x179d62,36,47),(0x1fc98,36,56),(10059,41,60),(55296,43,56),(0x3c8fc,44,44),(0xb0178,44,56),(0x20952d,45,55),(0x7ef8a,48,55),(15808,49,55),(0x494b1,50,50),(0x37b23,51,53),(0x52052,53,56),(0x7f2d9,53,59),(0x103beb,55,57),(0x12f85e,55,59),(34225,56,56),(0x290b1,56,57),(0x4cb97,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98840,![0,0,2,0,-1,-1,0,1,-1,0,-3,4,3]),(1134,![7,-13,-9,0,3,19,-14,16,-40,-17,5,22,-34]),(59118,![0,0,1,0,-2,-2,3,1,-2,4,1,1,-2]),(2048,![3,4,10,0,-21,-22,28,7,-16,40,12,6,-22])]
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
theorem conclusion : AffineWireTree.Solves t5261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5261

namespace W113Vega13.C08.N5262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,54710,0x1101001210011,[.raw 2 0x177ddf5 23 0x539053714230219021302120211020e14011413013202]⟩,⟨2,56055,0x10110201100,[.raw 2 0x3dd7f5f 23 0x132020539053714230219021302120211020e14011413]⟩,⟨2,56120,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x18fc8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,33343,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013a0203020106]⟩,⟨2,39311,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,42377,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0x1ca1b,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,22803,0x1001010121100,[.raw 2 0x1f7775f 24 0x13a020304019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x337aa,0x210010001111,[.raw 2 0x3df7f55 12 0x13b0135013006013c020c04]⟩,⟨2,65461,0x1010010201111,[.raw 2 0x1df7f55 21 0x193b0532012b1e242823101602130a104111013c02]⟩,⟨2,8991,0x1210010001111,[.raw 2 0x1df7f55 12 0x13b01350130020c08013c02]⟩,⟨2,68988,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,79604,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,18308,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306013302]⟩,⟨2,23454,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13b013a012c022408013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5262.length) := [(8051,0,0),(16068,0,1),(15747,0,2),(16193,0,3),(16353,0,4),(15921,0,5),(16391,0,6),(15478,0,7),(16042,0,8),(15587,0,9),(15758,0,10),(16317,0,11),(16314,0,12),(7452,1,1),(15912,1,2),(16161,1,3),(17131,1,4),(16277,1,5),(0x1d9167,1,6),(14642,1,7),(16016,1,8),(14150,1,9),(15675,1,10),(16470,1,11),(0x19503a,1,12),(0xdcb27,1,25),(0x22fc4f,1,36),(0x30f05b,1,55),(0x2c36c,1,56),(0xeac89,1,60),(7901,2,2),(15673,2,3),(15095,2,4),(16322,2,5),(14639,2,6),(17245,2,7),(16116,2,8),(16643,2,9),(16556,2,10),(14760,2,11),(15384,2,12),(8044,3,3),(16271,3,4),(15629,3,5),(16704,3,6),(15472,3,7),(16053,3,8),(15941,3,9),(15999,3,10),(16481,3,11),(16024,3,12),(0x12337e,3,24),(0x2ce45,3,30),(0x2be16,3,32),(0x2bd3d0,3,36),(0x1bff0,3,43),(0x8e17d,3,48),(77113,3,54),(0x1293b1,3,55),(0x322d0d,3,56),(0x1cb45c,3,58),(0x19d9b4,3,60),(7968,4,4),(15291,4,5),(16790,4,6),(15621,4,7),(16291,4,8),(16782,4,9),(16192,4,10),(16581,4,11),(15223,4,12),(7784,5,5),(15940,5,6),(16452,5,7),(15835,5,8),(17210,5,9),(16160,5,10),(15943,5,11),(14986,5,12),(6724,6,6),(16241,6,7),(16610,6,8),(15242,6,9),(15536,6,10),(15291,6,11),(17595,6,12),(7891,7,7),(15733,7,8),(15875,7,9),(16042,7,10),(15421,7,11),(16224,7,12),(7815,8,8),(15694,8,9),(15623,8,10),(16743,8,11),(15734,8,12),(6782,9,9),(15460,9,10),(15387,9,11),(17749,9,12),(7725,10,10),(16114,10,11),(16393,10,12),(7759,11,11),(17206,11,12),(6834,12,12),(0x1dcdb2,12,57),(0xe6dfb,12,59),(0xb4f3d,13,59),(0x1c8b7,17,25),(29376,20,57),(0x3e7f1,24,35),(0xc0914,25,35),(5330,25,43),(0x3db52,25,47),(0x2665a,25,49),(0x23285,25,55),(0xbbe9d,25,57),(0x39d68,25,58),(0x61e43,25,59),(0x23e6a,29,36),(0x1c8db,31,55),(0x1889c,32,36),(0x2bb8c9,35,36),(0x54bc97,35,55),(0x21ef3d,35,60),(0x1c86b,36,43),(0x19cc52,36,47),(0x1ba8e8,36,55),(0x3002e,36,59),(29025,43,49),(24233,43,53),(6767,43,54),(55170,43,56),(0xb492e,44,59),(0x15c414,45,55),(0x18aa6d,45,60),(48650,47,53),(0x4bb79,47,56),(0x430d2,48,48),(0x1e1e0,48,50),(0x6f547,48,53),(0x51df8,48,56),(0xc2b14,49,55),(0xc8b79,53,53),(46355,53,55),(0x32756,53,56),(0x2d951,53,57),(78380,53,58),(0x1237df,53,59),(0x32447c,55,57),(0x1b0b9c,55,59),(95394,56,57),(0x7082d,56,59),(0x19ca0e,57,60),(0x95576,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(805,![0,13,12,0,-9,-11,40,-14,-6,23,0,23,-31]),(334,![1,34,-14,0,-25,-7,-39,37,3,40,9,-16,-32]),(679,![3,0,-20,0,-8,-1,1,-24,36,20,30,-40,17]),(743,![6,19,25,-7,-2,-36,-18,-13,0,40,-19,10,20]),(718,![5,1,-9,-13,-15,-17,40,5,-4,30,17,15,-38]),(55692,![2,-4,-1,4,1,-1,0,0,-1,2,-1,-1,0]),(836,![13,13,-21,16,29,-13,38,-40,8,-21,-7,31,22])]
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
theorem conclusion : AffineWireTree.Solves t5262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5262

namespace W113Vega13.C08.N5265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x32872726a71e0215a,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013c013a012706]⟩,⟨2,0x1ce025faf59ef4204,0x1101001012011,[.raw 2 0x177ddf5 6 0x13c02013202]⟩,⟨2,0x2941b5f35aef9616,0x1121001010011,[.raw 2 0x177ddf5 21 0x53c053a05380f37041d0216021402111411013202]⟩,⟨2,0x4c89d567ac0e783e,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370131012d06012702]⟩,⟨2,0xb53bc0f8611c35b4,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x443b18309589fa644,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0xd57685f6275c36c2,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401370131012f06]⟩,⟨2,0xbc5878a6d4617398,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x1709ca601444ee4ee,0x1102001011011,[.raw 2 0x17fdd75 16 0x13c02013b013701320131012f02060c]⟩,⟨2,0x1ab6e87343dbed678,0x10210101100,[.raw 2 0x3df775f 12 0x1320201370131012d020108]⟩,⟨2,0x10126e12fe65cfd88,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,0x156d413121d490fcc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x288730c310ccfc4c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x7d68a3315eb94b54,0x1010010201111,[.raw 2 0x1df7f55 23 0x13d013701340131012f0127022404230211013b020604]⟩,⟨2,0x3ae0f83cc91a810e,0x1012010001111,[.raw 2 0x1df7f55 14 0x1370131012f020308013b020604]⟩,⟨2,0xee333db592fa2ed8,0x1001010101112,[.raw 2 0x1f77757 18 0x13c0131012f022402230a01370132012d06]⟩,⟨2,0x3fffa4ac77ea049a,0x1001021011001,[.raw 2 0x1f7dd7d 23 0x13d02323b193a1937322f012b012a32241e1e14106413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5265.length) := [(0xcf79d04ea7607ec,1,56),(0x3fccd8b34ecb2e98f4,6,6),(0x1d692f8b884b0ae0,6,25),(0x1bf9b10cf7350b996a,6,45),(0x16665dd769e55cd72,12,47),(0xb39388dd5f1e789d0,13,36),(0x5ed493fb0b6bf6dea,14,47),(0xc58ed583730111a04,14,60),(0x237d56cee63ec05b8,16,36),(0x4f61b3312a2702936,16,47),(0x5ebdf3023eb58b0,16,61),(0x21a0be020335131c8,17,25),(0x27bf105e1f02cb34c,17,60),(0x5b4561feb13b7d4cc,20,35),(0xa61841ce3fdb805b8,20,36),(0x20721abf98470a840,21,25),(0x4f0b63c4eb13d6660,22,36),(0xf02a950c947b86,22,43),(0x6d7930470f66c0fac,24,35),(0x95b29224049b776ca,24,60),(0x11d26db4c987508cc,25,25),(0x42367ee029f2c689c,25,35),(0x345b0b1a0514e3e9a,25,45),(0xa2bf3f68f1fdce1e0,25,60),(0xd3a7753bf45d52e08,26,36),(0x53ddedc0927c7eaba,29,45),(0x2d67b89c2209e8f7a,29,57),(0x204e9ecb84ca83788,30,30),(0x9a7fa795f8b93143e,30,48),(0x53459da7d299a5556,30,53),(0xba574acdf2ee0a44,30,56),(0x1e01f8c86e6126010,30,61),(0x84b3ea480107ea06,31,48),(0xc082d0a9449ccb7b6,31,55),(0x3978322cce6e08118,32,56),(0x10eb758646de22aa2,35,43),(0x1d1f02b5a4c5c30b14,35,47),(0x3141c699d8e464851c,35,55),(0xbe90ca6eca68998c0,35,61),(0x221cc012ddba542c8,36,38),(0x3d9a13594b4e55d06,36,53),(0x10d55eecd1b4405fd0,36,58),(0x8fe639662fb975a54,36,59),(0x25760a53a04cccc78,36,60),(0x4419b106636f5eda,38,61),(0xb6dcf8e03bc8cd0cf,39,57),(0xcdab80d408312d59,40,61),(0x5160fd0233c05bea,42,47),(0xa91043b222ad9b8,43,55),(0x22da530e460e7a4385,47,49),(0x16e93b4b3848027f77,47,56),(0x21541128bcc50c2854,48,48),(0xcd2e253abb9aec3f9,48,53),(0x722930b82eae7709f,48,58),(0x324430a0e7be3eceaa,48,61),(0xded9e6b12ea23a5d0,49,49),(0x1d602c0deb595f68,49,58),(0x2938e314687d7a46,50,50),(0x23a89f672be66abbbd,50,55),(0x4831f4b3269f148dd,50,59),(0x12236e7dd29fd5bdd3,50,61),(0xc2378aefcfe785e4,52,52),(0xf7b6530584f395a63,52,55),(0x2ca588aa20c687078,52,60),(0x1d878b9bbf9d4403f8,53,61),(0x4de7bdb491f8bd25e,54,61),(0x96c56a1db70e7103f,55,56),(0x29e2a80a54937f15e2,55,57),(0x6311ffee128a35fc5,55,60),(0x693f7bf6cb5de88c,56,59),(0x1d5bebd97535a48d8,57,59),(0x676f4f9e10a2505c4,59,59),(0x55264cd5f3016cf5b,59,61),(0x14871a93abb6a8f560,60,60),(0x23ac8692ae1f8446b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t5265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5265

namespace W113Vega13.C08.N5267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x416cc18c2ac4d9e2ecc0,0x1101021010011,[.raw 2 0x177ddf5 12 0x13c013a0133022408013202]⟩,⟨2,0x7a47f1368aac27a1e300,0x1101001210011,[.raw 2 0x177ddf5 33 0x193d3c3c05370530052e012b01c823021a0c1938130c110e0e0c0d01eb1b013202]⟩,⟨2,0x2b921458bce6ae7428,0x110101021001,[.raw 2 0x35ddf7d 14 0x13c01370232012d08013a020104]⟩,⟨2,0x98e384a0559ab8f783d0,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013c013a012706]⟩,⟨2,0xd0a3584b4eb79faa4e08,0x1121001010011,[.raw 2 0x177ddf5 31 0x233e323c193b193a0a39019137142e0226241d10161214180e01e619013202]⟩,⟨2,0x1201c3db10a9c427c01e,0x1000121111100,[.raw 2 0x1fdd55f 14 0x13c013a0132022402060a013502]⟩,⟨2,0x1370d9199af8eb014a23a,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x2e31eaa920769e2acfe6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,0xb58d09e991d8869d7228,0x1001010210001,[.raw 2 0x1f77dfd 37 0x143e0a3d0f3b053a05381e36053505322331052f012b10190216461b013d013c0132020608]⟩,⟨2,0xc66f84c069468b06cd4,0x1101001011012,[.raw 2 0x177dd77 11 0x13c021932012b012a1907]⟩,⟨2,0xe34b69480eeae2b9db6,0x1101001021011,[.raw 2 0x177df75 35 0x13c0206b93a02933706a0320c2b01293227012604a6240a20641e01d21d0a1b06d219]⟩,⟨2,0x76925427bef7801bd45e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c013a0132022408013302]⟩,⟨2,0xd10c0fc1b2c04bbc79c,0x211011000011,[.raw 2 0x3d75ff5 10 0x1330201370131013006]⟩,⟨2,0x98247b0cea5506ea3870,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0xec5e9bbd940f99b137da,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x450efaaf9bc411c8f41e,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x13e02463d193b2d3a19361435012b192728241c1e141b0a19141001a519]⟩,⟨2,0x1bd62622e22f6877368e,0x110110000112,[.raw 2 0x35d7fd7 29 0x143d0a3a19390a36192f012b2824101f081b04191010040e5519013e02]⟩,⟨2,0xe774d67c318f716faae,0x110110200110,[.raw 2 0x35d7fd7 30 0x463d193b2d3a19361435012b192728241c1e141b0a19141001a519013e02]⟩,⟨2,0x1c5dfa54aa18b64d6d9e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x3d6eea028000d33d3082,0x1012010001111,[.raw 2 0x1df7f55 16 0x13c013701320131012f0a013b020604]⟩,⟨2,0x25e9506f26f628c7c946,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012f060130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5267.length) := [(0xc664cb3ec48d8cf1e4c4,6,30),(0xbbedbf9edd3c792af6fc,6,42),(0xed951fb0bd171effb8768,6,44),(0x43a9aa338d3619d9e55ac,13,60),(0x18bd7239f96b0a22d99fa,14,47),(0x1dfe8a17d634dd80eaf70,14,60),(0x2ea61b2055b0b651ff064,15,36),(0x11481d826ab9581b59124,17,25),(0x2a163a7cacc5e09c85502,17,60),(0x29f965d37a0800601867a,20,62),(0xd1e29c9d1361032f8224,22,55),(0x9f04add12e88f543f7e,23,60),(0x46df2e6fe82b9600265c,24,25),(0x25d14b25e56dcacc13b44,24,36),(0x4ef9b93cfac42c507f8bc,24,49),(0xfa5dca68583657d741ac,24,53),(0x3a3291e73140e2145e97c,24,57),(0x27b1e4ce8630b4ae3b924,24,61),(0x3eb377f26a13f56c45218,24,62),(0x4551a05a8f7ba2170464,25,25),(0xfb8f52c7c9628a5acf6,25,43),(0xb8e7c6020759343fbf8,25,58),(0x19f343bb5e631147d7a20,25,59),(0x1cbaf0c59146a78534dcc,25,60),(0x3e70e3550bcf7b7d9f5e,25,61),(0x61dcfe2e2796ce6328b8,25,62),(0x752dfeb8a7f9787a46bec,26,36),(0x1a84716cafc9397060e56,26,60),(0xf870b49ca14c00260ff4,27,60),(0x44d344d9315a380c177a4,29,36),(0x15611a18dca43526367e2,29,45),(0x5ecd8f280587142b9150,29,57),(0x12bf0d6201aa136bdbaf4,29,61),(0xa223d74e133c03a83156,29,62),(0xb1e82bbc0c92d2807066,31,56),(0x33cca88f488247db35c2,31,60),(0x549a540e4ed88c9ea6b0,32,56),(0xc1c2951ca9d6fb992534,32,61),(0x1c505562a25ffcb9d6d58,32,62),(0x8a339371203fb9f5f13c,33,57),(0x72902304f3a723a38a48,33,60),(0xa9a1ea9f6ba885f7ddd8,33,62),(0x77aff46012974e0fedc0,35,43),(0xd5a243a4bd6617d0bc0e,36,38),(0x9ffcded366221532b8,36,41),(0xaefa8d45fda0c9f16032,36,43),(0x2c3cd53ac22c8d8679a06,36,61),(0x23594c9ea4e411451ec7,38,56),(0x1329e5cf416840c0b9b6,38,60),(0x11b7a8b4de3776730aa2,38,62),(0x136ca84bd060b59e6cda,40,60),(0x4f93032fbf29a7ceac7f,42,47),(0x2584589481f09650b96f,42,55),(0x1e761a0704331e96ef,43,43),(0x2689ef614b1cf0f26260,43,49),(0xf36623759747ac0f8ec,43,53),(0x8e9e537e82e953e68db8,43,55),(0xa4f9b8096df4eb965c68,43,56),(0x5cfb1b51429b0e59686,43,57),(0x1a82fcb6f5301e5165bb,43,60),(0x8ac73b145f508e43ff64,43,62),(0xa2d28dce90829d31db45d,47,49),(0xdbc036512244ab43a70c,47,54),(0x1cd6e794c211f445981c5,47,56),(0x32af8467af53ce1b0e663,47,62),(0x6f95abd486b58b1cc08eb,48,48),(0x9eac22fada1f50e8855b6,49,55),(0x2c81d4779de8f495525e3,50,56),(0x3818a0318e390d0ee6f41,52,55),(0x6de1727cf54c5a411af88,55,57),(0x858996b567c4975d1ebf,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5267

namespace W113Vega13.C08.N5268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe4a0b3e72fc332e610,0x110101021001,[.raw 2 0x35ddf7d 14 0x13c01370232012d08013a020104]⟩,⟨2,0x2e723a89dd39637bb0,0x1101001210011,[.raw 2 0x177ddf5 33 0x193d3c3c05370530052e012b01c823021a0c1938130c110e0e0c0d01eb1b013202]⟩,⟨2,0xee37cee1f8a2f7d910,0x1101201010011,[.raw 2 0x177ddf5 27 0x53e053d0f3c0f371431052f0a2d1424041d041902111917013202]⟩,⟨2,0xf43c4dbf3b47ec8830,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x52d085c747d64c6b60,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012f060130020604]⟩,⟨2,0xbfe6af9d0f08eecec0,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x103db24d091f3a36640,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x265a10b076074af450,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x31868a167673a0a5e0,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,0x420705c6d507f2b110,0x1001021110001,[.raw 2 0x1f7d5fd 29 0x19381437053619321431012b1619021702150c113c15013e013c013206]⟩,⟨2,0x4ea329f724d574bcf0,0x1001021111001,[.raw 2 0x1f7d57d 31 0x5a3c1e3a19381437053655321431012b3c230a191a1702153c06781b013e02]⟩,⟨2,0x171a6d9a6ee25c7a20,0x1001010101112,[.raw 2 0x1f77757 18 0x13c0131012f022402230a01370132012d06]⟩,⟨2,0xd9e0bb16adb57e3490,0x110120001110,[.raw 2 0x35dff57 29 0x13e013c01320619381437053619321431012b1619021702150c113c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5268.length) := [(0x5e81daa2aeed0c56ee0,1,61),(0x34fef90b6955e35080,3,43),(0x1ee2c218a19634bd3b0,3,48),(0x17f3bce88356570085c,6,14),(0x3ce436ee9e07f190640,6,21),(0x442a99d90720099df00,6,25),(0x1ae056ee140c8d79750,6,32),(0xaf0b32319726c7eee,6,43),(0xab0af6d2415ee8404ea,6,45),(0x242b987d341af45886a,6,47),(0x523dea838d9fd8699e8,6,56),(0x2e3fdd10fea8499000,12,43),(0x1e4ea2092278de08b920,12,47),(0x16e35bfc60a83eaa390,13,60),(0x1920045265a1a2e8470,14,47),(0x396b99fa45b636496e0,14,60),(0x4a3e8cda8d0a0e0010,15,60),(0x234145142997466fcb0,20,36),(0xee919447b81fe9e6a0,21,47),(0x6da83b068988e658980,24,36),(0x3184d807ea802f743d0,24,49),(0x163452dce6289825960,24,56),(0x6394c80a2c539e2860,25,25),(0x16eed8d468b8c39100,25,32),(0xb3682347d75638c60,25,43),(0xab24c6dd7ee2a584a0,25,47),(0x6e0176028d83e77d60,25,55),(0x15139b0987f1a892330,25,58),(0x6c128c07beb83bf130,25,59),(0x10f1f65065f19ec1180,25,60),(0xbc3a2f0bfd6a124d20,26,60),(0xd84274f49f206d801e,29,45),(0x26d462e3477b4390000,29,56),(0x1cdbebf1f159901322,29,57),(0x4f981a85cd01aa6da0,30,60),(0x182502ba8bd3c04f370,31,55),(0x474559802db210cfc00,31,62),(0x54693c75d2535028060,32,35),(0x6e4a70b93cc32543000,32,36),(0xbb7d9857157fc3bf00,32,50),(0x5f5c2e207e8b9b2a30,35,43),(0x9cd6c2e05e89c8ffd80,35,55),(0x74bddd08da3f0900470,35,58),(0xf038ec9c9fb8a0068f0,35,62),(0x6dc3a7b7cdd1dea8c0,36,38),(0x28d35c4e5b828b45cd78,36,55),(0x56f5b77a01e95bf6f58,36,58),(0xc44f9644545bd4e8468,36,59),(0x42040ccbe555ed9a00,36,61),(0x721d0ef66c5d664fc8,36,62),(0x1f3cd194e3a3654228,38,60),(0x1688075efb55902180,39,61),(0x44675e29df8070fe78,40,60),(0x4fab8e4d1545ccebc0,41,60),(0x18ed0ee39f0e7b67e0,42,47),(0x17a605c0f7ce465e0,43,43),(0x2fb2b1d21ea69af938,43,50),(0x2a5b2937eb864efa90,43,55),(0x54945f8a015914bb08,43,56),(0x802431fe13e6d99d0,43,58),(0x5376883375651197998,45,47),(0x23004e35bdea2d583b9,45,55),(0x66cfdb2482cea2a8,45,56),(0x7487391c32ac007f3e8,47,55),(0x262990864390ddf3a8,47,56),(0x8c04a708c21d81e758,48,48),(0x5bcb13f55b612d5d308,48,60),(0x984b8b465137a13a338,49,55),(0xeb0f7ce0d90034a238,49,58),(0xaa6d56e696e0aff4570,49,62),(0x83d9e190c1b0dfda120,50,50),(0x64f9c4f787fc423fc0,50,52),(0x131706292d76c44811a8,50,56),(0x7efa6958a88fa06c2a0,52,55),(0xa02837113de7faa81e8,55,56),(0x1687f692dd5e7c49117,55,57),(0x27875b18b490a7ebf00,56,62),(0x2b97fa032b64f3cc170,57,62),(0x2f8e85c6196e1d18750,61,62)]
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
theorem conclusion : AffineWireTree.Solves t5268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5268

namespace W113Vega13.C08.N5271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x2af57cda4632435cecafd12a,0x1001200111000,[.raw 2 0x1f7f57f 21 0x13e02193a1937012b012a3224141f0a1e141b6411]⟩,⟨2,0x57ea804353f3464df9eae4,0x1002100111000,[.raw 2 0x1fdf57f 23 0x13e021e33192f012b02200a1e021b021a0a110c0e3c13]⟩,⟨2,0x2b327b986f8acc74319030ac,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13e02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x42d78c3da7e49e5ab2743076,0x200100111100,[.raw 2 0x3fdf55f 21 0x130020a3e053805370533021f02190210040e0f11]⟩,⟨2,0x15444883dd4fb131c1280c7a,0x100100121100,[.raw 2 0x37df75f 23 0x130020a3e0a3705320a2f021f02190218040d14060f13]⟩,⟨2,0x312c27f408e493c8ccc6c5ca,0x110210000111,[.raw 2 0x35f7fd5 31 0x143c283914371430282f012b2824101f0a1b08191a10080e6919013e020604]⟩,⟨2,0x30ba01c75973ec6738fb28ce,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013e02]⟩,⟨2,0x4197c207c841469449a7765c,0x1001001110002,[.raw 2 0x1f7d5ff 27 0x13d021e391935012b0a21221f021a08180a1602141410020f6e17]⟩,⟨2,0x2c07f5de52ef73fa0983ab78,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13d021e3b7d355f30052b0c217c1e0c1c0c1b181a32144a100c0f03d119]⟩,⟨2,0x1306add3cf6e1b92449398e0,0x2101111100,[.raw 2 0x3fdd55f 16 0x13e0130012f04060801370135013106]⟩,⟨2,0x2f1071a819ffa0d000f0850,0x110010200111,[.raw 2 0x35f7fd5 38 0x4b3c4b3701af3501fa3001af2f102b0b2a05bc233c1f321e1e196e10280e04f11b013e020604]⟩,⟨2,0xe0410af033bce38d670a4e8,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x13d020104413819355a327330012a012801260a1f0a1e0a161a100a0f01e619]⟩,⟨2,0x1aeb9f74f229a1699e18f13e,0x1101000210001,[.raw 2 0x177fdfd 16 0x13d01370135013101300a0127020604]⟩,⟨2,0x791705287462f73aa7af1cc,0x1001010120110,[.raw 2 0x1f777d7 27 0x13a02010402ac3e019638019637062b01280a213c20781f02c511]⟩,⟨2,0x1ba9f6367a6ae5e429eee1a,0x1001010121110,[.raw 2 0x1f77757 35 0x13a020302010602ac3e02c53c01963803db3702c52d062b01280a213c20781f058a15]⟩,⟨2,0x119c7c7b0d7a7aa2afcce4b8,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013106]⟩,⟨2,0x1626646210afc6cfadd9844,0x121001011011,[.raw 2 0x377dd75 12 0x12e020304013c0137013106]⟩,⟨2,0xc57818126e876f00feeaa20,0x1121001010001,[.raw 2 0x177ddfd 30 0x2c53e193d01af3801af371934192e072b02263c2001820e02f715012702]⟩,⟨2,0x157c2c3f9b1b918bedb15260,0x1121001010011,[.raw 2 0x177ddf5 21 0x53e0a37052e021d02160211020e020d1411013202]⟩,⟨2,0x22335c8a42d330f7a84f39a4,0x100200111100,[.raw 2 0x37ff55f 27 0x13002143e0538053705330a2f1e24021f02190214040e14060f17]⟩,⟨2,0x562651d9b9efd6c202ee507e,0x1001020110100,[.raw 2 0x1f7f5df 23 0x13a020a3e0538053705350a24061f021e02190a030f13]⟩,⟨2,0x3d28ee364633ecfb307aad6,0x110100020001,[.raw 2 0x35dfffd 16 0x1390137013206013a02060203020108]⟩,⟨2,0x7a17cc1e7bc6de513e8d860,0x110101020001,[.raw 2 0x35ddffd 35 0x2ac3e02c53c01963803db3702c52d062b01280a213c20781f058a15013a0203020106]⟩,⟨2,0x25b5ebbd508517d3e84b126,0x20110100100,[.raw 2 0x3fd77df 27 0x13c020f3e1437142e02210216021402120211060e040d50032d17]⟩,⟨2,0x19883b663fe76ab9407757f8,0x20110101100,[.raw 2 0x3fd775f 21 0x13202053e0a37052e021d02160211020e020d1411]⟩,⟨2,0x10d0e5ddd3b41b9718a2b686,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306013302]⟩,⟨2,0xc9692fb43934a742212f88e,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040133020304]⟩,⟨2,0x1034d5214fdd4f0268739322,0x1011110002,[.raw 2 0x3f755ff 27 0xa3e053d283819322330142f0a2c012b1a19021846064617013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5271.length) := [(0xe3f0ffbea33120403635990,3,42),(0x139ef312bc1766a3d3a35714,6,40),(0x589eb52b6835d50a6a87d7f4,13,53),(0xb1a332ea5f4b4ffc70485628,13,55),(0x10db53c81f8486dbe78785ac,14,14),(0x9425f397cbaabd6e68b0248a,14,53),(0x685266f22fcb246d178a1efe,14,55),(0x96d647748d93cf8b047cf84,15,55),(0x32d70b030f7cdefd90bbff4c,16,16),(0x69971bbd5ad3ef79a10e988c,16,26),(0x42bdd5281e835561a5e0b84,16,43),(0x61f8f11a11280a296c47c91e,16,54),(0x3aa911c8f82f8f4ffe5a4c04,17,59),(0x6e97eff632bf3cd759de840,18,32),(0x63b733d344cb94072fd51fa,18,43),(0x5d48bb38e3e6401fe845479e,18,55),(0x1a5a5e82e1acb21b85131bb8,19,32),(0x11c61edec8005fad4f32aad8,22,26),(0x180968590c78de80146f506a,23,47),(0xc9634176e957b30f81775a0,23,61),(0xecc4820a29fb6470b6de078,24,25),(0x50c10d22b7baa6fe10234844,25,25),(0x3e4c6f3dd97139cf0ffe127c,25,28),(0x1a1f4d5e0b1ca025eea13180,25,29),(0x268f9c8a142fc772d6bd6d2,25,38),(0xff8e4b04ff9b63512e2cbe,25,43),(0xa764f5fe7b07a6419b0979d0,25,47),(0x48687f5c68e072da106e874,26,26),(0x2bdff9853f073e0933587cc6,26,55),(0xb0a0af03c1b00792e59961b4,27,55),(0xa4189db4f5157b890f4eeac,28,61),(0xfe3419e58ae22eeaa54cdc,29,29),(0x1c2d903979a1e37e7b827b64,29,30),(0x229fa96febb6b0cfe9eafb9a,29,44),(0x3660365617a95c0f29566d28,30,32),(0x2b93cb37e6dfd56b0344c10,30,33),(0xadfe229cdbd4294567df1884,30,60),(0x55ac939f0f85db4b67d51c10,31,31),(0x1a61ed8f36af3afb9e5151fe,31,47),(0xdea203dcb75d855deedd607e,31,56),(0x589dece8739056e1b080940,32,32),(0x6628017f3f79d567ce6d140a,33,55),(0x2276c5d4e2cae2c3544b5600,35,38),(0x1a4eba9321a498efe270276c,35,43),(0x82ff704fdeb047632ddcbaa,38,55),(0xef55212dd8ae4117ec3c428,38,56),(0x50701e484af192ce3ba4f1,38,60),(0x36401d082d27aca0de72bedf,38,62),(0x7cf3ff92477bcc51b696db,40,43),(0x13b92b1953289873b262cc1c,40,47),(0x1131471be5695aa2223362de,40,55),(0xca87ac55d94628c4f0287ec,40,62),(0x124b2db7c0171f01c06c89aa,41,47),(0xa49eb8803c9cd3a129430e6,41,48),(0x131548f6e05e1ada3b63ef12,41,62),(0x8bd4d456915b5a29a3efb51,42,47),(0xc6f24b1dd75caae319f290b,42,48),(0x4de19f63287e27529a580ba,43,48),(0x36f2aa39e4d9d8f3db3dd00,43,53),(0xf878d9fd4ad47fa6a9d803f,43,54),(0x20b094e4fa03843204b5cc7,43,56),(0x5792b3f3ba4c40c1b8cb3ab,43,59),(0x15b83ec77ca23497a3082c5f,43,62),(0xbdda9cbf66917b603c56097d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5271

namespace W113Vega13.C08.N5272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1acd8,0x1101001210011,[.raw 2 0x177ddf5 29 0x53e0a3d0a370f350534053014230619061308110a0314012819013202]⟩,⟨2,77554,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,9278,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x1a390,0x210011000111,[.raw 2 0x3df5fd5 12 0x13e02013b01370131020308]⟩,⟨2,90081,0x210011001111,[.raw 2 0x3df5f55 12 0x13e020304013b0137013106]⟩,⟨2,59688,0x110011001112,[.raw 2 0x35f5f57 35 0x13e02030408cc3d193c05d5391934102b012805bc240a1802ac141413018c1008fe17]⟩,⟨2,42859,0x1101001210001,[.raw 2 0x177ddfd 25 0xf3d0538053705350a300219021202110210020e1415012702]⟩,⟨2,17320,0x1101001211001,[.raw 2 0x177dd7d 31 0xa3d05380a37053505310a300a23021904120211020e28031919013c020104]⟩,⟨2,40559,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,40832,0x1121001010011,[.raw 2 0x177ddf5 23 0x53d05390f370a2e04140211020e020d0a031913013202]⟩,⟨2,6847,0x1000121110100,[.raw 2 0x1fdd5df 12 0x13a02240206060135020304]⟩,⟨2,7225,0x1000121111100,[.raw 2 0x1fdd55f 12 0x13a02240206020308013502]⟩,⟨2,17223,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132013106012e02]⟩,⟨2,65907,0x110101021011,[.raw 2 0x35ddf75 28 0x3237192c012b19272d2401210a1f141d011701100191036417013a02]⟩,⟨2,40638,0x1001010121100,[.raw 2 0x1f7775f 24 0x13a020304019637062b012902ac240a213c1e781d03db0f]⟩,⟨2,37877,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13d021e3b7d355f30052b0c217c1e0c1c0c1b181a32144a100c0f03d119]⟩,⟨2,44191,0x110110000112,[.raw 2 0x35d7fd7 21 0x143e1439142f012b28240a1b1210410f013d020304]⟩,⟨2,12590,0x110110001112,[.raw 2 0x35d7f57 27 0x1e391935012b0a21221f021a08180a1602141410020f6e17013d02]⟩,⟨2,2599,0x110110201110,[.raw 2 0x35d7f57 30 0x1e3b7d355f30052b0c217c1e0c1c0c1b181a32144a100c0f03d119013d02]⟩,⟨2,0x1be6e,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,55254,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5272.length) := [(7307,0,0),(14544,0,1),(14402,0,2),(14677,0,3),(14625,0,4),(14752,0,5),(14587,0,6),(14682,0,7),(14865,0,8),(14397,0,9),(14817,0,10),(14516,0,11),(14619,0,12),(7482,1,1),(15415,1,2),(14611,1,3),(14549,1,4),(14280,1,5),(0x31e465,1,6),(14372,1,7),(14424,1,8),(15305,1,9),(14364,1,10),(14929,1,11),(14895,1,12),(0x98ba7,1,25),(0x655ac,1,45),(0x13c0a6,1,56),(7935,2,2),(14672,2,3),(14377,2,4),(14086,2,5),(15127,2,6),(14020,2,7),(14364,2,8),(15910,2,9),(14207,2,10),(15286,2,11),(14837,2,12),(7334,3,3),(14701,3,4),(14644,3,5),(14642,3,6),(14681,3,7),(14648,3,8),(14645,3,9),(14623,3,10),(14638,3,11),(14628,3,12),(0x297f5,3,14),(0x3ae10,3,17),(36271,3,23),(0x53e42,3,37),(29339,3,40),(0x2b538,3,45),(0x11f9ab,3,52),(0x250947,3,54),(0x9ab25,3,55),(7265,4,4),(14735,4,5),(14720,4,6),(14613,4,7),(14933,4,8),(14513,4,9),(14878,4,10),(14495,4,11),(14566,4,12),(7468,5,5),(14651,5,6),(14954,5,7),(14740,5,8),(14128,5,9),(14869,5,10),(14430,5,11),(14353,5,12),(7333,6,6),(14675,6,7),(14091,6,8),(14773,6,9),(14406,6,10),(15043,6,11),(14310,6,12),(0x1a9798,6,53),(0x368ec0,6,57),(7383,7,7),(14957,7,8),(14263,7,9),(14985,7,10),(14334,7,11),(14519,7,12),(7312,8,8),(14169,8,9),(14599,8,10),(14388,8,11),(14942,8,12),(7826,9,9),(14113,9,10),(15300,9,11),(14952,9,12),(7348,10,10),(14451,10,11),(14552,10,12),(7506,11,11),(14513,11,12),(7714,12,12),(0x4ca84,12,25),(0x3ed5f2,12,47),(29184,14,25),(0x29b7e,14,55),(98138,18,55),(0x77e2b,19,55),(27813,24,53),(0x43045,24,61),(537,25,43),(0x3b3c8,25,47),(0x5545c,25,55),(0x4bae7,25,57),(15244,25,58),(0x6a75b,25,61),(67940,29,48),(0x2a09e,29,53),(0x111e24,31,55),(0x33439,32,36),(67001,32,53),(41119,33,53),(0xc5f05,35,55),(0x1e98ce,36,47),(0x8a54a,36,58),(0x19f139,36,59),(0xb3e67,36,61),(11708,43,49),(15878,43,53),(39971,43,56),(0x32ff2,44,57),(0x164f57,44,61),(31558,45,55),(0x340ce,45,57),(0xb2770,47,49),(0xebfbb,47,53),(0xa520c,47,56),(57680,47,59),(0x85449,48,57),(0x25114,48,59),(0x14c740,52,55),(0x1aa847,52,59),(26981,53,55),(0xba9b1,55,57),(0x24f7f3,55,61),(0x6018a,56,57),(0x99d00,56,61),(0x2e750,57,58),(0xc529b,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(274,![3,-6,13,0,24,-12,-14,40,-28,-20,-32,15,3]),(0x39c8d,![0,0,0,0,0,1,2,0,-1,0,0,1,-4]),(726,![3,3,2,0,1,-10,-23,-2,14,3,-3,-14,40]),(469,![9,-25,-40,0,7,17,-11,18,12,-38,16,-22,-5]),(1919,![9,-5,14,0,21,4,-40,13,-28,-22,-14,1,10]),(48332,![1,-4,-1,0,0,0,1,1,1,-2,1,-3,2]),(855,![13,-40,-13,0,-2,-2,7,10,9,-19,15,-26,18]),(41952,![4,0,-1,0,-1,-4,-1,3,-1,2,0,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t5272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5272

namespace W113Vega13.C08.N5274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,56616,0x1101001210011,[.raw 2 0x177ddf5 21 0x53e053905371e2306130211020e0a011911013202]⟩,⟨2,93778,0x1101201011011,[.raw 2 0x177dd75 19 0x13e013701340131012d012c0201020f013c02]⟩,⟨2,7594,0x1101201011001,[.raw 2 0x177dd7d 14 0x1370131012d020308013c020104]⟩,⟨2,39100,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x312bb,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,34109,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,0x2bb4c,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013a0203020106]⟩,⟨2,0x32d70,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x198a1,0x1001020110001,[.raw 2 0x1f7f5fd 18 0x13e013c01390137013102230c013d020604]⟩,⟨2,7511,0x1110101001112,[.raw 2 0x15ddf57 14 0x134020604013e013c0139022308]⟩,⟨2,42326,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,3507,0x110120001110,[.raw 2 0x35dff57 32 0x13d02193c193a323828370a362831022b32232219181704150e11320601aa1b]⟩,⟨2,22188,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5274.length) := [(6631,0,0),(13137,0,1),(13374,0,2),(13282,0,3),(13322,0,4),(13328,0,5),(13204,0,6),(13378,0,7),(13147,0,8),(13262,0,9),(13207,0,10),(13293,0,11),(13463,0,12),(6312,1,1),(12711,1,2),(13589,1,3),(13769,1,4),(13509,1,5),(13155,1,6),(13783,1,7),(12824,1,8),(12685,1,9),(13540,1,10),(13192,1,11),(13000,1,12),(6353,2,2),(13444,2,3),(13634,2,4),(13533,2,5),(13158,2,6),(13475,2,7),(13041,2,8),(12857,2,9),(13748,2,10),(12778,2,11),(12958,2,12),(6581,3,3),(13092,3,4),(13179,3,5),(13371,3,6),(13152,3,7),(13407,3,8),(13475,3,9),(13148,3,10),(13417,3,11),(13344,3,12),(0x23f59,3,17),(0x4021b,3,24),(91044,3,32),(0x26991,3,48),(0x14a136,3,56),(0x545bb9,3,57),(0x1e0e6,3,58),(0xf60d3,3,59),(6474,4,4),(13146,4,5),(13466,4,6),(12932,4,7),(13614,4,8),(13713,4,9),(13071,4,10),(13411,4,11),(13423,4,12),(6563,5,5),(13280,5,6),(13190,5,7),(13361,5,8),(13425,5,9),(13054,5,10),(13464,5,11),(13403,5,12),(6637,6,6),(13440,6,7),(13091,6,8),(13134,6,9),(13215,6,10),(13435,6,11),(13193,6,12),(0x5d4cd,6,36),(0xe307d,6,53),(0x191da3,6,56),(0x4861f,6,61),(6467,7,7),(13640,7,8),(13708,7,9),(13246,7,10),(13210,7,11),(13315,7,12),(6481,8,8),(12886,8,9),(13343,8,10),(13331,8,11),(13191,8,12),(6399,9,9),(13432,9,10),(13150,9,11),(13125,9,12),(6480,10,10),(13664,10,11),(13587,10,12),(6480,11,11),(12875,11,12),(6592,12,12),(0x258dec,12,47),(0x31137,12,49),(0xf9d12,12,57),(5489,14,47),(0x1b955,14,62),(0x5827b,16,62),(89006,17,25),(66663,17,62),(0x7ae92,18,55),(0x95266,18,62),(97915,19,62),(0x441c4,20,36),(0x579ea,24,35),(85155,25,29),(88009,25,47),(0x400d7,25,55),(0x5c441,25,59),(0xb8171,25,62),(2028,29,36),(0x3a4dd,29,56),(0x7c8f2,31,55),(0x2e960,31,62),(0x54ad4,32,35),(0xa023f,32,36),(0x1b07a1,35,55),(0x54446,35,62),(0x18c5e,36,38),(0xc2789,36,47),(0x74151,36,56),(0x29ec38,36,59),(0x31d1d,36,61),(10560,38,57),(578,42,55),(32625,43,55),(10212,43,58),(13229,43,59),(2101,43,60),(14382,43,61),(0x7e8cf,45,55),(0x82e7d,45,56),(0x9fd19,45,59),(35691,45,61),(0x3d870,47,47),(0x60780,47,55),(0x12f438,47,56),(65163,48,48),(0x6d5a2,48,59),(0xd81d3,48,62),(25717,49,55),(10874,49,61),(0x9636b,49,62),(0x38acd,50,56),(0x1467aa,52,55),(0x7a419,52,60),(0xaced5,52,61),(0x10f2aa,52,62),(0x314b1,55,56),(0xe4fa7,55,57),(0x447f3,56,61),(0x86d11,57,58),(0xa7cbf,57,59),(0x2d6c8,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(637,![14,13,-23,0,-9,12,15,-26,22,15,29,-40,-21]),(0x20016,![0,4,3,-1,-3,-1,1,-2,2,3,-2,2,2]),(186,![2,40,33,-14,-28,-14,9,-22,22,32,-20,16,17]),(629,![27,-24,21,-12,-5,-3,-26,-9,-7,0,10,-31,40])]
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
theorem conclusion : AffineWireTree.Solves t5274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5274

namespace W113Vega13.C08.N5276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x140b1ec9175aebf31500a6,0x110101020011,[.raw 2 0x35ddff5 24 0x19637062b012902ac240a213c1e781d03db0f013a020304]⟩,⟨2,0x3021046642b922aa24cc8,0x110101021011,[.raw 2 0x35ddf75 31 0x193f0f3d4137192c012b2827462410211e1d0617061201dc0301a519013a02]⟩,⟨2,0x9e4a33129b3062501c9ec,0x210010001111,[.raw 2 0x3df7f55 21 0x23f013a01340130012f0403020d013b020c020606]⟩,⟨2,0x16b0e144a15cd01a5635ee,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x8f3c2137bec7b60e4195a,0x110100021011,[.raw 2 0x35dff75 14 0x13901370127020308013a020604]⟩,⟨2,0x8b4ce39803c1c2c367d00,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1140d8aa1a1fd22eed891a,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x1460f1bd8cc89cb58b34ec,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x222ea8df10ecd050cb380,0x1012010001111,[.raw 2 0x1df7f55 12 0x12f020c020306013b020604]⟩,⟨2,0x2600d67897087b7afe94c,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013c02]⟩,⟨2,0x2e4080dbc0cf078a18186,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xcbc03585c1c605398784e,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0x2a65265d2ccda7f724ef8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x55e56c0729d0cc812e7b0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x85a882821ad19c6a454a4,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x3087fe86f8ff518e38160,0x210011000011,[.raw 2 0x3df5ff5 25 0x13f021e3b053705351e34053001260a1a0418021610114615]⟩,⟨2,0x150ab37a23cd048c24012,0x210011001011,[.raw 2 0x3df5f75 23 0x13f020304053e0f3a05390534021d0213041102101411]⟩,⟨2,0x20d70916c159e9c049ea9e,0x110021000011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x9af2021d8cc9c6b05d00a,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x33903c9d1a5309555fa0,0x1010011200111,[.raw 2 0x1df5fd5 16 0x12f02240223020c02060a013b020304]⟩,⟨2,0x91e1108b2d8e41dea60be,0x10210100100,[.raw 2 0x3df77df 12 0x13c02012d020c0203020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5276.length) := [(0x25526681f64c5ecdc7df20,1,16),(0x11b4088df1b5b03b56cc0c,1,30),(0xf1a0331303818e47a4e74,3,38),(0x5fd8c913c8fbddfa2050a,3,40),(0x17f9f0bae0f194e5e8b728,3,41),(0xd5e7ee623d91b576ef650,3,43),(0x613d0f145b3e7870a4364,6,28),(0x231d4709d279ac7941c,6,40),(0x136af0835089ce92abd0a6,13,63),(0x47e6b303d46602ce848780,14,47),(0x3bfb0e7c46df0295118bc,15,63),(0x32e3cce96f4aea508f360,16,52),(0xef0aef79cfff4dbed978,17,25),(0x66bc7118afbf9882aeab0,17,55),(0x3c331f7519681ff09980,18,25),(0xa1c917a39e3b9717a239c,18,29),(0x12ab99cf8d3a01f251236c,19,25),(0x1262890181c2072f16c870,19,55),(0xde580f85d774ab71da19e,19,62),(0xa3715117992652b81b2f4,20,36),(0x2a0bac71a28a0d753e2ee,20,43),(0x52ed0f3f5cad88fb8a0684,20,47),(0x2a65baa4e5cb21a272575e,20,52),(0xeb4ed1214c7ab56fe713a,20,60),(0x252dd9e089c03597f4c80,21,25),(0x31551fca7b11a4c6a6f8c,21,29),(0xda2fb6f6ca845056e24fc,22,36),(0x31d7e98c0f32f35e4e28,22,43),(0x2f97d9b1c307c5468ef4e4,22,63),(0xeaff30de0fc96579af09e,23,47),(0x3c99025353645aa9cf790c,24,49),(0x203672a1359d07c722f18,25,25),(0xaaa5cae49da5d9552f8e,25,42),(0x32cfcfe2d563f5659115a,25,43),(0x1ae9988c28ceebc4576bda,25,59),(0xddd02c1fbf98fdf614a36,26,55),(0x2636c5fd034ff644686750,27,63),(0x1851aa56cd1187ee3caf40,29,29),(0x11c7731cd427e68ee2bba,29,45),(0xd10975020b1008f8d82c0,30,62),(0x2ba6ca2167b11537ca4cb6,30,63),(0x33cd1edd0600c08131408,31,35),(0x2774f9c6b1aa4425dda686,31,47),(0x7738bde62b736105e6a34e,31,55),(0x364f2a1011db9a66a48e6,31,63),(0x2cfd3e3d3b6b68888ced48,32,36),(0x44e2315a475d3e40aafb10,33,35),(0x27dd62482efcea6fb19678,33,63),(0x3b2a11e2fa8450a414af0,35,43),(0x181ca5de4615e66c83af24,36,38),(0x301dd0bbd2654067f0014,36,41),(0x2c060316d9149ed5d60ae4,36,59),(0x59e547a7d492a9c66cb8c,38,49),(0x5565dab6788f95cc514fd,38,63),(0x63b51fc622b7571310487d,39,39),(0x41d33d6a33f205ec3f3ed,40,47),(0x2e5c9f5fd0728831c4c62,40,63),(0x10d2652488848ab571f84,41,63),(0x1d031669f09fe0e5e1072,42,47),(0xaaa4ca76474cb3df4cace,42,55),(0x1a651122b30d27269d66,43,43),(0x80058acf293821f9ae4c3,43,50),(0x310eea6b805c60c9232f2,43,53),(0x73dd226c3b2daef2cfb8b,43,54),(0x53ce3e9560c06129160c0,43,55),(0x168680dabf37b3f22f90a,43,56),(0x2a480aedc881a2d1bba48,43,59),(0x2003da3e10ce05f4f1bf66,46,52),(0x569e3fa62f254524cc62a1,52,55),(0x22bdc26ce9aa3ac9ca140b,52,61),(0x5e56cdb3736fac228e1457,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5276

namespace W113Vega13.C08.N5278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4ca396883a6f45d058,0x200100111100,[.raw 2 0x3fdf55f 25 0x130020a400a3d053b0f3819370a31052d02190414040e1e15]⟩,⟨2,0x230902fabc1e3aa918,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013f02]⟩,⟨2,0x3fdcb3edce6039d90,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x38de0023d52b4d6710,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0xa489b8476a83b9a98,0x1101021010011,[.raw 2 0x177ddf5 14 0x140013d013a0137012d0a013202]⟩,⟨2,0x349d9c164767ea618,0x110101021001,[.raw 2 0x35ddf7d 14 0x1370132012d020308013a020104]⟩,⟨2,0x48ff49a1cb7098f70,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013302]⟩,⟨2,0xa0f223254aa3ca6b0,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012f060130020604]⟩,⟨2,0x7afc1fb4533065cb0,0x1012010001111,[.raw 2 0x1df7f55 14 0x1370131012f020308013b020604]⟩,⟨2,0xb80ae83d42a775378,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0x1936772e8a194ec850,0x1001010210001,[.raw 2 0x1f77dfd 20 0x140013a0139013701320a013e02060203020108]⟩,⟨2,0x6b9da6675a703fde0,0x1001010210011,[.raw 2 0x1f77df5 33 0xf3b0a3905370a360a35012b0a1a1a1902160a14021308105519013e0206020306]⟩,⟨2,0x7aff5c6bd972542a8,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x15f9912a5eef64e998,0x1001010101112,[.raw 2 0x1f77757 19 0x240013a01340130012f020b01370132012d06]⟩,⟨2,0x8057ff01e431c050,0x1001010121110,[.raw 2 0x1f77757 14 0x13a020302010601370132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5278.length) := [(0x6e361e649709213ed8,1,59),(0x48ec134547f9a43c50,3,18),(0x3c5345be0a21afc0d0,3,25),(0x1794aaa4261a5e660,3,38),(0x3e5f825dc1547eed0,3,40),(0x157c98196b90c05fa0,3,43),(0x1fdf22a765eba95fdc0,3,54),(0x240f9581321abaf23b8,3,56),(0x503ec9538f21021190,6,17),(0x5186f0c656b7d21f70,6,52),(0xd57019b8a474156158,6,57),(0x115a401fa32a58d2bb8,6,62),(0x4097d7fde5fed09c00,12,31),(0x312ee32f8fd3812088,14,49),(0x3be953e180829e5ba8,14,52),(0x307fb7fcc918d6fd3a,14,55),(0xb535c2ed12cf936e8,14,61),(0x1515964ab3dbf52fea,18,55),(0x25246b7187129079e,19,55),(0x16debdac3177d4c260,20,36),(0x422c5bcf346a75d18,20,61),(0x2877ec802e0da21320,20,64),(0x1dd54f0bfce548ccd8,21,64),(0x82b19d700889877430,24,57),(0x448cb9af0c080cfe88,24,64),(0x2bec45d189e1b8a2b4,25,55),(0x93ff46fc14c56fdf00,25,57),(0x4aa3c268098776b548,25,64),(0x2395a2c7d1d47e378,26,64),(0x78b134aeb85435b000,29,36),(0x2799e1a18d0fd88db8,29,45),(0x2e22c996ce54dd1638,29,57),(0x5413fbbaf5a003b790,29,61),(0x5d025e510eed63b432,31,55),(0x315ef7a280036ecb18,32,62),(0x143170c56f5d6bd738,32,64),(0xd136a9f6ce349dc410,33,64),(0x259f9c7af2b64f2638,36,38),(0x400c2789341f0502a8,36,39),(0x5fabd09b9b2980100,36,40),(0x1635e8f79df8e52f28,36,43),(0xfbc8552b21e1f8d5e8,36,47),(0x576d601837ee27f48,36,50),(0xe6040ffe0ee436a538,36,53),(0x1428122ad8180f6d8,38,57),(0x139e16b76fe68f1abc,38,64),(0xe49c86c649da2bc120,39,64),(0x8197e77b3e05241c,43,43),(0x807394153c79b17a8,43,49),(0x7ce61aa8ca52b14ac,43,50),(0x99ce63817359697c,43,54),(0x13169ef985b0936465,43,55),(0x9ca486b7ac973c0,43,56),(0x85ece9302bf6eb4b8,43,57),(0x13f6a74d200552bccc,43,62),(0x15b638b22677f4bb64,43,64),(0x3ef99cfed02631fb08,44,44),(0xd72093aa8d20e2eba2,45,55),(0x173edf901c06847161c,47,56),(0x4b1e73e71cea0ee54,47,61),(0xa1a6f3bddc0e8697fc,48,48),(0x15838f6063c76c3357,48,55),(0x14e6f5ad5e749678e8,48,62),(0xa70f1d4c71a06d0c54,50,62),(0x8e42fea79d3d48a218,51,55),(0x33c2200fd13f42e2a4,52,56),(0x7f3a1bd69195080520,52,61),(0xac75bc8ec9df5e6d72,55,55),(0xac71e1c01966262079,55,56),(0xe5c5d9f439c5c7cd9b,55,57),(0x38ff6d573773fa37d0,55,64),(0xbdb919e73fbdf795fc,56,56),(0xf197769398294f3b20,56,57),(0xa8a341070e57abd98,57,61),(0x80460d50b0eb0c6f78,58,64),(0x3b86e36d2ceddb4ea8,61,61),(0xf43ef5150daf81c2c,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5278

namespace W113Vega13.C08.N5280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,63594,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,68602,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,48613,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,23657,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,49230,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013c02]⟩,⟨2,52190,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,58487,0x1012010001111,[.raw 2 0x1df7f55 12 0x12f020c020306013b020604]⟩,⟨2,3343,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,56185,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013c020104]⟩,⟨2,47135,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013a0203020106]⟩,⟨2,0x1f505,0x110101021001,[.raw 2 0x35ddf7d 14 0x1410132012d020c08013a020104]⟩,⟨2,4533,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,24763,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c020308013c020104]⟩,⟨2,6935,0x1101001211011,[.raw 2 0x177dd75 21 0x54105350a34052c0a23061904110a030f11013c02]⟩,⟨2,8937,0x1121001010011,[.raw 2 0x177ddf5 25 0x5410a3f05380f370535021d021902140211020e1415013202]⟩,⟨2,96513,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13f02013302]⟩,⟨2,8417,0x110211000011,[.raw 2 0x35f5ff5 8 0x133022404013f02]⟩,⟨2,73574,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013f02]⟩,⟨2,0x2b388,0x110120001110,[.raw 2 0x35dff57 30 0x13d02193c193a32380a36022b32232219181704150e11500c320601aa19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5280.length) := [(8782,0,0),(18101,0,1),(18561,0,2),(18445,0,3),(18052,0,4),(18329,0,5),(18051,0,6),(17753,0,7),(18610,0,8),(17792,0,9),(18038,0,10),(18493,0,11),(17554,0,12),(8122,1,1),(17330,1,2),(18756,1,3),(17895,1,4),(18066,1,5),(17982,1,6),(18002,1,7),(19002,1,8),(17910,1,9),(19143,1,10),(17924,1,11),(17713,1,12),(8307,2,2),(17956,2,3),(18813,2,4),(18174,2,5),(18257,2,6),(18856,2,7),(17830,2,8),(18476,2,9),(17927,2,10),(17256,2,11),(18387,2,12),(0x9df0f,2,49),(8167,3,3),(18073,3,4),(17788,3,5),(18499,3,6),(18686,3,7),(17420,3,8),(19076,3,9),(18019,3,10),(17810,3,11),(17239,3,12),(50688,3,43),(0x9d004,3,58),(0x26749b,3,61),(0x41146b,3,64),(8279,4,4),(17245,4,5),(17529,4,6),(18283,4,7),(18872,4,8),(17572,4,9),(19592,4,10),(18989,4,11),(17611,4,12),(8362,5,5),(17407,5,6),(18698,5,7),(18612,5,8),(18202,5,9),(18645,5,10),(19126,5,11),(18064,5,12),(0x245cb,5,65),(0x30ee5,6,6),(18445,6,7),(18641,6,8),(17621,6,9),(18545,6,10),(18844,6,11),(18334,6,12),(0x679c7,6,29),(0x1eb1d6,6,36),(0xda390,6,45),(0x1273dd,6,60),(0x10eaad,6,62),(8446,7,7),(18332,7,8),(18256,7,9),(17859,7,10),(18274,7,11),(18019,7,12),(8419,8,8),(18614,8,9),(17381,8,10),(17183,8,11),(18801,8,12),(8476,9,9),(18805,9,10),(18251,9,11),(18286,9,12),(8077,10,10),(17923,10,11),(18688,10,12),(8305,11,11),(18339,11,12),(7875,12,12),(0x32f61,12,31),(0x52b16,12,45),(0x2b9a14,12,47),(0x1d923,13,49),(77866,14,52),(0x79103,15,65),(0x6f9c3,20,36),(0x1f6a7,20,45),(24690,20,56),(17226,23,65),(0x76f7c,24,49),(8668,25,43),(26470,25,49),(0x22e9d,25,55),(0x26d4f,25,62),(0x1eb90,25,64),(0x252cd,27,65),(75180,28,65),(37298,31,47),(0x6fb21,31,55),(0x35e7f,33,49),(0xd96fb,35,47),(0x26f742,36,44),(0xc8869,36,47),(31098,36,56),(0x25d194,36,58),(0x1c84b2,36,61),(0x209005,36,62),(0x1eb385,36,64),(45046,41,65),(0xc4018,45,55),(0x1908f,45,63),(0x27b5a,47,52),(81278,47,55),(0x95462,47,56),(0x3c90a,47,61),(0x75e10,47,62),(0x1b8e3,48,55),(0x61e0e,50,50),(0x8919a,52,55),(36878,53,61),(14001,55,57),(0x3644a,56,63),(0x38a9a,56,64),(0x97195,56,65),(0x49a4d,57,59),(0x3a46b,57,63),(0x330b2,57,64),(0x4b904,57,65),(71333,61,61),(0xb1f08,61,62),(0x9b23a,62,64),(0x1cef9,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31613,![4,-2,1,1,0,2,0,0,-3,-3,2,-4,2]),(1335,![12,-40,-38,2,3,3,3,15,3,-2,23,-25,-3]),(406,![23,-20,13,-6,-14,-7,16,-40,-8,36,15,5,23]),(233,![6,23,27,-7,-25,27,8,3,-28,-29,40,-36,7]),(588,![20,14,-10,-4,-9,-30,-18,29,-12,-2,2,9,40]),(4455,![5,8,-2,-40,-9,-14,5,13,-6,18,6,1,-31]),(1297,![11,18,-18,-14,40,23,20,0,-34,19,-38,-30,17])]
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
theorem conclusion : AffineWireTree.Solves t5280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5280

namespace W113Vega13.C08.N5282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x415dd3da69646b80,0x210010001111,[.raw 2 0x3df7f55 16 0x1420130012f02060801410137012c06]⟩,⟨2,0x90e01d5a17d21de,0x1210010000111,[.raw 2 0x1df7fd5 16 0x142014101370130012f02060c012c02]⟩,⟨2,0x30fbde2a66c4334,0x110100021100,[.raw 2 0x35dff5f 28 0x140020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x404685d807207fa,0x110100021110,[.raw 2 0x35dff57 38 0x14002030201067d41643a7d3864371936062b012601fa23461964170a150a1101fa0604a61b]⟩,⟨2,0x42653d291ae41c8,0x1012010001111,[.raw 2 0x1df7f55 14 0x1370131012f020308013b020604]⟩,⟨2,0x622313e4efb8f26,0x110121001110,[.raw 2 0x35ddf57 41 0x13d02060405ee42058a4104d83f01af3c02c53b03903a03a938312b132803f42303ae193c1610cd19]⟩,⟨2,0x24cde701626790c0,0x200100111100,[.raw 2 0x3fdf55f 27 0x130020a420541053805370533021d021902140211020e0a061417]⟩,⟨2,0x16df10efffa73f14,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131013006013302]⟩,⟨2,0x103e1cfcedd21d4,0x1010010201111,[.raw 2 0x1df7f55 18 0x1370131012f0224022302030c013b020604]⟩,⟨2,0x27a108e9de40e40,0x110100020001,[.raw 2 0x35dfffd 16 0x1390137013206013a02060203020108]⟩,⟨2,0x3dc586fcd1e40e8,0x110100020011,[.raw 2 0x35dfff5 14 0x1390137012706013a0206020306]⟩,⟨2,0x134ca2aaab7d12a8,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013a0203020106]⟩,⟨2,0x129bfbb79bc18256,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0xfd5607166122ba,0x1101001210011,[.raw 2 0x177ddf5 29 0x542053905370534052e052d2823061906130611020e14012819013202]⟩,⟨2,0xbc23bc11c4c9ba6,0x1101201011011,[.raw 2 0x177dd75 14 0x1370131012d020302010a013c02]⟩,⟨2,0x7bb6546292f49c6,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x453cee1bba6c766,0x110201011001,[.raw 2 0x35fdd7d 14 0x1370132012d0203080141020104]⟩,⟨2,0xb0218dc8953089a,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0x14b071a7b4120b7e,0x110201011011,[.raw 2 0x35fdd75 23 0x54205370532052c0a240421041d021914031413014102]⟩,⟨2,0xcaf551172e464d2,0x1010210101110,[.raw 2 0x1df7757 10 0x1370131012706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5282.length) := [(0x31b3444f746c100dc,1,1),(0x783b5ead1a89fd44,1,25),(0xd64ba0c9090628f0,1,59),(0xcb503a874b78f1e4,1,65),(0x23134c53b605f578,3,29),(0x4367d24a92390d7a,3,40),(0xd3a9a930827c5f7c,3,54),(0xeaac6816d4113b78,3,55),(0x62063419594d8bfe,3,56),(0x181474eecacbc2b98,3,59),(0x472c4260245e44e2e,3,64),(0x5191db7cda0be724,6,13),(0x121f7f85115025fc,6,29),(0x9e37066d078e82a8,6,30),(0xa39c6167fe8abe7c,6,31),(0x9a1e4468401583a8,6,33),(0x161fd3c89e44356e,6,43),(0x11dedb194a474b25a,6,47),(0x4a349da726b5969ac,6,53),(0x1cb29f7f71b205d04,6,61),(0x23a3848166b8eba0,20,36),(0x2bddb7b2422acfa,20,47),(0xd6ec9b6f536500c,25,31),(0x28c9cc9b966f3fe8,25,33),(0x1683b6089c1ba748,25,36),(0xa2a4ebcae760d16,25,43),(0x8881c2a472347220,25,55),(0xb3e223a94faaf70,25,61),(0x639ffe60ea028792,25,66),(0xb72dacc57551f70,29,29),(0x6fa9b9901d5d4398,29,45),(0x4beaae003ca8cde0,29,47),(0x4148954a3c9542dc,29,62),(0x274152c0f3361dc4,31,61),(0x46ffcb739d49e2d8,31,64),(0x1182be11dfe61110,32,36),(0x1c0f8e66549a649b0,35,36),(0x1e604197e587ac34,35,66),(0x9973506b1219f8e,36,38),(0x2a132d4ad960b5c68,36,50),(0x1dab28d2beaf52814,36,55),(0x197271682d1d9ea98,36,59),(0x8be118eb97fcfd38,36,64),(0x639062a23996128,43,44),(0x253612b41a45dc1,43,55),(0xbde0b01ac584e75,43,56),(0xf5b9d188243af55,43,59),(0x9e66b3f34b080ff,43,60),(0x16a170aae074bc7a,43,66),(0xddf6c5c370a8a867,44,62),(0x1622441d535ed063d,45,55),(0x406e0fb0c3b98f3e,47,56),(0xc861ae44cd185764,47,59),(0x1161604196b2f0435,47,60),(0x143f4b3d8ff3085d4,47,61),(0x6c2225e8c4c22c5a,47,64),(0x1b49318b46ae94465,47,66),(0x89d3a75f7608e334,48,48),(0x7e1bc3cb778d2430,48,61),(0x326a08fe39e6dc3c,49,64),(0x2c8cf11f63423619,50,60),(0x21926238011d4652,50,62),(0x18e2f85f4f9a5de34,52,55),(0x1a69acb9d8fc53187,55,62),(0x35194eb46fd2639a,55,66),(0xa839534cb7181eea,59,62),(0x2a9c893617c6f5d7,60,60),(0x1fccb6d7d4bf894db,61,66),(0x6575ca93fe863656,64,66),(0x39fb44309188fb5e,66,66)]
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
theorem conclusion : AffineWireTree.Solves t5282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5282

namespace W113Vega13.C08.N5284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xddb08350d3988338b6b23da6,0x1001200110000,[.raw 2 0x1f7f5ff 29 0x14302012a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17]⟩,⟨2,0x2bc205f2157f218f00ff03c2,0x1002100111000,[.raw 2 0x1fdf57f 27 0x1430203040538322f052e322c022b0220161e041b041a2c0e7815]⟩,⟨2,0x628ed3f1d2a8896fbb153a7e,0x1001100210000,[.raw 2 0x1f5fdff 29 0x1430219381937032b01aa230a20221f3c1e141a14161412140e01b917]⟩,⟨2,0x5b2ff3ca242b6ec5e6fbea1a,0x110210000111,[.raw 2 0x35f7fd5 15 0x193d012b012a190701430206020306]⟩,⟨2,0x797ac5eb15cdb0faa9fe59ec,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x2668def024ff9826fc1c5816,0x110011200111,[.raw 2 0x35f5fd5 33 0x492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea1170143020304]⟩,⟨2,0x93fd39596d3502afa002d140,0x1001020110001,[.raw 2 0x1f7f5fd 44 0x3f44301964106a03b01963a04bf380adf360ed331542b092808fe2306e61902de161e1221fe1b013d020604]⟩,⟨2,0x52f9a48ebbb821adf9a6f1a,0x1001010210001,[.raw 2 0x1f77dfd 48 0x3f44301964106a03b01963a04bf380adf360ed331542b092808fe2306e61902de161e1221fe1b013e02060203020108]⟩,⟨2,0x12e0c27e0d3dce811bf700e6,0x2101111100,[.raw 2 0x3fdd55f 12 0x14202030401370135013106]⟩,⟨2,0xa3d57a227562053b3de266a,0x1101000210001,[.raw 2 0x177fdfd 14 0x139013701310223080127020604]⟩,⟨2,0x21dc7c5a36f49c8603a8c03e,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩,⟨2,0x142950c07171c0276dfb1a5e,0x1001010210011,[.raw 2 0x1f77df5 23 0x19431935012b0129141a14190a10640f013e0206020306]⟩,⟨2,0x36dbc5b935521cfeb21e2d32,0x1021011010011,[.raw 2 0x1f75df5 29 0xa43053d0f3705320f2f021902180217040d1e0614031417013e020304]⟩,⟨2,0xe44afd984cebaa6a2cd9820,0x1110100001112,[.raw 2 0x15dff57 31 0x134024142018c384b323c300a2c032b0220021f041a541902116e0301d719]⟩,⟨2,0x5fbf7513cb8f834474681ca,0x1001010120100,[.raw 2 0x1f777df 31 0x13a02053d6937322c022b37275a240221141f281d0217021202a20301cd19]⟩,⟨2,0x18ca71e0476abb1b77f934c4,0x1001010120110,[.raw 2 0x1f777d7 30 0x13a02010402ac43019638019637062b01280a213c20781f04d80302c513]⟩,⟨2,0x4f9967150dc69945d92c6216,0x120101010001,[.raw 2 0x37dddfd 43 0x2ac43193c01963801af37192d062b01280a213c20781f02de150143013d01370131012f02230206020310]⟩,⟨2,0x38127e1ad9000bf07ccf51ae,0x110100021100,[.raw 2 0x35dff5f 25 0x14002030401290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x195da0889a8c024b1684d008,0x110101020100,[.raw 2 0x35ddfdf 39 0x14002060401af434b3d4b3701fa354b2c0d2b032801a01a01e6193c141e1264100ac60307841b]⟩,⟨2,0x17b7022221b4105a1c72292e,0x110101020110,[.raw 2 0x35ddfd7 35 0x142013d013706644332386436323501c831082b032801c8231e1a3c1905bc0303a917]⟩,⟨2,0xb27a8bcd9113cd60317e830,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370131012f060130020604]⟩,⟨2,0x3f2f537f13ae43d783613586,0x100200111100,[.raw 2 0x37ff55f 25 0x130020f4305380a370531052f061f021902140a060a030a15]⟩,⟨2,0x10ef4d1897ba17adf9544680,0x1011010200011,[.raw 2 0x1d77ff5 25 0xa4305380537053505340532021e041904160f130130020604]⟩,⟨2,0x2096621c8d85f73d54acf176,0x1002100110010,[.raw 2 0x1fdf5f7 34 0x143020104053a323814320a30192f012b0a230220061f0e11100e1406018c034b1b]⟩,⟨2,0x3121c1f50db5b268ba92944,0x1002100111010,[.raw 2 0x1fdf577 35 0x14302030201060542053a323814320a30142f012b0a230220061f0c11120e0a064b1b]⟩,⟨2,0xaf2afa027713770bfcd8ad2,0x2100111110,[.raw 2 0x3fdf557 21 0x14301420130012f04030401020d01380137013106]⟩,⟨2,0x2496a727aa6d88792cdfc62,0x210110001110,[.raw 2 0x3dd7f57 12 0x13d0201370131012d022308]⟩,⟨2,0x162b7a2cf882ec228a571ae6,0x20110101100,[.raw 2 0x3fd775f 23 0x132020543053f0f370f2e02140212040e020d0a031e13]⟩,⟨2,0x88427b92ed450ff12c327402,0x110100200100,[.raw 2 0x35dffdf 31 0x13e020537052c0421061e061a161906170416021402120211060d5a03461b]⟩,⟨2,0x844c4c7feb6bb2af5e2918,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040133020304]⟩,⟨2,0xa1afef1a8eba0a135e76bf4,0x1210110000110,[.raw 2 0x1dd7fd7 14 0x141013d013706012d0223020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5284.length) := [(0xbb1109f355214b40be758e4e,3,38),(0x1c348f4883e8e89ac166fd30,3,40),(0x3e4521afe8ab73c40cd02906,3,41),(0x7214f3b3dc222e5f51fd37b4,6,40),(0xcaf17fc84fbe121d97af3f00,13,14),(0xf618a1721ab799a5f5dc51c,13,43),(0x668b170cb63808cc63da05e8,13,53),(0x48345d7b3d35595604822bb8,14,14),(0x691a6c475020bab3164bbc76,14,55),(0x235c9db59f3587cb6c97531c,16,16),(0x28b4e34a22cfb6395a431e34,16,26),(0x9685ae1c565579af80fe0ec,16,43),(0x4d6870336e8dee5930b8d21a,16,61),(0x4c39f25d02d1661ce3753d74,17,17),(0x6c3467aff7bcee50fa75d04,17,19),(0x57a643e0118c7d778411db84,17,55),(0x1fdff82fd4364d49749a5294,17,59),(0x71e4d17234673f0c2911116,18,43),(0x53ef9a8d0323b57c58ca2abc,19,25),(0x69ff7fa72099cc20992512c,19,43),(0x58ade8b3e20bb08a295c6b98,22,24),(0x9ec38932ec9eacad4c532bf4,23,25),(0x370195ec1548b26018992990,24,25),(0x481c9c1b31a0f2173ee36f8,25,29),(0x151064a40ec06cbfaa3ce0a,25,42),(0xa9c64e909ae77fd1614ff45a,25,66),(0x12a2477c8fb4db4e2d5602c0,26,26),(0x3f007092dfea40a0f3f244dc,28,64),(0xe68e1f82d02a9208c336478,29,29),(0x2ea609fffb297e2617090fb0,29,32),(0x49e6c47a31f25727e075af2e,29,55),(0x17606ddc487bcbf940b24f338,30,31),(0xb84363417a25a9855119f18e,30,60),(0x3b1f8f44e90ca28dfa28a6e6,30,64),(0xb0262e9f7cecc55e09ac978,31,43),(0x1f2342349766ace6145a4958,31,53),(0x4065a6c8cbc3686ced5caf00,31,56),(0x499f88e87ffe76f4abb35138,32,33),(0x177b80d5a267af43da50846,33,43),(0x13d96ba52bebfd9c2a288968c,33,62),(0x22819c43e4e766ed83949f12,35,38),(0x649898b7e36dce65fce1b67e,35,42),(0x4ebacb18e4336f931fae5f2,38,55),(0x3c77e27650e27919a1c38e9d,38,62),(0x54a665b810138d17c16ccf9e,38,67),(0x25fb2c180c1ef5618044d9e,40,43),(0x4e0d0d6bb7dfb73cf92df83,40,47),(0x302b8ee0a83881addf67c9,40,55),(0x261f8ecf578f846bb6d6a7a,40,56),(0xb8cf58998c83c95ddde6e9e,40,61),(0x1df2bf5ab2f74e98b86ecc2d,40,64),(0x21a965ca7904d7a3f05a654c,41,67),(0x10409bf31bfdda34c9138cb6,42,47),(0x1fed468570417fe365c6617,42,55),(0x3dc4781478b67f15b60cf86f,42,61),(0x317ac12445c284849824563b,42,64),(0x1cb36a2184c95523d8934e2,43,43),(0x665b0878c05ec96b81c448d,43,54),(0x27981533c9b00f673b8a5aa,43,57),(0x41db3899021ed9185bea9352,43,61),(0xa4938dc86252141c4fbf2094,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5284

namespace W113Vega13.C08.N5286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x375a6,0x110011001211,[.raw 2 0x35f5f75 13 0x14302014401410140013f0209]⟩,⟨2,35395,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,16205,0x1001100110200,[.raw 2 0x1f5f5ff 13 0x14401410140013f0209014302]⟩,⟨2,25599,0x1012010001111,[.raw 2 0x1df7f55 14 0x1370131012f020308013b020604]⟩,⟨2,61276,0x210011001111,[.raw 2 0x3df5f55 10 0x14302013b0137013106]⟩,⟨2,56785,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370131012d06012702]⟩,⟨2,5632,0x1101201011001,[.raw 2 0x177dd7d 14 0x1370131012d020308013c020104]⟩,⟨2,57981,0x1001011210001,[.raw 2 0x1f75dfd 38 0x7d41643a7d3864371936062b012601fa23461964170a150a1101fa0604a61b013e0203020106]⟩,⟨2,16283,0x1101001210001,[.raw 2 0x177ddfd 14 0x14401380137013101300a012702]⟩,⟨2,31926,0x1101001210011,[.raw 2 0x177ddf5 29 0x144405430a370f350a300a2304190413021206110210020e2819013202]⟩,⟨2,31890,0x1101001211001,[.raw 2 0x177dd7d 18 0x144013801370131013002030c013c020104]⟩,⟨2,0x37666,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013a0203020106]⟩,⟨2,33026,0x1001010210011,[.raw 2 0x1f77df5 33 0xf3b0a3905370a360a35012b0a1a1a1902160a14021308105519013e0206020306]⟩,⟨2,77759,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,65587,0x1121001010011,[.raw 2 0x177ddf5 27 0x544053f0539053814370a2e04140211020e020d0a031e17013202]⟩,⟨2,8259,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13202144405430a370f350a300a2304190413021206110210020e2819]⟩,⟨2,22754,0x1001210101110,[.raw 2 0x1f77757 12 0x13102010401370132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5286.length) := [(12243,0,0),(24497,0,1),(24521,0,2),(24721,0,3),(24698,0,4),(24793,0,5),(24343,0,6),(24656,0,7),(24715,0,8),(24980,0,9),(25013,0,10),(24577,0,11),(25271,0,12),(12600,1,1),(24794,1,2),(24708,1,3),(24673,1,4),(24416,1,5),(24994,1,6),(24569,1,7),(25165,1,8),(25120,1,9),(24672,1,10),(24830,1,11),(24488,1,12),(12198,2,2),(24707,2,3),(24697,2,4),(24718,2,5),(25028,2,6),(24589,2,7),(25111,2,8),(24896,2,9),(25138,2,10),(24524,2,11),(24416,2,12),(12348,3,3),(24722,3,4),(24707,3,5),(24713,3,6),(24731,3,7),(24728,3,8),(24721,3,9),(24724,3,10),(24749,3,11),(24711,3,12),(0x18817d,3,17),(0x4d9ba,3,43),(21316,3,44),(0x149e29,3,45),(0x2f9027,3,49),(0xcc05e,3,55),(0x7a7a39,3,56),(0x268ca3,3,62),(0x22efdd,3,64),(0x11e786,3,65),(12398,4,4),(24747,4,5),(24715,4,6),(24658,4,7),(24757,4,8),(24786,4,9),(24657,4,10),(24685,4,11),(24711,4,12),(12395,5,5),(24260,5,6),(24799,5,7),(24386,5,8),(24641,5,9),(24768,5,10),(24704,5,11),(25280,5,12),(12014,6,6),(24509,6,7),(24798,6,8),(25351,6,9),(24616,6,10),(25054,6,11),(25698,6,12),(0xf1847,6,47),(0xa3d02,6,53),(0x145e7a,6,55),(0x19ee33,6,56),(0x29af9a,6,57),(0x22eccc,6,62),(0x2597c9,6,68),(12376,7,7),(24626,7,8),(24759,7,9),(24955,7,10),(24599,7,11),(25027,7,12),(12418,8,8),(24868,8,9),(24323,8,10),(25052,8,11),(24579,8,12),(12256,9,9),(24328,9,10),(24833,9,11),(23816,9,12),(12095,10,10),(25052,10,11),(24746,10,12),(12282,11,11),(24392,11,12),(11679,12,12),(85099,12,43),(0x49d08,14,68),(0x36f0d,17,68),(0x664c8,18,55),(0x7fc61,20,36),(38364,20,57),(0x2020a,22,55),(0x1e422,25,36),(18942,25,43),(0x380e3,25,47),(0x5d820,25,52),(8116,25,62),(0x5f179,25,68),(0x38ea9,31,55),(57648,31,56),(0x3d5fd,33,55),(0x9b6d1,35,36),(0x79810,35,47),(6624,35,68),(0x6a327,36,53),(0x2d74d0,36,56),(0x51b1f,36,59),(0x1a99be,36,64),(43560,43,53),(56896,43,55),(7272,43,59),(1976,43,61),(0x2c8d9,44,62),(0xc2fa9,45,56),(0x2d474,47,48),(0x264d8,47,55),(0x1b0f37,47,56),(52641,47,61),(0x13e940,47,65),(0x26b31,47,67),(0x6c086,48,68),(0x317f2,49,64),(0xe9208,52,53),(0x1540a7,52,55),(0x3b22d,52,61),(0x1cbb38,55,56),(0x15a47d,55,66),(0x38a82,55,67),(0x135412,55,68),(0xe1d16,56,56),(0xe5217,56,62),(0x17f194,56,68),(0x1560e1,57,58),(0x7ea3b,57,59),(0xa4605,57,64),(0x15ea6f,59,68),(0xd7765,61,68),(0x17fe44,62,64),(0x10516b,65,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1075,![17,7,29,0,2,-4,-7,10,-21,-15,-40,21,0]),(2866,![13,-1,-6,0,0,11,29,6,1,-20,-1,-7,-40]),(886,![14,-40,-13,0,-2,28,-18,15,-32,-30,13,-14,19])]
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
theorem conclusion : AffineWireTree.Solves t5286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5286

namespace W113Vega13.C08.N5287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbcdcbe8,0x210011001111,[.raw 2 0x3df5f55 10 0x14302013b0137013106]⟩,⟨2,0x286817f,0x110120001110,[.raw 2 0x35dff57 34 0x13d027d41643a7d3864371936062b012601fa23461964170a150a1101fa0604a61b]⟩,⟨2,0x858605,0x110121001100,[.raw 2 0x35ddf5f 31 0x1440206040f3b0a3905370a360a35012b0a1a1a1902160a14021308105519]⟩,⟨2,0x73a70fe,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201370133013106]⟩,⟨2,0x2136841,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132013106012e02]⟩,⟨2,0x1038d53,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370131012d06012702]⟩,⟨2,0xf21359,0x1101201011001,[.raw 2 0x177dd7d 14 0x1370131012d020308013c020104]⟩,⟨2,0xa578b80,0x110101020001,[.raw 2 0x35ddffd 14 0x1370132012d06013a0203020106]⟩,⟨2,0x480c30,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370131012f06012c02]⟩,⟨2,0x12b69ae,0x110101021100,[.raw 2 0x35ddf5f 33 0x14002060203060f3b0a3905370a360a35012b0a1a1a1902160a14021308105519]⟩,⟨2,0x341b058,0x1101001210011,[.raw 2 0x177ddf5 23 0x53905371423021904130211020e0a030a011413013202]⟩,⟨2,0x25e8f46,0x1001210100110,[.raw 2 0x1f777d7 14 0x14102010401370132012d020308]⟩,⟨2,0x6b9a16,0x1121001010011,[.raw 2 0x177ddf5 27 0xa3f053814370535052e021d021902140211020e0a031917013202]⟩,⟨2,0x6e18297,0x100100111200,[.raw 2 0x37df57f 12 0x1300201370131012f020608]⟩,⟨2,0x12e8b5,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133013106013002]⟩,⟨2,0x21ee448,0x1001210100100,[.raw 2 0x1f777df 31 0x14102053d6937322c022b37275a240221141f281d0217021202a20301cd19]⟩,⟨2,0x2bfde58,0x1101021010011,[.raw 2 0x177ddf5 21 0x544053d0539053706190211020e0a030a11013202]⟩,⟨2,0x3d373ac,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370131012d022308012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5287.length) := [(0xa6853,0,0),(0x14d108,0,1),(0x14d075,0,2),(0x14d0ca,0,3),(0x14cfcd,0,4),(0x14d079,0,5),(0x14d176,0,6),(0x14cfbb,0,7),(0x14d15a,0,8),(0x14d18f,0,9),(0x14d14d,0,10),(0x14d13c,0,11),(0x14cf87,0,12),(0xa67ac,1,1),(0x14d2a9,1,2),(0x14d098,1,3),(0x14d1e3,1,4),(0x14d0af,1,5),(0x14cff8,1,6),(0x14d28f,1,7),(0x14cecf,1,8),(0x14ce94,1,9),(0x14cf71,1,10),(0x14ce42,1,11),(0x14d4c9,1,12),(0x2bda0336,1,36),(0x1e91a9f,1,52),(0x4c6e4a7,1,68),(0xa68cf,2,2),(0x14d083,2,3),(0x14d0a8,2,4),(0x14cfdb,2,5),(0x14d013,2,6),(0x14cf98,2,7),(0x14d0bb,2,8),(0x14d2a7,2,9),(0x14cfa8,2,10),(0x14d1cb,2,11),(0x14d0fc,2,12),(0xa684a,3,3),(0x14d0e7,3,4),(0x14d0a8,3,5),(0x14d0b8,3,6),(0x14d091,3,7),(0x14d090,3,8),(0x14d09a,3,9),(0x14d07b,3,10),(0x14d092,3,11),(0x14d0a3,3,12),(0x1b86138c,3,15),(0x78c0ff9,3,38),(0x114d4f24,3,43),(0x516cc86,3,58),(0xabf5952e,3,59),(0x338625f,3,60),(0x9ab0373c,3,62),(0x4ea85b48,3,64),(0x368cdcd6,3,65),(0x1073d9ec0,3,68),(0xa68bd,4,4),(0x14d098,4,5),(0x14cde1,4,6),(0x14d01a,4,7),(0x14d0e5,4,8),(0x14d0d6,4,9),(0x14cfb2,4,10),(0x14d1f9,4,11),(0x14d120,4,12),(0xa6874,5,5),(0x14d095,5,6),(0x14d0bc,5,7),(0x14d0fc,5,8),(0x14d094,5,9),(0x14d105,5,10),(0x14d11a,5,11),(0x14cfec,5,12),(0xa6b8b,6,6),(0x14d007,6,7),(0x14d1ee,6,8),(0x14d1cd,6,9),(0x14d285,6,10),(0x14d0ec,6,11),(0x14cb7f,6,12),(0x9ac8c93,6,55),(0x38893899,6,57),(0x836d3388,6,59),(0xa6a4d,7,7),(0x14d00e,7,8),(0x14cd87,7,9),(0x14d14c,7,10),(0x14d21d,7,11),(0x14cda8,7,12),(0xa683f,8,8),(0x14d0a0,8,9),(0x14d0f1,8,10),(0x14cf1d,8,11),(0x14d162,8,12),(0xa6a23,9,9),(0x14cf75,9,10),(0x14ce99,9,11),(0x14d4fd,9,12),(0xa6949,10,10),(0x14cfa1,10,11),(0x14ceca,10,12),(0xa670e,11,11),(0x14d3bb,11,12),(0xa6916,12,12),(0x1187986,12,43),(0x16a2b9d8,12,47),(0xc91fd1b,12,64),(0x6c2d39e,14,55),(0x1fc9a4e,17,55),(0x5f84a52,18,55),(0x738bd5,19,55),(0x1681248f,20,36),(0x28bf0aa,20,57),(0x5ee689d,25,35),(0x112796b,25,43),(0x1a79c213,25,47),(0xd30b357,25,48),(0xc73516e,25,52),(0x13c7b924,25,55),(0x3e1261d,25,62),(0xd213b23,25,63),(0x22e0836,25,66),(0x45c20eb,27,55),(0xffa2674,31,55),(0x4ef5535,32,55),(0x1edf2b9d,33,55),(0x75cad5ab,35,36),(0x4029b13d,35,57),(0xeaef393,36,47),(0x2a351630,36,58),(0x28e27f1f,36,59),(0x3d75ee6,36,61),(0x983040b6,36,64),(0x1b6e621,43,56),(0x41def17,43,59),(0xc76b669,47,49),(0x2467a422,47,56),(0x47ef0fe,47,59),(0x21915f96,47,65),(0x57e1b703,47,68),(0x128307,51,57),(0x11e81621,52,59),(0x1bb965df,53,66),(0x48f3537d,55,56),(0x5a688e13,55,57),(0xa4c9665,56,57),(0x3f0b6730,57,68),(0x4630277b,59,66),(0x2dc7f95,61,68),(0x62a4b090,62,64),(0x332113,62,66),(0x13f275,64,68)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30f02c9,![0,1,3,0,1,-1,-2,1,-2,-1,-4,3,1]),(0x5bc06,![7,-40,6,0,15,11,1,21,-16,-36,0,-37,38]),(0xd3232,![4,-29,0,0,-16,21,13,-27,13,-11,40,-29,13]),(0x25f7616,![0,0,0,0,1,0,-4,-2,0,2,-1,0,4]),(0x1600cd,![0,1,4,0,12,-1,-38,-24,1,22,-8,-5,40]),(0x4b34582,![0,1,2,0,0,2,-3,2,-4,-4,1,-1,1]),(0x5cbe4,![13,-40,-30,0,-12,12,33,5,10,-18,36,-23,-28]),(0xa2ed6,![5,5,7,0,-13,-7,27,-31,12,40,0,7,-11]),(0x91755,![5,40,13,0,-33,-19,3,29,-1,-6,22,-2,-20])]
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
theorem conclusion : AffineWireTree.Solves t5287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5287

namespace W113Vega13.C08.N5288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf2ee088a32c604e14c,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020133020c04]⟩,⟨2,0x239f762b1279709d68,0x100100211100,[.raw 2 0x37dfd5f 27 0x130020a3a05390a380a370a32052c0a23081906150614140c1e17]⟩,⟨2,0x3bd43685d2bf95541e,0x110201010001,[.raw 2 0x35fddfd 12 0x1370132012d060131020104]⟩,⟨2,0x27a643ad1362f7b32,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013302]⟩,⟨2,0x541e56145c5319f1bc,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020130020c04]⟩,⟨2,0x2ff1f52975d9a66b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x133020c04013002]⟩,⟨2,0xfb76d996b4920e0ac,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x269780c87b13432ee,0x1101001210011,[.raw 2 0x177ddf5 27 0x53a05390a3705351e23021a041906130611020e0a012317013202]⟩,⟨2,0x36c1e4a826d0e05e8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x13e6a8cfdc5ecc9478,0x1110001020011,[.raw 2 0x15fdff5 30 0x1370204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x6a8b39b6b9291da8bc,0x110201010011,[.raw 2 0x35fddf5 22 0x19637062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0x2aa3a0f11ede5567fa,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x155bebcc4af89051f0,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x38f32eac4449832478,0x110101001012,[.raw 2 0x35ddf77 21 0x13a020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x5b85ba0dbf23bd815c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x3345feb618d075158e,0x1001011110002,[.raw 2 0x1f755ff 32 0x193805361931012b0a201619021702150211280c3c15013a01340130012f0209]⟩,⟨2,0x6824372e83681abf0c,0x110100001112,[.raw 2 0x35dff57 32 0x13a01340130012f0209193805361931012b0a201619021702150211280c3c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5288.length) := [(0x217ac4ae8f670e9af60,3,13),(0x5fba9a9379447fc140,3,14),(0x1b74d66200af88ee2a4,3,53),(0x384e5dcd290e0b0804,6,14),(0x16b7fddb3ab8f874778,6,32),(0x28e50ce8df090b0b8,12,43),(0x10bf142e488fff0430,13,53),(0xa62d087301a2d77556,13,56),(0xf5b5eab70b890bb82c,13,57),(0x5b8eb9bf6aa868e2d4,13,58),(0x1b1dd36b2ade1da82c,14,14),(0x1bd8b4279815132034,14,17),(0x5a578bcd32aea19be8,14,33),(0xd937d5a52deb019d8e,14,47),(0x5183dc4a6c98a4b202,14,55),(0xe0ba05c8b1b23b6e2e,16,48),(0x18f1843c54e31d1cc30,16,55),(0x176997229cf04bdbf8,17,31),(0x5715dca366ebd882ce,17,48),(0x50b799777959d3ac84,18,55),(0xd8731a8fc1e77effc,20,25),(0x7dc310838d3510f01c,20,48),(0x11b10cb2bd3b6aa7244,20,58),(0xb6382ea806f7e0772,21,47),(0x1f53a4f5d4789f498,21,50),(0xb2e181040838ca9a34,24,25),(0x1b9df4d96b64c7562e2,24,49),(0xc97cb16b5b289f6a5a,24,53),(0x18474232cb28f14fba0,24,54),(0xdbecd5c9ad805006d6,24,56),(0x60a364f73afd35f3b6,24,57),(0xe8430d4b3399d772a,24,58),(0x5372db6251a011d8a4,25,25),(0x65ca82d1cb6571b778,25,29),(0xda5a8df7c08c5e2538,25,32),(0x732d4a9e527f858350,25,35),(0x4680c8d4f086a97fe,25,43),(0x4c94004c23ffc0a08a,25,46),(0x14cf1732640a8d7346e,25,53),(0xd3ed8c192bf599408e,25,55),(0x39b746971a490caaf8,26,55),(0x36fe412eb8f08fa66c,29,56),(0x29d863e7f3f029f4dc,30,47),(0x18112b3325e0f8ad9e,30,48),(0x1da1921f8f9b6eadc78,31,53),(0x1a37c7d7391126f427a,31,55),(0x1dc740a5dda1a7e1e0,31,56),(0x7a60778387f00cb4d2,31,57),(0x30b3060e2050d0ed24,31,58),(0x11bcac11d349a93c530,32,36),(0x264e29936d7bda1c86e,32,48),(0x2480161bf9aa5b081a8,33,49),(0x2c58af5a3063b03b8bc,33,58),(0x263e25591a7b03f881a,35,39),(0x7844b28f16b86ec986,35,43),(0x8c569acb2a0344ae,37,43),(0x745a430a717b4b03f,38,56),(0x54de71299a3613e3a6,38,58),(0xc3cd8c05a64ce1215,42,47),(0xd7bc6a6b9e41a24e4,42,55),(0xb267f1f776b794b65,43,44),(0x12b9100cb9823a1285,43,50),(0x53932fa4ceb5f12f7a,43,55),(0x7c3c6df53a38fd1fb,43,56),(0x29d9569aece88ae3c2,43,57),(0x3db7f493795df6cb48,43,58),(0x672f821ae5e8e2bbc8,47,56),(0xd766e8ec267a114234,47,58),(0x99c3d6ff4fa6bb257c,48,48),(0x395fc4f1d6eb6f5b596,50,50),(0x5d6dfb6bb0b4831c8c,52,58),(0x71a872d26ebb53cadf,53,58),(0x2882245e7e875a6fb7,54,54),(0xba47e9907c4280127d,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5288

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5288 : AffineWireTree.Solves t5288 goal := N5288.conclusion
theorem solve5287 : AffineWireTree.Solves t5287 goal := N5287.conclusion
theorem solve5286 : AffineWireTree.Solves t5286 goal := N5286.conclusion
theorem solve5285 : AffineWireTree.Solves t5285 goal := AffineWireTree.combine t5285 l5285 goal solve5286 solve5287
theorem solve5284 : AffineWireTree.Solves t5284 goal := N5284.conclusion
theorem solve5283 : AffineWireTree.Solves t5283 goal := AffineWireTree.combine t5283 l5283 goal solve5284 solve5285
theorem solve5282 : AffineWireTree.Solves t5282 goal := N5282.conclusion
theorem solve5281 : AffineWireTree.Solves t5281 goal := AffineWireTree.combine t5281 l5281 goal solve5282 solve5283
theorem solve5280 : AffineWireTree.Solves t5280 goal := N5280.conclusion
theorem solve5279 : AffineWireTree.Solves t5279 goal := AffineWireTree.combine t5279 l5279 goal solve5280 solve5281
theorem solve5278 : AffineWireTree.Solves t5278 goal := N5278.conclusion
theorem solve5277 : AffineWireTree.Solves t5277 goal := AffineWireTree.combine t5277 l5277 goal solve5278 solve5279
theorem solve5276 : AffineWireTree.Solves t5276 goal := N5276.conclusion
theorem solve5275 : AffineWireTree.Solves t5275 goal := AffineWireTree.combine t5275 l5275 goal solve5276 solve5277
theorem solve5274 : AffineWireTree.Solves t5274 goal := N5274.conclusion
theorem solve5273 : AffineWireTree.Solves t5273 goal := AffineWireTree.combine t5273 l5273 goal solve5274 solve5275
theorem solve5272 : AffineWireTree.Solves t5272 goal := N5272.conclusion
theorem solve5271 : AffineWireTree.Solves t5271 goal := N5271.conclusion
theorem solve5270 : AffineWireTree.Solves t5270 goal := AffineWireTree.combine t5270 l5270 goal solve5271 solve5272
theorem solve5269 : AffineWireTree.Solves t5269 goal := AffineWireTree.combine t5269 l5269 goal solve5270 solve5273
theorem solve5268 : AffineWireTree.Solves t5268 goal := N5268.conclusion
theorem solve5267 : AffineWireTree.Solves t5267 goal := N5267.conclusion
theorem solve5266 : AffineWireTree.Solves t5266 goal := AffineWireTree.combine t5266 l5266 goal solve5267 solve5268
theorem solve5265 : AffineWireTree.Solves t5265 goal := N5265.conclusion
theorem solve5264 : AffineWireTree.Solves t5264 goal := AffineWireTree.combine t5264 l5264 goal solve5265 solve5266
theorem solve5263 : AffineWireTree.Solves t5263 goal := AffineWireTree.combine t5263 l5263 goal solve5264 solve5269
theorem solve5262 : AffineWireTree.Solves t5262 goal := N5262.conclusion
theorem solve5261 : AffineWireTree.Solves t5261 goal := N5261.conclusion
theorem solve5260 : AffineWireTree.Solves t5260 goal := AffineWireTree.combine t5260 l5260 goal solve5261 solve5262
theorem solve5259 : AffineWireTree.Solves t5259 goal := AffineWireTree.combine t5259 l5259 goal solve5260 solve5263
theorem solve5258 : AffineWireTree.Solves t5258 goal := AffineWireTree.combine t5258 l5258 goal solve5259 solve5288
theorem solve5257 : AffineWireTree.Solves t5257 goal := N5257.conclusion
theorem solve5256 : AffineWireTree.Solves t5256 goal := N5256.conclusion
theorem solve5255 : AffineWireTree.Solves t5255 goal := N5255.conclusion
theorem solve5254 : AffineWireTree.Solves t5254 goal := AffineWireTree.combine t5254 l5254 goal solve5255 solve5256
theorem solve5253 : AffineWireTree.Solves t5253 goal := N5253.conclusion
theorem solve5252 : AffineWireTree.Solves t5252 goal := AffineWireTree.combine t5252 l5252 goal solve5253 solve5254
theorem solve5251 : AffineWireTree.Solves t5251 goal := AffineWireTree.combine t5251 l5251 goal solve5252 solve5257
theorem solve5250 : AffineWireTree.Solves t5250 goal := N5250.conclusion
theorem solve5249 : AffineWireTree.Solves t5249 goal := N5249.conclusion
theorem solve5248 : AffineWireTree.Solves t5248 goal := AffineWireTree.combine t5248 l5248 goal solve5249 solve5250
theorem solve5247 : AffineWireTree.Solves t5247 goal := N5247.conclusion
theorem solve5246 : AffineWireTree.Solves t5246 goal := N5246.conclusion
theorem solve5245 : AffineWireTree.Solves t5245 goal := AffineWireTree.combine t5245 l5245 goal solve5246 solve5247
theorem solve5244 : AffineWireTree.Solves t5244 goal := N5244.conclusion
theorem solve5243 : AffineWireTree.Solves t5243 goal := N5243.conclusion
theorem solve5242 : AffineWireTree.Solves t5242 goal := AffineWireTree.combine t5242 l5242 goal solve5243 solve5244
theorem solve5241 : AffineWireTree.Solves t5241 goal := N5241.conclusion
theorem solve5240 : AffineWireTree.Solves t5240 goal := AffineWireTree.combine t5240 l5240 goal solve5241 solve5242
theorem solve5239 : AffineWireTree.Solves t5239 goal := N5239.conclusion
theorem solve5238 : AffineWireTree.Solves t5238 goal := AffineWireTree.combine t5238 l5238 goal solve5239 solve5240
theorem solve5237 : AffineWireTree.Solves t5237 goal := AffineWireTree.combine t5237 l5237 goal solve5238 solve5245
theorem solve5236 : AffineWireTree.Solves t5236 goal := N5236.conclusion
theorem solve5235 : AffineWireTree.Solves t5235 goal := AffineWireTree.combine t5235 l5235 goal solve5236 solve5237
theorem solve5234 : AffineWireTree.Solves t5234 goal := AffineWireTree.combine t5234 l5234 goal solve5235 solve5248
theorem solve5233 : AffineWireTree.Solves t5233 goal := AffineWireTree.combine t5233 l5233 goal solve5234 solve5251
theorem solve5232 : AffineWireTree.Solves t5232 goal := N5232.conclusion
theorem solve5231 : AffineWireTree.Solves t5231 goal := N5231.conclusion
theorem solve5230 : AffineWireTree.Solves t5230 goal := AffineWireTree.combine t5230 l5230 goal solve5231 solve5232
theorem solve5229 : AffineWireTree.Solves t5229 goal := N5229.conclusion
theorem solve5228 : AffineWireTree.Solves t5228 goal := N5228.conclusion
theorem solve5227 : AffineWireTree.Solves t5227 goal := AffineWireTree.combine t5227 l5227 goal solve5228 solve5229
theorem solve5226 : AffineWireTree.Solves t5226 goal := AffineWireTree.combine t5226 l5226 goal solve5227 solve5230
theorem solve5225 : AffineWireTree.Solves t5225 goal := N5225.conclusion
theorem solve5224 : AffineWireTree.Solves t5224 goal := N5224.conclusion
theorem solve5223 : AffineWireTree.Solves t5223 goal := AffineWireTree.combine t5223 l5223 goal solve5224 solve5225
theorem solve5222 : AffineWireTree.Solves t5222 goal := AffineWireTree.combine t5222 l5222 goal solve5223 solve5226
theorem solve5221 : AffineWireTree.Solves t5221 goal := AffineWireTree.combine t5221 l5221 goal solve5222 solve5233
theorem solve5220 : AffineWireTree.Solves t5220 goal := AffineWireTree.combine t5220 l5220 goal solve5221 solve5258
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
    have v5220 : Valid t5220 x := by
      refine push_valid 38 t5158 ⟨negLinear l5158, true⟩ x v5158 ?_
      change 0 < evalLinear (negLinear l5158) x
      rw [evalLinear_neg, e5158]
      exact neg_pos.mpr (hneg 4414 (by decide))
    exact solve5220 x (fun j => hw.nonneg _) (weights_mass w hw) v5220
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
