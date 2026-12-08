import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2383 := AffineClosure.negative t2139 l2139
def l2383 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2787 := AffineClosure.negative t2383 l2383
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2788 := AffineClosure.positive t2787 l2787
def l2788 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2789 := AffineClosure.positive t2788 l2788
def l2789 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2975 := AffineClosure.negative t2789 l2789
def l2975 : Linear 13 := ![-1,1,-1,1,-1,-1,1,1,1,-1,1,1,-1]
def t2993 := AffineClosure.negative t2975 l2975
def l2993 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3033 := AffineClosure.negative t2993 l2993
def l3033 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3034 := AffineClosure.positive t3033 l3033
def l3034 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3035 := AffineClosure.positive t3034 l3034
def l3035 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3036 := AffineClosure.positive t3035 l3035
def l3036 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3037 := AffineClosure.positive t3036 l3036
def t3038 := AffineClosure.negative t3036 l3036
def t3039 := AffineClosure.negative t3035 l3035
def l3039 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3040 := AffineClosure.positive t3039 l3039
def l3040 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3041 := AffineClosure.positive t3040 l3040
def t3042 := AffineClosure.negative t3040 l3040
def t3043 := AffineClosure.negative t3039 l3039
def l3043 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t3044 := AffineClosure.positive t3043 l3043
def t3045 := AffineClosure.negative t3043 l3043
def l3045 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3046 := AffineClosure.positive t3045 l3045
def t3047 := AffineClosure.negative t3045 l3045
def t3048 := AffineClosure.negative t3034 l3034
def l3048 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3049 := AffineClosure.positive t3048 l3048
def l3049 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3050 := AffineClosure.positive t3049 l3049
def l3050 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3051 := AffineClosure.positive t3050 l3050
def t3052 := AffineClosure.negative t3050 l3050
def l3052 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3053 := AffineClosure.positive t3052 l3052
def t3054 := AffineClosure.negative t3052 l3052
def t3055 := AffineClosure.negative t3049 l3049
def l3055 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3056 := AffineClosure.positive t3055 l3055
def t3057 := AffineClosure.negative t3055 l3055
def l3057 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3058 := AffineClosure.positive t3057 l3057
def t3059 := AffineClosure.negative t3057 l3057
def l3059 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t3060 := AffineClosure.positive t3059 l3059
def t3061 := AffineClosure.negative t3059 l3059
def l3061 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3062 := AffineClosure.positive t3061 l3061
def t3063 := AffineClosure.negative t3061 l3061
def l3063 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3064 := AffineClosure.positive t3063 l3063
def t3065 := AffineClosure.negative t3063 l3063
def t3066 := AffineClosure.negative t3048 l3048
end W113Vega13.C08

namespace W113Vega13.C08.N3037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe3b7023,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x6f273b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x13c1c95,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x19f1eae,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x708b4b4,0x1101021010001,[.raw 2 0x177ddfd 10 0x1390133013006012702]⟩,⟨2,0x3307acd,0x121101010001,[.raw 2 0x375ddfd 31 0x196357d33323101af307d2e072b02283224462001961d1411039017012d02]⟩,⟨2,0x82568fe,0x110010001112,[.raw 2 0x35f7f57 12 0x138020134012e012c022408]⟩,⟨2,0x54d9a49,0x1020010101110,[.raw 2 0x1ff7757 31 0x12d020196357d33323101af307d2e072b02283224462001961d1411039017]⟩,⟨2,0x11d0e4a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x590619,0x1001101110002,[.raw 2 0x1f5d5ff 12 0x134012e012c022408013802]⟩,⟨2,0x76e3d33,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1370219390c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x3012689,0x1001010121000,[.raw 2 0x1f7777f 35 0x13702193919331931062b012a01fa240a214620321d0a1b320e01c80202ac0102ac1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3037.length) := [(0x7bdbc,0,0),(0xf8087,0,1),(0xf7eb1,0,2),(0xf8596,0,3),(0xf828f,0,4),(0xf815e,0,5),(0xf80ff,0,6),(0xf7f9a,0,7),(0xf809b,0,8),(0xf7dd3,0,9),(0xf7cdf,0,10),(0xf844e,0,11),(0xf8139,0,12),(0x7be94,1,1),(0xf7e35,1,2),(0xf803e,1,3),(0xf8092,1,4),(0xf810a,1,5),(0xf80d2,1,6),(0xf8052,1,7),(0xf7fef,1,8),(0xf806c,1,9),(0xf7dab,1,10),(0xf81ac,1,11),(0xf7f7b,1,12),(0xfe1cd4d,1,16),(0x855fc18,1,29),(0x1a1f34f0,1,32),(0x52b83166,1,36),(0x165f49b0,1,37),(0x19abddbb,1,48),(0xbcf03f2b,1,51),(0x37a9db5d,1,55),(0x7bb25,2,2),(0xf80f3,2,3),(0xf84cc,2,4),(0xf8775,2,5),(0xf83f2,2,6),(0xf7d0d,2,7),(0xf8032,2,8),(0xf7fca,2,9),(0xf7b5a,2,10),(0xf82a5,2,11),(0xf7cd6,2,12),(0x1f656fb5,2,56),(0x7bb9f,3,3),(0xf7c2c,3,4),(0xf80db,3,5),(0xf7ea1,3,6),(0xf8058,3,7),(0xf7ea8,3,8),(0xf833d,3,9),(0xf84a5,3,10),(0xf7878,3,11),(0xf7e9d,3,12),(0x5b0448d,3,14),(0x270acb40,3,25),(0x1360fec1e,3,36),(0xadfdd8e,3,45),(0xe1d230e6,3,48),(0x41dd61c3,3,55),(0xf729517,3,57),(0x7bc2a,4,4),(0xf7e85,4,5),(0xf7c90,4,6),(0xf8417,4,7),(0xf828a,4,8),(0xf7fda,4,9),(0xf84b6,4,10),(0xf7baf,4,11),(0xf7e86,4,12),(0x7bb1c,5,5),(0xf7d1b,5,6),(0xf81b8,5,7),(0xf7eb5,5,8),(0xf8169,5,9),(0xf8481,5,10),(0xf7f46,5,11),(0xf8191,5,12),(0x7bef6,6,6),(0xf81d9,6,7),(0xf80e6,6,8),(0xf8084,6,9),(0xf8346,6,10),(0xf7d9f,6,11),(0xf7ffe,6,12),(0x2a4dcae4,6,51),(0x753479b0,6,55),(0xc0b4175,6,56),(0x7be95,7,7),(0xf7e67,7,8),(0xf8007,7,9),(0xf7e8b,7,10),(0xf80b0,7,11),(0xf8071,7,12),(0x7be46,8,8),(0xf8308,8,9),(0xf7fbc,8,10),(0xf7f37,8,11),(0xf8258,8,12),(0x7be01,9,9),(0xf7eb6,9,10),(0xf8313,9,11),(0xf7f74,9,12),(0x7bbf3,10,10),(0xf8653,10,11),(0xf81ee,10,12),(0x7bbdd,11,11),(0xf7ee9,11,12),(0x7bdb5,12,12),(0x5577368,12,43),(0x15a51aae,12,57),(0x14613fb,16,43),(0xfb6f143,16,53),(0x4a61f34,17,51),(0x1af7390,17,56),(0x8518a9,18,43),(0xc815eb,19,43),(0x2136428,25,29),(0xcb85b8d,25,46),(0x169a7e8,29,43),(0xa4b2527,29,50),(0x1deb5968,29,57),(0x42bd7fb4,30,46),(0x3e2ffbb,32,50),(0x81256f6,32,56),(0x175775c0,33,56),(0x99a69e3,34,57),(0x22a76210,35,53),(0x14b73c,36,43),(0x605b065f,36,44),(0x1700cf69,36,50),(0x143f0c40,36,51),(0x3b95b773,36,52),(0x7bfafa81,36,53),(0x2548b802,36,54),(0x46b1e82,39,46),(0x1d37089,43,44),(0x24d272b,43,45),(0x37d7670,43,46),(0x30c2331,43,48),(0x5e8b026,43,55),(0x69e43de,44,50),(0x1d5255a3,44,55),(0x215c6602,45,45),(0x2e2a100c,45,46),(0x3afb2969,45,49),(0x158cd42,45,50),(0x3c2e741e,45,52),(0x35354b20,45,53),(0x331a99c4,45,56),(0x106c74c5,45,57),(0x40802213,46,57),(0x1f0947b0,47,53),(0x169a63a4,48,52),(0xde31622,50,51),(0xdbc667c,52,56),(0x5510f85b,52,57),(0x2c5b6bff,53,54),(0x2749b3fc,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x114a33a,![0,1,1,3,2,-3,2,-1,-2,-1,-2,4,4]),(65946,![19,-5,-15,-35,30,10,18,-29,-40,27,-3,-15,19]),(0x1b2f0c,![9,6,6,-13,-9,-18,-13,1,-1,9,40,-28,-18]),(0xe231e,![6,-20,29,13,-8,-40,-7,16,-7,7,-4,20,11]),(0x24089e,![0,7,-6,-24,-14,-5,21,3,-3,40,-9,4,8]),(0x25ddb,![14,-26,-40,8,39,-24,10,-11,-11,15,-1,12,-37]),(0x6e3a4,![15,-21,-34,-26,-20,40,7,8,14,4,-8,-8,-27]),(0x113294,![29,8,35,-40,-36,-21,-19,15,-1,13,32,-39,1]),(0x5cdd0,![6,39,-30,-7,-5,-40,34,-4,1,29,22,26,-38]),(0x29653f,![7,1,7,5,-5,-3,-2,-5,21,-40,14,10,-16])]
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
theorem conclusion : AffineWireTree.Solves t3037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3037

namespace W113Vega13.C08.N3038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x236af26f77d8ebf12,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x166876f5135b2e4e6,0x1001010121000,[.raw 2 0x1f7777f 29 0x1370205330531012b322402210c200a1d021b02190a0e280232013719]⟩,⟨2,0x144af0f39eeb8fc9a,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e023739193819361934012b2020161d021a0a180a100c0f018717]⟩,⟨2,0x1600015e66e3ad196,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x2041c8e93e0ee5702,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xc7e4635f419623b2,0x120100111100,[.raw 2 0x37df55f 28 0x3739193819361934012b2020161d021a0a180a100c0f018717012e02]⟩,⟨2,0xa03a49aa69e2b474,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xd312711668072e46,0x1001010210011,[.raw 2 0x1f77df5 15 0x19361932012b012932090139020604]⟩,⟨2,0xc9f609bab60a1246,0x110121000101,[.raw 2 0x35ddfdd 10 0x1300224020206013602]⟩,⟨2,0x6259a15221b6fa62,0x110101020111,[.raw 2 0x35ddfd5 29 0x5330531012b322402210c200a1d021b02190a0e280232013719013702]⟩,⟨2,0x1ff6e2ae1265f2556,0x110010001112,[.raw 2 0x35f7f57 12 0x138020134012e012c022408]⟩,⟨2,0xfdc477f3f9f2b4a8,0x1020010101110,[.raw 2 0x1ff7757 37 0x12d0204d83902ac3503a93004d82e372b072a07281f2601fa24461f059e1d01f0110fb719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3038.length) := [(0xc2706f097161814b0,1,15),(0x18847031f192f5828,1,42),(0xd48cc2b11fb6b7d94,3,13),(0x1380a1c785986672c,3,25),(0x166239931c63a2ea94,3,45),(0x1e5afd2aa579a23400,3,48),(0x13ebfef479c9a5f740,3,51),(0x218b55b0a996c584e0,3,56),(0x20cda48cb3f290464,14,46),(0x18dcb481fd323150,14,50),(0x2ca1d1f06be553f2a,14,52),(0x2be45fed717977e46,16,52),(0x3d9bc3d0959f56bd8,16,53),(0x6a4e9eecd255160c,17,19),(0x4da1e271fb87d6ad0,17,36),(0x4213bade07f199056,17,54),(0x8f6130fa5bbcb0cb4,18,36),(0x143641a2ee56db326,18,51),(0x1d6cc0834251e9bc,20,25),(0x3603ab64103d8e5bc,20,36),(0x730ae3e9368224bf4,22,36),(0x30a3621622e60bae0,23,36),(0x36726aa61c63d2f30,23,55),(0x20206fe90c460af32,24,54),(0x1e80d3b389b0a5194,24,55),(0x43caa18cba976a638,24,57),(0x67ea46c11bc66284,25,29),(0x4ddfced934e649d4a,25,44),(0xcddcc0bec97db6280,25,46),(0x29596a5c2fd210a54,25,52),(0x67ae1a6698076a00a,25,53),(0x5bb3ff7b4cfe54e2c,25,54),(0x96ea50be793711de6,25,57),(0x30d3f165c135d9d26,27,57),(0x172d0ef0e51cb45e8,29,29),(0x41dc735bf56745d0,29,43),(0xd81235d28256fd2c,29,48),(0x2df099f2ff54459e4,29,50),(0x25c38289ce3599eb4,29,55),(0x8269b88f5efd421a4,30,46),(0x4fa8ba0b30a0ec2a,30,53),(0x3f071d7d8f65b89ea,30,57),(0xaea8aae3c823a682,31,46),(0x1f774e9960c5d9b08,31,57),(0x187bfb1930a7361a,32,43),(0x301fa254ff6af3ad8,32,46),(0x1bd2053a2189f6f90,32,54),(0x69a1f7b2ffaf926de,32,57),(0x1bb446b7e1465bb30,33,36),(0x12660850010a2523e,33,56),(0x24c4c40d3bb60c4de,35,43),(0x2c209e6355d40f2a8,36,43),(0xb1a760e207f2b0f7c,36,44),(0x9eabc1a7213af73be,36,53),(0x21ce9e82a3ac3c13,38,46),(0x18e189142c095d94,38,53),(0xb1efa60915351704,38,57),(0x552b903dee8dd23f0,39,39),(0x6dad79251f464b31,39,55),(0xb40d90faa222e47,40,46),(0xec588e7df22073,43,43),(0x1f673e8c4e30d6ea,43,44),(0x1550adc95dc7fabb0,43,46),(0x4369a1d775054d58,43,48),(0xb00520eaf1aa553f,43,54),(0x10741f8657d8aa2d9,43,55),(0xe6d143e4aa1ab65a,43,57),(0xc51105507df814c60,45,45),(0x1a4a6f050ef77a6a,45,50),(0x5743bb3e0dd994612,45,53),(0x74aa97be4019a5b12,46,48),(0x12b07d16fc533f105f,48,53),(0x536c6cb0e10c5d9f1,48,57),(0x10b56342b83a0e120e,49,49),(0x406fb5044597933dc,50,51),(0x24953c99c7aefef64,51,51),(0x5ed72cfbefa237721,51,56),(0x26def26c75d6727d5,52,54),(0x21060dabd0bf09be9,53,55),(0x6358f85861c229cd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3038

namespace W113Vega13.C08.N3041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1bf13ab17744e676db544a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13a02012f020204]⟩,⟨2,0x2c9af1b78f6ba7475570ee,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13a021939082b022a012602de240a21141f461e461b460e039015]⟩,⟨2,0x2b95e852e4a07aaac2dad4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x582649368656127194ecb6,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137021939082b022a012602de240a21141f461e461b460e039015]⟩,⟨2,0x2fe0100fb2cf5e4e30db4,0x1001010121000,[.raw 2 0x1f7777f 25 0x1370232391934012b012a6424282114200a1d0a1b140e7d15]⟩,⟨2,0x1d80a24160863fb239d910,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x2107d66655dd29a28b3832,0x1001010120010,[.raw 2 0x1f777f7 22 0x139027d3a1935062b012814213c20321f3c0e01af11]⟩,⟨2,0x15f0785dab4ec830852ed2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012f02]⟩,⟨2,0xac271d598f45f2542115e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x258d04348c880e35ced43c,0x1001020110010,[.raw 2 0x1f7f5f7 25 0x139020196357d337d307d2e062b01283c20781f0a0e02ac13]⟩,⟨2,0xb8a5ab6835003d46e042c,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013a020204]⟩,⟨2,0x968fd4b8451ece6eb38cc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xc1cd60e327c92ec85f9e0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x351ee7cc912258ecd95ca,0x110011020111,[.raw 2 0x35f5fd5 21 0x6439062b01260a211e201e1f141e320e7d11013a02]⟩,⟨2,0x9ea3151fca9d47963a1b2,0x110211000111,[.raw 2 0x35f5fd5 27 0x1939082b022a012602de240a21141f461e461b460e039015013a02]⟩,⟨2,0x15ffcfeaf3956c3f1fb102,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1df1b21b494c056ddc395a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xd7f890e87138be98e52c2,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x1764a44fe5f0addc59c344,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3041.length) := [(0xa132d5839d4a9242a2f564,3,19),(0x67ce24d52c8f0c1a9274,3,41),(0x14dc12a70cc2123f4c825c,13,35),(0x11e5c2a9029c3b4e99a62,13,43),(0x134bb37f49a367655c0d00,13,45),(0x3597bd49f21cde1a31aed0,13,55),(0x127391d5a2b5fc7dd8e68,13,58),(0x26cf14c9cbd677a5132cf0,14,14),(0x18af235ae44ab2140d55684,14,35),(0x2cd2f73d536e0aff3d11ca,14,45),(0x6be62382536b8667d242fa,14,46),(0x16296fe75f1be70186b7d6,14,54),(0x2089814bd6282b58b06cd0,16,31),(0x31b8d4891060c00543a98,16,43),(0x52ea3bb4daf24afd8d368,16,51),(0x49989812af8ec06646f61c,16,54),(0xa9ca795ec29666e65af3a,16,55),(0x2b0a4531f33c84e1c19674,17,19),(0x1f12da4dfa53b135beb3f4,17,46),(0x16a37be18bbaaef0590cac,18,18),(0x1dcd244f461db0c0190e78,18,31),(0x9d6f008a0ffe4c1a1956c,18,43),(0x440d629b2cdc70b15d0d8e,18,51),(0xd4e7e1e487f00707a229c,22,36),(0x57ee0db83072810987af8,22,43),(0x10acc8b63dc08d2d751fb70,22,45),(0x7cc9285e666cda813e8608,22,56),(0x8644a844138b18ea6201c0,23,35),(0x1adfdba78ef2267c6bc014,24,57),(0x66c8d3c44e809992b9b564,25,46),(0xe8bc3d34edc126032958b6,25,58),(0x110efa11333b8d93102b474,26,36),(0x25a45ac23c38a2a9b2a596,26,45),(0x60378ddb6f678fe0a6e7a6,26,57),(0xeb21bbf3e11bda5a4ba44e,27,48),(0x76399e4d48ed9424f0561a,27,52),(0xdff4abceea0dd60ebfb18,27,56),(0x725e08e80bffc138f243f8,28,36),(0xcd6969f3c1103858dde90,29,29),(0xc6ccbae1d02c532c7a9c0,29,32),(0x8cf2e3ad0627f3ed7aa9c,29,43),(0x112273892e49bb557367e4,29,48),(0x427486023fc2772f98ea6c,29,57),(0xd0a92db2a0de4eb12947ec,30,36),(0xc0b2878cf199c80fd75470,30,48),(0x6dd31b9cd4d4f7dbdc79a6,30,58),(0x603bd1c0761af78c7d48d8,31,35),(0x12387a0e24194653267b118,31,36),(0x2811ce517740b85cb9904e,31,48),(0x37c2ab09443895331ce0,32,42),(0x89dc661c60057a13965ec,32,48),(0x59c069f89b60b7cb10a0a8,32,56),(0xd6cd931a79a0b9c1d4e422,33,45),(0x31f386b110457830383226,33,46),(0x3379b988cf1d4030c88e8e,35,38),(0x24d23860b2d51a2c31930,35,40),(0x24041ae4137caddc305a16,35,43),(0x589acaea99050a4de08c8,38,45),(0x31a2a1fa596dbfc446f8e1,38,58),(0xb02e70ed33b3997c57d944,39,39),(0x143b7df34f79547db4587e,39,42),(0x8079bc68628c8d7c2b8e,40,43),(0xc4c5aa72973b8ff56cafc,40,45),(0x70ad97592c3f725b95199,42,52),(0x198115a0c045828246bda,42,53),(0x759c9c71bb9cbc35a062,43,43),(0x1f1971f89645f83aa2a24a,43,45),(0x6b24b7d22855f29f24c7d,43,46),(0x17eb3b3b5a83bde00df9ee,43,48),(0x236f7ef0e41627c64a9049,43,58),(0x6a2a0a14ad63783aefe978,49,57),(0xfa45b523a72bed19ef76ba,51,51),(0x96cca5662bc8c5ab1b7c84,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3041

namespace W113Vega13.C08.N3042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x33fe92a484af51e6a0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304013a02]⟩,⟨2,0x741fe9c3d7d223a60b0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x27c2d66ac8c864c3868,0x110012000111,[.raw 2 0x35f7fd5 8 0x13a020138020304]⟩,⟨2,0x1a93d8c91dd5d299cd0,0x110012001111,[.raw 2 0x35f7f55 8 0x13a020304013802]⟩,⟨2,0xb734abcf0c0a26086d0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802013a020304]⟩,⟨2,0x5250dc8837f256f0290,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1a62f06e84545a0b3a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x142fefd5678b671f578,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2bb55cc60b92a476c80,0x1000120111100,[.raw 2 0x1fdf55f 31 0x7d3a7d387d3701963301962d062b012602ac243c1f0a19781803c217012f02]⟩,⟨2,0x5446ce4771e5c499cd8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xa58f9455849600b2c58,0x121101010001,[.raw 2 0x375ddfd 25 0x19381935193319313230012b01280a210a201e1d6415012d02]⟩,⟨2,0x33bcb6c521493378030,0x110010201111,[.raw 2 0x35f7f55 10 0x13a0222020306013802]⟩,⟨2,0x25b767146587eb7e430,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xf2fc3933d6338852dd0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c3a012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x497fcd572bd9903a68,0x1001010120010,[.raw 2 0x1f777f7 25 0x139020196357d337d307d2e062b012878213c200a0e02ac13]⟩,⟨2,0x3eab40a8ab6d5680e98,0x1001010121000,[.raw 2 0x1f7777f 31 0x13702283a19392d3814331431022b012a26210a20081d0a1b0a10020e731b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3042.length) := [(0x25b4ca187bfc2c2dbbb0,1,13),(0xa7960ef569b6fab6320,1,14),(0x1a14e85c30e352728290,1,16),(0x236761e57161eede60,1,19),(0x54ca63c2754db634ca60,3,13),(0x315eb136c915496d430,3,31),(0x73dfb482b9f7e8a7808,3,43),(0x4ac86f9ae54108324528,3,58),(0x15d2a78f7793e45be668,14,52),(0x4724dd71eff1b5ac416,14,57),(0x21bf03867845747abf60,16,35),(0xc81fa47beb424b86a20,17,55),(0x204e4ef03c86e89d9b90,18,35),(0x3fb7229ae51283c38820,18,36),(0x888899a4fe9b0243c2,18,43),(0xcde61fc1a04ce343308,18,57),(0x1f24d8c3816a42d0ea,20,43),(0x2759d06e9f8f075ecfe0,20,45),(0x5f0ab11241aa265eaee,20,57),(0x4f1a41c37709675b350,22,48),(0x5d035b0bb6c9a7d24f8,22,56),(0xb7df61391863983ba10,22,58),(0x756c5d0826d8da47d08,24,48),(0x134b7e0d1c5c16f1c098,25,55),(0x3c6c2fad88cad5dccb8,26,48),(0x8b580dc1e047452050,27,29),(0x18946b1d9c03ab83ae0,29,29),(0xaf779e239db2c99ceb0,29,32),(0x1ff0dc89f5972fb69e0,29,43),(0x38f7d296d6a751a1540,29,48),(0x2088672ee2a1955737f0,29,52),(0x1a3a870a46a99f599f50,29,57),(0x112a5c2594cf867184a8,29,58),(0x21c100cf802591817b0,32,52),(0xd54a8ee7134ae16a5b0,32,53),(0x39fb36bbbe378afec48,32,55),(0x3a2218e7523e08e371b0,34,36),(0x79301c1401797126bfe,34,43),(0xffe6ee14489d7d71c8,35,40),(0x2cb75fb5134fd2603488,35,46),(0x1b4ae39e452735957408,35,49),(0x1c8ef81b3a32be9fb750,35,53),(0x1726e26e684e5f8dc350,35,56),(0x20f749aa8d62192f9350,36,36),(0x5fed573bf1991649f788,36,39),(0xace0e1f1fa41d9d620,38,55),(0x1b6ecbc048431aac7838,39,39),(0x154992b1524525c48f24,39,48),(0xf9c74393c14e294598,42,57),(0x6c1ef632b2dc0f31,43,43),(0x5669f0dc13dbdc98b71,43,45),(0x3843ea147ba0410622f,43,46),(0x5382b07a158e9d3475,43,48),(0x19819e29742d3612cd4,43,51),(0x66b3b2b528535a335ab,43,55),(0x89255e963f8694e5c10,44,44),(0x3466cba78fecc287fc10,44,55),(0x83fa3565887b8a2734c,44,56),(0x253797b7d389506e504c,45,45),(0x21582aab292843f20a24,45,49),(0x9a9cbbed0e84176ba0,45,50),(0x143ebc3a32d87aecfabc,45,52),(0xb27306e359cabc628e0,45,53),(0xcdb63bf8036168ac3e8,48,48),(0x23a32cb54945341d55cc,48,49),(0x1d68b236e6aae7a40ea1,49,57),(0x1d978109001a77fb572c,49,58),(0xb684a168a2a6b0b26e4,50,56),(0x3d2abad8adb16f206b78,51,51),(0x21f4d960e89a9d9ec368,51,54),(0x1098069a49a26f73efc0,52,52),(0x2335b539db58b43ee920,52,56),(0x114b74c787cedaf48fe8,52,57),(0x222051c767847b52ee74,53,57),(0x3726b1bd9b8c59a2bfb8,54,56),(0x2b8fe03bc0051500f6e8,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3042

namespace W113Vega13.C08.N3044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1be178fab8facbd766f4,0x110010201111,[.raw 2 0x35f7f55 29 0x283a1439373314324b2f142c032b2823081f061e0e1610105f19013802]⟩,⟨2,0x3b5656981595d8046f7e,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0xeae2cc0051a662468896,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xa6c4a36fbf22eb5ad89e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x9c1e382c94a8ec8d4f84,0x1001101210000,[.raw 2 0x1f5ddff 29 0x13802283a1439373314324b2f142c032b2823081f061e0e1610105f19]⟩,⟨2,0x2ebf96182e8dab4e907c,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x38e1eb1a6c47c00a0868,0x110010021111,[.raw 2 0x35f7f55 27 0x143a143714330a2f012b0421061f061d02180210080e1917013802]⟩,⟨2,0x89417f93b0f5e4dcf64,0x1101101210000,[.raw 2 0x175ddff 25 0x1380133012f0602ac3a092b042a281f0a1e3216281202c50f]⟩,⟨2,0x5696a313cf444229452e,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x640f53dd213136115e9a,0x20010101110,[.raw 2 0x3ff7757 29 0x13a027d397d3801c8337d3119304b2e012b05280126461d280d02ac17]⟩,⟨2,0x49feb8295cf643e54460,0x121101010001,[.raw 2 0x375ddfd 29 0x64391938323532344b30052b012a0328062601961d0a0f03a917012d02]⟩,⟨2,0x65324d046e65d08474c4,0x1101101210001,[.raw 2 0x175ddfd 24 0x1938193319300b2b0b2a0a290a136e12641104bf13013a02]⟩,⟨2,0x1f88d41c4f7f0399e73c,0x110101001112,[.raw 2 0x35ddf57 13 0x1390201041937012b012a1907]⟩,⟨2,0xa71084a9c33d645cb02a,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x6a1a448208a3a90ac1b6,0x1001010211000,[.raw 2 0x1f77d7f 25 0x137024b3a323919381933022b022a0a1e0a1d14130a0e4b15]⟩,⟨2,0x1442c6f87176694742a,0x1001010112010,[.raw 2 0x1f775f7 6 0x13602013902]⟩,⟨2,0xf6594963ddf4081c50c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3044.length) := [(0xb09f0db64b8b183b1b24,1,13),(0x24cd7bd1602f91620696,1,38),(0x2a5458b75dff92b4c6ce,1,41),(0x428ab4c6aae054aacc4c0,3,13),(0x9699920cc6d00ccee74,3,38),(0x1580f6192c67a7b4462fe,13,54),(0x4011e710881b376dbcc0,14,18),(0x19a4998e71019530af00,14,19),(0x33f9c794fe4ba8db1e0c,14,46),(0x49b862b1cc7b4d67db688,14,49),(0x8e83f1070d5cd59450a8,16,31),(0x1977ceacca1371dda79c,16,43),(0x2cc777406acd598d93ce,16,50),(0x373ef8447139f9f1d955a,16,51),(0x14ae06be6ae26a4021a82,16,58),(0x27abcac382ccc589046a,17,46),(0x3c35332eb1c4659985be,17,54),(0x3915f34b315189ed698c,17,56),(0x145bb353272a29732ad0,18,31),(0x1f1a51b88d27dbbce860,18,43),(0x1616bbda96236fc4c4c7e,18,51),(0x1cb7ce02b65ac9e9e970,19,31),(0xb542a8b5755593aeb03c,20,36),(0x564e6140cd52d238c7f1c,20,58),(0xb1074dd8c645ac3f2220,22,36),(0xc7c01a8e5ffd72aaf58,22,43),(0x1a021a418340793c2bc32,22,51),(0x182ba6dadef50f788770,24,36),(0x1c32544d5f6790b23cc0e,25,53),(0x44627999d5041ee2dda6,25,54),(0x2855386203f9489881a6,25,57),(0x29e8887a69dfc9b08a704,26,36),(0x1fd689e34866001ce8c,26,55),(0x12bdffb363ede05e87910,27,29),(0xf928fd8c5531edda9280,28,36),(0xf7dc714ddc7b0d216c42,28,55),(0x2dd815bb60521b7e71c,29,29),(0x7ce27fc371bfb0f2ed90,29,30),(0x1bc710f6dacde82ce720,29,32),(0x3b7e803902533f802716,29,43),(0x192f97dbc3255aa602b34,29,48),(0x88d89031582e0a5e6c4,29,56),(0xa07d145f5814fc843c30,29,58),(0x24bcef8777292ee3deca,30,55),(0x10cbc6cbaae441512a0d6,30,57),(0x4c18bec213b71f9ef8520,31,36),(0x2088c22e407dc804e3eda,31,48),(0xa8c29967eee4a385dd90,31,58),(0x1b740f52ba929588f6a2,32,53),(0x11a7adbd9cf0c3781974c,32,54),(0x4ba985fd7059e8c62f5c,34,43),(0x4247613611ff0571ef0e4,35,49),(0x270afae1714463e4dc9e,36,42),(0x26a922a2e7a863b32b02,38,57),(0xaf9ae9a26c6ae4e4b91,40,55),(0x15e6748f9f098cae693f,40,58),(0x18a4c7765e01e2532234,42,55),(0x282b90914d908b846df2,42,58),(0x1839b2531af8b95715c,43,43),(0x9a7be072170d09376fa9,43,45),(0x3739988e2c81817ed8e1,43,46),(0x2973a107f8c93cf69525,43,48),(0x3634379da9e634e244de,43,55),(0xb809a0ba1a8a509e978,43,57),(0x4531cf6469af560681e,43,58),(0x61b9c7bde91dbb2c54f3f,45,49),(0x265716ae9c98823bbae7,45,50),(0x29d18715806648280b83,46,50),(0xd76a4648214cb3f19bbc,46,58),(0x916a57d7a688d213df6c,48,48),(0x405c378ad0e98d8c31951,48,53),(0x1806140460f04524763e0,48,58),(0x12d9175b727975e4bb9af,53,56),(0x210e073aa17013c7cdb6f,53,58),(0x2a2802fe7df5a50770189,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3044

namespace W113Vega13.C08.N3046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2cca9,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x20d6e,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13702193b0c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,59638,0x1001010121000,[.raw 2 0x1f7777f 29 0x13702053805330531012b1e2402210a20041d041b080e0a0232012819]⟩,⟨2,51146,0x1001010112000,[.raw 2 0x1f775ff 8 0x137020139020104]⟩,⟨2,69982,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,87768,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,69149,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a022304012702]⟩,⟨2,59049,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,28669,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,30589,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1c4cc,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,37339,0x121101010001,[.raw 2 0x375ddfd 29 0x64391938323532344b30052b012a0328062601961d0a0f03a917012d02]⟩,⟨2,72781,0x10210101110,[.raw 2 0x3df7757 6 0x12702013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3046.length) := [(7891,0,0),(16293,0,1),(16127,0,2),(16949,0,3),(16099,0,4),(16495,0,5),(15880,0,6),(15150,0,7),(16975,0,8),(14299,0,9),(14628,0,10),(16711,0,11),(17335,0,12),(7999,1,1),(15216,1,2),(15980,1,3),(15970,1,4),(15767,1,5),(16239,1,6),(16078,1,7),(15478,1,8),(16077,1,9),(15735,1,10),(16196,1,11),(15325,1,12),(0xc77e6,1,32),(5297,1,33),(0x11f63d,1,56),(0x22ddb,1,57),(8508,2,2),(14724,2,3),(15304,2,4),(15408,2,5),(15341,2,6),(16173,2,7),(15182,2,8),(16428,2,9),(16507,2,10),(15046,2,11),(16556,2,12),(0x143e5c,2,46),(8250,3,3),(15456,3,4),(15878,3,5),(16859,3,6),(16535,3,7),(15009,3,8),(15797,3,9),(15257,3,10),(16766,3,11),(15634,3,12),(0x58b1a9,3,36),(23357,3,43),(0x30b53c,3,48),(0x31256e,3,51),(0x175bb5,3,56),(0x1ba636,3,59),(8359,4,4),(15538,4,5),(15893,4,6),(15499,4,7),(15566,4,8),(16624,4,9),(15903,4,10),(15982,4,11),(15068,4,12),(7931,5,5),(16193,5,6),(16375,5,7),(15454,5,8),(15906,5,9),(15553,5,10),(16170,5,11),(15708,5,12),(8169,6,6),(15790,6,7),(16147,6,8),(15209,6,9),(15254,6,10),(16561,6,11),(16039,6,12),(7917,7,7),(16699,7,8),(15031,7,9),(15834,7,10),(15823,7,11),(16239,7,12),(7335,8,8),(16824,8,9),(16011,8,10),(15810,8,11),(15012,8,12),(8037,9,9),(16691,9,10),(15110,9,11),(15384,9,12),(8703,10,10),(14647,10,11),(14961,10,12),(8464,11,11),(16368,11,12),(0xedd6c,11,57),(8857,12,12),(0x23409,12,43),(43237,14,50),(4722,16,43),(0x1ad2a,17,55),(13719,18,43),(90356,19,55),(12986,19,57),(0x1a79c,24,46),(0x344ea,25,55),(42440,25,57),(31574,29,43),(0x271f2,29,50),(24438,29,54),(0x3d5e4,29,59),(44876,33,50),(85208,33,54),(84047,34,43),(83021,34,56),(0x138978,34,59),(0x55768,35,36),(0xde9e7,35,53),(0x204ca4,36,44),(0x2740b,36,54),(0x14a18a,39,45),(0x1b0ca,43,45),(14404,43,46),(26259,43,48),(56639,43,55),(64132,43,57),(0x143f07,44,55),(0x1fa98,45,45),(0x190ce2,45,49),(0xa7da5,45,53),(0x3b80f,46,52),(0xbd682,46,59),(0x8c389,47,57),(0x5d100,48,53),(0x448b4,48,59),(0x43a42,49,56),(0x287d2,49,59),(0x8151d,50,51),(96954,50,55),(0x33fc8,50,56),(0x2d701,50,58),(0x68200,50,59),(0x49fec,51,51),(0x522e5,51,55),(0x553c7,52,56),(0x5e3f3,52,58),(0x61f50,52,59),(0x624db,53,56),(0x4057f,54,55),(0x5983e,54,59),(0x2beaf,56,56),(0x9665c,56,57),(73473,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(898,![3,0,-1,2,-1,1,1,1,0,-3,-4,3,2]),(376,![30,1,-13,19,-15,13,13,13,2,-31,-40,30,25]),(456,![13,2,14,17,17,-30,10,-28,-26,9,10,2,40]),(129,![40,-18,-9,-30,-16,-16,4,29,-40,28,0,3,-13]),(600,![12,10,-25,-9,40,-3,1,-21,5,12,-20,15,-21]),(834,![23,9,-2,26,10,-5,23,-20,-19,-13,-23,27,40]),(751,![17,-21,40,-36,-7,-10,-23,-1,-9,4,-3,-14,38]),(44477,![2,0,-2,-2,0,-1,2,0,-4,3,2,-1,-1]),(1401,![23,2,-19,-16,-2,-12,21,4,-40,28,15,-10,-9]),(0x19c4c,![1,-4,-2,-3,4,0,1,-4,3,2,-3,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t3046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3046

namespace W113Vega13.C08.N3047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x261ecd46434f213506c5f34,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1296858d6d1f0360d5e26ea,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012f02]⟩,⟨2,0x30361c5e696440abe806de6,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x736973b2ba1798dc1cb698e,0x1001010110012,[.raw 2 0x1f775f7 13 0x19361932012b01293209013902]⟩,⟨2,0x190e57b2f9900c741f1cf7e,0x1001010112000,[.raw 2 0x1f775ff 8 0x137020139020104]⟩,⟨2,0x7d5ded57a032180be7a11a,0x1001010112010,[.raw 2 0x1f775f7 6 0x13602013902]⟩,⟨2,0x576bce3311eb2712dd44e2,0x1001010211000,[.raw 2 0x1f77d7f 25 0x137024b3b19391938022b022a0a210a1e14190a0e64014b15]⟩,⟨2,0x1b178811dabdb6eccbd04f2,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1012aa7eb1301d5342d1652,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3216eb9ed28925069cb95ae,0x120100111100,[.raw 2 0x37df55f 25 0x3c3b1936022b18200e1d041a0a180a10040f0a0e5f15012e02]⟩,⟨2,0x7ca636a2bb13b78c1f106c,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x18b7c52f3626049b693f726,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a022304012702]⟩,⟨2,0x2559960322309338a4f6088,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12e023c3b1936022b18200e1d041a0a180a10040f0a0e5f15]⟩,⟨2,0x1ac121700e9c6b85676593a,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013a022304]⟩,⟨2,0x17ce51fb925b3c043c472a,0x1001101210000,[.raw 2 0x1f5ddff 33 0x138025a3b05305a2f042b01aa230221201f061e261a021602122610020e01b91b]⟩,⟨2,0x5b42fc1c5b6258d214c374,0x100100111102,[.raw 2 0x37df55f 22 0x4b3b4b3332324b2c062b012a1e1f0a1a019611012e02]⟩,⟨2,0xa57dc319c5b4feae7decf4,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xae294e661a81c2310c8cb4,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x24dd63fd7a32dcf09246bc,0x121101010001,[.raw 2 0x375ddfd 35 0x323b193a02ac3932387d34193101c8300e2b052a0b28122603ae1d3c1809fb1b012d02]⟩,⟨2,0x7a02e9c2b35e6d8520ef1c,0x110101200101,[.raw 2 0x35ddfdd 23 0x4b3b32391938032b032a0a200a1e14190a0e6413013602]⟩,⟨2,0x23c9034d2e9776fab41105c,0x110101002111,[.raw 2 0x35ddfd5 8 0x139020104013702]⟩,⟨2,0x230e512278d908f638b0c56,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013702]⟩,⟨2,0x1aef5625d4d0a896b5274fa,0x110010201101,[.raw 2 0x35f7f5d 40 0x5a33b4b3703a93301fa3206d23003a92d1b2b072803f42301c81f461e018c1a08cc190138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3047.length) := [(0xdeddf51243386d7f6d9ee4,13,43),(0x6221126b68713465e137d4c,13,54),(0x1bcf8d105235ed2bbd762c44,13,57),(0x11f112470b621076a28bf2c,14,16),(0x129f94b0ffd815fcf8f9df0,14,18),(0x28ea29fd0e852d1da07a9dc,14,49),(0xb41840f6aa857d74e0f18e0,14,58),(0x10db01a9e027fa35306f32a,14,59),(0x3e1873826d9245203ab7976,15,57),(0x431e65cf88931036c3c384,16,26),(0x8b3a3055325d9f49d2ec0e,16,45),(0x42f66bbdbf04a97a347c06e,16,51),(0xc639fd9189a2d42ea099d4,16,57),(0x7a26102145726374ec30f54,17,58),(0x4332ed56c307cb05f96456,17,59),(0xce3362ffcc2cfe0e3b9bb4,18,43),(0x58bd7b02d23842d00173002,18,51),(0x13d0190d9e9144ae7c0ef84,19,32),(0x25bc6a8f6daec1f23907a18,20,45),(0x724bb5eb317e899708ddcb0,22,36),(0x704c025ec63fa90df395330,22,45),(0x83860f427856fd2d97864ec,23,56),(0x79a1f9628dfb0b35b1c498a,24,56),(0x10a382f91d4fc83e0c3604de,24,59),(0x42007a8495a393a1621dc06,25,48),(0x4cb450dbc976d14cbd37a3e,25,55),(0x180661fe7ffab450e4ee11e,25,59),(0xb0edd708fc3193cf087ef32,26,55),(0x731a7303b6765917d1d36e4,27,48),(0x6cb6c897d6e3e4a81b6a81a,27,56),(0x3f04d0b46a0f91f123a6cdc,27,59),(0x7fa170eb3589db9f712c3c,28,36),(0x8f65d6e970c8677812d1c,29,32),(0x36ad49613453850bf7ebd4,29,33),(0xe00b2b4b0a6b05306038fa,29,56),(0x18aab8055376a3dea2c7807a,30,59),(0x4efe034adef11ff31e86370,31,36),(0x33ecaac7ecc31edeb975fae,31,48),(0x14aadb720a7c2d305ea34c66,31,57),(0x40d6bc9ec421eff41df337c,31,58),(0xe2b5686f965ca555a4fdf90,32,56),(0x5dcd28405a7eb2b743c3e78,32,58),(0x40cbc0a7ef955382f1f69c0,33,59),(0x478fa13db6e3fbf661b884,35,43),(0x19a7a3858456f4295bc5461,38,46),(0x793248270c02fa1917dbcf,38,50),(0x2caed27f3953d3788aa5272,38,54),(0x40a26f0887fc015d7f6709,38,55),(0x52edff1a1d1c6e9ff4a497,38,58),(0x50441b9e5b113a864a011b0,38,59),(0x6c2f35adf8fefad92d1877c,39,56),(0x715164c68169ddca05f21,40,43),(0xc10079e0580bad3c9c5dfb,40,55),(0x3da9c27d419ae865a72ccb,41,50),(0x103e28b288a2b301b3e6cf0,42,50),(0x167e2cb0c4d57905285928d,42,55),(0x8e062e2c32a5e98fb3f36,43,43),(0xe7d8c969912db1cda5e48e,43,45),(0x6004f4fae1efd08ed2fb6,43,46),(0x284a426725212f45e8fb26,43,52),(0x2432c19a6d9506229156b66,43,55),(0x17535fd9392bdfe73995255,43,56),(0x60c59374dafc5f3f90b6b9f,43,59),(0x42b4b58e6ca85aa41183bde,45,49),(0x17666caeefe8ae745298d2d,48,48),(0x475690620adb7fd1f76b5a7,48,58),(0xa716cb9dbb1d8640e93d58f,49,49),(0x903f282aedfe320ea2d5dd0,51,51),(0x7188a315645a60e736a652d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3047

namespace W113Vega13.C08.N3051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc8ea84c7ec858937d88,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x27be067b48aabf36215c,0x1001010210001,[.raw 2 0x1f77dfd 16 0x136013401300224080137012d012c06]⟩,⟨2,0xbb16bfc1c36b0649cea,0x1001010110002,[.raw 2 0x1f775ff 16 0x1360134013002240801390137012c06]⟩,⟨2,0x1adb3300c46680a6719a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x13981ab01cf0df14485e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1b30222692f3fa7b628a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x18b3f17e7e9b5e204fd6,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1380201330130012706]⟩,⟨2,0x1c613a7608c8f56692ee,0x1001210111000,[.raw 2 0x1f7757f 23 0xf3a0a36053305300a2c14240220061802171913013702]⟩,⟨2,0x20ba4f4efc8c529fa2be,0x1101021010001,[.raw 2 0x177ddfd 10 0x1380133013006012702]⟩,⟨2,0xf0e4ed87328f0c3cd3e,0x1001010121010,[.raw 2 0x1f77777 11 0x136021937012b01261907]⟩,⟨2,0x319cba5f2a08f70c28aa,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x2ddd7b31a155f69527c,0x2011010000011,[.raw 2 0x3d77ff5 8 0x13a020133020604]⟩,⟨2,0x3de3bff17d04d285266e,0x1021010000011,[.raw 2 0x1f77ff5 24 0x13a02012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xaef5eab652bc155aed2,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x575725544f089ccec68,0x1021010111000,[.raw 2 0x1f7757f 23 0x4b3a32361930192d012b01261e200a180a124b13013702]⟩,⟨2,0x855e8a293f1b7d3c0b8,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x14f834a5eaefb3dbd376,0x110201000111,[.raw 2 0x35fdfd5 23 0x137020f3a0a36053305300a2c14240220061802171913]⟩,⟨2,0xdbe972878b8e8d476f0,0x110101200101,[.raw 2 0x35ddfdd 34 0x413a01f5375f357834019630232c012a192702f22402b6233c20161202ac19013602]⟩,⟨2,0x2e5cbd84575e34610998,0x110101001112,[.raw 2 0x35ddf57 16 0x1390137012c06013601340130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3051.length) := [(0x114c9607e1daa0768658c,1,14),(0x3fcc8dce60e91a9c3c8,13,43),(0x50ea2c08cb68fb2fe596,13,57),(0x109dfc46fa10f4c7cb94,14,14),(0x952b5e957639d276ac0,14,50),(0x35f22f97dcf26c4eba58,14,51),(0x5d3028e42e818d286d10,14,54),(0x1ca68e286f8d36fb4530,16,31),(0x335a4ade63dd6714a802,16,50),(0x35f22f97dcf26c4eba58,16,53),(0x9a21bb8f98b1a75d5194,16,57),(0x10a01c7a20dd9115dbd8,17,25),(0x2f3dd7f072c973ec6e7e,17,54),(0x7d9f8720e22e426fbe78,17,56),(0xa492a1c304be37cefe0,18,31),(0x11d3cd13aba4f2b562908,18,36),(0xaa27a91d230b4b65aec,18,43),(0x6a4f15aff087c9589a2e,18,48),(0x4c998d211fa35c589270,18,51),(0x8f47c853d7518634db2a,18,54),(0x23855b00dd690b0dcfe0,18,56),(0x1fb40f04a6f89c9f4f0c,19,56),(0x4ef746a8844be93c84dc,20,45),(0x274dfd9059d33668f888,23,58),(0x119affc04687c36081c,24,35),(0x32c3ee9458969149c60,24,45),(0x89bbba09844a679a1534,24,58),(0x1ca1fd76d795ed0494d4,25,25),(0xdf72c6f015aba3ef7d7e,25,58),(0xaa88f1e69580ef579b64,26,58),(0x83fb5937c481ff86f96,27,48),(0x1fcd6ef68e6e5d27e3ca,27,55),(0xfdabac9715bdb5477cc0,27,58),(0x61cec0059560e8624344,28,36),(0x539a4a625959e0bb582,29,43),(0x16775fa9d2497f839fb4,29,55),(0x25dd78dbf51dcdb385ca,29,56),(0x13f18f71f9221a8ab48e,30,44),(0x3c04245c3554ee07d58,31,31),(0x4f658858942dd2541d96,31,44),(0x6556017934ad28082c0e,31,48),(0x559b087d2564e97b00fe,32,39),(0x55784df654bd44fbff4,32,43),(0x3937b6d6c4f3ddf6b28,32,55),(0xb6579d34b6973674ada6,33,55),(0x4dd8d63c69ff6688eb0,35,38),(0x1a6d019bcf52a95d2a06,35,41),(0x3f3a2b5001e6aa80c78,35,42),(0x13b9730e7eb62f37d39c,35,43),(0x40f49b195d362a077b8,36,40),(0x288f8d23edaaddd1c287,38,44),(0x58a6712d856354dc5e3,38,50),(0xbb178a8b8045adb97e7,38,55),(0x9914e3f7d60e58e6598,38,58),(0xa439761ab4c64e62c68a,39,39),(0x6fc229d7400b2b7ceee,40,48),(0x9547b39f1c5473fb31,40,53),(0x388bf587f2cf3b921b4,40,57),(0x8b0d8946c62432aaae8,40,58),(0x207c7420b3b9310a4cc,41,55),(0x1fd1060daad1446a909,42,55),(0x2c29d9fa3e6ea51c22e,43,44),(0x13977bb031b687ef02a4,43,45),(0x8ce5605e59b09dac7e1,43,46),(0x6e54888863eecadac5a,43,48),(0x4b2b769122ece868139,43,51),(0xb1044b7699bfb2f36c8,43,57),(0x3a72f3882e67534f7bf,43,58),(0x41af54cfec0a4fa98a61,48,48),(0x20cadf60101ea6986cc3,48,53),(0x11ecc12429bf5626ae4ea,51,51),(0x6d7fa7102ec0b2ba5fe5,53,53),(0x8f92f278bb817b0dc69f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3051

namespace W113Vega13.C08.N3053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c35e7282f9e848db07e,0x1001010111002,[.raw 2 0x1f7757f 29 0x643b643632353233019630322d062b01281e1a2817141002c517013702]⟩,⟨2,0x14779f25c16d490f7e72,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e3a0539193819331930322d012b6e2402192218020f7317012f02]⟩,⟨2,0xcc6f81c719400ab4c8a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xbab85806d76a598f9e8,0x1001010210001,[.raw 2 0x1f77dfd 16 0x136013401300224080137012d012c06]⟩,⟨2,0xa4217256bc1fb7ee1ec,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1424f144a7703cf01da8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xba99a78eb54cdecd9f6,0x100102111100,[.raw 2 0x37df55f 6 0x13a02012e02]⟩,⟨2,0x15236b41b9bc915fa532,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1380201330130012706]⟩,⟨2,0x142d42ee7a4f6e82409a,0x1101021010001,[.raw 2 0x177ddfd 10 0x1380133013006012702]⟩,⟨2,0x10780d3386b066c939ee,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12e02013a02]⟩,⟨2,0x520788f581c4a2c2b34,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0xfab2b7d7ef621225fdc,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x323344161c904436cf4,0x1020010101110,[.raw 2 0x1ff7757 28 0x12d0201af3b01fa377d3501af300a2b03281126642401dc1d05a313]⟩,⟨2,0x23ca56e6cdd437bc104,0x1001000111002,[.raw 2 0x1f7f57f 27 0x13b0219381937062b012a01fa240a1f3c1e3c1b0a0f320e02c515]⟩,⟨2,0x49f16e3483e54ae1324,0x110101001112,[.raw 2 0x35ddf57 14 0x137020304013601340130022408]⟩,⟨2,0x4be03107975b73edd2a,0x121101010001,[.raw 2 0x375ddfd 28 0x1af3b01fa377d3501af300a2b03281126642401dc1d05a313012d02]⟩,⟨2,0x1fef117708d068acf60,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3053.length) := [(0x1c5f32e75227c91aea04,14,55),(0x42992f024b406bd999ba,14,56),(0x201709f8a97c5015f482,14,57),(0x29c29fff98125d9ef83e,15,59),(0x35d6c351809738000c8,16,43),(0x22fd3a12e9a73bc40c6e,16,48),(0x27d61a205db48cdb1f56,16,50),(0x133f67367e575c3b0a5c,16,51),(0x32ef750022937567e4fa,16,57),(0x8a3f673d5ffd3a38d4,17,25),(0x17ed3481c89d3dc64356,17,55),(0x61f91d60d90f0d192bd8,17,56),(0xccbae831ad66814416a,17,58),(0xbf1d8895cf7967aaffe,18,48),(0x2ca0cb5b35b5b97b3b1a,18,54),(0x1cfffa5973f5564daa0,19,51),(0x16431ee8c270d82578aa,19,56),(0x1d9d045b071726aed94,20,25),(0x22924ba7606d0f69e644,20,36),(0x36251383b3f498d15ece,20,39),(0xe0d4d60d283728f3dba,23,54),(0x10f55850acb1e8339770,24,29),(0x2b8c98b6b5299d9b890c,24,36),(0xf0c37afb338d20624d8,24,39),(0x1afb6c41287d920a3b5a,24,46),(0x283a27e91c8df4ab95b6,24,55),(0x17e640eaf45e0968e8fc,25,29),(0x53223f049987d63e4ee,25,46),(0x638c1145e1fa282ecfc,25,52),(0xf1e646fb40d55e46de,25,54),(0x2241f731c9e196ddb1ba,25,59),(0x20cdd45f40e56f96a8ea,26,46),(0x63e258b2d15ee1fb5cda,26,59),(0x7ffbe4689773bf43feac,28,36),(0x22b48e6e3ef06abe49a,29,43),(0x2f90d2dac6dfa810dbe8,29,48),(0x5c599773f7d4ece694aa,29,55),(0x117c88e8516892dd8466,29,56),(0xfbc0d8a3c405bdd4150,29,58),(0x457dcb60c1883eb7db4,30,36),(0x32c6a20c2d0aff2844c8,31,48),(0x250a7950f66f1d64cfd6,31,51),(0x2b58372e35e4c71617ee,31,57),(0x497d071d05a3f7637e4,32,32),(0x2374a57c2131ac917ce8,32,44),(0x1ba86758c2cf47c17c,36,41),(0x3247954b735073e4b28,36,42),(0x154e141b4d81027aaf8a,36,43),(0x186634654761f3867c3,38,44),(0xa83743f4e08595fd7c9,38,55),(0x10fca8241f2d64a436df,38,59),(0x87c52ae24f7651384ffc,39,53),(0x923d58e667a51cb81cd,40,54),(0x399757d39d83e52fb95,42,50),(0x1984faf754213c5b9db,42,53),(0x11780bdf20a2d447727,42,54),(0x27abc24abf877d4ebd5,43,44),(0x1085d2d278ab006c59b2,43,46),(0x3716488df5a38df41d3,43,48),(0x54c13d8aa56e05113dc,43,55),(0x1051298fa0991b560101,43,59),(0x2ace399f998c2cfe6270,45,45),(0x3880bd321240b120632,46,50),(0x593324f1ca110dad80d2,46,54),(0x3425aade1dada1960033,46,58),(0x13cbc311823643bf0766,47,48),(0x9da69c6513b731c0caff,48,48),(0x89ca7bedd384ef782287,48,53),(0xfe0253bc235734d5a1f,48,54),(0x28944317c16eac37877a,50,53),(0xcb1ee0d49ddd791e3ab8,51,51),(0x15f1dd57eab101c69362,51,59),(0x3dfe221bbbea3bfc3ff9,53,53),(0x27b957d8a1e6a2947faa,57,57),(0xbc32ec610bb992bda89b,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3053

namespace W113Vega13.C08.N3054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4e51979,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x4a1e8f0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0xc77fcda,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x228e90,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013b0134012c06]⟩,⟨2,0xad191e6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x954fd4c,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1380201330130012706]⟩,⟨2,0x9e5caf,0x1020010101110,[.raw 2 0x1ff7757 30 0x12d021939323519344b30022b0128012632241420461d0a11320c01af19]⟩,⟨2,0x60d00a,0x1101021010001,[.raw 2 0x177ddfd 10 0x1380133013006012702]⟩,⟨2,0xc8569c,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x13601340130022408013b020304]⟩,⟨2,0x3240ca3,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e3a0539193819331930322d012b6e2402192218020f7317012f02]⟩,⟨2,0x26b3d17,0x110101001112,[.raw 2 0x35ddf57 14 0x137020304013601340130022408]⟩,⟨2,0x53dabd1,0x121101010001,[.raw 2 0x375ddfd 30 0x1939323519344b30022b0128012632241420461d0a11320c01af19012d02]⟩,⟨2,0x28bb6bf,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2327d5c,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b364b354b304b2d062b01280a1a1e1201af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3054.length) := [(0xace7a,0,0),(0x15a0cb,0,1),(0x15a170,0,2),(0x15a45f,0,3),(0x1598a6,0,4),(0x159cd4,0,5),(0x159aee,0,6),(0x15a305,0,7),(0x159ef2,0,8),(0x159caa,0,9),(0x15a302,0,10),(0x159e37,0,11),(0x159f5e,0,12),(0xad080,1,1),(0x15a2af,1,2),(0x159e50,1,3),(0x159b63,1,4),(0x159c71,1,5),(0x15a01b,1,6),(0x159e14,1,7),(0x1598ee,1,8),(0x159e36,1,9),(0x159fd5,1,10),(0x159d48,1,11),(0x15a46b,1,12),(0x359944d5,1,36),(0x1d38b80,1,45),(0x69e7d85d,1,48),(0x58a37954,1,51),(0xad31a,2,2),(0x159ebb,2,3),(0x159881,2,4),(0x159d6b,2,5),(0x159b9e,2,6),(0x159f55,2,7),(0x15969e,2,8),(0x159b59,2,9),(0x15a2e4,2,10),(0x159c1b,2,11),(0x15a4cb,2,12),(0xacfe7,3,3),(0x159f3a,3,4),(0x1599cc,3,5),(0x159389,3,6),(0x15a506,3,7),(0x159dad,3,8),(0x159d7a,3,9),(0x15a26d,3,10),(0x159afc,3,11),(0x159672,3,12),(0xad062,4,4),(0x15a2a9,4,5),(0x15a000,4,6),(0x159e8e,4,7),(0x15a6c8,4,8),(0x159f8e,4,9),(0x159c38,4,10),(0x15a1bd,4,11),(0x159a05,4,12),(0xad05d,5,5),(0x15a0ec,5,6),(0x159bf0,5,7),(0x15a172,5,8),(0x15a069,5,9),(0x1599d6,5,10),(0x159e71,5,11),(0x159dfa,5,12),(0xacf57,6,6),(0x159fc1,6,7),(0x15a268,6,8),(0x15a4da,6,9),(0x159f8c,6,10),(0x159ae3,6,11),(0x1595f8,6,12),(0x3dac7f32,6,54),(0xace49,7,7),(0x1599b1,7,8),(0x159ab2,7,9),(0x159e59,7,10),(0x15a05c,7,11),(0x15a3f0,7,12),(0xad166,8,8),(0x159df6,8,9),(0x159844,8,10),(0x15a26f,8,11),(0x159c04,8,12),(0xad081,9,9),(0x159d5a,9,10),(0x15a089,9,11),(0x159f21,9,12),(0xacfc3,10,10),(0x159dc5,10,11),(0x15a4ca,10,12),(0xacee7,11,11),(0x159707,11,12),(0xacd26,12,12),(0xc58daf7,12,43),(0x678f6bd8,12,44),(0x805b371f,12,50),(0x11619f51,17,54),(0x995e85,18,43),(0x164213f6,18,54),(0x237b028,24,55),(0xaae02da,25,29),(0x10711d60,25,54),(0x1dd88b9,29,31),(0x146436ed,29,39),(0x1268c4f,29,43),(0x5076a0,29,55),(0xee6143,29,56),(0x2055d048,29,57),(0x19664079,29,59),(0x1523d98a,31,46),(0xcc761f,32,54),(0x2a99ab3b,34,57),(0x48847960,35,36),(0x20e2294e,35,54),(0x24394a22,36,36),(0x7fc7606c,36,44),(0x3eadde72,36,45),(0x658e4748,36,50),(0x6d4c5161,36,51),(0x1e7993c6,36,54),(0x68e1ea17,36,58),(0x18719c63,39,46),(0x866d0,40,43),(0x1a2d9e,43,43),(0x21592a6,43,44),(0x21e86b6,43,45),(0x4dcadd7,43,46),(0xcb8029,43,48),(0xb4e0e,43,54),(0x1df897f7,44,46),(0xd3bad3c,44,48),(0x3a76ce0a,45,50),(0x408014cc,45,53),(0x93b195d6,45,57),(0x3f7d2e,46,48),(0x582c451,46,53),(0x2ab787b6,46,56),(0x38f5bfa3,46,58),(0x7879940,46,59),(0x257865e2,48,50),(0x1a02c64f,48,55),(0x1577f673,49,57),(0xb2c1151,50,51),(0x54ed738,50,59),(0xb21d4c8,51,57),(0x11576b6a,52,54),(0x13ab4abd,52,57),(0x4a40392,53,54),(0xed1a84d,53,59),(0x5045c7a,54,58),(0x65ad87f,55,57),(0x51f5f75,55,59),(0x51e04660,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4ae5bd,![0,0,0,1,0,-1,1,0,-1,-1,-2,4,3]),(0xaac8e,![4,-1,-1,8,2,-8,7,-1,-10,-12,-20,40,30]),(0x4636cd0,![1,-4,-3,4,0,0,-2,3,2,-3,0,1,-2]),(0x53532,![40,-19,-19,-20,11,-20,-5,11,-32,27,-3,0,-8]),(0x10ea93,![6,-9,14,19,8,-24,29,-10,0,6,-31,10,40]),(0x7d040,![1,5,-15,7,-19,-32,6,27,5,40,5,12,-15]),(0x2330c,![35,-25,-29,37,40,-21,-30,7,14,-25,-15,10,-26]),(0x35bf3,![39,30,40,33,-36,-37,-34,30,-37,-37,38,-31,31]),(0x23c31,![9,-12,-12,33,6,9,33,-31,-21,-21,-12,27,40]),(0x8148a,![15,-17,-40,39,-7,-26,12,16,-22,36,27,13,-36]),(0xd2a90,![5,20,-5,-35,1,-12,40,-8,-18,29,1,-17,13]),(0x1dceb,![19,15,37,13,-29,-18,-21,12,-40,-5,21,-7,22])]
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
theorem conclusion : AffineWireTree.Solves t3054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3054

namespace W113Vega13.C08.N3056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f3dab21adf3bd4239581c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13a0201330130012706]⟩,⟨2,0x392951c474db861ad7e65a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x8b8028ffbb4aa68a16100,0x1101001010012,[.raw 2 0x177ddf7 14 0x13a02013401300127022402030a]⟩,⟨2,0x24f382c79c6deffce18e2c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x46a695b47eaa20c77ec6e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0xe68109b1682a33892dede,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x12f2c9dde17789bed4b0fe,0x1101001210001,[.raw 2 0x177ddfd 27 0x143a0a390f34143314300f2e142428230220021906123217012702]⟩,⟨2,0x654790c9b5a06394d4288,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x76d881e74b53f760b69ea,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013902]⟩,⟨2,0xa2baf0ba9012b750f150a,0x110201010011,[.raw 2 0x35fddf5 25 0x283a0f300a2e1e2d022b6e240a200a1e201d04106915013502]⟩,⟨2,0x1bdc6ce3592ef5ab7e72de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x104d9e4159067d5770113a,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b364b354b304b2d062b01280a1a1e1201af11013702]⟩,⟨2,0x3897a86bc79802e133c34,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x168b5473ec1d79dc855ec0,0x110101001112,[.raw 2 0x35ddf57 14 0x137020304013601340130022408]⟩,⟨2,0xf78c28fd29f05dab824ec,0x1001010210001,[.raw 2 0x1f77dfd 16 0x136013401300224080137012d012c06]⟩,⟨2,0x4a3f4b6cc18cc1c0b6316,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9c10bfb331b12d74da846,0x1001010111020,[.raw 2 0x1f7757f 6 0x13602013702]⟩,⟨2,0xebec3165f78c8d6dab268,0x110101000121,[.raw 2 0x35ddfdd 6 0x13702013602]⟩,⟨2,0xb0203c63bdbf1d4f02954,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3056.length) := [(0x4f5319beb61f7ba76ea8c0,3,31),(0xda0183711905ca163bd24,3,38),(0x8c11f60276ef01f85f3ec,3,40),(0x15f81f7b09871d2c3a96a98,6,29),(0x51f81d02e5fef5a374b552,14,58),(0x51f4ef5dd4d39c05706ba,15,45),(0x22c63f2ebb9ddb9cea739c,16,31),(0x2c70b33a67fcce2a6e2d68,16,36),(0x2a79e88666bd1180c3aa0,16,43),(0x6cca769a53e591472ac1f0,16,45),(0x3dfbc81df7071935506f74,16,55),(0x57907c9e85cf95aa125a0,18,25),(0x2dc5358c0c3d925a042a14,18,36),(0x8ee4cab6e7da56a7a72,18,43),(0x956abd78564d43b86cac5c,18,54),(0x7b4867711fc459ede0714,19,58),(0x36ef988080aebac99d034e,20,52),(0x899e253af4bd4184978a6,21,58),(0x1d576d9178e8c76c3026f0,22,32),(0x5259f5a14bd256ac1b7e0c,22,36),(0x34a6d42de70812a8d9198,22,43),(0x37ec72d39c4039cbe7b0fc,22,45),(0xad38ef8bbde0fa488a588e,22,46),(0x372e16eab5465fabd7cb9e,22,56),(0x3426978802b6d918a31b62,23,44),(0x47943cbdd9f19d7654726,23,48),(0xa5792093e5646dc6160700,24,46),(0x280e3765d13caf4a250bcc,24,52),(0x5cf342e128dd82ee7e6e68,24,55),(0x145e0ac0ccc4bce839d4b4,25,35),(0x2265f00bcb76f573d97eaa,25,44),(0x4919a4637bad4f66278ae6,25,48),(0x1255aac3bb97d46387a65c,25,57),(0x2ee4f713426b6ae6ebbb40,25,58),(0x5ec9125fc209b3a02f738,26,36),(0x6c465c80057fd08aec748e,26,45),(0x1410ebac84fc9f245c1c8,26,58),(0x5bb3851c89c502aa10548,29,31),(0x3cddd39d99e7e3771fa78,29,43),(0x50abc05f8c8ed442c14e06,29,46),(0x3b44e304254565355c965a,29,48),(0x2427c9f83a5d86aa8268ac,29,53),(0x5e6a9707d36c51ea75ba28,29,55),(0xf304a0ad2ce1dd37faf6e,29,56),(0xd10fd8f055745db2da58ca,30,48),(0x712b9004cfe59b63473fc,31,31),(0x3e1e19129d010cdb47ddcc,31,48),(0x31fa8c79f7ff94b37be0e,32,45),(0xf3e8283303adcec1e18c4,32,52),(0x86feb5b506b87ee4b828c,33,33),(0x691b2c3764b07ec9ab546,33,49),(0x1cc8f378199001ae4e05fc,33,55),(0x10555eec906005d09da8c4,33,58),(0x894b163df8231f7a4d2c8,35,41),(0x11c732b6e47c92685ec284,36,42),(0x230efbab226e63597730a,38,53),(0x12fdf8e4f12fdaa3c0a82,40,43),(0x2b9f08f7ab3e4096d4865,40,53),(0x1ee63099a74144f2a83dd,42,45),(0x17897bf0da1f6a1c1c9e3,42,58),(0x5237b5401a8827a09a79,43,43),(0xbcdd1223240ead2e60670,43,45),(0x102465679cac1729022170,43,46),(0x1bd4053a9164f110d612cc,43,48),(0x20e9f1bc6930fa722b8d05,43,51),(0xa4558048937cc0ea5356,43,52),(0x4ad2eb1f61a645ea78e0a,43,55),(0x19826fb0433aef3a166c24,43,58),(0x94edebca7c19e5fc4de926,46,49),(0x2b1dbc4bed6694533c10f9,48,48),(0xae41d6012f8cc08c952385,49,49),(0x86520e1298da376820cb03,51,51),(0x484ac58833c9a560f423ae,52,56)]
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
theorem conclusion : AffineWireTree.Solves t3056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3056

namespace W113Vega13.C08.N3058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,96218,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020139020c04]⟩,⟨2,17050,0x110020001111,[.raw 2 0x35fff55 28 0x13b026439193819304b2e322d012b01260196240a191e180a117d17]⟩,⟨2,39162,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,42439,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12e02053b0a3a053605340f330530052d0420061d1413]⟩,⟨2,96675,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x235f9,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,23253,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1a64e,0x110010001112,[.raw 2 0x35f7f57 12 0x13b020134012e012c022408]⟩,⟨2,58478,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020138020b04]⟩,⟨2,0x1c46a,0x121101010001,[.raw 2 0x375ddfd 32 0x193701af35193101af30082b02280126462001a01d0a1102ac0c03a917012d02]⟩,⟨2,5870,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0138013306012f02]⟩,⟨2,94697,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013a02]⟩,⟨2,30648,0x1020010101110,[.raw 2 0x1ff7757 32 0x12d02193701af35193101af30082b02280126462001a01d0a1102ac0c03a917]⟩,⟨2,0x1eee6,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b364b354b304b2d062b01280a1a1e1201af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3058.length) := [(6993,0,0),(14486,0,1),(14770,0,2),(14583,0,3),(13778,0,4),(14447,0,5),(14883,0,6),(14712,0,7),(14513,0,8),(14946,0,9),(14512,0,10),(14622,0,11),(14952,0,12),(7240,1,1),(14182,1,2),(14353,1,3),(14556,1,4),(14929,1,5),(14289,1,6),(14396,1,7),(14699,1,8),(14174,1,9),(14560,1,10),(14460,1,11),(14184,1,12),(0x1845f4,1,36),(0x21b24c,1,45),(0xfcf02,1,57),(7168,2,2),(14089,2,3),(14328,2,4),(14675,2,5),(14487,2,6),(14548,2,7),(14457,2,8),(14530,2,9),(14408,2,10),(14122,2,11),(14630,2,12),(7143,3,3),(14643,3,4),(14850,3,5),(14384,3,6),(14381,3,7),(14577,3,8),(14364,3,9),(14489,3,10),(14333,3,11),(14197,3,12),(0x31a38f,3,36),(0x2c00e1,3,45),(0x69c825,3,48),(0x1cbb02,3,51),(0x2e8582,3,56),(0x297eae,3,57),(6913,4,4),(15137,4,5),(14561,4,6),(14582,4,7),(14865,4,8),(14446,4,9),(14652,4,10),(14662,4,11),(14432,4,12),(7002,5,5),(14248,5,6),(14313,5,7),(14402,5,8),(14251,5,9),(14405,5,10),(14965,5,11),(14227,5,12),(7261,6,6),(14491,6,7),(14280,6,8),(14573,6,9),(14509,6,10),(14099,6,11),(14581,6,12),(7240,7,7),(14339,7,8),(14598,7,9),(14420,7,10),(14384,7,11),(14594,7,12),(7259,8,8),(14247,8,9),(14395,8,10),(14745,8,11),(14243,8,12),(7323,9,9),(14498,9,10),(13950,9,11),(14764,9,12),(7316,10,10),(14452,10,11),(14258,10,12),(7225,11,11),(14128,11,12),(7450,12,12),(0x1e2f4,12,43),(0x2c4671,12,54),(0xaccd7,13,55),(0xb7bdc,17,54),(16686,18,43),(0x2aff0,18,54),(11505,19,57),(33481,24,59),(30121,29,43),(86763,29,50),(0x396e5,29,55),(0x8ce8b,29,56),(0x31fcc,29,58),(0x18734,29,59),(79862,32,59),(71666,34,36),(23316,34,43),(44772,34,57),(75400,34,58),(0xafa4c,35,56),(0x309bf,36,36),(34474,36,43),(0x18e985,36,44),(0x12cfd9,36,50),(32891,36,53),(0x2043a7,36,54),(34051,38,55),(75,43,43),(81436,43,45),(83497,43,48),(27036,43,51),(0x1e618,43,54),(44649,43,57),(8637,43,58),(0x1a3ca3,44,54),(0x2b5d9,45,45),(0x1aa58a,45,46),(0x97b38,45,49),(0xddb9a,45,50),(0xd739a,45,53),(0x12f4ad,45,54),(0x142211,45,59),(0xd1021,46,49),(74351,46,54),(0x1fb30c,46,56),(0x26aaed,46,57),(0xef276,46,58),(82976,48,50),(0x69915,48,52),(0x14a415,48,54),(0x4fff8,48,59),(0x613b2,50,57),(0x56ae4,51,51),(0xea7ad,51,55),(0x12453e,52,56),(0x70881,53,54),(0x646a0,54,54),(0x18ab7,54,57),(0x2d2c5,55,56),(0x1366f6,56,59),(0x50039,58,58),(0x378c6,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56404,![0,1,3,-3,0,-1,-4,2,2,3,-1,-2,-4]),(989,![7,-21,-25,-22,-20,40,-2,3,12,-6,4,-24,-4]),(445,![8,4,19,-20,-7,11,-19,6,9,-23,-40,24,32]),(194,![23,-25,18,-13,-21,-26,22,14,-22,35,-6,-31,40]),(0x19680,![1,0,2,3,-1,-1,-3,2,1,-4,2,-3,1]),(1125,![13,0,15,31,-11,-11,-26,20,5,-40,23,-30,9])]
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
theorem conclusion : AffineWireTree.Solves t3058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3058

namespace W113Vega13.C08.N3060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,97332,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,11545,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,11750,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,35672,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013902]⟩,⟨2,56470,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x428ef,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,9374,0x1101021010011,[.raw 2 0x177ddf5 10 0x1380133012f06013a02]⟩,⟨2,0x1eb61,0x1101001210011,[.raw 2 0x177ddf5 12 0x13c0134012c020108013a02]⟩,⟨2,0x2252a,0x121101010001,[.raw 2 0x375ddfd 25 0x193b1935193319313230012b01280a210a201e1d6415012d02]⟩,⟨2,99077,0x1001010110002,[.raw 2 0x1f775ff 33 0x53c233b19360f350534053314322d30052d032b0a2302180c10411b0137020304]⟩,⟨2,0x22203,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b364b354b304b2d062b01280a1a1e1201af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3060.length) := [(6539,0,0),(13433,0,1),(13230,0,2),(12596,0,3),(12920,0,4),(12760,0,5),(12721,0,6),(13139,0,7),(13085,0,8),(13352,0,9),(13192,0,10),(12673,0,11),(12895,0,12),(6916,1,1),(14713,1,2),(11781,1,3),(13319,1,4),(11849,1,5),(12904,1,6),(12498,1,7),(13090,1,8),(14235,1,9),(12425,1,10),(12424,1,11),(13926,1,12),(0x1171c8,1,48),(0x18b184,1,60),(7431,2,2),(11950,2,3),(13429,2,4),(11586,2,5),(12879,2,6),(12541,2,7),(12936,2,8),(14003,2,9),(12318,2,10),(13243,2,11),(13934,2,12),(0x929fd,2,46),(7216,3,3),(12971,3,4),(13848,3,5),(12863,3,6),(13351,3,7),(12782,3,8),(12035,3,9),(13694,3,10),(13333,3,11),(12146,3,12),(0x245026,3,36),(0x21ca9,3,43),(0x27063,3,48),(0x11e2a7,3,51),(0x49fd0e,3,54),(0x2b4268,3,56),(58241,3,60),(6468,4,4),(12777,4,5),(12673,4,6),(13110,4,7),(12913,4,8),(13226,4,9),(13252,4,10),(12891,4,11),(12942,4,12),(7106,5,5),(12545,5,6),(13405,5,7),(12990,5,8),(11789,5,9),(13858,5,10),(12931,5,11),(11936,5,12),(6494,6,6),(13418,6,7),(13444,6,8),(14011,6,9),(13483,6,10),(12522,6,11),(12280,6,12),(6436,7,7),(12901,7,8),(12590,7,9),(12703,7,10),(13192,7,11),(13247,7,12),(6553,8,8),(13165,8,9),(12579,8,10),(13116,8,11),(13401,8,12),(7164,9,9),(11758,9,10),(13285,9,11),(14230,9,12),(6290,10,10),(13673,10,11),(13451,10,12),(6272,11,11),(12402,11,12),(6249,12,12),(0x39a21,12,43),(0x2874a,18,54),(57263,18,56),(4600,20,43),(1519,22,43),(0x1e7f4,24,53),(35151,25,59),(38219,29,31),(92299,29,35),(30047,29,43),(0x1e789,29,50),(0x3a3ca,29,55),(0xa27c5,29,56),(0x33cfc,31,46),(0x3680f,31,49),(11118,31,59),(0x874a7,31,60),(91456,32,46),(0x1bfb8,34,43),(0x4a1e6,35,46),(0xef1c0,35,54),(0xc79f4,35,60),(0xe6524,36,45),(0xf82a3,36,51),(0xc761a,36,59),(69461,43,45),(0x19b7c,43,48),(6687,43,51),(15358,43,52),(62698,43,54),(16335,43,59),(0x1f8fc2,44,54),(0x14829f,44,60),(0x1058ce,45,45),(0x39727f,45,49),(0xd02b0,45,53),(0xee6d1,46,48),(35537,46,58),(36398,47,48),(0x51c6c,48,49),(0xe8559,48,50),(0xad45e,48,53),(0x525d2,48,55),(85434,48,56),(0x1b04f4,49,55),(0xb5795,49,56),(0x141ee3,50,51),(0x1aa62b,50,54),(0x146c6f,50,59),(0xab4e7,50,60),(0xfebc0,51,55),(0x342ba,51,56),(0xa00ad,51,60),(0x1169c1,52,56),(0x13f753,53,54),(26972,53,58),(0x3c2c4,53,59),(0x11df6d,54,55),(0x15a028,54,59),(0x1a200c,54,60),(0x11a20d,55,56),(0x6231c,56,60),(0x19a69,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39255,![1,0,-2,0,-1,1,2,1,1,-4,-3,3,3]),(268,![2,25,40,0,13,-32,15,-13,-9,22,-23,19,29]),(509,![3,11,27,-1,14,12,-40,-12,-18,-40,12,5,4]),(534,![6,-40,15,11,3,9,5,-12,-6,1,-6,-21,20]),(915,![10,10,4,9,13,2,32,-18,-15,-17,-37,34,40]),(1047,![9,33,26,-40,0,-24,-3,-5,9,28,-12,-13,14]),(7759,![3,2,-1,-1,-1,-2,-1,2,-4,0,1,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t3060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3060

namespace W113Vega13.C08.N3062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x28d1c7fc77ab3b9eaf567d84,0x1121001010011,[.raw 2 0x177ddf5 32 0x413d323b0a344b333730192e732d022b0a230420361d160e060d01911b013a02]⟩,⟨2,0x19fd7d0b39e120cc53f2f6d4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1d4eefe5faae6e556159f17c,0x1001021010011,[.raw 2 0x1f7ddf5 38 0x1380207843c06b93a193506d2330dd630242b012a0a1f02f21e0a1c0a1605bc101e0f14f31b]⟩,⟨2,0x568a080a4e5330585814170,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xeb3bf74231932018ca2fc82,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x274154a1a91aeb0e7382f7be,0x1100100111200,[.raw 2 0x17df57f 14 0x13302013c013801370130012d0a]⟩,⟨2,0x236ecac95b02dabe0df500c6,0x1001010111200,[.raw 2 0x1f7757f 14 0x13c013801330130012d0a013702]⟩,⟨2,0x1bafa13976937bcd93874d8a,0x1001010110002,[.raw 2 0x1f775ff 29 0x233b19360f3505340a33143232300a2d032b02190c1041170137020304]⟩,⟨2,0x50fb745454c46300f3e8226,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0133012e06012f02]⟩,⟨2,0x79075cf3a79427c28768564,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013902]⟩,⟨2,0x723dcdf0cc9f8088a36824a,0x20110101100,[.raw 2 0x3fd775f 32 0x13a02413d323b0a344b333730192e732d022b0a230420361d160e060d01911b]⟩,⟨2,0x118d1d03eaa8df378b109aa6,0x120100111100,[.raw 2 0x37df55f 27 0x2d3c05362d3305312d30232d022b1820121d021616106417012e02]⟩,⟨2,0x32e3895c79d6bbdd0aa6663a,0x1101001210001,[.raw 2 0x177ddfd 19 0x193d193b19331930012b012a3223320f012702]⟩,⟨2,0x636d7cf5ad7cd8882abc068,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x3eec00879e6e9e16097cd58,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12e02013c0133012f06]⟩,⟨2,0x680838b7ea8e9e86ea78782,0x110101000112,[.raw 2 0x35ddfd7 22 0x137024b364b354b304b2d062b01280a1a1e1201af11]⟩,⟨2,0x80e4d6ca901089508e83d46,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x102d9b1c78ced5691b016120,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013902]⟩,⟨2,0xa86cf887a03c448fdcb6968,0x1101001011012,[.raw 2 0x177dd77 11 0x13d02193a012b012a1907]⟩,⟨2,0x9b3378c71abe810f404cb5e,0x1001101210000,[.raw 2 0x1f5ddff 33 0x13b021e3d413c0f370f322d30232f192d042b01aa231422201f0216301001821b]⟩,⟨2,0x1aefd5dafc6560def115b348,0x121101010001,[.raw 2 0x375ddfd 31 0x4b3c7d3b193a32377d33643101e130032b0628022632216e1d03c219012d02]⟩,⟨2,0x5cb64e705f774917930b0b2,0x101201011001,[.raw 2 0x377dd7d 18 0x13d013c013002240801390131012d022408]⟩,⟨2,0x70a54044332a7ed9a53a48,0x1020010101110,[.raw 2 0x1ff7757 31 0x12d024b3c7d3b193a32377d33643101e130032b0628022632216e1d03c219]⟩,⟨2,0x1e35f70eb499b1dbf5157d38,0x110010201111,[.raw 2 0x35f7f55 33 0x1e3d413c0f370f322d30232f192d042b01aa231422201f0216301001821b013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3062.length) := [(0x89f6843f63ea8cb87c30ce2,13,43),(0x15765a8606993542bfc7dede,13,46),(0xb2c19c30ad1e82e09b1305b8,13,61),(0x1580cf5253a7424018196de,14,43),(0x1ef7d44f1b914f4775f4edc,14,45),(0x4b84eb901e15e0a76a4f2ac8,14,61),(0x191c3f2eec5df37f2139c250,15,45),(0x2982b4af0598c3ecae7e293c,15,61),(0x5e3be5eafc69444244e501b4,16,16),(0x23af5af09cf023e1862da1a4,16,31),(0x1610a08a096788446c24b7a6,16,43),(0x59bedf8003bb408d88dabe1a,17,61),(0x494c7e984e4e51dfd04614,18,30),(0xa15be81500d996647cad164,18,31),(0x3d3ad0fea9c836356bb29e0,18,43),(0x69de9505c2160054b59113cc,18,54),(0x4209fe59a99f0fee5cbd9aba,18,56),(0x92767f9837f87f1c93334de,19,61),(0xb9d65f9511008589c920cb72,20,45),(0x12f775324bfedb1540e1046a,20,46),(0x2217518c776fee7b752729d6,20,54),(0x27ea9afc572d88da9a1c431a,22,45),(0x2638263aea79806ceabff40a,22,49),(0x7d224b8046ecc6a364f442ce,22,56),(0x845678db30fd10afa068e12,23,48),(0x19b16e99f4b8ebccbfcac756,23,61),(0xa98461d167e63d69f0c78430,24,59),(0x4e9450306ea4a15fd7a8724,25,50),(0x87105e4483e2f127e1d5c2c6,25,59),(0x127eef8db36faab82014fed8,27,46),(0x2dcc6752207dc6a81f890a3c,29,31),(0x3e98834bd16ada89649ef02,29,43),(0xacc44e57dfa29f285b8c3ae,29,46),(0x4e9450306ea4a15fd7a8724,29,56),(0x5d24c30baf413c2a9ab12898,29,59),(0x54de8475d824fe5fb66cff22,30,48),(0x586d31ef98b05615b7c5d20,31,31),(0x5039272683065b4bbfdd6bd6,31,48),(0x1ee6a16ceb98503ad32ca10,32,43),(0x16554c0f489364d7c33ec068,33,61),(0x59d99b7b49f6b4b64ddecea,35,42),(0x9d7a43159a725e21709c26c,35,43),(0x2722053602446e4a6dd5949,38,48),(0x202062300eb198c266a3d87,38,59),(0xae7c32c171d2655f38ebbee,38,60),(0xa9e020b4a9b5fa35a1f281f,38,61),(0x14f7d847ad303f84cdd8d05,40,43),(0xd080f7836a98d039ba7ce27,40,45),(0xa00968c5760d19530a7ded9,40,48),(0xe9e58a39015f5a002ec7b6,40,58),(0x8f48b6c6f34fc8481ae2d6a,40,60),(0xa78940639ba88951388724a,41,48),(0x191da6a3059dddcc5ef6429,41,55),(0xa7f033c7fca5064eb4ff615,41,60),(0x90a807216484346ca3c48d6,42,45),(0xdd522d58ee4f9d8a088786,42,47),(0x33d886de3a9237f8c18977b,42,48),(0x6cd276b7179df033893c8eb,42,55),(0x7974c03fd4ce15f729cf4c8,42,56),(0x1cb0ed15f378400abbba2a,43,43),(0x19cfff5584d8e0348880b27,43,45),(0xfc8215677ef87d5d5b63a9d,43,52),(0x1566d3cd15373456e64728d8,43,61),(0x1395fa07782a1d23b1202440,46,46),(0xe39793e0e537376242eb78f3,49,49),(0x40519a86ad318b8674919719,51,51),(0x5496c6b3692e05018a4e851c,57,57),(0x667107934a6a0e9fa45d07b8,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3062

namespace W113Vega13.C08.N3064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1967db555381ad4eeb0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304013e02]⟩,⟨2,0x2ebaf452b5ac0c5a458,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b02013e020304]⟩,⟨2,0x1b81e8238779dc4af48,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1ebac3864dabe1fd414,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xab85d139ce6f2e3c70,0x1100100111200,[.raw 2 0x17df57f 10 0x13302013e013c012e06]⟩,⟨2,0xcac1a71584b1405f90,0x110012000111,[.raw 2 0x35f7fd5 8 0x13e02013b020304]⟩,⟨2,0x12a8dd07a5763c2ad80,0x110012001111,[.raw 2 0x35f7f55 8 0x13e020304013b02]⟩,⟨2,0x25b32ddb23a6f7e8e60,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x102300055e4dc9addec,0x1002100111100,[.raw 2 0x1fdf55f 15 0x13c013b013301310203020b012f02]⟩,⟨2,0x18528802ea4392a3628,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0138013306012f02]⟩,⟨2,0x5aa9a3ee487691d480,0x11011000211,[.raw 2 0x3d75ff5 10 0x13e013c012e06013302]⟩,⟨2,0x78e002e0f556c9da78,0x1001021010011,[.raw 2 0x1f7ddf5 38 0x1380207843c06b93a193506d2330dd630242b012a0a1f02f21e0a1c0a1605bc101e0f14f31b]⟩,⟨2,0xa99a1f702e4c2802f0,0x1101021010011,[.raw 2 0x177ddf5 10 0x1380133012f06013a02]⟩,⟨2,0xe9dda47792fc0c3c8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x365f85892cf48096f50,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x120149a96aa6316d900,0x110010201111,[.raw 2 0x35f7f55 10 0x13e0222020306013b02]⟩,⟨2,0x1ab5d81b618ac68b3a0,0x121101010001,[.raw 2 0x375ddfd 31 0x4b3c7d3b193a32377d33643101e130032b0628022632216e1d03c219012d02]⟩,⟨2,0x2b73f9cbf9b9978e260,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1353deaef5ac47cce88,0x1020010101110,[.raw 2 0x1ff7757 31 0x12d024b3c7d3b193a32377d33643101e130032b0628022632216e1d03c219]⟩,⟨2,0xadd35fa46c33ec87fc,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b364b354b304b2d062b01280a1a1e1201af11013702]⟩,⟨2,0x33901a73d086482c088,0x1001010111200,[.raw 2 0x1f7757f 14 0x13c013801330130012d0a013702]⟩,⟨2,0xb7e0224f047c591ffc,0x1001210111000,[.raw 2 0x1f7757f 16 0x13c013601330130012e02240c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3064.length) := [(0x10c583f01110285dc2b0,3,32),(0x3bc03d10306bbe0d9f0,3,38),(0x60ea2b5898aeadf528,3,40),(0x2fcb0d643da08ff35f0,3,43),(0x2045d264f39f7f7ffa8,13,60),(0x109bc9f87a305c6c8ac,16,43),(0x9bf809b1588f891ef44,17,54),(0x923113cf5d04dabff30,18,36),(0xeb721f19f8fe84ecaa,18,43),(0x23566a858cd585c4710,18,45),(0xa2baa3eee15b4731b18,18,54),(0x4be3b212604b3bc4268,18,59),(0x8339ecb290136c102e,20,43),(0x1e6a47512407e262bc98,20,45),(0x53e0e2ad63e3dd73868,20,54),(0x644d0bf8f2b963ac970,22,45),(0x23e56365a1dc8298594,22,48),(0x595c0657383fa61788c,22,54),(0x42af2123b54b3aad414,24,54),(0x7249cd95657b227310,24,60),(0x6760a5232b0ca0f5470,25,48),(0x740ab479488669e9ec8,25,54),(0x4a98f325b346419937c,28,48),(0x2b64201db41595b05c8,28,54),(0xf26dc86500c8d28280,29,32),(0xd178a50f269fdc158a,29,43),(0x51f51f6bb029f718d78,29,45),(0x8d883d8db0cedd4e064,29,54),(0x4a8dc49796228efed00,29,60),(0x98ea110335512623b10,29,62),(0x16d4c40aa4475f2d6f90,30,36),(0x8b1238699970843da4,30,48),(0x2e8538a4ac35e03e820,31,48),(0x7b58c7e119eb0b4dca0,34,36),(0x862495d14896dca6cc0,34,61),(0x278b3b2b10df26049870,35,46),(0x3170916294b7d6549300,35,51),(0x125cafa8715361e8cc08,35,53),(0x159aa5aac06dfa852720,36,36),(0x351cb0396f94822257d8,36,39),(0x1c3d637208f627021b38,36,44),(0xc4fa2749ca45c353b2,38,54),(0x434137ae18e89ee2e32,39,48),(0x1275d2dc8436a7f22,40,43),(0x1c87d1bd477a840bdc,43,43),(0x2abef139321c21027c8,43,45),(0x1a225d688efccdf4ab4,43,46),(0xcaaa7fed556c06e15f,43,48),(0x10b77b6548e256d23a,43,51),(0xb9897781b009d9c0ab,43,54),(0x47cf80e4ee292085d4,43,59),(0xd32670ee8b730b772dc,45,46),(0xbd983719577f73c6f98,45,49),(0xc8a081a04d681e3e30,45,53),(0x531b0a11a9d074d3cc0,46,48),(0x2de5883c64e4e54a5cc,47,48),(0x8fa71acdbb8125a0fce,48,48),(0x19a4fc0b8259bb2a90f6,48,60),(0x297079378cd8096ca30,49,60),(0x1f3667fd660ed6a3a59c,49,62),(0x3b794c80bc676b6b8a8,50,59),(0x19214a559368bcec33e8,51,51),(0xa624b3890cdcb2cc6c,51,55),(0x3dd6885e4102a570718,52,54),(0x166bd4e058e2c646114c,52,59),(0x36728caa48e1b768076,54,54),(0x13554e90bf18f263eb8,54,59),(0x14c16d37a844d4c5feb8,59,59),(0x923cfca4c310f0d33a8,59,60),(0x1736695a3d09489fdf2c,60,61)]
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
theorem conclusion : AffineWireTree.Solves t3064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3064

namespace W113Vega13.C08.N3065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x112f0ef07c0ecec5c9cd95dc6,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13e02193c1e2f012b02200a1e021b021a160e3c11]⟩,⟨2,0x1ff67390c06d3d9c308053a2a,0x1001200111000,[.raw 2 0x1f7f57f 25 0x13e02193d193819371933012b012a141f0a1e0a1b0a0d6415]⟩,⟨2,0x7e2f9e47e557d1fe1bc5c7d8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3b1a3e28f27362d84ea8f8a44,0x1001010110002,[.raw 2 0x1f775ff 34 0x553e1e3d0f360a342d331e326e300f2d052b26190a1814100c0e01a51b0137020304]⟩,⟨2,0x989e82d7c78d2e6b8ca40922,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x5ae16081773a9f75ce0b4a6,0x1001010210001,[.raw 2 0x1f77dfd 36 0x553e1e3d0f360a342d331e326e300f2d052b26190a1814100c0e01a51b0137012d012c06]⟩,⟨2,0x766fe8547a8e9c492db89720,0x1001010121010,[.raw 2 0x1f77777 11 0x136021937012b01261907]⟩,⟨2,0xaabb89e950708af187c8a890,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0138013306012f02]⟩,⟨2,0x4ef9f199d88bcbc9e6202b00,0x1101001210011,[.raw 2 0x177ddf5 16 0x13e013801370133012f02230c013a02]⟩,⟨2,0x19fbd694dd1f3e3ef87707476,0x1100100111200,[.raw 2 0x17df57f 14 0x13302013c013801370130012d0a]⟩,⟨2,0x1a2b70b83df082865762bd952,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13e02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0xd3f5a1ab7399c5787b2f2cc6,0x110211000111,[.raw 2 0x35f5fd5 25 0x193d193819371933012b012a141f0a1e0a1b0a0d6415013e02]⟩,⟨2,0x16191ec8ee4fefb231779b92,0x1001001210011,[.raw 2 0x1f7ddf5 44 0x13e0138013702230807843c06b93a193506d2330dd630242b012a0a1f02f21e0a1c0a1605bc101e0f14f31b]⟩,⟨2,0xd214c7625eae8f5427e4c194,0x1001021010011,[.raw 2 0x1f7ddf5 38 0x1380207843c06b93a193506d2330dd630242b012a0a1f02f21e0a1c0a1605bc101e0f14f31b]⟩,⟨2,0x12f945942e5f42b1a48b2b128,0x1001011020011,[.raw 2 0x1f75ff5 27 0x138022d3c05362d3305312d30232d022b1820121d021616106417]⟩,⟨2,0x12ab9bb4f66a42d5d1c4aaa00,0x112011000011,[.raw 2 0x35f5ff5 23 0x12f020f3e053c053705340531052d0221041804111e13]⟩,⟨2,0x1e4b045c187fc8a81b39c626,0x121011000011,[.raw 2 0x3775ff5 15 0x12f02193e1937192d012b0126190b]⟩,⟨2,0xbcd88b9204c2341e29e5a8b2,0x1001210110000,[.raw 2 0x1f775ff 25 0x13e013d013901380136013301310130022402130137020304]⟩,⟨2,0x145958f5e065a6e51cbdf7c20,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x93558baa380a9cf56472c696,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0xe18c6b708f7611aefa7abf6a,0x1101001210001,[.raw 2 0x177ddfd 16 0x13e013801370133013002230c012702]⟩,⟨2,0x23f979b7b188b5f13da7b8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x9350e0ae43202b96b5766bc,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13a02013e013801370133012f02230c]⟩,⟨2,0x14b27f90f01fb2b5b5403b0fc,0x120100111100,[.raw 2 0x37df55f 27 0x2d3c05362d3305312d30232d022b1820121d021616106417012e02]⟩,⟨2,0xb3ad08e4c2431f44234d85d4,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x9b3b79cf2dcf7dac4be0d2d2,0x1101201010001,[.raw 2 0x177ddfd 14 0x13e01380137013301300a012702]⟩,⟨2,0x249617254c01a362d578ae7c,0x1101201010011,[.raw 2 0x177ddf5 14 0x13e013801370133012f0a013a02]⟩,⟨2,0x6496229a18e9615f7c9cd2d0,0x121101010001,[.raw 2 0x375ddfd 32 0x2ac3e04a6377d357d3103a9301b2b0a281b2602f21d321c32110bc317012d02]⟩,⟨2,0x2ad59e9973b174113167d932,0x1102101010011,[.raw 2 0x17dddf5 18 0x13e013801370133012f0a013c0130012d06]⟩,⟨2,0xf15622780efb5968a82a2d6a,0x10110201110,[.raw 2 0x3dd7f57 16 0x12702013e013801370133013002230c]⟩,⟨2,0x5d8f3b8492fe3e30cdd8f48,0x1010020101110,[.raw 2 0x1dff757 16 0x12d02013c013801330130012f02240c]⟩,⟨2,0x6170089b238a20f7da2be768,0x1120010101100,[.raw 2 0x17f775f 29 0x1330130012d06193c193b053a322e012b14270c21161d021902145015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3065.length) := [(0xf3178658bf2380d7266924a4,3,38),(0x868e5b9a661052be1c3588c,11,38),(0xd951273194e90c4399a09c,13,14),(0x45a474594418180bbe60facc,13,43),(0x52d07de04665ec1a8e2caff5c,14,14),(0x2373db08f9b62ee9f38243274,14,45),(0x230aa6ff5724566dbbf585574,16,16),(0x537a80a8584359328a220bac,16,31),(0xc89487b013d05f4045f3a382,16,43),(0xdc835fec53ef77bee9e67958,17,19),(0x329e2f48c39b1be249cf88388,17,51),(0x836d9ff55dc503305f50d55c,18,43),(0x2577cf52b302a05fc1ae0d0f4,19,25),(0x875df5fea4bff3500ea3487a4,20,45),(0x1c78a02b80da9e5fe8db8bb7c,21,62),(0xf37141cf64f6fe8a87b70a74,22,25),(0x7dba67cc8c24c2d461d702ba,22,43),(0x6a307d288f6692ec88abe5ec2,22,45),(0x4c06cc4d945e7d79a57b78c2c,22,56),(0x25cde9bcda0d8bcf426dc4072,22,59),(0x24fee8c00a7c0d4a02751de12,24,45),(0xd0ee6210b6d1f4080ca8771c,25,25),(0x5a6ceb382ed1d5383ec93f74,25,50),(0x123936e58e966dcbe84dae76c,26,45),(0xc5bdea9961b40b3d7ba6e7c6,26,59),(0x43316053c87d53d7eb17b759c,26,62),(0x2e61b59cd4af9245099ff4c40,27,48),(0x3ed8df1fb5ce2a566731be8f8,27,61),(0x2b547521836397378ac93d6a6,28,56),(0xd2d9800135a69cba986d2820,29,29),(0x16ee59cfebb6e09a4f4246234,29,32),(0x985b43053ab38c4e0a4b1f18,29,59),(0x1264675ee880a00da49851348,30,31),(0x208e2d5e0578b3939abd79fc,31,40),(0x1d67c2016c7ce42f44f13f8ce,31,61),(0x33140ad57ca64e3953091ee0,32,43),(0x21e276fed46d3d2964f062c60,33,33),(0x14f1613342cee774dcabed98c,33,55),(0x3720a8f21a8ecbf68817c367e,35,38),(0x362e1950e4339d646d0fa51e,35,41),(0x71d197b21a9278bfea4abcf0,35,42),(0x432f01a11c0fff590f95d82,35,43),(0x325de37c94646e80c6facb3,38,43),(0x277ad7d91fe9bd14eb581104,38,51),(0xc921079d30fb1dad91905e58,38,55),(0x28828225f0874a9ad856e0a81,38,62),(0x2cc4c4403cb52a7435fa4af,40,43),(0x48d39d0598283972d438c359,40,45),(0x357083ca8dea4f1a07b6ec02,40,48),(0x680c8f46e1425fb05a963b,41,43),(0xc7fc0b103fa6f54dcad1de8,41,55),(0x25c71e97942d3f6a95c5bafe,41,60),(0x6c758a242836be741998ca89,42,45),(0x77941ddd059312aad5303126,42,48),(0xaf1c0c9086e4a8921d0c66b6,42,54),(0x10491d227dd1d108a429911c9,42,60),(0x8aadfa920a42c3762e0f8ece,43,52),(0x5f3e51677d710cb0aff64d73,43,62),(0xa23389e9460db780f7f57784a,59,60),(0x8b59512c3199d77c7f3d2ae48,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3065

namespace W113Vega13.C08.N3066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2d1ce,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x19003,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12e023c381936022b18200e1d041a0a180a10040f0a0e5f15]⟩,⟨2,0x3edef,0x1001010111002,[.raw 2 0x1f7757f 22 0x4b364b354b304b2d062b01280a1a1e1201af11013702]⟩,⟨2,66897,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x30185,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,32907,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x19f92,0x110101001112,[.raw 2 0x35ddf57 14 0x137020304013601340130022408]⟩,⟨2,23636,0x110101000112,[.raw 2 0x35ddfd7 22 0x137024b364b354b304b2d062b01280a1a1e1201af11]⟩,⟨2,18759,0x1020010101110,[.raw 2 0x1ff7757 23 0x12d021938193719351930192e032b0326281d0a127d13]⟩,⟨2,9715,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3066.length) := [(2217,0,0),(4763,0,1),(4594,0,2),(4268,0,3),(4381,0,4),(4327,0,5),(4160,0,6),(4396,0,7),(4436,0,8),(4429,0,9),(4349,0,10),(4268,0,11),(4181,0,12),(2611,1,1),(5043,1,2),(3835,1,3),(4490,1,4),(4378,1,5),(3561,1,6),(4301,1,7),(3887,1,8),(3914,1,9),(4934,1,10),(4125,1,11),(4538,1,12),(0x11fdf0,1,24),(0x2fd84c,1,36),(30416,1,38),(0x409945,1,45),(0xc8911,1,48),(2397,2,2),(3256,2,3),(4478,2,4),(4492,2,5),(3710,2,6),(3916,2,7),(4729,2,8),(4703,2,9),(4691,2,10),(3688,2,11),(4560,2,12),(0x65fa7,2,36),(1720,3,3),(4080,3,4),(4838,3,5),(3866,3,6),(5184,3,7),(4944,3,8),(4938,3,9),(4423,3,10),(5128,3,11),(3878,3,12),(12018,3,14),(0x1a8386,3,36),(0x33a511,3,48),(0x470180,3,51),(2198,4,4),(4609,4,5),(4389,4,6),(4126,4,7),(4521,4,8),(4514,4,9),(4212,4,10),(4237,4,11),(4575,4,12),(2041,5,5),(4697,5,6),(4466,5,7),(4652,5,8),(4658,5,9),(4250,5,10),(4633,5,11),(4408,5,12),(0x3dac3,5,54),(2387,6,6),(4460,6,7),(5290,6,8),(5257,6,9),(3829,6,10),(4872,6,11),(4739,6,12),(0xc8301,6,46),(0x398d9e,6,56),(2623,7,7),(3879,7,8),(3897,7,9),(4943,7,10),(4804,7,11),(3608,7,12),(2108,8,8),(4134,8,9),(4133,8,10),(4504,8,11),(5494,8,12),(2076,9,9),(4138,9,10),(4459,9,11),(5500,9,12),(2372,10,10),(4937,10,11),(4356,10,12),(2036,11,11),(3181,11,12),(2182,12,12),(85237,12,43),(0x1b9995,12,45),(0x67802,14,46),(0x2cb95,14,56),(52049,15,54),(0x1d100c,17,36),(567,18,43),(0x57251,18,54),(0x1fdc7,22,54),(4633,23,43),(0x999e6,23,54),(0xe49a8,24,46),(0x45875,24,50),(0x43648,24,55),(0x11bfe2,24,56),(0x421e4,25,46),(19908,25,56),(0x3d0b2,28,54),(2305,29,31),(0x37238,29,48),(21565,29,50),(0xb5a27,29,55),(0xbc222,30,36),(0xbdabd,30,46),(0x6a728,30,56),(0x8df96,31,36),(0x36917,31,46),(16553,32,43),(0x5d736,32,54),(0x73071,32,56),(0x3e6e7,33,36),(92097,35,43),(0x14bfdb,35,54),(0x4c544,36,43),(0x1df3f,36,44),(0x162156,36,53),(0x370cef,36,56),(15781,38,50),(429,40,43),(1556,43,43),(7959,43,44),(0x37766,43,46),(41282,43,48),(83533,43,54),(0x2dc99,43,56),(0x218227,45,46),(0x10c7e8,45,53),(0x25f355,45,56),(49020,46,46),(0x68bf3,46,48),(0x196f5e,48,53),(0x125b04,48,55),(0x178763,48,56),(0x127f66,49,55),(0x11171a,50,51),(0x283ae,51,51),(90000,51,53),(6512,51,56),(80156,52,54),(0x51073,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(310,![1,22,11,-3,5,-29,-33,28,0,0,-5,40,-10]),(387,![3,26,34,40,8,-22,11,-11,-14,-14,10,-19,-2]),(29425,![2,-2,3,-2,-3,0,-4,3,-2,-2,2,-4,4]),(250,![13,-20,3,40,-3,-9,22,1,-13,-13,-5,2,26]),(0x1b351,![0,1,4,-2,0,1,-1,-2,-1,-1,-1,0,4]),(2190,![4,40,25,8,-2,-21,-31,16,-19,-19,21,6,-18]),(351,![8,-11,12,16,0,4,9,-1,-29,-29,-8,25,40]),(276,![0,23,39,-10,6,-4,6,-40,7,7,0,-39,31])]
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
theorem conclusion : AffineWireTree.Solves t3066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3066

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3066 : AffineWireTree.Solves t3066 goal := N3066.conclusion
theorem solve3065 : AffineWireTree.Solves t3065 goal := N3065.conclusion
theorem solve3064 : AffineWireTree.Solves t3064 goal := N3064.conclusion
theorem solve3063 : AffineWireTree.Solves t3063 goal := AffineWireTree.combine t3063 l3063 goal solve3064 solve3065
theorem solve3062 : AffineWireTree.Solves t3062 goal := N3062.conclusion
theorem solve3061 : AffineWireTree.Solves t3061 goal := AffineWireTree.combine t3061 l3061 goal solve3062 solve3063
theorem solve3060 : AffineWireTree.Solves t3060 goal := N3060.conclusion
theorem solve3059 : AffineWireTree.Solves t3059 goal := AffineWireTree.combine t3059 l3059 goal solve3060 solve3061
theorem solve3058 : AffineWireTree.Solves t3058 goal := N3058.conclusion
theorem solve3057 : AffineWireTree.Solves t3057 goal := AffineWireTree.combine t3057 l3057 goal solve3058 solve3059
theorem solve3056 : AffineWireTree.Solves t3056 goal := N3056.conclusion
theorem solve3055 : AffineWireTree.Solves t3055 goal := AffineWireTree.combine t3055 l3055 goal solve3056 solve3057
theorem solve3054 : AffineWireTree.Solves t3054 goal := N3054.conclusion
theorem solve3053 : AffineWireTree.Solves t3053 goal := N3053.conclusion
theorem solve3052 : AffineWireTree.Solves t3052 goal := AffineWireTree.combine t3052 l3052 goal solve3053 solve3054
theorem solve3051 : AffineWireTree.Solves t3051 goal := N3051.conclusion
theorem solve3050 : AffineWireTree.Solves t3050 goal := AffineWireTree.combine t3050 l3050 goal solve3051 solve3052
theorem solve3049 : AffineWireTree.Solves t3049 goal := AffineWireTree.combine t3049 l3049 goal solve3050 solve3055
theorem solve3048 : AffineWireTree.Solves t3048 goal := AffineWireTree.combine t3048 l3048 goal solve3049 solve3066
theorem solve3047 : AffineWireTree.Solves t3047 goal := N3047.conclusion
theorem solve3046 : AffineWireTree.Solves t3046 goal := N3046.conclusion
theorem solve3045 : AffineWireTree.Solves t3045 goal := AffineWireTree.combine t3045 l3045 goal solve3046 solve3047
theorem solve3044 : AffineWireTree.Solves t3044 goal := N3044.conclusion
theorem solve3043 : AffineWireTree.Solves t3043 goal := AffineWireTree.combine t3043 l3043 goal solve3044 solve3045
theorem solve3042 : AffineWireTree.Solves t3042 goal := N3042.conclusion
theorem solve3041 : AffineWireTree.Solves t3041 goal := N3041.conclusion
theorem solve3040 : AffineWireTree.Solves t3040 goal := AffineWireTree.combine t3040 l3040 goal solve3041 solve3042
theorem solve3039 : AffineWireTree.Solves t3039 goal := AffineWireTree.combine t3039 l3039 goal solve3040 solve3043
theorem solve3038 : AffineWireTree.Solves t3038 goal := N3038.conclusion
theorem solve3037 : AffineWireTree.Solves t3037 goal := N3037.conclusion
theorem solve3036 : AffineWireTree.Solves t3036 goal := AffineWireTree.combine t3036 l3036 goal solve3037 solve3038
theorem solve3035 : AffineWireTree.Solves t3035 goal := AffineWireTree.combine t3035 l3035 goal solve3036 solve3039
theorem solve3034 : AffineWireTree.Solves t3034 goal := AffineWireTree.combine t3034 l3034 goal solve3035 solve3048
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2383 : Valid t2383 x := by
      refine push_valid 38 t2139 ⟨negLinear l2139, true⟩ x v2139 ?_
      change 0 < evalLinear (negLinear l2139) x
      rw [evalLinear_neg, e2139]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2383 : evalLinear l2383 x = signedMass w 4414 := eval_mask w 4414 l2383 (by decide +kernel)
    have v2787 : Valid t2787 x := by
      refine push_valid 38 t2383 ⟨negLinear l2383, true⟩ x v2383 ?_
      change 0 < evalLinear (negLinear l2383) x
      rw [evalLinear_neg, e2383]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e2787 : evalLinear l2787 x = signedMass w 5767 := eval_mask w 5767 l2787 (by decide +kernel)
    have v2788 : Valid t2788 x := by
      refine push_valid 38 t2787 ⟨l2787, false⟩ x v2787 ?_
      change 0 ≤ evalLinear l2787 x
      rw [e2787]
      exact hpos 5767 (by decide)
    have e2788 : evalLinear l2788 x = signedMass w 4775 := eval_mask w 4775 l2788 (by decide +kernel)
    have v2789 : Valid t2789 x := by
      refine push_valid 38 t2788 ⟨l2788, false⟩ x v2788 ?_
      change 0 ≤ evalLinear l2788 x
      rw [e2788]
      exact hpos 4775 (by decide)
    have e2789 : evalLinear l2789 x = signedMass w 1731 := eval_mask w 1731 l2789 (by decide +kernel)
    have v2975 : Valid t2975 x := by
      refine push_valid 38 t2789 ⟨negLinear l2789, true⟩ x v2789 ?_
      change 0 < evalLinear (negLinear l2789) x
      rw [evalLinear_neg, e2789]
      exact neg_pos.mpr (hneg 1731 (by decide))
    have e2975 : evalLinear l2975 x = signedMass w 3530 := eval_mask w 3530 l2975 (by decide +kernel)
    have v2993 : Valid t2993 x := by
      refine push_valid 38 t2975 ⟨negLinear l2975, true⟩ x v2975 ?_
      change 0 < evalLinear (negLinear l2975) x
      rw [evalLinear_neg, e2975]
      exact neg_pos.mpr (hneg 3530 (by decide))
    have e2993 : evalLinear l2993 x = signedMass w 3155 := eval_mask w 3155 l2993 (by decide +kernel)
    have v3033 : Valid t3033 x := by
      refine push_valid 38 t2993 ⟨negLinear l2993, true⟩ x v2993 ?_
      change 0 < evalLinear (negLinear l2993) x
      rw [evalLinear_neg, e2993]
      exact neg_pos.mpr (hneg 3155 (by decide))
    have e3033 : evalLinear l3033 x = signedMass w 4794 := eval_mask w 4794 l3033 (by decide +kernel)
    have v3034 : Valid t3034 x := by
      refine push_valid 38 t3033 ⟨l3033, false⟩ x v3033 ?_
      change 0 ≤ evalLinear l3033 x
      rw [e3033]
      exact hpos 4794 (by decide)
    exact solve3034 x (fun j => hw.nonneg _) (weights_mass w hw) v3034
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
