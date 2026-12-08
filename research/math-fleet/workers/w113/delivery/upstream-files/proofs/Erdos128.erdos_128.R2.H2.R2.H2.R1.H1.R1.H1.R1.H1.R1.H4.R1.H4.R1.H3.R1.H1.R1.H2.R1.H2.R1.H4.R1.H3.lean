import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12736 := AffineClosure.negative t12108 l12108
def l12736 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12737 := AffineClosure.positive t12736 l12736
def l12737 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12767 := AffineClosure.negative t12737 l12737
def l12767 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12967 := AffineClosure.negative t12767 l12767
def l12967 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13007 := AffineClosure.negative t12967 l12967
def l13007 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t13405 := AffineClosure.negative t13007 l13007
def l13405 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13406 := AffineClosure.positive t13405 l13405
def l13406 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13407 := AffineClosure.positive t13406 l13406
def l13407 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13408 := AffineClosure.positive t13407 l13407
def t13409 := AffineClosure.negative t13407 l13407
def t13410 := AffineClosure.negative t13406 l13406
def l13410 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13411 := AffineClosure.positive t13410 l13410
def l13411 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,-1,1,-1]
def t13412 := AffineClosure.positive t13411 l13411
def l13412 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13413 := AffineClosure.positive t13412 l13412
def l13413 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t13414 := AffineClosure.positive t13413 l13413
def l13414 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13415 := AffineClosure.positive t13414 l13414
def l13415 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t13416 := AffineClosure.positive t13415 l13415
def t13417 := AffineClosure.negative t13415 l13415
def l13417 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13418 := AffineClosure.positive t13417 l13417
def t13419 := AffineClosure.negative t13417 l13417
def t13420 := AffineClosure.negative t13414 l13414
def l13420 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13421 := AffineClosure.positive t13420 l13420
def l13421 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t13422 := AffineClosure.positive t13421 l13421
def l13422 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13423 := AffineClosure.positive t13422 l13422
def t13424 := AffineClosure.negative t13422 l13422
def t13425 := AffineClosure.negative t13421 l13421
def l13425 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13426 := AffineClosure.positive t13425 l13425
def l13426 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13427 := AffineClosure.positive t13426 l13426
def l13427 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13428 := AffineClosure.positive t13427 l13427
def t13429 := AffineClosure.negative t13427 l13427
def t13430 := AffineClosure.negative t13426 l13426
def t13431 := AffineClosure.negative t13425 l13425
def t13432 := AffineClosure.negative t13420 l13420
def t13433 := AffineClosure.negative t13413 l13413
def l13433 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t13434 := AffineClosure.positive t13433 l13433
def l13434 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13435 := AffineClosure.positive t13434 l13434
def t13436 := AffineClosure.negative t13434 l13434
def t13437 := AffineClosure.negative t13433 l13433
def t13438 := AffineClosure.negative t13412 l13412
def l13438 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t13439 := AffineClosure.positive t13438 l13438
def t13440 := AffineClosure.negative t13438 l13438
def l13440 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t13441 := AffineClosure.positive t13440 l13440
def t13442 := AffineClosure.negative t13440 l13440
def t13443 := AffineClosure.negative t13411 l13411
def t13444 := AffineClosure.negative t13410 l13410
def t13445 := AffineClosure.negative t13405 l13405
def l13445 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t13446 := AffineClosure.positive t13445 l13445
def l13446 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13447 := AffineClosure.positive t13446 l13446
def l13447 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t13448 := AffineClosure.positive t13447 l13447
def t13449 := AffineClosure.negative t13447 l13447
def l13449 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t13450 := AffineClosure.positive t13449 l13449
def l13450 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t13451 := AffineClosure.positive t13450 l13450
def t13452 := AffineClosure.negative t13450 l13450
def l13452 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13453 := AffineClosure.positive t13452 l13452
def t13454 := AffineClosure.negative t13452 l13452
def t13455 := AffineClosure.negative t13449 l13449
def l13455 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t13456 := AffineClosure.positive t13455 l13455
def t13457 := AffineClosure.negative t13455 l13455
def l13457 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t13458 := AffineClosure.positive t13457 l13457
def l13458 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13459 := AffineClosure.positive t13458 l13458
def l13459 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t13460 := AffineClosure.positive t13459 l13459
def l13460 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13461 := AffineClosure.positive t13460 l13460
def l13461 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t13462 := AffineClosure.positive t13461 l13461
def t13463 := AffineClosure.negative t13461 l13461
def l13463 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13464 := AffineClosure.positive t13463 l13463
def t13465 := AffineClosure.negative t13463 l13463
def t13466 := AffineClosure.negative t13460 l13460
def t13467 := AffineClosure.negative t13459 l13459
def t13468 := AffineClosure.negative t13458 l13458
def t13469 := AffineClosure.negative t13457 l13457
def t13470 := AffineClosure.negative t13446 l13446
def t13471 := AffineClosure.negative t13445 l13445
end W113Vega13.C00

namespace W113Vega13.C00.N13408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,7236,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0139013106013402]⟩,⟨2,0x32f70,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x26af0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,83238,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x22339,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,10414,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x18743,0x110102001110,[.raw 2 0x35dff57 8 0x139020135020704]⟩,⟨2,47853,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013902]⟩,⟨2,58278,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013a0139013106]⟩,⟨2,75353,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,47709,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,62467,0x110110201110,[.raw 2 0x35d7f57 10 0x1370207020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13408.length) := [(6956,0,0),(15956,0,1),(15726,0,2),(15933,0,3),(13963,0,4),(16088,0,5),(16107,0,6),(15973,0,7),(15780,0,8),(15734,0,9),(16068,0,10),(15634,0,11),(15812,0,12),(7498,1,1),(15290,1,2),(15261,1,3),(16009,1,4),(15303,1,5),(15385,1,6),(15379,1,7),(15791,1,8),(15612,1,9),(15196,1,10),(15438,1,11),(14978,1,12),(0x148cdd,1,35),(0xf9c1f,1,46),(0xc2753,1,51),(0x27fc8,1,55),(7640,2,2),(15411,2,3),(15773,2,4),(15530,2,5),(15493,2,6),(15513,2,7),(15415,2,8),(15439,2,9),(15400,2,10),(15190,2,11),(15322,2,12),(7679,3,3),(15942,3,4),(15339,3,5),(15330,3,6),(15364,3,7),(15510,3,8),(15476,3,9),(15267,3,10),(15461,3,11),(15297,3,12),(6973,4,4),(16067,4,5),(16050,4,6),(15974,4,7),(15749,4,8),(15743,4,9),(16025,4,10),(15711,4,11),(15895,4,12),(7601,5,5),(15187,5,6),(15243,5,7),(15458,5,8),(15464,5,9),(15196,5,10),(15627,5,11),(15412,5,12),(7620,6,6),(15276,6,7),(15363,6,8),(15431,6,9),(15299,6,10),(15581,6,11),(15441,6,12),(7637,7,7),(15458,7,8),(15410,7,9),(15281,7,10),(15585,7,11),(15425,7,12),(7466,8,8),(15217,8,9),(15568,8,10),(15259,8,11),(15849,8,12),(0xdfd84,8,55),(7629,9,9),(15500,9,10),(15304,9,11),(15629,9,12),(41764,9,39),(7632,10,10),(15562,10,11),(15204,10,12),(7504,11,11),(15410,11,12),(0x4ff56f,11,35),(7476,12,12),(0x13c7a6,12,35),(0x1ed1c,13,57),(84560,14,50),(0x50abf,14,57),(86360,16,22),(0x4aa04,16,51),(0x4d4ae,16,54),(0x36e38,16,55),(67540,18,46),(0x26818,18,58),(0x2b9bc,19,53),(46036,19,55),(0x33ae7,22,56),(0x228b4,23,55),(316,24,39),(53857,24,47),(0x38d78,24,51),(0x2d683,25,46),(78378,25,53),(0x3b045,25,55),(0x3b3a5,26,50),(0x4dfff,26,55),(0xa23e7,29,36),(0x2fefb,29,50),(22853,29,53),(49778,29,56),(16283,29,57),(0x463c7,30,46),(0x20831,30,55),(73540,31,55),(15762,32,46),(0x3430d,33,46),(72388,33,50),(0x32f58,33,55),(0xac1cb,34,46),(0x7d368,34,48),(55257,34,52),(0x5a7bb,35,36),(0xabcd8,35,43),(0x63a12,35,46),(0xc2acd,35,48),(0x101758,36,46),(0x320a50,36,54),(0x1139dd,36,58),(260,39,39),(13965,39,43),(0x4b15c,43,45),(0x6c534,44,47),(0xac6e4,44,55),(0x9ce81,44,57),(99517,46,46),(0x2ea87,46,52),(0x4e114,46,56),(0xa2a0c,46,58),(0xb763c,47,51),(0x2f4a1d,47,54),(0x11af1c,47,58),(0x902e6,48,51),(0xae0e7,50,50),(0x107f68,50,51),(0x15adc7,50,54),(0x4eb75,51,52),(0x498f4,52,52),(0x333cb,53,53),(0x7b899,53,57),(0xba875,54,56),(0xa858b,56,57),(0x56871,56,58),(0x1153d7,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(765,![28,30,24,1,16,-25,-25,-21,-30,-13,-3,30,40]),(39835,![2,-4,2,1,-4,0,-2,1,1,0,3,0,2]),(226,![29,-36,8,-18,27,-28,-16,-17,40,24,-28,36,-37])]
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
theorem conclusion : AffineWireTree.Solves t13408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13408

namespace W113Vega13.C00.N13409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29c1b,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x45171,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,25926,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x2de23,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013902]⟩,⟨2,0x1b0c3,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,45025,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,57361,0x110102001110,[.raw 2 0x35dff57 8 0x139020135020704]⟩,⟨2,5738,0x110112001110,[.raw 2 0x35d7f57 8 0x139020704013502]⟩,⟨2,41452,0x110101210001,[.raw 2 0x35dddfd 18 0x1370135013401320130012e012c0e013a02]⟩,⟨2,71745,0x1001010201110,[.raw 2 0x1f77f57 18 0x13a0201370135013401320130012e012c0e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13409.length) := [(12604,0,0),(26392,0,1),(25539,0,2),(25119,0,3),(25401,0,4),(24438,0,5),(24869,0,6),(24367,0,7),(24130,0,8),(24575,0,9),(24533,0,10),(25361,0,11),(26033,0,12),(11955,1,1),(25109,1,2),(24589,1,3),(24801,1,4),(24724,1,5),(24015,1,6),(25205,1,7),(25184,1,8),(25213,1,9),(25177,1,10),(26319,1,11),(25477,1,12),(12629,2,2),(24904,2,3),(25028,2,4),(24709,2,5),(24622,2,6),(24850,2,7),(24794,2,8),(24909,2,9),(24962,2,10),(25646,2,11),(25494,2,12),(12459,3,3),(24886,3,4),(25074,3,5),(24964,3,6),(25198,3,7),(25125,3,8),(25151,3,9),(25134,3,10),(25276,3,11),(24786,3,12),(12498,4,4),(24930,4,5),(24690,4,6),(24964,4,7),(25024,4,8),(25016,4,9),(25014,4,10),(25412,4,11),(25170,4,12),(12686,5,5),(25445,5,6),(25247,5,7),(25289,5,8),(25184,5,9),(25139,5,10),(24475,5,11),(24411,5,12),(12504,6,6),(25486,6,7),(25717,6,8),(25316,6,9),(25318,6,10),(24570,6,11),(24288,6,12),(12539,7,7),(25168,7,8),(25013,7,9),(25064,7,10),(24236,7,11),(24556,7,12),(12391,8,8),(25137,8,9),(24971,8,10),(24699,8,11),(24428,8,12),(12493,9,9),(25018,9,10),(24368,9,11),(24751,9,12),(12494,10,10),(24664,10,11),(24796,10,12),(12294,11,11),(26150,11,12),(5283,11,53),(13046,12,12),(0x2460f,13,47),(72686,13,51),(0x734fd,14,35),(13352,14,48),(63677,14,50),(0x2d9a3,14,52),(6637,14,55),(82271,15,51),(0x50e6a,15,52),(0x271c0,15,55),(0x3330f,16,46),(13660,18,55),(29049,21,55),(0x20c21,23,55),(0xb46e4,24,36),(0x47952,24,47),(89813,24,51),(60192,24,53),(0x6968b,25,46),(0x4bee8,25,55),(0x77998,26,55),(11963,28,55),(0x12a847,29,36),(0x54ad5,29,52),(0xc8667,29,53),(0x1d1b5,29,58),(0x46e66,30,55),(0x97918,32,36),(0x8f0e1,32,46),(0x26568,32,55),(0x474c7,33,46),(0x44ec8,33,55),(0x288d08,35,43),(53181,35,46),(0xe94ec,36,48),(0x1ade58,36,51),(0x18aab6,36,53),(0x293737,36,54),(10909,38,50),(16012,38,55),(11587,39,43),(0xcb592,43,43),(0x808c5,43,45),(35721,43,51),(0x19261,43,54),(0x29a3d,43,58),(0x438f7,44,47),(0x3a075,44,50),(0x90a8f,44,51),(0xd676a,44,53),(0x8abec,44,55),(0x12f0cd,44,58),(0x7e6e2,45,46),(0x2056d,45,47),(0x1b7e5,45,51),(0x47306,45,52),(0x130f7b,45,58),(0x41e45,46,48),(0xa1313,46,53),(0x6c22d,46,56),(0x9b872,46,57),(0x35107,46,58),(0x27c2ff,47,54),(0xe27a9,48,51),(0x431fb,48,56),(96236,50,50),(0x139e19,50,51),(0x83234,50,53),(0x3e8bf,50,54),(0xb6349,50,57),(0x9aafb,51,52),(0xc68cb,51,53),(0x13e80f,52,52),(0x139722,52,53),(0x51ead,53,57),(0x127ffc,54,58),(0x56778,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(859,![33,22,19,-4,8,-22,-25,-18,-18,-12,-9,30,40]),(1363,![24,-40,-6,-11,-10,2,-17,13,13,11,9,26,-6]),(830,![17,-5,6,8,2,0,-23,-8,33,-11,4,-40,12])]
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
theorem conclusion : AffineWireTree.Solves t13409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13409

namespace W113Vega13.C00.N13416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe94b4bce1a742e1a564875476,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0xa40d32eb7d94a2ba926b5f932,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,0x6b034d904c1fb6738f51bbcd4,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x47b4fd8d3bcb7fb290b83fc0,0x1100100121100,[.raw 2 0x17df75f 21 0x13802193f143e143a0a321930052b0215080d2311]⟩,⟨2,0xdc8bb1f3719379b4c632ae4cc,0x120101011001,[.raw 2 0x37ddd7d 35 0xf3f233e0f3b0f372334283305320f30232e041d021c04180a03501b01370136012b06]⟩,⟨2,0x6dadbb6903639c2708e371164,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x16ea43fb86aaad50dfd52ca298,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3e01293c240a210c1d550b013602]⟩,⟨2,0xbf5b05000c22c7914273aad9a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2a38a92e66b3823315dca2fb6,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x344a4b0f019104bfc9e0da1ae,0x110101001211,[.raw 2 0x35ddf75 10 0x13c0133013206013a02]⟩,⟨2,0x1395c002113152a8e8bdf7bb34,0x1102111000,[.raw 2 0x3f5f57f 8 0x13f02012d020c04]⟩,⟨2,0x65872314e7c05a8f0647dbac0,0x1001102111000,[.raw 2 0x1f5f57f 32 0x1c83f4b3d463c019135053414335a2f7d2e08270a241618041703ae19012d02]⟩,⟨2,0x284dc7ce8ec17724079e885ac,0x1000110121100,[.raw 2 0x1fd775f 10 0x136022404013e020904]⟩,⟨2,0x2b6b21ebdfd33738684ef3c5a,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1380135013006013202]⟩,⟨2,0x50fb3085aa2632a539afb2dd4,0x111001020011,[.raw 2 0x357dff5 10 0x13e0209040136022404]⟩,⟨2,0x6ac1e375ba5fc7912301304ea,0x1110010200111,[.raw 2 0x15f7fd5 29 0x233e28391e380537053505330531232d012a0c161210020e4b19013f02]⟩,⟨2,0x9664457d32f106a8e7924805c,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d0201c83f4b3d463c019135053414335a2f7d2e08270a241618041703ae19]⟩,⟨2,0x7a62d25dce968e47fc61509aa,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013f02]⟩,⟨2,0x1dea803f7a3d02c106165f708,0x1001010211001,[.raw 2 0x1f77d7d 32 0x134024b3f01963e323c01af371933642c032a072732240a20141f281502f719]⟩,⟨2,0x4815b862c401040cc169e5ab4,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x44e8595af10a61685edf86eae,0x100101210001,[.raw 2 0x37dddfd 18 0x13b0137013502030801370136012b020308]⟩,⟨2,0x6c893c22a2145cd14157e5a98,0x1001001211001,[.raw 2 0x1f7dd7d 37 0x135020304233e6e3b01a53a233903813701a5326e300329421e081a24183a10080f04a61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13416.length) := [(0x2437d02d61a8829ecdb7700f8,9,39),(0xc777795896870639a35eca2e0,11,26),(0x230c5eeaba5a430d4942ea9fd4,13,62),(0x1de3a274ee93d8c0a887617e0c,14,14),(0x25333f63f141ae4e28838aba2,14,62),(0x21830ebbb0081516ef90195118,16,22),(0x172e780b7f944245f69a30c3c,16,46),(0x8ac73901deda85e2da0ebebda,16,62),(0x96807e26c6a1386811868c4c2,18,56),(0x1a50fa52466f2ea7ee54259ece,18,58),(0xd284195e1c295d393fbf2bf62,18,62),(0x22e676ee91b7387e59a543e46,18,63),(0x133460a21c9b19ccc20930b688,19,53),(0x541e34fec95c88a1228f8bac5c,19,62),(0x107faf938041bac155dabd27c,21,46),(0x1560a4dea39ad027dc4f1e86a,21,55),(0x12797d36f9b18804a87ddbbc1a,21,59),(0x2ffd6058b822f6aa0e2f2a1c38,22,62),(0x25fe029942b3bbe9292e85ea3c,23,46),(0x1230384b9a8005872011a041ca,23,55),(0x88c0e59ca02db9ba89225e76,24,39),(0x103fe828bc5094326cd92a0704,24,59),(0x9fc96d04a2e3cf6ddae07b796,25,47),(0x6df34f07a3d0d41bd9e1118a,26,50),(0x3753c2c2a5ecd6bce8b30000a,26,55),(0x1fb69da5a63438108972224a6,27,59),(0x7746565c9a8751393cc3d655c0,29,35),(0x13f238e93bb7838dd37f8a47c,29,39),(0x16fa926b4d4256795c60c817a4,29,51),(0xd36522773877edbc9e461c2b6,29,59),(0x1b9ff8c6592cf5fe06ad149a30,29,62),(0x28314bc86b002333179d315482,30,55),(0x53d5d15cbabb225f7ff70574a6,31,62),(0xdf447eeae9475574f478111b6,32,43),(0x1efb37f1e6fe984937c93bbecc,32,47),(0x1d0d4057ca23c508485aea17d8,33,46),(0x3175d2a2b432f829f561356bd8,33,55),(0x1739479097a06ba74daffea54a,33,62),(0xd22716a586ec93e78dcc5830a0,35,47),(0x55b866846dc0c15a8ebe10622,36,38),(0x32ec8d3077358fed58d39dfed,38,48),(0x73c0e0ca9ab62d4298b267cf0,38,55),(0x63c23fd16eb44db1e4803bc9a,38,59),(0x84e2ada0853270a1535b07a2,39,47),(0x2854732633076b35c1beef51c,39,51),(0x104a0a4b3a33977f871a79b19,39,54),(0x206da83d1f1cbe808190e343b,39,55),(0x233e472470cf1192aa388028a,39,56),(0x3500ba5f90e255c3e5be84c9e,39,58),(0x66bfa269c95358cfc70183686,39,63),(0x126ad838ef7d00902599fa079,40,46),(0x5ec1ce256c527dc6e3eae2f0,40,48),(0x4a33ce5e2b51b0b787b9a1f83,40,62),(0x303685cdad7e03e7cc5460841,40,63),(0xd52a979faac39c500fb01e7b,41,55),(0x4ed092ac640c53c310bea4b0f,42,43),(0x20a986517d18389a3c442da6b5,46,46),(0x1e31d7932b346fde8d331f476b,46,48),(0xc6991523f5572110f4422ff14,46,51),(0x495bc0a6a9749e6d3b0789555d,46,60),(0x36e84be6ff16936862845b1009,47,63),(0xe5fd80092d24f34e763187ab6,48,48),(0x5255148907ee6c52476a8b0ffa,48,59),(0xe8550149e34f5cf239232e62d,49,58),(0x1030da57fc526ca8db97b0ea0b,51,59),(0x7e48d6092c5d1f4b415dfc3d,51,61),(0x62ef838f109e26e93093c72ee0,52,52),(0x112fa25d785f6bded0503b30e3,53,53),(0x907667aae29edc724ca3b3671f,56,56),(0x375c4d26790cb273cc0a17fb59,63,63)]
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
theorem conclusion : AffineWireTree.Solves t13416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13416

namespace W113Vega13.C00.N13418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdd34490f96b24d7b4cb6da,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0137013306013402]⟩,⟨2,0x7855ec0137f87840907de4e,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0x47c59da5adc5c2cb157e740,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3e01293c240a210c1d550b013602]⟩,⟨2,0x16fd149d060f5ea0c4f587f2,0x110010001112,[.raw 2 0x35f7f57 34 0x14002783c06f0356e336e2f052e0e2a0427058024022001b21d0184185e1708db19]⟩,⟨2,0x4c9a48c18a5c28fcac5c252,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x4f83bf699edb82557cd1dce,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,0xb0c8ab6286d96781f5644b2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x11f4d958dd4455eae41e620,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x2365007e6df59af734f4ac,0x1001010111200,[.raw 2 0x1f7757f 10 0x13602013d0137013306]⟩,⟨2,0x288802f4d0f7e806b5dd904,0x1001010121100,[.raw 2 0x1f7775f 15 0x136021e3e01293c240a210c1d550b]⟩,⟨2,0x124cff257b79ea6e130f0c,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x8393e234ef974731eb0af18,0x120001010011,[.raw 2 0x37fddf5 23 0x13e02053905370a330532052e052b0a23061804140f13]⟩,⟨2,0x1a23378c455c68785dafa74,0x110001010012,[.raw 2 0x35fddf7 29 0x13e024b3b19394b3401e1330293314b3001962f022808274618039015]⟩,⟨2,0x128780c71fcbe8868b97ab4,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020a40053a0a370534052f052e0620021d02181413]⟩,⟨2,0x71c104af103a9d9c81d6546,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13902053e143714350530052c01270621061e32032813]⟩,⟨2,0x636b58ad7d6ba16787a97e2,0x111001020011,[.raw 2 0x357dff5 10 0x13e0209040136022404]⟩,⟨2,0xbaa0270890e2c23bb0db68,0x1021110101100,[.raw 2 0x1f5775f 23 0x53905370a330532052e052b0a23061804140f13013e02]⟩,⟨2,0xc1931f962409b028d2bea8,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13502054005370534041e021d021802100f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13418.length) := [(0xaf59d4d9a12aea3970a97a0,3,38),(0x60f02f2593fa4aac8d98342,3,40),(0x13458f7d0ef8d27736dadd0,3,42),(0x1b41d3db8a4b47b5d4b01f22,13,53),(0x6363e8a7d1512db0ce0cb3a,13,62),(0x328eeaa7b1779158aa29d40,13,64),(0x15de36155b7e769e148aaca,14,39),(0x74cb02dbebda970eeed556,14,46),(0x1814054d8cbd4022a21c75dc,14,62),(0x1fdb259e49366e85205e6472,14,64),(0x3d2aee5e4bc8ad26b0edde4,16,46),(0x1885a126536cdce1784c0c00,16,62),(0x9e6477b31a7251f709f35c,17,39),(0x413c65a40716a3687d080f6,17,46),(0xbe971772576a9556221789a,17,56),(0x2127c7cb1ab04d1adcdc0c86,17,64),(0x45d217752649d59dd48e56a,18,46),(0x3bee06b40b436a40cce3cb0,18,56),(0x1943ee30bab8c15063d6649c,18,62),(0x148abfb4c79b93f135460a6,19,51),(0x85a08d6574ff297d28d2c4c,19,53),(0x5e4a4e971ac0f4dc3a3f4a,20,39),(0x46cd8f3bca4fbe64eff530a,20,43),(0xc7cba74b632603cf2338b5c,20,59),(0xa0ba2cef124b796dd8376c,21,39),(0x4dbdaf502121dd467ad217c,21,64),(0x13a4a3007a045a9306ef338,22,39),(0x2632548f1db13aa05d27446,22,46),(0x4423da52ae75330e9f6459e4,22,64),(0x73de4d3567f54001dd8bd8e,23,43),(0x9099d951fa4e8fafa8b4d6c,23,55),(0x4ad831f869c9ae4a0b4a25c,25,50),(0x387ba034e33ca4103254b20,26,46),(0x8c16c42229b8d27d56458a,26,55),(0x2ba93ec0fcc63bbf8433cb8,26,63),(0x1302dab049c0fe6b0145fb0,27,39),(0x110a2afef44960e3f492570,28,55),(0x3a39c442c216f18169071f4,28,59),(0x183092f7c4078006ff3c440,29,29),(0x1080840a7f347aed6932e2a,29,39),(0x5b7b6267174b82c6ffc7730,29,53),(0x7dfd31a17aa88d77e3c134a,29,59),(0x411558cdd84f0e09fe7b1aa,30,48),(0x915508a096ccb84d3e11684,30,55),(0xc1497a3e2e2918607b1483e,31,43),(0x133b78a90a8011c12326d36,32,39),(0x4d065fe9aad83801679abc6,32,46),(0x20ea2dd95b979c8999edec6,32,59),(0x951d467f70c4916de122a72,32,64),(0xaafd2a821c33432196c47e,33,39),(0x2f8198311f6ca094f802948,33,46),(0x2e0435b544743b7a0bc667e,33,51),(0x1db72a6edd6f5fc3af0896e2,33,55),(0x2fa1278c64141284867a985a,33,62),(0x10d6db200b523c01d9efdab0,33,64),(0x9b0a826eaa601c00d47eefe,36,38),(0x291057249039cf03d67ec5c,36,40),(0x219fb0ae2b42f319caaeb59,38,47),(0x129a41ef7dfe63800f0210,39,39),(0xe3112dcdcae7fb05a07104,39,55),(0x1fab19fb8fc9c086f9a5292,39,58),(0x14daaf6f7ee5bcd69e11059,40,48),(0x119a259c74735694f3bce2e,40,62),(0x30b060bb8281f7913b80965,41,43),(0x98f2fb16b4dc9d26f400162,41,53),(0x49a992bd0a217226106ce14,41,55),(0xaf08534bffd4d6c632f9a1,42,43),(0x160237713849fc715835238,42,47),(0xf39cee0939e4b6b8fe93732,46,64),(0x5e6d1ef91ca262201e424fd,48,48),(0x32fa8b36f2219359287267fe,48,59),(0x206130ddd0df8bac722a617a,55,60),(0x1a16a053d0cdb82029398a95,56,56),(0x1f0de85c9bc0dfc15b297140,60,63)]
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
theorem conclusion : AffineWireTree.Solves t13418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13418

namespace W113Vega13.C00.N13419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6d310550b8e039519152a4,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3e01293c240a210c1d550b013602]⟩,⟨2,0x6eb1006c37944639b45fc8,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0xb3e899432022695631beee,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13f020140020304]⟩,⟨2,0x165f765770d8b8a82ed14e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,0x2c42cac6c8301f38ea2770,0x110101001211,[.raw 2 0x35ddf75 10 0x13c0133013206013a02]⟩,⟨2,0x29cd04050fd237bc7b935c,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x5372f7e4573aeab868089e,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013d0137013306]⟩,⟨2,0x2980e6ef5d30fcd2e1a2b6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020140020304]⟩,⟨2,0x1460d267d6653abf07fa50,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304014002]⟩,⟨2,0x454b1f6a6aacbf3330fcae,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x301ffb6cf0ac4a6744a906,0x110210001111,[.raw 2 0x35f7f55 10 0x1380132013006014002]⟩,⟨2,0x7c785aaf75edec69eb2b80,0x111001020011,[.raw 2 0x357dff5 10 0x13e0209040136022404]⟩,⟨2,0x26a1287c1cb141ad5abe4,0x111001021011,[.raw 2 0x357df75 12 0x13e0209020306013a022404]⟩,⟨2,0x1e55d2dc88ca0de0b49ce,0x120001010011,[.raw 2 0x37fddf5 23 0x13e02053905370a330532052e052b0a23061804140f13]⟩,⟨2,0x17abc55f66cd4da409c4b0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x14002012d020304]⟩,⟨2,0x4101fb018c8072420f7fd4,0x100101210001,[.raw 2 0x37dddfd 18 0x13b0137013502030801370136012b020308]⟩,⟨2,0xb6ded8ef851409e021480,0x1020100110100,[.raw 2 0x1fdf5df 16 0x13a013701350130012e0a0132020304]⟩,⟨2,0x213ff8731de90c5159497c,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1380135013006013202]⟩,⟨2,0x45597b215d712f6ea5e7c,0x1001001211001,[.raw 2 0x1f7dd7d 37 0x135020304233e6e3b01a53a233903813701a5326e300329421e081a24183a10080f04a61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13419.length) := [(0xc2f7a02a5ecea00ec2702,3,38),(0x136f60107d0a98bfe46a38,3,40),(0x62403cee2d8e0e495c9b4,13,55),(0x1813f31c39aadf08def98,14,39),(0x1395498de3ad53069df217c,14,62),(0x15bd2a495d43c86eb606a2,14,63),(0x6c746ae734b235d7b076b6,15,55),(0x452526f5049025fdaaa7560,16,35),(0x38d8403976578c7336c376,16,46),(0x9db250b80e317fb853b5d0,16,51),(0x108794c01b9efd9384f634e,16,62),(0x28799174ffa0a32c4bb064,18,46),(0x1102d005dfb3d55e97e69a4,18,53),(0x11887131c4a00b97e5a7236,18,62),(0xf61a8d1d7b7d5003b5b71c,19,62),(0x8074a821c5f58d7854beee,22,50),(0x68ca15f38f0f477eb4326e,22,55),(0x25b9a01bb557a5ca9c5884,22,59),(0x2597d9f2cce6f6107afe1fa,22,62),(0xd3a8dd9aab1954f688f31a,22,63),(0x90b208c827eabcdf18f2e,24,39),(0x2245ba82b5b2790990c38,26,39),(0x19c4f3e20c9372fba46cfe,26,50),(0xadaac17fbde95717d852c0,27,55),(0x89ac7604190aad30cb477c,28,62),(0x1247985998e59596a679e4,29,39),(0x90a7b64a6331d8e8a221fc,29,50),(0x48efc0936af9670990daec,29,51),(0x47f871e131ab08cefdd0b2,29,55),(0xd41f64d9ab54407cde3214,29,62),(0xdc56bc63694630490fff38,29,63),(0xd35719e22f4939616a66c2,30,43),(0x59f04da874175309a66422,31,46),(0x1401ffb9ce732dc89d8c5d8,31,50),(0xad8d646a2e08bac95135a0,32,59),(0xa9eac96dfa9ff91986988,33,50),(0x1673e761e7e74e445f49e,33,55),(0x194017d8659fb187956a7e4,33,62),(0x4e1f34d049c51c5f3e906ce,35,47),(0x314d25969fffd6280ae82a,36,40),(0xc89c45c0f988c66e02fee,38,48),(0x1cfe81f24858862974ddc3,38,55),(0xbdc68dc36bf882e7f53d5,38,63),(0xf36db7bd8b862ffdd4ef2,39,43),(0x7803ab337c97a39315cc,39,48),(0x1a94e9a75eda97f32a8073,39,49),(0x4f5c0e608561d8a2e313c3,39,51),(0x117867f32ba68a203b30ec,39,54),(0x1f7a99da41884a1ec85551,39,58),(0x3799338c406ae20d370df4,39,60),(0x89ea87a24cfa5b58fa85e,39,61),(0xcb974dc3501091d6ae69f,40,43),(0x182cd4e7fe78a0e68d9e51,40,48),(0x11535abe3022d8b8ab0219,42,50),(0x23ee34be090d559f485061,42,62),(0x4784c1d143e64d4097addf,43,59),(0xa8d90f0e6961b2f7730b21,46,49),(0x1903d808593cb644c1a289c,46,51),(0x8eabf73a5ec9b78acfe186,47,53),(0xd1130da017259c76bdc2a7,47,54),(0x83fd1c0bea5ecf50c86218,48,48),(0x467828c2791b8ca0be0ad0,51,56),(0x27667d1b6218458e8635fd4,51,59),(0x9d0769236ae6a0af6b88d4,51,60),(0x4a5d0853bf8310a53b94a7,51,61),(0x4b999b1da4a7ae43e0695c,51,63),(0x198c2a5f81673d88c8a37fe,52,52),(0x95cc4b9c2ceb361ac33a09,53,59),(0x40d4ff21e7b0b0abb50808,53,61),(0x34e70779dfb2830a417e6eb,56,56),(0x4af2a5e023302ba6127ce3e,62,62),(0x1e95ae083442bcc9a396892,63,63),(0x277460173f7ec5d3e9fef61,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13419

namespace W113Vega13.C00.N13423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,53985,0x110101000112,[.raw 2 0x35ddfd7 17 0x141013701330130012c012b020d013402]⟩,⟨2,0x5489c,0x110101001112,[.raw 2 0x35ddf57 31 0xa411940053e0f3c0537053528330f310f30052c0127061f061d411b013902]⟩,⟨2,0x2884d,0x1001010111002,[.raw 2 0x1f7757f 17 0x134020141013701330130012c012b020d]⟩,⟨2,0x187a6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,90085,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,54747,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,29327,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,88594,0x112001010011,[.raw 2 0x35fddf5 6 0x13f02013e02]⟩,⟨2,70768,0x100101211001,[.raw 2 0x37ddd7d 18 0x240023e013b013701350a01370136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13423.length) := [(1361,0,0),(3115,0,1),(2965,0,2),(2836,0,3),(2767,0,4),(2844,0,5),(2998,0,6),(2670,0,7),(2825,0,8),(3059,0,9),(2884,0,10),(2594,0,11),(3072,0,12),(1250,1,1),(2868,1,2),(3169,1,3),(3112,1,4),(2603,1,5),(2139,1,6),(3411,1,7),(3172,1,8),(2572,1,9),(2871,1,10),(3133,1,11),(2405,1,12),(0xccf6a,1,55),(1461,2,2),(2901,2,3),(2868,2,4),(2677,2,5),(2643,2,6),(2993,2,7),(2934,2,8),(2756,2,9),(2873,2,10),(2935,2,11),(2875,2,12),(0x326e43,2,55),(1318,3,3),(2695,3,4),(2830,3,5),(3244,3,6),(2528,3,7),(2639,3,8),(2957,3,9),(2872,3,10),(2740,3,11),(3248,3,12),(0x5aeb65,3,58),(1294,4,4),(3115,4,5),(3153,4,6),(2557,4,7),(2492,4,8),(2978,4,9),(2869,4,10),(2701,4,11),(3489,4,12),(1506,5,5),(2990,5,6),(2810,5,7),(2967,5,8),(2925,5,9),(2738,5,10),(2768,5,11),(2360,5,12),(1087,6,6),(3544,6,7),(3217,6,8),(2585,6,9),(2864,6,10),(3268,6,11),(1996,6,12),(0x16cb1a,6,46),(0x25fab9,6,55),(1138,7,7),(2555,7,8),(3077,7,9),(2874,7,10),(2624,7,11),(3480,7,12),(1246,8,8),(2844,8,9),(2919,8,10),(2891,8,11),(3531,8,12),(1315,9,9),(2815,9,10),(3077,9,11),(2715,9,12),(1446,10,10),(2916,10,11),(2780,10,12),(1361,11,11),(2868,11,12),(928,12,12),(41657,14,55),(30711,14,64),(0x1e5fc,17,55),(0x22aa9,18,46),(74902,20,46),(2049,20,55),(0x496cf,21,55),(253,22,39),(0x80689,22,64),(0xa1b9d,24,51),(8245,27,55),(73142,28,46),(57339,29,43),(0x83dba,29,51),(0x1b162,29,55),(0x790df,29,65),(0x25ef7,30,46),(0x605ce,32,46),(15274,32,47),(0x6d7e9,32,50),(0x2c9fa,32,55),(0x7ded2,32,62),(0x245dc,32,65),(0x4bf56,33,55),(0x378584,34,64),(0x10dfe1,35,46),(0x17ade1,35,47),(0x59b0f,35,64),(0x1ad013,36,46),(0x127c44,36,50),(0x345b4,36,58),(50292,39,47),(69938,39,48),(88280,39,50),(59304,39,51),(32311,39,62),(78049,39,65),(0x13353e,43,50),(0xc9b72,43,53),(0x224070,43,58),(0x3cdb6,43,63),(0xb9bcf,43,65),(0x19532,44,47),(0x7c6b0,44,51),(40214,44,55),(0x51aad,44,65),(0x14ddbd,46,51),(0x2b963,46,53),(0xfce1e,46,60),(0xa3439,46,64),(0x3183c,47,53),(0x4c169,47,58),(0x2a5da,48,50),(0x2eb1e2,48,51),(58907,48,63),(0x2a4d1,48,65),(0xe4afa,50,59),(0xc7af7,50,64),(0x4f79e,51,51),(0x1a3ed,51,59),(0x114d91,51,64),(0x1dcfb0,51,65),(53437,53,53),(0xaf842,53,57),(0xfbee8,53,59),(0xb0b84,54,64),(0x214a5a,55,58),(0x78ed8,58,62),(0x1d2e5b,58,65),(0x107dbd,59,63),(52880,62,64),(0x1dfb9f,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12114,![2,-2,-1,0,-2,3,-2,1,-3,-3,0,4,4]),(541,![24,-17,-9,1,-16,28,-23,15,-33,-32,4,36,40]),(1443,![9,24,20,5,-2,-40,-24,8,8,-5,6,-3,24]),(479,![10,-28,-5,18,21,-6,-38,31,22,-11,-2,10,-40]),(0x18ed6,![2,-1,3,1,0,-1,1,-3,1,0,-4,3,0])]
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
theorem conclusion : AffineWireTree.Solves t13423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13423

namespace W113Vega13.C00.N13424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,48787,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,41474,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0137013306013402]⟩,⟨2,0x232d2,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x27ad5,0x120101011001,[.raw 2 0x37ddd7d 29 0xf411e400f3b0a3919330a2f142e061d021c0218411501370136012b06]⟩,⟨2,0x26aaf,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,0x1e36b,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,89838,0x20110101100,[.raw 2 0x3fd775f 8 0x14102013f020c04]⟩,⟨2,75705,0x10110201100,[.raw 2 0x3dd7f5f 12 0x14102013c01350132020b08]⟩,⟨2,39511,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,94949,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,20998,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13424.length) := [(11587,0,0),(23235,0,1),(23160,0,2),(23076,0,3),(23250,0,4),(23526,0,5),(23479,0,6),(22779,0,7),(23047,0,8),(23352,0,9),(22964,0,10),(23315,0,11),(23477,0,12),(11405,1,1),(22911,1,2),(23245,1,3),(23151,1,4),(23637,1,5),(23010,1,6),(23208,1,7),(22834,1,8),(22735,1,9),(23605,1,10),(23164,1,11),(23618,1,12),(0x15765d,1,51),(11471,2,2),(23142,2,3),(23362,2,4),(23954,2,5),(23303,2,6),(22543,2,7),(22653,2,8),(22900,2,9),(23212,2,10),(23389,2,11),(24061,2,12),(11629,3,3),(23168,3,4),(23300,3,5),(23269,3,6),(23149,3,7),(23309,3,8),(23268,3,9),(23152,3,10),(23185,3,11),(23147,3,12),(0xa1ff4,3,46),(0x32ef45,3,56),(11415,4,4),(22964,4,5),(22995,4,6),(23779,4,7),(23101,4,8),(23082,4,9),(23582,4,10),(23133,4,11),(23151,4,12),(10769,5,5),(22749,5,6),(24443,5,7),(23877,5,8),(23418,5,9),(23390,5,10),(23035,5,11),(22061,5,12),(11354,6,6),(23938,6,7),(23118,6,8),(22785,6,9),(23767,6,10),(23054,6,11),(23046,6,12),(10879,7,7),(23212,7,8),(23577,7,9),(22387,7,10),(23322,7,11),(23570,7,12),(11493,8,8),(22837,8,9),(23565,8,10),(23050,8,11),(23406,8,12),(11283,9,9),(23850,9,10),(23053,9,11),(23433,9,12),(14984,9,39),(11183,10,10),(23345,10,11),(23051,10,12),(11641,11,11),(23418,11,12),(11511,12,12),(15472,14,39),(0x1d05a,14,51),(0x20023,14,64),(0x456ae,15,64),(48151,20,51),(26831,21,64),(29198,22,49),(26737,26,55),(92317,29,29),(20924,29,39),(0x6d4e6,29,51),(0x60d9c,29,64),(11164,35,49),(0x18baa2,36,53),(0x15b561,36,55),(0x1805d2,36,58),(38181,39,46),(26512,39,47),(52182,39,48),(25876,39,51),(20906,39,56),(40112,39,58),(1215,39,60),(25327,39,63),(0x304b5,43,43),(0xaa4a8,43,58),(0x6c8fd,44,46),(0x2bc69,44,47),(0x49bf1,44,50),(0x33aca,44,55),(0x3bd9c,45,51),(0xc4bea,45,55),(0x60cc7,46,51),(0x316bf,46,53),(0x7a6cd,46,59),(0x13096c,46,60),(0x67aca,46,64),(0xd24db,46,65),(0x24557,47,53),(0x17486a,47,58),(0x9aa31,47,64),(0x7a0c5,48,51),(0x1da1a7,48,64),(0xcb443,49,58),(361,50,50),(3324,50,58),(0xd4b52,50,65),(0x14acab,51,55),(0x45ec4,51,58),(0x32a55,51,60),(0x7c049,51,61),(0x8f14e,53,55),(0x9a8ab,53,59),(0x55155,53,60),(54371,53,61),(0xe7a62,54,55),(64019,55,56),(0x7642b,55,58),(0xae437,55,59),(0x1d7046,55,60),(0xb9e8e,55,62),(0xb2ac6,55,65),(0xba731,56,64),(0xcdc54,57,64),(0x807b7,58,59),(0xf3231,58,64),(0x98c4a,59,63),(8390,59,64),(0x4b2c6,60,62),(0x2e6b6,61,64),(0x1b00b3,62,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57084,![1,-3,-2,0,-1,2,-2,2,-3,-4,4,-1,2]),(97,![6,-29,-19,3,-12,21,-22,20,-27,-38,40,-7,22]),(1280,![9,6,33,-7,-4,-16,-1,-11,-20,-3,-3,22,40]),(1914,![12,5,19,1,-9,-40,-17,36,8,-3,13,-4,-20]),(0x5a8ec,![1,-4,1,2,1,-1,0,-2,3,-2,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t13424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13424

namespace W113Vega13.C00.N13428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1885907ac645022e334eb0e8,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x52ff7b791c051f11d030e58,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0xead093cd7ff970b337b4040,0x1001010121100,[.raw 2 0x1f7775f 23 0x136020543053b0a37053505300a2e0221041d04191413]⟩,⟨2,0x81fe7b3aad73d5a9289b8f8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x36a943fba4b1e583a9f1058,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x2d718929011f1f297a6cb4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x249acf292cd7431e5222fec4,0x110010001112,[.raw 2 0x35f7f57 31 0x143026e403c3c0298350a33322f192e042a782410210a203a1d3617039f19]⟩,⟨2,0x157749fb2fb7c78d0cff658,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,0x183824c1cf542ebbf90c0efc,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1390201370206020306]⟩,⟨2,0x681d1ac43d64bedfc18514,0x110201010011,[.raw 2 0x35fddf5 23 0x543053b0a37053505300a2e0221041d04191413013e02]⟩,⟨2,0x5a6750ecbd49896f8956b5c,0x121001010011,[.raw 2 0x377ddf5 12 0x13f0201400130012e022308]⟩,⟨2,0x129c968e88450ef254a72294,0x112001010011,[.raw 2 0x35fddf5 6 0x13f02013e02]⟩,⟨2,0xc9c5db5909dfc15c930530c,0x1020110101100,[.raw 2 0x1fd775f 12 0x1400130012e022308013f02]⟩,⟨2,0x21421391e3bfe903f83d70c,0x111001020011,[.raw 2 0x357dff5 8 0x13f020136022404]⟩,⟨2,0x47fd576dfdfb7d6ed06e7b0,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1350205430a22041e021d021802100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13428.length) := [(0x18426efa90d02eaf628fdcd8,3,38),(0x4b46ad23bec759649f583680,13,53),(0x29fc3d454ffaef1d1b11e84,13,55),(0x340dba92a46092a1f686e87c,13,67),(0x1a20078e9efeb09fe5a947c,14,46),(0x1269b9716db34507a5f2b2a0,14,60),(0x173d71f5b6349cb5528a334c,14,61),(0xe57fca551ec11aeb816d104,14,63),(0x3d442963d140648ed6c348b4,14,67),(0x4b491fb134f7ff2a509aa608,16,35),(0x2fa15ad2e08657f743c20d38,16,46),(0xd1e5b1521160b59d68c7248,16,53),(0x630baadfa2478769d68af48,16,55),(0x744941d86464c0e8b9c9320,17,46),(0x66fffbac25b8b852e74173c,17,55),(0x1167799379c7ccbc9b65ff04,17,56),(0xb0397403ab8ab29af397f94,17,60),(0x14a951a8c02b9976b34d7828,17,63),(0x3414bb5c85814d80c32e6474,17,67),(0x11ddd7ad4c0be4ba3bd32c04,18,46),(0x795f4df51a306308247f1fc,18,55),(0xc06a578109b7807badbb80,19,46),(0x2cea8ba37e6412615c0893c,19,55),(0x102fd7c886898bd4bb363d80,20,59),(0x17c95c0d78b91ebefb7d95ec,20,64),(0xb7f7dd82f0a7a990a137b2,21,39),(0x5f621990ede3ea0427e4b468,22,67),(0x4b8027ac22a98d8aee3fe2c,23,64),(0x18ec7f60207269f4d5868bec,24,51),(0x1c73adfd286047244584258c,24,53),(0x153998fda18a8ff42b24f0d4,25,43),(0x694f3a6a3fea974a4c79260,25,53),(0x1af3e1ad6a1ad6cded0bdcb8,25,64),(0x27940623ed3376283e126aa0,26,55),(0x780a59e5804347fa4230700,26,67),(0x163fae9a4b24d8cd7f33a944,28,46),(0xd5ef81bc2c3e0faf9ba8390,28,59),(0xda8bbac03a26c6bb94e4c10,29,29),(0x27e0533316455e1f2d6c702,29,39),(0xee3e49a095a057e569d95c8,29,44),(0x2070edd601a6dded20f50bc,29,46),(0x20f3a70009072526d6f095e0,29,63),(0xc485c1c9035d18e701640f0,30,62),(0x361d4409ef0c5ce121b170,32,39),(0xa375a3d151fa600c109eb4,32,51),(0x16dac340c70a3917efadae6,33,39),(0x39892daf05f2e4815ea5be94,33,46),(0x48dbb4168e13322002dc48a0,33,55),(0x3cfe9a40b7694799c0450334,33,67),(0xe9d5c8768fceb2b1c9344,35,40),(0x19aa94d05ed64e714e9ef4,36,40),(0x1ff2b9df407e8ada96c9f9,38,39),(0x3ecfdaa9f9299f5b86bce08,38,67),(0x4e47f0cf8e38feb5aa5135,39,39),(0x63e3f03e0ceee3c81aa351f,39,43),(0x4b75b026b1faaa9c43b9c61,39,44),(0x332d97084381672ca6e6858,39,45),(0x7865a974a67a486766f4523,39,48),(0x561d8de378ced463882418e,39,55),(0x7b121a997d0c8bd795935c6,39,58),(0x3d880743da1de8670a95639,39,60),(0x444602ca0eca7bfd33c0224,40,43),(0xae016c852b8341a5a455ce,40,48),(0x163922cab4dc92b25ce1590,41,43),(0x1096206f1bb9b524d75049fe,41,53),(0x6b98379b9ebd5522fd97fec,41,55),(0x2ae22cb8ebd6b2db30282ee,42,46),(0xf923e2e543b77518102ce9c,43,57),(0xac9de42543ffce1b8c00470,43,59),(0x823278a90f9fe42314a1274,47,59),(0x2b97ab001eb95387f9d55eb0,48,48),(0x27e47eee4c86529a8b6d2da0,48,59),(0x1bb229626cb626165fcbd898,53,59),(0x643a8e7a27f5eb6205abe60,56,56),(0x646a571bd3099908bf62d7f0,58,60),(0x3756d0c08490c530a6f85f2c,60,66),(0x18f81bd70df76d31e7dffa4,64,64)]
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
theorem conclusion : AffineWireTree.Solves t13428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13428

namespace W113Vega13.C00.N13429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x34b6408b67cb6b3758c,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0137013306013402]⟩,⟨2,0x2d7e14c71e2b013e4e5e2,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x16adc909b26ccc2c3b1d6,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0x9c441b868d5aaf65ff38,0x110101020011,[.raw 2 0x35ddff5 8 0x13f022404013602]⟩,⟨2,0xdff5508c370f464a924,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040132020304]⟩,⟨2,0xdcea1ec4ff32bb259e02,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1390201370206020306]⟩,⟨2,0x15f1977de37cacd128fb0,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x14bf6222bc5a8a8ab5ef8,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013d0137013306]⟩,⟨2,0x455eac38c7bcaee54daf4,0x2110010000111,[.raw 2 0x35f7fd5 12 0x142013d0137060143020304]⟩,⟨2,0xf467385c8bd7121dbd7c,0x2110010001111,[.raw 2 0x35f7f55 6 0x14102014302]⟩,⟨2,0x2644bfd2d6b3cbc3d2342,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0xcc1269d82286da1fc994,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02013f0224020306]⟩,⟨2,0x13fecff257fbe11c5bc42,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f022404]⟩,⟨2,0x257c9d3590e454d86a7a,0x1001210101100,[.raw 2 0x1f7775f 8 0x13e02013f022404]⟩,⟨2,0x95a9c0395ac58261837a,0x1020110101100,[.raw 2 0x1fd775f 12 0x1400130012e022308013f02]⟩,⟨2,0xedde0ea0953b0a58a258,0x110201011011,[.raw 2 0x35fdd75 10 0x13f0224020306014002]⟩,⟨2,0x1807d840f80e784ec091e,0x121001010011,[.raw 2 0x377ddf5 12 0x13f0201400130012e022308]⟩,⟨2,0x28c4d141e321028a326e,0x111001020011,[.raw 2 0x357dff5 8 0x13f020136022404]⟩,⟨2,0x1479ee0a84432cb8561e,0x100101211001,[.raw 2 0x37ddd7d 16 0x13b0137013504030801370136012b06]⟩,⟨2,0xc6b07ff9f306c4bc1e46,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13502053f053b0a370536053205300a22041e0218041014031917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13429.length) := [(0x626dd074ca0a5a660d82,3,40),(0x82982c061ca8541c30c2,3,41),(0x9286bd13d7450004cc956,3,59),(0x33a4417d2165fa1e929ec,13,55),(0x756456dece2096680608e,14,55),(0x19e3d00373458dd9bb3fa0,16,35),(0x4fff1e1899e08992d70de,16,66),(0x6608216185ddb4f152a1c,18,46),(0x11ce575356c496e4f4440,19,55),(0x9dde825ef0345c07bfc8,19,63),(0x471defc6235313102a490,22,50),(0x90ecdf6d96b16f266bc8,22,59),(0x3d094f98d6afd266b4e54,25,46),(0x2d87989828ab8a94d15be,25,53),(0x81a056d7a81559cfd386,28,50),(0x1f6dc51229b481c2161c6,28,55),(0x4e4de0cf05e147e434cc4,29,50),(0x631be32341003b05fa08,31,46),(0x5ccd21bcfcbdfa0fc86a,32,47),(0x1ba122b1fbbcffbb25058,32,55),(0x777e3fe08e5d57dd88d24,33,55),(0x1d92765cd8c05198cdbfd0,35,43),(0x124442717eba2a30f1fc32,35,47),(0x1fffaf9c8510657c35a056,35,57),(0x635a4a648811968676f2,35,66),(0x8f72d51d87c0fbff137,39,39),(0x19bb0b9ce0b6091600fe,39,43),(0x3af1f93993c06490e6a2,39,45),(0x130fcd6825489e56e8f6c,39,48),(0xec693eed1a291a3072a5,39,51),(0x1fd1b7348e07765a18072,39,58),(0x13037e05a45ac878a3951,39,60),(0xec9a613394eb8cd61117,39,61),(0x3561c00a50ffc6614e9,40,48),(0x13801b1cc55d8c9b6bdf,40,55),(0x720ae499b9494076e28e,41,55),(0xcad137e923a404ddb0975,43,43),(0x5958733a0988b838d6042,43,48),(0x16cf7967d4977a2d88b65e,43,59),(0x1f3e04fef5d0a84c15763,45,55),(0x105622b4318616d16f4bc7,46,48),(0x7e4ed1e6cd087e4832583,46,49),(0x14e140b29f15bdedf6d51c,46,51),(0x510cc06c79d748ccd4666,46,60),(0x42d34980434308578be7d,46,66),(0x175da5380b0b821ee06e2,47,59),(0x9b4b103349dc88e3fba6,47,67),(0x6f72303b732b1a1008e92,48,48),(0x2c9388375732721919f02,48,50),(0x6a188a8eb51648773cb82,48,52),(0x5efbbec976864864cb250,48,57),(0x517f06a59a485d9d82c4e,48,64),(0x37beb4381c06cbb2b95f9,48,66),(0xea58887a7d6d054144bd4,50,51),(0x434317c867a6eecde033b,51,59),(0x12700f0d27ae2b761a1b,51,61),(0x79a999501f84c34281f0e,52,53),(0x5a6490e0e31a9a9154eca,53,57),(0x76c872a7443dcca555175,53,59),(0xda1d5c3156a6d984f68e8,53,60),(0x1406b3294e1ef56ecfdafb,53,61),(0x41a14022b5a8cd00ee34c,55,66),(0x67cd4bc4faca34f5f6c1d,56,63),(0x62c2f6a0eac9675347bd6,57,57),(0xa96bc27167a0cf363fd98,58,66),(0xb16722e3c7767cbf60c1d,60,60),(0xd9349d4bca032c292d5e0,60,66),(0xd98b1c2aba2f162942732,61,63),(0xccd111630ef65615f93c,62,67),(0x1163b46b6d43f6bf9e6749,63,63),(0x223dcc22d3483f0dc58a6c,63,65),(0x1369b7d6eb2397eddbd3a1,65,66)]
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
theorem conclusion : AffineWireTree.Solves t13429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13429

namespace W113Vega13.C00.N13430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10f767762aeadc76b2,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0137013306013402]⟩,⟨2,0x1c85d28c64c781d86e,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0x8a3551d6aaac74bee,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013902]⟩,⟨2,0x1ae2136a820656a168,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x96dd20fa835e294ec,0x110101020011,[.raw 2 0x35ddff5 8 0x13f022404013602]⟩,⟨2,0x191697c50d3c96aba0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x53d3ff17cc155a06e4,0x2110010001111,[.raw 2 0x35f7f55 13 0x14102014201400135012e0209]⟩,⟨2,0x3886296cdd1c01fc6e,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020133020104]⟩,⟨2,0x7564a203212026afe,0x110201010011,[.raw 2 0x35fddf5 8 0x13f022404013e02]⟩,⟨2,0x3fdd3f5d357cfb922,0x1020110101100,[.raw 2 0x1fd775f 12 0x1400130012e022308013f02]⟩,⟨2,0x99b4be00ce296e4a2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f022404]⟩,⟨2,0x22c593125eae55ec,0x100101211001,[.raw 2 0x37ddd7d 16 0x13b0137013504030801370136012b06]⟩,⟨2,0x19071d7b07f35aabae,0x121001010011,[.raw 2 0x377ddf5 12 0x13f0201400130012e022308]⟩,⟨2,0x1f912edd4c36a4410,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13502053b0f370a36053405320530041e021d041014031915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13430.length) := [(0x8e5f1bd70f07438c34,3,32),(0x344667b1e8974528e2,3,38),(0x1cd98a8329be41c91bc,3,50),(0xebbf2d3fe0bde80d94,3,58),(0x197e345f0d851d93e6,14,60),(0xfe67e3a9578274004,14,65),(0x7105dddf6b5a4f85e0,16,35),(0xf201a7b32a073f7f2,16,51),(0xc03ad2b102d1f232a,18,46),(0x1755081481727a9dc0,18,55),(0x59a3678ccb32678eac,25,46),(0x3078e33cd5fa920894,25,55),(0x119b9ad442a0ec7012,26,46),(0x607a886b4cbc794fd2,26,55),(0x246357097b8b7f5eec,29,63),(0x5573077f2f0a787e8,29,66),(0x18a29d277fd5bcda2a,31,46),(0xa2a35173073e6bafa8,32,55),(0x3ef5b13d89f38b92e6,33,55),(0x1c4725e9dc6e1cdd214,35,36),(0x302a94f9034808f9bd2,35,43),(0xefa09259aa982e1c00,35,47),(0x1ff5e8ad1afacfdab5c,35,52),(0x296ef9993dab470d308,35,57),(0x586ba60b1767b13ab6,35,59),(0x1248af0fda730b3eb26,35,65),(0xf3afa9b2ca9e5a32a,36,43),(0x119681e89bb403bfdf,39,43),(0xc861830b79fc2c419,39,45),(0x2fe1112e7b9edaa97,39,48),(0x701bb402c7b31d200,39,51),(0x14e22bd29c069db137,39,58),(0xa01253e87c23da0c3,39,60),(0x38630ea63863460c5,40,55),(0x3e4aac09d7315c6ef,42,55),(0x13aa3732c12a4ef0f8,43,45),(0x16f2e5e96699b44b798,43,48),(0xc5250103a6acd52a95,43,59),(0x2bb51d2b67382b1a74,43,60),(0xcf04f0b1b65da956c,43,65),(0x647371ecf196eda7c9,45,55),(0x92cf86902d99b7dd20,46,48),(0x2129f51d81b3857eff,46,49),(0x1df6a706f1bff7ef90a,46,51),(0x14bb170a0a31dfe0aea,46,52),(0x4f78049f817b23ca86,46,59),(0x10addb85bc390ffa356,46,60),(0x6685ebd16e000d6421,46,65),(0xae588e47df24b4f9c,47,57),(0x31f54c2f171f4ca8dc,47,58),(0x55e2bc0181aa90185d,48,48),(0x6bf806af802b239be9,48,50),(0xf7bf2dafcc8331b610,48,57),(0xfe3973e5def97c735a,48,59),(0x13f70bde37caa99439,48,62),(0x85c6ca79f122f46f6a,48,64),(0x7b0bb30fb587217114,50,50),(0xf4f228b1ba8c5a5a8d,50,51),(0x4f9758f74f9c0a3381,50,63),(0x308276a9c29d1dcf4e,51,66),(0x55c803552a9e9a080a,52,57),(0x899802c2381fdccab0,53,55),(0x779f9af71519996c04,53,57),(0x109224d5a8cfe2a0b7f,53,59),(0x1503813252a079a22f,53,60),(0x24f145b8a6369dc2559,53,61),(0x7584cd999b7fdb9fda,53,66),(0x5fdd4d4e2dcd24624b,55,57),(0x381b76c60561c7694b,55,59),(0x14ceab1e7b4bcdbf342,55,65),(0x57857aa52cb1555df9,58,60),(0x8e4596c59b2141c5c,58,65),(0x666cc26638a64dfc3,59,66),(0xf492e3a7c40fae5489,63,63),(0x20cda3a0991e6a1d9ee,63,65),(0x41a847f6a51f2c5cf3,64,66),(0xa578d67982f4b0708f,65,65),(0x893d39a68e7275f574,66,66)]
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
theorem conclusion : AffineWireTree.Solves t13430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13430

namespace W113Vega13.C00.N13431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3216ae6ab35fa75f46,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0137013306013402]⟩,⟨2,0x1870e7bc92f2af420be,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0xd20762c095e743cddc,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0137013306013602]⟩,⟨2,0x28fa95fdac6288bbea6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x187b0af2cb66addffe4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x23a3e1bce07dfae94f2,0x110101001211,[.raw 2 0x35ddf75 10 0x13c0133013206013a02]⟩,⟨2,0x30cbbbcbb909ea0d936,0x110101020011,[.raw 2 0x35ddff5 8 0x13f022404013602]⟩,⟨2,0x10dc9c09e5a43baa19c,0x1001010110200,[.raw 2 0x1f775ff 10 0x13a02013c0133013206]⟩,⟨2,0x28b6785cc3ac59aa652,0x1102110000,[.raw 2 0x3f5f5ff 10 0x14102012d020c020306]⟩,⟨2,0x2ee3935a4b4bc0c53a6,0x1101210000,[.raw 2 0x3f5ddff 12 0x1410201300223020c020b08]⟩,⟨2,0x414bc89e5514022596,0x1102111000,[.raw 2 0x3f5f57f 10 0x141020304012d020c04]⟩,⟨2,0x1de0a0a39fe6999512e,0x1101211000,[.raw 2 0x3f5dd7f 12 0x141020304012d0222020c06]⟩,⟨2,0x2679a27e94cb004eed2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1400130012e022308013f02]⟩,⟨2,0x136bd16421dc6d4a10c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f022404]⟩,⟨2,0x1052f4935df56d63800,0x1001102111000,[.raw 2 0x1f5f57f 33 0x1b441053e413d413c0182350f33502f732e07271218061702e803038619012d02]⟩,⟨2,0x21b0b62228c40420518,0x1001010210001,[.raw 2 0x1f77dfd 29 0x139020a41283c0a372333052e022764230221081f0a1e0e1d0a035a19]⟩,⟨2,0x2d246445540830d82e4,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x13434388dacca498e58,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,0xb64cf616db20417a96,0x110012000111,[.raw 2 0x35f7fd5 33 0x12d0201b441053e413d413c0182350f33502f732e07271218061702e803038619]⟩,⟨2,0x10c15c69887f2e22330,0x121001010011,[.raw 2 0x377ddf5 12 0x13f0201400130012e022308]⟩,⟨2,0x8085c7e29c8bb0aec8,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06014102]⟩,⟨2,0xd11e2db100b575f1ac,0x1201110000,[.raw 2 0x3f7d5ff 10 0x141020130020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13431.length) := [(0x6b09234d9096d95cc0,3,38),(0x72a23452d8689ee88a2,15,55),(0x1325e9b0bb53a742c190,16,35),(0xbdb97c0f5cec01ec0c,16,48),(0x15fb5e611d736e1dc3e,18,46),(0x26bb4530faf8539f6a2,18,58),(0x21e965990d575d9afbc,20,35),(0x34acde0d5ab8b17d1f4,22,59),(0xcfa3841181257cfa510,23,46),(0xd4d75debc4b4e8cf0,23,55),(0x10fd4fd0bb2eb33c5aac,24,35),(0xfb2a085445e04a2db2,24,46),(0x64b8acb0208e7d1590e,25,55),(0x1d65f928b317c075ba40,29,35),(0x27ca1451b3ed82551f6,29,46),(0x5733d10512840160790,29,51),(0x2d570084e44336eeffe,32,47),(0x2c695057b65db346ece,32,55),(0x14766b15db0b5607736,33,46),(0x766bb20750dbbc4e82,35,39),(0x59dae3afc0bdae9359c8,35,47),(0x121f2ac9e86560d7e8a2,35,57),(0x20a0810a3228d8a3d098,35,64),(0x147f55c9893c34bb54c0,36,48),(0x837c95a317da2ba2f2,39,45),(0x20575583faf2813a3f,39,46),(0x800ee3ff9ddd5292ed,39,48),(0x232186493e8f374e8e,39,51),(0xbd4b8dfd4064ffc714,39,54),(0xd31ff104b2aff82f77,39,58),(0xd9b4119a56dedcfa18,39,65),(0xb973a73bb085e09971,40,46),(0x1561a8bffbae534978,40,48),(0x118fe46b516d4a09c23,40,55),(0x217b710d1676c3f80a,40,65),(0x409319cd74da2e7389,42,46),(0x35c00fd6fce983f92b8,45,47),(0x8ce63f2265e3b588dfa,45,50),(0x1aa07a841739da5564c,46,46),(0x35f6037c02b792267e9,46,47),(0xf5b8d460c8f7601a75c,46,51),(0x223ffbada6e8f7707857,46,60),(0x1291ddeec43f12356c5,46,65),(0xf7515a417a931e87be3,47,48),(0xdbf6bbfcc897f196bf3,47,58),(0x880819bcb76e54cc36d,47,59),(0x986cd134ab0eb11bc35,47,60),(0x8d3c1f3cd8a8d26c6a0,48,51),(0x8ca279dad530186367c,48,55),(0x4870e1e3b2cbb0f71cc,48,59),(0x2def1f5d9101513f0ac,48,64),(0xa433c4f067d766523db,49,58),(0x356bd6c706ec86497e7,50,65),(0x77b04af60848a144cbd,51,59),(0xe1e4957b572f25815a,51,61),(0x670a564b5d7dd8ff737,51,64),(0x48e194c5c0a71f8bc61,51,65),(0xf0940a1baeca47e6319,52,52),(0x15ecf29cb88ffd51fc61,52,57),(0x11b28104d8eecbd5b4f2,53,60),(0xb5811039385c5038e04,53,61),(0xcbf38f93a0accb75278,54,56),(0x1d8f2a840687d9092cf8,55,60),(0xcc210d0515996cafeae,56,56),(0x1f9c378154ef05d32b7,56,63),(0x20ad500b0a66c405fd8,57,57),(0xedfaa4ccef7de0af8c2,59,65),(0x79e958ff7178cf9758e,61,63),(0x1e36a245863ae5ea8147,63,63),(0x21d3eb3fbafca1c3690e,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13431

namespace W113Vega13.C00.N13432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x38ca7,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3f053c053b053a0530052e0220021a02190218020f1917013202]⟩,⟨2,0x22563,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,2138,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040132020304]⟩,⟨2,0x32c89,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0137013306013402]⟩,⟨2,93035,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,44980,0x1001010110200,[.raw 2 0x1f775ff 10 0x13a02013c0133013206]⟩,⟨2,99264,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,19950,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013d0137013306]⟩,⟨2,49175,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,27453,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,12126,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,33784,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013f02]⟩,⟨2,11783,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013f02]⟩,⟨2,25047,0x1011010201110,[.raw 2 0x1d77f57 18 0x1370136012b020308013b01370135020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13432.length) := [(1371,0,0),(858,0,1),(1627,0,2),(1366,0,3),(2786,0,4),(1196,0,5),(1548,0,6),(1273,0,7),(2012,0,8),(1906,0,9),(936,0,10),(1543,0,11),(717,0,12),(914,1,1),(1693,1,2),(1764,1,3),(1232,1,4),(1850,1,5),(2108,1,6),(2051,1,7),(1490,1,8),(2122,1,9),(1914,1,10),(2001,1,11),(1655,1,12),(0x346df,1,51),(0x103329,1,53),(0x19f26f,1,58),(1020,2,2),(1791,2,3),(1422,2,4),(1617,2,5),(1644,2,6),(1535,2,7),(1984,2,8),(1645,2,9),(1568,2,10),(1805,2,11),(1799,2,12),(0x41c30d,2,55),(899,3,3),(1369,3,4),(1746,3,5),(1764,3,6),(1758,3,7),(1810,3,8),(1740,3,9),(1778,3,10),(1799,3,11),(1764,3,12),(0x4d18e,3,13),(0x14a0b3,3,26),(0x1a47a8,3,33),(0x26dc5,3,38),(0x10d1f4,3,44),(0xa4ecc,3,45),(0x5e3a6,3,58),(0x137389,3,59),(1557,4,4),(1675,4,5),(1006,4,6),(1148,4,7),(1454,4,8),(1258,4,9),(1068,4,10),(1247,4,11),(1598,4,12),(1057,5,5),(1521,5,6),(1792,5,7),(1445,5,8),(1574,5,9),(1787,5,10),(1690,5,11),(2108,5,12),(992,6,6),(1884,6,7),(1576,6,8),(1650,6,9),(2156,6,10),(1711,6,11),(1886,6,12),(0x133ea3,6,55),(998,7,7),(1422,7,8),(1699,7,9),(2130,7,10),(1741,7,11),(1928,7,12),(1203,8,8),(1558,8,9),(1548,8,10),(1637,8,11),(1456,8,12),(664,9,9),(2068,9,10),(1537,9,11),(2107,9,12),(0x592f3,9,60),(1045,10,10),(1911,10,11),(1600,10,12),(845,11,11),(2025,11,12),(896,12,12),(0x24749,14,43),(0x52994,14,51),(0x20a93,15,46),(89608,15,63),(0x4e8e8,22,60),(0x2ca4c,24,29),(0xad27b,24,63),(0x2cb70,25,53),(52694,26,46),(0xc8b74,26,55),(0x34a59,29,29),(0x83931,29,32),(5500,29,44),(0x2ff85,29,53),(0x8319b,29,63),(0x48a8c,32,46),(0x26d1c,32,47),(0x3f432,32,50),(0x5ec2c,32,53),(0x891a7,32,55),(0x18c40a,32,63),(0x6576d,33,46),(3273,33,55),(50491,33,63),(0x3f374,34,46),(0x1ad91c,35,43),(0x233048,35,46),(0x126aa0,35,47),(0x13a10b,35,50),(0x39b386,35,52),(0x38676,35,53),(284,39,39),(8026,39,51),(1221,39,53),(0x6658c,43,51),(0xd0605,44,55),(0xe775b,45,55),(0x3783d,46,51),(0x2bccb,46,53),(14483,46,56),(0xf6c35,46,57),(0x2a7d7,46,58),(0x143084,46,60),(90775,47,58),(0x75f12,48,63),(0xbf0d3,50,54),(27259,51,51),(27774,51,60),(0x4944a,51,63),(0x14d649,53,54),(0x5b65b,53,58),(0xeb5ea,53,59),(0xe49f9,53,60),(80657,53,61),(11455,55,58),(99183,55,60),(0x2260c,55,63),(0x44945,56,63),(0x6ae1e,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(757,![0,10,40,0,-7,-17,15,-15,-14,6,-18,23,25]),(95,![39,24,-6,0,-6,-9,-17,-10,-10,-40,18,-20,31]),(859,![35,-25,18,0,15,-14,-17,-24,40,-5,-28,-6,-19]),(1652,![22,8,-4,0,-40,-38,33,9,15,10,24,2,-27])]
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
theorem conclusion : AffineWireTree.Solves t13432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13432

namespace W113Vega13.C00.N13435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x210859a803888aab5a04,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x66ea011982ce70e1d98,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x591f00245ba38af56ec,0x110101001211,[.raw 2 0x35ddf75 10 0x13c0133013206013a02]⟩,⟨2,0xa048f8f2f1bf3084f6a,0x110101021001,[.raw 2 0x35ddf7d 23 0x13f013d013b01350130012e0203020f013c013a013206]⟩,⟨2,0x64a83e0e2ba4ccc40cc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x44d0487eb067a50d00e,0x120101011001,[.raw 2 0x37ddd7d 23 0x13f013d013b01350130012e0203020f01370136012b06]⟩,⟨2,0x1695b3e32983d9689ef2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013f022404]⟩,⟨2,0x2021afd2eca5458df22,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02013f0224020306]⟩,⟨2,0x101c72c447a19ba37acc,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x981570943db10c4d938,0x110110201110,[.raw 2 0x35d7f57 29 0x53f0a3d0a3c053b0537053605340f320530041e021804101919013502]⟩,⟨2,0x5a5abedf9d4b6e91b40,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02143f193d0a3c053b05390536053004200218040f2315]⟩,⟨2,0xa4e83b0a3986e463688,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d0136012b022408013f02]⟩,⟨2,0x235ab78b2dbde8f893c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13435.length) := [(0x1ab9058b0b2077ff878,3,20),(0x1da3c71546ea5375b828,3,24),(0xf37532745db1170c7f2,3,38),(0x60e0441f81c030d30330,3,46),(0x7383e5ce8d1c9c383d02,3,48),(0x2c685b37877903325322,3,58),(0x1b2b55c79a8946e85c434,3,62),(0x266c63bee370741ed408,14,60),(0x16168646675dd1bcccc8,14,62),(0x29627e460a073750a88c,16,61),(0x168217ac5b1feb6e5eac,17,60),(0x1ad7806640aec78e8afc,18,46),(0xdc529db6b931a9a47b4,19,63),(0x1808b138288c0f67253c,20,61),(0x3c2a44e289b86339c0,21,39),(0xd36e1750364200164,22,39),(0xfd1818fa98fde5705e4,22,46),(0x2ac90c9d2695642a9e4c,23,61),(0x13ffd93acbf3c06d0cc,24,39),(0x381205b8a21c5d0ea0,24,43),(0xa8cf8af681d7a6f85bc,24,53),(0x2289c5ca5e76b489f1a0,24,61),(0x12f587249f24126ee090,25,46),(0x6f094ea47f2183dc69c,25,53),(0xfe04280bbec896ea02,26,39),(0xd0d2f94bc62a54368c,28,39),(0x4a808a807310a7ebb80,28,46),(0x2854cf77ebeae3db2940,29,46),(0x2140e566d896f2d08134,29,51),(0x125c534a9d5d367bc68,30,39),(0x1ddf76d3067a42e19128,30,46),(0x2c91c5dab38056abb52e,31,61),(0x1f8a2337db2ff4583a,32,43),(0x219e5861fcd601270a8,32,60),(0x5bf22a0c238e41f2d4c0,33,61),(0x290cbc8485424c50cdd2c,35,57),(0x7e98895bdc90829de338,35,60),(0x62d8c2a7793d3d4d9b14,36,53),(0x535c47986ce64f1b7aec,36,58),(0x2be213f1480624123b,38,43),(0x18d1a64a500d34cc42,39,40),(0x39ced56bc82be240fb,39,42),(0x75d0039f2f8e27896a2,39,45),(0x1f4d4ece3c36369b5cd,39,49),(0x9a6cfb57e3d01bc2022,39,58),(0xec17c4b10221dab05e,39,59),(0x2a02fa565a6f43beb42,39,61),(0x16061b5885b42dedea3,41,61),(0x3bd86756236cd77c1517,43,43),(0x1c1b2a26c7628df3714c,43,46),(0x3d53b641f14f05c7ff,43,51),(0x77573cebc24d2ec6c43f,43,53),(0x3bd86756236cd77c1517,43,59),(0x37c9e33587c437b0606,44,60),(0x507855e17917074f2da,45,47),(0x646d33533755061af424,45,60),(0x6246b189e9d13079398c,45,62),(0x250f7270989d4ae57cba,46,46),(0x4555f3e22291c6ed3bcc,46,47),(0x3690b68c478971a2e120,46,60),(0x3e948254fd9718ccaf2c,46,61),(0xd906099d3be7810e2c4,47,53),(0x81557a29c037d259a9a8,47,58),(0xc80ecec936086a06b04,47,63),(0xc8c0a04ad9f7a256c645,50,63),(0x30f8717f72ea4a694f1c,51,51),(0xd767f9d63ca1c71941e,51,62),(0x71c9a09fda7484f4e530,53,55),(0x202308cc31cb6e9d8ee6,53,57),(0x7719e935805bdfc0fc40,53,59),(0x886addef9c34566fc4d4,54,62),(0x3b37a8b21dd146f007f5,55,63),(0x40d46e195bdb3f832706,58,59),(0x18c8c3af61c706a49ae2,59,63),(0x51bda22af1a98ab67b80,60,60),(0x98dd55f1b006540be69,60,61),(0x5bfbbc08b9526eebe51f,60,63),(0x2791abe1d87303d51cf0,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13435

namespace W113Vega13.C00.N13436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x67ee27791e62b49e8d84,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040132020304]⟩,⟨2,0x2b0f3a2e07bce8b577100,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3f053c053b053a0530052e0220021a02190218020f1917013202]⟩,⟨2,0xf3a93c7c177e401e2f9a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0xa1de68e4004c322deafa,0x1001010110200,[.raw 2 0x1f775ff 10 0x13a02013c0133013206]⟩,⟨2,0x35f7891d6123f6f88e7c2,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x523351bcb99b554f1cf6,0x110101001102,[.raw 2 0x35ddf5f 10 0x13302013c0139013206]⟩,⟨2,0xb6bc81fe799f827f21e8,0x110101001201,[.raw 2 0x35ddf7d 10 0x13302013c013a013206]⟩,⟨2,0x6815b97c3637d715ce00,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x24a7dd67b3db6f5c22684,0x1000210101100,[.raw 2 0x1ff775f 22 0x13f02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b526828fde44a029bcda,0x1001010211011,[.raw 2 0x1f77d75 14 0x13c0134013206013d012c012b06]⟩,⟨2,0xdb335652ea506b2adab0,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,0x4b5f2e0a7f898a189e00,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0xb6cbfd3e7294bfd32e,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x671ec3fb9b97e81e021a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013d020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13436.length) := [(0x17ab40987ff9b9484b1c18,3,14),(0x73ec9aeae826f239ae9cc,3,15),(0xb374e786b5c1612e6c00,3,17),(0x1fed7279cf30280573214,3,31),(0x8882212b216185cb9d71c,3,33),(0xcaef6ac7e7e751fb70d50,13,35),(0x150ecb3264a75d77c7874,13,53),(0x1edb5a3b275fd3750dc1e,13,60),(0x149998647875d7b0f1128,14,14),(0xcfee089cb2151fffd4cc,14,49),(0x5f83af0f2cb40157d2d4,14,60),(0x1595e8c833121673b4eda,15,53),(0x14d49ca1299f6114d5a38,15,60),(0x239f5c7079d724969a268,17,60),(0x15165bbf42118ea7f7a1a,19,54),(0x40237b8a8f218f47f42e,19,60),(0x1a2c02cbd52789746ae96,20,60),(0x622ad9cdb95fda4e83614,25,35),(0x18acdfd5b8fdca2995400,25,43),(0x12118940d80929b40b4d0,25,46),(0x4a6bbda60aa8211ce970,25,53),(0x977cfa9ca6cd528858d68,26,61),(0x16f21c288c09eebb37fa4,28,61),(0x2832ae3c3051e9894c2e0,29,29),(0x6003fd330b941c0ff7864,29,32),(0xfd97a09f0d9a9094e9e,29,39),(0x1aeb22ba9b43682d5d000,29,44),(0x87377863f7db44c0293f6,29,51),(0xd855fc64aad13551e0f0,29,60),(0xc7141208e9986d0ee21a,30,53),(0x827b2e0da71b2972dfd62,30,61),(0x57bc05a4ddaf305a1061e,31,63),(0x59ba73c35ae0b0973600,32,43),(0x368f5504efda78fd15012,32,46),(0x37c30fbd44ca0e2930abc,32,53),(0x10d27b92afc1b4ddfdda,32,55),(0x175947e70dc027a467db6,32,61),(0xba01f205a67f48527f0c0,32,63),(0x2e659fe541ecde4fe1b52,33,60),(0x9ada68de3c8251e0ab1d2,33,61),(0x10142c1d2d0bfb34d4f06e,35,46),(0x234a7cac70f2de4d80d6d2,35,57),(0xbeb8c7626f094889994d,38,61),(0x7fbbe64fe37abb561d24,38,63),(0x3754a67698cfa70fe59,39,39),(0x3805fd2d67021a74f6ee,39,44),(0x6e5c90161c29f1986405,39,45),(0x2613e60654d52a56b8ee,39,48),(0x957e840fce09e0ce1917,39,50),(0x920c5a6d9b2c655b38b0,39,51),(0x1c1804fd503f37e56639,39,55),(0xd320cc64f222ed3b4fb6,39,58),(0x21dbe4c44dd291b41164,39,61),(0x350753c6ff6ce28f39d7,40,63),(0x477595affc95e56df7bb,41,53),(0x49444fab949ba451e2ff,42,60),(0x1f0af2d6f4fee23fe28e3,45,62),(0x57abff7527618ba4c9f1e,46,46),(0xe05221686331b97a0700,46,48),(0x7c253d01fc52c75fb6d6d,46,52),(0xb4ee9bb7326c933bc16fb,46,54),(0x1ac12c7841ccacb1a5568,46,60),(0x41a749efd2db1f9cb492e,46,63),(0xb8b793b0ba71288419d10,47,54),(0x4c20ca86358fcc3dbdc6d,47,58),(0xb66bbf5730c9b2702868,48,53),(0x21a5eb6942144238b4400,48,63),(0x59f0fd5f87c4551931468,51,51),(0x32e900da0e68c65a6401c,51,62),(0x361259779264b7a57f7b1,51,63),(0x6fd871c692261e60994f5,53,55),(0x4916eb8bc187148ef7a68,53,59),(0xb80fd4381475f215de006,54,55),(0x34ea4ad2ddfca79ff8a67,55,58),(0x6a790555d17bec3d54519,60,60),(0x5c7e3282d1ae97ed6407e,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13436

namespace W113Vega13.C00.N13437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30d22,0x110101001211,[.raw 2 0x35ddf75 10 0x13c0133013206013a02]⟩,⟨2,0x2291d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,26843,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0133013206013902]⟩,⟨2,0x274e1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1c513,0x1102111000,[.raw 2 0x3f5f57f 10 0x13e020131012e012d06]⟩,⟨2,0x35e87,0x1001010110002,[.raw 2 0x1f775ff 10 0x13902013c0133013206]⟩,⟨2,4156,0x1110010200111,[.raw 2 0x15f7fd5 14 0x13701340131012e012d0a013e02]⟩,⟨2,22539,0x110110201100,[.raw 2 0x35d7f5f 31 0x5a3d1e3b233a1e341e321e30052e01270c1e0210080f7317013c0135013206]⟩,⟨2,81530,0x110110201110,[.raw 2 0x35d7f57 27 0x53e053b0f3705360a320530021e021a0410020f14031917013502]⟩,⟨2,25580,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13437.length) := [(6789,0,0),(12227,0,1),(13802,0,2),(12402,0,3),(11361,0,4),(11804,0,5),(13800,0,6),(11487,0,7),(13514,0,8),(12609,0,9),(11460,0,10),(12657,0,11),(12957,0,12),(6621,1,1),(12273,1,2),(12937,1,3),(13128,1,4),(12581,1,5),(11853,1,6),(12368,1,7),(11965,1,8),(13444,1,9),(13191,1,10),(13120,1,11),(12484,1,12),(0x8b617,1,43),(0x1e9732,1,58),(0x64962,1,61),(7046,2,2),(12434,2,3),(11243,2,4),(11572,2,5),(13924,2,6),(11273,2,7),(13650,2,8),(12697,2,9),(11306,2,10),(12669,2,11),(13019,2,12),(6414,3,3),(12891,3,4),(12536,3,5),(12152,3,6),(12351,3,7),(12290,3,8),(13079,3,9),(12882,3,10),(12889,3,11),(12497,3,12),(0x41de6,3,29),(6917,4,4),(13391,4,5),(11087,4,6),(13358,4,7),(11477,4,8),(12924,4,9),(13843,4,10),(12844,4,11),(12214,4,12),(6629,5,5),(11758,5,6),(13557,5,7),(11948,5,8),(12223,5,9),(13282,5,10),(12307,5,11),(12291,5,12),(7125,6,6),(11713,6,7),(13862,6,8),(12011,6,9),(11160,6,10),(12241,6,11),(12947,6,12),(7128,7,7),(11907,7,8),(11664,7,9),(13429,7,10),(11976,7,11),(12228,7,12),(0x95b75,7,60),(6789,8,8),(12129,8,9),(11442,8,10),(12289,8,11),(12837,8,12),(6948,9,9),(12957,9,10),(13430,9,11),(12554,9,12),(6918,10,10),(12769,10,11),(12191,10,12),(6540,11,11),(12566,11,12),(6356,12,12),(84105,13,60),(0x3f6f4,14,50),(85763,14,55),(0x1ee1d,15,46),(95578,16,58),(0x25eb5,16,60),(0x4e864,16,61),(0x28930,16,62),(69762,17,46),(0x3c4aa,18,46),(82384,18,48),(58551,20,46),(6610,20,60),(0x1fd32,21,46),(0x21972,22,46),(12524,24,46),(0x1d178,24,60),(0x156164,24,61),(3579,29,39),(0x187b2,29,59),(0x2c6e8,32,46),(8366,33,39),(0x1b02d,33,46),(0x4f684,33,47),(0x68025,33,55),(63404,35,39),(0x314e00,35,47),(0x66591,35,55),(0x5daca,35,57),(0x89806,36,62),(17676,39,43),(14235,39,48),(4493,39,54),(88633,39,58),(9612,39,61),(0x59f88,43,45),(0x88219,43,48),(0x7d0c1,43,50),(67209,43,54),(0xc031c,43,58),(0x8c6a3,43,59),(0x7e6ad,43,62),(0x33583,45,47),(0xc7a7f,45,55),(0xb499b,46,47),(0x8d564,46,51),(0x229c5,46,55),(0xefc9b,46,60),(0x78f69,47,48),(0x66a54,47,53),(0x149137,47,58),(0x85eed,47,61),(0xa64aa,47,62),(0x87221,48,51),(0x29d38,48,60),(0x37ad3,48,61),(19900,48,62),(0x28e9af,50,61),(0xdc366,53,55),(0x2c860,53,59),(0x4b3a5,55,58),(0x10899f,55,60),(0xbc26e,55,61),(0xdc123,55,62),(0xb80cb,57,57),(0xaa216,57,58),(0x13facd,57,60),(0x30683,57,61),(0xb3fff,57,62),(0x91e99,58,60),(0xa05ab,59,61),(0x8310e,59,62),(0x23422,60,62),(0xf4ea3,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(615,![33,-14,38,-7,-36,-23,40,-29,31,-5,-36,-3,11]),(559,![6,24,10,15,6,-14,-11,-32,-8,40,6,26,2])]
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
theorem conclusion : AffineWireTree.Solves t13437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13437

namespace W113Vega13.C00.N13439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4e4770d3995b155f36142,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013a02]⟩,⟨2,0x9a85990bfde915241060,0x110101021011,[.raw 2 0x35ddf75 27 0x53d053b05370a300a2e0a2414230221061d02191e031917013a02]⟩,⟨2,0x1bd6aaa3a93652539dcd6,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013902]⟩,⟨2,0x5eae863a2d167f16cdee4,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020133020104]⟩,⟨2,0x8966a3ef9cffd1d1813c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1390201370206020306]⟩,⟨2,0xe7d3c133153a4d9d7dee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1c0a95abe1d271fcd866,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x1b27c36a5696ed3c2156c,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x52312bccfa5e957dd8c8,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020133020104]⟩,⟨2,0x87ae4016537135527a6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1c414c4b9dfdba22776f4,0x1201001011011,[.raw 2 0x1f7dd75 12 0x13d02013c01370136022408]⟩,⟨2,0x675b00220bbaddc389ac,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x137cb875738c0fab960a2,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x12a7ba789dc0eed1fd9ac,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0xba951b6033f1e5d65694,0x110101201110,[.raw 2 0x35ddf57 10 0x1370206020306013902]⟩,⟨2,0x251d8d113431b06e8714,0x110110201110,[.raw 2 0x35d7f57 25 0x53b0f370a36053405320530041e021d041014031915013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13439.length) := [(0x2265b4e2fc545ff2119f0,13,53),(0xb887c27c660e4e76858a,13,61),(0x8131489478abeebbe6f88,14,48),(0x27a2fec6d1e80b88c25a,14,51),(0xa3482684c783b92194694,14,55),(0x110c7bb4fbd10b7202cb30,14,61),(0x46e538ca57eaea33361e8,15,55),(0xb9bfe402e9a7c1bb7610,16,46),(0x62321831eabc7543aa12,16,53),(0x1c565659ae6df0f3afbae,19,46),(0x604c4af4be84e75055908,21,43),(0x1f7508bfd8c0f3f40da3c,21,55),(0x9baf132847132d969a750,22,46),(0x445f611ca50e41678eec2,22,58),(0x1904a5986d98b1628afc8,23,46),(0xa56c8ae67e6e7bc6fc50,23,60),(0x10d8e8800b299f498b688,24,24),(0x614314a66260be83dd7e,24,39),(0x1ea37c09e07c8db31e1a,24,48),(0xec7c02ebc13b1b658e74,24,51),(0x89ab156140f6cf2f25b84,25,43),(0x92d3591fe23af6cba7c88,25,53),(0x1284ba2d6e997431a94e22,25,55),(0x515f34462c90eaf594426,25,60),(0xc379f4426f046cd9355f6,26,55),(0x68a006384ea6d54d4f38a,26,60),(0x109cd64f0299d8107c7de,28,46),(0x188d6f9ae82d1deef2dc0,29,29),(0xebe0181cf2457bdbd374,29,32),(0x332ac436278eeceae20a,29,39),(0x48a138ef6c00752be8b6a,29,44),(0x536d70f8ed83e6a0fd64c,29,51),(0x8ec1306feec0482dd394a,29,53),(0xb86a6e09fcd3f29747b8,29,59),(0x24e5e566a4533b3959fca,29,60),(0x537d353ffd6c1024e004,29,61),(0x1550578a9f7d5b68107c,30,46),(0xa16eab9bf35c424e9104,30,55),(0x3e05afa0dd199cac3c5ae,30,60),(0x84fc55c9a5d6fae32067e,31,43),(0x9f72a35e957711c3eb4b0,31,55),(0x5ad8bd7250c10b818c0da,31,60),(0x8d52e0b7e60d0e529aab6,32,55),(0x1d722c9c3deb09fb572c,32,61),(0x7fc2584916c4395933954,33,46),(0x23a8e5437b76113757236,33,53),(0x378c3c7e712f65a1cf762,33,55),(0x5003f46e6d98b05977e2c,33,61),(0x2ccba4da5bc5a25205a20c,35,57),(0x88c522c815336fd0dcc3,38,55),(0x25f6090ce18335d6a17a,39,43),(0xeb8cb480124abc6b7f2b,39,44),(0x5269d5cf8389e7c662e0,39,46),(0x6e0953d1c8e42243c391,39,58),(0xa134adae2f37a5cdda5,39,59),(0x1009b0a76ce54f5afdb93,39,60),(0xbd8d88cae24284b9c993,40,46),(0x97eb16671bce643f000,40,55),(0x6ac31a2af7b04a6e4cc,41,46),(0x32eae1a6258dd798e772,41,53),(0x209dd4bc33503c7f3893a,43,44),(0x3ff00d7b9803fe63635f9,43,45),(0x16b8467eadc3b824da048a,47,54),(0x7b58abb9fb51445d9db2a,47,58),(0x9d9b3c4a7cea59ac70139,48,51),(0x6537cc7aa3c23d2973d01,48,58),(0x8dfcf61ba8a56eb46802f,48,60),(0xbab618a9b7afe5636380b,51,51),(0x9e92b703c1ee6ae27983a,51,59),(0x508669e508c08d95325a2,52,52),(0x3da62dac012465083ca05,52,57),(0xb768344a304892497655a,53,59),(0xa382b1475fd2d2fdc0a4a,58,61),(0x2959f51a31b4a37bef442,59,59),(0x78be57de30e153d49c520,59,60),(0x10046ae8921283a8cff48,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13439

namespace W113Vega13.C00.N13441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2472b,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013a02]⟩,⟨2,87618,0x110101021001,[.raw 2 0x35ddf7d 10 0x13e022404013a020104]⟩,⟨2,0x1d124,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013902]⟩,⟨2,0x214d5,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,12399,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,15639,0x120101011001,[.raw 2 0x37ddd7d 12 0x13e02240401370136012b06]⟩,⟨2,2720,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104013e022404]⟩,⟨2,16287,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,7547,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02013e0224020106]⟩,⟨2,0x2c3e7,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020133020104]⟩,⟨2,41023,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b020f3e053d053b053823370f360f3405300a2e0421042002182819]⟩,⟨2,74803,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x22dbc,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13d020304013801350132020108]⟩,⟨2,5549,0x10110201110,[.raw 2 0x3dd7f57 14 0x13d020302010601380135013206]⟩,⟨2,4430,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,3211,0x110110201110,[.raw 2 0x35d7f57 25 0x53b0f370a36053405320530041e021d041014031915013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13441.length) := [(1509,0,0),(4707,0,1),(2733,0,2),(3184,0,3),(4474,0,4),(3551,0,5),(4344,0,6),(2607,0,7),(3440,0,8),(4629,0,9),(2389,0,10),(4625,0,11),(2530,0,12),(0x1d08b7,1,1),(4772,1,2),(4170,1,3),(2114,1,4),(2272,1,5),(3181,1,6),(3486,1,7),(4255,1,8),(2834,1,9),(4296,1,10),(2298,1,11),(3593,1,12),(0x5230f,1,14),(0x38b6f,1,35),(30879,1,49),(0x12e738,1,53),(0x8a12a,1,56),(1576,2,2),(3145,2,3),(4515,2,4),(3786,2,5),(4611,2,6),(2000,2,7),(3889,2,8),(5384,2,9),(1694,2,10),(4524,2,11),(2705,2,12),(0x78bcd,2,55),(1884,3,3),(3776,3,4),(3173,3,5),(3190,3,6),(3859,3,7),(3086,3,8),(3549,3,9),(3469,3,10),(4033,3,11),(3068,3,12),(0x2d566,3,43),(0x53649d,3,46),(0x1a4020,3,48),(0x5d8032,3,51),(0x7a2b85,3,58),(0x7377b,3,61),(1146,4,4),(2667,4,5),(2842,4,6),(3813,4,7),(3854,4,8),(2065,4,9),(4503,4,10),(2191,4,11),(4010,4,12),(1760,5,5),(2409,5,6),(4796,5,7),(3047,5,8),(1560,5,9),(4546,5,10),(2444,5,11),(4579,5,12),(2409,6,6),(2447,6,7),(5104,6,8),(3785,6,9),(2701,6,10),(2689,6,11),(2846,6,12),(0x1dc042,6,55),(1990,7,7),(1981,7,8),(3664,7,9),(4114,7,10),(3998,7,11),(3499,7,12),(2368,8,8),(4835,8,9),(1809,8,10),(3683,8,11),(2522,8,12),(1376,9,9),(3688,9,10),(2404,9,11),(3783,9,12),(1840,10,10),(4644,10,11),(3285,10,12),(1199,11,11),(3927,11,12),(10344,11,39),(2111,12,12),(3618,14,39),(980,15,39),(3893,16,39),(16534,24,39),(0x588be,24,46),(2532,24,55),(22593,25,53),(4686,29,39),(0x4fad5,29,46),(0x7a34a,29,51),(0x532fa,33,60),(0xfe388,35,36),(93846,35,43),(0x1e57be,35,47),(4717,35,59),(0x9e72c,36,46),(0x3362d,36,55),(0x19be7a,36,62),(18842,39,46),(13885,39,47),(17467,39,48),(4135,39,51),(12326,39,56),(1973,39,59),(41710,39,60),(0x2ca8f,43,44),(0xc6895,43,45),(0x3e887,43,62),(0x424e7,44,46),(80631,44,47),(0x1b6edb,44,55),(0x2d615,45,60),(0x3ab9c,46,46),(0x121a29,46,48),(0x3358b,46,51),(0x1281f6,46,53),(0x132b64,46,55),(0x21268,47,53),(0xddd85,47,58),(88955,47,62),(0x21eb65,48,55),(0x2992c,48,60),(0x67adb,51,55),(0x57017,53,55),(0x8bdad,53,59),(0x1d6462,54,55),(219,55,56),(0x90077,58,60),(0x93b95,59,62),(0x6b687,60,61),(0x1f635,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1326,![13,15,24,1,0,-10,2,-2,-23,-10,-16,40,25]),(849,![10,10,26,-7,-3,-23,38,-28,40,21,-31,-6,-15]),(1037,![24,-25,35,-3,-30,-33,-7,24,17,-40,20,-30,18]),(2462,![15,17,0,40,-6,-22,-12,1,-2,10,20,9,-27]),(354,![13,24,-27,-40,-14,-22,28,4,-14,6,33,3,1]),(128,![16,13,40,4,0,-34,-15,-27,1,35,-9,33,30]),(107,![31,-40,19,36,-37,-3,-23,-10,6,-9,38,-33,2]),(543,![21,0,-2,1,-10,-18,28,-6,14,4,-3,11,-40]),(143,![18,6,2,-6,25,17,-10,-40,14,-18,-12,-13,-5])]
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
theorem conclusion : AffineWireTree.Solves t13441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13441

namespace W113Vega13.C00.N13442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,54662,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013a02]⟩,⟨2,0x50cce,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013902]⟩,⟨2,0x26232,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020133020104]⟩,⟨2,16300,0x1000210101110,[.raw 2 0x1ff7757 34 0x13e020304053d143c6e3a0a39053805357833052f0a2e04280220661d041802841b]⟩,⟨2,0x4acdc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,4146,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13d020304013801350132020108]⟩,⟨2,52664,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,24871,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,53792,0x111201010001,[.raw 2 0x357ddfd 34 0x53d143c6e3a0a39053805357833052f0a2e04280220661d041802841b013e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13442.length) := [(2681,0,0),(4961,0,1),(5312,0,2),(5418,0,3),(5708,0,4),(5937,0,5),(5024,0,6),(4943,0,7),(6012,0,8),(5767,0,9),(5237,0,10),(4830,0,11),(5453,0,12),(2716,1,1),(4403,1,2),(5443,1,3),(5829,1,4),(6298,1,5),(5157,1,6),(5660,1,7),(5271,1,8),(5496,1,9),(5522,1,10),(5247,1,11),(5120,1,12),(36403,1,39),(2231,2,2),(5450,2,3),(5589,2,4),(6417,2,5),(4639,2,6),(4828,2,7),(6573,2,8),(6295,2,9),(5554,2,10),(4269,2,11),(5072,2,12),(2731,3,3),(5383,3,4),(5422,3,5),(5439,3,6),(5423,3,7),(5445,3,8),(5430,3,9),(5452,3,10),(5427,3,11),(5415,3,12),(0x1c57ec,3,24),(0x1941c5,3,33),(8633,3,39),(0xa0bdc,3,45),(0x431f63,3,46),(0xd3663,3,48),(0x995670,3,51),(0x59bee6,3,54),(0x839c4,3,55),(0x153037,3,56),(0x8e6994,3,58),(2814,4,4),(5426,4,5),(5838,4,6),(5198,4,7),(5476,4,8),(4837,4,9),(5211,4,10),(5104,4,11),(5398,4,12),(2327,5,5),(6164,5,6),(5397,5,7),(4914,5,8),(4466,5,9),(5159,5,10),(5768,5,11),(5749,5,12),(2333,6,6),(5466,6,7),(5088,6,8),(5879,6,9),(5643,6,10),(5562,6,11),(5460,6,12),(0x8796d,6,55),(3131,7,7),(4654,7,8),(5550,7,9),(5807,7,10),(6276,7,11),(5248,7,12),(2800,8,8),(5565,8,9),(5219,8,10),(5384,8,11),(6142,8,12),(2594,9,9),(5410,9,10),(5625,9,11),(5532,9,12),(2699,10,10),(5839,10,11),(5351,10,12),(2733,11,11),(4656,11,12),(2548,12,12),(20734,14,43),(0x37f46,17,55),(0x3d2ad,21,46),(11497,22,46),(14341,23,46),(0x80358,24,46),(49104,24,60),(27677,26,46),(47986,26,55),(61385,29,29),(0x337f5,29,32),(93888,29,33),(0x1aa83,29,44),(0x40825,29,51),(0x2531f,29,60),(26475,29,61),(45973,30,55),(0x24e51,31,55),(0x468fe,32,46),(0x42677,32,47),(0x35e4e,32,55),(0xb2af2,32,60),(0x67d6a,32,62),(18015,33,39),(0xb4d4c,33,55),(47908,33,60),(34046,35,43),(0x196ab1,35,46),(0x27271a,35,47),(0x2582df,35,53),(0x637b1,35,55),(44442,35,57),(0x21b6ed,35,62),(0x157985,36,46),(4207,39,45),(10031,39,48),(3276,39,50),(27844,43,43),(27375,43,45),(0x669e1,44,47),(0x68046,44,60),(38498,45,53),(0x98335,46,51),(0x126b1e,46,53),(0x95647,46,56),(0xf5a85,46,62),(0x94cff,48,51),(0x6dece,48,53),(0xe4bc6,48,60),(0x27df8,51,51),(0x1eac65,51,55),(0x1097e7,51,62),(0x89e68,53,56),(0x1f4cf1,53,58),(0x3b2a6,53,59),(38018,53,62),(0x47360e,54,55),(0x11eb92,54,60),(0x122908,54,62),(0x2104b8,55,62),(0x13b98b,58,62),(0x719fc,60,60),(0x92bc8,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(120,![16,8,40,0,0,-24,-6,-18,-14,4,-9,26,30]),(45,![28,10,3,0,21,16,-2,-40,19,-21,-13,-40,10]),(2216,![10,16,2,0,19,0,-20,-2,-40,-18,17,13,20]),(1099,![10,10,40,0,-16,-37,25,8,-2,-16,-7,12,4]),(609,![34,22,-7,0,10,8,13,-30,16,-35,-7,-40,1]),(1320,![12,-21,40,0,-16,-27,-3,-16,24,19,-8,-1,12])]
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
theorem conclusion : AffineWireTree.Solves t13442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13442

namespace W113Vega13.C00.N13443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,70580,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013a02]⟩,⟨2,53685,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013902]⟩,⟨2,0x28836,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,42418,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,0x43802,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020133020104]⟩,⟨2,30415,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1390201370206020306]⟩,⟨2,11450,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x1b442,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,3131,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,46402,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x2ae1f,0x110110201110,[.raw 2 0x35d7f57 10 0x1370207020306013502]⟩,⟨2,12165,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13443.length) := [(4501,0,0),(8605,0,1),(9568,0,2),(9900,0,3),(8778,0,4),(9721,0,5),(9945,0,6),(9426,0,7),(10095,0,8),(10185,0,9),(9229,0,10),(9537,0,11),(8691,0,12),(4359,1,1),(8971,1,2),(9601,1,3),(8679,1,4),(10046,1,5),(9786,1,6),(10157,1,7),(9596,1,8),(9850,1,9),(9732,1,10),(9280,1,11),(9178,1,12),(0x1a0aa4,1,46),(0x1680a2,1,51),(0x16734c,1,55),(0x27c843,1,59),(3884,2,2),(8180,2,3),(10624,2,4),(11236,2,5),(9047,2,6),(8940,2,7),(9317,2,8),(8650,2,9),(9341,2,10),(7899,2,11),(10407,2,12),(3974,3,3),(11242,3,4),(10824,3,5),(9005,3,6),(8378,3,7),(8967,3,8),(8618,3,9),(9061,3,10),(8441,3,11),(10711,3,12),(0x83af4,3,14),(0x762fc,3,24),(0x7379e,3,29),(0x4741a9,3,46),(0x29a83a,3,48),(0x4ea46,3,55),(0x4bfef8,3,57),(0x24f4f,3,58),(3640,4,4),(8420,4,5),(10079,4,6),(10752,4,7),(10476,4,8),(10583,4,9),(9835,4,10),(10387,4,11),(7651,4,12),(3737,5,5),(9760,5,6),(10086,5,7),(9627,5,8),(10144,5,9),(9628,5,10),(11064,5,11),(8487,5,12),(4556,6,6),(9105,6,7),(9386,6,8),(8828,6,9),(9546,6,10),(8542,6,11),(10094,6,12),(4601,7,7),(8203,7,8),(8720,7,9),(9359,7,10),(9801,7,11),(10779,7,12),(0x269572,7,59),(4910,8,8),(9541,8,9),(8882,8,10),(9006,8,11),(9636,8,12),(4275,9,9),(9484,9,10),(8032,9,11),(10271,9,12),(4700,10,10),(9770,10,11),(10010,10,12),(4012,11,11),(10814,11,12),(0xedeb7,11,48),(0x1af58a,11,59),(4107,12,12),(48704,13,59),(0x5049a,14,50),(0x1e229,24,35),(14271,24,53),(0x4d3aa,24,59),(19055,25,57),(0x8e623,29,36),(1500,29,39),(0x2555d,29,56),(18712,29,59),(89321,31,55),(0x1b474,31,59),(497,32,39),(0x4407e,32,47),(0x3785a,33,46),(84411,33,55),(0x1a70f,33,59),(60272,35,39),(38584,35,43),(0x68034,35,49),(0x632b9,35,57),(0x16c654,36,46),(0xf1106,36,48),(0x76c8a,36,51),(0x5a4ed7,36,58),(91089,36,59),(320,39,50),(37206,39,51),(20662,39,57),(2313,39,58),(0x44497,43,45),(0x21a55,44,46),(0x610d1,44,47),(45623,44,55),(0x1df55,45,50),(0x65eca,45,55),(0x11f5be,46,51),(0x545f7,46,53),(0xd3d78,46,55),(0x40530,46,56),(0x82e2a,46,59),(0x2e542,47,51),(0xd0bd0,47,58),(0x32140,48,49),(0xdcb54,48,50),(0xd584b,48,51),(0xa32e8,48,55),(0x46b74,48,59),(0x1f4be,49,50),(0x3ac89,50,58),(0x52bfa,51,56),(0xc33bc,53,57),(0xb21f0,54,55),(0xa5594,55,56),(0x1718d6,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1413,![22,-26,-3,17,9,0,-12,12,6,-7,-13,-40,30]),(8160,![3,4,3,0,3,-4,-1,-2,-2,-1,-1,2,2]),(204,![29,40,31,-2,26,-36,-5,-24,-17,-9,-8,21,18]),(1000,![14,-5,2,-1,7,-6,13,-40,31,23,-14,-27,-20]),(582,![12,5,-36,-35,40,36,-21,-17,-9,-32,-2,-38,33]),(855,![38,-2,40,21,-9,-34,28,-33,-5,4,-18,14,7]),(44257,![2,3,0,1,3,0,-4,-1,-2,-4,1,4,2]),(488,![29,-32,-5,9,19,17,-27,-12,40,-7,-27,-12,-16]),(510,![14,8,15,33,-34,-25,-21,40,20,-23,29,-13,-19])]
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
theorem conclusion : AffineWireTree.Solves t13443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13443

namespace W113Vega13.C00.N13444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c78a,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013902]⟩,⟨2,4395,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,67123,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1e585,0x110101002011,[.raw 2 0x35ddff5 6 0x13a02013602]⟩,⟨2,0x2338e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013202]⟩,⟨2,84187,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013802]⟩,⟨2,7252,0x1001020111100,[.raw 2 0x1f7f55f 8 0x136020132022404]⟩,⟨2,0x2adf1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x29714,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020133020104]⟩,⟨2,53367,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,27979,0x100101210001,[.raw 2 0x37dddfd 16 0x13a0139012c0601370136012b020308]⟩,⟨2,25167,0x100101211001,[.raw 2 0x37ddd7d 14 0x13a0134012c0601370136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13444.length) := [(4403,0,0),(7518,0,1),(6754,0,2),(7009,0,3),(7790,0,4),(8527,0,5),(6826,0,6),(6587,0,7),(7189,0,8),(6969,0,9),(6920,0,10),(7096,0,11),(7711,0,12),(3888,1,1),(7640,1,2),(7587,1,3),(7286,1,4),(7482,1,5),(7520,1,6),(6861,1,7),(7780,1,8),(7631,1,9),(7156,1,10),(7214,1,11),(7847,1,12),(0x46f23,1,35),(0x248ffb,1,53),(0x15345f,1,55),(3727,2,2),(7531,2,3),(7648,2,4),(6781,2,5),(7504,2,6),(8569,2,7),(6491,2,8),(7121,2,9),(8726,2,10),(7882,2,11),(7487,2,12),(3794,3,3),(7409,3,4),(7042,3,5),(7585,3,6),(7406,3,7),(7936,3,8),(7858,3,9),(7377,3,10),(7375,3,11),(7668,3,12),(0x54577,3,54),(0x77d60,3,56),(3576,4,4),(7727,4,5),(7484,4,6),(6655,4,7),(8269,4,8),(7957,4,9),(6348,4,10),(7112,4,11),(7663,4,12),(4178,5,5),(7158,5,6),(6422,5,7),(7667,5,8),(7358,5,9),(6694,5,10),(7142,5,11),(7396,5,12),(3824,6,6),(8511,6,7),(6506,6,8),(7091,6,9),(8528,6,10),(7844,6,11),(7091,6,12),(4395,7,7),(6980,7,8),(7886,7,9),(7879,7,10),(8281,7,11),(6642,7,12),(4258,8,8),(7346,8,9),(7484,8,10),(6790,8,11),(7964,8,12),(3541,9,9),(8137,9,10),(7331,9,11),(7422,9,12),(0x9a231,9,44),(3622,10,10),(7976,10,11),(7243,10,12),(3995,11,11),(7003,11,12),(4060,12,12),(0x338b78,12,35),(0x60820,13,35),(18959,13,58),(0x48847,14,58),(58031,16,51),(0x3e5b1,20,46),(0x2cb56,20,54),(8429,22,54),(16453,24,24),(31026,24,29),(98670,24,32),(0x28930,24,48),(0x3eef4,25,46),(0x2cbf5,25,55),(0x1f769,26,35),(0x37eeb,26,46),(97602,26,58),(0x36df3,27,58),(2190,28,58),(4865,29,39),(69180,29,44),(93569,29,53),(0x64976,29,58),(0x59168,32,46),(0x5b63d,32,47),(18943,32,57),(0x4e9ef,32,58),(31874,33,46),(0x74480,33,58),(23096,34,54),(0x11b3b9,35,49),(0x82377,35,55),(0x21d30,35,56),(0x12e058,35,57),(0x117105,36,46),(0x63912,36,51),(0x11c4b5,36,53),(0x2de47,36,55),(29402,39,48),(8326,39,51),(30722,39,55),(0x2f44d,43,50),(0x463fe,44,46),(0x2d11c,44,47),(0xf21ab,44,53),(0x210558,44,55),(0x5eb60,44,58),(17646,45,50),(0x51aea,45,51),(0x1b16c,45,55),(0x6b7da,45,58),(0x630f3,46,53),(70151,46,54),(0x77d57,46,55),(0xd9a7f,46,56),(0xc1abc,47,54),(39483,48,51),(50964,48,54),(0x160b18,48,55),(0x21797,50,50),(0x1eded,50,51),(0x51dd0,50,58),(0x4f133,53,57),(0x1fc8ff,54,55),(0x1d0cd,54,58),(0x7e892,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33072,![2,3,4,1,1,-3,-3,-3,-3,1,-2,4,4]),(640,![12,14,-39,10,40,21,-40,-5,-11,-35,24,-17,11]),(79,![30,-40,17,2,4,-9,-24,4,26,-21,-13,2,-12]),(138,![27,-8,-4,-25,-7,18,12,6,-40,-10,1,17,-19]),(983,![12,20,27,1,-8,-16,-5,-11,-24,-14,17,-4,40]),(357,![33,13,-37,0,29,34,-35,-40,13,-18,-13,-25,17]),(603,![13,-26,40,22,-7,-8,-11,-9,31,-15,-22,-11,-6])]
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
theorem conclusion : AffineWireTree.Solves t13444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13444

namespace W113Vega13.C00.N13448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xea052915af880,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1824e77daea240,0x110101020011,[.raw 2 0x35ddff5 8 0x13a020104013602]⟩,⟨2,0xac651e10b76e0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0xc9900698d29a0,0x11021000011,[.raw 2 0x3d7dff5 10 0x1380201360224020b06]⟩,⟨2,0x431eca65e9840,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,0xa1f9b9d6ba4c0,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x8de2353ad34c0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a020104]⟩,⟨2,0x35ae699bad9c0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6e41f0fd9b2c0,0x110021001011,[.raw 2 0x35fdf75 15 0x13b02053a053702190618020e0a0b]⟩,⟨2,0xa0f32a80b5a40,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x846e6b854f000,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013802]⟩,⟨2,0x75536641fa940,0x10110201110,[.raw 2 0x3dd7f57 14 0x1390137012b0203080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13448.length) := [(0x45c3f5d8f1b580,3,44),(0x2b383706489680,11,17),(0x8be7b0f1c8540,12,26),(0x15a48ae397a1b6,13,59),(0x26399bf6e26ac0,14,49),(0x46494d933c29b2,14,59),(0xa54e8f1cfdc1a,15,51),(0x39c94b9a9960b6,16,46),(0xf59c06e310532,16,51),(0x2d844eab185b2c,16,55),(0xc72db5f9f4000,17,17),(0x5b6f5f175e600,19,29),(0x98e4ace31840,19,33),(0x3bf2d3c7401f0a,19,46),(0xd910c3298b39a,19,53),(0xf1c9b98aa910e,19,59),(0xe0381d66576ba,20,51),(0x65b7d3286e6cc,20,53),(0xcc2fe82e8e5e0,21,51),(0x19a23f12afc082,21,53),(0x8da6646dab396,21,55),(0x400c9059e1d30,21,59),(0x251969982b611e,22,59),(0x54d80b41108aa,23,55),(0xcc69766ae1e62,25,46),(0x14aed5899e7dee,25,53),(0x4e0846eaaba6da,25,55),(0x30b528576c9b34,25,59),(0x25e61db813d0a0,26,49),(0xf565a602d5a04,26,59),(0x1ab7b8317f6cb8,28,59),(0x9c18b22e7dec0,29,44),(0x126ac13f57cc4,29,53),(0x9a0932d415400,32,36),(0x169c8dc4e95eb2,32,51),(0x4705cc9b6858c,32,59),(0x41813cc23a040,33,33),(0xa27300c6b66c0,33,36),(0x22b8d3a8b10db6,33,46),(0x253db9584a60e0,33,49),(0x568386dbbde5d4,33,53),(0x5b33ae8b40e412,33,55),(0x5d6c9f19e5c93c,33,59),(0x96c2058c345054,35,36),(0x3b55d0fb89654,35,59),(0x6e923095858132,36,46),(0x2a28635a2aed596,36,54),(0x121017040d303fa,36,55),(0x261f7c7aa2a8780,36,56),(0x27be5aedd2b3,39,53),(0x7e38674070310,39,56),(0x1934f4370e24,40,55),(0xd2a2590ae0df,41,46),(0x262d9e53361e,41,51),(0x2ea23130331c9,41,55),(0x2e6a87e8e7e49,42,51),(0x589abfb7a1a68,42,55),(0xbf5f540444630e,43,53),(0x7aba0c5b918150,44,47),(0x2233264d2ff710,45,47),(0x10b3025671a5c7,45,59),(0x29f042819fa1e0,46,46),(0x17909c953ba347,46,47),(0xcb85ed518134b9,46,48),(0x25d51c8fc55697,46,53),(0x594f6f8bf4e680,46,58),(0x2b65f45aae4130,47,54),(0x3c1064f23ade07,47,55),(0x67e89751bd090,47,56),(0x2364d7238cc030,47,57),(0x45bd949317bd0,47,58),(0x4417f07676d5f,48,51),(0x1f84dc2e3e2629,48,55),(0x1b27d69b54f60,48,58),(0x874c7ad5abcf60,49,54),(0x14f96be54c3222,51,57),(0x87532e5ed9dde0,52,52),(0x72723a88c657d,53,53),(0x35bf7023259382,55,59),(0x3f4b4c06336f80,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t13448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13448

namespace W113Vega13.C00.N13451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,86511,0x110101000112,[.raw 2 0x35ddfd7 12 0x13d013a0131020b08013402]⟩,⟨2,14314,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x332fb,0x110101002110,[.raw 2 0x35ddfd7 8 0x13d020b04013402]⟩,⟨2,46541,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,92467,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,25894,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13c01390135020308013202]⟩,⟨2,92873,0x1020100111100,[.raw 2 0x1fdf55f 14 0x137013601350130012e0a013202]⟩,⟨2,86387,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,4737,0x1001010111002,[.raw 2 0x1f7757f 12 0x13402013d013a0131020b08]⟩,⟨2,46987,0x1001010112001,[.raw 2 0x1f775fd 8 0x13402013d020b04]⟩,⟨2,34228,0x1001012110001,[.raw 2 0x1f775fd 25 0x143919350a340a32052e05250a240419060e2313013d020b04]⟩,⟨2,0x2ce31,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802013b020b020306]⟩,⟨2,75545,0x110110201110,[.raw 2 0x35d7f57 24 0x50393737503201270a210a1c0a1a2a103c0301a013013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13451.length) := [(27024,0,0),(54015,0,1),(52439,0,2),(51949,0,3),(53849,0,4),(52707,0,5),(53055,0,6),(51896,0,7),(52121,0,8),(52408,0,9),(53127,0,10),(53029,0,11),(53284,0,12),(26907,1,1),(53620,1,2),(53301,1,3),(53047,1,4),(52153,1,5),(52080,1,6),(52875,1,7),(52279,1,8),(52009,1,9),(53392,1,10),(53072,1,11),(54139,1,12),(0x1a6df3,1,35),(0x2e61d2,1,46),(0xd853f,1,51),(0x11a9d4,1,55),(26605,2,2),(53525,2,3),(52729,2,4),(53042,2,5),(52912,2,6),(52931,2,7),(52226,2,8),(52719,2,9),(52934,2,10),(53042,2,11),(53489,2,12),(27127,3,3),(52467,3,4),(53179,3,5),(52614,3,6),(53298,3,7),(52537,3,8),(52725,3,9),(52817,3,10),(52667,3,11),(53462,3,12),(0x156bfe,3,51),(26495,4,4),(52619,4,5),(52414,4,6),(52764,4,7),(52517,4,8),(52411,4,9),(53757,4,10),(52663,4,11),(53584,4,12),(79172,4,55),(26458,5,5),(52602,5,6),(53185,5,7),(53608,5,8),(52953,5,9),(52848,5,10),(52452,5,11),(52557,5,12),(26398,6,6),(53447,6,7),(53318,6,8),(53189,6,9),(53106,6,10),(53206,6,11),(52689,6,12),(26518,7,7),(53031,7,8),(53394,7,9),(52183,7,10),(53247,7,11),(52356,7,12),(26403,8,8),(53357,8,9),(53152,8,10),(52596,8,11),(52579,8,12),(26745,9,9),(52741,9,10),(53163,9,11),(52280,9,12),(26014,10,10),(52780,10,11),(52397,10,12),(26956,11,11),(52927,11,12),(0x48d98,11,14),(0xa21b2,11,22),(0x2255e,11,26),(0x2ef5e,11,54),(0x13206b,11,59),(26639,12,12),(77557,14,16),(74131,14,61),(0x1076a7,16,35),(51961,16,54),(29253,16,56),(0x3fbdd,18,46),(9347,18,56),(45479,18,59),(0x29dfc,23,55),(69395,24,55),(0x2cd05,25,46),(0x5c9b2,25,55),(19721,25,56),(0x57fa5,27,55),(8050,29,39),(70135,29,51),(71168,29,55),(0x3accc,30,46),(216,30,56),(0x4aaa2,31,55),(51477,31,56),(56496,33,55),(0xdef47,34,46),(0x1439a2,34,48),(0x394d4,35,36),(0x416ff,35,47),(0x98ccd,35,50),(0xb1d01,35,60),(0x65353,35,61),(0x4b5e5,36,46),(0x1d9f21,36,51),(0x2ee3d7,36,54),(0x1606a4,36,58),(23821,39,61),(0xf4d5a,44,47),(0x8c2ba,44,55),(0x1a79c,44,61),(0x568e1,45,61),(38374,46,46),(94061,46,47),(0x9d5fd,46,57),(0x112050,46,58),(20057,46,61),(0x3b0ec,47,51),(0x23544e,47,54),(0xb8dd6,47,58),(0x442b6,48,50),(0x1bf42,48,52),(0x2f956,48,56),(0x525f4,50,53),(0x17b34e,50,58),(0x515dd,50,61),(0x68611,51,52),(0x35a31,52,52),(0x15cdaa,52,56),(0xa2287,53,53),(0x80349,55,57),(0x21a82,55,61),(0x5a1ca,56,56),(0xc1b20,56,61),(0xbeefe,58,61),(0x1445cd,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(801,![32,40,12,3,20,-14,-14,-18,-22,-27,7,0,29]),(1328,![15,-26,3,-4,-30,-10,-22,26,-1,-5,40,-2,23]),(164,![23,-13,26,11,9,-29,-19,5,40,-7,-22,2,-17]),(643,![26,-10,-21,-40,10,-3,7,-13,6,2,8,0,-11]),(2515,![3,9,6,-7,-9,-17,13,12,-9,11,-5,40,0])]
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
theorem conclusion : AffineWireTree.Solves t13451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13451

namespace W113Vega13.C00.N13453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x392e3,0x110101002110,[.raw 2 0x35ddfd7 6 0x13e02013402]⟩,⟨2,67080,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,18602,0x1002100111100,[.raw 2 0x1fdf55f 13 0x13e013b0136012f0209013202]⟩,⟨2,41013,0x110201001110,[.raw 2 0x35fdf57 23 0x13e02233d053b193a233819311e2f0129462416185a13]⟩,⟨2,17663,0x110102001110,[.raw 2 0x35dff57 32 0x13e02323d3239193801c835192e01962d192b04280127321932180a1702de19]⟩,⟨2,29353,0x110101001210,[.raw 2 0x35ddf77 10 0x13e02013a0136013106]⟩,⟨2,58905,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,76302,0x1001100111200,[.raw 2 0x1f5f57f 13 0x13e013b0136012f0209012d02]⟩,⟨2,48449,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13e01360135022408013202]⟩,⟨2,71410,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,64146,0x12011000011,[.raw 2 0x3df5ff5 15 0x13802013e013b0136012f040b020b]⟩,⟨2,0x19dee,0x21011000011,[.raw 2 0x3f75ff5 23 0x13802053d053b0a3705330f2e0220041a0216020f1413]⟩,⟨2,0x18704,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013e013a013106]⟩,⟨2,570,0x10110201110,[.raw 2 0x3dd7f57 25 0xa3e14390f380a37052f052e02190416041019130135020b04]⟩,⟨2,66228,0x110110201110,[.raw 2 0x35d7f57 19 0x53e0a3905370a32021c021a0610140f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13453.length) := [(29459,0,0),(57861,0,1),(58675,0,2),(57814,0,3),(58505,0,4),(57808,0,5),(58278,0,6),(58216,0,7),(59203,0,8),(58328,0,9),(58008,0,10),(58341,0,11),(57993,0,12),(29222,1,1),(58078,1,2),(58765,1,3),(58226,1,4),(58804,1,5),(58473,1,6),(58513,1,7),(58005,1,8),(58523,1,9),(58479,1,10),(58360,1,11),(58440,1,12),(0x98bcd,1,35),(0x11df98,1,51),(29227,2,2),(58039,2,3),(58476,2,4),(58085,2,5),(58365,2,6),(58267,2,7),(58700,2,8),(58343,2,9),(58181,2,10),(58340,2,11),(58186,2,12),(29385,3,3),(58171,3,4),(58842,3,5),(58468,3,6),(58524,3,7),(57683,3,8),(58438,3,9),(58648,3,10),(58394,3,11),(58557,3,12),(29177,4,4),(58165,4,5),(58351,4,6),(58347,4,7),(58604,4,8),(58365,4,9),(58285,4,10),(58379,4,11),(58194,4,12),(29423,5,5),(58434,5,6),(58520,5,7),(57638,5,8),(58421,5,9),(58682,5,10),(58388,5,11),(58635,5,12),(29175,6,6),(58374,6,7),(58247,6,8),(58338,6,9),(58418,6,10),(58363,6,11),(58447,6,12),(29191,7,7),(58135,7,8),(58346,7,9),(58438,7,10),(58369,7,11),(58495,7,12),(0x66b23,7,55),(29551,8,8),(58204,8,9),(58007,8,10),(58317,8,11),(58126,8,12),(29166,9,9),(58434,9,10),(58359,9,11),(58491,9,12),(29229,10,10),(58359,10,11),(58485,10,12),(29156,11,11),(58380,11,12),(0x72821,11,14),(29190,12,12),(29681,14,50),(92068,14,60),(0x3ebd1,14,62),(0x20206,15,62),(0xb29b0,16,35),(0x3ae58,16,54),(0x3aac7,18,46),(58659,18,56),(0x2e18f,18,58),(54157,19,46),(29746,19,55),(67265,19,56),(59299,22,61),(0x6104b,23,55),(27825,23,56),(91,24,47),(0x49791,25,46),(73190,25,55),(0x4ac04,26,61),(0x37311,27,55),(0x2ccd8,28,46),(22239,28,61),(3689,29,39),(0x1a5b4,29,46),(569,29,51),(58140,30,46),(55005,30,55),(18362,31,55),(26916,32,46),(69246,32,61),(0x49136,33,46),(0x9162b,33,55),(0x286a5,35,36),(0x91ed0,35,48),(0xe433d,35,60),(0x753b2,35,61),(0x281882,36,46),(0x1ca9a1,36,51),(0x29133b,36,54),(0x15553a,36,55),(75922,36,56),(0x7be44,36,58),(13935,39,53),(15177,41,55),(11821,42,56),(0x25645,43,56),(0x128c57,44,47),(0x1e797,44,55),(0xd17fb,45,62),(90475,46,46),(0x3b81b,46,57),(0xb43a8,47,51),(0x26c640,47,54),(0x598cc,47,56),(0x3f069,48,52),(55168,50,58),(0x11a8c8,51,52),(0xee71f,52,52),(0xd8276,52,58),(0x30802,53,53),(0x7406e,53,56),(0x37d0e,53,60),(0x568cf,54,61),(0xba0f4,54,62),(0x3cfd8,56,56),(0xd79e5,56,58),(0x3d0b3,59,61),(0x6a8d4,60,62),(0x5413d,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(727,![34,40,13,0,17,-16,-16,-18,-24,-29,10,0,36]),(0x1c69a,![1,-3,1,2,-3,-1,-4,4,1,-1,4,0,2]),(640,![36,-23,17,-30,11,-31,-5,-11,40,-5,-18,-2,-14])]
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
theorem conclusion : AffineWireTree.Solves t13453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13453

namespace W113Vega13.C00.N13454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,34769,0x1102100111100,[.raw 2 0x17df55f 10 0x13b020b020306013802]⟩,⟨2,39916,0x1100102111100,[.raw 2 0x17df55f 12 0x131012e012c020308013802]⟩,⟨2,0x2c7cc,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104013e02]⟩,⟨2,1925,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013802]⟩,⟨2,0x1ffb3,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x1b221,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,22823,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013202]⟩,⟨2,44571,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,13390,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,11577,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13e02013c01390132020308]⟩,⟨2,0x1ddd7,0x1001010110002,[.raw 2 0x1f775ff 8 0x13e020133020104]⟩,⟨2,95289,0x21011000011,[.raw 2 0x3f75ff5 23 0x13802053d053b0a3705330f2e0220041a0216020f1413]⟩,⟨2,31630,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802013b020b020306]⟩,⟨2,41198,0x11012000011,[.raw 2 0x3d77ff5 12 0x138020131012e012c020308]⟩,⟨2,72431,0x10110201110,[.raw 2 0x3dd7f57 31 0x53c1939143814370a30052e0a24142302190614021028032d190135020b04]⟩,⟨2,30238,0x110110201110,[.raw 2 0x35d7f57 24 0x50393737503201270a210a1c0a1a2a103c0301a013013502]⟩,⟨2,13564,0x1021010101110,[.raw 2 0x1f77757 12 0x1370136012b020308013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13454.length) := [(10130,0,0),(21337,0,1),(22289,0,2),(21190,0,3),(20202,0,4),(21001,0,5),(22205,0,6),(21137,0,7),(20916,0,8),(21373,0,9),(21089,0,10),(20685,0,11),(22223,0,12),(10761,1,1),(20898,1,2),(21189,1,3),(21609,1,4),(21366,1,5),(21252,1,6),(20870,1,7),(21029,1,8),(21168,1,9),(21084,1,10),(21230,1,11),(21004,1,12),(0xc3dd1,1,46),(10349,2,2),(21197,2,3),(21365,2,4),(21352,2,5),(21412,2,6),(20284,2,7),(21465,2,8),(20692,2,9),(21578,2,10),(20318,2,11),(20178,2,12),(10617,3,3),(21215,3,4),(21222,3,5),(21171,3,6),(21165,3,7),(21249,3,8),(21157,3,9),(21191,3,10),(0x118a4b,3,11),(21209,3,12),(0x10235f,3,14),(13382,3,24),(0xae3b5,3,46),(0x317757,3,48),(0x32aa33,3,51),(0x4e785a,3,54),(0xe7aef,3,58),(0x7337f,3,59),(0x4a99a,3,61),(10524,4,4),(21659,4,5),(21421,4,6),(21501,4,7),(20460,4,8),(21499,4,9),(21039,4,10),(21577,4,11),(22099,4,12),(10325,5,5),(20460,5,6),(21874,5,7),(21603,5,8),(21548,5,9),(20792,5,10),(22096,5,11),(21344,5,12),(10443,6,6),(20906,6,7),(21775,6,8),(20828,6,9),(21222,6,10),(20916,6,11),(20758,6,12),(0x96880,6,55),(10689,7,7),(21039,7,8),(21312,7,9),(21312,7,10),(21544,7,11),(20712,7,12),(10352,8,8),(20885,8,9),(21605,8,10),(20619,8,11),(21733,8,12),(10517,9,9),(21412,9,10),(21444,9,11),(21144,9,12),(10502,10,10),(21150,10,11),(21186,10,12),(0x9a8e4,11,11),(21170,11,12),(0xd830e,11,45),(0x9e344,11,54),(9859,12,12),(70264,13,55),(0x47a3a,16,35),(0x1c20e,18,29),(0x6ecff,18,54),(0x5b0ce,19,35),(4653,20,46),(55362,23,55),(0x610e8,24,55),(0x19691,27,55),(0x5f0e6,28,46),(17998,29,46),(16849,29,51),(0x20a97,29,60),(2696,30,46),(0x3a275,30,55),(30181,31,51),(0x1dd42,31,55),(23642,32,46),(0x4fd8d,33,55),(35795,33,60),(0x1e88f2,35,36),(24278,35,39),(0x3e5fd,35,47),(0xeb65a,35,60),(0x4b20e,35,61),(0x268159,35,62),(0x318e51,36,46),(0x1accc5,36,51),(0x249b4d,36,54),(0x70e4a,36,55),(0x139450,36,56),(19178,38,55),(8062,39,54),(0x120641,44,47),(0x5e9b4,45,60),(0x69f91,46,47),(75488,46,48),(0xe897b,46,56),(0x2d435,46,57),(0x931ec,47,54),(50023,48,51),(0xd6808,48,55),(0x30ea1,50,51),(0x4a12d,51,51),(0x2ed44,51,56),(0x7c773,51,60),(0xc67b7,54,60),(0x9f83c,55,56),(0x1c927,55,57),(0x137fb8,56,56),(0x228fb,56,57),(96920,56,59),(0x1a68d9,56,62),(0x79690,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(805,![33,6,4,0,0,-6,-31,13,-27,-40,28,5,35]),(712,![4,40,4,0,25,-3,10,-26,-13,-3,-15,3,6]),(392,![5,7,24,0,9,-40,-21,17,28,9,-17,19,3]),(57,![23,-5,28,0,-21,-23,23,-25,15,-15,8,-40,-3]),(317,![36,-7,-28,0,25,1,-18,-12,16,-7,3,-2,-40])]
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
theorem conclusion : AffineWireTree.Solves t13454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13454

namespace W113Vega13.C00.N13456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9eeb9b2a6b488a382548e4,0x110101000211,[.raw 2 0x35ddff5 12 0x13d013b0132022408013602]⟩,⟨2,0x80e235fe1428e57454fe7c,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x5e1fb0a62ccfc54f20b366,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x6a107ce8fd96af12c72eec,0x21011000011,[.raw 2 0x3f75ff5 32 0x138023c3d283b3c370a360f35232f372e041c081a041604112c0f060d019b1b]⟩,⟨2,0x541a1585921371e25d16ee,0x11021000011,[.raw 2 0x3d7dff5 10 0x1380201360224020b06]⟩,⟨2,0x25a01922fdf5ab45e5e7f0,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x34922227b72730a28a5634,0x1102100111100,[.raw 2 0x17df55f 10 0x13b020b020306013802]⟩,⟨2,0xb3b02111174d8013128fa2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202013b020304]⟩,⟨2,0x12299b8d72b2550f19ee924,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,0x2fdd5232c82748aaafd994,0x110110201110,[.raw 2 0x35d7f57 28 0x413c19392d371436193201271221101e081d081b341001af17013502]⟩,⟨2,0x50433d4108e494e266dd28,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013202]⟩,⟨2,0x78ea5d520db094d8a87396,0x1001010111002,[.raw 2 0x1f7757f 12 0x13402013d013b0132022408]⟩,⟨2,0x4aa1458e52fb0ea1b3dd32,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x166808d6192a53550b6fd6,0x110101200110,[.raw 2 0x35ddfd7 33 0x323d4b3801fa373235192e642c022a0827642428211e2028190a1503901b013402]⟩,⟨2,0x67de1c09e197087c938354,0x120100111100,[.raw 2 0x37df55f 23 0xa3d0a3c053b0a37052e0220021d0218040f1413012b02]⟩,⟨2,0x3c594346280654f0f43cca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x2ee5b1f02338cd5d2759e8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x8370339a0cc9ad77aca57e,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xa1cf882680ea7189d2bbc0,0x10110201110,[.raw 2 0x3dd7f57 27 0xa3d053c0f390a380a37052e0a2402190614021019150135020b04]⟩,⟨2,0x7c0caecfb74b82107f0be,0x110101211000,[.raw 2 0x35ddd7f 21 0xa3c05380a370f2e0420021e021902121411013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13456.length) := [(0xd536483acaa1241776d5a0,13,16),(0x740f690e357b669c2ca318,13,19),(0x6c89c784ef23cf835d95aa,13,55),(0x1b12001e11c11df46b8eac,14,14),(0xb0d0a7cc28b72a6df9f598,14,49),(0x2be77e49ad3a8fb30cdbe2c,14,50),(0xa209a8a02eaaeb145f83e,14,51),(0x2544a3bcde5b5d4a0b8c7ec,14,61),(0x3838f5f30302997c1ba2c,15,16),(0x1369858fb7c51f1f9f2924,16,16),(0xe0bf0b0cc7ff5a078c94c4,16,22),(0x109cb64a9a4f39c606a69e4,16,35),(0x1a4b44f1e45054c4e898e68,16,54),(0x857316c1339c99eeb9b7e2,16,61),(0x544876e2ec73002f68e7ca,17,55),(0x1fac94ad20f4e6a454705a,18,44),(0xc7fa4b72471cb832a01c6a,18,53),(0x1712cf5bdaff9a558e6cd4c,18,54),(0x9d68dffe1361f14f060c9e,18,61),(0x3eecfe266f7e2195e2104,19,35),(0xe458262dcf1aa7cbd52cce,19,44),(0xf30c8e60f90aca614be050,19,46),(0x1543c28e2ef3c4c0543b254,20,57),(0x3dccf9f2ed984dd99a8cdcc,22,36),(0x1a161a89844a315a3d0e72,23,46),(0x82ee7e5e2f9f1bc4b5c6a4,23,60),(0x381fef312360049abaee5c,24,24),(0xab655ee4c6921795405510,24,60),(0x7775b1024574c26fa95b18,25,25),(0x6ace9957723257d9070382,25,53),(0x15ff96f7e351a783a53fa94,25,55),(0x1ab5806dcd275897e88c5f6,25,61),(0x21b67244966fce58cba6662,26,60),(0x2d45bb0f5d4c762118078fa,26,61),(0x352477aaed2f4649af096a,28,46),(0x1a902baf5517dcea158bdc,29,29),(0x2cae599ccf9773372bcbc06,29,44),(0x10531f916381aac7f246c86,30,55),(0x23232a498799920d4f49af6,30,61),(0x3b8378f4947d1090a11fa74,31,46),(0x520339e105fe25d9dcd4d0a,31,55),(0x7fae10fda26ac79081087a,31,59),(0x12d4f277cd48847df02d136,31,61),(0x2648d9034e7116f72099848,32,36),(0x1b51bbd84329260d3f636fc,33,46),(0x139d42376500c4f17185414,33,61),(0x100d5b32996925dbcee4c50,36,38),(0x2077882ccc0060b5764c6d,38,47),(0xf0ca4ddb2f1b5deb1b683,38,55),(0x133d21d6cfabe3dc42af45,38,60),(0x36b6a3234e5bab3221cc7,39,39),(0x1ad5493dac05471d9031c7,39,46),(0x1c670104404da7af389be6,39,51),(0x2df2353eab924103b0ead6,39,56),(0x80ad69742118ea4ab331be,39,59),(0x3510ee3cec64b4dac5324a,39,60),(0x359656450454be5a9d0f3,39,61),(0x28106d6803f49b51b9aa63,40,46),(0x3088492500ffe61ce90540,40,56),(0x2ff4c04380c0d32fe2624b,40,60),(0x7b3ad935cfa39022a33344,40,61),(0x52eace8059ef8960966460,41,46),(0x3ea1f909ddfacfe49517b1,41,55),(0x509e4d8a9df46d0e1de8a1,41,60),(0x20a114e6bfdcf7f4f5b44b,42,53),(0x91420f94612e1dd1176e7,42,56),(0x22d18fbb27fb96d1386112,42,61),(0x3705e8cffaf75f620582c4a,43,43),(0x4884a10fca76c943cea6965,44,47),(0x7bb205c43c221655e92db3,47,54),(0x1bad27f7273f3321ed66446,48,57),(0x47d5a70aeb53f90f1cb2b3c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13456

namespace W113Vega13.C00.N13462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x8e539ff6320c4dca91c15fa,0x110101000112,[.raw 2 0x35ddfd7 19 0x142013b01370133012d012b0224020f013402]⟩,⟨2,0xbe5f03d85f0937d73730190,0x21011000011,[.raw 2 0x3f75ff5 23 0x138020542053b0a37053505330a2e021a0216060f1413]⟩,⟨2,0x10db2c5dae0030ea20d07a24,0x12011000011,[.raw 2 0x3df5ff5 29 0x138020a4205400f3e1937193605330a2f052e041804110210140b2819]⟩,⟨2,0x12757ab6fca60fd1af8b315a,0x11012000011,[.raw 2 0x3d77ff5 31 0x138021942144128390536283519333231462e0f2d1e2c012704110810551b]⟩,⟨2,0x85a0f2242b1d4a64696e336,0x1100120111100,[.raw 2 0x17df55f 27 0x242033f023e023902340133012e012d012c022402100517013802]⟩,⟨2,0x57abce1c9a59a47a9d34c0,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x135020130020b04]⟩,⟨2,0x20096b4e15f80f5fd21eed0e,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x135021e42233c0a392d370a320f30161e021d081b021a06141a100e0f01911b]⟩,⟨2,0x854e7decd81e7858068a65e,0x1102101010001,[.raw 2 0x17dddfd 12 0x13e02013801370136020308]⟩,⟨2,0x256736b95d66ac894239ed10,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,0x1ed0f8fd721264f24604efd6,0x1001010111002,[.raw 2 0x1f7757f 19 0x134020142013b01370133012d012b0224020f]⟩,⟨2,0x11f58b912ccf4294ff215a7c,0x110101011002,[.raw 2 0x35ddd7f 27 0xf42143c2d3a0f331930282e14230221021e021c04125a17013102]⟩,⟨2,0x12c49a4bf6f4f6c605e2770c,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x1126faa842f1efc8715cc77e,0x110101020110,[.raw 2 0x35ddfd7 21 0x142023b013901380137022e022d02010211013402]⟩,⟨2,0x1cb847fc987ca9df736616cc,0x110101211000,[.raw 2 0x35ddd7f 21 0xa3c05380a370f2e0420021e021902121411013102]⟩,⟨2,0x12cc8c387fd04f5daad794c6,0x110021000111,[.raw 2 0x35fdfd5 8 0x12d02013d020304]⟩,⟨2,0x9d8d7022f4223debb371308,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020304]⟩,⟨2,0x547d921e5c27c559dbb982e,0x111001020011,[.raw 2 0x357dff5 33 0x14420a400a3f0a3a0a380f370535052e0a230220041d040d231901390131012e06]⟩,⟨2,0xbffe48ab31a2b063f426ad6,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0xaa0b5efd4b65ebda1b773c4,0x110110201110,[.raw 2 0x35d7f57 32 0x1e42233c0a392d370a320f30161e021d081b021a06141a100e0f01911b013502]⟩,⟨2,0x35c1fecf2914f20445b1fbc,0x110112001110,[.raw 2 0x35d7f57 23 0xa42053f0a390a300a2e0f2d01270a24021d1913013502]⟩,⟨2,0x1977cc7e891a50da0625d6f4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013202]⟩,⟨2,0xceb039741397a393e3d302a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x9fcbaccf69856c13f387d46,0x1001010111200,[.raw 2 0x1f7757f 19 0x136020142013b01370133012d012b0224020f]⟩,⟨2,0x112cc21d84c2803749666a84,0x1201010011,[.raw 2 0x3f7ddf5 27 0x142013b0138022408023f023d013404330132012e022302100511]⟩,⟨2,0xc9d1515de7d2b000b6265b6,0x1101101210000,[.raw 2 0x175ddff 32 0x37420f3f503e6e3d46374635372e462c0527322312120c0d01fa190130022304]⟩,⟨2,0xdafe229fa8bc7e19a88e76a,0x1001001120001,[.raw 2 0x1f7d7fd 27 0x135020f42143f0a390a3705320f300f2e021f021d0410020d1417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13462.length) := [(0x12bd6ad0fed1866a65ce060c,14,14),(0x203d155e56e0d959c270fafa,14,62),(0x39946550932c816572b4a09c,16,16),(0x1063414d110582735a2bdae0,16,22),(0x203d155e56e0d959c270fafa,17,55),(0x7f8efb6adb1a81f5a0b289aa,18,63),(0x79ac151363609db3fc7c79b8,19,66),(0x2f3e6ac170014ee6d1be476,23,55),(0x36349a040b0e7cf87c578454,24,24),(0x51be9bbf6eb433336358ffd6,24,55),(0x2534b3979e2f1468c06528a4,24,57),(0x1c3fbe6f5b604367f30180e,24,61),(0x1c9a665a4176975d14aab1ca,25,47),(0x2cab4e27a194908ee94942ec,25,53),(0x27ad7817c3b74c053a4e3142,25,55),(0xbd839cb7d5e4de3fb331de,25,60),(0xdc3c955da2cf0c0f6d36eaa,26,60),(0x5240e25bda4a70257ff1f170,26,66),(0x27812bdcbd170a438797df4c,28,36),(0x26c98c535b339330c8f2453c,28,46),(0x6246c8e8598b46ba4a8bab5c,29,36),(0x796ff9fcbcad330b82230bd0,29,44),(0x161a553b379aa84b62ca2464,29,57),(0xa01e8d9b5f923f1ee5fc5a4,30,51),(0x31286e5b86f43992b04b35d2,31,51),(0x64a086f5a4736a12a0578b84,31,55),(0x75d469675a1a093536a7d74,31,66),(0xbd3191acd3833412e75e274,32,36),(0x284d141578b91632f801c4dc,32,46),(0x7d4b363d3a802e4303e99d62,33,46),(0x3bd1acba2fa63f9c8d43851a,33,55),(0x2ae3dd409a253e55185a04e6,33,58),(0x4211907460258b2eb910ae04,33,62),(0x413e3371fbe5433b3cb16776,33,66),(0x699dde685a2f58308ecc274,35,40),(0x30b35c1f1769035c62da7f22,36,38),(0x294b3b854bf81ffe8d08f82,38,51),(0x99888d8d8ac0c4509babc7c,38,55),(0x1482eaf281d575ed2779c46b,38,66),(0x1a08f5ede4920702ff1924,39,39),(0x172a4fd25fb4f1dcde382bfb,39,46),(0xbc86b01a0d440253085b38f,39,51),(0x12d80cfe04454bb7fbc92dd8,39,55),(0x15e9e463c4b9a639d95a6e37,39,56),(0x5c030acb5db354c95aa037f,39,57),(0x88bd3613d12638558f6bc1b,39,59),(0xa729771b4a14ace6805e765,39,60),(0x15119cd5ea953930835b48e3,39,63),(0xdaa416f62896e9f77c6771b,39,66),(0x15f5e0a468a0d86f19dd3ef7,40,46),(0x42c0659d8def2db8b66b98a,40,53),(0x5c3803a4435456a48555953,40,56),(0xd7b4ba9f6b69dfa6584a278,40,60),(0x4fcd1ab7a68e7115d5f05d1,40,63),(0x1ac56f54eae7d8a2a779b46,41,51),(0x59d5a75b3f1cfce9d23257e,41,55),(0x4c752161f4a4229503d71fa,41,56),(0xa779ca4b76f181fc073a846,41,66),(0x145ef87596d5f34860f3fd72,42,46),(0x6fbaacee64d16a6fe3edfe8,42,53),(0xe60eccca204b7e03e126998,42,55),(0x109f958fc2dc018da3c0b36b,42,56),(0x116ef131d4c708c51e12d9d1,42,63),(0x25255d9a9621cbe86cdcc07,42,66),(0x3a20a3f06eda423d2b25d6ee,44,59),(0x110bc0d012e3422d068bef593,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13462

namespace W113Vega13.C00.N13464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x11a6a29117e765fde42b73c2,0x110102001110,[.raw 2 0x35dff57 30 0x1430219427d3f193e323c019635192e01962d042801273c19321703a917]⟩,⟨2,0x4bf135431f3a950d42a4acc,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x4a7ccdac9d7c90509caaa4a,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1430142013c0601410135013206]⟩,⟨2,0x60fd352a0b7414d87eadfb8,0x21011000011,[.raw 2 0x3f75ff5 31 0x138020f41193f143b0f370a3514333c2e46220a2104200e160c0f280b691b]⟩,⟨2,0x518b4522f2318148ed7cd04,0x12011000011,[.raw 2 0x3df5ff5 15 0x138020143013b0136012f040b020b]⟩,⟨2,0x428bd9e1462ce0b770166d4,0x110101020110,[.raw 2 0x35ddfd7 12 0x143013f013a020108013402]⟩,⟨2,0x727c90251c848326a198f82,0x110110201100,[.raw 2 0x35d7f5f 14 0x1430142013c020b080135020104]⟩,⟨2,0x7aa7452c156c8dd1b6f70b0,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201430136012b022208]⟩,⟨2,0x5e6824aac24702793a73d3c,0x1001100111200,[.raw 2 0x1f5f57f 13 0x143013b0136012f0209012d02]⟩,⟨2,0x4a3c15a29474be4aef5dcdc,0x1001102111000,[.raw 2 0x1f5f57f 12 0x243013d0135013408012d02]⟩,⟨2,0x6e66073585d4ad4f2ef2338,0x1102111000,[.raw 2 0x3f5f57f 16 0x243013d013c0135080131012e012d06]⟩,⟨2,0x1f5fd50805f3627ce13769c,0x110101010002,[.raw 2 0x35dddff 10 0x13a0201430134013106]⟩,⟨2,0x4dbd4f7bac86b3258abe49a,0x110101211000,[.raw 2 0x35ddd7f 21 0xa3c05380a370f2e0420021e021902121411013102]⟩,⟨2,0x19e02a133a2fdda595ef4c0,0x112011000011,[.raw 2 0x35f5ff5 13 0x132020143013b0136012f0209]⟩,⟨2,0xc543a4769b34c7f34e037e,0x1001010111002,[.raw 2 0x1f7757f 17 0x134020143013e013701350130012d020d]⟩,⟨2,0x981e1899cf23c4eb4606f10,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402014302]⟩,⟨2,0x8e96c4a0c0949023b931a8a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390131012e06013202]⟩,⟨2,0x1258301ea388c8ebecdf1fe,0x1120100111100,[.raw 2 0x17df55f 31 0xf41193f143b0f370a3514333c2e46220a2104200e160c0f280b691b013802]⟩,⟨2,0x3857ff541d8d97891223900,0x1001012110001,[.raw 2 0x1f775fd 30 0x19427d3f193e323c019635192e01962d042801273c19321703a917014302]⟩,⟨2,0x1b10b20d0002e1cfedc3682,0x1101201010011,[.raw 2 0x177ddf5 12 0x13e02010401430142013c06]⟩,⟨2,0x62be8e5dfb763b456b700e,0x121011000011,[.raw 2 0x3775ff5 12 0x13202013b0130012e022308]⟩,⟨2,0x2abcbf42cea5956b43d8272,0x110011000211,[.raw 2 0x35f5ff5 13 0x12d020143013b0136012f0209]⟩,⟨2,0x4b798853d393e1e7159916c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020243013d0135013408]⟩,⟨2,0xa61567a6267460b881933c,0x1001010111200,[.raw 2 0x1f7757f 17 0x136020143013e013701350130012d020d]⟩,⟨2,0x5bc8b6df22dc28077fe5564,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104013a02]⟩,⟨2,0x348f3c518aac44c9a0b864,0x1102101010001,[.raw 2 0x17dddfd 12 0x13e02014301380136022208]⟩,⟨2,0xf35c9fa14538c5e8a961c4,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x135020543193c05390f370a3605320421081e041d041b14104117]⟩,⟨2,0x525242adcb6cdc798aa7468,0x1101101010002,[.raw 2 0x175ddff 8 0x13e020130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13464.length) := [(0x10ae3ecffbf02dad37e79692,13,49),(0x5657489f3291659f1a02382,13,62),(0xd9ae680366ec392672e3b30,14,14),(0x617be3eaf2f142ee24ce114,14,16),(0x8dea8b443ed9d9510f80b02,14,50),(0x2ff5e18dcf96922b222a6b8,14,64),(0xb8a4e17409e3b255619473c,15,48),(0xb8072e8807d4364d7430116,15,51),(0x435f28bafc59ea98b2e666a,15,64),(0x36f607cecf88dbee2565ad0,16,22),(0xec8dcf87f0af3e115499f46,16,54),(0x1139e5ddc4a1539c603abae6,17,65),(0xca9b0ac4cc48d1b7f6f3f82,18,60),(0x16cb2fd034e633055c8dc5e8,19,53),(0x12d8d3515bec97efedb85178,19,63),(0x8c873df34dbed51d55b9b56,21,46),(0x37dff187834e2fd6a4653bc,23,46),(0x9908a0c77680e089d91910,23,55),(0x1ef491008a01c241d29aedc,24,55),(0xb2a535a06fdbf5256524816,24,63),(0x19ebf7394edaca840201d08,25,25),(0x3fd95e036c8d3d1e5a09694,25,29),(0x95c5577e57be5127eb80cc2,25,53),(0x7d96196d5187a6de472144,25,55),(0x7240c30d0f9dd948428d2ea,25,61),(0x1b2cf0c1fd9bfdf9b258d6a6,26,60),(0x406526a722bc63a0440ab6e,26,65),(0x4c66a8a8cd4216b94f4cc56,27,55),(0x1326d2420b30a13379c055a8,29,44),(0x16dbfa669393e932bc7b7476,29,53),(0x73aadbd55bd2bfef9494a6a,30,55),(0x7483ab0e6f270388bae2d72,31,51),(0x3729c040a7a36c1dea19d324,31,55),(0xde287e14883ee38acb61a04,32,47),(0x6ada6bbe42137afe606e7fa,32,62),(0x263cba2b8f7b91ffc2cf9a48,32,67),(0x2bd56afbeeed35571e8697f2,33,46),(0x7eee005a783e8185c5cf65c,33,62),(0x9e87c915f127b218036be4,35,39),(0x70dddfa8e5907c29a52741e,36,38),(0x1336990ed150e4414bec515,38,46),(0x6c08735f390de3b225bd0c2,38,55),(0x372eb57ca9253ee7f827c76,38,60),(0xde0053de35ec4d84e7870,39,39),(0x23dc93bf1bdd7182eedb3d0,39,46),(0x3780680830a036f5dd6f59d,39,53),(0x11a96310121997527e26092,39,55),(0x2c4ccefd116ebf185da9e54,39,56),(0x171931b60281369c4e6f93f,39,60),(0x4effee5fd61433cfd7f61a0,39,63),(0x220294918e83789b9f45b04,39,67),(0x801ebfa82b105a80ff46499,40,46),(0x5c130c42e3728f438480270,40,60),(0x1d1974933e9e128644b976e,41,53),(0x301dbcfc04ba96b7484a957,41,55),(0x1e18f526d5dc2c635907441,42,46),(0x10d01310025cbcb6dcb6c0c,42,56),(0x48306ba186a493e6ccdfdfa,42,60),(0x21e1567f900bbd624d900f88,45,64),(0x2c2fd741bb27dffbff39b6c8,47,63),(0xd86769aa78abd117c103520,50,50),(0x378508022ab8c33466612e86,53,61),(0x4684e0fbc199ada8c1408466,65,65),(0xae1ad7df658686c1a747c8c,66,66)]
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
theorem conclusion : AffineWireTree.Solves t13464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13464

namespace W113Vega13.C00.N13465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x544daa4d927a3d6076fa,0x110101001112,[.raw 2 0x35ddf57 8 0x133020104014302]⟩,⟨2,0x51502c0144c2208139e,0x1100120111100,[.raw 2 0x17df55f 12 0x1390131012e020b08013802]⟩,⟨2,0x1f5e9ed8c6fb2bf08a22,0x1120100111100,[.raw 2 0x17df55f 31 0xf41193f143b0f370a3514333c2e46220a2104200e160c0f280b691b013802]⟩,⟨2,0x580ea6685d9095965a86,0x1001010110002,[.raw 2 0x1f775ff 8 0x143020133020104]⟩,⟨2,0x2344c5c349fabe70a962,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0x176842fdcd04d4bdeafe,0x1102100110100,[.raw 2 0x17df5df 10 0x13b020b040138020304]⟩,⟨2,0x240478b0be245e7e5000,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,0x1c75f703d6a9d1529ba8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0xe6a73ba55ebe1af0f8e,0x21011000011,[.raw 2 0x3f75ff5 31 0x138020f41193f143b0f370a3514333c2e46220a2104200e160c0f280b691b]⟩,⟨2,0x1bd731e3edc38eb7ac18,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802013b020b020306]⟩,⟨2,0x17dd698718c7ef05127e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020304]⟩,⟨2,0x172e92e5ba820c1de0fe,0x10110201110,[.raw 2 0x3dd7f57 19 0x14201390138013704030201020d0135020b04]⟩,⟨2,0xde57dfa1c205996f4b0,0x110110201110,[.raw 2 0x35d7f57 28 0x413c19392d371436193201271221101e081d081b341001af17013502]⟩,⟨2,0x1514d5b2dc1ae46a8e4,0x1001001211001,[.raw 2 0x1f7dd7d 26 0x135020304193f0a3d553978373c32232d02290a1b221001cd13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13465.length) := [(0x1afc5411bc09744137d50,3,14),(0x264f067adf3671d26b08,3,17),(0xed835a6d05d395e942cc,3,24),(0x33e2eed8bc2cfd696cd30,3,33),(0x8d0baffad5ebc039b5a,3,38),(0x12bbf535dd4a78755a0dc,3,59),(0xa49797e58d78186aadc4,11,14),(0x428ed3441702075f8224,11,64),(0x77d8d9cc0b4ca8bddcaa,14,49),(0x1b8876f05ede3e2e56cc,14,65),(0x5abd4ee55984941c8a4,15,55),(0x47e040dc266f0a036b0,16,16),(0x74ad838d291089880194,16,35),(0x331e766204a21c8fc2b6,16,46),(0x32a3b79a1084d0ca951c,16,51),(0xdccfc684c7755c40cb8,16,64),(0x3196840ecee84078cf42,17,62),(0x161d9885be32d73dcfba,18,46),(0x6f81484aa319a81001c4,18,60),(0x756d3e6079fbe3b642b8,18,63),(0x62a8307bd5646e05484e,22,46),(0xa488f1d9882a1f8a4538,23,46),(0xc781c7c346f72948fc6,23,55),(0x472e1d928ed26b742f2,24,39),(0x923fddc37442e1c0f4ac,24,55),(0xba210a60f183e76f8378,25,35),(0x551fe51853858f4398da,25,46),(0x57338301bac9ad3ee720,25,53),(0x70214e6e51ff22275814,25,55),(0x18b90c4afacba2f5710c,25,56),(0x22e6da980fe9c4b0e28c,26,55),(0x3ad02e088d548a1f4d2c,29,62),(0x5118877aad7365078446,30,55),(0xe11fe98d60bf2acfe0a,32,55),(0x1e94ff581887b9a96898,32,62),(0x9c94ff0a355fe1ded44a,33,46),(0x1791c53c47be0f4eacd60,33,55),(0xb1ce4e5034e3ca977938,33,62),(0x3d1c464bd53d154b810fc,35,36),(0xe57fa7fe40901cd67bdc,35,43),(0x23f53b9e63224ef4a396,35,47),(0x1183a61ba93b4c0b45d16,35,49),(0x3d0a1890f6449fd124b34,35,67),(0xc4bd56cfe25077017388,36,60),(0x1ee745419847f4068eeb0,36,63),(0x715c723f2b5ebc45f9aa,36,66),(0x1a65c62b9322f7110263,38,55),(0x6da1a4022941e959c8,39,39),(0xcc450ae05a43fba2af3,39,51),(0x1c951f0768e87813951,39,57),(0xa7c40728ac97c6454f6,39,59),(0xfa635d7c732dd797ce7,39,60),(0xe5c698743e597cac319,40,46),(0x5b81da239d13bb02df1,40,56),(0x80ac556fd7c24b87ce0,41,55),(0x374e198e6acef03edc4,42,56),(0x45bf9d117feafe65574e,44,53),(0x12ef851c29aa52f74e74d,44,62),(0x52066921d5a5a32f51f,45,49),(0xba69bec79f2251172b32,45,64),(0xa4a6b7c9d2a00fd611d7,46,51),(0xb0b817d61b27ca17ce83,46,53),(0x71f5c4f193369671d11b,47,60),(0x1d8759a2f938d9568e456,47,63),(0x14316ab51d2417af96f74,48,51),(0x142fcb9938f90e92e3c8,50,51),(0x5dc7c1bc262e51c2b2eb,50,62),(0x598b8664dbc93e72e517,51,51),(0x3c4e05b9c88ba7a1aeab,51,60),(0xa5f8e9ed064d00a8f9c,51,62),(0x86ab82047a10c4e5dafa,53,56),(0x51a3818cb27ac7f3ebfa,54,62),(0x1689b726a3954acc92220,56,56),(0xc72e868ccc6590c8c4a6,56,66),(0x1004254ed2f8232c464ef,60,60),(0x9d340aff4d9c46111af,60,61),(0xb2655f359da0c2603ab7,63,65),(0x2872d8619db711933f0b,65,65)]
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
theorem conclusion : AffineWireTree.Solves t13465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13465

namespace W113Vega13.C00.N13466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,68312,0x110101001201,[.raw 2 0x35ddf7d 8 0x13302013f020104]⟩,⟨2,58981,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,45739,0x1102100111100,[.raw 2 0x17df55f 12 0x13e01370136020308013802]⟩,⟨2,0x27d3d,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,46675,0x110101021001,[.raw 2 0x35ddf7d 10 0x13a020304013f020104]⟩,⟨2,8734,0x1102100110100,[.raw 2 0x17df5df 12 0x13e01370136060138020304]⟩,⟨2,3510,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040138020304]⟩,⟨2,0x1dc23,0x1001010211001,[.raw 2 0x1f77d7d 31 0x134020f383c371e35052e0a2d142c022714240c210220041e041902155a1b]⟩,⟨2,81424,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13b02012d020304]⟩,⟨2,19631,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x23792,0x12011000011,[.raw 2 0x3df5ff5 12 0x13802013e01370136020308]⟩,⟨2,45250,0x11012000011,[.raw 2 0x3d77ff5 10 0x13802012c020c020306]⟩,⟨2,0x19117,0x10110201100,[.raw 2 0x3dd7f5f 18 0x14101370136022402030a013e0223020106]⟩,⟨2,5299,0x10110201110,[.raw 2 0x3dd7f57 14 0x1390137012b020308013e022304]⟩,⟨2,1860,0x100101110200,[.raw 2 0x37dd5ff 6 0x12c02014002]⟩,⟨2,29996,0x110101200110,[.raw 2 0x35ddfd7 31 0xf383c371e35052e0a2d142c022714240c210220041e041902155a1b013402]⟩,⟨2,44991,0x110110201100,[.raw 2 0x35d7f5f 36 0x19641193f01963c019639019637019633192e012704266e1002ac0b03a9170135020104]⟩,⟨2,6598,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13466.length) := [(3435,0,0),(5081,0,1),(5453,0,2),(5131,0,3),(5315,0,4),(4772,0,5),(4287,0,6),(5012,0,7),(4201,0,8),(4055,0,9),(5962,0,10),(5738,0,11),(5744,0,12),(2782,1,1),(5256,1,2),(5106,1,3),(5016,1,4),(5167,1,5),(5762,1,6),(4879,1,7),(5264,1,8),(5046,1,9),(4961,1,10),(4761,1,11),(5099,1,12),(0x888f6,1,50),(0xf3ccf,1,62),(2620,2,2),(5144,2,3),(5118,2,4),(5075,2,5),(5106,2,6),(5087,2,7),(4948,2,8),(4916,2,9),(5345,2,10),(5179,2,11),(5283,2,12),(2572,3,3),(5138,3,4),(5147,3,5),(5156,3,6),(5149,3,7),(5142,3,8),(5156,3,9),(5169,3,10),(5153,3,11),(5175,3,12),(4708,3,26),(0x1016ac,3,44),(0x3b9709,3,45),(59815,3,51),(0x229e25,3,54),(88739,3,57),(0xe145c,3,60),(2598,4,4),(5087,4,5),(4850,4,6),(5239,4,7),(4994,4,8),(5052,4,9),(5295,4,10),(5305,4,11),(5203,4,12),(2607,5,5),(5323,5,6),(5184,5,7),(5323,5,8),(5379,5,9),(4968,5,10),(5016,5,11),(5022,5,12),(3304,6,6),(4823,6,7),(5786,6,8),(5490,6,9),(4471,6,10),(4345,6,11),(4809,6,12),(0x66aac,6,55),(2641,7,7),(5120,7,8),(5286,7,9),(5158,7,10),(5294,7,11),(5094,7,12),(2839,8,8),(5718,8,9),(4689,8,10),(4747,8,11),(4798,8,12),(2925,9,9),(4665,9,10),(4877,9,11),(4764,9,12),(2789,10,10),(5518,10,11),(5466,10,12),(0x11c97d,10,46),(2807,11,11),(5394,11,12),(0x8c86c,11,51),(2705,12,12),(0x1cde4,14,51),(74402,14,62),(2268,17,39),(0x2d5fa,17,62),(17854,20,46),(62242,21,65),(18145,22,46),(0x4efd5,22,65),(0x278f1,27,55),(81903,28,46),(0x43c6b,29,53),(0x2cdfc,30,46),(0x52312,30,55),(0x3df99,31,46),(0xd8735,33,36),(21111,33,46),(20842,33,49),(0x732a6,33,55),(0x43961,33,62),(0x44f437,35,36),(0x1f20ee,35,43),(0x7751c,35,49),(0x1a3d41,35,51),(65896,35,53),(0x3515c,35,62),(0x23ed63,36,46),(0xb7c66,36,54),(0x1348bb,36,55),(0x196157,36,64),(0x1b6280,36,65),(40819,38,55),(19053,39,59),(0x1dc2e,43,45),(1176,43,55),(0x24deb,43,65),(0x1c4e4,44,47),(0x71c5a,44,53),(0x4ad66,44,62),(0x11216f,45,49),(0xa3ae5,45,50),(0x2ea23,45,51),(0x7c2de,45,55),(25265,45,62),(0x6aaf6,45,65),(0x43780,46,46),(1485,46,48),(0x11f790,46,51),(0x2dfd8,46,55),(0x1b7812,46,56),(0xe6f77,48,65),(0x31995,53,56),(0x3a4c9,53,60),(0x1015f9,55,56),(0xc889a,55,57),(0x2648c,55,65),(0x4d6cc,56,56),(0x12ac0e,58,65),(0x805ee,62,63),(0x96f40,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(896,![40,-9,7,0,7,-8,-32,1,-24,-23,22,20,16]),(706,![24,33,13,0,-8,-4,40,-23,-7,-25,2,-19,10])]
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
theorem conclusion : AffineWireTree.Solves t13466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13466

namespace W113Vega13.C00.N13467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x234a56486173c42c999874,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,0xb9d53cca9e615807ef3786,0x120101010001,[.raw 2 0x37dddfd 12 0x13a0201370136012b020308]⟩,⟨2,0x58d970cfaa239eb060236,0x120101011001,[.raw 2 0x37ddd7d 12 0x13a02030401370136012b06]⟩,⟨2,0x3549d8f65f8ee22e23eb2e,0x110101010002,[.raw 2 0x35dddff 8 0x13a020131020304]⟩,⟨2,0x13058e597b29a8d8085290,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x251f0e1b8b39e03d07e0e8,0x110101001211,[.raw 2 0x35ddf75 8 0x133020104013f02]⟩,⟨2,0x3650f432500c260bc43fd8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020304013202]⟩,⟨2,0x25539beeca21629a2e9cce,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x6bdb508d642d9e7e15a28,0x1102110000,[.raw 2 0x3f5f5ff 18 0x140013b01380203080131012e012d020308]⟩,⟨2,0x1b9bc37e76b1b09e9b2c5e,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x140013b012b020308012d020304]⟩,⟨2,0x41eaddfa6243af6efff32c,0x1102111000,[.raw 2 0x3f5f57f 16 0x140013b01380403080131012e012d06]⟩,⟨2,0x1b909c7c9304b5b02f7d84,0x110101211000,[.raw 2 0x35ddd7f 31 0x4b405f3c1938463701a52e01270a211c20121e121c1219141601eb19013102]⟩,⟨2,0x582d4753ef92d663502c8e,0x110101210000,[.raw 2 0x35dddff 34 0x1b4401e3f3c3c1e3a01b43801b4375a3501962e05294a20240f03c7170131020304]⟩,⟨2,0x35c457fadb50b83d7a997c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602013a020104]⟩,⟨2,0x422783a05aad14a1b2dfa4,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x31983c588a3d7bf55e6970,0x110121001011,[.raw 2 0x35ddf75 10 0x1320224020306013f02]⟩,⟨2,0x3bd4164c421224bb6dbb30,0x1001010211001,[.raw 2 0x1f77d7d 29 0x134020540053819370a35052d052c01270a2406210220021902152819]⟩,⟨2,0x16c55f11e7eefc3a6cdd0c,0x1101201010001,[.raw 2 0x177ddfd 12 0x13e0201390137012b020308]⟩,⟨2,0x64bd68a580d38991fcc630,0x1001010110200,[.raw 2 0x1f775ff 8 0x13f020133020104]⟩,⟨2,0x43744408e00f17b366064,0x21011000011,[.raw 2 0x3f75ff5 31 0x13802053c233b053a23371433052f3c2e282304210c1a0816100f280b5f1b]⟩,⟨2,0x26a1d57adaf519fe40464,0x11021000011,[.raw 2 0x3d7dff5 10 0x1380201360224020b06]⟩,⟨2,0x6b55b500116355ad533fc,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x23f2a11312cc8d688d5398,0x11012000011,[.raw 2 0x3d77ff5 12 0x138020131012e012c020308]⟩,⟨2,0x9364b5a3b3621faa02f6c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x79e905af550336ee3d214,0x1102101010001,[.raw 2 0x17dddfd 12 0x13e02013801370136020308]⟩,⟨2,0xf30c7e9bd25e5ed62359c,0x1101101010002,[.raw 2 0x175ddff 8 0x13e020130022304]⟩,⟨2,0x21c8902bdaf6187972d954,0x10110201110,[.raw 2 0x3dd7f57 14 0x1390137012b020308013e022304]⟩,⟨2,0x4adf797ac18bcc2c5037e,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d020140013b012b040308]⟩,⟨2,0x62c970d7426476ca68b02,0x110012001111,[.raw 2 0x35f7f55 14 0x12d0203040140013b012b020308]⟩,⟨2,0x16b5c0505eb2c627f9ec94,0x1110012000111,[.raw 2 0x15f7fd5 16 0x131012e012d060140013b0138040308]⟩,⟨2,0xa37bca6d5368497dfc9bc8,0x100201110000,[.raw 2 0x37fd5ff 25 0x14002053e14300a2f052e021d021a02180614080e0a031e15]⟩,⟨2,0x1e46ab8bbc0a4f3df06ae4,0x12010101110,[.raw 2 0x3df7757 12 0x13801370136020308013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13467.length) := [(0x52f6cfbbffd60d7924da48,13,29),(0x1bfc5d92735acd5769a6310,13,62),(0x70e988cf1e5ee74c1e7e40,14,14),(0x15fc82d2baab6c7581e124,15,48),(0x390f3aeb00586b1443c74,16,48),(0xbc31941e674731e6a59f1c,17,64),(0x72c267de5aab927d6d98cc,18,46),(0x7bd7ab34828c905bcb0ca4,21,55),(0x28db37c4bce97eeff42094,21,56),(0xa505f252617086cf52428,22,22),(0x5708b2f84edd2292133c38,22,60),(0x48747ab511fdc3e4171048,23,46),(0x1afbd8e1ee0b327f60f1e0,23,55),(0x59446e8fd1e964c4399164,23,64),(0x923163583e5cf81146968,24,24),(0x1488a4113d3c1128fa6b38,24,39),(0x948ac51fd2c5c0ecc00e0,24,46),(0x5048a9799e203e9b6bab58,24,63),(0xe7ffb8bcc943692fe39b28,24,64),(0x52118da0bfac80eaa39b98,25,29),(0x507c2c9dd1d2e162695688,26,26),(0x8472ac42d8fb85e035fd7e,26,49),(0xab3753e24a6b4d12672784,26,62),(0x5617df20ca92bac8134c98,28,55),(0x2b7a15abc5ffbd45efa2bc4,29,64),(0x2b72c7099b5fa7c8c818a4,30,55),(0x173bc0f7ed3ab9adcd07d1a,31,45),(0xce3cde95ac2acb2d992b28,31,46),(0xca3a8895c874e9e72d57e4,32,47),(0x13b0c6e8f360ee6b95f0bec,32,48),(0x9ecc6d11413ddde19bb2ac,32,62),(0x585aa3084ffdc2c7c5c90,33,33),(0x25b4aff05ecddc26ea3e2d0,33,46),(0x9695ac1ba2aa90087e5ca0,33,55),(0x1804e89a8f7f68db606d198,33,64),(0x7298b31da06e3986ebb36,38,55),(0xf620a14a3fa496860cf20,38,64),(0x1e2f9f489a0f548bda0c,39,39),(0x3f5995e90f6988995ba654,39,46),(0x229ed05facde8d7de1a79e,39,48),(0x6bc2c122ee466c1803b12,39,51),(0x37799d5d504aca84c3ea50,39,55),(0x3176418e88d6e4ec8330a8,39,56),(0x182cbce81c55d062390d08,39,63),(0x19e0cf19e164372c84114e,39,64),(0x28863b1b617c4ff1fbc76e,40,46),(0x102bb7533650b8716461d8,40,55),(0x18b266296f99b4ba392316,40,56),(0x170e6984a95d9b972a0b5a,40,60),(0x129a8620615fa992d0ea2,41,55),(0x20182c6308edf3447a5d00,42,46),(0x13cbbcce96684f2835282,42,55),(0x155336e431cd75822cd516,42,56),(0xe1ae6674be295de1ce2943,47,54),(0x20dce1c509d9bea0c34d463,47,63),(0x28a44b091f8ecd280bef40,51,51),(0x2e35070c6add417db1cc36,53,53),(0x835746785dd65e1f61a6ac,53,59),(0x102e62687d165e49cfc1584,56,56),(0x4dac928bbd6092dadfac98,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13467

namespace W113Vega13.C00.N13468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x460979b76e88c9cb188106,0x21011000011,[.raw 2 0x3f75ff5 29 0x138020a3a4b3723360f35053419330f2f412e021c121a0e0f060e5f19]⟩,⟨2,0x97bcf42340d24e56b386b8,0x12011000011,[.raw 2 0x3df5ff5 12 0x13802013f013e0137023608]⟩,⟨2,0x11ff2d7bfc55f87f182dba,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013f013b013606]⟩,⟨2,0xc2f5e747c323a9ac532e6,0x11021000011,[.raw 2 0x3d7dff5 10 0x138020139020c020b06]⟩,⟨2,0x4530251988996335690028,0x110101000211,[.raw 2 0x35ddff5 10 0x13f013b012d06013602]⟩,⟨2,0x12d7cf5369206933e01622,0x110121000011,[.raw 2 0x35ddff5 10 0x13f013d012d06013602]⟩,⟨2,0xef2b1da7387024b4ad6a96,0x110101000112,[.raw 2 0x35ddfd7 10 0x13f013b012d06013402]⟩,⟨2,0x33624ca4e7b2abb60ebf08,0x100102111100,[.raw 2 0x37df55f 10 0x13f0136012c06012b02]⟩,⟨2,0xae5c988a8e1953603d3390,0x120101010001,[.raw 2 0x37dddfd 12 0x13a02013f01370236012b08]⟩,⟨2,0x4fa2103c423de359da4d20,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013f013b013606]⟩,⟨2,0x2b4068ed9b0f5eefab7af6,0x110101011002,[.raw 2 0x35ddd7f 20 0x1e3f3c3c3c3a1e333c2e0128162101af0f013102]⟩,⟨2,0x6565834aeead8447b6b678,0x110101001012,[.raw 2 0x35ddf77 10 0x13f02013a0136013106]⟩,⟨2,0x8faf9ada491c869c479a8c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13f013b013606013202]⟩,⟨2,0xcad4e9d5bb2407d197eb24,0x1001010111002,[.raw 2 0x1f7757f 10 0x13402013f013b012d06]⟩,⟨2,0x2bb214e3f7c6ed6447658c,0x110110201110,[.raw 2 0x35d7f57 28 0x413c19392d371436193201271221101e081d081b341001af17013502]⟩,⟨2,0x4dfe32acae6dc398c2ad3a,0x110101211000,[.raw 2 0x35ddd7f 34 0x2933f04d83c323802f737058a2e322c072902280b2702b62001821908fe17013102]⟩,⟨2,0x11c5adf4646403c12f3a92,0x120100111100,[.raw 2 0x37df55f 23 0x143c0a3a2d3723360a33142e0621021c020f3213012b02]⟩,⟨2,0x802cb45dcd067c421c609a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1df405657c8a45e60eb26a,0x1120100111100,[.raw 2 0x17df55f 29 0xa3a4b3723360f35053419330f2f412e021c121a0e0f060e5f19013802]⟩,⟨2,0x458146533065e6ea84a196,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d02013f013d013606]⟩,⟨2,0x24778921aef04dd1b39cc6,0x10110201110,[.raw 2 0x3dd7f57 16 0x13f013901370136012b0a013e022304]⟩,⟨2,0x3a330022c24b6c7d95914,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13502413c19392d371436193201271221101e081d081b341001af17]⟩,⟨2,0x39d7da32f76d66b85af19a,0x110101200110,[.raw 2 0x35ddfd7 32 0xa3f19386e372835052e142d282c0427282414210a200c19061501aa1b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13468.length) := [(0x1a301b8ff7f4d4c9c2da938,1,26),(0x107ac75b0286250edaee2c,11,19),(0x53747f7265d8bc573effd58,11,26),(0x1a821690d50d4e9c39fea20,13,35),(0x285c80125757ccc96dc016a,13,63),(0x9295264959cb330f1a50e8,14,14),(0x72525c71d2ea1e4cfd9264,14,45),(0x24bc0ee4e5e56bff4de64e4,14,55),(0x1790afe283ae7ea4187e534,14,62),(0xf2da6b7108ca1f79650a70,16,35),(0x64a7ce5e7e57d0fe6edc62,16,45),(0xd07f2042f90af1b5244a9c,16,51),(0x3692e05a42604b0ecad1874,16,54),(0xa26d96b5c03d22f99b0624,17,44),(0x678787aa3c5ff1f89d6f5a,17,62),(0x1b404138e89a5955e397578,18,35),(0x52cf656f941292701c2bd6,21,46),(0xab5fa97d403a68f3248408,22,36),(0x16882af176c050a2990b22e,23,46),(0x169d1f59bec76197d969548,24,55),(0x10ef7c9a74d480d2baf9920,24,57),(0x21c8099aa6efd8ce8464622,24,59),(0x1f6d68040d1ccf5fdaf258,25,29),(0x5484b5a2ec91547e27c4618,25,35),(0x6c18ebdf77547335795ce2,25,55),(0x88c7112d0f4944d85de2c,26,26),(0x41d4bbd1240e9f175e20450,26,35),(0x1218b4831c039674b9073dc,26,46),(0x6cdb4931b8953bf95ee0de,26,55),(0x127ec088dfc89f0da3b29bc,26,63),(0x40cc6b460799afb413dd6e,28,46),(0x2562a32618eed20a255da34,29,44),(0x58502519fb8c7b88727798,29,62),(0xee461e57345cdba7023366,30,46),(0x315ecbd1fd793cea3e519be,30,55),(0x10d15348f8c2df6bd3aedd2,31,55),(0xc4245f47dfb87825524d4,31,60),(0x2c801edeb6f5e312633d66c,32,36),(0x1dab5d6df01d2f981a1e7a2,32,63),(0x247ba9c8693e956a34ed146,33,46),(0x2352e3a3d8bf387edaf179e,33,55),(0x84e2f57c2faf2190f1cf42,33,62),(0x8e3b1c633d9273e71133ba,33,63),(0x322deeca671c64df85a6d4,35,40),(0x439b6ba0c8a03c1eb994b3e,36,51),(0x24e59396f6b060c386dd55,38,55),(0x393235397e2fbdb35dbc7e,38,63),(0x16ed524cefc84b1e90981,39,39),(0x370f710b6b59056991d0af,39,46),(0x292f6fd295baed633c415f,39,51),(0x256aed2f6e7293f23a1e75,39,59),(0x35db835d9f7a0e5b5fe593,39,60),(0xb5be00dd1178d671730d1,40,45),(0x1bd814890dfda87ddafed3,40,46),(0x2bb843d6556f2bc0ddb8e9,40,60),(0x4702707d339d8c79476bc8,41,46),(0x84bcc5e8e6478d37e221d,42,46),(0x34eb338c6d7f8ea18e7ddd,42,55),(0x5358213d96cb5519cdb4f2,42,56),(0x2b50bfbeab5d66534b839c,43,56),(0x2e7ddab3132424a3f721c8d,44,59),(0x28cd991207e87bc8d00b8f5,44,62),(0x2db3eb3d6c7aa9c3ebce852,47,57),(0x1077cb6647b0ca4fe184ab4,51,51),(0x11b45b039c69d64b7ad6670,51,57),(0x16682a2db5b949c809bdbe,51,61),(0x3cae787dcd06b1a689e2fa4,56,56),(0x15a122b8107346794164972,56,61),(0x1b8f8393bbd0360fffd7ce7,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13468

namespace W113Vega13.C00.N13469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2d003,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,18952,0x1102100111100,[.raw 2 0x17df55f 10 0x13b020b020306013802]⟩,⟨2,0x38288,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020136020104]⟩,⟨2,24668,0x110110201100,[.raw 2 0x35d7f5f 14 0x13e013d0133020b080135020104]⟩,⟨2,24793,0x1001010211001,[.raw 2 0x1f77d7d 30 0x13402053e05385a372d35052e2d2c232b02271021041f0c1e0219018219]⟩,⟨2,27970,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13e013d0133060135020b020106]⟩,⟨2,50122,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,32440,0x10110201110,[.raw 2 0x3dd7f57 25 0xf3e0539053705300a24021e021d021704141e130135020b04]⟩,⟨2,71263,0x110101200110,[.raw 2 0x35ddfd7 30 0x53e05385a372d35052e2d2c232b02271021041f0c1e0219018219013402]⟩,⟨2,83307,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x2291d,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802013b020b020306]⟩,⟨2,33735,0x11012000011,[.raw 2 0x3d77ff5 12 0x138020131012e012c020308]⟩,⟨2,8342,0x1020010101110,[.raw 2 0x1ff7757 30 0x13e0131012e06233c2d3b233a233314320a2e01280126221d0a0e018215]⟩,⟨2,2646,0x1010010201110,[.raw 2 0x1df7f57 36 0x13e0131012e06193d553c053a0f38143705351433193219316e2c022a241d301201d71b]⟩,⟨2,65818,0x1021010101110,[.raw 2 0x1f77757 12 0x13e0131012e020908013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13469.length) := [(5319,0,0),(8646,0,1),(8621,0,2),(9643,0,3),(10450,0,4),(9419,0,5),(8590,0,6),(11301,0,7),(11903,0,8),(11201,0,9),(12079,0,10),(9538,0,11),(7903,0,12),(4899,1,1),(10993,1,2),(10787,1,3),(10784,1,4),(10839,1,5),(9912,1,6),(10481,1,7),(11489,1,8),(11457,1,9),(9275,1,10),(10158,1,11),(10407,1,12),(4829,2,2),(9392,2,3),(11313,2,4),(10438,2,5),(10785,2,6),(10678,2,7),(10778,2,8),(11352,2,9),(9902,2,10),(10237,2,11),(9820,2,12),(4630,3,3),(10897,3,4),(10176,3,5),(11051,3,6),(10740,3,7),(10326,3,8),(10796,3,9),(10606,3,10),(0x628fed,3,11),(9540,3,12),(0x2b15f6,3,44),(0xfdb43,3,59),(0x22fc4e,3,60),(5129,4,4),(10853,4,5),(11046,4,6),(10101,4,7),(9905,4,8),(10081,4,9),(9749,4,10),(10668,4,11),(11241,4,12),(5325,5,5),(10589,5,6),(10412,5,7),(10494,5,8),(10866,5,9),(9834,5,10),(10419,5,11),(10680,5,12),(4586,6,6),(10477,6,7),(12183,6,8),(11683,6,9),(9335,6,10),(9860,6,11),(10003,6,12),(1276,6,46),(5118,7,7),(10054,7,8),(9872,7,9),(10694,7,10),(10597,7,11),(10840,7,12),(4323,8,8),(9050,8,9),(10658,8,10),(11139,8,11),(11294,8,12),(4729,9,9),(10008,9,10),(11069,9,11),(11918,9,12),(5937,10,10),(10229,10,11),(9742,10,12),(5081,11,11),(10105,11,12),(0x378f8,11,47),(0x597a8,11,48),(0x257cec,11,49),(5054,12,12),(0x90609,12,62),(4686,14,39),(60325,14,46),(1996,14,53),(0x4b447,14,55),(0x45845,14,56),(55789,16,51),(0x22fa6,16,62),(0x3d291,18,46),(0x65b38,18,59),(58275,21,46),(0x1e0e3,24,55),(0x2f9ae,28,46),(0xe974c,29,36),(59710,29,46),(0x263aa,29,55),(0x3facd,31,46),(62592,33,36),(414,33,39),(0x234ac,35,47),(0x1a400,35,51),(0x1370c6,36,46),(0x2153e9,36,51),(0x25a75c,36,54),(0x2ed762,36,62),(10151,39,46),(7373,39,51),(17716,39,53),(20047,39,55),(5256,39,58),(24080,39,60),(27460,39,62),(0xc032f,43,62),(0x923cb,44,47),(0x19bead,44,55),(0x7ac50,45,51),(0x8234b,46,46),(0xb70aa,46,51),(0xe992c,46,55),(0x124350,46,56),(0xb03c1,47,62),(0xda235,48,62),(0x73519,50,51),(86997,50,53),(0x40f5a,50,55),(0x6da90,50,62),(0x35b59,51,55),(0x325f9,51,56),(39628,51,61),(0xb5c77,51,62),(7131,52,53),(0x1516d7,53,56),(0x96210,53,60),(0x519bb,53,61),(0x2ce95,55,55),(0x18494d,55,56),(0x2a240,55,57),(93063,55,62),(0x57ac3,56,56),(0x3e7e8,59,60),(96334,60,60),(0x5d730,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(273,![39,-23,-12,-5,-21,-6,-24,7,-12,-12,40,3,11]),(202,![24,40,11,13,8,0,4,-16,-15,-18,-6,6,29]),(560,![1,24,-34,-40,9,-10,35,6,-24,-6,17,5,-21]),(15344,![4,1,2,1,-2,1,3,-1,-4,-3,1,2,3]),(888,![40,10,21,11,-21,7,29,-10,-38,-33,5,17,31]),(1954,![40,-19,-22,-5,-10,-20,-6,7,2,-14,34,-6,-38])]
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
theorem conclusion : AffineWireTree.Solves t13469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13469

namespace W113Vega13.C00.N13470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4a966,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390131012e06013202]⟩,⟨2,0x1999c,0x21011000011,[.raw 2 0x3f75ff5 23 0x1380214370a3605350a33052f0f2e041a040f020d1913]⟩,⟨2,0x1eb27,0x1001010211001,[.raw 2 0x1f77d7d 31 0x134020f383c371e35052e0a2d142c022714240c210220041e041902155a1b]⟩,⟨2,0x1bfb9,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013a0138012f012e012c0a]⟩,⟨2,45288,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a0138012f012e012c0a012d02]⟩,⟨2,0x1df18,0x110101200110,[.raw 2 0x35ddfd7 31 0xf383c371e35052e0a2d142c022714240c210220041e041902155a1b013402]⟩,⟨2,81369,0x110101210001,[.raw 2 0x35dddfd 30 0x1e395037503537340f33142e462d0328782428230e20201d019119013a02]⟩,⟨2,99974,0x1001010201110,[.raw 2 0x1f77f57 30 0x13a021e395037503537340f33142e462d0328782428230e20201d019119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13470.length) := [(12002,0,0),(25644,0,1),(25053,0,2),(25413,0,3),(25440,0,4),(25815,0,5),(25215,0,6),(25557,0,7),(24636,0,8),(24499,0,9),(24993,0,10),(24426,0,11),(25696,0,12),(12359,1,1),(25143,1,2),(25287,1,3),(25334,1,4),(25159,1,5),(24507,1,6),(25053,1,7),(25784,1,8),(25293,1,9),(25017,1,10),(25118,1,11),(25006,1,12),(0x38a968,1,46),(0x8f112,1,58),(12574,2,2),(25238,2,3),(25241,2,4),(25259,2,5),(24978,2,6),(25198,2,7),(25259,2,8),(25095,2,9),(25064,2,10),(25005,2,11),(25181,2,12),(12396,3,3),(24731,3,4),(24662,3,5),(25818,3,6),(25028,3,7),(24724,3,8),(25393,3,9),(25458,3,10),(25699,3,11),(24975,3,12),(0x3c535,3,44),(12329,4,4),(24606,4,5),(26005,4,6),(24977,4,7),(24593,4,8),(25423,4,9),(25509,4,10),(25800,4,11),(24996,4,12),(12184,5,5),(25912,5,6),(24839,5,7),(24877,5,8),(25725,5,9),(25482,5,10),(26003,5,11),(24732,5,12),(11782,6,6),(25252,6,7),(26399,6,8),(24848,6,9),(24612,6,10),(24323,6,11),(25305,6,12),(12494,7,7),(25297,7,8),(25435,7,9),(25196,7,10),(25457,7,11),(24879,7,12),(11937,8,8),(25019,8,9),(25628,8,10),(25506,8,11),(25360,8,12),(12330,9,9),(25033,9,10),(24577,9,11),(25576,9,12),(12423,10,10),(24745,10,11),(25183,10,12),(0x4a46d,10,36),(12108,11,11),(25582,11,12),(0x8291b,11,45),(0x17d2b4,11,48),(0x3d246,11,52),(12400,12,12),(33836,13,51),(49920,13,55),(0xa6083,14,35),(0x34746,15,51),(16703,15,53),(0x1c938,16,53),(54168,17,46),(0x51c13,17,55),(0x4c287,18,46),(0x7b8e9,18,53),(0x2954f,18,57),(87276,19,53),(0x1c960,20,46),(0x43c32,20,55),(0x1b861,23,55),(34242,24,55),(0x1e095,24,56),(0x45d2a,25,55),(0x338e6,25,58),(0x43d5b,27,55),(0x23b47,28,53),(0x382c9,29,35),(0xa8f2b,29,36),(14897,29,46),(0x6d218,29,53),(63144,29,55),(0x22bbd,30,46),(0x62794,30,55),(0x6bd08,32,46),(0xe33ac,33,36),(0x2f544,33,46),(64970,33,53),(0x482a1,33,55),(0x41b2b,33,58),(0xa59f0,35,36),(46339,35,49),(0xf90af,36,45),(0x12c2b1,36,46),(0x209068,36,51),(0x18cae,36,52),(0x4b6049,36,54),(0x154d90,36,56),(0x1440c6,36,57),(0xb1f25,44,55),(0x8a442,44,56),(0x32e88,44,57),(0x4e80c,44,58),(0x5fc00,45,47),(0x1b6d3,45,49),(0x1d1f9,45,51),(79682,45,58),(94798,46,47),(0x5e4b1,46,51),(0xf2ed6,46,53),(0x2ccc2,46,55),(0x402ae,47,53),(0x144703,47,57),(0x3061b,48,49),(0x4b328,48,53),(0xf77ed,50,51),(0x21e4f,51,52),(0xb152f,51,56),(0x99cee,51,57),(0x8d430,52,53),(0x4ce2c,53,57),(0x82817,54,58),(0xe69f2,56,56),(19621,56,57),(0xcd9dd,56,58),(0x219e7,57,57),(46564,57,58),(0x37204,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37442,![2,4,3,0,3,-2,-1,-2,-1,-1,-1,1,3]),(597,![30,-29,5,-9,-11,9,-25,19,-24,-27,40,6,32]),(502,![40,-24,0,0,3,-14,-22,-14,36,20,-4,14,-19]),(2698,![16,8,5,-21,-25,-29,40,-8,-25,16,17,32,-11])]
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
theorem conclusion : AffineWireTree.Solves t13470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13470

namespace W113Vega13.C00.N13471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2e7432f53031ac6af8,0x110101000211,[.raw 2 0x35ddff5 10 0x1390130012c06013602]⟩,⟨2,0xe3e2b8b7b57e18cd0,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x23fb2ee4ac11ff951a,0x21011000011,[.raw 2 0x3f75ff5 25 0x1380205390f370a3605350533052f0a2e0221021a060f1915]⟩,⟨2,0x9ef3f75526db9fdda,0x11021000011,[.raw 2 0x3d7dff5 10 0x1380201360224020b06]⟩,⟨2,0x8b998980398ec7da,0x11012000011,[.raw 2 0x3d77ff5 12 0x138020131012e012c020308]⟩,⟨2,0x213e35e94e708f8862,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340201390130012c06]⟩,⟨2,0x390543dbadaa05daa,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360201390130012c06]⟩,⟨2,0xa94e2980a40a644c8,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013802]⟩,⟨2,0xf11e39723f3db77f0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x1573b85f8bac8aa38,0x111021000011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x6474f4b3c1e2e4dd2,0x1001010211001,[.raw 2 0x1f77d7d 31 0x134020f383c371e35052e0a2d142c022714240c210220041e041902155a1b]⟩,⟨2,0x396eb584b99e77b22,0x1100102111100,[.raw 2 0x17df55f 12 0x131012e012c020308013802]⟩,⟨2,0x454fe7ece2ddc264c,0x110110201110,[.raw 2 0x35d7f57 10 0x1370207020306013502]⟩,⟨2,0x7a7b839fe6755c26e,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013502]⟩,⟨2,0x8f14b48102102536a,0x110101200110,[.raw 2 0x35ddfd7 31 0xf383c371e35052e0a2d142c022714240c210220041e041902155a1b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13471.length) := [(0x24268149a4ebd33c2c,1,33),(0x1caa0ae29181b3eb6c,1,35),(0x87e02f4f4ddc45c5d4,3,13),(0x982bbf562c15581f4,3,30),(0x7843929abe1d475ae4,3,32),(0x2721ebe8c5e983ca738,3,35),(0x4e24ccc8ae20a9ccd0,11,51),(0x798514bbd2482602c,13,48),(0x2ccb849712e27b6bc4,14,36),(0x2ce9960cb67e709ff2,14,57),(0x1a2e6570f713e75224,15,36),(0x27130fa969cb6a9d2a,15,55),(0x14dac8f961b32af6cc,16,35),(0x5a6a5ed9120909cb40,16,46),(0x43733f1ee43d1916b8,16,52),(0xcefa2ef5b46c05da2,16,54),(0x1573a9885d63fd4a5a,16,55),(0x274e3ba0ae6e8f59c6,18,44),(0xac034ca470e1eef3c,18,50),(0x4301901221efcc5ae,18,51),(0x2b5a46cd19d6c2f5ea,18,56),(0x5492cd9eb75055b9e,19,57),(0xc9d69c9be442b333a,21,55),(0x276cff28a38d9da8cc,22,46),(0x1604f64e629726cefc,24,24),(0x332956af8e9ed390,24,39),(0x25ad3eba57e73ec14,25,33),(0x9283af913b8df934c0,25,35),(0x365da0f99f68e7cde6,25,46),(0x640a3111a6f78134a0,25,55),(0x311095d1d6689bf022,25,57),(0x17cb17263eef28a8a4,26,26),(0x9d86cbddfab3fd1264,26,35),(0x1e165a9149b42a5a6c,26,45),(0x4e5b4deb80c88ac880,26,46),(0x3d2a76e938bebf5374,26,55),(0x104617a679c46fb81c,27,57),(0x4f7bdc2131cebd89c2,29,44),(0x763f2a39c07b47324,30,55),(0xfc949370a0631182f0,32,36),(0x2286298a3a806e5be2,32,46),(0x204b647448487bd804,32,55),(0x488cd58c1300b484b8,33,35),(0x45c5181f9507c0a998,33,46),(0x56d3c01134d8de4b90,33,57),(0x5f3366323912e134a0,35,46),(0x1a98b3bef563bd32988,36,51),(0x83458520afe5e702c6,36,53),(0x34e6d018b9b1d2e46,37,51),(0x9aca6fbf589d4bfac,38,55),(0x1abc7f5add9e37aa,39,39),(0x37192b63e1f2da67a,39,50),(0x1ebe53edb96d156c,39,51),(0x612e3a5c8b6f8992e,39,56),(0x4bb94d3b5a336e79,40,57),(0x33cd731a396995eeb,41,57),(0x1e59a32bf293fdfd7,42,51),(0x7984b23227114293,42,57),(0x1dab1cf4c58229ef1,44,47),(0x3105d8fe6c843d5163,44,51),(0xab10659b7d82bd11bf,44,57),(0x184c7e841d2560d80e,45,47),(0xcb5f3137f620db629e,45,48),(0x95ff9e208d762f2175,45,55),(0x101e1eb1879d6d3ff3f,45,57),(0x5d7b2fb2a948af4603,46,46),(0x561196b98da900976a,46,47),(0x92770e04fe008f6856,46,53),(0x22a73770c181d1a033,47,53),(0x1dd13c9944a87874d9,47,56),(0x8334e98c14b538562e,50,51),(0xb2de7a4451fea10144,52,52),(0x36ab83cf0c9d18bf0d,53,53),(0xf3dd9ad58995e63f4b,53,56),(0x92e50c72931f40b1a,53,57),(0x853cb44400bae09ee2,54,55),(0x8e632c5b8cac9f621e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13471

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13471 : AffineWireTree.Solves t13471 goal := N13471.conclusion
theorem solve13470 : AffineWireTree.Solves t13470 goal := N13470.conclusion
theorem solve13469 : AffineWireTree.Solves t13469 goal := N13469.conclusion
theorem solve13468 : AffineWireTree.Solves t13468 goal := N13468.conclusion
theorem solve13467 : AffineWireTree.Solves t13467 goal := N13467.conclusion
theorem solve13466 : AffineWireTree.Solves t13466 goal := N13466.conclusion
theorem solve13465 : AffineWireTree.Solves t13465 goal := N13465.conclusion
theorem solve13464 : AffineWireTree.Solves t13464 goal := N13464.conclusion
theorem solve13463 : AffineWireTree.Solves t13463 goal := AffineWireTree.combine t13463 l13463 goal solve13464 solve13465
theorem solve13462 : AffineWireTree.Solves t13462 goal := N13462.conclusion
theorem solve13461 : AffineWireTree.Solves t13461 goal := AffineWireTree.combine t13461 l13461 goal solve13462 solve13463
theorem solve13460 : AffineWireTree.Solves t13460 goal := AffineWireTree.combine t13460 l13460 goal solve13461 solve13466
theorem solve13459 : AffineWireTree.Solves t13459 goal := AffineWireTree.combine t13459 l13459 goal solve13460 solve13467
theorem solve13458 : AffineWireTree.Solves t13458 goal := AffineWireTree.combine t13458 l13458 goal solve13459 solve13468
theorem solve13457 : AffineWireTree.Solves t13457 goal := AffineWireTree.combine t13457 l13457 goal solve13458 solve13469
theorem solve13456 : AffineWireTree.Solves t13456 goal := N13456.conclusion
theorem solve13455 : AffineWireTree.Solves t13455 goal := AffineWireTree.combine t13455 l13455 goal solve13456 solve13457
theorem solve13454 : AffineWireTree.Solves t13454 goal := N13454.conclusion
theorem solve13453 : AffineWireTree.Solves t13453 goal := N13453.conclusion
theorem solve13452 : AffineWireTree.Solves t13452 goal := AffineWireTree.combine t13452 l13452 goal solve13453 solve13454
theorem solve13451 : AffineWireTree.Solves t13451 goal := N13451.conclusion
theorem solve13450 : AffineWireTree.Solves t13450 goal := AffineWireTree.combine t13450 l13450 goal solve13451 solve13452
theorem solve13449 : AffineWireTree.Solves t13449 goal := AffineWireTree.combine t13449 l13449 goal solve13450 solve13455
theorem solve13448 : AffineWireTree.Solves t13448 goal := N13448.conclusion
theorem solve13447 : AffineWireTree.Solves t13447 goal := AffineWireTree.combine t13447 l13447 goal solve13448 solve13449
theorem solve13446 : AffineWireTree.Solves t13446 goal := AffineWireTree.combine t13446 l13446 goal solve13447 solve13470
theorem solve13445 : AffineWireTree.Solves t13445 goal := AffineWireTree.combine t13445 l13445 goal solve13446 solve13471
theorem solve13444 : AffineWireTree.Solves t13444 goal := N13444.conclusion
theorem solve13443 : AffineWireTree.Solves t13443 goal := N13443.conclusion
theorem solve13442 : AffineWireTree.Solves t13442 goal := N13442.conclusion
theorem solve13441 : AffineWireTree.Solves t13441 goal := N13441.conclusion
theorem solve13440 : AffineWireTree.Solves t13440 goal := AffineWireTree.combine t13440 l13440 goal solve13441 solve13442
theorem solve13439 : AffineWireTree.Solves t13439 goal := N13439.conclusion
theorem solve13438 : AffineWireTree.Solves t13438 goal := AffineWireTree.combine t13438 l13438 goal solve13439 solve13440
theorem solve13437 : AffineWireTree.Solves t13437 goal := N13437.conclusion
theorem solve13436 : AffineWireTree.Solves t13436 goal := N13436.conclusion
theorem solve13435 : AffineWireTree.Solves t13435 goal := N13435.conclusion
theorem solve13434 : AffineWireTree.Solves t13434 goal := AffineWireTree.combine t13434 l13434 goal solve13435 solve13436
theorem solve13433 : AffineWireTree.Solves t13433 goal := AffineWireTree.combine t13433 l13433 goal solve13434 solve13437
theorem solve13432 : AffineWireTree.Solves t13432 goal := N13432.conclusion
theorem solve13431 : AffineWireTree.Solves t13431 goal := N13431.conclusion
theorem solve13430 : AffineWireTree.Solves t13430 goal := N13430.conclusion
theorem solve13429 : AffineWireTree.Solves t13429 goal := N13429.conclusion
theorem solve13428 : AffineWireTree.Solves t13428 goal := N13428.conclusion
theorem solve13427 : AffineWireTree.Solves t13427 goal := AffineWireTree.combine t13427 l13427 goal solve13428 solve13429
theorem solve13426 : AffineWireTree.Solves t13426 goal := AffineWireTree.combine t13426 l13426 goal solve13427 solve13430
theorem solve13425 : AffineWireTree.Solves t13425 goal := AffineWireTree.combine t13425 l13425 goal solve13426 solve13431
theorem solve13424 : AffineWireTree.Solves t13424 goal := N13424.conclusion
theorem solve13423 : AffineWireTree.Solves t13423 goal := N13423.conclusion
theorem solve13422 : AffineWireTree.Solves t13422 goal := AffineWireTree.combine t13422 l13422 goal solve13423 solve13424
theorem solve13421 : AffineWireTree.Solves t13421 goal := AffineWireTree.combine t13421 l13421 goal solve13422 solve13425
theorem solve13420 : AffineWireTree.Solves t13420 goal := AffineWireTree.combine t13420 l13420 goal solve13421 solve13432
theorem solve13419 : AffineWireTree.Solves t13419 goal := N13419.conclusion
theorem solve13418 : AffineWireTree.Solves t13418 goal := N13418.conclusion
theorem solve13417 : AffineWireTree.Solves t13417 goal := AffineWireTree.combine t13417 l13417 goal solve13418 solve13419
theorem solve13416 : AffineWireTree.Solves t13416 goal := N13416.conclusion
theorem solve13415 : AffineWireTree.Solves t13415 goal := AffineWireTree.combine t13415 l13415 goal solve13416 solve13417
theorem solve13414 : AffineWireTree.Solves t13414 goal := AffineWireTree.combine t13414 l13414 goal solve13415 solve13420
theorem solve13413 : AffineWireTree.Solves t13413 goal := AffineWireTree.combine t13413 l13413 goal solve13414 solve13433
theorem solve13412 : AffineWireTree.Solves t13412 goal := AffineWireTree.combine t13412 l13412 goal solve13413 solve13438
theorem solve13411 : AffineWireTree.Solves t13411 goal := AffineWireTree.combine t13411 l13411 goal solve13412 solve13443
theorem solve13410 : AffineWireTree.Solves t13410 goal := AffineWireTree.combine t13410 l13410 goal solve13411 solve13444
theorem solve13409 : AffineWireTree.Solves t13409 goal := N13409.conclusion
theorem solve13408 : AffineWireTree.Solves t13408 goal := N13408.conclusion
theorem solve13407 : AffineWireTree.Solves t13407 goal := AffineWireTree.combine t13407 l13407 goal solve13408 solve13409
theorem solve13406 : AffineWireTree.Solves t13406 goal := AffineWireTree.combine t13406 l13406 goal solve13407 solve13410
theorem solve13405 : AffineWireTree.Solves t13405 goal := AffineWireTree.combine t13405 l13405 goal solve13406 solve13445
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12736 : Valid t12736 x := by
      refine push_valid 38 t12108 ⟨negLinear l12108, true⟩ x v12108 ?_
      change 0 < evalLinear (negLinear l12108) x
      rw [evalLinear_neg, e12108]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e12736 : evalLinear l12736 x = signedMass w 3405 := eval_mask w 3405 l12736 (by decide +kernel)
    have v12737 : Valid t12737 x := by
      refine push_valid 38 t12736 ⟨l12736, false⟩ x v12736 ?_
      change 0 ≤ evalLinear l12736 x
      rw [e12736]
      exact hpos 3405 (by decide)
    have e12737 : evalLinear l12737 x = signedMass w 3398 := eval_mask w 3398 l12737 (by decide +kernel)
    have v12767 : Valid t12767 x := by
      refine push_valid 38 t12737 ⟨negLinear l12737, true⟩ x v12737 ?_
      change 0 < evalLinear (negLinear l12737) x
      rw [evalLinear_neg, e12737]
      exact neg_pos.mpr (hneg 3398 (by decide))
    have e12767 : evalLinear l12767 x = signedMass w 3470 := eval_mask w 3470 l12767 (by decide +kernel)
    have v12967 : Valid t12967 x := by
      refine push_valid 38 t12767 ⟨negLinear l12767, true⟩ x v12767 ?_
      change 0 < evalLinear (negLinear l12767) x
      rw [evalLinear_neg, e12767]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e12967 : evalLinear l12967 x = signedMass w 3395 := eval_mask w 3395 l12967 (by decide +kernel)
    have v13007 : Valid t13007 x := by
      refine push_valid 38 t12967 ⟨negLinear l12967, true⟩ x v12967 ?_
      change 0 < evalLinear (negLinear l12967) x
      rw [evalLinear_neg, e12967]
      exact neg_pos.mpr (hneg 3395 (by decide))
    have e13007 : evalLinear l13007 x = signedMass w 4825 := eval_mask w 4825 l13007 (by decide +kernel)
    have v13405 : Valid t13405 x := by
      refine push_valid 38 t13007 ⟨negLinear l13007, true⟩ x v13007 ?_
      change 0 < evalLinear (negLinear l13007) x
      rw [evalLinear_neg, e13007]
      exact neg_pos.mpr (hneg 4825 (by decide))
    exact solve13405 x (fun j => hw.nonneg _) (weights_mass w hw) v13405
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
