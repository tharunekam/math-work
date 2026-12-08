import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
def t5515 := AffineClosure.negative t4607 l4607
def l5515 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t5583 := AffineClosure.negative t5515 l5515
def l5583 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5625 := AffineClosure.negative t5583 l5583
def l5625 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5626 := AffineClosure.positive t5625 l5625
def l5626 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5627 := AffineClosure.positive t5626 l5626
def l5627 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t5628 := AffineClosure.positive t5627 l5627
def l5628 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t5629 := AffineClosure.positive t5628 l5628
def l5629 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5630 := AffineClosure.positive t5629 l5629
def l5630 : Linear 13 := ![1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t5631 := AffineClosure.positive t5630 l5630
def l5631 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5632 := AffineClosure.positive t5631 l5631
def l5632 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t5633 := AffineClosure.positive t5632 l5632
def l5633 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5634 := AffineClosure.positive t5633 l5633
def t5635 := AffineClosure.negative t5633 l5633
def t5636 := AffineClosure.negative t5632 l5632
def t5637 := AffineClosure.negative t5631 l5631
def t5638 := AffineClosure.negative t5630 l5630
def l5638 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t5639 := AffineClosure.positive t5638 l5638
def l5639 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5640 := AffineClosure.positive t5639 l5639
def l5640 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t5641 := AffineClosure.positive t5640 l5640
def t5642 := AffineClosure.negative t5640 l5640
def t5643 := AffineClosure.negative t5639 l5639
def t5644 := AffineClosure.negative t5638 l5638
def l5644 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5645 := AffineClosure.positive t5644 l5644
def l5645 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5646 := AffineClosure.positive t5645 l5645
def t5647 := AffineClosure.negative t5645 l5645
def l5647 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5648 := AffineClosure.positive t5647 l5647
def t5649 := AffineClosure.negative t5647 l5647
def l5649 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5650 := AffineClosure.positive t5649 l5649
def l5650 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5651 := AffineClosure.positive t5650 l5650
def t5652 := AffineClosure.negative t5650 l5650
def t5653 := AffineClosure.negative t5649 l5649
def l5653 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t5654 := AffineClosure.positive t5653 l5653
def l5654 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t5655 := AffineClosure.positive t5654 l5654
def l5655 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5656 := AffineClosure.positive t5655 l5655
def t5657 := AffineClosure.negative t5655 l5655
def t5658 := AffineClosure.negative t5654 l5654
def t5659 := AffineClosure.negative t5653 l5653
def t5660 := AffineClosure.negative t5644 l5644
def t5661 := AffineClosure.negative t5629 l5629
def l5661 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5662 := AffineClosure.positive t5661 l5661
def t5663 := AffineClosure.negative t5661 l5661
def l5663 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5664 := AffineClosure.positive t5663 l5663
def l5664 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t5665 := AffineClosure.positive t5664 l5664
def t5666 := AffineClosure.negative t5664 l5664
def t5667 := AffineClosure.negative t5663 l5663
def l5667 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5668 := AffineClosure.positive t5667 l5667
def t5669 := AffineClosure.negative t5667 l5667
def t5670 := AffineClosure.negative t5628 l5628
def l5670 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5671 := AffineClosure.positive t5670 l5670
def l5671 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5672 := AffineClosure.positive t5671 l5671
def l5672 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,1,-1,1,-1,-1]
def t5673 := AffineClosure.positive t5672 l5672
def t5674 := AffineClosure.negative t5672 l5672
def l5674 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5675 := AffineClosure.positive t5674 l5674
def t5676 := AffineClosure.negative t5674 l5674
def t5677 := AffineClosure.negative t5671 l5671
def l5677 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5678 := AffineClosure.positive t5677 l5677
def l5678 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5679 := AffineClosure.positive t5678 l5678
def t5680 := AffineClosure.negative t5678 l5678
def t5681 := AffineClosure.negative t5677 l5677
def t5682 := AffineClosure.negative t5670 l5670
def l5682 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5683 := AffineClosure.positive t5682 l5682
def l5683 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,-1,1,-1,-1]
def t5684 := AffineClosure.positive t5683 l5683
def l5684 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5685 := AffineClosure.positive t5684 l5684
def t5686 := AffineClosure.negative t5684 l5684
def t5687 := AffineClosure.negative t5683 l5683
def l5687 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5688 := AffineClosure.positive t5687 l5687
def l5688 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5689 := AffineClosure.positive t5688 l5688
def t5690 := AffineClosure.negative t5688 l5688
def t5691 := AffineClosure.negative t5687 l5687
def l5691 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5692 := AffineClosure.positive t5691 l5691
def l5692 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5693 := AffineClosure.positive t5692 l5692
def l5693 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5694 := AffineClosure.positive t5693 l5693
def t5695 := AffineClosure.negative t5693 l5693
def l5695 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t5696 := AffineClosure.positive t5695 l5695
def t5697 := AffineClosure.negative t5695 l5695
def l5697 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t5698 := AffineClosure.positive t5697 l5697
def t5699 := AffineClosure.negative t5697 l5697
def t5700 := AffineClosure.negative t5692 l5692
def l5700 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5701 := AffineClosure.positive t5700 l5700
def t5702 := AffineClosure.negative t5700 l5700
def t5703 := AffineClosure.negative t5691 l5691
def t5704 := AffineClosure.negative t5682 l5682
def l5704 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5705 := AffineClosure.positive t5704 l5704
def t5706 := AffineClosure.negative t5704 l5704
def l5706 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t5707 := AffineClosure.positive t5706 l5706
def t5708 := AffineClosure.negative t5706 l5706
def l5708 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5709 := AffineClosure.positive t5708 l5708
def t5710 := AffineClosure.negative t5708 l5708
def t5711 := AffineClosure.negative t5627 l5627
def l5711 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5712 := AffineClosure.positive t5711 l5711
def l5712 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5713 := AffineClosure.positive t5712 l5712
def t5714 := AffineClosure.negative t5712 l5712
def t5715 := AffineClosure.negative t5711 l5711
def l5715 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5716 := AffineClosure.positive t5715 l5715
def l5716 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5717 := AffineClosure.positive t5716 l5716
def t5718 := AffineClosure.negative t5716 l5716
def l5718 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5719 := AffineClosure.positive t5718 l5718
def t5720 := AffineClosure.negative t5718 l5718
def t5721 := AffineClosure.negative t5715 l5715
end W113Vega13.C08

namespace W113Vega13.C08.N5634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30fbc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x232df,0x11011000012,[.raw 2 0x3d75ff7 30 0x137022339283828341931052d072b0a24322310180e1228112e10018c19]⟩,⟨2,0x20006,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x263ab,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,57811,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,56319,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,7453,0x1100100111102,[.raw 2 0x17df55f 30 0x2339283828341931052d072b0a24322310180e1228112e10018c19013702]⟩,⟨2,4401,0x1010011001012,[.raw 2 0x1df5f77 29 0x13a020f390f34192f232d012b6422021e061802131011021014013719]⟩,⟨2,0x1cb9a,0x110011000112,[.raw 2 0x35f5fd7 11 0x139021938012b01261907]⟩,⟨2,9587,0x110101000102,[.raw 2 0x35ddfdf 30 0x134022d3b283855373736282c052b3c22201a06190c1832100a0d01b419]⟩,⟨2,0x1bec7,0x1001010111012,[.raw 2 0x1f77577 30 0x2d3b283855373736282c052b3c22201a06190c1832100a0d01b419013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5634.length) := [(7421,0,0),(14852,0,1),(14925,0,2),(14840,0,3),(14817,0,4),(14684,0,5),(14839,0,6),(14952,0,7),(14841,0,8),(14887,0,9),(14919,0,10),(14741,0,11),(14932,0,12),(7404,1,1),(14768,1,2),(14999,1,3),(14790,1,4),(14821,1,5),(14813,1,6),(14881,1,7),(14922,1,8),(14820,1,9),(14905,1,10),(14797,1,11),(0x214343,1,12),(0x10ebca,1,14),(0xb9161,1,24),(0x2f9b44,1,35),(0x535b7c,1,45),(0x459eb,1,47),(0xa2f92,1,49),(0x1389be,1,52),(0x1b7b84,1,56),(0x166205,1,59),(7195,2,2),(15403,2,3),(14708,2,4),(14828,2,5),(14859,2,6),(14940,2,7),(14875,2,8),(14764,2,9),(14960,2,10),(14845,2,11),(14348,2,12),(7084,3,3),(15005,3,4),(14795,3,5),(14856,3,6),(14703,3,7),(14932,3,8),(14923,3,9),(14723,3,10),(14894,3,11),(15497,3,12),(7473,4,4),(15018,4,5),(14864,4,6),(14915,4,7),(14625,4,8),(14858,4,9),(14854,4,10),(14870,4,11),(14631,4,12),(7713,5,5),(14906,5,6),(14814,5,7),(14561,5,8),(14864,5,9),(14703,5,10),(15102,5,11),(14751,5,12),(7401,6,6),(14816,6,7),(14882,6,8),(14820,6,9),(14866,6,10),(14838,6,11),(14852,6,12),(7388,7,7),(14908,7,8),(14845,7,9),(14803,7,10),(14844,7,11),(14959,7,12),(7555,8,8),(14879,8,9),(14976,8,10),(14784,8,11),(14963,8,12),(7411,9,9),(14872,9,10),(14856,9,11),(14727,9,12),(7414,10,10),(14830,10,11),(15052,10,12),(7457,11,11),(14781,11,12),(7163,12,12),(0x10bfc8,12,24),(0x2e06f,12,25),(85800,12,43),(0xf8106,12,47),(0x240ad,12,56),(0x3d94d,12,59),(0x1ff4b,13,59),(1785,14,43),(0x33ad4,14,59),(36730,16,43),(29988,16,49),(0x55f49,16,52),(0x35acf,16,56),(0x35f08,16,58),(44759,17,29),(0x95691,17,45),(0x2a41d,17,48),(0x3c032,17,51),(72169,17,55),(0x8453e,17,59),(51873,19,59),(0x36585,20,59),(13841,24,29),(0x14b575,24,35),(19515,24,43),(0x1a724,24,52),(0x4b71a,25,47),(41864,25,48),(0x90945,25,51),(0x5f798,25,56),(0x6692a,25,59),(69588,26,59),(0x8629c,29,52),(25660,29,56),(0x59e36,31,35),(91639,32,52),(0x25da4,32,58),(0x2d6b3,34,58),(0x157d0c,34,59),(0x4287e2,35,36),(0x4654b,35,39),(94936,35,47),(0x9753d,35,49),(0x33d1e,35,56),(0xcbe6a,35,57),(0x2f943,35,58),(0x19e197,36,49),(0x185bc4,36,56),(0x1c045,43,45),(39384,43,49),(0x1bca8,43,51),(29300,43,52),(74826,43,54),(20734,43,56),(5274,43,58),(0x40d70,46,58),(0x7267e,46,59),(0xac471,47,47),(0x199c5,47,48),(0x65328,47,52),(93888,47,59),(0x3e6c4,49,49),(0xaa557,51,58),(0xcd7c2,54,56),(44871,56,56),(0x38a7b,56,58),(0x206d4,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1519,![2,-7,-32,40,-10,1,0,8,-1,-5,8,-3,-34]),(67914,![0,1,-4,-2,-1,2,-1,0,3,4,-3,-3,0]),(3283,![12,4,1,5,-13,-40,-3,2,23,0,12,-16,10])]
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
theorem conclusion : AffineWireTree.Solves t5634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5634

namespace W113Vega13.C08.N5635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x45a6e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,45085,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2e769,0x11011000012,[.raw 2 0x3d75ff7 30 0x137022339283828341931052d072b0a24322310180e1228112e10018c19]⟩,⟨2,0x18e1b,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,9131,0x1010011001012,[.raw 2 0x1df5f77 36 0x13a0201963b01e1394b3804a62f04f12d1b2b022a09e222321e1e1302e8116e10078419]⟩,⟨2,24472,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,87017,0x1110010001112,[.raw 2 0x15f7f57 25 0x13102193b1e381937232d012b0e200c190218021508113c15]⟩,⟨2,70088,0x110011000112,[.raw 2 0x35f5fd7 11 0x139021938012b01261907]⟩,⟨2,3696,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,2451,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,0x23f7a,0x1001010111012,[.raw 2 0x1f77577 27 0x19380a3728360f2f0a2c022b081a0e10040d1e0b1e013c17013402]⟩,⟨2,33217,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013b0136012d020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5635.length) := [(4064,0,0),(6852,0,1),(4943,0,2),(7308,0,3),(6090,0,4),(5752,0,5),(5873,0,6),(6905,0,7),(5571,0,8),(6318,0,9),(6182,0,10),(5278,0,11),(6911,0,12),(3148,1,1),(6327,1,2),(7744,1,3),(7492,1,4),(6722,1,5),(5933,1,6),(6717,1,7),(4675,1,8),(6750,1,9),(5660,1,10),(6108,1,11),(0x975df3,1,12),(0x101136,1,14),(0x37483,1,17),(0x7bd63c,1,35),(0x3ed9d3,1,45),(0x11e6a8,1,49),(0x19e6f9,1,52),(0xc0af5,1,56),(3789,2,2),(5415,2,3),(7723,2,4),(8410,2,5),(5914,2,6),(5927,2,7),(5531,2,8),(8127,2,9),(4928,2,10),(7032,2,11),(6584,2,12),(4264,3,3),(5324,3,4),(3989,3,5),(6691,3,6),(7152,3,7),(6814,3,8),(5342,3,9),(7717,3,10),(0x4abe5,3,11),(0x1488e3,3,12),(3498,4,4),(6401,4,5),(6411,4,6),(5402,4,7),(6704,4,8),(5996,4,9),(6109,4,10),(7101,4,11),(6021,4,12),(3644,5,5),(4825,5,6),(6289,5,7),(7045,5,8),(6585,5,9),(6203,5,10),(7511,5,11),(5236,5,12),(4462,6,6),(6039,6,7),(6604,6,8),(5861,6,9),(7508,6,10),(6305,6,11),(6360,6,12),(3889,7,7),(4894,7,8),(5884,7,9),(7421,7,10),(5473,7,11),(6933,7,12),(4699,8,8),(7012,8,9),(5044,8,10),(7300,8,11),(5795,8,12),(2336,9,9),(7177,9,10),(7325,9,11),(5653,9,12),(3348,10,10),(5467,10,11),(6982,10,12),(3577,11,11),(5828,11,12),(0xbd1fb,11,17),(97391,11,24),(64591,11,43),(0x39b07,11,47),(3828,12,12),(0x84325,12,17),(0x5ca5b,12,43),(0x2fbb2,12,56),(0x25201,13,17),(948,13,43),(0x33312,13,56),(4059,14,43),(57759,16,17),(14404,16,43),(0x2419c,16,47),(0x1dd15,16,52),(0x36d9a,16,56),(0x2c279,16,57),(0x87ab3,16,58),(796,17,43),(0x18fc7,17,46),(11452,20,43),(0x17f259,24,35),(12270,24,43),(0x2a5b1,24,45),(0x3b929,24,49),(93228,25,35),(0x23226,25,47),(0x4a889,25,51),(0x54a02,25,56),(0x26c8c,32,45),(0x2b25e,34,45),(0xb3b7b,34,58),(0x16f58b,35,45),(0x897b0,35,53),(93032,35,57),(0x230a0,35,58),(0x139706,36,47),(0x9d2cd,36,56),(578,38,43),(0x18b8b,43,45),(86923,43,51),(34599,43,54),(36786,43,58),(0x72538,44,58),(0x69adf,45,46),(0x8a68e,45,56),(0x1d858,46,58),(0x72fed,47,57),(0xd059c,47,58),(53754,49,59),(0x15c17f,51,57),(0x1adb3,51,58),(0xe20de,54,56),(0x2f06d,54,58),(0x27d2f,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3,![2,-6,9,-8,-8,4,3,-14,13,-40,22,3,-8]),(630,![7,14,27,-19,-8,3,-40,14,-2,4,-1,7,-11]),(994,![3,-17,-22,10,-18,26,-15,6,19,-37,15,2,-40]),(268,![17,16,40,-9,-15,-35,-22,16,-4,-27,27,9,-2]),(3128,![3,-7,8,27,-7,5,-16,-1,5,-40,17,14,-26]),(1147,![10,33,15,7,-1,24,-40,23,-39,1,-9,-2,17]),(44,![26,5,-37,40,-24,-33,3,19,2,-2,10,-25,25]),(218,![7,16,17,0,-1,-15,-29,-15,40,4,-11,1,11]),(66,![13,3,10,-40,-26,1,-24,12,6,1,12,-6,-24]),(303,![17,19,-33,7,-16,0,-16,15,-5,40,-19,-26,25]),(980,![12,15,13,17,-8,-27,4,25,-40,-22,33,-15,12]),(1855,![1,-2,0,-8,5,-33,3,-8,19,40,-13,-12,36]),(37834,![1,3,2,-4,-2,-1,-3,0,3,0,1,-1,-2]),(845,![12,32,17,-40,-20,-14,-27,2,27,-5,13,-8,-23])]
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
theorem conclusion : AffineWireTree.Solves t5635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5635

namespace W113Vega13.C08.N5636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x445ca,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013a020c020306]⟩,⟨2,98559,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013a01360131022408]⟩,⟨2,8362,0x1012011000011,[.raw 2 0x1df5ff5 8 0x13002013a020304]⟩,⟨2,74624,0x1100120111100,[.raw 2 0x17df55f 12 0x13a01360131022408013702]⟩,⟨2,3305,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x1f0fc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x197e5,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,24424,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,26937,0x110101000102,[.raw 2 0x35ddfdf 29 0x13402193828360a31192f142c022b041a04190e10040d0a0b1e013c19]⟩,⟨2,90544,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013a01370136022408]⟩,⟨2,0x27732,0x1001010111012,[.raw 2 0x1f77577 29 0x193828360a31192f142c022b041a04190e10040d0a0b1e013c19013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5636.length) := [(4608,0,0),(9229,0,1),(8777,0,2),(9224,0,3),(9126,0,4),(9133,0,5),(9064,0,6),(9393,0,7),(8760,0,8),(9276,0,9),(8929,0,10),(8961,0,11),(9303,0,12),(4557,1,1),(8684,1,2),(9261,1,3),(9167,1,4),(9174,1,5),(9203,1,6),(9383,1,7),(8657,1,8),(9286,1,9),(9076,1,10),(8556,1,11),(0x891dc9,1,12),(55285,1,16),(0x41d5ed,1,35),(0x113893,1,45),(0x176483,1,52),(0x1683b7,1,53),(0x225b5f,1,56),(4966,2,2),(8659,2,3),(8928,2,4),(8937,2,5),(9020,2,6),(8015,2,7),(10329,2,8),(8145,2,9),(9642,2,10),(9977,2,11),(7923,2,12),(4685,3,3),(9141,3,4),(9180,3,5),(8969,3,6),(9838,3,7),(8380,3,8),(9650,3,9),(8631,3,10),(8744,3,11),(9676,3,12),(0x171188,3,35),(0xb556c,3,54),(4505,4,4),(9130,4,5),(9258,4,6),(9031,4,7),(8956,4,8),(9064,4,9),(9276,4,10),(8830,4,11),(9203,4,12),(4558,5,5),(9057,5,6),(9361,5,7),(8788,5,8),(9373,5,9),(8892,5,10),(8964,5,11),(9357,5,12),(4744,6,6),(8889,6,7),(8879,6,8),(9244,6,9),(9342,6,10),(8370,6,11),(9629,6,12),(5348,7,7),(7792,7,8),(10032,7,9),(8323,7,10),(8531,7,11),(10026,7,12),(5335,8,8),(8085,8,9),(9506,8,10),(10457,8,11),(7608,8,12),(4809,9,9),(8993,9,10),(8091,9,11),(9988,9,12),(4640,10,10),(9177,10,11),(9053,10,12),(5422,11,11),(7313,11,12),(0x1d4ed,11,43),(5367,12,12),(47656,12,25),(0x4848b,12,43),(0x3297cb,12,45),(0x4edd3,12,48),(0x52d29a,12,54),(0x1623f0,12,56),(0x3c35ae,12,57),(54629,13,56),(0x60b86,14,56),(98820,16,24),(0x1e59a,16,35),(0xc3621,16,36),(26046,16,43),(0x2b875,16,49),(53236,16,57),(0xa1b49,17,45),(35084,17,49),(1399,20,25),(0x36731,24,35),(2931,24,43),(94245,24,56),(0x24ccd,25,32),(0x89866,25,47),(0x4b056,25,51),(0x48187,25,56),(0x23b75,25,58),(9884,32,36),(0x41c64,32,45),(0x3c443,32,54),(0x582db,32,55),(13813,33,45),(0xcc312,35,36),(0x8d984,35,49),(0x1bf527,35,54),(0x5d904,36,46),(0x1cf225,36,47),(0xed703,36,51),(0x1995f4,36,56),(65876,36,58),(1323,43,43),(87192,43,45),(34023,43,50),(68014,43,51),(7155,43,52),(79594,43,54),(38008,43,56),(2692,43,58),(0x2045d,45,47),(0x4ec2d,45,56),(0x52d9e,46,52),(0x1b2ee,46,54),(0x4374b,47,55),(0x89a32,48,48),(0x6a39b,48,56),(0x37c1f,49,49),(0x350bb,49,58),(0x2efac,51,54),(9439,51,55),(0x1f9bcf,51,57),(44036,52,52),(0x2b611,54,54),(0x16251d,54,56),(0x10536f,54,58),(0x102cc8,55,55),(0x111962,56,58),(0xc375f,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1109,![8,-5,-11,16,-8,5,-32,40,-5,4,-28,37,-22]),(1416,![5,-19,-33,28,-17,19,1,9,4,-40,35,-22,-24]),(662,![1,-16,31,-29,-14,6,-40,25,9,-9,2,-36,10]),(1045,![6,12,-30,17,1,7,8,33,-40,27,-9,-37,40])]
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
theorem conclusion : AffineWireTree.Solves t5636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5636

namespace W113Vega13.C08.N5637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2b1702eb132a070d52459dfd2,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040139020204]⟩,⟨2,0x20f5bd1bf76d853a6145695f8,0x21011000011,[.raw 2 0x3f75ff5 23 0x137025039032b02212020021602131e10040f200e5513]⟩,⟨2,0x29dc4d0e6287112c0aff8f22e,0x110011020111,[.raw 2 0x35f5fd5 10 0x1350202020106013902]⟩,⟨2,0x44ce0c2e19c45d46966316ce,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013902]⟩,⟨2,0x1573e7775a3d4edd3dee2598c,0x1001010111002,[.raw 2 0x1f7757f 38 0x643902de3802933602c53501fa317d2f7d2d062b012803c2233222018c1804f1190134020104]⟩,⟨2,0x1295fdfd19229592090d25300,0x1102100111100,[.raw 2 0x17df55f 23 0x19390533192f052d012b021a16110e10280b3713013702]⟩,⟨2,0x216ba14fc0d63de0468a8b968,0x1001200111000,[.raw 2 0x1f7f57f 27 0x139020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x5825ecb20094c5ba8fc42810,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x353ae469336472530f6b832a2,0x1001010110012,[.raw 2 0x1f775f7 27 0x1939192f052d012b0a22021a16190c10020d280b3c150134020304]⟩,⟨2,0x305ebefeafc73f66413b98fa,0x112010000111,[.raw 2 0x35f7fd5 10 0x12f020b040139020604]⟩,⟨2,0xf0a2a001f4d2b8a33b5a7204,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2174d80c47c3258762854fff0,0x1001210111010,[.raw 2 0x1f77577 29 0x1e3919371436142d052c012b021f02190c181410020d64013719013402]⟩,⟨2,0x23dd12181beedd10f51ea59c2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x330ae6229c455bc43b79460a,0x1110010001112,[.raw 2 0x15f7f57 21 0x131020539053805340532052f0a2d042006190f11]⟩,⟨2,0x6fe90069bfc8d51c458be432,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x4b706fba28c068e3ec74fd0e,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x1969dcaa47e09d503b90484cc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x6c9ef4003b01c666c756d2be,0x1120100111100,[.raw 2 0x17df55f 23 0x5039032b02212020021602131e10040f200e5513013702]⟩,⟨2,0x3902812ad1eff316c0ac6b7dc,0x120100111100,[.raw 2 0x37df55f 23 0xf390533142f052c012b0e2002110c10140b2813013002]⟩,⟨2,0xaf9b6304d8ef6d9b39577b68,0x110101001102,[.raw 2 0x35ddf5f 27 0x1340203041939192f052d012b0a22021a16190c10020d280b3c15]⟩,⟨2,0x3952d14c1c9482b94a95209c,0x1101001110002,[.raw 2 0x177d5ff 14 0x12d0223020c06012f0224020306]⟩,⟨2,0x5b567b4c5ded75506f05e4c,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5637.length) := [(0x2ad2dcc583defacedea70990,1,42),(0xb17ff2ee4e4487e34f8b5e60,3,13),(0x3fa4ce1baca2b35731c94b3d4,13,49),(0xaa84b5cea8ea85c852788e70,13,56),(0x147337c93d9e756f85703d3e4,14,55),(0x3d53807dc102f1811cca2c37c,16,26),(0x1d432b8b2f313e56201cea7bc,16,30),(0x1f0d4a16e7382de354df57b9c,16,32),(0x95d3eddc172f147b646c95a12,16,39),(0xaa85b1f0d8c4640c74751d6a,16,43),(0x2f1345df0bb698bef628064bc,17,17),(0x11744b6cdc60e26eced99128,17,19),(0x8f5a1ca7ff5189adc8b0f2e2,17,43),(0x1dbbde7d8601e22d73962e91a,17,56),(0x8b9870e3f74afcc3a368bd30,18,43),(0x256b9a3c5ac497e70f045dad4,18,49),(0x2e8216d36d6423509352d7d64,18,54),(0x2221eb9d202df69e5b6afc3f8,19,44),(0x3da1ce8921f0481c714be7512,19,45),(0xa1af0d7f831cd37effb145c50,22,36),(0x884442b5653f02524030f806,22,54),(0x8f7c6508ca56cf61f4f921a1a,23,57),(0x919886d8f66dede5c5e275c8c,24,35),(0xd48f1b2761af5bd3d37a7d2,24,43),(0x143edc37a9fd806074bb888f0,24,47),(0x4ec7c810f05248b4230be3cd0,24,50),(0x302088878b32d0b7b4dfa4b1a,24,56),(0x16c75c1ae06c24e02070b69eb4,25,35),(0x10774acc50f4b43c81b4621de8,25,47),(0x9213184b6c1721c2ea33f22e,25,51),(0x1e61d21727e785db9a48f0ce6,25,56),(0xaf17ab1d4496c9a21111f4864,25,57),(0x75741d4ae713023303c70bd0,28,36),(0x3ddc77a247d4db589986a4188,28,53),(0x90974e4524bd22515153b608,29,33),(0x1cfb2391665ab0584df1bb6f4,29,53),(0x5d65e332249fb68516f42448,30,47),(0x4b5cf482287c345d90f28831e,30,51),(0x4d6578e5dcada95d0d14f7b2,30,52),(0x182d44a05d1cac569aa546974,31,51),(0xbed87be1b17fb764f927746e,31,52),(0x3c0b51a210439898c7046a834,31,53),(0x6a375d2de847132199728650,32,32),(0x1008111917364eb034d69f450,33,33),(0x17e1c7a88e5d5e5774594537a,33,49),(0x1323eda3d132a65db64275378,33,51),(0x4e010695984e1a50ec33d24c2,33,52),(0x2520841845a903b2f5a415538,33,53),(0x26c3c08155a029858d29eddbe,33,57),(0x31ffe4db8371075c419721f14,35,38),(0x364fa8d12eaf643fd20b09f8,35,41),(0x2a36c4a61227450ba7a339a6c,35,43),(0xbef0ef483c66ca08ebfe0a5b,38,57),(0xf935ffd95c73d30d19e7b8,40,49),(0xae2ff310bf33189da74ba23,42,47),(0x669db4f38481f7796a253e7,43,43),(0x4ac59cf5d28ba66c60fad75e,43,44),(0x70b86ff7c423fb295925f95d,43,50),(0x6544ec4d7897e6527f0adf91,43,52),(0xf3ccac40573052e147e85e8a,43,53),(0xf029bdce780bbf567113049e,43,57),(0x3aae6551174ebf37e7930966,45,45),(0x16519ae793498e5986410790fb,47,47),(0xb12a93bce614f009634395e03,48,48),(0xe55277ce2264190544440b7f6,49,49),(0x9035d0fb61ee0692b84b268bb,49,54),(0xa8ee2fafc3d83be722a2d5124,50,50),(0x409ecd62fa03a92d6841761fa,53,55),(0xecf8b0cee60af2f71b1cff7a3,54,56),(0x7d5b1830cf8f4ad64de65877,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5637

namespace W113Vega13.C08.N5641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x47e5bbb,0x11021000011,[.raw 2 0x3d7dff5 23 0x13702053b053a053914240a23021906180211140b0f13]⟩,⟨2,0xc5c989b,0x21011000011,[.raw 2 0x3f75ff5 25 0x137020f3b0f390533012b1e220820081408110410280c2815]⟩,⟨2,0x40b8a28,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xdd9e26,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x271b89b,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0x69c548,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2b7e656,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x11c08ce,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x711f85b,0x10210000111,[.raw 2 0x3df7fd5 10 0x12f022404012c020c04]⟩,⟨2,0x21d2ad1,0x1120100111100,[.raw 2 0x17df55f 25 0xf3b0f390533012b1e220820081408110410280c2815013702]⟩,⟨2,0x278e05f,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x464d5,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x208f3a0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x154096d,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩,⟨2,0x61c9d1,0x1110120001110,[.raw 2 0x15dff57 40 0x13b02010401c83a643806d23601c83408b33203db2f0c8e2d122b032a0c8e23461e04a6190fe919]⟩,⟨2,0x2d7906b,0x120001010011,[.raw 2 0x37fddf5 32 0x13902323b01af343233323232300728032664235a18321601a014141104bf19]⟩,⟨2,0x299cbdc,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xa4ab4ce,0x110102000101,[.raw 2 0x35dffdd 8 0x134020136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5641.length) := [(0x6d378,0,0),(0xda575,0,1),(0xdaccf,0,2),(0xda29d,0,3),(0xdabff,0,4),(0xdab19,0,5),(0xda7ea,0,6),(0xda862,0,7),(0xdab44,0,8),(0xda8a8,0,9),(0xda9c2,0,10),(0xda744,0,11),(0xda3f2,0,12),(0x6d524,1,1),(0xda98c,1,2),(0xdac02,1,3),(0xdabf4,1,4),(0xdac97,1,5),(0xda95d,1,6),(0xda7b9,1,7),(0xdab43,1,8),(0xda3ca,1,9),(0xda9cb,1,10),(0xdab23,1,11),(0xdab8d,1,12),(0x198a0184,1,25),(0x4f782fd7,1,35),(0xc9c82bd,1,48),(0x7b7985df,1,52),(0x2c8f7142,1,59),(0x6d381,2,2),(0xda9c0,2,3),(0xdae4a,2,4),(0xda94a,2,5),(0xda8ff,2,6),(0xda821,2,7),(0xda929,2,8),(0xdabc3,2,9),(0xda3cd,2,10),(0xdaabf,2,11),(0xdae86,2,12),(0x6281c451,2,59),(0x6d3f4,3,3),(0xda8a8,3,4),(0xdaccc,3,5),(0xdaa2b,3,6),(0xdab0b,3,7),(0xdab6d,3,8),(0xda2bf,3,9),(0xdaf0f,3,10),(0xda5c5,3,11),(0xda8b2,3,12),(0x5073f054,3,25),(0x4d40cdbe,3,36),(0x4538b5c,3,45),(0x54bf25dd,3,55),(0x6d089,4,4),(0xda57e,4,5),(0xda8a7,4,6),(0xdab81,4,7),(0xda87a,4,8),(0xdad24,4,9),(0xdade1,4,10),(0xda9eb,4,11),(0xda4c7,4,12),(0x6d309,5,5),(0xda95b,5,6),(0xdad7d,5,7),(0xda693,5,8),(0xdabf9,5,9),(0xdabf1,5,10),(0xda9af,5,11),(0xda9cb,5,12),(0x6d516,6,6),(0xdab40,6,7),(0xda852,6,8),(0xda8ee,6,9),(0xdab9e,6,10),(0xda83c,6,11),(0xda90e,6,12),(0x6d243,7,7),(0xdad28,7,8),(0xda658,7,9),(0xda75a,7,10),(0xdab94,7,11),(0xdab10,7,12),(0x6d2fd,8,8),(0xdab2e,8,9),(0xdaab1,8,10),(0xda932,8,11),(0xdab89,8,12),(0x6d4a1,9,9),(0xda7e3,9,10),(0xda820,9,11),(0xda774,9,12),(0x6d28b,10,10),(0xdab6c,10,11),(0xdaef7,10,12),(0x6d330,11,11),(0xda9c1,11,12),(0x6d064,12,12),(0x283e124f,12,25),(0xc06f239f,12,57),(0x862779,16,57),(0x1fe0876,17,59),(0xba21d33,18,57),(0x17aacf87,19,57),(0x2208321b,20,36),(0x1b03f0cd,20,58),(0xa639c64,21,57),(0x103cca2,23,57),(0x3a09aae5,24,36),(0x6135ccb8,25,34),(0x1d77ab,25,43),(0x11ea9b20,25,45),(0x300671d3,25,47),(0x712484a,25,48),(0x28f6234,25,57),(0xae9f727,26,57),(0x6929811,29,58),(0x3276efc2,30,57),(0x1fd08635,31,57),(0x12b1e08ec,34,36),(0x7e4a2505,34,54),(0x41e0d02,34,56),(0xb1e9ad57,34,58),(0x84148db6,35,36),(0x54989ea,35,43),(0x73d5d99e,35,59),(0x21bfb4c0,36,44),(0x341bf5ca,36,47),(0x1b7ae3ad,36,57),(0xecefac2b,36,59),(0x16fbe34,43,45),(0x44b09e,43,48),(0x382ad,43,54),(0xa177e9,43,55),(0x745ab8a,43,57),(0x45558da,43,59),(0xd0dee1d,44,58),(0x9e452f,45,45),(0x15175e28,45,54),(0x199d7f52,45,55),(0xc9e7afc,47,52),(0x1372892a,47,56),(0x31638181,47,58),(0x9002ce2,51,58),(0x373f5b7,52,59),(0x124124c3,55,55),(0x199e96fb,56,59),(0x396df0de,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3a127f1,![1,-1,0,-1,1,-1,-1,1,-3,-1,1,-1,4]),(0x2d500,![14,-14,4,-12,9,-7,-15,13,-34,-9,11,-11,40]),(0x1061c5,![25,9,-24,40,10,-18,-2,13,-19,23,-24,18,20]),(0x42c966,![3,-3,1,-4,0,-1,0,-1,0,4,-2,-1,-1]),(0x3812b,![33,-33,11,-36,2,-10,-1,-13,-4,40,-19,-5,-12]),(0xaa7a9,![1,-40,-5,21,28,6,-27,1,9,-28,-12,19,-34]),(0x4afc6,![6,-4,25,20,-40,-26,-9,19,-17,9,32,13,-32]),(0xb926a,![1,22,40,-31,9,-10,-33,1,2,4,-10,10,-8]),(0x405513e,![2,2,-3,0,1,-3,1,2,2,4,-4,1,1]),(0x65de1,![10,6,1,-14,2,1,2,-7,-13,0,6,-17,40]),(66313,![40,2,-17,15,-25,-7,23,-19,0,26,-13,8,37]),(0x57792,![9,-7,33,3,-29,6,-2,-30,20,7,0,28,-40]),(0xda799,![6,38,18,-22,-40,-27,-4,33,-17,29,26,-22,-11])]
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
theorem conclusion : AffineWireTree.Solves t5641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5641

namespace W113Vega13.C08.N5642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9abad0fbea0f4d00,0x110010001112,[.raw 2 0x35f7f57 12 0x13a02013b0132012d040c08]⟩,⟨2,0x5cbefe209e836e80,0x1110010001112,[.raw 2 0x15f7f57 12 0x13102013b0132012d020c08]⟩,⟨2,0x284b7598c66ea288,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x55575e238c8a62d0,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0x97d214e0e5abf78,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x5cac845b4c8ab440,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0xcd6fe108ef3acc0,0x1001101110002,[.raw 2 0x1f5d5ff 12 0x13b0132012d040c08013a02]⟩,⟨2,0x3a35aae4f3065098,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13202013b020c020b06]⟩,⟨2,0x1e568fc7d4e75360,0x1101001210011,[.raw 2 0x177ddf5 10 0x13b020c020b06013202]⟩,⟨2,0x4fdcfb7095ede830,0x120001010011,[.raw 2 0x37fddf5 29 0x1390205340a330f32053105300525061802160814021202110a0c2319]⟩,⟨2,0xdba83ff42a474d8,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5642.length) := [(0x81caa43e1b10a7760,1,14),(0x2ee2d3eb82d5de70,1,17),(0x3b6eec43730805f0,2,56),(0xd487da5698223f4b0,3,11),(0x1d2c9b8e149632a00,3,14),(0x2cfbe9990e72445a8,3,45),(0x1b56934811f492dd0,3,51),(0x5eec396edcf305eb0,3,56),(0x111cc1ce570c8cd4c8,3,58),(0xdf6e6829e22452a80,11,59),(0x2860560b6a49ddc0,12,13),(0x12b21c9a46b0ae480,12,14),(0x3a3c4f0ca4e60b010,12,25),(0x18c5d755eb026574,12,43),(0xf63f5c4e2c6f11540,12,45),(0x243dc8d5d628f5bb4,12,49),(0x4471ae4265af8c33c,12,58),(0x35e93bb40cb97ab0,14,17),(0x5497cf4007908550,14,24),(0x18e211eb48a89d3d0,14,47),(0x4d5c2d5220314720,14,57),(0x2945d7526c4ce0730,16,36),(0x385ee36840b5516c0,16,52),(0x23a28bbad948557c0,16,59),(0x1b8513ede34bc230,17,17),(0x4d198d3d40abf2e0,17,45),(0x900c327b2b49aa0,17,54),(0xbf97e261952d547a,17,57),(0x143496a84657a1228,17,58),(0x4c8d84d0f3a5e704,18,55),(0x1af86642fe3685b6,18,57),(0x1bc64a53b191c478,20,54),(0xf2c29983f315466,21,57),(0x2acae4665cc5882e,22,57),(0x5b3f099de7c524b0,24,25),(0x346795804a3ef638,24,45),(0xa25cea80c8161808,24,52),(0x841f7f12cdcfc738,24,54),(0x1a96d3f033fea4518,25,59),(0x14bf2f53bd5d2d84,26,57),(0x94447faea3fc547c,27,57),(0x228a570100c81fc2,28,57),(0x12c2bc7406bfd7980,29,45),(0x3834598bf1e3d8f0,29,54),(0x58c6ebbddb0b01b8,32,54),(0x17b0049d36b1a860,33,54),(0x2f0d1da7fc81c812,33,57),(0x885a5ab16dfea7750,34,36),(0x9ba5f934801b568,34,43),(0x3fc40082c1abc1248,36,45),(0x23273c70b5ceb178,36,51),(0x4025880d3bea82f20,36,54),(0x26a53fd9d8573f3e4,36,55),(0x1aecd370844bc63c,38,54),(0x1fad3e4088a4780f,42,57),(0x6c1d209592628,43,43),(0xc43be2de74d82d0,43,45),(0xbda0dfefe278b7a,43,48),(0xc3328dcfdc9dbcc,43,51),(0x118b5be9648bdb34,43,53),(0xcc5b6fa982a2b34,43,56),(0x1489570b78f64c44,43,57),(0x1327f86fb232bb530,45,45),(0x2a97a451af608a788,45,48),(0x2fc1a893bebc3baa8,45,52),(0x7ad60decbf6e6afd0,45,59),(0x110ee9945ea321a80,47,58),(0x520c6d6cb0aca678,47,59),(0x1bc1b882ac0d42c76,48,48),(0x1a5f683af86f228d8,48,54),(0x558097fbcf8619bd0,50,55),(0x7581bc6f09ce7c10,51,52),(0xab072e93d665acfc,52,54),(0x288b412d45dcb6c80,52,55),(0x2dcc6b9f1aa104374,52,56),(0x5300cd420477f648,52,58),(0x5554b9c60aec724e,54,55),(0x4ade1335891f37c48,55,59),(0x103c362434c33e884,56,56),(0x278d80708cdb1012c,56,58),(0x1b480eb48b724b293,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5642

namespace W113Vega13.C08.N5643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,80814,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x32184,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13a02013102]⟩,⟨2,0x37c27,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013a02]⟩,⟨2,0x2ed9e,0x110001020011,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,37878,0x1101110002,[.raw 2 0x3f5d5ff 16 0x13a012f012d0224022302030c013102]⟩,⟨2,19464,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013a02]⟩,⟨2,0x18adf,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,46031,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,89245,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5643.length) := [(1774,0,0),(2729,0,1),(2004,0,2),(2833,0,3),(2504,0,4),(3584,0,5),(1962,0,6),(3077,0,7),(3050,0,8),(2355,0,9),(2686,0,10),(3150,0,11),(2362,0,12),(956,1,1),(2855,1,2),(3174,1,3),(2353,1,4),(2564,1,5),(2791,1,6),(2248,1,7),(3144,1,8),(2598,1,9),(3865,1,10),(0xe62f7,1,11),(2497,1,12),(81324,1,25),(0x186200,1,35),(0x205ab1,1,49),(0x63d67,1,58),(2417,2,2),(2848,2,3),(3522,2,4),(1608,2,5),(2996,2,6),(2013,2,7),(2694,2,8),(2815,2,9),(3228,2,10),(2794,2,11),(3494,2,12),(1365,3,3),(2978,3,4),(2911,3,5),(2840,3,6),(3023,3,7),(2730,3,8),(2935,3,9),(2437,3,10),(0x919a51,3,11),(2964,3,12),(0x17c73b,3,24),(0x7988d,3,34),(0x8efa6,3,45),(99833,3,54),(0x455d64,3,55),(0x232dab,3,56),(1556,4,4),(2115,4,5),(3064,4,6),(2293,4,7),(2823,4,8),(2721,4,9),(3422,4,10),(2472,4,11),(2992,4,12),(1915,5,5),(1976,5,6),(3123,5,7),(3182,5,8),(2434,5,9),(2905,5,10),(3098,5,11),(2110,5,12),(2410,6,6),(2767,6,7),(2388,6,8),(3867,6,9),(2892,6,10),(2047,6,11),(3324,6,12),(0x115b78,6,47),(1439,7,7),(3053,7,8),(2714,7,9),(3243,7,10),(2613,7,11),(2429,7,12),(1415,8,8),(2698,8,9),(2515,8,10),(3105,8,11),(2768,8,12),(1674,9,9),(3121,9,10),(2349,9,11),(2967,9,12),(859,10,10),(3219,10,11),(3308,10,12),(1557,11,11),(2458,11,12),(0xf0c93,11,26),(0xd3775,11,35),(4955,11,43),(1549,12,12),(0xe4d79,12,47),(79329,14,47),(0x47a2b,14,57),(95684,16,31),(0xf339d,16,35),(29831,16,43),(0x5e80b,16,52),(0x3a742,17,45),(0x98228,17,54),(0x4c365,17,58),(0x5d49f,18,57),(0x67b8b,19,57),(0x2f77f,22,47),(0x7936b,24,35),(0x103110,24,52),(0x8f2cb,25,45),(0x894b6,25,47),(65832,25,57),(0xca570,26,45),(0x22f3a,26,47),(0x1c892,26,54),(0x51f53,27,57),(50091,30,47),(62274,31,34),(0x579b0,31,57),(0x3076e,33,57),(0x1b136,34,43),(47863,35,45),(0x743ff,35,47),(0x1f2559,35,49),(0xcff1a,35,55),(0x20e44,35,56),(0x79273,35,57),(0xcf7ff,36,55),(36858,43,49),(84088,43,54),(9456,43,55),(4036,43,57),(0xd119e,44,52),(0xaa7d5,45,49),(0x29ed03,45,52),(0x7463a,45,54),(0x543d6,45,55),(0x3aebe,45,57),(0xdff61,47,49),(0x3074c,47,54),(0xb3db7,47,56),(0x11a41f,49,49),(0x516af,49,54),(62427,50,50),(0x8564d,50,55),(0x11c4b6,51,57),(0x5eab7,52,55),(0x1b687,52,56),(0x13d67b,52,57),(51428,53,57),(0xa17c2,54,54),(0x75a6b,55,55),(66323,56,56),(0x1f9fc,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(380,![32,-1,-40,0,-20,38,-40,15,11,-19,-6,16,-23]),(0x21147,![3,0,-1,0,-1,0,-1,-2,-2,2,0,1,4]),(1013,![1,36,4,-13,18,9,0,19,-11,9,-40,14,13]),(749,![24,-23,-17,3,38,-25,-14,25,-7,-24,-10,-40,20]),(109,![3,4,40,-1,12,-8,-40,-15,5,-23,5,18,4]),(10855,![1,-4,-1,0,3,-1,1,-3,4,1,-4,3,0])]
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
theorem conclusion : AffineWireTree.Solves t5643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5643

namespace W113Vega13.C08.N5646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33439,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x33bc5,0x11021000011,[.raw 2 0x3d7dff5 29 0x13702143b28391e380f2d0a2c022b1e2414230419021804111a103719]⟩,⟨2,0x1eaaa,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,69018,0x110101010002,[.raw 2 0x35dddff 16 0x133022404013b0139012f022402230a]⟩,⟨2,10357,0x110201010001,[.raw 2 0x35fddfd 10 0x1330224040139020104]⟩,⟨2,28859,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,31418,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,5887,0x1001010111012,[.raw 2 0x1f77577 31 0x2d3b1439283714360f2c032b05273222061a0819021806141610501b013402]⟩,⟨2,0x1dfc8,0x10110201100,[.raw 2 0x3dd7f5f 17 0x13202023b0138012f06230213020c060d]⟩,⟨2,27247,0x1100100111102,[.raw 2 0x17df55f 28 0x2d3b3c394634082b0f273c23041a06130a121c113810018c17013702]⟩,⟨2,0x1c2b6,0x110101000102,[.raw 2 0x35ddfdf 31 0x134022d3b1439283714360f2c032b05273222061a0819021806141610501b]⟩,⟨2,41512,0x1001012111000,[.raw 2 0x1f7757f 8 0x136020134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5646.length) := [(5328,0,0),(9053,0,1),(10187,0,2),(9709,0,3),(11253,0,4),(8980,0,5),(9612,0,6),(10178,0,7),(8985,0,8),(10201,0,9),(10119,0,10),(9837,0,11),(9741,0,12),(4481,1,1),(10602,1,2),(10026,1,3),(10396,1,4),(9207,1,5),(10281,1,6),(10419,1,7),(9223,1,8),(10945,1,9),(10364,1,10),(10310,1,11),(9682,1,12),(62089,1,35),(0x1f4263,1,45),(0x11b58e,1,52),(4808,2,2),(10414,2,3),(9352,2,4),(10533,2,5),(10055,2,6),(9970,2,7),(10475,2,8),(9479,2,9),(10063,2,10),(9879,2,11),(10317,2,12),(4929,3,3),(9808,3,4),(9993,3,5),(9899,3,6),(10156,3,7),(9999,3,8),(10253,3,9),(10001,3,10),(10329,3,11),(10253,3,12),(5320,4,4),(10301,4,5),(9667,4,6),(9599,4,7),(10314,4,8),(9280,4,9),(9564,4,10),(9606,4,11),(9706,4,12),(4788,5,5),(10330,5,6),(10241,5,7),(9615,5,8),(10884,5,9),(10143,5,10),(10364,5,11),(9536,5,12),(5039,6,6),(10078,6,7),(10339,6,8),(10219,6,9),(9701,6,10),(10489,6,11),(9825,6,12),(4897,7,7),(10250,7,8),(9654,7,9),(10242,7,10),(9622,7,11),(10553,7,12),(4787,8,8),(10929,8,9),(10122,8,10),(10363,8,11),(9557,8,12),(4709,9,9),(9817,9,10),(9815,9,11),(10141,9,12),(4976,10,10),(10264,10,11),(10413,10,12),(4714,11,11),(10365,11,12),(0x1652e1,11,35),(0x1e0b7,11,43),(0x54eb4,11,56),(0x26771a,12,12),(67494,12,43),(0x2c4934,12,47),(0x2624b,13,59),(66532,15,59),(0x14251f,16,35),(0x13bd11,16,36),(21745,16,43),(0x38abe,16,52),(24164,17,25),(18086,17,43),(0x6049b,17,45),(13738,17,49),(0x3e3fb,17,58),(47796,17,59),(16322,19,25),(0x406e1,19,57),(0x82a56,19,59),(21299,21,59),(4631,25,25),(0x206cd,25,29),(0x45c5e,25,35),(0x33b19,25,45),(0x2d1d9,25,51),(0x2a61c,25,58),(0xa5560,26,59),(0x205e3,28,59),(0x390ed,29,52),(0x1f1ec,29,57),(0x35909,30,59),(0x430ae,32,36),(0x3f176,32,52),(97776,32,55),(0x203a1c,34,36),(26764,34,43),(0x12f6d8,34,56),(0xcbdaf,34,57),(0x297f46,35,35),(0x24329,35,43),(0x1efde3,35,44),(0xc7cea,35,47),(0x236e5c,35,55),(0x11b216,35,56),(0x1c6e8f,35,57),(0x4d804,35,59),(0x4e89b8,36,51),(0x5fea8,37,59),(2358,43,43),(36708,43,45),(15437,43,52),(21302,43,57),(63809,43,58),(0x14bfd1,44,52),(0x7041b,44,56),(0xb3f64,45,56),(0x30274,46,52),(0x216c0,46,59),(27342,47,47),(0xf0653,47,52),(0x754ae,47,56),(0x932e8,49,56),(43182,49,59),(0x434f7,51,56),(0x18280b,51,59),(0xb418f,52,52),(0xecddc,52,55),(0x25466,52,56),(0x6d864,54,55),(0xee4af,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(594,![7,10,4,-16,-5,3,-26,19,3,2,-23,40,-8]),(929,![2,-12,-40,39,-10,-5,4,25,-5,-18,9,12,-35]),(644,![22,0,11,10,-18,-24,-25,21,-24,-19,26,-1,40]),(231,![28,40,-23,5,-21,32,-3,-16,32,-34,-9,-14,14])]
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
theorem conclusion : AffineWireTree.Solves t5646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5646

namespace W113Vega13.C08.N5648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20f15,0x112001010001,[.raw 2 0x35fddfd 8 0x133020139020104]⟩,⟨2,68433,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013902]⟩,⟨2,0x27384,0x11021000011,[.raw 2 0x3d7dff5 25 0x13702463c0a38032b021f021a2018021304121c1122105515]⟩,⟨2,73248,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,37328,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,68626,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,4094,0x1100120111100,[.raw 2 0x17df55f 25 0x463c0a38032b021f021a2018021304121c1122105515013702]⟩,⟨2,0x2fe69,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x21458,0x110021000011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1d594,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013b0136012d020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5648.length) := [(14366,0,0),(29221,0,1),(29393,0,2),(29702,0,3),(29167,0,4),(29398,0,5),(28709,0,6),(29311,0,7),(28972,0,8),(28545,0,9),(29302,0,10),(29314,0,11),(28945,0,12),(14513,1,1),(29079,1,2),(29082,1,3),(29252,1,4),(29086,1,5),(29084,1,6),(29045,1,7),(29100,1,8),(29098,1,9),(29050,1,10),(29088,1,11),(29089,1,12),(0x19fe02,1,14),(0x10f4ec,1,17),(0x68531,1,19),(0x2d1d7,1,21),(0x57499,1,27),(0x1fa32,1,33),(0xf78c8,1,37),(60853,1,41),(0xb9405,1,46),(13733,2,2),(29590,2,3),(29225,2,4),(29673,2,5),(29801,2,6),(28665,2,7),(29362,2,8),(29487,2,9),(28137,2,10),(30424,2,11),(28875,2,12),(0x6fedb,2,55),(13982,3,3),(28796,3,4),(27863,3,5),(29424,3,6),(29089,3,7),(28857,3,8),(30110,3,9),(29182,3,10),(28677,3,11),(31123,3,12),(0x170817,3,29),(16836,3,32),(0x12ae66,3,35),(0x123828,3,54),(0x35b13,3,59),(0x200bc8,3,60),(14345,4,4),(28709,4,5),(29280,4,6),(29281,4,7),(29000,4,8),(29282,4,9),(29343,4,10),(29217,4,11),(29476,4,12),(14110,5,5),(29383,5,6),(29205,5,7),(29110,5,8),(29916,5,9),(29493,5,10),(28208,5,11),(29480,5,12),(14151,6,6),(29277,6,7),(29094,6,8),(28568,6,9),(29393,6,10),(28861,6,11),(28936,6,12),(14451,7,7),(29233,7,8),(29407,7,9),(28707,7,10),(29298,7,11),(29259,7,12),(14565,8,8),(29133,8,9),(29445,8,10),(28609,8,11),(28065,8,12),(13672,9,9),(29829,9,10),(29077,9,11),(27428,9,12),(54262,9,43),(14110,10,10),(29634,10,11),(29401,10,12),(14049,11,11),(30919,11,12),(49643,11,43),(13972,12,12),(0x172373,12,17),(0x32c883,12,35),(50037,12,43),(0x534b3,12,49),(0x1f694e,12,52),(0x2a808a,12,57),(0x3f5393,12,60),(39126,13,43),(0x8e630,16,35),(27044,16,43),(0xa4f5d,16,60),(6085,17,29),(0x2f0fc,17,34),(0x29ffa,17,60),(24274,18,43),(20368,19,43),(41802,22,54),(86058,22,56),(19870,24,43),(19610,25,47),(0xe33df,25,55),(0x85b6b,29,35),(0x1fbf7,29,52),(0x7e164,29,60),(0x70a67,32,35),(60245,32,52),(0x8616c,32,60),(32769,34,43),(0x38470,34,54),(0x1d834f,34,60),(0xb8452,35,35),(31641,35,43),(0x3a3b0,35,51),(0xa7ebe,35,60),(0x1789f8,36,36),(0x182e54,36,39),(0x89236,36,47),(0x4b8fc,36,55),(0xaed69,36,59),(12008,43,44),(12465,43,51),(0x14522a,46,52),(0x2fe25,46,60),(86729,47,59),(0xd26cf,48,52),(0x13bd75,49,60),(0x11ed45,51,52),(0x521b1,51,57),(0x1a0f28,51,60),(0x5b4aa,52,54),(0x5f29b,52,59),(0xe09b6,52,60),(0xb0ddb,54,55),(0x28bef,55,55),(0x23529,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(245,![8,0,-26,0,-5,2,-6,-7,2,16,-18,40,8]),(91,![6,0,-9,9,-3,9,1,2,9,-40,8,9,12]),(1439,![5,0,-7,-1,-12,-12,18,5,-12,-7,16,15,-40]),(17664,![1,0,-4,0,0,1,3,-1,1,2,-3,2,1]),(3559,![6,0,-40,2,0,11,28,-12,12,23,-27,18,5]),(44319,![1,0,0,2,1,-1,-1,0,-2,-1,0,3,4]),(9,![7,0,2,20,5,-9,-5,0,-18,-13,-2,27,40]),(179,![13,0,11,-40,-12,-29,11,0,3,31,3,-23,40])]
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
theorem conclusion : AffineWireTree.Solves t5648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5648

namespace W113Vega13.C08.N5651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa28a47f7dfabecfc0,0x12011000011,[.raw 2 0x3df5ff5 8 0x13702013c020b04]⟩,⟨2,0x11c247aaf166d6351e,0x112011000011,[.raw 2 0x35f5ff5 8 0x137020b04013c02]⟩,⟨2,0x222efa3fd3d5a3cd0,0x110011002011,[.raw 2 0x35f5ff5 6 0x13d02013c02]⟩,⟨2,0x665427239f905147e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x8003836d7c74a088e,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x4bbb284157bed54cc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x4ce6e84c89966ea40,0x110201010001,[.raw 2 0x35fddfd 33 0x1963e643b193819344b2d012b0129019624281d0a1301c80c0293170139020104]⟩,⟨2,0x7696dc6ef8e213a8e,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x23e7494efe82c6130,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x6855d67a787b2036c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x1dd1a2ee767bf1ba8,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2e5c5784355ccd004,0x1110010001112,[.raw 2 0x15f7f57 14 0x13102013c0137012d022402230a]⟩,⟨2,0x2d40ceeaa5f1ca8b6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x9fbd15f4475e04dc,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013b0136012d020108]⟩,⟨2,0x475eb761a30879fca,0x1120100111100,[.raw 2 0x17df55f 27 0x53e373c053a2833022b142002132810020e020d460c5f17013702]⟩,⟨2,0x14950f5750eb775a0,0x1120101111000,[.raw 2 0x17dd57f 14 0x13e013b012c040c02010a012f02]⟩,⟨2,0xf0816289ac792d42,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x92e43a5aac2b1ef6a,0x110102000101,[.raw 2 0x35dffdd 8 0x134020136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5651.length) := [(0x4ef99f7401effb0a70,1,14),(0x2dde5693e6524b9a90,1,17),(0x188bfa229a03db21f4,1,19),(0x1634cb70f0562ef310,1,25),(0x48b06ea3614e6d21fc,1,33),(0x65763a0fea35794f2,1,41),(0x10b561069ceb53c198,1,42),(0x11c58a83a710abfa3a,1,56),(0xb51988c88ddae588c,11,43),(0x287ee4f8a9bacd1e94,11,52),(0x36ec80bdd6a6c8e608,12,14),(0x351c7aa9a5e3de658,12,17),(0x3b34e9fd57f252c03c,12,25),(0x27bef98a9fd7fd80c,12,43),(0x1168bdfe2fde8b02a,13,43),(0x3fe5537660c1a3618,13,55),(0xf7a0bec94fec3a7ac,14,52),(0x15a7945fbb0e70dff8,16,52),(0x40ecded31488568fac,16,61),(0x2729029ba1f36d21c,16,62),(0x1367263d56bd98efd0,17,52),(0xc2bfdfb0d70403cf2,17,62),(0x7ed17e112e25795f0,19,25),(0x863151b6f1d184b56,19,45),(0x2563089840476afa8,19,62),(0x25502e4e2aa2bc426,22,56),(0x1a5bd5ae05eab0376a,23,62),(0xbc40143e160db5992,24,55),(0xab01c1bb2219d984,24,62),(0x5d2c81a1eedc96d818,25,34),(0x1d0adc1a795e9017f8,25,45),(0x1a385a8cc55daebbc,25,47),(0xce463f133592e94e2,25,48),(0x72d0b8c850fcaa80e,25,49),(0x3374155ee9e6420c3e,25,60),(0x364a373ced3f449550,25,62),(0x66d71a87851d42158,29,55),(0x5460e7926f6cd5be6,30,62),(0x2ac4ca73d37f46b2c2,31,62),(0xd5f8e7a5feb6ad7c,34,43),(0x567fede2f167dfbc72,34,56),(0x8d642160f24982e68c,34,61),(0x448c2ac3d0878f4d0c,35,35),(0x95d256f28dc5203d8e,35,45),(0x4ca83b8c900e1f78d0,35,52),(0x108a836a806a6288ce,35,61),(0x19f18cc0ea49e5ba00,36,44),(0x88e6b4a2f7776a45ce,36,59),(0x90e74f58968b60a9e,36,60),(0x7471f6e2f576cef51e,36,62),(0xff80d9bd266f9397,42,62),(0x27f4e7476db2e5c,43,43),(0x6acb7ac6bc78c55a,43,47),(0x28b4f3d6a36a145a0,43,49),(0xfca1e73e862e7c2e,43,51),(0x1036cdcbbf662bf47,43,58),(0x4760180eef9295159b,45,45),(0x63e9a1fc1ad85a4b12,45,60),(0x6a2482c3fd48376bc4,46,52),(0xc92fcf022a805cc2c0,46,61),(0x4b39d87baf729183e,47,55),(0x297f93a9097d3570fc,47,56),(0x133e1fcc4360d410fd,47,58),(0x1195c241a1d277557d,48,55),(0x36744e0793e4263252,51,52),(0x4944c9c11e6041bcc9,51,61),(0x2ab1d3e42291c70185,52,52),(0x489ba678f10df6679f,55,55),(0xf54f49c3e00d650b4,55,58),(0x125be3fbf8a34e08b0,56,57),(0x87c74c1eec93acded,56,60),(0x473a34a537715ecfa,58,58),(0x44eea73801debf2f1e,59,59),(0x3b5a76fbc3bd0c9e53,59,61)]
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
theorem conclusion : AffineWireTree.Solves t5651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5651

namespace W113Vega13.C08.N5652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x35e73,0x12011000011,[.raw 2 0x3df5ff5 8 0x13702013c020b04]⟩,⟨2,94464,0x21011000011,[.raw 2 0x3f75ff5 28 0x13702413c053a3c33032b1c20021d021604113810020d780c018717]⟩,⟨2,1789,0x112001010001,[.raw 2 0x35fddfd 8 0x13302013e020304]⟩,⟨2,75594,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩,⟨2,0x19e2d,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,62629,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,30442,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,6662,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020b04013702]⟩,⟨2,13504,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1f428,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,75486,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013b0136012d020108]⟩,⟨2,13518,0x1110010001112,[.raw 2 0x15f7f57 14 0x13102013c0137012d022402230a]⟩,⟨2,71923,0x112011000011,[.raw 2 0x35f5ff5 8 0x137020b04013c02]⟩,⟨2,85921,0x1120100111100,[.raw 2 0x17df55f 28 0x413c053a3c33032b1c20021d021604113810020d780c018717013702]⟩,⟨2,8165,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,5049,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5652.length) := [(2404,0,0),(4432,0,1),(4673,0,2),(4755,0,3),(4770,0,4),(4948,0,5),(4667,0,6),(4914,0,7),(4793,0,8),(4451,0,9),(5153,0,10),(4469,0,11),(4578,0,12),(2483,1,1),(4880,1,2),(4763,1,3),(4466,1,4),(4805,1,5),(4820,1,6),(4811,1,7),(4810,1,8),(4830,1,9),(4801,1,10),(4816,1,11),(4815,1,12),(0x6a7ce,1,13),(0x10b6c3,1,17),(0x2327f,1,19),(0x103077,1,21),(0x585f7,1,25),(0xdb1ae,1,29),(14212,1,41),(16038,1,46),(2637,2,2),(4436,2,3),(4569,2,4),(4795,2,5),(5410,2,6),(4201,2,7),(4581,2,8),(4315,2,9),(5516,2,10),(4358,2,11),(5189,2,12),(2331,3,3),(4903,3,4),(4789,3,5),(4908,3,6),(4697,3,7),(4665,3,8),(5083,3,9),(4686,3,10),(4530,3,11),(4529,3,12),(0x3b68c,3,45),(0xd272e,3,56),(0x1fbf7,3,58),(0x66f4c,3,61),(2269,4,4),(4804,4,5),(4819,4,6),(4986,4,7),(4796,4,8),(5034,4,9),(4819,4,10),(4873,4,11),(4892,4,12),(2123,5,5),(4341,5,6),(5068,5,7),(4514,5,8),(5376,5,9),(4225,5,10),(5121,5,11),(4960,5,12),(1643,6,6),(5585,6,7),(4659,6,8),(4489,6,9),(4598,6,10),(4948,6,11),(4413,6,12),(2075,7,7),(4897,7,8),(4831,7,9),(4501,7,10),(4721,7,11),(4718,7,12),(2241,8,8),(5401,8,9),(4605,8,10),(4663,8,11),(4675,8,12),(2065,9,9),(4339,9,10),(4915,9,11),(4017,9,12),(2297,10,10),(5300,10,11),(5515,10,12),(1863,11,11),(3927,11,12),(37601,11,43),(2135,12,12),(0x9221e,12,35),(0x1a164,12,43),(0x1a5d89,12,57),(0x3e95e,12,60),(25502,12,61),(44382,13,43),(0x4cfaf,13,61),(3475,14,43),(211,15,43),(0x6135a,16,36),(19654,16,43),(0x1d9b3,16,52),(0x4602e,16,61),(0x533c4,16,62),(33466,18,43),(31944,22,61),(0x209d8,25,29),(0x111f5a,25,34),(35807,25,47),(0xc2c94,25,60),(122,27,43),(11504,29,43),(0xd0793,29,52),(82624,29,55),(0x121416,29,61),(0x729f3,29,62),(0x40753,32,36),(32335,32,52),(0x72dc8,32,61),(0x136dea,34,56),(0x1b29ec,34,61),(0x1882fc,35,36),(0x1bdf9e,35,52),(0x1874e4,35,61),(0x324d5,36,47),(0x709fc,36,49),(0xbfdbb,36,59),(0x7ed7a,36,60),(688,40,43),(10557,43,49),(21742,43,52),(0x136467,45,60),(30656,46,52),(9047,47,55),(0x4e5e1,47,56),(63955,47,58),(0x13d545,49,61),(0x1304dc,49,62),(58762,51,52),(0x53c1b,51,61),(0x10cd3d,51,62),(0x3aab2,52,54),(0x3e4c4,52,56),(0x20293,55,55),(0x171254,55,58),(0x3257b,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(410,![1,0,10,6,0,-26,-40,34,-8,12,-18,19,14]),(3244,![14,0,2,-5,-1,-10,26,-18,-18,16,-6,19,40]),(1550,![3,0,40,-11,-4,-10,-10,-4,-15,-28,33,-14,14]),(1211,![12,0,-32,5,1,0,40,-20,12,29,-34,26,19]),(286,![7,0,20,13,0,-11,-27,8,9,-16,-25,40,13]),(193,![9,0,11,-8,-9,-28,-11,12,-24,40,1,-3,11])]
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
theorem conclusion : AffineWireTree.Solves t5652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5652

namespace W113Vega13.C08.N5656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 37 → CachedRows.Data := ![⟨2,0x618e399cd55729506c658,0x12011000011,[.raw 2 0x3df5ff5 29 0x137024b404b3e01913c462c032b021d021c021a02184011201001e617]⟩,⟨2,0x50868156d3271c3c808fac,0x21011000011,[.raw 2 0x3f75ff5 33 0x137020a3d7d3c053a6e330a31052b3820021d021604126410060d01dc0c01ff1b]⟩,⟨2,0x5b88ed4815b3572c14d0,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020140013c012c06]⟩,⟨2,0x1f95a3562a84865ab56344,0x11021000011,[.raw 2 0x3d7dff5 25 0x137020f40053f0f360a2d012b0a240219041808110e101e15]⟩,⟨2,0x4b2a8828d56d141d509ac0,0x210010000111,[.raw 2 0x3df7fd5 8 0x14002012c020c04]⟩,⟨2,0x101bc4679ef95196542310,0x1210010000111,[.raw 2 0x1df7fd5 8 0x140020c04012c02]⟩,⟨2,0x630dd76e8267c4170f97f0,0x110010000211,[.raw 2 0x35f7ff5 8 0x14002013c020604]⟩,⟨2,0x1639bbd78e6902e7303f44,0x1102100111100,[.raw 2 0x17df55f 29 0x4b404b3e01913c462c032b021d021c021a02184011201001e617013702]⟩,⟨2,0x22d2ad26a4f78c0ef87aa0,0x1001010110012,[.raw 2 0x1f775f7 25 0x193e012b3222021d021a16190a180210280150130134020304]⟩,⟨2,0x12132d85aa2597de30ea08,0x1001010111012,[.raw 2 0x1f77577 27 0x143e052c012b1e22021a10190618021402106e031e013c17013402]⟩,⟨2,0x1cc3a622eb0732317be40,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020140020c04]⟩,⟨2,0x21ca9d05e1969598ac47b8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1ed6bbc3c985817c4d0438,0x1100120111100,[.raw 2 0x17df55f 25 0xf40053f0f360a2d012b0a240219041808110e101e15013702]⟩,⟨2,0x1615ab72e2fab2c25a6f44,0x1120100111100,[.raw 2 0x17df55f 33 0xa3d7d3c053a6e330a31052b3820021d021604126410060d01dc0c01ff1b013702]⟩,⟨2,0x1ebe6e752b30b18df66c00,0x110101020001,[.raw 2 0x35ddffd 14 0x1330224040140013c0136020108]⟩,⟨2,0x17cab5856ea7c6adb5fb60,0x1001020110011,[.raw 2 0x1f7f5f5 23 0x193e012b3222021d021a16190a18021028015013013f02]⟩,⟨2,0x95257b1ff9b7e170532b0,0x1001010110200,[.raw 2 0x1f775ff 14 0x140013d01360601340203020106]⟩,⟨2,0x1741f1f73f2a68d9264b0,0x1102100110100,[.raw 2 0x17df5df 10 0x13d020b040137020304]⟩,⟨2,0x1390019d485204bb2e8460,0x1001101110002,[.raw 2 0x1f5d5ff 35 0x373d463c323a4b371934012b01962428230c20161902161413201201b41b0140020304]⟩,⟨2,0x19295254afb918c701a2e8,0x1001101111002,[.raw 2 0x1f5d57f 32 0x7d3c4b3719343230012b01962428230c2016190216341201960301b419014002]⟩,⟨2,0xa776595655e794868ff18,0x1100120110100,[.raw 2 0x17df5df 16 0x140013d01360224020b0a0137020304]⟩,⟨2,0x848a11de4752b8aac9e40,0x110020000111,[.raw 2 0x35fffd5 21 0x14002053f0f360a24021d02180217021402131411]⟩,⟨2,0x1ab90b80602ecbead46350,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13b020104012d0223020c020308]⟩,⟨2,0x6dfbd4d5f1bfc380ea060,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x28ccd5acb167e339e5cfd8,0x121001010001,[.raw 2 0x377ddfd 8 0x133020127020c04]⟩,⟨2,0x1ca2d2d9adef20b1ac1e50,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0xedc20c48e1231b9cfbd58,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xcce9702acd830fc2aaba8,0x101201011001,[.raw 2 0x377dd7d 12 0x12d020304013b020c020106]⟩,⟨2,0x34390af6d6c01066a3f30,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013b020104]⟩,⟨2,0x3655bfe8c17e250d5c188,0x1011021000001,[.raw 2 0x1d7dffd 16 0x13a020240013c0136012c022402010c]⟩,⟨2,0x7c1cd3f6cc455adc3b4a0,0x1011021000011,[.raw 2 0x1d7dff5 14 0x130020240013c0136012c02240a]⟩,⟨2,0x6621d5e43c64d623253c8,0x1100100111102,[.raw 2 0x17df55f 27 0x1e401e3c05340f31012b3c241e23021a0e12081104103717013702]⟩,⟨2,0x1f4abe96258d40c6656f8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x16a77847d5a4e59bbc1f78,0x1010210101100,[.raw 2 0x1df775f 10 0x132020c04012d020104]⟩,⟨2,0x1c766d252679e403abfde0,0x1010010101102,[.raw 2 0x1df775f 18 0x140013c013a0224022302030c012d020104]⟩,⟨2,0x1c5ff9a9e81ea1e81bd978,0x110201010001,[.raw 2 0x35fddfd 10 0x1330224040139020104]⟩,⟨2,0x8c098b61b4252e3d50560,0x112001010001,[.raw 2 0x35fddfd 8 0x133020139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5656.length) := [(0x7cd534c55b1c09654ee30,1,38),(0x166ab7a907844e371a048,1,41),(0x9fd3c8714a0da1aa49e98,1,42),(0xf197c63db15410646f10,1,43),(0x10d0a57a6db17f853506e0,3,38),(0x22829c6ddd17c9b86f6258,3,41),(0x2077cee26cd56438424780,13,35),(0x48b07146f0433f0387a420,13,52),(0x758cf423737217a030b80,13,60),(0x5469f177f7132b96cbdac4,16,16),(0x65c1898e4caf55e9b6ba50,16,36),(0x18daf224cd397ff554ea2c,16,43),(0x47a0d708af2954ddfbcf5c,17,17),(0xf9ac9463f8d5738c64dc38,17,46),(0xa6785ed0ee272f1f27670,17,54),(0x101eabba254a313bb49600,18,43),(0x58e6018df190d27e48850,19,43),(0x18d08e12de0074a3f667ee0,20,36),(0x219be494a1d66adcd53770,20,64),(0x99df63c9c9da4f92e9aac0,22,36),(0x19cc0f485e0103967e7fe90,22,54),(0x619c0dc312b25061f74050,24,61),(0x10931ffb26df5fae8e6368,24,64),(0x15996c5f9ee3f3a55eba8,25,43),(0x4e585d885617891ea31b40,25,46),(0xe3b382f6dc6dc558f4aeb0,25,61),(0xb05201ada9340b23ba86b0,25,62),(0x6e1c589796c0f2dff939a0,29,45),(0x256ef6aa5ad75e6e3bc0e8,29,52),(0x4c8f2acba0c83b387d3710,31,35),(0x3019ed36d35a820f2373be0,32,36),(0x402c8435ad09b667edebd0,33,46),(0x5630f58d317b7049fcc720,33,51),(0x1cd241fc6cfe340e6048e0,35,38),(0x447fb8186b833fcbe3948,35,40),(0x9ecd11eeeaaa371f5def0,35,41),(0x912b2ad614ab3041c4dd0,36,43),(0xf3e74665f10ddf92c239,43,43),(0xe450b3985a884dffac934,43,44),(0x51773f88a6f0b0719a4d0,43,49),(0x20ee32b1609bf6211a4ddc,43,53),(0x13781832eff95a46c6ed40,43,54),(0x244df134cf37db655337f4,43,62),(0xa660d40b2ed1d2606237d8,44,44),(0x8033361843721fadcf38,46,52),(0x17cd4c7ad90b80642eeb868,47,64),(0x1ce43aeff3cb6c3956f1450,49,49),(0xa8f431340d85cc0b62434c,50,59),(0xdb91772aa02dcf6af8dc7c,51,52),(0x97644d76927afa0c9970e0,52,56),(0x1ab122e9018d940fe4d6d50,52,62),(0xbf4a9afea4e91a17ecaeb0,54,61),(0x38504dd20eba0f84594a7d7,55,55),(0x7d372b301c0002cb560190,56,60),(0x33507501df9d0962a019e0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5656

namespace W113Vega13.C08.N5657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,43573,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013d0131012c06]⟩,⟨2,69594,0x21011000011,[.raw 2 0x3f75ff5 32 0x137026e40783d0f3c053a6e337831052b3820021d021604126410060d01ff1b]⟩,⟨2,67413,0x1102100111100,[.raw 2 0x17df55f 10 0x13d0131012c06013702]⟩,⟨2,0x1e980,0x110210000111,[.raw 2 0x35f7fd5 21 0x1380231062f062d0a240423021002010711014002]⟩,⟨2,938,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,32856,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,40854,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,4833,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013b0136012d020108]⟩,⟨2,18730,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,49284,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,0x2401a,0x1001010110012,[.raw 2 0x1f775f7 25 0x193e012b3222021d021a16190a180210280150130134020304]⟩,⟨2,66524,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13d01310130012f0209012c02]⟩,⟨2,77316,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,7302,0x1001020110011,[.raw 2 0x1f7f5f5 23 0x193e012b3222021d021a16190a18021028015013013f02]⟩,⟨2,2107,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,2895,0x110101001102,[.raw 2 0x35ddf5f 25 0x134020304193e012b3222021d021a16190a18021028015013]⟩,⟨2,0x1ba61,0x1110010001112,[.raw 2 0x15f7f57 33 0x131025040283d283950372834782d032b32275a2401c8230a2204133c01019b1b]⟩,⟨2,63333,0x1120100111100,[.raw 2 0x17df55f 32 0x6e40783d0f3c053a6e337831052b3820021d021604126410060d01ff1b013702]⟩,⟨2,29667,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04014002]⟩,⟨2,36737,0x110201010001,[.raw 2 0x35fddfd 10 0x1330224040139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5657.length) := [(7466,0,0),(15642,0,1),(15532,0,2),(15720,0,3),(14884,0,4),(15774,0,5),(15291,0,6),(15907,0,7),(15832,0,8),(15467,0,9),(15765,0,10),(15490,0,11),(15416,0,12),(8173,1,1),(15896,1,2),(15690,1,3),(15934,1,4),(15606,1,5),(15073,1,6),(15367,1,7),(15512,1,8),(14695,1,9),(15397,1,10),(15690,1,11),(15674,1,12),(0xaea0c,1,17),(0x9af836,1,35),(0x75147a,1,45),(0x149aad,1,47),(0x225b20,1,49),(0x9ca79,1,51),(0xbc95e,1,52),(0xee898,1,57),(0x469331,1,58),(0x1c4cf4,1,62),(7003,2,2),(15836,2,3),(15570,2,4),(16478,2,5),(14185,2,6),(16043,2,7),(16354,2,8),(14715,2,9),(15751,2,10),(15720,2,11),(13912,2,12),(7657,3,3),(15592,3,4),(15024,3,5),(15487,3,6),(15593,3,7),(15510,3,8),(15437,3,9),(15535,3,10),(15068,3,11),(0x3bcabe,3,12),(0xf06d7,3,49),(0x279b40,3,56),(0x5dd1f,3,62),(7499,4,4),(15918,4,5),(15437,4,6),(15695,4,7),(15780,4,8),(15467,4,9),(15669,4,10),(15752,4,11),(15498,4,12),(7460,5,5),(16481,5,6),(14723,5,7),(14858,5,8),(15909,5,9),(15087,5,10),(15542,5,11),(16609,5,12),(7174,6,6),(16308,6,7),(15975,6,8),(15288,6,9),(15754,6,10),(15025,6,11),(14267,6,12),(0xb244a,6,62),(7487,7,7),(15119,7,8),(15776,7,9),(15310,7,10),(15819,7,11),(16055,7,12),(7531,8,8),(15549,8,9),(15337,8,10),(15468,8,11),(16267,8,12),(7914,9,9),(15578,9,10),(15269,9,11),(14909,9,12),(7694,10,10),(15443,10,11),(15783,10,12),(7331,11,11),(15770,11,12),(44458,11,43),(6922,12,12),(37481,12,35),(0x1a182,12,43),(0x15b6c7,12,64),(0x3a415,16,47),(0x29156,16,55),(20281,18,43),(80325,25,51),(48382,25,60),(0x230c7,25,61),(0x3aabd,25,62),(0x3ede6,26,62),(0xdb74b,34,55),(0xb45d1,34,56),(0x237d32,35,36),(63792,35,43),(0x99cc8,35,48),(0x170472,35,54),(0x70662,35,56),(0x1370e6,35,59),(0x7ecf6,35,61),(0xd4ecd,35,62),(0x5e00e,35,64),(0x5b635,36,47),(0x132ff3,36,50),(14067,36,55),(0x83f65,36,59),(867,43,43),(58516,43,44),(21715,43,45),(7448,43,51),(18633,43,52),(22638,43,53),(58202,43,58),(30006,43,59),(62020,43,62),(0x5654e,44,52),(70215,45,46),(0x5ff01,45,52),(0x66f75,45,64),(0xab4a4,47,49),(0x7fd5c,47,56),(66681,49,49),(49808,52,54),(0x130a4c,52,56),(0x188907,52,62),(0x60c01,54,61),(0x146763,55,55),(0x6ef1f,57,62),(56714,59,59),(53748,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(832,![7,0,39,-6,5,-29,34,-20,-20,13,-9,1,40]),(3215,![8,0,-12,17,1,-1,17,-18,1,1,-2,40,-14]),(838,![16,-8,6,26,-15,-40,-3,17,11,-7,17,-7,-10]),(6336,![2,40,17,7,8,0,-14,-3,6,-30,0,9,6]),(875,![8,37,-21,-40,-10,-23,20,-4,28,18,1,-7,-14])]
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
theorem conclusion : AffineWireTree.Solves t5657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5657

namespace W113Vega13.C08.N5658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x3666d599784cf6f3edfac40,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013d0131012c06]⟩,⟨2,0xd4e5839041e8daccd2b89a4,0x21011000011,[.raw 2 0x3f75ff5 29 0x13702053f193c053a14330531012b0c20021d02111410020f280c3719]⟩,⟨2,0x99de932207e52ba44f1b2a8,0x1001010110002,[.raw 2 0x1f775ff 14 0x13f013901350601340203020106]⟩,⟨2,0xd79e97b52df5ad07b8aad4,0x1001010111002,[.raw 2 0x1f7757f 38 0xf3f733e01a53932370196360f32232c0e2b01822308161412221001a00302bb1b0134020104]⟩,⟨2,0x1b220745c614e5e20a2a8a8,0x1101021011011,[.raw 2 0x177dd75 12 0x1360131012d020108013b02]⟩,⟨2,0x1c2e1a288a63200bcde7ed8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x14ac4d5200289ff510036c,0x101201011001,[.raw 2 0x377dd7d 12 0x12d020304013b020c020106]⟩,⟨2,0x16fb288f6bb670ead6a0266,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xcf0ab7054957a937718094,0x11011000012,[.raw 2 0x3d75ff7 29 0x137021e3f1e391e341431052c052b0a241e230a1f0a121c1120106419]⟩,⟨2,0x52852cd8cb91ea99b96e662,0x1102100111100,[.raw 2 0x17df55f 10 0x13d0131012c06013702]⟩,⟨2,0x1f9de4b9cedda01fe7774de,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13c020137020b04]⟩,⟨2,0x2246dadbf65e364dad34050,0x1110020001111,[.raw 2 0x15fff55 12 0x13102013b0136012d020108]⟩,⟨2,0x7245fa9e47c3b934ccfbebc,0x1001010110200,[.raw 2 0x1f775ff 14 0x13f013901380601340203020106]⟩,⟨2,0x27a4e8802b1cee4d8f70ab8,0x1100120111100,[.raw 2 0x17df55f 16 0x13f013901380131012c02240c013702]⟩,⟨2,0x1e7eafde1c7a2fc1e53e278,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13202013f020b020606]⟩,⟨2,0x9ea941cb381011c74a4a2d8,0x110211000011,[.raw 2 0x35f5ff5 10 0x1370224020b06013c02]⟩,⟨2,0x43678a2991e58ffe4ce884,0x110211001011,[.raw 2 0x35f5f75 12 0x1370131012c022408013d02]⟩,⟨2,0x2a2688aa68dda57da9f5d34,0x110101020001,[.raw 2 0x35ddffd 16 0x133022404013f01390138020302010a]⟩,⟨2,0x5001738c282bde1a71679b2,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x13f01360134067d2f7d2c052b361e021d021c021b041a6810020f028915]⟩,⟨2,0x24a22dc0b6f5cdf49a63788,0x121001010001,[.raw 2 0x377ddfd 8 0x133020127020c04]⟩,⟨2,0x1a151f14d7fa5150c46ec8c,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x51d786dca7af643bcd067e0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0xa9cc3f7f3741b83b85b749c,0x1001001110002,[.raw 2 0x1f7d5ff 27 0x13f01360134060531142f142d052c012b0a1f021410101e032d13]⟩,⟨2,0x1143c52740fbee07585dfb8,0x1121110000,[.raw 2 0x3f5d5ff 12 0x13b0136012d020108013102]⟩,⟨2,0x17fee52d9985c572d915458,0x1000120110100,[.raw 2 0x1fdf5df 16 0x13f0139013802240801370131012c06]⟩,⟨2,0x35374e1a76c545caa15f6dc,0x1000120111100,[.raw 2 0x1fdf55f 16 0x13f01390138022402030a0137020b04]⟩,⟨2,0x2269dfffe4aeda9ae40afc4,0x1110010001112,[.raw 2 0x15f7f57 34 0x131024b3f233d283c14395f37018234283201962c032b0f2750242619061701cd1b]⟩,⟨2,0x5b7edde316195b9f76db50c,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x2f2b2d14842ff4da7265e8,0x1000110121100,[.raw 2 0x1fd775f 14 0x13f01390138022402030a012e02]⟩,⟨2,0xbc2b1f2d5635999d91f1f8,0x1010210000111,[.raw 2 0x1df7fd5 15 0x13d01310130012f0424020b012c02]⟩,⟨2,0x2cb5cf15e97f9c558c77e14,0x110110201100,[.raw 2 0x35d7f5f 12 0x13b0131012c06013f020604]⟩,⟨2,0x313a3d979b61f23dfaa08ac,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x9ec9505ac204ac235fd938,0x1010210100110,[.raw 2 0x1df77d7 12 0x13b020c020106012d020304]⟩,⟨2,0x3749040a3cac2bc4ce7d3e8,0x110110001102,[.raw 2 0x35d7f5f 12 0x1320131012d06013f020604]⟩,⟨2,0x223b989b5cca1025cd5b764,0x110201010001,[.raw 2 0x35fddfd 10 0x1330224040139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5658.length) := [(0xb1c184fa9717a01a64ed40,3,38),(0x111b7fef339b959c91f628,3,40),(0x8590e685c373eb8e1de1824,3,41),(0x1d7436ae4c1754726609950,3,43),(0xb7a106b9c0802e6926f29c8,12,33),(0x455f2ac3f7973ccb6a5dc28,14,14),(0xfe97df4f12ab31a82c74d34,16,16),(0x236f4221a6a3867f43f7f9c,16,43),(0x117f998980298588a6d8d648,16,59),(0x82137e88b3359d5f5d76f5c,17,17),(0x213ee25f7655d955dd1e170,17,33),(0x589f2afefc337aca963494,17,63),(0x11fa1d42df34a7bd73fdc7c,18,43),(0x1fb828f920f7b04b33c1aac,20,58),(0x6989d0b61bafe0716a863d8,22,36),(0x16e6ffe800fa83066c664320,22,54),(0x302a876b6ba15e7cdf157c4,22,56),(0x3a09f213945721a207a8048,22,58),(0x42a6dfaf08007c1f2178af4,24,57),(0x1e76c1d0a9e32f4197539a0,25,47),(0x1140637a73a04a716ed9da74,25,51),(0x34785ac0ce107f384c9a96d8,25,63),(0x527060c7e4177a225ff629c,26,62),(0x46850a6d30c7f0a443b3678,28,54),(0xf5bc6c0653532654292c654,28,56),(0x954901983f807b92441d4a4,29,45),(0x19d159307f4d6291d80beec,30,56),(0xdf67e8f1142cb70d54e1278,30,62),(0x198f0a221d8db70e07efea74,31,62),(0x45fac58c7b278dcd987831a0,32,36),(0x9f84657ed94420f19daf10,32,43),(0x66e82e49222ff0ac391fd58,32,54),(0x20ce0419fad7dc1c0c321ac,32,58),(0x7728bc60901edfe9d435f18,33,33),(0x29869c68a1f327088ae9a58,33,48),(0x13664e327925214784bfe520,33,52),(0xa0abf28767493f60764778,36,40),(0x2cfa1eb3adae3265b41a80c,36,43),(0x653f1faaffcba50bd8f9a4e,38,63),(0x3f6bfbf4860289f079293ea,41,63),(0x30526c1733c100a1ef6129c,42,55),(0x246087d5b8100941f763566,42,63),(0x968afefd77458997ee20b,43,43),(0x11ac6dbf9553040de20957a,43,54),(0x1db0b7d713a84dc1e7b17c8,43,58),(0x3d2a8f69dfb20675f866230,43,62),(0x2eb231590f25e77dabf916e,43,63),(0x1e3f8edd6f2bfd82c9b1462c,44,44),(0x8070a72d4f4a51e90819422,45,45),(0x5ff910809cd06915ee89bb0,47,56),(0x306d31c22bf2dd3c94e042ec,49,49),(0x128589fb917f4b98066de116,50,54),(0x26d0dd49306ed70a331a0028,50,58),(0x214b7d0ffae02b695add7de0,51,53),(0x5444da093191db4cc3605cb3,55,55),(0xfefab860f5658f9200ad30,58,58),(0x2d34dea87bb2de492df38f4c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5658

namespace W113Vega13.C08.N5659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,91416,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013d0131012c06]⟩,⟨2,74059,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013e020c020b06]⟩,⟨2,96438,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,6429,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,31618,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,63089,0x101201010001,[.raw 2 0x377ddfd 26 0x12d027d3e7d30052b042102190217021536146810020f028915]⟩,⟨2,15367,0x101201010011,[.raw 2 0x377ddf5 31 0x12d020104693e5f3c01c83a05345f32042b0217021604147810040f02b617]⟩,⟨2,0x2c55a,0x1110010001211,[.raw 2 0x15f7f75 27 0x13102233e323d05381937052f142d0a2c1423061e040e0a013c17]⟩,⟨2,0x215e6,0x1120100111100,[.raw 2 0x17df55f 33 0xa3d7d3c053a73330531052b02213620021604126610060d01dc0c01ff1b013702]⟩,⟨2,46134,0x1101110002,[.raw 2 0x3f5d5ff 27 0x283e143d193b3c37142d052c012b1e2202160a1310125517013102]⟩,⟨2,5546,0x121001010001,[.raw 2 0x377ddfd 26 0x133027d3e7d30052b042102190217021536146810020f028915]⟩,⟨2,30601,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x2469a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,5706,0x1101021011001,[.raw 2 0x177dd7d 12 0x1360131012d06013b020104]⟩,⟨2,17111,0x110011001211,[.raw 2 0x35f5f75 12 0x13e01370131020b08013d02]⟩,⟨2,49069,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5659.length) := [(6297,0,0),(12510,0,1),(12664,0,2),(12895,0,3),(12269,0,4),(12522,0,5),(13163,0,6),(12684,0,7),(11893,0,8),(12783,0,9),(12521,0,10),(12326,0,11),(13498,0,12),(6348,1,1),(12675,1,2),(12487,1,3),(12364,1,4),(12721,1,5),(12688,1,6),(12732,1,7),(12683,1,8),(12708,1,9),(12707,1,10),(12674,1,11),(12741,1,12),(9501,1,15),(0xac797,1,17),(0x216c5,1,19),(0x4a8d9,1,27),(28892,1,41),(16707,1,42),(0x10df37,1,46),(0x375b3,1,56),(0x974a0,1,61),(7028,2,2),(13145,2,3),(12947,2,4),(12340,2,5),(13533,2,6),(11388,2,7),(13299,2,8),(12243,2,9),(11511,2,10),(13396,2,11),(13026,2,12),(6457,3,3),(13626,3,4),(12381,3,5),(12472,3,6),(11767,3,7),(13376,3,8),(12078,3,9),(12010,3,10),(13101,3,11),(11967,3,12),(0x63694,3,25),(0x198fb0,3,45),(0xd2d65,3,49),(0x1248c0,3,53),(47971,3,54),(0x29621,3,55),(0xb3735,3,56),(0x1b37f8,3,58),(6941,4,4),(12409,4,5),(12216,4,6),(11805,4,7),(13412,4,8),(11928,4,9),(12156,4,10),(13029,4,11),(11691,4,12),(6364,5,5),(12399,5,6),(12906,5,7),(12652,5,8),(12758,5,9),(12919,5,10),(12570,5,11),(12418,5,12),(6941,6,6),(12039,6,7),(12200,6,8),(12772,6,9),(11860,6,10),(12731,6,11),(13911,6,12),(6962,7,7),(11825,7,8),(13231,7,9),(13699,7,10),(11856,7,11),(12644,7,12),(7095,8,8),(11973,8,9),(12244,8,10),(13551,8,11),(11439,8,12),(6538,9,9),(12964,9,10),(12213,9,11),(13183,9,12),(6811,10,10),(12119,10,11),(12175,10,12),(6657,11,11),(12196,11,12),(0x40428c,11,35),(7196,12,12),(0x34c92,12,43),(0x15e9b3,12,45),(25917,16,16),(25911,16,43),(56885,16,47),(8456,16,55),(0xec567,16,62),(776,17,43),(36231,17,45),(2535,18,43),(8480,19,43),(22665,24,62),(5286,25,43),(12835,25,51),(99121,25,60),(16119,26,43),(0x234f7,29,62),(635,30,43),(6644,31,43),(0x70208,34,36),(0x56ddc,34,55),(41425,34,62),(18265,35,36),(15410,35,43),(0x224752,35,45),(40129,35,49),(0x8ce94,35,53),(0x7d897,35,54),(38064,35,55),(0x91562,36,46),(787,42,43),(42482,43,53),(11278,43,62),(0xc8659,44,49),(0x4bd4f,44,55),(0x16ad80,44,62),(0x19d5d2,45,45),(0xf97e0,45,46),(0x7dc54,45,49),(0x166506,45,51),(43137,45,54),(0x97b6c,46,49),(52355,47,47),(0x263db,47,57),(0x8b5bc,49,49),(0x10df0b,49,51),(0x1aff8f,51,62),(0x17f487,54,60),(0x1b6a9,54,62),(0x125447,55,55),(0xdacfa,55,56),(0x1a1e8,56,62),(0x39abf,57,61),(0x95f61,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1577,![19,0,24,-3,-9,-8,36,-16,-18,4,-23,-1,40]),(2375,![2,0,-2,-1,-2,2,1,-1,1,-4,1,1,0]),(343,![15,0,-34,-28,-24,4,-4,35,-40,20,24,-29,18])]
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
theorem conclusion : AffineWireTree.Solves t5659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5659

namespace W113Vega13.C08.N5660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x121bd2e,0x12011000011,[.raw 2 0x3df5ff5 12 0x13702013a01390133020c08]⟩,⟨2,0x782a79f,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013a01360134020c08]⟩,⟨2,0x270eda8,0x11021000011,[.raw 2 0x3d7dff5 29 0x13702053a0f390a380a3605310a2d012b0a24021904110c100a0b1e19]⟩,⟨2,0x165b60b,0x1120100111100,[.raw 2 0x17df55f 12 0x13a01330132040c08013702]⟩,⟨2,0x569fb81,0x100102111100,[.raw 2 0x37df55f 10 0x13a0136013406013002]⟩,⟨2,0x55b5b7b,0x1100120111100,[.raw 2 0x17df55f 29 0x53a0f390a380a3605310a2d012b0a24021904110c100a0b1e19013702]⟩,⟨2,0x8ec3f97,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x647d4,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x2302f9d,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0xc2894d7,0x110101020001,[.raw 2 0x35ddffd 14 0x133022404013a0136012f020c08]⟩,⟨2,0x7991231,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2635c1c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2e3eb70,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1d3851,0x110101000201,[.raw 2 0x35ddffd 12 0x13402013a0136012f020c08]⟩,⟨2,0x118c96,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5660.length) := [(0x66e96,0,0),(0xcdcbe,0,1),(0xcdbe8,0,2),(0xce0e0,0,3),(0xce1ac,0,4),(0xcde7a,0,5),(0xcddae,0,6),(0xce22e,0,7),(0xce152,0,8),(0xcdc16,0,9),(0xce494,0,10),(0xce0ca,0,11),(0xcdcc8,0,12),(0x66e34,1,1),(0xcdd40,1,2),(0xce073,1,3),(0xce01c,1,4),(0xce02c,1,5),(0xcdcb8,1,6),(0xce300,1,7),(0xce131,1,8),(0xcdb7b,1,9),(0xce548,1,10),(0xcde2c,1,11),(0xcdc6a,1,12),(0x66c29,2,2),(0xce283,2,3),(0xce316,2,4),(0xcdcfc,2,5),(0xcd96a,2,6),(0xce81e,2,7),(0xce0c4,2,8),(0xcddb6,2,9),(0xce302,2,10),(0xce1f6,2,11),(0xcdd4e,2,12),(0x66e7f,3,3),(0xcde20,3,4),(0xce0b0,3,5),(0xce10b,3,6),(0xcddef,3,7),(0xcdf9a,3,8),(0xcdfab,3,9),(0xcdf9f,3,10),(0x4209a039,3,11),(0xce069,3,12),(0x352a80ad,3,16),(0x88001cb9,3,34),(0x8f2bf0ae,3,35),(0xf2887a41,3,36),(0x42cddb,3,40),(0x5e606e,3,41),(0x21dfe9e,3,43),(0x364e80a1,3,51),(0x28f2b29a,3,52),(0x169525e3,3,53),(0x66f20,4,4),(0xce1ec,4,5),(0xce3b4,4,6),(0xcdb12,4,7),(0xcdf9a,4,8),(0xcdf94,4,9),(0xcdf82,4,10),(0xcdf3e,4,11),(0xce008,4,12),(0x66e1e,5,5),(0xcdc86,5,6),(0xce3a8,5,7),(0xce078,5,8),(0xce04a,5,9),(0xce002,5,10),(0xce228,5,11),(0xce014,5,12),(0x67017,6,6),(0xce1c2,6,7),(0xce03a,6,8),(0xcdce0,6,9),(0xce40c,6,10),(0xce5b0,6,11),(0xcdcd2,6,12),(0x66df8,7,7),(0xcdf90,7,8),(0xce286,7,9),(0xcdc3c,7,10),(0xcd9e2,7,11),(0xce324,7,12),(0x2a29300,7,58),(0x66f7e,8,8),(0xce1aa,8,9),(0xcdd4b,8,10),(0xcdf5e,8,11),(0xce12d,8,12),(0x66cf2,9,9),(0xce781,9,10),(0xcddea,9,11),(0xcdb7f,9,12),(0x66b44,10,10),(0xce2b0,10,11),(0xce55a,10,12),(0x66e9c,11,11),(0xcde2a,11,12),(0x95db940,11,43),(0x66e30,12,12),(0x277c2ee0,12,25),(0x35965537,12,36),(0x6794cb3,12,43),(0x39b5efd8,12,49),(0xa5dd1b4d,12,52),(0x62895383,12,54),(0x36b96db,13,49),(0x6cd421e,13,55),(0x45f283f,13,58),(0x157cc5,14,43),(0xf376de,14,55),(0x4781379,15,58),(0x30f04380,16,36),(0x4fadcd,16,43),(0x63d8271,16,56),(0x2703ff8,16,58),(0xb7108,17,43),(0x65105b7,17,49),(0xe7f8b18,17,58),(0x708ee1,18,43),(0x5bc00fc,18,54),(0x91fcf03,19,54),(0x88b2315,19,58),(0x23dc5a7f,20,36),(0x1594d1,23,58),(0x6e059ce,24,49),(0x118e30c0,24,58),(0x827b6f6,25,58),(0x1c4171,26,49),(0x28006daf,29,36),(0x6d9786f,31,58),(0x4a33cdb,33,49),(0x204c69c4,34,56),(0x61ccef0,35,43),(0x16e95640,35,47),(0x2947d41c,35,55),(0x2505e9f8,35,57),(0x19f74b401,36,51),(0x7a2e2389,36,58),(0x3a7f23,43,46),(0x2244542,43,51),(0x629a36,43,52),(0x1c9efb33,44,58),(0x108687f0,45,45),(0x8962061,45,51),(0x50dc4df6,45,54),(0x1779ff4c,46,49),(0xd891420,47,49),(0x830427c,47,55),(0x520f76d,48,49),(0x1c3344d8,49,56),(0x374830d,51,52),(0x3c6d294b,51,55),(0x12809309,54,57),(0x1f6aae6c,55,55),(0x20339f0c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x56718,![11,13,40,0,-11,3,27,-40,1,10,-5,-31,13]),(0xe917a,![12,27,-1,0,9,-22,-1,5,-6,35,-40,30,27]),(0xe9737,![5,-10,-17,3,18,-10,40,-30,-6,-7,12,33,-10]),(0x1d713,![27,21,40,-15,-24,29,27,-32,-12,24,-38,-11,21]),(0x17a759ad,![0,1,0,0,0,1,-2,2,1,-2,0,-4,1]),(0x13c202,![5,-15,-4,3,2,-15,19,-21,-6,16,1,40,-15]),(0x1e8fa0,![8,4,-26,40,22,4,4,8,-11,23,-27,-12,4])]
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
theorem conclusion : AffineWireTree.Solves t5660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5660

namespace W113Vega13.C08.N5662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb2265da,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370130012e06013202]⟩,⟨2,0x8270092,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370130012f06012c02]⟩,⟨2,0x1e4dcde,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x7316e4d,0x110101020001,[.raw 2 0x35ddffd 14 0x13302240401370136012f020108]⟩,⟨2,0x2cf2c5,0x110101020011,[.raw 2 0x35ddff5 12 0x12e02240401370136012f06]⟩,⟨2,0x3bf17d2,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201370130012d022308]⟩,⟨2,0xc06d53,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370130012e06]⟩,⟨2,0x1fc9776,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1300201370133012706]⟩,⟨2,0x694a803,0x120100111100,[.raw 2 0x37df55f 10 0x1370133012706013002]⟩,⟨2,0x181d6a9,0x11011020011,[.raw 2 0x3d75ff5 31 0x4b361e351e304b2f012b0527282402210a20161d0219021864016e1b013702]⟩,⟨2,0x7d1983a,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370130012d022308012702]⟩,⟨2,0x3e3ab4,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201370130012f06]⟩,⟨2,0x1176075,0x1100101111200,[.raw 2 0x17dd57f 8 0x137020604012f02]⟩,⟨2,0x1692f34,0x110101000211,[.raw 2 0x35ddff5 12 0x13402010401370136012f06]⟩,⟨2,0x7899a6,0x1001012111000,[.raw 2 0x1f7757f 8 0x136020134020104]⟩,⟨2,0x4d68661,0x1001010111200,[.raw 2 0x1f7757f 12 0x1370136012f060134020104]⟩,⟨2,0x9c07bf,0x1001010111012,[.raw 2 0x1f77577 14 0x1380136012f022402220a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5662.length) := [(0x550c1,0,0),(0xaa731,0,1),(0xaa697,0,2),(0xaa16a,0,3),(0xaa089,0,4),(0xaa2f7,0,5),(0xaa30e,0,6),(0xaa2c1,0,7),(0xaa238,0,8),(0xaa2c6,0,9),(0xaa1a2,0,10),(0xaa31a,0,11),(0xaa239,0,12),(0x55277,1,1),(0xaa24d,1,2),(0xa9f82,1,3),(0xaa2fe,1,4),(0xaa646,1,5),(0xaa4e7,1,6),(0xaa132,1,7),(0xaa29d,1,8),(0xaa422,1,9),(0xa9fda,1,10),(0xaa2fe,1,11),(0xaa0da,1,12),(0x4915a9c1,1,48),(0x18fd2291,1,55),(0x55058,2,2),(0xaa281,2,3),(0xaa590,2,4),(0xaa3a6,2,5),(0xaa2f5,2,6),(0xaa047,2,7),(0xaa2fb,2,8),(0xaa31d,2,9),(0xaa35d,2,10),(0xaa066,2,11),(0xaa219,2,12),(0x7d5b7f7,2,35),(0x552aa,3,3),(0xaa4d1,3,4),(0xaa048,3,5),(0xaa19c,3,6),(0xaa5f8,3,7),(0xaa2ed,3,8),(0xaa1da,3,9),(0xaa45a,3,10),(0xaa4c1,3,11),(0xaa4a4,3,12),(0x2b2b4d9,3,43),(0x5522f,4,4),(0xa9e76,4,5),(0xaa01b,4,6),(0xaa3e8,4,7),(0xaa20b,4,8),(0xaa0cb,4,9),(0xaa49f,4,10),(0xaa219,4,11),(0xaa3de,4,12),(0x553b3,5,5),(0xaa643,5,6),(0xaa2e8,5,7),(0xaa393,5,8),(0xaa540,5,9),(0xaa0a2,5,10),(0xaa4c2,5,11),(0xaa1d8,5,12),(0x5529a,6,6),(0xaa2e3,6,7),(0xaa36e,6,8),(0xaa49e,6,9),(0xaa1c6,6,10),(0xaa3ee,6,11),(0xaa24f,6,12),(0x5500e,7,7),(0xaa43d,7,8),(0xaa368,7,9),(0xaa704,7,10),(0xa9fca,7,11),(0xaa390,7,12),(0x551a2,8,8),(0xaa38e,8,9),(0xaa2bd,8,10),(0xaa428,8,11),(0xaa3d5,8,12),(0x5522b,9,9),(0xaa1b8,9,10),(0xaa43e,9,11),(0xaa2ee,9,12),(0x55171,10,10),(0xaa64f,10,11),(0xaa46c,10,12),(0x54fc0,11,11),(0xaa2f6,11,12),(0x6af6bc3,11,55),(0x5523e,12,12),(0x8cb0cdf,12,43),(0x53171960,12,47),(0x457a6ab,13,56),(0x1853be4,14,47),(0x13a15bcd,14,56),(0x52725e5,16,36),(0x1a6c8f4,16,43),(0x183dda4,17,25),(0x4fa6c9f,17,56),(0x5079a,18,43),(0x34ec0ac,18,54),(0xcf722f3,18,56),(0xa8d150b,19,56),(0x31952ff,20,25),(0x6a293fc,21,56),(0x3950f83,22,54),(0x713de89,23,56),(0x79a4033,24,54),(0x35d0fc0,24,56),(0x101185fc,25,44),(0x193dae75,25,45),(0xaf508d2,25,47),(0x50eeabb,25,51),(0x12a1c066,25,55),(0xb3c5829,25,56),(0x416a1c9,26,56),(0x38fb875,30,52),(0x170fe9d2,32,45),(0x25d66fe,32,49),(0x2f459f80,34,36),(0x285333d,34,43),(0x4096aa3c,34,54),(0x2081293b6,35,36),(0xbe805c5c,35,47),(0xb3e2f386,35,52),(0x184ed4,35,53),(0x88913eba,35,54),(0x626348c,35,55),(0x8e94c260,36,50),(0x3fe3890c,36,51),(0x2d722,40,43),(0x2ed235b,43,45),(0x13a2bae,43,48),(0x5801e3,43,49),(0x3a51942,43,51),(0xc88444,43,54),(0xbc04a8,43,56),(0x163050c2,45,45),(0x1030c926,45,53),(0x418e3855,45,54),(0x5147031,45,55),(0xbe907e7,47,47),(0x42225c6c,47,48),(0x242ca32f,47,52),(0x26f3d113,48,48),(0x2e1e818c,48,54),(0xfcbcd1b,49,53),(0x2100f9b,51,52),(0x25f38b6,52,52),(0x1adc6786,52,53),(0x4b3735,53,53),(0xcdd6b94,53,55),(0x240caa78,53,56),(0x32a17a5d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x77762,![6,3,-20,14,0,8,3,-39,9,7,29,-40,-4]),(0x2eb424,![5,-1,15,-20,1,-8,-17,-8,18,12,-16,-19,40]),(54816,![9,39,8,-30,-36,40,26,-14,2,19,-23,2,-16]),(0x18e2952,![0,4,2,3,-3,-2,-1,2,-1,0,2,-1,1]),(0x1671ee79,![1,0,0,-1,-2,-4,2,-1,4,-1,2,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t5662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5662

namespace W113Vega13.C08.N5665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,76803,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,9129,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1300201370133012706]⟩,⟨2,0x1ddd6,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,20413,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,80761,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,19451,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,62161,0x1010010001112,[.raw 2 0x1df7f57 11 0x13a02192c012b012a1907]⟩,⟨2,0x1d26e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,92767,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,57934,0x1001010111002,[.raw 2 0x1f7757f 14 0x13a0136012d0222080134020104]⟩,⟨2,0x1968a,0x110101020001,[.raw 2 0x35ddffd 14 0x13302240401370136012f020108]⟩,⟨2,19736,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,14804,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,1358,0x1001010111012,[.raw 2 0x1f77577 14 0x13a0136012d022202010a013402]⟩,⟨2,41791,0x1001010121100,[.raw 2 0x1f7775f 12 0x1370136012f06012e022404]⟩,⟨2,0x1ab46,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,47706,0x110020001111,[.raw 2 0x35fff55 14 0x1390201380136012d020c02010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5665.length) := [(5469,0,0),(10705,0,1),(10468,0,2),(9931,0,3),(10004,0,4),(10507,0,5),(11105,0,6),(10835,0,7),(10681,0,8),(11423,0,9),(11072,0,10),(9699,0,11),(10915,0,12),(5363,1,1),(10683,1,2),(10671,1,3),(10654,1,4),(10667,1,5),(10670,1,6),(10708,1,7),(10645,1,8),(10660,1,9),(10701,1,10),(10656,1,11),(10678,1,12),(0xb2cbb,1,14),(0x2cef0,1,17),(0x5adb0,1,21),(33512,1,25),(0x10c3a3,1,46),(0x56fe0,1,51),(5409,2,2),(11118,2,3),(10952,2,4),(10811,2,5),(10437,2,6),(10577,2,7),(10805,2,8),(10309,2,9),(10502,2,10),(11129,2,11),(10557,2,12),(5727,3,3),(10661,3,4),(10918,3,5),(10368,3,6),(10384,3,7),(11477,3,8),(10382,3,9),(10614,3,10),(10993,3,11),(10574,3,12),(0x2b5a9,3,25),(0x744ec,3,53),(0x209b62,3,54),(0x1cc092,3,55),(4863,4,4),(10747,4,5),(10899,4,6),(10489,4,7),(11783,4,8),(11437,4,9),(11086,4,10),(9627,4,11),(10941,4,12),(5363,5,5),(10588,5,6),(10608,5,7),(10829,5,8),(10499,5,9),(10583,5,10),(10874,5,11),(10610,5,12),(5388,6,6),(10824,6,7),(10127,6,8),(10685,6,9),(10613,6,10),(10784,6,11),(10650,6,12),(0x483f5,6,47),(0xf302f,6,48),(5390,7,7),(10570,7,8),(10894,7,9),(10803,7,10),(10338,7,11),(10716,7,12),(5101,8,8),(9560,8,9),(10121,8,10),(12176,8,11),(10340,8,12),(5145,9,9),(10337,9,10),(11384,9,11),(10578,9,12),(0xbe148,9,54),(5261,10,10),(11165,10,11),(10549,10,12),(4756,11,11),(10878,11,12),(0x179388,11,58),(5333,12,12),(86495,12,43),(0x28d02a,12,45),(0x3d77d,13,58),(7381,16,43),(22967,16,52),(0x1e862,16,58),(0x4e4ac,17,54),(0x2044c,18,54),(58569,19,54),(17470,20,25),(0x24b79,24,58),(0x40fd0,25,34),(0x1b6ad,25,47),(0x861e1,25,55),(21626,25,58),(67418,30,56),(0x1940f,32,57),(0x414ff,34,36),(40602,34,43),(0x334608,35,36),(0x839d1,35,45),(0x100294,35,47),(0x5b490,35,48),(0x2c7929,35,54),(0x7fbac,35,56),(0x9c938,35,57),(0x6fc4f,35,58),(0x2ca30,36,44),(0x102bb1,36,47),(0x2c124,36,57),(1571,43,44),(17080,43,45),(0x196fb,43,48),(0x16b5d4,44,53),(0xbb988,44,56),(0x1c75d7,45,46),(87039,45,51),(0xc4d83,45,54),(0x1c7a69,45,55),(40698,46,46),(0x19725,46,48),(0x8881b,47,48),(0xee681,47,54),(0x384d4,48,51),(0xba8a1,48,54),(0x9c86d,49,58),(0xec8f1,51,52),(0xadab6,51,57),(0x3daa3,52,57),(0x19437,53,57),(60141,54,58),(0x83bb7,55,55),(91701,55,58),(0x3211c,56,56),(0x84bea,56,57),(0x358af,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94645,![0,0,4,-1,-2,0,-1,1,-1,3,-4,3,2]),(40875,![2,0,-2,0,0,2,-4,0,1,1,-2,-1,1]),(1341,![19,0,-7,4,34,-2,-9,5,-34,-27,-16,40,-8]),(2091,![34,0,-20,-40,-5,-12,17,13,-32,19,5,-21,5])]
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
theorem conclusion : AffineWireTree.Solves t5665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5665

namespace W113Vega13.C08.N5666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,56699,0x211011000011,[.raw 2 0x3d75ff5 10 0x13a0139013006013702]⟩,⟨2,0x1fb2f,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,60775,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x3b02c,0x210010001111,[.raw 2 0x3df7f55 8 0x13902013a020c04]⟩,⟨2,10614,0x1012010001111,[.raw 2 0x1df7f55 10 0x12f020c020306013a02]⟩,⟨2,53509,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,13549,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,23200,0x120100111100,[.raw 2 0x37df55f 10 0x1370133012706013002]⟩,⟨2,61827,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,14134,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,69033,0x110101020001,[.raw 2 0x35ddffd 14 0x13302240401370136012f020108]⟩,⟨2,31299,0x110101020011,[.raw 2 0x35ddff5 12 0x12e02240401370136012f06]⟩,⟨2,16180,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,55378,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,3438,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,79428,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,15573,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,59485,0x1001010121100,[.raw 2 0x1f7775f 12 0x1370136012f06012e022404]⟩,⟨2,4332,0x1001010111200,[.raw 2 0x1f7757f 12 0x1370136012f060134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5666.length) := [(1207,0,0),(2256,0,1),(1530,0,2),(1213,0,3),(2810,0,4),(2742,0,5),(2869,0,6),(1542,0,7),(2856,0,8),(2490,0,9),(1735,0,10),(1538,0,11),(1893,0,12),(1105,1,1),(2197,1,2),(2205,1,3),(2248,1,4),(2210,1,5),(2201,1,6),(2227,1,7),(2210,1,8),(2243,1,9),(2190,1,10),(2195,1,11),(2251,1,12),(0x3eea2,1,14),(20891,1,15),(0x9a5c4,1,16),(0x93426,1,19),(0x3e60d,1,27),(6304,1,30),(11823,1,41),(6345,1,42),(50407,1,47),(1387,2,2),(3210,2,3),(1482,2,4),(1774,2,5),(2507,2,6),(2122,2,7),(1985,2,8),(3365,2,9),(2285,2,10),(3176,2,11),(2509,2,12),(1392,3,3),(874,3,4),(2456,3,5),(2412,3,6),(2628,3,7),(1882,3,8),(2744,3,9),(2732,3,10),(2575,3,11),(1919,3,12),(0xf06c4,3,13),(59445,3,24),(0x3df60b,3,36),(0x1e275f,3,53),(0x3d05e8,3,54),(0x18c5fc,3,55),(0x25ad39,3,56),(1465,4,4),(3039,4,5),(2191,4,6),(2054,4,7),(2919,4,8),(1592,4,9),(1841,4,10),(760,4,11),(1595,4,12),(799,5,5),(2041,5,6),(2013,5,7),(2089,5,8),(1883,5,9),(2090,5,10),(2739,5,11),(2834,5,12),(315,6,6),(3575,6,7),(1665,6,8),(445,6,9),(2818,6,10),(1851,6,11),(2220,6,12),(0x47220,6,35),(574,7,7),(2500,7,8),(3855,7,9),(1917,7,10),(3058,7,11),(2347,7,12),(1002,8,8),(1150,8,9),(2197,8,10),(2027,8,11),(2533,8,12),(426,9,9),(2814,9,10),(2328,9,11),(2644,9,12),(1254,10,10),(2803,10,11),(2080,10,12),(894,11,11),(1473,11,12),(43727,11,43),(883,12,12),(0x1cccf,12,43),(5360,13,43),(15134,16,43),(0x40052,16,52),(0x2b47e,17,48),(32309,18,54),(0x76763,20,36),(0x208a9,22,54),(0x24c71,24,35),(0xa1231,25,35),(63446,25,47),(0x2b204,25,54),(44786,25,55),(10917,29,43),(0x1af21,29,48),(0x65fec,32,48),(0x1a9f5,32,57),(78363,33,57),(0x4d283,33,58),(0x1f3473,35,36),(0x22c106,35,45),(0x13a5f0,35,47),(0x997b7,35,54),(0x336c3,35,56),(0x21013,36,46),(0x14d3be,36,47),(0x1b2a09,36,51),(0x490da,39,56),(35170,43,45),(67007,43,48),(53510,43,58),(0x734b7,45,51),(41426,45,55),(0x420cd,46,52),(0x236df,46,57),(0x1aff7a,47,48),(0x12bba6,47,54),(0xdd362,47,57),(0x15b116,48,48),(0x40848,48,51),(60223,48,54),(0x23d3e,48,58),(0x3463a,52,54),(0x3981b,52,58),(0x7b7a5,53,57),(0x8a6a8,54,57),(0x7ffe6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25383,![1,0,-4,0,-1,4,1,-2,2,-3,3,-3,-3]),(742,![30,0,-16,8,18,-15,-40,17,4,-22,-6,-13,7]),(0x21464,![2,0,-2,0,2,0,2,-4,-1,-1,0,2,4]),(822,![9,0,20,-2,-3,-3,-32,7,0,31,-40,-11,25]),(107,![17,0,-4,15,29,-33,-8,-1,-23,-21,3,40,34]),(2390,![6,0,18,-6,-11,8,-33,34,-15,-40,14,-16,-4]),(396,![30,0,-33,-30,40,6,-6,-11,18,-22,-18,-29,0])]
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
theorem conclusion : AffineWireTree.Solves t5666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5666

namespace W113Vega13.C08.N5668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19a34,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,39909,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,96508,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x3a79b,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,6575,0x1101021011011,[.raw 2 0x177dd75 12 0x1360131012d020108013802]⟩,⟨2,0x3078e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013902]⟩,⟨2,8808,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013902]⟩,⟨2,12856,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,16854,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13a0130012d02230801380131012c06]⟩,⟨2,0x294d7,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,22162,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013102]⟩,⟨2,41709,0x110101020001,[.raw 2 0x35ddffd 14 0x13302240401370136012f020108]⟩,⟨2,23022,0x1001010121100,[.raw 2 0x1f7775f 12 0x1370136012f06012e022404]⟩,⟨2,19353,0x1001010111200,[.raw 2 0x1f7757f 12 0x1370136012f060134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5668.length) := [(712,0,0),(1745,0,1),(1402,0,2),(1769,0,3),(2007,0,4),(1804,0,5),(1181,0,6),(1887,0,7),(1837,0,8),(1373,0,9),(2158,0,10),(2013,0,11),(1353,0,12),(867,1,1),(2097,1,2),(1687,1,3),(1714,1,4),(1555,1,5),(1970,1,6),(1612,1,7),(1522,1,8),(1954,1,9),(1357,1,10),(1764,1,11),(1966,1,12),(0x2dec2,1,14),(0x1ca3d7,1,51),(0xe6809,1,52),(0x1599a8,1,58),(1463,2,2),(1701,2,3),(1991,2,4),(1001,2,5),(2563,2,6),(1999,2,7),(940,2,8),(2051,2,9),(780,2,10),(2479,2,11),(2129,2,12),(846,3,3),(1779,3,4),(1690,3,5),(1726,3,6),(1702,3,7),(1723,3,8),(1679,3,9),(1698,3,10),(1697,3,11),(1682,3,12),(0xc9232,3,13),(0x1c15f1,3,16),(0x469c9,3,24),(15228,3,38),(0x40e87,3,47),(0x57546b,3,51),(0x59bd77,3,54),(0x158059,3,55),(0x1e1501,3,56),(0xa54be,3,57),(591,4,4),(1813,4,5),(2184,4,6),(1412,4,7),(1742,4,8),(2060,4,9),(1287,4,10),(1242,4,11),(2240,4,12),(977,5,5),(1309,5,6),(1775,5,7),(2010,5,8),(1363,5,9),(2273,5,10),(1498,5,11),(1309,5,12),(693,6,6),(1780,6,7),(1258,6,8),(1996,6,9),(1501,6,10),(2734,6,11),(1812,6,12),(685,7,7),(1778,7,8),(2112,7,9),(1451,7,10),(1458,7,11),(2052,7,12),(1030,8,8),(1328,8,9),(2272,8,10),(1455,8,11),(1300,8,12),(835,9,9),(1527,9,10),(2258,9,11),(1676,9,12),(1081,10,10),(811,10,11),(1557,10,12),(714,11,11),(2416,11,12),(794,12,12),(0x2eacc,12,47),(0x1140f8,12,58),(28541,16,43),(0x4308f,16,47),(18074,16,58),(0x33b7e,20,47),(0x6f63d,25,35),(0x39cd1,25,54),(0x4e120,31,44),(12140,31,51),(69326,34,43),(0x6ca2d,34,52),(0x386d2d,34,58),(0x50971d,35,45),(0x11a94c,35,47),(0x1059b1,35,48),(0x124fc4,35,49),(0x8bf54,35,53),(0x22e8f2,35,54),(0x5ff03,35,56),(0x4063d,36,51),(25310,43,44),(21303,43,45),(0x1c37d,43,48),(22296,43,51),(6562,43,54),(33056,43,56),(0x1dc36,44,52),(0xd2bf8,44,56),(0xc00d0,44,58),(0x3d7832,45,45),(0x70217,45,46),(0x139c51,45,48),(0x227039,45,49),(0x1c044e,45,51),(0x25694f,45,54),(0x477a84,45,58),(0xf83e8,46,49),(0x1eb041,47,48),(0x19817,47,50),(91911,47,52),(0xcf711,47,54),(0xfb3b5,47,57),(0xac82e,48,48),(0x577c2,48,51),(0x25440,48,52),(0x1b5076,48,54),(0x82b86,48,57),(0x22e9d4,48,58),(0xe0a4c,49,49),(0xf887f,49,51),(0xe76e0,49,58),(0x384f5,50,56),(0x79de1,51,53),(93834,52,54),(0x9a906,54,57),(0x1c5f4c,54,58),(0x283b5,57,57),(0xf84cb,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(372,![10,-12,-40,0,-6,20,-22,-4,22,-15,28,-23,-16]),(463,![26,-8,4,0,-34,10,27,-20,8,18,-19,-40,25]),(13,![3,5,-18,0,1,-6,40,27,-7,-23,-3,-8,-11]),(94550,![2,-3,-1,0,3,-1,-2,1,-1,-2,-2,0,4])]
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
theorem conclusion : AffineWireTree.Solves t5668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5668

namespace W113Vega13.C08.N5669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,76175,0x211011000011,[.raw 2 0x3d75ff5 8 0x13a020104013702]⟩,⟨2,0x1f436,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,12081,0x211011000001,[.raw 2 0x3d75ffd 8 0x13a020137020104]⟩,⟨2,89111,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,10481,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,28503,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,5148,0x1110010001112,[.raw 2 0x15f7f57 16 0x131020139012f012d0224022302030c]⟩,⟨2,67259,0x110101020011,[.raw 2 0x35ddff5 12 0x12e02240401370136012f06]⟩,⟨2,64065,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x19611,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013902]⟩,⟨2,70588,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013902]⟩,⟨2,0x1ff68,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,6158,0x1101110002,[.raw 2 0x3f5d5ff 16 0x139012f012d0224022302030c013102]⟩,⟨2,74863,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13902013102]⟩,⟨2,43313,0x1001010111200,[.raw 2 0x1f7757f 12 0x1370136012f060134020104]⟩,⟨2,5239,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,38254,0x1001010121100,[.raw 2 0x1f7775f 12 0x1370136012f06012e022404]⟩,⟨2,3811,0x1200100111110,[.raw 2 0x1fdf557 8 0x137020104013a02]⟩,⟨2,42023,0x1001010121110,[.raw 2 0x1f77757 14 0x1370136012f0201080133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5669.length) := [(667,0,0),(1817,0,1),(1421,0,2),(1411,0,3),(1780,0,4),(1440,0,5),(2072,0,6),(2711,0,7),(1989,0,8),(1818,0,9),(1458,0,10),(1518,0,11),(2638,0,12),(881,1,1),(1809,1,2),(0x44e8af,1,3),(1869,1,4),(1776,1,5),(1724,1,6),(1777,1,7),(1775,1,8),(1735,1,9),(1732,1,10),(1716,1,11),(1704,1,12),(0x23d51,1,26),(0xb7a8f,1,29),(0x28458,1,31),(0x36a5a,1,46),(0x2765ba,1,49),(0xb6fe8,1,51),(0xdb9bb,1,58),(995,2,2),(1812,2,3),(1571,2,4),(1643,2,5),(1641,2,6),(2004,2,7),(1816,2,8),(893,2,9),(2543,2,10),(2929,2,11),(981,2,12),(889,3,3),(1448,3,4),(1677,3,5),(2028,3,6),(1801,3,7),(2260,3,8),(1972,3,9),(1880,3,10),(0x496c4a,3,11),(1740,3,12),(0x54842,3,16),(65503,3,24),(0x4ddff,3,25),(0x1b7d03,3,34),(9895,3,45),(0x33c035,3,53),(0x504eb3,3,54),(0x256444,3,55),(0x1705b3,3,56),(0x221fae,3,57),(956,4,4),(1375,4,5),(1674,4,6),(2483,4,7),(1820,4,8),(1648,4,9),(1408,4,10),(1660,4,11),(2684,4,12),(723,5,5),(2526,5,6),(768,5,7),(2900,5,8),(1579,5,9),(2667,5,10),(2059,5,11),(1045,5,12),(680,6,6),(1991,6,7),(1161,6,8),(2408,6,9),(1272,6,10),(1146,6,11),(1118,6,12),(73,7,7),(1801,7,8),(2091,7,9),(1761,7,10),(2385,7,11),(2437,7,12),(701,8,8),(1026,8,9),(1974,8,10),(542,8,11),(2054,8,12),(878,9,9),(2346,9,10),(3264,9,11),(560,9,12),(631,10,10),(438,10,11),(1554,10,12),(1608,11,11),(448,11,12),(18574,11,43),(2017,12,12),(0x2795d,12,43),(2545,13,43),(18201,14,57),(0x4c380,16,35),(5519,16,43),(63403,16,47),(0x94b6d,24,35),(0x51a5f,25,35),(0x855db,25,47),(0x338b7,25,51),(0x48654,25,57),(3883,29,43),(0x88998,31,35),(22574,32,58),(31754,34,43),(0x21720,34,52),(0x23b450,35,36),(0x5705e,35,47),(0x4d955,35,48),(0xa70e6,35,49),(0x25c51,35,54),(0x11b3cc,35,58),(0x64deb,36,47),(0x4b697,36,51),(61182,43,44),(17253,43,45),(26436,43,48),(65320,43,58),(0xca1bc,44,52),(57575,45,46),(0x6cd51,45,54),(54401,46,48),(0x997f4,47,48),(0xdd646,47,49),(0x13ef06,47,54),(0x35624,48,51),(0x8c7bb,48,54),(0x7b33f,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2670,![0,0,2,0,0,-1,0,0,-1,4,-4,2,2]),(961,![4,0,-20,0,15,-20,33,-20,-9,-6,16,40,7]),(6455,![1,0,-2,0,1,-1,2,-2,2,1,-1,-4,4]),(343,![6,0,-21,0,6,-6,22,-17,21,12,-7,-40,35]),(656,![26,0,3,0,24,-11,-32,9,-13,-40,-2,1,40]),(1163,![10,0,-2,0,6,-13,27,-14,-16,19,-18,13,40]),(20257,![1,0,2,0,1,-1,-4,2,-1,-1,-1,-1,3]),(1171,![15,0,-11,-4,18,-23,24,-10,-29,32,-23,40,16]),(14686,![3,0,-3,2,2,-3,0,-3,3,-3,2,-2,4]),(532,![6,0,1,-16,13,14,6,-38,13,-31,4,37,-40]),(1009,![22,0,8,10,15,16,-34,13,-40,-25,-3,8,6]),(0x4f9dc,![2,0,1,1,-3,-4,0,1,-1,0,4,2,-2]),(186,![11,0,7,0,10,-3,11,-33,-3,40,-23,-13,17]),(974,![40,0,-6,0,20,-29,-13,-38,7,-29,19,23,6])]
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
theorem conclusion : AffineWireTree.Solves t5669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5669

namespace W113Vega13.C08.N5673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xfd32c1c,0x11011000012,[.raw 2 0x3d75ff7 27 0x137020f3605340f31012b1e241e23021a06180812081104102817]⟩,⟨2,0x802018,0x1100100111102,[.raw 2 0x17df55f 27 0xf3605340f31012b1e241e23021a06180812081104102817013702]⟩,⟨2,0x29913cf,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x8af2787,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x1399cb0c,0x110010001112,[.raw 2 0x35f7f57 40 0x13802078439193303db3006872d162b022a192505ee2201a01901d21801dc1314120cc00c0af81b]⟩,⟨2,0x50e90f3,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x1112a6c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2d4776e,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x169a942,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0x2079b5c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5673.length) := [(0x12bc06,0,0),(0x25773b,0,1),(0x25773c,0,2),(0x2576b0,0,3),(0x25761d,0,4),(0x2574f5,0,5),(0x2575e4,0,6),(0x257781,0,7),(0x257649,0,8),(0x257621,0,9),(0x25785f,0,10),(0x2578ff,0,11),(0x257959,0,12),(0x12bb6d,1,1),(0x2576ed,1,2),(0x2576da,1,3),(0x25772d,1,4),(0x2576ad,1,5),(0x2576b9,1,6),(0x2576e8,1,7),(0x2576b5,1,8),(0x2576d6,1,9),(0x25770a,1,10),(0x2576ee,1,11),(0x2576b8,1,12),(0x9b7c708,1,13),(0xae417f0a,1,14),(0x696844a,1,16),(0x714784a,1,17),(0x38f9435e,1,19),(0x1d35afd0,1,24),(0x88db4b2,1,27),(0xc2968532,1,36),(0x6703dc4,1,38),(0x6490843,1,45),(0x32637a72,1,54),(0x12b9eb,2,2),(0x25754a,2,3),(0x257793,2,4),(0x257899,2,5),(0x257997,2,6),(0x257642,2,7),(0x257764,2,8),(0x25794c,2,9),(0x2574ab,2,10),(0x25747a,2,11),(0x257597,2,12),(0x12bb70,3,3),(0x2577b3,3,4),(0x257745,3,5),(0x257932,3,6),(0x25755b,3,7),(0x257796,3,8),(0x2578ac,3,9),(0x2575f8,3,10),(0x257709,3,11),(0x2574a7,3,12),(0x2b59b8d,3,14),(0xf2bb68f,3,17),(0x143b5726,3,49),(0x317ccc1e,3,53),(0x259e76a4,3,56),(0x12bab4,4,4),(0x257799,4,5),(0x257567,4,6),(0x25776a,4,7),(0x25787f,4,8),(0x2574b3,4,9),(0x2577ce,4,10),(0x2577aa,4,11),(0x25767f,4,12),(0x12bd7b,5,5),(0x2576c7,5,6),(0x2577a0,5,7),(0x257705,5,8),(0x2576b2,5,9),(0x25748c,5,10),(0x257258,5,11),(0x25747a,5,12),(0x12b967,6,6),(0x257770,6,7),(0x2578c5,6,8),(0x257255,6,9),(0x25794e,6,10),(0x2578e7,6,11),(0x257629,6,12),(0x5e008cab,6,51),(0x12bb03,7,7),(0x2576b0,7,8),(0x257869,7,9),(0x257566,7,10),(0x2576f3,7,11),(0x257837,7,12),(0x12bad2,8,8),(0x257890,8,9),(0x25764a,8,10),(0x257545,8,11),(0x257514,8,12),(0x12b914,9,9),(0x257971,9,10),(0x25789c,9,11),(0x2577c1,9,12),(0x12bb89,10,10),(0x257914,10,11),(0x25779e,10,12),(0x12bc69,11,11),(0x6667342d,11,12),(0x20188415,11,57),(0x21de553a,12,12),(0x21656e80,12,13),(0x62a40e,12,24),(0xca3994bf,12,36),(0x39717a5a,12,45),(0x344a5a66,12,49),(0x7cfb18ec,12,53),(0x1b16753,13,43),(0x1af7289,14,20),(0xccf3ea7,14,35),(0x250e90a,16,43),(0x284a3625,16,57),(0xb00299,17,24),(0xd9c4535,17,34),(0x1df7a53,17,35),(0x89baefa,17,44),(0xcf8c05e,17,46),(0x5d041bd,17,54),(0x38a126a,20,25),(0x2358ebb4,20,36),(0x1bac5076,20,56),(0x111559f,24,25),(0x2a9c35c,24,35),(0x784b99e,24,36),(0x1e6116bd,24,49),(0x4c08eb5,24,53),(0x2576c47,25,29),(0x478b5529,25,34),(0x476da2,25,43),(0x4cb414f,25,46),(0x70d14b7,25,51),(0x3f60998,25,54),(0x236437,30,43),(0x67eed01,31,35),(0x22daa169,32,56),(0xff51a18e,34,36),(0x565a8be0,35,36),(0x2b2e2b0,35,45),(0x2c4c3347,35,56),(0x338df5,36,43),(0x9aab6438,36,46),(0x2bcb1ba4,36,54),(0x73f1a97b,36,57),(0x8c4dd6,38,56),(0x96311d,43,44),(0x445f10e,43,45),(0x1d568c6,43,53),(0x16f4f59,43,55),(0x8bb6f31,44,57),(0xf1e65b7,45,46),(0x15087d62,46,56),(0x15210593,53,54),(0x3f59c4c1,53,57),(0x111f0cc,55,57),(0x6eac4fcc,56,56),(0xbea50ec,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x48a90,![10,0,-7,6,3,-32,6,-14,0,4,18,40,3]),(0x8f046,![4,0,-20,-12,17,0,39,-13,-12,40,-19,-10,-8]),(0x2104e4,![8,0,-40,-19,-14,15,4,-3,26,-1,-10,-5,0]),(0x2c1f12,![2,0,-5,1,2,3,2,24,-13,-2,1,-40,-2]),(0x47bbeb6,![1,0,1,-2,-4,-3,1,0,1,-1,4,-1,-2]),(0x141d86,![16,0,-5,-14,-6,-15,-12,11,-10,-2,7,7,40])]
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
theorem conclusion : AffineWireTree.Solves t5673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5673

namespace W113Vega13.C08.N5675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x60d51,0x11021000011,[.raw 2 0x3d7dff5 21 0x1370205390538053514240a230418041102100f11]⟩,⟨2,0x21a9b,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020604013202]⟩,⟨2,7775,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,54781,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,46848,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13a020132020b04]⟩,⟨2,33013,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x29033,0x110101001102,[.raw 2 0x35ddf5f 24 0x134020304019639062b012902ac220a1a78193c1403db0f]⟩,⟨2,37639,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,82269,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,35179,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5675.length) := [(5092,0,0),(11305,0,1),(10858,0,2),(10740,0,3),(10581,0,4),(11368,0,5),(10653,0,6),(10656,0,7),(11269,0,8),(10643,0,9),(10325,0,10),(9979,0,11),(10737,0,12),(4648,1,1),(10768,1,2),(10668,1,3),(10955,1,4),(9580,1,5),(9811,1,6),(11433,1,7),(9731,1,8),(10403,1,9),(11280,1,10),(11631,1,11),(0x318837,1,12),(0x65069,1,17),(0x418c78,1,49),(0x2ed44,1,52),(5067,2,2),(10654,2,3),(10723,2,4),(10691,2,5),(11501,2,6),(10216,2,7),(10682,2,8),(10651,2,9),(10917,2,10),(11167,2,11),(10691,2,12),(0x472a01,3,3),(10705,3,4),(10675,3,5),(10707,3,6),(10744,3,7),(10678,3,8),(10639,3,9),(10705,3,10),(10611,3,11),(10673,3,12),(0x28a7a,3,24),(0x8cd42,3,36),(438,3,43),(0x2893f2,3,45),(0x25b496,3,50),(0x1955d9,3,52),(0x2a667b,3,53),(5092,4,4),(10841,4,5),(11024,4,6),(10725,4,7),(10874,4,8),(10692,4,9),(10902,4,10),(10288,4,11),(10696,4,12),(4777,5,5),(10347,5,6),(10992,5,7),(9726,5,8),(10711,5,9),(11275,5,10),(11768,5,11),(10677,5,12),(4352,6,6),(11969,6,7),(10363,6,8),(10237,6,9),(10516,6,10),(10344,6,11),(10694,6,12),(0x157361,6,54),(4762,7,7),(10967,7,8),(11219,7,9),(10509,7,10),(11199,7,11),(10695,7,12),(4932,8,8),(10697,8,9),(11154,8,10),(11631,8,11),(10681,8,12),(5111,9,9),(10842,9,10),(10516,9,11),(10671,9,12),(5044,10,10),(10168,10,11),(10674,10,12),(4317,11,11),(10682,11,12),(68699,11,43),(5333,12,12),(0x264162,12,24),(39224,12,32),(0x19b7c5,12,36),(0x22a88,12,43),(0x2e0fba,12,49),(0x61403,13,35),(0xaa3dd,16,35),(9135,16,43),(0x310f5,16,56),(0x44d59,16,58),(7569,17,43),(11159,17,46),(0x1e46e,17,48),(0x6a85e,17,55),(0x53e93,17,57),(0x40da9,20,35),(0x3a07a,20,36),(0xaf415,20,56),(5030,24,43),(0x18d19,24,54),(89979,24,57),(89696,29,35),(0x8a933,29,58),(19117,30,54),(68417,32,54),(0x56d7a5,34,36),(0x1969c6,35,35),(59820,35,43),(0x2c171,35,44),(0x3334e,35,46),(0x1b105f,35,48),(0x1bf63d,35,51),(0x2cb284,35,55),(0x2a833e,35,57),(0x2698bb,36,46),(0x437907,36,48),(0x20c430,36,51),(0x177871,36,54),(0x102900,36,57),(44851,38,54),(24140,43,56),(1503,43,57),(0x25a3a,44,58),(0x14985e,46,52),(0x1933a,46,58),(0x54bc6,48,56),(0x84378,48,58),(0xaeceb,49,54),(0x11ca86,50,54),(0xe3c99,51,56),(0x254dbb,51,58),(0x8a1d7,52,54),(0xc09b3,53,54),(0x3c083,54,56),(0x7abbe,54,58),(0x2b2a9,55,56),(0x229d06,55,58),(0x3e917,56,57),(0xc0e77,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12895,![3,-1,-3,0,-4,3,-4,1,3,2,-4,0,0]),(1645,![1,-31,-9,-3,11,-2,-32,37,-4,-40,12,1,0]),(2401,![1,6,-2,-6,-36,2,20,19,5,-7,24,-40,0]),(1641,![1,-4,-1,-2,2,-2,2,-2,4,0,-1,-2,0]),(2802,![4,11,-24,0,-1,5,40,-27,4,3,6,19,0]),(0x1b894,![0,0,2,0,0,-1,2,0,-2,-2,4,-4,0]),(433,![23,-36,-3,0,2,-38,-5,6,-32,2,22,40,0]),(0x1b083,![1,-3,-1,0,4,3,0,-1,-2,-1,-2,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t5675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5675

namespace W113Vega13.C08.N5676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x11bcdfac9f3f692,0x12011000011,[.raw 2 0x3df5ff5 23 0x13702193a1939012b021d021802160814161102103713]⟩,⟨2,0xb74570a41bb89c,0x11021000011,[.raw 2 0x3d7dff5 21 0x1370205390538053514240a230418041102100f11]⟩,⟨2,0x8042f3b417b820,0x11011000012,[.raw 2 0x3d75ff7 29 0x137021e3a0f360a341e31022b1e24041a0c1906180a12101108104119]⟩,⟨2,0x1257195d9fcd8fa,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e3a192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x6b35c9ca5a015e,0x1102100111100,[.raw 2 0x17df55f 23 0x193a1939012b021d021802160814161102103713013702]⟩,⟨2,0x18c14874842e04,0x1120100111100,[.raw 2 0x17df55f 25 0x143a142e012b08200618021402110810020f500c2d15013702]⟩,⟨2,0x6626010276ebfe,0x120100111100,[.raw 2 0x37df55f 23 0x1e3a192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x1572dacf739984,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x54a51dd72cc04c,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020604013202]⟩,⟨2,0x2f05409c60163c,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x7dd044fa8ac4aa,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x1539b1b4134ec6,0x110101000102,[.raw 2 0x35ddfdf 23 0x134021439052c012b1e2210190216081402106e033c13]⟩,⟨2,0x226fa446d72b5bc,0x110101001102,[.raw 2 0x35ddf5f 24 0x134020304019639062b012902ac220a1a78193c1403db0f]⟩,⟨2,0x2ee6f561e141de,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x5082090ef6ef0c,0x1001010210011,[.raw 2 0x1f77df5 24 0x19639062b012902ac220a1a78193c1403db0f013a020604]⟩,⟨2,0x852096e08c2d24,0x1001011210001,[.raw 2 0x1f75dfd 21 0x535053405300a230419041802120f0f013a020104]⟩,⟨2,0x64db25faa3743c,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x213f9dc2ff760,0x11011001012,[.raw 2 0x3d75f77 31 0x137020304143a0f390f361434012b142414230a190618081104101e0c2319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5676.length) := [(0x6124bc740be4bd0,1,32),(0xfe1a773584ca40,1,35),(0x6ed856c5ba35ca,1,51),(0x95afb719b1c1aa8,1,53),(0xac7f2d29915d82c,1,58),(0x4022664134e1c4c,3,13),(0xd41aaeb36bce1b4,3,17),(0x21841512c50ad60,3,23),(0x1435e5a7f85f0a8,3,29),(0x833cb997f92fc28,3,31),(0x2779b6dcbe91f94,3,33),(0x322c17e859c230,3,38),(0x5e71a3eac04604,3,43),(0xf42087c2df6344,6,29),(0xc0ce4c11934d910,6,46),(0x1437228602d5f552,6,54),(0x1249c9a632a1f268,6,58),(0x4cd16cb4845e434,12,25),(0x4062c442961fa00,12,31),(0xa067c2e94dc0ec,14,48),(0x160ab6f20594d3a,14,54),(0x482caa1dc83af2,14,55),(0x25ec0cbdf4c884,15,36),(0x207c8b3b5dff698,16,36),(0x3b0cc431bf148a,16,56),(0x78ec4855ae526dc,17,45),(0x3fcc0cb46fc74a2,17,54),(0x72b7f94ebe429d8,20,36),(0x30bbe47981fc78,20,56),(0x59828321fabd62,21,55),(0x7069657dbadbf2,22,55),(0x67eb255ddd1898,24,24),(0xcaf8a817cd252a,24,45),(0x47b0b9b364eab68,24,49),(0xb6992090067bfa,24,52),(0x1015474755291c2,24,54),(0x337bd719964f840,24,56),(0x6b85003373b0d50,24,58),(0x131fa500dc86150,25,25),(0x2685e01bcfc7bc4,25,44),(0x1af972e47aa228e,25,48),(0x63c4f4905989222,25,57),(0x5a8c2e325f207e6,25,58),(0x7b2687c16dbea84,29,36),(0x4f1ba4e918c130c,29,56),(0xba269be987240c,30,58),(0x27df86720d342ee,31,48),(0x1dff19aefc80bba,31,54),(0x2a9d00b5808f04,31,57),(0x28230a5f34f288,32,32),(0x122a89621244536,33,54),(0x1db3b439db0a240,35,35),(0x83983fe27b6c7a,35,43),(0xef321279b5c78e,36,43),(0x1274746e445360e4,36,51),(0x15e0222b2f478ee4,36,58),(0x311c84998d57,43,43),(0x5b25d73fb2632a,43,48),(0x27d522ee9d6d,43,52),(0x704cb8bcb8a574,43,53),(0xa07e07f6470b9,43,55),(0x1776db6e8548668,45,45),(0x70531fb1580220,45,57),(0x49b2c7c64403777,48,48),(0x9d47e61a64cc11,48,49),(0x5bbc5fc3c85c86f,49,49),(0x5b5dd946ab9d259,51,55),(0x1d0adbb155bf2fc,53,53),(0xa69a23f356b8999,53,58),(0x2353289124ad341,54,56),(0x46c79a3ced2c4b6,55,55),(0x8c9b222af911a26,56,57),(0x199019588fddfd4c,56,58),(0x5d46067e1a21745,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5676

namespace W113Vega13.C08.N5679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20710,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013802]⟩,⟨2,67620,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013802]⟩,⟨2,0x21d66,0x11011000002,[.raw 2 0x3d75fff 30 0x1390232361931032b6424322306211a1a061314121e111a107801018c19]⟩,⟨2,0x40e69,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380131012e06013202]⟩,⟨2,82146,0x1110010001112,[.raw 2 0x15f7f57 29 0x1310219392d38283619340f322d2c012b0a270a1a101902121e034619]⟩,⟨2,30889,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13a013801360223080132020b04]⟩,⟨2,0x1aa92,0x1001010111012,[.raw 2 0x1f77577 8 0x13a022204013402]⟩,⟨2,0x194eb,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012d022308]⟩,⟨2,34781,0x1100100111102,[.raw 2 0x17df55f 27 0xf3605340f31012b1e241e23021a06180812081104102817013702]⟩,⟨2,34393,0x110110201100,[.raw 2 0x35d7f5f 14 0x132020b04013a01380136022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5679.length) := [(1245,0,0),(4564,0,1),(4875,0,2),(5455,0,3),(3005,0,4),(4685,0,5),(4625,0,6),(4290,0,7),(5688,0,8),(4355,0,9),(4381,0,10),(4983,0,11),(4101,0,12),(1672,1,1),(4278,1,2),(3898,1,3),(5179,1,4),(3912,1,5),(4635,1,6),(3662,1,7),(4294,1,8),(4131,1,9),(4290,1,10),(4518,1,11),(3289,1,12),(0x7f3b5,1,25),(0x50e7e6,1,35),(0x3c5029,1,49),(0x290be8,1,52),(0x44da0f,1,54),(0x1f9d5c,1,57),(2148,2,2),(3454,2,3),(5146,2,4),(3853,2,5),(4166,2,6),(3867,2,7),(3638,2,8),(4488,2,9),(4160,2,10),(4096,2,11),(5208,2,12),(53208,2,51),(1682,3,3),(4302,3,4),(4333,3,5),(3844,3,6),(4241,3,7),(4161,3,8),(3813,3,9),(4318,3,10),(0x1f054a,3,11),(3374,3,12),(0x24d5b1,3,36),(0x1cbe6c,3,49),(0x4d99cc,3,53),(1622,4,4),(4269,4,5),(4432,4,6),(4231,4,7),(4562,4,8),(4954,4,9),(4594,4,10),(4806,4,11),(5728,4,12),(2018,5,5),(4656,5,6),(4821,5,7),(3774,5,8),(4205,5,9),(4554,5,10),(4144,5,11),(3122,5,12),(1882,6,6),(3819,6,7),(4235,6,8),(4332,6,9),(3884,6,10),(4020,6,11),(4854,6,12),(1793,7,7),(5696,7,8),(3563,7,9),(3925,7,10),(4191,7,11),(3075,7,12),(1092,8,8),(4184,8,9),(4627,8,10),(3499,8,11),(4421,8,12),(2217,9,9),(4116,9,10),(4468,9,11),(4522,9,12),(1887,10,10),(4090,10,11),(4578,10,12),(1933,11,11),(5128,11,12),(0x8333c,11,32),(0x3a53e4,11,35),(0x4e3a8,11,43),(0xf5b4a,11,52),(0x31bd5,11,54),(2057,12,12),(0x1d494,12,24),(0x3b1e6,12,43),(31570,13,17),(14683,13,52),(92710,13,54),(0x8ab9e,13,58),(81296,14,46),(18439,14,47),(22327,14,51),(0x69791,16,35),(3312,16,43),(0x361fe,16,49),(0x2cc53,16,52),(0x1d108,16,54),(0x4a7c0,17,46),(65100,17,51),(10478,20,49),(0x171259,24,35),(51222,24,49),(87889,24,52),(0x6a5b3,24,54),(27933,24,57),(0xc5069,24,58),(16035,25,35),(0x2e086,25,46),(6104,25,47),(0x371ee,25,55),(29885,32,45),(0x95d68,34,49),(0x38826,34,58),(2092,35,43),(0x3f1f4,35,45),(0x1c403b,35,53),(0x192d87,35,58),(15975,36,43),(0x19f7c9,36,47),(0x99881,36,51),(700,43,43),(171,43,44),(9117,43,51),(4024,43,53),(69428,43,56),(64247,43,57),(0x5832c,44,54),(0xe6210,47,49),(0x242c3,47,53),(0x9fe8f,47,54),(0x21a25,47,58),(0x1cc9c,49,55),(0x8e6ce,51,58),(0x2ba5bf,53,54),(0x52206,53,57),(0x5d187,54,55),(16343,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1397,![10,19,-16,-40,-20,-9,23,17,-30,20,20,-4,-25]),(81,![19,11,-40,-11,-30,32,-29,8,13,-26,1,-38,12]),(2140,![10,33,-7,-27,4,-13,0,-24,13,37,-25,1,40]),(463,![4,14,-11,-21,-10,29,18,-5,-31,26,-7,1,-40]),(1005,![19,-22,-13,-9,40,5,-3,-21,0,-13,-15,-3,-8]),(467,![18,-1,-37,20,-36,32,-20,26,12,-27,-3,-27,-40]),(473,![12,16,-6,11,-2,-6,3,32,-40,5,5,-11,24]),(349,![10,11,2,-40,-19,-13,5,1,-7,-2,26,2,-18]),(601,![29,22,-14,-11,-16,35,-40,2,-11,-4,-21,-24,15]),(781,![13,13,7,-11,23,-11,5,-40,0,40,-29,15,19]),(994,![38,-20,-15,-35,17,-19,9,8,-40,4,13,-10,-24])]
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
theorem conclusion : AffineWireTree.Solves t5679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5679

namespace W113Vega13.C08.N5680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,67980,0x21011000001,[.raw 2 0x3f75ffd 29 0x139020f3a23382331142e012b08200618021402110a101e0346012819]⟩,⟨2,0x1b15f,0x21011000011,[.raw 2 0x3f75ff5 29 0x137020f3a2338053323310f2e012b08200618021402110a101e032819]⟩,⟨2,38996,0x1120100111100,[.raw 2 0x17df55f 29 0xf3a2338053323310f2e012b08200618021402110a101e032819013702]⟩,⟨2,92245,0x1100100111102,[.raw 2 0x17df55f 23 0xf3a05340f31012b1e24081a0812081104102813013702]⟩,⟨2,0x1d993,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013802]⟩,⟨2,7823,0x1101110002,[.raw 2 0x3f5d5ff 29 0x19392d38283619340f322d2c012b0a270a1a101902121e034619013102]⟩,⟨2,69544,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012d022308]⟩,⟨2,0x2b303,0x1001011210001,[.raw 2 0x1f75dfd 25 0x193a19391931012b01261e190a170a114b11013a0203020106]⟩,⟨2,29044,0x110210000111,[.raw 2 0x35f7fd5 23 0xa360535052f052d021f0219021804100f110138020304]⟩,⟨2,93107,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013802]⟩,⟨2,0x20db0,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380131012e06013202]⟩,⟨2,57606,0x21101110000,[.raw 2 0x3f5d5ff 10 0x1380133012706013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5680.length) := [(9450,0,0),(18826,0,1),(18740,0,2),(18607,0,3),(18985,0,4),(18493,0,5),(18874,0,6),(18615,0,7),(18528,0,8),(18800,0,9),(18802,0,10),(18855,0,11),(18594,0,12),(9368,1,1),(18753,1,2),(18740,1,3),(18801,1,4),(18758,1,5),(18702,1,6),(18744,1,7),(18744,1,8),(18652,1,9),(18741,1,10),(0x208743,1,11),(18712,1,12),(0x62b2b,1,14),(0x489dd,1,18),(0x453e3,1,28),(30933,1,35),(14644,1,42),(0x17708d,1,46),(0x3652af,1,54),(9344,2,2),(18789,2,3),(18563,2,4),(18892,2,5),(18660,2,6),(18872,2,7),(18883,2,8),(18743,2,9),(18678,2,10),(18707,2,11),(18721,2,12),(9402,3,3),(18634,3,4),(18811,3,5),(18775,3,6),(18790,3,7),(18803,3,8),(18785,3,9),(18776,3,10),(18747,3,11),(18795,3,12),(0x45ecb,3,13),(49019,3,16),(0x790c6,3,17),(0x23f582,3,24),(0x4b7419,3,36),(72573,3,38),(0x3ae30,3,44),(0x4aae16,3,53),(0x9b878,3,56),(9293,4,4),(18749,4,5),(18657,4,6),(18855,4,7),(18807,4,8),(18707,4,9),(18619,4,10),(18650,4,11),(18674,4,12),(9343,5,5),(18884,5,6),(18682,5,7),(18659,5,8),(18788,5,9),(18898,5,10),(18807,5,11),(18899,5,12),(9287,6,6),(18875,6,7),(18836,6,8),(18681,6,9),(18628,6,10),(18785,6,11),(18626,6,12),(9302,7,7),(18699,7,8),(18723,7,9),(18853,7,10),(18636,7,11),(18957,7,12),(9311,8,8),(18859,8,9),(18886,8,10),(18907,8,11),(18776,8,12),(9334,9,9),(18691,9,10),(18638,9,11),(18810,9,12),(9332,10,10),(18651,10,11),(18716,10,12),(9169,11,11),(19155,11,12),(36619,11,43),(0xc5198,11,47),(9171,12,12),(0x18df3,12,43),(6364,13,43),(0x23baa,14,45),(4976,15,43),(52675,16,24),(0x58981,16,36),(0x2419b,16,47),(70844,16,50),(0x19d4c,17,17),(7887,17,43),(0x63df8,17,45),(72374,17,46),(0x5dd0d,17,56),(16787,18,43),(4507,19,43),(24413,24,24),(0x4facf,24,25),(26572,24,49),(0xb1c26,24,54),(0x38690,24,57),(0x4bdd3,24,58),(16991,25,43),(0x5525d,25,47),(0x4fabb,25,48),(20867,25,49),(0x543be,25,56),(67623,26,35),(0x23958,30,58),(31002,31,34),(0x1bd7b,31,46),(0xe0237,34,36),(42709,34,47),(0x167f60,34,49),(0xf6e70,35,44),(71555,35,45),(0xff804,35,53),(70375,36,43),(0x1f5e66,36,58),(30625,37,43),(19856,39,58),(29722,43,45),(35991,43,53),(29835,43,56),(0x384c3,44,54),(0x64055,45,49),(0xfdd8f,45,55),(0xb4421,45,57),(0x29b00,47,49),(0xe2410,48,49),(0xc95a6,49,49),(0x4dbab,49,56),(0x1bf266,53,54),(89094,55,55),(0xbbd36,55,57),(0x5db8f,56,56),(0x39d21,57,57),(33764,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(358,![24,0,-27,0,-32,30,-35,38,22,-4,-26,13,-40]),(113,![15,0,-7,0,-20,6,-1,-5,19,-13,-8,-40,34]),(267,![35,0,-12,0,-27,-38,40,-10,11,32,-18,22,1])]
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
theorem conclusion : AffineWireTree.Solves t5680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5680

namespace W113Vega13.C08.N5681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8c4a0d1,0x21011000011,[.raw 2 0x3f75ff5 14 0x13702013901380133013201310a]⟩,⟨2,0x2db1347,0x11011000021,[.raw 2 0x3d75ffd 6 0x13702013902]⟩,⟨2,0x1cd9cd3,0x1100100111102,[.raw 2 0x17df55f 27 0x1439053619340f31012b0a241e23021a0a180c1204103217013702]⟩,⟨2,0x9319428,0x1120100111100,[.raw 2 0x17df55f 14 0x13901380133013201310a013702]⟩,⟨2,0x752f933,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013802]⟩,⟨2,0x9999f00,0x110210001111,[.raw 2 0x35f7f55 27 0xf370f361431052f052d142c012b0a1f061802140a102d17013802]⟩,⟨2,0x1289b67,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201380131012e06]⟩,⟨2,0x2c2a0f1,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013102]⟩,⟨2,0xe7bf12,0x1110010001112,[.raw 2 0x15f7f57 31 0x131023c3819372836193428321e2d1e2c012b1e230a1a101902123c03551b]⟩,⟨2,0xbb036b,0x1121001010001,[.raw 2 0x177ddfd 10 0x1380133013106012702]⟩,⟨2,0x8853668,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380131012e06013202]⟩,⟨2,0x5e554dd,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,0x16c29f,0x1001011110002,[.raw 2 0x1f755ff 21 0x535053405300a230419041802120f0f0136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5681.length) := [(0xf6564,0,0),(0x1ec74b,0,1),(0x1ec697,0,2),(0x1ec975,0,3),(0x1ecc0e,0,4),(0x1eca38,0,5),(0x1ec99d,0,6),(0x1ecae7,0,7),(0x1ec991,0,8),(0x1ec728,0,9),(0x1eca93,0,10),(0x1ec7eb,0,11),(0x1eca92,0,12),(0xf6535,1,1),(0x1eca5c,1,2),(0x1ec9bc,1,3),(0x1ec754,1,4),(0x1ec9d7,1,5),(0x1ec9f0,1,6),(0x1ec9bf,1,7),(0x1ec9d0,1,8),(0x1ec9e9,1,9),(0x1ec9c4,1,10),(0x1ec9c0,1,11),(0x1ec9d1,1,12),(0x9dc7d10,1,14),(0x11bac4ca,1,25),(0xa5d51e36,1,45),(0xbe486b08,1,49),(0xc6ba55a4,1,54),(0xf64c2,2,2),(0x1ec9dd,2,3),(0x1ec7c0,2,4),(0x1eca49,2,5),(0x1ecb52,2,6),(0x1ec9d1,2,7),(0x1eca36,2,8),(0x1ec879,2,9),(0x1eca7a,2,10),(0x1ec9ea,2,11),(0x1ec9b3,2,12),(0xf649c,3,3),(0x1ec991,3,4),(0x1ec942,3,5),(0x1ec944,3,6),(0x1ec916,3,7),(0x1ec956,3,8),(0x1ec94c,3,9),(0x1ec921,3,10),(0x1ec927,3,11),(0x1ec92e,3,12),(0x21babbf9,3,13),(0x14ca3b8,3,14),(0x48093670,3,16),(0x3526cd95,3,24),(0x1b1180dd,3,25),(0x27b21ced,3,35),(0xd36d980,3,47),(0x332330b0,3,48),(0xc9d1712f,3,53),(0xb4e1d44,3,56),(0xf6577,4,4),(0x1ec972,4,5),(0x1ec86d,4,6),(0x1ec966,4,7),(0x1ec93d,4,8),(0x1eca92,4,9),(0x1ec8f2,4,10),(0x1eca9e,4,11),(0x1ec905,4,12),(0xf6479,5,5),(0x1ec985,5,6),(0x1ec879,5,7),(0x1ec7a1,5,8),(0x1ec8fb,5,9),(0x1ec9d1,5,10),(0x1ecb7f,5,11),(0x1ec8dd,5,12),(0xf631f,6,6),(0x1ecb14,6,7),(0x1eca0c,6,8),(0x1ec9d7,6,9),(0x1ec87e,6,10),(0x1ec5a8,6,11),(0x1ec9d5,6,12),(0x53dc3b77,6,44),(0xf6367,7,7),(0x1ec5a4,7,8),(0x1eca0f,7,9),(0x1ec9c9,7,10),(0x1ed0d5,7,11),(0x1ec856,7,12),(0xf6676,8,8),(0x1ecf16,8,9),(0x1ec5c2,8,10),(0x1ec846,8,11),(0x1ec774,8,12),(0xf6597,9,9),(0x1ec6b3,9,10),(0x1ec34d,9,11),(0x1ec82a,9,12),(0xf65a7,10,10),(0x1ecb1a,10,11),(0x1ecaa3,10,12),(0xf636c,11,11),(0x1ec723,11,12),(0x1106e6ed,11,43),(0x256c4dbb,11,49),(0x6ab651be,11,55),(0xf6774,12,12),(0xc902ac4,12,43),(0x5136c0ec,12,57),(0xdd8231,13,35),(0x8f33faf,13,57),(0x3165c,15,43),(0x106610e7,15,57),(0x9f9e910,16,30),(0x47b76ef,16,31),(0x14705a7,16,33),(0x236f5fc2,16,35),(0xeb6ac9,16,43),(0x1a173aff,16,49),(0x12de95bc,17,57),(0x93a437,18,43),(0x3099873,19,57),(0xe19d2af,21,57),(0xbfdc34,22,55),(0xe7007e,24,25),(0x1131fc3,24,35),(0x5b8683,24,43),(0x181ee595,24,55),(0x12f43fb5,24,57),(0x1cffdc,25,43),(0x173c30c5,25,46),(0x1c7a4a12,25,47),(0x12e99ebe,25,56),(0x5b4c582,26,55),(0x53db8b7,30,54),(0x1210febe,31,44),(0x17a4f982,31,51),(0x705293e,32,35),(0xcafad98,33,44),(0x3cc8d11c,34,57),(0x4ec204c8,35,36),(0x215a5b9,35,43),(0x37963f68,35,48),(0x7286df8,35,49),(0xc88c758,35,53),(0x7060bbc1,36,47),(0x4ca97fef,36,54),(0x236599,40,43),(0x1875b,43,43),(0x2c15ca5,43,53),(0xa4868a,43,56),(0x23c08d0,43,57),(0xbdb284b,44,49),(0x4b4202b3,45,55),(0x5f623508,47,49),(0x5b9298c2,47,55),(0x24fe52f3,49,53),(0x208171a3,49,55),(0x53920e6,51,53),(0x43cb10c0,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x42195,![6,0,-2,0,-6,-1,16,-24,1,-12,14,-32,40]),(0x138716,![6,0,-8,0,-20,25,-33,27,25,-26,-6,-40,-13]),(71022,![3,0,1,0,0,10,-4,20,-35,-40,27,21,10]),(0x18b69d,![14,0,3,0,-8,-10,13,-36,-10,29,-8,40,-2]),(0x39a4cd,![4,0,-4,0,1,-8,1,1,-8,8,-2,-9,40]),(0xa7222,![9,0,24,0,-13,-3,-40,11,-3,24,-14,-8,-6])]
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
theorem conclusion : AffineWireTree.Solves t5681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5681

namespace W113Vega13.C08.N5685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,71850,0x211011000011,[.raw 2 0x3d75ff5 10 0x13a0130012c06013702]⟩,⟨2,76234,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,8591,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,95259,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,10399,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,22800,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13702013a0130012c06]⟩,⟨2,0x18bda,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,7090,0x100100111102,[.raw 2 0x37df55f 29 0x3c3728362832372d052c012b50230a1f0a1a061902123c035519013002]⟩,⟨2,29166,0x120100111100,[.raw 2 0x37df55f 10 0x1370133012706013002]⟩,⟨2,37459,0x121001010001,[.raw 2 0x377ddfd 8 0x133020127020c04]⟩,⟨2,30513,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x4ea95,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,41460,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,14635,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,50541,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,47763,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,32707,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5685.length) := [(2214,0,0),(3440,0,1),(2327,0,2),(3868,0,3),(3522,0,4),(4509,0,5),(3514,0,6),(2864,0,7),(4525,0,8),(3148,0,9),(3553,0,10),(1272,0,11),(3811,0,12),(0x63def,1,1),(3523,1,2),(3494,1,3),(3441,1,4),(3514,1,5),(3487,1,6),(3508,1,7),(3495,1,8),(3497,1,9),(3480,1,10),(3496,1,11),(3488,1,12),(0x44916,1,13),(0x220e21,1,17),(0x34636,1,25),(0x77105,1,44),(0x2fb8bb,1,48),(2437,2,2),(2885,2,3),(3521,2,4),(2788,2,5),(3375,2,6),(4698,2,7),(2265,2,8),(4126,2,9),(3344,2,10),(4982,2,11),(1849,2,12),(1964,3,3),(3211,3,4),(3889,3,5),(3555,3,6),(2979,3,7),(4189,3,8),(3463,3,9),(3402,3,10),(2705,3,11),(0x32896c,3,12),(48065,3,17),(0x2a6f5,3,18),(0x89a75,3,20),(0xa1f6d,3,25),(0x81a3c,3,32),(0x1a7486,3,35),(69848,3,43),(0x3d34cd,3,44),(0x160f80,3,46),(0x214068,3,48),(1857,4,4),(3749,4,5),(3560,4,6),(3622,4,7),(3285,4,8),(3582,4,9),(3543,4,10),(2882,4,11),(2599,4,12),(1812,5,5),(2790,5,6),(2781,5,7),(4040,5,8),(2283,5,9),(3194,5,10),(3573,5,11),(5286,5,12),(2187,6,6),(2420,6,7),(3167,6,8),(3686,6,9),(3651,6,10),(5140,6,11),(4735,6,12),(0x4096a,6,29),(17379,6,34),(0x3e76c4,6,44),(0x84e07,6,46),(0xffe38,6,51),(2784,7,7),(2624,7,8),(4296,7,9),(2938,7,10),(3683,7,11),(1339,7,12),(2417,8,8),(2942,8,9),(3403,8,10),(2015,8,11),(5073,8,12),(2992,9,9),(2538,9,10),(3905,9,11),(1869,9,12),(2016,10,10),(4426,10,11),(4815,10,12),(2775,11,11),(1872,11,12),(3005,12,12),(21246,13,43),(0xda0b4,16,54),(0x21784,16,57),(19619,17,44),(0x5915c,17,48),(9715,20,25),(0x4333a,20,57),(50586,24,48),(0x3c70e,24,54),(0x8de5e,25,34),(44509,25,35),(0x397b0,25,46),(0x36a45,25,47),(4714,29,43),(90441,29,57),(45928,30,58),(65925,33,44),(0x8fbb8,34,57),(0x45b474,35,36),(0x75b65,35,45),(0xbaf97,36,47),(0x2c2f3,36,51),(0x1879fa,36,54),(0x1d6c76,36,57),(447,43,43),(0x20acb,43,44),(29807,43,45),(0x2c7c2,43,48),(0x1c130,43,55),(0x5f927,44,47),(0x168867,44,54),(0x63ffd,45,46),(57536,45,51),(0xc181c,45,54),(0x141de9,47,48),(0xebcfb,47,58),(0xe4523,48,48),(0x6cc60,48,57),(0xa0da5,50,57),(17189,54,57),(0x3ce26,56,57),(91095,57,57),(0x21ce84,57,58),(0x60b61,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(155,![4,0,9,0,8,-11,-25,32,0,30,-22,-25,-40]),(10478,![4,0,-1,1,3,-3,-2,-1,0,-1,-3,3,4]),(698,![38,0,-11,9,26,-26,-24,-15,-2,-7,-28,30,40]),(1030,![6,0,9,1,-2,6,-30,40,-14,-15,-16,-3,-15]),(445,![11,0,-19,3,-4,18,-14,-2,23,-35,18,-40,26]),(568,![2,0,0,0,21,-25,23,-30,-25,11,5,40,24]),(346,![38,0,-32,21,7,8,-7,-30,27,-4,-18,-24,40]),(435,![10,0,10,-6,24,13,-28,-1,-12,-40,-13,17,-3])]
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
theorem conclusion : AffineWireTree.Solves t5685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5685

namespace W113Vega13.C08.N5686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,15479,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,21063,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,15064,0x11011020011,[.raw 2 0x3d75ff5 12 0x13a0135012f020108013702]⟩,⟨2,0x2ec0b,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,28425,0x120100111100,[.raw 2 0x37df55f 10 0x1370133012706013002]⟩,⟨2,28761,0x1100100121100,[.raw 2 0x17df75f 12 0x13702013a0135012f020108]⟩,⟨2,0x46862,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013a02]⟩,⟨2,8368,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,91151,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,1584,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,31269,0x110011020011,[.raw 2 0x35f5ff5 12 0x135020104013a0137012f06]⟩,⟨2,19685,0x110010001112,[.raw 2 0x35f7f57 11 0x13802193a012b012a1907]⟩,⟨2,0x255b2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,24822,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,72049,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,8905,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5686.length) := [(4240,0,0),(6348,0,1),(6560,0,2),(5739,0,3),(6877,0,4),(6521,0,5),(6948,0,6),(5755,0,7),(6031,0,8),(7422,0,9),(6390,0,10),(6666,0,11),(6128,0,12),(2875,1,1),(6798,1,2),(7900,1,3),(7062,1,4),(6539,1,5),(6899,1,6),(6729,1,7),(7232,1,8),(6560,1,9),(6544,1,10),(0x425948,1,11),(6086,1,12),(0x1096a5,1,14),(0x69b38,1,25),(0x149601,1,34),(0xa1268,1,35),(0x274684,1,45),(0x23fd98,1,47),(0xd29db,1,49),(0x158bc5,1,55),(0x141bea,1,56),(3383,2,2),(7141,2,3),(6933,2,4),(7130,2,5),(6200,2,6),(6835,2,7),(7136,2,8),(6450,2,9),(6304,2,10),(6892,2,11),(6290,2,12),(3287,3,3),(6294,3,4),(7247,3,5),(6481,3,6),(6854,3,7),(7205,3,8),(6675,3,9),(6837,3,10),(6801,3,11),(6841,3,12),(0x29f19,3,44),(0x198e00,3,47),(0x274311,3,53),(3954,4,4),(6548,4,5),(6963,4,6),(5806,4,7),(7102,4,8),(6685,4,9),(6525,4,10),(6825,4,11),(5293,4,12),(3159,5,5),(7045,5,6),(6024,5,7),(6694,5,8),(7296,5,9),(6452,5,10),(8204,5,11),(7237,5,12),(3065,6,6),(7763,6,7),(6459,6,8),(6024,6,9),(6838,6,10),(5712,6,11),(7338,6,12),(0xb1396,6,29),(0x25096,6,51),(3753,7,7),(6406,7,8),(6915,7,9),(8147,7,10),(6277,7,11),(8177,7,12),(3605,8,8),(6580,8,9),(6446,8,10),(7548,8,11),(6979,8,12),(3327,9,9),(6064,9,10),(6652,9,11),(6716,9,12),(3863,10,10),(5416,10,11),(7824,10,12),(3689,11,11),(4968,11,12),(83628,11,43),(2993,12,12),(22222,13,43),(51439,13,58),(14843,16,43),(52956,16,47),(0xedcb6,16,54),(0xc6bc1,16,57),(0x106417,16,58),(0xa6edd,17,44),(0x5128c,17,48),(1446,17,51),(78118,24,54),(0x1a48a,24,56),(0x51d5d,25,35),(36236,25,54),(67526,25,56),(0x362e9,25,58),(0x3870c,26,56),(0x7b959,30,56),(65641,32,56),(0x33814,33,44),(0x61d6a,34,54),(0x524f2,34,58),(0x4ef9db,35,36),(0x79615,35,45),(0x14b2e6,35,47),(0x1ad001,35,48),(0x243dc7,35,56),(0x10e522,36,47),(0x106cd7,36,54),(0x280ba,36,57),(2406,43,43),(92438,43,44),(16044,43,45),(85928,43,48),(20472,43,53),(17064,43,56),(43531,44,47),(0x2d41e,44,52),(0xac095,44,57),(0x969ee,44,58),(8888,45,46),(0x191cca,45,54),(0x9d665,45,57),(0x21fb90,47,48),(0x2ddc4,47,54),(0xe4db2,47,58),(0x1cf248,48,57),(0x20869,48,58),(0x338dd,50,57),(0x787f8,53,54),(0x579a0,53,58),(0x1ae298,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(140,![40,0,1,-15,-12,11,-17,-24,-17,21,-30,23,9]),(1421,![9,0,8,2,7,-22,4,-20,-15,11,-5,32,40]),(427,![32,0,-12,-2,30,10,-40,5,-5,-21,-28,-10,10]),(1088,![26,8,-13,7,14,-38,1,-15,-13,24,-12,27,40]),(1012,![11,0,6,18,7,3,-40,6,17,-15,-12,-31,26]),(183,![7,-16,-14,-12,-29,-14,22,31,-24,4,36,-40,32]),(753,![5,-40,-8,27,16,-15,8,5,3,-8,1,0,-14])]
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
theorem conclusion : AffineWireTree.Solves t5686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5686

namespace W113Vega13.C08.N5689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x571b74e958ae334764657d48,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x13b0255396e3823350191323c2c01290128141e0410140f01ff15]⟩,⟨2,0x224ee2ab4fb3f3a17078f70,0x1101021010011,[.raw 2 0x177ddf5 29 0x193b053a0a390a3805370535052d052c021e02190210040d1e19013202]⟩,⟨2,0x46dbdc9020d34b37bf8aaff0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x168ad06df8d9d2620bbe5c98,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13b0201370133012706]⟩,⟨2,0x411a860a2ddb8badd41a92c8,0x1101001210001,[.raw 2 0x177ddfd 28 0x2d3a5f392d352d30022b6423142014191612020e020d019617012702]⟩,⟨2,0x40de0dda30c62b554df8fd88,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x20e5f14cb792f32116f80cc8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x153967b9b4c28b03bc1e7f30,0x1001010110012,[.raw 2 0x1f775f7 10 0x13b0222040134020304]⟩,⟨2,0x1ee519c3ceab3b54c5fa4848,0x110201010001,[.raw 2 0x35fddfd 14 0x133022404013b01390127020308]⟩,⟨2,0x1db3b782db7c71dab00bd2d0,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x58a3f36a10175f7f3316dd0,0x102100111100,[.raw 2 0x37df55f 10 0x137012f012c06013002]⟩,⟨2,0x5ba8882cd9d2bf66656e9358,0x120100111100,[.raw 2 0x37df55f 10 0x1370133012706013002]⟩,⟨2,0x1ebd14d004775f69020ac808,0x1001010101112,[.raw 2 0x1f77757 18 0x13b0139012f0224022304030c0133022404]⟩,⟨2,0x52fb67218bccad52196228,0x112001010011,[.raw 2 0x35fddf5 12 0x12e02013b01390132020308]⟩,⟨2,0x82de54273452106b1062a68,0x1001210101110,[.raw 2 0x1f77757 14 0x13b013901270203080133022404]⟩,⟨2,0x1a8ca1b9fe785f785420ed10,0x10120101100,[.raw 2 0x3ddf75f 29 0x13202193b053a0a390a3805370535052d052c021e02190210040d1e19]⟩,⟨2,0x68ea54de779dead1c31f88,0x1011011000012,[.raw 2 0x1d75ff7 31 0x130022d390a380a370a360a320a2c042b0420041f121e081a081232034b1b]⟩,⟨2,0x159f5584d13947df95f7e5f8,0x110101000102,[.raw 2 0x35ddfdf 10 0x13402013b0222020306]⟩,⟨2,0x3e17d730fb807e7bc545d0c8,0x110101001102,[.raw 2 0x35ddf5f 10 0x134020304013b022204]⟩,⟨2,0x6f864907e6353211294c5d0,0x100100111102,[.raw 2 0x37df55f 31 0x2d390a380a370a360a320a2c042b0420041f121e081a081232034b1b013002]⟩,⟨2,0xa94089fd652067b3f381960,0x1101001011012,[.raw 2 0x177dd77 11 0x13a021932012b012a1907]⟩,⟨2,0x53d6d0bbd48f05a2de230158,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x9b9b4d6c559595c5edf4220,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x1f7e7308e988660d07727080,0x110200000111,[.raw 2 0x35fffd5 12 0x13602013b0132012c020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5689.length) := [(0x14227216d4960442a7e07e88,3,40),(0x1eb1ad953dc487f03182a690,12,43),(0x2fffe345ec2279bd7a576c,13,43),(0x7b54e218973781ad1fde228,13,45),(0x12a5068e7327c21cc2f9cf4b8,13,58),(0xddf800c0015a2e7ebef41ee8,15,57),(0x4baea72f30dcc587de87b9f0,16,36),(0x10deb28d8b1e166ac67a99f8,16,43),(0xca2cc10af54f451b7d24adc0,16,50),(0x14a019b72639110fab3df93d8,16,56),(0xdddfcb6be9e17d1213acc3c2,16,57),(0x5cb584e97bfd60f034e20e08,17,54),(0x6fbb9877d101c28b5566fa1a,17,57),(0xc38d0d390efbf1c00bbf0ab8,17,58),(0xb79e3ff1549a634f7d38a710,20,48),(0x25ef02218821e3d145b15b70,21,47),(0x9388868c15edc82dc52003d0,22,48),(0x7be3c20836e310b828e344c,24,43),(0x21b489304b6032ba6970f940,24,57),(0x34543afb89f3a8cd9f587e40,25,25),(0xf7b8d6a93f1269d70565f4a0,25,35),(0x3c53a19dd087723b53d66f28,25,44),(0x7a446175e6e9a0cf1ac9aab8,25,45),(0x20423281621900db46418e40,25,46),(0x17c8d300793733824d2f05a0,25,47),(0x77f9fa0153d3adfabd319250,25,51),(0x4af4388047f08083ab8e0be0,25,57),(0x56735ba4049ead5d7eb1a558,26,58),(0x82878bb6f8f0df4f00e9a10,29,45),(0x5f2cdb9413bca6d6c5f00b40,29,48),(0xfed131fa5674dd29c71991a0,29,52),(0xb639bfba8dcefe607e1affc8,29,59),(0x69704f7f59eb9b40cd0b8a0,30,35),(0x4e09553b3d58577106f72758,30,52),(0x3585970cd977caa6a34dae30,31,56),(0x94412b27d61cf450f66259b0,31,58),(0x50e992339a5b4e271ba23268,32,45),(0x67f2147014cec8d876028580,32,47),(0x10b7d8a304401ee2439365fd0,32,50),(0xf28c54b046321f87ffbf2b8,32,52),(0x9f239adfa6b499bfcee144a0,33,52),(0x71a16092ac98c8f64ddd2a18,33,57),(0x98340b6ac7ee12255ea31900,33,58),(0xe6d4229921c733349947458,34,43),(0x1e29000c1faef5be397e0284,35,43),(0x24da5a6e72950aaa50d92f40,36,40),(0xd27e49cb25ae001d3aa0c58,36,41),(0x27f9e7f13ae4e0a6e5c5940,38,56),(0xf8946da3e3deea9caf162b8,38,58),(0x1022b732c4489b21d3f02cec,38,59),(0x13dfe28dcce99df9a875142,40,43),(0x27e81de7576cde14aee1bd4,40,50),(0x3d1ac58dc575856683e1b54,40,56),(0xdb620ae83dd1b528072f498,41,58),(0x29a2953f38a0912e17bee0,43,43),(0x297d6ca0591aa2be7c0be9ba,43,51),(0x17d6690a6acd6e2152019e8a,43,55),(0x24d47315dd3abc2294f7357,43,57),(0x1d80d11e8b94b6f8d88df898,43,58),(0x2b7d82e57cdb383dc205a3790,44,44),(0x129382229d5a2945256d95b94,45,53),(0x1cc006953f2a58006dfc55f60,47,48),(0x19823042d0beda73ac081becc,47,52),(0x5b83947616b2b9d1312a7a28,49,56),(0xaf9f69c10de6cb1e5d18d82c,51,59),(0x15337bdfb0ec801d9f0d0ac04,53,53),(0xf23db17d32bcfcc46498be7,55,57),(0xf05acc4ab9e3ccd3402c401c,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5689

namespace W113Vega13.C08.N5690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25b4a,0x1001011210001,[.raw 2 0x1f75dfd 39 0x19639029335019634029330072b022604d82301be196e1801821732110a0e079d19013b020104]⟩,⟨2,51790,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x51f6b,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,47431,0x1021011010011,[.raw 2 0x1f75df5 23 0x3230012b02210a2002190a1802140c0d28013713013b02]⟩,⟨2,5010,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,28944,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,15742,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,69900,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,45048,0x120100111100,[.raw 2 0x37df55f 23 0x1e3b192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,59470,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,54296,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2046d,0x110100001112,[.raw 2 0x35dff57 39 0x136020304019639029335019634029330072b022604d82301be196e1801821732110a0e079d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5690.length) := [(18080,0,0),(35321,0,1),(35481,0,2),(35353,0,3),(36533,0,4),(35508,0,5),(35763,0,6),(35145,0,7),(35604,0,8),(35674,0,9),(35615,0,10),(35551,0,11),(34979,0,12),(17890,1,1),(35747,1,2),(35767,1,3),(35283,1,4),(35750,1,5),(0xd836c,1,6),(35797,1,7),(35744,1,8),(35750,1,9),(35780,1,10),(35738,1,11),(35791,1,12),(0x9db24,1,24),(0x18e62a,1,36),(0x4f9aa5,1,48),(0x12c8c4,1,52),(0x5475ce,1,57),(17935,2,2),(35468,2,3),(35611,2,4),(35723,2,5),(36283,2,6),(35272,2,7),(35780,2,8),(36051,2,9),(35901,2,10),(35428,2,11),(35250,2,12),(0x9037a,2,58),(17637,3,3),(35717,3,4),(35759,3,5),(36205,3,6),(35440,3,7),(35668,3,8),(36041,3,9),(35965,3,10),(35864,3,11),(35006,3,12),(18265,4,4),(35435,4,5),(35215,4,6),(35369,4,7),(35570,4,8),(35266,4,9),(35241,4,10),(35350,4,11),(35653,4,12),(0x2e44f2,4,58),(17863,5,5),(35628,5,6),(35798,5,7),(35710,5,8),(35653,5,9),(35667,5,10),(35680,5,11),(35818,5,12),(0x1a1853,6,6),(35665,6,7),(35848,6,8),(35550,6,9),(35456,6,10),(35086,6,11),(36451,6,12),(0x58e5e,6,29),(0x2ffeea,6,44),(0x250f3f,6,45),(0x950b3,6,47),(18004,7,7),(35583,7,8),(35799,7,9),(35921,7,10),(36268,7,11),(35444,7,12),(17851,8,8),(35772,8,9),(35689,8,10),(35528,8,11),(35673,8,12),(17777,9,9),(35504,9,10),(35345,9,11),(36269,9,12),(17791,10,10),(35506,10,11),(36213,10,12),(18020,11,11),(36212,11,12),(17276,12,12),(94923,12,43),(46244,13,43),(50957,13,48),(0x6bcae,13,57),(0x96a56,13,58),(0x2de66,14,48),(0x36491,14,54),(29464,17,43),(0x6e804,17,58),(9757,18,43),(7654,19,43),(68976,19,47),(11117,20,24),(0xab0c6,20,58),(0x21158,21,47),(0x3a1f3,24,34),(35616,24,43),(0x110ca6,24,48),(0x4bf48,24,54),(0xf15f9,24,57),(66417,24,58),(0x19e20,24,59),(21362,25,32),(0xb78bd,25,35),(10398,25,43),(0x612f4,25,48),(0x38d58,25,56),(84409,25,58),(1747,26,58),(0x325ea,29,36),(5940,29,43),(0x50b64,29,58),(0x2c17c,30,47),(0x37f06,31,47),(0x7bc53,32,47),(0x28292e,34,36),(0xb10f5,36,44),(0x1f00a5,36,56),(0x29e3ac,36,59),(1189,43,43),(26603,43,45),(0x18bbc,43,48),(7387,43,52),(6997,43,57),(57736,45,45),(77500,45,52),(0x1d364,45,53),(0x23dc8,46,47),(88411,46,52),(0xc8132,47,48),(77166,47,51),(10600,47,54),(0xf8dbb,47,58),(0x9f693,47,59),(0x1a6b6c,48,48),(0x6af32,48,57),(93977,50,53),(0x3b569,50,56),(66482,53,57),(0x5b8e6,53,59),(0x7c794,55,58),(0xa07ee,56,56),(0x722cc,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![7,0,35,8,0,-2,29,-32,14,14,1,-40,-2]),(81186,![1,0,-1,4,-1,1,1,3,1,0,-3,-1,-4]),(1095,![14,-1,15,23,-10,-3,-24,12,1,-18,-16,-15,40])]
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
theorem conclusion : AffineWireTree.Solves t5690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5690

namespace W113Vega13.C08.N5694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x125dad872320bfc2bb340,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x3dc282e7cc11a189758,0x211011000001,[.raw 2 0x3d75ffd 12 0x13c013b012c060137020104]⟩,⟨2,0x25ec563d1996179710eb0,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,0x1349b9fce685a1752fe68,0x110021000011,[.raw 2 0x35fdff5 24 0x13d02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x16a007501e42abd79b180,0x110021001011,[.raw 2 0x35fdf75 19 0x13d020304053a0536021904180211020d0a0d]⟩,⟨2,0xa0372872a5db4178d810,0x210011001011,[.raw 2 0x3df5f75 23 0x13d0203040a3905370536052e022002190418020d0f11]⟩,⟨2,0x4f4602416f916fa9eef0,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370130012e06013202]⟩,⟨2,0x44268d64ea79109a7e070,0x121001010001,[.raw 2 0x377ddfd 10 0x1330201370130012706]⟩,⟨2,0xe34af3b850476052ff08,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x1482d601c00126e606f08,0x120100111110,[.raw 2 0x37df557 10 0x137012e012706013c02]⟩,⟨2,0xd48f878d0ff0cac18880,0x11010000211,[.raw 2 0x3d77ff5 8 0x12f020137020604]⟩,⟨2,0x726dd80fc635a1fea118,0x110011001012,[.raw 2 0x35f5f77 25 0x13d02030414391434032b0219061806151014061308113713]⟩,⟨2,0x5f7d8787f7584e6aabc8,0x1121001011011,[.raw 2 0x177dd75 12 0x1370130012e020308013a02]⟩,⟨2,0xb1997c9299e32d0c4108,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370130012d06012702]⟩,⟨2,0xebbe066f16ecb73b1e08,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370130012d020108013202]⟩,⟨2,0x38b11fcec77ef4bc74340,0x210010000111,[.raw 2 0x3df7fd5 10 0x13b0201370130012c06]⟩,⟨2,0xbcd3db6b4de036bd7770,0x1012010000101,[.raw 2 0x1df7fdd 12 0x13c0137012f06012c020104]⟩,⟨2,0x12bac47fe6f0c5b224908,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370130012f06012c02]⟩,⟨2,0x9c699d4cf2ff1c76f918,0x1101001210001,[.raw 2 0x177ddfd 31 0x193d193c19391e370a33142e012b3c230c1902130c120a11020e5a1b012702]⟩,⟨2,0x201e9debf3da216f4278,0x1101001211001,[.raw 2 0x177dd7d 34 0x193d193c1939193705330531192e012b3c230c190e120c1101a0035a1b013a020104]⟩,⟨2,0x6e203146cf4f6ce40f98,0x120100110110,[.raw 2 0x37df5d7 14 0x13a0137012e020108013c020304]⟩,⟨2,0x13eb8108a32de288d100,0x110100000112,[.raw 2 0x35dffd7 21 0x13602053c05350a23021a02190417021114031411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5694.length) := [(0x1e2af9e6725dbe8c69598,1,38),(0xd51c9fab21d0c5a027e8,1,41),(0x29afd0fd6a05a107debb0,1,42),(0xb8080bf55a727312ff28,3,40),(0x39ba323b075fcd55ef610,3,41),(0x1e5e3d16dd431bb1a52130,6,29),(0x9d73fefa1952d978409c,13,43),(0x4dcb827a87cd618c97f78,13,47),(0x363111be78a1b35517688,13,54),(0x19ee0cab2b59dd6725510,14,47),(0x5b163272e8f5b2eb96a80,15,61),(0x175ca809487d327a8e38b0,16,36),(0x5d4a9a81e1c1658ee56e,16,43),(0x703ed08d23f2f1eb00ef0,16,61),(0x3e44644014bd1e9d1aea,19,43),(0x48ecea310813d1f92e030,19,57),(0x3a5f7b9c719823ef5e0,20,43),(0xc9869373dda7e961c08,21,60),(0xa2cc43720566f557df7e0,22,36),(0x3de8ab1fc29c24dc73860,22,60),(0x4871790deeb27b01d6e8,22,61),(0x23353de9eac91eeb11b0,23,35),(0x3076641ae531a1efc35a,23,43),(0x1829fdc7af9f7f6534450,23,57),(0x9d79c274cebd2fa88716,24,43),(0x59cb024fa062132ec2dc0,24,47),(0x1b5350eb3009b5ef75268,24,57),(0x3e4357a9e5bd61605f040,25,29),(0x16ecd1e7f5e124b871dd30,25,35),(0x2c7b4b981dd2861175950,25,54),(0x1debf7e4a96de76080508,25,57),(0x309b20b2c29fb4f0c9788,25,58),(0x86fae3a6e414cacd9860,28,48),(0x446d5d84ebe938fe5168,29,43),(0x55a398186787fca0768,29,44),(0x548a8fbac3c7f5a598698,29,45),(0x4f3573d39be72e9d07d58,29,52),(0x90459ef3862be11ccdb0,31,35),(0x404895d4bbd885d78f36,31,43),(0x1d360b60a170fd3070900,31,61),(0x5f1f05668ffcafe9991a0,32,35),(0x6a6888b5c3f96de44f800,32,52),(0xe85aa377c4b5d010bc98,32,54),(0x6a2963e8499e79e3c3da0,32,61),(0xd8967660b251b8281ff10,33,35),(0x3231ee2c8a9caf91cfaa8,33,61),(0x2af55a5b22f5f478d8bc0,35,52),(0xebe2dc3ae9c5df303fed0,36,57),(0x708f8d72986075bcfcd,40,43),(0x283dac0a03ec92b5144c,40,61),(0xd13871d00a83c0f9554,41,43),(0x3a87ff49d628c3c7f3d0,41,57),(0x67dc71b3f65d5227edbc,41,61),(0x13868294259e79cfb2b84,42,48),(0x37fa736254a34fa415d8,42,61),(0x4ec316786caebd10e87e,43,44),(0x37bc3a4fa1ffbeba15c5,43,45),(0x9515fd265dbfa26cf32,43,56),(0x8bc8803a0b41448cf3ee0,44,44),(0x190f206ea1a98daa8b9f4,44,52),(0x64306af4790bd18ec7c8,45,46),(0x6235d21b2af6b03ebec90,50,50),(0x80e0b2d0dfe4106f6ee00,50,58),(0xc37ce0c5d5c39d0705300,55,55),(0xab817885d73d499fefc08,55,57),(0x1ac0e8afcf79645daf4dc,56,56),(0x90568fea7b1f2e8cf466c,56,59),(0xdfb01ae9e05b85b2853c8,58,58),(0x34166eed40aa5bbacebd8,59,61),(0x71830855c5bd5303d7ac4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5694

namespace W113Vega13.C08.N5696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x12b0301421b58d6c046028,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d02013b0130012c06]⟩,⟨2,0x1cb54431a2d97e3ab6fe14,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020604013d02]⟩,⟨2,0x29cc9db6be826889de8adc,0x1001010110002,[.raw 2 0x1f775ff 31 0x233e053c0f3b0f3a05390a350f2d0c1908180610040d321701340203020106]⟩,⟨2,0x1a93c6dffe22b895b9ab18,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x4d0b43f60750d8dc099e4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13702013b0130012c06]⟩,⟨2,0x493b890309660e6aa596c,0x102100111100,[.raw 2 0x37df55f 10 0x137012f012c06013002]⟩,⟨2,0x5f8f12fe7e4c1005d1d00,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13d02013b020604]⟩,⟨2,0x2164ace1f9121c9c672ce8,0x120100111100,[.raw 2 0x37df55f 17 0x53e053b0420021d021802100a0d013002]⟩,⟨2,0x68d8b1d0c3ca38d56925c,0x112011000001,[.raw 2 0x35f5ffd 12 0x13c013b012c06013d020104]⟩,⟨2,0x17e716a069440e49070df4,0x110010000211,[.raw 2 0x35f7ff5 8 0x13b02013d020604]⟩,⟨2,0x2a2213f380787416c1b4e4,0x1021011000001,[.raw 2 0x1f75ffd 10 0x13c020137012e012706]⟩,⟨2,0x25c114361b0391b8d6e9c8,0x10110200110,[.raw 2 0x3dd7fd7 21 0x13a020104013e0131012d012c0223020c0206020f]⟩,⟨2,0x5de919b558fb32ff15404,0x120100111110,[.raw 2 0x37df557 10 0x137012e012706013c02]⟩,⟨2,0xa07bc518eb07351f741a8,0x2100100111110,[.raw 2 0x37df557 8 0x137020104013c02]⟩,⟨2,0x919566fb555878e66ec30,0x1002100111110,[.raw 2 0x1fdf557 12 0x13d020104013c013b012c06]⟩,⟨2,0xff7eddc3fe5cf629d2f50,0x121001010001,[.raw 2 0x377ddfd 8 0x133020127020c04]⟩,⟨2,0x2ef1224b1db220576da4,0x110011020011,[.raw 2 0x35f5ff5 8 0x135020104013d02]⟩,⟨2,0x65e9604209c1efd543134,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x27b93c4241a25b37be7258,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0xa5defa73767f025e3a874,0x110010000112,[.raw 2 0x35f7fd7 25 0x13b020a3e05340530052c0a24022102190217021402110f15]⟩,⟨2,0x1968a08bf0f04f06c2404,0x1210010000101,[.raw 2 0x1df7fdd 12 0x13c013b013706012c020104]⟩,⟨2,0x184473470b6aeae04c90c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,0x306654c7924c297c1c2050,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x6c557282236f96034f35c,0x1011011000002,[.raw 2 0x1d75fff 27 0x13c020a3e14371e36142c012b041f0a1e0a1a0219021314012d17]⟩,⟨2,0x31bbb3545cefcf3f8ed00,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x232564a3a52a8487e9e04,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x6b9bf441c7604cde878a8,0x121001011001,[.raw 2 0x377dd7d 12 0x133020304013a020c020106]⟩,⟨2,0x8bfc22d54c1132577d84,0x210011010001,[.raw 2 0x3df5dfd 10 0x1350201390203020106]⟩,⟨2,0x442e55edcdade5aa96714,0x1020110100100,[.raw 2 0x1fd77df 10 0x13a020c04012e020304]⟩,⟨2,0x3ae109688ca1b3c808830,0x1020110100110,[.raw 2 0x1fd77d7 12 0x13a020c0201060133020304]⟩,⟨2,0xf7cc1ae7e2dd5482c194,0x1020110101110,[.raw 2 0x1fd7757 8 0x127020c04013302]⟩,⟨2,0xe96a1b9bc6a435016de14,0x1001000111002,[.raw 2 0x1f7f57f 27 0x13e020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x2161a750f90ad7ab03ac8,0x110101000102,[.raw 2 0x35ddfdf 19 0x13402053e0538021d0419021802100a030a0f]⟩,⟨2,0x77bf972858dd28588818c,0x1001000211011,[.raw 2 0x1f7fd75 26 0x13e0201047d3a19397d351934042a01263c1e0a192811029313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5696.length) := [(0xb655809a6afbadbf7ee3c,1,38),(0x64fd9490ce9c84f21f3c8,1,42),(0x14f4d5c8e8c47182a3ff54,13,47),(0x7268826318659e9f5c9c8,13,51),(0x1fed91e11ff2506b4c9480,13,60),(0x25952dbe8b2634f50e9430,13,62),(0x25148e5ea874a7288afe7c,14,48),(0x3d3ee5f07c51308f9e98c,16,16),(0x10087c1922e2b2c69280de,16,43),(0x16097242821329a6aeafb8,16,50),(0x4c267985123ce951184430,16,55),(0xe26c7ee5ce07165055344,17,17),(0x315d8131d29de9bb17168,17,29),(0x5906b893708b47919615b0,17,45),(0x81bd244c370dfeeec17a0,17,57),(0x9ddcff848e1894e490550,20,24),(0x8df1ca3db28c05e4a28a18,22,36),(0x15d83778e1b38818058628,22,53),(0x5f2930c6e26d28a663e70c,23,62),(0x50006259a379de17c2e60,24,29),(0x44d50b08659ed2cccf0cd0,24,54),(0x2fd4255cdde3c8fa19aba8,24,57),(0x971daa9be00bc330539c30,24,62),(0xda9822ae6381f60d76908,25,25),(0x4a2d8efe3896343aa11c0,25,29),(0x42afe95669b57b45a6121c,25,44),(0x7b68b1be3fb3c382ae0c80,25,47),(0x45042a937c59e299633a2c,25,58),(0xb0001af231f83ebe9b4be8,25,62),(0x4f2ef7ac037034b873def8,28,36),(0x1781c7bac02ecfafd4dc38,29,33),(0x9dac07883de2caaad3a0,29,38),(0x515eef480defc48328b10,29,43),(0x54ccc220b9573f94d16da0,29,45),(0xd3b343d8ccfb41c5ee188,29,60),(0x5372d3984052a35625e7c0,30,39),(0x6ba0fe79310ae8a7ef8814,30,58),(0x1535af213b3f65c59b3d5c,31,54),(0x4bfc2275dd094246494e28,31,56),(0x49b3f38f93cf796eddf830,32,36),(0xdea7ffa9f6ff88b73fcd2c,32,44),(0x5c1d5d232a5a70c288160,32,53),(0x179db49d8b448ca9bda24c,36,43),(0x91430e449ab328970195c,38,62),(0x47af03153c3472a7ab39,40,43),(0x851a3be9d0ed7baa672,41,43),(0x1cb5d6409b005fc366b50f,43,44),(0xb3e643a934b377ac83b6,43,48),(0x115ebf25737443deb79770,43,53),(0xcfe5d43020ce993f8af20,43,59),(0x1a4e85e19985f1fc458d9,43,60),(0xd4a336c821501411c1bca,43,62),(0xc742d25fac9cff35b7cb8a,47,60),(0x22e479a868b73a46741002,49,49),(0xcb4d6307692294e87eec08,50,50),(0x83d40773848f33f21b0393,55,55),(0x8af90e1bdcde700a04414a,58,58),(0x3065baaf155a2f7acceafc,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5696

namespace W113Vega13.C08.N5698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xa9d4756af4a0b12909d2bc2,0x1001011210001,[.raw 2 0x1f75dfd 42 0x2933c02ac3904bf350c2b022604a6230a1a02de19641801f01778156e110dd619013f01390127020308]⟩,⟨2,0x2a515edc4b652b6a368a114,0x110011000211,[.raw 2 0x35f5ff5 8 0x13b020604013d02]⟩,⟨2,0x1167c108e49413d2c2e4e8a,0x112011000011,[.raw 2 0x35f5ff5 10 0x13b0130012c06013d02]⟩,⟨2,0x72c27f8f3964712e065262,0x1121001010011,[.raw 2 0x177ddf5 25 0x143f0a3d053905310a30052e021402120211040d1915013202]⟩,⟨2,0x1d5b32e337aeb6efd7363a6,0x1101001210001,[.raw 2 0x177ddfd 32 0x283f143c3c3914350f330f31012b5a2316191a121011020e020d01911b012702]⟩,⟨2,0x97c816e48214eb22d493218,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x2833903a7ff4f7e6368273a,0x110010000112,[.raw 2 0x35f7fd7 29 0x13b02053f0f3d053c0536053405320530052c0a24061904121e031419]⟩,⟨2,0x654203928991b6571a7ff5a,0x110020000111,[.raw 2 0x35fffd5 27 0x13b020a3f0a3c0a300f2c1424021e04190a180211021014031917]⟩,⟨2,0x14e413572d829518daef56,0x110001020011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x49d4f59e90fae1833a54da2,0x110001021011,[.raw 2 0x35fdf75 35 0x13f02030403a93e039039212b022910260a1a01961901b4180a1501a0140a1106d217]⟩,⟨2,0x4b00c5f381ff1d41ab8a774,0x1021011010011,[.raw 2 0x1f75df5 29 0x193f3230012b01260a210a190a180a140a0d4b13013f01390132020308]⟩,⟨2,0x1abcc0a0794d009ad0625b0a,0x210001010011,[.raw 2 0x3dfddf5 23 0x13f02053c0a39053805310a2c021f0219041802100f13]⟩,⟨2,0x69515950f8ecf04ed775dc6,0x120100110100,[.raw 2 0x37df5df 29 0x1e3f1e3a1e39192e012b0c20021d021a0a180a10020f3c170130020304]⟩,⟨2,0xde50dee65adc5f5114c29c,0x102100110100,[.raw 2 0x37df5df 31 0x643f0a3b6e39322f372c022b0420141e041d021a02192c1873190130020304]⟩,⟨2,0x22a7ead59370b47d736edf0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x327aed62a74bc35cf530de4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d02013b0130012c06]⟩,⟨2,0x817b2aa3dd5f1312c1eb0a2,0x110100000112,[.raw 2 0x35dffd7 21 0x13602053c05350a23021a02190417021114031411]⟩,⟨2,0x1c1c45c014b60a0a786c094,0x110100001112,[.raw 2 0x35dff57 38 0x13602030402933c02ac3904bf350c2b022604a6230a1a02de19641801f01778156e110dd619]⟩,⟨2,0x7f8e68f172281119e5b55d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13d02013b020604]⟩,⟨2,0x65b85d0d7d3087f5dbcc08a,0x110200000111,[.raw 2 0x35fffd5 27 0x136020a3f0a3c0a300f2c1424021e04190a180211021014031917]⟩,⟨2,0x2f35644920efb8aa7804d78,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x9a55d6440056178745842e8,0x110100200100,[.raw 2 0x35dffdf 35 0x13f013901320601281421141e141a5c190a170a160a140a120a11140d02e80301ff19]⟩,⟨2,0x562abfc5313725014d73b72,0x10110200110,[.raw 2 0x3dd7fd7 31 0x13a0201041e3f1e3c19391e311e2c012b3c23021a0a190e120c1164035a19]⟩,⟨2,0x2c131c66a4b52f9d61ae8c2,0x101101010002,[.raw 2 0x375ddff 19 0x12d02013d01310130012f042404230203020f]⟩,⟨2,0x139848c666757b7fa6a5ca2,0x101101011002,[.raw 2 0x375dd7f 14 0x12d020304012f02240223020c08]⟩,⟨2,0x22afe6816e9aab6bc9d0a2e,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x40cfa09c68fae72c53e6d8,0x1120101000001,[.raw 2 0x17ddffd 35 0x13f013c0139022402030a693f372f192c01263c230a1e081a221814143c030a015017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5698.length) := [(0x8d8830d24a803712f9e0b74,1,42),(0x56c9ea7e7440efa2d7c636a,3,38),(0x503e2ba5fa63183e1d2b72e,3,40),(0x10773188ccf1c27dcb3f2a4e,3,41),(0xe996327b7efe936d93ad314,13,60),(0x9066f17a5a09f7f66d9b28,14,14),(0xaa77bffbb667f2b3debcb20,14,56),(0x303105b51a7c9be9b8397b0,15,57),(0x2b385a6fae8aafa6eeee7d6,16,43),(0x1d1066857468bb1de0800e44,16,54),(0x27ae33430db39c88ca5e8ab0,16,56),(0x4a2ff5bea484123f9bec768,16,59),(0x8a8586044c59c1082f30b54,17,17),(0x624f3acf25a7850b53e6caa,17,57),(0x90ed95b8cefb836d1d55136,20,58),(0x39cf51f74ca8467ecd3d98,22,24),(0x14146add1bfd8a7a277d784,22,25),(0xcf96272d7704bcbab47a942,22,60),(0x6aca871dd1375c6cbcddfdc,24,24),(0x4dfebe02f3b25f639e61a0c,24,50),(0x1177fdf0f301d87f72cc4db8,25,25),(0x1a38189c22f2a68984d42f8,25,40),(0x1c8abdcc52a5001236f80ae,25,43),(0x4e4a4849065ce0ad5152b40,25,47),(0xa2a8e2092522b2b7bcd2334,25,60),(0x1aafbf0ece61643e01fefca2,26,57),(0x4814787cabbc7714d6f0002,26,60),(0x7e5f20a9af0bd0dc5de3ae,27,48),(0x1aaf0b79b962ed7481795a60,27,60),(0x2a8d10400a4cfda9e53159c,28,36),(0x349260605d5ac855ae6660a,28,45),(0x19718b285e6f17251a33a4c,29,31),(0x701c5519b66c1058bda14c0,29,45),(0xb5a34207917970d27b90d6e,29,52),(0xadbbbfc5600b9a64f4d51f8,30,58),(0xda45413eaccec7df6453c1a,32,44),(0x15fbb762a25c1b9355be6b7a,32,62),(0xcd5b36ab871a809496d5f40,33,57),(0x4486fae536d77c499dee8b4,36,38),(0x34c1ad91956a56da123eab2,36,40),(0x6c60bc11f88e62e6ec3b6f7,38,57),(0x87a29ee5d2c795d81b546,38,63),(0x66076080724d7c8387e7c,40,43),(0x1c36a9fe2e6c234351875ee,40,50),(0x306eee100dea94816a0c9ac,40,60),(0x29da68906d23b78f4774c4f,40,63),(0x64d799f92408cbe2252c4a,41,47),(0x1b6ae0bf4bf8a154f779137,41,50),(0x15d3f4b050273850a652d25,41,52),(0xdd4a39edec02cc6239e3f7,41,54),(0x9000c120e91f85d44403916,41,57),(0x22ac9d5cb107c42b4ef6ad,41,60),(0x1cb690ee63b683078b5a37f,42,56),(0xca6912f3a87cf6c23f1e07,42,57),(0x2c37ccbbbfaa33505b9ff26,42,62),(0x51a4c88cea9d75a1fa86cf5,42,63),(0x26b8a3c1cabfc6f7e01e7,43,43),(0x37432bec89aa8e63fb48d14,43,44),(0x77c7d618cc93e9f2d998b49,43,45),(0x10c3da70785545e99ae5388,43,49),(0x345c1e72ab8fa9a40076bf6,43,53),(0x3b1f2e93965b5f7525a2b3b,43,55),(0x22c14ecf6c3b857ef912e29,43,60),(0x11a3929ab2927a84dce335f2,49,49),(0x1ebb14f3c456f332e1ae5a1f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5698

namespace W113Vega13.C08.N5699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,40836,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,4656,0x211011000011,[.raw 2 0x3d75ff5 10 0x13b0130012c06013702]⟩,⟨2,28935,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1300201370132012e06]⟩,⟨2,15212,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,93477,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,43074,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13702013b0130012c06]⟩,⟨2,54008,0x1021011000001,[.raw 2 0x1f75ffd 10 0x13c020137012e012706]⟩,⟨2,47258,0x120100111110,[.raw 2 0x37df557 10 0x137012e012706013c02]⟩,⟨2,79927,0x110201010001,[.raw 2 0x35fddfd 10 0x133022404013f020104]⟩,⟨2,20996,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013f02]⟩,⟨2,11442,0x20110101110,[.raw 2 0x3fd7757 10 0x12702013c0137012e06]⟩,⟨2,35172,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13a02012d0223020c020302010a]⟩,⟨2,51688,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13a020104012d0223020c020308]⟩,⟨2,0x2e01a,0x110010000211,[.raw 2 0x35f7ff5 8 0x13b02013d020604]⟩,⟨2,25105,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d02013b0130012c06]⟩,⟨2,75305,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,330,0x1001101111200,[.raw 2 0x1f5d57f 8 0x13d020604013b02]⟩,⟨2,82998,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,12799,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,88336,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5699.length) := [(1671,0,0),(2840,0,1),(2762,0,2),(2839,0,3),(3390,0,4),(2773,0,5),(2699,0,6),(2810,0,7),(2391,0,8),(2920,0,9),(2581,0,10),(2921,0,11),(2842,0,12),(1413,1,1),(2880,1,2),(2937,1,3),(2910,1,4),(2931,1,5),(2879,1,6),(2838,1,7),(2957,1,8),(2880,1,9),(2841,1,10),(2903,1,11),(2892,1,12),(0x7db5a,1,21),(0x924a3,1,49),(0x4bff8,1,54),(0x96fdd,1,55),(0xe4997,1,63),(1423,2,2),(2853,2,3),(2100,2,4),(2543,2,5),(3221,2,6),(3202,2,7),(2841,2,8),(3238,2,9),(3303,2,10),(2749,2,11),(3386,2,12),(1430,3,3),(2817,3,4),(2876,3,5),(2902,3,6),(2893,3,7),(2884,3,8),(2919,3,9),(2876,3,10),(2900,3,11),(2881,3,12),(9108,3,15),(6638,3,40),(77946,3,41),(72659,3,43),(0x220759,3,46),(0x10d1f9,3,49),(0x4dab3,3,50),(0x1979be,3,53),(0xc2729,3,59),(1696,4,4),(2783,4,5),(3503,4,6),(3302,4,7),(1279,4,8),(4236,4,9),(2493,4,10),(2317,4,11),(3284,4,12),(1532,5,5),(3169,5,6),(3119,5,7),(2516,5,8),(3461,5,9),(2876,5,10),(2432,5,11),(3097,5,12),(1271,6,6),(2365,6,7),(3459,6,8),(1987,6,9),(2658,6,10),(3354,6,11),(1971,6,12),(0xbada7,6,35),(0x18325c,6,44),(0x8d8d3,6,59),(1287,7,7),(3451,7,8),(2006,7,9),(2755,7,10),(3157,7,11),(2146,7,12),(1577,8,8),(3499,8,9),(3686,8,10),(2468,8,11),(3907,8,12),(862,9,9),(2091,9,10),(3485,9,11),(1798,9,12),(1638,10,10),(3112,10,11),(2445,10,12),(1475,11,11),(3521,11,12),(97642,11,43),(1337,12,12),(67862,16,25),(46804,16,43),(0x56f16,20,36),(15812,25,43),(0x68e80,25,46),(0x5abdd,25,51),(36793,25,55),(57543,32,56),(0x50154,33,44),(0x48ef90,35,36),(0x6ac53,35,47),(71560,35,52),(0x5e93e,35,56),(0x31dc9,35,58),(0xabbc3,35,59),(0x159747,35,60),(45102,35,62),(0x1ffd7,36,43),(0xe82f2,36,46),(0x7e98f,36,47),(26734,39,39),(4787,43,44),(59073,43,45),(40422,43,48),(2664,43,53),(17332,43,56),(0x1e94f,43,60),(0xb5204,44,52),(0x1de74,44,55),(25939,44,59),(49629,44,60),(0x6e234,45,51),(0x58504,45,55),(0x5f624,46,52),(0xacd18,46,54),(0xe73f2,47,48),(0x2bf8d,47,56),(0xd151b,48,62),(0x61d18,50,50),(26775,51,60),(0x23a0a,52,56),(0x42702,52,59),(0x130bce,53,54),(0x3681e,54,56),(0x5229e,54,62),(47021,57,61),(0x37fff,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(928,![31,0,2,0,-12,-10,11,-40,-8,4,-3,31,12]),(780,![31,0,-4,0,27,-7,-18,14,-40,-8,-7,2,-23]),(1402,![18,0,5,0,-1,-18,-17,-13,1,0,-16,23,40]),(530,![2,0,6,0,4,-29,34,-4,-14,-1,7,40,-22]),(4379,![11,0,-16,0,40,12,4,-8,-27,19,-28,-4,-5]),(2759,![1,0,-16,0,-27,-12,27,22,-26,40,14,-19,31])]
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
theorem conclusion : AffineWireTree.Solves t5699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5699

namespace W113Vega13.C08.N5701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,48077,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370130012e06]⟩,⟨2,82845,0x1121001010001,[.raw 2 0x177ddfd 10 0x1370133013006012702]⟩,⟨2,17254,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370130012e06013202]⟩,⟨2,96028,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,5259,0x120100111100,[.raw 2 0x37df55f 29 0x1e3c05390538193741331932052c022b14200218101412106e19013002]⟩,⟨2,51839,0x100102111100,[.raw 2 0x37df55f 10 0x13d013b012c06013002]⟩,⟨2,55870,0x1012011000011,[.raw 2 0x1df5ff5 29 0x130021e3c1e3919381433142f2d2c012b04200c18061406110a035519]⟩,⟨2,78406,0x120100110100,[.raw 2 0x37df5df 12 0x13a0137012e060130020304]⟩,⟨2,35520,0x10110200100,[.raw 2 0x3dd7fdf 16 0x13a0201370130012d0223020302010c]⟩,⟨2,5805,0x1020110100100,[.raw 2 0x1fd77df 12 0x13a0137013006012e020304]⟩,⟨2,63628,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132013006012e02]⟩,⟨2,0x25642,0x110010000211,[.raw 2 0x35f7ff5 21 0x13b020f3d0530052f052c021d0218021604111411]⟩,⟨2,4709,0x1211011000001,[.raw 2 0x1d75ffd 12 0x13901350130020308013c02]⟩,⟨2,3004,0x1020110100110,[.raw 2 0x1fd77d7 14 0x13a013701300201080133020304]⟩,⟨2,76646,0x110101010002,[.raw 2 0x35dddff 27 0x133022404053d0f390a38053605320530052f021a081932031415]⟩,⟨2,35616,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370130012d022308012702]⟩,⟨2,57648,0x1101001210011,[.raw 2 0x177ddf5 14 0x1370130012d022302010a013202]⟩,⟨2,0x1e04d,0x210010000111,[.raw 2 0x3df7fd5 10 0x13b0201370130012c06]⟩,⟨2,5735,0x1001010101112,[.raw 2 0x1f77757 27 0x53d0f390a38053605320530052f021a0819320314150133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5701.length) := [(4362,0,0),(8714,0,1),(8703,0,2),(8769,0,3),(8780,0,4),(8812,0,5),(8703,0,6),(8700,0,7),(8800,0,8),(8769,0,9),(8744,0,10),(8688,0,11),(8754,0,12),(4383,1,1),(8783,1,2),(8757,1,3),(8740,1,4),(8761,1,5),(8753,1,6),(8754,1,7),(8765,1,8),(8743,1,9),(8786,1,10),(8766,1,11),(8758,1,12),(0x139b5d,1,48),(0x1183e2,1,57),(42073,1,60),(4837,2,2),(8748,2,3),(8429,2,4),(8678,2,5),(9858,2,6),(8859,2,7),(8174,2,8),(8706,2,9),(8165,2,10),(9129,2,11),(8667,2,12),(4372,3,3),(8757,3,4),(8758,3,5),(8752,3,6),(8777,3,7),(8726,3,8),(8756,3,9),(8751,3,10),(8755,3,11),(8803,3,12),(0x82362,3,29),(60643,3,41),(5121,3,43),(0x915ef,3,45),(0x4c19b,3,49),(0x237b1,3,51),(0x651a1,3,57),(4483,4,4),(8626,4,5),(8551,4,6),(8652,4,7),(8998,4,8),(8683,4,9),(8976,4,10),(8664,4,11),(8620,4,12),(4491,5,5),(8414,5,6),(8839,5,7),(8718,5,8),(8879,5,9),(8653,5,10),(8577,5,11),(8936,5,12),(5201,6,6),(8777,6,7),(8082,6,8),(8564,6,9),(8175,6,10),(9363,6,11),(8429,6,12),(0x7377b,6,59),(4399,7,7),(8707,7,8),(8819,7,9),(8690,7,10),(8758,7,11),(8832,7,12),(4553,8,8),(8763,8,9),(9133,8,10),(8569,8,11),(8828,8,12),(4378,9,9),(8755,9,10),(8681,9,11),(8823,9,12),(4637,10,10),(8592,10,11),(8758,10,12),(4527,11,11),(8632,11,12),(4431,12,12),(10967,12,45),(1675,13,43),(764,13,54),(0x5bbae,14,48),(0x61302,14,60),(43608,16,43),(455,16,47),(0x28829,16,54),(0x2fb8b,16,60),(0x42ea9,16,61),(97276,17,60),(0x198a0,19,60),(89266,20,48),(8368,20,60),(0x27ae0,20,61),(0x4ec8e,24,35),(42492,25,43),(70198,25,46),(10772,25,47),(1019,25,48),(14673,25,54),(23190,25,60),(6372,30,30),(0x22131,30,35),(17725,30,47),(0x774d4,30,48),(75758,30,58),(0x74c85,30,60),(0x2e06a,31,35),(2115,35,61),(42741,36,43),(0x201a7a,36,44),(0x3bd8d,36,47),(0x95a78,36,51),(0x1ce8b3,36,54),(18926,43,45),(21030,43,55),(22808,43,56),(0xbe3e7,44,47),(0x990c3,44,56),(61567,44,59),(0x108b32,44,60),(0x1f25e9,44,61),(0x2d6f5,45,45),(0x1d9d05,45,46),(13268,45,49),(0xb53e5,45,51),(0x8eb56,45,55),(0x4b27c,47,48),(0x1cba4,51,56),(0x3645f,53,54),(0x2edec,54,56),(0xec3ff,56,56),(0x2f02f,57,57),(0x38530,57,60),(74147,57,61),(0xa17ce,58,58),(0x726ea,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(573,![2,0,-30,0,8,5,-40,-2,18,3,18,-14,6]),(0x295a5,![0,0,1,0,1,-2,-1,-1,0,0,-1,1,4]),(351,![5,0,-16,0,33,-40,22,-13,9,-13,29,15,-28])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5701

namespace W113Vega13.C08.N5702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2c59d,0x1012011000011,[.raw 2 0x1df5ff5 29 0x130021e3c1e3919381433142f2d2c012b04200c18061406110a035519]⟩,⟨2,8606,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x1b153,0x1001010110012,[.raw 2 0x1f775f7 24 0x1963d019637062b01290a1a78193c1402c50f0134020304]⟩,⟨2,61347,0x1001010111012,[.raw 2 0x1f77577 29 0x413d3c37052c032b041a36191c1402120410020d028e03019117013402]⟩,⟨2,462,0x100100111102,[.raw 2 0x37df55f 28 0x3c3c553937383c320a2b0a230e1f1e1e0a162212161101c817013002]⟩,⟨2,0x22de2,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,61297,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370130012e06]⟩,⟨2,15377,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1320201370130012d022302010a]⟩,⟨2,29442,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201370132013006]⟩,⟨2,94350,0x1121001010011,[.raw 2 0x177ddf5 10 0x1370130012e06013202]⟩,⟨2,10889,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370130012d022308012702]⟩,⟨2,37872,0x1101001210011,[.raw 2 0x177ddf5 14 0x1370130012d022302010a013202]⟩,⟨2,21257,0x120100110100,[.raw 2 0x37df5df 12 0x13a0137012e060130020304]⟩,⟨2,5368,0x110101000102,[.raw 2 0x35ddfdf 29 0x13402413d3c37052c032b041a36191c1402120410020d028e03019117]⟩,⟨2,16285,0x110101001102,[.raw 2 0x35ddf5f 24 0x13402030401963d019637062b01290a1a78193c1402c50f]⟩,⟨2,0x2bbde,0x210010000111,[.raw 2 0x3df7fd5 10 0x13b0201370130012c06]⟩,⟨2,22873,0x100100110102,[.raw 2 0x37df5df 32 0x323c03c239282b042a01260a1f01b41e0a1c0a1a0a110a0f048d170130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5702.length) := [(6062,0,0),(12040,0,1),(12340,0,2),(12119,0,3),(11984,0,4),(12235,0,5),(12034,0,6),(12611,0,7),(11852,0,8),(12228,0,9),(12193,0,10),(12115,0,11),(11908,0,12),(5950,1,1),(12419,1,2),(0x42f680,1,3),(11744,1,4),(12255,1,5),(11854,1,6),(12827,1,7),(11777,1,8),(12294,1,9),(12302,1,10),(12214,1,11),(11666,1,12),(0xd6c60,1,45),(0x8e03e,1,56),(0x38970a,1,57),(5763,2,2),(12194,2,3),(12578,2,4),(12410,2,5),(12134,2,6),(11613,2,7),(12585,2,8),(11878,2,9),(12172,2,10),(12191,2,11),(12766,2,12),(6107,3,3),(12113,3,4),(12175,3,5),(12187,3,6),(12174,3,7),(12218,3,8),(12193,3,9),(12178,3,10),(12229,3,11),(12153,3,12),(0x85267,3,15),(0x33442,3,16),(0x84d10,3,23),(0x11e577,3,24),(0x718e3,3,29),(0x6da99,3,33),(0x7f64c,3,39),(5803,4,4),(12349,4,5),(11712,4,6),(13197,4,7),(11541,4,8),(12317,4,9),(12253,4,10),(12157,4,11),(11452,4,12),(5965,5,5),(12513,5,6),(11826,5,7),(12389,5,8),(12258,5,9),(12067,5,10),(12183,5,11),(12213,5,12),(5735,6,6),(13005,6,7),(11684,6,8),(12138,6,9),(12425,6,10),(12137,6,11),(11644,6,12),(0x471c6,6,29),(0x1e8f7,6,54),(0x135763,6,61),(5320,7,7),(13080,7,8),(11990,7,9),(11936,7,10),(12140,7,11),(13295,7,12),(5880,8,8),(12267,8,9),(12310,8,10),(12275,8,11),(11459,8,12),(6048,9,9),(12216,9,10),(12158,9,11),(12437,9,12),(6068,10,10),(12223,10,11),(12309,10,12),(6107,11,11),(12185,11,12),(5604,12,12),(0x2d46f,12,43),(0x5b992,12,57),(0x7561c,12,61),(51230,16,25),(0x704e4,17,45),(12721,19,48),(0x3338d,20,25),(0xe6698,24,35),(0x6bf33,24,36),(22683,24,43),(0x465e5,24,54),(0xaba71,24,57),(84067,24,61),(10765,25,29),(0xa24dd,25,35),(28150,25,43),(0x62876,25,44),(2665,25,48),(25909,25,61),(0x3ba1d,26,48),(98065,27,48),(51704,29,45),(26929,30,50),(9019,31,54),(0x5df58,31,60),(83950,32,44),(75620,32,45),(0xd1028,35,36),(0xc79bb,36,39),(73448,36,43),(0xb243f,36,47),(0xf50b2,36,50),(0x611ef,36,56),(0x1092bb,36,57),(0xd2b35,36,61),(88974,39,61),(69556,43,44),(36347,43,53),(7034,43,55),(58827,43,61),(0x56cd5,44,47),(0x5b8a9,45,46),(0x5b805,45,54),(0x538cc,45,57),(0x35b11,45,60),(0x15674a,47,48),(0x6c250,48,54),(0x921da,49,61),(28352,50,61),(0x1fc8c,52,60),(0xe69a5,53,54),(24575,53,60),(0x78a9b,56,60),(0x12ce78,57,60),(0x6de55,58,58),(38582,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18371,![0,0,4,0,0,-3,3,-1,0,2,-1,0,-1]),(253,![5,-1,-40,0,4,28,-33,9,-4,-18,10,-3,12]),(84310,![1,0,1,0,-1,-3,-3,1,0,0,-2,3,4]),(2070,![11,17,-17,0,27,-6,20,-40,23,-6,-6,-1,31])]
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
theorem conclusion : AffineWireTree.Solves t5702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5702

namespace W113Vega13.C08.N5703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x293aea,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1300201370133012706]⟩,⟨2,0x47053d0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x9aedb2a,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x5773e1b,0x120100111100,[.raw 2 0x37df55f 10 0x1370133012706013002]⟩,⟨2,0x8606fc,0x110011020001,[.raw 2 0x35f5ffd 12 0x13502013b0137012f020108]⟩,⟨2,0x15659b5,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x2c219df,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x2f467a,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x9f7f328,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x2385bff,0x210010001111,[.raw 2 0x3df7f55 12 0x13802013b01390135020108]⟩,⟨2,0xfb22867,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013b02]⟩,⟨2,0x507c0f0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xc24ec5,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,0x2666c,0x1001101110002,[.raw 2 0x1f5d5ff 11 0x193b012b012a1907013802]⟩,⟨2,0x15e734b,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5703.length) := [(0x5dae0,0,0),(0xbb7df,0,1),(0xbb899,0,2),(0xbb4c7,0,3),(0xbb5b0,0,4),(0xbb8af,0,5),(0xbb79f,0,6),(0xbb795,0,7),(0xbb974,0,8),(0xbb539,0,9),(0xbb8fe,0,10),(0xbb74b,0,11),(0xbb471,0,12),(0x5dbaf,1,1),(0xbb72f,1,2),(0xbb6ee,1,3),(0xbb7c5,1,4),(0xbb717,1,5),(0xbb765,1,6),(0xbb720,1,7),(0xbb730,1,8),(0xbb766,1,9),(0xbb746,1,10),(0xbb750,1,11),(0xbb72c,1,12),(0x1b390bc7,1,14),(0x228beb6,1,15),(0x79ac8f3,1,22),(0x16450485,1,25),(0x59b6210,1,37),(0x2aee2f5a,1,49),(0xd14953e,1,53),(0x47bb3bd0,1,57),(0x5db90,2,2),(0xbb828,2,3),(0xbb865,2,4),(0xbb6f6,2,5),(0xbb65d,2,6),(0xbb6d0,2,7),(0xbb6ad,2,8),(0xbb878,2,9),(0xbb5bb,2,10),(0xbb75e,2,11),(0xbb7bc,2,12),(0x8b752f6,2,48),(0x155ea3a2,2,56),(0x5d9fc,3,3),(0xbb27d,3,4),(0xbb56e,3,5),(0xbba0d,3,6),(0xbb7a0,3,7),(0xbb869,3,8),(0xbbaf2,3,9),(0xbbac1,3,10),(0xbb7be,3,11),(0xbb5fe,3,12),(0x1e9a0d62,3,16),(0x842cd649,3,53),(0x2f06799,3,57),(0x10378f3a,3,58),(0x5d9cc,4,4),(0xbb6eb,4,5),(0xbbac5,4,6),(0xbb7f5,4,7),(0xbb642,4,8),(0xbb97d,4,9),(0xbba0e,4,10),(0xbb929,4,11),(0xbb489,4,12),(0x5d9b6,5,5),(0xbb8bc,5,6),(0xbb59c,5,7),(0xbb459,5,8),(0xbbbe2,5,9),(0xbb777,5,10),(0xbbb44,5,11),(0xbbb0c,5,12),(0x5dba4,6,6),(0xbb755,6,7),(0xbb5c5,6,8),(0xbb4d4,6,9),(0xbb5ad,6,10),(0xbb87c,6,11),(0xbb8d5,6,12),(0x375b9b8f,6,29),(0x55a1b07,6,34),(0x176de05c,6,44),(0x5db6b,7,7),(0xbb6ad,7,8),(0xbb6d2,7,9),(0xbb8ad,7,10),(0xbb802,7,11),(0xbbabe,7,12),(0x5dc2e,8,8),(0xbbacd,8,9),(0xbb7e0,8,10),(0xbb475,8,11),(0xbb909,8,12),(0x5d94f,9,9),(0xbb48f,9,10),(0xbb74a,9,11),(0xbb534,9,12),(0x5db45,10,10),(0xbb413,10,11),(0xbb91b,10,12),(0x5dc4a,11,11),(0xbb2be,11,12),(0x4a9e565,11,43),(0x5d998,12,12),(0x1a934b0,13,43),(0x2a40dd3,16,43),(0x14f26939,16,56),(0x81b7868,24,54),(0x18fc31fa,24,59),(0xf4a594,25,32),(0xe97cba,25,33),(0x97b08a6,25,35),(0x2649de5,25,47),(0xfbe99fd,25,54),(0x1cd0ff93,25,56),(0xae6a6e,25,59),(0x2fc8d35,26,56),(0x4efbfb,29,43),(0xfe947b5,30,56),(0xcafbbca,32,56),(0x363dafd8,33,44),(0x1c30fd5b,33,48),(0x8bd2b3a,33,56),(0x3898657,33,57),(0xab3d9cc,34,36),(0x63c22180,34,59),(0x9527e0be,35,36),(0x45a7245f,35,45),(0x35ef783e,35,47),(0x49892b31,36,46),(0x5256325a,36,47),(0x141a462d,36,51),(0x1c8fe44,43,44),(0x2ba6095,43,45),(0x39758e7,43,48),(0x2498d56,43,53),(0x1c59e33,43,56),(0x36d43fe,43,57),(0x179748f5,44,47),(0x10baafc,45,54),(0x13063581,45,55),(0x3115ee5b,47,48),(0x9e481ee,47,54),(0x16876f95,48,54),(0x217ce35,48,55),(0x19546086,53,54),(0x5e579b4a,53,59),(0x90a2aea0,54,56),(0x8b732f6,54,57),(0x1db91e1e,56,58),(0x4939fa84,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x665c90,![18,0,-15,0,1,-9,16,19,-40,29,2,-20,8]),(0x17a48e,![9,0,-2,-1,-13,-1,-12,11,8,-11,14,-40,21]),(0x75ecd,![2,0,-12,-11,3,3,27,18,-40,1,10,-2,11]),(0x2dee7b,![37,0,-11,-2,40,-7,-13,-10,-11,-11,-14,-12,-10]),(0xc1d9e,![1,0,3,-3,14,-29,1,-32,-21,20,11,40,33]),(0x6672d4a,![2,0,0,0,1,-4,0,-2,0,3,-2,4,2]),(0x54480,![15,0,-4,4,14,-40,-3,-17,0,27,-17,40,23]),(0xb37ee,![7,0,8,-40,0,-1,-2,-22,20,-22,2,19,-21]),(0xa2d42,![17,0,-5,-3,-2,-22,-3,-10,-14,13,7,7,40]),(0x760b8,![2,0,15,-13,7,18,-4,-15,-25,11,-31,40,-7]),(0xd4f4f,![19,0,-8,40,39,11,-28,-2,-1,-24,-27,-13,14])]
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
theorem conclusion : AffineWireTree.Solves t5703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5703

namespace W113Vega13.C08.N5705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,67183,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380131012e06013202]⟩,⟨2,0x25bbb,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,43316,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,50205,0x121001010011,[.raw 2 0x377ddf5 10 0x12e0201380132013106]⟩,⟨2,28234,0x120100111100,[.raw 2 0x37df55f 10 0x1370132012e06013002]⟩,⟨2,55902,0x1100100121100,[.raw 2 0x17df75f 10 0x1370201390132012e06]⟩,⟨2,21588,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201380131012e06]⟩,⟨2,17295,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020139020b04]⟩,⟨2,0x2274b,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020132020b04]⟩,⟨2,19445,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380131012d022308012702]⟩,⟨2,25498,0x110101001102,[.raw 2 0x35ddf5f 10 0x1340203040139022204]⟩,⟨2,69153,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012d022308]⟩,⟨2,0x264e4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013802]⟩,⟨2,30304,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1380131012f06012c02]⟩,⟨2,67986,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013802]⟩,⟨2,44474,0x1001010110012,[.raw 2 0x1f775f7 10 0x1390222040134020304]⟩,⟨2,6831,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390137013206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5705.length) := [(9829,0,0),(18728,0,1),(19365,0,2),(19679,0,3),(20166,0,4),(19586,0,5),(19470,0,6),(19774,0,7),(19055,0,8),(19820,0,9),(19739,0,10),(19955,0,11),(20419,0,12),(10040,1,1),(19513,1,2),(19677,1,3),(19390,1,4),(20200,1,5),(20098,1,6),(19802,1,7),(19509,1,8),(20216,1,9),(19593,1,10),(19743,1,11),(18599,1,12),(0xe9616,1,45),(0x125a72,1,49),(0xc43ec,1,52),(9533,2,2),(19577,2,3),(19221,2,4),(20247,2,5),(20171,2,6),(20177,2,7),(19392,2,8),(19129,2,9),(19812,2,10),(19174,2,11),(19224,2,12),(9749,3,3),(19716,3,4),(19616,3,5),(19577,3,6),(19587,3,7),(19432,3,8),(19579,3,9),(19484,3,10),(19497,3,11),(19570,3,12),(0x163989,3,13),(0x1aafd,3,16),(0x516b1,3,20),(0x3821d,3,24),(0x3c8dd,3,29),(0xcf048,3,34),(0x9f743,3,37),(0x25376,3,38),(62823,3,40),(0x56fa1,3,44),(0xcedf2,3,51),(0x1109aa,3,53),(0x728d0,3,56),(9649,4,4),(19545,4,5),(19792,4,6),(19680,4,7),(20264,4,8),(19056,4,9),(19819,4,10),(19351,4,11),(19665,4,12),(9374,5,5),(19401,5,6),(18940,5,7),(19949,5,8),(20089,5,9),(19759,5,10),(20329,5,11),(18835,5,12),(9227,6,6),(19198,6,7),(20046,6,8),(19922,6,9),(19343,6,10),(19681,6,11),(19959,6,12),(9520,7,7),(19907,7,8),(19782,7,9),(19491,7,10),(19941,7,11),(19809,7,12),(9176,8,8),(20434,8,9),(19444,8,10),(19926,8,11),(19196,8,12),(9463,9,9),(19679,9,10),(18833,9,11),(18357,9,12),(9489,10,10),(19160,10,11),(20650,10,12),(9212,11,11),(20044,11,12),(0x20c66,11,43),(0x99527,11,54),(9416,12,12),(86335,12,57),(0x1d76f,13,54),(0x84b9e,16,35),(0x51f3f,16,47),(0x4b01e,16,54),(41433,17,44),(54129,18,47),(0x52383,24,35),(3282,24,43),(0x44af5,29,35),(47544,32,45),(0x3e48b,32,48),(64387,34,35),(54465,34,43),(12974,35,43),(0xca74e,35,47),(0x126a6d,35,48),(70925,35,53),(0xeb741,35,57),(0xddac0,36,47),(31491,38,54),(956,40,43),(9985,43,44),(11524,43,45),(56730,43,48),(13727,43,51),(24359,43,56),(2268,43,57),(0x7a138,44,47),(0xebe2b,44,52),(0x59a1f,45,46),(0xc0db6,45,55),(22597,46,52),(0x6cd3e,46,54),(0x19198,46,57),(0x200e5e,47,48),(0x67487,47,50),(0x526df,47,52),(0x55472,47,54),(0x85610,47,56),(0x3dacd,48,55),(0xdc610,48,57),(0x6e214,49,54),(0x365a0,51,54),(0x1aa148,51,57),(0xaaa96,53,54),(0xd6fa1,56,56),(0xb225f,56,57),(0xa3330,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(446,![7,14,-13,0,-21,12,40,3,14,-8,-6,-19,-27]),(969,![16,11,19,5,-19,-36,-18,-21,40,-18,20,18,-21]),(1242,![10,-8,-26,0,-8,22,-4,20,12,-40,12,-27,-15]),(1004,![16,-35,4,0,12,-20,-22,4,-17,-24,15,10,40]),(8895,![0,2,1,0,-1,1,-2,-1,3,0,-3,-3,4]),(1199,![4,19,10,0,-9,10,-20,-8,27,0,-26,-28,40]),(705,![13,-38,-10,0,40,16,-7,-40,26,-3,-37,10,-22])]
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
theorem conclusion : AffineWireTree.Solves t5705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5705

namespace W113Vega13.C08.N5707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc2340d3bd09a6b434c,0x11011020011,[.raw 2 0x3d75ff5 33 0x693a64386435692f022b052702211620021d04191618180d02a20101d71b013702]⟩,⟨2,0x4e0878a49a70694d70,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x26634692128050bc7ce,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x20b98abf37799eba496,0x1100100121100,[.raw 2 0x17df75f 33 0x13702693a64386435692f022b052702211620021d04191618180d02a20101d71b]⟩,⟨2,0xb9f19960708cf19364,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380137012f06013a020b04]⟩,⟨2,0x5615029fb316da4644,0x120100111100,[.raw 2 0x37df55f 23 0x1e39192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x9ac04c48eaa9e8cd2e,0x1110010001112,[.raw 2 0x15f7f57 31 0x131027d3a01e13901fa387d3401e12d192c062b012a7d27321a5a1902f717]⟩,⟨2,0x324d476deaf3c4b0f7c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013902]⟩,⟨2,0x9f863c44e69d435654,0x1021011010011,[.raw 2 0x1f75df5 23 0x3230012b02210a2002190a1802140c0d28013713013902]⟩,⟨2,0x175993bf21ebc5b25c0,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380131012e06013202]⟩,⟨2,0x6ffbe796eb04b0ee0e,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1320201380131012d022302010a]⟩,⟨2,0x18d27ae6488cbfc5f9a,0x110211001011,[.raw 2 0x35f5f75 14 0x13a0224020b0601380137012f06]⟩,⟨2,0x8657b8c68aeadfb34e,0x110210001101,[.raw 2 0x35f7f5d 12 0x1320131012d060138020104]⟩,⟨2,0x13f8dc5653d80155b06,0x110210001111,[.raw 2 0x35f7f55 38 0x7d3a01963601963101962f7d2d01962c0b2b012801821f0a1d0a1a3c1801aa1004d81b013802]⟩,⟨2,0x202e8b0bc3ae9791ec6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013802]⟩,⟨2,0x1b7f82492c6b6b3c6ea,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012d022308]⟩,⟨2,0x6aac0b61ea2ada4d80,0x112010000111,[.raw 2 0x35f7fd5 10 0x12f020b040138020304]⟩,⟨2,0xe67028bb0997fd8b72,0x110010021111,[.raw 2 0x35f7f55 14 0x1370135012f020302010a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5707.length) := [(0x16043dc1cfcff3a75a4c,1,14),(0x82b5d3efffcf92089f4,1,29),(0x5e08820ea7085e53ea8,1,31),(0x7757122f8b35f8cf16,1,40),(0x18c54f3f97f701c0b96,1,42),(0xad8066c17cb3a93252a,6,56),(0x2f368db2c23a6c42de2,11,54),(0x1328a6027b42b6c3b24,13,35),(0x5b0a763e2e2b00cd0,13,43),(0x8bdfb7a62314026bbae,13,49),(0xc9e879234184a8d71f0,13,55),(0x91b8b839d0a28d0af5e,13,58),(0x1ada90c1e8c97fabda0,16,16),(0xe6854a6755b786ae36,16,39),(0x157e25e517bd3621698,16,43),(0x4cc6834f2aa2fd46176,16,47),(0x849683355504ef85206,16,50),(0x4a83b24f698b3c4e59c,16,54),(0x2c808eac5118e6e21b6,16,57),(0x315912df08340b1040,17,45),(0x250c82db218a6c56642,18,47),(0x33b4d60f8b285721d8,24,24),(0x2c8a6b76ab9d9c6d6e,24,43),(0x6e8886d83efb4781d58,24,49),(0x207c5de7caf9c2117e2,24,50),(0xfccb7f7cb4316d96c04,24,57),(0x7a77d1a1bb72c537c5e,24,58),(0x34a173b13cffaee9350,25,25),(0xd5b67fb6ab798bfdd7c,25,36),(0x3b388d4e09ef96d442,25,43),(0x5b222d5c9eb7504c1d2,25,47),(0x413d24b0e24ebb556be,25,48),(0xcb1fac533b7e314558,25,58),(0xcfb83c87af476a9c15a,30,54),(0x3a7ce057204934c5436,30,58),(0x102882e4db7c9b3a938,31,34),(0xaf3a77c45aec5138e3c,31,35),(0x4c402fea9e3289c21c2,31,58),(0xbda88b8e558e2fee,32,56),(0x3207c86c769f3802b7c,33,51),(0x11d8bed88a17ff235d2,34,43),(0xc8888adfba0b92ed44,35,45),(0x49801893cc2c6852126,35,53),(0x22e93b4d5c8cf60f90,38,58),(0xb29adb13bc158044e10,39,58),(0x2342d7ed96f0be842,40,43),(0x325ba5c19f50a1a2fe,40,58),(0x14bf0da6b275d0703de,41,58),(0x7e2d6cc3822f9dca7,43,43),(0x19ed92a3f84526fda6f,43,45),(0x1944a1c565fec8c4eef,43,48),(0x11c576774afefb212c8,43,53),(0xe5d45b8a31eca30c64,43,56),(0x3fbf6e15ed41f0f6ca,43,58),(0xc2bcd3d733eabb65c84,45,45),(0xc77b132656c609d50a,45,46),(0x9a105feaf4dbe66cfd2,45,47),(0x8de817f7139386bd17,45,49),(0x5e62faa4395ea407a1b,45,54),(0x190b3fd40541d46cca93,45,55),(0x25e4fd2aad37ee12b32,46,46),(0x1a381b5bb3c943d8fb24,47,48),(0x8b45a23af668295fe11,47,49),(0x2bc92ff10678da6e03b,47,54),(0x70932e0f36305c09c28,49,49),(0x2d71564c4c48e0b55de,50,50),(0x3e8497ccaa628977a07,51,55),(0x10dd3320062e294068c2,53,54),(0x1b31c66a0fbbe0958f3e,53,57),(0x1f101c3b7d4008685087,53,58),(0x77e095cc1d1bd0a49e8,54,54),(0x2cd87102f1fb02423b1,55,55),(0xc7810d136d013ffa903,56,56),(0x4ee1771ffe36fe7e5d6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5707

namespace W113Vega13.C08.N5709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x9b5e5ecdb518d5cf8acad4,0x1100100121100,[.raw 2 0x17df75f 14 0x1370201380135012f020302010a]⟩,⟨2,0x15b620892d39634c8029fca,0x1100100111200,[.raw 2 0x17df57f 8 0x13702012f020604]⟩,⟨2,0x910928a0eb5ac6ec07dca,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xc58327bd1509a982b72ef6,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x102c6eb2cb4443bc74eadc6,0x110101001210,[.raw 2 0x35ddf77 21 0x13b020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x30b8a605b84bc6d9fa20e2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x17f08c607bd5de4516de44c,0x120100101100,[.raw 2 0x37df75f 23 0x139027d3b0196300b2b06260a213c193c143c0d02ac11]⟩,⟨2,0x37615a2809ccc68535fb208,0x110100201100,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xccec249dc920249d441c5a,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x876a95e7b0741fe88d7d8,0x11211000011,[.raw 2 0x3d75ff5 10 0x130012d012706013702]⟩,⟨2,0xd58a47a251d160faa2f72e,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xd51eda5a48687b6b7bfbd6,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020137012f012c06]⟩,⟨2,0xf65b10052d8db8be04436,0x11011020011,[.raw 2 0x3d75ff5 14 0x1380135012f020302010a013702]⟩,⟨2,0x180c9a1de6b0178cc99a9e4,0x120101001110,[.raw 2 0x37ddf57 13 0x13b021930012b012632221909]⟩,⟨2,0x78166dd326fd1638c40eae,0x1100100210100,[.raw 2 0x17dfddf 27 0x13a0228394630142f322c012b192732230a1f1019021650034617]⟩,⟨2,0x759716c768e0d3f7638bf2,0x120100111100,[.raw 2 0x37df55f 23 0x1e39192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x1398484d7f9bc4be41eadbe,0x1110010001211,[.raw 2 0x15f7f75 34 0x1310201873b193a0a3950381e341432552f502d012b0196230e2026192e18018c1b]⟩,⟨2,0x101a5707b2d11e35dcb4176,0x110011020011,[.raw 2 0x35f5ff5 14 0x13502010401380137012f020308]⟩,⟨2,0x1cf63e26113da973238de7c,0x101101010002,[.raw 2 0x375ddff 25 0x12d02193b19321e31012b3c24322302200c191816320c5515]⟩,⟨2,0xda5d753f50c0330ccde7bc,0x101101011002,[.raw 2 0x375dd7f 31 0x12d020304143b283a1436283214312830012b282310190816021502104119]⟩,⟨2,0x22772a8679468879220b12,0x11011000211,[.raw 2 0x3d75ff5 8 0x12f020604013702]⟩,⟨2,0x18dbcceb8e34ba36f8e2dc,0x1002101111000,[.raw 2 0x1fdd57f 10 0x138020304012f020b04]⟩,⟨2,0x2d44bf9cee902facd56672,0x1001011210001,[.raw 2 0x1f75dfd 21 0x535053405300a230419041802120f0f0139020104]⟩,⟨2,0x2004cd3046ec8e430072552,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013b02]⟩,⟨2,0x384fc1e24c79fc024d153e,0x1120010001111,[.raw 2 0x17f7f55 10 0x1310201380133012706]⟩,⟨2,0x11147618060b24cb86bdfc,0x1021010110001,[.raw 2 0x1f775fd 13 0x1930012b012632221909013b02]⟩,⟨2,0x6955603f09fb70faf4befa,0x112010000111,[.raw 2 0x35f7fd5 10 0x12f020b040138020304]⟩,⟨2,0x13e1547fbf6471929519d9e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x601f00651523e33976a82e,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5709.length) := [(0x25365b249b205a5ffd79d08,3,38),(0xfdb17ef1e995afef457dd0,3,40),(0xadd0add437aa42544a7a8a,13,43),(0x15a0d6c78e836d08b700bac,14,29),(0x5e2872193419a2dad91c06e,14,49),(0x697f9a342b1970d0a794a04,15,57),(0x63853074a8a3ff05efdf1a,16,43),(0x44a39ccbd6bbfec4159d9ca,16,53),(0xd8001839f6056de3c92170,17,19),(0x3c4a50f7315b4ae372ea67c,17,55),(0x5aa2f878cfaa965389d0aa,18,43),(0x152083cfc25d3acf3be9abe,18,45),(0x1b3fa73adaa75a3d81d3464,19,24),(0x1b238b607048e33619c8f8a,19,45),(0x3b055df59c824a456c69114,20,35),(0x2deb1d8cb07ca532be72c1e,21,47),(0xf0913cbd01f83a046a0cca,21,48),(0x33675997851338dc666f1f4,22,24),(0x2d6fd3d39dcd682166990c6,22,47),(0x14f5175eccb1ac5fe361e34,22,48),(0x12682f30c635cf4dabdede8,24,24),(0x185dfc26b4bbeaa45f8b144,24,25),(0x2b1a3e80915f6feefa2cda,24,38),(0x237f8946dbe80c51ed7440,24,40),(0x45f63ed824183bb3f0f914,24,41),(0x2d8c791ca593d6d78f949a,24,43),(0x3973c659311ffc510d1efb4,25,25),(0x3d9743b3659bfd5d2e683c,25,42),(0x33e150ee943e4635179bdac,25,56),(0xa88c29f6787d6c7536d530,26,26),(0x6772af23d82c44d5ab0c5e,26,43),(0x265a6a13e88e3a7f4f28e32,27,45),(0x9167dff6fb753ce9d2e0e4,29,45),(0x38bb0bfcd40d0ea80793472,29,53),(0x699aa39bcb5f7b9ca5e5e58,30,57),(0x1f0441e86205f3aa639829a,33,45),(0x63cf67690e8b75a6674800,34,43),(0x3b5bea8f8013913abd8132,35,41),(0x674ad44dde91ab02580c0e,38,45),(0x3c9f5057520763f10eccfc,38,47),(0x2d427b4e4726c7c2560672,38,54),(0x23d956353127b947307893,38,57),(0x5a4ff91b3ec5c73b6f5b24,38,59),(0x9996feb894c1a1473326e,40,43),(0x561216d8cab72c5c7ce856,40,45),(0x1a099d8b811a178fdc1822,40,47),(0xeabacd9594e383a1ef954c,40,48),(0x3c052a8d8e21ac76899a60,40,50),(0x3a8a07b9e79d339838963c,41,47),(0x3faf2b852c3178310e5870,41,50),(0x2eb044dc1d68ddb2547520,41,53),(0x18540fef48758f8a88402d3,41,59),(0x9f6272f2d64b1f07319a7,42,45),(0x1f62a710a331def6c0be88,42,59),(0x100149eba02673c9fb5de,43,43),(0xbd862ef67936ab85b0663a,43,45),(0x9601c70020904b8eedcb7,43,49),(0xa2caaae270facfc5997fe,43,54),(0xb5c6be19f2625fa184f8eb,43,57),(0x192faedac2c78c290ae0a8,43,58),(0x7dc1e0ca1dd9c3104a319fc,49,49),(0x81a5b3bc2340d94d0c1b11,50,50),(0xec979126255dc5549b5fb8,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5709

namespace W113Vega13.C08.N5710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2fd37,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,1253,0x1100100121100,[.raw 2 0x17df75f 14 0x1370201380135012f020302010a]⟩,⟨2,0x1b6fc,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,26776,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,10571,0x110011020011,[.raw 2 0x35f5ff5 14 0x13502010401380137012f020308]⟩,⟨2,31442,0x11011020011,[.raw 2 0x3d75ff5 14 0x1380135012f020302010a013702]⟩,⟨2,9901,0x120100111100,[.raw 2 0x37df55f 23 0x1e39192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,15559,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e39192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x1d8ac,0x1001011210001,[.raw 2 0x1f75dfd 25 0x53b0535053405300a23041902180217021114130139020104]⟩,⟨2,37430,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013902]⟩,⟨2,2840,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x1a16d,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,7575,0x1110010001112,[.raw 2 0x15f7f57 25 0x1310228392d38192f0f2d052c012b0a1f101902121e032d15]⟩,⟨2,81736,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0201360206020306]⟩,⟨2,78562,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013802]⟩,⟨2,76695,0x110210000111,[.raw 2 0x35f7fd5 23 0xa360535052f052d021f0219021804100f110138020304]⟩,⟨2,83519,0x110101001112,[.raw 2 0x35ddf57 10 0x1360206020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5710.length) := [(1273,0,0),(3142,0,1),(3934,0,2),(3127,0,3),(2948,0,4),(2556,0,5),(3754,0,6),(2336,0,7),(3137,0,8),(3733,0,9),(3406,0,10),(3278,0,11),(3407,0,12),(0x1c7f4,1,1),(3071,1,2),(0x89ca1,1,3),(3145,1,4),(3070,1,5),(51793,1,6),(3044,1,7),(3059,1,8),(3074,1,9),(3060,1,10),(3061,1,11),(3038,1,12),(0x504be,1,14),(0x1206af,1,17),(0x3e5c81,1,35),(0x138f51,1,45),(0x124e7a,1,46),(0xaaab4,1,47),(0x4f8d59,1,54),(794,2,2),(3068,2,3),(3366,2,4),(4004,2,5),(1934,2,6),(4328,2,7),(2949,2,8),(1885,2,9),(2594,2,10),(2966,2,11),(2463,2,12),(1533,3,3),(3070,3,4),(3066,3,5),(3082,3,6),(3063,3,7),(3077,3,8),(3071,3,9),(3060,3,10),(3056,3,11),(3061,3,12),(0x1167e1,3,13),(28714,3,23),(0xedeb3,3,24),(0x18b5d,3,30),(0xbc844,3,33),(0x21069,3,38),(0x9a0a2,3,39),(0xc1070,3,44),(0xf74e3,3,48),(0x1c420b,3,49),(0xa9b73,3,53),(0x1b8246,3,56),(1246,4,4),(3114,4,5),(3216,4,6),(3236,4,7),(3489,4,8),(3483,4,9),(2932,4,10),(2530,4,11),(3135,4,12),(1172,5,5),(3904,5,6),(2108,5,7),(2951,5,8),(3791,5,9),(3516,5,10),(3464,5,11),(3517,5,12),(1024,6,6),(4168,6,7),(3099,6,8),(2137,6,9),(2636,6,10),(2812,6,11),(2687,6,12),(0x2c5b30,6,48),(0x1ee3e,6,56),(861,7,7),(2881,7,8),(3989,7,9),(3680,7,10),(3654,7,11),(3667,7,12),(1371,8,8),(2870,8,9),(3255,8,10),(3561,8,11),(3110,8,12),(1050,9,9),(2737,9,10),(3139,9,11),(2650,9,12),(1388,10,10),(2654,10,11),(2835,10,12),(1101,11,11),(2965,11,12),(3548,11,43),(1304,12,12),(3958,13,43),(2107,16,43),(0x92335,17,45),(5398,17,56),(36802,24,25),(0xe4024,24,35),(0x30462,24,48),(0xda00f,24,54),(67685,24,56),(0x38b66,24,57),(0x1c38d,25,25),(8842,25,43),(0x49d72,25,48),(0x24e11,30,47),(0x2cc3c,30,48),(53702,31,48),(0x1dcb9,32,57),(35230,33,44),(0x6131a,33,45),(92505,33,54),(0x29e44,33,57),(0x331cf,35,48),(0xb8318,35,53),(0x353b0,36,47),(0x1e7b81,36,57),(55171,43,44),(32397,43,45),(0x191bc,43,48),(22036,43,53),(25407,43,59),(0x9b8d0,44,47),(0x6e081,45,58),(0x227636,47,48),(61457,47,53),(69296,47,56),(0xb829d,47,57),(0x572da,48,53),(0x3d846,49,49),(0x112c22,49,54),(0x45fa3,49,59),(10703,50,50),(0x2e108,51,51),(0x163209,53,54),(0x551c6,53,57),(0x612d7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(359,![23,0,-40,0,2,28,-33,38,1,-31,-16,-10,-17]),(502,![2,0,-13,0,32,-6,-2,-12,-26,-18,13,40,2]),(38705,![1,0,2,0,0,-1,-3,2,-1,4,-4,3,0]),(1153,![7,0,3,0,4,-1,-20,-9,1,-8,-1,-11,40])]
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
theorem conclusion : AffineWireTree.Solves t5710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5710

namespace W113Vega13.C08.N5713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x4823c9011632c0e4b5940,0x12011000011,[.raw 2 0x3df5ff5 23 0x1360219351e33052d012b021a0a180c110e10280b3713]⟩,⟨2,0x4b69cbcfb6b49db8a8aa4,0x112011000011,[.raw 2 0x35f5ff5 13 0x136020b041935012b01261907]⟩,⟨2,0x5b4d25a7d1840403e94e4,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x23bb3e7bda88ac5f8ab94,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x6dacb93a13685d9e5fe30,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x137020132020b04]⟩,⟨2,0x6598c9de4839e1e33b5a4,0x11011000012,[.raw 2 0x3d75ff7 29 0x136020a350f340a31052d022b1423021f02190418061208110e102819]⟩,⟨2,0x2a28dd1ec69e08612fae0,0x1002011010011,[.raw 2 0x1ff5df5 12 0x13702013501330132020b08]⟩,⟨2,0x6437180781148bb34ff8,0x1102100111100,[.raw 2 0x17df55f 23 0x19351e33052d012b021a0a180c110e10280b3713013602]⟩,⟨2,0x66fc7ac2dbff6956a69b4,0x1120100111100,[.raw 2 0x17df55f 29 0x693505345a33042b2a200216021226102a0f060d01b40c01c817013602]⟩,⟨2,0x73a5ae7f45c4d082fb208,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x53b53bae341b77b77b388,0x1110010001112,[.raw 2 0x15f7f57 39 0x13102193602ac3501963401e13302933201af2d7d2c072b0129012801c824142001aa1903c21b]⟩,⟨2,0x308468d6b44c6013e5520,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x142f53e806abcdba76688,0x1002100111100,[.raw 2 0x1fdf55f 13 0x1935012b012619070136020b04]⟩,⟨2,0x1b8109c0030b8f6e09458,0x110110201100,[.raw 2 0x35d7f5f 16 0x132020b04013701350133022402230a]⟩,⟨2,0x829ab818b5a49d2528cc,0x1100100111102,[.raw 2 0x17df55f 29 0xa350f340a31052d022b1423021f02190418061208110e102819013602]⟩,⟨2,0x164f711aeb375b96c8748,0x112100101100,[.raw 2 0x35df75f 12 0x13501330132020b08013702]⟩,⟨2,0x21e206db0468cf7654d74,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xd966d6cb992f1ecc81b0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xe39a7a109946030ba004,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x698bc2c4475fa16cc25c,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x294584c82ffda675df624,0x1001001110012,[.raw 2 0x1f7d5f7 18 0x13701350133022402230a01320131012d06]⟩,⟨2,0xc37d402f96fb6d7f9364,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x26b72d8ebc727409b0ab8,0x1101110002,[.raw 2 0x3f5d5ff 39 0x193602ac3501963401e13302933201af2d7d2c072b0129012801c824142001aa1903c21b013102]⟩,⟨2,0x2efb1d7839d497faea5dc,0x110110001102,[.raw 2 0x35d7f5f 18 0x1320131012d06013701350133022402230a]⟩,⟨2,0x1d335e88516f9ebab6e44,0x1001010101112,[.raw 2 0x1f77757 18 0x137013501320131012d02230c0133022404]⟩,⟨2,0x118c87e74e77af6a138fc,0x110201010001,[.raw 2 0x35fddfd 21 0x13302240405360a35021f0219041802100a0b0f0f]⟩,⟨2,0x23b569b905a52dab53bf4,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5713.length) := [(0x43fa31444ee745f6aa188,3,38),(0x42b32fb78ea58f89733dc,12,43),(0x1317fcc2958886d7f5008,13,17),(0x18d7e6e7df466dc984898,13,52),(0x1fddd8fec5ba0fe9a1d8,14,32),(0x115cb69297251b1fd01f8,14,43),(0x1265856374cbdebbc03b0,15,43),(0x9fb1ec533e3a00b4d780c,15,53),(0x2d8129626f9275e11ef1c,16,16),(0x20d288af61e977c2770adc,16,50),(0x6811bc462cd7b007ca55c,16,52),(0xf39bde5c00a222c20f418,16,53),(0xbbd9cc419e0876141965c,17,17),(0x7b68f321774c1c476a98,17,46),(0x2bd502cf99833a97590a8,18,32),(0x15388d9be59834d5243fc,18,43),(0x439cb87b32cc854f0ac84,18,44),(0xc77382b622837821065c8,20,36),(0x136ead9cd4958833e3bee8,21,53),(0xaa091600d97374ebc3cf4,21,55),(0x1225794058beaa3003d788,22,55),(0x3e69144f6d4e560ae34,23,43),(0xd99f124781b65c7f4ca18,23,53),(0x67d1107b556c8f037ee0,24,24),(0xf3bb7de2c35265f612c,24,43),(0xde53e7627566df864f9c0,24,53),(0x1478b5d801a0d87576948,25,32),(0x1a3471524fdbbd240b648,25,43),(0x73aca7b2336efedf9e8b8,25,51),(0x17b35a0e8897de7b2541b4,25,53),(0xb83b0aea247403dfd1970,26,49),(0xb62e942f2c17228dbfcfc,29,45),(0xc32920616946190320e38,29,52),(0x8f8bf6e2fa03f8b51ab0c,29,54),(0x8ee6767af1f53fad1df34,29,55),(0x1531d3a7ec75641f7fde68,30,51),(0xa26d70e4667750395e96c,30,52),(0x150cba4440c383dbf4f654,31,49),(0x230145c9bdda2ddc3ba3a0,31,51),(0x1be141111a98fe36f2e11c,31,53),(0x2b88ccc25940fa5fbe910,33,33),(0x4ad581a08dbd93bac156c,33,49),(0x65164f7533c9a45946178,33,52),(0x41187fc879519ce12b47c,33,53),(0x1d64ec374321a45925ff0,35,38),(0xcb3b1988810d80638eec,35,40),(0xa2ef7907321b487d0ef8,35,41),(0x27841742a3af262edfe60,35,42),(0x20202197a1e6e34f742e8,36,41),(0x27897e08fef352f77666,38,43),(0x7a3a2be0906b627fd8d8,38,48),(0x20f0546a00cc6c87254aa,38,49),(0x1eac0c906d918f9070c0c,38,54),(0x154edc5f99ffd78b5951e,38,55),(0x24bc2f2ca19393736954,40,43),(0x49256131e64a48c3cde,42,43),(0x68fcf92102c61622f34e,42,53),(0x9389597763d22444b37,43,43),(0x4a85478f63cb2c3da822,43,52),(0x666c5dd7919f750832c6,43,55),(0x105166a21602eeb483737e,44,44),(0x98b9da252df46d8bab262,44,45),(0x2c70af7d61dc2b8fd4b350,49,49),(0x3ffba5554fad98aeb708e8,50,50),(0x28b5f244cfafe5b124c823,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5713

namespace W113Vega13.C08.N5714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13ea1d5278f0e8b8,0x112011000011,[.raw 2 0x35f5ff5 13 0x136020b041935012b01261907]⟩,⟨2,0xc36cc8b0a7b5850,0x1120100111100,[.raw 2 0x17df55f 29 0x693505345a33042b2a200216021226102a0f060d01b40c01c817013602]⟩,⟨2,0x1403508299dfeaac,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013702]⟩,⟨2,0x134699d430d6bff8,0x1021011010011,[.raw 2 0x1f75df5 23 0x3230012b02210a2002190a1802140c0d28013713013702]⟩,⟨2,0x465d476df2b42f8,0x120100111100,[.raw 2 0x37df55f 23 0x1e37192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x13198245b8de1d98,0x1002100111100,[.raw 2 0x1fdf55f 13 0x1935012b012619070136020b04]⟩,⟨2,0x119dfa9781a0920,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x173e4efaa956638,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x105ad6d2b9284ec0,0x1110010001112,[.raw 2 0x15f7f57 32 0x131024b37323601963519346432323001c82d062b0128192532205a1901fa19]⟩,⟨2,0x6a13c6461517238,0x110100201100,[.raw 2 0x35dff5f 26 0x13702012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x128f6b92ef4a8474,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xa18abd481f8b00,0x1100100111102,[.raw 2 0x17df55f 40 0x3903701c8350293340390314b2d342b022a321f01be19501801821202841102a210089a1b013602]⟩,⟨2,0x24aaf22d1dad244,0x110211000011,[.raw 2 0x35f5ff5 15 0x1360224020b061935012b01261907]⟩,⟨2,0x86e13f01e7130e8,0x110201010001,[.raw 2 0x35fddfd 21 0x13302240405360a35021f0219041802100a0b0f0f]⟩,⟨2,0x16d6b9f423170ac,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5714.length) := [(0x2457ae04eaa443e0,3,38),(0xb09401c20126e8,3,43),(0x8dc06b571f535e28,6,33),(0x17ff96275f4c56268,6,53),(0x37670cec99b1a770,12,24),(0x132840c62995784,13,43),(0x15835a1c883b14a0,13,53),(0x31edd65c70cf9168,13,54),(0x1f2ab9fcd95e694,15,43),(0x5813c41f28355f8,16,24),(0x1ac4596f4c799980,17,17),(0x240c48dbb0a6fe78,17,25),(0x2e9c5b48f590c18,17,43),(0x1f0eed1063056aca,20,36),(0x2f1b4d5815524a4,21,54),(0x54ac9a9ab35825c,23,43),(0x6118e7859264608,24,24),(0xa36fbe4789d2c10,24,25),(0x3c9056ac8187c73c,24,48),(0xa775fa12a641598,24,49),(0x2da62807aa870ae8,24,50),(0x78f465fd03e4c34c,24,53),(0x48bd1f2a4fc46d70,24,55),(0x163749b881031e40,25,25),(0x4e10e8e6c8e2f58,25,26),(0x105f6fd433015e0,25,33),(0xd8c2abe2c4adcac,25,48),(0x47136c23f4485088,25,53),(0xb7de2dafec00018,25,54),(0x59ba65b02a971c20,26,36),(0x296dd3610bede398,26,48),(0x39d79e14b41a64a4,26,49),(0x28e2b6ff05879120,29,36),(0x10fbfdcc46c51b20,29,45),(0x9d48a1e364fe1b2,30,36),(0x1342428a3da48db4,30,45),(0x24bd8ed4d5591bfc,30,48),(0x2c28289591bdf94,30,51),(0x287113621dd00f58,30,54),(0x8d204cf5c5b0c5d8,30,55),(0x329aff8f93392d90,31,35),(0x1391bd47db13b98,31,43),(0x245d57b072003ccc,31,48),(0x4dcb9399cb08e78,31,49),(0x1c3482d1666c1d5c,31,51),(0x3f466c5553c2d9b4,31,53),(0x618c9d68491cabc8,32,36),(0x17ae72370af25c0,32,43),(0x8d8c7a62a49ac18,32,45),(0x1f08c4c18608eb78,33,48),(0x231fe1ef467fcc90,33,49),(0x3c3a83cb80389dc0,33,53),(0x4e2fc366900d80b7,36,39),(0x36ec53d1a132a4d,36,43),(0x5ed2689d7590,38,43),(0x26a99e6f90ed8,38,53),(0x10a4da06e91c35c,38,54),(0x313a2ad760af6,40,43),(0x4b5ee2268883aa,40,54),(0x103278e73487128,41,45),(0x3bcacb68314ae3c,41,54),(0x6fcb9ebcd6274,43,43),(0x44ba9f677c4b690,43,44),(0x831b1e42d7ce0,43,49),(0x25187898aa5cf8f2,45,51),(0x5c1aa674796b9d0,45,55),(0x351d350bc38979ce,49,49),(0x471cb965ab1c0ec0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5714

namespace W113Vega13.C08.N5717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x56fac,0x1121001010011,[.raw 2 0x177ddf5 10 0x1360130012e06013202]⟩,⟨2,1498,0x1101001210011,[.raw 2 0x177ddf5 19 0x5380536052e142302190613020e190f013202]⟩,⟨2,0x25829,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,69962,0x1110010001112,[.raw 2 0x15f7f57 37 0x1310202933501963401e13302933201962d7d2c062b012801c8240a200a1d01aa1903a919]⟩,⟨2,96018,0x1101001210001,[.raw 2 0x177ddfd 12 0x1360130012d022308012702]⟩,⟨2,19333,0x110101021001,[.raw 2 0x35ddf7d 12 0x13801330132022408013702]⟩,⟨2,0x2d96b,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1300201360133012706]⟩,⟨2,18943,0x110101000201,[.raw 2 0x35ddffd 10 0x1340201380137013206]⟩,⟨2,97606,0x1001010111210,[.raw 2 0x1f77577 10 0x1380137013206013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5717.length) := [(7042,0,0),(14294,0,1),(14216,0,2),(14079,0,3),(14253,0,4),(14214,0,5),(14369,0,6),(14049,0,7),(14127,0,8),(13933,0,9),(14764,0,10),(14275,0,11),(14440,0,12),(7032,1,1),(14054,1,2),(14293,1,3),(14282,1,4),(14257,1,5),(14513,1,6),(13712,1,7),(14362,1,8),(14431,1,9),(14533,1,10),(13944,1,11),(14371,1,12),(82715,1,24),(0x128127,1,48),(0x177143,1,52),(7019,2,2),(14359,2,3),(14222,2,4),(14322,2,5),(14537,2,6),(13661,2,7),(14378,2,8),(14441,2,9),(14615,2,10),(13828,2,11),(14402,2,12),(6997,3,3),(14329,3,4),(14097,3,5),(14146,3,6),(14406,3,7),(14315,3,8),(14178,3,9),(14280,3,10),(14657,3,11),(14571,3,12),(7113,4,4),(14399,4,5),(14326,4,6),(14296,4,7),(14057,4,8),(14030,4,9),(14486,4,10),(14105,4,11),(14177,4,12),(0x9e192,4,56),(7093,5,5),(14076,5,6),(14475,5,7),(14304,5,8),(14254,5,9),(14110,5,10),(14463,5,11),(14420,5,12),(7014,6,6),(14860,6,7),(14164,6,8),(13970,6,9),(13951,6,10),(15004,6,11),(14091,6,12),(0x95a8c,6,16),(0xf2e99,6,34),(0x8a86de,6,35),(0x48a31,6,44),(0x360954,6,45),(0x2439d7,6,48),(0xf9d28,6,50),(0x33731,6,51),(6550,7,7),(14261,7,8),(14385,7,9),(15241,7,10),(13236,7,11),(14635,7,12),(7293,8,8),(14688,8,9),(13949,8,10),(14216,8,11),(14380,8,12),(7459,9,9),(13789,9,10),(14228,9,11),(14636,9,12),(0x1e7a1c,9,56),(6829,10,10),(15111,10,11),(13628,10,12),(6787,11,11),(14127,11,12),(66085,11,43),(6977,12,12),(0x4263a,12,43),(0x240309,12,47),(0xf6a4f,12,53),(0x469f25,12,56),(8334,13,25),(0x27eeb,13,45),(0x3f4e5,14,53),(0x6c838,14,56),(33759,15,56),(0x3089f,16,25),(0x1f3e7,16,36),(14543,16,43),(84123,16,53),(238,20,56),(0x48c33,24,25),(70228,24,35),(21117,24,43),(0x3025f,24,47),(0x4f649,24,48),(0x30860,24,53),(0x68536,24,56),(97384,25,29),(0x32660,25,34),(0x882df,25,45),(0x6a8c0,25,48),(0xeaf21,25,51),(0xcbdf5,25,53),(0x30189,29,56),(6044,30,52),(32867,31,50),(0x8a038,32,45),(0x67b5f,33,45),(0x50e2ce,35,36),(0x25db5,35,43),(0x15bf84,35,47),(0x17b55f,35,55),(0x2ca19d,36,45),(0x1aca27,36,49),(0xa607d,36,50),(0x188006,36,53),(0x13e584,36,54),(11703,37,43),(10837,38,45),(9037,38,53),(1165,40,43),(70688,43,45),(86022,43,48),(43138,43,56),(44275,44,48),(0x57cf8,45,45),(0x3b1c4,45,48),(98477,45,52),(0x9df4a,45,55),(0x46952,47,48),(0x1181ec,47,52),(0x15b52a,48,48),(0xe5bef,48,53),(0xe6a6d,48,55),(0x123d77,51,56),(0x1fb57,53,55),(0x6c7e2,53,56),(0xdfe12,55,56),(0x69649,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(558,![18,4,2,30,-16,11,19,1,-6,-4,-2,-5,-40]),(1007,![18,-19,-14,-6,37,0,-1,17,-33,-40,16,4,-8]),(823,![9,14,17,-6,5,-7,-21,40,-3,-7,-31,32,-11]),(2653,![15,5,4,22,-16,2,28,-4,-13,-27,19,19,-40]),(17398,![1,-2,-1,-1,1,-1,0,3,-4,2,2,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t5717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5717

namespace W113Vega13.C08.N5719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x2099da3b2720bd1a9747eb14,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020132020b04]⟩,⟨2,0x223a3dfb11cfc64a5a6f75ac,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1390201360132012e06]⟩,⟨2,0x76db80de264af6e05894e7e,0x1100100111200,[.raw 2 0x17df57f 8 0x13602012f020604]⟩,⟨2,0x7ab684539837b7ce19a2706,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0xb85bf5ec1d533ad38bf988e,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x122030b217a7ec799f4a7d40,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,0x212de8b34e2a5eb5012da0dc,0x120100111100,[.raw 2 0x37df55f 10 0x1360132012e06013002]⟩,⟨2,0x338703fb2b8b4a17c732e12,0x120100110100,[.raw 2 0x37df5df 12 0x1380136012e060130020304]⟩,⟨2,0x6b7d4f12dc0413dad6e0066,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390136013206012e02]⟩,⟨2,0x334dc75c6858e1ddbd6cec,0x1121001011011,[.raw 2 0x177dd75 10 0x12e020c020306013802]⟩,⟨2,0x4e944c6500421ddf46eccce,0x1101201011011,[.raw 2 0x177dd75 23 0x13901350131012e012d012c0224020c02030213013802]⟩,⟨2,0x115d853575749f4860e78668,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5f9f4d91b39f1c17ea3aabc,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080138020104]⟩,⟨2,0x105f82feb63b68cecd0504dc,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020139020b04]⟩,⟨2,0xa35e628f98b4b21a72dd088,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x17fd5c52fe12e6c0913be9b8,0x1110010001112,[.raw 2 0x15f7f57 25 0x131021938193519341430322c022b021d0a19021702153715]⟩,⟨2,0xd1bdbb3e3337333e32072,0x10210100100,[.raw 2 0x3df77df 23 0x13802013901350131012e012d012c0224020c02030213]⟩,⟨2,0xdc981cf02061ae95cf8c4de,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040137020304]⟩,⟨2,0x75ba7eff10a6e73cc77ba56,0x1001010111012,[.raw 2 0x1f77577 10 0x1390222020306013402]⟩,⟨2,0x60feb9ca27fd9470eca0dc0,0x110101001102,[.raw 2 0x35ddf5f 10 0x1340203040139022204]⟩,⟨2,0xa328dcbdceac9d2c879be0,0x10110200110,[.raw 2 0x3dd7fd7 14 0x138020104012d0223020c020308]⟩,⟨2,0xdb4e3eb6158f3f4f2e1dc24,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x4d8404790a0df6779a41dba,0x1010010200111,[.raw 2 0x1df7fd5 29 0x19380f371935193419312830022b0a243c23042008190e104119012c02]⟩,⟨2,0x9e80fc6e08f87e54adb886a,0x1110020001111,[.raw 2 0x15fff55 10 0x1310201390138012c06]⟩,⟨2,0x107460bf073015f093080,0x10210100110,[.raw 2 0x3df77d7 12 0x138020104012d020c020306]⟩,⟨2,0x2ae282e8381b4b8addd5d7a,0x110201011001,[.raw 2 0x35fdd7d 16 0x1330224020306013901380135020b08]⟩,⟨2,0x4f6966a507555fb6a8056b0,0x1001010121110,[.raw 2 0x1f77757 10 0x1370203040133022404]⟩,⟨2,0xe0d761b2358fffe4123f7ea,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5719.length) := [(0x186b154253745ffdc017853e,3,38),(0x11d491b83f8d6acf6ef5b0f4,3,41),(0x6a1d377520769c92f5cf555e,12,47),(0x9aba17dd3506f27531ce3ab4,13,45),(0x3c380beae7d4f8298aecbbba,14,49),(0x579dbee97612262f251ceba2,14,57),(0x4fa5ced9ace9142f7f12d760,15,53),(0x178e82a7d813f5ed90321ce,16,43),(0x3364360f6a0e498d43783c22,16,56),(0xbfeaa279de0500f00e19d8,17,47),(0x495d42b306e38a7a94134,18,43),(0x56f7ce4a99a26fc799d2e50,18,44),(0x101e8f9acb06fac21b4606b0,18,47),(0x2d79e6ba3e818e478f21c4a2,19,45),(0x194c0071a851eaf73cc09ed8,21,53),(0x1e42787df2530bf4f705c5fa,22,57),(0x13e72a989ad74b331078e42a,23,53),(0x32a507148d1fbaf0c6bf6afa,24,49),(0x2c2aec3061cd9b43d921d94a,24,53),(0xd536d759efe19cd56e25e6e,24,54),(0x1dbf5c248788ea3b2c62b0f0,25,25),(0x1314694a6e7359e717773462,25,47),(0x1b4056b2323653c8a3146c3e,25,53),(0x489b1ecfb11157dbfec9eb7e,25,57),(0x387eff1164e3d3ac99ca8bac,29,48),(0x19f3e2a83cceccc548da3a8a,29,52),(0x66e1f4c50c225bcf33518954,30,35),(0xa4414d3c1e4452ddc359c84,30,51),(0x45e58b785d9236c7c49e436e,30,52),(0xe23d8052a6694d732795318,31,35),(0x174b1a477459869a1aa4d27a,31,49),(0x29f6a5511cc9ffe14bb00a2,31,51),(0x1e8849f70f933749226d7e,32,43),(0x79698fc67f449341cd5f7b12,32,45),(0x46cfe7415e60dea1a2e306f4,32,51),(0x1c60f71bf88614be36be626c,32,53),(0x13148f3f838b1adbbd0eb95c,33,35),(0x3be58bdd3ab314b61e7910e2,33,53),(0x83b8a6e44b74f09bbdd9d38,35,38),(0x119703d0419801d6767c3798,35,43),(0xa8cd24e2e9029990d452b44,36,43),(0x14b3a0fc888ad71ff492383,37,43),(0x16bcfd4d47fc47b6ea5c111,38,51),(0x7ca83588e14e1dc5918f70e1,39,48),(0xc60ade308186191101e892,40,43),(0x692490b49105811a72ea65b,40,50),(0x388c10902415e3180efb29,40,56),(0x57caafb1958aa0330d155a,41,43),(0x3fbe41240295476d18b074e,41,53),(0x9a2d5963a306782c6834374,42,53),(0xb686b2257cdf31bfc03ad4,43,44),(0xc72cb57f18a5989f5894b57,43,48),(0xa1da06dd4914a6bf275814c,43,51),(0x1603d66e69260d40a23d853c,43,54),(0x2d509e7ec2dc815313c936c9,44,44),(0x92db0730dde8bc429b0eafd1,46,52),(0xb863d33a3ce003665bffd3d4,47,48),(0x4078e3b6de60a57a3555a789,47,52),(0x3f0c67307feb040124c1a0ee,48,48),(0xfa66ace8475a20a3e5f10a17,49,49),(0x718d766adf499c46633ed0b,49,54),(0xa01318eca139b0b9b0f55d3,51,57),(0x45ee956088d1986d8e960aa0,54,54),(0xb9c0ae654bb35beb7c5d9e94,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5719

namespace W113Vega13.C08.N5720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,53377,0x1021011010011,[.raw 2 0x1f75df5 23 0x3230012b02210a2002190a1802140c0d28013713013902]⟩,⟨2,0x4dbf0,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013902]⟩,⟨2,0x40f6c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,7679,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,4778,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020136012f012c06]⟩,⟨2,0x1b274,0x1110010001112,[.raw 2 0x15f7f57 25 0x131021938193519341430322c022b021d0a19021702153715]⟩,⟨2,0x2001e,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,3144,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080138020104]⟩,⟨2,14016,0x1101001211011,[.raw 2 0x177dd75 14 0x12d0223020c020302010a013802]⟩,⟨2,88405,0x110101000201,[.raw 2 0x35ddffd 8 0x134020137020304]⟩,⟨2,1739,0x110201010001,[.raw 2 0x35fddfd 10 0x1330224040135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5720.length) := [(4274,0,0),(8646,0,1),(8836,0,2),(8750,0,3),(8823,0,4),(8665,0,5),(9025,0,6),(8760,0,7),(8422,0,8),(8802,0,9),(8327,0,10),(8886,0,11),(8897,0,12),(4606,1,1),(9226,1,2),(0x56e499,1,3),(8291,1,4),(8498,1,5),(9175,1,6),(8342,1,7),(8373,1,8),(8770,1,9),(8341,1,10),(9030,1,11),(8831,1,12),(0xa6aad,1,35),(0x2d6d4c,1,45),(0x1fe22c,1,52),(4729,2,2),(8587,2,3),(8223,2,4),(8386,2,5),(8833,2,6),(8406,2,7),(8447,2,8),(8321,2,9),(8551,2,10),(9041,2,11),(8575,2,12),(4301,3,3),(8673,3,4),(8607,3,5),(8587,3,6),(8617,3,7),(8618,3,8),(8588,3,9),(8618,3,10),(8595,3,11),(8616,3,12),(0xfbca4,3,14),(0x371b0,3,16),(51404,3,17),(0x189ad,3,20),(0x88f58,3,33),(83138,3,38),(0x13277e,3,46),(0x34167e,3,48),(0x1ac1ef,3,49),(0x189c13,3,53),(4676,4,4),(8806,4,5),(8793,4,6),(8819,4,7),(8554,4,8),(8715,4,9),(8310,4,10),(8422,4,11),(8722,4,12),(4375,5,5),(8791,5,6),(8366,5,7),(8554,5,8),(8714,5,9),(8784,5,10),(8372,5,11),(8502,5,12),(4926,6,6),(7876,6,7),(8139,6,8),(8482,6,9),(8475,6,10),(8432,6,11),(8325,6,12),(0x8bd0f,6,25),(0xf3f9e,6,35),(29975,6,43),(0x21b03c,6,45),(0x508881,6,48),(0x23ddaa,6,53),(0x2b165,6,57),(4531,7,7),(8772,7,8),(8830,7,9),(8455,7,10),(8797,7,11),(8919,7,12),(4429,8,8),(8937,8,9),(8768,8,10),(8636,8,11),(8796,8,12),(4298,9,9),(8376,9,10),(8442,9,11),(8669,9,12),(4773,10,10),(8409,10,11),(8184,10,12),(4486,11,11),(8744,11,12),(0x5f103,11,24),(4437,12,12),(0x1fc31,12,43),(0x68104,13,53),(62799,14,48),(0x379df,24,34),(0x5ebc2,24,35),(17688,24,40),(57310,24,45),(0x330c6,24,49),(0x817f4,24,53),(8114,24,54),(0x10eeee,24,57),(157,25,36),(27711,25,43),(0x42921,25,47),(0x98917,25,48),(0x9232a,25,53),(83058,25,56),(0x20247,29,45),(5239,31,31),(0x8a481,31,35),(0x408c3,31,48),(0x21e5c,31,52),(0x192ed,31,53),(0x63606,32,45),(0x2d9ee,33,35),(0x64507,33,45),(0x205a25,35,36),(10741,35,43),(0xd01b0,35,48),(0x7e528,35,55),(54509,36,43),(0x23d36,36,47),(0x2d92f6,36,53),(2591,38,43),(1218,40,43),(32410,43,45),(77125,43,48),(38345,43,49),(5518,43,51),(15814,44,44),(0x57150,44,45),(0x6f2f1,45,45),(0x8ab1f,45,47),(0x20df5,45,53),(0x4447b,45,55),(0x12d842,47,48),(0x45dcf,47,49),(59037,47,52),(0x86194,48,53),(0x189eab,48,55),(0x43c99,49,53),(0x13bb37,53,55),(25518,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![9,25,26,0,-5,1,40,-25,-19,-9,-7,5,-7]),(1602,![15,19,23,0,-1,-21,-21,22,1,4,-40,29,26]),(447,![10,31,-11,0,-17,17,3,28,29,-40,-9,-18,-16]),(77,![36,-16,7,0,19,-17,-15,19,-40,-39,25,4,-15]),(3271,![24,-1,-33,0,40,7,19,2,-10,10,-34,-20,8])]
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
theorem conclusion : AffineWireTree.Solves t5720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5720

namespace W113Vega13.C08.N5721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x56eaa,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,54824,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013602]⟩,⟨2,0x32463,0x1121001010011,[.raw 2 0x177ddf5 10 0x1360130012e06013202]⟩,⟨2,34217,0x1021011000011,[.raw 2 0x1f75ff5 10 0x1300201360132012e06]⟩,⟨2,36303,0x110201010001,[.raw 2 0x35fddfd 10 0x1330224040135020704]⟩,⟨2,0x1ef59,0x112011010001,[.raw 2 0x35f5dfd 8 0x133020704013502]⟩,⟨2,78346,0x1001011110002,[.raw 2 0x1f755ff 33 0x64373234042b0128032619250196236e193c181e0e02931501370136012f020108]⟩,⟨2,0x1a430,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5721.length) := [(7119,0,0),(14293,0,1),(14418,0,2),(13773,0,3),(13952,0,4),(14214,0,5),(14206,0,6),(13765,0,7),(13585,0,8),(14140,0,9),(14322,0,10),(14065,0,11),(14285,0,12),(6822,1,1),(14233,1,2),(14573,1,3),(13630,1,4),(13540,1,5),(13891,1,6),(14377,1,7),(13889,1,8),(14375,1,9),(14437,1,10),(14111,1,11),(14641,1,12),(14525,1,14),(53579,1,17),(0x3f683c,1,35),(0x223e19,1,53),(0x4bde11,1,54),(0x357a54,1,55),(7000,2,2),(13905,2,3),(13542,2,4),(14595,2,5),(14663,2,6),(14253,2,7),(13274,2,8),(13825,2,9),(14752,2,10),(13496,2,11),(13536,2,12),(6999,3,3),(14497,3,4),(14256,3,5),(14298,3,6),(13854,3,7),(14580,3,8),(14081,3,9),(13813,3,10),(14421,3,11),(13907,3,12),(65154,3,13),(0x56a68,3,14),(0x6e7b8,3,16),(0x3a46e,3,25),(0x3a683,3,36),(0x116d2f,3,45),(0xa35a5,3,47),(0x31ad35,3,48),(0x3b2b8,3,55),(7352,4,4),(13802,4,5),(13954,4,6),(14204,4,7),(14676,4,8),(14424,4,9),(13738,4,10),(14230,4,11),(14324,4,12),(7086,5,5),(13554,5,6),(14809,5,7),(14385,5,8),(13727,5,9),(13936,5,10),(14004,5,11),(13692,5,12),(6643,6,6),(14162,6,7),(14249,6,8),(14128,6,9),(14045,6,10),(0x4beb3,6,11),(14942,6,12),(0xe80d8,6,34),(0x53af7a,6,35),(0x7f281,6,45),(0x245f5f,6,47),(0x70ac0,6,51),(0x42828f,6,53),(0xc69f9,6,55),(7223,7,7),(14684,7,8),(13536,7,9),(13754,7,10),(14097,7,11),(13099,7,12),(7647,8,8),(13980,8,9),(13554,8,10),(14134,8,11),(13275,8,12),(7225,9,9),(14153,9,10),(14254,9,11),(14892,9,12),(7168,10,10),(14254,10,11),(14499,10,12),(6976,11,11),(14244,11,12),(0x68cd7,11,32),(0x1cb0e,11,43),(0x124952,11,54),(7414,12,12),(88292,12,43),(16372,13,35),(44147,13,43),(0x1b672,13,53),(77191,16,24),(31139,16,30),(7667,16,43),(26460,17,45),(0x349df,24,25),(0x255774,24,35),(0xe9d2c,24,36),(24033,24,43),(0x5fcc4,24,45),(0x11f69e,24,53),(0x7057e,24,54),(0xc65dc,24,55),(0x4ee76,25,32),(3667,25,33),(38546,25,43),(0x8c740,25,46),(0x21f9e,25,47),(0x10f2e6,25,48),(0x2fd75,25,51),(0xb91d9,25,53),(0x4b12f,30,53),(0x44e6e,30,55),(0x92cf1,32,35),(0x23e25,32,45),(0xb3beb,32,55),(0x6526f,33,45),(0x5680c,33,55),(41799,34,43),(0x1b020c,35,36),(54681,35,43),(23205,35,47),(0x18ea5e,35,48),(6479,37,43),(29313,43,44),(90194,43,53),(94726,43,55),(40589,45,45),(0x171916,45,54),(0x4c9dd,47,48),(0x375fd,47,49),(0x3c5a7,47,53),(0xb06c9,47,55),(40869,49,49),(0xa3fdd,49,53),(59405,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74985,![1,0,1,-1,-2,0,1,-4,-2,-1,3,-4,3]),(1847,![10,-10,39,-16,-26,32,-24,30,-8,-40,3,-22,-34]),(451,![16,-40,9,23,-15,-30,-21,20,-8,13,6,-3,22]),(631,![11,-14,-16,11,-12,16,-23,23,-8,-32,22,-40,5]),(1039,![18,4,15,-9,-17,-13,3,-18,-40,10,21,-3,27]),(1039,![1,-1,38,-8,-2,-4,-40,2,13,-16,-13,11,15]),(401,![22,-29,-17,-11,40,-6,-13,-11,-7,13,-23,-14,12]),(0x2cc22,![1,-1,-1,2,2,0,0,-1,-1,-4,1,4,0])]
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
theorem conclusion : AffineWireTree.Solves t5721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5721

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5721 : AffineWireTree.Solves t5721 goal := N5721.conclusion
theorem solve5720 : AffineWireTree.Solves t5720 goal := N5720.conclusion
theorem solve5719 : AffineWireTree.Solves t5719 goal := N5719.conclusion
theorem solve5718 : AffineWireTree.Solves t5718 goal := AffineWireTree.combine t5718 l5718 goal solve5719 solve5720
theorem solve5717 : AffineWireTree.Solves t5717 goal := N5717.conclusion
theorem solve5716 : AffineWireTree.Solves t5716 goal := AffineWireTree.combine t5716 l5716 goal solve5717 solve5718
theorem solve5715 : AffineWireTree.Solves t5715 goal := AffineWireTree.combine t5715 l5715 goal solve5716 solve5721
theorem solve5714 : AffineWireTree.Solves t5714 goal := N5714.conclusion
theorem solve5713 : AffineWireTree.Solves t5713 goal := N5713.conclusion
theorem solve5712 : AffineWireTree.Solves t5712 goal := AffineWireTree.combine t5712 l5712 goal solve5713 solve5714
theorem solve5711 : AffineWireTree.Solves t5711 goal := AffineWireTree.combine t5711 l5711 goal solve5712 solve5715
theorem solve5710 : AffineWireTree.Solves t5710 goal := N5710.conclusion
theorem solve5709 : AffineWireTree.Solves t5709 goal := N5709.conclusion
theorem solve5708 : AffineWireTree.Solves t5708 goal := AffineWireTree.combine t5708 l5708 goal solve5709 solve5710
theorem solve5707 : AffineWireTree.Solves t5707 goal := N5707.conclusion
theorem solve5706 : AffineWireTree.Solves t5706 goal := AffineWireTree.combine t5706 l5706 goal solve5707 solve5708
theorem solve5705 : AffineWireTree.Solves t5705 goal := N5705.conclusion
theorem solve5704 : AffineWireTree.Solves t5704 goal := AffineWireTree.combine t5704 l5704 goal solve5705 solve5706
theorem solve5703 : AffineWireTree.Solves t5703 goal := N5703.conclusion
theorem solve5702 : AffineWireTree.Solves t5702 goal := N5702.conclusion
theorem solve5701 : AffineWireTree.Solves t5701 goal := N5701.conclusion
theorem solve5700 : AffineWireTree.Solves t5700 goal := AffineWireTree.combine t5700 l5700 goal solve5701 solve5702
theorem solve5699 : AffineWireTree.Solves t5699 goal := N5699.conclusion
theorem solve5698 : AffineWireTree.Solves t5698 goal := N5698.conclusion
theorem solve5697 : AffineWireTree.Solves t5697 goal := AffineWireTree.combine t5697 l5697 goal solve5698 solve5699
theorem solve5696 : AffineWireTree.Solves t5696 goal := N5696.conclusion
theorem solve5695 : AffineWireTree.Solves t5695 goal := AffineWireTree.combine t5695 l5695 goal solve5696 solve5697
theorem solve5694 : AffineWireTree.Solves t5694 goal := N5694.conclusion
theorem solve5693 : AffineWireTree.Solves t5693 goal := AffineWireTree.combine t5693 l5693 goal solve5694 solve5695
theorem solve5692 : AffineWireTree.Solves t5692 goal := AffineWireTree.combine t5692 l5692 goal solve5693 solve5700
theorem solve5691 : AffineWireTree.Solves t5691 goal := AffineWireTree.combine t5691 l5691 goal solve5692 solve5703
theorem solve5690 : AffineWireTree.Solves t5690 goal := N5690.conclusion
theorem solve5689 : AffineWireTree.Solves t5689 goal := N5689.conclusion
theorem solve5688 : AffineWireTree.Solves t5688 goal := AffineWireTree.combine t5688 l5688 goal solve5689 solve5690
theorem solve5687 : AffineWireTree.Solves t5687 goal := AffineWireTree.combine t5687 l5687 goal solve5688 solve5691
theorem solve5686 : AffineWireTree.Solves t5686 goal := N5686.conclusion
theorem solve5685 : AffineWireTree.Solves t5685 goal := N5685.conclusion
theorem solve5684 : AffineWireTree.Solves t5684 goal := AffineWireTree.combine t5684 l5684 goal solve5685 solve5686
theorem solve5683 : AffineWireTree.Solves t5683 goal := AffineWireTree.combine t5683 l5683 goal solve5684 solve5687
theorem solve5682 : AffineWireTree.Solves t5682 goal := AffineWireTree.combine t5682 l5682 goal solve5683 solve5704
theorem solve5681 : AffineWireTree.Solves t5681 goal := N5681.conclusion
theorem solve5680 : AffineWireTree.Solves t5680 goal := N5680.conclusion
theorem solve5679 : AffineWireTree.Solves t5679 goal := N5679.conclusion
theorem solve5678 : AffineWireTree.Solves t5678 goal := AffineWireTree.combine t5678 l5678 goal solve5679 solve5680
theorem solve5677 : AffineWireTree.Solves t5677 goal := AffineWireTree.combine t5677 l5677 goal solve5678 solve5681
theorem solve5676 : AffineWireTree.Solves t5676 goal := N5676.conclusion
theorem solve5675 : AffineWireTree.Solves t5675 goal := N5675.conclusion
theorem solve5674 : AffineWireTree.Solves t5674 goal := AffineWireTree.combine t5674 l5674 goal solve5675 solve5676
theorem solve5673 : AffineWireTree.Solves t5673 goal := N5673.conclusion
theorem solve5672 : AffineWireTree.Solves t5672 goal := AffineWireTree.combine t5672 l5672 goal solve5673 solve5674
theorem solve5671 : AffineWireTree.Solves t5671 goal := AffineWireTree.combine t5671 l5671 goal solve5672 solve5677
theorem solve5670 : AffineWireTree.Solves t5670 goal := AffineWireTree.combine t5670 l5670 goal solve5671 solve5682
theorem solve5669 : AffineWireTree.Solves t5669 goal := N5669.conclusion
theorem solve5668 : AffineWireTree.Solves t5668 goal := N5668.conclusion
theorem solve5667 : AffineWireTree.Solves t5667 goal := AffineWireTree.combine t5667 l5667 goal solve5668 solve5669
theorem solve5666 : AffineWireTree.Solves t5666 goal := N5666.conclusion
theorem solve5665 : AffineWireTree.Solves t5665 goal := N5665.conclusion
theorem solve5664 : AffineWireTree.Solves t5664 goal := AffineWireTree.combine t5664 l5664 goal solve5665 solve5666
theorem solve5663 : AffineWireTree.Solves t5663 goal := AffineWireTree.combine t5663 l5663 goal solve5664 solve5667
theorem solve5662 : AffineWireTree.Solves t5662 goal := N5662.conclusion
theorem solve5661 : AffineWireTree.Solves t5661 goal := AffineWireTree.combine t5661 l5661 goal solve5662 solve5663
theorem solve5660 : AffineWireTree.Solves t5660 goal := N5660.conclusion
theorem solve5659 : AffineWireTree.Solves t5659 goal := N5659.conclusion
theorem solve5658 : AffineWireTree.Solves t5658 goal := N5658.conclusion
theorem solve5657 : AffineWireTree.Solves t5657 goal := N5657.conclusion
theorem solve5656 : AffineWireTree.Solves t5656 goal := N5656.conclusion
theorem solve5655 : AffineWireTree.Solves t5655 goal := AffineWireTree.combine t5655 l5655 goal solve5656 solve5657
theorem solve5654 : AffineWireTree.Solves t5654 goal := AffineWireTree.combine t5654 l5654 goal solve5655 solve5658
theorem solve5653 : AffineWireTree.Solves t5653 goal := AffineWireTree.combine t5653 l5653 goal solve5654 solve5659
theorem solve5652 : AffineWireTree.Solves t5652 goal := N5652.conclusion
theorem solve5651 : AffineWireTree.Solves t5651 goal := N5651.conclusion
theorem solve5650 : AffineWireTree.Solves t5650 goal := AffineWireTree.combine t5650 l5650 goal solve5651 solve5652
theorem solve5649 : AffineWireTree.Solves t5649 goal := AffineWireTree.combine t5649 l5649 goal solve5650 solve5653
theorem solve5648 : AffineWireTree.Solves t5648 goal := N5648.conclusion
theorem solve5647 : AffineWireTree.Solves t5647 goal := AffineWireTree.combine t5647 l5647 goal solve5648 solve5649
theorem solve5646 : AffineWireTree.Solves t5646 goal := N5646.conclusion
theorem solve5645 : AffineWireTree.Solves t5645 goal := AffineWireTree.combine t5645 l5645 goal solve5646 solve5647
theorem solve5644 : AffineWireTree.Solves t5644 goal := AffineWireTree.combine t5644 l5644 goal solve5645 solve5660
theorem solve5643 : AffineWireTree.Solves t5643 goal := N5643.conclusion
theorem solve5642 : AffineWireTree.Solves t5642 goal := N5642.conclusion
theorem solve5641 : AffineWireTree.Solves t5641 goal := N5641.conclusion
theorem solve5640 : AffineWireTree.Solves t5640 goal := AffineWireTree.combine t5640 l5640 goal solve5641 solve5642
theorem solve5639 : AffineWireTree.Solves t5639 goal := AffineWireTree.combine t5639 l5639 goal solve5640 solve5643
theorem solve5638 : AffineWireTree.Solves t5638 goal := AffineWireTree.combine t5638 l5638 goal solve5639 solve5644
theorem solve5637 : AffineWireTree.Solves t5637 goal := N5637.conclusion
theorem solve5636 : AffineWireTree.Solves t5636 goal := N5636.conclusion
theorem solve5635 : AffineWireTree.Solves t5635 goal := N5635.conclusion
theorem solve5634 : AffineWireTree.Solves t5634 goal := N5634.conclusion
theorem solve5633 : AffineWireTree.Solves t5633 goal := AffineWireTree.combine t5633 l5633 goal solve5634 solve5635
theorem solve5632 : AffineWireTree.Solves t5632 goal := AffineWireTree.combine t5632 l5632 goal solve5633 solve5636
theorem solve5631 : AffineWireTree.Solves t5631 goal := AffineWireTree.combine t5631 l5631 goal solve5632 solve5637
theorem solve5630 : AffineWireTree.Solves t5630 goal := AffineWireTree.combine t5630 l5630 goal solve5631 solve5638
theorem solve5629 : AffineWireTree.Solves t5629 goal := AffineWireTree.combine t5629 l5629 goal solve5630 solve5661
theorem solve5628 : AffineWireTree.Solves t5628 goal := AffineWireTree.combine t5628 l5628 goal solve5629 solve5670
theorem solve5627 : AffineWireTree.Solves t5627 goal := AffineWireTree.combine t5627 l5627 goal solve5628 solve5711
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
    have v5515 : Valid t5515 x := by
      refine push_valid 38 t4607 ⟨negLinear l4607, true⟩ x v4607 ?_
      change 0 < evalLinear (negLinear l4607) x
      rw [evalLinear_neg, e4607]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e5515 : evalLinear l5515 x = signedMass w 880 := eval_mask w 880 l5515 (by decide +kernel)
    have v5583 : Valid t5583 x := by
      refine push_valid 38 t5515 ⟨negLinear l5515, true⟩ x v5515 ?_
      change 0 < evalLinear (negLinear l5515) x
      rw [evalLinear_neg, e5515]
      exact neg_pos.mpr (hneg 880 (by decide))
    have e5583 : evalLinear l5583 x = signedMass w 6739 := eval_mask w 6739 l5583 (by decide +kernel)
    have v5625 : Valid t5625 x := by
      refine push_valid 38 t5583 ⟨negLinear l5583, true⟩ x v5583 ?_
      change 0 < evalLinear (negLinear l5583) x
      rw [evalLinear_neg, e5583]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e5625 : evalLinear l5625 x = signedMass w 3665 := eval_mask w 3665 l5625 (by decide +kernel)
    have v5626 : Valid t5626 x := by
      refine push_valid 38 t5625 ⟨l5625, false⟩ x v5625 ?_
      change 0 ≤ evalLinear l5625 x
      rw [e5625]
      exact hpos 3665 (by decide)
    have e5626 : evalLinear l5626 x = signedMass w 3397 := eval_mask w 3397 l5626 (by decide +kernel)
    have v5627 : Valid t5627 x := by
      refine push_valid 38 t5626 ⟨l5626, false⟩ x v5626 ?_
      change 0 ≤ evalLinear l5626 x
      rw [e5626]
      exact hpos 3397 (by decide)
    exact solve5627 x (fun j => hw.nonneg _) (weights_mass w hw) v5627
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
