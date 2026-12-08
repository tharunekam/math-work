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
def t5722 := AffineClosure.negative t5626 l5626
def l5722 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5723 := AffineClosure.positive t5722 l5722
def l5723 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5724 := AffineClosure.positive t5723 l5723
def l5724 : Linear 13 := ![1,1,1,-1,-1,1,-1,-1,-1,-1,1,1,-1]
def t5725 := AffineClosure.positive t5724 l5724
def l5725 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5726 := AffineClosure.positive t5725 l5725
def t5727 := AffineClosure.negative t5725 l5725
def l5727 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5728 := AffineClosure.positive t5727 l5727
def t5729 := AffineClosure.negative t5727 l5727
def t5730 := AffineClosure.negative t5724 l5724
def l5730 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5731 := AffineClosure.positive t5730 l5730
def l5731 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5732 := AffineClosure.positive t5731 l5731
def l5732 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5733 := AffineClosure.positive t5732 l5732
def l5733 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5734 := AffineClosure.positive t5733 l5733
def t5735 := AffineClosure.negative t5733 l5733
def t5736 := AffineClosure.negative t5732 l5732
def t5737 := AffineClosure.negative t5731 l5731
def l5737 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5738 := AffineClosure.positive t5737 l5737
def t5739 := AffineClosure.negative t5737 l5737
def l5739 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5740 := AffineClosure.positive t5739 l5739
def t5741 := AffineClosure.negative t5739 l5739
def t5742 := AffineClosure.negative t5730 l5730
def t5743 := AffineClosure.negative t5723 l5723
def l5743 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5744 := AffineClosure.positive t5743 l5743
def l5744 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t5745 := AffineClosure.positive t5744 l5744
def t5746 := AffineClosure.negative t5744 l5744
def l5746 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t5747 := AffineClosure.positive t5746 l5746
def t5748 := AffineClosure.negative t5746 l5746
def t5749 := AffineClosure.negative t5743 l5743
def t5750 := AffineClosure.negative t5722 l5722
def l5750 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5751 := AffineClosure.positive t5750 l5750
def l5751 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5752 := AffineClosure.positive t5751 l5751
def t5753 := AffineClosure.negative t5751 l5751
def t5754 := AffineClosure.negative t5750 l5750
end W113Vega13.C08

namespace W113Vega13.C08.N5726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,93513,0x11011000012,[.raw 2 0x3d75ff7 32 0x13602029337029331102b012a04a6240a1f6e180a167812018c111e1004f117]⟩,⟨2,38114,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x390c7,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x3f82e,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,32064,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,61400,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13202053805370a23021904130211020d0a0c1411]⟩,⟨2,20864,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2145b,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04012f02]⟩,⟨2,0x1e42d,0x1100100111102,[.raw 2 0x17df55f 32 0x29337029331102b012a04a6240a1f6e180a167812018c111e1004f117013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5726.length) := [(2779,0,0),(3667,0,1),(4220,0,2),(3804,0,3),(6097,0,4),(4117,0,5),(4707,0,6),(4004,0,7),(4443,0,8),(4415,0,9),(4232,0,10),(4209,0,11),(4322,0,12),(2354,1,1),(5759,1,2),(3673,1,3),(4694,1,4),(4286,1,5),(5776,1,6),(3633,1,7),(5206,1,8),(5198,1,9),(4473,1,10),(4084,1,11),(4965,1,12),(0x17b557,1,53),(2983,2,2),(4844,2,3),(4347,2,4),(4910,2,5),(4235,2,6),(3940,2,7),(4595,2,8),(4622,2,9),(4080,2,10),(3969,2,11),(4616,2,12),(2818,3,3),(4799,3,4),(5650,3,5),(3947,3,6),(4042,3,7),(5019,3,8),(5030,3,9),(3286,3,10),(5333,3,11),(5566,3,12),(2830,4,4),(4513,4,5),(3346,4,6),(4379,4,7),(3902,4,8),(3905,4,9),(4005,4,10),(4128,4,11),(4091,4,12),(2711,5,5),(3682,5,6),(4250,5,7),(4811,5,8),(4824,5,9),(3511,5,10),(5140,5,11),(5406,5,12),(2528,6,6),(5525,6,7),(4178,6,8),(4184,6,9),(6065,6,10),(4138,6,11),(3759,6,12),(0x2a89a6,6,55),(2360,7,7),(4970,7,8),(4991,7,9),(4954,7,10),(5045,7,11),(4942,7,12),(0x382870,7,36),(0x4be42,7,56),(2147,8,8),(4301,8,9),(4780,8,10),(4522,8,11),(4212,8,12),(2152,9,9),(4792,9,10),(4514,9,11),(4237,9,12),(2914,10,10),(4467,10,11),(4326,10,12),(2615,11,11),(4651,11,12),(0x7400f9,11,36),(0x231e19,11,56),(0x7d2b4b,12,12),(0xa9174,12,24),(0x3ca8a,12,43),(0x2260b2,12,47),(0x197cf6,12,52),(0x5e0d5,12,55),(0x58d35f,12,56),(0x88429,14,47),(0x2918f,14,51),(0x66892,14,52),(24164,14,54),(0x2486b,15,36),(21335,16,43),(27731,17,36),(0x1d63d,17,45),(0x4a54c,17,52),(0x127c2d,18,36),(0x6a160,18,52),(79703,18,56),(0x2a114,19,36),(0x2d262,20,36),(0x50737,22,52),(0x1873ab,24,35),(0xf7be9,24,36),(994,24,43),(0x8db3b,24,45),(11536,24,51),(0x5a940,24,52),(10459,24,55),(93856,24,56),(0x1dc56,25,29),(0x4bf2f,25,51),(0x3c2c6,25,52),(18317,25,54),(1555,25,56),(0x6e077,26,36),(0xc6c55,28,36),(0x24504,29,35),(0x2b819,31,52),(0x5280c,32,45),(0xd12ad,32,53),(0x3c942,33,36),(32728,34,43),(0x11b642,35,45),(0x4480e,35,47),(1756,35,50),(0xb6e61,35,56),(0x1e5711,36,44),(4143,38,56),(30657,40,56),(592,43,43),(32003,43,47),(59906,43,48),(43760,43,50),(77714,43,51),(21246,43,52),(18837,43,55),(0x84f11,44,56),(0x33839,45,45),(0x2e1915,45,56),(54538,46,53),(48694,47,49),(0x32385,48,55),(0x211ce,49,52),(0x4f866,49,55),(0x52145,50,55),(0x2a495,52,55),(0x13e7d9,52,56),(0x586f5,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20f08,![0,3,4,-1,1,0,0,-2,0,0,-1,-2,0]),(172,![2,-31,-40,10,-5,4,-4,23,-3,-3,8,24,0]),(0x1c579,![1,1,-2,1,-2,4,-2,-3,0,0,0,-1,0]),(116,![28,40,-10,-2,-28,-28,-20,24,-13,-13,26,-5,0]),(14797,![1,3,1,2,-1,0,0,-4,0,0,1,-4,2]),(1137,![9,14,-13,-37,-14,-37,31,15,-3,-3,40,-12,-14]),(695,![11,28,-10,27,-19,19,-29,29,-27,-27,12,-8,-40])]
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
theorem conclusion : AffineWireTree.Solves t5726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5726

namespace W113Vega13.C08.N5728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x15459d08092310258b1e0e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x593d25b92a59e47289e482,0x11011000012,[.raw 2 0x3d75ff7 32 0x13602029337029331102b012a04a6240a1f6e180a167812018c111e1004f117]⟩,⟨2,0xeec9f726b5dc9998e20c98,0x210010000111,[.raw 2 0x3df7fd5 8 0x13902012c020c04]⟩,⟨2,0x3ce81f10d1b5aaa73be77c,0x110020000111,[.raw 2 0x35fffd5 14 0x1390201340132012d020c02060a]⟩,⟨2,0x47517ca6651d665fe5f8ea,0x1101021010011,[.raw 2 0x177ddf5 14 0x1390134012d020c02060a013202]⟩,⟨2,0x222dfa736106210d981c98,0x10010200111,[.raw 2 0x3df7fd5 12 0x12f0224022306012c020c04]⟩,⟨2,0x3a636c982c73da2381ecba,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x1a4d60e6925bd634f4d312,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x17a0a9549d4c70670167e8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x974dbe20d8bf9e252605a,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x5377bb7c1ac07031c647b8,0x1011011000012,[.raw 2 0x1d75ff7 31 0x130022837193505321e2d052c012b4624142302190e1802120a113c033c1b]⟩,⟨2,0x9ccdc1fe3a7d28c7ae65a,0x1121111000,[.raw 2 0x3f5d57f 14 0x1340132012d0206080139020c04]⟩,⟨2,0xad75ae04f9cb21e1d1468,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x1380134012d020608013502]⟩,⟨2,0x159006b76ed5e36f9b21b6,0x1001121111000,[.raw 2 0x1f5d57f 14 0x1340132012d020c02060a013902]⟩,⟨2,0x19c090e46b4610b882d722,0x100100111102,[.raw 2 0x37df55f 31 0x2837193505321e2d052c012b4624142302190e1802120a113c033c1b013002]⟩,⟨2,0x31c1a370aedfc413b3caaa,0x1100100111102,[.raw 2 0x17df55f 32 0x29337029331102b012a04a6240a1f6e180a167812018c111e1004f117013602]⟩,⟨2,0x15924086688646b759442,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040138020104]⟩,⟨2,0x93d414b558407b1188de0,0x121001011001,[.raw 2 0x377dd7d 10 0x1330203040138020104]⟩,⟨2,0x135d881152e1191fcc98ec,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x370c484fb068c14bd66ce8,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2745a5fc5d746952f92b70,0x1001010121010,[.raw 2 0x1f77777 24 0x1340201963801962d072b012a012646213c203c0e02c511]⟩,⟨2,0x1c8a0fc87ed47a868122ac,0x1001020111010,[.raw 2 0x1f7f577 17 0x134020139013801320131022d0406020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5728.length) := [(0x6245a134ff3d31c4665944,3,40),(0x13bad1f0d6c7dde29c5f82,3,41),(0xee778f7de1c14115772ba4,6,29),(0x29f10d3d861c99da4b34e,6,43),(0x4e86ee9a6a3d19c7e65da2,11,43),(0x3b65be1095996dc7bd1d74,12,43),(0x2371ce78f8da138e907d64,13,33),(0x2f7ee9e168fb367eced68,13,43),(0x18e0035e5ee5b32a500dd0,14,14),(0x3d7051b173900dfd975800,14,29),(0x6377005b2fc2cfe231c704,14,47),(0x13a823ab2f344e61bdfa95a,14,52),(0x8a1fd504816acf6edd06b4,14,57),(0x3bf365ed0a4a63af30fb6c,16,16),(0x36e6ae12211f2520493f8c,16,33),(0x67fc02a70722cf4f13d2b4,16,49),(0x175b941f0251b2cd866222,16,53),(0x3d6036d343a3b5282d000c,16,57),(0xec387c0d7f34632360af70,17,17),(0x2a263f52b8cc7306f171c0,17,19),(0x2253bb4ad9d73193624854,17,29),(0x1901b1985e899508a633f0,17,32),(0x30193278d5242eed5bebe0,17,33),(0x98540713175bdb416bcc90,17,52),(0x970511fb8c00d54043598,18,18),(0x916ab7e142498687c989fa,18,55),(0x2a8a6bddad51a4e9b69654,20,25),(0x20c2c19ba59eb12e9b98530,20,36),(0x11cdd211a22786d0d2b0c78,22,36),(0x6691085d28f940beec7858,23,55),(0x9e58e480a7b06ddf51c3f2,24,52),(0x6657e2fc7649ab13e3193c,24,56),(0x3b1f4097d60d9725abc872,24,57),(0x5a7e8c18cf1e97fbe4b124,25,29),(0x233ba601bb1d22b01f9224,25,45),(0x57ff7bca6013d5243915c4,25,47),(0x39e42462c9c41d6d1b3f60,25,51),(0x164a05251d6c2eb1efc6ece,26,52),(0xc1a2a0e963da6c051abb4,26,57),(0x1fb719c9be49fbe95c074a0,28,36),(0x28f0c110761c115e2d26ec,29,33),(0x9371a3a4be8e0096c18a3c,29,45),(0x89fc16a547672cbba04a0,30,33),(0x58b460ba57717215e440,30,43),(0xaa8d1f2d668f63e6291700,30,47),(0xb01e67cf962382e680e07a,30,55),(0xdb22ac2db133fb226fb5d2,31,52),(0x15e0fd2e0b085c3f24a9ac,31,55),(0x569bd9d1eeed83193259ee,31,57),(0x57abc38ce105d3d7d565fc,32,33),(0xf65c236ba513bc52289c0,33,33),(0x46627f96483c33745362,35,43),(0x15674dada21d40ae96606a,36,40),(0x2e627f059ec1868134a3a,36,43),(0x20bbc6d8122ec893816b,37,43),(0x7f3126a67e09764dbbc51,38,47),(0x98b600f93eeb2c8c5a501,38,54),(0xb5b40dee15ac443f05964,38,55),(0x2d67461013b83415a2b00,40,43),(0x5e742de98aa3ae458739b,40,48),(0x8eb17ca4595e4710be01c,40,54),(0x15a9941b9c89a6d070109b,40,55),(0x48450e6d4d2390c12e600,41,55),(0x18909af749813a4b6a7035,42,52),(0x2cd5df852018fb45b494d,43,48),(0x2796ff2043850a80422e54,43,52),(0x2955cc57b4b78599c0c43d,48,51),(0x17dc120965806549bc1b863,50,50),(0x5c29d4d4c353f4708dff17,56,56),(0x2bad05da9cd0a931c56b6ae,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5728

namespace W113Vega13.C08.N5729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x335e9a34d0ff903e,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013902]⟩,⟨2,0x1121f5e0ea6049620,0x11011000012,[.raw 2 0x3d75ff7 32 0x13602029337029331102b012a04a6240a1f6e180a167812018c111e1004f117]⟩,⟨2,0x11cb16c7c5bfc0de2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013902]⟩,⟨2,0x918076688ce0ced2,0x110010001112,[.raw 2 0x35f7f57 11 0x135021939012b012a1907]⟩,⟨2,0x825da42b2b9e4c3a,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13902012f020b04]⟩,⟨2,0x736ee580d6452972,0x121001010011,[.raw 2 0x377ddf5 13 0x12e0201390138013201310209]⟩,⟨2,0xc6aa76a826b02474,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x151de6b427359144,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x81974de0c2fd47b0,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1320201370134012d020c02060a]⟩,⟨2,0x8109ffb42e9536c6,0x1100100111102,[.raw 2 0x17df55f 32 0x29337029331102b012a04a6240a1f6e180a167812018c111e1004f117013602]⟩,⟨2,0x3bdfc1be604aeeca,0x1101001210011,[.raw 2 0x177ddf5 14 0x1370134012d020c02060a013202]⟩,⟨2,0x5fb0088e66b9c276,0x1001020111010,[.raw 2 0x1f7f577 12 0x1340201380135012d020608]⟩,⟨2,0x3329bfdfbf81c20,0x1001010121010,[.raw 2 0x1f77777 24 0x1340201963801962d072b012a012646213c203c0e02c511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5729.length) := [(0x9403172793a81c518,1,11),(0xe870096fd6290469c,1,14),(0x6e6400cea5ea1db0,1,16),(0x158ccceb1b3a38d74,1,17),(0x1e13b14a33cb393c5e,1,45),(0x185592663929971f8,2,32),(0x32af8571403ccc1dc,6,16),(0xe584ee9815cda8e1a,6,51),(0x3645dda9d64062830,11,33),(0x8bd4633041ba01ce4,11,55),(0x1a9f280a259dd72554,11,57),(0x4fbfee3d0432db328,12,13),(0xae2024caa6be6478,12,14),(0x7a55f9eb203481be6,12,52),(0x16861d5358a9a0aa,13,43),(0x2ce7596e914e2c18,14,17),(0x13b8b73bac1cd07a,14,43),(0x3d0e54d0f6f9ec11a,14,47),(0x32a48f965e2a31292,14,55),(0xc0cc655b90a6476,15,43),(0x6d1abd06185ea19c,16,17),(0x652d97749051a6d8,16,36),(0x3b90025e7e88b1c,16,43),(0xd899ebddd483779e,16,53),(0xc9fedbdef4beb216,16,55),(0x15f5d2470d1567114,17,17),(0x23ab3fd907171ddc,17,33),(0xe936dc95226e08d4,17,46),(0xe67455b63c65b442,17,47),(0x67e4ccbb7aaed130,17,49),(0x32b2f60df2916e24,17,55),(0x16622c420405444b8,18,36),(0x20ac22b5ade3b4ba,18,43),(0x493738a6267d2319c,20,35),(0x5615435dbb77eb548,20,36),(0x46bd3d60a77b3cbe4,22,36),(0x119fe93264dabb38,22,52),(0x12e87a9798f4372e,24,49),(0x66782bc94e675e18,24,55),(0x229d68075a0f9fc70,25,45),(0xd85c5acbc46385f6,25,55),(0x3c3505a119c419d02,26,52),(0x3f53f53e641f0704,27,53),(0x26a0a6e64aa3c4f8,28,36),(0x54d5fbf836fe3972,28,53),(0x7120ab5f2f08d88,29,43),(0x392a850d4d1a0c96,30,55),(0x4cce06d6cd707ea0,31,53),(0x3622afd7d91845e8,32,33),(0xcec827e834d152,32,43),(0x29a63d355ed00ff3e,32,53),(0x273e1f7ae31c3d834,33,36),(0x1d946ab038d518ec2,33,52),(0x2a5bc0939b124f68c,35,50),(0xbac0a3647a1b28dde,36,39),(0x10d1ec1da477556042,36,55),(0x5c1afbf87bda8f0ea,36,57),(0x2065b957b8c46cd,38,43),(0x11e4df98ccbeac5,40,43),(0x117879f7cd800aa,41,43),(0x114886743a060c5f,42,53),(0x13cd6650530f796e,43,45),(0x2876de986a704ddf,43,53),(0x27f9778210671d41,43,55),(0x2ec6cf5cbb3a8a8dd,45,45),(0x359a96cf0e34abeaf,45,49),(0x21ce81c7c7bdcdc8,45,53),(0x4669708513f823ea4,45,55),(0x2e816d19fce77a6a0,47,52),(0x2dcb626142a92aac8,48,52),(0x5c1f67f3dcee9418b,49,49),(0x28b16ba2c12f646d,49,52),(0x2011a87876254f978,50,53),(0x1b3de2143167c88ec,51,57),(0x6c2fe758fad4252f0,52,55),(0x1766b784dae063171,52,57),(0x3c09eed22a7951293,53,55),(0x3ec996342f7ab1419,55,55),(0x44c3238d6a1e6994c,56,57)]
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
theorem conclusion : AffineWireTree.Solves t5729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5729

namespace W113Vega13.C08.N5734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d51d5dd4855c922bdfed6c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x6ef7da0b2cabe5de22fff4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,0x1404b52d59e1fb147bbe958,0x11021000011,[.raw 2 0x3d7dff5 23 0x136020a3b05390534052c1424021902180411020f0f13]⟩,⟨2,0xac1d253361f3b442bddef4,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x5db592666b226a1b2bf9ac,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x35b306c703a90ddb47ed24,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x4e46af54d3f19dd84a4b68,0x110020000111,[.raw 2 0x35fffd5 29 0x13b0202933719327d2c0128042632206e195a1732140a113210058a17]⟩,⟨2,0x1e1c790b2c72edf6a2f3324,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0xc69781ab8d84a9f4cd6c98,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xa5a8286768535b7ffc0778,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x1a8be9d3e2c0cd049e3e68,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x40d669bf39eb98e01e2e98,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xebc789a1c056ba3f7c9558,0x1100120111100,[.raw 2 0x17df55f 23 0xa3b05390534052c1424021902180411020f0f13013602]⟩,⟨2,0x440905df77b30ba362d6d8,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,0x3393da98dbc2d400db07d8,0x1010010101112,[.raw 2 0x1df7757 14 0x12f02240223020c02030a012d02]⟩,⟨2,0x10249cdc4efcfa6e1e85f18,0x1001020111010,[.raw 2 0x1f7f577 23 0x13402053b05390f320f2d142402200219060e0a061413]⟩,⟨2,0x2fac07f430258df460f950,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x1380201fa3b7d39039032322d02de2c042a012632234610280f058a15]⟩,⟨2,0x7016931db2e3c35c82b1b0,0x1001121111000,[.raw 2 0x1f5d57f 29 0x2933719327d2c0128042632206e195a1732140a113210058a17013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5734.length) := [(0x5f59a702cb3588bffa1cd8,12,43),(0x17141e10df7aae71ee2b030,13,47),(0x343887b52885d6e780d0bd8,13,58),(0x74c80d439dad95328ad130,14,32),(0xb06fbebfa02d699c1f5bb8,16,16),(0x3e5bffe749ddc2d27987b6,16,43),(0x1b1d3e5e47ffdeb7d9455b0,16,53),(0x260e2259ff450cb907058b8,16,59),(0x14a9872c60e685c7fdcdcb8,17,17),(0x18fa75f3080dd32fa527bc0,17,25),(0x22317f9c151a61c4bc78c90,17,29),(0x1332b866a950ede32d96c0,17,32),(0x1da1ac8b00065e866e210e8,17,46),(0x3a801c53c034f1f5d0c238,17,51),(0x49b4693c01aa511bbe41698,17,52),(0x59ac87ac6f67650a807700,18,18),(0xc7c2b7bfff65afe9881c0,18,32),(0xe1c6b474c18f94ddc1dcf8,18,58),(0x4c5e23d732beaa5ced4160,19,19),(0xf5c8e218365ee8c547408,19,43),(0x1f7cbbbcd931ac0af69390,19,45),(0x51f6ea15ecd95f1f7e46f8,19,58),(0x435f8b7db2d5accc060f010,20,36),(0x33a468f5779c4db12339bb8,21,48),(0x3b10027e4425edbb72d830,21,58),(0x3bcb2a3f42cc871b2a329f0,22,36),(0x25521dd21b5da124a74ae0,22,48),(0x7067b41f4244b1984d2f70,22,55),(0x4e3c4196ef381b54cf54f0,23,35),(0x2b12f9e5636b861b8f0808,24,59),(0x765400bbeb140a4437d41f0,25,47),(0x12eb885ea544956f813bee8,25,58),(0xfe071ebb547a6a9ccdbc38,26,52),(0x1c79367fea7f5e7fec73228,27,59),(0x765b76fc2b2b1532ce8a00,28,36),(0x37e1dcde8a7634eccad5518,28,54),(0xfc6e2e48246fac25533788,28,58),(0x6e16943ac36b5ec2fa070,29,31),(0x24169a5312073dd0aa11e50,29,45),(0x4b9ec18ddaf9ef1708c310,31,32),(0x67928beb4887a6502c48f8,31,51),(0xbbc586e4c0e97aef8cb1b0,32,32),(0x29ee5738babf77d1b2ab90,32,33),(0x37cb746bc7c99930ea40,32,40),(0x1121d219fc834954a8c528,32,42),(0x1dbd9d89a8816a2233bb94,32,43),(0x1095e4db039269b6d76240,32,45),(0x2a7ccf2df9c44aab436f40,33,48),(0xe6699a87ee534199b84950,33,54),(0x12316795039fce96d36ecf0,33,58),(0x14c05dda112663b6fe99db0,35,40),(0x1c4d1c920ed54eb2e08920,35,42),(0x1ff228708a5e504085a236,35,43),(0x1b35a9cc2ad5f170f0c1d08,36,40),(0x537c31dc6d977c56cd8560,36,41),(0x1003515cae4bd022382c1,38,43),(0x51e9d19bbfaf2b2b6709e4,38,47),(0x19a2234d517bd196ba9968,38,59),(0x36fc55eadc176010a75f6,40,43),(0xc454df88b5513e03840fc,40,50),(0x3c5e44f26a7ebb1a04596c,40,58),(0x1f1e68f0925b463e4a622,41,43),(0x212e1523af8007ae6f75f8,42,52),(0x2bb1cbbd63d0d4197a44b8,42,58),(0x8026abcfe66a91587d4184,43,45),(0x97896c29e31fe2328ef804,43,51),(0xe7876097875144a9b9b95e,43,52),(0x4a910dbbb881f1895e4b15,43,57),(0x29b9d6765799b9d6f1a340,43,58),(0x10cff3c2a687806129235f8,44,45),(0x1446b1c00d50e13d8638610,48,48),(0x893a0a271e650af89f35d66,54,54),(0x282f30f4fc51007fab20620,57,57),(0x3dc2f2cc20f4d60dfa71788,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5734

namespace W113Vega13.C08.N5735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1942a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,59098,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1b35a,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04012f02]⟩,⟨2,904,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013b02]⟩,⟨2,62653,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x27df8,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,37148,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13b02012f020b04]⟩,⟨2,81287,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x23f1d,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013b02]⟩,⟨2,0x1e4d8,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,38922,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202040133022404]⟩,⟨2,70402,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x138020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5735.length) := [(6837,0,0),(13701,0,1),(12809,0,2),(13256,0,3),(12609,0,4),(13252,0,5),(12804,0,6),(12828,0,7),(13357,0,8),(13175,0,9),(13478,0,10),(13679,0,11),(13175,0,12),(7409,1,1),(14180,1,2),(10968,1,3),(13469,1,4),(12664,1,5),(14423,1,6),(12429,1,7),(13088,1,8),(13411,1,9),(13739,1,10),(13492,1,11),(14030,1,12),(0x53ea3,1,14),(0x13a4e7,1,45),(0xb9394,1,47),(0xecdf4,1,57),(7194,2,2),(11508,2,3),(14963,2,4),(12711,2,5),(15643,2,6),(12343,2,7),(13255,2,8),(13561,2,9),(12131,2,10),(13938,2,11),(13820,2,12),(8033,3,3),(13021,3,4),(13267,3,5),(12153,3,6),(13246,3,7),(13474,3,8),(12999,3,9),(13601,3,10),(13552,3,11),(13217,3,12),(7567,4,4),(13395,4,5),(13546,4,6),(12525,4,7),(12599,4,8),(12827,4,9),(11990,4,10),(13787,4,11),(14404,4,12),(6793,5,5),(12912,5,6),(12877,5,7),(13609,5,8),(13585,5,9),(13135,5,10),(13004,5,11),(14136,5,12),(6936,6,6),(13972,6,7),(12349,6,8),(12787,6,9),(13604,6,10),(12893,6,11),(12951,6,12),(6831,7,7),(13963,7,8),(13770,7,9),(13908,7,10),(12661,7,11),(12745,7,12),(6553,8,8),(13188,8,9),(13710,8,10),(12540,8,11),(12902,8,12),(6670,9,9),(13425,9,10),(12599,9,11),(13201,9,12),(6690,10,10),(13569,10,11),(11489,10,12),(7003,11,11),(14006,11,12),(0x1bac03,11,54),(0x455c1d,11,58),(0x36d61,11,59),(7017,12,12),(58874,12,43),(83189,12,47),(66651,14,32),(10102,14,43),(0x96d56,16,36),(0x2d24d,17,51),(0xc45e6,17,52),(31201,22,36),(8889,24,43),(4870,25,43),(0x7a121,28,36),(0x77ec5,29,35),(0xe09b0,32,45),(0x20de9,32,47),(0x56d9e,32,54),(0x45cfd,32,57),(17968,32,58),(0x97847,34,35),(0x20fea7,34,36),(0x1a33eb,35,36),(0x8f0be,35,45),(0x1c4036,35,47),(0x3a782b,35,52),(0x140322,35,53),(0x1446ca,35,54),(0x69a4d,35,57),(0x2f6f4,35,58),(0xe24ff,36,44),(0x11e3eb,36,46),(0x1b7937,36,50),(89363,36,51),(0x3810d0,36,52),(0x1cf13b,36,53),(0xffd05,36,54),(0x3a775f,36,58),(4345,37,43),(15543,38,54),(397,40,43),(1448,41,43),(549,42,43),(18702,43,45),(18567,43,48),(29599,43,51),(26854,43,57),(0x28408,45,52),(0xc20dc,45,54),(0x40df8,45,56),(0x7bb67,45,59),(0x10dd10,46,58),(0x2c5ba,47,47),(0x23dd51,47,48),(0x78f0b,47,49),(0x1c2ee0,47,52),(0x5c6c4,47,56),(0x83b89,51,58),(0x9cf79,52,54),(0x125c37,52,57),(0x85014,52,58),(0x206ea7,52,59),(0x87c06,54,56),(0x5076f,55,56),(0x6f579,56,58),(0x2d757,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(306,![27,-3,-40,15,-32,18,-37,-14,11,10,7,7,9]),(0x2065a,![0,2,-1,1,0,2,0,1,0,0,-4,2,-3]),(93,![1,-23,9,-10,0,-16,-2,-13,-2,-2,40,-16,35]),(398,![12,40,12,-27,-1,4,-3,-19,-5,-4,-2,20,21]),(286,![11,3,2,32,-5,-27,11,-10,-16,-21,23,40,-16]),(1457,![4,10,31,11,-6,11,-40,23,-23,-20,8,-15,-6]),(1458,![0,20,-3,-25,-40,-10,16,19,10,9,29,-13,-29]),(1210,![9,-27,-40,38,-23,5,-34,12,8,-4,13,-7,-15]),(641,![10,3,27,-3,-11,9,-20,9,-40,-3,20,-1,-7])]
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
theorem conclusion : AffineWireTree.Solves t5735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5735

namespace W113Vega13.C08.N5736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f4a7,0x11021000011,[.raw 2 0x3d7dff5 29 0x13602233a143914380f352334012b4624021e021816110210500b3c19]⟩,⟨2,82962,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,89812,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x1c96a,0x110020001111,[.raw 2 0x35fff55 27 0x13502193a14370534052d05250220081904130411020d0a0c2817]⟩,⟨2,25312,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013202]⟩,⟨2,0x1af34,0x1100120111100,[.raw 2 0x17df55f 29 0x233a143914380f352334012b4624021e021816110210500b3c19013602]⟩,⟨2,12204,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,96614,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,6704,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x21e97,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,16259,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04012f02]⟩,⟨2,25616,0x1001121110000,[.raw 2 0x1f5d5ff 27 0x193a14370534052d05250220081904130411020d0a0c2817013502]⟩,⟨2,66910,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,17514,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202040133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5736.length) := [(11382,0,0),(21497,0,1),(20954,0,2),(21674,0,3),(22025,0,4),(21732,0,5),(22809,0,6),(21742,0,7),(21686,0,8),(21371,0,9),(22427,0,10),(21742,0,11),(22254,0,12),(11081,1,1),(22380,1,2),(22207,1,3),(21896,1,4),(21979,1,5),(21449,1,6),(22041,1,7),(22004,1,8),(22356,1,9),(21642,1,10),(0x173e7a,1,11),(21708,1,12),(0x19500b,1,14),(0x49fecb,1,35),(0x20f77b,1,36),(0x15301d,1,45),(71118,1,51),(0x12453b,1,55),(76598,1,56),(0x5669e,1,57),(11669,2,2),(22132,2,3),(21746,2,4),(22253,2,5),(20704,2,6),(22273,2,7),(22249,2,8),(22238,2,9),(21530,2,10),(21996,2,11),(21786,2,12),(11060,3,3),(22050,3,4),(22039,3,5),(21608,3,6),(21837,3,7),(22049,3,8),(22202,3,9),(21564,3,10),(0x35c3ea,3,11),(21714,3,12),(0x3504ac,3,35),(0xd170e,3,45),(0xd4e52,3,54),(0x18bb97,3,56),(0x4ed60,3,58),(10995,4,4),(21998,4,5),(21892,4,6),(21924,4,7),(21947,4,8),(21723,4,9),(21955,4,10),(22072,4,11),(21956,4,12),(11033,5,5),(21489,5,6),(22030,5,7),(22009,5,8),(21945,5,9),(21771,5,10),(21964,5,11),(21842,5,12),(11700,6,6),(21732,6,7),(21604,6,8),(21819,6,9),(22551,6,10),(21490,6,11),(22162,6,12),(0x70bb8,6,54),(10988,7,7),(22017,7,8),(21985,7,9),(21847,7,10),(21849,7,11),(21939,7,12),(11020,8,8),(22008,8,9),(21773,8,10),(22046,8,11),(21847,8,12),(11324,9,9),(21689,9,10),(22158,9,11),(21673,9,12),(11153,10,10),(21538,10,11),(22168,10,12),(11283,11,11),(21646,11,12),(91154,11,43),(11051,12,12),(0x25eb4d,12,35),(0x125879,12,36),(89328,12,43),(0x15f32b,12,53),(12760,12,57),(13938,13,43),(0x25eff,16,17),(0x390a7,16,36),(13938,16,43),(0x83124,16,53),(0x3217a,16,57),(0xa451d,17,36),(0x822e4,17,45),(0xbf073,17,52),(63477,17,54),(72851,20,35),(0xc0129,20,36),(0x2092d,22,52),(0x25527,22,56),(0x322db,26,52),(0x1879e3,29,36),(4296,29,56),(0xeb174,32,36),(0x22a7f,32,53),(0x1aa17,32,57),(18074,33,45),(65621,33,54),(0x1059a5,34,35),(0x526b4a,34,36),(0x113a6e,34,52),(0x79e32,34,56),(0x20504f,35,45),(0x28bc92,35,47),(0x69c13,35,48),(36318,36,43),(0x11d117,36,47),(0x325fc3,36,52),(31526,43,45),(2733,43,48),(14973,43,51),(13353,43,52),(3949,43,55),(8803,43,57),(4131,43,58),(0x2a9b1,47,52),(59367,47,55),(0x3dc7a,47,58),(0x9062e,51,53),(70580,52,53),(90528,52,57),(0x6e490,53,58),(0xa7201,54,54),(0x7bfaa,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50607,![1,-1,-4,1,-1,1,4,-1,1,-1,1,-2,0]),(0x1b246,![2,1,1,-1,1,-1,3,-4,-2,-1,2,4,0]),(366,![21,-22,-1,-6,10,2,-18,3,0,-40,8,-3,11]),(2863,![8,1,-26,21,14,-2,-4,-13,0,5,-18,40,-15]),(1340,![30,-15,-37,-12,3,-11,40,-8,-10,-10,17,-12,8]),(809,![14,-40,-4,31,-1,-16,-34,25,-10,-20,11,-8,2]),(2341,![6,5,17,-1,-11,-40,4,-2,3,12,13,19,6])]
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
theorem conclusion : AffineWireTree.Solves t5736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5736

namespace W113Vega13.C08.N5738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x56d41458f2ad9e650a30,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x25e76f9b909e9fc38f26,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x10949e1932ae1f84d69ca,0x11021000011,[.raw 2 0x3d7dff5 27 0x136020a3a053705350534052d1e241423022006180211140b1417]⟩,⟨2,0x10050a0a8a8174f9102ea,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x75a005ea168c8197d2a4,0x120010001111,[.raw 2 0x37f7f55 12 0x13502013901330132040c08]⟩,⟨2,0x55041432c5beca416666,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013a02]⟩,⟨2,0xa18be6b22976f086c6a2,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x2d33b3dde8bf9a4e209e,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0xcd797102abf5be7154a8,0x1121111000,[.raw 2 0x3f5d57f 37 0x193903db3704a636193403c23207e82c162b022601e61e01b41901dc181e170ca719013a02]⟩,⟨2,0x27c870d38d15938070fe,0x1021101110000,[.raw 2 0x1f5d5ff 12 0x13901330132040c08013502]⟩,⟨2,0x219bf9c1fae77a13fb80,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x5d9c1b2a4ae8b5dae0e,0x10010200111,[.raw 2 0x3df7fd5 12 0x12f0224022306012c020c04]⟩,⟨2,0x3801de1cf9e0b6e712fc,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,0x9bfba10654c27936a5e2,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x80129fb0e43ba60ff1be,0x1100120111100,[.raw 2 0x17df55f 27 0xa3a053705350534052d1e241423022006180211140b1417013602]⟩,⟨2,0x5a7b9d9752353f60a166,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0xa60fb77546c2408f828,0x110210001101,[.raw 2 0x35f7f5d 12 0x1320131012d060139020c04]⟩,⟨2,0x64b2e7a0f88bdc47c4,0x1001020111010,[.raw 2 0x1f7f577 12 0x13402013a0132012d020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5738.length) := [(0x16aa19580e3b5b0bd799c,3,19),(0x7dd9b776f3aa67548acc,3,30),(0x1bd16f3690a842f83dac,3,31),(0x4d62d2d1e440c54af114,3,40),(0x153f29042e51eca33b3a,3,41),(0x359e16350dad417d81b44,12,14),(0x459e1af71807a856e5e48,12,25),(0xc53b9b7919ea523c49cc,12,43),(0x52a3e564773a2e94ddd6,14,58),(0x421b0e6225c5760c12314,16,36),(0x2dc9ea39cf3250ea444e,16,43),(0x2bb70487a6dc2a36e8de4,16,53),(0x8b9042760684925c65b4,17,17),(0x12e81b9495df97267ede6,17,45),(0x23857e696bd063007ef9c,17,51),(0x31ca658ba1201da562e64,17,52),(0x1a999616c8a7129be3da4,17,55),(0x42edae2697408630d0e4c,17,57),(0x37cef730a1e76cb99b36a,17,58),(0x18d1db1ad3e2e1126879c,18,36),(0x4effbc827cb1e200d324,18,45),(0x1ad4998defd2068322f62,19,52),(0x1f1531db7e8a19ac1c6f0,20,35),(0x618d8b55259ac36e56920,20,36),(0x6954f55f7adbb24658fe,20,58),(0xb34551a696210561b4,22,55),(0x15a83a3550e668eaab42a,23,57),(0x727e672f737f9cde28,24,24),(0x131faa9a04bbb34a969da,25,47),(0x1315868b25b6d8a79ea2,25,57),(0x1d8ae2c166779c2d147b4,26,52),(0x35913c31c571c54a1970,26,58),(0xdd4931ff13e418554a98,27,57),(0x3a274d47fc2f5b6080808,28,35),(0x5f5dcbb299a7378f8ff0,28,36),(0x790d753d09e235dade488,29,35),(0x5b0ed30748427da3bc990,29,36),(0x77e5ae1c28044eda7b58,31,32),(0x8a1eef42c3d6ba8ca0de,31,51),(0x30457e501398495c67c0,32,33),(0x14240d50a34e742b36e62,32,47),(0x13448916fc9733d5c280a,32,54),(0x4cceba3371b3cf9e19cc,33,33),(0x97cd3fbc7c0736531dec,33,36),(0x105970ca7fb5c2739475e,33,45),(0x1e416513e848e1cfd854e,33,51),(0x10a59ef9d313447c75a44,33,55),(0xc47fd587af5fe2e000d6,33,56),(0x248f138ca0dd39594afe2,33,57),(0xece66c64508e9683868,35,42),(0xcd275b204059d1f33ef0,35,43),(0x25ba1c46637cc07147064,35,47),(0x607b9a79e421ef540bd8,36,40),(0x78cb8d33b8ff41ed2fca,36,43),(0x12950fc1c1a50cc36b4ae,36,52),(0x20db1f6ade3eba559230,38,57),(0x4250ee7cb38a4d9bee9,40,43),(0xfe4abf90bfa5ca01875,41,57),(0xaf80d4317192648d577,42,52),(0x22b53ac9e9397f3d56b2,42,57),(0x217c54807570a4b5de,43,43),(0x64bad8a66ad137a75a69,43,45),(0x1d24599e82a32c0b3c3c,43,51),(0x36976b4b801eb5c11503,43,52),(0x3c22a80b492fe51db1f2,43,55),(0x1d6bee8b1a7f52f370e3,43,58),(0x79fcc9da76bdfa6d89e8d,45,46),(0x65cca3e039352fc1dd264,47,56),(0x3d291ae18704ee97ddd1e,48,48),(0x2fc51da7738ca190a0ece,48,56),(0x51bc24c2abbb42b69d01c,49,58),(0x21a19986160a467c4434d,50,50),(0x6328da0acdd40dcd4c4b2,54,54),(0xb9a7412a4bb3e26ee7e6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5738

namespace W113Vega13.C08.N5740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,9898,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x32863,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020c04013b02]⟩,⟨2,26517,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a02012f020c020b06]⟩,⟨2,87636,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,27414,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x1fa70,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13a02013102]⟩,⟨2,85545,0x110010002111,[.raw 2 0x35f7fd5 8 0x13502013a020c04]⟩,⟨2,55062,0x1001120111000,[.raw 2 0x1f5f57f 8 0x137022204013b02]⟩,⟨2,55757,0x10210101100,[.raw 2 0x3df775f 10 0x13202012d020c020106]⟩,⟨2,69895,0x1010210101100,[.raw 2 0x1df775f 10 0x132020c04012d020104]⟩,⟨2,2561,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,2732,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,10860,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,83091,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020c04]⟩,⟨2,26872,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x1d30c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x138020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5740.length) := [(2492,0,0),(4906,0,1),(4573,0,2),(4394,0,3),(4621,0,4),(4568,0,5),(4703,0,6),(4751,0,7),(4499,0,8),(4590,0,9),(4647,0,10),(4736,0,11),(4616,0,12),(2057,1,1),(5385,1,2),(5692,1,3),(4817,1,4),(3948,1,5),(4783,1,6),(4461,1,7),(4537,1,8),(3762,1,9),(5053,1,10),(6000,1,11),(4694,1,12),(31251,1,45),(2474,2,2),(4407,2,3),(4844,2,4),(4723,2,5),(4566,2,6),(4412,2,7),(4553,2,8),(4912,2,9),(4528,2,10),(4805,2,11),(4696,2,12),(0xbdb91,2,52),(2256,3,3),(4961,3,4),(4795,3,5),(4917,3,6),(4031,3,7),(4500,3,8),(5398,3,9),(4285,3,10),(5076,3,11),(4715,3,12),(0xfac09,3,35),(0x47a44f,3,36),(0x17b7fe,3,51),(2470,4,4),(4517,4,5),(4954,4,6),(4260,4,7),(4421,4,8),(4732,4,9),(4528,4,10),(5341,4,11),(4734,4,12),(2649,5,5),(4235,5,6),(4407,5,7),(5133,5,8),(4173,5,9),(5139,5,10),(4019,5,11),(4635,5,12),(2471,6,6),(4838,6,7),(4369,6,8),(4924,6,9),(4272,6,10),(5121,6,11),(4680,6,12),(2720,7,7),(4701,7,8),(5004,7,9),(4690,7,10),(3905,7,11),(4599,7,12),(2458,8,8),(4674,8,9),(4836,8,10),(4100,8,11),(4705,8,12),(2198,9,9),(4705,9,10),(5008,9,11),(4694,9,12),(2314,10,10),(4197,10,11),(4673,10,12),(3165,11,11),(0x493c9,11,12),(0xdc3ff,12,12),(0x151d27,12,17),(69964,12,19),(206,12,43),(0x54d76,12,45),(0xc09d5,12,49),(0x43131d,12,52),(30296,13,43),(2940,14,43),(0x10277e,14,57),(0x320c9,16,35),(1784,17,32),(92062,17,35),(13901,17,43),(47863,17,51),(0x369cb,17,52),(0x2a230,17,57),(22494,18,43),(4833,19,43),(0xa8965,20,35),(13374,20,43),(2151,21,43),(7856,22,36),(0x6cbf7,22,52),(0xa862c,24,35),(7423,24,36),(6237,24,43),(12020,24,54),(3459,26,43),(8348,26,52),(1013,28,43),(0x4b618,29,35),(3242,29,43),(0x70934,32,45),(16231,32,58),(5030,33,43),(32377,33,57),(0x77de9,34,36),(0x2968e0,35,45),(0x450ac,35,51),(0x1c28c5,35,52),(64637,35,58),(0x6447fa,36,36),(0x213ae8,36,47),(0x2a1cb7,36,52),(0x197927,36,53),(0x3f1302,36,58),(0x207a2,45,48),(0x1320ba,45,57),(0xa0857,47,51),(0xb1c30,47,52),(0x133f98,47,59),(0x39483,51,53),(0x10b967,51,56),(0x2c0cf,51,58),(0x1ad630,52,58),(0x90de5,53,57),(45859,54,55),(62004,56,57),(0x1c8a6c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13929,![2,1,-4,1,-2,2,-2,-2,1,0,1,2,0]),(191,![5,-28,-19,-11,-22,15,-13,26,14,-9,8,-40,-3]),(0x1fadb,![1,2,-2,2,0,1,0,-2,0,-1,-1,4,0]),(216,![5,19,-21,24,2,6,-3,-22,0,-8,-7,40,0]),(579,![3,-5,9,-23,0,-8,24,-40,-2,18,28,10,0]),(784,![5,8,-7,-3,0,-40,28,28,-19,20,-15,18,0]),(1442,![24,40,22,-28,-21,-10,-22,12,-8,-28,21,13,0]),(976,![7,2,-26,11,-14,40,-40,-1,11,-14,-13,6,0]),(926,![3,-40,11,24,-5,-7,-2,7,6,-25,14,6,0])]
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
theorem conclusion : AffineWireTree.Solves t5740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5740

namespace W113Vega13.C08.N5741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2baeebaa64a48050c5405a,0x1102100111100,[.raw 2 0x17df55f 29 0x143b053505340533142f0a2d012b0a2216110e10020e0a0b3219013602]⟩,⟨2,0xdaf40331bdfdb2f9f61c8a,0x21011000011,[.raw 2 0x3f75ff5 23 0x13602503b032b02212020021602131e10040f200e5513]⟩,⟨2,0x1c48ba99bd0493322c7910,0x12011000011,[.raw 2 0x3df5ff5 29 0x13602143b053505340533142f0a2d012b0a2216110e10020e0a0b3219]⟩,⟨2,0x2d9abaefeeea6703aed06a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0202040136020b04]⟩,⟨2,0x1db5d6310364b432c894f6,0x1021011000011,[.raw 2 0x1f75ff5 29 0x130020f3b05390a350f330f2f052d012b0a2210200218041110103219]⟩,⟨2,0x153520b7feb7593e34febd8,0x120100111100,[.raw 2 0x37df55f 29 0xf3b05390a350f330f2f052d012b0a2210200218041110103219013002]⟩,⟨2,0x1625de83e4f7d4f3da111c,0x1120100111100,[.raw 2 0x17df55f 23 0x503b032b02212020021602131e10040f200e5513013602]⟩,⟨2,0x47960195c0046d290b69ac,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13b020533192f192c012b0c1e021b021a160e3c11]⟩,⟨2,0xb23fcf7924f58eca832418,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b0219380c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x93695c677e4d4783500fe4,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x13b020135020604]⟩,⟨2,0x4e45c6f540dbfce41d9694,0x2101111000,[.raw 2 0x3fdd57f 29 0x13a02143b053505340533142f0a2d012b0a2202110e10160e0a0b3219]⟩,⟨2,0x31545d7f58fe63ecb28a68,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x43adf9730f53e9f8de66bc,0x101001210001,[.raw 2 0x377ddfd 10 0x12d0223040127020c04]⟩,⟨2,0x1697752f5ce873779892c,0x1011011000012,[.raw 2 0x1d75ff7 35 0x1300201e13b193902f735193201af2f01c82d072b022a06a02404d823018c1102de17]⟩,⟨2,0x7d36f5924a0ba176f84130,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13102013a02]⟩,⟨2,0x50fe2e93c6d6de4cc90e9e,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020c04]⟩,⟨2,0xaeb034201756667892da6,0x1100121111000,[.raw 2 0x17dd57f 12 0x13702240223020b08012f02]⟩,⟨2,0x4edfec42526e08f0bf92c8,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x3288e3c14619371bf6eca,0x110210000111,[.raw 2 0x35f7fd5 12 0x12f0224020b06013b020604]⟩,⟨2,0x6e66880b9151024029f8dc,0x110010001112,[.raw 2 0x35f7f57 36 0x1350202933b01fa3a02f7301a2b152a03f42401c8230a200a190a150a1201961105a319]⟩,⟨2,0x829d24e5ec5d84d58d0e04,0x110010001121,[.raw 2 0x35f7f5d 8 0x135020139020c04]⟩,⟨2,0x55a5387745b41679e44c0e,0x1001010121010,[.raw 2 0x1f77777 27 0x134024b3b4b2f4b2d072b012a012602ac240a215a205a0e01fa15]⟩,⟨2,0x2e37cefc8360d8dafb2fe8,0x1101001110002,[.raw 2 0x177d5ff 14 0x12d0223020c06012f0224020306]⟩,⟨2,0xf72d6ccbf4bd1cfe9e32fe,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x138020132020b04]⟩,⟨2,0x5f2ecb390077f0b965dbdc,0x1001011020011,[.raw 2 0x1f75ff5 29 0x138020f3b05390a350f330f2f052d012b0a2210200218041110103219]⟩,⟨2,0x221fcab9f340112ca81736,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5741.length) := [(0x5ab6243508fa61a722b69c,13,14),(0xe4e8b716c4129d28ffaae,13,43),(0x19aed6ca92ddbda95bd1e10,13,48),(0xc1eb43f4595c8217630c9c,14,14),(0x838f070fc2a666f87799c,15,43),(0x2433619e8285c7f920e1578,16,16),(0xdc4932c5af8e311b6e3518,16,17),(0xc7b3f9c56cd53050f96f70,16,22),(0x210138cc04d152776974c4,16,31),(0x2c64cdaa68834c18af9d68,16,32),(0x2a4273b8038a2b68bf4c1c,16,33),(0x586e02d6df4d13254eed28,16,43),(0x4443331feaceaf5e3c9cd0,17,17),(0x15215ae25dbd7e19899254,17,18),(0xba3af1a538b1ec12a76a14,17,19),(0xeafbae34933a3265aeeed8,17,32),(0xcc6868fb3e5013f58089ec,17,35),(0xef4dd5cd23f927717c1afa,17,52),(0x1b0e204e91418def230c84,18,32),(0xc52e82b6d9d6a14545a8c,18,43),(0x2906088495835871c3a58e,19,43),(0x7ce4b9242a57957fa090d0,20,25),(0x171caf8fd63ce6c339bd7ea,20,50),(0x2b3ec00a0bb61313d2aac,21,24),(0x467c72bd744e3fedf815e6,22,55),(0x1b88a590bf6ac2923ad1a4,24,25),(0x4c3e7ae80dc2c36970142c,24,50),(0x4713bced8ff19d47398b48,25,26),(0x44cbd6ac2f251103e43a94,25,29),(0x83869679668a843bc95caa,25,47),(0x19e7714ad97ed7be293ae24,25,59),(0x2079e590c8e0589aa81fc2,26,43),(0x19f09a529aca4f171af4196,26,52),(0x6efc022a05483e3db70984,27,57),(0xc3da6ed14c2c7bd889ef8,28,43),(0x33750e80a6ce81fa23ee24,29,45),(0xd4a60df1a903f8796db8cc,30,33),(0x80aad4c5344bc16046dcfc,31,32),(0x9b0fd32589a591e8db18c8,32,32),(0xac3ccbe9d6c66ade2fa78,32,33),(0x16b867b6494ad6b8bffe4,32,42),(0x36c1d7971386a8f24e51dc,32,43),(0x452222d0efe62046a9c620,34,42),(0x7b78763ef0286a21573ee0,35,38),(0x53e210ed4bf27a6c15b072,35,42),(0x202833f18f5aade83e269e,36,38),(0x4d91d85a249bf6bd8d5be0,36,40),(0xffa3a0312f272ca72b7f6,38,47),(0x19d1f32958bf1ffa9b3630,38,53),(0x1a2dfd14cf245a55bf6100,38,58),(0xaa9e54d146c7643d7ba24a,38,59),(0x3fe57c9430322308717f2,40,43),(0x4057e413e529a2d1b9d38c,40,53),(0x1ea00d8f0f58e40da5e0c4,40,59),(0x1487dce54c8250943e50a0,41,45),(0xcf2a7ad31dff1bf795489,41,53),(0x26eee35219990113b83ee7,41,57),(0x3e17fd1c1d693e1353d675,41,58),(0x209fcb4c971f06d9babc24,42,47),(0x2621d4f30c7a620a454ef,42,53),(0x3c916b1f254a0201b2d647,42,57),(0xc2296d38fdfa4704b9abb,42,59),(0x1566741f35c73ebbe0c82,43,43),(0x250fe201d6190a4e610cf,43,52),(0xfb02fdc6102110f831b9e,48,48),(0x335cd12f31316f238390449,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5741

namespace W113Vega13.C08.N5742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1f95df9b18ee9826f050,0x21011000011,[.raw 2 0x3f75ff5 30 0x1360228380f340f2f0a2e022b1020061d04140a110a100a0f01a00c5a19]⟩,⟨2,0x969e5423deb2a9bbdfc,0x1012011000011,[.raw 2 0x1df5ff5 12 0x1300201380134012d020208]⟩,⟨2,0x528abc3a20e8761b68,0x1021011000011,[.raw 2 0x1f75ff5 25 0x130023c381934192f022b18200e1d041a0a110a100e0f7815]⟩,⟨2,0xdfeaa50541d7cca1a7c,0x1120100111100,[.raw 2 0x17df55f 30 0x28380f340f2f0a2e022b1020061d04140a110a100a0f01a00c5a19013602]⟩,⟨2,0x27011b458ed7e891d6c,0x102100111100,[.raw 2 0x37df55f 12 0x1380134012d020208013002]⟩,⟨2,0xaf2be968c5938338eb8,0x1102100111100,[.raw 2 0x17df55f 31 0x1e3819340531142f142d012b021d0418021314110810020e280c371b013602]⟩,⟨2,0xcd96eab8958f47f90cc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1d0eb6d35cb9c6a076f8,0x120100111100,[.raw 2 0x37df55f 25 0x3c381934192f022b18200e1d041a0a110a100e0f7815013002]⟩,⟨2,0x14fb4c5baffd0cc962b0,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x220822ed242e49162dc,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202012d0223020c020108]⟩,⟨2,0x9f529891b4088c1dfc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x8a14186a61da74989f4,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0xc71c90914685cd0c3bc,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩,⟨2,0xc0676f53cfbf92bb8fc,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x1f416df9c5fadbcf9f8,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩,⟨2,0xb849c98563878359354,0x10210000111,[.raw 2 0x3df7fd5 10 0x12f022404012c020c04]⟩,⟨2,0xf3ea01729fac23af1cc,0x1001010121010,[.raw 2 0x1f77777 31 0x13402193819374b2f322d062b012a01c82446200a1d0a11320e640c01c819]⟩,⟨2,0xc4d27c4ce16d9bc2b1c,0x1001010210011,[.raw 2 0x1f77df5 13 0x1934012b012a19070138020604]⟩,⟨2,0x97c54db30a62e75ba8,0x110120000111,[.raw 2 0x35dffd5 12 0x12f0224020b060137022304]⟩,⟨2,0xc4aa8c56a37efd09190,0x110101020101,[.raw 2 0x35ddfdd 31 0x193819374b2f322d062b012a01c82446200a1d0a11320e640c01c819013402]⟩,⟨2,0x1f06b926d54421ab7a8,0x1001021111000,[.raw 2 0x1f7d57f 12 0x137022304012f0224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5742.length) := [(0x1f1297d083be412a01d0,1,14),(0x97fecae4aa761f06d48,1,17),(0xf721a192edf81855450,1,19),(0x140e60d69137f6b698d8,3,18),(0x1f9673a1bf918f11b4c,3,40),(0xb941d11dd4d391b1afc,3,55),(0x468fe6fe1d0bad0d60d8,6,48),(0x87b23e1b3bc1233cc40,11,43),(0x3580f09b2ca65b39524,12,43),(0x18b26e96385a97407be0,14,47),(0x231c0ff0596bffc39bce,16,52),(0x5e6342fcaa99850b4e04,16,53),(0x101de23d75da47b74460,17,52),(0x14b8a5c0c9003d381f4,18,43),(0x1f1ad36a9433c1036e7e,18,52),(0x1d6b01946a243210d1f8,18,54),(0x5b9670f2840079f06d08,20,35),(0x10c7893f7e3ae0c14fcf8,20,36),(0x157b74504fc0c4331d8,20,53),(0x33b16221f171a097b10,24,24),(0x1d82000d77b8035611a4,24,47),(0x4d11827f19b9175f11b8,24,52),(0x453e562b543cc3b48684,24,53),(0xa9bdb325583ba19f6f0,25,26),(0x3695c3b154685a7116c,25,47),(0xa0b284efdee432f79d02,25,52),(0x9d1a6720b6ff293a44d0,25,56),(0x947eae06e50095adbe00,26,36),(0xa6a9bdd2686047e22250,29,36),(0x4ea37726f6bbe36fc9f0,29,53),(0xece40a282178a7f2874,30,52),(0x4e4a0bb6883bf832a78c,30,56),(0x155bc7e2c0b5d00d4b5e,31,52),(0x20a49024fd0e7908c8f8,32,36),(0x56348bd3e0133035238,32,55),(0x55cf3d2a659c3f997d5c,32,56),(0x2595bba906b64ebcb08,33,51),(0x3069afbb0aabfc979bc4,35,43),(0x9206c0eb9556225df838,35,55),(0x160f3493442a210e1490,36,38),(0xda1ecfd1b58add89e4,36,41),(0x44e2188239d8e4461448,36,43),(0xa9f45c3cf4ba1d5825e,38,56),(0x34e61edaeca4d936c3c,40,53),(0x92ba6a0045723ed8da,40,54),(0x1dd9be2031d1f0d5826,40,55),(0x9ea8c23191a10af6088,43,48),(0x5b38493d68663a549fa,43,49),(0x1003720117a6771eec52,43,51),(0x85a2035219281ba74a2,43,52),(0x75d691588b537c606e4,43,55),(0x1418fab461ce20a429e0,43,56),(0x19672ba4f96808331674,44,45),(0xe97b5e6591858e072b68,45,45),(0xecfeb3f777170d787ac,45,46),(0x1ac0bb1f78eae4e0a61dd,45,52),(0xd2c8b30adbd0261d3b76,47,47),(0x716240af9b291471eb8d,48,48),(0x1e9cf1dd4c10a2078495,49,49),(0x541c2dc939b47abe2b64,49,53),(0x86acbf301a98d62d2074,50,56),(0x36aa03d5e056baf0dc2c,51,54),(0x4965afdddbce49aa3b0d,52,52),(0x78496a27734d58767b24,52,53),(0x1cef7d89640aca20cb04,52,55),(0x38cd912ead8aa76d89d1,53,53),(0x1d8562fd161a5a780d56,53,55),(0xe8bde928eda4d13280b7,54,54),(0x40c0f51c7d033c9e7a80,54,56),(0x15bb8f0c11b2de27b62c,55,55),(0x7ca09c2b63a7b229c2a8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5742

namespace W113Vega13.C08.N5745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3350b,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360130012f06012c02]⟩,⟨2,30255,0x11010000211,[.raw 2 0x3d77ff5 8 0x12f020136020604]⟩,⟨2,74019,0x1101201010011,[.raw 2 0x177ddf5 12 0x1360130012d020108013202]⟩,⟨2,50261,0x1121001010011,[.raw 2 0x177ddf5 10 0x1360130012e06013202]⟩,⟨2,0x1da47,0x1101001210001,[.raw 2 0x177ddfd 12 0x1360130012d022308012702]⟩,⟨2,41433,0x1021011000011,[.raw 2 0x1f75ff5 32 0x130025536193514342d332832142f012b32222620121d02180a140a1001a01b]⟩,⟨2,0x3dd9d,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,15851,0x1100101111200,[.raw 2 0x17dd57f 8 0x136020604012f02]⟩,⟨2,0x19d1b,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,4588,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360130012d06012702]⟩,⟨2,26356,0x110101020101,[.raw 2 0x35ddfdd 23 0xf360f300f2f142d012b2824102002140a0e2813013402]⟩,⟨2,66541,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1380206040132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5745.length) := [(6761,0,0),(14613,0,1),(13342,0,2),(13843,0,3),(13705,0,4),(13967,0,5),(14075,0,6),(13550,0,7),(13815,0,8),(13857,0,9),(13802,0,10),(13709,0,11),(12815,0,12),(7341,1,1),(12327,1,2),(14046,1,3),(14198,1,4),(14996,1,5),(13704,1,6),(12933,1,7),(14134,1,8),(14156,1,9),(13971,1,10),(12598,1,11),(12590,1,12),(0xa01ea,1,47),(0x24e72a,1,48),(6527,2,2),(13715,2,3),(14863,2,4),(12074,2,5),(13751,2,6),(15566,2,7),(13140,2,8),(13139,2,9),(13698,2,10),(15343,2,11),(13555,2,12),(7007,3,3),(13716,3,4),(14280,3,5),(13434,3,6),(13721,3,7),(14016,3,8),(14004,3,9),(13803,3,10),(13320,3,11),(13948,3,12),(0x1aa621,3,35),(0x4b439f,3,52),(6843,4,4),(13667,4,5),(13288,4,6),(13639,4,7),(13711,4,8),(13710,4,9),(13369,4,10),(13476,4,11),(14266,4,12),(7603,5,5),(13745,5,6),(13218,5,7),(14378,5,8),(14345,5,9),(14249,5,10),(12614,5,11),(12347,5,12),(7542,6,6),(13251,6,7),(13884,6,8),(13901,6,9),(14451,6,10),(14374,6,11),(13406,6,12),(0xfaf36,6,34),(0x12a54f,6,35),(0x31817a,6,45),(0x39cb3e,6,48),(7167,7,7),(13613,7,8),(13606,7,9),(13392,7,10),(14215,7,11),(15697,7,12),(7027,8,8),(14014,8,9),(14016,8,10),(13491,8,11),(13310,8,12),(7031,9,9),(14006,9,10),(13459,9,11),(13383,9,12),(7026,10,10),(13863,10,11),(13813,10,12),(7551,11,11),(15156,11,12),(0x5ff6a,11,55),(6950,12,12),(19196,12,43),(0x2494e9,12,47),(39404,12,55),(15967,13,55),(85046,14,53),(0x4a1ba,14,55),(81720,15,36),(23388,16,43),(0x3d563,17,55),(8872,18,43),(0x3209a,18,55),(33769,18,56),(0x3494f,19,55),(6648,22,55),(0x21c70,22,56),(0x461ef,24,35),(0x57159,24,36),(0x631c1,25,52),(60700,27,36),(0x1f0ff,29,50),(49088,31,54),(0x5ea46,32,35),(0xb0c25,32,36),(0x5e497,32,45),(0x6006f,32,53),(64982,33,35),(0xc760a,34,36),(92132,34,56),(0x19790,35,43),(0x9afd5,35,44),(0x28c7b,35,45),(0x102adb,35,52),(0x335df,35,55),(0x3bcb1,36,39),(83690,36,43),(0x3c0c0e,36,44),(0x1cf6bc,36,46),(0x186178,36,52),(0x2366fb,36,53),(0x4d8695,36,54),(0xb8215,39,48),(87,40,43),(9209,42,56),(52324,43,45),(0x2fd12,43,48),(71430,43,51),(0x80e41,44,45),(0x17b8a7,45,45),(0x28f2a1,45,52),(0x164dd3,45,53),(0x8ed9a,45,54),(0xc6f22,47,48),(0x79851,47,52),(0x73cfa,48,48),(0x6ace8,51,53),(0x3f468,51,55),(0x55e6e,52,55),(0xce3e4,53,53),(0x902b4,53,54),(71812,53,56),(33745,54,55),(0x236d62,54,56),(0x25045,55,55),(21740,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(692,![17,5,40,-7,-12,13,-1,-27,4,4,-6,-16,33]),(187,![12,35,-32,8,-5,40,2,-29,14,14,7,-35,-31]),(57249,![1,-4,-2,1,1,1,0,-1,-1,-1,2,-2,1]),(217,![21,2,20,-16,-21,-25,-33,7,-3,-3,40,-14,-30]),(961,![8,-3,1,-13,-13,-5,40,-18,0,0,15,20,-11]),(28163,![3,2,-4,-2,0,-4,2,2,1,1,0,-3,4])]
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
theorem conclusion : AffineWireTree.Solves t5745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5745

namespace W113Vega13.C08.N5747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3005946aa0b85e776a44c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0xf911bcd64a53e0f0f524,0x1021011000011,[.raw 2 0x1f75ff5 32 0x130025536193514342d332832142f012b32222620121d02180a140a1001a01b]⟩,⟨2,0x1c7f7df5e6482f592201c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013602]⟩,⟨2,0x57a796c08d4f4327ab642,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x12ca22adfa87ef2f481d6,0x11011020011,[.raw 2 0x3d75ff5 14 0x1340133012f022402060a013602]⟩,⟨2,0x141c6d69a95c30bf0835c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,0x12ab54394c8804e7b3414,0x1100100111200,[.raw 2 0x17df57f 8 0x13602012f020604]⟩,⟨2,0xb07eed613843f658d9b4,0x20110101100,[.raw 2 0x3fd775f 8 0x13202012e020c04]⟩,⟨2,0x47bdbc1c5d77716945438,0x120101010001,[.raw 2 0x37dddfd 14 0x13302240401380134012f020c08]⟩,⟨2,0x3c0ad5bc381afd06013e,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0xa7281f5e0e077e14aee8,0x100100111102,[.raw 2 0x37df55f 14 0x13901360135012d01270a013002]⟩,⟨2,0x1d2e5eda9c4997f85fb2c,0x102100111100,[.raw 2 0x37df55f 10 0x136012f012c06013002]⟩,⟨2,0x15e92e08f362198b356e4,0x120100111100,[.raw 2 0x37df55f 32 0x5536193514342d332832142f012b32222620121d02180a140a1001a01b013002]⟩,⟨2,0x1a3e68d372539d2c9a41a,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04012e02]⟩,⟨2,0xcaec40de417902947ac6,0x1100101111200,[.raw 2 0x17dd57f 8 0x136020604012f02]⟩,⟨2,0x50de03c0d55cafe1ff6c,0x1120101111000,[.raw 2 0x17dd57f 14 0x138013401330224020c0a012f02]⟩,⟨2,0x45349a8ee54ba90ab392a,0x110010001112,[.raw 2 0x35f7f57 23 0x135026439192d012b012a64240a1d0a1714140a117d13]⟩,⟨2,0x16fc50fb10a4c352fd4c4,0x1101001210011,[.raw 2 0x177ddf5 19 0x5370536052e142302190613020e190f013202]⟩,⟨2,0x1e10542b699f35f828d18,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x139027d2f7d2c052b361e021d021c021b041a6810020f028915]⟩,⟨2,0x361fd6123629e20cfc3a,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1390201040132020b04]⟩,⟨2,0x16ee19a610cc65e4a2580,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x139021935142d012b0a1f011d011b0118091401120a103215]⟩,⟨2,0x3bc60adfceec11f263aaa,0x1001010210011,[.raw 2 0x1f77df5 11 0x1934012b012a1907013802]⟩,⟨2,0x5bbc19bd0d8492c180a,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202040133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5747.length) := [(0x1134367b07c67f40227e26,3,53),(0x2adcac9a95585fba2fe9e,6,56),(0x9303599e36685fec5b8a,13,55),(0x1a4e3943b2999f883e1aee,14,47),(0x172eef878e7bc2d41b4d66,14,55),(0x2626ec2004c4187cf800,14,56),(0x5f0f84140d90d0f3dd810,14,57),(0x1794bb8cc6841290b59c08,15,36),(0x6543462f0e146c6b40fc,16,43),(0x1fbaa04a5c37037d5dbb7c,16,47),(0x164e435637e8608c75da22,16,55),(0x4c684b09f181d2f077b24,17,36),(0x91ed922bb2626b1fd2b22,17,45),(0x19831dbf265fba73a95c68,18,52),(0x5bd101a20f95599e024b4,19,36),(0x39e2ff670d6db58a7941c,19,47),(0x6b20ac34ecc05a1623a16,19,52),(0x553857528e1d3dce6d10c,20,25),(0x3d56ed8211c0c24b26d16,20,47),(0x75e084739e568b9a092ea,22,48),(0x561e07f5e3d3ab4e4f9fc,24,34),(0x1ead84905a6ea73b7e5a4,24,35),(0xc3bc427fcc0ab9805604c,24,53),(0x3760352c7ea2cb5ba68b0,25,29),(0x4c8d4da2d8618861424da,25,45),(0x95aa006feecddd41e0de,25,47),(0xdafe6da9c3e668c39f232,25,57),(0x490ecd5d8d22bb530a0a,26,52),(0x79a0eb22167f387118328,27,55),(0x7ab7dc1273c860d0442c6,29,45),(0x2066b82184a72d0172848,30,32),(0x469588fedc5190253bc76,31,51),(0xb7bc391cbbc9eaa543104,31,52),(0x6cfbbffb5638da367457c,31,53),(0x196d10e2ee9702e735d38,31,55),(0x4317aa46b8a3bbbe74e74,32,45),(0x5db5658f52f78d027eb94,32,48),(0x69d1cd9515e7e27c4888c,32,51),(0x10bbb265b60c1ae41557ac,32,53),(0x2a89ef40bdb750909f6de,32,56),(0xa1076acc014dd4070dd68,33,45),(0xcb9108ece9aeba86a236,34,43),(0x8c3bb22bf58a04a133a6,36,41),(0x3d89ae230acc77f45fdbc,36,42),(0x3cf36a2fd3bca3498c4212,36,46),(0x3023416abd484721864d,38,56),(0x5f239a71fe1e9370840,40,43),(0x3dd945b2e4e4a349ee8c,42,47),(0x10a94067d25b0802096e,43,43),(0x107b93bcff026b83051b4,43,45),(0x1dd2de8acc5af9f17defd,43,48),(0x8b743ee5e9328231e1d9,43,49),(0x1639a30fd075a51fd4e5b,43,51),(0xa285c392da05e330c699,43,52),(0x5abbc514be9ae5537a7b,43,53),(0x157542399d6684400077a,43,55),(0x75f26bf464d3cd46eb59,43,57),(0x20e9a182580876484731cb,44,45),(0xcc89ee1d4149c7c26ebb4,45,55),(0x71386a85f49e88d81f43,47,48),(0xb4f2cb5f92149ceedf02,48,50),(0x126dcef5fbfbfe08355c49,48,51),(0xe96a3b66f06cf7b65c7ea,50,50),(0xba9594abf5f052e005d7,50,51),(0xf2cca65af5c18eeb72ae,52,52),(0x2e601d91ac0c93cf51a6e,52,55),(0x225d64501641c78a3ff7e,53,55),(0x34af9890b9df5721dd1606,54,54),(0x6030981999ef4a7126c7d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5747

namespace W113Vega13.C08.N5748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7f11168163a006,0x1021011000011,[.raw 2 0x1f75ff5 28 0x13002373937363233022b6e222e20041d021804161214020f01aa17]⟩,⟨2,0xae547fa912a2b0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013202]⟩,⟨2,0x9c5d9c823c1a2c,0x102100111100,[.raw 2 0x37df55f 10 0x136012f012c06013002]⟩,⟨2,0x12e0435b96342ba,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,0x42efc4d29d1bb54,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x30be64f7c8c5d96,0x120100111100,[.raw 2 0x37df55f 28 0x373937363233022b6e222e20041d021804161214020f01aa17013002]⟩,⟨2,0x4b3d330f05590e,0x11010000211,[.raw 2 0x3d77ff5 8 0x12f020136020604]⟩,⟨2,0x12a767df1829c0c,0x211011000011,[.raw 2 0x3d75ff5 12 0x1390130012d022308013602]⟩,⟨2,0x156b026f4d727ec,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0x329f473404476c0,0x120101010001,[.raw 2 0x37dddfd 14 0x13302240401380134012f020c08]⟩,⟨2,0x145389c6576e,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013202]⟩,⟨2,0x66d2aad702f5a6,0x1101001210011,[.raw 2 0x177ddf5 19 0x5370536052e142302190613020e190f013202]⟩,⟨2,0x216a6bf39b10bfe,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x12d0223020c06013902]⟩,⟨2,0x167f7c5630cc3b0,0x210110001110,[.raw 2 0x3dd7f57 10 0x13902012d0223020c06]⟩,⟨2,0x8a2b551e9ae0c4,0x1001010210011,[.raw 2 0x1f77df5 11 0x1934012b012a1907013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5748.length) := [(0xd559b713d78594,6,29),(0x1bfde434df62e096,6,45),(0x40a61e0a43b60c72,6,57),(0xb19ce693c712c74,13,36),(0x212225177f549e4,13,55),(0x46a1ccd05999d52,14,47),(0x12e87b94ee5199c,14,55),(0x42b74eece844ca,16,43),(0x32d003da30b6bf0,16,55),(0x8b84a2811283d4c,17,36),(0x19a96bb0d252ce,17,55),(0x1799fd143dc7c68,18,52),(0x298e1cc57f4f7b8,20,25),(0x1a4242954c8324,20,35),(0x1f7466c9446cc84,21,47),(0x3b982ca446cb6de,23,55),(0x6abbc7ec6231f3c,24,35),(0xb4cc4d07d5aed34,24,36),(0x4b9669c5e22636,24,54),(0x4df848fb461a9ca,24,55),(0x1c113c3651f0bc2,25,47),(0x2e44df56d6b3f40,25,54),(0x17ea4bf4160e134,25,55),(0x1cd80aff5ab2a1c,26,55),(0x8a107a447b5f170,29,36),(0x16b77efc710676a,29,56),(0x5e910262c8e87e8,31,48),(0x588b3c5dbf39c0,31,55),(0xe90f80f5695cc28,32,35),(0x19945692d98f2440,32,36),(0xfa0c2596696cf8a,32,45),(0x2473749d525cad4,32,53),(0x134bcd389abfa4b0,33,35),(0x568aa087a4e4fe,34,43),(0x10eed23a54d8724,35,43),(0x13eaeef593c95f6,35,47),(0x4a3f6e259fda2e8,35,50),(0x4b5f541fd9c88ec4,35,52),(0x4685c2491b6e2c,36,38),(0x3884fa27679690c,36,43),(0x12381e4ec704beb4,36,46),(0x32a6b5c57bc20f2c,36,52),(0x27bb90c249cb8fde,36,54),(0xc5fc457e7ddef4,36,57),(0x5805c37d432e68,38,53),(0xbfebf3ce05e16,38,55),(0x3ab206322c0b25,40,55),(0xf41f8c852ed0d,42,47),(0x1e48fa1a7c4f7c,42,55),(0xda62604f543273,43,45),(0xee8abe7f352f48,43,48),(0x28314c104ea05b,43,50),(0x18e1b46b2786c63,43,51),(0x7ce94836339255,43,52),(0xd508c1746a213d,43,53),(0x1357f21b05398b9,43,57),(0x18ef38af83cae43c,45,45),(0x50b65e1135c2cc6,45,50),(0x4de4fe23e2233fc,45,51),(0x498112c60f2bfe23,45,52),(0x7e67b80436466ad,45,57),(0x1777079110ddda56,47,48),(0x1d7f03d6e1d96bc1,47,54),(0x516ac4f3299761,47,56),(0x947c4e8e89a6cb2,48,50),(0x5a8e245a2eb8a20,48,51),(0x186278d63297cb5,48,53),(0x16db46825f4acc24,50,50),(0x13712677876911d1,50,52),(0x49bea922e210674,51,53),(0x1b7219c894c3d26,51,56),(0xb77cc72f98c3357,52,52),(0x1d6fd0b98626311,52,53),(0x32977e4d35e0cb6,53,57),(0x11f851bd3ecfd085,54,54),(0xa90d69220c3afbd,55,55),(0x2a53f699edaacd0e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5748

namespace W113Vega13.C08.N5749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,24403,0x1012011000011,[.raw 2 0x1df5ff5 10 0x130020136012f012c06]⟩,⟨2,53784,0x1021011000011,[.raw 2 0x1f75ff5 32 0x130025536193514342d332832142f012b32222620121d02180a140a1001a01b]⟩,⟨2,24736,0x1121001010011,[.raw 2 0x177ddf5 10 0x1360130012e06013202]⟩,⟨2,0x2041a,0x2100100111100,[.raw 2 0x37df55f 6 0x13602013002]⟩,⟨2,45897,0x100100111102,[.raw 2 0x37df55f 16 0x136012f012d0224022302030c013002]⟩,⟨2,0x28380,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360130012f06012c02]⟩,⟨2,27394,0x11010000211,[.raw 2 0x3d77ff5 8 0x12f020136020604]⟩,⟨2,24685,0x120100111100,[.raw 2 0x37df55f 32 0x5536193514342d332832142f012b32222620121d02180a140a1001a01b013002]⟩,⟨2,0x1de67,0x110020001111,[.raw 2 0x35fff55 16 0x135020137013601340130012d02060c]⟩,⟨2,31887,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201360130012e06]⟩,⟨2,73103,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,17035,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1320201360130012d022302010a]⟩,⟨2,69749,0x1101001210001,[.raw 2 0x177ddfd 12 0x1360130012d022308012702]⟩,⟨2,73771,0x1101001210011,[.raw 2 0x177ddf5 14 0x1360130012d022302010a013202]⟩,⟨2,23271,0x10210101100,[.raw 2 0x3df775f 12 0x1320201360130012d020108]⟩,⟨2,23983,0x1001121110000,[.raw 2 0x1f5d5ff 16 0x137013601340130012d02060c013502]⟩,⟨2,30659,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202040133022404]⟩,⟨2,5788,0x1001021111010,[.raw 2 0x1f7d577 12 0x13402060401370131012d06]⟩,⟨2,30527,0x1001010121010,[.raw 2 0x1f77777 30 0x1340201963701963601963001962d072b012a012646213c203c0e02c515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5749.length) := [(2195,0,0),(3771,0,1),(3489,0,2),(3939,0,3),(4065,0,4),(3947,0,5),(4098,0,6),(4408,0,7),(3857,0,8),(3995,0,9),(4571,0,10),(3848,0,11),(3691,0,12),(1984,1,1),(2753,1,2),(3934,1,3),(4725,1,4),(4865,1,5),(5465,1,6),(3513,1,7),(4446,1,8),(4772,1,9),(3761,1,10),(3964,1,11),(2672,1,12),(0xf0c5b,1,14),(0x1ce2ce,1,36),(0x1a829c,1,45),(0x10972e,1,48),(0xfcb5e,1,51),(0x1e854,1,55),(1097,2,2),(4648,2,3),(4985,2,4),(4216,2,5),(4351,2,6),(4324,2,7),(4841,2,8),(4113,2,9),(4663,2,10),(3466,2,11),(2348,2,12),(1283,3,3),(3646,3,4),(4821,3,5),(3641,3,6),(3784,3,7),(4768,3,8),(4277,3,9),(4299,3,10),(0xe65b2,3,11),(4586,3,12),(0x46e24,3,13),(0x2b911,3,14),(0xca918,3,45),(31617,3,48),(0x83dd0,3,51),(0x1fcf55,3,52),(0x64ed8,3,54),(0x2b28a9,3,55),(1558,4,4),(3732,4,5),(3927,4,6),(4539,4,7),(3711,4,8),(4190,4,9),(4677,4,10),(3854,4,11),(4446,4,12),(1609,5,5),(3737,5,6),(4571,5,7),(3710,5,8),(4116,5,9),(4216,5,10),(5263,5,11),(3690,5,12),(2364,6,6),(3721,6,7),(3952,6,8),(4933,6,9),(3515,6,10),(4757,6,11),(3845,6,12),(56093,6,19),(54284,6,48),(1681,7,7),(4499,7,8),(3796,7,9),(3384,7,10),(3719,7,11),(5245,7,12),(1725,8,8),(3765,8,9),(4159,8,10),(4752,8,11),(4301,8,12),(2243,9,9),(3540,9,10),(4791,9,11),(3781,9,12),(1499,10,10),(4503,10,11),(5612,10,12),(1131,11,11),(3075,11,12),(1022,12,12),(8820,12,43),(0x2dc89c,12,47),(36246,16,43),(0x1e864,16,53),(41759,17,25),(0x1b9d3,17,45),(0x6d8ac,17,52),(13410,18,25),(2708,19,43),(65909,19,45),(56509,20,25),(0x4ccd4,20,36),(0x68d43,22,52),(74219,25,45),(0x6cdfb,25,52),(13082,25,54),(0x62ddd,29,36),(0x2d59a,31,54),(0xb880c,32,36),(96461,32,53),(38910,33,48),(0x322e0e,34,36),(0x9f11d,35,36),(0x1a944,35,43),(0x65346,35,45),(0xcc488,35,47),(21244,35,53),(43219,36,43),(0x5c49c,36,44),(0x10330a,36,47),(0x3013f1,36,52),(0x262ece,36,54),(11334,43,44),(92319,43,45),(0x1def8,43,48),(50523,43,51),(8922,43,52),(0x698ff,44,45),(76936,45,52),(0xdf1c6,47,52),(26032,47,54),(0xde5f4,47,55),(0x75df4,48,48),(0xe8369,51,53),(99558,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(105,![35,-7,-22,28,3,-17,-16,7,-24,-21,-5,40,14]),(88199,![1,-4,0,0,1,-1,-1,0,1,-1,1,-3,2]),(89,![8,-40,-4,-2,13,-7,-13,5,9,-15,10,-34,22]),(89407,![4,0,0,-4,-4,-4,4,0,-1,1,4,0,0]),(1605,![16,22,-1,12,3,-27,-13,-7,0,5,-19,40,17]),(1382,![11,-20,-40,15,16,6,37,-17,7,9,-11,7,0]),(573,![3,0,19,-40,0,22,0,-25,21,10,-15,-35,30]),(839,![10,19,36,14,-11,-2,-1,-6,-23,-11,-20,33,40]),(1011,![7,19,-17,-5,1,-4,40,-14,-1,26,-13,13,-5]),(1781,![10,-27,-18,15,40,11,-5,-18,4,-15,-29,9,6])]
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
theorem conclusion : AffineWireTree.Solves t5749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5749

namespace W113Vega13.C08.N5752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,1167,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350131012f06012c02]⟩,⟨2,0x2c13b,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013202]⟩,⟨2,0x232c5,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350131012e06013202]⟩,⟨2,0x18f00,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350131012d022308012702]⟩,⟨2,79495,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201350131012f06]⟩,⟨2,0x247ca,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013102]⟩,⟨2,11396,0x1110010001112,[.raw 2 0x15f7f57 18 0x13102013701350132012f012d022402230e]⟩,⟨2,1971,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350131012d06012702]⟩,⟨2,23832,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201350131012e06]⟩,⟨2,17973,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013502]⟩,⟨2,94555,0x110210001111,[.raw 2 0x35f7f55 25 0xf370f320531142f142d052c012b0a1f021410102d15013502]⟩,⟨2,31407,0x112010001111,[.raw 2 0x35f7f55 10 0x131012f012c06013502]⟩,⟨2,40865,0x1102101111000,[.raw 2 0x17dd57f 10 0x1350131012c06012f02]⟩,⟨2,23151,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x136020132020b04]⟩,⟨2,38605,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202040133022404]⟩,⟨2,59380,0x1001010121010,[.raw 2 0x1f77777 27 0x13402143505320f310f2f142d012b1e2402210e2002100a0e2817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5752.length) := [(6638,0,0),(14570,0,1),(13658,0,2),(12445,0,3),(12524,0,4),(13794,0,5),(13388,0,6),(13188,0,7),(13361,0,8),(12696,0,9),(13200,0,10),(13965,0,11),(13944,0,12),(7230,1,1),(12856,1,2),(11902,1,3),(13435,1,4),(13958,1,5),(13970,1,6),(13348,1,7),(13121,1,8),(12948,1,9),(12204,1,10),(14153,1,11),(13218,1,12),(0x16380b,1,14),(6459,2,2),(14063,2,3),(14306,2,4),(12832,2,5),(14002,2,6),(13984,2,7),(13451,2,8),(14126,2,9),(12452,2,10),(12751,2,11),(11326,2,12),(0x193422,2,52),(7671,3,3),(14043,3,4),(12787,3,5),(12535,3,6),(13399,3,7),(13794,3,8),(14277,3,9),(14177,3,10),(11934,3,11),(12823,3,12),(0x246569,3,52),(6765,4,4),(12753,4,5),(13574,4,6),(13640,4,7),(13302,4,8),(13692,4,9),(13228,4,10),(12933,4,11),(12604,4,12),(7104,5,5),(12994,5,6),(13184,5,7),(13778,5,8),(13032,5,9),(13331,5,10),(13696,5,11),(13664,5,12),(7598,6,6),(13808,6,7),(12386,6,8),(13667,6,9),(12654,6,10),(14621,6,11),(13948,6,12),(0x319f3,6,45),(0x103d9f,6,51),(6723,7,7),(13063,7,8),(13742,7,9),(13198,7,10),(13511,7,11),(13600,7,12),(6916,8,8),(13400,8,9),(13814,8,10),(12861,8,11),(13549,8,12),(7112,9,9),(13212,9,10),(12881,9,11),(12648,9,12),(0xf4bf4,9,53),(7392,10,10),(13047,10,11),(14106,10,12),(7473,11,11),(14559,11,12),(15637,11,43),(0x5a9d8a,11,55),(7055,12,12),(0x1ba97,12,43),(0x218b28,12,47),(0x2362a0,12,52),(14902,13,43),(26958,14,43),(0x61194,14,46),(2390,15,43),(0xc433b,16,35),(14984,17,43),(12682,17,51),(0x483a6,17,53),(7820,18,43),(38164,20,53),(0xc432d,24,35),(3994,24,43),(0x1d65a,24,47),(0x43aed,24,48),(0x1f47b,24,53),(0x47b59,25,47),(1232,26,43),(0x3a32a,29,35),(0x50c40,29,53),(0x537a5,31,51),(0x11b535,32,45),(10393,32,55),(0x237027,34,36),(0x1d06a,34,43),(0x28eaa,35,36),(0xa5f17,35,45),(0x174cec,35,47),(0x290588,35,51),(0x113120,35,52),(0x55145,36,36),(0x242dbd,36,45),(0x150759,36,52),(0x15b767,36,55),(9113,38,55),(1866,40,43),(19584,43,51),(24023,43,55),(0x68643,45,47),(0x2741a,45,48),(0x330fc,45,51),(0x18741c,45,54),(0x4bbde,47,47),(0xfb172,47,48),(12566,47,52),(0x6c8d9,47,53),(0x49b32,47,54),(0x2e1f6,47,55),(0x668ac,48,50),(0x28686,48,51),(0x4fc6f,48,52),(0xe3d33,48,53),(0x125ec8,51,55),(0x23e34,52,55),(0xeb481,53,53),(0x7d1a4,53,54),(0xf9b8c,53,55),(0x12c963,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9885,![1,4,0,-2,-1,2,1,1,1,0,-4,1,-3]),(378,![11,38,-2,-24,-13,22,8,6,8,1,-40,6,-32]),(34214,![0,2,0,1,0,1,-2,3,-3,1,-1,-4,2]),(1620,![5,7,-36,1,-13,7,12,16,15,1,-15,3,-40]),(1511,![6,-5,-20,5,-15,19,-40,-13,22,-14,21,-14,7]),(40826,![2,2,-2,-4,-2,1,2,0,-1,-2,0,4,3]),(16,![21,20,-24,-40,-15,11,17,-4,-10,-24,1,38,35])]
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
theorem conclusion : AffineWireTree.Solves t5752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5752

namespace W113Vega13.C08.N5753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8b4c174,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013502]⟩,⟨2,0x6974f3a,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013102]⟩,⟨2,0x9f1f8f5,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x135020531142f142d052c012b0a1f021410101e032d13]⟩,⟨2,0x1ef0905,0x1002101111000,[.raw 2 0x1fdd57f 10 0x135020304012f020b04]⟩,⟨2,0x48e3f0c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350131012f06012c02]⟩,⟨2,0x1c1ee34,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201350131012f06]⟩,⟨2,0x586572,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0xd0237b,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1320201350131012d022302010a]⟩,⟨2,0x22d9f1,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201350131012e06]⟩,⟨2,0x57d7545,0x10210101100,[.raw 2 0x3df775f 12 0x1320201350131012d020108]⟩,⟨2,0xd98977,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350131012e06013202]⟩,⟨2,0x87f82e7,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013202]⟩,⟨2,0x30af5d6,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x136020132020b04]⟩,⟨2,0x36fbfb5,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202040133022404]⟩,⟨2,0x380f00d,0x1001020111010,[.raw 2 0x1f7f577 12 0x1340201370131012d020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5753.length) := [(45650,0,0),(90994,0,1),(89627,0,2),(89064,0,3),(90045,0,4),(90055,0,5),(89522,0,6),(89595,0,7),(89659,0,8),(89858,0,9),(89840,0,10),(90072,0,11),(89225,0,12),(46516,1,1),(89411,1,2),(89465,1,3),(90188,1,4),(88987,1,5),(90884,1,6),(89111,1,7),(89913,1,8),(90038,1,9),(89988,1,10),(92422,1,11),(89551,1,12),(0x1828c1c1,1,14),(0xc837ccd9,1,45),(46081,2,2),(89715,2,3),(89540,2,4),(89423,2,5),(90407,2,6),(90150,2,7),(89199,2,8),(89879,2,9),(91075,2,10),(90167,2,11),(90218,2,12),(0x56e8fa2a,2,52),(45141,3,3),(90487,3,4),(90052,3,5),(90458,3,6),(90729,3,7),(90494,3,8),(90732,3,9),(89412,3,10),(88498,3,11),(89817,3,12),(0x39488db,3,43),(0xbfc6316d,3,51),(0x67482d84,3,52),(0x4b5a948c,3,53),(0x2180e989,3,54),(0x1641e6305,3,55),(45276,4,4),(89701,4,5),(90451,4,6),(90102,4,7),(90389,4,8),(90169,4,9),(89059,4,10),(89105,4,11),(90258,4,12),(45605,5,5),(88865,5,6),(90001,5,7),(90335,5,8),(89458,5,9),(90078,5,10),(89984,5,11),(90001,5,12),(45736,6,6),(90039,6,7),(89872,6,8),(90661,6,9),(89906,6,10),(90376,6,11),(90325,6,12),(45079,7,7),(89963,7,8),(90113,7,9),(90087,7,10),(89891,7,11),(90648,7,12),(45969,8,8),(89115,8,9),(89126,8,10),(89954,8,11),(89779,8,12),(45418,9,9),(90266,9,10),(90316,9,11),(90939,9,12),(45575,10,10),(90552,10,11),(89789,10,12),(45562,11,11),(88749,11,12),(0x2066849,11,43),(45195,12,12),(0x5e23f92,12,43),(0xb3b8488a,12,47),(0xd58e5b3e,12,52),(0x12b94aa,13,43),(0x8d56599,14,46),(0x73ba3,15,43),(0x1370aeff,16,35),(0x15acdc,16,43),(0xf8c6a94,17,52),(0x6e91e3a,17,54),(0x7f2996,18,43),(0x12b1cf83,22,52),(0x17d7469,24,35),(0xd8e4c7a,24,53),(0x25dd2d7,26,52),(0x5f10427,29,35),(0x243e0c,29,43),(0x37bba08,29,48),(0xbd2d346,32,45),(0xd7dfcee,32,49),(0x52e9079,32,54),(0x6ca0bba,33,54),(0xb3cca381,34,36),(0x1e850f67,35,36),(0x14df0c6fe,35,45),(0xa9c033b8,35,47),(0x4b374a31,35,49),(0xebeec83a,35,52),(0x5f6af106,35,55),(0x7efc210c,36,47),(0xe9346,38,43),(0x61e14,40,43),(0xfbde4e,43,44),(0x19cb6cb,43,45),(0x630bc7,43,52),(0xf95991a,45,46),(0x15ffbb71,45,48),(0x52258b76,45,53),(0x9d7a6d6,46,49),(0xf2f5a44,47,48),(0x33c2f553,47,51),(0x97d6b05,47,52),(0x84cfb75,47,53),(0x4b7a0514,47,54),(0x75dc7b6f,47,55),(0x16e27525,48,52),(0x10fceb92,49,51),(0x261b5adf,49,52),(0x664baf6,51,54),(0x471ddffb,53,53),(0x2f203d7f,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x219e8,![17,-13,-40,6,-23,15,-23,0,14,-2,14,0,5]),(0x163c7b,![4,-6,-6,21,6,-4,11,-18,-4,-1,-3,40,5]),(0x9495a,![11,3,-21,-18,-16,40,-38,-9,12,-19,0,11,-7]),(0x133365,![3,4,-37,14,-3,-15,12,21,30,-3,-16,-7,-40]),(0x1c475b5,![4,-2,-1,0,1,-3,1,-4,1,-2,2,4,0]),(0x65a01,![4,-40,-16,16,-18,13,-30,17,3,-7,16,-20,-2]),(0x6d7b8,![15,-8,13,14,-11,-3,0,-12,-23,-14,24,40,-16]),(0x5f3296,![2,2,2,-4,-2,-2,-2,2,-3,3,2,-2,-1]),(0x38eb6,![13,40,-38,13,-1,-13,15,-8,4,9,-6,35,-10]),(0x674f30e,![0,3,2,-2,-1,0,0,0,-4,2,2,1,1]),(93997,![2,31,22,-24,-15,-1,-4,1,-40,16,23,7,14]),(0x228c1b,![4,-7,10,-5,-9,29,-40,1,4,-25,9,-11,21]),(0x412f3,![13,40,32,-37,-27,-14,0,-10,7,-18,26,35,-22]),(0x7eedc,![7,-11,8,-10,-8,1,-1,-3,-40,26,18,2,15]),(0x64746,![25,-11,-15,40,0,-12,-4,-12,-9,-23,12,39,9])]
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
theorem conclusion : AffineWireTree.Solves t5753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5753

namespace W113Vega13.C08.N5754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1da4f2dd5d8bd16bbf0,0x102100111100,[.raw 2 0x37df55f 12 0x1360134012d020208013002]⟩,⟨2,0x16c95e969f80dd8eac24,0x120100111100,[.raw 2 0x37df55f 25 0x3c361934192f022b18200e1d041a0a110a100e0f7815013002]⟩,⟨2,0x879fd45c905424dbb44,0x1102100111000,[.raw 2 0x17df57f 16 0x136013501340131012d0a012f020604]⟩,⟨2,0x6f1821422bbbfb6e5c8,0x1021011000011,[.raw 2 0x1f75ff5 25 0x130023c361934192f022b18200e1d041a0a110a100e0f7815]⟩,⟨2,0xf59dbbb171243173ee8,0x1002101111000,[.raw 2 0x1fdd57f 10 0x135020304012f020b04]⟩,⟨2,0x37e75e3a27bf9f68540,0x1101001210011,[.raw 2 0x177ddf5 14 0x1350131012d022302010a013202]⟩,⟨2,0x503d0c26874845889e4,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013102]⟩,⟨2,0x1fae2cdfc8e2115071c,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350131012d022308012702]⟩,⟨2,0x3183291c91f45d0c458,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1350131012f06012c02]⟩,⟨2,0x6e87de224bdd61289e8,0x110101020001,[.raw 2 0x35ddffd 10 0x1330224040134020204]⟩,⟨2,0xdf6482b94d01900170c,0x120101010001,[.raw 2 0x37dddfd 14 0x133022404013601340130020208]⟩,⟨2,0x85aa92d58a6baf7db20,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013502]⟩,⟨2,0x72902999bb65936ee54,0x110210001111,[.raw 2 0x35f7f55 40 0x3a93602f73403a93103a92f06a02d202b022804921f281d281a141801961402e8100dd61b013502]⟩,⟨2,0x290064b1f421b3eef94,0x1001201111000,[.raw 2 0x1f7d57f 12 0x135020304012f0224020b06]⟩,⟨2,0x31dbe14c8d654e31fc,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350131012e06013202]⟩,⟨2,0x7c632ec52f50f1ab938,0x10211000111,[.raw 2 0x3df5fd5 18 0x12f02240206060136013501340131012d0a]⟩,⟨2,0x2747a6a9a38ef4ac6a8,0x1001010121010,[.raw 2 0x1f77777 27 0x13402193619350f2f0f2d032b012650240a211020041b1a0e5a17]⟩,⟨2,0xc5f77122ce0b700e8a8,0x1001010210011,[.raw 2 0x1f77df5 13 0x1934012b012a19070136020604]⟩,⟨2,0xda6bfa58ed71be5712c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩,⟨2,0xfc8225bf3889e77f04,0x1021011010011,[.raw 2 0x1f75df5 29 0xa350a342830012b0a2706210620021906180214040e0c0d3719013602]⟩,⟨2,0x2ad5abfefdd13f49c,0x101201010011,[.raw 2 0x377ddf5 12 0x12d02010401350132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5754.length) := [(0x6a3bd8c645a8130dc910,1,14),(0x3dbfced9f1ae0cdd2b90,1,16),(0x2d89f8b5aa3373e5c2a0,1,25),(0x50787e5c1761c6d698a8,1,30),(0x7e7b32e1d5bbdbd81dc,3,38),(0x10d33500c22e890b770bc,3,51),(0x25a8b9ed5530529593c,13,43),(0x1901b921d2a8c5b843a0,13,45),(0x3e27cdc015ef91110dc,13,54),(0x339161a6019405bee8,14,17),(0x5aa6dcd4d04608866934,14,45),(0x19329f1765c1deaf5c50,14,47),(0x4c5c743fbee2b20eb4a0,14,49),(0xe33296152ea5e09bea8,14,54),(0x5c02de027bfa3cfed728,15,54),(0x5345f7b71fde2d00b5e,16,43),(0xa432cf68c74de3e8500,16,47),(0x227db9e63ff08f81a754,16,52),(0x8715b0cb70875dc698,17,25),(0x31019b5b6749a753ccb8,17,35),(0x22ee6fef7de48b0fe868,17,52),(0x40ada4c0b86bb9b9a95c,17,53),(0x2a1bd9d17e034543a0a,18,43),(0xa82556b6c32c2335b40,18,45),(0x780724b085c27c4790b4,18,52),(0x78d4cc1a9c28b8955f4,18,53),(0x9ac87ccb5a189a2eb4,19,43),(0x5b9cff977a93205ba00,19,45),(0x180a1d520dfe2d890308,20,36),(0x15c9e1846a2b9abbd288,22,36),(0x38329168806057401928,23,36),(0x7e50ca93d8ab8b32f4,23,52),(0x988bc48e50c68a46de8,24,47),(0x1671dbbe339eb3ca2f90,24,52),(0x2196243d57eb2d5e1e4,24,53),(0x18fb688eac7dac293b0,25,43),(0x64cd2e261e42cbeca9d4,25,47),(0x6806c11bfeed263c9c0,26,52),(0x6c2e90dbe9446b84d00,30,54),(0x2e2947500a61d5eeca20,31,36),(0x194cbbb0327cf5295f4c,31,45),(0x2cdbbb922ad660ca1270,31,52),(0x117e48d058fe8fa904f4,31,53),(0x6f34d287af7dd3d5c38,32,33),(0x19142484eb43eec12d4,32,43),(0x424ff95ee1e974df698c,32,45),(0x22c081ca66d75232cd18,33,35),(0x2e57c046cb98fb2022a8,33,36),(0x2e0f4e48da50d5506e6c,33,45),(0x26cf24c496153480886,35,43),(0xb5150eb4cba18ee42864,35,47),(0x1ab02383fdbba5dba08,36,43),(0xad5599d689be80255274,36,44),(0xabae44fc5076a9a1e2b0,36,52),(0x590c3aa553d6b32e1c6,38,54),(0x132dcb22c13d53d744,40,43),(0x11c62abb8211b0bbd8a,42,52),(0x565274be93fcb19ec6,43,43),(0x215abe0fc9a5cb015e3,43,44),(0x148f668a6dd0f28beaa,43,52),(0x1b81a5963fe7b80e07,43,53),(0x1d1a5338dd3083744b0,45,45),(0x343eee4f4964539f298,45,53),(0x287fc9ec85c518dcecba,47,50),(0x6d830347bc5a2f83e90c,48,48),(0x6ea28f0e7566aef122a8,49,49),(0x50b54e2c556f0a54e936,49,52),(0x177636c8965d210b15e8,49,53),(0x282884dbd7d716a1b7b2,49,54),(0x2bce388bce440002f33e,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5754

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5754 : AffineWireTree.Solves t5754 goal := N5754.conclusion
theorem solve5753 : AffineWireTree.Solves t5753 goal := N5753.conclusion
theorem solve5752 : AffineWireTree.Solves t5752 goal := N5752.conclusion
theorem solve5751 : AffineWireTree.Solves t5751 goal := AffineWireTree.combine t5751 l5751 goal solve5752 solve5753
theorem solve5750 : AffineWireTree.Solves t5750 goal := AffineWireTree.combine t5750 l5750 goal solve5751 solve5754
theorem solve5749 : AffineWireTree.Solves t5749 goal := N5749.conclusion
theorem solve5748 : AffineWireTree.Solves t5748 goal := N5748.conclusion
theorem solve5747 : AffineWireTree.Solves t5747 goal := N5747.conclusion
theorem solve5746 : AffineWireTree.Solves t5746 goal := AffineWireTree.combine t5746 l5746 goal solve5747 solve5748
theorem solve5745 : AffineWireTree.Solves t5745 goal := N5745.conclusion
theorem solve5744 : AffineWireTree.Solves t5744 goal := AffineWireTree.combine t5744 l5744 goal solve5745 solve5746
theorem solve5743 : AffineWireTree.Solves t5743 goal := AffineWireTree.combine t5743 l5743 goal solve5744 solve5749
theorem solve5742 : AffineWireTree.Solves t5742 goal := N5742.conclusion
theorem solve5741 : AffineWireTree.Solves t5741 goal := N5741.conclusion
theorem solve5740 : AffineWireTree.Solves t5740 goal := N5740.conclusion
theorem solve5739 : AffineWireTree.Solves t5739 goal := AffineWireTree.combine t5739 l5739 goal solve5740 solve5741
theorem solve5738 : AffineWireTree.Solves t5738 goal := N5738.conclusion
theorem solve5737 : AffineWireTree.Solves t5737 goal := AffineWireTree.combine t5737 l5737 goal solve5738 solve5739
theorem solve5736 : AffineWireTree.Solves t5736 goal := N5736.conclusion
theorem solve5735 : AffineWireTree.Solves t5735 goal := N5735.conclusion
theorem solve5734 : AffineWireTree.Solves t5734 goal := N5734.conclusion
theorem solve5733 : AffineWireTree.Solves t5733 goal := AffineWireTree.combine t5733 l5733 goal solve5734 solve5735
theorem solve5732 : AffineWireTree.Solves t5732 goal := AffineWireTree.combine t5732 l5732 goal solve5733 solve5736
theorem solve5731 : AffineWireTree.Solves t5731 goal := AffineWireTree.combine t5731 l5731 goal solve5732 solve5737
theorem solve5730 : AffineWireTree.Solves t5730 goal := AffineWireTree.combine t5730 l5730 goal solve5731 solve5742
theorem solve5729 : AffineWireTree.Solves t5729 goal := N5729.conclusion
theorem solve5728 : AffineWireTree.Solves t5728 goal := N5728.conclusion
theorem solve5727 : AffineWireTree.Solves t5727 goal := AffineWireTree.combine t5727 l5727 goal solve5728 solve5729
theorem solve5726 : AffineWireTree.Solves t5726 goal := N5726.conclusion
theorem solve5725 : AffineWireTree.Solves t5725 goal := AffineWireTree.combine t5725 l5725 goal solve5726 solve5727
theorem solve5724 : AffineWireTree.Solves t5724 goal := AffineWireTree.combine t5724 l5724 goal solve5725 solve5730
theorem solve5723 : AffineWireTree.Solves t5723 goal := AffineWireTree.combine t5723 l5723 goal solve5724 solve5743
theorem solve5722 : AffineWireTree.Solves t5722 goal := AffineWireTree.combine t5722 l5722 goal solve5723 solve5750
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
    have v5722 : Valid t5722 x := by
      refine push_valid 38 t5626 ⟨negLinear l5626, true⟩ x v5626 ?_
      change 0 < evalLinear (negLinear l5626) x
      rw [evalLinear_neg, e5626]
      exact neg_pos.mpr (hneg 3397 (by decide))
    exact solve5722 x (fun j => hw.nonneg _) (weights_mass w hw) v5722
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
