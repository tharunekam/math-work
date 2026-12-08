import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
def t2384 := AffineClosure.positive t2383 l2383
def l2384 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2408 := AffineClosure.negative t2384 l2384
def l2408 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2514 := AffineClosure.negative t2408 l2408
def l2514 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2515 := AffineClosure.positive t2514 l2514
def l2515 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2519 := AffineClosure.negative t2515 l2515
def l2519 : Linear 13 := ![1,-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t2520 := AffineClosure.positive t2519 l2519
def l2520 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2521 := AffineClosure.positive t2520 l2520
def l2521 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2522 := AffineClosure.positive t2521 l2521
def l2522 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2523 := AffineClosure.positive t2522 l2522
def l2523 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2524 := AffineClosure.positive t2523 l2523
def l2524 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2525 := AffineClosure.positive t2524 l2524
def t2526 := AffineClosure.negative t2524 l2524
def l2526 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2527 := AffineClosure.positive t2526 l2526
def l2527 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2528 := AffineClosure.positive t2527 l2527
def l2528 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,1]
def t2529 := AffineClosure.positive t2528 l2528
def t2530 := AffineClosure.negative t2528 l2528
def l2530 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2531 := AffineClosure.positive t2530 l2530
def t2532 := AffineClosure.negative t2530 l2530
def t2533 := AffineClosure.negative t2527 l2527
def t2534 := AffineClosure.negative t2526 l2526
def l2534 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t2535 := AffineClosure.positive t2534 l2534
def l2535 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2536 := AffineClosure.positive t2535 l2535
def t2537 := AffineClosure.negative t2535 l2535
def l2537 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t2538 := AffineClosure.positive t2537 l2537
def t2539 := AffineClosure.negative t2537 l2537
def t2540 := AffineClosure.negative t2534 l2534
def l2540 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2541 := AffineClosure.positive t2540 l2540
def l2541 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2542 := AffineClosure.positive t2541 l2541
def t2543 := AffineClosure.negative t2541 l2541
def l2543 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2544 := AffineClosure.positive t2543 l2543
def t2545 := AffineClosure.negative t2543 l2543
def l2545 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2546 := AffineClosure.positive t2545 l2545
def t2547 := AffineClosure.negative t2545 l2545
def t2548 := AffineClosure.negative t2540 l2540
def l2548 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t2549 := AffineClosure.positive t2548 l2548
def t2550 := AffineClosure.negative t2548 l2548
def t2551 := AffineClosure.negative t2523 l2523
def l2551 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2552 := AffineClosure.positive t2551 l2551
def t2553 := AffineClosure.negative t2551 l2551
def l2553 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2554 := AffineClosure.positive t2553 l2553
def t2555 := AffineClosure.negative t2553 l2553
def l2555 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t2556 := AffineClosure.positive t2555 l2555
def l2556 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t2557 := AffineClosure.positive t2556 l2556
def t2558 := AffineClosure.negative t2556 l2556
def l2558 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2559 := AffineClosure.positive t2558 l2558
def t2560 := AffineClosure.negative t2558 l2558
def t2561 := AffineClosure.negative t2555 l2555
def l2561 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t2562 := AffineClosure.positive t2561 l2561
def t2563 := AffineClosure.negative t2561 l2561
def t2564 := AffineClosure.negative t2522 l2522
def t2565 := AffineClosure.negative t2521 l2521
def t2566 := AffineClosure.negative t2520 l2520
def l2566 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2567 := AffineClosure.positive t2566 l2566
def l2567 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2568 := AffineClosure.positive t2567 l2567
def t2569 := AffineClosure.negative t2567 l2567
def t2570 := AffineClosure.negative t2566 l2566
def l2570 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2571 := AffineClosure.positive t2570 l2570
def l2571 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t2572 := AffineClosure.positive t2571 l2571
def l2572 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t2573 := AffineClosure.positive t2572 l2572
def t2574 := AffineClosure.negative t2572 l2572
def l2574 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2575 := AffineClosure.positive t2574 l2574
def l2575 : Linear 13 := ![-1,1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t2576 := AffineClosure.positive t2575 l2575
def t2577 := AffineClosure.negative t2575 l2575
def t2578 := AffineClosure.negative t2574 l2574
def l2578 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2579 := AffineClosure.positive t2578 l2578
def t2580 := AffineClosure.negative t2578 l2578
def t2581 := AffineClosure.negative t2571 l2571
def l2581 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2582 := AffineClosure.positive t2581 l2581
def t2583 := AffineClosure.negative t2581 l2581
def l2583 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2584 := AffineClosure.positive t2583 l2583
def l2584 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2585 := AffineClosure.positive t2584 l2584
def l2585 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2586 := AffineClosure.positive t2585 l2585
def l2586 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2587 := AffineClosure.positive t2586 l2586
def l2587 : Linear 13 := ![1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t2588 := AffineClosure.positive t2587 l2587
def t2589 := AffineClosure.negative t2587 l2587
def t2590 := AffineClosure.negative t2586 l2586
def t2591 := AffineClosure.negative t2585 l2585
def t2592 := AffineClosure.negative t2584 l2584
def l2592 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2593 := AffineClosure.positive t2592 l2592
def t2594 := AffineClosure.negative t2592 l2592
def l2594 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2595 := AffineClosure.positive t2594 l2594
def t2596 := AffineClosure.negative t2594 l2594
def l2596 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2597 := AffineClosure.positive t2596 l2596
def t2598 := AffineClosure.negative t2596 l2596
def t2599 := AffineClosure.negative t2583 l2583
def t2600 := AffineClosure.negative t2570 l2570
def l2600 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2601 := AffineClosure.positive t2600 l2600
def t2602 := AffineClosure.negative t2600 l2600
def l2602 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t2603 := AffineClosure.positive t2602 l2602
def l2603 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t2604 := AffineClosure.positive t2603 l2603
def l2604 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t2605 := AffineClosure.positive t2604 l2604
def t2606 := AffineClosure.negative t2604 l2604
def l2606 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2607 := AffineClosure.positive t2606 l2606
def l2607 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2608 := AffineClosure.positive t2607 l2607
def l2608 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2609 := AffineClosure.positive t2608 l2608
def t2610 := AffineClosure.negative t2608 l2608
def t2611 := AffineClosure.negative t2607 l2607
def t2612 := AffineClosure.negative t2606 l2606
def t2613 := AffineClosure.negative t2603 l2603
def l2613 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2614 := AffineClosure.positive t2613 l2613
def t2615 := AffineClosure.negative t2613 l2613
def t2616 := AffineClosure.negative t2602 l2602
end W113Vega13.C08

namespace W113Vega13.C08.N2525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3e5df,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,15197,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,76224,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,24360,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013902]⟩,⟨2,0x52649,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,7895,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1b82d,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,57155,0x1001010121000,[.raw 2 0x1f7777f 21 0x13a021937012b012a322414210a200a1d0a0e4b11]⟩,⟨2,0x1bb8e,0x1001020111000,[.raw 2 0x1f7f57f 32 0x13a0219370e2b022a01290126058a240a211e1f01821e01821b01820e05d517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2525.length) := [(3039,0,0),(5527,0,1),(5391,0,2),(5786,0,3),(5882,0,4),(5546,0,5),(5683,0,6),(5444,0,7),(5410,0,8),(5213,0,9),(5307,0,10),(6140,0,11),(5878,0,12),(2935,1,1),(5795,1,2),(5308,1,3),(5526,1,4),(5955,1,5),(5347,1,6),(5612,1,7),(5591,1,8),(5497,1,9),(5626,1,10),(5477,1,11),(0x661398,1,12),(0x48902f,1,46),(0x919a4,1,50),(2882,2,2),(5372,2,3),(5503,2,4),(5877,2,5),(5470,2,6),(5577,2,7),(5644,2,8),(5732,2,9),(5757,2,10),(5334,2,11),(5521,2,12),(3080,3,3),(5583,3,4),(5119,3,5),(5950,3,6),(5804,3,7),(5541,3,8),(5530,3,9),(5563,3,10),(6076,3,11),(5836,3,12),(0x8d427,3,32),(0xe85ff,3,36),(2987,4,4),(5648,4,5),(5615,4,6),(5336,4,7),(5491,4,8),(5499,4,9),(5510,4,10),(5651,4,11),(5596,4,12),(3173,5,5),(5155,5,6),(5330,5,7),(5472,5,8),(5369,5,9),(5569,5,10),(5302,5,11),(5682,5,12),(2980,6,6),(5699,6,7),(5668,6,8),(5812,6,9),(5725,6,10),(5634,6,11),(5503,6,12),(68823,6,50),(3005,7,7),(5805,7,8),(5727,7,9),(5540,7,10),(5969,7,11),(5738,7,12),(0x77428,7,53),(0x1a3cbc,7,58),(2896,8,8),(5888,8,9),(5729,8,10),(5456,8,11),(5421,8,12),(3158,9,9),(6035,9,10),(4872,9,11),(5071,9,12),(3043,10,10),(4945,10,11),(5196,10,12),(3434,11,11),(6289,11,12),(15667,11,53),(0xdf77f,11,58),(3071,12,12),(0x2c79f0,12,48),(42391,13,58),(56757,14,44),(0x30075,14,47),(0x2e1fd,14,53),(4794,16,25),(91823,16,30),(0x3574b,16,31),(41374,16,43),(11512,16,48),(97067,16,56),(0x6d940,17,53),(4083,18,43),(0x1c992,20,47),(0x72ef9,25,57),(61038,27,53),(0x3f676,28,58),(0x9c66f,29,30),(24633,29,31),(0x3689a,29,35),(0x1c31f,29,43),(28448,29,47),(66539,29,56),(0x1d9aa,29,58),(0x6b8c4,30,57),(20706,30,58),(2199,31,53),(0xcda4b,32,44),(0x1dd9b,32,53),(61865,32,58),(0xe8a91,34,48),(0xd0130,34,56),(0x25bcb4,35,36),(0x71388,35,50),(0x82383,35,57),(0x5e80c,35,58),(39202,36,43),(0x3565cb,36,44),(0xd8b11,36,48),(0x25a3c8,36,50),(0x19594e,36,51),(0x101e69,36,53),(7864,38,53),(0x50919,39,46),(30140,43,45),(0x1f987,43,53),(15393,43,54),(0x20207,43,57),(67165,43,58),(0xf737b,44,46),(33625,44,50),(0x1fa65e,44,56),(0xd0e16,44,58),(0x123cda,45,48),(0x1640c2,45,50),(0xf4b8a,45,51),(79463,45,52),(0xe0627,45,56),(89258,45,57),(23851,46,51),(0xe3edd,47,50),(0xd3c38,47,52),(60306,47,53),(0x7d161,47,57),(0x14dc00,48,54),(0x98304,48,56),(0x2fef2,53,53),(0x242de,53,56),(0x39066,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1596,![19,-4,-10,16,3,-7,1,7,-9,-26,-21,40,24]),(336,![24,-16,-6,23,21,1,19,-40,-27,-13,19,-22,-1]),(380,![6,20,11,-27,7,40,-26,-17,-11,-24,-9,-4,8])]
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
theorem conclusion : AffineWireTree.Solves t2525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2525

namespace W113Vega13.C08.N2529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3549e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x31442,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,87868,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,90382,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,59550,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x2c883,0x1001010111002,[.raw 2 0x1f7757f 13 0x193b1933012b01283209013a02]⟩,⟨2,51779,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0x1a5b2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2529.length) := [(1928,0,0),(4089,0,1),(3949,0,2),(3433,0,3),(3179,0,4),(3675,0,5),(4122,0,6),(4496,0,7),(3914,0,8),(4431,0,9),(4078,0,10),(3619,0,11),(4036,0,12),(1612,1,1),(3330,1,2),(4584,1,3),(4310,1,4),(4034,1,5),(3947,1,6),(3777,1,7),(3327,1,8),(3338,1,9),(4613,1,10),(3576,1,11),(3421,1,12),(0x2f0087,1,46),(0x9f1bb,1,54),(1723,2,2),(4322,2,3),(4588,2,4),(4077,2,5),(3600,2,6),(3696,2,7),(3688,2,8),(3341,2,9),(4280,2,10),(3673,2,11),(3299,2,12),(1377,3,3),(3526,3,4),(3617,3,5),(3132,3,6),(4548,3,7),(4740,3,8),(4421,3,9),(3412,3,10),(4047,3,11),(3499,3,12),(2071,4,4),(4232,4,5),(3749,4,6),(3007,4,7),(5069,4,8),(4070,4,9),(2605,4,10),(4738,4,11),(4497,4,12),(1961,5,5),(3454,5,6),(3637,5,7),(4362,5,8),(3791,5,9),(3394,5,10),(4201,5,11),(3730,5,12),(1174,6,6),(5519,6,7),(4264,6,8),(3663,6,9),(3770,6,10),(4433,6,11),(2821,6,12),(1838,7,7),(2351,7,8),(4250,7,9),(4807,7,10),(2856,7,11),(4805,7,12),(1854,8,8),(3243,8,9),(3814,8,10),(3823,8,11),(3933,8,12),(1645,9,9),(4301,9,10),(3902,9,11),(3512,9,12),(1610,10,10),(4627,10,11),(4579,10,12),(1353,11,11),(3334,11,12),(1235,12,12),(66900,12,43),(0x9a175,18,59),(0x2bf34,22,59),(0x7b645,24,45),(0x22237,24,53),(0x389e4,29,30),(0x2e4d9,29,31),(47587,29,32),(0x2a0d0,29,36),(65904,29,43),(0x4cfb4,29,44),(72393,29,48),(0xa031a,29,56),(0x337e1,29,59),(0x87958,30,46),(34242,30,61),(0x3c2ed,31,45),(4421,31,46),(0x44719,31,61),(0x2f226,32,44),(0x98cab,32,48),(0x719df,32,50),(24539,32,59),(0x763ce,32,61),(0xaf59e,34,36),(0x1a54f9,34,59),(0xbccce,35,36),(0x257c8,35,44),(0x55d42,35,50),(0xdc443,35,54),(0x5155b,35,59),(68451,36,43),(0x2c1884,36,48),(0x15966a,36,50),(0x572e5,36,51),(0x28c9d5,36,57),(0x1c0488,36,61),(40325,38,48),(7110,38,53),(10253,38,58),(502,40,43),(47241,43,44),(72107,43,45),(71919,43,46),(6295,43,50),(21640,43,53),(63310,43,61),(0x1df69,44,44),(0x40787,44,45),(0xda8d4,44,47),(0x6d6d9,45,48),(0xec7d7,45,56),(0x131b01,45,59),(0x1be9e7,46,47),(0xdd2e4,46,53),(0x1c1d78,46,58),(0x21c1a0,47,50),(58858,48,54),(0x32c12,48,56),(0x85e29,50,50),(41537,50,56),(0x14859a,52,53),(0x11ae5a,52,59),(0x24bc7,53,53),(0x12a0b2,53,54),(0x3e555,53,56),(0x55ed8,53,57),(0x429e0,53,61),(14287,54,57),(0x1ab3ff,54,58),(0x5db2b,56,57),(0xa619f,56,61),(0x1745a2,57,59),(0xfffc9,57,60),(92183,58,59),(0x69b57,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(690,![14,-32,-22,40,28,12,33,-36,-35,-18,35,-33,-2]),(67739,![2,-1,-1,2,0,0,-1,0,-1,-2,-2,4,2]),(392,![21,-10,-6,24,-3,-2,-9,5,-15,-23,-21,40,19]),(48,![7,-17,-19,-5,21,-2,-37,28,4,-18,14,-2,-40]),(1079,![18,2,-8,-1,-38,-16,11,40,-29,10,22,-12,6])]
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
theorem conclusion : AffineWireTree.Solves t2529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2529

namespace W113Vega13.C08.N2531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x47205477e8d4890bc5c62,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201380224020306]⟩,⟨2,0x154f73122b331f2149dee,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x5f95f3d98dcff36af541e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0x2bc4cc267eb9ed9b0687a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012f02]⟩,⟨2,0x10e587114fb9531cefedc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x9cd33570782557ce13496,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x168fd77b369bd83d89a86,0x1100100111200,[.raw 2 0x17df57f 10 0x13602013d0133012f06]⟩,⟨2,0x3c0c6f17e959cc1e9603a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0xfce8e5e2fb6eb081e330,0x1101111002,[.raw 2 0x3f5d57f 27 0x233e193d0f3a4635233323323c2c022b0c210e1d50035f17013c02]⟩,⟨2,0x330ab6cf750682b60749a,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013c02]⟩,⟨2,0x515770f5ffe7f2b4ede60,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x5a5c77774c2cf5a1a386c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0xa70eecb594ed38d70786,0x1001010121001,[.raw 2 0x1f7777d 17 0x193b1933012b01283209013d013c012c06]⟩,⟨2,0x62fb44313929d7cfcdd6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x6a8059b7f829d831bad42,0x1001010111002,[.raw 2 0x1f7757f 13 0x193b1933012b01283209013a02]⟩,⟨2,0x5b7d938a514eee1a9fb74,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0x916f736d3edfb76ef2758,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2531.length) := [(0x326976ef14ab606cfd549c,3,32),(0x278fd37ceab1abc2ba6a,3,40),(0x4a8e7c155c7b41c8ab9b8,13,57),(0x2b2aaf9096ffcd03a3924,16,16),(0xdbde3532ef2ad32f04288,16,36),(0x602e037b77559548dbfe,16,43),(0x7ec5949f1214e908dcae2,16,48),(0x5eb765c6f1152b0201ace,16,50),(0x35a9fd89fa67309db1116,16,57),(0xbb266f7d1c26698d16f28,16,59),(0x753f9b0db5f16cd06a3d2,16,60),(0x8f51054ebc3af674e1744,17,53),(0x193ad199e64cf682aa9284,18,36),(0x4937ccd4048b81a46a1c6,18,59),(0x620fdcde2f3d148abad0a,20,53),(0x1b8f321fd745ad9037e248,20,59),(0xad1088ae40bc37eae7838,20,61),(0x37f653aec78e8fc78174e,21,53),(0xfdf2e9121935397313762,22,53),(0x14d9812e90392152dab350,22,59),(0x117431da2beb17899de1aa,22,61),(0x6e3ba06fa8848bce572b0,24,62),(0x1495e6f6b3f349e77c5af0,25,62),(0x102bed2a8a26523d6d3722,26,53),(0xf7cc5ef4349c6361ea792,28,59),(0x154508d85b10f0cce0af10,29,30),(0x1d62c271fb1fa8368d5fe,29,43),(0x10c008b04c6657a67bc732,29,44),(0x72ea8f37d2617f55b25ca,29,47),(0x11a38bb28f3c3f1d82e270,29,53),(0xacd429fe8d77699c66c6,29,59),(0xfe624c50c4b138ad50668,29,61),(0xe46cbb4a41292a041b748,30,50),(0x41d5ff919c5b959f538d8,30,62),(0x827fe7b5072623647d3c,31,40),(0x148be16d769cd948ef6248,31,46),(0xe6b2071bd7a98ce29c138,31,54),(0xaca44f5a595058d5a2ee0,31,57),(0x11250b00a929cf0e2deb4a,31,60),(0x41c18417fd9085da3ce6,32,43),(0x659f4b12d497e492289f6,32,57),(0x7241dec495148f9634202,32,61),(0x1d41daf8956e5a0694f052,32,62),(0x870e1844f45de65850612,33,53),(0x64660b446dd40b4f6674,34,43),(0x4d5949d28fdce357dec64,35,38),(0x24f825ad9d1c39e74958c,35,40),(0x35b02621e891e70293828,35,43),(0x576a09f65679abf736e22,36,51),(0x14050f5de20489b8741c2,38,53),(0x320d64d17bb380c65ca3,38,62),(0x1f5172fd5318c4cb9056,39,50),(0x3ec8cb471ba7c4fda4e6,40,43),(0x21a37953d542075dfb2d0,40,44),(0x87d1beb3fe540f87e113,40,48),(0x221dd77b5564cb178f7d,40,59),(0xf7ca7d9877b9e938ba87,42,53),(0x10039beb106b69272ce24,43,45),(0x73c4aa7a94b23b830ee3,43,53),(0xe7c27729eb3c25ad35ed,43,57),(0x21828dd3978fb8aca1b85,43,60),(0x415490aab784c47e25120,43,62),(0x1e69cac876a41331de4c37,45,52),(0x156aa52dd4fbc1d1b4431,45,57),(0x1dc222bf552dc0505c2646,46,61),(0x532f4d46580a38b90c2997,48,54),(0x4280b8b43a322a40d23479,50,50),(0x46bc1a6f87f9ba4b31641,52,61),(0xfde9e0b304ca4e0abc40,53,61),(0x2c886ab38408e487706fef,56,62),(0x18bb944da547e57c0e843b,57,57),(0x3c23591e4a89e4f949e04c,57,59),(0x10b9bf1232430e8754448e,58,61),(0xf60cca9b5fb828128ede4,59,62)]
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
theorem conclusion : AffineWireTree.Solves t2531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2531

namespace W113Vega13.C08.N2532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28f10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,62280,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,65297,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x30090,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,54422,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,38608,0x111021000011,[.raw 2 0x357dff5 27 0x12f024b3e323b19363230192d012b012601962428180a1701af15]⟩,⟨2,9441,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e02013e0130012c06]⟩,⟨2,0x29c67,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,28130,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1dd92,0x1001010111002,[.raw 2 0x1f7757f 13 0x193b1933012b01283209013a02]⟩,⟨2,68227,0x1001010111200,[.raw 2 0x1f7757f 10 0x13e013b013406013a02]⟩,⟨2,15777,0x1001010121001,[.raw 2 0x1f7777d 17 0x193b1933012b01283209013d0136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2532.length) := [(3936,0,0),(10382,0,1),(10419,0,2),(8185,0,3),(8162,0,4),(8394,0,5),(9014,0,6),(9281,0,7),(9376,0,8),(9230,0,9),(7972,0,10),(9741,0,11),(9453,0,12),(4029,1,1),(8121,1,2),(9449,1,3),(10233,1,4),(9041,1,5),(8734,1,6),(8297,1,7),(8200,1,8),(8483,1,9),(9578,1,10),(8097,1,11),(8362,1,12),(0x6353bd,1,46),(3765,2,2),(9081,2,3),(9994,2,4),(9405,2,5),(8189,2,6),(8800,2,7),(8956,2,8),(8362,2,9),(9727,2,10),(7880,2,11),(7869,2,12),(4096,3,3),(8233,3,4),(8956,3,5),(8896,3,6),(9866,3,7),(10133,3,8),(9422,3,9),(8282,3,10),(9815,3,11),(9357,3,12),(0x5cfeb,3,32),(3264,3,46),(0x1aff3,3,50),(0x129566,3,53),(0xe7d91,3,61),(0x122de3,3,62),(4076,4,4),(8621,4,5),(8772,4,6),(9362,4,7),(9459,4,8),(9016,4,9),(8343,4,10),(9354,4,11),(9082,4,12),(0x2274a,4,59),(4402,5,5),(9482,5,6),(9149,5,7),(9033,5,8),(9390,5,9),(8567,5,10),(9648,5,11),(9644,5,12),(4268,6,6),(9417,6,7),(9657,6,8),(8877,6,9),(9362,6,10),(8725,6,11),(8517,6,12),(4157,7,7),(8084,7,8),(8886,7,9),(9645,7,10),(8580,7,11),(8999,7,12),(3827,8,8),(8929,8,9),(9674,8,10),(8561,8,11),(9177,8,12),(4400,9,9),(9641,9,10),(8552,9,11),(8626,9,12),(0xdbc5d,9,53),(3920,10,10),(10217,10,11),(9936,10,12),(3960,11,11),(8195,11,12),(0x4c1f0,11,47),(4091,12,12),(0x1fe79,12,43),(0x19dc74,12,53),(7566,14,59),(47063,16,31),(64403,16,50),(0x195ee,16,61),(79957,16,62),(0x2395c,18,59),(39320,20,59),(0x297a8,20,61),(0x39b08,22,59),(0x5ed7c,24,45),(0x5d2c3,24,47),(0x355ae,24,53),(85722,28,59),(0x40226,29,31),(0x827c9,29,35),(21393,29,43),(0x49d64,29,44),(90265,29,48),(0x41eba,29,50),(0x6e86b,29,59),(0x381e4,29,61),(0xc54d9,29,62),(28853,31,46),(0x32e593,34,36),(92755,34,43),(0x2d329c,34,59),(0x1be2ac,34,62),(1145,35,40),(0x18f7e1,35,44),(0xe894e,35,54),(0x2b156,36,44),(0x77901,36,51),(0x11c396,36,57),(0x57a24,37,47),(11127,38,53),(0x1d298,39,46),(205,40,43),(23667,40,48),(13596,40,57),(96181,43,44),(4769,43,45),(79120,43,46),(2637,43,53),(0x13d8f4,44,44),(92257,44,45),(0xa5d9b,44,46),(0x28bb8,44,47),(0x460c3,44,50),(47922,44,61),(0xb3c0a,45,50),(0xd3003,45,59),(57792,45,61),(0x89178,46,48),(0x60546,46,53),(0xab249,46,58),(0x22bf0b,48,54),(0x60f09,50,50),(0x81028,52,53),(0x13523a,52,59),(0x1318df,53,62),(0x12ea2c,54,58),(0x23917b,57,59),(0x225fde,57,62),(0x44c44,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86386,![4,-1,-3,3,1,-2,-1,2,0,-3,-2,4,2]),(356,![31,-26,-28,29,20,16,-8,-22,-25,-18,40,-39,-27]),(167,![1,6,-27,-21,-11,15,-29,25,40,-7,5,-8,-24])]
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
theorem conclusion : AffineWireTree.Solves t2532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2532

namespace W113Vega13.C08.N2533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24d221e482cb0f15978,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0xb698d7b70ce88cb2b0,0x1100100111200,[.raw 2 0x17df57f 14 0x13602013c013a01390138012f0a]⟩,⟨2,0x11a8fd71770eb49d338,0x1000120111100,[.raw 2 0x1fdf55f 31 0x193c323b32394b3832361935012b012601c8240a20141f141801af19012f02]⟩,⟨2,0x109573bc3fa4f1d49d0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0x547764b174a1d50aa0,0x111021000011,[.raw 2 0x357dff5 31 0x12f02193c323b32394b3832361935012b012601c8240a20141f141801af19]⟩,⟨2,0xa650fb66dc7ab9a7c0,0x1101112000,[.raw 2 0x3f5d5ff 10 0x13c0201390136012f06]⟩,⟨2,0x21f0da8c9e5daf61f10,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1390136012f06013c02]⟩,⟨2,0xdcf15cc20e7a433e8,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x10e4bc89a4b3b8520e8,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1b32d77d849fbb32f0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1211203584b3c439420,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0x15e839be961da8c1dc0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2533.length) := [(0x4e4d1d32a8c8cdba138,13,57),(0xaab82d90c9304ef690,13,59),(0x24847fd0131ef11ce50,13,60),(0x775c170b9c6789f748,15,59),(0x38bd189fe87324f4280,16,30),(0x24ab79304b853fa52b0,16,31),(0x88a11d57d229997c40,16,43),(0x407d8a35bddcaf4a0c0,16,48),(0x45d18101eb2e822e5f0,16,56),(0x1eea9a4fc7834aa860,17,53),(0x5854c3139febf13dc88,20,45),(0x1b07f3f4befbda23bb8,20,59),(0x1b7302a5769456f4f50,21,53),(0x600dba8c1f696c7c34,22,59),(0x24d49c2ca700ef47c8,24,47),(0x44f257e9e4b14bf0a0,24,53),(0x1dc790a934d32cb3d50,25,53),(0x8032833f4574071ed8,25,60),(0x72d84f138b8b78fbd50,29,30),(0xc01a2646f44006c080,29,35),(0xff27b1ce29be3d3a80,29,43),(0x6db169bab1bc2831b8,29,47),(0x14776332cd767618750,29,56),(0xdb48cd11848b8d2cf6,29,59),(0x383ab0ce01122c0920,30,34),(0x7b4c90be384f3d2f310,30,57),(0x2292f75a79d4ce96810,30,60),(0x40c2550711e68d563a8,31,53),(0x2113f260919f3fdb068,31,54),(0x1b7b19c392b984111b8,31,57),(0xe7e2693b4b2d265088,32,53),(0x22684ac67371ed357a0,32,60),(0x237c12763e2abbe8ca0,33,53),(0x94c32d103faf636c1c8,34,56),(0x854a6e14b368fa99c0,35,40),(0xf043f4588128d9280,35,43),(0x136034a72d562327fc40,35,54),(0x9513bdfd599ab024d20,35,57),(0xde337b3b7eec95ae0,36,38),(0x3557a76d5fe2ed6988,36,40),(0xcbaaa0d267594ebec0,36,43),(0x7f9a4157c338bf6b4b8,36,50),(0x5c49a201c3580fa40c8,36,51),(0x797e29cbdbd7584cd80,36,52),(0xfb5f54e1b32c5de1c70,36,54),(0x11d683ad5f66e6565c00,36,60),(0x348bd6350194c11c57,38,59),(0x16562bfdede50de7290,38,60),(0x6c0f2ad0d65530a68,40,43),(0x59525590a4b9a511e0,40,47),(0x2c8c43ba5f144c2465,40,59),(0x6d9784eecaabe00c,43,43),(0x6c02750a3a1f383140,43,45),(0x9ddf957ae870a420b8,43,53),(0x100efd2f2efd99ce368,43,54),(0x1482bb8e817f9007e78,43,57),(0xdad71e5c88ff036f05,43,59),(0x74b4d489fc63ef58c0,43,60),(0x200d09b3f27cf6a6c84,44,54),(0x5dedaf901936ec437c0,45,48),(0x1305244f19c308582f8,45,50),(0x774338077cbcffb10c,45,52),(0x348f79f187a097d8650,45,56),(0x2067c9bb7bf7432706,45,59),(0x158b92ab21d0136603d0,46,48),(0x4a815a35412fc463570,47,57),(0xf0ec765f857f9290d8,48,48),(0x5730fbf262d6de7d97c,48,53),(0x12969230e7310e689218,48,54),(0xac322399254060ddfc,48,56),(0x2730bc282b45471193d,48,59),(0x657b04415a248890c54,50,50),(0xa5856c71a687deb9b43,52,59),(0x6e851aeeb405abf7294,53,56),(0x3cbd37650082698573c,53,57),(0x2d1f7f6edf05d1bb6c0,53,60),(0x810196e4096af3ee81c,54,54),(0x543cae238e464071404,56,60),(0xea1845059b68978627,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2533

namespace W113Vega13.C08.N2536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x66c4506,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0xd03953,0x111021000011,[.raw 2 0x357dff5 10 0x12f02013d0136013206]⟩,⟨2,0x6b020f5,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xc3c90f8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0xd977e76,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013a0138012c06]⟩,⟨2,0x5bad5a2,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13d02013102]⟩,⟨2,0x1c3fad1,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d0136012f06013202]⟩,⟨2,0x48a685,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013d013b012d06]⟩,⟨2,0x9663b4,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x515582e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x38b25ab,0x10120101100,[.raw 2 0x3ddf75f 10 0x13202013d0136012f06]⟩,⟨2,0x2dbc2c1,0x1001010110012,[.raw 2 0x1f775f7 12 0x13d022204013c013b013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2536.length) := [(0xe3d4d,0,0),(0x1c68f4,0,1),(0x1c6e59,0,2),(0x1c7864,0,3),(0x1c6b89,0,4),(0x1c685a,0,5),(0x1c6fed,0,6),(0x1c76ad,0,7),(0x1c66ef,0,8),(0x1c69fc,0,9),(0x1c7628,0,10),(0x1c71ba,0,11),(0x1c702f,0,12),(0xe3a59,1,1),(0x1c71b6,1,2),(0x1c6c99,1,3),(0x1c6bdd,1,4),(0x1c6fdd,1,5),(0x1c7397,1,6),(0x1c6ed2,1,7),(0x1c77fd,1,8),(0x1c73c8,1,9),(0x1c6f70,1,10),(0x1c6d98,1,11),(0x1c6f0e,1,12),(0xe3b4c,2,2),(0x1c6ed3,2,3),(0x1c6f42,2,4),(0x1c70a3,2,5),(0x1c6a13,2,6),(0x1c6f06,2,7),(0x1c7403,2,8),(0x1c6b95,2,9),(0x1c6e4e,2,10),(0x1c6be0,2,11),(0x1c74b3,2,12),(0xe3983,3,3),(0x1c7b6b,3,4),(0x1c709c,3,5),(0x1c6922,3,6),(0x1c6c73,3,7),(0x1c6778,3,8),(0x1c65ee,3,9),(0x1c6d11,3,10),(0x1c742d,3,11),(0x1c75be,3,12),(0xe39a7,4,4),(0x1c7407,4,5),(0x1c6fae,4,6),(0x1c6eb6,4,7),(0x1c7266,4,8),(0x1c6c1d,4,9),(0x1c6c69,4,10),(0x1c6e29,4,11),(0x1c72ec,4,12),(0xe3c40,5,5),(0x1c6e36,5,6),(0x1c6afb,5,7),(0x1c763b,5,8),(0x1c6fcf,5,9),(0x1c6a4d,5,10),(0x1c6dcd,5,11),(0x1c706a,5,12),(0xe3a22,6,6),(0x1c7175,6,7),(0x1c6e5f,6,8),(0x1c75e0,6,9),(0x1c71eb,6,10),(0x1c734d,6,11),(0x1c6bd3,6,12),(0xe3853,7,7),(0x1c6a3b,7,8),(0x1c70e3,7,9),(0x1c72ca,7,10),(0x1c7336,7,11),(0x1c6de9,7,12),(0xe3a96,8,8),(0x1c7537,8,9),(0x1c6b47,8,10),(0x1c6d6d,8,11),(0x1c7075,8,12),(0xe3e24,9,9),(0x1c7156,9,10),(0x1c705c,9,11),(0x1c6713,9,12),(0xe3a33,10,10),(0x1c71d8,10,11),(0x1c6ca4,10,12),(0xe386b,11,11),(0x1c6f08,11,12),(0xe3ca3,12,12),(0x249f282,14,53),(0x23a6654,16,31),(0x859b091,16,51),(0x708642d,17,53),(0xa12ae0,18,43),(0x1efb059,22,53),(0x1bf96a,24,48),(0x2a220129,24,60),(0x17f8f68f,29,30),(0x8b006ac,29,31),(0x2ba9d792,29,35),(0x1df5538,29,43),(0x5898fd7,29,44),(0x255e8758,29,61),(0x16b2db1e,30,34),(0xd30d895,30,57),(0xf466362,31,34),(0x30661d4,31,46),(0xab3417,32,44),(0x2b3fd11,32,48),(0x502c516,32,53),(0x407a63,32,60),(0xca19f0,33,53),(0x8a96ba77,34,36),(0x4ff8065b,34,61),(0x7d0e189f,35,44),(0x1c07ea00,35,53),(0xf230c9c,35,54),(0x2022c70f,35,61),(0x56a3d53,36,44),(0x33b08564,36,51),(0x2d050875,36,60),(0x2870e61,38,48),(0x13e8bcb3,39,57),(0xa40ac9f,43,46),(0xfe9da8,43,48),(0xb689b2,43,53),(0x90a8eb2,43,54),(0x1db1e3f,43,57),(0x6acbd8,43,61),(0x1c88e4e,44,44),(0x43775703,44,46),(0x21bc27f2,44,60),(0x23e62241,44,61),(0x2a5511b0,45,48),(0x25c2107f,45,54),(0x2e7d5ad1,45,57),(0x484c9537,46,47),(0x447e951f,46,48),(0x261f1d1b,46,60),(0x1028c959,47,52),(0xa60257e9,47,57),(0x8273b02,48,50),(0x3da01928,48,52),(0xf7bda3e,48,53),(0xf864771,48,56),(0x454453f2,48,57),(0x36f129f,50,60),(0x1193df49,52,53),(0x3b94132,52,60),(0x5687ef08,53,55),(0xaa16c61,53,56),(0x6cda7266,53,57),(0x1a290bee,53,60),(0xcedec7f,55,57),(0x3565d3fb,56,60),(0x4bc0eff8,59,60),(0x3bebf59,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6af8a,![11,-10,-17,40,19,-8,33,-14,-22,-20,-10,28,26]),(0xbfeda,![24,-30,-21,16,2,28,-29,12,-4,-40,14,-11,-27]),(0x38012,![17,-2,-8,-40,21,0,-5,-15,-6,-3,-4,26,-7]),(0x293824,![27,19,-14,5,-3,-40,5,18,-32,16,31,-6,-24]),(0x20ca0b,![6,7,5,5,-8,-14,40,-22,6,-7,-11,14,20]),(0x4240f,![18,-40,-13,28,18,-8,6,-16,6,-14,2,-16,-18]),(0x8abd1,![38,1,28,6,-16,-26,-26,15,-22,-40,15,-8,29]),(0x66890,![39,-16,-35,-30,-35,-36,34,31,-32,31,37,31,-40]),(0x5d397,![2,20,11,0,23,-8,22,-29,-40,20,-14,22,20]),(0x5ae7c,![27,-40,-7,37,26,-1,-23,6,-28,-20,-3,5,4]),(0x8a122,![25,27,10,-38,8,-5,-40,10,-22,-7,10,-17,1])]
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
theorem conclusion : AffineWireTree.Solves t2536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2536

namespace W113Vega13.C08.N2538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x10c5da9e051fafbfd8170,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012f02]⟩,⟨2,0x2ad3eab257721ba8269c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012e02]⟩,⟨2,0x3812b868a0001f9c964c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x5994536272fa76834e60,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013b0137012c06]⟩,⟨2,0x9d3e8940516240ace68c,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e02193e6e3d1937032b01260a2118200e1d041a0a140e0f01aa17]⟩,⟨2,0x1d94b78413d7f71e84a0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x6283041cc6bc6e36fa90,0x1001010111002,[.raw 2 0x1f7757f 34 0x1fa3e643d7d3c643901e13564341933192d102b06283c180a160a1204a61b013a02]⟩,⟨2,0x109b778bdb09bc9a4034,0x1020010001111,[.raw 2 0x1ff7f55 25 0x139020a3d0a380535052e052d0a2c0a240220061d020d0f15]⟩,⟨2,0x14bc95dc002678c44e74,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x2e83c3075cc0e3e76db4,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040138020304]⟩,⟨2,0x1305e9ad203d846ecbc,0x1020010101110,[.raw 2 0x1ff7757 25 0x12d02193d193b192f192e022b012801261e1d0a180a116415]⟩,⟨2,0x2e5a56ce8d8e98faad4,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x29750b699556b39890ec,0x121101010001,[.raw 2 0x375ddfd 25 0x193d193b192f192e022b012801261e1d0a180a116415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2538.length) := [(0x8245bdb0c9ac44ea2cd4,13,53),(0xae511d9a2e45af06b2e4,13,61),(0x14ff6501da92a67728324,14,53),(0x1ae40fb9271667f0d827c,14,57),(0x812c1bb7a65e384283e,15,60),(0xd502efa5e381ce182a4e,15,62),(0x7d0d77dec9d63190682c,16,53),(0x7664400790540c634f58,20,36),(0xceccdf17f61156631bd6,20,48),(0xba4543ae196c74f6dccc,20,53),(0xcd4171fe09c7417f6872,20,60),(0x37828e09193f1bf9ee2,21,60),(0x260f1e3c1f9f333a0350,22,53),(0x1a2e6682ac3e16c73e36,23,48),(0x23a23c025e5db5f2a43e,23,62),(0x46cb9067fcf37b8d0808,24,24),(0x30a7528b621cfd0aea308,24,36),(0x70b14343f1bd0f55ee4,24,43),(0xbb3a148ec70ed6ed0946,24,48),(0xc399f7bd9b82a76e863c,24,50),(0x1d8e200fec669ab412ac,25,48),(0x8eac742a597f788a94ba,25,60),(0xa313d19475752be10c98,25,61),(0x126218501001c084c71ae,26,48),(0x1915b9d68b5a22a516b68,26,53),(0x2412677222273e318138,26,62),(0x81764cdb702c6040e648,27,36),(0x34ac4950714b52f1f7f0,28,36),(0x51dfbdfcab224a1aca80,29,30),(0xe7ab71898da5dd1c28d0,29,36),(0x14591c499e477aa9f4df8,29,55),(0xd0232d1082c32da34c0c,29,56),(0x1b7dc0834ba75f57ff920,30,36),(0x14d773482106f6726dbe0,30,46),(0x1669e3dc00780be99939c,30,48),(0xdbe98ea7e6f4b2bbe2a4,30,53),(0x3a105e5cadaa0f3afdcf4,30,61),(0xbc06c843e8b668823a6c,30,62),(0x121cd7d93756c14ff64b8,31,61),(0x2759e0322269a1dbff018,32,36),(0x15182747f4a370a2698ec,32,44),(0x2e19ac70d96ff6b39ef4,32,60),(0x160c0abcab5769e8bbbb4,33,48),(0x6d1d4e88d38f5779304f4,35,46),(0x25bc5031b2dfeee260a0,35,57),(0xb7ab85b97870790d4986,36,43),(0x5b354b84ada24c8410a,38,44),(0x3c45c8d44df8b5279a8c,38,48),(0x1de4986345a4853413e6,38,53),(0x30038a1cc131aa25b609,38,60),(0x37af2c4701aca9712116,38,61),(0xb24dfef99871eddaf70,38,62),(0x1ad09d38541b57e49dc,40,43),(0xc4bc1e74b9bcbf0f22a,40,60),(0x7b4e364e02b7e13e7da,40,62),(0x2352201205bf3cbb1aa4,41,48),(0x2bc58e7b3c1c126bf90,41,60),(0x361ff826d3149d9518f,43,43),(0x7b6b56c9fe514f891b8e,43,44),(0x514f4690a45a7c0088ac,43,45),(0x7f07dc62d39c71aea50e,43,46),(0x14ce32e37e1302dcc265,43,48),(0x1987c0834049334cf51,43,54),(0xac4217082d7cc51fe61,43,57),(0x6e7bb8011cb52574ef51,43,61),(0x1e4669579fede275026b,43,62),(0x1f9f3ed25dbaa5ea83b08,44,44),(0x5cc26f48246f8cac37106,44,46),(0x1c5f83a3ee5e4c2ad3511,45,60),(0x25be8c0892d1e8ca40bb5,45,62),(0x3808b9a6012c1dc7ff106,47,47),(0x2e50a00177f65bde34986,50,61),(0x9e187421fe1da49d9a56,51,62),(0x1eccd310bf8d6304ce490,53,55),(0x7a0bd69120e89cefc903,53,62),(0x2bf567dc80d71da7c0f6c,54,62),(0x32114ee51f69255e6acf6,56,61),(0x14994243bb241bea3fba6,57,57),(0x90f871fd121a5e0e2936,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2538

namespace W113Vega13.C08.N2539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6ee4b03,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x8cc72cc,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x49a7764,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012f02]⟩,⟨2,0x8561fcf,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x76120a0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x5dab932,0x1110010001112,[.raw 2 0x15f7f57 35 0x1390136012f062d3e143d0f3741350f303c2c022b1927181d041a061908180413691b]⟩,⟨2,0x1b59576,0x1001011210001,[.raw 2 0x1f75dfd 30 0x4bf35212b052a0a282126321f321a02fc19321532110cf215013d020104]⟩,⟨2,0x5ce5249,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x610e17c,0x110100201100,[.raw 2 0x35dff5f 23 0x13d0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x384fab6,0x110121001011,[.raw 2 0x35ddf75 10 0x12f0224020306013802]⟩,⟨2,0x99d739,0x121101010001,[.raw 2 0x375ddfd 25 0x193d193b192f192e022b012801261e1d0a180a116415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2539.length) := [(0x36ce3,0,0),(0x6d4f5,0,1),(0x6d31e,0,2),(0x6d294,0,3),(0x6d9bf,0,4),(0x6d495,0,5),(0x6d592,0,6),(0x6d338,0,7),(0x6d3c8,0,8),(0x6d45b,0,9),(0x6d22d,0,10),(0x6d267,0,11),(0x6d4f1,0,12),(0x369a9,1,1),(0x6d5cc,1,2),(0x6d7b2,1,3),(0x6d4b6,1,4),(0x6d441,1,5),(0x6d477,1,6),(0x6d408,1,7),(0x6d45d,1,8),(0x6d434,1,9),(0x6d730,1,10),(0x6d79a,1,11),(0x6d31f,1,12),(0x800e8ca,1,43),(0x8cee9d64,1,46),(0x9ca65d95,1,56),(0x36ae5,2,2),(0x6d548,2,3),(0x6d303,2,4),(0x6d577,2,5),(0x6d643,2,6),(0x6d514,2,7),(0x6d5d7,2,8),(0x6d59f,2,9),(0x6d54e,2,10),(0x6d54e,2,11),(0x6d5ec,2,12),(0x369f0,3,3),(0x6d22f,3,4),(0x6d67b,3,5),(0x6d72f,3,6),(0x6d5e0,3,7),(0x6d65b,3,8),(0x6d647,3,9),(0x6d3fe,3,10),(0x6d3c0,3,11),(0x6d7a2,3,12),(0x36d14,4,4),(0x6d47c,4,5),(0x6d3b1,4,6),(0x6d503,4,7),(0x6d3df,4,8),(0x6d476,4,9),(0x6d268,4,10),(0x6d242,4,11),(0x6d4b2,4,12),(0x36a5a,5,5),(0x6d4ac,5,6),(0x6d4c3,5,7),(0x6d4c8,5,8),(0x6d4a8,5,9),(0x6d679,5,10),(0x6d6b9,5,11),(0x6d40f,5,12),(0x36d35,6,6),(0x6ce69,6,7),(0x6d3c4,6,8),(0x6d3a3,6,9),(0x6d5cf,6,10),(0x6d723,6,11),(0x6d4a2,6,12),(0x20f4d047,6,48),(0x36dc2,7,7),(0x6d609,7,8),(0x6d5db,7,9),(0x6d720,7,10),(0x6d602,7,11),(0x6d39a,7,12),(0x36a9e,8,8),(0x6d521,8,9),(0x6d689,8,10),(0x6d65f,8,11),(0x6d46a,8,12),(0x36a73,9,9),(0x6d682,9,10),(0x6d674,9,11),(0x6d40e,9,12),(0x36a25,10,10),(0x6d3ce,10,11),(0x6d777,10,12),(0x369ca,11,11),(0x6d7e1,11,12),(0x3697b,12,12),(0x2341966,12,43),(0x223ec9,13,43),(0xfa51214,13,47),(0x237522dd,13,48),(0x1236b06a,13,53),(0xe06601d,13,61),(0xfd1ec7d,14,47),(0x31b87a4e,14,48),(0x9b272e1,14,53),(0x61d3ec4,16,31),(0x1af916f,16,43),(0x22f2cab2,16,60),(0x10168473,17,48),(0x14a46f8f,17,60),(0x8799930,20,60),(0x22482352,24,48),(0x13403247,24,53),(0x13a33c18,24,60),(0x336bc1,25,43),(0x39199092,25,48),(0x192fac91,25,53),(0x21c48894,25,61),(0x161f41ef,29,30),(0x146e997c,29,31),(0xdc11a08,29,44),(0x93ad94a,30,57),(0x868a076,30,60),(0x14b14cb1,30,61),(0x2d42dffc,31,53),(0x3a5e6310,31,57),(0x446be3be,35,36),(0x147e41a8,35,44),(0x301c060,36,43),(0x6738a63e,36,44),(0x82278b73,36,45),(0x11395293,36,46),(0xb50f004b,36,48),(0x35679aae,36,52),(0x640f3c9,36,54),(0xd764a3ab,36,61),(0x22b375,38,60),(0x3d0d03,43,43),(0x466b429,43,44),(0xdc2b6a7,43,46),(0x1499759,43,48),(0x36934735,44,60),(0x16502fa9,44,62),(0x5e57533,45,57),(0x2594c7f1,45,60),(0x3ccf230d,45,61),(0x442c999f,46,47),(0x1b83bc31,46,53),(0x2bd09a04,46,60),(0x29c5a9e6,47,47),(0x12a08d8a,47,60),(0x2d37d550,47,62),(0x19b212fc,48,53),(0x11a34a0,48,56),(0x8ed9b13,48,57),(0x30a2c105,53,56),(0x3fcbb13,53,57),(0x7f26a7d,53,60),(0x4f849f2c,54,61),(0x35c1a4c2,55,57),(0xbaff480,56,57),(0x3b6b94aa,56,60),(0x58658602,56,61),(0x1b10b5ff,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6342ab0,![0,0,0,2,0,0,4,-4,-2,-1,0,2,3]),(45403,![31,-5,-18,21,24,10,17,-40,-29,-29,3,21,-11]),(0x24814f5,![0,0,0,0,1,0,-4,4,0,0,0,0,0]),(0xae127,![5,2,5,3,-7,-1,39,-40,-5,-5,-4,3,4]),(0x1c907f4,![2,-4,0,4,2,-2,-2,-2,-2,-2,3,4,-4]),(0xae122,![22,-38,5,35,22,-19,-22,-21,-20,-22,29,36,-40]),(0x8ec9dde,![2,-4,-3,-3,3,-1,1,0,1,1,-1,-3,-2]),(0x32e0347,![0,0,0,2,0,0,0,0,1,-1,0,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t2539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2539

namespace W113Vega13.C08.N2542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xed49a874b3a59d9ac2930,0x1101001012011,[.raw 2 0x177ddf5 6 0x13e02013202]⟩,⟨2,0x2ee76ff48465c09626a668,0x1101021010011,[.raw 2 0x177ddf5 15 0x13e023d013c0131012f020b013202]⟩,⟨2,0xd9759abe7c8b50ccebe7e,0x1201001011011,[.raw 2 0x1f7dd75 10 0x13e02013c0132012f06]⟩,⟨2,0xb2c4af025030e12abaa6c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x73cfba40645c164306c68,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x583f31aee7d85cea8f5b5e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0xf1a32bd0762a069694f7e,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013b0137012c06]⟩,⟨2,0x129f3b880392e1dc679c00,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x2544fe502b5d3bb2cd55bc,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0139012f06012c02]⟩,⟨2,0x4383062c65ea48042ecd0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x63be4549d6fa18fc5228c,0x1001010120100,[.raw 2 0x1f777df 32 0x1380203903e01fa32642f01962d062b012803f42432200a1f0a1e781d03a917]⟩,⟨2,0xbe3d2688931217e01a82c,0x10120101100,[.raw 2 0x3ddf75f 15 0x13202013e023d013c0131012f020b]⟩,⟨2,0x3af41a1a6abc9a9ef5550,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0136013206012f02]⟩,⟨2,0xf9426962e45268f05167e,0x110101021011,[.raw 2 0x35ddf75 32 0x3903e01fa32642f01962d062b012803f42432200a1f0a1e781d03a917013802]⟩,⟨2,0x12d1f96313dde54ba612c,0x1001010111200,[.raw 2 0x1f7757f 10 0x13e0138013206013a02]⟩,⟨2,0x108b9b2e394194f237d072,0x1001010210011,[.raw 2 0x1f77df5 12 0x13d022204013b012d012c06]⟩,⟨2,0xdd6f7ed20c7af60e8d5fc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x102e0c2f18881fa3e4fc0,0x110101000211,[.raw 2 0x35ddff5 10 0x13a02013e0138013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2542.length) := [(0x4ae74358cdc8182309ae62,13,62),(0x45ed7b1b35d45a4f36e156,14,62),(0x14083381816722f0150be,15,53),(0x7f4f05b13dba820d702c6,16,43),(0x416853d80af3abfec9dbd6,16,45),(0x3939d3513a28f2b2310c0,16,48),(0x8339ee0d63f7fbbe6d8f0c,16,57),(0x8f11a1437845903cd4836,16,60),(0xd1ee73cd31dc9a5c528ee,17,48),(0x65e7b8d087babb703c61ea,17,62),(0x65c22a193fedfad5886b8e,18,45),(0x8048c85c4ad35d628af96e,18,48),(0x1a34972a9242cccb697c9c,19,48),(0xa61e68edb88d1183d3febe,20,50),(0xec77087d029680c731af4,22,46),(0x52b3f02e635e6d458d4a0c,22,48),(0x5565f1fdd27f8089cf35a8,22,61),(0x10b609b54c5451a342636c,24,50),(0x122c11bf80d4776ea01ca8,25,29),(0x12654f6250fcddb238415c,25,59),(0x4223efb9efedf4c1b7aaae,25,60),(0x659f47b82d5769f0bb624e,25,62),(0x106717d688cf5a100203f0,26,36),(0xa99cfd253788fdc4ec13fa,26,46),(0x237e8c6949a4722122278e,26,60),(0x5545a4b6c2c6f15f0a7f0,26,62),(0x520f2b3b486200b20eba44,27,53),(0x5595fe56f2cfc2b6f9d31a,28,44),(0xd61c165df730fcf894a78,29,29),(0x10b7c18a16d8ea7e99cb9c,29,32),(0x161ac8961105bc8833dffc,29,33),(0x24e54a72d5bae3f2e29b94,29,39),(0x29e15a741216083d3379b6,29,44),(0xcb90f5cccd2f475f7b8bb8,29,47),(0x1a09d2043e6fb15fc86de8,29,50),(0x24b0203a6ed37a0539c272,29,59),(0x56ed0cf5c3477828f3996c,29,61),(0xb2a60e62bae5b54d7982dc,30,60),(0x1173faf992b60014d12744,31,34),(0x18c6489ac010ce57d8c86e,31,45),(0x13f233aff854aaf3caa0218,31,47),(0x1be502057410498c29d45e,31,60),(0x32e2f9f875d7707deec788,32,44),(0xaab1d0b73417a8403dd7e,32,46),(0xb7b5ad574966cf31ba2fc,32,52),(0x1e6ee2746e7b9a6a15214c,32,59),(0x1054e1cb9944776518e7ba,32,62),(0x8dbdef1d040b64abb22ec,34,43),(0x27301d739afbf3a8b949a,35,40),(0x2e5423377645185cfdc20,36,43),(0x2380b5d6156e9c8e8aaf0,38,44),(0x5f39811345be760eb432e,38,53),(0x1674eca870a5edaf82d0d,40,43),(0x33ea372eb220f0207721f,40,44),(0x1e3b265bab4a09fb055e3,40,45),(0x1279ec552e1137e7145ab,40,50),(0xcce8c0ba04db810885a9e,42,48),(0x4cb9291bb74600b5b5a1f,42,53),(0x470f8339246ca848eaf0,43,43),(0x93e678f423e29b98036b6,43,46),(0x8777a3297070dc50230da,43,53),(0x6755379eb801efed41c2e,43,57),(0xe0d4c8e8e6d58dc1ffd93,43,60),(0xb21a831cf14052bb955f4,43,62),(0x38b82985c68df839a54459,46,52),(0x50e66a88cb5b950a0d9558,46,56),(0x41f1099824288c3fceda50,47,47),(0xd440d86fe2afd92a43e24,48,48),(0xc43bfa5d061f2e6b438bb,51,60),(0x164908d0e45972dfbcddbf,52,52),(0x9b757f85332a1cc65163cc,53,55),(0x1be7c66d29e4f82ccde6ea,55,62),(0x92205e2a894022d04d4007,60,60),(0xa08f2fe9fe2fc35480aab8,60,62)]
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
theorem conclusion : AffineWireTree.Solves t2542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2542

namespace W113Vega13.C08.N2544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x1cbb6e8a0448d02b873c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012e02]⟩,⟨2,0x65483c33347eb2eb4380,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0136013206012f02]⟩,⟨2,0x51ef91dde10d18fa48fa,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x27952f7f8fce4fe40412,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390138012c06013a02]⟩,⟨2,0x37bd114b043fda0d5a88,0x1001010110002,[.raw 2 0x1f775ff 21 0x23f013e013d013c012f0207020d013a0139012c06]⟩,⟨2,0x1ffb9af7171531c3692c,0x1001010111002,[.raw 2 0x1f7757f 8 0x13f020704013a02]⟩,⟨2,0x1881d66b63a68a4299e0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x3da866f9aa5bded04d2,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x22e3c9bea7ceceddf6f2,0x111021000011,[.raw 2 0x357dff5 10 0x12f02013d0136013206]⟩,⟨2,0xa0da6b7076e0760de38,0x2010010001111,[.raw 2 0x3df7f55 10 0x13902013c012e012c06]⟩,⟨2,0xb1d23cc05d38c4b9e34,0x1010020001111,[.raw 2 0x1dfff55 17 0x13902013e013d013c012f022c0207020d]⟩,⟨2,0x209d21db4681f5b64608,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x13356d24ee8e94bfe6c2,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x9e52cba79c50231c178,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0139012f06012c02]⟩,⟨2,0x5dae6d2775c2d180f84,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x332ee581dd208b278678,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013b0137012c06]⟩,⟨2,0x3b503f49250077e188da,0x1001012010011,[.raw 2 0x1f77df5 10 0x13d02013b012d012c06]⟩,⟨2,0x52bced6e13ee28b3cd2a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13d02013102]⟩,⟨2,0x26f6c61f02174fb00f84,0x1101021010011,[.raw 2 0x177ddf5 10 0x13d0136012f06013202]⟩,⟨2,0x32dc9b5bb8cbcab75ac,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1eaf8ba0eca40abd3d6,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013d013b012d06]⟩,⟨2,0x14bd9c75f4b9f59560c2,0x10110201110,[.raw 2 0x3dd7f57 21 0x12702013f013d013c013b012f012c0223020c0211]⟩,⟨2,0x2c7e963b5780acabbdae,0x1001000211001,[.raw 2 0x1f7fd7d 28 0x13f02233e233c193a193702290a203e1e041d0a1b0e190e0e01b417]⟩,⟨2,0x4145b5b7fb94284cf34,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13f020604013c012f012706]⟩,⟨2,0xd3ad80ceb7aa518826e,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x152548fc51b0ba845684,0x110121000011,[.raw 2 0x35ddff5 12 0x12f02240401390138012c06]⟩,⟨2,0x9a601086a7c7e1fff4a,0x110121001011,[.raw 2 0x35ddf75 12 0x139012f012c022408013802]⟩,⟨2,0x1035695fc0fd64da1fb6,0x110110200110,[.raw 2 0x35d7fd7 12 0x13c012f012706013f020604]⟩,⟨2,0xfd022bcd0d2469ecbc4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1d7d7c2b64a12339cd6a,0x121101010001,[.raw 2 0x375ddfd 23 0x193f233b0a2f012b01280226221d061b04186e13012d02]⟩,⟨2,0xe917e4a9942293a1a98,0x1110010000112,[.raw 2 0x15f7fd7 18 0x13c0139012f06013f013d013a0132012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2544.length) := [(0x291b438dcbbe1b3e8f4,1,42),(0x403adf26ad8030a0e0e0,14,14),(0x165232991b764333d110,14,61),(0xb6ed6f436ab7b4ac4166,15,63),(0x6d9673a772e76c447844,16,16),(0x2d2721b6c844a002b708,16,26),(0xf2b819aa6245b158fac,16,43),(0x114ac8dc87f365afc4478,16,57),(0xfebbfe9a76e48556806c,17,48),(0x173fbd9772a1b149212e,17,61),(0x9676b8a376959419eba,18,48),(0xec543b5c84b55d409cbc,19,48),(0x2660e6952dfe098acc34,19,60),(0x119ec64a6e44b4c76154,20,24),(0x134691c8924ba800fafc,20,39),(0x2ff970f822d64013222c,20,48),(0x3c3ed0a3592255dcf180,20,50),(0xa3befdbc4f53e4d34ba,20,61),(0x13c03565cbf05013c7fb8,20,62),(0x3220e9fe6bf843e8b7d6,21,46),(0x7065f1ca20b0b2ca52fe,21,48),(0x4c43d44c4b5a32442bc6,24,62),(0x95ee6155683eedd6b7ec,24,63),(0x11b530df92d2bd327180,25,29),(0xe7033e6911063ef79abc,25,46),(0x10a3c50556659cc11ae62,25,63),(0x22d5539f11b6486022582,26,46),(0x8f5e348418b4b4a9f5a6,26,60),(0xdd90af97e31c4b387fce,26,63),(0xc2ff5b58ebcd112954,29,30),(0x719785b9259b1f83db64,29,32),(0x3cd51757fe4a2626da8,29,38),(0xb824843ab200c223be6,29,43),(0x8d344e4059cddc1d0ec6,29,61),(0x1dcef55a47fa456b4270,29,62),(0x2e0daa3ce50c630aa5ce,30,60),(0xa8a87afbaa95a662e374,30,63),(0x1bfd767fbf6097279a4a,31,59),(0x1ecd5af7366fe527bfcc,32,32),(0xe8bfe50f69c08d5be73a,33,46),(0x5052a630da0d3471fe9a,36,43),(0x245cad0ba95e73b7c2f3,38,44),(0xab2064872e227eb4ed9,38,46),(0x23d410ab2763dada32b1,38,48),(0x817beb2944c1066b5ad,38,59),(0x14a7179787b3a19106d5,38,61),(0x35307659ad7437ac6735,38,63),(0x271f8dde6bb8c082cf2,40,57),(0xbff18a521c1475b34af,41,44),(0x6ad2514cf09e742fe57,42,44),(0x1e46cd07bb2e0c15e4db,42,47),(0x1b358074968fb5f660a,42,61),(0x332986b3fdf0528b9908,43,46),(0x244f73a3eda631a6117f,43,54),(0x2463f2995ef98407558,43,57),(0x4ce6b1f6fa4f2e35bc3c,43,63),(0xbb0b4098d99c5ce96787,48,48),(0x7f325550a47d95f8ed5f,50,62),(0x12ea3cfda4568c2168f08,53,55),(0x10333e0e890f7a72d8b52,60,60),(0x7021ac38bfc2d83494ba,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2544

namespace W113Vega13.C08.N2546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xcd6ab550a349ee476,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0xb6a11388cf82b00e8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0136013206012f02]⟩,⟨2,0x75219fd0e90070e48,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x4f9313773f419e20c,0x111021000011,[.raw 2 0x357dff5 10 0x12f02013d0136013206]⟩,⟨2,0x1a977ec83555d21fa,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x37fcf70ee7be5a258,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013d013b012d06]⟩,⟨2,0x747bf3a3b73483b0,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x14a083bf91ea2fdf8,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0xbeac4f26b3790381c,0x2010010001111,[.raw 2 0x3df7f55 10 0x13902013c012e012c06]⟩,⟨2,0xbe1607932f082628e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x681c3dcf0441614bc,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0139012f06012c02]⟩,⟨2,0x27978e4cd9d24b8d8,0x1001010121100,[.raw 2 0x1f7775f 14 0x13802030401400130012f022408]⟩,⟨2,0x96c69c9b693a9bd98,0x20110101100,[.raw 2 0x3fd775f 12 0x1320201400130012f020c08]⟩,⟨2,0xe1f612850c591a8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x13982acec9a6ae364,0x110101020001,[.raw 2 0x35ddffd 10 0x1400224040137020304]⟩,⟨2,0x4dd0586a73bd516c,0x110101020011,[.raw 2 0x35ddff5 14 0x1400130012f0224080138020304]⟩,⟨2,0x68aeb865eb9beaf38,0x110110201110,[.raw 2 0x35d7f57 12 0x127020b0401400135013006]⟩,⟨2,0x2f2a8e1ed3c9b84a,0x110112001110,[.raw 2 0x35d7f57 12 0x13f02030401400135013006]⟩,⟨2,0xaada3fc1f04dd0f4,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x14001350130060127020b04]⟩,⟨2,0xa9db5a4ab54eb90a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13d02013102]⟩,⟨2,0x238c48e35316f5b54,0x1001001211001,[.raw 2 0x1f7dd7d 16 0x14001350130020308013c012f012706]⟩,⟨2,0x42e337908677a5dc6,0x1001010101112,[.raw 2 0x1f77757 12 0x1330130012f060140022404]⟩,⟨2,0x22d8954e36e218186,0x1101001211011,[.raw 2 0x177dd75 16 0x14001350230012f020b02030c013e02]⟩,⟨2,0xea1b934c4ad3f7e08,0x120101010001,[.raw 2 0x37dddfd 10 0x140022404012d020904]⟩,⟨2,0x9afde879a7b4ed756,0x1121001010001,[.raw 2 0x177ddfd 8 0x140020c04012702]⟩,⟨2,0x1e201e2fcf23be8f0,0x1121001011001,[.raw 2 0x177dd7d 14 0x140020c020306013e0130012f06]⟩,⟨2,0x3db18e0d6810ceda4,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x1400135013006013f020304]⟩,⟨2,0x7c15f896b337cb2,0x110101010002,[.raw 2 0x35dddff 12 0x14002240401330130012f06]⟩,⟨2,0x69e6c3722ad0414fc,0x1001010210011,[.raw 2 0x1f77df5 12 0x13d022204013b012d012c06]⟩,⟨2,0x7f34248f4f8169b2,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2546.length) := [(0x267d276bfad238bbe4,1,16),(0x87a6724b05ba61bea,3,38),(0x1c07973713719c5ae,3,42),(0x427b90e0a684079752,13,57),(0x157bd9801145d554ee,14,63),(0x182bca71be77fc3c3e,15,57),(0x4caceceaf38f753f9c,16,35),(0x566f362324d9af38e,16,43),(0x31f28164fba72ba4c8,16,47),(0x22fc6af98f31591b0,17,17),(0x243da529eb9d0670e8,17,61),(0x16bbe6cb2409f4ebe,18,45),(0xae6a6628540e791a8,19,48),(0x1edf4358e2dcb58250,19,61),(0x2a0f61e38b76cb37d6,20,48),(0x1239b23c0419b10b0,22,53),(0xce87562b2a9344a6c,24,45),(0x2974fb8a75e67efb00,24,48),(0x9e0b8b8bab7b4a50,26,53),(0xc6e6c92fdffe685b2,29,47),(0x34994a174f0a672c34,29,63),(0x496562a7af499285e0,31,45),(0x2f6cda0f0eb5433de,31,64),(0x222746269ddba7020e,32,44),(0x4141e5066d9b04f84,35,46),(0x428ed6844cd247f72,36,43),(0x4c2353315ee0269106,36,45),(0x39e2cd0e4a34e0ba0,38,44),(0x26d455218fa9e23b,38,48),(0x3b9b7e6fe2bcddcf5,40,44),(0x9064f6ccf7ac46f2,41,48),(0x400cd3a33da27f78,42,44),(0x8879517e82e7b932,42,45),(0xa8b5fb76387b2a8c,43,43),(0xe94138a031c8100b6,43,44),(0x143338b80f0c6fd26a,43,46),(0x451160b7033d7385b,43,54),(0x1197da4da585ce1e0,43,60),(0x18b2996b9b4ae5b2c,43,64),(0x30d3b28481e2187f23,44,59),(0x20561ec1ddb3120b4b,44,62),(0x302a52c66dbf449175,45,51),(0x7ea7b0fa97c4ef54b,45,53),(0xe0015eaa620c63930,45,59),(0x1cc73bbc4c1fd7757,45,62),(0x100a6239a7e627bae8,46,48),(0x70bf83d75a3fb8156c,46,51),(0x1538009b89725437a3,47,47),(0x8bc8126df086a599c,48,48),(0x35b6cae717be905221,48,60),(0x285cf209cfc3a1e438,50,50),(0x413e35a58a75ca4ea0,50,62),(0x15aacc37705ca98a4f,51,53),(0x52022730f070e30726,52,53),(0x6206448cebabddbb9,53,53),(0x6e6afda44abfe02dc6,53,55),(0x6dd58fbd55ca9cc565,54,54),(0xf93dff065c0a20f00,54,60),(0x1c07c1f16da66b61c5,57,60),(0x6360bc8ff61d1a931,58,63),(0x558dcefb334186f61,60,61),(0x59b756129ca6ba32e2,61,64)]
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
theorem conclusion : AffineWireTree.Solves t2546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2546

namespace W113Vega13.C08.N2547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,52274,0x111021000011,[.raw 2 0x357dff5 11 0x12f021940012b01261907]⟩,⟨2,47055,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x2681e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,49575,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13d02013102]⟩,⟨2,24356,0x1101021010011,[.raw 2 0x177ddf5 8 0x13d020b04013202]⟩,⟨2,3559,0x1101021011011,[.raw 2 0x177dd75 10 0x13d020b020306013e02]⟩,⟨2,0x29143,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,17091,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,17338,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,61409,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013a0138012c06]⟩,⟨2,98727,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0139012f06012c02]⟩,⟨2,0x1b104,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1940012b01261907012f02]⟩,⟨2,56695,0x1000120101110,[.raw 2 0x1fdf757 11 0x14002192f012b01261907]⟩,⟨2,7728,0x111021010001,[.raw 2 0x357ddfd 11 0x192f012b01261907014002]⟩,⟨2,45216,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,12678,0x10120100100,[.raw 2 0x3ddf7df 10 0x13e02013d020b020306]⟩,⟨2,32058,0x10120101100,[.raw 2 0x3ddf75f 8 0x13202013d020b04]⟩,⟨2,24514,0x1001010210011,[.raw 2 0x1f77df5 12 0x13d022204013b012d012c06]⟩,⟨2,12890,0x1001012010011,[.raw 2 0x1f77df5 10 0x13d02013b012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2547.length) := [(4582,0,0),(9960,0,1),(10097,0,2),(9208,0,3),(9638,0,4),(9296,0,5),(8841,0,6),(9001,0,7),(9222,0,8),(8973,0,9),(9010,0,10),(9049,0,11),(9261,0,12),(4460,1,1),(8933,1,2),(9202,1,3),(9472,1,4),(9174,1,5),(9517,1,6),(9421,1,7),(9268,1,8),(9359,1,9),(9360,1,10),(9289,1,11),(9211,1,12),(0x24862d,1,46),(0x4ffe1,1,61),(4507,2,2),(9205,2,3),(10107,2,4),(9239,2,5),(9088,2,6),(9158,2,7),(9185,2,8),(9182,2,9),(9149,2,10),(9196,2,11),(9182,2,12),(4712,3,3),(9206,3,4),(9444,3,5),(9429,3,6),(9431,3,7),(9410,3,8),(9425,3,9),(9414,3,10),(9431,3,11),(9439,3,12),(0x238de,3,43),(0x108360,3,46),(0xacfb2,3,61),(0x4dd50,3,62),(5178,4,4),(9332,4,5),(8535,4,6),(8765,4,7),(9034,4,8),(8677,4,9),(8544,4,10),(8629,4,11),(9447,4,12),(4716,5,5),(9343,5,6),(9396,5,7),(9369,5,8),(9379,5,9),(9372,5,10),(9339,5,11),(9469,5,12),(5027,6,6),(9648,6,7),(9533,6,8),(9822,6,9),(9807,6,10),(9692,6,11),(9360,6,12),(4797,7,7),(9498,7,8),(9664,7,9),(9661,7,10),(9640,7,11),(9354,7,12),(4695,8,8),(9495,8,9),(9498,8,10),(9549,8,11),(9425,8,12),(4821,9,9),(9655,9,10),(9712,9,11),(9428,9,12),(0xea00a,9,45),(4864,10,10),(9727,10,11),(9383,10,12),(4925,11,11),(9224,11,12),(0x7399b,11,64),(4733,12,12),(0x3cbfa3,12,35),(21475,12,43),(0x1637d8,12,48),(95385,13,35),(0x195fb,14,57),(0x2142d,15,57),(0x93aa2,16,35),(33915,16,43),(0x3e25e,16,47),(0x84492,16,57),(0x28b8c,16,64),(0xb95fe,20,64),(83874,23,44),(46905,24,53),(0x374c9,29,35),(13434,29,43),(0x8851a,29,50),(0x5fd42,29,59),(0x57d5c,29,63),(82309,29,64),(6992,30,57),(0x1b506,31,57),(65436,32,44),(0x2c550,34,43),(0xf3184,34,63),(0xd84fc,34,64),(0x45778,35,60),(74173,36,43),(0x9042c,36,48),(0x6e0d3,36,51),(65063,37,57),(6087,38,64),(0x801db,39,45),(0x1e48b,39,46),(1194,40,43),(15142,40,64),(0x293af,43,46),(0x2589a,44,50),(0xbf415,44,52),(82576,44,62),(0x64958,45,50),(0x35af2,45,51),(0xcc570,45,52),(0xbbefb,45,59),(0x21923,45,63),(0xb4ea9,46,47),(0xea37c,46,51),(0x108a11,46,55),(0xba759,46,57),(0x52228,46,58),(0x6e7b2,46,63),(0x37b0e,47,47),(0x6abe7,47,57),(0x57004,48,60),(0x8971a,48,61),(0xbed85,50,50),(60294,53,61),(0x400d4,57,61),(0xead07,59,64),(0xc3708,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(638,![1,6,-1,0,5,-5,22,-1,-12,-36,-18,40,26]),(1198,![3,-6,9,0,-3,0,-20,2,3,0,0,19,-9]),(694,![16,-40,-1,0,-21,3,9,12,2,-3,-11,-7,7]),(3420,![17,-12,3,0,40,4,-22,-13,-6,-15,-19,-19,6])]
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
theorem conclusion : AffineWireTree.Solves t2547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2547

namespace W113Vega13.C08.N2549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f5ed,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x35ee9,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,60675,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13c02012f020304]⟩,⟨2,96801,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,279,0x211011001011,[.raw 2 0x3d75f75 8 0x12f020304013c02]⟩,⟨2,31908,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0139012f06012c02]⟩,⟨2,25195,0x1010010001211,[.raw 2 0x1df7f75 10 0x13902013b0137012c06]⟩,⟨2,38802,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,33297,0x1001010110200,[.raw 2 0x1f775ff 8 0x13802013a020304]⟩,⟨2,0x1b458,0x10110201100,[.raw 2 0x3dd7f5f 8 0x13202013e022304]⟩,⟨2,57010,0x1001011210001,[.raw 2 0x1f75dfd 30 0x4bf35212b052a0a282126321f321a02fc19321532110cf215013d020104]⟩,⟨2,44021,0x1010020001111,[.raw 2 0x1dfff55 12 0x139020138012f012c022408]⟩,⟨2,2267,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x244a3,0x1101201010011,[.raw 2 0x177ddf5 6 0x13e02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2549.length) := [(5348,0,0),(10052,0,1),(10478,0,2),(10202,0,3),(9470,0,4),(9568,0,5),(10950,0,6),(10002,0,7),(11246,0,8),(10105,0,9),(9846,0,10),(9423,0,11),(9842,0,12),(5028,1,1),(10118,1,2),(10246,1,3),(10130,1,4),(10204,1,5),(10096,1,6),(10342,1,7),(10460,1,8),(10059,1,9),(10236,1,10),(9929,1,11),(9928,1,12),(0xe7d31,1,47),(0x358443,1,62),(5209,2,2),(10128,2,3),(9799,2,4),(9797,2,5),(10628,2,6),(10100,2,7),(10938,2,8),(10198,2,9),(9894,2,10),(9643,2,11),(9941,2,12),(5069,3,3),(10165,3,4),(10163,3,5),(0x261b92,3,6),(10142,3,7),(10172,3,8),(10166,3,9),(10140,3,10),(10161,3,11),(10149,3,12),(0x74ccc,3,25),(73358,3,38),(0xa7a98,3,46),(5353,4,4),(10779,4,5),(9326,4,6),(10435,4,7),(8938,4,8),(9971,4,9),(10802,4,10),(10757,4,11),(10075,4,12),(5375,5,5),(9372,5,6),(10367,5,7),(9082,5,8),(10116,5,9),(10578,5,10),(10821,5,11),(10330,5,12),(5584,6,6),(9972,6,7),(11740,6,8),(10385,6,9),(9462,6,10),(9185,6,11),(9972,6,12),(0x6d354,6,29),(0x1cc43f,6,46),(5708,6,53),(0x2c9588,6,61),(4894,7,7),(9320,7,8),(10188,7,9),(10208,7,10),(10907,7,11),(10743,7,12),(5731,8,8),(10887,8,9),(8884,8,10),(9753,8,11),(10940,8,12),(4811,9,9),(10513,9,10),(9756,9,11),(9528,9,12),(0x1d6a30,9,44),(5067,10,10),(10935,10,11),(10780,10,12),(5080,11,11),(9511,11,12),(4624,12,12),(18298,13,43),(0x1f949,13,44),(59379,13,53),(0x1f98e,13,57),(0x4c698,14,47),(0x1a663,14,48),(0x19ff4,14,53),(55,14,57),(17296,16,43),(0x24247,16,48),(0xaaf42,17,48),(0xc2d91,17,53),(38014,18,43),(0x4bfcf,18,48),(87215,18,57),(63584,19,48),(0x30933,20,48),(0x29248,21,48),(29102,21,57),(98363,22,57),(42346,23,44),(11359,24,43),(0x19113,24,44),(71982,24,45),(46582,24,50),(8126,25,43),(56210,25,44),(0x3b28a,26,48),(71526,27,44),(37497,29,31),(52741,29,47),(0x21ff9,30,61),(42009,31,46),(0x3daf4,31,61),(0x42049,32,44),(21253,33,53),(0x51b9c4,35,36),(0x35449,35,53),(44156,36,43),(0x7e7db,36,45),(0x12f8a0,36,61),(6339,37,43),(8287,37,48),(142,41,43),(54173,43,46),(19156,43,53),(9132,43,62),(0x730b3,45,54),(0x826eb,45,57),(21891,45,62),(0x4a802,46,51),(0x3ccf3,46,53),(0xb9a03,46,55),(0xab400,46,56),(56590,46,57),(0x4a316,47,47),(0x1d24f,48,53),(0x88e0e,48,56),(0x6892d,48,60),(0x129fea,53,55),(0x132fc1,56,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41423,![2,0,1,0,-2,1,1,-1,-1,-1,-3,4,2]),(288,![16,0,23,0,-27,-23,31,-7,40,12,-19,-26,-7]),(1950,![10,11,6,0,1,-5,7,-21,-29,23,-22,27,40]),(760,![28,2,6,0,-24,-22,32,-13,40,0,-20,-17,7]),(35,![1,9,-3,0,-2,0,18,-32,-3,-40,25,24,-4])]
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
theorem conclusion : AffineWireTree.Solves t2549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2549

namespace W113Vega13.C08.N2550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x254cc72aec2c3e8bc,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x53e8fc27dc708d52,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201380224020306]⟩,⟨2,0x25511fe0faaba8e6a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012f02]⟩,⟨2,0x3debec6f73e16fb48,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x87e0f3cb3ea7ada12,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x131767639253ee952,0x211011001011,[.raw 2 0x3d75f75 8 0x12f020304013c02]⟩,⟨2,0x1f3e25d10ff6674a2,0x1010010020111,[.raw 2 0x1df7fd5 35 0x7d3e7d3c193b029339323801c8377d2e072b022601fa242821321d320d03901b012c02]⟩,⟨2,0x10e60792c8d11871c,0x2010010001111,[.raw 2 0x3df7f55 10 0x13902013c012e012c06]⟩,⟨2,0xbececcd5c6447be2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x2d14b662f0f34d842,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0139012f06012c02]⟩,⟨2,0xe85dccc76a97fff4,0x201101111000,[.raw 2 0x3f5d57f 10 0x12c02013c0139012f06]⟩,⟨2,0xfbb460be840c7b8,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x5f90685927c357b6a,0x1110010000112,[.raw 2 0x15f7fd7 33 0x13c0139012f061e3e3735193405331e301e2c012b02210a1f181d021732033c19]⟩,⟨2,0xe497d67ca7af97da,0x1110010001112,[.raw 2 0x15f7f57 31 0x1390136012f06143e193a2d35053405321430192c012b121d021908183217]⟩,⟨2,0xf32d5fa50d6627e8,0x110100201100,[.raw 2 0x35dff5f 23 0x13d0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x101e2c032c79a9576,0x1020010101100,[.raw 2 0x1ff775f 25 0x13e020c0401290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x6f81dbc0753d814c,0x120100101110,[.raw 2 0x37df757 13 0x13d020104192e012b01261907]⟩,⟨2,0x2cb9fa551aba87a30,0x1121101010001,[.raw 2 0x175ddfd 27 0x193d193b192e012b0128141d0a180a110a0d640c4b15013e020104]⟩,⟨2,0x2cc4bc65a6eff9894,0x1101101210011,[.raw 2 0x175ddf5 20 0x3290a210a1f0a1a0a163813141101a50f013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2550.length) := [(0x1a5ce896b76f76169c,1,20),(0x11bdab0906c3dc462,1,38),(0x1a69be1e0216f1158,3,43),(0x12e9ea03c2a3fc4860,6,16),(0x1024267a3353e4fbd2,6,61),(0x698319d5fdfba15ec,13,29),(0x14ffc76fa18b7ab0,13,43),(0x120006f9a901a7f35c,13,53),(0x176173d1158ffd9c08,13,57),(0x1471196ec9fdb04da,14,57),(0x1d8b8c3a07bb39ef4,16,25),(0x8567d39e313dae7c0,16,31),(0x308ab6013df9285d6,16,43),(0x1832789f6cf7b56956,16,48),(0xed8cffe5d6d264488,16,62),(0x1cc90dc64730be943a,17,48),(0x130bd61e78d0f8942,17,53),(0x72e4b1a056fd2515e,17,57),(0x8ad44995c104f3ba2,18,48),(0x5536047ace4d0aa98,20,47),(0x10c9abe9c6e9a98830,20,62),(0xe7105fea771847ae6,23,44),(0xf8399bf7e99cbbae8,23,48),(0x48bf9f4a91642e688,24,24),(0x181e904d29cfff070,24,29),(0x2b08c203e733b89cb4,24,36),(0x624f814408a7b376,24,43),(0x253bdb7bb00523d0bc,24,46),(0x11d22c2d77e3e92c4c,24,62),(0x2affac4218b4ef578,25,29),(0xbb5d6f314d6804884,25,36),(0xea70e9d94847ca32e,25,46),(0x179f09d8ea955346c,25,53),(0x50193a9c058932536,25,57),(0x66ae48d5e4d6ca7f8,25,61),(0x1464f9e18e8bdd4f8c,27,36),(0x4d69f2bfed8d917be,27,47),(0x39fde4a8f631f68924,29,36),(0x19dd7019148430cbe0,29,44),(0x25f11260078949db52,29,47),(0x19d184744fcf73db8a,29,62),(0xad4af2b7f25e72404,30,36),(0x8c397caa95c0868b0,30,47),(0x16ce0978c70652b730,31,46),(0x9f86f3d63b831c50c,31,61),(0x97831111a9e82f808,33,36),(0x84f9f6e1741b3174,33,48),(0x1dc8d611d6eb90638,35,57),(0x2d7f396afbdf0a7fe,36,39),(0x3d974c49c649b3d24,36,43),(0x635efe801a356f8f52,36,62),(0x135852a2b99d10040,38,47),(0x284c0a4a765a71eef,40,44),(0x2054737383b85d063,40,62),(0x481af977270853a1,41,44),(0x2ccd2fae2a652a3f3,41,48),(0x5f27d54f4779d64b,42,48),(0x40724143e3e23f6e,43,43),(0x52c0f06c9784087ce,43,44),(0x7938ad46a24f160ed,43,46),(0x1081555527f41d92,43,62),(0x16b84d40a3c5ef79da,45,53),(0x1b971da80081bf4d3f,45,57),(0x1aa37536b35161b66,47,47),(0xec6e043b6a71cac35,50,62),(0x16070e71eb72828fca,53,53),(0xb57a6db10e561ab54,53,54),(0x8a34712d7cdc66218,54,54),(0x3d472188189402cda,54,57),(0x3459ccd59d57c8f4e,54,60),(0x11c4629ca54f84890,57,60),(0x841238a8ec22c9fb9,60,61),(0xb75feb33e265d9ae3,61,62)]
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
theorem conclusion : AffineWireTree.Solves t2550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2550

namespace W113Vega13.C08.N2552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d46b,0x1101021010011,[.raw 2 0x177ddf5 12 0x13a0138012f022408013202]⟩,⟨2,35632,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,0x35ce1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,35933,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012f02]⟩,⟨2,88266,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,15645,0x1101001012011,[.raw 2 0x177ddf5 6 0x13a02013202]⟩,⟨2,54422,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,49651,0x1001010120100,[.raw 2 0x1f777df 32 0x1380201963a642f01af2d192c062b012803f4243220141f781d03c20303a917]⟩,⟨2,46592,0x1101001021011,[.raw 2 0x177df75 36 0x13a0205d538048d3201af2f01e12d0b2b01290784245a20141e01c81d0a0e0a0d05ee19]⟩,⟨2,58478,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2328b,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2552.length) := [(6737,0,0),(12643,0,1),(12049,0,2),(13117,0,3),(12436,0,4),(12283,0,5),(12038,0,6),(12465,0,7),(12588,0,8),(12253,0,9),(12405,0,10),(12112,0,11),(12307,0,12),(6200,1,1),(12398,1,2),(12388,1,3),(12755,1,4),(12338,1,5),(12461,1,6),(12388,1,7),(12323,1,8),(12484,1,9),(12426,1,10),(12369,1,11),(12452,1,12),(6233,2,2),(12572,2,3),(12405,2,4),(12492,2,5),(12501,2,6),(12486,2,7),(12534,2,8),(12631,2,9),(12586,2,10),(12407,2,11),(12518,2,12),(0x6e5f6,2,53),(6824,3,3),(11891,3,4),(12366,3,5),(12103,3,6),(12744,3,7),(12870,3,8),(11917,3,9),(12356,3,10),(12483,3,11),(12402,3,12),(0x57eff,3,51),(77568,3,53),(0x27e042,3,54),(6190,4,4),(12549,4,5),(12594,4,6),(12391,4,7),(12370,4,8),(12529,4,9),(12419,4,10),(12640,4,11),(12461,4,12),(6237,5,5),(12495,5,6),(12444,5,7),(12459,5,8),(12536,5,9),(12498,5,10),(12453,5,11),(12482,5,12),(6343,6,6),(12433,6,7),(12336,6,8),(12685,6,9),(12507,6,10),(12586,6,11),(12497,6,12),(0x82d10,6,29),(0x14134c,6,34),(0x7a52a,6,53),(0x29fbb,6,58),(6205,7,7),(12526,7,8),(12497,7,9),(12554,7,10),(12335,7,11),(12434,7,12),(6300,8,8),(12298,8,9),(12407,8,10),(12434,8,11),(12454,8,12),(6231,9,9),(12302,9,10),(12755,9,11),(12559,9,12),(0x28e523,9,53),(6175,10,10),(12669,10,11),(12504,10,12),(6092,11,11),(12421,11,12),(6249,12,12),(0x51187,12,43),(0x44f818,12,45),(0x3c1b83,12,48),(0x68c45,12,50),(0x19df5a,12,57),(0x96f8b,13,58),(0x322dd,14,47),(245,14,53),(95994,14,58),(161,16,43),(85484,16,50),(49900,17,53),(0x2c227,17,58),(455,20,43),(0x6d98c,20,46),(0x59e81,20,50),(0x25b64,22,45),(43468,24,44),(0x1e3de,24,50),(0x1e74f,24,52),(72959,24,53),(46074,24,57),(84282,25,29),(0x4ce96,25,58),(0x4eb02,29,31),(51769,29,36),(13743,29,43),(0x369f8,29,45),(0x89137,29,48),(0x3152a,29,56),(0x21222,30,58),(3698,31,42),(0x1eb64,31,51),(0x36a56,31,53),(0x2745d,32,53),(0x5643a,32,58),(99005,33,53),(82193,34,43),(0x80147,34,45),(0x2d41e,34,46),(0xd6f9d,34,50),(0x2d28e3,35,36),(0x427a6,36,39),(0x8775d,36,44),(0x40195,36,48),(0x33704,36,51),(0x9ec75,36,57),(236,38,43),(8904,38,57),(3923,40,43),(23728,42,48),(14365,43,46),(54719,43,47),(4416,43,57),(0x3fd39,44,46),(28370,45,46),(0x2b741,45,51),(0xcff29,46,47),(0xcd090,46,51),(1747,46,57),(0x392a3,48,48),(0x1c7bd4,48,51),(0x9bd54,48,54),(0x3f167,50,50),(0x13d48c,53,56),(0x68c8c,54,56),(0xde5b0,57,57),(0xc2018,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(619,![19,5,32,-3,-18,10,21,-40,-3,2,4,-16,-6]),(1586,![15,6,17,-18,-13,6,0,11,-4,-31,-25,40,5]),(420,![24,-1,-2,40,-17,-3,-12,7,13,-12,-1,-5,-2])]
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
theorem conclusion : AffineWireTree.Solves t2552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2552

namespace W113Vega13.C08.N2554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1d722,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,99225,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x3b2b7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0x4df6f,0x1001010201110,[.raw 2 0x1f77f57 32 0x13b02048d35192e192b022a032901fa200a1f01c81d141c0a1301dc10058a17]⟩,⟨2,83063,0x111021000011,[.raw 2 0x357dff5 13 0x12f02193b012b012632241909]⟩,⟨2,79290,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,8829,0x1000120101110,[.raw 2 0x1fdf757 13 0x13b022404192f012b01261907]⟩,⟨2,47280,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2554.length) := [(7807,0,0),(14712,0,1),(14517,0,2),(14738,0,3),(16341,0,4),(14725,0,5),(15090,0,6),(14087,0,7),(14820,0,8),(14905,0,9),(15149,0,10),(13676,0,11),(14466,0,12),(6939,1,1),(14348,1,2),(15691,1,3),(14943,1,4),(15492,1,5),(15748,1,6),(14825,1,7),(14906,1,8),(14832,1,9),(15655,1,10),(14992,1,11),(15274,1,12),(7456,2,2),(15540,2,3),(14844,2,4),(15490,2,5),(16084,2,6),(14174,2,7),(15025,2,8),(15047,2,9),(15747,2,10),(14018,2,11),(15127,2,12),(7336,3,3),(14378,3,4),(14890,3,5),(14618,3,6),(15325,3,7),(15167,3,8),(15194,3,9),(14409,3,10),(15530,3,11),(15100,3,12),(0x154945,3,32),(0x4931ba,3,36),(73114,3,38),(17185,3,40),(0x270d7b,3,46),(0x11d003,3,58),(7812,4,4),(14415,4,5),(14312,4,6),(15170,4,7),(14442,4,8),(14555,4,9),(14438,4,10),(15613,4,11),(14625,4,12),(7487,5,5),(14813,5,6),(15164,5,7),(15088,5,8),(15057,5,9),(14809,5,10),(15188,5,11),(15036,5,12),(7418,6,6),(14846,6,7),(15049,6,8),(14981,6,9),(14527,6,10),(15130,6,11),(14854,6,12),(0x31f39,6,29),(0x3a4166,6,46),(7729,7,7),(15371,7,8),(15312,7,9),(15188,7,10),(14955,7,11),(15219,7,12),(7434,8,8),(14898,8,9),(15159,8,10),(15525,8,11),(15150,8,12),(7427,9,9),(15119,9,10),(15467,9,11),(15093,9,12),(6933,10,10),(15887,10,11),(15155,10,12),(6811,11,11),(14920,11,12),(0x215634,11,59),(7514,12,12),(63595,13,16),(0x2aa0f,13,29),(0x258d1,13,54),(0x1ad2f6,14,36),(0xa620d,14,45),(69141,14,53),(3155,15,43),(0xb0811,16,36),(60583,16,43),(0x18db1,16,56),(48714,16,57),(0x85add,16,59),(0x1df61,17,53),(19657,18,43),(0xcca08,20,36),(16703,20,43),(0x50db1,22,36),(18228,23,43),(18199,24,43),(0x2decc,24,47),(59193,24,53),(99682,29,31),(0x8f1e8,29,36),(0x4a07b,29,47),(0xba256,29,53),(0x9ebe5,29,56),(0x58bbd,29,59),(0x5997d,31,34),(0x1bcd3,31,53),(0x5bd35,33,36),(0x1a1d7,34,38),(0x6a104,35,46),(6904,36,43),(0x1419d2,36,45),(0x3681c8,36,49),(0x7fa10,36,50),(0x522e66,36,52),(0x2e5ef,36,59),(26832,38,53),(43155,40,59),(2532,43,43),(68618,43,45),(48218,43,46),(11797,43,48),(36837,43,51),(29426,43,53),(0x14110d,44,46),(0x4ab1f,44,50),(0x112090,44,54),(0x6db40,44,58),(0x2cec32,45,46),(0xa3c25,45,50),(0x6d018,45,51),(0x125f40,45,52),(0xdcf3b,45,54),(0x14ca0b,45,58),(0x1c3bbe,46,47),(0x17b55f,46,59),(0x194d2,47,52),(0x96c33,47,58),(0xacd4d,50,57),(0x3b6b1,51,53),(0x18fda,51,57),(0x13a548,52,53),(0x1f821,53,53),(0xe2cfd,53,58),(0x2756d,54,57),(0x22acc1,54,59),(0x31a8a0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(736,![16,1,40,-4,-18,5,30,-39,-7,-7,1,-21,-4]),(332,![23,25,32,-23,-21,-13,-23,14,-5,-5,-35,40,-1]),(92706,![2,-4,-1,1,-1,1,2,1,-2,-2,1,4,1]),(975,![20,-40,-8,14,-14,10,19,5,-18,-18,9,36,11]),(1680,![9,11,11,12,-11,-12,-18,20,-19,-19,40,-11,-22])]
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
theorem conclusion : AffineWireTree.Solves t2554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2554

namespace W113Vega13.C08.N2557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2b7d3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,73989,0x1001010120110,[.raw 2 0x1f777d7 8 0x13702013b020304]⟩,⟨2,21132,0x1001010121110,[.raw 2 0x1f77757 8 0x137020304013b02]⟩,⟨2,60450,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,50892,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,75817,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0x1d9a6,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,63708,0x1101001210011,[.raw 2 0x177ddf5 12 0x13d0136012f020608013202]⟩,⟨2,34591,0x1101001211011,[.raw 2 0x177dd75 14 0x13d0136012f020602030a013a02]⟩,⟨2,34622,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020304013b020104]⟩,⟨2,50166,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x13d020604013102]⟩,⟨2,25183,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13a02013d0136012f020602030a]⟩,⟨2,44257,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202013d0136012f020608]⟩,⟨2,73421,0x120101010001,[.raw 2 0x37dddfd 10 0x13b020134012f012d06]⟩,⟨2,3125,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,77840,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,11422,0x121101010001,[.raw 2 0x375ddfd 10 0x13b0134012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2557.length) := [(5662,0,0),(11360,0,1),(9901,0,2),(10795,0,3),(11042,0,4),(10191,0,5),(10943,0,6),(10796,0,7),(10551,0,8),(11089,0,9),(10880,0,10),(11368,0,11),(10241,0,12),(4371,1,1),(10473,1,2),(10705,1,3),(11150,1,4),(11289,1,5),(10337,1,6),(10936,1,7),(9017,1,8),(10739,1,9),(10906,1,10),(10336,1,11),(11675,1,12),(0x1be9b,1,46),(5629,2,2),(10704,2,3),(10493,2,4),(10704,2,5),(10130,2,6),(11295,2,7),(10909,2,8),(9727,2,9),(11949,2,10),(10241,2,11),(10966,2,12),(5366,3,3),(10793,3,4),(10740,3,5),(10742,3,6),(10713,3,7),(10735,3,8),(10793,3,9),(10739,3,10),(10719,3,11),(10742,3,12),(0x101b08,3,17),(0xafc8a,3,18),(38876,3,19),(36754,3,43),(0xb6cb1,3,46),(0x406a42,3,48),(0x1b6b2,3,52),(0xd5c5d,3,53),(0x1c48af,3,56),(0x25d02e,3,59),(5522,4,4),(10741,4,5),(11065,4,6),(10146,4,7),(11340,4,8),(11354,4,9),(9828,4,10),(11216,4,11),(10109,4,12),(5217,5,5),(10656,5,6),(10707,5,7),(11545,5,8),(10227,5,9),(11437,5,10),(10887,5,11),(10298,5,12),(5054,6,6),(11217,6,7),(10559,6,8),(11127,6,9),(10987,6,10),(10703,6,11),(10218,6,12),(0xee9ce,6,61),(5302,7,7),(10381,7,8),(10373,7,9),(11066,7,10),(10506,7,11),(11361,7,12),(5074,8,8),(10371,8,9),(10438,8,10),(10574,8,11),(11596,8,12),(5062,9,9),(11852,9,10),(11516,9,11),(10686,9,12),(0x645d6,9,53),(4418,10,10),(9978,10,11),(11551,10,12),(5383,11,11),(10429,11,12),(0x3e1c5,11,53),(4963,12,12),(49323,12,43),(0xa94fe,12,45),(0xe527e,12,48),(0x710a3,12,60),(0x92129,12,61),(45128,13,61),(0xb28f6,14,48),(0x203cb,14,53),(1116,16,24),(20988,16,43),(0x3f477,16,45),(0x5b912,17,53),(0x24c33,17,61),(23531,18,43),(22409,24,44),(87810,24,45),(0x5be54,24,50),(0x59ed9,24,61),(64224,29,45),(0x259d8,29,53),(0x3d1fc,29,60),(0x538cc,31,46),(0xf2c15,32,36),(6794,32,53),(0x2edf0,33,53),(0xc3a32,35,46),(0x17f9db,36,45),(1086,36,50),(0x38e56,36,51),(0x27fce8,36,52),(0x28fd05,36,61),(82471,39,46),(53168,43,46),(24908,43,47),(326,43,53),(36731,43,59),(53739,43,61),(0x4ab03,45,46),(0x143c04,45,51),(0x1f62ab,46,47),(0x49fa1,46,61),(0x30d09,48,51),(0x80f7d,48,61),(0x2d9ae,51,60),(0x24e21,52,53),(0x709e7,52,60),(0x104742,53,56),(45297,54,60),(10515,57,57),(0x872e8,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(629,![12,7,28,0,-28,5,28,-40,4,-2,0,-8,5]),(244,![4,-21,-20,0,26,-5,21,-22,-25,-40,32,23,27]),(0x24d6d,![1,2,1,0,0,0,0,0,-1,0,-2,4,1]),(1057,![5,16,8,0,-2,3,-2,2,-10,2,-25,40,11]),(49871,![2,-2,4,0,-2,0,-4,2,-2,-3,1,0,0]),(825,![1,-39,-17,0,14,-1,-32,11,-15,-13,40,-6,-12]),(64072,![0,0,0,0,1,-1,-3,4,2,3,-3,-2,-1]),(1175,![30,-2,-40,0,32,-9,12,-19,-8,16,-14,26,-15]),(331,![10,-40,11,0,1,25,0,-1,-31,16,-33,-12,29]),(1626,![30,23,-5,0,-26,-20,6,27,-40,15,17,-5,8])]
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
theorem conclusion : AffineWireTree.Solves t2557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2557

namespace W113Vega13.C08.N2559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,59478,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,17680,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,20247,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x30f82,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,21786,0x1001010120100,[.raw 2 0x1f777df 10 0x13802013e0224020306]⟩,⟨2,91743,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020304013e022404]⟩,⟨2,93370,0x120101010001,[.raw 2 0x37dddfd 8 0x13b02012d020904]⟩,⟨2,4328,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04013e02]⟩,⟨2,67798,0x20110101100,[.raw 2 0x3fd775f 8 0x13202013e020c04]⟩,⟨2,16474,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202013e01360135020108]⟩,⟨2,40599,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,37166,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,49535,0x110101021001,[.raw 2 0x35ddf7d 8 0x13b020304013702]⟩,⟨2,54602,0x1121001010011,[.raw 2 0x177ddf5 8 0x13e020c04013202]⟩,⟨2,78042,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,17834,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,13675,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013b02]⟩,⟨2,20582,0x1020110100100,[.raw 2 0x1fd77df 10 0x13a020c04013e020304]⟩,⟨2,22471,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x13e0135013006013102]⟩,⟨2,3576,0x1001001211011,[.raw 2 0x1f7dd75 16 0x13e01350130020308013a0136012f06]⟩,⟨2,46763,0x1101001210001,[.raw 2 0x177ddfd 10 0x13e0136013506012702]⟩,⟨2,21673,0x1101001210011,[.raw 2 0x177ddf5 12 0x13e01360135020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2559.length) := [(4869,0,0),(9362,0,1),(9204,0,2),(10147,0,3),(10434,0,4),(9815,0,5),(10681,0,6),(10584,0,7),(9946,0,8),(10456,0,9),(8960,0,10),(10535,0,11),(10532,0,12),(5534,1,1),(9094,1,2),(9845,1,3),(10428,1,4),(9171,1,5),(11231,1,6),(9412,1,7),(11134,1,8),(10046,1,9),(10414,1,10),(9175,1,11),(9496,1,12),(0x2b8ed8,1,46),(0x19c1c,1,52),(5102,2,2),(9891,2,3),(10418,2,4),(9919,2,5),(10799,2,6),(10104,2,7),(10162,2,8),(9524,2,9),(9002,2,10),(10613,2,11),(11046,2,12),(77508,2,53),(4927,3,3),(10153,3,4),(9866,3,5),(9932,3,6),(9893,3,7),(9887,3,8),(9889,3,9),(9913,3,10),(9884,3,11),(9859,3,12),(0xbb894,3,13),(0x4ce28,3,17),(60087,3,38),(22244,3,42),(36936,3,56),(0x9a666,3,59),(4320,4,4),(10425,4,5),(9651,4,6),(9382,4,7),(10210,4,8),(10178,4,9),(10624,4,10),(9293,4,11),(9236,4,12),(5198,5,5),(8376,5,6),(10843,5,7),(9042,5,8),(9520,5,9),(10093,5,10),(10372,5,11),(10073,5,12),(5243,6,6),(9731,6,7),(9109,6,8),(9725,6,9),(10647,6,10),(10606,6,11),(10953,6,12),(4310,7,7),(10704,7,8),(9594,7,9),(10252,7,10),(9349,7,11),(8994,7,12),(4479,8,8),(9997,8,9),(10768,8,10),(10117,8,11),(10226,8,12),(4682,9,9),(10928,9,10),(9703,9,11),(9618,9,12),(4620,10,10),(9345,10,11),(9250,10,12),(4952,11,11),(10159,11,12),(4043,11,43),(0xe5c9d,11,53),(0x78306,11,60),(5273,12,12),(0x3085b,12,43),(0xbf940,12,60),(5483,16,43),(35597,16,61),(20724,18,43),(0x3e49d,18,48),(27168,18,60),(28182,20,45),(88561,22,48),(4071,24,43),(0x1a9b8,29,45),(0x2e62c,29,48),(43076,31,45),(42187,31,54),(9072,34,43),(0x1225d2,34,48),(0x139a12,34,61),(0x51da2b,35,36),(0x2eaf5,35,48),(0xb0f36,36,45),(0xfb271,36,52),(1088,43,43),(17337,43,44),(76003,43,47),(6720,43,53),(0x24a34,44,44),(0x24696,44,54),(0x38c23,44,57),(0x5ac34,44,61),(0xa3b61,45,48),(0x2557dd,45,51),(0x2859c,45,58),(0x4c2fb,46,47),(0x3e341,47,51),(0x8663f,48,52),(0x1415e3,48,54),(2683,48,59),(0x81a2b,51,53),(0x198a3c,52,53),(0x1d55c,53,54),(0x3d7b2,53,55),(0x7cf07,53,56),(0x3e237,53,57),(0x1e9b5,53,60),(0x45afc,53,61),(0xe7ee0,53,62),(0x1b5d6,54,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(151,![29,6,29,0,-36,8,13,-40,9,-3,5,-11,-7]),(81852,![0,0,1,0,-1,1,-3,2,1,2,-1,-2,-4]),(907,![9,-21,-16,0,5,2,-13,0,7,-40,33,-28,-3]),(284,![20,27,21,0,-10,-19,-32,18,-40,-2,24,6,12]),(601,![40,-6,-24,0,15,-17,9,-6,-11,14,-6,1,-15]),(610,![16,-40,13,0,-3,24,-16,5,-17,-8,-25,12,14]),(498,![17,10,36,0,-25,-18,40,-26,0,-3,-11,14,29]),(774,![10,4,-15,0,40,0,-11,-7,-35,13,-20,37,29]),(995,![3,1,1,0,4,-14,-17,-18,1,-31,40,19,2]),(564,![33,40,-14,0,14,-22,1,-7,-9,5,6,-36,-6])]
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
theorem conclusion : AffineWireTree.Solves t2559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2559

namespace W113Vega13.C08.N2560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x28a07850980cc6e7250,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012e02]⟩,⟨2,0x59f7ffa1de9d3245b04,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x58448f6e22c1615e04e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x6eee16ef8393424f986,0x1000120111100,[.raw 2 0x1fdf55f 26 0x1963e7d3d019630062b01260a1f3c193c183c0f03c213012f02]⟩,⟨2,0x13c7f3b2dd33f1b0b60,0x1001210101100,[.raw 2 0x1f7775f 10 0x13e020904013b020104]⟩,⟨2,0x9165c4b42a52566958a,0x111021000011,[.raw 2 0x357dff5 26 0x12f0201963e7d3d019630062b01260a1f3c193c183c0f03c213]⟩,⟨2,0xd750af68521cfc42fa8,0x1000210101100,[.raw 2 0x1ff775f 23 0x13e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xd348d2be03eb7e2bd8e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x56ae733e83f4515fa0c,0x1001010120100,[.raw 2 0x1f777df 10 0x13802013b0203020106]⟩,⟨2,0x280d1b3ba5d34b0b1ee,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020304013b020104]⟩,⟨2,0x81ac0d33959d0db5bae,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013b02]⟩,⟨2,0x462cbcf8f88b462e53e,0x1001010101102,[.raw 2 0x1f7775f 8 0x13302013b020104]⟩,⟨2,0x2aafff3197c6e8310d6,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x846637cc76983d79be,0x110101010002,[.raw 2 0x35dddff 8 0x13b020133020104]⟩,⟨2,0x4ad08ffd56033cccd2e,0x110201010011,[.raw 2 0x35fddf5 10 0x13b020104013e020904]⟩,⟨2,0xc7e246ee845d46cc698,0x120101010001,[.raw 2 0x37dddfd 8 0x13b02012d020904]⟩,⟨2,0x3416ff4859c9b8e0a88,0x1010010201101,[.raw 2 0x1df7f5d 12 0x13b0133012d060139020104]⟩,⟨2,0xb5c2dd166aac7156c8,0x111011200001,[.raw 2 0x3575ffd 19 0x23b013902330132032f01250423040f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2560.length) := [(0x3e2fa3f0096545bb99e,3,38),(0x6969c9c2aa066a9fb94,3,40),(0x5f0e11ca11ed8dc1108,3,41),(0x2d8fd2cacd8bb417f3a,3,43),(0x404a2718d6009bb6850,13,13),(0x35d7806ed72333ceae8,13,35),(0x483f40d4de371f115fe,13,54),(0x49840f7ea31ce109144,14,14),(0x4c4361215f0c7a52088,14,16),(0x66641a91ebff342774,14,19),(0x6550ff3c161a6afc08,14,25),(0x7388721c08bb34b6350,14,31),(0x4e1b657cadffcc0f5bac,14,35),(0x12df9675d07070aa3d4,14,45),(0x1118ada3d8cbcedd08e,14,47),(0xdbc0ac65637c8d8e2f8,14,53),(0x14fe6adf7ce1dabe424,15,48),(0xfe66dab6708ac5602ae,15,62),(0x2a84c086d45feea0bf8,16,43),(0x27fa83391f09c78dbe8,16,45),(0x1cd582130d0794f1e34,17,25),(0x54676706d31410b824c,17,44),(0x36409615bbead9917ba,17,48),(0x267c26e01c6bee117cc,18,33),(0xe6593a115c4a4fbc36,18,43),(0x1ba272d7ca3e3f436336,18,60),(0x1065e283f8562a70134,20,43),(0x65a1aac1b179337ab94,20,45),(0xeba21e7b4fd71282544,20,60),(0x32a31cd0b57efd8c1e42,20,62),(0x1f38669b1b9af51d4ac,22,22),(0x2c523bc2070601f54288,22,45),(0x1f01986602563b1f1a,22,46),(0x14dac1fa8d0053aa532,22,51),(0x44c373612ef40c3e02e,23,45),(0x1c97b60512df45f75520,24,35),(0x180b17c78281d1b307fe,24,57),(0xc70c7b918afeb03348,24,60),(0xf7e1ca8284902dae614,25,54),(0x12cc3668bd150a972976,25,56),(0x11cb801944963322da60,26,45),(0x7c12d7565e125e1ec54,26,53),(0x90cd5e0ba35faa4dde4,26,60),(0x3730a26aaa309f1500ce,26,62),(0x6076e57d7941ce4b208,27,53),(0xbeb5f2bb87c6eb88df8,29,29),(0xbbe200fb9e05188e20,29,43),(0x6773c8d6be93a36c924,29,57),(0x1c2a54c2c5f5dfb872ea,29,58),(0x1b525f6184e5a298e46,30,54),(0x104f1e8f1d87b186a0e8,31,45),(0xe60c7bf7a1d71093662,31,54),(0x26068d6fc0ff1c41ac7a,33,45),(0xe31fd90bb5000a6124a,33,48),(0x84c0713ba47327307a6,33,53),(0x34f4b2cdae1b7d5c972,33,54),(0x1d5a82c51adb46ccfa,34,43),(0xcb23f8e14b7d9ec54,35,38),(0x75564ef3c5968068b42,35,40),(0xa73fd78cd55b282a09,38,44),(0x13241f6a756ca6825a2,38,47),(0xa39624b8ef25b53f318,38,62),(0x1ff11efe58c047eec3,40,43),(0x5b8075d79d3eb948490,42,45),(0x112e85287721e6832d1,42,47),(0x1b7d2edb991f4bbcba,42,62),(0x4f13134cea4ced807a,43,43),(0x13f1f1e098561a4d27a,43,45),(0x549bd14b0195ac2599a,43,46),(0x2401e395d6f0ce4f977,43,62),(0x47d77c674312902f70e,48,48),(0x4678a5a35b808287d41a,54,54),(0x16465a1a92d8c7dda762,57,57),(0x19bc2d76c4263286d8fa,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2560

namespace W113Vega13.C08.N2562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc6ca8d9,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xda17872,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0x15a8ecc,0x1000120111100,[.raw 2 0x1fdf55f 15 0x13d0138013601320224020b012f02]⟩,⟨2,0x98f28d,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0xb19572f,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013902]⟩,⟨2,0x1c966f7,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x3700758,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x1ae6b7d,0x1001010121100,[.raw 2 0x1f7775f 10 0x138020304013b020104]⟩,⟨2,0x21b7e23,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020137020304]⟩,⟨2,0x3715b4e,0x120101010001,[.raw 2 0x37dddfd 10 0x13b020134012f012d06]⟩,⟨2,0x36ec2df,0x1001021011011,[.raw 2 0x1f7dd75 10 0x13d02013a0136012f06]⟩,⟨2,0x4087242,0x1101021011011,[.raw 2 0x177dd75 10 0x13d0136012f06013a02]⟩,⟨2,0x93e7ce,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2562.length) := [(0xced9f,0,0),(0x19d8cd,0,1),(0x19d8ea,0,2),(0x19d346,0,3),(0x19d393,0,4),(0x19d5c9,0,5),(0x19d47c,0,6),(0x19d369,0,7),(0x19d661,0,8),(0x19d565,0,9),(0x19d5b4,0,10),(0x19d3df,0,11),(0x19d475,0,12),(0xced91,1,1),(0x19d3f7,1,2),(0x19d395,1,3),(0x19d81e,1,4),(0x19d3d8,1,5),(0x19d49b,1,6),(0x19d4f2,1,7),(0x19d47c,1,8),(0x19d6ec,1,9),(0x19d66b,1,10),(0x19d488,1,11),(0x19d72c,1,12),(0x937d81f,1,43),(0xb800a207,1,45),(0x35d84568,1,46),(0x1a02ae24,1,58),(0xced31,2,2),(0x19d58c,2,3),(0x19d1f5,2,4),(0x19d75d,2,5),(0x19d5fe,2,6),(0x19d45b,2,7),(0x19d7c8,2,8),(0x19d4ac,2,9),(0x19d58e,2,10),(0x19d563,2,11),(0x19d333,2,12),(0x982a0e01,2,48),(0x7f0b717e,2,53),(0xce936,3,3),(0x19d60f,3,4),(0x19d84d,3,5),(0x19d6de,3,6),(0x19d539,3,7),(0x19d883,3,8),(0x19d52b,3,9),(0x19d5bc,3,10),(0x19d719,3,11),(0x74661763,3,12),(0x17764b44d,3,36),(0xc3ece1e,3,38),(0xa6363877,3,45),(0xd358459f,3,46),(0xa808b8c1,3,56),(0x223c2bbc,3,59),(0x7170bb93,3,60),(0xced43,4,4),(0x19d484,4,5),(0x19d709,4,6),(0x19d6d0,4,7),(0x19d34a,4,8),(0x19d652,4,9),(0x19d681,4,10),(0x19d726,4,11),(0x19d96a,4,12),(0xceb39,5,5),(0x19d61b,5,6),(0x19d6f6,5,7),(0x19d653,5,8),(0x19d5cf,5,9),(0x19d597,5,10),(0x19d676,5,11),(0x19d570,5,12),(0xcec59,6,6),(0x19d4e9,6,7),(0x19d4b7,6,8),(0x19d4e1,6,9),(0x19d6e8,6,10),(0x19d69d,6,11),(0x19d769,6,12),(0xcec8d,7,7),(0x19d739,7,8),(0x19d535,7,9),(0x19d437,7,10),(0x19d988,7,11),(0x19d69a,7,12),(0xcebab,8,8),(0x19d744,8,9),(0x19d5ef,8,10),(0x19d4ba,8,11),(0x19d405,8,12),(0xcec53,9,9),(0x19d737,9,10),(0x19d2b8,9,11),(0x19d413,9,12),(0xcebb7,10,10),(0x19d3db,10,11),(0x19d57b,10,12),(0xcee2e,11,11),(0x19d9a2,11,12),(0xcecb8,12,12),(0x2e2e492,12,43),(0xc320f006,12,48),(0x3dd27f70,12,53),(0x1ab9c6ba,14,45),(0x208e703,16,43),(0x10a3dc80,16,45),(0x2ec0713,16,58),(0xec09180,20,58),(0x3ebb630,21,53),(0xc5a050e,23,48),(0x1bc73f29,24,48),(0x6f49c9d,24,53),(0x43ca1d,24,60),(0x176a84f7,29,36),(0x1ea3da5e,29,45),(0x18e707a9,30,60),(0x9160605,31,46),(0xe95d79,31,48),(0x3fd8186,31,58),(0x17d0e8bc,32,48),(0x138e571f,32,53),(0x13449b57,32,60),(0xa8afc27,33,48),(0x501551a1,35,54),(0x211abba4,35,61),(0x7aefeb50,36,44),(0x7e537da3,36,47),(0x97c192b1,36,48),(0x4038f874,36,51),(0x1309381f,39,58),(0xa8d0758,43,46),(0x12a207c,43,48),(0x4097252,43,53),(0x2e7fc26,43,57),(0xa13e682,43,60),(0x26ef946,43,61),(0x23fb6e99,44,57),(0x3878ca,44,60),(0x50287ecf,45,46),(0x67bc4b90,45,48),(0x3cccce1c,45,51),(0x4c6816f6,45,53),(0x49611914,45,60),(0x64fa7b25,46,47),(0x37852cb,46,53),(0x34c7782f,48,51),(0x299d95,48,61),(0x36d2962,50,53),(0x4f15195,50,60),(0x1a4f8ebc,51,60),(0xecb02c0,52,53),(0x561db012,53,56),(0x2d0dafb,53,58),(0x18e09b2,54,54),(0x611052c,54,60),(0x3ab43985,56,60),(0x28ca917,57,57),(0x6bce013b,57,61),(0x1ada6f5d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5f1d2,![1,14,-13,-4,-4,-1,-40,34,17,15,-16,5,-9]),(0x8ec71,![32,-4,36,-1,-40,6,-12,-21,21,12,6,-39,-38]),(0x793ab,![40,19,21,-14,-11,-4,-6,0,-12,-31,-17,29,16]),(0x445a3,![18,40,-19,-16,20,-19,-4,-18,-14,16,13,-26,6]),(0x2126d0,![9,3,6,40,-6,-13,-2,12,-16,8,2,-5,10])]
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
theorem conclusion : AffineWireTree.Solves t2562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2562

namespace W113Vega13.C08.N2563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1db57bffbb3ed506,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012f02]⟩,⟨2,0x1b1eba5a1d9f1aec,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x323d481649e21f82,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,0xbc3d76a6afcad8e,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012f020304]⟩,⟨2,0x2676d1fda20c52e,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012e02]⟩,⟨2,0xac072fef18c36d8,0x1001010120100,[.raw 2 0x1f777df 10 0x13802013b0203020106]⟩,⟨2,0x17671f5da58748b4,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e02323d463c2d37052d192c01260a211a200a1a08160810018c17]⟩,⟨2,0x244b6d6a800c111a,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0201040138020304]⟩,⟨2,0x3488cfab1cfd4c8,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040138020304]⟩,⟨2,0x19428fa232e6e17a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x245252b9e4920c3c,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13c0137013506013d02060203020108]⟩,⟨2,0x9e14be008c86f44,0x101101210000,[.raw 2 0x375ddff 23 0x1390202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0xa26a01cd2c29562,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x2f40585533a88c0,0x1001011210011,[.raw 2 0x1f75df5 25 0x1290521051e0a1a2019051705150511050d6913013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2563.length) := [(0x575a4cbebd7c65f8,1,24),(0x1c0a15fedfea1f2c,1,43),(0x79ed14d159c3edc,3,31),(0x114f3765621895ba,3,38),(0x1359c14ed0ed53ee,3,40),(0xf8af22e43e096198,12,35),(0x145a7d0485c0025e,13,60),(0x800f060efb91dfc6,14,53),(0x6d63417d36eff0c,16,43),(0x622f8c05c649ba9e,16,45),(0x210d726507ede88,17,48),(0x2b75143027cfe5ac,17,53),(0x2592d25bc9a1dc4,18,45),(0xb7ba30b82e36bfee,19,45),(0xd20a217b972722,19,48),(0x6c1a96ef1ea9ee8,20,31),(0x2ff992cc821f42fc,20,48),(0x47ed819be29d5d3e,21,48),(0x53246cd2305c12,21,53),(0x1f7cace353730ce2,23,48),(0x168f20f47bed6268,24,24),(0xda83624703d7378,24,31),(0xbfe3b312c18ed7a,24,39),(0x24a693226f09b420,24,48),(0xafd9f880591d2b56,24,53),(0x187d067353f00318,24,61),(0x15f1a791671d8ac4,25,60),(0xe1e7d6606fa5c6a,26,48),(0x4959ec88ca29f58a,26,53),(0x527de08d4de5082c,29,36),(0x562ffd404db9c222,29,46),(0xf4c2e43f3c1302,29,53),(0x9811c08e7e5af92,29,60),(0x43f72c2c90402fc6,30,46),(0x29ce92291c6b8abc,30,60),(0xef6a92de040d9e2,31,50),(0x78b0413698ac4cbe,31,61),(0x2ccd31f6a6dd80d8,32,44),(0x2c281f0f171cdfc4,32,46),(0x82fce645146f24b6,32,48),(0x19fa559a67735c4c,32,60),(0x1aa59bd2959b256c,32,61),(0x1c21b528367882ae,33,53),(0x89b71ce0b00250,33,60),(0x157040645d13b8bf6,35,46),(0x660347bec11d5426,36,39),(0x23791e8c56d0c5d5a,36,44),(0x1eba10cefbd9ae5a,36,50),(0x1054337fc8d96b7f,38,48),(0xd80bcc3c449102e,38,53),(0xa394f5915857a44,38,60),(0x739d9cdbebaaa6b,38,61),(0x5ef2374965f2f4c,42,48),(0x21f614f49d9d550,43,44),(0x1d99edce29d7ae91,43,46),(0x1fd5e7b1d55ccb1b,43,48),(0x25110d7a4874738f,43,53),(0x914738ffb9588c,43,54),(0x4e6e4562eff0bda,43,57),(0x2ba0ebe1b9b5a500,43,60),(0xd5bb69e11666e51,43,61),(0x2e05ec395f8af436,44,45),(0xa18ab04a2b6fc43d,44,59),(0xb24e36ab738ec096,45,46),(0x45f94d3e95773151,45,61),(0x7ea72eb8f33bea24,46,46),(0x48de2d10793ada8a,46,59),(0xf6a1e71ffecfc6c,46,60),(0xf3cc0b7d6358d90d,46,61),(0xab6730284ad78015,48,48),(0x9e649ea58689acb5,50,50),(0x1ba2099ecd94af92,51,51),(0x3d5b12971a7aa786,53,55),(0x46e1cca53e1af4db,53,56),(0xfd925c229b502e31,54,54),(0x12fa8ca87ed2d69ff,55,60),(0x18679d409fd19f622,57,57),(0xc42c77a184ef7e6c,58,61)]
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
theorem conclusion : AffineWireTree.Solves t2563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2563

namespace W113Vega13.C08.N2564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x76a85,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,9193,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0x4683d,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,38083,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,95098,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,29419,0x110101021001,[.raw 2 0x35ddf7d 11 0x1938012b01261907013702]⟩,⟨2,53357,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2564.length) := [(7745,0,0),(17845,0,1),(17702,0,2),(16881,0,3),(16001,0,4),(15594,0,5),(16075,0,6),(16784,0,7),(16928,0,8),(17013,0,9),(17129,0,10),(15384,0,11),(15187,0,12),(7517,1,1),(17062,1,2),(17727,1,3),(15184,1,4),(16773,1,5),(14387,1,6),(18310,1,7),(18537,1,8),(16274,1,9),(14254,1,10),(17549,1,11),(14921,1,12),(7438,2,2),(16037,2,3),(19079,2,4),(16171,2,5),(14897,2,6),(17208,2,7),(17039,2,8),(16565,2,9),(16290,2,10),(15103,2,11),(14992,2,12),(0x2051e8,2,53),(7643,3,3),(17964,3,4),(15874,3,5),(17280,3,6),(15883,3,7),(15762,3,8),(17140,3,9),(17277,3,10),(15598,3,11),(17023,3,12),(0x1deadf,3,46),(0x59cec,3,53),(0xf3cee,3,56),(7536,4,4),(17411,4,5),(16080,4,6),(15413,4,7),(16707,4,8),(15082,4,9),(14572,4,10),(17555,4,11),(17458,4,12),(8440,5,5),(17970,5,6),(15201,5,7),(15827,5,8),(16582,5,9),(17531,5,10),(16320,5,11),(18040,5,12),(8577,6,6),(16501,6,7),(15936,6,8),(15402,6,9),(17193,6,10),(18002,6,11),(17195,6,12),(0x1d6dbe,6,34),(0xa3100,6,52),(93399,6,53),(0x2817b5,6,56),(8887,7,7),(17225,7,8),(18227,7,9),(16738,7,10),(16039,7,11),(15660,7,12),(8500,8,8),(17634,8,9),(15843,8,10),(15706,8,11),(16382,8,12),(8425,9,9),(15642,9,10),(17211,9,11),(15526,9,12),(8027,10,10),(18831,10,11),(17497,10,12),(7865,11,11),(16984,11,12),(0x1b9ce1,11,56),(8700,12,12),(0x50a2fe,12,35),(0x6fcdf,12,44),(0x2ca335,12,48),(15385,13,43),(352,13,45),(0x32690,13,56),(0x5e274,14,45),(0x24041,14,50),(0x2faf4,14,56),(0x5ebae,15,45),(25878,16,43),(0x428e8,16,45),(15850,18,43),(0x187db,19,45),(3767,20,43),(0x1962d,20,45),(49743,23,45),(21151,24,43),(0x1c05e,24,44),(0x1e7c8,24,45),(8672,25,43),(0x3e9dd,25,45),(81706,25,46),(0x1d34a,26,45),(0x42609,29,30),(0x3a8d4,29,31),(70697,29,48),(0x60229,30,34),(0x6001e,30,52),(0xa2314,31,34),(0x8753a,31,45),(20855,31,46),(0x6ef02,31,50),(0x6ba66,31,56),(0x64fc0,32,34),(0x316bb,32,48),(0x4a303,32,53),(0x6703f,32,56),(0x3810b,33,56),(79363,34,43),(0x2b9903,35,36),(0x1630bc,35,54),(0x6f40b,36,50),(459,40,43),(1494,41,43),(488,43,43),(50029,43,46),(7635,43,48),(62165,43,56),(41943,44,44),(0x3f7bc,44,46),(0xd0f38,44,48),(0xc65ab,44,52),(0xe810e,45,48),(75195,46,55),(0x5577b,47,47),(0xf0011,48,50),(0x1cba8e,48,52),(0x1be1c6,48,53),(0x12d3ca,48,54),(0x48757,50,51),(0xb70ed,50,53),(66769,51,53),(0x16cf5b,52,53),(0x869f2,54,56),(0x1724b6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45492,![2,-1,4,-1,-2,0,1,-2,-1,0,0,-1,0]),(836,![16,38,19,-2,-14,-26,-37,40,32,28,-22,-19,-40]),(58,![20,-40,1,25,-26,21,-24,17,7,-24,-36,33,-3]),(0x2ef4e,![1,0,4,0,-3,-1,2,-2,-1,0,-2,2,3]),(28,![10,-5,40,-4,-29,-6,20,-17,-7,3,-19,19,27]),(16559,![0,2,2,-4,-3,0,1,2,4,0,-1,-4,-3]),(7958,![2,4,-1,-3,2,-1,0,0,-4,1,0,-1,2]),(1095,![25,40,-9,-27,20,-12,4,-2,-37,6,-3,-13,18]),(700,![13,-6,-19,-2,-40,-17,21,26,-23,12,37,18,-18])]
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
theorem conclusion : AffineWireTree.Solves t2564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2564

namespace W113Vega13.C08.N2565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x441d7,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x52f10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602012f02]⟩,⟨2,33432,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013602]⟩,⟨2,0x1dd4a,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,60484,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013602]⟩,⟨2,50988,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,86355,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,24139,0x110101001012,[.raw 2 0x35ddf77 25 0x1370130012f060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,3687,0x121101010001,[.raw 2 0x375ddfd 21 0x1937193519341931022b0226281d0a0e6411012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2565.length) := [(5298,0,0),(11864,0,1),(12214,0,2),(12484,0,3),(10469,0,4),(12223,0,5),(12204,0,6),(11982,0,7),(11822,0,8),(12245,0,9),(11994,0,10),(12289,0,11),(12641,0,12),(6017,1,1),(11727,1,2),(11391,1,3),(12133,1,4),(11744,1,5),(11686,1,6),(11961,1,7),(12209,1,8),(11706,1,9),(11832,1,10),(11567,1,11),(11160,1,12),(0x650e9,1,36),(29574,1,43),(0xf87e5,1,55),(5916,2,2),(11669,2,3),(12100,2,4),(11682,2,5),(11761,2,6),(11659,2,7),(11738,2,8),(11741,2,9),(11704,2,10),(11617,2,11),(11541,2,12),(58091,2,14),(24415,2,42),(28913,2,45),(0x40a5cd,2,48),(0x33aa7e,2,53),(0x16191c,2,55),(6017,3,3),(12195,3,4),(11657,3,5),(11733,3,6),(11431,3,7),(11191,3,8),(11653,3,9),(11586,3,10),(11827,3,11),(12149,3,12),(0x98d1e,3,16),(5294,4,4),(12170,4,5),(12116,4,6),(12235,4,7),(12100,4,8),(12176,4,9),(12181,4,10),(12240,4,11),(12310,4,12),(5820,5,5),(11702,5,6),(11689,5,7),(11717,5,8),(11679,5,9),(11732,5,10),(11699,5,11),(11616,5,12),(5865,6,6),(11665,6,7),(11697,6,8),(11734,6,9),(11676,6,10),(11681,6,11),(11719,6,12),(0xeef62,6,34),(0x207e78,6,55),(5954,7,7),(12098,7,8),(11645,7,9),(11798,7,10),(11615,7,11),(11278,7,12),(6147,8,8),(11751,8,9),(11957,8,10),(11534,8,11),(11061,8,12),(5860,9,9),(11703,9,10),(11682,9,11),(11610,9,12),(5866,10,10),(11643,10,11),(11485,10,12),(5867,11,11),(11906,11,12),(6164,12,12),(8255,13,43),(0x721fa,13,44),(0xdb75e,13,45),(40936,14,14),(34648,14,35),(0x3027a,14,55),(0x1d5b1,15,45),(70642,16,43),(26914,16,50),(0xa7376,17,48),(30022,17,53),(42004,17,55),(73688,20,30),(0x25322,20,31),(0x5a5b4,21,45),(0x68ea2,23,48),(57371,24,43),(0xcb3ed,24,44),(0x1f2b5,24,45),(0x7e9c3,24,50),(0x9a56e,24,55),(69853,25,29),(55331,25,43),(0x6a1ce,25,44),(0x7ba00,25,45),(0x2a6e5,25,46),(0x2e565,29,30),(59332,29,43),(0x704b1,29,44),(0x502ef,29,45),(24863,29,47),(0x205b0,30,34),(0x8e7d3,30,55),(0xa038f,31,34),(0x619aa,32,34),(79247,32,35),(0x499c2,32,48),(96715,32,53),(0xc3d4b,32,55),(25184,33,45),(74243,33,55),(22917,34,43),(0x41f95,34,50),(0x2f78c4,35,36),(27880,35,38),(0xee481,35,53),(0x336eda,35,54),(0x892b2,36,47),(0xa9bc7,39,45),(11775,41,44),(22836,41,45),(2365,43,43),(19612,43,45),(86692,43,46),(48619,43,47),(0x25d32,43,55),(0xcd1c0,44,46),(0xca523,45,46),(0x11454b,45,48),(0x83bea,48,48),(0xd6936,48,50),(0xad164,48,51),(0xb5fdb,48,52),(0x1d8ee4,48,54),(0x82f72,48,55),(0xba9e6,50,51),(0x6346e,50,54),(0x120634,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(893,![10,-3,40,-1,-25,0,15,-17,0,17,-8,-14,-9]),(1992,![23,-29,-4,28,3,-2,2,-23,-38,-2,-13,11,40])]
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
theorem conclusion : AffineWireTree.Solves t2565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2565

namespace W113Vega13.C08.N2568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1acb5,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,22001,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,28369,0x1100120111100,[.raw 2 0x17df55f 15 0x1937012b01263224320b190b013602]⟩,⟨2,0x44b6e,0x1001010200110,[.raw 2 0x1f77fd7 21 0x138020f36052e012b0820021e021c081208101911]⟩,⟨2,8470,0x1001010201110,[.raw 2 0x1f77f57 32 0x13702048d35192e192b022a032901fa200a1f01c81d141c0a1301dc10058a17]⟩,⟨2,0x1bd5f,0x11021000011,[.raw 2 0x3d7dff5 15 0x136021937012b01263224320b190b]⟩,⟨2,0x25a1b,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,97548,0x111021000011,[.raw 2 0x357dff5 13 0x12f021937012b012632241909]⟩,⟨2,0x1d2f5,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,17560,0x1100120110100,[.raw 2 0x17df5df 17 0x1938012b01263224320b190b0136020304]⟩,⟨2,47155,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2568.length) := [(18130,0,0),(36843,0,1),(36939,0,2),(36974,0,3),(36381,0,4),(36850,0,5),(37059,0,6),(36922,0,7),(36900,0,8),(36888,0,9),(36934,0,10),(36914,0,11),(36931,0,12),(18351,1,1),(36895,1,2),(36812,1,3),(36706,1,4),(36888,1,5),(36714,1,6),(36899,1,7),(36734,1,8),(36781,1,9),(36769,1,10),(36792,1,11),(36734,1,12),(18417,2,2),(36774,2,3),(36882,2,4),(36791,2,5),(36828,2,6),(36657,2,7),(36797,2,8),(36762,2,9),(36748,2,10),(36731,2,11),(36838,2,12),(18382,3,3),(36949,3,4),(36792,3,5),(36740,3,6),(36746,3,7),(36785,3,8),(36777,3,9),(36759,3,10),(0x22de1d,3,11),(0x644ea,3,12),(0x5e7f9,3,14),(0x7b65b,3,17),(0x2f55c,3,24),(0xcff43,3,52),(18172,4,4),(36901,4,5),(36968,4,6),(37019,4,7),(36944,4,8),(36852,4,9),(36933,4,10),(37161,4,11),(36771,4,12),(18401,5,5),(36791,5,6),(36736,5,7),(36831,5,8),(36826,5,9),(36785,5,10),(36718,5,11),(36867,5,12),(18396,6,6),(36675,6,7),(36729,6,8),(36751,6,9),(36769,6,10),(36697,6,11),(0x7b2fa6,6,12),(0xdd04a,6,29),(18391,7,7),(36787,7,8),(36829,7,9),(36758,7,10),(36711,7,11),(36841,7,12),(18417,8,8),(36778,8,9),(36771,8,10),(36865,8,11),(36753,8,12),(18410,9,9),(36804,9,10),(36807,9,11),(36787,9,12),(18390,10,10),(36729,10,11),(36777,10,12),(18363,11,11),(0x123b2a,11,12),(52567,11,16),(0xb0d82,11,55),(18354,12,12),(0x1bb03,12,31),(0x2eed43,12,35),(0xd6d66,12,45),(0x250ecf,12,47),(0x3c6368,12,55),(88923,13,16),(99705,13,29),(0x47786,13,34),(0x195179,14,36),(0x81d89,14,45),(35804,16,31),(0x149d4d,16,36),(66763,16,43),(0xa456e,16,55),(13769,18,38),(11043,18,43),(810,19,43),(0x4820f,20,36),(31863,20,43),(8771,21,43),(85660,22,36),(8424,22,43),(11111,23,43),(15148,24,43),(60697,24,48),(0x29de6,24,55),(0x17cba9,29,36),(11283,29,38),(0x35eaa,29,45),(0x88a06,29,53),(0x4f161,29,54),(0xd5cb5,29,55),(0x8782e,29,56),(0x67900,31,34),(19931,32,53),(0x226f7,32,54),(0x4e17c,33,36),(2363,33,43),(81146,34,38),(0x250011,36,49),(0x1268ed,36,50),(0x68b7e,36,51),(0x679231,36,52),(0x162339,36,55),(8530,36,56),(4118,43,43),(46839,43,46),(15976,43,48),(9932,43,51),(0xcbaf4,44,50),(0x6f120,44,51),(0x1debe,44,52),(0x1a6baf,45,46),(0x2fb42f,45,50),(0x592e4,45,51),(0x828fe,45,52),(0x20597,46,53),(0xc7d67,50,53),(0x69c4a,51,53),(0x9f8e2,52,53),(0x91283,52,55),(0x4ea0d,53,53),(0x4d099,53,54),(0xa9fd7,54,54),(0x19396d,55,55),(0x19815a,55,56),(0x29177,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(810,![15,0,38,0,-17,6,35,-40,-12,-11,-2,-19,0]),(361,![24,-40,16,0,-33,19,-13,23,-11,-13,-2,28,-38])]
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
theorem conclusion : AffineWireTree.Solves t2568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2568

namespace W113Vega13.C08.N2569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb501e58,0x11021000011,[.raw 2 0x3d7dff5 15 0x136021937012b01263224320b190b]⟩,⟨2,0x7ea46e0,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0xd5bf5b2,0x1100120111100,[.raw 2 0x17df55f 15 0x1937012b01263224320b190b013602]⟩,⟨2,0x102cb9e,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x278e2f9,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xe7b2b76,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013802]⟩,⟨2,0x3d568a3,0x1001010201110,[.raw 2 0x1f77f57 34 0x13702323804bf35192d1c2b042a0429028e200a1e01dc1d141c0a1301e61005ee19]⟩,⟨2,0x350ae91,0x1001010100112,[.raw 2 0x1f777d7 11 0x1937012b012a1907013802]⟩,⟨2,0xea4763,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xfd3671,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2569.length) := [(0xc2f18,0,0),(0x185583,0,1),(0x1858fa,0,2),(0x185f55,0,3),(0x18638a,0,4),(0x185b84,0,5),(0x185a4a,0,6),(0x1858c1,0,7),(0x185af8,0,8),(0x185ab7,0,9),(0x185a0f,0,10),(0x185d09,0,11),(0x185da4,0,12),(0xc2d75,1,1),(0x1858a4,1,2),(0x185ad5,1,3),(0x185d01,1,4),(0x185dde,1,5),(0x185edd,1,6),(0x1858c2,1,7),(0x186214,1,8),(0x18625e,1,9),(0x18580e,1,10),(0x185612,1,11),(0x1857bd,1,12),(0xc2ddb,2,2),(0x185e4f,2,3),(0x185bb2,2,4),(0x185db6,2,5),(0x185c30,2,6),(0x185bc6,2,7),(0x185cc2,2,8),(0x185e11,2,9),(0x1859f2,2,10),(0x185e28,2,11),(0x185b3e,2,12),(0xc2e21,3,3),(0x18571f,3,4),(0x185c60,3,5),(0x185c35,3,6),(0x185e93,3,7),(0x1856cd,3,8),(0x1858e9,3,9),(0x185e3b,3,10),(0x18608c,3,11),(0x185e34,3,12),(0x6f054ff,3,14),(0x41f1c0e,3,43),(0xc2da3,4,4),(0x185af1,4,5),(0x185b7e,4,6),(0x185b83,4,7),(0x185934,4,8),(0x1858e4,4,9),(0x185b97,4,10),(0x185722,4,11),(0x1856ac,4,12),(0xc2d3e,5,5),(0x185b87,5,6),(0x185c2e,5,7),(0x185add,5,8),(0x1859d4,5,9),(0x185d66,5,10),(0x185d15,5,11),(0x185da6,5,12),(0xc2aaf,6,6),(0x185f93,6,7),(0x185d52,6,8),(0x185bc1,6,9),(0x185b0b,6,10),(0x1860a5,6,11),(0x13b9dc3f3,6,12),(0x33c0e06d,6,34),(0xc2d1d,7,7),(0x185ae6,7,8),(0x185c1a,7,9),(0x185d84,7,10),(0x185c1e,7,11),(0x1863e7,7,12),(0xc2e3e,8,8),(0x185cae,8,9),(0x185d5e,8,10),(0x185500,8,11),(0x1857a0,8,12),(0xc2cf3,9,9),(0x185ebc,9,10),(0x185645,9,11),(0x18590d,9,12),(0xc2bfc,10,10),(0x186394,10,11),(0x18604e,10,12),(0xc2b46,11,11),(0x185fce,11,12),(0x1210de52b,11,36),(0x6ffeca,11,43),(0xd0687965,11,52),(0x938d5764,11,55),(0xc2b85,12,12),(0xcad07f6,12,25),(0x2ed66a9b,12,32),(0x690fd977,12,35),(0xafd2745,12,43),(0x640e1ace,12,47),(0x188ecf34,12,54),(0xd620e154,12,55),(0x94f4877,13,16),(0x5cb8c72,13,34),(0x106bbcc,13,43),(0xa030a63,14,16),(0x28d62cf,14,18),(0x501e582,14,35),(0x1c61f73b,14,36),(0x5917339,14,48),(0x106af197,14,55),(0x4c9da82c,16,36),(0x1bf2a4b,16,38),(0x3001162,16,43),(0x49ef365e,16,55),(0x16dec47,18,38),(0x15d3944,18,43),(0x19e7247e,22,36),(0x17ee7f8,24,43),(0x10511c96,24,55),(0x61f58b,26,43),(0x3f3307,29,38),(0xa9b69d,29,43),(0x12e02c14,29,53),(0x4c300998,29,55),(0x36b48928,33,36),(0x1c5e42c,33,53),(0x12408f2de,34,36),(0x8129d0f,34,38),(0x5199060,34,43),(0x133fe9fc,34,55),(0x4262028d,35,50),(0x8452254f,35,51),(0x5981abe6,35,52),(0x3ac732a3,36,45),(0x84d87468,36,49),(0x38ffb0bc,36,51),(0x22aa3f235,36,52),(0x81e240a8,36,56),(0x9c7fbf,38,48),(0x150090f,38,56),(62054,43,43),(0x6182a0,43,48),(0xfafae7,43,52),(0xd8809b3,44,52),(0x8daaf55,45,53),(0x75c74dd9,45,54),(0xce77819,48,53),(0x24a0b6df,48,54),(0x2aed621,50,53),(0x12200a9c,51,55),(0x63ae25f4,52,53),(0xc8983a0e,52,55),(0x9d629aba,53,54),(0x6f939a4b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa3f69,![1,-35,-1,40,-1,1,6,4,-17,-17,20,-13,5]),(40358,![2,-12,-2,-4,-16,15,4,8,6,7,-8,-16,-40]),(63112,![14,20,4,-2,-6,-14,-40,34,-15,-25,27,15,-23]),(0x43371,![18,-40,26,39,-13,14,16,-7,-20,-23,-8,19,2]),(0x138de8d,![4,1,2,-1,-4,0,3,0,-2,-2,0,0,1]),(0xa3379,![40,12,24,-13,-38,-5,27,-1,-19,-21,-2,-4,8]),(0xbe412,![4,-40,1,24,-12,17,-4,14,-6,-15,7,-7,-19]),(0x95cd1,![10,19,12,5,-4,-6,-37,19,6,-19,-2,40,-17]),(0x78ffd,![4,6,-12,-26,-14,12,0,8,-5,27,-5,-3,-40]),(0x393bd,![17,-40,-2,40,-6,-2,-16,29,-34,-35,34,31,35]),(0x3cd9e57,![1,1,1,-1,-1,0,2,-1,-2,-2,3,-4,0]),(0x12d269,![6,13,11,-11,-13,-5,16,-6,-19,-19,34,-40,0]),(0xa1d2c,![32,2,3,-20,-40,6,-7,33,-5,-5,-10,12,-38])]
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
theorem conclusion : AffineWireTree.Solves t2569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2569

namespace W113Vega13.C08.N2573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x489be,0x1001010121110,[.raw 2 0x1f77757 15 0x193a19361930012b0126190b013702]⟩,⟨2,7230,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x1910b,0x1100120111100,[.raw 2 0x17df55f 13 0x193a012b012632241909013602]⟩,⟨2,0x377b6,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,27762,0x11021000011,[.raw 2 0x3d7dff5 13 0x13602193a012b012632241909]⟩,⟨2,90767,0x1021010101110,[.raw 2 0x1f77757 25 0x53a05390a360a340f2d0220021d02160214020e1915013702]⟩,⟨2,67563,0x120101010001,[.raw 2 0x37dddfd 25 0x13702053a05390a360a340f2d0220021d02160214020e1915]⟩,⟨2,28499,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x24d44,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2573.length) := [(1323,0,0),(2922,0,1),(2921,0,2),(2713,0,3),(2625,0,4),(2382,0,5),(2529,0,6),(2155,0,7),(2759,0,8),(1821,0,9),(2436,0,10),(2974,0,11),(2487,0,12),(1359,1,1),(2713,1,2),(2148,1,3),(1756,1,4),(1993,1,5),(2563,1,6),(2953,1,7),(2440,1,8),(2163,1,9),(3276,1,10),(2568,1,11),(2101,1,12),(1404,2,2),(2342,2,3),(2008,2,4),(2270,2,5),(2904,2,6),(2536,2,7),(2204,2,8),(2341,2,9),(2617,2,10),(2901,2,11),(2467,2,12),(0x104d2c,2,58),(1244,3,3),(2467,3,4),(2604,3,5),(2865,3,6),(2408,3,7),(2100,3,8),(2814,3,9),(2251,3,10),(2583,3,11),(2639,3,12),(0xda7bb,3,14),(81905,3,17),(88721,3,24),(0x9c1f9,3,32),(0x1175f5,3,36),(15767,3,43),(0x134042,3,53),(1249,4,4),(2823,4,5),(2619,4,6),(2604,4,7),(2250,4,8),(3028,4,9),(2364,4,10),(2163,4,11),(2452,4,12),(1262,5,5),(2934,5,6),(2012,5,7),(2731,5,8),(2610,5,9),(2259,5,10),(2682,5,11),(2510,5,12),(1765,6,6),(1544,6,7),(2213,6,8),(2466,6,9),(1697,6,10),(3263,6,11),(2937,6,12),(1485,7,7),(3132,7,8),(1961,7,9),(3211,7,10),(2113,7,11),(2144,7,12),(886,8,8),(3244,8,9),(2246,8,10),(2099,8,11),(2603,8,12),(1151,9,9),(2677,9,10),(1923,9,11),(2266,9,12),(1296,10,10),(2334,10,11),(2746,10,12),(1719,11,11),(2424,11,12),(1169,12,12),(0x1dfb21,12,32),(0x2fe91b,12,36),(74094,12,43),(0x1431a3,12,54),(0x27c7da,12,56),(39821,14,18),(0x3058f,14,34),(4541,14,43),(0x389b8,14,46),(0x1106a5,14,48),(0xaa80d,14,53),(0xdafcf,14,54),(0xf9d8e,14,58),(1238,16,45),(19203,16,54),(36513,17,43),(5811,17,58),(1071,18,43),(0x1f7ca,18,56),(0x40a7f,18,57),(0x2a5fc,20,36),(0x3258b,24,29),(5097,24,43),(0x7a076,24,48),(0x43cb0,24,54),(0x1b299a,24,58),(0xaf185,29,53),(19804,29,56),(79216,29,57),(0x2ab22,30,58),(16425,31,43),(3373,32,48),(0x2e79c,32,51),(0x2de84,32,53),(79551,32,58),(72516,34,36),(0x123edb,34,56),(0x3d815,36,46),(0x39b53a,36,51),(0x3718ce,36,52),(0x5f41d,36,57),(0x2fecc5,36,58),(20635,38,48),(10431,42,58),(61281,43,51),(17381,43,53),(46646,43,55),(23918,43,56),(43388,43,57),(0x3a7ba,45,48),(0x2724eb,45,51),(0x1e9e2,45,53),(0xc04b7,45,54),(0x68eb8,48,50),(0x6ec7b,48,54),(0x6b490,48,56),(77847,48,58),(0x10954f,50,53),(0x9557a,51,57),(0x315bda,52,53),(0x1c9145,53,54),(0x6c848,53,57),(0x4725f,53,58),(0x476d6,56,58),(0x65fa0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(173,![22,1,24,14,-11,3,40,-27,-22,-17,-5,13,13]),(431,![4,-7,7,6,-15,22,-5,4,-15,-11,14,-40,-14]),(619,![30,40,23,-18,-25,-32,-23,31,-3,-38,30,23,-16]),(65997,![0,1,2,0,0,1,3,-3,1,2,-4,1,-1]),(1617,![2,-24,-13,10,3,1,14,-1,-5,-10,0,40,6]),(2079,![2,40,-5,-17,9,-29,10,-4,-19,14,8,22,17]),(2436,![10,0,10,1,0,7,32,-25,-2,-4,-25,40,1]),(1433,![16,-40,-13,-8,-23,-14,26,6,6,-5,33,5,-21]),(3091,![19,-4,-9,-15,-18,8,3,25,-40,37,-16,1,13])]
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
theorem conclusion : AffineWireTree.Solves t2573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2573

namespace W113Vega13.C08.N2576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,58568,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,27157,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x1ba0e,0x11021000011,[.raw 2 0x3d7dff5 27 0x136020f3c0f3905350a33012b3224021f081808110a101e0b3217]⟩,⟨2,62915,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,8559,0x1100120111100,[.raw 2 0x17df55f 27 0xf3c0f3905350a33012b3224021f081808110a101e0b3217013602]⟩,⟨2,42577,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,93159,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,99676,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,59933,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013702]⟩,⟨2,20196,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,31761,0x1001010121100,[.raw 2 0x1f7775f 15 0x13c013b0134013302090137020104]⟩,⟨2,41917,0x1021010101110,[.raw 2 0x1f77757 8 0x12d020904013702]⟩,⟨2,95471,0x121101010001,[.raw 2 0x375ddfd 19 0x53b0a3705330532061d0211020e0f0f012d02]⟩,⟨2,11173,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020138020b04]⟩,⟨2,91536,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1ebda,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13b0201e13c092b172a012901c8240a2101e61f281d321806a013]⟩,⟨2,16322,0x1001010121000,[.raw 2 0x1f7777f 35 0x13b0201e13c323a01af300e2b172a012601e62114205a1d14181411140f140e06d21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2576.length) := [(1292,0,0),(979,0,1),(1308,0,2),(1183,0,3),(2226,0,4),(1080,0,5),(1031,0,6),(1086,0,7),(1069,0,8),(956,0,9),(977,0,10),(1158,0,11),(1025,0,12),(1295,1,1),(821,1,2),(716,1,3),(1617,1,4),(1137,1,5),(1164,1,6),(1345,1,7),(1050,1,8),(1659,1,9),(1674,1,10),(1441,1,11),(0x233dae,1,12),(994,2,2),(1923,2,3),(646,2,4),(1618,2,5),(1507,2,6),(1506,2,7),(1501,2,8),(1276,2,9),(1151,2,10),(1510,2,11),(1287,2,12),(976,3,3),(695,3,4),(1641,3,5),(1576,3,6),(1477,3,7),(1615,3,8),(1294,3,9),(1206,3,10),(0x335ef,3,11),(1206,3,12),(0x1ad245,3,36),(0x26a8c,3,43),(0x14b78d,3,48),(0x157b28,3,53),(0x1d7290,3,55),(1333,4,4),(908,4,5),(919,4,6),(1014,4,7),(1043,4,8),(1128,4,9),(1297,4,10),(1156,4,11),(1204,4,12),(777,5,5),(1515,5,6),(1450,5,7),(1516,5,8),(1369,5,9),(1357,5,10),(1386,5,11),(1364,5,12),(758,6,6),(1459,6,7),(1503,6,8),(1414,6,9),(1400,6,10),(1307,6,11),(1348,6,12),(723,7,7),(1413,7,8),(1434,7,9),(1387,7,10),(1438,7,11),(1421,7,12),(787,8,8),(1383,8,9),(1332,8,10),(1353,8,11),(1254,8,12),(776,9,9),(1501,9,10),(1438,9,11),(1518,9,12),(757,10,10),(1397,10,11),(1516,10,12),(0x118aef,10,48),(746,11,11),(0x386a87,11,12),(0x7605a,11,17),(0x4f542,11,18),(0x19746e,11,36),(0x175034,11,51),(0x9e5c1,11,58),(0x9bc93,11,59),(813,12,12),(0x43eff,12,31),(0x297d8e,12,35),(0x2df82,12,43),(0xe3c90,12,47),(0xb7f76,12,53),(0xa3146,12,60),(0x497a7,14,48),(0x446a2,14,54),(73949,15,48),(0x952c4,16,36),(3215,16,43),(0x87986,16,45),(0x2fea4,16,48),(0x296a3,16,59),(70880,17,48),(0x1877e,17,57),(0x22af2,18,36),(81186,18,57),(0x51509,18,60),(60479,19,59),(40393,20,48),(70946,22,53),(0x627a1,24,59),(62788,26,59),(16857,28,59),(90634,29,35),(21196,29,43),(0xbb5eb,29,53),(0x4aa23,29,60),(0x53ede,31,34),(6176,32,48),(0x26f8d,33,48),(0xbcd0d,34,36),(0x19522,34,43),(0xb2c0a,34,60),(0xa14f2,35,53),(0x8d25c,35,59),(0x1ca3b,36,51),(10056,38,48),(186,43,43),(289,43,47),(12748,43,57),(23550,43,59),(57795,44,59),(0x15131d,45,51),(0xc66db,45,54),(0x23a839,48,52),(14527,48,60),(0xf183e,51,53),(0x692d9,51,60),(0x200460,52,53),(52437,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68418,![1,0,-1,3,1,-2,4,-2,-1,-2,1,0,3]),(31097,![1,-4,2,3,-2,1,1,0,1,-1,-1,0,-1]),(745,![8,-40,24,26,-19,10,8,2,11,-9,-12,0,-14]),(0x1c23d,![0,0,1,0,-1,-1,-3,2,-1,-3,4,-2,0]),(541,![40,28,40,6,-16,-6,-19,6,-30,1,-14,26,19]),(26659,![4,-1,-2,-1,2,0,-1,0,2,-3,-2,1,0]),(1548,![20,3,-3,-15,-13,10,15,1,-5,3,-12,-40,9])]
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
theorem conclusion : AffineWireTree.Solves t2576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2576

namespace W113Vega13.C08.N2577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3de0a1a14aff22bb8c2614,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x508e75a0b5982a3f20a470,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020206012f02]⟩,⟨2,0x18ce3ce389e9056d9be3c,0x21011000011,[.raw 2 0x3f75ff5 12 0x1360201370134012d020b08]⟩,⟨2,0x158f1629f9744501df9218,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x286be1d53e90a49982ad2c,0x121011000011,[.raw 2 0x3775ff5 10 0x12f0201370134012d06]⟩,⟨2,0xc27c90e5179b170a68cc0,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x3a02e311bfc0220c7ce518,0x1001010121000,[.raw 2 0x1f7777f 29 0x13b027d3702ac300c2b022a14214620321e321d461b640e140d03db17]⟩,⟨2,0x3ea5a5830f7c816c0d01fc,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13b0219380c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x23b1de9185956fff5cdddc,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013702]⟩,⟨2,0x1e4b6a8818995bef981454,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,0x4c4e14f8299b42c85c45a0,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x6788eafd41609e5b2d824,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0x1095d7a68b1bf5649f499c,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020104]⟩,⟨2,0x1e1e616f6e3a2472ec62a0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x384c1faab0bc30463ca924,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x38a5476857cfec11a6fb0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2577.length) := [(0xb1ea87b6c42acb5742b70,12,43),(0x400934c9dab7f6f053680,13,13),(0x25cc07189c3eb9a60333c8,13,35),(0xd2dc8118e422eab5d9376,13,43),(0x8ddc04895828e0a1af98d0,13,45),(0xb5469b1863a5edc7e4ac0,14,16),(0x642ee005a4207bdc5fe930,14,18),(0x700bc060f4f4fd1911448,14,19),(0x6364c3532b93975f5ea1e8,14,22),(0x6a89847a0521d9d4ca46b8,14,35),(0x6f287f007eb452a7147eec,14,47),(0x6d6193cad13da25ff44258,15,60),(0x67ff5ef94696671ab36938,16,16),(0x29c98d4986dd036d2d728,16,31),(0x3f1dd56dd5af03e97f118,16,33),(0xc701ecb1d99a30cc84920,16,43),(0x50c89eb2341bc0b29d0418,17,17),(0x4770be5b1fbfdba90e5f20,17,19),(0x46ff0ba11096c4e8cf0b60,17,25),(0x159bcee45bbd37d418e0f28,17,36),(0x1e54e72b9bffa4b4910e18,17,53),(0x24673782cee75e9d61dfa8,18,33),(0x9d88836a9cc80315cf068,18,43),(0x6ff966eabc8e13474eb50,19,33),(0x1c64a806f928bd8ba14d6c,21,48),(0x4a2370a3cd8f7317e1640,22,36),(0x942e8814e60df615602a70,22,45),(0xb93d060df00cbbbb19de5c,22,48),(0xcdef5634d3007aa906ee98,22,53),(0x7170d0cf9fe36ee057f9cc,23,48),(0xac3927944646e2f8e72f34,24,50),(0x68c0f906354d001459d944,24,60),(0x2bc76a75cebdb3b5da7e38,25,29),(0xf80c781bd7cb421e3a128,25,46),(0x5e2dd5599440bb3909f540,25,54),(0xc8e281eeff8165293cc20c,25,59),(0x7d097f0fd92ed652a3ef08,26,36),(0x9b7cf87d596354b3c2673c,26,48),(0x53a4a9b6771dd3e7a6e480,27,60),(0x760d1b89520cf643ada988,28,36),(0x14a59927ec03e6970498c,29,53),(0xbf42da8c0fc62c541359c4,29,58),(0x17ad88d5df715c0c92a12ec,30,60),(0x1e628dc36ed0ff8327f5f8,31,32),(0x504b18b4e509e24ebe0e0,31,33),(0xae07c6289908092e663a0,32,56),(0x15e1bb71bc9af64dbb32c0,33,33),(0x251ac786217671b059fa8,33,43),(0x1555c1bbbe6ae45360de054,33,45),(0x756733a5f89d0fe5d0c12c,33,48),(0xe6e4de26b754844e965cd0,33,53),(0xc3b6fc839c7535905ba450,33,55),(0x243a5ac08eb2c0d704fe68,34,42),(0x72ac376bc9b8a3bfc62f8,35,38),(0x15343bbcc9753acbda5cb0,35,40),(0x1f896f826b9597a37c7244,38,48),(0x8fb8e3d44809349efca6,38,53),(0x5980bc4484c69ef93ea6c,38,59),(0x8051b286c64820acd796,38,60),(0x5892dbf50485b0b599d5,40,43),(0x643b39c9ec0d3525c71cc,40,48),(0x1802fa686453f9d0a3dae,40,57),(0x2230c67fe06aea471bf1d2,40,59),(0x15218d928bc2011f22c6c,41,59),(0x3444c698b3a8c51ddd42,42,47),(0x1c98965cf40fe599b8adc8,42,54),(0x247f9f924f1dc22b0b7f4,42,60),(0x55be096ac45b3ddf28284,43,45),(0x2e9c3ba2420f15bfb34b,43,46),(0x126606e550ec67c2057294,43,48),(0x5894bc6fbbf7614b080bf,43,58),(0x11fc13f1f6eb446c60d4f1,43,59),(0x2e56ae64b79f9cf80e86a0,43,60),(0x190e8aaf632af425d27fefa,48,48),(0x1d9f6c63c28f27fe4e1cae,49,49),(0x98f9206b05a2f5549220e2,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2577

namespace W113Vega13.C08.N2579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2e3a2dbef2f665de5488,0x11021000011,[.raw 2 0x3d7dff5 29 0x13602503c4b39032b018c24041f1e1b021804131e111e10040f01a017]⟩,⟨2,0x88a09e9edf4325b7224,0x11012000011,[.raw 2 0x3d77ff5 12 0x13602013c013b012c020c08]⟩,⟨2,0x1052534263497d00897c,0x10012000111,[.raw 2 0x3df7fd5 12 0x13c013b013606012c020c04]⟩,⟨2,0xf97c60ce4f8ebce87fc,0x1120100111100,[.raw 2 0x17df55f 14 0x13b013901370134012d0a013602]⟩,⟨2,0x12d0542a4cd4ef0d0fbc,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c013b012e06012c02]⟩,⟨2,0x187114ea1e2a592259b4,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013c013b012e06]⟩,⟨2,0x29db7931a2e150ab98dc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x2dc5988753fd8798d384,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d02053a0539053705330532061d0211020e0f11]⟩,⟨2,0x1a44c03ac8fec5ba3100,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013702]⟩,⟨2,0x24a1d93ecb109ab6180,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b0139013806013202]⟩,⟨2,0x3fa02830883935b27a44,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x189f482225b1e1cd019c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1458463739c69105ead0,0x121101010001,[.raw 2 0x375ddfd 21 0x53a0539053705330532061d0211020e0f11012d02]⟩,⟨2,0x2d3b0ff189e028394bc,0x10120101100,[.raw 2 0x3ddf75f 10 0x13202013b0139013806]⟩,⟨2,0x27fb92d8685dc75a3b08,0x1001210111000,[.raw 2 0x1f7757f 12 0x13901360134022408013b02]⟩,⟨2,0xe14fae22a369937ba28,0x1001010111002,[.raw 2 0x1f7757f 25 0xf39053605350533052d012b0217041402120a031e15013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2579.length) := [(0x584ef1786b394431804,1,43),(0xb4ab114d1ccb6f903128,3,18),(0x21d36a7c10d9bf3ad1c8,3,32),(0x2372c13fd6deeddd1514,3,43),(0x23d4e5c1c62c0732258c,3,45),(0x69edc58d01fe304074d4,3,58),(0x46d6301eb0fe1d988950,12,31),(0x9c8b6e5f3992bba04ac,13,43),(0x2fa24ceb2490d6290f00,13,57),(0x1b9cdf932c4fb0d04b28,14,14),(0x2401641804843c97992c,14,47),(0xb217f5c4cd17b4fe33b4,14,48),(0x6413dfd6581b4e7f78a4,14,56),(0xabbcd780757abe37e00,14,57),(0x5ec4368c70194db4b150,16,16),(0x2ab4048321d68387ca8,16,31),(0x87910bb62df1845a310,16,43),(0x37e28c7bf12fccc5fd7c,16,60),(0x1b96417072494a45d6ac,17,59),(0x4e87bf449d90fa84b90,18,35),(0x506d33e8a9dcffd8bb38,18,44),(0xa49b5aa4e52928e4b8a,18,48),(0x45aba7c822c4542625f4,18,53),(0x29d1ddfb604ff251e38,18,59),(0xacfa5cb6072532f172f0,18,60),(0x128162d150122f2edbc4,19,56),(0x5428ab3b794cec91e996,20,48),(0xe4d13ac335ddf9c8bba0,20,54),(0x16486ea13038c532afd74,20,60),(0x23c447a700e5de6270a0,22,60),(0x2ad104807fc31712c624,23,57),(0x844294fe51850a4de078,24,34),(0x1083cb5ecc9f84f5f1c8,24,48),(0xa1cea8d4a8dc11ff5bc,24,57),(0x1de6c70758fc7f7e0660,25,29),(0x31130c010705ebc1acfc,25,57),(0x29d4d5200698ac294548,26,53),(0xee84f9cd3e3761f69c,29,43),(0x2f91b615f0211bc99fa0,29,44),(0x4f065c99481f47d07a24,29,53),(0x843e550a8511c512790,29,54),(0x27740d3b50b7a62beb74,30,52),(0x350e507f2b1ba6e3ed88,31,36),(0x55f488b84ceefe6af124,31,55),(0x1edd691cc0510ff3e024,31,57),(0x881ab35aca19d125ef20,33,36),(0x1a3049ea5b40bc6d38,33,43),(0x6fcd97ea37da92c77b8,33,58),(0x111cf05558f7b499c14a0,35,51),(0xff23574db2b5941c3fd0,35,52),(0x83793ffba1093076111,38,48),(0x6b11e1d1c34207a82a4,38,54),(0x95a2df19d744f23c8d5,40,48),(0x81523fb10f0ca5d25fc,40,57),(0x5295b6e7b1cba3c4278,42,48),(0xe5764bc1201a8db3e58,42,54),(0x720abcd32433ff4d62,43,43),(0x5018c9043441f0d4dcc,43,45),(0x62bc2825b694907f56,43,46),(0x115343674b2deac247b,43,48),(0x3352bf34b5b672aecf6,43,55),(0x86686fffc6947ad04ba,43,59),(0x1d5aceab5bcc9436a7dc,44,44),(0xa0f0870affa9f9f51fba,44,58),(0xf3036cd27480178e098a,45,46),(0x5c4f2efd54d69ed1ae38,47,53),(0x13067cba21758837c7744,48,48),(0xfb4c8d7cfae5acda4b3b,48,52),(0x3c3ba12ea3de9f5a9178,50,50),(0xa5bb5d13c7de690d73e8,51,53),(0x128f1c88edcb90c13b93c,51,60),(0x3331550e52c819ead494,54,54),(0x779699f0beb3e8efe860,54,58),(0x1c550cb588957d6ae950,56,56),(0x102a1474574eda7f45fc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2579

namespace W113Vega13.C08.N2580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2fc05,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602013b0139013406]⟩,⟨2,0x24eee,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,45762,0x1120100111100,[.raw 2 0x17df55f 14 0x13b013901370134012d0a013602]⟩,⟨2,0x1976a,0x1001010111002,[.raw 2 0x1f7757f 25 0xf39053605350533052d012b0217041402120a031e15013b02]⟩,⟨2,0x34925,0x11021000011,[.raw 2 0x3d7dff5 10 0x1360201390224020206]⟩,⟨2,0x1902d,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b0139013806013202]⟩,⟨2,21609,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013702]⟩,⟨2,35589,0x121101010001,[.raw 2 0x375ddfd 11 0x193c012b01261907012d02]⟩,⟨2,5501,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1dee3,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2580.length) := [(14011,0,0),(28807,0,1),(27507,0,2),(28197,0,3),(29053,0,4),(28708,0,5),(28588,0,6),(28614,0,7),(28482,0,8),(28506,0,9),(29225,0,10),(27997,0,11),(28369,0,12),(14044,1,1),(28846,1,2),(29379,1,3),(28394,1,4),(27971,1,5),(28341,1,6),(29163,1,7),(29029,1,8),(28067,1,9),(28662,1,10),(28566,1,11),(28765,1,12),(13641,2,2),(28383,2,3),(28936,2,4),(28677,2,5),(28345,2,6),(28891,2,7),(28777,2,8),(28209,2,9),(29806,2,10),(27712,2,11),(28301,2,12),(0x1d382a,2,53),(13688,3,3),(28670,3,4),(29570,3,5),(28589,3,6),(27866,3,7),(28182,3,8),(29393,3,9),(28497,3,10),(28557,3,11),(28222,3,12),(0x226b1,3,16),(0xad29a,3,24),(0x476220,3,35),(0x15c016,3,36),(78380,3,43),(0x100417,3,48),(0x5f3c2,3,50),(0xb2ba9,3,59),(14220,4,4),(28376,4,5),(28568,4,6),(28693,4,7),(28567,4,8),(28739,4,9),(28110,4,10),(28820,4,11),(28578,4,12),(13857,5,5),(28389,5,6),(29350,5,7),(29128,5,8),(27861,5,9),(28887,5,10),(28503,5,11),(28757,5,12),(13876,6,6),(29146,6,7),(29106,6,8),(28361,6,9),(28839,6,10),(28149,6,11),(28267,6,12),(13833,7,7),(27918,7,8),(29242,7,9),(28145,7,10),(29005,7,11),(28656,7,12),(14047,8,8),(29006,8,9),(28365,8,10),(28879,8,11),(28714,8,12),(13875,9,9),(29155,9,10),(28195,9,11),(28713,9,12),(13792,10,10),(29426,10,11),(28777,10,12),(0x246cd,10,48),(13926,11,11),(28375,11,12),(0x163b49,11,55),(0x36cfb8,11,57),(14158,12,12),(0x384b7,12,30),(0x300ca8,12,47),(0x10019c,12,54),(0x5a562,12,56),(15326,13,43),(45753,13,48),(91638,14,48),(22273,15,43),(0x915b8,15,48),(12985,16,43),(0x742b5,16,45),(0x6b6fe,16,51),(9847,17,43),(0xbcf68,17,48),(0x3eea3,17,57),(68436,17,59),(773,18,43),(81131,18,57),(6663,19,43),(35580,19,57),(16659,22,43),(14981,23,43),(0x26c1a,24,45),(27079,24,57),(5895,25,43),(0x3a103,25,57),(0x7a890,26,48),(75498,28,48),(0x31fb6,29,53),(0x55a72,30,57),(0xa317e,30,60),(0x40e3b,31,34),(0x18b21,31,52),(0x24078,32,53),(0xaa1a8,32,60),(0x2acc8,33,48),(0x4174b4,34,36),(0x144a3d,34,45),(0x124229,35,46),(0x2d9728,35,54),(0x12c218,35,57),(0x183fbc,35,58),(87132,35,60),(0x1e8f83,36,45),(0x6858f,36,52),(0x66794,36,57),(0x5791b,36,58),(0x1d6f79,36,60),(14191,38,48),(13914,42,45),(22834,43,46),(1911,43,48),(22797,43,57),(0xaf448,45,46),(0x440a5,45,53),(0x65a33,45,54),(0x791c8,48,52),(71480,50,51),(0x253ba9,52,53),(0x52189,52,54),(0x10548d,53,54),(0x87b00,53,57),(0x4cb5d,55,59),(0x35bc25,56,60),(0x3521b,57,57),(0x61dea,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2185,![5,-1,7,-19,-13,7,-40,16,21,16,-11,-4,-20]),(293,![31,-25,40,36,-17,-26,1,14,11,-10,-25,22,14]),(886,![17,21,33,-30,-6,32,21,-40,-27,37,-39,30,3])]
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
theorem conclusion : AffineWireTree.Solves t2580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2580

namespace W113Vega13.C08.N2582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x540a971d947fba6a4f2f8,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x10fdacfef610f530391c0,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0x4cab70d7e016206e86e3c,0x21011000011,[.raw 2 0x3f75ff5 12 0x1360201370134012d020b08]⟩,⟨2,0x444f80e18359eedd855e4,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0xea004502cb496a3d7d0c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x18e386e582906d8808a7c,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x1e6af98dc7974a44b61a4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x9cf905c4c889c355e008,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,0x31b75669ec6b018e9f8b8,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020104]⟩,⟨2,0xb7fd25fba7fe72da6494,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013702]⟩,⟨2,0x1d964076b66b1256a1000,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x2f76faa54543d2b720fa4,0x1001200111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x2fa26bdb7993647d8cee4,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020138020b04]⟩,⟨2,0x1745549b9b0020d93fb10,0x120101010001,[.raw 2 0x37dddfd 10 0x137020134012f012d06]⟩,⟨2,0x2330400260b7df1884378,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x785a0376a7a75c8edfe4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1567f8cf4933af489e584,0x121101010001,[.raw 2 0x375ddfd 10 0x1370134012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2582.length) := [(0x3670cfbc62b678aed8c20,11,14),(0xe1d208aff1185793c380,11,42),(0x1be1649d7c907b5929b54,12,48),(0x527d1fbb7bca570e7e8a,13,43),(0xed46082fa34b7e7bd9e0,14,14),(0x3551f8c1fba37257e740,14,16),(0xe5fd8506498931676dc60,14,34),(0x37104c08bd24128f56c9c,14,48),(0x7230ec2fc0b475a67105c,14,53),(0x72c7821049bfa0a469954,14,57),(0x11de5a7220df2795dbbc48,14,58),(0xbe574ae2bbe488b283e4,15,58),(0x7c2e7781514af4f2648a8,16,16),(0x71c0cd9a2136c53b787d8,16,31),(0x1de22d09bdb61fbf6956c,16,43),(0x11485bbb1c7fdb76826334,16,45),(0x57bb6be5dd6c6583409c4,16,54),(0x7a8453254300f4138d988,17,48),(0x976f5d2f74ffa5b8688b0,17,58),(0xeacc2f28d0b35afc8238,20,36),(0x514e23cbfcc35d3640a,21,43),(0x14dd9c9a9a4206372efc,22,43),(0x461ff935f15ee83daa72,25,43),(0x126f7f5aba4fd8df3e4810,25,58),(0xe1d8168a12784e2a91a24,26,53),(0x31235287230bc1b6a3ca8,29,30),(0xc5183a56b8428ea56a520,29,36),(0xd473214593005e525e018,29,53),(0x7187553e8866898ed3e6c,29,54),(0x2c6deda72c066b1f7b188,29,55),(0xad64ad60106a313cd0360,29,56),(0x1c7f8ae76495b7958cca80,30,34),(0x7604fc107b5621534be24,30,57),(0x7bfefddcb1a47e7a6715c,30,58),(0x12eb0145f41f8b55c60528,31,34),(0x41ecb0a2eced35f1d6be,31,43),(0x2f6f155ea864ae45fb12c,31,51),(0x3a3fcb7d2a2639e2ce494,31,57),(0x1d2f324047b0bc220400c,31,58),(0x167886502cfc058dd54500,32,36),(0xaae59260378be577866c0,32,53),(0x121f24adf892fd721902f4,32,57),(0xe5cbd21edb4327872e55c,32,58),(0x49ab93e022e9fa137fca,33,43),(0xe0fafddb9b91acabc598c,33,58),(0x2d62be168927afcf542f24,34,56),(0xdc78b91513af5c09ab08,35,42),(0x18f15e66e4351861eb1164,35,53),(0xc0191f55d0f574d1683c,36,38),(0x15317c58d652be34b17970,36,52),(0x94b29a3c58b895f2292e,38,58),(0xc88a7aa9beb0b7d76a0,40,43),(0x1f8de5430bb1ccb3ad5,41,43),(0x1515114bff3484cec122,43,43),(0x502d10b3d6db63a65110,43,45),(0x12eabaea2c2626cafc3ec,43,46),(0xfa7cf444df8b5095c00b,43,58),(0x311444468d511a2254642,44,44),(0x1dceee12461848c97ef90c,45,46),(0xd247accaad24515e0264e,45,51),(0xcb4b9b0353f84b0e3d8c8,45,53),(0x1403a6e9d426b953c144c2,45,57),(0x15c34a17ba182a669bf738,45,58),(0x2914fcf9393b316d987b86,46,54),(0x229b221ecd110029690612,48,52),(0xda9ddd88d79a059a47b9e,48,53),(0x7510fec6db0701f6915ac,48,55),(0x6ba21709bcf024f13961a,48,58),(0x37b516867bd6362b385b2,51,51),(0x17b6f7dd0fd92a8f391cfa,52,53),(0x14ef0bdf62bfb4819542e,54,55),(0x5b4b5e3330654fda8ef10,54,57),(0xf1dae3462f4604503f816,56,57),(0xb17279a463a389a8c2760,57,57),(0x6c95438eddc0fc9bd5808,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2582

namespace W113Vega13.C08.N2588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x40b0d80baa14394c8d2ed0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xc74124866e6d4ccc27710,0x21011000011,[.raw 2 0x3f75ff5 12 0x1360201370134012d020b08]⟩,⟨2,0x43e8fb2c8e0ce798cc9f10,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x1290360a503e83c6368088,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x4e8cb2dea1dfaa57fa2338,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x2b32238afb2e3f85c83ff8,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0x344887ff89db6073af28b8,0x11021000011,[.raw 2 0x3d7dff5 10 0x13602013b0224020b06]⟩,⟨2,0x69b1a0ea8bb7652a2d29a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012f02]⟩,⟨2,0x4417ca208cd49eccb6e7a8,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,0x5d0f8e80f407eb92f800c0,0x1001010111002,[.raw 2 0x1f7757f 15 0x193c1933012b012832090139020b04]⟩,⟨2,0x8cda6b6a4d2ec4fbe0c8,0x1001010101112,[.raw 2 0x1f77757 10 0x1330130012f06013702]⟩,⟨2,0x2006a46337ca1bdd522640,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x117630131b0887cf320dd0,0x110101010002,[.raw 2 0x35dddff 10 0x1370201330130012f06]⟩,⟨2,0xb207527f6c53d1dfa17a0,0x1001010120110,[.raw 2 0x1f777d7 12 0x13e0130012f060137020304]⟩,⟨2,0x1dd606442557678bd441f0,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x1e6431fa9a01a2f2d486b0,0x121101010001,[.raw 2 0x375ddfd 15 0x13d023701360134012c020b012d02]⟩,⟨2,0xca67f5e7c6781921d3f48,0x1101210001,[.raw 2 0x3f5ddfd 42 0x1fa3f05ee3a08813907e83503f4340fe92c472b0b2a02ac1d0a1c01d2196e18641515f01b012d020b04]⟩,⟨2,0x6c83329cc6ecbdd4c64f58,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x26dc58f2e7dc4236196f0,0x110101021001,[.raw 2 0x35ddf7d 12 0x137020304013e0130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2588.length) := [(0x11ae40ceee16caa865fee0,3,40),(0x18076068393d965d9ccfe10,12,25),(0x37306cdd87f3e7623c82a60,12,33),(0xa70b0b70c785a5a0c77b28,12,60),(0xc14d3ed4263d067948bbb0,13,35),(0x78b493c780cb56fb65de8,13,43),(0x19fc63d3df36c2c7cdd3e8,13,45),(0x42bc57ecac45381ee51308,13,60),(0x6414df909bfaa6ce08d690,14,14),(0x50c5b941012e7dbabe8750,14,35),(0x138bbce30d3d97b1a3a340,14,43),(0x286f99bd9b37cfb9589788,14,47),(0x4b8f53a7d8eca61d188b98,14,57),(0xcd743457b60ff9e980477a,14,63),(0x47aea9cf4cdefd55f6408,15,43),(0x10fb5b7792bd593f43dda8,15,63),(0xc219d5a161f06ab7923340,16,16),(0x10a7f99281efd6a04f4bb0,16,43),(0x536657939dd7ae17e25ce0,16,61),(0xa99be052c99c05e4b579d0,17,17),(0xcb3436f1363caf0eed24b8,17,48),(0x10c3bfe13ccf1f2ff3a0f28,17,53),(0xe9e51ca21516ae3168ac10,17,60),(0x6ce4d2a564d1a52a6f390,18,43),(0x13f001fb67e3bfa5945ddb8,18,60),(0x1b5dd32510af91c7028f20,20,45),(0x182a30ede461f9f4c97e1d0,22,36),(0x24e53424042fcd28267d8,22,43),(0x16d3c92d624dc1bee96a298,22,45),(0xad99acb7d5cd17bd1206c8,22,53),(0x6f66b52e2a8aca374e7468,23,45),(0xf257b616c412b5975b6040,24,58),(0x120358f3eb2e164ecab26e2,24,63),(0x41100d2da6c3f8be3a11c0,25,45),(0x462df1f1f5db26fb277270,25,63),(0x95c991f266c3803a36c90,26,45),(0x55326030dc83b216868490,29,36),(0x10d5afdd1922fdc34080e48,29,53),(0xe6f64a7c4c3cae9a5c9128,29,56),(0x1188899d77e75c043b44b90,29,57),(0x119b95945f5d4ee56235c3a,30,63),(0x65626a2fdf762a63b6203e,31,63),(0x7908ac71ae830421f87a90,32,36),(0x8dd1d83447f596c52ba538,32,55),(0x4019296272cd612abb2118,33,45),(0x5c943f359cae2de5ee54a8,33,48),(0x19956ee591a108d4e93578,33,55),(0xb32225af55a3210817990,33,57),(0x395590472c7c7da6414d980,35,46),(0x22d47eb08cef0ece27900,36,38),(0x20b8d723137d0fdf136e3f0,36,52),(0x190ed8ea938dec03cc7a94,38,48),(0x3827e55f9fabf015152d4,38,63),(0x341decbd3789828fe8d10,40,43),(0x9a5b489c4efd2a4bf088,43,43),(0x86ca9071847e559c63130,43,45),(0x46fe32513b04e2616ea3ec,43,48),(0x26b5da0b618caaa0833781,43,63),(0x24d7c1da8a03e2b3d45a0,44,53),(0x134ea2a91ffffa23039c480,44,55),(0x22c52bd9c2422e6cc8304f8,45,46),(0x10bda8d2021deac918e2010,45,63),(0x1181634e8db419d7aa418f8,48,48),(0xd9b903a65c4d6aba6f25c8,48,52),(0xafc1c30c064bbfeb5c437c,50,58),(0x564a804c4b8897396f5c54,51,58),(0x6eabb164f2b0553cba49a0,52,53),(0x3abca5d6b811c5c1afa734,53,59),(0x9e3de13602b3543d9ec5d8,54,57),(0xd5ab649e8442b81f8b5de4,57,57),(0x3bbfa96a691f9577c35844,58,63),(0xaadc4a67a5d7be24d3587b,62,63)]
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
theorem conclusion : AffineWireTree.Solves t2588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2588

namespace W113Vega13.C08.N2589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ab55,0x1100120111100,[.raw 2 0x17df55f 27 0xf3f0f3c05350a33012b3224021f081808110a103c0b3217013602]⟩,⟨2,78609,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,63915,0x11021000011,[.raw 2 0x3d7dff5 27 0x136020f3f0f3c05350a33012b3224021f081808110a103c0b3217]⟩,⟨2,0x1da53,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,68323,0x1001010121110,[.raw 2 0x1f77757 10 0x13b0130012f06013702]⟩,⟨2,63382,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,22483,0x1001010101112,[.raw 2 0x1f77757 10 0x1330130012f06013702]⟩,⟨2,34352,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,13205,0x1001010121100,[.raw 2 0x1f7775f 10 0x13b0201370130012f06]⟩,⟨2,21980,0x1021010101110,[.raw 2 0x1f77757 15 0x13d01360134022d012c020b013702]⟩,⟨2,28317,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1c989,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x231d4,0x121101010001,[.raw 2 0x375ddfd 15 0x13d023701360134012c020b012d02]⟩,⟨2,4244,0x1020010101110,[.raw 2 0x1ff7757 15 0x12d02013d023701360134012c020b]⟩,⟨2,91920,0x1001010111002,[.raw 2 0x1f7757f 15 0x193c1933012b012832090139020b04]⟩,⟨2,17489,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2589.length) := [(1438,0,0),(1063,0,1),(1149,0,2),(2141,0,3),(2369,0,4),(1951,0,5),(1865,0,6),(2702,0,7),(1176,0,8),(1791,0,9),(2007,0,10),(1985,0,11),(2364,0,12),(1710,1,1),(1404,1,2),(1666,1,3),(1910,1,4),(1384,1,5),(1128,1,6),(2863,1,7),(2691,1,8),(936,1,9),(3870,1,10),(295,1,11),(1011,1,12),(1393,2,2),(2540,2,3),(2346,2,4),(2030,2,5),(1992,2,6),(1433,2,7),(2897,2,8),(2154,2,9),(1642,2,10),(1659,2,11),(1429,2,12),(1192,3,3),(1842,3,4),(2347,3,5),(2648,3,6),(1281,3,7),(1950,3,8),(2448,3,9),(1280,3,10),(0x12b9f4,3,11),(2445,3,12),(0x1dadc,3,16),(7887,3,35),(0x22343a,3,36),(0x350c3,3,43),(0x15b919,3,48),(0x95df7,3,53),(90900,3,58),(54808,3,63),(1444,4,4),(1694,4,5),(1886,4,6),(1439,4,7),(2171,4,8),(2066,4,9),(1416,4,10),(2102,4,11),(1636,4,12),(1221,5,5),(2104,5,6),(2035,5,7),(2153,5,8),(1972,5,9),(1864,5,10),(2044,5,11),(1996,5,12),(839,6,6),(2637,6,7),(2057,6,8),(1806,6,9),(1990,6,10),(2466,6,11),(1969,6,12),(1132,7,7),(812,7,8),(2577,7,9),(2115,7,10),(2678,7,11),(3218,7,12),(1691,8,8),(1955,8,9),(1787,8,10),(1577,8,11),(1090,8,12),(1202,9,9),(1576,9,10),(2924,9,11),(2180,9,12),(1589,10,10),(965,10,11),(2075,10,12),(2242,11,11),(0xcf3ed,11,12),(0x21b8f,11,18),(0x1abd74,11,36),(5618,11,43),(0x15f9af,11,48),(1395,12,12),(0xf71d3,12,31),(0x3be2e6,12,35),(0x23afa,12,43),(0x14e182,12,47),(0x3424e1,12,48),(0xd8dc4,12,57),(11512,14,48),(13035,16,43),(0xc6c25,16,45),(0x27857,17,48),(0x26a64,17,53),(0x36ec6,17,60),(0x19063,18,48),(4495,18,60),(0x5dfb3,18,63),(0xc79f6,24,48),(25626,29,43),(0x83c6c,29,53),(0x3b469,29,60),(0x35b26,29,63),(0x2c46d,31,48),(0x212966,34,36),(97447,34,43),(0xc38e2,34,56),(0x49fd9,34,60),(0x28290,34,63),(0x32afa,35,36),(23778,35,43),(0x2ccf7,35,60),(0xc7533,36,45),(0x7a371,36,52),(0xa846f,36,61),(639,43,43),(10811,43,45),(42682,43,46),(0x20274,44,60),(0x113be9,45,51),(0x20b9ae,45,54),(0x3ff38,48,49),(0x30a1f,48,51),(0x64d53,48,53),(0x366a8,48,55),(0xbc234,51,53),(0xc1d67,51,60),(0x6ae58,51,63),(0x1cc254,52,53),(0x4f6fd,52,60),(0x1a2f34,53,54),(0x601a8,53,60),(75711,54,54),(0x583d8,54,61),(0x24d84,54,62),(68935,55,60),(0x1aa89,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(351,![8,-4,-31,40,1,1,39,-20,-12,-21,17,-3,25]),(692,![17,40,15,-23,-6,-2,17,-24,-20,18,-10,8,21]),(577,![2,38,-19,-19,-13,0,-11,12,0,-24,37,-40,-11]),(529,![30,-32,34,12,-38,30,-13,12,-40,-2,-5,-40,17]),(944,![15,-4,32,-6,-21,7,-40,28,-9,-10,1,-6,-14]),(3607,![1,40,11,-17,2,-18,0,-5,-14,7,10,-11,8]),(1420,![23,-7,-26,-7,-12,-2,7,31,-40,12,1,34,35])]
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
theorem conclusion : AffineWireTree.Solves t2589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2589

namespace W113Vega13.C08.N2590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb0b47555e125ddcd910964,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x34dbfca80d5911b103258,0x21011000011,[.raw 2 0x3f75ff5 12 0x1360201370134012d020b08]⟩,⟨2,0x15d4ce8bb9d1b069e66830,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0xa740942c17a369b9a5edb8,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xcdd2c1443cf8f973584,0x1100120111100,[.raw 2 0x17df55f 10 0x13b0224020b06013602]⟩,⟨2,0xf4a3060e11f9cd95fd62fc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012f02]⟩,⟨2,0xad2309be14e6dd78866494,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,0xcc465b93eeeb56a3c232ac,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x4e0ac177435a95a84c89f8,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x55f19812c61ec25ac5a5a0,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0xc7d320af9575429fe7cfa4,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020104]⟩,⟨2,0x1282750794c2aa470aabe0,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020139020b04]⟩,⟨2,0x5a40c9bfb8af7b7742c50,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020204013702]⟩,⟨2,0x2b45118e438aba47f6ce0,0x1001010111002,[.raw 2 0x1f7757f 15 0x193c1933012b012832090139020b04]⟩,⟨2,0x6e01f584fd682781c2fa58,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x288a718529edcdcbbb0ecc,0x110120101100,[.raw 2 0x35df75f 6 0x13102013802]⟩,⟨2,0x2716f46e4dc6658c1f1408,0x1021010101110,[.raw 2 0x1f77757 8 0x12d020904013702]⟩,⟨2,0x3846c8ea0dd97ecf1850a8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2590.length) := [(0x22e0a4a64422458c280c1f8,12,32),(0x1c60614cb7c5845d5a4ae0,12,38),(0x148236ee3c3fd5a24c614c,13,43),(0xfba38627b540c907ae5b3c,13,60),(0xd96b3a91c6006ecd79da88,14,14),(0x321c045552075e013ba73c8,14,35),(0x8f3276aa6deadd0369e288,14,60),(0x2154e594013167df8d571b0,14,62),(0x1c86c3bfb930cab2adf174,15,43),(0xe697e12b056d050ec5b618,15,48),(0x3bfda6710692e6cdd68280,15,60),(0xcf9951dee5520530378398,16,16),(0x1febd8a5e0e8a55ba01388,16,43),(0x8e763371aef15cce248f04,16,45),(0x303cf4ea0a0d13e0c0cb1c,16,60),(0x18ac93e05da7ead9bf63c28,17,17),(0x1393f210ce294a0c393f80,17,25),(0x21b31449be9f62bb10280,17,43),(0x1a5c21b5f56cded2f07838c,17,48),(0xb0f7f16aaec0bcc8ce604,17,60),(0x34cd441e84f60157856f1c,18,43),(0x6c8693e1b4777a1804947c,18,45),(0xe8bbf1d2197ab93a20e4dc,18,48),(0x2eab71968f8033d9aa77c,18,56),(0x11fc92377591b6c997699b4,18,60),(0x4516202e4c03327f119338,19,32),(0x94435e2d21651ed773e620,19,35),(0xbff71e09b4e2861d38aee0,21,62),(0x2b2d04839ed2e53056fb6b8,22,45),(0x23115d8524a2bfcddb7cac8,22,53),(0x13c78ef42172c2adae821d4,22,56),(0x1885341c3cf8983dbb3c0,23,48),(0x35c7a5dbd64b34350bbef68,24,58),(0x57525891a8bdbda9d787c,25,43),(0x24c7571a959cf11356cec58,25,48),(0x55aba555f232a2c0995136,26,53),(0xffd786ab8f9734306acfe4,27,62),(0x5b7cea0b912df533b4c818,29,30),(0x38a7d950de929b79a5df8,29,31),(0x1dc1fa2f8d084a9ee2eb388,29,36),(0x22b72e1f1f4994e118e2860,29,53),(0xd23b61c369cddc191ff3c8,29,55),(0x3c475b56d6bf6b5931dacc,29,58),(0x170140dbca4150fc98c2f8,30,34),(0xcf37a5e2c41729e4467264,30,52),(0xb9fbb14955a93f00a2cb84,30,61),(0x48db0c415e925047472e5f4,30,62),(0x6177f9056f298643fac51b8,31,34),(0xf0389928ddd75182632e4,31,43),(0x15ba434934062747095128,31,52),(0x165c9dbd9c813737f273738,31,61),(0x18cf2f39257c2c364bdf6d4,32,53),(0xc8d4782f15aeff320b2558,33,48),(0x861823bbc28f3c4caa97ec,33,53),(0x1de16d03b699517ca5d92f0,33,62),(0x57702ebb84289beab2863c,35,42),(0x42cc0e1203ab5e22860a,38,43),(0x3af552dee937deaeab9428,38,48),(0xd84513a3cd8c53fc82ffd,38,53),(0x5da306bd72a0ad9184bc20,38,62),(0xed3cec87c6f08c842d476,40,45),(0x1ceea4359578a19ea843e,40,58),(0x1ed080ce3b4834b1b84de8,43,45),(0x2278e6083c8369bf962248,43,48),(0x18819b0811825ea7a3bcbe,43,56),(0x3cb584a179440bf05a0ccc,43,62),(0x18f23e24119059ef05931e,46,54),(0xa13d4a97c980b71e2dc3a6,46,56),(0x973bc15023dc5d9323de28,46,57),(0x23a87efa9782ca588f01bb4,48,48),(0x144d752c00166af53dd7896,50,58),(0x14b4c91ae9c0e3758c45dbb,53,59),(0x2087660bb63912ae9977a2a,57,57),(0x122fe1265742c245b5d3a36,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2590

namespace W113Vega13.C08.N2591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x90828cb043bd2422aac390,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x250ebb45c1a8521be5e5dc,0x1000120111100,[.raw 2 0x1fdf55f 25 0x4b3d05350a30032b041f021922181c10060f1e0e5f15012f02]⟩,⟨2,0x98c5a9333f5b1106556f30,0x1102111000,[.raw 2 0x3f5f57f 39 0x13d01360134012c020901f53d0539052d0a2b04210220041f081904126610060f01d20e029319]⟩,⟨2,0x70002c5c730450eb36d574,0x11021000011,[.raw 2 0x3d7dff5 31 0x13602643d0a380535052b021f041e2e1806113010040f280e01e60b018219]⟩,⟨2,0xa0ccaae589696835fc4994,0x111021000011,[.raw 2 0x357dff5 25 0x12f024b3d05350a30032b041f021922181c10060f1e0e5f15]⟩,⟨2,0x2956203c7fd48be0c1a7cc,0x1000102111000,[.raw 2 0x1fdf57f 10 0x13d020c04012f020204]⟩,⟨2,0xc671bb44a07cff1805c18,0x1110012000111,[.raw 2 0x15f7fd5 39 0x1f53d0539052d0a2b04210220041f081904126610060f01d20e029319013d01360134012c0209]⟩,⟨2,0x1cc6b76db4a52d63e43958,0x1101210001,[.raw 2 0x3f5ddfd 19 0x193d19361934192c022b022a320d012d020b04]⟩,⟨2,0xa42934328112f481afcab0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6edc43c5447922b4506a5c,0x121101010001,[.raw 2 0x375ddfd 10 0x1370134012f06012d02]⟩,⟨2,0x33913fa627521550fadb90,0x101211000,[.raw 2 0x3fddd7f 27 0x13d02022a012902fc220a200a1d141c281a14100a0f6a0e028915]⟩,⟨2,0x4966a77c81c9ad02b54ba8,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x1218c83b6a1641f099c6dc,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020204013702]⟩,⟨2,0x2a3e2db9b3eae8a447fe5c,0x1001010121100,[.raw 2 0x1f7775f 27 0x13b022d3d05390537022b0221021e141d02131410100e040d4117]⟩,⟨2,0x5d2f9d85bde7d0a859779c,0x1101010121100,[.raw 2 0x177775f 12 0x13b020b04013c0139013706]⟩,⟨2,0x1bdd5446c4eff271cf347c,0x102111100,[.raw 2 0x3fdf55f 10 0x13d020204012e020b04]⟩,⟨2,0x624a12f8ac996070cb03bc,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193b192d022b022a32220a1d0a160a150a140a0e6415013d020b04]⟩,⟨2,0x21b87a2df1f4769bf27400,0x100101211000,[.raw 2 0x37ddd7f 27 0x13d020b04193b192d022b022a32220a1d0a160a150a140a0e6415]⟩,⟨2,0x4ce22a50d39155ea45e2c4,0x1020010101110,[.raw 2 0x1ff7757 10 0x12d0201370134012f06]⟩,⟨2,0x1c97321028db2056972c44,0x11010200111,[.raw 2 0x3d77fd5 14 0x1360222020206013d020c020b06]⟩,⟨2,0x1b54b781dabdd46a9c5f38,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013b02]⟩,⟨2,0xafcd2f3662159a18cac1c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2591.length) := [(0x110843bc01eadfe8a34cd8,3,43),(0x22bac726a05a52e2e69114,11,40),(0xdfd33420c42f371b298008,12,33),(0x270da9f9f1f44bb3aa8788,13,29),(0xaf246e43a7bf835d00b18,13,43),(0x23a35309f5d6866c40c7d8,14,16),(0x5e0d85e3d69f00e927a990,14,19),(0x1be3860009fb8909e39c80,14,29),(0x1bcec780744e2316e10c674,14,46),(0x2ffbb696dced5057ce1450,15,16),(0x28bd085a10f3e9a3c13e8,15,43),(0x14b3568b787b504d60b3830,16,16),(0x213f788889bef8a00125f0,16,31),(0x19992362251e4e8c68d3b8,16,33),(0x360782663e1a2165d6ea0c,16,43),(0x38fc95a8ce17c50af6bc50,17,18),(0x3090b7ef607977db012cc4,17,48),(0x43e343cca39958c57cc468,17,61),(0x3e8da1eb8d72610e8a5f20,18,32),(0x1014cdf728042044fa94578,18,61),(0x1ccc58c64abf6ce35da180,19,29),(0x486edeaf0626bd8a6034c,20,43),(0x4910ba8f330f2870c60a1a0,20,45),(0x658492be1b88859f251a8,20,53),(0x28785ba3fa8771f67a42b8,20,56),(0x118d07f59cfac2dbc83698,20,58),(0x28d1c13f9948febf2c739ac,20,61),(0x228e02b57849542b3227c0,22,43),(0x1aea6a4048a1341a4db74,22,60),(0x399f4308394e48a4966d54,23,48),(0x388414f2d90739d45c49f2,23,60),(0xfd559803c8b3593c4da98,24,24),(0x1200f3a5a70f944572d9af4,24,48),(0x111410cafb279de90186640,24,58),(0x167f580ef39be0a06bc121e,24,60),(0x14d254c5430703bf6635038,25,29),(0x150fca66a4586c1009b179c,25,51),(0x29f3c7e2240d8754e6144e,25,60),(0x885d92a779b59a6e6bcb5c,26,51),(0x8efb10ab8839a9543fbd84,26,53),(0x12bff623f720c757a4ab6e,26,60),(0x17f4fee497cf1fbbb0b7bf0,28,61),(0x9a2f2703fc6c031ba86f30,29,30),(0x1a2c7bfd938e4b6c6243c0,29,32),(0xda6ee8a63e4053bcbfab0,29,43),(0x4f2abf812eb80be2d844f8,32,36),(0x22282195f64f3bd2030cc80,33,36),(0x16a5f1a808111110a44594,33,43),(0x818628d8378568b188f04c,33,55),(0x50aa2714b64d7bf3bfd188,36,38),(0xd469ec60854773309292c,38,48),(0x3fadab484a3ceaf349f7a,38,51),(0x75645413723e92189cd14,38,57),(0x370bb760bb3fb98713a5e,40,43),(0x13cb51a93abf574637ca6e,40,60),(0xef942e2b1f7a80e59571c,40,61),(0x30bde4df2c36d1d70b7764,41,54),(0x1217c80a27b864000565a0,41,60),(0x1399f0b63ee01e4fa4f89,42,60),(0x214c346b8098bb55d028,43,43),(0x9fad42b16c84f38dc85f6,43,52),(0x1cf178e7ca0a6336bd1ca3,43,60),(0x1accffd57f7007b96872e5e,45,46),(0x225ab751e65220f283d35e,46,56),(0x376e669e23e3ee8bc6b9da,47,47),(0x25128630deeeadc983b1cb8,48,48),(0x1340c83a70826c0cf4403ba,50,58),(0x1ac7f847d8dc18f97f1285e,51,58),(0x2a919ea0166a8d5093e00a0,51,59)]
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
theorem conclusion : AffineWireTree.Solves t2591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2591

namespace W113Vega13.C08.N2593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4fd045b7c8ce5cdec325e0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x6a0e5441d6874d00786bd0,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,0x2136191bf63231dd19c350,0x21011000011,[.raw 2 0x3f75ff5 12 0x1360201370134012d020b08]⟩,⟨2,0x5050ff07a894330ef6c4f0,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x14c1ba51132bc7467f08e0,0x11021000011,[.raw 2 0x3d7dff5 10 0x13602013b0224020b06]⟩,⟨2,0xc9881c2463ce0f04d7a50,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x1a2597bf313e55c1a48090,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104013702]⟩,⟨2,0x6c36b6ae65f7f9d742f9f0,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x1d34690872279c085cb920,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0xf27bcb7ba0c4c880f0fa0,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b02013c020104]⟩,⟨2,0x4c2bcb3452f00be93161e0,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c0138012d06012c02]⟩,⟨2,0x6f8bd7aeed2afae7076440,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013c0138012d06]⟩,⟨2,0x193ab4c989a4db64633310,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013702]⟩,⟨2,0x595f18d5bb9a525579b40,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13202013d013c01380223020b0a]⟩,⟨2,0xe019712352fe42119b860,0x1001012010011,[.raw 2 0x1f77df5 10 0x13802013c012d012c06]⟩,⟨2,0x3b50b39e6255f502661f60,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020104]⟩,⟨2,0x22c0a931e7849214812a10,0x110110200100,[.raw 2 0x35d7fdf 16 0x13a020b04013d013c0138022302030a]⟩,⟨2,0xc3eeb7767c2f4e6a58b20,0x1101201010011,[.raw 2 0x177ddf5 12 0x13d013c0138020b08013202]⟩,⟨2,0x1cf4a8f64eda6524075d60,0x1101201011011,[.raw 2 0x177dd75 14 0x13d013c0138020b02030a013a02]⟩,⟨2,0x3bc1e0e3b028c6a647d8f0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x120dcc439fe533b6edb90,0x1101210001,[.raw 2 0x3f5ddfd 39 0x7d3d01fa3a03a9397d3602f73501fa3406a02c202b0c2a321d141c4619141808cc1b012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2593.length) := [(0x1b7359136c96d70f15381e0,3,30),(0x12787d8da0743b4ccb9b20,3,41),(0xcea64cc2f457728a2fa3a0,11,31),(0x7946ae0076b1231240440,11,40),(0xca732fe71f473f86492a2,13,43),(0x3d8398742ca51544c7c998,13,48),(0x7106cad3c4eb8ae8129b40,14,14),(0x70e90b2e59060868512620,14,16),(0x1384e6a458a386d77d7d0,14,43),(0x20c4320a9c9d87730492d88,14,48),(0x3bbfc2fac3ea65b77d7240,14,53),(0x27ae64345343402e9bd4260,14,56),(0xf14d8beb9a3c2208e8a1e0,16,16),(0x6f1d1188985e0f7863d540,16,24),(0x3724f88ce8a1c1c09e24e0,16,31),(0x2da656b0c02f9d0db49f08,16,43),(0x3ea8185d400ce4856b3240,16,51),(0x2a5c0a98242e3b2d14c831e,17,48),(0x66a5386e3b649fd75982a0,17,53),(0x12003ff9b1852b75cbe498,18,43),(0x855ef0ae0cdac5d26669c8,18,48),(0x64120587f0c53b6d1a790,19,56),(0x1005deffe1877bf38a0b070,20,45),(0xb7fbcdcb46499f04f900c6,20,48),(0x22e290cb51935d4372e160,21,53),(0x51cd119964e122555b720,22,36),(0x452ef37122c42569ff61f0,22,53),(0x3dda4e6a632a7ce623eea,23,43),(0xf8eecbe233304cc8fd6f60,23,61),(0x10b81ded0d28fffed1a570,24,43),(0x313ad918223d26c5766ee0,24,45),(0x35e9c09747970ed515d440,24,51),(0x386f403fb68b153b84dcd0,24,58),(0x13f3541ec6f0620acf0c6d0,25,61),(0x918a9ba6590cc3382501b0,26,45),(0x11b3f4e57707f4e4177ca10,26,53),(0x387b6e43b4370180ed9fe0,29,36),(0xca6baf22e828ac4eec3560,29,53),(0xab947d01db2954fefbaf10,29,54),(0x3d809a220d67fef0cc5e0,30,54),(0x1b8465fbc5aa286720fe210,30,60),(0x256427a145f70ba5aa6f960,30,61),(0x673137baf0d3a4d30b5780,31,35),(0xb25f9ebdb846def1ca7950,31,45),(0x1459203dc16ac0c5b2b650,31,60),(0x349a423d12ada49376980,32,44),(0x107da96ef182402b889b560,32,53),(0x6b51edc53ea97fe56d660,32,54),(0x20f6ea42976fde37c8080,32,55),(0xfc96f24e1c67bf72c4c20,33,43),(0x39b78ac4e39c0b1b26de0,38,60),(0x4c442aa725199f3f4bc88,38,61),(0x1c194e3b4163329cc359b,40,43),(0xbea26d92ab34df78ec150,41,60),(0x18bbb37779595922d7aad0,42,54),(0x41722595fa2e86b989f0,43,43),(0x20c2353c3bc5e73791548c,43,46),(0x44e2becafbc062861b629f,43,48),(0xf8b502d653a9bbdd53877,43,56),(0x664667ef1b1f8925de20,43,57),(0x1ce04a08dd1e50705008280,44,44),(0xb63933f4fffbd5c664ea78,48,48),(0xd7860d88c03999ee35e249,48,52),(0x655ff5062f7f81ade6a570,48,61),(0x74f312739561f3777d4a88,51,51),(0x6ee44ee9aa2f7ba35a4248,51,58),(0x1a38f06f1adef5256a2beb8,53,59),(0xb63f556f334c02952d0600,54,54),(0x158eb2b2c5fa98e68464938,54,58),(0x11b0a251209eedfe5b73c50,57,57),(0x110a93d17b6c50a1f200d00,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2593

namespace W113Vega13.C08.N2595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5276e6e,0x111021000011,[.raw 2 0x357dff5 32 0x12f02323e233d05352d301e2d1e2c022b46240420041e241816100a0301871b]⟩,⟨2,0x1cfc4bf,0x11021000011,[.raw 2 0x3d7dff5 25 0x13602143e0f3d0f300f2c012b021e081802111010280b2815]⟩,⟨2,0x17f1f03,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x5fb5935,0x1101102111000,[.raw 2 0x175f57f 12 0x12c020c04013d0136013006]⟩,⟨2,0x8160889,0x1100120111100,[.raw 2 0x17df55f 25 0x143e0f3d0f300f2c012b021e081802111010280b2815013602]⟩,⟨2,0x13f67a6,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x1d61a1,0x101102111000,[.raw 2 0x375f57f 15 0x12c02013d01390138012d020c020b]⟩,⟨2,0x3304f20,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0x2da5b37,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1c2d0da,0x121101010001,[.raw 2 0x375ddfd 8 0x137020904012d02]⟩,⟨2,0x729b223,0x110101020001,[.raw 2 0x35ddffd 8 0x13702013b020104]⟩,⟨2,0x5358fe7,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e0222040139020b020306]⟩,⟨2,0x44ae9f,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xb059f1c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x292ea9b,0x1020010101110,[.raw 2 0x1ff7757 8 0x12d020137020904]⟩,⟨2,0x1ac573a,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2595.length) := [(0x1ab835,0,0),(0x357676,0,1),(0x357296,0,2),(0x35720c,0,3),(0x356ede,0,4),(0x357069,0,5),(0x35746e,0,6),(0x3572e0,0,7),(0x356f5d,0,8),(0x35734a,0,9),(0x3572a7,0,10),(0x3575a8,0,11),(0x3578a0,0,12),(0x1abc95,1,1),(0x357ab2,1,2),(0x356ef5,1,3),(0x356e96,1,4),(0x356cd3,1,5),(0x35706a,1,6),(0x357346,1,7),(0x356a6a,1,8),(0x356dd7,1,9),(0x35725b,1,10),(0x3572ea,1,11),(0x357792,1,12),(0x1ab9d2,2,2),(0x356ef8,2,3),(0x357430,2,4),(0x356d72,2,5),(0x3574b6,2,6),(0x3570d4,2,7),(0x356be5,2,8),(0x357577,2,9),(0x356dc3,2,10),(0x3576e7,2,11),(0x3579cc,2,12),(0x1ab9e1,3,3),(0x3574de,3,4),(0x3570f0,3,5),(0x357356,3,6),(0x356eca,3,7),(0x3572a8,3,8),(0x35714d,3,9),(0x357108,3,10),(0x76e1b2e2,3,11),(0x357184,3,12),(0xc0195bf,3,16),(0x167fc053,3,29),(0x48096974,3,36),(0x2830041,3,43),(0x1ab60d,4,4),(0x35733d,4,5),(0x357170,4,6),(0x3572f8,4,7),(0x35741d,4,8),(0x35704a,4,9),(0x35758b,4,10),(0x35728a,4,11),(0x356ff0,4,12),(0x1abaa2,5,5),(0x356e4f,5,6),(0x357386,5,7),(0x357712,5,8),(0x35726c,5,9),(0x3570b8,5,10),(0x356d0c,5,11),(0x356959,5,12),(0x1ab9aa,6,6),(0x356e92,6,7),(0x3570d3,6,8),(0x356cb8,6,9),(0x357463,6,10),(0x357148,6,11),(0x3571b8,6,12),(0x1ab96c,7,7),(0x356f9d,7,8),(0x35737b,7,9),(0x356fd3,7,10),(0x356feb,7,11),(0x3570ca,7,12),(0x1aba19,8,8),(0x3574c8,8,9),(0x35706b,8,10),(0x356e45,8,11),(0x356c9a,8,12),(0x1ab713,9,9),(0x3572d4,9,10),(0x356d0c,9,11),(0x3567e3,9,12),(0x7facccc1,9,48),(0x1ab7b6,10,10),(0x357255,10,11),(0x357629,10,12),(0x1abbf9,11,11),(0x35751d,11,12),(0xe89e64d,11,29),(0x6e40633b,11,36),(0x8bd9f33c,11,48),(0x43d0151b,11,62),(0x1abbbe,12,12),(0x6a2e3327,12,35),(0x71be6bc,12,43),(0x25896519,12,44),(0xb9ba936a,12,45),(0x5be205ab,12,48),(0xcc4791bb,12,54),(0x32d361,13,43),(0x660727a,13,48),(0x22dde8a4,14,54),(0x1f531f3d,16,36),(0x1977ead,16,43),(0x11f69fc9,16,45),(0xe24b8b1,16,48),(0x17b21292,16,61),(0x3c1347,18,43),(0x35bbe79,18,62),(0x86a2c51,19,48),(0x63dd964,19,62),(0x2a17fe,22,43),(0x1d4067b1,24,48),(0x524b14b,24,53),(0x7fe418b,29,35),(0x2d246718,29,36),(0x4b288c,29,43),(0x20e1be8,29,44),(0x18aa2e17,29,45),(0x1b863409,29,48),(0x342bee8b,29,61),(0x72bb4e,29,62),(0x2f05e788,34,48),(0x2cd4bf20,34,54),(0x1e2414ad,34,62),(0x17adccb,35,43),(0x114b2a67,35,51),(0xaf88074a,36,45),(0x3f0c15df,36,52),(0x8a47a54,36,59),(0x5f30b,40,43),(0x25007c,43,43),(0x3bc0fd0,43,46),(0xbb3d4f,43,47),(0x837c7c,43,55),(0x194ed166,44,48),(0x1765529,44,51),(0xcc6f9a2,44,53),(0x3eea87a1,44,62),(0x7c11dfbe,45,51),(0x1bd87e90,46,47),(0xa20280f,46,54),(0x151553a2,47,54),(0xd92ab51,48,56),(0x193bad38,48,62),(0x3592269f,51,62),(0x18d82ba4,53,59),(0x1dfac600,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50576,![2,1,13,16,6,-40,9,15,23,-23,3,11,-2]),(81548,![10,-23,25,7,-30,12,-31,3,-9,-37,40,-31,-28]),(0xd9c23,![14,26,35,0,2,-40,25,-13,-21,-12,-2,23,35]),(0x8a4f1,![11,-6,33,3,-17,-17,-20,14,22,-40,19,2,-32]),(0x8abcb,![10,32,8,-40,-18,13,-19,19,-23,0,5,-33,9]),(0x59448,![3,-33,40,-3,-8,6,0,8,-11,21,-38,-5,-4]),(0x1addc,![1,14,40,-21,-1,3,-25,25,-9,34,-40,6,-26]),(0xa8593,![22,40,17,-3,-4,-22,-6,8,-28,-20,8,28,40]),(0x7269a,![3,-12,20,3,-12,-9,-35,18,20,-40,28,5,-30]),(0x679199,![3,16,0,-10,-11,-1,1,5,-10,0,12,-40,-3])]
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
theorem conclusion : AffineWireTree.Solves t2595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2595

namespace W113Vega13.C08.N2597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x432ae3beef9dd675e8,0x21011000011,[.raw 2 0x3f75ff5 13 0x13602193e012b0126320c1909]⟩,⟨2,0x100851616656936750,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0xe2bc6a92309781650,0x11021000011,[.raw 2 0x3d7dff5 10 0x13602013b0224020b06]⟩,⟨2,0x2fde12c58475e14850,0x11012000011,[.raw 2 0x3d77ff5 12 0x13602013d0130012c020c08]⟩,⟨2,0x30d5c1042853144be0,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x142f95f77ce4dd8420,0x1001010121110,[.raw 2 0x1f77757 10 0x13b0130012f06013702]⟩,⟨2,0xda03ae5241c50e8b8,0x1101102111000,[.raw 2 0x175f57f 12 0x12c020c04013d0136013006]⟩,⟨2,0x3ae8cdf746d4601130,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013d0130012e06]⟩,⟨2,0xf2419393d1576c690,0x1100120111100,[.raw 2 0x17df55f 10 0x13b0224020b06013602]⟩,⟨2,0x1e2c6e55e7d3ff5b08,0x1120100111100,[.raw 2 0x17df55f 13 0x193e012b0126320c1909013602]⟩,⟨2,0x12b842b8467cef64c8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e02013d0130012c06]⟩,⟨2,0x16be00d366b87ec5a8,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13d0130012e06012c02]⟩,⟨2,0x4bb12cee3682898e8,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x18815ff1f2fa007098,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1a8ffb61e41f0b0350,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13402013d0130012f06]⟩,⟨2,0x225e9fe1c55866aab0,0x1121101010001,[.raw 2 0x175ddfd 14 0x1370134012f020c08013f020304]⟩,⟨2,0x21a7d0d555806438,0x1021010101110,[.raw 2 0x1f77757 10 0x134012f012d06013702]⟩,⟨2,0x4d4e9dea463bb57778,0x101101211001,[.raw 2 0x375dd7d 27 0x7d3302ac2c062b012a3c1f3c1c0a1a32130a1203c213013f020c04]⟩,⟨2,0x5ad96c06b5b7005938,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x7e1379116e1566360,0x1020010101110,[.raw 2 0x1ff7757 10 0x12d0201370134012f06]⟩,⟨2,0x4427a1284c77d2e80,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0x262396118cef70298,0x1101021011011,[.raw 2 0x177dd75 10 0x138020b020306013a02]⟩,⟨2,0x24bfdbe0c099ddbb20,0x20010101110,[.raw 2 0x3ff7757 14 0x13f02030401370134012f020c08]⟩,⟨2,0x2d2470260b65437a8,0x10120100100,[.raw 2 0x3ddf7df 10 0x13a020138020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2597.length) := [(0x4f9879fd320b22e330,3,15),(0x44af38093b88f754510,3,16),(0x14c9238dfde3102d7f0,3,20),(0x279a766341f276e9c0,3,29),(0x175d442c726201a608,3,40),(0x1b5c6e7ac3eb34ade0,3,41),(0x81d8c7f2e3b9222b0,3,42),(0x12fc61cca9fc7e16ff0,12,14),(0xe5bd3a9b733273f310,12,33),(0xcbf20ee835bf6d706,13,43),(0x1174394654811e6e20,14,14),(0x1516ca9a800b191e70,14,46),(0x1cffbb4f5d5a55e7908,14,56),(0x1295b866eab0179c170,15,36),(0xe3b83cef4565131870,16,16),(0x1a8a1be0699ca92620,16,24),(0x1a859e94d7344a9460,16,31),(0x17ee62c28058a4415a,16,43),(0x15cad3b660fe257b770,16,56),(0x3f38bd74de5c3d1190,16,63),(0x10c5047d2c4839f8ae8,17,48),(0x825c3e0a99a6d139d8,18,48),(0x87c07c4f33b48efde0,20,36),(0x1a76350472b778b7f90,20,56),(0x33a8ea1d5f01164b708,20,63),(0x1c66fc15e82248bdf0,24,24),(0x51082a85a09a01da58,24,53),(0x100f49a82fed630050,24,63),(0x5494f45cf463e4b42,25,43),(0x868089ee190f3dd8c,26,43),(0x2537b0da6265b1d4ba0,29,36),(0x6db3f261663c232e0,29,45),(0x4c68b23c20d27220b8,29,48),(0x1ff1c4939b2b43c800,29,53),(0x19e14178df71291cff0,29,56),(0xd51ef8b4daab9b2a30,29,61),(0x8a60de85d7f13110f0,29,63),(0x5d5ec9677cf1c990a,30,43),(0x4fef6484bb53bd98a,31,43),(0x210e13ab92db5a97c0,31,62),(0x29ab2548576d66daa8,32,62),(0x9849aa1e7c6d10880,33,48),(0x66ba3303d285360998,33,60),(0x10db560e4d291f8210,36,38),(0x10f9959223bce2bc67,39,43),(0x1c962a78cd765fd3c,40,43),(0x556626b203551abc0,40,54),(0x86af512cec1b1d900,42,54),(0xa3179c68fa05886fc,42,63),(0xbf261ddc20b07ecf,43,43),(0x1b914b089097b57156,43,45),(0x16a5592d4a09d959f,43,54),(0x1e8c95ccdd9250354d,43,56),(0x237684a79bc638c0174,44,44),(0xcd63c02db36e204964,45,60),(0xbdb340165d2e251824,48,48),(0x185126dcd67362fa85c,48,52),(0x54e13521c37ccd8a44,51,56),(0xba513591733f6dd00,51,63),(0x183bad6795824bdb418,52,53),(0x15f55a2b4cd24881338,52,56),(0xbc9fdcd04c3c10006c,53,53),(0x1af78dd4b73ed3a5c88,55,62),(0xe56f0aa7d040273900,56,62),(0x66859cb59b087b4f8,57,60),(0x9058cbf3147b1b0ca0,57,62),(0x3e9f927f3bfeabdb6c,60,61),(0x1f8eb61a6a92295f3bc,61,62)]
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
theorem conclusion : AffineWireTree.Solves t2597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2597

namespace W113Vega13.C08.N2598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3059878a8f94f9591fa334,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0xf524be281456ebb5ba448,0x11021000011,[.raw 2 0x3d7dff5 10 0x13602013b0224020b06]⟩,⟨2,0x1c7112460cd18fde7d5190,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x3c962a15c2258a23b18e68,0x1120100111100,[.raw 2 0x17df55f 13 0x193e012b0126320c1909013602]⟩,⟨2,0x456a7c4ee02eb09a89a9c,0x1101102111000,[.raw 2 0x175f57f 12 0x12c020c04013d0136013006]⟩,⟨2,0x12137f49771e11757ec4bc,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0xbded86e759e00c6f98ad8,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x15ed552c5d06ea27387a08,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x13983243f1f75db7bbda58,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13402013d0130012f06]⟩,⟨2,0x154a20718d336df1c55cb8,0x10012000111,[.raw 2 0x3df7fd5 12 0x13d0136013006012c020c04]⟩,⟨2,0x33ad8afdc8a4ccfd23d38,0x110011000211,[.raw 2 0x35f5ff5 10 0x13d0130012f06013402]⟩,⟨2,0x6a4de4ff0add4eb96cac,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13d0130012e06012c02]⟩,⟨2,0x13efd217fd967a76f4be20,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013d0130012e06]⟩,⟨2,0x12f4eb3030ef3ca17dcd34,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13a02013f0130012f022308]⟩,⟨2,0x40c9ead8c67e01959145c,0x1101021011011,[.raw 2 0x177dd75 10 0x138020b020306013a02]⟩,⟨2,0x1e3458b713fcc251dee67c,0x110110200100,[.raw 2 0x35d7fdf 14 0x13a020b04013f01360130022308]⟩,⟨2,0x4c00eccf3c14791090938,0x120101010001,[.raw 2 0x37dddfd 10 0x137020134012f012d06]⟩,⟨2,0xe3e8d5f10e6a02f4d7240,0x110101010002,[.raw 2 0x35dddff 10 0x1370201330130012f06]⟩,⟨2,0x35fc26e1865d622d51588,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13a0130012f06013f022304]⟩,⟨2,0x22e5e241be82db977a4d0c,0x1101201011001,[.raw 2 0x177dd7d 10 0x13f02013a0130012f06]⟩,⟨2,0xb332c6ad23b8b0237080,0x10120100100,[.raw 2 0x3ddf7df 10 0x13a020138020b020306]⟩,⟨2,0x1bc4e4e7e19420c640fbdc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xce102ca2528dbdc2e9008,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2598.length) := [(0xc13eb00d16e40fd47588b0,3,16),(0x31a7f9c8d2e232dfbc54b8,3,24),(0x337ac32cf4e2ff0c41c90,11,14),(0x82bcc2e950b35164c9d2e0,12,31),(0x1b2922334da3cc2d2c5360,12,33),(0x175bc3fbf4819e161ac7944,12,61),(0x10b4124ca593433b5bcb30,13,63),(0x25393b1556acf921c7cf28,14,14),(0x901ef33bc2fdbb17007a6,14,43),(0x2e30548983b482ed5815bc,14,56),(0x24e823ce28be5526ebf74c,14,61),(0xcf52a699db46cdfc8350,15,43),(0x2fe5f921f65905b948cf08,16,16),(0x119772acad246d066de9f0,16,43),(0x945fe38a593c926a60841c,16,45),(0x13664afcb242f7645aaa020,17,48),(0xe7103ee8d136075388387c,17,53),(0x2c7441679f9c79ba07adb4,17,63),(0x99311354d6a3b198e535e8,19,48),(0x3517d59863db6fef84f84c,20,54),(0x8f06c2658b780a37633654,22,48),(0x761497925b9fb188eff0e,23,43),(0x17fa322f9ff9edb91cb038,24,24),(0x6e617c3c9e23cd13c7f184,24,45),(0x4ac9cd5c05f50189eb7ad0,24,62),(0x51bf42b36b7487b38e5a,25,43),(0x22076ee4f7b282f20a859c,25,48),(0x27b8ea1b3934049cdffdec,28,48),(0x13bff5b67f8cc3ca26c6580,29,36),(0x7a50d78b1bdac9fe70735c,29,44),(0x5af11fa063f174ecfdc60,29,56),(0x6353af696ada489249e6a8,29,61),(0x712fa310846b298ba59b70,30,62),(0x22cd21b3d464274cbd968,31,43),(0x2244867e922bc8834ef910,31,62),(0x6cc10951f7b8facfd07650,32,36),(0xbdf3a80e46155fa18a3670,35,63),(0x1a340d0104551aedab42aa4,36,45),(0xe84373cf15339a843565e8,36,59),(0x20052518036c9f2df7e74b4,36,62),(0x109dc486ff42932ad4518,40,43),(0x99e323423476ab3ccf1be,42,54),(0x813d43d66aa30fab2ba6,43,43),(0x74099dae5cf1dae99623a,43,45),(0xa5c13188d964658bae178,43,48),(0x5ffddc156c30b9a66bf43,43,53),(0x10917cfec0d9abba05b47d,43,56),(0xcee5b1c6936fa48caddc,43,63),(0x1f969ab40963806d46bbf8,44,44),(0x669cf3878aa25d74573d66,44,53),(0x7a31f806797ada392222e,44,63),(0x1dcee0fbb9e26e38917c28e,45,46),(0xd6159092461f9e5ddad886,46,54),(0x99d7472813fe9815e4bb50,48,52),(0xa4ba09f9cb06c9d0f947b8,50,58),(0xa217e1663ffe558809d170,51,53),(0x37a2db3a9f0dcd84d97ee0,52,53),(0x68a205aaa59752e8d2cf8e,53,54),(0x71ad67887cedd2283d378,53,59),(0x27852bbe606b41c2be7240,54,54),(0xb1bac7064948da5ec47e26,54,57),(0x8d091837b0bafee178f528,54,58),(0xc1f4a57142692e655b301c,56,62),(0x4c14623ff1442c13ae97ce,57,57),(0x297c6f458c8083b9c1c3f8,58,58),(0x170f724de8e2a78126a306,58,62),(0x278e5b3f11292d8424606c,60,61),(0x20dfad3204e2315447b85d6,61,62),(0x357d64c1968a2c17035740,63,63)]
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
theorem conclusion : AffineWireTree.Solves t2598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2598

namespace W113Vega13.C08.N2599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e7f53b6c01ba2fab81c,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x22005614454323a4b8b0,0x121011000011,[.raw 2 0x3775ff5 10 0x12f0201370134012d06]⟩,⟨2,0xabe6081d7fd89420fe0,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x1f62b45879b521746a60,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1ae2c82b592e67d4c288,0x1120100111100,[.raw 2 0x17df55f 12 0x1370134012d020b08013602]⟩,⟨2,0x7c4979ea1c4e7199920,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x121e6ec692ec80d96754,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x25ba1a3e2d3547b8d2c4,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020104]⟩,⟨2,0x77d21f4949ba88504f8,0x1101201010011,[.raw 2 0x177ddf5 12 0x13b01380134020b08013202]⟩,⟨2,0x8f451c08e31aad109ec,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013202]⟩,⟨2,0x23c3c61c9b45fe8704d4,0x1001200111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x25fdec3d79a5736a0ed4,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x1dfc3439816e5c93ffc,0x1101201011011,[.raw 2 0x177dd75 14 0x13b01380134020b02030a013a02]⟩,⟨2,0x139d6846b2418f14ff40,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xe8a6eda3cbd2ab32d3c,0x120101000011,[.raw 2 0x37ddff5 13 0x13b02192d012b012632091909]⟩,⟨2,0x54a7ecb5e81afa7f958,0x110101000012,[.raw 2 0x35ddff7 26 0x13b0203a9331b2b052a05281b26321f02c01a3216321109c913]⟩,⟨2,0x1622a5092b37280ef1c,0x110101001012,[.raw 2 0x35ddf77 23 0x13b0203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x131d5a6c73a700f140c,0x101201111000,[.raw 2 0x377d57f 21 0x12c02233b0539052e0f2d012b10180410080e1911]⟩,⟨2,0xafe1f362c8cc7aac470,0x1010210000111,[.raw 2 0x1df7fd5 21 0x233b0539052e0f2d012b10180410080e1911012c02]⟩,⟨2,0x24b242a4901bc98c1210,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x18628920bad3c113ab2c,0x10210100100,[.raw 2 0x3df77df 14 0x13a02013b01380134020b02030a]⟩,⟨2,0x668169af07858c9dc,0x110210100100,[.raw 2 0x35f77df 14 0x13a020b04013b01380134020308]⟩,⟨2,0x99bf4e599d95529d554,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2599.length) := [(0x36a4f5bca20179748cb8,3,15),(0x97e8e278d09471c2f58,3,38),(0x3d0f5b738a2d9e9afbc,11,40),(0x563b7a0bf3e91238b50,13,43),(0x1b1ed9845fe40531acf0,13,48),(0xeea710ec698b11ae328,13,56),(0xaab457747a265b4280c,14,14),(0x1978fcd8678a6341d8d8,14,22),(0xbc7381dff2def345a18,14,25),(0x96b5f50ae2fdbcab7b8,14,26),(0x360b99ba16d5a0e4e3c,14,43),(0x72fce03c6665fd4e9598,14,45),(0x28059b4123861eaf66f4,14,48),(0x305da8246ec8bd507068,14,51),(0x2217c1f21ac684bef34,15,43),(0x4bfbd87af34ae6d41da8,16,16),(0x940ed6b4c68f3981e80,16,31),(0x1014b2b80ad5198beb68,16,43),(0x1302bd393275579e2c48,16,45),(0x7c9185b0cdd143c6e694,17,17),(0x63688e306897301948,17,43),(0x8d7460734ff278763a3c,17,48),(0x94724f7d72a6f82bfe54,17,56),(0x64817a27e69adb9d0bc,18,43),(0x20801ab8f3c19d2decc4,18,45),(0x44ff459dc83701e81750,18,48),(0x9b1f235b466f7b20980,20,31),(0x1ba26f8757157dc4bdc0,21,59),(0x5f37e13234bfd4832fac,22,45),(0xf3cfeb904e7b9c16020,22,53),(0x896e339b7117d55b7b04,22,56),(0x8231170ef0cd0188f98,23,43),(0x7ac9f72924690eb93254,23,45),(0x1371fca43257a64cb368,24,32),(0xe509dee95092cedb5d94,24,58),(0x198c570ff41028495b4,25,43),(0x34362e9f6992d1ce3a50,26,45),(0x5612510d910b51c8373c,26,53),(0xfe44f11f7fe68dd7218c,27,59),(0x69612f12edd91cb8048,29,30),(0x86890728bada035b4c6c,29,53),(0xe4e01f8100302e735e28,29,56),(0xbbcb8151620b08f54e0,30,59),(0x33091f87c19a20a5e9e8,31,34),(0x4f79b389a40fe985f2c,31,45),(0x3c7f41d813f31c62a360,31,52),(0x284ec518557a27419ad8,32,51),(0xdc23435d9498a1f8f0d8,32,59),(0x6e6f1e2b1c3d81b0ea0,33,43),(0xba6c64bdf697797bcfb8,33,45),(0x921f4ef168bb850edddc,33,59),(0x1018a25d598297bb5bd4,35,42),(0x21a4533aeab536da55a,38,44),(0x6d49f6a168eb48190f0,38,54),(0x9b170d971f4095b43d8,38,59),(0x29b21521c72135af7be,40,48),(0xa9ce264aa028a75f9fc,42,45),(0x1a6a7be61e11a270bc,43,43),(0x52175f8d4177250f8a,43,45),(0x53706dc60c80d8aeec2,43,48),(0x46ba13fbad28c4309d2d,44,44),(0xe8e708665813f820b572,45,48),(0x3aaaf409e57bfe298c52,46,48),(0x270ca9172366c101b0b9,47,47),(0x3053c75c8c688cf56ae4,48,48),(0x361c944d2b3911affe8e,48,56),(0x4fbf16993e3a380f2606,50,58),(0x153418e56a6e438a6052,52,53),(0x6f374e7afc1ab2204638,54,58)]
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
theorem conclusion : AffineWireTree.Solves t2599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2599

namespace W113Vega13.C08.N2601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4e5a606d8f28db116d54,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x2cf1b6492ad94e439ba6,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x2451eddc1e278393338,0x21011000011,[.raw 2 0x3f75ff5 24 0x1360202ac38029330062b05280626320e3c0d320c02ac11]⟩,⟨2,0x24428585ba061f20ee0e,0x1100100111120,[.raw 2 0x17df55f 8 0x130020b04013602]⟩,⟨2,0x5c22287f7ed4d1b2fac0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x566e9c48ba18314bbcb8,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12e020a3932380a30012b142310200a1d021a0e1806100a0d4b17]⟩,⟨2,0x119ffbea6beee6d64e66,0x120100111100,[.raw 2 0x37df55f 27 0xa3932380a30012b142310200a1d021a0e1806100a0d4b17012e02]⟩,⟨2,0x2cae1039d2ad1e3cfdf8,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x14c53e8cbf17b3a96936,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xda3bf84d72a60fef2de,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x9adfe5a0cefd20f35a96,0x110010001112,[.raw 2 0x35f7f57 21 0x139020f3714350f340a30041d0217021502131e11]⟩,⟨2,0x3acd3857af51ebc240a,0x1101011210001,[.raw 2 0x1775dfd 31 0x7d3901af350c2b052a05280c2601aa19321107b60b04d81301380136013006]⟩,⟨2,0x19d50f3847ed19ede34a,0x120100101100,[.raw 2 0x37df75f 23 0x1380219361930322e022b02260a210a190a14140d6413]⟩,⟨2,0x7091daa8400ac3145788,0x110100201100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x494cb4fb0b43a469ddc,0x110101010002,[.raw 2 0x35dddff 10 0x1370201330130012f06]⟩,⟨2,0x1485c4fd164480fc164c,0x10100201110,[.raw 2 0x3ddff57 31 0x13801360130067d3901af350c2b052a05280c2601aa19321107b60b04d813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2601.length) := [(0xa33faef4efb0a0b8e6c,3,13),(0x6c864874817f0780d7f4,3,38),(0x1d8512bee4fa6b034fb2,3,43),(0x3c7a2506a49de87ed56c,13,29),(0x44c8edc1be4ae206ac7c,13,46),(0x3395cb24158f65c472a6,13,57),(0x63a5206ddbe20b2e580,14,16),(0x4937fb07f6d92e6232c,14,29),(0x28dcd32dd120b91d1b34,14,46),(0x5a31ed56f6313d25e1aa,14,48),(0xd35ae7320c729c229b2,14,56),(0x84ffa292d805a248a1f4,14,57),(0x84d93c3d7de0b36cabf8,16,24),(0x19312baa62f8c9578556,16,43),(0x5b88c2f2bf1a1c8ccdac,17,17),(0x13782391e4234ab56264,17,18),(0x4ed5bb1d2d3cec671b2,19,42),(0x3358c861fe772dd58f8c,19,53),(0x24d8a84a1a18babc88b50,20,36),(0x352a0b69a14129ac9e8e,20,57),(0x53241434ffb67bea6770,22,36),(0x2ac17b0f93aa361d5a16,22,53),(0x19a9a6a62ec9ca0c5ed88,22,57),(0x8d272dbb9f11da65038c,24,24),(0x71359e11adbedbe4e780,24,25),(0x5f9b6c6e7a420dc78ea,24,43),(0x4550908166cda8bb3c4c,24,53),(0x71dfeba30cf0081e3576,24,54),(0x3bedb3fa1046132a19f8,25,29),(0x9c2349b5a2ff3b618c2,25,44),(0xf264cadaed545a4fe5cc,25,48),(0x91ad690244c60dd18e6e,25,53),(0x1aa04cba8aeae3c51c9d6,25,54),(0x68ecc03bd60f043afb70,25,56),(0xd0eaa5dc15839be5c370,26,36),(0xef33444da879a05777f0,26,48),(0x8db5577f265ecb5f7a3e,27,54),(0xdbd35d1e9033ae00b570,28,36),(0x455e31c00d70f911bacc,29,30),(0x7a071427176822256ff8,29,36),(0x28256619f194e470944,29,42),(0x1cafa5eb995316e74c2a,29,55),(0x3bde27d0b1f2af00210,30,44),(0x1d698af57a3ba64df8696,30,48),(0x22528f5910a00c73b03b4,30,56),(0xd13af7f1885ea93b88d8,31,48),(0x717b8ca6f8014d372834,31,56),(0x11717d66b03347658a42a,31,57),(0xafd55a089b6c7f9fa474,32,36),(0x1b5a8ea20096c30446,32,44),(0x63fd47c4e655491687ce,33,57),(0x2fa31dd3bdc016c1c0de,36,38),(0x27545d811d74acf937fe,36,41),(0x91cd6008d145724ed58,36,42),(0x72a3948c1060786dc930,36,43),(0x1ee2d6e5d19a411fed50,38,48),(0x41ddf57e38652f8c5383,38,54),(0x3181092244d956d275a6,38,56),(0x2724c8f0c1edee697825,38,57),(0xab23a172cc6613f7,40,43),(0x81676329debeb5bc309,41,54),(0x11066564187cb0d657f1,42,48),(0x1f530480f8d707629a2,42,53),(0x18874d127239a54e2690,42,54),(0x2a3d6d4abcc613404dd,42,56),(0x1f0d9ad63817ef885b1,43,43),(0x39fd36d45d3281c0873c,43,44),(0x18a0f7461d1f6aa3caa8,43,45),(0x243dd077637185f3847e,43,54),(0xa385e105c29a84ab387,43,56),(0x21f29a21f61ca591510d0,45,46),(0x175a7980be3da3c127430,50,54),(0x658ec8a9e760e037bd7b,53,53),(0x656bb4ad2924a68bfd63,54,54),(0x25370cca4683d0f5a334,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2601

namespace W113Vega13.C08.N2605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x28a6b56a516e2809f03ec94,0x21011000011,[.raw 2 0x3f75ff5 24 0x1360202ac38029330062b05280626320e3c0d320c02ac11]⟩,⟨2,0x4da64baac2bda46021b154,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602013b0138013406]⟩,⟨2,0xe7965bc02bfd04b885ab94,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x36aa8be430788e305397336,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x41cc438e57dec997f0bf96,0x1102100111100,[.raw 2 0x17df55f 10 0x13b0138013406013602]⟩,⟨2,0x1a43f12eb9c222275079778,0x1120100111100,[.raw 2 0x17df55f 24 0x2ac38029330062b05280626320e3c0d320c02ac11013602]⟩,⟨2,0xbf152b01955e7e0249ec22,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x1c0ea48d24c4572e0bda18,0x10211000011,[.raw 2 0x3df5ff5 12 0x136022404013b0138013406]⟩,⟨2,0xaaaa2f94044f04c27f3b26,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12e02323a019b3805341930032b1e201c1d08160811260f0c0d01fa17]⟩,⟨2,0xf8327495a02ade1b176a16,0x110101020001,[.raw 2 0x35ddffd 13 0x13702013b013a0134012d0209]⟩,⟨2,0x138ccb0caad314b1b16082,0x1001010121110,[.raw 2 0x1f77757 13 0x13b013a0134012d0209013702]⟩,⟨2,0x15d9e37b485f49adfce5198,0x110010201111,[.raw 2 0x35f7f55 31 0x323c02933801e12f0b2b012a02ac23321f281e6e1a46100a0e03c217013902]⟩,⟨2,0x554da6adae591627fc2bbe,0x1101021010011,[.raw 2 0x177ddf5 6 0x13b02013202]⟩,⟨2,0x6f4f78604891d707cb4968,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013802]⟩,⟨2,0x421b34db0f34dc77ddd132,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2605.length) := [(0x757ffec2ede8d02e2009cf2,13,60),(0xf43488c972ebf80435e694,14,14),(0x7f51a8ceadc7c15700b438,14,19),(0x18f0420b85d958fee9d205e,14,47),(0x257fb07e46553aed8b0f32a,14,51),(0x1dc7c3e07fb18d1a78f34,14,53),(0xb0b16bfd486ad804fe1efa,15,48),(0x1e89fc22b5f1bf29c129342,15,60),(0x5d1a3a588f830c20eb1ac40,16,16),(0x13a5ff9ad0e2c228a7ee14e,16,43),(0xa2e86263df3f3985c02048c,16,58),(0x61fcdd5b5a595781b1f764,17,17),(0x248101cdcde9e11be42acc,17,18),(0xcf0ab2795b55d12d5ec0a26,17,48),(0x6e6f4fe962d3f520c04852,17,60),(0x19e5efee4c2994cb95c7a30,18,32),(0x176f3f2647a3636da6c6194,19,58),(0x4720e67e2542bd56da6cfca,19,59),(0xaa1e5d0bbc08074aee67198,20,36),(0x5e0ebe241d0e7189a1c0a,20,43),(0x125aca383423b04e3eddb36,20,53),(0xea01ab743a67e47fc5d7b4,20,58),(0x8aa7bdad54e053417b28bda,21,48),(0x2f08d7a61fa2d10ec22174a,21,53),(0x3b5c433f90db1f098d27448,22,60),(0x1b0a5508425de80462e1c,23,43),(0x21b2b7ddc96b56538ede13a,23,48),(0x1dfcaf92906f3d076f528e0,24,24),(0x49226ad32a87b0da743531c,24,36),(0x2c480a40bbc0273ae6f162,24,43),(0x52b78e454e7023fb726c7ea,24,44),(0x50cb821a8e1d3845eb05c76,24,54),(0x32f0f62115c0f30fc691ef8,24,58),(0x73304d608a6accc932a80fc,25,56),(0x1068422521f62867ddfffd6,26,48),(0x5ebb577ae7c7238c3b27a48,26,53),(0x33bd0a9d6fe79794039f26c,26,60),(0x574e68dd92690fa632e997e,27,54),(0x26b5ea0eb3d25686ff50e0,28,43),(0x5392079af1117e8e356c65c,29,30),(0x293252fc49ea749671b134,29,43),(0x17e66a74fc1a48a5a68840e,29,53),(0x411e710d7695c50241c3954,29,58),(0x2c5b5e1908d88a5d2337e20,29,59),(0x1bc560b495c9f4c78748514,30,56),(0x116ec42f153ba897e577aa8,31,34),(0xa2d8c4fef6623db20f6a828,31,48),(0x492ba06a4dae77843ced3ec,31,51),(0x72d134cad8bfa4cc1b5f092,31,56),(0x2fc96beae5d8798a15add82,32,48),(0x16134a3e2d8716b1fc4cdc6,32,53),(0xbffaa8a650388183db1e28,32,56),(0x6b1a6eddd4a9b50416383ea,32,60),(0x441edeb7577f54734e6564,33,43),(0x96e4923c3b022b2031b15e,33,53),(0x5c883724dbb5bb3c48d2494,33,56),(0x1c6785a2aded1802e480b1a,33,60),(0x5189bbb459cc40484d3d94,36,38),(0x10ea6d717123f98af6c64,36,40),(0x5787c92b4e0d3c37fed146,38,48),(0x5c7f74d1a24a93931bbf9e,38,53),(0x166bd2185194bbed3daf97c,38,56),(0x17abbff1264c7de5bdcb8b,38,60),(0x1db47c25bbb39169a528c,40,43),(0x9f84877d6aadd5c066f8c,41,43),(0x9ee9fb5c6b555c4d4e73b6,41,54),(0x24bbcd4e195857f9c8f294,41,60),(0x61e390477436c41bb8d74,42,53),(0x10e1ca67b51a588216fd5c7,42,56),(0x3d0d22325cbafe010d79a5,42,60),(0x97ac15241f68076e34961,43,43),(0x359f62177d1425d0c896ed,43,44),(0x1190e982bd12d624122eff,43,48),(0x43e5111485ff1de6f69bcc,43,58),(0x577a141d3fa5ed4236a546c,46,58),(0xb0d15bc7485c8019fd9bcc1,47,47),(0x606cec11922652e5ca71413,51,58)]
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
theorem conclusion : AffineWireTree.Solves t2605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2605

namespace W113Vega13.C08.N2609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,88623,0x21011000011,[.raw 2 0x3f75ff5 24 0x1360202ac38029330062b05280626320e3c0d320c02ac11]⟩,⟨2,0x29646,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,73782,0x11021000011,[.raw 2 0x3d7dff5 10 0x13602013d0224020b06]⟩,⟨2,42612,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404012f02]⟩,⟨2,99306,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,16723,0x1120100111100,[.raw 2 0x17df55f 24 0x2ac38029330062b05280626320e3c0d320c02ac11013602]⟩,⟨2,0x28ed1,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304013f02]⟩,⟨2,86144,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902013f020304]⟩,⟨2,0x19a79,0x110101020011,[.raw 2 0x35ddff5 10 0x1370130012f06013d02]⟩,⟨2,0x18b77,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,49315,0x1101021010011,[.raw 2 0x177ddf5 6 0x13b02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2609.length) := [(2306,0,0),(3112,0,1),(3054,0,2),(3802,0,3),(4256,0,4),(3518,0,5),(3539,0,6),(3677,0,7),(3279,0,8),(3140,0,9),(3648,0,10),(3135,0,11),(3916,0,12),(1756,1,1),(3300,1,2),(4150,1,3),(3634,1,4),(3826,1,5),(4299,1,6),(3039,1,7),(4055,1,8),(4338,1,9),(3568,1,10),(3605,1,11),(3130,1,12),(1409,2,2),(4683,2,3),(3610,2,4),(3767,2,5),(4329,2,6),(3543,2,7),(4282,2,8),(3864,2,9),(3824,2,10),(3241,2,11),(3360,2,12),(1436,3,3),(2956,3,4),(3813,3,5),(3001,3,6),(3721,3,7),(2794,3,8),(3273,3,9),(3867,3,10),(4192,3,11),(4472,3,12),(0x959ce,3,16),(0x128e07,3,25),(40200,3,43),(5982,3,48),(0x64345,3,57),(0x770ad,3,60),(0x3fbab,3,62),(2255,4,4),(3416,4,5),(3459,4,6),(3281,4,7),(3460,4,8),(4013,4,9),(3170,4,10),(3811,4,11),(3096,4,12),(1668,5,5),(3623,5,6),(4180,5,7),(3961,5,8),(3147,5,9),(3802,5,10),(3615,5,11),(3836,5,12),(1761,6,6),(3074,6,7),(3170,6,8),(3807,6,9),(3769,6,10),(4428,6,11),(3827,6,12),(0x1ab882,6,56),(2299,7,7),(3545,7,8),(3491,7,9),(3529,7,10),(2994,7,11),(3891,7,12),(1684,8,8),(4278,8,9),(3419,8,10),(4212,8,11),(3375,8,12),(1947,9,9),(3528,9,10),(4229,9,11),(3044,9,12),(1906,10,10),(3551,10,11),(4034,10,12),(1827,11,11),(3031,11,12),(2191,12,12),(0x567d91,12,35),(0x11316a,12,44),(0x1e0928,12,47),(0x3bc54e,12,59),(23908,13,43),(13065,13,54),(0x81597,14,36),(0xba54c,14,54),(0x128aaa,16,36),(38641,16,43),(0xa5b32,16,44),(0x17ab7a,16,45),(72377,16,54),(0xd88c7,17,48),(0x18853,17,56),(88776,21,54),(28120,23,43),(0x737be,24,36),(4909,24,43),(0x9b899,24,48),(0x23eac,24,53),(0x43089,24,56),(0x47120,27,54),(0x323f6d,29,35),(0x276bec,29,36),(0x72d7a,29,45),(0x635ed,29,54),(0x6199e,29,59),(24579,29,63),(11789,30,56),(7255,31,43),(0x78da9,31,48),(0x23b0a,31,56),(4104,33,43),(0x2b07c,35,46),(0x2c026,35,51),(0x2222f,36,36),(77673,36,43),(0x2da31d,36,46),(0x68ddb,36,48),(0x131b5a,36,54),(0x424c7c,36,56),(0x10d022,36,60),(29191,39,43),(73,43,43),(29813,43,45),(72329,43,48),(0x1df8f,44,51),(0x15c752,44,53),(0x180453,45,48),(0x9b907,45,51),(0xfdabc,45,53),(0xd29a9,45,54),(0xc7b87,46,48),(42145,48,48),(0x14d976,48,53),(0x3878a,48,56),(0xe4afc,48,57),(0x4fa63,53,53),(0x1ab4d,53,58),(48726,53,60),(0x148ad5,53,62),(81442,54,55),(0x4f46e,54,60),(0xa3c11,56,59),(0x42602,56,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42,![21,6,40,-4,-18,-18,20,-26,-6,-6,-9,4,10]),(36001,![0,0,3,0,0,-1,-2,4,1,1,-3,0,-3]),(1033,![12,-21,10,-14,-21,37,-25,4,-40,13,-4,-11,17]),(1200,![17,7,9,17,-11,-14,29,-40,-16,-14,15,7,22]),(1623,![5,28,33,-40,-3,-8,-26,7,-17,-11,2,28,12]),(1074,![21,-30,-2,10,-28,26,-23,32,-32,-24,9,-30,40])]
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
theorem conclusion : AffineWireTree.Solves t2609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2609

namespace W113Vega13.C08.N2610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x109d4f39ad3bfe6200ba15a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404012f02]⟩,⟨2,0x7b6e1352dd55c0c1a7dbcc,0x21011000011,[.raw 2 0x3f75ff5 25 0x136024b3f0530032b2020021d021602121e10040f200e5515]⟩,⟨2,0x831b590e77eb83841876f0,0x2100111100,[.raw 2 0x3fdf55f 10 0x13c020304012f020c04]⟩,⟨2,0x17a543bdb6d3505b9749dbe,0x120100111100,[.raw 2 0x37df55f 29 0x323a019b3805341930032b1e201c1d08160811260f0c0d01fa17012e02]⟩,⟨2,0x91e0fca1ab5272fb593026,0x1002100111000,[.raw 2 0x1fdf57f 28 0x13f02143c323a19335f2f012b32230a211420081f201b3a0e01f517]⟩,⟨2,0x1d13331758602400c26edec,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13f0219300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0xca5eae841b4d037f22ec0e,0x1001010210001,[.raw 2 0x1f77dfd 37 0x3a93f03db3e03a935323303a92f242b04290228141a01aa1007e81501380130012f020608]⟩,⟨2,0xd1c5897a625f5786b25a12,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13f02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x2403707385c8de3c1971f6,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0xd1d086adf22a4ecb686e5c,0x1101011020011,[.raw 2 0x1775ff5 33 0x13b0201c83f01c83c643864376436643202ac2d092b0426502132200a14048d19]⟩,⟨2,0x14fb8d064e9b0d27200668,0x1101011010021,[.raw 2 0x1775dfd 10 0x13b0201380136013006]⟩,⟨2,0x1762ec6e0590ce3e1db3e54,0x1001010210011,[.raw 2 0x1f77df5 27 0xf3f053c053a053505300f2f012b06190810040e19150138020604]⟩,⟨2,0x695d8cced99d6acb17d548,0x110211000111,[.raw 2 0x35f5fd5 27 0x19300d2b012a0129012604a624141f781e781b780e04f115013f02]⟩,⟨2,0x17d03442f446620fbe96fe,0x10011200111,[.raw 2 0x3df5fd5 44 0x1c83c01c83806a03604d83504d83003902d392b0c2a01c82301a020039a1e0a1502980e09c91b013f020b04]⟩,⟨2,0x61510fd63a4652821a189e,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013f02]⟩,⟨2,0xcb46191293ac6935aa656,0x110211001011,[.raw 2 0x35f5f75 31 0x12f0224020306233f0f3e283c193914381430012b1e2402180210180e5017]⟩,⟨2,0x34ce77bd3a12e5158bdd94,0x1110211000011,[.raw 2 0x15f5ff5 12 0x12f0224020c06013c020304]⟩,⟨2,0x3e0e1bd21c538886364f3a,0x110101020011,[.raw 2 0x35ddff5 10 0x1370130012f06013d02]⟩,⟨2,0x323aaf1b0253033a645608,0x110121001011,[.raw 2 0x35ddf75 10 0x12f0224020306013e02]⟩,⟨2,0xdfcae9f89b8cfdded77ef8,0x210100101100,[.raw 2 0x3ddf75f 6 0x13802013b02]⟩,⟨2,0x3d88481ace7745db63a440,0x110100201100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x637bace2988ae2517880c8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2268674d679ce39dbe7c0,0x10100201110,[.raw 2 0x3ddff57 36 0x138013601300604a63b02ac35029331112b052a06290528062604a6236e11320b06d217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2610.length) := [(0xa4340be2eff6fab3d37fb4,3,38),(0x2e4416820208a6f8c7abdfc,13,14),(0xa8b6336402e7a87752cbe0,14,14),(0x31aac3937f7ea3018cc15e,14,45),(0x78d9f44c0de867fef2a720,14,47),(0xf2b7d9a2910d0c4e775a68,16,16),(0x2f569d2511a5db3093e6ac,16,24),(0xa81e088a1ace055a982f14,16,26),(0x1eaf943640c50e61609ebd8,16,31),(0x56e6fde8d78d4cb5ec1284,16,43),(0xa3bacd32f7b92f1d54ee38,17,32),(0x35ee567c1d71a887d71ddc0,17,35),(0x2dfe7bd156867492bbc127,18,43),(0x21f35477eb4d414defef81a,18,45),(0x14529fd5f0cd6323d87b29c,18,48),(0x101938ab39cce240b3d9e24,18,59),(0xa23dacad296b692b8086c2,19,44),(0x3233a333b0a1bb9caa804bc,19,48),(0x2efd0398b720ad79e8de41,20,43),(0x18fd9ed31e266097940fc72,20,48),(0x63ef68af5c102467d07600,21,63),(0x2eea01621df11e4af9fd0d2,22,45),(0xee220a9d8abfd49d71e5ec,22,53),(0xdf6947e2fef62b1e4ce63,24,43),(0x94a2a05c2922936652add6,24,51),(0x12aae0406225dd388196ff8,24,53),(0x1b6484ad360509527a0ff6,25,63),(0x1629462ff2774888c44786,26,43),(0x259eeec03e502702591b6a0,26,48),(0x48a10ab4034de6bd6db116,26,63),(0x19877ea1b724565125f1b1,27,43),(0x2e19cb5385e32a9291c0896,27,53),(0x177cee498d62f5d280b180,28,43),(0x8529c023a2fe9fb6672c32,28,48),(0x166e1c817e0e2a992cd5b6c,28,59),(0x134c143d92750efade0f64,29,30),(0x2a4f6f7426fe7029b8659,29,43),(0x229eb42d54263dd201080c4,30,31),(0x888c4ecebc9f191b4a5c64,30,36),(0x12839ac6a6c606bec0c4ac4,30,60),(0x16e2d9354d225928cb7066,31,41),(0x250401d1ca5945e2bf3068,31,43),(0x19329477c6f58a23ca61670,31,50),(0xc031c63375e5862886d90e,31,60),(0x106ee87be4b74ec5816475c,32,32),(0x5bf48cbdc2a651573fb8c4,32,33),(0x2be1ca5cdf348c17061ad3c,32,55),(0x2278edc57aeb0af493ff54,36,42),(0x5c463fa7de50fcc69a149d,38,48),(0x431734aeed5d01dadf6786,38,53),(0x2338ba247e24b2b41d8c49,38,54),(0x17d02c8d2ca775c46cb9827,38,56),(0x12c03319bb203a73629014a,38,63),(0x62efcf99df4a54d119e9b,40,43),(0x6a672423ad461b1f043525,40,48),(0x26a29de38f11248b792d78,40,53),(0x647d016af4f0ddbe3254e5,40,54),(0x44d156ca3ea8cab0c32ee2,40,59),(0x44bb3698017f611634a730,41,56),(0x1f3334abb0eb08e76543f2,41,63),(0x23ae03b43b48b2e636f0ff,42,53),(0x63e93daac87b26ce02615b,42,54),(0x7f5eaf3c88562a4ef5d5d1,42,56),(0x850dc1d5e51b6f5c79ebda,42,58),(0x709b8d140f081a03d0889,43,43),(0x2b3a1159b1a748aa190147,43,56),(0x9501d6802420b73850c54,43,63),(0x3fae01a6a31871b5f9e86a3,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2610

namespace W113Vega13.C08.N2611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1a4c5fcc0cf0be61adce6c1c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x724d8745ba45f75ecffc03c0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404012f02]⟩,⟨2,0xaa6998e2988b749fd51ff0c,0x1100100111102,[.raw 2 0x17df55f 26 0x4b3e19386433112b022a32240a13641164100a0e029315013602]⟩,⟨2,0xdbd22e25299513ab901b408,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602013b0138013406]⟩,⟨2,0xfe0a4bfee5725059a8d11d4,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x43713eafb7fa1d5c32f004dc,0x21011000011,[.raw 2 0x3f75ff5 24 0x1360202ac38029330062b05280626320e3c0d320c02ac11]⟩,⟨2,0x4400eb21119f31e1b02d916c,0x120100111100,[.raw 2 0x37df55f 29 0x323a019b3805341930032b1e201c1d08160811260f0c0d01fa17012e02]⟩,⟨2,0xd4631b9ef64db279b6c64e4,0x2100111100,[.raw 2 0x3fdf55f 10 0x13c020304012f020c04]⟩,⟨2,0x1bbd5553a66e8f377271cdb4,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12e02323a019b3805341930032b1e201c1d08160811260f0c0d01fa17]⟩,⟨2,0x105643a73cec11f0be378ad0,0x110101020001,[.raw 2 0x35ddffd 13 0x13702013b013a0134012d0209]⟩,⟨2,0xc99ee75be929d40f3cf7f24,0x1101201010011,[.raw 2 0x177ddf5 12 0x13e013c013b020c08013202]⟩,⟨2,0x2f64a57d71ec82769905d230,0x1001200110100,[.raw 2 0x1f7f5df 12 0x13c020c04013e013b013206]⟩,⟨2,0xa0ce60bed84fa65c874c07c,0x1110211000011,[.raw 2 0x15f5ff5 12 0x12f0224020c06013c020304]⟩,⟨2,0x15871996d413874abc9ab38,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13202013e013c013b0223020c0a]⟩,⟨2,0x2a2a2e8e1135fcf274fb80f4,0x110101001012,[.raw 2 0x35ddf77 11 0x13e02193d012b012a1907]⟩,⟨2,0x4b937127aa7885be7775636c,0x1001011210001,[.raw 2 0x1f75dfd 30 0x4bf35212b052a0a282126321f321a02fc19321532110cf2150138020104]⟩,⟨2,0x174238d7d17663547b6916b4,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0xf9f14a0771796c1bd8e882c,0x1201011010011,[.raw 2 0x1f75df5 6 0x13b02013802]⟩,⟨2,0x100c78dfd6cb382e6f3688e0,0x1101011020011,[.raw 2 0x1775ff5 15 0x13b02193e193c192d012b0126190b]⟩,⟨2,0x54a2452df6082001ee6a0e0,0x210100101100,[.raw 2 0x3ddf75f 6 0x13802013b02]⟩,⟨2,0x1d0499570174c8c646639518,0x110100201100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x234ecc593c38a7a8ee32ae24,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x13f8605d200cf080d91972b0,0x110010201111,[.raw 2 0x35f7f55 27 0x4638462f032b018c231c1f021e021c1e1a1e10020e019115013902]⟩,⟨2,0x2f7f3f010ba79a0f970e2f08,0x120101001011,[.raw 2 0x37ddf75 23 0x13e024b3c193819354b2d032b03260a140a0e1e0d6413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2611.length) := [(0x9cc8218857d087698ff1448,13,45),(0x7bdc480b9ca5376c95fe4698,14,14),(0x8e4219c252141f67ed6bd528,14,35),(0x51e7787231f96804c672c798,14,51),(0x133068e943b11dc00302efc,15,43),(0xaeed6c4aafe952e1eb20c9f4,16,16),(0x19f8dcb2bd781298929a1e14,16,43),(0x68fa84d80586e45e810664e8,16,58),(0x1d9371be9823f03f9d20f69c,16,61),(0x154e160388a77fb05addf3ec,17,17),(0x5621f96783b65a3897397938,17,25),(0x1bf62512a1b82c7699453a00,17,35),(0xf1b3e7b0381d41370384d5dc,17,48),(0x2e20d787113902ca98c7fd50,17,53),(0x1c03901f3d2a94e63e66a7c,18,43),(0x216b069a724eec5bc89d444c,18,59),(0x4ce1c4da11a6dbd142f50ea4,19,58),(0xa9b551cfc275c879f98fcb28,20,36),(0x190ef777f5bbf8b7b0a6b6e4,20,45),(0x430ed34180374f1ddf076844,21,48),(0xad0bfb65e33b228a51b21614,21,53),(0x128e2f4cc3f456143d526fbc,21,62),(0x975a0a8ab169e5ac630c4b34,22,45),(0x424109448bf29f32beb12bfc,22,59),(0x2edc1e8081ce400c21d58cf4,23,54),(0x8beff4b50c66c51974dadb30,24,24),(0x6a5f6bc7baf3e6e5337272d8,24,57),(0x1365e0a0c5bf8e49155aad90,25,62),(0xb55f7e17abb78e68578909ac,27,53),(0x33125f8612c3697dd648cc18,27,62),(0xeea7594c6e40d7fef711b408,30,56),(0x5d80a7b262198362448c72b4,30,60),(0x7e5b073b526792b4b64f1dec,30,62),(0x88791ba71c5282d54fa5fc,31,43),(0x1220b918783965d171e859e24,31,56),(0x499e982f0263767c3e41b5cc,31,60),(0xf304848fd4cb30b17912644,32,43),(0x4cec859860af553e676792d0,32,48),(0xc145f9cb1b93046fc93d1144,32,57),(0x7dd9dd55f625e14becd7fa58,32,60),(0x91ec69a6e086a30c6e617f88,33,48),(0x53ea053da002da76a700631c,33,53),(0x8a9816928413cc440f18e178,33,62),(0xaecfd1a1be859f869a45064,38,48),(0x4c0eaaf816b1120c3d608f4e,38,56),(0x787d917102f18ca008ebc22,38,57),(0x3ac7e16bd80823d95804be9e,38,62),(0x2572027aba2016f193ff016,40,43),(0x2f6135c9c81c1cd6d5572aa,40,45),(0x2aee2b0d85b2dc1cb61200,40,58),(0xfa7b50a28ed6cb50590c460,40,59),(0x14f665e0c94425e2e28117fe,40,61),(0x8967ce8d21cf086a8c1559e,41,45),(0xc655990ff1ed4258b8c916,41,58),(0x12a0bf08a6e5b209063f43c,42,43),(0x1524841abcf096d71eee4974,42,48),(0x828e5375a0906b3bab8b166,42,54),(0x1e0565feaef5d1d9bdfd33c,42,58),(0x11d8be73219fbb6c0b74198,42,60),(0x40911f46195eb23a9c32662,42,62),(0x13ae0aaddbc0d9d041a0695,43,43),(0xe38d880dcd18634e35faee6,43,45),(0x24b1bfb20a9873e795a48fa4,43,48),(0x66489117c4def7522cf8388,43,53),(0x17e458fba33e6784bb85a82a,43,62),(0xf2c33b6e5556d8b556a29f18,53,60),(0x89cf3272d7139de10b6eb0db,54,54),(0x42e9a63f90e29308bba92130,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2611

namespace W113Vega13.C08.N2612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x43289e7344b85181962fec,0x21011000011,[.raw 2 0x3f75ff5 24 0x1360202ac38029330062b05280626320e3c0d320c02ac11]⟩,⟨2,0x34071f65928664d9dce92c,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602013b0138013406]⟩,⟨2,0x374fac566ef714059f8e49c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xcedaabc21c59beb8940930,0x1112011000011,[.raw 2 0x15f5ff5 12 0x13b0138012e06013c020304]⟩,⟨2,0x1f58658872bd78f865cde1c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xf392de735fea92db4d272c,0x1120100111100,[.raw 2 0x17df55f 24 0x2ac38029330062b05280626320e3c0d320c02ac11013602]⟩,⟨2,0x82322871df9cdbae7b127c,0x1100100111102,[.raw 2 0x17df55f 31 0x643d4b3801af334b30212b032a1e1f3c1201aa1101c8101e0e04bf17013602]⟩,⟨2,0x415ebc11079099440ef294,0x11011000021,[.raw 2 0x3d75ffd 10 0x13602013b0138013006]⟩,⟨2,0x30d64f97bfcd3d7c3ceb480,0x120100111100,[.raw 2 0x37df55f 29 0x323a019b3805341930032b1e201c1d08160811260f0c0d01fa17012e02]⟩,⟨2,0xfa36e79aa5d89953dbbb94,0x2100111100,[.raw 2 0x3fdf55f 12 0x13c020304013b0138012e06]⟩,⟨2,0x8c22f47313154736b81ffc,0x1100100111120,[.raw 2 0x17df55f 10 0x13b0138013006013602]⟩,⟨2,0x261c0c6c49144dc963e2d64,0x1001200110100,[.raw 2 0x1f7f5df 19 0x13c020c04013d013b0136013102240403020d]⟩,⟨2,0x9e1187c64ad40d24e578e4,0x110101020001,[.raw 2 0x35ddffd 13 0x13702013b013a0134012d0209]⟩,⟨2,0x468102906d04e88cf54678,0x1201011010011,[.raw 2 0x1f75df5 6 0x13b02013802]⟩,⟨2,0xb889be5fb5388e3266ae4,0x1101021010011,[.raw 2 0x177ddf5 6 0x13b02013202]⟩,⟨2,0x149c7942a6aa8238b6b4ff8,0x1101011020011,[.raw 2 0x1775ff5 15 0x13b02193819361930012b0126190b]⟩,⟨2,0x145794ea10dc89f4901ba8,0x1001010120110,[.raw 2 0x1f777d7 12 0x13c013b012d060137020304]⟩,⟨2,0x2d2a338aa3be43b2bc4bb34,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0x101835f8ba9e13e30617078,0x1001010110120,[.raw 2 0x1f775df 12 0x13c013b012d06013d020304]⟩,⟨2,0xdc2f32ece822b7d6fc2668,0x1101201010011,[.raw 2 0x177ddf5 10 0x13d013b013406013202]⟩,⟨2,0x843f4570f0977ff80e9b7c,0x1001010110102,[.raw 2 0x1f775df 28 0x1963c019633072b012a01260a1a3c193c0f3c0e02c513013d020304]⟩,⟨2,0x4e863ebe730f9e20c15314,0x110101021001,[.raw 2 0x35ddf7d 12 0x137020304013c013b012d06]⟩,⟨2,0x1543262c9a358d1e0b2ec44,0x1010210000111,[.raw 2 0x1df7fd5 19 0x283d142d012b0a24101802140a0e190f012c02]⟩,⟨2,0xbb98c8065b6016fb790c84,0x110201001011,[.raw 2 0x35fdf75 28 0x13d020304463c0535012946240c19261802100c0f180e040d018215]⟩,⟨2,0x26c01349e9071d10783b7ac,0x110101000012,[.raw 2 0x35ddff7 24 0x13d0203a9331b2b052a2026321f02c01a3216321209c911]⟩,⟨2,0x8c022a50602735837f22d8,0x110101001012,[.raw 2 0x35ddf77 28 0x13d02030401963c019633072b012a01260a1a3c193c0f3c0e02c513]⟩,⟨2,0xe9a9ec373f5fbc07675268,0x120101000011,[.raw 2 0x37ddff5 28 0x13d024b3a6438643601af34193301af2d092b0e262816460d02f715]⟩,⟨2,0x11b0fe87b1ac1f99ce68b7c,0x210100101100,[.raw 2 0x3ddf75f 6 0x13802013b02]⟩,⟨2,0x296fd2d9b2764cce0ef504,0x110100201100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2a8cf4a427a85a32cbe293c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xb43a11e1b108a7b163da18,0x110010201111,[.raw 2 0x35f7f55 31 0x5f385a2f042b01aa23221f061e261a021602122410020e020d01b919013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2612.length) := [(0xcbd62acc4f23b61c86d600,3,38),(0x1fec415993270f89e48f960,13,13),(0x1b621126faf3a8cafd7778,13,43),(0x61690d0160379f10bce5d30,13,59),(0x249320956c3367ee03bb3f8,14,14),(0x1739f05a179c5151fe2f8,14,43),(0x79fd9cf41a1dc52be6b280,14,45),(0x4ba4bd6edd3b3aa6a9bc1a0,14,51),(0x18caf0fa25010b6d7bae75c,14,53),(0x515dbbf608ff76c7b2c86b8,16,16),(0x173534709a995a483ca0f7a,16,43),(0x3ee09f28a610ca6a3282208,17,17),(0x365d8e4801aa8950cbdea88,17,25),(0xf5d61cd8eec2b30119cccb8,17,48),(0x4d2e392c864deaeac67cc8,18,43),(0x1db58e53daef1ef5add624,19,43),(0x423f071ced4208816526a98,20,45),(0x418d3354d9f77dd76d38fdc,20,53),(0x6a31b492aff406194629378,21,48),(0x569eea2ee7fcd8f6a57c854,21,53),(0x2482d8936feded4967293b0,22,31),(0x9bb096c903819e6762fc6a,22,43),(0xb24d94f62fc17f3353287e4,22,45),(0xa920783c598fa4752a1d514,22,59),(0x19db6bb9e0377eb8f944440,23,48),(0x52e111fd0369250bff07410,24,24),(0x398a7336ba95ed0e99352c,24,38),(0xbf4586ac4cfc60ba7bbf0,24,40),(0x4b776e9bbdc310c3f22299c,24,50),(0x35cecb7702a498d5616c558,24,57),(0x156b0691aa0f5d216ff5458c,27,61),(0x41e8d047309ec0122449cc,29,53),(0x8c9ec9754dcf2f7518f6344,30,56),(0x489da04ccd567dbf8aa5564,31,48),(0x1fd27637fd25d0687390,31,56),(0xb899e4d1b8348d5459ad0e,32,43),(0x6c31b24a9232544c05e61cc,32,44),(0xc53589ca66ba7a60b82a04,32,60),(0xa829aa2e08ac0b5d989c170,33,45),(0x47b3b9952cd2f5612a8f500,33,53),(0x56f40732231d212e8345c08,33,61),(0x57f61543cc0de9ee3f158e,38,44),(0x1013e3bb9b1fe444917edfa,38,54),(0x39a125b1530e445f5322d9e,38,56),(0x18e8ce6b85edabc4715f830,38,61),(0xec0417fc210ea6618034c,40,43),(0x4a64b1755002ebf4f3b1e2,40,45),(0x8a0cd7380d4780a2cdb32e,40,54),(0xca505a9be29a4def29006,40,58),(0x7bf0be666ac7d4cb06967c,40,59),(0x257ae4342d60937a29e1fa,41,54),(0x1d90ea41c6510bb5b1d7b4,41,58),(0x1bf83d42a16c543d017d166,42,45),(0x3698cc55c78edeccc05240,42,58),(0xb44083ca420464cc0906c,43,43),(0x670d724b1b4f237e04f8d3,43,45),(0x2582a1a155dd1aa60fd0af,43,56),(0x816c4f7fe2b4c2a56eed3c,43,57),(0xc5789c0d786d0c5e760cd6,43,61),(0x16bf0a9b3679384f3974368c,53,60),(0xca51ec06850b8750848218,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2612

namespace W113Vega13.C08.N2614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,40439,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x32cae,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,42009,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x19824,0x1120100111100,[.raw 2 0x17df55f 23 0x503b032b02210216021320111e10040f200d5513013602]⟩,⟨2,0x191fd,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,61680,0x110101020001,[.raw 2 0x35ddffd 8 0x13702013a020c04]⟩,⟨2,0x30e37,0x110210001111,[.raw 2 0x35f7f55 12 0x13c020b0203020108013902]⟩,⟨2,0x1c63a,0x1010210000111,[.raw 2 0x1df7fd5 10 0x13c020c020106012c02]⟩,⟨2,44489,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,14710,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013b02]⟩,⟨2,26246,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013802]⟩,⟨2,14746,0x1101011210011,[.raw 2 0x1775df5 29 0x3231012b141e141a3a1914130a120a110a0e1e0d01be0b01c317013b02]⟩,⟨2,23712,0x20100101100,[.raw 2 0x3fdf75f 22 0x13b02012902260a210a1f0a1a0a160a13420d01a511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2614.length) := [(1886,0,0),(2871,0,1),(3992,0,2),(3181,0,3),(1130,0,4),(3416,0,5),(3327,0,6),(2851,0,7),(2106,0,8),(2657,0,9),(2556,0,10),(3045,0,11),(4509,0,12),(932,1,1),(2703,1,2),(3550,1,3),(3315,1,4),(2965,1,5),(3390,1,6),(2954,1,7),(2919,1,8),(3272,1,9),(2351,1,10),(2866,1,11),(3348,1,12),(86061,1,43),(1700,2,2),(2968,2,3),(2320,2,4),(3100,2,5),(3073,2,6),(2587,2,7),(2242,2,8),(2527,2,9),(2632,2,10),(2914,2,11),(3951,2,12),(1246,3,3),(3061,3,4),(2823,3,5),(2554,3,6),(2851,3,7),(2990,3,8),(2714,3,9),(3199,3,10),(0x24f6cf,3,11),(2537,3,12),(0x768cf,3,14),(73817,3,24),(0x798cf5,3,36),(0x18d5d,3,38),(0x1c745,3,43),(0x26fde,3,53),(0x27ba0c,3,58),(1668,4,4),(2886,4,5),(3061,4,6),(3325,4,7),(3848,4,8),(3535,4,9),(3594,4,10),(3087,4,11),(1787,4,12),(1440,5,5),(2803,5,6),(2949,5,7),(2792,5,8),(2835,5,9),(2782,5,10),(2915,5,11),(3079,5,12),(1273,6,6),(3068,6,7),(2985,6,8),(2824,6,9),(2953,6,10),(2896,6,11),(2596,6,12),(0x7840e,6,59),(1314,7,7),(2894,7,8),(2825,7,9),(3161,7,10),(2949,7,11),(2820,7,12),(1688,8,8),(3158,8,9),(3314,8,10),(2923,8,11),(2234,8,12),(1444,9,9),(3343,9,10),(2928,9,11),(2359,9,12),(1308,10,10),(2894,10,11),(2619,10,12),(1458,11,11),(0xe58a34,11,12),(0x4794b,11,19),(0x58d8fe,11,47),(0x179eb0,11,48),(0xfdded,11,56),(1902,12,12),(0x1b7602,12,36),(0x6b2a4,12,45),(0x28d03,12,58),(0x9a031,13,36),(10067,13,43),(0x346e3,13,54),(0x5cb56,14,36),(0xe8d6f,14,48),(0x5f6fa,14,54),(0x50a7c,16,31),(92643,16,43),(0x12752f,16,45),(0x19119,16,53),(0x5be3d,16,54),(0xf1167,16,58),(0xbf60e,16,60),(76430,17,36),(0x19b24,17,59),(0xb3d01,18,45),(25884,23,43),(0x45234,24,36),(5844,24,43),(0x505fc,24,48),(0x5ff46,29,35),(0x17ad71,29,36),(710,29,43),(0x67558,29,44),(0x6b5fb,29,45),(6089,31,43),(0x253e2,31,48),(46514,31,53),(64617,32,59),(9236,33,36),(2247,36,43),(0x2fb173,36,48),(0x3a63ec,36,56),(0xa4005,36,59),(23976,38,59),(5252,43,43),(7506,43,46),(52389,43,47),(95704,43,54),(98808,44,44),(0x9c072,44,57),(0xd8115,44,59),(0x1fd05e,45,46),(0x4906a,45,48),(0xbc262,45,53),(83249,46,47),(0x184173,47,47),(0xe0e98,48,53),(0xaa343,48,58),(5168,48,60),(0x1fcfb,53,58),(0xd488b,53,60),(0x13c321,54,54),(0x15c7f1,54,60),(0x43680,55,59),(18781,57,59),(0xae320,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(531,![9,-7,27,0,-7,-11,-27,40,23,22,-36,-1,-19]),(241,![40,0,27,-2,-36,7,0,-5,-24,-14,-13,0,37]),(1325,![7,40,8,-25,-9,-2,-19,-2,2,-13,19,2,-19])]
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
theorem conclusion : AffineWireTree.Solves t2614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2614

namespace W113Vega13.C08.N2615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x39f052ed795aaee015c304,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020134020b04]⟩,⟨2,0x1001671fcebc028bbd751c,0x121011000011,[.raw 2 0x3775ff5 24 0x12f0202ac3b029330062b05280626320e3c0d320c02ac11]⟩,⟨2,0x3ec5e36c4ed726df6d4720,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x2b6f03e10ae90bb682728,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x19f09f6f1cffece4037184,0x1120100111100,[.raw 2 0x17df55f 23 0x503b032b02210216021320111e10040f200d5513013602]⟩,⟨2,0x712241e6a276ecd6a1854,0x20110101100,[.raw 2 0x3fd775f 23 0x13202193c1e3b0530012b0a1d02120c0e0e0d280c3713]⟩,⟨2,0xf774284770d4cdf92ac18,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x1b26dc366e09146b0e90c,0x1121011000011,[.raw 2 0x1775ff5 27 0x12f020c043c3b0a3a1430142d032b0a2702260a200c1d06146915]⟩,⟨2,0x6b7a93f6107de86857590,0x1001101210000,[.raw 2 0x1f5ddff 29 0x13902053c23380533232f022b32230a1f061e0c1a02160e10020e4619]⟩,⟨2,0x25b0fbfa562d3bb72f1ac8,0x1121001010011,[.raw 2 0x177ddf5 23 0x193c1e3b0530012b0a1d02120c0e0e0d280c3713013202]⟩,⟨2,0x29d3e7d57eb571a658049c,0x110110201110,[.raw 2 0x35d7f57 55 0x5f3a2d385a312d2f022b2d27121f141e121d021c021b12134e1002ca1b02f73c02de3b02f73902de351f2b01261e151412018c0e06a013]⟩,⟨2,0x1ab3e7af4ecb4ba985b0,0x10110201110,[.raw 2 0x3dd7f57 26 0x127024b3c32394b384b35062b012a0a11140e0a0d640b019615]⟩,⟨2,0x83add08462e6c04420df8,0x1001010121110,[.raw 2 0x1f77757 21 0x53c0a3a0530052d021a0418020e020d1911013702]⟩,⟨2,0xeb4ff73a2c9813fa0e9bc,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x4b3c373b1939323619353230042b0c1908151413160e019617013102]⟩,⟨2,0x38f7a45a334f613da4df8,0x1001001210001,[.raw 2 0x1f7ddfd 55 0x2f73c02de3b02f73902de351f2b01261e151412018c0e06a0135f3a2d385a312d2f022b2d27121f141e121d021c021b12134e1002ca1b]⟩,⟨2,0x10b69f23f183348ae28d7c,0x110010201111,[.raw 2 0x35f7f55 29 0x53c23380533232f022b32230a1f061e0c1a02160e10020e4619013902]⟩,⟨2,0x897522d4317e87f5e99d0,0x10110200101,[.raw 2 0x3dd7fdd 11 0x1932012b012a1907013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2615.length) := [(0x2399461aaec51eb81cd0,3,14),(0x44a345da140bebf4fc12e8,3,38),(0xdf84516292b99921fb0f8,12,14),(0x113c156633953085985a70,13,16),(0x265dfa8de429cb1b2cbe0,13,43),(0x1622c29b8891482b10a9cc,13,47),(0x47df718ca42ef6af161b30,13,60),(0x265a937d9d9aab08f44a98,14,14),(0x265374d5feaaea02cf7808,14,18),(0x15a02e43d74e90d0422198,14,31),(0x2a0a71b05dd150262bc04,14,43),(0x2ebb976c1f5acb292de040,14,60),(0x636ef6c5d7fcd6bb0deabc,16,16),(0xe460e6f6b904f3fd71bc4,16,43),(0x5bb88de69240203c9abcf0,16,45),(0x121f4ba8ed57b9b2872428,16,47),(0x7309e4957e6d14f6e5002c,16,58),(0xf8d499c1a2f92c1fde10,17,17),(0x229beed95ae91a956ee630,17,18),(0x14d342927f706bb118ac06c,17,48),(0x7ce44b5dc96f7de554e970,17,53),(0x3ab02b7bc03eb2a904244,17,60),(0x54f934b03a71b7b86cdc8,18,43),(0x8c55fb64ac05bf03011d8,18,58),(0x15731b244a0e26af7d2314,18,60),(0x1cd12ddd6ca9271d9a21f0,19,31),(0x17041f1193c306c3b8c8bc,19,58),(0x221861fb3cfaecbcde5ef4,19,60),(0x96462f3b282e153680c08,21,36),(0x53b3ae0f559640bf6e4b4,21,59),(0x465bb952f0de0adfe36c48,22,31),(0x1243191383b08b697d6e14,22,48),(0x302f76f6823b4777e2fd8,23,43),(0x2df87450947eb1fcfd2288,23,59),(0x5494f651cd8406c4facb4,24,24),(0x26373632cc95275da828,24,43),(0x598aff0432cf7ae132e2a4,24,53),(0x16efa089c8267d664e1940,25,51),(0x9271c0da0642891351b42,25,53),(0x8999970fa237e46f2c4b90,25,54),(0x23a7b5eec55b2a893efa0,26,43),(0x158f0cb544745791ca186a,26,53),(0x28e76776712f32c5e7e0b0,28,36),(0x21b048d1b1178a80998378,29,31),(0x28e0f1ea22923157521278,29,36),(0x6eb9de4983ddaffe803ee0,30,56),(0xd608dfba5c1e67b6b720c,31,31),(0x1368b34529b98e07e230,31,33),(0x461974096c4023fb32250,31,43),(0xe17ed943e499054379a2f4,31,59),(0x583aa247e496b954dfc158,31,60),(0x9e5d9e14fe8c173ff1aa28,32,36),(0xc175abfdc7a11ae7ed304,32,59),(0x54e66dc357f8596b2bffa8,33,36),(0x134ef6813088e635d4de48,33,48),(0x81ce357fb5a0215ad61ce,38,59),(0x129fdee1d3ec7b62e4f54,40,43),(0x2873fa0c887aa0c2b461e,40,60),(0xa8b09085e19bca53a6832,41,54),(0x3609d2506e53cd73d4a52,42,59),(0x3f1b7f39502108a3755e,43,43),(0xdcfa346122fc64f18354e,43,45),(0x4d76893db48ad2faef3b6,43,46),(0x9aacc8264d348fbb01d1c,43,48),(0x1d2d80cce674b1622964408,45,46),(0x1085ee7bacc0da4e0243ce,46,46),(0x1b34ac5b560f19f3204625,47,47),(0x517b24deff2f4a2547f400,48,48),(0x136ea9beddf7a705af3b486,48,51),(0x1289417ac4bdfc41658aa2,51,51),(0x4389da739e8bbf892a316b,51,53),(0x12184b61f4dc5a4804cb4f4,53,59),(0x4924d2c099e626d2edc180,57,57),(0x4837d24af6765627daa8f4,57,59)]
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
theorem conclusion : AffineWireTree.Solves t2615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2615

namespace W113Vega13.C08.N2616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22d980558219e8b1228,0x121011000011,[.raw 2 0x3775ff5 27 0x12f027d3a7d34193001e12d072b02263220281d1e181414029315]⟩,⟨2,0xf9ff32231b469ca3dc,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x45849be54ebba9d56fc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xd6bb2295ff23da4126,0x1102100111100,[.raw 2 0x17df55f 8 0x134020b04013602]⟩,⟨2,0x27156bd0f5b396958e,0x1120100111100,[.raw 2 0x17df55f 29 0x323a0191382d346430022b1420021d161616112a0f3a0d01fa17013602]⟩,⟨2,0x122b87e2b92a1323a7a,0x1020100111100,[.raw 2 0x1fdf55f 27 0x7d3a7d34193001e12d072b02263220281d1e181414029315012f02]⟩,⟨2,0x118e17139b18815e764,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x207e7e67a23158d872e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0x1225adb8f381493c896,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xfbcb21728591d5b9c6,0x110100201100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x26a9f7f54ad4d24394,0x10100201110,[.raw 2 0x3ddff57 26 0x138013601300619351931022b02261e190a120a0e01960b6411]⟩,⟨2,0xba044b9797b5998fc4,0x110100201110,[.raw 2 0x35dff57 30 0x13802010404bf35212b052a05282626321f321a02fc19321532120cf215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2616.length) := [(0xe87c882ad960638d38c,3,13),(0x469cbb84e2a6eb99c08,3,14),(0x199ebea429de82b994c,3,25),(0x30e77f4867369beff10,3,38),(0x1a6867832da362de80,3,43),(0x1e02d4c054a9739c8c,13,35),(0x14d97f49491018de42c,14,51),(0xc192e613622b1e54ca,14,56),(0x3827dd0bba638eab230,14,58),(0x4697b222d623c75e168,16,16),(0x80bd0bd27f6da2a57c,16,43),(0x1af8717f86cbcc8bec,16,45),(0x153274a4e6b4288d3a0,17,17),(0x4ccaa4e57429d0b53a,17,44),(0xa0b0330ea0a66bcb13e,17,48),(0x4c96afa9fab083ff1f2,17,51),(0x55fa6dde2d588335ec6,17,53),(0x6142929dd1be64ce8ba,17,58),(0x24f0668afecfbbcde2,18,43),(0x2abd700e6efd8ff598,20,43),(0x5a22ec5d613c6e49b6,20,53),(0x28304eed0cc07a1710c,21,48),(0x9958ee9c3750db87c4,21,53),(0x3098f52d4ab1b5584a6,22,45),(0x2293c66b38d0a4d198,23,43),(0x97a1e8b4222e0ed2598,23,48),(0x2182e23ec3239701980,23,54),(0x2f67b76f4ca24aeff50,24,24),(0x10f21abd907733431ba4,24,36),(0x281b0810c89612d833e,24,44),(0x1310ab489a0db23e640,24,50),(0x369f703fa966543ced0,24,53),(0x781c7c27a6ad3d01594,24,54),(0xd9891c3971f68d10a1e,24,56),(0x4ff34b2c9eee3c2501a,25,54),(0x39e1db1e57db5f5feb8,26,45),(0xd76eb58a39f1e4176f6,26,48),(0x7e5f7a2f1080ef2146e,26,53),(0x91eec36f94f47b9ce6,26,58),(0xe10dea65d54ece8494,29,30),(0x1f36f4334d86f3a572c,29,31),(0x13e56b2256e67ca0af6,29,53),(0x14de675ecfb646d0180,30,34),(0x24e137a8771bdf33e5c,30,44),(0x21e64e0f1e9414a614,30,47),(0x674d4fe2c401932a810,30,54),(0x54eb0d39f432c392646,30,56),(0x757f3fd2aff02eb8d3c,30,58),(0x14a535ced6414a81f4,31,31),(0x323d05a2ed69c92174,31,43),(0x26882e2ac2cda9712e6,31,44),(0xde87a076c7dfff0c146,31,48),(0xb91eef331d7b344dcfc,31,51),(0x8863d7c775964802168,31,54),(0x6e4faf0a8d8bf54044e,31,56),(0x191c9971c63d52b7bd8,31,58),(0xa1cc4aee33f0e318efc,32,48),(0x140c3d5a9e165e155d4,32,56),(0x4be4f0c2fb21c91bc36,32,58),(0x53cf88b07b2e0469938,33,48),(0xba9267949d9200f8a88,35,58),(0x1d1e61f362954777c2,38,44),(0x78a93459b61a4206dc,38,48),(0x41d42af8ebf3e6adbb,38,53),(0x715c685899e2f96aa4,38,54),(0x119c80ab2342af2ead3,38,56),(0x345a1e9f7da33b7bdb,39,43),(0x11a7c59e8dbbc9eeca,40,43),(0x9826c3f8c9a278695e,41,54),(0x4e2301a6de00c7451e,42,54),(0x1e4aa754810699145,43,43),(0x44472bf076a662bab4,43,54),(0x1374a0858350911613,43,56),(0xb0820d14e49ff4fb22,43,58),(0x5843ea661b50a68030a,44,44),(0x4be238a84da3e83767,45,45),(0x41d282985ea6a9cd09f,45,46),(0x9adaa9f3dd2bbe8324f,45,58),(0x24b13a572d30f11b132,52,53),(0xa727fc15e96bd7cc322,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2616

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2616 : AffineWireTree.Solves t2616 goal := N2616.conclusion
theorem solve2615 : AffineWireTree.Solves t2615 goal := N2615.conclusion
theorem solve2614 : AffineWireTree.Solves t2614 goal := N2614.conclusion
theorem solve2613 : AffineWireTree.Solves t2613 goal := AffineWireTree.combine t2613 l2613 goal solve2614 solve2615
theorem solve2612 : AffineWireTree.Solves t2612 goal := N2612.conclusion
theorem solve2611 : AffineWireTree.Solves t2611 goal := N2611.conclusion
theorem solve2610 : AffineWireTree.Solves t2610 goal := N2610.conclusion
theorem solve2609 : AffineWireTree.Solves t2609 goal := N2609.conclusion
theorem solve2608 : AffineWireTree.Solves t2608 goal := AffineWireTree.combine t2608 l2608 goal solve2609 solve2610
theorem solve2607 : AffineWireTree.Solves t2607 goal := AffineWireTree.combine t2607 l2607 goal solve2608 solve2611
theorem solve2606 : AffineWireTree.Solves t2606 goal := AffineWireTree.combine t2606 l2606 goal solve2607 solve2612
theorem solve2605 : AffineWireTree.Solves t2605 goal := N2605.conclusion
theorem solve2604 : AffineWireTree.Solves t2604 goal := AffineWireTree.combine t2604 l2604 goal solve2605 solve2606
theorem solve2603 : AffineWireTree.Solves t2603 goal := AffineWireTree.combine t2603 l2603 goal solve2604 solve2613
theorem solve2602 : AffineWireTree.Solves t2602 goal := AffineWireTree.combine t2602 l2602 goal solve2603 solve2616
theorem solve2601 : AffineWireTree.Solves t2601 goal := N2601.conclusion
theorem solve2600 : AffineWireTree.Solves t2600 goal := AffineWireTree.combine t2600 l2600 goal solve2601 solve2602
theorem solve2599 : AffineWireTree.Solves t2599 goal := N2599.conclusion
theorem solve2598 : AffineWireTree.Solves t2598 goal := N2598.conclusion
theorem solve2597 : AffineWireTree.Solves t2597 goal := N2597.conclusion
theorem solve2596 : AffineWireTree.Solves t2596 goal := AffineWireTree.combine t2596 l2596 goal solve2597 solve2598
theorem solve2595 : AffineWireTree.Solves t2595 goal := N2595.conclusion
theorem solve2594 : AffineWireTree.Solves t2594 goal := AffineWireTree.combine t2594 l2594 goal solve2595 solve2596
theorem solve2593 : AffineWireTree.Solves t2593 goal := N2593.conclusion
theorem solve2592 : AffineWireTree.Solves t2592 goal := AffineWireTree.combine t2592 l2592 goal solve2593 solve2594
theorem solve2591 : AffineWireTree.Solves t2591 goal := N2591.conclusion
theorem solve2590 : AffineWireTree.Solves t2590 goal := N2590.conclusion
theorem solve2589 : AffineWireTree.Solves t2589 goal := N2589.conclusion
theorem solve2588 : AffineWireTree.Solves t2588 goal := N2588.conclusion
theorem solve2587 : AffineWireTree.Solves t2587 goal := AffineWireTree.combine t2587 l2587 goal solve2588 solve2589
theorem solve2586 : AffineWireTree.Solves t2586 goal := AffineWireTree.combine t2586 l2586 goal solve2587 solve2590
theorem solve2585 : AffineWireTree.Solves t2585 goal := AffineWireTree.combine t2585 l2585 goal solve2586 solve2591
theorem solve2584 : AffineWireTree.Solves t2584 goal := AffineWireTree.combine t2584 l2584 goal solve2585 solve2592
theorem solve2583 : AffineWireTree.Solves t2583 goal := AffineWireTree.combine t2583 l2583 goal solve2584 solve2599
theorem solve2582 : AffineWireTree.Solves t2582 goal := N2582.conclusion
theorem solve2581 : AffineWireTree.Solves t2581 goal := AffineWireTree.combine t2581 l2581 goal solve2582 solve2583
theorem solve2580 : AffineWireTree.Solves t2580 goal := N2580.conclusion
theorem solve2579 : AffineWireTree.Solves t2579 goal := N2579.conclusion
theorem solve2578 : AffineWireTree.Solves t2578 goal := AffineWireTree.combine t2578 l2578 goal solve2579 solve2580
theorem solve2577 : AffineWireTree.Solves t2577 goal := N2577.conclusion
theorem solve2576 : AffineWireTree.Solves t2576 goal := N2576.conclusion
theorem solve2575 : AffineWireTree.Solves t2575 goal := AffineWireTree.combine t2575 l2575 goal solve2576 solve2577
theorem solve2574 : AffineWireTree.Solves t2574 goal := AffineWireTree.combine t2574 l2574 goal solve2575 solve2578
theorem solve2573 : AffineWireTree.Solves t2573 goal := N2573.conclusion
theorem solve2572 : AffineWireTree.Solves t2572 goal := AffineWireTree.combine t2572 l2572 goal solve2573 solve2574
theorem solve2571 : AffineWireTree.Solves t2571 goal := AffineWireTree.combine t2571 l2571 goal solve2572 solve2581
theorem solve2570 : AffineWireTree.Solves t2570 goal := AffineWireTree.combine t2570 l2570 goal solve2571 solve2600
theorem solve2569 : AffineWireTree.Solves t2569 goal := N2569.conclusion
theorem solve2568 : AffineWireTree.Solves t2568 goal := N2568.conclusion
theorem solve2567 : AffineWireTree.Solves t2567 goal := AffineWireTree.combine t2567 l2567 goal solve2568 solve2569
theorem solve2566 : AffineWireTree.Solves t2566 goal := AffineWireTree.combine t2566 l2566 goal solve2567 solve2570
theorem solve2565 : AffineWireTree.Solves t2565 goal := N2565.conclusion
theorem solve2564 : AffineWireTree.Solves t2564 goal := N2564.conclusion
theorem solve2563 : AffineWireTree.Solves t2563 goal := N2563.conclusion
theorem solve2562 : AffineWireTree.Solves t2562 goal := N2562.conclusion
theorem solve2561 : AffineWireTree.Solves t2561 goal := AffineWireTree.combine t2561 l2561 goal solve2562 solve2563
theorem solve2560 : AffineWireTree.Solves t2560 goal := N2560.conclusion
theorem solve2559 : AffineWireTree.Solves t2559 goal := N2559.conclusion
theorem solve2558 : AffineWireTree.Solves t2558 goal := AffineWireTree.combine t2558 l2558 goal solve2559 solve2560
theorem solve2557 : AffineWireTree.Solves t2557 goal := N2557.conclusion
theorem solve2556 : AffineWireTree.Solves t2556 goal := AffineWireTree.combine t2556 l2556 goal solve2557 solve2558
theorem solve2555 : AffineWireTree.Solves t2555 goal := AffineWireTree.combine t2555 l2555 goal solve2556 solve2561
theorem solve2554 : AffineWireTree.Solves t2554 goal := N2554.conclusion
theorem solve2553 : AffineWireTree.Solves t2553 goal := AffineWireTree.combine t2553 l2553 goal solve2554 solve2555
theorem solve2552 : AffineWireTree.Solves t2552 goal := N2552.conclusion
theorem solve2551 : AffineWireTree.Solves t2551 goal := AffineWireTree.combine t2551 l2551 goal solve2552 solve2553
theorem solve2550 : AffineWireTree.Solves t2550 goal := N2550.conclusion
theorem solve2549 : AffineWireTree.Solves t2549 goal := N2549.conclusion
theorem solve2548 : AffineWireTree.Solves t2548 goal := AffineWireTree.combine t2548 l2548 goal solve2549 solve2550
theorem solve2547 : AffineWireTree.Solves t2547 goal := N2547.conclusion
theorem solve2546 : AffineWireTree.Solves t2546 goal := N2546.conclusion
theorem solve2545 : AffineWireTree.Solves t2545 goal := AffineWireTree.combine t2545 l2545 goal solve2546 solve2547
theorem solve2544 : AffineWireTree.Solves t2544 goal := N2544.conclusion
theorem solve2543 : AffineWireTree.Solves t2543 goal := AffineWireTree.combine t2543 l2543 goal solve2544 solve2545
theorem solve2542 : AffineWireTree.Solves t2542 goal := N2542.conclusion
theorem solve2541 : AffineWireTree.Solves t2541 goal := AffineWireTree.combine t2541 l2541 goal solve2542 solve2543
theorem solve2540 : AffineWireTree.Solves t2540 goal := AffineWireTree.combine t2540 l2540 goal solve2541 solve2548
theorem solve2539 : AffineWireTree.Solves t2539 goal := N2539.conclusion
theorem solve2538 : AffineWireTree.Solves t2538 goal := N2538.conclusion
theorem solve2537 : AffineWireTree.Solves t2537 goal := AffineWireTree.combine t2537 l2537 goal solve2538 solve2539
theorem solve2536 : AffineWireTree.Solves t2536 goal := N2536.conclusion
theorem solve2535 : AffineWireTree.Solves t2535 goal := AffineWireTree.combine t2535 l2535 goal solve2536 solve2537
theorem solve2534 : AffineWireTree.Solves t2534 goal := AffineWireTree.combine t2534 l2534 goal solve2535 solve2540
theorem solve2533 : AffineWireTree.Solves t2533 goal := N2533.conclusion
theorem solve2532 : AffineWireTree.Solves t2532 goal := N2532.conclusion
theorem solve2531 : AffineWireTree.Solves t2531 goal := N2531.conclusion
theorem solve2530 : AffineWireTree.Solves t2530 goal := AffineWireTree.combine t2530 l2530 goal solve2531 solve2532
theorem solve2529 : AffineWireTree.Solves t2529 goal := N2529.conclusion
theorem solve2528 : AffineWireTree.Solves t2528 goal := AffineWireTree.combine t2528 l2528 goal solve2529 solve2530
theorem solve2527 : AffineWireTree.Solves t2527 goal := AffineWireTree.combine t2527 l2527 goal solve2528 solve2533
theorem solve2526 : AffineWireTree.Solves t2526 goal := AffineWireTree.combine t2526 l2526 goal solve2527 solve2534
theorem solve2525 : AffineWireTree.Solves t2525 goal := N2525.conclusion
theorem solve2524 : AffineWireTree.Solves t2524 goal := AffineWireTree.combine t2524 l2524 goal solve2525 solve2526
theorem solve2523 : AffineWireTree.Solves t2523 goal := AffineWireTree.combine t2523 l2523 goal solve2524 solve2551
theorem solve2522 : AffineWireTree.Solves t2522 goal := AffineWireTree.combine t2522 l2522 goal solve2523 solve2564
theorem solve2521 : AffineWireTree.Solves t2521 goal := AffineWireTree.combine t2521 l2521 goal solve2522 solve2565
theorem solve2520 : AffineWireTree.Solves t2520 goal := AffineWireTree.combine t2520 l2520 goal solve2521 solve2566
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
    have v2384 : Valid t2384 x := by
      refine push_valid 38 t2383 ⟨l2383, false⟩ x v2383 ?_
      change 0 ≤ evalLinear l2383 x
      rw [e2383]
      exact hpos 4414 (by decide)
    have e2384 : evalLinear l2384 x = signedMass w 4691 := eval_mask w 4691 l2384 (by decide +kernel)
    have v2408 : Valid t2408 x := by
      refine push_valid 38 t2384 ⟨negLinear l2384, true⟩ x v2384 ?_
      change 0 < evalLinear (negLinear l2384) x
      rw [evalLinear_neg, e2384]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e2408 : evalLinear l2408 x = signedMass w 6739 := eval_mask w 6739 l2408 (by decide +kernel)
    have v2514 : Valid t2514 x := by
      refine push_valid 38 t2408 ⟨negLinear l2408, true⟩ x v2408 ?_
      change 0 < evalLinear (negLinear l2408) x
      rw [evalLinear_neg, e2408]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e2514 : evalLinear l2514 x = signedMass w 4781 := eval_mask w 4781 l2514 (by decide +kernel)
    have v2515 : Valid t2515 x := by
      refine push_valid 38 t2514 ⟨l2514, false⟩ x v2514 ?_
      change 0 ≤ evalLinear l2514 x
      rw [e2514]
      exact hpos 4781 (by decide)
    have e2515 : evalLinear l2515 x = signedMass w 3267 := eval_mask w 3267 l2515 (by decide +kernel)
    have v2519 : Valid t2519 x := by
      refine push_valid 38 t2515 ⟨negLinear l2515, true⟩ x v2515 ?_
      change 0 < evalLinear (negLinear l2515) x
      rw [evalLinear_neg, e2515]
      exact neg_pos.mpr (hneg 3267 (by decide))
    have e2519 : evalLinear l2519 x = signedMass w 4833 := eval_mask w 4833 l2519 (by decide +kernel)
    have v2520 : Valid t2520 x := by
      refine push_valid 38 t2519 ⟨l2519, false⟩ x v2519 ?_
      change 0 ≤ evalLinear l2519 x
      rw [e2519]
      exact hpos 4833 (by decide)
    exact solve2520 x (fun j => hw.nonneg _) (weights_mass w hw) v2520
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
