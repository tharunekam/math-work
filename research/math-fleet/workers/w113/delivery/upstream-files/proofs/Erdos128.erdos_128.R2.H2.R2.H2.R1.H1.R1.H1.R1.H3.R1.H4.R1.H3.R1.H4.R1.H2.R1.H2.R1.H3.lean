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
def t2617 := AffineClosure.negative t2519 l2519
def l2617 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2618 := AffineClosure.positive t2617 l2617
def l2618 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2619 := AffineClosure.positive t2618 l2618
def t2620 := AffineClosure.negative t2618 l2618
def l2620 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2621 := AffineClosure.positive t2620 l2620
def l2621 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2622 := AffineClosure.positive t2621 l2621
def t2623 := AffineClosure.negative t2621 l2621
def t2624 := AffineClosure.negative t2620 l2620
def t2625 := AffineClosure.negative t2617 l2617
def l2625 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2626 := AffineClosure.positive t2625 l2625
def l2626 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2627 := AffineClosure.positive t2626 l2626
def l2627 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2628 := AffineClosure.positive t2627 l2627
def l2628 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t2629 := AffineClosure.positive t2628 l2628
def t2630 := AffineClosure.negative t2628 l2628
def l2630 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2631 := AffineClosure.positive t2630 l2630
def l2631 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2632 := AffineClosure.positive t2631 l2631
def t2633 := AffineClosure.negative t2631 l2631
def l2633 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2634 := AffineClosure.positive t2633 l2633
def t2635 := AffineClosure.negative t2633 l2633
def t2636 := AffineClosure.negative t2630 l2630
def l2636 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2637 := AffineClosure.positive t2636 l2636
def t2638 := AffineClosure.negative t2636 l2636
def l2638 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2639 := AffineClosure.positive t2638 l2638
def t2640 := AffineClosure.negative t2638 l2638
def l2640 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t2641 := AffineClosure.positive t2640 l2640
def l2641 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2642 := AffineClosure.positive t2641 l2641
def t2643 := AffineClosure.negative t2641 l2641
def t2644 := AffineClosure.negative t2640 l2640
def t2645 := AffineClosure.negative t2627 l2627
def l2645 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2646 := AffineClosure.positive t2645 l2645
def t2647 := AffineClosure.negative t2645 l2645
def l2647 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2648 := AffineClosure.positive t2647 l2647
def t2649 := AffineClosure.negative t2647 l2647
def t2650 := AffineClosure.negative t2626 l2626
def l2650 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2651 := AffineClosure.positive t2650 l2650
def l2651 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t2652 := AffineClosure.positive t2651 l2651
def l2652 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2653 := AffineClosure.positive t2652 l2652
def t2654 := AffineClosure.negative t2652 l2652
def l2654 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t2655 := AffineClosure.positive t2654 l2654
def l2655 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2656 := AffineClosure.positive t2655 l2655
def t2657 := AffineClosure.negative t2655 l2655
def t2658 := AffineClosure.negative t2654 l2654
def l2658 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t2659 := AffineClosure.positive t2658 l2658
def t2660 := AffineClosure.negative t2658 l2658
def l2660 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2661 := AffineClosure.positive t2660 l2660
def t2662 := AffineClosure.negative t2660 l2660
def l2662 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t2663 := AffineClosure.positive t2662 l2662
def l2663 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2664 := AffineClosure.positive t2663 l2663
def t2665 := AffineClosure.negative t2663 l2663
def t2666 := AffineClosure.negative t2662 l2662
def t2667 := AffineClosure.negative t2651 l2651
def t2668 := AffineClosure.negative t2650 l2650
def l2668 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2669 := AffineClosure.positive t2668 l2668
def t2670 := AffineClosure.negative t2668 l2668
def l2670 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2671 := AffineClosure.positive t2670 l2670
def t2672 := AffineClosure.negative t2670 l2670
def t2673 := AffineClosure.negative t2625 l2625
def l2673 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2674 := AffineClosure.positive t2673 l2673
def l2674 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2675 := AffineClosure.positive t2674 l2674
def l2675 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2676 := AffineClosure.positive t2675 l2675
def t2677 := AffineClosure.negative t2675 l2675
def l2677 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2678 := AffineClosure.positive t2677 l2677
def t2679 := AffineClosure.negative t2677 l2677
def t2680 := AffineClosure.negative t2674 l2674
def t2681 := AffineClosure.negative t2673 l2673
def l2681 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2682 := AffineClosure.positive t2681 l2681
def l2682 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2683 := AffineClosure.positive t2682 l2682
def t2684 := AffineClosure.negative t2682 l2682
def l2684 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2685 := AffineClosure.positive t2684 l2684
def t2686 := AffineClosure.negative t2684 l2684
def t2687 := AffineClosure.negative t2681 l2681
end W113Vega13.C08

namespace W113Vega13.C08.N2619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x34580e877b9d834e34,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x12214f93fa8c77714c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1370219300d2b022a012604a624141f781e781b6e0e0a0d04f115]⟩,⟨2,0x1c8edf5e9e05620458,0x110211000111,[.raw 2 0x35f5fd5 27 0x19300d2b022a012604a624141f781e781b6e0e0a0d04f115013702]⟩,⟨2,0x1572d5217ebb9f8158,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x8d0f6cfd36414e5b0,0x1021011000011,[.raw 2 0x1f75ff5 38 0x12e0202f73703c235039031112b012a012606d22202ca200a1c0a160a110a0f01960e0a941b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2619.length) := [(0x1011dea199f96c329a,6,54),(0x181423edd65d57032a0,6,55),(0x5e4fe4d57b26e1fe38,11,14),(0x1ca6ac68c0cde2dd10,11,29),(0x3c7804a389d8c299f8,11,32),(0xe5c1b3f95a12722ee8,11,46),(0x942aa6b72474991032,12,54),(0x5febad3ff047ff4388,13,35),(0x7881c061005fb680ac,13,45),(0x4e199464cc84e3a60,13,47),(0xf99f6c54a0f34d1ea,13,54),(0x4193ff6c44bae6a0ec,13,55),(0x4e8ba7656cad4ac7b0,14,35),(0x18e72d11c123fb16e8,14,45),(0x302eda8ac54abb604c,15,35),(0x35f6ab3cbb8bb50364,16,35),(0x2783e9b6ee7344298,16,43),(0x222613e9848b4682dc,16,47),(0x1ad7d4ac65cc3cdb74,16,53),(0x345eb9168ba4b13aa4,17,48),(0x50a030e1c019302172,17,54),(0x5d6f27f2053ad2c14,17,55),(0x32091eaa831380e540,18,35),(0x1dc6a9adc93e84dbc,22,45),(0xea3ce258228dde1c,24,43),(0x23360f30dcb1370c68,24,48),(0x3f77e2709625f2b370,24,50),(0x2e6510fdd56f83a590,25,29),(0x97db465c6d810eb28,25,32),(0xc011a8e694344f180,25,36),(0x1aea973891781eff8,25,43),(0x65812d11f58bbab660,25,45),(0x101bd79b255490d7e8,25,53),(0xac5b719abd13c94f2,25,54),(0x498ad6e798cdd3a38,25,55),(0x1d746d50b5ab0e1040,26,35),(0x50c9c0e37009043f70,26,36),(0xa8f1ab0d662faea90,28,45),(0x65af68e0847459e50,29,30),(0xc39d0ecf921713c70,29,36),(0x1646f0afc01387a534,29,44),(0x1485d601a63c14114,29,45),(0x151cbf9875008bc208,30,34),(0x59424fc0b528fb84f0,30,35),(0x4039b979eb7a165ec,30,42),(0x3f64109ae39aaa08,30,43),(0xa7a26bfa142694080,30,48),(0x146d3e77de05543b14,30,50),(0xf5e8284af57128420,30,53),(0x87efadf873128c930,31,35),(0xa5257199faeb38f100,31,36),(0x66f06ea49ac05c29c,31,43),(0x567f4339293b56e79c,31,45),(0x1d5f73f3aa852160c4,31,48),(0x10e3231d8eb3dc406c,31,55),(0xb9c967326e52d8170,32,44),(0x67f5d0d87489ef2572,32,54),(0x36c9592f94cfbe84c,32,55),(0x190fd6316044a8e614,33,35),(0x2b98b1a1d55b3a93a8,33,36),(0x75c2fc66bc10d2c04,33,45),(0x4d7e29276b1783ef2,35,40),(0xa2dfe74171122b6dd8,36,39),(0x3289e8bbbbe2ca4b18,36,44),(0x28dfe1dd18036e776e0,36,47),(0x11e2954dc0774d631f8,36,53),(0x74dd5fbcc624ee1ac,38,55),(0x3c11bab77e6aa180,40,43),(0x819f4685a456cee6,41,43),(0xd82430f1eede95a0,42,44),(0x9aa9f851e7e2f8c,43,43),(0x253fa1731099d1682,43,44),(0x875bc98ec4f00226a,43,47),(0x1464e797ad6508876,43,53),(0x28625378cb2470c47,43,54),(0x54b17a5054c167b38a,44,48),(0xb3201e9e907f1c098,45,47),(0x71069f9201ae529645,45,54),(0x1d58934c4a192f72082,47,47),(0x352f141f36c93c5766,48,48),(0x68173c1ca19a46eeca,48,50),(0x1068ba73d56e46a8148,48,51),(0x6e39cf79859774551e,50,50),(0x18013cb38bcae09908,50,53),(0x2f70423c4c13448fcc,51,51),(0x580ae1518bde0b0e96,53,53),(0x151b88c7a053bc9ca0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2619

namespace W113Vega13.C08.N2622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2009e,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x2c88a,0x110011000211,[.raw 2 0x35f5ff5 6 0x13702013402]⟩,⟨2,90353,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x2ad8f,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020139020b04]⟩,⟨2,77364,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013202]⟩,⟨2,28601,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,30845,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,74551,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x330f6,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2622.length) := [(2080,0,0),(3456,0,1),(3544,0,2),(4196,0,3),(4051,0,4),(4062,0,5),(4021,0,6),(4052,0,7),(4175,0,8),(3966,0,9),(4162,0,10),(4160,0,11),(3965,0,12),(2125,1,1),(4220,1,2),(4136,1,3),(3447,1,4),(3976,1,5),(4093,1,6),(4080,1,7),(3963,1,8),(4090,1,9),(4074,1,10),(4128,1,11),(4173,1,12),(2066,2,2),(3938,2,3),(3581,2,4),(4079,2,5),(4087,2,6),(4032,2,7),(4052,2,8),(4052,2,9),(3984,2,10),(4016,2,11),(3977,2,12),(1681,3,3),(4061,3,4),(4154,3,5),(3909,3,6),(3980,3,7),(4185,3,8),(3818,3,9),(3770,3,10),(3558,3,11),(3473,3,12),(16626,3,43),(0x10c570,3,48),(1998,4,4),(4202,4,5),(3964,4,6),(4083,4,7),(4295,4,8),(3977,4,9),(4135,4,10),(4003,4,11),(3866,4,12),(1816,5,5),(3893,5,6),(3803,5,7),(3537,5,8),(3954,5,9),(3937,5,10),(4081,5,11),(4209,5,12),(1952,6,6),(3905,6,7),(3858,6,8),(3895,6,9),(3931,6,10),(3865,6,11),(3958,6,12),(0xfaab4,6,34),(1949,7,7),(3774,7,8),(3928,7,9),(3898,7,10),(3946,7,11),(4007,7,12),(0x1bb87,7,43),(1699,8,8),(3983,8,9),(3936,8,10),(4114,8,11),(4280,8,12),(1957,9,9),(3876,9,10),(3852,9,11),(3859,9,12),(1907,10,10),(3836,10,11),(3815,10,12),(1805,11,11),(3639,11,12),(0x395a0,11,29),(0x92e4b3,11,35),(38034,11,43),(0x11fd05,11,54),(1778,12,12),(0x1c1429,12,53),(0x1ff55a,12,55),(0x25a48e,12,57),(13606,13,43),(0x9184f,14,35),(37813,14,54),(2324,16,43),(0x361f5,17,48),(0x654d1,18,54),(0x6796b,19,35),(75980,24,46),(73051,24,48),(0x26e94,24,52),(3042,25,43),(76246,25,50),(0x4f7b6,25,54),(99716,27,54),(88,29,43),(0x1ca0c,29,53),(0x558c1,29,55),(0x644ed,29,57),(8682,31,43),(7478,31,48),(27126,31,54),(2850,32,47),(0x8358e,32,54),(92850,32,56),(11809,34,43),(10081,34,44),(0x194400,34,50),(0x9a3c3,34,57),(0x8988e,35,36),(31730,35,43),(0x36c70,35,47),(0x9077f,35,54),(0x3844a,35,56),(0x4813f7,35,57),(0xedadd,36,47),(0x1e8fe1,36,48),(0xa9285,36,51),(0x176c34,36,53),(0x55962,36,56),(0x4cd5f,36,57),(1092,40,43),(11876,40,54),(18796,41,54),(5459,42,54),(549,42,55),(17408,43,47),(2580,43,54),(0xd4d10,44,48),(0x2764c,45,45),(0x7c585,45,47),(0x102aff,45,56),(0x86713,46,47),(0x83b26,46,50),(0x406c9,46,51),(0xde1d9,46,53),(0x116422,46,57),(0x50670,48,48),(0xe8a3f,48,50),(0x130d0f,48,51),(0xb4e68,48,53),(0xee928,50,50),(75069,50,51),(0x582d5,50,56),(0x3efb4,50,57),(0x81d0b,52,57),(0x201cd,53,53),(0x128980,54,55),(0x6726b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1968f,![1,-1,4,-3,-1,0,3,-2,-1,-2,-1,1,1]),(477,![1,9,-6,-40,-12,30,2,10,38,-7,-8,-27,-38]),(26893,![3,-2,3,1,-3,-4,-3,2,3,-1,1,-4,1])]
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
theorem conclusion : AffineWireTree.Solves t2622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2622

namespace W113Vega13.C08.N2623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x40473,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x228f1,0x110011000211,[.raw 2 0x35f5ff5 6 0x13702013402]⟩,⟨2,0x256f9,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,93699,0x120100111100,[.raw 2 0x37df55f 24 0x29339019635062b0529062632223c20321a03c211012e02]⟩,⟨2,79768,0x1020100111100,[.raw 2 0x1fdf55f 15 0x19391930192e012b0126190b012f02]⟩,⟨2,0x1afc8,0x110101001012,[.raw 2 0x35ddf77 21 0x136020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,51204,0x110100201100,[.raw 2 0x35dff5f 26 0x13902012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,44681,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013902]⟩,⟨2,61939,0x120100101100,[.raw 2 0x37df75f 21 0x1390219354b2e022b02260a2114190a140a0d6411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2623.length) := [(24463,0,0),(49671,0,1),(49475,0,2),(48410,0,3),(50771,0,4),(51437,0,5),(51877,0,6),(49709,0,7),(49620,0,8),(50132,0,9),(50410,0,10),(50519,0,11),(49009,0,12),(25322,1,1),(50206,1,2),(50387,1,3),(49726,1,4),(50008,1,5),(49904,1,6),(50294,1,7),(50891,1,8),(50169,1,9),(49827,1,10),(49656,1,11),(50104,1,12),(25261,2,2),(48909,2,3),(50244,2,4),(51148,2,5),(51730,2,6),(48930,2,7),(49852,2,8),(49491,2,9),(49720,2,10),(50388,2,11),(49486,2,12),(0x66c3b,2,25),(24654,3,3),(51527,3,4),(51180,3,5),(51043,3,6),(49067,3,7),(49594,3,8),(49654,3,9),(50617,3,10),(50889,3,11),(49581,3,12),(0x270a7,3,25),(43112,3,43),(0x34da7a,3,46),(0x1dd18a,3,48),(0x5a93ce,3,57),(25489,4,4),(48603,4,5),(48950,4,6),(50248,4,7),(50316,4,8),(50253,4,9),(49701,4,10),(49816,4,11),(51620,4,12),(0xb52ab,4,54),(24497,5,5),(48814,5,6),(50898,5,7),(50532,5,8),(50354,5,9),(49675,5,10),(49459,5,11),(50767,5,12),(24757,6,6),(50112,6,7),(50017,6,8),(50007,6,9),(49193,6,10),(49684,6,11),(51282,6,12),(0x1e142,6,25),(0xe0da4,6,48),(0x503c5,6,54),(25244,7,7),(50303,7,8),(50179,7,9),(50541,7,10),(49799,7,11),(48458,7,12),(19434,7,43),(0x6eab8,7,54),(25851,8,8),(50019,8,9),(49488,8,10),(48885,8,11),(48884,8,12),(25026,9,9),(50290,9,10),(49991,9,11),(49373,9,12),(25323,10,10),(50419,10,11),(50391,10,12),(25479,11,11),(51325,11,12),(7949,11,29),(57830,11,43),(0xd1444,11,46),(25208,12,12),(0x369173,12,35),(0x88396,12,53),(3570,13,43),(0x6f053,13,54),(0x2b0c5,14,35),(16964,16,43),(0x5bad1,16,53),(0x4916e,17,48),(65111,17,54),(60848,17,57),(0x6a738,19,35),(0x4d3b6,19,55),(87546,23,54),(0x19249,24,24),(45472,24,48),(0x7e778,24,50),(0x39729,25,39),(67287,25,44),(58947,25,46),(46085,25,50),(0x25912,25,52),(0x2208b,25,53),(0x404f5,27,54),(88135,29,44),(19205,30,43),(0x32f4b,31,54),(474,32,54),(0x2264a,32,57),(0x154df2,34,50),(0x1bca0b,35,36),(0x1a5da,36,43),(0x45834,36,44),(0x47ce2e,36,46),(0x3175e5,36,48),(0x727a3,36,50),(0x5564f,36,52),(0xf557c,36,53),(0x3f3d4f,36,57),(678,38,43),(36043,38,54),(60897,43,44),(45240,43,45),(2089,43,46),(9749,43,47),(0x35c14,44,44),(0xba8ed,44,46),(0x154a00,44,48),(0xafd67,44,54),(0x161d57,44,57),(0x53ee4,45,45),(0x34793,45,46),(0xc1462,45,47),(0x33f6f,45,56),(0x212f5,46,51),(0x1cbd09,46,55),(0x56f5b,48,48),(0x12e956,48,51),(0x49425,48,55),(24463,53,57),(0x2c154,54,55),(0x3f832,55,56),(0x3197a9,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(897,![17,-3,40,-18,-18,7,33,-18,1,-10,-25,-6,-1]),(617,![4,12,-6,-15,-11,8,-10,25,40,8,-10,-36,-39]),(331,![39,-4,28,40,-31,-40,-39,22,9,9,-11,-14,33]),(493,![18,-23,-5,-18,-40,12,-1,24,-33,13,26,15,-20]),(6026,![40,-1,-17,-16,30,-17,1,-1,-17,-2,-10,-10,-6])]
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
theorem conclusion : AffineWireTree.Solves t2623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2623

namespace W113Vega13.C08.N2624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x142ccaab0384c0c3ca3966,0x111021000011,[.raw 2 0x357dff5 25 0x12f022d38322d022b6424021f021928180211020f120e6915]⟩,⟨2,0x680efd343ab4f99213884,0x110011000211,[.raw 2 0x35f5ff5 6 0x13702013402]⟩,⟨2,0x10868b69f254e666c2156c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d38322d022b6424021f021928180211020f120e6915012f02]⟩,⟨2,0x4401bfe9d569a2df3772,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13402013702]⟩,⟨2,0x9a1a3319415c3ae536470,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x3381665436bd721096e16,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x81e899d13d512216c9cec,0x110012000111,[.raw 2 0x35f7fd5 10 0x1370201380134012e06]⟩,⟨2,0x6122e9aaab81f8e895462,0x100102111100,[.raw 2 0x37df55f 10 0x1380137013406012e02]⟩,⟨2,0x38b239715fa28d90f9d0c,0x100102111000,[.raw 2 0x37df57f 10 0x1380201370134012e06]⟩,⟨2,0x931d004a61f3b8e7e56,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380134012e06013702]⟩,⟨2,0x4e4a90026822bd0abcf2a,0x100101112000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0xce29183ed66a4e99bbb6c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x79815d0f1b2270155792,0x110101010012,[.raw 2 0x35dddf7 31 0x7d381937193619307d2d062b012a02ac240a20781d280e140d02de19013302]⟩,⟨2,0x74441938db87bb8baa7e4,0x1011010200111,[.raw 2 0x1d77fd5 31 0x19350e2b032a0126058a220a1a1416018c15018214780e0a0d05d517013802]⟩,⟨2,0x7cc49608d200e53dfa87c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2624.length) := [(0x3a7d14d21111804f728cac,11,14),(0x1b73b4b112664b160ffcc,13,43),(0x2f23661f7248fe132b30f0,13,45),(0xab7c99bc8b0fb6c2d164a,13,54),(0x11716915004a57e511282,13,56),(0x4458bad31ebb10cfc4114,14,14),(0x232a694f66331dd9c75a56,14,54),(0xbb5782acf8ca326bdd7e,15,43),(0x11fc541159b214d1ced6b8,15,48),(0x41734314c72f94f714160,15,54),(0x23d32d74ec55007f57dfa,16,43),(0x16081a2a3a49a4b3b6c36a,16,45),(0x3829b8c638a920e02a490,16,46),(0x40d04100ac5c8f93c609c,16,48),(0xd160c85dbe445cce2e99c,16,50),(0x114f494b519d5c99e157ec,16,53),(0x47d0b451124853749b394,17,19),(0xa9c2232a196a9e0907186,17,54),(0xac04669d540b28622caf8,17,56),(0x1a8eb6d5d83d4b8d5643b0,18,56),(0x18b693e096dde746dc5a24,19,51),(0x103b5e16f9d12ce4c2acd0,20,24),(0x9ff4b564e9dd50d9d80a4,20,25),(0x1ea2a709589f831894250,20,43),(0x30ebb2c61915de4ed70fb4,20,45),(0x135c23ef36b8948702e8dc,20,48),(0x338cd66b4bd8f988d494c,21,34),(0xbe4f4a7cea8321af653ec,23,34),(0x6695c6579a2d1fd1e64b0,24,24),(0xe1e688935216d7c59296,24,43),(0x112802795b7bc768621be4,24,46),(0x2bd293271c44ca9dea1934,24,48),(0x1663d987f33b19a657093a,24,50),(0xe25e13cdb0608fafd52ec,25,29),(0xc7b996f58bfd36439c980,25,34),(0x11485aca57d46f7cbfb26,25,43),(0xe1aebd3c3c4727fff3fe,26,43),(0x1c31cce4d6dc30f8563660,26,54),(0x10334dcc09eb05d53debcc,27,36),(0x1abc2fd4199369c38eecc,29,31),(0x3cb01780687833e8f135ac,29,36),(0x109ad608109edaa660658a,29,48),(0x1d9bb55e73fe548928e6d8,29,56),(0xa61b9c9df9a8a139d11e,30,43),(0xb9d21e85667bd695fe532,30,54),(0x2f36d01f92625641ca420c,31,34),(0x105d569aa9f05e68fdc4a,31,43),(0x101747edb622b5b4b77268,32,48),(0x9007a2dbdb6fbe15ca8d4,32,53),(0x9b958ac91c58446bcd6dc,32,54),(0x1afea4fb5b8ba2b78ffaf2,33,54),(0x35ba6e44074dc28df20f2,33,56),(0xc2818135dde3363f012de,36,39),(0x75ddaf75a49b4c5cf295c,36,50),(0x4e5604f5c1467e11fb1c20,36,53),(0x21c5decfe35b9a033aa7b,38,54),(0x1cef32582a0faf3d5c5b9f,39,50),(0x4440963f51248651d815,40,43),(0x3c515e3dc2d536c62c79,40,47),(0x9e7636f252da2e4a742a,40,53),(0x339e6c3fad112ad26932d,40,56),(0x1b2dd7ddbeb67bf6286e1,41,45),(0x3484c0b2e40fb9bdeb9cd,41,46),(0x1153642e448bb234ff741,41,48),(0x4c82443c5f0dd8573c32,41,53),(0x14b866974cc424a8a0106,41,56),(0xd33c2ad2f043102a3423,42,53),(0x4c2a6a3f0932252b051d5,42,55),(0x258222b5f3f12539ee3a9,42,56),(0x2b6ee8930e6d91d73551,43,43),(0x14f0082dfd128877ff92f,43,45),(0x989127f92c0cf3cb4c3cc,45,45),(0x170cf105ba7b6c624499f8,45,53),(0x75effcf36f6752d0f752b5,46,47),(0x11eaa57718e49554123108,48,48),(0x434660868eaf64fc3d85c8,50,50),(0x48992e80e3e3af0612652,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2624

namespace W113Vega13.C08.N2629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,16771,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x3478b,0x111021000011,[.raw 2 0x357dff5 12 0x12f0201380136012c022408]⟩,⟨2,0x226e3,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e0201370135012c0223020c0a]⟩,⟨2,0x29e5d,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380136012c022408012f02]⟩,⟨2,0x381c1,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,19352,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,66484,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,30604,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1ab58,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2629.length) := [(832,0,0),(3148,0,1),(4399,0,2),(1830,0,3),(4706,0,4),(3795,0,5),(3105,0,6),(4581,0,7),(4910,0,8),(4857,0,9),(4940,0,10),(1500,0,11),(1686,0,12),(2461,1,1),(4471,1,2),(3212,1,3),(3502,1,4),(4358,1,5),(4285,1,6),(3064,1,7),(4059,1,8),(4059,1,9),(3933,1,10),(3196,1,11),(3311,1,12),(1745,2,2),(5024,2,3),(4799,2,4),(3283,2,5),(3517,2,6),(3300,2,7),(3548,2,8),(3524,2,9),(3489,2,10),(4289,2,11),(4994,2,12),(1604,3,3),(4520,3,4),(2558,3,5),(2440,3,6),(4975,3,7),(6228,3,8),(6197,3,9),(3471,3,10),(535,3,11),(3009,3,12),(0x22bd37,3,48),(1402,4,4),(3833,4,5),(4849,4,6),(3343,4,7),(4150,4,8),(4151,4,9),(2756,4,10),(3200,4,11),(4600,4,12),(2612,5,5),(4733,5,6),(3196,5,7),(2383,5,8),(2396,5,9),(5341,5,10),(5222,5,11),(2606,5,12),(1795,6,6),(3451,6,7),(2956,6,8),(2963,6,9),(5055,6,10),(4075,6,11),(2506,6,12),(0xc66fc,6,16),(0x2a97a,6,48),(2510,7,7),(4290,7,8),(4298,7,9),(3268,7,10),(4631,7,11),(4886,7,12),(2256,8,8),(4522,8,9),(2269,8,10),(4297,8,11),(6169,8,12),(2273,9,9),(2299,9,10),(4293,9,11),(6171,9,12),(2163,10,10),(6052,10,11),(3671,10,12),(0x526898,10,58),(1271,11,11),(458,11,12),(53457,11,16),(0x2c225b,11,45),(0x3f706,11,46),(1411,12,12),(0xa6317,12,25),(0x193abd,12,58),(0x5d64f,14,58),(0x2cf95,15,58),(0x18b8e,16,25),(70906,16,35),(0x26259,16,45),(0x33bf4,17,45),(0x50c13,17,46),(0x2d8bf,18,25),(0xa9b3e,18,36),(0x20a1f,20,58),(6787,21,58),(49971,24,45),(0x3440f,24,48),(0x3bd81,25,29),(0x98a86,25,34),(0x7f7bf,25,46),(0x6c3f2,25,55),(76407,29,30),(0xfb6d0,29,36),(0x32903,29,44),(0x1cc56,30,34),(0x6375c,30,46),(0x92e24,32,36),(0x5cb97,32,44),(0x98262f,34,36),(0x345662,34,54),(0x17ad37,35,36),(0x955b4,35,44),(0x158deb,35,46),(0x6e690,35,47),(0x15f244,35,53),(2651,36,43),(0x2049f5,36,48),(0x1a2cb9,36,52),(0x46a234,36,53),(0x1ead91,36,55),(0x6d22a,36,56),(89481,43,44),(29210,43,45),(33831,43,58),(0x289167,44,45),(0xcacdc,44,50),(0xb98ca,44,52),(67796,44,53),(0x5cfab,44,54),(0x6160a,44,55),(0x6f1ce,45,48),(95404,45,53),(34950,45,54),(0xe08a6,45,55),(0x28525b,45,58),(0x179264,46,48),(0x183db6,46,54),(0x64cd4,46,58),(27041,48,48),(21496,48,53),(0x2faef8,48,54),(0xb0418,48,56),(0x5d6e1,48,58),(0xbb9c8,52,58),(0x3be33,54,58),(0xf9f91,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24724,![1,-1,-4,1,3,0,-3,2,-1,-1,1,1,1]),(51,![37,1,6,36,-33,-2,10,3,-4,-3,-38,37,40]),(88,![4,-27,-15,-10,40,9,-18,3,-34,-34,24,28,-10]),(1451,![7,-40,-2,16,20,-22,-19,20,12,12,-13,-26,10]),(467,![32,1,-4,16,-20,4,-20,8,-2,-2,-25,40,27]),(261,![38,0,-30,40,19,-2,-3,-8,-30,-30,-6,40,40]),(376,![5,-12,10,37,-5,-32,-27,26,36,36,-40,-20,37]),(1235,![11,-40,-18,-7,1,18,-6,30,-8,-8,-2,-16,-7]),(459,![5,-22,16,6,-40,5,13,14,26,26,-22,-38,6]),(350,![16,29,2,12,-30,1,40,-27,-4,-4,1,20,12]),(219,![5,-18,-16,-8,-32,10,-4,34,0,0,11,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t2629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2629

namespace W113Vega13.C08.N2632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,50182,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x1c4cb,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,6028,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x40477,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,0x22dfd,0x111021000011,[.raw 2 0x357dff5 12 0x12f0201380136012c022408]⟩,⟨2,53514,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e0201370135012c0223020c0a]⟩,⟨2,0x28608,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380136012c022408012f02]⟩,⟨2,50613,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1f12e,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13c013a01370601390223020c06]⟩,⟨2,24954,0x1101001211011,[.raw 2 0x177dd75 14 0x1390223020c06013c013a013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2632.length) := [(2484,0,0),(6044,0,1),(4807,0,2),(5408,0,3),(2895,0,4),(4043,0,5),(5601,0,6),(4720,0,7),(5120,0,8),(5730,0,9),(5093,0,10),(4270,0,11),(4303,0,12),(2212,1,1),(4059,1,2),(4944,1,3),(4972,1,4),(4182,1,5),(4675,1,6),(4994,1,7),(3885,1,8),(4134,1,9),(5083,1,10),(4996,1,11),(4034,1,12),(2283,2,2),(4165,2,3),(5476,2,4),(4880,2,5),(4125,2,6),(4854,2,7),(4384,2,8),(4149,2,9),(4707,2,10),(4876,2,11),(4630,2,12),(2044,3,3),(5403,3,4),(4751,3,5),(4468,3,6),(4763,3,7),(4156,3,8),(4489,3,9),(4584,3,10),(4353,3,11),(4235,3,12),(56207,3,43),(0x9fc17,3,60),(1709,4,4),(5130,4,5),(5288,4,6),(4553,4,7),(5552,4,8),(5223,4,9),(4757,4,10),(5194,4,11),(5617,4,12),(2554,5,5),(4568,5,6),(4587,5,7),(4793,5,8),(4432,5,9),(4471,5,10),(4996,5,11),(5205,5,12),(2279,6,6),(4847,6,7),(4071,6,8),(4334,6,9),(4747,6,10),(4600,6,11),(4188,6,12),(0x1415fd,6,48),(0x184045,6,53),(2240,7,7),(4991,7,8),(5086,7,9),(4482,7,10),(4369,7,11),(4792,7,12),(2031,8,8),(3814,8,9),(4914,8,10),(5268,8,11),(4467,8,12),(1912,9,9),(5113,9,10),(5389,9,11),(4185,9,12),(2222,10,10),(4027,10,11),(4502,10,12),(0xbae0e,10,60),(1706,11,11),(4851,11,12),(0x23dd80,11,56),(2468,12,12),(0x3f8dd,12,24),(0x61c20e,12,36),(0x1d31b,13,60),(0xda74d,14,46),(0x2d5c7,14,60),(0x1cb3d,16,31),(10659,16,43),(0x24fc8,17,46),(0x97fcd,18,36),(0x7e7f9,18,47),(0x803b8,20,60),(4640,24,43),(0xc6d48,24,48),(60565,24,52),(0x2236b,24,55),(0x63abc,24,56),(11147,25,29),(0xcbefd,25,34),(0x5a2a4,25,46),(9969,29,31),(0x1e6a4b,29,36),(0x3b4ce,29,47),(0x3e3c9,29,57),(0xa5d89,29,60),(0x4a292,31,46),(19119,31,48),(0x213f8,31,53),(0x3a64a,31,58),(0x57231,31,60),(86510,32,36),(0x544b8,33,60),(0x2f2173,34,36),(52511,34,43),(0x1f5552,34,54),(0x69c19,34,55),(0x7daa63,35,36),(0x119c44,35,47),(67913,36,43),(0x55047,36,48),(0x19afe2,36,52),(0x247011,36,55),(0x59306,36,56),(28450,38,60),(36877,40,60),(818,43,43),(8213,43,44),(0x1ba65,43,46),(38072,43,53),(15301,43,57),(0xe23d3,44,54),(0x16f9c7,44,55),(0x9b231,44,56),(0xa3c1f,46,48),(0x8b7bb,46,51),(0x6f5ab,46,54),(0x18fc43,46,55),(0x42962,46,60),(0x5d127,47,56),(0x1f5cf,48,53),(0x1b9b4,48,54),(17226,48,55),(0x116d97,53,55),(0x12038e,53,56),(68473,53,60),(0x8724d,54,58),(0x78e5b,55,55),(0x31f15,55,60),(0x3a27d3,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16288,![1,4,4,-4,-4,1,2,-3,1,0,-2,1,0]),(181,![4,7,-5,-39,29,10,-23,1,1,6,-12,-40,-14]),(0x20aed,![0,4,1,-4,-1,1,0,-1,-1,-1,0,3,0]),(988,![0,40,7,-35,-11,9,-2,-12,-6,-6,-3,30,4]),(500,![25,-28,-20,-13,26,1,-19,17,-35,-40,16,30,-15]),(369,![12,-9,17,-40,2,-14,-35,4,18,9,3,-27,-18]),(348,![40,22,-13,10,-18,-24,14,2,-9,9,9,-7,-22])]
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
theorem conclusion : AffineWireTree.Solves t2632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2632

namespace W113Vega13.C08.N2634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x60cedcb530d8fea0f2fc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xdecf49d90023b9cb77e0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x53bdbb5ade1cbd1fe368,0x1020100111100,[.raw 2 0x1fdf55f 39 0x4f13d643801af3701e13001af2e01e12d0e2b042a01fa20141d1e10280f018c0e05a31b012f02]⟩,⟨2,0x5b5a582a54d3af6168bc,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13d0219300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0x3279c4cc7d5ab917c2fc,0x121011000011,[.raw 2 0x3775ff5 39 0x12f0204f13d643801af3701e13001af2e01e12d0e2b042a01fa20141d1e10280f018c0e05a31b]⟩,⟨2,0x204e2a269c6054a4f780,0x20110101100,[.raw 2 0x3fd775f 12 0x13202013c0135012e022308]⟩,⟨2,0x6939b0e049db485b74ac,0x1101001210001,[.raw 2 0x177ddfd 8 0x13c022304012702]⟩,⟨2,0x45bd6d540eb0b5c954e4,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13d0206040137020b020106]⟩,⟨2,0x50bc74e466d19df8a138,0x1101001110002,[.raw 2 0x177d5ff 15 0x13c02230401390138013701270209]⟩,⟨2,0x19127dc64c8676624194,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,0x519c24785a03e18e299c,0x110210000111,[.raw 2 0x35f7fd5 12 0x137020b020106013d020604]⟩,⟨2,0x5e9f8191e08f047d228,0x1020010001111,[.raw 2 0x1ff7f55 23 0x13802053d053a05360532052f05250a230420061d1413]⟩,⟨2,0x4d018ead8dd9ff7279f4,0x1012010000111,[.raw 2 0x1df7fd5 25 0x1e3d1e3b0a370a300a2e0a2d012b02140410160e4115012c02]⟩,⟨2,0x1f3c30b634fb4893e58,0x1021011000011,[.raw 2 0x1f75ff5 38 0x12e0202f73d03c235039031112b012a012606d22202ca200a1c0a160a110a0f01960e0a941b]⟩,⟨2,0x9d239235f85038534ddc,0x110011020111,[.raw 2 0x35f5fd5 25 0xa360a350a2f052d012b0a24041e040e0a0b1e061415013d02]⟩,⟨2,0x10b82b7e59c231befc0c,0x10110001112,[.raw 2 0x3dd7f57 15 0x1390138013701270209013c022304]⟩,⟨2,0x6c1de342486eacc4ad98,0x1121001010011,[.raw 2 0x177ddf5 12 0x13c0135012e022308013202]⟩,⟨2,0x6c683efbef81650e9a08,0x120100111100,[.raw 2 0x37df55f 38 0x2f73d03c235039031112b012a012606d22202ca200a1c0a160a110a0f01960e0a941b012e02]⟩,⟨2,0x25e8330caa4eea09ecd8,0x1010020001111,[.raw 2 0x1dfff55 12 0x138020136012f012c022408]⟩,⟨2,0xfd4fbc87c080235959c,0x1021010100001,[.raw 2 0x1f777fd 18 0x13d013a01380137012f02230c0135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2634.length) := [(0x1f14f560092b36d5dcf8,13,43),(0x3d2c38667eb03cfcf878,13,45),(0x21dee91244591e6e5ea80,13,56),(0x222cfb55698e1c5ab8f48,14,35),(0xf0d92ea8b43f9ae7fccc,14,47),(0x18614e144f68413dcf00,14,56),(0x100b177fc2d2d381f2ac,15,43),(0x101e636855b051f4a1900,15,45),(0x12606603ee209628b22ec,15,48),(0xa107d36f5feccf2a02f8,16,30),(0x2b6d77e30713ee97ba74,16,43),(0xc3107300dde9ec3204dc,16,48),(0xc53216f4cb2db4ef9920,17,48),(0x14d8829d9aeab5b28b7c,18,43),(0x49e731450692e64f0f20,19,44),(0x45d487961a4f9b070ef8,19,48),(0x8fc7da67769cf03bf270,20,48),(0x7ff1c9e818d4022fd434,22,56),(0x2a6b3f31801beb1bd734,23,44),(0x2086b5dd17fdd6db6ebc0,23,61),(0x18f061a1f0adcb4524728,24,36),(0x89b700307e2aa502578c,24,48),(0xd927292312724152a66c,24,61),(0x88d00a9f63050d19a4d8,25,29),(0x4d34bda934d5eab872c,25,43),(0x1351249986e52b6a64c20,25,44),(0xf3d1ede01161b3c9a44,25,54),(0x26163bf4f4973c10c3c54,25,59),(0x12841fcfe85606b144af8,26,35),(0x1ab1ea8ab604f3ab0abb8,26,36),(0x1987cb3f73a11e0d9bff0,26,45),(0x9a5f8f1cb5e26714b89c,26,48),(0x2e55b082bb766d89e60c,28,48),(0x1c3f16364ea0e41db278,29,31),(0x1207d8cfe1287a7059770,30,30),(0x6329b51f0c060f8ba510,30,36),(0x12def636a59acd2dd152,30,43),(0xd892fdf1ca3241d16ca0,30,53),(0x2763e4a971c6b00152938,30,55),(0x37044551338a04abc5a0,31,32),(0x17251436764bf1f6069ec,31,47),(0x8609a4cdee9d3d953aa0,32,36),(0x10d5840a63570d192a1ac,32,44),(0x510a1ce5fddfe6f657bc,32,53),(0x1844cef6a88d3599fe070,32,61),(0xebfe0f91880817def264,33,53),(0x269a313fc19dff68e224,35,40),(0x4b5845c5c0898cd34534,35,41),(0x23fd935a18c29090af54,35,42),(0xcc3bddb8c603d0579c,36,38),(0xe7a5f6ad8cc7e4f6692a,36,43),(0x844478389193405e176,38,45),(0x22f8523ee6738bcfea770,39,55),(0xe59479e680218d71bf,40,43),(0x21f0ec2c1cde1d8038b8,41,44),(0x626d97202e048f5ca6e,41,53),(0x332be7c03c0c60bb238,41,59),(0x1d77369b01e765e08152,42,48),(0x12f8ab32be09228cf6d6,42,53),(0x21374126ccd6cd12a1c,43,43),(0x55d513a90b527a61ccc1,43,44),(0x2f5afb26e878b426cbb,43,45),(0x191006e31939013abd1,43,48),(0xf0ca86713d714755538,43,56),(0x4e535a6c5fc94d7069ec,46,47),(0x4c333b2d229f47a22c40,50,55),(0x1252dc2ae10da664982f0,52,61),(0x1867060e596450b38b4c,54,54),(0xd630b5f7dea33b4cf73a,55,55),(0x4d4c435978dee442f574e,55,59),(0x2c5ba0f6c72a8ae98072,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2634

namespace W113Vega13.C08.N2635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x23848,0x20110101100,[.raw 2 0x3fd775f 12 0x13202013c0135012e022308]⟩,⟨2,98580,0x110011000211,[.raw 2 0x35f5ff5 6 0x13d02013402]⟩,⟨2,16034,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,3732,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13202013c0223020106]⟩,⟨2,0x224e2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,27375,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b013a013806012c02]⟩,⟨2,50000,0x1101001210001,[.raw 2 0x177ddfd 8 0x13c022304012702]⟩,⟨2,89547,0x1101001210011,[.raw 2 0x177ddf5 10 0x13c0223020106013202]⟩,⟨2,37081,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,77924,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,0x1e770,0x1121001010011,[.raw 2 0x177ddf5 12 0x13c0135012e022308013202]⟩,⟨2,0x26f3d,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,20653,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩,⟨2,8746,0x10210101100,[.raw 2 0x3df775f 8 0x13202013c020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2635.length) := [(2241,0,0),(4628,0,1),(5064,0,2),(4033,0,3),(4397,0,4),(4070,0,5),(4745,0,6),(4158,0,7),(3290,0,8),(4313,0,9),(4173,0,10),(4268,0,11),(4194,0,12),(2567,1,1),(5088,1,2),(3163,1,3),(4513,1,4),(4120,1,5),(4347,1,6),(3638,1,7),(4948,1,8),(3963,1,9),(4009,1,10),(4308,1,11),(4336,1,12),(0x53425,1,46),(1863,2,2),(3659,2,3),(3999,2,4),(4837,2,5),(3269,2,6),(4335,2,7),(5779,2,8),(4103,2,9),(4222,2,10),(3589,2,11),(3335,2,12),(2907,3,3),(4310,3,4),(4736,3,5),(5168,3,6),(4920,3,7),(3900,3,8),(4340,3,9),(4665,3,10),(4514,3,11),(4590,3,12),(0x81204,3,36),(36715,3,43),(0x1b3e98,3,45),(0x4f017,3,48),(2270,4,4),(4364,4,5),(3120,4,6),(4729,4,7),(3934,4,8),(4750,4,9),(4508,4,10),(3563,4,11),(3719,4,12),(1929,5,5),(5481,5,6),(3992,5,7),(4530,5,8),(4060,5,9),(4298,5,10),(4833,5,11),(5129,5,12),(1973,6,6),(5013,6,7),(5095,6,8),(4452,6,9),(4276,6,10),(4311,6,11),(3499,6,12),(0x1771dd,6,53),(2202,7,7),(3899,7,8),(4435,7,9),(4504,7,10),(4795,7,11),(4956,7,12),(1888,8,8),(4440,8,9),(4007,8,10),(5720,8,11),(5642,8,12),(2080,9,9),(4704,9,10),(4311,9,11),(4413,9,12),(2183,10,10),(4959,10,11),(4854,10,12),(1446,11,11),(3157,11,12),(1655,12,12),(0x792b7,13,56),(26353,16,43),(0x388f3,16,48),(95064,18,56),(0x32bbf,19,56),(0x20086,20,48),(0x4cc0c,24,35),(12900,24,43),(0x20bcb,24,44),(0x577ec,24,45),(0x5d854,24,48),(22137,25,29),(0x20432c,25,35),(0x1a9d4,25,46),(0xd59e6,25,60),(14473,29,53),(0x23841,29,61),(0x252bb,31,35),(0x289b1,32,44),(0x19a62,32,57),(2737,33,56),(38670,34,36),(0x28177c,35,36),(0x2134e5,35,47),(0x260605,35,53),(0x22a70e,35,56),(23664,36,43),(96323,36,44),(78002,36,47),(12385,36,53),(0x23d259,36,59),(273,38,43),(138,40,43),(36301,43,44),(27805,43,46),(33947,43,47),(18789,43,53),(26481,43,55),(50695,43,60),(0xef1b9,44,50),(0xb7e95,44,54),(0x166f91,45,55),(0x86458,45,57),(0x10ceee,45,59),(0xa5656,46,47),(0x5ac5d,46,53),(0xc2bff,46,54),(0x78ecb,46,56),(0x19fb7d,46,57),(0xbccbe,46,59),(31192,46,61),(44492,47,61),(0x11623f,48,56),(0x891e6,48,60),(0x5808f,50,55),(0xbf307,53,57),(0x63e38,53,60),(0x446bc,56,60),(0xf6e8d,57,58),(0xcb286,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81,![13,11,-24,-1,-12,15,-40,10,20,13,-2,-13,-25]),(11471,![1,1,0,0,0,1,-2,0,-1,0,-2,4,2]),(118,![10,10,2,-5,-3,8,-19,0,-13,1,-18,40,16]),(320,![13,26,10,-5,-40,14,33,-8,24,-24,-11,7,-14]),(706,![8,-14,-24,3,11,16,4,15,-14,-40,16,12,-14]),(343,![40,0,-9,-8,22,-40,1,-16,18,-10,-7,4,-3]),(50770,![3,0,-3,-4,-3,-1,3,3,-4,4,1,0,0]),(683,![13,4,-27,0,-20,17,-3,12,40,-20,11,-39,-39]),(1337,![16,26,-9,-3,-15,13,27,-5,-5,-39,-3,40,-1]),(881,![1,34,19,-40,-2,-8,-25,-15,19,4,-8,1,0]),(3265,![40,-8,-15,-10,21,-27,-3,-3,-10,2,0,4,-16])]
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
theorem conclusion : AffineWireTree.Solves t2635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2635

namespace W113Vega13.C08.N2637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3c4402bf6bcc4bff2f0fac,0x110101020001,[.raw 2 0x35ddffd 16 0x13c013b013702090801390136012d06]⟩,⟨2,0x157ce1dfc4f8a33855b11e,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1210b3f5d9737eadd0fcf2,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x3e78b87f8fa0ddfaa764f4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x20f3fccb9ef8558fe67606,0x1020100111100,[.raw 2 0x1fdf55f 17 0x13c013b01370234012d020a020d012f02]⟩,⟨2,0xbad4dff9d8bf0c1a6962a,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x163919c7c6dd6cbe852cea,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,0x3e6353943f8b6615e35474,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x77dba54f87e9672ed0474,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2f3db0acd1c2e1f8123d74,0x120101010001,[.raw 2 0x37dddfd 14 0x13c013b0137020908012d020904]⟩,⟨2,0x1a1d8a89fb16dc7af6f956,0x1101001210011,[.raw 2 0x177ddf5 12 0x13c013a0133020108013202]⟩,⟨2,0x2a4789a42ab68773c2d686,0x1121001010011,[.raw 2 0x177ddf5 10 0x13c020c020906013202]⟩,⟨2,0x2262a692f526b37339c9bc,0x120100111100,[.raw 2 0x37df55f 10 0x13c0134013106012e02]⟩,⟨2,0xbe0d6ce33624595cb8b40,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x154a4d55b82d200c3212f4,0x10210001111,[.raw 2 0x3df7f55 13 0x1390138013701270209013a02]⟩,⟨2,0xa1cd5dc828dd0075e08cc,0x20110101100,[.raw 2 0x3fd775f 10 0x13202013c020c020906]⟩,⟨2,0xd4be0698fb327501fbbc0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13202013c013a0133020108]⟩,⟨2,0x1397bc33329faad4a44b88,0x1101001210001,[.raw 2 0x177ddfd 10 0x13c013a013306012702]⟩,⟨2,0x13d59e268ce49eb890608e,0x110121000011,[.raw 2 0x35ddff5 12 0x12f02240401380136012c06]⟩,⟨2,0x1f501429e1bd743ee946a8,0x110110000102,[.raw 2 0x35d7fdf 16 0x137020b04013c01330130012e012c0a]⟩,⟨2,0x94cd1dbd3afc932a7b460,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2637.length) := [(0x188f5030150cace5c0c40c,3,40),(0x1e756824d4275dfc27eb8a,13,51),(0x4d9348162f28b615db2376,13,56),(0x1f06fb6dbb61a559315fe0,14,14),(0x185c932fa43781d3c7e934,14,31),(0x2d8ab7aecb8346018f06b0,15,59),(0x728ce9d9051b5bc775a1c,16,16),(0x1b2f635ff21f8ad7c50e4,16,30),(0x411d1367aaca34b3d6b5f8,16,31),(0xc329fdfe5019a4883b777c,16,35),(0x4b8272c781c8a9accc8fbe,16,48),(0x8f44dc0df3283323bdafda,16,60),(0x17d55863dd4d0b470c9e3c,17,17),(0x795abccdd8b6f0f5353476,17,48),(0x703f0441622abcd8ddb88e,17,59),(0x3a0c378f5fc570c5fa3a8,18,56),(0x1204109bcf42856d944a32,19,45),(0x4c761d1477d7288a4880dc,20,48),(0xa8e9ca83893b17ebf2d6ba,20,55),(0x3abdea23fa07d49141cf1c,22,46),(0x41b848822a00b9202d5f78,22,56),(0x2bc496ff48a89ea16c8a60,24,48),(0x3e2481c111a17472374a8a,24,59),(0x433134693a312c3982184,25,25),(0x4ef3464bb9e7bea98b2120,25,34),(0x5b73bfe4544c7f86464de8,25,47),(0x1fc5cb88704f93999d9a6a,25,54),(0x434df9f0f6edffb9751a56,26,56),(0x867b18507b72729375f766,26,59),(0x3fbb72cbf50125e99c4fde,28,60),(0x44a2b67047926387f90f42,29,55),(0x79a5713f7a015608fe4350,29,60),(0x2fa6aa47f2d43ac2faeefc,31,53),(0xddec1d04f2254440d24eec,31,60),(0xa6f2dcfdb52b6c3ca5d57c,32,44),(0x4be67483b9658b13b3ae6a,32,55),(0x3b669b7bca84dde41aeea4,33,60),(0x21be927b1792a89a5e4950,34,43),(0x8f27eed2a713f86272860,35,42),(0x18e506a226b9662056028a,38,44),(0xe0d73ef9020e5d07e8bf6,38,55),(0x25dcb6351da758e508606,38,57),(0x2b7eb6c7613b6a2c40e04,38,59),(0x2ea4d2ae73e0ee3ae0b50,40,44),(0x13c14babd238cf7c0e94c9,40,60),(0x36456c3783df096bf7923,41,60),(0x58a8d1ac596965be50c38,42,48),(0x9c78c4df0520b1c629ea3,42,60),(0x10d9184a0ad625747d750,43,43),(0x43f3f180189abdbe50ca2,43,46),(0x22fa6214f99e8b5307d2de,43,47),(0x129dd329595c262a6f47f5,43,54),(0x18af0a2137bf92fa70394a,43,56),(0x31b42d4e941742bcadc790,43,59),(0xd346908a45a243f9bfaf04,44,46),(0x1690d24263cb6635c85d69d,45,51),(0x1bb1d40cc7a7c9338d24c0,46,46),(0x9175cbd8167bb1edef706d,46,57),(0x400d23dd51d6a95a8ac201,48,48),(0x8267aebb39c375084a5f6e,48,53),(0x68d9fb620807a0582e3fd5,48,54),(0x4c8829b839ca337dd42914,49,55),(0x1cf1188535e3fe42de8c5de,50,50),(0x862a33dfa15c1cebe9d094,50,55),(0x23b1ae3880252f1685abd7,51,54),(0x4cfb4da3eef3ebd8648418,51,56),(0x8f617f0a20de7b938673be,53,55),(0x1048cc87c399b5022e55c45,53,59),(0x6a7f00fac88bc12cc8ce91,54,55),(0x1215f5a7a1c28c01a293603,54,57),(0x7cbe936a0cfd1e671608,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2637

namespace W113Vega13.C08.N2639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x913da7923d0c38d63a,0x1101021010011,[.raw 2 0x177ddf5 12 0x13d0136012f022408013202]⟩,⟨2,0x61638b84a6b7d2b02e2,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0xf6f822a5c4fa59efdd2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x97d38905a93e39042e8,0x110101021001,[.raw 2 0x35ddf7d 20 0x13d013b02370135012e012c02230e0136020104]⟩,⟨2,0x2d197ab8bf43d6b8e9a,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,0x17f8e71df33967dbe846,0x1121001010011,[.raw 2 0x177ddf5 16 0x13d013a01370135012e02230c013202]⟩,⟨2,0x13fd888b92bc7ef0c9c,0x1001010120110,[.raw 2 0x1f777d7 20 0x136020104013d013b02370135012e012c02230e]⟩,⟨2,0xb06621c75baa8e9cd12,0x1000120111100,[.raw 2 0x1fdf55f 31 0x233b14380f3714360a30012b0a24021f0a1e021914180210020d4b1b012f02]⟩,⟨2,0xf08623423e85e59fd68,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x53feb03363ebf5949f0,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13b013701350134012e02230c012f02]⟩,⟨2,0x62089d071f08dcedb8,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xc30d5bd45fe4a6a564,0x20110101100,[.raw 2 0x3fd775f 16 0x13202013d013a01370135012e02230c]⟩,⟨2,0x6f2bb97f8d9b43d37c6,0x10210101100,[.raw 2 0x3df775f 12 0x13202013d013a0137020108]⟩,⟨2,0x76943e0837ba56a4bc,0x1101001210001,[.raw 2 0x177ddfd 12 0x13d013a0137022308012702]⟩,⟨2,0x6ad4bcea93841351dda,0x120100111100,[.raw 2 0x37df55f 21 0x13b013a023703350133012c0423020a0311012e02]⟩,⟨2,0x34c6814707341464722,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩,⟨2,0x6574e89cca017c5486,0x110110000102,[.raw 2 0x35d7fdf 18 0x137020b04013d01370130012e012c02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2639.length) := [(0x1d9b1af479721ea849a,1,42),(0x23c3b8d3c2c11b923b10,13,35),(0x28b2792e051310488104,13,61),(0x5a4b8bda242003196b0,14,35),(0x165982206efb836e5ed8,14,61),(0xba8d2ca5f9cf8f42428,16,30),(0x3df82b3b6deb657ca0,16,31),(0x1b9154f4e1f408ac5240,16,35),(0x3ff682a39c6c1cd312e8,17,48),(0x2b6cd474167bbd6bbfd6,20,48),(0x86f4323c86a2a32f060,20,61),(0x1b24ce1c60bcfe96a50,21,61),(0xeb861a24d2fb5cd2ec,24,43),(0x1efb8e15d3ab8968f7f6,24,59),(0xeac54ee06868077157c,25,35),(0xb8b5777b67431cbf88,25,42),(0x9d93bb976ec0cce833e,25,47),(0x2ace3ce464c34d25294,25,51),(0xc568ce9ad298bd8028a,25,54),(0xf1a9e2ad684ac06652c,26,55),(0x93cc4f0148ff54d7878,26,59),(0x1b783ef25cb4dba34ec,27,48),(0x29efcbaedecc94df7c8e,27,55),(0x1496b04b0648b4e81e72,29,44),(0x1a03c2b8b6e93ecad38a,29,46),(0x9fecedc752f527830a2,29,55),(0x27cca2f07b1f28c7908,29,61),(0x18a2c3660044d1c8c8,30,34),(0x6542591a1a139396e3e,30,47),(0x1b91e1c540af657d8422,30,55),(0x2c5f3cfa15326030abd2,30,59),(0x189427358db5776f0a68,31,34),(0x51c9605d749d0ba726f0,31,35),(0xa61eb4f3ebacf6db3b0,31,45),(0x2e63414c4226d8e8fe08,32,44),(0x799cdc8406860160496,32,55),(0x18bec0743faa6496952e,33,55),(0x15c7715f0383ff07cdc4,34,43),(0x5243949414fdd4f823c,35,42),(0x41c6219c65d37b2b48d,38,44),(0x103762a0f97ecbcd652,38,55),(0x30a1a057d64cc342850,38,61),(0x1d32f29d72410f195f3,41,61),(0x490e595daed31df6475,42,48),(0x3610cba40515e04e38,43,43),(0xb82ebe35cdfe6d4eb96,43,46),(0x734030f7c4aa256a016,43,53),(0x28497b8739307ecac45,43,54),(0x12c07359526bfbc85f5b,43,59),(0x2859ee65d396044b3a4,43,60),(0x452a1565a40ff42323bd,44,46),(0x343e2051e864fad1f2aa,44,50),(0x194ecffdad49a5084392,44,59),(0x23d564ad77b7e6481ff9,45,51),(0x11722c5ce51bf9395574,45,57),(0x2075025d907dcde35c99,46,51),(0x1eaa20f01d03c15a0deb,46,52),(0x5010f0764abddc777c,46,61),(0x16e185e643141cfa8ab6,48,48),(0xb2a0aacea6bd7b06b6a,48,53),(0x1eee7e251abb31c0bd15,48,57),(0x2d86c103149af9106f8c,48,60),(0x1fc527c2a95f0661b335,48,61),(0x15c752f7c5d360e3a334,49,59),(0x760e334f9ff61b1a5a37,50,50),(0x69c39880503920c6a26,50,53),(0x1390250afcf4ebeb121a,51,54),(0x1ac588b432c51350d3bd,51,59),(0x6c27fea88dacf3351e4d,52,61),(0x1f1c2634edba37cbf096,53,56),(0x59a8f34fb662a2bbdc89,53,59),(0x31767fa4a336731d45e8,54,59),(0x4d2296e2994092227b0d,54,60),(0x453eff5bdee388f11fce,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2639

namespace W113Vega13.C08.N2642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4b89cc31b18fa297debcc,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x383733f7968d81e56b906,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,0x66b3d71ae088d6a68db92,0x1020010001111,[.raw 2 0x1ff7f55 19 0x13802053f053d0a3a052f0420041d02160f0f]⟩,⟨2,0x40902311e99a6cba3ce32,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x4a375c615f9b743c950d4,0x1000120111100,[.raw 2 0x1fdf55f 31 0x53d233b0a3714360a30142d012b0a240c1f021914180210020d4b1b012f02]⟩,⟨2,0x45416a803d631f9f8f7f2,0x1101201011011,[.raw 2 0x177dd75 8 0x139020c04013d02]⟩,⟨2,0xf59b30e3e79fd71c2c1c,0x1001010120100,[.raw 2 0x1f777df 27 0x13602053f1e3b053914381e2d0f2c012b02210c1f161d021c3c17]⟩,⟨2,0x831317f5ec60ee6a1b86,0x10210001111,[.raw 2 0x3df7f55 13 0x1390138013701270209013a02]⟩,⟨2,0x451b6c9f5267b8da40466,0x1100201111000,[.raw 2 0x17fd57f 12 0x13b02013701340130022f08]⟩,⟨2,0x36f9fc95e6321a7371520,0x120100111100,[.raw 2 0x37df55f 19 0x53f05370a35142206200212020e140f012e02]⟩,⟨2,0x2d945e14e081f75e053ba,0x121101010001,[.raw 2 0x375ddfd 17 0x53f05370220041d0212020e0a0d012d02]⟩,⟨2,0x23393c082282a1a7c405c,0x1001010121000,[.raw 2 0x1f7777f 21 0x13f02193d193a1935012b012a1e210a190a0e4b11]⟩,⟨2,0x40a30bf9b76cb46f6c882,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13f0219300d2b012a0129012604a624141f781e781b780e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2642.length) := [(0x4b9a3bcad9da9cb5b7a14,1,42),(0x34cee5797891ff1b759d6,13,51),(0x51e55bea403c30526672a,13,57),(0x55661313423c8ce236f04,15,48),(0x716a30953e2df934b4a60,15,63),(0x1c3caa6c6aaea36f0ea9c,16,31),(0x142963b423938d916404da,16,56),(0x868fd9da1e7899449f15c,16,59),(0x1a8541ecd6108454f5ebe,17,59),(0x8b86b152d2468bac1b6fe,18,63),(0xeff3ca6d1633c6c945a88,19,48),(0x3ccb431d526e6b41683f0,20,35),(0x3e224506335a38dff95c,20,43),(0x4ffd59dc59c1e4db2b9ee,20,48),(0x382375a41971325a4ca4a,21,46),(0x333ccf5cf5432ac85c784,21,55),(0x6f090dcc23096a4978c44,21,61),(0x25a199dc071e33e941b2a,22,45),(0x345079651950af5defacc,23,55),(0x494ce60c3ffbf6bdaf12c,24,48),(0x2e0ade2294c3094ef1c,25,29),(0x7046eb4832e264b499494,25,34),(0x4d9e0130c8f136242baac,25,60),(0x5ccb5ff5664ee297c79c8,26,63),(0x2f6166d76cf32c1f352ee,27,55),(0x3f7540844b568869c7d46,27,61),(0x796e7d0eda3252bda4de,28,53),(0x439c2cc6311c0c1bc6ec,28,55),(0x17be423a1b2b7c0d741cc,29,31),(0xe0ed98d90ffb75c2bbd80,29,35),(0x3c7e9c53422af311ad374,29,39),(0x209a013a1d1f05d0945ca,29,43),(0xedd5b40dbb627b140ad60,29,47),(0xa7929a4593d4fb46949a2,29,50),(0x1e568786acf4019d9b754,29,55),(0xdeb4103a5148e9b57b284,29,57),(0x7dcbfeb3c216ac534ac20,30,34),(0xd103a8d136d83a9ff4f5a,30,55),(0x11aa8a416b0b1b6ecac664,31,34),(0x649fd2a168e4d8472856,31,53),(0x1743d96ed96c7c4e0f98ae,31,59),(0xc227a578bbc9b7f50b398,31,63),(0xce3e5252664cba3cc0052,32,44),(0x4e96962d7142cd8d062cc,32,50),(0x1c041d81fbf16c527db5c,32,53),(0x155e7883842dc4d89ea84,33,56),(0x63d1ca8afdcef66aca6d0,34,43),(0x3ca211063e08feb58b326,35,41),(0x5bf99bd3110131c055b4,35,42),(0x1952b411b174f158b641c,38,44),(0xf91ffe068224b7ae21fe,38,48),(0x5c6d4889a1955850f97b,38,63),(0x200517535033edaddd640,40,63),(0xa55f494ddc37865d4e96,41,48),(0x11232ebb685d2eca22f9c,42,47),(0x5f98ff256111a2acf76a,42,55),(0x13ce470bf886e47463800,43,46),(0x22a001655d1825d48c12,43,50),(0xbc4e93b62ba6e0216dc8,43,55),(0x21d86c4c886f423510082,43,56),(0x459e556de3164be2fd1e1,43,59),(0x99b659805d2a4da86683,43,60),(0x16a0da87c3686578f0ccb,43,63),(0x234ab29991ae5e5fe139af,44,53),(0x15668c9522ff930922585b,44,54),(0x634601f96aa5ed48880000,44,61),(0x8df3533274e13cc9676d9,46,51),(0x11c4875314c7b4b368918e,46,57),(0xd1a6977152981bd0c9966,47,47),(0x1a989def621fc152133889,48,52),(0x20503abad4cccd23c50196,50,53),(0x17afb262dbb95d1a668d0f,50,61),(0x11ce2f061ea29b8e0d7c9e,51,59),(0xf3e32a527b9cd2ef0e833,53,56),(0x856af08441a08314fba7f,53,59),(0x764170555663de2785e98,54,60),(0x94aa8946583d4b01155db,55,55),(0x85e2d7e7f21fd91c8d51f,55,61),(0x4b769a28ba580c284de65f,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2642

namespace W113Vega13.C08.N2643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2dfb0,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013a02]⟩,⟨2,1217,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x21eb8,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,44369,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,339,0x120100111100,[.raw 2 0x37df55f 21 0x13b023702350134012c0423020b020a0311012e02]⟩,⟨2,0x208cf,0x1101201011011,[.raw 2 0x177dd75 8 0x139020c04013d02]⟩,⟨2,0x44bd7,0x1000120111100,[.raw 2 0x1fdf55f 31 0x53d233b0a3714360a30142d012b0a240c1f021914180210020d4b1b012f02]⟩,⟨2,53333,0x1101021011011,[.raw 2 0x177dd75 14 0x13b013901380136012f0a013d02]⟩,⟨2,8608,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1b7c1,0x110101020011,[.raw 2 0x35ddff5 38 0xf3f053d143b0a350a2f052e0a2d012b1424021e0c1d0219020d321b013e0136013501330209]⟩,⟨2,37399,0x1101001211011,[.raw 2 0x177dd75 10 0x1390223020c06013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2643.length) := [(4653,0,0),(7942,0,1),(7308,0,2),(6751,0,3),(8950,0,4),(7088,0,5),(7509,0,6),(7505,0,7),(7146,0,8),(7528,0,9),(7167,0,10),(7500,0,11),(7507,0,12),(4155,1,1),(7937,1,2),(7380,1,3),(7462,1,4),(7709,1,5),(7933,1,6),(7680,1,7),(7630,1,8),(7474,1,9),(7413,1,10),(8298,1,11),(8080,1,12),(0xb43d9,1,29),(0x5b9da8,1,35),(0xc1889,1,63),(4142,2,2),(7695,2,3),(6918,2,4),(8104,2,5),(8049,2,6),(7629,2,7),(8180,2,8),(7136,2,9),(7595,2,10),(8518,2,11),(8101,2,12),(4180,3,3),(7749,3,4),(8137,3,5),(7294,3,6),(8198,3,7),(7421,3,8),(9023,3,9),(8132,3,10),(6331,3,11),(7630,3,12),(0x5a085b,3,53),(0x5b1ff8,3,54),(0x7a64ac,3,59),(4470,4,4),(6991,4,5),(7674,4,6),(7339,4,7),(7356,4,8),(7472,4,9),(7831,4,10),(7608,4,11),(7195,4,12),(4050,5,5),(7941,5,6),(7709,5,7),(8179,5,8),(7347,5,9),(7821,5,10),(8344,5,11),(7976,5,12),(3804,6,6),(7856,6,7),(7546,6,8),(8164,6,9),(7536,6,10),(7123,6,11),(7925,6,12),(3893,7,7),(8011,7,8),(7483,7,9),(7936,7,10),(8349,7,11),(7718,7,12),(3992,8,8),(7950,8,9),(7553,8,10),(7400,8,11),(7863,8,12),(3696,9,9),(8631,9,10),(8504,9,11),(7407,9,12),(4095,10,10),(6663,10,11),(7504,10,12),(1070,10,43),(3438,11,11),(8327,11,12),(0x6e090,11,59),(4047,12,12),(33647,12,43),(5867,13,43),(446,14,43),(2884,16,43),(8692,18,43),(5770,19,43),(0x1ef16,24,56),(0x1d688,25,53),(0xc579b,25,58),(0x1ff1a,29,48),(46336,30,59),(20293,31,34),(0x38dee,31,46),(0x1636bb,34,35),(0x1f7ee,34,43),(37514,34,48),(0xa4370,34,62),(0xba65c,34,63),(0x2dd6c,35,44),(0x3487f6,35,46),(0x3bc63e,35,47),(0x18d934,35,53),(0xf59d5,35,59),(0xbed73,35,60),(0xdbcbf,35,62),(270,40,43),(1135,43,43),(37699,43,46),(70729,43,55),(95699,43,59),(70543,44,53),(0x29a7c0,44,55),(26341,44,58),(0x1b104a,44,59),(0xbb765,44,61),(0xf9bd2,45,48),(0x9d83e,45,51),(90818,45,52),(0x2beea4,45,55),(0x1c1451,45,59),(0x1ee15,45,63),(0x2c970,46,47),(0xd5b4c,46,55),(0xeee05,46,56),(0x16c127,46,57),(0x9d6e9,47,59),(0x27e50,47,63),(0xd0fb7,48,53),(0x9fdb1,48,55),(61816,48,56),(0x1eec5c,48,58),(0x1abee,51,54),(0x602e4,52,62),(0x193077,53,55),(0x64bc9,53,59),(0x2f5ad,54,56),(0x205864,54,59),(0x2bd2f,54,62),(41670,55,61),(0xdd00c,55,62),(3230,56,57),(0x3ef9a,56,62),(0x13029d,57,58),(0xed3a6,57,59),(61088,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(423,![13,16,9,-26,-11,7,-14,19,6,-18,-38,40,16]),(2490,![0,4,1,-3,-1,1,1,-3,1,0,1,-2,0]),(0x19646,![2,-1,1,-1,2,-2,-2,1,0,4,-4,-4,2]),(192,![40,11,-32,-6,21,-36,12,-8,-9,-6,9,19,-14]),(950,![13,24,25,-40,-11,6,12,-11,3,-22,-24,18,18]),(1716,![12,-1,-16,22,-5,-17,18,-13,10,-27,16,40,-7]),(3635,![10,37,-9,23,5,-3,5,-5,-40,20,-4,6,24])]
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
theorem conclusion : AffineWireTree.Solves t2643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2643

namespace W113Vega13.C08.N2644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4d4bacf25e9dcc5d815020,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13e023b013601350133020b012f02]⟩,⟨2,0x47d149024fdbe7821fe42,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x247a8c55da7a2e37915f9c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x18ac9f42149641de72bffc,0x1000120111100,[.raw 2 0x1fdf55f 31 0x233b0f3714360a30142d012b0a240a1f021e021914180210020d4b1b012f02]⟩,⟨2,0x241fb90f0b99b043f6979a,0x1012010000111,[.raw 2 0x1df7fd5 15 0x13e013601350133022e020b012c02]⟩,⟨2,0x3ff68e1ac96ad8dd64f888,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13e013b01380136012f0a012c02]⟩,⟨2,0x3d2e90c53ae73fd8e4eca,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xb3737135249ace6b676e4,0x1101201010011,[.raw 2 0x177ddf5 14 0x13e013b01390136012e0a013202]⟩,⟨2,0xe64ac6627b8a8c4545d30,0x1101201011011,[.raw 2 0x177dd75 8 0x139020c04013d02]⟩,⟨2,0x204b75c155df70edff31c,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020304013e020604]⟩,⟨2,0x25abc7b9903d8e1dfbc04,0x1001010121100,[.raw 2 0x1f7775f 27 0x1360203040a3e053d143b0a350f2e012b061e081d0219020e2315]⟩,⟨2,0x25d31c9d38a69d5d5b4b9a,0x1101021011011,[.raw 2 0x177dd75 14 0x13b013901380136012f0a013d02]⟩,⟨2,0x4e7f3505f756b27c274e0,0x110201010011,[.raw 2 0x35fddf5 25 0xa3e053d143b0a350f2e012b061e081d0219020e2315013c02]⟩,⟨2,0x92542c8b44b6a0c3f2820,0x10210101100,[.raw 2 0x3df775f 14 0x13202013e013b01390136012e0a]⟩,⟨2,0xbe1496f8873ed94fe99a2,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13202013e013b01390136012e02230c]⟩,⟨2,0x26a40e5a7ec17fdd09bf02,0x110101020011,[.raw 2 0x35ddff5 27 0xa3e053d143b0a350f2e012b061e081d0219020e23150136020304]⟩,⟨2,0x15f114c168c4b6a69826c0,0x110101000211,[.raw 2 0x35ddff5 10 0x13e0206040136020304]⟩,⟨2,0x513762637c1e3265417d2,0x110010200101,[.raw 2 0x35f7fdd 14 0x1370223020b060130012e012c06]⟩,⟨2,0x92b05fc3534e3a45a4380,0x1001011210001,[.raw 2 0x1f75dfd 29 0x193b193a19373233192f192e022b02260a2028197d15013e012d012c06]⟩,⟨2,0xac162f27574859b18cd3e,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2644.length) := [(0x5991f91320b57fe88dd304,13,35),(0x4d8c2051db5ed0b1e0293e,13,47),(0x5400941d904dab50ce3dd2,13,56),(0x28440e625b6c2be9213b44,14,25),(0x28d340d862bd6dab54a2ce,14,56),(0x4c3efdd8a06cebaf58dd4c,14,62),(0xb8b6118de0c6657273c7fa,15,56),(0x76b069e2e5f1b0a15854ec,16,35),(0x90697d011a2f9d871098c,16,53),(0x379ea8dd4d210e30d708ee,16,56),(0x35e58e585c4696983688b8,16,59),(0x28f385aaba89fa4ecba2b2,17,48),(0x7cd2c75207ad0533311a18,17,59),(0x145a49e5b09c6259669abc,18,48),(0xc1249efe2dc642b5dcbd64,19,35),(0xfd2e285b9c18d8841239c,22,45),(0x57a9b41286ae068b1f2dde,22,48),(0x67c00ef0f681e6c19b44a,24,43),(0x256c50d4f84cea77b51554,25,35),(0x9fb33fbfc3868f3e1c3e5e,25,46),(0x4391088c584bde00c9082e,25,52),(0x7371fb546c42804f2e3e8,25,53),(0x5a4a4b2e6d937f1c329b68,25,62),(0x2a9fb644e513d5c08e9366,26,45),(0xbe9c52eb5b8b1388551ce,26,56),(0xe75dba01533dc3b485172c,26,59),(0xc9c6294a8a95a56a99d48,28,48),(0x4e3aa4dcf5521db6a2eb14,29,39),(0xe9d3da5be26b7231375060,29,44),(0x53b491ac6cbec87aa7b444,29,61),(0x4ae73e7a79019f19b3423c,30,44),(0x2bc92b737e222775eb4bc,30,45),(0x1b7170838f1a92ee5f0acc,30,47),(0xb361e2237bb39bd67cb958,30,59),(0x22d19d90873597928f7844,30,62),(0x79c3c5b5774947e47a2164,31,35),(0x48664f4fc6c05a7dc4dfa4,31,45),(0x572b26ff3be917332743e6,31,47),(0x83e9bd954fdb57ca815e8,31,59),(0x4c1222c74006cbd09571f0,32,44),(0x1e817b8fc011e6aa5a5164,32,46),(0x1fea47b2db3157726bb428,32,57),(0xa3be0279b290e7325a2a9a,33,46),(0x86824eb593869edd93456,33,47),(0xa195b1f827e3e146c25f28,33,62),(0x329966611a29f36ac72b14,34,43),(0x58c2448ea83d16cf11c7,40,43),(0x72098e3215bd6cc53c1a4,40,44),(0x2f4ba8fb12150176a7c25,40,53),(0x6cb92ec6672c0cb72aa13,42,45),(0xbac8743a8f0977d9971,42,62),(0xd19fd5746e507c5ee8f9,43,43),(0x7cd8a1a1d76c715510d3a,43,44),(0x1fcac71061563c179327f5,43,46),(0x2af487bf8654c424d4fa0b,43,47),(0x4711c9ea9ad18889c0275,43,50),(0xb902a3e42e33371f5c68d,43,53),(0x7f087b8296d1e0edef9f9,43,56),(0x3d326e8c9917b8fec2de68,43,59),(0x15f7663607ab7396b9be616,47,47),(0xbbe54c31af41feac80d34a,48,58),(0x3662ec9ba4d16af368d2c4,48,62),(0x13317ac638e55cc89ae18df,50,50),(0x1c2a5f1004b743c9b1f480,50,53),(0x13748040dd75dcfec4d8400,50,61),(0x55893acb0063c236495421,51,54),(0x5f002ddfa7f9064a1e0d0d,53,59),(0x75f6a55fe991fa8efe63e5,54,56),(0x450dc5ae29102d620d6175,54,59),(0x10ab4faf607e081be14fe0e,54,60),(0x1900ef7fbbad00004ab3dd,55,61),(0x7da91d690fdc82bd7d0652,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2644

namespace W113Vega13.C08.N2646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6d0dd69f3ef2c649d7ad8,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0xd0477899cc8293c6643c,0x1010010020111,[.raw 2 0x1df7fd5 33 0x18739323832375f355a30072b1221101f261912181014240e360d02931b012c02]⟩,⟨2,0x46d23ce4ebb37533fa7c,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x215150cdb7a0d4e3d6fd4,0x1000120111100,[.raw 2 0x1fdf55f 27 0x233a19390a361930012b4624141f061910180a11060f6417012f02]⟩,⟨2,0x67d4c9cad7fa0de79d066,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x65e9b614786718df798c,0x101201111000,[.raw 2 0x377d57f 25 0x12c02053a0538143705350a300a2e0a2404130210040e1915]⟩,⟨2,0x2361c69324d8d94a5114c,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x3123252c818090e27770e,0x1020010001111,[.raw 2 0x1ff7f55 28 0x13802643919367d2c012a0229022632231420461d0a1c0a1401e117]⟩,⟨2,0x53e45eabf714665a8fb20,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩,⟨2,0x30b6f983b84f175b6a12,0x110121000111,[.raw 2 0x35ddfd5 27 0x19300d2b012a0129012604a624141f781e781b780e04f115013a02]⟩,⟨2,0x41d909e057e3ea525f8f4,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13a0219300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0x22e341cb34174e43910b6,0x1001010120001,[.raw 2 0x1f777fd 13 0x193a012b012a19070135020604]⟩,⟨2,0x177731225f168c87d7c4,0x120100111100,[.raw 2 0x37df55f 37 0x2f73906b935039031112b012a012606d22201b42001a01c0a1601a0110a0f0d8b19012e02]⟩,⟨2,0x5f331b5c5103d842a86a,0x1001201111010,[.raw 2 0x1f7d577 12 0x130012e012c060137020b04]⟩,⟨2,0x27a9a4c09666dde587116,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf365c67829f9ae174042,0x110010020101,[.raw 2 0x35f7fdd 29 0x53a0f39053705360a350f2f012b041f0411140b14150130012e012c06]⟩,⟨2,0x72dd8fe73f2c8304a108,0x121101010011,[.raw 2 0x375ddf5 27 0x1290a21201d051c051b051a05140511050d691301390138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2646.length) := [(0x1c2741df6cbc7b98379c,3,43),(0x524d1af89fbe51e627184,11,16),(0x9c990d36d09ed7a533f84,11,18),(0x33371349fc456dcbff1c6,13,51),(0x87fb077e32a6618f42f4a,14,56),(0x8bb37a41f96b1220c1d0,16,16),(0x71ea434047b946fb3adb0,16,31),(0x1c2bc5df7a23a3eee7d7dc,16,35),(0x14148fa5fea172b238737c,16,36),(0x8eaeec570403c241d3c6,16,43),(0x1187dd762605156f44f7e,16,48),(0x5eb05d7bdbf261290f9d8,16,56),(0x87e0769caad4e94c3e9c,17,17),(0x1346fdf1193ba97da64c16,17,48),(0x192aba885732843afceb2,17,53),(0x576b9f75471d1cca03684,18,31),(0xdc2a85901a8540c7fefe,18,43),(0x620bc72835efe4fe675a,18,48),(0x73e266c42d16c148fa86,19,48),(0x1dac2f1e28b5bd7c852c7e,20,48),(0x38b3c1ebe320a26158c5e,20,53),(0xdc924f5e88befcc5f9426,22,47),(0x136cf6ba25a02971a0b54,22,53),(0xae0564e0e1a2f202f15c8,22,57),(0x136d37b8eb2203550f623a,22,58),(0x2eb7e7860697547c6ac1c,24,57),(0x2e04cae48270e56192264,25,29),(0xd1e1212e70bf15c4c654,25,55),(0x447f30fd139c998225360,26,46),(0x1696abfb6159af2468a14a,26,57),(0x234ba9026d947341f4724,26,58),(0x7a8bfd9d7b3ca3f47bde4,27,55),(0xa058aad5c5d8d2502b422,27,57),(0x631c75ea1c172b286ac64,28,57),(0x2562c8e51cbcab483c74,29,30),(0x24080e680f0fa45217318,29,32),(0x217844842f5cc6936ab0b0,29,35),(0x12d1db8702e7a7f43a07dc,29,39),(0x1257110e001f27c495a1e,29,43),(0x116325d40ccd52b9cfd114,29,47),(0x69e9c57adce54e36ad888,30,46),(0x3540600251a58e7e3baa2,30,48),(0x7881a9672ac00f5ff98e4,30,55),(0x698f36242c057616bed32,30,56),(0x91c9f1cb9cbafbc1b31e0,30,57),(0xdff4cf43d3df2be7b7850,30,58),(0x3c9ead5ec19634fd3c53e,31,56),(0x644f586d4562784d32da2,31,57),(0x100d5d487d2221f6d0b81a,32,44),(0x43f6851e5fe3a74584dce,32,53),(0x584ded9f672422060f230,32,55),(0x522e537d8f05aa319279a,33,48),(0x3dd25e160d7457f034cd0,33,53),(0x279f3593da47caa070e00,34,43),(0x68e68d4ef127dbcd7b366,36,43),(0x2c257a87e1d17f05d6e1b6,36,51),(0x2b06f6b20e52143b271a8,38,44),(0x77872baef6fe16ab2086,38,57),(0xc5a5955232a26013d5c5,38,58),(0x8ae5200d6297b953e39a,40,47),(0x5d200f7e82c7d72487fd,40,58),(0x203f83ff06be0fca5b8c8,42,47),(0x5a94bc5a10e27100ff58,42,58),(0x4b002adc1e66588aab9f,43,46),(0x1e5bd9ffb26dafe9b2147,43,47),(0x2e6d52c49db0a63ec0bd,43,55),(0x387a182a94f1e8075d7f7,43,56),(0x4456c5bdb277d69b8c714,43,58),(0x6e8ed6f9c5e117e8f3e0b,44,55),(0x9d727d788d1bb9747c939,46,53),(0x8b83c21edac4e54ccb068,46,54),(0xb330be0db7665923c0518,50,50),(0x15c4431aeef441e569ae82,50,55),(0x55d0f1ecb8f40ac222419,51,58),(0x6fe6bcee98994efa99589,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2646

namespace W113Vega13.C08.N2648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x39d5e5e943c6c65006e,0x1010010001211,[.raw 2 0x1df7f75 10 0x13802013a0136012c06]⟩,⟨2,0x47d050eebbc37d0f543e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x136337e56cebbbfe38a8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x18f32ea86796a325a5a6,0x1010010020111,[.raw 2 0x1df7fd5 33 0x283b0187393238323737355a30072b2221261912181014240e360d02931b012c02]⟩,⟨2,0x10519be367c4e6d95a0,0x1010020001111,[.raw 2 0x1dfff55 12 0x138020136012f012c022408]⟩,⟨2,0x22e9e15b56636800aa9e,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩,⟨2,0x42d9c75b6587f4a2596,0x111021000011,[.raw 2 0x357dff5 25 0x12f02193b1439052d012b28240819081802170a111e032d15]⟩,⟨2,0x36efa176050ab9c5ba8c,0x120100111100,[.raw 2 0x37df55f 37 0x2f73906b935039031112b012a012606d22201b42001a01c0a1601a0110a0f0d8b19012e02]⟩,⟨2,0x29c984e589417fdc8b5e,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1517f0d1682550f75752,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193b1439052d012b28240819081802170a111e032d15012f02]⟩,⟨2,0x2a16393a3a553321540,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020136020304]⟩,⟨2,0x44902f80a7dece83ee4,0x110120001110,[.raw 2 0x35dff57 32 0x13b0201af391937193301af2f082b022801260a207819461750110a0e03db19]⟩,⟨2,0x61a84207646ce6dd4d6,0x110010020101,[.raw 2 0x35f7fdd 35 0x1e13b01af393236323101af2f162b022614203211280e640b02c5170130012e012c06]⟩,⟨2,0x48b451246e52943b548,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219391937192f012b01281e1d141132034b11]⟩,⟨2,0x35eff5832479deb9116,0x121101010001,[.raw 2 0x375ddfd 21 0x19391937192f012b01281e1d141132034b11012d02]⟩,⟨2,0x1031703d0db59bfe2fb6,0x121101011001,[.raw 2 0x375dd7d 24 0x19391937192f012b01281e1d141101c8034b110139020104]⟩,⟨2,0x43475694c4eec6c813c,0x1001021110001,[.raw 2 0x1f7d5fd 32 0x1af391937193301af2f082b022801260a207819461750110a0e03db19013b02]⟩,⟨2,0x14daa0f697364d005590,0x1021001110001,[.raw 2 0x1f7d5fd 31 0x323928345a2e052d022b50231220141d021c02190216121204115f1b013b02]⟩,⟨2,0x225d5d9848ce29223d7c,0x120110001110,[.raw 2 0x37d7f57 31 0x13b02323928345a2e052d022b50231220141d021c02190216121204115f1b]⟩,⟨2,0x5b3c1893470bca40bd6,0x1001201111010,[.raw 2 0x1f7d577 12 0x130012e012c060137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2648.length) := [(0x78266136fab430ca3e4,11,18),(0xe44215a780164186a18,11,19),(0x1fe41437b2e770d889b6,13,51),(0x3de1ea08558e616ca118,13,56),(0x1be0a69fdf22b88d8b8,15,48),(0x9c4ee23deb88ce1ec82,15,56),(0x7d3a840c46d25543308,16,43),(0x3d84a83a23d4866a5e0,16,48),(0x9491ddcd85d55884631a,16,56),(0xc2c60fcd867efebf8fa,16,58),(0x18e0de593392c2b903c,17,18),(0x32a179284d5c635ff064,17,48),(0xb437b8b8e1a5fc5b4c8,18,18),(0x5766fed53db1233329e,18,51),(0xf4632467b0b9fe11ef2,18,59),(0x6adb7fd31defd2adc8f6,19,48),(0x1885f836b359af6b1366,19,58),(0x3bc3c52d0f3b846a311c,22,35),(0x73584f3ef40f2a9b5aa,22,53),(0xdf9a03af401ba621c94,22,57),(0x5f3b39f5a19bf16d107a,24,44),(0xabb0114510b7c43f8c0e,24,48),(0x47dd8c58d4bda4b31f6,25,43),(0x2a7359e6b2003ea7c0a0,25,46),(0x5241a64977d0ca693264,25,56),(0x32f2ac511ddef4b40866,26,48),(0x79a520c37fc8ab576ec,26,53),(0x89606eb0b949665f5f9c,26,56),(0xecebe67cbf114a5e05a4,26,57),(0x7618aabf891e3c8570,27,29),(0xbed8f92eba8ddd6b5144,27,46),(0x4085ff2580bd447b793e,27,57),(0xa151df6792b1dc0775f0,29,35),(0x6e9680bf9214b96afc20,29,39),(0x934a4b42b578ce482ee,29,43),(0x13fc27e13f950f71abd6,29,47),(0xa4089698e7c9db8569c,29,54),(0xa37d90a3096295fc3c2,29,55),(0x11dadb75c679286dcd88,29,58),(0xedc93fe4e9d26b6dc0,30,43),(0x3e24936f40f08b8997c6,30,53),(0x1403c831d2661d5ba2e,30,56),(0x9b0db5fe7099f62483cc,30,57),(0x117931258ed29f2fab84,31,36),(0x2fdfd7cd7e197b0416,31,43),(0x5c84e614328a076d6ce,31,46),(0x5bfa64f5f842469ae44e,31,56),(0x5581adfdc1e0969231d0,31,57),(0x36db897e159a2551b500,32,44),(0x772cc43ae2d5de2dcd8e,32,48),(0x1b637963b4cd669ddc3c,33,57),(0xa3981cba6b383280e920,33,59),(0x1d9ded9d531bab553524,35,41),(0xe0ad05f06284b48096,36,43),(0x26b07d2c204531555142,38,44),(0x5e4f95b82ddfc999cd7,38,55),(0x417b8be61c67dcf3545,38,57),(0xcc3db344fa314697cbf,39,43),(0x1ac1ae2eb9dc69e0429,40,43),(0x4a8a6950577cb07379a,40,51),(0x43fb4b308cb5c883aca,40,59),(0xc608cfc312d4edbc39,41,58),(0x6188b6dc2a3a0c68f09,42,48),(0x6422dca9822006590b9,42,57),(0x10ae9951b4faa7b6a836,42,59),(0x8b66a285781ff59aba,43,43),(0x65a81a18e606d6e4ad,43,46),(0x1ae255927a13cded4b9,43,56),(0x94d4ac0db5619603f95,43,59),(0xdf7d4521076a1d6bc7c,46,55),(0x18dfa58bafc00b5e2160d,50,50),(0xb09df468b0b48f6733b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2648

namespace W113Vega13.C08.N2649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb0e768903479ba26e8,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x18d43de574edc2f334,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xa6d89c913eccfba8,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x444732f4807f7734ca,0x1020010001111,[.raw 2 0x1ff7f55 28 0x13802643919367d2c012a0229022632231420461d0a1c0a1401e117]⟩,⟨2,0x9c36e6279f9ac8a24,0x1010010020111,[.raw 2 0x1df7fd5 33 0x18739323832375f355a30072b1221101f261912181014240e360d02931b012c02]⟩,⟨2,0x3229bc68ec7dd56bd4,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x1288f9b6d9f41cdaa4,0x110210000101,[.raw 2 0x35f7fdd 12 0x137020b040130012e012c06]⟩,⟨2,0x5bf90277e52d07781e,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x3a7582616a54207180,0x110101020011,[.raw 2 0x35ddff5 14 0x13b0135012f0224080136020304]⟩,⟨2,0x2537871af0ed73822a,0x110101021011,[.raw 2 0x35ddf75 14 0x13b0135012f022402030a013602]⟩,⟨2,0x82dc87d2df085d31e,0x1001010120100,[.raw 2 0x1f777df 14 0x13602013b0135012f022402030a]⟩,⟨2,0xc57e98f884e59f4fd4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x24f6a119790087ee54,0x1121001010011,[.raw 2 0x177ddf5 12 0x13b0135012f020c08013202]⟩,⟨2,0x2d0f4a925671749f8c,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013402]⟩,⟨2,0x82fa56c9903297604,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040136020304]⟩,⟨2,0xeb7de7d8661ef051e,0x110110000112,[.raw 2 0x35d7fd7 12 0x137020b020106013b020304]⟩,⟨2,0x2f82570baf9af1c018,0x110110001112,[.raw 2 0x35d7f57 12 0x1350133012f022408013b02]⟩,⟨2,0x125edfb55d53c21e14,0x1020100111100,[.raw 2 0x1fdf55f 31 0x53b2339143805370a3519341e30052e01280a200a1d021214033c1b012f02]⟩,⟨2,0x63cc9bc43e5d5acb10,0x20110101100,[.raw 2 0x3fd775f 12 0x13202013b0135012f020c08]⟩,⟨2,0x5852b73f0b81d657e4,0x110110201110,[.raw 2 0x35d7f57 19 0x535052f1422021f041e02180210140f013b02]⟩,⟨2,0x8c0999a7964d2123c8,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13b020535052f1422021f041e02180210140f]⟩,⟨2,0x5020bf8b9a2c32c254,0x120101010011,[.raw 2 0x37dddf5 16 0x13b0135012f02240801390209020306]⟩,⟨2,0x3370fb515c5a2bbf4,0x1101001210011,[.raw 2 0x177ddf5 10 0x13b020b020106013202]⟩,⟨2,0x2178b79fe2652fb5e6,0x1101001211011,[.raw 2 0x177dd75 18 0x13b020b020302010801390137012c020108]⟩,⟨2,0xb492df573adc5b52a,0x1110010001112,[.raw 2 0x15f7f57 14 0x138020b04013b0137012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2649.length) := [(0x317be03fe1327628e2,3,38),(0x6d51b57373d2d5bfde,3,43),(0x2a600048152adf6d212,6,46),(0x4593202dfd6e5c80f4,12,43),(0xcbc0fe843d2ebd7f6,13,43),(0x5ea354ef91451b293a,13,56),(0x16b72e58486eb7aec32,14,56),(0x1090640728bbaadcdda,15,56),(0x6b6a7cc0a783cbaab4,16,34),(0x3cd05b3fb7a750fc204,16,35),(0x4a3738e634812fcec,16,43),(0x1691c7c2eef84760804,16,53),(0x5f33dad80baea4ef80,17,17),(0x319d13c43085f8f5f0,17,48),(0xb8efc0e7f0055d696,17,56),(0x1d3aa7fe2b0bb913a4,18,53),(0x8f19cd09f81c8f30c4,19,53),(0x1b3dffc7b0ae31b80a,20,48),(0xdd0e4b0d83fa2068f0,23,44),(0x13847be9cb13c38c9ca,24,48),(0x134347a05c0b5858356,24,57),(0x24f623f71a20814fc94,25,59),(0x1b5a40eaaaee022080a,26,56),(0x66da6ebab50d409cdc,26,57),(0xd99d9bb762260985f0,27,57),(0x101bdc8e18327fe4268,29,47),(0x15af1a4d78ad2389d80,29,53),(0x12a14f2ffffe02dd012,30,46),(0x1205db3cfe69a1373e6,30,48),(0x599842b79b1535678,30,53),(0x18667fb8a1c60a89b38,31,46),(0x1d6a28dda878994194a,31,53),(0x191dda4987b6ad2977a,31,57),(0x29d4f450c91b24200c,31,58),(0x169d4c7e0a2a46f0d18,32,44),(0x30a4468858f723cf50,32,46),(0xf104c650e8df4196c,32,48),(0x159573aabc4e13f17e8,34,36),(0xff3936d9189b1e31bbc,35,36),(0xf7b2d66d3390aabb7bc,35,47),(0xa1785499730c7bc73a,36,43),(0x2b57c49cbc99171e3ec,36,51),(0x699070d3ffe17a5682a,36,53),(0x6ebccfdde59643b990,38,44),(0x18292d8cc1b6e90b06,38,48),(0x14b4c30dd3a0e3cc25d,39,53),(0x47ea9f8c122cea6b05d,39,57),(0x2716590e84f89b1f4f,40,56),(0xb5a20a5867520a35d,41,53),(0xaf4a6047a1abdf692,42,56),(0x2e852c8ece265a212,43,43),(0x62ccb347b2dbed74ac,43,44),(0x42549421541d054df4,43,46),(0x9d81a4119d66018a7,43,53),(0x3eb85e024a47b57f8c,43,57),(0xde6e06e5ea4c64bff7,44,46),(0x6427406aaafa1081961,44,50),(0x99eecd847f3d9300a20,44,55),(0x2628b1f7985845645d6,45,47),(0x581c5652fa1f235dbba,46,55),(0x3a2c6f6bd2a7d0c77e0,47,47),(0x2befe1cdfab803e242e,48,55),(0x19aaaf781578f40e47a,50,53),(0x2ccb6213ffe1c96b701,50,55),(0x21ffa9ce5d5288e69c0,55,55),(0x31fb2e0ee4a33256ddc,55,57),(0x1aed3249457e4b4ab04,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2649

namespace W113Vega13.C08.N2653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x201df,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020138020c04]⟩,⟨2,0x29893,0x110010001112,[.raw 2 0x35f7f57 29 0x13b0264385f370536643001912e022b5023022004152c121011019b17]⟩,⟨2,37874,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,9893,0x1210010001111,[.raw 2 0x1df7f55 8 0x13b020c04013802]⟩,⟨2,52535,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e0201370135012c0223020c0a]⟩,⟨2,93719,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x205f9,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,21418,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013202]⟩,⟨2,0x1ecba,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,21027,0x1001011020011,[.raw 2 0x1f75ff5 14 0x1390201370135012c0223020c0a]⟩,⟨2,65431,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13902013102]⟩,⟨2,88974,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,48707,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2653.length) := [(1028,0,0),(2022,0,1),(2813,0,2),(2173,0,3),(4550,0,4),(1213,0,5),(1998,0,6),(2790,0,7),(1822,0,8),(3501,0,9),(2503,0,10),(1770,0,11),(1580,0,12),(1047,1,1),(2057,1,2),(3415,1,3),(1976,1,4),(2744,1,5),(2622,1,6),(2828,1,7),(2889,1,8),(2475,1,9),(2931,1,10),(1976,1,11),(2356,1,12),(819,2,2),(3080,2,3),(1599,2,4),(3327,2,5),(2597,2,6),(2781,2,7),(3082,2,8),(1926,2,9),(2688,2,10),(2071,2,11),(2471,2,12),(506,3,3),(1855,3,4),(3313,3,5),(1881,3,6),(2731,3,7),(2024,3,8),(2414,3,9),(2168,3,10),(2839,3,11),(2491,3,12),(0x2c0a8,3,38),(0x232e9e,3,45),(0x9a277,3,50),(0x24cdc1,3,54),(0x12256e,3,57),(93665,3,59),(1700,4,4),(2955,4,5),(2304,4,6),(1434,4,7),(1714,4,8),(1745,4,9),(2013,4,10),(3148,4,11),(2932,4,12),(528,5,5),(3003,5,6),(2208,5,7),(2199,5,8),(3416,5,9),(2855,5,10),(2792,5,11),(2610,5,12),(915,6,6),(3308,6,7),(2512,6,8),(2541,6,9),(2481,6,10),(1694,6,11),(1870,6,12),(0x16872f,6,56),(957,7,7),(3425,7,8),(1965,7,9),(2151,7,10),(3328,7,11),(3226,7,12),(1852,8,8),(2483,8,9),(2162,8,10),(1903,8,11),(2033,8,12),(806,9,9),(2304,9,10),(2979,9,11),(3027,9,12),(1197,10,10),(3063,10,11),(2881,10,12),(585,11,11),(1546,11,12),(849,12,12),(0x253a2,12,43),(0x22d49,12,48),(0xd4b1b,12,59),(60247,13,46),(0x7aaa5,14,46),(0x2235f,14,48),(0x6b51b,16,35),(18758,16,43),(2855,17,56),(0x5abdc,18,56),(25346,18,59),(89814,19,56),(0x3bc97,20,45),(21103,21,56),(0x49961,24,45),(76439,25,46),(0x930ea,29,36),(0x2f72c,29,45),(0x36943,29,57),(77963,32,44),(0x292c6,32,47),(23616,32,53),(0x67d55,32,56),(0x4ae75,32,59),(0x52800,35,47),(0x2fe71,35,53),(0x19e8c7,35,57),(13447,36,43),(0x5b72c,36,46),(0x33abf7,36,48),(0xbc2b9,36,51),(0x34dea,36,55),(54621,38,48),(721,40,43),(2052,43,43),(43051,43,44),(60324,43,46),(8853,43,53),(41709,43,56),(29530,43,57),(0xc336e,44,55),(0x57657,44,57),(0x2b8ab4,45,46),(0xff4d8,45,48),(0x80d2b,45,52),(0x75781,45,53),(0xc89af,45,55),(39976,46,47),(0x50d61,46,53),(0x47916,46,55),(0x2fa93c,46,56),(0x171fec,46,57),(11540,46,59),(0x9ec18,48,53),(0x53e50,48,54),(0x1c92b5,48,56),(0xe2bf8,48,57),(0x32335,50,53),(0x13fa56,50,55),(0x64229,51,57),(0x75607,53,55),(0x4ebac,53,58),(0x40f24,55,56),(0x13656b,55,57),(0x1f807,56,56),(0xadb9f,58,59),(99275,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(360,![40,3,-13,-5,-26,21,12,-24,9,-30,-12,28,26]),(490,![24,-26,-40,0,5,40,-24,22,-1,-17,6,-39,-23]),(520,![2,-2,-7,4,19,9,-8,-17,-40,7,10,12,7]),(2365,![7,-20,-15,40,9,-19,18,-10,10,0,9,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t2653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2653

namespace W113Vega13.C08.N2656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9edbfec434b976f4cc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x986d402d87aafb5c48,0x1201111000,[.raw 2 0x3f7d57f 12 0x13c020137020c020b020108]⟩,⟨2,0x2da7d36900e418e74a,0x101101210000,[.raw 2 0x375ddff 25 0x13802193a02932d092b042a1e1f0a1e321628120a1002c513]⟩,⟨2,0x102d14bc4de403b6b0,0x102101110000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0x26a83bfca321de9de4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x28cb4794140ceedaf0,0x1110210000111,[.raw 2 0x15f7fd5 12 0x137020c020b020108013c02]⟩,⟨2,0x749854c3f0163b7b5e,0x110210001111,[.raw 2 0x35f7f55 12 0x1350133012f022408013b02]⟩,⟨2,0x54fd847dd9b9c7d9c6,0x1010010201111,[.raw 2 0x1df7f55 25 0x193a02932d092b042a1e1f0a1e321628120a1002c513013802]⟩,⟨2,0x1a3c4c5e21d926cb62,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13b0201350133012f06]⟩,⟨2,0x57f91176aedf25f01e,0x20110101100,[.raw 2 0x3fd775f 8 0x13202013d020c04]⟩,⟨2,0x49b2222c1b61c1752,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e0201370135012c0223020c0a]⟩,⟨2,0x282ddb15b2630a3a,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12e0201380135013306]⟩,⟨2,0x301e7c2ce140e6b28e,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xe1027a6d28b949338,0x1001010121100,[.raw 2 0x1f7775f 10 0x136020304013d022404]⟩,⟨2,0x55625c015213bca82,0x110101020011,[.raw 2 0x35ddff5 10 0x13d0224040136020304]⟩,⟨2,0x1ecdc79745aab9ca9a,0x121101010001,[.raw 2 0x375ddfd 12 0x13d0137012c020c08012d02]⟩,⟨2,0x1c02a8c5152e4a302e,0x1001011020011,[.raw 2 0x1f75ff5 14 0x1390201370135012c0223020c0a]⟩,⟨2,0x4b41291f3325d9594a,0x1121001010011,[.raw 2 0x177ddf5 8 0x13d020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2656.length) := [(0x108289aff001dd45a60,1,16),(0x21037254ef43c326f48,3,15),(0x865b04b52602d3d0b0,3,16),(0x3d8e75169a13b5638c,3,32),(0xe6a79b91246c385ef4,3,36),(0x78a4d14bf0d1a80636,3,43),(0x5402bf50c8371f3c3d6,3,45),(0x2a607758acff9085858,12,57),(0x2cb16e070480abd862,13,53),(0x227cd64da464da21a6,14,48),(0x1dfdc167a28d11f66c8,14,57),(0x959c65e7dd15b84d00,16,16),(0xf4eb395bed19874ca0,16,31),(0x38e839a8de1474ceb34,16,35),(0xb6033ff04632713470,16,36),(0x4b1ea2ef14e74e2076,16,43),(0x1e79326891042541cf2,16,45),(0x1c079f281f942f39b20,16,48),(0xa82a73f68e2f74de2,18,43),(0x20a860bcd56c4da62,18,45),(0x1c318d286fc889ca98,19,48),(0x956f8615e143d6e78,20,43),(0xcd6c64d250937b1650,24,35),(0x10511d519d8f6431162,24,45),(0xf8460252c4b6a243ce,24,60),(0x24deffe0bb8bf13e04,25,53),(0xce68c7ae6ca59fe92,26,43),(0xf391ea4679326ef4e4,26,48),(0x222740a780111c8c44,27,48),(0x1397d5f0307a8da360c,29,35),(0x4f47d7dceee8a337c,29,43),(0x138b0a78fa506a68494,29,45),(0x74d2af235c2c9214a2,29,47),(0x45f1c018f90770286,31,43),(0xc9831760d40644b1b0,31,55),(0xf90697678caa2de08e,32,53),(0x33d23d5289d778259a8,34,35),(0x22ef5af3dffdfd81128,34,36),(0x5e21c080b8d0b3d9c44,34,47),(0x73d8d3e20d7a2c8a9e2,35,55),(0x3a152f80b3aa4662fd6,36,47),(0x8c4a17eb228bdec90c,36,51),(0x1e084ff887a99b0a4de,36,53),(0x52907e09ad1e4511f32,36,55),(0x12b4c3ddaf7b09719,40,43),(0x1097d5145b3e2ba5c2,42,48),(0x3f2eb10391ae4c649,43,43),(0x2b1c793cd5b0e21511,43,46),(0x49ec205bc11c9c8dbe,43,47),(0x25eac0aed3d9eb8de0,43,57),(0x3dbfb24ba4c635b4d7f,45,46),(0x7e541485bf99b2c035a,45,47),(0x751b6a7bc6435a23287,45,51),(0x6f0fcac7068969a587,45,53),(0x178b8af82d0507dba8d,45,55),(0x1717328143334a3b7fc,45,57),(0xe026c435d5dd1eeb5f,46,57),(0x6b8d20e30cb342d3eb0,47,47),(0x205b28aa7c19168cff1,47,55),(0x77e4617e3e8c693c17,48,53),(0x326ea73002be35f7715,48,55),(0xd1e277c5113de568d0,51,54),(0xab837a53a66153f8a9,51,55),(0x102aef8b1e1696dec30,51,56),(0x76b74cb283e56fbd2d,51,59),(0x93a56d704356b11155,53,57),(0x2be3a17763311973372,53,58),(0x331558d0e85919caed2,53,59),(0x6cfaa4e782895afd34,53,60),(0x1cc92ed5eb291051199,54,60),(0x1dda3060a6e3290f29e,55,55),(0x28ece71f3e9a3b99be9,55,60),(0x47669c2729ba0e8454,59,60),(0x27dbe59482e022dbae4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2656

namespace W113Vega13.C08.N2657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x478943f8b8e6416d32749f4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x74ee98209d7596503aeca4,0x102100111100,[.raw 2 0x37df55f 10 0x1380135013306012e02]⟩,⟨2,0x11625aef6d1a8ad103a3c1a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xce988a21c364d1a3a61836,0x1010010201111,[.raw 2 0x1df7f55 25 0x193a02932d092b042a1e1f0a1e321628120a1002c513013802]⟩,⟨2,0x18402ea15b44b1e3f0c2972,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,0x3c198e03c1cd285b260cbbe,0x110210001111,[.raw 2 0x35f7f55 23 0x283d2d3532332d2f022b161f141d021816106413013b02]⟩,⟨2,0xdc2b9d4bd5840a7ee099ca,0x102101110000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0x32baac832347abd7f6ee8c0,0x101101210000,[.raw 2 0x375ddff 25 0x13802193a02932d092b042a1e1f0a1e321628120a1002c513]⟩,⟨2,0x1d1996f6cad627d66d20f00,0x1000210101100,[.raw 2 0x1ff775f 23 0x13d0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x231372e231e5172f5c710c6,0x1000120111100,[.raw 2 0x1fdf55f 28 0x2933d7d390196300b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x71747d9774df525e5c2d3a,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13b013701350223020c02030c012f02]⟩,⟨2,0x38b7007433f47e6bcc97084,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3646a1be309f087a52050d8,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13c02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x5fc465837cf8db494e8cef6,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x6b9dd4958224c4d8dc49c98,0x120100111100,[.raw 2 0x37df55f 14 0x1370135012c0223020c0a012e02]⟩,⟨2,0xec1e5babc8f42be23e2e74,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e0201370135012c0223020c0a]⟩,⟨2,0x1f50cf2ac07c8cb24dca2,0x1110210000111,[.raw 2 0x15f7fd5 27 0x413d05390a37032b02211c1d0218021302122410200e5517013c02]⟩,⟨2,0x7c4cabcec359540a191c20,0x121011000011,[.raw 2 0x3775ff5 16 0x12f02013b013701350223020c02030c]⟩,⟨2,0x1a61e85c725261136387390,0x111021000011,[.raw 2 0x357dff5 28 0x12f0202933d7d390196300b2b06260a1f321e0a193c183c0f04bf15]⟩,⟨2,0x495657457c354665b677e2,0x110210001110,[.raw 2 0x35f7f57 34 0x13d0135012f0601e13c05ee3b01e13a272b1d2a0a210a170a15641401c81209e215]⟩,⟨2,0x2a00d816cb63872b75300,0x1002010101101,[.raw 2 0x1ff775d 10 0x1330201380135012e06]⟩,⟨2,0xdac4dc8dd4272e347dbe42,0x1020010101101,[.raw 2 0x1ff775d 16 0x1370223020c02030801380135012e06]⟩,⟨2,0x2dd0ea07e89b231923ae8c0,0x1110010020111,[.raw 2 0x15f7fd5 21 0x53905360535012b02200810060e020d1411013c02]⟩,⟨2,0x40bfdcbf461ecb4505ac118,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x38b11517f5ea4b72788f98a,0x110120001110,[.raw 2 0x35dff57 41 0x13d0135012f0601fa3d01af3c4b3b4b384b377d33132b0f28092601c823322002c01901be0e089a1b]⟩,⟨2,0x3fd4b3ef37447e7cd592226,0x1001021110001,[.raw 2 0x1f7d5fd 41 0x1fa3d01af3c4b3b4b384b377d33132b0f28092601c823322002c01901be0e089a1b013d0135012f06]⟩,⟨2,0x1c352f502093b835c94da26,0x1001201110001,[.raw 2 0x1f7d5fd 34 0x1e13c05ee3b01e13a272b1d2a0a210a170a15641401c81209e215013d0135012f06]⟩,⟨2,0x44e3aeaf92ae860c94573c,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013d02]⟩,⟨2,0x1ca4e520de48c02d33cfd0,0x110101210010,[.raw 2 0x35dddf7 14 0x1380135012e022402230a013302]⟩,⟨2,0x7c55cfa4be6c2fab5acc,0x1001011020011,[.raw 2 0x1f75ff5 14 0x1390201370135012c0223020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2657.length) := [(0x197a7565846610f8efcbe10,1,42),(0x4fab9ffc4888f485aca0872,3,38),(0xbd1ed47ac18e6a2e5e2ecf8,13,14),(0x2a3c3185d6d3c16664ab4b0,14,14),(0x5c29e837229541d5360db10,14,22),(0x20ce637eb6c499ff660d998,14,47),(0xaff3b3a41edb0b994bb6572,15,53),(0x4434fc86ab7d61439a12638,16,16),(0xcdc2c86be4289c5840816e,16,43),(0x1f364fb4bdc1cc1c05b36638,16,53),(0x77649579f1236c0c736b710,17,17),(0x34d395df9fec00abb022f90,17,19),(0xc27fc5244d7bf7e016a18,17,43),(0xc66b0106970d4f265ea36,18,43),(0xa89f55c74036b89e744aea,19,43),(0x8005f0de10a20d4435cbbe,19,54),(0x9324ab0c3ba9bcd05cf4b6,20,43),(0x69f2ff2480e33aa8bcb930a,20,45),(0x5b08376eff5d7db8ad2ab44,21,29),(0xa926e0fd46dc40277bb011c,21,55),(0x3949ca41bc91805a679fa0,22,22),(0x1b9b3e78f93d591a64afda58,22,45),(0x30a6d7fa4f9cfee8feba85c,22,55),(0x8be71b4c16277db6e0dace,23,43),(0x12ef9232a90349540c1d1c2c,24,35),(0x182e1b2607ead344ffe3ee6e,24,45),(0xafadbde3edabf8e2af0126a,24,48),(0xf8f63b6b4013f5964342dc,26,43),(0x12bdd8552d067d65f1c38344,26,45),(0x26dad0e37b81cee58c5fc,28,55),(0x12ace561d139052fc269994,29,29),(0x22f8320c95d06e700e2ca04,29,32),(0x330866a0ce1f25ea287f78e,29,60),(0x2ed58f5fe1d6cb0f9107a6,30,43),(0x1a4c0f11cc715466eecc6596,30,53),(0x455ca8c88c9442c599b3670,30,55),(0x2a04c13ffb5fede18c45b3c,32,53),(0x2330a984cbaf951f7b7cbfa,35,38),(0x6ac21626a9d36c65e98ee02,35,41),(0x1fbf2eb953c88131e7b833a,35,42),(0x380165dbd4c02bbeb615fc1,38,60),(0x1d719ee7f98d788f727a36b,38,61),(0x402e27f64193d6147b154a,40,43),(0x7cdc67ae6ad22f10f70ad,40,45),(0x743518fd51e7c6d669a46,40,46),(0x2176ca9110b6162043c7cb6,40,47),(0x195b9ece8748ff1584f0401,40,53),(0x62b054c55c2edc45164caa,40,58),(0x2cce6b83cd54fd78c67c260,40,61),(0x48742dbb1b0ce2b1a7fbaf,41,53),(0x148062af6d67e54187884b2,42,47),(0x3e70e54ae0bfebb52146e00,42,53),(0x471475eee6d77475dea518,42,55),(0x6fd0bca436018820f0a6e6,42,56),(0x8fe45c0e02b4f83a774a34,42,60),(0x47435a0e30f8eb6113e084a,42,61),(0x3341ba3d1cc85770efe6a1,43,44),(0x82a4ba93557da9af4d6fc9,43,48),(0x51fdf86743239fd575b66e7,43,53),(0x21e3e432d506dd8535a76bc,46,46),(0x3357415218c405d73f806e9,56,56),(0x7fc8d9a8174ea4cb26037e3,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2657

namespace W113Vega13.C08.N2659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x86c9f051b24d0013bc887e,0x1010010201111,[.raw 2 0x1df7f55 25 0x193a02932d092b042a1e1f0a1e321628120a1002c513013802]⟩,⟨2,0xabd235044ac1270188892a,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13b02053d05370a350533052f0a22061f021202101413]⟩,⟨2,0x2c04cd64193621e4db4932,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13c02013b020304]⟩,⟨2,0x62ac697e6ce0ea0698d5e8,0x110210001111,[.raw 2 0x35f7f55 23 0x53d05370a350533052f0a22061f021202101413013b02]⟩,⟨2,0x2ee40f7db2576d96745db2,0x110210000111,[.raw 2 0x35f7fd5 31 0x53d0f3c0f3814370a350533052f0a22061f0213021014012319013b020304]⟩,⟨2,0xa704419219914ef208073a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x765a7d703a4e3ba537d55c,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13b0201350133012f06]⟩,⟨2,0x1889bcf7282a238c24827e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x337aefd8064d806db70afe,0x112010001111,[.raw 2 0x35f7f55 10 0x1350133012f06013b02]⟩,⟨2,0x54ce3910f073e28ac86926,0x101101210000,[.raw 2 0x375ddff 25 0x13802193a02932d092b042a1e1f0a1e321628120a1002c513]⟩,⟨2,0x305384cb1632cdf9869ee2,0x102100111100,[.raw 2 0x37df55f 10 0x1380135013306012e02]⟩,⟨2,0xab731bbb2139a103931a12,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x3ee5b9016102caa1de5c5c,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136022404012f020304]⟩,⟨2,0x16d39d84502e4e170e41f2,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13b013701350223020c02030c012f02]⟩,⟨2,0x20b3c23883762032d1c70,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201360224020306]⟩,⟨2,0x1556ae61f13af2097471526,0x1001010120001,[.raw 2 0x1f777fd 31 0x7d3d193c4b3b1938193732333231022b022801962301af15013a0138013506]⟩,⟨2,0x742e8406e78370ba469b78,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c0139012c06013202]⟩,⟨2,0x8cb61a46b4fbcd32e3e78,0x120100111100,[.raw 2 0x37df55f 14 0x1370135012c0223020c0a012e02]⟩,⟨2,0x1b149ea26138ca4451ac2a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x46ebca018ca662ffe856a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13902013102]⟩,⟨2,0x22dff9e781cee98c3b9304,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2659.length) := [(0x7d51763844cce96baf81d6,3,38),(0x6660726f0f5a513c1ece78,3,40),(0x233f34f9f4dd964ec76224,3,41),(0x12e0b065c540393a8087980,3,43),(0x19266fda68f648e7f22092,14,45),(0x869952b887e33a54503000,14,46),(0x6eed58af47c141237b38ac,14,58),(0xc0ff4dd86d868d1ce73572,14,61),(0xd7520b279fd3db55671de8,16,16),(0xa56c76bdcceccc23020e28,16,30),(0x533e955740beef4893a508,16,43),(0x197a46012bea3b321464ce0,16,48),(0x2ba66210407e60c4311a14,16,53),(0x85cbc983c8f0b3121bd3fc,17,17),(0x1dd4510c444b7a7fd2cd40a,17,53),(0xf6515a19d12fc3011a7c6,17,59),(0x3eff37d670a26041def20,18,30),(0x3afcefd5e90371f1dcaf44,18,31),(0x2df8c91ab79980e4a973ea,18,56),(0xb891fccb45b26407fdb954,19,53),(0x1b8ce97e940e32315b3824a,20,45),(0x93e3ca16567ceceadc60b0,20,50),(0xd6f0c13b01cb7c1aaba360,21,53),(0x1b6b973cbf01a20c2715810,21,61),(0x344ea8153dbcd2f5af98f1e,22,45),(0x10df07377c89130d82687b4,22,47),(0x1be1e92bb36272e009f0c06,22,53),(0xd2f18367b39764676c1c60,22,61),(0x1dd7ac585599bca74769336,23,55),(0x6149d8ffe690aefafd797a,24,48),(0x2164ce3a2ad0f984d3ffe70,24,59),(0x192cdb2f7eb443556db7f5a,25,61),(0x1590d1945dfa6e727d19740,26,45),(0x28a2af249c8713458e135d4,27,45),(0x19d3d9b881b4e9fe4786ca,28,55),(0xa04ba2e089708d45fa4e98,29,30),(0x1da843e8a5ddc1fbf187db4,29,32),(0x2b7628f46fc9b1e0f24a64,29,43),(0x16f8a762c187d9a1625b2d0,29,46),(0x4af73673e638a6a813892c,29,47),(0x8481f48841f515afdd4ad0,30,34),(0x911fae7a82dfc375fbb876,30,51),(0x11e223fd13a9ac06b4c54b6,30,55),(0x2c7555f9b45d8f65b3cc,31,31),(0xad55705c82bbfcb17cd3c,31,55),(0x75fe2f498c811e3fcab022,33,53),(0x7984c2a651af4291c1cd34,35,38),(0xafc913d4d718d62507ca9a,35,40),(0x2fe466595f3b6ebaffc14c,36,42),(0x2e8f1d0aa26ead6defb2ec,36,43),(0x10e4db3b3d73cb4fd3e5b9,38,48),(0x20ce8edcd0775c4c428416,38,51),(0x10dcbdb3b874bc110dc676c,39,55),(0x2ba44a4ec6bf52af908053,40,55),(0x707d5634f08c7427c46062,40,61),(0xc645eb6d092815acf88c9,41,61),(0x14fc31ce5b42239711fc51,42,45),(0x2b67e3bb417d8cf95351f2,42,47),(0x6604b484cba0ff2e291c4,42,55),(0x4778d0265ea820f77c0e13,42,56),(0x6252552363d77aad9fe125,42,61),(0x4394fadbb34f8be76518d,43,46),(0x23259c5ceafae885c09a,43,53),(0xfc27bdf70f2b557bbdb4d,43,55),(0x1b5d750ddecfb6837d55e4,43,60),(0x8dca73d83ca4f169a50c7c,43,61),(0x197f380e42bad2753cc647,46,46),(0x217fd24f80cfee2664e0f15,47,47),(0x42ff7b28a04e85133eac12e,50,55),(0x47df75207a1ec21033b0d37,52,59),(0x38e32df504ee4501c56781b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2659

namespace W113Vega13.C08.N2661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xdd99231a700246ca0b32c60,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13e02193c1939012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0xb9d8159abb13db36d3afe0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13e02012f020204]⟩,⟨2,0x28e120afb7e58c4b199700,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x827095908d49690bd293080,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x40e1847a27ec6bc69d9e160,0x102101110000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0x194db4a366b4efe3639680,0x110211000111,[.raw 2 0x35f5fd5 23 0x193c1939012b012a32240a200a1f0a1e141b6413013e02]⟩,⟨2,0x90ca8301469f2838f91ca0,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13e02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x3b20494c9f9fcd1bcbf7c80,0x110011020111,[.raw 2 0x35f5fd5 21 0x53905360535012b0220081e060e020d1411013e02]⟩,⟨2,0x5dc9d0c33c9c4a6d8f17260,0x1001010120001,[.raw 2 0x1f777fd 20 0x13e013c01390137012c02230c013a0138013506]⟩,⟨2,0x3759ff2b99bbd8667bf8540,0x110210001111,[.raw 2 0x35f7f55 31 0x2d3e193c0f38143728351933282f012b1422261f061a02130c10691b013b02]⟩,⟨2,0x76cd4ddfff022742fb6b20,0x102100111100,[.raw 2 0x37df55f 10 0x1380135013306012e02]⟩,⟨2,0x1cfe0ef5b1a500eeb003820,0x2110010000111,[.raw 2 0x35f7fd5 13 0x13c02013e013b013a012c0209]⟩,⟨2,0x179bf0c4a37d9e18077c640,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x590ab79fffbc02b6a355e0,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,0x5f16cae2ffc4766db5f380,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x49d223ac54382f480003940,0x120100111100,[.raw 2 0x37df55f 31 0x193e193c0f3805361e351e31012b14221820021d021c081602115f1b012e02]⟩,⟨2,0x3c922d0bd410f34bb72f480,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13902013102]⟩,⟨2,0x178c86d5caabd8f1ad83560,0x110101021110,[.raw 2 0x35ddf57 20 0x13a0138013506013e013c01390137012c02230c]⟩,⟨2,0xfb5b3fef59b11ebb8df160,0x1001012010011,[.raw 2 0x1f77df5 6 0x13902013d02]⟩,⟨2,0x3467a8beade1804a4470660,0x1120010000111,[.raw 2 0x17f7fd5 21 0x13c02013e013b013a02370235022e032c04230211]⟩,⟨2,0x15f5ccffe03616712370f00,0x1001010210011,[.raw 2 0x1f77df5 32 0x7d3e503c2838283705362335552f022b5022041d241a5419161002841b013d02]⟩,⟨2,0x2cc57128c3f76bbb4829020,0x1001011020011,[.raw 2 0x1f75ff5 31 0x13902193e193c0f3805361e351e31012b14221820021d021c081602115f1b]⟩,⟨2,0x2032ceb03e41ffc26006940,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c0139012c06013202]⟩,⟨2,0x45ce66e2179352b3717880,0x1001201110010,[.raw 2 0x1f7d5f7 16 0x1380130012e06013c0137012c020308]⟩,⟨2,0x4b6f72cfd8d35e1eb423c0,0x110121001011,[.raw 2 0x35ddf75 10 0x12f0224020306013602]⟩,⟨2,0x393a34aeaf85f5c366ebe0,0x1000200111110,[.raw 2 0x1fff557 12 0x130020137012f012c020c08]⟩,⟨2,0x15beff6685b443654ab5ba0,0x1000100211110,[.raw 2 0x1fdfd57 34 0x1300201fa3d03a93803a93701fa3307e82f032b082a1b2803260cc023140e0b9117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2661.length) := [(0x27b3ca0d206b099a7339a80,3,40),(0x468f7f6857dbb9a812bee00,3,41),(0x6f984123cdbc433852518a0,13,58),(0x5000c4e2ee535303ff6280,13,60),(0x8e93c98149653e2e68713e0,14,14),(0x3eaee748d829bb7f1e2ba20,14,45),(0x74983ae32129e187ad7d8c0,14,60),(0x4b107db16704d35de89afa0,15,48),(0x61787fa7c74732dbab2b060,16,16),(0x21a8ba71b2dbd430f7e8162,16,43),(0xb5b37e04d9bad24b71b2100,16,51),(0x63dc114fee583204885e00,17,17),(0x89fe507fd4f4e3c62b38c0,17,32),(0x4ec473de2d1a9dcc2db13c0,17,48),(0x74e22fa47070e3477649ea0,17,62),(0xc3b5d7f4b8eb417ff76060,18,43),(0x10e1e7b65035831922df3ac0,19,48),(0x7f253decbc0950c9cc04940,19,53),(0x1518fad8512de9d121cfc900,22,45),(0x3f9f408bc13b2b8ea776d00,22,57),(0x61c92bdc046fde53af5d42,23,43),(0x204033e2a0eb062802f36a0,24,48),(0xdfedcc02f829d1e16cb6420,24,55),(0x43161ac2c1bcc3ae92aec40,25,25),(0x1e50255384fb005a3840980,25,31),(0x69f77c8a892604632fcdce0,25,39),(0xcc9d18d34db96969110640,25,51),(0x65ebec0bc094f2af4df0300,25,55),(0x24c38d3b8fd6ae886ddf1e,26,43),(0xbb5d8d9b04f420341e29b00,26,45),(0xe52a8dc50e0346bacf46ba0,26,62),(0x1228a4ec1f51ed5375c69600,27,35),(0xdbf929fdbf599caa57d070,27,43),(0x154c1938357111005a73180,29,32),(0xa3507c9dc4b324e3fcfe200,29,35),(0xeb59d8452d426ff6e2c8c0,30,30),(0xee48bc9f5483e68d5523340,30,31),(0x188e4201e0d1e04ff15d7a00,30,55),(0x6487f528f91ce5b23246ce,31,43),(0x7e28c04e045c67aecdba780,31,45),(0x6bf73b4f9492691a09e4600,32,33),(0x1816e07fc3208f412398cea0,32,53),(0x7a1ab8d38f2264d5c87a6e0,32,56),(0x916036834197c810edfd0c0,33,35),(0x7837c58382b61ed84ea0100,35,38),(0x48fa5799e286bfd11b8940,35,41),(0x681b2814539fdc054ca6370,38,62),(0x1ddf0ad9d505a2f990b793,40,43),(0x1249eabd359e4eb057490b,41,43),(0x7ac0d973d02b390d989de0,41,51),(0x1be8b9acbec3574fda644b0,42,44),(0x317aa0e1ca369fda2ffa450,42,45),(0x3be315fa9ad5aadd8632600,42,47),(0x1c902894fe05df1ff5a21e0,42,50),(0x1f7066e5d7cddc3efd99e90,42,53),(0x4d71f1dfed42db7fecfa7e0,42,56),(0x51faddc43ef68c44ede9b0,42,57),(0x215a94e8a9fa40774b618a0,42,62),(0x1055aec478251abd3789c5,43,43),(0x1a27ad25a21a46522ec20cd,43,47),(0x55b0ac308bc86dd58f1e50,43,57),(0x15d1b342e338486ed6e04a8,43,62),(0x2291767a1c6da126ac0a8c30,55,55),(0xe28122da4f93edf4e526e0,56,56),(0xb7e00dd02e4356a65bd55f8,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2661

namespace W113Vega13.C08.N2664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x39c937071f6add571b24fc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b02013e020304]⟩,⟨2,0x7a616ce0bc634148473c4,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013c02]⟩,⟨2,0x929ad3ae21d1769c286bc,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13c02013b020304]⟩,⟨2,0x3f93d2621014d527a78158,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x383d4c77a6b07a8899dc,0x101101210000,[.raw 2 0x375ddff 25 0x13802193a02932d092b042a1e1f0a1e321628120a1002c513]⟩,⟨2,0x2e363b6014f26c86bc1214,0x110012000111,[.raw 2 0x35f7fd5 8 0x13e02013b020304]⟩,⟨2,0x170b0d29a15ed75cb7811c,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,0x1ebaa1174ae797d9848048,0x110210001111,[.raw 2 0x35f7f55 12 0x1350133012f022408013b02]⟩,⟨2,0x109404e11851fd29a35b04,0x110210000111,[.raw 2 0x35f7fd5 23 0x13c01380137013501330130022f02240211013b020304]⟩,⟨2,0x426ce567ad4d7793b35e78,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x194ab0048a9288633f4c94,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201360224020306]⟩,⟨2,0x37c71864cfd94f6b4d1ba8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x9e7f24596a05784ef71e4,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x26cf342b32fa741a978c84,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x1be265f056025584152328,0x102100111100,[.raw 2 0x37df55f 10 0x1380135013306012e02]⟩,⟨2,0x4d1c2ab6858c545c054e4,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13b013701350223020c02030c012f02]⟩,⟨2,0x5bbfa62dce68bfd3dd9af0,0x121011000011,[.raw 2 0x3775ff5 16 0x12f02013b013701350223020c02030c]⟩,⟨2,0x2255fdaddd5dd9beb4338,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013202]⟩,⟨2,0x2772472f8bc1fdf3db7690,0x10010201110,[.raw 2 0x3df7f57 24 0x14002193c193b19380b2b0b2a0a2864131412641104bf13]⟩,⟨2,0x1a3b890d4ddf9ad1b9b9c0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2282525e1bdaf31613c414,0x1101101210001,[.raw 2 0x175ddfd 24 0x193c193b19380b2b0b2a0a2864131412641104bf13014002]⟩,⟨2,0x167f56eb7d639113c7fbe8,0x1101121010001,[.raw 2 0x175ddfd 14 0x1390137012c020c020b0a014002]⟩,⟨2,0x1cd08ad5659eefc1c4cf54,0x10120101100,[.raw 2 0x3ddf75f 8 0x132020139020b04]⟩,⟨2,0x9c4e5928b8233fd03964,0x110100120100,[.raw 2 0x35df7df 29 0x193f193d323c193b4b3832374b351934012b0128642364170139020304]⟩,⟨2,0xedd73539837acaa0d4650,0x110100121100,[.raw 2 0x35df75f 15 0x193d1935012b01263222320b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2664.length) := [(0x60f43a91ba4f12c9541e4,3,38),(0x46df97054e74e0417188a4,3,40),(0x61b9c4679ce1ce29617d4,3,42),(0xce218d7e06eb65e9769354,13,46),(0x7978613d9af07cd7667054,13,60),(0x99322ead45308fb268f9e8,14,47),(0x74a6335da259519cb279c,14,57),(0xa6629b27b9c1779b7c69a6,15,48),(0x2bbbe32435e31a8469a78e,16,43),(0xe00c8f290d629c949bd99e,16,48),(0xc747f2c4d65f70fc9242c0,16,60),(0x5f52074e85f034696a3aa4,17,48),(0x4684bd1e1437cefadf7d00,18,18),(0x7a4e1f618b2a7982fc0e18,18,56),(0x482dc9e9252cfd3c0bbf30,18,59),(0x76c4de8494568ab6767e18,20,36),(0x117269d8b58f2b6c7baf078,20,57),(0x3583f4c068757823f13ef24,20,64),(0x184762171c7f531da33808,21,47),(0x6f9f3c16ee6f500422434,21,53),(0xeccfff6222a147f4712b30,22,57),(0xbc333b6c44acca25cd936c,22,60),(0x5ba09cadaccea125104ce8,24,48),(0xabc4678af8ddf6afd26f60,24,55),(0x7ee99338a22af0cb28d2ec,24,59),(0x2f1db799cdacc4a86248c0,25,29),(0x4bb169aec683001892a26c,26,57),(0x1ec888b5ea44328187c370,27,57),(0xd7762105d4559df85c50a0,27,64),(0x12ad5b00e3142b4971c208,29,30),(0x31fdc966430475689a57c,29,43),(0xb53e5996dddf802878865c,29,56),(0xf1120998dc06c54743dd8,29,62),(0x599d2924cc4039bcd724bc,29,64),(0x347c63adb7687aa91a786c,30,55),(0x1ef67d3693fbc3ed73ed8,31,31),(0x12425a4dcdb5cf72bb7670,31,36),(0x1a6d9069099dc522be4b900,31,53),(0x3c18c5b32096f6363342ec,31,55),(0x779283bff5864aa65b79fc,32,53),(0x5ad57d15b8620e0986cd70,33,36),(0x18da0e752a4f88a4e804,33,57),(0x1dcfe55994eb8328010e48,36,41),(0x39202f1f53487745c81ba8,36,42),(0x1f86079454cc636f6a8ad0,36,43),(0xd38460e0501ea446aaaf3,38,48),(0x82eb75b076c56e6c04ca8,38,53),(0x8eedc350a66b9e74cf6308,39,55),(0xc79b702c833b8c81a507,40,43),(0x2cc829a703c5d7a67a776,40,47),(0x19597b16958f7692ae1d52,40,55),(0x1f547a728d0edee22c7884,40,64),(0x542f1ffe125e4ff47190c,41,64),(0x36025e6d61d29339ce46e,42,44),(0xd59872616fcb955cd2cc0,42,47),(0x16ee7ebcab977c0330a5e,42,53),(0x2f1337248f154cf6bbe7f,43,43),(0x22284c5d160f9b36717f29,43,44),(0x34bdcd1c818e0b9c99bb8f,43,46),(0x10e43764d2ff68f1b0eb0f,43,47),(0xfb9a9202f6217dc60bfb8,43,53),(0x2592a1370b466e0baac688,43,57),(0x1f48b0e1f0a694bab6bfb2,43,64),(0x2f15f625b138c6bf285d0e,44,59),(0x74eec2c7adff1e0e030314,48,48),(0x46c523e9eb52ac27418c70,53,58),(0x351915fda62e47cd810bb4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2664

namespace W113Vega13.C08.N2665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,51836,0x110012000111,[.raw 2 0x35f7fd5 8 0x13e02013b020304]⟩,⟨2,54096,0x110012001111,[.raw 2 0x35f7f55 8 0x13e020304013b02]⟩,⟨2,11750,0x2001101111000,[.raw 2 0x3f5d57f 8 0x13b020304013c02]⟩,⟨2,90020,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b02013e020304]⟩,⟨2,0x2ef28,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1a6d5,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,73122,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13c02013b020304]⟩,⟨2,34206,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,39917,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013202]⟩,⟨2,30799,0x1101001211011,[.raw 2 0x177dd75 21 0x1400130012f022302030a013f0138013701320209]⟩,⟨2,77729,0x20110101100,[.raw 2 0x3fd775f 12 0x1320201400135012e022308]⟩,⟨2,18213,0x1101001211001,[.raw 2 0x177dd7d 21 0x1400223020306013f013801370130012f0127020d]⟩,⟨2,39690,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1320201400130012f022308]⟩,⟨2,16779,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13902013102]⟩,⟨2,24163,0x1121001010011,[.raw 2 0x177ddf5 12 0x1400135012e022308013202]⟩,⟨2,2847,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,7063,0x101101211001,[.raw 2 0x375dd7d 25 0x7d3302ac2c062b012a3c1f3c1c0a1a32130a1203c213013f02]⟩,⟨2,13977,0x110101201100,[.raw 2 0x35ddf5f 8 0x13d020139022204]⟩,⟨2,81830,0x121101010001,[.raw 2 0x375ddfd 16 0x14001370135012e012c02230c012d02]⟩,⟨2,31422,0x1001010210011,[.raw 2 0x1f77df5 8 0x139022204013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2665.length) := [(5353,0,0),(11484,0,1),(11264,0,2),(11172,0,3),(11464,0,4),(11862,0,5),(11209,0,6),(10942,0,7),(10716,0,8),(11430,0,9),(11212,0,10),(11390,0,11),(11004,0,12),(5929,1,1),(10326,1,2),(11176,1,3),(11976,1,4),(11786,1,5),(11237,1,6),(10644,1,7),(10429,1,8),(11731,1,9),(11346,1,10),(11548,1,11),(11410,1,12),(0x337e7d,1,36),(0x69e91,1,57),(5903,2,2),(11232,2,3),(11580,2,4),(11202,2,5),(11147,2,6),(11284,2,7),(10952,2,8),(11012,2,9),(10954,2,10),(11506,2,11),(11082,2,12),(5662,3,3),(11166,3,4),(11316,3,5),(11289,3,6),(11280,3,7),(11296,3,8),(11282,3,9),(11288,3,10),(11328,3,11),(11256,3,12),(64658,3,32),(0x28a08,3,38),(13157,3,40),(93970,3,43),(0xb727d,3,45),(0xef785,3,52),(0x10f812,3,53),(0x129ba6,3,58),(5458,4,4),(10520,4,5),(11233,4,6),(11294,4,7),(11526,4,8),(11314,4,9),(11082,4,10),(10940,4,11),(11542,4,12),(5139,5,5),(11291,5,6),(11690,5,7),(12320,5,8),(11052,5,9),(11334,5,10),(10642,5,11),(11594,5,12),(5594,6,6),(11239,6,7),(11209,6,8),(11255,6,9),(11357,6,10),(11301,6,11),(11323,6,12),(5658,7,7),(11136,7,8),(11070,7,9),(11290,7,10),(11402,7,11),(10892,7,12),(5529,8,8),(11036,8,9),(11464,8,10),(11418,8,11),(10530,8,12),(5786,9,9),(11268,9,10),(11380,9,11),(11688,9,12),(5688,10,10),(11194,10,11),(11252,10,12),(5608,11,11),(11768,11,12),(28339,11,43),(5788,12,12),(59195,14,63),(0x1501a6,16,35),(3124,16,43),(17095,17,63),(190,23,43),(12089,24,43),(0x8a132,24,48),(2580,26,43),(12008,29,43),(0x2319a,29,56),(80799,29,57),(0x4054a,29,63),(0x1227e4,34,35),(38338,34,43),(68465,34,58),(0x5bde0,34,61),(0x225068,35,57),(0x7ebef,36,48),(0x7df94,36,53),(2279,40,43),(180,43,43),(38900,43,47),(25256,43,57),(56641,43,64),(0xa41d4,44,48),(0x3b225,44,55),(0x86f6e,45,51),(0x7d3f4,45,53),(0x16d531,45,55),(0xd3933,46,54),(0x885c1,46,57),(35036,46,60),(0x22a36,47,47),(0x24b90,47,53),(0xaa841,47,57),(0x84f1f,48,48),(0x2b5fc,48,51),(0x42a6e,48,55),(0x2a182,48,56),(0x6b695,48,59),(0x791f4,48,64),(0xd3b29,50,55),(0x8f31a,51,63),(0x37238,53,53),(0x570fb,53,55),(0x79ae3,53,58),(0xefa3b,53,60),(0x5e71c,53,61),(0x3086d,53,62),(0x792b8,55,56),(27380,55,59),(0xcb164,56,56),(0x33b72,57,60),(0x6d910,57,61),(54005,60,60),(0x1f8fd,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44307,![2,1,-1,0,-1,1,1,0,0,-4,-2,4,1]),(969,![3,12,-40,0,-6,22,0,2,26,-9,18,-22,-23]),(1233,![7,40,-20,0,6,0,4,-15,-17,22,3,8,21]),(103,![23,18,8,0,-19,-40,0,13,28,-5,-3,-18,15])]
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
theorem conclusion : AffineWireTree.Solves t2665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2665

namespace W113Vega13.C08.N2666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x206f32a6dc2a50fa400,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13b02013f013e012d06]⟩,⟨2,0x1b37c589eec4c3c850,0x110210001111,[.raw 2 0x35f7f55 27 0x193f19371935193314302d2f012b0c1f021d021a16105017013b02]⟩,⟨2,0x2ba4967c3b2f2edab80,0x110012000111,[.raw 2 0x35f7fd5 10 0x13e02013f013b012d06]⟩,⟨2,0x3f90e2eafaf1668be70,0x110012001111,[.raw 2 0x35f7f55 10 0x13f013e012d06013b02]⟩,⟨2,0x66f5635e976fa25de4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x549932a1e1aacc9903c,0x1010010201111,[.raw 2 0x1df7f55 25 0x193a02932d092b042a1e1f0a1e321628120a1002c513013802]⟩,⟨2,0x447ef23f344a13e3270,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c02013f013b012d06]⟩,⟨2,0x1a575af583ea3f84138,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x79d3baf5b65c1267cf0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x33a75cf6f450fcb5c0,0x110011000211,[.raw 2 0x35f5ff5 6 0x13e02013402]⟩,⟨2,0x79afd830247ed511648,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f0136012d022408012f02]⟩,⟨2,0xb6fef69877089c5760,0x1121001010011,[.raw 2 0x177ddf5 16 0x13f013c013b0135012e02230c013202]⟩,⟨2,0x3060141ca4c9fb0aea8,0x1001001211011,[.raw 2 0x1f7dd75 16 0x13f0130012e022308013c0138013206]⟩,⟨2,0x1fcf695e157dcc16bc8,0x1101001210001,[.raw 2 0x177ddfd 12 0x13f013c013b022308012702]⟩,⟨2,0x456743fe539e07e0208,0x20110101100,[.raw 2 0x3fd775f 16 0x13202013f013c013b0135012e02230c]⟩,⟨2,0x143243e0cac3ed26ea8,0x10110200100,[.raw 2 0x3dd7fdf 18 0x1380137012d06013f0130012f0223020c0a]⟩,⟨2,0xa2371cab806fb0b350,0x110101021011,[.raw 2 0x35ddf75 14 0x13f0135012e022402230a013602]⟩,⟨2,0x2fcf1fb94151e7a670,0x10210101110,[.raw 2 0x3df7757 10 0x12702013f013c013b06]⟩,⟨2,0x58ca765575fee0748d0,0x121101010001,[.raw 2 0x375ddfd 35 0x1e13f193d7d3c7d3b32380196377d3519347d2e0228032602de233c1d02ac1b012d02]⟩,⟨2,0x3870867ce0cddd2890,0x110101201100,[.raw 2 0x35ddf5f 8 0x13d020139022204]⟩,⟨2,0x2134393360e81354df8,0x1001012010011,[.raw 2 0x1f77df5 6 0x13902013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2666.length) := [(0x863c08110a7592559e0,1,29),(0xe9eb4101c53cb3cc9c0,1,36),(0x1a62d9afd64bf2f47598,3,15),(0x14ebc43adeac4ae07ac,3,38),(0x35c50d21123bf4a210,3,43),(0x122d40964d42859490,13,43),(0xfb83baf171c2b136ee0,14,45),(0x20b85089f0051501988,15,45),(0x6c0fb1736e037a43e4,15,53),(0x3123f306615097e77b50,16,35),(0x1c657bb667d584eaf9a,16,43),(0xa475a7b83550ac2c61c,16,53),(0xa0049126bffb2ca62b8,17,53),(0x5da908b92760d84b400,17,63),(0x2f94c6198ced5019780,19,48),(0x39f00028c92b09fd20,20,43),(0xaa94b160b903d87d104,20,45),(0x4a20dfbb746bca88cb0,20,59),(0x550cc48e9a64cc56024,22,45),(0xc8e3578d799794459ca,23,48),(0xff88b10325477347b40,24,45),(0x2ec5613fd31dc00a550,24,55),(0x8586f9580d4d08bc848,24,59),(0x10c808c90e4ad69a18,25,43),(0xb3a5d0674114e16ac70,25,46),(0x9e59d646d763b2a25b4,27,45),(0x32669702a6dc4de198,29,43),(0xf0e6bac9832485ef40,29,48),(0x175bebc91715d18a2930,31,45),(0x2fcbfd28f50f3133fc,32,53),(0x4790f11911559eb26f0,32,63),(0x6100ea309b8bba419f2,33,48),(0x3c875a4e6d077bd5820,34,36),(0x95e258fda83b3d29168,35,60),(0x1d2131c89dd2cf373b88,36,39),(0x1248781f7ee0ea5006ae,36,48),(0x1b28330c0cbfec70fae,38,63),(0x72b533556ae3ff0dd78,39,55),(0x2ac7bf394f3dbfcb0f,40,43),(0x1eea2b699ebacffc348,40,45),(0x9594a54fe917761c9d,40,48),(0x1a85b82851117ee950,41,48),(0x249444fdeb61ce090b,43,43),(0x293164b4d869fc05d3b,43,44),(0x42f56b913c31cc0f6e9,43,46),(0x16dd38f9656092fddd5,43,47),(0x102bc1692f611778f2e,43,57),(0xb9664fbde028d411e8,43,63),(0x699b1eaaa3dfbee1608,44,55),(0x5151da6b28822e310300,46,47),(0x76544220012a043e524,47,47),(0x1bce2ab1352d8e2d79ac,47,61),(0x1bb5885881824fb6ac51,48,48),(0x9a392e0110190c9b734,48,55),(0x1d1474348ce1b55d445b,48,59),(0x23ea06273baa377ca27e,50,50),(0x10a1a987aa20ea7d4176,50,55),(0x110ae16a5f1edf31ab4,51,54),(0x1189a49e855fababfeb4,51,57),(0x1202f0d6b99dedcc112e,53,53),(0x2cd31889039545fc5c68,53,55),(0x1110d36d7fe9cfdcbb26,53,58),(0x1bca4409e232a698c62,53,63),(0x52899edbbaa319f963c,54,54),(0x1c162da500dbde6a5ada,55,56),(0x17e2d5c83e331b06750,55,57),(0x20253322d156b8de3d9a,56,56),(0xe1db448b61d4d0a1ec,56,59),(0x1062b723e3e183a61c38,56,61),(0x59f5f4aea898e7e37bc,57,61),(0x2389ad8dfcd0a6e95f8c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2666

namespace W113Vega13.C08.N2667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6ced4b447bd94,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x17ce8fe00beb98,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,0xc46e0cbc84bfa,0x120100111100,[.raw 2 0x37df55f 38 0x5a33a643705a3354b3401c8331a2b0b2804e22001e61601dc10280f460e320c0fd01b012e02]⟩,⟨2,0x10f452e67fe3f4,0x102101110000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0x19b72c38e5e330,0x1001010120001,[.raw 2 0x1f777fd 25 0x323a323919371933192d012b01283223320c4b130135020604]⟩,⟨2,0x7f032500205f4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x4213eefcd54c2,0x1021011000011,[.raw 2 0x1f75ff5 38 0x12e0205a33a643705a3354b3401c8331a2b0b2804e22001e61601dc10280f460e320c0fd01b]⟩,⟨2,0x691d85aafe3a0,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x8b9644d0d4ea6,0x10210001111,[.raw 2 0x3df7f55 12 0x13702030201060138020c04]⟩,⟨2,0x20bc2e6127ba,0x10211001111,[.raw 2 0x3df5f55 14 0x13702060203020108013a020c04]⟩,⟨2,0xaffb029ac95be,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013202]⟩,⟨2,0x1def95b0216c0,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13902013102]⟩,⟨2,0x5f71712a0dd7c,0x1001020110010,[.raw 2 0x1f7f5f7 16 0x13a0139012d060137020b0206020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2667.length) := [(0xf0ad7913f14020,1,53),(0x547542a37fea4,3,21),(0x146c64589f3f34,3,25),(0xac029307341824,3,32),(0x1122bf63c44986,3,38),(0x55d68e49a738e,3,40),(0x1ca5dfafd6cd32,3,43),(0x2e2319f347394e,3,46),(0x6a814a8e243bb8,3,50),(0x22ed7543ab35d44,3,51),(0xe63b868b2e98b4,3,55),(0xf157fdaa0ac750,6,48),(0x19572c06bc3500c,7,36),(0x192c4c62276af5c,11,36),(0x135c9238f5aac,12,43),(0x17c6236760183e4,12,57),(0x31b01b7d9a93c,13,43),(0x69ddef07721a8,14,53),(0x169eda617ffecc,17,48),(0x11111473636d76,18,55),(0x7ef5a845cc68e,18,57),(0x57899ddbdff2a,19,57),(0x5172e5cd2fe38e,22,45),(0x33f9c9ce5a1566,23,58),(0x108290000fd9e4,24,58),(0x7f30a7bed1167a,25,58),(0x27b631462651c4,26,45),(0x120dfe763669da,29,55),(0x57ba072cd8b5e,30,45),(0x1ea925f3293886,30,58),(0x3c1075e8c6e01c,31,36),(0x92cda98b070d6,31,45),(0xc1064a0de00c8,31,46),(0x1cd3bb561d2ac,32,43),(0x1cd3a8514aaf8a,32,48),(0x7a1ae44eb64d98,33,46),(0x18063d1f5f77a72,35,55),(0xfe69e2dcb3bb40,35,57),(0x514671a0e4f760,36,36),(0x1035a207deeb96,36,43),(0x2c4bcd3b004f58,36,51),(0x24588319dd4d34,36,54),(0xd220428e954fd4,36,57),(0x597e9965a9b0f6,36,58),(0x1e275dbb30e04,38,51),(0x7c22edfcb04d73,39,46),(0x49dd62d0a99c9,40,45),(0x2c6cd1b372e6b,40,58),(0x2b659c7dfddf8,43,45),(0x1bb486f36055f,43,46),(0x5616b6f9fa119,43,53),(0x496cfa88c2fdb,43,57),(0x70aa0f8a114f9,43,58),(0x50759654b260af,44,46),(0x8c5b778af6b401,44,48),(0xc2c1cd39a1163,44,55),(0x2ecd7a5d19fbbc,45,45),(0x74c3908c0d511,45,49),(0x4c2c43df585d4a,45,51),(0x58f44250016,46,47),(0xc9424084e2f461,46,50),(0x35ed493741c64f,46,51),(0x532991e882999c,46,55),(0x18880f5e3aa8c21,46,57),(0x7e328827b684dc,48,48),(0x53d53ad82f6d90,48,50),(0x26608312bda369,48,52),(0x1a166f3843b33b,48,53),(0xce08f1b1c0f67d,48,55),(0x836daaf3e31f4,48,56),(0x4ecc52eedb7def,49,58),(0x70912b3e344edf,50,55),(0x38cda8f79036c4,51,53),(0xab73fb8eb96c9e,51,55),(0x17a3f51bec9ce9c,51,57),(0xd4eb23ab9e752,51,58),(0xbbd09b7175609,54,58),(0x6d7e1d44e54942,55,55),(0x62be2ec7bb325a,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2667

namespace W113Vega13.C08.N2669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,78411,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x2cb0d,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,44449,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0203040138020c04]⟩,⟨2,80699,0x110010000112,[.raw 2 0x35f7fd7 33 0x13a022d3705342d3305325f3001912e5f2c022b02211220021702152a12019b1b]⟩,⟨2,68960,0x110010001112,[.raw 2 0x35f7f57 36 0x13a0203047d39019638019637193401963002ac2e062b012a0a203c194612321102c519]⟩,⟨2,89919,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x1ae70,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,75139,0x1021011010011,[.raw 2 0x1f75df5 21 0x19354b2e022b02260a2114190a140a0d6411013902]⟩,⟨2,53159,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013902]⟩,⟨2,0x1a2f6,0x120100101100,[.raw 2 0x37df75f 21 0x1390219354b2e022b02260a2114190a140a0d6411]⟩,⟨2,18557,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,90208,0x121101010001,[.raw 2 0x375ddfd 23 0x19391937192f192e022b02261e1d0a120a116413012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2669.length) := [(2625,0,0),(5203,0,1),(4785,0,2),(4505,0,3),(5286,0,4),(4848,0,5),(4631,0,6),(4581,0,7),(4715,0,8),(4444,0,9),(4330,0,10),(4575,0,11),(4542,0,12),(1481,1,1),(4504,1,2),(4842,1,3),(4307,1,4),(4843,1,5),(4768,1,6),(4858,1,7),(4230,1,8),(4791,1,9),(5189,1,10),(4976,1,11),(4661,1,12),(2341,2,2),(4812,2,3),(4771,2,4),(4676,2,5),(4776,2,6),(4749,2,7),(4699,2,8),(4835,2,9),(4904,2,10),(4831,2,11),(4820,2,12),(2408,3,3),(4519,3,4),(4844,3,5),(4854,3,6),(4879,3,7),(4833,3,8),(4867,3,9),(4846,3,10),(4841,3,11),(0x6a7f4c,3,12),(0x5eb58,3,21),(9674,3,43),(0x352936,3,45),(0x14be9a,3,48),(0x75602,3,51),(62996,3,55),(2559,4,4),(4490,4,5),(4661,4,6),(4547,4,7),(4631,4,8),(4506,4,9),(4838,4,10),(4693,4,11),(4464,4,12),(2621,5,5),(4779,5,6),(4881,5,7),(4585,5,8),(4745,5,9),(4573,5,10),(4806,5,11),(4880,5,12),(2406,6,6),(4792,6,7),(4742,6,8),(4859,6,9),(4807,6,10),(4846,6,11),(4901,6,12),(0x2272a,6,16),(0x66bc4,6,36),(0x250b1b,6,44),(0x455e2,6,47),(0x13f805,6,48),(0x47377,6,56),(2435,7,7),(4951,7,8),(4815,7,9),(4844,7,10),(4719,7,11),(4791,7,12),(0x23139,7,48),(2419,8,8),(4872,8,9),(5053,8,10),(4734,8,11),(4670,8,12),(2457,9,9),(4934,9,10),(4837,9,11),(4876,9,12),(2377,10,10),(4755,10,11),(4835,10,12),(2444,11,11),(4960,11,12),(0x213a4e,11,46),(2458,12,12),(0x404b3,12,43),(0x2af015,12,48),(0x1e1f65,12,58),(1044,13,29),(3811,13,43),(0xc6b35,13,46),(0x3e4af,13,48),(0x5e64c,13,57),(36159,14,53),(0x1adc1,14,56),(39911,15,46),(31858,16,31),(0x3c2a2,17,44),(0x6f24a,17,46),(0x2d672,17,53),(0x7f502,18,44),(0x53bf9,18,46),(0x419b6,18,53),(0x4f571,18,56),(41644,19,46),(0x481f5,23,46),(16162,24,43),(21949,24,55),(0x2146d,25,29),(1194,25,43),(0xe98c8,25,46),(0x5f922,25,48),(46007,25,55),(0x91d8a,25,57),(0x673c3,29,45),(0x2e562,29,53),(0x51ecd,30,46),(0x5a4a1,31,53),(41878,31,56),(86921,32,58),(0x8f2ff,35,36),(0x16a40b,35,58),(0x2d55a,36,43),(0x2858b3,36,46),(0x5ffc7,36,47),(0x45e1ff,36,48),(0x7fa6d,36,51),(0x4fcc1d,36,57),(0x10ea74,36,58),(1408,43,43),(0x2911d,43,44),(46250,43,46),(87581,43,47),(0x10024e,44,46),(0x1f6d8d,44,48),(0x257c35,44,57),(0xbd993,45,51),(0xf1d73,45,55),(0xd6b5c,45,57),(88532,46,48),(0x1b477b,48,54),(97419,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1042,![7,14,-3,0,-17,40,1,17,-13,-4,-28,1,1]),(71615,![1,0,-1,0,0,1,0,-4,-3,-1,1,4,4]),(1810,![39,-8,-19,0,40,-8,-16,7,-16,-4,-22,-10,-9]),(421,![6,-40,-3,0,-18,8,2,12,-12,2,4,5,-6]),(794,![3,-15,-11,0,-3,-3,-14,40,35,3,1,-34,-34]),(36539,![2,-4,-1,0,2,-2,-1,-2,-1,0,2,0,0]),(151,![22,-40,-10,0,15,-22,-6,-18,-7,-4,22,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2669

namespace W113Vega13.C08.N2671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5bc5141aa5239523584,0x110210000111,[.raw 2 0x35f7fd5 11 0x193b012b012a1907013a02]⟩,⟨2,0x1ffaaf6e2b2cab0bb5e,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013802]⟩,⟨2,0x5958b4e690a1755b136,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,0xb806fe2cb7c3486b122,0x120100111100,[.raw 2 0x37df55f 24 0x29339019635062b0529062632223c20321a03c211012e02]⟩,⟨2,0xc3fba16be014514282,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1f92003af88e24b7542,0x102100111100,[.raw 2 0x37df55f 10 0x1380135013306012e02]⟩,⟨2,0x376b317fc13b34bedf0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x5a2d2e019c226d2b6,0x1001201111000,[.raw 2 0x1f7d57f 11 0x13a02193b012b012a1907]⟩,⟨2,0x505385bbf3c35849ddc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x7ff99c8ee3959129ea,0x1020100111100,[.raw 2 0x1fdf55f 15 0x19391930192e012b0126190b012f02]⟩,⟨2,0x2303f470703a41b59c4,0x110010020111,[.raw 2 0x35f7fd5 25 0x53b053805360535052f052d012b021e0210040e0f15013a02]⟩,⟨2,0x45b262872db126f0d2a,0x102101110000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0x1a673d9004962736e32,0x101101210000,[.raw 2 0x375ddff 23 0x1380202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x55f8cc438796e37930,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201360224020306]⟩,⟨2,0x66dfba6b73e6f3ae96,0x1021011000011,[.raw 2 0x1f75ff5 24 0x12e02029339019635062b0529062632223c20321a03c211]⟩,⟨2,0x4081919a229e15316f0,0x110210001101,[.raw 2 0x35f7f5d 14 0x137020b02030601380130012e06]⟩,⟨2,0x11a2a72c1cef2df558,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040136020304]⟩,⟨2,0x7f393cf4497d93edb40,0x120110001110,[.raw 2 0x37d7f57 32 0x13b02373a6939283601962e0a2d052b3c231020041d06150c130c110a0d731b]⟩,⟨2,0x4651d7b407bd31f29c6,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013902]⟩,⟨2,0x170c2aa384e0f1e64e,0x1021001110001,[.raw 2 0x1f7d5fd 32 0x373a6939283601962e0a2d052b3c231020041d06150c130c110a0d731b013b02]⟩,⟨2,0x1e36ebdcf24be25afbc,0x1001201110010,[.raw 2 0x1f7d5f7 14 0x1380130012e060137020b020306]⟩,⟨2,0x1b942d26964163c42a0,0x121101010001,[.raw 2 0x375ddfd 25 0x19391937192e192c022b012801261e1d0a110a0e6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2671.length) := [(0xba6c06d6f2858d67b92,3,38),(0x6bc20ee6c39bf8640c,3,40),(0xd90860836638028866,3,43),(0x15feca7ed554b311220,14,18),(0x463320b773ad1270772,14,46),(0x5eb572932f678a84a9a,14,47),(0x4efbdb514174c06409e,14,59),(0x2ac04a5bcfc8ae7b6e2,15,48),(0x1f1d7b4c9a703314f50,16,43),(0xdc5aea67052ba14a096,16,53),(0x87a8dd5b959de865b0,17,18),(0x1161566a73e1fa9c7808,17,48),(0x990237f8a3f29ac534e,17,57),(0x168c5f097f6f4bfbdc,18,43),(0x64d2bbdd982af9c6e0c,19,48),(0x405c8102a4afd99adfa,19,54),(0x14334cb78a84242cfd5c,20,35),(0x5ff40e9a293ce2a27ac,20,45),(0x43cdb2124ff159ada14,21,55),(0x3ff25a8baadee35305e,21,59),(0xecf49e8ad4cebc53668,22,45),(0x1cef9a1a77f52ece9bc,23,54),(0x82acdd04679ba6e0294,23,57),(0x582d43dc90abe5cab8,24,51),(0xa4e8567ce978a9396ea,24,57),(0x8aaa1f88a1d96e3b01c,24,58),(0x6ce8d066c874f54be64,25,25),(0x4b9725baa2bb171709c,25,29),(0x176b07be3127c4687b2,25,43),(0x22546c95aca395c331c,25,54),(0xe067a9388f48ada889a,25,55),(0x77e07c21478451c32,26,43),(0x219f7f8ab09989cbc818,26,45),(0xa5d6d7bd11c1f0e7c4a,26,55),(0x14e2701a6970ef853ea,26,57),(0x1f227c536a95ade8fe4,28,43),(0x1be4918e83ed067e81e,28,57),(0x739255d308dd44fea34,29,35),(0x3bc8011da0299292dbe,29,45),(0x628b3365d7d0b19b5ba,30,57),(0x7a8fa17550355c49b3a,30,59),(0x26351306a1982a8ed0,31,43),(0xb67da864c1e8dd4028a,31,45),(0xabd62ba3d76f6c89774,31,46),(0x7b9d80376bbbdcba64c,32,48),(0x11bf0ab07a0dbf0840c6,32,59),(0x88800c70eaa40aadb46,33,57),(0x90a9cf0f02ff169d18,35,41),(0x175f8374b51b5d0a991,38,57),(0x14d12f7495171036790,38,58),(0x4c559be32a634e13360,39,55),(0x2b34877fcb0877ec12,40,43),(0x1378d315a7f0850635f,41,48),(0x36ebcfa32cae736b05b,41,57),(0x94b74de1d89163d14e,42,48),(0x4aff2a69b91c9eab8e,42,57),(0x19454fc1fdbd5694954,42,59),(0x191b8600272058dad6,43,43),(0xf8ae5781586f50e9be,43,44),(0xfbf7c1b310213537b7,43,48),(0x110a6c6be2e7747eb3,43,53),(0x56f88a43e1405ab6cc6,43,59),(0x86ccac0974b6b52b3f1,46,46),(0x410ecddf509bdfaf24c7,46,47),(0xcb8a70e018e3b23a6,47,47),(0x18f8bfb783702388b180,48,56),(0x3644757fe187a0085795,50,50),(0xf555db37f134a8b01b7,50,55),(0x3760af09dd7d9c7903bd,56,56),(0x189cf09864b614f4d7e8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2671

namespace W113Vega13.C08.N2672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3a7277f6af0075699b2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x6b32d6a3d89727b6820,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xba99e258a90845eb08,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012e06013802]⟩,⟨2,0x1eccef8becbac8f313c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x59a78622d403498f8e4,0x110210000111,[.raw 2 0x35f7fd5 10 0x137020b020106013a02]⟩,⟨2,0xf2952876388c39e766,0x102100111100,[.raw 2 0x37df55f 10 0x1380135013306012e02]⟩,⟨2,0xd144b77e4f28149866,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013802]⟩,⟨2,0xb08c79525a46d03988,0x1001201111000,[.raw 2 0x1f7d57f 10 0x13a020137020b020106]⟩,⟨2,0x22333b14f09542a8214,0x102101110000,[.raw 2 0x37dd5ff 10 0x1380201350133012e06]⟩,⟨2,0xa164b98183e873bf66,0x120100111100,[.raw 2 0x37df55f 24 0x29339019635062b0529062632223c20321a03c211012e02]⟩,⟨2,0x315c3a2d535016946b8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13202013b020b020106]⟩,⟨2,0x459a382405043bbcaa,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102013b020104]⟩,⟨2,0x2005b4bbda16f6063b8,0x110110001112,[.raw 2 0x35d7f57 12 0x1350133012f022408013b02]⟩,⟨2,0x12d332b11da3f75d052,0x1020110101100,[.raw 2 0x1fd775f 34 0x7d3a193901c837193301c82d03280226322414112810320c02de17013b0135012f06]⟩,⟨2,0x22bde1e9882aa789232,0x1121001010011,[.raw 2 0x177ddf5 12 0x13b0135012f020c08013202]⟩,⟨2,0x2eba47acf676e35956,0x1001010121100,[.raw 2 0x1f7775f 14 0x136020304013b0135012f022408]⟩,⟨2,0x1afdd6e502f50600f74,0x110101020011,[.raw 2 0x35ddff5 14 0x13b0135012f0224080136020304]⟩,⟨2,0x2e09a1295b8dd73be98,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x13b021439233814351431282f052c012b2827061f0a1e021b101a221001911b]⟩,⟨2,0x806e3b0f8ee260adc4,0x121001010011,[.raw 2 0x377ddf5 34 0x13b0135012f067d3a193901c837193301c82d03280226322414112810320c02de17]⟩,⟨2,0x4a12a7bc478e2cd530,0x1001010120100,[.raw 2 0x1f777df 14 0x13602013b0135012f022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2672.length) := [(0x5f62c93b5a2f31d5828,1,16),(0xcd68630daa15a22b814,3,14),(0x595ef51bce8115287fc,3,17),(0x3eb7356b517d2418784,3,22),(0xfa15babf72f09ef1f04,3,32),(0x5f12961438752e04988,3,38),(0x44e54d394f3cbee0106,3,43),(0x8c9ba9cbd4140f1cd0,3,54),(0xe114ce178a2a806e5f8,6,55),(0x4d6834fdcf163a19ea8,12,14),(0x4c0701e95d54d466d4,13,43),(0xe05eff6965d5eb19da,13,57),(0x2c4d345adc43023500,14,14),(0xdde5ed36e364a5df5e,14,48),(0x2ac765d9a1e2bd5aa834,16,35),(0x1c1816be2c11f15beae,16,43),(0x5ec3456319e13d9ff08,16,45),(0x8b4b5537d9b560fa98,16,48),(0xb259ad91a2289d54bec,16,53),(0x30e854909629bdaad90,16,57),(0x49f5de6ad2cfb06195a,18,57),(0x39736920d5b75932b00,19,57),(0x15355423986c54c7914,20,45),(0x732058627c634bd8c7e,23,57),(0x323781ed86d55836c4,24,43),(0xd9bdaa0660181acf730,24,45),(0x64b163203bb9063eb8,25,43),(0x19759857373110ff98c,25,57),(0xeced5d696c88fd78df4,26,48),(0x1f3cf768c4dc07fb4be,26,57),(0x6c42cdeb424158d39ac,27,48),(0x2d64598f91379950c58,29,36),(0xef07649450055df6f2,29,45),(0x18f13b864ad5e3d06ae,29,53),(0x2dce24e59d46a0d34e8,29,57),(0x48b0f600c802bb6a2a4,30,55),(0xe0fa19348a1b82cd0e0,31,48),(0x17c6f189b0d7ff39c06,31,51),(0xc13878e3feebfed9112,31,57),(0x5532ea01a3f19e6c8e8,32,46),(0x3e454ca625652f84f168,35,36),(0x4fbb6e1a1c5f655888,36,43),(0x159a9aa2ab00e6af0c9c,36,47),(0x55149dcc675bdf11b284,36,53),(0x3b7aeafd4de5bec1a,40,43),(0x5528709fff585dbf7b,40,45),(0x2b9dbe14ee77f617fb,43,43),(0x2f3900e5efe5502c258,43,44),(0x36275f6d79d5f813ad,43,45),(0x40216cf7df01d2c0a61,43,46),(0x20e01b8bbab35f2a7d1,43,47),(0x15db7824c3e77cf96c98,44,45),(0xa7f1c7be86ea61e7e67,44,55),(0x34a982dd5b664e9f6971,45,46),(0x404463781aaeebfc233e,45,47),(0x65244e9ad122b65141cd,47,47),(0x72447cfcdc04789d867,47,48),(0x1e8f7ff69898461dd0cb,48,49),(0xbe839c1a5c7f28ffdd7,48,51),(0xcdd00d64b3a6c0d3385,50,50),(0x28796c9c20846adb83e6,50,55),(0x1ed253c8e2fa18e1ade,50,58),(0x3b715bd83a1bfe1060f,51,51),(0x880d6cee124e246872a,53,53),(0x4a22e549bbdb951ce1c,53,56),(0x1e8f723baf9d24daf779,53,57),(0x210f797bcbb8697cb65f,53,58),(0x24f8b216480e15657d3,54,58),(0xb099456d7d9456a8cf9,55,56),(0x1e889e1ab725b8b1adba,56,56),(0x1592d619b07497a5ffc4,56,58),(0x1faa23d8bdc1108a6853,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2672

namespace W113Vega13.C08.N2676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x145ecac3f70285349402b40,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x182ee4a9698ce6105d9b1f8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x26921184e3444fad637d7e0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13a0219300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0x2113d0d612a04c98e095e8,0x2110011000111,[.raw 2 0x35f5fd5 8 0x139020604013a02]⟩,⟨2,0x104cb644ccd27e3e01dfdb8,0x110011020111,[.raw 2 0x35f5fd5 23 0x5390f360f35052f022b0e1e080e040d28062813013a02]⟩,⟨2,0xaf8dc424d02e2769ece1a8,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380224020b06013a020604]⟩,⟨2,0x95ed6a271557d1e13c17e0,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,0x1523f978d492d0136d7770,0x1120010000111,[.raw 2 0x17f7fd5 21 0x13902283a1438412e2d2c012b14271a2002144111]⟩,⟨2,0x5f4625a031fe9e691b2288,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x514dcd62950c4222216478,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13902013a020604]⟩,⟨2,0x47ab040fc593722b451620,0x1020100111100,[.raw 2 0x1fdf55f 37 0x48d3a03f43902933401fa3201fa30048d2e192d0b2b012a0a2102b6200a0f06a019012f02]⟩,⟨2,0x4f9c354ef65e3af636d4e0,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x13a021937202b102a012605bc2302b61e0a1601960e05ee11]⟩,⟨2,0x18523065dc7faf3a3ddfd8,0x20110101100,[.raw 2 0x3fd775f 30 0x13202783a6e39733705306e2e142d052b3020361d0612380e060d01ff19]⟩,⟨2,0xbb38834628f0470e218cf8,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,0x8715229187048e77176cb8,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13901380134012e0209012c02]⟩,⟨2,0x458341afa066ddc41deff8,0x1021011000011,[.raw 2 0x1f75ff5 39 0x12e02048d3a048d3901fa3806d23504a631172b012a0c260cf222058a206e1c0a166e1115be1b]⟩,⟨2,0x412f08ce1c7ffcf1269518,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x41aafe5642efa113e394c8,0x102101111000,[.raw 2 0x37dd57f 13 0x12c02013901380134012e0209]⟩,⟨2,0xe22685e2beabe43a998180,0x120100111100,[.raw 2 0x37df55f 39 0x48d3a048d3901fa3806d23504a631172b012a0c260cf222058a206e1c0a166e1115be1b012e02]⟩,⟨2,0x11443151f86cdfcf4496998,0x1121001010011,[.raw 2 0x177ddf5 30 0x783a6e39733705306e2e142d052b3020361d0612380e060d01ff19013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2676.length) := [(0x2a31bb88c9430928d42f4b0,13,55),(0x4791bbb4cf889a251e1fb38,14,45),(0x1aa121acd6c0a59da351808,14,47),(0x2283c3e8cd1ecfc170afcb8,14,55),(0x3e62294784c122056d8c960,14,57),(0xdb9a30a61da69f1dca7c90,15,45),(0x8c2343ac2f8dd2ea56bfc0,16,16),(0x1191800d53518772e3beac0,16,30),(0xd169beee5e7fb4709d7c90,16,31),(0x678d23bd00d30facfed340,16,43),(0x3ba1a3fb844a4216caa8070,16,48),(0x382cd9be725abb60ce16f8,16,53),(0x39da35407ea81056d98bce0,17,48),(0x2ceed1d933a680da3b203f0,17,58),(0x6648bc5542fe7bcad4ec50,18,48),(0x62176679e202c60680b53e8,18,55),(0x2c0dfde6a7b308195e1dbc,19,43),(0x518dc56cb7a9db20ad6b78,19,44),(0x30b40dc994d0cc59883348,19,55),(0x2d6c41a4a582f06f9f5c128,22,45),(0xbb7d0b2ac59c111a3bf96,23,43),(0x30101b119cb0c966b1fa3c0,23,58),(0xe9af1d35ce21c8a410e980,24,32),(0x2f62c1c0f0e1f56f911a76,24,43),(0x69202c3f816168c755ea30,24,48),(0x24efba1ab6a755eab13ee20,24,58),(0x178d1d590480dc53e745a8,25,51),(0x223f128556c54c4813c6478,25,56),(0x4758af3e1e32baafafbba60,26,36),(0x7763b532c52c4a4f8a00e,26,43),(0x349103d1b15dd265d9d6298,26,45),(0x186530210a3f6daca129f30,26,48),(0x8ce31c25790874c103d7e8,26,57),(0x84ab3f551b21c2afe838980,27,35),(0x5f7bb43b1e4cf446bacaa00,28,36),(0xaea3591bb6f2425a379d00,29,31),(0x223eb6291a4becb612783b0,30,30),(0x2593a53b288276ce9df15f0,30,31),(0x87d2d7c2e9f3136548e040,30,32),(0x41c109d837dc01f5b225740,30,36),(0x3e126bfb6314e171a0af78,30,43),(0x4f56453b4ce4a1871d5f30,31,36),(0x4f66979eda88edb119958,31,41),(0xf8d000c9aa894975c2f20,31,42),(0x62d3d9523d961c93364d78,31,43),(0x14e8ac03f0ab95e3ddfef60,31,46),(0x532c80dbfacd8526fa08e8,31,57),(0x17a40fa094613ae668bdde0,32,44),(0x63fc38f565ad366e99b420,32,49),(0x1799283a990299d34cd5328,32,50),(0x20bc1511d3055e5581b3248,32,53),(0x21cb7eb020158fba5861b4,33,43),(0x761788342e5f0c93b2990,35,38),(0x4dffaaa6c918b78e402b28,35,40),(0x5f2f971d66afc072e9c0c8,35,41),(0x10fcec9f091d105c0da0f8,38,45),(0x764cda2e80095033b1da4,38,56),(0x1b703181daca86a214861c,38,58),(0xbbed8be2f0fae4f7cbceb,40,43),(0x65e579c22adb12b26e9f54,40,45),(0x3ee80f814b69615826457,41,43),(0x49fd9bfc8b11b049663a34,41,56),(0xc59079993fed44e0252cd4,42,44),(0x4f0de35439f399210ae6b0,42,48),(0x57512506479c98a90ddeb0,42,56),(0x51e10d6cfaf2f389aeeef,43,43),(0x2a945e8a535de01d14d227,43,53),(0x91640b14e3237cf8d0264a,43,55),(0x157f0b6828c02d62a4e144,46,51),(0x1c292cc3c36dec6256046bc,48,48),(0x5c426268c43a41d3638788,54,54),(0x5c050cc6a5f1a3e992da570,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2676

namespace W113Vega13.C08.N2678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x64ae5b4d8e9f96ce97c80,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13901380134012e0209012c02]⟩,⟨2,0x160d663d1372514040262,0x110010000211,[.raw 2 0x35f7ff5 8 0x13b020134020604]⟩,⟨2,0x2ba66819e417c16bebc7e8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x90ab519d024a741391704,0x110020000111,[.raw 2 0x35fffd5 14 0x13b020136012e012c022402030a]⟩,⟨2,0x51f4b8f9a3d6d53bdc184,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12e02013b0136012c022402030a]⟩,⟨2,0x15a710da0de14ffeb7e32,0x1011011000021,[.raw 2 0x1d75ffd 10 0x12e02013b0130012c06]⟩,⟨2,0x7b8a5fd3c9f14928ecf84,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x1a79c05a6f948158a8e76,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,0x7f54b95660f7aa107fed0,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13402013a02]⟩,⟨2,0xe2dbec8bbb44248e7e628,0x100100111120,[.raw 2 0x37df55f 10 0x13b0130012c06012e02]⟩,⟨2,0x29d1edc336b7f20046e8c,0x102100111100,[.raw 2 0x37df55f 10 0x13b0134012c06012e02]⟩,⟨2,0x50981a943eac058df46a4,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201360224020306]⟩,⟨2,0x16060c6e1204db98a6c932,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,0x3c375e295edeb671da358,0x110011000211,[.raw 2 0x35f5ff5 6 0x13a02013402]⟩,⟨2,0xb4cf3753ed87d8802d18,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x6e3d1c463fb05cd39acf8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0xab8a0f81fdf493908ef84,0x110101020011,[.raw 2 0x35ddff5 25 0xf3b05391437142e012b50240820021e121d41130136020304]⟩,⟨2,0xc92979ce459cced5c150e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x53f3ea59744aac489321c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x47274ddf1c28ed1cf43aa,0x1001010101102,[.raw 2 0x1f7775f 23 0x133020f3b05391437142e012b50240820021e121d4113]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2678.length) := [(0x92caa44e4b34dfd127160,3,40),(0x2c4996fc2a8ee9d5bf7da,3,41),(0x1bd6c6ddeb01924c2c490,3,43),(0x1c2ab3fac5beec9fdd3618,13,45),(0x504994d02e5f3618d3740,13,59),(0x537dcb8c44b038b67c08,16,16),(0x64e9f8c28ad037892c858,16,43),(0x2443cd718f72e1e27594f6,16,48),(0x1541a028229fc288681664,16,53),(0x1129cbbbf571e926afeafe,16,59),(0xeec628c2a6e9899bfb8,17,17),(0xfb367652bc11e8b265fe0,17,44),(0x279f56066337f3b8e846c,18,18),(0x630e570ff80be14e44b0e,18,53),(0x44efa488f2215f6fc2f2b0,18,55),(0x14942aba9b7df75463e488,19,44),(0x23702d0087067696ad1866,19,55),(0x21b683d38997887a0e46f8,20,50),(0x1dc2efbbb4a9197cc8f8aa,21,46),(0x658bb41936544dee9972,21,47),(0x4e7d21dea0d70d9ea900c,22,36),(0x780d623bb9b8a4ecc5fea,22,46),(0x2d42d4d20149c6847407c8,22,55),(0x15fcd65889d57297ecb9a,24,43),(0x4f5c4fa69189ee8e02a7c6,24,48),(0x2f081bca7c97ee27254d14,24,50),(0xdf64437c0bec99f09ce56,24,52),(0x30f3d7f1f1e5dff296b48,25,25),(0x1ceb06d4c91e6bea1f48,25,43),(0x1ebb414d1fe5941282ca80,25,56),(0xdae7d3b769de2cb6b6688,25,59),(0x5b2621afbe07ae8bc7322c,28,36),(0x179f2755195ba5903784c,29,31),(0xf321ac79a3bf2ce64787c,29,36),(0x311b572119e8c6d02da934,29,46),(0x25c2ebf0a2c6acbd04f72,29,50),(0x3259c65f95b9f78873011e,30,46),(0x24017b8a49944ac5f613dc,31,55),(0x58654f6dbe362c3d656c,31,57),(0x5674830ecfba6cfe2582ce,31,59),(0x4027853f290146aa63bcc0,32,44),(0x27c425a9d20fc50a60d652,32,53),(0x5e32d85e4075d9ed4f48f0,33,36),(0x630e570ff80be14e44b0e,33,53),(0x480762c078df6c5dd54032,33,55),(0xddd948aeb0456b00ec3a,34,40),(0xc5a3144788490fba573fe,36,42),(0x8497ff32523c93f832082,36,43),(0x15a56bbb371ce1db97d45,38,48),(0x3964926ecb2b31cce6157,38,50),(0x3d963da9cf982418f1270,38,56),(0x65fe56eacdcf8c26acad,40,43),(0x127173ec30f61c1500a4b,40,48),(0xbd7279284beb9c9c47ad,40,50),(0x1d5ae3e728648a355b9d4,40,56),(0xa13e823ece9cdc17b08b,41,50),(0x4dc03be27a6cafa6a69ff,41,59),(0x2ec7298cda1b547c08be3,42,44),(0x649b3897958056055a2a8,42,55),(0x82e0f0dd05d4b4e3539e,43,43),(0xe177427e7aa313de46026,43,44),(0x97b82c041e981c34ffc67,43,46),(0x3966a19202b6b01224ee2,43,47),(0xea6e3535e267819a0576,43,51),(0xa22ab3bea382504715e3,43,55),(0x326c1fe44167c86967845,44,52),(0x378fd500787ca7c85b6772,45,45),(0xf54dd3f5d74a0303f4db9,45,47),(0x117a1b187388bb30f122ae,45,53),(0x17a040398a947b9650e8eb,48,53),(0x8eb9739e3a1af6ba78e7df,50,50),(0x34504b78ae166787e7a1fc,57,59)]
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
theorem conclusion : AffineWireTree.Solves t2678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2678

namespace W113Vega13.C08.N2679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9061df6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x20e0106,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013b02]⟩,⟨2,0xaeb68f,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13b02013902]⟩,⟨2,0x4734022,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13b02013a02]⟩,⟨2,0xf83955,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380224020b06013b02]⟩,⟨2,0x1ded61,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x9036ef8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x45a1c1c,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13402013a02]⟩,⟨2,0x238f3b9,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13901380134012e0209012c02]⟩,⟨2,0x996d37d,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,0x335fd3d,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0x8a59be7,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,0x2a4b270,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2a0efbd,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2679.length) := [(0x9b45d,0,0),(0x13639b,0,1),(0x13608c,0,2),(0x13661d,0,3),(0x136765,0,4),(0x136658,0,5),(0x13698c,0,6),(0x136712,0,7),(0x1364af,0,8),(0x136677,0,9),(0x136690,0,10),(0x13676f,0,11),(0x136769,0,12),(0x9b5e8,1,1),(0x136751,1,2),(0x136342,1,3),(0x136220,1,4),(0x136609,1,5),(0x136d0d,1,6),(0x1366f1,1,7),(0x1362ac,1,8),(0x13658c,1,9),(0x13642d,1,10),(0x136b28,1,11),(0x136780,1,12),(0x9b6d8,2,2),(0x136578,2,3),(0x136379,2,4),(0x13681a,2,5),(0x136493,2,6),(0x13638b,2,7),(0x136ac6,2,8),(0x136645,2,9),(0x136277,2,10),(0x136812,2,11),(0x1363ee,2,12),(0x9b45d,3,3),(0x1366be,3,4),(0x13656f,3,5),(0x13604c,3,6),(0x136649,3,7),(0x13679d,3,8),(0x1366ab,3,9),(0x13690e,3,10),(0x136123,3,11),(0x13658a,3,12),(0x37fcbe69,3,29),(0x14789277,3,35),(0x3851c7ad,3,36),(0x1efc0d6,3,43),(0xa6cdce39,3,45),(0x13dc8f07,3,54),(0xf885e6a,3,57),(0xb88af5bb,3,59),(0x9b3d5,4,4),(0x136719,4,5),(0x13664c,4,6),(0x1365bc,4,7),(0x1367dc,4,8),(0x13668f,4,9),(0x1365b4,4,10),(0x13668d,4,11),(0x1365cd,4,12),(0x9b2d5,5,5),(0x136407,5,6),(0x1364d5,5,7),(0x1366a5,5,8),(0x136556,5,9),(0x1364e7,5,10),(0x136528,5,11),(0x1364ae,5,12),(0x9b7c9,6,6),(0x13668d,6,7),(0x135e00,6,8),(0x136390,6,9),(0x13628c,6,10),(0x136c05,6,11),(0x136752,6,12),(0x9b3a8,7,7),(0x13635d,7,8),(0x1365ea,7,9),(0x1367ed,7,10),(0x1364dc,7,11),(0x136737,7,12),(0x9b5b4,8,8),(0x136644,8,9),(0x136546,8,10),(0x13621d,8,11),(0x136312,8,12),(0x9b2d8,9,9),(0x1366d4,9,10),(0x136409,9,11),(0x136579,9,12),(0x9b564,10,10),(0x136173,10,11),(0x13674c,10,12),(0x9b57f,11,11),(0x13658f,11,12),(0x319542a,11,43),(0x9b381,12,12),(0xa62611,12,48),(0x2111465e,12,56),(0x84a00d,13,43),(0x77110c1,14,55),(0xfc7948,16,43),(0x46d73c8,16,48),(0x1798190,18,43),(0xc169959,18,48),(0xc48cf63,18,55),(0x19e03fc7,19,55),(0x1354306,23,43),(0x5cfb569,24,32),(0x1a467536,24,35),(0xf10ca2,24,43),(0x2858746c,24,45),(0x1ee0a74,24,46),(0x652f110,24,48),(0x63ca065,24,59),(0x3053546,25,29),(0x9cf31fd,25,46),(0xa055f,26,43),(0x2cf0a8a,29,31),(0x26db9ed1,29,36),(0xa60d158,29,47),(0xf00c282,31,36),(0x1ffeab,31,43),(0x28abdbf,31,53),(0x8b4f52a,31,55),(0x1a14705c,31,57),(0xd402362,32,53),(0x81dbd1c,33,36),(0x25df709e,34,48),(0x391773e,34,56),(0x937115df,35,36),(0xbf0d3bcf,35,47),(0xd42455f,35,57),(0x7db9cdd,36,36),(0xb1691c,36,44),(0x584e96e,36,50),(0x1d014c2,36,53),(0x712beb54,36,56),(37811,40,43),(0x227f9e3,43,47),(0x8bdaed,43,53),(0x1716ca9,43,57),(0x328dfa5c,44,46),(0x213d7bd5,45,46),(0x1beec411,45,53),(0x57d985a8,45,57),(0x2d1951,46,50),(0x590d3a,46,54),(0x565464ef,46,56),(0x8c0a6e2,47,58),(0x12f4798,48,48),(0xe2d3c9f,48,55),(0x3789befb,48,59),(0x314ab6f6,50,50),(0x7d18fc8,50,53),(0x263779c7,50,59),(0x19a8205f,51,55),(0x2819f60d,53,56),(0x2026281c,53,58),(0x4da0b15b,54,56),(0x148d829e,55,57),(0x9ec6481,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7cfef35,![2,2,2,-1,-1,0,1,-1,1,0,-4,2,0]),(0xbafc3,![15,21,-32,-9,-7,-10,40,17,-39,-3,10,14,18]),(0x5f5f5,![2,28,25,-32,3,2,38,-14,-10,-11,-40,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t2679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2679

namespace W113Vega13.C08.N2680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2e113ab,0x2101111000,[.raw 2 0x3fdd57f 10 0x139020138020c020b06]⟩,⟨2,0xc2c5a51,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xa3bd28,0x1112010000111,[.raw 2 0x15f7fd5 10 0x138020c020b06013902]⟩,⟨2,0x15d28d,0x1001201111000,[.raw 2 0x1f7d57f 12 0x139020c0401380224020b06]⟩,⟨2,0x57a0280,0x1101211000,[.raw 2 0x3f5dd7f 27 0x1390219371f2b102a05bc230a1e0a1602a2100a0f01960e05ee13]⟩,⟨2,0x595b0ec,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xaf6895d,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,0x91cf8c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012f02]⟩,⟨2,0x4baf352,0x1012010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0x7002f0c,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,0x314a864,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe61a70,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1380224020c020b08013902]⟩,⟨2,0x585dac7,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380224020b060139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2680.length) := [(0x187a7,0,0),(0x30dc3,0,1),(0x30c44,0,2),(0x30550,0,3),(0x30869,0,4),(0x3083a,0,5),(0x30a2b,0,6),(0x30bd2,0,7),(0x309fc,0,8),(0x309ec,0,9),(0x30a46,0,10),(0x30a30,0,11),(0x30b03,0,12),(0x18a9b,1,1),(0x30b2d,1,2),(0x303ed,1,3),(0x308ce,1,4),(0x308ed,1,5),(0x30e66,1,6),(0x3084b,1,7),(0x309ed,1,8),(0x30bcf,1,9),(0x305c5,1,10),(0x31029,1,11),(0x30e02,1,12),(0x186cf,2,2),(0x3084c,2,3),(0x30785,2,4),(0x30805,2,5),(0x3091c,2,6),(0x30de9,2,7),(0x3084f,2,8),(0x30caf,2,9),(0x30c8b,2,10),(0x307a9,2,11),(0x30c94,2,12),(0x188d9,3,3),(0x30d83,3,4),(0x30de4,3,5),(0x30a3a,3,6),(0x30965,3,7),(0x30c49,3,8),(0x309b8,3,9),(0x30bbd,3,10),(0x309bd,3,11),(0x30896,3,12),(0x6efd8ba7,3,35),(0x173fa543,3,36),(0x67763395,3,48),(0x187f5,4,4),(0x30b6e,4,5),(0x30c99,4,6),(0x30640,4,7),(0x30b3c,4,8),(0x30b62,4,9),(0x3088e,4,10),(0x30cb0,4,11),(0x30a3f,4,12),(99977,5,5),(0x30b2e,5,6),(0x309ca,5,7),(0x30b6d,5,8),(0x3099f,5,9),(0x30ad7,5,10),(0x30c5d,5,11),(0x308a9,5,12),(0x186ee,6,6),(0x306fc,6,7),(0x30b30,6,8),(0x30b48,6,9),(0x3069f,6,10),(0x30e5b,6,11),(0x30c65,6,12),(0x191d1e27,6,53),(0x187ac,7,7),(0x30a64,7,8),(0x30928,7,9),(0x30e29,7,10),(0x30615,7,11),(0x309df,7,12),(99644,8,8),(0x30a51,8,9),(0x30b35,8,10),(0x30b2f,8,11),(0x30981,8,12),(0x186d7,9,9),(0x307fb,9,10),(0x30ab9,9,11),(0x30d3f,9,12),(0x18754,10,10),(0x305c4,10,11),(0x3081c,10,12),(0x188cf,11,11),(0x30b2e,11,12),(0xc402057,11,43),(0x7f69d63b,11,45),(0x1f2774de,11,46),(0x1b80d213,11,56),(0x18788,12,12),(0x4f00ac22,12,31),(0xc204259f,12,45),(0x4c078a7d,12,48),(0x1441e88,12,54),(0x3f30f80c,12,56),(0x14597d47,12,57),(0x23893a,13,43),(0xf4f752,14,53),(0x8cccfa,16,43),(0x3108901,16,45),(0x9eabec,16,56),(0x7a879b6,17,48),(0xc1b6da,18,43),(0x14a77162,18,48),(0x5730c86,18,54),(0x1b7114e,22,36),(0x1e66cf3,24,32),(0x2f290355,24,35),(0xf0ee49,24,43),(0x2126f6c2,24,45),(0x5258ec0,24,48),(0x104dbdf,26,43),(0x9c37b8c,29,31),(0xd6ee29,29,43),(0x1413f69e,29,47),(0x4a285f1,29,54),(0x1bed9b1,29,55),(0x339f556,31,34),(0x15753260,32,36),(0x7413009,32,53),(0x4ab12c4b,35,36),(0x29e3e736,35,46),(0x68627c9d,35,47),(0x12bd5ebf,35,53),(0x66ea21e,36,43),(0x842e3ef9,36,45),(0x5ba1985,36,46),(0x4bf7700e,36,52),(0x9041762e,36,53),(0x40e4b892,36,56),(0x28a95318,36,57),(0x44858,43,43),(0x4172d20,43,46),(0x2abddb7,43,47),(0x11f28d5,43,51),(0xcbcf73,43,53),(0x1523c0d7,45,53),(0xab8ac16e,45,56),(0x275c8537,46,47),(0x26a52bc6,46,54),(0xe0eadc9,47,55),(0x2bbf422,48,51),(0x17bf953b,48,57),(0x1ea0f2f6,50,53),(0x120cbe64,51,53),(0x13a8855,53,54),(0x1a64fbfa,53,56),(0x17a45dbb,54,56),(0xc6e9de,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x257b4,![9,19,-40,15,-6,29,-16,13,-12,-12,5,25,-14]),(0xf0eb1,![12,40,-12,-17,-2,9,11,-12,3,3,-28,32,8]),(0xee9396,![2,0,-2,0,-2,1,-2,3,-3,-4,4,4,-1]),(0x38a543,![15,25,-5,-4,-4,6,5,-2,-20,-11,-7,40,12]),(0x40d2c7,![2,4,2,-4,-1,-1,0,0,-1,1,-1,2,-1]),(0x14b03b,![15,36,16,-40,-13,-11,1,-4,-5,12,-8,18,-7]),(0xc9e41,![23,-1,-10,-9,-35,9,-17,33,6,-40,31,-9,-34]),(0x43db8,![2,17,-40,12,6,-13,27,1,-26,3,26,22,-3]),(0xa01d4,![9,40,-9,-17,2,-16,32,-14,-5,2,-11,18,18]),(0x1a05f5,![1,15,-16,-1,-2,-10,-10,15,-20,-18,40,9,-11]),(10427,![26,8,40,-34,-27,-24,-18,27,-9,9,4,-32,23])]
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
theorem conclusion : AffineWireTree.Solves t2680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2680

namespace W113Vega13.C08.N2683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3dedcc86b574701184678,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13a02012f020204]⟩,⟨2,0x553d227f55b7f83e66198,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13a0219300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0x28a66b51840b97f3a2368,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x5c22c9f3d56cd8fe93430,0x1000120111100,[.raw 2 0x1fdf55f 36 0x3903802f736193003902d112b012a012605ee2401aa1f0a1902ca180a0f09c919012f02]⟩,⟨2,0x2227f43325cc36cc38070,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,0x125d5abc9ca07ad7dbc20,0x110211000111,[.raw 2 0x35f5fd5 27 0x19300d2b012a0129012604a624141f781e781b780e04f115013a02]⟩,⟨2,0x14121a16325e341ac4060,0x110011020111,[.raw 2 0x35f5fd5 25 0x5380f360f35052f052e022b0e1e0a0e020d14062315013a02]⟩,⟨2,0xdbeaf563771a00a37508,0x1001020110100,[.raw 2 0x1f7f5df 25 0x13602283a19383c2f052e0f2d012b05271e241a1f02104115]⟩,⟨2,0x1a1f6e8cf00bfa50fb010,0x120100111100,[.raw 2 0x37df55f 32 0x7d3a193901af35019631072b012a012602ac220182200a16320e03f417012e02]⟩,⟨2,0x30138b5f92bedd2954250,0x1121001010011,[.raw 2 0x177ddf5 29 0xf3a05390f3805370a350f2e0a2d012b142302200a1d100e2819013202]⟩,⟨2,0x1105dc71bebcc88421b10,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013402]⟩,⟨2,0xd4178e84e4138318ecf8,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,0x6645f1fee5b4ebd59d0,0x1021011000011,[.raw 2 0x1f75ff5 32 0x12e027d3a193901af35019631072b012a012602ac220182200a16320e03f417]⟩,⟨2,0x2f91b5b0d459ba0c7fb68,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xa027dbf2a927f8baaf8,0x1001011120001,[.raw 2 0x1f757fd 39 0x2de3802ac3601e13301af3201af2f02de2e01af2c192b092a062601821902de0606d219013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2683.length) := [(0x1b63136bc497067f0b9f8,1,42),(0x14815ca4a4be0f66fd0b0,2,42),(0xf122af6af079a2ead27f0,13,35),(0x977c48d805462b82338,13,43),(0x60aa8932afbd4b0274208,13,45),(0x30f2a1c50f659e5d53138,13,55),(0x1ecbbc5a117a1cfb03850,14,14),(0x102bbc7317a68c1a06c1e0,14,35),(0x10ca1b144bd4efda5f7c20,14,45),(0xddb7f897c3d02db65cb90,14,47),(0x8380ccad02073699caa10,14,55),(0xc353c874c3f28c561f20,16,31),(0x11dc2b7fca112d013041a,16,43),(0x297925f11a43bf657a058,16,45),(0x22aad3598fefe10249b3a,17,48),(0x92a52ccc7ba6cacc858,17,58),(0x386594f069641213b1fb0,18,55),(0x1bf52f7cecc18ac9f5ec8,19,48),(0x5d6e81c021e2348444,20,43),(0x80512d98ee602d1931772,20,48),(0x38e661d6339ea425d3fc,21,43),(0x6cfcce2a726742b67fd20,22,45),(0x62f4580122943dd422c58,22,46),(0xce56095efbcbcc3e291d0,22,48),(0x5689b123e732778cf4ce,23,43),(0xbdad989366fe980340180,23,58),(0x197083108bc5864b4e080,24,32),(0x25bb2284f49c5daf5ea80,24,35),(0x81008ad18b39686ffa7b0,24,56),(0x190de72171844ae23de8,24,58),(0x1a784168b3b2a5283a190,25,29),(0x402d45cbc6c21449652d8,25,51),(0x1c1954f3b07f7ca9993f8,25,58),(0x600a478be71aaee4d32c,26,43),(0x3467e4571d2c7eb8ddf88,26,48),(0x6993c6aac5b1dfa25f7b8,26,56),(0xe3319a025b0a13b2f410,29,32),(0x7c1e7a0f93cd1f7454380,30,30),(0x7af8a3fbaba3aa2fe2860,30,36),(0x36f848d865e08ee00ae0,30,43),(0x79f209c4cb1728ed36ff0,30,50),(0x3b25682cba10045ba2020,31,36),(0x6e7ee4f2a21f64622998,31,42),(0xde2431ba86128d66a836,31,43),(0xd62305082917661356958,31,45),(0x790eb3240c3b843f12560,31,56),(0x1590f07386bab79c9de0,32,44),(0x2f9d678e3b9348a15e788,32,50),(0xbe712e92374d9b743fc2,33,43),(0xa72ad0325c43f511b2158,33,56),(0x12fe6ecde0edeea2e2858,35,40),(0x1eaacd35cfe9131383d78,35,42),(0xa97836d616570575b62,38,43),(0x33efa455e655bb14a90,38,56),(0x20b502fd6f0590a7ab734,38,58),(0xd32d2348df63ed6b84f,40,43),(0xc1b99520e43ec3b6f874,40,45),(0x15ff85136131db01684a,41,43),(0x16b8a3669569923f4b830,42,44),(0x2124dab4e19ffc935f78,42,47),(0x35d630fcc645e2db5d44,42,53),(0x1f93ef7bb78149cfa904,42,54),(0xfe89f92e9efc4bcb0948,43,55),(0x67aededac1a95e7db10dc,44,56),(0x123d2c739a9e21762b9b10,45,57),(0xc1aafe94c77d6c85f9b3c,46,47),(0x44fe87d79182fe5b40414,46,55),(0xe27f87ad8107f93167d3b,48,52),(0x91c99161b7646cd6f728,48,53),(0x3be1eec1760cb78dd0cec,48,57),(0xa1d49daaf405565e0716c,50,50),(0xd91d51e9269bd9a954124,53,56),(0x53102f8cc97c60cdcc180,54,54),(0x6edf01b688df47abb078c,55,55),(0x1fed9300889f1abab2fc94,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2683

namespace W113Vega13.C08.N2685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,58961,0x1001010121100,[.raw 2 0x1f7775f 29 0x13602030401963a01963801962d062b012902ac240a2101b41d03db11]⟩,⟨2,0x1d335,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902013a02]⟩,⟨2,49157,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13402013a02]⟩,⟨2,0x218d8,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0x34068,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,89496,0x110011000211,[.raw 2 0x35f5ff5 6 0x13a02013402]⟩,⟨2,16742,0x1021011000011,[.raw 2 0x1f75ff5 32 0x12e0201963901af357d321931072b012a012602ac220182200a16320e03f417]⟩,⟨2,0x1c5b9,0x120100111100,[.raw 2 0x37df55f 32 0x1963901af357d321931072b012a012602ac220182200a16320e03f417012e02]⟩,⟨2,21458,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,53173,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1e736,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2685.length) := [(6623,0,0),(13458,0,1),(12925,0,2),(13193,0,3),(13028,0,4),(12920,0,5),(12972,0,6),(12701,0,7),(12919,0,8),(12791,0,9),(12688,0,10),(13205,0,11),(12918,0,12),(6812,1,1),(13723,1,2),(13467,1,3),(12642,1,4),(13082,1,5),(12780,1,6),(13155,1,7),(12357,1,8),(12529,1,9),(12010,1,10),(13419,1,11),(13774,1,12),(15871,1,43),(5840,2,2),(12526,2,3),(13089,2,4),(12783,2,5),(13843,2,6),(12520,2,7),(13270,2,8),(12948,2,9),(13763,2,10),(13282,2,11),(11899,2,12),(68770,2,56),(6127,3,3),(12953,3,4),(13343,3,5),(13901,3,6),(12748,3,7),(11914,3,8),(13802,3,9),(12489,3,10),(13822,3,11),(12665,3,12),(0x3f8ec,3,45),(0x244e2,3,46),(56558,3,48),(0xe21cf,3,54),(0xcc22b,3,56),(6484,4,4),(12859,4,5),(12714,4,6),(12937,4,7),(13102,4,8),(12853,4,9),(13118,4,10),(12659,4,11),(12922,4,12),(6229,5,5),(12628,5,6),(12981,5,7),(13941,5,8),(11927,5,9),(13884,5,10),(12449,5,11),(12695,5,12),(5968,6,6),(13373,6,7),(13603,6,8),(11611,6,9),(13138,6,10),(12235,6,11),(13650,6,12),(6389,7,7),(13004,7,8),(13312,7,9),(13107,7,10),(13266,7,11),(12547,7,12),(5450,8,8),(15260,8,9),(11147,8,10),(13814,8,11),(13508,8,12),(5565,9,9),(14311,9,10),(11410,9,11),(13039,9,12),(5831,10,10),(13359,10,11),(13654,10,12),(6212,11,11),(13385,11,12),(13507,11,43),(6014,12,12),(0x105a33,12,59),(30571,13,43),(42468,14,35),(80046,14,55),(64519,14,56),(0x54e7e,14,59),(27170,16,43),(39810,18,43),(1787,19,43),(80032,19,55),(99294,24,35),(11,24,56),(5953,25,43),(0x2b077,25,57),(3330,26,43),(9486,28,43),(9383,30,43),(0x24845,30,57),(30273,31,35),(72852,31,46),(38753,31,56),(68009,32,51),(34855,32,59),(4141,33,43),(0x12c4e3,35,36),(0x1bb1db,35,46),(0x4cc2e,35,48),(0x918c5,35,51),(0xd8834,35,53),(58314,36,45),(0x38b9f,36,53),(19961,42,55),(12962,42,59),(8742,43,55),(30985,43,59),(0xe7585,44,48),(0x2603b9,44,56),(0xb3fa9,45,46),(0x72ad6,45,50),(0x46ec2,45,52),(0x96a59,45,53),(0xec7e6,45,57),(0xece08,46,47),(0xc879c,46,51),(0x2d94e,46,55),(0x133433,46,59),(0x1283fe,47,56),(0xfdf80,48,50),(0xfd280,48,57),(0x85023,50,50),(0x4dbce,50,52),(0xab605,50,54),(0x319ee,50,56),(0x97e7e,50,59),(0x40ccb,51,53),(0xbd03e,51,54),(0xbb840,51,56),(0x222c2,51,59),(0x10e63d,52,59),(0xfb022,53,56),(0x97a63,54,56),(0x1aa2f,54,57),(0xa5976,54,59),(0x2c773,55,57),(0x34d93,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(408,![0,7,-22,-29,2,17,29,-3,-30,40,-17,18,-2]),(2376,![18,40,-6,9,-7,-6,9,-4,1,-14,-9,19,0]),(190,![3,-4,27,21,-2,5,-12,7,-13,-40,10,-11,13]),(0x564a2,![2,4,1,0,-1,-1,2,-1,-1,-2,-1,1,3]),(20592,![1,0,-4,2,0,-3,-3,2,-2,1,2,4,4]),(771,![1,24,-32,3,-2,-19,6,-7,40,-24,35,-6,-24]),(1893,![2,-12,23,21,-4,-3,-26,15,8,-40,8,-27,24])]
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
theorem conclusion : AffineWireTree.Solves t2685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2685

namespace W113Vega13.C08.N2686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,42679,0x1001010121100,[.raw 2 0x1f7775f 29 0x13602030401963a01963801962d062b012902ac240a2101b41d03db11]⟩,⟨2,92694,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13402013a02]⟩,⟨2,0x31e0b,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0139013006012f02]⟩,⟨2,10950,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902013a02]⟩,⟨2,0x373b0,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,48652,0x121101010001,[.raw 2 0x375ddfd 29 0x2ac3b4b39193801fa3432324b2e192c022b072801d21d048d15012d02]⟩,⟨2,53827,0x110101020011,[.raw 2 0x35ddff5 29 0x1963a01963801962d062b012902ac240a2101b41d03db110136020304]⟩,⟨2,99671,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0130012e06012c02]⟩,⟨2,60584,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,46876,0x110011000211,[.raw 2 0x35f5ff5 6 0x13a02013402]⟩,⟨2,7297,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x19f06,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2686.length) := [(2457,0,0),(4310,0,1),(4069,0,2),(3634,0,3),(4418,0,4),(3436,0,5),(3758,0,6),(3515,0,7),(3364,0,8),(3458,0,9),(3403,0,10),(4106,0,11),(3769,0,12),(1904,1,1),(4193,1,2),(4022,1,3),(3672,1,4),(4000,1,5),(3978,1,6),(4207,1,7),(3526,1,8),(3648,1,9),(3251,1,10),(4616,1,11),(4099,1,12),(0x794644,1,46),(0x16b2f7,1,59),(2258,2,2),(3589,2,3),(3783,2,4),(4186,2,5),(3617,2,6),(4094,2,7),(3648,2,8),(3185,2,9),(3472,2,10),(3465,2,11),(5072,2,12),(2105,3,3),(3612,3,4),(3675,3,5),(4104,3,6),(3831,3,7),(4195,3,8),(4282,3,9),(4227,3,10),(4324,3,11),(3677,3,12),(0x2f42a,3,29),(0xe4a6e,3,54),(0xb6f70,3,57),(2349,4,4),(3697,4,5),(3534,4,6),(3553,4,7),(3593,4,8),(4032,4,9),(3571,4,10),(3384,4,11),(3429,4,12),(2233,5,5),(3638,5,6),(4116,5,7),(4030,5,8),(3555,5,9),(3971,5,10),(3042,5,11),(4470,5,12),(2299,6,6),(3877,6,7),(3976,6,8),(4384,6,9),(3815,6,10),(5130,6,11),(3167,6,12),(7101,6,56),(1977,7,7),(4092,7,8),(3653,7,9),(4144,7,10),(3563,7,11),(4420,7,12),(2080,8,8),(4397,8,9),(4183,8,10),(3976,8,11),(3526,8,12),(2572,9,9),(4199,9,10),(4410,9,11),(2407,9,12),(2269,10,10),(3873,10,11),(3826,10,12),(3155,11,11),(2787,11,12),(2961,12,12),(0x1aefd,12,43),(0x9d39b,12,45),(22199,13,43),(0x29d3f,14,46),(0x1f11d,14,55),(14313,16,43),(28733,16,46),(34922,18,43),(0x24937,18,55),(22792,19,46),(30357,19,55),(4392,19,56),(6705,22,43),(0x186a1,24,35),(10718,25,43),(76812,25,51),(0x3c50d,25,52),(0x47b14,25,56),(0x4e21c,25,57),(43410,25,59),(9192,29,43),(3615,29,48),(0x27d9d,29,55),(0x25dc6,29,56),(16746,31,43),(32005,31,46),(0x337c5,31,55),(0x376ce,31,56),(0x8b32e,34,48),(0x13cdd4,35,48),(0x2a8ba,35,53),(0x189aa,35,56),(0x1fd2bc,36,45),(0x1e605e,36,53),(0xd637f,36,59),(10,40,43),(19756,42,48),(299,43,43),(9502,43,46),(53674,43,47),(3224,43,56),(20840,44,56),(0x54a64,45,46),(0x109533,45,51),(0x4571f,45,52),(0x10a582,45,53),(0x96497,45,57),(0xacb14,45,59),(0x68455,46,48),(0x1fb565,46,51),(0x4e083,46,55),(0x190967,46,58),(0x70c8e,47,59),(0x2f498,48,54),(41523,48,56),(0x16445b,48,57),(0xc9feb,51,53),(0x5f2d5,51,54),(0xafbba,51,56),(30257,55,55),(0xb52ee,55,56),(65504,56,58),(0x63d7e,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3427,![20,40,10,3,-9,-3,13,-8,-9,-19,-16,34,-3]),(115,![0,0,22,-14,-5,20,-12,11,-12,-40,-4,-23,34]),(500,![22,19,25,0,-9,-23,12,-3,-19,-22,-16,40,31]),(312,![5,-1,-9,17,-6,-12,-15,1,4,-31,40,-5,8]),(1828,![0,40,-23,-7,8,-23,21,-27,21,15,16,14,-18]),(34269,![1,2,1,0,0,0,-2,0,-2,1,-3,3,4]),(178,![9,4,-14,8,-6,-16,5,1,-7,-1,13,40,-20]),(966,![6,25,16,7,-4,-2,-4,-5,-5,-40,17,-6,5]),(666,![13,31,27,-16,-2,7,18,-23,-19,6,-40,26,18]),(1941,![1,1,-25,-1,2,-16,27,-10,7,17,8,40,-38])]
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
theorem conclusion : AffineWireTree.Solves t2686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2686

namespace W113Vega13.C08.N2687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5aff3b6,0x1001010121100,[.raw 2 0x1f7775f 24 0x136020304019639019638062b01290a21781d3c1002c50f]⟩,⟨2,0x22d98d,0x1001100111200,[.raw 2 0x1f5f57f 8 0x134020139020b04]⟩,⟨2,0x575da01,0x10110201100,[.raw 2 0x3dd7f5f 11 0x132021937012b012a1907]⟩,⟨2,0xb27fc92,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13402012f02]⟩,⟨2,0xea3f523,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf7f4a6,0x1010012000111,[.raw 2 0x1df7fd5 8 0x139020c04012c02]⟩,⟨2,0x300537b,0x111012000011,[.raw 2 0x3577ff5 10 0x12f0201390138013406]⟩,⟨2,0x123f1f3,0x101102111000,[.raw 2 0x375f57f 8 0x12c020139020c04]⟩,⟨2,0x2672997,0x1101001210011,[.raw 2 0x177ddf5 11 0x1937012b012a1907013202]⟩,⟨2,0x6e635d1,0x110011000211,[.raw 2 0x35f5ff5 8 0x139020b04013402]⟩,⟨2,0x217518b,0x110101020011,[.raw 2 0x35ddff5 24 0x19639019638062b01290a21781d3c1002c50f0136020304]⟩,⟨2,0x60545ff,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2687.length) := [(0xbc103,0,0),(0x17841b,0,1),(0x178337,0,2),(0x177839,0,3),(0x1770a9,0,4),(0x1778d1,0,5),(0x177ff0,0,6),(0x1784e9,0,7),(0x177652,0,8),(0x178082,0,9),(0x17824d,0,10),(0x177e18,0,11),(0x177bf6,0,12),(0xbc0cb,1,1),(0x17800e,1,2),(0x177810,1,3),(0x1778fa,1,4),(0x177a3a,1,5),(0x177ddb,1,6),(0x178174,1,7),(0x1776eb,1,8),(0x178037,1,9),(0x177e3c,1,10),(0x177bf3,1,11),(0x177b5b,1,12),(0x25f8c864,1,46),(0xbc0a3,2,2),(0x177a76,2,3),(0x177a9e,2,4),(0x177949,2,5),(0x178013,2,6),(0x177e48,2,7),(0x17797a,2,8),(0x177f65,2,9),(0x177b1e,2,10),(0x177fd9,2,11),(0x177dd9,2,12),(0xbc223,3,3),(0x1786ec,3,4),(0x17818b,3,5),(0x1781f7,3,6),(0x1771fc,3,7),(0x17843e,3,8),(0x178055,3,9),(0x177316,3,10),(0x1784b3,3,11),(0x1781ab,3,12),(0x1f01d212,3,35),(0x3cc83fb,3,43),(0x609be34d,3,54),(0xbc207,4,4),(0x178541,4,5),(0x177e4d,4,6),(0x1774e6,4,7),(0x1787a0,4,8),(0x177d7d,4,9),(0x1776a4,4,10),(0x1781a1,4,11),(0x1784c7,4,12),(0xbbfe1,5,5),(0x177d25,5,6),(0x1776bb,5,7),(0x178527,5,8),(0x17791e,5,9),(0x177bda,5,10),(0x1780ff,5,11),(0x177d76,5,12),(0xbbd05,6,6),(0x177d49,6,7),(0x177c98,6,8),(0x17768c,6,9),(0x177d45,6,10),(0x177ccc,6,11),(0x178216,6,12),(0xbc429,7,7),(0x177672,7,8),(0x177f87,7,9),(0x17881a,7,10),(0x17781f,7,11),(0x17733d,7,12),(0xbc16e,8,8),(0x177e41,8,9),(0x17750d,8,10),(0x177d86,8,11),(0x17836b,8,12),(0xbba89,9,9),(0x1784c5,9,10),(0x177a2a,9,11),(0x177d1e,9,12),(0xbc37b,10,10),(0x177439,10,11),(0x177271,10,12),(0xbc043,11,11),(0x1786da,11,12),(0x60bccbf,11,43),(0x38f4dbd8,11,56),(0xbc18a,12,12),(0x25cee12,12,43),(0xa5e0f42,12,48),(0x5f6692ec,12,57),(0xd67844,13,43),(0xa823f9,14,56),(0xcc84b94,16,46),(0x8f1ae8b,17,56),(0x1fe9629,18,43),(0xb0c6a13,18,55),(0xa59d87c,18,57),(0x83c75a,19,43),(0x199052,19,56),(0x12a8e51f,24,35),(0x13ffee49,24,45),(0xe8b580,24,46),(0x24306a,25,43),(0x172a7720,27,56),(0xdb14b3,29,55),(0x262d94f9,29,56),(0x3a26479d,29,57),(0x29b0c3,31,43),(0x17ea5f44,31,56),(0x1c6a2cf3,34,46),(0x22d56e9c,34,53),(0xd97a9f9,34,55),(0x7bf2e2e6,35,36),(0x7508037c,35,47),(0x248cc49,36,43),(0x1acf5909,36,45),(0xebcab80,36,53),(0x2162157,36,54),(0x33fd481e,36,55),(0xce0c80d,36,57),(0x29b1c,43,43),(0x12d1279,43,45),(0x59ffed1,43,47),(0x83b3f,43,56),(0xd6cab72,45,45),(0x3a1a3b6,45,46),(0x1f00ce16,45,48),(0x4459f45,45,50),(0x1e5b0e,46,46),(0x593f793d,46,47),(0x22ce5f11,46,53),(0x4ee1611,46,54),(0x3cad3faf,46,55),(0x152b8b1,47,56),(0x4bf1a79,48,52),(0x303a8865,48,53),(0x11667004,48,54),(0x524845e,49,57),(0x2b807f55,50,53),(0x52439c,50,57),(0x41a0089,51,53),(0x1a7a15a8,51,54),(0x41403b52,51,56),(0x4c45da69,51,57),(0x17913c3,53,57),(0x11c3db2f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4d7e8,![24,18,40,23,-10,-24,36,-34,-2,-3,-23,13,4]),(0x427fc,![6,15,-26,-40,-6,-2,31,5,-3,-19,2,36,0]),(0x2398b3,![16,24,-3,2,-7,-5,9,-18,-13,-3,-1,40,0]),(0x12bd472,![0,3,0,1,0,1,-4,1,-2,-1,1,-1,3]),(20292,![1,25,0,13,2,9,-40,11,-24,-13,11,-10,32]),(0x31894,![28,14,3,-36,-38,-20,1,40,-28,8,38,-16,-37]),(0x98b69,![12,17,17,-21,-5,-1,12,-3,-12,5,-40,24,24]),(0x882a9,![14,-16,5,-12,-17,-15,40,-6,13,-33,12,30,-30]),(0x54061,![4,-17,24,7,-8,11,-1,12,8,-40,-12,-29,20]),(0x22604d,![31,29,20,-30,-36,-26,-12,40,-38,6,33,-26,-12]),(0x2921b,![30,-2,40,26,-14,-30,13,-7,-10,-2,-32,22,40]),(0x15cfbba,![0,1,-2,-3,0,1,3,-1,-1,4,-3,4,-1]),(0x1020bb,![2,6,-17,-34,1,7,35,-12,-12,40,-26,35,-11]),(0x162061,![7,14,-5,-3,-5,-25,12,-15,20,-35,27,40,-22])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2687

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2687 : AffineWireTree.Solves t2687 goal := N2687.conclusion
theorem solve2686 : AffineWireTree.Solves t2686 goal := N2686.conclusion
theorem solve2685 : AffineWireTree.Solves t2685 goal := N2685.conclusion
theorem solve2684 : AffineWireTree.Solves t2684 goal := AffineWireTree.combine t2684 l2684 goal solve2685 solve2686
theorem solve2683 : AffineWireTree.Solves t2683 goal := N2683.conclusion
theorem solve2682 : AffineWireTree.Solves t2682 goal := AffineWireTree.combine t2682 l2682 goal solve2683 solve2684
theorem solve2681 : AffineWireTree.Solves t2681 goal := AffineWireTree.combine t2681 l2681 goal solve2682 solve2687
theorem solve2680 : AffineWireTree.Solves t2680 goal := N2680.conclusion
theorem solve2679 : AffineWireTree.Solves t2679 goal := N2679.conclusion
theorem solve2678 : AffineWireTree.Solves t2678 goal := N2678.conclusion
theorem solve2677 : AffineWireTree.Solves t2677 goal := AffineWireTree.combine t2677 l2677 goal solve2678 solve2679
theorem solve2676 : AffineWireTree.Solves t2676 goal := N2676.conclusion
theorem solve2675 : AffineWireTree.Solves t2675 goal := AffineWireTree.combine t2675 l2675 goal solve2676 solve2677
theorem solve2674 : AffineWireTree.Solves t2674 goal := AffineWireTree.combine t2674 l2674 goal solve2675 solve2680
theorem solve2673 : AffineWireTree.Solves t2673 goal := AffineWireTree.combine t2673 l2673 goal solve2674 solve2681
theorem solve2672 : AffineWireTree.Solves t2672 goal := N2672.conclusion
theorem solve2671 : AffineWireTree.Solves t2671 goal := N2671.conclusion
theorem solve2670 : AffineWireTree.Solves t2670 goal := AffineWireTree.combine t2670 l2670 goal solve2671 solve2672
theorem solve2669 : AffineWireTree.Solves t2669 goal := N2669.conclusion
theorem solve2668 : AffineWireTree.Solves t2668 goal := AffineWireTree.combine t2668 l2668 goal solve2669 solve2670
theorem solve2667 : AffineWireTree.Solves t2667 goal := N2667.conclusion
theorem solve2666 : AffineWireTree.Solves t2666 goal := N2666.conclusion
theorem solve2665 : AffineWireTree.Solves t2665 goal := N2665.conclusion
theorem solve2664 : AffineWireTree.Solves t2664 goal := N2664.conclusion
theorem solve2663 : AffineWireTree.Solves t2663 goal := AffineWireTree.combine t2663 l2663 goal solve2664 solve2665
theorem solve2662 : AffineWireTree.Solves t2662 goal := AffineWireTree.combine t2662 l2662 goal solve2663 solve2666
theorem solve2661 : AffineWireTree.Solves t2661 goal := N2661.conclusion
theorem solve2660 : AffineWireTree.Solves t2660 goal := AffineWireTree.combine t2660 l2660 goal solve2661 solve2662
theorem solve2659 : AffineWireTree.Solves t2659 goal := N2659.conclusion
theorem solve2658 : AffineWireTree.Solves t2658 goal := AffineWireTree.combine t2658 l2658 goal solve2659 solve2660
theorem solve2657 : AffineWireTree.Solves t2657 goal := N2657.conclusion
theorem solve2656 : AffineWireTree.Solves t2656 goal := N2656.conclusion
theorem solve2655 : AffineWireTree.Solves t2655 goal := AffineWireTree.combine t2655 l2655 goal solve2656 solve2657
theorem solve2654 : AffineWireTree.Solves t2654 goal := AffineWireTree.combine t2654 l2654 goal solve2655 solve2658
theorem solve2653 : AffineWireTree.Solves t2653 goal := N2653.conclusion
theorem solve2652 : AffineWireTree.Solves t2652 goal := AffineWireTree.combine t2652 l2652 goal solve2653 solve2654
theorem solve2651 : AffineWireTree.Solves t2651 goal := AffineWireTree.combine t2651 l2651 goal solve2652 solve2667
theorem solve2650 : AffineWireTree.Solves t2650 goal := AffineWireTree.combine t2650 l2650 goal solve2651 solve2668
theorem solve2649 : AffineWireTree.Solves t2649 goal := N2649.conclusion
theorem solve2648 : AffineWireTree.Solves t2648 goal := N2648.conclusion
theorem solve2647 : AffineWireTree.Solves t2647 goal := AffineWireTree.combine t2647 l2647 goal solve2648 solve2649
theorem solve2646 : AffineWireTree.Solves t2646 goal := N2646.conclusion
theorem solve2645 : AffineWireTree.Solves t2645 goal := AffineWireTree.combine t2645 l2645 goal solve2646 solve2647
theorem solve2644 : AffineWireTree.Solves t2644 goal := N2644.conclusion
theorem solve2643 : AffineWireTree.Solves t2643 goal := N2643.conclusion
theorem solve2642 : AffineWireTree.Solves t2642 goal := N2642.conclusion
theorem solve2641 : AffineWireTree.Solves t2641 goal := AffineWireTree.combine t2641 l2641 goal solve2642 solve2643
theorem solve2640 : AffineWireTree.Solves t2640 goal := AffineWireTree.combine t2640 l2640 goal solve2641 solve2644
theorem solve2639 : AffineWireTree.Solves t2639 goal := N2639.conclusion
theorem solve2638 : AffineWireTree.Solves t2638 goal := AffineWireTree.combine t2638 l2638 goal solve2639 solve2640
theorem solve2637 : AffineWireTree.Solves t2637 goal := N2637.conclusion
theorem solve2636 : AffineWireTree.Solves t2636 goal := AffineWireTree.combine t2636 l2636 goal solve2637 solve2638
theorem solve2635 : AffineWireTree.Solves t2635 goal := N2635.conclusion
theorem solve2634 : AffineWireTree.Solves t2634 goal := N2634.conclusion
theorem solve2633 : AffineWireTree.Solves t2633 goal := AffineWireTree.combine t2633 l2633 goal solve2634 solve2635
theorem solve2632 : AffineWireTree.Solves t2632 goal := N2632.conclusion
theorem solve2631 : AffineWireTree.Solves t2631 goal := AffineWireTree.combine t2631 l2631 goal solve2632 solve2633
theorem solve2630 : AffineWireTree.Solves t2630 goal := AffineWireTree.combine t2630 l2630 goal solve2631 solve2636
theorem solve2629 : AffineWireTree.Solves t2629 goal := N2629.conclusion
theorem solve2628 : AffineWireTree.Solves t2628 goal := AffineWireTree.combine t2628 l2628 goal solve2629 solve2630
theorem solve2627 : AffineWireTree.Solves t2627 goal := AffineWireTree.combine t2627 l2627 goal solve2628 solve2645
theorem solve2626 : AffineWireTree.Solves t2626 goal := AffineWireTree.combine t2626 l2626 goal solve2627 solve2650
theorem solve2625 : AffineWireTree.Solves t2625 goal := AffineWireTree.combine t2625 l2625 goal solve2626 solve2673
theorem solve2624 : AffineWireTree.Solves t2624 goal := N2624.conclusion
theorem solve2623 : AffineWireTree.Solves t2623 goal := N2623.conclusion
theorem solve2622 : AffineWireTree.Solves t2622 goal := N2622.conclusion
theorem solve2621 : AffineWireTree.Solves t2621 goal := AffineWireTree.combine t2621 l2621 goal solve2622 solve2623
theorem solve2620 : AffineWireTree.Solves t2620 goal := AffineWireTree.combine t2620 l2620 goal solve2621 solve2624
theorem solve2619 : AffineWireTree.Solves t2619 goal := N2619.conclusion
theorem solve2618 : AffineWireTree.Solves t2618 goal := AffineWireTree.combine t2618 l2618 goal solve2619 solve2620
theorem solve2617 : AffineWireTree.Solves t2617 goal := AffineWireTree.combine t2617 l2617 goal solve2618 solve2625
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
    have v2617 : Valid t2617 x := by
      refine push_valid 38 t2519 ⟨negLinear l2519, true⟩ x v2519 ?_
      change 0 < evalLinear (negLinear l2519) x
      rw [evalLinear_neg, e2519]
      exact neg_pos.mpr (hneg 4833 (by decide))
    exact solve2617 x (fun j => hw.nonneg _) (weights_mass w hw) v2617
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
