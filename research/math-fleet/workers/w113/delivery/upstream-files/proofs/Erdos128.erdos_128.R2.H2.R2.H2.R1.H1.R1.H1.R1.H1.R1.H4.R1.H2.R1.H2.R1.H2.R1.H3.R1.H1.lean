import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t4451 := AffineClosure.positive t4450 l4450
def l4451 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5081 := AffineClosure.negative t4451 l4451
def l5081 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5093 := AffineClosure.negative t5081 l5081
def l5093 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5157 := AffineClosure.negative t5093 l5093
def l5157 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t5158 := AffineClosure.positive t5157 l5157
def l5158 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5159 := AffineClosure.positive t5158 l5158
def l5159 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t5160 := AffineClosure.positive t5159 l5159
def l5160 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5161 := AffineClosure.positive t5160 l5160
def t5162 := AffineClosure.negative t5160 l5160
def l5162 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5163 := AffineClosure.positive t5162 l5162
def t5164 := AffineClosure.negative t5162 l5162
def l5164 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5165 := AffineClosure.positive t5164 l5164
def l5165 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,1,-1,-1,1]
def t5166 := AffineClosure.positive t5165 l5165
def t5167 := AffineClosure.negative t5165 l5165
def t5168 := AffineClosure.negative t5164 l5164
def l5168 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5169 := AffineClosure.positive t5168 l5168
def l5169 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5170 := AffineClosure.positive t5169 l5169
def t5171 := AffineClosure.negative t5169 l5169
def l5171 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5172 := AffineClosure.positive t5171 l5171
def t5173 := AffineClosure.negative t5171 l5171
def t5174 := AffineClosure.negative t5168 l5168
def t5175 := AffineClosure.negative t5159 l5159
def l5175 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5176 := AffineClosure.positive t5175 l5175
def l5176 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t5177 := AffineClosure.positive t5176 l5176
def l5177 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5178 := AffineClosure.positive t5177 l5177
def l5178 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5179 := AffineClosure.positive t5178 l5178
def l5179 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5180 := AffineClosure.positive t5179 l5179
def t5181 := AffineClosure.negative t5179 l5179
def t5182 := AffineClosure.negative t5178 l5178
def t5183 := AffineClosure.negative t5177 l5177
def l5183 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5184 := AffineClosure.positive t5183 l5183
def t5185 := AffineClosure.negative t5183 l5183
def t5186 := AffineClosure.negative t5176 l5176
def l5186 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5187 := AffineClosure.positive t5186 l5186
def l5187 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5188 := AffineClosure.positive t5187 l5187
def l5188 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5189 := AffineClosure.positive t5188 l5188
def t5190 := AffineClosure.negative t5188 l5188
def l5190 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5191 := AffineClosure.positive t5190 l5190
def t5192 := AffineClosure.negative t5190 l5190
def l5192 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5193 := AffineClosure.positive t5192 l5192
def t5194 := AffineClosure.negative t5192 l5192
def t5195 := AffineClosure.negative t5187 l5187
def t5196 := AffineClosure.negative t5186 l5186
def l5196 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5197 := AffineClosure.positive t5196 l5196
def l5197 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5198 := AffineClosure.positive t5197 l5197
def t5199 := AffineClosure.negative t5197 l5197
def t5200 := AffineClosure.negative t5196 l5196
def t5201 := AffineClosure.negative t5175 l5175
def l5201 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5202 := AffineClosure.positive t5201 l5201
def l5202 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5203 := AffineClosure.positive t5202 l5202
def t5204 := AffineClosure.negative t5202 l5202
def l5204 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5205 := AffineClosure.positive t5204 l5204
def t5206 := AffineClosure.negative t5204 l5204
def l5206 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5207 := AffineClosure.positive t5206 l5206
def t5208 := AffineClosure.negative t5206 l5206
def t5209 := AffineClosure.negative t5201 l5201
def l5209 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5210 := AffineClosure.positive t5209 l5209
def t5211 := AffineClosure.negative t5209 l5209
def l5211 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5212 := AffineClosure.positive t5211 l5211
def l5212 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5213 := AffineClosure.positive t5212 l5212
def t5214 := AffineClosure.negative t5212 l5212
def l5214 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t5215 := AffineClosure.positive t5214 l5214
def t5216 := AffineClosure.negative t5214 l5214
def t5217 := AffineClosure.negative t5211 l5211
def t5218 := AffineClosure.negative t5158 l5158
def l5218 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5219 := AffineClosure.positive t5218 l5218
def l5219 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5220 := AffineClosure.positive t5219 l5219
def l5220 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5221 := AffineClosure.positive t5220 l5220
def l5221 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t5222 := AffineClosure.positive t5221 l5221
def l5222 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t5223 := AffineClosure.positive t5222 l5222
def t5224 := AffineClosure.negative t5222 l5222
def t5225 := AffineClosure.negative t5221 l5221
def l5225 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5226 := AffineClosure.positive t5225 l5225
def t5227 := AffineClosure.negative t5225 l5225
def l5227 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5228 := AffineClosure.positive t5227 l5227
def t5229 := AffineClosure.negative t5227 l5227
def l5229 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5230 := AffineClosure.positive t5229 l5229
def t5231 := AffineClosure.negative t5229 l5229
def t5232 := AffineClosure.negative t5220 l5220
def t5233 := AffineClosure.negative t5219 l5219
def l5233 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t5234 := AffineClosure.positive t5233 l5233
def l5234 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5235 := AffineClosure.positive t5234 l5234
def l5235 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t5236 := AffineClosure.positive t5235 l5235
def t5237 := AffineClosure.negative t5235 l5235
def t5238 := AffineClosure.negative t5234 l5234
def l5238 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t5239 := AffineClosure.positive t5238 l5238
def t5240 := AffineClosure.negative t5238 l5238
def l5240 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t5241 := AffineClosure.positive t5240 l5240
def t5242 := AffineClosure.negative t5240 l5240
def t5243 := AffineClosure.negative t5233 l5233
def l5243 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t5244 := AffineClosure.positive t5243 l5243
def l5244 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5245 := AffineClosure.positive t5244 l5244
def t5246 := AffineClosure.negative t5244 l5244
def t5247 := AffineClosure.negative t5243 l5243
def l5247 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5248 := AffineClosure.positive t5247 l5247
def t5249 := AffineClosure.negative t5247 l5247
def l5249 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t5250 := AffineClosure.positive t5249 l5249
def l5250 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5251 := AffineClosure.positive t5250 l5250
def t5252 := AffineClosure.negative t5250 l5250
def t5253 := AffineClosure.negative t5249 l5249
def l5253 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t5254 := AffineClosure.positive t5253 l5253
def t5255 := AffineClosure.negative t5253 l5253
def t5256 := AffineClosure.negative t5218 l5218
end W113Vega13.C00

namespace W113Vega13.C00.N5161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,27806,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,37389,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x19175,0x1001010121000,[.raw 2 0x1f7777f 23 0x136020531052f052b0a240221041d0219020e0a020f13]⟩,⟨2,0x60d2c,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020132020a020006]⟩,⟨2,1855,0x1001010112000,[.raw 2 0x1f775ff 8 0x13602012d020004]⟩,⟨2,61332,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5350a3305310530052f0a240a22041d021604151415013202]⟩,⟨2,0x21814,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,28833,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013302]⟩,⟨2,0x192e7,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012c02]⟩,⟨2,11683,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,91363,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5161.length) := [(8721,0,0),(18502,0,1),(18148,0,2),(19044,0,3),(18879,0,4),(17791,0,5),(18939,0,6),(18637,0,7),(19205,0,8),(19272,0,9),(18697,0,10),(19333,0,11),(18483,0,12),(0x298e1,0,47),(8935,1,1),(18496,1,2),(18604,1,3),(18482,1,4),(19005,1,5),(19112,1,6),(18790,1,7),(18943,1,8),(18889,1,9),(19018,1,10),(18708,1,11),(18400,1,12),(9164,2,2),(18912,2,3),(18803,2,4),(18325,2,5),(18842,2,6),(18711,2,7),(18978,2,8),(19022,2,9),(18644,2,10),(18951,2,11),(0x4aa6b3,2,12),(0x660ee5,2,36),(9248,3,3),(18518,3,4),(19073,3,5),(18651,3,6),(18698,3,7),(18539,3,8),(18494,3,9),(18813,3,10),(18478,3,11),(18629,3,12),(0x1544b9,3,47),(9258,4,4),(19005,4,5),(18740,4,6),(18698,4,7),(18681,4,8),(18606,4,9),(18849,4,10),(18550,4,11),(18556,4,12),(8903,5,5),(18622,5,6),(18603,5,7),(18965,5,8),(19014,5,9),(18422,5,10),(19163,5,11),(18736,5,12),(9254,6,6),(18595,6,7),(18515,6,8),(18484,6,9),(18561,6,10),(18608,6,11),(18794,6,12),(62680,6,29),(0x7bc195,6,36),(0x124994,6,50),(0x19c593,6,53),(0x8b924,6,54),(9348,7,7),(18612,7,8),(18664,7,9),(18620,7,10),(18678,7,11),(18719,7,12),(9208,8,8),(18383,8,9),(18609,8,10),(18449,8,11),(18801,8,12),(9179,9,9),(18639,9,10),(18394,9,11),(18787,9,12),(0x3bed4,9,36),(9251,10,10),(18789,10,11),(18865,10,12),(9191,11,11),(18709,11,12),(9251,12,12),(0x34955,12,14),(0xb41a4,12,25),(0x123ef7,12,29),(0x184bf7,12,51),(36344,14,18),(0x3116c,14,22),(0xc464d,14,45),(14919,14,46),(0x57da2,14,52),(0xb84fc,14,54),(35447,17,36),(36815,18,32),(0x35bbc,18,49),(0x3ac87,22,49),(0x19c77,23,29),(0x1874f,23,36),(3992,23,40),(0x2c164,23,50),(0x2a52c,23,54),(99089,24,29),(0x1be544,24,34),(0xe051f,24,36),(0x5563e,24,45),(0xeef98,24,46),(0x296de,24,50),(0x343f5,24,52),(0x7f8aa,24,54),(0x3af09,25,46),(92271,29,29),(3048,29,38),(7249,29,45),(0x3d95d,29,46),(24124,29,47),(0x452d8,29,53),(0x1d7e4,29,54),(0x22685,32,36),(575,32,50),(41266,32,53),(0x8ec4f,33,36),(0x6da6f,33,46),(0x32a06,33,47),(0x6ae13,33,53),(0x4d251,36,45),(0xfd460,36,47),(0x31721f,36,53),(0xc4d8e,36,54),(2105,40,45),(47940,40,53),(45785,43,45),(0x330c8,43,47),(0x69b22,45,49),(0xc52f7,45,51),(0x444e0,45,54),(0x568cf,46,51),(0x9c68d,47,47),(0xb5767,47,48),(0xe6fda,47,50),(42501,47,52),(0x2fd6d,47,53),(0xfa904,48,53),(9687,49,53),(0xb135c,50,50),(0xd4958,50,53),(0x108934,51,52),(0xac3dd,53,54),(0x8d9f9,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1035,![2,-40,2,-13,-20,30,17,6,9,5,25,-9,-20]),(15822,![2,-3,2,-2,2,2,1,-4,-1,-1,-3,4,3]),(1944,![10,-40,-8,-8,4,15,21,-2,-3,-3,8,15,1]),(429,![40,8,19,-12,-6,27,-9,0,-18,-20,-1,-20,6])]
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
theorem conclusion : AffineWireTree.Solves t5161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5161

namespace W113Vega13.C00.N5163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f089,0x1001010100120,[.raw 2 0x1f777df 16 0x1330201370130012f012d012c02240c]⟩,⟨2,12281,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,36120,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013602]⟩,⟨2,0x1a24d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,50371,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,89642,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201360130012f012e012c0a]⟩,⟨2,0x1a61b,0x1001010101120,[.raw 2 0x1f7775f 16 0x1330130012d060137012f012c022408]⟩,⟨2,0x1ab7e,0x101001020011,[.raw 2 0x377dff5 8 0x13702012f020704]⟩,⟨2,38936,0x110101010021,[.raw 2 0x35dddfd 16 0x137012f012c02240801330130012d06]⟩,⟨2,0x1b515,0x1211010000111,[.raw 2 0x1d77fd5 27 0x53705361935053419330531052f14240a22061d040d2317013202]⟩,⟨2,31137,0x110101211001,[.raw 2 0x35ddd7d 14 0x13601320130012f012c0a013302]⟩,⟨2,48197,0x110100211100,[.raw 2 0x35dfd5f 14 0x12f012c012b0601360130012e06]⟩,⟨2,0x1fac0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5163.length) := [(6439,0,0),(12083,0,1),(11844,0,2),(14512,0,3),(13351,0,4),(12920,0,5),(13057,0,6),(12905,0,7),(12784,0,8),(12808,0,9),(12292,0,10),(13313,0,11),(12167,0,12),(7371,1,1),(13909,1,2),(11689,1,3),(11882,1,4),(12043,1,5),(12704,1,6),(12468,1,7),(12991,1,8),(13001,1,9),(13005,1,10),(12144,1,11),(14608,1,12),(7063,2,2),(11784,2,3),(11323,2,4),(13104,2,5),(13132,2,6),(12901,2,7),(12408,2,8),(12403,2,9),(13430,2,10),(12463,2,11),(13319,2,12),(0x29fff9,2,36),(0xe3ed2,2,46),(6506,3,3),(14801,3,4),(12542,3,5),(11684,3,6),(12409,3,7),(13213,3,8),(13188,3,9),(11494,3,10),(13229,3,11),(12559,3,12),(0x247922,3,46),(80695,3,49),(35243,3,52),(7065,4,4),(12543,4,5),(12757,4,6),(12720,4,7),(13061,4,8),(13066,4,9),(11925,4,10),(13376,4,11),(12192,4,12),(6860,5,5),(12870,5,6),(13069,5,7),(12336,5,8),(12321,5,9),(12988,5,10),(13089,5,11),(11845,5,12),(6292,6,6),(12869,6,7),(12897,6,8),(12883,6,9),(13281,6,10),(12510,6,11),(12859,6,12),(0x112ff6,6,34),(0x147025,6,36),(0x3e51c,6,46),(0x665a3,6,47),(0xc571a,6,52),(6498,7,7),(12744,7,8),(12759,7,9),(13201,7,10),(12750,7,11),(12464,7,12),(0xb0932,7,53),(6547,8,8),(13101,8,9),(12800,8,10),(12706,8,11),(13100,8,12),(6564,9,9),(12802,9,10),(12692,9,11),(13115,9,12),(7113,10,10),(12207,10,11),(12703,10,12),(6592,11,11),(12322,11,12),(7259,12,12),(0x1d9fac,12,47),(0xd914a,13,36),(6090,13,48),(0x485e8,13,53),(0xcdff7,13,55),(0x7006d,14,36),(0x2e723,15,53),(0x53937,21,36),(0x79fbf,21,46),(71048,21,53),(0x37566,23,36),(4717,23,40),(18261,23,50),(56029,23,53),(0x13cdcd,24,34),(57663,24,35),(0xb67eb,24,36),(25476,24,40),(0xc9af4,24,46),(18023,24,50),(0x3d34e,24,52),(54062,24,53),(0x33f0e,24,54),(0x32a6b,24,55),(0x35b3c,26,53),(0x298ed,27,53),(0x5cbc3,29,36),(17479,29,49),(0x975a4,33,36),(0x13db72,34,49),(0x12ec7f,35,47),(0x4a661,35,48),(88749,36,38),(0x153278,36,47),(0x1a25d7,36,49),(0x154f15,36,55),(39760,38,45),(25266,40,49),(17561,40,55),(0x64324,43,50),(0x424eb,44,55),(0x35cca,45,45),(0xe9a66,45,49),(0xbfd47,45,52),(0xd60d4,45,55),(0x36b3b,46,47),(18133,46,48),(0xbb0fe,46,49),(0x20b9f,46,51),(0xe2518,46,55),(0xbca56,47,48),(0x24f4b,47,49),(0x15a209,47,50),(0xbb434,47,51),(0x128e31,47,53),(0x4aa43,47,54),(0xce3f6,48,53),(0x316e5,49,52),(0x7d651,49,53),(96511,50,50),(33483,50,54),(80667,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cc3a,![0,1,2,1,-1,2,-2,-1,-2,-2,-4,2,1]),(900,![2,9,23,6,-11,22,-15,-9,-22,-22,-40,18,5]),(385,![1,31,-11,18,15,-33,-9,-15,15,15,-24,-4,40]),(71,![26,-8,7,-40,17,-1,-23,-5,5,5,-4,-5,5]),(379,![26,-39,-35,38,40,4,-9,-1,3,3,-25,18,-27])]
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
theorem conclusion : AffineWireTree.Solves t5163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5163

namespace W113Vega13.C00.N5166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,46951,0x210010000111,[.raw 2 0x3df7fd5 31 0x138020a3505332d321e30052f0a2e052d0127101d021802120c11460c4b1b]⟩,⟨2,0x21feb,0x110020000111,[.raw 2 0x35fffd5 25 0x138020537053205300a2e0a2d0220021d06180617040d1915]⟩,⟨2,59538,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602013002]⟩,⟨2,0x385f5,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013601320130012f012c0a]⟩,⟨2,84610,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,82588,0x110101211001,[.raw 2 0x35ddd7d 14 0x13601320130012f012c0a013302]⟩,⟨2,73701,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d02053805340f3305320f30052f0a24061d04191413]⟩,⟨2,0x3443a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,68394,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5166.length) := [(7762,0,0),(16410,0,1),(16916,0,2),(15333,0,3),(16214,0,4),(15896,0,5),(15829,0,6),(15881,0,7),(16444,0,8),(15852,0,9),(14749,0,10),(16655,0,11),(16695,0,12),(0xc3e0d,0,47),(0x8e46b,0,53),(7916,1,1),(15092,1,2),(17231,1,3),(15416,1,4),(16472,1,5),(16687,1,6),(17241,1,7),(16250,1,8),(16654,1,9),(18257,1,10),(14413,1,11),(14613,1,12),(8076,2,2),(15679,2,3),(15796,2,4),(16024,2,5),(16338,2,6),(15977,2,7),(16704,2,8),(15630,2,9),(15965,2,10),(16449,2,11),(16267,2,12),(14689,2,36),(0x1ed759,2,47),(0x4f16b,2,56),(8540,3,3),(16320,3,4),(16359,3,5),(16011,3,6),(16554,3,7),(15243,3,8),(16809,3,9),(17136,3,10),(15166,3,11),(15346,3,12),(0x10ab95,3,24),(7694,4,4),(16392,4,5),(16496,4,6),(16989,4,7),(16843,4,8),(16242,4,9),(16887,4,10),(15074,4,11),(14954,4,12),(8080,5,5),(15956,5,6),(15919,5,7),(15595,5,8),(16275,5,9),(16215,5,10),(16249,5,11),(16106,5,12),(7947,6,6),(15745,6,7),(15747,6,8),(16109,6,9),(15636,6,10),(16480,6,11),(16634,6,12),(7701,7,7),(14913,7,8),(16327,7,9),(16096,7,10),(16676,7,11),(16953,7,12),(7928,8,8),(15520,8,9),(14536,8,10),(17703,8,11),(17900,8,12),(8283,9,9),(16958,9,10),(15595,9,11),(15654,9,12),(8323,10,10),(15594,10,11),(15946,10,12),(7966,11,11),(15527,11,12),(7736,12,12),(0x15bb77,12,22),(0x6df1d,12,33),(0x2131e8,12,47),(0x9c9b0,12,57),(18118,13,22),(60566,14,29),(0x41d33,14,45),(0x6ad30,14,56),(0x20404,18,47),(0x1f08c,20,56),(13545,21,29),(0x3c01a,21,45),(4275,22,24),(14214,22,45),(0x22fe2,23,29),(0x4c160,23,47),(0x2d54b,23,53),(62036,24,29),(0x52c58,24,34),(0xea682,24,45),(0x5b2bb,24,46),(0x55dea,24,51),(0x75ce8,24,56),(0x30694,26,56),(49721,27,56),(0x1c789,29,29),(0x2bf90,29,31),(0x4f460,29,33),(0x20d95,29,45),(0x3d99e,29,53),(0x7f0fb,29,57),(40513,32,36),(9662,32,40),(0x339b6,32,47),(0x2d8e4,32,50),(67444,32,53),(0x3ceff,33,45),(0xf5bcb,33,46),(0x85508,33,50),(0x631cf,33,53),(0x7224f,33,55),(0xc477f,33,56),(0x8400c,36,53),(0x3860ef,36,57),(39351,38,48),(31543,40,53),(0x13c9dc,43,47),(0x78854,43,48),(0xc79b7,45,45),(0x6da60,45,51),(0x96764,45,56),(0x53951,46,51),(0x131f64,46,57),(0x78fda,47,49),(0x72754,47,54),(0x2435d,47,55),(78182,47,57),(10781,48,53),(0xb04da,48,57),(0xd1271,49,53),(0x8dae7,50,53),(0x2d577e,50,54),(16845,50,57),(18769,51,51),(0xec446,51,56),(0x52a3b,54,55),(0xdb053,54,56),(0x2d9d7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23262,![2,-4,-1,0,-3,1,2,3,4,0,2,-3,-4]),(471,![16,-40,-10,-1,-32,9,17,30,36,-2,24,-31,-37]),(173,![23,-37,18,-37,-9,-9,3,-12,33,-25,-40,29,25]),(94946,![4,-2,-2,3,4,0,-1,1,-1,-3,-1,1,-2]),(55120,![0,2,3,-1,0,0,0,-4,-3,0,-4,2,4]),(22437,![1,4,-1,1,0,-3,1,1,1,0,1,-3,3]),(195,![8,40,-6,9,3,-26,10,11,10,-3,13,-30,33]),(53,![40,-21,-20,8,7,-4,7,-17,-10,-7,20,16,17])]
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
theorem conclusion : AffineWireTree.Solves t5166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5166

namespace W113Vega13.C00.N5167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2863ec19da9bc790e,0x210010000111,[.raw 2 0x3df7fd5 34 0x1380201af3901fa327d307d2f01af2e02280827321d3218501201be11640d06a019]⟩,⟨2,0xc12faa111943c4708,0x110021000111,[.raw 2 0x35fdfd5 21 0x131020539053705320530052e021d0618020d0f11]⟩,⟨2,0x64075836cd0c0ab58,0x110101011021,[.raw 2 0x35ddd7d 21 0xf39052e06210420021902180217040d1411013302]⟩,⟨2,0x971aceebe13d34e46,0x1001010100120,[.raw 2 0x1f777df 21 0x133020f39052e06210420021902180217040d1411]⟩,⟨2,0xc97c960cb3230c49e,0x110201000111,[.raw 2 0x35fdfd5 21 0x136020539053705320530052e021d0618020d0f11]⟩,⟨2,0xa57185aee3a83138,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013602]⟩,⟨2,0xc6e0d8b7cc9b5d250,0x110100211100,[.raw 2 0x35dfd5f 35 0x1939193805330530192f2d2b012628221c200a1d08180816080d731b01360130012e06]⟩,⟨2,0x14c5f761d81a6a50f6,0x200100111100,[.raw 2 0x3fdf55f 20 0x12b024b39192e0328022714193c0e1e0d01e10f]⟩,⟨2,0x80617aa172727fd40,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x416deb1d1ac53dc10,0x1211011000011,[.raw 2 0x1d75ff5 20 0x4b39192e0328022714193c0e1e0d01e10f012b02]⟩,⟨2,0x20589e234c380902e,0x1001210111000,[.raw 2 0x1f7757f 21 0x539053705320530052e021d0618020d0f11013602]⟩,⟨2,0x49460bb2b6339452,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x463de58bab24cc67c,0x1001120111000,[.raw 2 0x1f5f57f 21 0x539053705320530052e021d0618020d0f11013102]⟩,⟨2,0x550089f04f493fed6,0x110101001120,[.raw 2 0x35ddf5f 32 0x12d0228392838323332301e2f142b01290c1d061a28190c180413080d01911b]⟩,⟨2,0x1e2efdac67405723a,0x1001011200011,[.raw 2 0x1f75ff5 35 0x1360130012e061939193805330530192f2d2b012628221c200a1d08180816080d731b]⟩,⟨2,0x3e753c51888bceaf4,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13601330130060539053705320530052e0620021d020d0f11]⟩,⟨2,0x674dbb92106a385e,0x1201101111000,[.raw 2 0x1f5d57f 34 0x1af3901fa327d307d2f01af2e02280827321d3218501201be11640d06a019013802]⟩,⟨2,0x2ea7beae8a86a96e2,0x1001010110021,[.raw 2 0x1f775fd 32 0x28392838323332301e2f142b01290c1d061a28190c180413080d01911b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5167.length) := [(0x717f5a412d06ef46,3,40),(0x71f5f6fb8112d4178,6,40),(0x3dd2ceb211e0e65c98,12,33),(0x5e78308f6d6ff4fec,13,13),(0xcddff8de6cc9b0bd8,13,17),(0x157129abfa5062059c,13,33),(0xa61d8b005095c24ae,13,53),(0xabb03b90a7bd80754,13,57),(0x558004453f0348664,14,14),(0xef5c94cf92174740,14,17),(0x56c76ee28a9ef84c4,14,52),(0x3532d887c2e1afba9c,14,57),(0x136983e72274dc7cf0,15,53),(0x37e535e112a4a6f8c,16,47),(0x42669c6697b9f2fba,16,53),(0x205d1aa8f9b8c8a1c,17,25),(0x2f5349b5d4535068c,17,29),(0x3406eb211024dd22d4,17,51),(0x9934d0c015a7dc3e0,18,33),(0x56f5e024453261fc6,18,47),(0x34172d55d2f9d1bb0,19,33),(0x4186515b1ecc8e58,19,47),(0x769653eb1608e43e4,20,24),(0x58a9bbcbbbaab047e,20,47),(0x267a7043ffd49f9e2a,21,46),(0xbca84c4645a34016,21,57),(0xf503c5b161caa40,22,22),(0x6b96abad9bb43ecc8,22,24),(0xb8bec4f66712e9e6,22,48),(0x1d30e86f415fd29542,22,56),(0x9a49b0a787127e56a,23,46),(0xcd1069d5618540e8,24,29),(0x230d7b072d7527ec0,24,32),(0x4077a82114f47d30,24,38),(0x293592d48d19a1e1e,24,40),(0x136f0155ef758a98e,24,41),(0xe530c281d8f515422,24,47),(0x2f4c1d7f7e579f725a,24,57),(0x410db96db4d02904,25,25),(0x3e49d908eb33a5900,25,29),(0x80875992c9ab810c4,25,33),(0xc8e40087759de98ca,26,43),(0x46572e2ab7604599e,26,47),(0x1649286217a2392698,26,51),(0x7375a6d54863d84ee,26,57),(0xbe2f90b46d632ea0a,27,46),(0x125e20acf639f8e1d0,27,56),(0x1f43778620d85ce78,28,29),(0x40fc6c0c13680a74,28,32),(0xabd0e4b96a007564a,28,47),(0xf1ace6a021928dd4,29,29),(0x7f5912bce88aaf2,29,38),(0x876fee434545758c,29,39),(0x22582f03ce512fca2,29,40),(0x196ea15807cbf9e58,29,46),(0x96b468ea7092a18d2,30,47),(0x2bb18af207b587ca82,31,45),(0x80b606e053e5ae180,31,46),(0x44bede94a7a90c284,32,32),(0xe88ca341fcdcd99c,32,42),(0x4502ccad8fd97b9f78,32,43),(0xe59117c8a438c60a0,32,47),(0x22494cdef727d37894,32,57),(0x100f144ae60add0716,33,46),(0x492f0ef60b5b56430,33,50),(0x59e087806ac25d1546,33,57),(0x6c1db1fca420f0832,38,45),(0x2f49bfd7c07f055eb,39,47),(0x20617326af6e94cad,39,56),(0x3d6b373ed8acd7c19,40,48),(0x1b2157bdac85a9b9a,40,53),(0x19c09efeca15f5b70,42,56),(0x2be9a3110a6f8c8889,43,51)]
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
theorem conclusion : AffineWireTree.Solves t5167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5167

namespace W113Vega13.C00.N5170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa94cffdebc2c,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013a012f012c022408]⟩,⟨2,0x12cd537ab530,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,0x3c0264d10950,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013602]⟩,⟨2,0x7d80a4facc44,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10272a0ffa7c,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x13702053a05360533052c0a2b1423041d041902121413]⟩,⟨2,0x26c1de11e9d8,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x265517596df0,0x110101211001,[.raw 2 0x35ddd7d 12 0x132012f012c020008013302]⟩,⟨2,0x4e0b978807b4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013102]⟩,⟨2,0x24543adde64c,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53705350a330531052f0a22041d0219021602150a001417013202]⟩,⟨2,0x74040c9d084c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x3dd8fe22000c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013802]⟩,⟨2,0x1e39031ce0e4,0x1010110102100,[.raw 2 0x1dd77df 6 0x13702013a02]⟩,⟨2,0x2945697d9a30,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602013002]⟩,⟨2,0xa6fe51a3308,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x207ff534bd2c,0x101001012011,[.raw 2 0x377ddf5 6 0x13a02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5170.length) := [(0x28b13d73ad400,2,34),(0x282c204f09dbc,2,50),(0x666586b60fcb8,12,12),(0x3b2bce9993372,12,47),(0x89d193076dd8,12,58),(0xa7cbfb2896b8,13,36),(0x4561c07b75d4,13,45),(0x5525f76db9c0,13,53),(0x14310a1c1ae6c,13,58),(0x59b06b175ea38,14,36),(0x59c96c7cb1b0,14,46),(0xe916db4e9ad6,16,47),(0x654a15e1a310,18,35),(0x125fa57ca59f4,18,43),(0x23b2ae175c8,18,51),(0x131fe93a98d4,21,44),(0x34e4c735353c,21,46),(0x25554fdc6848,22,29),(0x4e28dc53c468,23,29),(0x3ce788712f7d8,24,34),(0xc5cc6629fefc,24,45),(0x1dce2f764e87c,24,46),(0x30adb4f8b744,24,47),(0x2bb197e7a58,24,50),(0x11f7160559f3c,24,52),(0xd176a2d5e6a8,24,58),(0x14e08879b6e8,25,34),(0x233013e1bb10,25,50),(0x150fef933478,29,29),(0xf35fcd2706e8,29,47),(0xa4fbb5b85a00,29,48),(0xa054546b64c8,29,56),(0xc08c51539f28,29,58),(0xa5c3721d8af4,34,51),(0x3318395d87dac,34,57),(0x6575a67f4e60,35,43),(0xe55be828aabc,35,48),(0x77e015d9f5860,35,51),(0x1fc97f56788fc,35,53),(0x4dbe764dde86c,36,47),(0x1fbce2dae1908,36,49),(0x227ab94205904,36,51),(0x97634027e8d48,36,57),(0x7855b5d0ff574,36,58),(0x9a4b9689de2,40,49),(0x2a9e20a948c,40,53),(0x15b840a85d64a,43,43),(0x13b15115947c,43,50),(0xa6aad978c4f6,44,49),(0xc70732d3e13a,44,53),(0x7217dbcf9d50,45,45),(0x879abebfe15a,45,57),(0xa9b091aa8962,46,46),(0x23a54f20f0117,46,47),(0x330c59aa0283a,46,48),(0x288a5f1d045fe,46,51),(0x200cd957e328a,46,53),(0x4278924e9d418,46,58),(0x3f5ba64c3b483,47,48),(0x3d669119345a,47,50),(0x291b3f7b2f7c0,47,52),(0xf5fddebb6e17,47,53),(0x63bd1f814d82,47,55),(0x2bb09e5afc303,47,56),(0x339554c093e4e,48,48),(0x118161a0a48fa,48,50),(0xd7a5e23f1dd4,48,53),(0x253711513d6b2,48,56),(0x18804c7c063b8,49,53),(0x1ad86191e4ad0,49,55),(0x442fd495656c0,50,56),(0x316dc260a084a,51,54),(0xea21a7e6f1c8,52,53),(0x583cf70352bb8,52,58),(0x8bcb61d9ebae,53,53),(0x1c8355bfea06,53,58),(0x28578978f33f0,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5170

namespace W113Vega13.C00.N5172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4444c135104c3a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17f35caa4fc1258,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x3929bd694be452e,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013601320130012f012c0a]⟩,⟨2,0x384ab6a93160848,0x1001010100210,[.raw 2 0x1f777f7 10 0x13302013b0136013006]⟩,⟨2,0x73011ff023dd78,0x110101211001,[.raw 2 0x35ddd7d 14 0x13601320130012f012c0a013302]⟩,⟨2,0xb5480e6a26631a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x27c057516ee3286,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602013002]⟩,⟨2,0xc1151d2e16f938,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x108b69b84e7467e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013802]⟩,⟨2,0x1343fd88b802a6,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5172.length) := [(0x140b8d61a21c24,0,40),(0x46c5f6985bee934,12,13),(0x538d1fcb644144e,12,47),(0xf03e7e8cb7cdc2,12,51),(0x23ee9cde03ca310,13,29),(0x84574ab1741b34a,13,45),(0x3e192ec075a1e3a,13,46),(0x5dde9258dda4f6,13,47),(0x1b83815ea3051aa,13,52),(0x328b825922a46f8,13,56),(0x22740951330da98,14,29),(0x130f4231e1f3bd68,14,36),(0x52a7be730081958,14,45),(0xe4b3be7a131880,14,46),(0x74b5f9ab02426cc,14,52),(0x6d659c29620938,16,24),(0x77cecad2575e66,18,50),(0x363de0090d8c4be,18,58),(0xa7a02200b75dc4,19,29),(0xcca666bf8b094a,19,53),(0x4a6fc1e40cc03e8,20,51),(0x181d02e83f5e600,20,53),(0x51538b163feac2e,21,50),(0x14eaf7b540d2cfc,21,58),(0x63107dfe3a3974,22,53),(0x386120537be304,23,29),(0x11c8c897bffe070,23,50),(0x1a3b9534447d542,23,58),(0x4909845930846e8,24,29),(0xff5801fdfe48fac,24,34),(0xdcf857a2ed4fcb4,24,36),(0x781183cfa8eb372,24,45),(0x13535b8103836cce,24,46),(0x8a6127c8bdc3b2e,24,52),(0x1514eabb282753c,25,29),(0x450a156de9560d4,25,52),(0x1b74c3e7cc1c2c,26,29),(0x26a43f6da95d360,26,52),(0x26d2f11bfa43520,26,53),(0x63014b9ad321fc,27,36),(0x1dde2d352536a32,28,50),(0x5c99aad90f6d5f4,28,58),(0x847f39738c708c,29,29),(0x1114a99c1c11ac,29,33),(0x843245bfa00a6,29,39),(0x4ae462c2f387828,29,56),(0x13f91ec82eb1af4,32,48),(0x352dc90c9613514,32,50),(0x1d2bf684da789f8,32,58),(0xbb2c48e84a8cd80,33,36),(0x3903b4047fdcdba,33,52),(0x22f2c14489802e02,34,59),(0x2a7bbd993a9c95a,36,49),(0x1daa83b6ddfc69aa,36,59),(0x1ec187f057729ca,40,48),(0x109a009a38172dc,40,59),(0x6b174d7fb7cb60,41,53),(0x7b56be215eea40,42,53),(0x10551f4cba4cfa,42,58),(0xc9765ff99a2838c,43,43),(0x7b4fc3bc68299ec,43,48),(0x4c0005d32c54af,43,53),(0x12900cb135d450e,43,56),(0x4f4291d14247d7e,44,44),(0x1cf9f8b4b5ccf28,44,54),(0xfe7b78bcb1faaa3,45,45),(0x37d883a8927f949,45,59),(0x508b4f0c9f50349,46,51),(0x95dfdaeea659ed,46,59),(0x233b7b09bcb8d3b,47,47),(0x5163c95c2790072,47,48),(0x69dbd575af8b0ca,47,51),(0x328a0cbf238dc47,47,56),(0x1c2d5ef22ef1810a,50,54),(0x109f7348cb8861a7,50,56),(0x4baa95366bc75fb,50,59),(0x6b2409eadd5c1f,51,52),(0xd9d680bf391c780,52,59),(0x1fccbf4d3f3b712a,54,58),(0xb630ec2abfdf2fb,55,59),(0xd8fe7972c96ec4d,57,58),(0x1f35f5d4eb12d12,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5172

namespace W113Vega13.C00.N5173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4533ae6f85bc5ce,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x7100494e4c82d7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x450a14fa03c3fc6,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013601320130012f012c0a]⟩,⟨2,0x1939eefbba7327c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013602]⟩,⟨2,0x31c736d44ef6072,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x519768dce81a16e,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020f3b0539052f052b021d021a0219040d1411]⟩,⟨2,0x1c4417917348a26,0x1001010110021,[.raw 2 0x1f775fd 21 0xf3b0539052f052b021d021a0219040d1411012d02]⟩,⟨2,0x2252a53a8eb1432,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa8bf81f1181ae0,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0a22021d021a02160215020e0f0f013202]⟩,⟨2,0x106e93288052cec,0x110101211001,[.raw 2 0x35ddd7d 14 0x13601320130012f012c0a013302]⟩,⟨2,0x9859e42ab202ac,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13601330130060132012f012c06]⟩,⟨2,0x13671e0a10d88d4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013802]⟩,⟨2,0x23f9beabb6f3788,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5173.length) := [(0x2e6573b6417d2126,2,50),(0xe1cf056adab91bc,6,58),(0x1fc4fdcaa02a0f60,12,33),(0x3086b68c3d9d70,13,13),(0x191d3689a8005f8,13,22),(0x3207ffbe477e286,13,47),(0x63256a6cb78b08,13,48),(0xba16a5f178d1624,13,52),(0x2d3d761123e77f6,13,53),(0xc0ed1e382d7abe8,13,56),(0x21689892bf0be54,13,59),(0x38f558a5a991f8e,14,45),(0xe16d0f33a4ad9c2,14,59),(0xfe32eaab589034,15,29),(0x39f34eb02246fc,15,47),(0x31c14418caca7b4,15,56),(0x22f85e6e955a91c,17,29),(0x6d61bcd691c6978,20,45),(0x8b1bfae40decb4c,21,58),(0x13c2b426bdf358e,22,46),(0x26d993ee0c1980,22,48),(0x10b0f629c346d8a,22,57),(0x2dcf1cbb98214ec,23,29),(0x138188d2d7dc722,23,53),(0x5c5b36e5a328970,24,36),(0x5925f63aeed023e,24,43),(0x1494e61ff6e1a23a,24,45),(0x55d9ff86575ad22,24,54),(0xb22b774d4f6a6a2,24,56),(0x2c701a05c7e5505a,24,59),(0x7aac4682e107398,25,29),(0x12e574f79761b10,25,53),(0xbda21a2703b4948,25,59),(0x5d7d8f1f66d745c,26,43),(0x9093c5ba38abd92,26,47),(0xadfbee399b4f11a,26,48),(0x10c69767a6c81b4,26,59),(0x10b7a403ecb208c,28,47),(0x8f37df7f4f3a3de,28,57),(0x169d5e9886eff74,29,32),(0x219184fb394f618,29,33),(0xfb4488452285e,29,38),(0x86bf36755b54c2,29,47),(0x2fdbaca98e82c54,29,49),(0x2111cc2b71c5da,29,57),(0x171a9ae54b7658c,29,58),(0x7a5765f23cf64b2,31,45),(0xe0178d5cd4e2ffc,31,53),(0x155d0fc826fc5d1c,32,50),(0x1762152e356bb1a0,32,59),(0x277810d17237ffc,33,36),(0x95d981f5ed026fa,33,45),(0x115f2ba53ff4012,33,50),(0x317d4bcf89453aa,33,52),(0xe6474b4ec20502,33,53),(0xa75d12316ccd564,33,58),(0x9aeed4bb8ad634a,33,59),(0xbbeadd366ad8fc0,35,48),(0xe868197e3bc143,38,47),(0x2c64c878347342,38,56),(0x7239e1e3d828c3,40,47),(0x55321c84ebbc11,40,49),(0x1a646130e51a49b,40,53),(0x100692774839ebc,40,56),(0x1aac9b2de93e233e,43,47),(0x16470f37f220b1b,43,51),(0xe68b34527308720,45,45),(0x7ca0853493126c8,45,57),(0xdc64a4b811158bf,46,46),(0xd2d95d28cbe76f0,47,47),(0x3813ee15169ff4b,49,58),(0x101a8de14e2597bf,51,51),(0x2766dc5ed877f582,51,52),(0xcb2f1814bbcf2e6,53,54),(0x4a3c812651cf64b,53,58),(0x1914434c30462c41,55,57),(0x1faf9a5506ab76a,57,57),(0x12b3e2390a5c87f8,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5173

namespace W113Vega13.C00.N5174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x103fcff0f7eeb1ad138b9066,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x175d21027f81793b39bbab1c,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1330205390a320a310a300a2f052c1e240a230221081c1e15]⟩,⟨2,0x8f19ca57d958ce27391b1ec,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x2588d7bac64d6cab0e4a90e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602013002]⟩,⟨2,0xea31d85f1c3eee7476f4fd2,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013602]⟩,⟨2,0x8e5a50ce68b1c9c6acce9de,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x7ba3a622c55782d08eb425a,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b021e39053519341e2e052c01280a240a1b0c0d5a13]⟩,⟨2,0x23231ab92435dd5ded7f2a,0x110101211001,[.raw 2 0x35ddd7d 25 0x5390a320a310a300a2f052c1e240a230221081c1e15013302]⟩,⟨2,0x248a917401e53133f4bc28,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13601330130060132012f012c06]⟩,⟨2,0x129904cd5908961234954d52,0x1211011000011,[.raw 2 0x1d75ff5 23 0x1e39053519341e2e052c01280a240a1b0c0d5a13012b02]⟩,⟨2,0x3c65b1758fb67ded3b8eedc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013802]⟩,⟨2,0x9663e3cc659a1b79de50c8,0x110100211100,[.raw 2 0x35dfd5f 14 0x12f012c012b0601360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5174.length) := [(0xace113b55763b0eac10d23d8,2,36),(0x83c0a690322fa6d78a26198,12,29),(0x106104e3b7c05cd9e16a0020,13,22),(0xa03570967bdf1a330766820,13,29),(0x4c7b68f9e5bb6fee49f096dc,13,45),(0x2f167ceef4b648041d5c2f4a,13,48),(0x17cf2a6db730e62f1887f282,13,51),(0x2416433637685500e9fdf3b2,13,57),(0xe57d75cdddf063e3bf6f2f8,14,29),(0x88cac0707a6417cb70130c34,14,36),(0x13516952f7cff0e0f74253d6,14,57),(0x7a9c27df82974cbffb7889e,17,48),(0xe367bc4793ab11d4edaae8,19,24),(0x805ac57605a16786c0cf21c,20,47),(0x12d788c208185acd5b2d06d0,20,49),(0x15ebc1d5e29cf1001b4f58a2,22,24),(0xdc0ed29c6575e37f643794a,22,46),(0xb1feed7dfd141609450ee06,22,47),(0x4c16802e8483a4704b39fc,23,47),(0x30d4f5cf9d01a5523cf8000,23,57),(0x9f171d822825a5cf706c6,24,25),(0x82e76e6176ca983da0f04f8,24,26),(0x830aba1b2c6b6d68b100b496,24,34),(0x855ec1cdc748f0b41f0f22d6,24,36),(0x46dbcc4f8e1ee53621d02262,24,46),(0x3b3f629db17d15897d95df1,24,47),(0x2451445aef520a3dc782ce9e,24,48),(0x122f5417738139c66bab4200,24,51),(0x80a2d5671010995273c1bab7,24,57),(0x3594a71fc9c4c2b4ce98f40,25,29),(0xccc85283553ff0d75785d84,25,43),(0x25f11caf1445d3b07fc83ea4,25,48),(0x180f18224978fda600d84a60,25,51),(0x3b8ab1a6250fdda14f4127f8,25,57),(0x6d439e8c11bf8a2d1f5dd94,26,48),(0x129279235c42508fa5f6c42,26,50),(0x1cfbca21a4ca595b16190fc6,26,55),(0xd40dd62a912001415d599f0,29,49),(0x1a7fca8e20d9001d0b7c2a1c,29,50),(0x5ad6e4f28bb330aa7a2c266,29,56),(0x7380b44a9191d93f63835bc,31,47),(0x291c6b74904aa7e3adae85b0,32,36),(0xdaf9976aea0c8ed9390deb6,32,55),(0x1847d3c9c9b64ea0a6060000,33,43),(0x1f48940a18dfab63f2aaf14,33,53),(0x111c093f32920cfee9fcc32e,33,55),(0x40502600eca534621ab64a0,33,57),(0x2189281e9c9462e0a9e60c9e,34,49),(0x35f72a2c356a22f0ba771640,36,47),(0x3b9de2bb9d358b93f194da58,36,53),(0x13768eef1277d645b769236,38,48),(0x577bf2a2428e2ae1b85a564,40,48),(0x11fd7eb76b9a80c87540eed,41,48),(0x21a53fbfa679278c0b8c9381,43,47),(0x2fd62c6471e34cd323474c2e,43,56),(0x9fb63ba630e9f1b92bb14dc3,45,46),(0x22d8bd7b663c6c26ed104387,45,51),(0x27d61ec088b934130c322ae,46,46),(0x1800f40b36d80d0151f350d0,46,51),(0x8a879b6ea803f4237e48ae64,47,50),(0xeaba609a15f5c6a951ca388,47,55),(0xe74127110832bc65b451cf3,47,56),(0x29605021d0ffe143e1d4e92d,49,51),(0x17d3cd208e4a348dd2b797d3,49,55),(0x1a3bd593598c8b666d1e3e0e,49,57),(0x18fd93155be484bc65e82ce,50,51),(0x13a543949eec44d7c6c66fc5,50,56),(0x3e071757781a87457cad06d5,51,52),(0x1aa4989687eb7f7c11c47e99,52,53),(0x1490222aebf68a93ffbc3e90,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4142325edcf3f6911815fe2,![2,1,-1,-1,2,-4,0,1,3,1,2,-2,2]),(0x2442703277c3d153cbb51fa,![0,0,3,1,-2,-3,-1,4,0,1,-2,2,-2]),(0x5d3db4631987f592d7f5416,![2,0,2,1,-2,0,-2,0,-2,-2,4,0,2]),(0x556e0f61a9359f6fb9b2a30,![1,-1,2,-1,0,1,-1,-4,-2,0,-2,2,2]),(0x3228692fedbd17a17e479c,![0,17,-12,-40,14,-5,1,-5,14,15,-4,-18,6]),(0x14b6292f9163f499413b96,![40,9,-10,1,-14,-24,-2,7,-23,8,25,1,36]),(0x1b84bbee4b78c02298a2556,![1,-4,-2,-3,0,1,0,2,3,2,4,-2,-3]),(0xb70ea58385ad4f40ae290f8,![1,-4,-2,-1,-1,-2,2,4,3,3,1,0,-3]),(0xdc628aa9ccb8db7617f0976,![1,4,1,0,-1,-3,-1,3,0,1,-1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t5174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5174

namespace W113Vega13.C00.N5180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4b7693888d3026849adbc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe951446516a98672bb9c,0x100101211001,[.raw 2 0x37ddd7d 14 0x1380132012c060133012f012c06]⟩,⟨2,0xb0b86151a9ab46c2ca74,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1330219380a361e3514340f310a2d022814230620041d0e1c4617]⟩,⟨2,0x14bbaddba7b02339e7dd4,0x110101011021,[.raw 2 0x35ddd7d 16 0x13a0130012f012d012c02240c013302]⟩,⟨2,0x1bfd5edfe4688e8153ed0,0x110101211001,[.raw 2 0x35ddd7d 27 0x19380a361e3514340f310a2d022814230620041d0e1c4617013302]⟩,⟨2,0x1f97de6f56ba1b3c84838,0x1001010101120,[.raw 2 0x1f7775f 16 0x1330130012d06013a012f012c022408]⟩,⟨2,0x56fbc757e2549905ca5ca,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3819370a351e24041f0e1802170210040f020e020d4117012c02]⟩,⟨2,0x41e2f59277339edb2a9c8,0x110010001121,[.raw 2 0x35f7f5d 34 0x1360202c539193802c53501e12f01fa2e042a0127641d321828175014281105a319]⟩,⟨2,0x34a80007c776e51857da8,0x1001010121100,[.raw 2 0x1f7775f 14 0x137020904013a012f012c022408]⟩,⟨2,0x89d2a3f3bd022c28c1f4,0x1011010200110,[.raw 2 0x1d77fd7 14 0x133012f012c0601380132012c06]⟩,⟨2,0x4f080b4cbe0f62965580,0x100101211000,[.raw 2 0x37ddd7f 12 0x1320201380133012f022c08]⟩,⟨2,0x4d9790ed846e8076a18d6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa43c98319e0bfb507986,0x110101010021,[.raw 2 0x35dddfd 16 0x13a012f012c02240801330130012d06]⟩,⟨2,0x3a0f24d237276ddb6e072,0x101101010021,[.raw 2 0x375ddfd 23 0xa3a05330a24021f041d021802120f0f0136012f012e06]⟩,⟨2,0x5acbe1bfdd185a9125144,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380133012f022c08013202]⟩,⟨2,0x2b266b22a647bbe2bfe44,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x9e9e3d699b53763a1ee,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020538053605350f330f300a240a22041d0219040d1915]⟩,⟨2,0x1cb0f9ee78ba246106ea,0x101001020011,[.raw 2 0x377dff5 28 0x13a0203a937323101fa2f0329072864241e1f461d321b461403a915]⟩,⟨2,0x571da78588702277d0b36,0x101001010021,[.raw 2 0x377ddfd 25 0x13a02053705350a2f052e1424041f041606140410020d2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5180.length) := [(0x1703f0a3eedacb936a9924,12,33),(0xb771faef35ab6ca480b78,12,49),(0xd61d9f7d3dffb4e67af0,14,22),(0x11b3ebf831ddcea802cbc,14,36),(0x1014fa25a6b2ba145271e,14,40),(0x9befb07e67005e1f54d36,14,45),(0x13a3335023e3d4478c679a,14,46),(0xc1c34879b036b8a810178,14,54),(0x4385aca20dc46761b24fa,15,45),(0x10b53257c1738048ea9578,15,56),(0xca5d2b8c7665c1bf2f16,16,56),(0x138e786dfeedd3e768db54,17,36),(0x76e614e9f96796addf7f4,17,50),(0x19f040a6869808ee177bc,18,32),(0x8286bfa91f102121d1856,18,47),(0x1738fec214d429303df9ca,18,55),(0x5248d8d7a8fdce9cca0b4,21,36),(0x494037be639051949ba,21,42),(0x32a71671f3dbf864f1890,22,22),(0x4124615f910cc3bebae64,22,46),(0x3785eb19bdad40d200c2c,22,52),(0x5bd3593745f22735014d8,22,54),(0x56c7356351bad4eb25da4,23,29),(0x320b539145d49ee7dcf8,23,40),(0xb1b6eeed843d51521d60,23,54),(0x4c9ab22441715b6fcace8,24,24),(0xb4d9dfaeb8753dde8bce,24,40),(0x18950662b4f365dfc38b20,24,46),(0x9d1fb2df523a3e0c4b9bc,24,50),(0x6a94d574c754fb0059afe,24,53),(0x6f9eeecd3144348235a10,24,54),(0xb34daaa921149733df4bc,27,36),(0x1473ff2628429a4fc9aa2,27,46),(0x52b8703a6dc77bb87bc68,28,36),(0x38abc628bfe738b53064,28,40),(0x5ac13ece587b2c4b5a360,29,29),(0x106ff240e6b2399b955a4,29,40),(0x65d16972d544c2af27e8,31,40),(0x565490c054f0356bb76ec,32,36),(0x24b49b0f4f77476ceaa0,32,42),(0x829b7f9d6e3179f79db06,32,46),(0x13f43b823732aa7fca6c38,33,36),(0x1c1ae8b2b245901c061a64,34,56),(0x146c618c8192b3f5aba82,35,47),(0x1e569c144e48b46e94474,36,38),(0x43d26166d1a2efdf57a6da,36,58),(0x144145d7696715e569c0c9,37,56),(0xae1526cbd3cc5e67c492,38,45),(0xab54af2546742c1daea,38,46),(0xaff4650597e967ef511c,38,50),(0x10f229cb0b2fdc96e4124,39,45),(0x65f7428111ff219aa8c8,39,55),(0xd03b45496383f6fd6f9,40,40),(0x1ba47032290502e721613,40,54),(0x1e942d1913f2ee5f40987,40,55),(0x15f1bb7c51c5a5debdfe9,40,58),(0xd0a8def6ca74159d35ac,42,45),(0x1c4f77b1ef1fa323e24ea,42,46),(0x6cd714eafb491f6ca4dd,42,47),(0xe3b233ae64d3522df3e,42,53),(0x165d9020866c515e2693c,42,56),(0x630edc3ad68b0725cccc9,43,45),(0x353185094d14e81616daa,43,50),(0xa9040645575acbbca9e29,45,49),(0x280dfb6e44ca20cebae3c8,45,54),(0x9852b2525159b29e9b0e6,46,47),(0x1412af12815127a20f18e5,50,50),(0x5ec6930cb8e048219ef3,50,56),(0x1bc495551ca994b4d4970,52,54),(0x2223eabf00ef6b19a4440d,52,55),(0x712835141cc96163694af,56,57),(0x2538a1d67953de393dafe4,57,57),(0xe53da734582bd88550718,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5180

namespace W113Vega13.C00.N5181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe6fc6e077e404,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1330219380a361e3514340f310a2d022814230620041d0e1c4617]⟩,⟨2,0x26caa0c7e2760,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x110d1b9391f94e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x96fa0daae87f0,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3819370a351e24041f0e1802170210040f020e020d4117012c02]⟩,⟨2,0x7132ecc06ba0a,0x110010001121,[.raw 2 0x35f7f5d 34 0x1360202c539193802c53501e12f01fa2e042a0127641d321828175014281105a319]⟩,⟨2,0x407247cc659ec,0x110101211001,[.raw 2 0x35ddd7d 27 0x19380a361e3514340f310a2d022814230620041d0e1c4617013302]⟩,⟨2,0x538357d7731c,0x1001010121001,[.raw 2 0x1f7777d 19 0x130020a370533052d0a240220061d020e0a0f]⟩,⟨2,0x668fc61f16c28,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa3a053805370a33053105301422081d04160415040e1e17013202]⟩,⟨2,0x872432926f5c0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013a02]⟩,⟨2,0x4b34a7daf50e2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013902]⟩,⟨2,0x5a2aa251c106e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x21158a39b045c,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020538053605350f330f300a240a22041d0219040d1915]⟩,⟨2,0x16fd403d0a490,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5181.length) := [(0x16697945af16880,2,36),(0x9790434bf1de,2,40),(0x51cd0fb54e8656,2,46),(0x1baa43d164faf2,2,58),(0x8b8c1426034d8,3,14),(0x1966dfd617d604,6,36),(0x4ef42a40e40a4,6,40),(0xe1b6ca4e38340,9,36),(0x8143f4afc7d9c2,9,52),(0x756095005b026e,9,58),(0x7e83166ede4cc,14,22),(0xa1d3f699eae8,14,40),(0x15f2b851375fac,14,45),(0xf782595de9d6e,14,46),(0x36f09a2b539e8,14,50),(0x11eebfd7dd7b6e,14,53),(0x1fad9473f1a2aa,14,54),(0x148258c50f3bba,15,45),(0x3a14b3af38ce6,16,45),(0x50cd74e083ef0,16,56),(0xffc758adacda,17,50),(0x13f501ca6d748,17,57),(0x9135f4a261214,18,32),(0x30807ba64669a,18,55),(0x27df1ca0eae84,20,29),(0x9e6c3105b97e4,21,36),(0x449331f9033c8,22,29),(0x5bd63b3e3d4e,22,57),(0x3171e72372ab34,22,58),(0x4a7141db61420,23,29),(0xe621e12f1c5d8,24,29),(0x23d30da269b580,24,34),(0x16abcafb761a46,24,45),(0x2c1274b5f57234,24,46),(0x3ba630ab816240,24,48),(0x2515dec5515a7a,24,50),(0x380329fa9128a,27,45),(0xa757ca95dbcd4,29,29),(0x4a4f204b58b70,29,31),(0x2e7e69fe97f8a,29,44),(0xec3ebe3ca8716,29,46),(0x1036e3b1ccbf56,29,48),(0x5a8c8aa83ceb5e,29,58),(0x3048011eed0444,32,36),(0x121334ceab8de,32,40),(0x14673bfc12a1fc,32,50),(0xd8cbf2e81a272,33,45),(0x4b7fa09a9cdf78,34,55),(0x4606f16e3ffad2,34,56),(0x9e1eefa243c2a0,35,57),(0x2c6deb75e2defc,36,55),(0x289137db226678,37,56),(0xd50593c3f32,40,44),(0x14af14850d86,40,49),(0x1e0a803ce36b8,42,56),(0x1a77d493140a1,43,45),(0x280b51cc882f6a,43,56),(0x44f4a707a277d,43,57),(0x39dad715efffe6,45,45),(0x947dd3813011bb,45,51),(0x28f28cbf2ad1ce,45,54),(0xc1ff239bea3a0,46,51),(0x7ddb0b15d03a8,46,56),(0x16f621d55b5523,47,51),(0x44f4a707a277d,47,54),(0x24b08eeadf8bc3,47,56),(0x443e386956f12,47,57),(0x105e1ff33731f7,48,52),(0x4d351ecfaadce4,48,54),(0x446a6da884cde3,51,51),(0x318ecec8f38462,51,53),(0x17c77d83dd732e,51,56),(0x1307ed8d9ebbec,52,55),(0x9d33cea94f0a62,55,57),(0x141365cf1db0689,55,58),(0x394af6d1ff9965,56,57),(0x51f45e3fd2518e,56,58),(0x7415719a05255e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5181

namespace W113Vega13.C00.N5182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x123fa9380edc,0x1000120111100,[.raw 2 0x1fdf55f 29 0x5381937053528240221021f02190e1802170210040f020e4119012c02]⟩,⟨2,0xe8fa5fe8842c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1526c0296cf78,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11b724638b934,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1330219380a361e3514340f310a2d022814230620041d0e1c4617]⟩,⟨2,0x9676464559a4,0x110010001121,[.raw 2 0x35f7f5d 25 0x1360205380f35052f142e0a1d021a0218021404111e0c2315]⟩,⟨2,0x34e182d476e4,0x110101211001,[.raw 2 0x35ddd7d 27 0x19380a361e3514340f310a2d022814230620041d0e1c4617013302]⟩,⟨2,0xc603bdff9c40,0x10110201100,[.raw 2 0x3dd7f5f 21 0x1390205370535053405330a23041d0412020e0a11]⟩,⟨2,0x87f05b9b3858,0x1011010200111,[.raw 2 0x1d77fd5 23 0x539053805330a22021d02160215020e020d0f13013202]⟩,⟨2,0xe4f35967e6e,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020538053605350f330f300a240a22041d0219040d1915]⟩,⟨2,0x9e753f22cec,0x111021000011,[.raw 2 0x357dff5 29 0x12c0205381937053528240221021f02190e1802170210040f020e4119]⟩,⟨2,0x357b9df833a8,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x8cd7444d05ee,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0xacdfffe19b0,0x1101001210011,[.raw 2 0x177ddf5 21 0x5370535053405330a23041d0412020e0a11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5182.length) := [(0x5b7dc8bdee0e8,2,12),(0x2e4ca3053d8d8,3,13),(0x63c13143d0554,3,51),(0x24aca9d42018,6,40),(0x57024e9f42350,6,57),(0x301b4f31e15200,9,12),(0xa3e2ca3300940,9,36),(0x60370b2e12b8,9,40),(0x2f723e7cd576c,9,52),(0x1c7ea5ed3d328,12,14),(0x767f79563c30,12,21),(0x1bc37a5be8380c,12,55),(0x14af0561dc81cc,12,56),(0x1064102bb5108,13,29),(0x9f20b9564b58,13,48),(0x3e5529034eb0,14,29),(0x285a7879f6058,14,36),(0x273300c7510,14,40),(0x33b638ab17638,14,45),(0x3b2370fed6df8,14,46),(0x245d8b0dee808,14,48),(0x2d70904348500,14,52),(0x215bb487ebd44,14,57),(0x18a614c343ba2,16,45),(0x3a938379ed7cc,17,50),(0xb80d6b566b08,20,29),(0x2a86545a8b006,20,45),(0x3b2074f6dc318,21,36),(0x1f3fa7f1562a,22,45),(0x1166dc8640710,22,54),(0x2e16c0567e8,23,29),(0x19b01d0ab2548,24,29),(0x251e776b0d0b8,24,34),(0x23f67bba87578,24,35),(0xa052bacff5f0,24,45),(0x3a11c5a00b19c,24,46),(0xccdca4649828,24,47),(0x3e785fd956848,24,48),(0xd39ba9d2f0b4,24,50),(0x2774aaf6871a8,24,54),(0x1b796bd52eb0,26,45),(0x96988aa40aec,28,57),(0x9823c84a56d0,29,31),(0x1c7274a6bf4b0,29,36),(0x247920589d8,29,40),(0xe67c19faa2c,29,41),(0x55611472b46f8,29,46),(0x38f77bbb02334,29,52),(0x2590b97afc9c4,29,57),(0x141e968cd4454,31,45),(0x35bd351bf85f0,32,36),(0x86799eb0c9ba4,34,55),(0xc9d8d3b085fd0,34,56),(0xf612f7f767464,36,55),(0x5b4adce6e150,36,56),(0x2bbe5965f52e6,37,56),(0x2472080dbe86,38,57),(0x3dec71c505e4,40,55),(0x292eeae1a0cc,42,45),(0x24e80db7bf96,42,56),(0x30f0f08abd140,43,56),(0x421ff300d886f,45,51),(0x244337143a31a,45,54),(0x7c34e0eae4bed,45,55),(0x21caa332593a0,46,51),(0xcf5d222fa2138,46,55),(0x42902551b6712,46,56),(0x2480713772c5c,47,56),(0x1e3d8ac796976,47,57),(0x511c3bf7a5690,48,54),(0x1109e1120d346,48,55),(0x641a6ec9b990e,48,57),(0x965c67f565b26,51,51),(0x265d68cb00f34,51,53),(0x1139a5fdec930,51,56),(0x9584f5b3f399e,52,55),(0x36537652898d0,55,57),(0x5ca9508711d90,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5182

namespace W113Vega13.C00.N5184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3411a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013002]⟩,⟨2,0x226bc,0x1001010200110,[.raw 2 0x1f77fd7 29 0x133022d39143728362d35142f052b042832230c21101c021608127319]⟩,⟨2,0x332dc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,64633,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,86677,0x110101211001,[.raw 2 0x35ddd7d 29 0x2d39143728362d35142f052b042832230c21101c021608127319013302]⟩,⟨2,58624,0x1011010200110,[.raw 2 0x1d77fd7 14 0x133012f012c0601390132013006]⟩,⟨2,0x1d687,0x1011010200111,[.raw 2 0x1d77fd5 14 0x13901330130012f012c0a013202]⟩,⟨2,67685,0x110010001121,[.raw 2 0x35f7f5d 19 0x136020a35052e041d021802160211140c0f0f]⟩,⟨2,38036,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5184.length) := [(9580,0,0),(18293,0,1),(19000,0,2),(19746,0,3),(19180,0,4),(19345,0,5),(18965,0,6),(19600,0,7),(18959,0,8),(18484,0,9),(19344,0,10),(18904,0,11),(19282,0,12),(0x34717,0,29),(0x1a421c,0,47),(9705,1,1),(19632,1,2),(19300,1,3),(19305,1,4),(19525,1,5),(18224,1,6),(19098,1,7),(18816,1,8),(19381,1,9),(18647,1,10),(18403,1,11),(19142,1,12),(9464,2,2),(18579,2,3),(19018,2,4),(18751,2,5),(19177,2,6),(18852,2,7),(19214,2,8),(19560,2,9),(19205,2,10),(19137,2,11),(18562,2,12),(0xbe1190,2,36),(9249,3,3),(18808,3,4),(18418,3,5),(19765,3,6),(18931,3,7),(19475,3,8),(19111,3,9),(19391,3,10),(19623,3,11),(18611,3,12),(0x23d2a9,3,55),(9534,4,4),(18930,4,5),(19264,4,6),(18796,4,7),(18854,4,8),(19257,4,9),(19080,4,10),(19350,4,11),(19094,4,12),(9327,5,5),(19636,5,6),(18563,5,7),(18983,5,8),(19463,5,9),(19212,5,10),(19684,5,11),(18853,5,12),(9539,6,6),(19119,6,7),(18675,6,8),(18566,6,9),(19027,6,10),(19151,6,11),(0x403a27,6,12),(0xab2fa,6,36),(9855,7,7),(20028,7,8),(18756,7,9),(19275,7,10),(18769,7,11),(18340,7,12),(9765,8,8),(18534,8,9),(19587,8,10),(18367,8,11),(18594,8,12),(9718,9,9),(18610,9,10),(18860,9,11),(0x5980f8,9,12),(0xa141a,9,52),(9298,10,10),(18962,10,11),(19333,10,12),(9663,11,11),(20107,11,12),(9398,12,12),(0xbbcd1,12,45),(34064,12,46),(0x249ba5,12,48),(0x632725,12,55),(33418,14,22),(82363,14,29),(0x6128c,14,34),(0xd93b7,14,36),(0x7fc19,14,45),(0x2d24e,14,46),(21148,14,48),(92346,14,52),(18269,14,53),(0x5a599,14,54),(98580,18,29),(0x1b940,18,43),(0x32255,18,47),(75076,18,56),(17645,21,54),(0x2d657,22,47),(0x58576,22,54),(28316,23,34),(9254,23,40),(49216,23,54),(0x5590b,23,56),(0xbb1d9,24,34),(1595,24,40),(0x691d4,24,45),(0x4bd79,24,50),(0x339d0,24,53),(49858,24,54),(0x9d2cf,24,56),(9054,29,31),(0x9bf13,29,36),(22461,29,40),(0x42789,29,44),(0x3f898,29,46),(54097,29,48),(72145,29,49),(0x3b4b4,29,52),(0x4555a,29,54),(0xb6ddb,33,56),(0xb78b0,34,45),(3165,34,47),(0x28aee4,34,55),(46465,34,57),(68105,35,47),(0x1ac757,36,47),(0x10a3d8,36,55),(0xed1af,36,57),(17651,40,45),(21492,40,47),(2065,40,53),(6959,42,47),(0xcb83b,43,45),(0x5dc73,43,47),(0xaa25b,45,52),(0x54f74,45,56),(0x2b74b,46,55),(0x2b36e,47,47),(0x9185e,47,50),(0x1eed51,47,57),(0x5cb29,48,48),(0x43c14,48,55),(9567,54,57),(0x80a2e,55,56),(0xc3381,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16055,![0,3,-2,2,1,-3,-1,3,-3,0,4,-3,1]),(522,![26,-40,-19,21,-6,-8,15,33,30,-36,21,2,-22]),(234,![11,-29,-12,7,9,13,30,-30,-19,-6,-11,40,29]),(3741,![13,-40,-12,20,6,7,17,-1,13,-21,-12,27,-15]),(1611,![11,8,9,-12,3,3,7,-25,10,3,-40,9,31]),(1461,![40,3,-22,7,28,-10,-9,9,-39,4,2,4,16]),(428,![26,27,-25,-40,-12,-35,34,-17,16,18,16,30,-36])]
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
theorem conclusion : AffineWireTree.Solves t5184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5184

namespace W113Vega13.C00.N5185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x31236,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f63f,0x1001010200110,[.raw 2 0x1f77fd7 29 0x133020a360f350534052f052d01280a230620021d021c021228002319]⟩,⟨2,3891,0x1001020111001,[.raw 2 0x1f7f57d 25 0x130020f3805350a31052f052d052b1e24021b0418040e1915]⟩,⟨2,15959,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,13269,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013902]⟩,⟨2,80967,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013902]⟩,⟨2,21482,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa39053805301424021d0418021402121411013102]⟩,⟨2,0x19b0e,0x1001010121000,[.raw 2 0x1f7777f 29 0x139021e3705350531052f052b012a0a240c21101d040e0a020a002d19]⟩,⟨2,79800,0x110101020111,[.raw 2 0x35ddfd5 29 0x1e3705350531052f052b012a0a240c21101d040e0a020a002d19013902]⟩,⟨2,0x1ea80,0x110101211001,[.raw 2 0x35ddd7d 29 0xa360f350534052f052d01280a230620021d021c021228002319013302]⟩,⟨2,0x24e80,0x1011010200111,[.raw 2 0x1d77fd5 12 0x133012f012c020008013202]⟩,⟨2,72822,0x110010001121,[.raw 2 0x35f7f5d 19 0x136020a35052e041d021802160211140c0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5185.length) := [(6858,0,0),(13858,0,1),(13653,0,2),(14845,0,3),(14075,0,4),(13372,0,5),(13933,0,6),(14377,0,7),(13451,0,8),(14090,0,9),(13772,0,10),(14665,0,11),(31632,0,12),(0xdbf48,0,29),(0x189022,0,34),(0x36cf1f,0,47),(0x31d9f2,0,52),(0x75c726,0,56),(7081,1,1),(13049,1,2),(14891,1,3),(14123,1,4),(12746,1,5),(13957,1,6),(15245,1,7),(13389,1,8),(13922,1,9),(14814,1,10),(13821,1,11),(14268,1,12),(6432,2,2),(14215,2,3),(14491,2,4),(13264,2,5),(14890,2,6),(14374,2,7),(13785,2,8),(14413,2,9),(12869,2,10),(15220,2,11),(0x75b1ad,2,12),(0x4a0931,2,36),(6206,3,3),(13703,3,4),(14816,3,5),(13665,3,6),(13643,3,7),(14604,3,8),(13834,3,9),(14615,3,10),(12280,3,11),(14776,3,12),(6750,4,4),(14369,4,5),(14135,4,6),(13665,4,7),(14849,4,8),(13312,4,9),(13995,4,10),(13658,4,11),(13462,4,12),(6691,5,5),(14742,5,6),(14156,5,7),(13818,5,8),(14357,5,9),(12600,5,10),(15793,5,11),(14303,5,12),(6768,6,6),(12988,6,7),(13564,6,8),(14406,6,9),(13787,6,10),(14176,6,11),(13267,6,12),(0x530e93,6,36),(25533,6,54),(7100,7,7),(13786,7,8),(13824,7,9),(15265,7,10),(12518,7,11),(13707,7,12),(6283,8,8),(15174,8,9),(13979,8,10),(14806,8,11),(13651,8,12),(6489,9,9),(13716,9,10),(13759,9,11),(13661,9,12),(0x690359,9,36),(6892,10,10),(13783,10,11),(14788,10,12),(6591,11,11),(14013,11,12),(5921,12,12),(0x1a430,12,21),(52298,12,29),(0x3a571e,12,55),(0x523e9,14,29),(0x993fd,14,34),(0xee6e3,14,45),(0x88829,14,46),(20468,14,53),(0x4a840,14,54),(0xa1f0e,14,57),(19193,18,18),(58140,18,29),(22796,18,40),(0x288ac,18,43),(52684,18,47),(0x44bf9,18,55),(0x1ee43,22,51),(8036,22,55),(10456,23,34),(56349,23,54),(0x119bb8,24,34),(75725,24,36),(0x23a88,24,45),(0x33819,24,46),(4053,24,50),(10864,24,53),(0x93cfe,24,56),(0x36165,24,57),(0x18724,29,29),(0x7db5e,29,35),(24583,29,40),(8296,29,42),(0x54095,29,45),(0x1bea8,29,46),(8863,33,40),(0xb2af0,34,47),(0x1d4823,34,55),(0xaa661,36,45),(0x155c42,36,47),(11689,40,45),(29481,40,55),(37761,42,45),(25628,42,47),(0x1b106e,43,45),(60547,43,57),(9350,44,47),(0x1cf0b3,45,47),(0xa8425,45,54),(0xfede1,45,55),(0x24a678,45,56),(0x20244,46,47),(0x7d003,47,50),(0x1f4fe,47,51),(6269,47,53),(68179,47,54),(0x3f3ab,51,53),(0x18a0c,54,57),(11234,55,56),(0x5766b,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28560,![0,4,1,0,1,-1,0,-3,-1,1,-2,0,3]),(1031,![1,-33,14,-21,-1,27,29,-32,23,-2,-40,27,6]),(23,![16,15,33,-32,-11,38,-14,-24,9,-6,27,-40,-16]),(2002,![40,0,4,3,-14,-4,10,4,-11,-17,6,11,12]),(26939,![0,4,2,-2,0,0,-3,-2,0,1,-2,-1,0]),(1057,![3,-40,-16,17,-1,-4,29,15,-1,-5,20,11,-2]),(131,![14,-8,-7,-30,-10,12,28,-5,40,-19,-26,-7,37]),(2188,![40,3,21,-3,-7,2,-5,-9,-9,-13,32,-1,13]),(68,![6,-5,-26,-16,26,-1,-5,2,-28,35,4,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t5185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5185

namespace W113Vega13.C00.N5189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f1d9,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,0x2bd2a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,85999,0x110101011021,[.raw 2 0x35ddd7d 16 0x13a0130012f012d012c02240c013302]⟩,⟨2,67615,0x1001010100120,[.raw 2 0x1f777df 16 0x13302013a0130012f012d012c02240c]⟩,⟨2,68061,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x19ac6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,86830,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,12734,0x110010001121,[.raw 2 0x35f7f5d 28 0x13602503805375035372f372e012a141d0c180a1714140a1101a017]⟩,⟨2,7490,0x1011010200110,[.raw 2 0x1d77fd7 12 0x133012f012c060132020004]⟩,⟨2,10362,0x101001020011,[.raw 2 0x377dff5 27 0x13a0205390f360f351431282f052e0128021f0e180214040d2d17]⟩,⟨2,8083,0x101001010021,[.raw 2 0x377ddfd 23 0x13a020539053605350a2f052e021f0217041402101413]⟩,⟨2,0x1b3a2,0x1001010101120,[.raw 2 0x1f7775f 16 0x1330130012d06013a012f012c022408]⟩,⟨2,0x18791,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,28959,0x110101211001,[.raw 2 0x35ddd7d 31 0x5390f37233628350f2f03281e2308211020021c0216081246005f1b013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5189.length) := [(23826,0,0),(47588,0,1),(47590,0,2),(47244,0,3),(47682,0,4),(47334,0,5),(47655,0,6),(47792,0,7),(47960,0,8),(47299,0,9),(47394,0,10),(47563,0,11),(47864,0,12),(0x5605b,0,24),(0x1cc02,0,40),(0x11ecce,0,46),(0x18d4f,0,47),(23794,1,1),(47668,1,2),(47230,1,3),(47563,1,4),(47326,1,5),(47765,1,6),(47832,1,7),(48073,1,8),(47192,1,9),(47404,1,10),(47633,1,11),(47640,1,12),(23797,2,2),(47563,2,3),(47569,2,4),(47404,2,5),(47678,2,6),(47649,2,7),(47716,2,8),(47474,2,9),(47722,2,10),(47603,2,11),(47532,2,12),(0x3866fd,2,46),(0x16d2f6,2,47),(23856,3,3),(47303,3,4),(48401,3,5),(47470,3,6),(47424,3,7),(47392,3,8),(48070,3,9),(47604,3,10),(47519,3,11),(46517,3,12),(56998,3,38),(0x396fb,3,50),(0x282832,3,57),(23834,4,4),(47337,4,5),(47670,4,6),(47741,4,7),(47872,4,8),(47321,4,9),(47465,4,10),(47620,4,11),(47937,4,12),(24320,5,5),(47314,5,6),(47119,5,7),(46690,5,8),(48646,5,9),(48000,5,10),(47493,5,11),(46418,5,12),(23802,6,6),(47602,6,7),(47644,6,8),(47427,6,9),(47551,6,10),(47590,6,11),(47916,6,12),(23844,7,7),(47704,7,8),(47256,7,9),(47466,7,10),(47587,7,11),(48327,7,12),(23830,8,8),(47025,8,9),(47486,8,10),(47678,8,11),(48878,8,12),(24169,9,9),(47665,9,10),(47569,9,11),(46526,9,12),(23688,10,10),(47667,10,11),(47208,10,12),(0x13f38d,10,36),(23766,11,11),(47557,11,12),(24451,12,12),(0x9ce48,12,47),(0x5236a,12,51),(0x1bbdf,12,53),(0x182a2e,12,54),(0x94e56,14,36),(23400,14,53),(92995,14,54),(0x2fe34,14,57),(0x24320,18,24),(0x8becd,18,47),(48136,18,53),(0x423d1,21,57),(52858,22,24),(0x1a7c2,22,50),(91098,22,57),(0x1bb73,23,29),(0x51b8e,24,35),(780,24,40),(0x2aa48,24,46),(0x1b67a,24,48),(0x62e98,24,50),(0x94424,24,54),(0xa5b73,24,55),(0x61cd4,24,57),(4853,29,31),(0x3115a,29,45),(5503,31,40),(71731,31,54),(0x3c951,32,45),(41963,36,38),(0x31bbe,36,46),(0x26076b,36,47),(0x1cd2ef,36,54),(0x1e5476,36,58),(9823,38,48),(13625,38,55),(16354,40,45),(2070,40,55),(40894,40,58),(39234,43,45),(0xa9d36,43,47),(0x2d1db,44,45),(0xef71b,45,50),(0x9c320,45,53),(0x1244af,45,54),(0x28c15,45,58),(0x49863,46,48),(64429,46,57),(0xcbac0,47,49),(0xadec1,47,50),(0xc5e4c,47,51),(31889,47,56),(0x78f14,48,48),(0x1f10b,48,57),(0x9d6d1,49,54),(0x166c2e,49,55),(0xbb7ba,50,58),(0x1c66c,54,57),(0x14912b,55,58),(0x2cc46,56,58),(0xf6ce8,57,58),(0xc8777,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2099,![4,2,-21,3,9,-20,1,13,17,21,40,-23,-9]),(1286,![10,9,2,-21,10,-34,7,14,24,-28,-8,1,40]),(86668,![2,3,0,3,1,-2,-1,-2,-4,1,1,0,3]),(112,![17,27,2,31,7,-15,-8,-17,-40,9,14,3,31]),(0x2c76a,![4,-2,0,1,3,-2,-2,-1,0,-2,1,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t5189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5189

namespace W113Vega13.C00.N5191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3b360,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x285d3,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013b012f012c022408]⟩,⟨2,45136,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013701310130012f012e0a]⟩,⟨2,89624,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,80418,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,76977,0x110101011021,[.raw 2 0x35ddd7d 12 0x13b012f012c022408013302]⟩,⟨2,48056,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1330205390f37233628350f2f03281e2308211020021c0216081246005f1b]⟩,⟨2,0x1a76a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,28700,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d021e391e351e333c3001290c1d0a1a550f]⟩,⟨2,88030,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,9176,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,17628,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5191.length) := [(18609,0,0),(36160,0,1),(36618,0,2),(37062,0,3),(36782,0,4),(36798,0,5),(36648,0,6),(37132,0,7),(36988,0,8),(36603,0,9),(36790,0,10),(37185,0,11),(36431,0,12),(0x97f0d,0,24),(0x6934f,0,29),(17416,0,40),(0x224e0a,0,47),(19034,1,1),(37058,1,2),(36352,1,3),(36757,1,4),(36764,1,5),(37120,1,6),(36122,1,7),(36463,1,8),(37214,1,9),(36910,1,10),(36115,1,11),(37479,1,12),(18463,2,2),(36738,2,3),(36786,2,4),(36798,2,5),(36850,2,6),(36692,2,7),(36697,2,8),(36880,2,9),(36768,2,10),(36645,2,11),(36956,2,12),(0x271a7c,2,46),(0x1a1c58,2,50),(0x4da77,2,51),(0xfc9ae,2,57),(18478,3,3),(36804,3,4),(36812,3,5),(36680,3,6),(37060,3,7),(36907,3,8),(36638,3,9),(36732,3,10),(37069,3,11),(36522,3,12),(18408,4,4),(36821,4,5),(36787,4,6),(36852,4,7),(36815,4,8),(36817,4,9),(36809,4,10),(36810,4,11),(36803,4,12),(18390,5,5),(36804,5,6),(36836,5,7),(36828,5,8),(36797,5,9),(36812,5,10),(36831,5,11),(36726,5,12),(18428,6,6),(36650,6,7),(36733,6,8),(36896,6,9),(36846,6,10),(36595,6,11),(36989,6,12),(18557,7,7),(36988,7,8),(36543,7,9),(36730,7,10),(37175,7,11),(36440,7,12),(18443,8,8),(36719,8,9),(36769,8,10),(36992,8,11),(36665,8,12),(18461,9,9),(36832,9,10),(36581,9,11),(36994,9,12),(18401,10,10),(36763,10,11),(36855,10,12),(18578,11,11),(36468,11,12),(18545,12,12),(0x3cbb8b,12,47),(0x19160d,12,51),(22829,13,36),(0x201c7,13,59),(0x53a48,14,36),(0x8888c,14,48),(93216,14,51),(62021,14,57),(0x19beb,14,58),(31360,18,24),(0x18c8b,18,47),(43341,21,56),(71452,22,56),(10065,22,57),(52798,23,29),(0x8ac77,24,35),(75119,24,46),(0x80d11,24,48),(0x86b9e,24,50),(0x18ec8,24,51),(0x7b05b,24,54),(0xea142,24,55),(0x3a19a,24,57),(0x76b72,24,58),(52375,29,31),(0x1db06,29,36),(1288,29,40),(0x45439,29,59),(49748,32,43),(13957,32,45),(32317,32,53),(30667,36,38),(0x799e9,36,44),(26986,38,45),(11953,38,53),(29704,38,55),(39081,40,59),(0x17e449,43,47),(0x548a4,45,45),(0x92cc7,45,53),(0xde323,45,54),(0xd2966,45,59),(0xb6330,46,47),(0x68fc0,46,51),(24796,46,56),(0x38a6a,47,48),(0x8db97,47,50),(81198,47,54),(0x46726,47,57),(0x13dfcf,47,58),(0x89f36,48,48),(22663,48,51),(57521,48,55),(0x3c13f,48,57),(24441,48,58),(0x196a6b,49,55),(0x1073b4,49,57),(0x1dcca2,49,58),(6950,50,53),(0x5a9c9,50,59),(0x2f98f,51,51),(0x69ac8,51,58),(82804,53,56),(34773,53,59),(0x2f5f0,54,57),(87043,54,58),(0x13322b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a742,![0,0,2,-1,-1,3,0,-2,-2,-2,-4,2,1]),(0x21827,![1,1,1,1,1,-3,0,1,0,-2,-1,1,4]),(3921,![2,-4,-1,2,0,0,-1,2,1,-1,0,2,-2]),(637,![21,-40,-8,16,1,2,-10,21,10,-13,-3,21,-20])]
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
theorem conclusion : AffineWireTree.Solves t5191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5191

namespace W113Vega13.C00.N5193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x42f3b9ca91540,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25b56e79f1cf0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13039412c97f8,0x210010001111,[.raw 2 0x3df7f55 12 0x13602013b01380132020908]⟩,⟨2,0x848a275f481b0,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1330205390f37233628350f2f03281e2308211020021c0216081246005f1b]⟩,⟨2,0x2756d8a01ab50,0x1001010211001,[.raw 2 0x1f77d7d 30 0x130023c392d376e353c33642d192b072a64234420101d0a160a1002a719]⟩,⟨2,0x342869b0d8fc0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x26f05bb0464f0,0x201101111000,[.raw 2 0x3f5d57f 8 0x132020904013902]⟩,⟨2,0x5659427ff7eb8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,0x41f77ec3e598,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1330200040132020a04]⟩,⟨2,0x8783c7a97ca70,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d021e391e351e333c3001290c1d0a1a550f]⟩,⟨2,0x2433fb83c2bf0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013a02]⟩,⟨2,0x14dc4de989358,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13802013a012c012b06]⟩,⟨2,0x88d0466265358,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3c053b05390a360535053205300a240818020d1915012c02]⟩,⟨2,0x3add7f175b628,0x110101211001,[.raw 2 0x35ddd7d 31 0x5390f37233628350f2f03281e2308211020021c0216081246005f1b013302]⟩,⟨2,0x127f0aeb6c910,0x210110101100,[.raw 2 0x3dd775f 10 0x13a012c012b06013802]⟩,⟨2,0x116a9adc836b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5193.length) := [(0x2bbd0609e40,0,29),(0x940324260208,2,40),(0x9d0c08740dbd78,2,50),(0x302a52ac46e8b8,2,58),(0x1e86788e7ecb0,13,22),(0x6b11955854ca0,14,29),(0xbb4f212b51110,14,46),(0x16929b2eedeb18,14,48),(0x555a836e6d8e8,14,52),(0x34aab8d1343d2,14,54),(0x71b01f227090,14,57),(0x17b69ba8f93460,14,59),(0x691df71494150,15,47),(0x37fe091c584f2,15,54),(0x175e35424bb8,17,47),(0x5a9d677031c3e,17,54),(0x6ab4c6bce1f70,18,24),(0x48d0cf5841930,18,29),(0x2e64a9e462342,18,54),(0xfec942099ab0,21,59),(0xc98e206402a60,22,24),(0x1ab6232498a10,22,29),(0x2375c3a1319450,24,36),(0xbaf1aa3a58890,24,43),(0x1b25a8255659b0,24,45),(0x4931a37fc7c20,24,51),(0xc48b09724ea40,24,53),(0x440127f30c660,24,55),(0x33034bb080250,24,58),(0xecf9aac325d28,26,47),(0xa8e4ef5447b18,26,56),(0xea6192bf6e958,28,48),(0x664d5a2575e08,29,45),(0xa651392797c18,29,48),(0xd29a32115a3d8,29,55),(0xadc69ea755fe0,29,58),(0xb000da2b05238,29,60),(0x9e7b2f20e6af0,32,36),(0x147744e1e105d0,32,48),(0x21d6907a979250,32,50),(0x364c2208009900,32,55),(0x6c4182a017b30,33,45),(0x60e2e48e08d48,33,57),(0x142229f4648af8,33,59),(0x10092d2349818,38,47),(0x180238009c48,38,56),(0x1373cc1899a00,39,54),(0x31c7cccae9e4,40,48),(0xf2158f30ab0f,40,54),(0x1a952e3fa8878,40,60),(0xbb407ab195c2c,43,47),(0xfe8bb7b6295ec,43,48),(0x3a7a23c6af87c,43,51),(0xa7e90453e6404,43,53),(0x392e7ffd694ee0,45,45),(0x245d7c9c2741ac,45,51),(0x3ad4e48348e78,45,53),(0x8f65e46291c44,46,60),(0x11e36ebc4b7290,47,47),(0x244c61221084b8,47,50),(0x2013d35c4e34d8,47,51),(0x1da0ad270ef3ac,47,60),(0x21d65c56076e44,48,59),(0x1b330a9bbb6dec,49,55),(0xffc38501682b4,49,59),(0x17389e73901490,50,60),(0x37ab5cf20e71bc,51,51),(0x1aa3fc1a606cf4,51,53),(0x255a1b2bcca9c8,52,54),(0x6058708ef5ee4,52,56),(0x2db0e1256869a3,54,57),(0x38230aefdc4e20,56,56),(0xf6f529829a568,56,60),(0x5a427bbe8d9808,57,60),(0x11bbb98cfb2968,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5193

namespace W113Vega13.C00.N5194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x103fb6968d26c1a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,0x3dafd28eacbae0e,0x210010001111,[.raw 2 0x3df7f55 23 0x13602053c0f3b0f380a32052e021d021c021804111413]⟩,⟨2,0x415007b8f3d396c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x5d1e06346e67a30,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3c053905350530052f021a0419021802131413]⟩,⟨2,0x379da4bb83d8988,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x608afd8810e0e38,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4d496bf57300dac,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xd62fbe9f0ba742,0x2001010111001,[.raw 2 0x3f7757d 10 0x13002013b0138012d06]⟩,⟨2,0x3deeac1a7949776,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3c053905350530052f021a0419021802131413012d02]⟩,⟨2,0xab5fe8f86273de,0x1001010200111,[.raw 2 0x1f77fd5 29 0x133020004193c19351e32192f192d0228142310200216060d14035a17]⟩,⟨2,0x5a1565ae12f522,0x1211010000111,[.raw 2 0x1d77fd5 19 0x53c0a39021d021802160211020e0f0f013202]⟩,⟨2,0x2b44a423c798dc,0x1201101110000,[.raw 2 0x1f5d5ff 23 0x53c0f3b0f380a32052e021d021c021804111413013602]⟩,⟨2,0x237d9422db1a4dc,0x1011010200111,[.raw 2 0x1d77fd5 25 0x1e3c0a3b0538192f052b012a021d0c1a04160e154615013202]⟩,⟨2,0x1d82f8dd6db37d6,0x110101211000,[.raw 2 0x35ddd7f 29 0x193c19351e32192f192d0228142310200216060d14035a170133020004]⟩,⟨2,0x54cf48fc16ad8a8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xde25590647c2ec,0x110101211001,[.raw 2 0x35ddd7d 31 0x5390f37233628350f2f03281e2308211020021c0216081246005f1b013302]⟩,⟨2,0x4265b1eac3aa2a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013a02]⟩,⟨2,0x5ae5bb50e44e52,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5194.length) := [(0x188b118adf7f50,13,21),(0x6370a2e84285240,13,22),(0x46ba85bd47ed308,14,23),(0xf819c762c0dd5d4,14,36),(0xe0d65f78708f688,14,46),(0x460d07b7470060a,14,52),(0x1345a9790e8f2e18,14,58),(0x10837df12d39a4d8,14,60),(0x7856765abd1899a,16,47),(0xc1f44b93e2c95f0,18,24),(0x5998f8516be4b84,18,32),(0x9cc5ad6eba22978,18,47),(0x48a548e6fb8d1da,19,47),(0x4abf0a5020457ac,20,49),(0x31f3c49a983635e,21,47),(0xa4d4199dab1bd06,21,53),(0x12377d31fb501646,21,56),(0x3ee9f0a168c0044,21,59),(0x8f81f2d76677e38,21,60),(0xcc35e1ca9d2c520,22,24),(0x71f8b335d965f40,22,49),(0x590c9da6b38595a,22,57),(0x8a264bc8f1b6c4,22,59),(0x7da47dd5ffffa3c,23,29),(0x2fa85db50c0d150,23,49),(0x3ee9f0a168c0044,23,60),(0x1f932718e4f3e7c,24,35),(0x6156e4418917694,24,46),(0xdfe5aafedf184ee,24,54),(0x1066c70c79696d1a,24,55),(0xf7092585a4850d4,24,59),(0x1668debcbc1c2f6,24,60),(0x4887f9a7d1c10c8,25,47),(0xfef17fa4c8202c8,26,47),(0xb84d31e9a854e56,26,60),(0x2330bc46cea7baa,27,48),(0xefc9dff7761c48,29,29),(0x165ab6c10cdea324,29,44),(0x108a33bec2e1a38,29,53),(0x25a12046cb2b806,29,56),(0xe18c5c6ab92ac58,31,45),(0x3d95c5cf26940f0,32,43),(0x89d7667882ab62c,32,45),(0x12ce986afa3b03ba,32,47),(0x41ac0feaf1b4670,32,50),(0x1537c38ef8251f2e,32,53),(0x11b1463ffb38a3ee,32,60),(0x529aa15084bad7a,33,45),(0x1249eb1ccd711e3a,33,56),(0x3548822f58dd63a,33,57),(0x1b52a9ec7c197eb0,33,59),(0x1246a35cf25605cc,33,60),(0x18305434bb18da6c,35,43),(0x150107408983c480,35,47),(0x1671f4a4d66b326,38,45),(0xd659ea4ff338be,40,48),(0x77b18ba8610d3e,40,49),(0xfe0493f8bebb2c1,43,51),(0x24eedd95ffbc8c58,43,56),(0x2b09f9b6a44a815a,45,45),(0x9b6f559870a0d16,47,53),(0x793639f531b5864,47,57),(0x817002f501357e2,48,59),(0x29ff3b29836b51f,48,60),(0xfae12e5f02ffa52,49,55),(0x674b0c5ebe4b916,49,58),(0x16818627ba0c43c4,49,60),(0x1d96c9a504b3ff1b,51,51),(0x1cb129fb9717f22f,51,53),(0x5cf6f502e3dcb57,51,56),(0x67fb78a3da463a7,54,54),(0x3ce0d866274c8c71,56,56),(0x6e30b6a668f6dfb,56,57)]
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
theorem conclusion : AffineWireTree.Solves t5194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5194

namespace W113Vega13.C00.N5195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc64bda834fa144,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1adb7592dd10bf4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc32c1bfc923e68,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013701310130012f012e0a]⟩,⟨2,0x2fde7c2362f414,0x1001010100120,[.raw 2 0x1f777df 16 0x13302013901380136012f012c02240c]⟩,⟨2,0xd57a0ceafa8ab0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04013102]⟩,⟨2,0x628db354785a80,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013902]⟩,⟨2,0x6126ad895236a4,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013902]⟩,⟨2,0xf694380de45694,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1330205370a360f350534052f01280a2302210620021c02121e002319]⟩,⟨2,0x16af36ec2a44d50,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x4d713436f40bcc,0x110101211001,[.raw 2 0x35ddd7d 29 0x5370a360f350534052f01280a2302210620021c02121e002319013302]⟩,⟨2,0xbcaa979059cdbc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x219a35136a460,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13902013402]⟩,⟨2,0x4778bfdace4fc8,0x110101011021,[.raw 2 0x35ddd7d 16 0x13901380136012f012c02240c013302]⟩,⟨2,0x11ae16502c429f8,0x1101001010021,[.raw 2 0x177ddfd 16 0x13802013901360133012f012c02240c]⟩,⟨2,0x2b61780d725b70,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x54447a547631f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5195.length) := [(0x6a8ee9ebf1a5b20,0,24),(0x11c72a85c1bcecd4,0,51),(0x18917caeaa0c830,12,47),(0xb1b0fab7b6f52b4,12,48),(0xc7f20441773edd8,12,53),(0x9eeb41dcfad917c,12,54),(0x163fc9a1d01c408,13,54),(0x211e47ea67a77f0,13,55),(0x3d41c483bf7e320,14,36),(0xc7a457032c114,14,40),(0x2b13b00e1f6dbd4,14,54),(0x107088aa18013a8,15,57),(0x8151623ae7eb08,17,47),(0xa92104a4093580,18,43),(0x6ed4e4d96c26bd8,18,47),(0xa2a482baffbc0,18,53),(0x6957be521001e0,19,47),(0xc907fcd97f004c,21,36),(0x40fa35ffc569b0,22,24),(0xa8c6728e8f85e8,22,53),(0x33eb66ff615ee70,24,35),(0x287ec3805e670e0,24,36),(0x154abd0ea6ae0c,24,40),(0x6f325d33304448c,24,46),(0x774b2ed82576310,24,52),(0x295461d84a0698,24,54),(0x68559c699eae030,24,55),(0xf27b6fd98833c8,29,29),(0x18002d34ed408,29,33),(0x55928da7e7f07bc,29,36),(0x45255167f4b3174,29,48),(0x4388f15cabed90c,29,57),(0xeed963bb14b0,31,40),(0x4ed8baff6322fc,33,40),(0x280668dd616d008,34,36),(0x74be5f3557f3d44,34,48),(0x910933e7dd4810,34,56),(0x1121616c099e76,36,42),(0xb752152de4fcd2e,36,43),(0x112f9e656c1e43c0,36,48),(0x10334459ad7b5e60,36,49),(0x3513ac2e5b5e0,38,45),(0x24f1d5809df64,38,54),(0x340d9323a80adc,39,47),(0x225a3913d88768,39,54),(0xdd22ae1de6e44,40,54),(0xe2dbef0936bdfe,40,57),(0x73f72dd3f858c04,43,43),(0x169c51f9ad2e5bc,43,45),(0x4b139efe7fba20e,43,50),(0x13a8db853b53e46,43,57),(0x7dd19241a83e0f0,45,45),(0x37e065ac5c6756c,45,46),(0x413db8c1fd4082,45,47),(0x52622b72a834a6c,45,51),(0x135141fcc371035c,45,53),(0x98796e71571efca,45,54),(0x2ebc0b2b778226f,46,47),(0x630806337ae3d81,46,56),(0x8246042e3cd0fed,47,47),(0x875e3911a2413a2,47,51),(0xbe315044a2722dc,47,52),(0x4f5d3971fe5d50b,47,53),(0x5cfbde7222be0fc,47,56),(0x5b6107870e31ade,48,48),(0x154f53a0d407954,48,55),(0x148c5fd08fa13e6,48,56),(0x11c9a9798a6a8d34,49,55),(0x6f07510541c465e,51,51),(0x345705424d18630,51,53),(0xd085fab7ec4b58c,51,57),(0x62e980cf43ef62a,52,54),(0x13e9e9ffdc11d4b,53,56),(0x2f5370ff359f57e,54,55),(0x90e7ef7b9fa9f5a,54,56),(0xd37703cab3c8731,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5195

namespace W113Vega13.C00.N5198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,4846,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3ffbf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b8c5,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,0x2c577,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1330205390f37233628350f2f03281e2308211020021c0216081246005f1b]⟩,⟨2,15262,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d021e391e351e333c3001290c1d0a1a550f]⟩,⟨2,0x18e25,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,19777,0x110121000110,[.raw 2 0x35ddfd7 28 0x1af3a19391935022a022701260196241e1f281d281801fa15013002]⟩,⟨2,87781,0x1001010121001,[.raw 2 0x1f7777d 21 0x130020a3a05390535052f0221041d021802110f11]⟩,⟨2,93336,0x110101211001,[.raw 2 0x35ddd7d 31 0x5390f37233628350f2f03281e2308211020021c0216081246005f1b013302]⟩,⟨2,0x1d6d6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5198.length) := [(1167,0,0),(2173,0,1),(2853,0,2),(2471,0,3),(2575,0,4),(2975,0,5),(2617,0,6),(2072,0,7),(2643,0,8),(2012,0,9),(2607,0,10),(2739,0,11),(2946,0,12),(0x19b94f,0,47),(0xb10d3,0,50),(1947,1,1),(3058,1,2),(2708,1,3),(2636,1,4),(2198,1,5),(1748,1,6),(3031,1,7),(2622,1,8),(3043,1,9),(4094,1,10),(642,1,11),(2627,1,12),(954,2,2),(2525,2,3),(2623,2,4),(1903,2,5),(2745,2,6),(2877,2,7),(2891,2,8),(3823,2,9),(3122,2,10),(2010,2,11),(0x58742f,2,12),(0x44037,2,45),(0xc70b3,2,46),(0x4fa44,2,47),(0x6d7d1,2,50),(1113,3,3),(2715,3,4),(2558,3,5),(2853,3,6),(2018,3,7),(2663,3,8),(2801,3,9),(1990,3,10),(2860,3,11),(3012,3,12),(0x256f6,3,47),(1218,4,4),(2545,4,5),(2386,4,6),(2976,4,7),(2386,4,8),(2441,4,9),(2832,4,10),(2376,4,11),(2432,4,12),(1156,5,5),(3037,5,6),(2718,5,7),(2667,5,8),(3047,5,9),(2266,5,10),(3102,5,11),(2126,5,12),(1311,6,6),(2712,6,7),(2204,6,8),(1313,6,9),(2384,6,10),(3258,6,11),(2664,6,12),(0x5ddd7,6,29),(69623,6,50),(0x540e8,6,55),(745,7,7),(2826,7,8),(2794,7,9),(1607,7,10),(2601,7,11),(3456,7,12),(1150,8,8),(2338,8,9),(2070,8,10),(2874,8,11),(2296,8,12),(983,9,9),(2791,9,10),(1699,9,11),(2664,9,12),(0x12a6ff,9,36),(0x32655c,9,45),(0xcc0b8,9,53),(390,10,10),(3212,10,11),(2955,10,12),(1659,11,11),(2451,11,12),(947,12,12),(0x45eb6,12,22),(0x2710b,14,29),(0x10baa2,14,36),(0x264cd,14,54),(0x19bdf,14,57),(9151,17,53),(75571,18,47),(0x38857,22,57),(97154,23,29),(79936,23,43),(0x2fc19,23,47),(13890,23,55),(0x1fa75,23,56),(0x34cca,24,34),(0xc2b04,24,46),(0xa0635,24,48),(14419,24,51),(0x18761,24,53),(0xc6b89,24,54),(0x91fe4,24,55),(0x876ff,24,57),(65183,29,29),(27440,29,33),(21799,29,45),(0x5b350,29,48),(73718,29,55),(0x36f4a,29,56),(0x3600a,32,45),(25419,33,40),(0x645cd,33,50),(0x6822a,33,55),(0x598a3,33,56),(0x7a7c4,33,57),(84778,35,45),(0x7e175,36,47),(0xcf762,36,58),(55984,38,48),(27142,40,48),(0x986f6,43,45),(0x216c50,43,47),(0xae4e5,43,53),(0x7c3fc,45,47),(0x836bc,45,51),(0x95b09,45,58),(0x95e67,46,47),(0x5cd10,47,50),(27537,47,53),(0x6b11a,48,55),(0x142094,48,57),(0x640d8,49,56),(59255,51,53),(31533,53,55),(9787,54,54),(0x23d2b,54,57),(0x5fb29,54,58),(0x193ece,55,58),(88642,56,56),(0x1b5b9,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(872,![1,-8,8,0,-5,7,5,1,-15,-35,19,-1,40]),(0x52d1e,![1,-4,-1,0,0,1,0,-1,2,1,0,2,-3]),(21,![11,-40,-10,0,-3,11,2,-13,22,14,0,19,-28]),(1065,![11,-5,-18,3,-10,-14,9,29,-6,6,40,-8,-6]),(614,![28,40,-21,-9,1,-35,13,1,-16,34,-34,29,-29]),(810,![4,-40,-13,4,-2,12,21,-2,0,-24,-9,30,5]),(395,![11,-30,-38,12,2,-10,16,12,32,37,40,-17,-38]),(505,![8,-5,14,27,-14,4,-25,40,-21,-31,15,-4,-30]),(1764,![37,38,-18,-9,-5,-35,24,-12,-32,-4,12,40,-24])]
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
theorem conclusion : AffineWireTree.Solves t5198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5198

namespace W113Vega13.C00.N5199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3dd673dee44fcc9cc338,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x225d3a136998286c4336,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x16829b3df2d365ea278c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,0x1466f7a0e0d3e8c603f8,0x1001010200110,[.raw 2 0x1f77fd7 32 0x13302193a1439143728363c35052d0528322310212020061606125a0001911b]⟩,⟨2,0x273305b375637a788b7c,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d021e391e351e333c3001290c1d0a1a550f]⟩,⟨2,0x4f2b6dc83a7b2b5a37a,0x110010001121,[.raw 2 0x35f7f5d 27 0x13602053a0a3505330a2f192e0421081d041802130211140c2317]⟩,⟨2,0x1c613b512df3986e4b78,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x56b195fe73128e6d924,0x1001010110021,[.raw 2 0x1f775fd 19 0x1e391e351e333c3001290c1d0a1a550f012d02]⟩,⟨2,0x182775b72eaf26d19b0e,0x110101211001,[.raw 2 0x35ddd7d 32 0x193a1439143728363c35052d0528322310212020061606125a0001911b013302]⟩,⟨2,0x23647aa2ccf6d30c9da6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5199.length) := [(0x8041210a72f20703a47c,3,29),(0x1802500052c1007ec85e4,6,29),(0x66dec4026924d22443f4,12,14),(0x2d1c5c7eae18d5618b98,13,46),(0x22cff841fd2ba61a02c4,13,48),(0x574666d22f3ac12fcc34,14,36),(0xb055cfac7ea8ae8bbc,14,40),(0x16f3921ea81e86e74fb6,14,46),(0x22eec6eec18845ca9968,14,56),(0x4f25ca87090bf6321780,14,57),(0x1c6db17db91f7644e6f4,14,58),(0x180730673bad2a969d2,16,47),(0x36bcce31dc8827c99a26,18,47),(0x44bb1fae0694549ef18,20,54),(0x1011d553719504dd624c,21,56),(0x5a29e5ef7977fd6442c,22,24),(0x6f440d5c8b3350c1d32,22,48),(0xaa94e22cac2cc0c296a,22,54),(0x1314a50acb8afb2d3cea,22,57),(0x7d60ae439d7a4f8cb5a4,24,35),(0x52cdfc4e57b25a49488,24,39),(0xb08a555e258403d1e7b4,24,46),(0x28ad1ad7e6ab79ff41a4,24,51),(0x8ef2f3e69af4afbc983c,24,54),(0xa38e7f1c3840ff18144c,24,55),(0x5c70f65b34c93a1a04bc,24,57),(0x1038d6611168bdd38dfc8,24,58),(0xbabca40804d837be90a,25,58),(0x470a0dd1990ea216d76a,26,47),(0x199d21db78f9b7899184,26,54),(0x57249d5e7cc0d21d22c,26,58),(0xd6fbbaa962d06ad98f8,29,29),(0x14f001489feb2820cbbc,29,32),(0x205ef1449effcb16ae94,29,33),(0x5257fe1573ba070077f4,29,44),(0x3f08860af14708438640,29,48),(0x46b77ad20008793ea2c,29,50),(0xa95f5f5f5a4b5dcbc6c,31,47),(0x492328dbb3b02062a08,32,43),(0x6cea27a5f22e72a15056,32,50),(0x357f9cd968f0fa0799c6,32,53),(0x9a1f3c306d1689eaf14,32,54),(0x8e8576f0bd388c9f031e,32,56),(0xcf546238266e5aac820a,32,58),(0xdb77df1157155f25e94,33,34),(0x319cfcfe0e96e8dc02c,33,39),(0x60f84081edc0b3fec76,33,40),(0x434260e6755d7a5e60f4,33,46),(0x81c317b12870098603b2,33,50),(0x71c8d5d953b166831da,33,51),(0x3b7519cbfa57e3e62a82,33,55),(0x188745b6f662ab047f72,33,56),(0xbdb43f3e3930973b3206,33,57),(0x190f4cdb0a62e82a0d5a,33,58),(0x12cec7f04154a5710eb,38,45),(0x75a00ba83da10418ad6,38,54),(0x330dc31cbca27f6673e,38,56),(0x7e1c48415716eb6874,41,48),(0xbe306c4f2534d1acd444,43,47),(0x502bb4baf137efa940c6,43,53),(0x52f7373e86f653221ef2,45,45),(0x6cb882494ce327c1c355,45,51),(0x19076add2f038b44d094d,45,54),(0x423179f06779b410176,46,54),(0x457e8a9d5b9257597898,47,50),(0x8ac1cf3598075e779b7f,47,52),(0x11c7da70d519f80e0c0d4,47,53),(0x2869a9d99fa24e0a9cd6,47,54),(0xc1f82f721b5851da419,47,58),(0x8aac9b2afc68bf055268,48,48),(0xdf11e2822ce028c6578d,48,57),(0x26174e83d28d9f876153,48,58),(0x8baaf5de938e1be0af22,49,56),(0x6945d69d90b712d330ba,49,58),(0x172984774621d163b8bcc,51,53),(0x45f153bc6a799e24a39b,51,54),(0x571ba41c7523dfc6ed4a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x32779447804e2a16fc,![40,7,-25,-21,11,5,-13,4,-25,-7,8,-5,-1]),(0x18d28319f2f520690d58,![1,0,-2,0,0,-4,0,4,3,1,4,-2,1]),(0x12d0e721cd3d71759d20,![0,4,1,0,0,-2,-2,0,-1,-1,0,0,2]),(0x2583e8d9bf78166a2804,![4,2,-3,-1,1,-1,-1,0,-1,1,-1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t5199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5199

namespace W113Vega13.C00.N5200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x68319fb,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd959eac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x48745a2,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020139020c04]⟩,⟨2,0x4a6c66e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0xd778e16,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1330205370a360f350534052f01280a2302210620021c02121e002319]⟩,⟨2,0x64dbbe1,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x321847f,0x110101211001,[.raw 2 0x35ddd7d 29 0x5370a360f350534052f01280a2302210620021c02121e002319013302]⟩,⟨2,0x76d36d2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5200.length) := [(0x181ac0,0,0),(0x30341b,0,1),(0x302dc3,0,2),(0x303192,0,3),(0x3034f7,0,4),(0x302f23,0,5),(0x3033d2,0,6),(0x303022,0,7),(0x302e6c,0,8),(0x30344a,0,9),(0x3033ce,0,10),(0x3033b4,0,11),(0x303602,0,12),(0x2cc8b840,0,43),(0x1cf54908,0,50),(0x2789e33b,0,56),(0x181837,1,1),(0x302fde,1,2),(0x303051,1,3),(0x30322a,1,4),(0x30312e,1,5),(0x30314f,1,6),(0x303731,1,7),(0x3034e9,1,8),(0x303139,1,9),(0x302f27,1,10),(0x30305d,1,11),(0x302f17,1,12),(0x181af6,2,2),(0x303257,2,3),(0x302f2c,2,4),(0x3034c6,2,5),(0x30305f,2,6),(0x30321f,2,7),(0x3034e7,2,8),(0x302f81,2,9),(0x30303d,2,10),(0x303119,2,11),(0x302e20,2,12),(0x3c928164,2,36),(0x18c63c59,2,56),(0x18191c,3,3),(0x3031cf,3,4),(0x30339b,3,5),(0x303190,3,6),(0x30304c,3,7),(0x30317b,3,8),(0x3031f1,3,9),(0x30335c,3,10),(0x30311a,3,11),(0x303319,3,12),(0xedfbe79,3,51),(0x1819da,4,4),(0x302ef0,4,5),(0x3033cd,4,6),(0x303109,4,7),(0x303171,4,8),(0x30319b,4,9),(0x30330d,4,10),(0x30350f,4,11),(0x30320f,4,12),(0x18198f,5,5),(0x303284,5,6),(0x302fd8,5,7),(0x30330e,5,8),(0x302fdd,5,9),(0x30339b,5,10),(0x30324b,5,11),(0x302e8f,5,12),(0x18184c,6,6),(0x303239,6,7),(0x3030a5,6,8),(0x303360,6,9),(0x3030ee,6,10),(0x30310e,6,11),(0x303466,6,12),(0x1819b5,7,7),(0x303019,7,8),(0x303419,7,9),(0x30338a,7,10),(0x302ed6,7,11),(0x30347e,7,12),(0x1818a2,8,8),(0x3031aa,8,9),(0x302f53,8,10),(0x303195,8,11),(0x30337f,8,12),(0x18194c,9,9),(0x303379,9,10),(0x303243,9,11),(0x303041,9,12),(0x181996,10,10),(0x302f52,10,11),(0x303639,10,12),(0x181ab9,11,11),(0x30334f,11,12),(0x1816c7,12,12),(0x248e493,12,13),(0x17b17cf7,12,26),(0x14ce2454,12,29),(0x2d2069f6,12,33),(0x73f45221,12,47),(0x3e8bcf89,12,48),(0xe08c7222,12,57),(0x10591ccc,13,45),(0xe1c935,13,48),(0xd0c0a1c,13,52),(0x11d964bc,13,55),(0x56f682f7,14,36),(0x22b8b55b,14,47),(0x172af2e0,14,48),(0x1bc7ab85,14,52),(0x526eff7,14,54),(0x3797478,14,55),(0x1ac4ee1c,24,34),(0xb7c2a,24,40),(0x5215d8b8,24,46),(0x7eafa95,24,47),(0x10014395,24,48),(0x7f145f5,24,52),(0x9b4113a,24,53),(0x464ff390,24,54),(0x3ecb5c8d,24,55),(0x30b7913,24,56),(0x5b2085,29,36),(0x1098a842,29,48),(0x6865ef,29,50),(0x9c5d20c,29,52),(0x1b62624a,29,57),(0x1101b4fb,32,36),(0x86408ef,33,34),(0x6c1952,33,40),(0x87fb2d6,33,46),(0xd6d458e,33,50),(0x105ef974,33,55),(0x18487f1b,33,56),(0x5cc259e,34,45),(0xb7d3dca,34,57),(0x665575dc,36,43),(0x98ca39ba,36,47),(0x4e557986,36,51),(0x118d371b,36,57),(0x249c186,40,57),(0x5e3da52d,43,47),(0xe549788,43,48),(0x3f5bdf65,43,57),(0x1edf8f6,45,46),(0x158d9869,45,51),(0x2a88b900,45,54),(0x13af985b,46,54),(0x61f69160,47,48),(0x4a02d984,47,50),(0x4065bf4f,47,56),(0x109ce5d1,49,54),(0x48df2428,49,55),(0x11f3779d,50,54),(0xcc3f26a,51,57),(0x2cd7078,52,57),(0x2271ba50,53,54),(0x29b6546a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a01b,![15,-40,-8,-6,-11,-1,6,19,21,2,14,-2,-9]),(0x16395c,![1,-4,0,1,0,0,0,-1,1,0,-1,4,-1]),(0xf9a6d,![8,-40,3,10,5,2,-1,-8,7,-4,-9,37,-8]),(0x2196e,![26,-28,-17,-17,7,16,-30,40,18,-2,7,-34,-34]),(0xb68a8,![40,1,-38,-2,26,-26,11,4,-15,15,18,10,23]),(0x36bc39,![7,-7,16,9,8,13,-33,11,-16,2,-18,-6,40]),(0xad3fc,![2,-40,4,24,-6,29,6,-22,-7,-13,10,7,-3]),(0x7cd2fc,![4,-3,-3,1,2,-1,-2,3,1,2,0,0,-1]),(0x1d6e00,![40,-34,-29,9,20,-10,-16,35,7,16,-2,-3,-9]),(0xc1f48,![5,4,-3,8,-14,-26,19,2,13,-15,19,24,-40]),(0x12fe17,![3,-40,3,18,-6,19,4,2,5,-17,-11,13,-17]),(0xad4f1,![14,-27,-12,5,-7,5,-14,40,-6,22,25,-34,12]),(0x4ac3d,![37,0,-11,4,40,7,-38,-3,-17,3,-31,11,13]),(0x752dc,![24,1,-32,-14,-4,-14,21,4,0,27,-6,13,-40])]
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
theorem conclusion : AffineWireTree.Solves t5200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5200

namespace W113Vega13.C00.N5203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x753d1e0b9f5c8ec0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360134012b06012c02]⟩,⟨2,0x8e2a4d7c2b037a42,0x1001010101120,[.raw 2 0x1f7775f 14 0x1330130012d0601380224020a06]⟩,⟨2,0x14b4e2f01ed3e06,0x110101011021,[.raw 2 0x35ddd7d 14 0x1380130012d0224020a0a013302]⟩,⟨2,0x7adbc9c89aa67b34,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013302]⟩,⟨2,0x611f9a06cbfbdcbc,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020132020a020006]⟩,⟨2,0x8f67385f034bb290,0x110012001111,[.raw 2 0x35f7f55 10 0x1310130012d06013602]⟩,⟨2,0x99ef3e9c312f03ca,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012d06013102]⟩,⟨2,0xd5cb0206f69cae82,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013602]⟩,⟨2,0x1c5798eedee6423d8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360134012c06]⟩,⟨2,0x5851864816b65590,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x13602000401370130012d022208]⟩,⟨2,0x4bc5399eb92ddf7e,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020a040132020004]⟩,⟨2,0x4f2ae3fcc79ada94,0x110121000110,[.raw 2 0x35ddfd7 28 0x881370b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x3e0c0343911478d6,0x1011010200111,[.raw 2 0x1d77fd5 10 0x133020a020006013202]⟩,⟨2,0xace498fc66a73ee0,0x110101010021,[.raw 2 0x35dddfd 14 0x1380224020a0601330130012d06]⟩,⟨2,0x1f72786a75562312,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x483da6713c9fff38,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881370b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x43a9616066f219aa,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x69fd3ffe9db31adc,0x1001010121001,[.raw 2 0x1f7777d 27 0x1300219370f3605340a330a2f0a2b0a240821081d0218020d2317]⟩,⟨2,0x44ee9601211e2dfe,0x110101020110,[.raw 2 0x35ddfd7 27 0x19370f3605340a330a2f0a2b0a240821081d0218020d2317013002]⟩,⟨2,0x17bb84958a565822,0x1001102111001,[.raw 2 0x1f5f57d 12 0x1360130012d020008013702]⟩,⟨2,0x1197137701bb95622,0x101001010021,[.raw 2 0x377ddfd 23 0x13802053705350534052f0a2402170216041402101413]⟩,⟨2,0x405cd2111ad0c126,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5203.length) := [(0x1610d7c657f0318e,0,40),(0xb90f6a6903761ee,0,42),(0x127134b8d4581dac70,0,55),(0x5e2014a206e607608,2,36),(0xc1493a86bd49e7f0,3,40),(0x697166908fcde25c,13,56),(0x56e2baf3feb599fb0,14,36),(0x128aec3b3b401e1c,14,40),(0xcf51229f92d059ce,16,45),(0x1190302e1819792da,17,52),(0x53a6df30c74eeeaaa,18,47),(0x276fd170cf620589c,18,54),(0xf58f1849f6cc5a50,18,55),(0x224349c3a50a4b01a,20,47),(0xeb9cbb2ea4997c00,21,36),(0x12d101a4c0795c74,22,24),(0xd918f11a69c8c8,22,40),(0xc3ce70a96b9127c0,22,43),(0x4e7558a40953e3bda,22,51),(0x7196ea479e0e9c54,22,54),(0x2db5a136cf0b9fafc,22,55),(0x10c5f6739df2403c,23,29),(0x1af125a5134863cb8,24,34),(0x29a0a07ae38c77d30,24,35),(0x50dd5b325874f0b1c,24,36),(0x107c3237d5b47632,24,40),(0x336dd43bc8bb9441e,24,44),(0x3b26ab6d2422ffc1a,24,46),(0x16e2fe18f09373c1e,24,52),(0xd76c98022e95c132,24,53),(0x148ed7b493db19c82,24,56),(0x2c145d09d4ac76c50,27,36),(0x1c7d1552ef31d67f0,29,29),(0x28734665ee9d70bc,29,31),(0x1aeadb430038463be,29,48),(0x7b384dd34ec913834,29,49),(0x1fcacc59e772305c,31,40),(0x1d3af8e3e62a12936,31,55),(0x2652dca6ed01eeabc,33,36),(0x265f74fde27be320,33,40),(0x62978b9a06750dd86,34,47),(0x1cc2e4385f8f5970,36,42),(0x53f21125553e744ae,36,47),(0x77a9a48644b49ed32,36,54),(0x301f2da64b0361,38,52),(0x42f52ffffb4f9b13,39,45),(0xcecec011440dc3d,39,47),(0x17778deed4923ea4,40,47),(0x5bbecab41fc9ccb2,40,48),(0x9711d456a1151800d,43,43),(0x2f22a61217ef6c2cb,43,46),(0x4149e087569253355,43,50),(0x4858219f8b5b1d86,43,52),(0xbc2169a2e3e84293,43,53),(0x2ed2ce8e8ab432e9,45,46),(0x4edbcfdfa3c63983e,45,47),(0x1463260aec0719870,45,50),(0x697cfe716a9b835ed,45,51),(0xc91cc4db9a48dcb3b,45,55),(0x1d6bc354afea17e1d,46,56),(0x47759e24e68c1478d,47,52),(0xb716a7238984f5a4,48,56),(0xa1c56e4ae5672e3c,51,51),(0x15bd18bdcd45b70e6,51,54),(0x82aeae4bb50dfe79d,52,52),(0x724ca4008e022681,52,55),(0x17323647fbca2adc34,52,56),(0x3aed868b16b11a16a,53,54),(0x16debc37aa1fe4cbb5,54,56),(0x5fa97dfb7dc9c80db,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5203

namespace W113Vega13.C00.N5205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd43417b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbd202ab,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,0x47ea8df,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020132020904]⟩,⟨2,0x54455a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x445b49,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012d06013102]⟩,⟨2,0x681b4d1,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1390201360130012d06]⟩,⟨2,0x21b84f8,0x1001010121001,[.raw 2 0x1f7777d 21 0x1300205390a370535052f0221041d021802110f11]⟩,⟨2,0x14e7ca0,0x1001020111001,[.raw 2 0x1f7f57d 28 0x13002193901af371935022a022701260196241e1f281d281801fa15]⟩,⟨2,0x2ac7ad0,0x110101020110,[.raw 2 0x35ddfd7 21 0x5390a370535052f0221041d021802110f11013002]⟩,⟨2,0x39c0740,0x110121000110,[.raw 2 0x35ddfd7 28 0x193901af371935022a022701260196241e1f281d281801fa15013002]⟩,⟨2,0x21786be,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x406b206,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x71bcb1b,0x110101211001,[.raw 2 0x35ddd7d 12 0x132012f012c020008013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5205.length) := [(0x6ef8e,0,0),(0xddfed,0,1),(0xddc43,0,2),(0xddc70,0,3),(0xddce8,0,4),(0xdd995,0,5),(0xdde52,0,6),(0xddcc7,0,7),(0xddbf7,0,8),(0xddc3f,0,9),(0xde255,0,10),(0xdde10,0,11),(0xddc8a,0,12),(0x72fcc447,0,47),(0x8a1b1651,0,50),(0x6eb43,1,1),(0xdde40,1,2),(0xddfb3,1,3),(0xdddff,1,4),(0xddf12,1,5),(0xdd679,1,6),(0xde048,1,7),(0xde01a,1,8),(0xddd22,1,9),(0xddb76,1,10),(0xddf4b,1,11),(0xdd859,1,12),(0x6eec3,2,2),(0xddda5,2,3),(0xdde98,2,4),(0xdde0d,2,5),(0xdda33,2,6),(0xddce0,2,7),(0xdde19,2,8),(0xddf28,2,9),(0xdd886,2,10),(0xddce9,2,11),(0xddb34,2,12),(0x2233f23a,2,29),(0x167270d7,2,36),(0x63c24b3b,2,45),(0x6a18e01a,2,50),(0x1a72cfbc,2,52),(0x6b5dbf96,2,56),(0xa23acf3f,2,57),(0x6ed86,3,3),(0xddb7d,3,4),(0xdda48,3,5),(0xddfc6,3,6),(0xddbab,3,7),(0xdde59,3,8),(0xddd0a,3,9),(0xddf1b,3,10),(0xdde2e,3,11),(0xddc3b,3,12),(0x6ed0c,4,4),(0xddb6e,4,5),(0xddc2e,4,6),(0xddf34,4,7),(0xddebb,4,8),(0xddd8f,4,9),(0xde039,4,10),(0xddd54,4,11),(0xdd953,4,12),(0x6ef01,5,5),(0xde055,5,6),(0xdda0f,5,7),(0xddd30,5,8),(0xddbd1,5,9),(0xddba2,5,10),(0xdddef,5,11),(0xddd13,5,12),(0x6ef93,6,6),(0xddfa5,6,7),(0xddac9,6,8),(0xdddbb,6,9),(0xde021,6,10),(0xddaec,6,11),(0xde174,6,12),(0x6ec84,7,7),(0xdddec,7,8),(0xddb07,7,9),(0xddc50,7,10),(0xddff5,7,11),(0xddd68,7,12),(0x6edbc,8,8),(0xddf7c,8,9),(0xdd8ea,8,10),(0xdda5d,8,11),(0xde0b3,8,12),(0x6ed5f,9,9),(0xddace,9,10),(0xddecb,9,11),(0xdde7e,9,12),(0x40c5a0c4,9,36),(0x110ba113,9,45),(0x6f18c,10,10),(0xddd3d,10,11),(0xde297,10,12),(0x6ec16,11,11),(0xdde98,11,12),(0x6ec25,12,12),(0x238cf328,12,55),(0x4a2a9cc,14,29),(0x35121dea,14,36),(0x1a7ecea,14,46),(0x2194e17,14,48),(0x7da4b42,14,52),(0x198746a7,18,47),(0x5c95632,22,24),(0x13f85e16,22,45),(0x8a6b442,22,54),(0x18a6ed59,22,55),(0xd3d8d9d,22,57),(0x1235474,24,29),(0x136d8858,24,34),(0x669b093,24,45),(0x207d997c,24,46),(0x125c812a,24,48),(0x15ccfec4,24,53),(0xc0e620d,24,56),(0x32c0525,26,57),(0x448ed6b,29,31),(0x8bd60e,29,32),(0xa65b0e,29,33),(0x118976ce,29,43),(0xece3450,29,45),(0x2ef157b3,29,49),(0x3ca64ae,29,54),(0x100d98,31,48),(0x1edf172,33,40),(0x10b0aae5,33,46),(0xc01c576,33,50),(0x105185df,33,56),(0x5024e49,33,57),(0x48f11d47,34,47),(0x4b1fec72,36,47),(0x70ad9d40,36,55),(0x501a22e8,43,45),(0xc37ed2d,43,47),(0x15f59733,45,47),(0xa3f77ac,45,48),(0xecefd47,45,51),(0x5583ac8a,45,55),(0x1335f674,45,57),(0x1ae6f89b,47,50),(0x56754e1,47,52),(0x7cb605f,47,56),(0x343ff97,47,57),(0x659bffbf,48,57),(0xfdebc18,52,55),(0x705991,53,54),(0x3dbbd44,54,57),(0x8d39ec3,55,56),(0xd60a2be,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x670a8,![10,-40,-3,0,-19,7,1,26,15,7,27,-4,-33]),(0x10819b,![15,-40,-2,1,-8,-1,-5,8,14,-8,8,28,-4]),(72464,![5,12,3,1,-6,-25,-29,40,18,23,26,-18,-23]),(0x1cc28,![17,2,-10,0,-1,-4,11,0,-20,-12,40,-6,17]),(0x219bde,![14,2,-40,-3,14,-16,31,-16,10,36,0,8,-19]),(0x22f439,![6,-40,-18,-1,0,15,17,2,2,-16,15,12,-16]),(0x33905,![6,-4,7,13,38,-2,-37,-25,14,4,-27,36,-40]),(0x1191ba,![38,9,-15,9,2,-37,-11,23,-4,19,40,8,-14]),(0x5ffef,![7,-37,-26,11,-22,2,13,38,40,11,29,-24,-30]),(0x51299,![0,36,11,-11,-16,-8,-5,15,-4,1,15,-40,11]),(0xa1c39,![3,23,7,-7,0,-8,17,-10,-17,-11,-6,-13,40]),(60843,![3,-30,-23,9,-10,-7,40,3,13,19,22,-5,18]),(0x415ca,![3,35,3,-3,-21,-28,-18,35,-10,40,33,-18,-5]),(0x897c9,![23,-29,-15,38,27,31,-40,31,-28,19,-20,-33,34])]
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
theorem conclusion : AffineWireTree.Solves t5205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5205

namespace W113Vega13.C00.N5207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ae6a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,71460,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,35382,0x1210010001111,[.raw 2 0x1df7f55 10 0x134020136012c012b06]⟩,⟨2,0x31bcc,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013a012f012c022408]⟩,⟨2,2809,0x110101011021,[.raw 2 0x35ddd7d 12 0x13a012f012c022408013302]⟩,⟨2,99261,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012d06013102]⟩,⟨2,56121,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881370b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,15066,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013902]⟩,⟨2,2415,0x110121000110,[.raw 2 0x35ddfd7 28 0x881370b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,29250,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013602]⟩,⟨2,16963,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,81920,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x138020a3a05350f330a31052c0f2b28230a1d041906120a002817]⟩,⟨2,45804,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x1bd86,0x110101211001,[.raw 2 0x35ddd7d 12 0x132012f012c020008013302]⟩,⟨2,2216,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1370222020c060139020004]⟩,⟨2,0x19733,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,9127,0x101001012011,[.raw 2 0x377ddf5 6 0x13a02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5207.length) := [(10822,0,0),(19459,0,1),(18879,0,2),(17493,0,3),(19838,0,4),(18826,0,5),(19921,0,6),(19477,0,7),(19962,0,8),(18928,0,9),(19336,0,10),(19481,0,11),(20749,0,12),(71562,0,43),(0x452e7,0,46),(0x42822,0,50),(0x10b84b,0,54),(0x37c8f0,0,55),(9907,1,1),(18896,1,2),(19790,1,3),(20023,1,4),(18719,1,5),(19568,1,6),(19600,1,7),(19751,1,8),(19545,1,9),(19901,1,10),(19096,1,11),(19714,1,12),(9962,2,2),(19022,2,3),(19170,2,4),(20737,2,5),(19696,2,6),(18754,2,7),(19406,2,8),(19768,2,9),(18543,2,10),(19731,2,11),(18464,2,12),(0x2375bb,2,36),(10438,3,3),(19812,3,4),(19405,3,5),(19662,3,6),(19270,3,7),(19250,3,8),(20586,3,9),(19621,3,10),(18943,3,11),(18204,3,12),(0x4cac9,3,55),(9879,4,4),(18421,4,5),(19263,4,6),(19944,4,7),(19543,4,8),(19253,4,9),(20122,4,10),(19158,4,11),(20142,4,12),(10573,5,5),(19163,5,6),(19047,5,7),(18919,5,8),(19333,5,9),(18574,5,10),(20186,5,11),(18545,5,12),(9557,6,6),(19868,6,7),(19414,6,8),(18944,6,9),(19815,6,10),(19640,6,11),(20080,6,12),(9700,7,7),(19639,7,8),(19865,7,9),(19581,7,10),(19129,7,11),(19462,7,12),(9772,8,8),(19222,8,9),(19718,8,10),(19381,8,11),(19945,8,12),(9662,9,9),(19942,9,10),(19505,9,11),(19469,9,12),(9958,10,10),(18949,10,11),(19587,10,12),(9901,11,11),(19149,11,12),(10130,12,12),(0x39ba3b,12,58),(36808,14,29),(0xb143f,14,36),(8513,14,40),(0x72029,14,48),(44977,14,52),(0x23d34,18,43),(0x81f26,18,47),(0x1d80b,22,24),(0x1df8b,22,36),(0x385ca,22,43),(3874,22,51),(0x236d7,22,54),(0x1feb7,24,34),(0x5eacb,24,35),(18285,24,40),(39032,24,44),(0x52a89,24,46),(24728,24,48),(46899,24,50),(0x80e81,24,52),(0x74d2b,24,53),(62531,29,29),(0x6215c,29,31),(0x84d7a,29,48),(0x224c9,29,55),(82559,29,58),(5265,33,40),(69040,33,52),(0xeca34,34,47),(0x2740a,34,57),(53300,35,54),(0x107bd4,36,43),(0x142568,36,47),(0x13fa80,36,48),(0x651b3,36,57),(0x50d2a,36,58),(19959,40,57),(33601,40,58),(0x6f653,43,43),(84118,43,51),(0x489b4,43,53),(0xc5277,43,57),(0x6d412,43,58),(9002,44,47),(0x1831d3,45,55),(53003,46,47),(88814,47,51),(47925,47,52),(0x466f4,47,56),(0x8e176,48,48),(0xcff4e,48,52),(31854,50,57),(0xf2d32,51,51),(0x5840b,51,54),(0x7e5d2,51,58),(0x38b19,52,55),(0x33176,52,57),(0x380b5,54,54),(0x367a4,54,58),(0x91a0a,55,56),(0xced31,56,56),(0x5955d,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(774,![29,-18,20,-40,-17,28,1,-10,-1,-16,-23,18,5]),(61916,![2,-4,-1,-1,-1,0,-1,4,0,2,3,0,-4]),(224,![40,12,-22,-24,17,-34,7,9,13,-9,13,-9,33]),(1344,![12,5,39,35,-25,-8,-40,28,-12,-40,25,15,29])]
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
theorem conclusion : AffineWireTree.Solves t5207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5207

namespace W113Vega13.C00.N5208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30722,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,84070,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012d06013102]⟩,⟨2,0x3d391,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,29309,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1498,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013602]⟩,⟨2,35464,0x1210010001111,[.raw 2 0x1df7f55 10 0x134020136012c012b06]⟩,⟨2,34211,0x1001010121001,[.raw 2 0x1f7777d 23 0x130020a370535052f052b0221041d0218020e0a0c0f13]⟩,⟨2,66194,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,56731,0x110121000110,[.raw 2 0x35ddfd7 28 0x881370b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,80308,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013902]⟩,⟨2,69787,0x110101211001,[.raw 2 0x35ddd7d 12 0x132012f012c020008013302]⟩,⟨2,93225,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5208.length) := [(721,0,0),(2043,0,1),(1517,0,2),(1877,0,3),(1347,0,4),(1487,0,5),(2633,0,6),(2905,0,7),(1569,0,8),(2478,0,9),(2227,0,10),(713,0,11),(2176,0,12),(0x1a6b7a,0,50),(415,1,1),(2290,1,2),(1628,1,3),(2080,1,4),(3096,1,5),(1588,1,6),(80,1,7),(1596,1,8),(1081,1,9),(1288,1,10),(3292,1,11),(2643,1,12),(1321,2,2),(1242,2,3),(1934,2,4),(2189,2,5),(1042,2,6),(876,2,7),(2388,2,8),(1390,2,9),(1436,2,10),(2409,2,11),(1519,2,12),(0x81e82,2,50),(0x18118f,2,58),(1119,3,3),(1596,3,4),(1621,3,5),(2898,3,6),(2658,3,7),(1019,3,8),(2343,3,9),(2204,3,10),(985,3,11),(2749,3,12),(0x2f33f,3,47),(646,4,4),(1727,4,5),(2347,4,6),(2422,4,7),(1637,4,8),(2202,4,9),(2120,4,10),(958,4,11),(2325,4,12),(633,5,5),(1304,5,6),(2121,5,7),(2366,5,8),(2242,5,9),(1864,5,10),(1381,5,11),(1142,5,12),(972,6,6),(2430,6,7),(1653,6,8),(2240,6,9),(1936,6,10),(2014,6,11),(1229,6,12),(979,7,7),(1354,7,8),(1312,7,9),(2008,7,10),(2621,7,11),(2051,7,12),(985,8,8),(1092,8,9),(1824,8,10),(2044,8,11),(2259,8,12),(850,9,9),(1663,9,10),(2489,9,11),(2575,9,12),(900,10,10),(2232,10,11),(1493,10,12),(71,11,11),(2146,11,12),(201,12,12),(0x3708c,12,22),(0x2d8f2,12,55),(0x3019e,14,29),(0x144ead,14,36),(96073,14,50),(0x69062,14,52),(14519,18,43),(0x6a842,18,47),(28852,22,24),(37039,22,29),(84912,22,36),(0x20567,22,45),(15679,22,47),(84380,22,54),(0x52402,22,55),(57693,24,29),(0xaae4d,24,34),(995,24,40),(0x26318,24,44),(0xa6775,24,46),(0x2308f,24,48),(0xee2aa,24,52),(0x715a7,24,53),(0x5a2d6,26,52),(69170,27,29),(93002,29,29),(0x3884c,29,31),(82554,29,33),(36758,29,44),(0x109da3,29,48),(0xbc459,29,55),(0x82da7,29,57),(23543,31,45),(5082,33,40),(1219,33,45),(4525,33,46),(0x5464e,33,50),(0x83087,33,52),(0x18c66,33,54),(0xb1908,33,58),(0x1194b3,34,47),(0x10841c,36,43),(0x10740e,36,47),(0xeda9f,36,55),(0x3d5cd,36,57),(10575,40,47),(17373,40,57),(0x97ccc,43,45),(0xfb8a1,43,57),(61441,43,58),(0x745a5,45,48),(0x116b81,45,55),(0x7dc1c,45,57),(42080,45,58),(18229,46,47),(0x91f50,47,48),(0xa3f71,47,50),(0x4281c,47,56),(32127,47,57),(0x4ea28,48,54),(0x385aa,51,52),(0x897d1,52,55),(0x6124d,52,57),(0x28a9f,55,58),(0x795a1,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27880,![1,-3,-2,1,0,-1,1,4,1,0,2,-1,-2]),(239,![8,-34,-18,13,-3,-12,15,40,8,-2,18,-7,-20]),(176,![22,6,-11,25,27,-7,-23,-14,11,1,-17,30,-40]),(2419,![13,-40,-9,16,3,4,4,6,1,-9,3,27,-14]),(0x6f205,![1,-1,1,1,-1,1,-3,4,-2,0,0,-2,3]),(438,![40,27,5,1,28,-19,-34,-25,-13,-18,10,33,15]),(971,![14,-40,-1,17,0,5,-16,2,28,0,28,1,-14]),(379,![13,-29,-1,-3,11,31,4,-40,-18,-23,-12,29,33]),(754,![22,-11,-34,40,10,-11,28,17,-31,24,1,-4,13]),(76519,![2,-4,-1,-1,-1,1,-1,3,2,-2,2,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t5208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5208

namespace W113Vega13.C00.N5210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,5218,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380137013306012c02]⟩,⟨2,0x19952,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360134012b06012c02]⟩,⟨2,47666,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012d06013102]⟩,⟨2,34086,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013306013102]⟩,⟨2,14427,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360134012c06]⟩,⟨2,7820,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201370131012e020a08]⟩,⟨2,0x1d235,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013701320131020a08]⟩,⟨2,76497,0x1001010100120,[.raw 2 0x1f777df 14 0x133020138013701350134012c0a]⟩,⟨2,72647,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x2bde0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801330130022408012c02]⟩,⟨2,56645,0x110101011201,[.raw 2 0x35ddd7d 10 0x1380137013106013302]⟩,⟨2,30445,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013602]⟩,⟨2,15349,0x110101011021,[.raw 2 0x35ddd7d 14 0x138013701350134012c0a013302]⟩,⟨2,59677,0x112101011001,[.raw 2 0x35ddd7d 10 0x1380137012c06013302]⟩,⟨2,0x22627,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360134012c06012b02]⟩,⟨2,30975,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13602013402]⟩,⟨2,3894,0x100101211001,[.raw 2 0x37ddd7d 12 0x13701320131060133020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5210.length) := [(24046,0,0),(49065,0,1),(49839,0,2),(49853,0,3),(48645,0,4),(50188,0,5),(48701,0,6),(49167,0,7),(48424,0,8),(49031,0,9),(48777,0,10),(49608,0,11),(48725,0,12),(24612,1,1),(49244,1,2),(49194,1,3),(49068,1,4),(49173,1,5),(49102,1,6),(49136,1,7),(49089,1,8),(49130,1,9),(49148,1,10),(49133,1,11),(49098,1,12),(24372,2,2),(48695,2,3),(49418,2,4),(48468,2,5),(49422,2,6),(49136,2,7),(49586,2,8),(49238,2,9),(49374,2,10),(48837,2,11),(49382,2,12),(24349,3,3),(49484,3,4),(48505,3,5),(49442,3,6),(49147,3,7),(49579,3,8),(49243,3,9),(49314,3,10),(48853,3,11),(49427,3,12),(0xf32b1,3,29),(24461,4,4),(49680,4,5),(48938,4,6),(49168,4,7),(48819,4,8),(49087,4,9),(49016,4,10),(49401,4,11),(49000,4,12),(24062,5,5),(49579,5,6),(49118,5,7),(49875,5,8),(49259,5,9),(49471,5,10),(48678,5,11),(49558,5,12),(24492,6,6),(49164,6,7),(48845,6,8),(49074,6,9),(49006,6,10),(49371,6,11),(48966,6,12),(24561,7,7),(49172,7,8),(49150,7,9),(49120,7,10),(49151,7,11),(49136,7,12),(24338,8,8),(49090,8,9),(48923,8,10),(49474,8,11),(48935,8,12),(24553,9,9),(49132,9,10),(49207,9,11),(49081,9,12),(24495,10,10),(49229,10,11),(49040,10,12),(24478,11,11),(49305,11,12),(24501,12,12),(0x278d7e,12,48),(0x13a9d5,12,52),(0x1b01a7,12,53),(91934,13,52),(0x7f195,13,55),(0x48886,14,46),(82231,14,47),(0x25aa9,14,50),(82772,14,53),(94533,15,55),(0x35760,16,48),(98432,18,47),(0x14de98,22,36),(4381,22,40),(56647,22,43),(0x1876e,22,47),(70181,22,50),(0x1ed33,24,35),(0x3f0ee,24,36),(0x1ca19,24,45),(0x61bb6,24,46),(0x327e0,24,47),(0x468e3,24,53),(12891,24,55),(53515,27,36),(0x5b59e,29,36),(0x3d62a,29,46),(52625,29,48),(0x385a1,29,50),(13046,31,40),(0x2ca5a,32,47),(12800,33,50),(0x15beea,34,48),(0x12b574,35,54),(0x382c66,36,43),(0x275fb,36,47),(0x4060c,36,51),(0x1ed88c,36,53),(0x203965,36,56),(15979,40,48),(11249,40,49),(41714,40,56),(0x989f9,43,53),(0x1234e8,43,55),(0xa6a07,45,47),(51592,45,48),(0x26aa7,45,49),(0xeee4b,45,51),(0x44dbf,45,53),(41763,45,54),(0x32ac5,46,47),(0xd3046,46,48),(0xb9a66,46,51),(36656,46,54),(61683,46,55),(0x29dd9,46,56),(0x46185,47,50),(0x2b83b,47,51),(0x52a4c,47,52),(0x50c37,48,52),(0x22e634,48,55),(0x1794a2,50,56),(0x13bad9,51,52),(0x149f35,51,55),(0x58836,52,52),(0x1777cb,52,56),(0x8f36e,53,54),(0x1fa85,53,55),(0x992a4,54,55),(0x1e40f7,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70293,![3,-4,3,-3,-3,3,0,0,1,0,1,-1,-1]),(58195,![2,0,2,-2,1,0,1,-4,-3,-1,-2,3,4]),(1485,![40,2,-25,-25,19,-39,17,-1,26,4,12,-17,14])]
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
end W113Vega13.C00.N5210

namespace W113Vega13.C00.N5213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbb2ef1e950468820,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4d9ed8c75c465bb0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0xf94c2f403737ab72,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7860f32fc699ef96,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013a012f012c022408]⟩,⟨2,0x27cbb2ee4685a8cc,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,0x665a247829091ede,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1390201360130012d06]⟩,⟨2,0xd94f0f6faadddc66,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x6e9d02043da07ba,0x1001010211001,[.raw 2 0x1f77d7d 29 0x130020f390f3819350f33232d052b022a14231620081d021602105019]⟩,⟨2,0xbbea8cbf662006a6,0x1001010110021,[.raw 2 0x1f775fd 23 0x5390538053505330a30041d021a0219020f1413012d02]⟩,⟨2,0x785ad6bb8fab485e,0x110101011021,[.raw 2 0x35ddd7d 12 0x13a012f012c022408013302]⟩,⟨2,0x2705d058ea61e95c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x3ca3a546b00d27a4,0x110101211001,[.raw 2 0x35ddd7d 12 0x132012f012c020008013302]⟩,⟨2,0x7f45bfe449f623e,0x101001011021,[.raw 2 0x377dd7d 12 0x13a020133012f012c022408]⟩,⟨2,0x5780864d1e3dabb4,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310201360130012d06]⟩,⟨2,0x93d15170fd98cabe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x18543e5ac9e4b6e4,0x101011200011,[.raw 2 0x3775ff5 27 0x53a14380a320a310a2e0f2c0f2b1423061b021702122317012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5213.length) := [(0x9c40c05809bfac18,13,29),(0x1ff3aa8c3e48ecdc6,13,45),(0xf6ff8d591b26cd4,13,48),(0x1a62fb6d5afef408,13,52),(0x43eee5dcaa3f9131e,13,55),(0x16e92d2428f986f2e,13,58),(0x1a53e7c5dceea8dfe,14,57),(0x57e6237e509a6caa,15,47),(0x18456d3d75e922210,16,47),(0x169807700b7e461f4,17,54),(0x1093765a8aeada860,18,47),(0x95e482e7d2465fe8,18,57),(0x12ac0da1970bdb28,20,49),(0xcd1f324dce0b2724,20,53),(0x73a0aa9e1e2bc498,21,24),(0x28599b4c8cb0b184,21,53),(0x12a418f9e3bc3d594,22,24),(0x6be482a706096e1c,22,48),(0x383c03ee3a9196b4,22,53),(0x16ab14dc51ea1f7e,22,57),(0xccc505d1a3bceabc,24,31),(0x49471ad15c743d8e,24,40),(0xa4f567dcef33f81e,24,44),(0x4cc811a451110cb0c,24,45),(0xe96c526f85a1660a,24,55),(0x6e651f94845fdb126,24,56),(0xc15c7589a8c7e3d4,24,58),(0xdbc37f1b42565a8c,25,47),(0x15fca8be0979d865c,25,54),(0x13f50c34a19085162,25,56),(0x62b8c558929372f6,26,46),(0x7554e6e1f99a6dfc,26,47),(0xa3f31d8584651d5a,26,54),(0x1cedeb4f1b49abb9a,26,57),(0x5fa2cb7f727a88e4,29,29),(0x9986ff829e07b560,29,31),(0x231f09e9e6ecfd670,29,36),(0x4706de757c407fa,29,40),(0x3fd536b1217819f6e,29,48),(0x1c02d1dc90520410a,31,44),(0x15a0364f8bfdf8b32,31,45),(0x62de6760b7d1662a,32,43),(0xe7a37aa840d54c1c,32,47),(0x321423f350dda8026,32,56),(0x382d3e27beafce6,33,40),(0x86b9bc7e21aecb16,35,43),(0x2d7ddd4f650a78a36,35,47),(0x37125a64bb33bfdf0,35,51),(0x6cda0587723a6c4,38,45),(0x7bca9f584505434,38,53),(0x9c4f8f40bb67641,39,53),(0x2c6d4bcc68350afb,40,47),(0xf097581a0308e1e,40,48),(0x6775219236886ec9,40,49),(0x26623a8944d210,40,58),(0x64205ccc3c58639e7,43,43),(0x1b94be0debed95bf,43,47),(0x2e3bbd54fbd0fbcd2,43,54),(0x5f2c26b489efd04f0,44,44),(0x4d28b417ba274dd64,45,45),(0x2e8dcecc3238f34c3,46,57),(0x565b70140b438499d,47,50),(0x214eb9cc5c97db39b,48,48),(0x367dbd54404936f75,48,55),(0x318fc40e5a4cfc64,48,56),(0x1bc65374214db7652,49,56),(0x645c0651a798b240f,50,58),(0x305b5eaaee6bc6671,51,51),(0x3e4cdc8916be2f7bd,52,52),(0x9b132866d6d3b030,52,57),(0x30384c038b76665cb,52,58),(0x326d979dc12cc39d9,54,58),(0x13a95769627905b9b,55,58),(0x2df5ac856d27acda2,56,58),(0xbba161321dfe6e7,57,58),(0x8aeeacc0f2e10e90,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5213

namespace W113Vega13.C00.N5215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a3cb70cc6c6c4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4faa4837bfcb36,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b71839f928a68,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020138012f012c020608]⟩,⟨2,0x414ab8c0663d04,0x1001010100120,[.raw 2 0x1f777df 8 0x13302013b022404]⟩,⟨2,0x156a98be8d69be,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x2647386e5e0c12,0x110101011021,[.raw 2 0x35ddd7d 8 0x13b022404013302]⟩,⟨2,0x3514c92d502918,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020136020304]⟩,⟨2,0x6846d41303c58,0x1001010211001,[.raw 2 0x1f77d7d 29 0x130020f390f3819350f33232d052b022a14231620081d021602105019]⟩,⟨2,0x822cacbd5f2c8,0x2001010111001,[.raw 2 0x3f7757d 10 0x1300201390136012d06]⟩,⟨2,0x330ff30656dbca,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x2ad5b8583ee60e,0x1001010110021,[.raw 2 0x1f775fd 25 0x5390538053505300a22021d021a02190218020d1415012d02]⟩,⟨2,0xaf0509d95b366,0x2110010000111,[.raw 2 0x35f7fd5 8 0x139020136020304]⟩,⟨2,0x2da829dba70cc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13702013102]⟩,⟨2,0x17dd1db2385602,0x1020110100100,[.raw 2 0x1fd77df 6 0x13a02013b02]⟩,⟨2,0x19871c1d5cce92,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2da3cc7452d5a,0x110100211100,[.raw 2 0x35dfd5f 12 0x12f012c012b060138020604]⟩,⟨2,0x89a983d818aa8,0x1011011200011,[.raw 2 0x1d75ff5 12 0x138012f012c020608012b02]⟩,⟨2,0x6177cb424e7c2,0x121001011011,[.raw 2 0x377dd75 6 0x13b02013a02]⟩,⟨2,0x12358826435bc6,0x110101211001,[.raw 2 0x35ddd7d 14 0x13701320131012f012c0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5215.length) := [(0x576b76d916711a,2,50),(0x11e057e493b614,13,13),(0xe703cbef9094,13,14),(0x36ece761516ac8,13,33),(0xfa71f06a9c8bd8,13,45),(0x136683119d3074,13,52),(0x1791b6644bfd17e,13,55),(0x2a804de968ce3c,13,59),(0x33bfcacf13fd02,14,46),(0x3dcecd370d6612,14,48),(0x37445c1979b8fa,14,50),(0x105b0df2cd91e4,14,53),(0x10143b47882f74,14,54),(0x17467e5f9f2e88,14,56),(0x118c492e997dfb0,14,57),(0x404fca957c2f46,16,47),(0x384e2af663007c,17,43),(0x248576b28cb4d2,17,54),(0x33614681417c36,20,49),(0x7375529f4cdaf8,21,58),(0x5dd2ca477ba3a0,22,24),(0x9af77a6340f38,22,32),(0xb6a7f6ccbc9d6,22,48),(0x177281cba4d996,22,53),(0x3e97dbdf024ffe,22,58),(0x43c287e92a67a4,23,29),(0x18679254151468,24,28),(0xebd182dc5d0c8,24,29),(0xd166e2c7b50c8,24,31),(0x126b66274e3c0e,24,40),(0x10a4ee9f2b5be,24,42),(0x1a3a500bf3f48a,24,44),(0x1893c715d22a584,24,45),(0x1af82bb4d2b53c2,24,56),(0xa78c5b444ea1c8,24,57),(0x3efea109520340,24,58),(0x61ee902c4a6ca,25,51),(0x348b591d6db74a,25,54),(0x9c3fc2a68cb96,26,43),(0xbea275b8f3748,26,48),(0x1b31fdac4c1c,29,29),(0x8253742a094dc6,29,44),(0x1c894fc2027b2a,29,59),(0x11fa5b67fee6,32,43),(0x58b0a947c590f0,32,56),(0x68ebbfdf34030c,32,58),(0x467e458eac952a,33,57),(0x238da1d303829a,35,43),(0x2b7cf22bad41ba4,35,51),(0x20bcab929496a,38,53),(0x25c5b7c44f28a,39,49),(0xa51473cd0dbb8,40,49),(0x917e79193f38e,40,59),(0x1f0350b5bd8fab7,43,43),(0x1ff7264cd3adc2,43,47),(0x1185f513a0921e,43,51),(0x12736131325c379,43,54),(0x1fc9b050798e36,44,44),(0x126dde7fdd726f8,44,49),(0x33131475375b64c,45,45),(0x13ba7689a9192e,45,53),(0xacbc5e50e9f431,45,58),(0x2578ae86747b24a,47,50),(0x15a11e9a01e7fa2,47,55),(0x7799a6207863f6,47,56),(0x11dba944776ffcf,49,58),(0x1999a0029efe76,50,59),(0xf2c47d1c19fbdf,51,51),(0x876013b1118742,51,53),(0x72d2999fe1fa7c,51,54),(0x70056d197fe238,52,57),(0xe37398294fbd61,54,54),(0x30d9189cea2068,54,57)]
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
theorem conclusion : AffineWireTree.Solves t5215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5215

namespace W113Vega13.C00.N5216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6bf9e630069c,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3b053505340530022102200418020d0a030f13012c02]⟩,⟨2,0x393f56e91d60,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013701320131012f012c0a]⟩,⟨2,0x1a500d67eb08e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa78282ebee8a,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x548eba13cc44,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d02053b0538053505300a22021d041a040d1411]⟩,⟨2,0x84e62d125b16,0x1001010211001,[.raw 2 0x1f77d7d 29 0x130020f390f3819350f33232d052b022a14231620081d021602105019]⟩,⟨2,0x99d498791384,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1380202040132012f012c06]⟩,⟨2,0xeefd0d29d45e,0x1001010110021,[.raw 2 0x1f775fd 21 0x53b0538053505300a22021d041a040d1411012d02]⟩,⟨2,0x32410a6748d2,0x1211010000111,[.raw 2 0x1d77fd5 8 0x139020904013202]⟩,⟨2,0x97e1058463c,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013802]⟩,⟨2,0x101a1aeee9a4,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af11013b020304]⟩,⟨2,0x202ddaaad038,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020136020304]⟩,⟨2,0x10da0743b3666,0x111021000011,[.raw 2 0x357dff5 23 0x12c020a3b053505340530022102200418020d0a030f13]⟩,⟨2,0x688c837b2afa,0x110101211001,[.raw 2 0x35ddd7d 14 0x13701320131012f012c0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5216.length) := [(0x5d6cbc901646,2,40),(0x2a8dc52e90bcc,6,29),(0xa95592e5c47c6,9,53),(0xa95834354a40,12,14),(0x4e4c0ddd8ac,13,14),(0xc44109c9e28,13,17),(0xc79495e1d1c,13,26),(0x9d8e7e656be8,13,48),(0x5535a52afb04,13,52),(0x239ab6e45b64a,13,55),(0xb108f7aa6410,14,14),(0x1033904194d94,14,45),(0x23128b06cc88c,14,46),(0x186bd6616d284,14,52),(0xa60712e6a234,15,47),(0x2516bda5e604,17,29),(0x837f739d4b8c,20,45),(0x1fb99ca55c6c,22,22),(0x1c3ab46a8c1e4,22,24),(0xaf446d334dc8,22,44),(0x4403fc028b06,22,58),(0x7bc78611e38,24,40),(0x398db56bfa34c,24,45),(0x2e433ef6c2dc,24,50),(0x404b405c4fd62,24,55),(0x3ff2e578d4a04,24,56),(0x19a9ea83dbfc,24,58),(0x421a066898b00,24,59),(0xddc683e10262,25,48),(0xaaa29f8b53de,26,47),(0x2f4b5ec9017a,26,48),(0x11a9ed2c0cfec,26,51),(0xf2c93b46dc1c,26,52),(0xa7a1fbddbcb6,26,55),(0xb67cf410b2b0,27,45),(0x1488b8ea547e0,29,32),(0x1237357fe8c38,29,33),(0x63da2a9a2672,29,43),(0x41b62992afa6,29,48),(0x1f3609467176,29,50),(0x286322a18ff30,29,54),(0x599208873d56,29,55),(0x1db7a7cbd2652,31,45),(0x95b4c34646f8,32,32),(0x3fb8e68d490c2,32,48),(0x225f9526cbc72,32,50),(0xaa6b4a55f608,32,53),(0x2145ca035f04e,32,59),(0xab587c426afa,33,45),(0x1d991a3568c80,33,52),(0x206d808d0bfea,33,55),(0x36daafbf43bd6,33,56),(0x33c7cad0d8cc0,35,43),(0x16f0ca92353c2,35,47),(0x192707336a5ac,35,53),(0x7cd6eb8609b8,38,45),(0x3c970bdfd9e6,38,48),(0xb6bc518350d,40,49),(0x50232d08ee3e,41,48),(0x4f8dc18cac79e,43,51),(0x4802c78c00476,44,59),(0x39e230243af2d,45,45),(0x1b6798f70c7cf,45,49),(0x1de9304558765,45,57),(0x1fe636fca339d,46,47),(0x4e7fd9fabd80b,47,47),(0x6584fa8bbb53d,47,50),(0x2110bc880f53e,47,52),(0x1b1ba07f75723,47,53),(0x4df3716822fea,47,59),(0x355c07254ad4f,49,55),(0x5c7eab4fdf162,49,58),(0x7af0532b39f5,51,51),(0x901df66d2d4f8,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5216

namespace W113Vega13.C00.N5217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x117bc6111974bf14a048cd88,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x198929988dcd3da2b8294408,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x105df1cd62c279ab5dbbbc58,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013701320131012f012c0a]⟩,⟨2,0xace28a796da232213b53958,0x1001010110021,[.raw 2 0x1f775fd 25 0xf38053505310530052f052b021d021a0218040d1415012d02]⟩,⟨2,0xef4ca0c37fb17b38c158420,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x18151d9029d82cbd8dc8b28,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x162b3a8fc7166734fe84598,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0xf5a5ae568e390fa100abdb0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x91a8631f1bd927a29c9bba0,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020139020c04]⟩,⟨2,0x76f3a8d1dc6ddc2e45f6840,0x110101211001,[.raw 2 0x35ddd7d 14 0x13701320131012f012c0a013302]⟩,⟨2,0xfe4380ffc389eb31185678,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020f38053505310530052f052b021d021a0218040d1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5217.length) := [(0xfad2dc0c5b1c2e516881dd8,2,55),(0xa4d4d59616b0b48ee2c66b0,13,22),(0x48c00f3f1bc4f7ff0e52980,13,29),(0xe1d168f00c010284ace6e90,13,52),(0x35b1ad3587d1ab08a329ff20,13,55),(0x3fdda7f9623b648518371c8,13,56),(0x3125513033845cba4cea8fb0,14,36),(0x25df056cc076660b53b3e5f8,14,55),(0x78df38d238bebb688951a88,15,47),(0x8efee7e67633dced568cb28,16,47),(0x39941cab6a1981d96f40342,18,24),(0xf5e4135795c1f392ea9fef8,18,47),(0x15cdb0ae848a53cd1dedeae2,22,24),(0x37d4178fa9448a94bdabba8,22,50),(0x1682ed56737418c45fa99718,22,52),(0x14beeb68b61467b94d7947c0,22,53),(0x18a22772c46fbba07258fa0,23,29),(0x1901e889556c8854b01eace0,23,47),(0x13b34f83c5e996cb86901e6,24,28),(0xc0a15aca63af98feb9ef42,24,31),(0x1878f3d1c0a67181e18dcbaa,24,32),(0x8065d6bac9dfeac95a7e38,24,33),(0x1052cc2c4365999cd171399,24,40),(0xcbb8b6a9af9c57a624ec7d,24,42),(0x6d33d092314ceb610f8b0ef6,24,45),(0xb3981cfec9898c6eff24558,24,47),(0x37d1a726cfd1a1ac03e6680f,24,52),(0x3cd4a506866e2f978883ce7,24,53),(0xe00aa2a3ee0c86f86149d272,24,56),(0x4c5dbd680a727b543c0f98,26,47),(0x7a505bc8d18b81d89060180,26,55),(0xc8ce634b08910de7cf8b5c0,26,56),(0x66a5565a1ce2b38a2ac74b0,29,33),(0x20bd796dac99c962d9bd1490,29,36),(0x2900678a6e495d11c7ff2f40,29,48),(0x126cc35509835c25f8cd5430,29,49),(0x2913579adf7bf40859267480,29,50),(0x2ee7ac162a66a564dc27308,29,52),(0xd683c994542004b9c4b6c88,29,53),(0x1d686ea4f5116938b77f4ba0,32,36),(0x3c7a91136cd43b373767548,32,47),(0x1d715fa44a27ac061ebb8f8,32,55),(0x82ac947c78641e7f5681c70,32,56),(0x2b0a5d6dd38c5e521e93560,33,40),(0xc504080dc9c70a76e083078,33,45),(0x9b7a3cf4c8bef37aec24840,33,47),(0xb84115f3becb15e3f488268,33,55),(0x3f39444692139c2e5f8c4fd8,33,56),(0x56fca95b6f68c2dbf9876b8,36,49),(0x49f422ca42eb504caa71d40,40,48),(0x1ed89a7b93467539ca9e6b4,40,49),(0x2a4887127b8a872126a680c,40,57),(0xe0672afcb956c35d0fca51c,43,46),(0x6073ae229017663d0b95e688,43,47),(0x136ae5855554cf79c07b694c,43,48),(0x2e45f8fd537f2a97966c8ba4,43,50),(0x3d99f25e10e20d9f03415b98,43,53),(0x195d034ca19f864920106e58,43,55),(0x33ab6bbf240f6871b2053b0,43,56),(0x4287bf14baf3854e8042e26c,43,57),(0x6ce265be60cf54c800bea7d8,45,45),(0x8f868df41f70419dba9c6898,45,49),(0x393e1eb3eea9a92ec238fdac,47,47),(0x6bb105df19000be31e5ca65c,47,50),(0x2948c4aa1707326c17654208,47,53),(0x46d7eec2bf0e7543c0800590,48,54),(0xc99213dddf88d7eb14476d4,48,55),(0x44747c1cd1f33878cf149f50,49,52),(0x9cff7e4f1814f528ac65db8,50,57),(0x1ce4335928970a7cc25d5ae8,51,52),(0x6f8a04694f8e1cb44e139408,51,53),(0x1b65a6f79044b331fc9d8174,52,52),(0x98e3a23b2a145a2e9c9b6c8,53,57),(0x2f1b17a6643722b15a2ad2b8,54,57),(0x4bcd12213d9ac37aea835c0,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb8c50ad2d76212421e570a0,![0,0,2,0,-2,4,-1,-3,-2,-4,1,-1,1]),(0x1f255c792d476eee6ac520,![14,-40,20,-16,-4,-2,1,18,12,-2,8,7,-20]),(0x8da5be83872614c5b755c30,![1,-1,0,0,-2,1,-1,3,1,0,3,-2,-4]),(0xbe5a894def9d9ec84de10,![15,-14,-4,1,-16,9,-9,29,13,0,25,-25,-40]),(0x2de62e113097c1e9642f00,![2,34,-24,-34,-11,-38,23,23,-6,40,23,-11,17])]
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
theorem conclusion : AffineWireTree.Solves t5217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5217

namespace W113Vega13.C00.N5223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7087709,0x110101211001,[.raw 2 0x35ddd7d 23 0x5380f320a310530052f0a24021d041c04161413013302]⟩,⟨2,0x990c25,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020004013302]⟩,⟨2,0x563baf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x181404c,0x1001012110001,[.raw 2 0x1f775fd 21 0x1380135013401310230012e020602000311012d02]⟩,⟨2,0x7f8f54f,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701330130022408012c02]⟩,⟨2,0x6029b91,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701330130022408]⟩,⟨2,0xe967526,0x1001010100210,[.raw 2 0x1f777f7 8 0x133020137020004]⟩,⟨2,0x6fb4ddf,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x3041059,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0x538b99,0x1211011000011,[.raw 2 0x1d75ff5 13 0x1390138012e012c0209012b02]⟩,⟨2,0x1185a72,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1340201310130012d020c08]⟩,⟨2,0x10daac0,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131020c0401340130012d06]⟩,⟨2,0xd89bd1,0x1110012001111,[.raw 2 0x15f7f55 12 0x1310130012d020c08013402]⟩,⟨2,0xa8b240,0x1112010001111,[.raw 2 0x15f7f55 6 0x13902013402]⟩,⟨2,0xb0f4e3,0x1011011200011,[.raw 2 0x1d75ff5 34 0x1fa387d3401af3103a92e03290728642432201e1f461d3219028e1605a319012b02]⟩,⟨2,0x1d71399,0x1011010200110,[.raw 2 0x1d77fd7 12 0x133012f012c060132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5223.length) := [(0x36836,0,0),(0x6d065,0,1),(0x6d203,0,2),(0x6caf6,0,3),(0x6cdad,0,4),(0x6d140,0,5),(0x6cee0,0,6),(0x6d2fd,0,7),(0x6d5c0,0,8),(0x6c9c4,0,9),(0x6cfba,0,10),(0x6cc99,0,11),(0x6cd75,0,12),(0x29383961,0,16),(0x763ab80,0,36),(0x1d8422da,0,56),(0x369b2,1,1),(0x6d20e,1,2),(0x6cd69,1,3),(0x6d047,1,4),(0x6cc53,1,5),(0x6cd7c,1,6),(0x6d368,1,7),(0x6d3bf,1,8),(0x6cdb0,1,9),(0x6cf6d,1,10),(0x6cd62,1,11),(0x6d24c,1,12),(0x36c22,2,2),(0x6cbbd,2,3),(0x6cec7,2,4),(0x6d389,2,5),(0x6c7c2,2,6),(0x6cdcc,2,7),(0x6d0cb,2,8),(0x6c7c4,2,9),(0x6cdfd,2,10),(0x6d3a6,2,11),(0x6d3ae,2,12),(0x1bf78b14,2,36),(0x36958,3,3),(0x6d1d8,3,4),(0x6d015,3,5),(0x6d514,3,6),(0x6cd8d,3,7),(0x6cf54,3,8),(0x6d589,3,9),(0x6cfa4,3,10),(0x6cfa7,3,11),(0x6ceaf,3,12),(0x52dbc07c,3,43),(0x2bbcfd10,3,55),(0x368e6,4,4),(0x6ce9d,4,5),(0x6d0f2,4,6),(0x6cec7,4,7),(0x6cf47,4,8),(0x6d2da,4,9),(0x6ceb8,4,10),(0x6d0e9,4,11),(0x6d107,4,12),(0x36cc7,5,5),(0x6ccd2,5,6),(0x6c82f,5,7),(0x6cb5d,5,8),(0x6cc37,5,9),(0x6cf0e,5,10),(0x6d6d3,5,11),(0x6cf47,5,12),(0x36c04,6,6),(0x6d224,6,7),(0x6cdaf,6,8),(0x6d88d,6,9),(0x6d2bb,6,10),(0x6cd10,6,11),(0x6ccba,6,12),(0x36cc6,7,7),(0x6d47d,7,8),(0x6d014,7,9),(0x6d229,7,10),(0x6c93a,7,11),(0x6cd94,7,12),(0x3672d,8,8),(0x6cfae,8,9),(0x6d104,8,10),(0x6d098,8,11),(0x6d063,8,12),(0x36d14,9,9),(0x6d169,9,10),(0x6cbc7,9,11),(0x6cf60,9,12),(0x36946,10,10),(0x6cc9b,10,11),(0x6cf15,10,12),(0x36a1d,11,11),(0x6d0b0,11,12),(0x36ac9,12,12),(0x2ff6ae37,13,45),(0x14b7409f,13,48),(0x5a2969f,14,34),(0x727546b,15,45),(0x11bde477,15,48),(0x4684ea3,16,52),(0xed0f30,18,35),(0x93733d4,18,47),(0xbe80954,18,50),(0x24fea5f,18,55),(0x7145b45,18,56),(0x980de41,22,36),(0xb64734,22,43),(0xee996ba,22,50),(0x3ccc26d4,24,34),(0x259c3cf0,24,36),(0x162ae3b4,24,46),(0xaaed520,24,48),(0x34fc359,25,56),(0x17b9bd2c,29,36),(0x1346475e,29,46),(0x167b9fb5,29,48),(0x475dd1f,29,49),(0x67ed5cc,29,50),(0x468b9ca,29,55),(0x120e4b13,29,56),(0x14f48051,31,44),(0x9178ab8,33,56),(0x89d820d,34,46),(0x8b8722d6,34,55),(0x1d45136,35,40),(0x17dcea7a,35,45),(0x5ee505c6,35,56),(0x308fd48c,35,57),(0x3f9d05be,36,43),(0x6493ecd3,36,47),(0x35a0272a,36,52),(0xe4229b3,36,53),(0x11eb2f2da,36,55),(0xd7948,39,47),(0x7f2073,40,47),(0x3bb69f,40,49),(38294,40,52),(0x698777,43,46),(0x164cbe0e,43,48),(0x1b65da4d,45,49),(0x9607752,45,50),(0x65d28cf,45,53),(0x3de87446,45,55),(0x6c225df,46,57),(0x21504ec,47,48),(0x199d5bd2,48,48),(0x2de5a575,48,53),(0x6ad8aa2a,48,56),(0xc730c1,48,57),(0x7bc0720e,49,56),(0x16aa7be,49,57),(0x33971618,50,56),(0x10c9afa3,52,56),(0x15640a3d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3a2ef54,![1,-4,0,0,-3,4,1,1,0,-1,3,-1,-1]),(0x165c37,![14,7,18,38,-9,-9,-27,21,2,-23,24,-15,40]),(0x35ccc,![18,-23,-7,-8,-16,20,18,8,-6,-11,5,1,-40]),(0x3584c,![24,26,21,-40,-15,-15,-23,34,27,-35,0,-21,-2]),(0x2c55a,![1,6,-32,12,-1,-40,31,38,7,32,21,-36,-6]),(0x313ac,![40,11,3,14,-1,-15,-13,10,-32,6,8,24,2]),(0x25f45,![0,18,-5,4,22,-40,0,19,10,10,-26,8,-6]),(0x1ea867,![29,-6,-14,4,-7,7,6,13,-2,-10,0,9,-40]),(0x6ee84,![34,19,36,-4,-11,-11,-40,20,1,-39,10,7,21])]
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
theorem conclusion : AffineWireTree.Solves t5223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5223

namespace W113Vega13.C00.N5224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x30d336a8e7ff4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x493f511c75c14,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701330130022408012c02]⟩,⟨2,0x132992c09be70,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x134020c0401310130012d06]⟩,⟨2,0x1f159032af1e0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0x2e320ad8166b4,0x110101211001,[.raw 2 0x35ddd7d 30 0x323914382832233104281e23462228210e1c161606120610019b19013302]⟩,⟨2,0x1026a8a5775c8,0x1001010200110,[.raw 2 0x1f77fd7 30 0x13302323914382832233104281e23462228210e1c161606120610019b19]⟩,⟨2,0x2f42f99c01a9c,0x1001010201110,[.raw 2 0x1f77f57 25 0x1330130012d061e391e381e31192b01290a220c1c0a163c11]⟩,⟨2,0x141b546683a10,0x1001010100210,[.raw 2 0x1f777f7 8 0x133020137020004]⟩,⟨2,0x2d6ff2206dca0,0x110101210001,[.raw 2 0x35dddfd 25 0x1e391e381e31192b01290a220c1c0a163c1101330130012d06]⟩,⟨2,0x32f1ac4980990,0x110101020110,[.raw 2 0x35ddfd7 27 0x5390a370f330531052f052d052b0a240221041d040d1417013002]⟩,⟨2,0x25c81028e1da0,0x2110101010001,[.raw 2 0x35dddfd 10 0x1380201330130012d06]⟩,⟨2,0x15f213c3545e8,0x1001010121001,[.raw 2 0x1f7777d 27 0x1300205390a370f330531052f052d052b0a240221041d040d1417]⟩,⟨2,0xf44abcabdbac,0x110121000110,[.raw 2 0x35ddfd7 12 0x1370133012c022408013002]⟩,⟨2,0x1a59ea7c3da50,0x1011010201111,[.raw 2 0x1d77f55 33 0x12a01290128012701261421141a461601af110139013801330132012c012b020d]⟩,⟨2,0xc9b7e47642a4,0x100101210001,[.raw 2 0x37dddfd 27 0x139013801330132012c012b0400020f01330130012f012d012c0a]⟩,⟨2,0x417c7eac96cfc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701330130022408]⟩,⟨2,0x2bb6f28c68230,0x1011010201110,[.raw 2 0x1d77f57 27 0x1330130012f012d012c0a0139013801330132012c012b0400020f]⟩,⟨2,0xd3e2c6b05948,0x1111012000111,[.raw 2 0x1577fd5 26 0x22a0128012701261421141a3c0e0a0d01af1101390130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5224.length) := [(0x17a8608bd2b634,0,44),(0x84661789da418,3,13),(0x44aaab0941fd0,13,18),(0xc59dc22e3f4cc,13,45),(0x81ff521c32268,13,54),(0x1302dd82d1360,14,29),(0x383c19050af68,14,34),(0x455d67cf5698,14,54),(0x6c29234702f44,14,56),(0x23bf18c5e0108,15,29),(0x35b19317b7ef8,16,22),(0x386e7dcc896d8,16,24),(0x15e4d876c1b48,16,29),(0x1a000b80f1c70,16,51),(0x12481146f2c7ac,18,43),(0x46fdedef89af4,18,55),(0x131353838042a4,18,56),(0x1644801857a58d,18,57),(0x88fc5e2e9f314,20,45),(0x942776e1bde89,20,57),(0x410e47be5c8b4,21,45),(0x12184698ac350,22,29),(0x2d3accaf22858,22,31),(0x2807aff1c7940,22,36),(0x18ac6773f9f34,22,43),(0x502c1d5401e58,22,56),(0xcf8fc4b52228,24,29),(0xfefebe5ec830,24,34),(0x16b7a7a8911310,24,36),(0x4fb3c388d2704,24,48),(0xf44c5f54b90f1,24,57),(0x85bc2ceb5c9f4,25,56),(0xc3749525cf10,26,56),(0x1922cd343e0df4,27,44),(0x9a94c9bb17fed,27,57),(0x1c0cab4f60608,28,44),(0x16a53dde8bf2cc,28,56),(0x344c215cb8a0,29,39),(0xc91b81cd97df4,29,48),(0x205473a0f16b24,29,51),(0xa3fe5b59214c9,29,57),(0x31e3ae778a6b0,31,31),(0x115001dfd6c8a0,31,34),(0x890ce68d2ec84,31,43),(0x110fd18ed14400,31,44),(0x79a8450ef17c8,31,56),(0x36eab59799a48,33,56),(0x496490ae9785dc,34,55),(0x15e2b2cae03ec,35,56),(0x77601439da5ba4,36,47),(0x4f5946f10ad5f8,36,53),(0x66ad7ff99f1090,36,55),(0xc45d51823dd42,36,57),(0x10fdd490d5b7c,38,45),(0x94bebfbb6ac,39,45),(0x312982b6ce84,39,48),(0xab3ef7740628,40,43),(0x28e9501cf403c,40,48),(0x6956e79b82f6,41,45),(0x12f404d59cb70,42,43),(0x2956c1876f0ae,43,43),(0x87cd6adf10604,43,49),(0x79f6c262b2c88,43,57),(0x25f4d766f065d8,44,56),(0x2fe9abe464817a,44,57),(0x203d80ae37eec,45,57),(0x287134d2b9afa0,48,48),(0x6a105ec38e2672,48,51),(0x337ccc59dcc24e,49,56),(0x6388188dc952e8,51,51),(0x23e84f081be01e,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x448398874f410,![0,4,1,0,3,-3,-1,0,1,0,-3,1,1]),(0x3071a14fd1f28,![0,0,3,-1,-1,1,-2,0,0,-2,1,-1,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5224

namespace W113Vega13.C00.N5226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a8b2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20623,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,17675,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390137013306012c02]⟩,⟨2,34683,0x1101210000,[.raw 2 0x3f5ddff 14 0x134020138013601310222020c0a]⟩,⟨2,85734,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201390137012c06]⟩,⟨2,0x260af,0x1000120111100,[.raw 2 0x1fdf55f 17 0x1380137013501300424020c020d012c02]⟩,⟨2,15059,0x1001010100210,[.raw 2 0x1f777f7 10 0x1330201390137013106]⟩,⟨2,90875,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13402013801360131020c08]⟩,⟨2,0x1c3f6,0x110101011201,[.raw 2 0x35ddd7d 10 0x1390137013106013302]⟩,⟨2,52179,0x112101011001,[.raw 2 0x35ddd7d 10 0x1390137012c06013302]⟩,⟨2,0x1e3a7,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,44622,0x111021000011,[.raw 2 0x357dff5 17 0x12c0201380137013501300424020c020d]⟩,⟨2,68952,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5226.length) := [(30453,0,0),(60503,0,1),(58951,0,2),(59864,0,3),(60470,0,4),(59471,0,5),(59626,0,6),(60312,0,7),(60132,0,8),(60107,0,9),(59550,0,10),(59997,0,11),(59152,0,12),(29320,1,1),(60390,1,2),(59489,1,3),(59467,1,4),(60344,1,5),(60295,1,6),(59855,1,7),(60231,1,8),(60176,1,9),(60043,1,10),(59824,1,11),(59327,1,12),(29890,2,2),(60261,2,3),(60406,2,4),(60141,2,5),(59825,2,6),(59581,2,7),(59829,2,8),(59835,2,9),(59671,2,10),(60088,2,11),(60238,2,12),(29937,3,3),(59715,3,4),(60204,3,5),(60060,3,6),(59864,3,7),(59920,3,8),(59994,3,9),(60066,3,10),(59845,3,11),(60057,3,12),(29657,4,4),(59816,4,5),(60172,4,6),(60241,4,7),(59909,4,8),(59964,4,9),(60396,4,10),(59813,4,11),(60143,4,12),(29875,5,5),(59943,5,6),(60020,5,7),(59726,5,8),(59732,5,9),(60215,5,10),(60008,5,11),(60761,5,12),(29920,6,6),(59828,6,7),(59894,6,8),(59883,6,9),(59786,6,10),(59961,6,11),(59966,6,12),(29951,7,7),(60130,7,8),(60090,7,9),(59662,7,10),(59959,7,11),(59307,7,12),(29938,8,8),(59919,8,9),(59981,8,10),(59947,8,11),(60027,8,12),(29947,9,9),(59998,9,10),(59968,9,11),(59983,9,12),(29805,10,10),(59973,10,11),(59702,10,12),(29943,11,11),(59899,11,12),(29866,12,12),(0x60895,12,45),(0x2697d,13,45),(0x539e0,13,54),(0x62622,13,57),(0x64efb,16,48),(0x532a7,16,56),(0x37c19,19,36),(4122,22,40),(0x638fd,22,43),(55528,22,52),(0x6c035,24,36),(0x275e3,24,45),(0x5aa96,24,46),(0x54d32,24,50),(39616,24,56),(40401,29,31),(0x8bd06,29,36),(0x3c26b,29,46),(0x1fec5,29,48),(0x89091,29,50),(0x19abb,29,52),(0x7af6e,29,54),(0x5a0ac,29,56),(0x22deb,29,57),(0x6d536,31,36),(8962,33,46),(0x4f999,33,54),(0x3f9a0,33,57),(42,34,40),(0x7478e,34,47),(0xdab89,34,55),(0x1007ff,35,43),(0x23e110,35,52),(8220,36,42),(0x275cd5,36,43),(0xc90ec,36,45),(0x395c82,36,47),(0x52a68,36,50),(0x1b8d3f,36,52),(0x570c2,36,54),(72045,36,55),(0x45ed2,36,57),(25646,40,47),(27256,40,49),(2335,42,47),(0x59364,43,45),(12462,43,46),(0x37bca,43,47),(0xc6bf2,43,50),(16174,43,54),(85255,44,52),(0x89cad,44,54),(0x3bc11,44,55),(94085,45,45),(0x123142,45,47),(0x4bb93,45,51),(19469,45,52),(0x3431e,45,55),(0x74194,46,55),(37385,47,50),(0xb7a0f,47,57),(7516,48,50),(0xb4521,48,54),(0x1989e5,48,57),(0x3b1aa,49,52),(0xf2f27,50,54),(0x762d8,50,55),(0x3a3f3,52,52),(0x4c9ba,52,56),(0x9d69b,52,57),(0x1c596b,53,57),(0x3f4a1,54,56),(0x847c8,55,57),(0x62b24,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(903,![17,-40,22,-13,-23,11,12,1,5,5,11,-6,-7]),(55156,![2,1,2,-4,1,-1,-1,-3,0,0,-2,2,2]),(869,![40,5,-21,-8,4,-16,-4,16,6,6,-4,0,-22]),(1076,![13,19,13,1,-26,-30,6,25,-10,-10,27,1,40])]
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
theorem conclusion : AffineWireTree.Solves t5226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5226

namespace W113Vega13.C00.N5228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x27c272b0870116c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11e065114e5ae94,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b6a2bd2fb52948,0x110101011021,[.raw 2 0x35ddd7d 25 0xa3a0a39053605321430052f0f2d1e24061d04161415013302]⟩,⟨2,0xa377f9f1c246b0,0x110101211001,[.raw 2 0x35ddd7d 25 0x536053205310530052f052c1e2414230221081c1e15013302]⟩,⟨2,0xbce6669643739a,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1340201310130012d020c08]⟩,⟨2,0x1150ec2142f9d24,0x1102111000,[.raw 2 0x3f5f57f 12 0x13801360134060131020c04]⟩,⟨2,0x87c04cae26f806,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0xb5075b5469f11a,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1340200040139013801360222020c0a]⟩,⟨2,0x2b97b5c4c80080,0x1001010100120,[.raw 2 0x1f777df 25 0x133020a3a0a39053605321430052f0f2d1e24061d04161415]⟩,⟨2,0x2d099c4616fc0ee,0x1001010101120,[.raw 2 0x1f7775f 25 0x138020c040a3a0a3905360530052f28240a23081d02161913]⟩,⟨2,0x1f687f7d44c282,0x100101211001,[.raw 2 0x37ddd7d 12 0x1320200040133012f012c06]⟩,⟨2,0x2baba2c43fb0726,0x110101010021,[.raw 2 0x35dddfd 25 0xa3a0a3905360530052f28240a23081d021619130138020c04]⟩,⟨2,0x5305837ff6ba22,0x1110010201110,[.raw 2 0x15f7f57 16 0x139013801360222020c0a0134020004]⟩,⟨2,0x342d335936e9eb4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012d022408012c02]⟩,⟨2,0x2531599e18e01ce,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201350130012d022408]⟩,⟨2,0x15bbd18b69295fa,0x110121000110,[.raw 2 0x35ddfd7 28 0x881390b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x2e0d49d15577796,0x101001010021,[.raw 2 0x377ddfd 23 0x13a0205380a2f052e1424021f021602140210020d1413]⟩,⟨2,0x60c45b21222380,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881390b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x267eabb6cfd379c,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205350a240a22021d04160215020e0f0f]⟩,⟨2,0x476f844f3b11e,0x1110010201111,[.raw 2 0x15f7f55 25 0x53a05360a310530052b0a23041606100a0c0a001415013402]⟩,⟨2,0x216f90960d3b7aa,0x110012000111,[.raw 2 0x35f7fd5 12 0x1310201340130012d020c08]⟩,⟨2,0x2149fdf1837c71a,0x1001010121100,[.raw 2 0x1f7775f 27 0x1350130012d060a3a0a3905360530052f28240a23081d02161913]⟩,⟨2,0x15db63795bbe99c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a240a22021d04160215020e0f0f013202]⟩,⟨2,0x1577b96c4f88e,0x1010110121100,[.raw 2 0x1dd775f 29 0x2ac39029330048d2f0929012864245a1f0a1d6e180a1604a615013a02]⟩,⟨2,0x2a0f5621d4dd52,0x1010110101120,[.raw 2 0x1dd775f 23 0x5380a2f052e1424021f021602140210020d1413013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5228.length) := [(0xc97af2a43c11c5c,0,14),(0xd48dbac8ee06de,0,40),(0xb38c997843d062,13,54),(0x53105e8d2a04f4,14,14),(0x828a36296fe4e4,14,36),(0x1d7a107cbfe21c4,14,54),(0x6d0bf08c7f4c4bc,14,58),(0x5b3ad4523127248,15,36),(0x1c2a821f097edb0,16,22),(0x39330d6026b5d10,16,43),(0x802ea804c5dc958,16,45),(0xdb2c40fcc84c2da,16,54),(0x9f22320c2e63e6a,16,58),(0xbc0f71a3e7b01f8,18,35),(0x4a64929bda4d9ce,18,46),(0xd9975f569412e56,18,47),(0x49b4ccc3fd36b3c,18,50),(0x9b820523c2fa8d0,18,52),(0xa17e73356a718e4,18,57),(0xe4d2110f076c3c,20,46),(0x137e7be6e24a9b8,22,22),(0xb9908d96a86b050,22,34),(0x10d10f63b9159718,24,35),(0x1b1c91355333b3f4,24,36),(0xcec1a476888de8,24,46),(0x6978c0a486c0cf6,24,48),(0x66ae0c89ef29438,24,50),(0x7231c4967ed2410,24,54),(0x2b1c6981d447df4,24,58),(0x4dd17b77bf301e8,26,34),(0x14a3c176183c3fe,26,43),(0x2ed398ebe0f26b8,26,54),(0x136b18dd4c610c4,27,36),(0x592f3616ad681aa,27,57),(0xbc1f7cb1a0c20c4,28,36),(0x1533cd7145300350,29,36),(0xe7aa9e29864f7f0,29,48),(0x118730de7b46e06a,29,52),(0x5776f2e9bf966ee,29,54),(0x10e8e379b91b8e,29,57),(0x268244a39093244,31,34),(0x4da1b1d2625bd8a,31,54),(0x665a6dfbb980ab4,33,34),(0x1f7482c9ce3a3014,33,36),(0x13ddc8e22f1695c,36,38),(0xa781f6c1a27be0,36,42),(0x4050fa1eff5f0c4,36,47),(0x2851b0692aeb8f80,36,53),(0x345c6e45d75d72,39,56),(0xe67e3b43b7b45a,40,45),(0x42c75e9b69219bd,43,43),(0x29f12f8d33af7fc,43,48),(0x10f6043d0c1b4aff,43,50),(0x139e75c9531ebb,43,58),(0xbda8a8c09bb3068,44,49),(0x4af4aeb3892de3f,44,52),(0xbac9073381782b8,44,55),(0x27847d056336d35,45,51),(0x386544aa7ea56a3,45,57),(0x20a1814bf1b0fdc1,48,48),(0x34f675624df9b32,48,54),(0xc09af8fa2398f54,51,51),(0x1613ad0b8cccbf87,54,54),(0x3f5eef7f40a7e30e,54,58),(0x2372281cfb18a76,56,56),(0x2a67a18447b08110,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5228

namespace W113Vega13.C00.N5230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4fc10f0070c202,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x135c7f7ccb88b6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x78978ec735a864,0x1001010100120,[.raw 2 0x1f777df 25 0x133020a3b0a39053605320530052f1e24061d04160a031415]⟩,⟨2,0x11846ed9dcfb0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701330130022408012c02]⟩,⟨2,0x8ceb2ceb5d70,0x110101011021,[.raw 2 0x35ddd7d 25 0xa3b0a39053605320530052f1e24061d04160a031415013302]⟩,⟨2,0x5db6969dcd90e,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020004013302]⟩,⟨2,0x32a8caa12a9d68,0x110101211001,[.raw 2 0x35ddd7d 21 0x5360530052c1e24142302210220061c1911013302]⟩,⟨2,0x29670c27ebd1e2,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340203040131020c04]⟩,⟨2,0x10231f1d31d7ec,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306013102]⟩,⟨2,0xe6fb5cad29042,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a3a0f3605340f2e0f2c0a240a230a22041d0419061606152819]⟩,⟨2,0x8a7be312ae8b0,0x1001010100210,[.raw 2 0x1f777f7 8 0x133020137020004]⟩,⟨2,0x1dca470371ffb8,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881390b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x97289a3aff3b8,0x1001010121001,[.raw 2 0x1f7777d 25 0x13002053b0f390a3705350a330a2f14240221061d02131915]⟩,⟨2,0x3b3e18cd4fb556,0x1010120101100,[.raw 2 0x1ddf75f 12 0x13a02013b0135012c022408]⟩,⟨2,0xe4e6721d2b104,0x110101020110,[.raw 2 0x35ddfd7 25 0x53b0f390a3705350a330a2f14240221061d02131915013002]⟩,⟨2,0x44c63944458a,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205350a240a22021d04160215020e0f0f]⟩,⟨2,0x1cbfea568c572e,0x110121000110,[.raw 2 0x35ddfd7 28 0x881390b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x419a9a177fd4f8,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701330130022408]⟩,⟨2,0xb50fc6f9245e6,0x1110010201110,[.raw 2 0x15f7f57 14 0x1390222020c0203080134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5230.length) := [(0x5a51d2f54dc514,0,31),(0x109ed35b89cda2a,12,59),(0x85833268747af4,13,59),(0x10c159fd2c2120,14,14),(0x23b9be23ec4bd74,14,36),(0x8c827e20c39ab2,14,44),(0x8f40760137e118,14,54),(0x5c80d1a3ceb646,14,59),(0x15b3181814d9d2,15,45),(0xdb0f210ee1724,16,22),(0x4e47fbd0a7f3a2,16,43),(0x6ee553d46f6bbc,16,45),(0x5cebc88381f0d0,16,54),(0xe18352730cf258,16,59),(0xf78340b52d9da,18,43),(0xdf71d96156f784,18,47),(0x132bb0bd0ecb0c4,18,52),(0xd7f5377471bc3a,18,57),(0x3dc658ea0a0c66,18,59),(0xb611e8c8bcbdc,20,57),(0x5c850ec8a018d8,22,24),(0xa91575e89a0da4,22,36),(0x8fd24607be51ea,22,43),(0x223c284bb02602,22,51),(0xf5a50077fead4,22,57),(0x29aa58385ada0d4,24,34),(0x6d844e48cea058,24,35),(0x276579421db2510,24,36),(0xdd94c46fc8c926,24,46),(0x3eaddebb4ea012,24,48),(0x41975d713f7da0,24,50),(0xeea1b8c2a28fe4,24,54),(0x42c57773bedfbe,26,54),(0x7aa0caf2405a00,27,36),(0x473fc2db05bade,27,57),(0x56483daa921bfc,29,31),(0x178929c5f1d3d2,29,46),(0x76d32a24818484,29,48),(0xd1791c3aaa6422,29,52),(0xb1b4f8a635491c,29,54),(0x981cd0990da8f8,29,57),(0x903f325423500e,29,58),(0x109092616b01e0,31,43),(0x687b2009d46e,31,54),(0x5f969a0ca5e294,31,58),(0x11375d63807e41c,32,36),(0xf67caa0bbf184,33,36),(0x2a3fe292f45fae,35,51),(0x4c96cc5c390d8,36,42),(0x16a14416cf61efe,36,43),(0x2f85706a6714cac,36,47),(0x70de5eb45315d,38,56),(0x832fe6d4d241,39,45),(0x10777d3a1b78,40,56),(0x5e60e69e2f43a3,43,43),(0xb14a399213cfff,43,50),(0x10d97edcde0437,44,52),(0x1193d659d4112de,44,55),(0x3306409b63b126,46,51),(0xc9cd26dbdc43a5,47,51),(0x6b19155018f09e,47,56),(0x16478e1db8d9979,48,48),(0x162a9ce9695264,48,59),(0x1f8b3a8b23b26c2,51,51),(0x1a8ee0e259d4f06,52,56),(0x11957caf9a0b5ff,52,58),(0x11b65e6608c5faf,54,54),(0x5dce39dbb107ab,54,59),(0x1b78c93e3dc1a1f,57,58),(0x1cbec32b52950e9,58,58),(0x31f74aa698c2ee,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fd3d7b219503c,![3,-3,2,-4,-3,4,1,-2,0,0,-1,3,1])]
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
theorem conclusion : AffineWireTree.Solves t5230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5230

namespace W113Vega13.C00.N5231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa3cb07d0b1da6e03988,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701330130022408012c02]⟩,⟨2,0x839f0da8814fa4d61fc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x493a27fb5b75a034848,0x110101211001,[.raw 2 0x35ddd7d 21 0x5360530052c1e24142302210220061c1911013302]⟩,⟨2,0xbe1c1e675735c4d33f8,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1330205360530052c1e24142302210220061c1911]⟩,⟨2,0x7b32b62976f393e7918,0x1001010100210,[.raw 2 0x1f777f7 8 0x133020137020004]⟩,⟨2,0x264bf0e9b2937a0a060,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020004013302]⟩,⟨2,0x2751b3f38de4659710,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020131020c020306]⟩,⟨2,0x14f48b3147783c868d0,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340203040131020c04]⟩,⟨2,0x3bca08dc802211bd854,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306013102]⟩,⟨2,0x399bf75fe00386d3b2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x35641cdf3e5d3fe0b64,0x110101020110,[.raw 2 0x35ddfd7 27 0xa39053705340a33052f052b0a240421041d020d0a0c1417013002]⟩,⟨2,0xfa90ec366515f2eb9a,0x110121000110,[.raw 2 0x35ddfd7 28 0x881390b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0xa96a62d71f5c664f00,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013502]⟩,⟨2,0x4f73437e5fe4a7333c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x34029cb44453d4d910c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53b0a22021d021a02160215020e0f0f013202]⟩,⟨2,0x3e7ef74a8c9a1085c9c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701330130022408]⟩,⟨2,0x26a0efb06b15d48071c,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13402000401390222020c020308]⟩,⟨2,0x578566773422e06c,0x1110012001111,[.raw 2 0x15f7f55 10 0x131020c020306013402]⟩,⟨2,0x6893e42f6f361ae2cc,0x1011011200011,[.raw 2 0x1d75ff5 21 0x53b053605310a2e021d021c021904160f11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5231.length) := [(0x957ded80da5326df6f08,3,59),(0x3309491366790a450998,9,50),(0x4871ee0685dcf56e8a0,14,34),(0x2e20fa11034ec10efea8,14,36),(0x1c947b50f29a4aae2a0,16,48),(0x8231509bc5518eeffc,16,56),(0x202424e47b73791a76a0,18,35),(0x9de03bc571baad49a94,18,47),(0xf66ac1750595f413ac4,18,52),(0x1b0809462ae77b18e8f4,18,57),(0x240c77bfedfd1f19ad8,21,54),(0x7027ced5e30dc071938,22,36),(0x3d53aaad94ccb846138,22,43),(0x1261376df67be5e5e500,22,51),(0x14b1a8a079720dbf6bcc,23,54),(0x2e9cce8ec8699341864,24,29),(0x575e9a269818da3f5b40,24,34),(0x4be25e7213303eaf35f4,24,36),(0x23c109c2b346a19d4ddc,24,46),(0x6616daec8c95dacf7ba,24,47),(0x19f48601aae172a6a6dc,24,48),(0x239e98645c6925debd96,24,50),(0x201b2e182eb2a90a003a,24,56),(0x40b32ccc2cf6d96adf8,25,54),(0x1654d98f188395f3cb4,25,59),(0x1536d25ab16851b14714,26,54),(0x295573dee72475611870,28,54),(0x2fad447a70de6667100,29,31),(0x1ad0041ee7826b9492,29,45),(0x884fe22053800289638,29,46),(0xd97f76d8fb1799d3234,29,50),(0x1e8bfd0857767ed180e8,29,56),(0x424410aac8de18f7b60,29,57),(0x5c1f0cc1088107e2ade,29,58),(0x8c1bdd252f36f6de89e,29,59),(0xde8dae370017fc3c08,31,44),(0xa0e643d35954f7716f8,32,54),(0x45a9321810fc9c92dde8,33,36),(0x1cadc1828f7551c6408,33,43),(0x239d9421d389113dcf4,33,54),(0x1413e94e77e6c1bb89cc,33,59),(0x242cedce3ff6304937c,34,43),(0x43c261af10332796dae4,36,43),(0x1a0449c27dd21f871efc,36,47),(0x51d0f687160bbe95d064,36,53),(0x89f18776f3b38e860754,36,55),(0x24d06480eb5a09f709d,43,48),(0xdd2d5f558cf3effad86,43,50),(0x41a68bc29768c239bf18,43,54),(0x128f0a50b83bef5c2eea,43,56),(0x13efe21bb459850fd04,43,57),(0x41f5589de0ac8009fca,44,44),(0x2093236d4bdb8024a248,44,55),(0x11f03d6cf8f62ef290d,45,48),(0x3b2857ea479f9dbd68a,45,53),(0x2441ac0d6a095c92a97a,45,56),(0x3365c80c798c6be1e6a3,45,57),(0x112ffe0de426526d6de4,47,58),(0x186f2eba85b129cfef9c,47,59),(0xc89da36952bd4fb402d,48,54),(0x9a33fdd72f8308c41a4,48,59),(0x17f5c08d02e1bccabc04,56,56),(0x3aa03766cc5c3f6c210,56,57),(0x124a8491a2d9db40f176,56,59),(0x1aef0fce8425a7dfc7b,57,58),(0x41d19996f9598d06ea59,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6ac9bf6ad072839540,![1,1,2,-1,1,2,-2,-4,-1,0,-1,2,3]),(0xb2eec54b5291663a280,![3,3,-2,0,0,-4,2,2,-3,2,1,1,-2]),(0x52c2c04b5afd25dc638,![0,1,-2,-4,2,-1,1,-1,3,1,-2,-3,-1]),(0xbdf8cc0b163cb66440,![0,1,0,3,3,1,-1,-3,-2,1,-4,3,-3]),(0x594037dc52b0b2c40,![16,21,-6,27,-3,-24,17,10,-40,22,-5,36,-26]),(0x1042a39b00c320a78418,![2,-3,-1,-2,-2,2,1,1,1,-1,1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t5231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5231

namespace W113Vega13.C00.N5232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1cf19,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360133012b06012c02]⟩,⟨2,0x281ca,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360133012c06]⟩,⟨2,53595,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b02373723360f344631372f6e2e03280820081f1e1d08192416101501b91b]⟩,⟨2,53950,0x1001010200110,[.raw 2 0x1f77fd7 23 0x133020a3705360f320f3105300f2f021f021d061c1913]⟩,⟨2,0x1d195,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012d022408012c02]⟩,⟨2,41136,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,75487,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020004012d02]⟩,⟨2,8404,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,50731,0x1001012110001,[.raw 2 0x1f775fd 19 0x137013601350134013101300206020f012d02]⟩,⟨2,18567,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013701360135012c012b0a]⟩,⟨2,8048,0x110102001110,[.raw 2 0x35dff57 19 0x12d020137013601350134013101300206020f]⟩,⟨2,58588,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013502]⟩,⟨2,893,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,83833,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201350130012d022408]⟩,⟨2,8237,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360133012c06012b02]⟩,⟨2,25717,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1330200040132012f012c06]⟩,⟨2,14610,0x1110010201111,[.raw 2 0x15f7f55 25 0xa3714360f31052c0f2b1423041a06160810020e2315013402]⟩,⟨2,96163,0x110101211001,[.raw 2 0x35ddd7d 23 0xa3705360f320f3105300f2f021f021d061c1913013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5232.length) := [(24436,0,0),(48867,0,1),(48941,0,2),(48902,0,3),(48930,0,4),(48928,0,5),(48801,0,6),(48910,0,7),(48859,0,8),(48939,0,9),(48812,0,10),(48815,0,11),(48935,0,12),(24492,1,1),(49000,1,2),(49003,1,3),(48837,1,4),(48825,1,5),(48912,1,6),(48885,1,7),(48986,1,8),(48798,1,9),(48919,1,10),(48924,1,11),(48808,1,12),(0x2ebd0,1,47),(0xd58ad,1,52),(24492,2,2),(48915,2,3),(48851,2,4),(48799,2,5),(48996,2,6),(48897,2,7),(48904,2,8),(48803,2,9),(48934,2,10),(48929,2,11),(48818,2,12),(24422,3,3),(48906,3,4),(48888,3,5),(48921,3,6),(48900,3,7),(48843,3,8),(48894,3,9),(48857,3,10),(48854,3,11),(48919,3,12),(3744,3,39),(0x2dab41,3,47),(0xcf0fa,3,51),(0x2b488c,3,55),(24482,4,4),(48940,4,5),(48881,4,6),(48858,4,7),(48906,4,8),(48937,4,9),(48867,4,10),(48870,4,11),(48931,4,12),(0xbbac2,4,43),(24453,5,5),(48937,5,6),(48906,5,7),(48930,5,8),(48959,5,9),(48911,5,10),(48922,5,11),(48911,5,12),(24417,6,6),(48913,6,7),(48860,6,8),(48896,6,9),(48849,6,10),(48856,6,11),(48932,6,12),(24439,7,7),(48885,7,8),(48910,7,9),(48885,7,10),(48900,7,11),(48899,7,12),(24431,8,8),(48898,8,9),(48866,8,10),(48858,8,11),(48910,8,12),(24469,9,9),(48906,9,10),(48910,9,11),(48931,9,12),(0xff268,9,36),(24428,10,10),(48845,10,11),(48930,10,12),(24423,11,11),(48925,11,12),(24446,12,12),(0xb3df8,12,54),(61602,13,24),(12562,13,48),(32800,14,54),(19285,15,24),(59205,15,43),(54908,16,43),(17113,17,45),(31853,19,43),(12919,21,52),(22873,22,36),(0x52308,22,53),(59071,24,24),(0x32cd6,24,43),(0x5a12e,24,45),(0x539a5,24,47),(0x41331,24,48),(0x2a1eb,24,50),(0x2b0ee,24,53),(0x18c6c,25,43),(13979,25,52),(84503,25,55),(92778,26,43),(0x54d9a,26,55),(0x74fb2,27,45),(0x4f6a8,29,36),(0xd4dca,29,48),(0x1fad9,29,52),(0x60c34,29,54),(0x1dfca,30,47),(16234,31,40),(0x515fe,32,43),(0x346c1,32,52),(7825,33,40),(0x91c5b,33,54),(0xd23b7,33,55),(0x68393,34,36),(0x36680,35,43),(0x165e16,35,47),(0x28dd17,35,54),(22336,36,40),(0x28ff9e,36,47),(0x3df81,36,52),(0x26194f,36,55),(31835,39,48),(72055,40,48),(30158,41,52),(18232,42,45),(0x454ab,43,43),(40145,43,47),(0x372f9,43,53),(0x2f697,46,47),(0x3e2a4,47,47),(0x36d91,47,51),(0x47340,47,52),(0x5da8f,47,53),(0x688ed,48,55),(0x5324a,51,52),(0x5c62d,52,52),(0xbe984,52,53),(0x231ccc,53,54),(0x44b840,53,55),(0xc2d0f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91517,![3,-4,2,-1,-3,0,1,2,2,0,1,-1,-2]),(1938,![1,2,1,-1,0,-3,-1,0,4,1,-2,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t5232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5232

namespace W113Vega13.C00.N5236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa275ca7618c1ccf4,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0x10ad13bb4cac81bbc,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5380537053505320a310530052f1e24022108180a0c1e17012c02]⟩,⟨2,0x19c5898644f53ca2,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340130012d060131020c04]⟩,⟨2,0xa6c693ad817fb318,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd4e742d29447b56e,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,0xf326ffc771f0163e,0x1001010121000,[.raw 2 0x1f7777f 32 0x138024135053405334b31282f052b012a502436211e1d0e13040e0a0001b41b]⟩,⟨2,0x337164982d9dd73c,0x1011010200110,[.raw 2 0x1d77fd7 12 0x133012f012c060132020004]⟩,⟨2,0x4c3486995b2fe73e,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a240a22021d04160215020e0f0f013202]⟩,⟨2,0x10d83548510997a6,0x1110010201111,[.raw 2 0x15f7f55 27 0x143919371931052d01281e233c2208210410320c1e003c17013402]⟩,⟨2,0x9e7118295f61705e,0x1110012001111,[.raw 2 0x15f7f55 12 0x1310130012d020c08013402]⟩,⟨2,0x59522c60227035a4,0x1110010201110,[.raw 2 0x15f7f57 14 0x137012f012c020b080134020004]⟩,⟨2,0xed033a1421cdaa2,0x1110210001111,[.raw 2 0x15f7f55 8 0x139022404013402]⟩,⟨2,0x3f05608af359a0d2,0x110101211000,[.raw 2 0x35ddd7f 12 0x132012f012c060133020004]⟩,⟨2,0x82230fe5c740dd56,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013802]⟩,⟨2,0x10c0b71b249c2f1e,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0x10ec5a9dc0f3e628,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x74fb90e341cb7916,0x111021000011,[.raw 2 0x357dff5 27 0x12c0205380537053505320a310530052f1e24022108180a0c1e17]⟩,⟨2,0xda86eb33ca7352d4,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5236.length) := [(0x1d17268595bec2428,0,29),(0x72749ae721eb2ece0,0,34),(0x3e47764ac80ce7138,12,14),(0x1a6498ca9a263bea0,12,17),(0x4a4eccd1f96392a74,12,18),(0x4f1e50109eae285f8,12,26),(0x5ff26eed7f1efea00,12,29),(0xe0be22df826c36b88,12,33),(0xc519aa94ee003720a,12,55),(0x3509ba13e351e9b6,13,45),(0x5f80af858a4f4c10,13,57),(0x53c085eafa7fa298,14,29),(0x44d07f7f3e71fdc,14,36),(0x14dc7158dfa15b20c,14,55),(0x2adac172b901e6d04,18,35),(0xbd0445db791c443e,18,43),(0x12e6109a8778d770,18,47),(0xc0e488d7395f57b4,18,52),(0xaeca0004193db896,18,53),(0xa705836ef154c3e8,18,56),(0x30e2855a84d3fc594,20,47),(0x1e07a3446ca70d6d0,22,36),(0x4358ded0e88196086,22,49),(0x8f8d5248cdb3cb32,22,52),(0x7c8574a65d699ab8,22,53),(0xc5cd6d95efe879e4,24,29),(0x6226b83da1de147f4,24,36),(0x3d2d4a206a70b2994,24,55),(0x2585bb89d1660c602,24,56),(0xc2fd118e92caddb4,28,43),(0x4d545e0fd8746a5c,29,29),(0x1a93eb52f2dcda36c,29,33),(0x5de2d164d99560be,29,43),(0x39bc617e5e0c5902,29,47),(0x3c81c067390f7f390,29,51),(0x1daaec08190058824,29,53),(0x2d81ce32af656482,31,40),(0xa14bdd24b1da7ef6,31,47),(0x273e6ac2ef145f0,31,56),(0x26fed78e1c6431108,32,36),(0x108bbdff9648f6a30,32,43),(0x286ab8d3544956088,33,34),(0x5bd36423a256b71d8,33,36),(0xd9c693927b89d40a,33,43),(0x758ec1f03604528a,33,56),(0x2e884647ea475390,34,53),(0x1668e470467acf578,36,47),(0x76f67d14f2d15a5be,36,49),(0x50574c5bc440c7ba6,36,52),(0x55a48cfbbaebe137e,36,53),(0x1657cc939b16d8e94,36,54),(0x59ef5e6ca6a94af1,40,47),(0x1006ab4c18fe5b84,40,48),(0x70717866b75214d,40,49),(0x34485a16193c050e,40,56),(0xed0294a01142e1a,42,52),(0x1bfe13a19a2a6e8,42,54),(0x1b3e5b91b4d9265aa,43,43),(0x2652bcbc4116c7a8a,43,45),(0x4c4fc18773cbe96aa,43,47),(0x3508a5da5cc5a4544,45,45),(0xb7ac9f9fcf29d9368,45,49),(0x70a854975b250bc9,45,50),(0x18a1d4c4af288a5fe,47,48),(0xef159956f21d5730,47,54),(0x60b25d79c9bbc034f,47,55),(0x6cf0772df9b5aa58,47,56),(0xb8bd0ceb824d0891,48,48),(0x4bb4b7101dc16e603,49,57),(0x94718a72f5bede686,51,55),(0x37b2c0b9e55e02073,52,52),(0x263d08b390ac3d890,54,54),(0x9fb74f9aae188f74d,55,57),(0x3c4cdcd72402ea2f0,56,57)]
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
theorem conclusion : AffineWireTree.Solves t5236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5236

namespace W113Vega13.C00.N5237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x3a14484d70e2374,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340130012d060131020c04]⟩,⟨2,0x5eeb8f18723714,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0x351608d5ac43f60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4df710b41644cf8,0x1000120111100,[.raw 2 0x1fdf55f 21 0x539053705300a2402210418020f020e0f11012c02]⟩,⟨2,0x4aafe6cf6a32bba,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x120e202f6cf8f4a,0x1001010121000,[.raw 2 0x1f7777f 32 0x1380205396e35053373313c2f052b022a78245a21301d1613040e0a0002a21b]⟩,⟨2,0x1ffd7957d94ea4,0x1001010121001,[.raw 2 0x1f7777d 21 0x13002053905370535052d0221041d020f020e0a11]⟩,⟨2,0x436fdd72e3f6146,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xab4039da93cd82,0x101101210000,[.raw 2 0x375ddff 34 0x643919384b36642b03280227281d14120a111e0e0a0d01af170137012f012c020008]⟩,⟨2,0x2106cbc29d45934,0x101101210001,[.raw 2 0x375ddfd 34 0x3c3919360f3528313c303c2b022a1e1d0a1c0a1b2412080e0196190137012f012c06]⟩,⟨2,0x1854c5a202be9e6,0x111021000011,[.raw 2 0x357dff5 21 0x12c020539053705300a2402210418020f020e0f11]⟩,⟨2,0x4bbea70a539c64,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0203c2397d2e7d2d082a0728321f029816141514131e1201b40d04f117]⟩,⟨2,0x1aa7d56df3553a8,0x100101210000,[.raw 2 0x37dddff 24 0x139020b04012a01290128012701261421141a461601af11]⟩,⟨2,0x345408ad432e94,0x100101211000,[.raw 2 0x37ddd7f 28 0x132020a393c351931192f022a46244622181d0a193e16120e01b417]⟩,⟨2,0x6d819a79ed0b5f8,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x42905e5f346706,0x1010010201110,[.raw 2 0x1df7f57 34 0x137012f012c063c3919360f3528313c303c2b022a1e1d0a1c0a1b2412080e019619]⟩,⟨2,0x29481ea28d85ad0,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013802]⟩,⟨2,0x2d316a3e55b53fc,0x110101020111,[.raw 2 0x35ddfd5 32 0x5396e35053373313c2f052b022a78245a21301d1613040e0a0002a21b013802]⟩,⟨2,0x13458df93f5af4e,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0x11d2775ed95bf6e,0x1111010200110,[.raw 2 0x1577fd7 25 0x53805330a220220021d0210040e0a0f01390130012d020008]⟩,⟨2,0xef2d927d2b8ab0,0x110012000111,[.raw 2 0x35f7fd5 12 0x1310201340130012d020c08]⟩,⟨2,0x5c394050a78218,0x110021000111,[.raw 2 0x35fdfd5 19 0x131020a380a24011d011b0118011401120a0f]⟩,⟨2,0x1123f1b5eccf714,0x110010201110,[.raw 2 0x35f7f57 27 0x1380131012d0222080539011d011801160112010e050c05000511]⟩,⟨2,0x2813c51e41c8406,0x11010200110,[.raw 2 0x3d77fd7 14 0x136012f012c060132020c020006]⟩,⟨2,0x27917f78392bf6,0x11010200111,[.raw 2 0x3d77fd5 14 0x136012f012c0200080132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5237.length) := [(0x3c1ff08362d5a00,0,40),(0x12f4a2d0d2ed1ff0,12,13),(0x3ffe28d9bd64fc,12,18),(0x34d92908750c4d24,12,33),(0x2bad589bc9c5d58,13,29),(0x37802131d8673b8,14,14),(0x4f64a70ad6ca5cc,14,16),(0x12ceb412122e8788,14,18),(0x1a9ffc0b738f18,14,20),(0x4aa47538686274,14,27),(0x8115b158ea675c0,14,29),(0x7f152cfbd647a,14,42),(0x112a7717c9d60338,14,51),(0xb8c15fb8ecc1960,15,36),(0x17a6046bb1766fe,15,43),(0x1fc8a93ccb72274,15,45),(0xaed59d2f6783780,16,43),(0x152fedf8e654454,16,45),(0xa4bdff249e342f4,16,47),(0x19873e50849bc54,17,43),(0x1e2486a84f81700,18,18),(0x79bb402eaeeac04,18,33),(0xf672e0f94c6acd0,18,43),(0x5ff4d7b616c4ccc,18,47),(0xc0e53c71d02ed2c,18,48),(0xa394eb79993da9a,18,55),(0x19fb1e506288e7f4,18,56),(0x2a97c5de24b1d83b,18,57),(0x6de42e0a19486d6,19,43),(0x6dec39b0f2e745a,20,47),(0x3a7313e644c17e6,20,49),(0x6dc840e947bb2cc,20,53),(0x13937967e5a4a89f,20,57),(0x3db9658fd2831e0,22,22),(0x1564a4c99139451c,22,55),(0x50b9ec8c05dfae4,24,29),(0x611deb611bbb526,24,47),(0x2361ef84216ebee,24,53),(0xbf4de6097f9a8fe,24,56),(0x76b725ea992378f,24,57),(0x29295c629a9ccf0,25,29),(0x4e7fd586366231c,26,43),(0x1c45342ee40228,26,45),(0x2233217d06883c0,27,54),(0x86e01169c29a54d,27,57),(0x3c17926e74f19c,29,29),(0x939023d02e20598,29,33),(0x23475333000f28a,29,47),(0x382d40638871d86,29,53),(0xc27424709cccd1d,29,57),(0x3ef7cd2125aeffc,30,45),(0x187afd8c162c588,31,31),(0x30f38529ed96a6,31,40),(0x651f51ae3535b56,31,44),(0xc1a4575d6f43b54,31,45),(0xecca18c953f6abc,32,36),(0xc6bfb19f75b41e8,33,34),(0x53454d7babd4956,33,43),(0x437d481675d606e,36,38),(0x945257a70eb716,36,40),(0x5e34f179d81f68,39,56),(0x72b18003375d24,40,48),(0xf8bff3dfdfc0d2,42,45),(0x16c6393a523ac940,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5237

namespace W113Vega13.C00.N5239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xed2c3f49a0c4a902a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x123edffde3c77dc822,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c9e0cb7390a73460e,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012d022408012c02]⟩,⟨2,0x152ed8d4b66490b570,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350130012d06013802]⟩,⟨2,0x14981694ad6d54a670,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013802]⟩,⟨2,0x5b15d14231d0462f4,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013801320130012f012c0a]⟩,⟨2,0xcf6d834d922e8c6d0,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1340201310130012d020c08]⟩,⟨2,0xdd3d8259bb83e88be,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340130012d060131020c04]⟩,⟨2,0x12800833b11fff9442,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a240a22021d04160215020e0f0f013202]⟩,⟨2,0x1d45829fd5ac6cac0,0x1110012001111,[.raw 2 0x15f7f55 12 0x1310130012d020c08013402]⟩,⟨2,0x11b31bec869fe2f99a,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201350130012d022408]⟩,⟨2,0x1faf79593c7d77b5c,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0205380a37053505330f300a240a22061d0219020d1415]⟩,⟨2,0xb1ce95850a701f51e,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xb4759eb5f095f9fd0,0x110101000211,[.raw 2 0x35ddff5 10 0x1380201350130012d06]⟩,⟨2,0x1185a5b204615067c,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1380130012f012e012c0a012b02]⟩,⟨2,0xe9da9c5ec85c16ec,0x110101000121,[.raw 2 0x35ddfdd 23 0x1380205390f37053605320a30052d041d0218040d0f13]⟩,⟨2,0x36245100c083d20fe,0x110101200110,[.raw 2 0x35ddfd7 19 0xf3805330a2e0a220620021d0210140f013002]⟩,⟨2,0x49d135332709cb566,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5239.length) := [(0x2a3fddb390f694774,0,42),(0x1dda9bfa862cf71cda,3,40),(0x1953e59ad31efe8240,12,26),(0xa24954082dac5cfdc4,12,29),(0x3d79f50d2ab822742c,12,33),(0x15711ebe384b2dca1c,13,18),(0x90d5c09093ac4da44,13,29),(0xb03315047b90d224a,13,45),(0x2613bd49b7268d48f8,14,14),(0x536afaf4c52774dfc,14,29),(0x466399e5bac80b86f8,14,55),(0x5d7f5a1bbfab68eda,15,55),(0x579c3c7a15e69206c,16,43),(0x25ba476096166e0ae4,16,47),(0xd92caf6344eae3e20,16,48),(0x317f34b9c08ba5d80a,17,55),(0xecf79cb1da910788,18,18),(0xce0c25847345aca64,18,33),(0x1b0ea207b112a54876,18,43),(0xe88504d3dcc7793e8,18,47),(0x45e9af6de3a15e7c9e,18,50),(0x37e075c0e29290583a,18,52),(0x7d8962029c9e0c1a2e,18,53),(0x201528cd289329fea0,19,48),(0x980595e514d89e718,21,36),(0x6fba023fe997f49aec,22,36),(0x206a27f3a14892740,22,47),(0x61656c026562b28dea,22,48),(0x55406d6c2e012e414c,24,34),(0x9de6d9ad64b95a0bc0,24,36),(0x1855a877d005ffbd6,24,40),(0x419c1472a94d1d082,24,52),(0x2d9d12e4e717a500a8,24,55),(0x47ca4dcabb406f2658,25,57),(0x14e2c952059b7f8824,26,29),(0x9ba683928dca02d270,26,55),(0x2cd6b1810ff6efdc24,26,57),(0x78d209635dff937fa,27,47),(0x20ddfe61655140c6f2,27,52),(0x9024b6d1188068b04,29,29),(0xebe3a45a7c6bf5644,29,33),(0x7aad666982424b566,29,48),(0x2a0d4bbb0c775a8072,29,53),(0x1e0bd1e2f89c74f1f8,29,55),(0x1d19916efd1ea7c50,31,40),(0x4453973137094889d8,31,56),(0x6712f2471a37c34b00,32,36),(0x25fecdb6aeec723aa,32,43),(0x29b29e971c6868b708,32,54),(0x576cdecd0e2c069488,32,57),(0x59b03f09720e343a1e,33,55),(0x3f8f76f3b35518a992,33,57),(0x76e32c17664deb1288,34,47),(0x9541db8b7634249f26,36,47),(0x3563ccc0a360e06256,36,52),(0x63b433c870380b6c58,36,56),(0x1e9aef38bb6b78e0f,38,54),(0x5012db2240c316f3c,38,55),(0x35df62e4cd2aeda9,38,57),(0x5274eb0d569092dc6,39,55),(0x1864dad1951b9482a,40,43),(0x126f18aa8c0473252,40,45),(0x4d1bb6375aff53ef5,40,54),(0x241ae3eaee4ff0698,41,48),(0x462e57cafe0d59551,42,56),(0x1bff2b42f76fc1c227,43,50),(0x135315532cd1eb362f,43,55),(0x1e0f37c8bf003876d7,45,50),(0x2f9f64da9630ba6c5e,52,54),(0x200755816dfa037af3,52,57),(0xe6f0a0518d04c5fa16,53,57),(0xa20d8e949a345db528,54,54),(0x20195377075ed34dd4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5239

namespace W113Vega13.C00.N5241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xffa1ac9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3f018dce,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53a0f390a37053205300f2f1e240c180217020f040d2d17012c02]⟩,⟨2,0x1198299f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x39c2fd9,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0x20b350db,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340130012d060131020c04]⟩,⟨2,0x38cb3cec,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x9425d54,0x11010200110,[.raw 2 0x3d77fd7 14 0x136012f012c060132020c020006]⟩,⟨2,0xbaf529e,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a240a22021d04160215020e0f0f013202]⟩,⟨2,0x2f2a7af2,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x72e9118,0x1110010201111,[.raw 2 0x15f7f55 14 0x137012f012c020b02000a013402]⟩,⟨2,0x1a658e76,0x110012000111,[.raw 2 0x35f7fd5 12 0x1310201340130012d020c08]⟩,⟨2,0xaed9f8,0x110012001111,[.raw 2 0x35f7f55 12 0x1310130012d060134020c04]⟩,⟨2,0x1d5556dc,0x111021000011,[.raw 2 0x357dff5 27 0x12c02053a0f390a37053205300f2f1e240c180217020f040d2d17]⟩,⟨2,0x33d2856,0x110101020110,[.raw 2 0x35ddfd7 23 0x53905370a35052f0a2d0a240220061d020d0f13013002]⟩,⟨2,0x110a0930,0x110101000211,[.raw 2 0x35ddff5 10 0x1380201350130012d06]⟩,⟨2,0x47c6a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x7c616fc,0x110101200110,[.raw 2 0x35ddfd7 21 0xf3805340533052e0a230420021d04101411013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5241.length) := [(0x9aac78,0,40),(0x235d2adc,3,40),(0x954ab060,3,43),(0x91775970,3,47),(0x359a1aca,9,55),(0x3309e72ac,12,12),(0x8efa7600,12,13),(0x1797b76c,12,19),(0x2a22abf8,12,26),(0x13fa6c30a,12,29),(0xe01e908e,12,33),(0x11e28bcce,12,43),(0x6b1cdf5c,12,55),(0x1325b34c4,13,36),(0x1c84ab5e,13,48),(0x1e070980,14,14),(0x13bb1df8,14,22),(0x40541862,14,55),(0x14d29d76,15,48),(0x62309c76,16,47),(0x49e89844,16,57),(0x15da1000,18,43),(0x749116b6,18,47),(0x39ed9264,18,50),(0x5ea60514,18,52),(0xb18e6f50,18,55),(0xa866100e,20,55),(0x333fb38e,20,57),(0xe9d9cc42,20,58),(0x3241650,22,40),(0x4bbc3acc,22,55),(0x6a616394,22,57),(0x3080064c,24,29),(0xc25bda34,24,36),(0x743790b4,24,52),(0x35888db4,24,55),(0x2b3a739c,29,29),(0x2257a148,29,33),(0x7d1d4250,29,36),(0x16bae6c0,29,47),(0x10203414,29,48),(0x25dd69c0,29,52),(0x2238fb9a,29,55),(0x317f43c0,29,57),(0x10c6b3c,33,45),(0x2d40f246e,34,47),(0x2d04f68a2,34,57),(0x10d67bca,34,58),(0xeb3e7f2,36,38),(0x1611ba72,36,40),(0x50fce89c,36,47),(0xeaa581c,36,52),(0x20aa6c14,36,53),(0x2ad77b2bc,36,57),(0x5385bf454,36,58),(0x5e5198,38,48),(0x108657b9,40,56),(0x421bb394,43,43),(0x82276e38,43,48),(0x4970dfa2,43,50),(0x46ff2648,43,55),(0x345b2b09,44,57),(0xcf5b6ca4,45,47),(0x5919d530,45,49),(0xcd6d8b0c,45,55),(0x1981b4ffb,45,57),(0x121306c00,48,48),(0x20e0870e,48,53),(0x116e79831,48,55),(0x34cfcd3d,48,58),(0x99588411,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17aa6218,![2,-1,1,-2,4,-3,-1,1,3,-2,-1,1,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5241

namespace W113Vega13.C00.N5242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,97185,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,18674,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,84984,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x29607,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53905370530052f142402200618020d1411012c02]⟩,⟨2,94580,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,13428,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350130012d06013802]⟩,⟨2,35864,0x1011010200110,[.raw 2 0x1d77fd7 12 0x133012f012c060132020004]⟩,⟨2,77808,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a240a22021d04160215020e0f0f013202]⟩,⟨2,0x28e98,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,40169,0x1000010101120,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,39648,0x110101000211,[.raw 2 0x35ddff5 10 0x1380201350130012d06]⟩,⟨2,18077,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013002]⟩,⟨2,39279,0x110101020110,[.raw 2 0x35ddfd7 23 0x53905370a35052f0a2d0a240220061d020d0f13013002]⟩,⟨2,67630,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131020c0401340130012d06]⟩,⟨2,6043,0x1110012001111,[.raw 2 0x15f7f55 12 0x1310130012d020c08013402]⟩,⟨2,29575,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053905370530052f142402200618020d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5242.length) := [(10800,0,0),(22522,0,1),(22255,0,2),(22261,0,3),(22780,0,4),(22279,0,5),(22427,0,6),(22466,0,7),(23133,0,8),(22799,0,9),(21789,0,10),(22331,0,11),(22112,0,12),(88232,0,40),(10515,1,1),(22051,1,2),(22565,1,3),(23442,1,4),(22219,1,5),(22435,1,6),(22696,1,7),(23625,1,8),(22137,1,9),(21291,1,10),(23713,1,11),(21830,1,12),(10964,2,2),(22812,2,3),(22742,2,4),(22448,2,5),(22592,2,6),(22467,2,7),(22754,2,8),(22872,2,9),(22126,2,10),(22526,2,11),(22225,2,12),(10920,3,3),(22218,3,4),(22570,3,5),(22342,3,6),(22453,3,7),(22405,3,8),(22203,3,9),(22350,3,10),(22374,3,11),(22489,3,12),(0x7215d,3,43),(0x2514e7,3,58),(11416,4,4),(21542,4,5),(21835,4,6),(22917,4,7),(22668,4,8),(21988,4,9),(22555,4,10),(22105,4,11),(22807,4,12),(11677,5,5),(22894,5,6),(22027,5,7),(21697,5,8),(22877,5,9),(23048,5,10),(22116,5,11),(22327,5,12),(11284,6,6),(22377,6,7),(21998,6,8),(22586,6,9),(22946,6,10),(22098,6,11),(22381,6,12),(11123,7,7),(22540,7,8),(22222,7,9),(22033,7,10),(22733,7,11),(22738,7,12),(10999,8,8),(21888,8,9),(22860,8,10),(22168,8,11),(23274,8,12),(11045,9,9),(22734,9,10),(22722,9,11),(22494,9,12),(0xf2a67,9,55),(10789,10,10),(23186,10,11),(21937,10,12),(10586,11,11),(22745,11,12),(0x10fe06,11,47),(10949,12,12),(0x96ce1,12,58),(0x1b6ab,13,36),(69321,13,47),(0x1d054,13,48),(65445,13,56),(0x656e3,13,58),(38934,14,22),(66695,14,36),(0x1ef4b,14,55),(0x534f4,15,47),(13052,16,45),(0x2a1c1,16,47),(0x6a5f8,18,47),(23227,18,50),(0x436b0,18,52),(0x53c87,18,55),(53902,19,47),(0x826ad,22,55),(0x47bb7,22,57),(0x438ed,24,29),(40671,24,47),(0x53d30,24,50),(81065,24,52),(0xa942d,24,55),(424,25,47),(0x57372,26,47),(0x24008,29,29),(0xfbc3e,29,36),(3018,29,43),(0x9f031,29,48),(83409,29,50),(74923,29,52),(56204,29,57),(0x71f22,31,47),(0x4af72,32,36),(0x2826b,32,45),(0x4e28c,33,36),(0x64e25,33,58),(0x4554a,34,45),(0x11d603,34,47),(0x2eb42c,34,57),(87489,36,38),(0x7f720,36,45),(0x1caa13,36,47),(0x1a5881,36,53),(0x239e6f,36,57),(22831,37,45),(50578,40,45),(94244,40,48),(24343,40,52),(44424,40,57),(0xa7f30,43,48),(0x676cd,43,50),(0x46704,43,52),(0x9120c,43,58),(0x11982f,44,45),(0x75342,45,56),(0x163be8,45,57),(0x510d8,47,50),(70099,48,48),(0x3e9ba,48,55),(0xb1243,48,58),(44512,50,58),(0xcf63e,53,58),(0x1a2943,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1018,![17,-21,6,-3,-15,0,-15,40,19,-8,27,-10,-30]),(178,![9,22,1,-1,34,-40,-21,16,25,-17,-16,4,10]),(411,![40,-18,19,-4,0,3,0,-8,-23,-36,5,37,16]),(1021,![13,40,12,-3,-15,-7,-10,3,-26,-3,30,-31,21]),(292,![18,-3,-23,40,10,-7,6,-2,-4,12,15,2,1])]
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
theorem conclusion : AffineWireTree.Solves t5242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5242

namespace W113Vega13.C00.N5245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2b8da,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,17533,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,10596,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1340201310130012d020c08]⟩,⟨2,28262,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012d0222020c0a]⟩,⟨2,0x1d020,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13801340130012f012e012d020d013102]⟩,⟨2,25315,0x110101011021,[.raw 2 0x35ddd7d 12 0x139012f012c022408013302]⟩,⟨2,63255,0x110101211001,[.raw 2 0x35ddd7d 12 0x132012f012c020008013302]⟩,⟨2,0x34bde,0x1001010100120,[.raw 2 0x1f777df 12 0x133020139012f012c022408]⟩,⟨2,40148,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x1a252,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012d022408012c02]⟩,⟨2,85312,0x112101010001,[.raw 2 0x35dddfd 10 0x1370201330130012d06]⟩,⟨2,60069,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,21063,0x1110012001111,[.raw 2 0x15f7f55 12 0x1310130012d020c08013402]⟩,⟨2,4885,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩,⟨2,23231,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012d0222020c0a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5245.length) := [(10638,0,0),(19758,0,1),(20241,0,2),(19912,0,3),(20795,0,4),(21072,0,5),(22256,0,6),(21754,0,7),(21621,0,8),(21661,0,9),(21726,0,10),(20030,0,11),(22021,0,12),(0x131fdf,0,54),(10937,1,1),(19577,1,2),(19538,1,3),(21725,1,4),(20780,1,5),(22192,1,6),(20824,1,7),(21823,1,8),(21857,1,9),(20160,1,10),(20022,1,11),(21331,1,12),(10144,2,2),(19365,2,3),(21048,2,4),(22082,2,5),(22493,2,6),(20751,2,7),(21766,2,8),(21801,2,9),(20377,2,10),(20065,2,11),(21660,2,12),(10643,3,3),(22337,3,4),(22031,3,5),(21344,3,6),(21070,3,7),(21878,3,8),(21827,3,9),(21040,3,10),(20086,3,11),(21579,3,12),(0xd1d03,3,47),(10328,4,4),(20832,4,5),(20893,4,6),(21759,4,7),(20854,4,8),(20875,4,9),(21659,4,10),(20277,4,11),(21982,4,12),(0x46e431,4,36),(10889,5,5),(20256,5,6),(20553,5,7),(20602,5,8),(20533,5,9),(20796,5,10),(21780,5,11),(20410,5,12),(10127,6,6),(20374,6,7),(20220,6,8),(20220,6,9),(20516,6,10),(22528,6,11),(20765,6,12),(10522,7,7),(21112,7,8),(21065,7,9),(21502,7,10),(21982,7,11),(20035,7,12),(10291,8,8),(20550,8,9),(21323,8,10),(21806,8,11),(20505,8,12),(10267,9,9),(21319,9,10),(21822,9,11),(20470,9,12),(11024,10,10),(21590,10,11),(20023,10,12),(9608,11,11),(21785,11,12),(11521,12,12),(0xd402b,12,47),(0x1f77ab,12,48),(0x2a34db,12,54),(0x11fad8,12,57),(0x2625e,13,45),(0x74a09,13,56),(0x20de9,13,57),(0x2e1db,15,45),(0x76105,16,48),(0x261ab,17,36),(0x53485,18,47),(39986,20,48),(31324,22,24),(20147,22,50),(0x56925,22,53),(0x68d07,24,35),(0xdc806,24,36),(0x472f2,24,46),(67927,24,48),(0x1a85e,24,57),(6751,28,36),(0x1906f,29,36),(9204,29,40),(76797,29,48),(18513,29,49),(91588,29,50),(0x49773,30,36),(0x18891,32,36),(0x872e5,33,36),(0x168b26,34,47),(0x709be,34,49),(0x127bc4,34,53),(0xaad1f,35,43),(0x80431,35,52),(0x1d0c9,35,54),(0x2a476,35,56),(35783,36,38),(2938,36,39),(0x15b474,36,43),(0x12f757,36,47),(0x69950,36,50),(10656,39,47),(9479,40,47),(40357,40,49),(10247,40,52),(1748,40,54),(0x312f8,43,48),(0x62b8f,44,56),(0x6ec26,45,45),(63548,46,46),(0x54b78,46,47),(0x1fb39,46,52),(0x44999,46,53),(0xffff6,47,50),(0x522d6,47,52),(0x9f6a4,47,56),(0x654b0,48,48),(0x2e717,48,51),(0xcb008,48,52),(0x59f3e,48,56),(0xc09df,48,57),(0x1e5563,50,54),(0xcacef,50,55),(0x1e2dd8,50,56),(29689,52,52),(0x431b0,52,53),(0x5e9b8,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(620,![24,-40,32,-23,-27,19,14,-8,-7,-7,-3,11,6]),(1055,![4,-21,-10,7,-4,6,-13,20,6,6,33,5,-40]),(290,![8,-17,-16,-20,40,-1,-7,-25,7,7,-20,26,-15]),(1811,![40,-2,-13,-13,9,-37,6,17,2,2,24,3,27]),(166,![29,29,37,31,-2,-18,-36,-11,-24,-24,-2,40,-17]),(2021,![1,-31,-3,40,19,16,-15,-2,-3,-3,4,-3,30])]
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
theorem conclusion : AffineWireTree.Solves t5245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5245

namespace W113Vega13.C00.N5246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,87432,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32073,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020132012f012c020008]⟩,⟨2,76147,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x134020c0401310130012d06]⟩,⟨2,82155,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13801340130012f012e012d020d013102]⟩,⟨2,0x1aa6e,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201370130012d06]⟩,⟨2,32261,0x1001012110001,[.raw 2 0x1f775fd 12 0x13401310130020c08012d02]⟩,⟨2,17922,0x1001010110200,[.raw 2 0x1f775ff 8 0x13502012d020004]⟩,⟨2,0x2cdb5,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012d022408012c02]⟩,⟨2,48891,0x112101010001,[.raw 2 0x35dddfd 10 0x1370201330130012d06]⟩,⟨2,7379,0x112101011001,[.raw 2 0x35ddd7d 10 0x1370130012d06013302]⟩,⟨2,48102,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013401310130020c08]⟩,⟨2,23046,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,22859,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,23127,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩,⟨2,14738,0x1110010201111,[.raw 2 0x15f7f55 14 0x1310130012d0222020c0a013402]⟩,⟨2,253,0x110012000111,[.raw 2 0x35f7fd5 17 0x13102013801340130012f012e012d020d]⟩,⟨2,17876,0x1110101011201,[.raw 2 0x15ddd7d 10 0x1380131012f06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5246.length) := [(8520,0,0),(17719,0,1),(18535,0,2),(18258,0,3),(17142,0,4),(19340,0,5),(17996,0,6),(18790,0,7),(17941,0,8),(18759,0,9),(18577,0,10),(17093,0,11),(17567,0,12),(0x75269,0,36),(0x38345,0,50),(0x6ee1b,0,57),(10187,1,1),(19580,1,2),(17831,1,3),(18851,1,4),(17287,1,5),(17607,1,6),(17529,1,7),(18183,1,8),(17323,1,9),(17310,1,10),(17764,1,11),(19100,1,12),(8942,2,2),(17873,2,3),(18473,2,4),(17115,2,5),(18701,2,6),(17489,2,7),(17841,2,8),(18435,2,9),(18498,2,10),(18422,2,11),(17754,2,12),(0x30943,2,36),(9150,3,3),(18264,3,4),(18250,3,5),(18274,3,6),(18270,3,7),(18305,3,8),(18273,3,9),(18317,3,10),(18331,3,11),(18245,3,12),(0x622e8,3,43),(0x19b4a,3,46),(0x486a9,3,51),(9050,4,4),(18412,4,5),(18432,4,6),(18274,4,7),(17629,4,8),(18739,4,9),(17277,4,10),(17721,4,11),(18687,4,12),(8933,5,5),(18720,5,6),(18186,5,7),(18281,5,8),(18381,5,9),(18535,5,10),(19223,5,11),(17953,5,12),(8601,6,6),(18400,6,7),(19042,6,8),(17272,6,9),(18447,6,10),(17647,6,11),(18719,6,12),(9150,7,7),(18375,7,8),(18317,7,9),(18683,7,10),(18569,7,11),(18005,7,12),(0xdf6fb,7,45),(8633,8,8),(19234,8,9),(17595,8,10),(18465,8,11),(17864,8,12),(8493,9,9),(18459,9,10),(18347,9,11),(18812,9,12),(8848,10,10),(18882,10,11),(17620,10,12),(1468,10,57),(8462,11,11),(17946,11,12),(9444,12,12),(0x11a1d9,12,47),(0x48e93,12,49),(0x54216,12,52),(0x13033a,12,53),(0x1407d3,12,54),(0x311cc,13,56),(0x18d5b,15,45),(0x5462f,15,48),(0x1a11f,16,45),(88844,16,48),(0x1c418,18,47),(0x2627d,19,48),(39350,20,48),(0x23218,22,50),(0x26539,23,48),(0x1638c7,24,36),(0x394df,24,48),(31834,25,48),(0x30537,29,48),(24543,29,52),(0x41965,29,57),(1345,31,45),(0x4b53f,33,57),(0xcaa39,34,47),(49832,34,52),(0x349381,34,53),(0x232171,35,56),(0x1834b6,35,57),(0x1f3019,36,43),(0x75472,36,45),(0x9bf16,36,47),(0x1bca4d,36,49),(0x1106fb,36,52),(0x64259,36,55),(0xcb467,36,56),(0x8c257,36,57),(1271,40,40),(6968,40,47),(0x1b8b2,43,43),(0x6dab9,43,45),(0x708f8,43,50),(23659,45,49),(68311,45,54),(82555,46,47),(76698,46,52),(0xf23fb,46,53),(0x37968,46,56),(0x3eb5a,47,47),(0x764e0,47,48),(0xea19b,47,50),(0xc1376,47,56),(0x6cfab,47,57),(0x38e76,48,50),(29935,49,56),(0xbe2ab,49,57),(0xa7dcf,50,52),(0x8143b,50,54),(0x12e1ca,50,55),(0x559bf,50,56),(0x60adc,52,57),(20824,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1524,![17,-40,-2,0,-27,16,-2,12,0,2,22,9,-34]),(445,![14,-7,32,0,-13,-3,-4,6,-13,-14,-40,28,5]),(1714,![40,-2,-35,0,20,-29,22,-11,0,4,4,37,2]),(233,![16,-15,9,0,21,0,-31,-2,35,-40,15,-1,18])]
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
theorem conclusion : AffineWireTree.Solves t5246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5246

namespace W113Vega13.C00.N5248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1e537a6226d2ddc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc6b8e69cff7c8a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1340130012d020c08013102]⟩,⟨2,0x29549a15bf4b300,0x1102111000,[.raw 2 0x3f5f57f 12 0x1340130012d060131020c04]⟩,⟨2,0x12f2fd23f115d8c,0x1001010121100,[.raw 2 0x1f7775f 16 0x1350130012d06013901380137022408]⟩,⟨2,0x5a4537d720f5be,0x1101210000,[.raw 2 0x3f5ddff 14 0x1340201310130012d0222020c0a]⟩,⟨2,0x23fb240c765173e,0x1001010100120,[.raw 2 0x1f777df 16 0x133020139013801370130012d02240c]⟩,⟨2,0x2e0bf10ac99958,0x1001010101120,[.raw 2 0x1f7775f 16 0x1330130012d06013901380137022408]⟩,⟨2,0x11b3e39e32f3142,0x1001010200110,[.raw 2 0x1f77fd7 25 0x133020f380a32052f052d01280a230621021d04121e001e15]⟩,⟨2,0x2584ddff5ee68dc,0x110101010021,[.raw 2 0x35dddfd 16 0x1390138013702240801330130012d06]⟩,⟨2,0x5c7b9b974aa22,0x110101011021,[.raw 2 0x35ddd7d 16 0x139013801370130012d02240c013302]⟩,⟨2,0xa0ad205ab0fcd0,0x111001020011,[.raw 2 0x357dff5 16 0x139013801370601350130012d022408]⟩,⟨2,0x27f110104c0aa60,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012d022408012c02]⟩,⟨2,0x3479e5dc6af1e0,0x1000110121100,[.raw 2 0x1fd775f 16 0x1350130012d02240801390138013706]⟩,⟨2,0x148a74f782c6d2,0x110121000110,[.raw 2 0x35ddfd7 12 0x135012d012c022408013002]⟩,⟨2,0xc0f6353f7d9744,0x112101000110,[.raw 2 0x35ddfd7 10 0x1370133012d06013002]⟩,⟨2,0x14078ca50493630,0x110101211001,[.raw 2 0x35ddd7d 25 0xf380a32052f052d01280a230621021d04121e001e15013302]⟩,⟨2,0x153b5c6fa44d5f0,0x1011010200111,[.raw 2 0x1d77fd5 25 0xa380a3505330a2f012a041d021a0c16040d1e003215013202]⟩,⟨2,0xb8819749fa330,0x100101211000,[.raw 2 0x37ddd7f 25 0x132020a380a3505330a2f012a041d021a0c16040d1e003215]⟩,⟨2,0x305801044b3cf8,0x1110010201110,[.raw 2 0x15f7f57 16 0x1380130012d020c020b0a0134020004]⟩,⟨2,0x67816b004b6f28,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13402000401380130012d020c020b0a]⟩,⟨2,0x13ba888c5eddfb0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xce8e09772168b0,0x110012000111,[.raw 2 0x35f7fd5 12 0x1310201340130012d020c08]⟩,⟨2,0x5231c0020fb298,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201350130012d022408]⟩,⟨2,0x72b05519db1a90,0x112101010001,[.raw 2 0x35dddfd 10 0x1370201330130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5248.length) := [(0x12a128e7957bf08,0,40),(0x20a16d01c6e3a7a,3,40),(0x3e09503af679ec8,12,17),(0x584ea19bf869d98,12,18),(0x1fa17b0eb0846c0,12,19),(0x9e656f7bed6ce58,12,24),(0x56811969512b178,12,26),(0xf0df011c210b0e,12,51),(0xb650ccca3d438e2,12,57),(0xf9244e32ecfd54,13,29),(0x9e914988689c8dc,13,36),(0x271e1c26e8adf8c,13,55),(0x3aa1e4874e3bc04,14,14),(0x14b80562d7a7f60,14,36),(0x481efbb1424ab90,14,43),(0x402baad74960216,14,48),(0x89cd50b39a8e0a8,15,36),(0x1dc679aad64cd5e,16,45),(0x15a669d5ef16f22,16,57),(0x94df02fccad7850,18,47),(0xc3765e813c5a4a,18,48),(0x78c65a6c823c72a,18,50),(0x79815b4a5df6858,18,52),(0x8176c7a8f4988ac,18,56),(0x9d5dc2d97de122,20,50),(0x4e10cdc6f18db8c,20,56),(0xc834c3ccb2d260,20,57),(0x25945913619c05e,22,43),(0x2c928fba15ccaf6,22,48),(0x63a537ae098c9cc,22,56),(0x11151c9d3090dde0,24,36),(0x3360dd8953e20c4,24,46),(0x698f3ede09d7b62,24,48),(0xbcc47f4b949a85e,24,50),(0xa130ce9f8b7aca8,24,56),(0x35410ed31683e8c,24,57),(0x2a5d6d066b50544,25,55),(0x12edea1bff3588,29,48),(0x17f95ce980f5528,29,52),(0x4467d6810d471b0,29,57),(0x215315ab9057b424,33,36),(0x2eaa102e67320b8,34,47),(0x8e0ea773f7fc8b4,35,43),(0xabfff25f0728f0,36,38),(0xab2e1378bfa2ccc,36,47),(0x25dd30bd9119adf2,36,53),(0x135466f01095bda6,36,55),(0x44ff90ad2184fa,40,45),(0xd95d7b0ebf72d5,40,55),(0xbd27f003a776757,43,43),(0x1d36e0ded2e42c4,43,45),(0xb649d9c921ee60,43,47),(0x458f8d587f0d9e6,45,45),(0x19dbb8fcd7f0f28,45,47),(0x2dbccf972550cfa,45,56),(0x8371ea78cc5a97c,46,54),(0xb3fca1ae5cdc9cb,48,48),(0xb8547276f8a0f6b,48,54),(0xe9413b3a43d22ce,48,57),(0x4af85c4ccc1c7b0,49,55),(0x4ea8d79a5601ba2,50,54),(0x9545b5cca6f9534,50,55),(0x5377cb76831c6cf,52,54),(0x1374846f62e2dff,53,54),(0x5d4a9ab59e116b6,55,56),(0xc41653949e085fa,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5248

namespace W113Vega13.C00.N5251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x64778146a0f53635c86,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1eeeba99a42be465a68,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x2d49943ddd742014f56,0x110101011201,[.raw 2 0x35ddd7d 10 0x13b0203020006013302]⟩,⟨2,0x11e154d4ea02abc6a264,0x1001010200110,[.raw 2 0x1f77fd7 25 0x133020f380a32052f052d01280a230621021d04121e001e15]⟩,⟨2,0x812a47f9aa692db0110,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020137020304]⟩,⟨2,0x3704067638c1639c734,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013702]⟩,⟨2,0x4434139eedd987b107b,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020131020c020306]⟩,⟨2,0x5c5ba3332f59a5954a9,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340203040131020c04]⟩,⟨2,0x37c3e298a7fb6d45977,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c040131020304]⟩,⟨2,0x404a0eb8c17c18a3bd7,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306013102]⟩,⟨2,0xfea546c5ab7a99041c,0x1001010100210,[.raw 2 0x1f777f7 10 0x13302013b0203020006]⟩,⟨2,0x5ec4b56ad845d25082c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0xbd55e06cd284cc0da,0x110101200110,[.raw 2 0x35ddfd7 32 0xa3a503805340532462d052b032a0a2302211820021d1813041201961b013002]⟩,⟨2,0x33f552fbc2e6c1cf130,0x110101020110,[.raw 2 0x35ddfd7 23 0x53b053a0538053305320421021d0218020d0f13013002]⟩,⟨2,0x81c14c615fdde294d4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x3eb19fa9b23b4ec18ae,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013502]⟩,⟨2,0x175bff419963018b884,0x1001012110001,[.raw 2 0x1f775fd 12 0x13401310130020c08012d02]⟩,⟨2,0x2649048be84e36e5bc0,0x1110101000211,[.raw 2 0x15ddff5 14 0x13a020004013b01360130020308]⟩,⟨2,0x51b01c76468fef1b9b4,0x120111100,[.raw 2 0x3fdf55f 16 0x13b01360130022402030a012c020c04]⟩,⟨2,0xc51e160a6e1866382d4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x6f4e3d8e6441a9b1c2,0x1011010200111,[.raw 2 0x1d77fd5 27 0xf3905380535052f021d021a0c160613060e020d0a002817013202]⟩,⟨2,0x6a23bd582bab442e620,0x112101010001,[.raw 2 0x35dddfd 8 0x137020133020304]⟩,⟨2,0x81c2147ab91e8b25b86,0x121101010001,[.raw 2 0x375ddfd 10 0x137020138020c020306]⟩,⟨2,0x2acf4ad33cd1ed5b8a2,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134020c020306]⟩,⟨2,0x34b5718ff3e9bff465c,0x1010010201110,[.raw 2 0x1df7f57 25 0x138020c0203060539053705360531052b021d021906120f11]⟩,⟨2,0xc24517cbd69ddb1e3c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7059f3be97415e728a0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xba81fb632b0af9d45a,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x134020c0200060138020b020306]⟩,⟨2,0xbe406610495d201d8c,0x1110010201111,[.raw 2 0x15f7f55 12 0x1310222020c020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5251.length) := [(0xa5aff07b965cdd45776,0,40),(0x1f0dc34b92c94c57cd4c,0,57),(0x21bc9132fec0ce742c66,14,44),(0x15ad78dc1601faad292c,14,58),(0x2e3de41c994f6ca8ef14,15,36),(0x11527735fc74cfc51ccc,15,45),(0x179caf44f719c5da353a,15,48),(0x283136fcd64b3236c5dc,16,59),(0x2cdafd6e336fcca028cc,17,36),(0xf4fbd68ccc1211c6720,18,47),(0x48c44a19a66acd3940c8,18,48),(0x27915538f6eb989a675a,18,50),(0xa6b12dad09b76f5180c,18,52),(0x136eb183fa8c0bdb3f32,18,56),(0x492232b7bfca0296a5fa,18,59),(0x487901ea2df9992817c,20,50),(0x18a42585b3d987c26894,24,36),(0xfc3705963310df7f448,24,46),(0x54fb775e516fb744dd62,24,48),(0x24c4fdfd8c4310c0870c,24,50),(0x446ac60cec54432b9098,24,56),(0x33bceb03c30f4ae0e4e8,24,58),(0x124a03589703b511a55a,25,58),(0x338918fb726b514a3ff8,26,36),(0x12c6c8f9ea29d0bcc610,26,58),(0x18d0f0f6861764e65c,29,40),(0x2edbfd1856374cdb2fa,29,44),(0x1fcd96464eb4bc8ce324,29,46),(0x5cd13b8b43746ac4d9a4,29,48),(0x3116a4dec4257c5c676,29,50),(0x65190bd293f747c9fa8e,29,59),(0x1507cd63aba816bdca6,31,58),(0x5fc6b9b31f9a68c21c2,32,57),(0x40795f4c824559beaed4,33,36),(0xa1f9bf832f8d9cf7778,33,44),(0x110af897e2af00ccb26a,33,57),(0x94e0bffc7d47e9b8c96,36,43),(0xdc7b7fce413daf45748,36,47),(0x924a11365aa1980f031c,36,59),(0x48439f34d18ece6abd0,38,48),(0xfa9e93bb2d5db24d99,40,48),(0x414d75a0d364abbcfb,40,55),(0x1052f0a063e7ff1383ca,43,46),(0x23f54eb61ce9d44e07cf,43,47),(0x36a80d7e139236a538b3,43,48),(0x11575f4165d24e561e1f,43,50),(0x5c71cd489a8d4b25619,44,49),(0x20447b6a54edd93ba6df,45,45),(0x439d06518876e16b7e6b,45,50),(0x46b6b686605824debc48,45,59),(0x10468c5ce859c15b3be9,49,57),(0x7078627fa14f2e4f611f,50,55),(0x4dd3c203e01cb3d70185,50,57),(0x3658f3885d4b837a413,51,51),(0x11cf088f1a19e73e7581,55,56),(0x179699d820289b15a4dd,56,57),(0x345eb3eea452d226ab8e,57,57),(0x3a51a33273826297ce21,57,59),(0x12d5b838d3b429fdda5b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a06a313051d1034b84,![1,-1,-3,1,0,-3,1,4,1,-1,4,-1,0]),(0x6d87dfe5a3d6ed63768,![0,3,4,0,4,-3,-3,1,-1,-1,-4,1,0]),(0x13f598c3928d8a1134,![40,-23,28,-1,-9,2,-11,9,-26,-28,22,24,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5251

namespace W113Vega13.C00.N5252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x3c9e0592948e737ed5ff2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b8bc8d80cf7bc71f07da,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x45720ff712dde9d9f21cc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x214bff0c2a304f03213d6,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02012f012e012c020008]⟩,⟨2,0x32d541389a40fd6d7fc40,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13302053b0a3a19381e320a2f022814230e21021d061c021246004619]⟩,⟨2,0x2d38ac42d2f48ed46386,0x1001010110200,[.raw 2 0x1f775ff 8 0x13502012d020004]⟩,⟨2,0xb8ee006361e5d510830c,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013b0131012f020b08]⟩,⟨2,0x1543efc35177f99e66e36,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306013102]⟩,⟨2,0x466e59055f63d4bb3b8e,0x1002010111001,[.raw 2 0x1ff757d 10 0x1300201370133012d06]⟩,⟨2,0xbc58de1f8f863ab2fce2,0x1001020111001,[.raw 2 0x1f7f57d 12 0x130020135012d012c022408]⟩,⟨2,0xb9c42a2b867179100b5c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xa308e519f75a2b17f738,0x1001010121001,[.raw 2 0x1f7777d 25 0x13002053a05380a3505340a2d052b0a240421021d040d1415]⟩,⟨2,0xff74dcc80e81f51e40be,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x5f02e4c828be41fef216,0x110101020110,[.raw 2 0x35ddfd7 25 0x53a05380a3505340a2d052b0a240421021d040d1415013002]⟩,⟨2,0x86da0a967a9aa274c1b2,0x110121000110,[.raw 2 0x35ddfd7 12 0x135012d012c022408013002]⟩,⟨2,0x194878efc25ad0bde1290,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013702]⟩,⟨2,0x7ffe7cca299b24c95746,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013502]⟩,⟨2,0x13d852c9798486cf57012,0x1001012110001,[.raw 2 0x1f775fd 12 0x13401310130020c08012d02]⟩,⟨2,0x3b04202b27089c14633e,0x21010111001,[.raw 2 0x3f7757d 12 0x13801370130020308013a02]⟩,⟨2,0x250c75bd090bddd2a01c,0x121101010001,[.raw 2 0x375ddfd 10 0x137020138020c020306]⟩,⟨2,0xce6806e2de4373c58d8e,0x121101011001,[.raw 2 0x375dd7d 10 0x1370203040138020c04]⟩,⟨2,0x21b630e359f9c2b06ba7a,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134020c020306]⟩,⟨2,0x8e5c6f1fb58742368bee,0x1110012001111,[.raw 2 0x15f7f55 10 0x131020c020306013402]⟩,⟨2,0xd798b0e853b789ce2ba6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1237a8057eb51ad6feaea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf2f8f78921f3bd4d3bc0,0x1110010201111,[.raw 2 0x15f7f55 12 0x13b0131012f020b08013402]⟩,⟨2,0x45aeb5f1d373b18e1bf0,0x1011011200011,[.raw 2 0x1d75ff5 12 0x12f012e012c020008012b02]⟩,⟨2,0xbddf28ca1169b1ebd80e,0x112101001011,[.raw 2 0x35ddf75 10 0x13b0137012d06013502]⟩,⟨2,0xddfbd638f3544a85322a,0x111201001011,[.raw 2 0x357df75 12 0x13b0137012d060135022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5252.length) := [(0x115aa36d6a07c28f3fcd4,3,40),(0x1c9415e8055dab41f6930,13,29),(0x150cd335b5d2c480de908,14,14),(0x155bc3a5ca7155c47f554,14,31),(0x31df3ec0358049c5d6860,14,57),(0x8c3adc5d2509485b8b6be,15,47),(0x40ece1f6e4f4dda2ebfb8,16,33),(0x9bec1b53ce61f7096b436,17,58),(0x5dbf8c19ddeb8630227ac,18,43),(0x17264bebcd0915a6832,18,52),(0x11cb91d6450086e3e93a0,18,53),(0xc2e2c0d484a0c033c0f4,19,53),(0x464b562d0e6d61f3ea84,22,49),(0x13f34511758f53abdc6b6,22,56),(0xefd8f8a19c2aa2995f30,22,57),(0x3a52845649b5893568068,24,34),(0xab0ba40615152e1f10558,24,36),(0xcbc8c39a90d038f2f22,24,40),(0xcfd0cd8a8725155f531a,24,47),(0x86646746af80ea7c914da,24,48),(0x216a076878c669c4edc8e,24,50),(0xb13f1e4d08130e87e5044,24,56),(0x1906f8786f38ee71a3faa,24,59),(0x29aab20c99ef6c4544568,25,29),(0x99da0d530cb991003ed60,25,47),(0x3d54e882207bef162b432,25,58),(0x2e62b9459c80bc1f88594,25,59),(0xcc8885cb6cc8636e93582,26,58),(0xec7498ab2ad414bc164d4,26,59),(0x308cf995c123c3ea47e88,29,33),(0xbe5afce0184e55fe4b6c,29,36),(0xd683b0a4a2f5e605923e,29,50),(0x82c9ff26715f3bff15a8,29,53),(0x1623e1e2c896bb33e8552,31,45),(0xaf16d82f4e35e91b5cbc4,31,57),(0x3d198d57c333a17bfb5aa,32,43),(0x2bb9a7425d41d411d705c,32,57),(0x11f6b02e27aa441e85da2,32,58),(0x3531fa20fd7e2a9e21900,33,36),(0x70e1f504e75d32e989f2,33,40),(0x17d8be96037791bcf46a6,33,57),(0x148720e6df49b5504a21e,33,58),(0x9034080100ab1b5ef8870,33,59),(0x14ea0f843e03d3c04ab97,38,59),(0xb438ce1c3baa10b058fd,39,45),(0x18d10fa5e45f5e0066778,40,48),(0x8041476c179b4b65a018,40,52),(0x31daed01c6bd3abe172f,40,55),(0x208411ed6229c986a120,41,47),(0xc1251ba4a7f465bd01e1,41,48),(0x1575b9f53d2fdbf320a,42,43),(0xe5cca9c257cbe660b246,42,57),(0x14c7d361a1e3cc41ea74dd,43,43),(0x3a3754e63ea268c004c16,44,45),(0xc80084d01b61ed4caa71,46,52),(0x11cced796d52f9058e8178,47,47),(0x1e19261e46a8ccaef95692,47,50),(0x2ec2bed6c8ddad6f0939f,47,52),(0x26a33f7aacbfa74e03a49,50,52),(0x1cbf5a586a39d55c3f06d3,52,52),(0x212fe33e044641b1cb5b60,53,59),(0x4a6f23dc034d9d9584b74,54,56),(0xd33d4aae294eac83737b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5252

namespace W113Vega13.C00.N5254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,41062,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,42086,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2519d,0x120111100,[.raw 2 0x3fdf55f 14 0x13a0135012d022408012c020c04]⟩,⟨2,0x370f6,0x1001010200110,[.raw 2 0x1f77fd7 25 0x133020f380a32052f052d01280a230621021d04121e001e15]⟩,⟨2,58385,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020131020c020306]⟩,⟨2,77762,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340203040131020c04]⟩,⟨2,37017,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c040131020304]⟩,⟨2,22405,0x1000120110100,[.raw 2 0x1fdf5df 10 0x135022404012c020304]⟩,⟨2,25708,0x1010200110,[.raw 2 0x3f77fd7 29 0x136020531142f0f2d032850246e231021081d02160a126e0c14005f19]⟩,⟨2,5082,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020a3b0539053519301e24061d0213020e140c1913]⟩,⟨2,20366,0x112101000110,[.raw 2 0x35ddfd7 10 0x1370133012d06013002]⟩,⟨2,9286,0x1110101200110,[.raw 2 0x15ddfd7 30 0x2d380534232d052b012a0a240a20021d0a130612040e018c0c4119013a02]⟩,⟨2,28420,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013502]⟩,⟨2,52708,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,35628,0x1001010110200,[.raw 2 0x1f775ff 8 0x13502012d020004]⟩,⟨2,29050,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134020c020306]⟩,⟨2,4413,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c040134020304]⟩,⟨2,10566,0x1110010201111,[.raw 2 0x15f7f55 12 0x1310222020c020308013402]⟩,⟨2,40991,0x121101010001,[.raw 2 0x375ddfd 10 0x137020138020c020306]⟩,⟨2,79790,0x2010100110,[.raw 2 0x3ff77d7 10 0x136020137020c020306]⟩,⟨2,1784,0x11011200011,[.raw 2 0x3d75ff5 23 0x13a01380134022f022e012d032c06000311012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5254.length) := [(794,0,0),(1830,0,1),(2150,0,2),(1749,0,3),(1633,0,4),(2135,0,5),(1735,0,6),(1587,0,7),(1702,0,8),(1898,0,9),(1196,0,10),(2000,0,11),(1826,0,12),(0x1d8176,0,57),(788,1,1),(1948,1,2),(1873,1,3),(1943,1,4),(1975,1,5),(1553,1,6),(1721,1,7),(2178,1,8),(1402,1,9),(1764,1,10),(1770,1,11),(1790,1,12),(1202,2,2),(1653,2,3),(1267,2,4),(1595,2,5),(1571,2,6),(2579,2,7),(1359,2,8),(1571,2,9),(886,2,10),(2664,2,11),(1824,2,12),(0x96b67,2,36),(0x26d5e,2,45),(891,3,3),(1774,3,4),(1766,3,5),(1938,3,6),(1726,3,7),(1678,3,8),(2008,3,9),(1877,3,10),(1749,3,11),(1793,3,12),(0x8975b,3,43),(957,4,4),(1618,4,5),(2220,4,6),(1558,4,7),(1609,4,8),(2355,4,9),(2439,4,10),(1367,4,11),(1793,4,12),(645,5,5),(1950,5,6),(2400,5,7),(1512,5,8),(1898,5,9),(2023,5,10),(2017,5,11),(1771,5,12),(809,6,6),(1472,6,7),(2335,6,8),(1423,6,9),(2339,6,10),(1271,6,11),(1777,6,12),(747,7,7),(1736,7,8),(1702,7,9),(695,7,10),(2209,7,11),(1855,7,12),(605,8,8),(2649,8,9),(2042,8,10),(1650,8,11),(1804,8,12),(514,9,9),(2510,9,10),(1282,9,11),(1808,9,12),(1516,10,10),(510,10,11),(1776,10,12),(1318,11,11),(1788,11,12),(0x5d5fe,11,45),(910,12,12),(0x2d326,12,17),(98266,12,24),(0x86e83,12,47),(0xaf06c,12,52),(0x13b768,12,53),(0x31a99,14,36),(38304,14,57),(0x2beea,15,45),(54965,15,48),(24029,16,47),(0xb7eb8,17,36),(0x67c58,18,48),(0x1ed69,18,50),(42995,19,45),(63171,23,45),(0x3f534,24,36),(4581,24,45),(0x41ed4,24,46),(0x9ae51,24,48),(0x98289,24,56),(6297,28,58),(32883,29,47),(0x47d12,29,48),(14144,29,50),(0x1d2ba,29,52),(0x47978,29,53),(0x40329,31,36),(0x1b7d5,31,57),(61899,32,48),(0x548f1,33,36),(88868,33,43),(0x2ce76,33,48),(0x2ef38,33,57),(0x1c689,33,59),(0x5db02,34,47),(0x201ed8,34,53),(25890,36,43),(0x9ecc5,36,45),(0x4d33a,36,47),(0x117c5d,36,53),(0x36966,36,57),(12395,40,47),(18755,40,55),(27749,40,58),(0x6bd84,43,45),(93145,43,50),(0x696a9,43,52),(0x29a32,45,49),(0x31283,46,59),(0x28a37,47,48),(0x167573,47,50),(0x5c7d8,47,59),(0x49c5b,50,52),(0x11125d,50,55),(0x7ed9f,50,58),(0xc9a7a,50,59),(58062,52,52),(0x1b7aa,52,59),(96481,55,56),(0x387a4,55,57),(0x87f66,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x289b2,![1,-4,0,0,-2,2,1,0,-1,0,2,1,0]),(574,![26,0,-12,3,1,-28,-6,40,6,-22,26,5,0]),(744,![9,2,27,-3,-17,2,-13,19,-9,-13,-40,31,0]),(2082,![1,20,-12,-8,-18,-19,26,13,-36,40,0,9,0])]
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
theorem conclusion : AffineWireTree.Solves t5254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5254

namespace W113Vega13.C00.N5255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x3c742c57f6b6887c6dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16391aa330010957200,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340203040131020c04]⟩,⟨2,0xc7bc383e0952243c3c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134020c020306013102]⟩,⟨2,0x1ca7917dfc214fe1cfa,0x1102110000,[.raw 2 0x3f5f5ff 10 0x134020131020c020306]⟩,⟨2,0x5d6a319c89569f4106,0x120111100,[.raw 2 0x3fdf55f 14 0x13a0135012d022408012c020c04]⟩,⟨2,0x15d02ae29f67220c69a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x1f3837d08e7801d570a,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020306]⟩,⟨2,0xcff169881176d08e72,0x1001010100120,[.raw 2 0x1f777df 21 0x133020a3b053a05320a240221021f041d02141411]⟩,⟨2,0xfe1cdc084b0f1770d6,0x110101010021,[.raw 2 0x35dddfd 21 0xa3b05390531052b1424081d0219190f0133020304]⟩,⟨2,0x204a6ba0b271ddb47a2,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3b053a05320a240221021f041d02141411013302]⟩,⟨2,0x3b85b24eeb900e7353e,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134020c020306]⟩,⟨2,0x207ba5a49bf533e8b3c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x39839c1a47f3e76245c,0x1001010200110,[.raw 2 0x1f77fd7 35 0x1330201963b323a01af390390383232193101290e2801aa210a1f281c01d21204f119]⟩,⟨2,0xf425f0cfd0d5b84d1c,0x110101020011,[.raw 2 0x35ddff5 21 0xa3b05390531052b1424081d0219190f0135020304]⟩,⟨2,0x56c8bbe1319eb2aee2,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013401310130020c08]⟩,⟨2,0x63252d1e1a233db8ea,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02053b053814331430052b1424061d0219020d0a001915]⟩,⟨2,0x14c6f500f78dc2f642,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1390203040f3b0a360535052b1423021d021908130412040e2315]⟩,⟨2,0x45f6d37b9891dfea0ba,0x20110101100,[.raw 2 0x3fd775f 12 0x139020304013b0137013306]⟩,⟨2,0x240dcd2664510f1e6da,0x1000110121100,[.raw 2 0x1fd775f 14 0x1350224020306013b0137013606]⟩,⟨2,0x31bbea93851d18ddd5c,0x1001010121100,[.raw 2 0x1f7775f 21 0x1350203040a3b05390531052b1424081d0219190f]⟩,⟨2,0xc9d24686312449a974,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1340200040138020c020b020308]⟩,⟨2,0x1844571ae4739c5a0ea,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x134020c0200060138020b020306]⟩,⟨2,0xfdd8861f8cab9770da,0x110101020110,[.raw 2 0x35ddfd7 31 0x1e3b0f3864350a3414315a2d0a2b6424042102201c1d0213040d691b013002]⟩,⟨2,0x877e8359be6533dcce,0x112101000110,[.raw 2 0x35ddfd7 10 0x1370133012d06013002]⟩,⟨2,0x31a9798201d72516f88,0x100101211000,[.raw 2 0x37ddd7f 27 0x132020f3905380535052f021d021a0c160613060e020d0a002817]⟩,⟨2,0x17b8a7f27a32f865406,0x1001010110021,[.raw 2 0x1f775fd 25 0x53b053814331430052b1424061d0219020d0a001915012d02]⟩,⟨2,0x6683a310843972d8c,0x1001010121001,[.raw 2 0x1f7777d 31 0x130021e3b0f3864350a3414315a2d0a2b6424042102201c1d0213040d691b]⟩,⟨2,0x11a522d676e79771e54,0x1002010111001,[.raw 2 0x1ff757d 10 0x1300201370133012d06]⟩,⟨2,0xd50eafc84a1f60a752,0x121001010011,[.raw 2 0x377ddf5 14 0x13b01370136060139020c020306]⟩,⟨2,0x53dbc606cc98d74a0a,0x1011010200111,[.raw 2 0x1d77fd5 27 0xf3905380535052f021d021a0c160613060e020d0a002817013202]⟩,⟨2,0x28f2fc367b2696ca90,0x101101210001,[.raw 2 0x375ddfd 27 0x53a05390a37053605340a31052b0413061219130138020c020306]⟩,⟨2,0x1ad5b409e25bf889124,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013502]⟩,⟨2,0x1bd93a0187f1f298e96,0x121101010001,[.raw 2 0x375ddfd 10 0x137020138020c020306]⟩,⟨2,0x18ae664b4bbaff71ec,0x112101010001,[.raw 2 0x35dddfd 8 0x137020133020304]⟩,⟨2,0x15d00ad78bf598f494,0x1110010200110,[.raw 2 0x15f7fd7 14 0x138020c020b0601340203020006]⟩,⟨2,0x5212cc7a3257d7b68c,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5255.length) := [(0x198118849eb68d955c8,3,40),(0x43e44e036f4e2290d24,13,14),(0x19deb14e081cf4beccc,14,14),(0x85c436b3792bb8e5bc,14,16),(0x50830818d21f9555cd8,14,31),(0x785210158e7d80ce26c,16,43),(0xa038234aa1be12561b8,16,47),(0x4a27a2b7aef18e9dbc,17,43),(0x26d1d8cabf8a0460be,18,38),(0x7c2aa115e687912cc06,18,47),(0x69b7b66ea2813676ec6,18,50),(0x1740920ab6703253738c,18,52),(0xded6a949d9205b5f6ba,18,53),(0x8d355a9ea9db2194f72,18,59),(0x29a966b1e6f0143c9b6,20,50),(0xf4f0622b236aff00f4,20,56),(0x446dc66926c324d2434,20,59),(0x31d7fbf7fccc9084998,21,36),(0x18102f3a23afd178f9c,21,54),(0x5fc6d3cc659d01d6a9a,21,57),(0xc661d367311e93584bc,22,36),(0x24a0ab023115ff1136,22,50),(0x513c1664f0f2ddfcdfe,22,56),(0xaf82a4ac22c2f93b94,22,57),(0x4eaeb74ef196e4bc0d2,23,57),(0x2eeeed211be48345bb4,24,46),(0x3aae044dc38506bce92,24,48),(0x13e20e7c98d48cd858e0,24,56),(0x6fe856d8de08909174a,24,59),(0x3ddc1d970eba080679e,26,43),(0xa750a2e04bdc2ca7560,26,48),(0x1b3edf1109e397ce882,27,59),(0x34c5d1aad8fe3d1d34a,29,49),(0x186a1e1785e52946f81a,29,52),(0x1599ffd782d5c1b64ae0,29,59),(0x859aca883e3c88cfa82,31,43),(0xc8818892dec196b63e,31,55),(0x1a8ef59ecea675e4e800,32,36),(0x63912c779f4a8f519e8,32,43),(0x90f3257ef102183fc8,32,54),(0x41f821b4ad9f1253dd0,32,57),(0x1130d17bba0840c5fe68,33,36),(0x1a9106a1450241c1dbe,36,38),(0xaf2f21f99a278005f8,39,45),(0x7433faa55f65ed2ac6,39,54),(0x12fcdc9b4293f7003e5,40,45),(0x2d85a68bef016e844b,40,55),(0x20cc55769833eed1029,40,58),(0xa706fa72922372e3b,42,43),(0xb13fe82b7f27996dcc3,43,43),(0x800ecc5afc32638923b,52,54),(0xe39a24292602974aeb2,52,57),(0x15b95b405c875205fbef,54,54),(0xa9bf6bc22eea18f6126,54,56),(0xc173eff3cdaced17a67,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5255

namespace W113Vega13.C00.N5256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x48be890a0303e74d3da66adcf03ee,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10513c47ad9c5530b57653de097e70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e8ab9126b3e0ff3087bfe54fce60,0x1001010100120,[.raw 2 0x1f777df 8 0x133020135020404]⟩,⟨2,0x35187ce56b52e27660bdfeadad546,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa94d5d250b58bb511c98ebf1531c6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x971846332852d0e11cbd0e9d2dab4,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013302]⟩,⟨2,0x4ac851fbfa1e348760777feaf3196,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc75438c787e10001d7667a67f796,0x110101211001,[.raw 2 0x35ddd7d 29 0x143505310530052f052b0128142202210c20021d06191e002d19013302]⟩,⟨2,0xcec2644a501c9a24000d994c643c,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013401310130020c08]⟩,⟨2,0x2167ef32abffb76c3836dab36c6dc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0xdf6513258a0b840aaa4978891ba6,0x1011011200011,[.raw 2 0x1d75ff5 27 0xa3505340a300a2f0a2e0f2c0a240a220815020d0a0c1e17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5256.length) := [(0x2abb5656e4078b221ae3c8d560f5a4,3,29),(0x28b2276ad7414f1d3ee3083d943d48,4,53),(0x8b65e89ba12c07a3cdd4b4e0900d0,10,53),(0x5e9ec062f68e5c2562674cd5ad9284,12,13),(0x2edcbb83645b5b62a17664479f4d50,12,24),(0x3aa7a3e08d10185f5cb53efbc234b4,12,33),(0xacafd4ba063cacccc8e2ee6bb91ab0,12,48),(0x68c8c2c543b1aa5030f7179f4b8e4,13,29),(0x334ac8d2fbfcdf754e452833ecd0,13,33),(0x34ee057c27d884445ea2cf4a423ea6,13,53),(0x1cdc04e8405b1fe29e598233680,14,14),(0x27914317a4b222698215f2154bfda8,14,36),(0x35557682608fcad10b5f2ca61c2a8,14,49),(0x20d7b877ff543fc30d0e9f4bc5628e,14,51),(0x15f9df00762d76e299841a3ec0a82,15,48),(0x36d4733d09973a5a0d5aef989b1c,16,24),(0xc622737e058657a4de99a0ea64878,16,45),(0xdf9ef14cd1d71f330bb001fc78f8,22,22),(0x2a4556f5b67ce66c9ecc3639c9960,22,34),(0xb9a33a1c4f010d8bf89e2e1af3170,22,36),(0x49d507dd565c2d0c8b030ac0945c,22,40),(0x128331a0142fce54e28c156d9244a,22,47),(0x160016ce1d61b033648aca4d875f78,22,49),(0x7817e715694a22c289192a6715cf8,23,47),(0x411044416197d10e489bb75e6f2be8,24,34),(0x481a4f5871e3ef27f142071692134c,24,35),(0x1f97cb4521c037668901b94371a16,24,40),(0x81d87638117fbac815f51576323da,24,46),(0x48073826a0dfe49556bcc27d07048,24,48),(0x2a0ef9f17aae14adc7e560f569c18a,24,53),(0x114b3eef4dbefa962a67abe97b414e,25,52),(0xf2877dd38329a375834e9b4b176a2,26,43),(0x51917e6638877653b5449ae2a8070,29,33),(0x2bfb72296c98acc42c7d1cc6503ae6,29,48),(0x6a9442d961537e08cad300f99f076,29,49),(0x1927fe53c2531657ffdbf756ca4bea,29,50),(0x89fda2309f2e3ec710e8bddd7ca34,29,52),(0xd9dbb006d0004f6c49469cf987ae,29,53),(0x30635d6205fae8fab6f4394f37fe4,32,52),(0x77f8fdbd5c1b3ce4bf69bc57ab9c6,32,53),(0xb35a2a01de0cb540d4a51b4fd4fc,33,40),(0x50159495ad69263f84fd3f6f88af8,33,51),(0x1d1bc737456479e02afb8762ded64,33,52),(0x43473fcd1c78a5ea7d822c69c99058,34,49),(0x13e33ab4f3b9319c25f7e13917b2c4,34,52),(0x43ce6893ad4d60ad60a4ad8767b0dc,36,43),(0x4feafab5d51cb88414d50c10208468,36,45),(0x377bc6954c202cdc1ef753d38b2b96,36,47),(0xf67bbace1985da14fdb77dea5ac06,36,52),(0x4cf09630a1fed05d7dd47764bffd,39,47),(0x3abffec9f8b1e61f4158aca92d2e,40,48),(0x2558fbb6ace952d30776d3b54f134,40,49),(0xc727695cba80a5d46262fbe7df88,41,52),(0x85ae5ceab570a710b061746be2d1,42,47),(0x17aa5e6887685da511ba2079120f0,42,52),(0x3a351cf42d272da8bd0b66d971d01e,43,46),(0x48e4a74fcc563bf170212cc737fd0d,43,47),(0x33aac6e069483fc3fc2e8d272f9a53,43,48),(0x2175bbe636ae410f4ba932415996f7,43,50),(0x83ea85b22cd6d742e22f88ecf1e0f,43,52),(0x1656e1aa74fa6f16ec43ccfcffd0e7,43,53),(0x130b2aa074f87031b9c555bb55523e,45,45),(0x626e876e5f5e18dc50a68fc4c99f4,45,47),(0x392b8e777acba0d39f0314941d91bd,45,50),(0x164bb176e4b24b0ea8310f48243389,47,47),(0x20a811df3a4716b195b128108503a9,47,50),(0x27e671f16d4ac3ed1aa27ee4db0c1d,47,51),(0x18349ef4d913b54abf6a98dd1eb82f,47,52),(0x51d526e99ca2ec0f6ea2a6e867047c,47,53),(0xaa56730055cb24c7a0d5b2a226d98,48,51),(0xa4d2fb7d089cda3eed32fa945b794,49,52),(0x2b42aaa4d342cee7b84880708617d2,49,53),(0x4a8307b7382acc04f6df3b51c729a,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24be27389003468a23f4e5fdd20b2,![2,-4,4,-4,0,0,1,-2,-1,1,-1,2,3]),(0x28ca32632743682e0e71e3312cce,![14,-3,-7,-5,6,-40,7,23,22,26,2,5,-10]),(0x1046bd7a444255a02c9bb5e08b2e,![40,-31,-37,29,32,16,-22,12,-20,8,-8,-8,17]),(0x3edb2063fcecb836963b821e2ad4e,![1,-1,0,1,1,0,0,-2,1,-3,0,4,-4]),(0x4350d8fd525ea3e756db95929e6,![32,1,37,-40,22,6,-14,-31,-16,-1,-33,10,22]),(0x1902f9fe7feb762228ec6c6dd1e,![20,-23,-11,-22,37,-40,14,18,17,6,32,-2,19]),(0x9aa8c77b1607f7be806d30b37edca,![0,0,1,0,1,-1,1,-3,2,-4,1,4,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5256

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5256 : AffineWireTree.Solves t5256 goal := N5256.conclusion
theorem solve5255 : AffineWireTree.Solves t5255 goal := N5255.conclusion
theorem solve5254 : AffineWireTree.Solves t5254 goal := N5254.conclusion
theorem solve5253 : AffineWireTree.Solves t5253 goal := AffineWireTree.combine t5253 l5253 goal solve5254 solve5255
theorem solve5252 : AffineWireTree.Solves t5252 goal := N5252.conclusion
theorem solve5251 : AffineWireTree.Solves t5251 goal := N5251.conclusion
theorem solve5250 : AffineWireTree.Solves t5250 goal := AffineWireTree.combine t5250 l5250 goal solve5251 solve5252
theorem solve5249 : AffineWireTree.Solves t5249 goal := AffineWireTree.combine t5249 l5249 goal solve5250 solve5253
theorem solve5248 : AffineWireTree.Solves t5248 goal := N5248.conclusion
theorem solve5247 : AffineWireTree.Solves t5247 goal := AffineWireTree.combine t5247 l5247 goal solve5248 solve5249
theorem solve5246 : AffineWireTree.Solves t5246 goal := N5246.conclusion
theorem solve5245 : AffineWireTree.Solves t5245 goal := N5245.conclusion
theorem solve5244 : AffineWireTree.Solves t5244 goal := AffineWireTree.combine t5244 l5244 goal solve5245 solve5246
theorem solve5243 : AffineWireTree.Solves t5243 goal := AffineWireTree.combine t5243 l5243 goal solve5244 solve5247
theorem solve5242 : AffineWireTree.Solves t5242 goal := N5242.conclusion
theorem solve5241 : AffineWireTree.Solves t5241 goal := N5241.conclusion
theorem solve5240 : AffineWireTree.Solves t5240 goal := AffineWireTree.combine t5240 l5240 goal solve5241 solve5242
theorem solve5239 : AffineWireTree.Solves t5239 goal := N5239.conclusion
theorem solve5238 : AffineWireTree.Solves t5238 goal := AffineWireTree.combine t5238 l5238 goal solve5239 solve5240
theorem solve5237 : AffineWireTree.Solves t5237 goal := N5237.conclusion
theorem solve5236 : AffineWireTree.Solves t5236 goal := N5236.conclusion
theorem solve5235 : AffineWireTree.Solves t5235 goal := AffineWireTree.combine t5235 l5235 goal solve5236 solve5237
theorem solve5234 : AffineWireTree.Solves t5234 goal := AffineWireTree.combine t5234 l5234 goal solve5235 solve5238
theorem solve5233 : AffineWireTree.Solves t5233 goal := AffineWireTree.combine t5233 l5233 goal solve5234 solve5243
theorem solve5232 : AffineWireTree.Solves t5232 goal := N5232.conclusion
theorem solve5231 : AffineWireTree.Solves t5231 goal := N5231.conclusion
theorem solve5230 : AffineWireTree.Solves t5230 goal := N5230.conclusion
theorem solve5229 : AffineWireTree.Solves t5229 goal := AffineWireTree.combine t5229 l5229 goal solve5230 solve5231
theorem solve5228 : AffineWireTree.Solves t5228 goal := N5228.conclusion
theorem solve5227 : AffineWireTree.Solves t5227 goal := AffineWireTree.combine t5227 l5227 goal solve5228 solve5229
theorem solve5226 : AffineWireTree.Solves t5226 goal := N5226.conclusion
theorem solve5225 : AffineWireTree.Solves t5225 goal := AffineWireTree.combine t5225 l5225 goal solve5226 solve5227
theorem solve5224 : AffineWireTree.Solves t5224 goal := N5224.conclusion
theorem solve5223 : AffineWireTree.Solves t5223 goal := N5223.conclusion
theorem solve5222 : AffineWireTree.Solves t5222 goal := AffineWireTree.combine t5222 l5222 goal solve5223 solve5224
theorem solve5221 : AffineWireTree.Solves t5221 goal := AffineWireTree.combine t5221 l5221 goal solve5222 solve5225
theorem solve5220 : AffineWireTree.Solves t5220 goal := AffineWireTree.combine t5220 l5220 goal solve5221 solve5232
theorem solve5219 : AffineWireTree.Solves t5219 goal := AffineWireTree.combine t5219 l5219 goal solve5220 solve5233
theorem solve5218 : AffineWireTree.Solves t5218 goal := AffineWireTree.combine t5218 l5218 goal solve5219 solve5256
theorem solve5217 : AffineWireTree.Solves t5217 goal := N5217.conclusion
theorem solve5216 : AffineWireTree.Solves t5216 goal := N5216.conclusion
theorem solve5215 : AffineWireTree.Solves t5215 goal := N5215.conclusion
theorem solve5214 : AffineWireTree.Solves t5214 goal := AffineWireTree.combine t5214 l5214 goal solve5215 solve5216
theorem solve5213 : AffineWireTree.Solves t5213 goal := N5213.conclusion
theorem solve5212 : AffineWireTree.Solves t5212 goal := AffineWireTree.combine t5212 l5212 goal solve5213 solve5214
theorem solve5211 : AffineWireTree.Solves t5211 goal := AffineWireTree.combine t5211 l5211 goal solve5212 solve5217
theorem solve5210 : AffineWireTree.Solves t5210 goal := N5210.conclusion
theorem solve5209 : AffineWireTree.Solves t5209 goal := AffineWireTree.combine t5209 l5209 goal solve5210 solve5211
theorem solve5208 : AffineWireTree.Solves t5208 goal := N5208.conclusion
theorem solve5207 : AffineWireTree.Solves t5207 goal := N5207.conclusion
theorem solve5206 : AffineWireTree.Solves t5206 goal := AffineWireTree.combine t5206 l5206 goal solve5207 solve5208
theorem solve5205 : AffineWireTree.Solves t5205 goal := N5205.conclusion
theorem solve5204 : AffineWireTree.Solves t5204 goal := AffineWireTree.combine t5204 l5204 goal solve5205 solve5206
theorem solve5203 : AffineWireTree.Solves t5203 goal := N5203.conclusion
theorem solve5202 : AffineWireTree.Solves t5202 goal := AffineWireTree.combine t5202 l5202 goal solve5203 solve5204
theorem solve5201 : AffineWireTree.Solves t5201 goal := AffineWireTree.combine t5201 l5201 goal solve5202 solve5209
theorem solve5200 : AffineWireTree.Solves t5200 goal := N5200.conclusion
theorem solve5199 : AffineWireTree.Solves t5199 goal := N5199.conclusion
theorem solve5198 : AffineWireTree.Solves t5198 goal := N5198.conclusion
theorem solve5197 : AffineWireTree.Solves t5197 goal := AffineWireTree.combine t5197 l5197 goal solve5198 solve5199
theorem solve5196 : AffineWireTree.Solves t5196 goal := AffineWireTree.combine t5196 l5196 goal solve5197 solve5200
theorem solve5195 : AffineWireTree.Solves t5195 goal := N5195.conclusion
theorem solve5194 : AffineWireTree.Solves t5194 goal := N5194.conclusion
theorem solve5193 : AffineWireTree.Solves t5193 goal := N5193.conclusion
theorem solve5192 : AffineWireTree.Solves t5192 goal := AffineWireTree.combine t5192 l5192 goal solve5193 solve5194
theorem solve5191 : AffineWireTree.Solves t5191 goal := N5191.conclusion
theorem solve5190 : AffineWireTree.Solves t5190 goal := AffineWireTree.combine t5190 l5190 goal solve5191 solve5192
theorem solve5189 : AffineWireTree.Solves t5189 goal := N5189.conclusion
theorem solve5188 : AffineWireTree.Solves t5188 goal := AffineWireTree.combine t5188 l5188 goal solve5189 solve5190
theorem solve5187 : AffineWireTree.Solves t5187 goal := AffineWireTree.combine t5187 l5187 goal solve5188 solve5195
theorem solve5186 : AffineWireTree.Solves t5186 goal := AffineWireTree.combine t5186 l5186 goal solve5187 solve5196
theorem solve5185 : AffineWireTree.Solves t5185 goal := N5185.conclusion
theorem solve5184 : AffineWireTree.Solves t5184 goal := N5184.conclusion
theorem solve5183 : AffineWireTree.Solves t5183 goal := AffineWireTree.combine t5183 l5183 goal solve5184 solve5185
theorem solve5182 : AffineWireTree.Solves t5182 goal := N5182.conclusion
theorem solve5181 : AffineWireTree.Solves t5181 goal := N5181.conclusion
theorem solve5180 : AffineWireTree.Solves t5180 goal := N5180.conclusion
theorem solve5179 : AffineWireTree.Solves t5179 goal := AffineWireTree.combine t5179 l5179 goal solve5180 solve5181
theorem solve5178 : AffineWireTree.Solves t5178 goal := AffineWireTree.combine t5178 l5178 goal solve5179 solve5182
theorem solve5177 : AffineWireTree.Solves t5177 goal := AffineWireTree.combine t5177 l5177 goal solve5178 solve5183
theorem solve5176 : AffineWireTree.Solves t5176 goal := AffineWireTree.combine t5176 l5176 goal solve5177 solve5186
theorem solve5175 : AffineWireTree.Solves t5175 goal := AffineWireTree.combine t5175 l5175 goal solve5176 solve5201
theorem solve5174 : AffineWireTree.Solves t5174 goal := N5174.conclusion
theorem solve5173 : AffineWireTree.Solves t5173 goal := N5173.conclusion
theorem solve5172 : AffineWireTree.Solves t5172 goal := N5172.conclusion
theorem solve5171 : AffineWireTree.Solves t5171 goal := AffineWireTree.combine t5171 l5171 goal solve5172 solve5173
theorem solve5170 : AffineWireTree.Solves t5170 goal := N5170.conclusion
theorem solve5169 : AffineWireTree.Solves t5169 goal := AffineWireTree.combine t5169 l5169 goal solve5170 solve5171
theorem solve5168 : AffineWireTree.Solves t5168 goal := AffineWireTree.combine t5168 l5168 goal solve5169 solve5174
theorem solve5167 : AffineWireTree.Solves t5167 goal := N5167.conclusion
theorem solve5166 : AffineWireTree.Solves t5166 goal := N5166.conclusion
theorem solve5165 : AffineWireTree.Solves t5165 goal := AffineWireTree.combine t5165 l5165 goal solve5166 solve5167
theorem solve5164 : AffineWireTree.Solves t5164 goal := AffineWireTree.combine t5164 l5164 goal solve5165 solve5168
theorem solve5163 : AffineWireTree.Solves t5163 goal := N5163.conclusion
theorem solve5162 : AffineWireTree.Solves t5162 goal := AffineWireTree.combine t5162 l5162 goal solve5163 solve5164
theorem solve5161 : AffineWireTree.Solves t5161 goal := N5161.conclusion
theorem solve5160 : AffineWireTree.Solves t5160 goal := AffineWireTree.combine t5160 l5160 goal solve5161 solve5162
theorem solve5159 : AffineWireTree.Solves t5159 goal := AffineWireTree.combine t5159 l5159 goal solve5160 solve5175
theorem solve5158 : AffineWireTree.Solves t5158 goal := AffineWireTree.combine t5158 l5158 goal solve5159 solve5218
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v4451 : Valid t4451 x := by
      refine push_valid 38 t4450 ⟨l4450, false⟩ x v4450 ?_
      change 0 ≤ evalLinear l4450 x
      rw [e4450]
      exact hpos 5436 (by decide)
    have e4451 : evalLinear l4451 x = signedMass w 3398 := eval_mask w 3398 l4451 (by decide +kernel)
    have v5081 : Valid t5081 x := by
      refine push_valid 38 t4451 ⟨negLinear l4451, true⟩ x v4451 ?_
      change 0 < evalLinear (negLinear l4451) x
      rw [evalLinear_neg, e4451]
      exact neg_pos.mpr (hneg 3398 (by decide))
    have e5081 : evalLinear l5081 x = signedMass w 4920 := eval_mask w 4920 l5081 (by decide +kernel)
    have v5093 : Valid t5093 x := by
      refine push_valid 38 t5081 ⟨negLinear l5081, true⟩ x v5081 ?_
      change 0 < evalLinear (negLinear l5081) x
      rw [evalLinear_neg, e5081]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e5093 : evalLinear l5093 x = signedMass w 5767 := eval_mask w 5767 l5093 (by decide +kernel)
    have v5157 : Valid t5157 x := by
      refine push_valid 38 t5093 ⟨negLinear l5093, true⟩ x v5093 ?_
      change 0 < evalLinear (negLinear l5093) x
      rw [evalLinear_neg, e5093]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e5157 : evalLinear l5157 x = signedMass w 4774 := eval_mask w 4774 l5157 (by decide +kernel)
    have v5158 : Valid t5158 x := by
      refine push_valid 38 t5157 ⟨l5157, false⟩ x v5157 ?_
      change 0 ≤ evalLinear l5157 x
      rw [e5157]
      exact hpos 4774 (by decide)
    exact solve5158 x (fun j => hw.nonneg _) (weights_mass w hw) v5158
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
