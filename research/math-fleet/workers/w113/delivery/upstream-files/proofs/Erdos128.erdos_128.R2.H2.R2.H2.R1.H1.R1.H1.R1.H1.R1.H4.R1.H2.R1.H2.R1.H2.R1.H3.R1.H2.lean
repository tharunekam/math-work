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
def t5257 := AffineClosure.negative t5157 l5157
def l5257 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t5258 := AffineClosure.positive t5257 l5257
def l5258 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5259 := AffineClosure.positive t5258 l5258
def l5259 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5260 := AffineClosure.positive t5259 l5259
def l5260 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5261 := AffineClosure.positive t5260 l5260
def t5262 := AffineClosure.negative t5260 l5260
def t5263 := AffineClosure.negative t5259 l5259
def t5264 := AffineClosure.negative t5258 l5258
def l5264 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5265 := AffineClosure.positive t5264 l5264
def t5266 := AffineClosure.negative t5264 l5264
def l5266 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5267 := AffineClosure.positive t5266 l5266
def t5268 := AffineClosure.negative t5266 l5266
def l5268 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t5269 := AffineClosure.positive t5268 l5268
def t5270 := AffineClosure.negative t5268 l5268
def l5270 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t5271 := AffineClosure.positive t5270 l5270
def l5271 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5272 := AffineClosure.positive t5271 l5271
def t5273 := AffineClosure.negative t5271 l5271
def t5274 := AffineClosure.negative t5270 l5270
def t5275 := AffineClosure.negative t5257 l5257
def l5275 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5276 := AffineClosure.positive t5275 l5275
def l5276 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5277 := AffineClosure.positive t5276 l5276
def l5277 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5278 := AffineClosure.positive t5277 l5277
def t5279 := AffineClosure.negative t5277 l5277
def t5280 := AffineClosure.negative t5276 l5276
def l5280 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5281 := AffineClosure.positive t5280 l5280
def t5282 := AffineClosure.negative t5280 l5280
def l5282 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5283 := AffineClosure.positive t5282 l5282
def t5284 := AffineClosure.negative t5282 l5282
def l5284 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5285 := AffineClosure.positive t5284 l5284
def l5285 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t5286 := AffineClosure.positive t5285 l5285
def t5287 := AffineClosure.negative t5285 l5285
def t5288 := AffineClosure.negative t5284 l5284
def t5289 := AffineClosure.negative t5275 l5275
def l5289 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5290 := AffineClosure.positive t5289 l5289
def l5290 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5291 := AffineClosure.positive t5290 l5290
def t5292 := AffineClosure.negative t5290 l5290
def t5293 := AffineClosure.negative t5289 l5289
def l5293 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5294 := AffineClosure.positive t5293 l5293
def l5294 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5295 := AffineClosure.positive t5294 l5294
def t5296 := AffineClosure.negative t5294 l5294
def t5297 := AffineClosure.negative t5293 l5293
def l5297 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t5298 := AffineClosure.positive t5297 l5297
def t5299 := AffineClosure.negative t5297 l5297
def l5299 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t5300 := AffineClosure.positive t5299 l5299
def t5301 := AffineClosure.negative t5299 l5299
end W113Vega13.C00

namespace W113Vega13.C00.N5261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4d56e,0x110102010001,[.raw 2 0x35dfdfd 12 0x135020130012e012d020208]⟩,⟨2,0x40d7d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,38260,0x110102001110,[.raw 2 0x35dff57 12 0x12d0201350130012e020208]⟩,⟨2,0x1ab59,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,65520,0x111001020011,[.raw 2 0x357dff5 8 0x137020136020c04]⟩,⟨2,25566,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020c04012c02]⟩,⟨2,0x2018f,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,30466,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,10084,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,6852,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110135012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5261.length) := [(19445,0,0),(38899,0,1),(38792,0,2),(39090,0,3),(38970,0,4),(38907,0,5),(38927,0,6),(38778,0,7),(39007,0,8),(38793,0,9),(39102,0,10),(38774,0,11),(39224,0,12),(0xf1624,0,48),(19466,1,1),(38894,1,2),(39069,1,3),(38973,1,4),(38930,1,5),(38860,1,6),(38768,1,7),(38988,1,8),(38829,1,9),(39129,1,10),(38747,1,11),(39352,1,12),(0x4d97e,1,14),(0x3bbf1,1,55),(19550,2,2),(39462,2,3),(38723,2,4),(38734,2,5),(38678,2,6),(38952,2,7),(39041,2,8),(38714,2,9),(39753,2,10),(38313,2,11),(40344,2,12),(0x12aa25,2,34),(0x840d9,2,46),(19322,3,3),(38694,3,4),(38811,3,5),(38716,3,6),(39350,3,7),(38629,3,8),(39138,3,9),(38818,3,10),(39091,3,11),(38640,3,12),(0x1ccfa,3,19),(0x9a07d,3,22),(0x689d1,3,29),(0x1ece1e,3,36),(0x781ea,3,52),(19537,4,4),(39041,4,5),(39097,4,6),(38769,4,7),(38866,4,8),(39007,4,9),(38582,4,10),(39172,4,11),(38374,4,12),(0x1d0485,4,46),(19507,5,5),(39075,5,6),(38757,5,7),(38927,5,8),(38988,5,9),(38711,5,10),(39069,5,11),(38615,5,12),(19551,6,6),(38821,6,7),(38986,6,8),(38961,6,9),(38511,6,10),(39173,6,11),(38293,6,12),(19589,7,7),(39091,7,8),(38736,7,9),(39329,7,10),(38581,7,11),(39617,7,12),(19401,8,8),(39090,8,9),(38600,8,10),(39236,8,11),(38269,8,12),(19398,9,9),(39055,9,10),(38761,9,11),(39215,9,12),(19608,10,10),(38870,10,11),(39197,10,12),(19422,11,11),(39001,11,12),(0x201622,12,12),(77069,12,13),(0x20e735,12,43),(0x31a20e,12,48),(0x27bc9e,12,55),(0x85275,13,36),(0x691cd,13,52),(53171,14,16),(54474,14,20),(0x3915a,14,45),(0x29eb1,16,24),(78985,16,45),(69851,17,46),(0x49c4f,19,45),(32894,19,46),(0x665d2,20,46),(0x4f5a6,20,53),(0x2a4ae,22,24),(0x2ef1e,22,35),(0x217b8,22,43),(0x2284d,22,45),(0xa8259,22,47),(22773,24,31),(0xcc1b7,24,36),(6052,24,39),(0x392c7,24,43),(0x64eaa,24,46),(0xd3b4f,24,52),(0x430cf,24,53),(0x40d5e,25,46),(0x5fb4f,26,43),(0x40331,26,44),(0x2fea0,26,46),(0x3b55b,28,45),(83137,29,43),(0x44516,29,46),(0x34295,29,49),(0x345f0,30,45),(0x1a6cd,31,45),(0xfbf19,32,36),(0x2be69,32,46),(72724,33,45),(0x4c1231,34,35),(0xd7cb3,34,47),(0x19cdf,34,49),(0x2a5054,34,54),(0x1c66c0,34,55),(0x86813,35,45),(0x34faf0,35,52),(0x1f1f90,36,43),(0xaacc2,36,47),(0xe590b,36,50),(0x1497a7,36,55),(5186,38,52),(5237,42,45),(2062,42,48),(77221,43,43),(0x10f46a,43,46),(0x284110,43,47),(0x1375a1,43,52),(0x45e21,45,45),(74265,45,55),(0x18393c,46,47),(0xffa70,47,52),(0xa3a10,52,54),(0x12947b,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45560,![0,4,-2,2,3,-2,-1,2,-1,-2,-2,2,1]),(721,![6,21,8,-13,11,12,-4,-40,-13,6,4,1,10]),(1042,![13,13,35,-26,-10,-4,-10,20,-22,16,-17,21,-40]),(1037,![5,8,37,8,-19,-14,-22,20,-12,1,28,-15,40])]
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
theorem conclusion : AffineWireTree.Solves t5261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5261

namespace W113Vega13.C00.N5262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a3b9b43ad8406d8,0x110201010001,[.raw 2 0x35fddfd 25 0x1350219370a340f2e052d0a2b081d081a08140210040e2315]⟩,⟨2,0xb2168e975589f460,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17f18244ba342148,0x1001210101110,[.raw 2 0x1f77757 25 0x19370a340f2e052d0a2b081d081a08140210040e2315013502]⟩,⟨2,0x89a803918ec59698,0x110102010001,[.raw 2 0x35dfdfd 12 0x135020130012e012d020208]⟩,⟨2,0x2cef085d42da1f38,0x110201010011,[.raw 2 0x35fddf5 10 0x1350201040137020904]⟩,⟨2,0x44dec9e181e08af0,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370209040135020104]⟩,⟨2,0x58599d08b7f2c790,0x1000120101100,[.raw 2 0x1fdf75f 17 0x1370205360a2c0220021d021a040d0f0d]⟩,⟨2,0x607f63ce5cd285c8,0x110102001110,[.raw 2 0x35dff57 12 0x12d0201350130012e020208]⟩,⟨2,0x1964cb24dd381864,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x140f83614fe2ea88,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110135012e012b06]⟩,⟨2,0x17f1047d41004170,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134012f012e06]⟩,⟨2,0x5486e18fbc526510,0x111021000011,[.raw 2 0x357dff5 21 0x12c020f370536052f052b022102190218040d1411]⟩,⟨2,0x2091486af8205ab8,0x100101210000,[.raw 2 0x37dddff 26 0x135012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x3001c3cc4f3e40d4,0x1001012110001,[.raw 2 0x1f775fd 12 0x1350130012e020208012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5262.length) := [(0x873531ff5e23cd90,12,13),(0x74a0a327c75cbe00,13,14),(0x158939e4b5a2d900,13,18),(0xb6de484b31198fc0,13,26),(0x3bda8b392280a398,13,46),(0xc5c634e3361061b8,13,48),(0x2f760b843225be0,13,50),(0x8b983259f3a46980,13,52),(0x1a43efde3b6406ab0,13,55),(0xb6a7d480e631e00,14,14),(0x2fe208fa820082e0,14,16),(0x1552f210183a81f0,14,31),(0xca2aab93d70bd18,14,39),(0x13f1a30d4bf56990,14,44),(0x678d0c7ac0fd12e0,16,35),(0x322fadfbd8bdd260,17,29),(0x6b4114281f14638,17,52),(0x15125610b93752e0,18,24),(0x4498904d6f3b9840,18,26),(0x63c37364f90bdda0,18,47),(0x18a6b9869ffe27270,19,35),(0x28742194927ea38,19,45),(0x58010fbd21c657f0,22,22),(0x51dece31d9e00e40,22,24),(0xa24e1d9e23070380,22,45),(0x8830b5c70abb15d0,22,47),(0xeb238289194edd40,22,49),(0x8e142066a23445d8,22,51),(0x725bc95443eace30,22,54),(0xad97906547873548,22,55),(0x988baedb62169530,24,29),(0x5021ca15fb662b760,24,34),(0x64e774e21c6e660,24,39),(0x193d844ffa13e0c8,24,44),(0x29fa192871e289788,24,46),(0x315fe402cc099108,24,52),(0x3dc2dcc762d4e2c58,24,55),(0x54a429cbbd0bf480,25,29),(0x11c68a69b8becd1c0,25,35),(0x3500fcae5791a74,26,26),(0x9648584987f88308,26,43),(0x1c91649a84e3e564,26,45),(0xf52bef3fe9abc90,27,53),(0x2d3c91c0bd400708,28,53),(0xd40dc95f3cab918,28,54),(0x507250cf3499b7b0,29,43),(0x1237a50208997cdc0,29,46),(0x8e40f0874d3a59a0,29,53),(0xe93aa3b7d91fd7a0,30,35),(0x20c8de06d1060ee70,32,34),(0x9e9882073c34060,32,43),(0x79e8200d73fb3490,32,46),(0x67a318cccd143878,32,50),(0x1fd1873536594ea60,32,55),(0xb761028cf5412ec,33,33),(0x1880f25f76aa4bd78,33,43),(0x11ec2b27bc0501e98,33,45),(0x2f930d33d0576d30,35,41),(0x12f5d5f1d1020530,38,45),(0x278008b9b6fd208,38,48),(0x26ac404a41b5c07c,38,52),(0x11878bf4c79159e0,39,45),(0x78943e6d324c6cc,39,47),(0xeb1bb9060c5d746,40,53),(0x11facb7dfce649d8,41,45),(0x2e6c996a4691aee,42,45),(0x722ea4c873a694c,42,54),(0x2fe16298ff651998,44,54),(0x7b0867c5c13ea17b,48,48),(0x1fab5083e806e50,49,49),(0x66e80c4d52d8a6ad,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5262

namespace W113Vega13.C00.N5263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4164384aa1855678,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a3605350530052e052c021f02180210020e020d1415]⟩,⟨2,0x4eba93a9cead6cd0,0x110102010001,[.raw 2 0x35dfdfd 12 0x135020130012e012d020208]⟩,⟨2,0x17e98e332ba7e1ba,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x208b51aea0cbd2e2,0x110102001110,[.raw 2 0x35dff57 12 0x12d0201350130012e020208]⟩,⟨2,0x4ce455a74c4a2fc,0x1001010211001,[.raw 2 0x1f77d7d 14 0x130020135012e012d022202020a]⟩,⟨2,0x1a9fa88085ef0818,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x83b4f742c8360ac,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,0x164bea32baa31b44,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013602]⟩,⟨2,0x6503f5a5444afb8,0x1001012101110,[.raw 2 0x1f77757 12 0x130012e012d020208013502]⟩,⟨2,0x5912f8cd6831d18,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa3605350530052e052c021f02180210020e020d1415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5263.length) := [(0x5f5353868b8bf250,2,20),(0x24d979e502440764,2,46),(0x7596ef270a5ca94,3,22),(0x78c63fb7e1edb8,4,20),(0x1af6922384a321b30,4,34),(0x2eb1acd64d550a0e0,4,36),(0x26c15a87ba1e6c1a4,4,46),(0x9f40d1bd3b9b0f0,13,22),(0x228500449954e18,13,29),(0x3b264c14ec5f7950,13,34),(0x85166bded31b62c8,13,36),(0x96f32013a11ff57c,13,52),(0x220e93f7a8ee730c,13,54),(0xc46d58b2df08cd8,14,22),(0x12b16ece00abded8,14,34),(0xc613463f90d54e0,14,43),(0x6e4809c659e16b0,14,48),(0x234813256328ee3c,14,54),(0x1bd5edc0308f9178,15,54),(0x23c447244270c23c,16,24),(0x200f1c3b66e416f4,20,24),(0x7dfee13927bdc7e8,20,49),(0xb5be46d37faea5c,21,45),(0x1d568cfb35e02258,22,24),(0x244971ef767cde00,22,26),(0x3a1cc91658e531a0,22,32),(0x18391aa4dc7ec0d8,22,35),(0x1bd5edc0308f9178,22,43),(0x6c2dfcd4ef67b1ea,22,48),(0x99fe8359c186b64,22,49),(0x1357c07b98bea75a,23,45),(0x1023efd1d112e814c,24,34),(0x1596a3d5fded56f34,24,36),(0x13189841786f1f8,24,42),(0x11467b78633fd9f6,24,44),(0xc47d1f9b5d9d2a74,24,46),(0x39cc0f8cbb2f597e,24,48),(0xb23c3a245d37c76a,24,52),(0x3b95f885f1daee86,24,54),(0x86505caad7b49c8,25,29),(0x536c51fd5bae4970,26,35),(0xd2b9d6a4196956c4,26,43),(0x559d18f0df51396c,26,44),(0x95faaca833b535ec,26,54),(0xa7cd97884d1612f4,29,46),(0x10cc825dbdac9e12,29,48),(0x22229415508a5d3e,29,51),(0x12479a34976c1438,29,52),(0x496a1ea221466aa,29,53),(0x1a73fc558b4d1db6,31,45),(0xee9a8930fb5f7b40,32,34),(0x593c5966dd1b70c8,32,36),(0x94dc18cd7a51b400,32,43),(0x681a81485840b718,32,46),(0x2844b961539cd378,32,48),(0xa0092651ae4dcd24,32,52),(0x6c8060c9f5168804,33,43),(0x66d387c44defae7e,33,45),(0x223b612c446ba2a4,33,54),(0x908dd2eb2766142e8,35,36),(0x1a89b4ea7fe16c88c,35,46),(0xf828a1d5f37cd5a8,36,47),(0xd14773f7093cc9e,39,45),(0x1e5963765d0c8c8,40,45),(0xd4f04950fcfb6e7,42,45),(0x54a3187096af0f84,43,47),(0x23e41088ee56270c,43,48),(0xba4244b0a98c7242,43,53),(0xbe7eab1e777c64a0,44,49),(0x112302903e8414ec7,45,47),(0x95ae7ffb0be6eda6,45,54),(0x9a39ead11015fb30,46,47),(0x4d007e95a56bce46,47,52),(0x104ed16fedd88244,47,54),(0x5ebfa6eb08a645e2,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13a60d62c87b13e8,![1,-1,0,0,1,-2,0,-2,1,-1,2,0,4]),(0x171a3c05c708cb88,![0,3,0,1,2,-4,1,4,-1,-1,-2,1,1]),(0x18dbb8ecbaf4eb70,![1,-2,-1,2,-1,-1,-1,3,1,0,4,-1,0]),(0x161fb299670620,![4,1,-27,25,35,1,-3,-40,1,-29,11,-3,37])]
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
theorem conclusion : AffineWireTree.Solves t5263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5263

namespace W113Vega13.C00.N5265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x28617,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d928,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3305300f2e052c0a240a22021d021606150a0c0a0a1917]⟩,⟨2,25519,0x110101010021,[.raw 2 0x35dddfd 10 0x1360224020a06013502]⟩,⟨2,0x22e2a,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,17862,0x110102011001,[.raw 2 0x35dfd7d 8 0x13302012e020204]⟩,⟨2,0x2155b,0x101001010021,[.raw 2 0x377ddfd 10 0x1360201350224020a06]⟩,⟨2,82803,0x1001010101120,[.raw 2 0x1f7775f 10 0x1350201360224020a06]⟩,⟨2,30008,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013302]⟩,⟨2,35802,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x209e4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,27362,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,13088,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,57155,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134012f012e06]⟩,⟨2,929,0x1010110101120,[.raw 2 0x1dd775f 10 0x1350224020a06013602]⟩,⟨2,9912,0x1010110121100,[.raw 2 0x1dd775f 8 0x12f020704013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5265.length) := [(33753,0,0),(69014,0,1),(68500,0,2),(69142,0,3),(68425,0,4),(69183,0,5),(69168,0,6),(66967,0,7),(68767,0,8),(68694,0,9),(69429,0,10),(68469,0,11),(68592,0,12),(91928,0,29),(0x7f672,0,51),(33988,1,1),(69172,1,2),(68828,1,3),(68787,1,4),(69159,1,5),(68456,1,6),(69475,1,7),(67742,1,8),(67773,1,9),(68019,1,10),(68951,1,11),(69202,1,12),(34356,2,2),(68362,2,3),(68439,2,4),(68476,2,5),(68381,2,6),(68913,2,7),(68894,2,8),(68985,2,9),(68363,2,10),(68477,2,11),(68624,2,12),(34380,3,3),(69043,3,4),(67536,3,5),(68371,3,6),(69015,3,7),(68785,3,8),(68816,3,9),(68601,3,10),(69037,3,11),(68998,3,12),(34376,4,4),(68359,4,5),(68792,4,6),(68060,4,7),(68577,4,8),(68620,4,9),(69000,4,10),(68892,4,11),(68997,4,12),(34088,5,5),(68366,5,6),(69491,5,7),(69778,5,8),(69685,5,9),(68428,5,10),(67972,5,11),(67512,5,12),(34317,6,6),(68930,6,7),(69037,6,8),(69034,6,9),(68773,6,10),(68499,6,11),(68221,6,12),(33649,7,7),(68468,7,8),(68449,7,9),(68814,7,10),(68524,7,11),(68955,7,12),(34124,8,8),(68198,8,9),(68933,8,10),(68497,8,11),(68445,8,12),(34076,9,9),(68870,9,10),(68482,9,11),(68382,9,12),(34535,10,10),(68508,10,11),(68117,10,12),(34595,11,11),(69341,11,12),(34761,12,12),(0xb4dcc,12,24),(0xdf76e,12,47),(0x3d6b2,12,48),(0x3f64a,12,54),(0x44bbb,13,36),(0x50fae,13,52),(0x1a1eb,14,51),(0x2aa76,15,36),(58869,16,45),(0x39bcd,16,53),(0x63239,18,47),(0x1f45b,20,46),(4494,22,40),(58705,22,46),(94955,22,50),(0x3fd90,22,51),(0xdb29b,24,34),(0xa0cb3,24,44),(0x83a84,24,46),(0x81223,24,51),(0x19ca1,27,51),(0x3cb8d,28,36),(0x1c194,29,36),(0x63490,29,46),(0x530c7,29,49),(54593,29,54),(0x636b1,32,36),(467,32,42),(0x7141f,33,36),(0xac809,34,46),(0x2df84c,34,47),(0x623b8,34,48),(0x159af5,34,53),(0x9b329,35,52),(47873,36,38),(10699,36,41),(0x53552,36,44),(95248,36,48),(0x1491a2,36,50),(0x15ce92,36,51),(0x1963a2,36,54),(0x1b59b,37,49),(2008,39,45),(5770,40,45),(5265,40,46),(4416,40,47),(47404,40,51),(0x19621,40,54),(20341,42,49),(10459,42,51),(0xd579b,43,43),(0xe23e0,43,52),(0x42f71,44,49),(56686,44,54),(0x20457,45,52),(0x89db6,46,46),(0x1c4118,46,47),(0x485b1,46,48),(0x14f9a4,46,52),(0x1d60b5,47,52),(0x53d09,48,48),(0x5e18c,48,50),(22573,48,51),(27691,48,54),(43024,49,52),(0x5ca9b,50,52),(0x4807c,52,53),(41080,52,54),(0x1dc825,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91355,![1,-2,0,-2,-1,3,1,0,2,2,1,-3,-4]),(17,![8,-15,0,-20,-11,31,11,-2,16,16,14,-28,-40]),(859,![35,0,-8,-18,10,-34,-15,40,16,16,-13,0,-11]),(373,![24,-40,13,5,8,23,3,23,-26,-26,-7,6,5]),(798,![24,-28,-25,25,29,-23,13,-29,6,5,40,7,-4])]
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
theorem conclusion : AffineWireTree.Solves t5265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5265

namespace W113Vega13.C00.N5267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,64955,0x110102011000,[.raw 2 0x35dfd7f 10 0x13702012e0202020006]⟩,⟨2,80798,0x110101012000,[.raw 2 0x35dddff 8 0x137020135020004]⟩,⟨2,94702,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053614330530192e052c0a241422041d04160a15020d0a0c2819]⟩,⟨2,0x33127,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x33ec9,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x1c398,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,60487,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,98196,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,53506,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134012f012e06]⟩,⟨2,9875,0x101102011001,[.raw 2 0x375fd7d 10 0x134020131012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5267.length) := [(60585,0,0),(0x1cb97,0,1),(0x1cd1b,0,2),(0x1d2c3,0,3),(0x1d1c2,0,4),(0x1cdab,0,5),(0x1c85f,0,6),(0x1d117,0,7),(0x1d0fb,0,8),(0x1d0e7,0,9),(0x1d282,0,10),(0x1cf3c,0,11),(0x1cd4d,0,12),(90211,0,24),(0xe7635,0,29),(12592,0,42),(0x1da350,0,55),(59250,1,1),(0x1d2b6,1,2),(0x1ccc6,1,3),(0x1cbec,1,4),(0x1d0b0,1,5),(0x1d410,1,6),(0x1cdcc,1,7),(0x1cfb3,1,8),(0x1cfab,1,9),(0x1cf23,1,10),(0x1ceb3,1,11),(0x1ce80,1,12),(60281,2,2),(0x1cd30,2,3),(0x1cc17,2,4),(0x1cace,2,5),(0x1d2f5,2,6),(0x1cd74,2,7),(0x1ce6b,2,8),(0x1ce6e,2,9),(0x1cead,2,10),(0x1d526,2,11),(0x1d08f,2,12),(59475,3,3),(0x1d0b3,3,4),(0x1d09c,3,5),(0x1cd27,3,6),(0x1cf46,3,7),(0x1d017,3,8),(0x1d01e,3,9),(0x1d0bd,3,10),(0x1cd20,3,11),(0x1ceb3,3,12),(59337,4,4),(0x1d15d,4,5),(0x1cc99,4,6),(0x1d1d9,4,7),(0x1d11d,4,8),(0x1d11a,4,9),(0x1d0b7,4,10),(0x1cbda,4,11),(0x1cbec,4,12),(0x194838,4,36),(59379,5,5),(0x1ccea,5,6),(0x1d2a5,5,7),(0x1ceee,5,8),(0x1cf14,5,9),(0x1ce11,5,10),(0x1ce5e,5,11),(0x1ceea,5,12),(59780,6,6),(0x1d076,6,7),(0x1ce27,6,8),(0x1ce2e,6,9),(0x1ccc5,6,10),(0x1d339,6,11),(0x1cfb2,6,12),(58752,7,7),(0x1ce8b,7,8),(0x1ce8a,7,9),(0x1cfad,7,10),(0x1cc7a,7,11),(0x1d2f7,7,12),(59237,8,8),(0x1cee3,8,9),(0x1cf50,8,10),(0x1cfab,8,11),(0x1d0f6,8,12),(59234,9,9),(0x1cf44,9,10),(0x1cfc7,9,11),(0x1d0eb,9,12),(59378,10,10),(0x1d052,10,11),(0x1cfcd,10,12),(59507,11,11),(0x1cf14,11,12),(58690,12,12),(0xe471b,12,24),(0x26a3a,12,26),(0x13ab96,12,47),(0x16d041,12,53),(0xfd04e,12,55),(0x87940,13,52),(49202,14,24),(4608,14,29),(0x4aad1,14,45),(0x21ad3,14,47),(3032,21,36),(12621,22,24),(0x5ba6a,22,36),(53101,22,43),(0x106236,24,34),(0xbfc1d,24,36),(0x3dd0d,24,44),(0x4062c,24,45),(0x71e2c,24,46),(37350,24,49),(0x4dd6e,25,34),(0x120917,25,36),(0x45fd1,25,46),(0x5de6d,25,52),(0x6b366,25,55),(0x9b88c,26,34),(74482,26,36),(0x30388,26,46),(0x223b0,27,43),(0x28b4a,29,36),(0x2db71,29,43),(0x2b3c8,29,44),(0x69a55,29,45),(0x11178e,29,46),(0x86225,29,49),(0xac643,29,52),(0x51878,29,53),(0x15b397,32,36),(0xbba3b,33,34),(0x80ed2,33,36),(1611,33,42),(0x1a273,33,54),(0x2355c3,34,43),(0xe84d4,34,46),(0x64119c,34,47),(0xa6674,34,52),(90957,36,47),(0xe5cd6,36,49),(0x3a508,36,51),(0x12ab2c,36,55),(5471,42,43),(21129,42,45),(8528,42,49),(0x7d4db,43,43),(0xaa13a,43,45),(0x152bc8,43,46),(0x24eb83,43,52),(0xd4aeb,43,53),(0x9c840,45,54),(0x16bf7d,45,55),(0x1e4605,46,47),(0xa3eb8,46,55),(0x2d85ba,47,52),(0x28712,47,54),(0x19f6cc,47,55),(0x10fd9f,48,52),(0xa0c8b,49,52),(0x1bbffa,52,55),(0xd75f6,53,53),(0x109c36,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25944,![1,-4,2,-2,-2,3,3,-3,1,1,2,-3,-1]),(571,![9,-40,16,-15,-22,32,30,-27,13,13,18,-35,-14]),(1729,![11,5,-3,-1,22,8,9,-37,-13,-13,-3,-1,40]),(62776,![2,-3,-1,-2,1,0,3,2,0,0,-4,2,0]),(229,![40,-22,-36,20,24,11,-36,9,6,6,11,-21,-5]),(517,![40,-7,34,3,-8,-27,-9,-11,4,4,15,25,-2])]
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
theorem conclusion : AffineWireTree.Solves t5267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5267

namespace W113Vega13.C00.N5269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,62952,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d832,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,12769,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053705360f330f2e0a22021d02160415020d1413]⟩,⟨2,0x25553,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,13965,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013702]⟩,⟨2,66925,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013302]⟩,⟨2,20024,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,51844,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,12899,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,47974,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,14377,0x110110201100,[.raw 2 0x35d7f5f 16 0x136012c012b0601380133012e022208]⟩,⟨2,0x1de92,0x1001010100112,[.raw 2 0x1f777d7 6 0x13702013302]⟩,⟨2,77220,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x1360201380132012c022208]⟩,⟨2,98662,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380136012c06]⟩,⟨2,20698,0x101001010211,[.raw 2 0x377ddf5 10 0x138012c012b06013602]⟩,⟨2,37844,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1380136012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5269.length) := [(16024,0,0),(32545,0,1),(31896,0,2),(32481,0,3),(32526,0,4),(31539,0,5),(31822,0,6),(32530,0,7),(31925,0,8),(31907,0,9),(31863,0,10),(32850,0,11),(32437,0,12),(15437,1,1),(32746,1,2),(31201,1,3),(31280,1,4),(33585,1,5),(33053,1,6),(31282,1,7),(32697,1,8),(32723,1,9),(32726,1,10),(30625,1,11),(31109,1,12),(16152,2,2),(32507,2,3),(32273,2,4),(31377,2,5),(31726,2,6),(32570,2,7),(31877,2,8),(31878,2,9),(31926,2,10),(32841,2,11),(32619,2,12),(15745,3,3),(31576,3,4),(33180,3,5),(32823,3,6),(31541,3,7),(32560,3,8),(32573,3,9),(32505,3,10),(31074,3,11),(31354,3,12),(15876,4,4),(33064,4,5),(32822,4,6),(31649,4,7),(32505,4,8),(32558,4,9),(32376,4,10),(31285,4,11),(31396,4,12),(0x14123a,4,36),(0x2becf7,4,52),(15448,5,5),(31149,5,6),(32695,5,7),(31648,5,8),(31503,5,9),(31819,5,10),(33452,5,11),(33378,5,12),(15704,6,6),(32714,6,7),(31772,6,8),(31694,6,9),(31775,6,10),(33196,6,11),(32951,6,12),(16035,7,7),(32377,7,8),(32532,7,9),(32110,7,10),(31623,7,11),(31401,7,12),(15983,8,8),(31865,8,9),(32020,8,10),(32641,8,11),(32620,8,12),(15939,9,9),(31904,9,10),(32849,9,11),(32645,9,12),(16089,10,10),(32429,10,11),(32669,10,12),(15393,11,11),(30862,11,12),(91749,11,56),(15637,12,12),(0xacb2b,12,48),(0x18bacb,12,56),(0x595c1,13,36),(0x23887,13,44),(26962,13,45),(0x31a32,13,52),(90682,13,53),(83670,14,49),(0x2c688,14,53),(0x1f86c,15,53),(0x2d0ff,16,24),(0x2f060,16,45),(1844,16,53),(0x2518d,22,46),(0x19fd6c,24,34),(0x731eb,24,44),(0x46cca,24,45),(0xc4001,24,46),(0x255fb,24,48),(63524,24,51),(0x2a0ab,24,52),(10316,25,46),(0x228c4,29,36),(23515,29,44),(0x45b93,29,45),(0x63294,29,46),(0x2a7e9,29,48),(56783,29,53),(0x165199,32,36),(0x3391c,32,46),(0x15a12d,34,43),(0xac33a,34,47),(0x14ce9d,34,49),(0x9275c,34,53),(0xae3ef,34,56),(45246,35,46),(59477,36,43),(0xb0bfd,36,49),(0x137cc6,36,56),(0x30be9,37,51),(4653,39,45),(862,39,53),(19002,40,51),(0xb4046,43,43),(0x157a23,43,46),(0x1268a7,43,47),(0x5399e,43,48),(0x60442,43,52),(53140,43,53),(0xb7930,43,56),(0x7dea2,44,45),(0x310b2,44,49),(0x43cbe,45,45),(0x1dfd6,45,54),(0x46043,46,46),(0x74503,46,47),(48428,46,48),(0x52f8c,46,53),(0xcad17,46,56),(0xab643,47,48),(73033,47,52),(0x6d94d,47,53),(0x7926f,47,54),(0x2db02,49,55),(0x77a11,51,52),(0x676c8,51,54),(0x55704,52,56),(79560,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![15,-39,17,-28,-24,39,28,-20,15,18,12,-40,-33]),(43429,![1,-4,1,1,1,0,2,-1,-2,-1,0,1,4]),(188,![22,-24,22,-12,-7,-21,7,40,-8,9,-32,27,-22]),(2275,![13,-12,-40,0,23,10,2,3,-1,5,-12,0,-7])]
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
theorem conclusion : AffineWireTree.Solves t5269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5269

namespace W113Vega13.C00.N5272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f29d0b9c6dfc,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x18f13f064e8c,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013702]⟩,⟨2,0x96415eb64ea8,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013702]⟩,⟨2,0x1bb60a89a1028,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc259f51db6f4,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053905381e33232e0129021d02190e160e154613]⟩,⟨2,0x3fb9c6eb73a50,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x309214a1826c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013302]⟩,⟨2,0x2a93e48aa86cc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x173baf257b04c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x12a78a2f074d0,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13702053805330a32052f052e0420021d0216020d1413]⟩,⟨2,0x45c266ead970,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5272.length) := [(0xbc3cf398a572,13,29),(0x69b1dce0fd6c8,13,36),(0x7ecefe1869e4c,13,45),(0x1e1bf7481acb0,13,52),(0x1463b1652ba938,13,53),(0x52f98ef4b354,13,57),(0x27700becf620,14,14),(0x4d62aa0b687d0,14,57),(0x3a162d975cbb0,16,43),(0x1ca50f08029e4,18,43),(0x579c09c23bcd0,18,47),(0x67cf9e75e78d8,19,43),(0x404d5de06038,20,43),(0x415c67bc2b400,21,54),(0x5491cf90c904,21,56),(0x1af046ce98518,22,24),(0x1bffca02283ec,22,56),(0x1187ec652b5fa,23,29),(0xd83d42917564,24,29),(0x855ed45e9ae18,24,34),(0x206811a6ab1cc,24,45),(0x7e7e1be8fe758,24,46),(0x947f70a93c040,24,52),(0xccd3c312b81c,24,53),(0xc1ec2d9a24718,24,56),(0x19cd0938d6530,25,29),(0x793d3beac3e10,25,57),(0x5f6bba7217172,26,43),(0x4679449583cb8,26,57),(0x989db3e24878,27,27),(0x6c6090804a52,29,29),(0x10daf30699c7a,29,31),(0x1c409b5947b6,29,40),(0x59c0e750a69ee,29,44),(0x6f1ca07d18fcf,29,46),(0x4481c8e7516a5,29,51),(0x1f8c12b7abdb8,29,52),(0x5715b7bbadc7,29,57),(0x1f0ad34890971,29,58),(0x79ef1be0f7c28,32,36),(0x66fce75a48bc0,32,46),(0x1fbe82367ae68,32,52),(0x2749c618b4740,35,36),(0x436580ccce860,35,52),(0x59a25218c095c,35,57),(0x24907584cf6878,36,46),(0xda232b91c7c94,36,49),(0x17cddbe0964dd4,36,58),(0x42fd54063233,39,43),(0x61ab0c01e780,39,47),(0x5aa58382928,42,54),(0xb8d7e085fc2,42,58),(0x5d3d4eb58216a,43,45),(0x5401d4d741332,43,46),(0x15d3cd54117ba4,43,47),(0x4165d3d1408cf,43,53),(0xbdbb9beb365f0,45,45),(0xb1b68961202bc,45,46),(0x1746ea3e1da692,45,47),(0xeada7ff58b2aa,45,49),(0x5ec0b4522a442,45,58),(0x67d772caafb6e,46,46),(0xd278b25cedb8e,46,47),(0x5d9fa81dbb144,46,50),(0xb22f99d17e2c8,46,58),(0xdf099c5090f1c,47,47),(0x81ad53ab151c,47,53),(0xbc31e665eaf12,48,48),(0x1afc8f04b4b19e,48,57),(0xbd714f7c3f96c,49,52),(0xb4058742a924e,49,56),(0xd9c6ec55863f2,51,56),(0x49925feb09d36,52,56),(0x158eb8ff9ff36a,52,58),(0xbd7bd7d877076,53,53),(0xc90fa6f2cb30,54,54),(0xae3d76a89c4f4,54,55),(0xd036487d86e30,55,58),(0x18599a59174a0c,56,58),(0xa95f40a96b880,57,57),(0x1e16a0fa867caa,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5272

namespace W113Vega13.C00.N5273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x13907b3d3a92612d7a1b9b210,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013702]⟩,⟨2,0x126d323f14a551e036daa57f6,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x4cf2920a973823c446eeeb870,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053a053905380534052e052d0216040e040d1413]⟩,⟨2,0x1d16b3963710d7f013f0d9d0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x23d3f3d71495ce77c36e626c6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013302]⟩,⟨2,0x62fc6ccdf968cd57b7e57d28,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x22d10d24635ad37ff2273927e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xeb585460658c7d03e2e35d84,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x98dfaf5d4854bbfacd2ceba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x796b64d6ebec493273cc960,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,0x11cccd36b8690fd5e8868eb4a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x115b30ee18a9dbffddb509652,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53a053905380534052e052d0216040e040d1413012b02]⟩,⟨2,0x10b73314f305a4954dca289b0,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5273.length) := [(0x31a6bdb157c74e9b81a645c68,13,14),(0x1a763117bc42ee3519ab038e8,13,22),(0xdf4cf673973aeca08d995bf0,13,24),(0x13413c4a00d05da56e92bf98c,13,29),(0x152a1a9310732361eb8b1fff6,13,45),(0x4e2d4618d4b488e10f7c973e8,13,52),(0x71f3464b2dfd77c6ecb9e4f0,13,56),(0x10763825faad7cadacb9d2d26,13,57),(0x9ba5e4da7cee582b7fa444980,13,58),(0x8654239850fa6b3dea8430d0,14,29),(0x5b42e0723fe5469a34fc6ff4,14,31),(0x3b6618cc99803a399cdf3440,14,33),(0x6cd370f92e6593954d20ee30c,14,36),(0x35c3a560e9b1abecc8aace63e,14,45),(0x240714eef933768c36a155a6a,14,49),(0x4fbc36d530ad2a8c06eff1a48,14,58),(0x4b7182046f09882e8664c0fe6,15,45),(0x16e7cea475272a02b790721dc,16,47),(0xc4593320b4e810c2996256bc,17,29),(0x43bfbc429de21887f91b6fe8c,19,47),(0x31d3c467f5d1e849f5637f24a,20,45),(0x441ee156209e7f57667f4c41c,20,49),(0x392390b92198ffd8f10f4349c,22,24),(0xe3e68c965bfaef8dd973c9e0,22,43),(0x12703de9c318f16c04cedba04,22,53),(0x4d1463024c4ce83308a0cde0,23,29),(0xf61c4ef99c1402b44741ec68,24,29),(0xb7aadcd3e737447cfaaf6a0c,24,31),(0x4aa2346fde4884e7ed37d67a,24,39),(0x47eb07f8ddbdde5d0323adc2,24,40),(0x26ff4f6cb67ba6769262c9b0,24,41),(0x11e1921e79ca93b70927f8fee,24,44),(0xf7677ece731edb0f0a6a4630,24,46),(0x1695ac519a11c52d5f7242b20,24,56),(0x254d571f4ec02079591b5cc50,24,57),(0xba142ec3df1002c18656e83cc,24,58),(0x1bd642d5f353a646ae842f244,25,29),(0x17a28b39d20905eae8193cad6,25,47),(0x63412fa01a1a70dd8110d9cbe,26,43),(0x2cfd0bd4876f5188997fa5e6c,26,58),(0x263544dffc865e2f5da0f5968,29,31),(0x9f1a18044aa0c7fe61b2e6,29,38),(0x6c6388f23ee1262d0f1d9f192,29,46),(0x3fe0287a7f8c250704ddd69f2,29,48),(0xeb1290c116ca7a9cb0171300,29,50),(0x2a7c9bf6185b0f2ba9c8aa06,29,52),(0x2c2b6a9eddae21de6ffee8a02,31,49),(0x7981b0fbc1150bd813aa05404,32,36),(0x16e81b1f5eb433b2c97c893dc,32,43),(0xfc8e6baabd45c365ab0eaeec,32,46),(0x427e8a67df4b511140a01d7ec,32,47),(0x5f204b937c22358e370737da8,32,50),(0x21f902ae2866697c1936712c,32,57),(0x66f5c83fc317007de74b97c4e,32,58),(0x127286a0bb9efeabeab0d56fa,33,43),(0x10b3912664cfba00eaaeb97ae,33,47),(0x4852a940a564da9c50ff85e34,33,56),(0x31acca0a8cca7364059a8ee28,33,57),(0x40edc2c9cd038220115de947,38,45),(0x3cfd1f21edda62d8776f88da,40,51),(0x1d2d7756834a5c47955fa671,43,47),(0x239c05f77e5f356e29fa178b0,43,52),(0x406978089b123e32fa609a229,45,45),(0xc3d6f29a601cd5a67b4f683d,45,49),(0x547a278c7b97fc1f05b7fffbe,47,50),(0x429ae7e3785c8c17991c0c8ce,48,52),(0x28a524b40b5d85f0373e73276,49,57),(0x31bdc120f90b3b8679902782f,51,51),(0x71f17cd3363e71e1e11b2bbce,51,57),(0x75cfa974df5f07b931cf30c05,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c2ea221c430712b76855474,![3,3,0,-2,-1,3,-3,-1,-4,2,1,-3,3]),(0xd974a989244101f14ed39c58,![2,-1,0,1,-2,-2,-1,3,1,1,4,-1,0]),(0x14c5863f7b3e39f5c3451374,![2,0,-2,-2,1,-1,0,2,-1,4,-2,0,0]),(0x1d49d9b447380ed620ea520d0,![1,-4,1,-2,-1,4,0,-1,0,0,0,0,-4]),(0x1468e880e85cec6fcf2581c,![16,-22,35,-28,7,-9,16,-26,-11,-3,-23,16,40]),(0x3fe9b511693bbe5aea1b7cc,![40,-31,-2,9,-10,4,-14,39,-26,-20,32,-14,24])]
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
theorem conclusion : AffineWireTree.Solves t5273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5273

namespace W113Vega13.C00.N5274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,12631,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205380533052e021d0219021604150a0c0f11]⟩,⟨2,0x2c9da,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x278c2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x22c09,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013702]⟩,⟨2,45482,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x24e9a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013302]⟩,⟨2,0x1bf44,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,7449,0x110101211000,[.raw 2 0x35ddd7f 23 0x53805330a32052f052e0420021d0216020d1413013702]⟩,⟨2,43461,0x1001102111000,[.raw 2 0x1f5f57f 10 0x134012f012e06013102]⟩,⟨2,55256,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,27303,0x1011011200011,[.raw 2 0x1d75ff5 21 0x5380533052e021d0219021604150a0c0f11012b02]⟩,⟨2,55648,0x110012000111,[.raw 2 0x35f7fd5 10 0x131020134012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5274.length) := [(8207,0,0),(15817,0,1),(16009,0,2),(16518,0,3),(16322,0,4),(16159,0,5),(15658,0,6),(16329,0,7),(16292,0,8),(15770,0,9),(16888,0,10),(16187,0,11),(15097,0,12),(8068,1,1),(15883,1,2),(16196,1,3),(16530,1,4),(16539,1,5),(16299,1,6),(15725,1,7),(16464,1,8),(15546,1,9),(16083,1,10),(16136,1,11),(15757,1,12),(0x63a8f,1,24),(7919,2,2),(16582,2,3),(16678,2,4),(16523,2,5),(15772,2,6),(15819,2,7),(16554,2,8),(15315,2,9),(16933,2,10),(16123,2,11),(14891,2,12),(0x3d4424,2,36),(8042,3,3),(15699,3,4),(15731,3,5),(15865,3,6),(16602,3,7),(15743,3,8),(16943,3,9),(16214,3,10),(16200,3,11),(16654,3,12),(7955,4,4),(16166,4,5),(16250,4,6),(16186,4,7),(15747,4,8),(16621,4,9),(15334,4,10),(16303,4,11),(16757,4,12),(0x6bf3c,4,55),(0x71278,4,56),(8230,5,5),(16198,5,6),(15875,5,7),(15870,5,8),(16292,5,9),(15383,5,10),(16317,5,11),(16403,5,12),(8522,6,6),(15885,6,7),(16425,6,8),(15992,6,9),(15408,6,10),(16079,6,11),(17073,6,12),(8267,7,7),(16376,7,8),(15963,7,9),(17039,7,10),(16048,7,11),(15525,7,12),(7874,8,8),(16871,8,9),(15452,8,10),(16236,8,11),(17190,8,12),(7635,9,9),(17496,9,10),(15895,9,11),(15096,9,12),(8362,10,10),(16245,10,11),(16619,10,12),(8095,11,11),(15754,11,12),(8107,12,12),(0xdaad3,12,13),(0x53c69,12,24),(0x17f7c7,12,47),(0x58ea7,12,52),(0x1fa01,13,14),(14871,13,22),(79851,13,29),(0xafdf2,13,36),(0x64cef,13,52),(0x3118e,13,53),(0x2b027,14,36),(0x62d26,14,45),(72870,14,49),(0x98e99,14,57),(58926,18,43),(0x31276,18,47),(0x27e68,22,24),(31261,22,45),(0x30bf7,24,29),(0x67420,24,36),(25920,24,44),(0x3a884,24,46),(0x2e016,24,48),(64989,24,53),(0x9a30f,24,56),(9848,25,46),(64063,29,29),(51486,29,31),(0x2fd15,29,36),(85053,29,45),(0xc5458,29,46),(0x91733,29,49),(0x6d73a,29,51),(0x6b750,29,52),(0x6082f,29,57),(0x36ac4,32,34),(0x13d04c,32,36),(0x1985b,32,46),(0x2e812,33,56),(0x2fd75f,34,47),(0xe7005,35,43),(0x5323a,35,47),(0x895c8,36,49),(0x5df4f,36,57),(0x3e0df,43,43),(0x4eceb,43,45),(0x98de1,43,46),(0xeaaa5,43,47),(0x167659,43,52),(0x99eda,43,55),(0x7abfa,43,57),(0x6b5a7,45,45),(0x11f36d,45,47),(0x272b4,45,53),(0x2854b,45,57),(0x2cc4b,46,46),(0x1b4e93,46,47),(0x7b89d,46,52),(0xad72d,46,57),(0xf73dc,47,52),(0x64166,47,55),(0x46d52,49,54),(0x7392a,49,55),(0x95467,49,56),(0x6eec3,50,52),(0xe5529,51,51),(0x178cae,51,54),(0x778a2,52,56),(0x67a9f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86827,![1,-4,2,-3,-3,2,3,-1,1,1,1,-1,-1]),(525,![25,-12,13,15,-11,-15,-36,24,-11,16,40,2,-29]),(82816,![3,-4,-1,1,3,1,-1,-2,-1,1,-1,1,2]),(196,![29,-6,-23,-9,-1,-18,19,40,4,-19,-28,5,-17]),(39,![13,16,25,-16,12,29,-22,-17,-14,-15,-27,15,-40]),(675,![17,16,30,-21,-22,-12,-4,15,-28,40,-29,7,36])]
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
end W113Vega13.C00.N5274

namespace W113Vega13.C00.N5278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x781939cf8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x226df81ac,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3705340533052b022102190418020d0f11012c02]⟩,⟨2,0x35da4027a,0x110201011001,[.raw 2 0x35fdd7d 23 0x13302143705340a2e0a2b0a1d021a02180216040e0f13]⟩,⟨2,0x66b10738,0x1001210100110,[.raw 2 0x1f777d7 23 0x143705340a2e0a2b0a1d021a02180216040e0f13013302]⟩,⟨2,0x192b80f7a,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020904013302]⟩,⟨2,0x15591d25a,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0x2745a4352,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x2f9abd006,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x31faf7882,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x9779b446,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5350a3405301422041d021b021804160415040e1e15013202]⟩,⟨2,0xc9d66eba,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013702]⟩,⟨2,0x444c8f69a,0x111021000011,[.raw 2 0x357dff5 21 0x12c020a3705340533052b022102190418020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5278.length) := [(0xf53b563c,2,29),(0x84dbfd68c,2,35),(0x4f622ea340,2,44),(0x7664ba5ce,2,46),(0x54692ce65c,2,54),(0x5a72e84c1c,2,55),(0x6c273d43a,4,54),(0x31f3e8fbc8,9,49),(0x1a21032c68,10,49),(0x18e06f559c,12,13),(0xcf1fadf90,12,26),(0x37bf3a704,13,43),(0x11bd519f5e,13,45),(0x4139ae040,13,48),(0xbc8069c8,14,14),(0xba3eada7c,14,35),(0x18753c072,14,43),(0x7bde34d82,14,46),(0x979fd1f9c,14,49),(0x8e22f3808,14,53),(0x19acd4218,17,45),(0x3cb879d84,21,35),(0x86b8b040,22,22),(0x180584154,22,24),(0xc157c0f8,22,43),(0x781011750,22,51),(0x34925997c,22,52),(0xc157c0f8,23,52),(0x7e3b07558,24,34),(0xc1211dbf4,24,44),(0x81c6602a0,24,45),(0x169477bb40,24,46),(0x1db3801878,24,54),(0xff20c6280,24,55),(0x167465f58,25,29),(0x8081414cc,25,45),(0x571e389f4,26,29),(0x692f63a,26,38),(0x34d532f6,26,39),(0xd2d67b47c,26,43),(0x4f5e4579c,26,45),(0xd73aa8072,26,52),(0xa83ab84c,29,29),(0x135e37a20c,29,32),(0x3b6a72330,29,35),(0x168844cd40,29,46),(0xc4201e912,29,53),(0x1d428452d8,32,35),(0x13746408de,32,43),(0x646fc5462,32,46),(0x4317db24,32,49),(0xae6c605e8,32,52),(0x6527d2514,32,53),(0x236dff88e6,32,55),(0x6a67d7a10,33,43),(0x4f5d42d9a,33,54),(0x460b3efade,35,46),(0x1ced165e72,35,53),(0x51e3a85e,38,45),(0x16a1552e6,39,45),(0x1a830c238d,43,45),(0x25a138ce5f,43,48),(0x16c17870b7,45,45),(0x5f657211d,45,46),(0x2fb04c6a0,45,49),(0x23d1c8dbcf,45,52),(0x1f46adbcc6,48,48),(0x134ba11329,48,52),(0xcf6f01a10,49,51),(0x238139d6f,50,52),(0x164ffcca5a,51,51),(0x34f2f4b06,51,52),(0x5ab1048c9,52,53),(0x338cedc78a,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N5278

namespace W113Vega13.C00.N5279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f5ea,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d1a7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,99516,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b0219347d337d2e012a032901280a1d0a193216281501fa15]⟩,⟨2,0x3c9b0,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,1127,0x110102011001,[.raw 2 0x35dfd7d 8 0x13302012e020204]⟩,⟨2,71637,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020904013302]⟩,⟨2,84341,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x1c1aa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,54170,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,47533,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013102]⟩,⟨2,30624,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5279.length) := [(8576,0,0),(16332,0,1),(17133,0,2),(14892,0,3),(16146,0,4),(16447,0,5),(16872,0,6),(14804,0,7),(16649,0,8),(16136,0,9),(15624,0,10),(15964,0,11),(16592,0,12),(8677,1,1),(15811,1,2),(16446,1,3),(16922,1,4),(15861,1,5),(15922,1,6),(16176,1,7),(16081,1,8),(15550,1,9),(15592,1,10),(16574,1,11),(17262,1,12),(8492,2,2),(14205,2,3),(15840,2,4),(17075,2,5),(17009,2,6),(15149,2,7),(17005,2,8),(16805,2,9),(15285,2,10),(15865,2,11),(14964,2,12),(0x2b068c,2,46),(9302,3,3),(16687,3,4),(15998,3,5),(15276,3,6),(17970,3,7),(15602,3,8),(16052,3,9),(17286,3,10),(16718,3,11),(15863,3,12),(0x770ea,3,29),(0x6c927,3,45),(8316,4,4),(15742,4,5),(16098,4,6),(16289,4,7),(16034,4,8),(15761,4,9),(16340,4,10),(16546,4,11),(17201,4,12),(8210,5,5),(16431,5,6),(15716,5,7),(16141,5,8),(16495,5,9),(16521,5,10),(15891,5,11),(16435,5,12),(8467,6,6),(14976,6,7),(16566,6,8),(16325,6,9),(16130,6,10),(15770,6,11),(16701,6,12),(9455,7,7),(15699,7,8),(16607,7,9),(16728,7,10),(17064,7,11),(14645,7,12),(8192,8,8),(16460,8,9),(16140,8,10),(16198,8,11),(16858,8,12),(8073,9,9),(16327,9,10),(15957,9,11),(15651,9,12),(0x89b01,9,46),(8477,10,10),(15956,10,11),(15735,10,12),(8374,11,11),(16289,11,12),(0x14163c,11,53),(8074,12,12),(0x75747,12,26),(0x155840,12,53),(0x28014,13,45),(0x23f47,13,51),(42764,14,29),(0x4f321,16,45),(97163,17,46),(99431,22,52),(0x71740,24,34),(0x19f1c2,24,36),(1897,24,42),(17794,24,43),(0x19ab8d,24,44),(0xb16d8,24,45),(0x61196,24,46),(0x2a857,24,50),(0x1ce5d6,24,54),(199,25,40),(0x1a2d8,25,44),(0x56530,25,54),(5105,26,40),(58092,26,44),(0x342c9,26,51),(17845,29,31),(0x53bba,29,45),(0xdfc4c,29,46),(0xa4e5c,29,49),(0x2bb7d,29,50),(0xeab95,29,51),(11178,29,53),(0x7ebab,31,52),(0x2d375,32,36),(22945,32,52),(275,33,40),(58213,33,43),(0x1ea5b,33,44),(0x21d48,36,47),(0x29b7c,36,48),(0x11637d,36,51),(47272,36,53),(0x3026ca,36,55),(16484,39,45),(2401,39,49),(33557,39,52),(10301,39,53),(10589,42,46),(3405,42,49),(873,42,52),(0xc44d7,43,45),(0xfd7c2,43,46),(0x1bc263,43,47),(0xeebbf,43,50),(0xb4c10,43,51),(0x14f9f4,43,53),(0x774e6,44,55),(0x18a2f,45,45),(0x69ce4,45,46),(9285,45,52),(0x788a7,45,54),(0x91194,46,46),(0xaffc2,46,47),(0xcb292,46,52),(49554,46,53),(0x53905,51,52),(0x7b234,52,53),(0x16980c,52,54),(0x23b3ea,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(305,![5,-40,25,-23,-20,15,22,-9,11,13,10,-24,-16]),(35794,![2,-1,2,-2,-4,3,-1,1,1,0,1,-3,-4]),(280,![24,14,19,-40,6,-4,17,-35,15,-6,-24,1,17]),(1137,![6,27,-6,-14,4,-10,-17,-1,-11,40,-12,32,-40]),(944,![3,-1,40,1,-16,-16,-12,14,-19,14,5,9,25]),(762,![26,-3,38,-29,-20,19,8,-40,-2,8,-7,-10,3]),(753,![1,-2,-35,14,19,15,22,-40,11,-28,14,-27,30]),(76579,![1,1,-2,0,2,-1,1,-2,-2,1,-2,4,0])]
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
theorem conclusion : AffineWireTree.Solves t5279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5279

namespace W113Vega13.C00.N5281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xfca0cb139908,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0x1528d94482718,0x1000120111100,[.raw 2 0x1fdf55f 29 0xa370f3614350a340a330a3205301e24021f06191418020f3c19012c02]⟩,⟨2,0x38452b7d70588,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1910fa110a30c,0x110121000110,[.raw 2 0x35ddfd7 28 0x881360b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x1308943af50f8,0x110102011001,[.raw 2 0x35dfd7d 8 0x13302012e020204]⟩,⟨2,0x194c10a35a0a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2426c1fc1ca10,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020904013302]⟩,⟨2,0x21edd30db7250,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x29c3619fbedac,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5350a3405301422041d021b021804160415040e1e15013202]⟩,⟨2,0x12fae512b4f7c,0x121101011001,[.raw 2 0x375dd7d 8 0x133020904013402]⟩,⟨2,0x147da79903480,0x101101211001,[.raw 2 0x375dd7d 12 0x1350132012c020908013402]⟩,⟨2,0x1da4ce999a218,0x111021000011,[.raw 2 0x357dff5 29 0x12c020a370f3614350a340a330a3205301e24021f06191418020f3c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5281.length) := [(0x4df55e814de18,0,14),(0xd1ffba125ec60,0,52),(0xd5fb0ff75d7e0,2,36),(0x50e2572ca738,2,42),(0xeafdb9fe1d1f4,3,24),(0x1dbca043eb9a16,9,43),(0x4e2a53c30a726c,12,46),(0x5bc02fae41e98,12,48),(0x6b4637e3f3579c,12,53),(0x10bd47969ffd8,13,29),(0x65a2ab1973e0,14,14),(0xfc81b7c49410,14,18),(0xe09ab09fe314,14,43),(0x521df5c7fc300,14,44),(0x341e807fd98f8,14,46),(0x492ad87824c74,17,43),(0x9a8b62a3110e0,17,46),(0x48c24a7df1be4,17,55),(0x833369267730,18,29),(0x804b09a67fd16,18,43),(0x61154e95f8160,18,53),(0xcc7d7f75bca54,18,54),(0x203c257c9ce78,19,29),(0x176f36664435c,20,24),(0xb6322a53cc00,21,29),(0xe4f610ef7338,21,36),(0xd1ab0efae9e0,22,27),(0x27155df32d270,22,36),(0xc6a9b00988d40,22,52),(0x423aceec8d430,23,29),(0x108774797de634,24,34),(0x1c213982f51970,24,36),(0x372930279828,24,44),(0x572fd04b565d4,24,46),(0x20b0e8bc882e,24,48),(0x610f0d29760c4,24,51),(0x420a92a3e8f3c,25,29),(0x2830af419c77c,25,55),(0x17b4a9c4c8b10,26,36),(0x22f25a285b4,27,27),(0x1559e9e60e1c,28,43),(0x24748ea97e7a0,29,31),(0x5189a1e46b2,29,40),(0x8dee519ef44ae,29,45),(0xaaa15ba4f73e,29,46),(0x3cabe6d06e84e,29,51),(0x454a3b293183c,29,53),(0xa49407869e5e0,29,55),(0x19c9e0bd397ae8,32,36),(0xb7462d6542d98,33,55),(0x3934ffe7dca384,34,53),(0x1ff1cda84a9610,34,54),(0x82377046e7cc8,36,47),(0x14082c08ab6058,36,48),(0x64457d67b19df4,36,54),(0x2cb7733be1b8,38,46),(0xd43418ecaab,40,43),(0x83b8408bc0dc,42,45),(0xa7296161aa94,42,53),(0xb57d028a5e78,42,54),(0xcfcbae0cf6580,43,46),(0xde21fa1ef6dd3,43,47),(0xba738e6b70670,43,51),(0x260e6dd736c26,44,54),(0x4379ae3ba23e0,45,45),(0x91745c5cf8d4a,45,52),(0xa0d76f508f560,45,54),(0xa183791f2ad74,46,47),(0x44f78f73519c0,46,54),(0x1ec5c9e30ad84,47,55),(0xe5136c86d9715,48,48),(0x131bfdeb4b522c,48,55),(0xe7621d2cbb86c,51,51),(0x824c413f9fe6c,51,53),(0x4c3d0bf5380e2,51,55),(0x1120c2c958a1c,52,53),(0x4aca822519fed,53,53),(0xaa2e20c85445e,53,55),(0xce80e7f286ce8,54,55),(0x134456430fd836,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5281

namespace W113Vega13.C00.N5283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4f6f8ec1a88951edca,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa360a35053405320a30052d14240818020d1913012c02]⟩,⟨2,0x49ac3bb37cf352ca4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e124e9c9f0d56551c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x70704a770a6dfb37b2,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012d020908013802]⟩,⟨2,0xa70fd02ee8e6db556a,0x120101010001,[.raw 2 0x37dddfd 12 0x1380201340130012d020908]⟩,⟨2,0xa2e34201d01f8533e4,0x110121000110,[.raw 2 0x35ddfd7 28 0x881360b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0xbd18db1ad4d5168b6,0x121101010001,[.raw 2 0x375ddfd 12 0x13802090401340130012d06]⟩,⟨2,0xd1f656e9ad87c306e,0x101101211000,[.raw 2 0x375dd7f 12 0x13202090401350134012c06]⟩,⟨2,0x2fd762a4e6ee4cffca,0x1010010201111,[.raw 2 0x1df7f55 20 0x13501340130012d012c0a0138012e012b020908]⟩,⟨2,0x5bba39b3cc6790f2,0x1011010200111,[.raw 2 0x1d77fd5 28 0x4b3832377d34042a012664221e1d281a14185016280e02c517013202]⟩,⟨2,0x167e6f85aab7994146,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110138012e012b06]⟩,⟨2,0x129f3b68bc474d2c36,0x1110012001110,[.raw 2 0x15f7f57 12 0x1360130012d020c08013702]⟩,⟨2,0x54a097992b49cfdb72,0x101101210001,[.raw 2 0x375ddfd 34 0x193801fa371930192e7d2c02932b012a04290a1d3212320e03901701340130012d06]⟩,⟨2,0x15694981d7e10adec4,0x101101211001,[.raw 2 0x375dd7d 25 0xa370532052d0f2c0a2b021f041c041a021808122315013402]⟩,⟨2,0x44c40474ada46dcc58,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2377d459a6d4e8f9b8,0x111021000011,[.raw 2 0x357dff5 23 0x12c020a360a35053405320a30052d14240818020d1913]⟩,⟨2,0xde6c7e2aefea2b01a,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1370201340130012d020b08]⟩,⟨2,0x285f21463118d3974,0x11011200011,[.raw 2 0x3d75ff5 16 0x13701340130012d012c0a012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5283.length) := [(0xb2bd4c6b721ce0a1f8,0,14),(0x9671a65b0588a4a18ce,3,56),(0x14df6c2449962198f46,9,46),(0xcc3e458faf11a0a800c,11,53),(0x5037db0463b8465f298,12,26),(0x3d5971ada93c0cec70,12,29),(0xb6baae95c03c5a39b4,13,36),(0x2b43b2e94b6556a71e,13,43),(0x88bd68195aaa1882c,13,45),(0xeea622221bf5479c4,14,14),(0x2e920dea1379ea5748,14,29),(0x6cb26c124f79038a98,14,43),(0x1bb829a8f7e0d229760,14,44),(0x11d7265b7ecdc4df1bc,14,45),(0x16f0683311f03bc1446,14,46),(0x7b36170f076f643162,16,45),(0x1965e214ba117c6e20e,16,54),(0x17b70b41f3029f88f4,17,18),(0x14129094a4003262da0,17,36),(0x9058b2ae04d35d7338,18,29),(0x86b8d53279ec0363c,18,33),(0x4593acecfb618fb374,18,43),(0x1c8654bba7722855a6,18,45),(0x14deaf7f6862e5a109a,18,46),(0x113cd313f3a69db6730,18,50),(0x1f234d8c38977f0e040,18,54),(0xe03fa35cc632e6830e,18,56),(0xf0c61bb8698aafd00,19,29),(0x15db1c4ddea803a584,19,43),(0x6dab5499bffb738d8c,20,46),(0x7259d65d19916febe,20,48),(0x98d36c941358b65064,22,22),(0x1740e190638b9f37fb6,22,48),(0x568cc10571bec4d4a,22,52),(0x2910907529031448362,24,34),(0x1574f7fc8589ee5039e,24,36),(0x11675856c6d3f0f965,24,39),(0x1718ca6388b09cfd60a,24,46),(0x3502a3a5766d75d54b,24,55),(0x103e1519ecb0e5c487e,24,56),(0x45981b12d512a2ec7c,25,29),(0x37e02234ecfa98c7e8,29,33),(0x180cc354e50f30f67b4,29,36),(0xeeada372d2f79ea926,29,46),(0x554827bae93159a656,29,53),(0x25d08dc55d2e466cdf2,29,54),(0x1549d86dcf8286de350,29,56),(0x1189a748c07933e07c,31,45),(0x1015b2e975f084886ba,31,56),(0x923fbd00dcae30d3f4,33,36),(0x957d16f8e5bbff13c4,33,43),(0x1c0222bf07e85de6ee,33,45),(0xc146b140dda1d7e5a,34,48),(0x27e50ddadc54a4dfe6,34,52),(0x1cf29f99ebc4a5ae8c8,34,54),(0xd05c2303937d3d9335e,36,47),(0xcfaf96050184d3053a6,36,54),(0x22f82d49644005d5a,38,43),(0x18ac67a3d26e91825c,38,45),(0xa8af41570131b4425,39,43),(0x1bc9c02629da8e15c2,39,45),(0x22594ba34df44c228,40,45),(0xfa557dfcb887345f4,42,43),(0x1de41b9ef8e0b732b4,42,45),(0x42b4343480891df47af,44,54),(0x29e81a52eb699ecb0e4,48,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf4ef3afdb6321d44c,![0,0,1,-1,-3,4,0,-3,-3,-1,0,3,4]),(0x239918f92d9df9350,![9,-1,-13,-17,13,-13,3,9,7,4,-1,4,-40]),(0x4bb15a9ccdfb0865c0,![2,0,0,1,4,-4,0,0,-1,-1,0,3,1]),(0x43253a614b96b8e06c,![1,-1,1,-4,0,0,2,-3,1,0,-1,2,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5283

namespace W113Vega13.C00.N5286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x26720,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013302]⟩,⟨2,0x1d659,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013802]⟩,⟨2,20654,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0x24761,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,99986,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5380a360a35053405330532053014240818020d1915012c02]⟩,⟨2,50096,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,33100,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,48100,0x110121000110,[.raw 2 0x35ddfd7 28 0x881360b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,9880,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,6724,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1350134012c060132020904]⟩,⟨2,99398,0x101101210001,[.raw 2 0x375ddfd 12 0x137020b0401380134013306]⟩,⟨2,0x19908,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13a02013202]⟩,⟨2,16643,0x110010201110,[.raw 2 0x35f7f57 16 0x13801340133012c012b0a0137020c04]⟩,⟨2,25062,0x1110010201110,[.raw 2 0x15f7f57 12 0x13801340133020b08013702]⟩,⟨2,58418,0x111021000011,[.raw 2 0x357dff5 25 0x12c0205380a360a35053405330532053014240818020d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5286.length) := [(11966,0,0),(24622,0,1),(24527,0,2),(25184,0,3),(24722,0,4),(25665,0,5),(25266,0,6),(24055,0,7),(24349,0,8),(24502,0,9),(25214,0,10),(24562,0,11),(24887,0,12),(13090,1,1),(24328,1,2),(25245,1,3),(25946,1,4),(23886,1,5),(24254,1,6),(24870,1,7),(24664,1,8),(24689,1,9),(24098,1,10),(24984,1,11),(25182,1,12),(0x755f1,1,36),(12375,2,2),(24881,2,3),(24513,2,4),(25415,2,5),(25050,2,6),(24448,2,7),(24673,2,8),(24723,2,9),(25048,2,10),(24547,2,11),(24800,2,12),(0x3abf3e,2,36),(12316,3,3),(25068,3,4),(24100,3,5),(24471,3,6),(25203,3,7),(24972,3,8),(24894,3,9),(24441,3,10),(24996,3,11),(0xd46d9,3,12),(12812,4,4),(23984,4,5),(24489,4,6),(24889,4,7),(24699,4,8),(24680,4,9),(24340,4,10),(25090,4,11),(25017,4,12),(12336,5,5),(24784,5,6),(25403,5,7),(25328,5,8),(25202,5,9),(24904,5,10),(24877,5,11),(24389,5,12),(12384,6,6),(25078,6,7),(25008,6,8),(24971,6,9),(24846,6,10),(24796,6,11),(24602,6,12),(12093,7,7),(24433,7,8),(24531,7,9),(24994,7,10),(24643,7,11),(24972,7,12),(12298,8,8),(24635,8,9),(25049,8,10),(24633,8,11),(24861,8,12),(12366,9,9),(24992,9,10),(24686,9,11),(24813,9,12),(12420,10,10),(24740,10,11),(24640,10,12),(12353,11,11),(24949,11,12),(12404,12,12),(0x685cc,12,13),(0x567bc,12,24),(0x7b113,12,29),(97940,12,47),(0x1860de,12,48),(5267,12,50),(0x2ce0be,12,53),(0x30d134,12,56),(0x1b3a5,14,29),(0x3084d,14,46),(0xb2506,14,51),(20858,16,48),(36632,16,56),(93575,18,29),(93241,18,43),(0x7edcb,18,54),(1935,24,29),(0xe74ad,24,34),(0x6e7d8,24,36),(0x1a52e,24,45),(0x3d358,24,46),(46691,24,51),(0x876ed,24,56),(0x30116,25,36),(0x106817,29,36),(0x35090,29,43),(0x3b49a,29,46),(0x3c6ea,29,48),(0x56b69,29,56),(0x31f1a,32,36),(0xd76f7,34,43),(0xc10b3,34,48),(0xceca1,34,54),(966,36,41),(0x9cdfa,36,46),(0x1bc115,36,52),(0x136899,36,54),(0xbe416,36,55),(0x368423,36,57),(28104,37,51),(2528,39,45),(8295,39,52),(18338,39,54),(39852,40,51),(79882,40,53),(6079,40,54),(1948,42,46),(0x11b316,43,45),(0x77921,43,46),(0x4b645,43,47),(0x40bbe,43,50),(0x16370d,43,51),(0x4f8ec,43,52),(0x11a62c,43,53),(0x24495,44,54),(0x6436e,45,45),(0xcc24e,45,52),(0x441a4,45,58),(0x33597,46,47),(0x41336,46,55),(0xfe17e,46,57),(0x39b69,50,55),(0xe4b09,51,51),(0xf39db,51,54),(0x906ff,51,55),(0x1cbb4,52,52),(0x965a4,52,56),(0x17d924,54,58),(0xc629e,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(969,![7,-40,12,-12,-30,24,12,-1,6,5,15,-7,-10]),(97350,![3,0,1,-3,0,1,2,-4,-1,-1,-3,3,3]),(348,![40,-4,17,-22,-5,-34,-15,32,20,14,-14,11,-10]),(0x20475,![2,-1,1,1,1,1,-3,0,0,-4,2,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t5286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5286

namespace W113Vega13.C00.N5287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa14d49edffe28ff560,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xdf56bacf8de2aa72e4,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53a0a360a3505300a2406180210020d1411012c02]⟩,⟨2,0x1103176f933da216b0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020906013102]⟩,⟨2,0x557d60de6ba1f5cc10,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xba89dbe7ec3cf2954c,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013802]⟩,⟨2,0x8568d0f8b4df10da28,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a0209040131020c04]⟩,⟨2,0x2f1fe96e56f770cb30,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0xf4eef96902cc3baca8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013302]⟩,⟨2,0xab393fc07a8a39000,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0xaf63da053fd2df09c,0x110101020110,[.raw 2 0x35ddfd7 25 0x53a14360f350a340a2d052b0a1d04180211040d1915013002]⟩,⟨2,0x1a4a213a5235e705f0,0x110121000110,[.raw 2 0x35ddfd7 28 0x881360b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x500e792fbbfeda667c,0x1010010201110,[.raw 2 0x1df7f57 12 0x13801340133060137020b04]⟩,⟨2,0x430c61a48442d0d9cc,0x101101211001,[.raw 2 0x375dd7d 19 0x53a052c052b021c021b021a04120f0f013402]⟩,⟨2,0x57e122a53725de7fc8,0x110012000111,[.raw 2 0x35f7fd5 10 0x13102013a020c020906]⟩,⟨2,0x3533c366ba3e4ad540,0x111012000111,[.raw 2 0x3577fd5 25 0x539053705360a2c052b021b021a0216040e1413013a020c04]⟩,⟨2,0x9234b82c6824690c9c,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053a0a360a3505300a2406180210020d1411]⟩,⟨2,0x27de6f08cfb819148,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5287.length) := [(0x25914a50c17ed20a708,12,13),(0x40c58c0a098a1ea390,12,18),(0xa8f43cb9f6df258108,12,19),(0x12d70b3e32e761704c8,12,24),(0x5473d5b59a6169c6120,12,26),(0x78225850a4cceea32c,12,53),(0x4bd72a73eb33ed4640,13,18),(0x11a7ffeee966c65564,13,53),(0x4731321413911f36a8,14,14),(0x13c170f858eabbc1368,14,18),(0x10581a9f661676da09c,14,45),(0x1512bae5f07f678a80,15,45),(0x141133938f0d383868,16,29),(0x117d6919c3fe7b05da8,16,43),(0x91b794f60b951a6fec,16,53),(0x11d31a7148ded665348,18,29),(0x319538918114af104e8,18,43),(0xcdefdc9a94dd819384,18,47),(0x1ac84dd4c35ec8d3eb0,18,52),(0x1f08ddc35baefea434,18,55),(0x3d575f23c66b9706ce4,18,58),(0x827c6b39b5af6ad944,20,48),(0x29e13394a3e725560a8,20,52),(0x15190ad57760f15fb04,20,54),(0xdb647afb3e5172adbc,20,56),(0x46b7a3bdfcb0841324,20,58),(0x1a1219c9503480331f8,21,36),(0x13ff151335861900bbc,22,43),(0x11f042fe50d22742620,24,29),(0x68b5298fb6f1f2fc680,24,34),(0x6024ff81f2e5637fbb0,24,36),(0xb8eb30582c0c5c3644,24,45),(0x969268a7bb38ebdb74,24,46),(0x5657c6e4efdbde6c8a0,24,56),(0x366920609e3b9aede88,24,58),(0xd88913c41c142bbd2,25,51),(0x236768e5f11c79830d0,26,34),(0x34c2e7bb7c7685c108,26,36),(0x211723a8ba440c56af4,27,44),(0xaf78765385b1c016b4,27,54),(0x22a6ac09992e120920,29,31),(0x24756ae736e1af13700,29,36),(0x143162e4e85dc1203c,29,43),(0x214521de631712b7190,29,46),(0x711bf4e99d200adfd8,29,53),(0x23633d7a4e9e3a671dc,29,56),(0x1c6c1c974f251432e8c,29,58),(0x43e33b1ffec3ba33dc,31,43),(0x11b7edf451100ee27a,31,51),(0x107dfcf9d9323c09ca0,32,36),(0xe347b64ab7900e65fe,32,51),(0x1e634ecea45f46f6520,33,34),(0x406eb98e6eff057f778,33,36),(0x34f032a32a4fcd46068,34,45),(0x729fd5a711289f97d34,34,58),(0x1f39283f9d8ab9478b4,36,47),(0x7039d7abb769c5ae628,36,52),(0xb3a979bb40d9a551ac,36,55),(0x126bed8a54206e4f0794,36,57),(0x3a43a7b3a4826580d8,40,48),(0x33e30c5ad1750f7df4,40,51),(0x471f798c5e4f1cf272,40,53),(0x203fde18b064775158,42,43),(0x923066b157a8ff02f0,43,53),(0x4932bb022b29d552d6,44,54),(0x618fbceff79d0fd6a0,44,58),(0x772ff14968aa4372a0,45,52),(0x2c28b5d71fec6d1e7d9,49,51),(0x48007d630b54991460,50,51),(0x105f244b2bac2b8ece2,51,54),(0x22dac6aafe83ae2e645,51,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bbc71db4bfa80848,![13,-40,9,-25,-26,24,15,-1,9,6,6,-4,-11]),(0x1ecd137c57355e8a28,![3,1,1,-3,1,0,2,-4,-2,-1,-4,4,4]),(0x7898edf266eda17bb0,![4,0,1,-3,3,-2,-2,3,1,-1,-2,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t5287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5287

namespace W113Vega13.C00.N5288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1c174e60c6d625d21b54,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6ea4c052c669fd2acc,0x1001010101120,[.raw 2 0x1f7775f 25 0x138020539053605350534053305320a240221061d020d1415]⟩,⟨2,0x2607071ccea66dcc50a,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b021939193402933302932e092901280a1d64166e1504a613]⟩,⟨2,0xa39e6f61def9b64ea,0x210101011001,[.raw 2 0x3dddd7d 14 0x1330201390136012b020c02090a]⟩,⟨2,0x66eb1722e889f2d3522,0x110101011002,[.raw 2 0x35ddd7f 25 0x133020f39053805370a360a35052b021d02180216040e1415]⟩,⟨2,0x2eb8c40eb342ef97ff0,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013802]⟩,⟨2,0x6d222a501ef5729f17e,0x1001210100110,[.raw 2 0x1f777d7 31 0x373914360f350f340a2e282d0a2b012a0a240e1d20180213040e461b013302]⟩,⟨2,0x40f4a5f625e472fa4a8,0x1001012100110,[.raw 2 0x1f777d7 25 0xa380a370a36053505340f2e022102180211040e1915013302]⟩,⟨2,0xff4a3043aaaa027fbec,0x110021000011,[.raw 2 0x35fdff5 26 0x1390136013306012a01290128012701261421141a461801af11]⟩,⟨2,0x7ac400c9830879e75dc,0x111021000011,[.raw 2 0x357dff5 23 0x12c020a360535053405320a301424022108180a0c1913]⟩,⟨2,0xf40a68348151e3ef6b2,0x110101010021,[.raw 2 0x35dddfd 25 0x539053605350534053305320a240221061d020d1415013802]⟩,⟨2,0x5fd6908580d75e535d6,0x1120111100,[.raw 2 0x3f5f55f 29 0x539053805370a360a33052b021d061802160a13013901360133020c08]⟩,⟨2,0x20e860f21e7437285c,0x1011010200111,[.raw 2 0x1d77fd5 32 0x37370f3555340f30012a3c22161d061b0a1a06182c160a0f220e01c31b013202]⟩,⟨2,0x13d4f06e1807653f61c,0x110121000110,[.raw 2 0x35ddfd7 28 0x881360b2a03290b2707b6241e216e1f01be1d01dc180a9413013002]⟩,⟨2,0x13d3c856fd72189a18a,0x1001020111001,[.raw 2 0x1f7f57d 28 0x130020881360b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x2ef0cd0f9a1457acb8c,0x1001010121001,[.raw 2 0x1f7777d 23 0x130020f360535052f052e052b0221061d02180a0c0f13]⟩,⟨2,0x3f90abf621f05ec0f20,0x1001010110021,[.raw 2 0x1f775fd 25 0xf390a340a300a2b0a24061d041a04190218040d2315012d02]⟩,⟨2,0x27217c29d0c2691c30a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0x40eb7fc9c3275d35652,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x5695033ad973cc81f22,0x1001210110001,[.raw 2 0x1f775fd 25 0xf390537053605340f33052b021d0618020e0a0c0a15012d02]⟩,⟨2,0xee2b3a8831d8d5c37a,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d020f390a340a300a2b0a24061d041a04190218040d2315]⟩,⟨2,0x3e2086078896bdffd52,0x101101210001,[.raw 2 0x375ddfd 34 0x193901fa371932642c01fa2b042a01280a1d2812140e280d02f71701380134013306]⟩,⟨2,0x1d4f2e36669e77087b2,0x11011200011,[.raw 2 0x3d75ff5 31 0x5390f370f3605340a3305320530052e052c021d061602141419012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5288.length) := [(0x7a3a3bd3cbd97b9d4d8,12,13),(0x2aed094486a4d41acc4,12,33),(0x6fd7121191f3a45f124,13,13),(0x966af908c837473c010,13,18),(0x92ab5ec09574cfd2d98,13,29),(0x1778fce1ce4b176df67e,13,45),(0x13a1c9b288d93d3f5fcc,14,14),(0xf9b969323b642a0258,14,31),(0x20251c382a89b5982ecc,14,51),(0x48a466cc2ee9dcda9c0,14,57),(0x1081cdfdae7eb1ba4460,15,43),(0x764b5aee43afd30a9e8,15,53),(0x42ad88aa71d30ffbb2c,17,17),(0x62e96c1e1ffb49a4b4c,17,46),(0x41e00221f0d53d313be,17,50),(0xa6b1d5aa1c8fa7f53ee,18,54),(0x531077c9c212cbecba4,19,29),(0x8fe83a23e460b59ade6,19,43),(0x803503ac5f14403e7ec,20,24),(0x8247bc0a25a9cb9521a,20,47),(0x27d91e241eb7085b3e4,21,52),(0x1bd9ed5c2c028fe3ffb0,21,57),(0xb2580b7a398c6d2080,22,22),(0x3ccbea21063d603c22,22,39),(0x622d94d3f2efaa0be,22,40),(0x2608abca0d35fdbd67a,22,57),(0xaf6559d5481706b1c84,23,29),(0xa34a28f408153f00c82,23,47),(0x4dfd871f31ea01b48b6,23,52),(0x8aaa96d8c4ccaa8f4cc,24,24),(0xbfc7e32c9b0eedd2b0c,24,29),(0x1540e61634c9d693bac,24,38),(0x24f7203cb0a64cf7df8,24,40),(0x10f4384bbefffe6b3a0a,24,47),(0x299526c1b030fe500628,24,52),(0x6af0e3a73428574c7c6,26,43),(0xc95db4ffd398d4e73ca,26,50),(0x4ef1a7c9f39e13149e50,26,57),(0x79db8c845b39612f88,27,57),(0x42f761fa7022fac3cac,29,29),(0x37f4b965f3fe79a7a028,29,36),(0x88654a2094a241c3b6,29,41),(0x182196673ef3b7b4c352,29,46),(0x19ac90d99ac0680a3b62,29,50),(0x2c232cc8a43ff556284,31,51),(0x13164e98b9d575d0ab50,32,32),(0xbc5b57ca2bf95688314,32,53),(0xca1a2378b2ba8241d0a,32,55),(0xe66101dbf9eb222f7ba,33,47),(0x1f99a9b13f79bdbd02ec,33,51),(0x1ab4b4abe737b759cfd,38,45),(0x5ad651794e0f8e6350,38,47),(0x7b759606acabb582db6,38,51),(0x20b5cff7eee765c5074,38,55),(0x142f0f2b4a1592a9fd7f,38,57),(0x44a6a916c2d88af9e4a,39,45),(0x56486d9b543cd936ac1,39,47),(0x8beb6ea4cb2f424a5ca,39,54),(0x2db65f7ecef472ef75c,40,51),(0x17d3d6c82457f44a290,40,54),(0x961b1d2c588cef1638,41,45),(0x16eeac8c384ae2a2866,41,53),(0x9ff9afc1945d29279e,42,47),(0x193696b659cd826588d,42,53),(0x377095a94ed8bebf5b4,42,54),(0x15c40f875c5c72aca62,42,55),(0xcfd3fee427294f1c625,43,50),(0xdf6a895953bdeaecffd,52,53),(0xb56d6aecd611674943e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5288

namespace W113Vega13.C00.N5291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x66620375e0343b865862,0x120101010001,[.raw 2 0x37dddfd 19 0x13602053705350534021a0416021402110f0f]⟩,⟨2,0x37134eab3a4c0c5e8e,0x120101011000,[.raw 2 0x37ddd7f 21 0x1370205340a22021d021802160215020e0a000f11]⟩,⟨2,0xb55f1ea9a780ceae848,0x110102001110,[.raw 2 0x35dff57 12 0x12d0201360130012e020208]⟩,⟨2,0x296cfa3d690b74baaa3e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x14a8785efcd758f7a556,0x110121000110,[.raw 2 0x35ddfd7 31 0xa360f350a3414310a2e142d0a2b2824021d041b0a18020e020d2d1b013002]⟩,⟨2,0x24b5b243802d6d4e9bee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20416ac5dce7fa085c4a,0x1001020111001,[.raw 2 0x1f7f57d 31 0x130020a360f350a3414310a2e142d0a2b2824021d041b0a18020e020d2d1b]⟩,⟨2,0x11b5e8306d2fb0053e26,0x101101210001,[.raw 2 0x375ddfd 18 0x136012e012b020902000a01340130012d06]⟩,⟨2,0x112041afdca06e81b074,0x101101211001,[.raw 2 0x375dd7d 10 0x1320209020006013402]⟩,⟨2,0x214d70a23e884e08b0ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18de6ef85b7e86717e6,0x1021010101110,[.raw 2 0x1f77757 19 0x53705350534021a0416021402110f0f013602]⟩,⟨2,0x3225e5f59f85e15c5316,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110136012e012b06]⟩,⟨2,0x74e637d4c2787e860d0,0x1010010201110,[.raw 2 0x1df7f57 18 0x1340130012d060136012e012b020902000a]⟩,⟨2,0x3a1858bd1a5d4a8fba4,0x1011010201110,[.raw 2 0x1d77f57 25 0x53705350534021a0416021402110f0f0136012e012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5291.length) := [(0x19693115a8b0118151978,0,14),(0xdf0a21db151769cb4194,2,18),(0x3364879e98eb635011602,2,53),(0xfbb91339474472ba3150,3,54),(0xb6b9d4265e292db4d690,12,26),(0x145e94afbab99a7891eb8,12,31),(0xd6c18d9077d85efd7842,12,46),(0x8a73c5890d5006213ee,13,43),(0x3eee5954da2748e54f0,14,18),(0x478da6bf0d81dfc3086c,14,19),(0x4f84e01874a6ad7d4610,14,31),(0x8725b1f44f17fb898ec8,14,36),(0x82f87a8476085ab27a34,14,48),(0x2871f628f9351979a594,16,45),(0xb9a9b7fc3af5d950bc8,17,43),(0x4089501820b6520fc98,17,53),(0x30d7eaac16b2eb84372c,18,24),(0x4c09f7d8905763838684,18,25),(0x4125e368624c19c4174,18,26),(0x1075cabba5ec4b7698aa2,18,43),(0x284db25ced0dd65e3426,18,46),(0x525bf914bc7a1c645456,18,52),(0x10eb952520a604229af76,18,55),(0x1b84592e1d0f6c47300,19,43),(0x1e24c8cf651c0efc0764,20,55),(0x2d51b0291acc954a031a,21,53),(0x2c654efc72d514a53c30,22,22),(0x51161b5091d66255709c,22,52),(0x1fa23e945287bae60428,23,53),(0x138b29b31e7e93c63ff30,24,34),(0x216d1ee711b1c27301cec,24,36),(0x208f639d2d008c117f2,24,39),(0x10e3cbcef003e5993e2,24,40),(0x27401a506485e22dcca,24,42),(0x37aad3d74fefb9da0bc0,24,46),(0x9d6a40014226b9cbfd16,24,53),(0x3b6bae335e05b216a212,24,54),(0x252baaba10b4785445dc,25,29),(0xec865a4f5102a6974ee4,25,36),(0x3fa2a82abe76c0cecaf2,25,43),(0x791b30bd0c7258e7fdc0,26,36),(0x32c46c03305ad806e2c,26,43),(0x3245f687e6f61013244e,27,43),(0x42473331def2d1f3e8a,27,53),(0xe9053d1dcfdc6f2c44c,29,29),(0x3d841a74e8c00612467a,29,45),(0x4b437f23b3c1f27c832a,29,46),(0xb20bc47c137e89b863ba,29,49),(0xc65572c442a12e4b3934,29,54),(0x202ea8f808c4cf1e4326,31,43),(0x83507c1c4aa577a5d358,31,53),(0xd106e9ad06e0be639c72,31,55),(0x24c9db35e16527efcac44,32,36),(0x2e3aad10e75e3079a13e,32,43),(0x348f5ce4b079d9c52f98,33,36),(0x1080bff73f03e682dd2e,33,43),(0x4f2771dde59d7652816c,34,49),(0x14a14bb33dec627bd921c,36,49),(0xa7280afc6d1d3bb40afe,36,52),(0x3e2beff49ec597c2d23e,36,55),(0x23ada57b13185429ab0,38,43),(0x189b24eb1c596e53b9ff,42,45),(0x1fa5d87fc0a9765f29fb,43,43),(0x9dd094e0ebbd576e90d0,43,49),(0x81edc449bc9acc56ce0c,45,45),(0x18cb7fbde8de6d6b101f0,45,52),(0x19db4683fb43c211eb51,45,53),(0x11442e0499c13eb45f4b7,45,55),(0x126e2bd5ab64a892e888d,46,53),(0x31a1518493d231e6344be,48,54),(0x126e2bd5ab64a892e888d,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb19d644f5c28fdc9b00,![1,0,1,2,0,0,0,-1,1,-1,0,-1,4]),(0x51e5dc971af5124844,![22,14,-16,18,40,-28,-16,-4,-16,-11,14,22,1]),(0x59afd8f65f91760e0c,![12,16,25,37,-23,15,-40,39,-25,-15,16,-31,-29]),(0x854257d2fefbd40992c,![3,0,3,-2,0,-1,-1,1,2,-4,0,0,4])]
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
theorem conclusion : AffineWireTree.Solves t5291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5291

namespace W113Vega13.C00.N5292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2213e1f43e17add542078,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0x5c92efef4c671401579ca,0x120101010001,[.raw 2 0x37dddfd 25 0x136022835232f052e052d052b01270c1a021812160a0c4b15]⟩,⟨2,0x80d4b7e0134e49ba1cf3c,0x110101020001,[.raw 2 0x35ddffd 21 0x136020535052f052e052d052b061a0218020d0f11]⟩,⟨2,0x16b52cd13791b497b1e58,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x4abde067b2a8431e07d42,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370136012d06013002]⟩,⟨2,0xbc1f0a5969b26cc44912,0x1001010101112,[.raw 2 0x1f77757 10 0x1370130012d06013602]⟩,⟨2,0x152916da82af9f1e1fbb2,0x1001010121110,[.raw 2 0x1f77757 21 0x535052f052e052d052b061a0218020d0f11013602]⟩,⟨2,0x322c8dbdb07b3a3b5db64,0x1021010101110,[.raw 2 0x1f77757 25 0x2835232f052e052d052b01270c1a021812160a0c4b15013602]⟩,⟨2,0xa00473131109bf85e384,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020904013302]⟩,⟨2,0x35e3ff8310952a7f8c16e,0x110102001110,[.raw 2 0x35dff57 12 0x12d0201360130012e020208]⟩,⟨2,0x1c02770f7b6d711544faa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4d7b71f37c94afcd15d90,0x1001010111002,[.raw 2 0x1f7757f 10 0x1300201370136012d06]⟩,⟨2,0x1bf7b864cac87ee6dfa9c,0x1001020111001,[.raw 2 0x1f7f57d 31 0x130020a360f350a3414310a2e142d0a2b2824021d041b0a18020e020d2d1b]⟩,⟨2,0x3979da4af1dfa4ff8f06a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3ab86164904dd41e463cc,0x1011010200111,[.raw 2 0x1d77fd5 21 0x4637193619340126121d1c160815080f7311013202]⟩,⟨2,0xec002d752b0dec4c7528,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110136012e012b06]⟩,⟨2,0x29d360652fd5eb785cf5c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x29dd6a7def23d68287646,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x232148e1e969d2d870daa,0x101101210000,[.raw 2 0x375ddff 18 0x136012e012b02090801340130012d020008]⟩,⟨2,0x147e6b009794b92941628,0x101101210001,[.raw 2 0x375ddfd 16 0x1370136013202090801340130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5292.length) := [(0x156d5ed12efd0ba5042e34,12,14),(0xbe9623364d0bd84567e10,12,17),(0x18118014fb23b05971ba60,12,23),(0xda277fd2dada5993d0efc,12,25),(0x13ec392c135e3e3251e770,12,31),(0x131ee9f8dbc605a366968,13,18),(0x7621bba7af6ba5564fad0,13,55),(0x466a884c9a6a0ee50168c,14,16),(0x3cd96d640361bd6236c50,14,18),(0x1f08d51909e3493795238,14,19),(0x92b8e059131081c13348c,14,29),(0x2b3bc75c7e48a217fdfa0,14,31),(0x23a6d2ef1516d93a8779d8,14,36),(0xdefc6b780cd65e5d9a250,14,45),(0x10b1da1f245094fab46314,14,55),(0x57baf5c974b6c1b31146e,15,45),(0xa43ff3675cd3bba678f42,16,45),(0xc872c54fddd636e5a4a8,16,46),(0x861f98aaee8e572a238ec,16,54),(0x34d78df95e74997288430,17,18),(0xb3f70de72a1834b7df3da,17,43),(0x1d2e96a8fb535abd1bf52,17,53),(0x9ad506875a1d096db6654,18,24),(0x7aa83eb91d67160550344,18,25),(0x521512a74d064c41e1ff0,18,26),(0x2491b5807cb169cf3e7cc,18,32),(0x6e73107cca9e0a2332960,18,35),(0x57a071726a4d608378006,18,43),(0xe19cf76704757c0482fe6,18,52),(0x5d4d05a1e27fb88f9578a,21,53),(0xd656c164e6bdb1ec285d2,22,52),(0x176358d595b15f661382f0,23,53),(0x4517251844b21b7b96734,24,29),(0x1d10e15574c157982b08d8,24,34),(0x4948d348faf449dda08308,24,36),(0x17ac26e315ccd46373144a,24,45),(0xc1fb9d88f8e0d15cf84c6,24,46),(0x17e70348ff695faf87644c,24,53),(0x214753ccaf000512835f3c,24,55),(0x52b1693ae607ccb251b3e,25,53),(0x3894a8be9a9664fdb16ee,25,55),(0x3f0d07e10daae137d5ce0,26,53),(0xad0f39af86b88f7994ffa,26,55),(0x42b2525872173bab512c4,27,53),(0x139b9a1815b73ec8c41b22,29,46),(0x146a64b3b3a95763037966,29,49),(0x25dd23be378682b98f66f8,29,54),(0xfa6ec6ff6a325abf2918,30,53),(0xb615388da2e29aae0a2c,31,45),(0x7ce76ac99720b356bf4dc,31,52),(0x304dc3aa2ef8c5b04087e,31,53),(0x2d9f65aa57d5441625fc74,32,36),(0xa437d144780b07f607666,32,43),(0x27b188ac94f711f5d7d60,33,36),(0x224b5dd4739730c0c4892,36,38),(0x49a443ab77149300c4515c,36,47),(0x43bfab7df874e1557ce5,38,45),(0xf61574e5766b6ba6fd0c,39,53),(0x284b71dc747eb0a24990,40,43),(0x2e55fa9a6d980e0d138af,40,48),(0xf11a567ad8dea97964f1,42,45),(0x196d8ba7f2b5a47a37461,42,53),(0x1cef74dd49362c4b0fb70c,43,46),(0x71de95d78b35ab88816c5,43,50),(0x4951f788d87226da15182,47,55),(0x1c17c42871bea2c71dc5d,48,54),(0x6f6fb31a2bc97b9a452a1,51,54),(0x3a9a92f9648bc9fb207adf,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1000e63e547cb0cc6440,![9,40,-4,2,31,-24,-8,-7,-6,-1,-27,18,7]),(0x96c595f1b8382e479c0,![38,-2,20,26,-5,-9,-29,40,-34,-30,28,18,-11]),(0x7aa68425b65e5377eaec,![2,2,3,-3,-1,1,-2,-1,0,1,0,-2,-4])]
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
theorem conclusion : AffineWireTree.Solves t5292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5292

namespace W113Vega13.C00.N5295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe0ad5fa146c6cbab0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1498aff10303cf675e,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0xb214053a3cf178f0e,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,0x242ff1c88adbf7214,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013702]⟩,⟨2,0x4e5a5a6246061cba6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013302]⟩,⟨2,0x27cfa1242f74364ae,0x110101020111,[.raw 2 0x35ddfd5 23 0x531052f052b0a240221041d0219020e0a020f13013702]⟩,⟨2,0xdb074b557b4bf8036,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0x14962ba0ff3aca99bc,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa370a24011d011b0118011401120a0f013102]⟩,⟨2,0x850e71f2eeec3a54c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a657fa2adf98d0de,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xb137472654fa6a6e4,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a22021d021802160215020e0a000f11013202]⟩,⟨2,0x32b1d15a9ff5bfd28,0x101101211000,[.raw 2 0x375dd7f 10 0x1320209040134020004]⟩,⟨2,0x451569eea29689bb8,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1340209040132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5295.length) := [(0x53c9355724c6244610,0,14),(0x26df051ac28f4df68,0,40),(0x171410e3f4704ea050,2,18),(0x21ec134910a0806c70,2,34),(0x3212aa0bc40505da70,2,53),(0xd093bf4ca826cdc64,9,29),(0x5f77cdc908496bd2c,12,25),(0x76def4631ea24661e4,12,26),(0x3a3a276eb545588234,12,33),(0x1f98b1b43faf37c68c,14,18),(0x2335b60faebf52bb0,14,19),(0xa95c8c7be3bfdb6c4,14,22),(0x8f98c150ee403ebdc,14,31),(0x28a44f1a45c4070edc,14,44),(0x149bc26599a59509d6,14,45),(0xa78e29a30e61168ba,14,46),(0x72824b18503a3e70a,14,54),(0x104195d1593bb06588,16,45),(0x23643e4e11c7c1ef48,17,36),(0x224304356929135a24,18,25),(0x454426c78e5f6f55c,18,29),(0x5dc9f44d2d316f58c,18,32),(0x802ced86651b45094c,18,43),(0x178c5cff2ff9692fc,18,47),(0x4d6c5d2fb0461a7092,18,52),(0x68f4df286cbc25d72e,18,56),(0xae2f7e6c45709d18,20,24),(0xa7e7b037ee0c21990,20,52),(0x138e6de836c6f359e0,21,34),(0x25c5afc26cffff787c,21,36),(0x13c612cb333754807c,22,34),(0x129955e0645b68a8d4,22,43),(0x19b0898e028013b5a0,22,52),(0x8d1cd630b72092396,22,55),(0x14afef4afa3788e544,23,29),(0x11c55c3cf568b768a8,23,36),(0x7202c1bba8dac06a4,24,29),(0x7738d9785036fc2230,24,34),(0x6937d655f37077a19c,24,36),(0x23682c87278c086072,24,43),(0x2c3565a5d5abed4534,24,46),(0x2384345d84747e2084,24,53),(0x4200463963b740c3f6,24,54),(0xea49db43feaf5ac92,24,55),(0x50169b4ccaae8d0c76,24,56),(0x2da1b9c765702dea8,25,36),(0x5f83681707075f3a50,26,34),(0x187c3c3eb5e1e8fa3e,26,56),(0x44d8ee2e469901e0c,27,29),(0x31b90540feaaaed812,27,43),(0x23c9d3d05f566862b6,27,46),(0xdec52b2c89aa4698,27,53),(0x31036df993608cc1c,29,29),(0x3a2da995232cf06dba,29,45),(0x84003b4ccae6ad760,29,46),(0x165221014a69401936,29,53),(0xd9c865c077ba27d94,29,56),(0x121d9cf58dc18916b8,31,36),(0x2ee561583c6830e2d4,31,56),(0x7cd4b4177e07a34a9c,32,36),(0x2871ed57b4c072fdf4,33,34),(0x2424f8190f82fe3d00,33,36),(0x21f24fb00ca4d35b20,33,53),(0x733cd6340d7dc9b68,36,38),(0xa5c885f1355051ff2,36,46),(0xa2524080695798ff,39,43),(0x1c4728c243f9280f6,42,45),(0x71cadeeeac2a6663e1,43,45),(0x19e2a1600abaffbe15,43,56),(0x9d44ef07bbe0a44bb8,45,52),(0x537dece4e4d780584,45,53),(0x46e4dc3d1f3c452c6b,48,51),(0x979a6543563fa26c3,51,51),(0x2cc7f28b6c61ed30b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x16473c8541ea7be94,![1,0,0,1,-1,0,1,1,3,-4,-1,-3,2]),(0xe0941cb8c2f7a8a48,![1,4,0,3,2,-2,-2,1,-2,-2,-1,0,0]),(0xcb31045c055bbe86c,![3,0,-3,-1,1,1,-1,0,1,-1,1,-1,-4]),(0x4d6f87567ce96abc,![7,-18,-19,10,40,9,-3,-19,14,19,-36,-11,20])]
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
theorem conclusion : AffineWireTree.Solves t5295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5295

namespace W113Vega13.C00.N5296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe50e83fd0fe0d0217f30,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0x23f9ba31a36f9fe2605a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xd00da7953f0e201eb22c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5ed3e939c26da7ef0458,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,0x992956b7d2a35aead542,0x120101011001,[.raw 2 0x37ddd7d 10 0x1330201380135012f06]⟩,⟨2,0xc3f9ecbb9a0f03871e2,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013802]⟩,⟨2,0x3c1a21bcea0f4e4d9448,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013302]⟩,⟨2,0x4118ac0326489ad82754,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x53733b0a5325dd98aba0,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa370a24011d011b0118011401120a0f013102]⟩,⟨2,0x21ac6db46db7ea8bca8e,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1380135012f0601380133013206]⟩,⟨2,0x6227e740ec7499daee40,0x1011010200111,[.raw 2 0x1d77fd5 23 0xa380a340530052f021d021c021b0216020e1413013202]⟩,⟨2,0x4a7d58b28af8ad9a8a0,0x101101211001,[.raw 2 0x375dd7d 12 0x13801330132020908013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5296.length) := [(0xa6b6073be5d078db1590,1,51),(0x2f7a7fce7f7e927181d18,2,18),(0xf748d6b9ebc84887fb450,2,34),(0x499dd3e68ab238bb44fe8,2,53),(0xa29ac6c5e4061c9bd34c,12,12),(0x3acfd19ee49186e86300,12,14),(0x211e515f445292798f2f4,12,25),(0x3ee05bab8646c05862c1c,12,26),(0x2242f1d00010cd3eb3018,12,33),(0x34cd9854ae7ca10d230aa,12,56),(0xd84cc0b651690d6c401c,13,51),(0x60097baf1c47bd58b9cc,14,18),(0x9d8df8ac47211e80d050,14,22),(0x59896e9cfab702167504,14,29),(0x5ac79dc7255db67ae908,14,34),(0x298b56be26d4f6493d554,14,36),(0x2defc1b45a1013f799210,14,45),(0x26d4a573240b94a2a24c,14,46),(0x6c26060989c7f8c730bc,14,52),(0x253d5e2b71a7eb057670,14,56),(0x1b1bea1b83413066076c4,17,36),(0x11d3e3546a9b3cbc96e4,18,25),(0x9fc4465849189f869008,18,29),(0xda870fbb933bf26c8c1c,18,32),(0x1b1bd9b98b67df5e42c98,18,43),(0xb2387d95892530bf5392,18,47),(0x19d97a5782069d6b8b5d2,18,52),(0x19522dc06b198e18de240,21,36),(0x453df9391fbd7a80e410,21,53),(0x171a6cb4ea04034d11936,22,43),(0x15b4c7327a4fe83428e9c,22,52),(0x13f004a1b6e883aab3296,22,55),(0x33ca88a6086d913870aa0,24,34),(0x6a414fa750854cb092bec,24,36),(0x19a44584449447312091c,24,43),(0x2124d8f1fbc9e621baa12,24,45),(0x4688cf9e7101f419ebb0,24,46),(0x292f2cc54e6b9216ad802,24,53),(0x817947bc479b63343d1c,24,55),(0xb8fe5b0874ad0b620834,26,34),(0x58d0f6ed4216d79782e8,27,45),(0x177cb979e65be2bf37176,27,53),(0xcac39d93d90ad42dc354,29,31),(0x10ad650a1dcdadcf69204,29,43),(0x67ab1587411d38f670ac,29,45),(0x1a08cdabc910482a24fd0,29,46),(0x3d2fd2735204693d5a1e,29,53),(0xf829bb3f61356edf684,29,54),(0xac441b6ae20bca14f2f6,29,55),(0x84bcc3f6f098b29103434,32,36),(0x247daf767f9e6ffbf728c,33,34),(0xc40b844c1cd95ce6a760,33,36),(0x7d58e8618ba34ae150ac,33,51),(0x1d6b752b98e957830f1a0,33,53),(0x24d13e2a899225676c5a0,34,49),(0x1b2fe11dcc42d93bb08f2,34,52),(0x56eaa61685bb51040ec9c,36,45),(0x9d156eee3bb3191ea254,36,46),(0x16b929afb89aac9f5e0fe,36,47),(0x1fddc21f603bf792006e,42,45),(0x55c2457e12f538563e04f,43,45),(0x190f975a45e780480080b,43,46),(0x7e560f61c73d971d9c50,43,55),(0x3517b5a41f16d29fa562e,44,51),(0x86b213a51a4d16ca29b0,45,49),(0x588ee783b7ec9e5b4c473,45,52),(0x24e14f8ac09c67db2154f,45,53),(0x1ec6906854e7f3be8d64a,47,56),(0xacb8081fbdba533eca8,48,55),(0x1343c6d5c4fda64ef274c,51,51),(0x416c0373e0a67ebe053d7,53,56),(0x19cf0db45b15a5c9234fd,55,55),(0xc30eb557596fb1483344,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24dc9cc111692283864,![28,-1,-40,-21,21,-5,13,-4,12,14,-13,-2,-7]),(0xe1ed8b5251924da710,![21,-5,4,-9,-32,-4,15,28,2,-40,15,6,9]),(0x4f117f162dc52f496b24,![3,4,0,4,2,-2,-2,1,-3,-3,-1,1,0]),(0x9f8069731f1cd8965ff8,![2,-1,0,-2,0,-1,3,0,0,0,-3,4,2]),(0x8eed6fe6ae2ecfe98ffc,![3,1,1,-4,-3,0,0,2,-1,-1,2,1,-3]),(0xde38d7d93cce1fbcc8,![14,-3,4,-28,-1,32,-32,31,-34,30,-30,-32,40])]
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
theorem conclusion : AffineWireTree.Solves t5296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5296

namespace W113Vega13.C00.N5298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x70306cb24ff3b4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013002]⟩,⟨2,0x5263d594d31a04,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0x44ebe33fd58488,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,0x21d62e992a0010,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x496e8a701720ac,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013302]⟩,⟨2,0x1dbef0e7e4ae18,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013702]⟩,⟨2,0x4d022939bd6a14,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380136012c06]⟩,⟨2,0x25af7de860d564,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380136012b06012c02]⟩,⟨2,0x451e6c3874b24,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012d02]⟩,⟨2,0xe544aa9cec3b0,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020904013302]⟩,⟨2,0x279b1e37171a5c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x537053405300a22021d021802160215020e0f13013202]⟩,⟨2,0x18bc2647e58360,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380136012b06]⟩,⟨2,0x4833d4847b940,0x101101211000,[.raw 2 0x375dd7f 12 0x13202090401370134013006]⟩,⟨2,0x26af0193c35b4,0x1011011200011,[.raw 2 0x1d75ff5 26 0x19347d337d2e012a032901280a1d0a193216281501fa15012b02]⟩,⟨2,0x60d15ef56ffd0,0x101101211001,[.raw 2 0x375dd7d 12 0x13701320130020908013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5298.length) := [(0x16946892fbe5078,0,14),(0x1d0befbf0b9f50,2,18),(0x5d2644c733599f8,2,34),(0xa2dcd0c70efc280,2,36),(0xfa431f11327184,3,43),(0xc771126d4e9a4,3,56),(0x341bc6fb8bcba50,6,56),(0x58a1df9bcf5760,14,16),(0x2917929b4be638,14,18),(0x14f08c0906e0d8,14,22),(0x7eff05982cd368,14,29),(0x87d7a04a5770c0,14,36),(0x151b6ffb6d23e5c,14,54),(0x587b4c74220814,14,55),(0xaac1f95deb21d4,14,56),(0x46501736009bbc,16,45),(0xc3776a9f9c18,17,18),(0xcc75c7648b2130,17,43),(0x9784e2ef790f4c,17,53),(0x37485c6318bbec,17,56),(0x6997f61fd2da80,18,24),(0x7e1e0ea72ee758,18,25),(0x102dc9ab0e04158,18,43),(0x118fa014b427ac4,18,47),(0x34e1836cef2b48,18,52),(0x96c2bdcd38e20,18,53),(0x121d1bcb766ca0,20,24),(0xf4c1c5f990344c,22,43),(0xace7df3621550c,22,51),(0x105250ac089cca4,22,52),(0xf043665f5f0ed4,23,53),(0xab1f5d00fcad78,23,56),(0x2796e06b02660,24,29),(0x191b95a7b8069a8,24,34),(0x39def12c500a420,24,36),(0x3542e0b6308310,24,45),(0x186825b925f20c4,24,53),(0x12f3cf9ee7794f8,24,54),(0x15329439285eb68,24,55),(0xef217280fea3ea,26,53),(0x992fb1b7289d80,28,53),(0x8595adaaa4ca2c,29,45),(0x9e74e0424cd7f0,29,46),(0x147672f408ba0,29,53),(0x302d4a554b1728,31,47),(0x1387b010b3859f8,31,53),(0x81e9c824f2ef4c,31,56),(0x3da4410e01d49e0,32,36),(0x6c2c00e5b6c280,32,43),(0xf27f5a9570438,33,34),(0x15bca572ba62f8,33,53),(0x64821e574779c4,33,55),(0xccd7f55cb3118,33,56),(0x1318503205616b8,34,49),(0x12ea9ef99d996f0,35,48),(0x1e5946b7c8801b8,36,47),(0xfcc00fcccdefd,39,53),(0x30bdf8083ccaa,40,51),(0x8a586ac48fb29c,43,46),(0x5a42c3ec10692a,43,48),(0x1f2a277e7450574,43,51),(0x1049249c7924f48,45,56),(0x2f69a63b11e1344,47,54),(0x2b32bb6d3cbb7b6,48,48),(0x37ed79d8dacc7e8,48,51),(0xf16c71b86ad5a,48,52),(0x4276a6f59724b2,49,51),(0x1b74b4bb66933a8,49,55),(0x5c41a14db89408,50,53),(0xf784d325c5a60,51,51),(0xa30ca428a6cb20,51,52),(0xee3ca967f517b6,51,56),(0x6f59d69f0ca3f7,53,54),(0x2d4901c617248ba,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9a3a631f7cab8,![1,4,-1,2,3,-3,-1,1,-2,-2,-2,2,1]),(0x8a1c9d16df20,![8,40,-7,18,31,-28,-13,10,-18,-18,-23,20,13])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5298

namespace W113Vega13.C00.N5300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30436,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,62588,0x110102011001,[.raw 2 0x35dfd7d 8 0x13302012e020204]⟩,⟨2,1179,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,54075,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013002]⟩,⟨2,20835,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013302]⟩,⟨2,0x30d07,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bcb2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,25723,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x19e34,0x1001010111002,[.raw 2 0x1f7757f 6 0x13002013702]⟩,⟨2,62720,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902013102]⟩,⟨2,64640,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,69322,0x1011010200111,[.raw 2 0x1d77fd5 23 0x537053405300a22021d021802160215020e0f13013202]⟩,⟨2,21411,0x1001012100110,[.raw 2 0x1f777d7 8 0x12e020204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5300.length) := [(30567,0,0),(61170,0,1),(60842,0,2),(59686,0,3),(60403,0,4),(60449,0,5),(60231,0,6),(59628,0,7),(60063,0,8),(60517,0,9),(60791,0,10),(60484,0,11),(59812,0,12),(0x19782,0,53),(30160,1,1),(59552,1,2),(61688,1,3),(61905,1,4),(60519,1,5),(59445,1,6),(61092,1,7),(59507,1,8),(59917,1,9),(58989,1,10),(60952,1,11),(61656,1,12),(30250,2,2),(61039,2,3),(60434,2,4),(60553,2,5),(59884,2,6),(60916,2,7),(60197,2,8),(60848,2,9),(60463,2,10),(60356,2,11),(60472,2,12),(0x4893db,2,36),(0xa3f29,2,57),(30689,3,3),(59626,3,4),(58804,3,5),(59990,3,6),(60885,3,7),(60895,3,8),(60792,3,9),(61393,3,10),(60364,3,11),(59663,3,12),(30334,4,4),(60192,4,5),(60649,4,6),(59620,4,7),(60281,4,8),(59869,4,9),(60322,4,10),(60607,4,11),(60240,4,12),(0xcb1c4,4,55),(0x1fa6fd,4,57),(30563,5,5),(61243,5,6),(59379,5,7),(60545,5,8),(60222,5,9),(60586,5,10),(60235,5,11),(60085,5,12),(30480,6,6),(60418,6,7),(60466,6,8),(60100,6,9),(59786,6,10),(60331,6,11),(61000,6,12),(0x306fc,6,36),(30359,7,7),(60987,7,8),(60686,7,9),(61223,7,10),(60270,7,11),(59828,7,12),(30312,8,8),(60536,8,9),(60279,8,10),(60270,8,11),(60695,8,12),(30545,9,9),(61067,9,10),(60236,9,11),(59968,9,12),(30242,10,10),(60289,10,11),(60537,10,12),(30275,11,11),(60422,11,12),(0x488971,12,12),(85448,12,14),(0x16e0ec,12,48),(0x21184,12,49),(0x41c46,12,53),(0x1f8dda,12,54),(0x584b8,13,55),(0x30c16,13,56),(34516,14,14),(0x2eb4f,14,29),(0x9cb7d,14,36),(0x1ac86,14,45),(0x1c792,14,53),(0x4543c,18,43),(0x5364f,18,47),(0x1fa7b,18,52),(34515,18,53),(0x27db7,19,51),(16048,20,53),(0x33b99,22,43),(0x778b2,22,52),(0x4b855,23,53),(0x104b2d,24,34),(0x987f5,24,36),(69055,24,44),(0x9d389,24,46),(0x81e87,24,55),(69453,24,56),(0x4c36e,24,57),(0x1907b,25,51),(46120,27,53),(0x36e85,28,51),(0xc390d,29,46),(963,29,53),(0x28d55,29,55),(0x238f2,29,56),(0x3a2e9,31,53),(0xd9c91,32,36),(10275,32,51),(0x2fe8e,32,57),(0x21acf,33,51),(31995,33,55),(0x2319f,33,57),(43244,34,47),(0x225a1,35,43),(0x149fec,36,47),(0x1645b0,36,51),(0x1785b2,36,53),(0x489eb,43,45),(0x891b2,43,46),(0x257ce,43,54),(0xf5186,43,56),(0x2580d,43,57),(0xc6c41,45,52),(0x847f7,46,47),(0xaf542,46,50),(0x34b2a,47,51),(0xf2a05,47,56),(28354,47,57),(0x1505e8,48,48),(0xa354f,48,53),(0x41518,49,55),(0xa15ee,51,51),(31586,51,52),(53674,52,55),(0x6ff44,52,56),(0x15c831,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1089,![3,40,-7,17,20,-20,-15,2,-11,-14,-14,12,9]),(973,![10,6,-13,-40,19,28,19,-28,-9,-21,-21,4,11]),(639,![40,2,16,-5,4,6,-23,-13,-20,16,12,3,-17]),(0x22592,![1,0,2,0,0,1,-1,1,1,-4,0,-2,0]),(142,![15,-40,-16,25,20,18,-15,21,-13,2,-24,3,25])]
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
theorem conclusion : AffineWireTree.Solves t5300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5300

namespace W113Vega13.C00.N5301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3bdfffe21719e20,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040139020904]⟩,⟨2,0x43336f5793aa7b8,0x100100111200,[.raw 2 0x37df57f 10 0x12b020139020c020906]⟩,⟨2,0x10e838415dd27790,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,0x10d9a7b0df3fe068,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x157f3001a730d108,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013002]⟩,⟨2,0xd2d67feac371588,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020134020904]⟩,⟨2,0x754282b8e6a4348,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1321d063978f30c8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013302]⟩,⟨2,0x3239b30b6d70dd8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013002]⟩,⟨2,0x2ccc566d6c02e50,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a39053605330530052f052e041d0218040d0a0c0f15]⟩,⟨2,0x35d5a9badd32c40,0x11012000111,[.raw 2 0x3d77fd5 10 0x1390209040132020c04]⟩,⟨2,0x520f334084bdd70,0x11010200111,[.raw 2 0x3d77fd5 12 0x13902220209060132020c04]⟩,⟨2,0x16cd13387936650,0x1011010200111,[.raw 2 0x1d77fd5 23 0x537053405300a22021d021802160215020e0f13013202]⟩,⟨2,0xd4e0dfccb961688,0x111021000011,[.raw 2 0x357dff5 27 0x12c020a39053605340533053205300a2b14240818020d140c1917]⟩,⟨2,0x6329251609bf090,0x101102111000,[.raw 2 0x375f57f 23 0x53805350a32021d021c02180212021114110139020c04]⟩,⟨2,0x57f4688faedca70,0x1101102111000,[.raw 2 0x175f57f 28 0x1e3623353c321e2f01270c1d0c1824120c110a0d460c019617013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5301.length) := [(0x826bc4231ae039a0,12,26),(0x235df7ed7218fb68,13,51),(0x10649221d06714e0,14,14),(0x7a84778a33560020,14,36),(0x16eb6f509c44d9d8,14,45),(0x2685f0c851b304c8,14,53),(0x18b4428b607ae9a0,14,54),(0x737891dcbc6a7e0,15,36),(0x23df9230e9942e38,16,43),(0x1f12c6996360df20,16,45),(0xab01e6d27f8ee00,18,25),(0x17fc247ab13db960,18,29),(0xb9639ef99851b50,18,35),(0x2335dca3559c9748,18,43),(0x49f789810a000450,18,47),(0xe1a3ed0e0b029b8,18,48),(0x2976db1bf5d304f0,18,50),(0x2800342a44543600,18,52),(0x12dbfd95396a32a8,20,52),(0x8e084809940a83a,21,53),(0xde30b33aceb7270,22,43),(0xdc057835501f010,22,45),(0x2fb1abcfcd0ab070,22,52),(0x2a8f44628706f12,22,53),(0x1deeb6cce0030c8,22,54),(0x2aee07f370328172,23,53),(0x1292a8c1a38d8160,24,29),(0x90d28728b8f77670,24,34),(0x6bab077fd1b8f6e0,24,36),(0x3d80287c89d6b730,24,45),(0x2a32a257ce28ef18,24,46),(0x3eadf8e95f4f6ae,24,53),(0x3363e59011828188,24,56),(0x2bcc64310c2b658,25,51),(0x160e9846b9de73f0,26,34),(0x1b0297bca87dddc6,26,53),(0x460a2c5a3658e64,27,53),(0x142e20e43cdabfd0,29,31),(0x267729a7ea2edcf0,29,36),(0xde09e37f121b10,29,42),(0x216f68f90f1b5a88,29,43),(0x572f6b1aecebc50,29,45),(0x3ef6ba882950dd30,29,46),(0x7584af801af11f0,29,50),(0x1a1cef2a47027744,29,53),(0x8b38e4d43e5a3f0,29,55),(0x27b7ddecaf245cd0,29,57),(0x188883b770504b18,31,43),(0x594a9f07f53a9a40,32,36),(0x409166614680a450,33,34),(0x13b77cf3f5a8f882,33,53),(0x347f8b557be05c08,34,47),(0x466eae526b7050c8,34,56),(0x114d708e6b9322568,34,57),(0x153e343ce38a6810,36,38),(0xa273e0aa50b7560,36,43),(0xa53bbc7e0facacd0,36,47),(0x17bd687d203543570,36,57),(0x1bd6495c7f7b5f,38,53),(0x116c79ecbc757cd,39,53),(0x48770dedefc6e30,40,48),(0x287ec4fa924da3c,40,51),(0x18ac57d38ce9440,43,48),(0x21cc9b9334823d44,47,56),(0x5047a8d8271782d0,48,48),(0x997d90fbf35101c,48,51),(0x8e54526c46da07e0,49,51),(0xfdc8d549561cfc0,50,51),(0x29d0cd9143957558,51,51),(0x623ccd426dff7578,53,56),(0x7b455d1efedc5ce,53,57),(0x2119c2d9ef5c0384,55,55),(0x2b1d0343060f7294,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1342fc5385a2e6a0,![1,4,-1,1,3,-2,-2,1,-1,-1,-2,1,0]),(0x998a950470e640,![20,0,8,-8,-3,-4,2,5,-1,-1,-3,-4,-13])]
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
theorem conclusion : AffineWireTree.Solves t5301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5301

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5301 : AffineWireTree.Solves t5301 goal := N5301.conclusion
theorem solve5300 : AffineWireTree.Solves t5300 goal := N5300.conclusion
theorem solve5299 : AffineWireTree.Solves t5299 goal := AffineWireTree.combine t5299 l5299 goal solve5300 solve5301
theorem solve5298 : AffineWireTree.Solves t5298 goal := N5298.conclusion
theorem solve5297 : AffineWireTree.Solves t5297 goal := AffineWireTree.combine t5297 l5297 goal solve5298 solve5299
theorem solve5296 : AffineWireTree.Solves t5296 goal := N5296.conclusion
theorem solve5295 : AffineWireTree.Solves t5295 goal := N5295.conclusion
theorem solve5294 : AffineWireTree.Solves t5294 goal := AffineWireTree.combine t5294 l5294 goal solve5295 solve5296
theorem solve5293 : AffineWireTree.Solves t5293 goal := AffineWireTree.combine t5293 l5293 goal solve5294 solve5297
theorem solve5292 : AffineWireTree.Solves t5292 goal := N5292.conclusion
theorem solve5291 : AffineWireTree.Solves t5291 goal := N5291.conclusion
theorem solve5290 : AffineWireTree.Solves t5290 goal := AffineWireTree.combine t5290 l5290 goal solve5291 solve5292
theorem solve5289 : AffineWireTree.Solves t5289 goal := AffineWireTree.combine t5289 l5289 goal solve5290 solve5293
theorem solve5288 : AffineWireTree.Solves t5288 goal := N5288.conclusion
theorem solve5287 : AffineWireTree.Solves t5287 goal := N5287.conclusion
theorem solve5286 : AffineWireTree.Solves t5286 goal := N5286.conclusion
theorem solve5285 : AffineWireTree.Solves t5285 goal := AffineWireTree.combine t5285 l5285 goal solve5286 solve5287
theorem solve5284 : AffineWireTree.Solves t5284 goal := AffineWireTree.combine t5284 l5284 goal solve5285 solve5288
theorem solve5283 : AffineWireTree.Solves t5283 goal := N5283.conclusion
theorem solve5282 : AffineWireTree.Solves t5282 goal := AffineWireTree.combine t5282 l5282 goal solve5283 solve5284
theorem solve5281 : AffineWireTree.Solves t5281 goal := N5281.conclusion
theorem solve5280 : AffineWireTree.Solves t5280 goal := AffineWireTree.combine t5280 l5280 goal solve5281 solve5282
theorem solve5279 : AffineWireTree.Solves t5279 goal := N5279.conclusion
theorem solve5278 : AffineWireTree.Solves t5278 goal := N5278.conclusion
theorem solve5277 : AffineWireTree.Solves t5277 goal := AffineWireTree.combine t5277 l5277 goal solve5278 solve5279
theorem solve5276 : AffineWireTree.Solves t5276 goal := AffineWireTree.combine t5276 l5276 goal solve5277 solve5280
theorem solve5275 : AffineWireTree.Solves t5275 goal := AffineWireTree.combine t5275 l5275 goal solve5276 solve5289
theorem solve5274 : AffineWireTree.Solves t5274 goal := N5274.conclusion
theorem solve5273 : AffineWireTree.Solves t5273 goal := N5273.conclusion
theorem solve5272 : AffineWireTree.Solves t5272 goal := N5272.conclusion
theorem solve5271 : AffineWireTree.Solves t5271 goal := AffineWireTree.combine t5271 l5271 goal solve5272 solve5273
theorem solve5270 : AffineWireTree.Solves t5270 goal := AffineWireTree.combine t5270 l5270 goal solve5271 solve5274
theorem solve5269 : AffineWireTree.Solves t5269 goal := N5269.conclusion
theorem solve5268 : AffineWireTree.Solves t5268 goal := AffineWireTree.combine t5268 l5268 goal solve5269 solve5270
theorem solve5267 : AffineWireTree.Solves t5267 goal := N5267.conclusion
theorem solve5266 : AffineWireTree.Solves t5266 goal := AffineWireTree.combine t5266 l5266 goal solve5267 solve5268
theorem solve5265 : AffineWireTree.Solves t5265 goal := N5265.conclusion
theorem solve5264 : AffineWireTree.Solves t5264 goal := AffineWireTree.combine t5264 l5264 goal solve5265 solve5266
theorem solve5263 : AffineWireTree.Solves t5263 goal := N5263.conclusion
theorem solve5262 : AffineWireTree.Solves t5262 goal := N5262.conclusion
theorem solve5261 : AffineWireTree.Solves t5261 goal := N5261.conclusion
theorem solve5260 : AffineWireTree.Solves t5260 goal := AffineWireTree.combine t5260 l5260 goal solve5261 solve5262
theorem solve5259 : AffineWireTree.Solves t5259 goal := AffineWireTree.combine t5259 l5259 goal solve5260 solve5263
theorem solve5258 : AffineWireTree.Solves t5258 goal := AffineWireTree.combine t5258 l5258 goal solve5259 solve5264
theorem solve5257 : AffineWireTree.Solves t5257 goal := AffineWireTree.combine t5257 l5257 goal solve5258 solve5275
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
    have v5257 : Valid t5257 x := by
      refine push_valid 38 t5157 ⟨negLinear l5157, true⟩ x v5157 ?_
      change 0 < evalLinear (negLinear l5157) x
      rw [evalLinear_neg, e5157]
      exact neg_pos.mpr (hneg 4774 (by decide))
    exact solve5257 x (fun j => hw.nonneg _) (weights_mass w hw) v5257
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
