import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5987 := AffineClosure.positive t5986 l5986
def l5987 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6271 := AffineClosure.negative t5987 l5987
def l6271 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t6272 := AffineClosure.positive t6271 l6271
def l6272 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6516 := AffineClosure.negative t6272 l6272
def l6516 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6538 := AffineClosure.negative t6516 l6516
def l6538 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t6539 := AffineClosure.positive t6538 l6538
def l6539 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6540 := AffineClosure.positive t6539 l6539
def l6540 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t6541 := AffineClosure.positive t6540 l6540
def l6541 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6542 := AffineClosure.positive t6541 l6541
def t6543 := AffineClosure.negative t6541 l6541
def l6543 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6544 := AffineClosure.positive t6543 l6543
def t6545 := AffineClosure.negative t6543 l6543
def t6546 := AffineClosure.negative t6540 l6540
def l6546 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6547 := AffineClosure.positive t6546 l6546
def t6548 := AffineClosure.negative t6546 l6546
def t6549 := AffineClosure.negative t6539 l6539
def l6549 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t6550 := AffineClosure.positive t6549 l6549
def l6550 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6551 := AffineClosure.positive t6550 l6550
def l6551 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6552 := AffineClosure.positive t6551 l6551
def t6553 := AffineClosure.negative t6551 l6551
def t6554 := AffineClosure.negative t6550 l6550
def l6554 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6555 := AffineClosure.positive t6554 l6554
def t6556 := AffineClosure.negative t6554 l6554
def t6557 := AffineClosure.negative t6549 l6549
def l6557 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6558 := AffineClosure.positive t6557 l6557
def l6558 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,-1]
def t6559 := AffineClosure.positive t6558 l6558
def l6559 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,-1,-1,-1]
def t6560 := AffineClosure.positive t6559 l6559
def t6561 := AffineClosure.negative t6559 l6559
def l6561 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6562 := AffineClosure.positive t6561 l6561
def l6562 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6563 := AffineClosure.positive t6562 l6562
def t6564 := AffineClosure.negative t6562 l6562
def t6565 := AffineClosure.negative t6561 l6561
def l6565 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6566 := AffineClosure.positive t6565 l6565
def t6567 := AffineClosure.negative t6565 l6565
def t6568 := AffineClosure.negative t6558 l6558
def l6568 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t6569 := AffineClosure.positive t6568 l6568
def l6569 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6570 := AffineClosure.positive t6569 l6569
def t6571 := AffineClosure.negative t6569 l6569
def t6572 := AffineClosure.negative t6568 l6568
def l6572 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6573 := AffineClosure.positive t6572 l6572
def l6573 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6574 := AffineClosure.positive t6573 l6573
def t6575 := AffineClosure.negative t6573 l6573
def t6576 := AffineClosure.negative t6572 l6572
def t6577 := AffineClosure.negative t6557 l6557
def l6577 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6578 := AffineClosure.positive t6577 l6577
def l6578 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6579 := AffineClosure.positive t6578 l6578
def t6580 := AffineClosure.negative t6578 l6578
def t6581 := AffineClosure.negative t6577 l6577
def l6581 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6582 := AffineClosure.positive t6581 l6581
def t6583 := AffineClosure.negative t6581 l6581
def l6583 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6584 := AffineClosure.positive t6583 l6583
def t6585 := AffineClosure.negative t6583 l6583
end W113Vega13.C00

namespace W113Vega13.C00.N6542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6f9ebe9588aec8a589e6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2eaf374adfb3a84934cbc,0x120101010001,[.raw 2 0x37dddfd 8 0x137020133020304]⟩,⟨2,0x2d59602de4ffd2783d10,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020304013302]⟩,⟨2,0x29a434e58f0237b7658c,0x102101011001,[.raw 2 0x37ddd7d 8 0x135020304013302]⟩,⟨2,0x8da6fd40c1d348e22516,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xec11f13d8c3b013b23b0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x762556d753785f818db0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1a739a4dbd220aae5d6de,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x51332161070491e678ca,0x102101010001,[.raw 2 0x37dddfd 8 0x135020133020304]⟩,⟨2,0x1d48106e3b0fe9439be,0x101201010001,[.raw 2 0x377ddfd 10 0x1350201330224020306]⟩,⟨2,0x1b82c2c46bcc9bc1627fe,0x1001010121110,[.raw 2 0x1f77757 12 0x133012e012b020308013702]⟩,⟨2,0x7908b6bb895421d4060,0x1001010120110,[.raw 2 0x1f777d7 12 0x133012e012b060137020304]⟩,⟨2,0x40e5f68475e8ccea4602,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6542.length) := [(0x711fbf0d2a043d9a7f450,1,24),(0x1bbbd97de5d5f07777590,3,14),(0xd716078819c558e813e,3,40),(0x136f427e8bb647e440d24,3,52),(0x139c566fef3736f978b0,13,36),(0x37a8d60c5202c270bf92e,13,50),(0x13c5f1366f49df8dd60fc,14,22),(0x1bfc3f38778ec147f2bea,14,46),(0xb765040b1c8713f9bda6,14,51),(0x90ecc82df2dad9129f88,15,47),(0x167598d17ddd04d23a98,16,24),(0x272b78f46ac249ddd2dc,16,46),(0x1cc2ea333a132397acda0,16,47),(0x117b34d9868c99662d412,17,52),(0x336a8ea9e8e0f2d1b138c,18,47),(0x62f4eca229bc0cc08536,18,54),(0x207702723d0d080b7cd8,19,47),(0x128d9515696ea47fcb6d8,20,24),(0x56f3ed126f50aa45e4ac,20,39),(0x68aa32d801f743fdeafd0,20,46),(0x415a96b01cf9232539620,21,35),(0xcd5b342bc02647e514c2,21,43),(0x1ceb636c5bc68c04b3ef4,22,32),(0x4a136ad3088f918060f50,22,35),(0x2fbe64e4c1f844837702,22,39),(0x58d36ef5ffc334476bc86,22,52),(0x2a6f2ae21c3624af8ecac,22,54),(0x1fcf1d0c24d3c3f83e18,24,39),(0x4879f9d2c9516bf122446,24,47),(0x3d9b11202464a1c155ae6,24,50),(0x38fbe1f88b7625e3f21ba,24,51),(0x7c9326f02d9f9c9b2c9bc,24,52),(0x18bc4a8619f07d4163c72,25,53),(0x1364ebc0f725690f81088,26,46),(0x2cd6977663b95654fda24,27,50),(0x2ca126ca511a08bb44546,27,51),(0xa0f973075bf3de1fc,29,32),(0x3d895741ec2f26e77191a,29,46),(0x1862700dba3c7bc739c2e,29,48),(0x2f88a7ce6647a1956a9d8,29,55),(0xfdf36d6611fdebe8f22c,31,46),(0x761ee64d939b3d0ee626,31,50),(0x217bc7bf8f6b6ad4be3da,31,51),(0x4585136438bed33e230,31,54),(0x4ffec0b70f0929a217d4,32,36),(0x4a728fbb2e400dee7bc2e,32,43),(0x64e92543fb20a57e8f6d2,32,48),(0x66147947af4e0cbd5f660,32,53),(0x939d36affaf5b3fe3a06,32,55),(0x8829ebe9d3bd01a9386bc,33,36),(0x12d12203b90eda6282f6,33,39),(0x18645df8594f9ffc886f4,33,43),(0x247bddd7ba1eb2ab99c0,33,47),(0x587835774b1523bc5f1b4,33,49),(0x1158722ed12fea49abba0,33,50),(0x2e830397aa875a5a95e88,33,52),(0x13b5ac7c4e652eb32ae7c,35,53),(0x608c093be16c6e0c6870,36,38),(0x133b5af824e13c56e2db16,36,43),(0x18999058905fbe9b23f552,36,54),(0x22ccdace78717e359214,38,50),(0x1d42cbd3a9bfa7a34c0f,38,52),(0xe5acc9eeaee1507351f,39,51),(0x6b31886e7d0c75c4242,39,54),(0x29567673b5855fcaaa95,39,55),(0xbde6b89e7c1b5dd7b45,40,50),(0x2262758360d59f788ad6,40,52),(0x3294794109bad6b00ee3,42,43),(0x3a34b63ef10196523a72,42,46),(0x161c7b186298dddf1ba7,42,51),(0x11ac28739653f4416e946,45,48),(0x26350b0d06b456c67430b,46,46),(0x29ed2606f8bbad254833a,46,47),(0x51a1d73b70fd085112f11,47,47),(0x55d2f21c74cef4b0cbe8d,47,52),(0x5582d31bcc4a16fb92082,50,54),(0x1ec796a65c01aca882d4a,50,55),(0x2c0e3806c6b03f3d02988,52,54),(0x14342f7d7a5352d3fd5b13,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6542

namespace W113Vega13.C00.N6544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,38590,0x112101010001,[.raw 2 0x35dddfd 8 0x135020a04013702]⟩,⟨2,0x1d837,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,61573,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,17962,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,69026,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,55157,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013302]⟩,⟨2,0x32117,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013802]⟩,⟨2,0x21d5d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x271ba,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013702]⟩,⟨2,0x20757,0x1010120111100,[.raw 2 0x1ddf55f 23 0x536053405331424022102200418020e0a0a0f13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6544.length) := [(9783,0,0),(21731,0,1),(19356,0,2),(21513,0,3),(21125,0,4),(19038,0,5),(19801,0,6),(20931,0,7),(20552,0,8),(20589,0,9),(19857,0,10),(21352,0,11),(20573,0,12),(9482,1,1),(21415,1,2),(19436,1,3),(19898,1,4),(21667,1,5),(21754,1,6),(19516,1,7),(20149,1,8),(20058,1,9),(21062,1,10),(20017,1,11),(20518,1,12),(9982,2,2),(21084,2,3),(20679,2,4),(19822,2,5),(19438,2,6),(21257,2,7),(20806,2,8),(20822,2,9),(20077,2,10),(20625,2,11),(20325,2,12),(0x2a2bf,2,36),(0xa0f74,2,52),(9891,3,3),(20146,3,4),(21240,3,5),(21463,3,6),(19717,3,7),(20152,3,8),(20156,3,9),(20930,3,10),(20212,3,11),(20593,3,12),(0x9f63c,3,47),(0xba1fb,3,51),(10144,4,4),(20834,4,5),(21100,4,6),(20007,4,7),(20238,4,8),(20254,4,9),(20679,4,10),(20405,4,11),(20623,4,12),(9844,5,5),(19041,5,6),(21498,5,7),(20932,5,8),(20909,5,9),(19932,5,10),(20570,5,11),(20230,5,12),(9968,6,6),(20816,6,7),(20521,6,8),(20537,6,9),(19935,6,10),(21345,6,11),(20608,6,12),(0x3fcfb,6,53),(10093,7,7),(20419,7,8),(20377,7,9),(20810,7,10),(19797,7,11),(20308,7,12),(10252,8,8),(20478,8,9),(20639,8,10),(20122,8,11),(20379,8,12),(10215,9,9),(20652,9,10),(20154,9,11),(20355,9,12),(10101,10,10),(20692,10,11),(20438,10,12),(0x3aa943,10,36),(0xd6a06,10,52),(0x140dcc,10,53),(10329,11,11),(20677,11,12),(10250,12,12),(0x148826,12,46),(0x21578c,12,47),(0x13b939,12,50),(0x7b364,12,52),(1015,14,14),(20075,14,29),(0x1cedc,20,46),(19832,21,53),(78631,22,32),(12701,22,38),(0x45edd,22,43),(0x231e9,22,46),(98399,22,49),(79278,22,51),(0x252fa,22,52),(87672,22,54),(0x43282,24,29),(0x1a42c,24,34),(0x1bdefb,24,36),(28708,24,39),(0x4a2a0,24,47),(0x5c837,24,48),(0x521b9,24,50),(0xb8c2d,24,52),(0x1dc72,24,55),(0x40f8a,29,36),(0x513e1,29,46),(0x3d6d1,29,48),(0x41f10,29,50),(0x64bf1,32,35),(0x1be063,32,36),(0x36dc9,32,48),(0x922ae,32,53),(0x146218,33,36),(13842,33,39),(0x1a478,33,50),(0x40cdf,33,52),(0x61d50,34,46),(0x4b21a,35,43),(0x28f242,35,53),(0xc5252,35,56),(0x78d0d,36,43),(0x1864d7,36,45),(0x11a5da,36,47),(56428,36,48),(0x1db059,36,51),(0x3647c,36,54),(697,39,47),(0x98ea4,43,43),(52356,43,47),(0xfad2d,43,48),(0x706bd,43,52),(0x38ded,43,55),(37185,45,52),(28826,45,56),(0xbd710,46,50),(0x648d2,46,53),(0xc57d3,47,52),(0x8df0b,47,53),(0xda36e,47,55),(0xa6b71,48,52),(0x50af3,48,54),(0x1ee6f,49,53),(0xe9180,49,56),(0x543c0,50,51),(0x9a39f,51,53),(0x2f9502,51,55),(0xa6008,52,52),(0x239c7,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(513,![35,-40,27,-29,-16,35,32,-23,-9,-9,17,-16,2]),(0x20491,![2,-2,-2,-1,-2,-2,0,4,0,0,3,1,-1]),(43685,![2,1,3,-2,-1,0,-2,1,-2,-2,-4,3,-2]),(302,![37,6,-24,16,22,-37,39,-33,-19,-19,-3,40,16])]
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
theorem conclusion : AffineWireTree.Solves t6544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6544

namespace W113Vega13.C00.N6545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,12968,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4768f,0x1001010200110,[.raw 2 0x1f77fd7 21 0x138020534052f14240a230220021f061c0a0a1411]⟩,⟨2,0x26dda,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2265a,0x112101011001,[.raw 2 0x35ddd7d 10 0x135020a020306013802]⟩,⟨2,0x1a9d8,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13701360135022408013102]⟩,⟨2,22855,0x102101010001,[.raw 2 0x37dddfd 8 0x135020137020a04]⟩,⟨2,10760,0x101201010001,[.raw 2 0x377ddfd 10 0x1350201370224020a06]⟩,⟨2,0x1ccc7,0x1010120111100,[.raw 2 0x1ddf55f 23 0x536053405331424022102200418020e0a0a0f13013202]⟩,⟨2,0x1b125,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,22978,0x101021000011,[.raw 2 0x377dff5 23 0x132020536053405331424022102200418020e0a0a0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6545.length) := [(16035,0,0),(31704,0,1),(30042,0,2),(31315,0,3),(32667,0,4),(30497,0,5),(31554,0,6),(30817,0,7),(31857,0,8),(32028,0,9),(31210,0,10),(32072,0,11),(31476,0,12),(15114,1,1),(31908,1,2),(30913,1,3),(30293,1,4),(32469,1,5),(32966,1,6),(31867,1,7),(30353,1,8),(32926,1,9),(31802,1,10),(30656,1,11),(32438,1,12),(15965,2,2),(32709,2,3),(31106,2,4),(32071,2,5),(31562,2,6),(31878,2,7),(30626,2,8),(32837,2,9),(31875,2,10),(30400,2,11),(32109,2,12),(15450,3,3),(30465,3,4),(32652,3,5),(31645,3,6),(31875,3,7),(31278,3,8),(30995,3,9),(31800,3,10),(30847,3,11),(0x489512,3,12),(0x5583c,3,32),(0x5f5fe3,3,36),(0x82738,3,47),(0x109943,3,53),(0x3ebfcd,3,54),(15725,4,4),(31205,4,5),(31832,4,6),(31873,4,7),(32674,4,8),(29752,4,9),(31853,4,10),(32160,4,11),(30370,4,12),(15672,5,5),(30829,5,6),(32011,5,7),(31328,5,8),(31287,5,9),(31484,5,10),(31211,5,11),(31453,5,12),(15320,6,6),(31090,6,7),(31225,6,8),(31486,6,9),(30549,6,10),(31812,6,11),(31837,6,12),(15234,7,7),(30875,7,8),(32323,7,9),(31250,7,10),(31458,7,11),(32145,7,12),(16477,8,8),(30190,8,9),(32085,8,10),(32403,8,11),(30281,8,12),(15793,9,9),(30287,9,10),(31190,9,11),(32520,9,12),(15747,10,10),(31903,10,11),(30855,10,12),(0x4eb5fd,10,36),(0x20860d,10,50),(0x1d46fd,10,53),(0x333b1,10,54),(15842,11,11),(30775,11,12),(16240,12,12),(0xb3fb6,12,29),(0x13ae6c,12,32),(0x2caec3,12,35),(0x126711,12,47),(0x82207,12,48),(0x1563b3,12,52),(0x1886b9,12,54),(73374,14,29),(43749,15,52),(0x9c447,17,52),(34800,20,54),(0x4132d,22,32),(52407,22,46),(34876,22,47),(22310,22,50),(0x524c0,22,52),(0x4b4b9,22,54),(0x4f834,24,29),(3177,24,32),(0x1731df,24,36),(0x5a159,24,47),(0x2b1e5,24,48),(32404,24,50),(0x9996c,24,52),(0x22bda,24,56),(6261,28,52),(59447,29,46),(0x59476,29,48),(0x484b6,29,52),(0xb03df,29,53),(38564,32,33),(94835,32,36),(0x51d24,32,43),(0x38161,32,48),(0x115dfa,32,53),(0x11e623,33,36),(3962,33,39),(0x2642d,33,47),(33793,33,48),(0x40b8b,33,56),(0xa4572,34,52),(26676,34,53),(0x26a955,35,53),(0x13ae66,36,43),(0x1a423f,36,48),(0x126ae1,36,53),(0x2251a8,36,54),(55689,39,53),(166,40,52),(59077,43,43),(0xe850d,43,48),(0xa56b7,44,53),(0x9c16b,44,54),(0x65b69,45,52),(0x100d7f,46,56),(0xc1ccc,47,55),(0x1b44f,48,48),(0x630f6,48,54),(0x19eebf,48,56),(13968,51,52),(0x15a541,52,53),(0x26e64,52,54),(0x2f00e,53,54),(0x195d7f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31054,![1,-4,0,-2,-2,2,3,1,0,0,1,-1,0]),(697,![15,-40,5,-25,-23,19,30,14,-1,0,15,-10,-2]),(135,![4,-8,20,-18,9,25,-11,-40,-8,-3,-11,12,11]),(287,![6,-22,11,38,-13,-16,13,-5,-13,-8,0,40,12]),(3805,![40,12,-26,-28,2,-29,19,-5,-13,25,-27,11,19]),(328,![18,-25,-31,-12,33,-13,-5,-13,40,-33,11,25,-32]),(1731,![19,19,25,-16,-24,-8,-13,18,2,-40,-17,7,-7])]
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
theorem conclusion : AffineWireTree.Solves t6545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6545

namespace W113Vega13.C00.N6547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7dc4666ee72aefe36228,0x101001010021,[.raw 2 0x377ddfd 10 0x1370201330224020306]⟩,⟨2,0x1031e009ffef416d478,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2b08846cf3df51d5e5a,0x1201011000011,[.raw 2 0x1f75ff5 10 0x132020c04012b020a04]⟩,⟨2,0x293df8cf7968afddaa0c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2fd85303df651484ed1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1424953d932a18274198,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2873c755bf2eb3f61c4c,0x100101010021,[.raw 2 0x37dddfd 10 0x1370224040133020304]⟩,⟨2,0xe7b29b68f12df405a02,0x101201010001,[.raw 2 0x377ddfd 10 0x1350201330224020306]⟩,⟨2,0xd17d4b2874ff6937f0a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d020136020a020306]⟩,⟨2,0x2cb42c196f17468e6d98,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340209040136020a04]⟩,⟨2,0x38c56f8e46b7eed25648,0x1011010200110,[.raw 2 0x1d77fd7 25 0x133020f36193405320530052b0420041e041d041c04122315]⟩,⟨2,0x110d5374ee3522051fc8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0xedc7f37f87f27893bd6,0x100101211001,[.raw 2 0x37ddd7d 25 0xf36193405320530052b0420041e041d041c04122315013302]⟩,⟨2,0x1905d05493f06dd1a3a,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020131022204]⟩,⟨2,0x4325a3bdd30f0809786,0x1011011200011,[.raw 2 0x1d75ff5 16 0x136013401330130012c020a0c012b02]⟩,⟨2,0x1cddc4d7cb8a76daeb76,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6547.length) := [(0x473fd9d734f7e6e056,3,41),(0x300361d9c384dcaa256,10,38),(0x31a705b35419ca8da364,12,17),(0x51bb4a4ebf4cc701669c,12,33),(0x27b48b814e7b08bdfcda,12,39),(0x40fba3661b3be78ecec8,12,43),(0x1069fa764f5c2f7447ba,13,52),(0x25f8be24b23a8354c13c,14,33),(0x4e5269ceba9daf06e3f8,14,36),(0x29be413fb8afd41cb13c,14,49),(0x3cce5f63736c6bd8e956,15,47),(0x439f3fc55e3a19783900,15,54),(0x56b07814db64f8f735a6,16,52),(0x2e9fb017a10f48477938,16,54),(0x3cfe7412895684fb4d40,17,36),(0x264444948502bf2b246c,17,48),(0x692a64e2fc2131aeb7e2,17,52),(0x7c29aeee1660eef3db8c,17,54),(0x552da00b2a5277f0531c,18,32),(0x178bdf51650f1fe04e3f2,18,52),(0x30619c1ebdb2394bd8ea,18,54),(0x55321667653c79f9c2a,20,39),(0xcb4e65e25c5049bb7c9c,20,48),(0x1b9ca2b18a5c46174362,20,50),(0x1459dd13e53a2e9a50fe,20,54),(0x1a1b76606a9c8bccc862,21,50),(0xbfae22d1253c785ad5c,21,51),(0x44b54d2e28970cd82822,21,55),(0x8f90a38781a648701f50,22,46),(0x502d0406db65b3a6d9ee,22,48),(0xacae55ddf20b12a1c248,22,51),(0x1e4b59e2f584b1f48ff4,24,29),(0x1a3b1bc04121608c7ebdc,24,35),(0x1feca3a9ba49139ecac,24,39),(0xc9311c703697a06f6b8,24,40),(0x4b590275281457a2deec,24,48),(0x238c93194547f02614dc,24,50),(0x10ea38f7e34744e3e15e,24,53),(0x11eeb3163f6ac6b2099ec,24,54),(0x797b2c63a2c32c3c8ef0,25,53),(0x53fa50db8e7887b9aaba,26,52),(0x1572b5df3617ba35e8ee,28,32),(0x1af1b856fea7e340105a,28,52),(0x1e8577ddc5f885d48aea,29,32),(0xa28e3e6074da8f9638,29,38),(0x38bb87175b354f7e5ce4,29,46),(0x1059760f50b10ff91977c,29,53),(0x15f36839e8e859f27968,31,31),(0x804e6fb59c82d640a4b8,31,44),(0x386aa8a57d310a914aa2,31,54),(0x30097efab4a6c4fef8da,32,32),(0x25cd732cee60134badd,32,42),(0x167db5f742bf8b259477,32,45),(0x43b3b240f4a0151fcfa4,32,47),(0x49ec9aa19019a06a0efc,32,53),(0x1855b69cfbc04893946c,32,55),(0x33a6949a278662437ba,33,40),(0x57568c1f6d1ae259b24e,33,47),(0x3c2270f2a534aad5fea8,33,50),(0x1ccc0205b2ad6b2d706a,33,52),(0x55b227ca13f628f6b68,36,39),(0x946a2fb57a85f59a30b,38,52),(0x48939ef1ddb336b4ba7,39,48),(0x1f46630ff7e8f7c09d0,39,52),(0xbf41b480a79b768738,39,54),(0x4c568aad0ba23825795,40,46),(0x2d51a20e8638c34dc81,41,55),(0x82907dc7362ebae2e7e,42,54),(0x1ca4d309f36b27da5e89,43,48),(0xe7b38ef2e9c4f846feeb,44,46),(0x184064ea27d350ada8cbe,46,53),(0x19bcc7130ccf071167a7b,47,47),(0x64a6c5b853e2bbed8c69,48,48),(0x9bd100caf463fb653a8d,48,51),(0x215052920b28b255bc66a,48,55),(0x6acd2233d97ab83ea545,52,55)]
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
theorem conclusion : AffineWireTree.Solves t6547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6547

namespace W113Vega13.C00.N6548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2600378a327a0d10,0x101201010011,[.raw 2 0x377ddf5 31 0xf36053419320a30052f052e0a2b0421141d021a081804130210411b013702]⟩,⟨2,0x35712cdda020e740,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013702]⟩,⟨2,0xa82fcb9edef8370,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020137012f012c06]⟩,⟨2,0x6e241507abbddac4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x137012f012c06012b02]⟩,⟨2,0x166ffe0f22e7c440,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020137012c012b06]⟩,⟨2,0xb1ffa34d0f1b54,0x1011011200011,[.raw 2 0x1d75ff5 16 0x136013401330130012c020a0c012b02]⟩,⟨2,0x6b1786fa73dac0e0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x137012e012b06012c02]⟩,⟨2,0x8634d560bf7bc04,0x101201010001,[.raw 2 0x377ddfd 8 0x135020137020104]⟩,⟨2,0x2ec403ec1fe590d8,0x102101010001,[.raw 2 0x37dddfd 8 0x135020133020304]⟩,⟨2,0x443a71b2dd98464c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340209040136020a04]⟩,⟨2,0x1be3980fe5d6f564,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d020136020a020306]⟩,⟨2,0x59ca65cd4a6470b0,0x1011010200110,[.raw 2 0x1d77fd7 25 0x133020f36193405320530052b0420041e041d041c04122315]⟩,⟨2,0x1e06d5a236416d54,0x111101010002,[.raw 2 0x355ddff 14 0x135020a04013601340133020308]⟩,⟨2,0xdbcab65556d4400,0x102101011001,[.raw 2 0x37ddd7d 8 0x135020304013302]⟩,⟨2,0xb76bfe93eaf8804,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xd1262518773cce0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1b491fe881082d64,0x100101211001,[.raw 2 0x37ddd7d 25 0xf36193405320530052b0420041e041d041c04122315013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6548.length) := [(0x17390ae7330be9608,3,32),(0x192cb57fbd8b8b524,3,48),(0xc57c218d732ca470,3,50),(0xce8f0144d25e2fc4,3,54),(0x229d2b49892bd744a,9,54),(0x1255d0d636eb43b08,12,33),(0x25b76be4f1ccbbc4c,12,43),(0x577e8eead5b21e1cc,12,46),(0x57c84623828dcfc8,13,52),(0x5f6aaa9d54d3c73a,13,54),(0x8f9c2db4a2b9c854,14,50),(0xba9c8d6680acd480,14,52),(0xd7fd639ddc02ffb8,14,54),(0x11a14e5bd118b37e0,22,35),(0x2beeaabc743fade00,22,46),(0x3aed22996ee33ef4,22,50),(0xd98a636fff3ef08,22,52),(0xa7047b5d88b216d8,24,29),(0x169722e8bb15683b0,24,35),(0xd1455d870221bd14,24,47),(0x1c931d35b12401090,24,48),(0x5c514d481af3e988,24,52),(0x130efeed3fd7d4fba,24,54),(0x3433bdd7eb463eb0,25,53),(0x2212eca4b9d3cfa0,26,48),(0x48b76cf8da00afc4,26,52),(0xc52f514fdad28d98,28,50),(0x1088c23b51a04c040,29,32),(0x1048efafe06044fdc,29,46),(0x12240e2369bb0e704,29,47),(0x18bfbaebf43a5980,29,48),(0x4c17697da3dbc1ec,29,53),(0x9b27566663a4b964,29,54),(0x24b1341c8e7c2c18,32,32),(0x8cec84734732ce28,32,35),(0x3cdd7603a5f59298,32,43),(0x160e20ffcfe5fdb0c,32,53),(0x10f34cfa34573b430,32,54),(0xc2b5d726bf10080c,33,52),(0x2d71df8daa4ee844,33,54),(0x1233fb00a2d227b8,33,55),(0x5495950de62453240,35,35),(0x198abf6a82d65e458,35,46),(0x42dde904c05a0d678,35,48),(0x10b84b87598a82db4,35,53),(0x1f5098fba06df11a0,36,47),(0x10e8a9595252d2dc,38,52),(0x1e065736e7a4edc4,39,46),(0x1d792e1663e736b2,40,52),(0x1caba02f6e4f15dc4,43,48),(0x5d7b501d4b36e1128,43,52),(0x38df093d848b4b154,43,54),(0x416833771a90abeb0,43,55),(0xb0e2aa916d794054,44,50),(0x152901964c28cc0ac,46,48),(0x26640893f59f5aaee,46,53),(0x312575fb712e1f2fe,46,55),(0x2a411dc52e4490090,47,47),(0x4cc6d94398def0ee,47,48),(0x2dc30ea4a50f3d02e,47,50),(0x212a05c701e14d846,47,52),(0x6292fb9c00fb11ce,47,53),(0x125438f351bd5f4ff,47,54),(0xa1f1b7440ac82aa0,48,50),(0x173ba710177a6ee24,48,53),(0x45a8a7a19ec39d14,50,50),(0x58dd12aaf1082a16,50,52),(0xe5d9db2e70e3385e,50,53),(0x14d3e106924e6ff21,50,54),(0x2bc3149dbd3d03a48,52,53),(0x283e8cf2b7f335c50,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2f27ae531bcb8b08,![0,1,2,4,0,1,2,-2,-3,-2,0,3,0]),(0x12f8ebb1b36e6200,![3,-1,4,-3,-1,1,2,-1,-3,-4,3,0,1]),(0x2b98e9acda5569c0,![2,0,-2,-2,-2,-2,1,4,0,1,1,-2,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6548

namespace W113Vega13.C00.N6552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2ca7b575a30b58b4,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53505340531052f142402200818140f012c02]⟩,⟨2,0xbda4ae65a9156de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22aeaf642d77f344,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x645b86bb84fb250,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x35b066ff331cb18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5d66d9b393d5ba4,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013802]⟩,⟨2,0xe3e5b8d64703ae0,0x1001010120110,[.raw 2 0x1f777d7 10 0x133012e012b06013802]⟩,⟨2,0x168828d6db1b27dc,0x110101011002,[.raw 2 0x35ddd7f 14 0x13802013701360135013301320a]⟩,⟨2,0x12ee94397cc73f7a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1bdc33e2a52c9d8a,0x101101010021,[.raw 2 0x375ddfd 29 0xa37053605330f320530052f052e0a2b0a24081d02140a011e19013502]⟩,⟨2,0x5b600209a5ab076,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013302]⟩,⟨2,0xfbd8cd69c7571a6,0x111021000011,[.raw 2 0x357dff5 19 0x12c02053505340531052f142402200818140f]⟩,⟨2,0x96d42cc3a33b22,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa380a3614350a320530052c0525021d021906151915012b02]⟩,⟨2,0x79928107a16226e,0x110101011102,[.raw 2 0x35ddd5f 12 0x137020a0401360135013206]⟩,⟨2,0x1b7faa2658aced46,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360135013206012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6552.length) := [(0x692a9c13777707bc,3,24),(0x335d51242deee67e,9,48),(0x1c9f05c8f3fa26f2,13,50),(0x8c357220e28edb4,13,52),(0x14253ca4a2a9838e,13,56),(0x16a7b3f7a70ec710,14,21),(0x48c6841370011848,14,50),(0x4162fce05bd3838,14,54),(0x31c34435dce81570,15,53),(0x143867fed0f8ae20,16,46),(0x49d9ae14a97f096,16,47),(0x1d5cb1be1a04dc52,16,52),(0x1a29dc1fc2e28a9a,16,53),(0x20cdc4b911da5ff8,20,24),(0x39aea4535c6e1f40,20,46),(0x897d86537704e7fc,20,47),(0x3ad0bf5c875f9002,20,52),(0x1f64632b7123d006,20,53),(0x2d312bd131858d88,21,51),(0x308372cc3c22624,22,22),(0x2bc0f4f18973dd7a,22,48),(0x6275a13c6e2ae10c,22,50),(0x4260cfa6562049a4,22,53),(0x36f92f55c60a327c,24,29),(0x11ea77cf6c2533e80,24,36),(0x273e0b636f3f53fc,24,46),(0x2426ddcbab11a068,24,47),(0x6902891863e0160c,24,48),(0x61f767ae6a038fa2,24,52),(0x286809e19d138b0c,26,54),(0x3bbd71b80a9c344,29,29),(0x177902b67e0fa1348,29,36),(0x27ca3d5f2c95f64,29,46),(0x9268973f6f3c67d4,29,48),(0xa04fc2ce5f34b99a,29,50),(0x5d527dcb52232ff8,29,53),(0x53902d1056b32e7e,29,56),(0x21195cc4233dfda,31,52),(0x14896f73b907d07a,31,53),(0x1805a3969c3fa320,32,32),(0x2244bf60f5000268,32,36),(0xd7e941c211d1a0,32,39),(0x59754927757fc6a,32,43),(0x6a3807d52a92549c,32,48),(0x7e545f66caa79d5c,32,50),(0x9359f968fd5b2672,32,54),(0x58668ba4551b186,32,55),(0x2f899bde6b722344,33,36),(0x17ff5ee68f50bd10,33,47),(0x85c560dab24189c4,35,48),(0x68f60ef0b2895b32,35,54),(0x1b2c687bbae89dcf0,36,43),(0x1f5a8bc0ed2c8838,36,46),(0x22f6729cb926192,38,50),(0x2ceb20a32b89358,40,52),(0x83f1070e7175110,40,53),(0x3df927957bdf8148,43,43),(0x190e31632b4aab3c,43,48),(0x4d9cf027df35694d,43,55),(0x6f34b04939d98a06,45,50),(0xafc3a011552429ba,45,54),(0x14ff69fa4751406d,46,46),(0xfc011368c754237e,46,50),(0xbe88e6c2fe31ae5d,46,54),(0x14e9a15386659aa63,47,47),(0x13a8dff9af04c4ec,47,48),(0x164702356d03b74f8,47,52),(0x32b6a57009a74abf,47,56),(0x1546bd2dbe4e64a7,49,49),(0x60f1a519dc03cfd5,49,54),(0x44bc8568ec49c579,50,51),(0x1d5547a9ae812ac4,51,54),(0x6a2a2ca240465138,51,55),(0x395e4c9463cf6f62,52,52),(0x6bbc1757f004ee9e,52,56),(0xb9341d43dbf5876c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6552

namespace W113Vega13.C00.N6553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6efda7a437b1c03708c,0x1000120111100,[.raw 2 0x1fdf55f 23 0x538053705350534052e142402200618020f1913012c02]⟩,⟨2,0x15fe44bed1148782de6,0x1001010200110,[.raw 2 0x1f77fd7 21 0x138020535053405310a240220021d041c02120f11]⟩,⟨2,0x3d45788ac6c11f10b8c,0x1001010101120,[.raw 2 0x1f7775f 21 0x138020304053505340531052f14240220081d140f]⟩,⟨2,0x17a352fd90f8ae70cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e14a99294fa09eb688,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2628044f5ecc4afd728,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x31c94e7c01fae60fb1c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2018583ddb6e32978b6,0x111021000011,[.raw 2 0x357dff5 23 0x12c020538053705350534052e142402200618020f1913]⟩,⟨2,0x1c35b88152f8019b468,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x91ba29b13b3ff87960,0x1001010201110,[.raw 2 0x1f77f57 23 0x1380203040a3605340a2c14240a230620021d020e0f11]⟩,⟨2,0x266a48f6ae4a56ba846,0x101101010021,[.raw 2 0x375ddfd 27 0x538053614320530052f052b0a240621081d041802132317013502]⟩,⟨2,0x2fe3f961a31a24604a2,0x110101010021,[.raw 2 0x35dddfd 21 0x53505340531052f14240220081d140f0138020304]⟩,⟨2,0x14c0a7a2024154a92e6,0x110101011021,[.raw 2 0x35ddd7d 21 0x5350534052f0a240220021f061d14030f11013802]⟩,⟨2,0xa294a4afb421c547fe,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x13a7ebd7df57b0a5c3a,0x100101211001,[.raw 2 0x37ddd7d 23 0xa36053505340f320a240221062002120a030f13013302]⟩,⟨2,0x1d87850484ebb66df8,0x1001011200011,[.raw 2 0x1f75ff5 25 0x3360435013408320430012f0624022302150913012b020a04]⟩,⟨2,0x176431e1f108f7f10d6,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360135013206012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6553.length) := [(0x1498eb527765347a180,3,38),(0x144badf498805d40b8,3,39),(0x28a642e1093d2e7ae524,3,47),(0x21e5c0b39f7ce7c5d486,9,48),(0x15ca56dff43e7d3ca2,10,40),(0x7c180c03be1b8c6716,12,47),(0x4eceb00a7815b741858,13,36),(0x1a6cd68afe6e4bacfa8,13,52),(0x38af4a8af4f91deda44,13,54),(0x1ceff895ce57c2f02b0,14,14),(0x2b91fd5ea62aec44264,14,22),(0x149566fa6f46d0ac8bc,14,31),(0x9906cbf9a93275f2c72,14,49),(0x1155b3ffaaaa3e1f966,14,52),(0x718a7bfd3f202ff9a5c,15,52),(0x13f51f33ea0f0d17568,15,53),(0x75a63ee5f65ea5e1830,16,47),(0x80eda2efb42e260e506,16,53),(0x7d7e51adc915ff52290,17,52),(0x16f0c5b6d2dddc069b2,18,47),(0x58413318af85ea82c26,21,50),(0xc1713c35f61eadc358,22,22),(0x6d8c7ee5274c73c8704,22,35),(0x46f834f7c3fbf337f6,22,39),(0x9ce86f97171f004035e,22,48),(0xc7d0f61519671040102,22,50),(0x83c075a2f41845232f4,22,52),(0x96ba1b21e311fe5c518,22,53),(0x247a3ffea64283e9cb0,24,29),(0x3eb57c9fead0dfd34fe0,24,36),(0xc42123a843cc16ae312,24,48),(0x62275390f5ea237ed44,24,50),(0x633d8d35ceb23198ba0,24,52),(0xdcd6a8a9d20caa04e68,24,53),(0x16a61ae26247e34ee2a,24,54),(0x18f02c98702fc6aea72,24,56),(0x7c4684dc519d55500d8,26,54),(0x3021019c99ff0c5c430,29,29),(0x3106384ef21b3ef2d9d8,29,36),(0xc79512ceebb8c87a5c,29,38),(0x915afd053de7e250,29,40),(0xac9dcf3319a38ac9060,29,46),(0x11d59cd320c386de032,29,52),(0x7d7ab17b67a365766c0,29,55),(0x579de675f4ecac15180,31,32),(0x10de72cd6d0d6d81c42,31,51),(0x4a3be2d9e8929662754,32,32),(0x10404979589b6af60a6,32,39),(0x31087f0782d8d414c72,32,48),(0x1cf664e6e3ad2cf5f002,32,54),(0x4e6aa9f60d34a57a45a,32,55),(0x1837f818892a00ba85b0,33,36),(0x11a61b6f8639ef2ff6a6,33,52),(0x1040e4adfa87ff7367c4,35,48),(0x94bd1c0e053a3b63848,36,43),(0x258547c25c4ea3fbb0,38,50),(0x29bbb240fd2d2afccb,38,52),(0xb5cac88fe989d3717,39,56),(0x54138837232b62587a,40,46),(0x156ed6a1f126ad67707,40,52),(0x3e835acea6393b97c1,41,55),(0x152a7d8f56bc681f3a,42,56),(0x1711dfeb87d82685e9c,43,43),(0x168e9b1718497bd3c096,43,55),(0x2cd10757cb9c62086c,45,50),(0xb574c6ed509c88b0ed8,45,54),(0xe2a5c922b210983898,46,54),(0x14691e0f081f406953c2,47,47),(0x175941fc12edffd56e58,47,48),(0x181a7a96a1b4cc4ab8f,47,55),(0x892a0c1c5bc57087196,49,55),(0x56aaa1abe9687f5d49c,50,50),(0xee29708cd1a9deb775e,53,55),(0xb8ba61304868b5c2937,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6553

namespace W113Vega13.C00.N6555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x385f8f399bc1af9a2da2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa4998c04b4c98ccc5608,0x1001010121000,[.raw 2 0x1f7777f 23 0x13802053605330a31052f0a2404210220021d02180f13]⟩,⟨2,0xc172659e27d655ba672,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x61c84eb1e58e8aac9792,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x30b2cf1a87be57f457c6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x29d48957693cf9bad32,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a37053405310530021f021d041502120f11]⟩,⟨2,0xdcb0ffc7356342665fa,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa37053405310530021f021d041502120f11012b02]⟩,⟨2,0x816c10f43c4aa216f2f8,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53505340531052f142402200818140f012c02]⟩,⟨2,0x75d7f7e4e1d216001c30,0x101101010021,[.raw 2 0x375ddfd 25 0x53605330f320530052f052b0a240421041d02181415013502]⟩,⟨2,0x8a9e1e98842e385cbc9e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xfbaf22e5891b008fb8a,0x110101020011,[.raw 2 0x35ddff5 23 0x53705340531052f142402210220061d14110138020204]⟩,⟨2,0x2ae9a537e30ffc78a9d4,0x1011010200110,[.raw 2 0x1d77fd7 23 0x133020a36053505340f320a240221062002120a030f13]⟩,⟨2,0x568e070ef9e93a3cb7bc,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360135013206012a012901280127012614214620141a01af11]⟩,⟨2,0x33f18f9f3dcf75cd2cac,0x100101211001,[.raw 2 0x37ddd7d 23 0xa36053505340f320a240221062002120a030f13013302]⟩,⟨2,0x67b824b3ced8895334e,0x110101020111,[.raw 2 0x35ddfd5 23 0x53605330a31052f0a2404210220021d02180f13013802]⟩,⟨2,0x2b735b433b8f1c46cfc,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6555.length) := [(0x3b52ab429d2a700b9614,2,39),(0x210f28027953c106ceb3c,3,15),(0x47a4b9d2043f471c107b0,3,25),(0x293eeb326d18c17fb7d8,3,32),(0x73ba03a846abb043c354,3,33),(0x3d5c54a454c4b6d2dc354,3,52),(0x154292853405854c5c4c,12,15),(0x24df87a5fb560280bb84,12,16),(0x164b149db65d1a19f1e50,12,33),(0x717ae0f913ef10c45e80,12,47),(0x4886feef39454fe929e8,14,14),(0x522e8e83719513c9f0de,14,50),(0x5fbc9b706f2bcc7bb328,14,55),(0x38fc90b338ed97029bd0,14,56),(0x2e5f256b25e6f01d156c,16,33),(0x1828529e1a49b3d08066,16,47),(0x10a7098b781dd73a5174,16,52),(0x1792174c14ccc288f49a,16,53),(0x5fcbee4d3e3c31eace56,17,43),(0x8cd622735252608628a8,18,36),(0x105167ef01d8155c5fa1a,18,47),(0x3715b7e5c95b4ca411ee,18,52),(0x4879b3fc037406553346,20,52),(0xa22a81a790afd35a75a8,21,50),(0x27c3ef642331e29c2e6e,21,55),(0x76566d0db3a1b787fa60,22,36),(0x1056c03f2140faea0e58,22,47),(0x15c90a33454a98ed435b2,22,49),(0x15f5a1664e4969701a1b0,22,53),(0x17bbcc2936bf87b34ae8,24,24),(0x1a1d6113382d89d526e88,24,36),(0x6a2570fea6031fb772cc,24,50),(0xead5311bb5c8df09f19e,24,54),(0x146b231d19826062f3840,24,55),(0x153cd24e9cd300d853c58,25,54),(0xb73a0b7c11a9885f37ac,26,54),(0xb8e1b644ceb483b5c10,28,32),(0x42b586d7fcc961e9d468,29,29),(0x3586922734f1eb7f7538,29,36),(0x14738a8e0bd98076bdac,29,46),(0x1911900cda514235a1526,29,48),(0xd14cb5f58216dcb2aa5e,29,53),(0x8fcda0984e2110d90132,29,54),(0x38cb3778c06c3588026e,29,55),(0x4e9d135235619d964152,31,50),(0x72cdb46bb29c35430d84,32,32),(0x190f3df22fd0bb71958,32,39),(0x8a022f0976661f89f542,32,48),(0x1871454ebc971c21ac95a,32,54),(0xfc212d21ed23fe350bfc,33,36),(0x77ecb77101241e93cc,33,39),(0x3aa35fce1ea73dfaeca,33,40),(0x13d42bbe7d120b51654f6,33,47),(0xfc3f56ba675561c0f38,36,39),(0x298bf8f5085e454aa9418,36,43),(0xcf99681ded6d668b1fa4,36,56),(0x12f1debcd7e94553fce,38,54),(0x340d86a2cf67cc22ec5,39,43),(0x1f3381db42589a8a17bf,39,48),(0xb0391b2ced1fe969f14,39,52),(0x153169f634fcb869b848,39,53),(0x1d1d9e6a376b304b0968,40,52),(0x46423aae53bdacde37b,41,54),(0xef0a726c7274fd1141f4,43,43),(0x1214e244b06ca2be59814,43,53),(0x478955233ebf69564e1e,43,54),(0x11e74eb4c62269194c434,46,55),(0x1d4592acac1a599cb82ff,46,56),(0x12431856736d487a0e4d1,47,47),(0x6fdae794c344414d1c63,47,52),(0x1f8633819986bd070acaf,47,53),(0x1e89dadf24a8ad540ef43,47,54),(0xc50c4c5a28d2edd63e66,49,50),(0xe583d162c0cdbb6dd381,51,55),(0x1299001aade59775a1d90,52,56),(0x56210d3b3b282e5a0eb9,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6555

namespace W113Vega13.C00.N6556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x22096fab573c8,0x1011011200011,[.raw 2 0x1d75ff5 28 0x1e3850371e341e30192f052c0128141f0a1c0a192015018717012b02]⟩,⟨2,0x6853f701fd678c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5b6e74390310fa,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x94ad654211a78c,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53505340531052f142402200818140f012c02]⟩,⟨2,0x4c083320ac42ae,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x3502d877afab48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3b74d3c736f68,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b021e3850371e341e30192f052c0128141f0a1c0a192015018717]⟩,⟨2,0x1e363d0cb54338,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1114c962a66dc8,0x1011010200110,[.raw 2 0x1d77fd7 25 0x133020f3814340a320a300a2b0220021e021d021c02121915]⟩,⟨2,0x5aaaae65fbaf0,0x1010010101120,[.raw 2 0x1df775f 31 0x135020a380a3623320a300a2f0f2e192b0a2406210e1d041804140213411b]⟩,⟨2,0x5544eeb03ac13e,0x101101010021,[.raw 2 0x375ddfd 31 0xa380a3623320a300a2f0f2e192b0a2406210e1d041804140213411b013502]⟩,⟨2,0x500e4a40935990,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x315643dfdbbc98,0x100101211001,[.raw 2 0x37ddd7d 25 0xf3814340a320a300a2b0220021e021d021c02121915013302]⟩,⟨2,0x275b7f5fae4190,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x419ba3685b8e2a,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360135013206012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6556.length) := [(0x13df768049d0038,3,24),(0x260ea0291478764,3,26),(0x2290061cba4da8c,3,33),(0x53e38d2b45a066,3,38),(0x66f6909a1b2fd48,3,46),(0xa4ed67e4e2175e,3,48),(0x2695560c5273404,9,48),(0x25daba11f27bde0,12,33),(0x26b34ba9ebb5e04,12,53),(0x3c946d4a809ac,13,54),(0x2e2e0aa52196f8,14,14),(0x483064779af8dc,14,22),(0x7d15830c5f2950,14,50),(0xd505a9d11160f6,14,56),(0xe22a37baf4ff2,15,47),(0x3efa6dbefd9dfe,15,52),(0x5a0a61ce960d0e,15,53),(0x33789cf3f3974c,16,47),(0x1694c1218bca30,17,47),(0x64e6224200972c,18,47),(0x16276417761195c,18,52),(0x2447b9361bca82,19,47),(0x60a30cd6343e60,21,50),(0x58906a2211420,21,55),(0x6e5705718ebc46,22,50),(0xb3f197e36b33b8,22,52),(0x10402b7f1688174,22,55),(0x104b481d404d818,24,36),(0xa01405a8372c4,24,39),(0xb1ca73b7cceee2,24,48),(0xd7bbccf27886b2,24,50),(0x12411f7f88e4ea6,24,53),(0x230b2592bed2e02,24,54),(0x3e3d2b80a6d610,24,55),(0x223ba9199438d60,24,56),(0xe4352214c29566,26,55),(0x5283f82433baa6,28,52),(0x40ed637f703120,29,29),(0xb8c93762b4f48,29,32),(0x10d51c3417108a4,29,36),(0x19113d34276ab4,29,46),(0xe41c12d89598f4,29,48),(0x75ac42d4d413fc,29,52),(0xd4f38a0782217a,29,56),(0x5061dcf0628968,32,32),(0x952cc02993b38a,32,43),(0x1790ab0c1501c6a,32,48),(0x58f5f24533779c,32,50),(0x1ec33829ed46e8e,32,54),(0x103e63b97bbe690,32,55),(0x8bb1302734ee84,33,36),(0xd552e8136550d0,33,43),(0xc532b1e3f5136e,36,43),(0x2f199c66a1b44,40,52),(0x15ae97356e680e3,43,43),(0x111decea567690b,43,48),(0x5ade080771ec31,43,52),(0x1cefb1e0b6ac7ba,43,53),(0x35df2b686a5aa74,43,54),(0x51d6cd25f657e1,45,54),(0x18276189e9a613a,45,55),(0x57e0edbc1813ec5,46,54),(0x13797c331b4f905,46,55),(0x1c7e0664ba1df46,47,47),(0x139bae28a08af90,47,48),(0x5adbc0bce84410,47,52),(0x130383d4e0fd1de,47,53),(0x166d3ac17bf7873,47,54),(0xb25c77f0e2fccb,48,50),(0x29272c99ec9da2d,48,55),(0x1cdf96c9602f9b,50,50),(0x49e91985590a70,52,52),(0x811af52787f501,52,55),(0xe0a0042b54feb,53,53),(0x116f1fede21f273,53,55),(0x10cfa46abf9f86d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6556

namespace W113Vega13.C00.N6560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcaf79cd72f734d7981c12,0x1001010101120,[.raw 2 0x1f7775f 23 0x1390223020c06053505340531052f14240220081d140f]⟩,⟨2,0x74f9182c010967c110dea,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1efbcd0f0afe3384fbd5a,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x48adfb4f7f240e784ebe2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x48e8b09cf74d0b64003c8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4a54fd5203b383c7fd06a,0x1101001010021,[.raw 2 0x177ddfd 27 0x12f020a390a380f35053405330a2414220220021f061d0a0a1917]⟩,⟨2,0x24964a4f23a91cb39ac26,0x110101010021,[.raw 2 0x35dddfd 23 0x53505340531052f14240220081d140f01390223020c06]⟩,⟨2,0x590c239c679ef772a52a,0x10110101120,[.raw 2 0x3dd775f 27 0xa390a380f35053405330a2414220220021f061d0a0a1917012f02]⟩,⟨2,0x2bd26aeb68372349580b6,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53505340531052f142402200818140f012c02]⟩,⟨2,0xe4d5c084db182fb9274e,0x1001010120001,[.raw 2 0x1f777fd 27 0x12d0219390a361435142f0a2e0a24082112200a1d040f1e0c3717]⟩,⟨2,0x272c92230ee442093ac98,0x110121100,[.raw 2 0x3fd775f 25 0x439023401330131012e032d012b042402200513012f020a04]⟩,⟨2,0x18824c45205811addf422,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020131022204]⟩,⟨2,0x106e9390bd8682cc4b1a8,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩,⟨2,0x181e5258381b1fe0ae38a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6560.length) := [(0x26ded963277ab79fababc,2,42),(0x5366209a645acb5711228,12,29),(0xd0e76dbae28bac6a7fdd0,14,29),(0x1296b59692556e78051f18,14,52),(0x40ee22fbc38b3e094de16,14,54),(0x3bc51fa9c6dac1d519a66,14,55),(0x3355dc26235f86cb9aca8,15,36),(0x3b6db8bab0d4e72d4fb12,15,52),(0x4964ef4e42dd6ece51cfe,16,55),(0x3da381da0b080d0c39e2c,17,35),(0x19270496bbbb4a4b62146,17,48),(0x3a2bf97d59307c074d3e8,17,52),(0x82e349294f428edecc1b4,18,43),(0x12ec03918afd596e4aa72,18,45),(0xa8c30b38a3e984b08eacc,18,53),(0x61fbb75fcfc72b619f798,21,34),(0xce14f217cd0177b011146,21,45),(0xb678d4f20997e9c7cd85e,21,57),(0xda79209272488ce973dc,22,22),(0xd1ef88f73111234261730,22,35),(0x105da39b16370164a43f6c,22,43),(0x160d8fc64e94eaae08143e,22,48),(0x13c423238eb3e0affda142,22,52),(0xaf5eef574070b3a726136,22,56),(0x3ab1a77a77a65afd34408,24,29),(0xcae34716eaf717dcb420c,24,35),(0x27477ba4a6c3e5f5058208,24,36),(0xaff5aa2e1e43a3a55a388,24,50),(0x2903df0af6a8c873501d5a,24,52),(0x405e757cf662ce84ab12a,24,53),(0x996ceef1f379d5ee9916,25,57),(0xa07acbdcc33c813d0909c,26,52),(0x98c70d74e1ed154557128,27,36),(0xf36e98556ddfc962f734,28,45),(0x5f8f3689f9666e2cf5990,29,29),(0x1ed7d803cbefd729bf401c,29,36),(0xb661b8b0fe5d9e337b7a,29,38),(0x22ba55c6f7a411b9ad8116,29,45),(0x1a8fd7e36cad1ae8b7eee,29,46),(0x45d9f488348b5cc623df0,29,57),(0x68bbf8b3cd9256eb3206,32,42),(0x61b50f43727871dabf220,32,43),(0x17d59c087756a048e7f6e2,32,56),(0x278137a3e5d7f08d807f54,33,36),(0x2e6bfc070184b629b95c,33,52),(0x39de55ff5d8a1d21bd3a,36,38),(0x85f7c1f478bc60d46e386,36,57),(0x126576f4e61de10658bc,38,52),(0x20a0501a259250d7a29b5,39,45),(0x1989321bf6a815f1a892,39,48),(0x1ba95d1d72081dcdc949e,39,51),(0xe694a5b8c51efc46b84e,39,55),(0xcd5258ece7031c257d76,39,56),(0x5eb726148951c1a26c29,39,57),(0xd4a01ae36199ecb06eeb,40,46),(0x1229dc8bd2f0b334b91d2,40,52),(0x5e0c319ab83edc8989e6,40,53),(0x1f28c84983da365de2cc2,42,43),(0x9959164b8b95d6228ca9,42,45),(0x15b90319fe48835344a62,42,51),(0x3623c3f0c27d441935f40,42,55),(0x179f7b041a3a3f778f906,42,56),(0x4b85e1bfe0383becdf45,42,57),(0x257889694dede4b951cadd,43,43),(0x23b49f9c054e7a12950ac1,43,48),(0x33a6495a30ffafc58a1e70,43,53),(0xdda83490fd1c61e16f5ba,43,56),(0x112d527d8c059168e7e4a3,47,47),(0x216bfcd4ba1c61d7e7199,47,57),(0x33ba72ae58c3ceda6bc379,48,48),(0x1652a7537186232213f439,48,51),(0x6864089db1781fdabf4a,49,57),(0x180a4126471477edf4809,50,55),(0x2312ecb7a69d59eb444536,50,56),(0xe7e6479e68713d5405ada,52,55),(0x2800abd044f6d595dda824,53,55),(0x58c5e5bfd736a8777011,53,57),(0x2134aea1e8f2ec2cf495df,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6560

namespace W113Vega13.C00.N6563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x125f66ccd9ff89b04,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xae6ad4059e815d2a,0x1010010101120,[.raw 2 0x1df775f 21 0x13502053805320a2f052b0a24061d021802160f11]⟩,⟨2,0x15077a66f11c3794,0x110102011001,[.raw 2 0x35dfd7d 10 0x13b0201380133012f06]⟩,⟨2,0x58c55a1b850742a8,0x100101211001,[.raw 2 0x37ddd7d 27 0xa3b0a3805340532052f0a2b14241423041d021604121917013302]⟩,⟨2,0xce6481f2d30e7ea4,0x120101011001,[.raw 2 0x37ddd7d 6 0x13b02013302]⟩,⟨2,0xca18114475216dda,0x101101010021,[.raw 2 0x375ddfd 21 0x53805320a2f052b0a24061d021802160f11013502]⟩,⟨2,0xc5d68c5efba72abe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe8f82e27deb350dc,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a05390f350a340a310a2e0a2b3224121802113715012c02]⟩,⟨2,0x92b9a823960e00e2,0x1001010120110,[.raw 2 0x1f777d7 10 0x133012e012b06013b02]⟩,⟨2,0x52a5c084c0f3c7fa,0x1001010120001,[.raw 2 0x1f777fd 29 0x12d02283a0a380a363235142f142e1e2b01270a240e21161d06185519]⟩,⟨2,0xa013606b69f1deb0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x201d543df5365384,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012e022204]⟩,⟨2,0x15811a89cf7191ee,0x110101021110,[.raw 2 0x35ddf57 29 0x283a0a380a363235142f142e1e2b01270a240e21161d06185519012d02]⟩,⟨2,0x4643b97f47744a20,0x10112101100,[.raw 2 0x3dd775f 10 0x13b0138013306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6563.length) := [(0x2bec3f0e399af3316,12,46),(0xf4f215ecf635b7e24,12,47),(0x6b127ace9acd2dc7e,12,55),(0x1696e4b92c00dcccc,13,36),(0xfaec3fc79f365e32,14,55),(0x454b8c1c5b8fa43c,15,36),(0x3b96172480be5388,16,36),(0x1de8ec279eea3b8a,16,55),(0x10e9299470166bdda,18,43),(0xc0e97efae517b18c,18,51),(0x168f57ab2e21ddc00,18,53),(0x109fdfb298a2fc9b8,18,58),(0x2014a43f33ab80344,19,43),(0x8e96a32cb5f8bac4,20,24),(0x26c9796a84b2f12ce,20,53),(0x979e8d4ec7116aa,22,43),(0x2017544cd542db6c4,22,45),(0x431d4180c10e5572,22,51),(0x6e7a339c593b5d18,24,24),(0x144d9288d9f332bc0,24,29),(0x8322ba05dbc6f4300,24,36),(0x18a67de0b4f7a398e,24,48),(0xec8dc030027fc156,24,50),(0x15f2c463f57368328,24,52),(0xd403525322f49684,25,45),(0xa76a359f604e8d32,28,52),(0xd53f501d623f302c,29,29),(0x3a3f7c261c8021404,29,36),(0xa675efed40fa99ea,29,45),(0xea2d50b010c58810,29,47),(0x313e28c8b53670994,29,48),(0xe812fe0c08b78b54,29,50),(0x2a783793e0c8ab66e,29,52),(0x29e24abef795310d6,29,58),(0xb7d0b510e5e19b9e,33,43),(0x3209067e0a210e8c2,34,46),(0x5004249ee72dcca7a,34,53),(0x2fb932ec21972bdc,34,56),(0xd36d0cf5fb6034126,34,58),(0x3ff5d4a77daf504ea,36,43),(0x9b0ad45edca9b5a86,36,46),(0x851a88c1387b5f71a,36,47),(0x883e98138de48cc6e,36,49),(0x6d6555e6914f9b146,36,51),(0x2b08c784071e4e7e2,36,58),(0x2741ab5ef43540c8,39,46),(0x1fabf7fb64bb0224,39,55),(0x2e2fab87e287bf59,40,52),(0x310ac9a7ff816b3e,42,43),(0x5fab9428dc90ac5,42,47),(0x2f2a7806876179b1,42,49),(0x1598bb86df0f2876,42,56),(0x34552dc15a7feec6c,43,43),(0x34fd7b3deee2ac7ee,43,52),(0x9a44dee43b22720fb,43,53),(0x62015b51e8d98145c,43,56),(0x1756b1274ecbabdaa,45,45),(0x44b7a8f312dd75476,45,47),(0x43de77e44b798c07b,45,50),(0x5b395c3ca14f13312,45,55),(0x46bc4089852366d94,46,50),(0x272a627bc876c7777,47,47),(0x2438f294290afb7db,48,48),(0x115ccd8d9f25926fc,49,50),(0x40f4bbcd2eb750ccc,50,51),(0x283adce643a84431a,50,55),(0x42c11597377be6a10,50,58),(0x5f6634ccf33ca014e,51,55),(0x8e072042c417d9a07,51,56),(0x4b832ac3cfaea82fb,52,52),(0xcf93b720ff47f6f9,52,55),(0x2b09ebd31991fc81b,52,58),(0x280f4dff2e752f6c,52,59),(0x952a73a77c7ae188,53,59),(0x9bba516293a8db1b9,54,55),(0x23f587d2cb6bd7a64,56,56),(0x473aa9277c963919c,56,57),(0x609267be1eaf1a400,58,59)]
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
theorem conclusion : AffineWireTree.Solves t6563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6563

namespace W113Vega13.C00.N6564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x51262ec03e771fdc943ac8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa077653cb49d33094ae14,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1e8d3581cf65b54764eaa8,0x1010010101120,[.raw 2 0x1df775f 27 0x13502053b0a3805370a320f2f0a2b14240e1d021a021802122317]⟩,⟨2,0x59aa3d4ca19de65366a510,0x1001010200110,[.raw 2 0x1f77fd7 17 0x13b02053905340a240221021e061c140d]⟩,⟨2,0x203a06b08c5d6ece720d20,0x110101011021,[.raw 2 0x35ddd7d 21 0x536053505340a240221061d02120a030f11013b02]⟩,⟨2,0x2a10ddcc4cf25c54fa9d88,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1486831b0f51209e37c618,0x101101010021,[.raw 2 0x375ddfd 27 0x53b0a3805370a320f2f0a2b14240e1d021a021802122317013502]⟩,⟨2,0x128ebcb4c8d284ca6631fc,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x2de0bcd1412a05fa918fe0,0x110101010021,[.raw 2 0x35dddfd 21 0x53b05390536053414240221081d140f013b020304]⟩,⟨2,0x4ab16d5009c8911646fa54,0x1001010121100,[.raw 2 0x1f7775f 32 0x13b013a013701360130022d012b020f053b05390536053414240221081d140f]⟩,⟨2,0x14a61732c3f313e2586504,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xcc87759a67f735614a3d0,0x110101020011,[.raw 2 0x35ddff5 32 0x53b05390536053414240221081d140f013b013a013701360130022d012b020f]⟩,⟨2,0x118b6074d57a057923b28,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x12d020a3a28360a2e01271e240e1f041e0a1d0a1804105515]⟩,⟨2,0x116dda4b7990db5eea32f4,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩,⟨2,0x45e81b749f0b3011247080,0x111021000011,[.raw 2 0x357dff5 29 0x12c021e3b0f3a05390a3805351e340a2e4624082116180211080f5f19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6564.length) := [(0x7803ff24129c9bfb50f4c,12,39),(0x51b29adcca435a102be30c,13,50),(0x7e92f66e81012c2245465a,13,55),(0x39e7c4cc9efa50c8eddcc0,14,22),(0x1d3ec6d56045ffdad2b3b0,14,31),(0x1e1b7044467e9109e635b4,14,49),(0x295c279ec503ac3cf4d24,14,50),(0x6d734090f514b0f170ffa4,14,54),(0xb9320330f9df864f22a488,15,36),(0x16793e4f9d0a8a17f66d58,16,18),(0x531ca6824ead72c61aa40,16,33),(0x3b300f6ae5adbe6bdbb8f0,16,43),(0x1074a883d0e816e1926b04,16,47),(0xd9f1f0cb2bd6636134f72a,16,55),(0xddd8e001a8e67d48376ac,16,58),(0x30852b0a9ae9053b3f4404,17,52),(0x8fa11b54fe48e181272cc,18,43),(0x3c906e9215b5016116f7c4,18,53),(0x9f8c6671148e1857d40e34,18,57),(0x18638ae4832aa3145b3ce0,18,58),(0x13e5f4d140adc4dc8698f0,20,59),(0xd511889dfe5d6aba7cb56c,22,52),(0x124edde8ec267ceeefc630,22,53),(0xc79c3b50cdadebc89d3030,22,56),(0x1924bec4c1d4bf458f99ac,22,57),(0x14633e2522c2132773b2f8,24,45),(0xbedbf1446097f691029fa8,24,48),(0x840b953a179facecd6d274,24,50),(0xa6546ad4329739ee4f2000,24,52),(0x2d0f9782f6a796b2619750,24,59),(0x2085d168b4c10f2c48742,25,55),(0x8dd431bdde45cbdd7c1310,26,52),(0x34147df7b8ab0043b62780,27,52),(0x31dd04fc6e1585ce86ac30,28,36),(0x4494c107f566b826c0434c,28,56),(0x51b2a0193794d1bf9db6cc,28,57),(0x1f26adbf1e66425778d3b0,29,29),(0x178826ce4349a82f505e30,29,36),(0x630f1fe1a9c946f6e4658,29,39),(0x1081be06f4d15c58d5e384,29,40),(0x145a64b6b1e8381b3d6bc,29,41),(0xc211a4eb11f81ce72807e0,29,46),(0x3f6d0fbb32eb2623961e1c,29,48),(0xe4deadba0787e6c35216a,30,55),(0x2520296f02e816895f998,31,52),(0x66ff4404e4ae42ac98ac34,31,58),(0x58281a039e3c4e8c10f60,32,42),(0x62d3eeaa9c9dab240104f8,32,43),(0xe3f816d268e926137caaa0,33,36),(0x1032fe93743efe8738f1a4,33,43),(0x4aa7f148b54cb5fb7c454,33,52),(0x15b8084b306fd46fa5f834,36,38),(0x1c0929dc31512c42c41384,36,41),(0x271a51f1ab33d281405e4,38,50),(0x139337633f9bd4a0e54e3a,38,52),(0x9796ee05d96650e01d6c6,38,56),(0xcc71b870bd4d5e5571766,39,48),(0x66e418331136d70800754,39,53),(0x53aa5189cf2b05c8cb5bf,39,55),(0x2025df6b9f2cad4970a6e,39,57),(0x9640d6e90ac2e8b83c324,39,59),(0x2400eb263f150a59b48e,40,40),(0xd108b6781cc252a049b58,40,52),(0x13d001ffdacd38e67d86c2,40,58),(0x9cc29f56117f57ae6f96e,41,55),(0x201b0ffe2e612d9ad61c8,42,43),(0x60a8cd6b1d4c5079b8ca2,42,44),(0x105efc0b655b8e537cb4c4,42,45),(0xce0bbb53019241c969d84,42,50),(0x194bef11f4d2875ed60b56,42,58),(0x1e4aa47076466cd0d0f56c,42,59),(0x586e7a5d81415972b963d8,43,57),(0x1362dc51944cdad9a98fce,45,56),(0x4f4929be48455b12f8142c,46,50),(0x13b2af4356e7063c3314dc2,47,47),(0x45e5022431605a14ca2e92,48,48),(0x8aca281613d0e88420dfd9,55,57)]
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
theorem conclusion : AffineWireTree.Solves t6564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6564

namespace W113Vega13.C00.N6566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x60e44152252e04b4584,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x66445c2412cf74dcc24,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6869426d0a0e49b6ee,0x100100211100,[.raw 2 0x37dfd5f 39 0x12b0203a93a01af39643803f43502ac30642e02932c0e2801276424281f01b41d02841508fe1b]⟩,⟨2,0x1ac8b967a3d89492c74,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb38240a0eea6861555c,0x1011010101120,[.raw 2 0x1d7775f 10 0x133020304013b022404]⟩,⟨2,0x25b2dd81a87585b1444,0x1000110121100,[.raw 2 0x1fd775f 23 0x5350534052e052b142402200618020e1411013b020a04]⟩,⟨2,0x25f51564cbd129061b2,0x101001020011,[.raw 2 0x377dff5 23 0x13b02053705340533052e142404200418020f140a1413]⟩,⟨2,0x50101e61e08b27a2ae8,0x101001010021,[.raw 2 0x377ddfd 23 0x13b021935322404210219021702150e140410020f4113]⟩,⟨2,0x5f35f3831cea8b246d4,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5350534052e052b142402200618020e1411012c02]⟩,⟨2,0x207da9fe1cb180de83c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xcc64cd975d34b78cc4,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23604290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x17f89802457d9e150e0,0x111021000011,[.raw 2 0x357dff5 21 0x12c0205350534052e052b142402200618020e1411]⟩,⟨2,0x21bd01ad412411664be,0x1011011200011,[.raw 2 0x1d75ff5 39 0x3a93a01af39643803f43502ac30642e02932c0e2801276424281f01b41d02841508fe1b012b02]⟩,⟨2,0x61bd48fe8b2d344f9a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1b7a4dcecef3be585ca,0x101101210001,[.raw 2 0x375ddfd 26 0x323b2838412d322b032a0a201a1d0a1c04171012018c15013502]⟩,⟨2,0x266da641dad19b304ec,0x100101011021,[.raw 2 0x37ddd7d 10 0x13b0224020306013302]⟩,⟨2,0x3dd6e577b718ec87250,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x1d5e74b6167783a359c,0x11011200011,[.raw 2 0x3d75ff5 14 0x13b013a0138040a08012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6566.length) := [(0x102cb865e7157a54ceb0,12,17),(0xcdd0fcfa595fb7f1b9c,12,18),(0x608166e672d316ead54,12,31),(0x12f0e08f1405da1d26be,13,55),(0x408c122416320406718,14,14),(0x79ac3ba813c225cbc5a,14,55),(0xc45a87dfbf45a9b6dfc,15,36),(0xc137729fa2b3b1d734e,15,52),(0x118c4bc32059264596a,16,43),(0x1a431a422f0773794ba,16,55),(0x2901fcd2d400448e874,17,36),(0x171c9b8ae687ffae7744,17,43),(0x2ae87dd784205f5f200,17,48),(0x1a1fd48dac6ef6cbfa7c,17,58),(0x3f2cb3da349f931cee2,18,55),(0x129fc1125e6a18690986,21,50),(0x866560bc5c61e9ceea4,21,58),(0x39ccc79a8cf8cd673b0,22,22),(0xd42a5ba8370a6ab0d34,22,48),(0xa40fcdf2aabe1cc615c,22,52),(0x87802029d0ceff6be04,22,53),(0x1c646a065675270a6502,22,56),(0x8412926123dcfcce0b8,24,36),(0xd9cd4aeca0d4beef64c,24,52),(0x3801fae5b25bdc3bf4c,24,57),(0x15ea25957a4b501cd038,24,58),(0xa8be9ac5b960d2c7100,25,55),(0x16602168477d28d932e8,26,36),(0x3a7280d3ed8bc0c656c,26,52),(0x23e1e5ed203be71a682,26,55),(0xd583ba28c53680a3b02,26,58),(0x2756ea21fc368695444c,27,36),(0x4c3491e63cd64f34b6,27,52),(0x4700c9e910662b80ba,28,45),(0x3979a548e63c9761af2,28,51),(0x68aa6df8380ad56f57c,28,53),(0x3d6512424a0730059ba,28,56),(0x9ccca62b04262dbbc70,29,29),(0xc343934c86fecbaed2,29,40),(0x9052b8fe18a14e1c23a,29,45),(0x12d1f1b1f5f45638e320,29,46),(0x315173b79f79b135a8e,29,50),(0xa3b7115433a6eb9c99c,29,52),(0x1bd743da08914f995ec2,29,56),(0x120ce3f727c48875ec52,30,55),(0x83b0cb4a43b8095f650,31,36),(0x4351d92f4b12c57c432,31,45),(0xa7486240e32bd054872,31,55),(0x7c6444a0e4e657de000,32,32),(0x674a65c22e7e0dadd0,32,40),(0x62a2ba0460ab558dbf6,32,56),(0x42d7f2043917f8e55ec,33,52),(0x21eee666fdc2c74a674,33,55),(0xd5d998666bad8f547c,36,38),(0x16f084d06d3149c0eff6,36,43),(0x36a655f8e6c70b906a2,36,50),(0x7e751bd38b6cfd398c,38,52),(0x2b23849f87acf66c5bb,38,56),(0xb6d6875d26ebc5acd1,39,43),(0x67960fb1600194258f,39,55),(0x78e35b8adbd0dcb6a,39,58),(0x295ac8a23250edd0eaf,40,52),(0xbd86dddbcb6f408a38,40,53),(0x1516092aecc9a91e6f4,40,55),(0x2d1391538d2fe466a28,40,59),(0x20e59c8ec057b385,42,55),(0x17492061da51fed8f4a,42,56),(0x12688fdbffef7e9cae6,42,59),(0x5aec4eb650a74c84bfd,46,50),(0x238bc0664d42fc2b3137,47,47),(0x33a8ac657261510e187b,48,48),(0x132ab86d8f2727911d15,48,59),(0x4c6c472efe8abc36c12,50,51),(0xe7af7f65c02055fa0a7,51,58)]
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
theorem conclusion : AffineWireTree.Solves t6566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6566

namespace W113Vega13.C00.N6567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8c882d80a2fc8c5ca,0x1011011200011,[.raw 2 0x1d75ff5 41 0x323b05d53a02c53901c83806a03503c23001c82e02f72c16280327501f02c01d0390150eba1b012b02]⟩,⟨2,0x13e2b961c54643dd98,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf59c2fbda033a5104,0x1010210101100,[.raw 2 0x1df775f 25 0x13b020a3a05380a320a2f052b0a2404210a1d041802111e15]⟩,⟨2,0x6cd9ccfb452afad6,0x100100211100,[.raw 2 0x37dfd5f 41 0x12b02323b05d53a02c53901c83806a03503c23001c82e02f72c16280327501f02c01d0390150eba1b]⟩,⟨2,0x41f8c55f26f409180,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a1ff308c6c098d90,0x2010110101100,[.raw 2 0x3dd775f 6 0x13b02012f02]⟩,⟨2,0x5dba6aaecc89bbb30,0x101201010011,[.raw 2 0x377ddf5 25 0xa3a05380a320a2f052b0a2404210a1d041802111e15013b02]⟩,⟨2,0x367ecb273a4d51418,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x11f38fc467244ee93a,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5350534052e052b142402200618020e1411012c02]⟩,⟨2,0x46306e1dfdae80028,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23604290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x4e6c8dc72b0f70220,0x101101010021,[.raw 2 0x375ddfd 25 0xa3a05380a320a2f052b0a2404210a1d041802111e15013502]⟩,⟨2,0x6f0802da78888dfa4,0x1010010101120,[.raw 2 0x1df775f 25 0x135020a3a05380a320a2f052b0a2404210a1d041802111e15]⟩,⟨2,0x8938c9dd98f945546,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x73046e4d56fbee96c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x1068f4b381b890ec2a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6567.length) := [(0x9e8bf9748be54132,2,39),(0xc80a6bd51c4e934d0,13,52),(0x34be4e955e381b4154,13,55),(0xe329df9c36699cecc,14,55),(0x116e1a12c55ce4d324,15,52),(0x65ff3b13eb96acd92,16,55),(0x1c32b7fc0eb9d4efd4,17,43),(0x1067e5882f01984a84,17,56),(0x45a147e5a7372ddb4,18,47),(0xf5985e999259bcbde,19,55),(0x2b5083905beef78918,21,50),(0x1a54ede1c64f1cb318,22,56),(0x6642e9e55ab595596,23,55),(0x50c2f59b762a11356,24,43),(0x437c537874a081ec,24,47),(0x145ecf7b44016a592,24,51),(0x99b181ce4c49ff998,24,52),(0x4d2fa20cac7c88898,24,53),(0x3c29f639fd9026de4,24,57),(0x443101715d0582097a,24,58),(0x16d963b9b6b600b34,25,48),(0x82f2c84b168ead290,26,47),(0x155172cb4a42ec4be6,26,48),(0x27347f60cd69b27b96,26,55),(0x1bd37a478afaf0c0a4,29,29),(0x9e958ccb1801d005c,29,32),(0x8b893baa11f0009b0,29,33),(0x384ace7e8c0431fed8,29,46),(0xd89feae8d6c03abe,29,49),(0x3ce0563351a7325038,29,52),(0x1227ec1a544ff08da2,29,54),(0x49bda2be8afb505b06,29,56),(0x3d9e854c9bfdc36314,31,55),(0x21a63e3519aba9844,32,50),(0x174fb47fedd425d7e6,33,48),(0x56a1b4ca3b8c8420bc,33,58),(0x46626a8c77639aa16c,35,48),(0x34d3632d6e3dce2a36,35,50),(0x15b50708727e9b30014,36,43),(0x14331fd29e7c97d32c,36,45),(0x7559d9663e7b375f0,36,51),(0xf0d9b7a05dc2636c6,36,58),(0x5a786207a153342368,36,59),(0x1ed5d2d8a4cc2899e,38,52),(0x60789572ce152391,39,52),(0x13292492bd625d848,39,53),(0x1d8fce49edcd994ec,39,55),(0x192b5f59f7e2490a7,39,56),(0x14721af5ecddc745,40,46),(0x27173c6b05add954,40,53),(0x103d05e4b66f97a55,41,55),(0x2531219166165bcb58,43,43),(0x31cef420e52f1e75ba,43,47),(0x31370c6ff77e621786,43,53),(0x993e257596f7a3303,44,54),(0x3795723aee95458e6,46,48),(0x40edb061aa7c15e19c,46,58),(0xaf4531dbc8629c833a,46,59),(0x915feaa22368f56ebe,47,47),(0x719fbcfec6e0b82d0,47,48),(0xb620846673c3e43c59,47,58),(0x46de95c4aaa9c6a790,48,48),(0x1f8d35598066a87740,49,50),(0x36d163466344a490d5,49,59),(0x4b44bcd889351b2d29,50,53),(0x260cd449a9843cee1,50,57),(0x2b8d101191511fb8d4,51,59),(0x4ee8d6a71a655efd87,52,52),(0x2d1e19c89c6ea6cdb7,52,53),(0x21d61e118d6a8abc5d,52,59),(0x4a5bcd4efdf288fff6,53,59),(0xd62f39ce5a8536c75,54,54),(0x3fe0ee2201dab308f0,54,57),(0x8dbf7afdb7674be03,55,58),(0x1fb0d5198519c3a2e6,56,57),(0x121c3ce8ccf087a3c8,56,58),(0xb9a110ec627a18a49a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6567

namespace W113Vega13.C00.N6570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x576797,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390130012c020a08012b02]⟩,⟨2,0x90aadbd,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1d46058,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390130012c020a08]⟩,⟨2,0x51e1171,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa5fba2e,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf390a3605350f34052f0a2e3c24022108201a18040f0a0c5019012c02]⟩,⟨2,0xc6696ff,0x1001010101102,[.raw 2 0x1f7775f 19 0x13a02053505340531052f14240220081d140f]⟩,⟨2,0x12105ba,0x1010010101120,[.raw 2 0x1df775f 29 0x13502143928320f300f2f0f2b142408211a1d0a180214021202114b19]⟩,⟨2,0x7ce9f6d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb904c8f,0x101101010021,[.raw 2 0x375ddfd 29 0x143928320f300f2f0f2b142408211a1d0a180214021202114b19013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6570.length) := [(0xaa601,0,0),(0x154b42,0,1),(0x154ac8,0,2),(0x154a7a,0,3),(0x154af3,0,4),(0x154916,0,5),(0x154ac3,0,6),(0x154b9c,0,7),(0x154bb9,0,8),(0x154c27,0,9),(0x154ab0,0,10),(0x154a52,0,11),(0x154ca8,0,12),(0xaa5d1,1,1),(0x1549e2,1,2),(0x154bb0,1,3),(0x154b63,1,4),(0x1548f2,1,5),(0x154c59,1,6),(0x154b78,1,7),(0x154bab,1,8),(0x154a25,1,9),(0x154b58,1,10),(0x154b04,1,11),(0x154c04,1,12),(0xaa66b,2,2),(0x154a48,2,3),(0x154a89,2,4),(0x154d3c,2,5),(0x154901,2,6),(0x1549cc,2,7),(0x154a20,2,8),(0x154cbc,2,9),(0x154a06,2,10),(0x154ba8,2,11),(0x154a46,2,12),(0x505fb81d,2,52),(0xaa636,3,3),(0x154abf,3,4),(0x154ae4,3,5),(0x154cd1,3,6),(0x154adc,3,7),(0x154a0e,3,8),(0x15498a,3,9),(0x154b36,3,10),(0x154be6,3,11),(0x154af2,3,12),(0xaa5d9,4,4),(0x154aa7,4,5),(0x154a56,4,6),(0x154aff,4,7),(0x154cbd,4,8),(0x154949,4,9),(0x154b6b,4,10),(0x154ab5,4,11),(0x154ad1,4,12),(0xaa852,5,5),(0x15496f,5,6),(0x154934,5,7),(0x154856,5,8),(0x154bd0,5,9),(0x154a7c,5,10),(0x154c50,5,11),(0x154722,5,12),(0xaa793,6,6),(0x154c8b,6,7),(0x15493b,6,8),(0x1549f7,6,9),(0x154bf7,6,10),(0x154ae3,6,11),(0x154b79,6,12),(0xaa656,7,7),(0x154b35,7,8),(0x154b83,7,9),(0x154bd8,7,10),(0x15497a,7,11),(0x154be2,7,12),(0xaa809,8,8),(0x154867,8,9),(0x154bdc,8,10),(0x1549dc,8,11),(0x154c27,8,12),(0xaa808,9,9),(0x1549e0,9,10),(0x154a08,9,11),(0x154bc1,9,12),(0xaa606,10,10),(0x154a38,10,11),(0x154a6e,10,12),(0x18679a,10,54),(0xaa670,11,11),(0x154a6c,11,12),(0xaa745,12,12),(0x3839567a,12,29),(0x162570a3,12,56),(0x14434fa,14,53),(0x391f2f9,14,55),(0x3dcca29,14,56),(0x5ac9902,21,55),(0x1725f52,22,46),(0x10cea4a2,22,48),(0xcb81a67,22,52),(0x3a783e8,24,29),(0x13f87ab8,24,36),(0xf0e0ace,24,52),(0x17ccd70,24,53),(0xa286376,24,57),(0xa4c4f12,28,52),(0x9a12900,29,36),(0x5da2e08,29,45),(0x4d226d,29,46),(0x5c2d205,29,52),(0x282387ab,32,36),(0x15200e9,32,39),(0x10684466,32,43),(0x13890112,32,50),(0x31a7fc4,32,52),(0x113c98dd,32,53),(0x999fec0,32,56),(0x2526b3f0,32,58),(0x60fcb05,33,52),(0x1711d438,36,36),(0x748fac43,36,43),(0xb011aa16,36,46),(0x7e3c16be,36,52),(0x7bde63e4,36,54),(0x7294ff,36,56),(0x19dfd4d,36,57),(55038,38,57),(0x6c0bde,39,46),(0x48186ba,39,55),(0x530dd99,39,57),(0x4c218956,43,48),(0x1f70aa9e,43,57),(0x24ff9882,44,46),(0x34b18084,45,48),(0x263e40c1,45,50),(0x1efb6a1f,45,52),(0x39cd576f,45,55),(0x1f7e9d87,45,57),(0x14ef575c,46,50),(0x1d6317a5,46,56),(0x134ddbd2,46,58),(0xaa1d2b2,47,53),(0x5eae4335,48,48),(0x20415315,48,50),(0x18deb59c,48,51),(0xf0427df,48,52),(0x59aa7a6,48,55),(0x1e56413d,48,56),(0xf4e1ec,48,58),(0xe03c696,50,51),(0x288ecc6d,50,55),(0x4b6f6d9,51,53),(0x7f40b19,51,55),(0x1278af6c,52,55),(0x51dd2afe,52,56),(0x20fdb0f7,52,58),(0x329f43c9,53,54),(0x1577537,53,56),(0x4dc9c96c,53,58),(0x2a206c1c,54,56),(0x6878e832,54,58),(0x1ac2357,55,58),(0x1d7e627d,56,57),(0x712531d,57,57),(0x501f87f9,57,58),(0x1c691c0f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcca06,![4,8,11,19,-6,-14,-8,-29,-7,-11,-30,40,31]),(0xa98f2,![10,15,-20,3,7,-40,14,14,26,-17,9,-11,23]),(0x601fc66,![0,1,-1,2,-2,0,4,1,-4,1,0,0,0]),(0x612c9,![0,8,-10,16,-16,-4,40,13,-39,13,2,1,5]),(0x10862f,![17,-3,11,-16,-10,-12,-14,7,-2,40,-10,-13,22])]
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
theorem conclusion : AffineWireTree.Solves t6570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6570

namespace W113Vega13.C00.N6571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22a0b,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,45113,0x1011010001121,[.raw 2 0x1d77f5d 25 0x137025a3a3c3923322330372b01270a2202200a1c0a195a15]⟩,⟨2,98775,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,62751,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,44711,0x1001010101121,[.raw 2 0x1f7775d 27 0xf390a370f320a300a2b021f041a08160214021202112817013a02]⟩,⟨2,82332,0x1001010121101,[.raw 2 0x1f7775d 25 0xa37053405320a2d0420021a021802110a020a001415013a02]⟩,⟨2,0x1f3b3,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,46824,0x1001010100121,[.raw 2 0x1f777dd 10 0x139020904013a020304]⟩,⟨2,0x218ad,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1af3a02de394b364b3502de3401270e26058a246e2102d4181e1108cc17012c02]⟩,⟨2,0x2b8ba,0x101101010021,[.raw 2 0x375ddfd 29 0x143928320f300f2f0f2b142408211a1d0a180214021202114b19013502]⟩,⟨2,33984,0x110101011020,[.raw 2 0x35ddd7f 10 0x13a0203040139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6571.length) := [(10211,0,0),(20120,0,1),(20107,0,2),(20282,0,3),(20308,0,4),(19847,0,5),(20202,0,6),(20385,0,7),(20419,0,8),(20193,0,9),(20133,0,10),(20022,0,11),(20358,0,12),(0x144545,0,58),(10104,1,1),(20233,1,2),(20442,1,3),(20206,1,4),(20113,1,5),(20070,1,6),(19905,1,7),(20063,1,8),(20055,1,9),(19921,1,10),(20556,1,11),(20566,1,12),(10105,2,2),(20197,2,3),(20173,2,4),(20347,2,5),(20166,2,6),(20056,2,7),(20022,2,8),(20190,2,9),(20152,2,10),(20279,2,11),(20184,2,12),(10143,3,3),(19996,3,4),(19914,3,5),(20109,3,6),(19803,3,7),(20093,3,8),(20075,3,9),(19911,3,10),(20700,3,11),(20579,3,12),(10082,4,4),(20092,4,5),(20277,4,6),(20427,4,7),(20290,4,8),(20332,4,9),(20329,4,10),(19940,4,11),(20012,4,12),(10434,5,5),(20235,5,6),(20316,5,7),(19879,5,8),(20298,5,9),(20473,5,10),(19972,5,11),(19678,5,12),(10154,6,6),(20451,6,7),(20358,6,8),(20277,6,9),(20434,6,10),(19819,6,11),(19872,6,12),(10467,7,7),(20554,7,8),(20442,7,9),(20790,7,10),(19149,7,11),(19372,7,12),(10293,8,8),(20270,8,9),(20414,8,10),(19793,8,11),(19973,8,12),(10141,9,9),(20402,9,10),(19795,9,11),(19849,9,12),(10373,10,10),(19387,10,11),(19453,10,12),(10784,11,11),(21274,11,12),(10580,12,12),(62975,12,29),(0x7caec,12,52),(0x38f4a,14,50),(0x42e9b,14,55),(0x1a403,15,52),(0x1f116,18,52),(0x7f55f,18,58),(54406,21,45),(85665,21,50),(26887,22,52),(60316,24,29),(0x47101,24,36),(0x24498,24,52),(0x25f30,24,57),(0x2c712,24,58),(0x46bba,28,52),(0x4e3a1,29,36),(2560,29,38),(0x2d374,29,45),(0x1b364,29,50),(0x7610b,29,58),(94994,31,58),(0x1c631,32,34),(0xa0dba,32,36),(23665,32,39),(0x36320,32,43),(0x1a168,32,50),(0x2512b,32,56),(0x2f96b,33,52),(0x11f623,34,48),(0x5270d,35,48),(0x2066d9,36,43),(0x981f0,36,45),(0x18051d,36,46),(0x70cf7,36,50),(0x321b6,36,52),(0xac9ca,36,58),(34463,37,55),(16119,38,57),(9369,39,46),(82884,39,55),(61089,39,57),(8426,40,46),(13199,42,52),(0xa78eb,43,48),(0x6b1e9,43,52),(52465,43,56),(0x73203,43,57),(0x3ef1e,43,58),(0x7aee0,45,45),(0x6cb59,45,48),(0xed60d,45,50),(0x8771f,45,55),(0x63b25,45,57),(55776,46,50),(0x531d9,46,56),(0x542d4,47,56),(25570,47,57),(0x19a2ad,48,48),(0xddba2,48,50),(40920,48,51),(0xb9e47,48,56),(10834,48,58),(0x9545e,50,55),(0x4b3e5,50,57),(0x1d9cb,50,58),(0x3163a,52,52),(0x1e2f3d,52,55),(0x3c75f,52,56),(865,54,56),(30577,54,57),(0xca21e,55,58),(0x4ac3a,56,57),(0x433f1,57,57),(30556,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(628,![1,-12,-2,-15,7,11,11,30,11,11,25,-40,-34]),(46055,![2,0,-1,1,1,-4,0,1,3,0,0,-1,1]),(709,![25,0,-13,6,7,-40,5,9,28,-3,-2,-7,10]),(16208,![0,3,1,3,-4,-2,4,1,-4,4,3,-3,4])]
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
theorem conclusion : AffineWireTree.Solves t6571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6571

namespace W113Vega13.C00.N6574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x139b7fdd0cb20515b81cf33e,0x120101011001,[.raw 2 0x37ddd7d 6 0x13b02013302]⟩,⟨2,0xcfc545e530a28af238537b6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5434f49c8ea35431d66bde8,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013b0133012e06]⟩,⟨2,0x30dd50cfe0553fd95c748ae,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x89ea516ad3bcc4fcdd5dfe2,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013b02]⟩,⟨2,0x2b0d3892acc0a5e8d285620,0x1001010121100,[.raw 2 0x1f7775f 42 0x283a0a390f370f360f3405320f300f2b021a0218041602113c19053505340531052f14240220081d140f]⟩,⟨2,0x5cede759b593c70810e8f12,0x1011010200110,[.raw 2 0x1d77fd7 19 0x13302013b01320130012b022402230200020f]⟩,⟨2,0x317766f0c110042cc93f694,0x1001010120110,[.raw 2 0x1f777d7 10 0x133012e012b06013b02]⟩,⟨2,0x464f70cf71a412a013b16e6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xc3da0a232dbc8ebc90f87a,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13b0133012e06012b02]⟩,⟨2,0x609a30f6aa6d4421552c7b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xabcaa44b91f028aa0fd411e,0x110101020011,[.raw 2 0x35ddff5 42 0x53505340531052f14240220081d140f283a0a390f370f360f3405320f300f2b021a0218041602113c19]⟩,⟨2,0x44c2af70cee2b23b87be098,0x1000120111100,[.raw 2 0x1fdf55f 27 0x143a0a360f351934053164240621021918180611020f5f17012c02]⟩,⟨2,0xbd421d55ef6b3457787ce4e,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23604290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x706b82e9bb66490bc1be37c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x7849ce895549a8a36534ca,0x1010020101110,[.raw 2 0x1dff757 34 0x1350204f13b02f73a058a3201962d0429012604a6243c1d641b0196183211068717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6574.length) := [(0x26b16a08fc7a6fe71aa078cc,13,36),(0x16193fbf461d20129e981072,13,50),(0x436bc6c27cb85ad08f366b4,14,14),(0x130f425186f1eb35b530be84,14,36),(0x18be9c243f4ff1eddabb0f2c,14,50),(0x4a3db83661a541f997957cc,16,56),(0x1f76974824c7fb2f3fcd046c,17,43),(0x1d763a916c7695e180933494,18,47),(0x18c592582f5c9a791cf1fd9a,18,53),(0x31fa6dd45dbacd3652ec8c7c,18,58),(0xf521660498cc610666c4fea,19,48),(0x19631dba1ed7702810c3317c,20,36),(0x24dc60bc0f19f1a4eab3164,20,39),(0x3ecde24cd4880ac2652ffe,21,42),(0xa2fd58f3761c407343fca28,22,36),(0x220315164d77d20c4efa7c6e,22,58),(0xf64e481d0bb6e7cbafc1e38,23,58),(0xd40588d01f832d49fef24c,24,39),(0x1dda360f304815df583fd02e,24,50),(0x2c69f2e1b972d18fb0318460,24,52),(0xc63121f0f67dd65adb088a,24,53),(0xd8582ea004b664006feb896,24,56),(0x486338a719ce11aae8cdd58,24,58),(0x2ae104fdc0bf011d6947384c,26,36),(0x21c76f51dd9f40a7be62d90,26,50),(0x147819292c90a30a1f3b2574,26,52),(0x51f8229170d53115384e67a,27,50),(0x1205247f667dd19cfddfd198,29,29),(0x23930178e3a88ba9a48526e,29,39),(0xab1513b8b9f3bdefe7d5ad2,29,48),(0x4ddc00fb458f0c7ff7c737a,29,50),(0x2d1d1f261c6ef2896efbe122,29,52),(0x1cd20c4e8d927e3038746dd2,29,57),(0x3ccaee77a33f97c8549ed4a,31,56),(0x60bf3073516620e7a79ad0,32,42),(0xc1d253cb8faa6ca385ed610,32,43),(0xd1e5c1e9e145c174ad067b6,32,59),(0x3326ede76650031b5c7c7d00,33,36),(0x6618f356d70aa72718d3086,33,50),(0xfb4e58379a9769d62661130,33,52),(0x144be4c3c49e699fb322d4a4,33,56),(0x9fcab91598e729837b4fcae,36,38),(0x1590bbc2bfcf448f45af56,36,39),(0x40fe166681b213e8f28a64,36,42),(0x1b451226d6d42970f4bbf0d,38,50),(0x3c762f09c2521b4ddbe6101,39,43),(0x1fb08136ee574afad4c623b,39,47),(0x3a3069075feab6f4f4dcfad,39,48),(0x24c4da177a15e395f0605c,39,50),(0x694dc04e35656a2fb59a2e5,39,55),(0x8bd8f529094ea2711444bd,40,57),(0x13b6c631f7f4ca22102a47b,41,48),(0xeaf0a9aee36a151d4005b5,41,55),(0x15fcff168089f6660a41d27,42,49),(0x196601e52bb452900d41079,42,51),(0xd0b7b61126920de4b252cd,42,53),(0x2534833700fcd647bab0858,42,54),(0x2ccd40662d335478d0438c5,42,58),(0xb97547b832a1f19bde7dafe,43,43),(0x1121a5a191e5964ec30b457,45,46),(0x14eac1dd06b3bcbeb9c3c0b6,45,48),(0x235724ced51ec01d64b3ebc6,46,56),(0xdc57ea64e9ca80a68549b3a,47,47),(0x213ef039b133d0052847f32b,47,56),(0xf666bdacb16a12a3034197d,48,48),(0x340404ff863d27589176433,48,56),(0x1281cd69765a378828f92729,48,58),(0x2194efa878e48728bc85ec61,50,55),(0x1d303928081a2103de00f1b2,52,52),(0x14326d45925ac5c124aab716,52,55),(0x2eb3abe210912a35c3b623b4,52,56),(0x67a1631518e951bf1f34ef64,52,57),(0x4037ebe663fcf4943b6ec4ee,54,55),(0x5738b5f5a3e05e0d8e754a77,55,56),(0x102b208885c52134a6e3c152,55,58),(0xfc076802026e5c797876ba1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6574

namespace W113Vega13.C00.N6575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa5f31f3208190318a877fe,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x52a2c613381423058795c2,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13b020535053405310a240220021d041c02120f11]⟩,⟨2,0xadd96b0d541fe28ade7796,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13b02000401390224022306]⟩,⟨2,0x262ad49bb27e9b0bb9f832,0x110101211000,[.raw 2 0x35ddd7f 12 0x1390224022306013b020004]⟩,⟨2,0x10c8a1d5c0f0b8bb646eea8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b4fdb4bf0423e856e3678,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xda8cf3e306431f82de0d76,0x1001010121000,[.raw 2 0x1f7777f 33 0x13b0139013406233a0a380f31052f052b012a3c241e2104200c1d021904155519]⟩,⟨2,0x36cc5ba7290178ed358fea,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13b020139020004]⟩,⟨2,0xb3a529d6c1666eedd6659a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x6391170604b6e3f5e32848,0x1010010101120,[.raw 2 0x1df775f 25 0x13502053b0a320530052f052b0a240221061d02180a001415]⟩,⟨2,0xb760d0bdb0e5c233452562,0x110101011021,[.raw 2 0x35ddd7d 21 0x536053505340a240221061d02120a030f11013b02]⟩,⟨2,0x2ebfc4f07f18a51a418b4c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x92aea7534e8b95c728b77a,0x110101020011,[.raw 2 0x35ddff5 42 0x53505340531052f14240220081d140f283a0a390f370f360f3405320f300f2b021a0218041602113c19]⟩,⟨2,0x109f1ddf47a8d96545ac32,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x2fdfe91f542169b931703a,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23604290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x4becc229002ff088b15a7c,0x111021000011,[.raw 2 0x357dff5 27 0x12c02143a0a360f351934053164240621021918180611020f5f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6575.length) := [(0x1278baf12933776de8766e,10,40),(0x22b201385341f01103c5448,13,55),(0x188459f3fda81fcc8a28d0,14,31),(0x1af92d37103a67593585332,14,50),(0x51a7c8a4b39fa2ce9a6b74,14,56),(0x10cea199559773265d7aa0,16,33),(0xcb4292fba8559cdf1ff254,16,55),(0x96d035ecfc1cedade0b008,17,43),(0x86bd473c0ca66eefc16b72,17,56),(0xa3df5349ee2f177288b4c8,18,32),(0x55e2bc6dad2fd1382821fe,18,47),(0x1a3ff33319e7de419d53f72,18,48),(0x10a1278d3af0c5ef4579162,18,52),(0x1a220f9c2dbca60987e8c66,18,53),(0x1c5fc619693b8f836d07e92,18,56),(0x7b594ef163ee8d8f91009e,18,58),(0x301e87a7957fff783f3ea4,19,48),(0x6099cd1659c30d65b89ecc,19,56),(0x497bf3f356dfe4be89fd10,19,59),(0x1589db09375f663b96d74,21,40),(0x8c2de92896436d36ca0a0,21,42),(0x950fc7e3395a9f7ca8d2c,21,50),(0x127173258cc4845d8f7fea2,22,52),(0x6e3664b771427779476b60,23,29),(0x40c49abfcd354d3c3c4b6e,23,56),(0x28e67f88d80966b5f824794,24,35),(0x39a9e5635574119769a70,24,39),(0x50416e44c26abaab577af6,24,50),(0x3082b413b2d6a68f6c950aa,24,52),(0x4856cc268009f8d6cfde48,25,50),(0x332a4bd559a6344c506cfa8,26,36),(0x218fc1a43aa6e04f2478d9c,26,52),(0x4cf5016f332bc5aa8fb502,27,50),(0x3ce172c00e97fe0e3ed484,28,32),(0xb5986d2e2afae7f0639358,28,36),(0x58948765a871285740844,29,29),(0x14dcff226201ebcebfc56,29,39),(0x46fc697ead2a4b017d770,29,40),(0x65e8a95b51d8633b822cc,29,42),(0x14aec9af1cb402244a2b228,29,46),(0x85dd97ac8b13b66ab2fd6,29,48),(0x439b097778b935b7495024,31,31),(0x4c5206e5419267bbf324b6,31,49),(0xac445405a7f4fac79fe6f2,31,56),(0xcd402e76fc60ec9fd94ee0,32,32),(0x1b0b0b68e782e7e652fca0,32,39),(0x7ae30877287adbfaa508,32,43),(0x6523b981ca4d3c39a6805c8,33,36),(0x21918d0ade273264e1de544,33,56),(0x1be89c133c6471589327d6,35,42),(0x5ef3332dd93e03bdbc04fe,36,38),(0xc2c6b906f4037fdad28160,36,39),(0xa10d4b1b5cc7e6f14f1c46,36,40),(0xd83eb79424a9ea335fe3e,36,41),(0x342fc7224b985aee16fe75,38,50),(0x1754bdf1026a81eb8ed47,38,52),(0x288f5060765256e51ee2dc,39,43),(0x3d228a43e4211ebc30ba89,39,48),(0x68381ca33ad50f1042c342,39,55),(0x12c64e713991e34da4fdcd,39,56),(0x29df1840f6bd2339786929,39,58),(0x38860987ed5044dffae3fb,40,52),(0x3976c4ee9ada0608ff663,40,55),(0x51c6c8173678c4071416c7,40,57),(0xbe8e0112519d66db8e391,41,48),(0x186ac68a19e6314be76747,41,50),(0x1c687f6583d4c54f851160,41,55),(0x24b201f29f79741128686a,41,57),(0x16b520e46100057841659,42,49),(0x7bf0494ad2ac0e7a93aaa,42,50),(0x26ad427812fb97efb59211,42,58),(0x2033fffa755c940811bd2e,42,59),(0x2aca27f26feeeda9b879b4f,47,47),(0xa1eb82df8105411696bc93,48,48),(0xf863c802a0acbd691bc6a,50,58),(0x2852382ed3bab13b842a450,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6575

namespace W113Vega13.C00.N6576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x35ee7ec5d1b0f5e48,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02033a01390238023501340232022e012d0325020e0915]⟩,⟨2,0x1e34433943f04d78,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a3a0a3505300a2d052c0525021d021906151913]⟩,⟨2,0x77d92445e677bd10,0x1001120111000,[.raw 2 0x1f5f57f 27 0xf3905380a3505340f320a300f2d052b1e24061804141e17013102]⟩,⟨2,0x2e821826107ab0fd0,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5350534052e052b142402200618020e1411012c02]⟩,⟨2,0x146ef1c9bc3f6e570,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2fb68c8fe16196b46,0x1211011000011,[.raw 2 0x1d75ff5 25 0x33a01390238023501340232022e012d0325020e0915012b02]⟩,⟨2,0x52d849ed44cd217e,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x173e8ca6853f95a2c,0x1011011200011,[.raw 2 0x1d75ff5 23 0xa3a0a3505300a2d052c0525021d021906151913012b02]⟩,⟨2,0x3437a5e6283367680,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020204]⟩,⟨2,0x46728490c58bd9a70,0x100101011021,[.raw 2 0x37ddd7d 10 0x13a012e012b06013302]⟩,⟨2,0x187a29d83e2edd918,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020204012d02]⟩,⟨2,0x8322dea19cb20b98,0x110101201110,[.raw 2 0x35ddf57 31 0x373a0a361e330a320f30052f372b0127142402210e2010152801551b012d02]⟩,⟨2,0x90ca3dca9967f00,0x110021000111,[.raw 2 0x35fdfd5 27 0x131020f3905380a3505340f320a300f2d052b1e24061804141e17]⟩,⟨2,0x104ee1eab2dd8a500,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6576.length) := [(0x9f642dd91be2a0c40,13,58),(0x6e90be3584c1bade0,14,50),(0xb397653e33e9a3d70,14,55),(0x2e38c3b7df023a20,16,56),(0xa902d27c2a020cb44,17,43),(0x18086ea9b370ffcb0,17,47),(0x3fb7c6caa15f39f06,20,43),(0x5e23373aa033cec90,20,52),(0x1c933dbf3056c8e0,21,21),(0x5b0cbb6beb8ee5c50,21,51),(0x15708e80b281f7a80,22,43),(0x66f3e3e43cbd89540,24,24),(0x7b9ad6940b5b94560,24,36),(0x67ffe24656a0ff640,24,47),(0x42583bb532dbb0150,24,50),(0x2cf01698ce637ac30,24,52),(0x93ae583d4a6022fb0,24,56),(0x979d5f34f9c60e590,24,57),(0x1eeed6b8cb69450ca0,24,58),(0x88323b2d0df27cc68,25,45),(0x86ac3bbea029735e0,25,48),(0x6b1f4b97fa440fe40,26,36),(0x43751cf5f7646550,27,50),(0x1a42adf3aab460100,28,36),(0x1bcb9b33be79c6b40,29,29),(0x5dc2dc37cd33ea990,29,32),(0xfe2505a156fbcc0,29,40),(0x15bd487b0902da8,29,41),(0x1312c530b8f944ed0,29,45),(0x5583940e422d87588,29,48),(0x78f1c17abf5695dc8,29,50),(0xa0249718808348d28,29,52),(0x3e8b53042863323f0,29,58),(0x3a04bd047648a8980,32,34),(0xdea479ee0c25ffb0,32,43),(0x32f9e9b0368c609f8,32,45),(0x2581c49a288fc9910,32,48),(0x14aa47768e0c9c60,32,52),(0xe3ae1eecb976cf940,33,36),(0x22fb0f0fe7f2b2590,33,43),(0xf9a209507d6e32f0,33,45),(0x4bc8ae0db1c987320,33,48),(0x39883152d1db71500,33,56),(0x1185ab7eff09f4e2e0,33,58),(0x206f9b3def36d62c0,35,51),(0x7aa4ab1ec7f2c7d0,36,38),(0x41e5a4eac4f809f0,36,40),(0x2c90029a16b3cda50,36,55),(0x754123a6a1715968,38,55),(0xa3ccdbaf1a68a68,39,55),(0x5c13139ee753a30,40,52),(0x4778a3edc44fc2f0,42,46),(0x54d226affca7f3b0,42,47),(0x8057cc87811f5aabf,43,43),(0x5139dfa6fb7935e1d,43,48),(0x1209fc88d60e5ed9d3,43,52),(0x4965c9bc1cfff96d1,43,53),(0x79a82b4d834158570,45,49),(0x61ef7c74653b4fe74,45,53),(0x3af1dac15b1b1d8f0,46,48),(0x9783dcca224003af0,46,56),(0x194b619b0eb48f880,46,57),(0x543cfce21b2083eb8,46,58),(0x8580348674693e460,47,48),(0x16ddc9a108f50b3d00,47,56),(0x194b619b0eb48f880,50,50),(0x10317ec85885eca4a8,50,55),(0x31398e37de45de810,51,51),(0x179835952d54ae4808,52,52),(0x13265c27f4652fa780,52,56),(0xc8d453a30fb623078,52,57),(0x24f82dcd2d674fef0,53,56),(0x8c8c8acfdad1f91d0,54,56),(0x143934ac3cd24a1360,54,58),(0x4002de203e2382aa8,55,56),(0x489cfbe860b6c568,56,56),(0x88f598104a45540b8,56,58),(0xd11910429d802bb78,57,58)]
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
theorem conclusion : AffineWireTree.Solves t6576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6576

namespace W113Vega13.C00.N6579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7417c6b710bcf6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x41a5c0a209ff52,0x1011010200110,[.raw 2 0x1d77fd7 27 0x1330205390f37053405320530052b0221021f041602120a001417]⟩,⟨2,0x8772ec2d0b3fce,0x1001010121100,[.raw 2 0x1f7775f 21 0x1380202040537053505340a240221061d020e0f0f]⟩,⟨2,0x673cbcae21efee,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x16a498fb9e383e,0x1001120111000,[.raw 2 0x1f5f57f 28 0x19138193201280196241c1d2618081714140a12081001d715013102]⟩,⟨2,0x2963dcd60e9846,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21edaff61d54b0,0x100101211000,[.raw 2 0x37ddd7f 32 0x1390137013501320130012b020d0533052d052b0a24021d04160215020e0f11]⟩,⟨2,0x824316dc0fad30,0x120101011001,[.raw 2 0x37ddd7d 6 0x13902013302]⟩,⟨2,0x637e32391ed294,0x101101210001,[.raw 2 0x375ddfd 10 0x1370209020006013502]⟩,⟨2,0x3ae2e3a3d4234,0x110101021001,[.raw 2 0x35ddf7d 10 0x139020133012e012b06]⟩,⟨2,0x8dde8db423001a,0x1011010200111,[.raw 2 0x1d77fd5 32 0x533052d052b0a24021d04160215020e0f1101390137013501320130012b020d]⟩,⟨2,0x2898bcf9cb9d42,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x233673d0fbe7ce,0x110101020011,[.raw 2 0x35ddff5 21 0x537053505340a240221061d020e0f0f0138020204]⟩,⟨2,0x19740069563a96,0x1000120111100,[.raw 2 0x1fdf55f 19 0x537053505340a2402210618020e0f0f012c02]⟩,⟨2,0x63e7d2f16c1028,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0x13b474fa4632e6,0x110101020111,[.raw 2 0x35ddfd5 21 0x5370533052d0a240621021d020e0a020f11013802]⟩,⟨2,0x63c74f0aacd922,0x1001010121000,[.raw 2 0x1f7777f 21 0x1380205370533052d0a240621021d020e0a020f11]⟩,⟨2,0x26eb139fb084b0,0x111021000011,[.raw 2 0x357dff5 19 0x12c020537053505340a2402210618020e0f0f]⟩,⟨2,0x92eef7dbe8224,0x1010010201110,[.raw 2 0x1df7f57 10 0x1350201370209020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6579.length) := [(0x555bf8835bb1fde,0,56),(0x3127210b95e870,2,39),(0x5b1b3f652c48fc,2,42),(0x349aa948a3246f8,12,17),(0x199b57f6713e1d8,12,22),(0x4df4a6f141f750,12,26),(0x5776a1587272918,12,33),(0x305b2838225f38,13,22),(0x156de765213e67a,13,57),(0x127fbb0650f304,14,14),(0xeb64679e9f780,14,24),(0x150d3b900c36,14,39),(0x860d204cf0d4,14,42),(0x1d791ad403d9cf0,14,50),(0x1d75af339aecd0,15,22),(0x7de2664aa69abc,16,33),(0x49a63601035008,16,47),(0x457737790273a4,17,55),(0x1cfb85108e7bb6,18,45),(0x46942e12b8054a,18,47),(0x2ec45ccee16e348,18,55),(0x6f2cb1c7ee1bb8,18,56),(0x156cc4e7e821f7c,20,47),(0x9cf4a396d8914c,20,51),(0x1a461ee6230f39c,20,53),(0x6c905d330e69dc,21,29),(0x2e754c9e796fb0,22,29),(0x17f188138276d8c,22,36),(0x770a65f96f1c20,22,45),(0x7e24a31752c184,22,47),(0x1561731b8654854,22,51),(0x2a60eae462b49d0,22,52),(0x16e79ca3c08ed6,22,55),(0x468d2563ae465e,22,56),(0x1b6d29dba26614,24,39),(0x49a63601035008,24,43),(0x242c11a2b5cbe8,24,47),(0xd65e47ecc0e40,24,51),(0x2b711a14076d872,24,52),(0xb8ef22ba1e64a2,24,53),(0x1daa1ec0e2f0f9e,24,55),(0x2896a402a1b0cf0,24,56),(0x2e64075ad8cc98,25,29),(0x49a63601035008,25,57),(0x180ef54c8068ae,27,55),(0xb613a44f4c576c,29,29),(0x765bf6ddab4720,29,31),(0x10a59b116acb95e,29,48),(0x8707da9e37d6bc,29,52),(0xa100061656ebc8,29,53),(0x49a63601035008,31,43),(0xcce49fa27bf400,31,56),(0x934c6c0206a010,32,43),(0x2458749afeb6d2,32,57),(0x15306acbece3eaa,33,43),(0x49a63601035008,33,57),(0x6acb63d8a08418,36,38),(0x2a3038f810d214,36,39),(0x1fc82e598917072,36,54),(0x21bc022b5daddf,38,50),(0x42a7296b9305c,40,47),(0x5fcc39e68adf12,43,52),(0x5fcc39e68adf12,45,48),(0xfe0e56fad69553,45,50),(0x3c74bd503c6bb02,47,47),(0x406737ec55b99a3,47,52),(0x115118b38d5ac1f,47,56),(0xb81f8702884814,48,51),(0xb81f8702884814,48,55),(0x777937477e3352,50,50),(0x2973ed3bf4f98f2,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6579

namespace W113Vega13.C00.N6580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc907655885a,0x1001120111000,[.raw 2 0x1f5f57f 28 0x19138193201280196241c1d2618081714140a12081001d715013102]⟩,⟨2,0x353be59056d6,0x1001010101120,[.raw 2 0x1f7775f 21 0x1390203040537053505340a240221061d020e0f0f]⟩,⟨2,0x8c5741243748,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xe78bbc3be4d7,0x1001010121100,[.raw 2 0x1f7775f 21 0x1380202040537053505340a240221061d020e0f0f]⟩,⟨2,0x717d5e296989,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65ccc52685ac,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1330201370203020006]⟩,⟨2,0x7ac541849f4b,0x1000120111100,[.raw 2 0x1fdf55f 19 0x537053505340a2402210618020e0f0f012c02]⟩,⟨2,0x912062676574,0x110101010021,[.raw 2 0x35dddfd 21 0x537053505340a240221061d020e0f0f0139020304]⟩,⟨2,0x885d0c0e1b17,0x110021000111,[.raw 2 0x35fdfd5 28 0x13102019138193201280196241c1d2618081714140a12081001d715]⟩,⟨2,0x803436c54c08,0x101101010021,[.raw 2 0x375ddfd 25 0x5390a320530052f052b0a240221061d02180a001415013502]⟩,⟨2,0x50cae09636f5,0x1011010200111,[.raw 2 0x1d77fd5 23 0x533052d052b0a24021d04160215020e0f110137020304]⟩,⟨2,0x109b342977a7,0x110101011021,[.raw 2 0x35ddd7d 21 0x536053505340a240221061d02120a030f11013902]⟩,⟨2,0x16fad588671f,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x534107a29293,0x100101211000,[.raw 2 0x37ddd7f 23 0x1370203040533052d052b0a24021d04160215020e0f11]⟩,⟨2,0x1210b0e54dd6,0x111021000011,[.raw 2 0x357dff5 19 0x12c020537053505340a2402210618020e0f0f]⟩,⟨2,0xf4dc985c674,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6580.length) := [(0xd4d576eb3c2,0,40),(0x2110111b593ff,0,52),(0x89d23c35773f3,0,56),(0x2b7263c310c1,2,39),(0x4ca2d94f1aaa,2,40),(0xd6f51a3d6d00,3,16),(0xa610099eac86,3,31),(0xab2c87679dfb4,3,52),(0xa434b35edabc,10,20),(0x73a6ddafbe62,12,13),(0x1485fda762e28,12,16),(0x654afbad60,12,20),(0x1f88ef7633a00,12,22),(0x1c3df593e7a8,12,26),(0x8cf8e1d2d8632,12,33),(0x8c11b2f53f390,12,47),(0x32c61163e377,12,53),(0x145fa127c72e,13,24),(0x587aa4a2839e,14,36),(0x1d3c9eb59a,14,38),(0x1c5798a54ad0b,14,50),(0xdb8f25749c7c,14,52),(0xaa209be67227,14,54),(0x66c92854b0e8,14,55),(0x131ecef0cc9,17,39),(0xe65d35dee38c,17,57),(0x9d76a6626942,18,32),(0x273acb69924,18,35),(0x118b6d0b016e3,18,47),(0xb260e01568c,18,48),(0x21c2b7e9dc584,18,52),(0x6a2132d15d77,18,53),(0x1c457f6990fd4,18,55),(0x15f1359632df2,18,56),(0x615a2ac005ae,18,57),(0x4de6730f2bbe,22,22),(0x497f448eafe6,22,29),(0xf565eea61851,22,45),(0x32a2dd332e96,22,52),(0x19e4d470e117f,22,53),(0x128dfeb086656,22,57),(0x730c70dfaced4,24,36),(0xe7a1fcac2b6a,24,45),(0x184a9cbb7114b,24,52),(0xa1dc44b205f3,24,53),(0x20b9f250170d5,24,55),(0x22131778fffa9,24,56),(0xd6c59158f8f8,24,57),(0x21ca94df37c0c,28,36),(0x1a63ff388770c,29,29),(0x201219338741e,29,36),(0xcec6ba44c46f,29,45),(0x237289919ea42,29,48),(0x2bf11fa8e42e8,29,52),(0x3df488ac5732,29,57),(0x5e56d231966a,31,32),(0x1b8c3c55e5c34,32,36),(0x9909df39c088,32,43),(0x32048153fcec6,33,36),(0x46cfe389ef0,33,40),(0x28723fa4fd272,33,43),(0x10775dc342736,33,50),(0x2ae4eb426102,33,56),(0x2f55a8caaf3,39,43),(0x13608bdf6075,39,48),(0x91cf1858646,42,43),(0x1bdf2303585e,43,55),(0x17e98ae106154,43,57),(0xbf4c570830aa,48,48),(0xb6a43b099cdc,48,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6580

namespace W113Vega13.C00.N6582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x44f99303b7628360,0x101101210001,[.raw 2 0x375ddfd 25 0x53805370532052d052b021d021c0218021502120f15013502]⟩,⟨2,0xd2cf9947a9aa4694,0x101101010021,[.raw 2 0x375ddfd 23 0x5380a320530052f052b0a24061d021a02181413013502]⟩,⟨2,0x715904d9ae77b732,0x1000120111100,[.raw 2 0x1fdf55f 19 0x537053505340a2402210618020e0f0f012c02]⟩,⟨2,0x215feb20a1877ee6,0x100101211001,[.raw 2 0x37ddd7d 27 0x5380a370a3405320530052b0221021f021c021602121417013302]⟩,⟨2,0x789ea8b5d304062e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1465598a82763a0a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x359bb17428793a9a,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020904013802]⟩,⟨2,0x12c7a1d9bbb252ea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x105f180b8d6dff9c,0x1010010201110,[.raw 2 0x1df7f57 25 0x13502053805370532052d052b021d021c0218021502120f15]⟩,⟨2,0x16d53b7ec750e48e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x235e735bbfc54f44,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5381e331e2d012a0a210c163c0d0137020304]⟩,⟨2,0x40ba10478a484adc,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x2d5df526bc87fd26,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020134020904]⟩,⟨2,0x3a187d828b0ac4ae,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x304a68b2e356ae2e,0x1001010201111,[.raw 2 0x1f77f55 25 0xa38053505340a320530052f052b041806160f130137020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6582.length) := [(0x15a1c6bacad05e5a,3,57),(0x194e64a2b30d4e8c,12,33),(0x65fd68f03c03d3ab2,12,46),(0x46c24c3e372bf41b4,12,47),(0x626c6f66cfbaac15a,12,54),(0x4d6bcede8a7795e80,12,56),(0x8a2c451331a33226,13,43),(0x2562f40f707a11834,14,36),(0xc6d4af9296da795a,14,50),(0xac0779fdcf1c7168,14,52),(0x70c49e31c67a68f6,14,56),(0x44eb74678e3e99e2,15,43),(0x8494194dae6583ca,15,56),(0x2246848fed7731ce,16,47),(0x420b5823795931ba,16,52),(0x9fae956641efa7b4,16,56),(0x13bdbfbfe560b61c,16,57),(0x4addeb97b29c01f4,18,47),(0x19976dafa883d7df8,18,55),(0x1b0ab2d9681fca84e,18,57),(0x75592b533a197a8,20,24),(0x6ef62f3ea88da45c,20,47),(0x19430044f6b0f288,20,55),(0x3c9fdf1e88b46f24,20,57),(0x483b0b9f74772f52,21,50),(0x3a54b0b5374bc428,22,35),(0xab6c349fcd36f268,22,47),(0x837169e8410977f6,22,51),(0x198f0db5b64597100,22,52),(0x7361379fe4a3ca88,22,53),(0x3fd977fb043cf8684,24,36),(0x1be44f656654f26,24,39),(0x1642e009169b855e0,24,47),(0xe5918ae12b4e34d2,24,48),(0xaa197d53d0c18f58,24,53),(0x1d22f29fb610cf2c2,24,55),(0x3744e86e13dae0dc,29,29),(0x22fdf20151a17f588,29,45),(0x2194616e9a86834d6,29,46),(0xbb5ddff741cad014,29,48),(0xaca56f9114fc1b1c,29,52),(0x6ad60e5947e0c654,29,55),(0x1703d310407573ed4,29,56),(0x2761719c2b6038168,29,57),(0x213b37f47ea6a7c8,31,47),(0xbf61b1e632a68a4c,31,57),(0x6a8d9e4d70553b4bc,36,36),(0x569a908ee11eb62fa,36,43),(0xf9fe430254af9d2a,36,50),(0x30e9364b75f0f7a38,36,55),(0x684aef34c2df5b2ba,36,57),(0x205af5128b2cc537,39,57),(0x21a4814e83e3171e,40,46),(0xab6a11971175fb0,40,50),(0x4c07dc846f525c23,40,52),(0x77e3aa2f8ae1b1c,40,54),(0x197ac0dc8e1fd63b,40,57),(0x146eaa4086bd02db7,43,46),(0xd10256a32eb26a32,43,47),(0x37fe4bbeca66a03cc,43,52),(0x21e5df34fa391817e,43,55),(0x19a923cd9bc21fdb7,43,57),(0x25c91d1cfdc42f3b0,45,48),(0x40511d55275f45d5,45,53),(0x289e10a734cff9a5b,46,50),(0x1e2c525f9a004e6bf,47,47),(0x53feed03c79d17b08,47,52),(0x2eb8e21e71e4c4430,47,56),(0x9a9e01058833ad02,48,48),(0x180a15a3567a73581,48,51),(0xec9f47089337e00a,48,55),(0x916562b0e3c8c817,50,52),(0x181f1e545c5ae2198,50,55),(0x194f2a749a39d4136,50,56),(0x391a8d13c7ef5180,50,57),(0xeced00c2e5fe1194,55,55),(0x14cae31b6573f5eb8,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6582

namespace W113Vega13.C00.N6584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1681672bc4a98d2cb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x262d14b11bcc3688e,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b024b3a6439193764351930192e192c032802271e1d0a19461501fa19]⟩,⟨2,0xe81370f158f2fd072,0x1000120111100,[.raw 2 0x1fdf55f 19 0x537053505340a2402210618020e0f0f012c02]⟩,⟨2,0x2435f94fecad082e72,0x111021000011,[.raw 2 0x357dff5 19 0x12c020537053505340a2402210618020e0f0f]⟩,⟨2,0x64902fa45bfd242ee,0x1001010120110,[.raw 2 0x1f777d7 10 0x133012e012b06013a02]⟩,⟨2,0xce38f3601057c2e9e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8677448ac27f5d2de,0x100101211001,[.raw 2 0x37ddd7d 27 0x5380a370a3405320530052b0221021f021c021602121417013302]⟩,⟨2,0x1e0b1db4834530a8a8,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020139020204]⟩,⟨2,0x9c2231c5386aa71d8,0x120101011001,[.raw 2 0x37ddd7d 6 0x13a02013302]⟩,⟨2,0x1057794fcf73dc38c6,0x101101010021,[.raw 2 0x375ddfd 29 0xf390a3805371e320a300f2f0a2b0a240a21101d0c1802134119013502]⟩,⟨2,0x1e6ddbed6b40fe0be,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xafa9494b9b2678df4,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0203c23604290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x1089299ece51291b04,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x23cabd7c78d81df64,0x1010010101120,[.raw 2 0x1df775f 29 0x135020f390a3805371e320a300f2f0a2b0a240a21101d0c1802134119]⟩,⟨2,0x282262fe44cc934e2,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013a0133012e06]⟩,⟨2,0xa689a2a5cbf33a62c,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13a0133012e06012b02]⟩,⟨2,0x449da3f380a98355c,0x1001010200111,[.raw 2 0x1f77fd5 21 0x139020204023a0137013501330130012c012b020f]⟩,⟨2,0xea10dc1fcd9990118,0x1011010200111,[.raw 2 0x1d77fd5 28 0x5381e331e2d012a0a210c163c0d013a0137013501320130012b020d]⟩,⟨2,0xc8f675716a05d9f96,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x1bf3b6ebae200fb54,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6584.length) := [(0x4e5e18166c178b73e8,12,33),(0x12b9f38faeed079cf2,13,47),(0x102c86932ecc24a80,14,46),(0x214f6f0f918855a0f6,14,50),(0xf534a40be1b5e5ac6,14,54),(0x49b558d7dad104af16,14,56),(0x1e5f3fc59ebcb21370,15,36),(0x4a676ed72b5abfdce,15,43),(0x120bbb0afd4bd579a2,15,52),(0x41985425414353aae8,15,58),(0x1740cb78018b9bfaf0,16,24),(0xd79d65be3c706e96c,16,33),(0x2d0e9606c4a5348cfc,16,47),(0x303887e9764abfe0a6,16,53),(0x29b0047b46cadebfa6,16,58),(0x1e056c14e479f7ff10,17,52),(0x13bb35671923915f30,17,53),(0x1fb63039c6f3465d1c,17,55),(0x264f35cf187e17c2ce,18,47),(0x19af537daa9a409a46,18,52),(0x12d3460e217d6eff5e,19,47),(0x27428536c07d793578,20,24),(0x39e7a114ef0afe62,20,47),(0x270a0d19bce105244,20,54),(0x16da2840b33f6b3838,21,51),(0xf574cf97e0f6cb4ea,22,46),(0xead899cb7b193f152,22,48),(0x4e6acf71c2c76f0b74,22,52),(0x4abf40e52d0174b6c6,22,53),(0x2b84219eb1ac6d97e6,22,54),(0x126f05f62b5e9b8cbc,22,55),(0x5b33ed580612c3390,23,29),(0x822556655825f674,24,24),(0x132189fd9165d2daf4,24,36),(0xee366ed7422bf554a,24,43),(0x3f13b923196c4acc84,24,48),(0xb62dff41afd6e73d2,24,53),(0x2d719d9be97a659c94,24,55),(0x1757d91ff05d1c2892,24,57),(0xdb521582a3fdae32c,25,29),(0x1a405e40fc9b4f04fc,25,45),(0x3bfcd842a1f556a6f4,26,47),(0x8889f186dd97d8390,29,29),(0x3f59c3a62bca0723fc,29,31),(0x12480b40a62abc4b2c,29,46),(0xa1e6ea7af5f88fdd24,29,48),(0xbeb8e7725d9594fd8,29,50),(0x324332fd76529493aa,29,52),(0x25d062c27137ba2c0a,29,58),(0x1b794ecb92faf1da1a,32,43),(0x4a3565bf903f33a882,32,48),(0x223b47d474c5ddd480,32,55),(0xe9e0123f96d011fe8,32,56),(0x691b69e2abeb27ad18,32,57),(0x8437cde2216f013a4,38,48),(0xb92ff442af43b546a,38,56),(0x737ea805f35c1d1bf,38,57),(0xa0a8df0147c1c3a4,39,47),(0x7ae23fcef6f808c1c,39,54),(0x4c6892656e9720d25,40,52),(0x9387f09058b076cfb,40,54),(0xa4ce5aac5b8d76df,40,58),(0x23aa1ed95aaa5edd1c,43,43),(0x117710009bb9023cb0,43,48),(0x3629cf52e6ea74ebc9,45,48),(0x3776f54e8a22b09db3,45,57),(0x9c3cdb41461b6dca98,46,57),(0x2a0c1c4b779a85da90,47,47),(0x103f8faf048395108c8,51,56),(0xdb2814a5c7246a4b19,51,57),(0x52202d380caf07de7c,55,56),(0x8c82e65ad2b380e581,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6584

namespace W113Vega13.C00.N6585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5b8868f7d86925f4,0x1001010101120,[.raw 2 0x1f7775f 23 0x13a02030405380537053505340a240221061d020d1411]⟩,⟨2,0x53ffefa16beff0b0,0x110101010021,[.raw 2 0x35dddfd 23 0x5380537053505340a240221061d020d1411013a020304]⟩,⟨2,0x6cc8399610485728,0x1000120111100,[.raw 2 0x1fdf55f 19 0x537053505340a2402210618020e0f0f012c02]⟩,⟨2,0x494a90b6247e0c6c,0x111021000011,[.raw 2 0x357dff5 19 0x12c020537053505340a2402210618020e0f0f]⟩,⟨2,0x5fa60a280a44c48c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7504f8be2578cfc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x27d7322997c2ac58,0x100101211001,[.raw 2 0x37ddd7d 27 0x5380a370a3405320530052b0221021f021c021602121417013302]⟩,⟨2,0xd30adf9012a0c0c,0x110101011021,[.raw 2 0x35ddd7d 27 0x538053605352334052f012714240a210220141d28033217013a02]⟩,⟨2,0x5df82a0c0a2ed60,0x110101211001,[.raw 2 0x35ddd7d 28 0x643832374b357d3402290328282114200a1e501c0a1202c517013a02]⟩,⟨2,0x4650b18c9d47a37a,0x101101010021,[.raw 2 0x375ddfd 29 0xf390a3805371e320a300f2f0a2b0a240a21101d0c1802134119013502]⟩,⟨2,0xc4bec8fa4e8783a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2aa50d7d2dced06a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x16253c0964fb2df6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x21addef861a0953a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x559d09f597d9e098,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5381e331e2d012a0a210c163c0d0137020304]⟩,⟨2,0x9489b7019704678,0x1011011200011,[.raw 2 0x1d75ff5 29 0x233919380a373c350a3423300a2e232c02280e1d02191c157819012b02]⟩,⟨2,0x180c57979d29ecc,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6585.length) := [(0x1d971c49f6b2d9da,3,38),(0x37363da3bf9a2aa32,3,54),(0x37c3d1caccce1a616,9,48),(0x86c2f4143dad4a64,12,13),(0x7de09ad219dd6230,12,15),(0x2c8a6a1ff93491370,12,33),(0x12ed3c8d6d51aa6b2,12,47),(0x10776b61b19e6a7a8,13,56),(0x1273e2812074aaf4,14,29),(0x614b53ef337bd694,14,31),(0xf064dd81c4bcabc8,14,36),(0x61fa09986ee4b968,14,44),(0x1e9a72b8c598a6c6,14,50),(0x71c279fc7c358b04,14,52),(0x37ccf77e79cfd890,14,54),(0xd5e49dbbed4dfa42,14,57),(0x8d56fb9f0919f54,15,33),(0x855c0249fb114cd8,15,52),(0x4334f247749a5cd8,15,56),(0x396ad4518f72a5fc,16,24),(0x12a43de40d3eb47c,17,48),(0xa5d5343d05f98a66,18,47),(0xc21b6d8e7082e39a,18,52),(0xcdb5ca284533681c,18,54),(0xb359aa0fafc58804,18,58),(0x1d765f83e7bd7eec,20,24),(0x52bbb792dad94f80,22,22),(0x1f759d9d1b937ec6,22,48),(0x12b5a2de468c1405c,22,52),(0x278f700575dd93ec,22,53),(0x83a205ab617af62e,22,54),(0x11d163060f8b95ff6,22,58),(0x368da2d11d05ece0,23,45),(0xed9470d9368d1e74,24,29),(0x36bcf07b5a63cdefc,24,36),(0x633f0346e6eea25a,24,48),(0xcf8d3b60bfe11a5a,24,52),(0x8a0ab38bc3c7fbb8,24,53),(0x17341f30351baf45c,24,55),(0x285834f549d58164,24,57),(0x864586b29097b8c4,26,52),(0x86f7c7f9a2ea0d48,28,48),(0x394989618f9104cc,28,50),(0x98460d70f661bc70,29,29),(0x23ab8547c55261cc,29,33),(0x167bae8fe604ba2ec,29,36),(0x73acfd7cea47876,29,40),(0xa4a88f0e7dae69b6,29,46),(0x1c667862fcf5f885e,29,52),(0x12f29766a95010084,29,56),(0x998127ae65649f50,32,36),(0x336995a8b5961de,32,39),(0xa67d98cbdc3d90c,32,40),(0x75e362babfcac7fa,32,43),(0x3ca3f64bd3a9c89c,32,50),(0x1a6a3a843615f2650,32,56),(0x9f6037013e67b5ee,32,57),(0x24a3f25377abd5030,33,36),(0x3afd5c8e8dd4142,33,40),(0x2b5a846e5a5f2c2e,33,43),(0x70b33425c8b6cf60,33,52),(0x51171a5211e711d,38,48),(0x5ac112ef09e66a5,38,56),(0x844376ede0fcc49,40,47),(0x247f312e03579cd3,40,52),(0x10ec3a6ee43d7c3d6,43,43),(0x1a42e46b68af09d7a,43,48),(0x13c9e0665f57af287,43,52),(0x4eb2b77ddb63fdcd,43,55),(0x1599d97617d157a57,45,48),(0x142faf6855745553a,47,47),(0x1097636c185144a80,48,48),(0xa967163d73c73918,48,58),(0xae3d7db1755fdf49,51,56)]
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
theorem conclusion : AffineWireTree.Solves t6585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6585

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6585 : AffineWireTree.Solves t6585 goal := N6585.conclusion
theorem solve6584 : AffineWireTree.Solves t6584 goal := N6584.conclusion
theorem solve6583 : AffineWireTree.Solves t6583 goal := AffineWireTree.combine t6583 l6583 goal solve6584 solve6585
theorem solve6582 : AffineWireTree.Solves t6582 goal := N6582.conclusion
theorem solve6581 : AffineWireTree.Solves t6581 goal := AffineWireTree.combine t6581 l6581 goal solve6582 solve6583
theorem solve6580 : AffineWireTree.Solves t6580 goal := N6580.conclusion
theorem solve6579 : AffineWireTree.Solves t6579 goal := N6579.conclusion
theorem solve6578 : AffineWireTree.Solves t6578 goal := AffineWireTree.combine t6578 l6578 goal solve6579 solve6580
theorem solve6577 : AffineWireTree.Solves t6577 goal := AffineWireTree.combine t6577 l6577 goal solve6578 solve6581
theorem solve6576 : AffineWireTree.Solves t6576 goal := N6576.conclusion
theorem solve6575 : AffineWireTree.Solves t6575 goal := N6575.conclusion
theorem solve6574 : AffineWireTree.Solves t6574 goal := N6574.conclusion
theorem solve6573 : AffineWireTree.Solves t6573 goal := AffineWireTree.combine t6573 l6573 goal solve6574 solve6575
theorem solve6572 : AffineWireTree.Solves t6572 goal := AffineWireTree.combine t6572 l6572 goal solve6573 solve6576
theorem solve6571 : AffineWireTree.Solves t6571 goal := N6571.conclusion
theorem solve6570 : AffineWireTree.Solves t6570 goal := N6570.conclusion
theorem solve6569 : AffineWireTree.Solves t6569 goal := AffineWireTree.combine t6569 l6569 goal solve6570 solve6571
theorem solve6568 : AffineWireTree.Solves t6568 goal := AffineWireTree.combine t6568 l6568 goal solve6569 solve6572
theorem solve6567 : AffineWireTree.Solves t6567 goal := N6567.conclusion
theorem solve6566 : AffineWireTree.Solves t6566 goal := N6566.conclusion
theorem solve6565 : AffineWireTree.Solves t6565 goal := AffineWireTree.combine t6565 l6565 goal solve6566 solve6567
theorem solve6564 : AffineWireTree.Solves t6564 goal := N6564.conclusion
theorem solve6563 : AffineWireTree.Solves t6563 goal := N6563.conclusion
theorem solve6562 : AffineWireTree.Solves t6562 goal := AffineWireTree.combine t6562 l6562 goal solve6563 solve6564
theorem solve6561 : AffineWireTree.Solves t6561 goal := AffineWireTree.combine t6561 l6561 goal solve6562 solve6565
theorem solve6560 : AffineWireTree.Solves t6560 goal := N6560.conclusion
theorem solve6559 : AffineWireTree.Solves t6559 goal := AffineWireTree.combine t6559 l6559 goal solve6560 solve6561
theorem solve6558 : AffineWireTree.Solves t6558 goal := AffineWireTree.combine t6558 l6558 goal solve6559 solve6568
theorem solve6557 : AffineWireTree.Solves t6557 goal := AffineWireTree.combine t6557 l6557 goal solve6558 solve6577
theorem solve6556 : AffineWireTree.Solves t6556 goal := N6556.conclusion
theorem solve6555 : AffineWireTree.Solves t6555 goal := N6555.conclusion
theorem solve6554 : AffineWireTree.Solves t6554 goal := AffineWireTree.combine t6554 l6554 goal solve6555 solve6556
theorem solve6553 : AffineWireTree.Solves t6553 goal := N6553.conclusion
theorem solve6552 : AffineWireTree.Solves t6552 goal := N6552.conclusion
theorem solve6551 : AffineWireTree.Solves t6551 goal := AffineWireTree.combine t6551 l6551 goal solve6552 solve6553
theorem solve6550 : AffineWireTree.Solves t6550 goal := AffineWireTree.combine t6550 l6550 goal solve6551 solve6554
theorem solve6549 : AffineWireTree.Solves t6549 goal := AffineWireTree.combine t6549 l6549 goal solve6550 solve6557
theorem solve6548 : AffineWireTree.Solves t6548 goal := N6548.conclusion
theorem solve6547 : AffineWireTree.Solves t6547 goal := N6547.conclusion
theorem solve6546 : AffineWireTree.Solves t6546 goal := AffineWireTree.combine t6546 l6546 goal solve6547 solve6548
theorem solve6545 : AffineWireTree.Solves t6545 goal := N6545.conclusion
theorem solve6544 : AffineWireTree.Solves t6544 goal := N6544.conclusion
theorem solve6543 : AffineWireTree.Solves t6543 goal := AffineWireTree.combine t6543 l6543 goal solve6544 solve6545
theorem solve6542 : AffineWireTree.Solves t6542 goal := N6542.conclusion
theorem solve6541 : AffineWireTree.Solves t6541 goal := AffineWireTree.combine t6541 l6541 goal solve6542 solve6543
theorem solve6540 : AffineWireTree.Solves t6540 goal := AffineWireTree.combine t6540 l6540 goal solve6541 solve6546
theorem solve6539 : AffineWireTree.Solves t6539 goal := AffineWireTree.combine t6539 l6539 goal solve6540 solve6549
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v5987 : Valid t5987 x := by
      refine push_valid 38 t5986 ⟨l5986, false⟩ x v5986 ?_
      change 0 ≤ evalLinear l5986 x
      rw [e5986]
      exact hpos 6739 (by decide)
    have e5987 : evalLinear l5987 x = signedMass w 3207 := eval_mask w 3207 l5987 (by decide +kernel)
    have v6271 : Valid t6271 x := by
      refine push_valid 38 t5987 ⟨negLinear l5987, true⟩ x v5987 ?_
      change 0 < evalLinear (negLinear l5987) x
      rw [evalLinear_neg, e5987]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e6271 : evalLinear l6271 x = signedMass w 3271 := eval_mask w 3271 l6271 (by decide +kernel)
    have v6272 : Valid t6272 x := by
      refine push_valid 38 t6271 ⟨l6271, false⟩ x v6271 ?_
      change 0 ≤ evalLinear l6271 x
      rw [e6271]
      exact hpos 3271 (by decide)
    have e6272 : evalLinear l6272 x = signedMass w 5436 := eval_mask w 5436 l6272 (by decide +kernel)
    have v6516 : Valid t6516 x := by
      refine push_valid 38 t6272 ⟨negLinear l6272, true⟩ x v6272 ?_
      change 0 < evalLinear (negLinear l6272) x
      rw [evalLinear_neg, e6272]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e6516 : evalLinear l6516 x = signedMass w 2393 := eval_mask w 2393 l6516 (by decide +kernel)
    have v6538 : Valid t6538 x := by
      refine push_valid 38 t6516 ⟨negLinear l6516, true⟩ x v6516 ?_
      change 0 < evalLinear (negLinear l6516) x
      rw [evalLinear_neg, e6516]
      exact neg_pos.mpr (hneg 2393 (by decide))
    have e6538 : evalLinear l6538 x = signedMass w 4281 := eval_mask w 4281 l6538 (by decide +kernel)
    have v6539 : Valid t6539 x := by
      refine push_valid 38 t6538 ⟨l6538, false⟩ x v6538 ?_
      change 0 ≤ evalLinear l6538 x
      rw [e6538]
      exact hpos 4281 (by decide)
    exact solve6539 x (fun j => hw.nonneg _) (weights_mass w hw) v6539
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
