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
def t6586 := AffineClosure.negative t6538 l6538
def l6586 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6587 := AffineClosure.positive t6586 l6586
def l6587 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6588 := AffineClosure.positive t6587 l6587
def t6589 := AffineClosure.negative t6587 l6587
def l6589 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6590 := AffineClosure.positive t6589 l6589
def l6590 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6591 := AffineClosure.positive t6590 l6590
def t6592 := AffineClosure.negative t6590 l6590
def l6592 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6593 := AffineClosure.positive t6592 l6592
def t6594 := AffineClosure.negative t6592 l6592
def l6594 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6595 := AffineClosure.positive t6594 l6594
def t6596 := AffineClosure.negative t6594 l6594
def l6596 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6597 := AffineClosure.positive t6596 l6596
def t6598 := AffineClosure.negative t6596 l6596
def l6598 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t6599 := AffineClosure.positive t6598 l6598
def l6599 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t6600 := AffineClosure.positive t6599 l6599
def t6601 := AffineClosure.negative t6599 l6599
def t6602 := AffineClosure.negative t6598 l6598
def t6603 := AffineClosure.negative t6589 l6589
def l6603 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6604 := AffineClosure.positive t6603 l6603
def t6605 := AffineClosure.negative t6603 l6603
def l6605 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,1,-1,-1]
def t6606 := AffineClosure.positive t6605 l6605
def l6606 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t6607 := AffineClosure.positive t6606 l6606
def t6608 := AffineClosure.negative t6606 l6606
def l6608 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6609 := AffineClosure.positive t6608 l6608
def t6610 := AffineClosure.negative t6608 l6608
def t6611 := AffineClosure.negative t6605 l6605
def t6612 := AffineClosure.negative t6586 l6586
def l6612 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,1,1,-1,-1,-1]
def t6613 := AffineClosure.positive t6612 l6612
def l6613 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6614 := AffineClosure.positive t6613 l6613
def l6614 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6615 := AffineClosure.positive t6614 l6614
def l6615 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6616 := AffineClosure.positive t6615 l6615
def t6617 := AffineClosure.negative t6615 l6615
def l6617 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6618 := AffineClosure.positive t6617 l6617
def t6619 := AffineClosure.negative t6617 l6617
def t6620 := AffineClosure.negative t6614 l6614
def l6620 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6621 := AffineClosure.positive t6620 l6620
def l6621 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6622 := AffineClosure.positive t6621 l6621
def t6623 := AffineClosure.negative t6621 l6621
def l6623 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6624 := AffineClosure.positive t6623 l6623
def t6625 := AffineClosure.negative t6623 l6623
def t6626 := AffineClosure.negative t6620 l6620
def l6626 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6627 := AffineClosure.positive t6626 l6626
def t6628 := AffineClosure.negative t6626 l6626
def l6628 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t6629 := AffineClosure.positive t6628 l6628
def l6629 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6630 := AffineClosure.positive t6629 l6629
def t6631 := AffineClosure.negative t6629 l6629
def t6632 := AffineClosure.negative t6628 l6628
def l6632 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6633 := AffineClosure.positive t6632 l6632
def l6633 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6634 := AffineClosure.positive t6633 l6633
def t6635 := AffineClosure.negative t6633 l6633
def t6636 := AffineClosure.negative t6632 l6632
def t6637 := AffineClosure.negative t6613 l6613
def l6637 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6638 := AffineClosure.positive t6637 l6637
def t6639 := AffineClosure.negative t6637 l6637
def l6639 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6640 := AffineClosure.positive t6639 l6639
def t6641 := AffineClosure.negative t6639 l6639
def l6641 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6642 := AffineClosure.positive t6641 l6641
def t6643 := AffineClosure.negative t6641 l6641
def t6644 := AffineClosure.negative t6612 l6612
def l6644 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6645 := AffineClosure.positive t6644 l6644
def l6645 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6646 := AffineClosure.positive t6645 l6645
def l6646 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6647 := AffineClosure.positive t6646 l6646
def t6648 := AffineClosure.negative t6646 l6646
def t6649 := AffineClosure.negative t6645 l6645
def l6649 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6650 := AffineClosure.positive t6649 l6649
def t6651 := AffineClosure.negative t6649 l6649
def t6652 := AffineClosure.negative t6644 l6644
def l6652 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6653 := AffineClosure.positive t6652 l6652
def l6653 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t6654 := AffineClosure.positive t6653 l6653
def l6654 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6655 := AffineClosure.positive t6654 l6654
def t6656 := AffineClosure.negative t6654 l6654
def t6657 := AffineClosure.negative t6653 l6653
def t6658 := AffineClosure.negative t6652 l6652
def l6658 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6659 := AffineClosure.positive t6658 l6658
def t6660 := AffineClosure.negative t6658 l6658
def l6660 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6661 := AffineClosure.positive t6660 l6660
def l6661 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6662 := AffineClosure.positive t6661 l6661
def t6663 := AffineClosure.negative t6661 l6661
def t6664 := AffineClosure.negative t6660 l6660
def l6664 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6665 := AffineClosure.positive t6664 l6664
def l6665 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6666 := AffineClosure.positive t6665 l6665
def t6667 := AffineClosure.negative t6665 l6665
def t6668 := AffineClosure.negative t6664 l6664
end W113Vega13.C00

namespace W113Vega13.C00.N6588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa0966d1634b9aafac,0x100101211001,[.raw 2 0x37ddd7d 21 0x13601320130012b02240223020302000211013302]⟩,⟨2,0x1ab8a8726070e202d4,0x110101020001,[.raw 2 0x35ddffd 12 0x136020133012e012b020308]⟩,⟨2,0x2a63e3164efde5717a,0x120101010001,[.raw 2 0x37dddfd 8 0x136020133020304]⟩,⟨2,0x2375fbac9cc41fa21e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x98d47769a3441a906,0x1001010121110,[.raw 2 0x1f77757 12 0x133012e012b020308013602]⟩,⟨2,0x14501e4a9a74093590,0x110101021110,[.raw 2 0x35ddf57 8 0x135020104012d02]⟩,⟨2,0x5943b355f51360f28,0x1001020111001,[.raw 2 0x1f7f57d 14 0x12d020304013501330132022408]⟩,⟨2,0x158163bf9152513194,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3d60bef8831efdb14,0x110101021100,[.raw 2 0x35ddf5f 8 0x13502012e022204]⟩,⟨2,0x4b8d1b3514f46e848,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013402240223020308]⟩,⟨2,0x2a8eb6d9ef5cc310a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x399c18c72e6702b5c,0x101021011001,[.raw 2 0x377dd7d 14 0x1350132012d0203080133022404]⟩,⟨2,0x1d20fe06bb46e5436,0x101021010001,[.raw 2 0x377ddfd 14 0x1350132012d0601330224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6588.length) := [(0x12b2d95da38cd326bec,1,36),(0x4a166d15493b5c168,3,13),(0x7e05f96a232268a254,3,14),(0x12927e25f0b7b9762dc,3,15),(0x32f967fb4bd2b7e00,3,16),(0x2c974110cdbc599b20,12,14),(0xb73129031262f7100,12,22),(0x6025923d448a545b4,12,24),(0x131f31d3f5ef479f59c,12,47),(0xf053aa594741bad058,13,36),(0x5cfcc65ccc2f59ce0,13,48),(0x4eb28fdfb14a31c862,13,50),(0x9eafe7910cbe47d014,13,54),(0x142f351b9e6311180,14,22),(0x11958428bd06bf5498,16,22),(0x17e9e0844dd2ae2118,16,24),(0x2aaddfc150a51800,16,33),(0x1d87f95f727fd7358,16,36),(0x1c2fd8b11fe6284886,16,47),(0x1a0530a7495b1cc226,16,48),(0x1a48bc1e6410ed3422,16,52),(0x63e318b549d162b9cc,18,35),(0x66d5d0a396bd6930de,18,53),(0x820c3e616b3c4f760,20,24),(0xb3f0d9629ce8bf2a,20,39),(0x1347285bae22284840,20,46),(0x728399a5c4a6958a58,22,35),(0x2cc3d3a0b1637156,22,39),(0x1d08db3a4a3a4d5caa,22,49),(0x5d50228332f2debde,22,50),(0x289c573126e0b350f2,22,51),(0x52805c8918e5186134,22,53),(0x9d6d79a9c6ed5b4c,24,39),(0xac1102d8d1ece60a,24,40),(0xa031a7f1d3adf6260,24,48),(0x34a1a13b84e1c21014,24,50),(0x60e2bb8d2c64fe7c4e,25,43),(0x46846e1c7f2e560ace,25,48),(0xe4240cf578bb99662,25,50),(0x451f49211e485be30e,26,47),(0x799d99456c1f7fd7ae,26,50),(0x71419cdc8cd94bf22,27,50),(0x8662a580025063cc0,29,46),(0x4aaf1ea05d6ff20136,29,48),(0x4e22e9add4fbe5071c,29,50),(0x5b7daedcba205d3fba,29,53),(0x9f0d29282d902f86e8,32,36),(0x442922f1171edef060,32,43),(0x109ed1e616addab3dc,32,54),(0x373a7c3c6b89749978,33,35),(0x123baf29c8b4d9d46c,33,47),(0x2b351678f883ff544,35,42),(0x754bc61293e47fd412,35,52),(0x657a46eed36db71226,35,54),(0xa7d1d5e48a4be1064,36,39),(0x1765e79f9d0dc40db4c,36,43),(0x1c501312c8f7bcc6296,36,51),(0xb33d2fa05f4a5bc74a,36,53),(0x4fb86126c30437198,38,50),(0x10dd79968ad583a69,38,54),(0x3071c04e6c5c23b08,39,46),(0x71451c1b320ec50f2,39,52),(0x3d66d36278d8f9a12,42,53),(0x62b49b278c74e08564,43,43),(0x45a91a0c93e2737fd6,43,47),(0x772f0cf613459aae46,44,50),(0x83384c06e117b851c6,45,45),(0x9fc1164e37b2e0a3b2,45,48),(0x227f33ae0671133d5f,46,52),(0x2319d183448e440f43,47,47),(0x3727effafdc22cc130,47,49),(0x1b6d2896f173fae9ff,47,53),(0x204420145bf78c7bbb,48,48),(0x2071dea3762fa0ae1,48,51),(0x61309c438e607ac2a8,50,51),(0xa089f474ca56e8bf0c,51,52),(0x1497255ad3572cdccd,51,54),(0x5f7da20b6e57026494,52,53),(0x25dc48317a9b8b4881,53,54)]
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
theorem conclusion : AffineWireTree.Solves t6588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6588

namespace W113Vega13.C00.N6591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x46560,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x91094ce,0x112101010001,[.raw 2 0x35dddfd 8 0x138020a04013602]⟩,⟨2,0x315d261,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x10815411,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2cc9fa8,0x110101010201,[.raw 2 0x35dddfd 10 0x1370135012d06013602]⟩,⟨2,0x6647db4,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201360135012c022408]⟩,⟨2,0x2365af8,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020135020104]⟩,⟨2,0x4b5f507,0x1002010101110,[.raw 2 0x1ff7757 8 0x136020138020a04]⟩,⟨2,0x8f0a8f,0x102101011001,[.raw 2 0x37ddd7d 8 0x138020304013302]⟩,⟨2,0x2091910,0x101201010001,[.raw 2 0x377ddfd 10 0x1380201360224020a06]⟩,⟨2,0x155077,0x1012010100110,[.raw 2 0x1df77d7 8 0x133020138020304]⟩,⟨2,0x4959a3d,0x1010210101110,[.raw 2 0x1df7757 10 0x1360224020a06013802]⟩,⟨2,0x18de61a,0x110101011200,[.raw 2 0x35ddd7f 10 0x1350201370136012d06]⟩,⟨2,0x1df85f2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x420c1a6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6591.length) := [(0x44bd5,0,0),(0x88ebf,0,1),(0x890ea,0,2),(0x89096,0,3),(0x8932d,0,4),(0x88e5f,0,5),(0x88eac,0,6),(0x89072,0,7),(0x88de4,0,8),(0x88e57,0,9),(0x89226,0,10),(0x895d7,0,11),(0x89101,0,12),(0x44a2f,1,1),(0x88eb1,1,2),(0x890b7,1,3),(0x8943e,1,4),(0x890fc,1,5),(0x89111,1,6),(0x88e89,1,7),(0x8917d,1,8),(0x89118,1,9),(0x88e15,1,10),(0x89022,1,11),(0x8946a,1,12),(0x44b85,2,2),(0x8963a,2,3),(0x88c43,2,4),(0x89337,2,5),(0x88eb8,2,6),(0x8941a,2,7),(0x88e1b,2,8),(0x88db4,2,9),(0x890ae,2,10),(0x8910b,2,11),(0x8910d,2,12),(0x44e30,3,3),(0x88e25,3,4),(0x8951b,3,5),(0x88d32,3,6),(0x89466,3,7),(0x88c33,3,8),(0x88c42,3,9),(0x88dc8,3,10),(0x88f13,3,11),(0x1e4fdf199,3,12),(0x6bf99,3,40),(0xde4fed9a,3,45),(0x13996576,3,53),(0x4493b,4,4),(0x88c7c,4,5),(0x892fd,4,6),(0x89147,4,7),(0x89281,4,8),(0x892e0,4,9),(0x8905d,4,10),(0x8917a,4,11),(0x88f3c,4,12),(0x44ad3,5,5),(0x8902b,5,6),(0x89515,5,7),(0x890b6,5,8),(0x890b3,5,9),(0x88f23,5,10),(0x88b70,5,11),(0x88f30,5,12),(0x44a08,6,6),(0x88d80,6,7),(0x893b3,6,8),(0x89384,6,9),(0x891f0,6,10),(0x89185,6,11),(0x89047,6,12),(0x44860,7,7),(0x88e8f,7,8),(0x88e6c,7,9),(0x89062,7,10),(0x8908f,7,11),(0x893cb,7,12),(0x44a2b,8,8),(0x89482,8,9),(0x8920a,8,10),(0x88fec,8,11),(0x89113,8,12),(0x44a2b,9,9),(0x89213,9,10),(0x88ff9,9,11),(0x890da,9,12),(0x44c4c,10,10),(0x892c5,10,11),(0x88e7f,10,12),(0xee74f39,10,48),(0xf85073d,10,56),(0x44b4d,11,11),(0x88f80,11,12),(0x449fd,12,12),(0xc8dd7a,12,21),(0x1cb5f942,12,22),(0x6dcc07c2,12,46),(0x27b872c,12,49),(0x4c93eba7,12,53),(0x22067c83,12,54),(0x13fd256,13,29),(0x2a9cbe8c,13,36),(0x1a357d9,13,56),(0x47680f4,15,36),(0x15f92458,16,36),(0x9f06d05,16,45),(0x9490daf,18,53),(0x72cabbf,20,36),(0x1ba2d6,22,39),(0x1c948d,22,40),(0x238db4a6,22,50),(0x2119281f,22,53),(0x39e023ac,24,35),(0x2b538c60,28,36),(0x11a5ae39,29,36),(0x85ac33,29,40),(0x113a12d8,29,45),(0x277c7a4,29,47),(0xb34c8db,29,48),(0x125d4e06,29,50),(0x17ff1f7c,29,53),(0x8bd1a7,30,36),(0x144dde84,32,36),(0x5ce4251,32,48),(0x2468938f,34,45),(0x70faa3d2,34,53),(0x3be85e2b,35,43),(0x12f68e22,35,45),(0x6c0f61a9,35,56),(0x1a386e3,36,39),(0x905c4920,36,43),(0xccc103f,36,44),(0x302ea9e4,36,51),(0xe4a48b6e,36,53),(0xb95583,37,48),(0xe66c50,40,45),(0x11ae033,40,46),(0x3e12ac2,40,53),(0xc8541d,40,56),(0x45e95585,43,48),(0x171f1e09,45,47),(0x1a3f7480,45,48),(0x186a766b,45,50),(0xe5b5f05,46,50),(0x112e74df,48,48),(0x8fe723b,48,51),(0x3f0e2b5,48,52),(0x1d393a29,48,53),(0x913b8733,50,53),(0x22b6d4f8,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x79eca,![4,-22,2,-9,24,31,-15,-40,-5,-5,20,15,-24]),(0x2f469c,![19,2,-19,-40,12,-35,15,-10,11,11,1,26,2]),(0xf32b29,![2,0,-4,3,1,-3,-1,2,1,1,2,1,0]),(0x7e1f5,![7,21,-22,10,40,14,4,-37,-8,-8,-16,-7,-14]),(0x1905e6,![25,0,-33,-33,5,29,-29,37,4,4,-37,-40,32]),(0xab227,![17,-1,-33,6,14,-13,8,5,-7,-7,40,7,14]),(0x1e018,![20,-11,23,2,-19,-9,-15,21,-24,-24,-8,40,17]),(0x6e4a8,![6,27,-7,-21,-37,-35,13,40,15,15,1,-11,-9]),(0x59ac6,![2,-40,6,10,-16,12,3,15,5,5,22,-6,-29]),(0xfd025,![19,-4,-16,-17,17,-12,3,-10,1,1,-18,27,-40]),(0x28498,![16,21,-38,14,40,-27,-9,-7,-3,-3,2,8,8]),(0x354f4,![39,-21,32,40,-4,1,-29,11,-40,-40,-10,33,5]),(0x104670,![14,-26,-4,-16,9,3,-1,-13,1,1,40,12,-21]),(0x6ab4c,![16,30,12,-28,-30,-40,-7,30,-3,-3,30,5,14])]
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
theorem conclusion : AffineWireTree.Solves t6591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6591

namespace W113Vega13.C00.N6593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1fd416617ccdf47390,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf1740ace8d585a4b8,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,0xfeef6f18d5f56c354,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013902]⟩,⟨2,0xa02470e37cc03f994,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x117d91011095ee5d20,0x110101011002,[.raw 2 0x35ddd7f 10 0x1390201370136012d06]⟩,⟨2,0x18637977af0b5f47e0,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013602]⟩,⟨2,0x20e27874e6cebdb7cc,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201360135012d022408]⟩,⟨2,0x1730d19c4691a67c4,0x1002010101110,[.raw 2 0x1ff7757 10 0x1360201390134012d06]⟩,⟨2,0x6e359577cbc595310,0x101101010021,[.raw 2 0x375ddfd 23 0x5370a320530052f052b0a24061d021a02181413013802]⟩,⟨2,0x20a2ad4283bf23ef78,0x1010010201110,[.raw 2 0x1df7f57 32 0x138026e376e325a3001a52d01822b032a16201e1d1e1c081908170811028419]⟩,⟨2,0x22ced3101c682ad3c,0x1010010101120,[.raw 2 0x1df775f 23 0x1380205370a320530052f052b0a24061d021a02181413]⟩,⟨2,0x225155e044af1d4218,0x112101010001,[.raw 2 0x35dddfd 10 0x1390134012d06013602]⟩,⟨2,0x7d22051a0f880c10c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x20a4eac48501a4d44,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1360135012d022408012c02]⟩,⟨2,0x8c05a56fb7cbb48ac,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201390133012e06]⟩,⟨2,0x11ac4b6b3d9350ed1c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x279ef5bb7376ea4b68,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d022838323528320a2e01271e240e1f041e0a1d0a1804105517]⟩,⟨2,0x5f9c4ecfd83965e60,0x1001010120001,[.raw 2 0x1f777fd 32 0x12d0250380a36553505340a320530052f3c2e412b0227142418211e1d01911b]⟩,⟨2,0x18630a62409667070,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390136012d06013702]⟩,⟨2,0x1e8028a5119c0c28,0x110101001112,[.raw 2 0x35ddf57 10 0x1390137013606012d02]⟩,⟨2,0xc0261bf2c865eb0,0x110101011200,[.raw 2 0x35ddd7f 10 0x1350201370136012d06]⟩,⟨2,0x2e08c6fc276d256d0,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370201390136012d06]⟩,⟨2,0x185132168ef60eabc,0x110010201110,[.raw 2 0x35f7f57 14 0x138012c012b0601370130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6593.length) := [(0x57787d1d590288cac8,12,16),(0x1d9aa47b8e86ded630,12,22),(0x661622cddf261be910,12,26),(0x1bdc02887313230718,12,33),(0x276fd6938b02fd5cf8,13,36),(0x5c13d6c5aef255048,13,57),(0x9281e24bfb322cc0,14,22),(0x4f1f92fab315fc6ce0,14,50),(0x67c0aca841a83c1448,14,55),(0x7c7cae72243fc0cf10,14,57),(0x52fb602633f21dd008,15,36),(0x1a079b49b4ce070984,16,47),(0x5adec3ed6f95027ebc,16,53),(0x6c6a3e79942e20c1cc,17,45),(0x10dec020cf6d775aa8,18,45),(0xdf4e251ca4c711e14,18,47),(0xa4e8593066e3b36030,18,53),(0x22652867a874ee931c,18,56),(0x9a9563a6d2c9c47a8,19,36),(0x4ce3770780430ee80,20,24),(0x3d5f133476c4b32db4,20,46),(0x4d504a894add14a174,20,56),(0x19e906f3a8a58e6674,21,50),(0x11a240e40592440ec4,21,52),(0x34f0af833b70efffc0,22,50),(0xa0b2e0bf1e6b399bbc,22,53),(0x6dabf9cf61fad4fe38,22,56),(0x3990997491fdae0a58,23,45),(0xfe2a3b72adc008bc8,24,29),(0x320bab299ac722b658,24,34),(0x1469e9dae7a072a1c,24,39),(0x34c08aa2c6c2968c40,24,50),(0xa28703aa15ef23000,24,54),(0x1cfc998e7960f49fc8,24,56),(0x2c5a838d228936f518,25,45),(0xdd13405ec31009138,26,36),(0x41a530ef7e8bf85bb8,26,45),(0x3794ba4260f4ca3c08,26,47),(0x232bb25e6828bed4b8,28,45),(0x111dcdf134175f4630,28,53),(0xe47aa91784c0aa5b58,29,36),(0x153cd41c7c9b5b12b0,29,46),(0x30db0e680069f260fc,29,48),(0x4f0ec93112e215c028,29,50),(0x1d42790f547016cd60,29,53),(0x1f3598bc71e22fc00,32,32),(0x354b228c9ec0cab50,32,43),(0x2fc1014679c8916cf0,32,48),(0x66b4027a965d5e5d04,32,55),(0x9e838cbf794362a2c0,33,36),(0x4f724c6e1f09d4afc2,33,50),(0xf6ae84a6fd454ae0c,34,53),(0xd4dff5b31e9c5b628,36,38),(0x72a59308da725a110,36,41),(0x946a6f1f5281f6d59,38,50),(0x768042a22d03de9e4,38,55),(0x3d662f842ef7ef68c,39,48),(0x3d4d9f2971eb72460,39,52),(0x3b687828f9b2a2192,39,55),(0xade6e9ce2ebd5b9bc,40,57),(0x29bac70924267bfb2,42,53),(0x126693e337538988a,42,56),(0xa21ce56ddc9c418e86,43,43),(0x9425cdb3d5e21fb01e,43,48),(0xd73985452627b3c2ba,47,47),(0xc1aaffd8f7632022c2,48,48),(0x2f7730e09232bc1f20,48,51),(0x2fd61ae36681e2fdb,50,53),(0xb625d8cc08bd84ceb0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6593

namespace W113Vega13.C00.N6595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x25b1b,0x1001010101120,[.raw 2 0x1f7775f 10 0x13602013a0224020a06]⟩,⟨2,0x1cda0,0x1001010100120,[.raw 2 0x1f777df 12 0x13902013a0224020a020308]⟩,⟨2,0x1c4dd,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,87978,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,709,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360135012d06013702]⟩,⟨2,43553,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,18527,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d179,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,50170,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,8971,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224020a06013602]⟩,⟨2,45168,0x110101011021,[.raw 2 0x35ddd7d 12 0x13a0224020a020308013902]⟩,⟨2,0x1ad8e,0x101001010021,[.raw 2 0x377ddfd 23 0x13a021938322404210219021702150e140410020f4113]⟩,⟨2,57690,0x101101210001,[.raw 2 0x375ddfd 27 0xa3a143714321430232d1e2b012a0620061d061c04173c17013802]⟩,⟨2,7385,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201360135012d022408]⟩,⟨2,32316,0x110101000112,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,29902,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6595.length) := [(14593,0,0),(30320,0,1),(28668,0,2),(30197,0,3),(29945,0,4),(29067,0,5),(29559,0,6),(29716,0,7),(29778,0,8),(30113,0,9),(29837,0,10),(29206,0,11),(29723,0,12),(0x18ac6a,0,56),(14608,1,1),(30470,1,2),(28969,1,3),(29971,1,4),(29413,1,5),(28961,1,6),(29828,1,7),(29462,1,8),(28575,1,9),(29741,1,10),(30416,1,11),(30225,1,12),(14111,2,2),(30219,2,3),(29477,2,4),(29770,2,5),(30337,2,6),(29004,2,7),(29371,2,8),(31593,2,9),(29959,2,10),(28570,2,11),(29549,2,12),(14446,3,3),(29984,3,4),(28453,3,5),(28908,3,6),(31493,3,7),(30431,3,8),(28191,3,9),(29504,3,10),(30079,3,11),(0x341974,3,12),(0x3b1721,3,36),(0x191f4e,3,45),(0x35a4f4,3,53),(15099,4,4),(29021,4,5),(28952,4,6),(29601,4,7),(29607,4,8),(28903,4,9),(29746,4,10),(30063,4,11),(30308,4,12),(14834,5,5),(30326,5,6),(30204,5,7),(30171,5,8),(30339,5,9),(29984,5,10),(28719,5,11),(28389,5,12),(14844,6,6),(30095,6,7),(30183,6,8),(29262,6,9),(29616,6,10),(29345,6,11),(29322,6,12),(14339,7,7),(28717,7,8),(30095,7,9),(28553,7,10),(30128,7,11),(29667,7,12),(14516,8,8),(30078,8,9),(29159,8,10),(30020,8,11),(29652,8,12),(14066,9,9),(29626,9,10),(30085,9,11),(29654,9,12),(15026,10,10),(30041,10,11),(30598,10,12),(14468,11,11),(29569,11,12),(14884,12,12),(50422,12,29),(58988,12,45),(0x4cc77,12,47),(0x1e528e,12,48),(0x3aaab8,12,53),(0x1d303c,12,56),(0x1ecd93,12,58),(0xa8e38,14,36),(0x4a7db,14,50),(0x9fdcc,18,36),(46362,18,43),(31232,22,36),(4283,22,39),(8032,22,40),(43045,22,45),(20854,22,48),(36585,22,56),(0x1c4d81,24,35),(0x194241,24,36),(18788,24,40),(0x389fc,24,50),(0x7114c,24,56),(0xc1cc9,29,36),(0xc06fa,29,45),(0x2ef98,29,46),(0x8dd02,29,50),(0x110a1e,29,53),(0x5039b,29,55),(81023,32,55),(8060,33,40),(0x47926,33,50),(0x159eb8,34,48),(0xac1fc,35,43),(0xb8d40,36,43),(0xe4ddc,36,50),(0x3c6cb,36,52),(0x25f08e,36,53),(0x158723,36,55),(51297,40,45),(7313,40,46),(911,40,47),(7807,40,48),(21529,40,53),(15134,40,56),(10540,40,58),(0x49735,43,43),(0x4e5a4,43,48),(0x235bb,43,56),(32151,45,46),(0x117ab5,45,47),(0xbc42b,45,48),(0x87600,45,50),(0x8e7f2,45,55),(0x41c23,45,56),(0x46e43,46,50),(0x67b82,48,48),(0x3962c,48,52),(48002,48,55),(0x114070,50,53),(0x1fefd,50,56),(43506,50,58),(0x4f093,53,53),(0x5f523,53,55),(0xb6814,55,56),(0x88c06,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(690,![15,22,-14,18,34,-40,-29,2,-8,-21,7,19,25]),(618,![19,-14,20,27,-6,36,3,-40,-28,-16,-25,35,26]),(511,![3,-12,-13,40,-3,-3,0,34,6,-12,-40,6,-33]),(1276,![16,-24,37,-34,-3,-2,-16,25,14,-40,2,14,-3]),(339,![26,-20,-4,-25,29,-29,35,-15,-26,20,-1,32,-40])]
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
theorem conclusion : AffineWireTree.Solves t6595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6595

namespace W113Vega13.C00.N6597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x28e78127cd28c74,0x1001010100120,[.raw 2 0x1f777df 10 0x13902013b0224020a06]⟩,⟨2,0x1259dade47216b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13258da5f6f6bb8,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,0x6e2f8422894638,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013702]⟩,⟨2,0x25a16345fd7daa,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013902]⟩,⟨2,0x1bc9dd6d45e89ee,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1f09c7011faf02,0x1001010120001,[.raw 2 0x1f777fd 25 0x12d02053b05391e382335192e192b01270a240a210c1d3c15]⟩,⟨2,0x1a00db7329bee2,0x1001010120100,[.raw 2 0x1f777df 14 0x1390135012d06013b0224020a06]⟩,⟨2,0x2e50e81104f362,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02012f02]⟩,⟨2,0x111c60adcbd4086,0x101021010011,[.raw 2 0x377ddf5 10 0x12e012c012b06013a02]⟩,⟨2,0x5ece75957368ee,0x101201010011,[.raw 2 0x377ddf5 31 0x193b05391937193205300a2f052d0a2b2824141d02190e180413501b013a02]⟩,⟨2,0xa79f67ff17f8e,0x101101210001,[.raw 2 0x375ddfd 32 0x6e376e325a3001a52d01822b032a16201e1d1e1c081908170811028419013802]⟩,⟨2,0x32bc028ab3fb7c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a012e012b06]⟩,⟨2,0x76edd8eab1b7e6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a012e012b06012c02]⟩,⟨2,0x19e75f01867644,0x1010210101100,[.raw 2 0x1df775f 31 0x13a02193b05391937193205300a2f052d0a2b2824141d02190e180413501b]⟩,⟨2,0x2839d29793fdd2,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13a02012e012c012b06]⟩,⟨2,0x509cc5cc886514,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x9423a376b3cf3c,0x1010010201110,[.raw 2 0x1df7f57 32 0x138026e376e325a3001a52d01822b032a16201e1d1e1c081908170811028419]⟩,⟨2,0x5059dfdcbf536a,0x110101000211,[.raw 2 0x35ddff5 10 0x1370201360135012d06]⟩,⟨2,0xb48b11546f6904,0x110101000112,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,0x58514490369f0a,0x110101201110,[.raw 2 0x35ddf57 29 0x143b283837370a321e300a2b012728220a20081e021d021c5019012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6597.length) := [(0x135fb95696fd1b6e,3,47),(0xf13df2fdbb4cb86,3,56),(0x4b026e4bc3af1c,13,59),(0x948006c0152c434,14,36),(0x2191a646bfd4576,14,47),(0x311e2c0e9d96970,16,53),(0x1e0875d0cc41e22,16,58),(0x2ef65341915dc8c,18,36),(0x145784191a8dcca,18,43),(0x3a0d3c18e78ad8a,18,45),(0x2659684efc60fda,18,57),(0x119f2bfd7a754dc,19,58),(0xba201b3899dcb4,22,29),(0xb12879e53da318,22,36),(0x3bef7d5a4631e22,22,56),(0x3075f484dc4ce04,24,34),(0x95bc4889e982b14,24,35),(0xb2074618cc792b8,24,36),(0x27dcde322b2a0e,24,40),(0x2792ee056138720,24,50),(0x40b5f8b98144bcc,24,56),(0x4cc0f4b71539de,25,45),(0xbea423a723efaa,25,50),(0x4e21c32f7ebaa14,29,46),(0x16f2267f8cfd8dc,29,50),(0x56de419dd97b46a,29,53),(0x1178eadf2282c,31,47),(0x2e7d21d628b8ddc,31,53),(0xe96df215e6c9e0,32,50),(0x412b35de685a08,32,52),(0x218741ec5e56902,32,55),(0x2541ea2da92bad4,33,50),(0x3c084e9f1fcce56,33,58),(0xedbd5fd09cbeee2,34,48),(0x8df2c527d76618,35,43),(0xb48dea1a6c889a6,35,45),(0x761fff53b30d448,35,48),(0xa4c8cd4071ce2d8,35,52),(0xe8816d701ba539e,35,57),(0x5d228ff8314149a,36,43),(0x5e24449a39a7554,36,55),(0xcbbd695923d3af8,36,59),(0x6142f9a4c95cd,39,45),(0x2c21f9cd476f98,40,45),(0x634b84141f19cb,40,53),(0xddd96c097523e9,40,59),(0x5bed834fbdd88c,42,45),(0xac990bad5d68af4,43,43),(0xabb2fdf1d1a675f,43,47),(0x47b5762b1d594a0,43,55),(0x42252c5f034d7ce,43,56),(0x36e63b893d0b80,43,57),(0x37a9e19bf14b2d,45,48),(0x8c216c44cf11782,47,47),(0x9bfb3e170a163a9,47,53),(0xe4c1e2ca81385a6,47,56),(0xcb6e40522093eb2,47,59),(0xb99b0ed58002ef9,48,48),(0x4cb74a08117460,48,52),(0x43cde8b55dbda1c,48,55),(0x51eeee24eecda04,48,58),(0x54c4fd8e932c98c,49,50),(0x18964bb6bdb6b1b,50,53),(0x7a689759948c010,50,55),(0x9c91845f9691908,50,57),(0x3a275ab7596fbd1,52,55),(0x719995ff95ff09c,52,57),(0x4312130e62333,53,53),(0x59986bbc265b42e,55,55),(0x1f1143610dbe91a,56,58),(0x20a8f89898430d8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6597

namespace W113Vega13.C00.N6600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x85c5576af4728324c4,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013902]⟩,⟨2,0x1356feb5eb9b845dfba,0x2110101010001,[.raw 2 0x35dddfd 6 0x13d02013602]⟩,⟨2,0x20fc87b9f7b1cd6eda,0x2110101011001,[.raw 2 0x35ddd7d 8 0x13d020304013902]⟩,⟨2,0x101ade50bcc9c6c3ea,0x110101210001,[.raw 2 0x35dddfd 25 0x53d053c053705320a2d14240a230420021d041c1415013602]⟩,⟨2,0x1487dce12b0463b4d0e,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13902053d05380532052d14240a2302210220061c0a031415]⟩,⟨2,0x6fea02b132d6dd2522,0x1001010100210,[.raw 2 0x1f777f7 8 0x139020135020004]⟩,⟨2,0x13d42deccf85185ebdc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013d0136012c06]⟩,⟨2,0xd48273061a79271728,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053d0a3c05380a320530021d021c0217021602150f15]⟩,⟨2,0x7fd1794a637971ca2c,0x110101000211,[.raw 2 0x35ddff5 10 0x1370201360135012d06]⟩,⟨2,0x4bc17645d744b41506,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1052ba2d4d07146bc44,0x110101000112,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,0x1a61bd221c5f81fcf2,0x110121000110,[.raw 2 0x35ddfd7 31 0xf3c053b0f350a341432052e1424021f021e021d0218020f1e19012d020304]⟩,⟨2,0x1448c0501d1b8aee82,0x110101011200,[.raw 2 0x35ddd7f 10 0x1350201370136012d06]⟩,⟨2,0x3777510a6151b50056,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013702]⟩,⟨2,0x2f398d858e4874d606,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360135012d06013702]⟩,⟨2,0x1fb9619c4bd05a3284,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d022838323528320a2e01271e240e1f041e0a1d0a1804105517]⟩,⟨2,0x1b06af539420d5481a4,0x1001010120001,[.raw 2 0x1f777fd 32 0x12d02053c46380f3655350a320530052f372e3c2b0227142418211e1d018c1b]⟩,⟨2,0x7338fe46521e98e28c,0x101201010011,[.raw 2 0x377ddf5 23 0x5370a320530052f052b0a24061d021a02181413013a02]⟩,⟨2,0x88ba62dd1b6c5139a8,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013a02]⟩,⟨2,0x7528873dc1f2b7e66,0x101101010021,[.raw 2 0x375ddfd 23 0x5370a320530052f052b0a24061d021a02181413013802]⟩,⟨2,0x5fdbdab7d9863806b2,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a012e012b06]⟩,⟨2,0xf1b4c2ce8662fa704c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2e6166f40ec9f7136a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a012e012b06012c02]⟩,⟨2,0x173b57d20fcd72a4f46,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13c020a37053619320530192b0221121c041a08170213041202114619]⟩,⟨2,0xa98149d3762afb972,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1380137012d060130012c012b06]⟩,⟨2,0x4070b024df40563b58,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩,⟨2,0x86fb3f4ec495b726a6,0x1010210100100,[.raw 2 0x1df77df 25 0x13b020a320530052f052b0a240221041d0218021614030f15]⟩,⟨2,0x941e3f39cb37878fa,0x1210101010001,[.raw 2 0x1ddddfd 10 0x13d020136012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6600.length) := [(0xad2be5c17096da91c,3,40),(0x1516dbf577ad8f0cd68,13,22),(0xc6ea243e7b0bc80326,13,61),(0x3d58c4c03940cb03e0,14,33),(0x888f1cec0ba6a0326e,14,56),(0x1612916d59808d193aa,14,61),(0x12f6dc5b5e08dd9ad6e,15,43),(0x21367a277fbaf327d0e,16,47),(0x271fb012ab82f258802,16,53),(0x2b9b4d29a333d689f4a,17,43),(0x4b6d0f6d2ff154875c,18,32),(0x2179ff0d6606e4bd60c,18,43),(0x306c463f02c1e1adb2a,18,45),(0xd11d5307586723ce46,18,53),(0x4ce897be42ebdac730,19,53),(0x24b723c2130a2abe024,20,57),(0x143e5b6dc3271c4aa68,21,29),(0x215ceff60e5ca652826,21,50),(0x1bfae7993c5deb91e2,21,59),(0xdbadd387b95c32f262,21,61),(0x6888b6ae2215bfb6d0,22,24),(0xe7dddd5d62923bcdd0,22,31),(0xebf861976e2c631442,22,53),(0x4f1a78b8b10580a4c96,22,56),(0x2f446a8b3432472e10,23,50),(0xc1436572a51155eea0,24,34),(0x1fbdd2c1b7256c89642,24,47),(0x270ddf6c78d6b157252,24,56),(0x49400fe7188483efc36,24,60),(0x885459e973d3d818de,25,59),(0x17c911d8c37f4203656,26,43),(0x2a471d34b23d288257a,26,50),(0x4e9ee432804d793787a,27,50),(0x1d16671cda0d88915f6,28,48),(0x267bdee9e90f4d9a410,28,50),(0x5671aab804807ac1bc2,28,53),(0xbd8da24e53f1f7b594,29,52),(0x3c9f7d09e3989889a36,29,53),(0x2fdeb2c6968b77a4742,29,59),(0x21edae542d057269350,30,61),(0x1b530a312f275dd6b48,31,43),(0x10a8af759f4181bfcee,31,53),(0x549a60ac96631ea7d8c,31,61),(0x15ebe199fbaa9ca6828,32,55),(0xb4d7c30e92e12b8f4a,32,59),(0x292c570171a9d19f52,32,61),(0x15f4b02f1c5f089faca,33,50),(0x52c661e8dfb1b0a33e,33,59),(0x4ef8385d96e4fb4bcf4,33,61),(0x14e388ec649a110e948,36,38),(0xf1475b997b0c9b349,38,50),(0x85a3f1d78d2ae411,39,47),(0x13b3dda1267965ebd7f,40,45),(0x33f0a342613f0326f4,40,48),(0x337f8f587cd77e94ce,40,50),(0x97cf85a24024cc6784,40,53),(0x1bdc53b70658b5cdcf,40,61),(0x21bcd9b5a86a425556,41,50),(0x86e4a94f040e0d2438,42,53),(0x6bc6bc9677166b1e18,42,59),(0x2501f19ca03451ab001,43,43),(0xdf13e6b95b8c83dc1ff,47,47),(0x83f2daf887ce6e3a5ac,48,48),(0x1c566fb2e9a78a96eb4,49,55)]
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
theorem conclusion : AffineWireTree.Solves t6600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6600

namespace W113Vega13.C00.N6601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x85c16297f9f09a30,0x1010101120,[.raw 2 0x3f7775f 10 0x13d02012f0224020a06]⟩,⟨2,0x3032ee50b32486cc,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,0x361f0cbec590cbc6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013a012f012c06]⟩,⟨2,0x1ef33963dfe2ef8c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a012f012b06012c02]⟩,⟨2,0x84edcec8b28982e8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x39a1b8e5e6e54b08,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013902]⟩,⟨2,0xbdeeafccb37840a,0x1001010100210,[.raw 2 0x1f777f7 8 0x139020135020004]⟩,⟨2,0x27470e1f2e0d8b4,0x1110101010021,[.raw 2 0x15dddfd 10 0x12f0224020a06013d02]⟩,⟨2,0x22f83030e2abc7ca,0x101101010021,[.raw 2 0x375ddfd 25 0x53d05370532052f052e052b0a24061d021802121415013802]⟩,⟨2,0x1dd6097006089dc8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a012e012b06012c02]⟩,⟨2,0x406f232dc9159ed0,0x1010010201110,[.raw 2 0x1df7f57 29 0x138020a3d1e371e321430372d1e2b012a0e200e1d021c041708125019]⟩,⟨2,0x261bb2ae18331fa4,0x1010010100120,[.raw 2 0x1df77df 23 0x13c02053d0532052f0a240221041d0218021214030f13]⟩,⟨2,0x2a63aa3893939608,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02012f02]⟩,⟨2,0x40ddac0476c92172,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013a02]⟩,⟨2,0x36804a9ddc88980c,0x1001010120001,[.raw 2 0x1f777fd 25 0x12d02053d1e382335052f192e192b01270a240a210c1d3c15]⟩,⟨2,0x249c0ce931dc04f4,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360135012d06013702]⟩,⟨2,0x7bb4d8fd978a5c8,0x110101000211,[.raw 2 0x35ddff5 10 0x1370201360135012d06]⟩,⟨2,0x544e60de9197bf3e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,0x1af546c4296a155a,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩,⟨2,0x9e2f273260b0b9e,0x110121001110,[.raw 2 0x35ddf57 27 0x2838323528320a2e01271e240e1f041e0a1d0a1804105517012d02]⟩,⟨2,0x1e1a64b8d8eb3cd6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x690cd1dd9ec13f8,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6601.length) := [(0x811171f57dbea7acc,0,36),(0x1288b533ac2007b8e,0,53),(0x110447b7d6dcca388,3,15),(0x2a7421ec3ab78b6c,3,18),(0x1e5eb6625374e562,3,40),(0x5e3b573985a81a9c,16,53),(0x1eea6dfa5812de1bc,17,43),(0x6b45f4b572155360,18,58),(0xb9b34e8a6b33ab60,22,53),(0xa050837eb444242c,22,56),(0xc1242219e120f4f6,22,60),(0xd03cfb5141bc8d38,23,43),(0x4b3eab0a3983e974,23,59),(0x85765f159237ab74,24,35),(0x2f2179862ffb468,24,40),(0xbb04ecb8bbed5442,24,50),(0x3324b13c26103262e,24,60),(0xd42904e9caa330a2,25,50),(0xd6bb7301f7bb6c06,27,50),(0x655813993a53d4d8,28,48),(0x143e8a6c5a905acce,28,61),(0x59f3253d1db7960,29,29),(0x196e48eaf4bfb716e,29,45),(0x3ce3bdcff612fc2e,29,46),(0x778cba11b01fa48e,29,48),(0xb53adc07f9106d78,29,50),(0x3a4b06732663315aa,29,53),(0x1789c81f0d5fa4732,29,55),(0xf045f8225e0c62b4,29,59),(0x64e0da597339d0ea,29,61),(0x2009d5df8ea448294,31,53),(0x3f753cd5d6c4327a,31,59),(0x6acbeed62f859dc0,32,59),(0x7bd341e7cb6e4724,33,45),(0x4ea79db1ddde97e8,33,50),(0xd12c72f1a556c13a,33,58),(0xa3e0260c649b87d0,35,61),(0x1a8d4e05d4212772c,36,43),(0x563ca7b5a9203a76e,36,53),(0x596527cd51445d2c,36,55),(0x6e059655c400d236,36,58),(0x64204951e0cd9290,40,45),(0x16d7b6432cce103a,40,46),(0x8345e250024f382,40,48),(0x411869d48c9bf14e,40,53),(0x1ace9abee0e3af3a,40,61),(0x73e1bdad1ef1831,42,50),(0x1b107ac22d0bd5df4,43,43),(0x2e0d597db5a8e360,43,46),(0xc25b71f5ff6e3ca2,43,49),(0xd373cc5974fc9978,43,54),(0xe01f19807f5831a8,43,58),(0xf102b2149094e16b,45,47),(0x1b229c2ab4e15fabf,45,55),(0x3fad47a79b0878cb,46,50),(0x42dc56922e5e10c04,47,47),(0x3fb0cea73c4b3287d,47,53),(0xbb3dd97376841dce,47,56),(0x3322cc88bec92750a,48,48),(0x12b04ce1df952da80,48,59),(0x17ea4de01f63a0d9,50,52),(0x34e0d9ee2243c9232,50,55),(0x439b14c03f9eae29,50,57),(0xc2eb7aff499e71aa,50,60),(0x1c6f05b6aa6fbaed5,52,59),(0x1f69e5389407767a9,52,60),(0x26480e6395f0dea38,53,55),(0x7df8cb2757e229d8,55,55),(0x311fd00f1564922b2,55,59),(0x19e63853f6d6e953,59,61)]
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
theorem conclusion : AffineWireTree.Solves t6601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6601

namespace W113Vega13.C00.N6602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x11affb1446e39b36d3c9ee,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13902013c02240223020a08]⟩,⟨2,0x1fae29b01662dfd06c2d44,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13902013c020a04]⟩,⟨2,0x12f4c0344af4f47a9ae230,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xba4a0d921f6f23282db26,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,0xad26dda68c7987d72e70a,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013902]⟩,⟨2,0x199973d961fa3aba7eb0e,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360135012d06013702]⟩,⟨2,0x1cd4ee1ba86c1a961e2048,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x21906491e9e3acada146a,0x112101011001,[.raw 2 0x35ddd7d 8 0x13c020a04013902]⟩,⟨2,0x7aecd4b7500770fc6d1d2,0x110101000211,[.raw 2 0x35ddff5 10 0x1370201360135012d06]⟩,⟨2,0x848e263f119a9d20da5ca,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02012f02]⟩,⟨2,0x16d2dd57053da65d22552,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a012e012b06012c02]⟩,⟨2,0x7ddd24d5f4cc1469573f0,0x1010210100100,[.raw 2 0x1df77df 8 0x13b02013c020104]⟩,⟨2,0x7fd63c1fbd761c247b9e6,0x1010010101120,[.raw 2 0x1df775f 23 0x138020a3c0a390532052e052b0a240221061d02131913]⟩,⟨2,0x3c3ab10ab76a3a3de8bbc,0x1010210101100,[.raw 2 0x1df775f 23 0x13a020a3c0a390532052e052b0a240221061d02131913]⟩,⟨2,0xf8ec2e027ad7af5bb43d6,0x101201010011,[.raw 2 0x377ddf5 23 0xa3c0a390532052e052b0a240221061d02131913013a02]⟩,⟨2,0x72783ccabb0da2d6e52ec,0x1001010120001,[.raw 2 0x1f777fd 32 0x12d0205394b380a3655350a320530052f372e3c2b0227142418211e1d018c1b]⟩,⟨2,0x8761a6d4c040bfc83eace,0x110101000112,[.raw 2 0x35ddfd7 10 0x13702013c0138012d06]⟩,⟨2,0x12e2874abeaa48edc272d2,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d022838323528320a2e01271e240e1f041e0a1d0a1804105517]⟩,⟨2,0xc2d5d21fff7a06eeae20,0x110121000110,[.raw 2 0x35ddfd7 33 0x193b19390a382d35233205310a2e1e24021f041e0a1d04103719013c0138012d06]⟩,⟨2,0x7ccef9fcce8ac2ef02e98,0x110101011200,[.raw 2 0x35ddd7f 10 0x1350201370136012d06]⟩,⟨2,0x1c652483dcdd20fc036ce,0x210110101100,[.raw 2 0x3dd775f 10 0x13a012c012b06012f02]⟩,⟨2,0x9368899a34b0be99d632,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x4b8e7e06f6fbe12164d98,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a012e012b06]⟩,⟨2,0x63836bb8adfa6e8a7298c,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6602.length) := [(0x15aa6d97437c2e71a7e73c,3,40),(0xcfe8067de418a050498c8,13,22),(0x134a465466cea751180c60,13,47),(0x41149dd59b6e28b19e6d88,14,36),(0x267f9ccfb299c891c7311c,14,47),(0x3aa9994217f32d96e9a1fe,14,56),(0x563d5ad1c3d68daf2e1d4,15,36),(0xda578d95d95a51d2419d0,15,56),(0x912c9081eee33bef4eaa2,16,43),(0x2e0dcdee80cc80217658e,16,47),(0x1df2612cab4b2786e8afa2,16,56),(0x27bebbea6ecee5312135fa,17,43),(0x62bdd4675e56784da1bae,17,47),(0x19f2c4fae647187def3d2,17,56),(0x3dc08060de6103b56879c8,18,43),(0x18887a6b466774f2bdd2b0,18,47),(0x3e5b0735e4165ad67f5af6,18,56),(0x3036367d04af0b80f31f3e,20,56),(0xa0d4ea6feb67ff3c1e250,21,29),(0x222b6ebb04211fa5b8b1de,21,50),(0x16d7f395278c4c99784842,22,50),(0xf8d0324ededffe17aaf5e,23,59),(0x33369357bda3bd714d9470,24,34),(0x4afda7c6a55038d4ec9fdc,24,35),(0x618232c1e6e3845ed3925a,24,56),(0xbae9d72f3035d2aee2828,24,59),(0x11c79ab5b96d9eb613f9a2,25,45),(0x3220385d04ab14a060a62,25,48),(0x2426703b8efce336bce5bc,25,59),(0x18bf89e2483964c417d600,26,43),(0x454e0bb43062245ba5f464,26,47),(0x1504d57a3e0aa441f0ce62,26,59),(0x24ed6bb4d52644adb1371a,27,50),(0x2f07f2cb17c0be91d978e,28,45),(0x233d27d2c673063ff1fad4,28,48),(0x45bf75402360178470a74,28,50),(0x27b977e6eedf74a55cce84,29,44),(0x333600f7332e5a7c4e4c8,29,46),(0x10d1c3cbbd6838fb5ad072,29,50),(0x82d22611e6f157749c956,29,56),(0x16374c77c2c241a64e2fb8,30,59),(0xdaabb10bed2f19624cb7c,31,33),(0xa3ded5616b488c9b9eda0,31,43),(0x174693fe05c168c8d4caf0,31,53),(0x47b93c40401a589108f04,31,55),(0x242724bce08cb97d7ac80,32,32),(0x2dbec6c4306da09431ecc4,32,59),(0x75298ec8185817d4506fe,36,38),(0xa073e12a6bbad689e1a2,36,42),(0x2278aa9a3a6fc13850c44,38,50),(0x266d49d5b9b55e8a58f92,39,47),(0x9133901ddcf8eff89a73,39,48),(0x11e23219e87544808a58b,39,57),(0xcc41b54bd1ef8e510eeee,40,45),(0x8936d36203646c1b7f16,40,48),(0xa77770e30717d659a00d4,40,53),(0x684b3fe06492fda08c23d,40,56),(0x5c7db1e232dbcf9cd8f50,41,45),(0x80ab2198c504d34bad453,41,53),(0xf50d90adce35255390b3b,41,60),(0x5dc2c8ecef1218e5a516,42,43),(0x4e22fd6bf91be98027682,42,50),(0x8bd232cb349fc43de0320,42,53),(0xb3655a60e5d5c3d5147c5,42,59),(0x244e0a93f3760123d99330,43,43),(0x403c5a4cb2d0a071671561,47,47),(0x9c767ccba6f63c194042f7,48,48),(0x7d6072d604546eee9dff94,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6602

namespace W113Vega13.C00.N6604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc90c503d1ff88a9e,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013602]⟩,⟨2,0x68ec302f89bda036,0x112101010001,[.raw 2 0x35dddfd 10 0x1380134012d06013602]⟩,⟨2,0x809c6c51947634a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfaf0f102b641024,0x1001010121000,[.raw 2 0x1f7777f 27 0x137020535053405330531052f0a2d052b14240621021d02151417]⟩,⟨2,0x3085ef11208990c6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xaa11e8d89ece386,0x1002010101110,[.raw 2 0x1ff7757 10 0x1360201380134012d06]⟩,⟨2,0x47367c79ebc7798a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5107b2e7dfbe4dc8,0x1011010200110,[.raw 2 0x1d77fd7 19 0x13302013801320130012b022402230200020f]⟩,⟨2,0x11a291a3a9daaa2e,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x8d2ad31bd2789f4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x30cc6dd3c3791aa8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013802]⟩,⟨2,0x227760f7374ceae8,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201360135012c022408]⟩,⟨2,0x397d06dcc8a7c1c6,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020135020104]⟩,⟨2,0x215741bb671a28f6,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201360135012d022408]⟩,⟨2,0x174dc450e09d024e,0x110121001110,[.raw 2 0x35ddf57 12 0x1360135012c022408012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6604.length) := [(0xf31e6bd263bfe6c8,0,32),(0xcdd977e00a35d2e8,12,22),(0xbfdbee682f645b14,13,50),(0x27b9ae4bfab8b656,13,56),(0x1f6ef1af1b67d104,14,14),(0x74fdc3b703a15848,14,22),(0x8fead7b7de3fb752,14,50),(0x12ba86b7931f806c0,14,56),(0x98a42bfbc89c98ca,16,47),(0x15713d4efb8ccdc40,17,36),(0xa5ab2ec42915ae2c,18,32),(0x569fedb0754c04b4,18,35),(0xdd56b5f03ddd20da,18,45),(0x9704aa8e730b22da,18,47),(0x1a73f31bf4a1665d4,18,53),(0x2d855f6872f0652e2,20,36),(0xbbf98ed43bd48bbe,20,47),(0x104682f3515a4c2f2,20,52),(0x1be78a46ae0bc05c0,20,55),(0x3e41a5f7221f6da2,21,36),(0x40bc83690e3da75a,21,43),(0x115057ee42158b66,22,43),(0x95f33aebbbe2afca,22,51),(0x10e5e912fcd24e54,22,53),(0x1242fcc77994e85e0,22,55),(0xdb924443f87b59a,23,36),(0xfc547aa00431c908,24,34),(0x21de1ca4bb984fb7c,24,35),(0x11697115ca5a25d84,24,36),(0x612c432e58bf230,24,39),(0x176668134307b7ed8,24,47),(0x130fefaa64c8e0bb6,24,50),(0x275ccd4ca99fa1234,24,55),(0x115057ee42158b66,25,43),(0xf2af12e46529f00a,25,45),(0x78601f90d8a23da,25,47),(0x149f21705c77f596,25,52),(0x32160389ef132ff12,26,36),(0x8a11989d4d7a80a4,26,47),(0x43546f150da67fce,27,50),(0x3e8a8358b8924b38,28,45),(0x2131486e6560d3a08,29,36),(0x1103f6488a923bbbc,29,48),(0x20b88279ff4442af4,29,50),(0xa73204c1075d2f4a,29,53),(0x9b8246c80b4aad8e,29,55),(0xb7229a244507799c,30,52),(0x4be3af466ec8e900,32,43),(0xa69aa71bbe42f014,32,45),(0xca0dec9670e1cd84,32,48),(0x1228c3176f7d37ef4,33,36),(0x9c0989404db480d3,36,38),(0x29be6ee0226ee343,36,41),(0xecce7d33fe2ea8e,38,50),(0xe2a5c4ad562dd06,38,56),(0x7dbbc6bc6d9f441,39,46),(0x3a39bb1c29c7f05,39,52),(0x3e48e12ad84ac9b,40,45),(0x171e24e27858c7,40,53),(0x11c1d0062a6035a5,40,56),(0x129002b4e849a17f,42,45),(0x2e527b37821c6be8,42,53),(0xcd20245a48cffee0,43,43),(0x26e6eff10603f0b0c,43,54),(0x21a6c75bfcf5a754d,45,50),(0x11aa9e0d578a98924,45,56),(0x8e5b4c890880d519,46,47),(0x369f93c61ee359d62,47,47),(0x408895136c98d054,47,54),(0x1325e2a26e118771b,47,55),(0x28cd66a83ebfa2e7e,49,56),(0x4cdb43cf6a034ce2,50,50),(0x1b2d290e284838cd0,50,53),(0x3e630f60cef994447,51,52),(0x22614b88bcd6762b,54,54),(0x3746572b0e978793d,54,55),(0x171f1f65b8156754c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6604

namespace W113Vega13.C00.N6607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a16e,0x1001010200110,[.raw 2 0x1f77fd7 25 0x138020a3a0537052d052c3224282304210220021f0c1c2d15]⟩,⟨2,87049,0x1001010100210,[.raw 2 0x1f777f7 8 0x138020135020004]⟩,⟨2,0x2926a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,12138,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,34385,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020538052d0a2404210220021d020e0a0f]⟩,⟨2,5387,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,33736,0x1001120111000,[.raw 2 0x1f5f57f 28 0x19137193201280196241c1d2618081714140a12081001d715013102]⟩,⟨2,13454,0x110101211001,[.raw 2 0x35ddd7d 25 0xa3a0537052d052c3224282304210220021f0c1c2d15013802]⟩,⟨2,0x1a810,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013802]⟩,⟨2,0x2335b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,11476,0x1102001010011,[.raw 2 0x17fddf5 6 0x12f02013902]⟩,⟨2,48452,0x110101020111,[.raw 2 0x35ddfd5 19 0x538052d0a2404210220021d020e0a0f013702]⟩,⟨2,61545,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201360135012d022408]⟩,⟨2,33110,0x12110101100,[.raw 2 0x3dd775f 6 0x13902012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6607.length) := [(17754,0,0),(35521,0,1),(35695,0,2),(35491,0,3),(35507,0,4),(35695,0,5),(35804,0,6),(35526,0,7),(35720,0,8),(35625,0,9),(0x26ac77,0,10),(35575,0,11),(35520,0,12),(0x3aa92,0,32),(0x364db7,0,36),(0x7196d,0,44),(0x4cac4,0,58),(17986,1,1),(35555,1,2),(35837,1,3),(35723,1,4),(35319,1,5),(35257,1,6),(35668,1,7),(35631,1,8),(35640,1,9),(35552,1,10),(35702,1,11),(35740,1,12),(17769,2,2),(35583,2,3),(35672,2,4),(35626,2,5),(35623,2,6),(35587,2,7),(35524,2,8),(35610,2,9),(35563,2,10),(35607,2,11),(35651,2,12),(17879,3,3),(35729,3,4),(35442,3,5),(35411,3,6),(35574,3,7),(35622,3,8),(35603,3,9),(35523,3,10),(35713,3,11),(0x523578,3,12),(0x2841f,3,14),(0x402fc3,3,36),(0x15d0a3,3,45),(44751,3,53),(97547,3,55),(17831,4,4),(35487,4,5),(35561,4,6),(35581,4,7),(35688,4,8),(35601,4,9),(35593,4,10),(35671,4,11),(35559,4,12),(17870,5,5),(35875,5,6),(35677,5,7),(35564,5,8),(35584,5,9),(35727,5,10),(35537,5,11),(35423,5,12),(17917,6,6),(35606,6,7),(35572,6,8),(35555,6,9),(35663,6,10),(35489,6,11),(35566,6,12),(17760,7,7),(35650,7,8),(35650,7,9),(35554,7,10),(35628,7,11),(35720,7,12),(17751,8,8),(35601,8,9),(35563,8,10),(35630,8,11),(35662,8,12),(17807,9,9),(35644,9,10),(35635,9,11),(35628,9,12),(17786,10,10),(35592,10,11),(35678,10,12),(37806,10,24),(0x193f8,10,50),(17798,11,11),(35674,11,12),(17752,12,12),(74617,12,43),(0x1a465,14,29),(12155,16,24),(15351,18,43),(0x718af,22,36),(0x6ec86,22,52),(0x2c230,22,53),(0xa269a,22,55),(0x217c41,24,35),(0x2dc701,24,36),(0x1f5b7,24,53),(0xf92fa,24,55),(28928,28,45),(0xc558f,29,36),(0x79efb,29,45),(0x89620,29,48),(0xc926a,29,50),(0xb393b,29,53),(0x1c578,29,57),(0x2f4db,32,43),(0x35eb8,32,50),(0x3d875,32,57),(0x234e5,33,36),(0x1eb8e,33,58),(0xec382,34,45),(0xd7f14,34,48),(0x6cd58,34,57),(0x13b43a,35,43),(0x4ea2f,35,45),(0x1a7c2,35,52),(0x55019f,35,58),(70677,36,48),(0xc4722,36,50),(0x1e15eb,36,52),(0x2e9ef6,36,53),(0x7860e,36,57),(0x18344f,36,58),(5052,42,43),(0x4e831,43,48),(0x2e9cf,43,58),(35103,44,57),(0xbf9a6,45,50),(0x17c5cb,45,58),(76235,46,58),(0xfc3d8,47,56),(0x14fd84,48,55),(0xd000a,48,58),(0x58a82,49,50),(0x1c4cd,49,52),(0x67d25,50,50),(0x15e7dd,50,53),(0x1598ea,50,55),(91645,50,57),(0x4ae2f,51,52),(0x9de0a,52,53),(0x146323,52,55),(0x3423b,52,56),(0x230206,53,58),(0xa329e,55,58),(0x4a7f0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62151,![1,-4,0,-2,-1,3,3,0,0,0,1,-1,-1]),(863,![13,-40,4,-24,-12,31,33,-3,-3,-4,7,-12,-13]),(1224,![22,-11,0,9,-1,-27,-6,40,-12,-9,15,0,-33]),(931,![40,-9,-21,1,21,14,-19,0,-25,-5,-13,-2,27])]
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
theorem conclusion : AffineWireTree.Solves t6607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6607

namespace W113Vega13.C00.N6609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2773cf69b815d7c54,0x1010100120,[.raw 2 0x3f777df 12 0x13a02012f0224020a020308]⟩,⟨2,0x421a517a7473cc150,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x14cc0239e4b272110,0x1010101120,[.raw 2 0x3f7775f 12 0x13a020304012f0224020a06]⟩,⟨2,0x96b035a3518b313a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b8adc78428be403e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x12d98db4da184465a,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020135020104]⟩,⟨2,0x4f03540af01c48e,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201360135012c022408]⟩,⟨2,0x1af8b74a42f8c966e,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020538052d0a2404210220021d020e0a0f]⟩,⟨2,0x5d818cd1009b9b04,0x11010101120,[.raw 2 0x3d7775f 12 0x13a020a020306012f022404]⟩,⟨2,0x1735176df925a78,0x1001020111001,[.raw 2 0x1f7f57d 14 0x12d02030401380135012c022408]⟩,⟨2,0x45e796f8b08cc82c,0x1110101010021,[.raw 2 0x15dddfd 12 0x12f0224020a06013a020304]⟩,⟨2,0x170909b43cc246278,0x1001010100210,[.raw 2 0x1f777f7 8 0x138020135020004]⟩,⟨2,0xa61b8d4a9e94785c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x71002a0af62b8c80,0x110101020111,[.raw 2 0x35ddfd5 19 0x538052d0a2404210220021d020e0a0f013702]⟩,⟨2,0xde38a9cd6cafa5e,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6609.length) := [(0x24222a8c6bb37a924,10,14),(0x21fbe653be5df44c0,12,14),(0x4f6b6e498052bd5c,12,22),(0x5d4716e613cb80644,12,47),(0xfb940a174334e7f08,12,59),(0x2f1503309a480f724,14,29),(0x2d45a4642d0a984ba,14,45),(0x142b9b590b0618b92,16,53),(0x471c10069296bbc36,16,55),(0x48cb65fa60cd1e8dc,16,59),(0x20ae3053e4fc854,18,32),(0x21eabb8ca5965ef70,18,36),(0x13d8175453caeb26,18,55),(0x2eebd86d6be6ba9ac,20,55),(0x4064494ec91ef7a,21,40),(0x4181c89849eaf7d2,21,52),(0x649cb28b1a4062ea,21,57),(0x95120996081614d88,22,36),(0x66daa978f671e6e80,22,55),(0xe0488ad83e97494,23,34),(0x1c18a59c0e60b0ce,23,43),(0x5cfbb2858cec9894a,23,55),(0x1d471ea7218138391c,24,36),(0xd316bdcf41700568,25,43),(0x19d099affb6238c98,26,55),(0x5cf37829bae41770,28,32),(0x14563f395a1316385c,28,36),(0x245fd0d5e900ad3cc,28,45),(0x24f6c23be068fae80,28,57),(0xe621f9cb8324eb30,28,58),(0x31358cf792e5125f8,29,29),(0x1cde4350be8f5201c,29,45),(0x137b3705a5bb06852,29,46),(0xf0cd7fba73c125c0,29,50),(0x165a800eb943eef6a,29,53),(0x3ee22ba39e11f768a,29,55),(0x235791684c369f424,31,36),(0x3e4b5458bf1060b4,32,32),(0x2894b801d05a934ee,32,50),(0x5528c8cae15c99da,32,57),(0xd094932618060f6bc,33,36),(0xa22178fc2d9ca3ae,33,55),(0x24a458ea4ebb591d0,34,48),(0x9dd40ee83c07eae96,34,50),(0xb9d31112b9c4aece8,34,53),(0x1306644b9844a1455a,34,59),(0xc3ad4fc3b7c2c8ce,35,40),(0x1abf8bf62673b2d086,35,57),(0x5f705e80292be5a49a,35,59),(0x8827550f0133df50,36,43),(0xa8528fd1a79b9da86,36,50),(0x1df07d652b00b1f50,36,53),(0x16ceed1fe8e380804a,36,57),(0x17a56c7a96629922,39,45),(0x48f601ed6cb74010,40,45),(0x4c0be9a5190c9347,40,50),(0x69a18c934a976e07,40,53),(0x168ad72987bfc0f01,40,55),(0x32236db0428470f5,40,57),(0x1614ba11528c62e28,40,58),(0x948704dc78cbe975,42,45),(0x3af961d54ead5e0d,42,52),(0x51f892bf767033d5,42,53),(0x2e002d559217458e,42,58),(0x39431bd115a56870d,43,48),(0x2fcc9a06696c377fe,44,57),(0x390e7a580e17debf4,45,50),(0x185f39844e46127d5b,47,55),(0x2fea6cc0c8aa4355c,47,59),(0x7ce6cec71798822cc,48,48),(0x60c5c078600e0132e,48,59),(0xc23f854569eec488b,49,50),(0xfb87be5bc1a0f749,50,57),(0x204ee12e80171f647,50,58),(0x9cbb70ed4cdbee14,52,52),(0x1c46656b221f3b64a,57,58),(0x19a32500fd1ffb8110,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6609

namespace W113Vega13.C00.N6610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x13a63e46e7695e2fee0,0x110101011021,[.raw 2 0x35ddd7d 23 0xa3b053705300a240a220621041d0a0c14031413013802]⟩,⟨2,0x324ababf1a194db1dc,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13802143b053705300a2d1e240a2206210820081c041604120a0c2819]⟩,⟨2,0x1f702a013e22173eb30,0x1001010100120,[.raw 2 0x1f777df 23 0x138020a3b053705300a240a220621041d0a0c14031413]⟩,⟨2,0xf1ab37816e01fcf538,0x110101211000,[.raw 2 0x35ddd7f 14 0x13b013501300222080138020004]⟩,⟨2,0x1217c39dad51376cfe4,0x1010101120,[.raw 2 0x3f7775f 12 0x13a020304012f0224020a06]⟩,⟨2,0xe01db309b94e5f626c,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b027d3b193719324b2f04280127141d0a161e14320e01960c029317]⟩,⟨2,0xa6a0a043298b24acdc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x95095fac391fd906a4,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13302013b0130012b020008]⟩,⟨2,0x16d118e2b8650825356,0x11010200110,[.raw 2 0x3d77fd7 16 0x13a020a04013b0130012b020c02000a]⟩,⟨2,0x120c56eb9e28947b92,0x1001020111001,[.raw 2 0x1f7f57d 29 0x12d0203043c3b193a1e3837351e34192e01276e240a1b02180a0f6e17]⟩,⟨2,0xbd8f8207b52cf8ddfa,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0204a63b3233048d30322d012a0e2932243222141d01b41601b415320c07b619]⟩,⟨2,0x136294409e6b07dab6a,0x1110101010021,[.raw 2 0x15dddfd 12 0x12f0224020a06013a020304]⟩,⟨2,0x218331664839e8d66dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x162a0fc10fc898bd618,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4bd67206e7d487e1a8,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020538052d0a2404210220021d020e0a0f]⟩,⟨2,0x36b2237f0e24ffe088,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d02233b4b3a4b37019b35502e062746240e214e1f021e101d201002b619]⟩,⟨2,0x226daf40a244f09594,0x11010200111,[.raw 2 0x3d77fd5 31 0x53b0a3a053505340a2d0a240220021d06160a000f15013b0130012b020c08]⟩,⟨2,0x15ff4cb215f0f64ea90,0x110101020111,[.raw 2 0x35ddfd5 19 0x538052d0a2404210220021d020e0a0f013702]⟩,⟨2,0xb120d83bd57adabda6,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0x10c4d8c2640839a9604,0x1010121100,[.raw 2 0x3f7775f 16 0x13a0135012d020308012f0224020a06]⟩,⟨2,0x29c292ed28afd45b1c,0x1101001010021,[.raw 2 0x177ddfd 25 0x12f02053b0a3a053705351e240220021d041602140a030f15]⟩,⟨2,0xb0807b7cd9945d7db4,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020206]⟩,⟨2,0x9cbfb7f97c07456452,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x145addc9c56a350480,0x12110101100,[.raw 2 0x3dd775f 6 0x13902012f02]⟩,⟨2,0x1080bbd094e3909a8b2,0x111201000111,[.raw 2 0x357dfd5 10 0x1340200040137022404]⟩,⟨2,0x1325e3e8954215ee3a,0x110121001110,[.raw 2 0x35ddf57 31 0x233b4b3a4b37019b35502e062746240e214e1f021e101d201002b619012d02]⟩,⟨2,0x2d1e126c1e339338a6,0x110010200110,[.raw 2 0x35f7fd7 12 0x13b0133012b060130020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6610.length) := [(0x4ce7b2276c18f6dc300,0,16),(0x16157602891c7a54bc4,14,29),(0x50628239eb3f192b658,14,36),(0xa6ad3be9621fe61870e,14,59),(0xae6755931923a3b17e,15,43),(0x213163789f778769a80,16,22),(0x11217288a5099d89f2a,16,43),(0x9935f91bb323ef04c36,16,53),(0x84bdf6559f330c5f27c,17,43),(0xe18e4b293a8532fd40,18,32),(0xca763d9137c3229a38,18,43),(0x5333b728ed6643e9c66,18,45),(0x16f1a35f8c8368328ba,18,55),(0x2f2782e31ad803bf894,18,59),(0x28cc778b84198dc2a10,21,52),(0x769c57f41b8bc10350,22,22),(0x36e0d852ccc6fa77f12,22,56),(0x21e81ae76ffd83b372a,22,59),(0x3e69e18124046c00a74,24,34),(0x48aac4f236f91e55822,24,55),(0x88f49a668c1c7c6d6e8,24,59),(0x4f4ab673f0e9ea87ee,25,45),(0x41a186e7160a89b234,26,43),(0x353596201c4b9095420,26,55),(0x3f82717c5de0f074f34,27,36),(0x160bc2707504bb15106,28,45),(0x23253b3b5c5e1ff4054,29,29),(0xf134605dd952ff5a80,29,31),(0x10792bd26d5adcce38,29,39),(0x13e64c2c3786779767e,29,46),(0x29010d56d008f036cfc,29,50),(0x346fbb416cbb7f5ac6,29,52),(0x61e3da285dff40764ae,29,53),(0x1c097968446b3c1782a,29,59),(0x52d0950bd2666e49c6c,31,43),(0x227688bf5a695410a38,31,53),(0xe2266b3118b582d2a,31,59),(0x26cfaac7619ba868584,32,45),(0x1fcd8059dc9e79857a8,32,50),(0x3537fa246805f2e8b98,32,57),(0x26bbd0d4fb0c6628e06,33,36),(0x972732e91ebb1083300,33,59),(0x18cd4a4f4d7408621df,36,38),(0x840dccc0f83354722a,36,40),(0xcde7041e04d54079431,36,53),(0x353d8f9f553e35cb9f,39,52),(0x650a49d40058560960,40,45),(0xd32a49d42df5daff7c,40,48),(0x5cb7470e48fbcb1c2e,40,50),(0x1bf24ec5095ae8641e,40,53),(0x3022a432480de056fb,41,52),(0x32fb4c1230ae89182,42,43),(0x1cd4d96fb829af9256,42,52),(0xf9c99ab49a26443bca,42,58),(0x28cfbf319bf19f65e2b,45,58),(0xb6b761c69aa30b70cee,47,47),(0x7143d845e49dd20512c,48,48),(0x54e71e3d90c69242e2e,48,52),(0x4613c3b498859b6c9a4,48,57),(0xa72065e112de9241482,50,55),(0x10b4d1a194b5e4d7581d,50,59),(0x49e818304d79b6562eb,53,59),(0x17746648984b6e74086,56,56),(0x1a223acb5704f41934a7,57,59),(0x557cedf0f08a84a0afe,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6610

namespace W113Vega13.C00.N6611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb0f87a66de53b4566,0x110101011021,[.raw 2 0x35ddd7d 21 0x53905370a240220021f041d02160a030a11013802]⟩,⟨2,0x4450455002842ebe8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x173ed333bfe6c597e,0x1001020111001,[.raw 2 0x1f7f57d 14 0x137020004013701340131022408]⟩,⟨2,0x27570edbbeac921ac,0x1001120111000,[.raw 2 0x1f5f57f 28 0x19137193201280196241c1d2618081714140a12081001d715013102]⟩,⟨2,0x203b48a8989546c1a0,0x110101010021,[.raw 2 0x35dddfd 19 0x5390537053114240220061d02160f0f013602]⟩,⟨2,0x22ebcef0a3fdd9120e,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1380205390537053114240220061c02160f0f]⟩,⟨2,0x2ecddffe16c74b0b0,0x110101020011,[.raw 2 0x35ddff5 38 0x5390537053114240220061d02160f0f053905380a370f350532052d052b0418041602151415]⟩,⟨2,0x137cd8c5fd596f0736,0x1001010121100,[.raw 2 0x1f7775f 38 0x53905380a370f350532052d052b041804160215141505390537053114240220061d02160f0f]⟩,⟨2,0x1d34f9d7937fd0cf74,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x85fc5eb1fc68afb7a,0x1001010101120,[.raw 2 0x1f7775f 19 0x1360205390537053114240220061d02160f0f]⟩,⟨2,0x1c517ff4e1b54d387e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9e0607af4d75bdf7e,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0x1442ed1f6709b2e58e,0x111021000011,[.raw 2 0x357dff5 19 0x12c0205390537053114240220061802160f0f]⟩,⟨2,0x80188c391323c13ce,0x111201000111,[.raw 2 0x357dfd5 10 0x1340200040137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6611.length) := [(0x96ea9459353ae03e48,0,32),(0xd271f3e5a5cbb9d04,0,40),(0xfac268dec8ab170998,3,57),(0x4250367c301c4e8568,10,18),(0x290a77c92b9801e25c,10,24),(0x388109a45682538898,12,16),(0x5fa43a176982c59cf2,12,22),(0x13936dc8dddc73fb44,12,32),(0x12fda45cb24c362f8dc,12,57),(0x1eece606d83ed47290,13,50),(0x3eca6f7044b3ab78a,14,22),(0x3c665471144eb706b8,14,44),(0x2e268f9c39cd5728d0,14,50),(0x27430ed2d174998b08,14,57),(0xa7a30c5cf5f23059c,15,36),(0x16c287663380604620,16,53),(0x1327ec66eea8abb88,18,32),(0xe77c7b5f79173f13d8,18,35),(0x98a732aae19b2be3c4,18,36),(0x9b938ab79c6caba8e,18,48),(0x5a1855630491642682,18,55),(0x287a5a8f2eaa2cd82c,18,57),(0x25af7fc549bcff2ff6,20,55),(0x378d0f2c6949b99da,21,45),(0x1296f2d7af25f3a9a6,22,22),(0xec86d1d09478aa60e,22,32),(0x30b90d308eca086a0,22,39),(0x38c9fabb2660f4de4,22,40),(0x34f0840037fbefce,22,43),(0x19856da4b01fe7218a,22,53),(0x46e422856948b65e7,22,55),(0x5663fe220794792027,22,57),(0x9622199249e6a4f1c,24,34),(0x68c35ee2ef140c3ffc,24,35),(0x612bad60870f58ac74,24,36),(0x14647ebf6ae2a6f64,24,40),(0x1104943a7548008664,24,44),(0x28679074a0bf82278e,24,55),(0x4d62a27c37d8f19b34,24,57),(0xac4a8897db409c0d0,27,36),(0xe6768df7f8fb4392c,28,36),(0x34bdc6c0eb70e773b0,28,45),(0x1343de9e4b54bcf19c,29,29),(0x7bc7a1da9ad3f89278,29,36),(0x431c22d5024e52c90,29,40),(0x211898a2ad3331c798,29,48),(0x32d47011df6a4314a8,29,50),(0x186845dfe9f43b3402,29,52),(0x103fc4aa2924e4da66,29,53),(0x731f665af5db0e8c7c,29,57),(0x1c7575562b7925b41a,31,43),(0xb6143b319c0302310,31,53),(0x262eae01a53ff06ea8,32,43),(0x435e4d1d4c7e2f42e4,32,52),(0xa198f95e4d2f0ae5ec,33,36),(0x1c06f911756d7ad842,36,38),(0xa9c6ba2549b0bb48c,36,40),(0x4235196105c77742,36,42),(0x1d91ce172dcc1cbe0,38,50),(0x7b503a624fa91f84,39,52),(0x1d2088406e9d0d8b,40,40),(0x64a531f5b9a0e58e,40,45),(0x52996e0efde2814ef,40,48),(0x12afd2fc338aec80c,40,52),(0x14ee842c6782e3ec2d,40,53),(0xfc89bad942d00a0e,42,45),(0x60970e41fc9f2f1e6,42,52),(0x1881d6a7fce10f149,43,53),(0x18d366f6b0fcf0a9e6,43,57),(0x1deb2b606bbbd93c6f,44,50),(0x4c7778c27557168fd4,45,45),(0x16719f0e0549cc0686,45,50),(0x39bcf4ae1085bc797c,47,57),(0xa20cd4030d9669de5b,48,52),(0x5df3ce4c1e3a0b7e5c,48,55),(0x8f13146d36c95577,50,51),(0xa96cdce540e7664fad,53,57)]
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
theorem conclusion : AffineWireTree.Solves t6611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6611

namespace W113Vega13.C00.N6616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb624bc2bda6711e0,0x1001010121100,[.raw 2 0x1f7775f 12 0x13902020401380224020a06]⟩,⟨2,0x491d61e5568ed01d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x159dc13b74b7a987a,0x1001020111000,[.raw 2 0x1f7f57f 24 0x1390219364131192e032a50241421141f101b0a0f01b413]⟩,⟨2,0x5650bc24a46ff79fe,0x1001010121000,[.raw 2 0x1f7777f 21 0x139020a3405330531052f0f2d1424082102201411]⟩,⟨2,0x491eb27ab96d0378,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d02013901340131022402030a]⟩,⟨2,0x3ec6362cf9597a960,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x484d5a91b3dac7bc0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x46d59b17fe2b5d908,0x101001010021,[.raw 2 0x377ddfd 10 0x1380201330224020306]⟩,⟨2,0x788a9eba9f82d440,0x102001010011,[.raw 2 0x37fddf5 14 0x138020139013701340224020a0a]⟩,⟨2,0x3571f5cebe3045b80,0x1011010100120,[.raw 2 0x1d777df 10 0x1330201380224020306]⟩,⟨2,0x10287062457c36408,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040138022404]⟩,⟨2,0xc69fbcc252f07b80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7c22ad7a33a43c60,0x100101011021,[.raw 2 0x37ddd7d 10 0x1380224020306013302]⟩,⟨2,0x2bbdffc139563ff0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201390224020206]⟩,⟨2,0x13ff1bbc2f6170a28,0x1012110101100,[.raw 2 0x1dd775f 14 0x139013701340224020a0a013802]⟩,⟨2,0x15a5810daff8a893a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x6d24f673d239556,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩,⟨2,0x2399b47d4f2abc48,0x110021001111,[.raw 2 0x35fdf55 10 0x1310203040136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6616.length) := [(0x4eb5f3cc73ceb81d0,3,22),(0x8ad8e48168a34aad0,3,31),(0x268f931ccf49e078,10,40),(0x466bb6da72be852e0,12,17),(0x49fa7d93cc538230,12,18),(0x12460a3fc55e31e0f0,12,26),(0x1b69af8de65e6abe70,12,33),(0x23a7c081d99a32448,12,39),(0x32cc8c232830ec5750,12,43),(0x54f0cbe4289fa79fa,13,57),(0x53058b4e8be471a28,14,50),(0x34d2005118351df60,14,57),(0xe18dd655792e92688,15,55),(0x545f1fb400985fd50,15,57),(0x23c9c21aef3b76670,16,55),(0x5d3a36e5e9ab963e0,17,36),(0x10dfb9d12881d499d0,18,36),(0x26d4b6355a585bc90,20,35),(0xf3f28bffeccec54d0,21,52),(0x718d2f5c13f598358,21,55),(0x1a8ed41a9c6e75bc30,22,36),(0x15f300a8444407d8,22,40),(0x85ff62be655782ede,22,48),(0x320bb04507637a970,22,53),(0x6fbab1606298c3a0,22,55),(0x1f97cda997ec99630,22,57),(0x89631e88045a664d0,24,50),(0x186a2d7a19c51bde48,24,53),(0x9fdf01dbf311ef4a0,25,55),(0x8c62e28207259919e,25,57),(0x5d4dcd80f75e84a68,26,53),(0xa5009e032c164cc0,26,57),(0x140ee1b1b55afeadb0,28,36),(0x96718f407147bd8e0,29,45),(0x17683923d876ce678,29,46),(0x85926f4030ee6fe78,29,56),(0xa3d4603ec89f9d50,31,31),(0x2bdedc4a92f2b6660,32,32),(0x119f759a5ab8e254e0,32,43),(0x12fd3678a4f4766698,32,45),(0x330d2a694886920e8,32,48),(0x1928ec0efe2b30aa28,32,52),(0x26eafc706aedf2770,32,55),(0x1679d9e9992800eee2,32,57),(0xdaaebe73c65d35b80,33,36),(0x8860e9eed43cf303e,33,57),(0x4cb8c8fbe96d57924,35,48),(0x2524d8be6e18e87c88,35,55),(0x405c82905f88149a0,36,39),(0x1215bdffc477fd130,36,55),(0xc12eb352402c83,38,57),(0x92626bcd1e7cc88,39,51),(0x15f5ab1a74cd9eb2f,39,57),(0x1527bfeb95b5f4794,40,46),(0x23018924132f4b98,40,51),(0xc83ccaf8e1ec2f7b,40,57),(0x38aa365d4eb9cdb8,42,52),(0x2b88182948af9a834,43,43),(0x15f326b166b098a862,43,48),(0x1122d8e5b3dc1b9fe0,43,53),(0x3d3abf1a34152a748,45,45),(0xcdb2bc38e5f98894b,45,48),(0x1c4dd1b2a404c80dd4,47,47),(0x83998a44185573e48,47,48),(0x138fea0f5ca1dbcae1,48,48),(0x9ae99a2dc14337e37,48,51),(0xa9a09a195276ea0d0,49,52),(0x98440ca16c1be59f4,50,51),(0xb1c1be35a8bb80554,51,53),(0xd0c203b97be84d3b4,52,53),(0x433b8bc1b0c7cdcf0,52,54),(0x1208107959bb89511c,53,53),(0x193abd48c5865938a0,53,56),(0x44a46fea77ff34160,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6616

namespace W113Vega13.C00.N6618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x31bca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1566,0x100101011021,[.raw 2 0x37ddd7d 10 0x1380224020306013302]⟩,⟨2,41987,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a02030401380224020a06]⟩,⟨2,0x1ff50,0x1011010100120,[.raw 2 0x1d777df 10 0x1330201380224020306]⟩,⟨2,25773,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,39083,0x101001020011,[.raw 2 0x377dff5 12 0x13802013a0224020a020308]⟩,⟨2,0x2f00b,0x101001010021,[.raw 2 0x377ddfd 10 0x1380201330224020306]⟩,⟨2,57914,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,88017,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,67431,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,84817,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,4824,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,43779,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,14414,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,3254,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6618.length) := [(4479,0,0),(6699,0,1),(6825,0,2),(7510,0,3),(7107,0,4),(6250,0,5),(6378,0,6),(8003,0,7),(8377,0,8),(6469,0,9),(7836,0,10),(6576,0,11),(5987,0,12),(3817,1,1),(7470,1,2),(7249,1,3),(7234,1,4),(7155,1,5),(7117,1,6),(6748,1,7),(6813,1,8),(6563,1,9),(6469,1,10),(8061,1,11),(7650,1,12),(3709,2,2),(6771,2,3),(7438,2,4),(6834,2,5),(7517,2,6),(6862,2,7),(6496,2,8),(6709,2,9),(5577,2,10),(8299,2,11),(8266,2,12),(3232,3,3),(7010,3,4),(7683,3,5),(6376,3,6),(7407,3,7),(7180,3,8),(7002,3,9),(0x2b565e,3,10),(6837,3,11),(0x6026ad,3,12),(0x1ef63,3,21),(0x5788a6,3,36),(0x4cc16,3,45),(0x172aa0,3,48),(0x2cf1cc,3,55),(0x43726,3,58),(3352,4,4),(7876,4,5),(6205,4,6),(7128,4,7),(7309,4,8),(7182,4,9),(8053,4,10),(6379,4,11),(7002,4,12),(4006,5,5),(7776,5,6),(5842,5,7),(6087,5,8),(8514,5,9),(8222,5,10),(6556,5,11),(7235,5,12),(3558,6,6),(7839,6,7),(7234,6,8),(7232,6,9),(7070,6,10),(6868,6,11),(6987,6,12),(3934,7,7),(7852,7,8),(7147,7,9),(7137,7,10),(7113,7,11),(6637,7,12),(3962,8,8),(6938,8,9),(7085,8,10),(6994,8,11),(6621,8,12),(3996,9,9),(8231,9,10),(6100,9,11),(6007,9,12),(4439,10,10),(5278,10,11),(5361,10,12),(0x178dad,10,36),(77748,10,55),(4356,11,11),(8889,11,12),(4573,12,12),(0x27b7d,12,33),(0x3134bb,12,36),(0x782f7,12,46),(66620,12,54),(0xe43a7,12,56),(95819,15,55),(0x575a3,16,36),(64646,20,53),(2900,22,40),(0x91087,22,50),(0x280d7,22,53),(0x1183a9,24,35),(31288,24,53),(0x27265,29,46),(4542,33,40),(77669,33,50),(0x1ff52,33,53),(0x40443,34,36),(0x7fd63,34,48),(0xe833f,35,43),(0x286ad,35,48),(11742,35,54),(7449,36,39),(40542,36,40),(0x3a56bd,36,52),(0x19424e,36,53),(0x33186e,36,55),(39025,36,57),(87,38,55),(5912,39,55),(41666,40,46),(3446,40,48),(21787,40,58),(0x10bc18,43,48),(0x101611,45,48),(0x2b60e,45,57),(66727,46,47),(0x33e44,46,50),(0x9d0f5,46,52),(50041,46,53),(0x4958d,46,55),(0x2aa68,46,57),(0x31476,47,53),(86177,47,56),(0x46152,48,48),(0xa8442,48,53),(0x38827,48,54),(0x44296,50,58),(0x187919,51,55),(76573,53,53),(0x16d642,53,58),(9976,54,55),(46429,54,57),(0xfd0cc,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(253,![33,-17,-31,4,22,10,-11,3,7,12,40,-36,-38]),(166,![14,3,-22,8,40,28,-36,-37,-16,-21,-24,24,9]),(703,![40,-9,-4,3,-1,-38,-11,23,34,-31,-22,14,-3]),(505,![23,19,-18,9,22,-40,33,-12,-27,23,6,5,23]),(43130,![3,-2,-2,0,4,2,-2,-2,-1,-1,1,0,1]),(558,![40,-2,10,0,-1,-34,-2,22,-13,-18,-26,29,-18]),(719,![16,23,-30,13,17,-36,39,-29,6,40,-19,-8,15]),(614,![4,17,14,-3,7,-13,-6,-7,-13,-21,-11,18,40]),(1139,![24,-13,-35,-3,40,14,-13,-10,-9,-12,-21,11,-11]),(1408,![22,40,-26,4,-7,-30,7,4,8,0,6,4,-14]),(26919,![2,-2,2,1,-1,-1,-2,3,2,-4,0,1,-2]),(243,![9,15,-10,-40,-20,22,-25,17,-4,3,-7,-17,9])]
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
theorem conclusion : AffineWireTree.Solves t6618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6618

namespace W113Vega13.C00.N6619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4528fd8fed8c7dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31b3991ab7be674,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1128cbd8f4c5210,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a0133012d020608]⟩,⟨2,0x668a03c5a82cc5c,0x101001010021,[.raw 2 0x377ddfd 10 0x1380201330224020306]⟩,⟨2,0x2855e8b9aa3ed4,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a0133012d020608012b02]⟩,⟨2,0x4f0f05bbd88396c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020204]⟩,⟨2,0x102c63344aa0dcc,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x368f2aad85b944,0x1001210111000,[.raw 2 0x1f7757f 10 0x136020c020306013902]⟩,⟨2,0x1dd8ab54d44c9b0,0x1011010200110,[.raw 2 0x1d77fd7 25 0x133020f3a05370532052f0a2d0a2b0a240620021902171415]⟩,⟨2,0xedd6c3886a37bc,0x100101010021,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,0x12bab1b5513c670,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x19289792f1a20d4,0x100101011021,[.raw 2 0x37ddd7d 10 0x13a012e012b06013302]⟩,⟨2,0x6ed06219f09834,0x100101211001,[.raw 2 0x37ddd7d 25 0xf3a05370532052f0a2d0a2b0a240620021902171415013302]⟩,⟨2,0x490c6ad8457418,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040138022404]⟩,⟨2,0x25507ecf854b4b8,0x110021000111,[.raw 2 0x35fdfd5 10 0x131020136020c020306]⟩,⟨2,0x16073a8db6b810c,0x110201000111,[.raw 2 0x35fdfd5 10 0x139020136020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6619.length) := [(0x1339f25661ea0708,3,45),(0xa3acf8efd752ec,3,55),(0x167f8224ff752a42,10,44),(0x221d312cf4679aa8,10,46),(0xbd7f520860ca150,10,49),(0x8cabb8795b5cef2,10,50),(0xc6e972a7ddba538,12,15),(0x1765980eaf82af0,12,16),(0x90688cf50a1df8,12,31),(0xff48bc2dd723564,12,43),(0x13e857c752157eb8,12,47),(0x56369d03dcf8750,13,58),(0xd64a22dd1da3a0,14,14),(0x1c0e3c79f198a90,14,36),(0x3b8f96f615d1048,14,49),(0x10348c27da861c8,14,58),(0xa3d7b4a92e1f38,15,55),(0x92bb1601bc55e20,15,58),(0x95f4e9a65d5b298,16,55),(0x360775ec4f22f44,20,55),(0x3646156fc56fd1c,21,54),(0x1fb10dc05e39dd0,22,35),(0xc037cc6db2103f8,22,48),(0x414a941267df784,22,50),(0x21e0e4a91cf5350,24,50),(0x972cc3424dc3700,24,58),(0x845d75b0625130,25,45),(0x3dbfb8bea68c358,29,32),(0xd8319a5bb38594,30,55),(0x272ae43db3406f0,32,32),(0xf5b7ffb01093620,32,43),(0x10a15ba95528a7ec,32,45),(0x21ddf13d2c52d50,32,48),(0x74ef6738cc19c,32,55),(0x7cf0b4e0568bfd4,32,56),(0x17f01f7860f1ac,33,40),(0x89ecdd291a00234,33,45),(0x603996ad7324bac,33,47),(0x11571a8576a2b88,33,56),(0x1062546705334b30,33,58),(0xfebdc92bcbb0018,35,35),(0xc434a8560dfe524,35,43),(0x10f72a8f080bc4ac,35,48),(0x1bffb9c8c394d30,36,39),(0x11cad047f59168c,36,40),(0x28b3dceec06a6bbc,36,43),(0xeff72c6a38014d0,36,50),(0x1b3641fd69d264ec,36,52),(0xa008f847623e710,36,53),(0x4eef5dc03697da,38,55),(0x71f3235dc9ac9d,38,58),(0x1578b8cf20af5e2,40,46),(0x8ea82bba0d919,40,58),(0x19c57343443fb374,43,45),(0x262edc61cc167416,43,47),(0x2c12a3ac9e55dd13,45,45),(0x2d9073298e455c84,45,46),(0x178258731b30f36,45,48),(0x19f787929f77964,45,56),(0xcbc345c97f3c61d,45,58),(0x37a3ef751a50e83a,46,47),(0x129f8cdaba98962,46,51),(0x344d1c9fb1dab602,46,52),(0x1664455bab4d459c,46,55),(0x21633378a5a8188c,46,58),(0xa7423722c1cd82,47,47),(0xf60111e900a1322,48,48),(0xe61cf3f45b342be,48,54),(0xc1404db61463a,48,56),(0x278465bd943f468,49,52),(0x75c469e4ef89878,49,58),(0x13dd6a10d662eb6f,51,51),(0x139b0281a68fe48,51,55),(0x3b25405ebe0f66e,52,57),(0x2ee408c9e8eb659,53,53),(0x3bcad8bc3a078ac,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6619

namespace W113Vega13.C00.N6622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20711598c6fdb8bec,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x21c50626827403f98,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x176dbb83e4a555aca,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13a0219364131192e032a50241421141f101b0a0f01b413]⟩,⟨2,0x21f030f9d17b907f6,0x1001010121000,[.raw 2 0x1f7777f 21 0x13a020a3405330531052f0f2d1424082102201411]⟩,⟨2,0x2d2f3295598e51c72,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x1880d768e5e54408,0x101201010011,[.raw 2 0x377ddf5 31 0xa370a350a3419320a300a2f0f2e192b1e240621121d04180213411b013802]⟩,⟨2,0x155447ca20b4df036,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x92e7dd3ebb7c88cc,0x101021010011,[.raw 2 0x377ddf5 28 0x1e39373669321e311e2e372b012614210a1a0a19200d01be17013802]⟩,⟨2,0x8eca23a63931cbee,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012f012c06012b02]⟩,⟨2,0x22ed48b5c19f796ec,0x1011010100120,[.raw 2 0x1d777df 8 0x133020139022404]⟩,⟨2,0x3265f73021298be8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x10f3008484a75f4c,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020131022204]⟩,⟨2,0xaffae35521d03f0c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x8d691e3c8ddf012,0x110101020111,[.raw 2 0x35ddfd5 21 0xa3405330531052f0f2d1424082102201411013a02]⟩,⟨2,0xf0ddd3e74bafac70,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,0x8fc53d4762241c98,0x1001010211000,[.raw 2 0x1f77d7f 19 0x13a020f3505340a2402210620020e0a000a0f]⟩,⟨2,0x54f99f9123dffa2e,0x1010120101100,[.raw 2 0x1ddf75f 28 0x138021e39373669321e311e2e372b012614210a1a0a19200d01be17]⟩,⟨2,0x4a7e364cfd5b858c,0x110101200111,[.raw 2 0x35ddfd5 19 0xf3505340a2402210620020e0a000a0f013a02]⟩,⟨2,0x121e2e1e2790171e,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6622.length) := [(0x95b155e6dc9ecb4b8,3,33),(0x60180fa1ce250c874,12,26),(0x6421aaf866f18c538,12,33),(0x29a8453dc8f35e3ce,13,58),(0x1a819a57a60746402,14,50),(0x353fc77e4a82a4af6,15,55),(0x1695c5f3e4655da16,15,58),(0x9c1f3100b1ce646a,16,55),(0xaa659b1c6c1073c,16,57),(0x1837eec5edc6b938a,17,43),(0x1e526adf2e1a66c6c,17,47),(0x82f5da4259abf437c,18,36),(0x1c95cd1ccab6b67ac,18,43),(0xdd07191c0789f7c6,19,47),(0x1d7029672d57553aa,19,53),(0x13b01be6f8c8b5b6c,20,53),(0x6ac80fcd815679314,21,52),(0xa89ac9c33ab16718,21,55),(0x33e496043fd686dbc,21,58),(0x110189b5b7bd10dc88,22,36),(0x1e601ef3848dc18fc,22,50),(0xe1c3a70ce5437166,22,53),(0x209ea909607294a0e,22,55),(0x271d4014acc216870,22,58),(0x269473f3ab16adcbc,24,35),(0xc7e8d8487ebe842c4,24,53),(0x38e735f0843aa4c2c,24,56),(0x22df2155f5911c368,25,52),(0x5bb54c3e399b09b12,25,55),(0x13e22b40df4fbbb44,25,58),(0x37ee59fd7c6f073c8,26,47),(0x54e75fde64c68cbe0,26,53),(0x50b768ee0f1bc1f0,29,29),(0x2f8513fae139e5a50,29,36),(0x176c9cc14cb369cc6,29,45),(0xa46811a17abb2d46,29,46),(0x1364d3bdd106a1230,29,53),(0x1fc4ae4d6e4aed934,29,54),(0xb5dfad7ffdc92f64,31,57),(0x8a7cf70fee12720,32,32),(0x89b981ea1e5b7d9e6,32,43),(0xb99bef85655279b26,32,45),(0x54d1e99cb5184b0d0,32,48),(0x7ea2a401cb76de2ac,32,52),(0x530a64f427e44113c,32,58),(0xa67e531808f1b0fa6,33,56),(0xa740779a8b02e3472,35,55),(0x190c77bb7b47fe748,36,39),(0x6e46723eb27188192,36,57),(0x5841cf5aa2344ebf,38,58),(0x486e5d05bf6bd74d,39,43),(0x4a09d8d66c99af56,39,47),(0x86042ef190b7d37c,39,58),(0xc338e835f5750a61,40,46),(0x3aedbeab669e7f3d,41,55),(0x582f6c3257e44837,42,52),(0x229b912a2ff4a4ae,42,53),(0x45391976ed18dde6,42,55),(0x1e2413b6a5fc0cf63,43,47),(0x68bd3ccd13a576532,43,48),(0x932ad32cd5d8ea003,46,57),(0xd81f7aa071e078a27,47,47),(0x29e53c2327984dde,47,48),(0x9ce335fce04c24a79,47,57),(0x8422a93c2a30cad5f,48,48),(0x5ab5fc4ae1b417d93,48,51),(0x36cad8de2d16a905a,48,53),(0x51c9f0d716d3de93b,49,50),(0xd114db6afd6218c6d,49,52),(0x2af7c5111fddef74,49,55),(0x1864dfa81bc83fb09,52,52),(0x5d61f40f8492e9fff,53,53),(0x817946a0888703f47,56,58)]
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
theorem conclusion : AffineWireTree.Solves t6622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6622

namespace W113Vega13.C00.N6624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1997e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x36d78,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,14914,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ac8e,0x101201010011,[.raw 2 0x377ddf5 23 0xa3a0a3905360532052f0a24041d041802131913013802]⟩,⟨2,40075,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020304013a02]⟩,⟨2,30730,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,91826,0x1011010100120,[.raw 2 0x1d777df 8 0x133020139022404]⟩,⟨2,0x18f83,0x1001010120100,[.raw 2 0x1f777df 10 0x13b0201390224020a06]⟩,⟨2,46668,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013a02]⟩,⟨2,29,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,6894,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,21726,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,5778,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a02012d020304]⟩,⟨2,21441,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,90413,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,86736,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,1323,0x1010210101100,[.raw 2 0x1df775f 23 0x138020a3a0a3905360532052f0a24041d041802131913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6624.length) := [(2476,0,0),(4390,0,1),(4785,0,2),(4818,0,3),(5289,0,4),(5067,0,5),(4388,0,6),(4805,0,7),(4911,0,8),(4405,0,9),(4273,0,10),(5172,0,11),(5004,0,12),(2002,1,1),(4839,1,2),(4056,1,3),(5577,1,4),(5391,1,5),(4428,1,6),(4609,1,7),(5179,1,8),(4539,1,9),(4307,1,10),(5102,1,11),(4758,1,12),(0xb262d,1,55),(2420,2,2),(4741,2,3),(4788,2,4),(4736,2,5),(4895,2,6),(4984,2,7),(4808,2,8),(4834,2,9),(4922,2,10),(4817,2,11),(4907,2,12),(2326,3,3),(5585,3,4),(5333,3,5),(4214,3,6),(4591,3,7),(5051,3,8),(4301,3,9),(4017,3,10),(5366,3,11),(4898,3,12),(0x45844,3,57),(2105,4,4),(4298,4,5),(5127,4,6),(5124,4,7),(4520,4,8),(5036,4,9),(5232,4,10),(4579,4,11),(5031,4,12),(2697,5,5),(4807,5,6),(4560,5,7),(4543,5,8),(5433,5,9),(4798,5,10),(4235,5,11),(4531,5,12),(2471,6,6),(4733,6,7),(5086,6,8),(4756,6,9),(4989,6,10),(4996,6,11),(4714,6,12),(2489,7,7),(4946,7,8),(4466,7,9),(4746,7,10),(5195,7,11),(4985,7,12),(2363,8,8),(5026,8,9),(5177,8,10),(4679,8,11),(4858,8,12),(2522,9,9),(4703,9,10),(4701,9,11),(4460,9,12),(2518,10,10),(5085,10,11),(4635,10,12),(0x225e6f,10,36),(0x12be50,10,48),(0xb495e,10,55),(2482,11,11),(5198,11,12),(2542,12,12),(0xf4f33,12,36),(0x54b7f,12,46),(0x81224,12,57),(42023,15,55),(0x191a3,20,53),(0x5cb37,22,50),(34798,24,35),(5193,24,40),(0xa06f9,24,53),(0x18a5b,29,45),(59144,29,48),(0x33f43,29,57),(0x57ade,32,43),(2145,33,40),(0x8a719,33,47),(0x40626,33,50),(0x2eae8,33,53),(0x88d6a,33,56),(0x16a8b7,34,36),(0x31081,34,48),(0x49c58,34,55),(0x88cde,35,43),(0x1f7d2,35,48),(0x30a11,35,54),(0x88ca9,35,55),(0x12cd06,35,59),(27947,36,40),(0x1bc3b5,36,52),(0x16be9e,36,53),(0x1c5c3d,36,55),(44213,40,46),(1735,40,54),(28928,40,57),(0xad0de,43,48),(0x33591,43,56),(0x3193c,45,47),(0x7418f,45,48),(0x2572b,46,50),(0xd7507,46,52),(0x5fedc,46,53),(0x34d38,46,55),(0x1d891,46,56),(0x445e5,47,47),(0x95da3,47,53),(0x8430f,47,57),(0x8a212,48,48),(0x8059d,48,57),(0x33887,49,55),(72294,50,50),(21481,50,52),(65513,50,54),(0x9ec44,50,57),(0x116a9f,50,58),(0x14a8d3,50,59),(0x49c09,51,55),(2086,52,57),(0x565ea,53,53),(0xba6f8,53,57),(0x39449,53,58),(76387,54,55),(0x1f165,55,56),(0xa25e3,55,59),(0xf7c09,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88428,![2,-2,-4,1,3,0,-1,1,0,0,4,-2,-2]),(47675,![2,-1,0,2,1,-4,-1,3,0,-4,-1,3,3]),(219,![20,-7,2,17,12,-40,-6,25,-1,-37,-7,33,32]),(725,![21,40,-2,35,-36,-20,17,12,-17,18,23,-20,5]),(18235,![3,0,-1,4,0,4,-3,-1,-1,0,-4,-1,0]),(417,![28,4,-8,38,1,36,-30,-11,-13,-4,-40,-5,2])]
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
theorem conclusion : AffineWireTree.Solves t6624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6624

namespace W113Vega13.C00.N6625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7d902f39080c5438,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc7fc9164c7555ae,0x1011011200011,[.raw 2 0x1d75ff5 29 0x1e3b0a380f330a300f2d0a2c05250a2308190a15020d0a0a3719012b02]⟩,⟨2,0x53fd1ff6d7d5c6ae,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x17f305eae944af7e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1b7383779ba328b8,0x101201010011,[.raw 2 0x377ddf5 23 0xa3a0a3905360532052f0a24041d041802131913013802]⟩,⟨2,0x1d2eb14016f05522,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0xf734cc833f44a82,0x1001210111000,[.raw 2 0x1f7757f 10 0x136020c020306013a02]⟩,⟨2,0x74a29c0c138d7c5e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013b020204]⟩,⟨2,0x23c3f1412ca1c6a6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013a02]⟩,⟨2,0x23d8bbfcd9b0a31c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0xdc177cf7e147c3e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x391485ba2b83acae,0x1011010200110,[.raw 2 0x1d77fd7 25 0x133020a3b0539053705320a2d052b14240620021902121415]⟩,⟨2,0x1e35298e79084a40,0x100101011021,[.raw 2 0x37ddd7d 8 0x139022404013302]⟩,⟨2,0x1abc68ed46a465ec,0x110201000111,[.raw 2 0x35fdfd5 10 0x13a020136020c020306]⟩,⟨2,0x241ba2a1c61d5f1e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x3c921003d6621d2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6625.length) := [(0xf55b395db3902fa4,12,33),(0x17b36b3159a9f8ce,13,55),(0x704ee021afc7f6c6,13,56),(0x127f4d417e8bd8cf0,13,59),(0x2ded7aabdc0c814,14,50),(0x7a2a6b2ab8a4bb16,15,47),(0x2827f5616e740d1e,15,56),(0x7dfb8400d1a3a294,16,55),(0x928d7efda088f6e8,17,43),(0xf747ebae707b6bd8,18,43),(0x167ab98d52746286,21,54),(0x1d1184a627f4b11a,21,57),(0x504a42fc10a27dbe,22,46),(0x3323dcd576f5dafa,22,48),(0xf8e52dc40e71230,22,50),(0x396398152ed0046c,24,47),(0x136bf17b44667a6e8,24,53),(0x156555a866d8fac8c,24,56),(0x146b44d81c1781f7c,24,59),(0x675fb451306afb56,25,43),(0x9b0108557cb66270,25,53),(0xfda3f46b73b922e,26,47),(0x1fbf7d03346349f6,26,53),(0x2126d837dda276ca,26,55),(0x5cbc61a6464fed8,29,32),(0x10323b0114585826,29,46),(0x6836000133c88b74,29,48),(0x4ebe2b7255555690,29,55),(0x204d32eff5bf2464,31,55),(0x24f933fa2d0c8d20,32,32),(0x48485079bd04780c,32,43),(0x157ae372d65b6a41a,32,45),(0x5eef5c715f971276,32,48),(0xa22d2b6692137ea2,32,54),(0x12f372da454a0ad6,32,57),(0x4ed9161d92f0244,33,40),(0x1778d3ad96bace2e,33,45),(0x3504d4beb5958a9e,33,47),(0x2bb49c173ff86664,33,55),(0xe764a144abebbc10,33,59),(0x120664d204a2cef90,35,35),(0x51e547bfe5cdd7f4,35,57),(0x18cef7b802c4d01c,36,43),(0x6f00c652fcf3a50,38,57),(0x51429b33727bbb8,39,57),(0x39d553de7e2fb29,40,45),(0x2bcd9cb2bd0032fe,40,46),(0x5f0574646c37347,40,57),(0x1be6e334481e3ff,42,57),(0x27f51fb2d39ed18b,43,43),(0x1966d6ae51765fb5,43,47),(0x25ff21c05c92e588a,45,45),(0x1acfbb950a659ae5c,45,48),(0x514abd776789bca9,45,59),(0x35392afbc93194644,46,47),(0x4587ab6aec789d06f,46,52),(0x2d20caccd69eb20fc,46,55),(0x5d1bd507b3ddccba,46,59),(0x1c20a09a3b7efdfd5,47,47),(0x176b774aee12751cb,48,48),(0xc87965ad987255a9,48,51),(0xe5685bf1bda7c93f,48,54),(0x148d11b1e60aa0cb2,48,57),(0x47c67edb72b3955e,49,52),(0x4efec9a4be7b5320,49,55),(0x557b08ff5a0605cb,49,59),(0xc098067d47923cc1,50,50),(0x8c890981dbc1bff7,50,55),(0x9d1fc096fea58fe9,50,58),(0x15295f2511c9bf480,51,51),(0x1e681f867487468c,51,55),(0x15f80fbd15997772,52,52),(0x189e6a6c3fa77b092,52,58),(0x3fb69e0b70ef69fa,53,54),(0x1c2fefa92829a7fe,54,54),(0x2f897d704c27ae91,54,58)]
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
theorem conclusion : AffineWireTree.Solves t6625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6625

namespace W113Vega13.C00.N6627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4a744d611f8658e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0xd396fc7acf9a8a,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13a0133012e06012b02]⟩,⟨2,0x1dc704d56d389bc,0x1001010120110,[.raw 2 0x1f777d7 10 0x133012e012b06013a02]⟩,⟨2,0xdb94c2c36d6888,0x110201011001,[.raw 2 0x35fdd7d 14 0x13a02013801350134012e012b0a]⟩,⟨2,0x459346870560226,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020135020204]⟩,⟨2,0xa615b5c9f3d014,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013a0133012e06]⟩,⟨2,0xf1a5c20815ee,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a01350133020608012b02]⟩,⟨2,0x1470652a2d923ca,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x150b21fb302f980,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x198f7dc4e6caaca,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0x12efa9667572c8a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x138012f012c06012b02]⟩,⟨2,0x1ee8a092d103ac2,0x101201010011,[.raw 2 0x377ddf5 31 0xa370a350a3419320a300a2f0f2e192b1e240621121d04180213411b013802]⟩,⟨2,0x1b9b0749ccea4a2,0x110101011102,[.raw 2 0x35ddd5f 8 0x13a020204013502]⟩,⟨2,0x2553475396bbbde,0x1001210100110,[.raw 2 0x1f777d7 14 0x13801350134012e012b0a013a02]⟩,⟨2,0x2a87299cd41400c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x16c2a94efb420e0,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013402240223020308]⟩,⟨2,0x35c03e62b92cce,0x1001120111000,[.raw 2 0x1f5f57f 12 0x1380136012f020308013102]⟩,⟨2,0xcf2c96948b5724,0x101021010011,[.raw 2 0x377ddf5 21 0x5360f32052e052b02210220021a040d1411013802]⟩,⟨2,0xd2872a348b1300,0x1120111000,[.raw 2 0x3f5f57f 12 0x13602030401380131012f06]⟩,⟨2,0x101399a9c0e6aa6,0x210110101100,[.raw 2 0x3dd775f 10 0x138012c012b06012f02]⟩,⟨2,0x87b3daeb4e250c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,0x2aeac4f3f8d4a22,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x28004d883501afc,0x1001010100012,[.raw 2 0x1f777f7 8 0x13502013a020204]⟩,⟨2,0xca2a4de2b8fc74,0x110021000111,[.raw 2 0x35fdfd5 12 0x1310201380136012f020308]⟩,⟨2,0xa46c4e1532ed24,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6627.length) := [(0x1b95567f45fceee8,3,13),(0x193bc00358f77f4,3,16),(0x264efe115f5fd94c,3,20),(0xf90dc0a56deaa44,3,24),(0x826da73a5771f38,13,36),(0xddcdd894037c30,13,53),(0x40050d7eed7b5d4,13,55),(0x4c465f7a63db8ec,14,46),(0x49e43d10dd7c9d8,16,24),(0x25cf4834ccf2696,16,47),(0x5e51b828831766a,17,47),(0x1090569e29ad73c,18,46),(0x454935f05624ea4,21,52),(0x3b9dad166739cf2,23,43),(0x5c1c2a3396ba3c,24,26),(0x234b43499a4df7c,24,33),(0xf235c447c4ec678,24,36),(0x724d36968088a7e,24,46),(0x8e7acdc0c37ac8c,24,53),(0xbfa27b4eea7f744,25,45),(0x18c4bd9eb72f062,25,52),(0x2645b4f5dd2ce54,25,54),(0x3beacefba020814,25,55),(0xc7742eec3bd7428,26,47),(0x190a483760f8068,26,55),(0x20eddd53a5d81a0,26,57),(0x9a8b22de15125ca,29,46),(0x9d850b4c92dfac2,29,48),(0x5a18f25ec057362,29,50),(0x53a767f59e5950,29,58),(0x36121cb359f1182,30,43),(0x458fcc6c8fc568c,31,43),(0xf539cb185df82f8,32,43),(0x15b7b8506d0d96be,32,48),(0xdc929996bee08cc,32,50),(0x1ce0a8eed6d1c52,32,54),(0xc29476fd6d35a46,32,55),(0x1186e46dd1c9350e,32,57),(0x4debb6a5a76a3e,33,39),(0x6378ceba594fe52,33,50),(0x399ec0b8d0a44da,33,52),(0x63760ff61291694,33,57),(0x1637ceb02ff2fac,39,46),(0x7508ed4cd08ed9,39,47),(0x146d20457206299,39,51),(0x95c6fa379861a7c,43,43),(0x1d711272c19da65,45,45),(0x15aab78303df8704,45,55),(0x16fd4920a81430e,45,57),(0x60f149893de3785,46,47),(0xfd393bcee1ada61,46,53),(0x1cf2a3a4d227248,46,55),(0x146e08724357b46d,47,47),(0x3c17b21895d7484,48,51),(0x1a6886539b73fd32,48,54),(0x25b264ae8dfcc24f,49,50),(0x352616e07b8e24c,49,52),(0x241deb65d1e6b9f,49,53),(0xe279f4ae842721b,49,57),(0x39fd6b01c7b9e9a,50,50),(0x2e3f49865d5b3bec,50,51),(0x9e90b8586216718,51,55),(0x29a789fd23d20354,51,57),(0x67200e3c8c19f6a,54,54),(0x53671975dfe9c5e,54,55),(0x236a23b71e388057,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6627

namespace W113Vega13.C00.N6630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb643c804c0b84a1a6,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x19c12cae34919257ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31ab5111b3690496c,0x1200100110100,[.raw 2 0x1fdf5df 12 0x139012f012b06012c020304]⟩,⟨2,0x297fb4076b17464c0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13c020604012b02]⟩,⟨2,0x2457084921ee31bc44,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0xc14ee5277bdf6cafe,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13c02012b020604]⟩,⟨2,0x6435232b9f1bd3c24,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,0x6b469183999f61c98,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0130012b06013102]⟩,⟨2,0xb177a33087352244e,0x1010210100100,[.raw 2 0x1df77df 29 0x139020a3519320a300a2f0a2b0a240a210a1d0618021402123c032d19]⟩,⟨2,0x1c88fcaa3212eb03c,0x1010210101100,[.raw 2 0x1df775f 31 0x13802053b0537053505340f3205300a2f0a2b142404210a1d04180213281b]⟩,⟨2,0x1c62503488a669e02,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x11d6eb79ba222cacb8,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x2d7730376a564e3f6,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013902]⟩,⟨2,0x284935303d5f42eec,0x101201010011,[.raw 2 0x377ddf5 31 0x53b0537053505340f3205300a2f0a2b142404210a1d04180213281b013802]⟩,⟨2,0xb7975ac6ca772e818,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x94fb5c3993284872c,0x101021010011,[.raw 2 0x377ddf5 22 0x3c3b55323c2b012901260a210a1a180d019111013802]⟩,⟨2,0x15cabaab69ee57a60,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x3bd910837a6c3a21c,0x1012010000111,[.raw 2 0x1df7fd5 33 0x13c0219367d3201963001962b01280227022664230a20281d0a1c019603029319]⟩,⟨2,0x11b6fd24e618b6602,0x110121100,[.raw 2 0x3fd775f 12 0x13b0138012b06012f020a04]⟩,⟨2,0x2faac6e3c2eaa3232,0x211011001011,[.raw 2 0x3d75f75 12 0x12c0203040139012f012b06]⟩,⟨2,0x8f93bc58e51ba48a8,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013402240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6630.length) := [(0x412cc3500aba1ece40,3,16),(0x61c77474060dd951f0,3,26),(0x17d6faf25f8c45d1e4,3,40),(0x10009423f9dc13f58,3,41),(0x2f7f983482e01d8ba,13,50),(0x637741a09e25baa40c,16,36),(0xd59321d1b8ea5c7d8,16,47),(0x42c1a80b3677bd29cc,18,36),(0x8aadab2e7330a4e088,22,36),(0x4046333140c920dbe6,22,48),(0x7b6bedb5db0cc1bcc8,22,60),(0xd6b7b9af1ca247bc4,24,35),(0x10d58b7d0924066564,24,36),(0x23591d74c7134b2a38,24,47),(0x5accc31926c8adea6a,24,53),(0x188304a7b2a0857f88,24,57),(0xbd7d705cd6b4353ca,25,50),(0x10230926ccd692c6be,25,60),(0x2af0598b3deacb8126,28,59),(0x5ce03871df302be48,29,29),(0x502bd5ba503dbc9e24,29,36),(0x68bac278c1d86379c,29,48),(0xeb6070b9194926164,29,50),(0x366cd7a15e03b5a72,29,55),(0x1401bc8bbaead0c50c,29,56),(0x194a5794bafc32850,29,57),(0x2ccad22542620c51fa,29,59),(0x323c743fc091f406a4,29,60),(0xb624efc04e7ce0f172,31,60),(0x1a7e46fff2a11489c6,32,48),(0xe2f02104834a9e6c6,32,52),(0x5d51222b37bae1a5bc,33,48),(0xb39f0ebdaf2338ab84,33,50),(0x5e8f53e89a88fd9862,33,53),(0xb940443cae47f18ec8,35,50),(0x9baac9507f92ce8ac,35,52),(0x64a544841ef885bc6,36,40),(0x961f25bcd7549a64f6,36,47),(0x964a5466eb495f9878,36,53),(0x9c92ad909015c48a7,39,50),(0x3258fc427e82d4795,39,59),(0x69d5e94587230ca80,40,45),(0x6cf32b2e71ab154ab,40,59),(0x56192ea1ea6a91593,40,60),(0x155f0467dfa455df7,43,43),(0x612ae8c467301b7bcf,43,56),(0x3c6b412674b43f0ed9,44,59),(0x9273d42ab1757414,45,45),(0x44825696962179706e,45,47),(0xa3f01736c23554e221,46,60),(0xec351b449f63b3496a,47,47),(0x81884a1605b5235021,47,50),(0x13a78f3127c650124d,47,53),(0xa097c71469baef6211,47,55),(0x3db2ebfedd9282e9f7,48,48),(0xb243ac692c92f38629,48,52),(0x781a09cc56bd6b8d9e,48,53),(0x4946e4d397a277b1c7,48,55),(0x3d813cf1661f374a43,48,58),(0x6fc7dca426ad60880d,48,59),(0xc12474bc870ef4b0d,49,50),(0xc1f3ef851babaa784f,50,53),(0xc9c0cdb21e52645dbd,53,53),(0x252f3816d6471c314c,53,58),(0x9b16b6d0faa743c395,53,60),(0x4af881e05a50384e88,54,55),(0xb85131c9be96c5f4e,54,57),(0x5a725549115ab3767c,55,58),(0x2afa23977c68a75999,57,59),(0x24ad101db68012c81c,58,58),(0x3fe1caaaffb5741539,60,60)]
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
theorem conclusion : AffineWireTree.Solves t6630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6630

namespace W113Vega13.C00.N6631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x27f1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,22217,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2ed0b,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13a02013c020a020006]⟩,⟨2,36956,0x1010210100100,[.raw 2 0x1df77df 29 0x139020a3519320a300a2f0a2b0a240a210a1d0618021402123c032d19]⟩,⟨2,0x1993e,0x101201010011,[.raw 2 0x377ddf5 31 0x53b0537053505340f3205300a2f0a2b142404210a1d04180213281b013802]⟩,⟨2,28593,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,69144,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53a0a3932330531052f372d052b022a1421041d1c1602157d19013c02]⟩,⟨2,25319,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1a229,0x1001120111000,[.raw 2 0x1f5f57f 10 0x136020c020306013102]⟩,⟨2,8926,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,34284,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,24982,0x1001010201011,[.raw 2 0x1f77f75 19 0x1350203040539052b0420021d0219020e0a0d]⟩,⟨2,24775,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,30400,0x110120100,[.raw 2 0x3fd77df 14 0x13b0139012b06012f020a020306]⟩,⟨2,34274,0x110121100,[.raw 2 0x3fd775f 12 0x13b0138012b06012f020a04]⟩,⟨2,89329,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d02013402240223020308]⟩,⟨2,3618,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02030401340224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6631.length) := [(3096,0,0),(7398,0,1),(7585,0,2),(7051,0,3),(6276,0,4),(6953,0,5),(7984,0,6),(7050,0,7),(6844,0,8),(6866,0,9),(6371,0,10),(7183,0,11),(6637,0,12),(3239,1,1),(6527,1,2),(7011,1,3),(7672,1,4),(7207,1,5),(6206,1,6),(6744,1,7),(7252,1,8),(7106,1,9),(7399,1,10),(6957,1,11),(6975,1,12),(0x6a239,1,57),(3236,2,2),(7003,2,3),(7721,2,4),(7152,2,5),(6143,2,6),(6787,2,7),(7253,2,8),(7129,2,9),(7516,2,10),(6924,2,11),(7090,2,12),(3499,3,3),(7024,3,4),(6993,3,5),(7005,3,6),(7008,3,7),(7018,3,8),(7028,3,9),(7022,3,10),(7000,3,11),(0x26f047,3,12),(0x6c2f8,3,14),(0x3f3e0,3,20),(0x46b81,3,24),(14365,3,39),(0x2438ad,3,46),(0x79502,3,55),(3014,4,4),(6773,4,5),(8188,4,6),(7352,4,7),(6678,4,8),(6842,4,9),(6323,4,10),(7089,4,11),(6959,4,12),(3453,5,5),(7255,5,6),(7129,5,7),(6897,5,8),(6963,5,9),(6894,5,10),(7008,5,11),(7098,5,12),(2767,6,6),(6708,6,7),(7380,6,8),(7158,6,9),(7869,6,10),(6859,6,11),(7223,6,12),(3399,7,7),(7150,7,8),(7060,7,9),(7115,7,10),(7021,7,11),(6845,7,12),(3443,8,8),(6916,8,9),(6806,8,10),(6997,8,11),(7051,8,12),(3469,9,9),(6938,9,10),(7015,9,11),(7015,9,12),(3207,10,10),(7122,10,11),(6828,10,12),(0x2bcdef,10,36),(0xee1f1,10,48),(0x4bed9,10,55),(0x7cc72,10,59),(3483,11,11),(7100,11,12),(3323,12,12),(0x2cd08,12,33),(0x60367,12,59),(0x1c20d,20,47),(29046,22,50),(0x774bc,24,35),(0xc68b0,24,36),(0x2361a,24,47),(0x19834,24,48),(0x61c06,24,53),(0x47ecf,24,60),(41960,29,47),(0x4646d,29,48),(0x8a3ee,29,59),(0x48bf5,32,48),(1058,33,39),(2351,33,40),(0x24240,33,47),(32220,33,48),(6274,33,50),(0x2814a,33,52),(0x38675,33,53),(0x3e76b,33,55),(46682,33,57),(0x25afe,33,60),(0xf5b01,34,55),(0x2b80e,35,52),(0xe66d4,35,55),(0x976a1,36,43),(0x83adc,36,47),(0x4c825,36,52),(0x267950,36,55),(0xb06ad,36,57),(19870,40,45),(0x838e5,43,48),(0x5c197,43,57),(0xebf3b,43,60),(96359,44,59),(0xafc63,45,48),(0x86b51,45,55),(0x73806,46,56),(0xfd98a,47,47),(10172,47,48),(0x158cc7,47,53),(0x1f92e,47,55),(0x2786a,47,58),(0x64054,48,48),(98120,48,59),(46753,51,56),(40183,51,57),(0xc04ed,52,53),(0x6751b,52,59),(0x34445,53,55),(0x10cce8,53,59),(0xc9b49,55,59),(96731,55,60),(0xed1c8,56,58),(0x34808,56,59),(2768,57,58),(0x9582a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d2bf,![1,-4,0,0,0,0,2,1,-1,-1,1,1,0]),(1267,![26,-22,-24,0,33,7,-40,-9,11,5,24,-4,5]),(478,![24,14,5,0,-11,-14,-4,23,-15,-8,11,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t6631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6631

namespace W113Vega13.C00.N6634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4fff49019b2b19d8e662d2,0x1001010121000,[.raw 2 0x1f7777f 17 0x13d02053c053905310621021d02130f0d]⟩,⟨2,0xaffe2e60d3d9ba19ecdb0,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d02013d01340131022402030a]⟩,⟨2,0x2bc3df13852473da4ad6a0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013b012e012c06]⟩,⟨2,0x561948ac54324bcd71648,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b012e012b06012c02]⟩,⟨2,0x1368cf3ec371ee0b3a918a,0x1002010111000,[.raw 2 0x1ff757f 31 0x13d02053b0a393237053532340a32052f012a0a2412210220141d02155a1b]⟩,⟨2,0xe38e79b8c73cd439cec00,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x101fb883f0a558fc3bab76,0x1001010211000,[.raw 2 0x1f77d7f 31 0x13d02053b0a390537323505340a32052f012a0a2412211420021d02152d1b]⟩,⟨2,0x1a6378043edc8bb6688948,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013501310130020a08]⟩,⟨2,0x1a54daeb5d9b3d77fd6f32,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x1533e9dbc8bc3652ca6f5e,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13c02012c0224020306]⟩,⟨2,0x5dc2834b0c08eb593a20a8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0xf2568045b443ff921e868,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x1f0e2594827fbdb42e5f8,0x1201001010011,[.raw 2 0x1f7ddf5 23 0x12f020a3d143b0f360a31052c052b0220061f02161913]⟩,⟨2,0x9470f4f4ef4db823564b6,0x110101020111,[.raw 2 0x35ddfd5 17 0x53c053905310621021d02130f0d013d02]⟩,⟨2,0x11c2f6032b8592684597b8,0x110101200111,[.raw 2 0x35ddfd5 31 0x53b0a390537323505340a32052f012a0a2412211420021d02152d1b013d02]⟩,⟨2,0xe84b8f32344b1e1d10706,0x110121000111,[.raw 2 0x35ddfd5 21 0x193c2331012a012946240a21141f0e1b7811013d02]⟩,⟨2,0x326bb79a81d5e06fc1e52,0x1200100110100,[.raw 2 0x1fdf5df 12 0x139012f012b06012c020304]⟩,⟨2,0x197272be84517f051b320a,0x1010210100100,[.raw 2 0x1df77df 29 0x139020a3519320a300a2f0a2b0a240a210a1d0618021402123c032d19]⟩,⟨2,0xe6e2b6fb04ef4872386e6,0x101201011011,[.raw 2 0x377dd75 29 0xa3519320a300a2f0a2b0a240a210a1d0618021402123c032d19013902]⟩,⟨2,0x3b61836e84db4f16ec10e,0x1201001011011,[.raw 2 0x1f7dd75 12 0x12f020304013b0136013106]⟩,⟨2,0xcbc4bafb54a513bc34484,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xa34408819516f8539d346,0x110121001110,[.raw 2 0x35ddf57 14 0x13d01340131022402030a012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6634.length) := [(0x32551177c3443cd56ab7d6,13,47),(0x19f16cfe46938bb4697cd4,14,14),(0xd891e224e8358e13de02c,14,44),(0x1402a97a822c026dc3a6a6,15,48),(0xb8ce7dd4db8852821ba72,15,55),(0x3be3482328e60b4a9d35b6,15,59),(0xce4ff2bafd5d884100b4,17,32),(0x7c97587464d48ab46849e,17,43),(0xed17d9f6471451dbd233a,17,52),(0xe63b644ee12bdfe1c44c,18,33),(0x5fa80f0e3537caa25d69f8,19,47),(0x60c255b9f4e8bae3ef368,20,22),(0x2590be6ced93a7030f152e,20,57),(0x27d1dd69b13c2e4aa8ec14,21,29),(0x172bca3ede8a0d6149a354,21,56),(0x21448917ab7bd04734c3a4,22,31),(0x5c756af675369c0deafb4,22,33),(0xe02acbd50b5b687471b822,22,46),(0x17fea33d0a877a38907276,22,57),(0x271b59ee81d8f1ad394f20,24,32),(0x2918d02bec915938dd50c0,24,48),(0x5cdc61f1946bbdba838f92,24,53),(0x1754d65dd56a7af2d44dcc,24,58),(0x57af6724f15f5663a760fa,25,48),(0x17508a26cd1f3d2269dcb4,26,29),(0x11197c2385e8948d3440946,26,53),(0xe1ef1f0b22ef60fc667eaa,26,59),(0x48dd59240072b4e8b1c598,29,29),(0xa0b6e6baa896173d82ce4,29,32),(0xb7da3d702afecebae563a,29,45),(0x24d0e4ac9849997b54d972,29,60),(0x1e7eb0742486b0fde1e0c2,30,50),(0x1c76bcb6442b6c2c9ba416,30,55),(0x77ae1a3c4829752f92724,31,31),(0x61d416daca5c1fff6398,31,39),(0x3cdc81c398e0a45fcb1020,31,50),(0x183d5240782504d7524a70,32,32),(0x3d7cc70dbd291fabe34,32,38),(0x5626a75aaf2318baa54f32,32,48),(0x5fa31bceb6395bb634cff8,32,52),(0x42eafe5649bbb5c0a48be0,32,54),(0x4d6402cb6ab8621b91d276,32,59),(0x28a66d9103b789ec90046,33,39),(0x25b28b4e83b936777eb5e,33,40),(0x8ae2a773791f65c2d0da4c,33,47),(0x43f11af6275fb1e09933ce,33,48),(0x4be395461c33d688474c8,33,53),(0xe110f08210b20777b95068,33,59),(0x17d5a2ad8723ef61e5c3f4,36,39),(0x124db97aef90a51aee9728,36,40),(0x318434d9c4b086137e923,38,48),(0x195d2ddd429f7628f2e39,38,55),(0x3f67f7463d0e28529488b,38,57),(0xb4a941497c12856ff07e1,38,59),(0x180ea132abab78a1880a6b,38,61),(0x920b792135bf3efad7d87,39,49),(0x2d8ac78a06abe0475f6cf,39,58),(0x127b0c9549273b73692a5,40,46),(0x66e8cc24fc502c3dcc8de,40,49),(0x5d6d1a3e4f252c5517502,40,57),(0x7c4f5b36994328ea10eb7,40,61),(0xd0a176e600bf59f5ded3a,41,48),(0xc41797f50986b49cd2628,41,55),(0x3f3d944e3bc58b067612d,42,50),(0x156c9e5b7e6cb1a8f8e2cc,42,52),(0x2e1175ecb4c286003774,42,57),(0xa27390030b867ab245abb,42,59),(0xaf34db315856446d85beb,43,43),(0x69d983e9c2dd3d5a0ca326,52,60),(0x3b509d2ab9ee0a581234ba,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6634

namespace W113Vega13.C00.N6635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xbb2bb9d223c25fa,0x1001010111200,[.raw 2 0x1f7757f 8 0x13c020304013d02]⟩,⟨2,0x9963aac2978c1b84,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013d020304]⟩,⟨2,0x49629fbb819a7050,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013d02]⟩,⟨2,0xa751edea1c570172,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013b012e012c06]⟩,⟨2,0x904bb39b08c41f2a,0x1001010110200,[.raw 2 0x1f775ff 8 0x13c02013d020304]⟩,⟨2,0x1240af41881bbf0c,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02013d013801350130012e012c0223020a0211]⟩,⟨2,0x72e49f59fca17720,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x14da969414afd39c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b012e012b06012c02]⟩,⟨2,0x9a750a42c3883080,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x2f93650a6bee9fae,0x101201011011,[.raw 2 0x377dd75 29 0xa3519320a300a2f0a2b0a240a210a1d0618021402123c032d19013902]⟩,⟨2,0x89349861979c772,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13b012e012c06012b02]⟩,⟨2,0x3e51e6e51c7d2d64,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0x2b05754039dc0b6a,0x1010210100100,[.raw 2 0x1df77df 29 0x139020a3519320a300a2f0a2b0a240a210a1d0618021402123c032d19]⟩,⟨2,0x5d9332add48397a8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x3b30d5439a9697fe,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2af3e8063f95669c,0x110101001112,[.raw 2 0x35ddf57 8 0x13d020304012d02]⟩,⟨2,0x2bfb9c0a02e3c784,0x110101000211,[.raw 2 0x35ddff5 8 0x13d02013c020304]⟩,⟨2,0x27b3e90601fabdc,0x1011011200011,[.raw 2 0x1d75ff5 21 0x13d013801350130012e012c0223020a0211012b02]⟩,⟨2,0x50db8e6303608768,0x110101210100,[.raw 2 0x35ddddf 31 0x643d7d3c32391931192f192b012a0429018220141d0a1902c5170135020304]⟩,⟨2,0x2e5618a3d52f256,0x110101200110,[.raw 2 0x35ddfd7 12 0x1340224022306012d020304]⟩,⟨2,0x1627e32b6970fb56,0x110101201110,[.raw 2 0x35ddf57 12 0x13402240223020308012d02]⟩,⟨2,0x28ba7c828ac30646,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xb43efdb1cd558c8,0x110201001111,[.raw 2 0x35fdf55 12 0x13d020304013b0136012e06]⟩,⟨2,0x23c16a80904c6fa8,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6635.length) := [(0xb6a6ebe2a3c5dbfc,3,33),(0x8575ba9ff3725c4c,13,35),(0xa26a91d2453420f4,13,48),(0x1e4534756dd671ec,14,14),(0x2ec84f6e38bcbff0,14,50),(0x13beee4b0a2164b4,15,48),(0x157af865a05052c22,15,59),(0xc19227104adcd23e,16,55),(0x656ba2d790fcea0,20,22),(0xa10fcce51a222b9e,20,55),(0x5eb739702422cdc2,20,57),(0x47f2200e1cc9c7d0,22,29),(0x9c4809cd4d6dfda4,22,46),(0x558e224d5744d7b6,22,56),(0x1064caa095be45a2c,24,48),(0xd28b8ce28026cb6a,24,53),(0xad80ddfd9a5c91f4,24,55),(0x18d1ee39b54241bea,25,48),(0xed3128fc346ef21c,26,48),(0x1adce3c2ffd8e092c,26,53),(0xc3609bdfd477128,29,29),(0x440460540285c7dc,29,33),(0x18513a4bb83565428,29,45),(0x1f0dadf7825d2c2b6,29,46),(0x12f268b5845337d2a,29,48),(0x34eecee0351237fe,29,55),(0x79947fb18060745c,29,60),(0x1305349d93b0ed48,31,50),(0xc2a270df43ebef8,31,55),(0xd135beaa0677990,31,56),(0xe08fe85bee4cbc76,31,61),(0x703ede28065694e8,32,32),(0xb92d8e70e727e5ac,32,35),(0x183aef52a00ff28c,32,45),(0x226ad9f6e7b573e9c,32,47),(0xfd0643df5948fb9a,32,48),(0x2e5e60e0b9d7bf63a,32,54),(0x1394c1440802cc0d0,32,59),(0x16a7f408d13302066,33,50),(0x73eefff69a4cdeea,33,55),(0x47b809ea9fd526ee4,33,59),(0x1672e2819ce46354c,35,45),(0x1c5360d3c4c225c80,35,60),(0x3ea5f2385dfe26190,36,61),(0x2baefe364ebde6c,38,47),(0x135b6a4e6de2e1d3,40,46),(0x38cc8cbc9d5ae39,40,47),(0x18ed2c7ba58ccb31f,43,43),(0x136ae11e99267d95a,43,48),(0x38f91b970db91ad87,43,53),(0x23b7f75f79c401c6e,45,45),(0xad5da47f4211b342,45,54),(0x167515c8cb2f71656,46,50),(0x4a0ac9af3a9566619,46,59),(0x47971e1ca0fe9b1f5,47,47),(0x256e641e51071521b,48,54),(0x3baae915bbc85a9dd,49,50),(0x1122c58f02679f203,50,58),(0x28c9e9d780378ee07,50,61),(0x265f295a53136837f,52,52),(0x137ac2211a2f78db0,52,57),(0x9377fd75d399cb52,53,57),(0x267d22fe89d65b28c,53,58),(0x9f24eeb4b7a964e6,54,55),(0x8dffedc3731d3316,55,58),(0x9b5402881130c86c,57,57),(0x9c489eeac6b528b5,58,58),(0x40779447f60715586,59,60)]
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
theorem conclusion : AffineWireTree.Solves t6635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6635

namespace W113Vega13.C00.N6636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x135c819582b0807d76,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053c053b0538053505320530052c040e060d1913]⟩,⟨2,0xe7fe65e6f12fa4934,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d02143c053a05390a3705340531082102111e11]⟩,⟨2,0x7df96f6eefa7476c4,0x1001010100120,[.raw 2 0x1f777df 8 0x13a02013c020404]⟩,⟨2,0x6db8331feac9f02e2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x507d8e03b6d585455,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53c053b0538053505320530052c040e060d1913012b02]⟩,⟨2,0x698853019304aa8b4,0x1001210110100,[.raw 2 0x1f775df 17 0x539052b021d02190418020e0a0d013c02]⟩,⟨2,0x15f18c3a6eb5a8c5e,0x1001010200110,[.raw 2 0x1f77fd7 17 0x13a02053c1935052d01280a210c201e0d]⟩,⟨2,0x9788f9ce0a5b8cd6c,0x1001010201110,[.raw 2 0x1f77f57 21 0x13a0203040a3c053905310f2d0620021d02130f0f]⟩,⟨2,0x60cc5444e1ae65290,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x1481dd4caf3b492ac,0x1011011200011,[.raw 2 0x1d75ff5 29 0x283c0a391e330a30052d0a2c01280a230e1902160e15020d5019012b02]⟩,⟨2,0x6ece9ad58857c220f,0x110101011021,[.raw 2 0x35ddd7d 8 0x13c020404013a02]⟩,⟨2,0x520d78713e85b9641,0x110101001112,[.raw 2 0x35ddf57 21 0x143c053a05390a3705340531082102111e11012d02]⟩,⟨2,0x490ac229d329ba700,0x1120111000,[.raw 2 0x3f5f57f 12 0x136020304013b0131012e06]⟩,⟨2,0x5a16c1432f6d16a7a,0x1010120101100,[.raw 2 0x1ddf75f 21 0x1380205360f32052e052b02210220021a040d1411]⟩,⟨2,0xf9c961236f3a072c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0x90c2c616a43c76cef,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x495857a185b644e76,0x111021000011,[.raw 2 0x357dff5 10 0x12c020138012e012b06]⟩,⟨2,0x7c6d04c005253d1fe,0x101201010011,[.raw 2 0x377ddf5 29 0xa3a0a3719320a300a2f052e0f2b1e240621121d041802133719013802]⟩,⟨2,0x2698502e78c93f1b6,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x34e8b082a0331b94a,0x110201001111,[.raw 2 0x35fdf55 25 0x143c053a05390a3705340531082102111e11013b0136012e06]⟩,⟨2,0x448c18d505521dfc,0x111021001011,[.raw 2 0x357df75 12 0x12c0203040139012e012b06]⟩,⟨2,0x1c2e6466d62ed9822,0x1110201000111,[.raw 2 0x15fdfd5 25 0x143c053a23390a37053405311e2f082102111e130136020304]⟩,⟨2,0x3e47ff6fec610f12a,0x110201001011,[.raw 2 0x35fdf75 17 0x13c020539052b021d02190418020e0a0d]⟩,⟨2,0x23d4f460b21f9ca88,0x110021000111,[.raw 2 0x35fdfd5 12 0x13102013b0136012e020308]⟩,⟨2,0x1588f1770532160,0x101021010011,[.raw 2 0x377ddf5 21 0x5360f32052e052b02210220021a040d1411013802]⟩,⟨2,0x44e57470ca725ff5b,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x4d57b26b842ecef42,0x1002010110001,[.raw 2 0x1ff75fd 8 0x12d020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6636.length) := [(0x5bc2cc289e4f97e90,3,13),(0x7576865afdab930,3,40),(0x2d986d06900f22a6e,10,38),(0x6cddc34a518e9a91a,10,40),(0x12ff05df1683ae9931,13,47),(0xf4cb63bdb062f1a1e,13,55),(0x1a6a7ce3ed3dbf8866,13,59),(0x3f08b2f6dd91ccc4e,13,60),(0x208fb40a279b76aac,14,14),(0x33e11c26447c16f3b0,14,49),(0x6b3d5e194428a99c,14,57),(0x509a2926da617537f0,14,60),(0x59cdc8c1860836660,15,47),(0x634108323a8a2b018,15,55),(0x8c15cead57073b426,16,55),(0x21662634a53da3330f,17,47),(0xf66938b312e2b8480,18,32),(0x132a9a6f24f86a2e3a,18,45),(0x18bf4e150c74ad4d8,20,24),(0xec2e99839d5147c58,21,54),(0xedab2981484261f48,21,58),(0x1f277760c02ee64fee,22,46),(0x1afc40e6cc4ef0e7a,24,48),(0x3746df874084f640c4,24,56),(0x15aa52334777706da,24,57),(0x18ee3512d168c60434,24,59),(0x2c5bc9d1d10f10152c,24,60),(0x2198480d4ff58123a2,25,47),(0x18b3e74c129d5b11d4,25,55),(0x7373a343d5f065902,25,58),(0x165c40707687127192,26,47),(0x132a9a6f24f86a2e3a,28,54),(0x13078f60eb307fc24,29,29),(0x59f894456bbb3bc6c,29,32),(0x58b43f293fc222841e,29,46),(0x18fd0bf1fe2411d290,29,48),(0x4754547ffd58cb0f0,29,50),(0xb64082285875bf0f8,29,54),(0x19051fbd7ed959d5f0,29,60),(0x13a54eebf79d146f88,32,32),(0xa135ba7eeb1b50ca,32,42),(0x4e3be2cf916167208,32,48),(0x1e470fe9d9d277c468,32,53),(0x1d6ea96a2add512f32,32,54),(0x9be92e870c3f6dcc8,32,57),(0x66d77b2730fe48728,32,59),(0xb908b515f36008300,33,50),(0x3ec9061e980ec0996e,33,59),(0x449c6fe448f89b5c96,33,60),(0x3c511a0c012c83ab6,38,46),(0x794c3faeb1b713f4,39,46),(0x10ab76059f032d2a6,39,58),(0x766c6784c21ca3cc,40,45),(0x1b4d7bde788017506,40,46),(0x1a59481066bdc2e08,41,55),(0x400fd08e83b496d7a,42,58),(0x100574e3e8e6512966,43,43),(0x7ee1daed580c56eae,43,57),(0xb0c48a9bfba49e06b,45,45),(0x129981a6aee3b16005,47,47),(0x210d44c67a5fc72249,48,54),(0x12fe3a42dece4801df,50,50),(0x542784176d728bc7b,52,52),(0x37955f7be1c6548323,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6636

namespace W113Vega13.C00.N6638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1192f701273c,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013302]⟩,⟨2,0x1a2ff61f74ca,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020135020204]⟩,⟨2,0x11f2fa95556,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013501310130020a08]⟩,⟨2,0x16cdae2310a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x659069a5e54,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xdc77507acc8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x101a052a94fc,0x1001120111000,[.raw 2 0x1f5f57f 10 0x136020c020306013102]⟩,⟨2,0x336d22a4ef6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xabc9d55aae,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8be1df289d2,0x110101020110,[.raw 2 0x35ddfd7 10 0x137020204012d020304]⟩,⟨2,0x39b1ae14f2a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x49382459064,0x110101010120,[.raw 2 0x35ddddf 10 0x1370202040135020304]⟩,⟨2,0x7e95ba23434,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370203020206]⟩,⟨2,0x74ad44416a0,0x1001010120110,[.raw 2 0x1f777d7 10 0x133012e012b06013802]⟩,⟨2,0x453927211e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x4822542f68,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6638.length) := [(0x5d61ca9e6e3c,3,16),(0x24f1d36e9238,3,22),(0x50e90399b370,3,24),(0x91c55c776088,3,47),(0x8d48044ffc02,3,55),(0x1e1e5e41c7598,3,56),(0x36b565899f44,12,13),(0x53fd90a25968,12,22),(0x71d3fc1a30dc,12,24),(0x2856f88b6218,12,33),(0x9175dc3f0ac8,12,47),(0xabcdab76ca8,12,56),(0x206a05d78a4a,13,53),(0x124f2ea21b4c,14,14),(0x1e4b8cba54,14,36),(0x34c116ba9260,14,50),(0x2701266412f4,14,53),(0xd7e1d47644c,15,43),(0x2edc9106d29e,15,56),(0x7111fec2642,16,47),(0x4d6d0ce4f7c,17,45),(0x15b28b9135b8,18,55),(0x59c800f074d2,20,55),(0x3d4ab24d018,21,32),(0xe9119dbe9d6,21,45),(0x11255ce6474e,21,52),(0x3713cc6e9bc,22,39),(0x2698c27059fa,22,50),(0x27755ae0de4e,23,45),(0x1d7d3ff64590,24,24),(0x4af9abcd2e2,24,39),(0x18aa9c888ba0,24,47),(0x319eec67cb9c,24,50),(0x6e0ccf18f6f6,24,53),(0x489e22d52dd0,24,55),(0x85ba4c3bf876,24,56),(0xd7e1d47644c,25,43),(0x215f02605a18,25,45),(0x32fd6a4872be,26,43),(0x12959e4809f4,26,53),(0x2b9ecc3b0f92,29,48),(0x187851ca553a,29,50),(0x1d75edc98f6c,31,45),(0x404040d96320,31,55),(0xe00af009dbc,32,32),(0xb4cdacb60c18,32,36),(0x35a952f0eda4,32,43),(0x1e6a58f5cfd6,32,45),(0x441e608d00dc,32,48),(0x6b238e2e9c72,32,52),(0x84eebe9bdd18,32,53),(0x1e6eea83ff78,33,35),(0x27ff3ad08a,33,38),(0xefa9c278396,33,45),(0x5e2b8d6beec,35,43),(0xc2a528685c50,36,51),(0xf6d431d140a,36,52),(0x93e5e9699430,36,55),(0x1c9239a07296,43,43),(0x56c923b134c7,43,47),(0xe8c65dbc7e3,43,48),(0x314eefd4cd34,45,48),(0x338b8c0ee7,45,49),(0x4e8d8803aa39,45,50),(0x232824d5e458,46,52),(0x6008cc056812,46,53),(0x23559f9cbf4a,47,47),(0x4ed3164a814c,47,48),(0xb44fd1da2bba,47,55),(0x70cce507d8a7,48,55),(0x8fbf9c8c1e05,49,52),(0xd53dbf611b60,50,55),(0x4e39e4d2b3c1,50,56),(0xbba12bf5c2a0,55,56),(0x7735f7004ead,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6638

namespace W113Vega13.C00.N6640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6202dc6ec798e2,0x1001010121000,[.raw 2 0x1f7777f 21 0x13902053705340a2d052b0a2406210215020e0f11]⟩,⟨2,0x5added0d9f0a828,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201370203020006]⟩,⟨2,0x1d0fcfe029a5ea,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390202040137020004]⟩,⟨2,0x1ea9c4d66f55030,0x1001120111000,[.raw 2 0x1f5f57f 28 0x19139193201280196241c1d2618081714140a12081001d715013102]⟩,⟨2,0x8221102bfd490,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x3d9985d09e88cb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2cc6a081d19a320,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040137020004]⟩,⟨2,0x48617160e2cae78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x158612d2b1d3530,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370203020006013802]⟩,⟨2,0xa2a2636e373e42,0x110101010021,[.raw 2 0x35dddfd 10 0x1370200040138020304]⟩,⟨2,0x9ec05adf79c236,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x161d64532a4834e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201390224020206]⟩,⟨2,0x1e6188060e9cf4,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x130020131022204]⟩,⟨2,0x949b476042310c,0x110101020111,[.raw 2 0x35ddfd5 21 0x53705340a2d052b0a2406210215020e0f11013902]⟩,⟨2,0x3e9116846ed886,0x110021000111,[.raw 2 0x35fdfd5 28 0x13102019139193201280196241c1d2618081714140a12081001d715]⟩,⟨2,0x3d2ac0d418c9d6,0x110121000111,[.raw 2 0x35ddfd5 24 0x19364131192e032a50241421141f101b0a0f01b413013902]⟩,⟨2,0x870c3111bdfd8a,0x112101000111,[.raw 2 0x35ddfd5 8 0x134020004013902]⟩,⟨2,0x327cd1f0b7f5fa,0x1110021000111,[.raw 2 0x15fdfd5 10 0x131020c040136020304]⟩,⟨2,0x6b81655a899506,0x1110021001111,[.raw 2 0x15fdf55 10 0x131020c020306013602]⟩,⟨2,0x2bdf93a35c364a,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6640.length) := [(0x2da626ba1aff450,0,32),(0x2f74a5773e8954,3,31),(0x16f25c6190a7a88,10,23),(0xeabf61a41f94be,10,40),(0xf3cbf82886f1920,12,17),(0x6f38c0a3e396204,12,18),(0x1fcb866051243ce0,12,22),(0x229ba4da6f3f2a8,12,32),(0x12679a7097e0dc08,12,33),(0x7d17f37040bf61a,12,43),(0x1c32c5ebf2ec483c,12,47),(0x1ecb4b80d009d4f0,12,57),(0x2f3f25029e2be10,14,36),(0x236f28a71d42a6,14,40),(0x14e74f882f2e02e,14,49),(0x361fe1fc2cbf45e,14,50),(0x3c749cb6de5149a,14,53),(0x17b3c76c28b5a50,14,54),(0x773f35632f4f96,14,55),(0xbcfa5f61613bf4,16,22),(0x3c254d01d8dec1e,17,43),(0xc8ec62d13ad77c,18,32),(0x1dd6277c631120,18,33),(0x6e9ab6b60a71892,18,55),(0xd8f19a74c64aa10,18,57),(0x2e0bb69511ad9bc,21,45),(0x2173bd7d3ec9230,21,52),(0x12245b3df513f5c,22,32),(0x9ae2eb242c85368,22,35),(0x5edc58e3a1aefb0,22,36),(0x5c5855e67a2d81e,22,43),(0x59025f9cacd3b22,22,48),(0x74f0619b0151212,22,56),(0x551b172d35becc8,22,57),(0xde5124a1cc84e60,24,32),(0x70ef0b3d3050720,24,35),(0x28dad2be63bed140,24,36),(0x43c26dc010e736,24,40),(0x2505f77b238d1a06,24,53),(0x6381ea4baf8ea60,24,55),(0xbbbdd598f2a56e2,24,57),(0x898acb810345628,28,36),(0x105a6ff9edb8a1c,28,46),(0x9a3e2f9b6e547c,29,29),(0x88aa40e41ab92ea,29,45),(0x47fff72d68554fe,29,48),(0x213e5f838f13fc0,29,50),(0x24e82f0e55021e,32,42),(0x2c62f5a3c4d786a,32,43),(0x55ba7cd579254a0,32,53),(0x14fa5c138468a224,33,36),(0x5d88eeb6cab062,33,40),(0x19b1765be83e3192,35,45),(0x29f1a5188daf74,40,45),(0x5dfb7ea44fd605,42,45),(0x6e8069c660784d1,43,43),(0x29665aaea4fba99,43,56),(0x3191c2e24579ba,45,45),(0xc34ec8adee8a373,45,50),(0xed6b24ec43e7808,45,52),(0xd862172c7c5267a,45,53),(0x1223e1177864b26,45,55),(0x47cecbbe487e98f,47,47),(0x3152131f10aec16,48,48),(0x71c4615b06846bd,48,55),(0xf56d359838f9821,48,57),(0x1be8f020332aed18,49,52),(0x2768e710558f043,52,53),(0x1cf6f20a654ae48d,52,55),(0x2d6e2f7bb328461,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x724513fe9d2f12c,![1,1,-1,1,3,-4,-1,2,0,-1,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t6640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6640

namespace W113Vega13.C00.N6642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa6b7ef200fcdfc91e99bcdf,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370203020006013802]⟩,⟨2,0x2dce54de5bb80c3d8a1d9db5,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201370203020006]⟩,⟨2,0xe103d97c1d3fcf3099e0737,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040137020004]⟩,⟨2,0x17272ba0a5626914c26268c4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1e34aa6c47634adf728d2dad,0x110101010021,[.raw 2 0x35dddfd 10 0x1370200040138020304]⟩,⟨2,0x711b117becdf4bf3dc57808,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x2ba5bcf73ac4462abf941056,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfb5dba13c9422f9e7d16b6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18ac983d99a065b7d5538028,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x473fce8244d12fdf050c466,0x1001120111000,[.raw 2 0x1f5f57f 10 0x136020c020306013102]⟩,⟨2,0xa9e39c41a8b3d50dff97216,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d020304013a0138013706]⟩,⟨2,0x2106586319011c2aad5f88e,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x136020c040131020304]⟩,⟨2,0x576ce3ba6be0736ccfa966f,0x110201000111,[.raw 2 0x35fdfd5 10 0x139020136020c020306]⟩,⟨2,0x23a21c0288654c631ec289f,0x1110201000111,[.raw 2 0x15fdfd5 10 0x139020c040136020304]⟩,⟨2,0xb76ad67a7aaa9e6c326f853,0x110021000111,[.raw 2 0x35fdfd5 10 0x131020136020c020306]⟩,⟨2,0x3a9d32dd27b5d3a9cbd8749,0x1110021000111,[.raw 2 0x15fdfd5 10 0x131020c040136020304]⟩,⟨2,0x44b0eaa3dad988cab7d2d1e,0x1110021001111,[.raw 2 0x15fdf55 10 0x131020c020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6642.length) := [(0x56b8d41e9a79f585029bbb7e,3,12),(0x108d215aee8ce6b125fe70c0,3,18),(0x32007e82a15642893b7f567,3,38),(0x17992be247eb79f43f26616,3,40),(0x7a08be9502a8880b95eb7706,3,47),(0x686c9f26b44d066fcbd1a857,3,48),(0x66e86ac68495d2b3f1597348,10,31),(0xdf52a47254c864de9e4a1e68,10,36),(0x1196be89665e966b1a1ff0e2,10,40),(0x5beddd6e0b33c9bf80845aa2,10,48),(0x8c9d3a6a4ccabf14e9c798b0,10,50),(0xd72abf916538ed420327a564,12,22),(0x2a8bdcd367ce623f21cd5582,12,24),(0x3602d427fb7d437b445ff3c4,12,33),(0x67e8cc91d3841e58c38a2e42,12,43),(0x254f722b6bc380165d436c7c3,12,47),(0xaa93ce4920b6346312ec649b,12,52),(0x212c3f09811e6559c2eba2a1,12,55),(0x4c43bde92c2edcddcbe1b050,14,50),(0x3aa8c4d7e3fea3ac96feb48,18,32),(0xcbf12d739c30e6014777588,18,55),(0x30128362391b897a294cff28,22,35),(0x3ccf47f3762fc2420bdbcf5c,22,36),(0xb72becacb4246f7598caa6,22,38),(0x1b71678e7ccd84620a4e8fe,22,39),(0x6f2fd5445b0418fe9a3e318,22,49),(0xfc99ed6368c6bb5a7f4c7c8,22,50),(0x1818b7bc189b14c547791df4,24,32),(0xd41f11252a356a86880dc610,24,35),(0xde941d2c88b63460bef2d880,24,36),(0x6f7a9d8388c8bf720391942,24,40),(0x9bab75bb9230fbd25e02aae,24,48),(0xa0511ef199ba9ac29e2f7d1a,24,53),(0x5a1e5878b06fc27c0f2bb4f4,24,55),(0x8afe37ff2ebdf9f79664516,24,57),(0x5598c2083ec22d31aa9f6e0c,29,45),(0x17fe7156360942ee868a196e,29,46),(0x19b94d5338813273ded7b50c,29,49),(0x317669ceb9d183f6409eaa5e,29,50),(0x587d5fb67b0f398c38382380,29,55),(0x2da7ce40e5e70c19667c7c9c,32,36),(0x2fb441afd6937ed0a86978,32,40),(0x8d7a0a15293376ead40b01e4,32,43),(0x9794dfd23d368931cc49b5a4,32,53),(0x1fbae6365ba066de0e5aad84,32,57),(0x1a381c92a2e460142755a02,33,40),(0x153c04fe39ca6ead4fa0436c,36,43),(0x4667df3fbc32e1fba6ec70f8,36,47),(0xb706ce657e16fe47b3f9f800,36,52),(0xdca27aad4d969302b02c9a1c,36,58),(0x322d7926632079f9219aef9,40,45),(0x6eba35a61516365d8a44577,40,46),(0x2ae609dede6e71c37f3c064,40,47),(0x156801be94b22532648f120,40,55),(0x2bd4745d36f7b884937e81c,40,58),(0x2c6bbe5a364927d0e72efd41,43,48),(0x1a3d54d3ca58cee46876fc0,43,57),(0x3cd3744441106b3ebd1ca846,45,48),(0xd0e350757cefd462d3a43089,45,53),(0x8a8d4e5fb84d93b16f88b302,45,57),(0x31cd59e5c6d52f4bf08e0bac,47,50),(0x9d51b736ccda82eafd0c5509,48,55),(0x77cc684cf62cf778f4a6ab59,49,57),(0x2ba4d0e6ebae6eb106c7145e,50,55),(0x121cbd02236852a262a1b898,52,55),(0xa810e9625e30e3a9c45cee8d,53,56),(0xd3d39643bc11d692c1783c6c,55,57),(0xafad7cd94d743ee96193be13,55,58),(0xbe88fcba2e26d87cf0ae36e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x243ab2fce35830f45e199970,![2,2,-1,1,2,-4,-2,2,1,-2,-1,1,1]),(0x7a8ff65cd60d1c6a659a880,![4,-1,2,0,0,-1,-1,1,-2,-2,0,4,-1]),(0xc2fdd8a5b45c31ab17b8f08,![3,0,-4,2,4,-1,1,-2,0,0,-3,0,0]),(0x5c11fac1982f12ab436d4,![9,13,0,40,-14,6,-11,9,-18,9,10,-10,14]),(0x26bed6c828fe65ce9b4f08,![3,-1,-29,1,-1,-40,5,34,20,13,39,2,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6642

namespace W113Vega13.C00.N6643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2c2432b44bf2,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040137020004]⟩,⟨2,0x36d3e0e31a84,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201370203020006]⟩,⟨2,0x157338c1ccfc,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205380a37042102200218020e14030f0f]⟩,⟨2,0x275853a2aa8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x1b94df4b324,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x12d02053a05370220041f0218020e0a030a0f]⟩,⟨2,0x15a9ffc102c6,0x1001120111000,[.raw 2 0x1f5f57f 23 0x193a0537052d01280a240621021d0e181e032813013102]⟩,⟨2,0xefcd80d7df6,0x1001010121101,[.raw 2 0x1f7775d 10 0x12d0203020206013702]⟩,⟨2,0x5e68bdfb16c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bb710aaa3c,0x1001210110000,[.raw 2 0x1f775ff 10 0x136020c040139020304]⟩,⟨2,0x978dc46430,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x29ad40694072,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1834336b8da2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x248a847f6878,0x110101010021,[.raw 2 0x35dddfd 10 0x1370200040138020304]⟩,⟨2,0x150d6a767b4e,0x110021000111,[.raw 2 0x35fdfd5 23 0x13102193a0537052d01280a240621021d0e181e032813]⟩,⟨2,0x5f2e7ef60a2,0x1110021000111,[.raw 2 0x15fdfd5 10 0x131020c040136020304]⟩,⟨2,0xb10dc32e408,0x1110021001111,[.raw 2 0x15fdf55 10 0x131020c020306013602]⟩,⟨2,0x2e1c7f03e662,0x110201000111,[.raw 2 0x35fdfd5 23 0x13902193a0537052d01280a240621021d0e181e032813]⟩,⟨2,0x3e121bac8e,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6643.length) := [(0x2f6814f590280,3,3),(0x756a375ee13dc,3,12),(0x42e459719c44,3,33),(0x10aa175ad73d,3,40),(0x12622526eb32e,3,46),(0x57d668435328,10,14),(0x191373e20dfc,10,23),(0x17fb6baa6fae4,10,24),(0x9c75a4b8b828,10,31),(0x27635cc31518,10,33),(0x227f72b7d743,10,40),(0x91df0ec1f35c,10,57),(0x9e9dc8364818,12,22),(0xe8b40f497f1c,12,24),(0x1676c2061040,12,32),(0x244889ef98284,12,33),(0x20c8b24184bc,12,43),(0x411eb4a474b22,12,47),(0x22a2050f5594,14,14),(0x6d848675e34,14,31),(0x406eca900f1,14,40),(0x4aeb8567172a,14,44),(0xa038a94d0d0,14,57),(0x134d6826a29d8,14,58),(0x132aefbacc32,20,45),(0x503e3fa02cc,22,22),(0x75cdb11a2b88,22,32),(0xc770da3b4e,22,33),(0x3097a5664410,22,35),(0x6c4fb1180e08,22,36),(0xc89b9f106fe,22,43),(0xca27e21beead,22,56),(0xa64e2557d612,22,58),(0x1142df386eef4,24,35),(0x2267c9eedb028,24,36),(0xe79c26bc237,24,40),(0x21025f5db1d2,24,45),(0x14206f302782,24,55),(0x104e9f32f47d8,24,58),(0xb0f29d68d4e,26,43),(0x11ec33dbb97a,28,46),(0x13e6235c10f0,29,29),(0x1e5a42696e2c,29,36),(0x7f6f400bbd6c,29,45),(0x5e27d884294e,29,46),(0x824ccd915d7e,29,55),(0x656bc82949f,32,40),(0x149a367d82642,32,43),(0x13980e8aff9a8,32,48),(0xbe3c73fe1a50,32,57),(0xfad29086e72e,32,58),(0x6d908a55fe5,33,40),(0x5444bed00410,33,43),(0x11fbda13bc0c,36,43),(0xacdb13f7404a,36,52),(0x1075bc7a33a6,40,45),(0x638b0321beb,40,47),(0xa6e4e70d147,43,43),(0x8b70b04dfe48,43,45),(0x10645920c25e,43,49),(0x2c1a435ac915b,43,56),(0x9e18abdc8185,45,48),(0x10f5e435e266,45,52),(0x1bad7b8c99cb1,45,58),(0x3011ab2e06449,48,58),(0x81ccfac3c1ea,49,57),(0x36d7fc8fa7e,51,57),(0x60398c63725e,52,55),(0x38d7ab1b83a0,54,57),(0x86a7688a8617,55,57),(0x7656d95b0fa3,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6643

namespace W113Vega13.C00.N6647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,40267,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d02053905360a3505340a240620021e02140a030f13]⟩,⟨2,5575,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040135020604]⟩,⟨2,1811,0x1001011200011,[.raw 2 0x1f75ff5 10 0x135020604012b020a04]⟩,⟨2,52800,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1fc14,0x100101010021,[.raw 2 0x37dddfd 10 0x1390224040133020304]⟩,⟨2,72607,0x100101011021,[.raw 2 0x37ddd7d 10 0x1390224020306013302]⟩,⟨2,94921,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,81460,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,95760,0x101001010021,[.raw 2 0x377ddfd 10 0x1390201330224020306]⟩,⟨2,0x268f2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,75030,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,88428,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,1242,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,41063,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040139022404]⟩,⟨2,61032,0x1002010110001,[.raw 2 0x1ff75fd 8 0x12d020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6647.length) := [(5965,0,0),(11222,0,1),(11455,0,2),(10927,0,3),(13418,0,4),(12274,0,5),(12221,0,6),(11668,0,7),(12108,0,8),(12276,0,9),(12464,0,10),(11474,0,11),(10748,0,12),(89794,0,56),(5907,1,1),(10220,1,2),(12155,1,3),(12895,1,4),(13055,1,5),(11965,1,6),(11211,1,7),(12027,1,8),(12119,1,9),(12286,1,10),(11504,1,11),(11315,1,12),(6140,2,2),(11414,2,3),(13094,2,4),(12572,2,5),(12679,2,6),(11564,2,7),(12185,2,8),(12324,2,9),(13066,2,10),(10850,2,11),(12482,2,12),(6392,3,3),(11487,3,4),(12550,3,5),(11949,3,6),(11522,3,7),(11813,3,8),(11880,3,9),(12271,3,10),(12088,3,11),(12144,3,12),(65041,3,20),(0xdd2be,3,36),(9219,3,40),(0xa17ad,3,52),(0xad354,3,53),(0x6b3de,3,55),(5480,4,4),(10340,4,5),(11405,4,6),(12843,4,7),(11828,4,8),(11534,4,9),(10705,4,10),(12810,4,11),(11683,4,12),(0x1054bc,4,36),(5580,5,5),(11450,5,6),(12422,5,7),(11628,5,8),(11567,5,9),(11084,5,10),(12783,5,11),(12382,5,12),(5983,6,6),(12212,6,7),(11903,6,8),(11815,6,9),(11785,6,10),(12051,6,11),(12498,6,12),(5840,7,7),(12035,7,8),(12220,7,9),(12531,7,10),(11369,7,11),(11668,7,12),(5980,8,8),(11837,8,9),(11778,8,10),(12102,8,11),(11811,8,12),(5915,9,9),(11611,9,10),(12084,9,11),(12164,9,12),(5694,10,10),(12264,10,11),(13020,10,12),(0xe3c47,10,31),(0xbe3d2,10,50),(5692,11,11),(11861,11,12),(6123,12,12),(0x2ad5c,14,50),(0x8a772,15,36),(0x3d663,15,55),(0x1efc2,20,54),(0x29004,22,50),(0x38562,22,56),(6709,24,28),(40009,24,29),(0xa7d66,24,36),(55341,24,48),(0x77e01,24,50),(0xf69b7,24,53),(0x26ea9,24,54),(0x30c49,24,55),(47670,28,46),(0x36953,29,32),(0x121309,29,36),(25722,29,43),(39256,29,45),(0x9b888,29,46),(30480,29,49),(0x805af,29,50),(26925,29,57),(24929,31,44),(46800,32,36),(0x72f3a,32,43),(64650,32,48),(0x2d780,32,52),(84208,32,55),(0xaaa2b,33,36),(57941,33,50),(0xea582,33,55),(0x1e2d68,36,43),(0xa4d07,36,46),(0x166919,36,50),(0x1f9b0,36,55),(0x1aace9,36,56),(15738,38,48),(21900,40,46),(0xaabd7,43,48),(0x57f7d,43,55),(0x1f167,45,45),(0xbb164,45,55),(0x96abd,45,57),(0x6c1e6,46,50),(0xb11f9,46,52),(0xa7911,46,53),(0x6a315,48,48),(65832,48,56),(0x372ac,49,55),(0x725c1,50,52),(0x1fa7b,50,54),(36576,52,56),(0x2ffae,52,57),(0x2765a,53,53),(0x14b7b3,53,54),(0x850e2,53,56),(0x2bf35,53,57),(0x37198,54,55),(0x6f3f4,55,55),(0x16784d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(336,![29,-30,38,-40,24,-22,10,14,6,6,5,-14,-3]),(0x1c0bd,![1,-1,-2,2,0,-2,0,4,0,0,2,0,-1]),(552,![24,28,29,6,-40,-33,-13,21,-6,-11,-28,23,12]),(762,![25,20,-31,-16,21,-5,-16,1,2,-2,-23,5,-40]),(810,![25,-8,-18,11,11,6,-9,1,6,-4,-23,-24,40])]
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
theorem conclusion : AffineWireTree.Solves t6647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6647

namespace W113Vega13.C00.N6648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa56d09f95c9324,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d0205360f350a340a240820021e14030a011411]⟩,⟨2,0x536b89743fba58,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020f3905370a360a3505340a32052c0525021d080d2315]⟩,⟨2,0x6962f943f72abc,0x101201010011,[.raw 2 0x377ddf5 32 0x233746352d3446322330412e0a2d642b012a50241c21341d0c1801cd1b013902]⟩,⟨2,0x5658497b9fbbac,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0xf3df00b900ab00,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x21848879cdec04,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf3905370a360a3505340a32052c0525021d080d2315012b02]⟩,⟨2,0x52862ff651373c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0xc774b11abeea30,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,0x5874715739a2a0,0x101021010011,[.raw 2 0x377ddf5 19 0x5380f32052d042102200218020d0f0f013902]⟩,⟨2,0x2b36c1d6067a70,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x34491a74e471dc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xaece54b879cb0,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020139012c012b06]⟩,⟨2,0x8f2738eaf3f20,0x2100101011001,[.raw 2 0x37ddd7d 8 0x137022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6648.length) := [(0x1ac6e71d516b738,0,24),(0x543912dee283c,3,39),(0x19f83e06dac22a0,3,48),(0x5a8d7b5e990b6c,13,54),(0x126cd2d7cd13cbc,13,55),(0xf4510b7c18e1b0,14,54),(0x118bf8e099ed548,15,36),(0x6c981e00d5cf64,18,55),(0x1f6be3e1b8da58,19,55),(0x1a4eff52a1772c,20,48),(0x506ab7d2fa914c,20,54),(0x3892c227f931e0,21,24),(0x2bd7d147cef150,21,29),(0x8a79c60dbf87e0,21,52),(0x9ad87e4229219c,22,22),(0xac2e210e3c4c40,22,24),(0x115d98ab015650,22,46),(0x1a9c47a3328984,22,52),(0x4884e6f44f6620,24,24),(0x5e5eb18b5e9f80,24,29),(0xa50e191e625da0,24,33),(0x1542c85209f50e8,24,48),(0x21d2c8ecb193728,24,53),(0x95e0cbca569e88,25,29),(0x1396fe604cde3c8,25,50),(0x169cd398ed2e538,25,55),(0x43f17378efd5190,26,36),(0x152a9d808bffdc8,26,50),(0xc4c814a27d0e6c,26,52),(0x7ea66d97dda0fc,26,53),(0x1438918c132c5d8,26,55),(0x1843307b0040a0,27,33),(0x9a0de4ab55d9d4,28,46),(0x257f53fe4d3f04,28,55),(0x121fc7fbdb58898,29,33),(0xb55cac5d4a72cc,29,46),(0xe2aecff35047f4,29,48),(0x67c3723d528fd4,29,50),(0xb0f9de8220b2a8,29,53),(0x19c40017c1ebe4,30,50),(0x204b83587ba3fc,31,33),(0xf07fe8a8589fe4,32,32),(0x10ca2f64cc428d4,32,48),(0xdb899c038ef4e0,32,52),(0x18416dddcd8b2b4,32,55),(0x1446e7ea050f6f4,32,56),(0x64228ffaf25498,32,57),(0x170908a176562d0,33,36),(0xba0daaf12563ae,33,50),(0x14113c2b29a5b6c,33,52),(0x50abda52a490a4c,33,53),(0x4deb46d37f8889c,33,55),(0x1db5298315fa8c2,33,57),(0x431116d673724d4,36,43),(0x7f3da716bd004,36,56),(0xe82521dfb8420,39,50),(0x158be20d93bee,39,56),(0xdc13cfdb1e2da,40,55),(0x889132301f2698,43,43),(0x29515c7cc5d7e10,43,47),(0x14b602ad21ee228,43,56),(0x29aeab12e331c58,45,45),(0x292242885646d5e,45,55),(0x5a746cd6eeadc72,46,53),(0x284b126ca5f298a,46,57),(0x3940a79941d9de,47,50),(0x2617a2668442110,48,52),(0x473c0597d9f1b90,48,56),(0x229a89271b7fb6,49,50),(0x2b6b74c412ad615,50,50),(0x23a9c43e7a35f3a,50,51),(0x2b107c8e0178130,50,52),(0x316fe6520d306a6,50,54),(0x8ac52a406ae0ea,52,54),(0x58de1e9561fa388,53,53),(0x1c8e3b48f569efa,53,56),(0xfd0196ec38344d,54,54),(0x69096628f46f9a,54,55),(0x54a4943154fb32a,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6648

namespace W113Vega13.C00.N6650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13e70e5c8a09d7e37e3e69ca,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x5559179aa6b8a551c99be9d6,0x101001010021,[.raw 2 0x377ddfd 10 0x1390201330224020306]⟩,⟨2,0x867fc88eeb097e13e363e8,0x1001010111002,[.raw 2 0x1f7757f 14 0x12d020304013901380133022408]⟩,⟨2,0x1265cc53d0e4001ca8f9148a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x2d0561d4a18ea002af955d04,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d020a390f38053605350a240421021e04141911]⟩,⟨2,0x23586c34f9dc614cd962380e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc9b87a33e6dc0de0aa43828,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x80e0ceeee42fe4356373b6c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4a197b85009cfacb34613e,0x1201011000011,[.raw 2 0x1f75ff5 10 0x132020c04012b020a04]⟩,⟨2,0x19b960bbfbd9017277d0d68a,0x110101011102,[.raw 2 0x35ddd5f 17 0xa38052d042102200218020d0f0d013502]⟩,⟨2,0x243c2364af16756300c747ba,0x100101010012,[.raw 2 0x37dddf7 14 0x13902240401380133012d020308]⟩,⟨2,0x2c97ab4d60039ec141a47a6,0x100101011021,[.raw 2 0x37ddd7d 10 0x1390224020306013302]⟩,⟨2,0x2e333bc4a520ce101e77820,0x1011010200110,[.raw 2 0x1d77fd7 31 0x1330228391e3805372d3505320a2d192b01285a2416200819021750034b1b]⟩,⟨2,0x13895aeed7543a37302054a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x328eed9a1539899e3ed83d0,0x1011010101102,[.raw 2 0x1d7775f 14 0x1380133012d0203080139022404]⟩,⟨2,0xaadbf3cc9a40737b0785cf6,0x100101011201,[.raw 2 0x37ddd7d 10 0x138012e012b06013302]⟩,⟨2,0x2bb1748a6be3e92b0066bda,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x86acf11d3d6bdf57e87944,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x416c58c5c0f8020b133661e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x3e19b1c46bfbcc55300460,0x1010110101120,[.raw 2 0x1dd775f 10 0x1330224020306013902]⟩,⟨2,0x136600c271e9c57a35d705a2,0x110101001112,[.raw 2 0x35ddf57 21 0xa390f38053605350a240421021e04141911012d02]⟩,⟨2,0x7c4d33c663bd4fd814f0f84,0x110101201110,[.raw 2 0x35ddf57 23 0x53905360a3505340a240620021e02140a030f13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6650.length) := [(0x4be938040437f276b5428a8,3,40),(0x1ad6bbfd1286173e3d1e2e2e,10,40),(0x45239ef336024c43b484857e,13,56),(0xbbffa2d1d15fba94f2f0aa2,14,54),(0x712abc39f3e8704ee7582c34,15,43),(0x4aaf9fa5c6e908b8eef06d02,15,50),(0x98b920d8caf45a1da97dfbb4,15,55),(0xc76efdbd2fd07fdbf32d03c0,16,36),(0x130965b04cdbb6cc7e4028a4,16,49),(0x39cde1e2a4c06da9af8f7b3e,16,54),(0xc88ec0f52b334216994c668,18,46),(0x3bde709b210de15c74c05e70,19,36),(0x49ff340b2b5b39ed20ce7f6,19,55),(0x4c0a2137ed43537f191ba78,20,20),(0x326b24aab3c683350c9db16,20,39),(0x1007e9529f24453b979c68ee,20,44),(0x9ce2bd115ab5baf7043ccf2,20,50),(0x6f1e5164ee5d4bc56d3f9c5c,20,56),(0x1898a12cd55b23266a4b1438,21,50),(0x2497d8f8c4cd8c822ebc25c,22,22),(0x89d92e12421fec28205d54b4,22,51),(0x343c9bf76d3d22bb91768e0,23,57),(0x223613cf8d51bdf1fc8805c4,24,28),(0x287bd873f9b8b166fb48d58,24,29),(0x281d97d2f125e71f5bccf68,24,39),(0x321493010215d28f646bcd22,24,48),(0xc211fdc81cfe335839880d4,24,54),(0x5c8ffeb820f9031b51df336a,24,56),(0xa733782e42bff0251813a2d4,25,45),(0x3df3ea4813cda3b9c0dac9d4,25,55),(0x56b25068247d7e6474804d4,26,53),(0x39b5c2868c84a5f74aba18e2,26,55),(0x6ea0e424b36a84f52976aa3c,27,36),(0x154c7c2b813d45cee965f944,27,56),(0x74678493be65fe753bfccac,29,29),(0x5bcaa8a7aa36cd8ef4accfe4,29,32),(0x2351ef225abdac46eb5d2,29,38),(0x133b7a63ad79df5513fb5d8bc,29,46),(0x2bc3a50697709545163c2ba,30,56),(0x14b2aa6cb52b52db3ed4712,31,39),(0x31760a36df75622e9b7ce17e,31,44),(0x4c92338c35a9deef65e6d6e0,32,32),(0x1a7adf2facac5588ce923c0,32,42),(0x2419ac1c4d5625f9f86d8230,32,43),(0x5cae4d85f9cb72ca947067f8,32,48),(0x10c2773bb560c66c7f8cff8d6,32,53),(0x4144e4839f16eb07fcb55606,33,50),(0x1e84bd618d2b4471fbdabf84,33,52),(0xa6739072683381acf26460ca,33,55),(0xdd2c62b386b7c82ec9687a4e,33,56),(0x14a931b1c95506e9fe344a82,36,38),(0x60cb9f17e77e3bddca40a24,36,39),(0x2052ba87c68528a4032753a,36,41),(0x9db216e0b9339cc9c6141ca,36,42),(0x80744f7b67c5f0b9875b9ef,38,56),(0x13c101c1bbb959315e4c44ec,39,46),(0x8e9246528ef825987be36b9,39,51),(0x30ff1d3886078c0c2f821c9,39,52),(0xdb39660ab1b642580a5d0b,40,45),(0x6ff76a4eeab51c1d2be96cc,40,46),(0x4affc16d1a2320d806caf8e,41,43),(0x25c08c3980e5fd64dd38732,41,55),(0x1335c9e63adc63202681f38,41,57),(0x235603eaf17246f9729441b,42,46),(0x3eb00584b828308552dc8389,46,50),(0xd94c12ffdd5f1d7eff48e26e,46,53),(0x4d5c4b2e4b24fe69e751b25,47,47),(0x6487b8756c870714c32e7c6d,48,57),(0x11865be2aa1f0a3b9227fe12,50,54),(0x3f0482ccfeaa7251eba122a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t6650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6650

namespace W113Vega13.C00.N6651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe0ff5c70fdf9da4864,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d020f3805360f350a340a240821021e14032311]⟩,⟨2,0xc0d5caa7516f5765a,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d0205360f350a340a240820021e14030a011411]⟩,⟨2,0xd988b940c2fb3f46dc,0x101201010011,[.raw 2 0x377ddf5 31 0x5380a3505340f320530052f0a2e0f2b0a2404210a1d04180213281b013902]⟩,⟨2,0x769125815cdc80cd56,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x640ebeeb3e742b53a6,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020f3905370a360a3505340a32052c0525021d080d2315]⟩,⟨2,0x202387754c1519339e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020139012c012b06]⟩,⟨2,0xa2935f8bb0d3c28e8,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf3905370a360a3505340a32052c0525021d080d2315012b02]⟩,⟨2,0x81d74a749c7bd5ec98,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0xe0fb12bdaa8c33c86,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3022b805df25546b12,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133012e06]⟩,⟨2,0x4b78e6d408bcf9d448,0x110101011102,[.raw 2 0x35ddd5f 17 0xa38052d042102200218020d0f0d013502]⟩,⟨2,0x28c8d22a869632ffd6,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020139012c012b06]⟩,⟨2,0x28e58967022ba0d4a6,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x76e7d391d362e4334,0x100101011201,[.raw 2 0x37ddd7d 10 0x138012e012b06013302]⟩,⟨2,0x67949dd00ac21c89ac,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,0x47c635c70230542f18,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x412cf7271271e5d53e,0x1001010110210,[.raw 2 0x1f775f7 10 0x133012e012b06013802]⟩,⟨2,0x6e6cc5cd4cc11954e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2aeda99065d7d2a4a2,0x110101001112,[.raw 2 0x35ddf57 21 0xf3805360f350a340a240821021e14032311012d02]⟩,⟨2,0x72fcb55eabe81083dc,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13902012e012c012b06]⟩,⟨2,0x129746555eeabc42b6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x374bf173a0f70e07ac,0x110101001201,[.raw 2 0x35ddf7d 10 0x138020133012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6651.length) := [(0x8207394a6ec3ba688e,13,54),(0x20fc6964fe642b2fb74,13,55),(0xc799ee53102741f20a,13,56),(0x679c66010a1dcb754a,14,53),(0xfeae1e26c5c6ebf7d4,15,36),(0x8bfd7fb5b8da2f4e12,15,43),(0x5c361c96976c7da4b2,15,57),(0x87aacf75ded5a6b98,16,33),(0x3fee9b1ee814cfb11c,16,43),(0xc87365432f685fb226,16,54),(0xd649a0c3cbad0e8654,17,43),(0x1a009cf67e89b03b266,18,46),(0x143d82322cc7860bfc4,19,43),(0x37797f91eb5c17d23e,19,55),(0x2efead448a1d44dd2c,20,22),(0x507cbf5b322fb674a8,20,24),(0x2c75faab1fea36aea0,20,33),(0x2eac921186fe9a1d34,21,29),(0xec81d290981205a664,21,50),(0x9e5adac00dbd7679ce,21,52),(0x9f608cc030b53686dc,22,24),(0x4e919f73e1fde9b598,22,29),(0x21531f9ab55ec4216e,22,46),(0x5959321e761bcca652,22,50),(0xb41d464ce2b7c6b250,22,52),(0x2ae1f7fb50fbcee3b0,23,29),(0x74d10bbdf18fd83490,24,33),(0x1c7c9b866cf0cc5959e,24,48),(0x4b33d31c22bbbefb3a,24,54),(0x639dd612cb741996f8,24,56),(0xee77fc95612106162c,24,57),(0x42e980f5e993392da8,25,29),(0x1067e39b37ab0d81984,25,45),(0xdca632e0d5fdf7d8b0,25,52),(0x138f7fd658081fa5bcc,25,53),(0xc82e1f6f6c132c00c4,25,55),(0x949d02bd1794d7898c,26,29),(0x3b35c4bcc5d8968152,26,52),(0x316f98b6a7e6699d8ea,26,53),(0x2be7e382f0fb7677768,26,55),(0x19c27fab9b6c4d5c56,28,50),(0x5b0557f9aea1250010,29,29),(0x13366671156623f7f84,29,46),(0x204ca261cee09f3df8a,29,48),(0x893feda721baf3e7d0,29,50),(0x9b1563acbdb8d707a8,30,50),(0x5369be5e61404341f0,31,56),(0x8cb428cb34608e810,32,32),(0x7ee43d2a15d2649da,32,38),(0x457aac216c2e1727404,32,45),(0x36981efdc8991e67f3c,32,48),(0x14f39df1cf74971908c,33,50),(0x1e82b68f0a227fd863e,33,52),(0x23268662a4856b4b2a4,33,55),(0x29bf23f4d2ca9462cc2,33,56),(0x7f475c9468c7208fe,35,38),(0x2fa59e001d3620bc16,39,46),(0x1b78af79088229a232,39,50),(0x3b1d0bb0de23d584d,39,51),(0x2a5f3c524924a6745,39,52),(0x4532ae9ae3de6f597,39,55),(0x10e13d3b1f4b01fc2a,41,55),(0xc1c3bcdd0147b8f8a,42,50),(0x2768995602a40d6274f,45,45),(0x6daf639fe22986c23d7,46,53),(0x4ffeab6ab0d37f75bd,47,47),(0x14b0011db892a7f32d4,48,51),(0x7200236665ecf37aed,50,50),(0xfdc4d8aeed3de40e83,52,52),(0x144ff2e1bed7ba4b2a6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t6651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6651

namespace W113Vega13.C00.N6655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x836964bd2a4572060,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x46cb62b53b13d9590,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3f7cb520cca5ac40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x131eb502fd882efb0,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x236f1ba12080dc480,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d0205380a370a3619350530052b012706210c20021f021d0a032319]⟩,⟨2,0x5b13ec113b25b8590,0x101001010021,[.raw 2 0x377ddfd 10 0x138020137020c020306]⟩,⟨2,0x3419aa7d3248dada0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1b3859d1dec5e5e10,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x380b6050950250c0,0x100101011021,[.raw 2 0x37ddd7d 10 0x1380224020306013302]⟩,⟨2,0x25c74d0f19f0470b0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x21ddb37664fe21520,0x1011010100120,[.raw 2 0x1d777df 10 0x1330201380224020306]⟩,⟨2,0x13cd6421b0d6615c0,0x110101201110,[.raw 2 0x35ddf57 29 0x5380a370a3619350530052b012706210c20021f021d0a032319012d02]⟩,⟨2,0x32d4684329298b030,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040138022404]⟩,⟨2,0x10a1e3b4aaeb9f310,0x112101001110,[.raw 2 0x35ddf57 8 0x134020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6655.length) := [(0x293f7f140d2f90a0,0,39),(0x9243958f83abda280,3,28),(0xd644e61cd3eea60,3,40),(0x1af3e16aaa80e19350,10,50),(0x5800a0964e4dfc8c0,12,54),(0x4afafa907b0ce5b110,12,56),(0x147bbb873391c9f9e0,14,36),(0xb0409ee6d73b16510,14,50),(0x17a904a8951df1d680,15,36),(0x19030f44ea04dc240,15,53),(0x31738ea6df3e9ffc2,15,58),(0x4b5b7009f59ac7726,16,58),(0x177e3d8aa838b4a80,17,53),(0x46b54f5c3fe96740,18,36),(0x9522291f530ff0d90,20,54),(0x8aece56e2d3c92b0,21,50),(0x1ca3ca61b988bb250,21,52),(0x2a7c2b9e546de1578,21,53),(0xa458fc641fb3374c0,22,36),(0x54e1580ccc8bef810,22,53),(0xc9b0b2863d7e7af70,22,55),(0x29ad0e5ed3fd9f2f8,23,53),(0x1e660bcaf3106320,24,29),(0x82b7d3e0d27086380,24,52),(0x2ffe1c2ead37593d70,24,53),(0xaa2e6a264013106f0,24,54),(0x277a178448b47e470,25,53),(0x9d8d09c62d09770,28,40),(0x1fe106a675730b8ce0,29,36),(0x1ce325170e8b02820,29,43),(0xcce29364d0100be40,29,50),(0x1185cce9aed6f75b70,29,57),(0x61e10e69871b0a05c,31,58),(0x7a7642b47293a68c0,32,32),(0x3d566c2f9dca67d8,35,53),(0x1b3944f6142e532c0,36,40),(0x1652ad2b9c165db70,36,42),(0x2615737289e9671990,36,43),(0x14d5e79a52869e6bb0,36,45),(0x1c91d9aa69f5fdc76c,36,58),(0x21377a9892fa66e8,38,48),(0xa889ade1ac9fc3b0,38,53),(0x13057117707cb96bb,38,58),(0x34be032914471a8,39,48),(0x4b469c4271e02518,39,54),(0xac86237272e7a9a8,40,48),(0x16dc372efd4083bf8,40,57),(0x281ddd030e0c37520,40,58),(0x2da0ca72094f1d700,43,43),(0xd7550bed7e022fe58,43,48),(0x1fc6fe7b2ab6434680,43,54),(0x371efb00101ea6070,44,50),(0xed6d75e1e455dde18,45,45),(0xa73c8ab43a6993014,45,53),(0x1894576cd88a4f7030,45,56),(0xcfa961178907e2748,45,57),(0x101c31adfb511384e2,46,58),(0x1ccc0376cf0c281f20,47,54),(0x13fd516940f8466cc0,47,56),(0x198b41820d5d95db70,48,48),(0x3f3302399934b93b8,48,51),(0x149ed48bbe20bfea18,48,52),(0x228c5c84f206de9cb0,48,53),(0x12c4862444ce2271d7,49,58),(0x8391bda24fbcbf6b8,50,52),(0x29081c5dcbbd5bdae0,50,55),(0x47ee38c84b3ae0350,50,57),(0x1383ab0a28bbf010b0,52,54),(0x1560c62e899f8e99f8,52,55),(0x172f46a85f14bf60a0,52,57),(0x122ebde13fbb907498,53,53),(0x44b3e4b8feff1ab6e0,53,54),(0x4aaedd9a2ffc4fb08,54,54),(0x1c546e384f9ddaa4b8,54,58),(0x68bd109d82c214708,55,55),(0x51fa4d7d730ce0b41,55,58),(0x2aec5c09675d673b3a,57,58),(0x4c6eae3fffb5dfab7,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6655

namespace W113Vega13.C00.N6656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,88425,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2b7f9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x35f4f,0x101001010021,[.raw 2 0x377ddfd 10 0x138020137020c020306]⟩,⟨2,45871,0x100101010021,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,64278,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d02053a053705361e35053401270a210c2014032313]⟩,⟨2,12940,0x100101011021,[.raw 2 0x37ddd7d 10 0x1380224020306013302]⟩,⟨2,0x1bcbd,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x18c7a,0x1011010200110,[.raw 2 0x1d77fd7 10 0x13302013a0203020006]⟩,⟨2,29102,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040138022404]⟩,⟨2,19689,0x1001010200111,[.raw 2 0x1f77fd5 12 0x135020204013a020a020306]⟩,⟨2,53562,0x1011010200111,[.raw 2 0x1d77fd5 23 0x537053605341933232d012a0a210c163c11013a020304]⟩,⟨2,13080,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,25618,0x112101000110,[.raw 2 0x35ddfd7 8 0x13402012d020304]⟩,⟨2,32908,0x112101001110,[.raw 2 0x35ddf57 8 0x134020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6656.length) := [(4262,0,0),(7809,0,1),(8481,0,2),(8482,0,3),(8390,0,4),(6988,0,5),(7813,0,6),(8664,0,7),(8596,0,8),(7760,0,9),(8368,0,10),(7947,0,11),(6949,0,12),(13410,0,38),(4013,1,1),(7602,1,2),(7665,1,3),(7808,1,4),(8477,1,5),(7899,1,6),(7497,1,7),(8116,1,8),(7611,1,9),(7859,1,10),(8085,1,11),(8498,1,12),(3544,2,2),(8250,2,3),(7886,2,4),(8907,2,5),(7839,2,6),(7683,2,7),(7777,2,8),(7674,2,9),(8214,2,10),(7627,2,11),(8612,2,12),(4383,3,3),(8288,3,4),(7263,3,5),(8116,3,6),(8625,3,7),(7976,3,8),(8489,3,9),(8429,3,10),(7662,3,11),(7074,3,12),(0x1b0b67,3,24),(0xb45d3,3,50),(0x10206e,3,52),(4529,4,4),(6999,4,5),(7421,4,6),(7963,4,7),(8093,4,8),(8057,4,9),(8014,4,10),(8511,4,11),(7822,4,12),(4030,5,5),(8502,5,6),(8274,5,7),(7913,5,8),(8054,5,9),(7593,5,10),(7808,5,11),(7665,5,12),(4204,6,6),(7874,6,7),(7829,6,8),(8185,6,9),(8084,6,10),(7578,6,11),(7967,6,12),(4107,7,7),(8369,7,8),(7502,7,9),(8535,7,10),(7576,7,11),(7765,7,12),(3349,8,8),(8828,8,9),(7813,8,10),(7521,8,11),(8129,8,12),(3845,9,9),(8340,9,10),(8189,9,11),(7812,9,12),(4112,10,10),(7578,10,11),(7340,10,12),(0x7eff7,10,24),(88290,10,50),(62406,10,52),(4201,11,11),(8559,11,12),(4064,12,12),(0x109cc4,12,56),(0x3645e,12,57),(76838,14,36),(0x31eae,16,54),(79596,18,54),(1879,19,54),(27975,20,22),(78239,20,53),(0x93202,22,36),(58939,22,53),(0x6563a,24,34),(0x3390a,24,35),(0xb078e,24,36),(0x90506,24,45),(0xa4f06,24,48),(0xea305,24,53),(0xa01f1,24,54),(0x2f546,24,57),(0xa5c71,24,58),(0x6bf20,25,54),(37684,26,54),(0x49cf3,27,36),(1931,29,38),(0x29ab3,29,43),(0x30111,29,54),(0xc57fe,29,57),(0x440d2,29,58),(11796,31,31),(0x32a11,32,36),(0x917c4,34,54),(79051,36,40),(0x1e66de,36,43),(0x1c0b89,36,45),(0x18a730,36,50),(0x16ffad,36,52),(0xd38b8,36,54),(2137,38,52),(7409,40,43),(57296,40,57),(0x2e917,43,45),(0x7ca0b,43,48),(0xdfc66,43,54),(0x140193,43,58),(0x2a5ca,45,45),(0x2dbc5,45,48),(0x18d8f3,45,56),(0x730bd,45,57),(0x68d01,45,58),(21202,46,52),(0xd4fb1,47,54),(0x20506,47,56),(0x35e0a,48,48),(0x29e1a,48,51),(8380,48,52),(0x9ab97,48,53),(0xe0cc8,48,54),(0xeda47,48,58),(0x499f4,50,57),(0xa5642,51,53),(0xd8be7,52,55),(0xa58a3,52,57),(5825,52,58),(0x248d3,53,53),(0x46b89,53,54),(0x7e153,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(221,![1,3,-8,-9,40,-27,-25,-15,-1,-1,-13,32,16]),(371,![39,-19,-2,40,25,-27,-6,23,8,7,25,-10,-31]),(1664,![22,-16,-40,14,4,33,-7,-19,-4,-9,11,-7,27]),(1123,![25,7,12,-20,-5,5,-27,26,-1,-40,-7,-9,5]),(1102,![13,8,-2,-6,1,-1,-3,11,-40,27,-8,-11,7])]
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
theorem conclusion : AffineWireTree.Solves t6656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6656

namespace W113Vega13.C00.N6657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8bfceb8,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02053905380a37053619350532053001270a210c200a032317]⟩,⟨2,0x9366267,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x131fd74,0x201001010011,[.raw 2 0x3f7ddf5 8 0x138020139020704]⟩,⟨2,0xb9313a6,0x101001010021,[.raw 2 0x377ddfd 10 0x138020137020c020306]⟩,⟨2,0x1dc4f7b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4b7be18,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040138022404]⟩,⟨2,0x880b2d,0x100101010021,[.raw 2 0x37dddfd 10 0x1380224040133020304]⟩,⟨2,0x7dbeb91,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2c325b8,0x100101011021,[.raw 2 0x37ddd7d 10 0x1380224020306013302]⟩,⟨2,0x3427343,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x2b7eca4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x27892b,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x50274ab,0x112101001110,[.raw 2 0x35ddf57 8 0x134020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6657.length) := [(0x5d051,0,0),(0xba00c,0,1),(0xb9f93,0,2),(0xba289,0,3),(0xba0d1,0,4),(0xb9d19,0,5),(0xb9d47,0,6),(0xb9b0e,0,7),(0xb9c5a,0,8),(0xb9d8b,0,9),(0xba3a7,0,10),(0xb9c20,0,11),(0xb9e5a,0,12),(0x3c8e940,0,24),(0x7bc89dac,0,46),(0x5d1af,1,1),(0xb9f7c,1,2),(0xba348,1,3),(0xb9922,1,4),(0xb9e3c,1,5),(0xb9d07,1,6),(0xb9d67,1,7),(0xb9961,1,8),(0xb9cee,1,9),(0xba05f,1,10),(0xb9ebc,1,11),(0xba1ed,1,12),(0x5d05e,2,2),(0xb9da1,2,3),(0xb9a09,2,4),(0xb9b4d,2,5),(0xb9e8b,2,6),(0xba00a,2,7),(0xb9db0,2,8),(0xb9a42,2,9),(0xb9db7,2,10),(0xba3b4,2,11),(0xb9d56,2,12),(0x5cede,3,3),(0xb98a0,3,4),(0xb9e18,3,5),(0xb9ad3,3,6),(0xba1bb,3,7),(0xb974d,3,8),(0xba305,3,9),(0xb9e35,3,10),(0xb99d0,3,11),(0xba76b,3,12),(0xb0ed2428,3,36),(0xe42d3858,3,57),(0x5d4f8,4,4),(0xb9e26,4,5),(0xb9dc4,4,6),(0xb9b24,4,7),(0xba0e2,4,8),(0xba035,4,9),(0xb9aea,4,10),(0xb9c25,4,11),(0xb9c16,4,12),(0x2f17ecc8,4,48),(0x5d0cd,5,5),(0xb9de9,5,6),(0xb9d09,5,7),(0xb9cfb,5,8),(0xb9fe1,5,9),(0xb9a9d,5,10),(0xb9d2c,5,11),(0xba08b,5,12),(0x5cf4e,6,6),(0xb9f94,6,7),(0xb9f2f,6,8),(0xb9f40,6,9),(0xb9d04,6,10),(0xb9ea7,6,11),(0xb9df4,6,12),(0x5d1fa,7,7),(0xba354,7,8),(0xb9e1a,7,9),(0xba3d2,7,10),(0xb9a7f,7,11),(0xb9a56,7,12),(0x5d20d,8,8),(0xba0c6,8,9),(0xb9d2f,8,10),(0xb9bd0,8,11),(0xb9a9c,8,12),(0x5cf3e,9,9),(0xb9e86,9,10),(0xb9ba9,9,11),(0xb9d46,9,12),(0x5d06e,10,10),(0xb9c41,10,11),(0xba10c,10,12),(0x16b3b327,10,48),(0x67b6dfdf,10,50),(0x5d2e4,11,11),(0xb9d23,11,12),(0x5d0ac,12,12),(0x588de30f,12,50),(0x17c0407,13,36),(0xda1b7f6,13,48),(0x6d5f960,13,50),(0x15450d95,13,54),(0x380e7d5,14,50),(0x47a22c0,16,54),(0x5f312e5,20,50),(0x3f9c952,20,54),(0xc45835,24,28),(0x4339401,24,29),(0x109cf84,24,32),(0x1a673575,24,36),(0x54889d4,24,45),(0x8c25919,24,48),(0xcd1f869,24,50),(0x252ae5d7,24,53),(0x2db3c5a6,24,54),(0x12e6b68,24,56),(0xb834db9,29,32),(0x1fe9da14,29,36),(0x1d390ad6,29,46),(0x7678887,29,49),(0x19dfb26b,29,50),(0x13bf51c0,29,54),(0x275a0e3,29,55),(0x5c3a232,32,52),(0x229b194,32,56),(0x16ac9a90,32,57),(0x60d1c00,36,36),(0x11519b7,36,38),(0xd7c52,36,39),(0x249c34b6,36,50),(0x4913829,36,52),(0xa01d59fb,36,57),(0x23c04a,39,54),(0x2c625074,43,48),(0x50625ab,43,56),(0x10f0be54,45,48),(0x19a4df22,45,53),(0x42af541,45,56),(0x3d958cd2,46,50),(0x7d2a1e0,46,52),(0x30defc11,46,57),(0x292ef1ee,48,48),(0x258927d8,48,51),(0x223da521,48,56),(0x7e27074,49,52),(0x1353704f,50,54),(0x3b4d7e66,50,55),(0x2b611f4,51,54),(0x1d762236,52,55),(0xc8ca922,53,54),(0x16312c85,54,56),(0x2e3cbf77,54,57),(0x39b083fe,55,57),(0x6736f11,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4d047,![12,-17,-2,-4,40,-22,4,-19,6,-7,-19,29,-12]),(0x563d6c3,![4,1,-2,-3,0,-1,-2,2,-2,2,-3,-1,3]),(0x35986,![40,6,-23,-33,1,-7,-15,17,-22,15,-27,-7,35]),(0x802a2,![14,-16,-10,7,2,-25,11,40,32,11,38,-28,-9]),(0x19aa8,![21,30,-15,40,-18,3,-9,1,-29,12,11,-22,36]),(0x336fc,![12,-5,-24,40,8,-6,12,-7,13,-29,-8,24,-13]),(0x438bd4f,![1,-1,1,-3,4,-2,1,-3,1,-2,0,3,-3]),(0x8bffe,![11,-13,8,-26,40,-21,12,-30,10,-19,3,30,-30]),(0x9422c,![11,26,14,-40,-21,-13,-4,10,-8,2,8,1,-3]),(0x41f77,![40,-11,-26,-34,40,18,-20,-21,-29,29,-13,-28,37]),(0x54bff,![33,7,15,-6,10,-29,-19,40,9,-3,35,-34,-11]),(0x16422d,![9,-17,-1,18,30,-19,8,-9,11,-22,1,31,-40]),(0xaf612,![40,12,-15,3,21,-6,-12,-23,-28,-5,-5,3,25]),(0xd3b1f,![3,20,32,12,-40,-14,0,-1,-20,-22,17,31,5])]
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
theorem conclusion : AffineWireTree.Solves t6657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6657

namespace W113Vega13.C00.N6659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3cc6adfe8837ee7d7e,0x2001010111000,[.raw 2 0x3f7757f 12 0x1390201360134012d022408]⟩,⟨2,0x18221d7f85205f967fae,0x1002010111000,[.raw 2 0x1ff757f 8 0x139020134020004]⟩,⟨2,0xe531ab6c255c0956c98,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d025a3905370a3632340532233101275a240c210220121f5017]⟩,⟨2,0x5210fc63f5440172a9e,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d021939053705360f340531052f1424082102201413]⟩,⟨2,0x267360c8e7ed164d1738,0x1001010121000,[.raw 2 0x1f7777f 21 0x1390205370534052f0a2d0a2406210220020e0f11]⟩,⟨2,0x243e68d63acf9d075f0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x197fbd4396df944c5e7e,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1350202040a3905380536053505320a240620041d0a11]⟩,⟨2,0x1ca6524a3dd3b7d20b18,0x1001010100021,[.raw 2 0x1f777fd 23 0x135021939053705360f340531052f1424082102201413]⟩,⟨2,0x1d1079f0bc96caef3df4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x304c1e560308641d442,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020f380536053505300a2c0a23041d041902151413]⟩,⟨2,0x1fbe31a14a93d699e52a,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b0205390a380a3605350a320525041d020e040d1913]⟩,⟨2,0x5c3b0aadf6946d07a6,0x1011011200011,[.raw 2 0x1d75ff5 23 0xf380536053505300a2c0a23041d041902151413012b02]⟩,⟨2,0x2c9fd42c72e509cf17cc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x4f40d062c71560f6fd6,0x1211011000011,[.raw 2 0x1d75ff5 23 0x5390a380a3605350a320525041d020e040d1913012b02]⟩,⟨2,0x1459b4101f0779b111de,0x101201010011,[.raw 2 0x377ddf5 29 0x53505340a320530052f052e0a2b0a240221061d02180a001919013802]⟩,⟨2,0x153be12162c4292e8512,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0xec27065a8affdda5636,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xde8d6e5d6873906cfb2,0x110101211000,[.raw 2 0x35ddd7f 23 0xa3905380536053505320a240620041d0a110135020204]⟩,⟨2,0xddc187596c7aac4e160,0x101021010011,[.raw 2 0x377ddf5 23 0x5390a320531052b0221021d02190218020d0f13013802]⟩,⟨2,0x167db6fcea0f3469a774,0x1010010201110,[.raw 2 0x1df7f57 31 0x139013701360605350a340a3205300f2d052b0a240620021d021214001417]⟩,⟨2,0x88cf79103d5ea0b6814,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x10357a22d79c971ceefc,0x1010210101100,[.raw 2 0x1df775f 29 0x13802053505340a320530052f052e0a2b0a240221061d02180a001919]⟩,⟨2,0x29e6c4935118ffa09cd2,0x110101020111,[.raw 2 0x35ddfd5 21 0x5370534052f0a2d0a2406210220020e0f11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6659.length) := [(0xa3cac44912defdbb2b9e,13,54),(0x1c7115abb2b55b2a9b14,14,29),(0x2cf20b270a042f64b70,14,33),(0x1b015afba4204ed2368,14,50),(0x1e7775f881a79911dcb4,16,24),(0x1cbc4783cbc749909afe,16,54),(0x3b89f031d93aa8308c4,17,29),(0x60c322989bf7b93e1f3a,17,43),(0x1556374f98fa74adf10c,18,32),(0x1ce29d8c375eef790e4c,18,33),(0x1c27426ff4a9e0904a10,18,45),(0x95bb008c9145773c9476,18,46),(0xe5715d431a742fb8492,18,47),(0x315b2f540f029370146c,18,48),(0x189b0f49ecdbcbad034,19,24),(0x7624647743fa3a9b73c0,19,43),(0xfdd69e2b40a1e7d0fe4,19,48),(0x3b613dc458b43667cdc,19,54),(0x292986c40123b42127dc,20,45),(0x2bebb6e955199b6b4330,21,29),(0x900565d869d9ab860d72,21,52),(0x4d0f4a1d738f6163fc54,21,53),(0x21d5f41401e74024bcdc,21,56),(0x284eec29a66b3c92b776,21,57),(0x9ca6c2ab5c5a251d7300,22,36),(0x96c9236c9e78cea9f36e,23,57),(0x18d83b0e701b1564d7c,24,41),(0xd136e9a2cebede01b5c,24,47),(0x28240edd293516f8fc3a,24,51),(0x52680477c2ccd7bf3ebe,24,55),(0x519ac90361ff69421de,25,48),(0x3710ca08366e5f269b70,25,52),(0x43f8864c2f8e4cf36fec,25,53),(0x19828be7cb069092c586,25,57),(0x8b742a7cca54dd7af8a2,26,53),(0x89057ab393d9b51f8bfc,26,54),(0x9cf135be7666e753fec,27,29),(0x72dac7267dec826e2e04,28,36),(0x1a2f62b2291c232e1b90,29,29),(0x1cb22d5aa0da84166628,29,32),(0x24036ff32eb9c065c560,29,33),(0x3463200c5f494fd7a422,30,56),(0x1beec431fb0fb4a445ba,31,54),(0x7aaf338dfc89d607ab00,31,56),(0x291cbe383d310151956,32,39),(0x2e803bbe8cdc4a22c32,32,40),(0x13b074fc403ae1937d62,32,43),(0x21b5034d87a12a3beac8,32,48),(0x1bc99980d9ba4564eb04,32,56),(0xb9eaf2bb24c32efffa,33,40),(0x391f22b4b72472cb6a6,33,47),(0x2443f5db5c92d30dce,33,52),(0x24348a3682ed8796f184,33,54),(0x3f2db3c73a58f2d2eb6,38,53),(0x223d51f73c5e1d7313,39,45),(0xb97d624c93f54b8bb22,39,54),(0x9f68aff9b48fd57f190,40,45),(0x1392e8b6b8213a2338dc,40,57),(0x633c9faa46205453aa3,41,48),(0x54971b567ad38519b14,41,50),(0x6388b26aa3e1b34fe51,41,54),(0x11f2f970936df3e2ebf,42,43),(0x369f3927a6a836c1e60,42,50),(0x112cd96533cc023f34e,42,52),(0xc76a1746a68ea24ded5d,44,50),(0x1d7c2a502998e5176829,48,48),(0x4c34a456e69cf0a2def2,49,50),(0x68580e851d398ca4578b,50,50),(0x43ed843687b3135c7d73,52,55)]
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
theorem conclusion : AffineWireTree.Solves t6659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6659

namespace W113Vega13.C00.N6662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a336,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,1255,0x101201010011,[.raw 2 0x377ddf5 29 0xf3a1439053514320530052f0a2e0f2b1424101d0a1804134119013802]⟩,⟨2,0x1fcff,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,71064,0x1011010100120,[.raw 2 0x1d777df 8 0x13302013a022404]⟩,⟨2,0x1cece,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,73119,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x19eed,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,62085,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,6304,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,68271,0x110101201110,[.raw 2 0x35ddf57 29 0xf3a053914370f3628350530052b02270a240c211420021c4119012d02]⟩,⟨2,32778,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,62256,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013002]⟩,⟨2,84250,0x100101011021,[.raw 2 0x37ddd7d 8 0x13a022404013302]⟩,⟨2,35975,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,39507,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,817,0x1011011200011,[.raw 2 0x1d75ff5 23 0xf380536053505300a2c0a23041d041902151413012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6662.length) := [(933,0,0),(2554,0,1),(2251,0,2),(2480,0,3),(2311,0,4),(2518,0,5),(2565,0,6),(1724,0,7),(1946,0,8),(2964,0,9),(1708,0,10),(2008,0,11),(2497,0,12),(924,1,1),(2037,1,2),(1968,1,3),(2817,1,4),(1934,1,5),(2547,1,6),(1738,1,7),(2662,1,8),(1868,1,9),(2008,1,10),(2682,1,11),(2383,1,12),(1111,2,2),(2365,2,3),(2435,2,4),(2154,2,5),(2274,2,6),(2188,2,7),(2520,2,8),(1941,2,9),(2465,2,10),(2303,2,11),(2237,2,12),(39,3,3),(2766,3,4),(2451,3,5),(2209,3,6),(1461,3,7),(2511,3,8),(2172,3,9),(1336,3,10),(3202,3,11),(1548,3,12),(960,4,4),(2404,4,5),(1836,4,6),(2558,4,7),(1537,4,8),(2275,4,9),(2395,4,10),(2197,4,11),(1869,4,12),(1077,5,5),(1903,5,6),(2552,5,7),(2367,5,8),(1622,5,9),(2724,5,10),(2410,5,11),(2051,5,12),(1066,6,6),(2731,6,7),(2025,6,8),(2095,6,9),(2325,6,10),(2361,6,11),(2254,6,12),(807,7,7),(2875,7,8),(2782,7,9),(1770,7,10),(1986,7,11),(2581,7,12),(993,8,8),(2482,8,9),(2610,8,10),(1818,8,11),(2112,8,12),(649,9,9),(2668,9,10),(2698,9,11),(2273,9,12),(1003,10,10),(2098,10,11),(2083,10,12),(962,11,11),(2507,11,12),(1065,12,12),(0x1afcd,13,54),(7461,22,39),(0x2506c,22,59),(0x19d89,24,29),(0x809fe,24,53),(0x3df87,24,54),(0x58911,24,56),(56074,29,32),(71471,29,33),(63713,29,43),(34164,29,45),(0x63bed,29,46),(0x4111a,29,49),(0x495a7,29,50),(0x24a99,29,54),(0x22ff1,29,57),(38385,32,43),(0x193cb,32,53),(57412,32,58),(9641,33,40),(0x1ddf7,33,43),(0x9c7e1,35,53),(14981,36,40),(0x9ef74,36,43),(0x18b712,36,45),(0x1deeb7,36,52),(0x51274,36,58),(9104,38,53),(2209,38,57),(2733,38,58),(390,39,45),(39785,39,57),(27666,40,46),(5859,40,58),(0x69128,43,43),(79074,43,47),(0x65184,43,48),(0x72c16,43,54),(0x5f364,43,58),(0x30760,45,48),(0x3519f,45,50),(0xf10cb,45,53),(0x8bc46,46,52),(0x101b15,46,53),(0x32ea9,46,54),(0x1ee64,46,56),(0xb707f,47,54),(10571,48,48),(251,48,53),(0x1b1f1c,48,58),(0x113dd3,50,51),(0x5e1ef,50,52),(0x43e97,50,54),(0x1633cd,50,58),(0x63450,50,59),(63354,51,56),(0x377d7,52,55),(0x3566a,53,56),(0x139a20,54,55),(0x973f4,54,58),(0x10de0e,54,59),(0xb8a33,55,56),(0x10a681,56,58),(0x66c83,56,59),(0xddf6c,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(338,![12,-4,11,-1,7,-40,-8,7,29,-1,-26,6,29]),(305,![35,-23,-29,33,19,-13,-22,40,3,-20,33,-6,-18]),(41087,![2,0,-1,4,0,-4,-2,3,3,-2,0,0,1]),(140,![12,-39,-12,-35,40,-8,9,-28,37,-26,-16,24,2]),(735,![27,14,5,-40,-18,-11,-17,23,-19,-18,5,28,-27]),(448,![2,-13,-8,6,6,-30,26,-7,33,1,-33,3,40]),(49031,![2,0,-1,4,0,-2,-1,2,0,-3,3,0,1]),(356,![17,-4,-8,40,-3,-20,-7,24,0,-32,27,2,8]),(1177,![7,23,0,-20,-40,-19,10,32,-13,19,3,-9,15]),(369,![35,27,-6,6,9,-15,2,-18,-40,-6,-30,38,-5])]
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
theorem conclusion : AffineWireTree.Solves t6662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6662

namespace W113Vega13.C00.N6663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5220d864c7d37c7c,0x101021010011,[.raw 2 0x377ddf5 25 0x53a05370f32052e052d052b022102200218040d1415013802]⟩,⟨2,0x707b761e61ab6f9c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x7dbf3c9c01c795d0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0xadc17797db6491ba,0x101201010011,[.raw 2 0x377ddf5 27 0x53b053905350f320a2f052b0a240421081d061802132317013802]⟩,⟨2,0xd38e87239cd9ab70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x41d86474c3ca790c,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020f380536053505300a2c0a23041d041902151413]⟩,⟨2,0x3324709a385946fa,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053b05370a361935052b012708210a20021e021d2315]⟩,⟨2,0xa1a7efc30b927fd0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x5ea568752da3f918,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x3f056e640928f738,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1faaff204d29aa84,0x1010120101100,[.raw 2 0x1ddf75f 25 0x13802053a05370f32052e052d052b022102200218040d1415]⟩,⟨2,0x2943b2e77a945cd6,0x1011010100120,[.raw 2 0x1d777df 8 0x13302013a022404]⟩,⟨2,0xd1c4a16a1ebb004,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x19a380ab5a844a92,0x100101011021,[.raw 2 0x37ddd7d 8 0x13a022404013302]⟩,⟨2,0x2300690e993cf4c6,0x100101211001,[.raw 2 0x37ddd7d 27 0xa3b053a0f3605350f32142d0a2b32240620041c0a031e17013302]⟩,⟨2,0x30b3ab06e3477056,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x2984d7a821dc8bde,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x176f4b3a1e63bb7e,0x110101201110,[.raw 2 0x35ddf57 25 0x53b05370a361935052b012708210a20021e021d2315012d02]⟩,⟨2,0x25ac82f2c212f8ce,0x1011210100100,[.raw 2 0x1d777df 12 0x1380134012d06013a022404]⟩,⟨2,0x34aa40587c6996ce,0x1011011200011,[.raw 2 0x1d75ff5 23 0xf380536053505300a2c0a23041d041902151413012b02]⟩,⟨2,0x40f8014b7f70d26e,0x1110010200111,[.raw 2 0x15f7fd5 25 0xf390a3605330f31052f192d0a2314220810020f2315013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6663.length) := [(0x223587b8ffe4ac426,13,54),(0x3a1ae7cc69184d46,13,59),(0x78113427b112f912,14,50),(0x12dd6ecf08624d9c0,14,53),(0x6b373dc6144a8f92,16,54),(0x134c199545de7e8e2,17,43),(0x14e95441001130274,18,43),(0x351cc52fad0271822,18,46),(0x3e2c476875dc785c,18,58),(0x1d18467195bc8e884,19,43),(0x6b83290e57abc14c,20,59),(0x347905f416bfd192,21,53),(0x79c3e0008a25f3a8,22,24),(0x1a4d45f28deeded2,22,50),(0x28a31779a7be0506,22,55),(0x709fd44df25cf2e0,24,53),(0x18e73b2f7baea208c,24,56),(0x1b776bb2a0f3a56e6,24,57),(0xac780166a959cce4,24,59),(0x84463fe1514878f2,25,43),(0x1a72a28ba9fe4a48a,25,45),(0x11fd42ce7cb3207ce,25,54),(0x1ad86ce1488c9f428,25,59),(0x4ed35a5d1f0f34fa,26,50),(0x1b0f391aa9f7ca674,26,53),(0xd10877c1c475d712,26,54),(0x80c299e20f195e3a,27,54),(0x1da3f45f833f30c0,28,46),(0x1109cad79b0e1253c,29,33),(0x292b44c3e50392aa0,29,45),(0xed336220db6e2b1e,29,46),(0x11a40c4fb3bab4af8,29,59),(0x12af5710d0dd3c04,30,54),(0x93b1a35740af0f0c,31,56),(0xe62b7c008bd865ca,32,45),(0x1db299040a9314b8,32,53),(0x1b9cecfa1af74a22,33,40),(0x1cacbe769cdee528a,33,50),(0x22c1affcf9a27cb7e,33,54),(0x743a5f95b40c995c,33,56),(0x10e53eae9bceb584,38,59),(0x8ca0e327226d18a,39,58),(0x21771b8ec4c7ebf4,40,45),(0x20f0cf1e226e2b04,40,46),(0x10dc0e0aacdf8d51,40,58),(0x2a23008e19ae42916,43,43),(0x10a34c7a7ba2581e,43,47),(0x24c14b6bf6f483c6f,43,54),(0x436577a2886077be,45,48),(0x12de55090db896e8c,46,50),(0x6c0485155d2ccccf1,46,52),(0x52c3a47341dfbd610,46,53),(0x310da5e42024b6712,46,54),(0xbf382def3aca0045,47,54),(0x13ddffb7bc56dc4bd,48,59),(0x1530ae3459901aeb6,49,50),(0x201af32607cb4dfd6,49,53),(0xf3b2fcaa5434b4a6,50,50),(0x246a65bfa9a843f8e,50,52),(0xaf4db5f986c99329,50,55),(0x30fbf00df136ba57,51,51),(0x21aec368c16715f52,51,53),(0x521e667a694b4465f,51,59),(0xf4554b4b61df9e03,52,52),(0x2b0b79483c2465bff,52,54),(0xefc8e0ca2d182f59,52,55),(0x5d00fdcdec20f52e0,52,57),(0x3daa61c3d79ca0d8,54,55),(0x6cf39c149b29e4fe,56,56),(0x1d6f670e2fa4e60ed,58,58),(0x22e4bb457f0776aaa,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6663

namespace W113Vega13.C00.N6666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8fdb0ec,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b02013c022404]⟩,⟨2,0x7e2c893,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2649dae,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020f380536053505300a2c0a23041d041902151413]⟩,⟨2,0x1fbc008,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x891809,0x110101020011,[.raw 2 0x35ddff5 8 0x13c022404013b02]⟩,⟨2,0x3c167ae,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13c0138012e06012b02]⟩,⟨2,0xb52f81c,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013802]⟩,⟨2,0x187bb5d,0x111001020011,[.raw 2 0x357dff5 10 0x13c020138012e012b06]⟩,⟨2,0x1c1484b,0x110100211100,[.raw 2 0x35dfd5f 27 0x13c0138012b06053a05360f350a320a300220021f041902151913]⟩,⟨2,0x1f9f9a9,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e17497,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020a370a36193505320530052b012708210c20021d0a032317]⟩,⟨2,0x2395562,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x35d8990,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x1ca3bb3,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2462aa9,0x110101201110,[.raw 2 0x35ddf57 27 0xa370a36193505320530052b012708210c20021d0a032317012d02]⟩,⟨2,0xc9b95,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x544bf9e,0x1010010201111,[.raw 2 0x1df7f55 20 0x1370136012d020308013c013a01320130012b0a]⟩,⟨2,0x6f7836,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1370136012d060130012c012b06]⟩,⟨2,0x2ff059,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6666.length) := [(0x1d2d4,0,0),(0x3a635,0,1),(0x3a3f6,0,2),(0x3a34e,0,3),(0x39ff3,0,4),(0x3a17e,0,5),(0x39f7f,0,6),(0x3a209,0,7),(0x3a73b,0,8),(0x39e18,0,9),(0x3a37b,0,10),(0x3a53f,0,11),(0x3a37f,0,12),(0x1d24a,1,1),(0x3a543,1,2),(0x3a331,1,3),(0x39ef2,1,4),(0x3a293,1,5),(0x39fc6,1,6),(0x3a470,1,7),(0x3a484,1,8),(0x39dad,1,9),(0x3a63a,1,10),(0x3a3b4,1,11),(0x3a4d4,1,12),(0x1cf40,2,2),(0x3a2e0,2,3),(0x3a3d7,2,4),(0x3a64c,2,5),(0x3a881,2,6),(0x39fe1,2,7),(0x39e8f,2,8),(0x3a7f0,2,9),(0x3a7ef,2,10),(0x39f1d,2,11),(0x3a21b,2,12),(0x1d173,3,3),(0x3a344,3,4),(0x3a306,3,5),(0x3a327,3,6),(0x3a2f6,3,7),(0x3a2e9,3,8),(0x3a31e,3,9),(0x3a31a,3,10),(0x3a312,3,11),(0x3a2fa,3,12),(0x2261c6d,3,13),(0x2c7754a,3,14),(0x15060897,3,15),(0x89be1c,3,38),(0x394865a,3,40),(0x108a306d,3,45),(0xcccada89,3,49),(0x1b825baf,3,59),(0x1d17e,4,4),(0x3a583,4,5),(0x39f1c,4,6),(0x3a6e6,4,7),(0x3a707,4,8),(0x39fb8,4,9),(0x39e92,4,10),(0x3a55c,4,11),(0x3a02e,4,12),(0x1ce39,5,5),(0x3a805,5,6),(0x3a29f,5,7),(0x3a0b9,5,8),(0x3a608,5,9),(0x3a2f3,5,10),(0x3a67f,5,11),(0x3a143,5,12),(0x1d02c,6,6),(0x3a884,6,7),(0x39f99,6,8),(0x3a210,6,9),(0x3a0b2,6,10),(0x3a1b8,6,11),(0x3a598,6,12),(0x1ce9e,7,7),(0x3a2f2,7,8),(0x3a84b,7,9),(0x3a352,7,10),(0x3a18e,7,11),(0x3a330,7,12),(0x1d253,8,8),(0x3a49c,8,9),(0x3a246,8,10),(0x3a06b,8,11),(0x3a5b2,8,12),(0x1cf7d,9,9),(0x3a17f,9,10),(0x3a67a,9,11),(0x39f6d,9,12),(0x1d336,10,10),(0x3a096,10,11),(0x3a73a,10,12),(0x1cf5e,11,11),(0x3a878,11,12),(0x1cc9e,12,12),(0x88e805d,12,50),(0x179af421,16,54),(0x131d0c86,20,50),(0x3208eae,20,54),(0x6b8b5ab,22,36),(0x18ccbf2,22,46),(0x3fe3730,22,54),(0x12d29c3e,22,55),(0x347d17,24,39),(0x76636f4,24,50),(0x2071f1f5,24,53),(0xaed2a13,24,54),(0x19956770,24,56),(0x361577,24,58),(0x34a7de8,28,36),(0x31c3480,29,54),(0x49f2109,31,54),(0x86f7d54,32,43),(0x82d622a,32,53),(0x98d294,33,40),(0xf94b7ec,33,52),(0x1e298d3d,33,53),(0x16f49c53,33,54),(0x354ff50,36,40),(0xab0d4c6,36,43),(0x412e5f1c,36,52),(0x2c4e4b,39,45),(0x200853e,39,57),(0x2e78af7,40,46),(0x2fe95b7e,43,43),(0x4a6c7372,43,48),(0x1724715f,43,50),(0x342baca8,43,58),(0x9f3ce4,45,48),(0x1284f890,45,50),(0x23bb6185,45,53),(0x34da0b7a,46,52),(0x4677b62d,46,53),(0x10ddd5e5,46,54),(0xe1227a5,48,48),(0x2ae1d2b8,50,51),(0xa9e4c2e,50,53),(0x2933171e,50,58),(0xc202bf9,50,59),(0x2b1b233e,53,54),(0xa388578,53,58),(0x1d25ec52,54,55),(0x240c9691,54,56),(0x2b454c8c,55,58),(0x31e2bdb0,56,56),(0x2318fef,56,59),(0x118e5e2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68122,![9,-4,20,0,10,-40,-16,8,9,-2,-25,11,31]),(0x5f028,![40,-15,-36,0,22,-12,-4,0,12,-22,30,0,5]),(0x3fdbba,![1,-1,4,0,2,-4,-2,2,-4,-1,-2,3,3]),(0x721f6,![14,-13,40,0,19,-37,-20,22,-35,-14,-25,27,31]),(0xb01e5,![40,-1,-32,0,34,-1,-5,-25,-8,-25,14,13,-5]),(0x888f3,![19,26,17,0,-40,2,-11,2,-6,-26,33,-2,8]),(0xf9604,![13,6,-16,0,6,21,-20,7,-19,20,-4,-40,39]),(61286,![40,9,-25,0,17,-36,-35,4,35,-19,-1,4,10]),(0x2c23e,![6,-4,-19,0,36,1,21,-40,-7,19,-15,-3,21]),(0x54fc9,![40,-2,-19,0,9,-21,-26,27,0,-25,16,15,-23]),(0xd484d,![10,15,-31,0,35,-32,30,-20,-8,40,7,-4,-14]),(0xd8058,![11,-5,4,0,9,-13,1,-9,-6,-6,-40,28,17])]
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
theorem conclusion : AffineWireTree.Solves t6666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6666

namespace W113Vega13.C00.N6667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4de2a7281464dcb5508,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x958810811e976527d6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x10b43a8c10c5c787830,0x2000110101100,[.raw 2 0x3fd775f 8 0x13c02012f020a04]⟩,⟨2,0xe42796c3d60d761ae2,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x2716e41589391d7b68c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013902]⟩,⟨2,0xaa62f169db098b4684,0x111021010011,[.raw 2 0x357ddf5 27 0x53b0537052e052d0f2c052b02210220021d040d0a031417013c02]⟩,⟨2,0x294c7bca75a4ee53216,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x11441493637885ade7a,0x2111001010011,[.raw 2 0x357ddf5 8 0x12f020a04013c02]⟩,⟨2,0x760e8817adaf79bc06,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x113aea1dc3483b529bc,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020a370a36193505320530052b012708210c20021d0a032317]⟩,⟨2,0xae152859e72d3c9254,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13a012e012b06012c020304]⟩,⟨2,0x68d05c438eda567b5e,0x110101201110,[.raw 2 0x35ddf57 27 0xa370a36193505320530052b012708210c20021d0a032317012d02]⟩,⟨2,0x81e4da359938899ba,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13b02012c022404]⟩,⟨2,0x84b06458ded2a00a8a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2cc72cb8e4f7b1547a,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013b02]⟩,⟨2,0x20541633d0c531f0f1e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x22bd6414766cb364d10,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1370136012d060130012c012b06]⟩,⟨2,0x736e27ffed1741a0c2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6667.length) := [(0x329eaf8b39eca63a434,3,13),(0x24267442973b952210,3,14),(0x541cd5269211ad52c70,3,33),(0x1a5800ae772ab699b0a,3,38),(0x1669fe939bb032670d78,3,49),(0x1344d9e59d0de9f0f0e,13,45),(0x44f7f743b163855d6c6,13,50),(0x81d1452739188ced376,13,54),(0x1eae267677eb544c5ce,14,60),(0xa03defc62b8b8174a0,15,43),(0x3ceebf76274d15b34bc,16,54),(0x16cb74783827384be04,16,60),(0xb6faf17adcbce3c882,20,45),(0xc0d61529946160667c,20,50),(0x9f649cbc4a7dda5640,20,54),(0x6c908d6f175f839dd2,20,60),(0x32a3ef9053a470c6250,21,52),(0x19b25909b8831f8c0cc,22,22),(0x7c645d2500311ba23f0,22,46),(0x3427bb81acf08aa09f4,22,55),(0x81cbb4ded72252d868,22,58),(0x657e7a523b9aeb3646c,24,43),(0x53bbecf6bf0dc71e000,24,50),(0x176dcbe98864cd255e0,24,54),(0x5225963b19a4c5aff0,25,29),(0x19a2ecc21316cc9f568,25,43),(0xe4073f5f9490238610,25,48),(0x37a3cb2dc69f827a1e,25,52),(0xc54e150001ff1080e,25,53),(0x25a0647f8d2d4ffc7de,26,43),(0x15a86005625f5891a5e,26,48),(0xa1eef4e77ae1171f94c,26,53),(0x62db16eb088a029d9c,26,54),(0x1d415155a4144c0cbc,28,29),(0x3602abeabbfddd98c86,28,55),(0x133689f586e70409388,29,33),(0x38289004eb9c88e0050,29,48),(0x29166bf66dbec13041e,29,53),(0x47479175490388b7452,31,54),(0x157f2463b17f15f36dc,32,32),(0x37fae129afda8cfcb2,32,39),(0x7743043a0a9258cf8e4,32,43),(0x7b264a440950a2acf4,33,40),(0x17c6d4d4715add117c,33,43),(0x2444b6e6b527931685c,33,52),(0xe8efa05630933c80776,33,53),(0x840c1cf8210bebe77b2,33,54),(0x7be5177f7a05c20cd2,35,38),(0x155cc530c61a95a75d,38,50),(0x2f56fb83a15af28d38,39,49),(0x18b990b158ff31844b,39,50),(0xc84e8098f642f6103,39,59),(0x8378e58002cf275284,39,60),(0xb005672563176f25bd,40,45),(0xd63c26223029638b52,40,46),(0x4218aafb05e56c6a6a,40,59),(0x3078bd5ae71f622736,43,47),(0xc1eb8ce5c20a2995ab3,43,48),(0x2a8dd235e55b526323d,45,48),(0x5109455e33f75e4e467,46,50),(0xf2005f235877f79a62c,46,52),(0x78d45c76e923bcc2a99,47,47),(0x99da7a7374503dbe6f4,47,59),(0xc5580d6d0bbed75cd7f,48,48),(0x13a2f827dc5f476f0f55,48,59),(0x5df2db7a9395962b951,50,52),(0x7481b02d396dc554a20,52,52),(0x4556f8b734d743aeac4,52,55),(0x244fafd95045314d18e,54,55),(0x5fbd5d192cd2dcd1217,55,60),(0x19fad98362ca7b37c52,56,58),(0x3443efa89f38eb0a7c,58,58),(0xac9bae8881f7d3fab50,58,60),(0x320ceac89bc6a9f5c78,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6667

namespace W113Vega13.C00.N6668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe1e94254a079a5a62,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1150623306e1fee7a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4056f816297771582,0x1001010111120,[.raw 2 0x1f7755f 12 0x133012e012b020308013b02]⟩,⟨2,0x9a5c80476b96e1726,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x4eee65c7be90aa2be,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xaa6be0c47bf533c9e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x33a5ac65b5689ceb0,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0xa08795832c3b2c840,0x110101201110,[.raw 2 0x35ddf57 29 0x283b0a37053605320a300a2b0227142306210e200c1a02163c19012d02]⟩,⟨2,0x289becb0c9d667e5c,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x4ef3998913d848136,0x101201010011,[.raw 2 0x377ddf5 29 0xf3b0539143205300a2f0a2b04210a1d021a02190a1802132d19013802]⟩,⟨2,0xa03ff9f14b8905dee,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x2fc8cea538c3195c,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013a02]⟩,⟨2,0x1478afd3b4d4da1560,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x420433282af3c45a6,0x1011010200110,[.raw 2 0x1d77fd7 23 0x133020f3b053605320a2d0f2b04200219041714031413]⟩,⟨2,0x155712fe1aa91320ec,0x100101010021,[.raw 2 0x37dddfd 12 0x13b012e012b060133020304]⟩,⟨2,0x4813a812f473db2e,0x100101211001,[.raw 2 0x37ddd7d 23 0xf3b053605320a2d0f2b04200219041714031413013302]⟩,⟨2,0x9fd2aec4b42cb710c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6668.length) := [(0xb5e79a6ea0ebe97f4,3,13),(0x97eb1b9b1ee4ea70a,3,38),(0x527573b2e6293c2e4,3,40),(0x2c95f87c6479796fa2,13,54),(0x89d1f33d4b381a4ae,13,59),(0x173f3efa2ab523b8d2,14,50),(0x12ea5f43f0b8bfa6be,14,54),(0x7fb64e976132a2b16,15,43),(0xf05ec3b316d9f295c,15,45),(0x11e176f1477ff1d02,16,54),(0x315af2fdc569a9726a,18,43),(0x1f5b727e6b9dfde78c,18,46),(0x13055904afc6e6f816,19,43),(0x18fae27ab662307e18,20,54),(0x1045f6eca9d7c08766,21,50),(0x7b347506cd7e7c4be8,22,35),(0x48fa6516eb1fd0d94,22,46),(0x3d86770b3dbeb936d2,22,50),(0x46076b5834241414a,22,51),(0x2d8f8ae3b5853b4e1a,22,56),(0x42dd6768590f7dd022,24,48),(0x45d3606be61662e490,24,56),(0xa7f9670cd17892b4e,24,58),(0x28d102935af3e1a522,24,59),(0x2e8ae340ec455ef74,25,35),(0x2e47f1cb9fc9ccd408,25,43),(0x50633abed3e5fe66c,26,48),(0x1d76c3f03b5b2d162e,26,54),(0x63ff1e5e501a24e1a,27,50),(0x1fa843cc0b434aba4,28,32),(0x8ee84dffb7ec31fce,28,46),(0xb5afbcaf1ce021538,29,45),(0x1da7774d408f04c456,29,46),(0x5365e170a873ec1d4c,29,48),(0xf931a8812915be5e4,29,59),(0x7866313b35fa7af78,31,50),(0xab666abf5831f4d88,32,32),(0x41ed43e9095bf8c9b8,32,34),(0x9cab3284e9d7df82a,32,43),(0x1cf4e73a5b3b4974f0,32,48),(0x509215047e90fb5bc,32,53),(0x191e293c131f30ef2,32,58),(0x61817abd4d45a9eb44,32,59),(0x10f78b6715aebf75a,33,40),(0x295aae61cae0b34806,33,43),(0x8a89c51b7e561a922,33,45),(0x2ae9d34cefc8e28f28,33,54),(0x349ac416b1d6045326,33,59),(0x3e289a6aeaa1eabee,35,39),(0x1024f03bd7f44e9036e,35,48),(0x1c386959bf20d70d1,39,46),(0x10ed3fc086d554e39,39,50),(0x1eb9d9d63949baa5d,39,52),(0x3bf2dad163dc2fbaf,39,54),(0x1ccfe7e774f94c999,40,45),(0x421255d90bfe6e419,40,46),(0x7d22a58c9593dfed,42,43),(0x2991f61aa1358a4268,43,43),(0x2258c96c51a226f99,43,45),(0x89d99b4f3f43a255,43,58),(0x2bde646462a962cb57,45,45),(0x362d6a1ac7130c63f5,46,48),(0x1abfb8974cedd0f88b,46,52),(0x6c03b86a09be722405,46,53),(0x2268acdd1eef87ec1d,46,59),(0x1cb7710deedb4bd094,47,47),(0x321f08aa8ef33fd2f3,47,48),(0x1281f80f6a3fa5e75,47,59),(0x1bfc9a08c6f771254,48,52),(0xb964a6132012a67a2,50,50),(0x6660f457763a4f0376,50,52),(0xbc67f021b68e13ff8,52,54),(0x2b9c875e061a36431d,52,55),(0x3aed8717e501b367c3,52,58)]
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
theorem conclusion : AffineWireTree.Solves t6668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6668

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6668 : AffineWireTree.Solves t6668 goal := N6668.conclusion
theorem solve6667 : AffineWireTree.Solves t6667 goal := N6667.conclusion
theorem solve6666 : AffineWireTree.Solves t6666 goal := N6666.conclusion
theorem solve6665 : AffineWireTree.Solves t6665 goal := AffineWireTree.combine t6665 l6665 goal solve6666 solve6667
theorem solve6664 : AffineWireTree.Solves t6664 goal := AffineWireTree.combine t6664 l6664 goal solve6665 solve6668
theorem solve6663 : AffineWireTree.Solves t6663 goal := N6663.conclusion
theorem solve6662 : AffineWireTree.Solves t6662 goal := N6662.conclusion
theorem solve6661 : AffineWireTree.Solves t6661 goal := AffineWireTree.combine t6661 l6661 goal solve6662 solve6663
theorem solve6660 : AffineWireTree.Solves t6660 goal := AffineWireTree.combine t6660 l6660 goal solve6661 solve6664
theorem solve6659 : AffineWireTree.Solves t6659 goal := N6659.conclusion
theorem solve6658 : AffineWireTree.Solves t6658 goal := AffineWireTree.combine t6658 l6658 goal solve6659 solve6660
theorem solve6657 : AffineWireTree.Solves t6657 goal := N6657.conclusion
theorem solve6656 : AffineWireTree.Solves t6656 goal := N6656.conclusion
theorem solve6655 : AffineWireTree.Solves t6655 goal := N6655.conclusion
theorem solve6654 : AffineWireTree.Solves t6654 goal := AffineWireTree.combine t6654 l6654 goal solve6655 solve6656
theorem solve6653 : AffineWireTree.Solves t6653 goal := AffineWireTree.combine t6653 l6653 goal solve6654 solve6657
theorem solve6652 : AffineWireTree.Solves t6652 goal := AffineWireTree.combine t6652 l6652 goal solve6653 solve6658
theorem solve6651 : AffineWireTree.Solves t6651 goal := N6651.conclusion
theorem solve6650 : AffineWireTree.Solves t6650 goal := N6650.conclusion
theorem solve6649 : AffineWireTree.Solves t6649 goal := AffineWireTree.combine t6649 l6649 goal solve6650 solve6651
theorem solve6648 : AffineWireTree.Solves t6648 goal := N6648.conclusion
theorem solve6647 : AffineWireTree.Solves t6647 goal := N6647.conclusion
theorem solve6646 : AffineWireTree.Solves t6646 goal := AffineWireTree.combine t6646 l6646 goal solve6647 solve6648
theorem solve6645 : AffineWireTree.Solves t6645 goal := AffineWireTree.combine t6645 l6645 goal solve6646 solve6649
theorem solve6644 : AffineWireTree.Solves t6644 goal := AffineWireTree.combine t6644 l6644 goal solve6645 solve6652
theorem solve6643 : AffineWireTree.Solves t6643 goal := N6643.conclusion
theorem solve6642 : AffineWireTree.Solves t6642 goal := N6642.conclusion
theorem solve6641 : AffineWireTree.Solves t6641 goal := AffineWireTree.combine t6641 l6641 goal solve6642 solve6643
theorem solve6640 : AffineWireTree.Solves t6640 goal := N6640.conclusion
theorem solve6639 : AffineWireTree.Solves t6639 goal := AffineWireTree.combine t6639 l6639 goal solve6640 solve6641
theorem solve6638 : AffineWireTree.Solves t6638 goal := N6638.conclusion
theorem solve6637 : AffineWireTree.Solves t6637 goal := AffineWireTree.combine t6637 l6637 goal solve6638 solve6639
theorem solve6636 : AffineWireTree.Solves t6636 goal := N6636.conclusion
theorem solve6635 : AffineWireTree.Solves t6635 goal := N6635.conclusion
theorem solve6634 : AffineWireTree.Solves t6634 goal := N6634.conclusion
theorem solve6633 : AffineWireTree.Solves t6633 goal := AffineWireTree.combine t6633 l6633 goal solve6634 solve6635
theorem solve6632 : AffineWireTree.Solves t6632 goal := AffineWireTree.combine t6632 l6632 goal solve6633 solve6636
theorem solve6631 : AffineWireTree.Solves t6631 goal := N6631.conclusion
theorem solve6630 : AffineWireTree.Solves t6630 goal := N6630.conclusion
theorem solve6629 : AffineWireTree.Solves t6629 goal := AffineWireTree.combine t6629 l6629 goal solve6630 solve6631
theorem solve6628 : AffineWireTree.Solves t6628 goal := AffineWireTree.combine t6628 l6628 goal solve6629 solve6632
theorem solve6627 : AffineWireTree.Solves t6627 goal := N6627.conclusion
theorem solve6626 : AffineWireTree.Solves t6626 goal := AffineWireTree.combine t6626 l6626 goal solve6627 solve6628
theorem solve6625 : AffineWireTree.Solves t6625 goal := N6625.conclusion
theorem solve6624 : AffineWireTree.Solves t6624 goal := N6624.conclusion
theorem solve6623 : AffineWireTree.Solves t6623 goal := AffineWireTree.combine t6623 l6623 goal solve6624 solve6625
theorem solve6622 : AffineWireTree.Solves t6622 goal := N6622.conclusion
theorem solve6621 : AffineWireTree.Solves t6621 goal := AffineWireTree.combine t6621 l6621 goal solve6622 solve6623
theorem solve6620 : AffineWireTree.Solves t6620 goal := AffineWireTree.combine t6620 l6620 goal solve6621 solve6626
theorem solve6619 : AffineWireTree.Solves t6619 goal := N6619.conclusion
theorem solve6618 : AffineWireTree.Solves t6618 goal := N6618.conclusion
theorem solve6617 : AffineWireTree.Solves t6617 goal := AffineWireTree.combine t6617 l6617 goal solve6618 solve6619
theorem solve6616 : AffineWireTree.Solves t6616 goal := N6616.conclusion
theorem solve6615 : AffineWireTree.Solves t6615 goal := AffineWireTree.combine t6615 l6615 goal solve6616 solve6617
theorem solve6614 : AffineWireTree.Solves t6614 goal := AffineWireTree.combine t6614 l6614 goal solve6615 solve6620
theorem solve6613 : AffineWireTree.Solves t6613 goal := AffineWireTree.combine t6613 l6613 goal solve6614 solve6637
theorem solve6612 : AffineWireTree.Solves t6612 goal := AffineWireTree.combine t6612 l6612 goal solve6613 solve6644
theorem solve6611 : AffineWireTree.Solves t6611 goal := N6611.conclusion
theorem solve6610 : AffineWireTree.Solves t6610 goal := N6610.conclusion
theorem solve6609 : AffineWireTree.Solves t6609 goal := N6609.conclusion
theorem solve6608 : AffineWireTree.Solves t6608 goal := AffineWireTree.combine t6608 l6608 goal solve6609 solve6610
theorem solve6607 : AffineWireTree.Solves t6607 goal := N6607.conclusion
theorem solve6606 : AffineWireTree.Solves t6606 goal := AffineWireTree.combine t6606 l6606 goal solve6607 solve6608
theorem solve6605 : AffineWireTree.Solves t6605 goal := AffineWireTree.combine t6605 l6605 goal solve6606 solve6611
theorem solve6604 : AffineWireTree.Solves t6604 goal := N6604.conclusion
theorem solve6603 : AffineWireTree.Solves t6603 goal := AffineWireTree.combine t6603 l6603 goal solve6604 solve6605
theorem solve6602 : AffineWireTree.Solves t6602 goal := N6602.conclusion
theorem solve6601 : AffineWireTree.Solves t6601 goal := N6601.conclusion
theorem solve6600 : AffineWireTree.Solves t6600 goal := N6600.conclusion
theorem solve6599 : AffineWireTree.Solves t6599 goal := AffineWireTree.combine t6599 l6599 goal solve6600 solve6601
theorem solve6598 : AffineWireTree.Solves t6598 goal := AffineWireTree.combine t6598 l6598 goal solve6599 solve6602
theorem solve6597 : AffineWireTree.Solves t6597 goal := N6597.conclusion
theorem solve6596 : AffineWireTree.Solves t6596 goal := AffineWireTree.combine t6596 l6596 goal solve6597 solve6598
theorem solve6595 : AffineWireTree.Solves t6595 goal := N6595.conclusion
theorem solve6594 : AffineWireTree.Solves t6594 goal := AffineWireTree.combine t6594 l6594 goal solve6595 solve6596
theorem solve6593 : AffineWireTree.Solves t6593 goal := N6593.conclusion
theorem solve6592 : AffineWireTree.Solves t6592 goal := AffineWireTree.combine t6592 l6592 goal solve6593 solve6594
theorem solve6591 : AffineWireTree.Solves t6591 goal := N6591.conclusion
theorem solve6590 : AffineWireTree.Solves t6590 goal := AffineWireTree.combine t6590 l6590 goal solve6591 solve6592
theorem solve6589 : AffineWireTree.Solves t6589 goal := AffineWireTree.combine t6589 l6589 goal solve6590 solve6603
theorem solve6588 : AffineWireTree.Solves t6588 goal := N6588.conclusion
theorem solve6587 : AffineWireTree.Solves t6587 goal := AffineWireTree.combine t6587 l6587 goal solve6588 solve6589
theorem solve6586 : AffineWireTree.Solves t6586 goal := AffineWireTree.combine t6586 l6586 goal solve6587 solve6612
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
    have v6586 : Valid t6586 x := by
      refine push_valid 38 t6538 ⟨negLinear l6538, true⟩ x v6538 ?_
      change 0 < evalLinear (negLinear l6538) x
      rw [evalLinear_neg, e6538]
      exact neg_pos.mpr (hneg 4281 (by decide))
    exact solve6586 x (fun j => hw.nonneg _) (weights_mass w hw) v6586
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
