import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
def t2994 := AffineClosure.positive t2993 l2993
def l2994 : Linear 13 := ![-1,-1,1,1,1,-1,1,1,-1,1,-1,-1,1]
def t2995 := AffineClosure.positive t2994 l2994
def l2995 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t2996 := AffineClosure.positive t2995 l2995
def l2996 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2997 := AffineClosure.positive t2996 l2996
def t2998 := AffineClosure.negative t2996 l2996
def t2999 := AffineClosure.negative t2995 l2995
def l2999 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3000 := AffineClosure.positive t2999 l2999
def t3001 := AffineClosure.negative t2999 l2999
def l3001 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3002 := AffineClosure.positive t3001 l3001
def t3003 := AffineClosure.negative t3001 l3001
def l3003 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3004 := AffineClosure.positive t3003 l3003
def t3005 := AffineClosure.negative t3003 l3003
def t3006 := AffineClosure.negative t2994 l2994
def l3006 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3007 := AffineClosure.positive t3006 l3006
def l3007 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3008 := AffineClosure.positive t3007 l3007
def t3009 := AffineClosure.negative t3007 l3007
def l3009 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3010 := AffineClosure.positive t3009 l3009
def t3011 := AffineClosure.negative t3009 l3009
def t3012 := AffineClosure.negative t3006 l3006
def l3012 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3013 := AffineClosure.positive t3012 l3012
def l3013 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3014 := AffineClosure.positive t3013 l3013
def t3015 := AffineClosure.negative t3013 l3013
def l3015 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3016 := AffineClosure.positive t3015 l3015
def t3017 := AffineClosure.negative t3015 l3015
def t3018 := AffineClosure.negative t3012 l3012
def l3018 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3019 := AffineClosure.positive t3018 l3018
def l3019 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3020 := AffineClosure.positive t3019 l3019
def t3021 := AffineClosure.negative t3019 l3019
def l3021 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3022 := AffineClosure.positive t3021 l3021
def t3023 := AffineClosure.negative t3021 l3021
def l3023 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3024 := AffineClosure.positive t3023 l3023
def t3025 := AffineClosure.negative t3023 l3023
def l3025 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3026 := AffineClosure.positive t3025 l3025
def t3027 := AffineClosure.negative t3025 l3025
def l3027 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,1,1]
def t3028 := AffineClosure.positive t3027 l3027
def l3028 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3029 := AffineClosure.positive t3028 l3028
def t3030 := AffineClosure.negative t3028 l3028
def t3031 := AffineClosure.negative t3027 l3027
def t3032 := AffineClosure.negative t3018 l3018
end W113Vega13.C08

namespace W113Vega13.C08.N2997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x92040c16ad1dd336f71050,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x96ff667fca71516719728,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2092c2ca90986e2be5779c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x6056b44746714cd76a2800,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x36d2790e100697c7ae2f00,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x2ceec77f985ab1b3238b3c,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x7105ddc380973aebce2954,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0136022204]⟩,⟨2,0x821f37060ec226d108dd64,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x14ba193c0ef5516b217690,0x121101010001,[.raw 2 0x375ddfd 23 0x53405330a30052e0a240220061d02180a030f13012d02]⟩,⟨2,0x7540a7b3cf9696b3e3dd40,0x1001010121100,[.raw 2 0x1f7775f 17 0x1360222041e3501293c240a210c1d550b]⟩,⟨2,0x44383aaad77997dc60f82c,0x120001010011,[.raw 2 0x37fddf5 23 0x13502053405330a30052e0a240220021806140a030f13]⟩,⟨2,0x458a85ef68eb64c9115284,0x1020010101110,[.raw 2 0x1ff7757 23 0x12d02053405330a30052e0a240220061d02180a030f13]⟩,⟨2,0x1ec32da559d3de0c6b1138,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13702060401330130012706]⟩,⟨2,0xf304b80f872dba62a9fe4,0x1101021010001,[.raw 2 0x177ddfd 29 0x283728360f353c3355302824021f0a19081304120210040e5a19012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2997.length) := [(0x2786ab7cbc44ae8c911128,3,25),(0x4e0c5808e5ae4b702488c,3,43),(0x767c615a8f8165373b3a88,13,55),(0xc10b00fda0113e617041c8,13,56),(0x3f4990ad20bd09fe3cf7d0,14,14),(0x60ebba86e0d8411019f6ac,14,54),(0x321ea90b84f33127395910,14,56),(0xd63f852c1547aa96261a0,15,36),(0x93984ca0a688ede67b5a08,15,48),(0x1061eabde56dda9b458e548,15,56),(0x2fcd83f1fe39b0ec9fc9f58,16,36),(0x3c9d4f0628ccd789d4ae38,16,53),(0x25deec37c3f0aad1f34978,16,54),(0x56e98594d519cab84310f8,16,56),(0x2db02e1e0139589fd7d4b0,17,25),(0x2aa90af3fabad098abd6e88,17,36),(0x3e7d0887463fcfeeaec0c,17,42),(0x7752cb10fd4aa8e2409858,17,54),(0x20d6d1fcde61eca825a4cc0,17,56),(0x3bc86a051b652294aaef80,18,25),(0x7a1cac3afe0bc63eb2682,18,43),(0x1ad1376af99d30ed186d3fc,18,44),(0x186d8deb63a3e490d862b0c,18,53),(0x9634ab941af222742acbc4,18,54),(0x35370f0fdbd5dc5c59a16c,18,55),(0x7c7cddd408fe46841798a0,18,56),(0x971848d7a00057e6efcb90,19,55),(0x425238f423e7353e89e0c0,20,30),(0x7de0ad1067384166940350,20,39),(0x22784f7441b8ab8787f628,21,45),(0x279030bd5aee4c26132778,21,46),(0x2398730e3c5dc1609dff0a0,22,36),(0x69392f5121956c499591e4,22,53),(0x1d43c74a7c4185c57149fec,22,56),(0x9cc2da9c2fa1ece5f411c,23,44),(0x1633c87de4949bde5b28170,24,48),(0x98a90a4c0d17cfd9051480,24,54),(0x60f5e5193c1d67951ba048,25,55),(0x16a655afeafc9f03c34e178,26,36),(0x1a561278228bc6dc30511a4,26,48),(0x7209ddae03dcffcc504e84,26,54),(0x103fe0de5959f02c8689bb0,28,36),(0x8b17e95d27496fcd60c380,28,48),(0x1f7814c9fdff7eea143b48,29,29),(0x5e13beadda070a4bef14f0,29,46),(0x18641fde92a0970bf8536a8,29,48),(0xb21c83d92651354b088ff8,29,53),(0x29fdbe7fcdb40931d286e8,30,46),(0x16e7a801927f1ba642abc1c,31,48),(0x23d5f50a71cbb2c7e58a34,31,53),(0x8506dcf095772ae046b448,31,55),(0xd06daf84e47f66900071e8,32,36),(0x129dc7aecc62b178af5288,32,46),(0xcdb7cab37560abf3e245b8,33,36),(0xfa6913fb858181780eb66c,33,46),(0x212ef166f2282ee4fcdf96c,33,53),(0x3f09e57b7b434da285ba44,36,43),(0x2acd47fdeb7ada1c52c0,38,48),(0x5d5eec9e5f80a8f7fb1ff4,39,45),(0x138ebf8c15936194122e204,39,46),(0x50873866f8c1498451d28,40,53),(0xf2ef13ad62423898688bc,42,45),(0xc676d22278d5edd2ef79c,42,53),(0x7a4136cead342fa883282,42,54),(0x550b007f206cbc43b130,43,43),(0x182197041c9d900569f257,43,44),(0x52953b6d660e1c556751b2,43,45),(0x1ce75ab303170a12f9dfbd,43,48),(0x2e3c73443eaa64b758c74,43,51),(0x51f2dcb852edb83dc8db,43,53),(0x22e731417beb2c97651141,43,55),(0x5c097803255efb0351c634,44,44),(0x5324d37803d64b2d8f8912,45,45),(0x32304427a86b951782f0e36,45,49),(0x122d35a48fd4aa9f87d1476,46,52),(0x16fb58a94ca29f265e3fd1e,48,48),(0x313771228f8cfa56d9f035a,51,51),(0xf06e3bfed9f764a7024424,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2997

namespace W113Vega13.C08.N2998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x480ae,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1afec,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,46778,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1ab90,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,13537,0x121101010001,[.raw 2 0x375ddfd 28 0x3c2380196310c2b062a01280a21321f3c1c0a1b3c1204f115012d02]⟩,⟨2,14271,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,11363,0x120101010001,[.raw 2 0x37dddfd 21 0x13801350134013004240203020d0131012d012c06]⟩,⟨2,88896,0x120101011001,[.raw 2 0x37ddd7d 21 0x13801350134013004240603020d01380132012d06]⟩,⟨2,48896,0x1121001010001,[.raw 2 0x177ddfd 19 0x1380135013402330130022e0203020f012702]⟩,⟨2,0x1dfc8,0x1001010100112,[.raw 2 0x1f777d7 17 0x13202013801350134013004240603020d]⟩,⟨2,82560,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13702060401330130012706]⟩,⟨2,12549,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,43212,0x110121000101,[.raw 2 0x35ddfdd 14 0x13002240202060137012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2998.length) := [(3516,0,0),(7627,0,1),(7398,0,2),(6776,0,3),(6738,0,4),(6760,0,5),(7102,0,6),(7179,0,7),(7233,0,8),(7183,0,9),(7358,0,10),(7250,0,11),(7061,0,12),(3076,1,1),(6213,1,2),(6937,1,3),(7860,1,4),(8023,1,5),(7701,1,6),(6510,1,7),(7156,1,8),(7168,1,9),(6227,1,10),(6877,1,11),(6945,1,12),(3296,2,2),(7162,2,3),(7445,2,4),(7732,2,5),(7078,2,6),(7011,2,7),(6866,2,8),(6904,2,9),(6730,2,10),(6854,2,11),(7216,2,12),(3116,3,3),(7261,3,4),(7645,3,5),(8512,3,6),(6719,3,7),(7516,3,8),(7563,3,9),(6264,3,10),(6652,3,11),(7152,3,12),(0x55ae91,3,44),(0x19741c,3,53),(0x1ec32,3,55),(3211,4,4),(6577,4,5),(6850,4,6),(7320,4,7),(7254,4,8),(7189,4,9),(7613,4,10),(7511,4,11),(7072,4,12),(2937,5,5),(6000,5,6),(7557,5,7),(6860,5,8),(6890,5,9),(8030,5,10),(7429,5,11),(6989,5,12),(2614,6,6),(7465,6,7),(6602,6,8),(6638,6,9),(8154,6,10),(7786,6,11),(6829,6,12),(3523,7,7),(7021,7,8),(7031,7,9),(6691,7,10),(6715,7,11),(7289,7,12),(3475,8,8),(7002,8,9),(7215,8,10),(7228,8,11),(6907,8,12),(3476,9,9),(7259,9,10),(7285,9,11),(6909,9,12),(3103,10,10),(6460,10,11),(7180,10,12),(3459,11,11),(7022,11,12),(3611,12,12),(42408,12,43),(0x1f83d,13,36),(30120,14,36),(0x1b303,14,54),(0x6b764,15,36),(81743,16,31),(21752,16,36),(5046,16,43),(4007,16,54),(0x480ef,18,35),(8898,18,44),(0x60605,18,55),(0x440c4,20,36),(0x2af08,20,50),(8772,20,55),(0x6c597,23,55),(85643,24,48),(0x8adf1,26,36),(0x28821,26,55),(10805,28,36),(0x26f30,28,55),(0x96bd7,29,48),(0x32b8c,29,53),(0xdf527,31,45),(0x5c406,31,48),(23303,31,53),(0x40f6a,31,56),(85429,32,55),(0x1908e7,33,36),(0x1d00e,33,53),(0x8188e,33,55),(0x7dc44,34,36),(31443,36,42),(0x3bd747,36,44),(81974,36,51),(0x15c363,39,45),(0x94cd7,39,46),(0x108997,39,48),(1762,42,43),(26516,42,50),(6873,42,54),(5125,43,45),(14936,43,46),(37173,43,48),(33666,43,53),(30955,43,55),(13798,43,56),(0xb3b99,44,44),(0x205f7,44,48),(0x138629,44,55),(0x12411d,45,49),(17519,45,50),(0x257878,45,52),(0xde6bf,45,55),(0x4ee18,46,48),(98474,46,50),(0x7be4e,46,53),(0x93c56,46,54),(38695,48,48),(0x3c48a,48,52),(0x65d8f,48,54),(0xa8e47,49,50),(0x12f6ee,49,53),(0x8cbea,49,54),(84430,50,51),(50157,50,54),(0xac36c,50,56),(0xa81db,51,54),(91766,52,55),(0xad907,53,54),(0x5e44f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1572,![4,-4,-2,-4,3,2,-9,-9,5,5,25,-40,-23]),(1047,![23,-40,-40,35,14,27,-32,-2,-15,-15,-2,9,0]),(1123,![6,-24,-11,-27,14,32,40,-13,8,8,-30,-16,4]),(253,![14,34,-28,19,28,-18,11,-40,20,20,-14,25,-40])]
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
theorem conclusion : AffineWireTree.Solves t2998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2998

namespace W113Vega13.C08.N3000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x387de99767d95365814,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0xf603fbcf64cc8f82c50,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x134bca6d71de69f794f4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x733fa96d264aa237048,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040136022204]⟩,⟨2,0x18ab874a461063e525c2,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0136022204]⟩,⟨2,0x130b76156f25c3b5e3b8,0x1001010121100,[.raw 2 0x1f7775f 17 0x1360222041e3501293c240a210c1d550b]⟩,⟨2,0x194b5d0d0733ee5266ce,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5176b3aa01abdf8976c,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x1b66cdb2e2d5de294116,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x957a813406b6fa0f34,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x84f48ad7a8cc4d2d92,0x120001010011,[.raw 2 0x37fddf5 23 0x135023237193319311930192e012b012814181e146413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3000.length) := [(0x51a97f6d34fccada5e38,12,50),(0x448b99952d83967e73e,13,56),(0x337244b964ca7a58a84,14,14),(0xcc50563c94c10ef1d88,14,53),(0x17fb49d678303f89a5ba,14,54),(0xd4843f4320739474dc0,14,55),(0x33fd876f18c8f81cafa0,15,36),(0x56b6c6cf634c3bb1ff8,16,31),(0x199728210ebdd662777a,16,50),(0x6eafecd5967dc4d83ec,16,55),(0x7bb101ad1ca4adc404,17,17),(0xf7380c9bb04540d9bf80,17,36),(0x36c6fb98562c9fde88a8,17,54),(0x1f9ba84701c62e84eb08,17,55),(0x473f5b6c870e283d9620,17,56),(0x48986cd32eb136f35b7e,18,53),(0xbbba87fe6aaf117a7f6,18,55),(0x1f96a375f5175259790e,18,56),(0x1e06ffbe30b5ea0ae840,19,56),(0x3d62080a30b0b8d9d9d8,20,36),(0x37686b177c0dc0a50bec,20,39),(0x176514aa0f8ab9a73864,20,53),(0xb3e9c11fd464df59474,21,45),(0x55da9117980b42781a4,21,46),(0x8d7ba4f29ed4e8c669a,21,54),(0x7303ea91b00f2fd4012,22,45),(0xca351027bda938df968,22,53),(0x8b3dc74f546f6981d50,22,54),(0xb15fd0248dddfb67b4,24,24),(0xd753c1883db99845df8,24,25),(0x129339d23a3d90605798,24,36),(0x821c7a15f2a9933570,24,43),(0x6d8de2e79ab582841744,24,48),(0x1ee9d33d60d3e5dacec4,25,29),(0xbcf4acfe4cb0b3c69ea,25,44),(0x1d5d6dbcd839b658c204,25,51),(0x64ce4154a548ad19f14,25,52),(0x3e49b0274e8e05b9899e,25,56),(0x2df11ce118d4958b70dc,26,36),(0x1bcb2d65328836fe65c2,26,48),(0x1011aa2bb4d8313562c6,26,54),(0x23708c9e9d24b39dc9fa,27,48),(0x6d5a4b60c7add6732ac,28,36),(0x79544ea793f52db9baac,29,36),(0x38689247c3326c64bf54,29,48),(0x388ff3a226adba6c958e,29,53),(0xaf89a8cc5e94416e68a,30,48),(0x22f35fe49ef0a11b3114,30,49),(0x257e559351a9f22b8e8a,31,48),(0x53280340504d771f823a,31,56),(0xa1b8fa228845a12a41e4,32,36),(0x7d8faf3d2d04e88f442c,33,53),(0xd3c375e82427193e714,36,38),(0x11cc3248fbfd96ae5daa,36,43),(0x16c0bb4bae2bca68129,38,48),(0x2b15a91a7b8fa84c7c7,38,54),(0x1bd01a528b3d8132944,38,55),(0x99ccd99eb42f400aba3,38,56),(0x4038546e16fbf5815298,39,45),(0x414b4221014afce23d7a,39,46),(0x5f524b0e24313c5bcb1,40,53),(0x6e00c5965ff79427139,42,53),(0x30a441035c494f5bd0e,42,54),(0x66193c84388a7c2da6d,42,55),(0x5f14da0c853dc099c18,43,44),(0x114c811ca5355bdee820,43,45),(0xcc2a9400a168e9c9247,43,48),(0x319f2ce74f947ffefbd,43,51),(0x25768f3e289df09b2fd,43,54),(0x98ec1fd6896738de5bf,43,56),(0x8313ac7fe57b8acddf03,44,44),(0x42f975dd792aa2a0f9da,45,45),(0x113a333c8b59d90f6bcf,45,49),(0x42a29e5a1edcb18efca3,46,52),(0x1876d7d72df3a7618eef,46,53),(0x11f3b0e26748b3626677,46,55),(0x258e05b726c06bc337d8,47,48),(0x22a93d88a760ef106d21,50,51),(0x91ab34c19e6d50e6d22f,51,51),(0x7060233cdddc688b7e34,52,52),(0x1e046616eeabf3391507,52,54)]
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
theorem conclusion : AffineWireTree.Solves t3000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3000

namespace W113Vega13.C08.N3002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x19e552614f5b2d1f8ec084a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x13547ca46918af06537bc7e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1390201330130012706]⟩,⟨2,0xfff17a223be31bea357e98,0x1101001210001,[.raw 2 0x177ddfd 21 0x139013401330130012e012c022402230211012702]⟩,⟨2,0xd88ca48a1a84b48af7dae2,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0136022204]⟩,⟨2,0x301e8e27b279aa2b36d980,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x18f30a38cc0e8237b6e81e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x144676f5456a5a45c7f55b8,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040136022204]⟩,⟨2,0xb9a3eabb5829dcc599bc72,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x8d16e6201facdcddd86e8c,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xbb51ab778531d08132b534,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x4c37d43eaf9555e8066fc0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x63c32cc20cef9c4b4bdb2a,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x226604615f8f5c11017eea,0x10110201110,[.raw 2 0x3dd7f57 21 0x127020139013401330130012e012c022402230211]⟩,⟨2,0x121cf9b119d9ca6382ae312,0x1001010100211,[.raw 2 0x1f777f5 8 0x132020138020304]⟩,⟨2,0x1e4a67e7281249e708c28a,0x1001010121100,[.raw 2 0x1f7775f 17 0x1360222041e3501293c240a210c1d550b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3002.length) := [(0xfade72d2a653e1ee5cf28,3,18),(0x1394d719777ba4e43754910,3,26),(0x5af74ff929fe0e8a49c40e,13,48),(0x1f5c5a335041b055d898160,13,57),(0x2b256c9c86e0d0ba3c9cd0,14,43),(0x1c78862416543578e8ecf1e,14,45),(0x235b1f7769cc398015a7ab6,14,57),(0x36485efd0be50859fefba64,15,36),(0x91fdb6a183c4d206aafdd0,16,31),(0x336b4a3762078db76283fc8,16,36),(0x1b69bb61e6f866ec1a64ca,16,43),(0x32b166ae6910939daa2f028,16,45),(0x61d7fa9b3a1a9eb45f5984,16,51),(0x5addca61e160f8e3031f28,18,35),(0x9c517e9eb165dbb6a0a71c,18,44),(0x194e693ecd45f5ae7dfdcc0,18,57),(0x177d505859960e9bf46e9b2,19,57),(0x625edfc48c725c3f9ca5234,20,46),(0x2e56bf8587cac1ce71bc16,20,52),(0x15244ec7384fd978a1b6c7c,22,45),(0x447271c7dfc1c883797214e,22,46),(0x27464af2b30e6183ebb1ade,22,50),(0x20044a54af17187e603a77a,22,54),(0x196b655958a627053d2fd4,22,57),(0x15d5cc830d6d5ce683736fa,23,44),(0x11276a55075792c8a46dc8,24,43),(0x14ec61c377f5660dddd3d9e,24,46),(0x70e36b305d0377ca896cb8,24,54),(0x119700c40e992e3e3806ea0,24,55),(0x719aca4cb066f7ef5066e0,25,29),(0xb043fcaa0286492a76b1fe,25,44),(0x33a51491c46d36322394728,25,48),(0x23949b8ad7000c90da62dfe,25,54),(0x1a46d163d80c338dd2cfa86,25,55),(0x12c228bbb0194b63bcb730c,25,57),(0x191f5db9e46c3c5105d10a0,26,36),(0x99636bc9f74bafe968010,26,43),(0x1aad8802741b3ef6f14e5e4,26,46),(0x1ffd29668fa3c2a7af845e,26,55),(0x1b89c28a12e059a682df7c,26,57),(0x344c50e084d7d9a837d128c,27,36),(0x6c86f81e1bde0327b5f850,27,54),(0x354a8af003951c854c51604,29,36),(0x4efa3e46853bb5f76534598,29,46),(0x17e935379555e9dbd43a79e,29,48),(0x23b0ce2a70d1fcd685ff11e,29,53),(0x79a31b345919272f67ed5c,29,54),(0x31dee1bcb4a6f320dd55cb6,29,55),(0x52aa5e566e9a3ab5619fd06,30,48),(0x38f86e8a2200c90f8cf8b4a,30,55),(0xb052f664e4a16230a89b6c,31,31),(0x3f30fac554c93b9ae404386,31,48),(0x468c1fc62959e4a555c1870,31,53),(0x3bbe6d70552ba92387ca646,31,57),(0x1377c15f7050ff24adb8766,33,45),(0x393cb55ded93f05564e402,33,57),(0x35997e2cdc1aabffe98f2e,36,38),(0x12c3f347c1c3fba22de6d,38,43),(0x293a65f54760cd174a4953,38,48),(0xc44f9cd53a0ef840745e1,40,43),(0xbcbac70023065f10a2067,41,55),(0x8ae0bde2cfed155384f26,42,50),(0xba15ff5695fa08b3e63148,43,45),(0x673dfaf11793e467fcaca5,43,48),(0x1f90381c446729a9c29b01,43,50),(0x116828c3f7953606ea8b91,43,51),(0x45a93323528257e9aa46d6,43,52),(0xdf06d27c13e285537c5511,43,57),(0x45c2cb4d7803a553288233,44,44),(0x2429f7fd62f317a2c819926,45,51),(0x412c07fd7d9bb330b6bd9a4,46,52),(0x7bcffd06cd3f0eced0ad20,48,54),(0x16327a537efeb513e9824b5,49,50),(0x868a4acbb829a2f7e59d1,50,52),(0x12f352c0ff16f2f28aa4e12,53,53),(0x5fc9fc5be2ac4570039311,54,54),(0x1975d8f722f06f547802f72,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3002

namespace W113Vega13.C08.N3004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x354d92fe6a2461aaf2,0x1101001210011,[.raw 2 0x177ddf5 23 0x53a0a3505320a23041302120211020e0a011413013902]⟩,⟨2,0x5a52c826779d840003c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xa0e6a4c2466d08b6092,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5bcc161a10f2101528c,0x121101010001,[.raw 2 0x375ddfd 26 0x19394b3832313230012b0128321d0a1c0a181e1201c815012d02]⟩,⟨2,0x131a1824a150238dd04,0x110101020011,[.raw 2 0x35ddff5 26 0x1e3501293c240a210c1d550b013a013601340133012f0127020d]⟩,⟨2,0x51970617b9fb5ae7a,0x120101010011,[.raw 2 0x37dddf5 19 0x1e3501293c240a210c1d550b013a0137013106]⟩,⟨2,0x41e2fae5ebaf6b98c38,0x110101021011,[.raw 2 0x35ddf75 23 0x53505240121021d011701100f030a0f013a0138013206]⟩,⟨2,0x7d21a2ebb3525febbfe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x27422f878741db3f0e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x3d07f597599ed0cf00a,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x7c70f471734fc6a5c0,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x12dce44c03b1d55b950,0x1001010120001,[.raw 2 0x1f777fd 15 0x193a012b012a190701380203020106]⟩,⟨2,0x5c58b86f6b553c17e8,0x1001010121100,[.raw 2 0x1f7775f 26 0x13a013601340133012f0127020d1e3501293c240a210c1d550b]⟩,⟨2,0x40cef2ff0ba1ec7ef52,0x110121000111,[.raw 2 0x35ddfd5 19 0x1938012b012a141f0a1b0a190a104b0f013a02]⟩,⟨2,0x1c867529806125095cc,0x1001010100211,[.raw 2 0x1f777f5 8 0x132020138020304]⟩,⟨2,0x5ac1841c2f89d74cee,0x1020010101110,[.raw 2 0x1ff7757 26 0x12d0219394b3832313230012b0128321d0a1c0a181e1201c815]⟩,⟨2,0x3ebe3a2541897131bbe,0x20110101100,[.raw 2 0x3fd775f 25 0x13902053a0a3505330531052e052d041d02120211020e0f15]⟩,⟨2,0xb756f85942c7175b04,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13902053a0a3505320a23041302120211020e0a011413]⟩,⟨2,0xdc16153843324f9570,0x1121001010011,[.raw 2 0x177ddf5 25 0x53a0a3505330531052e052d041d02120211020e0f15013902]⟩,⟨2,0x89f964aaa9f8111b194,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13a021938012b012a141f0a1b0a190a104b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3004.length) := [(0x19ab1f90115d675bcb84,3,16),(0x267151102cf9de6a9f2,3,43),(0xb6d19077218bbf7480e,14,50),(0x2426c23f785cc0589d0,14,51),(0xbc3fc1b69da8be882f6,14,54),(0x6d183d0d78fa2b2348c,16,31),(0x284f1a4b9f98777e81dc,16,36),(0xa55ab292ead7b49398,16,43),(0xaba152fc2807e25ce96,16,45),(0xa234e15ebb221c0024c,16,50),(0x176e82055aa8129c9556,16,53),(0x5e860b0386f5787f458,16,54),(0x2b7048a89d99b74ce534,17,36),(0x1046bce2872ff23f760,17,46),(0x1c23463acbe979e6dc0,18,18),(0x276b8492859569cb7f90,18,36),(0x65b362b9d981ea6abbe,18,48),(0x138baadc23a9a51f4eae,18,50),(0x3b5e74649d27d4f644e,18,51),(0x33c9d7a7210bfdc5b07e,18,53),(0x6a1918f63b420ca323e,18,54),(0x168a7a0c677c4977ea3a,18,58),(0xf9327927fff1447b10,19,19),(0x1a216084c04e7637104,19,36),(0xa0c832ed3a81a0f322e,19,54),(0xdbfd307d8130e5ada06,20,53),(0x7da3ac76f1ed03084b8,20,57),(0x52b66c5acdd6b02d03a,23,58),(0x63a9b17e778e905a4be,24,46),(0xc3e383f6b895221383e,26,46),(0xa0cf224c01207525704,27,46),(0xb1d6bf9839b67e466a0,27,48),(0x15925905e90b4130b8ee,29,53),(0x3750e015295c0a4c90c,29,54),(0x1a745b1b0d5dbb2ad7a,29,55),(0x69387fbe79b29c388b2,29,56),(0x6810c710140f3d369b0,30,36),(0xe7f9e89a1815d1cecde,31,46),(0x152daf3162144f37bd40,31,48),(0x120dcebda5de3fb4a8e2,31,51),(0x25b3569142ca09c3e912,31,53),(0x393136993c1a538517c,32,36),(0xcb73532efa664294bec,33,46),(0x122afc63e96f259293a,34,43),(0x1255f7af6aa321f8e7e0,35,36),(0x249d0c1eb8562ac6b4,36,42),(0x42b278f52dd46b1e8a22,36,55),(0xa88750b5bb365e15b5,40,50),(0xc2f3b33190d316cca7,42,50),(0x168978d7e31803a5b2e,43,46),(0x14710878f98b0b5dad9,43,48),(0x33f8e104e0d03b6bd1,43,49),(0x6b99898b53e49bf2b4,43,50),(0x3fc2901dabe2399f11a,43,53),(0x5208eb8b814a9ff7af7,43,58),(0x2b8284feb61bb743c07d,44,44),(0x74630541e6f4820998f,44,48),(0x194bafe67dfabb564c97,45,45),(0x254ad07f55db7c2b2614,45,49),(0xa2f9d11c1c321a3518b,45,58),(0x1ef792aa6bf78f4c121,46,54),(0x7560d7e36777233384f,49,52),(0x204428d145d0b64c49ad,49,53),(0xaa830ac65c7afc8ae2b,49,54),(0x1e62915cd0be3a190450,50,51),(0x39b220177d2648f4d8a,50,53),(0x2a6f15b1347c6da7f60b,51,51),(0x17861933c4042695bc70,51,54),(0xed638020b99a5017647,54,58),(0x10ae32237b61626a26f8,55,58),(0x15edc43a4d3a2aace80c,57,57),(0xc4efbb453f887607131,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3004

namespace W113Vega13.C08.N3005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,69362,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x21684,0x121101010001,[.raw 2 0x375ddfd 26 0x19394b3832313230012b0128321d0a1c0a181e1201c815012d02]⟩,⟨2,145,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x2a7de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1c795,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x27084,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020136022204]⟩,⟨2,60430,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,14046,0x1121001010011,[.raw 2 0x177ddf5 14 0x13501330131012e012c0a013902]⟩,⟨2,64420,0x1101001210011,[.raw 2 0x177ddf5 14 0x13501330132012e012c0a013902]⟩,⟨2,56395,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0136022204]⟩,⟨2,0x1b2ad,0x20110101100,[.raw 2 0x3fd775f 14 0x13902013501330131012e012c0a]⟩,⟨2,36539,0x1001010111200,[.raw 2 0x1f7757f 8 0x136022204013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3005.length) := [(11334,0,0),(22338,0,1),(22262,0,2),(22637,0,3),(22999,0,4),(22339,0,5),(22197,0,6),(22833,0,7),(22483,0,8),(22576,0,9),(22610,0,10),(22560,0,11),(22725,0,12),(11439,1,1),(22862,1,2),(0x151e70,1,3),(22111,1,4),(22817,1,5),(22811,1,6),(22363,1,7),(22689,1,8),(22694,1,9),(22826,1,10),(22392,1,11),(22215,1,12),(0x183ff8,1,48),(0xfaa6a,1,50),(0x1fc55,1,54),(11410,2,2),(22461,2,3),(22109,2,4),(22780,2,5),(22797,2,6),(22305,2,7),(22733,2,8),(22689,2,9),(22932,2,10),(22304,2,11),(22223,2,12),(0xa2ea2,3,3),(22778,3,4),(22397,3,5),(22298,3,6),(22747,3,7),(22459,3,8),(22422,3,9),(22613,3,10),(22672,3,11),(22766,3,12),(0x996d5,3,18),(0x8524d,3,25),(0x56c73,3,44),(0xc90a8,3,46),(0xec427,3,50),(0x32fd21,3,53),(0x3bd19,3,54),(0x41c6d,3,58),(11683,4,4),(22154,4,5),(22052,4,6),(23136,4,7),(22285,4,8),(22360,4,9),(22153,4,10),(23001,4,11),(23222,4,12),(11487,5,5),(22910,5,6),(22265,5,7),(22790,5,8),(22738,5,9),(22633,5,10),(22365,5,11),(22061,5,12),(11548,6,6),(21970,6,7),(22947,6,8),(22958,6,9),(22917,6,10),(22059,6,11),(21926,6,12),(11531,7,7),(22315,7,8),(22281,7,9),(22455,7,10),(22845,7,11),(22906,7,12),(11374,8,8),(22697,8,9),(22513,8,10),(22488,8,11),(22387,8,12),(11365,9,9),(22508,9,10),(22439,9,11),(22371,9,12),(11284,10,10),(22694,10,11),(22687,10,12),(11290,11,11),(22573,11,12),(0x18f8eb,11,53),(0x1bd66d,11,54),(11550,12,12),(0xc8faf,12,36),(0x204c9,12,43),(0x187779,12,50),(0x6aa6a,12,54),(31892,16,31),(0x46902,16,35),(0x108a50,16,36),(0x1defb,16,50),(0x3c388,16,54),(49680,16,55),(0x78b39,17,36),(0x61b7b,18,53),(0x2e717,19,53),(0x57d00,20,36),(9085,24,53),(6250,25,43),(99945,25,51),(40675,29,35),(0x39430,29,44),(72865,29,48),(0xddd64,29,53),(0x878cb,29,54),(80798,31,44),(0x42e92,31,48),(0x52bb3,31,53),(10143,34,43),(0x1e086,35,49),(0x1173a5,36,44),(0xafb5c,36,45),(0x3a504,36,51),(0x4c20f8,36,53),(0x10354a,36,55),(0x425b8,36,56),(0x55309,39,48),(17457,43,44),(22180,43,45),(71315,43,48),(2908,43,51),(25602,43,53),(0x6c444,44,44),(0x5a9c8,44,48),(0x40ccc,44,51),(32725,44,54),(0x272bc,45,58),(0x2c25f,46,50),(0xa4fa8,46,54),(0xe29f5,46,58),(0x79d7c,47,48),(0x68055,47,53),(76631,47,58),(0x42d20,48,56),(0x19686,48,58),(0x36df7,49,53),(0x18f6e0,50,53),(0x5241f,51,51),(0x23455,53,54),(0x279a4,54,54),(0x482ce,57,57),(0x54154,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14463,![2,1,2,1,-2,1,3,0,-1,-1,-4,4,3]),(611,![24,10,20,5,-18,7,33,1,-10,-10,-40,37,30]),(378,![17,-21,-21,13,40,-25,-36,29,-16,-16,-10,17,31]),(21,![4,-14,2,2,-2,-31,21,-27,7,7,20,-21,40]),(2242,![0,33,22,17,-23,-15,-16,6,-26,-26,40,8,4])]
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
theorem conclusion : AffineWireTree.Solves t3005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3005

namespace W113Vega13.C08.N3008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,1861,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x4ac5a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x2c271,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1380201330130012706]⟩,⟨2,98014,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x292e3,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,78188,0x110001020011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,42785,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1e1e0,0x1001000111102,[.raw 2 0x1f7f55f 10 0x134020304012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3008.length) := [(974,0,0),(1603,0,1),(1319,0,2),(1017,0,3),(1570,0,4),(926,0,5),(1360,0,6),(590,0,7),(651,0,8),(1067,0,9),(1870,0,10),(1071,0,11),(655,0,12),(540,1,1),(1474,1,2),(784,1,3),(1775,1,4),(1057,1,5),(1069,1,6),(683,1,7),(1286,1,8),(1010,1,9),(1237,1,10),(980,1,11),(1010,1,12),(0x521b24,1,36),(1413,2,2),(1422,2,3),(253,2,4),(1245,2,5),(1424,2,6),(927,2,7),(1524,2,8),(2198,2,9),(1121,2,10),(544,2,11),(1634,2,12),(485,3,3),(1532,3,4),(1162,3,5),(0x11f2d6,3,6),(1123,3,7),(1620,3,8),(1023,3,9),(1077,3,10),(1210,3,11),(1215,3,12),(0x18f5ce,3,25),(0x33613,3,31),(0x22ce9,3,43),(0x4b34a,3,50),(645,4,4),(1188,4,5),(1269,4,6),(1448,4,7),(371,4,8),(965,4,9),(1694,4,10),(1509,4,11),(823,4,12),(550,5,5),(1438,5,6),(1284,5,7),(1443,5,8),(1053,5,9),(1286,5,10),(1521,5,11),(1057,5,12),(368,6,6),(1237,6,7),(1405,6,8),(1492,6,9),(674,6,10),(725,6,11),(1775,6,12),(0x176218,6,24),(0x10918f,6,29),(0x35347,6,31),(0x336b38,6,39),(0x13dbcc,6,44),(23234,6,47),(742,7,7),(1671,7,8),(889,7,9),(972,7,10),(1569,7,11),(1319,7,12),(718,8,8),(1746,8,9),(1007,8,10),(1240,8,11),(1662,8,12),(647,9,9),(1351,9,10),(1192,9,11),(1132,9,12),(397,10,10),(697,10,11),(1461,10,12),(565,11,11),(1666,11,12),(484,12,12),(27046,17,43),(70190,17,56),(24521,19,56),(3125,20,43),(29719,20,55),(0x1929d,21,56),(39465,23,56),(0x134a48,24,36),(6104,24,43),(0x822b6,24,48),(89451,24,52),(0xdf7f0,24,55),(0x8549b,24,56),(74220,25,44),(0xc96b1,25,48),(49003,25,51),(0xb4abf,25,52),(0x208d6,25,53),(0x75dce,25,56),(35052,29,43),(0x8a1cd,29,46),(0x48548,29,55),(0x584fa,29,56),(2349,31,31),(98676,31,36),(0x36b20,31,45),(0x7f057,31,48),(0x3e86c,31,51),(0x51270,31,52),(0x521d8,31,53),(0x5aa3f,32,55),(0x20a6d,32,56),(0x47849,33,45),(0x474fc,33,55),(0x401e8c,36,39),(0x9b04f,36,44),(0x244e9b,36,47),(0x73ef0,36,50),(0x2dbb7e,36,53),(0x25a8e7,36,55),(1570,38,43),(60782,39,46),(0x2130ff,39,48),(0x124c08,39,52),(0xa8ed5,39,55),(4803,42,56),(0x23f72,43,46),(0x203b9,43,48),(0x3906b,43,51),(898,43,52),(0x1db88,44,53),(0x5346e,44,56),(0x620b5,45,45),(0x3295a,45,49),(0x4b78f,45,50),(0x164aa5,45,52),(0x73aa3,46,46),(0x1161c3,46,49),(0x15585c,48,53),(0xa19f3,50,53),(0x3f67b,52,55),(0x46c56,52,56),(0x89364,53,53),(0x1c2426,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26787,![1,1,1,1,0,0,2,-4,1,2,2,-4,1]),(80729,![1,-1,-3,-1,-2,2,3,0,2,2,-1,1,-4]),(847,![40,12,-25,-12,35,-12,-7,-21,-28,-20,12,-1,-25]),(1199,![18,9,40,-3,-11,-6,5,-20,1,17,6,-19,-1]),(442,![27,30,9,0,-25,-30,-29,8,38,-40,-13,27,22]),(2701,![6,-30,7,-25,40,5,-31,-13,21,-6,-24,-25,17]),(3758,![3,16,-12,23,-25,25,-26,24,-14,33,-28,-25,40])]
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
theorem conclusion : AffineWireTree.Solves t3008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3008

namespace W113Vega13.C08.N3010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1a8e6e92ef73c8ca4991ae,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xd46b64d56802e9a9f554c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x35ecce89c42f2688a094ea,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x45be62d4adcec403bbdda,0x1021010000111,[.raw 2 0x1f77fd5 29 0x1310214390a360a3505330530142e0f2c1e241020021d021014032d19]⟩,⟨2,0x3eaed50c2b5417f30e176,0x1001010121100,[.raw 2 0x1f7775f 17 0x1390202041e3501293c240a210c1d550b]⟩,⟨2,0x4d637f7f8e60d9670dc9b8,0x1001020111000,[.raw 2 0x1f7f57f 27 0x139020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x20e89b512e933bf7f1b9f0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x20ce7a68be9a1b56b4b58e,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0139020204]⟩,⟨2,0xda922100801277dc9b6f2,0x1121001010011,[.raw 2 0x177ddf5 21 0x5390a350a330a2e041d02160211020e0f11013802]⟩,⟨2,0x1ce47908bbf77d68f7370,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206012f02]⟩,⟨2,0x1af18889232ce0fabe8718,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013902]⟩,⟨2,0xcb4dfd5b988ac397d4aa8,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e020138013501330131012c0a]⟩,⟨2,0x5981fd608314fc3e0e08a,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xe41e2eab19984a64ab818,0x120001010011,[.raw 2 0x37fddf5 27 0x1350205392d380a33233105300a2e0128021d0e1402120e114b17]⟩,⟨2,0x15e0503ca45bd622f1f310,0x120100111100,[.raw 2 0x37df55f 14 0x138013501330131012c0a012e02]⟩,⟨2,0x202601f358885b7fcec76e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc9c481613e6562a32e650,0x1001010200111,[.raw 2 0x1f77fd5 29 0x1320214390a360a3505330530142e0f2c1e241020021d021014032d19]⟩,⟨2,0x96a7d8eada248038855bc,0x121101010001,[.raw 2 0x375ddfd 31 0x196387d33323101af307d2e072b022832240a2001961d5011039017012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3010.length) := [(0xefd471b28bfc066a581574,3,25),(0x1381b3baa1ecc83ba3fd78,3,31),(0x156ce6d793d0041fa2db50,12,43),(0x84018e82e1e462acf5d2c,13,51),(0x43eaec7c230a8318b13b08,13,55),(0x141ed955a2e74cb92c98e8,14,31),(0x6b5ea8f4a845ca1bf67396,14,49),(0x253bada05e8737066983d0,16,31),(0x485de8085d3b75b4f4ff0,16,33),(0x13ef11a78f54b64ebe718,16,45),(0x3c5123015885217e91470c,16,51),(0x2c33ad230b9eff2ca068e0,17,18),(0x6988eba1c730eff144d70,17,19),(0x696cfa3d84aa67320999d8,17,25),(0x5e08498a64c3c4b6ac602,17,43),(0x32a1429a5e9963b9470aec,18,31),(0x87f2f712afeed8f7b4c6e,18,53),(0xe16cb936df1f8c48f5f84,18,55),(0x14308490e7b86eba000224,20,25),(0x2b91454b51a28d7d230d24,20,53),(0x69c4d60fb14e88b2d65a48,22,36),(0x783e041d6a9a4b91efee26,22,45),(0x4c19490c24751409ee658,22,46),(0x3af5c2da3daeedbc59786,23,48),(0x16afbcd91c1d11a68a12b6,23,53),(0xc0e55257544b5b6c0e706,24,48),(0x2a1f0fe50c30985337ac88,24,57),(0x2f3b848e4be46bed5094ac,25,29),(0x205a4b4bb1735a797fb84a,25,48),(0x3f54103c10ac7e580569fa,25,49),(0x6748cabf4371c53b786c8a,25,54),(0x46fcf2f22cd1ae853d04a4,25,55),(0x42cb1092293e0ad5313b82,25,57),(0x448dd3bec333ab272da2c,26,46),(0x3c6f8bdf4c6b5ec0b39ad2,26,53),(0x20d8aad44032e59e9fc472,26,55),(0x2c2026ecd0662a10fe4414,27,46),(0x57832550e64aa092c56f34,27,48),(0x8ae0fab4a2a2f6f9c9830c,28,36),(0x1ba6fdfe9d882a781c61e6,28,53),(0x9b2101d7177e94efc7528,29,30),(0x4f021bfbcfd1f177f6e154,29,48),(0x3289c0e391a950ba512cae,30,54),(0x2c03b4b7a3bf0be5a3fc8,31,31),(0x467262855190910a5b221e,31,48),(0x6468514a6589caec2d7bc,31,53),(0x5430515c9df7b4d7cb06e8,31,55),(0x177f6d7bf369a7fdd5bf88,32,36),(0xa98382d5d30b5f0a89652,32,46),(0x8434ab52c6af24499c960,32,54),(0x733909fea81a5ee58935f8,33,36),(0xccee77c5a6214789eb866a,33,53),(0xe58fd6a115d38c17147a6,36,38),(0x56efeacc830cf1aa63d32,38,55),(0x327294cc2e88e7faed87e,38,57),(0xd7458a8b556a21bcf0617,40,53),(0x48301a8ad93ce45301ae3,40,55),(0x25951b166a0c5f83e74e2,42,49),(0x1daa334c87163be6d07f6,42,53),(0x35e73c3f4eb75d5e896ac,43,45),(0xca4ed4eebfbe235e1b9e,43,46),(0xeee256e62cf58b0b2e23a,43,48),(0x4051461a1e511dea4f1e6,43,52),(0xf182d9702c26068882272,43,53),(0xc1bf663e1f94e46dcab7b,43,54),(0xb30b23e960235a9c83b0c,43,55),(0x2901fdd1012848281dfd24,43,57),(0x6ef557adccf9dc301d6eeb,44,44),(0x96002d1b7ef320080d87e7,44,48),(0x26cfe2519bc2b6222aef61,46,52),(0x1a876026c5378262cf17a,49,50),(0x1115f0a218491dfe50987f1,51,51),(0xe38f3f39a4078341822ef7,56,56),(0x564880e9aa522c24724b0a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3010

namespace W113Vega13.C08.N3011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb3786b444523f86fbde,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x8b2f7e61d0a5d2a2cc0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x4e804cf597cf4d3a812,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x81a14fd0579cc7af2c0,0x110001020011,[.raw 2 0x35fdff5 26 0x13502012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0xeebc779de3d412560f4,0x1001010111002,[.raw 2 0x1f7757f 11 0x1937012b01261907013902]⟩,⟨2,0xaf0a64da8564591ab68,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x14c976c1b0483b82e92,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x8d5cd9c2d4d92de7ad0,0x1121001010011,[.raw 2 0x177ddf5 25 0x53714350a33053105300a2e021d0218021404110f15013802]⟩,⟨2,0x643fa9683943349b53a,0x110101000112,[.raw 2 0x35ddfd7 11 0x139021937012b01261907]⟩,⟨2,0xd95b5d44e456de7900,0x1101001210011,[.raw 2 0x177ddf5 19 0x5370a3505320a2304130411020d140f013802]⟩,⟨2,0x3ceac439b3e038df4ae,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12e020138013501330131012c0a]⟩,⟨2,0x115d158e8494bfce156,0x120100111100,[.raw 2 0x37df55f 14 0x138013501330131012c0a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3011.length) := [(0x1812403cb4337071060c,1,14),(0x1cb276620e1bf25ffab4,3,23),(0x3c90c5f7a1d05adce70c,3,25),(0x12ba74f4525a0afd7798,3,44),(0xbe1f7600174eb4bede8,6,17),(0x8f567a125b3fc678888,13,53),(0x349b874b667eca87988,14,29),(0xd77c5407201d0c72c88,14,46),(0x28e8a8dbd5175c0b0976,14,49),(0xcda8f9bbeb6840ff360,16,31),(0x19d41978f1224e70a6,16,43),(0x96634d2e3a54a8d0f82,16,57),(0x637677c8affeac3b3dc,17,17),(0xd01fae00ab7030416a8,17,25),(0x2ac1d2844e838d0cb230,17,36),(0x7cdc573c0b075e0b8f8,17,44),(0x1ec396dae0fd23580aac,17,45),(0x1a44ec04888953a7f33c,17,46),(0x908b3cca90b6e6fdda0,18,24),(0x1edbe0816b536dca7708,18,53),(0x8b7d8d00e9afd0d9d40,20,25),(0x1f9b5345b416d279b97c,20,36),(0x33a48d643cc8fd5aac54,22,36),(0x28524dba33870b97012e,22,53),(0x525ac324fd523b4ab6,24,43),(0xa7e0aa3ccfe0d3b0812,24,46),(0x33fa68a742f8dad8fa64,24,48),(0x25895890d72050d1da8c,24,52),(0x8d71e2f485e3675139a,24,54),(0xce9878fc86acce33d7c,24,55),(0x9426fbd3785927ee966,24,57),(0x1055114878fbdf0f3aa8,25,29),(0x5543262c552c0e8b220,25,46),(0x7009d7a40b9db8806fe,25,48),(0x6ae5d68c07c46e4bbac,25,51),(0x82e3a5ca2a04a7dffa0,25,52),(0x14ca88eb4230291d0814,25,54),(0xf3a9e90105714e31144,25,55),(0x2e7bfd73efb599fc9b8,26,55),(0x32495e0574620f38ee,27,57),(0x11d388389e4de971239a,28,53),(0x103e7ba0b79b0579e4d8,29,31),(0x651c7597f3475c004bc,29,50),(0x142fb7c32d834251f124,30,48),(0x863fe191a317215e54,31,31),(0xbb312a13453aacc9472,31,48),(0x129d740317d92a5432e6,31,55),(0xf8b21fc2a239dfae3f0,32,36),(0xa3341e9f6034b2170f2,35,45),(0x4dec2ce97208ec41994,36,43),(0xb417c39e4975b1d7002,36,51),(0x465dafd416134999756,36,52),(0x3a14a8feb6ed45e8258,36,54),(0x4e3202bac21d13c83ce8,36,56),(0xc0c58559e247085a873,38,55),(0xe03def17ee9e48f60b3,39,48),(0x2927885a6d9fbff89ce,40,53),(0x20f83e6f2db6eb89d73,43,44),(0x5b313146609cfe94c82,43,45),(0x74e56777cc32ec2b032,43,46),(0x2f23457943468707077,43,48),(0x6b3e9715a163105bf98,43,51),(0x3140267ca90c8bf60ac,43,53),(0x41b1566960554e7fc4,43,54),(0x40126513eb840d78c46,43,55),(0x248e4cea2d500ff75c3,44,44),(0x82491297a6559a6fd347,45,45),(0x650d2e46ef3914b0ef9,45,55),(0x27e359a0d927d4873c7,46,46),(0xe2be38a1149bbe381e6,46,52),(0x956206a4f126ae065e0,48,48),(0x1e759042768441170249,48,53),(0x316bc886e79276dc11c6,48,56),(0x18e0179a61e8d47987d,49,50),(0x4b17138095019016ee0b,49,57),(0x7231c860ea67accbed2a,51,51),(0x1a897cfb4c42cdfaa280,51,55),(0x10146297b315fa230131,53,53),(0xb21d67cbe19bdb6d8a24,55,55),(0x2f1de35c91f70e4d47f6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3011

namespace W113Vega13.C08.N3014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x399c4eaab55e569e75eea,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xa8654573c4b60b77d9fa4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x307623e9412576f2b7866,0x121101010001,[.raw 2 0x375ddfd 29 0xf3823370f3405311930052e0128181d041c0618041704125f19012d02]⟩,⟨2,0x7cdb195d00a1fb2af1120,0x120100111100,[.raw 2 0x37df55f 31 0x233805370a362835053405330a300f2d0a2c012628220c201418461b012e02]⟩,⟨2,0x254f2972a9baa329fa19a,0x1021011000011,[.raw 2 0x1f75ff5 31 0x12e02233805370a362835053405330a300f2d0a2c012628220c201418461b]⟩,⟨2,0x8af967a798457bea2d0cc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x70cf109494397d238f72e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1f86a6a7d16b6af822cbec,0x110021001011,[.raw 2 0x35fdf75 15 0x139020537053602190618020e0a0b]⟩,⟨2,0x1906de7e06d42cd7bfd292,0x110001020011,[.raw 2 0x35fdff5 26 0x13502012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x1b451e80cf8caef907e0e,0x110011001012,[.raw 2 0x35f5f77 28 0x13902643803f434022b072a039024501d501828171e141e1104bf15]⟩,⟨2,0xd3ce9ad407aeb4fe483f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x150a893a361fb319b4442,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x232d7e51fcbaffa82f3e2,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa39053705340533052d1424021908181411012f02]⟩,⟨2,0xd26af070f79f67fa9ebd8,0x110100001112,[.raw 2 0x35dff57 19 0x138020537053405330a30052d06190417140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3014.length) := [(0x10a37066688895a33515966,3,48),(0x1dd133a1ffc72011b5754,6,42),(0x317f5871497bce6382f548,13,57),(0x10d583468abda535c12992,14,53),(0x31115552eb0919d418783e,14,56),(0x1e1590e8cf1efe070f974,16,43),(0x2738f82d70c28b31a47804,16,56),(0xa00cd7e4271f2d1bf80f8,17,17),(0x28a92ff08c8f8a85e03378,17,36),(0x53b0d061a3add905b50ca,17,50),(0x1cc182b240443db33f880,17,56),(0xfcbfc2fd75dbca6777ec4,17,57),(0x1a26c0b5a365b5842ba81e,18,51),(0x2b7c7451428433f90b8356,18,53),(0x1009a61a59c7d12987dd2c,19,53),(0x7dbe229b033c054edf534,20,50),(0x365bae5933824b75cdce8,20,54),(0xcec141122a956f3e1bac,21,36),(0x107bae746598815c077ee,21,50),(0x1736f597061db606cb324c,21,55),(0x17e2525e2c2dbbf94b4b78,23,54),(0x17bf8e59cdd85198b18ccc,24,24),(0x5bcc77c45af858b2fe700,24,43),(0x1763d9b3cec37aad846224,24,54),(0x78fbf13726b73cd6ccb30,25,25),(0x644da72bdd264523345e4,25,36),(0x450dac8d4a9f2729aa30e,25,46),(0x9dc26ca50ce0c36e9f92,25,51),(0x1c7e86ada60b0ac4da9acc,25,53),(0x252fd524b1d12ba3373ee4,25,54),(0x12e75db09e0ca1818ffbf8,25,55),(0x1d1dc62eb1e547fb2b7f0,26,36),(0x9b9682229168162a2cb1c,26,54),(0xe3e71f7a9684cf9e86c42,27,56),(0x99ed9dbf541bab84fa9f4,29,53),(0x82801ea00bf4ad3fc5a9a,29,57),(0x1ec3f85e3a326dad148f00,30,56),(0x140a27001de7cf1b481d88,32,54),(0xefe0cd6564f9146225ed0,33,48),(0x2a44139e26dccf5a28d85c,33,53),(0x214f627d3ec4df2f210108,33,54),(0x6e01eaae62671a5ba7b4e,36,38),(0x109696fe40ae2a3c33042,36,42),(0x30de504a07d946b54b67d,38,57),(0x15f5ef74d8eb2400d40cda,39,48),(0x5d07dde76c9d99da38457a,39,54),(0x4ab2a6c1bac645d1aa767c,39,55),(0x6266f8524d0ab2a3f6bd,41,53),(0x56f300a530353ac4bab0,42,45),(0x46029cdedd539380749e7,42,50),(0x575b5bcb7d30eeda3f954,42,53),(0xacae4d6288ef6b58741,43,43),(0x825b14af685f0e95dde8,43,45),(0x148b2ceea0d9b73673825,43,46),(0x475c7de1c00c7cdbc4ab3,43,48),(0x10dfa2ea7b62dae5a7d52,43,49),(0x1f190e1b43d189c146d9f,43,51),(0x267f9ac2be39e6db70bfd,43,53),(0x4467b9c78b2d6e36880ba,43,54),(0x60a6b19584d6c1ee3c2e45,44,48),(0x2c8368cd1a0bf3abe0fa10,44,51),(0x624d956a90b2ecb2217900,45,45),(0x35e59ccbb573add8b89853,45,46),(0x31d2b8c8d2a542006db5b,45,49),(0xc9735c0fdfac5f70380e0,45,52),(0x227da3e260e37a1937ad27,45,55),(0x623b8a2a91c26c63c50a4b,46,48),(0x81fe2b3fdee8730af61b95,46,50),(0x53fea982adbe33b7f04cfb,46,52),(0x6aa8055a17ac0e6b0c7ce5,46,55),(0x26d8718799ff74e10eab5e,48,56),(0x176d824396baccac4b7c05,48,57),(0x39709f8106584a5ff6dd62,51,51),(0x483b4df6fa4495a7009d5a,51,56),(0x366da4df15dc0eb4a99714,51,57),(0x10c69a724f29b4592337c7,52,52),(0x69d5bc1630498934207148,53,53),(0x662e96056648708dfe62b2,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3014

namespace W113Vega13.C08.N3016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa9e41530a3d76e5362a,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f0224040139020304]⟩,⟨2,0x101ae07dd5222c78f9c,0x110011001211,[.raw 2 0x35f5f75 8 0x13a020604013902]⟩,⟨2,0xd50ad4e132a8c63e94a,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f020139020304]⟩,⟨2,0x549a07aac3655503ee2,0x110010001112,[.raw 2 0x35f7f57 12 0x13a020134012e012c022408]⟩,⟨2,0xc68ada1bca382f35750,0x110010001211,[.raw 2 0x35f7f75 8 0x13a020139020604]⟩,⟨2,0x83f6ecd57e23bdc475a,0x120100111100,[.raw 2 0x37df55f 29 0x53923380536283505330a300a2d052c012632220e2012184619012e02]⟩,⟨2,0x71fea83e4aee5ed2208,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x3f754c75aa23b75e90,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x446671e0905684fb878,0x1001101110002,[.raw 2 0x1f5d5ff 12 0x134012e012c022408013a02]⟩,⟨2,0x9e2450d4de5053c9e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012f02]⟩,⟨2,0xd282690d598bbce73e,0x121001010011,[.raw 2 0x377ddf5 18 0x1350131012c0601390130012d022402030a]⟩,⟨2,0x5df88e93ca18d2244e0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3a043868dfd98d12904,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9c1f4341121153cc28a,0x120101010001,[.raw 2 0x37dddfd 18 0x13901350130022402030a0131012d012c06]⟩,⟨2,0x1c9769066b775708d6c,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x79a5294a8b3b6f50190,0x1121001010001,[.raw 2 0x177ddfd 16 0x139013501330130012e02030c012702]⟩,⟨2,0xb94b926c42b1a8d16a,0x20110101110,[.raw 2 0x3fd7757 16 0x127020139013501330130012e02030c]⟩,⟨2,0x1f793b10da5197c082,0x110100001112,[.raw 2 0x35dff57 19 0x138020537053405330a30052d06190417140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3016.length) := [(0x51209c9d89e3ae1ee584,1,17),(0xe6de8586f6cda9f664,1,32),(0x243a7d6394f9b0d1196,1,42),(0x29f9f1997c88a7cadbe,3,40),(0x2831f784b85500da9f6,14,45),(0xa988df460d3dba36cc4,14,46),(0x2701569678d40adbada,14,50),(0x28ce9fc4a6511922da00,14,53),(0x27e8feeb5e672fa1be3c,14,56),(0x21a6979f8b92dd8436e,16,43),(0x1449549f4ad338f3d52,16,54),(0x2e6b68e50f66e6aaf3c2,16,56),(0x31a41ca913816311960,17,17),(0xcf5994ee4690cf13882,18,44),(0x765b85e65315a276da6,18,51),(0x25a2cfcea4d7edd00cd4,19,53),(0xc7476926d7df97c4df8,20,25),(0x54c5c5d25e91b7fd0598,20,36),(0x222c4a115c0c65c79fda,20,48),(0xb5720fdb1ef9ae6b902,22,45),(0x1a68b98688b3d4447aa4,22,48),(0x11eb3c43e20d266aeb4e,23,48),(0x8b8fa05827216c5d134,24,25),(0x33c03bc0330a973e06b0,24,36),(0x1c4fbd31ae88a96ee5c,24,43),(0x1e26a27f4d913c9178ec,24,46),(0x2ddc1d420912acf7794,25,29),(0x25657aa27ea528c7f02,25,43),(0x32bb113d102e341c6fa2,25,46),(0x15774955d4e69301e8a0,25,49),(0x736f42c37b66d4fb32,25,50),(0x270c698ce29523d3aae4,25,54),(0x4fc02156d4dae802bdc,29,36),(0x10e7dd3cbdac090f43a0,29,53),(0xb512dbdac66c5be7dbc,30,30),(0xe92dfb73bae216669a6,30,54),(0x32cb3d8b26b040b5378,30,56),(0x2701569678d40adbada,31,44),(0x680ce91866355fe5ca6,31,45),(0x3ed491219cd6f34439a,31,46),(0xfc8f4bb2b89fb015bec,31,47),(0x26d3f1f619253da03c38,31,53),(0xa517e2166706259f234,32,47),(0x258b3de52f7c88905bc,33,48),(0x62c82a05342a986dda2,33,53),(0xf7822a7cb9114e6d3c8,36,39),(0x45eada964ae095dea3c,36,41),(0xed0fcb7fe19274a8b0c,36,43),(0x1ea58cdd970d4bdf2a7,38,46),(0x43385003dc939d79335d,39,39),(0x2424019fcf69d53875f,39,48),(0x3e7e3aab286adc897e3,40,53),(0x1821b88bc1932b207d5,41,53),(0x15f8ac67af1c23e6d55,42,53),(0x7d271097c2bc6ec9d92,43,44),(0x138bfbf2552be84b1cb,43,45),(0x47d84e8b9f633b68dd1,43,48),(0x7374f558e7e1e471571,43,53),(0x5dd0e2a108e05b69c7,43,54),(0x99fd7c035acdb5795cb,43,58),(0x1ca42be9fb2e59fcd3a3,44,44),(0x1a8376132c7d7af452e0,44,55),(0x1e540f1a69732fd89e9f,45,58),(0x20eae9f7263a5d91712f,46,48),(0x7a8d469c8ce73608d311,46,58),(0x8ddfa0ea049cafb883c,48,54),(0x5666794d1c630f6387ad,48,56),(0xd4db91ab7160d4fb385,51,51),(0xbfd175ed8e4f962f95e,51,54),(0xf929e959e5b1b900dfe,51,56),(0x23162dbffadd741b3f0,53,54),(0x538a8db06b1538b3158,53,58),(0x16522c500cea6392db07,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3016

namespace W113Vega13.C08.N3017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x60a33ec5c412974ca38,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f0224040139020304]⟩,⟨2,0x77b964c800efa5978f8,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f020139020304]⟩,⟨2,0x1fdf7a9001957653266,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x469b52f2c0c1cd7fbee,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012f02]⟩,⟨2,0x974628a8d2a04215284,0x110210001111,[.raw 2 0x35f7f55 33 0x4a638048d2f152b012801e61f0a1d0a1b141a01d21801dc100a0f08e517013a02]⟩,⟨2,0x2f33154e777f13883a4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x11c322856d0bebccb10,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1f9aa6a5c775e75b2a4,0x1001201110000,[.raw 2 0x1f7d5ff 33 0x13a0204a638048d2f152b012801e61f0a1d0a1b141a01d21801dc100a0f08e517]⟩,⟨2,0x1a9d3c4d2aefe4de892,0x120100111100,[.raw 2 0x37df55f 29 0x53923380536283505330a300a2d052c012632220e2012184619012e02]⟩,⟨2,0x6b3512c22bdb8e25ca,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x3f8b8f5a13fbe35378a,0x120101010001,[.raw 2 0x37dddfd 25 0x193a1938193719351930012b012832244b110131012d012c06]⟩,⟨2,0x2764b8f8005a81f834a,0x121001010011,[.raw 2 0x377ddf5 36 0x1350131012c06503a55380a3705340a33783001a52d012b019624201806170a11018219]⟩,⟨2,0x10b0fd87be3d29bfdc2,0x101201111000,[.raw 2 0x377d57f 8 0x12c020131022404]⟩,⟨2,0x20d5915a17e28e8a8a8,0x110110001102,[.raw 2 0x35d7f5f 41 0x6b93803903309b03003902d112b012a012805ee2401b41f02ca180a0f09e217013a01350132020308]⟩,⟨2,0x32b9d857899084a8d9e,0x110110201100,[.raw 2 0x35d7f5f 16 0x1330130012706013a01350132020308]⟩,⟨2,0x3ee6aba5e75b63116ee,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13a0135013202030801330130012706]⟩,⟨2,0x43f7f3041875da525da,0x1101001210001,[.raw 2 0x177ddfd 16 0x13a013501330132013002030c012702]⟩,⟨2,0x115934810cdec565470,0x110100001112,[.raw 2 0x35dff57 19 0x138020537053405330a30052d06190417140f]⟩,⟨2,0x1730256098033c8ea4,0x1001010101112,[.raw 2 0x1f77757 23 0x132020304193a1938193719351930012b012832244b11]⟩,⟨2,0x221e5fff60a949d3656,0x110001020011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x8300dc4b28fcaa6876,0x110001021011,[.raw 2 0x35fdf75 28 0x1350203043239323719321930012b01290a1b141932181410019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3017.length) := [(0x8008aff262ff7d0bcce,3,38),(0xb0fd1594a4e32ea546,3,41),(0xa4bf7291521c8c2c1ba,3,43),(0x30bc189bf1d28e3df6a,11,43),(0x54c4fd7c5f4ca6b7b98,13,35),(0x40ce3881f3e22a8f04,13,43),(0xd26a0a2c53ce6738890,13,45),(0x442859dfe1cb77bd5fe,13,48),(0x4e4d8d9c14848ec1e20,13,56),(0x218095dcadb49c6bcf2,14,46),(0x8476a2dd5ee2a38a948,14,56),(0x525b776720ec2b89278,15,48),(0x221a2fd394e539a4b58,15,56),(0x1b02771e8c9a9325828,16,43),(0x15f3b17f26b33b2a156c,16,45),(0x766a519304aa6c434b4,16,54),(0x21adb8288d5efdaa6204,16,56),(0x778243f68d71ef8f340,17,17),(0x1a4011eaba1c0d9e67b0,17,56),(0xf9dd51ba40b34597bae,17,58),(0x7c65387e3400c5fff18,18,51),(0x1e0abf33dae0044e3574,19,53),(0x84e2e79f342c844e4e8,19,56),(0x10fa37db211c34282424,20,36),(0x14dae0b00e73ea1e8466,20,48),(0xb040fd8d34c246ebf0,22,25),(0x2780610983ed374dffc,24,31),(0x3fe9240ed250f6d55d5c,24,36),(0x1b88fbced6f96ec71b9c,24,39),(0x7a2befabbe0a174896,24,43),(0x2f2ef1b56a1aecddb32,24,54),(0x4ea0fe8f7851791e148,25,26),(0xd4ab84633e98c9e872a,25,46),(0x41c29f3b06b63352fd4,25,47),(0xe82380c770024b08040,25,50),(0x17116650af8c37e60b66,25,56),(0xecff5b738364d603b5e,26,46),(0x2f6f2bd54e69196bce0,29,31),(0x7e9ec0a6a542865f0d0,29,44),(0x40d17dcb8e6cfd5dd28,30,53),(0xbc4e26829fb6182b80,30,54),(0x6964fe765958bc5b2e6,30,56),(0x178a29a3ac1260f42b34,31,45),(0x17b25613b7bc8e224990,31,47),(0x1e1f2d5b5309f8d0466e,31,53),(0x1ad0bd5da301e1fc97ca,31,56),(0x70f6dafb1b97396129a,32,58),(0xba3bedc699d4afaec4a,33,48),(0xc7177e66a62dd7ccd20,33,53),(0x23fb555450c5a0e81a,36,38),(0x524ee2d6292109d9b90,36,43),(0x75225e2970238e163,38,48),(0x487133f2f2598619d9,38,53),(0x19937789ba6e2097c8df,39,39),(0xb00a3dbec8746114b4,40,45),(0x53fc72b3c0ccc929e5,40,48),(0xb52f684bab21b020e2,40,53),(0x1412998f8e37ddc7f54,41,45),(0x2417f3fb595c051c8dc,41,48),(0x3052656309cec3b0c89,41,53),(0xee1eae83c929f4ee76,42,53),(0xba08598f2828b518e0,42,56),(0x28ef0ba697e9cbebb0,43,43),(0x7abf4dbb402c828368,43,44),(0x33cbc8c0349b856af8f,43,47),(0x192dceb6ab9f6201152,43,48),(0x7dba40ddb47b564c9f,43,53),(0xc27e68efbd9e8eefa04,51,51),(0xb3c29a02a4c1f4ae65f,57,58),(0x1de71bb11d646b7991c2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3017

namespace W113Vega13.C08.N3020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x76bfbcb116847160,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x301628caf9e34c80,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x6e63513373c3bbe0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xdc7fa968a07d8678,0x1000120111100,[.raw 2 0x1fdf55f 27 0x7d3801963301962d062b012602ac243c1f0a19781803c213012f02]⟩,⟨2,0x703d1ba387717e8,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x47f65dad0f4b4dd8,0x1101001210001,[.raw 2 0x177ddfd 27 0xa3a0a3805360f3505330a320a300a2402120611020e1917012702]⟩,⟨2,0x634d46fbad389560,0x1121001010001,[.raw 2 0x177ddfd 27 0x143a0f3705350a330a300f2e021d02110210020e020d1917012702]⟩,⟨2,0x540a8d343df6a518,0x110001020011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x133f4fc946d3fad0,0x110110201100,[.raw 2 0x35d7f5f 14 0x133013001270601390135013206]⟩,⟨2,0x15aad7169cf64bd8,0x1001000211001,[.raw 2 0x1f7fd7d 23 0x13a020538233705361e3201291a1e021b021902104613]⟩,⟨2,0xd139901d7fe99618,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13a021937012b012a141f0a1b0a190a104b0f]⟩,⟨2,0x5bda485c3c086010,0x110010200111,[.raw 2 0x35f7fd5 14 0x13501330132013001270a013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3020.length) := [(0x134c139dc2a4aaab0,1,25),(0x7bc26562f4a568b0,1,30),(0x420b86c50dc1d8a0,1,31),(0x2406dbe5dd8978bd8,1,57),(0x1a8541edcf867f420,3,13),(0x2d73cd1a4b42260,3,43),(0xa9c6a6f20fd62928,3,56),(0x3952fda2d55816a8,12,45),(0x3716eca6d9771144,13,53),(0xe2f7b426edd154b0,14,14),(0x192977106116cfd0,14,50),(0x286e25a5a74c9bc8,14,51),(0x196e9ed7ad9aa818,16,43),(0x28b9c37c1635058d0,16,45),(0x1593f639d9be0c6e0,17,50),(0x6a2337fd3181c2ea,17,53),(0x1db5bb7539d645998,17,57),(0x1b32754d2faff4670,17,58),(0xe84b59db0fb55982,18,53),(0x1c88df1b65ec85e20,23,58),(0x5c86bf4d77eca0e0,24,25),(0x328afd087a0c27a0,24,31),(0x5c32f6b25695bd870,24,36),(0xbba260482e7dd30,24,43),(0x4e7f6c0d9f404a98,24,48),(0x17d22d333f0a95248,24,56),(0xedc7dc8f18060b78,24,58),(0x2d25e0880be5e5e,25,53),(0x1297850f9dcba9b30,25,58),(0x277115161a78450f0,26,36),(0x89408b8584c6250,26,46),(0x1d24562ea399868,26,58),(0x57749d19a345ad0,29,31),(0x92b3896710f00fe0,29,36),(0x1aab4d52acae5390,29,43),(0x16ddca194e4808fe8,29,50),(0x7c842c603734908,29,56),(0x86c48fcfe2335530,31,49),(0x8a8abb4b9f61fec0,31,51),(0xcf61d36dd6972be4,31,53),(0xf8bf967c897a05f8,31,58),(0x12dd644d9ba2a6a60,33,36),(0xb32ce2232e90b690,35,46),(0x3e3cc14ceb30d1340,36,39),(0x97d5261e19e8628,36,43),(0x93e569a77d7f461e0,36,55),(0x1eb3efe12841cd07,40,53),(0x6988f60ebc6f62d4,43,46),(0x3bf8eadc0d251b5c,43,47),(0x84dad7952593764,43,48),(0x58f56f22b1b4ea38,43,51),(0x43e82c85d459c664,43,58),(0xf2c6f3229a133534,44,56),(0x57afbd97c1d0aad4,44,57),(0x545f6e78e198b1c,45,45),(0x190c276b739397a68,45,46),(0x2d5410f9569d75d58,45,53),(0x2ffdfa3469ad6874,45,54),(0x73654177af2f5684,45,56),(0x1a0219892e3c9eda8,45,57),(0x81bc3cc03a12ad4e4,45,58),(0x1e61768068e2ddfce,46,53),(0x1484722ebb72a69fc,49,50),(0x179bc32a73b00fc0c,49,51),(0x2c7e4ac0e961bfd50,49,56),(0x528e687651324ec8,50,54),(0x915a22ff3f839634,50,55),(0x5c05055e4e6747fd4,51,51),(0x9b775bdfc4a4390,51,52),(0x5b85fc3bacfcee9e0,51,53),(0xbaf80682ba50bf80,51,54),(0x47f4c653fee3d53e8,51,58),(0x416a5f034b2a67e2a,53,53),(0x168858062538f0037,53,56),(0x6cbc6910fa086edc,53,57),(0x2dcf24819f59b8038,55,57),(0x254eb02b6b8c5cc,56,56),(0xa41d822ff1e341d4,56,57),(0x17c7b018c3731fe30,56,58),(0xa41a2223cdfa653c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3020

namespace W113Vega13.C08.N3022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x31534e8b7affeea637a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013902]⟩,⟨2,0xc1f4451c7eed248004,0x110010001112,[.raw 2 0x35f7f57 11 0x13b021939012b012a1907]⟩,⟨2,0x2531deca5dbe2aa398a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x12fb4a69352f1149af2,0x110020001111,[.raw 2 0x35fff55 38 0x13b0202c53a02c53908813832363230322e0b2a092905ee2401821d0298186e1714130cd91b]⟩,⟨2,0x6ed4434ea37afbb7ae,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13902013b02]⟩,⟨2,0x12e7a42d1ca21432016,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x605b3e06124d300a0c,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12e020a3b19370a3605340f330a30142d192c012b08140a032317]⟩,⟨2,0x861260021e21feabca,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x787ab594ff3dfbe5d0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x7d3801963301962d062b012602ac243c1f0a19781803c213012f02]⟩,⟨2,0x18eedb0e4bfbe0bd39e,0x121101010001,[.raw 2 0x375ddfd 30 0x1af371931019630062b01284b1d0a1c051b05183714411202f717012d02]⟩,⟨2,0x6a25692983b9acd97e,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1340224020306012f02]⟩,⟨2,0x27029e7b940c3d9a80,0x120100111100,[.raw 2 0x37df55f 27 0xa3b19370a3605340f330a30142d192c012b08140a032317012e02]⟩,⟨2,0x11afd79425d4767e872,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x314d492cd6157c7a10,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013502]⟩,⟨2,0xfe4591244c96576d04,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x139013501320601330130012706]⟩,⟨2,0x5dbd1221a914ee66b2,0x1121001010001,[.raw 2 0x177ddfd 14 0x13901350133013101300a012702]⟩,⟨2,0xc2d763755f9e8d3413,0x120001010011,[.raw 2 0x37fddf5 21 0x135020539053705330a300a240218041604140f11]⟩,⟨2,0x4ce6f3e5adb8442073,0x110001020011,[.raw 2 0x35fdff5 26 0x13502012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x228bba2d273c235dfe,0x1001000111102,[.raw 2 0x1f7f55f 10 0x134020304012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3022.length) := [(0x465469800e016c635d8,1,17),(0xfebd812f05911bb53a,1,42),(0x32d0f4b34c8fbd1ce4,13,43),(0xdfa6ad21386d4d4d38,13,52),(0x4c66c8cbc52d943f8bc,14,53),(0x375efb3552575bb8b70,14,59),(0x31184d9201df633f8,16,31),(0x594895e103775a59ea,16,43),(0x7bd794e9e8f02cc2786,16,45),(0x30007605ef866eb9ec,16,53),(0x1dc03096834246ed2b4,16,54),(0x1414755c0a4f893558e,16,59),(0x68ffd03b5602c90725b,18,53),(0x5d148a04d66310c3d30,18,59),(0x2830e827a57e97e1b4e,19,50),(0x1ad82dd9c549385fb4,19,51),(0x51d4cf5e63074dfb2a,19,52),(0x4bc4ce35af8dc1bd750,20,48),(0x41349956014e740cf2,20,56),(0x11928cae645fe225a50,24,31),(0x743716340648e8ae8c,24,43),(0x1bc115a4550301c32a4,25,29),(0x3a2f17ec860f16d480a,25,49),(0x48626e35d1d2d448db,27,53),(0x35fe8eb94fca0b43ea8,29,31),(0x30acbdb39e7f43a9fc,29,43),(0x18320345bf3f42e981c,29,44),(0x6a004e98e1550d3dbe,29,48),(0x7bfd37efe709e5bc599,29,53),(0xea51f70147171f528c,29,56),(0x1ac7d3e0c077f3bb7c0,29,58),(0xb4f779c5f19f5c441e,30,54),(0x1168268447845ff7fd6,30,57),(0xc3ecbbe30f31fced8e,31,44),(0x277620acefca9eca7d8,31,53),(0x75ee5942a2fb59edd80,31,56),(0x1d1dcb0c9edf3ab6e34,31,59),(0x8f07e0e164a2d273e0,32,36),(0x9958bfcf1558b7351a,32,54),(0xa1a9b4c26362ea24fe,33,56),(0x4409c51819043402252,33,59),(0x131f9ba4cc09136926ba,36,39),(0xcc4734bbab848e44d0,36,43),(0x1125411fc5cd456eca2,38,57),(0x7afa2fb40eb147cd8ec,39,39),(0x688208116fa62c2176e,39,48),(0x392228df528ab78ec18,39,56),(0x943c2591b42e196ce16,39,58),(0x1de467a3020d5b7d79,40,57),(0x5492151dbf95251d68,41,57),(0x3d4f79810edae705fc,42,53),(0x3463a5558ebd2be02e,42,57),(0x4da0b5ebcfd139792b,43,46),(0x5b6a1107712ff3415b,43,48),(0xafe9f3ab833d64d9db,43,53),(0x17c20f93221d1b269e0,43,54),(0x1f8a22ace32c68b5b2b,43,56),(0x1faf6c0eb634340c522,43,57),(0x24ee1bb2008942ab3ae,43,59),(0x3c651bc3e462d1048f,44,44),(0x881ed9ac6517178027b,44,57),(0x4a6b1b3ec3d20565de7,45,45),(0x6ebc611f95f3bef901c,45,46),(0x1ed89816967932c2537,46,52),(0x41d07e975f15f75731b,46,59),(0x41b57c61870dcffb54d,48,48),(0x2076989fb70b289d922,48,55),(0x29453c5c2c1877af358,49,56),(0xf60a20f8b8c3aa89341,51,51),(0x7fab5ad00ae2768189e,51,54),(0x4e5179bcac648bcf720,52,56),(0x12132e5c01ef4d20a15a,56,57),(0x25255280e4d2596add2,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3022

namespace W113Vega13.C08.N3024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x7270c1283782e57ab6a,0x110012001111,[.raw 2 0x35f7f55 12 0x13c013a0132040308013b02]⟩,⟨2,0xec5fa670584a27f6732,0x110012000111,[.raw 2 0x35f7fd5 12 0x13c013a0132020308013902]⟩,⟨2,0x39a1e99c5599b9a174e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1ce643a0a17d10e705e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x4c627ecbe352bfa73ac,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x44826b79f37466ebfa6,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x2114e2c8436aa53c868,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x6b39c5ea28854f683c2,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1340224020306012f02]⟩,⟨2,0x7f6044155396ba9ba52,0x1000120111100,[.raw 2 0x1fdf55f 27 0x7d3801963301962d062b012602ac243c1f0a19781803c213012f02]⟩,⟨2,0x2ce8a2934f40b7233c0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7e48dc40462abe3598c,0x121101010001,[.raw 2 0x375ddfd 30 0x1af371931019630062b01284b1d0a1c051b05183714411202f717012d02]⟩,⟨2,0x817577ddc5c6aeabd0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b02013c013a0132040308]⟩,⟨2,0xfe4936efbc9733b524,0x1101001210001,[.raw 2 0x177ddfd 14 0x13c01330132012e012c0a012702]⟩,⟨2,0xc6240c6f66060095cb6,0x120101010001,[.raw 2 0x37dddfd 39 0x4f13c193b02de37193619310293300d2b032809b024141f01821d6e1478120aad1b012d020904]⟩,⟨2,0x3cbaf12156e63e2a08,0x101101211010,[.raw 2 0x375dd77 14 0x12c02010401340130012d022408]⟩,⟨2,0x82cbb6d2cbf370d5644,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13c01390132060133012f012706]⟩,⟨2,0x8a0c8ed79860697996,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x139013501320601330130012706]⟩,⟨2,0x88ea336e3f67be487a,0x1000100110102,[.raw 2 0x1fdf5df 10 0x134022404012f020304]⟩,⟨2,0x48285b78b405d7e954,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xd6aa5d035d87a5f7e2,0x10110201110,[.raw 2 0x3dd7f57 14 0x12702013c01330132012e012c0a]⟩,⟨2,0x917581c4e15cfc21dc,0x1000100111112,[.raw 2 0x1fdf557 12 0x13402240203020108013002]⟩,⟨2,0x1446ccb38ae10a37092,0x120001011001,[.raw 2 0x37fdd7d 32 0x13c020304053b053a0a3855370a3655320a310329021d02184614021001b919]⟩,⟨2,0x1f3dd4190994287fa16,0x120001011011,[.raw 2 0x37fdd75 33 0x1350203040f3c0f3b0f370a360a3405330a311e300f2d012a1424101810143c1b]⟩,⟨2,0x20c5d3e9abdcb8e076e,0x110001020011,[.raw 2 0x35fdff5 26 0x13502012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x67840357736f108912,0x110001021011,[.raw 2 0x35fdf75 35 0x135020304193a3238019637193619330196321931012b012a05290a1d01961802f719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3024.length) := [(0x814a0075ec42a25216c,1,19),(0x1abfb0971c3821f114e4,3,14),(0x7755e11a0dca7603af0,3,40),(0x79d931e2c56c4fbb880,3,42),(0x4bd4342ed705b51b620,3,43),(0x1aca207f1e33958660e4,14,50),(0x113fd89a83f4c0bef314,14,60),(0x3991483b6c501429006,16,43),(0x30471021c98164dc1b1e,16,45),(0x640edb07108d0784fea,17,51),(0x42f896d6ca70dcef5ae0,18,53),(0x18908c112b7d20cd0a3c,19,51),(0xc9360bcd159d498b856,19,53),(0x1c9b869325f753393e28,20,36),(0x20afc2887ffa29837cac,24,31),(0x2168e0f5d5299b405f9c,24,36),(0x21b091dd9842e09b2ea,24,43),(0xb76933328d9822b986a,24,54),(0xc484836810f2175a2f4,25,46),(0x209a6b843b383e295048,25,49),(0x1ddd502cd50e0b3198c,25,54),(0x10c6fcd3c6ae85edc7de,25,57),(0x814ac138f130cb549f8,25,59),(0xae6d289f7691dec4f70,26,36),(0x2f30ad106101d64972,29,43),(0x31a444a489993d3dfbc,29,44),(0x451fb1f9dc23c4d424a,29,51),(0x1c5a47cd22abea5ff00c,29,53),(0x115c1990e2ebcb809c18,29,56),(0x50e211d968ab02da820,31,47),(0x3ca157586ab5b4a1a60,31,49),(0x59bdcb700c70cd736dea,31,53),(0x236a80df1db354e4440,33,51),(0x95cdbefb6bc5f9e30974,34,36),(0x60b28baa365d955c6da,36,43),(0xb5734486e6731fc2002,36,44),(0x2f10f4c7a81326c9f2a6,36,45),(0xda5e394810867bfea34,36,52),(0xe29284ca9af1eb4dde0,39,54),(0xa5e27ba21dfa9a1bab8,39,58),(0xa0383817e8c7b3378,40,60),(0x14fda7ce393dfe1e779,42,53),(0x15bed274223729750fc,42,60),(0x37a8891036377c8c92,43,43),(0x2fc159043a31f04fbaa,43,44),(0x1380e3d04805a8aa9c8,43,47),(0x1b5ec41d56f41458b36,43,48),(0x74c14cf40385a7a7218,43,53),(0xaa064375a9cca6a87b,43,54),(0x6e9af0660c0773ac06c,43,56),(0xbaf28dfcafc32626b34,44,44),(0xc54fae1293a8be2646e,44,51),(0x3bdc714b9bccddc6362e,44,59),(0x858b6f25b740037a931,45,46),(0xb04d5d047fa88338828,45,48),(0x1de2db4670f7d22a0627,45,54),(0x9e75d1c82f1d158400c,46,50),(0x52defe5169afcb4370d1,46,60),(0x25df72c9cf9300436c8d,48,50),(0x248010a89b7106bc7945,50,50),(0x444308e9330b944192f8,51,51),(0x282320b075e68974b38,51,57),(0x21c26181e7e84e865020,54,58),(0x4a2ddeae0c850a1eac58,54,59),(0x1ac838ba8c0c1579fc65,57,57),(0x5855925b009f212a210d,58,58),(0x3e0f3faf3cebc3843023,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3024

namespace W113Vega13.C08.N3026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3d0e15d80fda7fb8739a0,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13d0201330130012706]⟩,⟨2,0x7bceaeb0ea8463bf871c2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13d02012702]⟩,⟨2,0x5bf7f6e2010e5c9706402,0x1101001210001,[.raw 2 0x177ddfd 27 0x233d053b193819351e341e332330012a0a24462316127817012702]⟩,⟨2,0x25671adab635db7dc3ab6,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1cf7baacd764b2b03d8ae,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4e73604e54b30ff7cc4a,0x121101010001,[.raw 2 0x375ddfd 30 0x1af371931019630062b01284b1d0a1c051b05183714411202f717012d02]⟩,⟨2,0x84753ddebbdd23d0ad978,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x42e26d9e83b49a5cdc6da,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x231f84e39160d66e3a7fa,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x85caf5e7a53884d9af9a,0x1001010121011,[.raw 2 0x1f77775 39 0x2de3d02c53602de2f02c52d192c102b0128141a019619028418141414100af80305ee1b013702]⟩,⟨2,0xa894879c286da6b8d1aa,0x110101021100,[.raw 2 0x35ddf5f 25 0x137020304193d1e36192f192d012b021a0c191618020d3c13]⟩,⟨2,0x246fe58c002904b1ab402,0x110001020011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x63697e1a930da39c0e6,0x110001021011,[.raw 2 0x35fdf75 33 0x135020304193d193a323802ac3732360293321931012b012a0a29028e18058a17]⟩,⟨2,0x2e56db1b9cd48c4dd3c2c,0x1001000110201,[.raw 2 0x1f7f5fd 8 0x13402013a020304]⟩,⟨2,0x1a24e47dd74b4c3c81a46,0x1001000111201,[.raw 2 0x1f7f57d 8 0x134020304013a02]⟩,⟨2,0x372303bbf754a4a7f90ae,0x1001010201111,[.raw 2 0x1f77f55 31 0x1320203040a390f380f3714360f350a30052d052c0a240420041802102319]⟩,⟨2,0x3d36b18fb089b16482c8a,0x110010201111,[.raw 2 0x35f7f55 16 0x135013301320130012702030c013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3026.length) := [(0x3787627f7413a25ae381c,3,26),(0x252781ef995592c082212,3,40),(0x1525d64e92ee98ce8407e,3,41),(0xf8a8b3e3aa0e70e04c34,14,43),(0xc06b16c18d352692dd318,14,61),(0x7bbc6a3213f986f1e5fb0,15,45),(0x1fa73eea66e0c903e8b94,16,43),(0x4fd54f30859b5f88b9890,16,50),(0x2ba215f692b493c9e3868,16,54),(0x40d36481cca460258f2a,18,43),(0x1b3f0d937caa9bd5ec142,18,45),(0x68d7aa1c22ada59c38234,18,53),(0xeae7188e558ef35d2f52c,18,61),(0x1065dd7d1d77f929f95b4,19,61),(0x75f234a51c04cc93833d4,20,45),(0xfb06aab233f9a48a737ba,20,46),(0x68a63368b3fc4d12250b6,20,50),(0x7eb7eb88842c807ebe8c,22,43),(0x50140e006ce77c1082a5c,22,45),(0x33a02c51eb9a0f47c9350,22,61),(0xde58f4642a70dcebd914,24,31),(0x159180daafe2b158eb4620,24,36),(0xf63c93326695b4600e7e,24,43),(0x93799a0c9996a5a97fe12,24,46),(0x8190226be6e7f3e07e32c,24,48),(0x1851c396f0b760e52936fc,24,50),(0x212824f0d5295886ff3fc0,24,57),(0x5cb3804853861063b9d4,25,29),(0x5b5830401fe3f5d17e218,25,48),(0x50e8d274c14bfa1ed60dc,25,61),(0x63af4ac54ec846a7f672,26,43),(0xeae34e763dc85001d8f00,26,46),(0xd177e285ad53f8dcfa70c,26,61),(0xcf21aabd2776d0398150,29,43),(0x789075f7b4cc455b0b2f0,29,46),(0x74e4d14ae7cf1a7fb2338,29,48),(0xb3a43732aa81c9c0941a6,30,48),(0x683268b17de6bc74460d8,31,34),(0x1a81353afab56b914c6b80,31,47),(0xccdc3a3b908863c3cb746,31,51),(0x28a57f8732a61703dd00,31,53),(0x3e7cb31fd1a62b08878fa,31,58),(0x6ef7a7f07b76c0611f0a,31,61),(0x290bcc204c3b6e2ac78ee,32,53),(0x250e5f0316d73c8709d48,33,48),(0x1dce2987e25ae2f470d3a,33,61),(0x98c2283d6a841570ef3aa,35,55),(0x4993bdf484d0c39bf09d,38,45),(0xf7973f7c278b7db55c9f,38,48),(0x3d92c5f53764a06a774a,40,43),(0x4eb77f9f4ea71653e08b,40,45),(0x338f166cf83ead6638af,42,53),(0xa4d3c00d92c0c8709876,42,61),(0xddb4ad7a4dd35c5cb2c,43,43),(0x224dab46efcdac8cdc228,43,48),(0x1ac90ce072ede1aa30a49,43,52),(0x4102005894549dc4610d,43,54),(0x4a43c48ceb4574ba0c37f,43,61),(0x157bcb6957a34ee7560355,44,48),(0x17740d141e0c609c0c8711,44,56),(0x142a10c8f28106c86019fe,44,57),(0x161925675d3bd834588e30,44,59),(0x1efbb1778c0bda8c938c52,45,49),(0x4111acf7349e55c811fb0b,45,51),(0x2be43bb50722f12222b87d,46,49),(0x8753c10a24a37753ed6d2,46,52),(0x5c201dd931d9dad1b5fb5,49,50),(0x27d2bdaa6a3c3f59d7e3ed,51,51),(0xe8015b75a56bceab8930,52,52),(0x33b2af506e33ff4016b62,52,55),(0x6d536d65b0d124601e281,52,57),(0x1692d4a07a37e6269e5a39,52,59),(0x12ea99f50c31c2522bbcc,54,54),(0x343412df745b7d60db427,54,58),(0x1698c93b1dff463f02a502,54,60)]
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
theorem conclusion : AffineWireTree.Solves t3026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3026

namespace W113Vega13.C08.N3029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x38e298e683bdd596e07ee72,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2f86317be4378e3f8925398,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x16a1bdfc34aacf894ba0136,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x82d40277f2236a597082e90,0x1001020110001,[.raw 2 0x1f7f5fd 35 0x5a3f503b14382d3637335f3201b9303c2d082b3224201802125a0c01f01b013a020304]⟩,⟨2,0x801bd161fc14b0986f4630,0x1001020111001,[.raw 2 0x1f7f57d 31 0x323f28390f3619332d325f30282d042b1e24101806121e0c7803781b013a02]⟩,⟨2,0x3e4c35feefe4f14a81a2a16,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x50c7cbb57a566e238626e94,0x1000120111100,[.raw 2 0x1fdf55f 27 0x7d3801963301962d062b012602ac243c1f0a19781803c213012f02]⟩,⟨2,0x9cef6d21d88c1c46ed2622,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x424944643c2415463c63fca,0x121101010001,[.raw 2 0x375ddfd 26 0x193d4b3732313230012b0128321d0a1c0a181e1201c815012d02]⟩,⟨2,0xce99c1e203a38f22fda95c,0x1021110100100,[.raw 2 0x1f577df 32 0x4b3d643b1937323619347d313230022a03261e180a14141001e1190135020304]⟩,⟨2,0x151a60f18ba733994a3c5fc,0x110101020101,[.raw 2 0x35ddfdd 24 0x7d371934032b022a01280a21141f0a160a12019613013f02]⟩,⟨2,0x182883f84536a782ec58d14,0x110121000101,[.raw 2 0x35ddfdd 37 0x7d3d7d380293370293347d33193204a630042b092a06d22402841f3218320e079d1b013f02]⟩,⟨2,0x84768203cf6878aac6daaa,0x1101001210011,[.raw 2 0x177ddf5 21 0x53f0a3505320a23041302120211020e1411013d02]⟩,⟨2,0x2f00249a1b50bfc9c574fce,0x1121001010011,[.raw 2 0x177ddf5 27 0x53e053914350a310530021d02160411020d140c0a031917013d02]⟩,⟨2,0x2cddead46c7ba7b96b4a0,0x11011200011,[.raw 2 0x3d75ff5 14 0x13d01350132012e012c0a013302]⟩,⟨2,0x342b57009f0236baf852f2,0x120100111100,[.raw 2 0x37df55f 14 0x13d013501330131012c0a012e02]⟩,⟨2,0x1f0b4ee0c20b1268872eab2,0x110010200111,[.raw 2 0x35f7fd5 14 0x13d013501330132012f0a013902]⟩,⟨2,0x2302d3016dbce8023df33bc,0x110010201111,[.raw 2 0x35f7f55 16 0x13d013501330132012f02030c013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3029.length) := [(0x6be08a0941189d17611b6f8,3,13),(0x1d790ef3e7ee44798341c98,3,14),(0x20b03ac4429e91a038340eac,3,19),(0x1443730aee1ba3b52251269c,3,31),(0x3f91977d26860e454e148d2,3,42),(0x3ec3c0587b1fc7564eb1720,14,14),(0xdff13d4e5bfff77f59666,14,46),(0x6e68e8046098297713a41da,14,49),(0xba6d552760d11292baa12bc,14,51),(0xde85ca17ee2bf29dc5e5612,14,53),(0x8df928f3e00c911f3ea9cc,16,43),(0xe82490db032398b86a6b7f0,16,45),(0x162b7cb909c0dfd8ccb79a0,17,57),(0x4b0d41ed867d7876d33755c,17,62),(0x13490a165a063054362052e6,18,53),(0x1393d588ce6369c1e97a86f8,18,63),(0x9eddc7e4d33e491b7b057a,20,43),(0x7b110bddbcdaef4266460fa,22,48),(0x1963d2b5e39c3b4bde5dcba,22,51),(0x191d224ec6674a22106397e,24,57),(0x9305233343770fdba5bd7d8,24,59),(0x48b1f37b7767444ebae4bf2,24,60),(0x70485833566ccf6340b8a90,25,49),(0xebde24da8b9d494cbf70c22,26,46),(0x130e0e759ea262dc4265286,26,48),(0x45f2088c4a7d8747120ea4,29,31),(0xf9fb0dcd60763f6d18d51e,29,43),(0x90392d0d5ef0ff3a6dc2c4,29,44),(0x76f6e871b99e74b5f47a8ac,29,53),(0x172e9a383bd6d8c055a93e4,29,56),(0x2a74bbd2582fd69aa18f08,30,48),(0xbb01e08ddbb07a16be6b38,31,31),(0x88de0d071448a69893cdf78,31,48),(0xb64ccfbec3ff43b7f0c2f38,31,49),(0x11e7105cf3a3741d699f24bc,32,36),(0x252edffef65574915581158,33,36),(0x1eaa946a3f04e795600648a,33,51),(0x5473d79cca7bdaa74a2f590,35,46),(0x527bd70536c482b2820f6a6,36,61),(0x6e84e251e2b275c61cd20c2,39,48),(0x53115ddf01927d9013fe46,40,53),(0x353c5ec33b8d30702a783d,43,43),(0x340e7128e2ef6fad73b034e,43,45),(0x1300ab8fe31573c01e8b328,43,46),(0x41e85735727c53db59377d9,43,48),(0x4b3901be6089697e53848b4,43,51),(0xe93d3f59c11abe88716b4,43,55),(0x1a3960acdb872aa05fc9296,43,57),(0x1ceca93de62239a1c487db4,43,62),(0x1b3cf34f29c978efcad2d32,43,63),(0x1c062edbfa3878fe4e47b533,45,45),(0xf52c7f8cc2679e6d3ffb29f,45,49),(0xe95d072f440dfd52980c58c,45,54),(0x1009e826a0bf91266e73a533,46,52),(0x10a8926c34948722de638095,46,55),(0x6ba52e99ff1f40989bd1d5,46,56),(0x7b3ba27795b587ea66aa2c2,47,48),(0x7212cee8af112557671c5bc,48,53),(0x9b1858bd4b4b79dc17ce77a,49,53),(0x668cfe77d40e42ad7e577,49,56),(0x269c17ac296496fd01bb3d8,50,51),(0x17ed545bb9ccac4719042f39,50,55),(0x28a374f24efe1a8c605995b6,50,62),(0x2cbaf574360dc36c8024afdc,51,51),(0xda45a92f238c93136041feb,51,54),(0x6be5c398611ca1e7e4a93eb,53,54),(0x5d850fee8ead856bcd19056,54,55),(0x3f1324ca179efc6ef82b86b6,54,58),(0x7b84e25f6b7d44a49dc7bf8,54,63),(0xc65c66a9c261383052afd7c,55,59),(0x10f00d9a801febfde42a0591,56,59),(0xaf765a10d0a48b829a1345d,57,58),(0xd23ebb0b32ecb83e314bbee,59,59),(0x93876c1b0532b613bbf3fed,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3029

namespace W113Vega13.C08.N3030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x22836,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x357e3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,26927,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,47676,0x1001010110012,[.raw 2 0x1f775f7 25 0x193e0f3c19300f2d022b041a0e19041404103c13013f020304]⟩,⟨2,3014,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,9713,0x110101000102,[.raw 2 0x35ddfdf 27 0x13f024b3e4b3c3230192f4b2d062b01280a1a1e1902ac0301af15]⟩,⟨2,0x2a2a1,0x110101001102,[.raw 2 0x35ddf5f 25 0x13f020304193e0f3c19300f2d022b041a0e19041404103c13]⟩,⟨2,78185,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,34967,0x121101010001,[.raw 2 0x375ddfd 21 0x193f1930022b012801261e1d0a140a116411012d02]⟩,⟨2,1411,0x1001110120100,[.raw 2 0x1f577df 27 0x193e193a193819371932032b022a012628180a147d150135020304]⟩,⟨2,74,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013502]⟩,⟨2,57320,0x1121001010011,[.raw 2 0x177ddf5 27 0x53e053914350a310530021d02160411020d140c0a031917013d02]⟩,⟨2,83840,0x1101001210011,[.raw 2 0x177ddf5 23 0x53e0f350a32052d052c021904120211020e1413013d02]⟩,⟨2,0x1e2dd,0x110010200111,[.raw 2 0x35f7fd5 14 0x13d013501330132012f0a013902]⟩,⟨2,81,0x110010201111,[.raw 2 0x35f7f55 16 0x13d013501330132012f02030c013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3030.length) := [(4837,0,0),(8689,0,1),(9031,0,2),(9735,0,3),(9524,0,4),(10059,0,5),(9390,0,6),(9817,0,7),(8755,0,8),(9858,0,9),(9616,0,10),(9435,0,11),(9993,0,12),(4479,1,1),(9136,1,2),(9548,1,3),(10395,1,4),(10488,1,5),(9389,1,6),(8916,1,7),(9326,1,8),(8451,1,9),(10021,1,10),(9024,1,11),(9886,1,12),(0x6f3d1d,1,48),(0x10f6a4,1,63),(4908,2,2),(9483,2,3),(9509,2,4),(9870,2,5),(9527,2,6),(9280,2,7),(9310,2,8),(8527,2,9),(10411,2,10),(9552,2,11),(9890,2,12),(4753,3,3),(9644,3,4),(9530,3,5),(9612,3,6),(9548,3,7),(9534,3,8),(9545,3,9),(9580,3,10),(9582,3,11),(9523,3,12),(0x63b4f,3,16),(0x3c85f,3,19),(0x79884,3,27),(0x3a293,3,30),(0x1c7a3,3,31),(0xf4859,3,33),(0xfdab2,3,51),(0x4776d,3,54),(0xc2690,3,58),(0x2c2361,3,62),(5290,4,4),(9873,4,5),(9242,4,6),(9027,4,7),(10033,4,8),(9662,4,9),(8492,4,10),(9233,4,11),(9737,4,12),(4603,5,5),(9509,5,6),(9346,5,7),(10134,5,8),(9909,5,9),(8727,5,10),(9790,5,11),(9596,5,12),(4846,6,6),(9869,6,7),(9605,6,8),(9638,6,9),(9906,6,10),(9513,6,11),(9267,6,12),(5075,7,7),(9234,7,8),(9973,7,9),(10019,7,10),(9606,7,11),(9134,7,12),(4830,8,8),(8877,8,9),(10031,8,10),(9088,8,11),(9402,8,12),(4986,9,9),(9852,9,10),(9339,9,11),(9283,9,12),(4961,10,10),(10041,10,11),(9219,10,12),(34802,10,43),(4872,11,11),(10070,11,12),(5208,12,12),(53397,12,43),(0x8e7cf,14,53),(0x1cd98,17,53),(62998,17,63),(0x78829,18,53),(0x89bb2,24,36),(3851,24,46),(63,26,43),(52886,29,31),(0x434c7,29,58),(0x65a21,31,49),(0xb6683,31,53),(59460,36,44),(0x1b009,36,52),(0x14af6a,36,53),(0x8c103,36,55),(0x159c39,36,61),(0xab404,39,48),(614,40,43),(0x1b039,43,45),(0x251d5,43,48),(30978,43,51),(18846,43,52),(0x1ee88,43,53),(33405,43,54),(25452,43,57),(33653,43,62),(0x7374c,44,59),(0xfce29,44,63),(0x1261ed,45,45),(61984,45,48),(58759,45,49),(0x658ba,45,54),(0xff402,45,62),(0x94e47,46,52),(0x6fed0,46,56),(0x8d6eb,48,53),(0xc2f20,48,55),(0x1e1d8,48,56),(0x98c17,48,58),(76150,49,50),(43849,50,54),(0x16b274,50,62),(0xc5314,50,63),(0xbe8ba,51,51),(0xb4ff3,51,54),(0x3887e,51,57),(0x1219e0,51,63),(0x35bf3,53,57),(0xa423a,53,60),(0x241f2e,53,62),(0x1d84c,53,63),(0x1349c2,54,58),(0x26cd2,56,59),(0xbb3b6,56,62),(0x24b95,58,62),(30859,58,63),(0x34ce7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1077,![20,-4,9,0,-8,2,-12,-8,-22,-5,-5,24,40]),(920,![22,40,24,0,-11,-30,2,5,25,24,-27,15,-7]),(12611,![1,1,-2,0,-1,3,-4,3,1,-3,-1,2,-3]),(2645,![25,-5,-39,0,33,14,-6,-2,-8,30,-40,-10,0]),(2201,![28,-37,-14,0,-39,-20,13,40,-25,35,22,8,-21])]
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
theorem conclusion : AffineWireTree.Solves t3030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3030

namespace W113Vega13.C08.N3031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x40363df4dd6087559a8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xa171b820e8c2c77615e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x2dc943209c5c4ce9a0f2,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53e4b385533502d032b01aa240221201f06194618040f028417012f02]⟩,⟨2,0x1032be9bc9a6b5c1d6b0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3daa542b28f4ea0c2962,0x110012000111,[.raw 2 0x35f7fd5 17 0x13e013a013501330132012f020d013902]⟩,⟨2,0x66c901cd798bc13a286,0x110012001111,[.raw 2 0x35f7f55 19 0x13e013a013501330132012f0403020f013b02]⟩,⟨2,0x3624a6b588933ce2dce,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x9455b20a98a0f304eaa,0x1100100121100,[.raw 2 0x17df75f 23 0x13302053e05380a35052f052e0527041d021a04180f13]⟩,⟨2,0x11c67a66739710c77e10,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x7722e8d97b1d5ffa710,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x2f74c9628f5940818d24,0x121101010001,[.raw 2 0x375ddfd 26 0x193d4b3732313230012b0128321d0a1c0a181e1201c815012d02]⟩,⟨2,0x3b7c19e0dc4db3a7318,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9320b1e8f98ad156230,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x139013501320601330130012706]⟩,⟨2,0xe7a3c05e7cdcb2a7056,0x1101001210001,[.raw 2 0x177ddfd 14 0x13901350133013201300a012702]⟩,⟨2,0xa5cc40d1d88d6889cca,0x110110201100,[.raw 2 0x35d7f5f 14 0x133013001270601390135013206]⟩,⟨2,0x114269e6416cfb9246c,0x20110101100,[.raw 2 0x3fd775f 12 0x13d0201350133012e020908]⟩,⟨2,0xb63f2a8150061564a6,0x1121001010011,[.raw 2 0x177ddf5 12 0x1350133012e020908013d02]⟩,⟨2,0x455976cd939a64b56e0,0x121001010011,[.raw 2 0x377ddf5 12 0x135020904013d0133012e06]⟩,⟨2,0x13218b14ab7d5a543a8,0x110111001002,[.raw 2 0x35d5f7f 14 0x1300224020306013c0135013406]⟩,⟨2,0x7ef73fb338d11adfd58,0x110001010021,[.raw 2 0x35fddfd 6 0x13502013c02]⟩,⟨2,0x10f1b60e9baef2e89670,0x120001011011,[.raw 2 0x37fdd75 32 0x1350203044b3d643b1937323619347d313230022a03261e180a14141001e119]⟩,⟨2,0xe155adfff7dd1716ca,0x1001000111201,[.raw 2 0x1f7f57d 8 0x134020304013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3031.length) := [(0x17ae096715fbaa0be8ba,3,40),(0xe80b348eb5f95188ee,3,41),(0xbb261b2a3d861e3779a,3,42),(0x1591e57734b7023d3390,3,43),(0x3ff963218a64eb3fe16,13,43),(0x557cb6c965e53cc79636,14,50),(0x80775cae9a0910cbb0fe,14,53),(0x6af12427e82c36f8f0e,16,43),(0x69ffa1595f40fe9ac704,16,45),(0xc1bcaada29eeb3ec5f2,16,54),(0x559fe987737fb7c466d2,16,62),(0xd5478f852912227960a,17,44),(0x4966b05491d9ffecbec,18,25),(0xf562b0ccb4f206bf116,18,51),(0xe931a1ce235d4e92bb34,18,53),(0x63c3c362e5c44b11de68,20,36),(0x13308fb15fb415e8df30,24,31),(0x3164955f8465e5e090e,24,43),(0x2977b4c51acb9546f212,24,54),(0x5a4093fffe59676bf74a,24,62),(0x866f038e880f13dd40,25,43),(0x298a1c1499971073bb06,25,49),(0x209da5962a0a081ffbe,25,50),(0x8b2416a1bef4d83651c,25,52),(0x50d386d9f9fa9153df8,25,54),(0x43be5ff5155ec6533edc,25,57),(0x143f106a92d2cd2313a0,25,60),(0x3acb75f12569fb1cb3c,26,31),(0xcbffc570668548f5628,26,60),(0x424a6bd98fac3204ece,29,43),(0x752c53b43df83c744cb4,29,44),(0x1db7f04b6b631b5b22be,29,53),(0x10d120c5e2721809c0d8,29,56),(0x37dbf489bd37bbcd8ee8,31,34),(0x3f676ab1e0e2ce205724,31,51),(0x8e23540581124ec77c1a,31,53),(0x1d08857c4a141abab54c8,34,36),(0x173e27c659cda2ca2508,36,43),(0xd1983b8265df4857e792,36,45),(0xda04cd9bf6b67591d5a,36,51),(0x312ee2f4718b3ca58c26,36,54),(0x89e7916a932fc47d542,39,43),(0x5c7bc0cf476c6e633c30,39,54),(0x1e023008d8b70fca2bb7,39,58),(0x216288ade1f0165b988,40,53),(0x2c8754d05e3707706f7,42,53),(0x8218a42123c8b54094,43,43),(0xcf281da9de5143ce3b,43,44),(0x20d418bd36b1d09c931,43,47),(0x84897f1ff1474fb03ad,43,53),(0x12931aa8277ec78a41e5,43,56),(0x29f2e2eded5573fa68df,44,59),(0x9ef6e85e8a61141378e7,45,46),(0x5ec02bafdd4c6fe45df7,45,54),(0x13157b8f76d2d2e4c727,46,53),(0x59c0f52f0e30b2989272,47,50),(0x141ef71789cb9e389370c,47,62),(0x87c48f343336acd13e3d,48,52),(0x3faf9224fa4ff8090e5f,48,62),(0x28e4d087747cdf2d6519,49,62),(0x4639cc4fafe59a7cbf8e,50,50),(0x1438f863d0d3e16307304,51,51),(0x49c4c3e229d96c64c403,54,56),(0x8b269e5a2c323bba9be7,54,59),(0x2921fc15722b134071a,56,57),(0x78af191b8d19ce42ec72,57,57),(0xa3c402ebf26061b63d9c,57,59),(0x111a5944f2a2cdd0ee5f5,58,58),(0x3055b0c6eb240d9be6f9,58,61),(0x16f97d69d447f52e1d79,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3031

namespace W113Vega13.C08.N3032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x47d9a647c8c7191758,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x6a85a27458d205e4ac,0x110020000111,[.raw 2 0x35fffd5 23 0x139020538052e052c0524012102180117011005030a13]⟩,⟨2,0xa0dcdff6160d2977c4,0x110020001111,[.raw 2 0x35fff55 34 0x13902030402b1384b2e232c032a142502d424101e361d541810170813081103a419]⟩,⟨2,0x296fb326609c2845168,0x210010000111,[.raw 2 0x3df7fd5 10 0x139020133012e012c06]⟩,⟨2,0xae0e3ed791d5873428,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12e020a3919370a3605340f330a30142d192c012b08141e032317]⟩,⟨2,0x41de29245145ed5360,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x2bdec971e279dd968,0x120100111100,[.raw 2 0x37df55f 27 0xa3919370a3605340f330a30142d192c012b08141e032317012e02]⟩,⟨2,0x887bcf51cb716b2ff8,0x100100111102,[.raw 2 0x37df55f 14 0x1390134012c022402030a012e02]⟩,⟨2,0x1a2c1c4c476cf17bf8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x5b90291eaa34377640,0x1001101111002,[.raw 2 0x1f5d57f 14 0x134012e012c022402030a013902]⟩,⟨2,0x1431a00cccc50b43190,0x121101010001,[.raw 2 0x375ddfd 30 0x1af371931019630062b01284b1d0a1c051b05183714411202f717012d02]⟩,⟨2,0x27f488f0cbe98bd60c,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013502]⟩,⟨2,0x3c2d2f2e9f0d6549ec,0x1021110101100,[.raw 2 0x1f5775f 23 0x53405330a30052e0a240220021806140a030f13013502]⟩,⟨2,0xdbb9b8c54e3e4fb488,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x453f9e0d5281f2ede8,0x1001121111000,[.raw 2 0x1f5d57f 23 0x538052e052c0524012102180117011005030a13013902]⟩,⟨2,0x64a530fa6920d1e9e4,0x120001010011,[.raw 2 0x37fddf5 23 0x13502053405330a30052e0a240220021806140a030f13]⟩,⟨2,0x8b821f758d6cc2d4e4,0x110001021011,[.raw 2 0x35fdf75 32 0x13502030419391938019637193664321931012a04290a19018c180a1302c517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3032.length) := [(0x69c62b22cefb888d8d0,1,17),(0x3495b9035000a53a300,1,31),(0x17e442940c30f7c3490,1,32),(0x1b2d8fccafb8b2f2e8,1,43),(0x4038d95538bde77c8a0,1,52),(0x54ad95a41929329d480,3,16),(0x1976c631044d859c00,3,18),(0x1b51ce8db0e44ed79e0,3,22),(0x9f83e3dc61050e8ae0,3,40),(0x11da4d8580ba94215b4,3,43),(0x10613eb27897ef16d728,3,54),(0x6f99420d7d55fcefd80,6,29),(0xb5b31d1151496b3b2,13,43),(0xa19171a67046e387b0,16,31),(0x2107999ae31091636f0,16,36),(0x33df8073aff2ed48e08,16,50),(0x20f50da5d79ed7bd08,16,52),(0x3295b75e1bdabdf1626,16,53),(0x36e1dace9b493118f74,18,53),(0xb91f4932d5de732838,18,54),(0x26ba961c4ef27b38fa4,20,53),(0x1ec25633ea1ace69030,24,31),(0x24aa30d23f9eb1e736,24,43),(0x235a155500a9a6e75d0,25,29),(0xd8bf40c164961b5fe0,25,46),(0xa335190bbb4fef968,25,48),(0x5d83482b69d3ad2460,29,31),(0x136f03ace0c2a619fb0,29,44),(0x3b3993c5a5f84c62ecc,29,53),(0x64bc56e63a049d9698,29,56),(0x599421a73bedbf867a0,31,44),(0x45652831466f6cb1064,31,53),(0x14178682715966d1c30,31,55),(0x32b03e55ee68c504428,31,56),(0x2e49376dd5125593068,31,57),(0x26641fe3327808a6c80,32,36),(0x1ca5f18f13f683bace0,32,44),(0x9bd98f27051d03baa8,33,44),(0x1b766cc7daee549e604,33,53),(0x63b31e4699adff88848,35,46),(0x4a4132b855692fdff70,36,36),(0xc3354a2d4de81a91df0,36,39),(0x60f27fc7f6068e2fa0,36,43),(0x28f53e602a52d685e20,36,51),(0x2ae3ba27a3a67351920,36,54),(0x77be0227b0b4bff4f54,39,39),(0x2ce1642705a6941f138,39,48),(0xa7e5c05075d86bb112c,39,56),(0x1af7ed2ec3fd1970e5,40,53),(0x3e8f17a8f138521e0,43,43),(0x341aacbcacbbf0f30f,43,46),(0xbee5e2680c274900cf,43,47),(0x69ec79c47e26984b83,43,51),(0x59deedae001132ffec,43,54),(0xaca475fc75c9cbb2d8,43,56),(0x2a4a263e0be825cf20,43,57),(0x458c3c787bfbdcd403c,44,44),(0x11111d10a92a2426a178,44,52),(0x453a94e6f6c70b44434,44,55),(0x28f70ba748013357e0,45,45),(0xf8dde934998fe1c0f8,45,46),(0xad3ef952f497a907d0,45,54),(0x60e71af78b3930fb2a8,46,48),(0x2b26d8371e57db52b04,46,50),(0x34532e288fd56f061ff,48,53),(0x364e324f07038365ee4,49,53),(0x5f071c99f581eed46c0,50,56),(0x47d92478aeb12d2de38,51,51),(0x35e1b64ec0fed6f602e,51,53),(0x2cf76c2df8a63729470,51,54),(0x810ac44cd496fc149b0,52,56),(0x1c7e2b4fc86313902f,53,57),(0x21b0b083ceac7a58588,54,54),(0x1f7557f7ac917d8b138,55,55),(0xba37202155b2bcd6f68,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3032

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3032 : AffineWireTree.Solves t3032 goal := N3032.conclusion
theorem solve3031 : AffineWireTree.Solves t3031 goal := N3031.conclusion
theorem solve3030 : AffineWireTree.Solves t3030 goal := N3030.conclusion
theorem solve3029 : AffineWireTree.Solves t3029 goal := N3029.conclusion
theorem solve3028 : AffineWireTree.Solves t3028 goal := AffineWireTree.combine t3028 l3028 goal solve3029 solve3030
theorem solve3027 : AffineWireTree.Solves t3027 goal := AffineWireTree.combine t3027 l3027 goal solve3028 solve3031
theorem solve3026 : AffineWireTree.Solves t3026 goal := N3026.conclusion
theorem solve3025 : AffineWireTree.Solves t3025 goal := AffineWireTree.combine t3025 l3025 goal solve3026 solve3027
theorem solve3024 : AffineWireTree.Solves t3024 goal := N3024.conclusion
theorem solve3023 : AffineWireTree.Solves t3023 goal := AffineWireTree.combine t3023 l3023 goal solve3024 solve3025
theorem solve3022 : AffineWireTree.Solves t3022 goal := N3022.conclusion
theorem solve3021 : AffineWireTree.Solves t3021 goal := AffineWireTree.combine t3021 l3021 goal solve3022 solve3023
theorem solve3020 : AffineWireTree.Solves t3020 goal := N3020.conclusion
theorem solve3019 : AffineWireTree.Solves t3019 goal := AffineWireTree.combine t3019 l3019 goal solve3020 solve3021
theorem solve3018 : AffineWireTree.Solves t3018 goal := AffineWireTree.combine t3018 l3018 goal solve3019 solve3032
theorem solve3017 : AffineWireTree.Solves t3017 goal := N3017.conclusion
theorem solve3016 : AffineWireTree.Solves t3016 goal := N3016.conclusion
theorem solve3015 : AffineWireTree.Solves t3015 goal := AffineWireTree.combine t3015 l3015 goal solve3016 solve3017
theorem solve3014 : AffineWireTree.Solves t3014 goal := N3014.conclusion
theorem solve3013 : AffineWireTree.Solves t3013 goal := AffineWireTree.combine t3013 l3013 goal solve3014 solve3015
theorem solve3012 : AffineWireTree.Solves t3012 goal := AffineWireTree.combine t3012 l3012 goal solve3013 solve3018
theorem solve3011 : AffineWireTree.Solves t3011 goal := N3011.conclusion
theorem solve3010 : AffineWireTree.Solves t3010 goal := N3010.conclusion
theorem solve3009 : AffineWireTree.Solves t3009 goal := AffineWireTree.combine t3009 l3009 goal solve3010 solve3011
theorem solve3008 : AffineWireTree.Solves t3008 goal := N3008.conclusion
theorem solve3007 : AffineWireTree.Solves t3007 goal := AffineWireTree.combine t3007 l3007 goal solve3008 solve3009
theorem solve3006 : AffineWireTree.Solves t3006 goal := AffineWireTree.combine t3006 l3006 goal solve3007 solve3012
theorem solve3005 : AffineWireTree.Solves t3005 goal := N3005.conclusion
theorem solve3004 : AffineWireTree.Solves t3004 goal := N3004.conclusion
theorem solve3003 : AffineWireTree.Solves t3003 goal := AffineWireTree.combine t3003 l3003 goal solve3004 solve3005
theorem solve3002 : AffineWireTree.Solves t3002 goal := N3002.conclusion
theorem solve3001 : AffineWireTree.Solves t3001 goal := AffineWireTree.combine t3001 l3001 goal solve3002 solve3003
theorem solve3000 : AffineWireTree.Solves t3000 goal := N3000.conclusion
theorem solve2999 : AffineWireTree.Solves t2999 goal := AffineWireTree.combine t2999 l2999 goal solve3000 solve3001
theorem solve2998 : AffineWireTree.Solves t2998 goal := N2998.conclusion
theorem solve2997 : AffineWireTree.Solves t2997 goal := N2997.conclusion
theorem solve2996 : AffineWireTree.Solves t2996 goal := AffineWireTree.combine t2996 l2996 goal solve2997 solve2998
theorem solve2995 : AffineWireTree.Solves t2995 goal := AffineWireTree.combine t2995 l2995 goal solve2996 solve2999
theorem solve2994 : AffineWireTree.Solves t2994 goal := AffineWireTree.combine t2994 l2994 goal solve2995 solve3006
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
    have v2994 : Valid t2994 x := by
      refine push_valid 38 t2993 ⟨l2993, false⟩ x v2993 ?_
      change 0 ≤ evalLinear l2993 x
      rw [e2993]
      exact hpos 3155 (by decide)
    exact solve2994 x (fun j => hw.nonneg _) (weights_mass w hw) v2994
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
