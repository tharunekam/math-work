import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
def t4452 := AffineClosure.positive t4451 l4451
def l4452 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4453 := AffineClosure.positive t4452 l4452
def l4453 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4467 := AffineClosure.negative t4453 l4453
def l4467 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4513 := AffineClosure.negative t4467 l4467
def l4513 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t4655 := AffineClosure.negative t4513 l4513
def l4655 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t4656 := AffineClosure.positive t4655 l4655
def l4656 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t4657 := AffineClosure.positive t4656 l4656
def l4657 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4658 := AffineClosure.positive t4657 l4657
def l4658 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4659 := AffineClosure.positive t4658 l4658
def l4659 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4660 := AffineClosure.positive t4659 l4659
def t4661 := AffineClosure.negative t4659 l4659
def t4662 := AffineClosure.negative t4658 l4658
def l4662 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4663 := AffineClosure.positive t4662 l4662
def l4663 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4664 := AffineClosure.positive t4663 l4663
def t4665 := AffineClosure.negative t4663 l4663
def t4666 := AffineClosure.negative t4662 l4662
def t4667 := AffineClosure.negative t4657 l4657
def l4667 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4668 := AffineClosure.positive t4667 l4667
def l4668 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4669 := AffineClosure.positive t4668 l4668
def t4670 := AffineClosure.negative t4668 l4668
def t4671 := AffineClosure.negative t4667 l4667
def t4672 := AffineClosure.negative t4656 l4656
def l4672 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4673 := AffineClosure.positive t4672 l4672
def l4673 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t4674 := AffineClosure.positive t4673 l4673
def t4675 := AffineClosure.negative t4673 l4673
def l4675 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4676 := AffineClosure.positive t4675 l4675
def t4677 := AffineClosure.negative t4675 l4675
def t4678 := AffineClosure.negative t4672 l4672
def l4678 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4679 := AffineClosure.positive t4678 l4678
def l4679 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4680 := AffineClosure.positive t4679 l4679
def l4680 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t4681 := AffineClosure.positive t4680 l4680
def t4682 := AffineClosure.negative t4680 l4680
def l4682 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t4683 := AffineClosure.positive t4682 l4682
def t4684 := AffineClosure.negative t4682 l4682
def t4685 := AffineClosure.negative t4679 l4679
def t4686 := AffineClosure.negative t4678 l4678
def l4686 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t4687 := AffineClosure.positive t4686 l4686
def l4687 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t4688 := AffineClosure.positive t4687 l4687
def l4688 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4689 := AffineClosure.positive t4688 l4688
def l4689 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4690 := AffineClosure.positive t4689 l4689
def t4691 := AffineClosure.negative t4689 l4689
def l4691 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t4692 := AffineClosure.positive t4691 l4691
def l4692 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4693 := AffineClosure.positive t4692 l4692
def l4693 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4694 := AffineClosure.positive t4693 l4693
def t4695 := AffineClosure.negative t4693 l4693
def t4696 := AffineClosure.negative t4692 l4692
def t4697 := AffineClosure.negative t4691 l4691
def l4697 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4698 := AffineClosure.positive t4697 l4697
def t4699 := AffineClosure.negative t4697 l4697
def t4700 := AffineClosure.negative t4688 l4688
def l4700 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4701 := AffineClosure.positive t4700 l4700
def t4702 := AffineClosure.negative t4700 l4700
def t4703 := AffineClosure.negative t4687 l4687
def t4704 := AffineClosure.negative t4686 l4686
end W113Vega13.C00

namespace W113Vega13.C00.N4660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4cb06,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x2c1ce,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,22062,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,39030,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020539053305310a2e052c0a22021d0219021604151415]⟩,⟨2,0x2449d,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x428d0,0x110102011001,[.raw 2 0x35dfd7d 23 0x139020538053705320a300f2e0a2306180215020e1413]⟩,⟨2,22875,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012f012e06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4660.length) := [(736,0,0),(1441,0,1),(1405,0,2),(1488,0,3),(1490,0,4),(1407,0,5),(1448,0,6),(1428,0,7),(1452,0,8),(1436,0,9),(1423,0,10),(1437,0,11),(1420,0,12),(724,1,1),(1503,1,2),(1400,1,3),(1400,1,4),(1431,1,5),(1423,1,6),(1436,1,7),(1432,1,8),(1442,1,9),(1454,1,10),(1418,1,11),(1468,1,12),(0xfcb2e,1,43),(746,2,2),(1421,2,3),(1339,2,4),(1426,2,5),(1415,2,6),(1479,2,7),(1437,2,8),(1428,2,9),(1471,2,10),(1474,2,11),(1459,2,12),(0x83dac,2,48),(716,3,3),(1467,3,4),(1471,3,5),(1441,3,6),(1438,3,7),(1400,3,8),(1462,3,9),(1401,3,10),(1402,3,11),(1460,3,12),(38231,3,29),(0x20ba9b,3,47),(755,4,4),(1437,4,5),(1455,4,6),(1422,4,7),(1415,4,8),(1469,4,9),(1423,4,10),(1458,4,11),(1414,4,12),(0x480f4,4,36),(0x410d66,4,46),(0x4c45f4,4,54),(721,5,5),(1444,5,6),(1433,5,7),(1456,5,8),(1416,5,9),(1464,5,10),(1431,5,11),(1421,5,12),(717,6,6),(1456,6,7),(1459,6,8),(1442,6,9),(1447,6,10),(1433,6,11),(1442,6,12),(725,7,7),(1434,7,8),(1427,7,9),(1404,7,10),(1417,7,11),(1422,7,12),(726,8,8),(1453,8,9),(1441,8,10),(1468,8,11),(1456,8,12),(708,9,9),(1440,9,10),(1417,9,11),(1411,9,12),(717,10,10),(1412,10,11),(1466,10,12),(733,11,11),(1411,11,12),(713,12,12),(0x28d45,14,26),(0x345b9,14,48),(22439,14,53),(0x34f2b,16,56),(0x51965,17,48),(0x35fb1,18,24),(0x187d3,19,43),(31275,20,56),(37202,22,22),(0x27882,22,24),(12329,22,47),(0xbc248,22,48),(17345,24,31),(0x197654,24,34),(0xb49af,24,36),(0x9387c,24,44),(0x3e149,24,46),(0x23ac0,24,48),(0xc615b,24,51),(0x4861b,24,53),(0x5a152,24,54),(74055,24,55),(2054,25,43),(0x62a79,25,46),(0x3b1af,25,55),(0x49228,26,34),(0x731a8,26,46),(0x55993,26,54),(0x204b6,27,48),(0x8426a,29,36),(0x44884,29,43),(0x78922,29,46),(0x3281c,29,51),(58823,29,54),(935,29,55),(0x256d3,31,48),(0x2be70,32,36),(0x6891e,34,35),(0xd946a,34,43),(0x523ba8,34,47),(0x3fbf5a,34,50),(0x1e2470,34,53),(0x2f452c,34,56),(0x803f4,35,48),(0x39240f,35,55),(0x1c8776,36,43),(0x32511c,36,47),(0x24280e,36,50),(0x51fd1,36,57),(10101,39,56),(18857,40,53),(27192,40,56),(30592,42,48),(0xf0b0e,43,43),(0x1bf457,43,46),(36124,43,47),(0xc4046,44,50),(0x317f6,44,53),(0x4cff6,46,47),(0x146414,46,48),(0x74480,46,53),(0x1a32ac,47,51),(0x16aefb,47,54),(0xdba91,48,53),(0xed343,48,54),(0x77557,50,51),(0x33197,50,53),(0x15777f,50,54),(0x3e9ae,51,53),(0x9a0ad,51,56),(0x95b0d,52,55),(0x107b16,54,56),(0x204dd8,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52532,![2,-4,4,-4,-1,2,3,-4,-2,2,-3,-2,0]),(0x25926,![1,0,-1,0,-2,2,-1,0,2,2,1,-2,-4]),(26422,![3,1,4,0,-1,-1,-1,4,-1,-2,-2,1,-1]),(8603,![2,3,2,3,-2,1,-3,-4,0,-2,4,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t4660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4660

namespace W113Vega13.C00.N4661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4a90d338db08934fb8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x47c28bffb10dc1930a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xd413940a469c779daa,0x101201010011,[.raw 2 0x377ddf5 21 0xa390a360534052b0a24021f061d02191411013302]⟩,⟨2,0x1a9260f3d64163bb11c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x7328e514cd40088752,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390136012f06012c02]⟩,⟨2,0xecd3abaa31924cdb3e,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360132012f06013902]⟩,⟨2,0x72532a4280c91974e,0x110101211001,[.raw 2 0x35ddd7d 30 0x64353232323101290428642364221e2114200a1d1e1c1410029319013902]⟩,⟨2,0x13e036b2a2ee9707a4,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x144cfdc023d1f91e36,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0xc9af4dae4821cfec2,0x1001010100120,[.raw 2 0x1f777df 12 0x139020138012f012c022408]⟩,⟨2,0xabfbe8dcd0af3db390,0x1002010100110,[.raw 2 0x1ff77d7 10 0x139020136012f012c06]⟩,⟨2,0x5268fbf8ef7f61fb5c,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1390264353232323101290428642364221e2114200a1d1e1c1410029319]⟩,⟨2,0x6489cc7995df53b3a0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012f012e06013202]⟩,⟨2,0x9376aa474811ed822e,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020136012f012e06]⟩,⟨2,0x8bd470d59a2e8838c,0x1011011200011,[.raw 2 0x1d75ff5 25 0x535053305310a2e052c0a22021d02160415020d1415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4661.length) := [(0x4fceb8eb4e6089461e,4,40),(0xca2adff357e3a8a9c,13,40),(0x17d6d90c624340d219a,13,44),(0x1c1010adf4bbfc88fda,13,49),(0x22837daa49c4b1e9268,13,54),(0x463057f0f5338e0b4c,14,48),(0x3c9ac7a097743c357a,14,52),(0x11ddbf2b376fe1b88c8,14,56),(0x156d42edcae7eede75c,15,36),(0x6b5415656d49402efa,15,51),(0x169ef777910ee1fba84,16,24),(0xa129f8107510447272,16,43),(0x7156de466ca58513fe,16,47),(0x23ce3c6b48e373972,16,50),(0x32f798f32ddf218c2dc,16,56),(0xb3bc00405bbeade4c0,18,43),(0xc98ed47280869f6c98,18,47),(0x1d47507c20fc20bd88,18,56),(0xf9ad7536f062dbf438,20,56),(0x18c16903b0170678ec,22,24),(0x3cfaef36e1b2ce718c,22,29),(0xf01c2468128d5e93de,22,48),(0x76f6dca7868b3f03dc,22,56),(0xdf682a5713c3ceb30,22,57),(0x24c992325f04ee5b9dc,24,34),(0x22ff5f9caaaacda8520,24,44),(0x2aa85494a1efcd4aea,24,45),(0x69f90d8b99ec0abe46,24,46),(0x1cccb4adec51fde6fb4,24,53),(0x10762c05efe0dfd4ad6,25,53),(0x257b5798f38baae2ecc,25,54),(0x23f2fac1aab566073e8,28,53),(0x20fa81b299df59e1d8a,29,44),(0xb093d9acfec152e910,29,46),(0x1ff67b005e0f183676a,29,53),(0x10cd0a4bbd32fa6af18,29,54),(0x1029b19d2d2f9f59ffe,29,56),(0x2e51b1b84d1ac5ade,31,56),(0x132dd804818fe2f0f6c,32,34),(0x4b56f2a637a6117664,32,36),(0x5dda9a02df0ce07368,32,43),(0x1edaeba9590c0055f98,32,54),(0x64036a14fc2c64779c0,33,36),(0x3c45de4794788279482,34,50),(0x33c1b752b83d49812a2,35,43),(0x71cd207e40d7a2e02b6,35,55),(0x386af54ce673ab7950,36,38),(0x2c7461ad3b417166e3e,36,50),(0x1c915740f83e90ea82,38,53),(0x41868d6e0ec213d115,39,47),(0x18ee5e222729069700,39,48),(0x4a6c85d893d021cf57,40,47),(0x467b59206290878b5a,40,50),(0x17e9e077bff768d821,40,53),(0x1f2781ff36cce67bd7,42,43),(0x234ba865f616a541ec,42,48),(0x35fbb75bd226a7e60,42,53),(0xb811f4a55f2435bb4,42,57),(0x14aa00387fa0503a0d1,43,43),(0x94eddcac9c94a6a116,43,50),(0x502c1d877b95c4d8daf,43,53),(0x1e0e596a308ffba2480,47,51),(0x218648a9eda3346b076,47,54),(0x1c01dd91267dd9bcd9f,48,48),(0x13b7c272a746eca7451,48,55),(0x207e45ebc64f7af9686,48,57),(0x4dccc289ee5be37ea6,49,49),(0x7ea64c30266a65924a9,50,50),(0xcda70d205bcae50088,50,55),(0x17d205717029d8a45ab,52,52),(0x24eb8a143c65a975522,52,55),(0x4f347cb9fbc18d5cf03,52,56),(0x5ffa23f6f13e3af2e7,53,55),(0x395be821a02d475bb40,54,56),(0xe3f25820872eb12ca4,55,55),(0x604044572eec1158d0,55,56),(0x16e728deb144801d3d2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4661

namespace W113Vega13.C00.N4664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2c273,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x50056,0x110102011001,[.raw 2 0x35dfd7d 8 0x13902012e020204]⟩,⟨2,0x53708,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,41534,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b022d390a380a350a31412e0a2c02290a23041d1a161615020d018219]⟩,⟨2,85277,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,22804,0x101201011001,[.raw 2 0x377dd7d 8 0x136020138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4664.length) := [(4336,0,0),(9197,0,1),(8931,0,2),(9791,0,3),(9453,0,4),(9384,0,5),(9158,0,6),(8878,0,7),(9951,0,8),(9502,0,9),(10249,0,10),(9069,0,11),(10206,0,12),(4295,1,1),(9656,1,2),(9154,1,3),(9098,1,4),(9771,1,5),(9586,1,6),(8547,1,7),(9575,1,8),(9949,1,9),(9927,1,10),(8857,1,11),(9751,1,12),(4349,2,2),(9933,2,3),(9404,2,4),(9380,2,5),(9007,2,6),(9479,2,7),(9884,2,8),(9404,2,9),(10079,2,10),(9305,2,11),(9459,2,12),(0xb76a9,3,3),(9346,3,4),(9511,3,5),(9671,3,6),(9344,3,7),(9042,3,8),(9482,3,9),(8929,3,10),(9397,3,11),(9266,3,12),(0x95925,3,29),(0xe307a,3,45),(0x3a9ae5,3,58),(4614,4,4),(9658,4,5),(9421,4,6),(9209,4,7),(9468,4,8),(9720,4,9),(9597,4,10),(9197,4,11),(9139,4,12),(0x16ea4d,4,36),(0x27aeaf,4,46),(0x56e961,4,54),(4552,5,5),(9351,5,6),(9695,5,7),(9299,5,8),(9022,5,9),(9105,5,10),(9671,5,11),(9657,5,12),(4601,6,6),(9472,6,7),(9646,6,8),(9375,6,9),(9738,6,10),(9399,6,11),(9436,6,12),(4163,7,7),(9777,7,8),(9905,7,9),(10222,7,10),(8732,7,11),(10228,7,12),(4450,8,8),(9197,8,9),(8601,8,10),(9720,8,11),(9067,8,12),(4437,9,9),(8877,9,10),(9837,9,11),(9507,9,12),(4021,10,10),(10073,10,11),(8824,10,12),(4463,11,11),(9742,11,12),(3818,12,12),(22896,13,54),(0x1a93f,13,55),(2487,14,48),(0x24894,16,24),(57829,16,26),(41468,16,43),(13358,18,24),(0x50b1b,19,43),(47725,20,43),(0x3ba77,22,26),(0x4ddf4,22,47),(0x6d9bc,22,48),(0x490d3,22,58),(0x77069,24,34),(0x8b69d,24,44),(0xef68d,24,46),(0x4cd5c,24,48),(0x272f2,24,51),(0x1bdc3,24,53),(0x7cf40,24,54),(0x7b32e,24,56),(0x52448,24,57),(0x8366d,25,46),(26324,25,52),(78161,25,55),(0x18f271,26,34),(0x26b78,26,36),(0x21853,26,43),(0x68ec6,26,46),(0x5f7a1,26,52),(0xf2a9c,26,54),(0x115bd0,26,56),(0x3dd44,27,48),(57448,29,31),(0x8fe2d,29,36),(24246,29,43),(0xa10ea,29,46),(0x19245,29,53),(0xe1c37,34,43),(0x1c4883,34,53),(0x35fac6,34,58),(0x475640,35,36),(0x2c8cd,35,48),(0x1210de,35,55),(0x1a04c2,36,47),(0x2d608,36,52),(0x3a8bea,36,58),(58601,42,48),(0x6ff59,43,43),(0x2a40c,43,45),(0x13ea6e,43,46),(0x1ccb39,43,47),(0xb9ac7,43,48),(0x8923b,43,53),(0x8887b,44,48),(0x18152b,46,47),(0x17ddce,46,48),(0xcc4d2,46,50),(0x74ce3,46,53),(0x9c8a0,46,55),(73805,46,56),(0x368d3,48,50),(0x108db9,48,54),(0x13fc6f,48,56),(96511,50,52),(95953,50,54),(92347,52,52),(0x926b7,52,58),(0x5f56f,53,56),(0xe14e0,54,58),(0x61dfc,55,56),(0x2d9e5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18154,![2,-4,4,-3,-2,2,2,-3,-2,3,-1,-2,-2]),(760,![23,-40,38,-33,-18,22,23,-27,-16,27,-11,-16,-17]),(69433,![0,0,2,-1,1,-1,1,-1,-1,-1,-1,0,4]),(1174,![4,2,-17,8,-12,13,-8,9,9,14,15,-4,-40]),(1102,![27,22,13,-9,5,-8,6,33,-22,-16,-40,23,-30]),(4318,![4,4,-2,-4,1,4,-2,-3,2,-4,-1,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t4664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4664

namespace W113Vega13.C00.N4665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5ad2d4584a81a2bf4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1aafd9ef617750b10,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902013a020204]⟩,⟨2,0x276523a851b743b0,0x110102011001,[.raw 2 0x35dfd7d 8 0x13902012e020204]⟩,⟨2,0x247bd26bfaa38cdbc,0x110201000011,[.raw 2 0x35fdff5 26 0x13a0139013006012a01290128012701261421141a461801af11]⟩,⟨2,0x3bb19732339f7df8,0x101201010011,[.raw 2 0x377ddf5 23 0x53a053605340530052b021f041d021902180f13013302]⟩,⟨2,0xb74b99027c9dd832,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x14ddd9702038839ac,0x110201000110,[.raw 2 0x35fdfd7 26 0x130025a3a4139193703280a1f141d141a2e180a170a1001a515]⟩,⟨2,0xaf471ada5cb2d110,0x1001210111001,[.raw 2 0x1f7757d 26 0x5a3a4139193703280a1f141d141a2e180a170a1001a515013002]⟩,⟨2,0x3a5f6e5856087b66,0x1010210101100,[.raw 2 0x1df775f 23 0x13302053a053605340530052b021f041d021902180f13]⟩,⟨2,0x19ec6faa7b5505d2a,0x1001210100110,[.raw 2 0x1f777d7 27 0x693a018230012a0a1b0a1a0a193e180a140a130a1001b415013902]⟩,⟨2,0xb48f7ca2a4a482bc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2ad615c7144a75da,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02013702]⟩,⟨2,0x6b5a4d659528196a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012f012e06013202]⟩,⟨2,0x84852b9c65a41514,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020136012f012e06]⟩,⟨2,0xa9ba06bb65928a20,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13a0202040139012f012e012c012b0a]⟩,⟨2,0x1997c06713bf0856,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5380a22021d021a02160215020e0f0f0139012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4665.length) := [(0x21f6b87bca99a264c,3,13),(0x11431099d393b4158,4,39),(0x2b011993798be0c30,13,13),(0x5d0368f28b6d1af4,13,14),(0x24ef2d07e2a09058,13,22),(0xdb94e85bb7663fc0,13,24),(0x97e6b5dbe632108,13,44),(0x96a302de50f806b08,13,45),(0x4c09f4510c57e2de8,13,54),(0xbda583a96175f20,14,14),(0x6e9f4c01a95c60ac,14,22),(0x17b3250a41407e9d4,14,31),(0x1d39e2de10fe13700,14,50),(0xbcb2bf59aa271216,14,56),(0x6654165e7875fac40,14,58),(0xc478e72d868c8df8,16,24),(0xc57a0415f9cb38bc,16,26),(0xf847cc4aa2da3320,16,33),(0x1fe8b7a857f19874a,18,52),(0x2fe224298de90970,22,32),(0x22b391189a38a81e,22,38),(0x22db586b9c62682fc,22,45),(0x61f614f6d487d3e4,22,47),(0x133be271f986b027a,22,48),(0x3772961fc20b153e2,22,57),(0x381e6a06000648694,23,35),(0x3bcf0b47f2063efd4,24,35),(0x2383cafdc6d96986,24,38),(0x5c3a358482d52e0a,24,39),(0xa329b7be1caf49c6,24,40),(0x76133697ac5d012,24,44),(0x47b5ce449e2f5d2e0,24,46),(0x228bceb47a92a662e,24,58),(0x19e76a45024c85954,25,35),(0xa27d9821221a621e,26,43),(0x17445aa49e5fd90b4,26,56),(0x8f7c833e30a9bf49e,26,58),(0x96c24bcd0c27ac1c,28,48),(0x1c7302e8fca205e,29,40),(0x24e551bb4b047ded6,29,44),(0x3b360287f36519a60,29,46),(0x5688da498d78bef60,29,53),(0x9aec9dfa142c85ce,31,44),(0x1f9d6ec2b0a4f013e,31,57),(0x16815955190627168,32,32),(0xa903668a5427e496c,32,43),(0x993ba0c1242f1d6c,32,47),(0x80007c64d2fe7d978,32,53),(0xb694ae00a10d1ed0e,32,58),(0x946a3a4434c095c,33,40),(0x41f0bac05642599fc,33,43),(0x91d2c9d6be5c3550,33,57),(0xe0448ea3b5ba18fc,33,58),(0x9e7145b3eac5ea74,35,39),(0x49b0498e2c12658,38,47),(0x4ce8a01d82ef8fb5,38,48),(0x22323247875b6120,39,47),(0x6075932c423b7298,39,48),(0x1997b240182b5f78,39,52),(0x43487c5d30f02955,40,47),(0x11c2db5db2580b55,40,50),(0xd2d8c24ee5b3cc37,40,57),(0x440061bdbfd741eb,42,48),(0x7e0c0f6a98e2832,42,50),(0x10934150ecc5549eca,45,45),(0xf4e73469135391ba,49,52),(0x2fe22bd2836014fa7,50,56),(0x1bbec0fb4f3fe035b,50,58),(0x441d5f6f0bb7592b1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4665

namespace W113Vega13.C00.N4666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2738332506,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0xe90abe96c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x1c9a44f2ea,0x101201010011,[.raw 2 0x377ddf5 21 0xa390a360534052b0a24021f061d02191411013302]⟩,⟨2,0x4973ca01b8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390136012f06012c02]⟩,⟨2,0xd1381b8a2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xcf24b9f76,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x58f2b18fc,0x112101011001,[.raw 2 0x35ddd7d 10 0x136012f012c06013902]⟩,⟨2,0x562605c076,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360132012f06013902]⟩,⟨2,0xff7aab8c2,0x1002010100110,[.raw 2 0x1ff77d7 10 0x139020136012f012c06]⟩,⟨2,0x41b2093fca,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1390264353232323101290428642364221e2114200a1d1e1c1410029319]⟩,⟨2,0x15baafbba,0x1001010100210,[.raw 2 0x1f777f7 10 0x1390201360132012f06]⟩,⟨2,0x270b4e51da,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,0x364164edc,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201390136012f06]⟩,⟨2,0x10142afbc4,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020136012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4666.length) := [(0x5a15dc48de0,3,3),(0x161f23cdb60,3,13),(0x35e651b960,3,22),(0x2602bd6f9c4,3,24),(0xcd523dd57c,3,29),(0x1b69c3d882c,3,43),(0x162b7f4892,3,47),(0x39f092c5d48,3,52),(0x5af54cdbab4,4,36),(0xa859aed5ce,4,44),(0x236e34b46a2,4,49),(0x17153c498a0,13,44),(0x2fc8c8c0f6,13,53),(0x11e111c414a,13,54),(0x748f935e96,14,52),(0x6fc4e51508,14,53),(0x4b82b63f14,22,45),(0x156a02646,22,50),(0x10e2ffba160,24,34),(0x2265940d720,24,36),(0x9ef9db04,24,44),(0x4ac30fe746,24,46),(0xc5536eb72,24,52),(0x3a52c85406,26,43),(0x90443add0e,29,46),(0x16e1b41d9a,29,50),(0x9badf2ca76,29,53),(0x5c27e00870,29,54),(0x44573a472e,31,48),(0x7b85af1d3c,32,34),(0x59c0ef3a0c,32,36),(0x38ee083e1a,32,44),(0x82316f4196,32,53),(0x9a763366c8,32,54),(0x9cdef2a8ca,32,56),(0x41ecafcd04,33,36),(0x81da803e76,33,43),(0x3d4b764408,33,56),(0x12e656f160e,34,50),(0x995f6263a,35,40),(0x320fe0a0ef2,35,43),(0xd618fcaf96,35,49),(0x2356d9e17f0,35,50),(0x2e2415044ae,35,53),(0xb022909390,35,55),(0x290c672f3c2,35,56),(0x11a5fa90a0e,36,47),(0x6b74efa3f,40,54),(0x13ce370117b,43,45),(0x1032c143cb1,43,52),(0x1062d40d3d0,43,54),(0x206c5b93d9,44,50),(0xb9db3308b1,45,45),(0x1e2bd7f4c01,45,57),(0x1677d39fd8d,46,47),(0x2444067e527,47,49),(0x12b1a8e78f8,47,51),(0x47d0eee1bc,47,53),(0x228dc5db743,47,54),(0x9d52af798c,48,48),(0x10caf660dde,48,54),(0x2f31bb5408a,49,50),(0x4111c89bd,49,52),(0x3a359661e3,49,54),(0xc04870b62a,50,50),(0x8d6d9f46b,50,52),(0x118f1b553e1,50,53),(0x7a125e6f4b,50,55),(0x11dcb6f4c73,50,56),(0x16840dd9a24,52,52),(0x4f8e89e58a,52,55),(0x3b8a77defca,53,54),(0x11a542902ab,54,56),(0xa20cf500ec,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4666

namespace W113Vega13.C00.N4669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x22ef7,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,21832,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020535053305310a2e052c0a22021d02160415020d1415]⟩,⟨2,0x48333,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x57577,0x110102011001,[.raw 2 0x35dfd7d 23 0x139020538053505300f2e052b021a02180216040e0f13]⟩,⟨2,32077,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012f012e06013202]⟩,⟨2,0x1d9c5,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,28228,0x101102011001,[.raw 2 0x375fd7d 10 0x136020132012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4669.length) := [(25498,0,0),(50956,0,1),(50982,0,2),(50972,0,3),(50930,0,4),(50955,0,5),(50965,0,6),(51012,0,7),(51001,0,8),(51014,0,9),(50973,0,10),(50986,0,11),(50930,0,12),(0xc1793,0,52),(25480,1,1),(50933,1,2),(50993,1,3),(51013,1,4),(50992,1,5),(50969,1,6),(50931,1,7),(50958,1,8),(50919,1,9),(50959,1,10),(50950,1,11),(50991,1,12),(25485,2,2),(51048,2,3),(51020,2,4),(50929,2,5),(50949,2,6),(50984,2,7),(50968,2,8),(50994,2,9),(50954,2,10),(50966,2,11),(50897,2,12),(25517,3,3),(50874,3,4),(50827,3,5),(50930,3,6),(51096,3,7),(50994,3,8),(51125,3,9),(51029,3,10),(51045,3,11),(50823,3,12),(0x56507b,3,36),(0x9b1cb,3,52),(0x1c796,3,55),(25461,4,4),(50981,4,5),(50984,4,6),(50944,4,7),(50979,4,8),(50938,4,9),(51005,4,10),(50975,4,11),(51013,4,12),(0x23c614,4,36),(0xc3b7f,4,43),(25578,5,5),(51019,5,6),(50849,5,7),(50951,5,8),(50812,5,9),(50938,5,10),(50884,5,11),(51196,5,12),(25493,6,6),(50937,6,7),(50947,6,8),(50923,6,9),(50950,6,10),(50945,6,11),(51029,6,12),(25529,7,7),(51002,7,8),(51090,7,9),(50986,7,10),(51042,7,11),(50799,7,12),(25477,8,8),(51023,8,9),(50950,8,10),(50952,8,11),(50945,8,12),(25565,9,9),(50992,9,10),(51070,9,11),(50759,9,12),(25481,10,10),(50979,10,11),(50930,10,12),(25488,11,11),(50868,11,12),(25614,12,12),(0x48d80,12,24),(0x377f8,12,26),(0x152949,12,52),(0x27f60d,12,53),(81285,14,24),(0x261d3,14,26),(0x6b0f0,14,52),(0x49170,16,43),(0x29d95,18,24),(0x537fa,19,43),(0xaa99f,22,47),(0x5b766,22,48),(0x3e60c,22,51),(0x6774b,22,55),(0x3a0ee,22,56),(0x393b1,22,57),(0x124ea2,24,34),(0x24f20,24,35),(0x1a84dc,24,36),(25852,24,43),(0x7b768,24,46),(0x45bd4,24,48),(0x351ad,24,55),(0x8c44a,25,46),(0x1debd8,26,34),(0xf222f,26,36),(0xf21fe,26,46),(0x1ffa9,26,51),(0x17a973,26,54),(0x19d63,26,55),(44279,27,48),(0x22672,29,43),(0x4a443,29,46),(19279,32,36),(37751,33,36),(38922,33,43),(0x20692,34,45),(0x24ad26,34,46),(0x8fb87,34,47),(0x1ceb14,34,48),(0x116d91,34,50),(0x34df02,34,53),(25839,34,56),(0x1897a,36,43),(0xd440d,36,47),(0x17c648,36,50),(0x28b6ac,36,53),(0x6945ab,36,55),(0x203af9,36,56),(0x11d048,36,57),(79167,42,48),(7103,42,53),(0x9abc0,43,43),(0x3030c,43,45),(0x105807,43,47),(0x17f0e8,43,49),(0x9b778,43,52),(0x5e143,45,55),(0x15a4a1,46,47),(0xdf16d,46,48),(25585,46,55),(0x241eb8,46,56),(0x1c27bc,47,51),(0x2f2312,47,54),(0x7cb83,48,48),(0x9cdfc,48,53),(0x60bd5,48,54),(0x12514e,49,52),(0x4d1b1,50,52),(0x797f3,51,52),(0x64dd0,52,53),(17330,52,54),(0x2823fe,53,54),(0x4dc398,54,55),(0x14ee9a,54,56),(0xa0146,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2546a,![3,-2,4,-4,-1,1,1,1,-1,1,-2,-1,-2]),(1396,![7,-6,8,28,-7,-33,-10,26,5,33,6,16,-40])]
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
theorem conclusion : AffineWireTree.Solves t4669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4669

namespace W113Vega13.C00.N4670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x406f50bc33675d66ddc,0x112101011001,[.raw 2 0x35ddd7d 10 0x136012f012c06013902]⟩,⟨2,0x51cda36cdbac8194cca6a,0x110101011201,[.raw 2 0x35ddd7d 23 0xf380a3605350a320a31052b0221021806161913013902]⟩,⟨2,0x6490e768a1b97bb57f0c2,0x110101011200,[.raw 2 0x35ddd7f 10 0x1380203040139020004]⟩,⟨2,0x7f6cb218dd053e28e36c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0xdcc95f234454184e12052,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x7383d6bfb7bf37e21b9ee,0x101201010011,[.raw 2 0x377ddf5 21 0xa390a360534052b0a24021f061d02191411013302]⟩,⟨2,0x4d2c356d9bd467ae15d68,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x16802df1050b16c08eb6,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020535053305310a2e052c0a22021d02160415020d1415]⟩,⟨2,0x221a9d639851ee15998c4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390136012f06012c02]⟩,⟨2,0x301c4a85ebeaeba338a5e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1390136012f06013202]⟩,⟨2,0x1fd97dc84094352f87c26,0x1001102111000,[.raw 2 0x1f5f57f 10 0x136012f012e06013202]⟩,⟨2,0x19934a1207bbeb0667364,0x1010210101100,[.raw 2 0x1df775f 21 0x133020a390a360534052b0a24021f061d02191411]⟩,⟨2,0x1821860b51f48fd0aebac,0x1002010100110,[.raw 2 0x1ff77d7 10 0x139020136012f012c06]⟩,⟨2,0x68b310da2a6fb7061f7e4,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1390264353232323101290428642364221e2114200a1d1e1c1410029319]⟩,⟨2,0x17b00f2dc0e0443169b34,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x2950037b90d5ae17fedac,0x2001010100110,[.raw 2 0x3f777d7 6 0x13902013102]⟩,⟨2,0xf7774ae2d3f16edaaa36,0x1102111000,[.raw 2 0x3f5f57f 18 0x139013701360135012f0a01340133013206]⟩,⟨2,0xa69d2d456edd8142cf8c,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020136012f012e06]⟩,⟨2,0x10d856429d8c2feac8148,0x101201011001,[.raw 2 0x377dd7d 29 0x13602143905370f33053205300a2f28240a22041d02190216020d1e19]⟩,⟨2,0x25f544c6ee248d7ee1dc6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,0x118167601ba65d32545c8,0x10112101100,[.raw 2 0x3dd775f 23 0xa370f350a3305320530022004180216020e0f13013402]⟩,⟨2,0x54df7c4a97e8d2bcd24,0x1011011200011,[.raw 2 0x1d75ff5 25 0x535053305310a2e052c0a22021d02160415020d1415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4670.length) := [(0x1c6b84278c02bfbf68010,3,16),(0x10226e91cf26e633f78a4,13,31),(0x16b78aea793ae1545dd2c0,13,49),(0x1393a8fa274139ccb3e454,13,54),(0x25710bad3f3cb639a662c8,13,55),(0x9b3091204215a5ca9886,15,43),(0xfa20ed09ae9ec34c94196,15,49),(0x38f7a20a8f0c01cf88bfa,15,53),(0x761ff829956e6fa1409a8,16,24),(0x21105b17b074865c2dec8,16,26),(0x14d09d5d8dfd8e63fb86c,16,31),(0x7b571d389a41a0fcfc37c,18,26),(0x78a47480e00bcc3bd2478,18,43),(0x2f65c2854e9064b8b853c,20,22),(0x1148e964d9a993f954fd54,20,55),(0xbe7c2d9b05bfb1b8543c,22,22),(0x23a40e3a056955b6d5e00,22,24),(0x36dd06f1ca575ce9e4178,22,29),(0x8bd95344e73700076c7be,22,54),(0x337f64417f1fcc63aa736,22,57),(0x4c2df6efb1cfe4c88dfb0,24,35),(0x2298cbd33172235ce63e,24,40),(0xde4f16261463c967dbd90,24,46),(0x13e6189a37849d5efcb3a4,24,47),(0x890086a7c1cfc696fb01c,24,53),(0x1ed64da8981057a2adfdb2,24,55),(0x657d779ba80223d6594bc,25,43),(0x1465e271fa2049954938a2,25,54),(0x1802eb69017a61b72be7c,26,34),(0x38094a38cd2b2750fc57a4,26,36),(0x5e64cebbbe6d3460f43c,26,40),(0xe1c0c5abae17e29145fd0,26,54),(0x26710f0e3c88ea7f4ef50,27,34),(0x1037ed878161b6341a2626,29,46),(0x1d59bd55e13bdb9ceb5c66,29,53),(0x233438400ffcc024220144,29,54),(0x101ada02e7cb7bfe89744,29,55),(0x683c2fad47f9d14e84070,29,57),(0x48665d5b845c71a1c6a88,30,36),(0x110d423cf83f26e5bf848a,30,43),(0x355e599412f38fe5a399c,31,34),(0xb3d1478ce9d2ebaeb1160,31,36),(0xc817e8dc1e14561f6aa02,31,49),(0x6e576d48d32d600d9774a,31,55),(0x43c93b1d3eec6d61935d0,32,43),(0x1728e9e1df25aedccfaf6c,32,53),(0x75f0e56b51d2978644c7e,32,54),(0xcf8b6011316a013630a6c,33,36),(0xb0f262447a1d8f9063bda,33,54),(0x28625713150f2b7fe6dc0,36,38),(0xb170627f68cd186b8b11,38,49),(0x25d27e0a9fed159299ea7,38,53),(0xdcc42db0c5844d9ccef5,39,47),(0xc75fc5b1afb8cb0a7dcd,39,52),(0x8fcf598117f214319919,40,43),(0xc379c8b03e463b8b4cb1,40,47),(0x209e3bb6ba0208ef89976,40,53),(0x4b4bcb24f89953986acc,40,55),(0x41db49c475a2329bdbf77,40,56),(0x65465f72bfbebf65255,41,53),(0x3e43ec729aab213b1bbb,41,54),(0xe607dc6d11a1be15d9da,42,50),(0x1176280cb7ad977e66d50,42,53),(0x97661fad2bb5750125e5,42,56),(0x19e5db6d67f3eeb2776b,42,57),(0x1899e36e86fab8447b509d,43,43),(0x806aca3a445d259fb4b94,45,52),(0x480a724881576aecbbc4e7,48,48),(0x1f8cd406e873d9fbec5be0,50,50),(0x2363bdb7be02912c12d827,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4670

namespace W113Vega13.C00.N4671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x74a0e2b7288,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x9a0f0241eec,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0xc777ce09570,0x110101000120,[.raw 2 0x35ddfdf 25 0x1300219380a370a350a2f0a2b0a24021d081a0218080d2315]⟩,⟨2,0x33b4e033b4c,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205380a330531052e052c0a23041d021904151413]⟩,⟨2,0x34484c037b0,0x110102011101,[.raw 2 0x35dfd5d 10 0x1360132012f06012e02]⟩,⟨2,0x1becd308c6c,0x1001010111021,[.raw 2 0x1f7757d 25 0x19380a370a350a2f0a2b0a24021d081a0218080d2315013002]⟩,⟨2,0x531852587c4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1f834fdc01c,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5380a330531052e052c0a23041d021904151413012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4671.length) := [(0x60662edd118,13,43),(0x11d967c6fb4,13,47),(0x4e09e9e59d4,13,49),(0x1e9f1ab9384,13,54),(0x2dac92f5413e,13,55),(0x77a1c68d998,14,29),(0xc81b89b9a10,14,36),(0x6ff5853feb8,16,43),(0x6f5bb2aec8,18,24),(0xb604a3ee9a4,20,54),(0x1f4be198e0,21,29),(0x6d557ca0708,22,22),(0x3fe1ff4d708,22,24),(0x1cb3e699d8,22,29),(0x3847b0cfbf0,22,33),(0x1db4ed6183d8,22,48),(0x7d68e782dfc,22,54),(0x57f14f9fc,24,29),(0x2c9d085ed360,24,34),(0x23c0e03e958,24,40),(0xc262bc398,24,47),(0x3913f745e306,24,48),(0x4b5ce4592a4,24,52),(0xfc509e82c1c,24,54),(0xa8b3e837ac4,24,55),(0x1d08f36ed778,24,56),(0x5fae3885110,25,43),(0x1fe7b5715f90,25,47),(0x5ba9c35e2d6,25,55),(0x932a5c156c,26,54),(0x1b38fba551c8,26,56),(0x1cbdb2659d4,27,29),(0x847fe9df73a,27,48),(0x33487212700,29,32),(0x126aa69427b2,29,48),(0xc92cf89df78,29,50),(0x1d22da252384,29,53),(0x542fefa1bbc,29,54),(0x8dcc592b33c,29,55),(0x9c3260edc4,31,54),(0x291824c228,32,36),(0x1f9fb67238f8,32,43),(0x16b3647a02,32,55),(0x1c7466abd3e8,32,56),(0xf8cb55dce0,33,34),(0x15351ff26f8,33,40),(0x111938b65fc8,33,43),(0x1036cb0b171c,33,49),(0xf5157d8f7a4,33,51),(0xda710b2ee3a,33,55),(0x1c053237f5c,34,48),(0xdedd42ef5c,34,50),(0x11df98fe660c,34,53),(0x5eb4b1943080,35,36),(0x2584bd637a6,40,47),(0xc952eed152,40,53),(0xad88c14f2a,41,53),(0xac004d50ccc,43,43),(0xda39a1cdf36,43,48),(0x2d267049c4ba,43,52),(0x1ecf2a33113f,46,53),(0x4054915d426c,47,47),(0x20be2cd1a474,47,52),(0x183a677c8c38,47,53),(0x2c5fcc906791,47,55),(0x694b551c0610,47,56),(0x578eef97475f,48,48),(0x2d4b18c6faa8,48,51),(0xe55468898f8,48,54),(0x1fae9a9ebe30,49,50),(0x27a03120cbde,49,52),(0x4765a265af5,49,53),(0xaf70d1fad74,49,55),(0x1bf7bdf84b86,50,54),(0x659ff210e13e,50,56),(0x2fc5c5520746,52,52),(0x2b277ff07e6e,52,53),(0x29ec0396028f,52,55),(0x59c7c59f71b2,52,56),(0x1dd95f06296b,53,53),(0x5c91feffd060,53,55),(0x2330d76e3860,53,56),(0x239674623364,55,55),(0x57da828d8920,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4671

namespace W113Vega13.C00.N4674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x208485e2453d6654b6,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x3754f70f10b702eb20,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020136020904]⟩,⟨2,0xb6ae95f3dba931a4c,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x1108697b49d34e4de8,0x110012000111,[.raw 2 0x35f7fd5 12 0x13202013801340133020308]⟩,⟨2,0x5f31db015d5471cf8,0x1102111000,[.raw 2 0x3f5f57f 12 0x13802030401340133013206]⟩,⟨2,0x6de2d47f83fea00c2,0x110012001111,[.raw 2 0x35f7f55 12 0x13202030401380134013306]⟩,⟨2,0x1b4da395ec35ade90,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xa4979f33e0629f2fa,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x1440487502f1511726,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801340133020308013202]⟩,⟨2,0x46175cb7e9e120b10,0x1001010120110,[.raw 2 0x1f777d7 23 0x5380a3605340530052c052b041a0418020d0f13013702]⟩,⟨2,0x3f4f2c3075cb8a85e,0x1021010100110,[.raw 2 0x1f777d7 8 0x136020904013702]⟩,⟨2,0x628ed1a3d6c4db422,0x10112101100,[.raw 2 0x3dd775f 12 0x13801330132020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4674.length) := [(0x979dbb57e052115cf8,0,13),(0xb2807b3ba2250b7262,0,44),(0x1fcdce53a81b2f19e0e,0,54),(0x16ed3cbd51303a7184,0,56),(0x3086900c47cdaebe5c,3,29),(0x6924dbb87dbe87daa80,3,34),(0x19b28d8eea13efa40da,3,49),(0x660ad3c90363f22442,3,52),(0x56e7deea3dbfd7f104,11,22),(0x22e1e3e171d8f898,14,22),(0x10198ddf4144236378,16,24),(0x14409127a597fb8f20,16,43),(0x697bdacc74afaa4438,18,43),(0x71dae85efc0e2ecfe,18,47),(0x50788670871bd4f2d0,18,52),(0xa6ef537d5f09aefa04,18,54),(0x85113f082338868e8e,18,56),(0x37ae326787ee54623a,20,43),(0x140a865670589651f4,22,24),(0x20a1e4b6af4f3895a,22,39),(0x1c830cbf7d94ee9d4,22,40),(0x91033602268fffbe0,22,43),(0x7da37cd2d5363a742,22,46),(0xd3421ddce1f0e80d4,22,51),(0x8e5a5fe83a7eb8dec,24,29),(0x30d57a9d53319df2f4,24,34),(0xa54577364c1bd2a7d0,24,35),(0xcc8241949484d66e,24,40),(0xff239fd5a8be44ee4,24,44),(0xac631a188d85904afc,24,45),(0x4908e4a86ce31f2d84,24,46),(0x536a514ca031438,24,54),(0x7ecdab3a9ff2390156,24,55),(0x776b913a01cb571c34,26,36),(0xabe467c3581c2c09e,26,43),(0x4cb7b01ed8f786e36,26,52),(0xf698ac4b25c8b1114,27,56),(0x244cdff1b50ee76c4,29,31),(0x156c1ee6028775b808,29,43),(0x2b9c77276c3a018ce2,29,44),(0x4ab6b514406f0f90a4,29,46),(0xbe8480a4a3965d65e,29,50),(0x23d39305b1296649b8,29,53),(0x1d5f0fa3d16323a3b6,29,55),(0xcd4c377d0c4f73242,29,56),(0x2f0c77f84629d9a24,31,52),(0x2e6abbec909c32060e,31,54),(0x9a6f21946db94e9030,32,36),(0x351dfa106f977d4d80,33,43),(0x59f026347eee8c4ee0,33,44),(0xfc82def43bbcaf037a,34,45),(0xa588e10d663b0a654a,34,56),(0x88df6d1443f44da70c,36,43),(0x16a1a0611f62a882846,36,47),(0x149343d523c40e90860,36,54),(0x93d9eecdd67ec1204e,36,55),(0x12d8e27fe1bdc1187c8,36,56),(0x2aaa7e551716b4ca5,40,55),(0x2dc646a216ae7d529d,43,43),(0xc17cefcc47111325a6,43,49),(0xa08892835a2c760a3c,43,52),(0x38574aa26a139a815d,43,53),(0x105b1424e01e8544ca5,44,48),(0xc87797ec1ae272747,44,53),(0x510f90ad85caa60c4f,44,55),(0xa69a161717661512f1,45,48),(0x39350be9f63a70c21,45,52),(0x1e32e04fce643acfd8,48,48),(0x8db9eb83ea20e69706,48,50),(0x166066a291ab13797f,48,54),(0xe8dbe11d60d97db6dc,49,52),(0x36edf45266bf5afdb1,51,56),(0x46ba968ca01fd7f80a,52,52),(0x55a0158862811db98e,52,53),(0xe8aa3edb48772f91ae,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x551d6891100070784,![2,-4,2,-3,-1,2,1,-2,-1,1,0,0,1]),(0x28968773b3b75788,![12,-9,34,-37,-25,40,-14,-28,-28,4,1,-2,17]),(0x23aa68f55f00e36a94,![3,-1,1,-2,1,-1,-1,4,0,1,-2,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t4674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4674

namespace W113Vega13.C00.N4676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4dbe3,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020136020904]⟩,⟨2,0x2eb03,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x1c991,0x1000120111100,[.raw 2 0x1fdf55f 25 0x13802370236013501340132012e012b022402180415012c02]⟩,⟨2,0x21b03,0x111021000011,[.raw 2 0x357dff5 25 0x12c02013802370236013501340132012e012b022402180415]⟩,⟨2,16369,0x1021010100110,[.raw 2 0x1f777d7 8 0x136020904013702]⟩,⟨2,58357,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,35860,0x101101211001,[.raw 2 0x375dd7d 30 0x5035692c502b01270a1d141c0a1b141a0a182a120a110a0901d219013602]⟩,⟨2,95176,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5360a22021d021802160215020e0a000f110137012e012b06]⟩,⟨2,29444,0x1110010200110,[.raw 2 0x15f7fd7 19 0x13803360134012c022b0125030d0135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4676.length) := [(10926,0,0),(22496,0,1),(23228,0,2),(23408,0,3),(24082,0,4),(23261,0,5),(23468,0,6),(22210,0,7),(24091,0,8),(23019,0,9),(21995,0,10),(22533,0,11),(23791,0,12),(0x7ffa6,0,44),(0xbf029,0,46),(94259,0,50),(0xb4271,0,54),(11276,1,1),(23349,1,2),(23133,1,3),(23633,1,4),(23292,1,5),(23437,1,6),(22421,1,7),(23635,1,8),(23090,1,9),(22316,1,10),(22730,1,11),(23550,1,12),(11429,2,2),(23120,2,3),(23011,2,4),(22940,2,5),(22925,2,6),(23360,2,7),(22931,2,8),(23076,2,9),(23381,2,10),(23230,2,11),(22936,2,12),(11483,3,3),(22813,3,4),(23108,3,5),(23056,3,6),(23246,3,7),(22884,3,8),(23112,3,9),(23292,3,10),(23181,3,11),(22944,3,12),(0x13fc67,3,24),(21261,3,40),(0x331777,3,43),(28959,3,55),(11105,4,4),(22948,4,5),(22767,4,6),(23837,4,7),(22238,4,8),(23148,4,9),(23976,4,10),(23527,4,11),(22483,4,12),(11485,5,5),(22925,5,6),(23344,5,7),(22893,5,8),(23107,5,9),(23358,5,10),(23226,5,11),(22916,5,12),(11464,6,6),(23439,6,7),(22710,6,8),(23078,6,9),(23539,6,10),(23337,6,11),(22777,6,12),(11147,7,7),(23861,7,8),(23072,7,9),(22161,7,10),(22602,7,11),(23704,7,12),(11145,8,8),(23112,8,9),(24071,8,10),(23569,8,11),(22474,8,12),(11549,9,9),(23018,9,10),(23053,9,11),(23126,9,12),(0x192425,9,46),(0x521e52,9,48),(0x1d9282,9,56),(10992,10,10),(22499,10,11),(23811,10,12),(11391,11,11),(23464,11,12),(11305,12,12),(0x20596,14,46),(68135,14,52),(0x2869d,18,24),(82479,18,26),(0xa39f4,18,43),(61064,18,44),(54395,18,50),(0x5af43,18,52),(0xe5fa4,18,54),(0x4f27e,18,57),(69070,20,24),(40990,22,22),(0x5dad7,22,34),(0x4823c,22,46),(0x6411d,22,56),(66825,24,24),(0x51f38,24,29),(0xf393a,24,34),(0x386e3,24,36),(0x7995a,24,46),(0x8cd17,24,53),(0x1ebb2,24,56),(41757,26,34),(0xcef11,26,36),(0x578ce,27,44),(26971,29,29),(0x34669,29,36),(96117,29,45),(34002,29,48),(0x10b788,29,53),(14713,29,55),(0x8aaf1,29,56),(0x6a569,34,46),(0x1e9a92,34,48),(0x123553,35,36),(18871,35,48),(86755,35,52),(0x274d13,36,43),(0x3c3f0,36,50),(0x2fbfbe,36,54),(0x4a7719,36,57),(35325,40,52),(55854,40,53),(17837,42,46),(33047,42,53),(0xc108f,43,44),(0x9e9e5,43,52),(0x91dcc,43,55),(0x1fbe2,43,56),(0x56df4,44,44),(0x385b6,44,48),(0x103e2f,44,52),(0x15ae4f,44,55),(0x1226e3,46,48),(0x39810,46,52),(0x23b8c,46,53),(0xd0495,48,48),(5328,48,52),(0xba39d,48,54),(0x11b89e,52,52),(0x1b0a33,52,53),(0x20539,52,55),(0xf7520,52,56),(0x1c1e4,53,53),(0x16ad95,53,54),(0x1e5ff1,54,56),(0x36b0b,55,55),(5616,56,56),(0xa14f8,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1044,![32,-30,40,-27,-24,22,15,-17,-11,5,-10,-2,2]),(350,![40,25,-9,-8,-33,-9,-15,33,-34,1,40,21,-26])]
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
theorem conclusion : AffineWireTree.Solves t4676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4676

namespace W113Vega13.C00.N4677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20d0a6e98a80eff3da,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0xbefc8342f2e43d9e2,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020139020204]⟩,⟨2,0x3a2bffc91336cd154,0x1000120111100,[.raw 2 0x1fdf55f 25 0x13802370236013501340132012e012b022402180415012c02]⟩,⟨2,0x99fe9a49699bf7928,0x111021000011,[.raw 2 0x357dff5 25 0x12c02013802370236013501340132012e012b022402180415]⟩,⟨2,0x147df203469e57fb22,0x110201000011,[.raw 2 0x35fdff5 26 0x1390137013006012a01290128012701261421141a461801af11]⟩,⟨2,0x7efcc7a38e733aab4,0x110201000110,[.raw 2 0x35fdfd7 15 0x130021e39053701280a210c181e0b]⟩,⟨2,0x1ea23bde18afe6e86,0x110101000120,[.raw 2 0x35ddfdf 25 0x130020a390a370536052e052b021d041a0218020d14030f15]⟩,⟨2,0x1db3b9b5fa7b2c536,0x1021010100110,[.raw 2 0x1f777d7 8 0x136020904013702]⟩,⟨2,0x4dc1e1edad599fcb4,0x1001210100110,[.raw 2 0x1f777d7 27 0x6939018230012a0a1b0a1a0a193e180a140a130a1001b415013702]⟩,⟨2,0x1595036eb311d5080,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x2fd580f545c75b526,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0xa0e7792fdf4f886e8,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1390202040137012f012e012c012b0a]⟩,⟨2,0x304357db047a197ba,0x1001210111001,[.raw 2 0x1f7757d 15 0x1e39053701280a210c181e0b013002]⟩,⟨2,0x25e6dad8bcd2cd57e,0x1001010111021,[.raw 2 0x1f7757d 25 0xa390a370536052e052b021d041a0218020d14030f15013002]⟩,⟨2,0x1146682e17f0c6bf6,0x1010210101100,[.raw 2 0x1df775f 23 0x13302053905350a340530052c052b021f041d04180f13]⟩,⟨2,0x247e4e3c69264e1a8,0x101101010021,[.raw 2 0x375ddfd 25 0x53905350a340530052c052b021f041d04180f130136020304]⟩,⟨2,0x22d2c68421e471980,0x100101211000,[.raw 2 0x37ddd7f 27 0x137012e012b0605390532052f0a22021d021802160215020e0f13]⟩,⟨2,0xba137dbad27681a2,0x1010010200111,[.raw 2 0x1df7fd5 16 0x1390132012f060137012e012b020908]⟩,⟨2,0x614ccb33c41f56104,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5390532052f0a22021d021802160215020e0f130137012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4677.length) := [(0x53166d43e854885d4,3,38),(0x6673215ee434b0384,3,39),(0x47793948575eb2b04,13,13),(0x4a1c36d1822b3e064,13,44),(0x2ff6f299d033869b4a,13,45),(0x193f09fd8578cf19d2,13,52),(0xaa78afad921de2164,13,56),(0x192b281e9677a7bc8,14,14),(0x80359a5d89fd54c10,14,31),(0x154f15f5b243bc42c8,14,46),(0x91c5cbc1567ff093c,14,49),(0x541751ec09fc7853c,14,52),(0x3f36ff2b94ebd52eee,14,57),(0xd148ec91a9206342c,16,24),(0xa5af5cd3c84b85e0,16,32),(0x2d566da8cd0c71200,18,24),(0xef2b84ca5ce4c89be,18,52),(0x3d12d2a5fb519c8a0,22,31),(0x24b817c41024c4f580,22,54),(0x2f01e8b06d0caba976,22,55),(0x10f080009c6cbd3848,23,29),(0x154f15f5b243bc42c8,23,35),(0x1c7eaa9906d3b6a70,24,38),(0x5275b43764ad7b3a,24,39),(0x57521e1ca3988a78e,24,40),(0x6fcc82ed586aca22,24,41),(0x168dcaecc84b4848,24,43),(0x361908b76179170d7e,24,46),(0x16cfef76eb92a7667c,24,47),(0x411221a9b78a96063a,26,57),(0x12d31af2cd8b3e4f9e,27,48),(0x228cd05c2fe18d7ec,29,29),(0xc2abc95e157c9ead4,29,45),(0x1d6fa972572c0edb58,29,46),(0x96f68953164acfa42,29,53),(0x103cf5aa8e05dc2f1e,29,55),(0x13ae1213390eef710,32,39),(0x44668ddfe23dfc9e9a,32,43),(0x18c36d56c569aba990,32,46),(0x2d4156f12e490dc3ba,32,53),(0x118d55e88edbdb5a00,32,54),(0x1b95d356be3ecbbc54,32,57),(0x3cf4400c04e3fe28,33,39),(0x215ade77152c9f511a,33,48),(0x3be93c135d5cd89f86,33,56),(0x33f027e476f01cba,35,40),(0x315d19ec3c41b1d84,35,41),(0x10ae769d4fab15671,38,45),(0xc5abedba9fa5375f,38,54),(0x14fd78a7bbada32,38,55),(0x51ca3090ec3620ee,39,44),(0xafafd3f126e0ce8c,39,45),(0x1ebe97f7c18619366,39,50),(0x1aca57612aa363c5c,39,52),(0x2b45d05da46093f0,39,55),(0x286934a9ea3075f0,40,47),(0x6ada49f2d53103c54,40,50),(0x1a5fa42e74b4a3c7b,40,52),(0x4835ee98678752c3,40,54),(0x7abdbf666e73eb7b8,40,55),(0xee097b214681da5,41,47),(0xdebd35fdbf7144f6,41,52),(0x34fd8c8299d57c163,41,55),(0x267079d4356af96da,42,48),(0x357ec8cd06584023d,42,54),(0xab33e1642eedc337,42,55)]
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
theorem conclusion : AffineWireTree.Solves t4677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4677

namespace W113Vega13.C00.N4681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x90672b879e75fb929c16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x554e16883f0c30011d72,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3905360535052b02210418040d0f0f012c02]⟩,⟨2,0x17581532f5a8e2c7fe24,0x1001010100120,[.raw 2 0x1f777df 8 0x13702013a022404]⟩,⟨2,0x49e5a26fd21bf3332124,0x1001010200110,[.raw 2 0x1f77fd7 30 0x137023236643532323231322b0129042864231e210a1d321c1410029319]⟩,⟨2,0x1815a59da43fbcd370aa,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x28c2c34541a358a53338,0x2111001010011,[.raw 2 0x357ddf5 10 0x134012f012c06013902]⟩,⟨2,0x42159ee443d7e7dd78b8,0x2000110101100,[.raw 2 0x3fd775f 10 0x139020134012f012c06]⟩,⟨2,0x2a84f92f9c9e6f2409c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x40edfdb852e6ca07d558,0x110101011021,[.raw 2 0x35ddd7d 8 0x13a022404013702]⟩,⟨2,0x22036e2c0472c4bab614,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020704]⟩,⟨2,0x2621be982e759aaeece,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xbbd45116b9b57e9e48,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x36cab63341fb8aa6d570,0x111021000011,[.raw 2 0x357dff5 19 0x12c020a3905360535052b02210418040d0f0f]⟩,⟨2,0x151f7138a6a30f39c3ac,0x1001210111001,[.raw 2 0x1f7757d 8 0x138020704013002]⟩,⟨2,0x1502ca13f963d5c1aaac,0x101101010021,[.raw 2 0x375ddfd 25 0x539053705350a34052c052b021f061d02180f130136020304]⟩,⟨2,0x2aa30ce16ace735334b2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0x7bcabbad8007c239282,0x110101211001,[.raw 2 0x35ddd7d 30 0x3236643532323231322b0129042864231e210a1d321c1410029319013702]⟩,⟨2,0x1fcc69c5fb14360d959e,0x1011010200011,[.raw 2 0x1d77ff5 27 0x1380136012c06053505340532052e0a2b0420021f021802111413]⟩,⟨2,0x1801d11b59c22429ec2a,0x1011011200011,[.raw 2 0x1d75ff5 38 0x4b3a02c53602c53502c53105d52e01fa2c132910281e1f01821d02a21602c0150eba19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4681.length) := [(0x1461b4bdd09c33ed50368,13,49),(0x18f3f5f27d4f67cd905f0,13,58),(0x6a86459c8110673205bc,14,14),(0x102028bdb7bcf359d178,14,22),(0x4aafc3ca4d5de80f6560,14,34),(0x10cded54eaa75ea8572a6,14,44),(0x164f9bfa97e26726aeca,14,52),(0x8c570de79d295e8d77ac,14,54),(0xb00acced55c82c4c80fa,15,43),(0xad46f4d1473d4db10ae4,15,57),(0x56ccc5d97dd1ba1e787c,16,24),(0x48650d7e3a743c093160,16,47),(0x16bbcf27a20c88f98e90,16,50),(0x6ff6385c6b8156ddc5e6,16,58),(0x53f00b28e55874384af8,17,52),(0x18546bbb4fb0a9523018,17,53),(0x1ee22a8169c6f1e5bf68,19,43),(0xdb4a445bd758be2349c,19,53),(0x1ce469f69016c8624a0,20,45),(0xe875018ec945acf32d8,20,53),(0x538585d7b650d004fb74,21,35),(0x17c14d25a566771a02ec,21,55),(0x1856a7468df1b77a95c8,22,22),(0x1615a513f8c3c12118b8,22,33),(0x2ce34274910b57aa340c,22,48),(0xe3901144a712491b3e2a,22,53),(0x7346da1b84b8d29bb21a,22,54),(0x68d8f1e947eee602a4e2,22,57),(0x642f6cef5542641c9640,24,29),(0x65aaf7b7eb76d6bd96a,24,40),(0x1116b246f1fc498fc0cb4,24,44),(0x1685fd32feb9d841baaba,24,46),(0x18c19e06fcdeb866706e2,24,56),(0x16ddc2bddd068d00f68de,24,57),(0x3801b76494fd777ae428,25,43),(0x2a8258d6f5086fc0fd84,25,52),(0xaa6f9d0cb0f118e5d4bc,26,52),(0x50dc2072dfba0bd97dd4,26,53),(0x7dc8da9dfa0a1d8891f0,26,56),(0x346d9006b9a2c01ece72,28,52),(0x3785570efa80f09eba0e,28,53),(0x68f4412c29e1e033e81e,29,45),(0x1d996669100c2fe3f60d0,29,53),(0x2657f54ecc42b30932a4,31,33),(0x5044e59373b7e8bf3390,31,47),(0x5309374394f2f5ce5f32,31,58),(0x4aa8cee296486edcbb8e,32,43),(0x20088c0b5a9b24bdfc98,32,52),(0x669441624fc346c66b6c,32,53),(0x1297cdcc1deb5275c58e,32,54),(0xd7f3bc5984244d657408,32,56),(0x43162a4f147c6345c556,32,57),(0x60a85f704ab6baf10650,33,43),(0x8d228fcc14ea3c6727c0,33,56),(0x13a8ed10236d3232627b0,33,57),(0x14857d54be814e02ad7e,35,42),(0x15afce2edbd920770aef,38,43),(0x4778ecb7718a0417b42,38,44),(0x87a83f6938e71da3a0,38,52),(0x2f4dd6881b9c68d65423,38,53),(0x32cdd21bc1323a9f715,38,57),(0xeb61390e91ee257972c,39,48),(0x86a0d2a9150f7ebffdb,39,54),(0x207a8a63df42de51d8ae,39,58),(0x13104003ecb13aa7fffa,40,47),(0x1724c9c8d7baf47b8e69,40,50),(0x4ab4eae44343bdee294,40,58),(0x11393cc5b5b15f18d00,41,43),(0xf974b514dcee73703e8,42,53),(0x2b17d089054f4cc5cab9,46,55),(0x1df420d476e25df81a809,48,48),(0x1355c599b1140e57a7362,48,55),(0xc0c88dcf85fee0f9e411,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4681

namespace W113Vega13.C00.N4683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x43a38e5fd01e381d9a40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65ff9740f4f72fe8a558,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3905360535052b02210418040d0f0f012c02]⟩,⟨2,0x3a9f1303003ac6468508,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1370264353232323101290428642364221e2114200a1d1e1c1410029319]⟩,⟨2,0x26cd91a2e480c5c9ac92,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x46d53c205485616d150,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13902012c020404]⟩,⟨2,0x2d9b5da5aaadcfd488c0,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013902]⟩,⟨2,0x117b85eb7fe48a4c227a,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020704]⟩,⟨2,0x32fe360e667602f9b88,0x110102000110,[.raw 2 0x35dffd7 14 0x13002013b013901350134012c0a]⟩,⟨2,0xaaeeaeba115964733d0,0x1001210110001,[.raw 2 0x1f775fd 23 0xa3a0a3805350532052c0a22021d0418040d0f13012d02]⟩,⟨2,0x4153c00772780efaa4a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4fcaf4cf7c30bc4b856,0x1010010200110,[.raw 2 0x1df7fd7 33 0x1360205375f35052d01822c5f2b01270c1d1a1c0c1b181a0e1834120c1101ff1b]⟩,⟨2,0x94944adcc2be7ef50fe,0x1010010101120,[.raw 2 0x1df775f 25 0x1360203040539053705350a34052c052b021f061d02180f13]⟩,⟨2,0xc20b3a4d66832dea0fa,0x110102001110,[.raw 2 0x35dff57 14 0x12d02013b013a01350134012c0a]⟩,⟨2,0x598634ba495004d8b54,0x1001012110001,[.raw 2 0x1f775fd 14 0x13b013a01350134012c0a012d02]⟩,⟨2,0x41d866501fb1086b3ae,0x1001012111001,[.raw 2 0x1f7757d 14 0x13b013901350134012c0a013002]⟩,⟨2,0x17a8a708ba268b24c45a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0xd82a506f59dfc8c124,0x110101210001,[.raw 2 0x35dddfd 42 0x4a63a02933503f43202933101e12f01e12b07290d2808cc236422142002de1d461c089a1b0137020304]⟩,⟨2,0x18f8ca39429c0ec93fd6,0x110101211001,[.raw 2 0x35ddd7d 30 0x64353232323101290428642364221e2114200a1d1e1c1410029319013702]⟩,⟨2,0x36cdf95cf19d168a930,0x1011011200011,[.raw 2 0x1d75ff5 37 0x1c83602933501c83103db2e4b2d01c82c0e290b28501d01dc1601dc151e0d0a9419012b02]⟩,⟨2,0x1d099e3b2f97e1f7cabc,0x1011010200011,[.raw 2 0x1d77ff5 27 0x1380136012c06053505340532052e0a2b0420021f021802111413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4683.length) := [(0xce9107b3d0b25ad8ebb0,3,13),(0x265b60ee2fedf65d892,3,38),(0xfb0374d99b692b1429ea,13,52),(0x43186cbebbf0d0b7e22,13,56),(0x25fe2831fb477b0cf6d8,14,22),(0x87236f67ba5e156ce65c,14,44),(0x6f375f885fcf63b18b42,14,50),(0xa93cd44b05f2cfabc200,15,43),(0xb9cd645d91ac4b5cd46,15,49),(0x2cac85fd530768cbd508,15,53),(0x60addbb8506fea18aa4,15,57),(0xa216d209bad942a4b62,16,47),(0x7bcb84620e0a9a6596aa,16,59),(0x19fc89c22b7ec8e4cb30,17,29),(0x586511e2eb6ad619f8be,17,43),(0x33f95f234e0e3d00f7d2,17,52),(0x23f11f9d0ef1df6e63e,19,43),(0xccd28e55487c3a72f98,22,22),(0x2bd40514e337e24a850,22,31),(0x24565eb71c86b99054b8,22,33),(0x240731c9834239e5c00c,22,48),(0x292cc0c9659e29c3a9c6,22,50),(0xca17858728c21860f80,22,54),(0x64a341e467123af7d2da,23,43),(0x3f59334fe58ffba38a94,24,29),(0xad0c5216d7e1bf82f726,24,46),(0x1653aace6c5693542d36,24,53),(0x7fd4a7a7ec44ab75ba18,24,56),(0x81eb447e47efd54edfbc,24,57),(0x6ccae7c405814dccc2e,25,43),(0x2671356c5195c69d1318,25,52),(0x362a55786c4bba3adcac,25,56),(0x493805b34129bc44c710,26,46),(0x64961f09d657d48062f6,26,52),(0xa365128c786bbf9119be,26,56),(0x854dc90e2a0aea8a3dd2,28,53),(0x651e0ece04b37c970a0,29,29),(0x7756aedeec228d887c8,29,46),(0x74dd88bae187a626e616,29,53),(0x8fada6080f6c1ccebb6,31,47),(0x53fc30e827195963968,31,59),(0x5ab5d09caf5004d04c8e,32,52),(0xa99ac44b0e90a00592,33,39),(0x6923cb8b7d18ddb90fda,33,43),(0xa21f4d44a8c8ab18a04,33,45),(0x5bd09c3cb393fbb37444,33,56),(0x3df911011c811c0a339c,33,57),(0x1f86c7a877aeb1a4e172,33,58),(0x44280033f71c0da230d,38,43),(0x3817c46de7e168c4235,38,44),(0xad54c4d6f51ee42bffc,38,52),(0x19d6715181ee954fe5e6,38,53),(0xf8f4044490a496c376,39,48),(0x70a050330aab37af0c4,40,49),(0xa345d1e86565466085b,40,50),(0x1885eaa9da2e8d31552e,40,59),(0x292d17f972563e2e77d,41,53),(0x9171451d3b1c1c0334e,42,53),(0xad79c06cea7225fc2bc4,43,58),(0xebb38333c731125e06c1,45,45),(0x151e778624d73ba6f884,45,48),(0x18522b5f74249868ea0f9,45,55),(0x4c5cc0ed87d596bd1d57,46,55),(0x56017c98ca70382651f8,46,59),(0x317126ec2021fe3e93b0,47,53),(0x4b7cd1ddeb79c2c58f0b,47,58),(0xa2815077c38d5f2294ca,49,49),(0x10dfd9c5ec4481324b310,49,50),(0x3381e5ad9301d057bb53,55,55),(0x6dd7668ba3436413781,56,59),(0x1be48d3c394ac0d4868e8,57,59),(0x8a14e9810ee60f01b126,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4683

namespace W113Vega13.C00.N4684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x551cf76d18f5fae8,0x1000120111100,[.raw 2 0x1fdf55f 19 0xa3905360535052b02210418040d0f0f012c02]⟩,⟨2,0x87599216f50a2a88,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf164377c5670bba,0x1001010100120,[.raw 2 0x1f777df 21 0x13702053b053605350221041d020f020d1e030f11]⟩,⟨2,0x6972c64f35033ea6,0x1001010101120,[.raw 2 0x1f7775f 21 0x137020304053b053605350221041d020f020d0f0f]⟩,⟨2,0x1b03623d176a5796,0x111021000011,[.raw 2 0x357dff5 19 0x12c020a3905360535052b02210418040d0f0f]⟩,⟨2,0x219d240f637f8a0a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0xf9eaf22e65d0b04,0x110201010011,[.raw 2 0x35fddf5 21 0x53b053605350221041d020f020d0f0f0139020904]⟩,⟨2,0x17d8545fc9aa4ef8,0x110101011021,[.raw 2 0x35ddd7d 21 0x53b053605350221041d020f020d1e030f11013702]⟩,⟨2,0x3755cf6e77062dee,0x110101010021,[.raw 2 0x35dddfd 21 0x53b053605350221041d020f020d0f0f0137020304]⟩,⟨2,0x79eef2d535bbfec,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128012701261421141a461801af11013b012f012c06]⟩,⟨2,0x2fa51c6bd2c33dac,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ce7047a73c1e382,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x45f26d12f402ece6,0x110201000011,[.raw 2 0x35fdff5 26 0x13b012f012c06012a01290128012701261421141a461801af11]⟩,⟨2,0x14b361d5f3b3e79e,0x110201001011,[.raw 2 0x35fdf75 23 0x13b012f012c020308053a052b021d04180215020d0a0d]⟩,⟨2,0x10f695f42d7de678,0x100101210100,[.raw 2 0x37ddddf 31 0xa3a053705350a340532052c052b0620021d02180f1501380136012c020308]⟩,⟨2,0x1e49395127aaacda,0x110011000112,[.raw 2 0x35f5fd7 6 0x13202013802]⟩,⟨2,0x269b87ddd807a5e4,0x1011010200011,[.raw 2 0x1d77ff5 27 0x1380136012c06053505340532052e0a2b0420021f021802111413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4684.length) := [(0x32995f58395b2180,2,39),(0xa45f3eb4701f1a78,3,26),(0x2d33a90d71d9436e,3,38),(0x25112234587b8b82,3,39),(0x202caada438bcbe8,3,40),(0x3353b981e69dac62a,9,46),(0x113b97629e705006e,13,49),(0x6c23ea6fb79e7d6,13,53),(0x475551a046f7464c,14,14),(0x8fb42cdbbfbde3b6,14,44),(0x29729d8ca5bbcb8,14,46),(0x13acec936b5140ae,14,48),(0x43c69d3832bb9ea2,14,54),(0x18f33ba1af247f6f4,14,59),(0x3461a43b7688ba08,15,33),(0x21b723883b35c478,16,47),(0x101ba726c14f8c64,16,50),(0x20c1b71a34504370,17,32),(0xa46384908831d6ac,17,35),(0x94c936aeae97aa44,18,35),(0x2ed984bd30c1f0a,18,47),(0x40194b2267452742,18,52),(0x7a1f2e35cb50468c,21,35),(0x54e0449799863274,22,22),(0x7a0f96b9205936a8,22,35),(0x2fe59ddb7f54f6c4,22,45),(0x102f27768e3815240,22,50),(0x33529fe9b51bfc8c,22,53),(0x728900bcb9c6c60,22,54),(0x3d6dbaba49b23928,23,35),(0x119b7c6179e63814,23,52),(0x17e45ad356e8885e,24,40),(0x8856d5bac4235490,24,46),(0x2d0469cb4c77373a,24,47),(0x7c1dd7bf064579b4,24,52),(0x12623ed0ed683258a,24,58),(0x100e9af7bd19be230,26,35),(0x107698889251114,26,40),(0x74242f807fe15fc4,26,43),(0x930c8fa410537580,26,49),(0x44fdb859da2e052,26,57),(0x7c24fc384b2b10c6,26,59),(0x10f1a12d0640753c,27,32),(0x237a7d4ba7cb9324,28,32),(0x8f65fcf00dd9f9c8,29,29),(0xf9af73edf292ed90,29,53),(0x55b402a4d3dfa76c,29,58),(0x632b755e4b30398e,31,47),(0x202491f010def342,31,50),(0x16e683342de685c,32,32),(0x11fa620ff682e70,32,39),(0x5a57c253b409276,32,42),(0xad40df8e7791b62a,32,43),(0x6c6f4ff7accc52f2,32,53),(0x814ae95cbbd2b90a,32,57),(0xd5052f2a2610d074,32,58),(0x9d34e376bc031b80,32,59),(0x203c952006d793e,33,45),(0x839596c8e54128f6,33,49),(0x16f6bcba34c2372a,33,57),(0x6921053d715884da,33,59),(0xb9f63462feaa456,40,47),(0x125346d135bf91c4,40,50),(0x1fedd948e2d4622,42,47),(0x9c2866f72f5c5b,42,50),(0x7e2a5bb36ff4558e,47,57),(0x7b4c8b3bdd64c915,47,58),(0x6a9df282a170453,47,59),(0x34e0f534d1be688b,50,58)]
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
theorem conclusion : AffineWireTree.Solves t4684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4684

namespace W113Vega13.C00.N4685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4536791cf1a17c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x82512dcadd3d0,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390224020306013702]⟩,⟨2,0x169aab245e21a0,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013302]⟩,⟨2,0x1273aff00df0ac,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040137020304]⟩,⟨2,0x166b6ecb760228,0x1001010200110,[.raw 2 0x1f77fd7 35 0x137024b3902de3501af3201af3104290b2801c82302de22502146206e1c4610078419]⟩,⟨2,0x4b6ce19d5882c,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201390224020306]⟩,⟨2,0x3eec16e5c10fc,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370203040139022404]⟩,⟨2,0x1954737e887990,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x70c083fd38438,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x9f3f85300ba4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,0x16ab65c3b35880,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020704]⟩,⟨2,0xaedae4d48408,0x110101211001,[.raw 2 0x35ddd7d 35 0x4b3902de3501af3201af3104290b2801c82302de22502146206e1c4610078419013702]⟩,⟨2,0xffe78fb2f032c,0x1001210111001,[.raw 2 0x1f7757d 8 0x138020704013002]⟩,⟨2,0x1411e1cc3988f8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0x3fd7001c60158,0x1011011200011,[.raw 2 0x1d75ff5 37 0x1c83602933501c83103db2e4b2d01c82c0e290b28501d01dc1601dc151e0d0a9419012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4685.length) := [(0x2941131f854930,3,16),(0x1fddb10c0e7d78,3,26),(0xa94875e1c5f64,3,39),(0x81db8e484985d4,13,44),(0x5ff2f320948854,13,49),(0x1beb4cb5049158,14,22),(0x8166e99cd3db0,14,44),(0x145b57fa8f0f68,14,50),(0x966864e2ba3d8,14,54),(0x1d4130dd20ed6c,15,43),(0x702cc692dfd40,15,49),(0x26c109913db98,16,24),(0xbd20770d50098,16,43),(0x1ee6bb0825a0e4,17,43),(0x2838b2809aa680,17,52),(0x261c5b9d6f8d7c,17,54),(0x144ee131910e18,18,54),(0x753bac303ad8,20,45),(0xc7935ff2cf910,20,53),(0xc609fc5529a14,22,51),(0xbd4137fdfbf48,22,53),(0x5410eeeb3ac48,22,54),(0x7d1485c83cc60,24,29),(0x47a26b138e8128,24,34),(0x7e19d0cec705b0,24,36),(0x50cae5ece1e54,24,40),(0x14429d9c63ebac0,24,44),(0x66728b77c7dd88,24,46),(0x47f6c56fd8040,24,48),(0x22ef38151b7b78,24,49),(0x28414fa8552ce0,24,52),(0x7b716f931ecd38,24,56),(0x14d08c0f837464,25,43),(0x2237e5a71cade0,25,56),(0x11a1aeb406465c,26,52),(0x3ca1db328b3c60,26,56),(0x62a20172d00f0c,28,53),(0x1175a2f3621468,29,29),(0x20c3a8ade1bc90,29,44),(0x345746f1959688,29,48),(0xaadc997539274,29,49),(0x5086b885901f4,29,53),(0x2f8c418ccc4b18,31,49),(0x40f983989fdd18,32,36),(0x5562219d8b92ac,32,43),(0x1be7fcd7e74758,32,48),(0x64b11cdcbc2d0c,32,56),(0x2f3eb6c4d8d8ec,33,43),(0x33bf321d908cf0,33,44),(0x2a0561080d71e8,33,49),(0x1cfd186ece241c,33,56),(0x18d6d0be63e88,34,53),(0x8a3d8fbd1afac,38,53),(0x3cc9a4a21cb18,38,56),(0x5f45a6dad31a0,40,57),(0x307e05187fb32,41,53),(0x8943e86b59173c,43,47),(0x41cabb0a8b18f8,43,54),(0x71907e751e2cd8,44,50),(0x683a2b19f77786,44,57),(0x665565efe16dcc,45,45),(0xdef4bf9eef3684,45,46),(0x704112e64751bc,45,54),(0x26552a1b43a4fc,45,55),(0x7225d9b41e42a6,46,47),(0x114a0122993c6aa,46,57),(0x13a568108b5cc8,47,56),(0x6e13573e5a66e1,49,49),(0x4d6eceff7715d4,49,56),(0x2ff3422354001e,50,56),(0x47218414ddbd6d,51,51),(0x83e11156979614,51,54),(0x3e2bbeabff04cd,52,52),(0x1b168a5523148,52,57),(0xbb61366c6de272,53,55),(0x205a2330c42d40,53,56),(0x61f2a50787fddd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4685

namespace W113Vega13.C00.N4690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa9855a35551fe369d536,0x110101010021,[.raw 2 0x35dddfd 33 0xa3c0a380f361935053405310a2b1e240221141d0210060d0a033c1b0137020304]⟩,⟨2,0x1b3b338065d171003d2e,0x1001010200110,[.raw 2 0x1f77fd7 26 0x13702323c64350129042864231e2114200a1d1e1c141001e115]⟩,⟨2,0x9951b46e05bbc269f438,0x1001010100120,[.raw 2 0x1f777df 32 0x137020a3c0a380f361935053405310a2b1e240221141d0210060d0182033c1b]⟩,⟨2,0x81b85724749314e22f44,0x1001010101120,[.raw 2 0x1f7775f 33 0x1370203040a3c0a380f361935053405310a2b1e240221141d0210060d0a033c1b]⟩,⟨2,0x7268a91e08e3bcee0390,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x68375aa6aaec7226fe12,0x101101210001,[.raw 2 0x375ddfd 29 0x413932350a340f325a2c412b012a0128061d06190c1269170136020304]⟩,⟨2,0x985a5301b530a0e97f5a,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013c0131012e012c0209020b]⟩,⟨2,0x78cc4de08663ad7e38fc,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053c0538053605350531052b0a24021908180a031415]⟩,⟨2,0x256e69e76cd3db153190,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x44f0096ad6639b5d9584,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53c0538053605350531052b0a24021908180a031415012c02]⟩,⟨2,0x8d5d9dfa6289a237714,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x139020132020304]⟩,⟨2,0x57b73794186427b13388,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020304013202]⟩,⟨2,0x34e8ca41f90bcd60157a,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0201c83602933501c83103db2e4b2d01c82c0e290b28501d01dc1601dc151e0d0a9419]⟩,⟨2,0x4f02ffc0b30d9047e25e,0x1001210100100,[.raw 2 0x1f777df 32 0x13a020a3c0a380f361935053405310a2b1e240221141d0210060d0182033c1b]⟩,⟨2,0x3d21454422bdae8e6bf8,0x1001210101100,[.raw 2 0x1f7775f 33 0x13a0203040a3c0a380f361935053405310a2b1e240221141d0210060d0a033c1b]⟩,⟨2,0x1612235f40546e4b269a,0x1010010200110,[.raw 2 0x1df7fd7 33 0x1360205375f35052d01822c5f2b01270c1d1a1c0c1b181a0e1834120c1101ff1b]⟩,⟨2,0x3058f675f7c8cc91891c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x5d8474a327565dceb1a0,0x110201011011,[.raw 2 0x35fdd75 32 0xa3c0a380f361935053405310a2b1e240221141d0210060d0182033c1b013a02]⟩,⟨2,0x3ec20c1128f5bb98f0a6,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x2fb926e718bdea381be,0x1101002010011,[.raw 2 0x177fdf5 12 0x13402013801350133020908]⟩,⟨2,0xf5059458758e1daabc8a,0x1110010000121,[.raw 2 0x15f7fdd 23 0x13c0205380a370a35052f0a2e052b081d021828030f13]⟩,⟨2,0x38182285601c2d1e33da,0x1101110200,[.raw 2 0x3f5d5ff 14 0x13901380135020908013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4690.length) := [(0x48cfea11380a7391b40e,3,39),(0x1a41c9e0331840a49908,3,40),(0x8d6dca3d3719299aa5c,9,40),(0x1092e11fa320a11a3e80,13,31),(0x6be249980456c9c1cce0,14,35),(0x10d1fa1fc7bf8303d1ec,14,40),(0x16e894e2ed8d6c52e569a,14,46),(0xfc1468acf7fd51f7fa40,14,52),(0xa612e4e9d49bb2eadf44,15,60),(0x22b2c4560910d40ade48,16,24),(0x1368bbadd278b850b6790,16,43),(0x40d2306ecf0d410add98,16,47),(0x2df1484972e5dc693bf2,16,57),(0x1c28b4b77c37c928a0fc2,17,52),(0x3a60d3a7c22b0f97dd2c,18,22),(0x29ad4c9a2570b00949004,18,35),(0xca5cb0c00602b8071a30,18,52),(0x4b091514ac954f486c0,19,53),(0x384e519a49a38b66ed70,22,22),(0x1d678c4d2408eb017d934,22,35),(0x1fddd3d8214b0f77cd0a,22,39),(0xaba8dd1f7e3bfd7bc3c,22,40),(0x1822da0803e4ca35d21ea,22,46),(0x8931b8bfe9e27c3b9814,22,51),(0xda6bcf3d19e1d2355e6e,22,54),(0xa4bdac47828f99934b74,22,60),(0x8a61241de2e2eef0995c,24,24),(0x3341e74cdaaf38d27d66,24,40),(0x1048c32bda833efa3b0a,24,41),(0x3d144934d47f0f5f93d82,24,46),(0x1e67c09497540766ccf90,24,47),(0xf130473f0a9b138bc00c,24,54),(0x462d06fd923d4c17528a,25,52),(0x25b859510460f5e7084b0,26,53),(0x2850fbd78045912801ba,26,58),(0x13a71ff643a616641dc38,28,43),(0xa1a0942a9c6bd7fa0538,28,53),(0xf8a5f5235d55d8e9567c,29,29),(0x3e57d409c480d77ab8,29,31),(0x2dde1b83e0d59d31eb20,29,40),(0x1dca65d05457d317427e8,29,46),(0x26082860907a88d9a90fa,29,56),(0x2ba2ba418a25fbd30606,31,47),(0xe17f299986c77c2c4a7c,31,56),(0x13e181a4d00f698528976,32,43),(0x169c4790d7cef3dda2d0c,32,58),(0x243734d86b953152cd2c,32,60),(0x664cbf07f82bcbd92e3e0,33,36),(0x52fca0b0beb095aadb4c,33,49),(0x16c3be594bfa1157ccb1e,33,53),(0xae19092476669d183fc,35,42),(0x788e6c80e9769766a6f9,38,53),(0x24db8191b9386f366ebb,39,53),(0x7766f8fa2802ad16ef87,39,56),(0x4b082b36bb22e1fe1379,39,57),(0x1ded0ef309fc7b56d38d,40,44),(0x1515acce2b763cefad13,40,53),(0x2b0873de1af54e1663de,40,56),(0x4ca709330690804252bc,41,53),(0x6b48d292395bef4915e,41,56),(0x2e4512ff768a083d5fac,41,57),(0x110f24bb4236984df718,42,43),(0x329434318c1f4a7d8e51,42,53),(0x4839d3972d887e359596,42,56),(0xaaff004a6411af42e388,43,43),(0x59beb1077c4f3704a0a0,46,57),(0x6a53484aa707d945aedd,47,58),(0xa4f3724b0b20c648ae66,52,52),(0x14684a286dea758435e44,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4690

namespace W113Vega13.C00.N4694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1fbba8cd0473b8a4834,0x110101011201,[.raw 2 0x35ddd7d 8 0x13f020004013702]⟩,⟨2,0xba85615fd6ca7eef6e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x65205f781f1470fb22,0x110101010201,[.raw 2 0x35dddfd 12 0x13f013d012c060137020304]⟩,⟨2,0xe75ef7638fd3803814,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x19256e8cf587e26286,0x1200100110100,[.raw 2 0x1fdf5df 17 0x13e013a01360134022b020b012c020304]⟩,⟨2,0xc06aff70678f0de912,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0x10d0cfc2956243793cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21deb02e41383e4f4c,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0201c83602933501c83103db2e4b2d01c82c0e290b28501d01dc1601dc151e0d0a9419]⟩,⟨2,0x19580d46ae828a75676,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x139020132020304]⟩,⟨2,0x1f796915f067989386c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1190a8a4f02da9cfe4,0x110012001111,[.raw 2 0x35f7f55 15 0x132020304013e013c0139012e0209]⟩,⟨2,0xea410838abc5f8a70a,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0xc2781c6695f2b1a34e,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x30dafbcc823205ab44,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0xf0e79a02154a80b812,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013c02]⟩,⟨2,0x5c61c9612d05879dd8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c020132020c04]⟩,⟨2,0x2ed22eaa0b0a992af26,0x1001010200110,[.raw 2 0x1f77fd7 38 0x1370201963e01963603c23501963201962b0129182804d82301be21321d01be1c781009c919]⟩,⟨2,0x2fad36ebb213986b1c,0x1001010101210,[.raw 2 0x1f77777 12 0x137020304013f013d012c06]⟩,⟨2,0x826af2220ad9948670,0x101101211000,[.raw 2 0x375dd7f 26 0x1c83c1934642c01c82b012804271e121e0d02ac110136020004]⟩,⟨2,0x333dae32b435d87c2c,0x110101011200,[.raw 2 0x35ddd7f 8 0x13f020137020004]⟩,⟨2,0x5b4df049b09b8f95cc,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13e013c0139012e02090132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4694.length) := [(0x3a69b66a47e4b59e204,3,16),(0x2b7bd6bbd81b36720d4,3,20),(0xfba4f436f5aed82,3,41),(0x5f0c4f05ee8d600976,13,40),(0x46b01f2883deaa49ca,14,52),(0x14cb1e10ed5ceb2fd66,15,43),(0x65d8424ee7ed44e3c8,16,22),(0x1411f5801bb803e243c,16,24),(0x550633e95ededaa2d6,17,43),(0x1924ed3b44b3dc3d578,17,52),(0x26e41c6b41eec6d341c,18,43),(0x1516a5246b58c1ad2ee,18,53),(0x364c8e2f9be0cdcd304,18,56),(0x3d3cded100450587112,18,61),(0x2eb16570d103f2f70d0,22,49),(0x3af47f73f6d9a4a3876,22,51),(0x43fc97090715533c0be,23,43),(0x55b2da04555462a4c0c,24,34),(0x60be05aa9489849fa08,24,36),(0x1e6b0e5d453ede3f32,24,40),(0x2ce353f7431fb4b9b96,24,46),(0x1ed1f74dc0d95aedbaa,24,60),(0x902b226cbde54436e20,26,36),(0x544c45699907966b4,26,40),(0x3e1c2c7201b0f72a1fa,26,49),(0x1601c5296b2fdfeb7f0,26,58),(0x53b50e9171d60b48fac,27,53),(0xde94ff9c853ab63d0,29,31),(0x55359c15552a6e37120,29,36),(0x13ffcf747b09d83f1a6,29,44),(0xa2c5f9183709ab9b94,29,46),(0x2787b25f2e78b9a7442,29,51),(0x1f9daf044efe08335c,29,53),(0x48dc990c872f8ea60d0,29,58),(0x586e877a87d22ebe018,29,60),(0x2a20c0d5a8e73ed9fc6,30,43),(0x129c9849922771c3c88,31,43),(0x3d8c0ef48f7686ec44c,31,54),(0xb7a5bf6ce2cf796b156,31,56),(0x1ee1cb99b30f8f5c424,31,61),(0x1fdb5703d45f3d64fac,32,43),(0x3a17898f182e17167c,32,52),(0x2fa8c3439b8d637a560,32,53),(0x699c3d896328d3ba5a,32,61),(0x664743fe4f231d695bc,33,36),(0xd506063554ea1389ad0,36,63),(0x1adf3f86a95d7e11ea,38,52),(0xee9d3717b94a06ed6,38,53),(0xe35e89bf6f526728d7,40,44),(0x12c8d0bc1e8b610e925,40,53),(0x872c1b72a911a7b93e,40,61),(0x12c945173fad716b198,40,63),(0x4e002f63bc401b99fe,42,43),(0x1a0854f414aee90762,42,53),(0x4c72bca6e4c1daad630,43,43),(0x9ed4edabc5270baa58c,44,44),(0x2b678773b439add4b4c,45,55),(0x59968fc6f64a2dba766,47,58),(0x6ea8bb141624c53f6ec,48,48),(0x3d00f1607419333ca0f,49,61),(0xa3fb8250f4a5dfab819,50,61),(0x93a5ce092a55512ea4f,50,62),(0x1147f730b88571a997e3,52,52),(0x9afe4147dfaf63064c2,52,56),(0x4ff22f7058c37c9e4e2,53,61),(0x2343b87abf78c516593,53,62),(0x1b83a8a9e48c075849ef,54,58),(0x143b7f9de7e1711f5cf,56,61),(0x17c7ffb0ece07c590d1,58,60),(0x43feeb697e7f1a1f162,60,60),(0xd9f579fcff62f40b6e2,62,63)]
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
theorem conclusion : AffineWireTree.Solves t4694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4694

namespace W113Vega13.C00.N4695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0xa04b438e3ae8e2bcaa61a0,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53f0a38053605350a31052b0a24021a08181413012c02]⟩,⟨2,0x48d3654a711cca60b4edd8,0x110101010021,[.raw 2 0x35dddfd 27 0x53f0538053605350531052b0a240221061d020d14150137020304]⟩,⟨2,0x43f361ca5c7f5902f550e2,0x110101011021,[.raw 2 0x35ddd7d 27 0x53f0538053605350531052b0a240221061d020d28031417013702]⟩,⟨2,0x584015b8b6d6a1bdb7bf8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x41da49b62f8201fc0a5a70,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053f0a38053605350a31052b0a24021a08181413]⟩,⟨2,0x829d7f6759480cc9aaed02,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f0321de8ae8141f6e2270,0x1001210100100,[.raw 2 0x1f777df 27 0x13a02053f0538053605350531052b0a240221061d020d28031417]⟩,⟨2,0x528bd2192e071dfd0ca4c6,0x1001010100120,[.raw 2 0x1f777df 27 0x13702053f0538053605350531052b0a240221061d020d28031417]⟩,⟨2,0x13649d08d130e5afcc8332,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020304013202]⟩,⟨2,0x42089cbca92bd67975416c,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0201c83602933501c83103db2e4b2d01c82c0e290b28501d01dc1601dc151e0d0a9419]⟩,⟨2,0x2c84411239652c08de69a4,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020139020304]⟩,⟨2,0x5ec86fb687278477196bec,0x101201010011,[.raw 2 0x377ddf5 25 0xa3f053c053a0538053514340a2b061f0a1d04181e15013302]⟩,⟨2,0x4d785973cb6e26861ed74,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013c020c04]⟩,⟨2,0x2936ca96b9e2756beb489c,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53d3739053632320a2c02292c16730f013f013c01380131012b0a]⟩,⟨2,0x441b573c627074fead6a4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x2bc85c31698fa89dbae12,0x1010210101100,[.raw 2 0x1df775f 25 0x133020a3f053c053a0538053514340a2b061f0a1d04181e15]⟩,⟨2,0x38872f11c014d4f4f96c64,0x1101002010011,[.raw 2 0x177fdf5 10 0x13402013c0133013206]⟩,⟨2,0xff37bc1a4928a259dcb06,0x1110012000111,[.raw 2 0x15f7fd5 21 0x53f0a3b0f3805320a3102190210060e1911013c02]⟩,⟨2,0x381031aa770610db68fc8,0x1110021000011,[.raw 2 0x15fdff5 23 0x13f013801310605380535052c052b021d061802160a0f]⟩,⟨2,0x2257137c5aa49457632a56,0x1102111000,[.raw 2 0x3f5f57f 21 0x13c02053f0a3b0f3805320a3102190210060e1911]⟩,⟨2,0x12d43943388d8be8d59f38,0x1110201000011,[.raw 2 0x15fdff5 23 0x13f013101300605380535052c052b021d061802160a0f]⟩,⟨2,0x5030c885e50ac3030188dc,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002233f14351e31192c0a2b021f061d021a16180416040f3217]⟩,⟨2,0xa4a46aed6843032c554d4,0x110101000120,[.raw 2 0x35ddfdf 23 0x130020a3f05360535052b021d021a0218040d1e030f13]⟩,⟨2,0x92a64d0a6f0e299417c20,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a3f05360535052b021d021a0218040d0f11]⟩,⟨2,0x315011e81f7efd2f5a105e,0x1001010110021,[.raw 2 0x1f775fd 21 0xa3f05360535052b021d021a0218040d0f11012d02]⟩,⟨2,0xde2a149c8f65b59d955fe,0x1010010100120,[.raw 2 0x1df77df 21 0x13602053f053c0a34052b041f041d021814030f11]⟩,⟨2,0x2e1a6550fbcbfc92678c8e,0x1010010101120,[.raw 2 0x1df775f 27 0x1360203040a3f053c053a0538053514340a2b061f0a1d04181e15]⟩,⟨2,0x340977b32fc3797f08837a,0x1101211000,[.raw 2 0x3f5dd7f 27 0x13c02053f053e053d05340f320a23142202160410020f020e1917]⟩,⟨2,0x23d521daa166ccb518dad8,0x1001210110001,[.raw 2 0x1f775fd 21 0xa3f053e053d05350a2c021d0618020f0f11012d02]⟩,⟨2,0x4776bc0250929431d73a,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13e013c0139012e02090132020304]⟩,⟨2,0x57ed14729c85e14c4837a,0x1110010200111,[.raw 2 0x15f7fd5 27 0x53f053e053d05340f320a23142202160410020f020e1917013c02]⟩,⟨2,0x4208af2c4360888c0b21c2,0x100101210000,[.raw 2 0x37dddff 30 0x13f013e013c0138012b0a012a01290128012701261421141a461601af11]⟩,⟨2,0x2b8e24f0a3cdee247e3a44,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13f02012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4695.length) := [(0x1533ea33088987409fa294,13,40),(0x107f49fd9b77051b4d0e6c6,13,49),(0x3b388c9dbb611bbb587a8c,14,14),(0x30f3ee8d726eef836cd443e,14,63),(0x17289cfe85b1286f5d41a1c,15,43),(0x866a734a80a7b5fd90a7d8,15,49),(0xd16c21185acf59047877c0,15,59),(0x50967936bdf88922099a0e,16,43),(0x67bf3f65f2ead8cfdd8c70,17,43),(0x2363afcd9313f2db0447e,17,52),(0x7b2719d523eba7402ca78,18,43),(0xad2c7fe9e8652c203056a,18,52),(0x61c4253c3d81bd62d68326,19,43),(0x3886ba48c43c4e5f352788,22,22),(0x8ee1d524ba91eeeb6690e,22,40),(0xb4499dca292f54595d1ec2,22,54),(0x9d6a0f8d506986ce153b2e,23,57),(0xee6e4ca14402154fd096,24,39),(0x2efcdb82195bdc1af5a21a,24,40),(0x7145b9b7bf9faca6741ad2,24,47),(0xebb1ef673620350382b378,24,54),(0xcf93d4fe4b2fbd8b2e6f08,24,61),(0x475ccb582930b93ab33a84,24,63),(0x8d52f83ee0d5865f51bc34,25,57),(0x242891e8b9b2ec84b4fffec,26,63),(0xab086df919e0d6afac08aa,28,53),(0x6badefb33e30999b806df2,28,63),(0x2f5a681397d0a47e4c670c,29,29),(0x3af7dfd87c60d7198b55c,29,46),(0x40323bdaa00c9d834bc322,29,53),(0x1fba1d7b0de9764f00f210,30,43),(0x87cb110609ae1d1c506db4,31,33),(0x10d8a8434f0588599f06fe,31,50),(0x1db74d5ec98fbaa1633d7e,31,56),(0x219f3ccb2596e07480a1cc,31,62),(0x9c00e1915caab29b3975b4,32,43),(0x105e04a66cf061bb92b4e8a,32,63),(0x372ffbd0634c5db738660,33,43),(0xf87ea9d0292913d78b76b0,33,49),(0x7bf62c884914a2fa0dcc54,33,62),(0x1d116b51b6f153d4eeb4dc,35,40),(0x152a65c0c7b7bdabc5faa5,38,53),(0xdad0fa21bbe9051bf2ffc,39,47),(0x2a5e9e71a01781a4b3a99a,39,56),(0x150f7307360a73fd73d778,39,57),(0xb3b4244fac9ccbe810e03,39,60),(0x20d404cc3a407089fde20d,40,44),(0x120cdc00b52ee513d66357,40,53),(0x258a300a09b85813360e0e,40,56),(0xb9161cf73f0ed6242162f,40,61),(0x71fc735f23ea047c7e1b,40,62),(0x25b0f5e97d3ea7e0e0c3c5,41,53),(0x16838a2f7f4ca6e9a8ba7e,41,57),(0xa1c5abf1c9a65337e5ede,41,61),(0x35bf3118240c4fda8dddfb,42,56),(0x35b9b3f8f29eac7c63b0081,52,52),(0x1a0c280a1e35c576a124647,60,60),(0x96606611d1f0f4984b693c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4695

namespace W113Vega13.C00.N4696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa024ec4e7a6d8332750,0x1010210101100,[.raw 2 0x1df775f 25 0x13302053e053a05350f34052c052b0a24021f061d02181415]⟩,⟨2,0x345974f8373b7c8b310,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x20e6135c22c66aa10668,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0139013106012c02]⟩,⟨2,0x250cd0c1eee11c5c0de8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131012b06012c02]⟩,⟨2,0x813e249c9a257723f02,0x1002100110100,[.raw 2 0x1fdf5df 10 0x13902013e0131012c06]⟩,⟨2,0x223f041bc13dd462186,0x101101010021,[.raw 2 0x375ddfd 29 0x53e053a05350f34052c052b0a24021f061d02181415013e0136013106]⟩,⟨2,0xcf245e5190d7777376e,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13902013e0132013106]⟩,⟨2,0x9ed2dec4b60dc90a8ae,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370131012c06012b02]⟩,⟨2,0x1dd12705458df32a873a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x2a2c7f26592b03c62cb6,0x1001010200110,[.raw 2 0x1f77fd7 30 0x137023236643532323231322b0129042864231e210a1d321c1410029319]⟩,⟨2,0x34df07bf5a9994b5b14,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013c0137013106]⟩,⟨2,0x6cb4079bff8596eb824,0x110101211001,[.raw 2 0x35ddd7d 30 0x3236643532323231322b0129042864231e210a1d321c1410029319013702]⟩,⟨2,0x10c69d2dd1a3b324f256,0x101201010011,[.raw 2 0x377ddf5 25 0x53e053a05350f34052c052b0a24021f061d02181415013302]⟩,⟨2,0x17ed8d3989be3515fc28,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c0201370132013106]⟩,⟨2,0x486b19639c8f9a553c0,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13701320131022208013c02]⟩,⟨2,0x89650c7da022bfc7364,0x10112101100,[.raw 2 0x3dd775f 10 0x13c0133013206013402]⟩,⟨2,0x989e88299c26792c640,0x10110101120,[.raw 2 0x3dd775f 23 0x143e0a3605350a3305310a24021f061d020f1413013402]⟩,⟨2,0xb2b904bfbdad4c090ca,0x1101001010021,[.raw 2 0x177ddfd 23 0x13402143e0a3605350a3305310a24021f061d020f1413]⟩,⟨2,0x1c41a0ab5d436946d4,0x1011011200011,[.raw 2 0x1d75ff5 37 0x1c83602933501c83103db2e4b2d01c82c0e290b28501d01dc1601dc151e0d0a9419012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4696.length) := [(0x8998700f9bce2452c1e,13,40),(0x1203739f21975173314c,14,52),(0x3478c7143f7edd54dc8c,14,54),(0x168a91aee2aedc59c2da,14,61),(0x40ee0410fddfacebcbc,15,49),(0x127c2a0e3c9602c96120,16,43),(0x1b75515166a1e49eafb4,16,49),(0x2cb55cc22903109e53c6,16,56),(0x706e9426cc847228b858,16,59),(0x1cd3f1e9ffe3fd816872,17,52),(0x2dba9b811f14ef53db4e,17,53),(0xb4e307787302e4a59c,17,61),(0x272a4efd1ea8a39ccbe4,18,47),(0x3adcc38d7de6ea3bd5b4,18,53),(0x5cfc54c6ecfb2efc6a30,18,56),(0x4f49623a781e182117ac,18,61),(0x5851b62ca9c1d5c66736,19,62),(0x1a962c47eb62fd917538,20,49),(0x765bc9b4173a0dc26308,20,62),(0x1fbcd21ab6f338c0b038,22,24),(0x7735039e90601538b2a2,22,49),(0x261545c59c34e45045be,22,53),(0x63f6031735cbb868050,23,62),(0x5bb2a2f6cdc369ec811c,24,34),(0x4a1dfce7e644a29f214,24,40),(0x36f51460506faa27b810,24,46),(0x2ac440fdd548d9bf6a9c,24,47),(0x3f7a588eebab6d2071a,24,52),(0x69074bddf673a16fa964,24,53),(0x13a5f5d7fa5913a79692,24,54),(0xc2ab0f2e4a6864b7c2e,24,59),(0x6eacdf04e1cfe00c166,26,49),(0x2314ae0d8b243ef820c4,26,59),(0x4e4525c14daa8181367c,27,53),(0x6bd8e18a0542350aaf82,28,53),(0x14328751185734e7b47c,29,29),(0x2c9d45166cfc986624e,29,40),(0x1f744f9955b2f0c29262,29,48),(0x387156fd513e483838dc,29,58),(0x6a581578938eef7751c,29,60),(0x19de280ae09d1ad1b9e8,30,43),(0x911cf8f50d1f134791a,31,43),(0x4f959e93e5c4ee07044e,31,56),(0x31aa3a76e2858a424c74,31,61),(0xb91eb1127ade749dee0,32,36),(0x6c021f254d210c59830,32,43),(0x7486980efe8e9a027bae,32,49),(0x4ccd7cbca07ead3f6b08,33,36),(0x107a2295281419f2908a,33,48),(0x25461c23e5065699fc72,33,58),(0x21f92e68fad9cd30116,39,47),(0x1030200cccda7148910,39,52),(0x16ce661d37795ef2563,39,53),(0x8489cea47e1f01d9995,39,62),(0xa9c10ca06440c98d203,40,43),(0x476f4151d7774ea05e1,40,53),(0x12b5ca3d2d1b70b2533,41,62),(0x3b8cbb73ec5f8279719,42,43),(0x196046086564ff7010c,42,56),(0x6b727e6c33902f2f812,42,61),(0x571b575a68d224accee,42,62),(0x73c7ec9fc2250668e5bf,43,43),(0x68097595293e1229cc55,43,53),(0x10b3f5dcf749391a40d0f,44,44),(0x4b524e6b4760738fb1b,46,52),(0x3175f2f9e24c686c7c7d,46,57),(0x1d5bcfb95c6ae59e1d04,46,59),(0x1bf7d99dead3f29db89f,47,49),(0x112ee7946a37f90ee890d,47,58),(0x1450d7b8c39693c5fe0d5,52,52),(0xab51493dcf42540d6553,56,58),(0x1b0b9508ac5ca7c484dd,57,60)]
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
theorem conclusion : AffineWireTree.Solves t4696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4696

namespace W113Vega13.C00.N4698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x100d6ab03d7db1439db088,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x5502fcd141a29082075a4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131012b06012c02]⟩,⟨2,0x1d2b7a55b7911f18ade754,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370131012c06]⟩,⟨2,0x6aef4e65de455e2db9498,0x110101010021,[.raw 2 0x35dddfd 29 0xa3e053b05360a350532052b14240a220421081d080d28170137020304]⟩,⟨2,0x8af40100e0c7bba9bfd68,0x110101011021,[.raw 2 0x35ddd7d 27 0x1e3e0f3d1435193114220821041f081d0e1a040f020d3c17013702]⟩,⟨2,0x2e441189913bd58265b80,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020304013202]⟩,⟨2,0x975c7fa92274ba8c69d98,0x110201000011,[.raw 2 0x35fdff5 24 0x13e020004012a01290128012701261421141a461801af11]⟩,⟨2,0x2434fb5c8adb9141af37c0,0x110201000010,[.raw 2 0x35fdff7 21 0x13e0201af3b042a0b282821461b6e1a6e1803c20f]⟩,⟨2,0xf6158aaafb17d9f39672c,0x110101000020,[.raw 2 0x35ddfff 20 0x13e02012a012901280127012614215a1a01af0f]⟩,⟨2,0x46595b1a1f500168f82e4,0x101201010011,[.raw 2 0x377ddf5 25 0x53e053a05350a34052c052b021f041d021a02180f15013302]⟩,⟨2,0x480da98f578183f17f4f4,0x110011000210,[.raw 2 0x35f5ff7 8 0x13802013b020904]⟩,⟨2,0x2a7b566b0c9d398d3c9c4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370131012c06012b02]⟩,⟨2,0x9903de9db4ebc0c83ae9c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x16d22f751bc79a2c668a0,0x1010210101100,[.raw 2 0x1df775f 25 0x13302053e053a05350a34052c052b021f041d021a02180f15]⟩,⟨2,0xbf1fb6d11cf83f4e8e800,0x110101210000,[.raw 2 0x35dddff 36 0x643e5f395a3864365a350532642b08285a231820281d0419120d01fa1b01370203020006]⟩,⟨2,0x2dbf5ca30f547f3a90448,0x110011001210,[.raw 2 0x35f5f77 10 0x1380203040139020004]⟩,⟨2,0x2b0fa153467c2c24c7528,0x1001010200110,[.raw 2 0x1f77fd7 42 0x1370203903e02f73b02f73605ee3502f73202f72b0e294c280bdc23322204d82103b81c018c1017b81b]⟩,⟨2,0x6a5bca9bbe0c2f92e136c,0x1001010100120,[.raw 2 0x1f777df 27 0x137021e3e0f3d1435193114220821041f081d0e1a040f020d3c17]⟩,⟨2,0x85c56691704b79f1fb4a4,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c0201370132013106]⟩,⟨2,0x124206e9ab85d5ab7791c8,0x1001010200111,[.raw 2 0x1f77fd5 33 0x137020004373e0a3d0a350a2f0a2b02280a231420021c101a0219020f020d4b1b]⟩,⟨2,0xcf00fba231b8aa3ca4288,0x100200111100,[.raw 2 0x37ff55f 19 0x12b020a3e053504180216020e020d0a00050f]⟩,⟨2,0x1a3ac1ff015903b93bde4,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1390135012c060136020b020306]⟩,⟨2,0x4325994313d16673385c8,0x1001102110001,[.raw 2 0x1f5f5fd 33 0xf3e0a3b0a3a1e391e3514340128041d0219041702160615040e3c1b0138020304]⟩,⟨2,0x20934828a3cc33393a7cc,0x1011011200011,[.raw 2 0x1d75ff5 26 0x2c53e042911280427282101aa1901aa1601aa1506d211012b02]⟩,⟨2,0x4267d5dd9098079e7d524,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13701320131022208013c02]⟩,⟨2,0x71b01ffde793f3afaa380,0x1010010201110,[.raw 2 0x1df7f57 31 0x1360203041e3a2339323528340f323c2c412b012a0128061d0c1c06196919]⟩,⟨2,0x244728f327bf1d5442524,0x10110101120,[.raw 2 0x3dd775f 25 0xa3e0a3d19360f350a2b0a22081f061d0a1806161e15013402]⟩,⟨2,0x55236fc8174c2b4c60ff0,0x1010010100120,[.raw 2 0x1df77df 27 0x13602053e053a05350a34052c052b021f041d021a02181e030f17]⟩,⟨2,0x33bf10761f16cf144550,0x1011010200111,[.raw 2 0x1d77fd5 61 0x193b323a0390394b3603a932022a0b2902286422281d141902de16140d07b61b4b3e4b3d3238193601af354b343231642e02932b042801260a1802c519]⟩,⟨2,0xe6ce643904ffa3feee94,0x1101001010021,[.raw 2 0x177ddfd 25 0x134020a3e0a3d19360f350a2b0a22081f061d0a1806161e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4698.length) := [(0x11b9740ea4097070b1eff0,13,13),(0x2ff85230259647a546d90,13,14),(0x2aca57d1877453fe64db8,13,29),(0xbcbba41830694c52ed068,13,49),(0x1c062ff02823e6e727c494,13,61),(0xcc2cbe89970b9d0709a78,14,14),(0xadd1cd3e47768f58da800,14,31),(0x1302cbf2b9f0b6c839640,14,40),(0x563ce520785614e75257c,14,49),(0xa7585689ed0bc7944ef4,14,62),(0x1a3da5a736232e9e1ffb74,15,43),(0x2bd1e4e2e4c84464e2f6b0,15,49),(0x5fe964f1b00afca357238,17,43),(0xbe02edceac43e6490dfb4,17,53),(0x2ee99688ba1272db948c0,18,32),(0x1657882eed9eca3465a284,18,52),(0x5d6d4751249ee9be543c,18,59),(0x71b01ffde793f3afaa380,22,22),(0x15e15819ef5aed1b24da90,24,32),(0x81e1f80a68dfd9e47b94e,24,40),(0xb23ef2e5f940465a60118,24,62),(0xce3305a6aa7f4ef2c2ab0,25,60),(0x24083d438a351ba5e9e5d0,26,49),(0x157954aed15e0cf7d11580,27,56),(0x164651cd309b30ee20d864,28,53),(0x5a5c4c1c6b3c2c387775a,29,40),(0xbd0b7ab0c9d52af29870,29,46),(0x1bf099b4de9b41316252e0,29,56),(0xbdca56b4231e9626cef18,29,61),(0x40867c192f2fed15f0f6b4,29,62),(0x1203a6554e1d4ccc2ab08,30,43),(0x9c7b2e9a48c8c20cba188,31,33),(0x2dcd8d8c6643c33dbb3694,31,49),(0xbc945bc2f1f7f3b884d4,31,50),(0xa0bd95fa0007b2026a56,32,40),(0xd3b1a3490a425aef9a494,32,43),(0x1a4de1d94b27740a9f9df4,32,53),(0x85e84060777fdff40e44,33,43),(0xe1acd7842b855bba7abdc,33,49),(0xa2b70c26199dfd3e54810,33,52),(0x53b533bd581b96f1528730,33,62),(0x4b71c515f57d5f97d61f8,38,43),(0x494496dcc6876e2399dbe,38,49),(0x979ac766ec9ed3d87cfe0,38,53),(0x836d6a8a36dcbbb2c9c18,39,47),(0xd17e0ec129a8a09a051e0,39,56),(0x8e4ec9384d6eede6e7936,39,57),(0x616e6280f3cceb5afcbfc,39,61),(0x7bff5c2b1407b38124a6a,40,44),(0x4745273c09ebb2bfd6356,40,47),(0x26b85daf7c5cfd49cead9,40,49),(0x1b291cd0951d208e32b03,40,50),(0xb8e41f94745390b1f9f,40,56),(0x19490c89d204c8370803d,40,57),(0x3afd0abc0a242e40152a2,41,53),(0x6c88d9520a024dd68624e,41,56),(0x166bddff98dc75f97e22c,42,53),(0x2c83dc19d6966a8e61d8a,42,56),(0x3fd37372aacccc6bea10c,42,57),(0x44ff48476e8275d33e9dc,42,59),(0x79166adcd2bb6df1bbe486,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4698

namespace W113Vega13.C00.N4699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3b11c738aaa83cf32504,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131012b06012c02]⟩,⟨2,0x56f49a3dbac3c4bda7fe,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370131012c06]⟩,⟨2,0xb180e68899035b95cd82,0x110101000210,[.raw 2 0x35ddff7 6 0x13002013e02]⟩,⟨2,0x161b9089a71253b1bf82,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020304013202]⟩,⟨2,0x66c16ec0e0fb9038901e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x254cd7f56159e2450c2c,0x101101210001,[.raw 2 0x375ddfd 31 0x1e3a2339323528340f323c2c412b012a0128061d0c1c061969190136020304]⟩,⟨2,0xd19b405561ea3f46e02,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x139020132020304]⟩,⟨2,0x421fbc1887444dc05b0,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b024b3d01c83602933502933103db2e01c82c11290828501d01dc1601fa150adf17]⟩,⟨2,0xa950fb92e9e3fd0867e,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013c0137013106]⟩,⟨2,0x8c3c1c2dc99bfb340876,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x119d513bf7c5e2a3f498,0x110101211001,[.raw 2 0x35ddd7d 30 0x3236643532323231322b0129042864231e210a1d321c1410029319013702]⟩,⟨2,0x12341779411d2c0bb82a,0x101101211000,[.raw 2 0x375dd7f 30 0x7d3d01fa3c192e7d2c02932b042901280a1d32123211048d150136020004]⟩,⟨2,0x96dbfda5fbde7f04031a,0x1001010200110,[.raw 2 0x1f77fd7 30 0x137023236643532323231322b0129042864231e210a1d321c1410029319]⟩,⟨2,0x468a1f7d490e7b24992,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c0201370132013106]⟩,⟨2,0x222745b2caa67bba9ecc,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1370132013106013c02]⟩,⟨2,0x16ef34a7bb65ef342cb8,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13c02013701320131022208]⟩,⟨2,0x2a3cece64fed8c079072,0x10112101100,[.raw 2 0x3dd775f 10 0x13c0133013206013402]⟩,⟨2,0xc71318ca9ac18788cee,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13701320131022208013c02]⟩,⟨2,0x8c9d1fb0e27b08c7c7a,0x1011011200011,[.raw 2 0x1d75ff5 35 0x4b3d01c83602933502933103db2e01c82c11290828501d01dc1601fa150adf17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4699.length) := [(0xf0efe75fea97b47d1ae,13,49),(0x4eb08f9018bc266ec912,13,61),(0x27537539f119b18aa278,14,29),(0x15dbd4fd87db188c7229c,16,56),(0x1b4cd4fd77530d2de1372,16,59),(0x1c62e591e1ef3e52717c,16,61),(0xf78b50384ea22cba9b8,17,52),(0x6e24f07b120240d519ea,17,53),(0xec314df3153169bafbc6,18,43),(0x972be22462f3b69eeb9e,18,53),(0x16f43df9edc3a04365e46,18,56),(0x226ca3d2ff7794ec0f94,20,22),(0xa57c2f6125ed3a13e886,20,47),(0xc1199f2fdb2c62891c0,20,57),(0xc5b21bde6c8a358789a0,20,61),(0x1684060e4d483b15d17c,22,22),(0x2af7f18ccaa28ece54c0,22,24),(0x179e6683e7f7df480a54,22,29),(0xcfa7807c18492a773c4c,22,59),(0x123db3c9d8f234a218870,24,34),(0x461c11979807ada3d74,24,46),(0xf07db954e3eae9f809be,24,51),(0x35119e3df7b5bd766f64,24,54),(0xa7907585f107d511394a,25,61),(0x8c5a38db562bafd606f6,26,58),(0x66aac7cb69f76d637fc2,26,61),(0x3782aa8ab3517dfc0be0,27,53),(0xb90b6df515d114f9c338,29,35),(0x28ae76d8c3c96a99ec76,29,40),(0xb04fecf37a60bb194c6e,29,53),(0xa2e2ab01d97ea45d71e8,29,56),(0xb024847ef705a75fa3e4,29,58),(0x6422afa38e002b5e1ada,30,43),(0x7db7d278b28661dc7e16,31,56),(0x143c8e178585102f3a8,31,59),(0x100a65c3fefdd3ab4bce8,32,36),(0x4a2c3bb1c3136fd9fc7a,32,43),(0x744ce108026862aff29a,33,59),(0x8ad2a37b71c9643defcb4,34,62),(0x18be36dac5463d4282118,36,56),(0x8332fc82de9c7f70aefd8,36,62),(0xe893941bf8c631139ea,38,49),(0x7898e40a80bb601198a,39,52),(0x136c1c958963fa9e682,39,59),(0x16f7d44aa5cd91dab123,40,43),(0x12abac373b4321af852,40,47),(0x16d8ea96ab183178459a,40,49),(0x1e62a70f9fb5e9d6e3fc,40,53),(0xff2a958f5d0b10bcfe3,40,56),(0x151d1900f18780853924,40,62),(0x400c4e4d00265247967,42,53),(0x545ac2fdd70fe560622,42,56),(0xd040a88d25b5fb77b92,42,59),(0xc1fe76c44b59148d43d9,43,43),(0x2270a6ef20bcf973933,43,53),(0x2a01dc02c274b0dbc6e3,44,50),(0x3761a64366ac5d62ea862,44,56),(0x6e1e9ae096ef01f4af99,45,45),(0x18c7964b84beb981d96b7,45,52),(0x1873b0f727e5b9e528fc4,46,57),(0x33bf4c531a3f94ca,47,49),(0x6dd097f774b721c7f991,47,58),(0x35bc29dea9404f5e5f96f,48,48),(0x2fbacf251f4ee197995a0,48,53),(0x2b006e96393215283be29,49,62),(0x3f7808278d66d997af57c,52,52),(0x1640605e3c7e98e4cbf41,53,58),(0x122fe2503eeb45c46583a,54,61),(0x7ea9e6978c1aaae95a05,55,55),(0x103f7346b52b5c5ef4fe8,56,58),(0x3a87cdc12bfee92e70e2,57,58),(0x19be11ceef0b196936102,60,60),(0x175bec26fbe3bc925d2f,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4699

namespace W113Vega13.C00.N4701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7107b2febcaef5dc,0x110101011201,[.raw 2 0x35ddd7d 8 0x13c020004013702]⟩,⟨2,0x48b1804432657330,0x110101011200,[.raw 2 0x35ddd7f 8 0x13c020137020004]⟩,⟨2,0x83bda53cdc20f734,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xe4b8dc4ef4001f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x883375d1aa558cfc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x3b9835ccb1443674,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x139020132020304]⟩,⟨2,0x18c2d3b2d1d50ca4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3ebbd520faba3494,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13b01390135060132020c020306]⟩,⟨2,0x23069cb2f49ab378,0x110012001111,[.raw 2 0x35f7f55 17 0x132020304013b023901350131012e020b]⟩,⟨2,0x36f1c8bcb563c8f4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0xa5141feef4f1d1b4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x22442a53a09f8590,0x1001010100210,[.raw 2 0x1f777f7 8 0x13702013c020004]⟩,⟨2,0x902e5556938810e0,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1370264353232323101290428642364221e2114200a1d1e1c1410029319]⟩,⟨2,0x242d117c07fea90c,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x130f3e5568d60814,0x1110012001111,[.raw 2 0x15f7f55 14 0x132020c020306013b0139013506]⟩,⟨2,0x1572ae552e8e4b3c,0x10112101100,[.raw 2 0x3dd775f 27 0x53c0a3b053a05380f350a330220021f0218021602151417013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4701.length) := [(0x52629ec1947274d8,0,40),(0x12deb4429f8ca9768,0,50),(0x21af4963ff137ced0,3,24),(0x3a7efe0f5f6f11a68,3,26),(0x371ae2e21937fc064,3,47),(0x31d9cad7488244e94,3,54),(0xc913bf99312f930,13,40),(0x1191323588550be68,13,49),(0x19bacf83573b258dc,13,59),(0x83ee73601510d85c,15,43),(0x407bfac8fa9079a0,16,22),(0x15176d985fef4890,17,52),(0x2676f3afd396b36,18,43),(0x108375ef697d140e8,18,56),(0x15b210b9219299fe4,18,57),(0x14192a99647dce1bc,19,43),(0x3ac416709b3207d0,20,22),(0x725452cb1deaab58,20,24),(0x14da5d3786e509c,20,47),(0x1f59b041a22640fc,22,22),(0x41d8c7cc1806c040,22,29),(0x570aeee1c731e170,22,36),(0x3c171a25f24e0c70,22,48),(0x526e9c1b201fb2a4,22,49),(0x103c96a12ffc28c0c,23,43),(0x56b7467a68f8e634,23,53),(0x2ac1548c52e24b24,24,24),(0x272a8a7c39e1cb638,24,34),(0x2d975bac0bbb984c,24,53),(0x2a9c9ef1576953648,24,59),(0x1a005be14f09e38a,25,43),(0x24b646f80af5cc118,26,36),(0x4d21db9121c18e8a,26,43),(0x20984294fa056a4ac,26,49),(0x11c01858dc5374ff0,26,58),(0xf4ca2bdc970a0744,27,53),(0x269d0972f669c62c,29,29),(0xb25e2fb7437acef8,29,51),(0x23c7a22ec35c77818,29,53),(0x1d97ac8ce893098e8,29,58),(0x2c2e8ee45feea2884,29,59),(0x638471be4415eb2a,30,43),(0x98fe78e304a01444,31,43),(0x347dd39986d51484,31,50),(0x76b17390809bf3f0,31,56),(0xbbcd75de55494598,32,43),(0xeceb57d0716c18cc,32,49),(0x5739ca8ce0e14b8c,32,52),(0x29d1c9e44620dd3a0,33,36),(0x39b3879d4ecd7b88,33,58),(0x122e2a7cd7e519e98,35,52),(0x4c5c00d6cb288ac3c,36,60),(0x293e8f71001e5e9c,38,53),(0x4799f2b0a35645a,40,50),(0x2ca1c1f343bfac10,40,53),(0x1d20d57b8111087c,40,60),(0x186a983cc1b7f330,41,53),(0x6078853f2277d75,42,43),(0x20c2a6a79ccbd11c,43,43),(0xefd5d7b5ca68754a,44,50),(0x14570158785dbb806,45,45),(0x173cf0fc473404bfc,45,48),(0x5a0e4c4c61d71b32,45,54),(0x1a92d392d15440766,45,55),(0x112d60989d6128f24,45,57),(0x57cb5d7fb7f3705c,46,52),(0x1d21f499f1f1ef9ce,47,49),(0x2fd724ae9c2c3e2fe,47,58),(0x67273353fb166050,49,50),(0x35021509959ecc950,49,60),(0x1718a8ba7d52f3f8b,50,50),(0x5085f2d476b58b5d2,52,52),(0x87177798ed1ae973,53,53),(0x2bed8039fb8966398,53,57),(0x653cc6caac491c614,54,58),(0xa5b4d1cd252c24c7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t4701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4701

namespace W113Vega13.C00.N4702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x1f1f7288b9abdeb730a3e,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3c053b1e31192c01270c0e0a0d550f]⟩,⟨2,0x1c326bbe3fd8af27c9cb6,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53c0a38053605350a31052b0a24021a08181413012c02]⟩,⟨2,0x1d48c9654835030177836,0x110101011021,[.raw 2 0x35ddd7d 27 0xa3c0f3b05350a31052f052b0a240621021d021a0a031417013702]⟩,⟨2,0x4ac9defe20de9ad5ed98,0x1001010101120,[.raw 2 0x1f7775f 27 0x137020304053c0538053605350531052b0a240221061d020d1415]⟩,⟨2,0x13fdbbbcfc6e3b1c9ff56,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002233c14351e31192c0a2b021f061d021a16180416040f3217]⟩,⟨2,0x6260f8ece8c02cefd998,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1370264353232323101290428642364221e2114200a1d1e1c1410029319]⟩,⟨2,0xd1d32448ff348ceebf88,0x110101010021,[.raw 2 0x35dddfd 27 0x53c0538053605350531052b0a240221061d020d14150137020304]⟩,⟨2,0xb94439e24c9d906edc6a,0x1001010200111,[.raw 2 0x1f77fd5 50 0xf3c0a39053705350532052b021f021a0216040e1915413b37350f340a31282f192b012814230c20041d021c0c10020d5f1b]⟩,⟨2,0x112f598499dca25453bf4,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053c0a38053605350a31052b0a24021a08181413]⟩,⟨2,0x6b49604ff1b972abd57a,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02323c02933b323602933502933102932e12290228141d01c81601dc1508cc17]⟩,⟨2,0xd349037abd421f807668,0x1001210111000,[.raw 2 0x1f7757f 29 0x193c1e3b0a3514310a2f0a2b0a24021d021a10180a0323170130020004]⟩,⟨2,0x2fbb14c4d8f0f2aebf8,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13b023901350131012e0403020d013202]⟩,⟨2,0xfef97f767073ac7d30aa,0x1001010110021,[.raw 2 0x1f775fd 21 0xa3c05360535052b021d021a0218040d0f11012d02]⟩,⟨2,0x127dd8ee2b8fc861afcf6,0x1001210100100,[.raw 2 0x1f777df 27 0x13a020a3c0f3b05350a31052f052b0a240621021d021a0a031417]⟩,⟨2,0x16d1fc17d429101962b8,0x110011000211,[.raw 2 0x35f5ff5 8 0x132020139020304]⟩,⟨2,0x43f791b381917dd0b832,0x110012000111,[.raw 2 0x35f7fd5 17 0x13202013b023901350131012e0403020d]⟩,⟨2,0xc81bc7ce1bfba9f0cd8c,0x101201010011,[.raw 2 0x377ddf5 25 0xa3c053b0a35143405300a2b041f081d021b06181e15013302]⟩,⟨2,0x444de63b65ab3309906c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x6ceb1b8f551c4597f6,0x1011010200111,[.raw 2 0x1d77fd5 34 0x193c0293391936029332092901280a1d01d21604a611013b01350131012e022b020b]⟩,⟨2,0xb05d0aedbdbeeacea334,0x1101002010011,[.raw 2 0x177fdf5 25 0x134020f3b0a381e35143305300420021b06180416040e1e15]⟩,⟨2,0x9b1b1f57df4a50864150,0x1102111000,[.raw 2 0x3f5f57f 14 0x13b013901350203080132020c04]⟩,⟨2,0x1319e73c972dbe8aa040,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a3c05360535052b021d021a0218040d0f11]⟩,⟨2,0x2d707d59f258f13e5ef4,0x1110021000011,[.raw 2 0x15fdff5 23 0x13c0138013106053b05350532052b021d061802160a0f]⟩,⟨2,0x2334ad3c64e3f21d3bd4,0x110011001211,[.raw 2 0x35f5f75 8 0x132020304013902]⟩,⟨2,0x10e5a904c39a6c003c54c,0x100101210000,[.raw 2 0x37dddff 34 0x13c013b0139013801350131012b0e012a01290128012701261421141a461601af11]⟩,⟨2,0x1260d705f0ec6d73f53e,0x100101211000,[.raw 2 0x37ddd7f 34 0x13b01350131012e022b020b193c0293391936029332092901280a1d01d21604a611]⟩,⟨2,0x53493e8670a22544f874,0x1011011200011,[.raw 2 0x1d75ff5 34 0x323c02933b323602933502933102932e12290228141d01c81601dc1508cc17012b02]⟩,⟨2,0x3b42ac039fd1eccf337a,0x1010010201110,[.raw 2 0x1df7f57 29 0x136020304413932350a340f325a2c412b012a0128061d06190c126917]⟩,⟨2,0x1e2ea60dec67ffb880f4,0x1010010100120,[.raw 2 0x1df77df 27 0x136020a3c053b0a351434052d0a2b041f081d021b061832031e17]⟩,⟨2,0x39b9285a68bdb41a1058,0x1010010101120,[.raw 2 0x1df775f 27 0x1360203040a3c053b0a35143405300a2b041f081d021b06181e15]⟩,⟨2,0x18d60a8e308380b1709c,0x1110010200110,[.raw 2 0x15f7fd7 29 0x53c053b19383c3619340531232b012832220a100c0e55170135020904]⟩,⟨2,0x2b8480ee4d842647dffa,0x1110010201110,[.raw 2 0x15f7f57 35 0x53c053b0a380536053405310a2b0a2304160410020f0a0c1403191b01390135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4702.length) := [(0x436721eb119843943918,13,40),(0x15888b082e0751c338bd2,13,49),(0x233f5067117f95d283672,13,52),(0xc63014c88556c5ed65e4,14,14),(0x20cf664c81c4089d3a40,14,16),(0x3391ea2a75acbe4e46bc,14,22),(0x125100d6e824f737c05fa,14,59),(0x8a4be8555684175a333c8,14,60),(0x50ea1d39e61f03a929894,15,43),(0x2eab403d684933c24ccda,15,49),(0x390c436fd077ae6406c8,16,24),(0x694d6f14d78a68e7b728,16,33),(0x453947163c1457996b36,16,49),(0xedc5ebbd2cc29927a1ce,17,43),(0x17552750448e11badd0ea,19,43),(0x113d65f285a45224ff496,19,57),(0x3e9ea46384c4fb395fd8,22,22),(0x1d9c2abc3fd647f9c9c2,22,40),(0x1ac52589a7719ab807b16,22,51),(0x2b490c303e5957a0e67fe,22,54),(0x1c4197a4a2abe2f9fcf16,23,57),(0x52b65f3ff5ea480a7a90,24,24),(0x7e292824d6b794aaa0fc,24,40),(0x41fe54c1c984ba2380a02,24,47),(0x145d4d9aa9ae97079043e,24,51),(0x2c4e3c3b49af081d3e994,24,60),(0x21a55b455a1ada6d868c0,25,57),(0x92752e694c9e670a5a36,26,43),(0x7985dbc5b256be0fe7aa0,26,60),(0x48ebc60888fe698836cc8,28,53),(0x29861728215b5fee7cc0,29,29),(0x18c4ad0a7d643f59bfc5c,29,53),(0x50ce623577de4e2193cc,29,59),(0x92752e694c9e670a5a36,30,43),(0x117379227b53fce364e88,31,33),(0x9a4f2b6d57ea7aa49220,31,56),(0x26f99292ce669a02dc3ae,32,43),(0x548954817a4683797daf2,32,60),(0xb99d27bd23d68ad6e9c4,33,45),(0x1611c5dd5be8ca8c8523a,33,48),(0x5a1a94260aeff5b791b50,33,49),(0x4465129103c824261212,35,40),(0x263e05dedb42f2ea4571,38,43),(0x3d89cb4ebfeea39eb5b9,38,49),(0x7c61218fdd2dc572cf97,38,53),(0x4eacbb31301db872774b,39,47),(0x93cb0dd151dba41eb2e,39,56),(0x2e904da478c831aab31b,39,57),(0xbb4b3a15cc7c6300595c,39,59),(0x62dfd321071f5a7609a6,40,44),(0x32a8aa756aea82b3979,40,50),(0x12a084af2e718297c24b,40,53),(0x33fbc8dbe4e1ed16a54b,40,56),(0x2d18169231c3d8318790,41,49),(0x9ec971e49bd2bed6e3e4,41,53),(0x43725cf6482749f26b73,41,57),(0xd4b67b4b0a70ba2017ff,42,56),(0x321a1a0d234bbcf7ca14,42,57),(0x7e00df3a3237250fd2b50,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4702

namespace W113Vega13.C00.N4703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x10a27cd4e74daba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3e1536fc6a1146e,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0139012c06013302]⟩,⟨2,0x2ca50f87b49c228,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x61e928da6841666,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020304013202]⟩,⟨2,0x22284f5b41d20b8,0x110101011021,[.raw 2 0x35ddd7d 29 0x1e3a0a35053405310a240221041f0a1d04180217021406103219013702]⟩,⟨2,0x1d40784a11cb9a8,0x110101211001,[.raw 2 0x35ddd7d 24 0x4b3a19364b35192b032a02280a211e1c140f01af13013702]⟩,⟨2,0x3a48836e22b88c6,0x1020110101100,[.raw 2 0x1fd775f 10 0x13302013a0139012c06]⟩,⟨2,0x33bbd9d2c387446,0x110101010021,[.raw 2 0x35dddfd 33 0x3c3a5a363c351e343c321e313c2b012902ac240a216c1d180d0381190137020304]⟩,⟨2,0x6d72e3a959e26ba,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020139020304]⟩,⟨2,0xb372dff9e8e8b0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4ad56eee9aa4d78,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x870b6312ab70292,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x141f0633cb74572,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x21a0eefa7a3486e,0x101101210001,[.raw 2 0x375ddfd 31 0x413932350a340f325a2c412b012a0128061d06190c126917013a0137013306]⟩,⟨2,0x33893fd3ccfe3ca,0x1001010100120,[.raw 2 0x1f777df 29 0x137021e3a0a35053405310a240221041f0a1d04180217021406103219]⟩,⟨2,0x417109f0060b6ac,0x1001010200110,[.raw 2 0x1f77fd7 24 0x137024b3a19364b35192b032a02280a211e1c140f01af13]⟩,⟨2,0x65e2379e161286,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1390135012c060136020b020306]⟩,⟨2,0x25f3d44d722a4b4,0x1001102110001,[.raw 2 0x1f5f5fd 19 0x23901350131012e012c0200020d0138020304]⟩,⟨2,0xdcf4ce1a2763a4,0x1001102111001,[.raw 2 0x1f5f57d 25 0xa390f3505340a31052e052d04170416021214091e15013802]⟩,⟨2,0x44f793a5343058,0x1102110001,[.raw 2 0x3f5f5fd 14 0x1390135012c060138020c020306]⟩,⟨2,0x3c6d9dcd3b59c0,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1390203020006013802]⟩,⟨2,0x4a9a2e7882acbe,0x1102111001,[.raw 2 0x3f5f57d 10 0x1350209040138020c04]⟩,⟨2,0x234d931d435deb0,0x1110010201110,[.raw 2 0x15f7f57 14 0x136020b02030601390135012c06]⟩,⟨2,0x212d02acadcded2,0x110012000110,[.raw 2 0x35f7fd7 25 0x138020a390f3505340a31052e052d04170416021214091e15]⟩,⟨2,0x398282705e13422,0x110012001110,[.raw 2 0x35f7f57 19 0x138020304023901350131012e012c0200020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4703.length) := [(0x39672e8cfff17fc4,0,14),(0x176859908fb2464,0,40),(0xbb7cc221940b0b2,0,50),(0x46a37374a9bd74ac,0,54),(0x56d4d5f0beb185f4,0,56),(0xf12909d2d7cc28,14,14),(0xe7c3468ad83b808,14,43),(0x7734c000f90ee,14,49),(0x1faa6ac72524c518,14,52),(0x29af65d14969de4,15,49),(0x10c16e457cbca0dc,18,35),(0x11844d071e9c862a,18,52),(0x24b111913e4177f4,18,53),(0x9c2beacbca8923a,18,54),(0x6b620a2158ee074,18,56),(0x1b727f5ac22f1618,18,57),(0x281a319ec0148d2c,18,58),(0x13a11220ef5df44,22,43),(0xe7bd0f35ab712b0,22,51),(0xa087cc8d6c57ca8,22,55),(0x7b4c50370ece3ac,24,24),(0xbee60f57cfdfe14,24,29),(0x983b2dc684cd68,24,45),(0x120ded7012fb3da,24,46),(0x2872e3736fa71f0,24,51),(0xf1c84924961499c,24,53),(0x1be71f21291c07fc,24,58),(0x16a7cf5ee95c0c94,27,53),(0x3747ca986a42958,29,29),(0xbd48f6c1341bf0,29,40),(0xeed88a865d14808,29,44),(0x80e8bd88a661a98,29,48),(0x8a9627096917b46,29,53),(0x75d5fb140522e10,29,56),(0x131dd4b0fcb4a7d2,31,43),(0xa464c998b63c768,31,48),(0x176be596770c2cc4,31,51),(0x2072c837ca7e043e,31,58),(0xa11115bfe766688,34,53),(0x313710e919bb1b80,36,43),(0x260178075185d098,36,54),(0x1223b8cb9cf29670,36,56),(0x1943000f855571c,36,58),(0x43b7a9e9cc0c57,39,52),(0x1714399fe1fdd,40,49),(0xea032f807b259e,40,57),(0xf9bbe51dfce0b9,42,43),(0x3849d2cba9fd24dc,43,43),(0x1fab29601d9ff418,43,49),(0x262e9148d1187ed2,43,52),(0x12b32377960caa75,43,53),(0x25433ca84dfbc409,43,54),(0xfab87c9f875c8c6,44,53),(0x29fac89174ab5313,44,56),(0x2cfef25a08f42c3b,44,58),(0x1f75dd8d9d4851a,45,46),(0xda68af3f8db7f9c,45,52),(0x35dc349eb43328f6,45,55),(0x203a7c919612bb88,46,57),(0x2c6667540aea1fc0,48,48),(0xaf50644697d8602,49,50),(0x2a1562b75dbca5af,49,58),(0x1f5d426462490e37,51,51),(0x6642fb4fab3bd4f,52,52),(0x3e6e366e06cbbefa,53,57),(0x2d4a00f9bf4c6d56,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4703

namespace W113Vega13.C00.N4704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x17674ce85afe37e6a8,0x1000120111100,[.raw 2 0x1fdf55f 23 0x13902360135013401320131012b022402180413012c02]⟩,⟨2,0x9818c18ecee359f4a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x1a13591b4c15e9a8b8,0x111021000011,[.raw 2 0x357dff5 23 0x12c02013902360135013401320131012b022402180413]⟩,⟨2,0xedb0e41ca6afe7734,0x110101010021,[.raw 2 0x35dddfd 29 0x5390f360a350534053205310a2b1e2402210e1d040d2d170137020304]⟩,⟨2,0x1d00fffae2e72c5952,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3905350534052f0221041d021802100f11013702]⟩,⟨2,0x122cfbe0c02d75416c,0x1001010101120,[.raw 2 0x1f7775f 29 0x13702030405390f360a350534053205310a2b1e2402210e1d040d2d17]⟩,⟨2,0x14599c4037b58ce42c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x7ceb6fb20003f059c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,0x3e3e6f8e6db277db0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x2cf25a3e01112dfaa,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x155c1952aaffcce770,0x110101000120,[.raw 2 0x35ddfdf 21 0x130020a39053605350a340a22021d061802160a11]⟩,⟨2,0x652389e81fd3311e6,0x1110012000110,[.raw 2 0x15f7fd7 12 0x13801340133060135020904]⟩,⟨2,0x14f601c712fec9d8b8,0x1010010200110,[.raw 2 0x1df7fd7 33 0x1360205375f35052d01822c5f2b01270c1d1a1c0c1b181a0e1834120c1101ff1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4704.length) := [(0xabcb9d827a910a8e0,0,14),(0x1d43379c754e8382c,0,40),(0x76ce82f03921025270,0,49),(0x63913ec9e0ff90a1a4,0,56),(0xfa378acec7a81fa684,3,34),(0x2b6fc0300e519e1d4,3,40),(0x1721190cf086d310be6,3,51),(0xb409a79d11e0561a2c,9,36),(0x83ed38b64fe2d175b2,9,48),(0x8147b1aa2cf7e100de,9,51),(0x591f209e475987e2cc,9,55),(0x11376ed09bbc6d17a,13,49),(0xad3d7a80cf6536e00,13,52),(0x250560ae924fdc4504,13,57),(0x2cb416e5d7b39c8390,14,18),(0x132271181b4d35f3f0,14,22),(0xa351e6a1feac3f365c,14,34),(0x1e928e14cb70903be,14,42),(0x67e457b4b028fd92ac,14,48),(0x36d71fbb84c56c3da,14,52),(0x21721cbc1039842370,14,57),(0x171af3d66f3e221a4,18,32),(0x5f016ee080a73509b2,18,43),(0x18b10e20817974a200,18,47),(0x8df47a375f345af114,18,53),(0x5bee34cfda71ca9c12,18,56),(0x4016bf185666230f10,22,35),(0x10287b09559b953b0,22,40),(0x681c5d5a00df90436,22,48),(0x17f3619b0fb7dfc932,22,51),(0xab0297fed59cbf7fa,22,55),(0x2eedc2f6f69ad20426,22,56),(0x18ff45068db85b4ca0,24,24),(0x1f909aead472743388,24,29),(0xb75e517e245e69c180,24,34),(0x4868749d72e089d454,24,36),(0x1698b5f0c2573556,24,40),(0xb1007c377afc1fca8e,24,49),(0x37ca072b28155b6dc0,24,52),(0x36a4a96f8e9e5ef2ec,24,53),(0x5e31652bcc375e4a7e,24,57),(0x35592e1850a9827e8,25,52),(0x8622bdb04fcf6fdd4,29,29),(0xb07ff4c36a37252a58,29,36),(0x4bfc9e3ff99a5b0198,29,43),(0x16aa2a67430581f0de,29,48),(0x829e7e087548a21b50,29,49),(0x38d699ac9528aa8fee,29,53),(0x20165064905cb22050,29,56),(0x3c68ff84ea2f9244ae,29,57),(0x19d491706b98ccc63c,32,34),(0x3be75fd489bb7e8870,32,36),(0x2664b209356a744c90,33,57),(0xcf16b22d9e9eb43f04,34,43),(0x1bf72797ef89d40ee8c,34,53),(0x736cafdc521bbe8bae,34,56),(0x3323df41abf7309d3a,36,43),(0x3c1768733dd3e0f4ee0,36,47),(0x36b16c4d992eb40550,36,52),(0x2cbafb0b7b0a64666d4,36,56),(0x68b0b7932d03ebd09,40,52),(0x1e9b9ca005d2293442,43,43),(0x56104a2ea1ec38290e,43,45),(0x645956918b7cbc53f1,43,51),(0x41159f4100162f795a,43,57),(0x4c60242b9f2157a136,44,53),(0x31d248088aa217bd4,47,55),(0x1c9c1142d29a357810,47,57),(0x9ad1651c22c45fa99,49,49),(0x768771cc7e18fffdc,49,52),(0x1c4066f2624f45d8c0,49,53),(0xe12273be7c8bc0c081,49,57),(0xa83f883bbf02d44b2c,52,52),(0x8ee12595bdea984e9a,56,57),(0x395255e487f455eb0e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9e00aefd6c1e30d88,![4,-1,1,-4,1,-1,-1,3,1,-3,-1,0,0]),(0x4d28191171d0bc20,![23,15,10,29,7,15,-30,-2,-36,-22,-7,4,40])]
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
theorem conclusion : AffineWireTree.Solves t4704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4704

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4704 : AffineWireTree.Solves t4704 goal := N4704.conclusion
theorem solve4703 : AffineWireTree.Solves t4703 goal := N4703.conclusion
theorem solve4702 : AffineWireTree.Solves t4702 goal := N4702.conclusion
theorem solve4701 : AffineWireTree.Solves t4701 goal := N4701.conclusion
theorem solve4700 : AffineWireTree.Solves t4700 goal := AffineWireTree.combine t4700 l4700 goal solve4701 solve4702
theorem solve4699 : AffineWireTree.Solves t4699 goal := N4699.conclusion
theorem solve4698 : AffineWireTree.Solves t4698 goal := N4698.conclusion
theorem solve4697 : AffineWireTree.Solves t4697 goal := AffineWireTree.combine t4697 l4697 goal solve4698 solve4699
theorem solve4696 : AffineWireTree.Solves t4696 goal := N4696.conclusion
theorem solve4695 : AffineWireTree.Solves t4695 goal := N4695.conclusion
theorem solve4694 : AffineWireTree.Solves t4694 goal := N4694.conclusion
theorem solve4693 : AffineWireTree.Solves t4693 goal := AffineWireTree.combine t4693 l4693 goal solve4694 solve4695
theorem solve4692 : AffineWireTree.Solves t4692 goal := AffineWireTree.combine t4692 l4692 goal solve4693 solve4696
theorem solve4691 : AffineWireTree.Solves t4691 goal := AffineWireTree.combine t4691 l4691 goal solve4692 solve4697
theorem solve4690 : AffineWireTree.Solves t4690 goal := N4690.conclusion
theorem solve4689 : AffineWireTree.Solves t4689 goal := AffineWireTree.combine t4689 l4689 goal solve4690 solve4691
theorem solve4688 : AffineWireTree.Solves t4688 goal := AffineWireTree.combine t4688 l4688 goal solve4689 solve4700
theorem solve4687 : AffineWireTree.Solves t4687 goal := AffineWireTree.combine t4687 l4687 goal solve4688 solve4703
theorem solve4686 : AffineWireTree.Solves t4686 goal := AffineWireTree.combine t4686 l4686 goal solve4687 solve4704
theorem solve4685 : AffineWireTree.Solves t4685 goal := N4685.conclusion
theorem solve4684 : AffineWireTree.Solves t4684 goal := N4684.conclusion
theorem solve4683 : AffineWireTree.Solves t4683 goal := N4683.conclusion
theorem solve4682 : AffineWireTree.Solves t4682 goal := AffineWireTree.combine t4682 l4682 goal solve4683 solve4684
theorem solve4681 : AffineWireTree.Solves t4681 goal := N4681.conclusion
theorem solve4680 : AffineWireTree.Solves t4680 goal := AffineWireTree.combine t4680 l4680 goal solve4681 solve4682
theorem solve4679 : AffineWireTree.Solves t4679 goal := AffineWireTree.combine t4679 l4679 goal solve4680 solve4685
theorem solve4678 : AffineWireTree.Solves t4678 goal := AffineWireTree.combine t4678 l4678 goal solve4679 solve4686
theorem solve4677 : AffineWireTree.Solves t4677 goal := N4677.conclusion
theorem solve4676 : AffineWireTree.Solves t4676 goal := N4676.conclusion
theorem solve4675 : AffineWireTree.Solves t4675 goal := AffineWireTree.combine t4675 l4675 goal solve4676 solve4677
theorem solve4674 : AffineWireTree.Solves t4674 goal := N4674.conclusion
theorem solve4673 : AffineWireTree.Solves t4673 goal := AffineWireTree.combine t4673 l4673 goal solve4674 solve4675
theorem solve4672 : AffineWireTree.Solves t4672 goal := AffineWireTree.combine t4672 l4672 goal solve4673 solve4678
theorem solve4671 : AffineWireTree.Solves t4671 goal := N4671.conclusion
theorem solve4670 : AffineWireTree.Solves t4670 goal := N4670.conclusion
theorem solve4669 : AffineWireTree.Solves t4669 goal := N4669.conclusion
theorem solve4668 : AffineWireTree.Solves t4668 goal := AffineWireTree.combine t4668 l4668 goal solve4669 solve4670
theorem solve4667 : AffineWireTree.Solves t4667 goal := AffineWireTree.combine t4667 l4667 goal solve4668 solve4671
theorem solve4666 : AffineWireTree.Solves t4666 goal := N4666.conclusion
theorem solve4665 : AffineWireTree.Solves t4665 goal := N4665.conclusion
theorem solve4664 : AffineWireTree.Solves t4664 goal := N4664.conclusion
theorem solve4663 : AffineWireTree.Solves t4663 goal := AffineWireTree.combine t4663 l4663 goal solve4664 solve4665
theorem solve4662 : AffineWireTree.Solves t4662 goal := AffineWireTree.combine t4662 l4662 goal solve4663 solve4666
theorem solve4661 : AffineWireTree.Solves t4661 goal := N4661.conclusion
theorem solve4660 : AffineWireTree.Solves t4660 goal := N4660.conclusion
theorem solve4659 : AffineWireTree.Solves t4659 goal := AffineWireTree.combine t4659 l4659 goal solve4660 solve4661
theorem solve4658 : AffineWireTree.Solves t4658 goal := AffineWireTree.combine t4658 l4658 goal solve4659 solve4662
theorem solve4657 : AffineWireTree.Solves t4657 goal := AffineWireTree.combine t4657 l4657 goal solve4658 solve4667
theorem solve4656 : AffineWireTree.Solves t4656 goal := AffineWireTree.combine t4656 l4656 goal solve4657 solve4672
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
    have v4452 : Valid t4452 x := by
      refine push_valid 38 t4451 ⟨l4451, false⟩ x v4451 ?_
      change 0 ≤ evalLinear l4451 x
      rw [e4451]
      exact hpos 3398 (by decide)
    have e4452 : evalLinear l4452 x = signedMass w 7513 := eval_mask w 7513 l4452 (by decide +kernel)
    have v4453 : Valid t4453 x := by
      refine push_valid 38 t4452 ⟨l4452, false⟩ x v4452 ?_
      change 0 ≤ evalLinear l4452 x
      rw [e4452]
      exact hpos 7513 (by decide)
    have e4453 : evalLinear l4453 x = signedMass w 4920 := eval_mask w 4920 l4453 (by decide +kernel)
    have v4467 : Valid t4467 x := by
      refine push_valid 38 t4453 ⟨negLinear l4453, true⟩ x v4453 ?_
      change 0 < evalLinear (negLinear l4453) x
      rw [evalLinear_neg, e4453]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e4467 : evalLinear l4467 x = signedMass w 2643 := eval_mask w 2643 l4467 (by decide +kernel)
    have v4513 : Valid t4513 x := by
      refine push_valid 38 t4467 ⟨negLinear l4467, true⟩ x v4467 ?_
      change 0 < evalLinear (negLinear l4467) x
      rw [evalLinear_neg, e4467]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e4513 : evalLinear l4513 x = signedMass w 1452 := eval_mask w 1452 l4513 (by decide +kernel)
    have v4655 : Valid t4655 x := by
      refine push_valid 38 t4513 ⟨negLinear l4513, true⟩ x v4513 ?_
      change 0 < evalLinear (negLinear l4513) x
      rw [evalLinear_neg, e4513]
      exact neg_pos.mpr (hneg 1452 (by decide))
    have e4655 : evalLinear l4655 x = signedMass w 377 := eval_mask w 377 l4655 (by decide +kernel)
    have v4656 : Valid t4656 x := by
      refine push_valid 38 t4655 ⟨l4655, false⟩ x v4655 ?_
      change 0 ≤ evalLinear l4655 x
      rw [e4655]
      exact hpos 377 (by decide)
    exact solve4656 x (fun j => hw.nonneg _) (weights_mass w hw) v4656
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
