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
def t4705 := AffineClosure.negative t4655 l4655
def l4705 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t4706 := AffineClosure.positive t4705 l4705
def l4706 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t4707 := AffineClosure.positive t4706 l4706
def l4707 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4708 := AffineClosure.positive t4707 l4707
def l4708 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t4709 := AffineClosure.positive t4708 l4708
def t4710 := AffineClosure.negative t4708 l4708
def l4710 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4711 := AffineClosure.positive t4710 l4710
def l4711 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4712 := AffineClosure.positive t4711 l4711
def t4713 := AffineClosure.negative t4711 l4711
def t4714 := AffineClosure.negative t4710 l4710
def l4714 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4715 := AffineClosure.positive t4714 l4714
def l4715 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4716 := AffineClosure.positive t4715 l4715
def t4717 := AffineClosure.negative t4715 l4715
def t4718 := AffineClosure.negative t4714 l4714
def t4719 := AffineClosure.negative t4707 l4707
def l4719 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4720 := AffineClosure.positive t4719 l4719
def l4720 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t4721 := AffineClosure.positive t4720 l4720
def t4722 := AffineClosure.negative t4720 l4720
def t4723 := AffineClosure.negative t4719 l4719
def l4723 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,-1,1,1]
def t4724 := AffineClosure.positive t4723 l4723
def t4725 := AffineClosure.negative t4723 l4723
def l4725 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1]
def t4726 := AffineClosure.positive t4725 l4725
def t4727 := AffineClosure.negative t4725 l4725
def l4727 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4728 := AffineClosure.positive t4727 l4727
def t4729 := AffineClosure.negative t4727 l4727
def t4730 := AffineClosure.negative t4706 l4706
def l4730 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4731 := AffineClosure.positive t4730 l4730
def l4731 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1]
def t4732 := AffineClosure.positive t4731 l4731
def l4732 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4733 := AffineClosure.positive t4732 l4732
def t4734 := AffineClosure.negative t4732 l4732
def t4735 := AffineClosure.negative t4731 l4731
def l4735 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4736 := AffineClosure.positive t4735 l4735
def l4736 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t4737 := AffineClosure.positive t4736 l4736
def t4738 := AffineClosure.negative t4736 l4736
def t4739 := AffineClosure.negative t4735 l4735
def t4740 := AffineClosure.negative t4730 l4730
def l4740 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t4741 := AffineClosure.positive t4740 l4740
def l4741 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4742 := AffineClosure.positive t4741 l4741
def t4743 := AffineClosure.negative t4741 l4741
def t4744 := AffineClosure.negative t4740 l4740
def l4744 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4745 := AffineClosure.positive t4744 l4744
def l4745 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4746 := AffineClosure.positive t4745 l4745
def l4746 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4747 := AffineClosure.positive t4746 l4746
def l4747 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4748 := AffineClosure.positive t4747 l4747
def t4749 := AffineClosure.negative t4747 l4747
def t4750 := AffineClosure.negative t4746 l4746
def t4751 := AffineClosure.negative t4745 l4745
def l4751 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4752 := AffineClosure.positive t4751 l4751
def t4753 := AffineClosure.negative t4751 l4751
def t4754 := AffineClosure.negative t4744 l4744
def l4754 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4755 := AffineClosure.positive t4754 l4754
def l4755 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4756 := AffineClosure.positive t4755 l4755
def t4757 := AffineClosure.negative t4755 l4755
def t4758 := AffineClosure.negative t4754 l4754
def t4759 := AffineClosure.negative t4705 l4705
def l4759 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4760 := AffineClosure.positive t4759 l4759
def l4760 : Linear 13 := ![-1,1,-1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t4761 := AffineClosure.positive t4760 l4760
def l4761 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1]
def t4762 := AffineClosure.positive t4761 l4761
def l4762 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4763 := AffineClosure.positive t4762 l4762
def l4763 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4764 := AffineClosure.positive t4763 l4763
def t4765 := AffineClosure.negative t4763 l4763
def t4766 := AffineClosure.negative t4762 l4762
def t4767 := AffineClosure.negative t4761 l4761
def l4767 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4768 := AffineClosure.positive t4767 l4767
def l4768 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,-1,-1,1,1,1]
def t4769 := AffineClosure.positive t4768 l4768
def l4769 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4770 := AffineClosure.positive t4769 l4769
def t4771 := AffineClosure.negative t4769 l4769
def t4772 := AffineClosure.negative t4768 l4768
def l4772 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t4773 := AffineClosure.positive t4772 l4772
def l4773 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4774 := AffineClosure.positive t4773 l4773
def t4775 := AffineClosure.negative t4773 l4773
def t4776 := AffineClosure.negative t4772 l4772
def t4777 := AffineClosure.negative t4767 l4767
def t4778 := AffineClosure.negative t4760 l4760
def l4778 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t4779 := AffineClosure.positive t4778 l4778
def l4779 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4780 := AffineClosure.positive t4779 l4779
def l4780 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4781 := AffineClosure.positive t4780 l4780
def l4781 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4782 := AffineClosure.positive t4781 l4781
def l4782 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4783 := AffineClosure.positive t4782 l4782
def t4784 := AffineClosure.negative t4782 l4782
def t4785 := AffineClosure.negative t4781 l4781
def t4786 := AffineClosure.negative t4780 l4780
def t4787 := AffineClosure.negative t4779 l4779
def l4787 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4788 := AffineClosure.positive t4787 l4787
def t4789 := AffineClosure.negative t4787 l4787
def l4789 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4790 := AffineClosure.positive t4789 l4789
def t4791 := AffineClosure.negative t4789 l4789
def t4792 := AffineClosure.negative t4778 l4778
def l4792 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t4793 := AffineClosure.positive t4792 l4792
def t4794 := AffineClosure.negative t4792 l4792
def l4794 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4795 := AffineClosure.positive t4794 l4794
def t4796 := AffineClosure.negative t4794 l4794
def t4797 := AffineClosure.negative t4759 l4759
def l4797 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4798 := AffineClosure.positive t4797 l4797
def t4799 := AffineClosure.negative t4797 l4797
end W113Vega13.C00

namespace W113Vega13.C00.N4709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3c906,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x1895d,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x1e571,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0219380536052f1e2e0a2c01290c160a153c11]⟩,⟨2,81838,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x6166a,0x110102011001,[.raw 2 0x35dfd7d 8 0x13802012e020204]⟩,⟨2,20925,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020139012f012e06]⟩,⟨2,25238,0x1001102111000,[.raw 2 0x1f5f57f 10 0x139012f012e06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4709.length) := [(4307,0,0),(7549,0,1),(8947,0,2),(7504,0,3),(7662,0,4),(8346,0,5),(8321,0,6),(8047,0,7),(8236,0,8),(8440,0,9),(8061,0,10),(7756,0,11),(7501,0,12),(0x9b5ee,0,24),(4223,1,1),(7325,1,2),(9162,1,3),(8032,1,4),(8014,1,5),(7954,1,6),(8035,1,7),(8568,1,8),(8068,1,9),(8862,1,10),(7963,1,11),(8231,1,12),(4883,2,2),(6643,2,3),(7342,2,4),(8474,2,5),(8564,2,6),(8054,2,7),(8164,2,8),(8544,2,9),(7781,2,10),(7719,2,11),(7107,2,12),(4504,3,3),(9378,3,4),(7663,3,5),(7747,3,6),(8439,3,7),(7558,3,8),(7512,3,9),(7684,3,10),(9064,3,11),(9454,3,12),(0xb167b,3,29),(0x2ee8be,3,43),(0x83079,3,53),(3972,4,4),(8069,4,5),(7988,4,6),(7760,4,7),(8604,4,8),(8264,4,9),(9134,4,10),(7649,4,11),(8307,4,12),(0xd52a5,4,22),(0x5af17a,4,36),(0x83a2e,4,43),(0x6a6b98,4,57),(4129,5,5),(8172,5,6),(8186,5,7),(8077,5,8),(8112,5,9),(7952,5,10),(8097,5,11),(7885,5,12),(4112,6,6),(8132,6,7),(8065,6,8),(8196,6,9),(7927,6,10),(8130,6,11),(7964,6,12),(4088,7,7),(8553,7,8),(8273,7,9),(8549,7,10),(7815,7,11),(7619,7,12),(3827,8,8),(7833,8,9),(7342,8,10),(8685,8,11),(8354,8,12),(4043,9,9),(7597,9,10),(8367,9,11),(8054,9,12),(3521,10,10),(9071,10,11),(8981,10,12),(3805,11,11),(8009,11,12),(4431,12,12),(74018,15,43),(78007,16,48),(56147,18,24),(0x4d890,18,43),(23404,22,29),(94264,22,32),(0x4c3f5,22,35),(0x7a82b,22,47),(0x287a0,22,48),(328,22,50),(0x17135e,24,34),(0x13bfb3,24,36),(0x1d9bd,24,43),(0x468f8,24,44),(0x1b6c39,24,46),(0x205e0,24,48),(0x6b3cc,24,51),(0xc8985,24,53),(14740,24,54),(0x3599d,24,57),(0x55834,25,46),(0x37a4a,25,48),(0x4dfcf,25,54),(0x92111,26,34),(0x69145,26,35),(0x6864d,26,44),(51388,26,51),(0x3830e,26,53),(0x58839,26,54),(0x81b87,29,43),(0x1203d0,29,46),(61241,30,48),(0x1438fd,32,36),(0x1ee0d,32,43),(0x65c78,32,57),(0xb8182,34,48),(0x1afe77,34,50),(0x561a3,34,55),(0xd103c,35,46),(0x820e0,35,54),(0x33f35,35,57),(0x15d56c,36,43),(0x10e856,36,50),(0x623ef,36,53),(0x196ae4,36,55),(0x4136b,36,56),(1752,39,48),(7845,40,43),(5715,40,48),(79917,42,48),(0x1047e6,43,43),(0x1fb8cd,43,46),(0x18442b,43,47),(0x4564c,44,48),(0xa2dcd,45,53),(0x1a456a,46,47),(0x4d343,46,48),(0x22c4a6,46,50),(0xb3e38,46,54),(0xed69b,46,55),(86063,50,52),(0x132f0c,50,53),(0x62838,50,57),(0xeaa37,51,55),(0x49e2b,52,53),(0x7d413,53,54),(0xc14f7,53,55),(0xdfb5c,53,57),(96633,54,55),(0x166e27,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59933,![2,-3,4,-3,0,0,1,-2,-2,1,-2,0,1]),(130,![22,-32,40,-30,-3,-4,15,-22,-18,12,-17,2,10]),(1200,![22,-16,40,-40,-20,12,8,7,3,9,-11,-11,-34]),(65633,![0,1,-1,3,-1,-3,1,4,1,1,-2,2,-4]),(63,![0,11,-7,28,-9,-31,11,39,11,13,-17,24,-40]),(1038,![8,15,4,-28,27,-4,-2,14,-27,-13,-40,28,18])]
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
theorem conclusion : AffineWireTree.Solves t4709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4709

namespace W113Vega13.C00.N4712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4f4e385bfe88514,0x120101010001,[.raw 2 0x37dddfd 21 0x13a02053b0537053514230218021606140a031911]⟩,⟨2,0x5ffc9357eada2ac,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020139020904]⟩,⟨2,0x1d3a50301a75074,0x101101211001,[.raw 2 0x375dd7d 14 0x136012c012b020902030a013902]⟩,⟨2,0x80fb991f4a3473c,0x101101210001,[.raw 2 0x375ddfd 14 0x136012c012b0209080139020304]⟩,⟨2,0xad3fcb308c7c91e,0x110101020001,[.raw 2 0x35ddffd 21 0x13a02053b0537052e0a2b041a02180214020d0f11]⟩,⟨2,0x630d6b126d154fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x41d01505beac866,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19b18d9756a200c,0x101101211000,[.raw 2 0x375dd7f 14 0x138012e012b0209080139020004]⟩,⟨2,0x5315b2ed79e3f02,0x110012000110,[.raw 2 0x35f7fd7 10 0x13b0201360209020306]⟩,⟨2,0x777495dd888b210,0x110012001110,[.raw 2 0x35f7f57 10 0x13b0203040136020904]⟩,⟨2,0x249cbbac6b3dcae,0x1001010121110,[.raw 2 0x1f77757 21 0x53b0537052e0a2b041a02180214020d0f11013a02]⟩,⟨2,0x5ca6e02aebd3188,0x1021010101110,[.raw 2 0x1f77757 21 0x53b0537053514230218021606140a031911013a02]⟩,⟨2,0x186fbc28a88d7ea,0x1001102111001,[.raw 2 0x1f5f57d 10 0x1360209020306013b02]⟩,⟨2,0x4f83172e335ed9a,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1350200040138012e012b06]⟩,⟨2,0x2dbba5fb9f2e56f,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x115e5b7e6eee8a,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af11013a012e012b06]⟩,⟨2,0x38ce0551365fc1,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4712.length) := [(0xa53c9bbe227e5014,0,59),(0x417bd069a1475e30,1,24),(0x388053a3f9590642,3,24),(0x163cc66ec5db9c8,3,40),(0x9a86a13f6f4b78a,13,24),(0xdfea5d4edf11fa0,13,31),(0x6979a2222fb29c7,13,52),(0x25291ad4d523398,14,22),(0x12d1bdbfdf5a747c,14,52),(0x17ec1d64b4a598a,14,53),(0xcd5d4fbb09bf3e4,15,43),(0x260c0cf2bfd51ba,15,52),(0x4344ecef0472778,16,24),(0x139a4e912736d2b0,16,36),(0x100da3a2a5470f0a,16,48),(0x1a49ecf2305341c,16,52),(0xaad957d12bc7190,17,43),(0x1884ea368a151d94,18,35),(0xef21393f24fa7e6,18,54),(0x1390efbbe0b58bf2,18,55),(0x172386c1b45fdee4,19,43),(0xa7c2feddde349fb,19,52),(0x81b6887b14d6236,20,46),(0x6224436a3e231c8,22,22),(0x86a9c7a9655aa76,22,46),(0xd400bc3c1e38446,22,53),(0x8376eb8aa1cd7be,23,43),(0x349b905a211bb52,24,26),(0x5f47dd148ec28c34,24,36),(0x9fdd5d9a67c46bc,24,44),(0x25c10b47b447a25f,24,46),(0x948300c91e19857,24,53),(0x1ae6805b203050dc,24,59),(0x5e6d28cd8579ea4,26,36),(0x1ccfba8d761ee498,26,44),(0xc3806e32195a15b,26,52),(0x40599ac54cdb77c,26,53),(0x112db714400853a0,27,46),(0x56fd9dd2473a0b4,27,58),(0x876548f49c3b2a6,27,59),(0x7297ba2950e7674,28,58),(0x6d0a3d037854138,29,31),(0x35d2d634fae95a94,29,46),(0x23db4f83c44d724,29,48),(0x3de57e6194cbfe2a,29,58),(0x53dcf833f9bb430,30,43),(0x25d7ae2f203b8170,31,43),(0x11ba422bf66ef14c,31,56),(0x4bd6caef8e03b4a,31,57),(0x2cd9bf716ea57850,31,59),(0x298bf46c4cb89ae,32,58),(0xf5ef4c97b0be42c,33,36),(0xea6ee2198bdaac6,33,43),(0x35af971475af8c9,33,52),(0x208f4b8840897998,34,45),(0x4ac32171382619c4,35,54),(0xb969ab11a0a8663e,36,55),(0x69c332e1e8683e16,36,57),(0x3101c46ae2090eb8,36,59),(0x14bc1d38d1efe5f,39,48),(0x8cc228f1151a2f1,43,43),(0x11c16b10558db447,43,54),(0x2a3738350c2e7fb3,44,55),(0x2a720c68ec7eed31,44,59),(0x153710ff344cf32a,45,53),(0x3cda85ddaef0c2aa,46,48),(0x27c114681cf99aad,46,54),(0x945af0f9a35f43d,48,48),(0x551e450cd2f94a6,48,53),(0x2652cb9fe994cd0c,52,52),(0x61c974185f8ca20,52,54),(0x1491ec9d1b81d6c0,53,54),(0x15c5def14d7978f6,53,55),(0x292cbb58b964255d,56,58),(0x93e88180d3aa5b2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4712

namespace W113Vega13.C00.N4713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x15232f772d5610b7ba86e4,0x110201000110,[.raw 2 0x35fdfd7 8 0x13002013b020704]⟩,⟨2,0x103710cb9b06c15545ed78,0x120101010001,[.raw 2 0x37dddfd 27 0x13a02053905370535052e052c052b02200218041602140a031417]⟩,⟨2,0x16c9ca2743fb040faa93c,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020139020904]⟩,⟨2,0x7b1b270ba0ee4858fdb76,0x210101010001,[.raw 2 0x3ddddfd 14 0x13a020135012e012b020302000a]⟩,⟨2,0xa82630465cc8986537524,0x110201010001,[.raw 2 0x35fddfd 23 0x13a020a3b053505300a2e052b041f021a021802140f13]⟩,⟨2,0x6fa8030cf9c1f4bdd558,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02193901fa38193602932e192c092901280a1d6e16641504a615]⟩,⟨2,0x14f8fbe5c04df39250e776,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x52c4e8a60107cf9a5663a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x399b2eacd3b5c40904b76,0x1001210111001,[.raw 2 0x1f7757d 8 0x13b020704013002]⟩,⟨2,0x11cdd4ea3a2ed578a6dce,0x101101210001,[.raw 2 0x375ddfd 14 0x136012c012b0209080139020304]⟩,⟨2,0x907d6853c9a2e91972ca2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13b02013202]⟩,⟨2,0x295c09effc31a58b1c4b6,0x100100121100,[.raw 2 0x37df75f 21 0x12b020a3a05390a370535052c021f041904180f11]⟩,⟨2,0x4f0bd5e94d5fcc09317ee,0x110011000112,[.raw 2 0x35f5fd7 6 0x13202013b02]⟩,⟨2,0x574650d9ba8ee35b6d06,0x1001010121110,[.raw 2 0x1f77757 23 0x5390537052e052d052c0a2b041a0418020d0f13013a02]⟩,⟨2,0x75ca9404f922700f3f182,0x1001210101110,[.raw 2 0x1f77757 23 0xa3b053505300a2e052b041f021a021802140f13013a02]⟩,⟨2,0x675b317b7a1a4a2a9286a,0x1021010100110,[.raw 2 0x1f777d7 8 0x139020904013802]⟩,⟨2,0xf82da6709d52acf8d08e,0x200101111000,[.raw 2 0x3fdd57f 12 0x138012e012b060135020004]⟩,⟨2,0x312acfab9e929e6a18e64,0x101101210000,[.raw 2 0x375ddff 16 0x13a012e012b02090801390203020006]⟩,⟨2,0x450d6fdc0fbc922d10dcc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1be457a03cc15a81e5b60,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x788e8c57f4e22e29bd1e,0x1011011020011,[.raw 2 0x1d75ff5 21 0xa3a05390a370535052c021f041904180f11012b02]⟩,⟨2,0x4965d4a0204be3e35182c,0x1011011200011,[.raw 2 0x1d75ff5 28 0x193901fa38193602932e192c092901280a1d6e16641504a615012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4713.length) := [(0x984599035c55608afc0,3,39),(0x41cf6239122bfe7d0b070,3,41),(0x2ca03090bd2297beef498,3,42),(0x18bef034d0bec74e68feb0,13,31),(0x3abff22943bf592a640a40,13,52),(0xe9090e17a6974c8e1938,13,54),(0x3c3860a1d084d4c50c678,14,22),(0x2ce7cba328170055212088,14,53),(0xa12b9155536e454b6dabe,14,57),(0x13a663bbc430064ce15486,15,43),(0x1d11c2ddf53368f2e5adf0,16,24),(0x22bf660ff067a5bebe5122,16,45),(0x1af71bfe64c4e8b02aece,16,47),(0xf352319e8ba23a0f1522e,16,55),(0x18b0ce58deccf3dd8cf2e,16,57),(0x2b95775302463372b09ca2,17,43),(0x1593c67c0512d5686d728e,17,46),(0x105c508cc6c4d691c45dc8,18,26),(0x14f808ad8fb1f393d53b68,18,55),(0xb0b3518672e8208f42f9e,19,52),(0x24d7bac98d8e83d8597b32,20,46),(0x1573ba70bc22e4a534a11c,21,44),(0x3fe500908c893fd9bc4dc,21,46),(0x13d91aa77a9d3f8600f6a4,21,59),(0x7811b1c5f860136a3a3a4,22,22),(0x216b5fd89a5f9c6ceb60,22,40),(0xc7447ce824d682be694e4,22,51),(0xd12f9269824940f6a585c,23,44),(0x72e010e8415e4a05c96b8,23,46),(0xb955de62e50872574f0e4,24,24),(0x147fea231f4926195afbe,24,40),(0xfdd51443b1d9c79fe1ca,24,41),(0x33e5c2c83be6a97b27ef48,24,44),(0x3333b7cc3c3065f4af5f8,24,46),(0x116b3e46f8cf37ca40fea4,27,44),(0x1cdcb01eb96d6f574702f6,28,58),(0xb7a300de6caa5f87db0,29,29),(0x3c2ef2caa9dfe80233aa9e,29,46),(0x26c57c0d998556087a98ea,29,48),(0x3e979c9cc60bf3a3ef52e,30,43),(0xa88086beeb9917aad266c,31,32),(0x11ee0872d30ffd8c81460,31,33),(0x1fb0a29aabc5963951a7b8,31,53),(0xed997f6fc60d03e37a1a8,31,55),(0xd15030322cf31eaa9e33c,32,36),(0xadbf388cf5db2cb4440fe,32,43),(0x11d9b914deb298a10616dc,33,36),(0x7f16925dc5cb3570458d2,33,43),(0x75df8e77cf74c9e0c9a0a,33,46),(0x2a604a551c111d42b5124,35,42),(0x4cee22adbaffcbc8cf954,36,38),(0x1aae8986a7db2039bf990,38,43),(0x4486b6fe9e14cc3ff8b30,38,44),(0x5955628af04a8447135ea,38,46),(0xb97220d7043cb476ac8e8,38,59),(0x2a9519e8ebfd79fec086d,39,46),(0x7e2151552b346c376f1a,39,55),(0x1cbb46b634ab763ce1d77,39,57),(0x31965ff6aa664d6d9c48e,40,50),(0x15f09201f9be724904101,40,55),(0x244749c1659454d160ae0,40,56),(0x32d426943a88c2cb0220c,40,58),(0x21a7590bbfdf2c43dd243,41,43),(0x172346a3270c0600bfb,41,52),(0x447196c6353471f0e1fb2,42,43),(0xfd32d1e68d8ac27102f0,42,55),(0x33841787b3c77e2b97830,42,57),(0x423645e8a6024c7bb14e2a,45,45),(0x17c155f3b69a5e4417ae24,46,55),(0xcc3c1c64956d1b37b34b9,51,57)]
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
theorem conclusion : AffineWireTree.Solves t4713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4713

namespace W113Vega13.C00.N4716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x70159feb69dcb46,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020139020904]⟩,⟨2,0x866399385f2e09c,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013a02]⟩,⟨2,0x2173617fe3a0db6,0x110101010021,[.raw 2 0x35dddfd 23 0x53c05390a38052e052b0a240221061d02191413013a02]⟩,⟨2,0x8bbb8801e67f298,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3fe8f6dd4aaa12e,0x1001010101120,[.raw 2 0x1f7775f 23 0x13a02053c05390a38052e052b0a240221061d02191413]⟩,⟨2,0x767af2003265efa,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013802]⟩,⟨2,0x8b856e1552d89a,0x110102011001,[.raw 2 0x35dfd7d 8 0x13802012e020204]⟩,⟨2,0x441b66bda0ff48,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02193901fa38193602932e192c092901280a1d6e16641504a615]⟩,⟨2,0x7c15fd9a8d8d128,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13c020138012e012b020908]⟩,⟨2,0x29290b23606a430,0x100101211000,[.raw 2 0x37ddd7f 21 0x138012e012b06053c0a22021d0218021604150f0d]⟩,⟨2,0xb085c291baa5de,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53c0a22021d0218021604150f0d0138012e012b06]⟩,⟨2,0xcb60d37b2c28e6,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13c0209040138012e012b06]⟩,⟨2,0x4940c880606ffc0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4716.length) := [(0x490121672588d90,0,25),(0x2769caeba7a099e,0,40),(0x38c174e29a52d000,0,46),(0x259169bd1f587da,0,57),(0x13a2d659b823ee2c,1,24),(0x75bd5d70f4ccd14,13,24),(0xa8d2910baa732a8,13,31),(0x388ee088dc008a4,14,51),(0x14420cc483615300,14,54),(0xee45bcfe276d99a,14,56),(0x7352101e2475a78,16,24),(0x12e65e1336a3e918,17,43),(0xd2699d5c194d4f0,18,35),(0xf1cbd0c57a08b64,18,43),(0x96a885f65860fd6,18,55),(0x158d66a9ddd28292,18,57),(0xf448f9914f25324,18,59),(0x4c166b2c38b95fa,20,48),(0xacb0150c842c454,22,43),(0x1df66ac48b8195ec,22,46),(0xdfeab3137e4a7ee,22,51),(0x106199e515b25088,22,58),(0x58dff9109bef1e,23,43),(0x1d2ca95806ad790,24,25),(0xc15f4cc1bb0c658,24,29),(0x9445e52e67c73d0,24,31),(0x253095cf6a14b6b0,24,36),(0x3dd6cc72380b154,24,43),(0x2e1f64e8381d28b0,24,46),(0x39f67c8ede035a6,24,57),(0x3508936994dbca4,25,31),(0x1302692d69548674,25,52),(0x1bc15965d0d9288c,26,36),(0x25d444b5cbccb5e,26,43),(0x43adda4d5d7071c,26,60),(0x17f3d72644345fa6,27,44),(0x1907f034b81cf7c,27,50),(0x4c23126f29cd90a,27,56),(0x19274111eabcafc,29,29),(0x5e5d46a7fc30114,29,31),(0x16b833743683cce4,29,44),(0xbb02a1d9b36e4fa,29,46),(0x117d5ef1350a59ec,31,43),(0x14e32d06268d58,31,50),(0x1129c9464d88a4b8,31,56),(0x2623ceee0761473a,31,57),(0x12c9d75466038446,31,59),(0x1d24a8d9cbfacc8,32,48),(0x1070e933d524eea6,32,54),(0x15d6c1c1219f4738,33,36),(0x920b8f80fbb571c,33,43),(0x7be448a10dbef62,33,46),(0x687d4d619742daf2,36,52),(0x13a6aad5ff63694e,36,59),(0x1b0db59b19cd004,38,54),(0xcaee95fecdefda,39,43),(0xf5142df1aadb0a,39,48),(0xc2c36d48bbb15b,40,50),(0x27dfa588840505,40,54),(0x13ccb387026b7bb5,43,47),(0x7eb4970047dd9f7,43,49),(0xc8f94d2e48a1ffa,44,50),(0x3aef9443bb6c0d8c,46,48),(0x468ac0eb74e0aaa,46,52),(0x29f7e4aaa0366a81,48,48),(0x913acc08f1dce73,48,57),(0x1ada8582a064afd0,50,60),(0xc60fae486671c09,51,60),(0x30498bd63355a235,52,52),(0x7a831c64a9759cc,52,56),(0x74d5cf42838b5df5,53,58),(0x120299f5bb141455,54,54),(0x2258e2a90957fc3c,54,57),(0x10e3ef287b219a99,54,60),(0x1fb7253433bb4d2f,55,60),(0x146a7593ade3004b,57,60),(0x720c5391ad7f6ff,58,60),(0x1eb1f8b288984186,59,60),(0x22ca00d9dfab2042,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4716

namespace W113Vega13.C00.N4717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa100da99222683c,0x120101011001,[.raw 2 0x37ddd7d 21 0x138020a3c0f390f350a22021d0218021604151e11]⟩,⟨2,0x174ff8324e8a912e,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013a02]⟩,⟨2,0x21e1a3586c940852,0x110101021001,[.raw 2 0x35ddf7d 25 0x13802053c0a39053505340532052b021d021a021904180f15]⟩,⟨2,0x22aafbb2c8b8e6ae,0x110101010021,[.raw 2 0x35dddfd 21 0xa390a380534052b0a24021f061d02191411013a02]⟩,⟨2,0x2a90570d04be60ea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24cc212ce688c4c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6cc9c457db613ae,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020c04013202]⟩,⟨2,0x172061164fdfbde,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02193901fa38193602932e192c092901280a1d6e16641504a615]⟩,⟨2,0xc1843461f200e98,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013c020c04]⟩,⟨2,0x15ea4c03b29eb84c,0x110012001111,[.raw 2 0x35f7f55 14 0x13a0138013206013c0136013506]⟩,⟨2,0xc60a2c647faec1a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c020132020c04]⟩,⟨2,0x1912c0c9121c9c28,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013802]⟩,⟨2,0x621d5d92c3a216,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0xa3748b1dfa1e8c6,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06013c02]⟩,⟨2,0x91250bcbbac1a3e,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1350224020006013c02]⟩,⟨2,0x153d8788bdb6c4e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x916ff31ce7d15be,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5f5dfc533f64b1a,0x101101211000,[.raw 2 0x375dd7f 26 0x1c83c1934642c01c82b012804271e121e0d02ac110139020004]⟩,⟨2,0x172132f4ce17aaa0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x539053605321422041d041806160215040e19130138012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4717.length) := [(0x12f2cc4d254681f58,0,13),(0x2cf315174dbb0134c,0,35),(0x294735dda6198dca,0,46),(0x1ba98dca99bb5a24,0,50),(0x3c57de341ec806f76,0,57),(0x1ef6dddbf337eb20,13,24),(0xd1c23272b11ebc44,13,36),(0x84fd73d9d58aff2,13,52),(0x2afdfcbd1107f5d2,14,53),(0x35d638b5e817e35e,16,43),(0x75c3a5d117ab6aea,17,43),(0x546cbfb77e0f6cb4,18,43),(0x22e9d85ee37a979e,18,47),(0x146733bf04b9a452,18,54),(0x32c2a08cd96335ac,18,55),(0x51d7f23b0f25bc44,18,57),(0x691f085b0b08da8,18,60),(0x108a97f99127b574,19,43),(0x40704354668f28a8,20,43),(0x143ff8b2d5fc1686,22,46),(0x2cd1b02e49635102,22,51),(0x12119120d3778a46,22,53),(0x1f6e4edfec3f505e,22,58),(0x41a5fbde9a751e24,24,34),(0x1e20b4b00710083f8,24,36),(0x7d418dea2b6d72d6,24,43),(0x13c079c4d2c9f0510,24,44),(0x10232e9ca3d2493c6,24,46),(0x304c1bd8f9d4fcc8,24,52),(0x64f731ac8c6cd574,24,56),(0x48fc157db4432786,24,58),(0x3643c5bfb710d090,25,52),(0x1cb184bd1e2483840,26,36),(0x32f97f8eb5b443b8,26,44),(0x186fe5d6184ac502,26,53),(0x135d1b39fe4bf1824,29,36),(0x103176a96006ace5a,29,44),(0x1eb4ac7d77565e2c,29,46),(0xddc10b1916866a8,29,56),(0x387b9da10b5896c2,31,44),(0x5b067a16fb72fb80,31,50),(0x63cb46a97e1df20c,31,53),(0x907750d24ab39f3c,31,56),(0x486c36ddc18c0ade,31,57),(0x7d725049cae99c48,33,36),(0x3a294cf287a4bec2,33,43),(0x2278fb786e7e0ef0,33,44),(0x65d7c31a5de8d078,34,48),(0x8cc794ebc2937f0,34,60),(0x4c0961f2d3b2f5ca,36,55),(0x26e008dd3a722fabe,36,57),(0x3068c410fbbddbc5a,36,59),(0xa799b3534d46187,40,48),(0xafc442102aa3746,40,54),(0x2fd3f18c11080bf,40,55),(0xceaa9da1ec9b6c7,40,56),(0x19b7cb76c597cd3,42,43),(0x185ad8f309923923,43,43),(0xf03977f2df5b92c5,44,50),(0xca0c0369bcfe1d48,45,53),(0x13a06ac69584a73f6,46,48),(0xbf6d9f519774369,46,54),(0x13789875b12840df3,48,48),(0x7fc06004584b3834,48,51),(0x1607f2a191864802f,48,54),(0x393d05b0d09bdfb9,50,52),(0x1165adef66443251e,52,52),(0xd05aa1ee3302df25,53,55),(0xd0092a7c489206c1,53,58),(0x51de1b55c865c962,54,54),(0x6b6c5da72a9f85ce,55,58),(0xad13e2c5f9078c5e,57,58),(0x69bddb19bb3b26c6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4717

namespace W113Vega13.C00.N4718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x109f644b60c293b433c654,0x110101011002,[.raw 2 0x35ddd7f 8 0x13802013b020204]⟩,⟨2,0xc3b1d68713f59c3c22d7a,0x210101011001,[.raw 2 0x3dddd7d 19 0x138021e3b1e35052e3c2b01270a190c0e3c0f]⟩,⟨2,0x22859c0c8d3aa3859adf80,0x110201000110,[.raw 2 0x35fdfd7 15 0x130021e3b053801280a210c181e0b]⟩,⟨2,0x10d34bff942250b92e80d4,0x110021000111,[.raw 2 0x35fdfd5 23 0x132020a3b0539143805350a2e052b021d08180a030f13]⟩,⟨2,0x640d20c17300bcb7f4642,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b02193b193902933802932e092901280a1d64166e1504a613]⟩,⟨2,0x251ff26fa6a873e0bbaec8,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b021e3b05352331052e232c01270c0e0a0d5f11]⟩,⟨2,0x16376e4b19c5f100b651ca,0x100200111100,[.raw 2 0x37ff55f 27 0x12b021e3b14380f370a360a331e30142c021f0e18020e020d1917]⟩,⟨2,0x13eeb2cd26261bd7db39b0,0x110101010021,[.raw 2 0x35dddfd 25 0x53b05390a380530052b0a240221041d0219020d1415013a02]⟩,⟨2,0xa4dc2b8b8d09bfc4e1ca,0x110201000011,[.raw 2 0x35fdff5 26 0x13b0138013006012a01290128012701261421141a461801af11]⟩,⟨2,0x332d08a1fd3864e70c6b6,0x210101000110,[.raw 2 0x3dddfd7 27 0x13002143b1e380a3505340532052e0a2b14230818020e0a030f17]⟩,⟨2,0x2ea335efe47d9de9df788,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x72526337dc03069678d1c,0x110101000021,[.raw 2 0x35ddffd 27 0x13b013801300605390537052e052d052c0a2b041a0418020d0f13]⟩,⟨2,0xd5bc0e4a441af4053bd56,0x1001210100110,[.raw 2 0x1f777d7 27 0x693b018230012a0a1b0a1a0a193e180a140a130a1001b415013802]⟩,⟨2,0x8a55f6fe79bafe2e048c6,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x31f671f41641631e520,0x1011211000011,[.raw 2 0x1d75ff5 27 0x1e3b14380f370a360a331e30142c021f0e18020e020d1917012b02]⟩,⟨2,0xb3570be7cdcc08d5dbdb4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0xbe261192c8d3670567246,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3b05390538052b021d021a02190218020d0f13012d02]⟩,⟨2,0x661e0d8d6da2f7d752fe0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x6ad5b59a23ade411ad726,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x2f5127356ba3ae3cab2c6,0x200101111000,[.raw 2 0x3fdd57f 12 0x138012e012b060135020004]⟩,⟨2,0x43286db7b6216acd8a1e2,0x1001100111020,[.raw 2 0x1f5f57f 27 0x193b053914380f3705350a300a2e052d142b021d08180f17013202]⟩,⟨2,0x5b59c4c3e9e844ee20f88,0x1011010200111,[.raw 2 0x1d77fd5 27 0x539053605321422041d041806160215040e19130138012e012b06]⟩,⟨2,0xdbde85ce8e166c5a9e32,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1350200040138012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4718.length) := [(0xba9818d9a767338e5fa08,13,31),(0x5b2f8363af1b6093045076,13,52),(0x4cd80d6e30f32c5fb54c8,14,14),(0x4df6ed3701820ba9e2828,14,18),(0xa0ab6440937b0046189a2,14,49),(0x26656510e36d7cd888c6b8,14,53),(0x316702e888e71c2c425cc,15,22),(0xa6be27dab5b84327bc6ac,15,43),(0x2b3ca0955f767cb91682e,15,47),(0x3e84fa7153c458816e16,15,49),(0x5752c69931e1f22dc3f04,16,26),(0x22a73f30d00fd598cef4,16,53),(0x2803e38aafe8270b1c90f8,17,43),(0x10f7f4f8944a61dd2061f6,17,52),(0x168450ee37f84ee7dc2d9c,18,53),(0x83eaca71d2b78e41fe57e,19,52),(0x6050b1082564c24fd0e200,21,59),(0xa9935eaff2be4ddee4e5c,22,22),(0x117641068da933d2e75d7c,23,29),(0x1646206c8be1df9678a894,23,32),(0x920501494abd3d2279c68,23,35),(0x38e622e5ff3b15ac28e4c,24,38),(0x44a1e944c063ba4bf3a14,24,39),(0xa70b0d561fe1595b8d688,24,40),(0x2fcf1c04baf0f79863d52,24,41),(0x1c1e53b08c5bcd6f4c9844,24,57),(0x2357525df420781280d30,25,29),(0x14b5907f97c4a6f167c9aa,25,46),(0x1ce59fb1ccdfe037357600,25,59),(0x6b1c28ce3ae7c576971a8,26,52),(0x16898c63a2676decf19d40,26,53),(0x4168a0e560d3cbaa6b21fc,26,59),(0x95d1e127d89123fe5187c,27,29),(0x1702e259b9db8c2e5ec1da,27,44),(0x3cc6b77a42f2a9532ab8,28,38),(0x167aff90fe9d4f4e26e836,28,46),(0x35ff3cc4dc81deee9f814,29,29),(0x26008849c4c1c622cbff7c,29,46),(0x7dcbbb2dbe991e637eea8,30,32),(0x113023002684110eb83c,31,32),(0x9f47e0eef168455dbd28c,31,45),(0x41be3ddaf7ef70680e94c0,31,53),(0x43ba5e48c3ce5102ffe8,31,55),(0x1abf0d191d9445042f277c,32,32),(0x23cb5890de4bbc9edcc90,32,40),(0x29d1917c14c8faca2299f2,33,49),(0x1ff2db07da7977f1769104,33,53),(0xfbba3400b496653f08fe,38,43),(0x23e0486998a65b4d5beb2,38,47),(0x6e6ccc7b4964918cff359,38,48),(0x2b1fda9f254d533f386c0,38,56),(0x1d1de5eb2732c36a071681,38,59),(0x9606b0f60a39e1eeda5e,39,45),(0xc3ee2ccc5a9df8d7b52e2,39,48),(0x7a4e1964e84177f23918b,39,50),(0x452d753e8e129033a8149,39,53),(0x9cb481cedab1ce9ee7af9,39,55),(0x102911b2b1b4bc084e6c9,39,56),(0x1b19380902c60d6dc1c83,40,44),(0x444afc485c1ccf2cd5aa,40,48),(0x90450b0b0a6a5c019430a,40,50),(0x78ad99eb4df1505f21003,40,55),(0xc8c41119b674423423038,40,56),(0x473633bbcca7a5b750db4,41,48),(0x340f75222896681fcfdf7,41,54),(0x6f107c45fe81742cffb92,41,56),(0xe4537188158059f91a93,42,50),(0x74f1d23e39384f47c73dd,42,56),(0x5744bf81eef3ee36fcc5d,42,57)]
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
theorem conclusion : AffineWireTree.Solves t4718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4718

namespace W113Vega13.C00.N4721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a754,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012b06012c02]⟩,⟨2,0x1a671,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x28bbd,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380131012b06]⟩,⟨2,47644,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,62903,0x110101011021,[.raw 2 0x35ddd7d 12 0x137012c012b022408013802]⟩,⟨2,0x18beb,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02053a143905360a3514340f31142e232c0128021f0610040e4b19]⟩,⟨2,468,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x3c309,0x1001010100120,[.raw 2 0x1f777df 12 0x138020137012c012b022408]⟩,⟨2,0x2625f,0x110001001211,[.raw 2 0x35fdf75 27 0x13a0205390a380f36053505320a2c052b0220041d0c18020f1917]⟩,⟨2,1474,0x1000100111120,[.raw 2 0x1fdf55f 12 0x1380137012b022408012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4721.length) := [(6241,0,0),(13395,0,1),(13499,0,2),(14652,0,3),(13191,0,4),(14302,0,5),(13748,0,6),(13912,0,7),(13949,0,8),(13031,0,9),(13399,0,10),(13757,0,11),(13161,0,12),(6726,1,1),(13664,1,2),(13541,1,3),(13426,1,4),(14008,1,5),(13605,1,6),(13433,1,7),(13355,1,8),(13478,1,9),(13546,1,10),(13686,1,11),(13502,1,12),(6846,2,2),(13965,2,3),(13437,2,4),(13291,2,5),(13331,2,6),(13983,2,7),(13985,2,8),(13375,2,9),(13898,2,10),(13368,2,11),(13627,2,12),(6207,3,3),(13594,3,4),(13169,3,5),(13100,3,6),(13398,3,7),(13358,3,8),(13719,3,9),(14057,3,10),(13263,3,11),(14090,3,12),(0x1f7575,3,48),(94290,3,50),(0x71ac3,3,54),(6790,4,4),(14176,4,5),(13949,4,6),(13230,4,7),(13181,4,8),(13631,4,9),(13162,4,10),(13910,4,11),(13323,4,12),(0x28928,4,46),(6270,5,5),(13688,5,6),(13426,5,7),(13492,5,8),(14251,5,9),(13464,5,10),(13459,5,11),(13785,5,12),(6973,6,6),(13008,6,7),(12965,6,8),(14091,6,9),(13061,6,10),(13825,6,11),(13525,6,12),(6976,7,7),(14004,7,8),(13140,7,9),(14241,7,10),(13227,7,11),(13884,7,12),(6996,8,8),(13121,8,9),(14289,8,10),(13208,8,11),(13912,8,12),(6835,9,9),(12978,9,10),(13998,9,11),(13205,9,12),(7071,10,10),(13216,10,11),(13690,10,12),(6854,11,11),(13568,11,12),(6717,12,12),(0x66d4e,13,36),(4513,14,36),(0x6b9ef,14,58),(91176,15,58),(77293,16,58),(0x3cb66,17,46),(0x82919,18,35),(23839,18,54),(80520,19,58),(0x44be8,21,36),(0x282c7c,24,34),(0x6886b,24,44),(0x22ebc,24,48),(0x1c462,24,49),(0x198bc,24,53),(6399,25,40),(90186,25,46),(0xcb7ce,28,36),(25499,29,31),(0x864ee,29,36),(14072,29,44),(79814,29,46),(66967,31,44),(0x128ccc,32,36),(0x41593,33,58),(0x34e617,34,43),(0x21d2b1,34,50),(0x8cb34,34,54),(0x15b970,34,56),(0x176e32,35,46),(0x2b321c,35,57),(0x9e6c0,35,58),(58196,36,50),(0x125831,36,52),(0x18901d,36,53),(0x244db6,36,54),(0x56a0c0,36,57),(11712,40,54),(79141,40,55),(44373,40,57),(0xec9ba,43,44),(0x1bd560,43,46),(0x1bfda,43,48),(0x1ef147,43,49),(0x73627,43,51),(0x5156e,43,53),(0x1c7672,43,54),(0x3ed0e,43,57),(0x163cc7,43,58),(0x21c7b6,44,44),(0x5846b,44,57),(89000,46,47),(0x5e916,46,48),(0x22b89,46,52),(0x1ea239,46,54),(0x2a1735,46,57),(0x4fa80,47,58),(0x1a996,48,51),(0x59252,48,56),(0x1b85d,48,58),(0x27760,49,57),(0x52ff6,51,51),(0x3bdaa,52,52),(89692,52,54),(66399,52,55),(0x6d60a,52,58),(0x4ae42,53,54),(0x59bb2,53,55),(0x585c2,53,56),(0x172627,54,58),(0xade54,55,57),(0x236f0,56,58),(0x175b38,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66334,![0,0,0,1,3,-1,-1,2,-3,-3,-1,3,4]),(1139,![6,-24,16,-30,-18,40,-8,-15,-19,-15,11,6,4]),(1028,![6,-5,21,11,-23,-11,-33,34,36,-30,40,-22,13]),(2058,![40,7,4,-37,13,-29,-10,-8,-8,18,9,-10,17])]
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
theorem conclusion : AffineWireTree.Solves t4721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4721

namespace W113Vega13.C00.N4722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,76687,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012b06012c02]⟩,⟨2,0x26141,0x110201000110,[.raw 2 0x35fdfd7 10 0x13002013a0203020006]⟩,⟨2,85114,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380131012b06]⟩,⟨2,19331,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1360135012b06012c020304]⟩,⟨2,14620,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201350131012e012c0200020b]⟩,⟨2,62763,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013a0137013206]⟩,⟨2,10629,0x1001210111001,[.raw 2 0x1f7757d 10 0x13a0203020006013002]⟩,⟨2,72326,0x110101011021,[.raw 2 0x35ddd7d 12 0x137012c012b022408013802]⟩,⟨2,0x3b3db,0x1001010100120,[.raw 2 0x1f777df 12 0x138020137012c012b022408]⟩,⟨2,47342,0x1001120110000,[.raw 2 0x1f5f5ff 8 0x13a020132020304]⟩,⟨2,67572,0x1211011000011,[.raw 2 0x1d75ff5 15 0x1350131012e012c0200020b012b02]⟩,⟨2,8230,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,9381,0x1011011000211,[.raw 2 0x1d75ff5 8 0x139020604012b02]⟩,⟨2,41333,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013902]⟩,⟨2,70491,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,15560,0x100101111002,[.raw 2 0x37dd57f 12 0x136012c012b020308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4722.length) := [(2070,0,0),(4513,0,1),(3520,0,2),(3800,0,3),(2645,0,4),(5309,0,5),(5314,0,6),(4215,0,7),(4196,0,8),(5119,0,9),(3759,0,10),(2496,0,11),(2335,0,12),(1627,1,1),(3531,1,2),(4133,1,3),(4486,1,4),(3082,1,5),(3421,1,6),(5630,1,7),(3771,1,8),(4344,1,9),(5196,1,10),(4279,1,11),(5270,1,12),(1541,2,2),(3979,2,3),(4651,2,4),(3087,2,5),(4156,2,6),(5241,2,7),(4781,2,8),(4468,2,9),(4667,2,10),(4354,2,11),(3631,2,12),(33641,2,46),(1979,3,3),(0x107a21,3,4),(4304,3,5),(4237,3,6),(3731,3,7),(4116,3,8),(4072,3,9),(3736,3,10),(4100,3,11),(4030,3,12),(0x87a73,3,15),(0x46a8b,3,17),(0x20502,3,24),(0x2faa1,3,29),(31239,3,38),(4293,3,42),(0x29647,3,47),(0x7b4ac,3,49),(0x81ec2,3,53),(0x53ea7,3,58),(1756,4,4),(4986,4,5),(4253,4,6),(3318,4,7),(3637,4,8),(3464,4,9),(4106,4,10),(4527,4,11),(4102,4,12),(1383,5,5),(4023,5,6),(5118,5,7),(5735,5,8),(4384,5,9),(4326,5,10),(3939,5,11),(2770,5,12),(1757,6,6),(4399,6,7),(3970,6,8),(3995,6,9),(4367,6,10),(3804,6,11),(4771,6,12),(0xc14a7,6,36),(1165,7,7),(2907,7,8),(4012,7,9),(2758,7,10),(3767,7,11),(4576,7,12),(2068,8,8),(3571,8,9),(3550,8,10),(3507,8,11),(3767,8,12),(2117,9,9),(3997,9,10),(3480,9,11),(4364,9,12),(1489,10,10),(4259,10,11),(4346,10,12),(2618,11,11),(5141,11,12),(1994,12,12),(39861,14,36),(0x44608,18,35),(0x1a5760,24,34),(0x57cfc,24,36),(16000,24,40),(0x8d5c1,24,44),(75285,24,46),(0x1e97c,24,54),(8580,25,40),(0x2c9d4,26,49),(59620,31,44),(0x19a411,32,36),(0x1fc50,32,46),(31588,34,38),(0x8156f,34,48),(0x26edcf,34,50),(4229,35,40),(0x84b3a,35,46),(0x4a4d3,35,48),(71552,35,51),(0x5ea71,35,53),(0xe5a5d,35,57),(0xd130b,36,45),(0xd3938,36,48),(0x4241f,36,50),(0x3da6e,36,54),(0x5e79f,36,55),(0x3cae0d,36,57),(43279,40,54),(1240,40,55),(33461,40,57),(0x7ff79,43,46),(13279,43,49),(0x39d66,43,51),(0xd8742,43,54),(0x1af4a,43,55),(0x9702f,44,44),(0x3afe1,44,50),(0x4452e,44,57),(10047,45,52),(0x1d4a3,46,50),(0x3c371,46,52),(0x884cf,46,54),(0x2068f,46,55),(0x9f2d8,46,56),(0x14ae01,46,57),(0x4f50b,49,52),(21521,49,54),(6586,49,57),(0x70aa8,50,52),(0x2cb71,52,54),(0x202d7,53,54),(0x81e12,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6214,![0,1,3,0,-1,1,0,-1,-4,-3,0,2,3]),(37,![3,-24,-40,1,21,-32,6,40,27,17,17,1,-18]),(1109,![20,18,8,0,28,-40,-7,-16,5,-7,-18,23,11]),(156,![37,-40,2,-1,18,18,-29,6,-4,-6,0,-15,37]),(203,![4,-6,32,6,-16,-14,-25,4,13,-20,40,12,-16]),(420,![37,37,4,-8,-37,-29,2,37,-40,33,18,-21,23]),(383,![35,-24,-11,-1,-14,28,5,8,18,13,-2,-40,-30]),(3694,![1,-2,40,-5,-9,31,-31,-7,-15,-14,-14,-15,19]),(1327,![25,-11,15,13,-11,-25,-23,29,2,-10,40,5,5])]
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
theorem conclusion : AffineWireTree.Solves t4722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4722

namespace W113Vega13.C00.N4724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x37763,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012b06012c02]⟩,⟨2,0x3d926,0x1001010100120,[.raw 2 0x1f777df 12 0x138020137012c012b022408]⟩,⟨2,85416,0x1001010200110,[.raw 2 0x1f77fd7 12 0x138020139012f012c020008]⟩,⟨2,0x24335,0x110101011021,[.raw 2 0x35ddd7d 12 0x137012c012b022408013802]⟩,⟨2,82145,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380131012b06]⟩,⟨2,0x2b46d,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b024b3a643601af354b3401e13101962e03902c022903283c16320e05a317]⟩,⟨2,612,0x1011010200111,[.raw 2 0x1d77fd5 21 0x536053505320a22021d0218041602150f11013902]⟩,⟨2,15153,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020004013902]⟩,⟨2,11767,0x110101211001,[.raw 2 0x35ddd7d 12 0x139012f012c020008013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4724.length) := [(2656,0,0),(7952,0,1),(8122,0,2),(6076,0,3),(6266,0,4),(7186,0,5),(7050,0,6),(7202,0,7),(7658,0,8),(6819,0,9),(6642,0,10),(6725,0,11),(7192,0,12),(0x13f3fb,0,50),(0x6722b,0,54),(0x2389fa,0,57),(3355,1,1),(6784,1,2),(8082,1,3),(7544,1,4),(7226,1,5),(6920,1,6),(7276,1,7),(6594,1,8),(7497,1,9),(7344,1,10),(7405,1,11),(7202,1,12),(3175,2,2),(7459,2,3),(7871,2,4),(6712,2,5),(7283,2,6),(6956,2,7),(7449,2,8),(7403,2,9),(7806,2,10),(7152,2,11),(6660,2,12),(0x12a317,2,54),(2165,3,3),(6515,3,4),(6662,3,5),(8268,3,6),(6341,3,7),(8813,3,8),(5925,3,9),(7048,3,10),(6358,3,11),(6877,3,12),(0x31708,3,13),(0x16e3bb,3,29),(0x3bb84d,3,47),(0x12a4aa,3,50),(0x93b73,3,53),(3237,4,4),(7448,4,5),(7220,4,6),(7147,4,7),(7022,4,8),(6678,4,9),(6524,4,10),(7084,4,11),(7521,4,12),(0x2ceb4,4,49),(3268,5,5),(7328,5,6),(6938,5,7),(8040,5,8),(7291,5,9),(7698,5,10),(6856,5,11),(6480,5,12),(3246,6,6),(7569,6,7),(6524,6,8),(7698,6,9),(7050,6,10),(7433,6,11),(7211,6,12),(3433,7,7),(7699,7,8),(6843,7,9),(7306,7,10),(6876,7,11),(7016,7,12),(2632,8,8),(7410,8,9),(6474,8,10),(7912,8,11),(8111,8,12),(3215,9,9),(6809,9,10),(6871,9,11),(7467,9,12),(3235,10,10),(7247,10,11),(7828,10,12),(3467,11,11),(6768,11,12),(3182,12,12),(38243,14,34),(0x7e64a,14,36),(0x65e6f,14,51),(17249,18,50),(0x8306b,22,24),(68520,22,43),(0x6137f,22,50),(0x209cf,22,53),(63421,22,56),(0x16f3da,24,34),(0xffd6d,24,44),(0x657a6,24,46),(0x72176,24,48),(0x80546,24,49),(75871,24,51),(0xd6669,24,54),(0x1827ce,24,57),(0x881fa,24,58),(0x1e51f,29,49),(0x1b8a5,29,50),(0x24454,29,54),(0x5122b,29,57),(11679,31,48),(0x1d6c3,32,58),(0x2946e,33,44),(32988,33,57),(0x87d4d,34,43),(0x41a70,35,43),(0x1bb6a1,35,54),(0x15ff8e,36,48),(0x7c4df,36,49),(0xf46f1,36,55),(46699,40,50),(62207,40,55),(0x87d85,43,46),(0x33d2a,43,48),(0x3c895,43,49),(0x2a2d9e,43,51),(0x69906,43,54),(0x9dfd8,43,57),(0xef9c3,43,58),(0x1100d4,44,48),(0x4f1f3,44,50),(0x90ebf,45,50),(25532,47,51),(0x14114e,47,54),(0x1f8a7,48,57),(0x1e26b,49,49),(7821,49,55),(0xa6e79,49,57),(93758,50,51),(0xe554d,50,54),(0x13367c,50,58),(0x8712d,51,51),(95433,51,56),(0x6eb4d,53,54),(67406,53,58),(0x4aca2,54,54),(0x38e97,54,56),(0x3a247,55,55),(0x1b7549,55,58),(85291,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25383,![1,3,2,0,0,0,-3,-2,-1,-3,-1,0,4]),(601,![40,-21,-14,40,15,10,-7,6,-32,10,2,16,10]),(35290,![2,0,1,-1,-3,0,0,4,0,0,2,-3,1]),(0x2a6cd,![1,-1,-3,0,3,-4,-1,4,3,2,-1,1,-2]),(49105,![1,1,1,-2,1,-2,-2,-1,-1,0,-2,3,4]),(198,![15,4,-11,-40,2,-7,27,-18,21,-22,5,-8,-2]),(640,![22,-9,-34,11,33,-33,-2,-5,38,24,39,-8,-40]),(24057,![1,-2,1,-1,-4,3,0,1,2,0,1,-1,-3]),(15069,![4,-1,2,3,1,2,-3,-1,-2,-1,2,-1,1]),(1624,![1,-3,8,1,10,3,2,-20,3,-23,-13,40,-29])]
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
theorem conclusion : AffineWireTree.Solves t4724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4724

namespace W113Vega13.C00.N4726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x42a82,0x110101011021,[.raw 2 0x35ddd7d 12 0x137012c012b022408013802]⟩,⟨2,0x4fc20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f011,0x1001010100120,[.raw 2 0x1f777df 12 0x138020137012c012b022408]⟩,⟨2,0x1fa7b,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,61490,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,16609,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020004013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4726.length) := [(1709,0,0),(3661,0,1),(4279,0,2),(3894,0,3),(3240,0,4),(4238,0,5),(4222,0,6),(3193,0,7),(3430,0,8),(3907,0,9),(4043,0,10),(4053,0,11),(4555,0,12),(0x4f1d0,0,48),(0xc3e61,0,57),(0x4eb46,0,58),(1852,1,1),(4024,1,2),(3775,1,3),(3685,1,4),(4115,1,5),(4071,1,6),(3606,1,7),(3749,1,8),(4078,1,9),(3770,1,10),(3794,1,11),(4156,1,12),(1782,2,2),(3761,2,3),(4476,2,4),(3669,2,5),(3591,2,6),(4510,2,7),(4195,2,8),(3920,2,9),(3566,2,10),(3700,2,11),(3324,2,12),(1795,3,3),(0x292639,3,4),(4082,3,5),(4038,3,6),(3715,3,7),(3880,3,8),(4123,3,9),(3519,3,10),(3727,3,11),(3803,3,12),(56820,3,13),(0x161d50,3,24),(0x872de,3,33),(0x4a59c,3,36),(0x39de3b,3,43),(0x1ce5be,3,47),(0x2509b9,3,48),(0x640d9,3,49),(0x3aac6,3,50),(1508,4,4),(4243,4,5),(4312,4,6),(2922,4,7),(3354,4,8),(3833,4,9),(4173,4,10),(4079,4,11),(4706,4,12),(1750,5,5),(3518,5,6),(4449,5,7),(4103,5,8),(3584,5,9),(4049,5,10),(3991,5,11),(3471,5,12),(1779,6,6),(4429,6,7),(4222,6,8),(3697,6,9),(3997,6,10),(3889,6,11),(3429,6,12),(1399,7,7),(3209,7,8),(4072,7,9),(3948,7,10),(3980,7,11),(4810,7,12),(33686,7,58),(1815,8,8),(3944,8,9),(4049,8,10),(3919,8,11),(4352,8,12),(1830,9,9),(4230,9,10),(3978,9,11),(3839,9,12),(1694,10,10),(3608,10,11),(3608,10,12),(1918,11,11),(3736,11,12),(1522,12,12),(0x1ca6b,13,49),(0x30fc5,13,59),(0x313ef,24,29),(0xb905e,24,34),(0x140367,24,36),(16064,24,40),(0x1215b3,24,44),(0x51343,24,46),(0xa794d,24,49),(0x5fc86,24,54),(0x449a8,24,57),(0x20401,24,59),(78222,29,31),(0x6be97,29,44),(0x34f1d,29,49),(0xdd87d,29,57),(10287,31,36),(0x6f6a9,31,44),(0x13ef0f,34,50),(0xb90e4,34,58),(0xf5a58,35,43),(0x1ceac2,36,45),(0x5ad8c1,36,49),(0x43dab,36,58),(69893,40,50),(48712,40,55),(12213,43,43),(0x1c246a,43,51),(0x19a8e0,43,54),(0x134d3c,43,57),(0x33974,43,58),(0x34d9b,43,59),(69465,44,44),(0xb494e,44,48),(0xeca71,44,49),(0x7560e,44,50),(0xfbb5b,44,55),(0x3bbf4,46,50),(0x355f2,46,54),(0x8a539,46,56),(0x57573,46,58),(0x151c13,47,59),(0x75e02,48,51),(0x6be61,48,54),(0x8ce14,48,59),(17590,49,49),(0x95d9d,49,52),(0xf557a,49,55),(0x35999,50,51),(0xbe8dd,50,54),(0x1974fb,50,59),(0xb9449,51,51),(0x16bad7,51,56),(0x10ac0d,51,58),(0x19324,52,54),(0x1e14c,52,57),(0xa91aa,52,59),(70103,53,57),(0x431df,53,59),(0x1d961,54,55),(0x771cd,54,56),(0xfc7dd,54,58),(809,54,59),(31087,56,56),(0x6077c,56,58),(0x17771b,56,59),(0x1e553,57,59),(0x9e0ea,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(593,![27,11,-23,1,35,-19,-20,40,22,-4,-7,-5,-35]),(520,![26,-11,11,-2,4,24,-15,21,-40,-23,-26,36,10]),(575,![4,-12,-13,-31,11,22,15,-9,0,29,-40,-18,-7])]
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
theorem conclusion : AffineWireTree.Solves t4726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4726

namespace W113Vega13.C00.N4728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ca6f,0x120101000110,[.raw 2 0x37ddfd7 8 0x13002013b020004]⟩,⟨2,55205,0x1001010100120,[.raw 2 0x1f777df 12 0x138020137012c012b022408]⟩,⟨2,61779,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13802053c0f3a0f390a3601280a2314220a21041f041c04103217]⟩,⟨2,0x313e4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3a931,0x110101011021,[.raw 2 0x35ddd7d 12 0x137012c012b022408013802]⟩,⟨2,14315,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,86531,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,37566,0x1011010200111,[.raw 2 0x1d77fd5 33 0x373a6e380191365a35019132032a4622421d081a24180192161e0f03a419013902]⟩,⟨2,0x1d51a,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020004013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4728.length) := [(167,0,0),(279,0,1),(203,0,2),(298,0,3),(298,0,4),(253,0,5),(304,0,6),(332,0,7),(275,0,8),(329,0,9),(326,0,10),(295,0,11),(328,0,12),(0x162898,0,49),(0x147cef,0,57),(0x19d723,0,59),(92,1,1),(286,1,2),(293,1,3),(317,1,4),(330,1,5),(253,1,6),(353,1,7),(314,1,8),(320,1,9),(271,1,10),(306,1,11),(289,1,12),(199,2,2),(269,2,3),(274,2,4),(357,2,5),(234,2,6),(297,2,7),(305,2,8),(201,2,9),(239,2,10),(286,2,11),(263,2,12),(148,3,3),(297,3,4),(266,3,5),(299,3,6),(272,3,7),(298,3,8),(274,3,9),(314,3,10),(297,3,11),(288,3,12),(0x114c8c,3,29),(0x6dfcee,3,36),(0x2e7c5a,3,43),(0x1c2ecb,3,52),(0x101f7d,3,53),(0xb3d36,3,54),(0x4c38fe,3,59),(10775,3,60),(153,4,4),(253,4,5),(295,4,6),(273,4,7),(299,4,8),(277,4,9),(282,4,10),(283,4,11),(275,4,12),(154,5,5),(274,5,6),(254,5,7),(266,5,8),(264,5,9),(265,5,10),(254,5,11),(302,5,12),(159,6,6),(293,6,7),(294,6,8),(298,6,9),(308,6,10),(295,6,11),(299,6,12),(156,7,7),(264,7,8),(300,7,9),(318,7,10),(283,7,11),(296,7,12),(150,8,8),(272,8,9),(291,8,10),(274,8,11),(256,8,12),(160,9,9),(301,9,10),(286,9,11),(318,9,12),(157,10,10),(297,10,11),(300,10,12),(142,11,11),(291,11,12),(182,12,12),(0x86301,14,60),(81404,17,54),(41747,18,43),(65856,18,54),(40597,18,58),(0x2a4bf,18,59),(7343,23,52),(0x2bda1,24,29),(0x4bffb,24,34),(0x1474de,24,36),(24909,24,40),(0xb1c06,24,44),(0x2da39,24,46),(84252,24,52),(0x7584b,24,57),(0xaaed0,24,60),(36832,25,49),(0x2883c,26,49),(0x5c46b,29,44),(0x3b55c,29,50),(0x369db,31,44),(0x1d39c0,34,43),(0x28f1dc,34,50),(57221,34,58),(0x15d15a,35,54),(0x250f44,35,60),(0x6f1592,36,49),(0x323b50,36,50),(0x2795d8,36,58),(8723,40,43),(12859,40,50),(20738,40,55),(32933,40,58),(0x62128,43,46),(0x8b775,43,49),(0x57ee3,43,51),(0xa5ee9,43,54),(0xea646,43,57),(0x60c52,43,60),(0x14f643,44,44),(0x70d1d,44,49),(0x33bfc,44,50),(0x370da,44,55),(0x2a92d,45,59),(0xb4918,45,60),(0x53b2c,46,50),(1732,46,56),(0x99565,46,58),(22051,48,50),(0x2a58b,48,51),(0x194a41,48,57),(98162,48,58),(53261,50,53),(0x3efd4,50,60),(0x47f34,51,51),(0xfb6e6,51,56),(0xaa638,52,52),(0x8c654,52,54),(0x29618,52,57),(0x43e52,52,59),(0x46aa9,52,60),(0xba71c,53,54),(0x19d2b8,54,56),(0x1ae96,54,57),(0xb4953,54,58),(0x8e9ac,55,57),(0x8b68d,55,60),(0x147945,56,56),(0xd65b7,56,60),(0x43a6f,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55780,![3,1,-2,0,4,-2,-1,4,1,0,-1,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t4728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4728

namespace W113Vega13.C00.N4729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,97648,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28b51,0x110101011021,[.raw 2 0x35ddd7d 12 0x137012c012b022408013802]⟩,⟨2,96197,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c020c020306013202]⟩,⟨2,0x1d2e3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,96571,0x120101000110,[.raw 2 0x37ddfd7 8 0x13002013b020004]⟩,⟨2,28967,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c0203040132020c04]⟩,⟨2,29745,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,18705,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x2d34f,0x1001010100120,[.raw 2 0x1f777df 12 0x138020137012c012b022408]⟩,⟨2,31852,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,30699,0x1110210001111,[.raw 2 0x15f7f55 12 0x13502240203020008013c02]⟩,⟨2,35814,0x110101211001,[.raw 2 0x35ddd7d 28 0x283a283919360f310328322350221e21101f0a1c0a10019b17013802]⟩,⟨2,26536,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013c020c020306]⟩,⟨2,35839,0x1110012001111,[.raw 2 0x15f7f55 10 0x132020c020306013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4729.length) := [(4551,0,0),(9166,0,1),(8907,0,2),(9164,0,3),(9309,0,4),(9047,0,5),(9272,0,6),(9342,0,7),(9303,0,8),(9158,0,9),(9279,0,10),(9171,0,11),(8882,0,12),(0x4ba61,0,44),(0x6d9e0,0,49),(0x223af5,0,50),(0xfdaf4,0,57),(0x2319ab,0,59),(4623,1,1),(9245,1,2),(9156,1,3),(9151,1,4),(9111,1,5),(9136,1,6),(9232,1,7),(9207,1,8),(9108,1,9),(9177,1,10),(9195,1,11),(9158,1,12),(4566,2,2),(9091,2,3),(8978,2,4),(9235,2,5),(9304,2,6),(9007,2,7),(9264,2,8),(9181,2,9),(9304,2,10),(9104,2,11),(9027,2,12),(4582,3,3),(9235,3,4),(9168,3,5),(9187,3,6),(9216,3,7),(9191,3,8),(9200,3,9),(9175,3,10),(9173,3,11),(9112,3,12),(79032,3,24),(0x8653dc,3,36),(0x29fcc8,3,49),(0xb4397,3,52),(0x2f05e0,3,53),(0x194fb0,3,55),(0x36eb3d,3,59),(4764,4,4),(8927,4,5),(9144,4,6),(9625,4,7),(9270,4,8),(9129,4,9),(9056,4,10),(9252,4,11),(8931,4,12),(4711,5,5),(9236,5,6),(8766,5,7),(9122,5,8),(9251,5,9),(9290,5,10),(9114,5,11),(9366,5,12),(4565,6,6),(9075,6,7),(9114,6,8),(9165,6,9),(9157,6,10),(9201,6,11),(9355,6,12),(4941,7,7),(9272,7,8),(9059,7,9),(9001,7,10),(9245,7,11),(8812,7,12),(4542,8,8),(9172,8,9),(9058,8,10),(9238,8,11),(9270,8,12),(4594,9,9),(9209,9,10),(9179,9,11),(9249,9,12),(4579,10,10),(9206,10,11),(9405,10,12),(4570,11,11),(9039,11,12),(4540,12,12),(79041,16,43),(0x55f71,18,43),(99570,18,50),(0x1adc8,18,54),(0x23aa7,18,58),(0x6c90c,18,59),(0x99740,22,43),(2124,22,51),(29816,22,53),(53073,22,54),(76167,22,56),(0x13345f,24,34),(9884,24,35),(0x15b2a8,24,36),(0x8e3a4,24,44),(0x85c04,24,49),(0xb84dc,24,57),(0x21a3b,24,59),(61237,26,53),(0x57ed9,29,44),(0x2a266,29,49),(0x2c164,29,50),(0x35ec5,29,57),(22101,31,43),(0x434e0,31,44),(0x49ba9,33,36),(0x19f24,33,44),(0x85a7a,34,43),(0x7d217,34,54),(0x42f98,35,54),(0x8beb0,35,56),(0xd9642,36,43),(0xd623c,36,45),(0x549923,36,49),(0x2833c0,36,50),(95436,36,55),(0x2136dc,36,58),(0x3552f,36,60),(33002,40,48),(15864,40,50),(30180,40,55),(34709,40,58),(0x88104,43,44),(0x128a0b,43,45),(85194,43,49),(26404,43,51),(0x93316,43,54),(0x120fdb,43,57),(0x2be06,44,49),(0x19491,45,59),(37715,48,54),(0x75879,49,52),(0xbe020,50,53),(0x395d9,51,53),(0x1063b3,51,56),(42350,51,59),(0xb83b6,52,52),(0x64c29,52,57),(12968,53,53),(0x44ff6,53,59),(0x1396ab,54,56),(0x5c8d4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1218,![11,2,-9,3,27,-23,-6,40,5,-6,-11,6,-19]),(1099,![33,-1,31,5,4,1,-21,6,-21,-4,-21,12,40]),(14151,![2,-4,-2,-1,1,4,0,1,0,1,-1,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t4729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4729

namespace W113Vega13.C00.N4733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x604b3b17ce3f051e0,0x1001010201110,[.raw 2 0x1f77f57 16 0x13a012e012b060136012f022c012b08]⟩,⟨2,0x468dd76afa92aee58,0x110101000210,[.raw 2 0x35ddff7 8 0x130020138020404]⟩,⟨2,0x444cdc6c77ebe3770,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b024b3919356431642e642c032802271e1d1e161e0e140d02c517]⟩,⟨2,0x28c5152f03d911ec8,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020404013002]⟩,⟨2,0x16bce7aa58c4ea068,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x6cc8420b5fc232c0,0x1001010101201,[.raw 2 0x1f7777d 8 0x138020130020404]⟩,⟨2,0x4284cdffadf60ef8,0x1011010001112,[.raw 2 0x1d77f57 10 0x13a020136012c012b06]⟩,⟨2,0x1409197d28ebaa908,0x1200100111100,[.raw 2 0x1fdf55f 33 0x196396434323101c82f322e02ac2b01280327012614181e120a1003a919012c02]⟩,⟨2,0x2f6412225cf8d7730,0x1211011000011,[.raw 2 0x1d75ff5 28 0x4b3919356431642e642c032802271e1d1e161e0e140d02c517012b02]⟩,⟨2,0x27be479c79c669130,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x27f14557568ed0a0,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4733.length) := [(0xc431dbd36c2aaca30,3,13),(0xb023e443fd84e6b58,3,24),(0x3063bc06f0c21ff5e0,3,32),(0xf3a6d5d4430c48a0,3,38),(0xb384b8d814caf9918,3,47),(0x1a3ead1c41311e3ea0,3,52),(0x385bd3e9e3653e9dde,3,57),(0x133bff926cec202ee0,3,58),(0xb9d590599ce0ab38c,7,58),(0x45f86538e9eeb4a70,13,29),(0x38bae552907a4d88,13,40),(0xd6aca78cafd50d10,13,44),(0x184a055259f8fab20,13,58),(0x63413de9f15e66a0,15,58),(0x26158b38aefb66610,22,24),(0x17fa8a716d2dad748,23,56),(0x6d04dd9aa0d51c948,24,29),(0x349036f50916296728,24,34),(0xd058c47fcdba4e6c,24,40),(0x38d148fca17bcca58,24,45),(0x11b0e8185387f0b14c,24,46),(0x5c4c66de3b803e7c,24,49),(0x496afc784c57fc270,24,51),(0x3275832ace680560e,24,54),(0x554bcd3b45c76d536,24,57),(0x436e43f625e70b9fc,24,58),(0xac9a194973cb0f8c8,25,46),(0x969fc442360c4c9d0,25,52),(0xc75a0d8d17a54028,25,53),(0xf8c1b111e5a97f398,25,58),(0x484818595699d04c0,26,35),(0x2ad9437f8452dddb8,26,47),(0x7eaa24c70396a7518,26,57),(0x4bc74d25f60ba4d8,29,40),(0x3e6fbc1441e6aef00,29,44),(0x64c288dba4fbb50f0,29,50),(0x77cb164492b66b102,29,54),(0xf58153ab8b16c7de0,29,56),(0x536816fc6890b6d88,31,58),(0x1c33b63ff1ac892fe0,32,36),(0x4c5d60a921673638,32,54),(0xf6c749c24de60088,32,55),(0x181b9cae12b245798,33,46),(0x1df2377b3c4fdc7438,34,50),(0x2786bb54b7f3ef3990,35,35),(0x1e2f0bd03b8116a400,35,43),(0x1184faa5d47eed5038,36,47),(0x1f95ead3537f5fb400,36,56),(0x2da55625648b1ce60,36,58),(0x486667a91a4c0ffa,38,54),(0x6752e4ab891dedd4,38,57),(0x24091c93df4431a1,39,57),(0x3fce61075f18adc,40,40),(0x12bd4e82e4deac198,40,50),(0xdb012e6d5ce69f97,40,54),(0x5a36d451b2f5f866,40,58),(0x64f35c129cc5047a8,43,47),(0x14c674216d82c68a17,43,54),(0x224da006bfe490,44,44),(0x1b38bd2f364c916a8c,45,46),(0x9c18451441a4c7fa8,45,50),(0xa0a04a60ada5ba10,45,56),(0x9700d4256265f1e42,45,57),(0xf27fcf3ba5c6a52f0,46,48),(0x3ade1de355d9296dc,46,52),(0x5729df0f038e80a56,46,57),(0x5eb560876aa3b3ec,47,47),(0x7b473011d17a21106,47,54),(0x17d6591878f1ac0ac0,48,48),(0xab7a0666200a2730a,48,54),(0xb396c9a4c7a2d6ec,49,56),(0x13905b2dde8f2513c8,50,51),(0x101b53dba89a15d4a0,50,55),(0x22c90349453dc75de8,51,58),(0x19c19bc3977803c28b,52,57),(0x6943abe6171050d6e,54,55),(0x15f36bc3ff876e5577,54,56),(0xb3e8fb935285e53a4,55,56),(0x7c799ff25d016544b,57,57),(0x149808388c6e5fe3ac,57,58),(0x7068c7c80c703ee96,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4733

namespace W113Vega13.C00.N4734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x240901728368e4187ec2f602,0x110101000210,[.raw 2 0x35ddff7 8 0x130020138020404]⟩,⟨2,0xeece040fef6c30c20946f60,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b024b3919356431642e642c032802271e1d1e161e0e140d02c517]⟩,⟨2,0x9458fa88935127a1e969310,0x1001010101201,[.raw 2 0x1f7777d 8 0x138020130020404]⟩,⟨2,0xd73635e11dffc7d4e363ebc,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020404013002]⟩,⟨2,0x100c1c4dbe6854c3f4af4a28,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x432eafb868677e6b8795682,0x1200100111100,[.raw 2 0x1fdf55f 33 0x196396434323101c82f322e02ac2b01280327012614181e120a1003a919012c02]⟩,⟨2,0x1c7077bab5ebdc2a071b16e4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x2fb3f703e4ad1e45aeff020,0x1211011000011,[.raw 2 0x1d75ff5 28 0x4b3919356431642e642c032802271e1d1e161e0e140d02c517012b02]⟩,⟨2,0x13f11134c106c780d05f73fe,0x1001010200111,[.raw 2 0x1f77fd5 31 0x5390a3805370530052f052e041d021a021902160f15013a012f012c020308]⟩,⟨2,0x44c7f719780204e366576e,0x1001010201111,[.raw 2 0x1f77f55 35 0xf3928381e2e0f2d0f2b1424041f0a1d101a0e16021404120a03551b013a012f012c06]⟩,⟨2,0x3a242f402d3c2fbec99ad4e,0x1210010001111,[.raw 2 0x1df7f55 14 0x139012f012c020308013a020904]⟩,⟨2,0x13f3dd8652bbd3ec43a59b8,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1360135012b06012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4734.length) := [(0x7daa2547f38a7c6237f1bd4a,3,13),(0xd7a41e10f86503d026111112,3,14),(0xaba8e28350d03ccadfc6d00,3,21),(0x12ecced75fc337320b6c9728,3,22),(0xce13f6f4b9e61e5cbd94d59e,3,26),(0xc7bdc1786dc51e6f877d9800,3,32),(0x2f216e5843c40ee04ff8382,3,38),(0x1f29810161511652935ae01,3,40),(0x816d88c87715ec778681fa8,3,47),(0xb60f300c4651d26c62f28425,3,56),(0x2ed4d7d252ab37e0ff83e8c0,6,29),(0xbb4eafa1350c5cdcc800de4,13,29),(0x85ca640504a53f91f1e0242,13,44),(0x57d6109eefbd1303c8b004,13,53),(0x10e25722f1718e9ac66fd6cc,13,57),(0x60c812f6d267d84ecedc98a,20,47),(0x14c4c21e1253429126474f38,22,24),(0x5f0502b1398de17ca0e3bf6,22,57),(0xbcf676b7f6001346e5216fc,24,29),(0x9bd8605a90c501ab038889f4,24,34),(0x4ff0887b510d8fe9c9718208,24,35),(0x4689d0691a8c4aa35d80c80,24,40),(0x39d6c4af0e8bed943672401c,24,47),(0xb2cf40f78eae6b79ab90500,24,48),(0x1b3a6cd55cc494bca31f4b6,24,53),(0x31d99370cc9d64a00e7a3d34,24,56),(0x2b7567c5643bb2c40ca1cf52,25,52),(0x283e6a7a699b5278ec5b34c2,25,53),(0xdc25f0f6bca2896127a929e,25,56),(0x25e1b18ad6a7efb5d35435e,25,57),(0x31f80df7c8e137e46ccaa320,26,35),(0x2fc3ed03162ba14fdc7746d6,26,46),(0x1b236cb94a8827214d7f37f4,26,57),(0x147d90aecadfadcd25cc922a,26,58),(0x1268828b2c352c69d5612cfe,29,46),(0x117f51d0800c7683f33d269c,29,47),(0x2d32e3e074907d02581e2ad4,29,50),(0x9e275800ae43ad15ab7f0c6e,29,56),(0x9a26dc3910f78e02752a564,31,47),(0x1ed51f8b414c520a8d610f10,32,34),(0x4136c654cb34c4f611b98f84,32,36),(0x1a8ae77ba1a042176524c04e,32,46),(0x580fc2eb7f791e74ba8e2f4,32,55),(0x3dcab59cf45e77f44216eeda,32,58),(0x3ffcdcc35e9e0b524a28074,33,46),(0x83f7c6f7f55850ab2dbafc0,33,51),(0xcdb8e8780edcaef98f5d2fe,33,53),(0x301abf03c40e027a981f8d5e,33,57),(0xe52504404b41a45c726596,33,58),(0x43815bb8a4613364a7661e4e,34,50),(0xb4cf75776de8022d48de4ca4,34,56),(0x43f3d74518b2269caefb3ade,35,57),(0x10241d5df7433ca3a43217714,36,56),(0x21dae51d2212915090226401,44,50),(0x598bbc408dd443222e1f5bcb,45,47),(0x42cf1f83a6c318d19d056288,46,48),(0x2db701c6e54c3f02240d342f,46,50),(0x2564822b3622a94e2246f33a,46,52),(0x970ef3f4cbd98bff47503f00,46,56),(0x4a49ede3aa03b5a4f1a5fbd1,47,51),(0x39768673775a786639e587d1,47,53),(0x26defee1feccf30831ba435,48,48),(0x53cef8b2ecbed20a0191cf83,48,58),(0x5eb43bdb18a3d746905286b,49,53),(0xb08cdead309018d595c46bb2,50,51),(0x96204aae17b2a4a3d7bfc62b,50,53),(0x90a9b048b3a94776c901cbc,50,57),(0x2691ff1537cdcc167587e5b3,50,58),(0x6312960ff79b7625f346f8a,52,52),(0x6479f48c3ed3c8ac868bd59a,52,57),(0x91c49b0935cedece8b35c086,52,58),(0x102ba1c4243838e302fe62cb2,56,57),(0x8c81b33bb60c0363fbacf40,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x641b911221699317440ae0,![40,-10,-15,0,27,1,-18,0,-10,7,13,-6,0]),(0x260c80cf8159697b3b9388c,![0,1,0,0,-4,3,2,0,2,-2,1,-4,-3]),(0xc10e9927423726620e668,![5,-11,-2,0,40,-26,-22,0,-23,16,-14,36,32]),(0x51131a75c2bb1464e83998,![3,-9,28,0,-10,11,-40,15,3,4,-6,-31,25]),(0xb1c08683aa0bca3650ebf18,![1,-2,-1,0,-2,-2,1,2,4,1,4,-2,-1]),(0x721985094302ca4599fbeec,![4,-3,-3,0,4,2,-2,-1,0,4,-2,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t4734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4734

namespace W113Vega13.C00.N4737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23eab,0x110101000210,[.raw 2 0x35ddff7 8 0x130020138020404]⟩,⟨2,0x1f319,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013a0136012c040308]⟩,⟨2,0x21e7f,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020404013002]⟩,⟨2,0x21b7f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,26454,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,52339,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013a0136012c020308]⟩,⟨2,28298,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,92947,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,78132,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,65327,0x1011010200110,[.raw 2 0x1d77fd7 38 0x1c83b01c83a32394b353230322e012a042732223c1d5a160a1403f4190136012c012b020308]⟩,⟨2,0x198b5,0x1010010200110,[.raw 2 0x1df7fd7 23 0x13b020538052e052c0a2b0221021d021c021702120f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4737.length) := [(5451,0,0),(11257,0,1),(11350,0,2),(10681,0,3),(9535,0,4),(11553,0,5),(10629,0,6),(10663,0,7),(10194,0,8),(9629,0,9),(10124,0,10),(11363,0,11),(9704,0,12),(5659,1,1),(11263,1,2),(10666,1,3),(9140,1,4),(12158,1,5),(10196,1,6),(10654,1,7),(10517,1,8),(8710,1,9),(10753,1,10),(11790,1,11),(8427,1,12),(4792,2,2),(10685,2,3),(10733,2,4),(10449,2,5),(11193,2,6),(11023,2,7),(9750,2,8),(11743,2,9),(11304,2,10),(9823,2,11),(11136,2,12),(5345,3,3),(10708,3,4),(10672,3,5),(10673,3,6),(10695,3,7),(10709,3,8),(10688,3,9),(10689,3,10),(10674,3,11),(10684,3,12),(47353,3,15),(0x464c2,3,16),(0xa5c55,3,32),(0x324ee2,3,34),(0x408ce8,3,35),(10962,3,40),(0x17054f,3,43),(0x2302e4,3,44),(0x1ed3eb,3,53),(0x17e610,3,59),(6021,4,4),(9752,4,5),(10854,4,6),(10478,4,7),(12059,4,8),(11460,4,9),(10159,4,10),(10556,4,11),(11797,4,12),(5531,5,5),(10976,5,6),(10836,5,7),(9200,5,8),(10633,5,9),(10915,5,10),(10488,5,11),(10425,5,12),(4890,6,6),(10516,6,7),(11491,6,8),(9758,6,9),(10997,6,10),(11190,6,11),(10039,6,12),(5343,7,7),(10593,7,8),(10550,7,9),(10387,7,10),(10788,7,11),(10735,7,12),(5330,8,8),(12490,8,9),(10942,8,10),(9613,8,11),(12678,8,12),(5164,9,9),(9861,9,10),(11210,9,11),(10875,9,12),(4971,10,10),(11419,10,11),(10164,10,12),(5055,11,11),(10857,11,12),(5414,12,12),(7391,24,40),(0x2497c,24,43),(0x619d1,24,49),(0x48ed3,24,56),(9960,24,57),(8414,25,40),(20919,25,48),(0x46f91,25,49),(74996,25,53),(0x209b3,26,49),(0x4d4b4,26,56),(12236,29,32),(77824,29,35),(0x486f2,29,49),(0x4d8f3,29,50),(92888,29,55),(0x507e3,29,56),(0x52e38,29,58),(9600,32,52),(34160,32,55),(16169,33,40),(11883,33,49),(0x52e33,33,53),(1083,33,55),(0x21d9b,33,56),(76082,34,50),(0x670e3d,34,58),(0x4307fb,35,36),(0x17537e,35,52),(0x11f067,36,48),(0xabced,36,49),(0x3b3d6a,36,56),(0x3e30e,36,57),(36993,36,59),(11140,40,54),(0x139365,43,45),(0x49226,43,46),(0xb58e6,43,49),(0x7d35b,43,52),(0xf031d,43,54),(0x2bf9d,43,56),(1713,44,44),(0x3d616,44,55),(0x3de14,45,50),(0x1474ce,45,59),(53339,46,46),(0x518de,46,48),(0x9a30b,46,52),(0xe3edb,46,58),(0x6f801,48,48),(0x1947c,48,50),(0x3c030,49,54),(57508,49,55),(0xa89b1,50,53),(0x652a3,50,55),(0x7e3fc,52,52),(0x94a38,52,56),(0x24f73,52,57),(0x47176,53,54),(0x9cbcc,53,56),(0x49d95,53,58),(31001,54,55),(0x5f8ae,55,57),(0xc691a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(962,![24,-13,-17,0,15,8,-31,10,12,1,40,-13,-17]),(1082,![3,24,33,0,10,-15,-40,-17,-12,-20,15,5,38]),(0x1efa6,![2,-1,-2,0,1,-1,0,1,-1,-1,-1,4,1]),(455,![25,40,2,0,-38,26,1,2,-33,-27,7,10,-34]),(556,![25,-31,22,0,-23,33,-35,33,-27,33,-40,-21,21]),(1184,![18,34,-35,0,6,-20,26,5,-40,40,20,-31,31])]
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
theorem conclusion : AffineWireTree.Solves t4737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4737

namespace W113Vega13.C00.N4738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa909dd6ef44149414,0x110101000210,[.raw 2 0x35ddff7 8 0x130020138020404]⟩,⟨2,0x8ef9dd8d507397460,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013a0136012c040308]⟩,⟨2,0x5cbb7ec05e151ca90,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020404013002]⟩,⟨2,0x4916c72bb0e0d4780,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b020538053628351e342831232e4b2c01283c240c160a0e018717]⟩,⟨2,0x2e14d1b7baf451684,0x1001010101201,[.raw 2 0x1f7777d 8 0x138020130020404]⟩,⟨2,0x837465ef9caaa800c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,0x3b7f4b43565b8bd90,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0xb3602c5f43ca81fc,0x1010210101100,[.raw 2 0x1df775f 21 0x133020a3b053705340530052e0a24061d041a1411]⟩,⟨2,0x41eb2ef3ce75c991a,0x101201010011,[.raw 2 0x377ddf5 21 0xa3b053705340530052e0a24061d041a1411013302]⟩,⟨2,0x81daca983715a9d7c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xdb09233e69541946,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x341925a5f26a6122,0x1001012110001,[.raw 2 0x1f775fd 12 0x13a0136012c020308012d02]⟩,⟨2,0x7e2bccd8ea1b9abe,0x1001012111001,[.raw 2 0x1f7757d 12 0x13a0136012c040308013002]⟩,⟨2,0x27ae55f53b6d50662,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013b012f012e06]⟩,⟨2,0x49f9b7a7df4cdaef8,0x1210010100110,[.raw 2 0x1df77d7 10 0x1350224022306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4738.length) := [(0x3beff99b0cc4650f40,1,35),(0x32147150eeb30ead94,3,16),(0x1f9bab59d8b193aedfc,3,35),(0xdf606cd861720fb50,3,49),(0x3d999d348eed0f9c48,3,52),(0x2270b14b0a84c40cd4,3,53),(0x1929e8821885aaf1e,4,40),(0x6e0b10eefd3d918b2a,4,49),(0xbf739dc5f5844d13c,22,56),(0xbde33a9376f0b5a0a,24,47),(0x6d62e523e7de5f40c,24,56),(0xfb3be481d24ba63a4,25,35),(0x630a5896ceafc28dc,25,49),(0xb0c8cf3c89da0fc78,26,49),(0x4b86b9b7c466f3ab6,26,53),(0x166f4d3032fe26681a,26,56),(0xb6a6af4605bd691fc,29,35),(0x79d983680251689ce,29,47),(0x32ced3b7d174615fd0,29,56),(0x976ed541d06936d24,29,57),(0x16c37bfe6ffcb1a4de,29,59),(0x18dc28716abfb18ec,31,56),(0x17fda56b009c7eaff0,33,34),(0xc4c8a69552bb6f6e4,33,55),(0xb4237c5aab0cd622,33,59),(0x1ff06a260f48989b60,34,35),(0x255a6b001deb14ef80,34,43),(0x11fb0ca6e19b65422a,34,47),(0x5a53d29b621eb4b35a,34,50),(0x130fd170ba5e31dbd04,34,58),(0x199aefb4b94d76a4ae4,35,36),(0x301d577fb2753719ae,35,43),(0x865a9f25817a433716,35,44),(0x665c82c428fe9d424e,35,46),(0x8c33d752083aa93bda,35,52),(0x34b0955f6c0413b10,36,40),(0x25046cf39c7484947e,36,48),(0x1c1471dc2416b20cf6,36,49),(0x2e5ee12cee15b7ef82,36,56),(0xf590d314b4aabe172,36,59),(0x8a013d7c0bbb44f0,40,58),(0x227ab406fcc3272b1d,43,43),(0x186aac10aacd60d31e,43,45),(0x15df5b3a34eb0b7c41,43,46),(0x211cb16e76bc2a7c7d,43,48),(0x1679adbffa00f14e90,43,49),(0xb893cb07c498d02f6,44,50),(0x1efdfaadfe306292d0,45,46),(0x18a940b48b633c55c3,45,48),(0x1ed289cbd3d320fd21,45,50),(0x126d76607c26214465,45,52),(0x803f7ac43fc7bdfe6,46,46),(0x1c8b06bd26e8a80041,46,48),(0x54d0a21e271a1544c,46,50),(0x6e825ee2ac56bf56f,46,52),(0x2b649718d43c3729a9,46,58),(0x1e91bdd609737aaea2,47,47),(0xd845ae5855cbcbde5,47,53),(0xa0c8af607795d97de,47,55),(0x2e8ee7d5fb8309ab6f,48,48),(0x21625354359ac5fd00,48,50),(0x8819f44391c3a0f53,48,54),(0x13872729b52cf0c8f1,48,58),(0xde60fd28e873c5771,49,50),(0x511106a87ef7410cb2,50,53),(0x614cf2dd9848e831e,50,59),(0x171182ef795720a97f,51,51),(0x38c7ceb9047e09b635,52,52),(0x1323a566530fafea39,53,54),(0x15e616417d9baa16cd,53,56),(0xa6bde0fd71ec32ec8,53,58),(0x213e0916d1a8756cca,54,55),(0x1338f827ed5b2599aa,54,59),(0x2e315bcaad5b86fddd,55,56),(0x2a7d8171aa0836473,55,57),(0xfbd009b248e86b4f4,57,57),(0xb7b90916a30d3d1da,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4738

namespace W113Vega13.C00.N4739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x557e8,0x110101000210,[.raw 2 0x35ddff7 8 0x130020138020404]⟩,⟨2,0x2fac0,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0201963a4b38193664354b2e192c02290328320e3c0d02f715]⟩,⟨2,19166,0x110100211100,[.raw 2 0x35dfd5f 29 0x12f012c012b06233a233805370536282e012a021d1a190216020e6915]⟩,⟨2,0x1a673,0x1001210110100,[.raw 2 0x1f775df 17 0x537052f021d02190418020e0a0d013a02]⟩,⟨2,35935,0x1001010101201,[.raw 2 0x1f7777d 8 0x138020130020404]⟩,⟨2,25618,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1de44,0x1211011000011,[.raw 2 0x1d75ff5 27 0x1963a4b38193664354b2e192c02290328320e3c0d02f715012b02]⟩,⟨2,0x22f92,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4739.length) := [(9214,0,0),(20453,0,1),(19744,0,2),(20019,0,3),(18711,0,4),(19572,0,5),(20609,0,6),(19007,0,7),(18959,0,8),(19433,0,9),(18226,0,10),(19697,0,11),(19872,0,12),(9321,1,1),(19299,1,2),(19038,1,3),(20140,1,4),(19509,1,5),(18638,1,6),(19958,1,7),(20036,1,8),(19676,1,9),(20589,1,10),(19304,1,11),(19203,1,12),(9720,2,2),(19473,2,3),(19810,2,4),(19523,2,5),(19157,2,6),(19643,2,7),(19609,2,8),(19556,2,9),(19782,2,10),(19455,2,11),(19492,2,12),(9586,3,3),(19790,3,4),(19472,3,5),(19053,3,6),(19754,3,7),(19839,3,8),(19583,3,9),(20109,3,10),(19377,3,11),(19283,3,12),(0x286f3,3,22),(0x1d5c12,3,29),(0x112da6,3,35),(0x9bd21,3,47),(9435,4,4),(19553,4,5),(20342,4,6),(19133,4,7),(19193,4,8),(19444,4,9),(18579,4,10),(19588,4,11),(19678,4,12),(0x108040,4,57),(9737,5,5),(19422,5,6),(19544,5,7),(19509,5,8),(19497,5,9),(19591,5,10),(19508,5,11),(19503,5,12),(9232,6,6),(20047,6,7),(20000,6,8),(19575,6,9),(20820,6,10),(19467,6,11),(19220,6,12),(9620,7,7),(19279,7,8),(19449,7,9),(18907,7,10),(19586,7,11),(19637,7,12),(9583,8,8),(19420,8,9),(18873,8,10),(19660,8,11),(19756,8,12),(9722,9,9),(19421,9,10),(19560,9,11),(19542,9,12),(9005,10,10),(19741,10,11),(19944,10,12),(57980,10,24),(0x4d267,10,57),(9756,11,11),(19401,11,12),(9650,12,12),(0x1a2ee,13,53),(63500,13,56),(23921,24,29),(0xa4729,24,34),(0xd8f2b,24,35),(22523,24,40),(0x399f4,24,47),(0xc910a,24,53),(0x45d29,24,55),(0xb163c,24,56),(0x85c3d,24,58),(33923,25,53),(15983,25,56),(0xb5db4,26,35),(6268,26,40),(0x4bb64,26,56),(0x2825c,29,46),(0x60dc1,29,49),(27242,29,52),(77845,29,54),(0x31cdd,29,56),(0x2bc5f,31,47),(0x33f85,32,34),(0x53984,32,46),(91647,32,48),(0x3a814,32,55),(0x109c85,32,58),(0x8dd3b,33,35),(56768,33,43),(64355,33,55),(3961,33,58),(0x94d10,34,50),(0x42194,34,52),(0xf50a5,34,56),(0x3427b,34,57),(0x7b5ec,36,47),(0x2dd312,36,56),(7828,40,50),(0xb250e,43,47),(0xb15e0,43,52),(0x60556,43,54),(0x4f593,44,52),(0x45c5c,45,47),(46775,46,48),(0x65aa7,46,50),(0xb43df,46,52),(0x1cdff,46,57),(0x72132,47,50),(0x7e99f,47,51),(0x25e96,47,55),(0x6a7d3,47,57),(1596,48,48),(81764,48,49),(0x1d8c6,48,54),(0x5a903,48,57),(0x23358,50,51),(0x20faf6,50,53),(0xe1fb1,50,55),(0x2e821,50,57),(0x25d0a0,50,58),(0x43635,52,53),(91956,52,55),(0x30ab1,52,56),(0x33447,52,58),(0x29a97,53,54),(0x130057,53,56),(84043,53,57),(0x28e0a,55,56),(0x10c321,55,57),(0x7ab29,56,56),(0x1bdc86,56,58),(21985,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1022,![34,-29,-8,-16,24,-2,-33,16,17,3,40,-5,-11]),(658,![1,34,-23,39,40,-10,-38,9,-40,-22,6,32,35]),(61233,![2,-2,1,-3,0,-3,0,0,1,0,-2,2,4]),(79287,![1,-1,3,-2,1,4,-3,-3,-1,-4,-4,4,-4])]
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
theorem conclusion : AffineWireTree.Solves t4739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4739

namespace W113Vega13.C00.N4742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3591ff5bf9fa68fb6e2,0x210101011001,[.raw 2 0x3dddd7d 26 0x13a02553755353c34232e232b02273223141a0e160a1301aa15]⟩,⟨2,0x1109a31e7d828b78fb6,0x110201011001,[.raw 2 0x35fdd7d 21 0x13a02053705340530052e0a24021d041804160a11]⟩,⟨2,0x2b9b2d8e646081061a8,0x110102011001,[.raw 2 0x35dfd7d 8 0x13a02012e020204]⟩,⟨2,0x38dc6409f461eafecfe,0x210101000110,[.raw 2 0x3dddfd7 21 0x130020f3a0f3919371934021a0217061614031411]⟩,⟨2,0x22073438b7c9f303a74,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205370a3619350a3419310f2e232c021f021706163715]⟩,⟨2,0xd5b2c02df69d159d60,0x100101211000,[.raw 2 0x37ddd7f 27 0x13a012e012b060a3705360535052f041d021a08160415020d1913]⟩,⟨2,0x148a53d91d2e94b6e8,0x1001210100110,[.raw 2 0x1f777d7 21 0x53705340530052e0a24021d041804160a11013a02]⟩,⟨2,0x58312d037a470661fe,0x1201010111001,[.raw 2 0x1f7757d 21 0xf3a0f3919371934021a0217061614031411013002]⟩,⟨2,0x68f4655755c1e2094c,0x1201001010011,[.raw 2 0x1f7ddf5 33 0x13402503a693901d2371935372d192b012814201e1f0a1c2a160a140a10029d1b]⟩,⟨2,0x1008c577b6d1e0ed4e,0x210110101100,[.raw 2 0x3dd775f 33 0x503a693901d2371935372d192b012814201e1f0a1c2a160a140a10029d1b013402]⟩,⟨2,0x7ed65724d582532e82,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x20bc078653122a58e4a,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa3705360535052f041d021a08160415020d1913013a012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4742.length) := [(0xb76ab5a65ebc5c976e4,3,15),(0x891f352c5b425d98030,3,29),(0x2676daea065a7178620,3,33),(0x163a66ef1da4b6ebfea,3,38),(0xacbff8d59b64c7355a4,6,29),(0x19290328c772e02c334,13,31),(0x76626bfa14c385430c0,13,52),(0x3e72dcfa24ee10ac084,14,29),(0xe1ff50a3e13712048fc,14,36),(0xb04206f64eb3d8e7a2,14,52),(0x28a5d1321bea485353c,14,53),(0x8a73ce7dd13668240c6,14,54),(0x6446ef777ab2cacf8,15,55),(0x922da7dd21cac203a4,16,24),(0xc5e159c18d7d6660fc,16,26),(0x2508d6d63c12022113a,16,43),(0x1a7c94b32069f583046,16,45),(0xb418d7db54e98b34d6,16,52),(0x2351dd7eacbdfb9f920,17,56),(0x2babe1441b43634c68,18,24),(0x2355e9ba400adba6b7e,18,43),(0x136834269d82ab9884,18,53),(0x3b7b7212b942bc0d112,18,57),(0x837db096c652e9869c,20,24),(0x8b81ea598895125f9c,20,46),(0x2b4abb455bd8aa8d018,21,22),(0x9443aafd9d16b0aac0,21,46),(0x3da595fdb8b43bd91a6,21,54),(0x4bf419e4106196a9a74,21,55),(0x4044b11be537cb8e28,22,32),(0x150370e1a977309aa04,22,47),(0x5f93d61b33caf75d1b2,22,48),(0x853d68bed18438378c0,22,50),(0x77623878f67e8d4d07a,22,53),(0xb15260b31307945dcfc,22,57),(0x1cabacf668abaf1444,23,29),(0x468838da12ef2087614,23,56),(0x44ed0611a086dc9a360,23,57),(0x1ca0a7f82f1820b83c0,24,24),(0x444141000d6b51bf6a,24,39),(0x2a65bc1b77ffeb330e,24,40),(0x2e4808324a79bac5a8,24,41),(0x43a89f7a1068f3f1ee2,24,56),(0x15663a33fd3a3c929ac,25,25),(0x1fd4da4300195aeb6d8,25,54),(0x77244463c39a5e6bada,25,55),(0x272138208f707c14254,26,26),(0xa308be5f7b10c555738,26,52),(0x2addbe567f45fa8b86c,26,55),(0x2258684605382bd797e,27,44),(0x1b4fe565155bec2e7bc,27,57),(0x5efd9d9ccf0de0a6384,29,35),(0x2611b07253d15d22f2e,29,46),(0xbcdf0edfc213b2ca54,29,50),(0x15d2df153fd65b0b704,31,50),(0x849b90c4bfb5171935a,31,53),(0x661a9e04c376ee83378,31,57),(0xdbfa2d5bd5a6d1d96f4,32,36),(0xde9c6b8515deea5c8a,32,55),(0x2aca3a6ab5dd24851b4,33,46),(0xb16ef3bc3c7a52f774,33,52),(0x746a60339b0e5011ab4,33,55),(0x2a87047e4ddaa61132a,36,50),(0xaca551aa1d7adab264,38,46),(0x134b0d6c660390c0e41,38,52),(0x182943d56b75d3c2551,38,55),(0x37ebd3beb91fd22731,39,52),(0x2dc36ed6db520b2584,40,50),(0x3bf87b64f9c65d83bcb,43,43),(0xd3a6f65b9c1636159e,44,44),(0x2b0ffc2f7d8df398dc7,45,53),(0x8354dc52dcb5eca03fd,45,56),(0x4571e173222d760115e,45,57),(0x11c1b5cdbf9f72abe9b,46,47),(0x11175d308cb9d1083d1,46,48),(0x27bdc9b4cc073d97454,46,53),(0x59239f007639503a595,46,56),(0x12be60ee3015010d1a9,50,54),(0x4b5f24340c330c604e3,50,55),(0x10aa278939e27e9f23f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4742

namespace W113Vega13.C00.N4743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,12356,0x110101010021,[.raw 2 0x35dddfd 10 0x138020004013a020304]⟩,⟨2,0x26333,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380203020006013a02]⟩,⟨2,3910,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13a020f390a3819360f31052c0f2b2823142202210e1f0e1c4117]⟩,⟨2,0x28f00,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201380203020006]⟩,⟨2,0x1f576,0x1001010101120,[.raw 2 0x1f7775f 10 0x13a0203040138020004]⟩,⟨2,32577,0x210101000110,[.raw 2 0x3dddfd7 14 0x13002013901370134020302000a]⟩,⟨2,46885,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205370a3619350a3419310f2e232c021f021706163715]⟩,⟨2,0x3d724,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,26155,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13a02000401390136012d012c012b0a]⟩,⟨2,46627,0x110101211001,[.raw 2 0x35ddd7d 27 0xf390a3819360f31052c0f2b2823142202210e1f0e1c4117013a02]⟩,⟨2,4845,0x1211010000110,[.raw 2 0x1d77fd7 12 0x135020136012c012b020308]⟩,⟨2,0x1de4a,0x1211011000011,[.raw 2 0x1d75ff5 25 0x5370a3619350a3419310f2e232c021f021706163715012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4743.length) := [(1218,0,0),(3586,0,1),(3299,0,2),(3013,0,3),(2927,0,4),(2500,0,5),(3292,0,6),(2742,0,7),(3437,0,8),(2969,0,9),(3253,0,10),(2756,0,11),(3002,0,12),(0x75b0b,0,46),(0x153b91,0,50),(1069,1,1),(2767,1,2),(3007,1,3),(3187,1,4),(3452,1,5),(2660,1,6),(3252,1,7),(2775,1,8),(2777,1,9),(3099,1,10),(3624,1,11),(2990,1,12),(1444,2,2),(3042,2,3),(3065,2,4),(3314,2,5),(2851,2,6),(3167,2,7),(2808,2,8),(3017,2,9),(2876,2,10),(3140,2,11),(3045,2,12),(0x1678d1,2,46),(0x41f3a,2,54),(0x38f74c,2,55),(1501,3,3),(3001,3,4),(3027,3,5),(3038,3,6),(3022,3,7),(3008,3,8),(3027,3,9),(3023,3,10),(3021,3,11),(3018,3,12),(0x27934,3,14),(0xc1e69,3,26),(0x4aabf,3,33),(75402,3,38),(0x411072,3,43),(0x32c449,3,47),(0x6a46c,3,49),(0xd938a,3,50),(0x3f38d,3,52),(0x2567cb,3,53),(0x1376ed,3,57),(1399,4,4),(2773,4,5),(3195,4,6),(3232,4,7),(3132,4,8),(3053,4,9),(3388,4,10),(2636,4,11),(3200,4,12),(1251,5,5),(3320,5,6),(2955,5,7),(3413,5,8),(2906,5,9),(3553,5,10),(2615,5,11),(3145,5,12),(1422,6,6),(2980,6,7),(2843,6,8),(2975,6,9),(2785,6,10),(3374,6,11),(2916,6,12),(0x4eb60,6,22),(1304,7,7),(3151,7,8),(2990,7,9),(2731,7,10),(3293,7,11),(2784,7,12),(1336,8,8),(3206,8,9),(2594,8,10),(3136,8,11),(2991,8,12),(1367,9,9),(3368,9,10),(3286,9,11),(2988,9,12),(0x8c51d,9,54),(951,10,10),(3335,10,11),(2755,10,12),(1082,11,11),(3335,11,12),(1436,12,12),(0x6ea69,14,36),(0x2e831,14,44),(0x1fa2b,14,46),(77332,14,54),(48463,14,57),(21738,17,54),(1653,18,57),(0x45ad7,22,24),(0x43a68,22,35),(72602,22,46),(0x3e625,22,50),(0x34f80,22,57),(0x219d4,23,49),(0x13773d,24,34),(0xd04d6,24,35),(0xd188f,24,36),(0x4a94a,24,44),(91237,24,45),(0xa4743,24,46),(0xf4ba9,24,49),(0x1f963,24,52),(0x5b8ec,24,54),(0x3bd9a,24,56),(97083,25,49),(68486,26,52),(14649,29,48),(0x35c2d,29,49),(0x543b4,29,50),(29097,31,50),(0xa41b0,32,36),(0x2404f,32,54),(0x30979,32,55),(0x1f61b,33,44),(0x26663,33,45),(0xc215e,33,49),(48066,33,55),(0x12c8bd,35,54),(34535,35,55),(0xfd21a,36,50),(0xed505,36,52),(0x190f2,43,52),(0x936b4,43,54),(0x55a64,43,55),(0xd3dd3,44,49),(0x1fb47,44,50),(0x4825a,45,57),(0xc85ae,47,54),(0x6d2cd,47,55),(62840,49,52),(0xc272d,49,57),(0x4e31f,50,52),(0xb5191,52,52),(0x9f2fb,52,54),(0x5ee65,52,55),(0xfc724,52,57),(0xd7570,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x37977,![2,1,3,0,-1,0,-2,0,-2,-3,0,0,4]),(26,![20,-33,-10,0,19,26,-19,-9,-12,-9,-21,40,-14]),(0x2da3c,![1,0,-3,0,3,-4,0,3,3,2,-1,0,-3]),(350,![37,-31,-18,0,-12,17,-7,40,-20,5,17,-11,18]),(374,![10,15,-6,0,5,16,-3,-2,-19,23,-40,-7,-2])]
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
theorem conclusion : AffineWireTree.Solves t4743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4743

namespace W113Vega13.C00.N4748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x33348e89bc86bb906f900,0x210101010001,[.raw 2 0x3ddddfd 31 0x13d02193b4b374b3564344b2e192c7d2b012804271e1a1e1602ac0301e119]⟩,⟨2,0x54f057426161b0fd40826,0x110201011001,[.raw 2 0x35fdd7d 25 0x13d0203040539053705360535052e021d021a021804140f13]⟩,⟨2,0xa79593a796a4950fa4f26,0x120101010001,[.raw 2 0x37dddfd 19 0x13d0205380535052e0220021806160a030f0f]⟩,⟨2,0x10ab527313635dd8e8b81c,0x110101010002,[.raw 2 0x35dddff 23 0x13d020a390a370a34052e041a021802170c161e032313]⟩,⟨2,0x1c3d0c99cbc238805ed44,0x1001012100110,[.raw 2 0x1f777d7 23 0x53c05390f2e0220021a02180216020e0f11013d020304]⟩,⟨2,0x9b10ae37c1fd59a38b5e4,0x1201010100110,[.raw 2 0x1f777d7 28 0x553755353c34232e232b02273223141a0e160a1301aa15013d020304]⟩,⟨2,0x3a68c5f9cf1d9d2fbcc5c,0x1001010101112,[.raw 2 0x1f77757 23 0xa390a370a34052e041a021802170c161e032313013d02]⟩,⟨2,0x7c52bd282854bef31ca14,0x110101010200,[.raw 2 0x35dddff 23 0x13c020a390a370a34052e041a021802170c161e032313]⟩,⟨2,0x12c5718a99e845d4228c9a,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b02193b05390f3514342331232e372c0128021d021704160614080e731b]⟩,⟨2,0x9bec61ff847624096039e,0x100101210000,[.raw 2 0x37dddff 26 0x13d012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x4c9b48704ab8ea6f65bc8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x3d66472b696f82f0ab600,0x1201001011011,[.raw 2 0x1f7dd75 10 0x1340203040137020a04]⟩,⟨2,0x341c29afc3f3374058130,0x1210010001111,[.raw 2 0x1df7f55 14 0x13b020304013d012e012b020908]⟩,⟨2,0xecdb343576077a30d5c0,0x211011001011,[.raw 2 0x3d75f75 12 0x12c02030401370134012f06]⟩,⟨2,0x55693cb1025483b643da4,0x101201010011,[.raw 2 0x377ddf5 19 0x53905370534061d0219021814030f0f013302]⟩,⟨2,0x156c3113e8cb86975a170,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1370134012f06012c020304]⟩,⟨2,0x5cf91cf4018232c37b77e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b0a22021d0218021604150f0d013d012e012b020308]⟩,⟨2,0x710ccb54030132f2b2c3e,0x110102010100,[.raw 2 0x35dfddf 25 0x13c02053905370a3605340f2e0a2c02190217061646031e15]⟩,⟨2,0x1ba7957076902f47287d0,0x100110200100,[.raw 2 0x37d7fdf 31 0x13702053d0a3a053805360a340a2f0a2e0a23041d021c04190a162803191b]⟩,⟨2,0x796806af7394d92a56c4,0x1011011200011,[.raw 2 0x1d75ff5 36 0x3a93802c5366431048d2e02c52c08291128281f281c281902fc1601fa150ca719012b02]⟩,⟨2,0x2b3778a537e5d440d54,0x1001012100011,[.raw 2 0x1f777f5 25 0x53905370a3605340f2e0a2c0219021706160a031e15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4748.length) := [(0xd56472f4f09ebbe27916a,3,38),(0x12b4afc0652331ec33396,3,41),(0x116f9f629b923b90da2e70,13,24),(0x1408323525d4c5d7668bd4,13,31),(0x329589eea1bef9a648a8dc,13,52),(0x8e30c3bb51694d17f42ce,13,57),(0x190b7d1760b259a36976de,15,57),(0xb98a0ab9f07176811e584,16,24),(0x6d45c3e06e3974ddef56e,16,59),(0x59d5905321133c48a0d4a,17,56),(0xb80e74076736da6664e94,18,26),(0x756cb9e8f55c58b49b698,18,43),(0xe345e02f877b6f8596d26,18,56),(0x11a4b523ac480d62d22f92,19,52),(0x1037f56302a3657a1cedc,21,22),(0x69f3e1ff5094760452762,21,55),(0x1c846cc039461f89cff3a0,22,22),(0x4f2c4363ba7c7a6b1face,22,46),(0x190b7d1760b259a36976de,22,51),(0x60b29e7d0042c065b2ef2,22,57),(0xceaf0988afa3b18a9e710,23,26),(0x156dc540f80585601d670,23,53),(0x11a14e82b711b0d304a968,23,56),(0xa72cbe3b9f6ff4e851968,23,58),(0x6d56af7614208a3f75d86,23,60),(0x498409b22e79075ed866,24,38),(0x19147581689250f2e82d8,24,39),(0x26675bcfc7ca4bd190d12,24,41),(0x498815a9568f1e7ceacde,25,55),(0x26f3c793fe4bb8cc9bfb78,26,46),(0x3980f11277098462650ac,26,49),(0x24b2d54d038f5a4c96908c,26,52),(0x4cbc38a87a0567a7833100,26,55),(0xb52175b440dbf724053f0,27,44),(0x7c312246d7b8d845de2a0,29,29),(0x1dacaab8191407b3766488,29,46),(0x664ef6c7786ec423dc18,31,33),(0x128e8b1919c7fed35d8ad8,31,53),(0x20ee8e59329e0df73b0106,31,56),(0x102c5c1067cac30ef100c,32,32),(0x7278cbd3a569432cde9d2,32,43),(0x7be0efa7727776e3605da,32,54),(0x32c70e6c09623e23e72b92,32,55),(0x158da4d9ee6de269a7337e,32,57),(0x1c8a2784106b601bb79dc,33,49),(0x19660bedf88d2603d6b8c0,33,57),(0x1616278eb514d55080ab2,35,40),(0x34373be7cc578e68add14,36,38),(0x2ac0ab1d759551460d984,38,43),(0x3b2a89e00482d49520c63,38,46),(0x3a36c82410647f10acd03,38,54),(0x8d40be2c092b626b73f9,38,55),(0xbb715554f5fe7780eea7,38,57),(0x4dbcdf35fd1efce0ba22,39,47),(0xd91dc66af69787de885a,39,48),(0x288061a436adf23db8f84,39,53),(0x19cf77ab28c63a7c16673,39,56),(0x46c56b065d6335d0e92c,39,60),(0x7313d9205d9d9103405f,40,43),(0x2dd002b66ff646ae49469,40,44),(0x16719f153a6f5a265e87e,40,60),(0xfaa8414537c66af81d75,40,61),(0x537c036a03ca3e29823d,41,46),(0xae6a6a30c35ea4808f75,41,55),(0x6204c8c05460616579c5,41,57),(0x32bd9a385015b22ab2b88,41,61),(0x4947dd55fd5d50262cbd3,42,46),(0x44c8c2afdf2fb6b56284a,42,48),(0x16b03a191cb5cec10dfd0,42,61),(0x3dc22c0bbaafcd4f86c13,52,52),(0x29da1ffcdd6adb52b1a35f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4748

namespace W113Vega13.C00.N4749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f6d589b1f767d4,0x1001010201110,[.raw 2 0x1f77f57 12 0x13d02013a0136012c022208]⟩,⟨2,0x13bd71207b68454,0x1001010101120,[.raw 2 0x1f7775f 8 0x13d020138020004]⟩,⟨2,0x2577b62424e52ee,0x110101010021,[.raw 2 0x35dddfd 8 0x138020004013d02]⟩,⟨2,0x383967073723694,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b02193b05390f3514342331232e372c0128021d021704160614080e731b]⟩,⟨2,0xabac392daab786,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x196670e02343b38,0x110101010200,[.raw 2 0x35dddff 21 0x13c02053d053905370534021a021706160a031411]⟩,⟨2,0x10e44f77cc557f6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x5a4d3a2a2659d8,0x1010210101100,[.raw 2 0x1df775f 19 0x13302053905370534061d0219021814030f0f]⟩,⟨2,0x6b95d6af46d0c4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x1ee38a59fcef288,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x2b253a6561ab6c,0x1211010000110,[.raw 2 0x1d77fd7 12 0x135020136012c012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4749.length) := [(0x11df3e07be986378,3,14),(0x3185ffacb2dad0c,3,17),(0xa8ed0495d698790,3,22),(0x7106dca0bf1a75c,3,26),(0x950ff980461c27c,3,32),(0x3f07d880bc521a14,3,43),(0xf7f01d3f725d5e,13,49),(0x2b84a294a040eb6,14,54),(0x32ac36b9424694,16,57),(0xd75d77ef0380da,18,43),(0x2627824695b61ba,21,57),(0x8b49a5aa644e352,22,51),(0x6dec406a6c19eee,22,55),(0x1be6c5039711b0e,22,57),(0x1250488cad9616,23,59),(0x3794683d89c0298,24,29),(0x14a56287953e31e8,24,36),(0x1237acda66cd4c,24,40),(0x12f910c99ef3966e,24,44),(0x3d5bb7cb3c3aab8,24,46),(0x27da7d82d6a03ec,24,49),(0x2e6428cb403a306,24,54),(0x8d32ec9f9308b58,24,56),(0x135933342303434,24,59),(0x138ae4d2056087e,25,49),(0x241edc9284b161c,25,57),(0x1f53e4c3283e10a,26,49),(0x3c245806c2b7d28,26,54),(0x667f69790a9a010,26,55),(0x4fe60e2952546e,27,54),(0x7ba963d4ba3f10c,28,54),(0x13f692301366c76,28,55),(0x896e68a01357170,29,44),(0xcb920e11840b34,29,54),(0x426398ba082eda,29,55),(0x71d1bf52093012,29,56),(0x6a9d79381a8784c,31,44),(0x4bffc10c7c001e6,31,49),(0x25f23f0cb8f4396,31,59),(0x28dd959fd361ada,33,49),(0x6b950871939689e,34,60),(0x2229169971d8c18,35,43),(0x6a81d71d104f9c0,35,57),(0xf090bf3437f0ddc,35,58),(0xba6523e2717a9d0,36,60),(0x4fe3193351c8f5,38,54),(0x304590a5cecec2,40,54),(0x5a4c4a2c8e8597,40,58),(0x8291d1b0eb2521,40,60),(0x24b9ad2b9e616c,43,43),(0x116abd02abb6a7ce,43,54),(0x112437b756d7a63e,43,55),(0x22c4dc86be769cc,43,58),(0x172863c5ac536852,44,44),(0x1d3d3a9ef22a852,44,54),(0xa05aae7c697869c,44,56),(0x724f8683ec0bc76,45,60),(0x59669b9f30f300e,46,47),(0x3383a3879920dfc,46,52),(0x40bb978979ed008,46,57),(0x1d8155f826c3574,46,59),(0x3689209cb66c5ce,47,51),(0x7dc1e512a469970,47,57),(0x5e0ec4709de18c2,48,48),(0xe9efc3ca72798c6,48,57),(0xa1d61b00a728ffb,49,56),(0x487e48f8533574f,49,58),(0x61d959e5d95e5f2,49,59),(0x487f447f2f02647,51,51),(0x4b70f51d2bfed9f,52,52),(0x27727d00f08cb24,52,54),(0x92741fa6af92258,52,59),(0x8b6f1a9011814ff,54,58),(0x3814eb6fdebee07,55,58),(0xbde56e9206a60a4,55,60),(0x536fb3d43f51b0a,56,56),(0x84fa0997ee14d0c,56,57),(0x4a83c3292a310ee,56,60),(0x4051ab45151b593,57,59),(0x227a9b30b5ecccf,59,59),(0xc09a4ab7ee7e279,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4749

namespace W113Vega13.C00.N4750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36ec1f7b821b1b8a3600,0x110101000120,[.raw 2 0x35ddfdf 8 0x13002013c020404]⟩,⟨2,0x2b71e5e5d8281648cb6e,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b024b3c4b3b19356431642e642c032802271e1d3c0e140d039017]⟩,⟨2,0x643d1177f27c68cc150,0x110102011100,[.raw 2 0x35dfd5f 32 0x13a02463c2d3905371936462e192c01280a231219061716150212040e01cd1b]⟩,⟨2,0x23fa9a69d46efccd462,0x110101012100,[.raw 2 0x35ddddf 6 0x13a02013c02]⟩,⟨2,0x67c56554ad0ef0bf5ba,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02143c19380536052e052c0128041612153711]⟩,⟨2,0x149e00e641ec7bbfaf9e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x162c0a56db74149bb24e,0x1001010101121,[.raw 2 0x1f7775d 19 0xa3c05390532021a021804160211140f013802]⟩,⟨2,0x468b5b98823fd5e1b0a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x13d0a7648d7aebaca556,0x101201010011,[.raw 2 0x377ddf5 27 0xa3c053a0f3905380a340a2c0a2b0a1d0219061802172317013302]⟩,⟨2,0x7c3d48558b96875e232,0x1211011000011,[.raw 2 0x1d75ff5 28 0x4b3c4b3b19356431642e642c032802271e1d3c0e140d039017012b02]⟩,⟨2,0xf7577cbed6021f308e8,0x1011010201110,[.raw 2 0x1d77f57 25 0x53c053a05380535052e0220021806160f110136012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4750.length) := [(0xad0e4316e739a2f7264,13,49),(0x2ddfa26a961940d1d03a,13,58),(0x4463334b5d60333a073e,14,56),(0x1f450f64c2d5b4903da8,14,60),(0xa112f6cefea0c1028e62,16,58),(0x4de56f3e0dee0c2dd4a6,17,60),(0x10f31817ffbe4b61c082,18,54),(0xe19a216c77fedc516c8,18,57),(0x1c15d06bc073bb00697a,20,55),(0x206c8e37ff5cf7206948,22,45),(0x51aa7679a57b7a8f60b0,22,48),(0x2b46116b044683e4a26c,22,51),(0x16c7671b88a7e96f9d8c,22,55),(0x15b1aec96da09abbcf6c,24,29),(0x7bd878dde78035a044f0,24,35),(0x836aa2061ecb1b76dde,24,40),(0xc6ccbcb0c4ea48ab8aa8,24,48),(0x2b493e5de0fa545e7f8c,24,52),(0x2b6287bc16940a733abc,24,53),(0x44f7c8b9b206288fc0d8,24,55),(0x4bcf6364c24d714dc6,24,59),(0x1efc3a351b77bcdbf32,25,40),(0xb8272040639e41ebc02,25,53),(0x1dc666a0f4394c3ef494,25,60),(0x159094af8657c9c99924,26,43),(0x88347a70550db378c40,26,53),(0xa3dfdbb85dc00c9096d2,26,60),(0x1ff4c635b37935a6d48,28,54),(0x31cf7f5c346183be8c,28,58),(0x1349b0bbd9855d7808d4,29,29),(0x2eb178df88890d2ccb42,29,44),(0x397937e2a1fa3e727fc,29,48),(0x70624e837995b336a8,29,55),(0x12dc5bfcdfc55e219670,29,57),(0x445d96e03f466a5aa2e,29,58),(0x1380f59ab3fe66280c4,31,40),(0xb7f729ca8f3fb8c1716,31,49),(0x161010756bce71df0ce4,31,53),(0x5ae0b7617fbb75f2dcf8,32,43),(0x275ab0209f87e21d02c,32,47),(0xccee7929a2584256e0a,32,51),(0x9b853f27bf82b08e470,32,60),(0x4c2e2fcb1c92792f3f8,33,55),(0x1ed972db86a1b23bd334,33,58),(0xf9ad570056f66fc57b8a,35,43),(0x63293c08cce3cb0879e0,35,56),(0x126bc1e432fc46e859538,35,60),(0x1b435a42b4235b1150c,38,56),(0x9878c37c7afe7913f8f,38,60),(0x16636ec61476cd7f230,39,54),(0x74442b5d1422dd69d66,40,50),(0x363dfbe66b9506d11c6,40,54),(0x68ea0a68efc7669cb9c,40,57),(0xaf0c2e6173832925c3f,40,58),(0x118c8b957c04f362fc0,41,58),(0x787dd2578c8b774493,42,55),(0x30606c69d9fadffc4d45,43,43),(0x9f4be6995ae82daacc0c,43,54),(0x5bdb86b94a09927d8cbb,43,59),(0x292ea8f6e40be2b7c842,44,44),(0x9768f232781eafce918e,44,56),(0x46427e1f5b2bfe046bd,45,50),(0xa17b3c6734e9c15a8421,46,47),(0x7a4efee08e79eafdff3e,46,56),(0x7efec350fb6f6c5aef06,47,47),(0xea928e8c0fe8f953d1a,47,48),(0x183b5f6aee69ebc180b1,47,54),(0x447de3af413860bf5011,47,55),(0x18e48c8bf632d9f3551bb,48,57),(0x2b64464e514bc39d993f,49,52),(0xa4be2c369a75bede41,50,56),(0x6a3598751410ddbba21f,50,60),(0x4cc6bf380119a5936a82,52,52),(0x1d3e99c8b144cecd522b,52,59),(0x1a361d2262ce29069809,53,54),(0x1a683b8ac5e04e71e322,53,57),(0x4a69f8a4fe9c316013dc,53,59),(0x817d2ef88830a1502cb7,55,57),(0x288638fd9b93e358341c,58,59),(0x50b46c27d1da1939cbd3,59,59),(0x9bd6596aba697a5bbd35,59,60)]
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
theorem conclusion : AffineWireTree.Solves t4750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4750

namespace W113Vega13.C00.N4752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,25982,0x110101010020,[.raw 2 0x35dddff 23 0x138020a390a370a34052e041a021802170c161e032313]⟩,⟨2,90269,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3bd3a,0x110101010200,[.raw 2 0x35dddff 23 0x13c020a390a370a34052e041a021802170c161e032313]⟩,⟨2,75456,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020539053705361435053419310f2e1e2c02170616020d3217]⟩,⟨2,12115,0x110012001111,[.raw 2 0x35f7f55 12 0x132020304013b0136013506]⟩,⟨2,0x1adb6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x29a22,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,65724,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013b02]⟩,⟨2,74267,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020004013b02]⟩,⟨2,10871,0x101201010011,[.raw 2 0x377ddf5 25 0x53b053905370a34052c0a24061d021a02180a031415013302]⟩,⟨2,0x1ce23,0x1001010101121,[.raw 2 0x1f7775d 23 0xa390a370a34052e041a021802170c161e032313013802]⟩,⟨2,1424,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4752.length) := [(1881,0,0),(3428,0,1),(3245,0,2),(3760,0,3),(3509,0,4),(2942,0,5),(3378,0,6),(3089,0,7),(2764,0,8),(3817,0,9),(3097,0,10),(4709,0,11),(2613,0,12),(0xbd7fc,0,56),(1381,1,1),(4363,1,2),(3608,1,3),(3539,1,4),(3384,1,5),(2814,1,6),(2805,1,7),(3204,1,8),(3037,1,9),(3687,1,10),(3389,1,11),(4059,1,12),(1467,2,2),(3396,2,3),(2946,2,4),(3828,2,5),(3219,2,6),(4038,2,7),(3532,2,8),(3782,2,9),(2220,2,10),(2190,2,11),(2948,2,12),(0x56255,3,3),(3453,3,4),(3880,3,5),(2506,3,6),(3514,3,7),(2655,3,8),(3533,3,9),(2477,3,10),(2953,3,11),(4604,3,12),(0x21cc7e,3,22),(0x915e1,3,29),(0x277b92,3,34),(0x99cb7,3,43),(0x20b814,3,47),(0x111712,3,57),(1449,4,4),(3236,4,5),(3765,4,6),(3440,4,7),(3372,4,8),(4040,4,9),(3354,4,10),(3258,4,11),(2630,4,12),(1331,5,5),(3888,5,6),(3310,5,7),(2950,5,8),(3210,5,9),(3859,5,10),(3933,5,11),(3082,5,12),(1643,6,6),(3009,6,7),(3448,6,8),(2943,6,9),(2811,6,10),(2527,6,11),(4953,6,12),(1127,7,7),(4194,7,8),(2508,7,9),(4684,7,10),(3652,7,11),(3216,7,12),(1414,8,8),(2634,8,9),(4233,8,10),(3283,8,11),(4410,8,12),(1520,9,9),(2888,9,10),(4664,9,11),(3966,9,12),(1773,10,10),(2512,10,11),(2956,10,12),(1826,11,11),(2390,11,12),(613,12,12),(0x4e5ec,14,56),(0x1cce2,22,51),(0x2c6e0,22,53),(0x9623e,22,55),(76023,24,35),(71845,24,48),(0x1f45b,24,56),(81265,26,44),(0x3bbdb,26,46),(0x576ab,26,48),(0xa9bb0,26,49),(0x6fe36,26,55),(37314,29,54),(442,29,55),(0x1ca03,33,49),(0x6cee4,33,55),(0x70dbf,35,53),(0x1919f6,35,57),(0x55bbb,36,49),(79955,36,53),(27759,40,56),(0xf8a4c,43,46),(0x3547c,43,49),(0x800ba,43,55),(0x5279b,43,59),(0x1ea01,44,54),(77567,44,56),(0x179b57,44,57),(0xaffcf,44,59),(0x1a804,44,60),(0x25381,45,57),(0x32399,46,57),(0x39072,46,60),(0x1759a1,47,55),(58759,48,50),(0xb6384,49,50),(0x4324b,49,54),(0xb276c,49,57),(0xc7162,49,58),(55197,49,59),(0x4a472,49,60),(0xda976,50,53),(20131,52,54),(72403,52,56),(0x19576,52,57),(0x25ab2,53,54),(0x8d930,53,57),(0xdffd7,54,59),(0x378c5,55,55),(16672,55,56),(0xfe501,55,57),(0x3acc2,55,59),(0x84fad,55,60),(0xe9b37,56,57),(0xc7602,56,58),(0xc07e3,56,59),(0xf7821,56,60),(0x24314,59,59),(46984,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(516,![11,-40,-24,0,17,-11,20,31,-1,3,7,15,-17]),(77901,![2,1,-1,0,2,0,0,-1,-2,-1,-4,4,1]),(93,![19,12,-13,0,24,3,-4,-14,-21,-14,-39,40,13]),(250,![13,-4,37,0,-19,15,-37,-40,11,6,38,-13,7]),(36,![24,-3,-23,0,-19,2,-9,27,19,15,19,-9,-40]),(0x2881c,![1,2,2,0,-4,1,-3,0,3,0,2,-4,2]),(260,![20,18,-40,-9,-7,18,-7,19,9,31,-31,-12,-34]),(995,![12,-18,-1,2,28,26,-17,-34,19,-13,-40,-6,21]),(220,![13,22,22,7,-18,9,-40,-11,-4,13,12,1,-11]),(422,![37,-2,-33,0,14,6,-6,1,-15,27,-40,36,-23]),(1266,![6,-10,-24,-17,-9,-5,-8,37,12,2,40,5,-28]),(1079,![11,-5,-4,-31,5,10,-23,20,-18,-2,-4,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t4752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4752

namespace W113Vega13.C00.N4753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb952ddbd65ad4d501e10,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x69bb5b7b42bb7b22cd34,0x110101010020,[.raw 2 0x35dddff 19 0x138020a3c05390532021a021804160211140f]⟩,⟨2,0x21e22b4ce2f1869afa1a6,0x110101000120,[.raw 2 0x35ddfdf 8 0x13002013c020404]⟩,⟨2,0x347d77399c635768dbd90,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b021e3c193805360a350a31052e0f2c0128160e4b13]⟩,⟨2,0x215d5f7e4806221ed790,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02143c19380536052e052c0128041612153711]⟩,⟨2,0x19103305e816f21e033e6,0x110102011100,[.raw 2 0x35dfd5f 30 0x13a02503c0a3b3739053714360532462e0a2c022818191815060e01d719]⟩,⟨2,0x791b5c36c306961de3b8,0x110101012100,[.raw 2 0x35ddddf 6 0x13a02013c02]⟩,⟨2,0x14d11184cb1d00a8258dc,0x101201010011,[.raw 2 0x377ddf5 25 0x53c053b053905370f34052b041f0a1d021904181e15013302]⟩,⟨2,0xd814db0d2fb0f203f30e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x999b388e732b5916ad6e,0x1010210101100,[.raw 2 0x1df775f 25 0x13302053c053b053905370f34052b041f0a1d021904181e15]⟩,⟨2,0x4951c9e6b637440b742c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013b02]⟩,⟨2,0xcc2df3fa05a5e033f9b0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020004013b02]⟩,⟨2,0x36f7480e7cb25fb74d02,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013b020c04]⟩,⟨2,0x6964cae40c9e47e0a3ec,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020c04013202]⟩,⟨2,0x87c41a18876924ad2668,0x1001010111021,[.raw 2 0x1f7757d 8 0x13c020404013002]⟩,⟨2,0x1ac696206b137378669fe,0x1001010101121,[.raw 2 0x1f7775d 19 0xa3c05390532021a021804160211140f013802]⟩,⟨2,0x35210c0f1e9474bed592,0x1110010200111,[.raw 2 0x15f7fd5 31 0x53c05371e3619350f3432320a31052b0a2346220a160610040f411b013b02]⟩,⟨2,0x9e0e43c1b1a73ca0ca8a,0x1011011200011,[.raw 2 0x1d75ff5 21 0x143c19380536052e052c0128041612153711012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4753.length) := [(0xc31f88ee182fbd9e56d8,13,44),(0x10d30a92c383561c4fdfa,13,49),(0x845ad44bf95eceb59462,14,53),(0x3c28e950892c8f9814132,14,56),(0x14b6be7864024d3e896ea,14,60),(0x603e309e3ffaa6ff19ac,16,43),(0x1781a12ac9dc80b85816c,16,57),(0x39493e08bfd3bb7b9dd1c,16,58),(0x1d00565d21fdd1412acee,17,47),(0x28310dbaedbde4fcedea0,17,60),(0xc0f4cbc98c497fc2476e,20,55),(0x69f16356c8aa469f15fe,21,60),(0x54a4c06a57cc4f7fb16e,22,45),(0x5cefcaad14b9afb9c71b8,22,48),(0xb292ef8f0f25dc44769c,22,51),(0x18c872a77e955877ddb2e,22,53),(0x1569195fa6d61e0abe05e,23,56),(0x74ae9b51778319db24ec,24,29),(0x53c5ae43d9091e3d1e070,24,35),(0x57efa68991cf1deb93fe,24,40),(0x83c76615315be259da036,24,48),(0x9224540d55226ab7c59c,24,53),(0x139eea57970a55319851e,25,43),(0x248e48ace1b858358af0,25,49),(0x2243b63e27f36e7a76512,25,56),(0x2c9d923763ff811cd2dfe,25,59),(0x3c509168b94e0f0c572b6,25,60),(0x1d4b38be8391cb4eaf60,26,40),(0x5e6bc6ac7be560b068a88,26,49),(0x3169eab1683d78624ae5e,26,53),(0x58f8288b832f5d8137622,26,55),(0xa961a3772c41b34cd3c,26,56),(0xf5f36fd7e9f6567db31ba,26,60),(0xf143f95dbdad5de01e64,29,29),(0x7c72c2770f2f2eaf129c2,29,44),(0x298ef5142c4e49c5ed3b4,29,54),(0x22b97bf94c540c1ecc972,29,57),(0x1fdff3018811bca366222,29,59),(0x1eb6fcfec88c4dbbc55ec,30,58),(0x46e2c19038f860abdb46c,31,44),(0x26f0d42f0022a54e77d72,31,49),(0x1cfd7796e8f94ef85f3b4,31,53),(0x6651c7a95d7c296fe2482,32,43),(0x3bbd1b4b443fb2017c92,32,56),(0xa17f736ecbd368d0c81a,32,58),(0xa3decfd2a9a0b715cf990,32,60),(0x208d01687959d958fbce,36,40),(0x1fe8c0eb090dc39b0c78,38,56),(0x33b013f5300a68c24d88,39,47),(0x5c4a4f392aeba91c5a7c,40,50),(0x164c961f0e3278b22719,40,54),(0x2e03c1b5cdfda9712277,40,56),(0x3f1e9ebf2f142025485f,40,57),(0x10c9d2152b31c9371571,40,58),(0x25a3b6a9c9289c092524,42,55),(0x84750c3999d0f34b36888,43,43),(0x42df01436cca6e297a61d,43,52),(0x507017bfa09e247b12626,47,55),(0x14a1607946acce09c43b0a,48,57),(0x5f94b5db1187ae0b211e2,49,49),(0x185c433e3adc56a82cca2,49,50),(0xc5f0b35852552c4e0d90,49,52),(0x23515b48102560c9ec33e,50,53),(0x552d1b02e65b00d094770,51,51),(0x8b2fb1334940591cbeb65,52,52),(0x6f3163e584e55d30b82d6,53,57),(0x154f076943b44510ab0d2,54,54),(0x2df31c01b8819c114473e,54,55),(0x1a4ec9b9a8772bd68859b,54,56),(0x531600979d29cca687943,54,59),(0x1cd26afb2ebfe5c4a4883,54,60),(0x31dbc30aab4134e06e780,55,57),(0x2343d84d5c69d2b6cf3c4,56,58),(0x52247c1022cb838e55741,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4753

namespace W113Vega13.C00.N4756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1a6f5904760a55bbf6ccdc,0x1001010100120,[.raw 2 0x1f777df 14 0x13c013a012d0601380203020006]⟩,⟨2,0xe75f1f8e0520ff91a45dc,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013c0136012c040308]⟩,⟨2,0xea72df83fff3d5c7ae00e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x24caa5190bff897b4def46,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b021e3a05352331052e232c01270c0e0a0d5f11]⟩,⟨2,0xe490c1810be4f35162d0c,0x1001010201110,[.raw 2 0x1f77f57 18 0x13c013a012d0203080136012c012b020a08]⟩,⟨2,0x11a160fa8d7ef343a5a6e4,0x110101010021,[.raw 2 0x35dddfd 14 0x138020004013c013a012d020308]⟩,⟨2,0xd28b92b905411ced86b3c,0x1001010110201,[.raw 2 0x1f775fd 8 0x13c020004012d02]⟩,⟨2,0xf1cb0a636945a2756f620,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x574adef879fd31d4184ec,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0203040138020004]⟩,⟨2,0x1fa173f1580c448a03a8,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013c0136012c020308]⟩,⟨2,0x5641afb6fa6d73adba9be,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x69e9a29bdfeca605d8914,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x82af15dfc25c5ac500260,0x110101020011,[.raw 2 0x35ddff5 10 0x138020004013c020304]⟩,⟨2,0x81c74791c17c08fb1644a,0x1211011000011,[.raw 2 0x1d75ff5 21 0x1e3a05352331052e232c01270c0e0a0d5f11012b02]⟩,⟨2,0x57498928442be48bd5bec,0x101201010011,[.raw 2 0x377ddf5 27 0x53a0f3905380a340a2c0a2b0a1d02190618021714032317013302]⟩,⟨2,0x9af7da6c2c93f58401fa4,0x110101210001,[.raw 2 0x35dddfd 18 0x136012c012b020a08013c013a012d020308]⟩,⟨2,0x1a89e88bd9e6906dfedcc,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0x36a26124400d5ecc92906,0x1011010200011,[.raw 2 0x1d77ff5 25 0x13a020a04053c05390534052e0a2b0620021f02170a031413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4756.length) := [(0xa0238d43a34b72a1df9d4,3,39),(0x17cdba0b17b5bebf3b3aee,3,40),(0x4186d1d61e45ae7b50f8e,3,41),(0x1865748dbfb04df5da8418,13,49),(0x168cd326871b1fd184ceae,13,52),(0x8fce1125eef21e940485c,13,57),(0xfa825b76b6022b0539fd4,14,31),(0x1a27c8a829c92baeeb5d82,14,44),(0x188a49ff20787c1280152a,14,49),(0x97348f5fed764d3fcbab0,14,53),(0x3ae7d7039210cb046a9bb2,14,58),(0x154bd6d57060f855d5710,15,24),(0x1abbbc256f7b9fbbbf1ca8,15,43),(0x1f25d96824083d0efbf06,15,47),(0x2c9054b6fa559a322fcb52,15,49),(0x173ea8c3206d4c523fe416,15,57),(0x39714328545f01686be9e,16,47),(0x19e4bf963e20be63b79dc6,16,60),(0xd3b1d8b2c28bd23d9dc28,17,56),(0x340746e555d0d5c0dc77be,19,60),(0x38cac3bec6946a8b340e,21,54),(0x40dbbbd705b3b7ade06aa,21,58),(0x26c16f4a9d619b06145b58,22,35),(0x301802b1a84161ef284fc4,22,50),(0x14065fbd282a5305542888,22,55),(0x45afe1bc4a830e7a311a2,24,40),(0x21b43b1938792c4ed3d78,24,51),(0x6af79582740e857133196,24,54),(0x9cf6a7a930cc17b460b1e,24,55),(0x16ff371a697c81b6b9e5c6,24,56),(0x202c6a850a7d3914749206,26,43),(0x351bea6fe1af1b16b2a8e6,26,58),(0x220fce5fa2345647d8be4e,27,48),(0x5db15da8cc2a2c6ae4a32,27,49),(0x83c8178133936135ee43e,27,55),(0x4204fb58c36f1f0a3876,27,57),(0x4cee8c9c5fa86c9f9dd64,28,32),(0x37858fc64b580fcd184500,28,54),(0x3eda7b18f8d1d4a394404,29,31),(0x40655af45d47b8f084cd4,29,40),(0x19d81538c709c97183e26c,29,44),(0x17e0d5eb830bb3e3044680,29,46),(0x961de84d5caa9fb84f922,29,54),(0x235bffeff16e62c7223bf4,29,56),(0x160537f2a6deccb733eb50,31,49),(0x275351812098c901316e94,31,53),(0x725a3f6a9f159c83f708a,31,57),(0xb6f4a76c909e7806ef0d4,32,32),(0xdb5cea67ec34ce6d1dbe,32,43),(0xf4f0e534ed4b264b7568e,32,51),(0xb2328dbcab7ef09fbe318,32,54),(0x54ca249383bd1c30b4ceb8,32,55),(0x17d6f61dadb3349a33998,33,40),(0x4a2a4a164e645597684ed4,33,49),(0x3ad28e4a5fb6e00d3b625,38,51),(0x37516abb0a67f01ee59f0,38,54),(0xd228dbf3fc63ac820497,38,55),(0x882ea7110541077ff16d,38,56),(0xa46c0b44cc0cb190a16b4,38,58),(0x889e17558a78809645918,39,45),(0x29165fb3c820a67cc1be8,39,60),(0xd20874f242cbb0f6e6c56,40,44),(0x47964d26b57135cfd625e,40,49),(0x1998b4708395014bbd65,40,57),(0x193d9b5697284367bdd19,40,59),(0x9a10fd669da8b472e47d8,40,60),(0x1834e5e4ed76b4837b17,41,54),(0x1eb9ab7361c608b5eface,41,60),(0xb7cbb1f778b6351108eb,42,51),(0x21a7107acc5bce819f79c,42,54),(0x5cae5e7a628b2825ae537,47,54),(0x317032500b98649537802c,51,51),(0x2b4e98ed2adbdd07ed65f3,52,52),(0x57e5983fc966b47684f457,58,60)]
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
theorem conclusion : AffineWireTree.Solves t4756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4756

namespace W113Vega13.C00.N4757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2a8f31809ef6ef85c5b8db1d644f2e27e7171,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013a0204020306]⟩,⟨2,0xae40f8923d3ff4ecf03ca8fe5fd3db50c5fe,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b0201af3c7d3a3235322e07280327780e640d04d811]⟩,⟨2,0xed49b40e1cb4598b9b534a19d00aea8afa82,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b027d3c4b3a01c8387d2e02290d283219641601b41505bc13]⟩,⟨2,0x69209261836da3bb9b3f208eea6efe73ec7,0x110101010120,[.raw 2 0x35ddddf 25 0xa3805340a320a30052f0220021d021a04181413013a020304]⟩,⟨2,0x82e3a073e0ec66b3422c72a0a36dfddb1cc5,0x110101011120,[.raw 2 0x35ddd5f 19 0x5380a2d02210220021a0218020d0f0f013a02]⟩,⟨2,0xeffc5eb053c8a4f0f6b390268975ccf6d89f,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x88216f54d038c408627cb89a2aaf8c76cdcc,0x1001010101121,[.raw 2 0x1f7775d 25 0x53a0a390537052e061a021808160212020e1e032315013802]⟩,⟨2,0x2763bf5d77d81dee40a0278714082c04de450,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x351cf33c910b6c621daa70fd8609048a9284,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0x2876bbd22053e364f25dbe4a220db2ab0ab00,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x112b6639c0a94728015b70394e57ed1640ee2,0x110101010020,[.raw 2 0x35dddff 25 0x13802053a0a390537052e061a021808160212020e1e032315]⟩,⟨2,0x1cb2f799dfde34e8e2de07a3a6ed362f3ece8,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x39c356fbb0375a4b6899f0ec1159ff13cba3e,0x1211011000011,[.raw 2 0x1d75ff5 23 0x1af3c7d3a3235322e07280327780e640d04d811012b02]⟩,⟨2,0x1512e51499142eee050555c11c26fc3ebb778,0x1001210110100,[.raw 2 0x1f775df 17 0x537052f021d02190418020e0a0d013c02]⟩,⟨2,0x1543db29bca1420a93ffe789c5a09571915c4,0x1011010201110,[.raw 2 0x1d77f57 23 0x5380535052e0220021806160a030f0f0136012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4757.length) := [(0x368803f96ee7c2463313f2261765415e9a678,2,55),(0x9bcd7591ecdc5179658053b62c25df71fd13c,2,58),(0x635471cb88da64d0fe068a3ee33370aef4e2d2,2,60),(0xb34bf6068a54deb5b3a8591aedc2ece1b1698,3,13),(0xb71b4e77cb01b810263da29ef3627bbbd1514,3,22),(0xbf3fedad6b858ee6ec0ff8ee8f22b28798460,3,29),(0xf0ae2028cb455af7ba8e057f71a0773ee6a6,3,40),(0x6697add6faca9df786bab606771be30e9c116,3,47),(0x8ec5960dd9d17fdadfb7d3355091cde82a206,9,56),(0x6dfd16574d35a038622eca25dce11418256,13,40),(0x34c59be6380879141b76b6922dfdba77bd92,13,49),(0x18fbe3df916a2bc91a25309ef52c6ac6c11e0,22,45),(0x1dc8d53d65ce3fa76e4375155f76d715985e,22,49),(0x2e50a583439cbe77a5e538ac37c3deb5dc31c,22,50),(0xa7480a9668c32777cca40824cd3c37a20708,22,51),(0x63252b8ba63e044c2aa4eda2474be48820de,22,54),(0x1017faa0b4ab71f311f7c117a48a523093bb8,22,57),(0x878216c1b841fcf4458361c6551d981f6d4a,23,53),(0x1109da95514a5665537c3c0901339ec523df5e,24,35),(0x875dfd121b3d2b12c32f39cb7a659f490871,24,40),(0x474c13a3fb4175c58dac3aea127896615897c,24,43),(0x9270f82e7cdc63342cf621227cefab330c36,24,46),(0xc6ce209e9e54f00059c30430e90132946e06a,24,47),(0x7120c84575c6db1ae90b9297b7b9d13e3e725,24,48),(0x43f5439d2bed0dede8d63864fc0572c542ed6,24,49),(0x941ba48cc424acd7725ad7fb7267be606ad37,24,52),(0x1196b20aacb65f41ef3da96ed76833d01ac317,24,53),(0x1f731cb8a17b4cbd0cb54c27e16fd77291f5,24,55),(0x83b1c785d643d44eab56f0c10903e6aedb3b,24,56),(0x1001bfd39d5f8e686e48e7a39a80e250261f46,24,58),(0x240c574281189775477e0963e08cd30f369a,26,49),(0x16fe0a11e717186001a775722e2da6a545cc4,28,56),(0x99799e83e4ef7b8e3955d5be84a0b11782f80,29,46),(0xa1d4b59844b6a33e849f0571ba570c1a4c74c,29,49),(0x84b0bf4f3262567e52277078520cf0f801f4c,29,50),(0x35f7d56c55f9bcfa93fb830c00caa9b65292,29,52),(0x82f6a992f6316415728237f7ad939d0f5cf1c,29,56),(0x38ae5737e57db9cc9c547a95db0ac5c2ce12,29,57),(0x4a6c67d90ae45b8944023e4b61e9daf33bb0e,31,47),(0x1f287884022ef41f90aa4b348fd21dee72b30,31,53),(0x30dad4903822a55cae8096db7e19183655cea,32,47),(0x481d3c23db8fa429394befedbe9615050af12,32,48),(0x103d770c56f586b4960ef5a88487b168be246,32,56),(0x86e4dc24173715acab0f15e8050004e76df26,32,60),(0x26e50c53a675d7964498f340ab5f9f51d2be,33,40),(0x4df13e95e212da4ec6dda2d790852975337ca,33,55),(0x1a467787d312a7622dd75c2b564e5e324adce,33,60),(0xfe991c3768d0c9921aac88429f0276005868,40,50),(0x279e4895ffb2cdc538eb3a90c6f02c9cdcdd,40,52),(0xe47b71f8d280a46c48649575709842d9578a8,43,47),(0x4522dfac4396f02a114f927e2923e5f0dd5d6,43,51),(0x524edca611fe9c9e5a45dac01f64565ec62a9,43,54),(0xbd015b4f1a94b56025bc9fd13fedddc5253b7,43,55),(0x3983baffe2327453cd7acff8d9b1280eedf4a,43,57),(0x24b14caa19a818cd0c12428561582d0207a6f,43,60),(0x15048bdd318409c232e8c4acd6ca14a94b06f,45,47),(0x97bba5d241ef6d3a13dc450b6267c3842f0b6,46,47),(0xef9ed5ce966d5fbd56c880031abdcf4dbddda,47,50),(0x5be88cda1d188e6c4c10092d4f3a86651bc54,47,51),(0x297b237b581e11e99c72d7043847955fa50f,47,55),(0x347c1d9a3279e9a9e518817fd619155ad98a4,47,57),(0x1ca5fb9ec41f0e6789680f362b7c6530000f49,50,53),(0x74899e23b6a49cacbcf5238a2ce619c8e9fde,50,60),(0x1ffcf43c65e47388497eb3d2f0dcb5ea58390,52,58),(0xe039cbde2d59c49f299b308d34ef820fbfacb,53,57),(0x7d0e712c4cbc5999b6a017f192a04759f27ac,53,59),(0x29b9525b81e536facf4dc965802aa54d50d6d4,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2480d6bc973644815ea21b277f8a8b5ac68,![3,-2,-5,0,-3,-40,-4,14,21,12,16,3,29]),(0x3042571f36fdcc7e6fd452744a36bf43da308,![1,2,0,2,0,1,-4,0,-2,-2,0,1,1]),(0x343bc310ab3d5c285d5c826ff13fe04c4b4,![4,-18,13,-19,-2,40,0,-16,-4,-32,5,-11,-9]),(0x3a4645933412693615e8a19090a3717bd3442,![0,1,-1,0,2,1,-1,-3,-3,-1,-2,2,4]),(0x4d335e229b2c6b5f902526e20595b2fec14,![24,-12,-27,-28,13,8,20,-6,9,31,-40,-9,-15]),(0x2c7ef9c1d500c9ed2d0334d3b9cc5ba21b2,![21,-14,40,-12,-40,-15,7,-19,34,6,-9,-7,9]),(0x1795318ba36ec226e2bc833a5ed66cec06e,![14,4,4,-12,9,36,11,-40,-34,-8,-29,-19,36]),(0x25539a558f2dddb625c42ec2fe3913dbb20,![21,-31,-40,-7,20,-17,31,4,19,22,-12,4,19]),(0x2e05806724f983ebe65d4c0e916fe1613c6,![3,-27,-2,23,2,15,9,-7,12,-36,40,-14,12])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4757

namespace W113Vega13.C00.N4758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c17993912,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x2324838f36,0x110101010120,[.raw 2 0x35ddddf 25 0xa3805340a320a30052f0220021d021a04181413013a020304]⟩,⟨2,0x2f0b88c1c,0x110101011120,[.raw 2 0x35ddd5f 19 0x5380a2d02210220021a0218020d0f0f013a02]⟩,⟨2,0x180cae4842,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x674d85ffe,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d02053b0a3a0532052f021d021a02190218020d0f13]⟩,⟨2,0xeb0b5aa92,0x210011000111,[.raw 2 0x3df5fd5 27 0x132021e3b0a3a0f3505340a310a2f052e052d0418061228092817]⟩,⟨2,0xeac134be,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b021e3a05352331052e232c01270c0e0a0d5f11]⟩,⟨2,0xb0e58ed4,0x110101010020,[.raw 2 0x35dddff 25 0x13802053a0a390537052e061a021808160212020e1e032315]⟩,⟨2,0x851711412,0x110101011020,[.raw 2 0x35ddd7f 10 0x138020304013a020204]⟩,⟨2,0x6cf260f82,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x129b9ccc40,0x1001010111021,[.raw 2 0x1f7757d 21 0x53b053a0538041a02170216020d0a030f11013002]⟩,⟨2,0x1ba7897ca,0x1001010101121,[.raw 2 0x1f7775d 25 0x53a0a390537052e061a021808160212020e1e032315013802]⟩,⟨2,0x1ba36f602,0x1001010110021,[.raw 2 0x1f775fd 23 0x53b0a3a0532052f021d021a02190218020d0f13012d02]⟩,⟨2,0x14bb50610,0x1211011000011,[.raw 2 0x1d75ff5 21 0x1e3a05352331052e232c01270c0e0a0d5f11012b02]⟩,⟨2,0x22eca5128a,0x1211010000111,[.raw 2 0x1d77fd5 10 0x135020004013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4758.length) := [(0x2dccdc0c4a,2,48),(0x3c0fe18d48c,2,51),(0x1a0fe08b808,2,53),(0x253f03befe8,2,59),(0xb602acc304,3,13),(0xac5f5c6280,3,22),(0x138161ab04,3,32),(0x3c63b9358,3,40),(0x2c0ea524182,3,47),(0x16a0ef0609e,3,59),(0x28859369a,4,49),(0x33fb0e5888,6,29),(0xd51778d90c,10,49),(0x1735e9680c,13,24),(0x2f40081e2e,13,49),(0x26b31f23f2,13,54),(0x5ce733bc9e,14,45),(0x613d1d1f52,14,47),(0xbe6bfb8e0,14,48),(0x4583c19e5e,14,53),(0x3bd0e81730,14,57),(0x7e27ca986,14,59),(0x7fbc4308c,15,24),(0x7a80def94,16,24),(0xc3dedd7a8,22,22),(0x271a7f6c5a,22,53),(0x264bbedb8a,22,59),(0x5bfe55fd90,24,29),(0x925112294,24,31),(0x1a8713ad9c,24,33),(0x55ab3b196e,24,49),(0x2f6dafef96,24,50),(0x2ce5a6900c,24,53),(0x1dbbef18b0,24,55),(0xb77e2b968,24,56),(0x370b573144,24,58),(0x25e3a72ca,24,59),(0x4836dec7da,26,52),(0xee21f4148,29,32),(0xa233fe5152,29,44),(0x6ed3185a78,29,48),(0x255be36b4e,29,49),(0x5175225a8,29,50),(0x353bdf6388,29,54),(0x59bd835a8,31,33),(0x10cc60971c,31,50),(0x29018c5260,32,46),(0x2b10c5cd40,32,49),(0x1bb2bf95dc,32,51),(0x1bafe6489c,32,54),(0x44d99f2fd6,32,56),(0x9217b0e2e0,32,59),(0x669ce0e04a,33,44),(0x660faa297a,33,48),(0x53308048c2,33,49),(0x108d2f1410,33,51),(0x9c9fa4d7b0,33,59),(0xed7ca991,40,47),(0xa4f4fbfce5,44,49),(0x1354ed8ee86,44,50),(0x579e926deb,46,47),(0x6bbeddbf56,47,51),(0xb2ce0bfe92,47,54),(0xd0008f59af,47,57),(0xa9acd092a0,47,59),(0x9e6dd7c493,49,50),(0x55d809a433,50,56),(0xb981d4c764,50,58),(0x9a5c3ab87f,52,52),(0x7b2a23fd75,52,54),(0xdbe9f1d752,52,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4758

namespace W113Vega13.C00.N4764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x7e501,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,29564,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x46984,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53803a93402c53102c52e058a2c042a11280427281f01aa1602840e500d0f8519]⟩,⟨2,0x2803e,0x1200010000111,[.raw 2 0x1ff7fd5 31 0x1390214360a2f192e052b01280e200c1d061c021a0218021404120a03371b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4764.length) := [(6605,0,0),(14346,0,1),(13768,0,2),(0x493843,0,3),(13840,0,4),(14330,0,5),(13813,0,6),(13607,0,7),(12783,0,8),(13433,0,9),(13771,0,10),(13596,0,11),(13633,0,12),(0x17d50a,0,34),(0x20e1ca,0,43),(0x225885,0,49),(0x158307,0,54),(0x3c6c44,0,56),(6154,1,1),(14855,1,2),(13152,1,3),(12673,1,4),(13451,1,5),(13441,1,6),(13876,1,7),(15492,1,8),(14828,1,9),(13787,1,10),(14442,1,11),(13270,1,12),(6088,2,2),(14219,2,3),(15369,2,4),(12605,2,5),(14187,2,6),(13803,2,7),(12878,2,8),(13388,2,9),(13475,2,10),(13656,2,11),(14123,2,12),(6795,3,3),(13371,3,4),(13890,3,5),(13466,3,6),(13826,3,7),(14180,3,8),(14218,3,9),(13678,3,10),(13893,3,11),(13710,3,12),(51336,3,14),(0x39aa2,3,21),(0x67e6b,3,29),(0x928438,3,35),(67826,3,47),(0x14d39b,3,57),(6325,4,4),(14815,4,5),(12961,4,6),(13598,4,7),(14328,4,8),(14415,4,9),(13779,4,10),(13990,4,11),(13254,4,12),(6287,5,5),(13719,5,6),(14094,5,7),(14068,5,8),(14308,5,9),(13332,5,10),(13800,5,11),(14472,5,12),(6962,6,6),(13864,6,7),(14494,6,8),(13724,6,9),(13958,6,10),(13763,6,11),(13662,6,12),(0x64bee,6,54),(6832,7,7),(13585,7,8),(13431,7,9),(13910,7,10),(13629,7,11),(13730,7,12),(6028,8,8),(12381,8,9),(13869,8,10),(13063,8,11),(14133,8,12),(6522,9,9),(13904,9,10),(13531,9,11),(13365,9,12),(6872,10,10),(13835,10,11),(13808,10,12),(6877,11,11),(13347,11,12),(7129,12,12),(33230,18,43),(8428,18,47),(0x5e251,18,48),(0x29a77,18,59),(0xceff5,22,35),(0xd9f4f,22,59),(24100,23,47),(59654,23,54),(0x1e06b,23,56),(0x38dc1,24,28),(747,24,40),(91853,24,49),(96751,24,58),(0x6cfd2,25,35),(5652,25,40),(0x1a9fa,25,49),(7164,25,54),(70956,25,56),(0x393d8,25,58),(53433,26,35),(0x35962,28,43),(0x2b5c94,29,35),(0x2f2d1,29,44),(0x62963,29,49),(0x1c2aa,29,50),(39460,29,58),(0x2534b,29,59),(9962,33,40),(0x23d784,34,55),(0x2b657d,34,58),(0x569af5,35,36),(0x323f9a,35,43),(0x13c1e8,35,46),(0x2d99d,35,57),(39848,36,40),(5451,40,47),(2814,40,48),(25453,40,58),(0x13c6d9,43,55),(0xd5e8b,44,48),(47523,44,52),(0x1f5b4,44,58),(0x279c4f,45,59),(0x15100b,46,48),(0x916f4,46,49),(0x62b68,46,54),(0xcdab2,46,57),(0xb5022,46,58),(0x97949,47,57),(0x24869,48,48),(0x88e9a,48,59),(0x694ef,50,57),(52391,51,52),(0x1d4e9,51,57),(0x6d201,52,58),(177,53,57),(92751,54,57),(0x3c7a4,54,58),(0x158282,55,56),(0x5aeeb,55,57),(0x76bd3,55,58),(0xb02f1,56,57),(0x1e06cf,56,59),(0x7813c,57,57),(0xa6817,57,58),(15452,57,59),(0xeee3b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(136,![6,-40,32,-16,-34,4,-8,5,34,32,-1,15,-6]),(174,![18,-5,9,-13,33,18,-40,-14,-9,10,-2,-5,-7]),(898,![16,-12,-30,0,26,-40,-1,14,18,21,-13,5,17]),(19,![4,15,0,-1,1,-17,6,-3,-16,21,8,26,-40]),(1974,![22,-27,24,-6,-15,8,-20,-2,40,0,4,-2,-5]),(1083,![12,-10,6,13,35,13,-40,-6,-23,25,-20,4,-4]),(2712,![27,0,-17,2,13,-40,10,-4,12,17,3,17,-7])]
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
theorem conclusion : AffineWireTree.Solves t4764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4764

namespace W113Vega13.C00.N4765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x24da7943c52cd100c60,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013b0204020306]⟩,⟨2,0x1ac271b0ac8df398b9e,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x5c3292f80e7e63bc6e8,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x2f4b7abc096cf7207a4,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020130020004]⟩,⟨2,0x410a4f5069793a6bdc0,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02643b193819347d31192e01962c012804270a163c0e280d03a917]⟩,⟨2,0x2acbf93e07b0847a9a4,0x1011011200011,[.raw 2 0x1d75ff5 25 0x53b05330531052e052c0220021d0219021602150f15012b02]⟩,⟨2,0x16da0bed37e09c8ebb8,0x110101010120,[.raw 2 0x35ddddf 10 0x130020404013b020304]⟩,⟨2,0x318a73ee7178db41d3c,0x110101011120,[.raw 2 0x35ddd5f 19 0x5380a37052e052d06210220021d0f0f013b02]⟩,⟨2,0x16f3c1f68e05ff96fda,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x65c81c2f0e7b2fc368e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b020404]⟩,⟨2,0x3019b2a41ffb95554c4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xe5f05ed4c0c2916948,0x1200100111100,[.raw 2 0x1fdf55f 27 0xf390538053705340531142f052e1e2b0412041102103217012c02]⟩,⟨2,0x80058a9aed569b30ae8,0x1211011000011,[.raw 2 0x1d75ff5 29 0x643b193819347d31192e01962c012804270a163c0e280d03a917012b02]⟩,⟨2,0x4fac6a5d484639719c,0x1001010101021,[.raw 2 0x1f7777d 10 0x13b0203040130020404]⟩,⟨2,0x29681fde75654e8be56,0x1001010100021,[.raw 2 0x1f777fd 19 0x13b0205380a37052e052d06210220021d0f0f]⟩,⟨2,0x87f2e31a8e4b7cc8d92,0x1200010000111,[.raw 2 0x1ff7fd5 31 0x1390214360a2f192e052b01280e200c1d061c021a0218021404120a03371b]⟩,⟨2,0x4cdf62271118d088f4a,0x2001010100110,[.raw 2 0x3f777d7 10 0x13b0137013006013102]⟩,⟨2,0xcd14e12f769282bc42,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4765.length) := [(0x3e933f46f720eeeaa2a,0,40),(0x17d1083ed20636f74188,3,32),(0x6641a199e77788b78d4,3,53),(0x1dc4a1c14646cd1e754a,6,56),(0x67ac7ea8bc52e061de8,13,52),(0x141398acb1e09b63b75e,13,58),(0x8174fb1f54921dfae0,14,57),(0x24b6474d1378b4c09748,14,59),(0x834538958ee850eed0,15,49),(0x441b01b8b97ff22b21a,15,58),(0x7aa4e9687da95bb6ba0,18,24),(0x379a16a5171dd6ec07a,18,43),(0x4ffdbf090540e083da6,18,48),(0x16da58c053cf6ec48ec,21,56),(0x9b46abbbbc81a282ab2,21,59),(0x5d2060b175734f8f450,23,29),(0xfb96f7c720a2dc049a,23,40),(0x11ca9452bc8f454624a,23,47),(0x72b6bd3a2c35fc154a8,23,48),(0x8321bc2798e305f8426,23,53),(0x41654d62e923702c15e,23,56),(0x1dfc661c15f92a15d1c,23,57),(0x769b421c2ccdfbac81c,23,59),(0x200185846c12f615938,24,24),(0x687e10a08c6435a03a8,24,48),(0x10a33dbdb691aa30e5c0,24,57),(0x19e2976897fe23368926,24,58),(0x9e90f96b5474951b678,25,47),(0x1439ac5a7c165c9951e,25,49),(0x7a2ebdb285eda3a468e,25,52),(0x318ae045032af9ea318,26,47),(0x92b00438309c3e88902,26,49),(0x455df5df3641ef6ed90,28,54),(0xb6cbecbdbd41f166c6,29,40),(0x89301dc5e0faec7aa34,29,46),(0x64708b54894b636d424,29,55),(0x19241e6415136456d91a,31,48),(0x1b74a57ef6d9f2a054e8,31,58),(0xfa8ff9a6c62ad6b2fdc,32,43),(0x8ff4c45d3c4fd66947a,32,54),(0x8a4c402bc3f912b9d54,32,56),(0x4aa162ff7e05aabd8,33,40),(0x1e18fb84269b95930fe,33,47),(0x185769202929d6545750,33,49),(0xbd4e4740f2adc97bc48,33,54),(0xd50ec79640da9ae142c,33,59),(0x1219c449b54cc1aec23c,35,54),(0x884656f53848aab8a8,38,58),(0x1fc1ba1e1055f0aa84,39,57),(0x95728ba74a5a0e0233,39,58),(0x2aa31835820594a9d1c,40,48),(0x1d06033f51f5fae0e14,40,50),(0x6ac0739b18dfca02e,40,58),(0x13a6e3e22a872bdfb5,42,57),(0x15e6fd941a00e12cc975,43,43),(0x12e4454de0885cf7d3a8,43,47),(0x5d55aa59cc7d09ac9b0d,48,48),(0x7fea9d4dbd30acfe034,48,51),(0x6c3694cb1d6b11d120d,49,49),(0xa790c694c777768ec99,49,57),(0x2af2d7a855b356ab926,50,56),(0x279428a5dc426636f551,50,59),(0x16b3578ab9e9f7a2e17f,51,51),(0x10be5589d5cb60e61fd6,52,52),(0xc7d5d99825cb24ceda4,52,54),(0x11693130bbe3b4d77a5,52,56),(0x35db645e2420635fc5,54,54),(0x5c35e88f47624b80918,54,58),(0x148a7c223b46a19c4464,55,56),(0x49a662a90a1ec25d2f46,55,59),(0x2cbfb176ee1e192bb1a2,56,57),(0x1596c144b5495b13e500,56,58),(0x146bc879c7ba8daaf529,57,57),(0x1c1d61a71539051bd3c1,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4765

namespace W113Vega13.C00.N4766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbe8d05c063d506196,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x75c01e13f37c21ed2,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x1b80e719fe8395bd8,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020130020004]⟩,⟨2,0x42257c96d28bdb02a,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x5233ff40d550944e6,0x1011010200111,[.raw 2 0x1d77fd5 23 0x539052f052c0a22021d0218021604150f11013a020304]⟩,⟨2,0x665df2760346f427e,0x1211010000111,[.raw 2 0x1d77fd5 25 0xa390535052f052c021d021c02180216020e0f13013a020304]⟩,⟨2,0xb365bd83b9bbf3066,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x27f7b4c41e33ab5f2,0x1011010201110,[.raw 2 0x1d77f57 19 0x1e361e2f052e01270a190c163c0d013a020004]⟩,⟨2,0x3d72456e1476dd826,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53803a93402c53102c52e058a2c042911280427281f01aa1602ac0e280d0f8519]⟩,⟨2,0x36224f331f7540456,0x1210010000111,[.raw 2 0x1df7fd5 14 0x139012f012c06013a0209020306]⟩,⟨2,0x207cf1eb6f6f95e1a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1fcb6bf9e98fb7658,0x110100211100,[.raw 2 0x35dfd5f 12 0x12f012c012b06012e020004]⟩,⟨2,0x275abf66af36fc490,0x100101210001,[.raw 2 0x37dddfd 19 0x13a0200041e361e2f052e01270a190c163c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4766.length) := [(0x62771f15d67c62e60,0,40),(0x4709800003e8400396,0,56),(0x318fda7f6ab444478,3,14),(0x5479e8dc0e68d1970,3,17),(0x15886465537d5fd754,3,26),(0x133e9a2232a1b1cf60,3,32),(0x3e27cb14e6d22e500,3,38),(0x4f91fab8052f1a384e,3,52),(0x21dca71c6fcd9b0e84,4,22),(0x2034e3c48e56c0489c,6,46),(0x49d8a1eebc685a938,7,22),(0x5a3a974b034b2a998,14,36),(0xf83481b25fac0cae0,14,46),(0x139acdd046e2c9476a,14,57),(0x4ca68d133e4623f6,14,58),(0x7049786e15dbfa1e,17,57),(0x7028287b01f8db9b2,17,58),(0x565054013c463e920,18,24),(0x31b55f6c4e836b592,18,55),(0x1327130594107fdcde,18,57),(0x4072ce0e8a89b3292,18,58),(0x2117385b6dcbed8c8,20,47),(0x8bd11f62771f1b0ba,21,51),(0x8a9d3eaa9e2334490,22,25),(0x333d78ff5f9341798,22,26),(0x8ec43564c84e3c30,22,40),(0x17d4324f6961ecbfde,22,50),(0x1db66c59daae266182,22,54),(0x70b5d0d633592f8c8,22,55),(0x727c3b08e86d1ff08,24,24),(0x7a987bc893a2adc54,24,47),(0x1a51fee84fbfaf5f7a,25,52),(0x2fdca83e5e724543e,25,54),(0x1c99d6b29c8e9c4a40,26,35),(0x25c0df7178bad5764e,26,47),(0xad0c64a3c4a3d49d4,26,55),(0x33f7da78ec51e34b0,29,35),(0x126b35d02d76f8d74,29,40),(0x2f0ff2702977412c0,29,47),(0xea8784d812f728102,29,55),(0xd2ce24a65d8026aee,29,57),(0x6de4eef0739449702,31,50),(0x384efdf1966b2c0ec,32,36),(0x7dfd3fe9fa29c620a,32,45),(0x194a26de47709464a,32,46),(0x9c87ed761295ec38,32,51),(0x227e325c606115b3be,32,58),(0x2ac416ce8070f0a284,33,35),(0x3b4cedf88d0e6d79a,33,46),(0x2bdebbe0459bd7e10,33,47),(0x1ca786371869f237fa,33,49),(0x6a1c64a5e2d5d9a46,33,56),(0x217f018ce589f8064,33,57),(0x31efcb9ab7db0d9c4,35,54),(0x541ede04a809bb6,40,57),(0x1d94f7855a8dc7152,43,43),(0x1ecf52db0ec58bad9,43,47),(0x422ede1e3e6f0b2e97,43,55),(0x1a5c0389dd5a5f24,44,44),(0x3a9008d8a7e9970ec2,45,48),(0x204acdce0f4399b2,45,49),(0x2372951cd329ab4ecb,45,50),(0x1e2cc4c974abdbf59e,46,48),(0xb44529c0028c78eac,46,52),(0x293f830636f6c10fb,47,47),(0x1f9631454471551946,47,56),(0x7635faf14db70c704,48,49),(0x1595bec20376c0806e,48,51),(0x8fbbf57024f35d029,49,56),(0x2f7e3d91256dc72d6,49,57),(0x1331110b12f016310f,50,51),(0x34507658ec56882016,50,56),(0x1781c268082985b499,51,51),(0x3636368cd285d8e78,52,52),(0x173d7cf24c844f781c,52,54),(0x4f9a58fb5d9616c97,52,57),(0xc107701ca4ab4a6f,54,57),(0xa27828e6ff293dc03b,55,56),(0xd9c9dda43c13a39d8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4766

namespace W113Vega13.C00.N4770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1cae57d012bc399e0ec52,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x5c04a9921ae19c70910e,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x41ea7f594f91acdd4672,0x110101010201,[.raw 2 0x35dddfd 12 0x13a020004013c012e012b06]⟩,⟨2,0x720afffd1c31a33fbc34,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53803a93402c53102c52e058a2c042a11280427281f01aa1602840e500d0f8519]⟩,⟨2,0x1bf35d01f902df2ba6e8,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3305310a2e052c0a23041d0219021602150a001415]⟩,⟨2,0x27eb720d4f5d73a55644,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013c013a012e020008]⟩,⟨2,0x57424fc5460371519a5e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xba82f2cea8fa0c481c9c,0x1011010001211,[.raw 2 0x1d77f75 12 0x13c02013a012e012b020008]⟩,⟨2,0x9fd4e331828c58e116ea,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x3a086288ae8875d74404,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x61e163420c20d44305c6,0x1001010101210,[.raw 2 0x1f77777 12 0x13c012e012b06013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4770.length) := [(0x427bc380c8b0b1678f504,0,22),(0x3ca8b8aa3f7860522c4e,0,42),(0x18774c5c70269f69a3bd8,3,32),(0x269a3d29efbdfbc6ec08,3,40),(0x3ffe64981b51a18f2b89e,3,58),(0x2808972f9e8f06be6ce14,13,35),(0x1551819cbd5c70107270,14,22),(0x27b39d3272b61027bc3e4,15,43),(0xc96408cc17ff4dc1bbc,16,43),(0x625ebb691b4fb93aec56,17,46),(0x674f28516cf39c5382c4,18,24),(0x7be979820c0dfb85a694,18,43),(0xa4468366ba292b338e5a,18,46),(0x3207e0d133be31869a48,18,54),(0x18840e043167df1382318,18,58),(0x19f46508091e7d9cb8a9e,18,59),(0x18a840645ace072d0774,22,22),(0x8d62aa89ed8f095e362c,22,24),(0x3007663e2a3fe9fd2daa0,22,34),(0x309d2b97013d9dffcc80,22,53),(0x1517b46baadf82294917e,22,59),(0xa1e3ad24882df3834554,23,56),(0x313116c50b730a469ce2,23,58),(0x6b825cc2c10748627260,24,24),(0x2f68247a62b57f1f3d9a4,24,34),(0x6aebba4982619c6efa8,24,40),(0x1b9325a93ac40c946e06,24,60),(0x8753b73bb1d92e3e1ba0,25,29),(0x307b3b671ceb0fb85364c,25,35),(0xa8a5c573c26ea8b4e77a,25,43),(0x2dd44d06bf4b2d9c05b34,25,49),(0x221a24d49c1fe32c94326,25,56),(0xf80eecfb8ddfa3d73e8e,26,56),(0x2d03b3673030ff364218,28,51),(0x9c03bda2b55a770ed80a,28,56),(0x381b56b2f36498aa4fae,28,59),(0x1d836ee0fa9c5e6f3cee,29,40),(0x5de1f82ee49392f1e160,29,59),(0x4dc9a9fccc260d39850,31,40),(0x13c38f40899fdcdb04672,31,44),(0x2074a5ae760109a094340,31,58),(0x282e7c3cd1814a80ee20,31,59),(0x294b62f6860d6a458d840,32,35),(0x5f5dbaa6fd4b083c5a220,32,36),(0x1ae6fd36573265b22fbd0,32,46),(0x6f8346ef676011cc11de,32,57),(0x4f4254861ea128c61190c,33,35),(0x11d012ed65d4897388c5c,33,49),(0x58101f1eb989dc905d24,33,56),(0x39c4221de65e2eca5541c,34,55),(0x62c6c47d37bc7e7fb772,36,40),(0x8fef8f3e93b1ccb5d43e,36,49),(0x63a3111d0651a9bbb3c58,36,58),(0x7b4bf54e698bc0aca0b,39,44),(0x29e53d7dc712e3e7cc8c,40,43),(0x11aff3d3f556b76bce7f,40,57),(0x2616055e96b56a5cb4f3,40,60),(0x113c698d4afbf3126c2,42,60),(0x2e62528334c147791269d,43,47),(0x345801b9ef410cf68362d,43,52),(0x58a0daf77fdad5a6967b,44,44),(0x30a5db2da0f30feddf32,45,46),(0xda5682ec51b405258db5,45,58),(0x377648e1971fadc2ec98d,45,59),(0x2e6ea3b238e32fe02ea85,46,46),(0x2eedfc2de89d0f008788a,46,48),(0xc4d9d3c4f3e4272aab2f,46,54),(0xa9fdd882558ede3b4da7,46,57),(0x558cc1b341e72f3423ddc,48,48),(0x50e96c0b30f8344eb263,49,49),(0x327b18a29b0eef2f03ee,49,58),(0x1fc4c5dd7626b16f8d1e0,52,52),(0x1c18d2223e18d546339aa,52,54),(0xded2ef4cb80e93612725,52,56),(0x93807455062c26484cc1,53,60),(0xc4f8b26139db3588fa1a,54,54),(0x5a056ebd826ae9f8fa9cd,55,56),(0x3e3f355ceb16747fffed8,56,58),(0x5f28dbd22423161291069,56,59),(0x74046c9ce3b962d080f,57,57),(0x2cba173507d6f021668eb,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4770

namespace W113Vega13.C00.N4771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21b219df5201f8f531e8,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x1c289bde1a4ceb3c7cf8,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x3d12df83594b87e41e0,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53803a93402c53102c52e058a2c042a11280427281f01aa1602840e500d0f8519]⟩,⟨2,0x183f649e6b38fd0f10a0,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013c02]⟩,⟨2,0x97438140cf4b1f00d30,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1180459258804236e0fc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x42e92b4e915aa8435f0,0x1211010000111,[.raw 2 0x1d77fd5 10 0x135020004013c020304]⟩,⟨2,0x6ac3c5ba202a51c2efc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x3f1a90ebfd16ddcbb98,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x9fdbc3b79ec63d1d440,0x110102010100,[.raw 2 0x35dfddf 10 0x13a02012e0203020006]⟩,⟨2,0x4afcf4a4d6e85885ae8,0x110102011100,[.raw 2 0x35dfd5f 10 0x13a020304012e020004]⟩,⟨2,0x23ac552b62e71ace784,0x200101110000,[.raw 2 0x3fdd5ff 29 0x13c02283b19381e362834192b041f0c1d021b0c181c16021214005019]⟩,⟨2,0xcc533cceb61fa74518c,0x200101111000,[.raw 2 0x3fdd57f 10 0x13c0203040135020004]⟩,⟨2,0x14ad2701625ecee2148,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x14d89a7239fbe6e9f7c,0x100101210001,[.raw 2 0x37dddfd 19 0x13c0200041e361e2f052e01270a190c163c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4771.length) := [(0x6f18e75017c64538e7c,0,40),(0x7acfff64f85f68eae5b0,3,13),(0x9833ab90b48282e549a0,3,32),(0x2c57ec8f0c792c117c8,13,22),(0x60e50a151207ef5b9f0,13,56),(0x3f40183264ad6b4d1c4,14,56),(0x6132a108294f3939368,15,22),(0x92b23cee3f50ce9e40,18,24),(0x938a64bfd61da3887f0,18,43),(0x37cab869c09e68e0664,18,55),(0x13b2c47f4e28781e84f0,18,58),(0xd8f6858bb5f7bc089d0,18,60),(0x97802a9f8993b7ee460,19,59),(0xe8b436ece901ea01518,20,58),(0x13e1570a3d9c6161a814,21,56),(0x14506d754f89903b2818,22,22),(0xc4190a7f232c5caec68,22,26),(0x7a5458af0281be01c60,22,31),(0x10f97793358becda85d0,22,33),(0x51b126c3460d259c080,22,50),(0x17add7f0607ffc28cd70,23,29),(0xcc6f542f2ea1c974118,23,56),(0x134722cc8fad283bcbf8,24,24),(0x3c2d1be7b834313aca0,24,29),(0x4ee100af914168530,24,40),(0x2f343805d3d89c6fe458,24,43),(0x398499cf4d19a77bdb0,24,53),(0x10e583c21fff81e9480,25,35),(0x6ac31da539d5226e88,25,52),(0xdcdf213abf416d862a0,25,54),(0x93e5053f501b0fd509c0,26,35),(0x20634edb382f495cb8c8,26,47),(0x2c331fdecb84dfc52974,26,49),(0x2cdf5ad93b104b0e32c,26,52),(0x124b806d36b6c9868664,26,54),(0x415b8c449e6d2ad5a676,26,56),(0x16fdc834f25cf2c70fe4,28,56),(0xafbe87e1dc3d6c7a2f8,29,31),(0x2d95859bfa130bb30608,29,50),(0x1552a01fa948dddd1840,29,59),(0x13faef6c11477d8a3e88,31,35),(0x437e95e508689c6d8e0,31,47),(0xaaf37cb493e99aa1eb8,31,48),(0xadf6f62e32f99a941c,31,58),(0x29b4514d6b0c071b664c,31,59),(0x6713665af1e4fb3ccd88,32,36),(0x20b28295c9edb9ffce20,32,60),(0x5d5d8b22e6e6a59069e8,33,35),(0x2bc071869fc8bd47fc84,33,56),(0x1faf9fb106f07fa9dbc,34,40),(0x6c553f692d61143fab8,36,40),(0x1e18e5d961caa9183334,36,58),(0x4d10c9366345538e0518,36,59),(0x7f34ed1da44915075f,38,56),(0x3ba25ed7b2f2eb5f992,39,60),(0x55ca2855fbcf434590,40,43),(0x1c1f99f322df9f4b5e,40,54),(0x57ca7d9bccbd3b53204,43,43),(0xa576cc7818b443e25cc2,43,55),(0x320bcf7609eeab80c952,44,44),(0x3b4ea7e398cba04d3d1a,45,58),(0x3ae763e7218f12a94bb2,45,59),(0x37109d192b2c64958378,46,46),(0x167134e7bdda87a60aea,46,48),(0xbbd69319e06828b65ac,46,52),(0xeaaa07a879f50a7bf20,46,59),(0x75f2a8c9a4871809df7a,48,48),(0x17950c63573112aee974,48,50),(0x2671fc0a9548ef4b5a0c,48,59),(0x7a5800b4eb2ae33619b6,52,52),(0x136b4199ac4f1937e88,52,54),(0x16ff700683825a6e2778,54,54),(0x101bc644b373fe080d8e5,55,56),(0xb43351fea7c1daff43e,56,58),(0x54c736bdac45a8cab552,56,59),(0x209ae6f8bbb7e152608a,57,57),(0x3a70349e800882e55172,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4771

namespace W113Vega13.C00.N4774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1acae546ffb9abe6c904ea3fa,0x210010001111,[.raw 2 0x3df7f55 42 0x13d0203903b08cc3a02c53801fa3502c5344b2f05d52e01962b0e2a0b2805bc2301b41804ba120ea11b]⟩,⟨2,0x10e78f5a1be3ab4d154e88abc,0x110020001111,[.raw 2 0x35fff55 28 0x13d02193b02933a193801fa2e012a07290228141964186417048d15]⟩,⟨2,0x211489023493d02710e6141e6,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53803a93402c53102c52e058a2c042911280427281f01aa1602ac0e280d0f8519]⟩,⟨2,0x9efc4b737e5e5589607d631c,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x1e05fdbec4173a997b61c7bd4,0x110101000120,[.raw 2 0x35ddfdf 27 0x130021e3d193b0a3814370f31021a0e190217061606121e033217]⟩,⟨2,0x1151bc8a5b351a5ddd0341a4,0x110010001121,[.raw 2 0x35f7f5d 21 0x13d021e3b1e341e301e2f052e01270a190c173c11]⟩,⟨2,0x65c0edc3a4b48ea2b1aa500a,0x1201101110000,[.raw 2 0x1f5d5ff 42 0x3903b08cc3a02c53801fa3502c5344b2f05d52e01962b0e2a0b2805bc2301b41804ba120ea11b013d02]⟩,⟨2,0x231f85a366d56ac324f3ae5e,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0xdc75c1b800a20c95d2257f90,0x1001010121100,[.raw 2 0x1f7775f 10 0x13702013b0132013106]⟩,⟨2,0x492dbca5b1e0a29fdd77e80a,0x1001121110000,[.raw 2 0x1f5d5ff 28 0x193b02933a193801fa2e012a07290228141964186417048d15013d02]⟩,⟨2,0xfc670c10dbbd6cb584388a04,0x110102011100,[.raw 2 0x35dfd5f 10 0x13a020304012e020004]⟩,⟨2,0xa6c7e9f99fb63cdac6bb2070,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1208aa8aae601029a288eb2e,0x1101001010021,[.raw 2 0x177ddfd 25 0x134020f3d143b0539193305320a2e02210220041f021a1e15]⟩,⟨2,0x298fa4cbd0de8f8af991ba44,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x229e2f9b367087d700f460,0x1001012100011,[.raw 2 0x1f777f5 10 0x12e020004013a020304]⟩,⟨2,0x562e0fd13d43920bc03741c,0x1010120110,[.raw 2 0x3f777d7 10 0x13b0137013206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4774.length) := [(0x10b09a18c6ac3273ccee4db5a,0,40),(0xdab1d6a26a9d2e7149e4f7e,0,41),(0xc7c68bd1f50e2dc18f6cdd6a,0,42),(0x1d9fa1d5f036c3dfb0e2ebdec,3,38),(0xd3ad4ea1de3eb795fa4d00ae,13,61),(0x2144599ee7da9644f2c3d0654,14,54),(0x10dd0782f093461431f740b08,15,22),(0x2aed7b7524d3d8d36425fccb0,16,35),(0x856ccaed5bdb3af0b460c8ec,17,48),(0x869ac6bd2ff32735f3a3f4bc,18,34),(0x1fb9911fee2ad40780f56be64,18,35),(0xc39673d951cd92071afd5b6,18,42),(0x325eb04552e49753ba4cee4d0,18,47),(0x2c3c23edf5ae21f013f9fbbc0,18,48),(0xa11f2c396b18ee4e095da1a2,18,52),(0x1bb6acc835e176e54062a6146,18,53),(0xea8ae328caf1e62b20ec2a8c,18,58),(0x19074f131f904181948fd3bee,18,59),(0x19efc8672ddc41ba9302ef806,19,59),(0x2a230583449624cf3ebeabe54,20,58),(0x17bf796e9b5e33e6e06846cb4,21,56),(0x47103f87d812f5ffd1d532b94,21,59),(0xbaa1aaad864d6af2274eb33c,22,24),(0xa7a6be21093ab3492570430,22,38),(0xb79981eff4beb25d015cf62,22,39),(0x9cd57ff7838ded0fa979b64,22,42),(0x92ad3215883c9aee325678a6,22,43),(0x89bc9fc821ea9972bd208206,22,46),(0x164b3e521459a6f4cc587626c,22,53),(0x5697d443dbdf878feee4bd4a,22,56),(0x2c38fb0e493133b3de81912e6,23,44),(0xb97ee7f2957f7626a13edb66,23,46),(0xb771b2b51f039f98a980f1a2,23,57),(0x65ab3ed80861b2252ecde410,24,24),(0x3786eeab32d29085597550b9e,24,51),(0x1572a080386fc5dab2f6c7ca,25,40),(0x17a9bcf310a15dd0016b27534,25,57),(0x49aca6f02fd90288151802fa,25,59),(0x7dd15c37f0b89823e2573af5c,26,35),(0x5946f9ab3477d4a99218f126,26,56),(0xa289e39d70b63b60d895cc5e,26,61),(0x915b610ff858d00a8b9dd360,27,51),(0xaeb49bd7fbf8e9e5e08c5790,28,43),(0x2af44d3d53b5318ad003ed52,28,47),(0x1444cb9f6af9ba2b3d05fb90,28,58),(0x7cdcfbe40a0e4442cecdf7ec,28,59),(0xa979f8ababd25391633c9e3c,29,58),(0xd8aa0a98de21eb0b3c3fe77a,30,61),(0x61df21bbd3b2631ac268c2d6,31,44),(0x1126cbd7e6600b222ce930f2e,31,48),(0xb35f981646c9c7f77d384ed8,31,58),(0x10cbb2c8c3e0f97d14d913d88,32,45),(0x137335b301ecd42a69fb6614,32,47),(0x2db694d874287ad09fbf02eca,32,49),(0x35cae79dd3f1c58c9f2b89ff4,32,59),(0x2264195dbe351789fb9cf2678,33,35),(0x1ddf19ee63862bbf58b38e76,33,40),(0x2de8babb872cdac88714844fc,33,56),(0x22f0d99e3610b31d33abfb0,38,61),(0x1a338a9c241a35d652851743,39,48),(0x7a2e5f448467d117f2a2375d,39,58),(0x121b8d3397b65789f0fa3ada,39,61),(0x28638fbae566ff242850e30d,40,49),(0x40da32def7a9237c1b98db17,40,52),(0x17b01f03cb318301bb92ea1a,40,57),(0x10cb42a91532cb366c14b9a,40,60),(0x36e3d7acf8ece5a53f4acd0c,42,47),(0x5c7b125cf436a757494ff088,42,48),(0xdf07680e4abfa158c43eadc,42,51),(0x4ffdf35ad2b8bd1afd7cfc2,42,59),(0x8b8e933cf07d8805c20ec7644,43,43),(0x92e0bde5033fc4f4145478d18,52,52),(0x9e9ebe0724ff594e601175ef,54,54),(0x3c0fd0d6cd1202e222e34d2c0,56,60),(0xdf9272b779f8c0aeecb8d14b,58,59),(0x3d927b35136b7a891116518a4,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4774

namespace W113Vega13.C00.N4775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x46d65,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x380ad,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53803a93402c53102c52e058a2c042911280427281f01aa1602ac0e280d0f8519]⟩,⟨2,66582,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13d020304013202]⟩,⟨2,51073,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013d020304]⟩,⟨2,28985,0x110012001111,[.raw 2 0x35f7f55 8 0x132020304013d02]⟩,⟨2,0x34b31,0x1001010121100,[.raw 2 0x1f7775f 10 0x13702013b0132013106]⟩,⟨2,0x1aee7,0x112010001111,[.raw 2 0x35f7f55 8 0x136020004013d02]⟩,⟨2,7494,0x1010120110,[.raw 2 0x3f777d7 10 0x13b0137013206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4775.length) := [(2074,0,0),(4596,0,1),(5122,0,2),(4988,0,3),(4812,0,4),(5072,0,5),(4691,0,6),(5457,0,7),(5067,0,8),(5330,0,9),(4489,0,10),(4715,0,11),(4906,0,12),(0x1de40,0,22),(0x1cf55,0,40),(0x3abc81,0,43),(0xab26e,0,47),(0x2c2c91,0,51),(0x3b2fdc,0,54),(0x21a5cd,0,56),(2184,1,1),(5070,1,2),(4854,1,3),(4502,1,4),(5216,1,5),(5275,1,6),(5067,1,7),(5227,1,8),(5294,1,9),(4617,1,10),(4823,1,11),(5062,1,12),(2234,2,2),(4828,2,3),(5606,2,4),(4846,2,5),(4599,2,6),(4993,2,7),(4901,2,8),(4794,2,9),(5039,2,10),(4707,2,11),(4816,2,12),(0x62c58e,3,3),(5016,3,4),(5042,3,5),(4807,3,6),(4819,3,7),(5027,3,8),(5110,3,9),(4807,3,10),(4839,3,11),(5136,3,12),(0x285f0,3,13),(0x2b928,3,25),(0x2c51f,3,46),(0x297484,3,47),(0xc9cda,3,49),(0x105d9a,3,50),(0x311d7b,3,56),(0x3faa6,3,57),(0x2a03d6,3,58),(1826,4,4),(5252,4,5),(6043,4,6),(4835,4,7),(5243,4,8),(5040,4,9),(4853,4,10),(5023,4,11),(4892,4,12),(2356,5,5),(4541,5,6),(4736,5,7),(4702,5,8),(4857,5,9),(5030,5,10),(5237,5,11),(5086,5,12),(1707,6,6),(4846,6,7),(4562,6,8),(5255,6,9),(4664,6,10),(5312,6,11),(5497,6,12),(2077,7,7),(4745,7,8),(5035,7,9),(5050,7,10),(5726,7,11),(5553,7,12),(2346,8,8),(4822,8,9),(5021,8,10),(5234,8,11),(5057,8,12),(2193,9,9),(5403,9,10),(4687,9,11),(4410,9,12),(2269,10,10),(5004,10,11),(5263,10,12),(1929,11,11),(4123,11,12),(1995,12,12),(79000,14,43),(98270,14,54),(0x58041,18,35),(41280,18,43),(0x2194c,18,49),(0x47ec6,19,35),(21902,22,40),(0x66ef7,22,43),(12840,22,47),(43357,22,49),(0x4473a,22,50),(0x45578,22,56),(0xc0aa8,22,60),(0xf0bda,26,35),(64549,28,35),(2295,28,48),(0x268ac,28,49),(41851,28,57),(13472,32,35),(0x7daef,33,35),(0x22e67e,35,45),(0x144ad9,35,47),(0x23a23,35,49),(57767,35,52),(0xda77c,35,54),(0xcf4fa,35,57),(0x16bc96,35,59),(7564,40,48),(3282,40,50),(12571,40,57),(14966,40,58),(35887,40,59),(22726,40,60),(0xb280b,43,43),(0x153159,43,51),(0x506f6,43,54),(0xcaa0e,43,55),(0x1ada4,44,47),(0xa13c7,44,49),(0x31f22,44,51),(39543,44,57),(0x469dc,45,49),(0xe368f,46,51),(0x69d9e,46,54),(0xf998b,48,48),(0x45449,49,49),(0x5a479,49,56),(0x94aa1,49,59),(0x5748c,50,51),(0xd5b2a,50,54),(0x141d24,51,51),(0xe3c67,51,54),(0x6c373,51,55),(0x104215,52,56),(0x95993,54,54),(0x6a116,54,55),(0x11c743,55,56),(0x91cc9,56,57),(0x136e84,56,58),(77801,56,60),(0x32fa3,57,59),(0x6803b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54,![5,20,-25,3,40,-5,-15,25,-5,-24,15,-33,-33]),(572,![5,12,-8,-3,28,-14,-40,-17,-14,8,-4,24,25]),(897,![40,19,-1,6,-7,-9,24,-26,-9,-25,27,17,-4]),(645,![32,-17,-23,-40,11,20,4,-16,20,12,-1,-25,17])]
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
theorem conclusion : AffineWireTree.Solves t4775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4775

namespace W113Vega13.C00.N4776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x16a042822da6c09240a7de,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x2e3b09e8b55ddfb0085f2a,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x761d338d290ff56088494,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0132013106013702]⟩,⟨2,0x230d13069ca6090bc7cfb4,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02053c0f38143405310f2e0f2c0128041f021d08160e0e040d5019]⟩,⟨2,0xf526ae027ab6808eabdaa,0x1001010121100,[.raw 2 0x1f7775f 10 0x13702013b0132013106]⟩,⟨2,0x125d1f441df2e262d8df0,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b02048d3c4b3902f73801963101af2e122802273c1f01b41d039a1902ca1603e0151e0d10b41b]⟩,⟨2,0x80f053868dbc365b0207a,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩,⟨2,0x5e7aefd7bba4d4f9cea12,0x110102011100,[.raw 2 0x35dfd5f 10 0x13a020304012e020004]⟩,⟨2,0xe41cba24dd76bf8bdb566,0x110102010100,[.raw 2 0x35dfddf 10 0x13a02012e0203020006]⟩,⟨2,0xc680d7fe23608463adc04,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x1cb54e7f5055604879ec2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3f404ed6bcc94b1294472,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x6e417c7132ed25c55928a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x2a8f3d9bb00c5695ac250,0x110011000121,[.raw 2 0x35f5fdd 10 0x13202013b020c020306]⟩,⟨2,0x20fe0ae0bb595962dea7c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x1430323580538c7da6efe,0x1001100111020,[.raw 2 0x1f5f57f 10 0x13b020c020306013202]⟩,⟨2,0x624fb68372a4e1e60c834,0x1010120110,[.raw 2 0x3f777d7 10 0x13b0137013206013102]⟩,⟨2,0x3318a1490743ce866074,0x1110101021001,[.raw 2 0x15ddf7d 10 0x13102013b0137013206]⟩,⟨2,0xf8b7e8a58f3b804c4ade,0x1101001010021,[.raw 2 0x177ddfd 12 0x13402013b01330132020308]⟩,⟨2,0x1fe09c690e33f41c116e8,0x1001100110020,[.raw 2 0x1f5f5ff 10 0x13b020c040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4776.length) := [(0x1800063e348ffa04938af4,0,15),(0x10eecd93f8d3b6947f05a8,0,38),(0x8ccc1297f25af3030c71e,0,40),(0x126cb3140a8d341ba142df0,3,13),(0x41e6dda1fd94de50477552,13,52),(0x444f52e3eb82493bd4a1e,13,56),(0x48932a7ee0f133ecc7eac,14,14),(0xe0d97c63d15c44f7427f8,14,22),(0x3a03de5daa54bda2a09d8,14,24),(0xdfdee3e1ecc4374150694,14,27),(0x128f003ec5cdea5949adc,14,31),(0x858547a9c62efd1c4ae0,14,42),(0x20a461feaccfc7446e9724,14,48),(0x148d4fcbc3c2e0cde67c1e,14,56),(0x51f62286e7937af1192c8,17,22),(0x10a18be2f22434df9c140e,17,43),(0x36b8137f4c02acb420a9a,18,47),(0x1ca0fa8e35fdc901253a3e,18,58),(0x414facfdb1cca02db0158,21,60),(0x38f02d95c8083c2e183ec,22,22),(0x151393c892763c922ba114,22,26),(0x5845d0c121c734dbcaac0,22,33),(0x1f7dcfc239dc778ef3c0a0,22,43),(0xc4e59b314d492002558f4,22,47),(0x142b050830eb6571e5f160,24,24),(0x17c7fb1419603ec11bf57c,24,54),(0x7592a470bbb97a9b2db948,24,55),(0x3abc72db9299f88ca11b7e,24,58),(0x5a32e4467205b7dc45a8ee,24,60),(0x1db968ef42c006ae58249c,25,44),(0x1a17a6e4dada28309e3778,25,52),(0x18dda589f11bab6d9e5f52,25,56),(0x33bc7f63be3663020b766a,25,59),(0x35e79cc4dd2375533dc8c0,25,60),(0xce66cd1da9df2035c20304,26,35),(0x3bc0bc0a75a5027c309e7a,26,43),(0x115ec88a8145280ba8c5a2,26,49),(0x19052b44cba53eb66b79e,26,52),(0x1c87cc1efa24b49598e890,29,46),(0xd657421fd125ca7f08f7c,29,49),(0xb97d68ba0d16d1d47ded2,30,60),(0xcc369a6d670eb6959fcb4,31,35),(0x1cea0312cd0c9022df31a0,31,50),(0x95ed5a0508368be196b48,31,54),(0xe37fce5a114dbbdd0fea4,32,43),(0x9fad02efd8351d6c2f5ea,32,56),(0x27a8bbf6fc16a9d811c458,32,60),(0x9a7b64120293bb5b1b88,33,49),(0x2ca02e21e458dc2939c5c4,33,52),(0x679b15b8e4fe1f0497b58,33,56),(0xab697ab0237809ab999e0a,33,60),(0x3499123ccfff294d62ec8,38,60),(0x4b13c31080c9441ece12c,39,60),(0x1a7e420cbc007d2b80de,40,40),(0x180e3548e148a5935b0a2,40,56),(0x6a006cc047afab71d3599,40,59),(0x23c664c58ac2e8dac0452,41,49),(0x555c91c8dd2dd0c01f772,41,60),(0x50cad092b1a8e899ca6e2,42,58),(0x49f49a141036272df82a2,42,60),(0x4490ad784c1f9428777db0,43,43),(0x2ce8c58e276cd6f88b0070,45,46),(0x2f33c3a80f1402c8fbb7cb,49,49),(0xc553329a513eccaf108f,49,56),(0x13e830b5422f7891951084,52,52),(0xe003ff99910f4ad6343ac,54,54),(0x1fd4c1e9bb45cc8c6649d8,54,55),(0x1b537ea2e0757a582aca453,55,56),(0xa6b4abb373243516ef98c0,55,59),(0x60e0f2bd3059b669564d7,56,57),(0x390878dd7504264426a86a,56,58),(0x587cc2d5837f8e81a24457,58,59)]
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
theorem conclusion : AffineWireTree.Solves t4776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4776

namespace W113Vega13.C00.N4777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xadb02a1,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0xaaebfc6,0x110101000120,[.raw 2 0x35ddfdf 8 0x13002013a020404]⟩,⟨2,0xa417128,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b02643a01af3801af3402933101af2e03c22c042907280427461601dc0e280d09fb19]⟩,⟨2,0x94ed3e6,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053a0a330531052e052c0a23041d021904151413]⟩,⟨2,0x69b56d1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x2a4e140,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x56ae24e,0x1211011000011,[.raw 2 0x1d75ff5 36 0x643a01af3801af3402933101af2e03c22c042907280427461601dc0e280d09fb19012b02]⟩,⟨2,0x3d5a82b,0x1001010101021,[.raw 2 0x1f7777d 8 0x13a020130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4777.length) := [(0x4a523,0,0),(0x949ef,0,1),(0x94b5c,0,2),(0x94947,0,3),(0x94921,0,4),(0x94a5a,0,5),(0x94971,0,6),(0x94888,0,7),(0x94966,0,8),(0x94a72,0,9),(0x94881,0,10),(0x94913,0,11),(0x94a5a,0,12),(0x4e2a5be7,0,43),(0x4b9165fb,0,47),(0x2595e4f7,0,48),(0x8a23b282,0,51),(0xa72bb1a7,0,54),(0x42fd9f10,0,58),(0x4a66b,1,1),(0x94ac7,1,2),(0x94a18,1,3),(0x94b8e,1,4),(0x94a3c,1,5),(0x94982,1,6),(0x9468d,1,7),(0x945fe,1,8),(0x94977,1,9),(0x94777,1,10),(0x94949,1,11),(0x94b7f,1,12),(0x4a666,2,2),(0x94989,2,3),(0x949a9,2,4),(0x94a32,2,5),(0x949e1,2,6),(0x9464a,2,7),(0x94786,2,8),(0x94b76,2,9),(0x94710,2,10),(0x949a0,2,11),(0x94bbc,2,12),(0x1d1c7895,2,43),(0x15393ae1,2,54),(0x4a567,3,3),(0x94b1c,3,4),(0x947bb,3,5),(0x949b2,3,6),(0x94951,3,7),(0x947fb,3,8),(0x94ac7,3,9),(0x948ea,3,10),(0x94b3a,3,11),(0x94afd,3,12),(0x1f9ef3e,3,22),(0x2830812,3,28),(0x19177bf4f,3,35),(0x2481bd,3,40),(0x213fd69d,3,48),(0x1d8cd748,3,49),(0x34f73e7,3,52),(0x25b4d1a8,3,54),(0x7f4f56f,3,57),(0x4a60f,4,4),(0x9486d,4,5),(0x94982,4,6),(0x9480f,4,7),(0x94611,4,8),(0x94a7d,4,9),(0x947dc,4,10),(0x94acc,4,11),(0x94bdf,4,12),(0x4a70c,5,5),(0x9498d,5,6),(0x94850,5,7),(0x94a71,5,8),(0x9478e,5,9),(0x94980,5,10),(0x9463d,5,11),(0x9485b,5,12),(0x4a4b4,6,6),(0x949ff,6,7),(0x949d9,6,8),(0x949c3,6,9),(0x949b2,6,10),(0x94992,6,11),(0x94983,6,12),(0x20bd05f8,6,54),(0x2206634f,6,58),(0x4a74d,7,7),(0x94e48,7,8),(0x94832,7,9),(0x94dc3,7,10),(0x94a50,7,11),(0x94655,7,12),(0x4a7d1,8,8),(0x94812,8,9),(0x94dbf,8,10),(0x948b5,8,11),(0x9458e,8,12),(0x4a657,9,9),(0x9479c,9,10),(0x94b85,9,11),(0x94c51,9,12),(0x4a6a0,10,10),(0x94944,10,11),(0x94629,10,12),(0x4a621,11,11),(0x94aee,11,12),(0x4a6be,12,12),(0x5f59ca7,14,54),(0x8351fd,18,33),(0x4ad006,18,50),(0x6d4019,23,28),(0xde912fa,24,28),(0x5bc95c,24,40),(0x19e6fd4f,24,48),(0x65bec31,24,51),(0x61a3519,25,47),(0x627995e,25,49),(0x790d519,25,57),(0x3c6a6f6,26,47),(0xe1644a,28,33),(0x217372e3,28,36),(0xd9747,28,55),(0xf6d8859,29,35),(0x312e0cd,29,47),(0x12434a8c,29,49),(0x17ca2737,29,50),(0x39f337c,29,55),(0x1245dc5b,31,48),(0x1b288c9,31,49),(0xec4249f,32,43),(0x4804900,32,56),(0x1e7df6b,33,40),(0x9acecc6,33,47),(0x3bcbc9a,33,49),(0x3e07d3e,33,53),(0x2d5d89d,33,54),(0x385d5c6,33,56),(0x1efc372d,33,58),(0xc7b97b1,35,43),(0x2306404f,35,57),(0x386c39b7,36,49),(0x35e6b908,43,43),(0x1c35c195,43,47),(0xad7b274,43,52),(0xaa786c5,43,55),(0x5b188a1,44,49),(0x220691c,44,57),(0x51786ee3,45,48),(0x16403ce0,46,49),(0x103bb302,46,57),(0x63d5047,47,47),(0x167b921c,47,50),(0x1c7a21d8,47,52),(0x32ec41ba,47,55),(0x779176b,48,51),(0x584a25c,49,49),(0xca77518,49,52),(0x4c8c4fe,49,56),(0x55abf,50,54),(0xe29276,50,57),(0x32829fd9,50,58),(0x31b4fbe6,51,51),(0x1d3ea341,52,58),(0xce8c853,54,55),(0x6e6c7baa,55,56),(0xa9a7ac64,55,58),(0x7c53f9b,56,57),(0x1f0b1782,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe467c,![24,-29,40,-10,-32,-5,2,-6,27,36,-10,6,7]),(0x202a1,![6,22,21,10,20,-4,-2,-34,-40,18,-32,6,32]),(0x186903,![8,10,11,-17,-11,40,-2,-17,2,-16,-6,-31,-7])]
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
theorem conclusion : AffineWireTree.Solves t4777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4777

namespace W113Vega13.C00.N4783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x31836788826c33d8a9ae3c,0x110101000210,[.raw 2 0x35ddff7 29 0x130020a3d053c193b053a1e380537053401280a22041a04190e183c19]⟩,⟨2,0x18e7e2d0b1f9d855e2634c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x83e28c5d59ff131d4e99e,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13a01350131012e022b020b012c02]⟩,⟨2,0x245d8925cc182537be7fa8,0x110010001121,[.raw 2 0x35f7f5d 27 0x13d020f3a0a341e2f4b2e052d0a2b0a240621141d0a1804134117]⟩,⟨2,0x1309dbe4950d5307ed9f4,0x1101001010021,[.raw 2 0x177ddfd 19 0x134021439052b1424021d021b02170414190f]⟩,⟨2,0x32690480ea666cd85db098,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b027d3c01c83b7d347d3101c82e01fa2c0229082805271e1d320e05bc17]⟩,⟨2,0x273d21a73e9e8062865b0,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02193b323a4b3932317d2e192c012a0428281d0a191416281501e119]⟩,⟨2,0x1b2d0f4b3372bf63d8cce6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x48ec2910d1098f080ac80,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x6bcc42b5d43f3f1f96aa2,0x10010101120,[.raw 2 0x3df775f 19 0x139020a340a24011d011b0118011401120a0f]⟩,⟨2,0xfd82998c1c54553294fc,0x1101101010021,[.raw 2 0x175ddfd 19 0xa340a24011d011b0118011401120a0f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4783.length) := [(0xa4d24508d48b83d407c0b0,3,14),(0x79e50bb5488aeea1c4012,3,38),(0x1df9f67f670088c45c5ca0,3,53),(0x116a157e8acf5da2dd36f0,16,57),(0x779ddac163c12f8bb1670,17,46),(0x3b1a4a480f7a4943ba9354,18,43),(0x2ce1c0dcd3e71c27d5f034,18,50),(0x33d6fbeec07184a07c0e1a,18,56),(0xf07e8b6ae3dbff0d9e958,18,59),(0x1195183a4c6296bc0c1bf6,18,61),(0x496123d46457974bb29ab2,20,48),(0x3831472062140200fff264,20,56),(0x62eae9a0f2c88578fb9e4,21,29),(0x2bfcd6133ff9f43ce44acc,22,24),(0xf9b7a3e4e3c2520c07f96,22,61),(0xb8b305b5a6df07d8d1f3c,23,35),(0x481a02c60f1599c98827e8,23,48),(0x1bcc3843a3bc0893588828,24,29),(0x5ab611bd3a442d75e01acc,24,34),(0x87286c32952e9ce4e2ffa,24,40),(0x18739b772a4edc4b03b4e,24,47),(0x7b550a0f2d762638960f78,24,51),(0x162daa3e67cb09ad042548,25,34),(0x60064db0b0997d86d28f4,25,46),(0xd82a168876455e17f212,26,46),(0x27f7854ecdea1eb28159f8,26,57),(0x8fa94205611a9dd5cc8e8,28,36),(0x37758920fa8fb22adeddc6,28,57),(0x53fce257eda62628e3a04,29,29),(0x1c1e976e53d00efd9f43a,29,38),(0x9131dca544812b34bb20a,29,40),(0x1566e208b80affaa5bb92,29,42),(0x3c0af1a48788ea6a6b30cc,29,50),(0x2d02aca29bc07944d8ae44,29,51),(0x443d4ef49d4544bd0bbcde,29,56),(0x138ea6731eb29a26b27378,30,57),(0x665a6b06e2416c5b7b886,31,56),(0x319e8c1501052a57f914bc,32,43),(0x278c3581daa6a468e72a4a,32,45),(0x35b316b1986f2f164daf5a,32,46),(0x264d2e5e9b4916ba2174be,33,48),(0x201ef5f5b99bfd7962a4228,34,58),(0x1599c0a1258945dc7aa2bb4,35,36),(0x6729681481d308d770620e,35,43),(0x1b9a2a46bc456c30b57402,36,40),(0x1edd68c05b973e78b9a13a,36,47),(0x1077d54ec5971252c619346,36,56),(0x8b8764d13af7890c942f3,40,49),(0x8b18a1ad0538a5f19afb6,40,52),(0x662e5ed74b1f28d17c5d6,40,56),(0xd41a3fd0008d4d13c8cc5,40,57),(0x14f5383b87ec2cd3b9017,40,58),(0x3018bd8468e724a8274be,40,60),(0x4dab66f0c100d1553f825,42,48),(0x42917fdcc1eef2d11c3c8,42,58),(0x6447ede18f7134ab37af26,43,43),(0x3ed06a3fc6202df742f58f,43,46),(0x7b853b946af79cc7022f28,43,52),(0x51384c3c612afdfe8dba63,43,56),(0x7c12bfbdba968b7d29d45,44,60),(0x3c3249eb88d5475023aee9,45,59),(0x5e71935064862fd08d0402,46,50),(0x7107380dcfc945abd2e860,46,52),(0x23d5e61981c6d7c4742830,46,55),(0x56454730f43bfc8fc1e97f,46,56),(0x9277d0430eb50701892cf1,48,48),(0xd09d8ed3a3292faaed72a,48,58),(0x4135d1c87fd7bba65ff085,49,49),(0x367a8ab7c9f2badbad3ab3,49,54),(0xaa5ec0181cb88d3187627d,49,61),(0x2e17d9ca361a2659380522,51,51),(0x294d6b4aff7e9244cfb76a,51,60),(0xcb72f207a353f25b730d0c,52,52),(0x4859a2342448dc7476f13e,52,54),(0x1366ff51b41f5f8e125b92,53,58),(0x3e3b06939502b75dcb1f5a,53,60),(0x52ddadd5103243e50a1251,54,56),(0x79c804ce735505cfe29903,54,61),(0x260efa9ab0732267d43015,56,61),(0x13467a6062b2094995b951,57,57),(0x9ac1a65d2759e3ec8510bd,57,61)]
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
theorem conclusion : AffineWireTree.Solves t4783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4783

namespace W113Vega13.C00.N4784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x145cc47e7e92b8ed2a1adfc,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13b02013d012c012b020308]⟩,⟨2,0xba0b2c3e035da4fe5c1366,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13b02013d020304]⟩,⟨2,0x17ba9b7f22c0533c8fed26c,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013d020304]⟩,⟨2,0x1a8b89718704665b990742c,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013a0137012c06]⟩,⟨2,0x93f7c0bbb5646a648040a8,0x1200100111100,[.raw 2 0x1fdf55f 15 0x13a01350131012e022b020b012c02]⟩,⟨2,0xaec74836c6773114ab5b80,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d013a013606012c02]⟩,⟨2,0x9078ebf31ad4f4e1a84a4a,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a0137012c06013002]⟩,⟨2,0x8fd0ce6a18986efb517354,0x1001010111200,[.raw 2 0x1f7757f 10 0x13702013a0130012c06]⟩,⟨2,0x17e8e223efef480ea482c4a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xe4ba061fd1f42a5e920f2c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x1fad557c948d87dceea9d44,0x110210001110,[.raw 2 0x35f7f57 12 0x136022404013d013a012c06]⟩,⟨2,0xacefaf3dbfac1b410c7572,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0xbc22a131d5dba47f2129ce,0x1110010000211,[.raw 2 0x15f7ff5 23 0x13b02143d05390f380536052d052b041f021d04181913]⟩,⟨2,0x13a1519dce7a4725fb6f6e4,0x1101001010021,[.raw 2 0x177ddfd 19 0x134021439052b1424021d021b02170414190f]⟩,⟨2,0x384c640cda5bc7a99f3796,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x117eff0047cf672e73abae,0x10110101120,[.raw 2 0x3dd775f 19 0x1439052b1424021d021b02170414190f013402]⟩,⟨2,0x713bf7731d4cc816516ade,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013d013c013206]⟩,⟨2,0x48232cf91bcfacb73d0c6c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x3c3648928abea97f2a04bc,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013d013c012c022408]⟩,⟨2,0xc797061c927e1907c133f8,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13d013b0139060a3905380a2c0f2b041d021b04170a121e11]⟩,⟨2,0x530442fd9f9fc7bc8c74c6,0x101101210001,[.raw 2 0x375ddfd 25 0x13d013a022c012b08013b013a023901360131012f022e030f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4784.length) := [(0x1cb7beb75f6bc17503685c,0,40),(0x2ee856a7f6bf54e655e0cc,13,49),(0x1081b5cae0792bfce2ab654,13,54),(0x68b79b01cfa51263d7665e2,13,57),(0x3abf6d5142c96f378354c74,13,59),(0x850eef5d03a11e1df38264,14,44),(0x13ca03f6b712e5716a15a0,15,57),(0x4ec5e24d59db4ff79ce094,16,56),(0x59601dde4cb2bc89b1f67b4,16,58),(0x120a2cf9cc41a31e76cac3c,16,59),(0x87aa41be1cbe70f0316ed8,17,43),(0x151aff7f05501213b389170,17,52),(0x21af90103b15b348ef9883e,18,56),(0x18d760cc411d8f8d17b3bc8,18,58),(0x2dbdd5328978ede1332b730,19,43),(0x21ce8f908b18537a732d6d2,20,56),(0x9f7739611a2eb226143822,21,44),(0x87b7832481d9953ea811a8,21,54),(0x12c35e97d2bcba5f4e6720,22,24),(0x4e03a7ff667675d893b394,22,25),(0x7453e7ad2e3ceeec8ad27c,22,26),(0x8f2adeb664d575bc8be5f0,22,57),(0x2ecdc9e2789e88a96282dee,22,59),(0x108d048bf5cf8c8755ff80,23,29),(0x1d068a0781bcc288504706,23,40),(0x56a61cabcf48607e2a82786,24,47),(0x61722a2c8543a716d2643ec,24,60),(0xb54a98cf335c53c60f662,25,40),(0x1f92f98a7a99d778e3204f8,26,47),(0x114011d664fddba95dc8ed2,26,54),(0x23a38718f353a76715fec32,26,57),(0x12f4a21d710609cb45cb694,26,59),(0x22c12169975004124042de,27,48),(0x28c50c877323ffcc170d92,27,60),(0x7ed5b75f51fe4685c9fe82,28,43),(0x2398f3193fc2814206852c0,29,32),(0x7944b9e3f47207b86cefe,29,38),(0x61dafcd816242c99f0bb46,29,40),(0x129b1e009310431ade0fac,29,42),(0x1498bd518d9d93f5fda29e0,29,56),(0x2673eae8d60b4e31a323092,31,48),(0x1f7956b6b6508733ea498c,31,49),(0x1bd0ec4a835619037ed75ae,31,50),(0x4a6e4d84e77200b4a3816e,31,51),(0x4992f5e6ab3e080e6d933b6,31,57),(0x1e1f2cfe7d3ffdfe8674c04,31,59),(0xd0a5154bceb28a482535fc,31,60),(0x53cc149987a6867cf385d52,32,43),(0x41cd8e8461194fe2088008a,32,52),(0x6da267eb84ba38494c1066,33,49),(0x373081d6fbcb242a68ddd0e,33,57),(0x931307f0173135c6a059e6,36,38),(0x7271a0f5d61efd26e46db,38,54),(0x781f5aa94e439b880d1a5a,38,57),(0x23350206e66c26c3f6dc8e,38,60),(0xc1f7951fb7df9bd449c151,39,48),(0x61da9f5c56a235459f2521,39,56),(0xcb14fdf48d3e626907d3ab,39,57),(0x758e274d5ca33208724a9,40,49),(0x625047e795fe3a0cd1ebd5,40,56),(0x99864015c35590f3c1a8,40,57),(0x2f295fd0601ea05bea586e,40,58),(0x922382b704174500a0f0b9,41,57),(0x1fae8439325134e415c58e,41,58),(0x205b360b39bd0bff6074f3,41,59),(0x92f3bb12929642189f3e86,41,60),(0x4280f59cd230e79c791e4f,42,48),(0x190565d229c7a209f12f0dc,43,47),(0x3e687db3c97dde26630bdec,49,49),(0x15cebebd1a17e9418c359e56,52,52),(0x85c2e1f9be5154eb09ba17b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4784

namespace W113Vega13.C00.N4785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x44ca37160b9a20f862f7dc616,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x12871122362d249df470000c6,0x1001010101120,[.raw 2 0x1f7775f 25 0x13a0136012e06053c053b053905310a240221061d02191411]⟩,⟨2,0x12cd8b8640530092190d4aa40,0x1001010201110,[.raw 2 0x1f77f57 33 0x13a0136012e06553c323b373a323914380a321430052f0428201d041c0c157319]⟩,⟨2,0x1286e6568147a3c36104c5704,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32bf41d6a8e9128e218cc4e92,0x110101010021,[.raw 2 0x35dddfd 25 0x53c053b053905310a240221061d02191411013a0136012e06]⟩,⟨2,0x37a5a39d9510dd789ff06b8fa,0x1001010121100,[.raw 2 0x1f7775f 21 0x13702053c053b053905310a240221061d02191411]⟩,⟨2,0x24052aea085d29127846efdba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x13ec7de8e5e20e4f8cb6b0cb4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x5759e4cc2719096976b05050,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a3b0a350f310f2e142c021d021702160212020e2815]⟩,⟨2,0xb204c001ea06841df8ad04c2,0x10110101120,[.raw 2 0x3dd775f 27 0xa3c053a2d391e240a22061f061d021b041802170a143c17013402]⟩,⟨2,0x13d1c6341777013539a448da,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x254a96c4e79263fab870d58c8,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13b02193c05380f360a2e052d041d041c061806121e032815]⟩,⟨2,0x14954c9e89ce4140de407b9fc,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c013a013506012c020304]⟩,⟨2,0x314fdcfdfb35fb78693f1855c,0x1110010000211,[.raw 2 0x15f7ff5 19 0x13b02053c0f380533052e0a2d041d0618140f]⟩,⟨2,0x3d15690015b3d66506271c5a,0x1010010201110,[.raw 2 0x1df7f57 12 0x139020c04013c0209020006]⟩,⟨2,0x185bb1e6e74c496dba9230d06,0x1101001010021,[.raw 2 0x177ddfd 27 0x134020a3c053a2d391e240a22061f061d021b041802170a143c17]⟩,⟨2,0x168583de6049dec430eb23048,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x81b34bff91cc6f8ef8781902,0x110101210001,[.raw 2 0x35dddfd 33 0x553c323b373a323914380a321430052f0428201d041c0c157319013a0136012e06]⟩,⟨2,0x14c24ce1c695474e70006907a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53b0a22021d0218021604150f0d013c020304]⟩,⟨2,0x6d7ef6de6e98d938b9d230cc,0x100101210000,[.raw 2 0x37dddff 22 0x13c02012a01290128012701261421141a461601af11]⟩,⟨2,0x395898e5f24f264d280d9e34,0x200101111000,[.raw 2 0x3fdd57f 10 0x13c020304013b020904]⟩,⟨2,0x2f3b59dc7c32ea72cbab453c,0x101101210001,[.raw 2 0x375ddfd 12 0x13c02090200060139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4785.length) := [(0x208ad1f135a805e1eb4e13480,13,46),(0x1a3d6bc1f16cd3156586fda54,14,31),(0x7305e42bfc6cfdc2fbaa407c8,15,58),(0x6faea6cfbe88a481ff8794500,16,56),(0x3867607a315f4fa866c352dc8,16,58),(0x5300ece0da6fc3dc28d91578a,16,59),(0x425f59fd365e60c250acb647e,17,60),(0x2bf133ab00fa4179fa953664,18,49),(0x14fcd4345649de6d370ff8e7a,19,58),(0x6baa58d3fe97adcace8a6428,20,24),(0xd1f7f490dd995821617ab10a,20,46),(0x5f425504cbdfc68d43833478,21,29),(0x1143e709ee053280057f8a078,22,25),(0x2b90e4af27784e341c73e6b70,22,26),(0x63cfe5897ca864e19ce4891c2,22,59),(0x72cef361858e5b873460bdb06,23,47),(0x215e9ac0bd394570983d522a8,24,24),(0x993cf2b755f5eea577b931b2,24,40),(0x3b288403cc601acb5bd0813b0,24,46),(0x829603b0eeb67d32e5cd465c,24,47),(0x46c4d91d29e6bc1dad59153e,25,46),(0x61067c9e8097877459543752a,25,52),(0x26b49aa09c3e82ef412f1e59a,26,57),(0x4dfe806e769496de79d77de08,26,59),(0x2e69ae64e88f8b315f4f8c210,27,44),(0x317b3ffe0ed57a04922080728,27,46),(0x2f9a9967946da698e2ebb5a06,27,48),(0x2a9940ab82ab84f63b4d30552,27,57),(0x4f518b6ec1d9242fa834b32b6,28,57),(0x95da1e211ca5cc2daa6bc5202,28,60),(0x2f334ffac2dc17d9924f94b14,29,29),(0xde130f6ab0bafcc2c0231716,29,40),(0x69e5a7cc57d1f93ca92e3b498,29,48),(0x21f8c14b142c4afb79132b9c8,29,56),(0xa7d82b3eed5392f4508d5bd2,29,60),(0x9dcef7c8b435accf78672a8,31,31),(0x1dacd86ce9eaf796a8b58424,31,40),(0x469714226954352d7c8c71286,31,49),(0x21d8ef7a2010fa75c0c5cc994,31,50),(0x7a5d1355ba7402fc8ce310962,31,57),(0x2f4f7fa72e8b73572eaa82232,32,43),(0x1cf4311cde0d13411915ed202,32,54),(0x399bf9ff160d552f0a8e25fee,33,49),(0x35133dfb4f18f2cedf388f6ca,33,60),(0x2c4b69729c1d4597ee66b1230,36,38),(0x7463b5b28299e39f6746e5dc,38,46),(0xcb9cba727c096821445c466,38,48),(0x1039a1e06778177aec51dfb3,38,54),(0x56b3e73876c0ff22a07efe2c,38,60),(0x5aeacddc3c2264f65fd6e2ab,39,46),(0x10342c42491a33f555a53f3ab,39,48),(0xd33d429adc5fbb229308fc14,39,56),(0x123b1c8ee9a0a791db70eb2ff,39,57),(0x113a46aa43a94e1b5d18f156,39,60),(0x2854a7337957398220139fc83,40,44),(0x81aef3bf085cfdb5476048fa,40,54),(0x83a1dcda24d1ac05fdfa64dc,40,56),(0x9a4862a939fca48d4c623f7e,40,57),(0x153ad39c1685ccad526f14077,40,58),(0x772e0efce0b9c230f0b63f5d,40,59),(0x585c69257679c74e0d1baaa2,41,51),(0x91b960fa695394708e98315d,41,58),(0x207c23d8b472e77d3dd477ec,42,51),(0x2572eb10242dbe6a891ebedb,42,57),(0x202db95dbc7dbc4fc581de41c,43,43),(0x210f461263bad46fa44e3ccca,49,49),(0xe78aefc98643fd7bd5ec0d467,52,52),(0x15825fd2a92f837c5e5c49126,54,54),(0x14550c0aca294bd5bb99c52f8,54,56),(0x1b4881c3102e30438d59efa42,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t4785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4785

namespace W113Vega13.C00.N4786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1d0e7e18d244f8c243ee,0x110101000210,[.raw 2 0x35ddff7 10 0x13002013a0137012c06]⟩,⟨2,0xa51bfcd883aad884756,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013b020c04]⟩,⟨2,0x18267098e6eb29e8192,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013b02]⟩,⟨2,0x267d43fa6c6a54d8c420,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe23c3f0a13d6b9bc046,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x4bab2be0b6c89696f54,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb33563bf5f05fbe0760,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0xf8e5aada4a5d936c2ca,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b013a013506012c02]⟩,⟨2,0x1081fbd930413896bc60,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020c04013202]⟩,⟨2,0x6be5eeae04624091748,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a0137012c06013002]⟩,⟨2,0xaccf53d9a0b43c82cd4,0x10110101120,[.raw 2 0x3dd775f 29 0x53b018239142b012a6e240a220c1f141d0c180817141401a017013402]⟩,⟨2,0x9732ed509690ed37ea6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xd39163415462a1d7616,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0130012c06013702]⟩,⟨2,0xf579e3afbe67e1a7870,0x1101001010021,[.raw 2 0x177ddfd 29 0x13402053b018239142b012a6e240a220c1f141d0c180817141401a017]⟩,⟨2,0x1a28aa0fa713700ddd7c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13a0135012c06013b02]⟩,⟨2,0x5ab6fca423e1acd5610,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06013b02]⟩,⟨2,0xd054ce1cd7763a49eca,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x51c04b8888cc1db559c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020132020c04]⟩,⟨2,0x9b72667e2dae135490,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x233e892fdbadf661462,0x1101101010021,[.raw 2 0x175ddfd 19 0xa340a24011d011b0118011401120a0f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4786.length) := [(0xeed5bf72b33ebb326,13,40),(0x290a663dab758e3290ca,13,54),(0x1be528be8e231f158a2a,14,44),(0x14fa0c6855d34cbf48b8,14,53),(0x14c8f019181b24c9be84,14,54),(0x7966c7223d66c6f2150,15,34),(0x736bd112c3a8c25c2f46,16,57),(0x2fec5dbc4f7a86d99924,16,58),(0x5528b9cb485735af3af2,18,43),(0xc7af18c6432141027aa,18,48),(0xfe948bbeaa9bd4c0f14,18,56),(0x442202b8d97c720167b2,18,57),(0x325aceddb7a749ef5a24,18,58),(0x154b48401dfec4ab2704,18,59),(0x1060332d5bdbdd51c512,19,43),(0x2cee73aa7eba3a946356,19,57),(0x635de0a8ddff343f014,20,56),(0x2f4c4cf3da6bcbd65600,20,58),(0x1c299511fabec07cf126,21,54),(0x1f08c73618aa451733f4,22,24),(0x52f7531a6ceadd3cb90,22,29),(0xd8a02995453987df578,22,50),(0x1b5653c6ae6783a993e8,22,54),(0x40d9d713393078d0052,22,56),(0x1c098f92575a445beb80,23,49),(0x23f16af5514066310eee,23,57),(0x7ad89e70b9cd6bad483c,24,34),(0xa7b9c09bacf14d3660,24,40),(0x43e05de9f7962b35463c,24,51),(0x73e1cc73b71b02f8c72,24,57),(0x4737a421d99f77c34eb8,26,34),(0x5cde3a3e1f4c169e2e08,26,49),(0x2ce5caf42d232f8b89bc,26,57),(0x1b90e9e76edaa38270de,27,44),(0x91385ba50d55632576e,29,40),(0x1434f5bbadbc4cb97d0e,29,43),(0x477e7141115084d6e76,29,51),(0x93be5d0506f93b70036,29,56),(0x404e6320a69f038c8cf4,29,57),(0x255b6ab93d891c7a4f36,29,58),(0x485e3e0310c301fcc8aa,31,48),(0x2ddfec8dfac53d0c57bc,31,57),(0xc837d7602b136795be,31,58),(0xa99ca8f8b5f66ce2e068,32,36),(0x5227727755ab7d5b752,32,52),(0x4a14eabdc98488efab2c,32,54),(0x9409a12b8557013c3c62,34,43),(0x122707d62bdb9fda39240,34,50),(0xcf55b46dce010962c102,34,56),(0x59f6b6b20be3e9594e16,35,54),(0x16572c595ad27057441a,36,40),(0x19f32e1e634b6b4a2564e,36,56),(0x6b20db9a22e3701515e,39,58),(0x4c3e2e65be0283f13,40,40),(0x20341450ed477ad8b27,40,44),(0x45909db506b822f4272,40,57),(0x2321c89a7e488451a02,40,58),(0x496cc98c588cebc4f0b,41,58),(0x55ac078a2a7477f4ae8,42,48),(0x56efe8e9a6643bfde2d,42,58),(0x4250d0047cbfb43ac363,43,43),(0x22e720a0985fb91f0212,43,48),(0xad2105406cbd47ba5cef,44,50),(0x3196eff0aa242e1b5da,46,46),(0x1072eb17865cbcbbb96e6,46,59),(0x37b045e45fc035ea5945,47,54),(0xc228428c68eacad478da,48,48),(0x6901c6fdb512d5bb1120,49,49),(0x7481a093919bd483af0,49,54),(0x12e0359ccad1d6a5ddc6f,52,52),(0x1387226640bcfbacf5a5,53,53),(0x884d270120f666efb219,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4786

namespace W113Vega13.C00.N4788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3dcadf76522126418b6a,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x3d959d1caeb917dd286a,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x21741e4c5dcadf4614d2,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013b0137012e040008]⟩,⟨2,0x12d6e31d32351f648736,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x5c2350d56bc70e76d38,0x210101011000,[.raw 2 0x3dddd7f 12 0x13b020135012e012b040008]⟩,⟨2,0x235669ce3d0ad1148a22,0x210101011001,[.raw 2 0x3dddd7d 14 0x13b0200040135012e012b020008]⟩,⟨2,0x12346fb9a6d123aa92b6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xce20afd012ecd6886be,0x110101020011,[.raw 2 0x35ddff5 25 0xa3b05390a340a32052f1e240a22081d02190a001e15013702]⟩,⟨2,0x23f15f4ba3f2ad9cadf2,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053b053305310a2e052c0a22021d0219021604150a001417]⟩,⟨2,0x24fa683d32a0916ee286,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x14bf2bcf580633a703fe,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xdc4a377db34551e438a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0xcd26903db5707a969e0,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x410958a2e1ec97bb617a,0x200101111000,[.raw 2 0x3fdd57f 14 0x13b012e012b0200080135020004]⟩,⟨2,0xeb725ec3f7022a8dfb2,0x1211010000111,[.raw 2 0x1d77fd5 14 0x135020004013b012e012b020008]⟩,⟨2,0x2369c0cae25a0ca6c880,0x1201010100111,[.raw 2 0x1f777d5 12 0x135012e012b040008013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4788.length) := [(0x5edb9c23f1de62e4654c,0,31),(0xd6899e8229f8f79835a,0,40),(0x7a8f1658a088843de44e,13,54),(0x3c7f8fa73663c247d8aa,14,29),(0x2e1fd7d6ea7ba9d3173d8,14,36),(0x523f102bbeb387c72056,14,48),(0xa5772ba32abafc97e4c4,14,53),(0x551912fd3ba0ad127e4e,16,43),(0x80dcb36b37f626d1fe18,16,57),(0x225069012b18634e950,18,24),(0x221b142b17c13b56401a,18,29),(0x5e7edb1a3b50751206be,18,43),(0x1d2378e023223f2e4e2e,18,47),(0x9fb61c86327e2a2805e,18,48),(0x2a7aa1597a87a82487a,18,50),(0x9afbecd09c2e6ac7048c,18,53),(0x6ac5734a219c930e614c,18,56),(0x14e3968eac5cc1ffe3a2,19,59),(0x1f7794638dfad4c29124,21,46),(0x2db39d50eec25d511b64,22,22),(0x6cd1e863dafc172eec84,22,49),(0x4d20e9f5eeff6604eba4,22,50),(0x667f5fd6030970cebce,22,53),(0x376a3177e2af7dcc9bf6,22,55),(0x9331bfabf44ffe538a2c,23,34),(0x227c86aa124e75b814cc,24,24),(0x27aacfcbe59806fdd74,24,40),(0x26ca566347de8c9fa1c,24,46),(0xe1e3b0cd26118c2f4c5e,24,51),(0x9b5744a8a96ee13872d0,24,53),(0xaecc01e232c143b56710,25,36),(0x311b27ade0259ae71f6e,25,46),(0x43358c9230d6235d5964,26,34),(0x880b182e52dd7b594a0e,26,52),(0x85e71fa1a49b4c2f656,26,54),(0x441f4f9fc8c9cc66b62,29,40),(0x464155eb38b83a0984dd,29,43),(0x6ff44766a6ef4bf93bef,29,46),(0xcd8f73afd89bdd31c27,29,50),(0xac27801366701a7bd556,29,51),(0x78f9fff008b636f4d974,29,56),(0x7ac59626c8eef341c9fb,29,59),(0xa0684c4dc94c5caf10d0,31,34),(0x3a67046e889cf7b2ae5e,31,50),(0xa3a0d0a8bf8504d46a28,31,53),(0x5dcb49bf17449d3c7e4c,31,59),(0x24ef17af95186da8bd800,32,36),(0x7f36b7317767dddb546,34,40),(0x4646e216487c84c596cdc,34,55),(0x36b0b94ba91c8c7bfaf0,34,56),(0x787a96f45edc0d3e0afa,34,57),(0xd17119b44976005c481c,35,36),(0x441208a580fc3780ec8e,36,40),(0x92e54d208ff437adeb6,36,50),(0x23a9f82e189594914b6dc,36,56),(0x5987f24928dddfa7587,38,46),(0x28fdaf0144f1518042c,40,44),(0x87dc85b6de04e7b1448,42,46),(0x582d1ed9ad3211f6fc7,42,51),(0x9f204e9435e0226e606,42,56),(0xf752654cff0f074f7470,43,43),(0x6d669fb6863da8ce621f,43,57),(0xac6c59870d6ee21a73b5,44,44),(0x1e9393bb004ce2bd7ffb,46,47),(0x106ddf7c421793d4e3990,48,48),(0x399ea7dba8ba92079d91,48,56),(0x169daa164449b95c739c5,49,52),(0x2ceca4da5b28ad824096,49,53),(0x196c7f0461bd7bd2f476,49,54),(0x79abf86fc4235358e54e,52,52),(0xe8fa8cc0779a087bf48a,52,53),(0x75227d86d24112f845f,54,54),(0xdee37b8a01253fb184e1,54,55),(0x8325f5bcd4a2208857f,54,56),(0xe72fb5a20a71fb86f51,54,59),(0x1de4c94a2ee1401b071e9,56,58)]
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
theorem conclusion : AffineWireTree.Solves t4788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4788

namespace W113Vega13.C00.N4790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbac99079232bd7f1e,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x9f3fa294590d7b3a,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x593d409385e3069d6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x7458360d08c73f43c,0x110010001121,[.raw 2 0x35f7f5d 23 0x13c0205380a340a2f142e052b1424061d021802141413]⟩,⟨2,0x48810ed6ed20b4106,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x998d8f28e6107cbd4,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013b01350231012e022c030b]⟩,⟨2,0xaf7835b7b20dc45c,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x11cf992e5e7ba1e78,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3305310a2e052c0a23041d0219021602150a001415]⟩,⟨2,0x6f6cafde0657fa74,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,0x1a52bd669019bca40,0x1101001010021,[.raw 2 0x177ddfd 19 0x134021439052b1424021d021b02170414190f]⟩,⟨2,0xfddd096da8fbc778,0x201010100110,[.raw 2 0x3f777d7 10 0x13b013a012b06013102]⟩,⟨2,0x548c620a8b00bfda,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa3305310a2e052c0a23041d0219021602150a001415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4790.length) := [(0x38bdb1c17254fcf974,3,14),(0x300cdf7c29ea119340,3,32),(0xaa5b422cd7396f04c,3,60),(0x3f4c72416394aa938,14,29),(0x84d593dc19191728,16,47),(0xbaca655a241cab1c8,18,35),(0x31253129e535ea15c,18,43),(0x1e3996f556c319a2,18,47),(0x9d5a720751f607b2,18,50),(0xb931a1d9202d444ea,18,60),(0x2d3d19aea84d0d70a,20,47),(0x4fe7647e6ec60056,20,51),(0x11ede8b7e803855bc,20,56),(0xb717eae985114904,21,29),(0xd51ea5cae99d4a074,22,24),(0x5b444ab3ce4ea12c4,22,51),(0x15c1ea8c514f6d68b8,22,60),(0x1cdf6cad05a7b9b3c,23,35),(0xa5c6d4331da2ee1b8,23,48),(0x26b501fcdc7ba6dc4,24,29),(0x7c33eceacb7a704a4,24,34),(0x1612f3f3c4f45c0de,24,40),(0x318f1acf891b9b6be,24,48),(0x12828e4250d1729462,24,51),(0x1055dbf2b70c95284,24,53),(0x46e5ed8cc2babf30a,24,58),(0xbee96cef76c44e490,25,34),(0x4ba9e73b39a430a2,25,58),(0xa5ebf33c5941c4c28,26,35),(0x14c8b35eb85a313b28,28,36),(0x1a3448733f4ae44ea,29,40),(0x138d5c1d88b2f3d6,29,42),(0xa98e0a3de02783efa,29,47),(0x6a6ec1d56659f16e6,29,50),(0x1218f26c84e8ccf366,29,51),(0x1c8fec9c1ff2b0dd7a,29,56),(0x14c86986c92b2f154,29,59),(0x2441bfea7cf2a1fa2,31,56),(0xd2b03d9e3b522ab60,32,36),(0x4210ba13ea1489458,32,46),(0x9510731cdca56f754,32,57),(0x128ab05311d5ee8932,33,58),(0x357126d20b9dc454da,34,56),(0x24bc467b9923440b7e,34,59),(0x6904efaa4246580418,35,36),(0x3bbb614444c63b9f0,35,43),(0x44b4009ffc8b83ad8,35,52),(0x22683bd84dacf696c,36,40),(0x1745cfd7cc96db97c,36,42),(0x110288e39c32b2633c,36,56),(0xa7482addd622aabe,39,48),(0x1542c938aa9db8f0f,39,56),(0x5412599f7b58c84,40,47),(0x9481ec86a0a7aca9,40,56),(0xcf98f9838a322ae2,40,57),(0xc4d7100b6e02944d,42,47),(0x2356a0a83105431b3,42,48),(0x74069760f14f2f81,42,56),(0x2cabc8ebc3d2bd5394,43,43),(0xde36206a3f65b63c5,43,47),(0x1c771f49e444311544,43,52),(0x18e1510a47204cd422,43,56),(0x5c2b5367ca9ebfc1,45,49),(0x1ad1f87aa2d667aa6,45,58),(0x4bac74812df27b4a9,46,46),(0xafa308a63f1b038e8,46,50),(0x1c5059a1cf04d57a8d,46,56),(0x73e2687ec26e9aa79,47,51),(0x1803db4fee635f059e,48,48),(0x11b5e0e332ca479392,49,49),(0x448911f50393d52a3,49,57),(0x219d6c0c69687f868c,49,60),(0x64c6cc147e5160bd6,51,51),(0x2a1f6528ea33afdab2,52,52),(0x230f841af797630f00,52,58),(0x6d841961a19ea747a,54,60),(0x158599714b8944a528,57,58),(0x1aadc629c9317fa4d8,57,60),(0xea9a5a2a9a2cec966,58,58),(0x16c7a3cf012b90baf,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4790

namespace W113Vega13.C00.N4791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1fd1c4dff255f766c4,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x3b938d89b81c5a47a,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0xe9c6d935145dd4c7c,0x110012001111,[.raw 2 0x35f7f55 8 0x132020304013c02]⟩,⟨2,0x686e8d5746145269a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304013202]⟩,⟨2,0xb0b8b44ef553a59d4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xd13a31349a8bc54f4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x4fe3e84413b0a7f50,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020130020004]⟩,⟨2,0xabb03bae0ea632bfa,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x835c86bc032f07630,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06013402]⟩,⟨2,0x10450c782a90622f80,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013b01350231012e022c030b]⟩,⟨2,0x9b46c4af10c0e27a4,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053c05330531052e0a2c0a240a23021d0219041602151417]⟩,⟨2,0x9cd2541ac39a0bc1a,0x110012000111,[.raw 2 0x35f7fd5 8 0x13202013c020304]⟩,⟨2,0xc42cc67b39027b7c,0x110101211000,[.raw 2 0x35ddd7f 31 0x143c193a2d3905383231142e2d2b01281e24142308200a1d041c551b013b02]⟩,⟨2,0x14b39507eb6b918138,0x1001010200111,[.raw 2 0x1f77fd5 31 0x13b02143c193a2d3905383231142e2d2b01281e24142308200a1d041c551b]⟩,⟨2,0x426de9427de3a2172,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c020132020304]⟩,⟨2,0x47ae88b8aaed8e766,0x101101210001,[.raw 2 0x375ddfd 14 0x13c012c012b0200080139020c04]⟩,⟨2,0x49e3d9d59c6074362,0x1210101011001,[.raw 2 0x1dddd7d 10 0x13102013b013a012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4791.length) := [(0xc4d39512cbfe53e048,0,0),(0xc16149169c547f918,0,26),(0x12af87284907a6b8a20,0,59),(0x10bf009b323a1be28,3,38),(0x128c27ced8eeb9476,3,40),(0xfbb0a833544ad4fe6e,3,47),(0x4987937567cca962a4,14,36),(0x16fac3c669a74d7b4e,14,54),(0x1b6c0583f889124c82,15,57),(0x12ab9f5158a6c471f8,16,49),(0x32c76914d2855c182a,18,43),(0x2e942a795cd5937d6a,18,48),(0x18b341677001ca24a8,18,56),(0x176639679692eecdba,19,43),(0x105e2dc308262402c4,19,57),(0xa6bf3184c3c1a2692,20,57),(0x6ef8ab4d16bb68a9c,22,22),(0x2db5fe484b61405a52,22,52),(0x350bf5814a253d168,23,54),(0x63d9127ee129ab24c,23,57),(0xdc12273ef5e22bfb74,24,34),(0x49407ff66daffc737c,24,49),(0x26d297de78f3804c3e,24,51),(0x31d2a15d43604cd0a,24,53),(0x41bf9e0c9e12561cae,24,57),(0x23f598e25254379b6,25,54),(0x903c54d72cdcdac80,26,54),(0xcc54947d108693084,26,57),(0x3b7b24965a7c88f8a,29,40),(0x3433ba20cab66dbf0a,29,51),(0x5a7ff31db93d31a10,29,56),(0x15ea4cb43a81e02c2c,31,54),(0x4a9867e68a25aa4e8,32,43),(0x192792941193cf9502,33,57),(0x588cbff11914aff500,34,55),(0x5ddb8033e10a7e80dc,34,56),(0x2e146531e2054cb9f2,35,45),(0x3a8fcbb8f2a7bc5dc,35,52),(0x583299d4e13e8ab88,36,40),(0x1d5f01d16f2cc38b2b4,36,50),(0x20ce44f6f611a05b4a,36,53),(0x7903da9c065a14277a,36,55),(0x14ec576b3e44685f2fe,36,56),(0x1e7cba1f938b2fa70,38,49),(0x66cb8f58c3d98fe1,39,49),(0x3de46cd7a0e0b0fb5,40,49),(0x2f478f66303b8ee4,40,60),(0x17808434c511c1905,41,57),(0x43f4eca0615dba3e9,42,57),(0x5b479b753e661506d7,43,43),(0x1deb3b460b06a9e8f9,43,46),(0x19b1a4479419127654,43,47),(0x19ff4f5e86d56108f0,43,48),(0x2f82ecc63f11d23e4d,43,49),(0x175f70c96aefc6e53e,43,52),(0x72b1746395fca755b,43,60),(0x19fe75d5125dcd56fe,45,51),(0x732cc7abefbcb5c1a,45,56),(0x513d68809eff6702bc,45,58),(0x10a5418ce44bfeda9f,46,47),(0x22fcaeec615cf85e80,47,51),(0xaaa74e5e75f80b5edd,48,48),(0x26b362c784d489a406,49,49),(0x14e237e93edb7fc36c,49,52),(0x29c0a8c654fa7015b3,49,54),(0x11a26492b81dec4075,49,57),(0xb092cf6b143ad7892c,50,54),(0x12c2f7a74eb054c1da,51,60),(0xfb4e07e516d3d99a9c,52,52),(0x1b8aba9a7a139132f4,52,55),(0x6ae26910c9b72bd48,52,56),(0xd413de33aa18a357ac,54,55),(0xe9c51741206caab6be,56,58),(0x1d1882641ae0789fbc,58,58),(0x7ff3ff194c0f49c338,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4791

namespace W113Vega13.C00.N4793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x50f66,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0x2b410,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201350131012e012c0200020b]⟩,⟨2,39301,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,42058,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,61068,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x2610c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,12576,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013a02]⟩,⟨2,71004,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13a0139012f012e0203020b013202]⟩,⟨2,88912,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020004013a02]⟩,⟨2,433,0x2101111000,[.raw 2 0x3fdd57f 8 0x13a020135020004]⟩,⟨2,19941,0x1201111000,[.raw 2 0x3f7d57f 10 0x13a0201350224020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4793.length) := [(2299,0,0),(1449,0,1),(2526,0,2),(1766,0,3),(2152,0,4),(3333,0,5),(794,0,6),(3391,0,7),(3469,0,8),(2890,0,9),(3946,0,10),(2208,0,11),(1063,0,12),(0xb4460,0,34),(0x135625,0,51),(0x133d70,0,53),(1795,1,1),(2399,1,2),(3001,1,3),(2877,1,4),(2196,1,5),(3339,1,6),(2150,1,7),(1561,1,8),(2168,1,9),(1641,1,10),(2771,1,11),(3524,1,12),(1694,2,2),(2347,2,3),(2218,2,4),(2363,2,5),(2636,2,6),(2045,2,7),(2646,2,8),(2443,2,9),(1956,2,10),(2920,2,11),(2923,2,12),(1518,3,3),(2928,3,4),(2655,3,5),(2720,3,6),(2348,3,7),(2089,3,8),(2241,3,9),(1972,3,10),(2498,3,11),(3060,3,12),(0x40110,3,25),(0xb8297,3,29),(0x85b03,3,35),(0x110a45,3,36),(0xb598b,3,58),(1466,4,4),(2778,4,5),(2445,4,6),(2573,4,7),(2195,4,8),(2324,4,9),(2318,4,10),(2418,4,11),(2721,4,12),(1585,5,5),(1398,5,6),(2820,5,7),(2760,5,8),(2452,5,9),(2893,5,10),(2472,5,11),(2130,5,12),(2323,6,6),(1879,6,7),(1876,6,8),(2568,6,9),(1612,6,10),(2767,6,11),(3583,6,12),(1547,7,7),(2873,7,8),(2742,7,9),(3425,7,10),(2269,7,11),(1766,7,12),(1755,8,8),(2874,8,9),(3433,8,10),(2281,8,11),(1569,8,12),(1410,9,9),(3058,9,10),(2410,9,11),(2084,9,12),(2084,10,10),(1930,10,11),(1035,10,12),(1355,11,11),(2985,11,12),(1980,12,12),(0x1196ab,12,54),(0x26078,15,54),(79979,22,34),(0x25d8e,22,36),(0x2115a,22,43),(0x1e9d8,22,47),(34060,22,53),(0x194aa,22,54),(0x4f514,22,55),(0x4879f,24,49),(0x1d224,26,49),(32327,26,54),(0x23a47,28,36),(0x1e980,29,35),(3921,29,40),(0x5401f,29,43),(70675,29,49),(0x23dab,29,51),(68047,31,54),(81533,33,54),(0xdca84,34,43),(0x28723,34,47),(0x15e511,34,50),(0x107a28,34,51),(0x3126f3,34,55),(0x2e27bd,34,56),(0xa869c3,35,36),(0x468b2,35,45),(0x3db152,35,52),(0x2cd720,35,54),(0x19198d,35,58),(31885,36,40),(0xf3c8c,36,43),(0x3821d1,36,49),(0x2a61ca,36,51),(0x12ebe5,36,56),(36490,40,47),(6804,40,48),(39145,43,44),(32382,43,45),(0x64eed,43,46),(0x618cf,43,48),(98516,43,51),(0x3eabf,43,54),(0x83180,43,57),(0x42d29,43,58),(55975,44,47),(0x29ad8,45,48),(0x4222e,46,47),(0x4f83f,46,56),(0xb66a2,47,51),(0x7d5a3,48,48),(10972,48,49),(0xda582,48,50),(0xad071,48,51),(0x3becf,49,50),(0x6b354,49,52),(0xbc495,49,54),(0xd67b0,49,56),(0xad3a8,50,54),(31077,51,51),(0xef848,51,54),(0x1cd8e,53,56),(0x64c83,54,55),(0x43171,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20915,![3,-3,4,-2,-2,-2,-2,1,3,2,-2,1,1]),(680,![36,-15,-27,-2,9,21,-38,27,14,6,40,-17,-36]),(1264,![19,14,14,6,8,23,-40,-3,-21,-17,-22,14,16]),(763,![38,8,-17,13,13,-40,11,-5,-15,2,18,38,9]),(420,![40,-33,20,-24,-21,6,-24,6,30,11,22,1,-26]),(0x2012d,![2,0,0,0,2,-1,-4,1,-2,1,0,1,3]),(2107,![25,26,-12,-27,-18,-40,32,14,-28,16,27,12,-3])]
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
theorem conclusion : AffineWireTree.Solves t4793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4793

namespace W113Vega13.C00.N4795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x67bb3,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,77889,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d516,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,44480,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,39917,0x200100111100,[.raw 2 0x3fdf55f 38 0x12b0201c83b02933a02933401c83102932e03902c0e280b271e1f1e1d1e161e0e1e0d08cc1b]⟩,⟨2,1582,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,90429,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x134020133012c012b06]⟩,⟨2,25578,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x2ac34,0x1011010000211,[.raw 2 0x1d77ff5 27 0x13b0205390a380a3405320531142e1e2b0a240a20061f04182d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4795.length) := [(3966,0,0),(6306,0,1),(7200,0,2),(7244,0,3),(6579,0,4),(7211,0,5),(6713,0,6),(7261,0,7),(8323,0,8),(8155,0,9),(6401,0,10),(7079,0,11),(7521,0,12),(4226,1,1),(8182,1,2),(6786,1,3),(7135,1,4),(6701,1,5),(7189,1,6),(7079,1,7),(6619,1,8),(6145,1,9),(8141,1,10),(6551,1,11),(6245,1,12),(4333,2,2),(6901,2,3),(6785,2,4),(6841,2,5),(5773,2,6),(7021,2,7),(6983,2,8),(7313,2,9),(6639,2,10),(6777,2,11),(7221,2,12),(3624,3,3),(7167,3,4),(7242,3,5),(7415,3,6),(7215,3,7),(7436,3,8),(7287,3,9),(7359,3,10),(7111,3,11),(7165,3,12),(0xc6bcd,3,13),(0x92f8c,3,29),(0x30d5da,3,34),(10064,3,40),(27634,3,41),(0x23beed,3,47),(0xb0074,3,49),(39098,3,52),(0x25bb30,3,54),(0x2449a5,3,58),(67806,3,59),(3805,4,4),(7272,4,5),(7962,4,6),(6984,4,7),(6760,4,8),(6722,4,9),(7782,4,10),(7218,4,11),(7134,4,12),(3639,5,5),(7372,5,6),(7220,5,7),(7392,5,8),(7284,5,9),(7392,5,10),(7134,5,11),(7286,5,12),(4238,6,6),(7608,6,7),(6268,6,8),(5996,6,9),(8506,6,10),(7666,6,11),(6512,6,12),(3498,7,7),(7400,7,8),(7340,7,9),(6636,7,10),(7348,7,11),(7222,7,12),(3904,8,8),(8224,8,9),(5652,8,10),(7674,8,11),(7834,8,12),(4212,9,9),(6376,9,10),(7040,9,11),(7878,9,12),(3074,10,10),(8476,10,11),(7506,10,12),(3283,11,11),(6666,11,12),(3775,12,12),(30328,18,46),(5307,24,40),(15674,24,58),(2177,25,40),(0x452ce,25,58),(0x872e0,29,35),(21747,29,40),(9660,29,50),(0x4785f,29,58),(0x21100,32,49),(0x62585,34,50),(0x457f35,34,55),(0x3ce9a8,34,56),(0x2be714,34,58),(0xa907be,35,36),(0x355dd7,35,46),(0x6165f,35,49),(0xdd958,35,54),(0x43fa5,36,40),(0x1cd8aa,36,43),(43641,36,45),(0x2be03c,36,48),(0x4c6b6,36,50),(0x4620f4,36,51),(0xaad7b,36,54),(0x16d826,36,56),(206,40,40),(2081,40,47),(32691,40,54),(55210,40,59),(0x97819,43,46),(0x18906,43,47),(0x7bf41,43,48),(0x149f23,43,49),(0x5ca36,43,51),(0x6c007,43,54),(15215,43,59),(0xc996b,45,46),(53392,46,47),(6062,46,48),(0x89a3f,46,49),(16279,46,52),(0xb05a7,46,54),(0xae551,46,56),(0x89e70,46,57),(47285,46,59),(47840,47,58),(0x41546,48,48),(0xea569,48,50),(53521,49,49),(0xd05f2,49,50),(0x1d944,49,55),(0x11719a,49,56),(0x154e69,50,54),(0x34a56,51,52),(0xda4c8,51,54),(0x1ab8f,51,57),(88230,54,55),(0x147a3b,54,56),(78571,54,58),(0xe1a35,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(107,![31,-17,6,0,-25,-3,-22,10,40,26,-14,-13,-5]),(0x246b9,![1,0,1,0,2,-1,-3,0,-1,0,-2,0,4]),(1333,![15,-13,15,0,-1,3,-40,-3,7,28,-19,-4,26]),(783,![9,-26,-12,1,1,-1,-13,20,18,2,40,-16,-9]),(312,![40,10,-20,0,4,2,-7,16,-26,0,-2,17,-8]),(424,![32,26,40,-5,-18,3,-10,-16,-2,-22,10,-37,-20]),(1514,![34,-5,0,2,-2,5,-40,9,8,19,3,-13,-4]),(74775,![1,1,-2,1,2,1,-2,1,-4,0,-3,4,3]),(178,![7,5,-20,12,22,11,-19,9,-39,-3,-27,40,28]),(0x1c0e2,![3,3,-1,0,-2,-4,3,1,-1,2,-1,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t4795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4795

namespace W113Vega13.C00.N4796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xed123e1a423b1dfa,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,0xe3e28a6529cb078,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd87f28299eeb138,0x110101000211,[.raw 2 0x35ddff5 8 0x130020004013702]⟩,⟨2,0x182318e84e897bda,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,0x361967aa20f7c0c8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x33a0d89e92064a6a,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b021e3a0539053519342331232e412c012802160a140a0e7d17]⟩,⟨2,0x57f1ae20a84485ce,0x1210010000111,[.raw 2 0x1df7fd5 27 0x13a02193b053905380f3605300f2e052b041d061c061804122d17]⟩,⟨2,0x51d728ba3ea72822,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x2b95296eaa7827ca,0x1011010200111,[.raw 2 0x1d77fd5 17 0x53a0a22021d0218021604150f0d013b02]⟩,⟨2,0x202e3736117842d4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4796.length) := [(0xccd7307ceeb2044,0,40),(0x8858db7f89d0b5f4,3,14),(0x66d8772115b1ceec,3,32),(0x54099dc367a6d4b44,3,35),(0x167f94f2862eb42a4,3,52),(0x224f7da6f573e264,3,56),(0x10572d7ac7c70d928,10,29),(0x86224061696591fa,13,54),(0x2c86571b0b5138f0,14,36),(0xc3bf3514e7ccb5fa,16,58),(0x604d25482ad24c6e,20,56),(0x2203228ae93ba674,22,24),(0xf9f4c2674640de8,22,25),(0x121c97b9c8fbe0f4,22,26),(0x105f4cc8bd106a818,22,34),(0x185a77ab7af3f7c34,22,36),(0x92f11a9a03cea54,22,51),(0xdd1c38c74e2eeb70,22,54),(0xa3954e0906ba6ee0,22,58),(0xd1562d78d20c3a14,24,34),(0x1741582d9d358722,24,47),(0x6b61826c6f299764,24,51),(0x1feb9884870766204,25,35),(0x224cfe79475b6796,25,47),(0x56027f4159da7920,25,49),(0x32a12340e341916c,25,54),(0x1464cf8e426dfc90a,25,58),(0x7c045b358929b9aa,26,49),(0x4b254fee283eb634,26,54),(0x7ce32aed8fc9ed72,26,58),(0x105b3876eaf6eaf28,29,35),(0xe0b14860189ea66,29,40),(0x5ec36ffcd6517c68,29,44),(0x6687d74d368e3610,29,50),(0x132cd429c44d91efc,29,51),(0x18958a01bb8a1929c,29,56),(0xf0efd2bf7a7cf90,33,46),(0x918ed11f2c48b9c,33,49),(0x60af85e6556b293a,33,54),(0x3a377902fd23fe2,34,40),(0x35ec8abdc27e93eda,34,55),(0x7c676d40ff9c0c6d8,34,56),(0x83476b28f5722201c,35,36),(0x5c43935cccdf3674,35,46),(0x37b2dbccc26e15252,35,54),(0x42ae05c1b307a8878,35,59),(0x9d84feb039bc3210,36,40),(0x3e883458c85598bd6,36,47),(0x7f7cf99cc3ba5cd8,36,48),(0x14b5839d89a33710a,36,53),(0xe6bd1d4ef980891e,36,56),(0x20741844b5fd7176,40,54),(0x9578792ce865f30,40,58),(0x1ca09dc0263761c60,43,43),(0xd47e3ddd9b8e41e4,43,57),(0x153c9a717ac73b8a9,45,45),(0x161efb49d8d2f7583,45,46),(0x668fd4fa0e36f627,45,48),(0x1c8739fbbe6bcd138,45,50),(0x5aedcfb5542d1c30,45,59),(0xbc7b3df70bcc7d33,46,46),(0x110e3dd19ea362eba,46,48),(0x80c0dcab07d6d6e5,46,50),(0x42fffd5928a1b131,46,52),(0x2b3b07c59298e00b6,46,56),(0xa2707f44cfcd77a,47,47),(0x1ae68e8f3907696b8,47,51),(0x130c7658d6c859140,47,54),(0x156e4652e47918ef5,48,48),(0x1af5a4ca12821b869,48,50),(0x2331f3eb28c53b089,48,59),(0xc89bc737e4ca391d,49,50),(0x25a7e0c0636a0311,49,54),(0x25e0e0ffe527e5e0e,49,56),(0x77e8ffc17c3d44b2,50,54),(0xdb36eab1b56db442,51,56),(0x24f0401eef4264f1e,52,52),(0x206f5d9ef1ce9eb64,52,59),(0x5f307f7b111e07a3,54,55),(0x11b7c8e72deeb6d10,54,56),(0x6ef8a249de14d183,56,59),(0x18977a3d098ced169,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4796

namespace W113Vega13.C00.N4798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x197e3,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x3468e,0x110101000021,[.raw 2 0x35ddffd 23 0x137020536052f052e052d052b041a02190218020d0f13]⟩,⟨2,0x1bcd7,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340133012c06]⟩,⟨2,0x204fe,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0232370a33232e02280a20041d14191816141506140a0d018717]⟩,⟨2,0x2755c,0x110102011100,[.raw 2 0x35dfd5f 8 0x13802012e020004]⟩,⟨2,97382,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,44184,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133012b06]⟩,⟨2,0x1c026,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06012b02]⟩,⟨2,17275,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4798.length) := [(2105,0,0),(6341,0,1),(4726,0,2),(4616,0,3),(5823,0,4),(6298,0,5),(6129,0,6),(5085,0,7),(4704,0,8),(4114,0,9),(5034,0,10),(5103,0,11),(5833,0,12),(0x3ced8,0,46),(0xd204b,0,47),(2502,1,1),(6993,1,2),(5805,1,3),(4430,1,4),(5447,1,5),(5710,1,6),(4808,1,7),(5679,1,8),(5961,1,9),(5099,1,10),(5744,1,11),(5566,1,12),(2339,2,2),(5114,2,3),(6475,2,4),(5200,2,5),(4333,2,6),(5185,2,7),(4518,2,8),(3336,2,9),(4832,2,10),(5945,2,11),(7065,2,12),(0x1e6eb,2,46),(1816,3,3),(5397,3,4),(5540,3,5),(5986,3,6),(5679,3,7),(5461,3,8),(5877,3,9),(4543,3,10),(4854,3,11),(5743,3,12),(0x42179,3,13),(0x5c521,3,26),(0x1b0709,3,29),(0x52a95,3,33),(0x479d45,3,35),(0x15d2d6,3,43),(0x29a73e,3,47),(0x4d454,3,49),(0x20b15c,3,50),(0x205b60,3,52),(2188,4,4),(5874,4,5),(6544,4,6),(5270,4,7),(5970,4,8),(6857,4,9),(5391,4,10),(4994,4,11),(4528,4,12),(36482,4,40),(1849,5,5),(3612,5,6),(6210,5,7),(5938,5,8),(6085,5,9),(5582,5,10),(6071,5,11),(5866,5,12),(1582,6,6),(6434,6,7),(5718,6,8),(5415,6,9),(6095,6,10),(6218,6,11),(5846,6,12),(2777,7,7),(5556,7,8),(5947,7,9),(5991,7,10),(4790,7,11),(4244,7,12),(2558,8,8),(4771,8,9),(5804,8,10),(5139,8,11),(5106,8,12),(2055,9,9),(6432,9,10),(4931,9,11),(4735,9,12),(0x29420,9,50),(2748,10,10),(4761,10,11),(4693,10,12),(2689,11,11),(5972,11,12),(3173,12,12),(48876,13,52),(946,14,22),(21705,14,51),(71735,14,54),(0x40398,15,55),(40128,18,47),(0x1d218,18,51),(0x6f66d,18,56),(0x19d61,19,55),(0x39fd2,22,46),(0x84957,22,51),(0x3834d,22,56),(0x2783a,23,49),(0x4f8eb,23,54),(0x2675f,23,55),(0x4ed2d,24,35),(20258,24,40),(0xd0702,24,46),(0x2acaa,24,49),(0x2b6a5,24,54),(0x3a0d2,24,56),(82294,25,25),(0x3a5b7,25,35),(21135,25,40),(94531,25,52),(0xbdb64,25,55),(0xd7cf3,26,35),(5900,26,40),(58230,26,46),(0x822cb,27,55),(81613,28,43),(78844,28,50),(1222,29,40),(79830,29,43),(0x52bb7,29,46),(63340,29,50),(34182,29,52),(0x6f9b7,31,54),(0xb3b6c,32,55),(6294,33,40),(81344,33,46),(0x3bf5c,33,55),(0x87b2a,35,43),(70364,36,40),(8317,40,52),(10589,40,54),(11894,42,55),(0x100481,43,43),(0x421c3,43,46),(0xe04e5,43,47),(0xa1edf,43,56),(0x64a92,44,52),(0x9f4f9,46,47),(0x564bb,46,56),(0x5c85f,47,50),(0x80ddd,47,55),(0x68b82,50,54),(0x11d8f1,51,56),(0x3244c,52,52),(0x8429d,52,54),(88381,53,56),(93117,54,54),(0x721f4,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(804,![16,-25,40,0,-35,13,31,-13,13,33,-7,-6,-15]),(1027,![9,17,33,-2,-13,-2,-7,-26,-11,-27,-26,20,40]),(712,![34,-10,10,17,0,-40,-40,13,16,23,8,19,5]),(188,![6,-7,4,40,2,13,1,-10,-7,-19,20,6,-11])]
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
theorem conclusion : AffineWireTree.Solves t4798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4798

namespace W113Vega13.C00.N4799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x177fbd17ad67586fd8749aae44,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x2a9faa7c142cabcf7d92fb8c24,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013802]⟩,⟨2,0x2745e44dc1e872998d1457fc3c,0x200100111100,[.raw 2 0x3fdf55f 37 0x12b0202c53802c53701e136643401e13101e12e11280827281f281602840e01d20d0bdc19]⟩,⟨2,0x2d5ae222586a39771443abb344,0x110101000120,[.raw 2 0x35ddfdf 10 0x1300201380204020306]⟩,⟨2,0x10ac4809da49975253f2366958,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020138020404]⟩,⟨2,0x23571c699a0c41890d0c9630ea,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2ac58f300a50cffb9d62e798cc,0x110101010120,[.raw 2 0x35ddddf 10 0x1300204040138020304]⟩,⟨2,0x1776499a661bfa33df8b60d13c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133012b06012c02]⟩,⟨2,0x8575987ff0c22a1d72f92c58c4,0x1211011000011,[.raw 2 0x1d75ff5 37 0x2c53802c53701e136643401e13101e12e11280827281f281602840e01d20d0bdc19012b02]⟩,⟨2,0x10d5d1272c67145a57db07ad0,0x1011011200011,[.raw 2 0x1d75ff5 28 0x32370a33232e02280a20041d14191816141506140a0d018717012b02]⟩,⟨2,0x3a9224db46fe1bcc8dfb273bba,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x3620d2e4f2c9914589163b1aa,0x110100211101,[.raw 2 0x35dfd5d 10 0x12b020a020006012e02]⟩,⟨2,0xa5559c7d7ce428bd592362df8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x138020a04012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4799.length) := [(0x713cdf580f6dfa7b97d0458152,0,45),(0x828b9ba0837e92133f03a0fdf82,2,55),(0x144cf661e38c4f4adcdbeb53b6c,3,22),(0xaefd53bb6179a601a2501eba0,3,38),(0x413d50aee68f2df7242801d3f2,3,43),(0x3f5fd2661e41a45b28cd62008e,3,47),(0x3367aabf7c792fd9921af16fca0,3,53),(0x1fea500ef808f53a979bbc01de,6,40),(0xbc08dc77bb6ec09d586aa80a66,13,49),(0x2fda3fc325bf0be88855e96c18,14,14),(0x8c5747e95ff26bb1d081b79090,14,24),(0x414901ab1c735d0a0a112bd60a,14,46),(0x5e276fc08fbd120223c7ef9e42,14,51),(0x1dd62702ed3ab69cffaa765ee52,14,56),(0x8ae8e38706c621f36892df410,15,54),(0x14c2434723c7731368121dd54c,18,24),(0x2004b5ee7d07e715b8f344667c,18,33),(0x942e9fda99d0f4334fa56bdae,18,50),(0x40af78a76e29a88f04a5562d5c,22,35),(0x4c6351b38112709eb7afe07ca2,22,43),(0x4bd64a88ea291fd42d6804d250,22,46),(0x82e4d411cd73265c76fc912d44,22,50),(0x4f39de66d7fb84e4c67817dc80,22,51),(0x924c9d9ae8f8f407a7967b1b4,23,29),(0x2c84ca4bab0edc48740fbf0da,23,40),(0x6beb88f272e91cd4624d11ae2,23,52),(0x896983b8106fbe2e6c99cd7138,23,54),(0xf6cfda9e4a906736c20517964,24,32),(0x1462fbe12bec03ababcf35d24e4,24,35),(0x13b1846713d59f2616673dc6c,24,38),(0x565d98cb32abb4d24a542e898,24,40),(0x184c8d7644abb5618a74c9a982,24,47),(0x8027e811cff4ad117452c1314e,24,48),(0x463ac2100d11f032522fb3851a,24,49),(0x3cfd8db699e75b35e9da2fc8f8,24,51),(0x3071aaa2a30fde43a058100f42,24,53),(0x52e4c5ba8598c329109f91272,24,54),(0x56d14424ace996755f97a5288,25,40),(0x11c672ad973b8f52e7f456bcf4,25,49),(0x2677cdd0084996f9d7352aef38,26,54),(0x29a8c071dc0f5ee92f5f841dec,28,45),(0x211bb08541e1ea47fbf3a599e0,28,50),(0x3ef5d535c43e774fee47f4670,29,32),(0x77acb8d2bb7a55bfa9612f02,29,40),(0x86655e7d2f8e1e6848579c1e80,29,44),(0xf22372b92995b488c4f4909514,29,46),(0x47005cfffe87249beafc245fbe,29,49),(0x8344dee74f0d68058c6d835e8,29,55),(0x112457c7751820dfc9ef59044ee,31,47),(0x48e4f023edf65b0e6cb3da151a,31,52),(0x3ce7fa68b41eaf25be871be246,31,54),(0x17ca5434cae95f746c2b23514c,32,32),(0x9e070b10ba1167d1b4ef668748,32,43),(0x61bdf136eecb45a9664cd38d0,32,54),(0x1c4b7f50a63b02272e627d4c306,32,55),(0x75f448e3874905a677b1608ce,33,40),(0x56945da6ffa3007282e9224e32,33,43),(0x37cb7a52f356ebfa6bce09a03e,33,52),(0x291496160ce30912c075d74b70,33,54),(0x12db2b34e2361c3c8f8a86c206a,33,55),(0x3e719275cf006693d20d9beef,38,54),(0xfa6bb8753c8d67db69c9c51a,40,44),(0x79ac819d86fd0af85ce075f26,40,50),(0x1f33a3cb142bbe3fc0506be63e0,43,47),(0x16a57cb1e413bf931178ac463f,43,54),(0x56f1a4255dd835c56d97ab8d83,46,47),(0x3f482a86279b904614aa30d5eb,47,50),(0x8653d05574bc04ad5588f93835,49,52),(0x12ab3541c09d0ba08b27c36f85b,49,54),(0x3ce7315608a4f41a3963a4d68ff,50,54),(0x3274ac17c7141ee46d127e0562b,50,55),(0x319d9727fc0c7dd539aa523a82,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x196b1ecf17d63038b553140268,![1,-1,0,-1,-3,-3,1,2,4,1,2,-2,2]),(0x3a40e0bca69e163a2c77f8fba0,![3,-2,-1,1,-1,3,1,-1,1,-4,2,-1,-1]),(0x245a84f409951a044f2c557014,![2,1,0,0,-1,-1,-3,2,-2,-1,3,-1,4]),(0xbb3bf5cf6498fc78282a2180,![6,23,-13,0,16,26,8,-17,-40,-6,-25,-6,11]),(0x6e6f59fa625e1a2670d2f4cb0,![3,-3,-3,0,1,3,-1,0,1,-4,1,0,-2]),(0x5768b549b97e4d7bde5618d4,![33,-10,40,2,-16,1,-21,-23,-8,-8,-24,23,11])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4799

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4799 : AffineWireTree.Solves t4799 goal := N4799.conclusion
theorem solve4798 : AffineWireTree.Solves t4798 goal := N4798.conclusion
theorem solve4797 : AffineWireTree.Solves t4797 goal := AffineWireTree.combine t4797 l4797 goal solve4798 solve4799
theorem solve4796 : AffineWireTree.Solves t4796 goal := N4796.conclusion
theorem solve4795 : AffineWireTree.Solves t4795 goal := N4795.conclusion
theorem solve4794 : AffineWireTree.Solves t4794 goal := AffineWireTree.combine t4794 l4794 goal solve4795 solve4796
theorem solve4793 : AffineWireTree.Solves t4793 goal := N4793.conclusion
theorem solve4792 : AffineWireTree.Solves t4792 goal := AffineWireTree.combine t4792 l4792 goal solve4793 solve4794
theorem solve4791 : AffineWireTree.Solves t4791 goal := N4791.conclusion
theorem solve4790 : AffineWireTree.Solves t4790 goal := N4790.conclusion
theorem solve4789 : AffineWireTree.Solves t4789 goal := AffineWireTree.combine t4789 l4789 goal solve4790 solve4791
theorem solve4788 : AffineWireTree.Solves t4788 goal := N4788.conclusion
theorem solve4787 : AffineWireTree.Solves t4787 goal := AffineWireTree.combine t4787 l4787 goal solve4788 solve4789
theorem solve4786 : AffineWireTree.Solves t4786 goal := N4786.conclusion
theorem solve4785 : AffineWireTree.Solves t4785 goal := N4785.conclusion
theorem solve4784 : AffineWireTree.Solves t4784 goal := N4784.conclusion
theorem solve4783 : AffineWireTree.Solves t4783 goal := N4783.conclusion
theorem solve4782 : AffineWireTree.Solves t4782 goal := AffineWireTree.combine t4782 l4782 goal solve4783 solve4784
theorem solve4781 : AffineWireTree.Solves t4781 goal := AffineWireTree.combine t4781 l4781 goal solve4782 solve4785
theorem solve4780 : AffineWireTree.Solves t4780 goal := AffineWireTree.combine t4780 l4780 goal solve4781 solve4786
theorem solve4779 : AffineWireTree.Solves t4779 goal := AffineWireTree.combine t4779 l4779 goal solve4780 solve4787
theorem solve4778 : AffineWireTree.Solves t4778 goal := AffineWireTree.combine t4778 l4778 goal solve4779 solve4792
theorem solve4777 : AffineWireTree.Solves t4777 goal := N4777.conclusion
theorem solve4776 : AffineWireTree.Solves t4776 goal := N4776.conclusion
theorem solve4775 : AffineWireTree.Solves t4775 goal := N4775.conclusion
theorem solve4774 : AffineWireTree.Solves t4774 goal := N4774.conclusion
theorem solve4773 : AffineWireTree.Solves t4773 goal := AffineWireTree.combine t4773 l4773 goal solve4774 solve4775
theorem solve4772 : AffineWireTree.Solves t4772 goal := AffineWireTree.combine t4772 l4772 goal solve4773 solve4776
theorem solve4771 : AffineWireTree.Solves t4771 goal := N4771.conclusion
theorem solve4770 : AffineWireTree.Solves t4770 goal := N4770.conclusion
theorem solve4769 : AffineWireTree.Solves t4769 goal := AffineWireTree.combine t4769 l4769 goal solve4770 solve4771
theorem solve4768 : AffineWireTree.Solves t4768 goal := AffineWireTree.combine t4768 l4768 goal solve4769 solve4772
theorem solve4767 : AffineWireTree.Solves t4767 goal := AffineWireTree.combine t4767 l4767 goal solve4768 solve4777
theorem solve4766 : AffineWireTree.Solves t4766 goal := N4766.conclusion
theorem solve4765 : AffineWireTree.Solves t4765 goal := N4765.conclusion
theorem solve4764 : AffineWireTree.Solves t4764 goal := N4764.conclusion
theorem solve4763 : AffineWireTree.Solves t4763 goal := AffineWireTree.combine t4763 l4763 goal solve4764 solve4765
theorem solve4762 : AffineWireTree.Solves t4762 goal := AffineWireTree.combine t4762 l4762 goal solve4763 solve4766
theorem solve4761 : AffineWireTree.Solves t4761 goal := AffineWireTree.combine t4761 l4761 goal solve4762 solve4767
theorem solve4760 : AffineWireTree.Solves t4760 goal := AffineWireTree.combine t4760 l4760 goal solve4761 solve4778
theorem solve4759 : AffineWireTree.Solves t4759 goal := AffineWireTree.combine t4759 l4759 goal solve4760 solve4797
theorem solve4758 : AffineWireTree.Solves t4758 goal := N4758.conclusion
theorem solve4757 : AffineWireTree.Solves t4757 goal := N4757.conclusion
theorem solve4756 : AffineWireTree.Solves t4756 goal := N4756.conclusion
theorem solve4755 : AffineWireTree.Solves t4755 goal := AffineWireTree.combine t4755 l4755 goal solve4756 solve4757
theorem solve4754 : AffineWireTree.Solves t4754 goal := AffineWireTree.combine t4754 l4754 goal solve4755 solve4758
theorem solve4753 : AffineWireTree.Solves t4753 goal := N4753.conclusion
theorem solve4752 : AffineWireTree.Solves t4752 goal := N4752.conclusion
theorem solve4751 : AffineWireTree.Solves t4751 goal := AffineWireTree.combine t4751 l4751 goal solve4752 solve4753
theorem solve4750 : AffineWireTree.Solves t4750 goal := N4750.conclusion
theorem solve4749 : AffineWireTree.Solves t4749 goal := N4749.conclusion
theorem solve4748 : AffineWireTree.Solves t4748 goal := N4748.conclusion
theorem solve4747 : AffineWireTree.Solves t4747 goal := AffineWireTree.combine t4747 l4747 goal solve4748 solve4749
theorem solve4746 : AffineWireTree.Solves t4746 goal := AffineWireTree.combine t4746 l4746 goal solve4747 solve4750
theorem solve4745 : AffineWireTree.Solves t4745 goal := AffineWireTree.combine t4745 l4745 goal solve4746 solve4751
theorem solve4744 : AffineWireTree.Solves t4744 goal := AffineWireTree.combine t4744 l4744 goal solve4745 solve4754
theorem solve4743 : AffineWireTree.Solves t4743 goal := N4743.conclusion
theorem solve4742 : AffineWireTree.Solves t4742 goal := N4742.conclusion
theorem solve4741 : AffineWireTree.Solves t4741 goal := AffineWireTree.combine t4741 l4741 goal solve4742 solve4743
theorem solve4740 : AffineWireTree.Solves t4740 goal := AffineWireTree.combine t4740 l4740 goal solve4741 solve4744
theorem solve4739 : AffineWireTree.Solves t4739 goal := N4739.conclusion
theorem solve4738 : AffineWireTree.Solves t4738 goal := N4738.conclusion
theorem solve4737 : AffineWireTree.Solves t4737 goal := N4737.conclusion
theorem solve4736 : AffineWireTree.Solves t4736 goal := AffineWireTree.combine t4736 l4736 goal solve4737 solve4738
theorem solve4735 : AffineWireTree.Solves t4735 goal := AffineWireTree.combine t4735 l4735 goal solve4736 solve4739
theorem solve4734 : AffineWireTree.Solves t4734 goal := N4734.conclusion
theorem solve4733 : AffineWireTree.Solves t4733 goal := N4733.conclusion
theorem solve4732 : AffineWireTree.Solves t4732 goal := AffineWireTree.combine t4732 l4732 goal solve4733 solve4734
theorem solve4731 : AffineWireTree.Solves t4731 goal := AffineWireTree.combine t4731 l4731 goal solve4732 solve4735
theorem solve4730 : AffineWireTree.Solves t4730 goal := AffineWireTree.combine t4730 l4730 goal solve4731 solve4740
theorem solve4729 : AffineWireTree.Solves t4729 goal := N4729.conclusion
theorem solve4728 : AffineWireTree.Solves t4728 goal := N4728.conclusion
theorem solve4727 : AffineWireTree.Solves t4727 goal := AffineWireTree.combine t4727 l4727 goal solve4728 solve4729
theorem solve4726 : AffineWireTree.Solves t4726 goal := N4726.conclusion
theorem solve4725 : AffineWireTree.Solves t4725 goal := AffineWireTree.combine t4725 l4725 goal solve4726 solve4727
theorem solve4724 : AffineWireTree.Solves t4724 goal := N4724.conclusion
theorem solve4723 : AffineWireTree.Solves t4723 goal := AffineWireTree.combine t4723 l4723 goal solve4724 solve4725
theorem solve4722 : AffineWireTree.Solves t4722 goal := N4722.conclusion
theorem solve4721 : AffineWireTree.Solves t4721 goal := N4721.conclusion
theorem solve4720 : AffineWireTree.Solves t4720 goal := AffineWireTree.combine t4720 l4720 goal solve4721 solve4722
theorem solve4719 : AffineWireTree.Solves t4719 goal := AffineWireTree.combine t4719 l4719 goal solve4720 solve4723
theorem solve4718 : AffineWireTree.Solves t4718 goal := N4718.conclusion
theorem solve4717 : AffineWireTree.Solves t4717 goal := N4717.conclusion
theorem solve4716 : AffineWireTree.Solves t4716 goal := N4716.conclusion
theorem solve4715 : AffineWireTree.Solves t4715 goal := AffineWireTree.combine t4715 l4715 goal solve4716 solve4717
theorem solve4714 : AffineWireTree.Solves t4714 goal := AffineWireTree.combine t4714 l4714 goal solve4715 solve4718
theorem solve4713 : AffineWireTree.Solves t4713 goal := N4713.conclusion
theorem solve4712 : AffineWireTree.Solves t4712 goal := N4712.conclusion
theorem solve4711 : AffineWireTree.Solves t4711 goal := AffineWireTree.combine t4711 l4711 goal solve4712 solve4713
theorem solve4710 : AffineWireTree.Solves t4710 goal := AffineWireTree.combine t4710 l4710 goal solve4711 solve4714
theorem solve4709 : AffineWireTree.Solves t4709 goal := N4709.conclusion
theorem solve4708 : AffineWireTree.Solves t4708 goal := AffineWireTree.combine t4708 l4708 goal solve4709 solve4710
theorem solve4707 : AffineWireTree.Solves t4707 goal := AffineWireTree.combine t4707 l4707 goal solve4708 solve4719
theorem solve4706 : AffineWireTree.Solves t4706 goal := AffineWireTree.combine t4706 l4706 goal solve4707 solve4730
theorem solve4705 : AffineWireTree.Solves t4705 goal := AffineWireTree.combine t4705 l4705 goal solve4706 solve4759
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
    have v4705 : Valid t4705 x := by
      refine push_valid 38 t4655 ⟨negLinear l4655, true⟩ x v4655 ?_
      change 0 < evalLinear (negLinear l4655) x
      rw [evalLinear_neg, e4655]
      exact neg_pos.mpr (hneg 377 (by decide))
    exact solve4705 x (fun j => hw.nonneg _) (weights_mass w hw) v4705
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
