import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12109 := AffineClosure.positive t12108 l12108
def l12109 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12110 := AffineClosure.positive t12109 l12109
def l12110 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t12111 := AffineClosure.positive t12110 l12110
def l12111 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t12227 := AffineClosure.negative t12111 l12111
def l12227 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t12228 := AffineClosure.positive t12227 l12227
def l12228 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t12229 := AffineClosure.positive t12228 l12228
def l12229 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t12230 := AffineClosure.positive t12229 l12229
def l12230 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12231 := AffineClosure.positive t12230 l12230
def l12231 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12232 := AffineClosure.positive t12231 l12231
def l12232 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12233 := AffineClosure.positive t12232 l12232
def l12233 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12234 := AffineClosure.positive t12233 l12233
def t12235 := AffineClosure.negative t12233 l12233
def l12235 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t12236 := AffineClosure.positive t12235 l12235
def t12237 := AffineClosure.negative t12235 l12235
def t12238 := AffineClosure.negative t12232 l12232
def l12238 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12239 := AffineClosure.positive t12238 l12238
def l12239 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12240 := AffineClosure.positive t12239 l12239
def t12241 := AffineClosure.negative t12239 l12239
def t12242 := AffineClosure.negative t12238 l12238
def l12242 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12243 := AffineClosure.positive t12242 l12242
def l12243 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12244 := AffineClosure.positive t12243 l12243
def t12245 := AffineClosure.negative t12243 l12243
def t12246 := AffineClosure.negative t12242 l12242
def t12247 := AffineClosure.negative t12231 l12231
def l12247 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,1]
def t12248 := AffineClosure.positive t12247 l12247
def l12248 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t12249 := AffineClosure.positive t12248 l12248
def l12249 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12250 := AffineClosure.positive t12249 l12249
def t12251 := AffineClosure.negative t12249 l12249
def l12251 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t12252 := AffineClosure.positive t12251 l12251
def l12252 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12253 := AffineClosure.positive t12252 l12252
def t12254 := AffineClosure.negative t12252 l12252
def t12255 := AffineClosure.negative t12251 l12251
def l12255 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12256 := AffineClosure.positive t12255 l12255
def t12257 := AffineClosure.negative t12255 l12255
def t12258 := AffineClosure.negative t12248 l12248
def t12259 := AffineClosure.negative t12247 l12247
def l12259 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t12260 := AffineClosure.positive t12259 l12259
def l12260 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t12261 := AffineClosure.positive t12260 l12260
def l12261 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t12262 := AffineClosure.positive t12261 l12261
def l12262 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12263 := AffineClosure.positive t12262 l12262
def t12264 := AffineClosure.negative t12262 l12262
def t12265 := AffineClosure.negative t12261 l12261
def t12266 := AffineClosure.negative t12260 l12260
def t12267 := AffineClosure.negative t12259 l12259
def l12267 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12268 := AffineClosure.positive t12267 l12267
def l12268 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12269 := AffineClosure.positive t12268 l12268
def t12270 := AffineClosure.negative t12268 l12268
def t12271 := AffineClosure.negative t12267 l12267
def t12272 := AffineClosure.negative t12230 l12230
def t12273 := AffineClosure.negative t12229 l12229
def l12273 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12274 := AffineClosure.positive t12273 l12273
def l12274 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12275 := AffineClosure.positive t12274 l12274
def t12276 := AffineClosure.negative t12274 l12274
def t12277 := AffineClosure.negative t12273 l12273
def l12277 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12278 := AffineClosure.positive t12277 l12277
def l12278 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,1,1]
def t12279 := AffineClosure.positive t12278 l12278
def l12279 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12280 := AffineClosure.positive t12279 l12279
def l12280 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12281 := AffineClosure.positive t12280 l12280
def t12282 := AffineClosure.negative t12280 l12280
def t12283 := AffineClosure.negative t12279 l12279
def t12284 := AffineClosure.negative t12278 l12278
def t12285 := AffineClosure.negative t12277 l12277
end W113Vega13.C00

namespace W113Vega13.C00.N12234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcd9890106c0dfab65dbd8,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13b02012c0209020306]⟩,⟨2,0x92ac54b9f093cf8514af6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x2634226c8df26f478b64e,0x1001010121100,[.raw 2 0x1f7775f 17 0x13a0209041e3701293c240a210c1d550b]⟩,⟨2,0x949a1efff29444d2f474,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x68acaac39bb31643b1e1e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x13e556f0c384ae1178fd0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5856dd6dd4e4daa5bf9a8,0x110210001110,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x59d99d5a7acc4b89aa0fe,0x210110001110,[.raw 2 0x3dd7f57 10 0x13c020136012c012b06]⟩,⟨2,0x30467bd2d245fda4d7de6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x152738d8dd27497db6af8,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3701293c240a210c1d550b013a020904]⟩,⟨2,0x1320fec859d4140edd54,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013c02]⟩,⟨2,0x68b4581785b355c2659f4,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2bc27e803d4ef0f0b35ba,0x101101010021,[.raw 2 0x375ddfd 12 0x13802013c0132012b022308]⟩,⟨2,0x388c0361970d02c5386ea,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x1380132012b022308013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12234.length) := [(0x2a944b5c62014b3e35d7e,3,38),(0x46bac94b10b9e7dd1feb4,13,52),(0x2063cc706187cefecca98,13,54),(0xba4348eff9d63ce392,14,39),(0x1d91ed59aec7bd0f03140,14,52),(0x822190178b82d8be983aa,16,54),(0x77f258ff8876973bfbec,17,39),(0x10fa7738827c66b5101258,17,54),(0x75eda96cd27f91eb0da22,18,55),(0xeb3f33b70b3b5bd0374a0,19,54),(0xb3c374d8ce039d15307c,19,55),(0x9027d0b261b4b60c3bf60,20,35),(0x68218bb1cb3d5416b06,20,56),(0x1837ad4637540872806652,20,60),(0x83b940e1454fedf9967e,21,54),(0x5cfa224b977444920990,22,25),(0x1fc0ea5e64f8d9d9ff1eac,22,35),(0x61ba3bc099f63c47f628a,23,60),(0xa46a51aa4e94a2a0d56e8,24,24),(0xa1e0b50a47e295bf9716e,24,44),(0xaa34492e3ed18d31be68e,25,50),(0xcaeae6a0c0041fc29af72,25,51),(0x1ba6186b75e23ab06295c,25,52),(0x33d1d8b45319d8476b3fe,25,54),(0x3df9d2d26e20de216c140,26,35),(0xb177ec58a4e9fabe081cc,26,55),(0x3de53990eeff4b0d1d0c,27,39),(0x3e1f3572647f8a461eeb0,28,29),(0x4c635972e5c6d1d261a04,29,29),(0x5696e21677cdfa74d79c,29,30),(0x545a59c126d6e2a34ebc,29,39),(0x7a6f6e23002392ed484e,29,40),(0x9280dc47e8d624c6a2b6,29,41),(0x13be74ca9d8efb3ffe6,29,42),(0x1b40e119662d0d18196234,29,44),(0x11cccb71c32c7112a49be,31,43),(0x7ed16e28ca10cb7c04466,31,52),(0x1af63218a21b4d71043cd8,31,59),(0xfe0a2674e9bd8ae5fee28,33,35),(0xecae83780c5161899c,33,39),(0x51af05aaf16ef97b64ccc,33,54),(0x1bb6122631acbe65792a5a,33,55),(0x7a671c0909c15e7405b50,33,60),(0x2d6d179e6cbee67f27fb0,35,38),(0x56d44176f288c2782f5dc,35,41),(0x98630a9ec567fb3c0b54,38,47),(0x3c511ea5c9e48ecfbe97,38,56),(0x1a2293fac97f020b8f7c,38,60),(0x15a2fdaf6ed03a6f151a,39,39),(0x55acfa3e7af1f38db4d42,39,44),(0x1233c587f48894ae7caad,39,51),(0x2757d107a0c3ccf21261c,39,52),(0x1af7ed7b842588d735531,39,54),(0x1ee7ce2b5ce102fb25729,39,56),(0x1a7b5e33e0f625d27390a,39,57),(0x15f76a1f0c46e3466f122,40,47),(0x1b908b583202e763d165a,40,48),(0x10a063d67d07e30237591,40,50),(0x1fef2c759f656e47e3e70,40,52),(0x14c9b6b259274d90f115d,41,52),(0x1955a148313c6314ad01,41,54),(0x1169892d290198618cece,42,43),(0xfe1df93adcff2fe0404b,42,54),(0x27892adadfafd8354477f,42,55),(0x13be2897f41d14c95673,43,48),(0xbd745ce114d450b9c13aa,44,46),(0x3bd44df1dc854e1f892b36,44,50),(0x11b52f47174871e627455d,45,50),(0x22144e27744b38973924a3,45,52),(0x12dd2e2679604143d76345,46,54),(0x3985b9839693dad1f7457c,49,59),(0xb39b65dfad8d9af4cce70,50,56),(0x5e3ebfe30b751f2499cbf,53,53),(0x70d7c678d4a4c749e2993,53,55),(0xe15f0be6848083f1a630d,53,58),(0x5f359cfe095f3195276eb,53,59),(0x22fd7ca52aee17589861f4,54,59),(0x2ae14973962aa24a4567f5,56,59)]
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
theorem conclusion : AffineWireTree.Solves t12234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12234

namespace W113Vega13.C00.N12236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x512ff093bd36671759a889c,0x1001010121100,[.raw 2 0x1f7775f 17 0x13a0209041e3701293c240a210c1d550b]⟩,⟨2,0x24a315725f31eb9cfa3fa530,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13b02012c0209020306]⟩,⟨2,0x22f69399493b7531cf497b54,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13b02193c323a4b3819361932192e012804270a1c6413]⟩,⟨2,0x350e1d1fa1b3cbb947e32b4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x6e8d671ffec741ff4de6cf8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x9d366c11fec0dea51a17c3c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x73854a99ecb1b76ec576d24,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x2f925e21eccbcdb955bc300,0x1000010121100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa4ffb74c55d3f6dcfdafef8,0x1010010001211,[.raw 2 0x1df7f75 10 0x13b020304012c020904]⟩,⟨2,0x1150b6f0b3ae687f42044a1c,0x2000100111100,[.raw 2 0x3fdf55f 25 0x13202193d193b193819371936192d192b022803270a0e6415]⟩,⟨2,0x660cf0f4c718176c69632c,0x2111011000011,[.raw 2 0x3575ff5 25 0x193d193b193819371936192d192b022803270a0e6415013202]⟩,⟨2,0x3e745960ba729851fe5ec4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1275f5d304d7b8c76b9a8cec,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x39bba7b4c7ad520efb9ad8,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x8cfec6172dc0c61030918f8,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0xd8ea3eea09836dfbf45e09c,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3701293c240a210c1d550b013a020904]⟩,⟨2,0x2221260c64141169c2103184,0x1001010010021,[.raw 2 0x1f77dfd 27 0x13d02053c05380a370536053405320a30052c01270a2202200f17]⟩,⟨2,0x17be78644bee198889169cf8,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13c020130020b04]⟩,⟨2,0x121d4e11bb0ca1343c16e64,0x110001021011,[.raw 2 0x35fdf75 28 0x137020304193d323b19394b2c022a022901263223141d5a1801c815]⟩,⟨2,0x31a525682e18c83cf99bd08,0x110001010021,[.raw 2 0x35fddfd 27 0x13702053d053a0a380534053205310530052f01270a2202181417]⟩,⟨2,0x4fb0b80a1535fa0f685cf9c,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12236.length) := [(0x2f4186cb863d4dec96774bb8,14,52),(0x1d9582466a533a98ffb4d62c,14,61),(0x1a3945da109d8fb5e74c86fc,15,48),(0x263b4bf466019c7c2a096a40,16,48),(0x50eaf5f6833e95aff95629c,16,52),(0x74ebb8c0cf99e3a5bf812c20,16,54),(0x26207ba909a5fcf5c2dd6358,17,44),(0x151b529aef15d829756496e,18,39),(0x28fc131a80e350a2f8dac544,18,54),(0x2b690491befd85f8a38d7080,18,58),(0x1251186777a2f236b9ee46cc,18,61),(0x26335b16c68f1419f5125d4c,19,61),(0x5223ed2ad633e198e67ddb8,20,29),(0xacc9ff11d36435bd1c18da98,21,34),(0x6fa28463c34ed9add9f3c74,21,61),(0x29afce5a140091bd721c33d8,22,43),(0xe8766e045c69fdc8cc7064,22,48),(0x1528f634b692cfc2852ae6e8,22,52),(0x157eb0cff49f19b0ad944b3c,22,55),(0xcf0dd5a5165b73bf061329c,22,59),(0x6f32549a4334e787adb4d0,23,39),(0x11f29a60a3529b4b5bd1d170,23,54),(0x2a5ebc13ec6fe5dfcfe73520,23,61),(0x237dc9db38c98d6cb2449e28,24,24),(0x3687598bc5a8a301afb3c56,24,39),(0x51ce3be1a5342039dddc7a0,25,29),(0x2ee5b552af38ca11b4d97990,25,54),(0x276045dad4d785f0decbeec8,25,60),(0x146dad0148eb42aee31a718,26,39),(0x1d9ac18edeb9d4cddfa4a448,26,55),(0x45891d65dc43e6b83f5abd4c,26,61),(0x15956b739bd9d4fe53c4166,27,39),(0x5333e93113a95d2ae6de7980,27,43),(0x77220542b71d6755cead200,28,28),(0x10c218ee77c3618b545e6270,28,29),(0x6c0ffad9d5456e2b90af6f0,29,29),(0x10bc164308e9097dcfff37f0,29,30),(0x1b9d30b97b001e3ebf40d780,29,34),(0x98f9e1e0081b3eaa3598d0,29,42),(0xce9d80978db60c6d8552b8,29,44),(0x1923304397f7c06c56c6710,30,39),(0x249ff873289fea4e495da03c,30,43),(0x37284717cc3c2ab7542d4e00,30,47),(0x1c9d1d9662e8fd7a45ec6b40,30,59),(0xb972d0797ab110864109298,31,31),(0x20af4d32eb36e78cf42f61d0,31,46),(0x1b346613855a8955cf4e92f4,31,59),(0x30d03d047ff20c1f17b625b4,33,61),(0x30e6c1de01bc5c3561b0014,34,38),(0xefd779c340b4e0c4b5848,34,40),(0x38fb2f7fe92597dc6809c1c,35,40),(0xb42d4bb7942a56069fb598,39,39),(0x16b22ed181e1bdfc57ec24e2,39,44),(0x6993d37d36979ee9213c869,39,49),(0xf79475a76784a219410c223,39,52),(0xa7cfd01f4cf8c011e7a456d,39,54),(0x5e0ede9350aaf45af1efcb1,39,56),(0x8c59bd9cf83b113a898d2,40,40),(0x7af7b6b96d416c7566a5620,40,52),(0x1f207bd6a72398276117944,40,54),(0x3f2d9f2dc4d71f2bedf9868,40,61),(0x2166b29a46c36a6d18a8682,41,48),(0x22668bf1800354e1d2cb97a,41,60),(0x33d2a0cb53c06a4cc1dcd9e,42,48),(0x26c8d9397a89ca2ccee3e24,42,55),(0x8585db883a7b20614a807d2,42,61),(0x4ebebdfa4bb7b872e6ce0ec,44,46),(0x48b5a6eee0b201ac7efeec48,46,49),(0x673c81955270e5bece493ad6,46,56),(0x2f859339683a302090a645b4,53,53),(0x30c2bcacc7b341413f12b59e,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12236

namespace W113Vega13.C00.N12237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5c44759,0x110101000211,[.raw 2 0x35ddff5 12 0x13d013b013806013a020904]⟩,⟨2,0x1be9884,0x1001010111200,[.raw 2 0x1f7757f 12 0x13a020904013d013b013806]⟩,⟨2,0x3fcd6f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x583ba8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1f6460,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x84dffdf,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e3a193201290a240a1f0c183c0d013302]⟩,⟨2,0xfe6560,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x8ad5d96,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13b02193c323a4b3819361932192e012804270a1c6413]⟩,⟨2,0x6c5f77c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13b02012c0209020306]⟩,⟨2,0x9863492,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3701293c240a210c1d550b013a020904]⟩,⟨2,0x42233ed,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x134e35c,0x111001020011,[.raw 2 0x357dff5 17 0x133021e3a193201290a240a1f0c183c0d]⟩,⟨2,0x2bd1ee9,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x285570f,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013c02]⟩,⟨2,0x67f9aaa,0x1001012010011,[.raw 2 0x1f77df5 10 0x13a0138012b06013d02]⟩,⟨2,91613,0x1001010210011,[.raw 2 0x1f77df5 12 0x13a0138012b022208013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12237.length) := [(0x44e0b,0,0),(0x89c8f,0,1),(0x8a07b,0,2),(0x89ffc,0,3),(0x8a0ab,0,4),(0x89eb7,0,5),(0x89f01,0,6),(0x89d39,0,7),(0x8a299,0,8),(0x89bef,0,9),(0x89df7,0,10),(0x89f4b,0,11),(0x89b7a,0,12),(0x44e91,1,1),(0x89eb2,1,2),(0x89e49,1,3),(0x8a100,1,4),(0x89f90,1,5),(0x89fb4,1,6),(0x89d34,1,7),(0x8a0aa,1,8),(0x89da8,1,9),(0x89dd4,1,10),(0x89ee0,1,11),(0x89cbf,1,12),(0x44e7c,2,2),(0x89f3b,2,3),(0x89df8,2,4),(0x89e4b,2,5),(0x89ec6,2,6),(0x89ee4,2,7),(0x89de7,2,8),(0x8a0ec,2,9),(0x89e9c,2,10),(0x89e68,2,11),(0x89fb1,2,12),(0x450b7,3,3),(0x89d69,3,4),(0x89e1a,3,5),(0x89ccb,3,6),(0x89fd1,3,7),(0x89e68,3,8),(0x89f65,3,9),(0x89e4b,3,10),(0x89dfd,3,11),(0x8a010,3,12),(0x99cc5,3,40),(0xe6cecc5,3,45),(0x47d87211,3,54),(0x8bc7eff5,3,61),(0x44de7,4,4),(0x89e0a,4,5),(0x89e74,4,6),(0x8a0aa,4,7),(0x89bf8,4,8),(0x8a05a,4,9),(0x89fc0,4,10),(0x89e1c,4,11),(0x8a0bd,4,12),(0x44f53,5,5),(0x89ee2,5,6),(0x89e83,5,7),(0x89dcb,5,8),(0x89efa,5,9),(0x89f2a,5,10),(0x89f04,5,11),(0x89f32,5,12),(0x44f24,6,6),(0x89f68,6,7),(0x89c6a,6,8),(0x89e70,6,9),(0x89eea,6,10),(0x89e2e,6,11),(0x89fe7,6,12),(0x44e34,7,7),(0x8a1a5,7,8),(0x89d10,7,9),(0x89e78,7,10),(0x8a010,7,11),(0x89c05,7,12),(0x28436b93,7,43),(0x50070571,7,59),(0x44d14,8,8),(0x8a0c7,8,9),(0x89f2e,8,10),(0x89d5e,8,11),(0x8a2d0,8,12),(0x44dab,9,9),(0x89e5c,9,10),(0x89fd2,9,11),(0x89ca5,9,12),(0x68f1f87b,9,36),(0x44f14,10,10),(0x89e30,10,11),(0x89e09,10,12),(0x44e7b,11,11),(0x89fdb,11,12),(0x44db1,12,12),(0x1f54d2,19,39),(0x5abeb06,25,43),(0x10d54f57,25,54),(0x12cc215,25,58),(0x1063467,26,39),(0x167030a9,29,35),(0x22436bf,29,55),(0x5130f5,31,39),(0xe4052e8,31,43),(0x51940f5,31,58),(0xdf6889,33,39),(0x9f5d9d90,34,35),(0x1e2cf330,34,43),(0x7428e8ad,34,52),(0x6d61ddc0,34,54),(0x144371b3,34,55),(0x54ebc435,34,61),(0x2a35173,35,39),(0x4da56964,35,43),(0x49bdb528,35,46),(0x610b2a1,35,50),(0x1e11f46e,35,56),(0x3dd455c,36,51),(0x34d63955,36,52),(0x2a5fc6e1,36,54),(0x213e213,39,44),(0x13d7b5d,39,45),(0xa2c2f6,39,49),(0xc6e0f2,39,52),(0x757732,39,53),(0x9a1b26,39,54),(0x23666a7,39,55),(0x166c538,39,56),(0x167157e,40,48),(0x4c9b0a,40,54),(0x2c9bab,40,58),(0x2d4007,42,55),(0x21f0ee3e,43,52),(0x323da9a2,43,54),(0x2cb96b5e,43,55),(0x25b7c5c0,43,56),(0x3f3f3d3f,45,58),(0x3b62511,46,54),(0x1641e13,48,52),(0x55b6039,48,54),(0x8d1fb02d,48,55),(0x61b7bd,52,56),(0xb94b969,52,58),(0x1ae89a38,52,59),(0x4e19cb25,54,55),(0x6e36de01,54,56),(0x944bc9a0,54,58),(0x4d96bb30,55,55),(0x91ba0e61,55,56),(0x58f6f841,55,59),(0x4fff579d,55,60),(0x7437ffdc,55,61),(0x478d64d6,56,58),(0x183eeac8,56,61),(0x2cf7eefd,58,58),(0xd5a7955,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd1f8a,![21,13,-27,-22,-17,4,10,17,-23,40,1,-19,21]),(0x1b66cd8,![2,0,-1,-1,-2,3,-4,-1,2,1,4,0,-3]),(0xf9c9f,![6,13,-26,-40,-7,6,20,3,-16,24,4,-4,13]),(0x90a40,![2,-2,13,-24,-9,13,-40,-18,10,8,31,4,-20]),(0x225f8d,![27,21,2,-5,-23,-9,-20,21,-40,5,10,-2,32]),(0xe8f95,![24,16,-33,10,-12,-22,21,-27,7,18,21,40,-8]),(0x39b56,![11,-13,15,40,-5,-14,-23,2,15,-8,-3,7,3])]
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
theorem conclusion : AffineWireTree.Solves t12237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12237

namespace W113Vega13.C00.N12240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x10878ef61bf0d5b0e52d29fa,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0139013206]⟩,⟨2,0x9d8af66cd9c43392f9d6472,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x2c3b8057c7cfc37ca0be6650,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x133b0daf9726be7411ee37c2,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0132012b06]⟩,⟨2,0x18e4d3c86a4fc957d0334e48,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13202053d193c0537052b01260a230c1d0819021814072315]⟩,⟨2,0x3dfd8f13d1d9535763fac1f6,0x1000200111100,[.raw 2 0x1fff55f 10 0x13202013d0130012506]⟩,⟨2,0x1eb482874fa51ed4314b13ec,0x2000100111100,[.raw 2 0x3fdf55f 30 0x132024b3d1e3c053a14360a2e5f2b012828251e2402181210160e01a019]⟩,⟨2,0x3af512829f38a952998a2668,0x100102111100,[.raw 2 0x37df55f 29 0x53d053c0a3b053a05340a320f2c0220021f021e021202112319012b02]⟩,⟨2,0x90ddddf01df064319ff143e,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x26cfef7ea81acbfcf42ed8fa,0x1010010002111,[.raw 2 0x1df7fd5 10 0x13c0132012b06013b02]⟩,⟨2,0x940c80c2379a5d86b547b9a,0x1001010121100,[.raw 2 0x1f7775f 19 0x13b013a0139061e3701293c240a210c1d550b]⟩,⟨2,0x2faf807f74465be2772bebe4,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x4cc3ea083f5d1581684cca4,0x110101020011,[.raw 2 0x35ddff5 19 0x1e3701293c240a210c1d550b013b013a013906]⟩,⟨2,0x5e88eb752c39cd3f6dcd50a,0x101001010021,[.raw 2 0x377ddfd 26 0x13d02053a053737343732052b02291e240a231e141810018715]⟩,⟨2,0x4e97a77fc901948e4b68a0d8,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x13d0132012b06053c0a22041e021d021802100f0d]⟩,⟨2,0x383ec0dc9b9793c37b34848c,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13d02013c0132012506]⟩,⟨2,0x3211fa8934c8ff7350962a5c,0x2001001010011,[.raw 2 0x3f7ddf5 14 0x13d0132012b06013c0132012506]⟩,⟨2,0x16e2e70daea6cad0adb12830,0x110010001112,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x7e679caa5db3224f571479c,0x110010002111,[.raw 2 0x35f7fd5 10 0x13c02013b0132012b06]⟩,⟨2,0x270f8c2db4a7b2ef56e6b546,0x210010001111,[.raw 2 0x3df7f55 10 0x13c02013d0132012506]⟩,⟨2,0x7739d76051d43258e5ad866,0x2110101011000,[.raw 2 0x35ddd7f 6 0x12e02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12240.length) := [(0x41d7e423eb21df62b016235a,13,43),(0x19e07ab0f0e928f1027a98f8,13,55),(0x3dc900fcfbc0f68dbc076fb4,14,60),(0x32d0dd9608c5989da600a7e,16,42),(0x18cc15d8d6d0b779638f1c45a,16,50),(0x79ba0ba9c3cadc8f360cb3e4,16,54),(0xef3bf1295070a6894524f46a,16,60),(0x66aa381510bb19072e604de8,18,50),(0x5e43487ae33b4651a781afc0,18,54),(0x79381a73636c6e702897bec0,18,58),(0x6dacb379ad144cd7a44b9e12,19,61),(0x884e91913a6c281988f4118,21,25),(0x76628f70fe374aab21b6852,21,61),(0x2fa693a294d140f264082f00,22,22),(0x82a6430cdc58442e3df4984c,22,58),(0x36269bbc9dff0b44f33374b8,23,34),(0x1c07b6c4848f2614bb3b743e,23,59),(0x182d26fda60d1786a2abfca4,24,24),(0x17a04ba5dcdb3f8ee8fbd5c,24,39),(0x1162b891cd8c858f98b92d62,24,40),(0x61f25574d04aae9e7e95e7a,24,42),(0x56c2f7c826ebfd5a1476356,24,47),(0x1025cb54ff1a365d3ccd3cc,25,25),(0x6e30842af99cecc22094724,25,28),(0x4882655c4433ab5f123136e,25,47),(0xcda366da8e38f8a8d80f2f0,25,54),(0x39ec011e3b8014d80b544b8,27,39),(0x6aae4970c79639342e805724,27,43),(0x4b8189957927f9c956837c72,27,48),(0x11f44f7febf83e07e0e74f84,28,29),(0x19de5d48688dd190dbc68384,28,30),(0x95896b64e83c70dc70b85566,28,59),(0x5aa7cacf604d81a520c8942,29,42),(0x8008e153d0cd1326942e692,29,44),(0x1b8dfd717b93025214ea0e4,30,32),(0x54be6da5ca0aad49028b3e38,30,48),(0x9df6480b50a3fdc041cbd6ae,31,60),(0x42bfb489cd1640928dfc4e8,32,32),(0x673451f58cb4032e57c18e8,33,55),(0x1a2ef236e158ab15163a3f2c,34,40),(0x2c8dedaaf9255d7467558a48,34,42),(0x92ae8d0a0618e8e39512170,35,39),(0x79802d53b7b063751e3bb44,35,41),(0x110e5794abcb28a41c4fa70c,36,38),(0x18051337a27ce76e63f17e72,36,42),(0x7b69d3c8242bc8cb26c4e3d,38,43),(0x42de910b897ee808f50c8c,39,39),(0xcf664688ea3c78f2aa9c92,39,42),(0xf73f92f93e0b485cc6ddad1,39,44),(0x73c1ebb0999a9014b97d983,39,52),(0x5dcdb6916b5fbeb20c17c4e,39,54),(0xfae0eb25e7f0ac74758285a,39,59),(0x100ce4d02a4096880b999d3,39,60),(0x5782f6a14c937fbca82cf5,40,40),(0x1dbad0029179caeca92aa06e,40,48),(0x3d651e2750a032ea3dcc5f0a,40,55),(0xe1d6f0263364db1172e11d8,40,58),(0xb37e46d531728f6d1d25885,40,59),(0x1c9ffe57283be29c9f363af,40,60),(0xf5c7ad5b81e8224ec55c253,40,61),(0x55ab06df423f2ad0d2690,41,42),(0x1e6787e547ba843661a6ff7a,41,43),(0x4e78ba562f1a4269d2ed2c5,41,44),(0x1c7b352661ac88de7266ed17,41,47),(0xb6dd71e02f6677b95917208,41,48),(0x124c133403d13f89f0ea112a,41,52),(0xd568c33ca34b2752da281a,41,55),(0x3a6f4f099cfd7b9914ca6fa,41,61),(0x882a6bc168e6581cad1f035,42,48),(0x139341b6c04a22db81ca750a,42,55),(0xd7aca02d9f3090b2664ca5e7,46,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12240

namespace W113Vega13.C00.N12241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x681cb296340cdf0d8bfd5ee,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013b0139012d06]⟩,⟨2,0x98090a20cd936db3f6636ba,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x118791f329efd91b2203338,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x5ec07bf32b016f9201c9730,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0132012b06]⟩,⟨2,0x767b1f1baff91f080bc5578,0x1020110101100,[.raw 2 0x1fd775f 6 0x13d02013302]⟩,⟨2,0x4aa6ca45f6c2f68aa33e69a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0132012b06012d02]⟩,⟨2,0xb8024cc4f625d00c99f5b0,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x393b846039a7aeb698b7290,0x1010010002111,[.raw 2 0x1df7fd5 10 0x13c0132012b06013b02]⟩,⟨2,0x550675db13b219675dda21e,0x110010001112,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x47b81a5a28c2ccea917861a,0x110010002111,[.raw 2 0x35f7fd5 10 0x13c02013b0132012b06]⟩,⟨2,0x6e51b6bc7f1c13d3efc97ca,0x110101020011,[.raw 2 0x35ddff5 19 0x1e3701293c240a210c1d550b013b013a013906]⟩,⟨2,0x262b2d727e8e26ec9509a3c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x5ab11c8191021a5d6bae75c,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013d02]⟩,⟨2,0x23bb112eeeca38d8a469590,0x101201010011,[.raw 2 0x377ddf5 6 0x13802013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12241.length) := [(0x66a557b06fbebc262428e80,13,52),(0xb80e0b97e0daae5bb35ba9e,13,55),(0x31d4a560c241a35d79ec56,14,39),(0x18eadccb49aea3c78e49028,14,43),(0x26551f710cb5ddb9d74759e,14,55),(0x24b24383f982ad76793ef0,14,58),(0x388f31cf7a3edd8bfa514ec,14,60),(0x1df806920077591944b4b554,16,35),(0xd3ee04685af0cd151e0dcf2,16,50),(0xad0cc012fae2b7ccc138ac6,16,55),(0xabf78521018238f92eb19bc,16,60),(0x112658accc81df60307909a,17,39),(0x1456f2824cbbbdc8bb47372,17,58),(0x30e4a770f0a431ae3a0082,18,39),(0x32e4efb6f077564df1aa56c,18,54),(0xd611ce263c51cc5ad2dfa48,18,55),(0x2c8cc8af4b355272e5cd76fa,18,58),(0x7bb40bbae963b1dc8e96a68,19,35),(0x6c7d6aa32935fa176bfc160,19,55),(0x4cd3d4b9197cb26f0e9744,20,55),(0xa8a4b096fa6c7028ff99180,21,60),(0x4302a259b03fd3c764f8df0,22,55),(0xaa621a65b5d9c3389a10fba,22,60),(0x16557c1c3ad3f1a889c12a10,23,34),(0x1dcfb6c53b88f3e6c2fb596c,23,35),(0x13c2c5971059d9cb8d4c1bdc,24,35),(0xc6dfd4b5aaee5bf40726ba2,24,44),(0xdf0ee258ccc08f0301acdc4,24,52),(0x25f942c437a8d4560f076bc,25,29),(0x4dc0d582e247580e518a50,25,42),(0xfa6089957e8774206783c94,25,43),(0x3ab4fb893399babb5ac9560,25,54),(0x23be2a1c06e926f8b741d86,26,55),(0x4e8ebc56a190d7430ae5b40,28,34),(0x1aaaa439f7223ea1f3853fc8,28,36),(0x1b91793b765287fb744fca0,28,59),(0xeb12586c49eab3ec4714d0,29,29),(0x3386b1757bf83bcbd4ff46d8,29,59),(0x1020ae2772dd8bfc22188d9a,30,48),(0x13af857a3e5ed1d700a3f44,31,34),(0x1024760aec3223dca45ab8ec,32,36),(0xf0843f9e7fd5009782e9846,33,55),(0x185d8ca9eae9b018fd7bad4e,33,60),(0xceec2805b94c8076817762,34,40),(0x20f97e8a7c8258b91149fb2,34,41),(0x4624dfa2ccd2956d9a35532,34,42),(0x87d2b6f5f833a27728529b6,34,48),(0x2b5afb03650b0f19c5822ab6,35,46),(0x3d6986efdf31821e67ff236,35,56),(0x1155bf881da57ad6723df1a,36,40),(0x1491cfefcdeaf96fa0b0e9,39,39),(0x1b3f0b30cdcc84f1cb64ca,39,42),(0x8203ff5755290b0402dc20,39,43),(0x256b260fb234374c2c6f3bd,39,44),(0xf0ec87f5d1330ed908bfdb,39,49),(0x3bb25b3dcdb123cbf24c201,39,50),(0x39e24b2b72f4d7c7c9f9462,39,52),(0x2bd13f3324c33e7bcd69099,39,54),(0x3785b5ae005c9e288c63c38,40,43),(0x11296ece131a59786f22c19,40,48),(0x19c98d74e469eec5d58f607,40,50),(0x568a1e3bbf5e8bc2404d6c,40,52),(0xbb1e73d6ee3d6bf817e2b,40,58),(0x3f689090099b72037580158,40,59),(0xc7f208a3dc96edf91054bb,41,48),(0x1b0dfaedb9a66fbaccbc67a,41,52),(0x2e78cb710ea3b7d88cd941f,42,55),(0x640b2bce1bb3397548e6d0,42,60),(0x756e959dfe607e52d7f4357,43,53),(0x2131fb91092ad1854aa539da,44,50),(0x650f3ef33b403dc5608aeb9,46,54),(0xa98e77ada8913ab96939801,49,49),(0x11513df1d004e8bda9deb587,49,56),(0x17c57ae75893021349870e13,50,54),(0xb15fdc22b6813f5379fba0f,52,60),(0x14abc5e8c511fb2241b3f5ac,53,54),(0x163b0383f0e3d74cc50ab847,54,54),(0x34b0275806cff9de4612427f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12241

namespace W113Vega13.C00.N12244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xaa52eb3dd8e1005bfa0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x764fec6555077db8ed8,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0xb337f139e30c3263c8,0x101101211000,[.raw 2 0x375dd7f 10 0x13b0201390224022306]⟩,⟨2,0x6a8d9fd7192f2c94618,0x102101111000,[.raw 2 0x37dd57f 6 0x13b02013902]⟩,⟨2,0x8cce9f3c6e613b60698,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xbc846738e7c8c9af298,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0xd36891f1a0b72c943b0,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13e02193b32371936323432321930192c012a042732220a1d4b17]⟩,⟨2,0xb4c790689cbc9ba3790,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0xb61d0c93db50479628,0x1010210000111,[.raw 2 0x1df7fd5 8 0x139022404013b02]⟩,⟨2,0xba2df314e09e50d1168,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3701293c240a210c1d550b013a020904]⟩,⟨2,0x5dc8a59e3522c7e12b0,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1390224022306013b02]⟩,⟨2,0x3b8d9e247c852ef6908,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x3c5bffe98a14992710,0x110210001111,[.raw 2 0x35f7f55 10 0x13d0130012d06013c02]⟩,⟨2,0x50dd8e9163b2707fd08,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12244.length) := [(0xf8501e89b1526033388,13,52),(0x901cf842264108411e8,13,54),(0xddf479ceb3fa09c6020,14,43),(0x148182b7485519508134,14,55),(0xfab19bb770c0b52f8,15,39),(0x1031913baa738ed31980,16,48),(0x1f97ae09b5783f56de8,16,50),(0x237201949360e808d8d0,16,52),(0x10c34a86e60e308658e8,16,55),(0x1b1ac1e7b684dde2e9b8,18,55),(0x519d1e2680d04ee7d830,18,61),(0x363fc716481fab04590,18,62),(0x43f7b01fd150f0f12c0,19,34),(0x21c3ab7fb5311f07121c,19,55),(0x10013ec99d3f940f5d40,20,34),(0x40b5822aa4c1a471630,20,50),(0x33465e11d5fac4c62324,20,55),(0x111b83111238620c7f70,22,43),(0x21e77dbc1fef923be068,22,55),(0xda56f121dc4328c6688,22,61),(0x463f36c6dd5b5d17200,24,35),(0xce33fcfa06d332ce2b0,24,50),(0x10e9b0478fdafd8da158,25,43),(0x1054f23c34a050c4fd2,26,39),(0x8dc595225b64bcafcf8,28,43),(0x1857e216ed632114700,28,62),(0x22f8e6f771c479390b30,29,34),(0x2ef23571295b38f16a10,29,35),(0x180878d8baa30e6ec46c,29,55),(0x266d7b4f650bde3dfe98,30,48),(0x228a1c1d8ade10ba568,31,48),(0xfbc271ba2eec58e83b0,31,58),(0xccddf08373ff49c4550,32,36),(0x1d92c74abfc2b19d850,32,50),(0x79e970d43e45a568098,32,61),(0x110d0dbc866208da0060,33,55),(0x14a503aac7efd40fa48,34,39),(0x8311c70dc4ff8377220,34,41),(0xd22735517b3ddca4e0,34,42),(0x745d13b6b43d11945e0,35,46),(0xa55486d82acbe2356b0,35,61),(0x4c65fede95198856b3c0,36,59),(0x20c305da16e6526d12,38,39),(0x3dc850e46af6cc93aa,39,39),(0xe8a4a5d1677230a28,39,41),(0xd39a1f7ea1e053e3,39,42),(0x32009644ccd2e76b94c,39,44),(0xa5fe75e0cad7554121,39,49),(0x3fd8f0f05c6fbf91c28,39,50),(0x3de157d45cd166ddf42,39,54),(0x14b4232e2d8910b23be,39,61),(0xd6808743eddde11ef8,40,43),(0x55773def382179f2d60,40,48),(0x141151ef48659a5a1f0,41,55),(0x25fdf7c6fcc32098450,42,43),(0x379385f8f61666c2224,42,55),(0x2bbab7cc520bd2a6d20,42,58),(0x106ecbcbfb8ac2bcd18,42,61),(0x9323ff459fe9507d5c,42,62),(0xfde6a0d7bbfa1ea670c,46,52),(0x6c0c770391316fb6457a,46,55),(0x238898753181a584b694,47,58),(0x62bc0b53dd1552363a18,47,62),(0x819aba660e207b73af0,48,58),(0x5d8b3c92e9855c013348,49,57),(0x1ac7124c6b86a463480,49,58),(0x2a27b75afe6765c49c10,50,50),(0x17591742e5327d7c5380,50,61),(0x133ca7f2eb8143faeb4c,52,58),(0x40c9179c80b34b6b0584,52,62),(0x158200157dd78f3f9b34,53,55),(0xe5b8462b1d0fe184d0,54,57),(0xd0b87f6db4a94fb44f28,54,58),(0x1b08b528333c7bca4234,59,60),(0xbcfa26017bf69fbb620,59,62),(0x2e54cb4088ceca340aac,60,60),(0xfc3fbde83c4b322bcb8,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12244

namespace W113Vega13.C00.N12245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x18770e26bb2caea290be02,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x10fa1b8aa1442a9cee704,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x11fd0b3c37bef5d21f8dcc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xf580b46432e3ec6763934,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x1c4d857fd17f96aada286,0x100102111100,[.raw 2 0x37df55f 27 0xa3e0f3b0a3a053605340532192c0220041f021a02122d17012b02]⟩,⟨2,0x1b77ab4b468ade48a9ba0e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x20851440d7fb134ff1aa2,0x101102111000,[.raw 2 0x375f57f 10 0x13b020132012d012b06]⟩,⟨2,0xc8b9af5af1586366f04e4,0x1001010110021,[.raw 2 0x1f775fd 12 0x13a0138012b022208013e02]⟩,⟨2,0x6690ed95e77c645a98ac0,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xc24bf8289e603a46786a,0x101101211000,[.raw 2 0x375dd7f 10 0x13b0201390224022306]⟩,⟨2,0x176fe2967ec5bfc55a0e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x369f8ae89d10ca494c1fe,0x2111011000011,[.raw 2 0x3575ff5 10 0x13d012d012b06013202]⟩,⟨2,0x898046b49cabdd0e52bce,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x2570c1fca7252314bec2c4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x2700326f6107893607090,0x2101100111000,[.raw 2 0x375f57f 10 0x13d020132012d012b06]⟩,⟨2,0x6028887b748e9d6d46824,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013b02]⟩,⟨2,0xa4ca4b56a424e6723b8ea,0x1010010101120,[.raw 2 0x1df775f 12 0x13e013a012b022208013802]⟩,⟨2,0xbb523162136b5a2d53636,0x110101001120,[.raw 2 0x35ddf5f 12 0x13e02013a0138012b022208]⟩,⟨2,0xaca608ea97423bb9af06e,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1390224022306013b02]⟩,⟨2,0x1b57b77f7cd14492bf878,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x12f99749d34fcf579591ba,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3701293c240a210c1d550b013a020904]⟩,⟨2,0x1773428aa85de36940a434,0x101101010021,[.raw 2 0x375ddfd 12 0x13802013e013a012b022208]⟩,⟨2,0xa12cc34f760bd79ecd0aa,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13a0138012b06013e022204]⟩,⟨2,0x45b805faffbb456ea23c6,0x110210001111,[.raw 2 0x35f7f55 10 0x13d0130012d06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12245.length) := [(0x2a0259f902c8aa4e04784a,13,43),(0xcc3b7e2ccda9a51ff0354,14,54),(0x7a2a218378da189664a8c,16,52),(0x16cab674686e79a45659b8,16,54),(0x9d1e3fb33394ae5ab8612a,18,55),(0x31a6a5e08f6d745809182a,18,58),(0x3a13a3b4d6486da54f7374,22,43),(0x375879595185cea4d41906,22,54),(0x3333f1187e00ac962b1858,22,55),(0x22bfd92d589fce3405a94,22,58),(0x54a14fde17539fc1380140,23,34),(0x8faa274c992e7db69749c,23,55),(0x1e244683c2aef049427a5e,23,61),(0x3281d30d9ccf7974830fd8,24,34),(0x186d2712bbfc323242d606,24,60),(0x48cb8d76f548967200a348,25,43),(0x14f819d9a6eaece0e45c8c,25,54),(0xe4a3e928df74851d4f8d0,25,57),(0x9993c6fe0bca06caa08acc,26,34),(0x2130c1b1ff5e7c642acafc,26,58),(0x47774eee4fef9517a7d504,28,34),(0x14c2f92585aaf083527de0,29,36),(0xd848a5b27a51b6ece98ac,29,48),(0x26aa39b4170dbe57249822,29,56),(0x6599c12100217a460856ba,30,48),(0x221ab395886a5816e6cd00,31,48),(0x7f76355fb6a36fc81d34,32,36),(0x2eb0f608505e78bc4065e8,32,61),(0x478c99d7a1b7da822da040,33,55),(0x92793b2b8f3b31107da5c,34,38),(0x9d67623d26275bd04cc44,34,41),(0x10f13d8bc7c3b8b1cda3da,35,39),(0x6fbd63e88ce6e8af61620,35,42),(0x8f6da1b2e6d3c8ae9d4990,35,43),(0x2f4b324d5d9b5ce43dc50,36,38),(0xb227a92756301c2b00ab04,36,59),(0x5f6c5951a512192501359,38,43),(0xc7832b52d1420fa29df,39,42),(0xc637db1dfc33afabd418,39,43),(0x2d462a2f23cbb946e531f,39,49),(0x73791ccdcba39c53bb734,39,50),(0x5f6ccea31fc664374ceb,39,52),(0xd18c84c5475d251b5d8f8,39,54),(0x1f44de08fe40d6cd6fc01,39,60),(0xbca634bf951c574335dd8,39,62),(0x305c4e7a9850d64fa5dfa,40,43),(0xcfd391828263c95df724e,40,48),(0x18233c7a326c4e70cd362,40,55),(0xd5b2c55ef86f2d420b991,40,59),(0xe9404ce1de6e1be23b157,41,55),(0x1db219c3872f39a8b135,41,59),(0xd64a862f6e2ab5ce5c0e,42,59),(0x181527ffc5d7b18c4866df,43,51),(0x157e956804978ce714b08f,44,61),(0x45930577db283cc2316d45,46,52),(0x6967932b3e883724c59a66,46,54),(0x2fb1e92eeb6ce8245ad5a8,46,58),(0x3ef01d8ea6d44ca2764b8,47,55),(0xe84951147b1bacba3de353,47,58),(0x2dcbbd31e02de1b8d0369f,50,58),(0xb95dc9db43ec3584e7d35c,50,61),(0x7bb8f474c52b387150d10f,53,54),(0x17aa86b537d9d2738ab1f5,53,58),(0x2c27a796498f7f6cc2dbbf,54,54),(0x4ba97feee9ecd28adc2f2f,54,58),(0x1333e3434db7dab9241b000,59,60),(0x2d7afd95a209f24fd30aad,62,62)]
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
theorem conclusion : AffineWireTree.Solves t12245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12245

namespace W113Vega13.C00.N12246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2961d9acc8b4405428,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0139013206012d02]⟩,⟨2,0x37d74cc6fbfa59f48,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xb52c0f6afb0de8910,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013b0139012d06]⟩,⟨2,0x11643d54ce5c1de18,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1c04620af3c10c52b0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x3677363424141dfb0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x15d7861ca00c7991b8,0x110101020011,[.raw 2 0x35ddff5 19 0x1e3701293c240a210c1d550b013b013a013906]⟩,⟨2,0x1bce7195059f594ce8,0x111001020011,[.raw 2 0x357dff5 17 0x133021e3a193201290a240a1f0c183c0d]⟩,⟨2,0xfa07b6e86f46d800,0x1010210000111,[.raw 2 0x1df7fd5 8 0x139022404013b02]⟩,⟨2,0x11bd6bae301686c5d8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x1f639bff6750784800,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x13d013c013606053b0a3a0a371430052c01271e22021d140b0a071915]⟩,⟨2,0x1c450e75981d507680,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x14203d976fcfaca5c8,0x1010010200111,[.raw 2 0x1df7fd5 29 0x233d233a0f3923370a361932192b022a282450220a1604105a19013b02]⟩,⟨2,0x60e971f17dc312a40,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x8c03f4b8618f2eb68,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x1c2aa1d3e5e6770a8,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013c02]⟩,⟨2,0x10a5f304aba3ca4bf8,0x110110201110,[.raw 2 0x35d7f57 29 0x53b0a3a0a371430052c01271e22021d140b0a071915013d013c013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12246.length) := [(0x14d450ae39d35c4680,11,39),(0x2dbcef7928853770ac,14,58),(0x690a41c68d6c9afe00,16,34),(0x55a944751244e4e9b8,16,48),(0xd696a3eb3daf45e6da,16,55),(0xe4df10719baa44b60,16,58),(0x1dbf2fb31627c06438,17,54),(0x48db8eb833521183ac,18,58),(0x2ce1651b3993879cf8,19,54),(0x33918c367babe1eca0,20,34),(0x1af76025ab5940127a,20,54),(0x399f18e15b128231fc,22,54),(0x5564979fb654ac836a,22,55),(0x197dc0ea655c7cb182,23,58),(0x6fa05fbfc7de66690,23,61),(0x41979a5cc9ff1eb588,24,58),(0xb714d94579d82b970,25,43),(0x8097e9e8a7686b69a8,25,54),(0xbcc936b7bf8e118d8,25,61),(0x8a46ea3b596b7004c0,29,34),(0x7d8aa6b52f3401d0fc,29,55),(0x1af9f4a9fb4e8fef24,31,58),(0x11b1e30a3d98e75e60,31,61),(0x510bdc43f6cadebc80,32,36),(0x7e64caf407728d0ca4,33,55),(0x3f119d3a79e72c068,34,39),(0x240156ec77af91330,34,41),(0x19ae482990450e118,34,42),(0x339d379dc80d5bc68,36,38),(0x31d606dd4e2d14e328,36,48),(0x932114f834facbce38,36,52),(0xbe08adcf3fcc100cc0,36,59),(0x7dd2c00121787a82,38,54),(0xde754868350ab908,39,39),(0x194b0087da2f02d58,39,45),(0x9e74e650a02f76450,39,48),(0x1f235e75f347b64b4,39,50),(0x2802b57729acf81c3,39,54),(0x1381e199c5996b4ced,39,55),(0xf846c96c00d21eab0,39,57),(0x259a0e07d1ff99dfc,39,58),(0x124ee286f2959df58,40,43),(0xe1550e9f2f33b854,40,47),(0xcb3192818de5e9bb0,40,48),(0x526fa36584c77534c,40,54),(0x2421a2764df1f3038,40,59),(0x6c8eb055b24528e94,40,61),(0x1d5f1be49fed19b8,41,48),(0x4f10d17478575e8f9,42,55),(0xcbdc863f6ba99daea8,43,47),(0x1860efa1351e7872acb,43,55),(0xf19e225a9d2e677784,43,60),(0x18f4b286d4cea8f6bd4,43,61),(0x13aeaf689a82783c9a5,46,54),(0x7d27e3ad82734e21a,46,55),(0x2268b20a03f2008f1,46,58),(0x7135e63f6750248103,48,55),(0xdb8934e8ceb7cd7acc,49,57),(0x86be00c9cdcbc3dd1,50,55),(0x2421eaba6f99c97e00,50,57),(0x1aae85983604943dfd,50,58),(0x2c55037c3d0a1c5267,53,54),(0x7d27e3ad82734e21a,53,55),(0x2268b20a03f2008f1,53,58),(0x247a1418b5d7c234b0,54,54),(0x1a58dab5f317cf35ec,54,60),(0x50556dda441502203c,55,55),(0x6d83d1304a3f4ef4e5,55,57),(0x8c1f82f9309ddd2e58,56,61),(0x1e6c6b9d094fb90302,58,58),(0xc35606e596ef58c00,59,59),(0x1b99164ed10b8df5464,59,60),(0x40102ca0299ee79408,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12246

namespace W113Vega13.C00.N12250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23e30cc0f51de5d4007a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x2d8fff2f68be12c4754,0x2111011000011,[.raw 2 0x3575ff5 31 0x1af3d01af3c01af3701fa3603a92b042a06290a271e1f3c0e05ee15013202]⟩,⟨2,0x9e6387b6d0569eeaca2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x47280e8bdc61e3ef34c,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x99235132d9f9bac2e28,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012c020304]⟩,⟨2,0x4f053cb18140777822c,0x111001020011,[.raw 2 0x357dff5 23 0x13302053d053c05340a3214240a2302190618020f1913]⟩,⟨2,0x6759b13802776844f46,0x1010010101120,[.raw 2 0x1df775f 12 0x13d0132012b022308013802]⟩,⟨2,0x4c11d611e8798e0eb9a,0x101101010021,[.raw 2 0x375ddfd 12 0x13802013d0132012b022308]⟩,⟨2,0x5109f98da7a4c8ddb92,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013d012c012b06]⟩,⟨2,0x7364e15c75423997bf4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xd245b59c3e6636b0fea,0x110210001110,[.raw 2 0x35f7f57 10 0x13d02012f012c012b06]⟩,⟨2,0x3f85a2ffc908c147108,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013d02]⟩,⟨2,0xe98c02a3e8effb6ad24,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x6182ce9e45f135dc4de,0x210110001110,[.raw 2 0x3dd7f57 10 0x13d020136012c012b06]⟩,⟨2,0x2fa93ea38a03f90117a,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x1380132012b022308013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12250.length) := [(0x234d4775d3965c81b84,13,35),(0x4856b1b86caaace4274,14,52),(0x25000b68912b9c88ef4a,14,54),(0x165366315421d8321c44,16,54),(0x2cacff75979b2186c20,17,54),(0x160036a848723442b75e,17,59),(0x100d2185f99e7474dabc,18,54),(0x13d5be6410d9697b8dc4,19,55),(0x2cf3884a769f283324ae,20,61),(0x31432b603b32c6b5460c,21,54),(0x2eebae3ccab19293f6c0,22,35),(0x404408ff3c675843ebc,22,54),(0x16d75665de067f9fd540,22,55),(0xd46aa4d21cb170a36de,22,61),(0xcb01c90afa11b240474,24,24),(0x27902b5640a5e49e632c,24,34),(0x24beb72636ede6140426,24,61),(0x186e2567e66a11c3864,25,32),(0xf6a252f997f020c2ac2,25,52),(0x3039af029eac162eb07c,25,57),(0x7fd2b925224ed2bbcd2,25,61),(0x2e26b6f0b4c7db8b2e6,26,59),(0x156855971a5f8b19fafe,27,43),(0x1b42ee59059c071b4786,27,58),(0x595edce5fc9c970d2b8,27,59),(0x8b15b425456e8fb29a4,28,55),(0x4b3823890365e805e7a,29,58),(0xf2cd60db84e4c7c156,30,55),(0x2d153de37c274cb1835e,31,55),(0x88ef561203d38912160,31,59),(0x27b19cd240f113808378,32,36),(0x3d037f535236d39dcb2c,33,35),(0x8728c7b72992c04834a,33,54),(0x502551bc8dc9d5ea4c04,33,55),(0xb8bb0c55c8da2ca45b6,35,39),(0x28b2893b768d96d6dd2,35,40),(0x8b6a146abf766340998,35,41),(0x2c80e933bd3a5dcef8a0,35,53),(0x195701291a8973d28bd,38,58),(0xc564d4fd49e523192,39,39),(0x27ebf2aec091e2d097d,39,44),(0x7371fbaefc9f4066aa6,39,50),(0x819a59c1d8bcccb894e,39,52),(0x3d81f964b8b92176e04,39,55),(0x577df1bac187cbbc42d,39,58),(0x14b15b58903aff7be5f,39,59),(0x34e4741beec4c721aec,40,47),(0x29ff75783274a948af0,40,48),(0x10ae2163923a9c2834a,40,50),(0x5fe0e542d12c57bafe4,40,52),(0xbb848759a697c5c8b7,40,55),(0x80396783275ad4701e,40,58),(0x47df464e5a6cbcaf8f5,41,55),(0x8105dd724332d78369,41,58),(0x6191885f42111d8d02,42,52),(0x1d6bceb593c6148b3b1,42,55),(0x2e3f4b703fcd4be181c,42,58),(0x443c24724d6b448dc25,43,45),(0x21f26d0e5fc7ac8270e0,43,52),(0x1bca2d5d183dd2359ab0,44,50),(0x238870e776c877d7da7e,45,48),(0xcbd77dc093a8d6f1663a,45,52),(0x5bc103cf7b97cc32bdb8,45,59),(0x2cba300a0ae158448643,46,54),(0x3241481a8d7d4a13738a,47,60),(0x5554a657e82c67694483,48,48),(0x98b069c96016ef06071,49,49),(0x253eee0d7d3cf721d9b7,49,57),(0x310f72bca2377165912b,50,54),(0x2f2f9b39a2de51ed3270,50,60),(0x31fc6c428ed392f8be99,50,61),(0x3ad48418011fd820dff6,52,60),(0x19a422d0dede7a63c561,53,54),(0x19027e2f1324ee219eb5,53,59),(0xed48fddaf81739464bc,54,59),(0xa59fb8ac2e90c582efe,56,59),(0x3dbea28290539f109f83,58,60)]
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
theorem conclusion : AffineWireTree.Solves t12250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12250

namespace W113Vega13.C00.N12253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x17106692731219db50fbf461a4,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13f020a3d053b053a0f370f30142c01270a230a2202141915]⟩,⟨2,0x157f295858fcfd2fcbf43274a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xf23e718192bda893ffa8d5972,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x29f4faf7c9b1c9261773acd3a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x83ca5aadcfc76ae4d4359558c,0x2000100111100,[.raw 2 0x3fdf55f 33 0x132024b3e323c193b193a19367d2d01962b02290328052732220a0e0a0d02c51b]⟩,⟨2,0xf65003ddfd70eeb471f92c24,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x15ea642440a5387cdecbb4da3e,0x110101000112,[.raw 2 0x35ddfd7 28 0x3c3d5a3b5a3a1e363c343c301e2d5a2c012a0a210c1f01cd17013f02]⟩,⟨2,0xd40e0afecc2de21077024b9fe,0x2111011000011,[.raw 2 0x3575ff5 33 0x4b3e323c193b193a19367d2d01962b02290328052732220a0e0a0d02c51b013202]⟩,⟨2,0x909d15231a80f14d69f7cc5f0,0x1010010001112,[.raw 2 0x1df7f57 14 0x13f013b013406013f013a012c06]⟩,⟨2,0x6b5145e31447c8b4e4d6e65e4,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x5b974f929feeca06d360b1b8,0x1010010001211,[.raw 2 0x1df7f75 12 0x13f013b013406012c020904]⟩,⟨2,0x8033edb7809a649c17cf862c,0x110101200110,[.raw 2 0x35ddfd7 25 0xa3d053b053a0f370f30142c01270a230a2202141915013f02]⟩,⟨2,0x822a667913ef89ae1f9106f22,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x5cefbc5dded7ebcabcaf35b2a,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13d020130020b04]⟩,⟨2,0x36278afd307904525683383a0,0x2001001110001,[.raw 2 0x3f7d5fd 10 0x13d02013b0207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12253.length) := [(0x33445fc288fe210b45ad8dfc8,7,40),(0x6d53620a37c52d289cb8a7e584,13,35),(0x232d019b68bfe0d5830775228a,13,52),(0x119c611939736361a3401d9372,14,45),(0x2d2c18c377d4e79ba28fb4a28,14,59),(0x1e420b55f6e160c7b71a4c7190,14,62),(0x3e7a5c4d1e2bf9c1e013cbc54,15,59),(0x223a8a1afcdb918a6df95960c,15,62),(0xa2095405da48fef61ce259c28,16,52),(0x18bfbc7e96f51c13cffeff5242,16,54),(0x12eb0b9fdd75dc1ad81d9362da,16,59),(0x2e2cec71b886789473440ec88,16,62),(0x12d3b3c6d1c32656c9f0ec65d0,17,59),(0x5ab5ac8158f477bc54c44ea74,18,24),(0x5f1c59af06107c5f5dce8c62a,18,60),(0x8ebd4b1f0ac8b1d88e8a7ce0c,22,35),(0x1f49f371a095abeb4ff9576f36,22,45),(0x6dd9d08411c5298c084ce9606,22,52),(0x29c5d69f12fe05db2aeadd056,22,55),(0xccf62a3317d5a5eb661b75c30,22,62),(0x7d9cf8488052e9b157007db38,24,24),(0x287de900c9fd074bd133efd7c,24,39),(0x2dc0757bfec449d20cf6cfcd0,24,42),(0xef10705fe3c646cae8916fd96,24,61),(0xa1b2b8099a880d6af89d3970,25,28),(0x608a46c415da3716a4e78a4c,25,39),(0x4701d642fa15658bc023d91b6,25,43),(0x40ee5f0cffc35859f0398b594,25,51),(0x7a37f418455b6b6542ce32898,25,54),(0x2fec16daacc8e4acb514e6d8e4,25,58),(0x6fb9836512f543398fe351298,25,61),(0x1d542af591546af9982e0e4172,25,62),(0x2074212619f5ba7da93a2aa0ec,26,35),(0x1ca0c7e276a29a5cec197e7c,26,39),(0xb0425d4d795760ae9d41a9e32,26,59),(0x25c5b4975c02d375905b5ee0,26,62),(0xef3d1bc7ae229dca4769a150,27,27),(0x1019f47e6136ebcc71337133ec,27,48),(0x40d23666ed01e9f4b8ee6aa6ba,27,58),(0xe477d1891b29787e8db0019f6,27,59),(0x31a416d30d5b4e8af5b6138f3c,28,55),(0x5480722199ad6dad693fdad36,29,44),(0x6e0753db520416f616f77b14,30,39),(0x37954767923fec4a5b8f881c,30,40),(0x42d2519735c793ffe583ec3a4,30,43),(0x396e2f13c96195eb7f79f2794,30,58),(0x3a804f2f27943553b3b7d53fc,31,45),(0x12f5bac208c236fa2914dbd5a8,31,48),(0x9ec1e346014bd5afebf6369e,31,52),(0xbb791b57c5da80323d9bb324e,31,59),(0x277a6c5321e95d2e9e2ff5cc4,32,39),(0x250b45d512dfd8d0c3a655d10,33,35),(0x32d1e539ccf873af3d393919a8,33,55),(0x15348815a0107b56deaa4ab74c,33,59),(0x20a88e2328bbaf89cf5f5ecba,34,38),(0x888d200f2f02798c862c3604a,35,39),(0xa7ae1b41b00cb0d1296397f30,35,41),(0xe455bc24aa4e481b9d6376e08,36,38),(0xea8fa3f308a244333449329e,36,40),(0x52fcb108b2ea5be9e3fa654,38,39),(0x88d7d43d815a6bb59023fdb38,38,58),(0x350562548299308c4219c5c2,39,39),(0x22b1c82ee4ae7c481966e0428,39,44),(0x2e9e4465d936ddb022cf991c7,39,51),(0x55fabcd7eb6361c5aee3dab54,39,52),(0x7615b9ef5aee3a823b527e90a,39,55),(0x35b3dddbec0e74321a7ea2454,40,52),(0x1ffc8ab13abc9a58706cf9d25,40,60),(0x40ff86266cd02bd8fedb0deb8,40,63),(0x4c99183e5ca9235db29a5c638,41,55),(0x5031e4f01eb8f8674fa4298c4,41,58),(0x3161271d888961a5649d98a98,42,59),(0xeaaeb48ed08c11fa6d405912,42,60),(0x18eecc12e8f61f760800aa8738,44,58),(0xddb0d02491f45b52ac3c16d50,46,54),(0x40651716f230f16f249b3b72b3,46,62),(0x24c48b3036d32203c90164434b,50,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12253

namespace W113Vega13.C00.N12254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xf8b4ee17dacd51238b9a54,0x1001010111021,[.raw 2 0x1f7757d 32 0x1c33e19375f343230042801f0220a20141e021a58193018141402a719013f02]⟩,⟨2,0x7e3699e5a30b9fdb918530,0x1001010110021,[.raw 2 0x1f775fd 25 0x53f053e053c05370530052b1e22061904181413013f020304]⟩,⟨2,0x68d6b2e83a44ffef000ef8,0x1001010111201,[.raw 2 0x1f7757d 29 0x283d0f3937360f340f30412d012804210620101a2a1804167819013f02]⟩,⟨2,0xbc74899b12d6ef6d36a442,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0xf61b53e3f286aeb49bc0a0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x99e1c63e84a64b5889ef28,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d020a3f053e053d0532021c061802160f0f]⟩,⟨2,0xb0171527de9974483cb52,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1f3568eabffcefe6e4d668,0x2111011000011,[.raw 2 0x3575ff5 33 0x4b3e323c193b193a19367d2d01962b02290328052732220a0e0a0d02c51b013202]⟩,⟨2,0x65392b6d31e7a488c0da64,0x110102000110,[.raw 2 0x35dffd7 32 0x13f02323d323c01af36193501fa340628032701261e205a193c18281703c219]⟩,⟨2,0x130e389cb944a21cdff000e,0x110101000210,[.raw 2 0x35ddff7 29 0x13f02283d0f3937360f340f30412d012804210620101a2a1804167819]⟩,⟨2,0x55ff917ec8cae16eb1f1e,0x2000100111100,[.raw 2 0x3fdf55f 33 0x132024b3e323c193b193a19367d2d01962b02290328052732220a0e0a0d02c51b]⟩,⟨2,0x10c3248260b1b23ac94953c,0x110201000110,[.raw 2 0x35fdfd7 31 0x13f02053e05381e3605312830052f012901280a240a22041912180c175a1b]⟩,⟨2,0x1aa72b61149b20427dfc7a0,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x9047410c059291bf4b26bc,0x110102001110,[.raw 2 0x35dff57 10 0x13f020304013d020704]⟩,⟨2,0xf6a88ce875cade621d3cc4,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x76680c4066e5ab87aae448,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xceafff591c8ff9ce2afad4,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13d02013f02220207020308]⟩,⟨2,0x162d5791f3c5688c87c01e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4cea61190e02ce379d5b76,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012c020304]⟩,⟨2,0x5e7943d0ee3ae70c8ecf7a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12254.length) := [(0x28fa17ba7410c199840a088,13,35),(0xf718a7d299e3af1c2ff958,13,43),(0x20f81d13c16aedc7598771a,13,52),(0x1129e1a71bf56dc1e4b7ad2,13,54),(0x3352ecc135a476323490b6,13,61),(0x1e8b611e9a4c0d3a9e3a3c2,14,59),(0xe95f13a3a66db8edaba832,15,48),(0x49178d5af82dd65e9ed81ac,15,54),(0xde7b53f049e7fd8b5164e6,15,59),(0x98616c7d5bcb4f171e070a,16,52),(0x10b5d57ddf394d2fe44892,19,54),(0x6fbc5f783be0e3429a1f654,20,35),(0x148e731208e25780eec1b2c,21,62),(0x1719bc6fc16ad86b44fb2c8,22,48),(0x488073b6efc6aa898132c58,22,55),(0x396a6b5967c15bd547e02e,22,62),(0x2f1a6dbeef69239a3a082c,23,40),(0xcff9ce2d87cca3d98a2644,23,60),(0x2292018634f7a174c0b7dec,24,24),(0x6597be9611fa62890679e,24,39),(0x497cebb67bcc1be6b1f64a,24,40),(0x19b089cca4f6524fceb3d4,24,42),(0xfe83b2cc2ba56bfbd8c4be,24,49),(0xe81b2c616d0294f39a17c4,24,54),(0x29d8470d742191ac9957ee0,25,51),(0x682473a62383952e44c26d2,26,54),(0x3a08f37698bdee78940f90c,27,48),(0x224ae79dfe6fbb51c9d232a,27,58),(0xab1ce2372d4efa7a22ad3a,29,58),(0x1f07ee4bddb15aced4015a2,29,61),(0x215ab0dba77768146652904,31,59),(0x21e281011d43299ac92d9a,32,39),(0x2c8246c7361302e0e47076,32,62),(0xea8bdefa1f4aec73de6ed4,33,34),(0x31496c0a656edb41e2c3de2,33,54),(0x480a22ca29f3ca30f758a76,33,55),(0x9b2a03b431c9259d7b42ca,34,38),(0x7d3286077b968262acafe2,35,39),(0x13b86c3b81b73b39b74869c,35,41),(0x17df0ce97fc7680d584c8c2,36,38),(0x4475f5881ad739c2f0b61e,36,40),(0x1ec09b8c066fbfd4d035,38,39),(0x4eeff78738a641ec86d001,38,54),(0x49b259aa68da28ee164162,38,58),(0x5493b68dabb424917c01b,39,39),(0x3c5fe6b828f279efec768c,39,51),(0x4d6025c909f0a84e13687e,39,52),(0x62037919d55bca58a36d70,39,55),(0x25ee511c28ed4adb6bfb12,39,60),(0x1a20959c03ee4d27b06ffd,39,62),(0x1f188dd77a7434fa1dd3a9,39,63),(0x10e9f569bdf44ba2212d3,40,40),(0xef3b918580be87537a295,40,44),(0x1b1f453f9910b8583f7388,40,48),(0x4cdf6eaae9986d02022b6e,40,52),(0x5d6358f8a743e4791dcec2,40,55),(0xbd67b4377715f8d60159b,40,60),(0x2e98907f2c1169885f3718,41,54),(0x430ccd9f0c30c69354b85e,41,55),(0x624fbd0b097d0aaa31230f,41,58),(0x15058c6aacab623f1f1c28,41,61),(0x14e605ec3ce7414ef87fcd,42,48),(0x475b3f77623aefbc8d5863,42,57),(0x5663ade757939d46423ea7,42,60),(0x28ff30f27b60e14455c8233,43,51),(0xf880cec4fe900742a7f185,45,48),(0xc56a81aa17bbb10a8fc682,46,54),(0x5a552f4aec443ce59e52939,46,55),(0x2256d518084e7433af4dbfc,46,62),(0xa1fe06e4672b2bbb784cc2,50,54),(0x132eb19d52df42bcb155474,54,59),(0x2cfacea9fc9dec1522fa119,55,55)]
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
theorem conclusion : AffineWireTree.Solves t12254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12254

namespace W113Vega13.C00.N12256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x42d78f429c05323d4a2ff2,0x2111011000011,[.raw 2 0x3575ff5 30 0x463c053b323a0f3737360a30322d732b032714221210120d01e119013202]⟩,⟨2,0xadf9409bd66f519516b90c,0x1001010110201,[.raw 2 0x1f775fd 25 0x33d013c0239013701360130032d012c042202180515013f02]⟩,⟨2,0x1a3193bacea1f124991ec8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x10e2629b0dbfe6a314b8928,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020f3f0a3d0539053605320a22021d08181411]⟩,⟨2,0xa5238367ef32d95297c5c8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x9508adf0b14c7872fcd4ae,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0xc0fbb0ca52bd64af46df0a,0x1001100111200,[.raw 2 0x1f5f57f 21 0xf3f0a3d0539053605320a22021d08181411012d02]⟩,⟨2,0xfa10269a3465f7493d3c58,0x1001012110001,[.raw 2 0x1f775fd 23 0x193e1e3d1e3c053401280a22081a0c1902185513013f02]⟩,⟨2,0xbfffd08355efed66e266fe,0x110102001110,[.raw 2 0x35dff57 23 0x13f02193e1e3d1e3c053401280a22081a0c1902185513]⟩,⟨2,0x10d7fc6ac16a32f766e1b70,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x1038ec0fb51167599350212,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x5c20811abe8bf89eeb011e,0x110112001110,[.raw 2 0x35d7f57 8 0x13f020704013d02]⟩,⟨2,0x18b5fcb67d4be8bab0aecec,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xc3e7a67701f312c224eb98,0x110110201110,[.raw 2 0x35d7f57 10 0x13f0222020706013d02]⟩,⟨2,0x14b6c46628f938a34e095a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12256.length) := [(0x24686587c85f9a5e1a7a1c,3,40),(0xfde774d39e7afd8b390f78,13,35),(0x1617cdffe4a78856f41f972,13,43),(0x5db58f265b1366a6bbcb3e,13,58),(0x3c3b7e19d8f7fa42f7edac,14,35),(0x29e981a42aa149922764796,14,54),(0x310b63c14c10ac282e314,14,59),(0x4328f80bdcb101ac9821e8c,15,54),(0xf112c0d6d1af031dabf33c,16,54),(0x67b60e027d8bb5c95c5132,17,54),(0x3a1cc4d6778e40114523b66,18,55),(0x83cf6a2c02cd23200a1bce,19,55),(0x125c555ecae3501fa3c8fe4,20,35),(0x2a5c0f931184c5606548c84,21,35),(0x1f8f4184f1d7b54d6f0784a,21,55),(0xb46e9ff813d2002da29b20,22,43),(0x2b5e5aca38b783d57c0d524,22,55),(0x1344c76102d873492b6e274,22,59),(0x2de894dcf4b347a5ffa1bb8,23,54),(0x30e32ae9eeba06b9bbe9a0a,23,62),(0x2116c4214117005ce7edfbc,24,34),(0x4d8a88f8c5f63033e5bffe,24,54),(0xf0b878131240db5e8eb6bc,24,58),(0x46a9b0585a5e117fb0bd392,24,61),(0x178130689536bd298ed6926,25,43),(0x12a4d1cb29e0bf902d7504,25,51),(0x281186b0b84fd65ee41ffb2,25,54),(0xfddafb0bdcda42d9810ed0,25,57),(0x1d925a78759652558b3fc5c,25,58),(0xf17748995f91b25271f7a,25,60),(0x293e782ecc08c41b32d6c,25,62),(0x2fcb7aff526f9222ff19474,26,34),(0x85a9cf0f6cd0ffbfebcee4,26,54),(0x14dfbc0b5973c8c7077165e,28,55),(0x515f9d3ecb054236ee67c40,29,34),(0x30f0f87ae8c19ae33bcb66c,29,58),(0x3600267fc97a627f433ce2,30,58),(0x15fe71a5a965b0424b4f222,30,62),(0x206b0800bb39772208dc7a6,32,59),(0x583b0439077589a234b9fd4,33,54),(0x144ddbba216a192409bf26,34,41),(0x186ed20a552381273b75ad4,34,57),(0xfd2ef46e8d87485f8a19ba,35,39),(0xb41932ff22cce8d15359c2,35,41),(0xad78a174372d014e7d73c4,36,38),(0x1894d841c2c86c06271f748,36,51),(0xce929208cd9211552c82,38,39),(0x697ef320639c4c380f1a6,38,58),(0x32bbc29181f8cdfd43e927,39,51),(0x7446530472ccfee4686115,39,54),(0x63e6ee7055924e84cb1704,39,55),(0x47eacdbf1da6fd0f113925,39,57),(0xa8972c383a5721f4fa419,39,59),(0x2d63321982e4548eb64ea2,39,62),(0x2fcbfbd08b5f9557382e9,39,63),(0x1de30f490ed9f070aa591,40,40),(0x57b197f3a2b4ada913554a,40,48),(0x31710498193edfc6610fde,40,52),(0x2f29d37db7bc2109ed57bd,41,55),(0x4a11d740a3d7799195a8e,42,54),(0x19886045322203c2b11ff,42,55),(0xbcb5989f933db2791423d,43,43),(0x59651d71a1b9d97694520c5,43,45),(0x349b627404e1b75baf26e54,43,55),(0x84def9b2282be2eba21e22e,45,48),(0xa7c24ef2d3fc71e852d70bd,45,52),(0xd5fb351607eecd2dd59655d,45,59),(0x1b6dcb5d21fa1bf7bafb469,48,48),(0x4a2b18ef31e7d0860e3c0a9,49,60),(0x16d590e9baeccff820fc8ef,50,54),(0x1a10983512df593204838d7,52,59),(0x125dd33f7f751f2c382acc31,55,55),(0x48903c24e843fe18cbe4573,56,62),(0x65ec6d1a603f0e4d399615,59,59),(0x10ea49565127fb40050df9e,59,63),(0x602b996adaec2734c202939,60,61),(0xb3fd5f69cec752c391ffaba,63,63)]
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
theorem conclusion : AffineWireTree.Solves t12256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12256

namespace W113Vega13.C00.N12257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2d4923861d3e546294c7300,0x1001010110002,[.raw 2 0x1f775ff 34 0x13f0201af3b04f13a03c23604f13403c23201af2c042a0b2701962101b41f099715]⟩,⟨2,0x3d9d3facde88458d6a96a58,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13f02053b2d3a0a38053705360a343232053002275a230c210420121e5f1b]⟩,⟨2,0x26a17a796ad98964057c18a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x2fddfcda4981b484d2f290c,0x2000100111100,[.raw 2 0x3fdf55f 30 0x132020a3f3c3c053b323a0f3737360a30322d692b03271210120d01d719]⟩,⟨2,0x3a18b156a24a2442022b6e2,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x1dc63f8b9647a8775ddc366,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x581788bffeec84bb204dc2,0x110001021011,[.raw 2 0x35fdf75 27 0x1370203040a3f053e0a3b32390533372c0229021b021932187d15]⟩,⟨2,0x25a2005f08dbb8ac8b7193e,0x2111011000011,[.raw 2 0x3575ff5 30 0xa3f3c3c053b323a0f3737360a30322d692b03271210120d01d719013202]⟩,⟨2,0x61147ec2d22849a998359c,0x1101002011011,[.raw 2 0x177fd75 6 0x13502013e02]⟩,⟨2,0x473d4aebcfd08e66097d470,0x110101000112,[.raw 2 0x35ddfd7 30 0x3c3d5a3b5a3a1e363c343c301e2d5a2c012a0a210c1f01cd17013f020304]⟩,⟨2,0x102de2d5f64f31ce5ee52e6,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013f013e013b040308]⟩,⟨2,0xc1360abe8f8e0050a0378,0x110101021110,[.raw 2 0x35ddf57 25 0x53b05381e370535053405300127062104200c181e15013f02]⟩,⟨2,0x319065f353721a3b19f592,0x1101000210011,[.raw 2 0x177fdf5 19 0x13f013b0138013502230222020d013e020304]⟩,⟨2,0x7f6d1572d6b452646b2b3a,0x110101201110,[.raw 2 0x35ddf57 31 0x53b2d3a0a38053705360a343232053002275a230c210420121e5f1b013f02]⟩,⟨2,0xa64f83fcfe96e0534f355e,0x110101200110,[.raw 2 0x35ddfd7 33 0xf3e143b323a283705341e320f312d2c012732230c1e021608145f1b013f020304]⟩,⟨2,0x110ac806a9e2e90c877bb8a,0x1010010000112,[.raw 2 0x1df7fd7 16 0x13f013b013406013e01380136020308]⟩,⟨2,0x9b71500f860a3ef75be0e0,0x1010010001112,[.raw 2 0x1df7f57 16 0x13f013b0134020308013e0138013606]⟩,⟨2,0x1f5077f4b8479d56f9c322a,0x2010010000111,[.raw 2 0x3df7fd5 33 0x13f013b013406193f193d4b3819361932322e192c0128042732230a1864037d19]⟩,⟨2,0x16c13b1bb2e8ee43597dcc6,0x1101000211001,[.raw 2 0x177fd7d 8 0x13602013e020104]⟩,⟨2,0xaa6627536ace4a6274894a,0x1101000111002,[.raw 2 0x177f57f 29 0x136020f3e053d053c0a3b05380a3405320f30021f021d021b04191e19]⟩,⟨2,0x4ac0bb1cb6a1aa49bb7e424,0x120001010011,[.raw 2 0x37fddf5 14 0x13702013f013e013b020904030a]⟩,⟨2,0x25af9ebb648d4f67881832,0x1020110100100,[.raw 2 0x1fd77df 14 0x13f013e013b0203080133020304]⟩,⟨2,0x98ba82ec81c3a2f20d2aee,0x2001001110001,[.raw 2 0x3f7d5fd 10 0x13d02013b0207020306]⟩,⟨2,0x1132964b7f7593db2f78434,0x1101000121001,[.raw 2 0x177f77d 29 0x13602193e143b0a384b3714340530052b0127061f041d061924182d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12257.length) := [(0x297cbdf6450c188dc776912,3,40),(0x17df3f226ff7581e3d2b7ec4,13,35),(0xeb0e8cd7d031fe6877e4af4,13,52),(0x6ce57ce425c43d334e631b2,13,54),(0x370c026f77abc92580234a,13,61),(0x448a889f3c24bbf298b272a,14,52),(0x73f647a572e1ca849efa782,14,59),(0x42c50e8f90cd9d9ecdab514,15,54),(0xa3d03dd336dcc590e91f8a,15,59),(0x16e95c69de015c8234a8d00,16,54),(0x12b120ed265d2b9da83ee38,16,59),(0x1b58cc9dfbb71578371b23c,17,50),(0x23ebced0c4e185018b85b8,17,55),(0x804eebb3838581294617a30,17,59),(0x16074ad785d91a013791140,18,24),(0x35e41a22184a6690e17fc74,18,53),(0x48b412dcc093f04eb25e1f0,18,60),(0xcd2e6d2c9836394a50a6288,19,55),(0x43e27113884a5f2ec488b0,21,39),(0x7a2eb06c8a1fa75405c6c3a,22,52),(0x43273efe95dc8d67b8ef84,24,42),(0x77da080bf8e076a25a7b838,24,47),(0x27894f169b85500ead1e8fa,24,61),(0x63faf9bec70b98affe8f1f2,24,62),(0xb7798ea4a929047b7a1924,25,25),(0x37ed9e16ac22ea48d43bde8,25,29),(0x7f95267d1c84b6b4a10c00,25,39),(0x51a5784c6b338397df0f10e,25,54),(0x21fa4f91052a17f0220595a,25,58),(0x6f5b7a8f59589b3bb6854bc,25,61),(0xa1d31f49bdbb40b82eecc0,26,39),(0x72100e4ee50fe737b8e75b2,26,54),(0x4ca7936ce60050c994a805a,26,59),(0xfe742ca92bbde2e4afffa6a,27,58),(0x19e689dfe85fc84a7bc1c38,28,30),(0x34381e8000c7e5ee5f3fa3c,28,55),(0x35c79ec8d9f0d938e785060,28,56),(0x9c0f42e5ba130d37eeb4e4,29,30),(0x73a06b9cc553f2d479a05c,29,44),(0x2dfdd63d2af1230df185156,29,56),(0x19c91137f02a02a292cedb0,29,62),(0x25054b9df859273f9c1f96,30,39),(0x25e9550998210be4dd35f94,31,31),(0x14900a8045c2b2a1fc0c548,31,46),(0x16acc3cf76be1e23bed3c8,32,32),(0xbaec175225f4450666df5a,32,39),(0x9a4f8a71cf7f0be3bbb953e,33,55),(0x86cea1474f5dd28a44dcdca,33,59),(0x830ec38e0ff2b85db982fe,35,38),(0x75431871bf02626c8eaa80,35,39),(0x15883e52a4a629d99216940,35,41),(0x25c1140ba6c947a02eafd98,36,38),(0x83374352f19b82bab31d05,38,55),(0x27f56cb4ac4f1377816370e,38,58),(0x11423054c7198f4e8fe4e5,39,39),(0x47acacb63d99465ba08618,39,44),(0x7bdd35c7978d79cab0b340,39,50),(0x541e6a938b9f75e8ff50d3,39,52),(0x6e77ecbe6ed78a31408c4,40,52),(0x14bab992c67d64a223d18c9,40,55),(0x1fe41776caa5115fc85f79,40,60),(0x109fafbd5a1a83e39bf8054,40,63),(0xd30ddb7b7e2a97deaae8b0,41,52),(0x8b7b84fd2428617f13d560,41,58),(0xebd0c48dadd9b82fe96f19,42,48),(0xb1095ba919c885d2ba1aea,42,59),(0x13a1f8a7ee0eacfdb78e53a,42,63),(0x5ca4e466dd94fa063cd7dce,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12257

namespace W113Vega13.C00.N12258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,51631,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x26d88,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,10206,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x4416c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,53959,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x1d8ba,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,54344,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,44743,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,38984,0x1101000211001,[.raw 2 0x177fd7d 12 0x13602013c012c012b020708]⟩,⟨2,0x1a803,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,78566,0x1101001210001,[.raw 2 0x177ddfd 12 0x136012c012b06013c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12258.length) := [(828,0,0),(1362,0,1),(1953,0,2),(1090,0,3),(1705,0,4),(1772,0,5),(1578,0,6),(1360,0,7),(1809,0,8),(1524,0,9),(2327,0,10),(1862,0,11),(2464,0,12),(976,1,1),(1669,1,2),(2068,1,3),(2189,1,4),(1932,1,5),(2212,1,6),(2034,1,7),(1267,1,8),(1840,1,9),(1875,1,10),(1614,1,11),(1846,1,12),(1262,2,2),(1392,2,3),(1759,2,4),(1236,2,5),(1477,2,6),(1492,2,7),(1600,2,8),(1513,2,9),(1653,2,10),(2022,2,11),(2662,2,12),(1082,3,3),(1789,3,4),(1758,3,5),(2094,3,6),(1252,3,7),(2248,3,8),(2479,3,9),(1942,3,10),(1951,3,11),(1876,3,12),(0x21a11,3,24),(0x2e918,3,29),(0xb3cbc,3,34),(0x3339f0,3,35),(1177,4,4),(1223,4,5),(1009,4,6),(2061,4,7),(2037,4,8),(1965,4,9),(1853,4,10),(1682,4,11),(1869,4,12),(1145,5,5),(2170,5,6),(1216,5,7),(2702,5,8),(2502,5,9),(1866,5,10),(1975,5,11),(1286,5,12),(1380,6,6),(966,6,7),(2353,6,8),(2594,6,9),(1681,6,10),(2130,6,11),(1346,6,12),(466,7,7),(2732,7,8),(2346,7,9),(2324,7,10),(1741,7,11),(2238,7,12),(0x28849a,7,43),(74352,7,52),(0x74631,7,54),(546,8,8),(1229,8,9),(1941,8,10),(1492,8,11),(1400,8,12),(834,9,9),(1781,9,10),(1498,9,11),(1234,9,12),(0x152bc1,9,25),(862,10,10),(1819,10,11),(1386,10,12),(933,11,11),(1901,11,12),(0x3e56f6,11,60),(1014,12,12),(0x7a82a,15,54),(0xcad9f,18,55),(0x22391,19,55),(0x243cb,22,55),(0x2e95e,23,54),(0x1fe9f,24,25),(0x12b9d8,24,60),(0x86e62,25,34),(3664,25,40),(92663,25,48),(17152,25,52),(1390,25,54),(60550,26,54),(0x20033,29,60),(0x87699,30,55),(0x18d03,31,54),(0x4e897,34,52),(0x348b9,34,60),(0x3557c4,35,43),(0x70f2b,35,46),(0x27da4,35,50),(0xc1fde,35,54),(0xce473,35,55),(0xf54fe,35,59),(0x1b40fd,35,60),(2205,36,38),(9656,36,40),(0x244fa0,36,51),(0x25d6c4,36,52),(0x21590,36,57),(5328,38,60),(18893,39,43),(41915,39,47),(39303,39,50),(54525,39,52),(21958,39,58),(38840,39,60),(8439,40,48),(956,40,53),(915,40,56),(657,40,59),(27422,42,55),(0x496df,43,43),(0x7edfb,43,48),(0x4ed1e,43,49),(0x17555b,43,51),(0xb3ec6,43,52),(0x43519,43,55),(66774,43,56),(0x82e76,44,54),(0x22f4e,44,60),(0x8f4e1,48,48),(72168,48,52),(0x8aa67,51,60),(0xb1b5f,52,54),(0x119658,52,55),(0x5b21f,52,59),(0xdb9c4,53,54),(0x5cc28,53,55),(0x3774a,54,54),(0x24e1f,54,55),(0xddd45,55,55),(0xa9c52,55,58),(0x5be4f,55,60),(0x3ec2b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(594,![28,-21,23,-16,-40,16,21,-15,-4,-16,-10,16,6]),(451,![40,-13,-13,-24,5,10,-36,28,22,-11,5,-8,-20]),(510,![1,-7,38,-13,18,-34,-33,4,-24,-31,2,-2,40]),(64961,![1,0,4,0,-4,0,4,-3,-2,0,-3,2,1]),(255,![40,12,-9,1,-14,3,-9,17,26,14,-19,7,-34]),(565,![15,-13,10,15,7,18,13,40,-36,-29,-8,-8,-11])]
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
theorem conclusion : AffineWireTree.Solves t12258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12258

namespace W113Vega13.C00.N12263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x609cbc1cc1d66041c6872,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0xbb1808175bb41d1ca32,0x111211000011,[.raw 2 0x3575ff5 13 0x13e013a013001250209013202]⟩,⟨2,0x946571d70a98749ad5da8,0x1000200111100,[.raw 2 0x1fff55f 13 0x13202013e013a013001250209]⟩,⟨2,0x3641f5b1adbd927934814,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb951c41926c110bbca6d6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x5f5beb73b1fbc738f3f4e,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013902]⟩,⟨2,0x11e96d295dba97b47a1a2,0x1010110101120,[.raw 2 0x1dd775f 19 0x5320530052b02200219021404100f0f013f02]⟩,⟨2,0x73a8f912caf056a9b29a0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x88ed21c35af8f7f5a0de0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x4afa2ed0aaa5f738c1010,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x354cd6c75a8168390ae9e,0x101002010011,[.raw 2 0x377fdf5 10 0x13f0201340132012506]⟩,⟨2,0x1605cbc91ddbe8ccd693a4,0x101001010021,[.raw 2 0x377ddfd 19 0x13f0205320530052b02200219021404100f0f]⟩,⟨2,0x3728d6fceb04b0e65ff56,0x101001020011,[.raw 2 0x377dff5 30 0x13f0237373c323c30462b01280a221a200c1924180a150a14300f01b419]⟩,⟨2,0x3ea80ab501e5e55d46914,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12263.length) := [(0x14d96567fb011a37be60b4,14,43),(0xbf3d5a751a0060d181d76,14,45),(0xb65c74bd39c6f0e8c79ec,14,55),(0x800ec4a423f8ac9439b34,16,36),(0xe403b16e3bddd2e51ecec,16,48),(0x1536df3c911a70ca2e33a,16,50),(0x3b6595f869b68fc161969e,16,54),(0x1359da76883b03922cc088,18,36),(0x845b14a342eb702ea9e70,18,50),(0x6caeaaa3c382338099e04,18,54),(0x20b999500c7dcc6230b958,18,55),(0x6135427ba1fcae72a3228,20,34),(0xe76d56ccecf0ae1c24d76,20,48),(0x103c027b58f8c0ece76f80,20,58),(0x2cd10488ff629ec131266a,20,59),(0x1644281a7decbd2cd2f3d4,21,35),(0x645f108bcb5fd01611d34,21,63),(0xa28ec092980c2fcf1ff22,22,43),(0xae6c8d0504dc411f6b28,22,52),(0x3670460e873529f3d159f0,23,34),(0x25af4e85a3320cea4fef0,23,47),(0x6b0dfa45432db94be9e98,23,63),(0x5088c9a9ce7991d4de3e8,24,24),(0x107c5eef0641389391010c,24,58),(0xfa92c6998d5f2e2122f40,25,54),(0xc3f6e59ffbbee0ccae62,25,59),(0x1449ff3dc1b48d7d17ea5a,25,61),(0x4d60a020c158089e9b7e2,25,63),(0xf11e1fa6156e835b7b31c,26,34),(0x2f14b2fc6665a67b6ef6a,26,54),(0x1d9a39a32d75b3954a012,27,43),(0x233324c0052c140f810bc,29,58),(0x271314b0d0181f073f05b2,29,59),(0x15efcc5d162efcc3e68262,31,52),(0xad54c9a736e957361ea7a,31,54),(0x18cd41f27ca3e239039700,31,55),(0x20fd58562ddaf50642cff4,32,55),(0x1f2d94895d1cc93496bdd8,32,63),(0x5cf1f923ad3fc5cb3adec,33,34),(0x28394de668a1c2465fb74,33,35),(0x2f2287e615e54d3d846dc8,33,36),(0x36e654a16a8935dc7800a,33,54),(0x70592957fece3a985bde8,33,55),(0x15e88d649266ad51759fb2,33,63),(0x1c598b20b57e97b23e494,34,38),(0xbbfc3946fd0ba812484a,34,41),(0x759392b67631da35c946e,35,39),(0x84c3085b0db676de9838a,36,39),(0x21baa4a5c4560f419dcb6,36,40),(0x843394e07278dc71bc2d,38,58),(0x297bc6dabffa8c013482,39,39),(0x26adaa1f401110665239c,39,43),(0xcfc5584644b241c1eb4f5,39,50),(0x2617ded267620f673dca5,39,52),(0x676c39396ac65dac7bdf5,39,58),(0x68c8722f995a4ba8feed,39,59),(0x12287a3b400d99dfb97ca,40,43),(0xb62aa2a5c8ddeb9dacb3,40,46),(0x292074666ffc39a116d9,40,48),(0x55b96385dc2e95ee59b21,40,50),(0x15fb486e22c3bf64cab80,40,52),(0x2ffb69eef95bc8c0222c5,40,55),(0x5dd5e51e7eb46df21ae3d,40,59),(0x104ac99378057d1736113,40,61),(0xe2667b8166c720fd51d7,41,48),(0x3b3a7b73a368125e10726,41,58),(0xe76071d641ba73db2d8a,42,43),(0x3194173c52d56051cb4c1,42,48),(0x85d86d7f0b83cdf937dd,42,50),(0x20e80987478d0aba2ed59,42,55),(0xb6070fd05d3a280cac67,42,57),(0x12204614e1f401433e3a35,48,48),(0x31e70c228714d0b485bfde,50,54),(0x1c2f1a4601befe9184230c,52,54),(0x14f9640c5f216fa9727500,53,54),(0x9bbf59123c6a71caaecc8,59,61),(0x3e928f254ec68834d439c7,60,61),(0x351e61c6a0edd62fa2052,61,63)]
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
theorem conclusion : AffineWireTree.Solves t12263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12263

namespace W113Vega13.C00.N12264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1fa8f219ea44eec71377b060,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xa241f42e5c336c3e66bfa98,0x1000200111100,[.raw 2 0x1fff55f 13 0x13202013e013a013001250209]⟩,⟨2,0x11ca345e84242d30dbe0e606,0x1000100121100,[.raw 2 0x1fdf75f 38 0x1320204f13e4b3b01963903a93702933301c8304b2d05290628132601962214165a1407cf1b]⟩,⟨2,0x1637477d1904fa007eaf836,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x28e42cf9b1577f766a4c44a0,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13d02013f020b04]⟩,⟨2,0x1eb37c7ea7a1e75b8f79098,0x2101001010011,[.raw 2 0x377ddf5 8 0x13d020b04013f02]⟩,⟨2,0x10bb192b67a427892fbbfdc2,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13902013f013c012c06]⟩,⟨2,0xa0284f6013173e84bbc686,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xb202d8a2d9aed96595f45d2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xbb19164855e4e2db9d0339e,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0xc6557814cafab6747e8ba0c,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013f02]⟩,⟨2,0x1f1ac9a6419893cf51b3708,0x100102111100,[.raw 2 0x37df55f 10 0x13f013c012c06012b02]⟩,⟨2,0x1391309fa8656e35bd59a0e,0x100101111200,[.raw 2 0x37dd57f 10 0x13f013c012c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12264.length) := [(0x3da77a77d80446f63129221a,14,43),(0x5a140ecfd5e14832db64be,14,55),(0x2d053fd09b5aeb40f3397da,14,61),(0x8956158f830b5e07dfb8594,15,54),(0x251982c3ae202674b05b0d80,16,48),(0x116be6ce857e459a898a420c,16,50),(0x985cbd8adb5ce0a201f6870,16,52),(0x6229dbbb5e5ea68477508fca,16,54),(0x9d7b82cfc953d8b152275b4,16,63),(0x4007848448fe8288e73177e,17,61),(0x1efac29ebac78267b49d9ee6,18,54),(0x51f53b2d86cb631fa73c5006,18,55),(0x5eee328f02d8508ec2987ca,18,60),(0x1585714a73718f1516ac7268,18,61),(0x6206e13058f7966c415fe0d8,20,34),(0x3d387f7366daf093e5b9122,20,48),(0xd77fdde09a1d08addbe94e4,20,59),(0xe9d3c7c0b61aa4f3452bc92,21,54),(0x529deb1d8615e2623a15f22,22,43),(0x7748f243dfe8f37e86b65c8,22,54),(0x10fe25a69c4d78f731bc0244,24,24),(0x342581364dc18ab2b76f6f84,24,34),(0x41073e98459b28536f58e54,24,40),(0x18e73f057838be2151941e36,24,58),(0xeecfcf20a33d9f6e5e8b528,25,35),(0x2cf49e4f98e766d2e4f3c98a,25,52),(0x18306e1a72a34119b6da6b6c,25,58),(0x10de5e7748aad6a99afa9786,25,59),(0x1e09e038284a523aba0551d2,25,61),(0x1918f03a81bef8293627d52c,26,54),(0xe25875422f3fce29afe8f36,27,58),(0x11d259f80607afcc168e19dc,28,61),(0x1277e1b6856332f3dba1d62a,29,58),(0x1de07d0f077d4bb6cb9d40cc,29,59),(0xa1d073512438357ca036700,30,48),(0x141c6ccbdd6a042786bee332,30,50),(0x140fd2603d54e2be56a5bde4,30,58),(0x2451e6c5128847bb2fac9c04,31,35),(0x7dfb9f275132c3b08f960b0,31,52),(0xc75b0fee97a8bf691182c1c,31,55),(0x100ea97a07252d5d267f0908,32,36),(0x2354444afc68c763652d3fce,32,55),(0xc473ee66ab45c71ff641634,33,54),(0x391d8729db9a303b16b9268,33,55),(0x6c6e1d96aed6064c96fbe9e,34,38),(0x3d761513346a9b6c72d0bc0,34,39),(0xc6b726f04131360babfda62,34,40),(0x212ad0fe6b2c90a694b1778,34,41),(0x429df2e329a61b903501984,34,42),(0x7a58fe5a54a12f5a1654710,35,39),(0x92a10ca6222742b59b7de10,36,39),(0x4890b161d373b72f4bf000,39,39),(0xc7bdfa52fbe06b604bb4f02,39,50),(0x909a6be0bfe20a7ecb56e0,39,52),(0xa07d49691063a7c38915525,39,58),(0x5c155d09a963ef7a7d71666,39,59),(0x1908bd7a3baee8ba9ee84ba,39,60),(0x4ce3233d0ec04e9ae146418,39,61),(0x2aa3b409374840111b55a,40,40),(0x7aebddda4a89afeb2431b2,40,47),(0x7d33dad5fc973d4b4e327a9,40,48),(0xcdfd0190431bbf55ce739ed,40,55),(0x52c0775176c1fae379579b0,40,59),(0x1b4b54485148d64e503ed2,41,48),(0x27acd5ac8194fb2b4413a0b,41,58),(0x2bf72feed6e78606d14cfe6,41,59),(0x7427b4bdcf0405f68dddcfa,42,48),(0x17c01e18375a995cb5eba87,42,49),(0x69630422b6916cb77ee503c,42,55),(0x77284642560f6b3d4fa4a3,42,57),(0x200aaa7c58a78f5cb145b48,42,61),(0x148a7bffb1a7071ffc5a911e,47,59),(0x67ac371163e792388e5d0ca9,48,48),(0x1437cba699c78c1b061a3cb4,49,49),(0x573180ac351ff0f298410259,52,55),(0x40a5ba0e36f13d70a75c38c6,52,60),(0x7296b5cf1145a6d2cbd8f089,58,62),(0x5c50b5ae41fe7b3170b06058,59,61),(0x394435ef976d98763b000955,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12264

namespace W113Vega13.C00.N12265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4ae1dc2ab82cdef2cf2fca74,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x3339df45a21f88887ae8a55ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x123b0f5d899f1643a99d8a290,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x73e748105f7ecdc5016e4d3c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x19dce851049ba5824a719fac0,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020a3e053c053305320531021d061802111411]⟩,⟨2,0x5535efbd177ea0caaf6df68a,0x2110110101100,[.raw 2 0x35d775f 10 0x13e020b020706013d02]⟩,⟨2,0x2512ff50a39f8ff54c2e94c8,0x100102111100,[.raw 2 0x37df55f 27 0xf3e193c053b0f360a3405320a2e372c041f081e08184617012b02]⟩,⟨2,0x4b518e506327059ab2c0d7244,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13d02013e020b020706]⟩,⟨2,0xd307a02bd73ac8d3e5408d92,0x2101001010011,[.raw 2 0x377ddf5 10 0x13d020b04013e020704]⟩,⟨2,0x1861a343cc42ef0e72f2f64,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x283d4d67a0eb7f7424b619c56,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x18d72119f96efa11a6b66ee32,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x1843ff354d31535b4fe8006a4,0x121001010011,[.raw 2 0x377ddf5 8 0x13302013e020704]⟩,⟨2,0xc2d567340c8408c2259f4e4e,0x1011010000211,[.raw 2 0x1d77ff5 27 0x139020f3e193c053b0f360a3405320a2e372c041f081e08184617]⟩,⟨2,0x136c87e2d0761e5257b3576a,0x1101001110002,[.raw 2 0x177d5ff 10 0x136012c012b06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12265.length) := [(0x12a58401a592c170b677245b0,14,25),(0x2ef54046e773c0e195b2df282,14,43),(0x217039b85db6a03a9b0267240,14,45),(0x2bc94c87dee6829520aba9002,14,55),(0x427b27f5eaa286ce219b6e828,15,34),(0x272279df7bbbbd55859c7422,15,54),(0x250ede38d7fad69662fbe8a88,16,16),(0x28dfaed8bf5611122d4684a44,16,48),(0x64c747c83dffdb6c5f0870656,16,54),(0x21f417531ed11f7663d1d4c3e,16,62),(0x1473c66186be5ea0c8eb32b10,17,35),(0x8afcff729786461ddf6737d8,17,62),(0x11faf850b01134c2bbbcbd6c4,18,35),(0xa1c94b328c02a01cf2e05679a,18,55),(0x4a307c36dd9870e9f5e11c586,18,60),(0x1c16371a2832a99ad7a82982c,19,59),(0xb5c606834539e34b443e513c,20,34),(0x155a7527f4c9a6bb4a76ef8d8,20,59),(0x20437e05371a90f27b5212992,21,60),(0x475dc98db6933f3d5cbc4e922,21,61),(0x333c6f7debbe297b5ca3138ca,22,48),(0x280f5207ec11c77812e520492,22,59),(0x9a7f0f243672617acefbb788,23,29),(0x3c600bc868152d11fa9547b0,23,54),(0x2b543d5b8ef2ed7e5fb4a7034,23,59),(0x40ccefaad93046051072ad76c,23,60),(0x2568077d94df6208e501d5ac0,24,24),(0x5a17d687e576fa85d2d72380,24,29),(0xce82ae1f44eea7f2d4583610,24,40),(0x3e3ae47ee21ca104f040d7c0,24,41),(0x76de6511b877b8f18b857bc,24,42),(0x5bab6909ceaedc1f17c072f4,25,29),(0xa7c131855281af18004ef10e,25,43),(0x473b95f3616f0c96b9bbc997e,25,61),(0x62e52cc45e34fab37db176198,26,54),(0x2452a78864224ca7d7b3dea6,26,59),(0x6ccbbaa2b060d3ab5625bca6a,26,62),(0x124258b496d06724b28186b54,27,27),(0x224f6f05dbf3f97ea3568a4,27,42),(0x536f11ddeb4df8fe4d19159de,27,48),(0x283c28397e44d650c61049b20,27,58),(0x235f507db451e3e4ede450a9a,28,61),(0x33086cb33a9c65fdb0bc7b770,29,44),(0xd19f249bc3962b8be0483a46,31,55),(0x2fd91458db38ede3f24776c88,32,60),(0xc8daaadba6894bfc9b530190,33,35),(0x1929710d7ef440c26a7a229a4,33,54),(0x16b2849166a263bc79af0489a,33,55),(0x3d3e96fffa8a937f5ee368,33,60),(0x6b1a4380a88c987eddc997d0,34,38),(0x7734b1d7843222620e624a20,34,39),(0xa11f1869ac4b021cfb5d4fc2,34,40),(0xfdfc68eb43c69674afacad78,34,42),(0x74669e8a427f149f54bf796c,35,39),(0xcff774a8081ff00cb8306c6,38,44),(0x1a7c87a67c8e84ef36626509,38,61),(0xa1c7a4f98773fda71383d34c,38,62),(0x35654ccf4e67ad0894b357d4,39,44),(0x60085ca4289a1db60171a2b8,39,49),(0xd72987e0d071c5de8cd516af,39,58),(0x94f16debdc5581bb86f69b1a,39,59),(0xb1928d79bccc353c94550219,39,60),(0xc9b5baabdfe481ee7f85b485,39,61),(0xa071577b241bbf637805d457,39,62),(0x6b9c01fce393a55ebe348867,40,48),(0x78c1f32f11bf5d88a4d5ff99,40,54),(0x2168d68017e374907e33ffb9e,40,55),(0x2b6803d21a8ced54baec1a00,40,57),(0x6490b694e4d465dca851ea9d,40,62),(0xfcc5f5fe8ca062a3c78bc92,41,44),(0x3580840fa343967b5c4ce4e9,41,48),(0xa4634cbf35b81c27a7da2f54,41,58),(0x1255d11771aba48999d10d3ca,41,59),(0xdd05c1a31b54b9a173b0a5e6,41,62),(0x11efccb6ab7cc117cbd0eecb,42,48),(0x414315d644a662c7a21e95e2,42,57),(0x2e52152ac5c32fc4e3fab9e9e,52,54)]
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
theorem conclusion : AffineWireTree.Solves t12265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12265

namespace W113Vega13.C00.N12266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x58a7e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x18b44,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,96390,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,48352,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,74459,0x110110201100,[.raw 2 0x35d7f5f 25 0x13d02053c0f3a05370533193205310a2b1423081902111e15]⟩,⟨2,0x27df0,0x121001010011,[.raw 2 0x377ddf5 10 0x13302013d0132012b06]⟩,⟨2,30454,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x53c0f3a05370533193205310a2b1423081902111e15013d02]⟩,⟨2,0x1df57,0x101201010011,[.raw 2 0x377ddf5 10 0x13802013d0132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12266.length) := [(5796,0,0),(9935,0,1),(9920,0,2),(11847,0,3),(11548,0,4),(11018,0,5),(10301,0,6),(12308,0,7),(11739,0,8),(10860,0,9),(12580,0,10),(11010,0,11),(10470,0,12),(0xfcdc8,0,55),(5800,1,1),(10833,1,2),(11264,1,3),(11087,1,4),(11509,1,5),(10916,1,6),(10535,1,7),(10892,1,8),(11399,1,9),(11959,1,10),(11185,1,11),(11589,1,12),(4872,2,2),(12101,2,3),(11108,2,4),(11366,2,5),(10741,2,6),(11446,2,7),(11343,2,8),(10922,2,9),(13108,2,10),(11442,2,11),(11340,2,12),(5356,3,3),(11741,3,4),(10397,3,5),(12128,3,6),(10953,3,7),(10928,3,8),(11943,3,9),(9037,3,10),(10433,3,11),(10369,3,12),(0x82826,3,54),(5040,4,4),(11039,4,5),(12266,4,6),(11466,4,7),(11167,4,8),(9992,4,9),(10314,4,10),(12346,4,11),(12056,4,12),(5821,5,5),(10176,5,6),(10625,5,7),(10992,5,8),(11148,5,9),(11777,5,10),(10971,5,11),(11327,5,12),(6315,6,6),(11270,6,7),(11046,6,8),(12396,6,9),(10212,6,10),(10456,6,11),(10228,6,12),(5888,7,7),(11391,7,8),(11206,7,9),(10272,7,10),(10776,7,11),(10362,7,12),(5634,8,8),(11070,8,9),(10797,8,10),(10977,8,11),(10871,8,12),(5014,9,9),(10628,9,10),(12456,9,11),(12318,9,12),(4945,10,10),(11194,10,11),(11720,10,12),(0x2dcbe,10,54),(4912,11,11),(10046,11,12),(0xb9bde,11,35),(0x43a873,11,50),(0x2897f5,11,52),(0x31cb6a,11,58),(5256,12,12),(0x21be9,13,54),(0x1f556,13,58),(0x68b70,14,35),(0x3a212,14,54),(0x5ac69,14,55),(0x44eb9,16,54),(0xb5518,18,55),(0x1d147,24,34),(0x3eaef,25,34),(94372,25,47),(0x5e5b3,25,50),(0x4d07a,25,58),(0x25a0a,27,58),(0x3a6b8,29,60),(0x28cda,30,54),(0x50ae0,30,58),(60664,31,54),(0x277bd,31,55),(0x425d3,31,58),(35195,34,40),(0x3a9a5,34,44),(0x1095a0,34,49),(0xf3817,34,56),(0xdd2e6,34,59),(0x359b95,35,36),(53163,35,39),(0x2587e,35,43),(0x2e7a6,35,44),(0x174b67,35,45),(0xc4937,36,43),(0x2f9560,36,52),(0x5f03f,36,59),(0x94700,36,61),(0x3236d,37,50),(98250,37,52),(22440,38,54),(36588,39,50),(57491,39,52),(28188,39,54),(57028,39,58),(60360,40,55),(18238,41,58),(10628,42,52),(0x45a81,43,43),(0xd9a6b,43,45),(0xc4fa0,43,49),(0x9f5af,43,52),(0x114d38,43,59),(0x313db,43,61),(0x5692d,44,55),(0x4c450,44,58),(0xacdbb,45,52),(0xc2cfc,45,55),(0x29558,45,58),(15969,46,54),(0x127eb8,49,60),(0x9c7a0,50,55),(0x1c8d5d,50,60),(0x1c8013,50,61),(0x73247,52,55),(0x50ef8,52,61),(0x5dc0b,54,55),(0x218dd,54,60),(0x31c5c,54,61),(0xc7c0a,55,60),(0x7abe6,56,58),(0xd7020,57,60),(0xd8b22,58,60),(0x65328,59,59),(0x173add,59,60),(0x5f802,60,60),(0x5e807,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(629,![24,10,21,-5,-40,5,22,-1,-2,-38,-36,35,34]),(309,![24,11,38,-37,15,-4,-6,-16,-8,23,-40,-25,-17]),(1337,![40,-24,-3,-5,-1,-3,-20,27,14,-15,7,-2,-15]),(6,![2,-14,-9,27,12,-24,40,17,4,9,-30,-2,-15])]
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
theorem conclusion : AffineWireTree.Solves t12266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12266

namespace W113Vega13.C00.N12269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,40846,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x28535,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,36079,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x26064,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x2548b,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,96029,0x1020110101100,[.raw 2 0x1fd775f 8 0x13c020304013302]⟩,⟨2,0x2db61,0x121001010011,[.raw 2 0x377ddf5 8 0x13302013c020304]⟩,⟨2,14894,0x101201010011,[.raw 2 0x377ddf5 8 0x13802013c020304]⟩,⟨2,0x24ef3,0x120101001110,[.raw 2 0x37ddf57 14 0x13d02013e013c013b013901370a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12269.length) := [(584,0,0),(990,0,1),(634,0,2),(1244,0,3),(543,0,4),(725,0,5),(612,0,6),(962,0,7),(1142,0,8),(977,0,9),(1077,0,10),(945,0,11),(661,0,12),(550,1,1),(808,1,2),(542,1,3),(393,1,4),(889,1,5),(892,1,6),(798,1,7),(942,1,8),(1571,1,9),(751,1,10),(1085,1,11),(623,1,12),(366,2,2),(1168,2,3),(1055,2,4),(760,2,5),(741,2,6),(1258,2,7),(242,2,8),(3,2,9),(1179,2,10),(531,2,11),(1659,2,12),(589,3,3),(951,3,4),(722,3,5),(663,3,6),(598,3,7),(1104,3,8),(415,3,9),(829,3,10),(729,3,11),(463,3,12),(0x264c42,3,60),(558,4,4),(1153,4,5),(1175,4,6),(351,4,7),(1304,4,8),(594,4,9),(450,4,10),(1134,4,11),(162,4,12),(320,5,5),(667,5,6),(1126,5,7),(369,5,8),(487,5,9),(1003,5,10),(417,5,11),(1447,5,12),(378,6,6),(1157,6,7),(263,6,8),(475,6,9),(1027,6,10),(401,6,11),(1563,6,12),(179,7,7),(958,7,8),(1301,7,9),(557,7,10),(1301,7,11),(261,7,12),(0x549f2d,7,35),(890,8,8),(1096,8,9),(978,8,10),(464,8,11),(448,8,12),(1020,9,9),(1022,9,10),(800,9,11),(960,9,12),(330,10,10),(1174,10,11),(400,10,12),(108,11,11),(1560,11,12),(0xf161f,11,58),(227,12,12),(0x1a028,13,54),(0x23472,14,55),(0x51cb2,16,35),(0x8c30b,16,54),(9948,17,59),(95149,18,55),(0xe6451,24,34),(58599,24,35),(0x5916b,24,54),(0x56ba8,24,55),(0x6ad38,24,59),(0x81ab9,25,35),(55505,25,45),(8431,25,52),(66375,25,54),(52495,25,60),(68408,25,61),(0x3fedd,26,54),(4668,28,54),(68875,29,59),(0x48a3b,31,34),(0xff881,34,44),(0x53f5d,34,48),(0x281c57,34,50),(0x994fe,34,52),(0x327328,34,58),(0x41cf6,34,60),(0xa7dd9,34,61),(0x240db9,35,35),(8040,35,39),(0x1f76c2,35,43),(0x9c594,35,46),(0x944c3,35,54),(0x71867,35,60),(0x30fb8,35,62),(18489,36,39),(0xaf44d,36,52),(0x155698,36,59),(0x2af606,36,60),(0x7ff55,36,61),(9133,39,43),(51117,39,50),(12507,39,54),(44527,39,58),(4327,40,50),(45292,40,55),(3783,40,59),(0x3fae6,43,45),(0x2558b,43,52),(0x291ff,43,59),(19536,43,60),(0xb2802,44,55),(0xbdfc1,45,47),(0x6b555,46,54),(0x2392e,46,55),(26425,46,59),(0x11c598,47,59),(0x2900f,48,59),(0x44ebe,50,54),(0x9d996,50,55),(0x2af6df,50,62),(0x1137fd,52,55),(0x1af443,54,55),(0x6bf17,54,57),(45008,54,62),(0x14801e,55,56),(0xd5edd,55,58),(0x59b15,56,59),(0x429df,58,58),(0x124665,58,59),(0x10e1b8,58,62),(0x1642a3,59,62),(17801,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(973,![0,6,13,-40,8,-4,-4,-17,-4,39,-13,-15,-6]),(290,![19,-9,24,9,-34,16,16,-21,16,8,-14,35,-40]),(282,![40,7,10,-3,-21,-15,-15,20,-15,1,1,-4,9]),(1913,![6,-18,13,30,-2,6,5,-3,2,-40,3,8,-6]),(185,![40,8,0,15,-31,-7,-11,-1,27,22,1,18,-32]),(1338,![14,8,22,-8,-37,6,8,9,-40,0,2,13,20])]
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
theorem conclusion : AffineWireTree.Solves t12269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12269

namespace W113Vega13.C00.N12270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xcdd56eaf532daed42920,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x48e94ef84da4bb31de53c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x630a6f0cf32bb9490e8c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x73cfa5cd3acf6ad3112c,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x272c67316841613188cac,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x7965f3c2ccadb374250c,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1348ea5f296c2c129d8e0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xe2a5070dae388180368,0x111211000011,[.raw 2 0x3575ff5 8 0x13a020704013202]⟩,⟨2,0x3cfed98c1f5bb7f6ba458,0x1020110101100,[.raw 2 0x1fd775f 8 0x13c020304013302]⟩,⟨2,0x5cd0e2402f5528cd08ac8,0x110101001210,[.raw 2 0x35ddf77 23 0x13d020a3e053c053905370f36052c021b021906180f13]⟩,⟨2,0x1297151fb70148315ea3c,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x15cbcc3a6a8c01e0c7e00,0x1001010110201,[.raw 2 0x1f775fd 23 0xa3e053c053905370f36052c021b021906180f13013d02]⟩,⟨2,0x13d53eaac331e01a890,0x1100100111200,[.raw 2 0x17df57f 10 0x132020b04013e020904]⟩,⟨2,0x1388a1d5088a621c2affc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xef39c38ae76ad344f53c,0x1101000111002,[.raw 2 0x177f57f 31 0x1360201963e0a3c23321930022a01275024121f221d041914180a1701b919]⟩,⟨2,0x2b4a5a11a48bbaa430410,0x121001010011,[.raw 2 0x377ddf5 8 0x13302013c020304]⟩,⟨2,0xdc7978e28977b5b94764,0x1101000121001,[.raw 2 0x177f77d 22 0x136027d3e4b3d0196370329022732240a1d64187d11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12270.length) := [(0xa344730a257c4a5f3e20,3,40),(0x3ffc339b331842c3dd098,13,55),(0x1e7fa121cdd8265a767a0,13,62),(0x1e7f729f99b7ee67294e4,14,43),(0x71de9411e59473edb64e6,14,54),(0x893b5166d7bc1bedaef28,14,62),(0x36aed984e69ceb551e8cc,15,54),(0x191470a13bd1316abec7aa,16,54),(0x14ed1bc360c53cd1d50d8,16,55),(0x7ba923863725b6cc1d5d4,16,60),(0x10b9e5bba939aa75b40a00,16,62),(0xae5723cf010cf600eede8,19,35),(0x1f8552f31e627b8e5c358,20,34),(0x2c2ea96f1d79a50b4d610,20,59),(0x1aa54d1a872bc849af87a,21,54),(0x14054eb49e80ad1477144,22,54),(0x2115b04975c094fc283dc,22,62),(0x6b8daeafcca5696745d40,23,34),(0xfe07cc7b92492540d720,23,35),(0x25eeee24e28721c69587a,23,54),(0x209d01e877765ff17bbb0,24,24),(0x199d88e686f550b129320,24,25),(0x1e73a10728ecf89ad59a70,24,34),(0x3ac6a27ecff83dc80bf40,24,47),(0x389dfb8efd959e75c68b0,24,58),(0x9769f453b3a22c216ac,25,38),(0x14c031099f0d32eb26078,25,55),(0x4c12e9381f08062c33b60,25,57),(0x26c5a4e394ee8d5426438,25,60),(0x32d22919528b0db6a9176,26,54),(0x1f9caa5184889616281b0,27,34),(0x9d815019a16312b61e568,27,58),(0x74198dc61103d358408e0,29,58),(0x82b936cbf7d3e228c9b70,29,59),(0x23d7d9b4c318b09d39310,30,55),(0x2df1bc064423169993190,31,34),(0x23941209b009b7e24bc54,31,55),(0x2300216915b2d4b463e44,31,60),(0x17e03d5e7056347b5cf7b0,32,36),(0x8164d29d8effd549a6a0,33,34),(0xd465dbbc187f87fa438e,33,54),(0x52f4de0d6f3222b4cef58,34,48),(0x14a82ef457f2b3d91be88,35,39),(0x17e1d55cdac8d54b8e6a8,35,41),(0x987d3d1e0097a803ce874,35,53),(0x236c2a70f13d41479dc38,36,39),(0x67f10cc6112f945dd01c,36,40),(0x5aa825be5b6a360d2fe,38,43),(0x5a520084c64c336acf62,38,54),(0x1d9999cda1f219ff6bf2,39,39),(0x22844474df654e29b43e,39,44),(0x8251be3f807d6c2c386e,39,46),(0x4e0455a9af952d6bf7d8,39,50),(0x13af0a14bab8453ccce7c,39,55),(0x229c86f1a9d953a8945a,39,60),(0x1da722192351b8af266d8,39,62),(0x55b195ff9bf56c38a91a,40,46),(0x5fcab68190e74e7e99be,40,48),(0x606dfb1858ffe1b5eec6,40,52),(0x7311e003d39c93469332,40,59),(0x1ca8ade22971b17da4b4,40,61),(0x7e47a3d7dd4b09e378c6,41,55),(0x14533b634097fe84afb3e,43,62),(0x6e16c0472c46c9647427a,44,47),(0x7486e5ed6d220b4691a1e,44,58),(0x83b3156cba0226514b16c,44,61),(0x1377419574f2b6014a470c,45,48),(0x1c284c0d2caaffdc1f1ac,45,61),(0x5039360d826f761f265b7,46,54),(0x5dbc7d9a5006f218aeb94,46,55),(0xd0eb71ff17f506a9b1fea,48,60),(0xc34a609420bf543965c73,52,54),(0x9cc63a57045707f999024,55,55),(0x98157d66524fd32609312,58,59),(0x42f03c4e74002a561c7a2,59,60)]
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
theorem conclusion : AffineWireTree.Solves t12270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12270

namespace W113Vega13.C00.N12271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x502d01c8705bf0393821a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x19177173486e827766b8c,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x9232660a32b7e8f1d36e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xfabaa3ba8483e809baa0,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x6ad3b81ff2c8f9312fe5c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13d02233a05380a3705360f342832052c0227322314220a2102200c1e4b1b]⟩,⟨2,0x170ff6be57be5a1341cda,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x17a250d34bed8f692ee4,0x111211000011,[.raw 2 0x3575ff5 8 0x13a020704013202]⟩,⟨2,0x7b11ee2a6e8b3b8de584,0x110101000112,[.raw 2 0x35ddfd7 12 0x13a0132012d06013d020304]⟩,⟨2,0x1b80f7f1111e2c7416698,0x110101001112,[.raw 2 0x35ddf57 12 0x13a0132012d020308013d02]⟩,⟨2,0x124551c03acdebf266d96,0x2101001011011,[.raw 2 0x377dd75 6 0x13502013c02]⟩,⟨2,0x2413fc568783ca6331ba,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x1f2ca366b470d8824ba2,0x1020110101100,[.raw 2 0x1fd775f 8 0x13c020304013302]⟩,⟨2,0x28171b6ef29cbb1708a4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2287d1104d1a6687de86a,0x121001010011,[.raw 2 0x377ddf5 8 0x13302013c020304]⟩,⟨2,0x2d465881430a56357e24,0x120001010011,[.raw 2 0x37fddf5 10 0x13702013c0209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12271.length) := [(0xb2381b91970b1d4450be,3,38),(0x2866e6069a4e3caf1716,3,40),(0x11c5841177c05d4f939044,13,35),(0x21f98306ecc0887cbea9e,13,43),(0x11d7e43cfb292f7f1400e,13,50),(0x752812a8d2d45d220333e,13,52),(0xb42622ce6e7fbf5719d72,13,54),(0x71e4dfd5a43aece7aed34,13,58),(0x58dd78f71428c8d7403a2,14,43),(0x3bfb3324e691ebf99ab36,14,49),(0x271345f27b1d10fa44622,14,53),(0x15de58a43cf04fea99b44,15,50),(0x472ad79be7cf073d548b8,15,54),(0x4f4d325042cf704b10706,16,50),(0x4e314dffeb2576eb7aa86,16,52),(0x183a875ab263349c8362e,16,54),(0x42925c18e381e9bb500ec,16,60),(0x74e6df5c4bd38be1d7220,17,50),(0x29e96a5b0a53e88b27c40,17,54),(0xd6055768062a19781556,17,55),(0x789e989a16df724e3ae98,18,55),(0x1cb79ac77f33bfb0bfd84,19,50),(0x13b5d3bb4086d4e64ab7a,19,54),(0x10395cdda3005b88dd1d4,20,59),(0x12a07b07a454faf9e8a44,22,61),(0x30b8562b576a879d0e3c,24,35),(0x9f9f8dd2498cb63aa168,24,39),(0x46989450da711dccce65e,24,47),(0x3a032ad9e74ca8a709ef0,24,50),(0x183811e75d5fe10a6ec0a2,24,58),(0x42b5a5ea79885075566bc,24,59),(0x77f87a4d657d6a97fc8c4,25,35),(0x23514e4d80c62d16056,25,43),(0x6112369f2345bdc73c14,25,54),(0x3bf4723f4fa9e9106b524,25,58),(0x3d56bb59fc72027b1f35c,25,61),(0x72da82d55f1df595b43a,26,39),(0x1f8b528ece88c4ee409b6,26,54),(0x62056f44df889aaf7b502,26,58),(0xa2b1cab8f8927dbd4e202,27,58),(0x15f1f747fdfbc10df32,29,39),(0xf1bc6f36322d7b55cd6c0,29,50),(0x16b8d4f060001090182712,29,55),(0x6e6b273d41157816f5078,29,58),(0x741e8f16a10de9068097c,29,59),(0x6e08c7a1178c30656a64e,30,58),(0x15f9c3f319884500dbc24,31,31),(0x7a20672b650707b78da6,31,45),(0x3a9de4dfd0bb2458bd20e,31,54),(0x1733685543179447109e4,31,60),(0xc9ee122bdb33a8687806,32,39),(0x4a523dea55fcfae4e8e8,32,46),(0xcc2e5bd6a69670106a64,32,48),(0x8369cb52348e4653fe4e,32,53),(0x3ef34705d9477b46158b8,33,54),(0xcf24ea759bff756c7630,33,55),(0x60a8c2551e74217e05f2,33,58),(0x7e3db861d3a5de0164e4,34,39),(0x517b1700309058f29052,35,41),(0x1005bb116d9de9c9c4f04,36,38),(0x34f699b84793aac34ed1,38,43),(0xa26623576efa7ce3d9ba,38,50),(0x4cbd73c40d506a97a5f9,38,55),(0xc18f5457f4424d0e14f2,38,58),(0x1d8c66fd37654c95ae59,39,39),(0x26e4f3a98b0067999a62,39,48),(0x25acf02152f8beb845,39,51),(0x328e270fb432ed5789134,39,55),(0xd5db14d9ac3346397dbf,39,56),(0x5b58e23fca82124b557,40,46),(0x3cbab9e811a93fbb3cba,40,52),(0x213c3ca3103496a10631,40,59),(0x9364e2c90c346bb97319,40,61),(0x5c0a526ad5c326e06487,41,55),(0x1135f20a6562e95b3cc99,44,53),(0x59dece2a0b6090b2979fc,46,55),(0x554e0dc45867387ca977e,48,60)]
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
theorem conclusion : AffineWireTree.Solves t12271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12271

namespace W113Vega13.C00.N12272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2448ee3b29b71b1377ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x8366fa09ae35b30c6102,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x466a8ea74c5853eff3d2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x5ff5370133fc7355e7f0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x15d9340169cd10bb1426,0x101102111000,[.raw 2 0x375f57f 12 0x1390209040132012d012b06]⟩,⟨2,0xb0f2d6fa015b3c260c8,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x4ba26022b4b8b5ebc44e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1390132012b020908012d02]⟩,⟨2,0x7d9205da19ffd736646,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x28e7ed7ea50530cc1b4a,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x5a0883a8292fe3767118,0x100101211000,[.raw 2 0x37ddd7f 25 0x13902053705320530052b2822021d041802160615060e1e15]⟩,⟨2,0x43927f9347aac3bf626,0x110101211000,[.raw 2 0x35ddd7f 8 0x139020a04013102]⟩,⟨2,0xbc2d745b5c031c946d8e,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xdda4da65e45485ee21a,0x100101121000,[.raw 2 0x37dd77f 23 0x13902143705320530052b0a22021d0a180216060e0f13]⟩,⟨2,0x390d6e1db1baa6edcdfe,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201390132012b020908]⟩,⟨2,0x10ed2599ded31b3f53b2,0x1011010020111,[.raw 2 0x1d77fd5 23 0x143705320530052b0a22021d0a180216060e0f13013902]⟩,⟨2,0x16055f076895ac0a384a,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132012d012b0222080139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12272.length) := [(0xd3558a27f54015fc05be,13,43),(0x3277e29cdb6316f2f6c,14,39),(0x103742276850d6bbb10d4,15,54),(0x868153be23f12fa649f2,16,52),(0x2652e3501a3a418714af4,16,55),(0x596f05609dc811052ecc,17,54),(0x7e974e26894f89e6a400,18,57),(0x101f9725a3ce8b1d7ed4a,19,55),(0x257339e73b4ab1fdea648,20,34),(0x1a5f00e2f4a2c0b2f02,20,49),(0x40f79e08f6a84238505c,20,50),(0x77f6eabcc3c72e559c0c,21,34),(0x717adfc8c9047a87a0aa,22,43),(0xa5b7b17ceef47e385a8e,22,47),(0x2f74230c8e62439ccf00,22,50),(0x1b16bf4c47d8725f0b994,22,55),(0x1822646e8ad35602c0c88,23,34),(0x60633963e311abb38296,23,57),(0x853aff955062da775c70,24,24),(0x1c8d43fb154027c18c3f8,24,36),(0xd22cff81286436a2ddd2,24,49),(0x1475b1605d827c7d192ba,24,57),(0xc40b224aa8e6107fa144,25,43),(0x6d219be75f7e2efd6736,25,47),(0x43ef58305184055393dc,25,54),(0x8038c7377e129c8b6084,26,34),(0x25e811c9bffda1e490e0c,26,36),(0x111d82b28b6b74d3a2948,26,43),(0x9fcd318419d9e57dc0c,26,49),(0x60941cb2ff5a0e4b8ee,26,50),(0x1f536ee0a243e46bcc9b4,26,54),(0x1816a9fbb5b6e51df94a,26,57),(0x63be20ffacf764233944,27,49),(0xb5da72d2c3a34581c054,28,34),(0x72e7800b45e02e725c6,28,48),(0x6eb757eb48b3646c5840,29,29),(0x2fac6dd09c2f7d87f2d38,29,35),(0x2aaf525d7bd73ca2a134,29,49),(0x4842b852fca68712542e,29,50),(0x175ba0dc0e128b41514aa,29,57),(0x23cebeab7d2194633a82,30,48),(0x128cda8cedc951682a19e,31,48),(0x2b92a35ace07ec8636f9c,32,36),(0x48fbac491d34cce7a7a4,33,48),(0x2797c1c1ee399f1f53ec,33,54),(0xf668b3e03a28b9d50d9e,33,57),(0x5c4c91b289a8480c0ec,35,39),(0x25999a3b1b0fbb8cd04,35,42),(0x2bc9479e90facf1071688,36,52),(0x25e212e4fc087ed79e66,38,43),(0x44bddc7f0393ad3a1cc,38,54),(0x1db00e5474b59386e8c5,38,57),(0x1891846e9717eb6bcf6,39,39),(0x649e60c98bc553700c7,39,44),(0x10e4e4dc2a7394d43f19,39,45),(0x16891b6a6f6d467919de,39,49),(0x37047766df710a83fe9f,39,50),(0x124243bfe9e0420c7553,39,52),(0x26635eeccc155fd87406,39,54),(0x67d00a0518922f54765,39,55),(0x3e6083db65d3fae86c6,40,57),(0x316900766bed7a623b0f,41,48),(0x32779da9bc2ae388e4a3,41,57),(0xd25818f996fafa7f73a,42,45),(0x90945f5c03512afe90,42,52),(0x49f183dd3f254d11d494f,43,51),(0x9d2fac1ffc6ed8a5352f,43,55),(0x848d164b97e3e327b58c,44,56),(0x17426311d7b0397b478be,46,54),(0x1b4a5bea77deec8417755,46,55),(0x75c12a4c083a86be04e4,48,48),(0x50002e7c426b11de7e89,50,53),(0x8ffccc20b557ec6ee844,50,54),(0x1bd263ee6bf35d11debd,53,53),(0x9acb89c23d22c282802d,53,55),(0x1fe5e42c81b1c59c7a1a6,53,57)]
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
theorem conclusion : AffineWireTree.Solves t12272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12272

namespace W113Vega13.C00.N12275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1aca9bb69d925cb4b09be,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xfae1c0db9be575fe88da,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1421ef1ee8c43b0b5a618,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xe7c48980dc54d6b065f8,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x830271c6f058ab9eedf2,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c5387d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0xd2d6d4f8ab4c7196eb9c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1e64e4e340b2f086652ec,0x210110001110,[.raw 2 0x3dd7f57 10 0x139020136012c012b06]⟩,⟨2,0x2d9597222c617d5b7228,0x110010001211,[.raw 2 0x35f7f75 12 0x13a020132012c012b020908]⟩,⟨2,0x228fd68cd078f6241274a,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x5b3cd94d0f8eec8c84d2,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f020139012c012b06]⟩,⟨2,0xfa618adc121d140b6cb8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x403823651807ac288396,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x115eee5853181f4e5ee9a,0x1010010001211,[.raw 2 0x1df7f75 12 0x13a0132012b06012c020904]⟩,⟨2,0x17f1f2bb568c490eec1a2,0x1020010101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x380cd07ba90a29c0f0ea,0x111001020011,[.raw 2 0x357dff5 25 0x133020a3a05380a32052e052c1424021f06190a18020f2315]⟩,⟨2,0x185827f2839eaab5a124,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c5387d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0x4014437dbeff6566bd48,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x1efcefff8ab3ebabb21a2,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12275.length) := [(0x2d539198b8dbb193eb80,3,24),(0x713fe2ca30a0c49cc0ae,3,38),(0xf043db9f328721e85c12,9,39),(0x1b42223408d6856acd794,13,50),(0x14e2f0a2daa320025ada4,13,52),(0x58c4805fa12872ef2ee2,14,39),(0xb779a4ac3e38542bec0e,14,49),(0x11637b18d5f4b7def0316,14,53),(0x275dd9be03005bb81a1e2,14,54),(0x81a56a676ed57c12b16fe,14,55),(0x15cae5f3c04983381c7b2,14,58),(0x2f24f92b230fada998b0,15,35),(0x198494c86856210191bf0,16,55),(0x29d60346d12822fda2a0e,16,56),(0x8387ea504f767c037d97a,17,54),(0x4b46d29a676cfacdbe500,18,56),(0x44c6a179cfe22ba8e4802,19,55),(0x10622af20f8b78b6b4b78,20,57),(0x4d8e05a7084b6bcd0f7b6,22,58),(0x2be3b19662b07b4e447f8,23,56),(0x2a22468927c674bb451ac,24,24),(0x11e015d7c2752274dcffc,24,25),(0x6b30f016bcd390d32ac,24,52),(0x5ef87d2f08a9aed71b04e,24,57),(0x15f49af5f9c26edf7cc90,25,29),(0x11378e99dc71c3c565034,25,50),(0x22702f8fca80848ce30be,25,52),(0x597fc6e563ec84e1b07c0,26,55),(0x3d538989fd95850453cee,26,56),(0xb16b38acf3e395a77cd0,27,29),(0x16463bdfac0438bd1129c,28,34),(0x11970fc3433cc29aaadae,28,57),(0x238df14ee9d886d54076c,29,29),(0xc64092440538336308dc,29,34),(0x1c4e008b32d1e7770338,29,39),(0x4b67fe9f4b23b00cfe26,29,40),(0x913d593e4c1ac5e44195c,29,44),(0x1166044f4f439cfe73a48,29,57),(0x1462556e57ef1f9376028,30,56),(0x3dafb06314f21994d664,32,35),(0xe1b474e2c8c6c8260714,32,54),(0x46b7d126d63498dd28b8c,32,57),(0x1428d00e55bbf34649424,33,35),(0x4c24f29780ccd38e1ee6,33,54),(0x59f2267a0618aa7828068,33,58),(0x4888f528b32df6e0a08a,35,38),(0x1e7671673af72b71c71f0,35,41),(0x984470bad717f9329d5ee,35,46),(0x6fb888847f5c175a653e7,37,50),(0x826b10eb4e83f7320c6c1,37,52),(0x8167b353589e9e4e5da6,38,52),(0x1767409294b3e8f5c09,39,39),(0x1707c434241c157900b,39,43),(0x164e0bdbb07a2db79343a,39,44),(0x4db164dcff9733b231bb,39,49),(0x480604c3349e3cf5780d,39,50),(0x54849f10531f77397291,39,51),(0x38eedadbe74692ca144b,39,54),(0x75ffaefbd9369e51a0a3,39,56),(0xb7cc724627949b6ee36e,40,47),(0x707304b1a014b9509215,40,52),(0xb8728b1378d1d92f7c7,42,54),(0x6901ef86609cd2b49b234,44,47),(0x1a2e92132ce5c1281be600,44,50),(0x88b5b18f6456189ccb437,44,52),(0xa32038edb589715b45024,45,50),(0xbc417dfeb078458fead94,45,52),(0xc2d60f0ec729b8084b8fd,49,49),(0xc038bc884d2e5979f0c67,50,54),(0x290b97f41e798656c2887,50,56),(0x25982d7e6d724113e71b0,52,56),(0x561876e77a414b60379db,52,57),(0x4b1c87b8b8b230673c389,53,56),(0x21975082eb7e44e9c22df,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12275

namespace W113Vega13.C00.N12276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x253b649eac227af7a25888,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0x5e418eb9a06774077e98,0x110012001111,[.raw 2 0x35f7f55 31 0x7d3901c836643502c53402ac2d192c0128012703261e1f1e1e04d817013a02]⟩,⟨2,0x110811d40581ae46788370,0x2110010001111,[.raw 2 0x35f7f55 14 0x13901360132012d012b0a013a02]⟩,⟨2,0x4eb1d07f86bd30d574f0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x122982b2772308859e7558,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1629a59077ccd7c2cd39ea,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1460b57703245bac325d2c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa3ef6efda4d356b94023a,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x1c12adaac017dc2f4a87a,0x110110001120,[.raw 2 0x35d7f5f 21 0x13902033a0237013501340231012f022302010411]⟩,⟨2,0xb38eb5f9765d46a45158,0x210110001110,[.raw 2 0x3dd7f57 10 0x139020136012c012b06]⟩,⟨2,0x4d9703b3110035312ed52,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f020139012c012b06]⟩,⟨2,0x85147039e15c8de67bc,0x1101000211001,[.raw 2 0x177fd7d 16 0x13602013a01390130012c012b02230c]⟩,⟨2,0x40de61acce0d65ce4db38,0x10110201110,[.raw 2 0x3dd7f57 16 0x13a013901300223080136012c012b06]⟩,⟨2,0x2158fcb9166516ed4d5e90,0x121001010011,[.raw 2 0x377ddf5 26 0x13302193a1939643832323230022a0228012632240a1401af15]⟩,⟨2,0x12b42c674d278d28a2db7a,0x1101000121001,[.raw 2 0x177f77d 23 0x13602053a0a391437053405300f2c0f2b081802140f13]⟩,⟨2,0x7314f24c879aafae3cf72,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0xbe06df7334c000199aa76,0x1001010100121,[.raw 2 0x1f777dd 12 0x13102013a01390137020308]⟩,⟨2,0xbe16db1945318a5ff9f54,0x1001001110021,[.raw 2 0x1f7d5fd 21 0x33a0237013501340231012f022302010411013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12276.length) := [(0x95ce94e3f4c5557d6738,9,39),(0x47b47b282886f106210aa2,13,52),(0x3801f0599d6a8df6522e9c,13,54),(0x8c9eeaf307bb8235d79cc,13,55),(0x11df68ab64d67554e06834,13,56),(0x19c5792d796f5b70f7afc8,14,49),(0x5cb3c8c9d9c340750fa3e8,14,55),(0x189590e2b8ef50f5825bbc,14,56),(0x5cd443d21dd84854857c6,15,54),(0x39968f1169ece56030c1c4,15,55),(0x473bd6b68bc17050590ba,15,56),(0x70a00f50c1d07d8f64b1c,16,44),(0x16c6f15c470366e5f0ab1a,16,55),(0x4690bf123c7f0625ba42b4,16,56),(0xd895f272d6198c67a4648,17,54),(0x43f84c2a96c68c7d0d4d4,18,29),(0x4195560b0ad045660088c2,18,55),(0x43886fa52c8e890c83af78,18,58),(0xc37e79043aae6fc602060,19,54),(0x32fbe309f0465fa0cfa9c,19,55),(0x192d78ccc5dfea521968ec,20,54),(0x2697bacdb7a71bfe4dc28,22,49),(0x118c739ffa0bc923acd016,23,56),(0x27f30f85f37d898172aa0c,24,25),(0xe011ac12ba310d9ea7d94,24,34),(0x21456a705bf7aa4f6745d8,24,48),(0xcd25f9e0b26e90c1a3098,25,25),(0x3fef17f50c609c22438098,25,29),(0x10af8060a4566ad96b1428,25,43),(0x6299fb8bcdd5b14c97b56,25,51),(0x9295a7a4bf646321c71f6,25,52),(0x3831e94d431d27f28322c6,25,56),(0x33603aa644028fde6f5e04,26,55),(0x878ee7a3bcff35bf14a2,27,48),(0x267d14361e31ea5a306790,27,57),(0x9e51192d0dc808b53470,28,29),(0x2d6e50cc4f5e72de29dfda,28,58),(0x2411dcf38a718d5a659a84,29,29),(0xc21de3e347282a0cf83a,29,39),(0x145bbe138cc4c5ee6ff9c,29,40),(0x744c7bb93230ac9c77014,29,54),(0x3000a273ecbfa669b386e,30,48),(0x4c827464394747c591dcc,31,44),(0x22c4c671ba6ce488241e00,31,55),(0x246e5bcea92e7a8fec30bc,31,56),(0x2b4cf2ae9569431334ea72,31,57),(0xad26721c5e66e552253f0,32,50),(0x51b5ab8912c469d3a4128,33,44),(0x9ffdc2b04588a06756784,33,55),(0x42a93a9eb569d5077750fe,33,57),(0x3ffc3cc2258984e59165a,34,41),(0x7c08f174f36fbb13846b2,35,41),(0x545b902f160851f96cb8,39,39),(0x292cd5c19e9fc66e576bf,39,44),(0x5a9911636241bc32f79fe,39,49),(0xbe180fd2ab8cfbbbcbbd0,39,50),(0xbfeb17c877d453eaaac65,39,51),(0x99da63e45889501b30bc9,39,52),(0x1a501753c8e0b94614b17,39,56),(0x16d45ca37c93b47e6e4f,39,58),(0x1b586ef8235510fb24c20,40,47),(0x6d026841fbdf5a67e6675,40,48),(0x5e2862c82799be37d76b9,40,52),(0x359aa11ace4aa82362802,41,52),(0x4dc1f73d2ed3005bc5340,42,49),(0x1d1e9da9bc62b174f872e,42,52),(0x80d267238d08696ff9c80,42,57),(0x46681fdfcad4a0becd6a2,44,48),(0x415ae68796fbea7d25e3f6,44,50),(0x857c2f878c8a2b550b2c32,46,54),(0x216ae3ea278062460f19cd,48,57),(0x31389818dc3f79c6163d68,49,49),(0x360ab379fef05c4a132136,54,54)]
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
theorem conclusion : AffineWireTree.Solves t12276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12276

namespace W113Vega13.C00.N12281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5c96c2b5dd752ac279a760,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x316cca6028604269e252aa,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x22542d4880ad583a4557e8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1ec859b3f96b9cd70315e2,0x1000110121100,[.raw 2 0x1fd775f 25 0x53b0a3805370a32052c1424041f04190a18020f2315013302]⟩,⟨2,0x426721488f31af5fadfad8,0x110110201110,[.raw 2 0x35d7f57 17 0x53d0a22041e021d021802100f0d013902]⟩,⟨2,0x2443c9db610f7aaff14c56,0x110101001102,[.raw 2 0x35ddf5f 19 0x13c020304053b053a1422021d06190218140d]⟩,⟨2,0x1581102fc1936675d77b28,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x3781f432469014d3b99cba,0x1020110101100,[.raw 2 0x1fd775f 21 0x193c4b38323232300229012802270a187d11013302]⟩,⟨2,0x2c08007c61ecbb8d75d094,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0x35cf68f29a353c3f137da,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x492a51434298f1e2fe3ba4,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x31291b57389ec9ec6ac34a,0x110010001112,[.raw 2 0x35f7f57 29 0x13d02193c0196396432192f042a01273224321d0a190a182817029317]⟩,⟨2,0x2829d66cca348d98aeb708,0x110010001211,[.raw 2 0x35f7f75 27 0x13d02323a4b39193423323c2c0a2b0327221d221804150e117817]⟩,⟨2,0x4c73b9a168665b9610853e,0x121001010011,[.raw 2 0x377ddf5 21 0x13302193c4b38323232300229012802270a187d11]⟩,⟨2,0x36588a05dc9072f702f986,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x2af5b42967340f98c4e992,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13902053d0a22041e021d021802100f0d]⟩,⟨2,0x2a156b50977ec209ea56f0,0x1001001110002,[.raw 2 0x1f7d5ff 23 0x13902053d053c053b05300a22041f021d021802101413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12281.length) := [(0x802e9fd997bb0981bd940c,3,38),(0x61527d740e56786741316c,13,35),(0x5e0898474c2a7c91a68c3e,13,55),(0xbbd736290171268bce88a,14,55),(0x1db4994f97255bd6e4de38,15,50),(0xd90abbcb2e64c90e7955ec,16,34),(0x7f27cd77e30e3ad8e22b2e,16,54),(0xebda0cd1cf3f7f7d840e26,16,55),(0xb2f335c3941b78ef5d787c,16,61),(0x39aa78db265ba66ead572c,18,29),(0x25074fa64f4b9b0165a0a,18,60),(0xf108a411e0a9673120ea4,19,60),(0x5a9eb37196e0be92d6d6ac,19,61),(0x45c554b79721cf712917cc,20,34),(0x68b1a27b7b8a09afe3a61a,22,61),(0xa0b8cbbd71c10323d7334,24,24),(0x1367a84764fd380073942a,24,44),(0x11979aa5297a5dd697a764,24,50),(0x19a4605595759059de8844,25,56),(0x12bcea4021daba066e958b0,25,57),(0xa70e639a9e988bb0a763a0,29,29),(0x5edf6343a617f9d62d6d24,29,30),(0x10377e9fa2bf108bcee6654,29,36),(0x6c50fcea6c1fd79614f54,29,39),(0xde09db3af7c7b3d426773a,29,44),(0x91097ea191230bb7ecca2,29,54),(0x2448963513cb4bdb604eae,29,59),(0x3dbe4135176c46c0309d44,30,56),(0x297a8f132ee3e14680feaa,31,55),(0x4d35f83132ebeea2c6332c,31,56),(0x1b367a9ecf48ac537c5ad8,31,60),(0x69f2a7d55cb42cfc6ca2,33,55),(0x127a934ee419ecbee7101bc,33,61),(0xae87caa8a3e80523d18d6,34,40),(0xe19977e5c922ebd9e85c8,35,40),(0x1933fd02ea643cae358f82,35,41),(0x4702afef6a0a6885056e744,36,56),(0x18a04ad6a272ca6af963baa,37,52),(0x3c26e6e658e700f9b62cd,38,50),(0x21ff1d99f4e773f5c16ac,39,39),(0x21a7a6d330582c888262c7,39,44),(0x16351389bb4e86a04925f0,39,49),(0x29c1237a1380b065c40298,39,50),(0x12fa4acc9d2ae54b432854,39,51),(0x89c5a4aec9b7c16cf60ed,39,54),(0x7b99c12d91bbe3bf7cc37,39,55),(0xf742975c5e4f72399ded1,39,58),(0x205c1e975c0b2933b123d,39,60),(0x1b1099f81fbc4eac6705d6,39,61),(0x1b61188d6642eec31aac7,40,47),(0x674e77b8f67e155742d84,40,52),(0x3ebbdb49100d4c9eceae6,40,57),(0x4c4984b4ad7cbb4cff4bb3a,44,50),(0xa95cf829c07efa476768b8,46,54),(0x56011bc3ec0847743bc478,46,55),(0x7273b3a9fc2be1da9bb98c,47,60),(0xd11ff86ef6a6b030c2bf7e,49,58),(0x1fcf1a7b5a5b589fa7deaa6,50,54),(0xa5bad735069f9ec3f95ce8,50,56),(0x1599bc675e0735697d7a4be,50,59),(0xd07c13bfcb9619358e17c0,50,61),(0x2b2ebdd6c95898f216639,52,56),(0x34fa64e1b4d97a2f3ee92,52,58),(0x125401c5a35d09e77a1e552,52,59),(0x11c339159e2947cb6d5e379,52,60),(0xbf6e5c527928675a832cc9,53,55),(0x5e5e6d9a7ddbfc8a5eb3c0,53,60),(0x198dc38e13d6df561b935b0,53,61),(0xa5966d5d9c0166c47b12c0,54,54),(0x7326677fdaa20253f39b4a,55,61),(0x1236371cacc4c42f33b2889,57,59),(0x79a71cd111ec1681117dc7,58,58),(0x1f5323c5b07ac864d62465,58,60),(0x7fc06e4c3a1e6123141919,58,61),(0xc422b8133e9c5d8ab82d04,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12281

namespace W113Vega13.C00.N12282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,90734,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,3970,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1f116,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a020b04013d020304]⟩,⟨2,96053,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,94612,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,20797,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013d020304]⟩,⟨2,4546,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0x34c51,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,8882,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013902]⟩,⟨2,321,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,13755,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,48608,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013d02]⟩,⟨2,16505,0x2110010001111,[.raw 2 0x35f7f55 31 0x193c413b373a28380a3728360a320a30192d02270c21061f0610781b013d02]⟩,⟨2,23439,0x2101101010001,[.raw 2 0x375ddfd 12 0x13d013c013b060138020104]⟩,⟨2,72632,0x120001010011,[.raw 2 0x37fddf5 24 0x137027d3c3238052802270326141d46183216501402f713]⟩,⟨2,0x1f851,0x121001010011,[.raw 2 0x377ddf5 21 0x13302193c4b38323232300229012802270a187d11]⟩,⟨2,23862,0x110101001102,[.raw 2 0x35ddf5f 19 0x13c020304053b053a1422021d06190218140d]⟩,⟨2,8784,0x2101101010011,[.raw 2 0x375ddf5 36 0x1a03d4b3c01a03b3c3a01873523324131322c032701c8243c1d121b081302b11b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12282.length) := [(937,0,0),(4251,0,1),(3512,0,2),(4012,0,3),(4304,0,4),(4955,0,5),(4829,0,6),(3595,0,7),(4681,0,8),(4196,0,9),(3617,0,10),(3573,0,11),(3536,0,12),(1939,1,1),(4073,1,2),(3991,1,3),(3747,1,4),(3696,1,5),(3516,1,6),(3874,1,7),(3064,1,8),(3563,1,9),(4076,1,10),(4196,1,11),(4203,1,12),(2385,2,2),(3342,2,3),(4564,2,4),(3589,2,5),(3851,2,6),(3173,2,7),(4307,2,8),(4198,2,9),(3341,2,10),(3889,2,11),(3314,2,12),(1087,3,3),(4204,3,4),(4664,3,5),(3622,3,6),(3487,3,7),(4063,3,8),(5058,3,9),(4265,3,10),(2555,3,11),(3508,3,12),(0x10530d,3,34),(0x24494c,3,54),(694,4,4),(2997,4,5),(3933,4,6),(5117,4,7),(3655,4,8),(3812,4,9),(4609,4,10),(4603,4,11),(4750,4,12),(1753,5,5),(3125,5,6),(4446,5,7),(2916,5,8),(3304,5,9),(4440,5,10),(4570,5,11),(4631,5,12),(2005,6,6),(4108,6,7),(4361,6,8),(3767,6,9),(3620,6,10),(3702,6,11),(3589,6,12),(1675,7,7),(4554,7,8),(4179,7,9),(3462,7,10),(3104,7,11),(3207,7,12),(0x21f608,7,48),(0x69236,7,58),(1789,8,8),(2988,8,9),(3694,8,10),(3642,8,11),(4055,8,12),(1369,9,9),(3713,9,10),(4659,9,11),(4406,9,12),(1930,10,10),(3976,10,11),(3745,10,12),(1552,11,11),(3573,11,12),(0x1637b8,11,48),(1738,12,12),(0x7b88d,14,55),(0x2a2f9,15,55),(97471,16,55),(33096,25,25),(0x3b25c,25,29),(0x1dc8a,25,43),(0x51272,25,57),(73132,27,48),(0x3d6ab,27,55),(42576,28,55),(50581,29,43),(11170,29,52),(0x4c683,30,54),(0xb710e,31,55),(0x381d6,32,55),(0x1e001,34,35),(0xc3129,34,52),(0xe19d5,34,54),(0x59bf2,34,55),(0xff4ad,34,59),(0xc6315,35,36),(0x3b348,35,54),(0x20419,35,55),(0x143afd,35,56),(0x47ca8,35,59),(0x12836a,35,61),(0x8fc0d,36,56),(0x37925,37,52),(1398,39,39),(6684,39,44),(16488,39,48),(53132,39,49),(22281,39,50),(3993,39,51),(52515,39,52),(1706,39,54),(36445,39,60),(0x329ab,43,52),(94058,44,50),(0x5928f,44,54),(0x1964b,44,56),(0x23ff9,44,60),(0x77dd8,45,48),(73686,45,55),(0x75469,48,60),(0x6ab76,49,56),(0x4ad07,50,56),(0x211f1,50,59),(0xf1399,52,56),(96652,52,58),(0x11d916,52,59),(0xcdca9,52,61),(0x164f79,54,55),(0x90b20,54,56),(0x51ed6,54,59),(0x758ea,54,61),(0x71a12,55,60),(0x4d19e,56,58),(97845,56,59),(0xad415,57,59),(0x2d42e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(995,![15,-14,-40,10,2,9,9,17,11,-9,5,-18,0]),(26317,![2,0,0,-4,-2,0,-1,1,0,2,2,-2,0]),(1939,![24,0,2,-40,-24,-4,-9,7,-3,25,17,-19,2]),(412,![33,-13,15,30,-40,-35,-7,29,-23,-29,10,28,24]),(525,![11,-20,27,-13,9,-40,34,11,35,-9,-28,-16,-20]),(15770,![2,1,-1,1,-1,-1,-2,-1,4,2,0,3,-2]),(91,![15,14,-12,12,-9,-8,-21,-8,40,18,-1,28,-16])]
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
theorem conclusion : AffineWireTree.Solves t12282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12282

namespace W113Vega13.C00.N12283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x32c5e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1c20f,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,43018,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x21bf6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x25751,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x42b59,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,52205,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013902]⟩,⟨2,16700,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12283.length) := [(2979,0,0),(5061,0,1),(4965,0,2),(4854,0,3),(6221,0,4),(5447,0,5),(5018,0,6),(4734,0,7),(5106,0,8),(5463,0,9),(5349,0,10),(5240,0,11),(4861,0,12),(2500,1,1),(5683,1,2),(5558,1,3),(4860,1,4),(5667,1,5),(5339,1,6),(5410,1,7),(5017,1,8),(5178,1,9),(5280,1,10),(5475,1,11),(5665,1,12),(2495,2,2),(5038,2,3),(5228,2,4),(5397,2,5),(5605,2,6),(5226,2,7),(5546,2,8),(5819,2,9),(5592,2,10),(5435,2,11),(5161,2,12),(2308,3,3),(4871,3,4),(5969,3,5),(5274,3,6),(5158,3,7),(5905,3,8),(6294,3,9),(5805,3,10),(5360,3,11),(5045,3,12),(0x471b0,3,34),(0x6aafe,3,36),(2898,4,4),(5536,4,5),(4849,4,6),(5069,4,7),(5077,4,8),(5286,4,9),(5200,4,10),(5101,4,11),(5108,4,12),(2109,5,5),(5865,5,6),(5763,5,7),(4930,5,8),(4485,5,9),(4940,5,10),(5307,5,11),(5634,5,12),(2161,6,6),(5520,6,7),(6674,6,8),(5779,6,9),(5545,6,10),(4954,6,11),(5009,6,12),(2540,7,7),(5393,7,8),(5820,7,9),(5631,7,10),(5578,7,11),(5245,7,12),(0xa1146,7,48),(1706,8,8),(4471,8,9),(4963,8,10),(5978,8,11),(6290,8,12),(2055,9,9),(4760,9,10),(5423,9,11),(5987,9,12),(14615,9,39),(2516,10,10),(5353,10,11),(5682,10,12),(2536,11,11),(5249,11,12),(0x2934a0,11,48),(2457,12,12),(0x59e9b,17,60),(0x76d9e,18,60),(0x4ce3a,23,34),(94140,23,55),(0x35a6f,24,29),(0x120530,24,34),(0x8e81e,24,60),(0x391eb,25,29),(0x7d90b,25,55),(19365,27,29),(0x54660,27,55),(0x28026,28,56),(0x1bea3,28,60),(0x19f14,29,29),(0x4c895,29,30),(0x157dcf,29,34),(2696,29,39),(0x6257f,29,44),(0x487bd,29,48),(0x22c8a,29,52),(0xa5fa3,29,56),(0x4f4e1,30,50),(0x61e90,30,60),(13037,31,50),(0x9d5b8,31,55),(0x530f4,31,60),(0x8e83e,34,46),(0x81f5b,34,47),(0x4a9f2,34,48),(0x7f701,34,50),(0x23d8c,34,52),(0xb1839,34,55),(90937,34,59),(0xbb6ef,34,60),(0x29f00,35,36),(20203,35,39),(0x1356aa,35,43),(0x106dee,35,55),(0x285755,36,52),(0x178802,36,54),(0xb38af,37,52),(284,39,39),(72487,39,44),(1353,39,49),(4438,39,50),(13822,39,51),(44799,39,52),(68320,39,54),(17564,39,60),(24246,44,44),(0x158068,44,50),(0x233ec,44,55),(0x202218,44,56),(0x192f1,44,60),(0x1e4cf5,48,56),(26530,48,58),(0xa7174,48,59),(0x5371e,49,55),(0x80367,49,58),(0x1840e7,49,60),(0xa74a1,50,59),(0xba591,52,56),(0x132a2a,52,58),(71955,52,60),(0x36a4e4,54,55),(0x9b4ad,54,56),(0xd48a5,54,60),(0xb6a2f,56,57),(0x341331,56,60),(0xe481b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26286,![3,-3,-4,0,0,3,2,3,1,-1,0,-3,-2]),(24536,![4,3,0,-3,-4,0,1,2,-1,1,-4,1,3]),(44031,![0,0,1,-4,0,-1,0,1,-2,2,2,-3,0]),(2139,![40,-2,-12,-37,-18,3,0,23,-10,7,-8,-21,14]),(53329,![3,-3,-4,4,0,1,0,-1,1,0,1,0,0]),(584,![9,-5,7,21,6,-25,24,8,-40,-33,-16,7,20]),(487,![19,9,13,22,8,-30,-32,24,40,-24,-13,-25,-7]),(3854,![8,36,-39,-17,40,-38,27,-9,4,11,4,-2,-21])]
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
theorem conclusion : AffineWireTree.Solves t12283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12283

namespace W113Vega13.C00.N12284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b68e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,79837,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2dc9e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1b9f3,0x1101000211001,[.raw 2 0x177fd7d 17 0x13602053b053a041e021d021902180a0d]⟩,⟨2,55794,0x1101000111002,[.raw 2 0x177f57f 17 0x13602053b053a041f021d021902180a0d]⟩,⟨2,50625,0x1020110101100,[.raw 2 0x1fd775f 28 0x323b323a323832321930042801270a1f14180a14141001c817013302]⟩,⟨2,21589,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,90152,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,90260,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013902]⟩,⟨2,83879,0x1101002011011,[.raw 2 0x177fd75 8 0x13502013b020704]⟩,⟨2,81243,0x121001010011,[.raw 2 0x377ddf5 28 0x13302323b323a323832321930042801270a1f14180a14141001c817]⟩,⟨2,33662,0x120001010011,[.raw 2 0x37fddf5 23 0x137020196387d2f012704260a1d321b0a18281401fa11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12284.length) := [(2480,0,0),(4604,0,1),(4279,0,2),(4263,0,3),(3075,0,4),(5268,0,5),(5536,0,6),(5627,0,7),(5162,0,8),(6569,0,9),(5659,0,10),(4035,0,11),(4953,0,12),(2484,1,1),(5061,1,2),(5633,1,3),(5991,1,4),(4330,1,5),(4464,1,6),(4439,1,7),(5188,1,8),(4005,1,9),(4517,1,10),(5229,1,11),(4763,1,12),(23842,1,39),(2536,2,2),(5709,2,3),(5768,2,4),(4582,2,5),(4435,2,6),(4593,2,7),(5096,2,8),(3992,2,9),(4673,2,10),(5241,2,11),(4831,2,12),(2691,3,3),(5828,3,4),(3985,3,5),(3917,3,6),(3706,3,7),(5778,3,8),(4292,3,9),(4413,3,10),(0xd8285,3,11),(4814,3,12),(0x34599,3,29),(92214,3,39),(0x2536b,3,46),(0x137808,3,56),(1502,4,4),(5307,4,5),(5089,4,6),(5194,4,7),(4513,4,8),(4608,4,9),(5228,4,10),(6258,4,11),(5768,4,12),(2659,5,5),(5262,5,6),(5053,5,7),(4457,5,8),(4793,5,9),(4472,5,10),(4332,5,11),(4577,5,12),(2517,6,6),(4949,6,7),(4496,6,8),(5131,6,9),(4731,6,10),(4355,6,11),(4593,6,12),(2338,7,7),(4914,7,8),(5408,7,9),(4551,7,10),(4325,7,11),(4516,7,12),(0x65778,7,48),(0x137508,7,54),(0x3d5ed,7,59),(2115,8,8),(4247,8,9),(5287,8,10),(5249,8,11),(5160,8,12),(2720,9,9),(5320,9,10),(3576,9,11),(4578,9,12),(0x8f1ee,9,25),(2369,10,10),(4440,10,11),(4569,10,12),(2786,11,11),(4807,11,12),(0x596dc9,11,48),(0x55d6c,11,50),(0xc6733,11,52),(0x1727ea,11,53),(0x5a1880,11,54),(0x3506c8,11,59),(2293,12,12),(0x323f4,14,55),(0xd3697,18,55),(0x5c51d,24,54),(0x28ddd,24,59),(17873,25,29),(8962,25,34),(5191,25,39),(34627,25,51),(0x3de1e,25,54),(38995,25,56),(19465,27,48),(0x21641,27,59),(0x28ab8,29,48),(5418,29,52),(63697,29,53),(76233,29,59),(0x76280,34,34),(34972,34,36),(0x7020b,34,50),(0x12d778,34,59),(0x13c952,35,36),(5977,35,39),(0x35d7d,35,43),(0x94fdd,35,55),(0xfdaef,35,58),(0x20ee50,36,52),(0x135695,36,54),(158,39,39),(20847,39,53),(2264,39,54),(29123,39,55),(53596,39,59),(2972,40,52),(25751,40,55),(0x3fadc,43,43),(0x118e98,43,49),(39608,43,51),(0x42796,43,52),(0x81151,43,55),(19665,43,58),(0x23ed5,44,48),(0x19a51,44,54),(0x7c5c6,45,55),(0x46eab,47,56),(63028,48,58),(75107,48,59),(0x8c4c1,50,56),(0x79e09,51,55),(0x47bea,51,59),(14286,52,55),(0x6d497,52,58),(0xb166b,53,54),(0x2a31c,53,55),(0xe0dbd,53,56),(0x2edfa,54,54),(0x962da,55,55),(0x5e969,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(705,![2,14,40,2,-21,-15,1,-23,1,-9,-22,37,16]),(15194,![1,-2,1,0,3,-4,-3,-1,2,-1,1,-2,1]),(640,![37,-25,-27,-37,-17,15,16,19,-12,34,11,-40,-9]),(672,![29,4,-1,24,-13,-40,-22,-11,22,19,23,-5,1]),(352,![3,-31,-18,40,34,-16,21,20,4,-29,-4,-31,-9]),(644,![8,6,0,26,-33,6,3,21,-40,-17,21,6,16])]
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
theorem conclusion : AffineWireTree.Solves t12284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12284

namespace W113Vega13.C00.N12285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc36c64bb218a203d4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x397de2030ccfa76c4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2201fdcc3949d0ecc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x208453a1ce7bb5b6c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x7a64275a480771274,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x5124e0d7e48f13e30,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0132012b06]⟩,⟨2,0x2e2cf159848b702f0,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x447bbd9a15a1302fc,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013902]⟩,⟨2,0x20a201474b36590d4,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x30b316cc1436bdb90,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x6b677dac45b1868fa,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x3532e44124603d3b2,0x101101210011,[.raw 2 0x375ddf5 31 0x2d3a0a371e310a30142c28220a1f021e121d021c041a081910135f1b013802]⟩,⟨2,0x24a4d42695d0234c,0x120001010011,[.raw 2 0x37fddf5 23 0x137020196387d2f012704260a1d321b0a18281401fa11]⟩,⟨2,0x15c644408f1e32c78,0x120101010011,[.raw 2 0x37dddf5 17 0x1e3701293c240a210c1d550b0138020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12285.length) := [(0xfa98e8e55a9b499dc,7,48),(0x4b7fc3b50937fc874c,11,50),(0x1e673865624a03e2f4,11,52),(0x6828d543df090f5e0,16,48),(0xd08c28a00c7e27d20,16,50),(0xe63aa49f0e224af48,16,52),(0x17c9e1e215c55cd250,16,54),(0xaefe22faa532afa26,16,55),(0xb9b04329836abcb32,16,56),(0x2f5034f6381a4a91e,16,58),(0xf4af14b575df11f4e,17,54),(0x5a0f4316d0c9bb7bc,18,54),(0x39eb3192da4c04385e,18,55),(0x13f3ee546540f59980,19,55),(0x858138ec9094fd6e6,19,58),(0xda1787dafc0fabbc0,20,58),(0x7c7212893fc3722a8,21,54),(0x65b00c224f3756a8e,23,55),(0x9c6b0199c1204e5a0,23,58),(0x5e5784546aa28fba8,24,25),(0x4be5d422b53a0b89a8,24,36),(0xe995e35c8b0bf81b4,24,47),(0x2dd65a563551e7078,24,50),(0x780a7a524a50e05f8,24,55),(0xe0ebd5c5c2beaebc0,24,57),(0x1bf8f57c6114185000,24,58),(0x2047a8f863cb47888,25,25),(0x8e5aaa5a7448b1458,25,29),(0x10ae31521809387d3c,25,43),(0x1a57185bbb0a3c81ec,25,54),(0x157cb69b581b140e86,25,56),(0xa14c1e3514220dd0,25,57),(0x45ff35b6b22dbf30e,25,58),(0x296087844451e6ed0,29,34),(0x65424afc565bff2c,29,39),(0x1192e3a03716ba7f50,29,58),(0x7048a55a60401b75c,31,44),(0x90f4086b38630f5c,31,45),(0x356c6564dabdd5260,31,55),(0x1c27d5c70db48c706,33,54),(0xe9627ad053520e3f2,33,55),(0xcfb411820eabf4e30,34,34),(0x11b4ff767d56ed4710,34,47),(0x20def6e40544a64842,35,43),(0x4d0b3a1f73a59ad9c,36,44),(0x6788d2ea2973a50d44,36,58),(0x286cada5c2e8f246,39,39),(0x22840c9a363d22c70,39,44),(0x1ac0c9df2b84f34ac,39,49),(0x1fd90ba0427e38774,39,52),(0x1806d798434289b70,39,54),(0x1a6651214b4f70a9e,39,55),(0xa14aea015bb6f124,39,57),(0xb5e20f677f319fbe,39,58),(0x1fc6c9f3ce7702e22,40,48),(0x8dc240fb06dd2328,40,56),(0xd672a5cded243cb0,41,48),(0x350da74c9c6ab707d,41,55),(0x127045929c473cf38,41,56),(0x1556b095ab2d8d524,41,58),(0xdb0d41601fb01d0,42,49),(0x11de19214a7d9c94dc,43,43),(0x17851dccba6ee1e533,43,49),(0x823007d9c42574f7c,43,51),(0x5ee9875efa1dacec2,46,50),(0x52114d5c60a77cf82,46,55),(0x2aa0d0b00835d2f5ad,46,56),(0x62fb6ee116e169d9c,46,58),(0x48fe9805ab98e60d38,47,56),(0x7011aad309e90b48aa,47,58),(0x1048b571fb97549c51,48,48),(0x18b07ad4ec79f14b44,49,49),(0x8cfe2b0c3ff18b206,50,50),(0x3ebb314b1c5a77460,50,54),(0xda672e68ead467e4c,50,58),(0x1ebd6d9f3895288744,52,53),(0x18248f8c1581d5955,53,53),(0x2033461b8e6fa0bd99,53,54)]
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
theorem conclusion : AffineWireTree.Solves t12285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12285

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12285 : AffineWireTree.Solves t12285 goal := N12285.conclusion
theorem solve12284 : AffineWireTree.Solves t12284 goal := N12284.conclusion
theorem solve12283 : AffineWireTree.Solves t12283 goal := N12283.conclusion
theorem solve12282 : AffineWireTree.Solves t12282 goal := N12282.conclusion
theorem solve12281 : AffineWireTree.Solves t12281 goal := N12281.conclusion
theorem solve12280 : AffineWireTree.Solves t12280 goal := AffineWireTree.combine t12280 l12280 goal solve12281 solve12282
theorem solve12279 : AffineWireTree.Solves t12279 goal := AffineWireTree.combine t12279 l12279 goal solve12280 solve12283
theorem solve12278 : AffineWireTree.Solves t12278 goal := AffineWireTree.combine t12278 l12278 goal solve12279 solve12284
theorem solve12277 : AffineWireTree.Solves t12277 goal := AffineWireTree.combine t12277 l12277 goal solve12278 solve12285
theorem solve12276 : AffineWireTree.Solves t12276 goal := N12276.conclusion
theorem solve12275 : AffineWireTree.Solves t12275 goal := N12275.conclusion
theorem solve12274 : AffineWireTree.Solves t12274 goal := AffineWireTree.combine t12274 l12274 goal solve12275 solve12276
theorem solve12273 : AffineWireTree.Solves t12273 goal := AffineWireTree.combine t12273 l12273 goal solve12274 solve12277
theorem solve12272 : AffineWireTree.Solves t12272 goal := N12272.conclusion
theorem solve12271 : AffineWireTree.Solves t12271 goal := N12271.conclusion
theorem solve12270 : AffineWireTree.Solves t12270 goal := N12270.conclusion
theorem solve12269 : AffineWireTree.Solves t12269 goal := N12269.conclusion
theorem solve12268 : AffineWireTree.Solves t12268 goal := AffineWireTree.combine t12268 l12268 goal solve12269 solve12270
theorem solve12267 : AffineWireTree.Solves t12267 goal := AffineWireTree.combine t12267 l12267 goal solve12268 solve12271
theorem solve12266 : AffineWireTree.Solves t12266 goal := N12266.conclusion
theorem solve12265 : AffineWireTree.Solves t12265 goal := N12265.conclusion
theorem solve12264 : AffineWireTree.Solves t12264 goal := N12264.conclusion
theorem solve12263 : AffineWireTree.Solves t12263 goal := N12263.conclusion
theorem solve12262 : AffineWireTree.Solves t12262 goal := AffineWireTree.combine t12262 l12262 goal solve12263 solve12264
theorem solve12261 : AffineWireTree.Solves t12261 goal := AffineWireTree.combine t12261 l12261 goal solve12262 solve12265
theorem solve12260 : AffineWireTree.Solves t12260 goal := AffineWireTree.combine t12260 l12260 goal solve12261 solve12266
theorem solve12259 : AffineWireTree.Solves t12259 goal := AffineWireTree.combine t12259 l12259 goal solve12260 solve12267
theorem solve12258 : AffineWireTree.Solves t12258 goal := N12258.conclusion
theorem solve12257 : AffineWireTree.Solves t12257 goal := N12257.conclusion
theorem solve12256 : AffineWireTree.Solves t12256 goal := N12256.conclusion
theorem solve12255 : AffineWireTree.Solves t12255 goal := AffineWireTree.combine t12255 l12255 goal solve12256 solve12257
theorem solve12254 : AffineWireTree.Solves t12254 goal := N12254.conclusion
theorem solve12253 : AffineWireTree.Solves t12253 goal := N12253.conclusion
theorem solve12252 : AffineWireTree.Solves t12252 goal := AffineWireTree.combine t12252 l12252 goal solve12253 solve12254
theorem solve12251 : AffineWireTree.Solves t12251 goal := AffineWireTree.combine t12251 l12251 goal solve12252 solve12255
theorem solve12250 : AffineWireTree.Solves t12250 goal := N12250.conclusion
theorem solve12249 : AffineWireTree.Solves t12249 goal := AffineWireTree.combine t12249 l12249 goal solve12250 solve12251
theorem solve12248 : AffineWireTree.Solves t12248 goal := AffineWireTree.combine t12248 l12248 goal solve12249 solve12258
theorem solve12247 : AffineWireTree.Solves t12247 goal := AffineWireTree.combine t12247 l12247 goal solve12248 solve12259
theorem solve12246 : AffineWireTree.Solves t12246 goal := N12246.conclusion
theorem solve12245 : AffineWireTree.Solves t12245 goal := N12245.conclusion
theorem solve12244 : AffineWireTree.Solves t12244 goal := N12244.conclusion
theorem solve12243 : AffineWireTree.Solves t12243 goal := AffineWireTree.combine t12243 l12243 goal solve12244 solve12245
theorem solve12242 : AffineWireTree.Solves t12242 goal := AffineWireTree.combine t12242 l12242 goal solve12243 solve12246
theorem solve12241 : AffineWireTree.Solves t12241 goal := N12241.conclusion
theorem solve12240 : AffineWireTree.Solves t12240 goal := N12240.conclusion
theorem solve12239 : AffineWireTree.Solves t12239 goal := AffineWireTree.combine t12239 l12239 goal solve12240 solve12241
theorem solve12238 : AffineWireTree.Solves t12238 goal := AffineWireTree.combine t12238 l12238 goal solve12239 solve12242
theorem solve12237 : AffineWireTree.Solves t12237 goal := N12237.conclusion
theorem solve12236 : AffineWireTree.Solves t12236 goal := N12236.conclusion
theorem solve12235 : AffineWireTree.Solves t12235 goal := AffineWireTree.combine t12235 l12235 goal solve12236 solve12237
theorem solve12234 : AffineWireTree.Solves t12234 goal := N12234.conclusion
theorem solve12233 : AffineWireTree.Solves t12233 goal := AffineWireTree.combine t12233 l12233 goal solve12234 solve12235
theorem solve12232 : AffineWireTree.Solves t12232 goal := AffineWireTree.combine t12232 l12232 goal solve12233 solve12238
theorem solve12231 : AffineWireTree.Solves t12231 goal := AffineWireTree.combine t12231 l12231 goal solve12232 solve12247
theorem solve12230 : AffineWireTree.Solves t12230 goal := AffineWireTree.combine t12230 l12230 goal solve12231 solve12272
theorem solve12229 : AffineWireTree.Solves t12229 goal := AffineWireTree.combine t12229 l12229 goal solve12230 solve12273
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12109 : Valid t12109 x := by
      refine push_valid 38 t12108 ⟨l12108, false⟩ x v12108 ?_
      change 0 ≤ evalLinear l12108 x
      rw [e12108]
      exact hpos 4412 (by decide)
    have e12109 : evalLinear l12109 x = signedMass w 3667 := eval_mask w 3667 l12109 (by decide +kernel)
    have v12110 : Valid t12110 x := by
      refine push_valid 38 t12109 ⟨l12109, false⟩ x v12109 ?_
      change 0 ≤ evalLinear l12109 x
      rw [e12109]
      exact hpos 3667 (by decide)
    have e12110 : evalLinear l12110 x = signedMass w 1231 := eval_mask w 1231 l12110 (by decide +kernel)
    have v12111 : Valid t12111 x := by
      refine push_valid 38 t12110 ⟨l12110, false⟩ x v12110 ?_
      change 0 ≤ evalLinear l12110 x
      rw [e12110]
      exact hpos 1231 (by decide)
    have e12111 : evalLinear l12111 x = signedMass w 1444 := eval_mask w 1444 l12111 (by decide +kernel)
    have v12227 : Valid t12227 x := by
      refine push_valid 38 t12111 ⟨negLinear l12111, true⟩ x v12111 ?_
      change 0 < evalLinear (negLinear l12111) x
      rw [evalLinear_neg, e12111]
      exact neg_pos.mpr (hneg 1444 (by decide))
    have e12227 : evalLinear l12227 x = signedMass w 6713 := eval_mask w 6713 l12227 (by decide +kernel)
    have v12228 : Valid t12228 x := by
      refine push_valid 38 t12227 ⟨l12227, false⟩ x v12227 ?_
      change 0 ≤ evalLinear l12227 x
      rw [e12227]
      exact hpos 6713 (by decide)
    have e12228 : evalLinear l12228 x = signedMass w 3155 := eval_mask w 3155 l12228 (by decide +kernel)
    have v12229 : Valid t12229 x := by
      refine push_valid 38 t12228 ⟨l12228, false⟩ x v12228 ?_
      change 0 ≤ evalLinear l12228 x
      rw [e12228]
      exact hpos 3155 (by decide)
    exact solve12229 x (fun j => hw.nonneg _) (weights_mass w hw) v12229
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
