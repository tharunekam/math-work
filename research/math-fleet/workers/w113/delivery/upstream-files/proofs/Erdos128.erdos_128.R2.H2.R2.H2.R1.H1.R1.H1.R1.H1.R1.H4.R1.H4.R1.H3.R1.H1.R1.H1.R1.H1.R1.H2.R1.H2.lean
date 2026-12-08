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
def t12286 := AffineClosure.negative t12228 l12228
def l12286 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12287 := AffineClosure.positive t12286 l12286
def l12287 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12288 := AffineClosure.positive t12287 l12287
def l12288 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12289 := AffineClosure.positive t12288 l12288
def l12289 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12290 := AffineClosure.positive t12289 l12289
def t12291 := AffineClosure.negative t12289 l12289
def l12291 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12292 := AffineClosure.positive t12291 l12291
def t12293 := AffineClosure.negative t12291 l12291
def l12293 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12294 := AffineClosure.positive t12293 l12293
def t12295 := AffineClosure.negative t12293 l12293
def t12296 := AffineClosure.negative t12288 l12288
def l12296 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12297 := AffineClosure.positive t12296 l12296
def t12298 := AffineClosure.negative t12296 l12296
def l12298 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t12299 := AffineClosure.positive t12298 l12298
def t12300 := AffineClosure.negative t12298 l12298
def l12300 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t12301 := AffineClosure.positive t12300 l12300
def t12302 := AffineClosure.negative t12300 l12300
def l12302 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12303 := AffineClosure.positive t12302 l12302
def l12303 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12304 := AffineClosure.positive t12303 l12303
def t12305 := AffineClosure.negative t12303 l12303
def t12306 := AffineClosure.negative t12302 l12302
def t12307 := AffineClosure.negative t12287 l12287
def l12307 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12308 := AffineClosure.positive t12307 l12307
def l12308 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12309 := AffineClosure.positive t12308 l12308
def t12310 := AffineClosure.negative t12308 l12308
def l12310 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12311 := AffineClosure.positive t12310 l12310
def l12311 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12312 := AffineClosure.positive t12311 l12311
def t12313 := AffineClosure.negative t12311 l12311
def l12313 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12314 := AffineClosure.positive t12313 l12313
def t12315 := AffineClosure.negative t12313 l12313
def l12315 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12316 := AffineClosure.positive t12315 l12315
def t12317 := AffineClosure.negative t12315 l12315
def t12318 := AffineClosure.negative t12310 l12310
def l12318 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t12319 := AffineClosure.positive t12318 l12318
def l12319 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12320 := AffineClosure.positive t12319 l12319
def l12320 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12321 := AffineClosure.positive t12320 l12320
def t12322 := AffineClosure.negative t12320 l12320
def l12322 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12323 := AffineClosure.positive t12322 l12322
def t12324 := AffineClosure.negative t12322 l12322
def t12325 := AffineClosure.negative t12319 l12319
def t12326 := AffineClosure.negative t12318 l12318
def l12326 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t12327 := AffineClosure.positive t12326 l12326
def t12328 := AffineClosure.negative t12326 l12326
def t12329 := AffineClosure.negative t12307 l12307
def l12329 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12330 := AffineClosure.positive t12329 l12329
def l12330 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1]
def t12331 := AffineClosure.positive t12330 l12330
def l12331 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t12332 := AffineClosure.positive t12331 l12331
def t12333 := AffineClosure.negative t12331 l12331
def t12334 := AffineClosure.negative t12330 l12330
def l12334 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12335 := AffineClosure.positive t12334 l12334
def l12335 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12336 := AffineClosure.positive t12335 l12335
def t12337 := AffineClosure.negative t12335 l12335
def t12338 := AffineClosure.negative t12334 l12334
def l12338 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12339 := AffineClosure.positive t12338 l12338
def t12340 := AffineClosure.negative t12338 l12338
def t12341 := AffineClosure.negative t12329 l12329
def t12342 := AffineClosure.negative t12286 l12286
def l12342 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12343 := AffineClosure.positive t12342 l12342
def l12343 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12344 := AffineClosure.positive t12343 l12343
def l12344 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12345 := AffineClosure.positive t12344 l12344
def l12345 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12346 := AffineClosure.positive t12345 l12345
def t12347 := AffineClosure.negative t12345 l12345
def l12347 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12348 := AffineClosure.positive t12347 l12347
def t12349 := AffineClosure.negative t12347 l12347
def t12350 := AffineClosure.negative t12344 l12344
def t12351 := AffineClosure.negative t12343 l12343
def l12351 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12352 := AffineClosure.positive t12351 l12351
def t12353 := AffineClosure.negative t12351 l12351
def l12353 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12354 := AffineClosure.positive t12353 l12353
def l12354 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12355 := AffineClosure.positive t12354 l12354
def l12355 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t12356 := AffineClosure.positive t12355 l12355
def t12357 := AffineClosure.negative t12355 l12355
def t12358 := AffineClosure.negative t12354 l12354
def t12359 := AffineClosure.negative t12353 l12353
def l12359 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t12360 := AffineClosure.positive t12359 l12359
def l12360 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t12361 := AffineClosure.positive t12360 l12360
def t12362 := AffineClosure.negative t12360 l12360
def t12363 := AffineClosure.negative t12359 l12359
def l12363 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t12364 := AffineClosure.positive t12363 l12363
def t12365 := AffineClosure.negative t12363 l12363
def l12365 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t12366 := AffineClosure.positive t12365 l12365
def t12367 := AffineClosure.negative t12365 l12365
def t12368 := AffineClosure.negative t12342 l12342
def l12368 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12369 := AffineClosure.positive t12368 l12368
def l12369 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12370 := AffineClosure.positive t12369 l12369
def l12370 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12371 := AffineClosure.positive t12370 l12370
def t12372 := AffineClosure.negative t12370 l12370
def l12372 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12373 := AffineClosure.positive t12372 l12372
def t12374 := AffineClosure.negative t12372 l12372
def t12375 := AffineClosure.negative t12369 l12369
def l12375 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t12376 := AffineClosure.positive t12375 l12375
def l12376 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12377 := AffineClosure.positive t12376 l12376
def l12377 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12378 := AffineClosure.positive t12377 l12377
def t12379 := AffineClosure.negative t12377 l12377
def t12380 := AffineClosure.negative t12376 l12376
def t12381 := AffineClosure.negative t12375 l12375
def t12382 := AffineClosure.negative t12368 l12368
def l12382 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12383 := AffineClosure.positive t12382 l12382
def l12383 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12384 := AffineClosure.positive t12383 l12383
def t12385 := AffineClosure.negative t12383 l12383
def t12386 := AffineClosure.negative t12382 l12382
def l12386 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12387 := AffineClosure.positive t12386 l12386
def l12387 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t12388 := AffineClosure.positive t12387 l12387
def l12388 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12389 := AffineClosure.positive t12388 l12388
def t12390 := AffineClosure.negative t12388 l12388
def l12390 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t12391 := AffineClosure.positive t12390 l12390
def l12391 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t12392 := AffineClosure.positive t12391 l12391
def t12393 := AffineClosure.negative t12391 l12391
def t12394 := AffineClosure.negative t12390 l12390
def t12395 := AffineClosure.negative t12387 l12387
def t12396 := AffineClosure.negative t12386 l12386
end W113Vega13.C00

namespace W113Vega13.C00.N12290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2d41d1d977c7cc04436,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01370133060133022404]⟩,⟨2,0x962fbf94b343f1fda0e,0x1001010120001,[.raw 2 0x1f777fd 29 0x13b02193a0a3905350a340a32052c012708210220021e121d02182819]⟩,⟨2,0x49ed315ed3dbdd02c84,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0xfe8e79b02bfd39306,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2d3b1861b26172fdecc,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,0x5aa32570d4bd7c184a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x145442c72b1b89ebac2,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x83b77af780747b196e,0x110101021110,[.raw 2 0x35ddf57 29 0x193a0a3905350a340a32052c012708210220021e121d02182819013b02]⟩,⟨2,0x186beabaf8f9890760c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3f3ab0270e5e2da4458,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013a0137013306]⟩,⟨2,0xf1b5bdcfd23902c146,0x2110010001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x63cc130839bee1906e4,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12290.length) := [(0x2aea9b3ef924812bd34,1,32),(0x1bf123b794b8687bb888,1,50),(0x6d0c8a7a9ea42cd6e0,3,39),(0x14821caaba14214fbd3c,13,35),(0xa6956f39ee6f4d86746,16,52),(0x107d42aee7153fc8518,18,53),(0x32554c15448ba811948,18,57),(0x37a8c171ce321b6e152,19,29),(0x29fcca586d5250d5968,20,34),(0x5295cf1de07a73d0860,22,57),(0x49a5c0ddcb991da07de,23,55),(0x9d6da61bef68cb30124,24,34),(0x1d4be78cc99c4f4c2b0,24,36),(0x917656bd87cfa898c4,24,39),(0x1ca49e2efbb9af85c80,24,44),(0x8778b1ca2823367fbe,25,29),(0x138e0c477dc999151898,25,35),(0x3bc5e8cbbf4c3cca4c,25,42),(0x16320e207d6c14cb2a2c,25,43),(0x10e07b867556cd906bf4,25,54),(0x583bd5c5f18e2a8438,25,56),(0x469bb9955493fa0a36,26,39),(0x1a317ccf9a99a616108,28,57),(0x7385236a56928fe2866,29,29),(0x1790196ae2e7a8363276,29,34),(0x2ac755850ba860077836,29,35),(0x17cbb26068adc4e65d3,29,39),(0x5a99fcddaebcdac6b91,29,43),(0xb728555f6acada6bfae,29,46),(0x88e089a653efff7413a,29,47),(0xe8c2bb35bb988e4fa86,29,50),(0x1b1dafb99ddfeae2db,29,54),(0x748bea6037f75b198bd,29,56),(0x3789d240d441db52600,30,34),(0x18ec9f187098bab40d40,30,35),(0x2962c8e4ed5c8dcc1a,30,39),(0x12faf820ff1c8b86574,30,46),(0x857c0799b9f42c4590c,30,47),(0x7f6fb61ec69c005f042,30,50),(0x63458e530c6cf431f54,30,54),(0x6f057a07b7aab01c58,30,56),(0x1960d4a70f06216eddc8,31,43),(0x39a3cf1c5c277ab425a,31,54),(0x669e31aecc495d3720,31,55),(0x94b95c240cf00183b04,31,56),(0x8f2536ec72e7c6f8464,32,34),(0x88b058c410afa8e0c0,32,39),(0x499aeb683419dfd98e,34,38),(0x48fdff67f77f7f8a8a,35,38),(0x1c48f89992695ac1f9,39,39),(0x1dbf922165212e0caea,39,44),(0x1cb57d3d46b581d4d7d,39,50),(0x11fba223ff298b1cd9,39,53),(0x21eece683ab921320d,39,54),(0x91d32b23d4904d4806,39,57),(0x607ce49c48272bd70c,39,58),(0x6671c835fb98948dff,40,48),(0x236da2c8722edfe3e,40,55),(0x9006d82656b330bf39,42,52),(0x178e4e2d496d6a06f76,42,57),(0x3fad644f5b0444ad03b,43,44),(0xfafd0f5f6875d2dab89,44,50),(0x1056ec23c55423711b83,44,53),(0x6edc98fb20318f3d13d,44,56),(0x1072326c66a962659ebd,46,52),(0x1ed9fc9d44ab7fdfbb76,46,54),(0x1d109211904d6903498c,47,57),(0x1ed61a3f21d17c538da7,49,57),(0x1a74cbe366568bf7b2ba,50,50),(0x15d35130be6702358526,50,53),(0xfb584fdd6be646092b7,50,58),(0x44c3dc58857151f56f1,52,54),(0x8526bd2480e727450d4,52,57),(0x35a5420eb76da176c81,53,53),(0x3eef2f7aa4f6b83f233,53,54),(0xafee80d7f2b48a5ce8a,53,56),(0x2527743c6f3582403e53,54,57),(0xb34b581e13ee9048f73,55,55),(0x547b17ad2bd23a27142f,55,59),(0x1ee3b896b2b94a0f19e3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12290

namespace W113Vega13.C00.N12292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xfe98b6e,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e3a193201290a240a1f0c183c0d013302]⟩,⟨2,0xb09f40,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x40d1ad7,0x110010001211,[.raw 2 0x35f7f75 14 0x13c02013701330132012c012b0a]⟩,⟨2,0x7b063e9,0x110010001112,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x75d2c81,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0x9286247,0x2110010001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x2ad99a2,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x70e29da,0x110101020011,[.raw 2 0x35ddff5 27 0xa3c05380a2e052c2824142302210e1d04192813013a0137013306]⟩,⟨2,0x501ce4c,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12292.length) := [(0x531ef,0,0),(0xa6354,0,1),(0xa602e,0,2),(0xa5f5f,0,3),(0xa5f15,0,4),(0xa5f8c,0,5),(0xa6263,0,6),(0xa6045,0,7),(0xa64ff,0,8),(0xa6473,0,9),(0xa621b,0,10),(0xa628c,0,11),(0xa5f71,0,12),(0x531b2,1,1),(0xa6064,1,2),(0xa60bb,1,3),(0xa600f,1,4),(0xa5ef7,1,5),(0xa620f,1,6),(0xa5ff7,1,7),(0xa62be,1,8),(0xa6305,1,9),(0xa6245,1,10),(0xa6400,1,11),(0xa6069,1,12),(0x5315e,2,2),(0xa61c9,2,3),(0xa62d4,2,4),(0xa638f,2,5),(0xa6274,2,6),(0xa629f,2,7),(0xa5f80,2,8),(0xa6120,2,9),(0xa5e85,2,10),(0xa5f56,2,11),(0xa6391,2,12),(0x5307d,3,3),(0xa63a7,3,4),(0xa6484,3,5),(0xa61fd,3,6),(0xa61f4,3,7),(0xa5e6d,3,8),(0xa5f41,3,9),(0xa6158,3,10),(0xa5f97,3,11),(0xa631a,3,12),(0x11a6edfc,3,35),(0x796eb7ad,3,44),(0x5322c,4,4),(0xa628f,4,5),(0xa5ffe,4,6),(0xa6268,4,7),(0xa5e38,4,8),(0xa5df5,4,9),(0xa614b,4,10),(0xa612e,4,11),(0xa6326,4,12),(0x531b9,5,5),(0xa5fa7,5,6),(0xa6452,5,7),(0xa607b,5,8),(0xa5fa8,5,9),(0xa604c,5,10),(0xa5ec3,5,11),(0xa62c3,5,12),(0x5304b,6,6),(0xa6156,6,7),(0xa628d,6,8),(0xa616c,6,9),(0xa6157,6,10),(0xa62e6,6,11),(0xa6148,6,12),(0x531b9,7,7),(0xa6098,7,8),(0xa60e5,7,9),(0xa5fa0,7,10),(0xa5de9,7,11),(0xa6290,7,12),(0x1f6df794,7,52),(0x53367,8,8),(0xa65be,8,9),(0xa6308,8,10),(0xa60cb,8,11),(0xa5e45,8,12),(0x531ee,9,9),(0xa6270,9,10),(0xa61dd,9,11),(0xa5f61,9,12),(0x3fcdc02,9,39),(0x5334c,10,10),(0xa63ad,10,11),(0xa5e76,10,12),(0x5335c,11,11),(0xa60ff,11,12),(0x53245,12,12),(0x29c6ed9b,22,60),(0x3726a01,24,36),(0x26a92f,24,39),(0x4f707ff,25,32),(0x389d98c1,25,35),(0x29621,25,38),(0x2929bf59,25,43),(0x25dffbe4,25,44),(0x936b526,25,54),(0x1162bbe5,25,55),(0x2d645249,25,56),(0x973853d4,29,35),(0x36905ad8,29,36),(0x22a0612,29,39),(0x1c8b1a5a,29,59),(0x25991639,30,35),(0x608940e,30,43),(0x83f9f7,30,52),(0x195d9b49,30,55),(0x44c9626,30,56),(0x3acf299,32,57),(0x19791daa,32,60),(0x1afd2685,34,35),(0x469566fa,34,43),(0xf85ee5dd,34,44),(0x59f851e,34,52),(0xbd16a1a8,35,36),(0x5c79df3,35,39),(0x442af4d,35,40),(0xa34cadef,35,54),(0xaae2dadb,35,57),(0x11205320,35,58),(0xa3a43a3,36,43),(0x832cc14f,36,51),(0xef37d23,36,52),(0x38e0c868,36,56),(0x485a0bd6,36,58),(0x5ae6495c,37,59),(0x26f5ba4,39,50),(0x43f3014,39,52),(0xd379fa,39,54),(0x412198d,39,55),(0x3eca7ed,39,56),(0x967bcc,40,48),(0x1d237c2,40,52),(0x952c80,40,55),(0x12c1ec4,40,58),(0x1a741d66,43,44),(0x115cd73c,43,54),(0x515ec796,43,58),(0x1fc74124,44,55),(0xff9ccd6,44,57),(0x9e0c8d7f,44,58),(0x846fa108,44,59),(0x294fc2e0,45,58),(0x4aa8ebb7,45,59),(0x1e586e53,46,60),(0x13a7ffa,47,60),(0x1634767e,48,60),(0x1a3cb3d1,50,60),(0x5feb556,51,57),(0x3e3ae12b,52,58),(0x194b681,52,60),(0x39bec70b,54,57),(0x183a8635,54,58),(0x7dcae4b,54,60),(0xcd6608c2,55,58),(0x1019d60,55,60),(0x78ad181d,56,60),(0x46c919e7,57,59),(0x14583be4,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5f404,![5,11,15,-7,-6,-14,14,-7,-14,1,-40,20,25]),(0x1ab95ad,![1,1,2,-4,-2,1,-1,1,1,-2,0,-3,0]),(0xd3448,![6,10,21,-40,-21,12,-8,6,12,-16,-2,-25,4]),(0x6738f,![18,22,-36,-40,1,2,32,-30,2,25,13,9,-14]),(0x3aa3f,![6,-21,-30,40,1,13,10,22,8,3,34,-15,-27]),(0xb6430,![14,-6,17,-14,-26,10,-4,22,36,19,-22,-40,-5]),(0x94ce1,![35,33,-38,-40,-26,-26,24,-36,34,39,30,31,-32])]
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
theorem conclusion : AffineWireTree.Solves t12292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12292

namespace W113Vega13.C00.N12294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x52a9a9b9975b78b47e2ab04,0x2010010000111,[.raw 2 0x3df7fd5 36 0x1380201963d02de3c01c836029335192e642c072808271e20321e0a1d3218281205a31b]⟩,⟨2,0x48124f2aab3ea4b37046d12,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x3fdf6ce3e77db6fc404840e,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0xce3723302f2e7d33df1850,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x12dbd623c0b10b86972f80e,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01370133060133022404]⟩,⟨2,0x25fc3acedbdc39dd80aede6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2e4526ba3a9099828525fb0,0x110101001120,[.raw 2 0x35ddf5f 19 0x13b02053d053805360a22021d061902180f0f]⟩,⟨2,0xc2fcd9ab2e6132cf0b7008,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x224abaee306d958915338,0x2100100111100,[.raw 2 0x37df55f 33 0x4b3d5a391938643601a532052e782c012a081d0a180a131a12080f029d1b012b02]⟩,⟨2,0x50a39cfa4192f1997668220,0x1001010110021,[.raw 2 0x1f775fd 19 0x53d053805360a22021d061902180f0f013b02]⟩,⟨2,0x329c9a7630f1fbaa93c6444,0x110210001110,[.raw 2 0x35f7f57 10 0x13d02013c012f012d06]⟩,⟨2,0x16a3f6b30cbad28b798f324,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x28b6794b863cf6dda39adec,0x210110001110,[.raw 2 0x3dd7f57 10 0x13d02013c0136012d06]⟩,⟨2,0x369f5037eb42923fd54bd6,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013d013c012d06]⟩,⟨2,0x361cec199029d7cf27ba6e,0x1001001112001,[.raw 2 0x1f7d5fd 10 0x13c0136013406013d02]⟩,⟨2,0x1c3bb64ed2144f254511312,0x1101000112001,[.raw 2 0x177f5fd 10 0x13602013d013c013406]⟩,⟨2,0x457e9ffa32ff264fbc553bc,0x1000010111200,[.raw 2 0x1ff757f 25 0x13a02053c0a3b0a380a370a360534052c0a23061d041b0f15]⟩,⟨2,0x18482c6861efad7d8be8524,0x1101000121001,[.raw 2 0x177f77d 38 0x1360202933d01fa3c01c83a01c83801fa347d2c012904263223141e01a01d2819281802c51b]⟩,⟨2,0x5003c1569573b01b5d36ae,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053d053805360a220620021d02180f0f]⟩,⟨2,0x1ccff724c51d72b6ae3cdd0,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013a0137013306]⟩,⟨2,0x10d942d5fed108815e6720e,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x319f7bd382b90de23b72466,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12294.length) := [(0x739f25b00da167ae8d6848a,13,54),(0x3e21093a5bbe7d81ce19eda,14,53),(0x179773dfa43f504d866e3ca,17,54),(0x2c77977a79bc4032e6fdecc,17,60),(0xa8290dec85d1e1d6526cbd2,18,46),(0x5c48790107d97f799944bdc,18,54),(0xb66a79aab3cf73c7e27a8a0,18,60),(0xb475b6ee5a2cb6a156bdff6,19,54),(0x808daf028687b681e36ab1e,19,60),(0x1fc9db838389d8f09225f4c,20,34),(0x458d97c0fa50226ee65943c,20,35),(0x52574f8f11973dd053605a8,21,56),(0x129f9393e7c32c677a2f098,22,35),(0x234ed2e883debb395a6e1e8,22,56),(0x6015a275420256c79072e4,22,57),(0x9326c17ffe2de6cfaa844,23,40),(0x4ecbcf87d5f78bcf6255a8,23,60),(0x29c9ddac71ee950f639f0c,24,24),(0x2d22cd005a18afaab35a3dc,24,25),(0x1471e4f61afbca33f88ce,24,40),(0x448e22bff66834447bc4b28,24,44),(0x80ec0bc04af2efbb5e88d76,24,55),(0x19b2b8c165c421903839c24,24,60),(0x50fe76275d97f72fb12c3c,25,25),(0x819723722f598b7f81e06,25,38),(0x42a78b51b9336b68baaf7c,25,39),(0x559cd7860969fd24cc7ba,25,41),(0x87604f1889e7c46efa1c950,26,34),(0x192e2c39e6a0f6393d9f59b0,26,35),(0x9fffdf198e5dad809199f7c,26,56),(0x60614f2769815cd46712e42,26,57),(0x18a122257a1f369f06e699e,26,58),(0x68bf02a0a829104877fb32,27,39),(0x85b0ff9bced343d2bc7c38e,27,56),(0x3579ffd7ec5481877e9816c,28,29),(0x159b1338e6af27d21c9aa6c,29,30),(0x154581c5ed3476193a4d14c,29,32),(0x281bf563549f5a6309b3b8,29,33),(0x22645b3920e6a45630d30a,29,40),(0xf148d987baa0f564784202,29,41),(0xc58940c58971b1f832d378,29,42),(0x251fdccf4d0a567940f8d74,30,56),(0x2147d620fc0a29de3a07ee2,30,61),(0x603ba9628276ad89526e8aa,31,57),(0x5e0a412a6919e1fde8f2a52,31,61),(0x461197adc4aeb453184a7d8,32,50),(0xda67ba431bbd8eb7aa1cee4,33,57),(0x7c1cfaa46d987fd3b8764e,33,59),(0x2e864f183657acecbf7b842,34,38),(0x1bd0fde9a2a4be205022ba6,35,38),(0x62254a79466739a60154cd4,35,41),(0x8fcd3384111c5e3f44f4f,38,47),(0x7d4ba5d0636da2730e519d,38,55),(0xd37eaaf4de8fa279cd709a,38,58),(0xf94525fdefe51dc5543a0,39,39),(0x169109b58bc8c6ec270ed22,39,44),(0x11ac66b64dd4580c48e421a,39,52),(0x54c793d51eaa1a78b2e851,39,55),(0x7abe36dd9d721b67c6ddb2,40,43),(0x47bfa5b4d5ef1ecb601e70,40,47),(0x1d4d59330d5db0895b202c3,40,48),(0x1320b73e43df995fc274fc9,40,52),(0x151754400c0d4bb45915445,41,52),(0x4a3f455370901d5f2f4bb3,41,54),(0x126a7b38192682744c20d4d,41,56),(0x1323aaddc8b1a9d6717855c,41,58),(0xe9986d1e559dde31db99a1,42,43),(0x1da28a0b52518b0e1bb9cf,42,57),(0x15b2ab56fcf8a21aa9960c,42,58),(0x13467f34bf5bb1c86347fbc,42,61)]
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
theorem conclusion : AffineWireTree.Solves t12294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12294

namespace W113Vega13.C00.N12295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xa2ba686b832f7283628d2c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01370133060133022404]⟩,⟨2,0x1d663ff94198bd6392acf2c,0x1001010110201,[.raw 2 0x1f775fd 21 0xa3d0f3a053805360a22021d061b02180f11013b02]⟩,⟨2,0x163fda50e662e1303515124,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xa3c0922802ce7d56050a0a,0x1000010121100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xf6c02f4be8ec69424ec538,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x85398e59b182b7528e2206,0x1000010111200,[.raw 2 0x1ff757f 23 0x13a02053d0a3b053805370536052c041d041b02160f13]⟩,⟨2,0x109596449900c937a0c377e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x7a361cf6aa3ad8a806305e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x13896e9ccc6e03426af1a8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133013206012d02]⟩,⟨2,0x4ce068d0014770ed19368,0x1101000111002,[.raw 2 0x177f57f 10 0x13602013c0130012d06]⟩,⟨2,0x509374009ecc598d83118e,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013a0137013306]⟩,⟨2,0x1a2d08a70e0a5107f6c5e0a,0x110102001110,[.raw 2 0x35dff57 8 0x13b02013d020704]⟩,⟨2,0x1a2fac455590d74b1bad73c,0x2010010000111,[.raw 2 0x3df7fd5 12 0x13802013c013b0136020708]⟩,⟨2,0x1b80fa0c06e792a33bf25c4,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13d02013b020704]⟩,⟨2,0xe973ee04f74a6d330ca16,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13d0205391422021f041e021d02180f0d]⟩,⟨2,0x12a7b9d37fc83a5d0f02784,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4e82c89493259628d127c,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x184883b40aa8d75dcd20992,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x1a51d1cf6d4aabdf52a92c,0x110112001110,[.raw 2 0x35d7f57 8 0x13b020704013d02]⟩,⟨2,0x796a83041daa48285cd16,0x2100100111100,[.raw 2 0x37df55f 25 0xf390f3614320f2c0a24021d021b0218021202102315012b02]⟩,⟨2,0xd07d79845908fbcb7bb72,0x2110110001110,[.raw 2 0x35d7f57 25 0x193905380a37052e0a24041f061d0418021304102315013d02]⟩,⟨2,0xb70d75a12f9b8fbd32f3d6,0x110110201110,[.raw 2 0x35d7f57 17 0x5391422021f041e021d02180f0d013d02]⟩,⟨2,0x2ae7b84e2cebad6eaa1ac0,0x2110010001110,[.raw 2 0x35f7f57 27 0x139021e3d0a3c053814320530052f052c012a0a1d0a1702124117]⟩,⟨2,0xa5b764845944f48814a256,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0x40608460ccb5f24cab227c,0x1110010001210,[.raw 2 0x15f7f77 14 0x13902013d013701330130012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12295.length) := [(0x2cc8540f6754a83821fd348,13,35),(0x4c5aa59d2895b766bae7d9e,13,54),(0xa2e3d9e74b492f3d08d204,14,25),(0x2d215a044efde67c9d3e41e,14,57),(0x15583ad9cd46a0599c0f394,16,51),(0x3887db2188eb2034a3f1e86,17,54),(0x39b9a0646a3d5751b93d6c4,18,54),(0x258abea95566fb39b7fc6c8,18,60),(0x3fe3176222de2014cdcff04,20,34),(0xef113182a391302b72fde0,20,35),(0x1070b3208cb20f24d319d62,20,44),(0x3b20d58d7706d9bf5e76d52,21,57),(0x1d601c69be9caf5c8443564,22,34),(0x237ca98459f21f7eca1ddb2,22,56),(0x1fd1914fb9b25c2f98332c2,22,57),(0xe517dd647ac2c3e2004e16,23,58),(0x19e8d0291d0f8ae3f9cc458,24,25),(0x43d33f4502ca2704a3318,24,40),(0x639919bac1663f54b3ef0f2,24,55),(0x10b9d7958a105803bbeadb0,24,60),(0x46f45665dedb69d8751d8,25,38),(0xe1bd61531566a0fbac288,25,40),(0x419b6d04acddc82c8e20ea2,25,43),(0x43c80c7e96473d465ccca2a,25,61),(0xc8572bac3f176db1b87558c,26,34),(0xb846a9984dad2f2e5aad22,26,56),(0x9db45c9ea390b608df3186,26,57),(0x52844d5363b33e6659d92f6,27,43),(0x1babd1f873a579759f8927c,27,48),(0x60e04c8b159509aa6b5e78,28,29),(0xe3095e066a444434b59924,29,30),(0x5d8e3afebd63c4a8becb1c,29,32),(0x42364cba348d89069146480,29,34),(0x39ec82283ecc9228079c84,29,40),(0x4aad6f0fdbbb2bee0faab8,29,41),(0x1fc3bf638347a9e1263d66,29,42),(0x16bd2ffc9b5392608c3fa7a,30,57),(0x267360576610f48d09679a,31,57),(0x282d2fed261b44bb67ee9d8,32,59),(0x89445dc159b9923f0a2900,33,34),(0x5328dded590c579c16d0ed8,33,57),(0x141c138ea5a45a1c703b4d6,34,38),(0xf6ef1bb01558cdf92ceb0,34,41),(0xa33e38682b73b1ed1620fe,35,39),(0x17ffbf839a039e36738a4cc,35,41),(0x245744a2c72af0aee76a9,39,39),(0x92fbebf137aead796f27e0,39,44),(0x1193bff00297c9313f1b0c,39,45),(0x3259ab16fd806486bd4f41,39,52),(0x290382e5c2e9cfa01426aa,39,55),(0x4e4cb85338a8c31d8bd49b,39,59),(0x1dab5f2c186d011536870,40,40),(0x41734432cd9ac253d3665d,40,43),(0xe857e7eb05831f7b201be2,40,48),(0x53428cb5c8d4cfd1b5ab6e,40,52),(0x72fb2d40d02a7ef3ed41,40,54),(0x6f91a6a6ca132ae0d0458a,40,58),(0x17626c623fc305e89cbfec,40,61),(0x592aeb64bf224b18147c1f,41,54),(0x192a15bc755b5899e79e74,41,56),(0x61776da7642431dbad6645,41,61),(0xa3a2da0c9a11fdf2e75a8,42,48),(0x3cfd9e44379ff07fd58f27,42,58),(0x5f865d57e1867ccb92dd751,44,50),(0x4a8e43e5c485ec2b2fbf2b4,46,54),(0xf84f53a2cc259197435284,50,50),(0x1262eef069dd1dafcbbb259,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12295

namespace W113Vega13.C00.N12297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd6af075f51791d6a3bbe8,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0xf1219e69c4ca3fd330aa8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x22ad0f143122730ea1fdc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3d2dbb4a34317d9c492808,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0xd5f7aee3486a22afce394,0x1000110121100,[.raw 2 0x1fd775f 29 0x323b0a3919380a3614344132232c02280a24021f141916186919013302]⟩,⟨2,0x12999016c7710aae740c68,0x1000210111100,[.raw 2 0x1ff755f 29 0x323b0a3919380a3614344132232c02280a24021f141916186919013a02]⟩,⟨2,0x2c0cc44c8ec22dabb1a3be,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0xd45d1927feaf09947856e,0x210110001110,[.raw 2 0x3dd7f57 10 0x13b020136012c012b06]⟩,⟨2,0x8e6d21310ee1a3ca59e6e,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0xc485c8f7b47900ef31d7a,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x23fa71c8d176118f6138c,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x136012c012b06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12297.length) := [(0x18e21540095d410ad18a10,3,38),(0xe546ec186403a0a065610,9,39),(0x1365b1885b7566c560cab6,13,52),(0x240f6c881854ae9aa30920,14,50),(0x515a461735d3f51608901c,14,58),(0x1975ab37cab323867b04b4,15,35),(0x1fc51df9ba4a9063be6ae6,15,59),(0x256a137df0a934ee5e3930,16,35),(0x1398e0795fc6f058d7e4c8,18,50),(0x296bb54f6dae0a3f4e9900,18,52),(0x39ef40d4243d69922feeb4,18,58),(0x2f0effa023ebfe01a4aeb0,19,54),(0x1818553d57ec6463369236,20,59),(0xc82708bb897165d3a11c,22,54),(0x69ebe8b678768c1c67214,23,50),(0x163912b07aaf4d4dedb404,24,24),(0x6b07f1943d11f6f58b680,24,25),(0x278f2e46134d630f3382c,24,39),(0x10b93dbf298ace965dc840,24,46),(0x424b9412c073c228404e5a,25,44),(0xe0f7bc3838b52e96361a2,25,50),(0x1e1e21f5e846934c2ed9c2,25,52),(0xfb23394b21e153a780844,25,54),(0x1198c072062edeab9e1f56,25,55),(0x43f4c1b088e7414d0f8c88,25,56),(0x45d3e6b2eb54f78dc14f80,25,57),(0xf2fa28f25c1214f74fb68,25,59),(0x7480720acbc6aa11a5ff54,26,35),(0x7c5fc76f36cada27ed8d14,27,35),(0x474401017c3597867f36d8,27,50),(0x515a57865b81f04e33c584,28,35),(0x16f4390390798cf7465e6c,29,29),(0x27ebf75f8afc8ced7a3390,29,34),(0x1e49903b127a149d613124,29,36),(0x5b6e14362496c1c16e99fa,29,58),(0x6271ba730107788eda5ff0,30,51),(0x587c59dc7abbb0b1e4e410,30,59),(0x2a0a0487eff7d240e0af78,31,52),(0x91e2533c7b1bcb6639651c,31,56),(0x184e0a06b7a2c273d32546,32,59),(0x58ee227b30ddc92a7340d8,33,35),(0xf80b2143c1c2394bebb6,35,40),(0xd59a72997588d28a2ae54,35,41),(0xc66bcbb7bd6d789ba676c,35,42),(0x855425fe18e9fea6e687a,35,54),(0x9445e7e6958ef098bfae7c,36,56),(0x479baf37e4cd6377c19ab,38,59),(0xd9e883fd18e0dcbba91,39,39),(0xf79140d20bf4f2e614633,39,44),(0x8d0b8fbb941d8352b7d7f,39,52),(0x1375f707834144ffed97d,39,55),(0x440fabc9bcf97f739e8eb,40,47),(0x355857c531ceb296522cb,40,50),(0xb1f238d255b06095b63f4,40,52),(0x59d470dcb33344419246d,41,52),(0x356671bc5a38d8c09bdde,41,54),(0x1e6b8c7bce44cf75963ea,42,58),(0x4bfe077f6c5f248ec38f3a,43,44),(0x3173785307bf6e54dd196e,43,55),(0x9e003e7b15c727b825a156,44,46),(0x178c89497b702562a2d4a35,44,50),(0x2876a007899c6a16eccf33,44,53),(0x2f1440fe0dce4aa64f122c,44,57),(0x9caf5ac7d4fe78e33b7281,44,58),(0x1f31fcaead09a0ee0b2957,45,50),(0xcd1653bf6c0fd7d9afbb20,46,54),(0x1ba9e09de16ebe8429a41,46,55),(0xc6669b5e8567334e566f4,47,54),(0x539996c127232a7f3ddf59,48,48),(0x620393894015dde04df0d5,48,56),(0x20db3fa88af1036ad0c31b,49,56),(0xda1ecfbaea16b014f11d34,49,57),(0x92565f1945b2707e4b8fd2,50,54),(0x141eb6f5aa0752221590e6,52,57),(0xd97f447ec9c308422e5fbf,53,57),(0xa092901fd4a5202f312ee4,54,56),(0x61218218ee752e2ea3880a,54,58),(0x258f5195d6b8c6035fb4b,56,56),(0x752cef377b9eec25783530,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12297

namespace W113Vega13.C00.N12299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,33766,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,98381,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x19083,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,21907,0x1000010111102,[.raw 2 0x1ff755f 14 0x13c013801360134012c0a013a02]⟩,⟨2,79591,0x1000210111100,[.raw 2 0x1ff755f 27 0xa3c0539053805360a3405320a2c142402190618020f1e17013a02]⟩,⟨2,0x1a41d,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,61370,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x220db,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x13b02013c013a01390134012c0a]⟩,⟨2,0x1c48a,0x2010010000111,[.raw 2 0x3df7fd5 30 0x13802373c0f3b14362335142e232c03270820081d021910120211018719]⟩,⟨2,98111,0x110112001110,[.raw 2 0x35d7f57 14 0x13c013a01390134012c0a013b02]⟩,⟨2,64094,0x110110201110,[.raw 2 0x35d7f57 17 0x5391422021f041e021d02180f0d013b02]⟩,⟨2,77367,0x1010010000112,[.raw 2 0x1df7fd7 14 0x13802013c013a01360134012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12299.length) := [(2830,0,0),(5887,0,1),(7177,0,2),(7284,0,3),(6819,0,4),(6731,0,5),(6453,0,6),(7217,0,7),(6817,0,8),(6621,0,9),(6006,0,10),(5354,0,11),(6735,0,12),(3020,1,1),(6908,1,2),(6963,1,3),(6892,1,4),(6608,1,5),(6464,1,6),(7080,1,7),(6682,1,8),(6416,1,9),(6015,1,10),(5717,1,11),(6968,1,12),(3053,2,2),(5737,2,3),(6502,2,4),(6385,2,5),(6538,2,6),(6368,2,7),(6387,2,8),(5988,2,9),(6705,2,10),(6957,2,11),(6738,2,12),(0x192614,2,57),(2641,3,3),(6713,3,4),(6286,3,5),(6647,3,6),(5945,3,7),(6238,3,8),(5655,3,9),(6494,3,10),(7680,3,11),(7319,3,12),(0x188330,3,44),(0x1c86c5,3,45),(20584,3,51),(0xaea31,3,54),(3009,4,4),(6586,4,5),(6612,4,6),(6104,4,7),(6528,4,8),(7220,4,9),(7153,4,10),(7089,4,11),(5684,4,12),(3253,5,5),(6547,5,6),(6443,5,7),(6470,5,8),(6362,5,9),(6555,5,10),(6693,5,11),(6641,5,12),(3256,6,6),(6510,6,7),(6547,6,8),(6606,6,9),(6449,6,10),(6553,6,11),(6582,6,12),(3189,7,7),(6429,7,8),(6338,7,9),(7063,7,10),(6757,7,11),(6202,7,12),(0x652a3,7,50),(0x10bcd6,7,52),(3223,8,8),(6346,8,9),(6601,8,10),(6697,8,11),(6595,8,12),(2734,9,9),(5829,9,10),(7057,9,11),(7902,9,12),(0x185d28,9,34),(0x2b0da5,9,57),(2871,10,10),(5792,10,11),(7579,10,12),(3094,11,11),(6925,11,12),(2447,12,12),(5719,24,39),(0xebfa6,25,35),(24016,25,44),(65031,25,50),(0x2b27b,25,51),(0x7753a,25,54),(0x2d1c0,25,56),(99384,29,31),(0xb22b3,29,35),(60653,29,44),(0x39a14,29,52),(0x2f430,29,54),(0x2b688,29,55),(27872,30,51),(0x41fc1,31,52),(0x59646,32,34),(0x8ee55,34,35),(57730,34,38),(0x68516,34,46),(0xeeb5a,34,52),(0xe0b45,34,54),(0xac533,34,55),(0x63c99,35,35),(0x142c54,35,44),(0x6ce1c,35,45),(0xdbd09,35,49),(0x418d3,35,52),(57033,35,54),(0x124a51,35,56),(0x25998c,35,57),(0x9e1a4,35,58),(0x2bcb12,36,51),(0x24058,36,54),(3493,39,44),(11565,39,55),(4358,40,48),(5214,40,50),(61100,40,52),(0xbfedb,44,50),(0x11fb8d,44,57),(0xe5cde,44,58),(0xbe13a,45,50),(0xcc1e1,45,58),(77432,46,49),(0x13f528,46,54),(0x130d28,48,57),(0x4e995,49,57),(0x217c5,49,58),(0x59975,49,59),(0x22091,50,54),(0x28164,50,57),(0x763ae,51,57),(0x1bdc9f,51,58),(0x12fb40,52,57),(0x5023e,52,58),(0x23c6b,52,60),(0x46b38,54,54),(0x57346,54,57),(0x3ea35,54,58),(0x49cc0,54,60),(44355,55,60),(0x54f7d,56,57),(0x40b4a,56,58),(0xba280,57,57),(0x3aa7d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(896,![11,1,-18,-36,17,-6,1,-4,-6,-39,-17,12,40]),(12456,![1,0,-2,3,4,0,0,3,0,-3,0,2,-4]),(1463,![18,9,10,-17,-12,1,-7,22,3,-19,11,-40,-10]),(970,![40,33,-18,-27,-26,-6,3,-25,-8,6,35,39,-29]),(2454,![7,-1,-7,5,4,13,-40,-3,15,2,1,3,4])]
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
theorem conclusion : AffineWireTree.Solves t12299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12299

namespace W113Vega13.C00.N12301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7ab756e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x2040fda,0x1000110121100,[.raw 2 0x1fd775f 33 0x193d2d3919381436283414322d2c012801dc24322310195018060f01d71b013302]⟩,⟨2,0x55be150,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x405ccd8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133013206012d02]⟩,⟨2,0x3daeccb,0x111001020011,[.raw 2 0x357dff5 33 0x13302193d2d3919381436283414322d2c012801dc24322310195018060f01d71b]⟩,⟨2,0xce1480,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013b02]⟩,⟨2,0x6195f8c,0x110110201110,[.raw 2 0x35d7f57 17 0x5391422021f041e021d02180f0d013b02]⟩,⟨2,0x5756e9c,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13b0205391422021f041e021d02180f0d]⟩,⟨2,0xac26c54,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x7e23ee0,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x5ad1bea,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12301.length) := [(0x1a1f4,0,0),(0x349c1,0,1),(0x346d3,0,2),(0x3468b,0,3),(0x344c1,0,4),(0x347ad,0,5),(0x34558,0,6),(0x346f8,0,7),(0x3459b,0,8),(0x3491b,0,9),(0x346c4,0,10),(0x345bb,0,11),(0x343ed,0,12),(0x1a26d,1,1),(0x3458b,1,2),(0x34539,1,3),(0x34608,1,4),(0x346b5,1,5),(0x3443d,1,6),(0x34721,1,7),(0x3474c,1,8),(0x34416,1,9),(0x34728,1,10),(0x344b3,1,11),(0x34470,1,12),(0x1b14a2a4,1,57),(0x1a250,2,2),(0x346f7,2,3),(0x3475b,2,4),(0x345c2,2,5),(0x34675,2,6),(0x344fd,2,7),(0x346be,2,8),(0x344c9,2,9),(0x346d3,2,10),(0x34746,2,11),(0x3452c,2,12),(0x1a225,3,3),(0x344c5,3,4),(0x34618,3,5),(0x345bb,3,6),(0x346e9,3,7),(0x34533,3,8),(0x345b1,3,9),(0x345b2,3,10),(0x34577,3,11),(0x34826,3,12),(0x1a2a1,4,4),(0x3448a,4,5),(0x347cb,4,6),(0x34691,4,7),(0x343c7,4,8),(0x347bc,4,9),(0x3442a,4,10),(0x34551,4,11),(0x349c0,4,12),(0x1a342,5,5),(0x34217,5,6),(0x34883,5,7),(0x34947,5,8),(0x34495,5,9),(0x348e5,5,10),(0x34595,5,11),(0x34401,5,12),(0x1a4fd,6,6),(0x344cd,6,7),(0x343a1,6,8),(0x3466f,6,9),(0x342c6,6,10),(0x3461f,6,11),(0x34add,6,12),(0x1a2fa,7,7),(0x34730,7,8),(0x3465f,7,9),(0x3478c,7,10),(0x345f5,7,11),(0x34257,7,12),(0x6eae8c27,7,34),(0xc752b11,7,48),(0x2b2a8c75,7,50),(0x1a34b,8,8),(0x34680,8,9),(0x347b1,8,10),(0x345ed,8,11),(0x3446d,8,12),(0x1a27c,9,9),(0x345a0,9,10),(0x344e7,9,11),(0x3466e,9,12),(0x1a3fb,10,10),(0x34553,10,11),(0x34355,10,12),(0x1a319,11,11),(0x34820,11,12),(0xbbf32be8,11,61),(0x1a418,12,12),(0x27679e3,20,35),(0x6ea0edf,24,25),(0x16ce6fd0,24,36),(0xf0eafac,24,57),(0x10fba010,24,58),(0x771df7,25,28),(0xe221982,25,43),(0x46586ad,25,46),(0xd57ab9c,25,52),(0x1669aaff,25,54),(0x25c9a18,25,56),(0x530cd43,25,59),(0xb0d4af5,25,60),(0x23a51fe6,29,35),(0xc0255,29,54),(0x1de1a365,29,58),(0x35faba8,30,60),(0x158afd19,31,56),(0x9caafeb,31,59),(0x1da9745,31,60),(0x1bcb986e,34,35),(0x427c892,34,51),(0x8c19db71,34,57),(0x43b54619,34,58),(0x173f834f,35,43),(0x1b89c9d3,35,47),(0x12cadf8d,35,50),(0x20be2cfb,35,54),(0x328c95f1,35,61),(0x20e013e3,36,51),(0x1884ed3,36,52),(0x640a8ba,36,54),(0x528e3504,36,60),(0x79567b,39,52),(0xbfb26d,40,48),(0xd145c3,40,60),(0x42705c1,40,61),(0x141777f,41,60),(0xfd37c6e,43,52),(0x1388af38,43,54),(0x3a83c25,43,55),(0xf6ab657,43,60),(0xff8bb23,44,48),(0xc728d29,44,58),(0x9a4a073,44,61),(0x115c9abe,45,60),(0x21ae83f3,45,61),(0x3532eab,46,54),(0x6484918,46,60),(0x291f49c3,48,57),(0xe701aff,48,58),(0x54b3fbf8,50,54),(0x10461dea,50,57),(0xdebc9f,52,57),(0x5c0d0f,52,58),(0xbf06d74,52,59),(0xf3c90a9,54,56),(0x4ffdd46,55,56),(0x882c9d,55,57),(0x1c2f67ea,55,61),(0x258b49ea,56,58),(0x47cc001c,57,60),(0x5089ac4a,57,61),(0x302d9b63,58,60),(0x3f1c0f93,58,61),(0x103b57d6,60,60),(0x1ca192f8,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14994,![9,22,-7,-2,-21,32,-40,21,21,1,34,-3,-39]),(0xf0c840,![4,-2,-1,-2,0,-2,0,2,0,-1,0,-2,1]),(0xcc64b,![40,-20,-9,-19,3,-17,-3,16,-2,-13,-2,-20,14]),(0xdce3cf,![1,-2,-2,3,4,-2,1,-2,3,-3,0,2,-2]),(0xff8d7,![10,-16,-21,34,40,-22,11,-24,27,-26,2,17,-21]),(0x1aca7c,![40,-3,-13,-20,5,-13,1,21,-11,9,-3,-29,3]),(0x8523f,![8,27,-38,4,-4,22,-23,15,13,10,40,12,-35]),(0x74266,![19,-25,-16,1,24,40,21,-31,-15,-6,-10,3,-21])]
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
theorem conclusion : AffineWireTree.Solves t12301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12301

namespace W113Vega13.C00.N12304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x177c88d96a6e23058eafc,0x110201000110,[.raw 2 0x35fdfd7 24 0x13f02193a7d367d3003290228322414193c181e1701fa13]⟩,⟨2,0x511516d37dcb54abba2c2,0x110102000110,[.raw 2 0x35dffd7 24 0x13f02193b323619356434192c042801271e191e18019613]⟩,⟨2,0x456b5c74cbbad553f71e4,0x110101000210,[.raw 2 0x35ddff7 25 0x13f02193c053b05380a3605340a2d0128021c0c1a12182d15]⟩,⟨2,0x654f3d017c33e1c799114,0x110102001110,[.raw 2 0x35dff57 10 0x13f020304013b020704]⟩,⟨2,0x1caacea16d09c36ea3e96,0x2101001010011,[.raw 2 0x377ddf5 16 0x13f013e013606013d0134012e022208]⟩,⟨2,0xbb06798cf26e1cf9fb448,0x1001010111201,[.raw 2 0x1f7757d 25 0x193c053b05380a3605340a2d0128021c0c1a12182d15013f02]⟩,⟨2,0xac8bcd6b591c814c6331c,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d0134012e022208013302]⟩,⟨2,0x3161c57237ebef631960e,0x210101000110,[.raw 2 0x3dddfd7 8 0x13f020136020704]⟩,⟨2,0x88431c92cb6d1a3be45ee,0x1001010110021,[.raw 2 0x1f775fd 10 0x13e022204013f020304]⟩,⟨2,0xb3776783d8f32ec423516,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x18cd4cb1594c0eec2204f0,0x110001000211,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1fd222eeebcd5644cd616,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x1a4a66a659d30fc194dc6,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x7d854b3f147adc0459ae,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0xb5a2447c2798ad9007b4,0x110100200110,[.raw 2 0x35dffd7 26 0x13f022204193b323619356434192c042801271e191e18019613]⟩,⟨2,0x1ae5cec0c4b7c46402f0,0x110100201110,[.raw 2 0x35dff57 12 0x13f0222020306013b020704]⟩,⟨2,0x3b0974cedac00d983a070,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x13b02013f0207020306]⟩,⟨2,0x3aeb670b563c206964956,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13b0205391422021f041e021d02180f0d]⟩,⟨2,0x6934f082eb47dedd3bb22,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13e02013f0222020306]⟩,⟨2,0x2e2287935eda151b1751e,0x1000210111100,[.raw 2 0x1ff755f 8 0x132020704013a02]⟩,⟨2,0xde0db4bc32a00f048cb2,0x1001010101201,[.raw 2 0x1f7777d 27 0x13d01360134060a3f0a390538052c02210420061d041904181413]⟩,⟨2,0x1d94b13a39d9b39b37e74,0x1001001110002,[.raw 2 0x1f7d5ff 23 0x13b02053d0a390a360f30052c0a22061f041d0a071913]⟩,⟨2,0x1b102e0c3aeafbf1de6250,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x37b3a38e7edc3e60d4ffa,0x1101000111002,[.raw 2 0x177f57f 31 0x1360201963f7d3d7d3801e1340196307d2c03290228321d1419281702f717]⟩,⟨2,0x3615027bf763bcb1eeb0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x783eb08f0e4367d86d78,0x2101000111001,[.raw 2 0x377f57d 21 0x136020f3f0a38052e052b021e0219041802170f11]⟩,⟨2,0xbd1615971329983103ba2,0x1110010001210,[.raw 2 0x15f7f77 25 0x139020a3d053c053b0a34052f0a2c041d021c021a02180f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12304.length) := [(0xff72609e7c8adc3cec72,3,40),(0xd45440d3b9d4ec1842a6,7,40),(0x6040390f7c34602931f92,13,51),(0xd2bd2473fa91ab001242,13,53),(0x24595702d96fe54f4b7544,13,60),(0x724c5a9ad29db7ea13918,14,25),(0x3babe7f7da610479972e,14,57),(0xcb86c2da7680f01939616,15,54),(0xa05a52dc72c6445039baa,17,54),(0x1e20cad8644de860ec784,18,46),(0x148f4d7762df9d4c9c09c,19,44),(0xec282b952fcb660fe43e0,19,59),(0x519e9ff89163635a94558,20,24),(0x10bb89ea9213b18cacae4e,20,61),(0x2515f9bc4c4b997bdf8b6,21,57),(0x11c76e5e278d70b4ad802,21,62),(0x731c83eec6510b9164404,22,26),(0xf6621956478b9377ed854,22,57),(0x1a1bb07e44b87d883dcb94,24,24),(0x6df0fb98ff199cf9bebc,24,25),(0x32596f911405e4c193c,24,32),(0xf5af8aadc949a66adf98,24,39),(0x330e2faa63fd6745dce2,24,41),(0x872307d1250b8ea5eb0f4,24,61),(0x8cfb36fe98151bf42a96,25,39),(0x80f059183e0da0109704,25,40),(0xd51ee8ec1bb80eccd51d8,25,43),(0x1a39dd45873403aab9cc1c,25,61),(0x39a0fdff1ca492cf70d7f8,26,54),(0x102475505f7266a5873a02,26,56),(0xf30379e03701c90d159f4,27,29),(0x31d0855fb9085479a7370,27,56),(0xc52fcc178de4af6672a90,28,29),(0x45ab3378a8b028dc0c8dc,29,29),(0x4994388934b75aa98cc0,29,32),(0x1a955e9a961776ca82104,29,40),(0xe453c5ce7e0db72c12a0,30,39),(0x98ecb2d4ff4f83962384,31,56),(0x10253a5c712888435a057e,31,57),(0x24ca35c510ee125988510e,33,54),(0x314314377f2519acdba72,33,57),(0x44f0d5d71f5b67c1835bfe,33,60),(0x7abea70b4d049fda69d68,34,38),(0x5a81c83d575ba8bd4790,34,42),(0xa69e8e7ef0df1b9629a70,35,39),(0xd7a400e256fa6241e54c6,35,41),(0x7d9037c31b492b97ea01c,36,38),(0x5cc2b671f681795e19711,38,54),(0x244a937a743120839db78,39,51),(0x31a726f8359da2e4fbd54,39,52),(0x3e2ac6ea9bf7ae47d04,39,57),(0x7ad77a847a22b980dc09b,39,63),(0x19ae60927d0ef826d7e1e,40,46),(0x32dcc1291b915855b9209,40,51),(0x71e4a6675c360395031da,40,52),(0xa96d93b05ed2191cac37,40,57),(0x588d2a6b35cd72440494,40,62),(0x74634d4bf0833dfe07d2f,41,54),(0x28f3b845bcd25163d73b2,41,59),(0xce3ac6c63faebcd360a3,41,60),(0x156192edca22c3c3a48d8,41,61),(0x60c18878d90a3e59b168b,42,48),(0x7d092fc9d8d40710eecc,42,57),(0xe171565d0c4cbc2a7b6b,42,60),(0xca4cc2e20130f0b6b6ea,42,63)]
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
theorem conclusion : AffineWireTree.Solves t12304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12304

namespace W113Vega13.C00.N12305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x18cd7ba89865316a5514ca0,0x1000110121100,[.raw 2 0x1fd775f 23 0x53f053905340532052c142402190618020f1913013302]⟩,⟨2,0x29ec70589df07d9e4578086,0x110101000112,[.raw 2 0x35ddfd7 21 0x53d413c053a3732022a0a24161f161d7811013f02]⟩,⟨2,0x4f72f0d9535049601866020,0x1001010211001,[.raw 2 0x1f77d7d 31 0x13f020a3d143c05380f32052c012714241e230a220220061e0c1d0219281b]⟩,⟨2,0x4ac69a558d5b8ea6c6df62a,0x1001010111002,[.raw 2 0x1f7757f 21 0x13f02053d413c053a3732022a0a24161f161d7811]⟩,⟨2,0x470677f27c1c5cafa6988e8,0x110101200110,[.raw 2 0x35ddfd7 31 0xa3d143c05380f32052c012714241e230a220220061e0c1d0219281b013f02]⟩,⟨2,0x260fd3ae8e3a5d60fedfde4,0x2000100111100,[.raw 2 0x3fdf55f 32 0x13202193e193d193c643a64391936192d192b042801271e19140e0a0d01e11b]⟩,⟨2,0x152b755c0f4e26f3db7f9bc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x12873c20a04cb9b5df7eb76,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x5c2a02f38828d6103077bac,0x1020110101100,[.raw 2 0x1fd775f 12 0x13d0134012e022208013302]⟩,⟨2,0x4c8cd0d2049eb6b9932e3f6,0x110001000211,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x22ba00e66e59456c6ea9fbe,0x111001020011,[.raw 2 0x357dff5 23 0x13302053f053905340532052c142402190618020f1913]⟩,⟨2,0x103ca1a2da30032cec076e,0x2011011000011,[.raw 2 0x3d75ff5 31 0x12b020a3d283928363732282c0a24061f081d0418021304120410020f5f1b]⟩,⟨2,0x73239daf23726f22e47932,0x2111011000011,[.raw 2 0x3575ff5 32 0x193e193d193c643a64391936192d192b042801271e19140e0a0d01e11b013202]⟩,⟨2,0x246cd0a36d494d1a485d294,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13b0205391422021f041e021d02180f0d]⟩,⟨2,0xe4813b26ed5bc123371a68,0x110110001112,[.raw 2 0x35d7f57 23 0x53d0a390a360f30052c0a22061f041d0a071913013b02]⟩,⟨2,0x176dff27d12ccc7326a7e8a,0x1001001110002,[.raw 2 0x1f7d5ff 23 0x13b02053d0a390a360f30052c0a22061f041d0a071913]⟩,⟨2,0x174deaa7612cad2fe507782,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013d0134012e022208]⟩,⟨2,0x244801d6fef96f546f22e50,0x1001010101102,[.raw 2 0x1f7775f 12 0x13d01360134060133022404]⟩,⟨2,0x1b90252668b7c2a3369a494,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x537f7d94856e55281795f16,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0xd39704625e7827cc3a5e3e,0x1101000111002,[.raw 2 0x177f57f 36 0x13602323e048d3d01af3807cf343232643001e12c042a0929022605bc2401e61d088119]⟩,⟨2,0x18a966e6b885693ccbbbbc0,0x1110010001210,[.raw 2 0x15f7f77 25 0x139020a3d053c053b0a34052f0a2c041d021c021a02180f15]⟩,⟨2,0x1fee628c420ee3cb9f2ec6,0x10011001112,[.raw 2 0x3df5f57 31 0x1340201cd3d4b3802cf36142f4b2c032901dc24081f521d0813080f02e317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12305.length) := [(0x2e2a56cb2a20f071335eb32,3,41),(0x26128cee02649ce07339f3e,13,54),(0x1892ec07424470448da4caf6,13,60),(0x27a4db34ec0c31490d5d1ea,14,57),(0xca8be1f1fab2a171f62bac,14,62),(0x13a0889477191159ec0ea250,15,54),(0x3a17ac9312b0057edf9cdbc,16,32),(0x736a47d25ec0c22be57e23a,16,50),(0x29ec9a6bd4c7820938c41c2,16,57),(0x512f282e42f00fe09c2526,17,44),(0xa3f72e3ce5e3cb31d03cc6a,17,50),(0x9c26a8dc7225a440ce922,18,46),(0x4328cf3bdb2c5be8c8abb54,19,60),(0x8df18c61538aa13eeecffa2,20,61),(0x61f4bec2f4ce98353e25d8,21,57),(0x1b33810a3b5b7eae5f4c19c,22,25),(0x5d9ba68688e0647328a1498,22,57),(0x2f52eb2d2513ed3eceae5d8,22,61),(0x71a3c98674653145ca8d70,24,39),(0xa85bf0763fe0f29a8b103f2,24,44),(0x2413c7129ffbd6a24ae53f6,24,54),(0x4303c9b05718a25958e4712,24,61),(0x2509fb90bfe68169ef875c8,25,25),(0x1497b59d33ee9594d66cbe2,25,39),(0x93761a2ccf0bf2451fb7f8,25,40),(0x1be9012d07c8cb3b22ae854,25,43),(0x12c1175958d334d9b41ce9ee,25,54),(0x10ecad6b953c13341615ef6,25,59),(0x4caf6d4470f135424408586,26,54),(0xb5fb2d4b04f9a1cba9a246,26,56),(0x24f79330b8f168627841dd4,26,60),(0x454745aff20b6dbc304a266,26,61),(0x1583d04b60cc9fce9335f0,28,29),(0xcbb688bfe23461735b145c0,29,29),(0x16998bae46d340a247320d0,29,39),(0xbf735b4f05204a26f51d4,29,40),(0x8bc12783dde34c695fb424,29,42),(0xcd3ee73a53fb5d602c1feb6,29,44),(0xa697d2c4eeb0ed4f408c90,30,39),(0x344d99540bb75b602cbfd96,30,46),(0x13a18eee951ef4e886d1ea8,31,46),(0x82dc8f674d55ab83f1397f0,31,60),(0xad48e6a5a99f4157c1519c,32,39),(0x3f9c5e5b8139ddcd4d618fc,33,54),(0xb749e4adbd7c31fc4a8f624,33,57),(0x16db1dae93cd7f393f72fe7c,33,60),(0xb2f064f94002b32e745e66,34,38),(0x435b28edca889e862a3f2d0,35,39),(0xd15a158ff913e4b545e02a,35,41),(0x2a8a9dd8d997ba907bf87ce,36,38),(0x383c174681058d3ce96db8,36,40),(0x94993532d146f4cdaca98e,38,44),(0x2004cd76bae7fd48273aa7,38,54),(0x1e7f14b6d3ac4eb67126fd4,38,58),(0xb24ea874d63a58fb0ffe8c,39,44),(0xc3bdd0c0d32b79302e5845,39,52),(0x540413939ca04dd53cfc9e,39,56),(0x34b7a6945208f3ed5224cd3,39,57),(0x28123da4962566f4053227,39,61),(0x846501bdb38ad75adc7b,40,40),(0xcf9176017f7b48fd31a677,40,46),(0x10504bfca59d9eac7ef5c2f,40,52),(0x9b39cbd6c89e43b7f00963,40,63),(0x26cb6e9c042553a458d5572,41,60),(0x94e05f17e30c260746a51a,42,48),(0x1db4e8891ce7b37b4c8197,42,52),(0xa7341ef6394d9ba6999382,42,57),(0xe0b67d58d246b51295b68d,42,60),(0x1b5fa63d154c9cf6b4e17f0,42,61)]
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
theorem conclusion : AffineWireTree.Solves t12305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12305

namespace W113Vega13.C00.N12306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x19a822bf46c4e0d8d414e,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x11d5628de158ea8618d30,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x285f67208cec7564e885c,0x110110001112,[.raw 2 0x35d7f57 23 0x53d0a390a360f30052c0a22061f041d0a071913013b02]⟩,⟨2,0x2263dbbb8e9221effc130,0x110110201110,[.raw 2 0x35d7f57 17 0x5391422021f041e021d02180f0d013b02]⟩,⟨2,0x2abbc96ba0e3eeab44f90,0x110001000211,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xbff543946cb8f6c43eb2,0x1020110101100,[.raw 2 0x1fd775f 33 0x1af3e323d7d384b3419324b2e0428012732240a1e28192818141401fa1b013302]⟩,⟨2,0x5de20f30ecbbaf7c88b90,0x110001000112,[.raw 2 0x35fdfd7 26 0x13c0219377d367d300329022832240a1d141932181e1701fa15]⟩,⟨2,0x66a6143214215ec479f8,0x2000100111100,[.raw 2 0x3fdf55f 32 0x13202323d193c643a643919361935322d322b042801271e190a0e140d01fa1b]⟩,⟨2,0x35baa42ec962447bdae9a,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x68745a8f7bdc5f65bc64,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x3a5a96c6a068f93efc05c,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,0x3b0dbbc86ff01014cf1a6,0x110100201100,[.raw 2 0x35dff5f 22 0x13e02012a01290128012701261421141a461901af11]⟩,⟨2,0x13d3c7269172fd73e5f52,0x120100101100,[.raw 2 0x37df75f 25 0x13e0205380534052e052b0220041d041904180216040d1415]⟩,⟨2,0x22a0cb6aeda1282b8ca38,0x110001001211,[.raw 2 0x35fdf75 27 0x13e013c013501340209193d4b384b334b2c022a03296e1801e10f]⟩,⟨2,0x5f014638d71affdfc746,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x3634f0ddfb7c633044f8,0x111201000011,[.raw 2 0x357dff5 8 0x13a020132020704]⟩,⟨2,0x2e1ed8c97c8a128972ef2,0x1001010211011,[.raw 2 0x1f77d75 25 0x539053605300a22021d0619021814030f11013e012c012b06]⟩,⟨2,0x33999a20ed2824e0c2a36,0x2110110001110,[.raw 2 0x35d7f57 23 0x53d0f390530052e021f021d0218021302101413013b02]⟩,⟨2,0x1be342068fe67024977d2,0x1001011010211,[.raw 2 0x1f75df5 21 0x53805350534052c021d02190418020e0a11013e02]⟩,⟨2,0xc5f790ea20ea840d0728,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13b0205391422021f041e021d02180f0d]⟩,⟨2,0x37d2b9956c08fb3acac02,0x121001010011,[.raw 2 0x377ddf5 33 0x1330201af3e323d7d384b3419324b2e0428012732240a1e28192818141401fa1b]⟩,⟨2,0xddcece07222f00761726,0x1001010101102,[.raw 2 0x1f7775f 12 0x13d01360134060133022404]⟩,⟨2,0x16ef3889bf80f9476371a,0x1001010101201,[.raw 2 0x1f7777d 25 0x13d0136013406053d0a3905340532052c0220061d02190a11]⟩,⟨2,0x2f514e2419d20e4cd58c,0x110100101200,[.raw 2 0x35df77f 21 0x13e02053805350534052c021d02190418020e0a11]⟩,⟨2,0x1a7d0ad346d596de520f6,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0xbb6e6f99a9859bcf12c0,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x27ce4a7a5eab63fbf5fae,0x1101000111002,[.raw 2 0x177f57f 27 0x1360201af3d4b3802f7344b2c022a032902ac245a1d141802f713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12306.length) := [(0x62daa7e712037e7bad166,3,40),(0x3b377a9e24f949387d778,3,41),(0x22c60ba773c9452fa1548,14,25),(0x65bfda47a0994f1a65a3c,14,57),(0x2d200c79974393b77d4da,15,50),(0x64ac78b902d9c731826a,15,53),(0xca3b8c6ad2d37e44233c8,15,57),(0x205b9c531f56d757f180,16,24),(0x1325b4a380d6a9e616c24,16,48),(0x631e3bf9d32ce423f924,16,57),(0xcc8195de8ff5b508b3c8a,16,62),(0xc4dc16b28dd0a26f73f52,18,50),(0x7d046808e3ee802e2841a,19,60),(0x118ab80c92cb7bd6ea2728,20,61),(0x1716fe8faa3110e5d3314,22,31),(0xc46a7ddd0ffe9814e60c4,22,57),(0x5a6716062857c2b74eee,24,39),(0xdf1656b076093e3b70666,24,62),(0x653e99ce35076c104b0f4,25,25),(0x34e20b9b48a8c5d09caa,25,39),(0xd1456af500a7a587e4a7e,25,43),(0x3334ae210ee6f73715dc8,25,59),(0x8af160a30cce9e93a856a,26,49),(0x4e67f8646bb67a9552342,26,53),(0x2008f1c63b811ec9e90d6,26,57),(0x61eefaeaf68ba51502db4,27,29),(0x32853bb6f19a5f17b27bc,29,29),(0x3f9e52ac0c1170341622,29,39),(0x9fbc690c5eb635e955ee,29,41),(0x428ca0c3bdb360c19ff4,29,42),(0x321b20ac14ecc1f8462be,30,55),(0x3b5828de44a315b78346a,30,58),(0x405071080373456840c26,31,50),(0x88198f3f648df964135d6,31,52),(0x363aa911e9780c051df3a,31,60),(0x7254714114fc3164bf7c8,31,62),(0x29cf686c95a5bd6e7da2,32,53),(0x227f18ae34599bf86e9d0,33,53),(0x1c768067c4bddcb7a247c,33,54),(0x18bdc5c299204d15465396,33,57),(0x3c7962ebd86c15e9d07a8,33,60),(0xbcb69b19e0a9d0f49ca72,33,62),(0x1f920c175450b68d4ce24,35,39),(0x993df4ebb8f28acfd120,36,38),(0x45c9f1523e427d715308,38,62),(0x2db6aa15140d871a233,39,39),(0x102b41fd40fb8a41b351a,39,44),(0x896f500b0bf20c84248a,39,52),(0x18aaa89cd0a12c4725d94,39,57),(0x36d334587478bc362a37,39,60),(0x41e289552cdc6cba964,39,61),(0xc9582bfad9cced98382a,39,62),(0x211dba7c1fdbe5daccf7,40,46),(0xdfa1e76b17283860ea54,40,52),(0x51930aabbf54ea32b240,40,59),(0x6389ec08e67e551839c1,41,52),(0x14e620ac1304a5e9077f1,41,54),(0x1c6cef2c95455004ace12,41,62),(0xb77d9109d99f4186a55d,42,48),(0x6d8b4f66f1a21b1f97b3,42,52),(0xcbf34389efb56ca44d9c,42,57),(0xf58fd3a5ab40c20bbff5,42,60),(0x135e1ceb84044538b331,42,62),(0x6940518287269fa3ed6d9,44,50)]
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
theorem conclusion : AffineWireTree.Solves t12306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12306

namespace W113Vega13.C00.N12309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x186100bde2c096cf555ea6,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0x32e64dab3b1e4986a97974,0x2010010000111,[.raw 2 0x3df7fd5 29 0x138020f3b283932361935322e192c0327041e041d0a190e1804126e19]⟩,⟨2,0xd6188b3c05d84d4ea1d9a,0x1010010000112,[.raw 2 0x1df7fd7 30 0x138027d3b02ac3901c83664351934192c0128012703261e1f1e1e02ac17]⟩,⟨2,0x5595a8b34ed23763ea91c,0x1000110121100,[.raw 2 0x1fd775f 32 0x463b0a3a2338143614344b320a2e2d2c02280a24061f1c191e1801871b013302]⟩,⟨2,0x30e8071cba8ec08125c886,0x20110101100,[.raw 2 0x3fd775f 35 0x13b013a013906283819360a3546331932192e052b0127081d0815061306110e0d731b]⟩,⟨2,0x15f345902b3257597a39c2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2293c6cc6afa4547cae036,0x1000200111100,[.raw 2 0x1fff55f 12 0x13202013b0139012b020b08]⟩,⟨2,0xdabe8eb22385ce1b48c58,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xa4837dbe1f64e36790992,0x10110201100,[.raw 2 0x3dd7f5f 37 0x13b013a0139062d38193655352d332d2c012702a223081a0a195c130811080e100d02e81b]⟩,⟨2,0x19897e91a243aa0d9a4ccc,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0xe360be3b20215dfb725fc,0x110110002110,[.raw 2 0x35d7fd7 10 0x13b02013a0139013506]⟩,⟨2,0x13303494fe90d1eedd8ee,0x110210001110,[.raw 2 0x35f7f57 31 0x13b023c39193805360a320f2f192e0a2b012a08190218021302120811551b]⟩,⟨2,0x28037000a9f31c4b6908e2,0x210110001110,[.raw 2 0x3dd7f57 10 0x13b020136012c012b06]⟩,⟨2,0xaa8a57b518a0baaabadea,0x1000100211100,[.raw 2 0x1fdfd5f 14 0x13202013b0139012b0223020b0a]⟩,⟨2,0x886e7b1646fa8b28bab9c,0x1010010201110,[.raw 2 0x1df7f57 10 0x13a0201040139020b04]⟩,⟨2,0x7df2b5a450f583462a468,0x1101001012011,[.raw 2 0x177ddf5 10 0x13502013b013a013906]⟩,⟨2,0x3466edcf4f5f2d49a5a2e,0x1001001110201,[.raw 2 0x1f7d5fd 18 0x13a01390138013701350133012c0e013b02]⟩,⟨2,0x1811b85241a083803a8bce,0x1001002111001,[.raw 2 0x1f7f57d 14 0x13a0139013506013b012c012b06]⟩,⟨2,0x3ddce34b5e7213095a85a,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0x145be1df6eaae7f124222,0x1101001010211,[.raw 2 0x177ddf5 18 0x138013701350133012c0a013b013a013906]⟩,⟨2,0x4885cbc8317f1ce1e934,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013b0139012e022308]⟩,⟨2,0x1f7659e6b6a14f2456a7da,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0xfa938567e03437fb3304a,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12309.length) := [(0xdfc12f66be9fea162de20,13,25),(0x31f420d877f7e2ffe9200c,14,52),(0x793a0ef1f684ff5478f3e2,14,53),(0xb0d1e25018fb1ce54d44c,14,58),(0x1566b16b7a673e53906080,15,52),(0x2cf01603c65d0d3308116,15,59),(0x42c4c518909c5ea60ddc4,16,44),(0x1f1f928dae7e3fcb46f38e,16,54),(0x1d3ce26543b6b52fd41428,17,53),(0xcccc0dbd1b31da7df2dda8,18,50),(0xb014a98cb3a3a2a999022,18,53),(0x3cea8bcfbf4ad52c2e0e26,19,44),(0x2e38667898f23969015004,19,54),(0xf2bf9f35a36922d4e5b6,21,59),(0x4a535b0f04cfcd4ebbddaa,22,52),(0x2899a3003ca75da1b0b434,22,56),(0x684aa12127b06a8a90c9b8,22,59),(0x2c7b5091dfa89bf123d1d4,23,54),(0x2139dfce977421657fb1a4,24,24),(0x108e0642c8cd65a7c6cf2c,24,25),(0x18c5bbd36b06c8851f13d2,24,58),(0x2a7bb19668ab014f7834c,25,25),(0x152fc7b91050ae12ec9dd0,25,26),(0x1e70cd0249c87ffc939df0,25,44),(0x88f8233314b4d4921c5e14,26,35),(0x1028ba709e1eda9361621c,26,54),(0x3ed02cee0a9b73d727833a,26,58),(0x332f04791aa26610134180,27,29),(0x6de51072d8819f406e192,29,42),(0x2a9467533392688e72822,30,44),(0x3492ba276a25a203cc0942,30,52),(0x8353af7241ea4425e9841c,31,35),(0x259b6687a31eab0ce2d89e,31,51),(0x5ad8b58228b6c4de4a3e16,31,52),(0x7ceb8270ab8a0f7b3c3ae0,32,59),(0x33868708ffdb514b09d456,33,54),(0x4eed4083e126d16ee08f6,33,59),(0x190995cbf75ea580ecaf6,35,38),(0x8a4d12d0c8b8b76a9f1f2,35,39),(0xafd1f49ae494aef1aecdc,35,40),(0x6fefbc9127d79b4a5f5f6,35,41),(0x121b05b1eaecdc812755e8,35,42),(0x57aac6681caf8a25bc608,38,52),(0x313ed92c38425202df8da,38,58),(0x3bfd2f5d6538ebbe631f6,38,59),(0x151f626d5b8ade3ee9e619,39,44),(0xea99de528893b92567f17,39,49),(0xbc518d54d1c973eaaa4d6,39,51),(0x2c01d825c6737732f8db0,39,52),(0x30e6d4c4c4de0f8a29775,39,54),(0x1576f91283b85bc8749e11,39,55),(0x5343596ed6513e9b5d082,39,57),(0x11dabd086d5ebadee3bc3,40,50),(0x5e1dd82291eea0755b320,40,51),(0xb5a4e55a9000ed469ce56,40,52),(0x79947cf52e828a40d836f,40,54),(0x8ab141df7ceb6376fa740,40,57),(0x627e9a9b5beab24479523,41,51),(0x1612374b0db9b1886a91cf,41,52),(0x1330cd6f82325b49bbb1ab,41,54),(0x34a2da8141c9ef9ab8c5a,41,57),(0xe9aea0ab28f955881df0d,41,59),(0x8fdf92ac7b80334cb4151,42,50),(0x1c85bcb88f1aa6ebdc0bf,42,52),(0x9e65016c112ef41528e35,42,56),(0x14941326cae0c5742bdabe,44,46),(0xa18a2bf2c9f34a1cd58d97,53,53),(0x360e5ff96364f52713c685,56,56),(0x6a978a9fd1258dd52a8b23,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12309

namespace W113Vega13.C00.N12312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,81877,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x24f1a,0x1001010121100,[.raw 2 0x1f7775f 12 0x13d01370133060133022404]⟩,⟨2,88127,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,58935,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133013206012d02]⟩,⟨2,0x1fe8b,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x27343,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013d0137013306]⟩,⟨2,85587,0x2010010000111,[.raw 2 0x3df7fd5 36 0x1380203db3c7d3902ac3501962e01962c1327062646200a1d4619461746120a1108e51b]⟩,⟨2,13903,0x101101210001,[.raw 2 0x375ddfd 12 0x13c0139012d06013a020104]⟩,⟨2,47491,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,70955,0x110110001112,[.raw 2 0x35d7f57 10 0x13c0130012d06013b02]⟩,⟨2,49683,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13b02013c0130012d06]⟩,⟨2,12496,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,48346,0x1010010001112,[.raw 2 0x1df7f57 17 0x13a0138013501300209013c0139012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12312.length) := [(1301,0,0),(2249,0,1),(5370,0,2),(2954,0,3),(3863,0,4),(1484,0,5),(2053,0,6),(2992,0,7),(4453,0,8),(599,0,9),(1505,0,10),(2915,0,11),(1467,0,12),(1180,1,1),(3333,1,2),(2419,1,3),(2876,1,4),(2972,1,5),(2788,1,6),(2747,1,7),(3657,1,8),(2618,1,9),(2566,1,10),(2622,1,11),(2192,1,12),(0x45646,1,35),(706,2,2),(1676,2,3),(571,2,4),(4163,2,5),(1303,2,6),(2928,2,7),(1666,2,8),(4677,2,9),(4575,2,10),(1341,2,11),(2949,2,12),(919,3,3),(2205,3,4),(3301,3,5),(3241,3,6),(2834,3,7),(2383,3,8),(3754,3,9),(3767,3,10),(1543,3,11),(3317,3,12),(0x4df4d,3,36),(1098,4,4),(2967,4,5),(3368,4,6),(2971,4,7),(1058,4,8),(3984,4,9),(4684,4,10),(1374,4,11),(3696,4,12),(1485,5,5),(2884,5,6),(2555,5,7),(3898,5,8),(2708,5,9),(324,5,10),(4632,5,11),(3151,5,12),(1977,6,6),(2619,6,7),(1885,6,8),(3132,6,9),(3614,6,10),(2900,6,11),(3252,6,12),(1242,7,7),(2708,7,8),(1799,7,9),(3581,7,10),(2557,7,11),(2489,7,12),(1384,7,53),(788,8,8),(4691,8,9),(3025,8,10),(2741,8,11),(3896,8,12),(409,9,9),(974,9,10),(5104,9,11),(1990,9,12),(419,10,10),(3344,10,11),(3428,10,12),(1009,11,11),(3182,11,12),(0x10f409,11,52),(494,12,12),(49590,16,35),(92015,16,58),(0x25f08,19,58),(3321,23,39),(2813,24,39),(9208,25,39),(0x695f0,25,51),(0x38204,25,54),(34145,25,55),(80585,25,57),(0x236ab,25,59),(5577,27,58),(0x30584,29,58),(0x53d03,30,35),(55293,30,50),(0x21074,30,60),(49455,31,58),(0x910b3,31,60),(0x36ece,31,61),(95062,34,44),(0xf6293,34,53),(0x871dc,34,58),(0x6ebdd,34,59),(0x3e957,35,36),(0x178b82,35,43),(0x23444,35,46),(0x77a9c,35,48),(0x1e6003,35,60),(0x4cb4f,36,50),(0x18df63,36,51),(0x1631c4,36,52),(0x25629,36,61),(53225,39,44),(570,39,50),(38788,39,52),(5586,39,53),(40803,39,55),(56690,39,56),(2531,39,57),(1146,39,59),(19851,39,61),(9100,40,60),(10175,42,58),(33999,43,53),(0x1e7c2,44,48),(0x4d630,44,58),(0xa0847,44,60),(0x2c527,44,61),(0x1beada,45,52),(0x3054d,45,60),(0xce7ba,45,61),(0x1257db,46,52),(0xfe858,46,60),(50763,48,53),(0x106d86,48,58),(0x1d48d,49,58),(0x1f665,52,53),(0x5ba6b,52,56),(0x9ba21,52,61),(0x2c7fe,54,58),(0x138a28,54,61),(0x244349,55,61),(0x23641,56,58),(0x1b4ed,58,60),(0x169706,59,61),(0x140dd1,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(252,![36,6,-37,-30,-40,28,-11,-4,-24,40,32,-30,20]),(750,![14,-9,-18,40,5,9,-2,-6,-6,3,5,9,-7]),(1492,![2,-12,-9,-15,-3,1,4,28,2,40,-5,-30,-7]),(649,![17,23,-13,22,-4,-17,1,15,-40,18,-15,15,37]),(406,![1,3,-35,20,6,15,7,-4,-15,8,40,5,-24]),(27946,![1,-4,-1,-1,-1,-1,3,4,-1,4,-3,-3,2]),(45,![27,3,36,-28,-34,16,-40,-4,26,7,-28,-4,-1]),(222,![29,-3,17,-2,12,-40,-14,18,-12,-31,16,-32,-5])]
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
theorem conclusion : AffineWireTree.Solves t12312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12312

namespace W113Vega13.C00.N12314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x109ae7836a6a36bf3773e92,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1cf78c3403c9687891fd9c6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xdcf457d977da8e2d2e678,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x107e37d3c9b2cffd3dcd85e,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013d020704]⟩,⟨2,0x2aa2a2879e835582f08d85e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013c012d012b06]⟩,⟨2,0x2d7bc7e9e56460bbd78d472,0x2010010000111,[.raw 2 0x3df7fd5 28 0x13802233e0f3c0f390f35192e192c01280227041d12120e11018717]⟩,⟨2,0xa5a0557704016937d9fa66,0x1010010000112,[.raw 2 0x1df7fd7 12 0x13802023c01390134012d08]⟩,⟨2,0x9998824f5c498baa5a22ac,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xc42c0ca913fb05088498ec,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x138e6861f786a7a5aa8f5ae,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x7a0c84a6e1ac5f45a333be,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x16520dda2b5bcb97464748,0x1101000211001,[.raw 2 0x177fd7d 16 0x13602013e013d013a0130022c012b0c]⟩,⟨2,0xc12bdeba10b599b6f0ef80,0x2010010001111,[.raw 2 0x3df7f55 17 0x13a0138013501300209013c012c012b06]⟩,⟨2,0x28695b508dfefec33d20c36,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0xf52d77d4cebabd71b1495c,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0xb5d481396700abb7a41a34,0x110110001112,[.raw 2 0x35d7f57 10 0x13c0130012d06013b02]⟩,⟨2,0x356e80584c808c2810cc538,0x1001010210011,[.raw 2 0x1f77df5 22 0x13e013c01390138012d0a013d013c013a0134012c0a]⟩,⟨2,0x24bd48634612cc674ca2ca,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x32117f837e95b6cfedd8b0,0x110110201110,[.raw 2 0x35d7f57 18 0x13e013d013c013a0130012d012c0e013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12314.length) := [(0xcf9698340d4f0b343dd526,9,39),(0x2bdd6d7f26ac7af9b7a885a,13,52),(0x2f45f7a2805ac6ff6ab0246,15,48),(0x16f115acce84289b5471388,15,50),(0x12f45404f99e6fa8fb61af6,16,48),(0x7bce5bf822ac64ea6ca491a,16,54),(0x1d6a494de8c90ad20f299b6,17,58),(0x3cfa35c97c15ea960bc978a,18,44),(0x2cc696cb03ab1d0b15aa14,18,54),(0x87f2a968bf6f19c5002730e,18,62),(0x44fe43da9da6c582bca1ae,19,56),(0x5e70703ceacd2edadd88eda,20,62),(0x332db5e3b394c5bc5be1e5e,21,56),(0x76e984ad1ee9fca762dac22,22,56),(0x42e6e12a2280c17dd5a450,22,62),(0x205057e61a4e934f3f39484,23,44),(0x39a82e0b35fda2b7187ace0,23,54),(0xb1de2ba3206fd4e32db48,24,35),(0x4147c2366e5f89a217ec2,24,39),(0x5c394027b5a565afff60ce4,24,50),(0x1878e28fb632a81c5207898,24,52),(0x59c5afac82039a5bf31f83e,24,57),(0x547bee9c147d5825fcc9c5e,24,61),(0xad0a65b092af4a37779f4,25,25),(0x5b1d70f5f1fe9ff0008a5b0,25,54),(0x537b0fee90e18f65d05bb94,25,56),(0x12be46236e67bae532ea1e,25,57),(0x26deb21be64c15be02b41be,25,59),(0x593d5829ff7e2cb04c8a858,26,62),(0x6cba9d69b8fb03d2c0cd388,27,61),(0x106e60cf8e1de39bdde260,29,29),(0x7099f2f0c45eb2712e71a1c,29,34),(0x2a0fb2d58fac5a9ab7633b2,29,48),(0x578e1bcb304ae58933f0886,29,57),(0x24c6e9f471dd06a17a1d340,29,62),(0x5031c77381e16625edceba,30,56),(0x23580d0508960ab4ccdc50c,31,50),(0x3acb58b38678eb34e381b4,31,56),(0x591f54747aeb5382e2cdfea,32,60),(0x14f3350d41ba108ea4a7ce0,33,36),(0xd334aaf20c4b3428884d26,33,56),(0x3222449e5e50181fdb58856,33,58),(0xf642c5eaea05e5900fc26,33,60),(0x1b9a3c5c10fde294ede0d0,35,40),(0x153fd10c1a45ea8c0bbf43c,38,58),(0xc1c339b298c9a9e9d55cc6,38,61),(0x16956fa0f6c028d90fa1aaa,39,44),(0x42ffe7e29f6606157c6b57,39,49),(0x143c919a08984886ac67e5b,39,52),(0x1c82736b05092d8b7f50c7,39,54),(0xbc4ae69e682d24af389e5f,39,55),(0x8192a5827bdcc1c0e97a6c,39,56),(0x2186d07416a36ef8d503f2,39,58),(0x78b284a53f400995d2d492,39,62),(0x4637145fe226c5cb53c199,40,48),(0xe63cf9145242e5e2d9ee24,40,52),(0xc2bb9f99a5b66ec31df129,40,54),(0x3f67f8d220b16d02371525,40,57),(0x9bba3173c992e2ac7f92bc,40,62),(0x90d15491ddc8b68d063f7c,41,52),(0x6b41cb3c72222cf2c12949,41,57),(0x1038c5f0fcd89c1b7e3112,41,62),(0x8acae1f54dc30429bdda02,42,62),(0x9ac617a85d4628504abb742,44,46),(0xf740620ee575ef3fc0a818,44,50),(0x9c5b0bedec59f3c106a453b,44,55),(0x3548c2ebe6d04ed02073f55,45,61),(0x32fa5da94238f8d74a1517f,46,54),(0x53e28b296bce5213e59c5d9,48,48),(0x5bb9296e1e0276a720ef08c,49,55),(0x4909c067f05a3c88732075d,51,61),(0x98a9ea0188183b2c999bcab,53,53),(0xea3f4d0e17925199e47f68,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12314

namespace W113Vega13.C00.N12316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xba87e71,0x1001010111200,[.raw 2 0x1f7757f 10 0x13f02013d0132012d06]⟩,⟨2,0xa769b65,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2c59763,0x1001010121100,[.raw 2 0x1f7775f 8 0x13f020133022404]⟩,⟨2,0xad94f92,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013f02]⟩,⟨2,0x374c456,0x1020110101100,[.raw 2 0x1fd775f 21 0x193e4b3a323232300229012802270a187d11013302]⟩,⟨2,0x13b1290,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xe41cd4,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0132012d06013f02]⟩,⟨2,0x6f0bb24,0x110110001112,[.raw 2 0x35d7f57 10 0x13c0130012d06013b02]⟩,⟨2,0x4fe78b3,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x344b37a,0x2010010000111,[.raw 2 0x3df7fd5 36 0x1380203db3c7d3902ac3501962e01962c0628132746200a1d461946170a12461108e51b]⟩,⟨2,0x314ee2a,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13b02013c0130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12316.length) := [(0xa503a,0,0),(0x14a271,0,1),(0x14a03a,0,2),(0x14a0ce,0,3),(0x149fde,0,4),(0x14a188,0,5),(0x14a227,0,6),(0x14a102,0,7),(0x14a14a,0,8),(0x14a17c,0,9),(0x14a416,0,10),(0x14a442,0,11),(0x14a30d,0,12),(0xa512f,1,1),(0x14a02d,1,2),(0x14a423,1,3),(0x14a231,1,4),(0x14a087,1,5),(0x14a1a8,1,6),(0x14a0ff,1,7),(0x14a05d,1,8),(0x14a113,1,9),(0x14a3b9,1,10),(0x14a301,1,11),(0x14a200,1,12),(0x24d1ccb,1,39),(0x9c5e544,1,44),(0x802f7593,1,52),(0xa61f260,1,53),(0x1467b616,1,54),(0x33cb49d0,1,62),(0xa5321,2,2),(0x149cc2,2,3),(0x14a13a,2,4),(0x14a69f,2,5),(0x14a007,2,6),(0x14a0ec,2,7),(0x14a6bf,2,8),(0x149ffc,2,9),(0x149e92,2,10),(0x149f66,2,11),(0x149d65,2,12),(0x3d7da138,2,58),(0xa5158,3,3),(0x149eee,3,4),(0x149f51,3,5),(0x14a215,3,6),(0x14a04a,3,7),(0x149f15,3,8),(0x14a212,3,9),(0x14a8c6,3,10),(0x14a748,3,11),(0x14a4cf,3,12),(0x15629752,3,30),(0x56275550,3,44),(0xd7925424,3,45),(0x36433748,3,46),(0xa4f9d,4,4),(0x14a27d,4,5),(0x14a1cb,4,6),(0x14a122,4,7),(0x14a251,4,8),(0x14a1d6,4,9),(0x14a344,4,10),(0x14a3be,4,11),(0x14a281,4,12),(0xa526f,5,5),(0x14a0aa,5,6),(0x14a02e,5,7),(0x14a541,5,8),(0x149e69,5,9),(0x149e2f,5,10),(0x14a030,5,11),(0x149e4e,5,12),(0xa50ac,6,6),(0x14a3ef,6,7),(0x14a080,6,8),(0x14a509,6,9),(0x14a1b7,6,10),(0x149fe1,6,11),(0x14a2bc,6,12),(0xa52df,7,7),(0x14a002,7,8),(0x14a66c,7,9),(0x149ec4,7,10),(0x149f54,7,11),(0x14a55d,7,12),(0x5d683722,7,35),(0x1bff644,7,39),(0x4eabec89,7,52),(0x13b4650,7,53),(0x3a892495,7,61),(0xa52c0,8,8),(0x149e8f,8,9),(0x149e0b,8,10),(0x14a024,8,11),(0x149df2,8,12),(0xa5371,9,9),(0x149e82,9,10),(0x149f7e,9,11),(0x14a6bf,9,12),(0xa5358,10,10),(0x14a5fa,10,11),(0x14a2bb,10,12),(0xa517b,11,11),(0x149fdf,11,12),(0x68024f4d,11,52),(0xa524d,12,12),(0x17e42031,13,35),(0x48986d3,13,60),(0x58736fb,16,58),(0x45c2b,17,35),(0x2a71a66,20,35),(0x461ec09,21,58),(0x1cd2e99a,23,58),(0xb10c4c,23,60),(0x1d41654,24,35),(0x206a5a90,24,60),(0x2f90eb79,25,35),(0x2790d618,25,51),(0x6f56495,25,53),(0x4233ff9,25,54),(0xbe0e188,25,60),(0x1c2f4f17,26,58),(0x763e534,26,60),(0x10b0b930,28,60),(0x9c9db26,30,50),(0x3944f70,30,58),(0x151349b6,30,60),(0x1d2f7878,30,61),(0x22fd5744,31,58),(0x1351aa6a,32,60),(0x17a0423,34,39),(0x5d47f532,34,53),(0x5c37929,34,58),(0xecf247,35,41),(0x1c83829c,35,43),(0x7be1aa3,35,48),(0x1518dd86,35,56),(0x3cd7488,35,63),(0x24d971,36,39),(0x7a8a3558,36,51),(0x164c37e7,36,53),(0x16ab7633,36,61),(0x3a2d5d,38,60),(0x2a5d0ec,39,44),(0x5769f9,39,51),(0x30ab53b,39,56),(0x13ebd462,44,50),(0x3f3dd77d,44,58),(0x86c5781,44,61),(0x1f02b607,45,50),(0x311ef985,45,61),(0x299cf631,46,52),(0x14b6d5d,46,54),(0x15eea7e6,46,61),(0x157d6df1,49,58),(0x1a55e95b,50,58),(0xe5800fc,51,61),(0x31b5d94e,53,60),(0xaa044cf,58,58),(0x2f1ec366,60,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x295d6d4,![1,2,1,1,0,0,-1,-4,0,-4,1,2,1]),(0x79372,![5,0,-16,-7,-2,-1,-17,23,-1,40,4,-26,-3]),(0x73469,![24,-2,1,40,28,-14,-4,0,-11,-7,-8,-17,-9]),(0xb72c8,![1,10,-4,2,-3,-28,3,-1,-17,7,0,8,40]),(0xc26cb,![10,6,35,9,-5,-4,-9,-30,-4,-37,-11,40,1]),(0x5e5af60,![0,0,2,1,1,0,1,2,0,0,-4,-1,0]),(0x250dbc,![0,4,-19,-8,-8,0,-15,-17,-1,0,40,12,-3]),(0xfe9d3,![9,11,-4,28,5,-4,-7,-34,-5,-40,32,33,-11]),(0xa7df0,![9,10,-40,30,1,-35,9,18,-35,31,23,4,33])]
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
theorem conclusion : AffineWireTree.Solves t12316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12316

namespace W113Vega13.C00.N12317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x22d57ec33d6d5135460e536,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013c012d012b06]⟩,⟨2,0x1165c5a1d8bd3d2b444d00,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x160df9c6b5a879977a40e2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xd50b03d31ffaf02045de8,0x1001010111102,[.raw 2 0x1f7755f 37 0x3a93e01af3b01af3a02de3601af3401af3302de2d1128032603b81a02de180adf17013f02]⟩,⟨2,0x74a8ca608f11a78e34909e,0x121001010011,[.raw 2 0x377ddf5 25 0x13302193f4b3a32323230012a01290128012701260a187d15]⟩,⟨2,0x65041bf584cbe94e85c854,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0xa3e69563e89d4e55c52f3a,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x13ef3eb7a35385c3f3a740e,0x120101000011,[.raw 2 0x37ddff5 17 0x13f021e3a053301260a1d0a1a02181e0d]⟩,⟨2,0x46bb98a22fb4e4249900b4,0x110101000012,[.raw 2 0x35ddff7 37 0x13f0203a93e01af3b01af3a02de3601af3401af3302de2d1128032603b81a02de180adf17]⟩,⟨2,0x11d0e86060230b0d73797d6,0x110201000011,[.raw 2 0x35fdff5 22 0x13f02012a01290128012701261421141a461801af11]⟩,⟨2,0x8a3e445f172a73529eb88,0x110201010011,[.raw 2 0x35fddf5 8 0x13f020404013702]⟩,⟨2,0x141e8b14af8b5bf6ae7336c,0x1001010110102,[.raw 2 0x1f775df 29 0x53a0a390a380a36053305310a2d052c0818020d1415013f013c013406]⟩,⟨2,0x553e77005204b1aeef19bc,0x2111011000011,[.raw 2 0x3575ff5 10 0x13c012d012b06013202]⟩,⟨2,0xa30cf1e0bb415ccdb33d88,0x1020110101100,[.raw 2 0x1fd775f 25 0x193f4b3a32323230012a01290128012701260a187d15013302]⟩,⟨2,0x868925ced3ddcf351378b4,0x1101000111002,[.raw 2 0x177f57f 33 0x1360201963f193964387d344b304b2c012a01270326141d0a1b1e19321801e11b]⟩,⟨2,0x4791b1bc51563ff831d23e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x9a6966e48b43952de365c6,0x2010010000111,[.raw 2 0x3df7fd5 36 0x1380203db3c7d3902ac3501962e01962c0628132746200a1d461946170a12461108e51b]⟩,⟨2,0x3f5edf7e5a49a4b8cc1a44,0x10111000112,[.raw 2 0x3dd5fd7 33 0x1963f193964387d344b304b2c012a01270326141d0a1b1e19321801e11b013602]⟩,⟨2,0x22baaa7c28b58e0b83d986,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013c02]⟩,⟨2,0x378015981fe38a44bc7ce4,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13b02013c0130012d06]⟩,⟨2,0x40208bb359ed0b8a496a34,0x110110001112,[.raw 2 0x35d7f57 10 0x13c0130012d06013b02]⟩,⟨2,0xc8c7715d0b95b1a265fbe,0x2101001011011,[.raw 2 0x377dd75 25 0x13502283f2d3a19380531142c0f250a22081d021914183215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12317.length) := [(0x16e50faf40dcd168f1d72e,1,39),(0x2ad90c30da090d0b66b00c,1,40),(0x9b501fe5e412bcd1280d36,3,40),(0x751a20b395fb9a36335c64,13,51),(0x2f94b62c129e74d1f42a750,13,52),(0xb27fd04c53755689e3f650,13,53),(0x315f6b3c62125bd33dbf888,13,54),(0x4ccc1135faacbd0d12c100,14,25),(0xa9a5bcb80c70c30154c378,14,35),(0x1e0542999935a8617ec94fe,14,45),(0x110faa051ab5293b1d54e4,14,52),(0x126a5212c5a8bdabd06ca78,15,58),(0x8283eece8cb89a806c2f5e,16,53),(0xa421325dcdd3403c9a9b1a,16,54),(0xbace8e13e9b70986accaa4,18,44),(0xf4fdb0289f3cbc6f06a8fa,22,45),(0x4c8f4fdf7d8fdcf0ee9f68,23,58),(0x1223db84ad12d5247a6d85c,24,24),(0x61f811fd4e127b35ce90fa,24,39),(0x152045d26e2a7378208512,24,40),(0x408d8165a85ff6cb8dfbdee,24,44),(0x4314c6b6ea9f6db96b9d69c,24,57),(0x9d8474099de825b20bf3bc,24,58),(0x22cb8b43b17a7a56889a00,25,25),(0x11f57cad8f5858d2291064,25,26),(0x15b1f1e5e5224d069e729c,25,38),(0x300d989e837d92a5eb20e,25,39),(0x3c78c029f6db0fb036ddcc2,25,51),(0x1f6c05b2ed58486a24f8754,25,54),(0xfba24ca7cbff148d5f6b3a,25,59),(0x44d97d4d877d9e439325cfc,26,35),(0x15024a8a04cbf2ab8ab2b94,26,54),(0x532a658af7ea5aacffb79ba,26,58),(0x59b8d1bc0b07c900b210c,28,30),(0x1b98fd1a40a07b13900181c,29,29),(0x4385a06699c973b8d2082,29,39),(0x154255e10ad2007bdfe274,30,31),(0xbce29ad50df81cc4eaaf78,30,32),(0x806e801c96890fe13852,30,38),(0x4f0afe3a8f333e08c6f6e,30,40),(0x296f9e15499874979815b30,30,53),(0x8d8ad483b5ae548d98c25c,31,32),(0x877a973ee7cc669be0d3bc,31,45),(0x138ea33819f10c9cd7c5590,31,58),(0x1b6eaee0587637b254a598,32,46),(0x6f4d8215ea29f161ed461a,32,53),(0x3037fc728526a0b1c4d1c2e,32,60),(0x425ff30ea3e508bdd484630,33,35),(0x4580738728ccbd92200caa,33,58),(0x12f4e5dcdf23540df3289ca,33,63),(0xde4af1bbdac51a33e82dd4,35,41),(0x662193eeb8c88ca1a4c31a,35,42),(0x9847c246de0006a7840fd3,38,58),(0x42cf9ae53d83e1b8d76444,38,60),(0x81fed37059303b36301523,38,63),(0x19b0d7fe6119325a0785e,39,39),(0x3469398ec1e9bb60d2613a,39,44),(0x6ca714e1fc637ebffd7697,39,49),(0x8af923a2610976d0d7ac8e,39,51),(0x56f3d1686e1b6920a4af96,39,52),(0x2a225ec14405306ccfd7d8,39,53),(0x44bbb9dfd8b94fcabb2c9a,39,56),(0x6a42d4b93b40dcc38dd289,40,51),(0x1305ad4555b37885ccbade,40,52),(0x2873d9ba20aab1ebf9d15f,41,58),(0x5819749d6035846b889376,42,44),(0x207c62a3e29a937d4416e2,42,52),(0x6cebbb17984b45e8ffbd41,42,58),(0x22a82574159ac7b7857e68a,53,53),(0x4297a9c465be3a83b7243ce,53,54)]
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
theorem conclusion : AffineWireTree.Solves t12317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12317

namespace W113Vega13.C00.N12321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x413d0ce8ff38d826337fac0,0x1001010120001,[.raw 2 0x1f777fd 16 0x13e02013f01330130012e012c02030c]⟩,⟨2,0x6e71801c2ef7a6f75cebbc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13f027d367d340429012802ac24322332200a1d321c029313]⟩,⟨2,0x2b98474a852fd58e06bb03e,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x14041c9ab3183488cf4eb84,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13202013d0133012d06]⟩,⟨2,0x3415d047c7424586b1feec8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x160822a6fc65986a3e38326,0x1001010121001,[.raw 2 0x1f7777d 21 0x13e013d013601340209013f01330130012e012c0a]⟩,⟨2,0x2a5b027eaf1f6675fba510c,0x1000110121100,[.raw 2 0x1fd775f 10 0x13d0132012d06013302]⟩,⟨2,0x6abb11a343c9d59c5c2edf4,0x2001010100110,[.raw 2 0x3f777d7 21 0x13f0205391e380536232e01280a21021f0a123c11]⟩,⟨2,0x39c6207290317d25c5c9c0e,0x1101000111002,[.raw 2 0x177f57f 30 0x1360203c23c64324b30062a0129032701fa24281f5a1d3c181e17048d17]⟩,⟨2,0x1ca1f03724e07b583b8eb58,0x1101000121001,[.raw 2 0x177f77d 18 0x13602013f013d013c01330130012e012c0e]⟩,⟨2,0x26d319b4b5466e570102c1c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330224020306013f02]⟩,⟨2,0x1ad7d877b18691d21aee752,0x110101011201,[.raw 2 0x35ddd7d 23 0xa3c0a360532052e0220021f021d021b02180a13013f02]⟩,⟨2,0x3d1e56b8bd8b369064eb3c8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3ff7251afa71cccd7875d0,0x2001010101110,[.raw 2 0x3f77757 14 0x13f02030401390138012e020b08]⟩,⟨2,0x1d5683453692eedf719ea80,0x2010010000111,[.raw 2 0x3df7fd5 29 0x138020f3d05390a360a350a2e0a2c01270220021d0219041202112d19]⟩,⟨2,0x20bde114fc8ef526535b5b2,0x2010010001111,[.raw 2 0x3df7f55 19 0x13a0138013501300209013f0139012e020b08]⟩,⟨2,0xed2962ed6f79d9afd1f022,0x2110010000111,[.raw 2 0x35f7fd5 14 0x138020b04013f0139012e020308]⟩,⟨2,0x140010c94e4876e6ac1a340,0x1110010000112,[.raw 2 0x15f7fd7 10 0x138020b040139020304]⟩,⟨2,0x159dd0e5dc1fe88da8e9df2,0x1001010101201,[.raw 2 0x1f7777d 18 0x13c0137013606013f01330130012e012c0a]⟩,⟨2,0x40fbec06714e0a609d6486,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13f0139012e06012d020304]⟩,⟨2,0x5890191a6743ce2df5bec2c,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0x4b99b6bc8333bf1971dce2,0x1010010001211,[.raw 2 0x1df7f75 17 0x13a013801350130020901370133012c06]⟩,⟨2,0x3f86990b8d09d78a294ba,0x110101010021,[.raw 2 0x35dddfd 10 0x133022404013f020304]⟩,⟨2,0x81b7cf183bc43cf6dcf880,0x110101021110,[.raw 2 0x35ddf57 16 0x13f01330130012e012c02030c013e02]⟩,⟨2,0x1c1447b12efd9041e7f81ec,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13b020130020b04]⟩,⟨2,0x11068fd107f258e375b9cc,0x1101210001,[.raw 2 0x3f5ddfd 10 0x13902013a020b020106]⟩,⟨2,0x9f9a721309cf0f75267fb0,0x1110210001110,[.raw 2 0x15f7f57 12 0x13f0130012e020b08013902]⟩,⟨2,0xe673f656ca92fc3a9af81c,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013f0139012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12321.length) := [(0x1c164c7cff1d2377c1e654,3,39),(0x614ea456e6acd7db34ecbd2,13,52),(0xde72af25ce2986c18e89cca,13,53),(0x2d76a57a3bd66282eb0cafc,13,54),(0x80444f5ed136af0ef2810c6,14,52),(0x82729d975601d3646280964,15,31),(0x2e45eb12c6905a49f47a006,15,54),(0x712a23904baf19a2f54cbc,16,31),(0x6b6a99de2e03cd17805eed6,16,50),(0x3348c1c6d10ccfa6d85d8f0,17,30),(0x4093229f3b8e4f6ebeabfa,17,46),(0x5e55fb0f8a3d92d6a111968,17,50),(0xb7c358183d8d4d0969a5d0e,18,44),(0xe2a8a686dba559f586f342,19,53),(0xcb0ea17f2e047a7baccf88,21,46),(0x4ec6f1ae75b66953640c0e6,22,58),(0x9cf62546dd05f953397b634,24,25),(0x1417fe225f6a593faef7a64,24,47),(0x30ab75ae39a9e603a50bb40,24,57),(0x27ca3d0115d3ebeef0daa,25,38),(0x2e45eb12c6905a49f47a006,25,53),(0x212910c8bec1758411eb1a0,25,59),(0xba115db0a2e62c1e99aa536,26,46),(0x4711212f0baeb368e483172,28,46),(0x9fd369ab23c539e8a505de6,28,61),(0x73284d2625d78dcd8125e84,29,29),(0x386eccbec6dd60a9620fbe8,29,31),(0xb91f9e3017e0f9378330a6,29,39),(0x15b880223b8a461bb52cd7e0,29,57),(0x9666c4f37f02c9bc5f31c0,30,54),(0x1dbf164f48d7e4d2f42ecfc,31,31),(0x180b5febf88ae686872daf0,31,33),(0x11bd5bbc89483637fbdc7a,32,39),(0x87326be4ae1586a4c0bfcac,32,46),(0x93ff87386e1fe0550eb866c,33,46),(0x48a5ce568fa342c51134b2a,33,50),(0x307cf1f2c79373a14307162,35,38),(0x51dfdf42c8b6ddf75c621ba,36,38),(0x8253203ade6cec848c95b4,38,54),(0x63b106f74e1273b4fb3d30,38,57),(0x5db9816bde4f9c2516b27a,38,61),(0xe4fa2ddfba247204d4c78,38,63),(0x86419bb9a200c47a6f62c,39,39),(0xa7a82ce0f53979853087c1,39,51),(0x33deb636a83631941fa367,39,54),(0x739072d65c16f1d4cefed8,39,57),(0x1824aafd40c7037bb54b1ec,39,58),(0xfbb639c9d472c6f67a1d99,39,61),(0x6336b5bcf68128809aa051,39,63),(0x7ad047f459e4db3db8a617,40,51),(0x17d34f92f7fed22e623f535,40,52),(0x404d90d0f214dd1922f843,40,61),(0x22916f57be14362fbcde75f,40,62),(0x53884b200ed90dc4ce32df,40,63),(0x1f92afe685a5221ffd4df46,41,54),(0x1b2c2305ca0dbd0a21da0c2,41,60),(0x106b29e7ccc334e9b10802e,42,46),(0x41c084b5032163c48baf69,42,58),(0x2b27dbd6a51219bb3843c46,42,60),(0x7027abbcd552c445a4a74a,42,61),(0x20f5f5b0cdba8ecf2b39cdc,42,63),(0x3c4948892bb0653693675ae,50,50),(0x2f4a53abfd00919434181b6,53,53),(0x24f08045afabf2bd8aca5b4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12321

namespace W113Vega13.C00.N12323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x31e4add512772768b2cd4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x61bfafa8dd0c9d74853d4,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0x1349c58d6274073d6cf61f8,0x2010010000111,[.raw 2 0x3df7fd5 30 0x138023240193d193919361935322e322c012804270a1d1e12141101e119]⟩,⟨2,0x16ff910993e00272c6b396,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩,⟨2,0x770cf8ba3072e0ccc48c82,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x10a83672205b43a33ee34f6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2c18cefb1c49d2748cf3f0,0x1001010120110,[.raw 2 0x1f777d7 12 0x1400138012c020908013f02]⟩,⟨2,0x40ae59f067a397c5138412,0x1010010001112,[.raw 2 0x1df7f57 15 0x13a01380135013002090139020b04]⟩,⟨2,0x660d8648b20f98e4617fe,0x1101000211001,[.raw 2 0x177fd7d 41 0x1360202ac40323d07843c02ac3a02933904a62c08291127058a24019622501e018c1d01b41408cc1b]⟩,⟨2,0xeae6acaedbe5cfad6dbbce,0x1101000111002,[.raw 2 0x177f57f 30 0x1360203c23c64324b30062a0129032701fa24281f5a1d3c181e17048d17]⟩,⟨2,0x410a46a275c47b5ef9972c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x855feb1165d7b3fed0df02,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x30a03d190ad4f14860370a,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x2270b099eb2c9ad5abaeb6,0x110101021001,[.raw 2 0x35ddf7d 12 0x13f0201400138012c020908]⟩,⟨2,0x2554fa029a63af7920a2da,0x1001010121010,[.raw 2 0x1f77777 25 0x140020a3f053c053a0a3805360a2c041d021b021802110f15]⟩,⟨2,0x1654aeee3f22403af870e8,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013f02]⟩,⟨2,0x2bb517bec5b13e6aae1136,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013b02]⟩,⟨2,0x753605a72c567ab3808eea,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0x70857fe00b92ce27455712,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13b020130020b04]⟩,⟨2,0x3248838bd5532b826a9a40,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12323.length) := [(0x53126a3619693bb3b8f048,9,39),(0x2a8eb2c75ee322ec5175c6c,14,60),(0xdafc47609fe5664bc47136,15,48),(0x51e130912452e65ca0e318,16,48),(0x22bf5c56b2a9b3a9bdf3834,16,54),(0x120971c83f43f96452ebcd4,17,64),(0x18706665b38418cea3011fa,18,44),(0x147bdb9ebc8ceec12824136,18,54),(0xebd9e145f77e2c846c5714,20,34),(0xbc41d8ca848305a19133b8,20,60),(0x876487513d01fff1fb6aea,22,56),(0x16647735081bbe0913f077e,22,58),(0x15629188aea205b2bbc926a,23,64),(0x917e0dd6e7a1741c586660,24,36),(0x73d8feb4ac61bd9c0edd88,24,44),(0xf9fdf2191e48a7e427fa0,24,48),(0x12670a1d2fe8759c3603ee8,24,50),(0xd883817d8c31b419d9d1d6,24,57),(0x75c6aca8561767c94687a2,24,60),(0x24d627b9f48ac09d69a3d5e,25,54),(0xe67878caa57fcac1730a4c,26,56),(0x225b13542ee6cd7d4cc9cb6,26,64),(0xcfa61eefe7d71160b7d478,27,29),(0x630ea0542b766f4c755922,28,58),(0xaadb99c2c0edd989245d0,29,29),(0xee0c16e9f0a826200934ec,29,34),(0x131926685ebab6770e2b6a,29,39),(0x141d32075eff104d966b398,29,48),(0x2985f5077e37c6ea1be1d6,29,55),(0x29d3b0ab1f3f0b45c7c236a,29,57),(0x9198820b8016236fdc862,29,62),(0xa710a03d2cf724dec423ba,30,46),(0x74fa72518cf61fd464d34,30,48),(0xd89abc0d4aec1fa11a6b36,30,54),(0x61bc8d58ea3a2c6257b3c0,31,31),(0xbbd991c7a2c83ab9eb18f8,31,46),(0x3edb56916ac43e7015da26,31,64),(0x227fa5cdcba42f855d2d93c,32,36),(0x208bfae30186c5f2bcf91a,32,58),(0x1285c52a302e9f475608e3a,33,64),(0xf54a7a6f8f7443aa7c52a,34,40),(0x59bdf37d9e8dae4c7c412,34,41),(0x23136cf2c12ae1207e7dbc,36,38),(0x32de66bd74e01993850e1,38,60),(0x2681e0216674aa3c6d20de,38,64),(0x5803eb8ab258b2010cbf49,39,44),(0x36d583b2a420941360b25c,39,49),(0x16b8563ca80941e0ae58d7,39,50),(0x185c9507a595a150ebb875,39,54),(0x5a19d988858866d4538067,39,55),(0x5aa51785a584cde8e1073a,39,60),(0x1fab73bf1fd8275775d9df,39,64),(0x7fc688b615a1216fa003a,40,48),(0x3750d4b307f6252b14c038,40,54),(0xdbbfd5c445405fbbee58a,40,58),(0x3294229c3017cb7e6c3c99,40,60),(0x416e9f8a9c2fdba4c7e48,41,48),(0x3f7cfa381c1c8343ca46a7,41,60),(0x3016a199c08805411b1795,41,64),(0x54757e32edfd758ab2abe,42,50),(0x2ea68e8bb6dc2086444513,42,60),(0x1f210cc6b12e6aedb199c9,42,64),(0x35c925f80b181c5e39195de,44,50),(0x5aa066f7d869617a13725d,44,53),(0x90579aae0aa3a07eb0dcdd,45,50),(0xee552501ab79aa3b30ea06,46,52),(0x271d0895a61ab702335004d,46,54),(0x17d551e24ccef78e75d722f,50,62),(0x158ff9f25b28d0821be12de,53,53),(0xa34a586b164635853fb8d0,57,57),(0x524b6c6e49ca3c87fffe2f4,57,62),(0x1372ecd0c54049072447b9,63,63)]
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
theorem conclusion : AffineWireTree.Solves t12323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12323

namespace W113Vega13.C00.N12324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4d0c5ef01d71b12faf8ae,0x110101001112,[.raw 2 0x35ddf57 10 0x1400203020106013e02]⟩,⟨2,0x1b8877bb9e11825283ec4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x922c6416aa32d75fef8b8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2c45130fb20eb70d75676,0x110101000112,[.raw 2 0x35ddfd7 15 0x140020104013e013d013601340209]⟩,⟨2,0x1a1b9bf6ae6cfd9bc90a92,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e0201400203020106]⟩,⟨2,0x46d9fb3e2960185330d36,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xc845f255dc3394d8e103c,0x1020110101100,[.raw 2 0x1fd775f 21 0x19404b3a323232300229012802270a187d11013302]⟩,⟨2,0x7cef06fc1eacea1d5094,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x46342b9aadd67a63148aa,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,0x148aae69235062c0960c0,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x14b5f12efc60661b51358,0x1101000111002,[.raw 2 0x177f57f 30 0x1360203c23c64324b30062a0129032701fa24281f5a1d3c181e17048d17]⟩,⟨2,0x8b504a4fae96a2279f1e,0x121001010011,[.raw 2 0x377ddf5 21 0x1330219404b3a323232300229012802270a187d11]⟩,⟨2,0x518cdc8c3f799e5879692,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x65bb6349b178e4bd77154,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x89e04756a546091862c0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x43c413788b0f14ead3522,0x1101001011012,[.raw 2 0x177dd77 12 0x135020140013d013c022208]⟩,⟨2,0x2cbce5a6aeb16de9bc2bc,0x1101000211001,[.raw 2 0x177fd7d 33 0x13602463d01c83c3c3a0f3928325a2c05275a246e22181e341d1819141401dc1b]⟩,⟨2,0x8e3401b44d7455bdcf9a8,0x2010010000111,[.raw 2 0x3df7fd5 30 0x13802373d0f3b14362335142e232c03270820081d021910120211018719]⟩,⟨2,0x40731b869201e3ad29daa,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1c72fc85ee6235235cf56,0x1001010101102,[.raw 2 0x1f7775f 12 0x13c01370136060133022404]⟩,⟨2,0x37ee1f93b510ca6134440,0x101101210001,[.raw 2 0x375ddfd 10 0x139020b04013a020104]⟩,⟨2,0x2c5b744ff8e92db530466,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12324.length) := [(0xa004372813148466a0cba,1,39),(0xaf1813aab99a1ac03e76,1,42),(0x7883515f0d22bdaaddc4,7,39),(0x17abc77a8ff3e03550dda,13,39),(0x426be17e0e49b53b3fbe42,13,54),(0x50f844cd5d75ad65cd4c4,13,57),(0x252852189ae7cb57c2daa0,13,60),(0x1375598111d5fa72a8320e,14,60),(0x164a01b861ceaa151699a,15,50),(0x2cc2399d7d2c49b7e016c,15,54),(0x297d8246714dd1388b134,16,31),(0x8a7e52588be34b70806ae,16,54),(0xf72321a6218af6e6167b2,16,58),(0x3cdfe8935282e34b0b5ee,16,64),(0x17e4a27477dc115c4093ac,17,50),(0x1181e1b4efabb3f10e2ad0,17,53),(0xbaa466106958dd9ad9886,19,44),(0x15c1a50aee98905d3a2928,22,56),(0x38e0283368f0439c6be42,23,58),(0x2428f53fc19e22764955b4,24,34),(0x4cc13d5371999be324e04,24,35),(0xeea7efd1a4991fff1aa58,24,36),(0x4e40bee565a4d12803030,24,39),(0x660250c9cd3041dad3080,24,48),(0x29399454d91caef38a591a,24,50),(0x34f9878d3762391a4dac08,24,54),(0x21cf687c96e88dfaa7d59a,24,57),(0x262b6d7c8baa4f0c268ea6,24,60),(0x13aee835637a3da43bfdfe,24,64),(0x15f53bc1bd9be8a280f30,25,25),(0xd0b808f66749d626ac810,25,34),(0xa868732f332a89d8d882e,25,58),(0x59e6df623a06b5e5603a2,25,59),(0x14984523ce5b6bc938b2b4,25,62),(0xfc68ebb6f7fac9f3c4800,29,29),(0x7fa07ee80f5471979aad0,29,44),(0x315778718efea7e55f794e,29,60),(0x1bbf20b447c41c0d8f6652,30,54),(0x208b18fd7baf16dcc8d72,30,56),(0x62666cccd64a0f3eb9a58,30,64),(0x2cbbf400f8ff04780d754,31,31),(0xacb37a7c30a71574c04dc,31,46),(0x1232f4e2827043804ca860,31,53),(0x303750387d450d305cf72,31,58),(0x1c3a423a6c5f5aaa09134,32,36),(0x5e151f643df8ae430ec80,35,39),(0x63b29882c2320e407850e,35,41),(0x2eb39cf0e63669bc540e9a,35,61),(0xe5289d534dba7dd9ca5536,35,62),(0x9a25fab6a0766ab94509,38,48),(0x1f9b4331a93e030d41420,38,60),(0x1c7a6a11f815ebaa8be8,39,39),(0x3aada79fc8b384f5643ef,39,44),(0x17558620a33a95d763098,39,51),(0x13b05dc89b97ec20cc4d9,39,58),(0x7882ceb88feca1be6e677,39,60),(0x553fda464efee069d4b46,39,61),(0x5ee8bbfdb6f0cbe52524,42,58),(0x3cd669be007cae6764433,44,47),(0x1d467534e5a6c35a294174,44,64),(0xf67d751fa1f0a37784e84,46,48),(0x4564cbb62d14ff76ac1eb,46,52),(0x2548c81e2b429c3148af78,46,54),(0x16920759baaaaf29e742a7,50,50),(0x17981f582d748ed52861f8,51,55),(0x1a4e9055b9f5f08183e274,52,56),(0x11bc86a7b1edbeaa677587,53,53),(0x1260a59ad26e626703e0cc,53,54),(0x68ad54be52769298d7556,54,61),(0x52740fc07bebbf3c491d54,57,61)]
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
theorem conclusion : AffineWireTree.Solves t12324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12324

namespace W113Vega13.C00.N12325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x4f2ae522c3ab67cc23864,0x1000110121100,[.raw 2 0x1fd775f 10 0x13d0132012d06013302]⟩,⟨2,0x45f2ea968adc230a5adae,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x76f4939eeff816b69b28c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x103fb4c3227a27976388a,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13d013c0136067d3e323c323b19384b2c0229032701c8220a1d019613]⟩,⟨2,0x4d8aab06360c7ff4e20dc,0x1001010111002,[.raw 2 0x1f7757f 16 0x13d013c013606013e01390138020b08]⟩,⟨2,0x11edea695eb97e3a9823c,0x1001010110201,[.raw 2 0x1f775fd 25 0x53a0a390a380a36053305310a2d052c0818020d1415013e02]⟩,⟨2,0x3f166d1d642543785559e,0x1001010112001,[.raw 2 0x1f775fd 10 0x13d013c013606013e02]⟩,⟨2,0x2db1cccfdc5cdaf2a3a20,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x444bb3c1362ea57dd066a,0x1001012110001,[.raw 2 0x1f775fd 10 0x13d013b012d06013e02]⟩,⟨2,0xb1388ffaec2e5ceb4aace,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x40ea5050ebf17e9f9caaa,0x110101002110,[.raw 2 0x35ddfd7 10 0x13e02013d013c013606]⟩,⟨2,0x1907d1c749981acee809c,0x110102001110,[.raw 2 0x35dff57 10 0x13e02013d013b012d06]⟩,⟨2,0xfb270c457e20750dc46e,0x110101000112,[.raw 2 0x35ddfd7 16 0x13e01390138020b08013d013c013606]⟩,⟨2,0xba5c157b1ff2ce4d25e6,0x110201001110,[.raw 2 0x35fdf57 12 0x13e02013d01390138020b08]⟩,⟨2,0x4a71937461804e619318e,0x110101001210,[.raw 2 0x35ddf77 25 0x13e02053a0a390a380a36053305310a2d052c0818020d1415]⟩,⟨2,0x64787405c2c5e4f1ff4c8,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13b02013e020704]⟩,⟨2,0x27f26bf8a8acb9d7addc6,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13b02013e013d012d022208]⟩,⟨2,0x1369c7b2190cb487d6f3a,0x1101000121001,[.raw 2 0x177f77d 16 0x13602013e023d013c01380133012c0c]⟩,⟨2,0x2fcb894f1e564a1159b48,0x1101000112001,[.raw 2 0x177f5fd 10 0x13602013e013d013c06]⟩,⟨2,0x4b496ccdbf583a2f45600,0x10110201110,[.raw 2 0x3dd7f57 14 0x13e013d013c022208013b020b04]⟩,⟨2,0x2df5bca43b09b2c3f0e08,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x10ee02af7a3afabd2ca10,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013e013d013b06]⟩,⟨2,0x52ac62781c16973c0cb86,0x2010010000111,[.raw 2 0x3df7fd5 29 0x138020f3d05390a360a350a2e0a2c01270220021d0219041202112d19]⟩,⟨2,0x22ff913ba1e0d6f9775be,0x2110010000111,[.raw 2 0x35f7fd5 12 0x138020b04013e013d013b06]⟩,⟨2,0x38b0064cb9dffdf97e8e8,0x1020010000111,[.raw 2 0x1ff7fd5 16 0x13802013e013d013a01390133020b0c]⟩,⟨2,0x4385090d392be8f4eff8,0x1001010101102,[.raw 2 0x1f7775f 12 0x13c01370136060133022404]⟩,⟨2,0xa79ca392e630978f6afbe,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0xcfda476ad84c9a9e3c2c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13b020130020b04]⟩,⟨2,0x2a1d2d443bedc1628d378,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x9e222c8b84a4928deb930,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12325.length) := [(0x2d45129235abd86ce7d0,7,40),(0x262331b48606791d891910,13,54),(0x1792f28f30e5d8f0513f9a,13,60),(0x112afa382b08e7de88a4ec,14,53),(0x9f4be9aaa671b096cf6a0,14,56),(0xe45161caa3e479ef6280,15,31),(0x18f236633c263d9d99ee4,16,16),(0xf34f387b946d2af0c0224,16,58),(0xe21d7e055310c0b141f6,17,53),(0xcf5fb3f76ac739ea247b2,17,54),(0x27d851a79b4b969d23dd4,18,46),(0x97ebf31db9858735fa7e,18,53),(0xeb62ccc10ccc1dd447aac,19,44),(0x8db13f64ec64544c0d780,20,35),(0x14369f492a0cd5adbba8cc,22,56),(0x8420377fc4cc217b6f228,23,54),(0x2101c0ce7f6d5e8bb828,24,30),(0x28cffeaab4e927ceb6d0e,24,39),(0x1bebac3df88c906d262e32,24,49),(0xe3c344ae8d2e1749ce48a,24,55),(0x3ae165882fa5d04d3efc0e,24,57),(0x1ac33c352677bd5fa8520,25,25),(0x718ff8612731182a671c4,25,29),(0x1081bc8837da775f2ee04,25,39),(0xa80fbc03ee7212820ac9a,25,43),(0xd184cf045492ef95f8d18,25,59),(0x25a2a34768a915673a5eee,26,54),(0x8d5ff77886a00ec5da626,26,58),(0x2225050d69c31832f72f8,27,29),(0x80a85a54ce0cff5bdec48,27,60),(0xbf85267080396d1e2f21c,28,29),(0xc00da81930f2d9a80d3ec,29,29),(0x1fbac12a06f2c131d21ac,29,30),(0xe7cfc03e42349d48800c,29,39),(0x82d8e48408890f2a8054,29,42),(0x532b45cc2506fa338c2be,29,60),(0xb28035267bc4258cb50c,30,39),(0x1179fb5222f02e7eadf50,30,61),(0x4affbdce780add9db37fc,31,31),(0xd4bdb9e13cf8cddd2d14,31,32),(0x38eed9398defebb8dcf8,31,40),(0x13b6e992b854097e9580,31,58),(0x4a77e0f3a674b556b5956,32,46),(0x64803b0ee3d78c98386b2,32,61),(0x8996fed066c58a67f531c,32,62),(0x5bbda653bf6cb640bab22,33,54),(0xd08eb918266dd93af702,34,39),(0x6a129cc98882239aef7f8,35,39),(0x52241e00dd2c38fce95ce,35,41),(0x729f60b61b2e008f7e2be,36,38),(0x30ec74621e37e3caee25d,38,54),(0x2455f9fea22a74b81235,39,39),(0xc59fe2c912983e118901,39,44),(0x388612a0da0945c7e4180,39,51),(0x62fbd77e6b1dd2de9c0f1,39,60),(0x4050678c27c840dbc8f79,40,54),(0x6efe0c85f66213b585c6b,40,60),(0x3cdd9f3c176d8bfd45b47,40,61),(0x55164914f878b48764363,41,54),(0x34328aace510564b35bb7,41,60),(0x1d07f22b23355b2308444,42,56),(0xbe30dfd125ecc836ec633,44,46)]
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
theorem conclusion : AffineWireTree.Solves t12325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12325

namespace W113Vega13.C00.N12327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x301cf,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,93843,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2fdf5,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,60303,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,1182,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,8829,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013e0133012b06]⟩,⟨2,70313,0x111011000211,[.raw 2 0x3575ff5 10 0x1370133012d06013202]⟩,⟨2,26289,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x2de33,0x1101000111002,[.raw 2 0x177f57f 30 0x1360203c23c64324b30062a0129032701fa24281f5a1d3c181e17048d17]⟩,⟨2,0x269b1,0x110110001112,[.raw 2 0x35d7f57 10 0x13e0133013006013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12327.length) := [(1317,0,0),(1890,0,1),(2410,0,2),(2302,0,3),(2666,0,4),(906,0,5),(1958,0,6),(2789,0,7),(2262,0,8),(2080,0,9),(2046,0,10),(2145,0,11),(2816,0,12),(1054,1,1),(2738,1,2),(2189,1,3),(2092,1,4),(1910,1,5),(2020,1,6),(2095,1,7),(2940,1,8),(2258,1,9),(2354,1,10),(2163,1,11),(2016,1,12),(0xcfd5e,1,54),(15520,1,61),(419,2,2),(2266,2,3),(1756,2,4),(3522,2,5),(2412,2,6),(2131,2,7),(2038,2,8),(1890,2,9),(2894,2,10),(2665,2,11),(2026,2,12),(1084,3,3),(2411,3,4),(1868,3,5),(2292,3,6),(0xf0475,3,7),(2052,3,8),(2234,3,9),(1972,3,10),(0x99fe95,3,11),(2562,3,12),(68861,3,15),(92781,3,16),(0xc1932,3,24),(0x317ca,3,30),(0x3c0a0e,3,34),(0x3dd5af,3,46),(0x129698,3,48),(0xae915,3,51),(1177,4,4),(1728,4,5),(1946,4,6),(2389,4,7),(2362,4,8),(1944,4,9),(2680,4,10),(2301,4,11),(2382,4,12),(882,5,5),(2362,5,6),(1601,5,7),(3822,5,8),(2950,5,9),(2542,5,10),(1487,5,11),(1584,5,12),(952,6,6),(1583,6,7),(3232,6,8),(2138,6,9),(3070,6,10),(2157,6,11),(1430,6,12),(1259,7,7),(2513,7,8),(1623,7,9),(2451,7,10),(2740,7,11),(2287,7,12),(0xa2cfc,7,52),(0x4c5fe,7,61),(11,8,8),(2768,8,9),(668,8,10),(2383,8,11),(2800,8,12),(1025,9,9),(3028,9,10),(2275,9,11),(1500,9,12),(0x894f0,9,60),(344,10,10),(1721,10,11),(2876,10,12),(1134,11,11),(2721,11,12),(0x11e347,11,52),(1006,12,12),(38662,12,58),(0x3b94f,14,60),(0xcc621,16,61),(16388,20,58),(69682,21,58),(95603,23,58),(23728,24,58),(7837,24,61),(0x78f03,25,58),(0x254b8,29,57),(0x3dd48,29,61),(6748,29,62),(0x20af8,30,48),(51292,30,54),(0x38204,30,55),(0x1cf17,30,57),(0x319cf,30,58),(64563,30,61),(21095,30,62),(0x29465,32,62),(0x2b7f2,34,46),(0x21aece,35,36),(0xa10f8,35,50),(0xe6e15,35,53),(0x66530,35,54),(0xb210d,36,58),(11622,39,48),(11230,39,50),(1403,39,58),(1928,39,60),(80395,43,60),(83629,44,48),(67455,44,54),(0x28ef5,44,55),(0x6b722,44,61),(39104,46,48),(57690,46,54),(24761,46,55),(0x105bc8,46,61),(6309,48,51),(0x10f7d9,48,61),(0x246ea,50,58),(0x21b132,50,62),(0xf2b5e,51,52),(67350,51,54),(0xfdd5d,51,57),(0xc3071,51,61),(0x1b347f,51,62),(10840,52,53),(0x28385,52,54),(0xbea6b,53,60),(0x58a04,54,60),(0x1c3813,55,58),(0x5c0cd,56,60),(0x591be,58,58),(0x52a97,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(142,![28,-3,-22,4,16,-6,-10,34,-14,-40,-15,36,16]),(19,![5,12,-40,0,-11,29,8,3,-6,-8,15,9,2]),(566,![40,-24,-20,11,40,-21,-11,3,-27,-24,8,-6,7]),(578,![7,16,7,4,-2,7,9,8,-40,19,-30,4,17]),(885,![24,1,-15,3,20,20,2,7,-40,-18,-16,14,4]),(373,![31,0,-11,23,-4,-9,-40,-12,17,-26,37,27,-22]),(32009,![4,4,-1,-4,1,-4,4,-1,1,1,-1,1,-4]),(2483,![8,10,-33,-9,-6,21,13,-2,-40,13,4,5,21]),(60,![40,8,1,20,9,-37,-32,20,-20,-15,-8,26,19])]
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
theorem conclusion : AffineWireTree.Solves t12327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12327

namespace W113Vega13.C00.N12328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1df0c,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,24502,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x20324,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,47337,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,35627,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,93655,0x1101000211001,[.raw 2 0x177fd7d 38 0x1360203f43e05d53c4b3a4b3902ac2c09291f2707e82405bc22781e1e1901aa180a1408811b]⟩,⟨2,0x21afe,0x1101000111002,[.raw 2 0x177f57f 30 0x1360203c23c64324b30062a0129032701fa24281f5a1d3c181e17048d17]⟩,⟨2,0x1ab0b,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,86889,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,5059,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x2ba36,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013b02]⟩,⟨2,26374,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02053e053d053705360a32021d0418021402111413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12328.length) := [(1498,0,0),(2583,0,1),(3485,0,2),(4766,0,3),(3361,0,4),(4167,0,5),(2844,0,6),(3523,0,7),(2252,0,8),(1890,0,9),(2905,0,10),(3626,0,11),(2950,0,12),(1521,1,1),(2876,1,2),(2764,1,3),(2572,1,4),(2800,1,5),(3883,1,6),(3488,1,7),(2065,1,8),(2879,1,9),(2642,1,10),(3055,1,11),(5371,1,12),(0x12dcc7,1,55),(0x7a77d,1,57),(0x1da81,1,58),(0xc439d,1,61),(1184,2,2),(1906,2,3),(3940,2,4),(1648,2,5),(3745,2,6),(2154,2,7),(3892,2,8),(4238,2,9),(2960,2,10),(3235,2,11),(2799,2,12),(1248,3,3),(5647,3,4),(2450,3,5),(4320,3,6),(2992,3,7),(2262,3,8),(3035,3,9),(1500,3,10),(0x8b93af,3,11),(2641,3,12),(0xc8a47,3,16),(0xbfb10,3,24),(0x12cbe4,3,29),(0x19e92a,3,46),(0xc4bb4,3,48),(0x205782,3,58),(1505,4,4),(3290,4,5),(2305,4,6),(3964,4,7),(2444,4,8),(1610,4,9),(3872,4,10),(3093,4,11),(2451,4,12),(1126,5,5),(2851,5,6),(3686,5,7),(3444,5,8),(2474,5,9),(3984,5,10),(2677,5,11),(3595,5,12),(1277,6,6),(3497,6,7),(3148,6,8),(3396,6,9),(3455,6,10),(2884,6,11),(2866,6,12),(1372,7,7),(2634,7,8),(3274,7,9),(2224,7,10),(4089,7,11),(3015,7,12),(0x25c91c,7,62),(1491,8,8),(2842,8,9),(3839,8,10),(2738,8,11),(3129,8,12),(1403,9,9),(3233,9,10),(2336,9,11),(5107,9,12),(1087,10,10),(3155,10,11),(2497,10,12),(1230,11,11),(3380,11,12),(0xf262c,11,36),(0xe3880,11,48),(0x1fc182,11,50),(0x1ef54b,11,52),(0x17eab6,11,61),(1312,12,12),(51298,13,60),(78690,16,61),(0x926ef,24,36),(0x4cc78,24,48),(25711,24,50),(83901,25,51),(0x3d412,25,54),(0x9d9b7,25,58),(0x498c9,25,62),(53340,29,61),(15263,30,61),(32685,31,48),(0x40bd6,34,46),(0xca501,34,55),(0x2cfaf1,34,61),(0xbe86a,35,46),(0x80939,35,53),(32557,35,54),(0x173f6b,36,58),(0x7fc29,36,61),(21842,39,48),(21877,39,50),(75388,39,60),(17803,39,62),(3589,40,62),(0x6bff3,44,48),(0x3fddf,44,54),(0x78863,44,55),(0x18cca,44,56),(0x528fc,44,61),(62505,46,54),(0x19e152,46,61),(70866,48,58),(0x14da78,48,61),(74343,50,54),(0x57e10,50,55),(0x21c68,50,58),(13269,52,56),(0x65004,53,54),(54776,53,58),(0xb971a,53,60),(28339,53,62),(0xa2e59,54,56),(96648,54,58),(0x1c2e96,55,58),(0x92f99,55,62),(0x151331,56,60),(0x5e894,57,62),(0x65753,58,58),(0xc019a,60,62),(91542,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(712,![39,-19,-33,35,38,8,-4,21,-24,-40,6,18,-14]),(41179,![0,3,-4,-2,-2,3,0,2,-4,1,1,1,3]),(463,![1,31,-40,-19,-23,27,0,24,-37,15,7,11,34]),(381,![3,16,20,23,12,-25,22,11,-23,7,-40,-2,22]),(733,![4,11,16,31,-30,-19,-26,40,2,-9,31,-34,3]),(1949,![40,20,-6,-34,5,-38,6,-2,-4,9,11,-8,-19]),(174,![17,-27,-29,-17,15,-22,20,15,-23,-22,4,-3,40]),(671,![12,-17,-19,34,0,-31,-21,-12,40,-21,40,10,-9]),(44432,![4,0,1,2,2,1,-4,0,-3,-1,-2,2,0]),(578,![20,18,-40,-25,16,-1,-1,-2,9,30,2,9,-20]),(52,![7,-6,21,-8,29,-32,14,-11,34,0,-40,-19,-5])]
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
theorem conclusion : AffineWireTree.Solves t12328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12328

namespace W113Vega13.C00.N12332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x44e60710eb2eb45fc4d2ba24,0x2001001010011,[.raw 2 0x3f7ddf5 12 0x13d020137012e012d022208]⟩,⟨2,0xf7d80515ecddcafe56994a0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1434b6be4cde8af61f6cf302,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x44c1df118d516a252678d80,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x82d3c1a6995f7ef98790594,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,0xc0d13ce1ff12cb0c83556f4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2bc9a8bc18f09084a1de35e,0x1110010001112,[.raw 2 0x15f7f57 10 0x138020b020306013902]⟩,⟨2,0x11fe89e7e8dd7191dd9cda0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x709d9d0e9c895550bbfc184,0x111011000211,[.raw 2 0x3575ff5 10 0x1370133012d06013202]⟩,⟨2,0x406938b8a0a942b5c1e968,0x111001020011,[.raw 2 0x357dff5 8 0x13302013b022404]⟩,⟨2,0x79604c93dcaf0cb3cf4c560,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x7ac55f95b2fd5714e21728,0x1010010001112,[.raw 2 0x1df7f57 10 0x1380203040139020b04]⟩,⟨2,0x6402df07bd4b2606c18734,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x124128d8b67598dc77d84b32,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0x162a20444955debe166409a0,0x2010010000111,[.raw 2 0x3df7fd5 30 0x138020a3c233a143937360a32372e0a2c04270a200e190e180a12018719]⟩,⟨2,0x7c96694814c560622a2bc9c,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13802053c053a0a3905370a360220021f021e021c02121915]⟩,⟨2,0x3e30d92e6c01bb16a07e080,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x6f0da12db722ac1ae12d05a,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12332.length) := [(0x189d6a7083426efa4ceab44,7,40),(0x132c2791449d5784cf8b4194,13,52),(0x1d5f7b0146fdb48a6e421694,13,56),(0x887004fb81b44bf3fcbdaa4,14,56),(0x5f32b210425341c1d206fd0,14,61),(0x8ea0d37271dfc484411ad35c,15,34),(0x1cc37737711efe527f3f21ba,15,55),(0x78289434b38734b4ceb97d3a,16,48),(0x858bd3cd7be953ab61b4c940,16,54),(0x85f120f3d8a2532e61e23d0,18,35),(0x5636a500a7446fc194d8624a,18,60),(0x4cd0c1e4164753585f317dca,18,61),(0x308508cfd370ee6a4c34ffe0,19,35),(0x26845fc73352ed518a5daf4,20,34),(0x400a72b36d268e1f79c55dc,20,35),(0x10b50e731d9923884d5d1e4c,20,45),(0x13a9118b7aea9de851df0106,21,52),(0x1e0b0c9abc0307c0a743df92,21,60),(0x1f32704fa222840416d1a618,22,52),(0x11f3f780506cc5fc60a6ebce,22,56),(0x88a6348a82c0c4da7c0d3c,23,32),(0x410c165d7e45eddfa34bdf2,23,52),(0x18dfdcacdd194319fda54d58,24,24),(0x321c3e2a7bce4015fae61bc,24,40),(0x152c21ae21fe7c18f94f8d72,24,50),(0x111791668a2404bedacef0b0,24,55),(0x48df495e82075fcb2e7d7140,25,52),(0x26544a6dcf092eb61f3dddf8,25,54),(0x3fe45c26ff2f9289c7ac3ff0,25,57),(0x1178b7c4de138f8c32dbdd96,25,61),(0x18937bd7219f00dcbb5ebb1a,27,48),(0x28c19c9391f03eb26ccf02a2,27,56),(0x2483b855d9da1f99d3a94bb4,28,48),(0x165fd44ea6c5d7f3850ff428,29,30),(0x104c1320bff03d93c8f0ec48,29,31),(0x4b875de5756dfafb6e14c0e,29,39),(0x3745b45da8ddb718bce98ee,29,40),(0x5124d547c90f486ff7ba1ce,29,45),(0x12ab3522608163990ab50dda,29,52),(0x5c50f8bd4ea5c37cc0f5cdc0,29,57),(0x1209842697ea16a54e5bb5a6,30,48),(0x2808a8e93226e00775b1c8b2,30,55),(0x156c753fa22a5dc88a3ce16,32,40),(0x44f1b3b88745f3bbea98d604,33,35),(0x96807f3cbde7b7f1282a496,33,52),(0x48268025e23b6e43f7f2f36,34,38),(0x108a7b5a93e8cd89bef13382,34,40),(0x19ae01496f32f1b54c9801b4,34,42),(0x5cfa838f019efb448521ba4,35,39),(0x65ba90a955830699dca678e,35,40),(0xd4efef6889fe873a877d7f,38,57),(0x69f2a9e278c6ed06ffdcf5,39,39),(0x954079a6587d694af3e4ee9,39,44),(0xbe1e00eb0202cffc6adbb6f,39,49),(0xdc7faefb13fd4bba62ff75,39,51),(0x49fba6ee0959bf74a649e13,39,52),(0x53e588187db16e281a0bd15,39,60),(0x58942c6badc4b271dccb5af,39,61),(0x1ecdabede5571ad380dc2b,40,40),(0x531409d7729afd5d378ed9,40,46),(0x18bd4f98fbe04e94dc36fd8,40,48),(0x79e0ba0f2c6d0546b28d2e1,40,51),(0x973b72c02007ab8be765021,40,56),(0x6ca5f0462cfa09adcf22811,40,60),(0x1169ded80297c0eff8f977f,41,52),(0x226fa7781ccf713522b5c46,41,55),(0x577331a06a53c1106c6c5a,42,48),(0x1b23b9759ac03df54057012,42,60),(0x6c04a4ecd97efaec0e34ff8,42,61),(0x2365190dc922e780316bbdca,43,60),(0x59f324eb94387656794099a1,44,46),(0xbbfb906537cf12b91db499,44,61),(0x2a1e847df7e3726b52acd5c7,45,61),(0x28eb43b4ed7a8152bf8408d9,46,60)]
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
theorem conclusion : AffineWireTree.Solves t12332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12332

namespace W113Vega13.C00.N12333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,12730,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x33d5d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,46156,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,32213,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x2051d,0x110110201100,[.raw 2 0x35d7f5f 12 0x13d02013a0132012b022308]⟩,⟨2,0x22d57,0x121001010011,[.raw 2 0x377ddf5 10 0x13302013d0132012b06]⟩,⟨2,43863,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x21ab4,0x2010010000111,[.raw 2 0x3df7fd5 30 0x138020a3c233a143937360a32372e0a2c04270a200e190e180a12018719]⟩,⟨2,0x18a1d,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13802053c053a0a3905370a360220021f021e021c02121915]⟩,⟨2,0x2090c,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13a0132012b022308013d02]⟩,⟨2,5472,0x1101001011012,[.raw 2 0x177dd77 10 0x13502013d0139013806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12333.length) := [(2205,0,0),(3618,0,1),(3893,0,2),(3934,0,3),(4543,0,4),(3790,0,5),(3918,0,6),(4011,0,7),(3800,0,8),(3919,0,9),(3969,0,10),(3777,0,11),(3667,0,12),(1211,1,1),(3311,1,2),(4384,1,3),(4481,1,4),(3431,1,5),(3384,1,6),(5473,1,7),(4109,1,8),(3811,1,9),(5087,1,10),(4799,1,11),(3395,1,12),(0xa016f,1,52),(0x251b17,1,54),(0xb9fa9,1,55),(0x1acbc7,1,57),(70229,1,58),(1698,2,2),(4363,2,3),(4034,2,4),(4204,2,5),(3475,2,6),(4858,2,7),(4018,2,8),(3390,2,9),(4666,2,10),(4448,2,11),(3848,2,12),(1866,3,3),(3805,3,4),(3982,3,5),(4244,3,6),(3587,3,7),(3918,3,8),(4379,3,9),(3667,3,10),(3739,3,11),(4205,3,12),(0x911f6,3,31),(0x3131f7,3,44),(0x4c1f9,3,45),(22966,3,55),(0x13fad2,3,56),(46002,3,61),(2099,4,4),(3956,4,5),(3961,4,6),(3516,4,7),(3956,4,8),(3880,4,9),(3562,4,10),(3724,4,11),(4064,4,12),(2212,5,5),(3974,5,6),(4328,5,7),(3495,5,8),(3768,5,9),(4216,5,10),(3615,5,11),(4014,5,12),(1680,6,6),(4883,6,7),(4035,6,8),(3562,6,9),(4679,6,10),(4565,6,11),(3965,6,12),(1257,7,7),(3908,7,8),(4606,7,9),(2762,7,10),(3186,7,11),(4664,7,12),(2139,8,8),(4511,8,9),(4006,8,10),(4319,8,11),(3932,8,12),(1920,9,9),(4498,9,10),(4642,9,11),(3786,9,12),(1639,10,10),(3546,10,11),(4324,10,12),(2046,11,11),(4084,11,12),(1922,12,12),(0x376dd,18,35),(38785,20,54),(0x3cdef,25,53),(76851,25,54),(16870,25,55),(64107,25,57),(0x2c2d0,29,36),(0x661a6,29,52),(42097,29,54),(0x2a914,29,58),(7294,29,60),(0x288ed,31,35),(84383,34,36),(0x7ba87,34,46),(0x282e33,34,52),(0x7afc6,34,54),(0xc83d3,35,36),(0x21ffec,35,43),(0xa55a7,35,44),(0x286e32,35,55),(0x14e044,35,56),(97340,35,57),(40311,36,48),(0x64b5d,36,50),(0xf03ac,36,51),(0x33fb2,36,56),(370,39,39),(27953,39,48),(1450,39,49),(39875,39,52),(3103,39,55),(19381,39,56),(19383,39,58),(37435,39,60),(48761,43,50),(0x193a26,43,52),(0x7e0b8,43,54),(0x35e2c,43,55),(0x1d22ad,43,58),(0x47e20,43,60),(0x81ffe,46,48),(0x2db2b,46,50),(0xba048,46,52),(0xb6841,46,54),(0x40950,46,55),(0x4c809,48,54),(0x9e520,50,55),(0x33469,50,56),(0x62526,50,57),(0x160c3a,50,60),(0x122b38,52,56),(0x140197,52,60),(5955,53,57),(0x3f092,53,60),(0x131baa,54,60),(0xb0c9c,55,56),(0x7fab7,56,56),(0xce14d,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1200,![8,40,2,-1,-15,10,7,-28,11,-2,-16,-1,11]),(741,![19,-2,-17,1,-13,15,-25,-18,16,-4,40,12,-27]),(0x1efef,![3,-1,-2,-2,3,1,2,-1,1,0,-2,-4,-2]),(216,![3,-30,-34,19,5,4,-30,40,9,-32,36,28,-14]),(636,![12,-2,-22,10,-20,10,-9,36,16,40,-12,-37,6]),(57451,![1,-2,0,2,4,0,0,0,-2,-3,-2,-4,3]),(47667,![1,-4,-1,3,0,-1,-3,3,1,2,3,0,-4]),(994,![10,6,-1,-1,0,-6,2,8,0,40,-22,-39,11]),(457,![14,11,0,-19,-23,0,-40,9,-11,5,12,12,27]),(261,![3,-29,11,-1,3,40,-3,15,-39,-28,5,-36,6]),(1313,![14,-24,-24,6,40,8,-19,-28,-6,7,-22,17,20])]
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
theorem conclusion : AffineWireTree.Solves t12333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12333

namespace W113Vega13.C00.N12336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x296e79386fd39ba547377e8,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e02013c013a012d040308]⟩,⟨2,0x4357954785a7de1e700d18,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x9593ed0f85639a76d529e,0x1000100110200,[.raw 2 0x1fdf5ff 16 0x13d013c013a0601370133012d020308]⟩,⟨2,0x1e4b5c557a03863095159c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x1ab2348ccd7b9eda77c8150,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1964abe9642e63951d2a60,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e3d193201290a240a1f0c183c0d013302]⟩,⟨2,0x131e600156948a3d0f7bbf2,0x1020110101100,[.raw 2 0x1fd775f 22 0x193d643c4b341930042801271e181e1001c811013302]⟩,⟨2,0x4824c35afa97260af030,0x1000110120100,[.raw 2 0x1fd77df 14 0x13d013c013a0207080133020304]⟩,⟨2,0x1434bc7e3ac9da10fa49f8,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0xc5bf84092a4d0ff3d00d9e,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0xa3f4a123313d644df6b0b2,0x2101001011011,[.raw 2 0x377dd75 8 0x13502013c020704]⟩,⟨2,0x2003949c2768764f48e2a8,0x110101000112,[.raw 2 0x35ddfd7 14 0x13c013a012d020308013e020304]⟩,⟨2,0x1c1312008417de45af587e,0x1110010000112,[.raw 2 0x15f7fd7 10 0x138020b040139020304]⟩,⟨2,0xe0a5d69cf89e8e8b163c8e,0x2010010000111,[.raw 2 0x3df7fd5 25 0x138020a3d193a0a391936192e022706200619061806124115]⟩,⟨2,0xa08d2b5e8f1c921b31c11a,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0xa8d54fff99ab06fa539f9e,0x110101000211,[.raw 2 0x35ddff5 12 0x13c013a012d020308013b02]⟩,⟨2,0xec03b82044acc73ca7f504,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0xa6a72de6b621d36a94197a,0x121001010011,[.raw 2 0x377ddf5 22 0x13302193d643c4b341930042801271e181e1001c811]⟩,⟨2,0x2f27925ba51992bfb62bc8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xee16149a10face68c9e14,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12336.length) := [(0x5136042b78a4ce8a317dd8,3,40),(0x40d9020a094f0308098603c,13,52),(0x249af39a6ba1cf7e3fadb32,13,54),(0x11006d5c08be0546330c380,14,52),(0xe6756dd778a72b33bc9fb0,14,53),(0xb29702b63adfcb387fece,14,58),(0xbf044ab388be7a39979c14,15,54),(0x3b5c312ee5a76294429afc,17,53),(0x3c67fecc2fe0a8666119722,17,58),(0x137b666ee65a8362d1544fa,18,46),(0x5d199da32111de32913f02,18,58),(0x527985c5fc48434b03b72f8,18,61),(0xc253e65bec997ee83b970,19,53),(0x44cc727ad90c8ad523044e,20,52),(0x1594db8f9304c730568c8fc,20,60),(0x3e012d3a66b7ea689a9b0c,21,43),(0x6693c6ab616e099e72d240,22,52),(0x1bea7443adc43c9ce145926,22,61),(0x24722ace0c19ff7e1d00b68,24,34),(0x40f7ede251b618a51e48cb4,24,35),(0x195a211586695b6532e128,24,39),(0x48e36fefc0706f4759681c4,24,57),(0x338795b3d202f0a40f52c1a,24,60),(0x493c17923de40ba5cc3f9c,25,25),(0x2524981c9985ce1aec3a32,25,39),(0x24a5ace9a9ed9552c37c15c,25,54),(0x963f1bbf14a8d36b86eb36,25,57),(0x63f3f04c0e3071add518a2,25,60),(0x18e95a01e1f9754729aa838,25,62),(0x33970f9fb4e51e2d5219a8,26,39),(0x1cd602fe048451b8536f70a,26,54),(0xd0de82a6a5bed9a869e96,27,39),(0x26158142edef6f84022501c,29,29),(0x512e5d13145b1960da7bf8,29,31),(0x1ff25b4b8e0b56eea2b588,29,43),(0x234451b5b7cc5622ffed952,29,52),(0x2a324c461565d2a285e3ae4,29,57),(0xf4f3f943ac31b2cbc7d76,30,39),(0x614c04b2a8d9c42d098214,30,46),(0x1ed731ffaaf3603229b062c,30,54),(0x177d7544dc4575bed100ac,30,55),(0x440908b1face961c59e588,31,31),(0xd987d8b461d0670a2a714,31,39),(0x1680a7414fa9b0b485d3406,31,46),(0x829dcac6d28cf688627fce,32,46),(0x2151f3c15c1d2384fb916,32,48),(0xa8594da6afbd3e1238a9c4,32,50),(0x84f6ce664e8ca70ad4336,32,55),(0x82d61a253f0be8436bc010,33,46),(0xf8e5d9f5dfea59e8bdfa5e,33,56),(0x322206eaf860f60eed0eb0,33,60),(0x580c9d4b6d4a454c3b358a,34,40),(0xe46e597f640d53600fad6,35,40),(0x143ca3bc3ab51073b6a1632,35,41),(0x31f07f943224f53f722fa,38,39),(0x1548be2a84af15c67033fb,38,55),(0x3935acf2696ab989f3cd7d,38,58),(0xb4c1e6c939ac26c5f3437,38,60),(0x715e1f3c5c52497d218f,39,39),(0x3e7ff89738d9ee7ebb6318,39,44),(0x1326ae014e39a3731db145,39,58),(0x20a8c15dcd99bcf5960517,39,61),(0x1044970325e64791e8016f,41,54),(0x1e1db476daebbd6b1eca11,41,57),(0xd30a6844845f159d3c089,41,60),(0x3eca82e14e2ce8f0c41fe1,42,43),(0x282095d0d554d54b9f1858,42,52),(0x39016cf824be57595b6084,42,56),(0x4cc02aa68caec83cc3145,42,58),(0x186225779af9d5b944d41,42,61),(0x19aa255b73f42597291e3dd,50,50),(0x24711998e969e91209b98c1,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12336

namespace W113Vega13.C00.N12337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9130fd1250f598e6d4b5628,0x1020110101100,[.raw 2 0x1fd775f 22 0x193d643c4b341930042801271e181e1001c811013302]⟩,⟨2,0x8367a56ca9199b0e16c5df8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x61372614140becc66d7cea8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x12e750537bf6fc288db8c00,0x1001100111200,[.raw 2 0x1f5f57f 21 0xa3e0a3c0539053605350533021a08181411012d02]⟩,⟨2,0x33e6cf84618bf2f2a963408,0x1000010121100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9a00eaee9e273185566c3a8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x50abd4780fe2b6976b09a98,0x110101001120,[.raw 2 0x35ddf5f 12 0x13e02013d013a012b022208]⟩,⟨2,0x172d592f4c09d1122376f38,0x110102001110,[.raw 2 0x35dff57 19 0x13e02033d013a02390136012d022b0125030f]⟩,⟨2,0x6184beb132a394ff13af090,0x110101001210,[.raw 2 0x35ddf77 29 0x13e02053c193b1e391e3819360531192d0a2c0a22021b0c18060d3719]⟩,⟨2,0x629d53cc447c5891e25c140,0x1001010110021,[.raw 2 0x1f775fd 12 0x13d013a012b022208013e02]⟩,⟨2,0x77d97a0379c453e8d0c02f0,0x1001012110001,[.raw 2 0x1f775fd 19 0x33d013a02390136012d022b0125030f013e02]⟩,⟨2,0x4ab66aaf1f396b156b58bd8,0x1001010110201,[.raw 2 0x1f775fd 29 0x53c193b1e391e3819360531192d0a2c0a22021b0c18060d3719013e02]⟩,⟨2,0x5c7b8fbfb191eeae8264048,0x2010010000111,[.raw 2 0x3df7fd5 25 0x138020a3d193a0a391936192e022706200619061806124115]⟩,⟨2,0x1af409036350d931b7d9828,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0x6254abe3dc28a30451d0068,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0xb9227a93bbf797c041b7e8,0x2101000111001,[.raw 2 0x377f57d 16 0x13602013e013d013c013a012b02070c]⟩,⟨2,0x26f62465a024c446f527a08,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13d013a012b06013e022204]⟩,⟨2,0x54dcfe18ff030bcc55199b0,0x1110010000112,[.raw 2 0x15f7fd7 10 0x138020b040139020304]⟩,⟨2,0x11c3bf8f4aa6a4615beeba8,0x1110010201110,[.raw 2 0x15f7f57 14 0x13e013d012b0222020b0a013902]⟩,⟨2,0x7b351c5e59e07a2007b3630,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x8d378e12a39290a000f0df8,0x121001010011,[.raw 2 0x377ddf5 22 0x13302193d643c4b341930042801271e181e1001c811]⟩,⟨2,0x6de0a59682b28591d827d8,0x101101210001,[.raw 2 0x375ddfd 14 0x139020b04013e013d012b022208]⟩,⟨2,0x16e86dcae855b35434bb1c8,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12337.length) := [(0x2bd6b7c659b2395d63d1fe8,7,40),(0x13b7ab137031aa3b0ba86288,13,43),(0xda495264a439c213603e28,13,54),(0x5bbc655898bcc9f6a90f920,14,56),(0xf46a3f577221a6900be4ce8,16,61),(0x3a0b379a2a2b5aa5b201b98,18,46),(0xfd029bde44e02f48311de00,18,61),(0x6571d6c4bddf5bffb7af6e0,20,35),(0x4bf35b59ab60d0244975d8,20,61),(0xb2b30172e51bdea1fa3b00,21,43),(0x1321d1a959ae61b13eecf848,21,56),(0x3f521f8615c1a032899d750,22,48),(0xae005e98cc7559619bf9590,22,56),(0x2edcd8cda73ec3ce0db3b00,23,54),(0xb363d08045aca889aeadad0,24,25),(0x10608da16032bf66dbf18e0,24,34),(0xe39060ef8fca7e12da4eae0,24,35),(0x9c5f2024d7071b6a9a86f58,24,49),(0x2771802f872cbbd367e62d30,24,57),(0x241e1e66ea0532bb74a1f2e8,24,60),(0xe8fc2ec7eef506e70c85d58,24,61),(0x978354cdda2569d2d63a700,25,25),(0x18e458235c9ae9c4a78bea0,25,38),(0x660b3536a513b422e5d48a8,25,43),(0x12a745c682d85a17b2f23858,25,54),(0x1e8811d78da1d91651feb78,25,60),(0x39bec4ea4ab9cba2dcc61b90,26,54),(0x12a3def935f942ca5cb3156,27,39),(0xfb3d208bdc0b2536848a000,27,48),(0x3955e7f0a78f104bfef62e0,28,48),(0xe1ccd7f16b7491241ab5630,29,29),(0x25b24a6b116c384dced705a0,29,57),(0x4975b94134478f7c6688c,30,39),(0x29b1b37a5e7c88b79e7928,30,40),(0x4a33fbe546b718ab1674018,30,48),(0xadc6d6904f80001bd7b8f58,30,55),(0x11fa9f57a13a8e12c32ea318,30,60),(0x73ce1465ea64f0b60a3a338,31,54),(0x19737168f9bd76da76395ba8,32,46),(0xfa7180b08f8bc4f016c1668,33,54),(0x96abc20839121a1934b4b8,33,60),(0x177193d06d1340340b739a0,34,38),(0xf2aa23b43d440955d5bd58,34,40),(0x7a9d3bc7c8667dd220d9f7a,35,39),(0xe23e668b4173ae1a0b451a0,35,41),(0x4d0ee797e02341bfd9870,36,38),(0x1b62b8015cddcc326719e24,38,48),(0x52413e169bc1acc6c0ea640,38,54),(0x3b20c8ed0b6ea6201b879c0,38,55),(0x20003dd2b87636757c0df34,38,58),(0x74263a66bd1e5a087087b,39,39),(0xac878963e3d21f33d712af,39,44),(0xb27f202a395862ff290471,39,45),(0x8c7f85d2a38ad4b1698d1d,39,49),(0x1654fae058c95ddb3dc057e,39,52),(0xd7b546280ea0fa0ab9b89c,39,55),(0x24b5d743f664c1a8fb723a6,39,57),(0x174f5be4829d2060967b713,39,58),(0x3977796acd2880165ed6289,39,62),(0xbf53a2c52f4784c7ba6ac,40,40),(0x1833bcf27fc16792156638c,40,48),(0x117f367842256579e7b2080,41,52),(0x1883980b71fa69d45b3ce5c,41,54),(0x19dd392c2a4150953adff9c,41,57),(0x529603c016fb49cd6f68c,42,48),(0x16a31baa2b768e4a964b240,42,56),(0x105c1b4db561571889550c0,42,58),(0x2f15181057cea73405977c0,42,61),(0x31f54693bad08f63585ba90,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12337

namespace W113Vega13.C00.N12339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x401d6701e5a746b4c43bc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x76b5c2048cbea966fe2f6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x6229208661dc79e81ab8a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x6756cb9d938d377da5c9c,0x1000110121100,[.raw 2 0x1fd775f 8 0x13b022404013302]⟩,⟨2,0x1fc1aac1178e45ec0e22a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xd4d6574717c0a0021ce8e,0x110101001210,[.raw 2 0x35ddf77 29 0x13e02053c193b1e391e3819360531192d0a2c0a22021b0c18060d3719]⟩,⟨2,0x533e3fdbb91023396c46c,0x1001010110201,[.raw 2 0x1f775fd 29 0x53c193b1e391e3819360531192d0a2c0a22021b0c18060d3719013e02]⟩,⟨2,0x5dce74c9729db734d4ec,0x110101000211,[.raw 2 0x35ddff5 27 0xa3e053d1e3c143a0539053605350531192d0421061f3217013b02]⟩,⟨2,0x2fb41fa182c861ad76436,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x49a9d52da467398a66b82,0x1020110101100,[.raw 2 0x1fd775f 17 0x13c01370134012e02220207020d013302]⟩,⟨2,0x1cc8c4a7b74fac290b634,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020a3e0a3c0539053605350533021a08181411]⟩,⟨2,0x2e9daacb61ca076bd3d3e,0x1110010000112,[.raw 2 0x15f7fd7 10 0x138020b040139020304]⟩,⟨2,0x96f0027a7e4bc4818f71e,0x121001010011,[.raw 2 0x377ddf5 17 0x13302013c01370134012e02220207020d]⟩,⟨2,0x258fc3b7b68a0d66d44ec,0x2010010000111,[.raw 2 0x3df7fd5 29 0x138020f3a143923360a35232e0a2c02270220041e06190a1802124b19]⟩,⟨2,0x270f14fffac19bcce0a6e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x626733e23aea2f6ae5fda,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12339.length) := [(0x47b0ad58b941790b30cc8,3,40),(0x33f05fa685443c73b3b5c,13,35),(0x389f4c8494809c4f0e462,13,54),(0x198a77da358bd948eaaa5a,15,54),(0xd3de854845a81215f8ae4,16,35),(0x1af39d4139b1ddf26f97a,16,45),(0x1928d1b0371cf0ba870f38,16,52),(0x958e67e624bd5c14886b6,16,60),(0x3ac8e1f5b419248ead2f68,19,35),(0x12b84dd85e3ce02941ee08,20,35),(0x4cfd3a0567f7c60438320,24,24),(0x39a6b0031b5e6f9a80f374,24,34),(0x53734dc13c46ce6c7c16c,24,48),(0x541f89d01d481c14ddc1c,24,55),(0x1a3f05db2d22668f2a36c,24,56),(0x157a058a5133c1c6e62a04,24,57),(0xba1f325d42998a8913cbe,24,60),(0x52c3e75d6bd30083686,25,38),(0x34860db967d541192256,25,40),(0x6b8858f6838736a5163e4,25,43),(0x54c562762fbf6e5aca7ce,25,46),(0x7248e5ea336325705aa84,25,51),(0x70a34b8256893a5ce34c4,25,54),(0x1194c69072fc7085fbd5da,25,59),(0x1ce4209a86ccc506b578e2,26,54),(0x5a13c16fd5f3e4f7a466,26,60),(0x377954ecd39c6b0411c0c,28,34),(0x60c02c5f587892cc2c894,29,29),(0xb312428d902ed61af7554,29,34),(0x803b27a835f8d17bf6160,29,35),(0x24b1058758860dc909a20a,29,57),(0x7d4b61ef1dc42b5548ae,29,61),(0x1a80e6c8b7aff5d21459e,30,60),(0x1cdf1541a5a21f8bc1bb74,32,36),(0x10c9161895e8fd76028212,32,54),(0x2f5f09ce0324ce66942b0,33,54),(0x248f6417107f07f933512,34,40),(0x22ec088c377e4a5f78386a,34,48),(0x39d1f94a4c49913f9e8c6,35,39),(0x2fe756bc5bc4df666adb6,35,41),(0x5b8bf2e8d1029b21fdae,35,42),(0x23115dfde0f527e7845786,35,46),(0x2cc1bcc1d580fe9d5a596,36,38),(0x145300b9ec331048fc32,36,40),(0x47bf57f40a3ee9be323432,36,44),(0x110582c29648d76dc7241c,37,52),(0x1164d5e46c4c03e81a1,39,39),(0x1eb234d122bfdf0b802a7,39,43),(0x3c162527647fb63e69623,39,44),(0x25a94f31186025debabf,39,45),(0xbf3b4abb0a70edf6d12d,39,52),(0x6cf4d66c44e6787bccb5,39,60),(0x1c5e107ace850f2589aca,39,62),(0x6ef1c93c34a2a4ca554,40,40),(0x1c4c9f651a19e2e5306d3,40,48),(0x114aa30024201c504952a,40,52),(0xb899e8de4bb3fdbf97f,40,54),(0x24690b926e74de905131,42,52),(0x3892b74733bed09ab50e1,43,43),(0x2cf53dc0fd5e80f8dfca5a,43,51),(0x7a24441f495d694a4cd9a,44,46),(0x1a7a09b738088c9e758c74,44,48),(0x1447c71506b1f6509cfac7,45,48),(0xfd067a6c0f0f9600a36ca,45,56),(0xb484b9ad80b7a541f4e24,46,46),(0x4eb4d14917d8bfc84fb82,48,60),(0x16c1d55201c1c41b9ebdf6,49,55),(0x283621a9f269ced69dd5fc,49,56),(0x3b114f79658e1d8ec4a86,52,54),(0x88be4543d054dcbea7ad1,52,55),(0x162ca170da662bfbba91c9,52,56),(0x12cf8c945a33846677d4d8,52,60),(0x12d69d07d4213ce38f130f,55,55),(0x4bfd20b78e68dfcb845ad,55,56),(0xa12c9081baa1f8755017c,56,56),(0x1354e49459b97e21e801f,56,59)]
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
theorem conclusion : AffineWireTree.Solves t12339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12339

namespace W113Vega13.C00.N12340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3cd33964dbe625ce6113040,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xb12fa0890161d2de7c73dfc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x633c6ea765bf9459894c1754,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e02013d0132012d020308]⟩,⟨2,0x22abe5c3798901c75846fa0,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013d020704]⟩,⟨2,0x3df4385e6353483ddbdbe918,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x8881062b21a07377c47829c,0x1000110121100,[.raw 2 0x1fd775f 8 0x13b022404013302]⟩,⟨2,0x1a111fd12b68415b8dec7b36,0x110101000211,[.raw 2 0x35ddff5 10 0x13d0132012d06013b02]⟩,⟨2,0x5db14e76ad740ed6d03ff88,0x110101000112,[.raw 2 0x35ddfd7 12 0x13d0132012d06013e020304]⟩,⟨2,0x355f1de153d9b7e4df9eb8c,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x121ab61206ec896f4b1047c2,0x2101001011011,[.raw 2 0x377dd75 8 0x13502013c020704]⟩,⟨2,0x1b3b8c6e6d486059e667cddc,0x1020110101100,[.raw 2 0x1fd775f 17 0x13c01370134012e02220207020d013302]⟩,⟨2,0xd35a133da7ed64b519d326,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2e52b8a247f5a49d8f434b4,0x1110010000112,[.raw 2 0x15f7fd7 10 0x138020b040139020304]⟩,⟨2,0x160520d3b1d397e1239b5ede,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x16ae417001b497b4adf540c6,0x121001010011,[.raw 2 0x377ddf5 17 0x13302013c01370134012e02220207020d]⟩,⟨2,0x2bc2e6879fda0801315a300,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x1d6929f5d6ec57cebf158002,0x2010010000111,[.raw 2 0x3df7fd5 29 0x138020f3a143923360a35232e0a2c02270220041e06190a1802124b19]⟩,⟨2,0x618c7414235e3e694114e70,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1380201370133012c020308]⟩,⟨2,0xf4eb6fec72138440dc3b9c,0x1010010000112,[.raw 2 0x1df7fd7 17 0x13802013d01390136012c02070403020d]⟩,⟨2,0x76ef79ce601ec878b5e30de,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x6f92e388705e0915025412,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12340.length) := [(0x2aeffc2d001bd2f884e4c140,13,35),(0x861f16fea3899f2114e4be,13,39),(0x455843bd069e1a0d0b7a7a04,13,52),(0x8fd8a88bed253cb4ad5336fa,13,54),(0x62fe9dde0719f700e1a38a4,13,60),(0x6b920bcea680c6e3734826a6,13,61),(0x50a65889b679bf9dbb455da4,14,52),(0x2b8765bccdc4baa2d12d2e5e,14,53),(0x44d53fc3c7f524c9e2bbc8ac,15,54),(0x1fe534db14b97db358937882,15,60),(0xae7b0596acc5c9ad6c0ff0,16,39),(0x2113fdfd6764324c7c7fa674,16,52),(0x4e972316e5ed68c58ab53fa,16,54),(0x38db2a2a5f95f3861dfa0bf0,17,53),(0x1ccc3f806508160e8d5ae98a,17,58),(0x2cd7358094acfd21c88f93e0,19,44),(0x1038f3ab5c1134465e8c668e,19,46),(0xa2e3e86a1df1c0fa6c8726a,20,60),(0x2df818a7a7de6d341f5f7e40,21,56),(0xed649567fe144e8dc88f064,22,52),(0x33aa4e8ea145f0f528e9e2a,22,56),(0x76be87a0bac3eb596874fb2,24,39),(0x664c43e870416c2f878bcfdc,24,54),(0xccec0b053db24f5e6df9a2b6,24,57),(0x68272ad3a29e9da4e39132f6,24,60),(0xb9078746e027b5d74886274,25,25),(0x3f2932a17e324f852982eb4c,25,35),(0x4324fb0cb48b84ed62aad34,25,39),(0x1985e66d1992e3c0e0c3bca,25,40),(0x4593e11ae1f5fd73623c6c54,25,54),(0x32c390afa2b5e6b98d8438fe,25,62),(0x35008ece34163298def445c,26,39),(0x1bedbac1b405c25d1a72492a,26,54),(0x3c81bebe1d9cee1af69d1558,29,29),(0x52ec6ae989db13ad6724634,29,39),(0x689565ebc6fc3a639b9ab586,29,52),(0x4f144177105d7ac51c0336a4,29,57),(0x91ad7601e4281333e735c54,29,60),(0xb1aa8a8dffa1be42e909dc,30,39),(0x22976513952f5ff42bcdf04,30,40),(0x1912b910f669e140d796c82e,30,43),(0x42eb61de7d1872714a560b8,30,46),(0x20b007bc5622e4cacfbd556a,30,54),(0x68135547bdff145d3427e7e8,30,55),(0xb2e7c5cec57e7e2eda05ac8,31,31),(0x21f562f03da6eb5b26f5d42e,31,46),(0x16e1d0bb53f4abf749535106,31,53),(0x90ba11703ee68401c842424,31,54),(0x9b55745d8b36a7d78a2ed04,32,56),(0x21f0e54a9ce353ffb23aa340,32,58),(0x2ec4438e063689dd5145dec2,33,46),(0x283632337cc3c67c216cda,34,38),(0x82d8a55141f6c79e54467e0,35,40),(0x2bd62dad4f039c8cc352b4f0,35,41),(0xcf153b03a868274f12c0398,36,38),(0x178280283c1b121655ccf4e,36,40),(0x20c553ef7f32b8cd10b21ad,38,61),(0x3aa229c35cf35914b0af06,39,39),(0x93a6ff985d51cef5c38a0d9,39,44),(0xd982d1ca2d808c330ca8c60,39,45),(0x54d342dddd52eceff042103,39,56),(0xe5fc44f686730fc00681e7d,39,59),(0x231e765b238f5d9e8466026,40,52),(0xfc6a8d8838ba89e44def8e,41,60),(0x2568a7ff40205e58e5c3550,42,52),(0x411aeba4989335e0b9e69c8,42,56),(0x19629c658661454184314d6b,44,53),(0x1d8c6544f75831c40785746,44,58),(0x1229635bd8252bc46ed495c6,46,46),(0x36ee5229dec4b54bb35486f4,53,53),(0x65916f8235415065b53d13e9,54,59)]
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
theorem conclusion : AffineWireTree.Solves t12340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12340

namespace W113Vega13.C00.N12341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6b8d247135fd95ddc1018,0x1000200111100,[.raw 2 0x1fff55f 12 0x13202013b01370133020708]⟩,⟨2,0x157cc47cd0956062f68adc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2dea138487c14a8854cac4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xbed0a2744fc654b223300c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4175c31639f23d769beab8,0x1001010111102,[.raw 2 0x1f7755f 30 0x7d397d3801fa367d347d2d0428012628205a1a018c18280e03db17013b02]⟩,⟨2,0x49f2515bc18a04f178afd4,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x427667bace2dd63f15cb50,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x6456af835693cd750b0e08,0x110101000012,[.raw 2 0x35ddff7 30 0x13b027d397d3801fa367d347d2d0428012628205a1a018c18280e03db17]⟩,⟨2,0x5ffa1aa35565fdb400bc40,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x39223f0f46394207a062a8,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x391fe579b769eed08ea45c,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x66eaefebc0f1ff80802ea0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x774266fa983e6bc4435f4,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x8ec901b33948cb7d5959c,0x1001010110102,[.raw 2 0x1f775df 29 0x2d39373828360a33282d0f2c28230a222618060e060d5517013b020304]⟩,⟨2,0x14f85c7c7b853073a520,0x1010010001112,[.raw 2 0x1df7f57 10 0x1380203040139020b04]⟩,⟨2,0x17c7717eaa292492c371f8,0x2010010000111,[.raw 2 0x3df7fd5 29 0x138020f3a143923360a35232e0a2c02270220041e06190a1802124b19]⟩,⟨2,0x30bcfbe97db7178acccff0,0x1101000111002,[.raw 2 0x177f57f 33 0x1360201963b193964387d344b304b2c012a01270326141d0a1b1e19321801e11b]⟩,⟨2,0x3f02f06261c9b8814d6e18,0x10111000112,[.raw 2 0x3dd5fd7 33 0x1963b193964387d344b304b2c012a01270326141d0a1b1e19321801e11b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12341.length) := [(0x43aa7087bfc3b6632fcdc,1,40),(0x1fcd31e0f841b3a52b1b04,4,40),(0x4446a647c87ffcb712c850,7,15),(0x3c71ec53dcb751194dd5950,13,35),(0x69fb0b4bd3e81a385724a0,13,46),(0x11417a8eb9b7954aba9aabc,13,52),(0x1d675b9962fad624e100c68,13,54),(0x4585bff958fea2a0b3370,13,56),(0x194f161a7aac30f64fa38,14,25),(0x2709c0eb1f05addf0aef04,14,43),(0x4122ce3a9663a44364eef4,14,52),(0x219c1b6360df3ed54c5078,15,46),(0x8bf598b1e29d0c7034c7a4,16,52),(0x19dd4064d79d0beb2f3bcf4,16,54),(0x1320be3c11a6ed45d842328,18,35),(0x61b7d095004d29eeb59f34,18,52),(0x85c50cbc4914bed1dade8,22,25),(0xfb987e9dd848ca93dbd528,24,24),(0x10b5e8530790ecfe24982e,24,39),(0xb16f257b933b8f9a6ff68,24,40),(0xd1a867daa5bcd06c9f41cc,24,55),(0x34c9d58750a25ab6b1b4bc,24,57),(0x22254bd75208515d79158,25,28),(0x6e9af86a78a12df3693cf8,25,29),(0x2dbf719fc7525bd1c7ab4,25,38),(0x7aa849f39f895f8948a6a,25,39),(0x95fc93bc53b398f0f02be8,25,51),(0xec99ad6d47a0309569e78c,25,54),(0x35c495b334e0941c8c49b70,26,35),(0x18be39256d6d16262bdad14,26,52),(0xc12d46f600586c4fbe15c8,26,59),(0x115c5becf569a27e228b238,27,59),(0x1ec5b08c6a03a8fdb698df0,29,59),(0x82fecd1a80cebf8660edd0,30,32),(0xe0d644dca9003fb83a49c,30,46),(0x683ded655595d76801dfc8,30,48),(0xa82a61e279f38ddabc5ed4,30,54),(0x4d852e1450295588b2cef8,30,59),(0x180d9aa464a1fec9eadb10,31,32),(0x3e450f153a0c1f92994a90,31,50),(0x46e5f56330ce751d173cb8,31,52),(0x77096382d870f8fa08b4f4,32,53),(0x13acb65c0a065b50be5790c,32,54),(0x19f1d40f6e379a3ba9dfcc8,33,35),(0x437c0e8b3da52dec544b0,33,52),(0x1ad4005c64b84a16c4a3308,33,59),(0x43d88d5fe54766c0f9a8,34,40),(0x2a2f4df4fed7f8d33c11a0,35,39),(0x4460b696770c40cdef07d0,35,40),(0x473cc517e2e3e1b589544,35,41),(0x38a2152dd9d62f7b9ca39c,35,42),(0x619809a223bc87587d0720,38,59),(0x2699d5b7f5bd888c13652,39,39),(0x479f4fa09d836a6554a1b,39,43),(0x1be04289eecf755a102f6a,39,44),(0x112e3d7595aa948d36975b,39,49),(0x14f3647df36a0a4296defa,39,50),(0x4f29deaa13705e58ce6ea9,39,51),(0x308ce6616a5e4306904928,39,52),(0x303e73738f533524de444b,39,56),(0x628f1f4751998cdd19fca,40,46),(0xaf367d2af21dfcac5798,40,50),(0x1987fae19f352513dbe9b4,40,51),(0x2389dd488e47a9d6cc6932,40,52),(0x5b6b0fef0e80bf19c2f9c,40,56),(0x1e725723df4134138d86a0,41,59),(0x1ac67ba48c17788573b0a2,42,52),(0x2d04e2d753ac2180b194f4,44,44),(0xf0af077a0d4401012cc0a2,44,50),(0x2d1ff66a06b205638a2c8ae,44,55),(0x57ff659ae3ac528c8ed926,45,46),(0x3b68eac11d2aca26be6f922,45,56),(0x1307920d187e24233d2fa92,53,53),(0x11d3670eebb25927c213182,53,54)]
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
theorem conclusion : AffineWireTree.Solves t12341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12341

namespace W113Vega13.C00.N12346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x47a15cac7b527c452c54,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133013206012d02]⟩,⟨2,0x5866466687c5c0e56f66,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x7f81d571d5efdb9fe86c,0x1000100111200,[.raw 2 0x1fdf57f 27 0x132020f3c1939053805350a330f310a30142d01270a1b021a3217]⟩,⟨2,0xe55dc16b967a86e73c26,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x5aa9b24cb297ed8de688,0x1001010121110,[.raw 2 0x1f77757 14 0x13c013701330201080139022404]⟩,⟨2,0x60936cbf0f068165307c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0xb02005d69c7936cec99c,0x120101010001,[.raw 2 0x37dddfd 14 0x139022404013a01370133020108]⟩,⟨2,0x5bc9a92fc52d98c23f0a,0x110101020001,[.raw 2 0x35ddffd 14 0x139022404013c01370133020108]⟩,⟨2,0xb8930e202878da09f5d8,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013c0137013306]⟩,⟨2,0x163f0be60761dcda3956,0x101101210001,[.raw 2 0x375ddfd 14 0x13901380131022408013a020104]⟩,⟨2,0xd1167671e9c8d1f16f00,0x1010010001112,[.raw 2 0x1df7f57 12 0x13b02013901380131022408]⟩,⟨2,0xde46dfe49033c5b45d54,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x3bc674c68fa78640f5f2,0x1010010201110,[.raw 2 0x1df7f57 14 0x13a020104013901380131022408]⟩,⟨2,0x11b5fa7436911cb57cc6,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x1d90130696eae84619ba,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12346.length) := [(0x1a57004398eed4d6a932,1,39),(0x22866da8fa4931df631dc,14,52),(0x3e65f25cb3da2b590d358,16,36),(0x19851ff3959f599bfe494,16,52),(0x151bb46d0e026da218f2,16,53),(0x16efd9eefc7692a0d8c3c,16,60),(0x1bda821984f96d4f1d34,18,35),(0x188114a457ba217234542,18,58),(0x2253a66ffc63398497cf8,18,60),(0x754a9fa070269aadfb70,19,53),(0x1794b78eb639f75768f7a,19,60),(0x356297dbb87410160b78,23,58),(0x989bedabe11c2062ddc,24,25),(0x8b26cf5a1ea1155afd5c,25,25),(0x25341502e64fefe1d700,25,43),(0x1ccd865fd5cafd9812cd0,25,49),(0x1ea3aa646b3ada117a230,25,50),(0x1cf22a4b9a30eef47f20,25,53),(0xfc785b3b71d053cf7640,25,55),(0x1f174b3e0ac28ca7e0428,25,57),(0x1a30e5d069982c1504198,29,36),(0x1a1c7ce07bfff5bd84a18,29,56),(0x917e3985687cf29a1130,31,58),(0x38fb13ab5792476982180,31,60),(0x46b917a914feb95f1a8,32,56),(0x2b914d1baeab90890e1c,33,52),(0x57501246628e8d32831c,34,56),(0x3add927c83891ecc78b8,35,39),(0x46428602f3f7ba58ee20,35,40),(0x2171f0651b07e16cede46,35,47),(0x84455a487f924fc42843c,35,48),(0x44b6bd899d5ed47162c08,35,54),(0x11d4052fea917dac8d28c,35,55),(0xb18764b66d54f348ff2,36,40),(0x2ae271c520a3609b528e2,36,46),(0x130b10f5d8045debbad796,36,51),(0xbddb419c6b0121322bd4,36,53),(0x19b6e41a5f6f7f5c69504,36,54),(0x5ab7e36b16bd37c6e6b3a,36,56),(0x2d57d07e6b4a556a984,39,39),(0x44417b2e6ce20c74bec,39,43),(0x180996b4d73ce1530a4d,39,44),(0x549ba60dceaa3c6562d8,39,49),(0x3aa9e42ac062c9de2a5b,39,50),(0xbfbed999d95f839e284,39,51),(0x16056effccabbe0411ed,39,59),(0x9ba32fb7f88fe7d751e,39,60),(0x49a800034bc1bea890b1,40,56),(0x2c1e72fb3ca57835ca97,41,56),(0x2729ca9057d79a9c6f0,42,52),(0x15c682ffef8aa588266,42,53),(0x14f160f7d10313e7b807,42,60),(0x118996e6a65001a8c60a8,44,48),(0x18d7a4ded33e28ced1c05,44,49),(0x38ba922f373a95b1cdc9,44,53),(0x2f40b609195464a8fa79,44,55),(0x1b88adb38a0805686597d,45,53),(0x57d451084913b03e2a285,46,52),(0x2cd731d1c07607c685712,46,56),(0x4f47267326c7d836e4dd6,47,58),(0xdf57cda2c58a4974bec2,49,53),(0xa95e1f825ac263a00b66,49,60),(0x557dc4b37e32360c1bcf4,50,50),(0xeb1c0d46d1cfee31fa1a,50,55),(0x4415605a8dc0f5067b96d,50,56),(0x20e40adb35835e3d7fe51,50,60),(0x15eadabfc9903ad006883,52,59),(0x1991700ef9815880b0cc5,53,53),(0x47a1f60f0a259c40440f7,53,54),(0x40f48fe3cb29df9bbe8c0,53,60),(0x3a183994e1af63327273,54,54),(0x51a9200dacb86a61575e,54,56),(0x39c6234b8aa4ba4a22293,54,58),(0x3526bf2a59d8efabf28ce,55,60),(0x13661b98609f6767efa64,56,56),(0x1f86f62f868e9fa53428f,58,58),(0x833107bd721821cd94717,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12346

namespace W113Vega13.C00.N12348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x947303b7a8ac561bb312,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x517014b6fa39e487eca3c,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013c020704]⟩,⟨2,0x13473c14d4dcc0e57ce52c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x20e64b473b80af61c15a4,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x8866fe282d59962fd1942,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x9060ca1cf04182011375a,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0x5ecf96ca432d56c205e02,0x120101010001,[.raw 2 0x37dddfd 14 0x139022404013a01370133020108]⟩,⟨2,0x96b0c791152eed20057a4,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x1c92e4973c5e046758d0be,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13d02013c013a012c020302010a]⟩,⟨2,0x262deae7afaebb97d720e,0x1001010110002,[.raw 2 0x1f775ff 12 0x13d02013c013b012c020308]⟩,⟨2,0x214fe184a4c2265835b2,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x2dacfd45e44c60644533c,0x1001210101110,[.raw 2 0x1f77757 10 0x1370201040139022404]⟩,⟨2,0xca3c32a0629e2f74039f6,0x110101001112,[.raw 2 0x35ddf57 12 0x13c013b012c020308013d02]⟩,⟨2,0x569107cdd33f49abffe32,0x110101000112,[.raw 2 0x35ddfd7 12 0x13c013b012c06013d020304]⟩,⟨2,0x431a49c86070560d4b8,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x5290a6658e712c20c2412,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0x1fac27390e9a052b1b8c8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0xf785b909bc3548e48b94,0x1010010001112,[.raw 2 0x1df7f57 29 0x13b02193d193c05390f38053605310a301e2c021f021c021904123219]⟩,⟨2,0x4c183a13e314b2e67b448,0x1001010101112,[.raw 2 0x1f77757 17 0x1370136013401310201020b0139022404]⟩,⟨2,0x4a98ecfa86fc83162d208,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x36569dcc4a05cdbbe256,0x110101201100,[.raw 2 0x35ddf5f 14 0x13c013a012c020308013d020104]⟩,⟨2,0x2c8c70fd58fb31e7179e2,0x1101001011012,[.raw 2 0x177dd77 14 0x13502013d013c013a0130012c0a]⟩,⟨2,0x44f47ffe4b6497824a864,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12348.length) := [(0x19b82011ad023d4ffeebce,1,39),(0x1d30fcdacaca99ab570b4,1,42),(0x771d3ceb08a7e3b2f88,13,25),(0x5aae1c518de854be3d1814,13,35),(0x20848414b61f50d4326be8,13,52),(0xe8bb1607c07bd091c73a2,13,53),(0x1f6070e30d31a00ca11b84,13,54),(0x1b3d01cb0ee74c71dcedc,13,59),(0x2c043de23ab0186de17ca4,13,60),(0xc287cf47cc89277cdae70,14,49),(0x1ad1173ab703e253362fee,14,59),(0x11331a425db843688d3bac,15,54),(0x72f3b75a337c98054b404,16,31),(0x4c815dcdb93711a1b9e78,16,44),(0x96bc4c22f336f028ee16a,16,45),(0x26fac077fcbd58642c3a96,16,50),(0x14fc5b72e8b1578439065c,16,52),(0x594d9e075a2e8cf54f554,16,53),(0x2f634c3d90259f1af47f32,17,50),(0x69d3303788f727d5d1ad4,19,44),(0x2367e9eba0cfd879690aa0,24,35),(0x4b4ca1a541bd5e7dfebac,24,39),(0x6d330be4ae774be47c5c4,24,49),(0x135e2c879f01f041340d62,24,50),(0xdf9854cfb544ec87b5ee0,24,52),(0x5e6e0ac9b7d9c3c507d94,24,58),(0x3df0837b597677cddfd684,24,60),(0x4d0b519de4cf825406148,25,29),(0x15330a7725a954e505afc8,25,43),(0x70cd9894979e6dfe9514c,25,54),(0x147b5c6d01940f1468e824,25,57),(0x33788c52c57d9de87830da,25,61),(0x20857350a6e5e5c80ef1a6,26,54),(0x1175d9c9751b6c3bf8d646,27,48),(0xe43eb5e217507d1aa4330,29,29),(0x29e266b25d2c8c9883f800,29,44),(0xeb79e7d66033fb23f7068,29,52),(0x107c6acf0ec312f03a2b9a,29,60),(0x1b2d3d790ee00c3fc7a04,30,54),(0x5dfab2dbbf862425d2b88,30,60),(0x2a7e760a780194e250edc,31,31),(0x6d246b6ce0b97823e9b2,31,48),(0x668346d985fd84ec3c6aa,31,54),(0x220d95999f77bfe217c33a,31,57),(0x1b41bd66e74b869bf34a8c,32,36),(0xc2e4cbe8bbe6d5161e92a,32,50),(0xc2c8067917ea52586f27c,32,53),(0xc8bf9e3068811e9fe4a26,33,53),(0x7e36ac642941b72f0a466,35,39),(0x1998a72d31d75085ced7a,35,41),(0x92f2117153d98617be69e,36,38),(0x1d9a1206b45947bb730dc,38,54),(0x6ab7bb54f248ef0d13831,38,60),(0x430ff3b16e3232d9871e,39,39),(0x63ca6b650c6d1609926cf,39,44),(0x1dc730555919ea7185bcf,39,45),(0x6f2322105899749f03918,39,51),(0x362e6f2789e7956fdbfc0,39,52),(0x55340c3cb69855f9f3827,39,58),(0x1f3a953bc418e696db28,40,52),(0xfcbd47190d9eee65f86f,40,54),(0x1a30289625f0d48341e89,40,56),(0x5de7bd166c4a6bb81d8f6,40,58),(0x404a079e23f6de96c9fb,41,53),(0x2222f82fc1b541f223e39,42,45),(0x1811643ffa3ddfd195176,42,58),(0x1ac00ecc858c91e4d3efd5,46,53),(0x8a8eb0917d48e85341881,50,50),(0x95f57d09da1428e30ae6c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12348

namespace W113Vega13.C00.N12349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1c2c80be0a2a501da164da0,0x1000100111200,[.raw 2 0x1fdf57f 27 0x132021939053805350a330f310a30232d0127041b021a06183217]⟩,⟨2,0x578bc94016241894cb14fec,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x29d16ecf58e39e6921ba718,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x3970c0ad6d368fd2c6ab056,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x5ea0f9c2ade80e32fe1cef8,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c53a7d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x18ab12ab323573ec1535ed6,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x184227e00e7862433bfd4ca,0x1001011210001,[.raw 2 0x1f75dfd 29 0xa3a14390a370536052d052c14240c1902180417020e2317013d022204]⟩,⟨2,0x3a5cbe22984d846df9abf38,0x120101010001,[.raw 2 0x37dddfd 14 0x139022404013a01370133020108]⟩,⟨2,0x4f9bf630ed846fbb39a873a,0x110101010002,[.raw 2 0x35dddff 17 0x13902240401370136013401310201020b]⟩,⟨2,0x8b6b653b3582c8fedaefdc,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0xfab0ee8105878c91e5ed6,0x1001012110001,[.raw 2 0x1f775fd 27 0xa3a14390a370536052d052c14240c1902180417020e2317013d02]⟩,⟨2,0x7ab934a4f42bf63210c2bb2,0x110102001110,[.raw 2 0x35dff57 27 0x13d020a3a14390a370536052d052c14240c1902180417020e2317]⟩,⟨2,0x4ad8e29af5d556b61df7756,0x110101001210,[.raw 2 0x35ddf77 29 0x13d02143b053a32390a362d310530052d142c1e2408191218040f3c19]⟩,⟨2,0x100861b9f5c29f54a645b56,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1b8b277ad6529bf96b05da8,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x711c4aa7261c96c94d4b004,0x1001010110201,[.raw 2 0x1f775fd 29 0x143b053a32390a362d310530052d142c1e2408191218040f3c19013d02]⟩,⟨2,0x3adfe0f470969a2bb6c42c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013802]⟩,⟨2,0x25066eda47f1ac40f1838c4,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x2ffd8cd0ebd864ccf4305dc,0x121001010011,[.raw 2 0x377ddf5 30 0x1330202c53a7d327d30052a05280327022601fa241e1d1e18141403f417]⟩,⟨2,0x4b64dff1a116fef209670,0x1010010201110,[.raw 2 0x1df7f57 14 0x13a020104013901380131022408]⟩,⟨2,0x136e71dda172fdcda0df312,0x1021011010001,[.raw 2 0x1f75dfd 31 0x53b0a3a233905340532052c192b1e2402190a180217060d2819013d022204]⟩,⟨2,0x1ab2683734e9c8fddf6cdaa,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x1f7d6a857cad6d772a9755c,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02053d053c0f390538053519320a31061804141e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12349.length) := [(0xad83560da55aac60f0b760,1,42),(0x26d0398e4cc9189098ebbfc,13,25),(0x38c34abb9def50aca3db3f0,13,49),(0x1279059b2484a9d113135368,13,54),(0x96e0f6fbc0339f42cd45f16,13,58),(0xd59e09230e87e833f8d78c0,14,45),(0x1c3ee5f0e81519b7ad29330,14,53),(0x2630a11104b37ed3c4fa7da,14,58),(0x7e6930ae0d05750bea44176,14,59),(0xf5222815f4a3e9a51d2f798,15,54),(0x591e4dc3ef23412ee5a8dcc,16,31),(0xae69d99c9ff69853be58492,16,44),(0x4806586cd1b753721c335e4,16,52),(0x9d0fb72b1b1b1344ee2dc24,16,58),(0x1df992f3b1f5b7f957fa430,17,54),(0x478e0e924ed17b578760fe0,19,44),(0x451b3b9245a421be7e4a526,19,56),(0x5533448cf77672cc3474a82,20,49),(0x147b221da235b7fbe69eecd8,23,57),(0x5c70a5f8ab7d27232d139e6,23,58),(0x1d867ff9dc4b1843a8c51e0,24,25),(0x1d8bf70f63cc8558642a9dd4,24,34),(0xbc3e8d1f89c19c8259f9194,24,44),(0x1221a7c9f2b17fb3fcff0842,24,55),(0x6111133d2347657e47cd0a,25,39),(0x142178a651faddfcf2a351e,25,41),(0xd13e1a755015a498ac214b4,25,43),(0x6edb6c1b5156fec83fb50c4,25,57),(0x297f0b39aba33063aefaedc,26,34),(0x3b5145e2e98320098afe2a,26,42),(0x1b88355f3c9595922df9bde8,26,54),(0x329f5ed450452df6d8fe046,26,55),(0x8ebe5f70f300960a029df9a,26,58),(0xbe9231f8805c12172d61662,27,48),(0x1f76903ce855ef8ae40f64,29,29),(0x273b287a08075c21ac3a35c,29,44),(0xb9810844da3bf7fc55a02de,29,56),(0x13928c6d6c3b975985fe14fc,29,57),(0x18e388383998cca131f917c,30,55),(0x691eef2f1e9e5a2c21c93c8,31,54),(0x4e0bb316d1f01a28b030da8,31,57),(0x32065012fc58045285553464,32,36),(0x1f6a2c34e40d5827de6736,32,55),(0x6a4d9673e7cc7b0bc7983e0,33,54),(0x5c23282c8dd496cf20aa2,34,41),(0x18177bca450a7c8ee07aee4,34,42),(0x3f4fca0b58188f0857d5408,35,39),(0x3205c574b5800ffd7d588cc,36,38),(0xe2c01df479f6f953ceb9b8,38,54),(0x11f14c1eab91f0b3ad53eab,38,55),(0x34d6b89544601be11957995,38,60),(0x129cc215269e18aace9a2f4,39,44),(0xbbb25bfd15e7cd8b975379,39,49),(0x99668d5252d8aa64a75589,39,53),(0x1db31d05e0120fd7aab2850,39,57),(0x384d708496750b7ce6dd604,39,58),(0x3bfb0d8958f1c664b19ae49,39,61),(0x14be1ad029b3679080a2fd1,40,48),(0xa2352f756c4a7c73c99b18,40,54),(0x8ef9193decd272bafcece5,40,56),(0x195c2df46d3bf54839d51a3,40,58),(0x8b6999503d0a9c3ebf1b0b,41,49),(0x775bd2a045c8056aef041b,41,55),(0x60bd20440d0ea0f2a87664,41,56),(0xaadf415c1aa05f9048a161,41,57),(0xad1f59ea8a96e989fd8397,42,48),(0x8fbfa93b02a5005e9fab53e,44,53),(0x2d2600596429b8aa6fe29d4,50,50),(0x55fd71d3045111228a9785a,58,59)]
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
theorem conclusion : AffineWireTree.Solves t12349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12349

namespace W113Vega13.C00.N12350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1415ad7d4a98c6e89e2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x3da70c4dc0cd25f3092,0x1000100111200,[.raw 2 0x1fdf57f 27 0x13202053b1939053505330a310a301e2d0127041b041a04182d17]⟩,⟨2,0x321159200e7bb89462,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x43cea861755eee83ed0,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13b013a01300605360a350a330532052c1e2304190a130210040e2d15]⟩,⟨2,0x201df3660b7b5c7dd82,0x1121001010011,[.raw 2 0x177ddf5 27 0x53619330f32052e0a2b02130210040e020d1e13013b013a013006]⟩,⟨2,0x4110e573d4bf6a1ef38,0x110101010002,[.raw 2 0x35dddff 10 0x1390224040131020304]⟩,⟨2,0x1b8774b3d22b3d63532,0x1101001210001,[.raw 2 0x177ddfd 16 0x136012c012b06013b013a0130020108]⟩,⟨2,0x70521b996e4c3c9c68,0x1101001210011,[.raw 2 0x177ddf5 29 0x5360a350a330532052c1e2304190a130210040e2d15013b013a013006]⟩,⟨2,0x11456947c309f60a382,0x10110201110,[.raw 2 0x3dd7f57 16 0x13b013a01300201080136012c012b06]⟩,⟨2,0xf55b4a95485a82ee4c,0x1101001012011,[.raw 2 0x177ddf5 10 0x13502013b013a013006]⟩,⟨2,0x1625dd1b665ec77b3b6,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139022404]⟩,⟨2,0xab3fbe15597c2c1386,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1e1f16a7ead3c61f38,0x111211000011,[.raw 2 0x3575ff5 12 0x13b0130012b020b08013202]⟩,⟨2,0x137534d08de52942728,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x3e33cce970bd173364,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013b0132012b06]⟩,⟨2,0x1cff1fffc750988fe8a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12350.length) := [(0x8699ac9e53bfd65d2f0,7,25),(0x18b78f988f38d709384,14,52),(0x6c703fcb516b1ec1d64,14,53),(0x3a5239ed97075a6732,15,48),(0x4372e579e566a7aa6d2,15,54),(0xa515ebc0bf3afc4cde8,16,50),(0x1651f1bbcff56ba9d3a,16,52),(0x61f8cb1011a1b045b2,17,53),(0x1cc2b20ab05648ceda2,18,57),(0x48880a57672d73b38e6,18,59),(0xac42e17dc9cb7c7dd6,19,50),(0x6141fcc3c07cae3544a,19,53),(0xdc3a85241c123f02fc,19,59),(0x3078d5cd30a9e4a1ee,22,52),(0x83edd500be9e973228,24,25),(0xb3f1372a39a688dee1c,24,50),(0x1fbec4ebe0287b9cdc0,24,54),(0x89c77e45b8194f784b6,24,58),(0x1a8e022606dd1c66b7c,25,26),(0x1120e57fff114f6a88c,25,45),(0x90d1aa965f86c1de9e0,25,53),(0x128714bfe4ae225fb54,25,54),(0x15aaf348f465280b76,26,49),(0x174fa76b37010e1c4fc,26,52),(0x694d2fef8a6c3134514,26,53),(0x27077913e6c0470075e,26,58),(0x315ccaaaf20dcfd7e9c,27,50),(0x14932dbb1ce1a71e0f6,27,52),(0x257cac446e62922db18,29,29),(0x4b4ce00f2fb25d802fc,29,36),(0x214880232de4950e07e,29,48),(0xf99fbb5560070b14808,31,34),(0x220a34323d6347a96c6,31,44),(0x9817cf147da07c3f4c,31,48),(0x37fe05308e822b07d3a,31,50),(0x61786a1fce9a8b0b01a,31,52),(0x772a6cc51766845606,32,48),(0x1cd11030c9c668f7518,33,36),(0x496ef78497b1e162c96,33,53),(0x13f1878a5a78fb424b1e,35,55),(0xd1f1bdd52097c076898,36,51),(0x2ad3ae84bc2075bcdb7a,36,57),(0x9474f79ce00bde4d1d,38,48),(0x9dedc5d2b048d6db3,39,39),(0xcac96686b2b2e4e611,39,48),(0x7550179631f984a7c1,39,49),(0x87a73f6a361ede1bfb,39,51),(0x9c3f4fd53403856d47,39,52),(0x5568afcec029ce9462,39,57),(0x4b141d9e9b2ca80b7d,39,58),(0x477671e438d8565480,40,48),(0xaef59b8c71bfc0a744,40,52),(0x956d4e788bac11aab0,40,54),(0x9108bff88dbb8e9d1a,40,59),(0xe6ba4efc2327592c3,42,52),(0x17fba40b08497059d6,42,59),(0x13e590ec67b75c8d56b1,43,57),(0x6a572a8b6b3b5d2fa19,44,44),(0x14d699a57abb3f8c75b8,44,53),(0x4fbc728b66a502b5901,44,54),(0x100347c3247c1c85f9aa,44,59),(0x1b4a72e0fa14cfb8be50,45,45),(0x42007118e1fc174139a,45,52),(0x17853a87c32db1320a6d,45,54),(0xabda23a5d710fc07f9c,46,48),(0x2d7c86b65495320b29,48,48),(0xf57ac8310c01e8be059,49,49),(0x48036aef05e268ccb96,50,53),(0x33dcbb1a6f6d4d0ef87a,51,55),(0x45020f48dbcbaf866be,52,54),(0x653bb6993cb10a78954,53,53),(0x137e431bc1afd4aaefc5,53,54),(0xc98e2a9f72b51ea1145,53,57),(0x28161cd61e3ef74314,54,54),(0x993926f3a971c4891f8,54,58),(0x29a4ad74698af508c6c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12350

namespace W113Vega13.C00.N12352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26f85,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053a193905310530192d0127041b061a02182813]⟩,⟨2,65410,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,83903,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,64216,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1e733,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,40057,0x110101010002,[.raw 2 0x35dddff 10 0x1390224040131020304]⟩,⟨2,0x46e89,0x110101001210,[.raw 2 0x35ddf77 25 0x13b020f3905360a320a310f2d052b0a240a22021908181415]⟩,⟨2,33327,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,6510,0x1021011010001,[.raw 2 0x1f75dfd 14 0x1390132012b020708013b022204]⟩,⟨2,0x1bb94,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,18236,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12352.length) := [(9998,0,0),(20137,0,1),(19937,0,2),(20546,0,3),(20281,0,4),(20061,0,5),(20155,0,6),(20498,0,7),(19959,0,8),(20506,0,9),(20469,0,10),(20294,0,11),(20182,0,12),(10103,1,1),(20176,1,2),(20299,1,3),(20240,1,4),(20210,1,5),(20172,1,6),(20271,1,7),(20210,1,8),(20099,1,9),(20196,1,10),(20171,1,11),(20275,1,12),(9805,2,2),(20951,2,3),(20582,2,4),(20009,2,5),(19950,2,6),(21077,2,7),(20143,2,8),(20015,2,9),(20572,2,10),(20097,2,11),(20251,2,12),(9694,3,3),(19767,3,4),(20432,3,5),(20393,3,6),(19244,3,7),(20267,3,8),(20137,3,9),(19701,3,10),(20282,3,11),(20262,3,12),(0x462763,3,36),(0x8b19a,3,54),(0xc1e8a,3,55),(9926,4,4),(20269,4,5),(20367,4,6),(19649,4,7),(20022,4,8),(20607,4,9),(20054,4,10),(20367,4,11),(20163,4,12),(0x2276f0,4,54),(10082,5,5),(20131,5,6),(20523,5,7),(20261,5,8),(20104,5,9),(20323,5,10),(20144,5,11),(20185,5,12),(10076,6,6),(20482,6,7),(20242,6,8),(20098,6,9),(20317,6,10),(20148,6,11),(20176,6,12),(9543,7,7),(20389,7,8),(20207,7,9),(19639,7,10),(20282,7,11),(20248,7,12),(0x3794ca,7,34),(0xf283d,7,36),(0xa36a7,7,43),(9927,8,8),(20887,8,9),(20242,8,10),(20189,8,11),(20208,8,12),(9624,9,9),(20191,9,10),(20042,9,11),(20046,9,12),(9948,10,10),(20199,10,11),(20189,10,12),(10072,11,11),(20184,11,12),(0x1e1e9,11,43),(10137,12,12),(0x307b4,14,34),(36361,15,54),(0x5a344,16,35),(0x205ec,16,43),(49678,16,55),(0x2ca49,24,34),(0x10a5de,24,36),(98491,24,54),(0x1a6f1,25,34),(16368,25,39),(72162,25,56),(0x242a3,25,57),(0xd02bb,29,35),(3639,29,39),(39789,32,54),(0x5fbe48,34,35),(43609,34,38),(0x185e3e,34,44),(0xdcbe9,34,49),(13321,34,50),(0x219a17,34,52),(0x2226fb,34,54),(0x3e3150,34,55),(0xe685d,34,57),(0x37819e,35,43),(0x29f238,35,46),(0x1041bb,35,50),(0x166477,35,54),(0x1d1303,35,58),(0x1ca7d6,35,59),(0x414c2,36,39),(0x15041b,36,48),(0x44be88,36,51),(0x122eba,36,52),(0x2439d8,36,56),(0x56eb93,36,57),(0x2a6696,36,59),(0x43040,37,59),(6360,39,43),(20256,39,44),(15002,39,45),(14257,39,46),(15496,39,50),(60416,39,52),(10878,39,57),(19279,39,58),(45495,39,59),(0x5f753,43,46),(0x267808,43,57),(0x2adaf,44,56),(0x2887f,44,59),(0xd40d0,46,54),(0x14bc38,46,55),(32772,46,59),(0x45f7f,48,54),(0x878bc,48,55),(0x113512,48,57),(0x19210,50,50),(0x4c92a,50,54),(0x6a0c6,50,56),(0x170a0b,54,57),(0x243e4,54,59),(0x5f786,55,56),(0x33fdc,55,59),(0x173724,56,57),(0xbaaef,57,58),(0x2a5e5b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(542,![12,3,30,-34,-19,10,10,-40,3,4,-19,4,1]),(0x18d3f,![3,-4,3,1,-3,-1,-1,2,-1,0,2,1,-2]),(812,![6,17,22,26,0,-11,-11,-9,-39,-30,-8,10,40]),(99317,![3,4,-3,-3,-2,0,0,1,-1,0,3,3,-1]),(9910,![15,-3,-3,-5,15,-4,-4,-5,25,-40,-2,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t12352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12352

namespace W113Vega13.C00.N12356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1aa6d,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053a193905310530192d0127041b061a02182813]⟩,⟨2,0x23719,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,11165,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,78327,0x110201010001,[.raw 2 0x35fddfd 12 0x139022404013c013a013706]⟩,⟨2,25455,0x120101010001,[.raw 2 0x37dddfd 25 0x139022404053e143c0a390a3305300127021a061804162313]⟩,⟨2,98939,0x1020110101100,[.raw 2 0x1fd775f 12 0x13c01390137022408013302]⟩,⟨2,76344,0x1001000210011,[.raw 2 0x1f7fdf5 25 0x13e02053b0a390f37052e052d0a240a230220021f061e1415]⟩,⟨2,46259,0x1001000110012,[.raw 2 0x1f7f5f7 25 0x13e02053b0f39143705360534052e0a2d14240220081f1915]⟩,⟨2,0x1b881,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,89337,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013c01390137022408]⟩,⟨2,37283,0x1010010001112,[.raw 2 0x1df7f57 12 0x13d02013901380131022408]⟩,⟨2,0x27490,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,8869,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d02053e053a19390f37283205300127041d061a02182815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12356.length) := [(4062,0,0),(7964,0,1),(7468,0,2),(6460,0,3),(6085,0,4),(7219,0,5),(6017,0,6),(7414,0,7),(7992,0,8),(8004,0,9),(6336,0,10),(7962,0,11),(5834,0,12),(3612,1,1),(7344,1,2),(6594,1,3),(6795,1,4),(7117,1,5),(6225,1,6),(7182,1,7),(7590,1,8),(7494,1,9),(6702,1,10),(7714,1,11),(6084,1,12),(3112,2,2),(7326,2,3),(6969,2,4),(7251,2,5),(6589,2,6),(7178,2,7),(7690,2,8),(7240,2,9),(7674,2,10),(6844,2,11),(6484,2,12),(3584,3,3),(7403,3,4),(6907,3,5),(7845,3,6),(7102,3,7),(6248,3,8),(6570,3,9),(7346,3,10),(6806,3,11),(7840,3,12),(43406,3,62),(3586,4,4),(7114,4,5),(8034,4,6),(7183,4,7),(6435,4,8),(6709,4,9),(7613,4,10),(6619,4,11),(7975,4,12),(3448,5,5),(7242,5,6),(7187,5,7),(6777,5,8),(6965,5,9),(7029,5,10),(7041,5,11),(7147,5,12),(3852,6,6),(6493,6,7),(6731,6,8),(6463,6,9),(7509,6,10),(6425,6,11),(8143,6,12),(3380,7,7),(7592,7,8),(7302,7,9),(6544,7,10),(7342,7,11),(6796,7,12),(3518,8,8),(7420,8,9),(6730,8,10),(7660,8,11),(6270,8,12),(3726,9,9),(6764,9,10),(7488,9,11),(6230,9,12),(3214,10,10),(7030,10,11),(8052,10,12),(3651,11,11),(6176,11,12),(4143,12,12),(0x30fc0,13,52),(0x2b1ea,16,52),(0x26712,24,35),(51269,24,52),(1694,25,39),(0x21fce,25,60),(0x28c33,29,52),(55603,31,57),(38484,35,39),(0x347fb,35,46),(0xc1341,35,50),(0x20db0,35,60),(0x62229,35,61),(0x66f2a,36,46),(0x22c2a9,36,56),(0x18c075,36,57),(0x10e355,36,59),(0x2553bf,36,60),(0x28533,36,62),(1450,39,39),(7076,39,44),(166,39,46),(15441,39,50),(46602,39,52),(42702,39,57),(26029,39,60),(15072,39,62),(52765,43,43),(0xddd19,43,56),(0x46c35,43,57),(80110,43,60),(0x173aa1,43,62),(0x54e40,44,50),(0xa12fd,44,54),(0x69d16,44,60),(0x667c1,45,61),(0xc12f7,46,52),(0xda89a,46,54),(49109,46,55),(0x38199,46,56),(45666,47,56),(18698,48,53),(0x7283c,48,56),(0x590da,48,57),(0x25c0d,48,58),(13454,48,59),(0x45fec,48,62),(0x26136,50,50),(0x29589,50,54),(10261,50,59),(65106,51,54),(0x7c190,52,54),(39304,52,57),(0xc32b1,52,59),(0xab5b7,52,61),(0x915d5,53,54),(0x60206,54,56),(0xa609d,54,57),(0x93f82,54,59),(0x21bace,54,60),(0x8a757,54,62),(0x29a7d,55,56),(0x19b6c7,55,60),(0x103b0c,56,56),(0x10c0e5,56,57),(60492,56,58),(0x71ea2,56,59),(0x11fa88,56,62),(0xaf44b,57,59),(0x7137c,59,59),(0x2c610,59,62),(0x2df45,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(492,![4,2,-40,15,1,9,-9,2,18,2,31,-15,-14]),(41733,![3,0,-2,2,2,0,-1,2,-1,-4,-1,3,1]),(425,![39,24,8,-20,-23,-1,-32,10,23,22,-17,22,-40]),(338,![7,40,-9,7,-2,-12,10,-1,4,2,-17,-21,17]),(1092,![17,8,1,-27,-20,-20,27,40,-38,-9,35,-8,-11])]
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
theorem conclusion : AffineWireTree.Solves t12356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12356

namespace W113Vega13.C00.N12357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2931912c613008eeaf120,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053a193905310530192d0127041b061a02182813]⟩,⟨2,0x145cb4703c030649db94e8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x4b2e21e328ff7ae159b486,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x257ccdb4294b6eea9c81f6,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13a0132012b022308013e022204]⟩,⟨2,0x26c77ff5f41812f8a3ae42,0x110101021110,[.raw 2 0x35ddf57 14 0x13e013c013a013301320a013b02]⟩,⟨2,0x50845ce55c4d26d9685c0,0x110121001110,[.raw 2 0x35ddf57 10 0x13e013c013a06013b02]⟩,⟨2,0x53128d3273e638c5512b14,0x110201010001,[.raw 2 0x35fddfd 12 0x139022404013c013a013706]⟩,⟨2,0x1b2090037d4eb33813bc20,0x110110201100,[.raw 2 0x35d7f5f 14 0x13e022204013a0132012b022308]⟩,⟨2,0xfc2a1ac0609a7e90fbb2,0x110101011200,[.raw 2 0x35ddd7f 10 0x13e0133013206013102]⟩,⟨2,0x2cd4792fdd85f3258173c8,0x1020110101100,[.raw 2 0x1fd775f 12 0x13c01390137022408013302]⟩,⟨2,0x616cfc0b58ed85065796da,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b02013e013c013a06]⟩,⟨2,0xfdd97f6a4009be31a98ba,0x110112001100,[.raw 2 0x35d7f5f 12 0x13e02013a0132012b022308]⟩,⟨2,0x8f4bd5ffebec631d2cd1e,0x101101210001,[.raw 2 0x375ddfd 12 0x13901380131022408013c02]⟩,⟨2,0x1d36a2ffb0297a690ce98a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x1ed646b4720af0d06f3b98,0x1001010101112,[.raw 2 0x1f77757 23 0x13c013801370136013501340331013004110139022404]⟩,⟨2,0x19d2f75aa9a0fa36ca2628,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013c01390137022408]⟩,⟨2,0x22f9eff2203c9145d0d360,0x1010010001211,[.raw 2 0x1df7f75 29 0x13d020a3a1939053805320f3105301e2c01270220021d021a06182819]⟩,⟨2,0x879b46793f2b1e6acbb2a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13d02013802]⟩,⟨2,0x7c14e398e0b921da9de8c,0x1010010001112,[.raw 2 0x1df7f57 12 0x13d02013901380131022408]⟩,⟨2,0x44b607fddbd90f20e3684,0x1001010100211,[.raw 2 0x1f777f5 10 0x13102013e0133013206]⟩,⟨2,0x515f4b6e5b26800994ebe,0x111011200011,[.raw 2 0x3575ff5 12 0x138012d012b022208013202]⟩,⟨2,0x13dda529eebadc42ccfe1e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12357.length) := [(0x3721039600932f47ea8fe,1,39),(0x184a9c7e6897012118424a,1,42),(0xb705eb5af94a13b5805010,13,35),(0x5c9875277197dc8adf2062,13,52),(0xad52a4b85fe05874546900,13,54),(0xeeebf3c6745e3df514de8,14,49),(0x80a0ccd60abd90c770c8,14,53),(0x24592d376064e7c79be262,14,58),(0x5a205ae3f669b2aa76c854,14,61),(0x6809396e8bbf65ac535568,15,54),(0x6cd37e6470090e496fdb16,16,50),(0x3e12400a3a07a345b85d2,16,52),(0x27baf628122b7ede318c56,16,61),(0x1ff7d69a5202907417af2a,16,62),(0x3e67c48e5f4daa550e9a98,17,50),(0x1e223b31ead1f4ac896ce,18,50),(0x1cc0aaf2a20cf2064bb6f4,18,62),(0xc8a1ae8d199f41b3c48f5c,19,50),(0x562a5a38ee82816b945f36,21,58),(0x82d7549a67d1e234cd420,24,25),(0x544a6e641ccfba49d4e82c,24,35),(0x1fba23cd8d114e071457a,24,39),(0x976802ec763c27088ba8aa,24,55),(0x9eecab48779246d89c1c30,24,56),(0x461b41c514a87370f0b09c,25,25),(0x2fa69abba53e9e9b1fad52,25,43),(0x31391f4ff95c4859bebb28,25,46),(0x3c12f99361546bda371f36,25,57),(0xa628248385614c1f44e62,25,59),(0x3e77b82d189c5a1d65a58,29,29),(0x2f969993aa7920f3b69204,29,52),(0x791bb73cc8d7479bc860c,29,56),(0x2b496f0df0ddcf1becc1a6,29,57),(0xbab546bf3b9c34bf485818,29,58),(0x3596f340f42d29b5e7cd26,30,50),(0xaf6b123f3226a3e7e303f0,31,57),(0xd0bc0b446c6d371ad70f0c,31,61),(0x3e8cdff94a0c2e4f544b6,31,62),(0x886cdb8cdbfb10e3d04ca0,32,48),(0x1108675f8b65c9f689b412,32,54),(0x5a671b59aff1aa49befca,33,54),(0x5a0bef450cad62c7e5316,34,38),(0x238a24f147dd11e4c9f6e,34,39),(0x19d9d890ed6c6ea1be2ec6,35,39),(0xdfb0f5e121ae1d2606989,38,54),(0x1c2266053033cf832793d,39,39),(0x2986b3e44058f506b0e6ae,39,44),(0x1ba0fc3150930cd354a45f,39,48),(0x3216691a2076233bd0a1f9,39,51),(0xe9b790c222edc4dd710f7,39,60),(0x2a2923404b9a0f7b3a1a6,40,52),(0x9c5d313160949bd3bf0a2,40,56),(0x51d24b345da1ef2df96cf,40,57),(0x48aac23c254b90956923d,40,62),(0x71404b24565ca8901989c,41,57),(0x5dfd53fbd71ed34d40670,42,53),(0x731cb58ebf85050128a70,42,60),(0x15aa1fb9ad2676c3b67272,42,62),(0xd5b7a577076a5fd41d0c13,44,58),(0x1984a825224df7cf2b0c3a,45,49),(0xeb43ea4be330d142a3fea7,46,52),(0xa41bf013eb59c024bb463d,46,54),(0xa637f9c4e469e99027fc03,46,56),(0x65986187a72eddff483079,48,57),(0x10c6320f96ff94cac275bd6,49,51),(0x124a39cf906ca7a18584040,49,53),(0xa86ceabc9ce3699eecd151,53,53),(0x36c76f755fb6d8774beb66,54,61),(0x35ec3d31d437ce9f4aedb61,55,60),(0x3bb0f6152c1d5fa6edb98e,57,58)]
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
theorem conclusion : AffineWireTree.Solves t12357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12357

namespace W113Vega13.C00.N12358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,62798,0x120101010001,[.raw 2 0x37dddfd 12 0x139022404013c0137013306]⟩,⟨2,0x25537,0x110101010002,[.raw 2 0x35dddff 23 0x139022404013c01380137013601350134033101300411]⟩,⟨2,0x25c23,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,89968,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053a193905310530192d0127041b061a02182813]⟩,⟨2,20729,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x35d35,0x1101001210001,[.raw 2 0x177ddfd 14 0x136012c012b06013d013c013006]⟩,⟨2,27510,0x1121001010001,[.raw 2 0x177ddfd 27 0x53b1e3905360f320a2e0a2b02130210060e2313013d013c013006]⟩,⟨2,70679,0x10110201110,[.raw 2 0x3dd7f57 14 0x13d013c0130060136012c012b06]⟩,⟨2,14439,0x1020110101100,[.raw 2 0x1fd775f 12 0x13c01390137022408013302]⟩,⟨2,13261,0x1001210101110,[.raw 2 0x1f77757 12 0x13c013a0137060139022404]⟩,⟨2,3912,0x1010210001111,[.raw 2 0x1df7f55 25 0x53b05350f321e30052f052e0a2b0a240410060e2315013d02]⟩,⟨2,12846,0x1010012001111,[.raw 2 0x1df7f55 23 0x53c05360f340f32052e0a2b041f0219040e1913013d02]⟩,⟨2,817,0x1001010101112,[.raw 2 0x1f77757 23 0x13c013801370136013501340331013004110139022404]⟩,⟨2,48298,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x1a0e7,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013d0132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12358.length) := [(8524,0,0),(15602,0,1),(15294,0,2),(14485,0,3),(15779,0,4),(14711,0,5),(16203,0,6),(16563,0,7),(15103,0,8),(15547,0,9),(15492,0,10),(15822,0,11),(14509,0,12),(0x62a85,0,61),(8056,1,1),(14872,1,2),(15269,1,3),(14981,1,4),(16733,1,5),(15047,1,6),(14883,1,7),(15093,1,8),(16909,1,9),(16002,1,10),(14306,1,11),(15781,1,12),(8150,2,2),(15975,2,3),(16577,2,4),(15515,2,5),(15547,2,6),(16543,2,7),(15601,2,8),(14083,2,9),(14382,2,10),(16460,2,11),(16033,2,12),(8378,3,3),(15472,3,4),(15466,3,5),(15246,3,6),(14608,3,7),(16408,3,8),(15326,3,9),(16017,3,10),(15909,3,11),(16078,3,12),(34891,3,39),(0xdf423,3,56),(7672,4,4),(15236,4,5),(16002,4,6),(15644,4,7),(15392,4,8),(15178,4,9),(15097,4,10),(16103,4,11),(15690,4,12),(8182,5,5),(15740,5,6),(14982,5,7),(15568,5,8),(15886,5,9),(15443,5,10),(14863,5,11),(16232,5,12),(7723,6,6),(16330,6,7),(15134,6,8),(15364,6,9),(15031,6,10),(15695,6,11),(15452,6,12),(8132,7,7),(15008,7,8),(15260,7,9),(14531,7,10),(16125,7,11),(15328,7,12),(0x53c16,7,36),(0xc7d6a,7,52),(8022,8,8),(15736,8,9),(16149,8,10),(15745,8,11),(15748,8,12),(8365,9,9),(16783,9,10),(14619,9,11),(15112,9,12),(8656,10,10),(14958,10,11),(15043,10,12),(8332,11,11),(15549,11,12),(0x22344f,11,50),(0x1316e3,11,52),(8193,12,12),(8015,15,61),(5781,24,39),(0x4cb59,24,48),(51223,24,50),(0x38518,24,52),(95499,24,54),(22250,24,61),(28469,25,25),(25886,25,43),(46198,27,61),(0x2ace4,29,59),(0x401d3,35,54),(0x18974d,35,55),(0xf50b2,36,45),(0x46505,36,46),(0x585cc,36,53),(0x48be07,36,57),(0x9f28f,36,58),(0x48f0d,36,59),(0x101ae2,36,61),(3962,39,52),(63467,39,57),(34274,39,60),(9529,40,61),(0x12dab1,43,57),(0xb5545,43,59),(0xbfcb0,44,54),(0x6da80,44,61),(0xf6313,45,45),(0xdc97c,45,52),(0x88da9,45,53),(0x241ca6,45,54),(54773,45,58),(0x79b79,46,50),(0x1036e9,46,52),(0x1441b5,46,54),(0xe70ef,46,58),(80540,46,61),(0x4318d,48,48),(0x1364e0,48,60),(0x70e36,48,61),(0xacf2e,49,53),(0x69ec5,50,50),(0x1be88,50,53),(0x828f0,50,59),(0xa45d9,52,53),(0x90f24,52,55),(0x1a9662,52,57),(0x6d223,52,58),(0x8417a,52,59),(0x14e0f9,53,54),(0x4208e,53,55),(0xa0caa,53,57),(0x450c4,53,59),(23340,54,54),(0x52571,54,55),(0x1999b7,54,57),(0x1a8a83,54,59),(0x9a15e,55,57),(0x5b86c,57,58),(0x16c1e8,57,61),(0x33d5e,58,58),(0xdbec8,58,61),(0x21a6f,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(646,![10,-23,40,-12,-37,-6,14,-35,-10,26,-2,-2,7]),(370,![14,-34,36,-5,20,-19,14,31,-7,-39,-40,34,2]),(710,![13,-28,-10,22,0,-40,-8,-7,25,3,39,23,-27]),(276,![40,7,-17,-36,-2,-10,12,21,-18,17,1,-8,-25]),(455,![14,-40,-9,10,3,29,-34,9,-16,12,-1,-7,4])]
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
theorem conclusion : AffineWireTree.Solves t12358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12358

namespace W113Vega13.C00.N12361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1709f9925241dacb3c55c8,0x1001002010011,[.raw 2 0x1f7fdf5 25 0x13e02053b0a390f37052e052d0a240a230220021f061e1415]⟩,⟨2,0x2cf5aed464e168fd06241a,0x2001001010011,[.raw 2 0x3f7ddf5 29 0x13e020a3b1e3923370536053405320a2e0f2d1e240a23022012102d19]⟩,⟨2,0x325c1c5edc5a2aded6ca92,0x1001001010012,[.raw 2 0x1f7ddf7 27 0x13e02053b0f390f3705360534052d14241e220220061f02101417]⟩,⟨2,0xcd9db3c03fb6e14aa3532,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x4d227ff12b2523ec1a7f02,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0x7f348a332886165fec528,0x110101011002,[.raw 2 0x35ddd7f 19 0x2390138013601340130012e0424030f013102]⟩,⟨2,0x1db7f556ea6e205da83e9e,0x1100100111200,[.raw 2 0x17df57f 12 0x132020b04013d0137012d06]⟩,⟨2,0x2281cc4fccda0ce7565ff8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x64467efe6bfa7d211271e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x8ba0be28ddb59fa617f7e,0x1001000210011,[.raw 2 0x1f7fdf5 27 0x13e022204053b0a390f37052e052d0a240a230220021f061e1415]⟩,⟨2,0x39e22606e63e5515611430,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0xe6743dd9510da9bbd2cc2,0x1020110101110,[.raw 2 0x1fd7757 25 0x53d053b1e342332052b01290a24021e0e1410104b15013902]⟩,⟨2,0x13799e54e40574740a52ce,0x1120110101100,[.raw 2 0x17d775f 29 0xa3b1e3923370536053405320a2e0f2d1e240a23022012102d19013d02]⟩,⟨2,0x3011534f6a4dfd6e651fa,0x1001210101110,[.raw 2 0x1f77757 10 0x1370201040139022404]⟩,⟨2,0x1068f01da061d61b8a1f04,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x247f2a06ef529ec678f1ba,0x101201010001,[.raw 2 0x377ddfd 25 0x13c02053d053b1e342332052b01290a24021e0e1410104b15]⟩,⟨2,0x40bd710796ce2fd7b4fae,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x132020138012d012b022208]⟩,⟨2,0x1e976f7705a879fda9756,0x110111001102,[.raw 2 0x35d5f5f 27 0x53b0f39143705360534052e0a2d14240220081f1915013e022204]⟩,⟨2,0x5aff489288efc2d172550,0x110111201100,[.raw 2 0x35d5f5f 27 0x53b0a390f37052e052d0a240a230220021f061e1415013e022204]⟩,⟨2,0x1af4e55af525f0ca3bb7be,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x15236da5315f8051c6ef28,0x110011000211,[.raw 2 0x35f5ff5 29 0x12d020a3d0f3c19390a3641320a310a300227061d061a0a1802164119]⟩,⟨2,0x10944cf1d8b6f8e18b197c,0x111011200011,[.raw 2 0x3575ff5 12 0x138012d012b022208013202]⟩,⟨2,0x7ae7beef46c2e4c372156,0x1010110001112,[.raw 2 0x1dd7f57 38 0x2ac3e4b3b1937323602de3205ee30642e4b2b022a0828141f018210780e06871b013c022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12361.length) := [(0x15c73714eb74e82adeb836,1,39),(0xe81cd6f2fedb5156011ac,3,40),(0x111691150b3b960b6eb9630,13,52),(0x248eb3f5125087b8b8962,13,59),(0x3d87181960c7d1e85a3650,14,45),(0xc99a4951393fcaadd8fc8,15,48),(0x36bc3806bd3da8acf6cb3e,15,54),(0x3ec6c2d0697d49b4add450,16,16),(0x528c19462e2342562dfae,16,40),(0xb0c4099df122a7a9057ea0,18,35),(0x10104aa186eea7ee536ebc,22,35),(0x4bf1ad35ea871b2336fbac,22,45),(0x27df52c89c5df0865c6a50,23,56),(0x9e7e22856d5ccf3f7d0dd2,23,61),(0x13cf186d3ff93b773950cc,24,24),(0x72132e0ab0c6186b37fe4,24,39),(0xeab1f3472ff6345e666,24,42),(0x27902e5df976feb9fbb30c,24,44),(0x64bd64345f51ef4d5eea90,24,55),(0xe7caf8f669800bd01ff82,24,59),(0x72f579747c13caad3ff9f4,25,54),(0x2440c6da23546e7bb8b610,25,61),(0xf628bbf40bbe77c3227a2,25,62),(0x2d0482937c1098394529b4,26,59),(0x93b187a75536b9e8a14350,27,45),(0x1d958ae037bd18409f4e9c,28,44),(0x6a3d67556e1f2b7c9b5caa,28,52),(0x732cd3dd18cef27d7e60a,29,52),(0xc2ef561602536ceb8fa3aa,29,60),(0x29d62a025af72ebfd5c74,30,39),(0x6a46433a45f600292a95c,30,48),(0x15eece83e922abb6685744,31,31),(0x3a89e0a463c49b57726190,31,32),(0x168f4142377b4c8978878a,31,57),(0x559c54fb638c2db78e5e4c,32,56),(0x7b45d6b314b2bc708f9136,33,54),(0x619e1f91d6d2e0031a46c0,33,60),(0x7769099e64deb492b178e,34,38),(0x11562527b0e65f65d59d2c,34,39),(0x172b52703fcdfc8ac0f352,34,40),(0x2765a527e7d16116a15c4,34,42),(0x5abc3c8164c79cfba6394,35,39),(0x31c5d8237fa3fa35f91f0,35,40),(0x82a8a9eb046e5489576be,36,38),(0xa551c62dd627f06bc6dd2,38,48),(0x62dbe3b091d95c3556458,38,50),(0x42cca5d2361ae3dd7a67c,38,54),(0xdc0e9152167bed52b6490,38,59),(0x8e263a981624e2d8efbd2,38,60),(0x11137852f815623a5e2d4,39,39),(0x483627c943ae91ca3de24,39,44),(0x5ce843f1edd0044480044,39,50),(0xa0dbca271917cb86e29,39,56),(0x23b9e25cfe4b2d0255bce9,39,61),(0xe9c3390ea454fa95f1bed,39,62),(0x3815b80cc1cbd9e5c81b3,40,51),(0x43e64aeea9066e3a8a082,40,54),(0x72bb00a03419d72c41107,40,57),(0x682b2ab00d0265ee9a6f1,40,61),(0x35789c027b01bdcd578e7,41,50),(0xa9d706ecf9cd044527b1b,41,52),(0x3d0a19eb047242c93ec0f,41,55),(0xcac2d6961bd25f70b9952,41,59),(0xbc6605f5a1e7ac82769fe,41,60),(0x270c26088eb98e23d9c64,42,45),(0x186e23c5c336a5239e6c22,42,61),(0x398a0535f8816a765fcd33,46,54),(0xcd1fb97254c6f4583e83b2,53,54)]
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
theorem conclusion : AffineWireTree.Solves t12361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12361

namespace W113Vega13.C00.N12362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1711416a613c30ec4e707c68,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0x58abd29d6192ab1f1d4d1cb4,0x121001010011,[.raw 2 0x377ddf5 10 0x13302013e0132012b06]⟩,⟨2,0x54377d372facce5ab5acfdc8,0x110101010002,[.raw 2 0x35dddff 10 0x1390224040131020304]⟩,⟨2,0x2a0fe652de6da30d9db86e44,0x1021001010011,[.raw 2 0x1f7ddf5 23 0x1e3d05361432052e0f2b02130210040e020d2313013e02]⟩,⟨2,0x542dc6f6a437803eb2343b40,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd05bc3155cf6443f032b488,0x1000200111100,[.raw 2 0x1fff55f 10 0x13202013e013a012b06]⟩,⟨2,0x17cf4d11e2dee36d0c49a14c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x442f9b5b0434c4d9e4ed05f0,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13202053c1439053305310530192d0127041b061a02182815]⟩,⟨2,0x71117958791b683e55d6e6a8,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13c0132012b022308013e020104]⟩,⟨2,0x43a9d50da71d2fd55f4128e8,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13a0132012b022308013e02]⟩,⟨2,0x1cfb58d98fa745732f31847c,0x110110201100,[.raw 2 0x35d7f5f 12 0x13e02013a0132012b022308]⟩,⟨2,0x132de004b8a3b850f6b90010,0x110110201110,[.raw 2 0x35d7f57 14 0x13e020104013c0132012b022308]⟩,⟨2,0x8318ec13fccf0d8bb327920,0x111211000011,[.raw 2 0x3575ff5 10 0x13e013a012b06013202]⟩,⟨2,0x1c51f577b864241e5cff4f38,0x101201010001,[.raw 2 0x377ddfd 25 0x13c02053e053d1e342332052b01290a2402190e1410104b15]⟩,⟨2,0x160ca5d7e90d8b59669c8aec,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x237c43be0e10b1ad56238870,0x110110001112,[.raw 2 0x35d7f57 14 0x130020b04013c0132012b022308]⟩,⟨2,0x4a25152e7880f32dcd2dd800,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12362.length) := [(0x10e2374a9c29440de538c2c0,13,52),(0xe8f3a99f09c87aa7c98292ac,13,54),(0x4660550c73f1606f328d7ce0,14,45),(0xe555cc56ac131cd61246f758,14,49),(0x60851868cfe067dee9c967b4,14,52),(0x1e79b9828ebe98b9588da786,15,54),(0x9a3dd1228a79f6f073d36d70,16,16),(0x3f4256bd46b7befd74e5cd64,16,46),(0x37834e342d38e19cff80bd8c,16,62),(0x98586626ad10d57fb3f4f7d8,18,35),(0xebbbce7d2bc6a932650f4534,18,50),(0x44712a33551cb35350cb8fd2,18,54),(0x29ef28620e5ca016745c32ec,19,50),(0x22f166da0d082264c7e6d3dc,19,54),(0x1e7d4ec618601b55ec1ee4bc,19,57),(0xabcc0f83ce323b34dc06d06c,19,60),(0x8b993866f339a9a418b98c44,19,61),(0x109a663961a651f4844bdb98,21,52),(0xdd52d4cf03527285650967bc,21,53),(0x4d7a950bde84baf237a58be6,21,54),(0x2cce767dcd67c3c6217c9078,22,35),(0xffdf6103e5258e1444bedbc,22,53),(0x1db3d7608a387320a60db0c8,22,61),(0x3d035a9c6227357e296d9280,23,35),(0x7c689f767b9274191ca477a4,23,60),(0x133ba1e16f48372b51ae47054,23,61),(0xc0d2076f8393266c4241a00,24,25),(0x462b0730b7dc4dee78932f0,24,30),(0x245f2eb09dd2eab95175190,24,39),(0x3dcc2f93382978f1e03f29c8,24,56),(0x4e03af55aa02bf5665fc2f50,25,25),(0x8e48b23651cca4087bc79eac,25,52),(0x588826143537b1d2e0bb09f8,25,59),(0x58b339f801f0fd6feb2518e8,25,61),(0x6ffa71ce14279846428382d4,26,53),(0x1522d0e19712ca5d540afc84,26,54),(0x6d70e5147f8e9632ade445d8,27,52),(0x39e1dcc84b53dd02511c4a04,27,61),(0x11c95c6cf68abe385e0b9d78,28,53),(0x15892bb7efbca1d5b9edac10,29,60),(0x52bb2a7b2ba6e1f93bfdc7fc,29,61),(0x1e43ab98187d857044319a28,31,32),(0x32dadb74f5c5fd32cd2d99cc,31,57),(0x54684a70c279d299d98b25f0,31,61),(0x14b815b5319c35c468b88e,32,54),(0xa4b8d90151b107773b4663c,32,60),(0x57dcfef88446f6946b71ccb0,33,53),(0x134c7ff42cb6d607431205084,33,60),(0x34a82fdceef060890b6f2350,34,39),(0x4a1ab2963c45ce516049890,35,40),(0x956be98a0656494d2cf4094,35,42),(0xb591da61c6ee8198d29c7cc,38,48),(0xa296c82ab603d5712a276e4,38,52),(0x16a740bd7b0e96b4c53593e,38,54),(0x101f7d3f4e5a4ac790eb600e,38,60),(0x10e6ae9581bb8f0cf84a428,39,39),(0x76e6be18c51530ec95efa1c,39,44),(0xd3acb084ac816d884c924fc,39,45),(0xc6c48effbe19d352a2bda0a,39,58),(0x5c598210df9ea311dcff9a8,39,60),(0x2b2e785772089bcfb34d31aa,39,61),(0x7a43be97f838ad8ec869a9c,40,46),(0x14953616c51f7263a940ee30,40,52),(0x413c8663f5e7911c66d382f,40,54),(0x94238373bb2e7878121b6a2,40,59),(0x159d20584d633f02808f030c,41,50),(0xde235a2708cddfc016dd7b0,41,57),(0x15ce2f56c38af508654f7c32,41,60),(0xdb23c94b2f1629fdb47d5c,42,52),(0x12679c0c13f097a1f83fdd44,42,61),(0x5d026b20c3d7d05754b60f00,44,55),(0x795ef48482199698157c2005,46,54),(0x1722e6ba1c5162233f12db4e2,53,53),(0xedfad4badac3f0c3fc0a3b1a,53,61),(0xc80fba7a7f9f2f832d70b71c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12362

namespace W113Vega13.C00.N12364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x13117cbe5d5c6d7f191f603e,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0x3721cc06a1055fb94c8fdcc,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0xaa449e7bfee4bf1b20a85ce,0x121001010001,[.raw 2 0x377ddfd 19 0x1390205320530052b02200219021404100f0f]⟩,⟨2,0x34378b3c94ff09041e6db9e,0x1001210101110,[.raw 2 0x1f77757 10 0x1370201040139022404]⟩,⟨2,0x22832c0175c797d70d46b4,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x269d13a7c77c56d934d5030,0x1021011010001,[.raw 2 0x1f75dfd 27 0xf3b14390a34053205300a2e0a2c1e2b0618020f020d2317013e02]⟩,⟨2,0x1144984e349edbb2fe74bd72,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d0133012b06]⟩,⟨2,0x834b0629b5ed06e911ffa30,0x1000200111100,[.raw 2 0x1fff55f 12 0x13202013e013c012b020708]⟩,⟨2,0x4dc1cf1951f9c3981833f9c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13202053c1439053305310530192d0127041b061a02182815]⟩,⟨2,0x133b34c770f088e0ee641f0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x66a23f84d25398b89786a66,0x110110201110,[.raw 2 0x35d7f57 14 0x13e020704013c0132012b022308]⟩,⟨2,0xd04032e4590788b870f5728,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13b02413e053c053932340532052e0a2c052b02270e2004190e130212641b]⟩,⟨2,0x7128829309f97c616b70f5c,0x1001010110002,[.raw 2 0x1f775ff 31 0x13b02503e413c0f360f3541342d320f2e1e2b012a0a2404210a1f080e691b]⟩,⟨2,0x13204522c504bfd070b437ea,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13c0132012b022308013e020704]⟩,⟨2,0x24cb1d532f5f57b8de9fac8,0x1000100211100,[.raw 2 0x1fdfd5f 14 0x13202013e013b0138012d012b0a]⟩,⟨2,0xb5c0a83bb97d5305999fc3a,0x110101001112,[.raw 2 0x35ddf57 31 0x503e413c0f360f3541342d320f2e1e2b012a0a2404210a1f080e691b013b02]⟩,⟨2,0x6868fa7b7ffbe1839e7a0,0x1001010101112,[.raw 2 0x1f77757 19 0x13e013b0137013501340131020d0139022404]⟩,⟨2,0x245b53cba6c8ea989564bf0,0x100102111100,[.raw 2 0x37df55f 23 0x13e023d01390338013503340232042c02040713012b02]⟩,⟨2,0x3adb1800b5ecf3cb94eb990,0x101101010002,[.raw 2 0x375ddff 29 0x13c020a3e0a3b05360a340a32052e0a2d052b0a240219061602101919]⟩,⟨2,0xa29981df2ce4d744762db22,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x379fcc5b2689bd3bf28ee,0x101101211000,[.raw 2 0x375dd7f 14 0x13802013e013b0132012d012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12364.length) := [(0xbbf24492fda027504e65d9e,1,39),(0x664f87d2a1c493bd8567e6a,13,53),(0x4230e64dc56fd2ec33568d70,13,54),(0x180c8d2996d9a66f8bfef5f0,13,62),(0x1593e8387e2d26b78d42fc8,14,14),(0x99b85688fb4f5148a6eef40,14,43),(0x1682e4ec11572179acb7ddfa,14,45),(0x854c3068c908ae5f7063942,14,49),(0x10dde8532f5389099734bf6c,14,52),(0x126490749d31c21a66fd62c6,14,53),(0xc85f675b3e353f134350124,15,53),(0x251f62a9e3a9d0d34dfa70ce,15,61),(0x38048f4728145b89a29e5cba,15,62),(0x95fff590d8390088bb500,16,39),(0x544f1d686b59c4748f5da50,18,46),(0x48b6a08a69abd812511c5c70,18,50),(0x2d2dce6c8e28a5e683d072d8,18,57),(0x2c1f53c06e5a8cd40c2c9ee,20,52),(0x6e4d818745c315bfd9a9430,21,53),(0x7638daf68384e49a965c2e4,21,61),(0x2c200827e753a8cf7e061b4,22,52),(0x1df43987ae532d4e7f5d8ca,22,53),(0x5c936e5ddb8463a99d6a8ee,22,54),(0xccc1734a5d1e7c8572f0bea,22,57),(0x378db18c8a767817d1369b0,22,61),(0x1105905667a6e7dc61af0e02,23,50),(0x302c5be9495fed67a092215c,23,57),(0x183b496831bb8c73538270fe,23,60),(0x448107d950403aa6e2cc048,24,39),(0x14de4817e5428389cf8640a,24,50),(0x67886feb0eeb9431632e0a4,24,61),(0x10c7dd4f161e66b03e44d9f8,25,25),(0xd6094d1b4b3c24931ade4ee,25,46),(0x1c8830dc7ff0220dd5ca216,25,57),(0x1c564af0cde4563909b24262,25,59),(0xff77b96d5b37b4ec7d0b176,26,54),(0xcb3f0a66e7cac6c7c3ff50c,27,52),(0x297401f782c5d70c2ed43e6,28,46),(0xd78b2e5c4fc48e9916fca40,28,60),(0x63db2138a7f1fb78c11e74,29,29),(0xaae0978b5829ca1832e9134,29,30),(0x319c8876560657b2ba90676,29,56),(0x16317a18d009073dc9d2d2b6,29,58),(0xd277fac2cef3dc1aea2eb0,30,39),(0x149ec4c07ed4a2207e1b54,30,46),(0x13c86402882494a44ba1a22,31,48),(0xb897ed7dd24fc0d6d04ae52,32,48),(0x4f9c722a1d8bea9217aa1d4,32,50),(0x79545d19dba19690931c99a,32,53),(0xb8f0ea935a3222666dd80c2,32,60),(0x1b0fdbcbd525b6a7684ee358,33,53),(0x79c3fa1926fa807b778ce20,33,60),(0x7d801e2bb77a5497d18bf60,35,39),(0x3686fd8b68049fbf088dd46,35,41),(0x7195d9f39c54046d1092abc,38,43),(0x459598ddf9a340b03c40323,38,60),(0x6e50fed0eb7eb31f73c2b2,38,61),(0x5413ec2cc08e91488932ac7,38,62),(0xeaccd2f62a865a24de39c,39,39),(0x117ac392576d84eb721e9ae,39,52),(0x32a3930c74a70f3ff75e2ef,39,62),(0x1adaf7bd497916406f4e8d5,40,43),(0xb44706daf0c0a46bef6be7,40,46),(0x1b3121eede8bf24ff886581,40,50),(0x6d247d62af724bf9fe02049,40,52),(0xb3a61c72deaba05d3ff252,40,54),(0x404bf93d89a09a0422da801,40,59),(0x30d649a01e943f6b5c38f9,41,60),(0x51d2b85485453c2a056669,42,52),(0x4659c13caa86fd971fe24ae,42,57),(0x31e9e2e8d47253c2e7ee38c0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12364

namespace W113Vega13.C00.N12366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9f073518e857570e6e74,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0x47774bbf281bfdc7c504,0x101201010001,[.raw 2 0x377ddfd 19 0x13c0205320530052b02200219021404100f0f]⟩,⟨2,0x474c37c5bd6f33ae4a8,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x13ecc4e1d4b2745b4330,0x1020110101110,[.raw 2 0x1fd7757 19 0x5320530052b02200219021404100f0f013902]⟩,⟨2,0x22fae762892395c0283c,0x2000100111100,[.raw 2 0x3fdf55f 23 0x13202053f0f3d0a390535192b0a23041d0410020e1e13]⟩,⟨2,0x758e674be20b2241d18,0x1000200111100,[.raw 2 0x1fff55f 23 0x13202193f323c19393230192b0229032732220a1f6413]⟩,⟨2,0x2ead1fa0cf8899b98ac0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053f193905310530142d0127061b061a0a022d13]⟩,⟨2,0x17c08b0b827910680eec,0x1000100121100,[.raw 2 0x1fdf75f 23 0x132020a3f0a3905330530021e02190214020f020d1413]⟩,⟨2,0x25ba770903335d98a178,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139022404]⟩,⟨2,0x667b227d5d5d78f5ed04,0x1001001110002,[.raw 2 0x1f7d5ff 16 0x13c0132012b022308013d0133013006]⟩,⟨2,0x7c98de3d4deb6f990f8,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12366.length) := [(0x63c7e784b8b61c75565c,13,61),(0x49532238a4b7fcf8df18,14,52),(0x48c21e54731965066fc,14,53),(0xd5e95a35adada32fa50,15,53),(0x93deb5dbd487fed24bc8,15,61),(0x15990bc22269eaf80a78,16,46),(0xe0ed98a17691bdefd28c,16,53),(0x6f539fdc247684971400,18,50),(0x58d818d09616d8fe8eb4,19,63),(0xc3b5e00847de42f5698,21,35),(0x17390c3ba984d3ad67d80,22,35),(0x6f3d63f2afe67d4a718c,23,63),(0x11eaa99045453385c2a0,24,25),(0xf54d93623087c671d1a,24,39),(0x4ea72a3ac6e797c2351c,24,52),(0x17baec0917dd261cee94,24,53),(0xa2de2a44efec3ff24cb4,24,56),(0x1f5cb293da16c3c483f0,24,60),(0x606d247e7b1b614e5f8,24,62),(0x1b39da5d71971bf86e88,24,63),(0x3ed32749d8e0d9e212c,25,39),(0x6b9bf6c661a29a4a07dc,25,46),(0x16daae0379242e51a6d14,25,50),(0x1a79119a1e5a3ad5d4cc,25,56),(0xf1ad17e466f4793966cc,25,57),(0x17530337e6eb9b9d84624,25,63),(0xfebffe569e4b89faee0c,26,50),(0x1f36ccd7ab7724dbe5ac,26,53),(0x2098d5a073665f600dd4,26,63),(0xe0a328ed87cfbe46518,27,60),(0x1ce731a0c5fe0d76c58,29,60),(0x40f75059b1ac529d3180,30,50),(0x5ce178274342088bfef0,31,52),(0x42608d5428dfb1a169ac,31,63),(0xa9e6e06577908f7f6f70,32,60),(0x3590940489fdb9f33064,33,52),(0x968ec938ee631f263908,33,61),(0xd00c8951be5eaceee9f0,34,62),(0xac23637ffd9bcc3c1a,35,39),(0x2ac3ef012b8d2622e330,35,40),(0x98bff4c1044b2c0de0,35,41),(0x17aea5951be4f5e11414,35,42),(0x651c535179dc5b8a3c20,36,46),(0x67655a7f4a3f87b3378a0,36,57),(0xdb12609a92013d63e8,39,39),(0x13eb5dc249e8718cd8,39,46),(0x1a8fff8911f7a17109f2,39,51),(0xe4c5de0e6a34b6bf61b,39,52),(0x618976146f58e081448,39,56),(0xd49dde4c6739d57e13f,39,57),(0x8da3d82748edd1b00e3,39,62),(0x5f7ce8b6292d9349c27,39,63),(0x1e686af2043861514d92c,43,57),(0x5f79a9577ac780e6914,44,61),(0x11a894d7468a13e8913aa,45,53),(0x98dceb27e43e2fdce5a8,45,54),(0x9e5e99f383d1f33d164c,45,61),(0x25a657f2e36fe7d533d02,46,48),(0xb0101d6ff5e4f81c811e,46,54),(0x59063ffeede187b20314,46,56),(0x45c41d7611d4ca39fa3c,48,52),(0x221a46a1ea8fd534f10ec,48,60),(0x188dc8c2716d9787aaf9e,48,62),(0x127f7b7365b7dd338cb5a,48,63),(0x12613329f8f1d5154d3e6,49,57),(0x16700de142eeb5cf76d32,50,53),(0x123dfc6d7a844165a3354,50,56),(0xb6aa49dd9ce0916c3350,50,61),(0x6ce3aa148d588f5bd72a,52,52),(0x397801ff29d1399c6f760,52,57),(0x5418082cbcdaa234ccf6,53,53),(0x1d9c0fe33e68a4ca8da46,53,57),(0x10015206545f435808d0a,53,63),(0x4282e6b5435d0918e4160,54,57),(0x164b54f6cd3948855bc80,54,62),(0x262d8da56d6f1af45286,55,62),(0x619627bdde3a442ba9a0,56,56),(0x4ac6506887fcaad467ca,57,58),(0x5c6f85f07290578e8b166,57,60),(0x5e749e7b7a3f09b5cd86,58,63),(0x11d4dca46de8ad9c6326,61,62)]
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
theorem conclusion : AffineWireTree.Solves t12366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12366

namespace W113Vega13.C00.N12367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xf1673613c779f8cbbf0bb4,0x110201010001,[.raw 2 0x35fddfd 10 0x1390224040137020104]⟩,⟨2,0x73ac5382a93fc14fb03e9e,0x121001010011,[.raw 2 0x377ddf5 21 0x133020f3f0a3e053b05390530041e021804101411]⟩,⟨2,0x1be8d0b25510d37fc8697e,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053a193905310530192d0127041b061a02182813]⟩,⟨2,0x1f029b1d0fbe399ff9af80,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xd3cf12e20ebafd5da3bd82,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d0133012b06]⟩,⟨2,0x276eb8918dbb7de5949706,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x33fa667c6d73b128e1224e,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139022404]⟩,⟨2,0x7ab5a4ee52f9ce0788f30c,0x1001010110002,[.raw 2 0x1f775ff 17 0x13b02023f013a013801350130022d020d]⟩,⟨2,0x3cb43346978f2de5746cfc,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13b02013f0138012d020108]⟩,⟨2,0x1301bae04c424178a59022,0x110101001112,[.raw 2 0x35ddf57 17 0x23f013a013801350130022d020d013b02]⟩,⟨2,0x90b58fe6e9a9b963f017ee,0x1001010210011,[.raw 2 0x1f77df5 12 0x13b020104013f0138012d06]⟩,⟨2,0x3d3610831489e0ad7ce362,0x1001012010011,[.raw 2 0x1f77df5 12 0x13e020104013f0138012d06]⟩,⟨2,0x40e73283219a8ef7515d72,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133022404]⟩,⟨2,0x3bcda891a5f81f8ce32410,0x110101001102,[.raw 2 0x35ddf5f 25 0x33f013d023c01390138013501340130022d0313013b020104]⟩,⟨2,0x315bf104aba58530fbc280,0x110101201100,[.raw 2 0x35ddf5f 12 0x13f0138012d06013b020104]⟩,⟨2,0x1e510874ffdcc2400d6da0,0x110101201110,[.raw 2 0x35ddf57 12 0x13f0138012d020108013b02]⟩,⟨2,0x460692a218c55d779acf2,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,0x8c1feae07cbe8259952106,0x1020110101100,[.raw 2 0x1fd775f 21 0xf3f0a3e053b05390530041e021804101411013302]⟩,⟨2,0x300d3672c983a8a65a3c50,0x2001011010001,[.raw 2 0x3f75dfd 12 0x13e02013f013d0133020108]⟩,⟨2,0x2476e25d01b1a111080ff8,0x110101000102,[.raw 2 0x35ddfdf 14 0x13f013c012d06013b0203020106]⟩,⟨2,0x366576e9b3a8c0af13c8c4,0x101201010001,[.raw 2 0x377ddfd 23 0x13c02053f05320a30052e052d02200619061406101e13]⟩,⟨2,0xee4845837d96630f90b24,0x101201010011,[.raw 2 0x377ddf5 21 0x13a020f3f0a3e053b05390530041e021804101411]⟩,⟨2,0xb57edfd0c663c4d962306,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x52bc6eb2d056b6fd2a4de,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0xf6333ffcaffcb4eac18e2,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0xb76341e3cf691abcd7488,0x111011200011,[.raw 2 0x3575ff5 12 0x138012d012b022208013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12367.length) := [(0x6dfc7db154b8bb5c333c18,1,39),(0x193ba2eb48bda9a06e9506,13,39),(0x1615f289fbcd9e07d6eaa86,13,43),(0x2a9cf6bb1d8aa08db20f7a6,13,54),(0x1235b0809fdd3869b18bd0,13,63),(0x175e347e8da5a6f01b9a8b8,14,45),(0x3736fe2e80c038cbe0d528,14,49),(0x14d5fa4e8d5bb4f769067b6,14,52),(0x712030561da45c6b270280,14,53),(0x47e60b50e9ba8a90c7d7b2,15,52),(0x1132e0851a38e42fc3f69cc,15,53),(0xd8cf8f77b8554b50f03eea,15,54),(0x191f3be89f77d25ed11c310,15,60),(0x2e95e668730f39aaa360136,15,61),(0x292059fb5cd8e8fd486f9f2,15,63),(0xd8ca1fc0372d86b4ac838,16,39),(0x1d841be25fefddd597a354,16,44),(0x1447f8211700b86e90742c2,16,45),(0x1d31cb03ce93d2b72072fae,16,52),(0x59fb1dfec3dbfce8975c1a,19,50),(0x24123fa46a018fc419597c,24,25),(0x18c185381d2c46f3737844,24,35),(0x3a193ea50c41cb6bbb25a0,24,39),(0x622317ead5290f5e193c66,25,54),(0x53be584a8134eb918aec8c,25,59),(0xca3ae378152988008aa002,25,61),(0x120e253461cff022a2503ce,25,62),(0x8bbeff31609964fd1607d8,26,49),(0x1ce75f1b06bd568a5b29ae4,26,54),(0x10d32b7db64719f910d87f4,26,60),(0x26dad058660a01cfbbb816,26,63),(0x3d344a761bce564f7a5082,27,48),(0x41c49430c4625a69f8d3a0,28,60),(0x67faa3453b88cda86c04,29,29),(0x22d3651bd5f05dfb0d1e7fa,29,60),(0x20a70c20e426d23ac3b98,30,39),(0x52094615607454606fed44,30,46),(0x379704d78c87905a3e1d64,30,61),(0x40818790b5c82735a96c30,31,52),(0x1c94724ebd49a69909459c2,31,57),(0x7ccbad4652a2a1f8bd648,32,39),(0xbbc28ec265fa69bb038162,32,48),(0x4e67c05113588524b54ed8,32,53),(0x194514500b6a1b5c27b1310,32,58),(0x43aeb4913997fb0d7bbd46,32,61),(0xde982413d13a6a91330020,32,63),(0x16146662e943e77ce690a9a,33,53),(0x13b7d5e191f7b515f15b554,33,60),(0x6b186f67ec998d9384a40c,33,63),(0xacf965abd6bb92c53e214e,35,38),(0x33535d96a9e28f8fd9d728,35,39),(0x34bd204213d5f7cf4ae340,35,40),(0x6536fa5e4fc1e022589360,35,41),(0x2894ea6db258be253f45e0,38,52),(0xa14a81d76a948b408812,38,53),(0x70ba5733cee948da352eb,38,58),(0x89c606a9d3b99bf70953aa,38,60),(0x59cba87d768be51d790df6,38,63),(0x292d60f5854680e8b21a5,39,39),(0x3f492a35b457af58f1675,39,46),(0xf93731f768db3bf50eadb,39,51),(0x2e1abedaeb73d2668bf3f6,40,52),(0xb61e9bb8f6ca86c75e63a,40,60),(0x13adfb646a4d594d5e1521,41,60),(0x1ac91c537df8c46ca34fe77,54,62)]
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
theorem conclusion : AffineWireTree.Solves t12367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12367

namespace W113Vega13.C00.N12371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8f6bee971ca7d2b42eed8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xbf9a18dd5a68cb2c76772,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd000f0ab6d40b8615e12,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x12709f5cd2c56e5396ab58,0x1001010120001,[.raw 2 0x1f777fd 25 0x13b020f3c463a05350f341432052e0a2c03271221261d4b15]⟩,⟨2,0xacad0bb02d99be02966de,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0xea05a939c0e2e31706c4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x29366a7d6248b33df02ca,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x28fe8dbde262179fa64,0x1010010001211,[.raw 2 0x1df7f75 14 0x13c0132012b0601370133012c06]⟩,⟨2,0xd6dfbf73a6b065a30239c,0x1010010002111,[.raw 2 0x1df7fd5 10 0x13c0132012b06013802]⟩,⟨2,0x27f5d5610b4fd10048dd4,0x110010001112,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x3efe5652a8fd6f2915e58,0x111001010021,[.raw 2 0x357ddfd 6 0x13302013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12371.length) := [(0xd9c76ea72506ce4a3f7ea,9,39),(0x46517fcb5d10006fee8bd4,13,35),(0x12834288b1070ab489c7c2,13,43),(0x490d559aa365719347ae6,13,54),(0x1034838df5b1a2da8008,14,39),(0x754d59fd261eb990d4dfc,14,43),(0xd50920b2e26b4089acb74,14,53),(0xbddcc8ca958b5fa521012,14,54),(0x11581e978e76c42744b532,14,57),(0x708568b02386a6ef211fc,14,60),(0x14e1377bd59404099aa554,16,35),(0x109b179ac6579dc0f24e44,16,57),(0x51aaaa73f4955d50332be,18,46),(0x64f5df787944f622ba232,19,43),(0x2810229f8c0f168bce2fc,20,36),(0xd0e043aac6f0b4d317626,22,57),(0x6212880e9c625a46f9aec,23,34),(0x415d2fbbb00156dc692b34,24,35),(0x1fd36e284ea561c71f0e54,25,43),(0xc67606ca4372c1b2f9898,25,50),(0x59932e0f3d3d0fc04097e,26,43),(0x546f64d71f0de6f4a4e68,27,43),(0xbd03d529080eae946bf44,29,29),(0x97c0ca6db7e4970b0ae7c,29,35),(0xb8ce70022696738470c2,29,39),(0x336838beda41923e3edc,29,42),(0x4bc7ee4de6ee4d735c83da,29,50),(0x252f89a88abb14fc2d6c7e,29,54),(0x20ee18bc7bb327b466a1a4,30,34),(0x76c4dad58871bc861e0e0,30,35),(0x5931120bb6c4de7df3866,30,50),(0x1a7084e5f20fb817783536,31,43),(0x30e790ae8b3d86407efc,32,39),(0x2444bc52d5f971d45558c4,33,50),(0x14f6421a81e7d67183e33e,34,48),(0x4c980c4f0ff813b66d7880,34,52),(0x188dfb53c80aafee04a2c,35,38),(0x5d1b9577b915d73cc2f20,35,39),(0x9cd6a561774d2d7404804,35,44),(0x51eab64744536c747a1504,35,46),(0x929e09a495a7eac4b3d96a,36,56),(0x9083c782345ed3b504b09e,36,58),(0xabe5f8f165da4b899fb5,39,43),(0x45e93cfa31e61556cc409,39,44),(0x5e25325c655d5d4aaadee,39,50),(0x42604a0345bf47c2606cc,39,52),(0x1387af1da2a1247670a53,39,54),(0xb363c7f402ee37ddfde1,39,55),(0x1fb0a4538255f7b51c41a,40,48),(0x1684007b5f8e6c4c63422,40,55),(0xf5ee6b5768bf70e75d98,40,56),(0x218928c5fdb994cd1a696,42,57),(0x40b6a81f8a0b76342faf9,42,60),(0x122a115e4834f0cc297de6,43,44),(0x198c4b135832984a954be9,43,53),(0x205e96561e02f030adf64f,43,60),(0x21a2c96b775d5d1de9e4c,46,49),(0x1881b7d94ce2e5741c7ad7,46,52),(0x21dfe7dbc007d73c101800,46,54),(0xae151dfa4cc29b20d74ff,46,55),(0x21de8a1a81e02e293aad28,46,56),(0x3844dfc119caeb7ae66005,47,58),(0x417c552922a1c79525a47e,48,48),(0xb7f22b1f5a99843041459,48,55),(0x662b48885b5171c24329a,49,60),(0x2d1d7eac12f91933e74c44,50,53),(0x6d0644a77cd7b4bd219c1c,50,57),(0x1d9c1699abebc068e9fe42,52,58),(0x21a2c96b775d5d1de9e4c,53,53),(0x20e515cf8185b25e8b463,53,54),(0x4668302bf6d3d9923ab2c2,53,60),(0x17e387835ffcf939285cb3,54,57),(0x72d538f4d5784081b824bb,54,58),(0x8eb877a646edda863a845,54,60),(0x1a31741cf0560c9d4924ac,55,55),(0x504e5c0f6ecddec0b10ea5,55,56),(0xe71452c5dc5ad4e24aa49,55,58),(0xf976836e159f7913949c3,55,59),(0x21d264ec7b07df04bb2e24,56,59),(0x3243ebcdd9065e8d25c8e9,57,59),(0x3f27b9ec9744165d00640d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12371

namespace W113Vega13.C00.N12373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb720ec067a56bbe725d3e,0x1001010101120,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x86498307fbcbb5be70710,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x19cd2adf92260c183d6d0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x8cb6d2a1f1634404aaaa,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x4aabaddecd328380ad44,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e3a193201290a240a1f0c183c0d013302]⟩,⟨2,0xc837d555a00bd355335cc,0x1001010120001,[.raw 2 0x1f777fd 23 0x13b020f3d053a05300a2e052d052c02210220061d0f13]⟩,⟨2,0x9ee3585ae88c79211e38,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0x196f03fedbfd545b19d7a,0x101102111000,[.raw 2 0x375f57f 10 0x138020132012d012b06]⟩,⟨2,0x195eeba58296be77be368,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133013206012d02]⟩,⟨2,0x4ecc44b7ecde51fafb44e,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13d023c01380134012f012e030d012d02]⟩,⟨2,0xe0e97c1d1d045155d29c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0x798c2ee120d044851f06,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013802]⟩,⟨2,0x106d85adfdf3fa846c9e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x22fa4a60ae092ad60462,0x101101211000,[.raw 2 0x375dd7f 12 0x138020132012d012b022208]⟩,⟨2,0x5b16ead1588628b555ef2,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013d02]⟩,⟨2,0x104e1b8814872eed4c19e,0x111001010021,[.raw 2 0x357ddfd 6 0x13302013902]⟩,⟨2,0x6489a3700b9d0ff67b56,0x1101001110002,[.raw 2 0x177d5ff 10 0x13c0136012d06013002]⟩,⟨2,0x2c6b64dbb92ac9ad0da9c,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x16cea9fead4978126392,0x110010021111,[.raw 2 0x35f7f55 12 0x13a01330130020b08013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12373.length) := [(0xb59dcfeef0f5c10e1483e,13,43),(0x11e9ae6ce9c1a0bc56603e,13,54),(0x51ee8ac5e5ed533423f3c,14,43),(0x11b6410fbf3a5dcaa010ec,14,45),(0x1c32849a93c975a7d0498,16,29),(0x12a563109470c4e6098158,17,35),(0x198c706bfe742b3480d00a,18,58),(0x12f4f8698c72b59da6688,19,29),(0x7bacd827c66c8b4afec0a,19,46),(0x17bdbc964b67990cb95e44,20,35),(0xa7d044948aabbc0b93176,22,46),(0x20f9ba4e70821ec43c336,22,54),(0x1e6369cb99f3bbde40ad6,22,58),(0x79959268155fbc2bd203a,22,61),(0x1b061bfae7e3c88643c66c,24,34),(0x25bfcde393251af3c4f5c4,24,35),(0x2afbf4a8685ed2b1a61788,24,36),(0x124db9b3d252ed9accc98,24,59),(0x93071985020235ce10b44,25,58),(0x8d61f1e8596c74177df6c,25,59),(0xa472e3c563414d087f03e,25,61),(0x918d6cba01c00701bc434,26,35),(0xc5038dad85385169bc26,26,43),(0x37fc66cbda98773eaadea,26,54),(0x12021c244494c4a26177b0,27,36),(0x2bd9fc73c2417cea548cc,29,29),(0x73836ae868fd8d09270a,29,41),(0x13bcb8b77140076faadca,29,42),(0xd9826de26b23033d3f932,29,44),(0xd3ffebbff74e4ccc90ae,29,46),(0x245ad06709a0309721129a,29,60),(0xb5a7815652738c7613e68,30,55),(0x3d49a9ecc0a7dff3b02a8,31,48),(0x8640c3cb23c223647c86,32,39),(0x6119067399fd09d8027fc,32,46),(0x6fc33b37990bfccbc1a62,32,54),(0x1abdf13360663638d60ba,32,60),(0x26df70cca1054c6154878c,33,36),(0xd5cf1ab60ea31f9fcbb4c,33,46),(0x7a0c21636f74e8ad8787c,33,54),(0x2d8f1ce06e1308b85a22,34,41),(0xdf5f5a469853b1f3e832,35,38),(0x7f35fbacdfd2b1c5e6afa,35,39),(0x67e3822f17b8c1d874f6,35,53),(0x57c1245f5410519c65844,36,38),(0x13b6668cf21da922422f5,38,43),(0x4d0da2e17f5b44428a53,38,54),(0x7b66f19bb39eacfdf1c,39,39),(0xe368bcff4581f62c3ad7,39,43),(0x29844adb870d4dbf89c9,39,46),(0x2d5310332044ce3d993bb,39,50),(0x8e6f70ac52d51b903973,39,52),(0x2ae7fe0e42ce616ea0ee2,39,54),(0x1eb452c0bc517d180221d,39,55),(0x121062c3043450f07fe65,39,60),(0x450216f00b0b99bfdd64,40,48),(0x1afa533bf1192a451781d,40,55),(0xa56cf7e127694593bc43,40,56),(0xd4a32cff27b51d0dfc5c,40,58),(0x2ca4724493bf43b26165e,40,59),(0xdc981ce857b61288d138,40,61),(0x3baa111bb0daf8ecb512,41,61),(0xb0a21a3b715496364a5c,42,45),(0x1e55ee28b83ba0711974a,42,58),(0x18d4c5cba9ffdd6e06292,42,61),(0x12ab12ab2540e1cab5ca97,46,51),(0xc3fbb0858de29c543c166,47,58),(0x2b11a31f02d863d833636c,50,50),(0x19e7ec31dc349b40f1e792,50,53),(0x10df26735226e0f10f86c2,51,54),(0x204f6e7a90f1f38e1c5b3,52,54),(0x9ae8daca209505a75b23a,53,54),(0x2d24feea7f588f459136a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12373

namespace W113Vega13.C00.N12374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6518f8f7500731aa74,0x1001210101110,[.raw 2 0x1f77757 10 0x1390137013306013d02]⟩,⟨2,0x5ab1e71f69371f97b8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1aac51ae73c1ad73d6c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xaebe22d6f62f559878,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e3a193201290a240a1f0c183c0d013302]⟩,⟨2,0xc2bc53676c4cd76a40,0x1001010101112,[.raw 2 0x1f77757 17 0x13901370136013401330131020d013d02]⟩,⟨2,0x78fad255003de0b62c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x15d72c491af396eb5c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0xda18bf25445bf1d5c,0x110101020001,[.raw 2 0x35ddffd 12 0x13d02013a01390137023308]⟩,⟨2,0xd9d18713ace25c3158,0x110201010001,[.raw 2 0x35fddfd 10 0x13d0201390137013306]⟩,⟨2,0xcd8013f930abedaedc,0x110101010002,[.raw 2 0x35dddff 17 0x13d02013901370136013401330131020d]⟩,⟨2,0xddc93c8396d8654ab4,0x1101000111002,[.raw 2 0x177f57f 10 0x13602013c0130012d06]⟩,⟨2,0xa7e5eb50bdbe62d110,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013802]⟩,⟨2,0x57ec28a75addb926c,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013802]⟩,⟨2,0x488d8b3ee075b68d2c,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12374.length) := [(0x590b177fb2ea06199d0,14,35),(0x1a31994659619f2021c,14,43),(0xa90be5370d2a00856c,15,57),(0x10562f5607b817982ac,16,52),(0x479ff48ea00bdd6df8,16,57),(0x338f89022d71a9d6ba,17,58),(0x38f09ffa471273457f0,18,58),(0xc91daded2a1b451bdc,21,43),(0x2c07b6385c3929efef8,22,35),(0x22448eeb8d57f672cd8,22,43),(0xe345eb7ba94e9e644c,22,54),(0x28252285b47bb770daa,23,58),(0x5dd6769d4b31db893a0,24,35),(0x4dca57c5c1bc7133e58,24,57),(0x8ee0e0b858779a8750,25,43),(0x60a41d3cd32d07e0b8,25,54),(0xb4f456f3546d2b688e,25,58),(0x2c0395d2638a7a39800,26,57),(0x2540712dfbe54b82ea2,26,58),(0x1b8beb4028023e9e8f0,29,54),(0x5504e6208354d8da03c,29,60),(0x1b18f6983ce9e78298,30,57),(0x601ae94897d11bb672,30,58),(0xd10cadf6d0fecee8b4,31,57),(0x14b5acf514eecdb5210,32,54),(0x263a4fcf9f9cef055a4,33,57),(0x6b9c216944873a2254,34,39),(0x21f0b047da39b3de40,34,40),(0x82f85e37d29a31da46c,35,43),(0xa190a6d61d236a7989c,35,47),(0xe31278a6c81e2147b18,35,50),(0xe32b170690c03ceacb8,35,54),(0x22ef98f56ac2665774,38,57),(0x4793f0005628078e6,39,39),(0x104033e591827003b4,39,44),(0x32c193363732ca780,39,48),(0x55824e7937de9350ac,39,49),(0x3f22afa0eed1c73040,39,50),(0x9d1ef2d238308c1f60,39,52),(0x1db62886bdbe9cb7ac,39,55),(0x8a3fd74415c48b5392,39,56),(0x865138ea13bd550647,39,58),(0xaa74a17f80807b3da,40,48),(0x1f58abf4ed96386036,40,54),(0x103d72a06a61aa011a,40,56),(0x44c4fee56866683c6,41,54),(0x10688cffad5b9907164,43,43),(0x1705c2ab1f3bea65c,43,49),(0x140c5aec2b8812027ec,43,51),(0x6ac2724dc010ac65f8,43,54),(0x1e463b15f28ef041b5a,45,45),(0x616bc761111e9d84ae,45,53),(0xa8065d860b323fed3a,45,57),(0xb17681cfdf0a3d83a4,46,46),(0x47fb0dd9802020b4588,46,54),(0x12f47853f6b7a1290e,46,56),(0x3158a6a5573b2958a2,46,61),(0x16727abb8d66ec0f4d4,48,55),(0x23a7901db6affaac34e,48,59),(0x5d67370397900b33482,48,61),(0x161fb6c9118729fd18e,50,50),(0x788766e5c0bfbfe0d53,50,58),(0x37f48f9c53881e9a504,51,54),(0x14234fce84a30b2cd6a6,51,57),(0x3d37f27e9bde946b4,51,60),(0x316e4962c42656b38a8,52,54),(0x6c024dd85d37c36012,52,55),(0x301ee41842684a94ba2,52,58),(0xa8f57eec1f0f67bb874,52,61),(0x2e6c09914cfbe41c144,53,53),(0x37e2c4c552882ff3ef9,53,58),(0x2adc5e1f1c90bf5e63c,56,56),(0x74c93cb0ba0a3993002,56,59),(0x9a985da7ad067848d64,56,61),(0x39dab4053084ea10299,57,58),(0x239eda72b52e5e97a26,58,58),(0x9ff95aafd7d9d85342,59,59),(0x29e33826aab019b8dc8,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12374

namespace W113Vega13.C00.N12378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c461,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x22866,0x2000100111100,[.raw 2 0x3fdf55f 15 0x13202013c01380136012d022b020b]⟩,⟨2,24600,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013d02]⟩,⟨2,52848,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13d0224022306013802]⟩,⟨2,0x2ce5c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02013802]⟩,⟨2,0x2bfb7,0x110210001110,[.raw 2 0x35f7f57 10 0x13e02012f012c012b06]⟩,⟨2,0x1abe9,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013e02]⟩,⟨2,51376,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013a0137013306]⟩,⟨2,36417,0x111001020011,[.raw 2 0x357dff5 17 0x133021e3a193201290a240a1f0c183c0d]⟩,⟨2,38404,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12378.length) := [(8230,0,0),(15663,0,1),(15447,0,2),(16251,0,3),(15651,0,4),(16241,0,5),(16053,0,6),(16220,0,7),(16371,0,8),(16106,0,9),(15936,0,10),(14935,0,11),(15588,0,12),(7807,1,1),(15216,1,2),(16594,1,3),(15510,1,4),(16318,1,5),(16382,1,6),(16415,1,7),(16340,1,8),(16227,1,9),(15801,1,10),(15652,1,11),(15499,1,12),(7316,2,2),(17230,2,3),(15298,2,4),(16768,2,5),(16792,2,6),(16829,2,7),(16788,2,8),(16573,2,9),(15673,2,10),(15292,2,11),(15227,2,12),(7268,3,3),(16518,3,4),(14974,3,5),(14990,3,6),(14961,3,7),(14922,3,8),(15221,3,9),(16119,3,10),(16590,3,11),(16607,3,12),(7786,4,4),(16334,4,5),(16356,4,6),(16349,4,7),(16348,4,8),(16217,4,9),(15773,4,10),(15548,4,11),(15575,4,12),(7647,5,5),(15294,5,6),(15247,5,7),(15278,5,8),(15419,5,9),(16061,5,10),(16276,5,11),(16357,5,12),(7633,6,6),(15211,6,7),(15204,6,8),(15387,6,9),(16017,6,10),(16502,6,11),(16391,6,12),(7620,7,7),(15235,7,8),(15390,7,9),(16044,7,10),(16327,7,11),(16368,7,12),(7629,8,8),(15449,8,9),(16083,8,10),(16132,8,11),(16375,8,12),(7753,9,9),(16014,9,10),(16259,9,11),(16244,9,12),(7923,10,10),(15711,10,11),(15778,10,12),(8198,11,11),(15651,11,12),(7780,12,12),(0x38510,25,54),(0x34931,25,58),(0x41cfd,25,59),(0x30865,25,62),(0x1d6e6,29,35),(0xb2f36,29,43),(0x2792e,29,54),(2933,29,55),(0x23831,29,57),(0xaa568,29,62),(0x63a90,32,34),(25655,32,48),(0x363bda,34,34),(0x196b6f,34,45),(0x125a74,34,48),(7912,34,58),(0x1c02cb,35,43),(0x19e3d6,35,45),(0xdf571,35,48),(0x93110,35,50),(0x17ba33,35,51),(0x14e4b6,35,53),(0xff8b8,35,60),(0x2bbab0,35,61),(0x195175,35,62),(0x3bea51,36,51),(0xbcd3d,36,58),(0x73939,36,61),(0x3bedd,36,62),(0x463af,37,50),(5087,38,50),(7189,39,54),(373,40,48),(25114,40,52),(33441,40,58),(0x113933,43,44),(0x176eb0,43,45),(0x8be13,43,49),(0x99029,43,51),(0x22d8ff,43,54),(0x1098bd,43,58),(0x1c84fe,43,61),(0x1017e0,44,50),(0x13b820,44,54),(0x5595f,45,48),(0x5961b,45,58),(0x16d770,45,59),(0x36c95,45,62),(0x174346,46,48),(0x29885,46,52),(0x7528f,46,54),(36720,46,57),(30658,48,58),(56027,48,61),(0x159833,49,62),(56161,50,51),(0xb4d4e,50,54),(0x2bc8d,50,60),(0xd574e,50,61),(0x373ce,50,62),(0x53c3e,51,54),(63901,51,59),(0x5ae5c,52,55),(0x998ee,52,61),(0x9ef12,52,62),(0x442fa,53,54),(0x11aec7,54,54),(0x195d9,54,56),(0x52b31,54,58),(0x1098d5,57,58),(0x38dc3,58,58),(0x26963,58,60),(0xcb0a0,58,62),(0x907c2,59,60),(0x6d094,61,61),(0x119b75,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77478,![2,0,0,2,0,-4,-1,1,1,0,0,0,1]),(672,![14,21,39,-40,19,-27,-28,-28,-27,-21,7,18,20]),(0x1c7c2,![0,1,-3,0,4,0,0,0,0,-2,1,0,-2]),(0x27521,![4,0,0,-1,0,0,-1,0,1,0,0,-4,0]),(311,![39,-3,0,-5,2,3,-10,-1,8,0,4,-40,-1])]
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
theorem conclusion : AffineWireTree.Solves t12378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12378

namespace W113Vega13.C00.N12379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19ab5208b489387c73a4,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0x598f31d0babe88bc7f5a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x3e617bdbc3fe80d330638,0x2000100111100,[.raw 2 0x3fdf55f 15 0x13202013c01380136012d022b020b]⟩,⟨2,0x3657d9c65d277b647ccf6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x13fa6573408418055a24,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01370133060133022404]⟩,⟨2,0x472bafa86d40302afbdb8,0x1001012110001,[.raw 2 0x1f775fd 8 0x13e020704013b02]⟩,⟨2,0xd047624c34b4eb2169bc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370133013206012d02]⟩,⟨2,0x13babd90444619c96dd6,0x100102111100,[.raw 2 0x37df55f 27 0xa3b0a3a0f38053605340532192c0220041f021a02122d17012b02]⟩,⟨2,0x2e1a4bc350c248755e236,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x1b7211dc076f306e70ab0,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0xdaf7c7ca17f302e9b364,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x8ca179e90503756d89dc,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x13e02013c0138013406]⟩,⟨2,0x3ecd23651699b2ef098a,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13e02013c01380134022208]⟩,⟨2,0xf79e3ecb27b302e2ca84,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13d0224022306013802]⟩,⟨2,0x1eb8d2be7f03595d9bd28,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02013802]⟩,⟨2,0x2cc9952cb28da49541bd6,0x111001010021,[.raw 2 0x357ddfd 6 0x13302013902]⟩,⟨2,0x16b605a07d4d9533c2bec,0x110112001110,[.raw 2 0x35d7f57 10 0x13c0138013406013e02]⟩,⟨2,0x2773babab39b8fdf149a6,0x110110201110,[.raw 2 0x35d7f57 12 0x13c01380134022208013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12379.length) := [(0x9d69274c142014d369a78,13,35),(0x386d0ee90bd60ce8036a,13,43),(0xbfb0e8bcd53c9749ff7a4,13,54),(0x20826fab4731d72d40b60,14,43),(0x55b05e2a6c1c41404982,15,54),(0x2a091c0c8f21b751b89e2,16,54),(0x534ae48dcc12faaf5fa52,16,58),(0x69e64e7971e9ab7dddb20,18,58),(0x2fc00a8e60dcd12cada3e,19,54),(0x8fdfc49987c8d5aff339c,20,34),(0x1af926e83a0d97afabc,21,54),(0x2b3a5f68356a0b28997d2,22,43),(0x4d50fc313b52d583a91ac,22,54),(0x3bace731d1d8977e49d24,24,34),(0x3e4f9e5c05e38ee5367be,24,57),(0xb9a8e404c1c0910b88a3a,24,62),(0x7cf9939a48d39945cabb2,25,43),(0x76ec4b0ae673a00e8897a,25,62),(0x43d116f1794da4bf7437c,26,34),(0xae8306a85bb9f03f12bd0,28,36),(0x1853dc13531c956c037e34,29,36),(0x1ba11110c77e46e27ce64,29,46),(0x62aef5efaf5197fe961d4,29,59),(0x3cc467b91f638fefe0334,31,48),(0x4f621138e5d61f967da6a,32,48),(0x1d82076e389f559da0b24,32,59),(0x917c7d5a02e08e14fd3fc,33,54),(0xdfd18db10b5b64328b44,34,39),(0x564f785c71312b6e05bc,34,40),(0x2381673185137998c23f0,34,41),(0x1bbe10139c3b627593fc,34,42),(0xe79fad5c0e4f7356e244,35,39),(0x151caaf264105a08c6f3d6,35,60),(0x1e9b47a329d0eac480d24,35,61),(0xcae2931a7c3457d9d9f0c,36,56),(0x52af6be995f515f465b7,38,43),(0x43b8750adf2fed803919,39,45),(0x59d01dd03e4674c9a0c4,39,48),(0xa8cc0d9475f00ab53a17,39,55),(0x2ecbb07fc3606077b052,39,58),(0x184a6ecf6615e67d679b,39,61),(0xa47cbf573929351112f8,40,43),(0x983f9451070cf18de3d,40,47),(0x12dac90b591a95396e0c0,40,48),(0xa21c2f9242b8f2fd03de,40,56),(0x1aa3539ada1640b4f7cf3,40,58),(0xb2af6b622c5db872b355,40,62),(0x38f8e396c83b47609822,41,54),(0x4ac1af1d64bee12cbae5,41,58),(0x11f6dadb0ba2b51d2afb86,43,45),(0x9b4367fe86409304aea21,43,51),(0x3fa290400a4be01bcb9e0,43,58),(0x1293cf3a79f3d4369d909,45,57),(0x6376b12ea817892a7518e,45,60),(0x4a663553d283a8dccddd8,45,61),(0xb4fe26d5b99326fcf920c,46,54),(0x108db58ca2c268be6dbd4,46,58),(0x201e5c1165d2c2501413,46,62),(0xa447c94c28421e7d66ee2,47,58),(0xa2837f64e27d998453c7c,47,62),(0xb3f3c67043039ef85e84b,48,48),(0x1f43eff35b83d8a146b4b,49,61),(0x844102a1330037bd4b7ad,50,50),(0x2906adddb29e505c53fb7,50,54),(0x1026a3c780c265855813dd,51,57),(0xb9beb0ccf99907a6b12ba,52,60),(0x3958d243a0c511695ffea,52,61),(0x90ed2609476a856c292ba,55,55),(0x132492f1be81417e0b798d,56,56),(0x9c4d6639547a7f692f5b2,56,62),(0x1d64c07d7f1da2324e3d07,57,58),(0xbeb9db39f314972d274cf,59,59),(0x8603811782509b4d328b5,59,61)]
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
theorem conclusion : AffineWireTree.Solves t12379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12379

namespace W113Vega13.C00.N12380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3f5d96091d05c88e20002,0x2000100111100,[.raw 2 0x3fdf55f 15 0x13202013c01380136012d022b020b]⟩,⟨2,0xbcabaa18ce7f0f4f2ada,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x359c5cf11440f0a8296b8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xddcaa635fdea33ef01dc,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a01370133060133022404]⟩,⟨2,0x62b92af0e0ca0268b5c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x260393f74982527acd030,0x100102111100,[.raw 2 0x37df55f 25 0xa3d053b053605340f2c0220021f021a021802111e15012b02]⟩,⟨2,0x2fa3323fe619dfc02bde2,0x100101211000,[.raw 2 0x37ddd7f 25 0x13d02053a05320530052b2822041d021802160615060e1e15]⟩,⟨2,0x126c17bca7c12c1d1f31a,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0x1ea3aedab65d6c3d061c2,0x1001010200111,[.raw 2 0x1f77fd5 8 0x13102013d020a04]⟩,⟨2,0x3f7469e7494b009f5b8e,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013802]⟩,⟨2,0xf8861019bc44503df758,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0xa9d472fb943852a1f3b8,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x962da6223a538ec831f8,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53a05320530052b2822041d021802160615060e1e15013d02]⟩,⟨2,0x2083917a097918e3323ba,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x73680765c1472215f248,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xbfdcdcb28d492ec6b89a,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013a0137013306]⟩,⟨2,0x9315f6d5e983fc5ff26e,0x110101211000,[.raw 2 0x35ddd7f 8 0x13d020a04013102]⟩,⟨2,0xe618605237135e551126,0x111001020011,[.raw 2 0x357dff5 17 0x133021e3a193201290a240a1f0c183c0d]⟩,⟨2,0x51d15d44cad024a45acc,0x110201010011,[.raw 2 0x35fddf5 8 0x133022404013702]⟩,⟨2,0x2a7bc9a7e2751a25ce834,0x111001010021,[.raw 2 0x357ddfd 6 0x13302013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12380.length) := [(0xc0114dc9247b07512e910,13,43),(0x9c2fe0822563e9326ea18,13,54),(0x82b4033083ef17435536,13,58),(0x1b363fcff75d7da857ad6,14,45),(0x23e0401012ef2d7e4cbc4,14,59),(0x42105649c58fb65940ca2,14,60),(0xaa7fa338c2889e91a6,15,54),(0x3fa94da220aa3eb9dea1c,16,54),(0x1d18c46f1a005c42400b6,16,58),(0x36598f167074bdbd846a8,16,59),(0x215ed8e0b6c932fd7477c,17,61),(0x440d5803d5bed8536438,18,58),(0x80b6ac13bb74b72f09836,19,61),(0xa5b74e50a78e1e060b594,20,34),(0x162ce0e7abdde59eb02d4,20,48),(0x6a5ad53916c8ec3024bc4,20,50),(0x517481145adf0df5a599a,22,43),(0x7bcf9615d17f0c91944ae,22,50),(0x5261a1d0ce1da0c2f00e4,23,34),(0x1c24312092445f60e8bc0,23,61),(0x56e8c5975753cae830a34,24,49),(0x39c6d517f9d280de3cf1e,24,55),(0x10565047ca98b96e91738,25,25),(0x25e9c671865957700d2e8,25,29),(0x24c2459f3f40066c9445e,25,47),(0x33567bbdef5c9ef6d530a,26,48),(0x7d0eecbcb373caf78bdac,26,54),(0x9e517eb4ee4e8c7aaeae4,26,57),(0x6621e02626361c9c9e428,26,61),(0x514da3589cd9f3678811e,27,48),(0x31d95fe772cddaa05db16,27,55),(0x2af1059870e167b744c98,28,34),(0x1f8b2aa56b42a1ca95580,28,43),(0x1da3e7315ca37adb33740,28,47),(0x88de3058ec464e206a2c0,28,48),(0x37e48241484c6f20fb320,28,50),(0x5cea102397db81b4d254,28,61),(0x1493271f071c0b98a7ec,29,40),(0x4855c2cde22bec06a08c,29,41),(0x62ef69ad8f2e861afdff8,29,61),(0x4fbfeba8cbd499e9378bc,30,48),(0xfb9a40d4cdd3538291fa,31,48),(0x1e172a88770c5baf6f6a0,31,52),(0x203a05fc715c898d916a4,32,36),(0x342ef4cf5d80b4effff7e,32,50),(0x29d462e683c1a7c7055c2,32,54),(0x3fcbb967812aeb70c87e2,32,60),(0x7040513f2af3b2178718,33,48),(0x6e6ff68d4eaa2d5463fe2,33,54),(0x49cc4326a81e7fb4f32d0,33,60),(0xfca921b095c0644ca3fc8,33,61),(0x13f4c79d6018abeb5c6ac,34,40),(0x1d36860a7173c2b9ec82a,35,42),(0xfd262fb6b270357ec81f,38,43),(0x858962144fdcbb69fa6,38,60),(0x37daac50ea0938e1d9c20,38,61),(0x2086a76f7a498fcaf52e,39,54),(0x173b23cfbe5e33cfd62f3,40,58),(0x265cbd12f7dfabd90343,40,61),(0xca8f3df59ac477ac0af3,41,48),(0x202a257c284e81dc4798,42,52),(0x78f835c3733c044333b1,42,55),(0xa4ead7944a5d2bf4e4c0,42,59),(0x142bcb024197b73b3becef,43,51),(0x4a1eb0279234c90e44564,44,55),(0x4b7d638a245e3a53ac87f,46,54),(0x191789cdf01fb375e27eb,48,48),(0x6493425e736c23c2337b7,51,60),(0x9e635182831d8028d4566,52,60),(0x48fdc57f0c846f1317059,53,54),(0x492d3e37eac8039c40256,53,58),(0xa7909cebe72a52ef075c0,58,60)]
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
theorem conclusion : AffineWireTree.Solves t12380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12380

namespace W113Vega13.C00.N12381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x62eee141a51a4429ce8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x1176ed5a5aca413d1dc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x528f26c95c4c9e7328c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x3126c51654b464ca574,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0x9a1828ee73fa49d560,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x2cf2f98032ab21cd6a8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x73d604398b1396adc8,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12381.length) := [(0xb9b1168bfdbf20a9e30,13,34),(0x9c62bd8f06fc66d14ec,13,43),(0x19112984b418e034f64,13,60),(0x9573a6677f78be7238,14,54),(0x166b20b52d0f6bdf288,15,34),(0x353c4af8ddfa0ec18fe,16,54),(0x2e3cc18a6a4c29a206c,16,58),(0x24d14c515deee74d144,16,59),(0x44b45dca085824ad610,18,60),(0x54bcbfbf6db3bfb8774,19,60),(0x2ce5b2d467b68f40258,20,34),(0x106474432834c9b2b824,20,57),(0x1149456f600595fdd90,20,58),(0xb4adb95f2339dbb3200,20,60),(0x1506ddaf01c5ae341ac,22,43),(0x2b3d1b67149303fb14,22,59),(0x69a8c757edeea9d7868,23,34),(0xb427874356a971466c8,24,34),(0xfdf40deb60f25fa32e8,24,60),(0xfc81e9ef9ffbdb6fc0,25,25),(0x22c6c1dab2c3913eb8,25,29),(0x347aa452604b6b440e0,25,46),(0x75fb7f7ab2f74d39c0c,25,50),(0xbc1445c1d813eddcbc,26,57),(0x7ab1171c47354624a64,29,46),(0x139ff4edfa207e508384,29,57),(0x33efa465a65ac395618,29,60),(0x139c5975866b88e9ef0,31,36),(0x459fe126bc3fbd85b50,31,60),(0x540984b3d8494747410,32,57),(0xb271301e844abd96b50,33,34),(0x4127e0c6cddfcfff2e8,33,60),(0x182be682dd0acd57094,34,38),(0x1f7bb80c1717d0cbf90,34,40),(0x224bcb20824f1368fc8,34,41),(0x6f219a60f500fafc2c,35,39),(0x104aad84caaeb206cda0,35,47),(0xe99b7d3d7d596cb8ca8,35,50),(0x111c3a6e3abd46ffca6c,35,53),(0xfdb09e4a2b4f3a5ea5a,35,54),(0x1e4be22b4faaf9f8c20,36,39),(0x5b403fa3faa44877a0,36,40),(0x76f45ec91747164db054,36,48),(0x4b5c4c37255cf24fd838,36,56),(0x16513443df1b6dd82e,38,43),(0x9a6ab649b2fdc794,39,42),(0x16401afd29f8a4c8c14,39,43),(0xa7e5f166958bdb775a,39,45),(0x2eb2017cb7d1c74358,39,50),(0x34e158a7dca6380fb0,39,54),(0xa040b3cfccf8d578f0,39,55),(0xcdbbdfe4a952e26f84,39,59),(0x5d35da3017f1d7d1e8,40,43),(0x81585bb154b83efd1e,40,59),(0xc7f21187a9e19f168c,40,60),(0xb9b56a148401481f10,42,59),(0x62745fc403ec038868,42,60),(0x7d6ba282e2495177ba6,43,52),(0x1889ef265257182d2719,43,54),(0x100a3cab7c2ee130f80c,43,58),(0xe0ec7d7f931b1d03da4,46,46),(0x1b0199dad4658798ecdc,46,51),(0xba80137e9e8dd89b92,46,53),(0x5edabcd996384047d81,46,54),(0x8042d84615a8dcc8a74,46,56),(0x35eb4d331fff9ee8b868,46,58),(0x439e68ea637acd791a4,46,60),(0x1550c63a54c119582646,47,58),(0x107fe51134df6c1fdca2,47,59),(0x1162b6f685e762efd30,48,48),(0x66f69642d050cc87612,48,58),(0xc88286a93be698aba14,50,50),(0x195cc5ce83e7c74f4af6,50,54),(0x907a90f343d5101c166,50,57),(0x135d0f095e5ea655c58,50,58),(0x3891d1a71d798f16134,51,57),(0x703b22a049fba1fd2,52,54),(0x39b889584a02e2b3035,53,54),(0x8bf720808f19b3d79b2,54,54),(0x1de3672cef7cae0cda14,54,57),(0x21aac86c934ca66d7ea,54,58),(0x519f44f2f325d924d9f,54,59),(0xca1a0f45145fe26b7ee,55,58),(0xae05be196a36fe2c972,56,57),(0x357c3591d9e5c83cac52,57,58)]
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
theorem conclusion : AffineWireTree.Solves t12381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12381

namespace W113Vega13.C00.N12384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3c527,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x203d8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1ec52,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,14844,0x2011011000011,[.raw 2 0x3d75ff5 17 0x12b02013c013601320131012e012c020d]⟩,⟨2,0x1cc79,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013b02]⟩,⟨2,10923,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x20a31,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,24492,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,29905,0x1011012000011,[.raw 2 0x1d77ff5 31 0x12b02053c053b14380f36053514340f32052e2d2c0220041f021e0218411b]⟩,⟨2,81841,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013c02]⟩,⟨2,32126,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013802]⟩,⟨2,49137,0x110210001110,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12384.length) := [(14228,0,0),(28229,0,1),(28246,0,2),(29040,0,3),(29187,0,4),(28518,0,5),(29374,0,6),(28392,0,7),(28585,0,8),(27825,0,9),(29086,0,10),(28839,0,11),(28729,0,12),(14183,1,1),(28561,1,2),(28771,1,3),(28636,1,4),(28671,1,5),(29121,1,6),(28079,1,7),(28668,1,8),(28414,1,9),(28943,1,10),(29024,1,11),(28848,1,12),(13922,2,2),(29094,2,3),(29627,2,4),(28680,2,5),(28899,2,6),(28894,2,7),(28612,2,8),(28035,2,9),(28948,2,10),(28443,2,11),(28363,2,12),(0x10d525,2,35),(14206,3,3),(28161,3,4),(28612,3,5),(28221,3,6),(28836,3,7),(28616,3,8),(28931,3,9),(28254,3,10),(28451,3,11),(28621,3,12),(13723,4,4),(28594,4,5),(28307,4,6),(28387,4,7),(28605,4,8),(29254,4,9),(28205,4,10),(28796,4,11),(28946,4,12),(14314,5,5),(28669,5,6),(28554,5,7),(28617,5,8),(28642,5,9),(28698,5,10),(28711,5,11),(28653,5,12),(13770,6,6),(29510,6,7),(28665,6,8),(29467,6,9),(27817,6,10),(27914,6,11),(28285,6,12),(13867,7,7),(28541,7,8),(27969,7,9),(29106,7,10),(29309,7,11),(29175,7,12),(0x15cd56,7,50),(14318,8,8),(28617,8,9),(28696,8,10),(28697,8,11),(28660,8,12),(14046,9,9),(29381,9,10),(29186,9,11),(28782,9,12),(0x85551,9,35),(13994,10,10),(28221,10,11),(28455,10,12),(0x13a068,10,36),(14053,11,11),(28228,11,12),(14180,12,12),(0x506dd,13,54),(47997,13,58),(0xf23c1,14,35),(57339,14,43),(20082,14,54),(56128,22,54),(0x1b0d28,24,36),(0x59e7d,24,43),(0x2c995,24,46),(0x4581b,25,34),(0x38e6c,25,46),(0x21831,25,48),(0x819a3,26,35),(6036,29,40),(0x1c2e8,29,56),(0x4a58a,32,36),(73555,32,54),(0x1de67,34,40),(0x864d6,34,45),(50159,34,52),(0x49ab0,34,60),(17526,35,38),(73773,35,39),(0x12ed77,35,48),(0xcd6c1,35,49),(0x21b88d,35,50),(0xe5cf9,35,54),(0xdd16e,35,55),(0xf108a,35,59),(0x1019d4,35,60),(0x161bf3,36,45),(0x935b4,36,48),(0x4cbb1,36,50),(0x5eafc5,36,51),(0xc30d6,36,60),(0x82221,37,52),(13316,38,54),(13046,38,58),(4924,39,51),(14492,40,56),(0xe3f9f,43,43),(0x132bf8,43,45),(49173,43,48),(0x7bf28,43,51),(0x3d6e5,43,52),(0xdecf3,43,54),(0x67294,43,60),(0x2c81d,44,58),(0x4cff4,45,50),(84355,45,58),(0x1b89b7,45,60),(0x2f7ba,46,50),(0x689d0,46,52),(0x4c405,46,54),(53882,46,60),(0xc679a,50,50),(0xebf41,50,54),(0x135d69,50,60),(0x606a5,51,54),(0x37e19,52,54),(93755,52,57),(0x3448e,52,59),(0x73a68,52,60),(0x65403,53,54),(0x60415,54,59),(0x2b46d,55,59),(0xff876,55,60),(26934,56,56),(0x4e37c,58,60),(0xa3b29,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(917,![7,-11,34,-9,-40,-2,10,-29,-2,4,-1,21,21]),(40679,![0,4,1,-4,3,-2,-3,-1,-2,-4,0,2,3]),(0x1adb2,![4,-2,1,2,0,-1,1,2,-1,-4,-1,-2,1]),(126,![40,-22,13,16,0,-7,8,20,-7,-39,-10,-15,6]),(634,![26,17,18,-18,-22,2,-40,27,2,35,-31,-22,-9])]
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
theorem conclusion : AffineWireTree.Solves t12384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12384

namespace W113Vega13.C00.N12385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc76c482,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x64a4bdd,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x2a82f74,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x8fded56,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,0x4c8787e,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x5684005,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013b02]⟩,⟨2,0x2751d34,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xb506af,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x727376d,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13c020130020b04]⟩,⟨2,0x3261e56,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x200852a,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013802]⟩,⟨2,0xe9ce3a,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013802]⟩,⟨2,0x2a1174a,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12385.length) := [(0x1025ea,0,0),(0x204c3c,0,1),(0x204e5c,0,2),(0x205065,0,3),(0x204f1c,0,4),(0x20524c,0,5),(0x20505d,0,6),(0x204c8b,0,7),(0x205269,0,8),(0x204f8d,0,9),(0x204ff5,0,10),(0x20541d,0,11),(0x204b98,0,12),(0x1028e0,1,1),(0x204df0,1,2),(0x2050cd,1,3),(0x205406,1,4),(0x20505b,1,5),(0x20509d,1,6),(0x2049ed,1,7),(0x205058,1,8),(0x204c05,1,9),(0x204c0f,1,10),(0x2057eb,1,11),(0x204c9e,1,12),(0xe645f2e,1,54),(0x1028fb,2,2),(0x2050ab,2,3),(0x2050ac,2,4),(0x204eb5,2,5),(0x204e9f,2,6),(0x204e0f,2,7),(0x204e90,2,8),(0x204c21,2,9),(0x204e25,2,10),(0x204d07,2,11),(0x205226,2,12),(0x1026c2,3,3),(0x204bb1,3,4),(0x204e2f,3,5),(0x204dfe,3,6),(0x205266,3,7),(0x204e6a,3,8),(0x204f7a,3,9),(0x2050dc,3,10),(0x204e3e,3,11),(0x20503b,3,12),(0x1023e2,4,4),(0x204e61,4,5),(0x204d6d,4,6),(0x205591,4,7),(0x204e92,4,8),(0x204f29,4,9),(0x2052ff,4,10),(0x2050a1,4,11),(0x205022,4,12),(0x10268b,5,5),(0x204e6e,5,6),(0x2051e7,5,7),(0x204d2d,5,8),(0x205105,5,9),(0x204fb6,5,10),(0x204b01,5,11),(0x20515b,5,12),(0x102766,6,6),(0x2051b8,6,7),(0x204e52,6,8),(0x205043,6,9),(0x20504a,6,10),(0x204d5a,6,11),(0x205021,6,12),(0x1023b9,7,7),(0x2051ad,7,8),(0x204f4b,7,9),(0x204c2e,7,10),(0x204e9a,7,11),(0x204cd7,7,12),(0x24be53f3,7,43),(0x1b4c6fe4,7,52),(0x326e87a5,7,54),(0x102684,8,8),(0x2050fb,8,9),(0x204f96,8,10),(0x204add,8,11),(0x205119,8,12),(0x102999,9,9),(0x204fe9,9,10),(0x204f89,9,11),(0x204bdc,9,12),(0x10269d,10,10),(0x204c82,10,11),(0x204e75,10,12),(0x1029c7,11,11),(0x205101,11,12),(0x4fac8f74,11,52),(0x102704,12,12),(0x22b8a8ff,14,35),(0x55946dc,14,59),(0xe431544,15,36),(0xb43e045,16,35),(0x3eb393,17,35),(0xd0dfaea,20,35),(0x19293956,22,35),(0x19fbeeff,24,35),(0x894eb305,24,36),(0x18bda230,24,54),(0xbf01a4d,24,57),(0x154d166,25,46),(0x25e2a3,25,52),(0x13677665,25,54),(0xdb60e6,29,46),(0x166bd5a,29,54),(0x692a49d,32,36),(0x722e61d,32,57),(0x416de,34,39),(0x3501fc4,34,43),(0x22d77b9f,34,45),(0xad587a6,34,54),(0x92bc34d,34,56),(0x235dc5b6,34,60),(0x149a65d,35,42),(0x4c33fb3b,35,46),(0xa7ef43,35,53),(0x853daccf,35,54),(0x4db60009,35,59),(0x3a60db9e,35,60),(0x81ac17f3,36,45),(0x1ed1800e,36,48),(0x14c3c7d67,36,51),(0x3a9c62,38,57),(0xa4a07e,38,59),(0xa41221,39,48),(0x57e4a5,39,52),(0x1fcbc24a,43,45),(0x26066f23,43,48),(0x54087af5,43,51),(0x2120e941,45,46),(0x8cd595d,45,48),(0x94ce912,45,57),(0x4442b39,46,46),(0x1d038bf,46,51),(0x10361768,46,52),(0xc51a647,46,53),(0x458e5ce1,46,54),(0x2488cfa0,48,54),(0x86bbcbf,50,59),(0x22d52dd5,51,54),(0x40e188b,51,56),(0x1abd0eb4,52,57),(0x1bbc8a60,52,59),(0x145d0cf,54,56),(0x13cf0d69,54,59),(0x1ec35d2c,55,59),(0xbe0527d,59,59),(0x220c77a8,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79842,![11,-40,-1,-2,-21,10,-1,17,10,26,16,-25,-13]),(0x17e4b7b,![3,-3,4,3,1,-1,0,1,-1,-4,-2,-2,0]),(0x19c418a,![0,1,4,0,-1,-1,-2,-3,-1,-3,-1,4,2]),(0x3bf35,![5,15,36,1,-8,-12,-20,-26,-12,-30,-11,40,16]),(0x1f8c8,![25,12,-13,9,40,-20,1,-21,-20,2,-25,-23,15]),(0x529bf,![28,27,-29,-8,-5,-6,-5,7,-6,26,-2,40,-25]),(0x3c02f0,![4,-4,-2,4,1,1,-4,4,1,-3,1,1,1]),(0xa2562,![12,32,5,-15,-33,-23,-16,39,-23,6,19,-27,40]),(0x1e8c73,![6,-4,40,27,-25,-1,-24,9,-1,-37,2,3,17]),(0x660f6,![12,-15,-4,2,21,-5,0,14,-5,-4,-14,-40,18]),(53575,![40,20,-4,-21,-30,-14,-12,39,-14,19,10,-4,-9]),(0xab0db,![0,9,24,-9,-7,-1,-4,-40,-1,-7,-7,-3,3]),(0x158085c,![2,0,1,1,3,-1,-2,1,-1,-4,-2,0,2]),(0x10cc6e,![11,40,-17,-10,-8,-12,-13,0,-12,5,9,26,8])]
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
theorem conclusion : AffineWireTree.Solves t12385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12385

namespace W113Vega13.C00.N12389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2eec2de32673df3c087326e,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1aadcb531fadc7591ba33988,0x1001010110002,[.raw 2 0x1f775ff 12 0x13e02013a0132012d020308]⟩,⟨2,0x4182f1b58efc4c4d50aa7fe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x191f4c33f684cd49fc7ae8be,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x224aca27b99115fbca8bd1e,0x1100100111200,[.raw 2 0x17df57f 12 0x132020b04013d0137012d06]⟩,⟨2,0x709a15d3d56b337de1ce1d6,0x1001010101112,[.raw 2 0x1f77757 30 0x53d14390f3814372d360f3528344b3114300127081a0416018219013b02]⟩,⟨2,0x1071057da485892446b810a6,0x110201010001,[.raw 2 0x35fddfd 25 0x13b02053d14390538053605350f310a300127041d08182815]⟩,⟨2,0xed9ad3a219c50f6d11ab66,0x1001210101110,[.raw 2 0x1f77757 25 0x53d14390538053605350f310a300127041d08182815013b02]⟩,⟨2,0x2bf466ba05ebe14c280c5ac,0x1120110101100,[.raw 2 0x17d775f 12 0x137012e012d022208013d02]⟩,⟨2,0x7612e4dfc93cc89adc50d1e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x41698a46b605a21b9239472,0x110101001112,[.raw 2 0x35ddf57 12 0x13a0132012d020308013e02]⟩,⟨2,0x8adb80a37147e840ca50b4,0x111211000011,[.raw 2 0x3575ff5 8 0x13a020704013202]⟩,⟨2,0xdd13b8c5ccb222565e2a88,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x27ac8324cbab92311db8942,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0xa14c1eb98f8e25a7c21644,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x4971a1f498b1e288687647a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12389.length) := [(0x6760d681482ef49d4cfd9fd8,13,35),(0x24165819b967d37878990,13,39),(0xe473018c563bebd42d230fe,13,43),(0xd33e2fb4783f0e3e4b0d17a,13,57),(0x2c1a17d40b7535d8a366c042,13,58),(0x188e33e1a2cc5a0745a6780,14,35),(0x10e2eec60b96513d98e6325c,14,45),(0x1359c6a8dfaa76a2ad59683e,14,52),(0xa9accaad38841f039f28062,14,53),(0x37e86447a99f51d78dd4118,14,54),(0x1b81e404e9b56b36c5b9b914,15,54),(0x94444c92df3388090951c7e,16,57),(0xb77e32c2babd962519550b4,17,50),(0xa01f44c48209a99d19c422a,18,61),(0x5eefbaf75ae55ae4b6d499a,19,50),(0x9805302e3076e21e196e02,19,53),(0x784ff77da3575eb31547d74,22,35),(0x297cf9753475a698d6ed54d4,24,35),(0x3370d0715529fee1a4d10d6,24,39),(0xc7e318e15daa7cc06d5e4cc,24,50),(0x174bfe1ef3006d3b4aeec576,24,56),(0x2d6287036af0d271e3d7008a,24,57),(0x32fe9004f0b8cc1274ee9734,24,58),(0x547b838ea0de4ee0fd77e96,24,59),(0x35c12a579d030d5717b12418,25,34),(0x24996a511fc8c232ca92cb44,25,35),(0x6933076a97a9a545366f7c,25,39),(0x114de4f942ebf5086d46f768,25,50),(0x1e186180ddd40bb6e6cdd250,25,61),(0x199d001849475d486f75116e,26,54),(0x2265ef8804e6b1e3ec4064fc,26,57),(0x25037667844b53ae0d2b86,29,53),(0xe662fe9c37448d73d6eba5e,29,56),(0x12cb36b9063715e7a72c5e84,29,57),(0x1309343b47ba06e0ac3fa770,31,48),(0x48df3a3ea7284075b9a3aa4,32,54),(0x200a55a1445e90628df13918,32,55),(0x7d712f6853c3e3d8e2e4114,32,62),(0x100594959fc8b5d29057eee4,33,46),(0x7e1230dd6c50aa4f9625b5c,33,58),(0xe4e7b1003bc341a6cfe7b5a,35,39),(0x6b8ccb9131b9037e138229c,35,40),(0x1ef1784fab02383ae371d17c,35,62),(0x3594ad6a7069ed080d05938,38,43),(0x400de03f713cee8879aa2ec,38,54),(0x6b871f7520c610cca67c5c8,38,57),(0x3dc202c219dc7aac7559c98,38,58),(0x11d8d5467cd610ddfb28c4,39,39),(0x3ff50836529cef4a3bda0c0,39,45),(0xac43069a14ffb370d3f9b4,39,52),(0x23214abc68394037f01da3d,39,57),(0x227fa265526dff69e361dd5,39,60),(0x19338e538f9b0eeadcc00dd,39,61),(0x1f2f55852fa55b47ff41f78,39,62),(0x159723b114abb4b1a6d075c,40,46),(0x2e5a79c0a04d569d00ce668,40,52),(0x133982d78aec5beb8c2671d,40,61),(0x17f8e5d33262b4ae046cdca,40,62),(0x1667be17e6b2cf01248f0f2,41,56),(0x788082806e751f3716423f,41,61),(0xf6e89ede6a3a413aa69b49b,43,52),(0x249c8c617a45e3ebac1702b,44,53),(0x14a3db83e905d9b550b4c72,44,54),(0x5c3900a00e821ba56e9b28,44,58),(0x20391399d52a3009116e6874,45,54),(0x170af72fcc0f1099c1474449,45,60),(0x7cd59dd5b22bc215ce753fb,46,46),(0x724d554f196b45d803f53b6,46,52),(0x92e9a8e57c0eafa4d92ee55,48,59),(0x253950b7d6dc9bb23ac21120,51,57),(0x2d89afd1e89181b4da5fd19c,51,58),(0x215968f9e0112cddab135b35,52,60),(0x3298cb0de24ead1a8c119391,53,53),(0xcd2d42116d79c1e4b8ad65d,56,56),(0x1945f27ca3d117ea6fe47753,56,59),(0x6ac2d10fa1ff55101c750ae0,62,62)]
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
theorem conclusion : AffineWireTree.Solves t12389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12389

namespace W113Vega13.C00.N12392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1c51b56c724fd5347f498bc,0x1000200111100,[.raw 2 0x1fff55f 10 0x13202013f013a012b06]⟩,⟨2,0xca902aabff9d0d7ffe1abf6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x14fa8434ea9d370e1a87b128,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13202013f0133012b06]⟩,⟨2,0x61e2820f818539ff55c9e0,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x165194479d21d5504dfe6f8e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0138012d06]⟩,⟨2,0x2497eafc71103cc2d4d340a,0x120100111100,[.raw 2 0x37df55f 25 0x240013f013e013c013602330132012e012c02220315012b02]⟩,⟨2,0x5bb46ff2aa2f2380212a378,0x20110101100,[.raw 2 0x3fd775f 23 0x140020a3d053605330532052e02130210040e020d1413]⟩,⟨2,0x50da7786a3df7755660030,0x110101010002,[.raw 2 0x35dddff 30 0x13b02053d14390f3814372d360f3528344b3114300127081a0416018219]⟩,⟨2,0x22acdb42d86c9db02a91e08e,0x110201010001,[.raw 2 0x35fddfd 25 0x13b02053d14390538053605350f310a300127041d08182815]⟩,⟨2,0x2defb90029db4eaa0dcadf4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0xa758a8583bb2d24f36a0d18,0x110110201100,[.raw 2 0x35d7f5f 27 0x140020b040a3d0f3a0a3519320531052c0a2b1e23081902132815]⟩,⟨2,0xbd92142e3d18bdb656f455a,0x1121001010011,[.raw 2 0x177ddf5 23 0xa3d053605330532052e02130210040e020d1413014002]⟩,⟨2,0x4f8264b0ffa7c73f2e77248,0x1101001210011,[.raw 2 0x177ddf5 25 0x5360a350a330532052c1e2304190a130210040e2d15014002]⟩,⟨2,0x65bbfb37ff708d245a722c8,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xa3d0f3a0a3519320531052c0a2b1e230819021328150140020b04]⟩,⟨2,0x3e70e112a4d3ebcc63e5fe,0x111211000011,[.raw 2 0x3575ff5 10 0x13f013a012b06013202]⟩,⟨2,0x1386673bb19fe0b0f79ac12,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x78afd200c1f883d85569054,0x1001010101112,[.raw 2 0x1f77757 30 0x53d14390f3814372d360f3528344b3114300127081a0416018219013b02]⟩,⟨2,0x3b8bd4765624bb59293c696,0x121001010011,[.raw 2 0x377ddf5 27 0x13302284005390a361932052e142b05250a240210020f060e3217]⟩,⟨2,0x1d29e876eab3d3b2fa0eb00,0x111001020011,[.raw 2 0x357dff5 10 0x13302013f0132012b06]⟩,⟨2,0x489d547a2ffb290fc43c828,0x10111200110,[.raw 2 0x3dd5fd7 31 0x3904003903d4b3c0390390196347d2d03db2c7d2b0e290b2705a315013602]⟩,⟨2,0x9a4fafc5cff87bacb63869e,0x10110201110,[.raw 2 0x3dd7f57 12 0x1400201040136012c012b06]⟩,⟨2,0x5155096b251693dc949249e,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x5f624e33149ccbb9402e5ac,0x1101000211001,[.raw 2 0x177fd7d 31 0x1360203904003903d4b3c0390390196347d2d03db2c7d2b0e290b2705a315]⟩,⟨2,0x4ea64ccf93d5d5ffc290222,0x10110001112,[.raw 2 0x3dd7f57 10 0x130020136012c012b06]⟩,⟨2,0x1098e17bd54a9e9a9a1f57a2,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x49aa916477ff78b40e333a0,0x110011000211,[.raw 2 0x35f5ff5 32 0x12d021440193e323d193c1e3732365f321431052c0127121d1c18101101a51b]⟩,⟨2,0x2636f99510f8fe74eb7a3f2,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x1096c3d19d8f313179c5594,0x111011000211,[.raw 2 0x3575ff5 10 0x13c0138012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12392.length) := [(0x11ead1eb63fb2532a90eb856,13,43),(0xb2c84a7ec21a11166de8390,13,46),(0x1ebf4e7f150bf83b5c848594,13,52),(0x35137af7c846f1fc7881884c,14,35),(0x69be111b7e02301669ec656,14,43),(0x1f92cd75fe36d9b99c18342c,14,45),(0x3dd49815ecceeac1c0db0d6,14,52),(0x354722f98aa0497a797f34d2,14,54),(0x1699c6db305cd6fcde6dd8d2,14,60),(0x3398b1514f819a8a7b83c6c0,15,54),(0x1b5e4b7015d18ba67310ea66,16,52),(0x7078961e74d5a77caa14828,17,54),(0x1ab12de4eac9adbc5205344,17,62),(0x2adfa0daef05186ab64173ba,18,44),(0x1c0a8e2761e8d1b04f0a60c0,18,54),(0x2f9e819e79c1c97d08e4bce,19,56),(0x1269104fd67f26999b8d8830,20,62),(0xb233a9d1a5621aad54306b2,21,54),(0x6e32521bfb8ccdc6632fe5c,23,59),(0x7db953470a30f419be37890c,23,61),(0x4227f993fe579548f9404d2,24,62),(0xa5545704a7ab4c8b2ea73dc,25,25),(0x1bc6d31014313dbad466196c,25,53),(0x1a25e9a65e4b80d3c54d3a76,25,54),(0x5a0e89851a2edd7b50949e36,26,57),(0x54e975d76416e9242ee9a6,27,61),(0x4a80610966f4c7f2a1b76b4,28,57),(0x1e48e572788dcffa2f27a92,28,62),(0x6613ff078ca83e1e80fa9b4,29,29),(0xc1fe133d6b636c4b2be8126,29,58),(0xe4d92a4c5744290c3cde430,29,59),(0x2c9539bb5536bdf38d9bc72,30,63),(0x4f4b24954b1fcefcd92fd3fc,31,35),(0x2830c4a4ba7b126144ea89cc,31,45),(0x2af810e5714369ca64d55852,31,59),(0x21439b4f2ce1ae755c532900,31,64),(0x2304bcd59559ad014d9189cc,32,55),(0x2351bca4ec8e8e6528d56aca,32,57),(0x1d920c431df00e8626d807da,33,54),(0x3cb1b70b856fb2dd5520c67e,33,62),(0x1dcbea936ca7805027f4b88,35,39),(0x2f99a13b761a1e3a824e6c,38,46),(0x9bb829f3ff7253c5be27c29,38,57),(0x45eb66eb704d3300767ea0,39,39),(0x37c05589b46807df869980b,39,55),(0x422e58d16adeb3ddc19a2fa,39,57),(0x22c27cd5c7630e2ca6eed1f,39,60),(0xb26ae8909f6873b18494a6f,39,61),(0x493413eae1281d0c345e969,39,64),(0x5c126220126c54d45e2949d,40,52),(0x96d554fc985e8acce9bf883,40,54),(0x256dec63a7831b219432bfc,40,59),(0x23e7363ed3750a3ceafbe35,40,63),(0x4b73cca88979e8497c0637a,40,64),(0x224f80c9a31fdb31a03417e,41,56),(0x10a03224a5a269895485775,42,49),(0x17dc2a327f7bc88c1b0d4f0,42,52),(0x3ff3c48d53870f2ea6c2917,42,61),(0x36f05cdc504ec750e80d13d,42,62),(0x19d9bc31ebe00b5844b8004c,44,56),(0x11b7eb837150c977a66dcd33,46,53),(0x1b84555bcf83c28f71ee8d9e,46,54),(0x5d1d06f4cd59b59a59cb419d,53,53),(0x1947a494aaa20d28333cc941,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12392

namespace W113Vega13.C00.N12393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc47e7d4,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13202013f0133012b06]⟩,⟨2,0x7ccf7cf,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0138012d06]⟩,⟨2,0x65d3f,0x111011020011,[.raw 2 0x3575ff5 10 0x13f0133012b06013202]⟩,⟨2,0xc097fd4,0x110201010001,[.raw 2 0x35fddfd 29 0x13b020540053d14390538053705360a310a300127041d021a06182819]⟩,⟨2,0x5213915,0x110101010002,[.raw 2 0x35dddff 30 0x13b02053d14390f3814372d360f3528344b3114300127081a0416018219]⟩,⟨2,0xa6020f,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x2329a5d,0x1101001010012,[.raw 2 0x177ddf7 12 0x14002013b01370130022308]⟩,⟨2,0x8db70e0,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x241aef8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02013802]⟩,⟨2,0x288255,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13c0224022306013802]⟩,⟨2,0x76b5ea0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0xcb36fc,0x1001210101110,[.raw 2 0x1f77757 29 0x540053d14390538053705360a310a300127041d021a06182819013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12393.length) := [(0xbb237,0,0),(0x17629b,0,1),(0x1763e4,0,2),(0x17662f,0,3),(0x1765dd,0,4),(0x176471,0,5),(0x1762bb,0,6),(0x1763bc,0,7),(0x1764de,0,8),(0x17623b,0,9),(0x1761b1,0,10),(0x17640f,0,11),(0x17635d,0,12),(0xbb037,1,1),(0x1767cb,1,2),(0x1766d8,1,3),(0x176510,1,4),(0x17661c,1,5),(0x175fee,1,6),(0x176195,1,7),(0x17662f,1,8),(0x176030,1,9),(0x176222,1,10),(0x176588,1,11),(0x17629a,1,12),(0xbb03e,2,2),(0x175cd9,2,3),(0x17605f,2,4),(0x176173,2,5),(0x176889,2,6),(0x1764a2,2,7),(0x17617e,2,8),(0x1768a3,2,9),(0x17690f,2,10),(0x176119,2,11),(0x1764e7,2,12),(0xbaee8,3,3),(0x176424,3,4),(0x1762d7,3,5),(0x176890,3,6),(0x176505,3,7),(0x1762a4,3,8),(0x1768fa,3,9),(0x176574,3,10),(0x1760a2,3,11),(0x176374,3,12),(0xbb395,4,4),(0x17633c,4,5),(0x176424,4,6),(0x17630f,4,7),(0x176379,4,8),(0x1764f6,4,9),(0x1760bc,4,10),(0x1763ac,4,11),(0x1764ca,4,12),(0xbb07e,5,5),(0x176771,5,6),(0x17665f,5,7),(0x1760e6,5,8),(0x176680,5,9),(0x1764c2,5,10),(0x1760c3,5,11),(0x1765e4,5,12),(0xbaf08,6,6),(0x1762af,6,7),(0x176742,6,8),(0x175e94,6,9),(0x17618e,6,10),(0x176928,6,11),(0x1760f8,6,12),(0xbb2d9,7,7),(0x176660,7,8),(0x176207,7,9),(0x1763cb,7,10),(0x1765ed,7,11),(0x176033,7,12),(0x2ace2bd7,7,43),(0x458a6da,7,59),(0xbb058,8,8),(0x176691,8,9),(0x176495,8,10),(0x17608a,8,11),(0x17661b,8,12),(0xbaf99,9,9),(0x1760e2,9,10),(0x1767fc,9,11),(0x176264,9,12),(0xbb301,10,10),(0x1765dc,10,11),(0x1762f2,10,12),(0xbaee3,11,11),(0x1765e8,11,12),(0x6c79f772,11,52),(0xbb158,12,12),(0x19587499,14,35),(0x26761159,22,35),(0x1e9ce71f,24,57),(0x30b1293,25,46),(0x10689c5a,25,56),(0xd52937,25,62),(0x993b98c,31,35),(0xd8e2aa,34,39),(0x53a84b8c,34,43),(0x1dd8904f,34,52),(0x29d508d9,34,55),(0xb2de8060,34,56),(0x2d062f5,35,40),(0x1dfd66,35,42),(0x3c8b4741,35,43),(0x2ca28e29,35,49),(0x6c50e2a1,35,50),(0x472816be,35,53),(0x7d3d4f0e,35,54),(0xbb7274c,35,55),(0xdde51446,35,57),(0xc7c962c,35,60),(0x19f5bb02,36,46),(0x178ba43f,36,51),(0x821605b0,36,61),(0x53862464,36,63),(0x16c43e4,37,52),(0x70b12e,37,62),(0x16185c,38,57),(0xd51af3,39,43),(0xe60248,39,48),(0x30c8de,39,54),(0x6ded1e,39,57),(0x44efda,39,58),(0x174f1c8,39,61),(0x263adcb,39,62),(0x295b0fd4,43,46),(0x260e01c6,43,48),(0x2db752e3,43,61),(0x4ba3862,43,63),(0x206aeaa2,44,46),(0x6e4a30e,44,62),(0x301209ee,46,52),(0x82121fa4,46,54),(0x176a704c,46,55),(0x3e92ccfa,46,56),(0x6a56e3cd,46,57),(0xf9e4219,46,58),(0x1299d3de,48,59),(0x2609838e,51,59),(0x320c3fa,52,54),(0x2679d558,52,59),(0xb4ad8ac,52,64),(0x56899f5f,54,61),(0x1d92129c,54,63),(0xa3678dc,55,62),(0x16f5bebc,56,56),(0x3aa9b068,56,61),(0xe30f9f2,56,63),(0x860692,56,64),(0x414434f8,57,60),(0x5d623ed4,57,61),(0x2e6363c1,57,62),(0x6aa5af36,57,63),(0x2c59f615,57,64),(0x1626a05,58,59),(0x49364f2,58,63),(0x17edeb63,59,59),(0xc213b8e,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x58c99,![28,29,-27,19,2,-4,-10,20,-4,-5,-21,40,1]),(0x977dd,![18,0,22,15,-11,-14,-22,-14,-14,-40,27,4,17]),(0x8a563,![23,0,-23,15,-2,6,3,40,6,-8,-5,15,-21]),(0xb941d,![6,17,-34,-40,-3,-1,25,0,-1,31,12,-13,-5]),(0x6d44b,![40,8,-38,-14,-14,3,-6,28,3,-10,25,29,-16]),(0x118451,![23,7,-28,12,40,-2,-8,-11,-2,2,-37,1,9]),(0xda6a7,![7,25,-20,-12,-4,-36,39,22,-36,28,13,-40,30])]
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
theorem conclusion : AffineWireTree.Solves t12393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12393

namespace W113Vega13.C00.N12394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1dd1c04a7c82d62d2e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x32eef0ce3795f7f874,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0138012d06]⟩,⟨2,0x5cd1ecea5464f3c6d6,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0xbb50006fff0d93a7a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1d1f46e8bbfc87abd0,0x110201010001,[.raw 2 0x35fddfd 25 0x13b02053d14390538053605350f310a300127041d08182815]⟩,⟨2,0x3e7acb6a498dec7c8a,0x110101010002,[.raw 2 0x35dddff 29 0x13b02053f0f390f380f3728360a3523344131143001270a1a02167319]⟩,⟨2,0xc2b1b047721e10d6c,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x209520e901ca0025c6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x9f1c0cda6d725ddf0,0x1001210101110,[.raw 2 0x1f77757 25 0x53d14390538053605350f310a300127041d08182815013b02]⟩,⟨2,0x4cbb974446ea1a5afe,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩,⟨2,0x65d965262f7002476,0x111011000211,[.raw 2 0x3575ff5 10 0x13c0138012d06013202]⟩,⟨2,0x2a07c673702ae1da40,0x110012000111,[.raw 2 0x35f7fd5 21 0x12d020f3f0f380a32052e021e0219041802171911]⟩,⟨2,0x47109e6e278ebc510,0x110011000211,[.raw 2 0x35f5ff5 30 0x12d02193e323d193c323732365f32192c0127121d1c180816081101a519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12394.length) := [(0x2979b25497eb02c6172,11,52),(0x2ee3bb723879e88cb6,13,52),(0x51b4b29d9858a16958,14,52),(0x13aebd04ff7865eaa4,15,52),(0x93b850b386ff25ad42,15,57),(0x14c5e996c9e1d24edb0,16,35),(0x1a1df87b5f7745c8158,18,35),(0x3ae257a150c419ed4,24,25),(0x53d1bc8935af50e588,24,35),(0x3372053650b636d44e,24,52),(0x2b8c8102c34187493a,24,55),(0x3d011687787c77be44,24,56),(0x188dee1e3759edc61ac,24,57),(0xf684295b63f57eb9a,24,63),(0x2f495d59b483e50706,25,46),(0x3005e40b27ce4176a,25,54),(0x5c16d1c5b728ab46c4,25,61),(0x18ba5a83c049ddaac40,26,35),(0x188842a0dcedf9c705e,29,56),(0xdfc9e175cb5e39ad34,29,59),(0x6d325b9154821d11f0,29,63),(0x212722b9aaf004a730,31,35),(0x12f3e579dec7545518,32,56),(0xafcf8d2597a3d05878,34,48),(0xdc9347c9aa045d80ba,34,56),(0x16884e1b5ff581b4986,34,58),(0x3abe85f0dbb86ea5b0,34,63),(0x29c9b850befd6b664c,35,39),(0x26738dfca534f0e4de,35,40),(0xbe609730a811464bb4,35,53),(0x267a24e51c6da33157e,35,54),(0xc023f270f3e9e6e7a2,35,57),(0x2b41c346cc16d3d7eb0,36,62),(0x50e468916b0b053ef,38,52),(0x653c4b18e11e40cdc,38,59),(0xde3d60b1191d10799,38,63),(0x1e5dcb0ea2ea7a74,39,39),(0x1cce44519dd59e53f,39,59),(0x6403d82a00995c149,39,62),(0xef7b0bd38b6c8b18a,39,63),(0x10605cd5f0b8e772e,40,46),(0x2d15899529679cb89,40,48),(0xb4f590e93d7c2f0d6,40,52),(0x612b496486191c05,40,61),(0x1661dd520930469421,44,44),(0xc05182e5eba17b5a63,44,50),(0x3694704f472838c373,44,52),(0xc4746f1552711216d8,44,55),(0x8a37979d39282cc2d6,45,45),(0x302596ad094984a292,45,52),(0xa6f908a31f9630f2bc,45,62),(0x19216502440c8890fc2,45,63),(0x3df9507758892d7fef,46,46),(0x9aef260e3ead5f1dc9,46,52),(0x26338dbe09cd914fa1b,46,54),(0xe987d2d9df536dfca3,46,56),(0x5cae6a995a58b85d78,46,57),(0xef39abc9fc2326a237,48,59),(0x345f792cdab6c1a069,50,56),(0x3a45a2e3810e4d5ec62,51,57),(0xc05c500057d0a231cd,51,59),(0x29c49f2980c78dccf6,51,63),(0x83894cc5d696367a7c,52,54),(0x15e9e1c4652cd90aac1,52,57),(0x1626098f9185031f0b5,53,54),(0x1cac270e8943850117b,53,57),(0x253f754ff9071137b0,54,56),(0x520335dd1947387f02,54,57),(0xaa98b9ee5cb8beeea6,54,59),(0x1d4b7c71508c8ffd0d5,54,61),(0x52de11bccb2e903b13,54,62),(0xf0f07b02b9f4ffb357,55,55),(0x14b5a480ff1c567ec50,56,61),(0x21ac5e4bf5b55abc296,57,61),(0x8b2c36e76571024ce6,57,62),(0x6115449d2abf31571c,58,62),(0x7410d20bbd8a52cc2c,60,63),(0x313eaa137ff9310a31b,61,63),(0x9e0a836b1f91b3463b,62,62)]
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
theorem conclusion : AffineWireTree.Solves t12394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12394

namespace W113Vega13.C00.N12395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x10e5e45b,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x664877c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0xe64d749,0x110201010001,[.raw 2 0x35fddfd 10 0x13b0201390137013306]⟩,⟨2,0x2f368,0x110101010002,[.raw 2 0x35dddff 17 0x13b02013901370136013401330131020d]⟩,⟨2,0xd27f2d,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0x5eaa3a7,0x1001010101112,[.raw 2 0x1f77757 17 0x13901370136013401330131020d013b02]⟩,⟨2,0x39411ae,0x1001210101110,[.raw 2 0x1f77757 10 0x1390137013306013b02]⟩,⟨2,0x3fe99ba,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0x3b3459d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02013802]⟩,⟨2,0x3e57fa0,0x1101000111002,[.raw 2 0x177f57f 10 0x136020130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12395.length) := [(0xd3a3c,0,0),(0x1a6cf0,0,1),(0x1a70bb,0,2),(0x1a6ed6,0,3),(0x1a7665,0,4),(0x1a6cc7,0,5),(0x1a6c3b,0,6),(0x1a6990,0,7),(0x1a6cbb,0,8),(0x1a6abb,0,9),(0x1a6bf2,0,10),(0x1a6b6f,0,11),(0x1a6d56,0,12),(0xd367a,1,1),(0x1a6cf7,1,2),(0x1a6d96,1,3),(0x1a6a5f,1,4),(0x1a7123,1,5),(0x1a6efd,1,6),(0x1a7256,1,7),(0x1a712b,1,8),(0x1a6f45,1,9),(0x1a7258,1,10),(0x1a704d,1,11),(0x1a6d94,1,12),(0xd34fc,2,2),(0x1a6d1a,2,3),(0x1a6ae2,2,4),(0x1a6ee1,2,5),(0x1a7142,2,6),(0x1a743f,2,7),(0x1a6ee7,2,8),(0x1a716c,2,9),(0x1a729d,2,10),(0x1a7224,2,11),(0x1a6bcb,2,12),(0xd363e,3,3),(0x1a690f,3,4),(0x1a7034,3,5),(0x1a6e85,3,6),(0x1a70e2,3,7),(0x1a7045,3,8),(0x1a7001,3,9),(0x1a747d,3,10),(0x1a7258,3,11),(0x1a6b98,3,12),(0x17639b5b,3,25),(0xd3822,4,4),(0x1a6faa,4,5),(0x1a6a3e,4,6),(0x1a6e3f,4,7),(0x1a6f9c,4,8),(0x1a6cba,4,9),(0x1a71f7,4,10),(0x1a736a,4,11),(0x1a68c7,4,12),(0xd3755,5,5),(0x1a7004,5,6),(0x1a6de7,5,7),(0x1a6ead,5,8),(0x1a6f66,5,9),(0x1a6d11,5,10),(0x1a6eac,5,11),(0x1a6ffc,5,12),(0xd36a9,6,6),(0x1a6f99,6,7),(0x1a6ff8,6,8),(0x1a6e32,6,9),(0x1a7053,6,10),(0x1a709a,6,11),(0x1a7007,6,12),(0xd35ba,7,7),(0x1a6de1,7,8),(0x1a6f93,7,9),(0x1a6d72,7,10),(0x1a69d5,7,11),(0x1a72e8,7,12),(0x3ca9110f,7,43),(0x59a3967f,7,54),(0x4674f9c0,7,56),(0xd3752,8,8),(0x1a6f6c,8,9),(0x1a6d0d,8,10),(0x1a6ea4,8,11),(0x1a6fec,8,12),(0xd37b5,9,9),(0x1a6d49,9,10),(0x1a6d46,9,11),(0x1a72f1,9,12),(0xd3474,10,10),(0x1a6b1b,10,11),(0x1a73d6,10,12),(0xd34ad,11,11),(0x1a7061,11,12),(0x28d5af30,11,43),(0xd36b2,12,12),(0x1096db09,12,35),(0x737f0d,13,54),(0x1ad179,16,39),(0xd07c9ee,16,52),(0x6a3473,20,35),(0x329b6823,21,35),(0x27d93fce,22,35),(0x67b97c6,22,52),(0x6e1a007,23,35),(0x8cac2c9,24,35),(0xa5a133,24,39),(0xd1819b9,24,43),(0x292c324,24,53),(0x9e85108,24,54),(0x1723786,24,56),(0x6b2f40a4,24,57),(0x3e99b07,25,46),(0x152ea38,25,54),(0x324477,34,52),(0x5b964615,34,56),(0x19aa2cef,35,47),(0x4ba0c9e5,35,50),(0xfa24292,35,52),(0xa81bbf8b,35,53),(0x3298a336,35,55),(0x3f64b9b3,35,60),(0x7fdf0194,35,61),(0xafb0b,39,39),(0x797ea5,39,46),(0x216d9cb,39,52),(0x3bd6606,39,57),(0x1ab9d3,39,60),(0x24a9a25,39,61),(0xef25e3,43,45),(0x66940d0d,43,51),(0x2bd7c028,43,52),(0xa1f5101,45,46),(0xb6ffb34,45,54),(0x738b8a21,45,57),(0x1530646b,45,61),(0x1a1b885b,46,49),(0x1acb91a1,46,52),(0xce71fef,46,53),(0x48d88a5a,46,54),(0x19f8f537,46,56),(0xfd728cb,46,57),(0x217c46d,46,58),(0x5294621,46,61),(0x2dc9a1f,48,52),(0x5028f34,48,56),(0x28b289ae,50,52),(0x82523b08,50,61),(0x89fba7d,51,56),(0x99a9345d,51,57),(0x58d8f3b9,51,61),(0xba769e3,52,58),(0x4ab42a59,52,59),(0x566aa4a6,52,61),(0x206bc65,53,61),(0x19445360,56,56),(0x10b237f4,56,59),(0x5d67cd3,57,60),(0x1c81a8cf,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x96e5a,![7,-26,-18,-25,-30,16,-5,17,16,7,40,9,-29]),(0x418721e,![3,1,-2,0,1,0,0,1,0,-1,-2,4,-2]),(0xd4019,![5,13,-34,-14,23,-14,34,-10,-14,40,6,-19,-17]),(0xbed59,![18,-16,-38,-4,12,7,7,40,7,-7,-4,4,-15]),(0x6889a,![13,-40,14,-15,-16,-9,4,-2,-9,11,15,8,-5]),(0x74861,![3,-36,12,19,40,1,13,-20,1,-23,-17,-34,-4]),(0x2cb4a,![28,1,-40,11,-11,7,-24,25,7,9,18,23,-15]),(0x4b100,![7,15,-26,23,40,0,12,13,0,-6,-40,-10,6]),(0x5b67c,![30,-29,18,30,23,0,-14,-38,0,-40,6,9,-29]),(0x78561,![36,26,30,24,-25,-31,-10,40,-31,-30,13,-39,17]),(0x81f47,![23,-19,-34,-14,-17,1,4,33,1,10,16,40,-16]),(0x8bf47,![14,-5,-15,6,40,9,3,-14,9,-27,-22,13,-21]),(65689,![22,-12,33,9,-17,-8,-4,4,-8,-40,19,0,-15])]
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
theorem conclusion : AffineWireTree.Solves t12395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12395

namespace W113Vega13.C00.N12396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3d10272147cfbbd2e526734,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201370133012d06]⟩,⟨2,0x30d18be6eb6e60ac7305664,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1a3bf1c3e1deac4746a450,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x7476dd0ce575ee58d0887a,0x100102111100,[.raw 2 0x37df55f 8 0x13c020204012b02]⟩,⟨2,0x88b42b38bd6f49faaad2c,0x111211000011,[.raw 2 0x3575ff5 8 0x13a020704013202]⟩,⟨2,0x1dea4b99adeed946d0e6ecc,0x110201010001,[.raw 2 0x35fddfd 8 0x13b020137020104]⟩,⟨2,0x291109c8d7bb208ab3c5974,0x110101010002,[.raw 2 0x35dddff 15 0x13b0201370135013101300223020b]⟩,⟨2,0x14e63900384b643238a2e14,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0xaaf487cdd8940906d3ba28,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xe75f33ca762aebb88c138,0x110101011002,[.raw 2 0x35ddd7f 17 0x23b0138013601340130012e030d013102]⟩,⟨2,0x8cdc1623c1fa46d1208e70,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013702]⟩,⟨2,0x11e0679a1410d9786d7652,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370133013206]⟩,⟨2,0x7741664aa326290870c916,0x1000110101120,[.raw 2 0x1fd775f 6 0x13902013302]⟩,⟨2,0x2b3e14e3f848974f3a6784,0x1001210101100,[.raw 2 0x1f7775f 8 0x13702013b020104]⟩,⟨2,0x10d953dc9e583fe9beae26a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013c020204]⟩,⟨2,0x11957d5901e1fa505fd7eaa,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380132012b06]⟩,⟨2,0xd3309abfc1189167e5e5da,0x100102111000,[.raw 2 0x37df57f 19 0x13c0205340532052b021d02180215040e0f0f]⟩,⟨2,0x1305fc9760826919335b92e,0x100101211000,[.raw 2 0x37ddd7f 8 0x13c020131020a04]⟩,⟨2,0x149022a4c17db1190bdd8ee,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012b06012d02]⟩,⟨2,0x136a080a3105a06c7226bfc,0x1001010101112,[.raw 2 0x1f77757 15 0x1370135013101300223020b013b02]⟩,⟨2,0xf92f6d2ba5e245a09abfca,0x1001010200111,[.raw 2 0x1f77fd5 8 0x13102013c020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12396.length) := [(0x774f189beba94cfaaef6a8,13,13),(0x59e2543dfc25aaa51bd77c,13,25),(0x49368a1509e32dcf3e98d4a,13,43),(0x1f4571bb4e3f8db3be65ed6,13,46),(0x31e6f6cea1dda815a673214,13,53),(0x65993fa686505446a90a53c,13,54),(0x12c4bc2986a3adb4df0a62,14,39),(0x9489179893323bce1444730,14,45),(0x320c9cc53aaf4caba3acb40,15,48),(0x1665ed18d65d595aa8daaea,15,57),(0x1241ebffa5cae589bd2966c,16,50),(0x15155c7b65ad57457e41692,16,52),(0x6627fac0898437dbfb0b660,18,35),(0x192fbe93077586fc92e69ec,22,35),(0x2a96ca413aaf0a50cb9ca68,22,43),(0x4150377b0e53a51996e2cac,22,52),(0x24c5087ba8a60b794091542,22,54),(0x142d805f7ee60f7274bebc8,23,34),(0x31f434e0463e80a958c6588,24,25),(0x12b5d74a7eab1c1c92e8ee,24,41),(0x62c48813cef24ad5151179c,24,55),(0x274baa69c6661f1ba56684e,24,58),(0x3b894f483a59f53679bcf6c,24,59),(0x918c96fd288d6bf0a295134,24,60),(0xc780b77a8735932b0404fc,25,25),(0x244d3f09d00c06709735788,25,29),(0xa1529f947d78a896fe2fc0e,26,54),(0xea4e24ee815edf6ac94508e,26,57),(0x11519a13322b3bcca4d19e2,26,60),(0x1ca8efcdad7cb5705836e4,27,29),(0x3e3e83ea70f1c7baca7c20,27,44),(0x680d979c2c8ec8f2dab8a42,27,48),(0x5a0b5f2c4fd275ef03591c,29,29),(0x23c5500bf80daf5415d2d8,29,48),(0xa47d727d5776502d2ca2d8,29,55),(0x230bc19e35b4650d070e8de,29,57),(0x29240bdf828f0b42c4673de,29,58),(0x3d47037f8d259a97ac9ea46,29,60),(0x410e9d3f204d86529c83cc,31,32),(0xf1aa5689391e67a8566c0e,31,48),(0xa3ae764d751a5bd47a3b2e,31,59),(0x52e44638ad514de3df70e20,32,54),(0x234f311e01c2e63d415d99a,32,55),(0x8fb5a51f2b7af39f88b1dd4,32,57),(0x5e3f7afd6dc40196872d73c,32,58),(0x10557728d104ab7a86122f64,33,60),(0x1d51ef45eb2ed9363c2b02,34,40),(0xabe466118c99cfd88e3470,35,39),(0x17521e9ca58e292ee42f6ea,35,40),(0xa2809b07ee95c715f4b286,35,42),(0x3178d79e0ba6553c2c6b82,38,43),(0x2d9459041f06e8cc0867f,38,54),(0xae37c669a49b9558088a06,38,57),(0xb01cc6845b0ceb2f3ce7aa,38,60),(0x5ffbd6ebc36222ebdc894,39,39),(0x616f2a994e37c17b63686e,39,49),(0x122d42f2337d989e96c19b,39,50),(0x4d17713b24e04ef1050c7,39,51),(0x1cb2dd59da02a8d4d0ec0f,39,54),(0x278a30885d13c461a11cdc,40,48),(0x8e6f18fa8d4d843a7e4b9,40,50),(0x760bba56e8301c7acf8d01,40,59),(0x5d562115d5712722dc2263,40,60),(0xba70138c01cf7103ca9783,41,48),(0xa7adddd139fc4921a236a9,41,60),(0xf641dbf1bde1c3a34619d9,42,51),(0x2287335cd3150965a660f9,42,60),(0x92277212d21985e89170380,46,54),(0x19f0bc8f611730375413607,48,48),(0x9c91fb1dd83a3a95dad4e31,51,57),(0x220529b3445f57a8d91202b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12396

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12396 : AffineWireTree.Solves t12396 goal := N12396.conclusion
theorem solve12395 : AffineWireTree.Solves t12395 goal := N12395.conclusion
theorem solve12394 : AffineWireTree.Solves t12394 goal := N12394.conclusion
theorem solve12393 : AffineWireTree.Solves t12393 goal := N12393.conclusion
theorem solve12392 : AffineWireTree.Solves t12392 goal := N12392.conclusion
theorem solve12391 : AffineWireTree.Solves t12391 goal := AffineWireTree.combine t12391 l12391 goal solve12392 solve12393
theorem solve12390 : AffineWireTree.Solves t12390 goal := AffineWireTree.combine t12390 l12390 goal solve12391 solve12394
theorem solve12389 : AffineWireTree.Solves t12389 goal := N12389.conclusion
theorem solve12388 : AffineWireTree.Solves t12388 goal := AffineWireTree.combine t12388 l12388 goal solve12389 solve12390
theorem solve12387 : AffineWireTree.Solves t12387 goal := AffineWireTree.combine t12387 l12387 goal solve12388 solve12395
theorem solve12386 : AffineWireTree.Solves t12386 goal := AffineWireTree.combine t12386 l12386 goal solve12387 solve12396
theorem solve12385 : AffineWireTree.Solves t12385 goal := N12385.conclusion
theorem solve12384 : AffineWireTree.Solves t12384 goal := N12384.conclusion
theorem solve12383 : AffineWireTree.Solves t12383 goal := AffineWireTree.combine t12383 l12383 goal solve12384 solve12385
theorem solve12382 : AffineWireTree.Solves t12382 goal := AffineWireTree.combine t12382 l12382 goal solve12383 solve12386
theorem solve12381 : AffineWireTree.Solves t12381 goal := N12381.conclusion
theorem solve12380 : AffineWireTree.Solves t12380 goal := N12380.conclusion
theorem solve12379 : AffineWireTree.Solves t12379 goal := N12379.conclusion
theorem solve12378 : AffineWireTree.Solves t12378 goal := N12378.conclusion
theorem solve12377 : AffineWireTree.Solves t12377 goal := AffineWireTree.combine t12377 l12377 goal solve12378 solve12379
theorem solve12376 : AffineWireTree.Solves t12376 goal := AffineWireTree.combine t12376 l12376 goal solve12377 solve12380
theorem solve12375 : AffineWireTree.Solves t12375 goal := AffineWireTree.combine t12375 l12375 goal solve12376 solve12381
theorem solve12374 : AffineWireTree.Solves t12374 goal := N12374.conclusion
theorem solve12373 : AffineWireTree.Solves t12373 goal := N12373.conclusion
theorem solve12372 : AffineWireTree.Solves t12372 goal := AffineWireTree.combine t12372 l12372 goal solve12373 solve12374
theorem solve12371 : AffineWireTree.Solves t12371 goal := N12371.conclusion
theorem solve12370 : AffineWireTree.Solves t12370 goal := AffineWireTree.combine t12370 l12370 goal solve12371 solve12372
theorem solve12369 : AffineWireTree.Solves t12369 goal := AffineWireTree.combine t12369 l12369 goal solve12370 solve12375
theorem solve12368 : AffineWireTree.Solves t12368 goal := AffineWireTree.combine t12368 l12368 goal solve12369 solve12382
theorem solve12367 : AffineWireTree.Solves t12367 goal := N12367.conclusion
theorem solve12366 : AffineWireTree.Solves t12366 goal := N12366.conclusion
theorem solve12365 : AffineWireTree.Solves t12365 goal := AffineWireTree.combine t12365 l12365 goal solve12366 solve12367
theorem solve12364 : AffineWireTree.Solves t12364 goal := N12364.conclusion
theorem solve12363 : AffineWireTree.Solves t12363 goal := AffineWireTree.combine t12363 l12363 goal solve12364 solve12365
theorem solve12362 : AffineWireTree.Solves t12362 goal := N12362.conclusion
theorem solve12361 : AffineWireTree.Solves t12361 goal := N12361.conclusion
theorem solve12360 : AffineWireTree.Solves t12360 goal := AffineWireTree.combine t12360 l12360 goal solve12361 solve12362
theorem solve12359 : AffineWireTree.Solves t12359 goal := AffineWireTree.combine t12359 l12359 goal solve12360 solve12363
theorem solve12358 : AffineWireTree.Solves t12358 goal := N12358.conclusion
theorem solve12357 : AffineWireTree.Solves t12357 goal := N12357.conclusion
theorem solve12356 : AffineWireTree.Solves t12356 goal := N12356.conclusion
theorem solve12355 : AffineWireTree.Solves t12355 goal := AffineWireTree.combine t12355 l12355 goal solve12356 solve12357
theorem solve12354 : AffineWireTree.Solves t12354 goal := AffineWireTree.combine t12354 l12354 goal solve12355 solve12358
theorem solve12353 : AffineWireTree.Solves t12353 goal := AffineWireTree.combine t12353 l12353 goal solve12354 solve12359
theorem solve12352 : AffineWireTree.Solves t12352 goal := N12352.conclusion
theorem solve12351 : AffineWireTree.Solves t12351 goal := AffineWireTree.combine t12351 l12351 goal solve12352 solve12353
theorem solve12350 : AffineWireTree.Solves t12350 goal := N12350.conclusion
theorem solve12349 : AffineWireTree.Solves t12349 goal := N12349.conclusion
theorem solve12348 : AffineWireTree.Solves t12348 goal := N12348.conclusion
theorem solve12347 : AffineWireTree.Solves t12347 goal := AffineWireTree.combine t12347 l12347 goal solve12348 solve12349
theorem solve12346 : AffineWireTree.Solves t12346 goal := N12346.conclusion
theorem solve12345 : AffineWireTree.Solves t12345 goal := AffineWireTree.combine t12345 l12345 goal solve12346 solve12347
theorem solve12344 : AffineWireTree.Solves t12344 goal := AffineWireTree.combine t12344 l12344 goal solve12345 solve12350
theorem solve12343 : AffineWireTree.Solves t12343 goal := AffineWireTree.combine t12343 l12343 goal solve12344 solve12351
theorem solve12342 : AffineWireTree.Solves t12342 goal := AffineWireTree.combine t12342 l12342 goal solve12343 solve12368
theorem solve12341 : AffineWireTree.Solves t12341 goal := N12341.conclusion
theorem solve12340 : AffineWireTree.Solves t12340 goal := N12340.conclusion
theorem solve12339 : AffineWireTree.Solves t12339 goal := N12339.conclusion
theorem solve12338 : AffineWireTree.Solves t12338 goal := AffineWireTree.combine t12338 l12338 goal solve12339 solve12340
theorem solve12337 : AffineWireTree.Solves t12337 goal := N12337.conclusion
theorem solve12336 : AffineWireTree.Solves t12336 goal := N12336.conclusion
theorem solve12335 : AffineWireTree.Solves t12335 goal := AffineWireTree.combine t12335 l12335 goal solve12336 solve12337
theorem solve12334 : AffineWireTree.Solves t12334 goal := AffineWireTree.combine t12334 l12334 goal solve12335 solve12338
theorem solve12333 : AffineWireTree.Solves t12333 goal := N12333.conclusion
theorem solve12332 : AffineWireTree.Solves t12332 goal := N12332.conclusion
theorem solve12331 : AffineWireTree.Solves t12331 goal := AffineWireTree.combine t12331 l12331 goal solve12332 solve12333
theorem solve12330 : AffineWireTree.Solves t12330 goal := AffineWireTree.combine t12330 l12330 goal solve12331 solve12334
theorem solve12329 : AffineWireTree.Solves t12329 goal := AffineWireTree.combine t12329 l12329 goal solve12330 solve12341
theorem solve12328 : AffineWireTree.Solves t12328 goal := N12328.conclusion
theorem solve12327 : AffineWireTree.Solves t12327 goal := N12327.conclusion
theorem solve12326 : AffineWireTree.Solves t12326 goal := AffineWireTree.combine t12326 l12326 goal solve12327 solve12328
theorem solve12325 : AffineWireTree.Solves t12325 goal := N12325.conclusion
theorem solve12324 : AffineWireTree.Solves t12324 goal := N12324.conclusion
theorem solve12323 : AffineWireTree.Solves t12323 goal := N12323.conclusion
theorem solve12322 : AffineWireTree.Solves t12322 goal := AffineWireTree.combine t12322 l12322 goal solve12323 solve12324
theorem solve12321 : AffineWireTree.Solves t12321 goal := N12321.conclusion
theorem solve12320 : AffineWireTree.Solves t12320 goal := AffineWireTree.combine t12320 l12320 goal solve12321 solve12322
theorem solve12319 : AffineWireTree.Solves t12319 goal := AffineWireTree.combine t12319 l12319 goal solve12320 solve12325
theorem solve12318 : AffineWireTree.Solves t12318 goal := AffineWireTree.combine t12318 l12318 goal solve12319 solve12326
theorem solve12317 : AffineWireTree.Solves t12317 goal := N12317.conclusion
theorem solve12316 : AffineWireTree.Solves t12316 goal := N12316.conclusion
theorem solve12315 : AffineWireTree.Solves t12315 goal := AffineWireTree.combine t12315 l12315 goal solve12316 solve12317
theorem solve12314 : AffineWireTree.Solves t12314 goal := N12314.conclusion
theorem solve12313 : AffineWireTree.Solves t12313 goal := AffineWireTree.combine t12313 l12313 goal solve12314 solve12315
theorem solve12312 : AffineWireTree.Solves t12312 goal := N12312.conclusion
theorem solve12311 : AffineWireTree.Solves t12311 goal := AffineWireTree.combine t12311 l12311 goal solve12312 solve12313
theorem solve12310 : AffineWireTree.Solves t12310 goal := AffineWireTree.combine t12310 l12310 goal solve12311 solve12318
theorem solve12309 : AffineWireTree.Solves t12309 goal := N12309.conclusion
theorem solve12308 : AffineWireTree.Solves t12308 goal := AffineWireTree.combine t12308 l12308 goal solve12309 solve12310
theorem solve12307 : AffineWireTree.Solves t12307 goal := AffineWireTree.combine t12307 l12307 goal solve12308 solve12329
theorem solve12306 : AffineWireTree.Solves t12306 goal := N12306.conclusion
theorem solve12305 : AffineWireTree.Solves t12305 goal := N12305.conclusion
theorem solve12304 : AffineWireTree.Solves t12304 goal := N12304.conclusion
theorem solve12303 : AffineWireTree.Solves t12303 goal := AffineWireTree.combine t12303 l12303 goal solve12304 solve12305
theorem solve12302 : AffineWireTree.Solves t12302 goal := AffineWireTree.combine t12302 l12302 goal solve12303 solve12306
theorem solve12301 : AffineWireTree.Solves t12301 goal := N12301.conclusion
theorem solve12300 : AffineWireTree.Solves t12300 goal := AffineWireTree.combine t12300 l12300 goal solve12301 solve12302
theorem solve12299 : AffineWireTree.Solves t12299 goal := N12299.conclusion
theorem solve12298 : AffineWireTree.Solves t12298 goal := AffineWireTree.combine t12298 l12298 goal solve12299 solve12300
theorem solve12297 : AffineWireTree.Solves t12297 goal := N12297.conclusion
theorem solve12296 : AffineWireTree.Solves t12296 goal := AffineWireTree.combine t12296 l12296 goal solve12297 solve12298
theorem solve12295 : AffineWireTree.Solves t12295 goal := N12295.conclusion
theorem solve12294 : AffineWireTree.Solves t12294 goal := N12294.conclusion
theorem solve12293 : AffineWireTree.Solves t12293 goal := AffineWireTree.combine t12293 l12293 goal solve12294 solve12295
theorem solve12292 : AffineWireTree.Solves t12292 goal := N12292.conclusion
theorem solve12291 : AffineWireTree.Solves t12291 goal := AffineWireTree.combine t12291 l12291 goal solve12292 solve12293
theorem solve12290 : AffineWireTree.Solves t12290 goal := N12290.conclusion
theorem solve12289 : AffineWireTree.Solves t12289 goal := AffineWireTree.combine t12289 l12289 goal solve12290 solve12291
theorem solve12288 : AffineWireTree.Solves t12288 goal := AffineWireTree.combine t12288 l12288 goal solve12289 solve12296
theorem solve12287 : AffineWireTree.Solves t12287 goal := AffineWireTree.combine t12287 l12287 goal solve12288 solve12307
theorem solve12286 : AffineWireTree.Solves t12286 goal := AffineWireTree.combine t12286 l12286 goal solve12287 solve12342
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    have v12286 : Valid t12286 x := by
      refine push_valid 38 t12228 ⟨negLinear l12228, true⟩ x v12228 ?_
      change 0 < evalLinear (negLinear l12228) x
      rw [evalLinear_neg, e12228]
      exact neg_pos.mpr (hneg 3155 (by decide))
    exact solve12286 x (fun j => hw.nonneg _) (weights_mass w hw) v12286
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
