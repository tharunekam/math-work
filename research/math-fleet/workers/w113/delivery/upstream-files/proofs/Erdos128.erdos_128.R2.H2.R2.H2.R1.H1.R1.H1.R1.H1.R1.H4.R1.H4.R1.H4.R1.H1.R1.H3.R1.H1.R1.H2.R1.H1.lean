import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t16282 := AffineClosure.negative t15750 l15750
def l16282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16283 := AffineClosure.positive t16282 l16282
def l16283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t16284 := AffineClosure.positive t16283 l16283
def l16284 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16285 := AffineClosure.positive t16284 l16284
def l16285 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16305 := AffineClosure.negative t16285 l16285
def l16305 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t16306 := AffineClosure.positive t16305 l16305
def l16306 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16307 := AffineClosure.positive t16306 l16306
def l16307 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16308 := AffineClosure.positive t16307 l16307
def l16308 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t16309 := AffineClosure.positive t16308 l16308
def l16309 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16310 := AffineClosure.positive t16309 l16309
def t16311 := AffineClosure.negative t16309 l16309
def l16311 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16312 := AffineClosure.positive t16311 l16311
def l16312 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16313 := AffineClosure.positive t16312 l16312
def t16314 := AffineClosure.negative t16312 l16312
def l16314 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16315 := AffineClosure.positive t16314 l16314
def t16316 := AffineClosure.negative t16314 l16314
def t16317 := AffineClosure.negative t16311 l16311
def l16317 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16318 := AffineClosure.positive t16317 l16317
def t16319 := AffineClosure.negative t16317 l16317
def t16320 := AffineClosure.negative t16308 l16308
def l16320 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16321 := AffineClosure.positive t16320 l16320
def l16321 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16322 := AffineClosure.positive t16321 l16321
def t16323 := AffineClosure.negative t16321 l16321
def t16324 := AffineClosure.negative t16320 l16320
def l16324 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,-1]
def t16325 := AffineClosure.positive t16324 l16324
def l16325 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t16326 := AffineClosure.positive t16325 l16325
def l16326 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t16327 := AffineClosure.positive t16326 l16326
def l16327 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16328 := AffineClosure.positive t16327 l16327
def l16328 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16329 := AffineClosure.positive t16328 l16328
def t16330 := AffineClosure.negative t16328 l16328
def t16331 := AffineClosure.negative t16327 l16327
def l16331 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16332 := AffineClosure.positive t16331 l16331
def t16333 := AffineClosure.negative t16331 l16331
def l16333 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t16334 := AffineClosure.positive t16333 l16333
def t16335 := AffineClosure.negative t16333 l16333
def t16336 := AffineClosure.negative t16326 l16326
def l16336 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16337 := AffineClosure.positive t16336 l16336
def l16337 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t16338 := AffineClosure.positive t16337 l16337
def t16339 := AffineClosure.negative t16337 l16337
def l16339 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t16340 := AffineClosure.positive t16339 l16339
def t16341 := AffineClosure.negative t16339 l16339
def l16341 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t16342 := AffineClosure.positive t16341 l16341
def l16342 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16343 := AffineClosure.positive t16342 l16342
def l16343 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t16344 := AffineClosure.positive t16343 l16343
def l16344 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t16345 := AffineClosure.positive t16344 l16344
def t16346 := AffineClosure.negative t16344 l16344
def l16346 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16347 := AffineClosure.positive t16346 l16346
def l16347 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16348 := AffineClosure.positive t16347 l16347
def t16349 := AffineClosure.negative t16347 l16347
def l16349 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1]
def t16350 := AffineClosure.positive t16349 l16349
def t16351 := AffineClosure.negative t16349 l16349
def t16352 := AffineClosure.negative t16346 l16346
def t16353 := AffineClosure.negative t16343 l16343
def t16354 := AffineClosure.negative t16342 l16342
def l16354 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t16355 := AffineClosure.positive t16354 l16354
def l16355 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16356 := AffineClosure.positive t16355 l16355
def t16357 := AffineClosure.negative t16355 l16355
def t16358 := AffineClosure.negative t16354 l16354
def t16359 := AffineClosure.negative t16341 l16341
def t16360 := AffineClosure.negative t16336 l16336
def l16360 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16361 := AffineClosure.positive t16360 l16360
def l16361 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16362 := AffineClosure.positive t16361 l16361
def t16363 := AffineClosure.negative t16361 l16361
def t16364 := AffineClosure.negative t16360 l16360
def t16365 := AffineClosure.negative t16325 l16325
def l16365 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t16366 := AffineClosure.positive t16365 l16365
def l16366 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t16367 := AffineClosure.positive t16366 l16366
def l16367 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16368 := AffineClosure.positive t16367 l16367
def l16368 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16369 := AffineClosure.positive t16368 l16368
def t16370 := AffineClosure.negative t16368 l16368
def t16371 := AffineClosure.negative t16367 l16367
def t16372 := AffineClosure.negative t16366 l16366
def l16372 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t16373 := AffineClosure.positive t16372 l16372
def l16373 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t16374 := AffineClosure.positive t16373 l16373
def t16375 := AffineClosure.negative t16373 l16373
def t16376 := AffineClosure.negative t16372 l16372
def t16377 := AffineClosure.negative t16365 l16365
def t16378 := AffineClosure.negative t16324 l16324
def l16378 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16379 := AffineClosure.positive t16378 l16378
def l16379 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t16380 := AffineClosure.positive t16379 l16379
def l16380 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t16381 := AffineClosure.positive t16380 l16380
def l16381 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16382 := AffineClosure.positive t16381 l16381
def l16382 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t16383 := AffineClosure.positive t16382 l16382
def t16384 := AffineClosure.negative t16382 l16382
def t16385 := AffineClosure.negative t16381 l16381
def t16386 := AffineClosure.negative t16380 l16380
def t16387 := AffineClosure.negative t16379 l16379
def t16388 := AffineClosure.negative t16378 l16378
def l16388 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t16389 := AffineClosure.positive t16388 l16388
def t16390 := AffineClosure.negative t16388 l16388
def l16390 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t16391 := AffineClosure.positive t16390 l16390
def l16391 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t16392 := AffineClosure.positive t16391 l16391
def t16393 := AffineClosure.negative t16391 l16391
def t16394 := AffineClosure.negative t16390 l16390
end W113Vega13.C00

namespace W113Vega13.C00.N16310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x4b465389ece7d63d72fc0,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x322582976d86db66ffbe0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x777abca9a5f9818ec86ee,0x112011000011,[.raw 2 0x35f5ff5 31 0x1e13a193901c83719347d31012804271e121e0d01fa0302c5150135020304]⟩,⟨2,0x1ea993c810900e2f56148,0x12011001011,[.raw 2 0x3df5f75 10 0x1370203040135020b04]⟩,⟨2,0x2e73fa01e26913de08e86,0x110211000011,[.raw 2 0x35f5ff5 35 0x1e13a643901c837643401c83104280127058a241e1f1e1001fa030390170135020304]⟩,⟨2,0x19700fd5c7385cb6d444e,0x20110100100,[.raw 2 0x3fd77df 10 0x1360201390204020306]⟩,⟨2,0x15e4f836cbb27084ba138,0x20110101100,[.raw 2 0x3fd775f 10 0x1360203040139020404]⟩,⟨2,0x201be907d8a618fc04c8a,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13602030401390134012c022202030a]⟩,⟨2,0xc75bda30911a0e16e43e,0x1121001000011,[.raw 2 0x177dff5 29 0x13902143a19361e320a2f14240a220620041e06191018080f5a033719]⟩,⟨2,0xf3628ecb7f2562e93c58,0x1121001010011,[.raw 2 0x177ddf5 10 0x1390204040136020304]⟩,⟨2,0x107b0115729e5e1fcbde4,0x1020110100100,[.raw 2 0x1fd77df 12 0x136020c040132020b020306]⟩,⟨2,0x58d8a4e094d9c82c1bf52,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x29f60c48c588be774c058,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x3acb6be9be58a1f82411c,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0xeb627a01dd08c52950f2,0x1001010210011,[.raw 2 0x1f77df5 14 0x13402220401390136012c040308]⟩,⟨2,0x83c68bb5a4034d8f1f14,0x1001010211011,[.raw 2 0x1f77d75 16 0x134022202030601390136012c020308]⟩,⟨2,0x11fc161cd157a065ae390,0x1001012010011,[.raw 2 0x1f77df5 12 0x1340201390136012c040308]⟩,⟨2,0x1c0855ec8fa3357971b68,0x1001021011011,[.raw 2 0x1f7dd75 10 0x1340203040136020b04]⟩,⟨2,0xd74d39bbbda9bc6e9d0e,0x10011000211,[.raw 2 0x3df5ff5 10 0x138020135020b020306]⟩,⟨2,0x8e77344a739d363646f4,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040137020304]⟩,⟨2,0x2880c625ae36daeb1b646,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0xc0be87ba3a08d3f5d9792,0x120010000111,[.raw 2 0x37f7fd5 14 0x13a02013601320131040c04030a]⟩,⟨2,0x1db998c258693bbb18b7a,0x120010001111,[.raw 2 0x37f7f55 16 0x13a020304013601320131040c02030a]⟩,⟨2,0x4f42c0e55a5d9af2b48f2,0x10120100100,[.raw 2 0x3ddf7df 10 0x136020134020b020306]⟩,⟨2,0x1bd719c4bad7b180e88c4,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x84d077216d7615504cf8,0x1120101000011,[.raw 2 0x17ddff5 25 0x139022404193a0a361e32053101261e230a220c1846032313]⟩,⟨2,0x314fe39727159b2011cbe,0x110101200100,[.raw 2 0x35ddfdf 16 0x1390136012c02030801340222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16310.length) := [(0x2d19c6c6e642b6537c154,3,38),(0xcf9e00464ed9743c2c134,3,39),(0x84e5c393566d9430e8b00,3,40),(0x15b14f47bc3123ba6541e,3,42),(0xb15de9d1ee5a0aad2b3ba,13,46),(0x11fb1272662e5ca3dbdc58,13,57),(0x956e8c0264a9f5814ddc4,13,58),(0x34f318dbf63576dfe706,14,50),(0x33c1e7c8e0a5306a66fc8,14,58),(0x1575e022fdfe4ebc2e7224,15,36),(0x11f8dd1c7f998cf4933e5c,16,31),(0x13fe80f328bcfa7a8e40e6,16,46),(0xa89b72d23c48fb627da2a,16,56),(0x196ec8c8cc76ff76d01196,17,44),(0x34725a05ed5d7649983ac,18,19),(0x3ac919595922cafe5eab8,19,44),(0x324903fadddc5b3f548d4,19,49),(0xf6c075e4d792a8cc69ebe,19,57),(0xa4e7e9a8400763cbe16f0,20,36),(0xb37b6847861250dcd66f0,22,25),(0x2e0f4f92e5892daa7772,22,52),(0x1bc92ef3cdc5e51d6c6d1a,22,58),(0x12933df67b703f60b3bc20,23,34),(0xaa55a61a4472c249e3994,23,50),(0x6c93bdc995942880b4b10,24,24),(0x4af1752be3ac092ab54b4,25,35),(0x385c51e85cdbbf611888a,25,46),(0x59cf366ef956250aed560,25,53),(0x18dd7242e54bc3a9fb8a12,26,52),(0x1344f46d3350969a6e786e,27,50),(0xbd4b772a35033e7efa9b6,29,44),(0x391dd7de9d7c38d9d23c8,30,57),(0x3b4e68cd04498f7f90e25c,31,50),(0x1caefe4939383d3475a8,31,58),(0x940e540f686e1cfa43f78,33,36),(0x32d30452e48b50a9f5110,33,44),(0x877e4224c3d7d704105ca,33,57),(0xfc4e602391f9e6a11236,35,39),(0x2ad40117f1ad8838c2494,36,38),(0x5ec3ae0f6bc5a8c3c3ac2,36,40),(0x2d75ce93a46627edf4960,36,41),(0x4f07d7c77de92a1b49ae6,36,42),(0xb7d2021e85ff76dab117,38,50),(0xca89131b1c55b9266544,38,56),(0x2915bb1ae1996291fcc6e,38,57),(0x7f3b690d387a558e564b,39,44),(0x4efd7cb3bd3df2bbde423,39,53),(0xa8cfff06939fa8330087,39,54),(0x1fae1e0a996ee18b9974a,39,56),(0x2dd69ba05355b66dcd367,39,57),(0xcd20de7351d90f464d32,39,58),(0x25e675cbd6d80c94f23,40,46),(0xadaa3c211455099cefc7,40,50),(0x82e1e36f72c93d51ef82,40,52),(0x2b178ba3764f974799140,40,55),(0x15d9da6d40fa0b38d7e73,40,58),(0x1157be4147524f6e460bc,41,57),(0x724ce8bd1d93c8e44028,42,58),(0x2f3c8c294acf8087db1305,46,49),(0x4c6aa3df49e87797de857,49,53),(0x375cbde35400139f003e62,50,52),(0x2920badafa56bb73bb9eb4,52,53),(0x1794f57e128d55207b8be6,54,54),(0x248c7681c65397b65cb5f0,54,55)]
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
theorem conclusion : AffineWireTree.Solves t16310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16310

namespace W113Vega13.C00.N16313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5b269b9254d8ae3a50,0x12011000011,[.raw 2 0x3df5ff5 12 0x13702013c01350131020308]⟩,⟨2,0x525284ea444813e872,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702013c013a012c06]⟩,⟨2,0x25298fdfb62e761cbe,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1887ad57d11eba83f4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x194da0eb7319c10196,0x1012010001111,[.raw 2 0x1df7f55 10 0x13c013a013306013102]⟩,⟨2,0x4125605bfb46c0ad4,0x1210010001111,[.raw 2 0x1df7f55 6 0x13c02013102]⟩,⟨2,0x27e31b2cbd01f5a49a,0x1110020001111,[.raw 2 0x15fff55 38 0x13c0208e53b02f73a05ee3605ee3101290e280727082602de24501e46190196180a170da41b]⟩,⟨2,0x1e2a4fea66c9ca7ed0,0x1101021010011,[.raw 2 0x177ddf5 12 0x13c01340131060136020304]⟩,⟨2,0x40526b04970167cd8,0x20110101100,[.raw 2 0x3fd775f 10 0x1360203040139020404]⟩,⟨2,0xe50f3ce1731821896,0x121001010011,[.raw 2 0x377ddf5 14 0x13c0132013106013c013a013606]⟩,⟨2,0x68722113f8b189ef0a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c013a012e06]⟩,⟨2,0x3848e3da12be7659f2,0x1001010210011,[.raw 2 0x1f77df5 14 0x13402220401390136012c040308]⟩,⟨2,0x9a2e30d00f0b788e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013a02]⟩,⟨2,0x78fc13bb097d0d4a2,0x1101110200,[.raw 2 0x3f5d5ff 10 0x13a0133012c06013c02]⟩,⟨2,0x154f283ddaf1931f6,0x1121110000,[.raw 2 0x3f5d5ff 38 0x8e53b02f73a05ee3605ee3101290e280727082602de24501e46190196180a170da41b013c02]⟩,⟨2,0x17e3237c1eaf379b68,0x21101110000,[.raw 2 0x3f5d5ff 32 0x1963a01e1364b3502f73201963101290628032728200a14141003db17013c02]⟩,⟨2,0x2ca14133f94c11fcd8,0x10120101100,[.raw 2 0x3ddf75f 12 0x136020304013c0134013106]⟩,⟨2,0xad503e98cddad616,0x1001010101112,[.raw 2 0x1f77757 10 0x13c013a012e06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16313.length) := [(0x10704bc683ae6897838,1,17),(0x3ea09e14f5f9abbfcc,1,18),(0x5983e5457f7fe5ec58,3,38),(0x18b0b01ac232516d06,3,39),(0x5f7a88b0ad8ca97d0,3,40),(0x194c90229c2a23618,3,41),(0x20638f50af81e975a2,3,42),(0x14abf124f0d65ce0750,13,46),(0x91316d33d142c7df5e,13,57),(0x9ac2074f904421b0be,13,60),(0x4ea3aacec8b9994d1c,14,59),(0x123a2520f09c589bfb0,15,36),(0x2d8f29d0861f55b0d4,15,46),(0x840cb3d6a548d6a764,16,36),(0x13f39029b00453e5574,16,46),(0x5380173fb0b40faf20,16,47),(0xa30dc35ddc9e5a766e,16,51),(0x7b7e529d10017a0116,16,56),(0x76066eb2a7180788e0,17,44),(0xc2698fa67b1b60ae2,17,53),(0x58031a1d9886548cf4,17,57),(0x1c6977ef65368fe19fc,18,34),(0x6a914493da10daf994,18,35),(0x385debad727bd2088,18,50),(0xd719674f4464691c8e,18,59),(0x517ff9ca83a05b4262,19,57),(0x14faf63ec8980b7a19c,20,36),(0xb835dae828c2faf90,21,60),(0x8be785849a106466d0,22,60),(0xc1010af4486cde38c2,23,50),(0x7143448eedb2f797c,24,46),(0x7046f3913f9b533a2e,24,53),(0x4546f6e22586b2af28,25,53),(0x1068e4d21b37c5931d2,25,57),(0x1af1b385e9fb87aab74,26,59),(0x9d49ac6981b62fd3b8,28,59),(0x53c47015a5cf0d1ea8,29,36),(0x2ae3dcaa5c94048f68,29,49),(0xe44283e451fb512426,29,59),(0xe90dcdfe4d9dd6e80,30,57),(0x3ea5c55b63240e99f8,31,34),(0x248cdf66e09d644a36,31,50),(0x2c5df7618b33837358,31,57),(0x2fef3c2d67a72f53b8,32,36),(0xf7bd3506baafd937e8,33,36),(0x962cd8bc323de263e2,33,44),(0x149be1d227f8213c640,33,57),(0x7146d318c44d39502a,33,60),(0xad18622aeacb593b8,34,40),(0x8e65f945a7fedc8aa,34,46),(0x2ae7a0153438ca92a6e,35,46),(0xef14075b51ce7dd3c,36,38),(0x1f4b648945eaf0a842,36,40),(0x3044105e57d5c4d940,36,41),(0x104dc2553220978275,38,57),(0x11641e187e347037fe,39,50),(0x3f7e900fd9f751ce1,39,53),(0x88f9a06bf4e0549bf,39,57),(0x49fe22311bce6ba45,40,57),(0x200648c65f7f662d8,40,59),(0x69a2964eca053641e,40,60),(0x1ce7c761d3ff815c648,44,53),(0x5a06b1a6d5e0d5c4be,46,53),(0x11f08ffb96d3a3de58f,47,47),(0xfcc52e0556a2c1bd5a,47,55),(0x68160339096dcbbb6a,47,59),(0x8648d2b533e92098a,47,60),(0xa573d4ac0c9e2ffb30,49,49),(0x16638e2f3224961986,50,54),(0x1d0c337e3e660e887ab,50,56),(0xccd5a9ceb62a27ea79,51,54),(0x1191aecec83de38830b,51,59),(0xb2e1234a46c7dc905,53,59),(0x3e3ac25669b0a5c8397,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t16313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16313

namespace W113Vega13.C00.N16315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2341d79bfd36759085c,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x49b6760a27e441e46ae,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x10b4aae335dcf1d6c06,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x591443491d6aaad9dc,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x25655f2000eefc579a8,0x1112001000011,[.raw 2 0x15fdff5 21 0x13902053b053305310a220220021f06180a030f11]⟩,⟨2,0x6998252174834fc0a9e,0x110101000120,[.raw 2 0x35ddfdf 10 0x13d0201340222020306]⟩,⟨2,0xf54d23758eac4bca52,0x110101001120,[.raw 2 0x35ddf5f 10 0x13d0203040134022204]⟩,⟨2,0x2425abbfd53af82323a,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02053d0f390538053705330a321e230c1808101e031915]⟩,⟨2,0x632cf67ef001ad3f54,0x120101011001,[.raw 2 0x37ddd7d 25 0x12f020304053d0a3905360534053305321423061804100f13]⟩,⟨2,0x18fcbbccf07addc7634,0x21001010011,[.raw 2 0x3f7ddf5 12 0x132020136020c020b020308]⟩,⟨2,0x4d3cb907aaeb8ec348,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x229418a65b6a7fc303a,0x1001010110021,[.raw 2 0x1f775fd 10 0x134022204013d020304]⟩,⟨2,0xd9a10f92bb93db86ae,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x9b099193fb659832cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013a02]⟩,⟨2,0x24e27520194998e9808,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x16035f8ac1d77eb55c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x1a6d23a8185eab44906,0x20110100100,[.raw 2 0x3fd77df 10 0x1360201390204020306]⟩,⟨2,0x1b0ec5984ab59ac7284,0x20110101100,[.raw 2 0x3fd775f 10 0x1360203040139020404]⟩,⟨2,0xbbffd3aaabb6b7304e,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xbefb1ff003a953e628,0x110101200100,[.raw 2 0x35ddfdf 16 0x1390136012c02030801340222020306]⟩,⟨2,0x1038bbcbd23bba9a4c2,0x1001210100110,[.raw 2 0x1f777d7 23 0x53d053c0a3905340a2e0a24061804100f11012f020304]⟩,⟨2,0x102056e9f3e0dd0bf5e,0x1001210101110,[.raw 2 0x1f77757 23 0x53d053b053a0a390a2e0a240618041014030f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16315.length) := [(0x31945631730f58e6d5c,3,30),(0x145116b479a92a41064,3,39),(0x374dac8b6fd62d83380,3,40),(0x6ee8fc31ae789428e38,11,26),(0x7f2253cfa0d03b875ac,11,33),(0x27362ce672c82baf600,13,51),(0xbc02d418f8c1ffd547e,13,57),(0x1b03cebe51cbdab80e90,14,34),(0x355e460327e3cc69e88,14,59),(0x2853f071004de22584,16,22),(0x2f1f869d5a0bc341238,16,31),(0x7661eccfddf07e61210,16,46),(0x5ed5aae09c3879392b6,16,54),(0x80433f64224f733cc98,16,56),(0x20128bc1a656a1024a4,18,50),(0x3dd3169c4a7250f7e4c,18,53),(0xe56583abc623610ecde,18,61),(0x71b41dce3bf74f779a4,22,36),(0x203ca4eac4196c3e7b4,24,24),(0x4455015da58f2636b34,24,53),(0x4b7ad9556729f4f93a6,24,60),(0xc236bf279e6170f8e58,25,34),(0x15c23aeecba3daabc0c,25,57),(0x3201b34c56d29a8c6d0,26,26),(0xcb2bfb45d6f247fda04,26,35),(0x6a1b31a3cdc9b4b0508,26,52),(0x43b7a1d9e5835b6a3e8,29,44),(0x43aa457ae390f8a09f4,29,56),(0x293cd7cbb6265d14ad0,30,57),(0xb11ef58df72db8d5fa8,31,47),(0x27ad5e1fbe854e2ac80,31,50),(0x3f6b9c0266d284e7386,31,57),(0x1e5a0353950c0eb8528,31,61),(0xeb4fbe4e887adb1f000,32,36),(0x211ac6a588cf70613da,32,46),(0x32607a72b13f1d1e07c,32,59),(0x80ce3ef23df4a83fab0,33,36),(0xad9ee2a8f31277e6aa,33,47),(0x4d70307fd6d66f984e2,33,57),(0x1eaf802798ed0fb25b0,34,38),(0x7ad57f8851540e2d58,34,42),(0x2671a84e79c4f5101400,34,44),(0x599f9debafdce9c7cf6,34,45),(0x50e1e1881ad59412734,35,40),(0x6181527eb5feb8633b4,35,46),(0x3f7e212e727cae6993e,36,38),(0x1f9dd50da79642bee8,36,40),(0x1acb3547bd9287e8357,38,57),(0xc82e2bba2357c4e1e5,38,59),(0x58302ee8934c4fe9f8,39,54),(0xc4fcf7e19af747e1f6,39,57),(0xecfdc40a093a0adb0e,39,61),(0x2e4142e633e164e512,40,47),(0x24e022c3bd0fa5e187,40,54),(0x99e785d0c65ae9f732,40,59),(0xa87b806215d0721d8a,41,57),(0x2d070a9b6db9eb92111,44,46),(0x331352d918da9c8f19,44,53),(0x144dfdef5bec81cd24e,45,50),(0x13ca686ad5f3ec1665f9,45,51),(0x1cef788f54b859f26113,47,47),(0xfb2d325cdce65bb0299,50,59),(0x3785086b4cc7177e5e4,51,56),(0x10895099f9b8742b3be4,53,59),(0x90d94e73d8727a7896e,54,54),(0xa0e92067a9f10c57f35,54,55),(0x9025eacabd674d1cdd5,55,55),(0xf780270706f64a87bc,55,56),(0xd4f8de61ce8b6762244,60,60),(0x484d2f40f0bd5c80f88,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16315

namespace W113Vega13.C00.N16316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x11bb2297256fff42f5f22,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x207fd0734a9c67f4ee278,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x32387fd5b9ad10a8143b8,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0xcc8ba785a2f0cc8a92ba,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x9ea10eea84ea55b445c6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x10422a3f58fe9c31d5a60,0x1001010211001,[.raw 2 0x1f77d7d 21 0x13d020a3c0a390538052e052c0221022006100f11]⟩,⟨2,0x398d66111a54bee9219dc,0x1001010111002,[.raw 2 0x1f7757f 14 0x13d0201390133012c022402030a]⟩,⟨2,0x12cd99d6de0cb62dd6458,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x7caafd24e984788cd55c,0x110101000112,[.raw 2 0x35ddfd7 14 0x1390133012c022402030a013d02]⟩,⟨2,0xc19df2efc4528425d9da,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13c02012d020c020306]⟩,⟨2,0x444325f531439ed6002c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c020c04012d020304]⟩,⟨2,0x303b718059e16b9da2ac8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x15964242ea40b94aced38,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xa1a8eb27983f6fc5ebc2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x2f7b27a8bc28f13b494,0x20110101100,[.raw 2 0x3fd775f 10 0x1360203040139020404]⟩,⟨2,0x42ad7b2b0c54c91bf0da,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x2c0de0aa68609d8a94ec,0x21001010011,[.raw 2 0x3f7ddf5 12 0x132020136020c020b020308]⟩,⟨2,0x29d86d892df8225f21b82,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0x6d483efcd01e39c368c8,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xc7682be10720b48cb846,0x110101200110,[.raw 2 0x35ddfd7 21 0xa3c0a390538052e052c0221022006100f11013d02]⟩,⟨2,0x2d3d67920f0062cebb00,0x10110200110,[.raw 2 0x3dd7fd7 14 0x136020104013d0139012c020308]⟩,⟨2,0xf955144e0b7efde91270,0x10110201110,[.raw 2 0x3dd7f57 14 0x1360203020106013d0139012c06]⟩,⟨2,0x872722ff9829cd6d8084,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16316.length) := [(0x18218377dbc8cc72cb1570,3,15),(0x1226ad54171fe538e6870,3,38),(0x1ddc22a38ca19c4d8a8892,11,44),(0xa8efb44a8530e8810ba4c,13,46),(0x1f90583868c38ef29ebe,14,46),(0x805faddfc9407551831a6,14,51),(0x542e1eae5778f1a369af0,14,57),(0x8ca6a94d04b809e843084,15,36),(0x5a619ddd9868df1496128,15,46),(0xb6e73701caa9b8cf074b2,15,57),(0x588bd5c8b3455636ef87c,16,31),(0xd4e685ce1cba2795cef6,16,47),(0x604a8360634d972d227aa,16,54),(0x3db41044eff3ffaa54fb8,17,44),(0x17b022ace97b69ed6411a,17,53),(0xe4900fe039b4e8abd88a,17,59),(0x509483dff029517af950,18,35),(0x3467ae43aec0d9d4d46ec,20,36),(0x60df83437e430edb08040,22,36),(0x27fbc194d223f2f7f0f5a,22,56),(0x2dfaa4f290ca909a8f48a,22,59),(0x1fde933d4e736c0d05e6,23,50),(0x3b31164ddb711be49f84,25,35),(0x9cfdd424fa93d278601a4,25,57),(0x1085dd3303b8df1f52158,26,26),(0x21dd9f9251b1949b47798,26,35),(0x99ab5f46e77e5620b49c0,26,44),(0x79c0e11a835c7c9afeec,26,61),(0x7b35a8e41574171b864d0,28,59),(0x3d21f62fe0f9c8d135666,29,44),(0xa3bb1f1150e468275844,30,57),(0x8f2b7a8b4a1506940683c,31,47),(0x99a8848ede711301d41f2,31,50),(0x57371a4ffd730acef3e5c,33,44),(0x969ea8f8ee20a231354bc,33,52),(0xeb6cd0b11f9cf6bad091a,33,57),(0x209b09edc8cd6a8376e6,34,38),(0x37cfa1da5c34ab542e80,34,39),(0x6eccbb9901695fd65ac4,34,40),(0xf8604ca9d5ca7f0902788,35,35),(0x1bca3c0f49ce06f135bac,35,39),(0x1c315c2c36329b10952e3e,35,61),(0x30cb2df6a85b6d2762aea,36,38),(0x8ad630915669443d19c2,36,40),(0x1c0088ffe4bec7c72bc4,36,42),(0x4089685b384d464504e86,36,48),(0x13876dd6e01ea4a21bd70,38,57),(0x133c87a7a9e9007665a4,38,59),(0x8fb1853269db933db076,39,50),(0x50f1f823d7f9fbd4c70c,39,57),(0x1adef69397c31a7bdf6c,39,60),(0x1306c5e079b98f5c49a4,40,59),(0xfcb198d70d3fc8e2ff79,41,57),(0x178d49a0ebca1980937f,42,51),(0x3f0b43d08c5af791764d,42,57),(0x1184916d3b91cadb8f78e5,44,53),(0x2ee97676ad3bd87922561,44,57),(0x34178839a1a23d1dd42a5,46,51),(0x238b736433477f6b1baf8,46,54),(0x13b6295f7228cd6aebc975,47,47),(0x5f7433265cca22ae238cd,50,59),(0x458a858b1e4a33ead0009,51,59),(0xa78e69525da043603749f,52,53),(0x32093dc74ae19476d623c,53,53),(0xc7bf24a443acb394b4928,53,59),(0xd2a790f723cd9e6a16e11,54,54),(0x3aebe36b3a31c6ebbf9c6,54,55),(0x869b08d5e692b9acc9ec0,60,60),(0x133085217cca3f08d22d05,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16316

namespace W113Vega13.C00.N16318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x8b3f29e97623e8280c8,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x34d07a231a754a71594,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013b020404]⟩,⟨2,0x6020990b449beae07f4,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0xe5ec7b499854f1be3a,0x1121001000011,[.raw 2 0x177dff5 10 0x1390201360204020306]⟩,⟨2,0x563c97fb6820f413e8,0x1121001001011,[.raw 2 0x177df75 10 0x1390203040136020404]⟩,⟨2,0x16fa50fe71aee3eb9b8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x10eb7e6d17a4e18044ac,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2d1689bffca9527858a,0x110201001011,[.raw 2 0x35fdf75 34 0x13c0203044b3601c83564344b2e4b2c032a02293224141b019618280f320d04a619]⟩,⟨2,0x4f5e71d723e6242d008,0x20110101100,[.raw 2 0x3fd775f 10 0x1360203040139020404]⟩,⟨2,0x2a0be4b72304967a956,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,0x1f147872b582410db2c,0x20110110100,[.raw 2 0x3fd75df 10 0x1360204040139020304]⟩,⟨2,0x71b1aa3cb59f0dbc58a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x4150a7ed01ceaf6e2fa,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x3ce97bdca2a97144f58,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x32de8113224737a7c54,0x1002100110100,[.raw 2 0x1fdf5df 10 0x135020137020b020306]⟩,⟨2,0x30772c1e5c33fd2e9a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350203040137020b04]⟩,⟨2,0xcf9384fb414e36f574,0x2001011010011,[.raw 2 0x3f75df5 6 0x13402013b02]⟩,⟨2,0x93f072ebd270d13038,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0x1b486b407d7c2f876e8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x23fb21afe7e496de16,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩,⟨2,0x1446cd6258d29dfc6fa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x1daf6703f8e81a6bfe2,0x112110100,[.raw 2 0x3fd75df 14 0x1360134012c0203080139020304]⟩,⟨2,0x4bf137c85b4eac02c3a,0x110101200100,[.raw 2 0x35ddfdf 14 0x13b013801310601340222020306]⟩,⟨2,0x1e41d4078d0ba31532e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1830e42f1b0049d40b8,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x1efe2b23bfa9c524e8a,0x110120101100,[.raw 2 0x35df75f 10 0x136020b020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16318.length) := [(0x3408c82b029b5212dc0,1,18),(0x4aabcea342d37f611a8,3,38),(0x1667a5ced52d0f2781e,3,40),(0x231271b036da3299d2f8,13,47),(0x77734d9f645a82b730e,13,57),(0x1b2d5a395feb80d07bc,14,57),(0x66293bff2831bb50cd2,15,47),(0x8ff0eda23fd3cd6dd0c,15,56),(0xea28aeaf8f29a34e70a,15,59),(0xb770a531af09f37644,16,18),(0x1cbf53aea596fdff45c,16,45),(0x8cdb808a62268acde34,16,46),(0x621d814390d6ff026a6,16,56),(0xd9005874090a9d15426,16,59),(0x2582ed71bdc462ef5eb6,17,44),(0x284776d6353bbb374ae,17,50),(0x6d78f76dc3a99067fd6,17,57),(0x43b3d5cb1a0ee9ef1d0,18,33),(0xd014b2ea8d8f9f4d1cc,18,35),(0x7c4e6c1aa36022cf4b4,19,35),(0x1761f12cc3640dcedd3c,23,35),(0xd14a5107d66035bcd64,23,50),(0x16269fc0bc6381208dc8,24,24),(0xe6ac4069407fde7bc,24,39),(0xaa31dd278cfd8091442,25,60),(0x1dd9b37dbec0431b5ce8,26,35),(0x22c8c418671b7bbc4c4,26,36),(0x28abe7804a843175e388,26,45),(0x648ea3d3dfdd22ea6f6,26,52),(0x114be737a0105b1d8b2a,26,60),(0x128e58d563e5d86311d6,28,60),(0x9a1175e680eaee7e0a6,29,56),(0x18cedea59dd8dd99d8a,30,60),(0x310030aaa52f6e7eb1bc,31,35),(0x1a3666e4f707017b8a7c,31,59),(0x2102e21f68e01d1ad9f8,31,60),(0xce035ee34f6a3821f06,32,56),(0x234cbe9ed8b78fede08,32,58),(0xb633468fada6fbef6cc,32,60),(0x16e4f2c331e0e2fd2a4,33,44),(0x7df193d0e22e72c3b84,33,52),(0x5f3f4a1fdfe0b2cfb7c,33,56),(0x17844b9c2144187acbd6,33,57),(0x23f25570558b67c0020a,33,60),(0x1aa766ea60dc6b63a88,35,41),(0x2a68ce50ba0cdb6008a,35,42),(0x37fdf18e9c511dc69,39,39),(0x13bc3b70f04da7720a4,39,50),(0x1debb36b1f439de072c,39,51),(0x127a0ba9b90cfa050bc,39,53),(0x27f76c9df22433ea6b9,39,57),(0x2231e68bcdcb9241987,40,51),(0x347145833998734c1c2,42,60),(0x17d963d195794fbaa5ed,44,50),(0xbcdb783ac45bd4d558a,44,53),(0x1711b0de5e9bdd544eaf,44,60),(0x4210ed2778e4a1305dde,45,51),(0xa60991f46b680a6ec35,46,60),(0x130dcc54cd719b5f1d44,48,52),(0x315c055d85bb570241de,50,52),(0x292b5867928d4ad55628,50,56),(0xd081af6202175adc249,50,58),(0x19c3efafc17053af422,52,53),(0x2e1f629a663e13c817d7,52,57),(0x2dc32a7c78c56399ef60,52,59),(0x24d487cc987a05be9528,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16318

namespace W113Vega13.C00.N16319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,27828,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013b020404]⟩,⟨2,0x1f3c7,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,60128,0x11021000011,[.raw 2 0x3d7dff5 10 0x13702013c0224020b06]⟩,⟨2,73484,0x110101000211,[.raw 2 0x35ddff5 14 0x1390133012c022402030a013c02]⟩,⟨2,0x1ed18,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013c02]⟩,⟨2,1366,0x20110100100,[.raw 2 0x3fd77df 10 0x1360201390204020306]⟩,⟨2,0x26337,0x20110101100,[.raw 2 0x3fd775f 10 0x1360203040139020404]⟩,⟨2,57533,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13602030401390134012c022202030a]⟩,⟨2,39597,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,13340,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,75115,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013b01380131020308]⟩,⟨2,14898,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,37098,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,28080,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,82303,0x1001010111200,[.raw 2 0x1f7757f 14 0x13c0201390133012c022402030a]⟩,⟨2,78584,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16319.length) := [(1571,0,0),(2747,0,1),(3155,0,2),(3317,0,3),(3631,0,4),(3205,0,5),(3335,0,6),(3109,0,7),(3253,0,8),(3198,0,9),(3795,0,10),(3351,0,11),(3413,0,12),(1310,1,1),(2728,1,2),(3318,1,3),(3012,1,4),(3521,1,5),(4166,1,6),(2304,1,7),(4035,1,8),(3789,1,9),(3778,1,10),(3600,1,11),(1458,1,12),(0x4a876,1,56),(0x2b81a7,1,57),(1074,2,2),(3294,2,3),(2570,2,4),(3584,2,5),(2750,2,6),(3608,2,7),(3681,2,8),(3626,2,9),(4708,2,10),(3404,2,11),(1904,2,12),(1639,3,3),(3298,3,4),(3295,3,5),(3289,3,6),(3303,3,7),(3288,3,8),(3332,3,9),(3312,3,10),(3311,3,11),(3292,3,12),(0x1b994,3,13),(0x523ef,3,15),(0xba097,3,16),(0x70387,3,18),(0x96f60,3,19),(0xc1511,3,32),(0x1a6833,3,35),(4568,3,40),(0x14dd5a,3,45),(0xaf0d5,3,47),(0x19b39e,3,52),(0x3d902a,3,57),(1405,4,4),(3535,4,5),(1586,4,6),(4572,4,7),(2876,4,8),(2982,4,9),(4816,4,10),(2894,4,11),(4116,4,12),(1576,5,5),(4180,5,6),(2744,5,7),(3533,5,8),(3473,5,9),(2561,5,10),(3541,5,11),(2807,5,12),(1285,6,6),(3768,6,7),(4006,6,8),(3857,6,9),(3202,6,10),(3461,6,11),(2358,6,12),(1357,7,7),(2811,7,8),(2874,7,9),(3800,7,10),(3190,7,11),(4026,7,12),(1874,8,8),(3602,8,9),(2207,8,10),(3423,8,11),(2753,8,12),(1710,9,9),(2655,9,10),(3290,9,11),(2895,9,12),(1017,10,10),(3146,10,11),(6004,10,12),(1540,11,11),(3100,11,12),(0x17af33,11,34),(0x139170,11,35),(0xa3db7,11,46),(0x13e026,11,51),(0x1320dd,11,59),(1506,12,12),(0x9605d,16,56),(0x49689,16,59),(0x4028f,18,35),(84765,18,36),(86952,18,50),(0x49dd9,24,35),(65061,28,36),(65006,30,36),(0x677ee,31,35),(0xe8ef3,32,36),(0x24210,32,57),(0x2ab5b,33,36),(2119,33,40),(3789,33,52),(0x200465,34,36),(20980,34,40),(53444,34,45),(0x1f356f,34,52),(19310,35,44),(0x1cb84d,35,46),(0xba83b,35,47),(0x6c469,35,59),(0x61bf5,36,46),(0xa44a4,36,47),(49423,36,56),(0x18a66e,36,57),(0xaaac1,36,59),(31971,39,46),(17638,39,47),(37931,39,57),(10583,40,50),(6312,40,51),(0x6fc99,44,44),(0x22134,44,47),(0xef036,44,57),(0x101a24,45,51),(0x43e59,45,57),(0x4b4f6,46,52),(0x25876,47,52),(0x39582,47,55),(0x93220,47,56),(0x1de603,47,57),(0x1b1d1,50,52),(0xa9954,50,56),(0x40078,51,52),(0x214289,52,57),(0x5a999,55,56),(0xfd35a,55,59),(0x6a8ba,56,57),(0x2f05b,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(565,![40,-17,5,0,26,-17,-36,27,-18,-18,5,24,25]),(72,![1,19,37,0,14,-5,22,-16,-9,-9,-40,-7,36]),(59,![8,-25,-5,0,30,-16,-25,22,-26,-17,33,-8,40]),(1402,![8,13,17,0,31,-19,11,6,-6,3,-40,17,16]),(559,![14,40,4,0,-37,17,-40,38,-1,2,-16,-5,25]),(1197,![36,24,-6,0,6,-21,26,30,-17,-23,7,-37,-40])]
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
theorem conclusion : AffineWireTree.Solves t16319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16319

namespace W113Vega13.C00.N16322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ddc1,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a02013801350131020308]⟩,⟨2,54912,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,90829,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x27629,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x25ee4,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x230e6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,91377,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013102]⟩,⟨2,993,0x1110020001111,[.raw 2 0x15fff55 10 0x13a0201390131012b06]⟩,⟨2,64333,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,8990,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c020b060136020304]⟩,⟨2,86828,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013a02]⟩,⟨2,19157,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16322.length) := [(8315,0,0),(14801,0,1),(14358,0,2),(14993,0,3),(15519,0,4),(15459,0,5),(15301,0,6),(14418,0,7),(14757,0,8),(14756,0,9),(15172,0,10),(16321,0,11),(15550,0,12),(7452,1,1),(15447,1,2),(15582,1,3),(14953,1,4),(15122,1,5),(15793,1,6),(15028,1,7),(15140,1,8),(15208,1,9),(15674,1,10),(14493,1,11),(0x4a9c14,1,12),(0xecaa7,1,17),(0x7e619,1,18),(81814,1,24),(0xb26e5,1,44),(0x13aad3,1,47),(0x4bc15,1,49),(0x148ec4,1,54),(8306,2,2),(15317,2,3),(15131,2,4),(14767,2,5),(16133,2,6),(14986,2,7),(15297,2,8),(15382,2,9),(14758,2,10),(13901,2,11),(16138,2,12),(7471,3,3),(15314,3,4),(15153,3,5),(14658,3,6),(15596,3,7),(15429,3,8),(15335,3,9),(14778,3,10),(0x407da1,3,11),(15288,3,12),(0x58105,3,13),(0x7fbad,3,16),(0x566c61,3,35),(98884,3,39),(0x27a4d,3,44),(0x2ce35a,3,52),(0x363a8f,3,54),(0x1d909b,3,58),(0x18b463,3,59),(7574,4,4),(15233,4,5),(15602,4,6),(14783,4,7),(14982,4,8),(15036,4,9),(15365,4,10),(15212,4,11),(15309,4,12),(7627,5,5),(14972,5,6),(15115,5,7),(15178,5,8),(15228,5,9),(15388,5,10),(15949,5,11),(14703,5,12),(7642,6,6),(15115,6,7),(15250,6,8),(15111,6,9),(13917,6,10),(14764,6,11),(17033,6,12),(7748,7,7),(15447,7,8),(15512,7,9),(16088,7,10),(15261,7,11),(13622,7,12),(7618,8,8),(15309,8,9),(15471,8,10),(14650,8,11),(14883,8,12),(7617,9,9),(15269,9,10),(14718,9,11),(15132,9,12),(7389,10,10),(15685,10,11),(15074,10,12),(7578,11,11),(15149,11,12),(0x1b9c24,11,36),(8020,12,12),(0xfaa2e,12,46),(0x663a7,12,57),(0x21622,13,36),(0x2cb0f,13,46),(0xb0091,15,36),(85896,15,46),(0x268f5,16,35),(0x98223,16,46),(0x81f65,16,56),(0x1c336,18,59),(0x5093b,24,35),(89815,24,58),(0xccd0d,29,36),(71924,31,50),(0x1839b4,34,36),(0xe49b7,34,56),(26273,35,39),(0x101516,35,46),(0x114dc7,35,49),(0x2f760c,35,51),(0x4aec0,35,57),(0x102b60,35,59),(22440,36,38),(15979,36,39),(63027,36,49),(0x2775f3,36,50),(0x31b76,36,51),(0x9329a,36,54),(0x5c68a,36,55),(1285,38,46),(58086,39,50),(10996,39,53),(647,40,46),(0x1ae16,44,49),(0x846e3,45,50),(0xb3f72,46,49),(0x51806,46,52),(0x76f89,46,54),(0xd7da2,47,55),(0x4a946,47,58),(0x12440f,48,59),(0x11a478,49,50),(0xfd058,50,58),(0x1f8f2a,50,59),(0x5adca,51,55),(0x4c6ab,51,59),(0x10423f,52,58),(0xe6296,53,59),(74462,54,55),(8044,55,55),(0x5b641,57,58),(0xac4f2,58,58),(0x6700f,58,59),(0x613e7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85696,![1,-1,-4,0,0,1,-3,2,0,0,2,2,-4]),(103,![10,-7,-40,2,-4,15,-34,20,0,-2,19,23,-38]),(2254,![8,-13,-12,10,-3,18,-7,15,-11,-12,5,-40,18]),(1228,![40,-10,-16,-6,11,7,8,-24,-14,-12,-6,22,21]),(913,![2,25,3,-22,13,3,-40,27,10,0,-37,9,30]),(0x3bf67,![2,3,0,-3,-3,-3,0,2,-1,-2,4,0,1])]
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
theorem conclusion : AffineWireTree.Solves t16322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16322

namespace W113Vega13.C00.N16323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f57d,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,91968,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,69323,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,73159,0x1110010001211,[.raw 2 0x15f7f75 12 0x13a02013801350131020308]⟩,⟨2,0x26aa1,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x272e7,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013102]⟩,⟨2,22676,0x1120100111100,[.raw 2 0x17df55f 8 0x13b020404013702]⟩,⟨2,70714,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,23336,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,63480,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013a02]⟩,⟨2,22410,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,0x1c3f2,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013b0137012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16323.length) := [(2366,0,0),(2605,0,1),(2338,0,2),(4038,0,3),(3797,0,4),(4502,0,5),(3149,0,6),(4105,0,7),(3243,0,8),(3148,0,9),(4205,0,10),(3432,0,11),(3590,0,12),(1933,1,1),(4909,1,2),(3840,1,3),(3545,1,4),(3188,1,5),(4156,1,6),(3020,1,7),(4068,1,8),(4173,1,9),(3753,1,10),(4541,1,11),(2682,1,12),(0x77b77,1,18),(0x84f0b,1,24),(20766,1,44),(0x15c176,1,47),(0x22c4e0,1,59),(2825,2,2),(3157,2,3),(3769,2,4),(2464,2,5),(4309,2,6),(2877,2,7),(4524,2,8),(4575,2,9),(3047,2,10),(4634,2,11),(3272,2,12),(1699,3,3),(4078,3,4),(3804,3,5),(3957,3,6),(3816,3,7),(3758,3,8),(3618,3,9),(3177,3,10),(0x39fe66,3,11),(0x77b9eb,3,12),(0x4c8fb,3,24),(0x255775,3,35),(61418,3,39),(13463,3,40),(0x25800c,3,49),(0x392bfa,3,52),(0x368d49,3,54),(0x1ef3c5,3,57),(1767,4,4),(3711,4,5),(3336,4,6),(3658,4,7),(3698,4,8),(3627,4,9),(3942,4,10),(4277,4,11),(3373,4,12),(2359,5,5),(3155,5,6),(4425,5,7),(3068,5,8),(3055,5,9),(4001,5,10),(2680,5,11),(4274,5,12),(2222,6,6),(3372,6,7),(3860,6,8),(4061,6,9),(3582,6,10),(3999,6,11),(3949,6,12),(2311,7,7),(3180,7,8),(3061,7,9),(4140,7,10),(2241,7,11),(3693,7,12),(2003,8,8),(4093,8,9),(3629,8,10),(4586,8,11),(3317,8,12),(2086,9,9),(3524,9,10),(4611,9,11),(3328,9,12),(1680,10,10),(2801,10,11),(4435,10,12),(2949,11,11),(3666,11,12),(1569,12,12),(0x11c43c,12,46),(0x28925,12,52),(0x117d79,13,36),(53078,15,46),(4617,16,36),(0xb8111,16,46),(0x5bf54,16,56),(0x2b007,24,46),(88383,24,56),(0x39ed4,24,58),(0x44797,29,36),(0x755ac,31,50),(0x2ac164,34,36),(0xac3fb,34,46),(0xa38a6,34,56),(0x2b765e,35,51),(0x10d59e,36,43),(0x36621,36,48),(72140,36,50),(0xc2a7b,36,51),(0x9ff3b,36,54),(0xa8b8a,36,58),(0xa2e25,36,59),(5880,39,50),(0x1a5df,43,58),(0x62b33,44,59),(0x1ae76,45,50),(0x19ab17,46,49),(74779,46,50),(0x1f8647,46,52),(58359,46,54),(0x2e54c,46,57),(10504,47,55),(25415,47,58),(0x19c0d1,49,50),(0x1bd081,50,52),(0x62396,50,55),(0x65b4f,50,57),(0x7ddb1,50,58),(0xce318,51,55),(0x20c96,51,56),(0xe5397,52,53),(0x1fba5c,52,58),(37846,52,59),(0x18d4c,53,56),(0x4c24f,55,55),(0x28349,55,56),(0x1058d8,55,58),(4048,56,59),(0x119842,57,59),(0xe2449,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(527,![31,-22,-40,2,1,31,-23,14,-15,-16,11,-11,3]),(0x1ba17,![1,0,0,0,0,-1,0,-2,1,1,0,4,-1]),(177,![10,3,3,-4,2,-15,4,-23,10,13,-4,40,-6]),(36085,![4,0,-2,0,2,-1,-3,2,0,-1,-1,1,1]),(488,![40,-4,-18,3,16,-14,-33,22,4,-13,-6,6,12]),(1097,![4,-20,0,17,-21,11,-17,6,-6,-6,27,13,-40]),(598,![0,0,0,4,-1,1,0,0,-2,2,-1,1,2]),(296,![4,1,0,-40,9,-12,4,-5,22,-19,12,-15,-24]),(697,![14,-20,-28,13,-10,8,16,19,-14,-13,14,-40,16]),(430,![40,34,-13,-28,3,-10,-29,21,7,1,-25,-3,40]),(876,![6,-1,12,-22,-11,-2,-29,22,0,-2,17,-20,-40]),(1058,![5,16,16,40,-24,-22,-18,16,-23,-3,29,22,13]),(34416,![1,-3,0,3,3,3,-4,0,-4,4,-3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t16323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16323

namespace W113Vega13.C00.N16329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x74acf99,0x1001010121110,[.raw 2 0x1f77757 12 0x13d01390132020c08012f02]⟩,⟨2,0x19e25d3,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x2164466,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x98a1eb4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2dfe23f,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013d01390132020c08]⟩,⟨2,0x9d17d85,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013d0132012f020c08]⟩,⟨2,0x15f6da,0x1020110101100,[.raw 2 0x1fd775f 14 0x136020c020306013d0132012f06]⟩,⟨2,0x882bda,0x1112010000111,[.raw 2 0x15f7fd5 12 0x13d0130012f06013a020304]⟩,⟨2,0x96dc69,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0x36d7ae,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013d0139012f020c08]⟩,⟨2,0x4bd1983,0x12011000011,[.raw 2 0x3df5ff5 12 0x13702013d0135012f020308]⟩,⟨2,0x5d47fe3,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x33854d5,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x3b40ccf,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0xe29947,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,0x2a8574e,0x10120101100,[.raw 2 0x3ddf75f 12 0x136020304013d0134012f06]⟩,⟨2,0xd39418,0x1110210001111,[.raw 2 0x15f7f55 14 0x13d0130012f022402030a013a02]⟩,⟨2,0x1d5fe64,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13a02013d0130012f020308]⟩,⟨2,0x141bcd0,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13a02013d0130012f022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16329.length) := [(0x3fed0,0,0),(0x7fec7,0,1),(0x7fe1a,0,2),(0x7fd49,0,3),(0x7fda2,0,4),(0x7fbc0,0,5),(0x7fe67,0,6),(0x7fcbc,0,7),(0x7fd33,0,8),(0x7fd1e,0,9),(0x7fcef,0,10),(0x7fd84,0,11),(0x7fe59,0,12),(0x3ff3b,1,1),(0x7fae3,1,2),(0x7fe0b,1,3),(0x7fb47,1,4),(0x7fad8,1,5),(0x7fd1c,1,6),(0x7ffc3,1,7),(0x7fd1d,1,8),(0x7fc51,1,9),(0x7ffa8,1,10),(0x80012,1,11),(0x7fd59,1,12),(0x3ca13ab1,1,44),(0x25e5ea5f,1,57),(0x3fc50,2,2),(0x7fc80,2,3),(0x7fa9e,2,4),(0x7fe79,2,5),(0x7fa49,2,6),(0x80118,2,7),(0x7fcf2,2,8),(0x7fd9c,2,9),(0x7ff99,2,10),(0x7fe6d,2,11),(0x7fa9c,2,12),(0x3fca2,3,3),(0x7fd57,3,4),(0x7fced,3,5),(0x7fcc2,3,6),(0x7fe80,3,7),(0x7fc04,3,8),(0x7ffcb,3,9),(0x7fc5f,3,10),(0x7fb7b,3,11),(0x7fcfe,3,12),(0x1c3f69552,3,35),(0x4c84167d,3,57),(0x39c8225a,3,59),(0x3ff21,4,4),(0x7fecc,4,5),(0x7fcfd,4,6),(0x7fd66,4,7),(0x7fd89,4,8),(0x7fd88,4,9),(0x7fbb7,4,10),(0x80062,4,11),(0x7fcb3,4,12),(0xbed77ca6,4,36),(0x4003c,5,5),(0x7fc7d,5,6),(0x7fb2d,5,7),(0x7fd97,5,8),(0x7fdc2,5,9),(0x7fb44,5,10),(0x7fb28,5,11),(0x7fc48,5,12),(0x3fea0,6,6),(0x7fecf,6,7),(0x7fd06,6,8),(0x7fdad,6,9),(0x7fd20,6,10),(0x80075,6,11),(0x7fd16,6,12),(0x3fda3,7,7),(0x7fd6e,7,8),(0x7fc42,7,9),(0x7fdf1,7,10),(0x7fad7,7,11),(0x7fed5,7,12),(0x3fe78,8,8),(0x7fe13,8,9),(0x7fc81,8,10),(0x7fce9,8,11),(0x7fd1f,8,12),(0x3fdd9,9,9),(0x7fd3b,9,10),(0x7feca,9,11),(0x7fd63,9,12),(0x3ffa6,10,10),(0x7f988,10,11),(0x7fdbb,10,12),(0x3fefe,11,11),(0x7ffe1,11,12),(0x19fd3d54,11,50),(0x224c56b4,11,59),(0x3fe6b,12,12),(0x1a601db5,12,33),(0x184bcef31,12,36),(0x5f948f0,12,44),(0xda8bd698,12,61),(0x42617886,15,36),(0x1e152e4a,15,61),(0x164aacb,16,18),(0xdb88e18,16,46),(0x1ff40b11,16,55),(0x1788dd60,16,56),(0x767e4b5,16,59),(0xfddd7b5,16,60),(0x30889ccc,24,35),(0x37fd2f5,26,56),(0x2225808,26,61),(0xfdf4e10,26,63),(0x3a7e480,31,35),(0xcc8fd8b,32,59),(0x7e66da7,32,60),(0xae09e57,33,50),(0xffebb38,33,56),(0x2e3dd465,33,61),(0x40fd1a8,33,63),(0x134fb964,35,36),(0x1594628,35,39),(0x3fa9b6c2,35,49),(0x837e9ebb,35,51),(0xa733795a,35,60),(0x66908f3,35,61),(0x2cdd24af,35,63),(0x6a140f72,36,44),(0x169b7815,36,47),(0x57de2d6b,36,53),(0x3b0fe8ce,36,57),(0xd22936b0,36,59),(0x69d4493,44,60),(0x622c0fa,44,61),(0x1be2b7a0,46,57),(0x353b1d3b,47,59),(0x25a1654c,48,63),(0x5e275450,50,61),(0x41f9f74b,50,63),(0x963e5f4,51,56),(0x32c58415,51,62),(0xc1deb9b,51,63),(0x14e5ab61,53,61),(0x2c32582,56,57),(0xf71add5,56,59),(0x1142eb7e,56,61),(0x1369aa9,56,62),(0x8e35525,56,63),(0x4a9b09a5,57,61),(0x23dd6027,58,58),(0xaafcf8f,58,60),(0x3e248ed0,59,63),(0xb0af022,60,63),(0x576d485f,61,61),(0x6398eed5,61,63),(0x194fbd08,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d7e661,![1,-2,-4,0,-2,1,-2,3,0,0,1,3,-2]),(0x68eea,![9,-19,-40,-1,-16,9,-19,29,-1,0,13,26,-17]),(0x87574,![15,23,-15,-2,12,-29,23,0,0,3,-13,40,18]),(0x125bc4,![7,29,11,2,-30,-34,-3,22,-6,-8,40,-16,3]),(0x1c0a8,![1,9,-8,-40,3,-3,-3,11,-13,27,-12,-17,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16329

namespace W113Vega13.C00.N16330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xce979f0,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013d0132012f020c08]⟩,⟨2,0x3afe19e,0x1020110101100,[.raw 2 0x1fd775f 14 0x136020c020306013d0132012f06]⟩,⟨2,0x46bbb41,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x6cf5845,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013d01390132020c08]⟩,⟨2,0x386a39e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0xb467a2,0x110210001111,[.raw 2 0x35f7f55 16 0x13d0133012f022402030a013a020c04]⟩,⟨2,0xa07427,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0xa676d59,0x12011000011,[.raw 2 0x3df5ff5 12 0x13702013d0135012f020308]⟩,⟨2,0x7d4ec39,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x42d1237,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x314f5cf,0x1001010121110,[.raw 2 0x1f77757 12 0x13d01390132020c08012f02]⟩,⟨2,0x345ba2,0x10120101100,[.raw 2 0x3ddf75f 12 0x136020304013d0134012f06]⟩,⟨2,0x1381e4b,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13a02013d0130012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16330.length) := [(0x38028,0,0),(0x6ff4f,0,1),(0x6fb34,0,2),(0x6fbcd,0,3),(0x6fab5,0,4),(0x6f460,0,5),(0x6f92e,0,6),(0x70105,0,7),(0x6f645,0,8),(0x6f638,0,9),(0x6ff5e,0,10),(0x70085,0,11),(0x6f96e,0,12),(0x3807b,1,1),(0x6fa6d,1,2),(0x6fac8,1,3),(0x6f8ac,1,4),(0x6f4b9,1,5),(0x6f9ef,1,6),(0x7011a,1,7),(0x6f5c4,1,8),(0x6f7cf,1,9),(0x6ffeb,1,10),(0x6ff66,1,11),(0x6f933,1,12),(0x38041,2,2),(0x6fb63,2,3),(0x6fdfd,2,4),(0x6f72b,2,5),(0x6fed4,2,6),(0x6f7f3,2,7),(0x6fa60,2,8),(0x6fa88,2,9),(0x6f66e,2,10),(0x6fd79,2,11),(0x6fd70,2,12),(0x37e7d,3,3),(0x6fb7a,3,4),(0x6f8d5,3,5),(0x6fae9,3,6),(0x6face,3,7),(0x6fc0a,3,8),(0x6f789,3,9),(0x6fba3,3,10),(0x6fc52,3,11),(0x19779e193,3,12),(0x15deef599,3,35),(0x8efde8e4,3,57),(0x705aac73,3,63),(0x37f29,4,4),(0x6f9a8,4,5),(0x6fca7,4,6),(0x6f832,4,7),(0x6fb4b,4,8),(0x6fa6b,4,9),(0x6f6cf,4,10),(0x6fc5e,4,11),(0x6fbf5,4,12),(0x381e5,5,5),(0x6f956,5,6),(0x6f4f6,5,7),(0x6ff6d,5,8),(0x6ff19,5,9),(0x6f712,5,10),(0x6f369,5,11),(0x6f995,5,12),(0x37f92,6,6),(0x6f64d,6,7),(0x6fbf5,6,8),(0x6fc10,6,9),(0x6f5fe,6,10),(0x6fa8d,6,11),(0x6fd65,6,12),(0x3823e,7,7),(0x6f46d,7,8),(0x6f65b,7,9),(0x702f9,7,10),(0x70010,7,11),(0x6f7a9,7,12),(0x3807a,8,8),(0x6fb4a,8,9),(0x6f729,8,10),(0x6f628,8,11),(0x6fbc7,8,12),(0x3808c,9,9),(0x6f5ce,9,10),(0x6f5a3,9,11),(0x6fc50,9,12),(0x381ea,10,10),(0x6fd87,10,11),(0x6f795,10,12),(0x38157,11,11),(0x6f910,11,12),(0x37f8a,12,12),(0x1702213,12,26),(0x93fca24a,12,36),(0x25798dd5,12,61),(0x5ff736af,12,62),(0x91ed0d4,13,56),(0x14373406,15,36),(0x1ea9f00b,16,56),(0x1a813c3b,16,60),(0x292e37b,18,57),(0x490d19c9,24,35),(0x8f48126,26,44),(0x5f3cbe,26,47),(0x13d9d808,26,61),(0xa1c0c5a,31,35),(0xe5ade66,31,59),(0x1a807e0,32,60),(0x4ab6b1d,33,45),(0x592a16e,33,56),(0x1b6ead0a,33,61),(0xffd3d39,33,62),(0x2a3239b0,34,59),(0x12a230434,35,36),(0x459d35a,35,39),(0xeb8cb4,35,51),(0x1c28e1a6,35,55),(0x1aaa8df1,35,58),(0x15ec0128,35,59),(0xe1677bb5,35,60),(0x25e2fe63,36,44),(0xab024cd5,36,53),(0x2f9baad6,36,54),(0x34ad1845,36,57),(0x86bfa994,36,59),(0xae555686,36,63),(0x4008e82,39,63),(0x1f373ae6,44,63),(0x28cba14d,46,57),(0x38d882f,46,59),(0x1976b322,47,56),(0x2a0054c0,47,59),(0x106e99b4,47,61),(0x34123f86,47,63),(0x1f876235,48,61),(0x3dd58d4,48,62),(0xb81075,50,56),(0x73cac57,50,60),(0x9aa698e,50,61),(0x1b1b9d5,51,52),(0x2e58c1f8,51,56),(0x8e8ede7,52,57),(0x4f0e892,53,61),(0x150e1d32,53,62),(0x44c2fcd,54,59),(0xea18358,55,59),(0x438a43f,56,56),(0xe5a75c0,56,57),(0x25a7a134,56,59),(0xdf4f5dd,56,62),(0x4a51d93,57,60),(0x41e3c158,57,61),(0xef354d6,57,62),(0x4aa0082,58,60),(0x13222dbf,59,59),(0x282e408,59,60),(0x6d718a1,60,63),(0x247663fd,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x93ec511,![1,-1,-1,-1,1,-1,1,-1,4,-4,1,-1,-1]),(0x42e42,![33,16,4,12,6,-33,-18,40,-25,-26,28,31,3]),(61194,![16,0,40,0,26,-22,19,-12,-12,-12,-22,35,-1]),(0xd2239,![27,40,-11,1,-20,-29,-7,38,-23,-22,40,24,-18]),(0xbdd88,![4,3,5,-1,-6,-22,8,0,4,4,8,-13,40]),(0x7bac3,![4,13,39,12,18,-37,40,-14,0,0,-26,18,28]),(0x48867,![18,9,-7,0,25,-13,-14,26,-12,-11,-4,40,-28]),(0xbed97,![1,-14,-2,31,7,1,-1,-13,38,-40,10,4,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16330

namespace W113Vega13.C00.N16332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1a0398ee3f9aa26d2408da,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x450bc90be772ce30fe5e2a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x5ebb29ea2a1ad122b64840,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13f02193919345f2d032a0129018c241421141f261b0a0f028915]⟩,⟨2,0x4ab4aa8d37cc15a954586e,0x1001010121000,[.raw 2 0x1f7777f 21 0x13f022330052f232c01291a21021d021902104611]⟩,⟨2,0xdbf13bd3a45a4a6fcb470,0x1001010101102,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,0x896c5a82311236400cae2,0x1002101111000,[.raw 2 0x1fdd57f 14 0x13a020c020306013d0133012f06]⟩,⟨2,0x4eef0f2cb985a840f4f8b4,0x1020110101100,[.raw 2 0x1fd775f 29 0x53f0f3e053b0a380536052b0a240418021704101915013d0132012f06]⟩,⟨2,0xf746d57be1d1476ea7a2,0x1002100111100,[.raw 2 0x1fdf55f 12 0x135020304013d0137012f06]⟩,⟨2,0xa9a4a9f24af1d28702bcc,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013d0132012f020c08]⟩,⟨2,0x2f99a933180df33a041986,0x10010201111,[.raw 2 0x3df7f55 12 0x13802220203060131020c04]⟩,⟨2,0x19e298b9525aab44362ae8,0x110210001111,[.raw 2 0x35f7f55 16 0x13d0133012f022402030a013a020c04]⟩,⟨2,0x1948767d6b3ccfb393a1fc,0x100120111100,[.raw 2 0x37df55f 10 0x13d0139012f06012b02]⟩,⟨2,0x3beda428cbeca0666145e8,0x120101010001,[.raw 2 0x37dddfd 28 0x12f02373f143e0a380a333732233004270e20161a0e161210019117]⟩,⟨2,0x222aa4085d429beb76cc98,0x1001010100102,[.raw 2 0x1f777df 10 0x13c02012f0203020106]⟩,⟨2,0x1da0025b1c89f7b2124966,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x4a362486e26a8c44f1e71a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0x1d3eb51b618701ccca08aa,0x1000110121100,[.raw 2 0x1fd775f 12 0x139020c04013d0132012f06]⟩,⟨2,0x31c256ae1163ef49a4b34,0x110101020011,[.raw 2 0x35ddff5 25 0x12f020104143f053d053c05380535042102200218020e1413]⟩,⟨2,0x16b36f2627ccdecd9227c,0x101021110000,[.raw 2 0x377d5ff 14 0x13f0131012d0601300224020306]⟩,⟨2,0x284bef7cc8783e9b79bb0,0x120100111100,[.raw 2 0x37df55f 29 0x193f143e053d05390f330a2f0a2c142208210620041d02102819012b02]⟩,⟨2,0x22587da7befc3ff9e129d0,0x120101010011,[.raw 2 0x37dddf5 32 0x12f02010401e13f01963e4b3c4b3b4b384b334b30062704261e202816039017]⟩,⟨2,0xf1a7fd3d1c2e5014d14fa,0x11021000011,[.raw 2 0x3d7dff5 25 0x137020f3f0f3d053c0a2f052c1e2404210218020f020e1415]⟩,⟨2,0x23830174f33b6ce67f6562,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13f013c0134012f0222020b013e0137012c020302010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16332.length) := [(0x8c979d5c012137a8ac8a58,13,59),(0x2c4c8853efece7206eaa50,14,14),(0x416380ef476f360e177c98,14,52),(0xc071386486ccdc7f7d8984,14,61),(0x4c582b2b315b1472cd4a66,15,61),(0x16cf2f0a0b8c6318235a30,16,18),(0x72b85d3b800ba4e5031b88,16,26),(0x2967b53d42af28edf80d44,16,31),(0x1e296976eb18850ebbe264,16,33),(0x159abad90f78a50599f856,17,44),(0x17f43b6a4f11a183eccb94,18,25),(0xadd402ffbce8d6a6aae554,18,35),(0x18569c56ea397615b4006c,18,44),(0x73d1e41dedf7eae1abc684,18,47),(0x9129314b8729bbae2793c,18,50),(0x2858492e273b4e0ee3e9d8,19,19),(0x1141464068a0995c010810,19,53),(0x3e90ec43533d75bb670f8c,20,36),(0x1448678ee209878dca055a,20,56),(0xcd4790d90641941850f2d0,20,62),(0xb823811089f4c2d30aee52,22,56),(0x38bbcb8b09c1c677e76fe0,23,36),(0x7ea1c5d06fee1b11e14092,23,56),(0x4faa6b8ce8af4e5c7f6996,23,62),(0x1008190ae1381c51fd216b8,23,63),(0x3254cc75f901ce7eb25e560,24,35),(0x8ba7908bdcb33b346268e,24,62),(0x4f736e4bc840d949f9114c,25,48),(0xc387e808f164ca53d5421e,26,63),(0x35646a09f10680717a39dc,28,63),(0x2b75a2707e7174e2832280,29,29),(0x66f85e802c580ad806c17e,29,49),(0x58aa51b8b9d5383b51fd0,30,62),(0x1e09bbc6fc592f5efbaf6c,31,35),(0x6c7a186757683d25cd3a88,31,45),(0x3a41033e608247222940ce,31,56),(0x3a5ee10a1c65c22157d24,33,33),(0x181248e4949d8709804160,36,38),(0x1db2e2426ae9c9f93d4bbc,36,39),(0x19658e1687b216d5ec118e,36,40),(0x10b1bdd3231476cd66c64e,38,61),(0xc470018924cc307c40a23,38,62),(0x2128a3454fc9f64acac5b,39,44),(0x2f31866260d53331f2574,39,52),(0x1628cca857bcac0f9c9993,39,56),(0x239b127f422c0e1446e999,39,58),(0xb973662c0c5740f5f50de,39,61),(0xb4731f69d582ec630d62b,39,62),(0xa9977ca2db1665cbb262,40,46),(0x24864a03221e292234eb7,40,50),(0x2b3044d9135ab5c16a138,40,55),(0x84ca2464eb998b2a519d2,40,63),(0x1d629fff4a009778732276,41,46),(0xfc1edc0397b08925982cd,41,59),(0x14d80f835234712ae1c711,41,62),(0x71e042ead526a06d6e477,42,46),(0xbf173dfa252f6659ef11c,42,55),(0x19007a4ce47ef0ccc3174f,42,56),(0xd7635f587b8fea34f81d4,42,61),(0x1ff81e517971edfe355da9,42,62),(0x2d10708ae224414f6e3006,42,63),(0x1e63101554db31905dc54bd,44,53),(0xe39b11757dd35d95b9d7d3,45,51),(0x10511e0ccdce9e197ae8de1,46,46),(0xca845a224e3333fb8e0ea0,46,54),(0x7236e4502601be39910fd,47,59),(0x718885c40a471dc5b92b89,53,53),(0x496441c111f1726a514164,55,55),(0x7b29f7a19b0a2d8631da2a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16332

namespace W113Vega13.C00.N16334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,34858,0x1020110101100,[.raw 2 0x1fd775f 12 0x13e0139012b060132020b04]⟩,⟨2,0x24c49,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013e01340132020b08]⟩,⟨2,5204,0x1100120111100,[.raw 2 0x17df55f 12 0x13e01390134020b08013702]⟩,⟨2,7198,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e0134012e020308]⟩,⟨2,0x23529,0x110101020001,[.raw 2 0x35ddffd 14 0x12f02013e013d0139013401320a]⟩,⟨2,20520,0x110210001111,[.raw 2 0x35f7f55 16 0x1330224020b020308013e013a013406]⟩,⟨2,893,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013e013a0134020308]⟩,⟨2,8603,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13e0134012d06013a020304]⟩,⟨2,28723,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,86159,0x1001010101112,[.raw 2 0x1f77757 12 0x13e0134012e020308012f02]⟩,⟨2,46013,0x1001010121110,[.raw 2 0x1f77757 14 0x13e013d0139013401320a012f02]⟩,⟨2,28830,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013e0134012c020308]⟩,⟨2,65648,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,5724,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013e01390134020b08]⟩,⟨2,92884,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013e020404]⟩,⟨2,60790,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13a02013e0134012d020308]⟩,⟨2,67909,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13e013a013406012d020304]⟩,⟨2,61149,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013e01380131020308]⟩,⟨2,25405,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13a0201300224020b020308]⟩,⟨2,37182,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0203040130020b04]⟩,⟨2,21027,0x110101201100,[.raw 2 0x35ddf5f 14 0x13e013801310203080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16334.length) := [(1112,0,0),(2148,0,1),(2425,0,2),(2446,0,3),(1580,0,4),(2620,0,5),(2199,0,6),(2702,0,7),(2274,0,8),(2587,0,9),(3069,0,10),(1452,0,11),(2235,0,12),(848,1,1),(2199,1,2),(2104,1,3),(3108,1,4),(3222,1,5),(2089,1,6),(2300,1,7),(2722,1,8),(2889,1,9),(1321,1,10),(1674,1,11),(2815,1,12),(1106,2,2),(2201,2,3),(2499,2,4),(2655,2,5),(2174,2,6),(2589,2,7),(2467,2,8),(2586,2,9),(2170,2,10),(1965,2,11),(2782,2,12),(1199,3,3),(2180,3,4),(2750,3,5),(2121,3,6),(2542,3,7),(2322,3,8),(2497,3,9),(2581,3,10),(2192,3,11),(2035,3,12),(25066,3,15),(0x1c88b8,3,35),(0x3df19,3,44),(0x20921e,3,52),(0x34fbe,3,54),(0x2730cc,3,57),(0x3aec7,3,58),(0x1e96fc,3,62),(780,4,4),(2272,4,5),(3193,4,6),(1830,4,7),(2596,4,8),(2583,4,9),(3043,4,10),(2580,4,11),(2021,4,12),(813,5,5),(2875,5,6),(2272,5,7),(2216,5,8),(1887,5,9),(2953,5,10),(3868,5,11),(1973,5,12),(1169,6,6),(2107,6,7),(2757,6,8),(2648,6,9),(1408,6,10),(2433,6,11),(2682,6,12),(1438,7,7),(2044,7,8),(2347,7,9),(3089,7,10),(1938,7,11),(2327,7,12),(1224,8,8),(2381,8,9),(2291,8,10),(3044,8,11),(2312,8,12),(1029,9,9),(2516,9,10),(3243,9,11),(2345,9,12),(867,10,10),(1295,10,11),(2894,10,12),(174,11,11),(2663,11,12),(1184,12,12),(0x450695,12,36),(16469,13,59),(504,16,59),(0x5dcbe,16,60),(0x198be,17,61),(1002,18,57),(21042,18,62),(0x1308c8,24,35),(0x485dd,26,61),(0x22484,29,56),(22846,30,61),(0x5a544,31,35),(0x2ba94,31,61),(20811,33,61),(93394,34,64),(0x77b29,35,47),(0xa5137,35,51),(0x8cbde,35,59),(0x1bf29f,35,60),(0x14a52a,35,62),(4566,36,38),(0x33c2c,36,44),(0x4d961e,36,50),(0xae882,36,54),(0x3b95e7,36,57),(0x1f09b8,36,61),(0x34688c,36,62),(1035,39,46),(17540,39,50),(5275,39,59),(6441,39,62),(0x3690b,44,62),(0x137ba5,46,52),(0x8f4da,46,57),(0x574b0,46,61),(0xa1dab,50,60),(0x10379d,50,64),(0x51280,51,52),(0x619d2,51,56),(28595,51,64),(0x58f59,53,61),(0x5b950,55,62),(0x32ae5,56,59),(0x33652,56,61),(0x7ebd4,56,62),(0x1a964,57,60),(0x8bbb7,57,61),(0x553a6,57,63),(87218,58,61),(0x69abe,58,62),(0x46c71,59,59),(71047,60,62),(0x751a8,61,61),(0x4263d,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(419,![18,4,9,0,10,-21,-4,4,-12,-12,8,40,-4]),(190,![4,16,19,6,20,-22,24,-23,4,-2,-21,-3,40]),(398,![40,-7,0,17,18,-15,-26,32,-7,-24,-4,6,12]),(1470,![2,32,19,10,-28,-33,17,4,-10,-19,40,21,-13]),(678,![15,16,-23,0,-38,-4,-11,17,-6,-6,40,31,-31]),(389,![29,4,22,0,4,-40,-8,23,-16,-16,15,-6,36]),(395,![36,-9,-7,20,-25,-7,-33,40,-19,-19,38,3,-24]),(1470,![20,23,-3,9,12,-40,16,5,-8,-8,5,22,39])]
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
theorem conclusion : AffineWireTree.Solves t16334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16334

namespace W113Vega13.C00.N16335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,12915,0x1000110121100,[.raw 2 0x1fd775f 12 0x13e01390134060132020b04]⟩,⟨2,0x27e35,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,65967,0x1100120111100,[.raw 2 0x17df55f 12 0x13e01390134020b08013702]⟩,⟨2,18767,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013e01390134020b08]⟩,⟨2,0x2cc94,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013e01340132020b08]⟩,⟨2,0x1cc6a,0x110101020001,[.raw 2 0x35ddffd 17 0x12f020140023d0139013401320204020d]⟩,⟨2,0x259f1,0x1001010121110,[.raw 2 0x1f77757 17 0x140023d0139013401320204020d012f02]⟩,⟨2,6442,0x1001010101112,[.raw 2 0x1f77757 17 0x140013d0134012e02030200020d012f02]⟩,⟨2,47185,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13a02013e0134012d020308]⟩,⟨2,24816,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a020304013e0134012d06]⟩,⟨2,9221,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013e013a0134020308]⟩,⟨2,62666,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13e013a013406012d020304]⟩,⟨2,63506,0x110210001111,[.raw 2 0x35f7f55 16 0x1330224020b020308013e013a013406]⟩,⟨2,56755,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013e013a012d020308]⟩,⟨2,12971,0x110101201100,[.raw 2 0x35ddf5f 14 0x13e013a012d0203080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16335.length) := [(1965,0,0),(4108,0,1),(4018,0,2),(4088,0,3),(3911,0,4),(4177,0,5),(4260,0,6),(3986,0,7),(4097,0,8),(4143,0,9),(4060,0,10),(4021,0,11),(3845,0,12),(2250,1,1),(4862,1,2),(4078,1,3),(3557,1,4),(3333,1,5),(4332,1,6),(4208,1,7),(3863,1,8),(3825,1,9),(4538,1,10),(3985,1,11),(3921,1,12),(0x1529ee,1,61),(1819,2,2),(4046,2,3),(2595,2,4),(4052,2,5),(3720,2,6),(4880,2,7),(3877,2,8),(3848,2,9),(5480,2,10),(3895,2,11),(2619,2,12),(0x1ce1b2,2,36),(2029,3,3),(4069,3,4),(4078,3,5),(4080,3,6),(4042,3,7),(4087,3,8),(4060,3,9),(4068,3,10),(4071,3,11),(4055,3,12),(0x1a0be,3,15),(0x16da2e,3,45),(0x3ab2e,3,47),(0x2b0ecf,3,57),(0x327157,3,62),(2415,4,4),(5307,4,5),(3439,4,6),(4305,4,7),(4470,4,8),(4487,4,9),(3285,4,10),(3628,4,11),(4168,4,12),(2146,5,5),(4105,5,6),(3542,5,7),(4274,5,8),(4227,5,9),(3025,5,10),(4292,5,11),(5219,5,12),(1773,6,6),(4664,6,7),(3851,6,8),(3903,6,9),(4960,6,10),(4095,6,11),(3415,6,12),(1846,7,7),(4076,7,8),(4121,7,9),(3548,7,10),(3745,7,11),(4489,7,12),(2075,8,8),(4165,8,9),(3724,8,10),(3947,8,11),(4397,8,12),(2076,9,9),(3750,9,10),(3953,9,11),(4378,9,12),(2321,10,10),(4649,10,11),(3865,10,12),(2536,11,11),(3600,11,12),(0x75820,11,46),(1797,12,12),(0x9ced5,12,59),(0x57b68,14,61),(0xf7e2b,15,36),(0x7fa5f,16,56),(0x262cb,16,60),(0x21b62,18,57),(18559,18,58),(69694,19,61),(0x120379,24,35),(0x98e45,24,61),(0x6b3ac,26,36),(0x1d5b2,26,61),(27056,27,61),(44934,29,61),(0x9d720,31,35),(0x565a3,33,36),(0x3c9ab,33,52),(0x33dbf,33,61),(5205,34,39),(0xd9988,34,60),(44778,35,39),(0x97990,35,47),(0x65a5e,35,57),(0xecb9d,35,59),(0x1fcf09,35,60),(0x78c98,36,51),(0x1e69e8,36,53),(0x58e06,36,59),(3968,38,59),(25682,39,64),(3065,40,46),(24855,40,59),(15055,40,64),(0xa07c2,44,58),(0x4551a,44,61),(85936,44,64),(67096,45,64),(0x96655,46,52),(0xb340d,46,57),(0xad9ed,47,59),(0x48c29,47,64),(0x589b7,48,61),(0x53651,50,60),(0x48032,51,52),(0x2077d,51,55),(0x93872,51,56),(0xd0a3f,52,52),(47815,52,53),(0xc4bd7,52,59),(0xfce5e,52,61),(0xeb6da,52,64),(7615,54,59),(0x72b9e,55,56),(0x7b995,56,59),(0x86dda,56,64),(0x24e19,57,57),(0x21bf5,57,59),(0x1bf4f,57,60),(0xd463d,57,61),(0x34394,57,64),(0x1d180,58,58),(0x118a30,58,64),(0x2d7a7,60,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83227,![0,1,-4,0,-2,3,-2,2,0,0,2,-1,-3]),(115,![3,-6,40,0,20,-25,24,-24,-2,-2,-22,8,32]),(309,![31,-14,2,0,19,-21,-40,29,-15,-15,26,11,28]),(520,![2,24,33,0,-40,-32,15,3,-13,-13,38,11,-24]),(1150,![0,13,8,0,1,-11,-2,18,2,2,-10,-40,2])]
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
theorem conclusion : AffineWireTree.Solves t16335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16335

namespace W113Vega13.C00.N16338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,71329,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x1f68b,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,64692,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,84716,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,42556,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,26879,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,6427,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x229f6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,35795,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,15687,0x1110010201111,[.raw 2 0x15f7f55 31 0x283f233c193b32231e221021041f0c1a041604121c10020f320b5a1b013a02]⟩,⟨2,0x199b8,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0x2fbc6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,13870,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013a02]⟩,⟨2,67170,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16338.length) := [(2097,0,0),(4206,0,1),(4030,0,2),(4657,0,3),(3337,0,4),(5356,0,5),(5512,0,6),(4253,0,7),(4561,0,8),(4491,0,9),(5584,0,10),(3467,0,11),(4143,0,12),(2549,1,1),(5186,1,2),(4650,1,3),(4859,1,4),(4522,1,5),(4514,1,6),(4965,1,7),(4442,1,8),(4760,1,9),(4384,1,10),(0x1aba0d,1,11),(5497,1,12),(0x102e94,1,14),(0x99da6,1,17),(0x1526e2,1,44),(0x656da,1,59),(0xd34c4,1,60),(2372,2,2),(4523,2,3),(5117,2,4),(4538,2,5),(3958,2,6),(5375,2,7),(4579,2,8),(5115,2,9),(4354,2,10),(4915,2,11),(5713,2,12),(2325,3,3),(4655,3,4),(4704,3,5),(4603,3,6),(4779,3,7),(4724,3,8),(4643,3,9),(4735,3,10),(4690,3,11),(4705,3,12),(0x29e73,3,15),(0x7e7a5,3,16),(0x11b57a,3,26),(12717,3,33),(0xb754d4,3,35),(0x33ec20,3,51),(0x7a6d3,3,53),(0x244c8e,3,57),(1748,4,4),(5145,4,5),(5673,4,6),(4514,4,7),(4142,4,8),(4766,4,9),(5045,4,10),(3452,4,11),(5308,4,12),(2223,5,5),(4412,5,6),(4583,5,7),(4962,5,8),(4542,5,9),(4504,5,10),(5203,5,11),(4167,5,12),(1699,6,6),(5123,6,7),(5042,6,8),(4806,6,9),(4414,6,10),(5641,6,11),(4425,6,12),(2292,7,7),(4460,7,8),(4612,7,9),(4485,7,10),(4432,7,11),(5088,7,12),(2301,8,8),(4601,8,9),(4956,8,10),(4305,8,11),(4394,8,12),(2274,9,9),(4538,9,10),(4579,9,11),(4988,9,12),(2338,10,10),(5205,10,11),(3853,10,12),(1644,11,11),(5142,11,12),(0x498614,11,36),(0xd4c4a,11,46),(0x53bd5,11,50),(82935,11,59),(2897,12,12),(0x22feb,13,46),(0x2b67e,15,46),(76650,15,63),(75962,16,16),(0x1a1a75,16,36),(0x799a8,16,46),(0x365f0,16,56),(24674,19,63),(0x5163d,22,63),(41667,26,62),(0x6f6be,26,63),(0x453a2,27,63),(80551,29,36),(31199,29,61),(0x4d4da,29,62),(6891,33,39),(0x1a089,33,52),(79265,33,62),(75261,33,63),(95293,34,36),(17687,34,39),(0x155ecd,34,62),(28095,35,39),(0x9f174,35,46),(0x13d24e,35,51),(0x1884fe,35,60),(0x141a2b,36,50),(0x697e8,36,53),(0x3c6449,36,59),(0xe7a54,36,63),(2701,39,50),(4196,39,51),(24392,39,59),(14940,41,63),(3011,42,63),(0x670f7,44,53),(0xc5ab7,46,50),(0x56b0a,46,51),(0x17a935,46,53),(0x1115c0,46,57),(0xab7ba,47,63),(93349,48,63),(0x65caf,51,51),(0x66664,51,56),(0x2e8e5,51,59),(0xb03c8,51,62),(0x170e4b,51,63),(47524,54,63),(0x41b2c,57,60),(0x36e9a,59,62),(11693,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(390,![1,-11,-40,-3,-8,13,-17,9,10,7,15,-2,-14]),(929,![28,3,-3,-1,40,-15,-36,13,7,0,-16,31,5]),(160,![16,-14,6,-17,-1,-17,18,-31,0,16,12,27,-40]),(534,![1,7,11,8,-17,18,-17,7,-40,34,-1,17,0]),(880,![17,-23,-40,0,-18,15,1,-8,13,-5,23,-7,-39]),(337,![24,5,3,0,20,-17,-7,-3,9,7,-14,40,-23]),(0x2e29e,![1,-1,-2,0,1,1,2,-1,-4,4,-2,0,1]),(243,![11,3,-18,-7,33,-21,12,27,13,-18,-24,-40,-8])]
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
theorem conclusion : AffineWireTree.Solves t16338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16338

namespace W113Vega13.C00.N16340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xaeb72ebe934e0f7c3e9b2,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x3f1518f09a2477b3ef404,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x39212ecb75a054762b15c,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,0x418fd8f7f36702452cdb8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x7d5eafeac9b8f713c392,0x1102100111100,[.raw 2 0x17df55f 10 0x135020b020306013702]⟩,⟨2,0x6a6849f55775d7835ba24,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x2842307a0af90272e2c7a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x5d51400f2b79033a76616,0x1100111200,[.raw 2 0x3f5f57f 8 0x13f02012d020c04]⟩,⟨2,0x3e23b2bd1daf54015ed52,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x66cc1bda011ba83125b2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,0x4e97e889af51d7db76a7e,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x47ad14c1297ddd1e1a35a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0xf70f1025a503ace27e4,0x110110201100,[.raw 2 0x35d7f5f 14 0x136020b0203060140012c012b06]⟩,⟨2,0x5b579827c4a0327f5028a,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,0x2aef3385b6884a13bdd4a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x1616c1a5cc329807cfee6,0x1001010101112,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,0x3d4cff86604bd8aa615ba,0x1101010101112,[.raw 2 0x1777757 25 0xa40053e0a3c052e021f02110410020e1e0b14031415013d02]⟩,⟨2,0x1f9faada1200d57154176,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16340.length) := [(0x27c617f9857e36802f05e4,3,16),(0xa2880c67483da9294cc74,3,32),(0x33a7074f12c84d834669a,14,44),(0xde30e32e996096d090038,14,56),(0x129fb43647d59f3e87269c,15,62),(0x3e8931d44a43ccf86b898,16,16),(0x1255934fc0d453af5bb944,16,36),(0xc346b0c8a3241a415d86,16,40),(0x6723d3f331884cc9be8bc,16,54),(0x35fe6bd1522db55d1f244,16,57),(0x12bfcce8a48d49f8fa7a70,16,60),(0x15c6bafda1a2c951ed6e0a,17,44),(0xbb1c8edfc9c0e5608b1ca,17,64),(0x13df3f3b47230dc2fe9b18,18,35),(0xd92dea615143b92aa6b82,18,44),(0x47bc68c904170e09008f8,18,56),(0x21f4e685fc394c0df2f6e,20,64),(0x612cc248dfdb8c826bc2,21,64),(0xada1f955445d62259c794,22,36),(0x1eb9b0801ef3fc0207bc7c,23,64),(0x689ea42c3451f620787c,24,35),(0x922fbbaabd3ae0d630124,24,57),(0x1ce547137e28fd565e4582,24,64),(0x6300b9565920e9c9e7752,25,51),(0x900087cee302064033bea,25,59),(0x11cbfedf960dfb8c7c9c22,25,64),(0x215100c3072a13b5a36bc,28,36),(0x19b774905079978c181974,29,35),(0x13437b9dd338d814112da4,29,36),(0x7a4d497aed34056cb1b9c,29,44),(0xed680b380eb0d1daf4df8,29,62),(0x1a2281fff9d6ea51ee2ac6,30,64),(0xd0735d4f1eedac38bf40,31,44),(0x15153a8f75b19ce1d274c4,31,45),(0x8034dfe48c41f5faba6e8,32,36),(0x41d47b4bebf44f1ca90a,32,64),(0x50c4707fe9525b6425c2bc,33,36),(0x874817cb44131fb19706,33,62),(0x109afff9fb83fbb8e8fc32,33,64),(0xb00bccd41c6dcd5475ae,35,40),(0x723e2895c8192de7c91d68,35,51),(0x15949303be5feb487b2860,35,55),(0x98fffe19dc472c1ab25d2,36,51),(0x6b66ad8454c06950d81a76,36,54),(0x252ea1ccf5cfe339bb802,38,64),(0x49111f58451d07442b1,39,39),(0xc72f934baed5bd0d7b23,39,44),(0xa185f74ee1c270ec8bc8,39,46),(0x4c0aeaa74b648894e7c83,39,56),(0x1f2486df4955940017da4,39,58),(0xd1e73c18578f9bf31d8b,40,54),(0x20f8c42856dd2615ebca1,40,61),(0x8292510e62a14106d1cc,41,64),(0x1fdda970b6ed7e39a08d9,42,64),(0x529a0c8f5cd7399a94c47,43,59),(0x1b85a145b55b717d07e0ae,43,61),(0x1236298852bc625547b263,46,46),(0x8c57bdc4284d68c106d32,46,49),(0x3dc08588dc7dfc3e4fc981,47,62),(0x1ea20876c6dcd8046b64e8,48,52),(0xf07d6445703f982e30bdb,48,56),(0x4ad679370d8556e6b108e,51,62),(0xa12588f87d0b4b9229181,52,53),(0x18cab0b8337a5e5a38006f,53,62),(0x3022175d12444f39f3827a,54,54),(0xee981fc774b49bc383544,54,55),(0xed8e13854c864dabfdf4e,55,59),(0x3c0bcbbf073195024f482,56,59),(0x14e8a0fee2cda43c36cc92,57,57),(0x3541054350e320468dd237,57,60),(0x19f1da60470b48c2a976e1,58,58),(0x69b18475708e2a94071bb,59,59),(0xd8b358e364e12f05d604,61,61),(0xc22765fe5c82c59c3faf9,62,63)]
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
theorem conclusion : AffineWireTree.Solves t16340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16340

namespace W113Vega13.C00.N16345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x520746db4786b1e4771d2c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401410223020c06]⟩,⟨2,0x6d6d44c98bed8e1bf7e05c,0x110120001100,[.raw 2 0x35dff5f 22 0x14402012a01290128012701261421141a461901af11]⟩,⟨2,0x7ebee18121040bfed1681e,0x110120001110,[.raw 2 0x35dff57 24 0x1440201043742233c142c03280e20081a2419081501a511]⟩,⟨2,0x1f2264601e2e5431c182e3,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x136020c0401410223020306]⟩,⟨2,0x65cada296d24fe089f1f6,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x136020c0203060141022304]⟩,⟨2,0x2c151cfd418653b96eeb61,0x1010110201110,[.raw 2 0x1dd7f57 21 0x53d0538053502190214061014030f0f0143022304]⟩,⟨2,0x5973754b74ba2a23a04934,0x10210101100,[.raw 2 0x3df775f 10 0x1360203040141020c04]⟩,⟨2,0x312be1971e4e4ac3d1f8da,0x10210101110,[.raw 2 0x3df7757 29 0x13f013b013a0139013801370132012e02240210020304170143020c04]⟩,⟨2,0x4783480fddc581b2c065a8,0x1010210100100,[.raw 2 0x1df77df 10 0x136020c040141020304]⟩,⟨2,0xc23f8457c443c435db72ea,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x1420222040f440a3e0a34052d01270a2406210220021e02100a032317]⟩,⟨2,0x1ca6d7b83fb72fec41004e,0x1001020110011,[.raw 2 0x1f7f5f5 25 0x134022204194414420538052f052c01270620061f14032d13]⟩,⟨2,0x50323c25ee05170c3de622,0x1001010120011,[.raw 2 0x1f777f5 16 0x13402220401440132012c020c02030a]⟩,⟨2,0xb623ecee368149af8e3ff8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,0x7905c43f92c2c5bb985ac7,0x110101020001,[.raw 2 0x35ddffd 16 0x12f020144013501340223020302010c]⟩,⟨2,0xace5e7882663b8e37c5af,0x110101020011,[.raw 2 0x35ddff5 16 0x12f020104014401350134022302030a]⟩,⟨2,0x43b4c4f57b3bad8189f245,0x1110101020001,[.raw 2 0x15ddffd 16 0x12f020c040144013f0134022302010a]⟩,⟨2,0x549ad9e7b7f5a80597a0f7,0x1110101020011,[.raw 2 0x15ddff5 16 0x12f020c0201060144013f0134022308]⟩,⟨2,0x34e839eafed5dfe90df0e,0x1001010121110,[.raw 2 0x1f77757 16 0x144013501340223020302010c012f02]⟩,⟨2,0x3498f4e1a2cd386a480317,0x10010200101,[.raw 2 0x3df7fdd 23 0x144013d013c013802230222020d0131020c0203020108]⟩,⟨2,0x4ef6c2e3bbe1b7ab7366a7,0x10010201111,[.raw 2 0x3df7f55 12 0x13802220203060131020c04]⟩,⟨2,0x21a12a977aeafe9cd8a4fc,0x110101010210,[.raw 2 0x35dddf7 16 0x1440132012c020c02010a013c020304]⟩,⟨2,0x3e55f3f299b9aa4a2ac188,0x110101011200,[.raw 2 0x35ddd7f 16 0x1440132012c020c02030a013c020104]⟩,⟨2,0xabe2ea35ead4293ecaeec,0x1120100110100,[.raw 2 0x17df5df 18 0x1440135012f0223020c02010c0137020304]⟩,⟨2,0x624f8a1e9b6b02ae9875a8,0x110101021100,[.raw 2 0x35ddf5f 16 0x1440132012c020c02030a0134022204]⟩,⟨2,0x7eee7419be5440e019edc4,0x1001010100211,[.raw 2 0x1f777f5 16 0x13c02010401440132012c020c02030a]⟩,⟨2,0x306013ab2fa112c274079e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0x182b3237400c3e15fdb956,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,0x1a4f03e8708bd73a8ff29c,0x112010000111,[.raw 2 0x35f7fd5 12 0x133020b04013a020c020306]⟩,⟨2,0xc0d721d933ebf62ba10304,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb2dc68c7f382422b2bebe,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c020b060136020304]⟩,⟨2,0xd8f330961d7fd64f491776,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,0x478c124ee0017e9f6ec0d8,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0203040130020b04]⟩,⟨2,0x8ba7159d1fb24b1aaad92c,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13a0201300224020b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16345.length) := [(0xbd43f7865d1c71f8096768,1,42),(0x1fa3bf564e38ed2f7dfb96,3,40),(0x35ba2edeea3fb36873d3c00,12,31),(0x1612572a9bad1425d111a0,12,42),(0x8bdd0e7641e569d7550aa4,13,46),(0x1a118f78e2eeda3edde9e16,13,56),(0x2210e71cb0fd4a5be15ac0,13,59),(0x4020e224976c5f2b0906dc,14,14),(0x5d9af4287cf61f1380acf4,14,50),(0x530a658cc33bdfbd097766,14,56),(0xd688593cf0b4db425b954c,15,36),(0xa46868aa5e103658aeb24,16,36),(0x14eb90a639bbc5d484ebeba,16,56),(0xc4fd43f24f16769d8661b4,17,17),(0x244a0bf4816b09c6a457a10,17,65),(0x104512da6d156f4dead586,17,67),(0x33eed729722b546258cae98,18,35),(0x1e187a07a36e781e7b3d726,18,50),(0x6fbdb4abfeff677f48ff58,19,50),(0x285aeb48c17dd91c0d3bf58,22,35),(0x3503af4f74d3491ba0605b6,22,66),(0x1a631766fa7cf4755d8d38a,22,68),(0x223b648a6559830765be15e,23,68),(0xa6150d28429740122f278c,24,35),(0x1cb072e5a82e4329362fb18,25,66),(0x4057f06e39622a5e957b60,26,26),(0x59836625cd953c79f860174,26,35),(0x15f48cdfd4fb2a4b3f3e430,26,62),(0x1328bc4d2d20ddeb68650b2,26,68),(0x5baa1f152310abefa7154cc,27,35),(0x243123d3feed3202f09c712,28,68),(0x2265e747b58cc143b25f0e,29,50),(0xa91116590fc1563199c35c,29,67),(0x72e96387d8be7d4a6b1eac,30,68),(0x5cb113dc56b5867434f90f4,31,50),(0x3dbdfc35a168ed3bff4be6e,31,68),(0x4a87af021caac7c3a52f7da,32,68),(0x3e06df5d7dbc568a34a73c,33,33),(0x4d7946e7b4e0c0f593e3c,33,39),(0x187fabaf2d63857b31c799c,33,44),(0xc1e47532c6e99895f7b674,33,50),(0xe9ef47232bcb6e68bd814,35,40),(0x21a5922657bf29c4456d32,35,42),(0x3178e81a4f826da3b476f4,36,39),(0x218b214babc8dcb4d657b,39,39),(0x2cc74da11e1570c20017e,39,44),(0x1852e6cabf2f33ad4a668b,39,46),(0x39702e17a410477bbf516,39,53),(0x1b93d89bc10b4169490a3f,39,56),(0x4f3afc34c2f959b7a257a,39,58),(0x4b5b3e302e4ecd55957590,39,61),(0x2a2c35b4382e87f26bc904,42,50),(0xa26f07d93b11232ffaa43d,42,68),(0x129d0065f9bd5638ef9f55b,44,53),(0x20e2d2a343a2c211d694ed5,48,56),(0x52befb86e8f1b7f2840fad,49,67),(0x76d6fcc9a2d5ef75728959e,58,58),(0x7306f737b531d6df69b595f,61,61),(0x255a8ab20043c87494a9016,66,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16345

namespace W113Vega13.C00.N16348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x19e96b866b57a2d400afecf6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x3142c20868c9439eb6d71986,0x1001010121000,[.raw 2 0x1f7777f 21 0x146022330052f232c01291a21021d021902104611]⟩,⟨2,0x3452dc56716e06a9210f492,0x1001010121010,[.raw 2 0x1f77777 34 0x14602010437451e40193d01873c373501be2f502c01266c210a1b200f200e039519]⟩,⟨2,0x1cd20c4a62c57570e1346fa8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x5b582eec0cce998b0938050,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0x15550003f322fc73c5fa58e0,0x1001020111000,[.raw 2 0x1f7f57f 27 0x14602193919345f2d032a0129018c241421141f261b0a0f028915]⟩,⟨2,0x348e60fdc669a4894afb0de,0x1101210000,[.raw 2 0x3f5ddff 12 0x13a02012d0222020c020308]⟩,⟨2,0x121a834b754fcd8c01b65c2,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0203040130020b04]⟩,⟨2,0x6b65edb3238c74bb6b58fd6,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x5a76791bc76aefc7b27e15c,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x144020136020b020306]⟩,⟨2,0x1dd35d030d2369f64c433b8a,0x1020110001,[.raw 2 0x3f7f5fd 16 0x146012f012e060140020c0203020108]⟩,⟨2,0x852b6ba1f165713666f2362,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x146013c0134012f0222020b01400203020106]⟩,⟨2,0x29f6b3512e139f8eee49b40c,0x120101010001,[.raw 2 0x37dddfd 31 0x12f022346053f05380535143219300227142306210420041a0a160a104b1b]⟩,⟨2,0x8908da3e03ee55dae297caa,0x1101001110002,[.raw 2 0x177d5ff 14 0x1430223020c0601330224020306]⟩,⟨2,0xc971a10ea2b26017456c74,0x1001010100102,[.raw 2 0x1f777df 10 0x13c02012f0203020106]⟩,⟨2,0xa6e3f676e4ae8d2f4fad9fe,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xa2873d4ffe225c00fddf274,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x2bfe32e67e1bab12dd7feea,0x2100111100,[.raw 2 0x3fdf55f 8 0x13f02012b020b04]⟩,⟨2,0x1ccbd3253b3857609d3c655e,0x10010201111,[.raw 2 0x3df7f55 12 0x13802220203060131020c04]⟩,⟨2,0xf3d8b19380397b1549940a,0x102100111100,[.raw 2 0x37df55f 8 0x13f020b04012b02]⟩,⟨2,0x2db0164c2c4b35ccd279448,0x1001010120100,[.raw 2 0x1f777df 14 0x1460130012c06012f0203020106]⟩,⟨2,0x13785a57744714b4ac122e3c,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0xda2430d06eee4fa5f44385e,0x1020110101100,[.raw 2 0x1fd775f 33 0x1e4605400a3f2d3d323c323b193801273c24061808113010140c641b0132020b04]⟩,⟨2,0x1e77d60f0263a61dd4f15188,0x101201010001,[.raw 2 0x377ddfd 25 0x143020a460544053d0a381424022102160614021108101e15]⟩,⟨2,0x6e7d21168f78b0b90d7a18,0x101201010011,[.raw 2 0x377ddf5 31 0x141021e4605400a3f2d3d323c323b193801273c24061808113010140c641b]⟩,⟨2,0x2faede7584cd87b83a59ed4,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0xe426e55673857d9ccb471fc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2980ed94e824ca600370e04,0x110110201100,[.raw 2 0x35d7f5f 10 0x136020b020306014402]⟩,⟨2,0xd0869bfe2783cf8a01df878,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16348.length) := [(0xd7787c8123ff761b70e8594,13,18),(0x35704ee2b8e89ff9aa3607ba,13,46),(0x17097942cec2c8d8cd532aa0,13,65),(0x23cdc56e6342fb4a703a7cfe,13,67),(0x25afe6ee41c424cbadd92c98,14,14),(0x16431b64b3d4e1c3fb4aa8c,14,19),(0x9f76a11127b893bfe9371dc,14,60),(0x2b31fd6b1bd8ab7f8dea7226,14,65),(0x13c9045c2a1cb74e10ee0a90,16,16),(0x7ae14edefcd6c48a3444f38,16,17),(0x28469633c6157ecf4f9b98a8,16,22),(0x5bdf26f6a9d0bc5416ac248,16,32),(0x3dcbffc453c4c79b15df94a0,16,53),(0xa3bf78acb16faa65c1c8b38,17,68),(0x3f66322211bb81256a83c04,18,33),(0x4290847e88992781cb66d480,18,44),(0x5c02e2d2fcd6a69ee2d9796,18,45),(0x188582a43b48be2da1f8d7e,18,52),(0x253667bc7c240c99dcd1c5f2,19,53),(0x1bd83a1e1d59a650b9a0140,20,35),(0x73bdb0fb7c1d914342c2d9b6,22,56),(0x40b6a316fcddcb2b87371d24,22,70),(0x3c9fc8ddb0eb935c36fe6c2c,23,70),(0x100d6af81a27ff099d99e5db0,24,35),(0x16709feb85a1913d116f3ce,25,53),(0x1e30100916ea75e04696ae1a,25,65),(0x23a9ca266a15b71aec7f2104,26,35),(0x25efb20ecc46c10b6793c5f2,26,68),(0x3eaf95a923f66a7ef2526156,26,70),(0x37a017ad35276ea30cc88d4c,27,35),(0x22d04bee59a29c4eb292ff6,29,47),(0x17d9185d34781e90c95c7ca0,29,61),(0x18a1ac27d71c29ad427f2962,29,67),(0x3f20ac28c22bd4c7f69a0f0a,29,69),(0x1b12f07a850e541265033de,31,59),(0x112e5e6242fa721d68d998e0,33,33),(0x798aeb85b48b3eea6e24734,35,38),(0x225b74cdf7f31a26777192a8,36,39),(0x23599f854356f47e423df8b,38,46),(0x70f85c5d35f199881869810,38,70),(0xb12416746a36039078ec94,39,39),(0x67ea810ac32d39f4adba4c9,39,44),(0x4dbe6657bb697bf5ea20017,39,46),(0x14da6820b979b70780ce7ef,39,53),(0x6ec6586dd5ceae5f5e765f1,39,56),(0x31f58ab71a9e5248ec5fa4a,39,58),(0x560455e342930e86c897a0b,39,60),(0xbaebc35097b30de7add2ebb,40,70),(0x148b36249b4b58c7d9e6c88,41,69),(0x3ee8b9228b830ba19bb096f,42,50),(0x118357f9f3f7fc6fee0e91a,42,51),(0x191395958a096aa4101d96a,42,69),(0xcfe047fb8cb513ea1409424,42,70),(0x10bd40b0dde4cabc62f5fb331,44,63),(0x35cb9594cb9ef7d6315a1b63,46,46),(0x15682e40c1c9f6af6386ea44,46,49),(0x6a011cb101fea4281f5711ae,46,51),(0xee4e4cd8410e4edf3165372,46,54),(0x49aec479a899aebf90dfdff,46,64),(0x6714cba46b5d9e5ac5d24367,53,53),(0xadcc978b9f1c05e40092c50f,53,68),(0xb421e1ec7538d20f8a7b75,54,63),(0x20683d6bf8ba26d4e8fecb80,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16348

namespace W113Vega13.C00.N16350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x54631330267f5f6296,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013f020c020b06]⟩,⟨2,0x2df88cb791792a40ae,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x358f262bca3b755c,0x1012011000011,[.raw 2 0x1df5ff5 8 0x12b02013f020b04]⟩,⟨2,0x360e3e5773c01cfcda,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x450c0fa6a53e7ffa80,0x1001010110002,[.raw 2 0x1f775ff 10 0x1420222040146020304]⟩,⟨2,0x23003ce637530c93b8,0x1001010111002,[.raw 2 0x1f7757f 17 0x1470142013b01390222040c020d014602]⟩,⟨2,0x35f5698f32c02b291e,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0x4cec98a87737a503bc,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,0x7ee52c01165c17de8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304013c020104]⟩,⟨2,0xc4c108d24ba30d7e4,0x1110101011002,[.raw 2 0x15ddd7f 10 0x12f020c020306012e02]⟩,⟨2,0x2d1ebc292bd9a2d30a,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x11dcfccad67fb7eb2e,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0xedfca0ff2e40c2e98,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1a10ed68068713a12,0x1001010101102,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,0x191db462757d3999e,0x2100111100,[.raw 2 0x3fdf55f 8 0x13f02012b020b04]⟩,⟨2,0x10ff619dc4e5922386,0x1001001210011,[.raw 2 0x1f7ddf5 30 0x144023c4741401e3f233c323b0f390f361e2f0c2002123010080f019619]⟩,⟨2,0x5879d4ef185bc908a,0x100120111100,[.raw 2 0x37df55f 8 0x139020b04012b02]⟩,⟨2,0x28818561377d8cfb7c,0x110101001112,[.raw 2 0x35ddf57 10 0x1460203040142022204]⟩,⟨2,0x113be988c4213556b2,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩,⟨2,0x3011958534216b9a78,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x20e524c46c2d79417e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0xcf9beb09b70adc774,0x10210101100,[.raw 2 0x3df775f 10 0x1360203040141020c04]⟩,⟨2,0x19557958fea066c628,0x10210101110,[.raw 2 0x3df7757 27 0x547053f053d053b053a05390a38021408100a0114150143020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16350.length) := [(0x13f90baa475a4645754,1,17),(0x27776c6c38d6db2229c,11,70),(0x1475f327ca1358ded0c,12,13),(0x412f9ab6b3aed7964,12,15),(0x21f92394ac16921a270,12,26),(0x117b07bef4db65ff9a,12,41),(0x4f602cfa59049bf238,13,56),(0x2746f215bb5c267ca2,13,70),(0x7fdb89ef47db09abb2,13,71),(0x5b7c7be6e128d5e276,14,65),(0xb0eb63be423f478764,15,36),(0x12c4fecde398d90e98,15,56),(0x14d474fd95a7002d742,15,71),(0x216360bbb5177a9fcc,16,16),(0x70ade81def2af53a,16,39),(0x6c43e7f2f5e99b61c,16,54),(0x74b82a9fcb831563a0,16,55),(0x2be89e73afd9cee4948,16,56),(0xc44bd6a34486412b2,16,60),(0x1b2048648694c7e89f2,16,61),(0x5b64e2ecaa94bbcef4,17,33),(0x1c99b53f09a691fbc70,24,35),(0xd966b8b72de0737a94,25,35),(0x5d61c77c8815fc303c,25,69),(0xfc10d5b9627a4f9cd6,25,71),(0x81c2452df3fe7ded4,26,26),(0x1a6b1c26ab2e162c8,30,71),(0xa3cb14c734830d6468,31,69),(0x335a246fc04ea0f9e4,32,71),(0x57526942998aeacd28,33,33),(0xfff46e20f532134ce,33,65),(0x321a4ca38695138dfc,33,66),(0x445ecd13893ca5b45c,33,67),(0x37e484e97b65166f3d4,35,58),(0xbe650e9666a51d2782,35,60),(0x837b80143319ee6abc,35,61),(0x259642b9304b787a5c,35,71),(0xeecb8432f8c5b6976,36,38),(0x15957a95038586e616,36,39),(0xd73a0d85a1604f6,39,39),(0x1aa3b6e4f4074f8da,39,51),(0x1acfc769b15440ca1,39,61),(0x6b0d6af816819565,39,70),(0x107be67e9532b3de645,44,50),(0x26b7759854bd26ee9e3,44,53),(0x55d85c79d02e532854,44,65),(0x18d72b90a9acbdb1089,45,51),(0x1571993581e1ce2fc74,48,52),(0x1774d29613e370284a4,50,62),(0x15396807174411310a4,50,71),(0xfc08907d85f0a6ee68,51,56),(0x101941d6398c8e7665c,51,62),(0x8fea68a2483a566267,51,71),(0x6ec04a9d1375264e91,52,53),(0xb378501f73813ec156,54,71),(0x32301f1f56da085535a,56,69),(0x119ee0b86273c8a9271,57,71),(0xd61d8c465c28e20202,58,58),(0xbc678cc77ddb270fde,58,61),(0x2b30786fb4984d1ad1e,61,61),(0x23f98d55d8ab436ba9,62,69),(0x23adcb70df65d7dbab3,62,70),(0x16102d35229400cf19,64,70),(0x5773502cf894d81817,65,65),(0xaa74a32f0503c7c550,66,68),(0x20239d94025b191612f,66,69),(0xa744f723a32a796dd,66,70),(0x1db0600087ec59691d,68,68),(0x85ed06994cee818569,71,71)]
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
theorem conclusion : AffineWireTree.Solves t16350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16350

namespace W113Vega13.C00.N16351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,81416,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,87289,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013f020c020b06]⟩,⟨2,8733,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b04013f020c04]⟩,⟨2,16430,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,4348,0x11012001011,[.raw 2 0x3d77f75 10 0x137020304012c020c04]⟩,⟨2,0x238ea,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,135,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304013c020104]⟩,⟨2,37098,0x110101001112,[.raw 2 0x35ddf57 10 0x1460203040142022204]⟩,⟨2,4514,0x1100120111100,[.raw 2 0x17df55f 10 0x139020c020b06013702]⟩,⟨2,78884,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,3451,0x10011001211,[.raw 2 0x3df5f75 10 0x1380203040135020b04]⟩,⟨2,95982,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1360203040144020b04]⟩,⟨2,1452,0x110110200100,[.raw 2 0x35d7fdf 10 0x136020b040144020304]⟩,⟨2,31499,0x110110201100,[.raw 2 0x35d7f5f 10 0x136020b020306014402]⟩,⟨2,5098,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x14202220401400203020106]⟩,⟨2,84565,0x1001010110002,[.raw 2 0x1f775ff 10 0x1420222040146020304]⟩,⟨2,73128,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,90316,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,3622,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,1231,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,27206,0x1101201010001,[.raw 2 0x177ddfd 27 0x143020c04013f023b013a013901380137012e0224021002010415]⟩,⟨2,18590,0x1101201010011,[.raw 2 0x177ddf5 10 0x141020c040136020304]⟩,⟨2,14669,0x121001010011,[.raw 2 0x377ddf5 25 0x132020b0401470142023c023b013a01360224021004030413]⟩,⟨2,25506,0x1001010100112,[.raw 2 0x1f777d7 10 0x13c020104012f020304]⟩,⟨2,55419,0x1001010101112,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,3777,0x10210101100,[.raw 2 0x3df775f 10 0x1360203040141020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16351.length) := [(1337,0,0),(2922,0,1),(3108,0,2),(2906,0,3),(2194,0,4),(2459,0,5),(2787,0,6),(3190,0,7),(2845,0,8),(2489,0,9),(3704,0,10),(2946,0,11),(2642,0,12),(1160,1,1),(3031,1,2),(2847,1,3),(2771,1,4),(2644,1,5),(2572,1,6),(2890,1,7),(3185,1,8),(2499,1,9),(3130,1,10),(2977,1,11),(3105,1,12),(0x1a64b,1,17),(45838,1,44),(0xa93ed,1,45),(16027,1,46),(0xb5d9b,1,60),(0x32b53,1,62),(0xdd9fa,1,64),(2113,2,2),(2900,2,3),(3388,2,4),(1615,2,5),(2747,2,6),(2386,2,7),(3562,2,8),(2978,2,9),(2378,2,10),(3518,2,11),(3206,2,12),(1389,3,3),(2860,3,4),(2808,3,5),(2873,3,6),(2831,3,7),(2830,3,8),(2849,3,9),(2856,3,10),(2858,3,11),(2823,3,12),(0x6731c,3,16),(0x93d42,3,26),(0x923dc,3,32),(0x3f539,3,33),(0xa1413,3,44),(0x54335,3,50),(11090,3,71),(1650,4,4),(3223,4,5),(2695,4,6),(2100,4,7),(4281,4,8),(2371,4,9),(2152,4,10),(3014,4,11),(2692,4,12),(2217,5,5),(2955,5,6),(2549,5,7),(2988,5,8),(2769,5,9),(2165,5,10),(2297,5,11),(2417,5,12),(1375,6,6),(2939,6,7),(2919,6,8),(2722,6,9),(3085,6,10),(2809,6,11),(2829,6,12),(1821,7,7),(1658,7,8),(2968,7,9),(3928,7,10),(2654,7,11),(2736,7,12),(1981,8,8),(3157,8,9),(936,8,10),(3175,8,11),(3424,8,12),(1203,9,9),(3584,9,10),(2767,9,11),(2750,9,12),(1909,10,10),(2764,10,11),(3078,10,12),(1576,11,11),(0x77614,11,12),(0x1e824b,11,36),(0xb6ac3,11,46),(0xced02,11,60),(0x1daaa2,11,65),(0xbc858,11,70),(484,12,12),(0x1f59c,12,16),(77760,12,57),(0x5388a,12,62),(86814,16,16),(0x129c2b,16,36),(0x24aa8,16,56),(61070,16,70),(0x264b2,16,71),(0x8edc6,24,35),(0x1acc25,34,35),(36769,34,39),(0x54083,34,44),(0x96bd3,34,56),(0x6e40a,34,62),(94380,34,66),(79858,35,39),(0x116379,35,51),(0xba0ba,35,60),(0xac4ae,35,62),(0x16dad3,35,63),(0xc1515,35,66),(0xaac3d,35,67),(0xde64e,36,63),(0x44da1a,36,69),(8345,39,57),(31837,39,69),(202,39,71),(0x508a7,46,71),(0x7c252,48,62),(0x5f428,50,62),(0x7cb32,50,66),(21375,57,60),(0x63252,60,71),(0x9b453,62,70),(0x51766,67,71),(0x7cde5,70,71)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2660,![9,4,11,0,-28,-34,2,24,-29,6,40,3,-3]),(1126,![1,-35,-23,0,-13,11,-16,14,8,-16,22,-3,-40]),(588,![34,9,10,0,-15,-40,-9,28,-18,-19,29,20,12]),(0x2e211,![1,0,0,0,0,3,-3,3,-4,2,-2,-1,0]),(34597,![0,1,4,0,2,-3,0,-2,3,0,-2,2,1]),(322,![2,-11,-40,0,-17,26,0,20,-27,-1,19,-16,-12]),(63986,![3,0,-1,0,0,-4,2,0,-1,0,2,2,1]),(800,![32,-5,-20,0,31,9,0,-1,-24,26,-40,0,38]),(127,![7,20,-2,0,7,-6,8,-3,-9,19,-12,2,-40])]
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
theorem conclusion : AffineWireTree.Solves t16351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16351

namespace W113Vega13.C00.N16352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,15811,0x1001210101110,[.raw 2 0x1f77757 10 0x145013f012b06012f02]⟩,⟨2,0x19860,0x20110101100,[.raw 2 0x3fd775f 14 0x145013b0136060132020c020b06]⟩,⟨2,0x36a39,0x110101010002,[.raw 2 0x35dddff 17 0x12f0204450144013c033b0130012e030d]⟩,⟨2,5671,0x1001010100112,[.raw 2 0x1f777d7 19 0x1450144013c0130012e030b0145013b012f06]⟩,⟨2,0x218c8,0x1001010101112,[.raw 2 0x1f77757 17 0x4450144013c033b0130012e030d012f02]⟩,⟨2,25673,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,3518,0x1112010000111,[.raw 2 0x15f7fd5 12 0x130020b040145013b013a06]⟩,⟨2,5411,0x101201010001,[.raw 2 0x377ddfd 19 0x143020544053b05380a240218021406100f0f]⟩,⟨2,73021,0x12011000011,[.raw 2 0x3df5ff5 12 0x137020145013b0135020b08]⟩,⟨2,90999,0x10110201100,[.raw 2 0x3dd7f5f 12 0x145013b0136060144020b04]⟩,⟨2,6925,0x10210101100,[.raw 2 0x3df775f 12 0x145013b0136060141020c04]⟩,⟨2,0x19516,0x1102111000,[.raw 2 0x3f5f57f 12 0x145013b013a06012d020c04]⟩,⟨2,0x23bfd,0x11012000011,[.raw 2 0x3d77ff5 12 0x137020145013b012c020c08]⟩,⟨2,11773,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a020c040145013b012d06]⟩,⟨2,32172,0x1001102111000,[.raw 2 0x1f5f57f 12 0x145013b013a020c08012d02]⟩,⟨2,1928,0x1101001210001,[.raw 2 0x177ddfd 29 0x1430223020c06013f023b013a013901380137012e0224021002010415]⟩,⟨2,2668,0x110210001111,[.raw 2 0x35f7f55 14 0x245013b0133012f08013a020c04]⟩,⟨2,8537,0x2101111000,[.raw 2 0x3fdd57f 12 0x145013b013a060130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16352.length) := [(3436,0,0),(6840,0,1),(6591,0,2),(6697,0,3),(6404,0,4),(6066,0,5),(6547,0,6),(6975,0,7),(6416,0,8),(6464,0,9),(6750,0,10),(6877,0,11),(6733,0,12),(3775,1,1),(6101,1,2),(6459,1,3),(6734,1,4),(6276,1,5),(7067,1,6),(6369,1,7),(6310,1,8),(6978,1,9),(6320,1,10),(7119,1,11),(7387,1,12),(3969,2,2),(6982,2,3),(5859,2,4),(6021,2,5),(6118,2,6),(6862,2,7),(6551,2,8),(6167,2,9),(7369,2,10),(5932,2,11),(6060,2,12),(3706,3,3),(6251,3,4),(6675,3,5),(6232,3,6),(7112,3,7),(5903,3,8),(6267,3,9),(7079,3,10),(5804,3,11),(6540,3,12),(4035,4,4),(7410,4,5),(6751,4,6),(5751,4,7),(7180,4,8),(6788,4,9),(4986,4,10),(6387,4,11),(6469,4,12),(0x479c4d,4,69),(4312,5,5),(6221,5,6),(6199,5,7),(5812,5,8),(7418,5,9),(5380,5,10),(5645,5,11),(6307,5,12),(3571,6,6),(6092,6,7),(7123,6,8),(6467,6,9),(6507,6,10),(7098,6,11),(7176,6,12),(3966,7,7),(5563,7,8),(6555,7,9),(7223,7,10),(6604,7,11),(6338,7,12),(4311,8,8),(5568,8,9),(6440,8,10),(6923,8,11),(6275,8,12),(4049,9,9),(5552,9,10),(6683,9,11),(6783,9,12),(4409,10,10),(6725,10,11),(6765,10,12),(4021,11,11),(7078,11,12),(67466,11,43),(86911,11,55),(0xc24ce,11,56),(0x15d8ba,11,62),(0x90716,11,66),(0x1050c1,12,12),(0xf5934,12,56),(75535,12,59),(0xc2a56,12,67),(0x39e940,12,69),(12507,13,56),(0x3ad05,16,46),(0x8830c,16,55),(0x789c0,16,56),(0x2c3cd,16,60),(0x4aaca,16,61),(49430,17,69),(0x280a1,26,66),(0x32e9c,32,61),(19585,33,69),(39402,34,58),(63079,35,39),(0x256a3f,35,51),(0x4cf86a,35,59),(0x221c78,35,60),(0x2deb61,35,63),(0x1987c6,35,66),(0x7a221e,35,69),(2839,39,61),(0x60901,44,46),(0x4f324,44,55),(0x38b20,44,67),(0xba5a6,44,68),(0x89bd9,44,69),(25707,46,57),(61573,46,64),(0x990de,46,66),(0x2900f,48,56),(0xe1a3a,50,56),(0x1a217a,50,66),(0x79db9,50,67),(0x12b036,51,62),(0x27d19,51,66),(0x8efb4,52,69),(0x2b0ba,56,59),(0xb5b7e,57,59),(0x2550f,57,60),(0x443e9,58,59),(0x34dae,58,61),(0x7c158,59,59),(50989,59,60),(0xbe0c3,59,61),(0x8bd85,59,63),(0x75238,59,66),(0xfe50d,59,68),(0x208fba,59,69),(0x2e431,60,62),(0x61a5e,61,63),(91253,62,66),(0x228cb8,63,69),(0x40b15,66,66),(0x3545d,66,67),(0xd74d7,69,69)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1113,![0,13,40,2,11,-12,14,-19,-10,4,-11,-4,13]),(264,![8,28,-21,-14,-20,-24,18,13,-15,21,7,40,29]),(1550,![4,8,1,29,-10,15,-9,20,-40,6,10,-22,12]),(1363,![9,-9,25,12,-25,-40,-3,20,12,-30,35,0,-8]),(495,![3,-25,-40,0,5,14,-4,26,2,-31,13,21,-13]),(538,![37,26,5,0,4,-39,-9,21,-23,2,4,40,9]),(237,![5,27,-26,0,34,-14,31,-33,40,-29,-12,7,29]),(110,![5,1,-7,0,23,7,-6,12,-2,13,-40,-4,-13]),(1165,![4,-22,-4,0,1,5,3,4,-12,8,-7,-1,40])]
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
theorem conclusion : AffineWireTree.Solves t16352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16352

namespace W113Vega13.C00.N16353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x23539,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,77474,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401410223020c06]⟩,⟨2,13042,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,48344,0x110101020011,[.raw 2 0x35ddff5 14 0x12f02010401430142013f020b08]⟩,⟨2,94057,0x120101010001,[.raw 2 0x37dddfd 23 0x12f0214430f3f053b053001270a22021a0416060d2813]⟩,⟨2,3530,0x10210101100,[.raw 2 0x3df775f 10 0x1360203040141020c04]⟩,⟨2,179,0x1021010101110,[.raw 2 0x1f77757 23 0x14430f3f053b053001270a22021a0416060d2813012f02]⟩,⟨2,0x19a73,0x1001010121100,[.raw 2 0x1f7775f 14 0x1430142013f020b08012f020104]⟩,⟨2,48840,0x1001010101112,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,71052,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013f020c020b06]⟩,⟨2,58848,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,52028,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,11931,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,8792,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,1957,0x1101001210011,[.raw 2 0x177ddf5 12 0x1410223020c060136020304]⟩,⟨2,0x1b84a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,1384,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,18402,0x101101210000,[.raw 2 0x375ddff 8 0x131020143020004]⟩,⟨2,35866,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,23295,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,68494,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x14202220401400203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16353.length) := [(5906,0,0),(10905,0,1),(12076,0,2),(11562,0,3),(11348,0,4),(11132,0,5),(11329,0,6),(11860,0,7),(11543,0,8),(11477,0,9),(11747,0,10),(0x71d64,0,11),(11538,0,12),(5604,1,1),(11659,1,2),(11641,1,3),(11907,1,4),(12110,1,5),(11478,1,6),(11249,1,7),(12429,1,8),(11318,1,9),(10866,1,10),(11101,1,11),(12003,1,12),(6034,2,2),(11836,2,3),(11552,2,4),(10929,2,5),(11789,2,6),(11584,2,7),(10972,2,8),(11613,2,9),(11745,2,10),(11566,2,11),(11486,2,12),(0x21fb41,3,3),(11346,3,4),(11502,3,5),(11326,3,6),(11757,3,7),(11719,3,8),(11318,3,9),(11626,3,10),(0x7ff9f9,3,11),(0x570845,3,12),(72513,3,26),(0x38813,3,33),(0x131a2c,3,44),(0xc6ae4,3,63),(0x635a73,3,67),(5923,4,4),(11770,4,5),(11537,4,6),(11316,4,7),(11781,4,8),(11443,4,9),(11285,4,10),(11610,4,11),(11860,4,12),(5933,5,5),(11863,5,6),(11143,5,7),(11969,5,8),(11365,5,9),(11568,5,10),(11393,5,11),(11885,5,12),(5650,6,6),(11643,6,7),(11764,6,8),(11592,6,9),(11186,6,10),(11699,6,11),(11575,6,12),(5869,7,7),(11376,7,8),(11525,7,9),(12001,7,10),(11462,7,11),(11440,7,12),(5489,8,8),(12072,8,9),(11363,8,10),(11594,8,11),(11238,8,12),(5568,9,9),(11754,9,10),(11547,9,11),(11875,9,12),(5802,10,10),(11615,10,11),(11173,10,12),(5521,11,11),(11574,11,12),(0x265ad,11,43),(0x9ad2c,11,45),(0xedc93,11,46),(0x1870bb,11,48),(0x1ea241,11,52),(0xd3a81,11,56),(0x6164d,11,60),(0xd51bf,11,66),(0xc42a8,11,67),(67638,12,12),(0x4e079,12,44),(0x2b974,12,66),(37636,16,33),(0x740e1,16,35),(0x5db47,16,44),(0x25c6a,16,67),(32082,18,63),(0x5b0f8,24,35),(63452,24,60),(0x3dda3,26,66),(0x2759a,33,66),(0x74e96,34,35),(0x1892f4,34,36),(0xa13e8,35,57),(56366,35,59),(0x1f59ed,35,63),(0x131c44,36,50),(0xa0934,36,59),(0x231888,36,63),(0x2de327,36,67),(3116,39,46),(5934,39,51),(3469,39,53),(2168,39,60),(7325,39,63),(15585,39,67),(2262,44,53),(78983,45,62),(0x64678,49,60),(0x1f34f,50,62),(0x534c0,51,62),(0x1e65f4,51,67),(0x62b76,55,59),(0xd9a17,55,67),(0x335bb,58,63),(88079,59,61),(0xa5708,59,62),(0xc847d,60,62),(0x64f2e,60,63),(0x621b5,60,66),(0x1cf900,60,67),(23016,62,65),(0x66763,64,67),(86822,66,66),(0xbff6c,66,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1338,![7,14,40,4,18,-14,7,-13,-7,-3,-22,1,14]),(581,![16,0,-16,5,40,-3,-33,7,-5,-15,7,5,9]),(836,![36,-38,28,6,-22,-40,-8,25,-24,1,28,8,-17]),(1153,![6,25,-17,-7,-6,-36,30,-16,12,-28,40,0,25]),(545,![12,36,-15,9,3,1,10,0,-40,24,4,8,-18]),(48,![3,-18,-10,40,11,-4,15,-13,-3,5,0,-37,-1])]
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
theorem conclusion : AffineWireTree.Solves t16353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16353

namespace W113Vega13.C00.N16356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2a183,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201440203020106]⟩,⟨2,760,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040144020304]⟩,⟨2,28186,0x1001010101112,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,58543,0x1001010121110,[.raw 2 0x1f77757 10 0x1440203020106012f02]⟩,⟨2,0x188e6,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,96643,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1360203040143020b020106]⟩,⟨2,15297,0x110110201110,[.raw 2 0x35d7f57 31 0x1c842193e7d391933322e03280227141f0a1e2810280d320b02ac19014302]⟩,⟨2,24602,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,80776,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,66149,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,98748,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x22579,0x21011000011,[.raw 2 0x3f75ff5 14 0x1370201440142012f020c02030a]⟩,⟨2,9597,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,1773,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1430201040136020b020306]⟩,⟨2,15096,0x1001010121100,[.raw 2 0x1f7775f 10 0x144020304012f020104]⟩,⟨2,8359,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,14421,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,19260,0x110121001100,[.raw 2 0x35ddf5f 10 0x1400203040134022204]⟩,⟨2,48125,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204014301420140020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16356.length) := [(5827,0,0),(11361,0,1),(11094,0,2),(10968,0,3),(10751,0,4),(10585,0,5),(11764,0,6),(10890,0,7),(10661,0,8),(11425,0,9),(12017,0,10),(11606,0,11),(11378,0,12),(6039,1,1),(11221,1,2),(11293,1,3),(11524,1,4),(11214,1,5),(11229,1,6),(10635,1,7),(11378,1,8),(11654,1,9),(10510,1,10),(11577,1,11),(11708,1,12),(0x11d340,1,60),(5501,2,2),(11294,2,3),(11513,2,4),(11622,2,5),(10868,2,6),(10990,2,7),(11502,2,8),(11223,2,9),(10795,2,10),(11072,2,11),(11235,2,12),(5558,3,3),(11127,3,4),(11349,3,5),(10969,3,6),(11398,3,7),(11264,3,8),(11187,3,9),(11114,3,10),(10979,3,11),(0x58247,3,12),(0x668c3,3,26),(0x47912,3,33),(0x3379b9,3,35),(0x1f31f,3,50),(0x8fa11,3,53),(0x50add,3,61),(0x2286c2,3,66),(0x19acd4,3,68),(5716,4,4),(11609,4,5),(10679,4,6),(11609,4,7),(11441,4,8),(11380,4,9),(10386,4,10),(10745,4,11),(11171,4,12),(5850,5,5),(10693,5,6),(11890,5,7),(11656,5,8),(11029,5,9),(10124,5,10),(10620,5,11),(11023,5,12),(5629,6,6),(11006,6,7),(10675,6,8),(11233,6,9),(12439,6,10),(11432,6,11),(11274,6,12),(5608,7,7),(11696,7,8),(10955,7,9),(10571,7,10),(10879,7,11),(10779,7,12),(5795,8,8),(11137,8,9),(10364,8,10),(10689,8,11),(11205,8,12),(5736,9,9),(11016,9,10),(11554,9,11),(11355,9,12),(6591,10,10),(12045,10,11),(11336,10,12),(5851,11,11),(11316,11,12),(61267,11,33),(0x191766,11,35),(67717,11,45),(21747,11,47),(0x4a54e,11,52),(0x58c06,11,56),(0xa8a9e,11,59),(0x39bdc,11,62),(5783,12,12),(52133,12,16),(0x276786,12,36),(8708,12,39),(0x760a6,12,44),(0x4b5c4,12,46),(0x12c127,12,62),(0x6405d,12,64),(0x38215,16,60),(0xf2405,24,35),(81000,26,62),(27858,33,62),(0x28c78,34,35),(0x2915b,35,48),(0x9381a,35,53),(0x1da73a,35,60),(0x1a704,35,63),(0x174fa5,35,65),(0x1a2c71,35,66),(0x95ec0,36,50),(0x219241,36,59),(0x50e4a3,36,66),(0x2832c8,36,68),(4174,39,59),(3342,39,60),(2395,39,61),(2841,39,67),(4063,40,66),(78168,43,66),(0x22866,44,60),(0x777cf,45,59),(0x2da43,47,59),(0x2a0e8,51,56),(0x286ce,52,60),(0x71e0b,52,66),(0x7eb1a,55,59),(0x39958,58,67),(0x3a154,59,64),(8073,59,66),(0x658fd,59,67),(0x6aba3,60,62),(0xa4d12,60,68),(0x186952,64,66),(0x373bb,66,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(655,![23,7,-8,-3,-18,-24,17,-19,-19,5,40,21,12]),(300,![12,-24,-23,14,23,16,15,-40,19,-11,-10,10,7]),(683,![14,-9,-24,-3,-15,11,-34,5,-7,-6,40,-7,-10]),(476,![39,0,29,16,0,-32,-9,40,-12,-30,2,4,20]),(842,![4,-40,-6,-3,5,-10,34,-27,13,-28,25,-11,23]),(14161,![1,-1,0,-3,-1,-4,3,0,-3,3,2,3,-2]),(44,![11,-5,-3,-26,-6,-40,27,-1,-31,33,24,34,-24]),(1629,![6,-36,-14,-1,-17,0,-2,15,-11,-18,40,-6,-21]),(1185,![16,-10,8,40,9,-19,-4,15,-3,-18,1,19,31]),(0x29382,![1,4,1,0,-2,-3,0,2,-3,2,2,0,-1]),(96865,![1,1,-1,-4,1,-2,1,0,2,-3,1,1,2])]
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
theorem conclusion : AffineWireTree.Solves t16356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16356

namespace W113Vega13.C00.N16357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x392686fb09c28e3bb4,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0xcbfa091cf32b2f5ff0,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x4d3cbc4e8ef3f6c5fc,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0xa7eb9fa95280453138,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b4b6b03175e90d1670,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,0x1c3b38bdc1340bcc18,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304013c020104]⟩,⟨2,0x6b369e756028b90ddc,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x2f81e9a7fbf5ad850c,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139020c04]⟩,⟨2,0xabcb24835308daa594,0x110101001012,[.raw 2 0x35ddf77 31 0x144021e4301873c053b233923351e333c2f232c0126321a0e0f1c0d01e619]⟩,⟨2,0xa5f4e42085b4798ef4,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x267600670b49d65ccc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x10e48f35f7ea5482a8,0x1110011000211,[.raw 2 0x15f5ff5 8 0x12d020c04013f02]⟩,⟨2,0x2a971a94d5969710c0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0x54ab6f201dd4668774,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x4808cc8b492364c060,0x110121100,[.raw 2 0x3fd775f 10 0x139020132020c020b06]⟩,⟨2,0x73d769a35e650b1cb4,0x1000110121100,[.raw 2 0x1fd775f 10 0x139020c040132020b04]⟩,⟨2,0x12b2ddded7c37304148,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x6576b9f2f154c6c0d0,0x110101201100,[.raw 2 0x35ddf5f 14 0x143014201400203080134022204]⟩,⟨2,0x2445944645c6dad064,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,0x20e7160295468557d4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x2637ebe919e1205c88,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204014301420140020308]⟩,⟨2,0x3fb91a1b6302ea76d4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x6d36b97ef2b208abd0,0x1001010110102,[.raw 2 0x1f775df 31 0x1e4301873c053b233923351e333c2f232c0126321a0e0f1c0d01e619014402]⟩,⟨2,0x3fbbd6526f13ab60ec,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16357.length) := [(0x32d31244bd314c8b3c,13,45),(0x1b6c81dfce280aa97b0,13,60),(0x27fec02665988adf68,14,14),(0x12dde6578eced4550e0,14,45),(0x234e96bbe7d878b5098,14,52),(0x2d4b9f3ef88425d8286,15,60),(0x12da88f158fa64daab0,15,68),(0x21984a8c9541d07568,16,16),(0x131d1fd0780f7f427f8,16,48),(0x1bb2eb71de94535ebf4,17,44),(0x1d3ff115e0c8a7d7fc8,17,53),(0x806b6d330ed4c4b84,17,67),(0x3cb408c41de3fc2d6c,20,68),(0xb122f410afbecd1d50,22,60),(0xec06d6e2003a9877a4,22,68),(0x1a2acd43825dac9f60,23,35),(0x27fa82cc3c6cf59a14,23,66),(0x822559b0592a8836c,24,66),(0x10a9433c5685a51378,25,35),(0x90e490b5eb10e2c1a8,25,67),(0xc15040170fa2f1bcf0,26,26),(0x4a41bedb0daec4c0ea8,26,35),(0x5b8e6efb6cff050940,26,60),(0xb21b7ed200b4e2a9e,28,60),(0x13758fb0b3195837e4,28,68),(0xffe88df8190d4fbc90,29,44),(0x12479a1cd1f7dd61d5c,29,62),(0x6f03ec2920a783fe5c8,29,68),(0x17093224a4c506f85a2,30,60),(0x36f2a963677ba8c0898,31,35),(0x1534d976240bb20fef8,31,66),(0x3d457bd7101664d560,32,60),(0x1f20ee66d164a724d5c,32,68),(0xc50462f9a1b0d1f2a4,33,44),(0xb4806e3c1b8469e0e0,33,52),(0x293c1f3f3cd90cb5c6c,33,68),(0x200e9019ca542a363c,35,39),(0x771e4f2c52894b14c,35,40),(0xa599e0921541642d9c,35,42),(0x568af666b97e8636cc0,36,61),(0x87135edb025250aab6,38,68),(0x1e0b80b659270ffac4,39,50),(0xdbd489e2eae2eb538,39,56),(0x2db107d84e9bd4f3ca,39,66),(0x162b01d27a6f173e22,41,68),(0x20b7cc3c24e5599412,42,68),(0xa1813ee92464227a26,44,44),(0x351a74cf3bdf90aa30e,44,50),(0x7ffcabf6b571c4ad470,44,53),(0x87e41a57bf554524da,44,61),(0x7d6365083b9c07ef1a,45,45),(0x99b25c5b8c6a616c96,46,59),(0x143c25320d787bede6,47,62),(0x657e3a5d43f08548794,50,52),(0x2881055d3617fd02d85,50,60),(0x304560dc44ff504905b,51,60),(0x68f092bf19ec73c50c4,51,64),(0x5a3c9575368d7f83998,52,53),(0x1842546842e04fb642a,52,67),(0x3bdce94e522a2778aa2,54,54),(0xc164783daa06a7240c,56,56),(0x241f0b1dceccef60d6e,58,58),(0x141fe6a6649e2101538,59,62),(0x1b2a3a4e3f7dfc13eca,60,66),(0x4befdfbd2b89d7f702,61,61),(0x563000cb3dedde45d6,62,67),(0x4fabc488509e99c47e,63,63),(0x24750f03cf82e4e9f56,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16357

namespace W113Vega13.C00.N16358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x132271be0334,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401410223020c06]⟩,⟨2,0x52fb3fdf162,0x110210001111,[.raw 2 0x35f7f55 10 0x143020004013a020c04]⟩,⟨2,0x403a904c3448,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x3356ecddd48,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x139a47f87a66,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x36e79c4f2096,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0xc80a81c6ef4,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x32aaf7da3b06,0x110101020001,[.raw 2 0x35ddffd 14 0x12f020143013f01340223020c0a]⟩,⟨2,0x629a65019cc,0x1001010101112,[.raw 2 0x1f77757 10 0x13c0203020106012f02]⟩,⟨2,0x1ec640d35748,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013c0203020106]⟩,⟨2,0x362f95f5e0a,0x110121001100,[.raw 2 0x35ddf5f 10 0x1400203040134022204]⟩,⟨2,0x1f1f27c0a64,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x40582a0d222,0x1120100111100,[.raw 2 0x17df55f 23 0x1430142013b01390135012f0223060c020b0213013702]⟩,⟨2,0x22e50a85528,0x1021010101110,[.raw 2 0x1f77757 14 0x143013f012b0223020c0a012f02]⟩,⟨2,0x15d81894e92c,0x1001010120011,[.raw 2 0x1f777f5 14 0x1340222040143013b012c020c08]⟩,⟨2,0x11b4e8f41fee,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x10fce7585fd4,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x1b8f25da037a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0x221b48386ec4,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,0x3b58f3838dc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x29fbe7eb7e2,0x110101021100,[.raw 2 0x35ddf5f 14 0x143013b012c020c080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16358.length) := [(0x2aca01b6f4608,3,53),(0x5bfdc3ef9fcd8,3,59),(0x194e9c73c0cc0,11,33),(0x1193ff992e84,11,48),(0x1a51e8a196fc8,11,50),(0x762b6409ebdc,11,51),(0x79fb39256300,12,14),(0xf96d4a337104,12,33),(0xea41ea2b7778,12,65),(0x761693cca7de,12,66),(0x4c3856f81c1a,13,60),(0x3a8f0d5c7e0,14,14),(0x194194c1002c,14,45),(0x102d676c9b58,14,56),(0x305afaee60d0,16,61),(0x7fd96af1787c,16,67),(0x3bf7e618184c,18,35),(0x5011dea735d8,22,35),(0x36e20be68ca4,22,67),(0x1be4161793da0,23,35),(0x37f80fc37460,24,35),(0x7eb98289b88,24,36),(0x100390f14bc4,26,26),(0x229312e316fc,26,35),(0xe9da6619cfa,26,44),(0x2fe67418e1e4,26,62),(0x10253e1e54916,26,67),(0x9f299bca74c0,31,35),(0x15d001e01ed1c,31,67),(0x9e488f6aa14,33,33),(0x53c9de0fb9e0,33,44),(0x5895b01dc6d2,33,52),(0x69335861495c4,34,36),(0x185729e7a8324,35,46),(0x360ffad3b130,35,51),(0x10f1bfd45c6c,35,59),(0x52fbe2651a5f4,35,60),(0x3daf7e78c7cac,35,67),(0x939049ea0070,36,57),(0x72286c434c96,36,59),(0x1f8b964dc7090,36,61),(0xdd3176e7641,39,61),(0x159bc53365f,39,66),(0xb034691d17,40,67),(0x6518474f20c6,44,44),(0xd9eedcddcd68,44,60),(0x66ae44f570ef,44,66),(0x4350da2c985e,45,48),(0x9fa7af6f8d2a,45,52),(0x21246b183232a,45,59),(0x2925174251a93,45,67),(0x17b47156a6c50,47,59),(0x9f37a7edfc91,47,67),(0x2cd6ceaf65eb,52,56),(0xf898de3a289b,52,60),(0x3f43be3e9cc5,53,56),(0x1432c6b8921ba,55,61),(0x2f52a685f31d,58,61),(0x2151615182b2f,58,66),(0x116ad7cbb18fe,59,60),(0x1d213cb067739,59,67),(0xac1b22045f99,60,60),(0xf3f2f391a4e9,60,61),(0x165fc28bd7b9,60,62),(0xba73f576349,60,64),(0x289758027ee8b,60,67),(0x13aae31b8b9bd,61,61),(0x240cfcbd2bf3,61,67),(0x10895f51ef2b4,62,62),(0xf596b96169df,64,66),(0x3470024aa3de,67,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t16358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16358

namespace W113Vega13.C00.N16359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x260ab,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,47290,0x1020110101100,[.raw 2 0x1fd775f 30 0x2f74102933d193c042a0127321f6418321432126e10058a150132020b04]⟩,⟨2,89815,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,3563,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702013f020c020b06]⟩,⟨2,47278,0x110101020001,[.raw 2 0x35ddffd 14 0x12f020141013f0134020b02010a]⟩,⟨2,88327,0x1001010121100,[.raw 2 0x1f7775f 14 0x141013f0134020b08012f020104]⟩,⟨2,23411,0x1001010121110,[.raw 2 0x1f77757 14 0x141013f0134020b02010a012f02]⟩,⟨2,81892,0x10210001111,[.raw 2 0x3df7f55 12 0x13302240203060131020c04]⟩,⟨2,38907,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,530,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩,⟨2,47442,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1b713,0x110101020011,[.raw 2 0x35ddff5 14 0x12f0201040141013f0134020b08]⟩,⟨2,4805,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x291c8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,18517,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,23113,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,42297,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x1340222040140020304]⟩,⟨2,6199,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16359.length) := [(5624,0,0),(11262,0,1),(11108,0,2),(11104,0,3),(11253,0,4),(10808,0,5),(11045,0,6),(11131,0,7),(10967,0,8),(10940,0,9),(11338,0,10),(11084,0,11),(11289,0,12),(5670,1,1),(11198,1,2),(0x481086,1,3),(10949,1,4),(10798,1,5),(11141,1,6),(11129,1,7),(10992,1,8),(10987,1,9),(11470,1,10),(11080,1,11),(11099,1,12),(0x44adb,1,36),(0x1e66d,1,48),(0x1bf6b6,1,51),(0xab0bb,1,55),(0xa233b,1,60),(40699,1,64),(5484,2,2),(11098,2,3),(10295,2,4),(11320,2,5),(11265,2,6),(11087,2,7),(11247,2,8),(11198,2,9),(11440,2,10),(11094,2,11),(10507,2,12),(0x1999a8,3,3),(11113,3,4),(11058,3,5),(11119,3,6),(11131,3,7),(11088,3,8),(11097,3,9),(11120,3,10),(0xc099bb,3,11),(11077,3,12),(0x1b8e0,3,33),(0x399fd5,3,36),(0x1412d2,3,44),(0x25abec,3,52),(0x91bba,3,57),(0x35f9af,3,62),(0x38533d,3,65),(6119,4,4),(11157,4,5),(10614,4,6),(11096,4,7),(10806,4,8),(10823,4,9),(11327,4,10),(11121,4,11),(11686,4,12),(5776,5,5),(11133,5,6),(11111,5,7),(11327,5,8),(11372,5,9),(10320,5,10),(11108,5,11),(11025,5,12),(5633,6,6),(11060,6,7),(11230,6,8),(11189,6,9),(11131,6,10),(11113,6,11),(10824,6,12),(5575,7,7),(11082,7,8),(11075,7,9),(11155,7,10),(11067,7,11),(11090,7,12),(5643,8,8),(11251,8,9),(10817,8,10),(11112,8,11),(10872,8,12),(5630,9,9),(10868,9,10),(11093,9,11),(10891,9,12),(5752,10,10),(11086,10,11),(11497,10,12),(0x1635c6,11,11),(11116,11,12),(22294,11,13),(0x4caed,11,14),(0x28b9a,11,26),(63053,11,31),(0x8aed6,11,45),(0x19532e,11,48),(0x363ba5,11,51),(0x5bc06,11,59),(0x168c94,11,60),(0xa60f7,12,12),(68024,14,62),(0x37eac,16,36),(0x6f97f,16,44),(8179,16,46),(0x2113f,16,56),(0x5635e,18,63),(0x393c4,18,65),(0x35a26,20,65),(75420,23,65),(0xeea78,24,35),(0x44d09,24,65),(60438,26,65),(27522,27,65),(0x8d1cc,31,65),(0x4ba8a,33,36),(0x205916,34,36),(84618,34,44),(0x8aa6e,34,46),(0xaaf9d,34,56),(99534,34,60),(0xbd5f7,35,64),(6177,36,39),(0xd17b8,36,50),(0x1a92b9,36,51),(77832,36,63),(11708,39,63),(0xa6b68,44,58),(0xc505e,45,62),(0x21eca,46,58),(0xcf0b2,46,63),(0x2162d,46,65),(0x76310,47,59),(21203,48,65),(0x1cefee,51,62),(0x13068e,51,65),(0x25175,52,52),(39378,58,58),(91903,59,62),(0x138cab,60,62),(0x175d2a,60,65),(21652,61,61),(83707,62,62),(0x791f9,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2010,![7,-2,-40,0,-14,21,-6,-4,1,-1,27,0,-20]),(386,![11,3,-20,0,40,-15,-15,1,-16,-14,17,0,26]),(2386,![15,26,17,0,-27,-40,12,-1,-7,-10,39,0,-6])]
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
theorem conclusion : AffineWireTree.Solves t16359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16359

namespace W113Vega13.C00.N16362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7205b83,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x69baac,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013e0134012c020308]⟩,⟨2,0x17517ce,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013e020404]⟩,⟨2,0xc6f0ab9,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013e01340132020b08]⟩,⟨2,0x713ba3,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013e01390134020b08]⟩,⟨2,0x51ae2f4,0x1001010210001,[.raw 2 0x1f77dfd 14 0x14002013e013a012d020302010a]⟩,⟨2,0x580c29d,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013f0203020106]⟩,⟨2,0x688ecd7,0x1001010121100,[.raw 2 0x1f7775f 10 0x13f020304012f020104]⟩,⟨2,0xbf2a05,0x1001010101112,[.raw 2 0x1f77757 12 0x13e0134012e020308012f02]⟩,⟨2,0x368f33e,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,0x1a27e61,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13a0201300224020b020308]⟩,⟨2,0x5ea4b23,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13a02013e0134012d020308]⟩,⟨2,0x1a84cad,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13e013a013406012d020304]⟩,⟨2,0x7e82cc,0x110121001011,[.raw 2 0x35ddf75 12 0x1370224020b020308013f02]⟩,⟨2,0xdaadd4,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013f020304]⟩,⟨2,0xa9a61c,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13e0134012d06013a020304]⟩,⟨2,0x24ccc76,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1a3e2,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013e013a0134020308]⟩,⟨2,0x2e848b5,0x110101201110,[.raw 2 0x35ddf57 14 0x13e013a012d020302010a014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16362.length) := [(0x5513b,0,0),(0xaa09d,0,1),(0xa9c53,0,2),(0xaa3ee,0,3),(0xa9f18,0,4),(0xaa9c6,0,5),(0xaa1cc,0,6),(0xaa61e,0,7),(0xaa5af,0,8),(0xaa214,0,9),(0xaa5a2,0,10),(0xaa218,0,11),(0xa9c36,0,12),(0x552f0,1,1),(0xaa6af,1,2),(0xaa34b,1,3),(0xaa544,1,4),(0xaa1ed,1,5),(0xaa557,1,6),(0xaa2a6,1,7),(0xaa340,1,8),(0xaa58a,1,9),(0xaa0c7,1,10),(0xb8520673,1,11),(0xaa77d,1,12),(0x4ca5d7,1,29),(0x36fc52f,1,31),(0x660ca41c,1,36),(0x26d9d96,1,39),(0x173ec0c9,1,44),(0x644d1b4e,1,49),(0x55449,2,2),(0xaa37c,2,3),(0xaa437,2,4),(0xaa0e8,2,5),(0xaa815,2,6),(0xaa421,2,7),(0xaa2ef,2,8),(0xaa713,2,9),(0xa9fe3,2,10),(0xaa375,2,11),(0xaa97d,2,12),(0x551c0,3,3),(0xaa364,3,4),(0xaa395,3,5),(0xaa328,3,6),(0xaa454,3,7),(0xaa2f3,3,8),(0xaa38f,3,9),(0xaa337,3,10),(0x748bf7df,3,11),(0xaa3b8,3,12),(0x33ab8efb,3,16),(0x2ea8c2df,3,33),(0x17e1e2a5a,3,35),(0x3ec5d346,3,36),(0x279ac16b,3,52),(0x4737a3b1,3,57),(0x6052f16d,3,63),(0x550d8,4,4),(0xaa316,4,5),(0xaa5de,4,6),(0xaa388,4,7),(0xaa437,4,8),(0xaa572,4,9),(0xaa3ca,4,10),(0xaa262,4,11),(0xaa45c,4,12),(0x5514b,5,5),(0xaa03e,5,6),(0xaa37b,5,7),(0xaa2ab,5,8),(0xaa17f,5,9),(0xaa6e6,5,10),(0xaa4ba,5,11),(0xaa270,5,12),(0x5531b,6,6),(0xaa0fc,6,7),(0xaa271,6,8),(0xaa4f6,6,9),(0xaa24c,6,10),(0xaa438,6,11),(0xaa67e,6,12),(0x5538d,7,7),(0xaa138,7,8),(0xaa312,7,9),(0xaa1d8,7,10),(0xaa590,7,11),(0xaa662,7,12),(0x552be,8,8),(0xaa1f2,8,9),(0xaa539,8,10),(0xaa131,8,11),(0xaa1f9,8,12),(0x552bc,9,9),(0xaa0f4,9,10),(0xaa50c,9,11),(0xaa7de,9,12),(0x55267,10,10),(0xaa288,10,11),(0xa9ce2,10,12),(0x552ec,11,11),(0xaa35a,11,12),(0x2c2c755e,11,56),(0x310a557e,11,59),(0x5a2241d0,11,62),(0x555c5,12,12),(0x23a07be,13,46),(0xd51bc97,16,46),(0xf293782,16,56),(0x3df1a88,18,35),(0x1b38908,18,57),(0x3043586,18,59),(0x206b6e6d,24,35),(0x280dc5f,31,35),(0xa021f50,33,52),(0x134fced8,34,36),(0xa2412ecf,35,36),(0x738074,35,39),(0x38c83eba,35,49),(0xd329f8af,35,51),(0x107e9dca,35,53),(0x816d60d,35,60),(0x194deeb4,35,62),(0xf052021e,36,50),(0x104c1c4f,36,53),(0x4875f092,36,57),(0xfc6baad4,36,62),(0x5827d0,39,50),(0x8f4593,39,56),(0x23a7c42,39,62),(0x2e6962,44,62),(0x4d753d1,45,62),(0x6921a5,46,52),(0xf95e0e3,46,57),(0xcf4b029,46,59),(0x36dbda8,46,61),(0x23c0dfae,46,63),(0x270c84fa,49,62),(0x1d4ec5ca,51,52),(0x9f9a838,52,59),(0x1f8151dd,52,62),(0x158ff818,55,59),(0x126ac9ec,57,60),(0x41e6d4ae,57,62),(0x762254,58,58),(0x3668ca4,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x34a9c,![19,-4,-40,0,-11,18,-18,3,3,-1,16,4,-13]),(15890,![40,-5,5,0,18,-26,-10,-14,-14,-7,14,19,22]),(0xe38ce2d,![0,1,1,0,-2,-3,1,0,0,-1,4,0,-2]),(0x22fd35b,![1,-1,-2,0,-2,2,-2,1,2,-1,1,-4,-2]),(0x8bf79,![31,-3,-12,5,-11,-25,-1,10,-19,-17,40,-11,34]),(0x1329c65,![0,0,2,1,0,1,-3,4,-1,0,-3,-1,3]),(0x1c8a1b,![1,1,20,6,-3,7,-26,40,-5,0,-33,-8,32]),(0x3e49f,![40,-29,-23,6,-21,12,-23,27,-25,-15,23,26,-30]),(0x4223f55,![2,2,1,1,0,-4,1,-1,-2,0,3,2,2]),(0x151253,![21,21,8,7,-1,-40,12,-11,-15,0,26,23,24]),(0x2f5d2,![22,-6,40,0,32,0,-17,-3,1,-19,-37,-7,1]),(0x68c3c,![40,-5,17,0,-30,-21,-30,26,-29,-1,28,2,4]),(50366,![17,-18,-20,-3,-3,15,-17,-8,25,-25,14,-26,-40]),(0x8eb2b,![12,40,-8,0,7,-24,15,12,3,-3,-5,-12,-17])]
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
theorem conclusion : AffineWireTree.Solves t16362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16362

namespace W113Vega13.C00.N16363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x1afa146e60392dbc95316a,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013e01340132020b08]⟩,⟨2,0x1bd9dd74e854e3081f17ee,0x1020110101100,[.raw 2 0x1fd775f 12 0x13e0139012b060132020b04]⟩,⟨2,0x14b3dbd37e761e9865cae2,0x110102001110,[.raw 2 0x35dff57 32 0x140020f3f1e3e503c283b0f3928385534372c06281e233a190a11040f028e1b]⟩,⟨2,0x201f005b70f59546f2cbaa,0x110101001210,[.raw 2 0x35ddf77 18 0x140023c3f3c3c552f012a01262c1a01910d]⟩,⟨2,0x17fb8b6493f57b3b74da4,0x110101001120,[.raw 2 0x35ddf5f 8 0x140020134022204]⟩,⟨2,0x13c6c5f8756d92ef3d210,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204014002]⟩,⟨2,0xfed07c4aed9eb468ac64c,0x1001010110201,[.raw 2 0x1f775fd 18 0x3c3f3c3c552f012a01262c1a01910d014002]⟩,⟨2,0x1645ff095fdccc6ecd19c4,0x20101010001,[.raw 2 0x3fdddfd 27 0x13d020a3f0a3b0a320a3001270a230a22041a08103c0b14032317]⟩,⟨2,0xbd960c852867eaafdd9e2,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013f0203020106]⟩,⟨2,0xc319f7c0c6c8a8bd6c98a,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e0134012e020308]⟩,⟨2,0x950d3a0924129535862e6,0x1021010110001,[.raw 2 0x1f775fd 27 0x193f193d053c0a3b053001283c220219061604100a0d3717014002]⟩,⟨2,0x70b9835774ff1d0e9b1be,0x110101000211,[.raw 2 0x35ddff5 16 0x140013e0134012f012e0a013f020304]⟩,⟨2,0x19b203da4d3e764d5be0c,0x10101000211,[.raw 2 0x3dddff5 16 0x140013c0132022408013f020b020306]⟩,⟨2,0x1065ceddc7054028da828c,0x120110101100,[.raw 2 0x37d775f 14 0x136020b020306013e0134013206]⟩,⟨2,0x192e4a3648d0fd2d571140,0x1000110121100,[.raw 2 0x1fd775f 12 0x13e01390134060132020b04]⟩,⟨2,0x3a17af3c47a1dfec1c076,0x1001010120100,[.raw 2 0x1f777df 10 0x13f02012f0203020106]⟩,⟨2,0x866688358d2f792de5d9c,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x79a15e5595efa9ae4ad76,0x110100121100,[.raw 2 0x35df75f 12 0x13e01390132020b08013402]⟩,⟨2,0xaa8ce7e445e5db5ad976,0x110120101100,[.raw 2 0x35df75f 10 0x136020b020306013402]⟩,⟨2,0x952638fa6c41d77d55bca,0x1021010101110,[.raw 2 0x1f77757 14 0x13f013e0137020302010a012f02]⟩,⟨2,0xb0d6cb8aa689bf1bc20b2,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x39518e388fe469ce2c690,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0xbfe21f5cc68afa8e02872,0x111001020011,[.raw 2 0x357dff5 12 0x132020b04013e0139013406]⟩,⟨2,0x1442e988b3dc44c5569b24,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013e020404]⟩,⟨2,0x1e208ab05a348b09db29c,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013e01390132020b08]⟩,⟨2,0x1cdc4b3145f6b335cd71e,0x101102110000,[.raw 2 0x375f5ff 12 0x13102013e01380134020308]⟩,⟨2,0x7ddd23051b33603e1db3e,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0xa13dc150364a641c42ab8,0x10210000111,[.raw 2 0x3df7fd5 14 0x133022404013e01340131020308]⟩,⟨2,0x50cf37239a5df73932808,0x10012000111,[.raw 2 0x3df7fd5 12 0x13802013e01340131020308]⟩,⟨2,0xa61ca9a9a82f5793b9c6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013e013a0134020308]⟩,⟨2,0x6218f7e8b7440c62ac0e,0x1001010100211,[.raw 2 0x1f777f5 16 0x13e0134012e060140013f012f020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16363.length) := [(0x1aa131b6af7d51fa620e16,3,38),(0x890e1468638682b4f09aa,3,40),(0x12d0c147cff4609b6bc568,11,33),(0x4183d72e7c7b53b851a1ac,13,52),(0x2d3887639d31c97b5dd6f8,15,60),(0xe8fe673c8772bbe5a39c,16,16),(0x957007410b5aaa3a5e0680,16,35),(0x6a64e1763e8625865bfa,16,39),(0xdfabd389ee863a60c5b86,16,45),(0x737b9dddc226afbe1a9fca,16,56),(0x97f47efbd473322b09d06,16,62),(0x29cb58923806b608b2df9a,17,64),(0xf92d6567c8050762fcbe,18,50),(0x121f38172e237600ace638,18,63),(0x9c2837706d4a8c19b0db4,19,44),(0xfc449f3e92f8a7a250434,19,52),(0x42b8065fbdee78b46899b4,20,60),(0x292c3259daead15d5f5b4c,23,35),(0x2d73328c01884c9d8a9d00,23,62),(0x52725574ae7c87a3ab6fdc,24,35),(0x21909f8ad36273ff3fab6c,24,57),(0x7f093ec25c2ff4f5c4d74a,24,62),(0x2f102656754ca3cb95592e,25,60),(0x11542721a495030d884634,26,26),(0x20a13a077507200034633c,26,57),(0x50e4348483ebac7f190fd0,26,60),(0xf5da93dde837909f9637c,29,33),(0xbe8b5bc76c83b33ec25c,29,47),(0x3ec6b2d5eca7d8f24b6534,29,59),(0x39c12aa67aafecf05575c,29,64),(0xe8ddea3ad8dd9121896e8,30,60),(0x675de0892606f39d5dcbe4,31,35),(0x1d1ed6b4272c9d5a677624,31,51),(0x4c30d0eb73844f938561fa,31,59),(0x65a316d218416426a1c0e0,31,62),(0x18e70a42a764926b99fa13c,32,36),(0x1ad0e04b95605008758608,33,64),(0xdc0545cd63fc596370c42,34,40),(0xa1215c409c1ec183bd1ac,35,39),(0x16b0e25461dcda6b1d46,35,40),(0x40fb405df46aad2d73e0,35,42),(0x6057ad6d19854f08ce68a,36,38),(0x2fb54b6213a428de05285,38,46),(0x192b7ad1bb0685777a63c,38,60),(0x258b83b6fe9dfdb2f652,39,39),(0x48dc877573de66b11554f,39,58),(0x34a67b94513ceb0b67fed,39,62),(0x30f486828254780cd915b,39,64),(0x2115d9994e12cc3ec7e88,40,59),(0x411022fb4f8aa61ea7465,40,60),(0x5aecb9445dd2483c0933c,41,60),(0xaa995c4684b379c82043c,42,64),(0x65f4a89a784fdc49f72d9,43,61),(0x23a3e691439a6b4bf2d356,45,51),(0x452f02a3f58e99e20a6250,46,46),(0x8d901bb3103e28dec24b32,46,57),(0x1af30fb82cf1c9da5a2d85,48,61),(0x841e23c5d5069a134c5689,55,55),(0xd5bb6804f2ad1248174168,58,58),(0x2a6bb8c468e9412a5f57c8,59,61),(0x6a904682f558450055422,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16363

namespace W113Vega13.C00.N16364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x17de3f56c24ce57849d4da4,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x153e0992108e109b0ddc180,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x198bc88ccba5596985cbf8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1873c82cdbef1b9900e9e0,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b04013e0139012b06]⟩,⟨2,0x39ef0d36855a4507cfca38,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139020c04]⟩,⟨2,0xa027288b4e724897c44430,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x3705b6c121b6ca0ebdb40c,0x1001012010011,[.raw 2 0x1f77df5 28 0x134025a3f1e3e463c1e3b0f3905360a2d232c04271423302001b917]⟩,⟨2,0x5bd5afdbca88a550a1018,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13402013e01390132020b08]⟩,⟨2,0x99c10135676d4bb0bfe3d4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0x4f67f26fe792d35714b70,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1a795574aa95793b5486f8,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,0x2098df3313b1d422f299a20,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x5d4a51e8139fcf57cd9700,0x110201001011,[.raw 2 0x35fdf75 32 0x13f020a3c23365f353c34192e232c02290e1b3e180410140f060e080d01fa1b]⟩,⟨2,0x81e39e4cfb09f65b207c48,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x7716cf995f54b9fc46c398,0x1020110101100,[.raw 2 0x1fd775f 12 0x13e0139012b060132020b04]⟩,⟨2,0x154651ed39a2d562bb038cc,0x110101001012,[.raw 2 0x35ddf77 29 0x13f0201a53c053b233923351e323c2f232c0126321a0e0f1c0d01e617]⟩,⟨2,0xf7a07214663a3c8c957b4c,0x1000110121100,[.raw 2 0x1fd775f 10 0x139020c040132020b04]⟩,⟨2,0x120bed0c978974fdbca820,0x120111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xa202e66259159abb36b144,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x86b2d1ce3a130d7ee2efdc,0x1001010210011,[.raw 2 0x1f77df5 30 0x1340222045a3f1e3e463c1e3b0f3905360a2d232c04271423302001b917]⟩,⟨2,0xa9a6c2677813d3d6f67a50,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x1131cd23c57df0ace667a0,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x1a4d11bbc4f7491d36c884,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013a02]⟩,⟨2,0x6d899cbede01af6edc67e4,0x110101201100,[.raw 2 0x35ddf5f 30 0x5a3f1e3e463c1e3b0f3905360a2d232c04271423302001b9170134022204]⟩,⟨2,0xa795fc1fbfadd5db9b51c4,0x1001010110102,[.raw 2 0x1f775df 29 0x1a53c053b233923351e323c2f232c0126321a0e0f1c0d01e617013f02]⟩,⟨2,0x2e85d1669e974eae8c6638,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0xff165439a402068187e598,0x110100121100,[.raw 2 0x35df75f 12 0x13e01390132020b08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16364.length) := [(0x1a0b78ed5fbd8fb05ca3f8,12,33),(0x5f0d1f8802bdf4e77ec880,13,60),(0x641c550ca3db296b4355a8,14,44),(0x15c504b2f452f6eeda6ee30,14,45),(0x21dcdb5ed5192e445d4aa50,15,60),(0x114ecf8759aca0be06ee364,15,63),(0x107a62ef4d106e5f092d094,16,56),(0x1baaed74dd9c23f9e41c33c,16,60),(0x27121582cd1c17a6e70ee8,17,17),(0x28b18fb39365b4eb86f9758,17,44),(0x2f21fd538a3e6c21d75aa8,17,53),(0xc7b6b0b31abe653b298770,17,62),(0x10a84a6212b541f54034dd8,19,44),(0x3e77c5ee1b67d3d2d06e910,19,52),(0x19b42d0a013491c066dfab4,20,63),(0xd7d419ffd45dbbf015f78,21,44),(0x151454828c071457cb532d0,23,35),(0x195effe17d5293364dc39c,24,62),(0xf1fba3b2c88dfb628e7058,25,35),(0x12a184b20b2ec9317b76274,25,50),(0x25641b61022067ea5bb33c8,25,62),(0x2bfdb792204ca4f7f5c6ec,26,26),(0x43d779c088da153fe4c0408,26,35),(0x9752780e0a8d8f8f1c7b0,26,44),(0x341d783bd17e29bc41211c,26,52),(0x2584dcf10b74dcb971b8754,26,60),(0x476eb6a6b641cdbd4fb7a8,28,63),(0x3ff82a9fc84dfed3232388,29,45),(0x9055eac3fc8eb02cc0bbb30,29,63),(0x14c9915a476d2768b500028,30,62),(0x8307632c5d17b6c4185df8,30,63),(0x6faecb2c48df6b8105e5c4c,31,62),(0x1cac1b213a639670a5c04,32,44),(0x2a1e6f9efe59d759c39990,32,56),(0x45d5327cef597da2f9c80c8,32,63),(0x613674e1dbd71b06a2d6a0,33,44),(0xae08ebc5173921329731e4,33,52),(0x398ed728044d22a26fe18,33,60),(0x14318c660d60bbcde39406c,33,63),(0xe1788cea26189601e50518,35,42),(0x58e9f6fec535bf0d3a075a,38,62),(0x673cfe739b7169620029aa,38,63),(0x3a6399ff7bedb02c8845,39,39),(0x39ef80e08370ddc2af39fc,39,50),(0x51b88fd3ebd5bc7016344a,39,51),(0x185fbec71d21993e4dc22c,39,53),(0x335e3f720eb215f530d480,39,56),(0x47d12f5916b329e2a8cd8,39,58),(0x98a954a1b5189a8f442e8,39,59),(0x2cb1b3b2ec47f505baae50,39,62),(0x3b9b854ddfc67f794ab944,40,51),(0x12c4a076a608abceebd998,41,56),(0x46ad0142b9f3e350ad6a66,41,63),(0xd859b2414616da65b4bf21c,44,53),(0x442a3c76b8151a948e191fa,45,45),(0x95cd1381493b7c475b1f75c,45,51),(0x2da7f89171bf1d1b9353488,46,57),(0xb53b196b8139beb8c811d3,47,47),(0x167ca6ffc488bf192986bc2,50,52),(0x234af95edd90ac3002420fa,50,56),(0x85c2b04920f4863fc0da2e0,50,60),(0x5c771c3bd4c8792a5e71ca8,54,54),(0x3e0f2aa7dd12f20b2dcf12c,57,57),(0x70244692de4cfedc9fff85c,58,58),(0x3fd756a1b0c9306b5fe2e76,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t16364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16364

namespace W113Vega13.C00.N16369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x60cb0398949e7dd4a,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013e013d012c020308]⟩,⟨2,0x28409591d2d1e8d1a4,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x89856c3da6e7bb79a,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x16be5426aea4155876,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13e013d013a020308012d02]⟩,⟨2,0x3045f4142428f537ae,0x120101010001,[.raw 2 0x37dddfd 30 0x12f023c3e053c373b1e351e3305273c22181a04160810020f0c0d019b19]⟩,⟨2,0x2243972080af2b0f7c,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e013d012e020308]⟩,⟨2,0x8963ca0130b81f012,0x10012001111,[.raw 2 0x3df7f55 12 0x138020304013e013d013106]⟩,⟨2,0x3a561f4b89627fac6,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013e013d013a06]⟩,⟨2,0x99690badb7cb3c33c,0x10012000111,[.raw 2 0x3df7fd5 12 0x13802013e013d0131020308]⟩,⟨2,0xc7798f653e93c8994,0x10011000211,[.raw 2 0x3df5ff5 10 0x138020135020b020306]⟩,⟨2,0x1447db72bf6aa43292,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x9eaa5217245f76a8a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x344f055c3c0eddf07e,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013e013d0132020b08]⟩,⟨2,0x151d0bda6b928be64c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13e013d0139060137020b04]⟩,⟨2,0x774e4cc6aa6121ea8,0x1020110101100,[.raw 2 0x1fd775f 14 0x13e013d01360203080132020b04]⟩,⟨2,0xeb9a508e9bb58334,0x110201001011,[.raw 2 0x35fdf75 32 0x14002053d2336553537341e2e1e2c02290a1b3a180210140f0a0e040d01e61b]⟩,⟨2,0xe57a74977ea8321f2,0x110101001012,[.raw 2 0x35ddf77 12 0x14002013d01390130022308]⟩,⟨2,0x759f50466f115f45c,0x1001010110102,[.raw 2 0x1f775df 12 0x13d01390130022308014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16369.length) := [(0x8cd61a65acbc73eed8,11,14),(0x8257ccac6cd027e51c,11,26),(0x3f379209469caf26f8,11,33),(0x275cb202b47e6c8e4e,13,61),(0x2e55713d75f9a1d924,14,35),(0x71934ed4c547cc918,14,62),(0x3d8a6970388801d3f0,17,44),(0x2a6391c5c14b215920,17,62),(0x1da6d8955eb8243a62,21,64),(0x89aa1bdda8cf4d60c0,23,35),(0x2fd44c1783916e8a8a,23,62),(0x128250bdcf8d32678e,24,44),(0x573dc919d5469063dc,25,35),(0x12bdc11b348a2d86fe,25,62),(0x45ab42bdc5a19a640,26,26),(0x2c53485bae0c7e67f0,26,35),(0xb099b993cfa4c2d92,26,62),(0x42119651f17f836042,29,64),(0xbc76381fa07d1a1e9c,31,35),(0x316d1db4b9cc4a3e4e,31,62),(0x9d68e35235e2955eda,32,64),(0x585947c8559a2252c0,33,36),(0x5e39355f4cd24c28e,33,45),(0x5bed093b297c02bcc2,33,52),(0x44c1e0d5e71cbc2f26,33,57),(0x200f54e668578966c2,33,61),(0x53834fdb9af146652,33,63),(0x3447fa333cfcf8eab6,33,64),(0x2b03c7fcaf1bef3464a,34,57),(0x6c881729b5f9f5f60,35,40),(0x151ed365d8cc2cdd6c,35,42),(0x15b195dea2cb030d316,36,47),(0x378fa5063a21ce52ac,36,50),(0x3239349c07b4d35bec,36,59),(0x625d2a05632749e160,36,60),(0x6d70ed593c7897a02,38,64),(0xb0458968a2ec2cc0,39,44),(0xbb4a793869e268529,39,51),(0x12445ac10ebc7ff575,39,53),(0x1b693b51f2ba60e78,39,60),(0x82bd7a9969e0809e6,39,62),(0x153dff3594759d427a,39,64),(0x433283ea633703fbb,40,51),(0x71db909f9e0442769,41,64),(0x287685c8b135a535f1,44,44),(0x29fa00c77c12d1d51a,44,46),(0x12a39a63efe9585aaab,44,53),(0x62b9b272ac5bbe08b8,44,60),(0x996cf07d9c4d7ce4ea,45,45),(0x59bfb7e5812d40f,45,47),(0x232346e1338f60a2c6,45,48),(0x12a7ee2ce6bdc9c0ef2,45,51),(0x4d3f88d354c38976ae,46,60),(0x97b1f096708eb9ba16,47,52),(0x26c1f4d1561280e7e9,47,56),(0x88dd46680714bd8e6,47,57),(0x1ec3788b626ef8abdb,48,52),(0x1a6417a3d72491b6e6,50,52),(0xa9a1b6a26fd1ba9088,50,56),(0x681a5640ca211d6edd,50,61),(0x2f29cbc358039cf34,50,64),(0xf1222e7529c838753,51,52),(0x384628460c94bdc0f8,51,56),(0xbb1b01bd214d564c72,52,53),(0x7c7b0a844f5b996b06,54,54),(0x3434afe13f546ebf49,56,59),(0x187ed283eaee4bec97,56,62),(0x652846092081c03adb,57,60),(0x1f918a01a7034e64c0,58,58),(0xef06ce246f961750e,59,63),(0xdb5d551fbbd4c4e0d5,60,61),(0x13345ee27e17a38d83,60,63),(0x5bd3971ac40e58da00,62,62),(0x25a4e49231eeed8cce,62,63)]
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
theorem conclusion : AffineWireTree.Solves t16369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16369

namespace W113Vega13.C00.N16370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,84053,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,65642,0x11012000011,[.raw 2 0x3d77ff5 12 0x13702013e013d012c020308]⟩,⟨2,74200,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13a02013e013d012d020308]⟩,⟨2,86312,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,83254,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013e013d013a06]⟩,⟨2,0x24b73,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201400203020106]⟩,⟨2,22636,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040140020304]⟩,⟨2,23198,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013e013d012e020308]⟩,⟨2,408,0x110101000211,[.raw 2 0x35ddff5 12 0x13f0133012c060140020304]⟩,⟨2,26186,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,65463,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x2a407,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013e013d0132020b08]⟩,⟨2,18299,0x10110201100,[.raw 2 0x3dd7f5f 12 0x136020304013d0223020106]⟩,⟨2,12671,0x1112010001111,[.raw 2 0x15f7f55 10 0x130020b020306013a02]⟩,⟨2,86534,0x1001010111200,[.raw 2 0x1f7757f 12 0x140020304013f0133012c06]⟩,⟨2,27693,0x1001010121110,[.raw 2 0x1f77757 10 0x1400203020106012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16370.length) := [(159,0,0),(2731,0,1),(3056,0,2),(2078,0,3),(1375,0,4),(2063,0,5),(2348,0,6),(1286,0,7),(2769,0,8),(1542,0,9),(1222,0,10),(1792,0,11),(1847,0,12),(191,1,1),(1319,1,2),(2617,1,3),(1960,1,4),(2100,1,5),(671,1,6),(2265,1,7),(1998,1,8),(1171,1,9),(2851,1,10),(2323,1,11),(1114,1,12),(219,2,2),(1930,2,3),(1899,2,4),(1593,2,5),(1490,2,6),(2060,2,7),(863,2,8),(2736,2,9),(2808,2,10),(1220,2,11),(1559,2,12),(477,3,3),(1111,3,4),(693,3,5),(1891,3,6),(2580,3,7),(850,3,8),(2622,3,9),(2921,3,10),(1619,3,11),(1599,3,12),(0x2bc69,3,26),(0x31b9d4,3,35),(0x107b45,3,60),(0x366e5e,3,62),(778,4,4),(2254,4,5),(1899,4,6),(1653,4,7),(2584,4,8),(1235,4,9),(2003,4,10),(1397,4,11),(1686,4,12),(980,5,5),(2355,5,6),(1839,5,7),(1911,5,8),(1674,5,9),(1259,5,10),(1808,5,11),(2574,5,12),(440,6,6),(2146,6,7),(2426,6,8),(807,6,9),(2558,6,10),(2021,6,11),(1281,6,12),(742,7,7),(1741,7,8),(2478,7,9),(1664,7,10),(1612,7,11),(1759,7,12),(660,8,8),(2225,8,9),(1155,8,10),(1535,8,11),(2780,8,12),(554,9,9),(2980,9,10),(2530,9,11),(771,9,12),(417,10,10),(2297,10,11),(2349,10,12),(413,11,11),(1617,11,12),(0x10b7c5,11,26),(0x4072e9,11,35),(4961,11,45),(0x49c57,11,51),(24114,11,52),(0x1ad395,11,56),(0x169308,11,63),(654,12,12),(0x208d48,12,63),(0x450d9,26,52),(78728,26,57),(0x2e4e5,26,61),(19122,33,36),(0x20225,33,57),(0x32cc9c,34,35),(0x44ef0b,34,36),(45997,34,39),(0xda164,34,61),(0xed649,35,46),(0x272785,35,51),(0x7f342,35,54),(0x842e1,35,55),(0x269554,35,57),(0xfe3e2,35,59),(0x1f1e27,35,61),(0x91fb2,36,46),(0x11a6fa,36,51),(0x15df67,36,59),(0xb6652,36,62),(996,38,63),(37632,39,46),(22716,39,47),(8520,39,51),(4707,39,60),(10736,39,63),(0x29920,44,44),(81843,44,60),(0x76c5e,44,63),(0xd9879,45,51),(0x7133f,45,59),(0x9d975,45,62),(0x15dec3,45,63),(0x53011,46,57),(56111,46,62),(63468,47,55),(0x5be09,47,56),(0x28096,47,59),(0x581dd,47,61),(0x43cfe,47,63),(0xd7a89,51,52),(0x3aef9,51,57),(28879,51,62),(0x63af2,52,59),(0x32af1,52,62),(0x3d422,54,60),(0x60660,54,63),(0x4c5bc,56,59),(0x2bf9d,56,60),(0x66c9d,56,62),(75478,57,62),(0x577c7,58,60),(0x5b728,59,61),(0x63ce3,59,63),(0xeb4e6,60,61),(0xa1523,60,63),(0x1de9d,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(224,![39,-40,-9,18,7,-14,-35,29,-19,-7,33,27,-17]),(918,![27,0,-40,6,17,1,12,-11,-28,36,-11,-20,16]),(1225,![4,-20,-28,-10,-19,18,-22,-4,18,-17,40,-31,-30]),(19449,![2,-1,2,4,-1,-4,-3,3,-4,2,4,2,-2]),(728,![15,-11,15,40,-13,-35,-26,29,-35,23,38,24,-25]),(1320,![13,15,-10,-40,-5,-18,8,12,-18,10,11,-9,8])]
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
theorem conclusion : AffineWireTree.Solves t16370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16370

namespace W113Vega13.C00.N16371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ed67,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,7211,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,58971,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,43163,0x1001010121110,[.raw 2 0x1f77757 19 0x13f013e01350134020b04030201020f012f02]⟩,⟨2,33766,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02053f0a3e053c0a3b0535053001270a22041a04160210020d2319]⟩,⟨2,0x263a9,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02013f013e01350134020b04030201020f]⟩,⟨2,66465,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,77310,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,61796,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,80824,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,7972,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,12987,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩,⟨2,0x1d92a,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013d013c0130022308]⟩,⟨2,11546,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,32307,0x10110201100,[.raw 2 0x3dd7f5f 12 0x136020304013d0223020106]⟩,⟨2,8663,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,27458,0x10110201110,[.raw 2 0x3dd7f57 31 0x53e0a3c053b053a053905360a2e0a24021f0216021404101919013d022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16371.length) := [(744,0,0),(1928,0,1),(2967,0,2),(3467,0,3),(2306,0,4),(4753,0,5),(1369,0,6),(2707,0,7),(3577,0,8),(2646,0,9),(3834,0,10),(1746,0,11),(2458,0,12),(1701,1,1),(2719,1,2),(1689,1,3),(3082,1,4),(3433,1,5),(3439,1,6),(2271,1,7),(3319,1,8),(3570,1,9),(2376,1,10),(2564,1,11),(2910,1,12),(0x6365d,1,63),(1336,2,2),(1690,2,3),(3329,2,4),(3041,2,5),(4100,2,6),(1886,2,7),(3431,2,8),(3443,2,9),(2227,2,10),(3263,2,11),(1889,2,12),(1091,3,3),(3781,3,4),(3736,3,5),(3842,3,6),(1527,3,7),(3079,3,8),(4092,3,9),(2179,3,10),(2009,3,11),(1790,3,12),(31569,3,33),(0x29ef80,3,35),(0x199d59,3,62),(0x2ca753,3,63),(1442,4,4),(3050,4,5),(2611,4,6),(3137,4,7),(2730,4,8),(3338,4,9),(2900,4,10),(1716,4,11),(3882,4,12),(540,5,5),(3686,5,6),(3701,5,7),(2018,5,8),(2836,5,9),(3341,5,10),(3341,5,11),(3512,5,12),(1354,6,6),(2782,6,7),(3698,6,8),(2471,6,9),(2395,6,10),(2492,6,11),(3661,6,12),(1155,7,7),(2995,7,8),(3767,7,9),(3235,7,10),(2390,7,11),(2031,7,12),(1538,8,8),(2378,8,9),(3083,8,10),(3814,8,11),(2684,8,12),(1640,9,9),(2218,9,10),(2372,9,11),(4744,9,12),(1731,10,10),(4740,10,11),(1782,10,12),(1463,11,11),(1183,11,12),(0x43bbd,11,33),(0x1abed7,11,34),(0x2c667,11,36),(0xa0dfc,11,51),(0x137afe,11,59),(0x5eaae,11,62),(1744,12,12),(0xd2639,24,35),(49318,26,45),(28062,26,52),(4789,26,56),(34364,26,63),(0x51a3e,31,62),(0x52c1e,33,36),(12366,33,39),(0x2b0ae,33,52),(7002,33,57),(0x305260,34,36),(32201,34,39),(0xb7960,34,44),(0x35c10,34,45),(0x4f128,34,63),(0x5cdd6,35,46),(0x1aef9a,35,51),(0xc4246,35,55),(19373,35,57),(0x22a660,35,61),(0xbb1d8,35,63),(0xb37f3,36,47),(0x51e99,36,51),(0x173ca3,36,53),(0x10f301,36,59),(0xae22a,36,60),(0x32534,36,62),(0xea77d,36,63),(0x1b3eb,44,46),(0x2228a,44,59),(0x85e0f,45,51),(55823,45,59),(0x7271f,46,62),(0x9a453,46,63),(9204,47,47),(0x762de,47,59),(8070,47,61),(45253,50,52),(0x315fb,50,61),(0x36fc1,50,63),(0x82213,51,52),(0x63bb8,52,53),(49365,52,61),(0x3222f,55,62),(0xf605b,56,60),(0x1eced,56,61),(4212,57,60),(0x7203b,57,62),(37548,58,60),(0x1e26f,59,60),(30738,60,60),(0xfd84b,60,61),(92258,61,62),(0x4cd95,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(929,![40,20,14,31,16,-35,7,33,-21,-10,-24,39,36]),(52663,![2,-2,-1,-1,-1,-1,-2,2,-1,-1,4,1,-2]),(70,![23,-18,-11,-6,-10,-11,-23,17,-12,-7,40,15,-22]),(706,![21,-34,3,40,8,13,3,-13,8,-9,-11,-11,-14]),(521,![37,-12,-40,-37,28,-9,29,-16,-15,33,-21,0,-12]),(1464,![10,-11,-40,-11,-9,24,-11,-7,-1,-7,26,-20,-11]),(1425,![0,6,1,-40,-2,-9,11,-3,13,-6,-4,-6,13]),(3475,![21,7,3,3,-12,-40,7,12,-17,1,34,-6,-1]),(477,![23,-3,-27,1,32,-5,4,7,-30,40,-29,-28,35])]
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
theorem conclusion : AffineWireTree.Solves t16371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16371

namespace W113Vega13.C00.N16374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1bb866080f9b9230c4,0x110201001011,[.raw 2 0x35fdf75 32 0x14002053d2336553537341e2e1e2c02290a1b3a180210140f0a0e040d01e61b]⟩,⟨2,0xb9b61d3994225bb002,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3836296e60397493dec,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x47dcd7134a95d481928,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0xa06a78f710ee884f6b2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x28cd9523b4ee9468804,0x110101001012,[.raw 2 0x35ddf77 12 0x14002013d01390130022308]⟩,⟨2,0x1e4b2390400e770c18e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x82ab66a8fa1b7efebc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x1798a46dfd8ccb0bea8,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0x58fd93be03cffd085e,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,0x2190696befc23bdb1c2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x696bd81be47c1ca5e8,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,0x926aa0e6883ce1210,0x1102101111000,[.raw 2 0x17dd57f 10 0x131020c020306013302]⟩,⟨2,0x2d9baec4f52b227afc0,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x88d3bf475c214dc584,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x4e290f34ad8cfa698fa,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0x1ab46de6375985dd668,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x944efe3a5612f79f0,0x110120101100,[.raw 2 0x35df75f 10 0x136020b020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16374.length) := [(0xf8845c5ce9337075a8,11,11),(0x7c9d5662c94943ab3c8,11,14),(0x3f0d0f9fed6796bb30,11,26),(0x34046e0c877d0f228bfe,11,45),(0x90143b0233150bee22,12,42),(0x803a30b627a5befe0c4,14,35),(0xd0dbf57fb57bda4c90e,14,45),(0x56f70625a8e36afeae,15,64),(0x17b9ee2ecfdbedfcc394,16,36),(0x82004b85b6f3e52e368,18,35),(0x154dc6e0b42640ce6d8,20,64),(0x12bce08bbbfa0d0ba456,23,35),(0x8e3451f6af0bbe1238e,24,35),(0x7fc1396fe5d40c0338a,25,35),(0x525591f23e0fc706900,26,26),(0x93398eb392af985d7a2,26,35),(0x8f89616bcbfa02de518,26,44),(0x429c2a3b6894cff4eb4,26,45),(0xcf48ebb95e36420837e,29,64),(0x892a7e180e3b3286a54,31,35),(0x16d557773853cc659f9c,32,64),(0x51cd87690dc27dde3c0,33,44),(0x49e31e1b0fd488e2068,33,52),(0xadbfc80700717ce0d5a,33,64),(0xd458a6d8583e74d77a0,34,57),(0x1e533bd5177417b6aa74,34,63),(0x37572b57adb336da78d,35,39),(0x164926d7461e14b430f,35,42),(0x152eb07544a8042e3196,35,46),(0x53123f95e555d184ce56,36,47),(0x65fa077d5be3c7fdf84,36,50),(0xa8b972740fb1dd1cea2,36,54),(0x1f161db233c709aae656,36,59),(0x2163996e9201753fdc8,36,60),(0x14182ab4fb0d62b0db9,38,64),(0xcb5a32363e6ee5c578,39,47),(0xda979cfaf55bf1d1f4,39,51),(0x272cd63b010fcf10a46,39,53),(0xa572e6571092f8a6ee,39,56),(0x1014a90f9d70dd80d6d,39,60),(0x135f31bc34ffa9ad095,39,64),(0xcc2f2af98b270383d1,41,64),(0x287e1345714cda1fc7,42,64),(0xf4c95e51530f116065d,44,50),(0x39beac58b5346228c4d3,44,53),(0x19a0143350ffb446ef14,44,62),(0x230b815071f14f8a9172,46,47),(0xeb347c0a9391aac6374,46,51),(0x1d54f3a7e3f112faba5,46,53),(0x1c36b75e55a2937405c9,46,60),(0x1236e5c18775f8a19984,47,52),(0xab499edfdd3777d3851,47,57),(0xf4bba5d5454d8540cce,47,63),(0xecddc5c1b5de58ab7c2,48,52),(0x511df53f215d5f4ece7,48,56),(0x1c3ada600f27eab3ea09,50,56),(0xfdd0e096d8b35859954,50,61),(0x478b9f33a6b430f4ea8,50,63),(0x22ff932e08f675d6d3ac,51,63),(0x2485ad5a8fbd78f0fa1a,52,53),(0x79c82c956baba3181a5,52,59),(0x15d04ab91a3ac109e2aa,52,60),(0x1b9acce7a55d79d4bcc8,53,57),(0xd643b0505686a051afc,53,63),(0x3dd421a61a565ff27b1,53,64),(0xd69c27b5b8f004b0f8d,54,54),(0xae6d804c38981bf4473,54,64),(0x17b0f7c00f030fb3780,56,60),(0xfa2212dc38ddad4eaff,57,60),(0x8740016a15c2cc0b97d,59,61),(0x20121bc64049138dd500,60,62),(0x857be261da85b18c639,60,63),(0xa48edd035c5cad9534c,61,61),(0x11cb8671893190f7ab5,62,62)]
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
theorem conclusion : AffineWireTree.Solves t16374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16374

namespace W113Vega13.C00.N16375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2b30f,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x306ad,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201400203020106]⟩,⟨2,47565,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,21812,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,68680,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,18615,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,52678,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,2804,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13a020c0203060133020b04]⟩,⟨2,80947,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,61996,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,4560,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,8808,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,20374,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,5196,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,29959,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040140020304]⟩,⟨2,7584,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,10425,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,30415,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,99595,0x10110201100,[.raw 2 0x3dd7f5f 12 0x136020304013d0223020106]⟩,⟨2,52760,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16375.length) := [(4769,0,0),(9522,0,1),(9565,0,2),(9592,0,3),(9618,0,4),(9590,0,5),(9567,0,6),(9411,0,7),(9486,0,8),(9505,0,9),(9338,0,10),(9410,0,11),(9559,0,12),(4818,1,1),(9541,1,2),(9492,1,3),(9460,1,4),(9386,1,5),(9415,1,6),(9721,1,7),(9412,1,8),(9481,1,9),(9568,1,10),(9680,1,11),(9419,1,12),(0x104e5a,1,44),(4909,2,2),(9495,2,3),(9465,2,4),(9222,2,5),(9484,2,6),(9670,2,7),(9364,2,8),(9492,2,9),(9613,2,10),(9803,2,11),(9450,2,12),(4818,3,3),(9734,3,4),(9501,3,5),(9585,3,6),(9355,3,7),(9575,3,8),(9473,3,9),(9344,3,10),(0x1ca860,3,11),(9535,3,12),(0x4232c,3,64),(4906,4,4),(9701,4,5),(9639,4,6),(9245,4,7),(9621,4,8),(9453,4,9),(9168,4,10),(9248,4,11),(9641,4,12),(4867,5,5),(9590,5,6),(9222,5,7),(9645,5,8),(9528,5,9),(9366,5,10),(9194,5,11),(9588,5,12),(4806,6,6),(9308,6,7),(9602,6,8),(9490,6,9),(9399,6,10),(9333,6,11),(9602,6,12),(5009,7,7),(9336,7,8),(9534,7,9),(9731,7,10),(9953,7,11),(9282,7,12),(4808,8,8),(9474,8,9),(9482,8,10),(9342,8,11),(9556,8,12),(0xc3f27,8,60),(4760,9,9),(9547,9,10),(9527,9,11),(9522,9,12),(4941,10,10),(9790,10,11),(9411,10,12),(0x71e3d,11,11),(9403,11,12),(0x87ec6,11,26),(0x3cf7b,11,45),(0x108d45,11,46),(0x5e0d9,11,52),(4766,12,12),(10508,12,14),(14217,12,44),(0x25e78c,12,45),(0x104007,12,61),(0x5c980,16,36),(68304,16,47),(0x24120,18,60),(0x1a3cd,18,64),(78446,19,44),(0xd07ca,20,35),(0x44443,24,35),(0x42983,26,52),(83093,31,60),(0x2f080,33,60),(0x22e54,33,63),(0x2c8dd9,34,35),(0x1e6b0a,34,36),(0x38193,34,44),(73112,34,63),(0x22c03a,35,36),(0x178e8a,35,46),(0x2fd2c,35,48),(0x3ce9a,35,53),(0x1ac50b,35,59),(0x1236e5,35,61),(0x2fcd2e,35,62),(0x1f3053,36,47),(0x99ff1,36,48),(0xdd45d,36,51),(0x2b3dbe,36,53),(0x1529e8,36,54),(0x1b3e33,36,59),(0x20bdc0,36,60),(0x3fce6,36,64),(3440,39,44),(16074,39,47),(11192,39,64),(24043,42,60),(0x4ce22,43,60),(0x4f21a,44,46),(0x28da3,44,58),(0x41f2a,46,52),(0x6d2d6,46,64),(0x22290,47,56),(0x21040,47,60),(0x18a431,47,63),(0x68733,48,56),(20758,48,63),(0xbb6f0,51,56),(0x108cfa,51,63),(0x78a50,52,61),(0x1da4a,52,62),(0x105b9c,53,62),(0xb134e,56,60),(12633,59,60),(4044,60,61),(0xf5f98,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49720,![2,1,4,2,3,-2,1,0,-1,-1,-3,1,1]),(762,![20,9,40,25,28,-23,6,4,-13,-9,-30,14,6]),(398,![2,33,-37,6,17,11,-23,40,0,-3,-28,-5,-12]),(17299,![4,-4,-3,4,0,-2,0,2,-2,-3,4,-1,2]),(503,![11,-14,-19,12,28,25,17,-38,13,-2,-27,-40,13])]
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
theorem conclusion : AffineWireTree.Solves t16375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16375

namespace W113Vega13.C00.N16376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x828a47741d1d5d6,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x5ffe0acf0dc2e56,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x3e6542ebee76f44,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x7389146f56ff5a2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1de4c5ada830e28,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,0x4d8238a1d12c2aa,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02053f053c0f3b053405330f3001271e230a22021a041806102319]⟩,⟨2,0x5a647066e95f8a6,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x12aed5615a50d4a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x24045c7854e0772,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,0x2db5ce41a3a9d76,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x2e962afa4b46ffc,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x27f57b6eec3e118,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13f013d01370223080136020b020306]⟩,⟨2,0x519b502160168ce,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013d013c0130022308]⟩,⟨2,0x5ac6d7f2c3c069e,0x10110201100,[.raw 2 0x3dd7f5f 12 0x136020304013d0223020106]⟩,⟨2,0xab00a9ba25106c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16376.length) := [(0xa0a4339a20306b4,3,15),(0x9187b042556ec024,3,47),(0x43e98e4211ff104,3,63),(0x345bc1fbabaef814,11,26),(0x362c44396ebe6ec,13,61),(0x11b341c17c6a416a,13,62),(0x54313566914914e,14,45),(0x31c1e35ff2957ee,14,56),(0x9f108be3eb081a,14,62),(0x63e7c8399664d50,15,36),(0x35a86804e5a6f60,15,59),(0x9a0c3c057a5386,17,56),(0x56100316df87794,17,59),(0x1997567275de12b6,17,63),(0x372e0be8208f37b0,18,35),(0x8cad5e810e79c20,18,59),(0x99620851716c18,18,60),(0x1d4e43ab8f34924,18,62),(0x25327d49c5d5e2f4,18,63),(0xf23deff7bc0ae40,19,62),(0x4ef9d8c8b4b5ae84,20,35),(0x21a395c6220e54,23,35),(0x41f3abaa551e2c2,23,59),(0x7f4605012f467a8,24,35),(0x1f6b2675f671b0c,25,34),(0x3943c66869b5620,25,62),(0x1e62478c491cdad4,26,52),(0x23b627d7d550bbcc,29,36),(0x8baa290af82915a,31,59),(0x1fff00a26aa3396,31,60),(0xc172fe2e5355ff0,31,63),(0xaff90c9b86e3aee,32,62),(0x54c0832342bfae84,34,36),(0x7dc7e481752b9de8,34,57),(0x3053e310f51ba5fe,35,46),(0x70abc7803307a48,35,55),(0x2255695634c27bb0,35,62),(0x1ae74c60312e9b74,36,47),(0x30c97b4cbe13b70,36,50),(0x68ef177ff2587c94,36,54),(0x3bf1ce8f538afd2,36,57),(0x207c7592be422c10,36,59),(0x619a1d4042a30840,36,60),(0x11db881a074e8356,36,63),(0x58d7db98fa30b7,39,51),(0xbbe9c5469bc826,39,60),(0x10331b2fff050c7,39,62),(0xdf3ab59f073cb6,39,63),(0xb307d968d97c61,42,60),(0x52a89dc06d2d822,43,60),(0x77ef88e309e172b,44,51),(0x4a35c15e4765ed2,44,56),(0x2dea683a880e21b,44,59),(0x3d9f3e83317a3832,44,62),(0x9977cb1a4346dcc,44,63),(0x1c14bbe02930d0f9,45,45),(0x261e36df6b3fd0a2,45,62),(0x1000dd3cf173d18f,46,58),(0x152dc75c820d460,46,60),(0x111abdd8314b3a96,47,52),(0x1bb1d0c1f4a9953,47,61),(0x1f9d8cbfed61e9ea,51,56),(0x19f164b9ef947bcc,52,59),(0x19db36544ddfc646,52,63),(0x171d1e499ed71ce,53,56),(0xc1430edc081b92f,54,54),(0xdf90da4e13bec5b,55,60),(0x99c4ef7d1484596,56,56),(0x93026fb526e6772,56,59),(0x10d4139638187fa1,56,60),(0x298b32aa0459de14,56,63),(0x1548a104307ae16b,57,59),(0xdf098b220e14808,57,63),(0xf25f26ef56af343,58,58),(0x7fa475f0d9415aa,59,61),(0xa2c56de1f9d3eb7,60,63),(0x16e7d954e952cdce,63,63)]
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
theorem conclusion : AffineWireTree.Solves t16376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16376

namespace W113Vega13.C00.N16377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb435ef,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350203040137020b04]⟩,⟨2,0x2dd6b16,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0xa59a6d3,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x8426881,0x110101020001,[.raw 2 0x35ddffd 14 0x12f02013d01350134020b02030a]⟩,⟨2,0x4d6f70f,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02193d193b0f350a30022714220a1a02160610060d140c4117]⟩,⟨2,0x30b62e7,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩,⟨2,0x3a13d7,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013a02]⟩,⟨2,0xa0f2b2a,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0xce8a5,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x4d208d,0x10011000211,[.raw 2 0x3df5ff5 10 0x138020135020b020306]⟩,⟨2,0x371ecd1,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x20d6eb9,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x446695f,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,0xcc5748,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x268fc41,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x8cf23,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,0x192da0d,0x1010010201111,[.raw 2 0x1df7f55 10 0x13d020c020006013102]⟩,⟨2,0x3dbd530,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x74e0ad,0x1001010121110,[.raw 2 0x1f77757 14 0x13d01350134020b02030a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16377.length) := [(0x727ca,0,0),(0xe47fe,0,1),(0xe4558,0,2),(0xe4bef,0,3),(0xe4b81,0,4),(0xe499c,0,5),(0xe472d,0,6),(0xe4d7a,0,7),(0xe4943,0,8),(0xe4728,0,9),(0xe4d24,0,10),(0xe4a74,0,11),(0xe49c5,0,12),(0x7261b,1,1),(0xe4e22,1,2),(0xe47df,1,3),(0xe4901,1,4),(0xe46b4,1,5),(0xe4d3b,1,6),(0xe48ba,1,7),(0xe4abd,1,8),(0xe4af6,1,9),(0xe49d4,1,10),(0xe49c8,1,11),(0xe49d1,1,12),(0x728dd,2,2),(0xe49c1,2,3),(0xe48ed,2,4),(0xe45c8,2,5),(0xe4ee1,2,6),(0xe480c,2,7),(0xe4af4,2,8),(0xe4c39,2,9),(0xe471e,2,10),(0xe49b0,2,11),(0xe4adf,2,12),(0x72680,3,3),(0xe4cd2,3,4),(0xe48f7,3,5),(0xe4c10,3,6),(0xe48c3,3,7),(0xe4993,3,8),(0xe49d0,3,9),(0xe49bb,3,10),(0xe49df,3,11),(0xe4690,3,12),(0x12c4ee0,3,44),(0xb9750403,3,47),(0x725ed,4,4),(0xe4a25,4,5),(0xe49a4,4,6),(0xe4a99,4,7),(0xe4a0a,4,8),(0xe495f,4,9),(0xe497b,4,10),(0xe4a7d,4,11),(0xe499a,4,12),(0x7288c,5,5),(0xe47a9,5,6),(0xe47d8,5,7),(0xe4aaa,5,8),(0xe49e9,5,9),(0xe4aaa,5,10),(0xe4944,5,11),(0xe48a5,5,12),(0x72629,6,6),(0xe49c3,6,7),(0xe4a22,6,8),(0xe4bc1,6,9),(0xe4709,6,10),(0xe4ad1,6,11),(0xe4c38,6,12),(0x725e2,7,7),(0xe49f1,7,8),(0xe4834,7,9),(0xe4d1e,7,10),(0xe496a,7,11),(0xe486d,7,12),(0x724b0,8,8),(0xe4bc2,8,9),(0xe4897,8,10),(0xe4ad7,8,11),(0xe4a80,8,12),(0x72539,9,9),(0xe490a,9,10),(0xe49cc,9,11),(0xe4ab1,9,12),(0x72645,10,10),(0xe4a44,10,11),(0xe4b17,10,12),(0x6f70481f,11,11),(0xe4a03,11,12),(0x102ca948,11,18),(0x5ac03748,11,33),(0x3e46a39e,11,36),(0x3970fbca,11,46),(0x6daabd9b,11,48),(0x22a483d4,11,52),(0x7244c,12,12),(0x2ed5a112,12,46),(0x66c4558,12,52),(0x4c3a45d2,12,56),(0x13e081c7,12,60),(0x26a95b7,13,36),(0x5aa295,14,60),(0x2661f1d,14,61),(0x526f11e,15,36),(0x190cfa2,17,60),(0xadabb64,18,35),(0x18fbf6d8,18,61),(0x50280822,24,35),(0xdd4416,24,36),(0x9b47752,24,61),(0x33e23883,31,61),(0x63b11e,33,39),(0x16ce0218,33,52),(0x2c9e1e4,33,57),(0x3707fa96,34,36),(0x140c51e,34,39),(0x331ec69d,34,44),(0x3fa57678,34,52),(0xcc0db67,34,57),(0x3d81d772,35,36),(0x1d8ea91,35,39),(0x195d5827,35,46),(0xb45427a,35,51),(0x3e083662,36,47),(0xc12ce8e5,36,53),(0x176901a7,36,57),(0x2ad163bd,36,59),(0x4074b5d7,36,60),(0x28b7466d,36,61),(0xb8fc77b,44,46),(0xcccfb5f,44,60),(0x385ff6ab,45,47),(0x2656de0,45,48),(0x3e7f47a8,45,51),(0x1682322d,46,52),(0x20dd8206,46,57),(0x16e11354,46,61),(0x5a5e28b,47,47),(0x175f4868,47,55),(0xc248b99,47,56),(0x15851e5f,47,60),(0x1b002d70,48,52),(0x42bbe8a3,51,61),(0xaff60b,53,61),(0xecb9f65,54,60),(0x1c32c65f,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22114,![32,-19,-40,-2,5,11,-27,23,-9,-11,20,1,1]),(0x51fa2,![32,5,10,28,23,-40,2,37,-12,-12,-12,5,0]),(0x307ee,![38,-8,-28,-12,-14,0,-7,-1,-13,-13,40,-1,-1]),(0x6637f9d,![4,2,-2,0,1,-4,0,3,-2,0,1,0,1]),(0x57956,![13,-15,-9,-40,1,-11,19,-20,-3,4,21,0,-36]),(0x1502e0,![3,-13,-24,-13,-11,40,-9,-10,-11,3,9,-3,8]),(0x7cc86,![11,7,-3,-7,-23,-16,9,0,-6,-17,40,-3,-1]),(0x80265,![19,16,3,2,-5,-3,-17,36,-40,19,-5,3,10]),(0x433c8b6,![3,-2,-3,-3,3,-3,4,-3,-2,4,0,1,-1]),(0x2f2e0,![22,1,2,40,10,-27,9,8,-14,-5,9,0,-10]),(0xfb618,![32,-8,-30,-31,-7,3,-20,14,-10,-17,40,-1,-23]),(0x46d20,![2,-26,-26,29,20,40,-12,-15,8,-7,-13,-1,-14]),(0x7198d,![5,-11,-14,-13,14,-23,23,-25,30,-6,3,40,-2])]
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
theorem conclusion : AffineWireTree.Solves t16377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16377

namespace W113Vega13.C00.N16383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,21148,0x12011000011,[.raw 2 0x3df5ff5 17 0x137020140013e013d01350222020b020d]⟩,⟨2,0x1d2e6,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013d013b012f020308]⟩,⟨2,76314,0x21011000011,[.raw 2 0x3f75ff5 12 0x137020140013d012f022208]⟩,⟨2,85401,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,80406,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013d020104]⟩,⟨2,12796,0x120101010001,[.raw 2 0x37dddfd 12 0x12f020140013d0137022208]⟩,⟨2,0x1a422,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,95967,0x10110201100,[.raw 2 0x3dd7f5f 16 0x136020304013e013b01320223020c0a]⟩,⟨2,2669,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,38056,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,41991,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,9198,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,15051,0x110101000211,[.raw 2 0x35ddff5 10 0x140012f012e06013d02]⟩,⟨2,6025,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b040136020304]⟩,⟨2,62209,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,34573,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,3206,0x1101210000,[.raw 2 0x3f5ddff 12 0x13a02012d0222020c020308]⟩,⟨2,61838,0x1010110021,[.raw 2 0x3f775fd 8 0x13c022204014002]⟩,⟨2,46903,0x1012110001,[.raw 2 0x3f775fd 12 0x13e01360134022308014002]⟩,⟨2,11049,0x1001010210011,[.raw 2 0x1f77df5 14 0x1340222040140013e0136022308]⟩,⟨2,12047,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b04013a020304]⟩,⟨2,16804,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013a02]⟩,⟨2,91,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,39177,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0203040130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16383.length) := [(5798,0,0),(12196,0,1),(12383,0,2),(11606,0,3),(11675,0,4),(11451,0,5),(11999,0,6),(11315,0,7),(11644,0,8),(11233,0,9),(11493,0,10),(12027,0,11),(10937,0,12),(5665,1,1),(11399,1,2),(11740,1,3),(11621,1,4),(11427,1,5),(11097,1,6),(12325,1,7),(11516,1,8),(11491,1,9),(12157,1,10),(12047,1,11),(11889,1,12),(0x13d4ec,1,62),(5856,2,2),(11635,2,3),(12018,2,4),(11218,2,5),(11150,2,6),(12324,2,7),(11075,2,8),(11436,2,9),(12024,2,10),(12094,2,11),(12106,2,12),(0x1abc6e,3,3),(11751,3,4),(11853,3,5),(11871,3,6),(11509,3,7),(11252,3,8),(11797,3,9),(11643,3,10),(0x5d59d,3,11),(11815,3,12),(0x126ca3,3,61),(0x47752,3,63),(0x4148a,3,64),(6312,4,4),(11384,4,5),(11792,4,6),(11350,4,7),(11461,4,8),(11712,4,9),(11050,4,10),(11516,4,11),(12684,4,12),(5830,5,5),(11615,5,6),(11614,5,7),(12221,5,8),(11729,5,9),(11882,5,10),(11398,5,11),(11862,5,12),(5516,6,6),(12310,6,7),(11549,6,8),(11911,6,9),(11820,6,10),(11974,6,11),(12270,6,12),(5473,7,7),(11965,7,8),(11164,7,9),(11574,7,10),(11498,7,11),(10654,7,12),(5488,8,8),(12431,8,9),(11623,8,10),(11161,8,11),(11901,8,12),(5717,9,9),(11788,9,10),(10804,9,11),(12038,9,12),(5652,10,10),(12490,10,11),(10290,10,12),(5615,11,11),(10904,11,12),(0x2738ec,11,46),(0x9a73e,11,63),(6342,12,12),(78716,12,33),(0x16a9b5,12,51),(40439,13,56),(76369,16,56),(0x11433e,24,35),(83784,32,36),(0x233b9b,34,35),(0x106aa3,34,36),(0x1ea362,34,57),(0xbd5cd,34,59),(0xb9758,34,60),(0x71ec3,35,43),(0x16fe78,35,46),(0xcf623,35,55),(0x323c5,35,59),(0x95c9b,35,60),(0x9d63e,35,62),(0x725e4,36,50),(0x7a1bd,36,51),(0x2ea80,36,53),(30618,36,57),(0xf21d2,36,61),(50560,36,64),(14814,39,46),(0x4b357,43,60),(0x268c2,46,59),(0xba542,46,60),(0x129cc2,46,61),(94006,46,64),(0x1d60f,48,56),(0xbb601,50,56),(0xa6e49,50,59),(0x1114b2,50,62),(0x1ad3e,50,63),(0x33b01,51,52),(0x8d7f5,51,56),(0x33738,51,64),(0x76985,52,62),(57461,53,57),(0x6b90c,53,59),(0x58e0d,53,60),(67858,53,62),(0x9921d,56,64),(0x1fa95,58,59),(38129,58,60),(0x696d6,58,62),(0x2b9f8,59,62),(0x95918,59,64),(0x20464,60,62),(0x3579c,61,62),(0x3d3df,62,64),(73127,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(261,![16,5,30,0,40,-22,0,-2,-20,-15,-14,9,27]),(225,![31,-19,-18,2,-8,-11,-31,40,-14,-4,31,25,5]),(245,![6,-3,-3,-12,2,-10,8,-8,4,-29,36,-40,7]),(737,![2,24,-2,-18,-18,-9,17,5,-40,31,8,-10,12]),(1574,![14,21,8,6,24,-21,-5,13,-19,5,-23,32,40]),(765,![35,-3,-1,-5,-22,-16,-23,36,-18,-20,40,38,-34]),(865,![6,3,-5,-23,3,18,2,7,-40,15,0,-16,0])]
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
theorem conclusion : AffineWireTree.Solves t16383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16383

namespace W113Vega13.C00.N16384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,91438,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x214f7,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,65404,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,42945,0x10110201100,[.raw 2 0x3dd7f5f 16 0x136020304013e013b01320223020c0a]⟩,⟨2,3811,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,64555,0x10210101100,[.raw 2 0x3df775f 14 0x136020304013e013b0132020c08]⟩,⟨2,93127,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013d020104]⟩,⟨2,22006,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,5167,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,6763,0x1101001210011,[.raw 2 0x177ddf5 16 0x13e013b01320223020c0a0136020304]⟩,⟨2,21887,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,89867,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,9613,0x1001010121110,[.raw 2 0x1f77757 8 0x13d020104012f02]⟩,⟨2,23248,0x110101021001,[.raw 2 0x35ddf7d 12 0x12f020304013d013b013206]⟩,⟨2,0x18bc3,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,27746,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,9465,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,45,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,99620,0x1010110002,[.raw 2 0x3f775ff 8 0x14002013f020104]⟩,⟨2,76371,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,9167,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13a02013b0130012f040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16384.length) := [(2551,0,0),(3594,0,1),(4605,0,2),(4323,0,3),(5594,0,4),(4002,0,5),(4808,0,6),(3302,0,7),(3850,0,8),(4735,0,9),(3835,0,10),(4567,0,11),(4673,0,12),(1987,1,1),(3877,1,2),(4361,1,3),(3850,1,4),(5700,1,5),(2908,1,6),(5176,1,7),(5513,1,8),(3648,1,9),(4055,1,10),(0x811df,1,11),(3671,1,12),(0x11c1c9,1,62),(2363,2,2),(4360,2,3),(4521,2,4),(4701,2,5),(3261,2,6),(4693,2,7),(4716,2,8),(3753,2,9),(3792,2,10),(5434,2,11),(4488,2,12),(0x21c1b,3,3),(4325,3,4),(4348,3,5),(4356,3,6),(4332,3,7),(4367,3,8),(4364,3,9),(4361,3,10),(0x2ac75f,3,11),(0x1a6783,3,12),(38480,3,17),(0x1c1eb,3,26),(0x4b071,3,33),(0x17f1bc,3,35),(0x2e7f2a,3,59),(0x3dbe56,3,61),(0x27582,3,62),(2272,4,4),(3352,4,5),(4590,4,6),(4206,4,7),(2946,4,8),(4631,4,9),(5399,4,10),(4533,4,11),(4437,4,12),(1848,5,5),(4588,5,6),(5146,5,7),(4561,5,8),(4054,5,9),(4729,5,10),(4319,5,11),(4697,5,12),(1857,6,6),(4276,6,7),(4276,6,8),(4323,6,9),(5499,6,10),(4007,6,11),(3369,6,12),(2246,7,7),(5473,7,8),(4114,7,9),(2921,7,10),(4527,7,11),(4657,7,12),(1910,8,8),(4360,8,9),(4788,8,10),(4332,8,11),(4428,8,12),(2181,9,9),(5095,9,10),(3969,9,11),(3891,9,12),(1783,10,10),(3412,10,11),(4310,10,12),(2673,11,11),(5054,11,12),(0x1041a6,11,52),(0x18a551,11,59),(0xd70ec,11,60),(0x3d633,11,62),(2066,12,12),(0x20047,12,57),(0x1118a0,12,61),(10537,12,64),(39093,16,36),(0x9bd07,16,56),(0xde26a,24,35),(39905,26,59),(1437,33,60),(11129,33,62),(0x4c2b8,34,36),(33411,34,39),(0x44787,34,44),(0x22b05,34,52),(0x74989,34,59),(0xc711c,34,60),(0x52c90,35,46),(0x1b4559,35,51),(0x43a06,35,53),(0xd2653,35,59),(0xf633f,35,62),(0x1e4bd4,35,64),(0x125d07,36,51),(0x2fda3,36,53),(0xf0fd8,36,61),(516,39,46),(2042,39,51),(9690,39,64),(0x26ac9,43,57),(0x1c0e5,44,50),(0x1ed31,44,51),(0x132167,46,61),(0x20740,47,50),(0x4eb95,48,60),(0x9acf6,50,52),(0x36bcb,50,56),(0x4d1d7,50,59),(0x7601f,50,62),(0x58d44,50,63),(94770,51,52),(0xc8834,51,60),(0x1297ca,53,59),(0x5a21a,53,60),(10404,56,58),(33336,57,62),(0x1f2ee,57,63),(18745,59,61),(0x48583,61,62),(62682,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1178,![1,-33,-28,0,-12,22,-40,20,9,-14,30,-3,-34]),(1522,![26,17,5,0,-27,-38,-6,29,-29,-5,40,25,17]),(275,![29,-36,-28,0,31,-31,33,-40,-24,23,38,-32,-15]),(377,![36,-7,38,0,29,-27,4,-16,-25,-1,-24,40,34]),(1266,![15,19,14,0,-29,-26,12,19,-39,3,40,-12,-4]),(934,![12,-9,-11,0,16,-40,7,-11,31,-15,19,-12,-4])]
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
theorem conclusion : AffineWireTree.Solves t16384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16384

namespace W113Vega13.C00.N16385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4aab3,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x2ab34,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02053f0f3d0536053514320f3001271423041608100a0c32033219]⟩,⟨2,13288,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013d020104]⟩,⟨2,56535,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩,⟨2,32057,0x1002101110000,[.raw 2 0x1fdd5ff 12 0x13a020c040133020b020306]⟩,⟨2,10225,0x101001210011,[.raw 2 0x377ddf5 16 0x13e013b01320223080136020c020306]⟩,⟨2,13136,0x101201010011,[.raw 2 0x377ddf5 14 0x13e013b0132060136020c020306]⟩,⟨2,44480,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,13059,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,48721,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,19935,0x1021010101110,[.raw 2 0x1f77757 29 0x53f0f3d0536053514320f3001271423041608100a0c32033219012f02]⟩,⟨2,70691,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,24605,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x134020136020b020306]⟩,⟨2,86674,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,13676,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,53091,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,19083,0x1001210101110,[.raw 2 0x1f77757 12 0x13b013a0130040308012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16385.length) := [(4149,0,0),(7735,0,1),(8218,0,2),(8495,0,3),(8430,0,4),(8367,0,5),(8250,0,6),(7959,0,7),(7993,0,8),(8800,0,9),(7725,0,10),(8681,0,11),(8240,0,12),(0x8eaf7,0,47),(0x204420,0,63),(4800,1,1),(8855,1,2),(7050,1,3),(7723,1,4),(7318,1,5),(8457,1,6),(8970,1,7),(8370,1,8),(6985,1,9),(8984,1,10),(7714,1,11),(8203,1,12),(4073,2,2),(7935,2,3),(7896,2,4),(7863,2,5),(8104,2,6),(8795,2,7),(8229,2,8),(7476,2,9),(8917,2,10),(7817,2,11),(8226,2,12),(4596,3,3),(8865,3,4),(8710,3,5),(8080,3,6),(7530,3,7),(7979,3,8),(9575,3,9),(7141,3,10),(9147,3,11),(8181,3,12),(0x61b25,3,26),(0xbc1eb,3,47),(0x3e668,3,53),(0x393540,3,56),(0xa2c73,3,59),(4287,4,4),(8359,4,5),(7996,4,6),(8159,4,7),(7923,4,8),(8764,4,9),(7833,4,10),(8695,4,11),(8198,4,12),(4420,5,5),(8168,5,6),(7550,5,7),(8257,5,8),(8817,5,9),(7798,5,10),(8226,5,11),(8195,5,12),(4085,6,6),(8409,6,7),(8187,6,8),(7847,6,9),(8557,6,10),(7957,6,11),(8220,6,12),(4300,7,7),(8157,7,8),(7764,7,9),(8356,7,10),(8286,7,11),(8171,7,12),(4281,8,8),(7921,8,9),(8376,8,10),(7792,8,11),(8236,8,12),(4614,9,9),(7621,9,10),(8817,9,11),(8187,9,12),(4215,10,10),(7910,10,11),(8227,10,12),(4483,11,11),(8207,11,12),(0x9b602,11,26),(0x77c01,11,47),(0x6fbdc,11,50),(0x8aa9d,11,56),(4092,12,12),(0x3934e,12,14),(0x2ad422,12,46),(0xd3484,12,48),(0x23efb9,12,50),(0x18d7dc,12,52),(0x1aed54,12,60),(0x7eb5b,15,36),(0x2527d,16,59),(26198,18,63),(0x1e5f3,22,63),(0x24e8f,26,61),(21377,26,62),(46776,29,63),(0x3eb09,32,36),(6889,33,39),(48450,33,44),(9917,33,52),(0x192e6,33,56),(63802,33,59),(0x5fabb,33,60),(0x413a0,33,62),(0x39a551,34,35),(17981,34,38),(4057,34,39),(0xcaafc,34,44),(0x1a7d7,34,47),(0x5f6d8,34,63),(40860,35,39),(0x88282,35,47),(0xca12c,35,48),(0x106399,35,51),(0x34f9a2,35,53),(0xf833c,35,54),(0x39f601,35,62),(0xb7548,36,44),(0x207e5d,36,47),(0x322f54,36,53),(0x3ff29,36,57),(0xe75db,36,59),(0x3dc30,36,63),(13681,42,63),(0xc864b,44,50),(75694,44,62),(0x2223d,45,48),(0xd409b,46,63),(0x38522,47,47),(0xfd75d,47,50),(0xcd416,47,60),(78706,48,56),(0x5a8f4,50,59),(76597,50,61),(0x14e89d,51,56),(7614,51,63),(0x57032,53,59),(0xb707a,53,62),(0x92390,55,63),(0x152556,58,63),(38779,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18087,![3,-2,1,0,2,-2,-3,4,-1,-1,0,2,0]),(1351,![11,19,10,11,20,-34,-3,31,-27,4,-1,40,0]),(877,![22,1,-40,32,-5,4,-22,25,-4,-20,35,-19,0]),(280,![15,-40,-18,39,18,21,-8,-19,-8,38,-25,22,0]),(101,![17,-7,4,-16,-10,12,15,-7,-40,7,18,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t16385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16385

namespace W113Vega13.C00.N16386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x270cc,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,7324,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x198ce,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,22692,0x1001010121110,[.raw 2 0x1f77757 8 0x13d020104012f02]⟩,⟨2,34078,0x1001010120110,[.raw 2 0x1f777d7 12 0x13d013b013206012f020304]⟩,⟨2,94675,0x110101021001,[.raw 2 0x35ddf7d 12 0x12f020304013d013b013206]⟩,⟨2,69800,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a020c020306]⟩,⟨2,1557,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,18206,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,0x2b61f,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,15703,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,5847,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,19453,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d02012f020104]⟩,⟨2,0x28970,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,45993,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,5822,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013a02]⟩,⟨2,19772,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013d02]⟩,⟨2,4393,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩,⟨2,26134,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020130020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16386.length) := [(1758,0,0),(1967,0,1),(1183,0,2),(3041,0,3),(2786,0,4),(2980,0,5),(2499,0,6),(2372,0,7),(2397,0,8),(2911,0,9),(2676,0,10),(3067,0,11),(2000,0,12),(1160,1,1),(2308,1,2),(2352,1,3),(2453,1,4),(3291,1,5),(2202,1,6),(2467,1,7),(3126,1,8),(2182,1,9),(2705,1,10),(1820,1,11),(1865,1,12),(1321,2,2),(2896,2,3),(1895,2,4),(4403,2,5),(1480,2,6),(2703,2,7),(2928,2,8),(2262,2,9),(2589,2,10),(648,2,11),(2279,2,12),(1812,3,3),(1905,3,4),(2877,3,5),(1908,3,6),(3025,3,7),(2082,3,8),(2468,3,9),(2789,3,10),(3666,3,11),(0x35b1b,3,12),(0x6cdce,3,26),(0x4b9a4,3,33),(0x46c04,3,44),(0x152c5c,3,47),(87842,3,53),(0x133999,3,57),(0xaac11,3,59),(0x28b2f5,3,61),(1730,4,4),(2180,4,5),(3009,4,6),(2290,4,7),(2669,4,8),(2957,4,9),(2084,4,10),(2511,4,11),(2430,4,12),(570,5,5),(2679,5,6),(3130,5,7),(1527,5,8),(2665,5,9),(2380,5,10),(3982,5,11),(4096,5,12),(1404,6,6),(2125,6,7),(3114,6,8),(2600,6,9),(2727,6,10),(1782,6,11),(1831,6,12),(1326,7,7),(2555,7,8),(2379,7,9),(2494,7,10),(2684,7,11),(2362,7,12),(1301,8,8),(2396,8,9),(2705,8,10),(2140,8,11),(3055,8,12),(1456,9,9),(2127,9,10),(3301,9,11),(2381,9,12),(1538,10,10),(2763,10,11),(2258,10,12),(719,11,11),(2348,11,12),(15611,11,33),(0x1bf48b,11,46),(0x454ee,11,56),(0x15a9b2,11,60),(773,12,12),(0x2c4fb,12,50),(0x4928e,14,62),(82967,18,62),(0x174996,24,35),(0x52385,24,62),(4149,26,39),(7020,26,57),(0x1c41d,26,59),(23173,26,61),(0x8824e,31,62),(0x19860,33,36),(5727,33,39),(0x33667,33,59),(0x1e754,33,60),(0x221852,34,36),(30380,34,39),(40070,34,40),(0xe068b,34,56),(0x33085,34,57),(0x86123,34,60),(165,35,39),(0x451a3,35,49),(0x216468,35,51),(0x80557,35,54),(0x222b1,35,57),(0x1e15c,35,59),(424,35,60),(0x13efbd,36,53),(1090,36,57),(0x15e2e6,36,61),(1968,40,50),(0x66adc,46,57),(0x899a1,46,61),(0x61e56,46,62),(0x4bd58,47,47),(0x2f0de,47,50),(0x2ccf9,47,60),(0xc39ed,48,60),(58759,48,62),(0x665f8,50,52),(0x2f545,50,56),(0x55310,51,60),(24134,51,62),(0xc1780,53,59),(0x6314c,53,60),(10090,56,62),(0x39219,57,59),(75247,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68925,![1,2,-1,0,-2,-2,1,0,-1,0,3,4,0]),(9863,![3,-1,1,0,2,-3,-2,3,-2,-1,1,2,4]),(2766,![9,9,-3,0,-17,-28,10,1,16,-29,40,-4,-18]),(1103,![7,23,33,0,0,-40,18,5,-15,0,-6,26,31]),(705,![4,20,6,4,19,-40,-3,29,-3,-1,-3,7,11]),(242,![36,-14,-19,40,-11,9,-16,12,-22,11,10,36,0]),(44,![1,4,-19,12,2,5,-4,6,-13,14,2,-40,21]),(352,![21,-10,-40,-19,28,-14,22,-16,6,13,-4,4,-13]),(2546,![17,10,15,0,-2,-40,-5,25,-12,-3,18,12,16]),(41672,![2,-2,-4,0,0,1,-1,0,-2,0,4,-1,0]),(24116,![0,0,1,0,-2,4,-4,3,-2,0,-1,2,1])]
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
theorem conclusion : AffineWireTree.Solves t16386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16386

namespace W113Vega13.C00.N16387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x10800d362a9374287e,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,0x7a91bb650bd1a03b2,0x11012001011,[.raw 2 0x3d77f75 10 0x137020304012c020c04]⟩,⟨2,0x4a5f3661325e15fe,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b020139020b04]⟩,⟨2,0x511ff26e2ba14ebde,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x10e765f9e979aa508,0x12011001011,[.raw 2 0x3df5f75 10 0x1370203040135020b04]⟩,⟨2,0x109f8a9a70b6e2f710,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139020c04]⟩,⟨2,0x927233c1b6c64be30,0x112011000011,[.raw 2 0x35f5ff5 10 0x137020b040135020304]⟩,⟨2,0x11fefdc7830e9deb2e,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x1d6025c63be2588008,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x1a8b33a53c3cc01cc,0x121001010011,[.raw 2 0x377ddf5 12 0x132020b040136020c020306]⟩,⟨2,0xd3833931c7cb8e546,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x12d71a785d5b9028d2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1adb97cee3f63e34c,0x110201001011,[.raw 2 0x35fdf75 35 0x13d020304283b2d3823367d352d33282f552c0729101a01a818020f220e0e0d03cc1b]⟩,⟨2,0x462fcc5101962d768,0x120111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x1acfdf5bb1dd9d86c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x225b70cf52d38b4b6,0x1000110121100,[.raw 2 0x1fd775f 10 0x139020c040132020b04]⟩,⟨2,0x5a731c9ae9f3a5e8e,0x1020110101100,[.raw 2 0x1fd775f 12 0x136020c0203060132020b04]⟩,⟨2,0xf0b43a65a9fd34a,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x75736526294a7c3e4,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0x5d947e0911a39228,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,0x6155a9edbbafd92f6,0x1021010011,[.raw 2 0x3f7ddf5 12 0x13c020136020c020b020308]⟩,⟨2,0xa6a0675f1cfee658,0x1001210110100,[.raw 2 0x1f775df 35 0x283b2d3823367d352d33282f552c0729101a01a818020f220e0e0d03cc1b013d020304]⟩,⟨2,0x24a470d708b993628,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0xf7ff8bd75293e68c,0x1001210101110,[.raw 2 0x1f77757 12 0x13b013a0130040308012f02]⟩,⟨2,0x32b3a530eac63f46,0x11010000211,[.raw 2 0x3d77ff5 10 0x13302012c020c020306]⟩,⟨2,0x14bcb16df85d16324,0x11010001211,[.raw 2 0x3d77f75 10 0x133020304012c020c04]⟩,⟨2,0x1730e0feea077cec0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x4b3074f99c2baea68,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0xd14fa92b2ab695cd8,0x10120101100,[.raw 2 0x3ddf75f 10 0x1360203040134020b04]⟩,⟨2,0x24829bba560ffea78,0x110120100100,[.raw 2 0x35df7df 10 0x136020b040134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16387.length) := [(0x1d7790dd27fb903348,3,33),(0x132a61945be69fc10c,3,38),(0x190193c147351d316,3,41),(0xf6d9825bd0ca63ff34,11,26),(0x12e20510255d8a39f0,11,33),(0x6991e466e0ab0555c8,11,45),(0x2cb80dff99bc998ab6,11,59),(0x35f27b04e2a6554c50,12,13),(0x3c96f90d0849467cbc,12,14),(0x25e170de87527893c8,13,61),(0x2a31673eb789518e42,15,47),(0x192aebb5411cbca024,16,35),(0x33a362a8da9e3e768,17,33),(0x2efb2a0a807e6a49f8,17,44),(0x251ca830f060001480,17,50),(0xeebfb702f4b059b4c,17,59),(0x175345a6edba7a3db2,17,60),(0x287b5bd7e93a46c544,18,50),(0x5cd9879dc1e0611a04,19,35),(0x1c1ef64b46d4aa831c,20,35),(0x11f8e9bd89edaafe46,21,61),(0xfedea6d8e65e42bec,22,35),(0x378a96d52e9975c9e8,22,56),(0x46fa117ac6425bfbbe,24,57),(0x4cecb9de6bef6e23dc,25,35),(0x2e7b8dd6901b7f2d94,26,35),(0x2a31673eb789518e42,26,47),(0x14bdf6db2c39d56f60,28,56),(0x13bb645174e51cd66a,28,61),(0x21f364b72d258be6d2,30,61),(0x3ff7bf768f44db3670,31,35),(0x2f5ff673ba9ee552c,32,56),(0x32eb9d5fe0267a6634,32,61),(0x52e6456021a0b4d1d8,33,35),(0x48a0e60fd2aa5855a,33,44),(0x5487d7ac4789e2db6,33,59),(0x9ce79306bef6cc1ca2,33,61),(0x7c9a6429965e5a497c,34,57),(0xc32484ad531ff628,35,41),(0x13364318b60084510,35,42),(0x11d01af1568464c9f4,36,47),(0x6d4ed89c91548112,39,50),(0xe06d59a6d5f24003,39,51),(0x529997924103f2666,39,53),(0x7bffc5eba949f346,40,47),(0x17a431327998fdac6,40,57),(0x801adb54c345d4c88,41,61),(0x4ba36ef15e50f29b4,42,61),(0xaa57ada07818860dc2,44,53),(0x6e053c07dd7b64c214,45,45),(0x259c7b53fc41a455af,45,61),(0x23c59282ac294c7a06,47,57),(0x2e91be1ac0f79b932,48,52),(0x61eff2d966fa3023f5,50,56),(0x3b43207b6d7806ca8e,50,59),(0xfd6a685a5aa62e8e2b,50,60),(0x261233352adb3f7ae0,51,52),(0x541368fe01d8f0a10b,51,59),(0x3aafb1398be90f1942,53,59),(0x309e8ca7d76f0ea94e,54,57),(0x44f33dda9877add71,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16387

namespace W113Vega13.C00.N16389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7554bbc,0x20110101100,[.raw 2 0x3fd775f 16 0x13c0139013706013c01340132020b08]⟩,⟨2,0x14630fd,0x110210000111,[.raw 2 0x35f7fd5 14 0x13d020004013c013a0134020308]⟩,⟨2,0xfd4e34,0x110210001111,[.raw 2 0x35f7f55 14 0x13d0203020006013c013a013406]⟩,⟨2,0x1c325fb,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0134012e020308]⟩,⟨2,0x7ea981e,0x110101020001,[.raw 2 0x35ddffd 14 0x12f02013d01350134022304030a]⟩,⟨2,0x3183e0c,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0x2fbfcc8,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013c01390134020b08]⟩,⟨2,0x6d11a69,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013c013a0134020308]⟩,⟨2,0x3f2af07,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13a02013c0134012d020308]⟩,⟨2,0xab67d9,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a020304013c0134012d06]⟩,⟨2,0x5936606,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13c013a013406012d020304]⟩,⟨2,0x2da3ead,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13c013a0134020308012d02]⟩,⟨2,0x24aca12,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013c020404]⟩,⟨2,0x4d99247,0x1001010100112,[.raw 2 0x1f777d7 12 0x13c0134012e06012f020304]⟩,⟨2,0x2db5179,0x1021010101110,[.raw 2 0x1f77757 14 0x13d0135012b022304030a012f02]⟩,⟨2,0x2ddd837,0x110101201100,[.raw 2 0x35ddf5f 14 0x13c013a012d0203080134022204]⟩,⟨2,0x10defc7,0x110210001110,[.raw 2 0x35f7f57 23 0x13d020304053805360a350532052b0a24021908121411]⟩,⟨2,0x77ba59,0x110120101100,[.raw 2 0x35df75f 12 0x13c01390137020b08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16389.length) := [(0x72841,0,0),(0xe4d86,0,1),(0xe4e74,0,2),(0xe4e5a,0,3),(0xe4d61,0,4),(0xe4d5f,0,5),(0xe4e9e,0,6),(0xe4e5b,0,7),(0xe4cae,0,8),(0xe4dc5,0,9),(0xe50a8,0,10),(0xe4e3f,0,11),(0xe4de5,0,12),(0x8f688b47,0,61),(0x72760,1,1),(0xe4ed8,1,2),(0xe4e5c,1,3),(0xe4ddb,1,4),(0xe4ef9,1,5),(0xe4e40,1,6),(0xe4e9b,1,7),(0xe4dea,1,8),(0xe4f15,1,9),(0xe4d68,1,10),(0xe4e0d,1,11),(0xe4db9,1,12),(0x72854,2,2),(0xe4e46,2,3),(0xe4db5,2,4),(0xe4e17,2,5),(0xe4e2c,2,6),(0xe4f07,2,7),(0xe4be4,2,8),(0xe4f71,2,9),(0xe4db0,2,10),(0xe4e27,2,11),(0xe4d3b,2,12),(0x541acb08,2,61),(0x72716,3,3),(0xe4e51,3,4),(0xe4e2f,3,5),(0xe4e3e,3,6),(0xe4e36,3,7),(0xe4e23,3,8),(0xe4e5e,3,9),(0xe4e4c,3,10),(0xe4e41,3,11),(0xe4e3c,3,12),(0xa0f5a22,3,15),(0x50e4cc1c,3,26),(0x1a5c912e,3,31),(0xa4de405,3,33),(0x1f7fd0b2,3,45),(0xc96e0390,3,47),(0x13710402,3,56),(0x16bd2663,3,57),(0xd2bfedf6,3,60),(0x3f9f433b,3,61),(0x72830,4,4),(0xe4e3a,4,5),(0xe4dbd,4,6),(0xe4dd8,4,7),(0xe50ed,4,8),(0xe4cf2,4,9),(0xe4cad,4,10),(0xe4f38,4,11),(0xe5086,4,12),(0x7278a,5,5),(0xe4d55,5,6),(0xe4f22,5,7),(0xe4e30,5,8),(0xe4f67,5,9),(0xe4cf9,5,10),(0xe4de1,5,11),(0xe4d71,5,12),(0x72856,6,6),(0xe4c73,6,7),(0xe4e50,6,8),(0xe4d4f,6,9),(0xe5036,6,10),(0xe4ec1,6,11),(0xe4eb9,6,12),(0x72801,7,7),(0xe4ce5,7,8),(0xe4ffa,7,9),(0xe4d0b,7,10),(0xe4d8b,7,11),(0xe4cce,7,12),(0x72978,8,8),(0xe4c12,8,9),(0xe4cf4,8,10),(0xe4f41,8,11),(0xe5188,8,12),(0x72872,9,9),(0xe4d23,9,10),(0xe4d4f,9,11),(0xe4bda,9,12),(0x72924,10,10),(0xe4e3b,10,11),(0xe4dbd,10,12),(0x72768,11,11),(0xe4f83,11,12),(0x1ae104e3,11,33),(0x61c466f,11,52),(0x72885,12,12),(0x75dbdf,13,56),(0x45f6df3,14,35),(0xc5a3a6c,15,61),(0x4f921874,18,35),(0x465f5d1,18,61),(0x38dc11,23,61),(0x7968dd6e,24,35),(0x1ddb7250,24,36),(0xc85b46,24,46),(0x5740cef,24,56),(0x2f81cc6,24,60),(0x2a4fbeb8,26,52),(0x113e4be,26,59),(0xa57b3d1,26,61),(0xacfdd33,31,35),(0x771a204,33,52),(0x1e22ff2,33,61),(0x1c8a2fe4,34,56),(0x5169e8e,34,57),(0x325470aa,34,60),(0x655861,35,40),(0xb99760ab,35,46),(0x412072b1,35,47),(0x235a7150,35,51),(0x7c23bec3,35,56),(0x6d55eada,35,60),(0x3efaf6d2,36,47),(0x285a635e,36,50),(0x5c934ae8,36,57),(0x47220bc5,36,58),(0x123159a,39,50),(0x13a0718,40,50),(0x4f1e08,40,56),(0x2763d9b3,44,50),(0x1a872b26,45,52),(0x75e9da4a,45,61),(0x18361fab,46,52),(0x23f57c0e,46,57),(0x14e14e74,47,50),(0xb6d2265,49,60),(0x1006e829,50,56),(0x20672738,50,59),(0x34ce741f,52,60),(0x7118985,52,61),(0x1e5978bf,53,59),(0x2a83e99,53,60),(0x1f527b4,55,55),(0x42c6eff,55,56),(0x77785de,55,57),(0x2f9e7f28,56,61),(0x2c0bd872,57,60),(0xd76dfc6,57,61),(0x228083e1,58,60),(0x64716af3,59,60),(0xfab0307,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdbc5c,![13,-12,-40,0,-8,12,-27,16,13,-1,15,-13,-10]),(0x729eb,![40,-21,26,0,30,-20,-37,27,-15,-14,-8,12,20]),(0x36e623,![25,-9,-4,0,-11,-19,23,-17,-10,-17,40,3,2]),(0x5156a,![9,6,17,0,-23,5,-5,17,-40,26,6,-12,-31])]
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
theorem conclusion : AffineWireTree.Solves t16389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16389

namespace W113Vega13.C00.N16392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ce90,0x20110101100,[.raw 2 0x3fd775f 14 0x136020304013f0132012f020c08]⟩,⟨2,52280,0x10110201100,[.raw 2 0x3dd7f5f 16 0x136020304013f013d013b0132012f0a]⟩,⟨2,25326,0x1120100111100,[.raw 2 0x17df55f 8 0x13c020404013702]⟩,⟨2,0x314bb,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013f01390132020c08]⟩,⟨2,0x2642f,0x1001010121110,[.raw 2 0x1f77757 12 0x13f01390132020c08012f02]⟩,⟨2,40438,0x11021000011,[.raw 2 0x3d7dff5 12 0x13702013f0139012f020c08]⟩,⟨2,13996,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,87279,0x12011000011,[.raw 2 0x3df5ff5 12 0x13702013f0135012f020308]⟩,⟨2,35477,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,68699,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,34801,0x2101111000,[.raw 2 0x3fdd57f 12 0x13a020304013f0130012f06]⟩,⟨2,95585,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013c020404]⟩,⟨2,38398,0x110110200110,[.raw 2 0x35d7fd7 21 0x53f053b05390a36052d0a23061d04101411013d02]⟩,⟨2,22608,0x110210001111,[.raw 2 0x35f7f55 16 0x13f0133012f022402030a013a020c04]⟩,⟨2,8063,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013c0137012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16392.length) := [(2953,0,0),(6855,0,1),(5848,0,2),(6436,0,3),(5680,0,4),(7048,0,5),(6695,0,6),(6160,0,7),(6833,0,8),(6948,0,9),(6676,0,10),(6335,0,11),(5832,0,12),(2969,1,1),(7275,1,2),(6531,1,3),(7127,1,4),(6103,1,5),(6166,1,6),(6889,1,7),(6118,1,8),(5977,1,9),(6171,1,10),(6028,1,11),(7145,1,12),(0x32495,1,52),(0x1ce69,1,62),(0x5b0b7,1,63),(2608,2,2),(6368,2,3),(5486,2,4),(7089,2,5),(6895,2,6),(5830,2,7),(6966,2,8),(7218,2,9),(6880,2,10),(6923,2,11),(5420,2,12),(3223,3,3),(0x2429d0,3,4),(6486,3,5),(6523,3,6),(6406,3,7),(6485,3,8),(6516,3,9),(6492,3,10),(6557,3,11),(0x32cdc8,3,12),(95962,3,26),(0x362fff,3,35),(0x45050,3,44),(0x22d81f,3,57),(0x1cf49,3,60),(0xc95ad,3,61),(0x236897,3,62),(2658,4,4),(7235,4,5),(6805,4,6),(6038,4,7),(7008,4,8),(7164,4,9),(6794,4,10),(6451,4,11),(5518,4,12),(2920,5,5),(6271,5,6),(6743,5,7),(6070,5,8),(5996,5,9),(6242,5,10),(6767,5,11),(7101,5,12),(3168,6,6),(6695,6,7),(6256,6,8),(6205,6,9),(6335,6,10),(6272,6,11),(6865,6,12),(3047,7,7),(6702,7,8),(6866,7,9),(6658,7,10),(6789,7,11),(5966,7,12),(3098,8,8),(6131,8,9),(6317,8,10),(6482,8,11),(6944,8,12),(2987,9,9),(6160,9,10),(6285,9,11),(7150,9,12),(3190,10,10),(6287,10,11),(6804,10,12),(2526,11,11),(6677,11,12),(0x18fb15,11,56),(2772,12,12),(0x293bf,12,61),(5199,13,56),(21135,16,61),(40606,16,63),(0x6643c,18,35),(46014,18,50),(0xaf4ab,24,35),(0x55c40,24,63),(0x23eac,26,52),(0x3b838,26,63),(85103,31,50),(20500,32,46),(53310,32,61),(0x1ac14,33,52),(0x4ee75,33,63),(0xee370,34,62),(0xd20d5,35,36),(0x86308,35,46),(0x253474,35,51),(0x1453eb,35,53),(0x1110ea,35,60),(0x1a92a3,35,62),(0x86b7b,36,44),(0x6c3586,36,50),(0x1a36cb,36,52),(29691,36,53),(0x4ae80d,36,57),(0x98f55c,36,60),(0x114d7d,36,62),(0x21dcaf,36,63),(18483,39,46),(21864,39,50),(27207,39,60),(1079,39,61),(0x4cb10,46,52),(0xb2688,46,57),(0x4e000,47,60),(0x5704e,48,52),(58630,49,60),(0x38deb,50,51),(0x38ea1,50,59),(0xb5acd,50,62),(0x255d7,51,56),(0xa9c67,52,56),(0x92907,52,59),(0x3153e,52,60),(15215,52,61),(0x5b8f7,53,59),(90196,55,55),(0x7757b,55,60),(0x47151,55,62),(0x46ce4,56,63),(0x840d1,57,59),(0x4f742,57,61),(0x3077f,58,58),(86466,58,60),(0x11f3ee,59,63),(0x11766b,60,62),(0x55e48,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79437,![1,-2,-4,0,0,2,-4,3,-1,-1,2,1,-1]),(377,![24,-26,40,3,36,-23,-15,20,-18,-26,-14,-10,35]),(1638,![9,7,-5,-2,9,-14,2,-6,-4,-1,3,40,1]),(0x25870,![0,3,3,0,-4,-4,-1,4,0,-2,4,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t16392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16392

namespace W113Vega13.C00.N16393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5d8fa80,0x20110101100,[.raw 2 0x3fd775f 12 0x1360203040132020c020b06]⟩,⟨2,0x1ddf5e6,0x1100120111100,[.raw 2 0x17df55f 10 0x139020c020b06013702]⟩,⟨2,0x1b3afc,0x1120100111100,[.raw 2 0x17df55f 8 0x13c020404013702]⟩,⟨2,0xbfe70d6,0x110101010002,[.raw 2 0x35dddff 15 0x12f02013d013b0130012e0403020b]⟩,⟨2,0x92fc6c4,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0xf5c72,0x10110201100,[.raw 2 0x3dd7f5f 14 0x136020304013d013b0132020b08]⟩,⟨2,0x44441c1,0x110110200110,[.raw 2 0x35d7fd7 23 0x53b0539053605330531052d0a23041d06101413013d02]⟩,⟨2,0xdca662,0x1001210101110,[.raw 2 0x1f77757 12 0x13b013a0130040308012f02]⟩,⟨2,0x8f41d3f,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013c020404]⟩,⟨2,0x3e43160,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0xdda281,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,0x1865c5a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x83b690d,0x1001010101112,[.raw 2 0x1f77757 15 0x13d013b0130012e0403020b012f02]⟩,⟨2,0xa8c9e8,0x1110210001111,[.raw 2 0x15f7f55 12 0x13b0130012f040308013a02]⟩,⟨2,0x9c0bbe,0x110210001111,[.raw 2 0x35f7f55 14 0x13b0133012f040308013a020c04]⟩,⟨2,0x323a6f,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013c0137012c020308]⟩,⟨2,0x7b5bd4,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0203040130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16393.length) := [(0x22508,0,0),(0x44918,0,1),(0x4474d,0,2),(0x448a7,0,3),(0x447bd,0,4),(0x4428b,0,5),(0x44700,0,6),(0x449e2,0,7),(0x4482c,0,8),(0x444bf,0,9),(0x44a05,0,10),(0x449c6,0,11),(0x44658,0,12),(0x226d9,1,1),(0x44871,1,2),(0x449c3,1,3),(0x44439,1,4),(0x44301,1,5),(0x44976,1,6),(0x44914,1,7),(0x44414,1,8),(0x44971,1,9),(0x4498f,1,10),(0x44a3e,1,11),(0x44d2c,1,12),(0x1b14018b,1,62),(0x22491,2,2),(0x448d1,2,3),(0x44782,2,4),(0x447c6,2,5),(0x447a1,2,6),(0x447e9,2,7),(0x44696,2,8),(0x447b5,2,9),(0x445ac,2,10),(0x44729,2,11),(0x448fb,2,12),(0x224d7,3,3),(0x449f1,3,4),(0x44526,3,5),(0x44827,3,6),(0x44828,3,7),(0x44790,3,8),(0x446f1,3,9),(0x444f3,3,10),(0x447ca,3,11),(0x82bcf0b8,3,12),(0x11848c0f,3,15),(0x3f680ed7b,3,35),(0x64a89f24,3,50),(0x5171be58,3,53),(0x2d6476d,3,54),(0x10ce5c50e,3,57),(0x1c8eafce,3,58),(0xc635ccc0,3,60),(0x229ad,4,4),(0x4485a,4,5),(0x448a1,4,6),(0x442d3,4,7),(0x44c74,4,8),(0x44729,4,9),(0x43d76,4,10),(0x44643,4,11),(0x442b1,4,12),(0x2282f,5,5),(0x445d1,5,6),(0x444eb,5,7),(0x448f6,5,8),(0x44877,5,9),(0x44252,5,10),(0x44351,5,11),(0x44545,5,12),(0x224e1,6,6),(0x44532,6,7),(0x44916,6,8),(0x4472f,6,9),(0x44757,6,10),(0x4453a,6,11),(0x448a4,6,12),(0x226e8,7,7),(0x44373,7,8),(0x445f0,7,9),(0x44b21,7,10),(0x44b12,7,11),(0x448d4,7,12),(0x223be,8,8),(0x449b8,8,9),(0x442fe,8,10),(0x447d3,8,11),(0x44711,8,12),(0x22419,9,9),(0x446f9,9,10),(0x44552,9,11),(0x44628,9,12),(0x229e9,10,10),(0x44a1d,10,11),(0x44aeb,10,12),(0x22657,11,11),(0x44624,11,12),(0x7fcbcda3,11,59),(0x225ff,12,12),(0x55c006f,13,46),(0x353900,13,63),(0x104ae9f1,15,36),(0x18898111,15,59),(0x58d478a,17,63),(0x1ef48c56,24,35),(0x484e4c5,24,56),(0x8a0c2d8,24,59),(0x769959a,24,63),(0xf3f466a,26,52),(0xa4092cd,32,59),(0x1659d7b,32,63),(0xd82ded,33,52),(0x5f22f1f,34,52),(0x15525a4d,34,62),(0x60a19dc8,35,36),(0x2ef12b6f,35,46),(0xaf7928a8,35,51),(0x1cdfb5e4,35,52),(0x7093ebcb,35,53),(0x22b55917,35,59),(0x1181ba7f,36,44),(0x86ac3ae5,36,60),(0x162ac5c,39,46),(0x5e27cf,39,50),(0xc7e3aaf,44,59),(0x9f625cc,44,63),(0x268cfbb5,46,57),(0x16ab996,47,59),(0xdd3c7eb,48,56),(0xdfc3f6,50,51),(0x14d39af3,50,52),(0x2793c221,50,55),(0x2d670ff4,50,58),(0x8594920d,50,59),(0x4fddb9a8,50,62),(0x2d6db5be,51,52),(0xeff530d,51,62),(0x196591c8,52,60),(0xe52229a,52,63),(0x3672b88c,53,59),(0x4d8f11be,56,60),(0x1278ab2f,57,59),(0x1ae3f58a,57,61),(0x1a23c3d2,58,60),(0x1b4f28c2,58,61),(0x1139f15,58,63),(0x1dd7876d,59,62),(0x8f30e92,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd27ff,![8,-34,-8,1,-1,31,13,-13,-40,28,-19,17,32]),(55223,![15,39,-6,-2,-39,-28,6,26,-25,0,32,34,40]),(0x8d80fd,![1,-4,-2,0,0,0,-4,4,0,0,1,-1,-1]),(0x3e4a6,![28,13,11,9,9,-40,-1,13,-2,-14,5,39,9]),(0xba6a1,![6,-4,14,26,-13,16,8,23,-40,0,-13,-9,29]),(0x4c799,![20,4,7,0,-20,-35,-6,40,-5,-37,36,-7,1]),(0x1b7e14,![23,-17,-30,0,40,-34,25,-31,18,-8,17,-10,-19]),(95141,![14,-3,-8,3,8,-13,-27,30,2,-8,3,25,-40]),(0x97682,![8,37,17,24,40,-30,13,-1,15,-2,-40,-1,5]),(0x49b03c,![0,4,1,0,-3,-4,0,1,0,0,4,0,1]),(0xbb650,![5,39,7,1,-29,-38,3,10,-4,3,40,-2,10]),(0x4050e36,![1,0,-2,0,-1,-1,-4,3,1,-1,3,1,-3]),(0x181477,![19,34,15,1,-1,-40,7,15,-9,-2,0,20,23]),(0x1d43fcb,![2,-2,1,1,1,2,-3,4,-3,0,-3,-3,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16393

namespace W113Vega13.C00.N16394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x642e69d,0x12011000011,[.raw 2 0x3df5ff5 10 0x137020135020b020306]⟩,⟨2,0xbfae0e,0x11021000011,[.raw 2 0x3d7dff5 10 0x137020139020c020b06]⟩,⟨2,0x7ca772e,0x21011000011,[.raw 2 0x3f75ff5 8 0x13702013c020404]⟩,⟨2,0x35332cd,0x1100120111100,[.raw 2 0x17df55f 10 0x139020c020b06013702]⟩,⟨2,0x1e6c99,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c040137020b04]⟩,⟨2,0x1217e3b,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0x7cf2d77,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0x2e0d0f,0x2101111000,[.raw 2 0x3fdd57f 10 0x13a0203040130020b04]⟩,⟨2,0x4ab7e76,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0xfd6e91,0x20110101100,[.raw 2 0x3fd775f 14 0x13c01390137060132020c020b06]⟩,⟨2,0x1595ad9,0x1120100111100,[.raw 2 0x17df55f 8 0x13c020404013702]⟩,⟨2,0x145b58e,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13c0139013706013d013b0132020b08]⟩,⟨2,0x70989be,0x110101010002,[.raw 2 0x35dddff 15 0x12f02013d013b0130012e0403020b]⟩,⟨2,0x10b5daf,0x110110200110,[.raw 2 0x35d7fd7 23 0x53b0539053605330531052d0a23041d06101413013d02]⟩,⟨2,0x9dbac4b,0x1001010101112,[.raw 2 0x1f77757 15 0x13d013b0130012e0403020b012f02]⟩,⟨2,0x1a2d045,0x110210001111,[.raw 2 0x35f7f55 14 0x1330224020b020308013a020c04]⟩,⟨2,0x152d3c,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013a02]⟩,⟨2,0x12d01e3,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013c013a012d020308]⟩,⟨2,0x31fd578,0x110101201100,[.raw 2 0x35ddf5f 14 0x13c013a012d0203080134022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16394.length) := [(0x87a0c,0,0),(0x10f125,0,1),(0x10f629,0,2),(0x10fb57,0,3),(0x10fb2a,0,4),(0x10f9ff,0,5),(0x10efa0,0,6),(0x10f7be,0,7),(0x10fdb3,0,8),(0x10f2ab,0,9),(0x10f16a,0,10),(0x10f6d5,0,11),(0x10f973,0,12),(0x87e2d,1,1),(0x10fe46,1,2),(0x10fb26,1,3),(0x10f4cb,1,4),(0x10f8b5,1,5),(0x10f547,1,6),(0x10f9a3,1,7),(0x10f463,1,8),(0x10f6ce,1,9),(0x10ef57,1,10),(0x10fc72,1,11),(0x10f676,1,12),(0x87c5a,2,2),(0x10f508,2,3),(0x10f617,2,4),(0x10f100,2,5),(0x10fc27,2,6),(0x10f727,2,7),(0x10f405,2,8),(0x10f6cd,2,9),(0x10f4b1,2,10),(0x10f8a6,2,11),(0x10f41e,2,12),(0x878da,3,3),(0x10f56d,3,4),(0x10ed6a,3,5),(0x10f9a5,3,6),(0x10f923,3,7),(0x10f571,3,8),(0x10f497,3,9),(0x10fb6f,3,10),(0x10f6c2,3,11),(0x10f1a2,3,12),(0xf15903a9,3,35),(0x8ec8b3d1,3,51),(0x36653064,3,53),(0xa4589ca3,3,57),(0x4b50eda5,3,59),(0xfbd7b27f,3,60),(0x87a4d,4,4),(0x10f26c,4,5),(0x10f628,4,6),(0x10f79a,4,7),(0x10f6db,4,8),(0x10f2b2,4,9),(0x10fae0,4,10),(0x10f319,4,11),(0x10fc61,4,12),(0x877ad,5,5),(0x10fde3,5,6),(0x10f19b,5,7),(0x10f5d7,5,8),(0x10f5fc,5,9),(0x1100a2,5,10),(0x10f3d8,5,11),(0x10f14f,5,12),(0x87a58,6,6),(0x10f32c,6,7),(0x10f71d,6,8),(0x10f6bb,6,9),(0x10efca,6,10),(0x10ff27,6,11),(0x10f62f,6,12),(0x87e70,7,7),(0x10f8ec,7,8),(0x10f360,7,9),(0x10f548,7,10),(0x10f45b,7,11),(0x10f819,7,12),(0x87661,8,8),(0x10fba8,8,9),(0x10f6cf,8,10),(0x10ef33,8,11),(0x10fb9e,8,12),(0x878ff,9,9),(0x10fb06,9,10),(0x10f88f,9,11),(0x10f38b,9,12),(0x877c4,10,10),(0x10f6f1,10,11),(0x10f38f,10,12),(0x87953,11,11),(0x10f944,11,12),(0x2b68f3c,11,46),(0x18fd51b6,11,51),(0x50cf6977,11,59),(0x87926,12,12),(0x1dc3d2c0,13,36),(0x787b41,14,56),(0x24061539,15,36),(0x199308b5,18,35),(0x5912edb7,24,35),(0x5e23a32,33,52),(0xbac9d1,35,39),(0x3b25f879,35,46),(0x673624a6,35,51),(0x4cc95b,35,55),(0x7719d53,35,59),(0xcbd682f,35,60),(0x1cd242e8,36,44),(0x1e34d960,36,47),(0x27c04cd7,36,53),(0x2e5dd278,36,57),(0x1d7ee96f,36,58),(0xb4aeb,38,46),(0x227fab,39,46),(0xe68c2d,40,62),(0xfdf9c21,44,59),(0x84517ef,44,62),(0x5391e94,45,62),(0x2698cc49,46,52),(0x2da83b7c,46,57),(0x192a942,47,47),(0x35cfc78,47,62),(0xaeae92a,50,55),(0x3d87bbbf,50,59),(0x3fca2f81,51,52),(0x187e113b,51,55),(0x1f2aa097,51,56),(0x447c30bc,51,59),(0x1bdb4eeb,52,60),(0x88137eb,52,62),(0x2c1c2619,53,59),(0x19a223e,55,62),(0x60d7dc8e,56,60),(0xd9b2fb4,56,62),(0xfbcf8bd,57,59),(0x258beefd,57,60),(0xa75e3f3,57,61),(0x2749197b,57,62),(0x533ed6e7,59,60),(0x21765d21,59,62),(0x2bb0e9b3,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9bcf0,![20,31,9,28,16,-40,-1,27,-11,-13,-8,39,39]),(0x10af48,![7,-9,-3,5,-3,-3,-40,32,4,1,11,-16,-6]),(0x26f44,![9,-10,-28,-14,21,0,-13,0,23,9,-18,40,-22]),(0x21de2,![30,9,-18,-36,-18,-30,14,0,-16,5,40,3,-14]),(31889,![2,-20,-10,-23,40,17,-33,17,20,-1,-38,27,-34]),(0x92697,![1,-16,13,15,0,32,-19,12,-40,26,-20,-6,29]),(0x173395,![5,26,14,-2,-15,-13,-17,40,-8,-5,1,0,-11]),(0x3657e,![28,17,-25,-20,25,-23,34,1,-36,40,-16,-22,-24]),(0x2b461,![25,-40,-31,-14,24,3,-22,4,18,-8,5,-22,8]),(0x90eb7,![17,22,16,31,37,-40,5,31,20,-32,-35,3,35]),(0x68a66,![16,16,-1,-17,-18,-33,18,7,-1,-23,40,-25,-8]),(0x16b36e3,![1,0,0,1,0,1,2,0,-4,2,-1,-4,3]),(0x56a62,![12,0,-1,8,1,11,18,-1,-40,16,-7,-36,30]),(0x221bece,![1,-4,-3,-2,1,1,-3,0,3,0,1,1,-3]),(0xdf688e,![1,0,1,4,1,-3,-3,4,2,-2,0,2,1]),(0x15b8c8,![7,1,-11,11,-18,-15,8,-5,-2,-7,40,-12,-14]),(74331,![11,-10,23,-5,-35,25,-40,30,-40,22,10,-4,-5])]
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
theorem conclusion : AffineWireTree.Solves t16394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16394

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16394 : AffineWireTree.Solves t16394 goal := N16394.conclusion
theorem solve16393 : AffineWireTree.Solves t16393 goal := N16393.conclusion
theorem solve16392 : AffineWireTree.Solves t16392 goal := N16392.conclusion
theorem solve16391 : AffineWireTree.Solves t16391 goal := AffineWireTree.combine t16391 l16391 goal solve16392 solve16393
theorem solve16390 : AffineWireTree.Solves t16390 goal := AffineWireTree.combine t16390 l16390 goal solve16391 solve16394
theorem solve16389 : AffineWireTree.Solves t16389 goal := N16389.conclusion
theorem solve16388 : AffineWireTree.Solves t16388 goal := AffineWireTree.combine t16388 l16388 goal solve16389 solve16390
theorem solve16387 : AffineWireTree.Solves t16387 goal := N16387.conclusion
theorem solve16386 : AffineWireTree.Solves t16386 goal := N16386.conclusion
theorem solve16385 : AffineWireTree.Solves t16385 goal := N16385.conclusion
theorem solve16384 : AffineWireTree.Solves t16384 goal := N16384.conclusion
theorem solve16383 : AffineWireTree.Solves t16383 goal := N16383.conclusion
theorem solve16382 : AffineWireTree.Solves t16382 goal := AffineWireTree.combine t16382 l16382 goal solve16383 solve16384
theorem solve16381 : AffineWireTree.Solves t16381 goal := AffineWireTree.combine t16381 l16381 goal solve16382 solve16385
theorem solve16380 : AffineWireTree.Solves t16380 goal := AffineWireTree.combine t16380 l16380 goal solve16381 solve16386
theorem solve16379 : AffineWireTree.Solves t16379 goal := AffineWireTree.combine t16379 l16379 goal solve16380 solve16387
theorem solve16378 : AffineWireTree.Solves t16378 goal := AffineWireTree.combine t16378 l16378 goal solve16379 solve16388
theorem solve16377 : AffineWireTree.Solves t16377 goal := N16377.conclusion
theorem solve16376 : AffineWireTree.Solves t16376 goal := N16376.conclusion
theorem solve16375 : AffineWireTree.Solves t16375 goal := N16375.conclusion
theorem solve16374 : AffineWireTree.Solves t16374 goal := N16374.conclusion
theorem solve16373 : AffineWireTree.Solves t16373 goal := AffineWireTree.combine t16373 l16373 goal solve16374 solve16375
theorem solve16372 : AffineWireTree.Solves t16372 goal := AffineWireTree.combine t16372 l16372 goal solve16373 solve16376
theorem solve16371 : AffineWireTree.Solves t16371 goal := N16371.conclusion
theorem solve16370 : AffineWireTree.Solves t16370 goal := N16370.conclusion
theorem solve16369 : AffineWireTree.Solves t16369 goal := N16369.conclusion
theorem solve16368 : AffineWireTree.Solves t16368 goal := AffineWireTree.combine t16368 l16368 goal solve16369 solve16370
theorem solve16367 : AffineWireTree.Solves t16367 goal := AffineWireTree.combine t16367 l16367 goal solve16368 solve16371
theorem solve16366 : AffineWireTree.Solves t16366 goal := AffineWireTree.combine t16366 l16366 goal solve16367 solve16372
theorem solve16365 : AffineWireTree.Solves t16365 goal := AffineWireTree.combine t16365 l16365 goal solve16366 solve16377
theorem solve16364 : AffineWireTree.Solves t16364 goal := N16364.conclusion
theorem solve16363 : AffineWireTree.Solves t16363 goal := N16363.conclusion
theorem solve16362 : AffineWireTree.Solves t16362 goal := N16362.conclusion
theorem solve16361 : AffineWireTree.Solves t16361 goal := AffineWireTree.combine t16361 l16361 goal solve16362 solve16363
theorem solve16360 : AffineWireTree.Solves t16360 goal := AffineWireTree.combine t16360 l16360 goal solve16361 solve16364
theorem solve16359 : AffineWireTree.Solves t16359 goal := N16359.conclusion
theorem solve16358 : AffineWireTree.Solves t16358 goal := N16358.conclusion
theorem solve16357 : AffineWireTree.Solves t16357 goal := N16357.conclusion
theorem solve16356 : AffineWireTree.Solves t16356 goal := N16356.conclusion
theorem solve16355 : AffineWireTree.Solves t16355 goal := AffineWireTree.combine t16355 l16355 goal solve16356 solve16357
theorem solve16354 : AffineWireTree.Solves t16354 goal := AffineWireTree.combine t16354 l16354 goal solve16355 solve16358
theorem solve16353 : AffineWireTree.Solves t16353 goal := N16353.conclusion
theorem solve16352 : AffineWireTree.Solves t16352 goal := N16352.conclusion
theorem solve16351 : AffineWireTree.Solves t16351 goal := N16351.conclusion
theorem solve16350 : AffineWireTree.Solves t16350 goal := N16350.conclusion
theorem solve16349 : AffineWireTree.Solves t16349 goal := AffineWireTree.combine t16349 l16349 goal solve16350 solve16351
theorem solve16348 : AffineWireTree.Solves t16348 goal := N16348.conclusion
theorem solve16347 : AffineWireTree.Solves t16347 goal := AffineWireTree.combine t16347 l16347 goal solve16348 solve16349
theorem solve16346 : AffineWireTree.Solves t16346 goal := AffineWireTree.combine t16346 l16346 goal solve16347 solve16352
theorem solve16345 : AffineWireTree.Solves t16345 goal := N16345.conclusion
theorem solve16344 : AffineWireTree.Solves t16344 goal := AffineWireTree.combine t16344 l16344 goal solve16345 solve16346
theorem solve16343 : AffineWireTree.Solves t16343 goal := AffineWireTree.combine t16343 l16343 goal solve16344 solve16353
theorem solve16342 : AffineWireTree.Solves t16342 goal := AffineWireTree.combine t16342 l16342 goal solve16343 solve16354
theorem solve16341 : AffineWireTree.Solves t16341 goal := AffineWireTree.combine t16341 l16341 goal solve16342 solve16359
theorem solve16340 : AffineWireTree.Solves t16340 goal := N16340.conclusion
theorem solve16339 : AffineWireTree.Solves t16339 goal := AffineWireTree.combine t16339 l16339 goal solve16340 solve16341
theorem solve16338 : AffineWireTree.Solves t16338 goal := N16338.conclusion
theorem solve16337 : AffineWireTree.Solves t16337 goal := AffineWireTree.combine t16337 l16337 goal solve16338 solve16339
theorem solve16336 : AffineWireTree.Solves t16336 goal := AffineWireTree.combine t16336 l16336 goal solve16337 solve16360
theorem solve16335 : AffineWireTree.Solves t16335 goal := N16335.conclusion
theorem solve16334 : AffineWireTree.Solves t16334 goal := N16334.conclusion
theorem solve16333 : AffineWireTree.Solves t16333 goal := AffineWireTree.combine t16333 l16333 goal solve16334 solve16335
theorem solve16332 : AffineWireTree.Solves t16332 goal := N16332.conclusion
theorem solve16331 : AffineWireTree.Solves t16331 goal := AffineWireTree.combine t16331 l16331 goal solve16332 solve16333
theorem solve16330 : AffineWireTree.Solves t16330 goal := N16330.conclusion
theorem solve16329 : AffineWireTree.Solves t16329 goal := N16329.conclusion
theorem solve16328 : AffineWireTree.Solves t16328 goal := AffineWireTree.combine t16328 l16328 goal solve16329 solve16330
theorem solve16327 : AffineWireTree.Solves t16327 goal := AffineWireTree.combine t16327 l16327 goal solve16328 solve16331
theorem solve16326 : AffineWireTree.Solves t16326 goal := AffineWireTree.combine t16326 l16326 goal solve16327 solve16336
theorem solve16325 : AffineWireTree.Solves t16325 goal := AffineWireTree.combine t16325 l16325 goal solve16326 solve16365
theorem solve16324 : AffineWireTree.Solves t16324 goal := AffineWireTree.combine t16324 l16324 goal solve16325 solve16378
theorem solve16323 : AffineWireTree.Solves t16323 goal := N16323.conclusion
theorem solve16322 : AffineWireTree.Solves t16322 goal := N16322.conclusion
theorem solve16321 : AffineWireTree.Solves t16321 goal := AffineWireTree.combine t16321 l16321 goal solve16322 solve16323
theorem solve16320 : AffineWireTree.Solves t16320 goal := AffineWireTree.combine t16320 l16320 goal solve16321 solve16324
theorem solve16319 : AffineWireTree.Solves t16319 goal := N16319.conclusion
theorem solve16318 : AffineWireTree.Solves t16318 goal := N16318.conclusion
theorem solve16317 : AffineWireTree.Solves t16317 goal := AffineWireTree.combine t16317 l16317 goal solve16318 solve16319
theorem solve16316 : AffineWireTree.Solves t16316 goal := N16316.conclusion
theorem solve16315 : AffineWireTree.Solves t16315 goal := N16315.conclusion
theorem solve16314 : AffineWireTree.Solves t16314 goal := AffineWireTree.combine t16314 l16314 goal solve16315 solve16316
theorem solve16313 : AffineWireTree.Solves t16313 goal := N16313.conclusion
theorem solve16312 : AffineWireTree.Solves t16312 goal := AffineWireTree.combine t16312 l16312 goal solve16313 solve16314
theorem solve16311 : AffineWireTree.Solves t16311 goal := AffineWireTree.combine t16311 l16311 goal solve16312 solve16317
theorem solve16310 : AffineWireTree.Solves t16310 goal := N16310.conclusion
theorem solve16309 : AffineWireTree.Solves t16309 goal := AffineWireTree.combine t16309 l16309 goal solve16310 solve16311
theorem solve16308 : AffineWireTree.Solves t16308 goal := AffineWireTree.combine t16308 l16308 goal solve16309 solve16320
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v16282 : Valid t16282 x := by
      refine push_valid 38 t15750 ⟨negLinear l15750, true⟩ x v15750 ?_
      change 0 < evalLinear (negLinear l15750) x
      rw [evalLinear_neg, e15750]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e16282 : evalLinear l16282 x = signedMass w 1619 := eval_mask w 1619 l16282 (by decide +kernel)
    have v16283 : Valid t16283 x := by
      refine push_valid 38 t16282 ⟨l16282, false⟩ x v16282 ?_
      change 0 ≤ evalLinear l16282 x
      rw [e16282]
      exact hpos 1619 (by decide)
    have e16283 : evalLinear l16283 x = signedMass w 1671 := eval_mask w 1671 l16283 (by decide +kernel)
    have v16284 : Valid t16284 x := by
      refine push_valid 38 t16283 ⟨l16283, false⟩ x v16283 ?_
      change 0 ≤ evalLinear l16283 x
      rw [e16283]
      exact hpos 1671 (by decide)
    have e16284 : evalLinear l16284 x = signedMass w 4819 := eval_mask w 4819 l16284 (by decide +kernel)
    have v16285 : Valid t16285 x := by
      refine push_valid 38 t16284 ⟨l16284, false⟩ x v16284 ?_
      change 0 ≤ evalLinear l16284 x
      rw [e16284]
      exact hpos 4819 (by decide)
    have e16285 : evalLinear l16285 x = signedMass w 3275 := eval_mask w 3275 l16285 (by decide +kernel)
    have v16305 : Valid t16305 x := by
      refine push_valid 38 t16285 ⟨negLinear l16285, true⟩ x v16285 ?_
      change 0 < evalLinear (negLinear l16285) x
      rw [evalLinear_neg, e16285]
      exact neg_pos.mpr (hneg 3275 (by decide))
    have e16305 : evalLinear l16305 x = signedMass w 1444 := eval_mask w 1444 l16305 (by decide +kernel)
    have v16306 : Valid t16306 x := by
      refine push_valid 38 t16305 ⟨l16305, false⟩ x v16305 ?_
      change 0 ≤ evalLinear l16305 x
      rw [e16305]
      exact hpos 1444 (by decide)
    have e16306 : evalLinear l16306 x = signedMass w 1731 := eval_mask w 1731 l16306 (by decide +kernel)
    have v16307 : Valid t16307 x := by
      refine push_valid 38 t16306 ⟨l16306, false⟩ x v16306 ?_
      change 0 ≤ evalLinear l16306 x
      rw [e16306]
      exact hpos 1731 (by decide)
    have e16307 : evalLinear l16307 x = signedMass w 1223 := eval_mask w 1223 l16307 (by decide +kernel)
    have v16308 : Valid t16308 x := by
      refine push_valid 38 t16307 ⟨l16307, false⟩ x v16307 ?_
      change 0 ≤ evalLinear l16307 x
      rw [e16307]
      exact hpos 1223 (by decide)
    exact solve16308 x (fun j => hw.nonneg _) (weights_mass w hw) v16308
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
