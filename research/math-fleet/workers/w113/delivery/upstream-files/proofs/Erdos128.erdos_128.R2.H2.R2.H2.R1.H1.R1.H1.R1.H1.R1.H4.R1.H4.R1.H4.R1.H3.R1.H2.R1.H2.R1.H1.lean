import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17625 := AffineClosure.negative t17513 l17513
def l17625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17626 := AffineClosure.positive t17625 l17625
def l17626 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t17627 := AffineClosure.positive t17626 l17626
def l17627 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17653 := AffineClosure.negative t17627 l17627
def l17653 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17654 := AffineClosure.positive t17653 l17653
def l17654 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t17655 := AffineClosure.positive t17654 l17654
def l17655 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17656 := AffineClosure.positive t17655 l17655
def l17656 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17657 := AffineClosure.positive t17656 l17656
def l17657 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17658 := AffineClosure.positive t17657 l17657
def l17658 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17659 := AffineClosure.positive t17658 l17658
def l17659 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t17660 := AffineClosure.positive t17659 l17659
def t17661 := AffineClosure.negative t17659 l17659
def l17661 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17662 := AffineClosure.positive t17661 l17661
def t17663 := AffineClosure.negative t17661 l17661
def t17664 := AffineClosure.negative t17658 l17658
def t17665 := AffineClosure.negative t17657 l17657
def l17665 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17666 := AffineClosure.positive t17665 l17665
def t17667 := AffineClosure.negative t17665 l17665
def l17667 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17668 := AffineClosure.positive t17667 l17667
def t17669 := AffineClosure.negative t17667 l17667
def t17670 := AffineClosure.negative t17656 l17656
def l17670 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17671 := AffineClosure.positive t17670 l17670
def t17672 := AffineClosure.negative t17670 l17670
def l17672 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17673 := AffineClosure.positive t17672 l17672
def t17674 := AffineClosure.negative t17672 l17672
def t17675 := AffineClosure.negative t17655 l17655
def l17675 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17676 := AffineClosure.positive t17675 l17675
def l17676 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17677 := AffineClosure.positive t17676 l17676
def t17678 := AffineClosure.negative t17676 l17676
def l17678 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17679 := AffineClosure.positive t17678 l17678
def t17680 := AffineClosure.negative t17678 l17678
def t17681 := AffineClosure.negative t17675 l17675
def l17681 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17682 := AffineClosure.positive t17681 l17681
def l17682 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17683 := AffineClosure.positive t17682 l17682
def l17683 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17684 := AffineClosure.positive t17683 l17683
def l17684 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t17685 := AffineClosure.positive t17684 l17684
def t17686 := AffineClosure.negative t17684 l17684
def l17686 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t17687 := AffineClosure.positive t17686 l17686
def l17687 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17688 := AffineClosure.positive t17687 l17687
def t17689 := AffineClosure.negative t17687 l17687
def l17689 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17690 := AffineClosure.positive t17689 l17689
def t17691 := AffineClosure.negative t17689 l17689
def t17692 := AffineClosure.negative t17686 l17686
def t17693 := AffineClosure.negative t17683 l17683
def t17694 := AffineClosure.negative t17682 l17682
def l17694 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17695 := AffineClosure.positive t17694 l17694
def t17696 := AffineClosure.negative t17694 l17694
def l17696 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17697 := AffineClosure.positive t17696 l17696
def t17698 := AffineClosure.negative t17696 l17696
def t17699 := AffineClosure.negative t17681 l17681
end W113Vega13.C00

namespace W113Vega13.C00.N17660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x112489234f8bcc38,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3740213219dc8ba4,0x1001010210001,[.raw 2 0x1f77dfd 21 0x137020a3b0f360530052e052c081e021d140b1411]⟩,⟨2,0x90ff1630c667383c,0x1001010110002,[.raw 2 0x1f775ff 21 0x137020a3b0f360530052e052c081f021d140b1411]⟩,⟨2,0x925876a5cc71f028,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x33d4f6e6d777c864,0x1001012010011,[.raw 2 0x1f77df5 10 0x13a0201360134012d06]⟩,⟨2,0x23adfba997c43618,0x1001100111200,[.raw 2 0x1f5f57f 23 0xa3b0a360535052c0a22021d061802110a0b1413012d02]⟩,⟨2,0x3ee82b8654031958,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3d21ab377cc354,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1c9ceef07436b54,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x139e717e97ff6e8c,0x1001001011012,[.raw 2 0x1f7dd77 18 0x13b020137013601350134012d0224020b0e]⟩,⟨2,0x151141078266cb0c,0x110101001112,[.raw 2 0x35ddf57 21 0xa3b0f360530052e052c081f021d140b1411013702]⟩,⟨2,0x29fd29ca1e16ba6c,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020a3b0a360535052c0a22021d061802110a0b1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17660.length) := [(0x60f49388e6ac0df5c,4,54),(0x2957a4730843b6d8,7,14),(0x6b446deb8293d5d8,7,18),(0x1430ba0db0fc9d8c,7,39),(0xffc9704cdbaa564,7,40),(0x4585aada99b7487f0,7,54),(0x19c32f970ac744988,11,13),(0xb05bd01176ab7c00,11,15),(0xc5c2f5e7a23411e8,11,17),(0x36060bc3a22479b04,11,24),(0x5bf25ba5eea98cb8,11,29),(0x2a4c516c496d5eb60,11,33),(0x1df89739354efab8,13,53),(0xabcb1b53c6ccd8bc,13,59),(0xd2a451f86add2080,14,36),(0x5e4379180934853c,14,57),(0x5959d8e12835d3c0,14,58),(0x6b60b00a4a5ebe44,15,46),(0x3b98ef8a351ec638,15,52),(0x3ce9e8bfdbf9d60c,15,53),(0x13d4babe079669dbc,15,54),(0x45be42690a6ee27c,15,59),(0x2db402289086f384,16,47),(0x83fdea35f230ffa4,16,55),(0x70a015f7816e2dd8,18,36),(0x1c882e7ded225cfc,18,47),(0x536e091c59d1a,24,29),(0x22b8b3e22f721b9f0,24,34),(0xed86b29a6d50ee7d,24,44),(0xe31a0d611dff578d,24,46),(0xf06b7798263df639,24,48),(0x55f677ff2b3d0d80,24,53),(0x1359f4070a5732a13,24,54),(0xe13c085e6469da0,24,55),(0x22f62eb00f8539f9e,24,59),(0x31a83b431d07e534,25,47),(0xe9da446339c1f944,25,55),(0x70a1df0a18fec568,29,44),(0xe3f20adbb624a658,29,52),(0x16b78a63a28788e74,29,53),(0x16444f8ec0f74768,29,59),(0x4b8408c4bd7396c8,31,45),(0xa59bd0213792ecfc,31,53),(0x8f057cf056daa4,32,52),(0x59b563d661258f28,33,53),(0xf541526fe87618a8,33,59),(0x1f8c11fc4e8a75624,34,44),(0xf6518644fda7a60,35,39),(0xc0ec8e8f3aee568c,35,47),(0x298661b117b2759c,36,39),(0xbafde55d18dc944,36,40),(0xff533948b04644b8,36,46),(0x1338c03b46e66ae7c,36,54),(0xf67667fe81d2578,38,52),(0xc91fede243ad6f4,38,53),(0x18293b8998dd55ec,39,45),(0x35c247b9287f235e,39,47),(0x1f4c71fb5c1ccd08,39,55),(0x90b774da301d042,40,47),(0xf47a76817cc5b38,40,55),(0x783e32da2276578,42,47),(0xb423e35dfa60dd94,44,44),(0x9cf75415ebfa98b4,44,47),(0xeb0bc1256cd062c8,44,48),(0x9ac0c01d3d7b8132,44,51),(0xfa3c3bf66cdbb52a,44,54),(0x5a6f66d881fa4f76,45,45),(0x2ebb94acb8d92e758,45,55),(0x227fbb278e275480,45,58),(0x4a80ba18a585bffe,46,57),(0xd31760a7bea038ca,46,58),(0xe44bc850bcd0812a,47,54),(0x273dfbf1f04de74c4,47,55),(0x5a00a3014e801dc4,47,57),(0xe741557abab496a6,54,58),(0x3782c044f2fc04ca0,55,55),(0x14ec4f5b02228319c,55,57),(0xafa70c664aa69910,57,57),(0xb98c2ac481d9588a,57,58),(0x2431ffb1030e6550,57,59)]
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
theorem conclusion : AffineWireTree.Solves t17660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17660

namespace W113Vega13.C00.N17662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x97aca26e6feb9064c6e,0x1100100111200,[.raw 2 0x17df57f 8 0x13c020135020604]⟩,⟨2,0x18a938aa7c8ae9133b66,0x1100100121100,[.raw 2 0x17df75f 10 0x13c02013b0138013306]⟩,⟨2,0x7196be9e7551b88cb936,0x1020110101100,[.raw 2 0x1fd775f 10 0x13b0138013606013002]⟩,⟨2,0xa491ae02125316defd5a,0x1001010210001,[.raw 2 0x1f77dfd 12 0x1370201360134012d020108]⟩,⟨2,0x14b5564bce7039d7d678,0x1020110100100,[.raw 2 0x1fd77df 14 0x13b013a01360601390134013306]⟩,⟨2,0x26bae8b82e243ea730dc,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,0x136d8e424a89d19d545e,0x1100110121100,[.raw 2 0x17d775f 10 0x13c013b013806013302]⟩,⟨2,0x1473356a7438ded76d84,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f020137013601340130012d02240c]⟩,⟨2,0x730ffa9d38c8b4a757d6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c267c24949a61e921e8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013c02]⟩,⟨2,0x5898b0e52a7613e29172,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013c013b0133020308]⟩,⟨2,0x91d9c7ea3c2cfd8bf84,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0135013106012d02]⟩,⟨2,0x38b77136620b391e21dc,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13a02013b020304]⟩,⟨2,0x138267addd31b8bdcbae,0x1001012010011,[.raw 2 0x1f77df5 10 0x13a0201360134012d06]⟩,⟨2,0x24c2b5f09b132d5e470e,0x1110010001211,[.raw 2 0x15f7f75 10 0x1390201350131012c06]⟩,⟨2,0xf52247d97a74cf922d2,0x1120010001111,[.raw 2 0x17f7f55 10 0x13902013b0133013106]⟩,⟨2,0x205af9d72e033fb458dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x24bd5088dbf0e068132c,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1310201350224020b06]⟩,⟨2,0x361eef1c1f03a08d7bce,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17662.length) := [(0x392635e89ca819965948,3,40),(0x1cae08d5ca8cf1ae6780e,3,55),(0x2c2b12644647df350b53e,7,46),(0x5b8379dd53ca280a0574,13,46),(0x4f2f8fa80cf2cdeff80c,14,58),(0x1be8433ef7fd7227bb20,15,46),(0xb21a6bd7e765e1b8fd82,15,54),(0x9f5f8a6565a6a4dd947a,16,46),(0x60e4c02b15c33d3d5ec2,16,47),(0x7f73beebd24abcf22f0c,16,54),(0x112950eb8d1741acafda8,17,36),(0xc9e88a8c442b21c931e6,17,47),(0x9d41a590c761310cc0a,17,51),(0x4905a2cdc274b7731ac4,18,24),(0x17ab40dba28b391dbcf80,18,55),(0xaf85ac96432e04fbfa70,18,58),(0x12737e42932820c4ad80,19,24),(0xd8326948d23021219d74,19,58),(0x84593b57fd67762bc162,21,47),(0x90e6164dfbc732802da4,22,36),(0x633a7caab97c54962b26,23,47),(0x2edaa76a756a4e583740,23,51),(0x3b1b7023b5243b9b94c4c,24,35),(0x305d03ef711f920489150,24,36),(0xaafc7457cf051a7f7d6e,24,46),(0x2992a97e11799ca47bc0,24,51),(0x10121a575096bedcf1a84,24,57),(0x12284f510b6f84b400ce2,25,47),(0x173515535a686c1a1921e,25,54),(0x6bacdae5cee2f7b3c324,27,36),(0x470f67d968db0a106e78,28,36),(0x3a40a51a1f687573635c,29,29),(0xbc8c64c016ff277cb806,29,44),(0x803cd118b55324254562,29,52),(0x7579931e86006b379528,29,53),(0x9c8957eee3dabbf7db4a,30,54),(0x1212394e10015ce3da640,31,34),(0x9ebbf0181c362244b790,31,35),(0x517eeb32aca7b98b8d7c,31,59),(0x2c9fb1341a2325518790,33,36),(0x7ab4ff5910cb2a756c8,35,39),(0xc8c097b3833c72806fcc,35,54),(0x1587eb53a72a3eceaafb8,36,53),(0xbc08f848fcfc7ecaf84,38,47),(0x132e318330c9262ea501,38,51),(0x1b15ff5de8b1c3b00180,39,47),(0x72bacb848875a63f8e7,39,51),(0x18d7c0b24f6a16d21cec,39,52),(0x8bbee4d6e018cb4310f,40,54),(0x7ae79177ba2c16ff4de,40,55),(0x12eba44cb1371c05096c,41,53),(0x80c3a006f3bb96a3816d,43,53),(0x2568735f2219a3ba42a50,43,55),(0x9bc918e399f812412381,44,51),(0xabd7d0231a0cc46340b8,44,52),(0x1c2854663fb0226245c22,45,45),(0x10768ee97638235ddeecb,46,55),(0xd02d2d80af31909d73ae,46,59),(0xd9e64f330353529df4ef,47,54),(0x12a7094f7d63e94a9954e,49,51),(0x34dc7cd7b2958838e0bbe,51,58),(0x784465bbf3863eff08cf,52,59),(0x603361e04bc16bea2178,53,55),(0x6ad5f70f6d2f2d5a2ca4,53,57),(0x7ca2671d3817bcdeefc7,54,54),(0xe4b5714d825830bdd760,54,55),(0x51778cac98c17165b74c,54,56),(0x1f6a18c4379224d01a0e3,55,55),(0x173b43bef9010d1624d84,55,57),(0x10a6f131989aff252be03,56,57),(0x17eed3012766f688f9802,57,57),(0x1a8019e493b93325dcd9b,57,58),(0x24f1ef042758e01117a40,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17662

namespace W113Vega13.C00.N17663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x180be17c9e66dbbe19c2,0x11012000011,[.raw 2 0x3d77ff5 10 0x13c0201390131012c06]⟩,⟨2,0x27026a88751d1b661e24,0x1020110101100,[.raw 2 0x1fd775f 10 0x13b0138013606013002]⟩,⟨2,0x22e7c7a1b0874a3e840c,0x21011000011,[.raw 2 0x3f75ff5 10 0x13c020136020b020406]⟩,⟨2,0x16f63c7a084f6260302c,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02053c053b0a3705360a30052d1e240a230420021d04121417]⟩,⟨2,0x160154920b29d403bb7a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x12e5bd4a63cf4a822c58,0x120110101100,[.raw 2 0x37d775f 10 0x13b0203040133020c04]⟩,⟨2,0x3774e70af22dc7d89df4,0x1001010210001,[.raw 2 0x1f77dfd 12 0x1370201360134012d020108]⟩,⟨2,0x616276db42094e2a2d0,0x1001010211001,[.raw 2 0x1f77d7d 16 0x137020304013c0136012c020b02010a]⟩,⟨2,0x9f829bb3403f7fad5c6,0x1120100111100,[.raw 2 0x17df55f 10 0x136020b020406013c02]⟩,⟨2,0xf04ae2bab7aa07a4a84,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x130d97e00ed8409a4792,0x1110010001211,[.raw 2 0x15f7f75 10 0x1390201350131012c06]⟩,⟨2,0x1064e0169c65acfa197a,0x1101110200,[.raw 2 0x3f5d5ff 10 0x1350131012c06013902]⟩,⟨2,0x852a7c6f0bc0312162,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x14cde595d1002aec43ca,0x1001012010011,[.raw 2 0x1f77df5 10 0x13a0201360134012d06]⟩,⟨2,0x12d86c86fb073025a612,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x4e6a973ed8a0e070204,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x20cccf2c19d853a88b2,0x110101210001,[.raw 2 0x35dddfd 27 0x53c053b0a3705360a30052d1e240a230420021d04121417012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17663.length) := [(0xe38666a54f77a5c2550,1,17),(0xd3df8565fb64c92f2ce,3,40),(0x715fe00fa3b1046d058,13,33),(0x2897fe993714c4742f62,13,46),(0x1d85e1396dff6808d868,14,57),(0x41eff98a2a8530f87ace,14,58),(0xeb75338226721d5dae4,15,36),(0x1d6a30592a464b49b232,15,46),(0x90827b711ac97c608d98,15,54),(0x58643450d1532cc51074,15,57),(0xecec1c352719ccbeda4,16,31),(0x426385e3aad5a9175596,16,44),(0x395f5a76de8c777494c8,16,46),(0x437f304ee2d6f0a10982,16,53),(0x4cb38b7b0f7ba1340188,16,54),(0x29dea5092d235016ba0,17,35),(0x9eacbecb0cefe1bdedf0,17,36),(0x35195b11907324ad99b2,17,44),(0x4fddae473db5b2ecd24,17,47),(0x162c6f0cd716575c9e2,18,49),(0x57fb17a9f6f8b8c7a4e,18,52),(0xb33ce20cbc8ca9a58a8,18,54),(0x7e077bb98fc07c7fd334,18,55),(0x178a38c1d2e0b7657cac,19,24),(0x3c3a3b0cc1867c94e6b6,19,58),(0x4c85ccc8ba012467838c,20,36),(0x25728a188dc57ad6c196,21,57),(0x330335a74c73bd58dd5c,22,36),(0xea573e2e4078fe00792,23,47),(0x14157d4dce91beaeb88,23,54),(0xa71be597cb8b4790844,24,25),(0xfdebcd7e9ddfb14a0744,24,35),(0x3f8c8847228caac23450,24,36),(0x423954cdad2f5854310c,24,46),(0x6ebe01aa07485f911446,24,51),(0x54782381d8f2f04f5294,25,47),(0x6aad2a6751df28b0b6f4,25,54),(0x30a110a9ad4da6b89a02,25,57),(0x23db43cb9eedc1b9a0a8,26,57),(0x51fbd76543bbb67c1538,26,58),(0x217704449a642924069c,29,29),(0x474be43a17b7312d254,29,31),(0x11971572250548787664,29,44),(0x5f686469c0ce5031d42,29,52),(0x5238f16a6ce123a20050,29,58),(0x2dbd4e562ab5e9276e0c,31,34),(0x14869f9cee53e4d119e4,31,48),(0x829707aee666339a9610,31,55),(0x174863107933de1a13ce,31,57),(0x2cd14a66864a1266b534,32,44),(0x35ffe544ce153ddd9872,32,54),(0xdfc1fca15ffa3a15e9e,33,44),(0x1fd3f38ced52172f2432,33,57),(0x1e4ca36bc2bcd2cc88ca,33,58),(0xa24f9265943bbce0048,36,38),(0x8a47e7746aca6aa54d4,36,42),(0x82bb8fcd6cc2218df2d4,36,54),(0x396d2f530a104a948b5,38,51),(0x8e78ff0b07d00ac0956,39,44),(0x13f504848ddd58b94034,39,47),(0x6bffdcc13fa6453d39b,39,51),(0x953abdb43be9b8c2252,39,52),(0x6ff13813e1bf9e60b0c,40,60),(0x20747879d5b24262af5,42,47),(0x40b640ce90c16a91613b,44,48),(0x181e9bce2209b2d919cc8,44,51),(0x66347140a98f8cd7aae3,44,54),(0x1f02a0bb322e55000d83,46,55),(0xa07668119a9bbaaa8a7b,46,59),(0x56992b76b634bfd8509a,52,52),(0x10b0bcf25ec966ed30385,53,60),(0xf9a2b7e5c4a6fe618b2d,54,56),(0x1308da62972f8dc8bee40,55,55),(0x49327656144cd774853,59,60),(0xcbb6989b8c9ba3a742a2,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17663

namespace W113Vega13.C00.N17664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,31573,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,3920,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1e207,0x1001010201110,[.raw 2 0x1f77f57 33 0x12f025f3a553705365f330f30552d142c0329012801d22414231a20201201be1b]⟩,⟨2,0x2f738,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13702283a05341e330531142f0a2c0327462450231421081f021906135f1b]⟩,⟨2,0x2bc7d,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020404]⟩,⟨2,0x3befb,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,1941,0x1110010001211,[.raw 2 0x15f7f75 10 0x1390201350131012c06]⟩,⟨2,910,0x110101201110,[.raw 2 0x35ddf57 31 0x283a05341e330531142f0a2c0327462450231421081f021906135f1b013702]⟩,⟨2,0x1c44c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,23876,0x1021011010011,[.raw 2 0x1f75df5 19 0x5330a2b022102190218020f020d0f0f013a02]⟩,⟨2,79409,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17664.length) := [(2929,0,0),(5968,0,1),(5087,0,2),(6302,0,3),(5343,0,4),(6566,0,5),(6522,0,6),(5357,0,7),(6680,0,8),(6693,0,9),(6157,0,10),(5652,0,11),(6114,0,12),(3186,1,1),(6902,1,2),(5803,1,3),(6710,1,4),(5585,1,5),(5660,1,6),(6190,1,7),(5893,1,8),(5742,1,9),(5949,1,10),(6402,1,11),(6243,1,12),(3100,2,2),(6522,2,3),(6571,2,4),(5989,2,5),(6619,2,6),(4960,2,7),(6366,2,8),(6132,2,9),(6293,2,10),(5439,2,11),(5806,2,12),(3085,3,3),(6315,3,4),(5979,3,5),(5958,3,6),(6816,3,7),(5448,3,8),(5518,3,9),(6188,3,10),(6220,3,11),(5668,3,12),(0x519030,3,36),(0x2c301,3,52),(0x58391,3,56),(3471,4,4),(5792,4,5),(6323,4,6),(5307,4,7),(6154,4,8),(5902,4,9),(6191,4,10),(5717,4,11),(5915,4,12),(3087,5,5),(5896,5,6),(6753,5,7),(5762,5,8),(5940,5,9),(6036,5,10),(6302,5,11),(5987,5,12),(2870,6,6),(7061,6,7),(5394,6,8),(5521,6,9),(6073,6,10),(6434,6,11),(5834,6,12),(2543,7,7),(6586,7,8),(6632,7,9),(6443,7,10),(5207,7,11),(5638,7,12),(0x162206,7,46),(0x9b1fb,7,57),(0x1e06ae,7,58),(3034,8,8),(6053,8,9),(5670,8,10),(6693,8,11),(6658,8,12),(3078,9,9),(5751,9,10),(6614,9,11),(6588,9,12),(3086,10,10),(6083,10,11),(5784,10,12),(2838,11,11),(6262,11,12),(0x4a3e4,11,54),(3382,12,12),(0x2a3b2c,12,47),(0xca349,12,56),(0x3b31b,13,46),(34117,13,53),(57319,13,54),(37776,13,57),(0x19d2f,14,47),(15194,15,57),(0x1d709,16,47),(0x1c12d,18,24),(0x3aa41,18,36),(0x6b1e4,18,55),(10290,19,24),(13277,23,36),(10092,24,25),(0x196ff7,24,35),(0xf5bc4,24,36),(0x2d2bd,24,46),(0x1cb30,24,47),(0x7bfd1,24,51),(0x5a4d1,24,57),(0x1e52e,25,47),(9646,25,53),(0x9def9,26,36),(0x31358,29,44),(16831,29,51),(67866,29,53),(0x1e6b3,31,36),(0x48a90,31,51),(0x25e87,31,55),(0x6b3f9,32,36),(0x988ac,32,58),(61751,34,56),(0xe38b0,35,56),(0x237969,35,58),(0x1b82f3,36,44),(0x183852,36,47),(0x2a024b,36,54),(0x67b25,36,55),(0x8decd,36,57),(0x182912,36,58),(1554,38,58),(21250,39,47),(4674,42,47),(0x2c8c3,43,53),(0x29ff7,43,55),(77939,44,44),(0x6710e,44,45),(0xcf20c,44,47),(0x94a14,44,51),(0xa2c47,44,52),(45729,44,56),(0x6405f,45,53),(0x24cbe,45,57),(0x37538,46,55),(0xbb87a,47,47),(0xb40bb,47,54),(0x129b40,48,56),(0x1996e,51,53),(0x96e6f,52,54),(0x13c065,52,56),(0x16e112,54,55),(0xc6def,54,56),(0x5d08d,55,55),(0xdb31d,55,56),(54934,55,57),(0xc5ff4,56,57),(88205,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71,![3,-24,-10,28,-15,20,21,28,-29,-17,19,-15,-40]),(555,![26,-23,-35,-12,-40,15,-6,11,13,21,-8,10,17]),(0x25806,![0,2,0,-1,0,-1,-1,1,2,2,-1,0,-4]),(55930,![3,-1,3,-2,1,-1,-3,4,-2,-2,-1,2,1]),(431,![26,-15,25,-17,11,-13,-25,40,-21,-18,-8,25,5])]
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
theorem conclusion : AffineWireTree.Solves t17664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17664

namespace W113Vega13.C00.N17666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15074fe09cc3c,0x1001010110002,[.raw 2 0x1f775ff 21 0x13702143a19360a2e052d052c02200c1f061d2311]⟩,⟨2,0x8b6e8c5d4044,0x1001010210001,[.raw 2 0x1f77dfd 19 0x137020a3a0f360530052e052c081e021d140f]⟩,⟨2,0xfd451a2cd4dc,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x552364156c78,0x1120110101100,[.raw 2 0x17d775f 10 0x136020b020706013302]⟩,⟨2,0x4e095d7256fc,0x1101002011011,[.raw 2 0x177fd75 12 0x13a0201390136012d020708]⟩,⟨2,0x2eaa9a957930,0x1001100111200,[.raw 2 0x1f5f57f 25 0x143a193605350533052e0a2c0a22041d0e1802112815012d02]⟩,⟨2,0x7f203ba836f4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4c00b403964,0x110101001112,[.raw 2 0x35ddf57 21 0x143a19360a2e052d052c02200c1f061d2311013702]⟩,⟨2,0x6e1a78274198,0x21011010011,[.raw 2 0x3f75df5 10 0x1330207040136020b04]⟩,⟨2,0x226cefbf62f4,0x110101201110,[.raw 2 0x35ddf57 19 0xa3a0f360530052e052c081e021d140f013702]⟩,⟨2,0x7dd2d5fb5fb0,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d02143a193605350533052e0a2c0a22041d0e1802112815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17666.length) := [(0x51eaa91f18a38,3,13),(0x314b15ada8e28,7,18),(0x89ba9170a0,7,40),(0x152ae9d92d7c8,7,54),(0x2935dafc3558,11,15),(0x11c45412b2840,11,30),(0xfc93a98c5c00,11,32),(0x2390477cf15f0,11,33),(0x3882a70ea335c,11,56),(0x15bcd865cf174,13,45),(0x17ea85831f3c8,13,46),(0x2ed6cc09c258,13,52),(0x176c0eb1ded6c,13,53),(0x201505d8e5e08,13,54),(0xb8a3973c852c,13,57),(0x26383ecb12fe4,13,58),(0x29f4bf24c2d4c,14,36),(0x325431676d5b4,15,54),(0x11562750d6cc0,15,57),(0x44fd76356b24,16,45),(0x3c22c2565218,16,47),(0x5b57019ba678,16,57),(0x2fd50b063e790,18,36),(0x28942cf5d1e0,18,56),(0x5dd5b1bdfd08,24,32),(0x3f1574c2d4ab8,24,34),(0x21c145e009654,24,35),(0x56633dc40400,24,44),(0x2042bfe086622,24,46),(0xfedb5ae0ce50,24,48),(0x2e9e47b91f22,24,51),(0x4216c4a1c51c4,24,53),(0x214b587ea4418,24,54),(0x24de074bcb0ca,24,57),(0x6de3e26f23702,24,58),(0x1212d55fa740,25,55),(0x7bfd100202cc,29,44),(0x17ba3a6de9538,29,53),(0x14cc76cbd02f0,29,57),(0x103ea8171dbb0,30,57),(0x1e063cd622c18,31,53),(0x4ced63d884fa,32,44),(0xe8afe2733e,32,58),(0x237b3a8b5e6a,33,44),(0x248f8ae1600fc,33,53),(0xa7fb4b94b36e,33,58),(0x20481ce48fb9c,34,44),(0x33abd11c59f0c,35,47),(0x1607419db58,36,40),(0xdfb4cef527b88,36,47),(0x1f2dc91aec1be,36,52),(0x9351c92339c7a,36,54),(0x6328d726f44c8,36,55),(0x54b26d01224,38,53),(0x10a7dc8b0c78,39,45),(0x8dcabd5b6a72,39,47),(0x4876607fc7b2,39,55),(0x8e322c4e246,41,45),(0x58fffd6848a,42,47),(0x5250cf4fc01e0,43,45),(0xe1d4ca7e5708,43,55),(0x2764a8e34d112,44,44),(0x7c1c4f242ab0,44,47),(0xf07f57d54b08,44,48),(0x17bdd2b2b3c9f,44,53),(0x550d455a7c392,44,54),(0x429d5a8abc9bb,44,58),(0x8d1f6ec035da,45,46),(0x4105bd2bb1f60,45,47),(0x5e0267dd76980,45,55),(0x5b27281b49410,47,54),(0xb1b3a32d70f86,47,55),(0x2b1ea1543197c,51,57),(0x2e7ffd647d36a,51,58),(0x1e27fb7fc8d82,53,57),(0x1e78092348dab,53,58),(0x2f12ad69c2008,54,55),(0x72481312d2890,54,56),(0xc3cddcaf255c6,55,55),(0x278777a1d6d90,57,57),(0x4fc11b26ec679,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17666

namespace W113Vega13.C00.N17668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24dc2,0x1001010210001,[.raw 2 0x1f77dfd 12 0x1370201360134012d020108]⟩,⟨2,77171,0x20110101100,[.raw 2 0x3fd775f 10 0x13a0203040130020c04]⟩,⟨2,40753,0x1120100111100,[.raw 2 0x17df55f 10 0x136020b020406013b02]⟩,⟨2,0x23dcd,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b020136020b020406]⟩,⟨2,80858,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,29207,0x110101201110,[.raw 2 0x35ddf57 12 0x1360134012d020108013702]⟩,⟨2,0x1c4db,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x1aa94,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,10,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,83928,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f02053b0a3a0a3705361430052d28240a23042006120a0b1917]⟩,⟨2,59916,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012d020c020306]⟩,⟨2,99683,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c04012d020304]⟩,⟨2,5467,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17668.length) := [(539,0,0),(3582,0,1),(1824,0,2),(1784,0,3),(2253,0,4),(2359,0,5),(2398,0,6),(1654,0,7),(3187,0,8),(3086,0,9),(3089,0,10),(2411,0,11),(2076,0,12),(710,1,1),(3377,1,2),(3073,1,3),(3088,1,4),(2360,1,5),(2882,1,6),(2431,1,7),(1514,1,8),(1635,1,9),(2081,1,10),(2353,1,11),(3571,1,12),(0x17715b,1,44),(1344,2,2),(1974,2,3),(2892,2,4),(2071,2,5),(2044,2,6),(2172,2,7),(2798,2,8),(2720,2,9),(2536,2,10),(2532,2,11),(2461,2,12),(0xbaa97,2,36),(1064,3,3),(1934,3,4),(2505,3,5),(2190,3,6),(2426,3,7),(2927,3,8),(2850,3,9),(2841,3,10),(2571,3,11),(1783,3,12),(0x1945d,3,15),(0x78aec,3,24),(9154,3,38),(0x1a67b6,3,54),(0x11f215,3,55),(81341,3,57),(0x64951,3,58),(1422,4,4),(1965,4,5),(1875,4,6),(2230,4,7),(2413,4,8),(2463,4,9),(2943,4,10),(2349,4,11),(2577,4,12),(1336,5,5),(2481,5,6),(2713,5,7),(2611,5,8),(2635,5,9),(2515,5,10),(2519,5,11),(1982,5,12),(958,6,6),(2896,6,7),(2715,6,8),(2648,6,9),(2861,6,10),(2579,6,11),(1569,6,12),(924,7,7),(2636,7,8),(2638,7,9),(2706,7,10),(2320,7,11),(2763,7,12),(915,8,8),(1982,8,9),(2399,8,10),(2332,8,11),(3021,8,12),(1014,9,9),(2354,9,10),(2361,9,11),(2844,9,12),(742,10,10),(2578,10,11),(2691,10,12),(1280,11,11),(2653,11,12),(0x1fbce,11,15),(52549,11,24),(0x76ff0,11,36),(0x11ef9c,11,44),(0x5007e,11,45),(0x1105f6,11,51),(0x308e2,11,54),(0x63938,11,55),(0x2b188f,11,56),(0x2046e3,11,58),(817,12,12),(0xb71ad,12,26),(0x902ad,12,54),(0x86c8e,12,55),(0x7ba38,15,36),(0x48f97,15,54),(0x5adff,16,47),(0x38e43,17,36),(42819,18,24),(89351,18,44),(80678,18,47),(0x6abb5,18,55),(73380,19,44),(0x2031a1,24,35),(0x1383e1,24,36),(0x403ec,24,46),(0x412c3,24,48),(0x2c7e1,25,47),(672,33,38),(34617,33,44),(94201,33,45),(0x64d0f,33,56),(59629,34,36),(0xb2143,34,45),(0x28608,34,47),(0x1a8ec,35,44),(0x1bed0,35,47),(0x1031bf,35,54),(0xd2b5c,36,44),(0x1e436e,36,48),(26852,36,50),(0xbbea2,36,53),(0x44d2cc,36,54),(0x89d05,36,55),(221,38,54),(10649,39,51),(9257,40,47),(0x70aef,43,47),(0x80b7e,44,48),(0x1909c1,44,54),(0x2fab9,45,48),(0x34cc3,46,57),(0x899e2,46,58),(0x592bf,47,47),(94606,47,49),(0x4ccd9,47,54),(0x3d636,47,57),(0x59b03,50,55),(0x313c7,52,54),(0x8e0fb,53,56),(0x4a21b,53,59),(0x33721,54,55),(0xb3e67,54,56),(0x540e3,55,55),(0x44331,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![0,22,34,-16,40,-26,-19,-11,-4,-7,1,0,22]),(320,![36,-40,17,23,10,5,17,7,-25,-21,-17,-3,26]),(1068,![34,8,5,-2,0,-9,-29,40,1,-3,-11,9,-34]),(1818,![1,-9,10,-4,-18,-1,-17,0,-16,-11,40,-6,1]),(3255,![10,-7,-14,-16,6,-1,-5,2,4,7,-2,-40,4])]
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
theorem conclusion : AffineWireTree.Solves t17668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17668

namespace W113Vega13.C00.N17669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x5662fa24e5903671d3a48,0x1100100111200,[.raw 2 0x17df57f 25 0x13b020a390a3805360f35052e052d052b0420021f040e1915]⟩,⟨2,0x1a5d430e9f327f815c01d4,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b013a013806013002]⟩,⟨2,0x7b7949475764247f4740c,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x19179170306e13f123789a,0x20110101100,[.raw 2 0x3fd775f 10 0x13a0203040130020c04]⟩,⟨2,0x33d8a6cac29d858e1ea5a,0x1120110101100,[.raw 2 0x17d775f 10 0x136020b020706013302]⟩,⟨2,0x6f1a4bf94147a4e7a8bb2,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x1e367c8ca01986b720ce0,0x120100110100,[.raw 2 0x37df5df 12 0x13b013a013006012b020304]⟩,⟨2,0x2a78472a3b86173c5dbca,0x120100111100,[.raw 2 0x37df55f 12 0x13b013a0130020308012b02]⟩,⟨2,0x1375439a3401beec57930,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x24aed4e29a10d7ff02220e,0x1001010210001,[.raw 2 0x1f77dfd 12 0x1370201360134012d020108]⟩,⟨2,0xc3189d23117c44889c442,0x11011020011,[.raw 2 0x3d75ff5 8 0x133020704013b02]⟩,⟨2,0x98816305c41b915e01d82,0x11211000011,[.raw 2 0x3d75ff5 12 0x1350134012b022408013b02]⟩,⟨2,0x10f1126afcc25e03f5c388,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f020137013601340130012d02240c]⟩,⟨2,0x17efc4cfa27ae4609d3c00,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xd18e5f34a7dde310fc2a0,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1390201320224020b020308]⟩,⟨2,0x41cd06101b692a946df36,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012d020c020306]⟩,⟨2,0x1fa105d8cd0b72480ecc0,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012d0222020c020308]⟩,⟨2,0x2bcb8076543bef233ece4,0x10120100100,[.raw 2 0x3ddf7df 8 0x13a020138020b04]⟩,⟨2,0x838116344e06445a1a398,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c04012d020304]⟩,⟨2,0x84206cda96e25466b853a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x5c04965b66d27d2624848,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013902]⟩,⟨2,0x26cbc21ebe5b3c75447c6,0x1001011021011,[.raw 2 0x1f75f75 10 0x13802013b013a013006]⟩,⟨2,0x2f774810fcc98d991a5e2,0x1001021011011,[.raw 2 0x1f7dd75 8 0x13802013a020b04]⟩,⟨2,0x9313aafe25eab8c1afc,0x110101201110,[.raw 2 0x35ddf57 12 0x1360134012d020108013702]⟩,⟨2,0x5a86c6ad6db6c789c1784,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x5ea85f1464150333fa562,0x110011000211,[.raw 2 0x35f5ff5 27 0x12d020f3b053905380a360a350533052f021d0418021202111917]⟩,⟨2,0x2f22dd58765a7eb5612e,0x11011200011,[.raw 2 0x3d75ff5 27 0x53a0a3905370a340a33052e1e2b1e231e22081f021e2317013b02]⟩,⟨2,0x1baebc39334b59dbf4ab6,0x110101210001,[.raw 2 0x35dddfd 16 0x137013601340130012d02240c012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17669.length) := [(0x79dd4e9dece60fef52416,3,38),(0x142186ae17bdc16294e086,3,40),(0x65b363e5e0b3e47e52768,13,14),(0x25291ee60a3454435abf80,13,48),(0x22e1afb52a927fc08bae6e,14,45),(0x95ec94333baa38a3ea8ec,14,51),(0x3a728833bc32f2a23ad328,14,56),(0x4f1990952049f87b79d094,15,54),(0xf681fea4c830cd103f348,16,47),(0x44a66fe1e4d1a438e27a0a,16,53),(0x1749528da66bec9799b174,17,36),(0x4c2dd3d21b66216715e6c0,17,59),(0x164e51adbd304eb855c780,18,55),(0x12bc9ba41f83b2e427de42,18,56),(0x292e88dcd1fb9aacb94d4a,18,58),(0x114de7f2a167e3e0a03dc0,19,59),(0x1537e9e9001c4251b6f768,22,45),(0xe89b3ec75143c9408f89e,22,56),(0x13c66ec24399b00e1a1c898,24,35),(0x28982ba83cf17511766580,24,46),(0x2fb3eec50142d9a0ee1074,24,54),(0xfa9b63335a17ebccb0f4,25,31),(0x15c16c8344551e5a608a32,25,47),(0x2f61dd6b4ddb5fd05a7b1a,25,53),(0x681d9263572805a644c022,25,54),(0xbd6fac25e3b258a4d6816,25,56),(0x9689c6af4c18f35365a24c,26,36),(0x34314012d71fe58ffeab0e,26,56),(0xbe8c93e1a11407b7d2fd4,28,36),(0xeb1142a723000e8848838,29,29),(0x6a57d8cc105ea78f85ea,29,51),(0x458daf9d26352cd5471850,29,57),(0x679e2db7493688b1e200f0,30,47),(0x48acd3708d96bdd1b40c0,31,32),(0x1c5a4ca0c1a7bfb28de43a,31,45),(0x6d048a82067fc9a0d650b0,31,58),(0x1a6fd484d031c4958cbd1c,32,36),(0x7462803ee2e517c425c44,32,54),(0x4ab617ea1f2d67722501d8,33,36),(0x88fdea66c665b7b2ce16c,33,59),(0x4fab519cd13d9ac7f1096,35,38),(0x8122558bd13efa82f6ca2,35,39),(0x51aacbb98c11cf61b042e,35,40),(0xe66a746c8fe1f4d0b3c18,36,38),(0x1af493e73a1f419a36e42,38,54),(0x68aa5a15a924a1920413,39,44),(0x15ffd771c322984b15fc,39,45),(0x4139f8007adc287d71a4f,39,47),(0x18736647fcdfdf2309a94,39,51),(0x7050e16ac42816b9f8c2c,39,57),(0x3ea5cea0e03dc4294bdc7,40,45),(0x7db240a7aa2716a40ae2a,40,55),(0x19891e85e9f9affa6f675,41,47),(0x299b7c683ef6cd404c760,41,53),(0x41eb2aa842df10580159,42,51),(0x3105084d60c40121e36034,43,51),(0x131589a14c19fd6ef08267,46,46),(0xd14638bc854d65bca28035,46,55),(0x48bf8829118cd5f3a9806e,46,58),(0x15fdc898d878ed850c1a87,54,54),(0x27c129c2ee258065299167,54,58),(0x28bd8ee71ad2d380e143e7,55,55),(0x2b647c1d45ca3e4b2827bb,56,56),(0x64c55a2f08a8206bbeb537,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17669

namespace W113Vega13.C00.N17671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x59a58f528ee674e8a12,0x1021011000011,[.raw 2 0x1f75ff5 15 0x12b0201390138013601340404020b]⟩,⟨2,0x57c42ac38e0698d3fe8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9e8acef990e25fc16e,0x120100111100,[.raw 2 0x37df55f 15 0x1390138013601340404020b012b02]⟩,⟨2,0xb4e05bf79cbf9ff004,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013102]⟩,⟨2,0x108d3fa4d232f059a20,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c75317427ca8637614,0x1001010210001,[.raw 2 0x1f77dfd 32 0x137020f3919381936233428331e2f0a2c0427642478231c210c1f081301821b]⟩,⟨2,0x8dd8dcb1adc3550d0da,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x528e2a833250402124,0x100102111100,[.raw 2 0x37df55f 10 0x1390131012c06012b02]⟩,⟨2,0xf49fc78384c58aa65a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3632569f14e7eb794ac,0x1001101110200,[.raw 2 0x1f5d5ff 10 0x1320131012c06013902]⟩,⟨2,0x13a4195646e3173e3cc,0x1001011210011,[.raw 2 0x1f75df5 29 0x12a01290128012701261421141a461901af1101390138013601340209]⟩,⟨2,0x2c76b6fb30fc9237968,0x110101201110,[.raw 2 0x35ddf57 32 0xf3919381936233428331e2f0a2c0427642478231c210c1f081301821b013702]⟩,⟨2,0xed856718bea7b06642,0x110101210001,[.raw 2 0x35dddfd 31 0xf396e3805371933052d052c042832242021062028190812020d7d1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17671.length) := [(0x1534a10c1f5ed2c1d224,7,46),(0x6392ab2df372dae64b4,13,17),(0x3c770c272b58399e5ec,13,31),(0x7d1d81c7026057a1908,13,53),(0x5490d49cc8f04a77c86,15,47),(0xd92a910dc81f0f0a110,15,57),(0x50a578827240dc0d630,16,36),(0x428615a306cf88dc412,16,44),(0x52c20cf5cad73b8bc96,16,47),(0x2766d01457d8da14adc,16,54),(0xc9814b9c2d9d34b7cbe,17,47),(0xd4c1838ea932d797c4,18,24),(0x47be106d319c320e0be,18,52),(0x133963c63a987e71314,18,55),(0x7f2b4b9d8de303bbc58,21,36),(0xc0875e7602e78653600,21,47),(0x606c99b707bbce1348e,21,57),(0x13102d6d790f404227c4,22,36),(0x34f33f56c6f8da4ef5e,22,47),(0x6ccf36c70df550651c,22,57),(0xb83a51f7979be1b5314,23,36),(0x1789e49dc892b8ba0ae,23,52),(0x9f671e36166b86033f0,23,55),(0xf00abb9fae6d3247a8,24,26),(0x1f4ee44fe394336c3e4,24,32),(0x12bfba33b2b2632d0540,24,35),(0x4dcd1ed219a07bef1f0,24,44),(0x3cc92ce7a715c67a0a6,24,46),(0x8a3b61e9138e0e6c9b0,24,51),(0x41a9994d82e09809e2,24,54),(0xab8308b3505e1ebbf00,24,56),(0x5d2bde77bda4687147c,25,53),(0x195b3332a2b3544f15bc,26,36),(0x58e3e66ecd0cd847d8,26,47),(0xc4d87e231e264175566,26,57),(0x3a63ff4085e4246984a,28,52),(0x512580af39789ffa2bc,29,31),(0xe32ba9ce8dd0a812ac8,29,44),(0xacec532ed56b82a28d0,29,51),(0x16b27939a9f5ad3370c,30,36),(0x4618ed0dd6cad074484,30,44),(0x4cd362c9530b03da86,30,53),(0x4789bef9d3eaf5be396,30,54),(0x3f83d011ef32ffe66a6,30,56),(0x63b3541f14845ded3c0,30,57),(0x3fa449e7cef2c469e6,31,39),(0x11f063992822998e4e2c,31,51),(0xe7359483c545e0a5c3c,31,52),(0xde66670bc6d843a02ea,31,56),(0xc566f750930a2176790,31,57),(0x28432dc3712e42fd7ea4,32,36),(0xc26af14ac205a686330,32,44),(0x28f2bd4fd6a56be99d4,32,47),(0x493032a3a5a6e2ba3a0,32,56),(0x381d90f6331620c5ff8,33,36),(0x15bd5713518c725cb66,38,51),(0x65b12858c4f044f881,38,57),(0x3fe5bfae1537f66875,39,44),(0x17e79f8156e97ea10c,39,46),(0x82052a57033960762f,39,47),(0x6b25ec52c8d61efe7d,39,49),(0xac8eb7f487828f4c68,39,51),(0x4da546b575b78f5f9f,39,54),(0x1544f9bd0577ec1068d,40,54),(0xc427caf1c1458a8d40,40,57),(0x60d3d4850d011b228c3,43,43),(0x4ab6862bdba6d16723a,44,51),(0x2ed3992641bc4600676,44,56),(0x8c256793f788a90b3b6,45,53),(0x866f25a05bf9cda0602,49,49),(0x1a16d28a1a1b61d9e120,49,52),(0x17596aefb4e57f0b3eb3,51,51),(0x1df582f0667a28325269,51,52),(0x7723198f05b788ea64a,52,53),(0x3583f8312925846acce,52,54),(0x4cf01a611ac6d8e7e6a,53,53),(0xf9576ef2a3838210bfb,54,55),(0xf0769a75effdec81c2f,55,55),(0x1043e401631ea61651f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17671

namespace W113Vega13.C00.N17673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3c9b3,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x20827,0x1001010210001,[.raw 2 0x1f77dfd 27 0x137020a3a0a380a360f3401270a241e230821021f021228012817]⟩,⟨2,1017,0x120110101100,[.raw 2 0x37d775f 12 0x13802070203060133020c04]⟩,⟨2,0x26738,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3214d,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201380204020306]⟩,⟨2,65803,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,88146,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,62445,0x110101201110,[.raw 2 0x35ddf57 27 0xa3a0a380a360f3401270a241e230821021f021228012817013702]⟩,⟨2,38557,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17673.length) := [(3175,0,0),(7738,0,1),(7668,0,2),(8509,0,3),(8196,0,4),(7693,0,5),(8233,0,6),(6103,0,7),(8227,0,8),(8473,0,9),(8474,0,10),(7754,0,11),(8887,0,12),(3771,1,1),(7042,1,2),(8357,1,3),(8046,1,4),(7817,1,5),(7291,1,6),(7357,1,7),(8375,1,8),(8541,1,9),(8064,1,10),(7256,1,11),(8091,1,12),(0x3006a,1,44),(0xb36ee,1,58),(3498,2,2),(7704,2,3),(7682,2,4),(8336,2,5),(7653,2,6),(7549,2,7),(8403,2,8),(8164,2,9),(7578,2,10),(8094,2,11),(9193,2,12),(0x34b510,3,3),(7505,3,4),(8166,3,5),(8756,3,6),(8700,3,7),(7695,3,8),(7595,3,9),(6785,3,10),(7617,3,11),(7368,3,12),(0x78801,3,13),(0x2b8c0,3,15),(0x7fb54,3,32),(0xbcb44a,3,36),(75260,3,38),(0x1aba82,3,44),(0x33a47,3,47),(0xe643e,3,52),(4191,4,4),(6925,4,5),(7359,4,6),(8191,4,7),(8066,4,8),(8124,4,9),(7966,4,10),(7580,4,11),(8881,4,12),(4494,5,5),(8698,5,6),(7944,5,7),(7210,5,8),(7131,5,9),(7695,5,10),(8549,5,11),(6030,5,12),(3799,6,6),(8174,6,7),(7626,6,8),(7560,6,9),(7785,6,10),(8239,6,11),(6640,6,12),(2889,7,7),(8351,7,8),(8427,7,9),(8541,7,10),(7889,7,11),(9279,7,12),(0x3c507,7,33),(0xd856b,7,46),(69885,7,53),(0x273f6,7,56),(3752,8,8),(7593,8,9),(8114,8,10),(7465,8,11),(7199,8,12),(3953,9,9),(7980,9,10),(7027,9,11),(6819,9,12),(3509,10,10),(7886,10,11),(8525,10,12),(3856,11,11),(8085,11,12),(0x103a6c,11,47),(0x71ca6,11,54),(0x4e8ae,11,57),(0x15837b,11,58),(4572,12,12),(22360,12,24),(0x1c9812,12,47),(0x9a88a,12,55),(9512,13,33),(15800,13,46),(0x7905a,13,56),(0x21a11,14,55),(0x43175,17,36),(14975,17,55),(0x2ac35,18,47),(0x1f0b5,18,52),(0x59716,18,55),(7744,19,24),(0x1d851f,24,35),(0x162092,24,36),(0x62c69,24,46),(0x4afde,24,48),(35987,24,51),(0x61f41,26,36),(0x617b3,29,58),(0x51325,31,35),(0x3a961,31,51),(61770,32,36),(0x207fba,35,36),(0x1ed6a6,35,47),(0x1bb18c,36,44),(0x22362,36,47),(0x5cf8b,36,53),(0x26ff85,36,54),(0x3a45f8,36,56),(77386,40,47),(6852,43,44),(0x47fd1,44,47),(0x6af1d,44,51),(0x2b663,44,54),(0x8e24e,44,56),(0xa779d,45,47),(13594,45,52),(13586,45,56),(72471,45,58),(0x1474e0,47,47),(0x214dd4,47,54),(0x5db49,47,55),(28454,48,52),(70444,48,58),(0x70569,51,52),(0x1d2c6c,52,56),(0x2e112,53,58),(0xb80c0,54,55),(0xf7feb,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6256,![1,3,3,0,4,-3,-3,1,0,0,-1,1,-2]),(685,![40,-17,-19,-2,-10,-7,-40,39,5,7,2,3,-2]),(232,![6,30,-27,-10,-1,-12,14,-2,14,40,-16,-32,-33]),(433,![11,14,-3,-9,28,-20,12,12,4,-2,-24,2,40]),(24990,![2,-4,-1,1,-1,2,0,2,-1,-1,-1,0,1]),(383,![24,-40,-8,6,-11,21,-4,17,-13,-13,-6,3,10]),(185,![20,-3,2,-10,22,-38,-40,16,6,6,14,-9,39]),(761,![3,0,40,19,-3,-13,-18,11,-28,-28,39,-2,-38]),(112,![29,25,6,-40,-2,-8,19,38,-10,-10,-25,-17,-18]),(557,![40,-6,19,0,22,-13,-34,39,-9,-25,-12,17,11]),(0x24c57,![1,-4,-1,0,0,2,-1,-1,0,-1,1,-3,2]),(703,![5,-40,-15,1,0,20,-14,-7,0,-12,12,-32,24]),(0x1b728,![3,1,-4,0,3,-2,2,1,-1,4,-3,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t17673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17673

namespace W113Vega13.C00.N17674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28896,0x1001010210001,[.raw 2 0x1f77dfd 25 0x137020a3805340a330a2f01271e241e230821021f02121e15]⟩,⟨2,0x27fcd,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,62486,0x120100111100,[.raw 2 0x37df55f 10 0x1380204020306012b02]⟩,⟨2,61646,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f022d3805370a33052d052c02281e2414231021021d0e1902123c19]⟩,⟨2,0x1e38c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x245db,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201380204020306]⟩,⟨2,59371,0x102100111100,[.raw 2 0x37df55f 12 0x13a0135012c020308012b02]⟩,⟨2,80304,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,66958,0x110101201110,[.raw 2 0x35ddf57 25 0xa3805340a330a2f01271e241e230821021f02121e15013702]⟩,⟨2,60191,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,6474,0x1021011010011,[.raw 2 0x1f75df5 21 0x5330a2b022102190218020f020d0f0f0138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17674.length) := [(3446,0,0),(3464,0,1),(4522,0,2),(4814,0,3),(5324,0,4),(6026,0,5),(4878,0,6),(5747,0,7),(3939,0,8),(4229,0,9),(4340,0,10),(3642,0,11),(5472,0,12),(3789,1,1),(5731,1,2),(4391,1,3),(5515,1,4),(3865,1,5),(5186,1,6),(4518,1,7),(5716,1,8),(5752,1,9),(4776,1,10),(5688,1,11),(3635,1,12),(4513,2,2),(5483,2,3),(6324,2,4),(4350,2,5),(3820,2,6),(4883,2,7),(3047,2,8),(2590,2,9),(5377,2,10),(8056,2,11),(4086,2,12),(0x86460d,3,3),(5381,3,4),(5235,3,5),(5102,3,6),(0x194f3c,3,7),(4411,3,8),(4386,3,9),(4987,3,10),(5600,3,11),(5721,3,12),(0xfea02,3,15),(0x54c2db,3,36),(0x4d5fad,3,44),(0x767a6,3,47),(90050,3,52),(0x54a3d,3,55),(0x2345ae,3,56),(0x68539,3,58),(3710,4,4),(4781,4,5),(4828,4,6),(4872,4,7),(4007,4,8),(3204,4,9),(4063,4,10),(5416,4,11),(6134,4,12),(2690,5,5),(4800,5,6),(5459,5,7),(5092,5,8),(4912,5,9),(4625,5,10),(4384,5,11),(5339,5,12),(2605,6,6),(4963,6,7),(6102,6,8),(5790,6,9),(4668,6,10),(4278,6,11),(5224,6,12),(0x61c26,6,58),(2632,7,7),(4435,7,8),(4818,7,9),(4864,7,10),(4401,7,11),(4543,7,12),(63036,7,31),(0x5b26b,7,33),(0x94ef3,7,46),(0x9e4f6,7,53),(0xbaa1f,7,54),(0x165c2f,7,56),(3309,8,8),(7036,8,9),(4762,8,10),(3768,8,11),(4349,8,12),(3630,9,9),(5284,9,10),(3212,9,11),(3900,9,12),(3033,10,10),(6166,10,11),(5003,10,12),(3887,11,11),(4516,11,12),(0xc5b01,11,44),(4138,12,12),(0x2ce158,12,47),(0x27a47,13,31),(3433,13,53),(27554,13,54),(0x7a0dd,17,36),(52191,18,24),(44008,18,47),(0x2b185,18,55),(2204,19,24),(0x1b06e2,24,35),(0x1450f5,24,36),(30076,24,43),(0x6e2bd,24,46),(0x358ee,24,48),(51620,24,51),(0x2cc05,24,56),(0x4e023,24,58),(0x30017,26,36),(26604,31,36),(60655,31,47),(0x25456,31,51),(0x85f0f,32,36),(0x362df,33,36),(0xaef47,35,47),(0x8e40f,35,54),(0x2241be,36,44),(0xc2eab,36,45),(0x226683,36,47),(0xe53cc,36,53),(0x194b1d,36,54),(0x224ffe,36,56),(8364,38,56),(2326,39,47),(51849,40,47),(0x66daf,43,44),(5817,43,47),(0x4ef35,44,48),(0x11094e,44,56),(0x29d23,44,58),(0x1238df,45,47),(0x32a62,45,53),(0xe7954,45,56),(0x214e3,45,58),(0x14071a,47,47),(0xbd56a,47,54),(86506,51,52),(0x44b35,51,56),(43126,51,58),(0x71005,54,55),(0x6f47c,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88,![7,13,23,-13,-40,-25,-10,32,-10,-10,38,13,-22]),(574,![36,-40,-5,6,-7,9,-17,21,-16,-16,0,3,25]),(381,![6,9,-36,-7,29,-5,12,-2,15,15,-29,-19,40]),(181,![5,-6,-40,-8,-27,15,14,3,30,35,-13,-37,-26]),(1670,![40,-11,-14,-2,8,-16,-24,32,4,4,-16,2,22]),(14680,![3,-4,-2,0,-1,4,2,1,-1,0,-2,-4,-1]),(175,![33,-40,-22,0,-9,36,25,10,-11,0,-22,-40,-9]),(760,![21,-5,-11,1,18,-19,-20,16,6,-10,0,-12,40]),(839,![0,14,-14,-40,17,-7,18,2,-10,38,-31,11,11]),(1234,![14,-25,-40,2,-14,5,3,4,6,13,11,-31,31]),(430,![40,-13,10,2,36,9,-9,15,-19,-26,-29,-17,6]),(182,![30,26,-12,-40,-13,-25,-16,38,0,29,-4,-8,-28])]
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
theorem conclusion : AffineWireTree.Solves t17674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17674

namespace W113Vega13.C00.N17677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x27ecc,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,49354,0x1120100111100,[.raw 2 0x17df55f 10 0x136020b020406013902]⟩,⟨2,72587,0x11012000011,[.raw 2 0x3d77ff5 10 0x13902012c020c020306]⟩,⟨2,0x37ae9,0x110101001120,[.raw 2 0x35ddf5f 8 0x137020138022204]⟩,⟨2,0x22198,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,31947,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2908a,0x21011000011,[.raw 2 0x3f75ff5 10 0x139020136020b020406]⟩,⟨2,21795,0x1010210000111,[.raw 2 0x1df7fd5 8 0x132022404013402]⟩,⟨2,0x1b16f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,14008,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17677.length) := [(4345,0,0),(8710,0,1),(8697,0,2),(8645,0,3),(8686,0,4),(8614,0,5),(8646,0,6),(8716,0,7),(8641,0,8),(8650,0,9),(8676,0,10),(8663,0,11),(8719,0,12),(0x48596,0,24),(4329,1,1),(8669,1,2),(8543,1,3),(8708,1,4),(8695,1,5),(8656,1,6),(8678,1,7),(8624,1,8),(8654,1,9),(8658,1,10),(8663,1,11),(8809,1,12),(4350,2,2),(8571,2,3),(8723,2,4),(8638,2,5),(8633,2,6),(8661,2,7),(8699,2,8),(8647,2,9),(8637,2,10),(8665,2,11),(8835,2,12),(0x1b97e4,3,3),(8618,3,4),(8636,3,5),(8703,3,6),(8424,3,7),(8858,3,8),(8858,3,9),(8708,3,10),(0x701118,3,11),(8510,3,12),(0x52c63,3,15),(0xfcb0a,3,34),(0x1a13b9,3,36),(16287,3,40),(53931,3,44),(0xbc67c,3,53),(0x370c66,3,54),(4334,4,4),(8586,4,5),(8668,4,6),(8686,4,7),(8685,4,8),(8672,4,9),(8648,4,10),(8666,4,11),(8772,4,12),(4534,5,5),(8655,5,6),(8923,5,7),(8421,5,8),(8467,5,9),(8526,5,10),(8667,5,11),(8837,5,12),(4339,6,6),(8656,6,7),(8692,6,8),(8690,6,9),(8702,6,10),(8668,6,11),(8557,6,12),(4415,7,7),(8499,7,8),(8495,7,9),(8550,7,10),(8665,7,11),(9038,7,12),(4419,8,8),(8791,8,9),(8810,8,10),(8679,8,11),(8380,8,12),(4420,9,9),(8811,9,10),(8684,9,11),(8302,9,12),(4369,10,10),(8664,10,11),(8495,10,12),(4331,11,11),(8670,11,12),(81374,11,15),(0x839d2,11,24),(0x3f612,11,26),(0x5dd27,11,32),(0x58968,11,33),(0x478e89,11,36),(0x246bd,11,44),(0x15399d,11,45),(0x31996,11,47),(0x110ed3,11,53),(0xabefb,11,54),(4625,12,12),(91435,12,24),(0x5e46b1,12,35),(80850,12,46),(0x354ba,12,47),(0x23258,13,36),(2433,13,53),(61811,14,47),(64389,15,53),(0x542d3,17,36),(0x1d794,18,34),(0x318fb,18,35),(562,18,47),(0x1fcab,18,54),(89401,18,55),(0x135e58,24,34),(0x11a9be,24,35),(0x5e76c,24,36),(5124,24,43),(64134,24,46),(15974,24,48),(0x3401c,24,54),(63058,24,55),(0x1d90b,26,35),(76266,26,54),(0x66900,29,44),(0x2e88a,29,45),(0xd47f5,32,36),(0xd50bb,33,36),(0x229558,34,35),(0x64ac5,34,44),(0x38228a,34,45),(9605,34,54),(0x7e7e1,34,56),(0x6a1a3,35,47),(0x215c05,35,54),(25080,36,38),(0x20915,36,48),(0x254a6b,36,53),(0x4491ff,36,54),(20652,43,44),(0x419cf,44,47),(96077,44,54),(0x2cda7,44,57),(0x7ea4a,45,53),(2797,46,47),(74284,46,54),(0x1df60,46,56),(26522,47,47),(0xb9c29,47,54),(93548,48,53),(0x2ecee,53,53),(0x4d85c,53,55),(0x9b9f5,53,57),(0x2c932,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(671,![11,-3,18,10,40,-15,-15,6,-21,-21,15,0,12]),(1028,![2,0,5,17,6,-40,0,-21,21,21,16,0,-28]),(2010,![7,7,17,-11,18,-9,-10,15,-11,-20,-5,0,40]),(687,![8,-21,-23,-40,0,29,8,-22,4,13,-9,0,25]),(80183,![1,0,-1,-3,-1,-3,1,0,1,-1,4,0,-1]),(0x2568c,![2,2,-1,-2,0,0,-1,3,-4,3,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t17677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17677

namespace W113Vega13.C00.N17679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26f34,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13a020130020704]⟩,⟨2,25327,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020704013002]⟩,⟨2,0x1bf71,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1e3ea,0x110101001120,[.raw 2 0x35ddf5f 8 0x137020138022204]⟩,⟨2,0x286fe,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,21638,0x111011000211,[.raw 2 0x3575ff5 21 0x53505341930192e052d01260a1f0c0e3c11013a02]⟩,⟨2,65833,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0x1ec82,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,44144,0x111011020011,[.raw 2 0x3575ff5 8 0x130020704013a02]⟩,⟨2,5157,0x101102111000,[.raw 2 0x375f57f 10 0x1340201380136012d06]⟩,⟨2,25146,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1380136012d022208013402]⟩,⟨2,31886,0x2001011010011,[.raw 2 0x3f75df5 8 0x138020136020b04]⟩,⟨2,35958,0x110210000111,[.raw 2 0x35f7fd5 10 0x1350224020b06013102]⟩,⟨2,55235,0x1001010110021,[.raw 2 0x1f775fd 8 0x138022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17679.length) := [(2805,0,0),(4718,0,1),(4206,0,2),(4925,0,3),(5857,0,4),(5484,0,5),(4953,0,6),(5423,0,7),(5219,0,8),(5281,0,9),(5556,0,10),(5243,0,11),(5243,0,12),(3329,1,1),(6796,1,2),(4627,1,3),(4599,1,4),(4879,1,5),(4853,1,6),(4695,1,7),(4860,1,8),(4787,1,9),(4548,1,10),(5165,1,11),(4751,1,12),(3883,2,2),(4520,2,3),(3841,2,4),(5138,2,5),(5157,2,6),(4665,2,7),(4816,2,8),(4754,2,9),(3418,2,10),(5275,2,11),(5255,2,12),(2278,3,3),(5279,3,4),(6377,3,5),(5290,3,6),(5717,3,7),(5179,3,8),(5438,3,9),(4235,3,10),(0x67e0aa,3,11),(6133,3,12),(0x504cd,3,24),(0x67b16e,3,36),(1358,3,39),(72403,3,40),(0x23db79,3,47),(0x2f5ff,3,54),(3154,4,4),(5180,4,5),(4714,4,6),(5368,4,7),(5236,4,8),(5189,4,9),(6265,4,10),(5158,4,11),(4966,4,12),(2086,5,5),(5368,5,6),(4920,5,7),(5399,5,8),(5179,5,9),(6307,5,10),(5561,5,11),(4604,5,12),(2856,6,6),(5307,6,7),(5288,6,8),(5425,6,9),(4767,6,10),(5096,6,11),(5560,6,12),(2719,7,7),(5250,7,8),(5268,7,9),(5719,7,10),(5048,7,11),(5340,7,12),(0x455169,7,34),(0x211067,7,43),(2646,8,8),(5282,8,9),(5199,8,10),(5195,8,11),(5203,8,12),(2678,9,9),(5414,9,10),(5163,9,11),(5216,9,12),(2660,10,10),(4693,10,11),(5521,10,12),(2851,11,11),(5172,11,12),(0x490bdc,11,35),(0x16cda8,11,36),(0x113175,11,52),(2737,12,12),(0x89fec,12,35),(0x95beb,12,47),(2065,15,40),(3861,16,40),(0x6dc25,18,35),(88442,18,36),(0xf6c6b,24,35),(3572,24,40),(0x7a0a9,24,46),(0x2875f,29,46),(26477,30,53),(0x1cee0,31,36),(0x4bfa5,31,53),(0x1ef93,31,54),(0x1c733,32,36),(0x17a837,34,35),(13579,34,40),(10882,34,44),(0x2651db,34,45),(55269,34,46),(0x18837f,34,53),(0x93ccc,34,56),(0x162b0b,34,58),(57474,35,40),(0x23d916,35,43),(0x267be5,35,47),(0xedf5c,35,50),(0x3efdd,35,54),(0x38aa8b,36,45),(0x40aa78,36,52),(0x2d95e2,36,53),(0x257438,36,54),(0x150d86,36,57),(118,40,40),(7256,40,47),(2326,40,49),(19938,40,51),(5757,40,52),(31359,40,54),(37080,40,58),(0x37d20,43,45),(0x6b997,43,53),(0x465e3,45,47),(38122,45,53),(0x394d9,46,52),(0x6d97a,46,54),(0x1f66b,46,57),(0x1c8e1,46,58),(0x1c2c8,47,47),(0xf9866,47,54),(0x553f9,47,57),(0xc1802,47,58),(0x8b047,52,52),(0x76d84,52,53),(0x733e5,52,54),(20308,53,53),(0x824bf,53,55),(19308,54,54),(0xf3eb8,54,57),(0x6e1d9,54,58),(0x108688,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(840,![20,-5,22,8,25,-17,-24,21,-22,-22,-11,15,40]),(531,![16,-10,-40,-3,34,3,-16,7,0,0,31,-11,-7]),(352,![13,21,13,-32,13,5,-25,-23,-1,-8,-2,40,-34]),(1054,![7,2,13,37,-6,-40,6,-10,3,-5,33,11,-19])]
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
theorem conclusion : AffineWireTree.Solves t17679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17679

namespace W113Vega13.C00.N17680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4d0e6cf13d536,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x60ec84ad2d382,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390135013106013a02]⟩,⟨2,0x3230cd6f67ada,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013a02]⟩,⟨2,0x237892f9335c2,0x2110100101100,[.raw 2 0x35df75f 8 0x136020b04013802]⟩,⟨2,0x5f895e0569f36,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0xc25423ebd591e,0x110101001120,[.raw 2 0x35ddf5f 8 0x137020138022204]⟩,⟨2,0x235acfe522abe,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x6e7652a2df78a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13a02013902]⟩,⟨2,0xa5e8d9b20de6,0x112011000011,[.raw 2 0x35f5ff5 10 0x13a0201390135013106]⟩,⟨2,0x3ec0e8c142a32,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xa2bacd2596dc,0x11011020011,[.raw 2 0x3d75ff5 8 0x133020704013902]⟩,⟨2,0x32f450572e648,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x438589767e5ae,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x8e27c5cb917f2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17680.length) := [(0x4e786932a6e9d0,3,3),(0x90b33559fb658,3,15),(0x1b54c110581cb8,3,16),(0x16f3a90d46b890,3,24),(0x27003259d2a8e0,3,31),(0x55b937adbc838,3,40),(0x560cb620d828de,3,53),(0x25b5eb9a88025a,3,54),(0x117a3655de6ca0c,3,57),(0x1abc0fe928891a,7,56),(0x65ea559fc1f206,11,45),(0x1406c48b182468,11,53),(0x1a21f4fecf419c,12,35),(0x1a03abff6d100,15,34),(0xb16c73366a67c,15,53),(0x24a736ce6f5c4,17,36),(0x6c434daa6f624,18,44),(0x67f34fe3f4644,18,54),(0x7f21f0455ddbe,18,55),(0x3a401430e3bc0,21,36),(0x16f819963f0fd4,23,54),(0x1f2a27261bde10,24,34),(0x30169494a65760,24,36),(0x47fc8bcb1b346,24,46),(0x290e9cb00547c,24,51),(0x1c8e18d6be7e10,24,58),(0xb4a1d5f0ab7f8,26,36),(0x1036252587d8,28,36),(0xdb16b13db8250,29,36),(0xa76a9b8d90ae8,29,44),(0x290e9cb00547c,29,51),(0x8c009f1bff04a,31,53),(0xb8686e200588e,31,54),(0x17bc45c1c4be74,32,34),(0x57aa8aa1c04224,32,36),(0xcb2886eaae14,32,53),(0x14944066b82410,32,54),(0x21cc0b45d42716,32,58),(0x2c0d0ae7ae8eb0,33,36),(0x29e008ec45d90,33,53),(0x14d734136c21d0,34,35),(0x342a15ff88f68,34,40),(0x32cc56cf071370,34,44),(0x980e40555d7b22,34,45),(0x1aafde0876a1f0,34,53),(0x600e805348a70,35,40),(0xb5b69d369b284c,35,47),(0x45e8de0e8ed06c,35,50),(0x7d4f0fe6179694,35,54),(0x10e2e9c6153a35a,35,56),(0x2dde04ed5ab218,35,57),(0x346ccf18d1908,36,38),(0x1e82f403f8094,36,42),(0xabc9e0cf6894,36,44),(0x12f5c0ef5d30b4,36,50),(0x35536da58bbd52,36,53),(0xcb69806efc93,40,51),(0x8489c8fa7fb3,40,56),(0xbc6e332c3b98b,44,46),(0x1956540fc273a1,44,54),(0x1443ae6ee9ce,45,47),(0xf52bb483780fb,45,58),(0x153339a954d659,46,46),(0x1ce9f657911dc5,46,47),(0x13bcb8b480d819,46,52),(0x13f6435d6243d7,46,54),(0x19127a0cabaafc,46,57),(0x59a2c62a567c86,47,54),(0x4816e3dd45a72,51,52),(0x30f241da2910c3,52,52),(0x589d9ad760488,52,54),(0xec9b4404725d0,53,55),(0x2f372040e8a370,53,58),(0x220d0c8adef93e,54,54),(0x295ec6bb8a0890,54,57),(0x13dd4d8ad6aa5b,55,55),(0xea3d36e4e114d,56,56),(0x62dc4d7be888d6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17680

namespace W113Vega13.C00.N17685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xeabf8184a85e9d5a9f5d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x18f35ab8cff28fd9cb68a,0x1110010000211,[.raw 2 0x15f7ff5 29 0x13c020a3b0538053705340a330531052e052c0618021202110a031419]⟩,⟨2,0x71e0c1d4c68d3201b956a,0x1110010000121,[.raw 2 0x15f7fdd 12 0x13c0201340133012f022408]⟩,⟨2,0xa600d99be9fd9f95cbfd8,0x1020110101100,[.raw 2 0x1fd775f 23 0x143b053a19360a2f01280a2406180410020f2d13013002]⟩,⟨2,0x14a7b4df6cc7518a165e58,0x110210000110,[.raw 2 0x35f7fd7 27 0x13a02053b0f360a3305320f31052e0421021a0a1702130c123717]⟩,⟨2,0x6a0a98b61ab1e21f31c28,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x7f0916551dc67486ddd84,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x4f04d3d5db239a4bc138c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8b141c5d27be41f918656,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3084ea7ac126eba80715a,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x16ac2fe7cffe371f451c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1f2d1e19738e54cc86ac0,0x1021011010011,[.raw 2 0x1f75df5 19 0x5330a2b022102190218020f020d0f0f013802]⟩,⟨2,0x730050a99d5d3d0e4cbe6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x1ff81e05fc4a1563a9372,0x120110000110,[.raw 2 0x37d7fd7 34 0x13a02193c643b01af3601c8330328022601fa230a1a1e185012280d01fa03029319]⟩,⟨2,0xf1b96b1ec1ec5510a524,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xae574e4592e4f2c6b318,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0xb5c3efc21089ee102056,0x110101210001,[.raw 2 0x35dddfd 29 0x193c2d382333052e1e2c022832240421021d021c0e1902123c19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17685.length) := [(0x523c047bbaf1993e91d62,3,40),(0x36cf743ca192e18424624,13,18),(0x75d3693a61b5fae759050,13,33),(0x1167b81797221761fe4744,13,53),(0x8569a534d4978a1fb782,14,60),(0x9af99344e8b69a4e61d60,15,24),(0x1f0e39dd971e5da736b74,15,53),(0x22e557f8c45bff0755b7a,15,57),(0x1152a4e9d817926f0dfcee,15,59),(0x3fbea0bb4ce18461f7760,15,60),(0x9ea61f4c0b77ffde17130,16,46),(0xadd5dc12fc84191f4050c,17,51),(0x220f4cb31951d14023f5fc,17,55),(0x1125bf875a6b3f88509eac,18,18),(0x1991bc23161a8b7f064b34,18,49),(0x391eace49405666ed625c,18,54),(0x9ed0e5a477c75462d4ec8,20,59),(0x576d7286dd0a48af495fa,22,59),(0xf326a043838e8cb9e3e9e,23,51),(0x181c70d4522e5fc631b38c,24,35),(0x7126035aa3707e879018c,24,54),(0x9bfbc39b760a3deb6c3ea,24,59),(0x19b409d60443e5957f30a8,25,53),(0x1882571b5539f909fb1172,25,59),(0xec07e4da6be965d0c624,26,26),(0x31a3e354ee3035339e3628,26,35),(0x16e2f13247510fe4d2e43a,26,57),(0x105f853a90772140403b64,26,59),(0x2b9023c4febc735a29a676,26,60),(0x1d021b1f11b7de6c3fe194,27,51),(0xa4a902ee9b631395a489e,27,58),(0x3020b0b81d7060785646c,29,44),(0x5e96f224e26b3fc5c6f20,29,48),(0x152e014a70ca57298a71f0,30,56),(0x348390696dea190ee8040,30,59),(0x304cd6a58c7c8573242638,31,35),(0x13f00c05cedf2f6f26612,31,47),(0x3075e64ee563cd07e0367c,31,51),(0x6b289c0bf35907c911da6,31,54),(0x22a0327c85d377c43cda96,31,57),(0x90bd7ed897e9ad2ed956e,31,60),(0xf5d7d3675bc75134c2950,32,44),(0xd06918e042f2bb0acc500,32,56),(0x13465c016f158d7e181f4a,32,57),(0xa79c729bf95350aaac77a,33,44),(0x6900a3b53a6848b968170,33,48),(0x152e46c7e27cf2043ee674,33,58),(0x169571f41227ef685bb474,33,60),(0x2535a077f1f0897c02502,36,38),(0x3d4042476042d3e7dcac0,36,40),(0x29db39d94b5ec54a520c8,38,46),(0x22e6679d33205448e6430,38,51),(0x2a954ccc6644c392909f,38,56),(0x147d1ba8f150a4dbd7314,38,60),(0x1157acd876a5a5ff1aa72,39,46),(0x460be49366eaaa0f3ffc7,39,47),(0x36db981b04a81bd173897,39,60),(0x590b280a4797e2a8db,40,40),(0x72be816e9b6964afb59c,40,51),(0x3959e13f036db7e80bf52,40,53),(0x26fc7bf41ccddfc6c12b4,40,54),(0x30a29f8382a64e1ff9488,40,56),(0x1584212702d49f0084087,40,59),(0xca0e7f0fd6e3c21eece3,42,58),(0x12686811f930a8670a369,42,60),(0x1654c8194795ba781e2c9,44,54),(0x6c4702c9be556d75f1038,46,47),(0x4d6da503a896ffd62e305,47,47),(0xb281466391ce9194051cc,48,48),(0x32ea20c963690f7bc5bfa8,51,52),(0x2f64d9d960d06b6a46273f,53,57),(0xa2d366f1327e0c55edc2f,56,56),(0x20a92d7730018ab9d3192f,57,59),(0x2cc1a55c87fb06c45433ad,58,58),(0x221b827d969ffff5c127fd,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17685

namespace W113Vega13.C00.N17688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2ebf459edb5c645e8a854e2,0x1020110101100,[.raw 2 0x1fd775f 21 0x53e143b053a1436052f0128061806102811013002]⟩,⟨2,0x1439eaae9bfb97c1800cefa,0x1100100111200,[.raw 2 0x17df57f 28 0x13e020b04503c503b5035193301260a1f0a1b0a1a0a15200e01d215]⟩,⟨2,0x51b4c3b18f0af5f40bc34de,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13e02012b020b04]⟩,⟨2,0x4d15509343c9cc3f2ba116,0x120100111100,[.raw 2 0x37df55f 27 0x1e3e0f3a0a39143805351930052c01280a230620061a2d17012b02]⟩,⟨2,0x56277c97fa2014ec6cd3c92,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x1977c9ce6397c1a03a45d2a,0x120100101100,[.raw 2 0x37df75f 19 0x13802053d0533053202190217020f040d0f0f]⟩,⟨2,0x7ab89ea7f219e27fc76a1c0,0x110210000110,[.raw 2 0x35f7fd7 23 0x13a02053e053d05360533021d021a0617021508121e13]⟩,⟨2,0x5293c69de6b7332977a6bb0,0x120110000110,[.raw 2 0x37d7fd7 32 0x13a02693e3c3d3c3601a533092801dc2302201a1a18122c0e020d640301e119]⟩,⟨2,0x6cb49437198682fc535f4d2,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x68b1a2c4f669a1d6b85753a,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x13e02323964384b30322e322d192b0328022732190a127d15]⟩,⟨2,0x34938a689ec288e8d5851ca,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013402]⟩,⟨2,0x5a2fcec968efef6fc2f4f54,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,0x23e8d28487640f4012cfb8,0x101102111000,[.raw 2 0x375f57f 8 0x13402013b020c04]⟩,⟨2,0x12098f84f353f452675f98e,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020132020304]⟩,⟨2,0x3997d08e4d32da738af6478,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2fafd871ec8812994f39b16,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13e013a012b0223080134020004]⟩,⟨2,0x1d79fc55b18ef771151f8d0,0x11011200011,[.raw 2 0x3d75ff5 27 0x53b0539233805341933192e1e2b0128081e0e193715013e020b04]⟩,⟨2,0x105a56114f26115d142d970,0x111011200011,[.raw 2 0x3575ff5 25 0x323964384b30322e322d192b0328022732190a127d15013e02]⟩,⟨2,0x257380e5b2b8d9fa30c5608,0x1021011010011,[.raw 2 0x1f75df5 19 0x53d0533053202190217020f040d0f0f013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17688.length) := [(0x120e0298caa8c18807fa02a,3,40),(0x1e1ebda825cf66b7e0b5d0c,3,41),(0x121f283791a07cf076a313a,11,39),(0xa5f938f2166e662d8e28d48,13,13),(0x7aeb76e676f2251999df27c,14,14),(0x2cf3366c6f357a312731f30,14,55),(0x177d65a5ccba4cc96f3d3734,15,57),(0xc25ef1b8efef99e5164510,16,26),(0x1662e4e903c15b92cb312c4,16,33),(0x6cb984823b16ff16dd6190a,16,62),(0x172e323b7927a2bed1ee640,17,18),(0x3aac106b135f4f2ce47bacc,17,56),(0x95595909b7771426a9a83f0,18,18),(0x3159b09bb6120b3b37a0c0c,18,32),(0x1878f0e87b2ae92e0382582c,20,35),(0x37e4c0f62af96d27b5ba6a2,20,59),(0x6775d6ffa0794140368f1e0,22,26),(0x10e67499f0353ed1434c867c,22,57),(0xbb8d893c807eb272db5b57c,22,59),(0xa70c09a1567123c6f3b4600,23,35),(0x952feea689529ed3070dd4,23,51),(0x9ca211d1ba8dbc735a9e0c6,23,59),(0xa1d86c87aaf1ff46c3c3588,24,25),(0x4d34fef6a1bb09bdd4c1a50,24,46),(0x1b8257f8b6ffcf73a11f514,25,25),(0x1265539dccc10012fc707c8,25,59),(0xe94e2d5f84f86c02acbab0,25,61),(0x7b577e0cd78f55140ed958a,26,54),(0x1e9d16cca121023ac743b06,26,57),(0x3d09fb1c15b81786bc41b8c,26,59),(0xe260d4fd70d6634da3e9208,27,56),(0x16e0143c629f420ef9f8c94,27,58),(0xcde523ab077dbc6bee20bc,28,56),(0x17b5960214bfa79320445f4,29,29),(0x59e8d39fa19ab2037a5fc4a,29,44),(0x326245d6cd13dd54b3a2374,30,53),(0x2d0ba246ebd73a0fba49d5c,30,57),(0xb756a7c6378a14e64aa9258,31,51),(0xcf811980b2962ed968c719c,31,53),(0x10cdf0aea75b05377ca905d6,31,59),(0x6c5f24608b49cc4da5fa70,32,36),(0x383937afb73207f7c3a1cac,32,57),(0x2d793cf8c85335bb5c0fb0a,32,62),(0x31aa861bdd61d74df56c868,33,54),(0x60402ba20b1acffd9e4d3f0,33,57),(0x4f5e1e6b42b6ab782481876,33,58),(0x152f4ca7d9d6920a15f9170,35,39),(0xd20f7bb06c0b576fd0bb1d,38,46),(0xb5cddb6f4f65b3165080aa,38,56),(0x179e5cdb0dfbe42da73969a,38,61),(0x45d7f628059c83e4348d71,38,62),(0x530cb3a33425a11a555c81,39,46),(0x410214eee69d0d46ebd0e,39,47),(0x1167a58b28811c26da0ac7,39,48),(0x574c93ebd1b9f6d598e64,39,62),(0x1b96dd0b50bee506aca4c3,40,40),(0xc7033909b1f8872c0600ee,40,46),(0x187c0eefb482942d09c108c,40,51),(0x11b3d61cda1d14a0734035e,40,53),(0x1bc80b90d8180b6aa1ef907,40,56),(0x53f35839fef2715fdfe708,40,60),(0x48277614ac9aff651200072,40,62),(0x31b3555b7fd741a316ce708,41,53),(0x25d39ede3fbc1340f775fdd,41,59),(0x51ce9708370656c7832e77,41,60),(0x812d512e22d5ece0a6dc3b,41,62),(0xc92177fef9e7923ae51ea,42,44),(0x3669ea824251eb5f079987,42,51),(0xdcf00731401872c4b8ca16,42,56),(0x143b024f5e2bf60f94fb46c,42,62),(0x412dba1423ec993c5bc86df,44,61),(0x2deedc416f6a7842c48173e,46,46),(0x7669552db131194a4be19fd,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17688

namespace W113Vega13.C00.N17690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x351f0408079269958d99e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x13fdda9a2806ba3deff50,0x1110010001211,[.raw 2 0x15f7f75 10 0x13f02013c0132012c06]⟩,⟨2,0x2229331aa8226a9ed48da,0x1020110101100,[.raw 2 0x1fd775f 23 0x143b053a19360a2f01280a2406180410020f2d13013002]⟩,⟨2,0x8a7af61e416c288c783a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0xb65e7ab52a9244d8b56e,0x1020100111100,[.raw 2 0x1fdf55f 8 0x136020404013e02]⟩,⟨2,0x22e15c62f6a764a1a98ee,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x1ffd7b4e6f2fa6899be56,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x28d50122e212ffcc441a8,0x110210000110,[.raw 2 0x35f7fd7 27 0x13a020a3d053b143614330221041a04180e170215041314124b17]⟩,⟨2,0xcea1b84643fb0b35203e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0xf87ca29ac7227429a1fa,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x18316b1e502395badcd4,0x120110000110,[.raw 2 0x37d7fd7 27 0x13a020f3f0a3b0f361e330a3101281e23021a0218041204112317]⟩,⟨2,0x6d7c2357b0e244a024a2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17690.length) := [(0xee322b5843612bbf6930,3,40),(0x2d62bdb76bedc694b540,13,33),(0xfbe90b1dc556cb6b3eb0,13,44),(0x27d3e4026f0256c211014,14,63),(0x2a1e1322291fb1c2d1188,15,24),(0x1fa86b1d0e1ff5e4e7a9c,15,46),(0xad7e956cf52916bbf964,15,56),(0x4fc9b06121f6ba11646a4,15,59),(0x4f4ea39c95aa78f0a6e0a,15,63),(0x5a0db8a5dd218aec888d8,16,44),(0x178580c02ee8a482bd512,16,46),(0x4293adb75acd3c4f315da,16,54),(0x1c762f0252a8f64545a88,17,44),(0x26d100a91289325a4661c,17,48),(0x2461b3b265a7857fa7ed8,18,18),(0xe5e06aaa8cbfebe64e2a,18,51),(0x5fe57abd1801ce253c2aa,18,54),(0x3c26ea4a0827d390cf6a4,22,63),(0xfef33f2b65be0d9f8182,23,54),(0x3e9762f87262966a7c8bc,24,25),(0x1383ce39ee199caf47b00,24,32),(0x2e3d67d1f158dab21078,24,34),(0xd9bd8659cfb97a1c582e0,24,35),(0x6a37566f84fd0ae445fb4,24,36),(0x4f61f0165e12b08aff682,24,51),(0x31a12eced9735f7c19854,24,58),(0x1a6aa273c4cdbd0e4f2ec,25,54),(0x6ffa6e50f90ac40c8edca,25,59),(0x51a6bc017109b190176c,26,44),(0x1a44a4484623201587408,26,58),(0x427c416dbcefe29ff2e76,26,59),(0x2f59e431d4ed5e216eac4,26,63),(0x1e33140d94aa9981ee698,27,51),(0x468b7bf1e149c1829069c,27,58),(0x178faf9383a32e196ac40,29,44),(0x140047de865075abf537a,29,48),(0x34bd48a1d7580f6adafe0,29,51),(0x1bbb464c03452eacabc2,30,54),(0x1dc49e10efe418ecc0b6a,30,56),(0x1410fc7c3cadd38d42ff2,30,59),(0x352d751367bcb7e4c4864,30,63),(0x666ba4ed5bc36e80d6c00,31,35),(0x60d21a7494ed6a21579a2,31,51),(0x7343505a6c70cf1d2938,31,63),(0x262ce90ea2fe91bc18dc8,32,56),(0x279751cdc289fed485716,33,44),(0x387e3fa65ec0e6f6750,33,48),(0x9117b9cc2c720df261116,33,58),(0x3fabd59bdbbf15cc356ae,33,63),(0x6e038496dcfd421ad7960,35,46),(0x9d8589e7fe32dc19c63c,36,40),(0x96dc5453487edbf19655,38,56),(0x9e321731ae061c8fb666,38,61),(0x45a9635d4f873eee965d,38,63),(0x5370d2ae8a554ac81b1b,39,46),(0x1c71437a374e9d03188a,39,61),(0x1208ed8e9afe1d0597cff,40,53),(0x12d0a6e4a85722693751,40,54),(0x36e817030fc8cc98707d,40,56),(0x2adf0bc40fb158d4e1d3,40,60),(0x477b90b0d3855129f56e,42,47),(0x13dc6d51832868578574,42,58),(0x13841a516d89ea7d118,42,63),(0x3652c12262e8feff97539,44,48),(0xeeb114c7f99c24a62232,44,51),(0x3491ba2280e38cdef060,44,55),(0xc67379be67a8b11cc22e,44,58),(0x1d9eef9ed980c1849a7cd,46,47),(0x192d0d782d83f19e2ee2,46,58),(0x4246de6ebe9c3f46f35a0,46,59),(0xa79e7135200001e61fd3e,47,47),(0xd45d335c7a2a135f35e2,47,54),(0x2e7aab9485c90710fb122,51,52),(0x3695b2def2531a2d05a92,53,57),(0xed4d9e306b4ce255810d9,53,58),(0x26e58a0a9ac1e3df56dfe,53,62),(0x94d18439c0e57ad780da,56,56),(0xb464d8a5d8bde1e27e1b,57,59),(0x46f48074f82ba3e083936,58,58),(0x92b4780b40845f3726121,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17690

namespace W113Vega13.C00.N17691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc1b3e7d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x59198c,0x120110101100,[.raw 2 0x37d775f 10 0x1380207040133020c04]⟩,⟨2,0x6de2629,0x1020110101100,[.raw 2 0x1fd775f 23 0x143b053a19360a2f01280a2406180410020f2d13013002]⟩,⟨2,0x10b4ef,0x110210001111,[.raw 2 0x35f7f55 10 0x139020004013f020c04]⟩,⟨2,0x4f3c9e,0x1110210001111,[.raw 2 0x15f7f55 10 0x139020c020006013f02]⟩,⟨2,0x4f80fcf,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x6749052,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x42223ad,0x1020100111100,[.raw 2 0x1fdf55f 8 0x136020404013e02]⟩,⟨2,0x2fdc7bc,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x3ae5903,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13f02012d020c020306]⟩,⟨2,0xaa2bbb4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x11b642f,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,0x5ef55d2,0x110210001110,[.raw 2 0x35f7f57 10 0x13902013f020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17691.length) := [(0xfef3e,0,0),(0x1fe5a3,0,1),(0x1fe1b0,0,2),(0x1fdfe0,0,3),(0x1fe22e,0,4),(0x1fde72,0,5),(0x1fe07f,0,6),(0x1fe3d9,0,7),(0x1fe380,0,8),(0x1fe3f2,0,9),(0x1fe07d,0,10),(0x1fe546,0,11),(0x1fdea8,0,12),(0xfedb2,1,1),(0x1fdfe3,1,2),(0x1fe757,1,3),(0x1fe631,1,4),(0x1fe774,1,5),(0x1fe520,1,6),(0x1fdc30,1,7),(0x1fe236,1,8),(0x1fde65,1,9),(0x1fdfac,1,10),(0x1fdf69,1,11),(0x1fe60d,1,12),(0xfef43,2,2),(0x1fe581,2,3),(0x1fe1b0,2,4),(0x1fe2d0,2,5),(0x1fe3fe,2,6),(0x1fddcb,2,7),(0x1fe21d,2,8),(0x1fe528,2,9),(0x1fe122,2,10),(0x1fe0ed,2,11),(0x1fe082,2,12),(0xfedf1,3,3),(0x1fdf6b,3,4),(0x1fdc8c,3,5),(0x1fdf26,3,6),(0x1fe79e,3,7),(0x1fe07d,3,8),(0x1fe1c8,3,9),(0x1fe471,3,10),(0x1fe700,3,11),(0x1fdee3,3,12),(0x139df437,3,15),(0x94e7f8a,3,24),(0x174e2910a,3,35),(0x2d674418,3,50),(0x30f7818b,3,54),(0xff025,4,4),(0x1fdb9a,4,5),(0x1fe1c2,4,6),(0x1fe4ab,4,7),(0x1fe226,4,8),(0x1fe2b9,4,9),(0x1fe49c,4,10),(0x1fe38d,4,11),(0x1fdd10,4,12),(0x623a3a6b,4,36),(0xfecfb,5,5),(0x1fe022,5,6),(0x1fe601,5,7),(0x1fdffa,5,8),(0x1fe732,5,9),(0x1fe73b,5,10),(0x1fe67f,5,11),(0x1fdc8e,5,12),(0xfeef0,6,6),(0x1fe699,6,7),(0x1fe1fa,6,8),(0x1fe1b4,6,9),(0x1fe126,6,10),(0x1fe175,6,11),(0x1fe06e,6,12),(0xfed2a,7,7),(0x1fe2c6,7,8),(0x1fe1bd,7,9),(0x1fe00f,7,10),(0x1fe0cc,7,11),(0x1fe443,7,12),(0xff0cc,8,8),(0x1fe14a,8,9),(0x1fe318,8,10),(0x1fe08a,8,11),(0x1fdfdf,8,12),(0xfecfc,9,9),(0x1fe1ed,9,10),(0x1fe1ba,9,11),(0x1fea3a,9,12),(0xfee00,10,10),(0x1fde8f,10,11),(0x1fe3f8,10,12),(0xfed09,11,11),(0x1fe2a3,11,12),(0x454bb32,11,33),(0x1443c8c4,11,51),(0x4684b066,11,54),(0x1880abde,11,56),(0x6faaee3c,11,61),(0xfedc1,12,12),(0x4ca9b683,12,56),(0xacd98b3,12,57),(0x2efb784,13,56),(0x8aeb19b,15,36),(0x69fd7b9,16,56),(0x2f34ac1,17,58),(0xb3e1743,18,35),(0x32caf5,24,26),(0x8bfa52bf,24,35),(0x4b6061fd,24,36),(0x2b25158,24,51),(0x156f30f5,24,57),(0x79accd,26,40),(0x9bd371,26,44),(0x62631e6,26,57),(0xfc1aacf,26,58),(0x7f757b3,31,35),(0x30bdefea,32,36),(0x202957b,32,56),(0x274933,33,40),(0x11d8441f,33,58),(0x1cbe19e5,34,44),(0xa32bfff,34,59),(0x59022cc7,35,46),(0x1784c95f,35,47),(0x2fc7df3b,35,53),(0x48662aa1,35,56),(0x12234ac3,35,59),(0x1c68232e,36,51),(0x3b00ae31,36,54),(0x5085adb8,36,56),(0x298f87,39,56),(0x2b43154,40,53),(0xd41f1d,40,54),(0xde9c05,40,56),(0x3a27b8,41,56),(0x80dc4c0,43,59),(0x39e75323,44,51),(0x2543767a,44,56),(0x52499c0,44,58),(0x97ee46f,45,54),(0x441749b5,45,57),(0x2956ba84,45,58),(0x3e45c21,46,57),(0x48a9e7df,47,54),(0x12155aaa,47,58),(0x1c102334,47,59),(0x94fa06d,50,57),(0xac4f34a,52,56),(0x4922d188,53,58),(0x393cb07,53,59),(0x34d18385,56,63),(0xc8a3848,57,59),(0x2572fab1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4cc97,![6,-4,-37,22,-26,-32,-6,-7,16,30,40,-39,-25]),(0x3b3fa8c,![1,0,3,3,-4,2,0,2,-4,-1,1,-1,3]),(54859,![5,-19,0,16,20,14,16,-24,18,-40,-1,25,33]),(0x4dfe08,![2,-2,1,0,4,0,-1,1,0,-2,0,2,0]),(0x61c07,![20,-15,8,0,40,-4,-10,11,3,-25,2,16,3]),(0x30a6fc9,![0,1,3,0,-1,2,0,1,-4,0,-1,2,3]),(0xb59b2,![2,11,29,0,-15,22,-3,11,-40,-4,-7,25,26]),(0xa2413,![8,-1,-8,0,1,-21,26,-20,-14,14,16,40,-15]),(0xf9c06,![20,-1,1,10,40,-13,8,1,8,-26,-4,32,-8]),(0x9e8b6,![25,-13,-10,-3,-14,-24,23,-16,-1,-4,40,-14,-13]),(0x5b6db,![26,-1,34,-9,-13,20,-4,20,-31,-40,13,-3,37]),(0x191d9a,![7,12,4,40,-7,-5,-2,20,-15,5,0,-5,-16]),(0x60cdf,![19,-36,-17,37,20,40,15,-32,0,-2,-22,-36,17])]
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
theorem conclusion : AffineWireTree.Solves t17691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17691

namespace W113Vega13.C00.N17692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x17bcd0bab661b7871bac,0x110101001120,[.raw 2 0x35ddf5f 12 0x13702013d0133012f022408]⟩,⟨2,0x4f4124c3c52a9435540,0x110210000111,[.raw 2 0x35f7fd5 8 0x13a020004013102]⟩,⟨2,0x48041c2c0b9d545dcda,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13d0136012d020108013c02]⟩,⟨2,0x2e98989c39deaaa580a,0x20110101100,[.raw 2 0x3fd775f 16 0x13d013c013b013901360a0130020c04]⟩,⟨2,0x14f3965a95cc6995edbe,0x1020110101100,[.raw 2 0x1fd775f 23 0x143b053a19360a2f01280a2406180410020f2d13013002]⟩,⟨2,0x739f9cd5aba784ddd2,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x35e74693c6cae816de6,0x1001010110021,[.raw 2 0x1f775fd 12 0x13d0133012f022408013702]⟩,⟨2,0x136f9d947bcaa289c366,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xa5a93b4c818fc35216e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x588e0ebe9f03a18f47a,0x1001210110001,[.raw 2 0x1f775fd 25 0xf3d053c05360a35052b1e24021d0219041802121415013702]⟩,⟨2,0xb337decbc119dab9160,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2ad1eb4c4c25456d370,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x165e397bfa385b923fa,0x2101111000,[.raw 2 0x3fdd57f 10 0x13c02013d0137013206]⟩,⟨2,0x82054307996381e6906,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012d020c04]⟩,⟨2,0x364c9fa9aab6bdb67ca,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x26cc1674238386ebf8,0x1001010210011,[.raw 2 0x1f77df5 38 0x13d0133012f022408193c01e13b01fa3864371936322c02280627022664232820501203db19]⟩,⟨2,0x6301689d59c78fac60a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1e9fc148d3d9c5e6b50,0x110101210001,[.raw 2 0x35dddfd 33 0x553d463b5f3805366e330f2d142c0329012801d22414231a20201201be1b012f02]⟩,⟨2,0x2a4c038afa960958688,0x110210000110,[.raw 2 0x35f7fd7 27 0x13a02053b0f360a3305320f31052e0421021a0a1702130c123717]⟩,⟨2,0x237329fc86401d00dd4,0x110120000110,[.raw 2 0x35dffd7 12 0x13a02013d013b0131020308]⟩,⟨2,0x696f2681620bb58b1ca,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17692.length) := [(0x6bec7c8dc1a1d92b8fa,3,40),(0x2f44d8986fa1adc1381c,12,17),(0x540b1c5d589fa495db4,13,14),(0x181ff17e920bdc248458,13,53),(0xfabd9659547a08c5c4a,13,61),(0x4d06da0a8d5abd3426e,14,57),(0x1cba0428ae0d12404838,14,58),(0x4fbd43f3558e70b1f2e,14,61),(0x12b61ceb4bdd0b9c043c,15,26),(0xd8a92d6bdf471836ce,15,56),(0xf44514395af91693822,15,59),(0x24a9d8e673b25f5dcf4,16,24),(0xf062e001cc24ffecd58,16,47),(0x26ef83a0b7961b7436d4,16,54),(0x18314e486ac5c965098,17,19),(0xdd7b84ef56946c0cd8a,17,48),(0x72444d070e2ed98f50,18,18),(0xb80c3d113b35d5ec5f0,19,44),(0x5ee399507dccd884eb4,22,56),(0x585465abafe2e71f3e6,22,59),(0x24e6e80280aa8cb73f88,22,61),(0x2016908566c4633fdf56,23,54),(0x910170e91bae0964084c,24,35),(0x4a0b5397f8eb3bdea34,24,54),(0x22b1d141251231c551f8,24,56),(0x4d32343d0c94637ab10,25,25),(0x2d587a6aa4be3071e96,25,44),(0x5720a4b419a8c226e710,25,59),(0x674a4e8c90ffd9d0c5c,26,26),(0x1fe7e1061e7909e22fe0,26,35),(0x476ac0a3aee9fcffcc,26,45),(0x11127352fc395cd694a,26,54),(0x1130ff962d01b887ed58,26,56),(0x2d8136fe8f57bd8acd38,26,58),(0x18fc7abd93fbb92f8226,26,59),(0x247b6af9f9795ee5aa80,26,61),(0x1d6da20c3b37786eca84,27,51),(0x1d4ff1aadbf16ae7932a,27,58),(0x4e606b1315340aa4a58,29,48),(0x2cb7675af6b6a9f7b35c,30,56),(0x139d799c83d826ac3e9e,31,54),(0x21e77c4520e54f6b574a,31,56),(0x212cee895c9b3e75dad6,31,61),(0x219c87b4ecceaed2f6f4,32,56),(0x820d20947bbf1180e68,32,58),(0xc97c5f2f5210b61ab44,33,33),(0x532fd5fb3061f62c7fc2,33,57),(0xabdbd195a29e02209c2,33,61),(0x5605b323f36995d5fad2,34,44),(0x8698f5dcd35e9094714,36,38),(0x27278d38bf69dbdaed0,38,51),(0x3a085a11a9beebbba88,38,58),(0x2a68a0a615587e41e2d,38,61),(0x12ddf85eea2238930b2,39,54),(0x291830586697c636ee,39,61),(0x1b364779721f162e798,40,53),(0xf906bd44af626b76e6,40,56),(0x23db4dc2a356381d349,40,59),(0x390652d93189e3c3b9,41,59),(0x21e209523e523765d6b,41,61),(0x687ce09fe4f6cb2378c,44,51),(0x2ad7165ec036f9d19707,44,58),(0x19778d7bf1203731c4ae,45,53),(0x2595030eae0c2055018f,45,58),(0x13f2e4078fe653aba6e2,46,58),(0x59d0ec21538895afdb2f,47,47),(0x2172b653ec56409fa486,53,57),(0x2bfc8b2d057007774e5f,53,59),(0x662087fd89c35d79454e,57,59),(0x16346f91565eb303a0df,58,59),(0x4ebce880f6291470de8f,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17692

namespace W113Vega13.C00.N17693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27dad8a,0x102100111100,[.raw 2 0x37df55f 12 0x13b0135012c020308012b02]⟩,⟨2,0x1c51b1f,0x110210000111,[.raw 2 0x35f7fd5 8 0x13a020004013102]⟩,⟨2,0x66e555b,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0xf2926,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x925154b,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0xf2be637,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xbed29ea,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1e2c9,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x5601c42,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x58cd0eb,0x110210000110,[.raw 2 0x35f7fd7 23 0x13a020a36053305320a31052e04210219061708122313]⟩,⟨2,0x3f7883,0x1021011010011,[.raw 2 0x1f75df5 19 0x5330a2b022102190218020f020d0f0f013802]⟩,⟨2,0x16e14f0,0x120110101100,[.raw 2 0x37d775f 10 0x1380207040133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17693.length) := [(0x2613c,0,0),(0x4c4c2,0,1),(0x4c216,0,2),(0x4c3e3,0,3),(0x4c288,0,4),(0x4c221,0,5),(0x4c377,0,6),(0x4c290,0,7),(0x4c40e,0,8),(0x4c4d0,0,9),(0x4c48a,0,10),(0x4c2a0,0,11),(0x4c35f,0,12),(0x26085,1,1),(0x4c3f6,1,2),(0x4c39b,1,3),(0x4c556,1,4),(0x4c455,1,5),(0x4c475,1,6),(0x4c252,1,7),(0x4c37c,1,8),(0x4c17a,1,9),(0x4c3d8,1,10),(0x4c462,1,11),(0x4c2d3,1,12),(0x260a1,2,2),(0x4c305,2,3),(0x4c132,2,4),(0x4c1b9,2,5),(0x4c52f,2,6),(0x4c078,2,7),(0x4c51a,2,8),(0x4c508,2,9),(0x4c564,2,10),(0x4c2a0,2,11),(0x4c2ed,2,12),(0x261f8,3,3),(0x4c4db,3,4),(0x4c277,3,5),(0x4c2da,3,6),(0x4c405,3,7),(0x4c3f2,3,8),(0x4c329,3,9),(0x4c3ab,3,10),(0x4c3c9,3,11),(0x4c2b4,3,12),(0x14a2b292d,3,35),(0x4b6a17,3,40),(0x36d49f72,3,45),(0x52e27268,3,54),(0x41e9c515,3,56),(0x47af07a6,3,57),(0x2609e,4,4),(0x4c226,4,5),(0x4c305,4,6),(0x4c21c,4,7),(0x4c3d1,4,8),(0x4c5bc,4,9),(0x4c57a,4,10),(0x4c038,4,11),(0x4c31b,4,12),(0x260b8,5,5),(0x4c4c6,5,6),(0x4c22f,5,7),(0x4c4ec,5,8),(0x4c4ca,5,9),(0x4c47f,5,10),(0x4c43d,5,11),(0x4c3b3,5,12),(0x26118,6,6),(0x4c5cb,6,7),(0x4c231,6,8),(0x4c373,6,9),(0x4c18f,6,10),(0x4c313,6,11),(0x4c48e,6,12),(0x25f63,7,7),(0x4c574,7,8),(0x4c488,7,9),(0x4c66e,7,10),(0x4c29e,7,11),(0x4c223,7,12),(0x260f1,8,8),(0x4c2e2,8,9),(0x4c235,8,10),(0x4c34b,8,11),(0x4c428,8,12),(0x260ba,9,9),(0x4c25d,9,10),(0x4c4f7,9,11),(0x4c395,9,12),(0x260a3,10,10),(0x4c454,10,11),(0x4c37d,10,12),(0x25fbf,11,11),(0x4c38d,11,12),(0x5cdf1571,11,54),(0x26167,12,12),(0xff04249,12,56),(0xf6f6f75,14,58),(0x263c871f,15,36),(0x3ffe3ea,18,35),(0x1c8f837,18,54),(0xae0031aa,24,35),(0x44c20b3d,24,36),(0x10092de,24,51),(0x15596b8a,24,57),(0x4459432,24,58),(0x1b159f5f,25,56),(0x1ef5a1,26,40),(0x262d054,26,44),(0xb79e628,26,45),(0x112a3eb1,26,57),(0xb19e7b,31,35),(0x1a894fda,32,36),(0x646f818,32,59),(0x2016098,33,36),(0x3157ae,33,40),(0x7d0e2f8,33,44),(0x1236496e,33,45),(0x18a081df,33,58),(0x1fc892b6,33,59),(0xe13ac90d,35,45),(0x62b7cda9,35,46),(0x19671ce5,35,47),(0x12ade60d,35,56),(0x179c4db5,36,44),(0x4850102,36,45),(0x294d4d6c,36,51),(0x1433ac4d,36,53),(0x28b6dec5,36,54),(0x8a159b0,36,58),(0x3eebb63,40,53),(0x2664dc2,40,54),(0x17cb6c94,44,51),(0x87ee2eb,44,53),(0x37feb628,44,56),(0x3e990499,44,58),(0xd907d80,44,59),(0x3544a57e,45,45),(0x56236d23,45,54),(0x6263d802,45,57),(0x8122b18,46,54),(0x5ce4b13a,47,54),(0x5e955d,47,56),(0x4796b1b,47,57),(0x12e38137,47,58),(0x247fb374,49,56),(0x7b8a5c2,50,58),(0xfd2c4da,51,56),(0x2aa0538,52,54),(0x22e5184e,53,57),(0x62ffa070,53,58),(0x47adc09c,54,56),(0x633914a,55,56),(0x3a37ede,55,58),(0x3c0bff6b,56,59),(0xd1637ef,58,58),(0x1b6e8d7b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(409,![20,-16,22,2,40,9,-13,30,-10,-28,-16,22,3]),(12572,![8,-16,-15,0,14,-6,-21,16,11,17,3,-27,-40]),(0xb7d5d,![4,-29,-19,1,28,-20,30,-40,27,-16,23,34,-20]),(21667,![15,-34,10,12,-11,40,9,-24,-18,-13,9,-28,-3]),(0xb19aa,![17,-4,0,16,40,-9,-14,13,1,-15,0,10,-16]),(0xe5467,![6,-11,-19,-12,0,-5,0,-8,26,-5,11,-40,-25]),(0x27f29e1,![2,0,2,3,-2,2,-1,3,-1,-3,0,-4,2]),(0xfd9336,![2,-1,1,-1,0,2,4,-3,-1,-3,0,1,-2]),(0x6b9c7,![21,1,18,5,40,10,-16,19,-5,-15,-30,17,-29]),(0x1c9a0e1,![0,0,1,0,1,0,2,-1,0,-3,0,4,4]),(0x20ff2b6,![1,1,4,1,-3,3,0,2,-4,-2,0,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t17693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17693

namespace W113Vega13.C00.N17695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x30e6c7f36fbb864dee8fc4,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0xa8945b9198224623f382bc,0x110110002110,[.raw 2 0x35d7fd7 6 0x13902013a02]⟩,⟨2,0x87094d9a1546223bd54470,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x9e1fe5bd1252e08ea0cdac,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x5241034eeeb2c5b9d0c8a4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x2d3ac392686f03181f946,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x47ea507f19a30583a3b24e,0x110010001211,[.raw 2 0x35f7f75 10 0x13b0201320131012c06]⟩,⟨2,0x72b9c2012f185a950ec86,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x36743b1b35c66494fc10c6,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1c0bb1e3c7c704badb3794,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x1b6fbb5d9c2e55275cf1f8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4e5a31fb0e6f975bc2747e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0xcfabec3152467a4454836,0x121001010011,[.raw 2 0x377ddf5 8 0x130020136020704]⟩,⟨2,0xa606d9b3f2f62457305e2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17695.length) := [(0x129f0408d74220178373694,12,19),(0xc5f9e535de99b48320e28,13,14),(0x57eb742fca0d93c985e24,13,17),(0x31e4e91fc8da3c73f1defc,13,18),(0x7b350bdb1444cd947144de,13,50),(0x603adc7aa9bc5a1b00fa82,13,55),(0x1123fb81cf1bf31aa3a748,14,14),(0x1495e9274d21fa1b889cf50,14,47),(0x6d673c183d1ddae2b9dd68,14,50),(0x4198b15a6865823c69e7a,14,57),(0x39ee73faee77882ade9b80,14,59),(0x2bd622f293ecedefd26978,15,24),(0x3153b9dc240b988401c13a,15,46),(0x175dfd8f00b5faad28983f4,15,59),(0x2ddfdec31fb33018500896,16,44),(0x128e734c2f5dcade82b497e,16,54),(0x2ec47946f2bba8a43ab3c4,17,17),(0x303c445b08ae0f32064170,17,19),(0x107731924da4dbc9b0f240,18,18),(0x27430a61350d51af599df4,18,54),(0xd17d3d59375773284ce90,18,55),(0x20484d5d781da4bf35854c,18,56),(0x88a92301dfecb117fb0c2,19,44),(0x8fb2f9807a24cde07a3212,20,44),(0x320cfd2bdcbfb93aa153ea,21,47),(0x48adec0fa6dfe6fd601550,21,57),(0xbf56bbb5943108a7f3288c,21,59),(0xfa31ace469a5ed6ca1e1dc,22,36),(0x61ec333598b67c344796de,22,57),(0x212b998eaec0e84dac8fd6,23,56),(0xe1080efe7c10a0cd2bd20,24,32),(0x33656511cf1e3cd60029b84,24,35),(0x3e390e8b264cef5ab3ece,24,40),(0x8449c3d39f0c29742f2930,24,51),(0x11773b3fe99ec7a8e0c6caa,24,54),(0xb61f24b26bce1707044270,25,25),(0x1d9029c0807963b61196fc,25,26),(0x179a62498dfbaf023fd5804,25,53),(0xcb09bf04521854c6433852,25,54),(0xd01233b24ba7822b491f06,26,59),(0x47de0ad5f08e7c0ccd6ece,27,51),(0x746bd828639eb80d758c82,27,53),(0x86b0e77059778b4f366800,29,29),(0x7d87908b09f1407c463cae,29,52),(0x5eceb76b0b6fb69cc5c718,30,46),(0x12823429c4de70c2d3be914,31,35),(0x1ca07db3b60094f540e0762,31,51),(0x5d87002a243d57fccbd80a,31,53),(0x534e96f6887dc80fde3f5c,31,59),(0x10cb555764b69ea133f6970,32,44),(0xdf957469569d823d2c3182,33,44),(0xf445601d6061e2d8a87d72,33,59),(0x1afb827ac067b8a0b650c6,36,38),(0x2246c8587c4848be0285c4,36,40),(0xa55269c1ccfae353972d6,36,42),(0x1505c7d2e4f2359a8dbe7,38,46),(0x244576edd24acd2487c67a,38,51),(0xb1422f666021200f3133c,38,53),(0xabece5afbd1824df4887c,38,59),(0xfbe9a6a94de661fd2309a,39,47),(0x21b9743c439900159bd72,39,51),(0xd9e3829782fa3595594f5,39,54),(0x934dc5c9f1b8ae459c3b2,39,55),(0x89a810b84958eee13e16c,39,56),(0xce287a1239b26e3b3ffe4,39,58),(0x270fd67b244bfe851645d,40,51),(0x11fdda53b75c8452d866fc,40,53),(0x1f169ff3f1965d5d58c39f,40,54),(0x269a4f3cb445f50aa08d2,40,55),(0x47d445fa824c73a199ade0,40,58),(0xbb24c8676c3388b28e46,40,59),(0x177b29e9deac19d770590a,41,44),(0x11d055208a37a1106e828,41,53),(0x14473f9949810d211a339a,41,54),(0x23b4b693606b5e380cbcee,41,59),(0x359b74a3aa0b4613bfa7c,42,59),(0xaaffdb39f0cfc0a7620be0,44,54),(0x6a80f254b9aef92596d91c,46,54)]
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
theorem conclusion : AffineWireTree.Solves t17695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17695

namespace W113Vega13.C00.N17697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf7dd2bf6594baf008403c0,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,0x6340ef97c213a6a173a768,0x110210001110,[.raw 2 0x35f7f57 8 0x13902013b020004]⟩,⟨2,0xf9d423b1e8470c99fe7f80,0x110101001200,[.raw 2 0x35ddf7f 32 0x13c02019132052e018c2c042914242822021d681a081904180213080d02a219]⟩,⟨2,0xf63399542c316683ce765e,0x110102001100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩,⟨2,0x15f115643563d3d37f9429e,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x2971398f0a0dec2847d696,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x27730c63fcd55674ac47a2,0x110110002110,[.raw 2 0x35d7fd7 6 0x13902013a02]⟩,⟨2,0xc5bedcb3f9638e45cf7b6,0x10101010021,[.raw 2 0x3ddddfd 10 0x133022404012f020b04]⟩,⟨2,0x3ec03ca76c712a3c2ca1fc,0x21001010011,[.raw 2 0x3f7ddf5 10 0x133020138020c020706]⟩,⟨2,0x67ad76c67f9eeaba82d6ec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x78403ff0a0f6411bf2ed8a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x4c93ed7847c760cdcf7778,0x10210001111,[.raw 2 0x3df7f55 12 0x1350224020306013b020b04]⟩,⟨2,0x889b7a577448afce04b0bc,0x10110000112,[.raw 2 0x3dd7fd7 10 0x135022404013a020b04]⟩,⟨2,0x189533df7a6f89b875e470,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x607cab9465306b6b8c0d6,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e020c04013c020404]⟩,⟨2,0x74f3c8a23f92d883a7af20,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17697.length) := [(0x1844b55019ca2357e4233c,11,17),(0x106f79974b49c59fa18d64,11,39),(0xa725d2e25b150d10dee5bc,13,13),(0x1aef256c528b42fc1e6e98,13,14),(0x95b6636acea1e580dcdd98,13,18),(0x2fb179ce919351a5c607e2,13,53),(0x1acb48e27f6aea769ed98c8,13,60),(0x1590592fa2b5be51af91fa,14,47),(0xab79bd0d29a9c89b4c1f86,14,50),(0x28e9966425676349a98d79e,14,57),(0x6a1aaaaf4a3641b08d8ac8,15,15),(0x15ffd7f28555ef6a1c2f38,15,18),(0x33c2cf7af07b07779d254,15,24),(0x1711f69760284ca8bb1bd10,15,26),(0x29addd3ed5a8d33df0d6c7c,15,36),(0x136a5a38990574cc7b56e30,15,56),(0x1ba85f3c843e0f6460785f0,15,57),(0xe751c9d48faf5d4c2a4e62,17,56),(0x918b5335c786efde8aee0c,18,18),(0x22c8ce395e6e2113ebebe8,18,33),(0x9ade11c3c213bacc9ec9a0,18,48),(0x1ff572dc7e5f3d90251149c,18,54),(0x20b80927c9925b388cea08,19,19),(0x6dbc13ee98216ee8a6a67c,19,24),(0x18d699d0a1e8752b3ddbee,19,50),(0x2c7d20f0a01f46924a013e0,21,36),(0x139a721af47e880a2ddafa8,22,57),(0xf3361545dfd3b217ad99c,23,54),(0xb4706a8225c3bcc1d05860,24,25),(0x19aece02a6aecdf2e977e,24,41),(0x26cd9836d20623cfbf0319e,24,51),(0xd36bd563fcdf4ae066918c,24,54),(0x14bbab6497cb2cfac367548,25,25),(0xf06ab1b6f77219b5e35718,25,46),(0x87a13c2d9b2ab44de058ee,26,46),(0x142981e28b62d0b92b9e9ae,26,50),(0xb18d8c48bbbc08bfb58a52,26,53),(0x2723eb705289859542121f8,26,56),(0x25f10775f7290fa3eb3b486,26,57),(0xce2e46c87e2db77f91c262,27,53),(0xcb2101dd73c6b3f5877ad0,28,53),(0x1c081ad3ce5d6061f349004,28,57),(0xd90693ccbe26eafb5d139c,29,29),(0x1cbdb807f11189967b079c6,29,44),(0x4be7ebe813ae99ee87dcd0,30,56),(0xa06d8d6b47d86e6d773a0,31,34),(0xc95c6285ea13b13bb1cd8c,31,53),(0x1573c74846a747d3927d684,31,56),(0x2614aca08c5e95ddf78fd08,32,36),(0x3bf4db4ac40c617b0a53b2,32,57),(0x23791a3da1b2adc80a8d09a,32,60),(0x2e5e853d67e70d64aa2a8c,33,33),(0x1391626e8e12b0e7b4d91f8,33,36),(0x2cab164aac14b6df764bc3e,33,53),(0xf6cf3749b56ce0d03e73c4,33,57),(0x1580641e4076a0ec538b06a,33,60),(0x2c0dcaa650ed10a2c36764,34,40),(0x242636970e86453fcd5b8,34,42),(0xc718b41d744e509c44bfe,35,40),(0x4bd6272075090d089bea54,36,41),(0x21d95f8adfc74f39cb1d06,38,53),(0x39f8a5c6b58dcf2ed3d546,38,56),(0x2971b2df8915d4ab47cb96,38,60),(0x7fe0f62ea11471b1f3b80,39,47),(0x1ba6a7b2488112e9be1524,39,60),(0xbd83922ddbefc699865f1,40,51),(0xb1ba88b553144c39d5173,40,53),(0x45d2de539a7d48e1d3421c,40,58),(0x10f48f9ecef239340221d9,41,46),(0x47fb12fc609ec258d92d8d,41,53),(0x5af33df31e67de5b2f82fb,41,60),(0x1804c78976974b315ec3d0,42,47),(0x47586e4b963abf31afd6ef,42,54),(0xbdb3386b032d4b2b1d4dac,44,44),(0x64456a5655eb6c895d925,54,54),(0x4c3f2653c2b262974c057b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17697

namespace W113Vega13.C00.N17698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x41626,0x110101001120,[.raw 2 0x35ddf5f 6 0x13702013c02]⟩,⟨2,0x19b59,0x120110101100,[.raw 2 0x37d775f 10 0x1380207040133020c04]⟩,⟨2,34228,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,6340,0x110210001111,[.raw 2 0x35f7f55 8 0x139020004013b02]⟩,⟨2,0x1f69d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x23fe7,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,71196,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1b09f,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,84045,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,44222,0x110210001110,[.raw 2 0x35f7f57 8 0x13902013b020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17698.length) := [(9859,0,0),(20385,0,1),(20730,0,2),(19567,0,3),(21052,0,4),(20409,0,5),(20082,0,6),(20361,0,7),(19917,0,8),(19826,0,9),(20277,0,10),(20357,0,11),(20115,0,12),(66983,0,54),(10103,1,1),(20136,1,2),(20463,1,3),(19802,1,4),(20295,1,5),(20315,1,6),(20407,1,7),(20293,1,8),(20252,1,9),(20312,1,10),(20180,1,11),(20465,1,12),(19345,1,24),(10109,2,2),(20788,2,3),(20832,2,4),(20044,2,5),(20016,2,6),(20199,2,7),(20166,2,8),(20112,2,9),(20493,2,10),(20207,2,11),(20007,2,12),(9659,3,3),(21118,3,4),(20368,3,5),(20137,3,6),(20239,3,7),(20004,3,8),(19940,3,9),(20192,3,10),(20426,3,11),(19941,3,12),(0x725e3,3,24),(0x144941,3,54),(0xd33c7,3,56),(10423,4,4),(20098,4,5),(19582,4,6),(20591,4,7),(19330,4,8),(19708,4,9),(20741,4,10),(20479,4,11),(21341,4,12),(10035,5,5),(20329,5,6),(20029,5,7),(20548,5,8),(20516,5,9),(20170,5,10),(20270,5,11),(19959,5,12),(10256,6,6),(20173,6,7),(20547,6,8),(20570,6,9),(20059,6,10),(20221,6,11),(20293,6,12),(9951,7,7),(20459,7,8),(20515,7,9),(20158,7,10),(20326,7,11),(19790,7,12),(10134,8,8),(20292,8,9),(20132,8,10),(20120,8,11),(20633,8,12),(10100,9,9),(20197,9,10),(20081,9,11),(20353,9,12),(10121,10,10),(20388,10,11),(20208,10,12),(10085,11,11),(0x11bbd8,11,12),(0x8bfd0,11,26),(0xd1cd9,11,54),(0xce4d5,11,58),(0xac1fc,12,12),(94804,12,24),(0x2325a,13,53),(0x37ec5,13,58),(45594,15,45),(53082,15,53),(0x23a13,15,57),(0x4fd96,17,56),(0x5383c,18,51),(0x9051e,23,56),(0x121ebf,24,35),(0x1cff6,24,36),(32483,24,48),(75626,24,54),(66100,24,56),(0x1c9ad,24,58),(0x9a01d,24,60),(0x1c35e,26,35),(0x39cf4,26,57),(51850,29,44),(0x4d242,29,55),(9331,30,56),(0x699bf,31,56),(0x268d6,32,36),(5690,33,40),(27503,33,56),(0x928ab,33,57),(0x147a56,34,35),(0x17769c,34,54),(0xf86ae,35,35),(0xd87ef,35,46),(0x37f74,35,60),(18842,36,38),(1523,36,40),(0x30b64a,36,44),(0x4d9b1,36,51),(0x235f73,36,53),(0x2015df,36,54),(0x33a4d6,36,58),(32400,38,53),(11834,40,51),(12246,40,54),(20737,40,55),(685,40,58),(27248,44,45),(0x25c24,44,46),(0x8b520,44,48),(0x28044,44,51),(0x4d9eb,44,53),(0xc720b,44,56),(0x80004,44,57),(0x9f5d6,45,53),(0xfbd43,45,57),(0x20d401,45,60),(58658,46,56),(0xfc386,47,54),(0x27983,47,60),(44075,50,57),(0xace1e,51,53),(0x8e299,53,53),(0x1b308,53,57),(15601,54,56),(0xaa3c9,54,57),(0x214ca,55,59),(0x433a6,56,56),(49455,56,58),(0x83be1,57,57),(0x32b41,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1065,![14,-7,16,12,40,-6,-19,1,-19,-15,11,7,6]),(422,![6,14,33,-14,-4,-20,-21,-40,13,39,-27,39,31]),(526,![37,-4,-25,40,2,-21,-1,-18,20,20,3,-3,-24]),(864,![17,-11,1,24,-30,4,-3,14,-12,-3,6,0,40])]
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
theorem conclusion : AffineWireTree.Solves t17698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17698

namespace W113Vega13.C00.N17699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3e920,0x110102001110,[.raw 2 0x35dff57 8 0x137020139020704]⟩,⟨2,0x29965,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020704013002]⟩,⟨2,83508,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,76766,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,46224,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,77945,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,78601,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,3308,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x133020c040138020704]⟩,⟨2,83454,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,45058,0x110110201110,[.raw 2 0x35d7f57 10 0x1370222020706013902]⟩,⟨2,78507,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17699.length) := [(2371,0,0),(6357,0,1),(6482,0,2),(5859,0,3),(5078,0,4),(5921,0,5),(5827,0,6),(5971,0,7),(5347,0,8),(5731,0,9),(5186,0,10),(5863,0,11),(6589,0,12),(2510,1,1),(5007,1,2),(6004,1,3),(5967,1,4),(5396,1,5),(5740,1,6),(5388,1,7),(5946,1,8),(5810,1,9),(6479,1,10),(5498,1,11),(5668,1,12),(2486,2,2),(5930,2,3),(6034,2,4),(5445,2,5),(5696,2,6),(5421,2,7),(5992,2,8),(5779,2,9),(6482,2,10),(5471,2,11),(5473,2,12),(0x7bbd2,3,3),(5536,3,4),(5847,3,5),(5289,3,6),(6439,3,7),(5447,3,8),(5286,3,9),(5611,3,10),(6030,3,11),(6433,3,12),(0x1ff30,3,15),(0xbdd01,3,24),(0x1e76a,3,33),(18167,3,36),(6126,3,38),(90033,3,44),(0xd5eaa,3,45),(0x81695,3,54),(0x8d67e,3,55),(0x22d91a,3,56),(2690,4,4),(5887,4,5),(5938,4,6),(5535,4,7),(5594,4,8),(6011,4,9),(5420,4,10),(5658,4,11),(5941,4,12),(99777,4,56),(2709,5,5),(5899,5,6),(5362,5,7),(5878,5,8),(5827,5,9),(6165,5,10),(5457,5,11),(5636,5,12),(2848,6,6),(5669,6,7),(5863,6,8),(5789,6,9),(5461,6,10),(5795,6,11),(5113,6,12),(2896,7,7),(5596,7,8),(5619,7,9),(6413,7,10),(5557,7,11),(6556,7,12),(2843,8,8),(5898,8,9),(5387,8,10),(5730,8,11),(5596,8,12),(2903,9,9),(5409,9,10),(5828,9,11),(5099,9,12),(2474,10,10),(6083,10,11),(6001,10,12),(2828,11,11),(6045,11,12),(0xd3a4b,11,13),(34077,11,15),(0xbaeff,11,24),(20357,11,32),(0xd1aff,11,33),(0x1516c3,11,51),(20591,11,53),(0xdc164,11,54),(0x19160c,11,55),(0x4a442,11,56),(3082,12,12),(0x27ea1,12,53),(0x48271,13,46),(89323,13,53),(0x1e7b6,13,57),(43804,14,47),(0x45786,15,36),(4833,15,53),(0x245a2,15,56),(31664,16,45),(0x2f2f6,16,53),(0x60b82,16,56),(56011,16,57),(0x17381f,24,34),(40301,24,35),(0xabd5c,24,36),(0x4349c,24,43),(46912,24,46),(0x552e5,24,48),(31883,24,55),(0x7f13b,24,56),(0x37388,26,56),(0x94cf0,29,45),(0x3b902,29,57),(0x3d45e,31,56),(0x7ecda,32,36),(50549,33,36),(22727,33,55),(0x2c67c,33,56),(5491,34,40),(0xe4f13,34,45),(0x7b582,34,57),(0x17e60f,36,45),(0xb9349,36,53),(0x71f8f,36,54),(0x433fc8,36,57),(5762,38,53),(6247,40,57),(28509,44,47),(0xda34d,44,56),(0xe8374,45,47),(0x136a59,45,53),(0x52382,47,47),(0x3086a,47,53),(0xd5dcf,47,54),(0x17baf3,47,57),(0x654fe,52,57),(0xc17bc,53,55),(0x9ed09,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2568,![2,-12,-10,-27,14,-1,13,-26,14,14,2,-11,-40]),(21123,![1,-2,-4,1,-1,4,-1,3,-2,0,1,-1,0]),(736,![17,-36,-34,6,9,-23,18,-40,15,21,37,-20,-8]),(1525,![10,-26,-29,-10,-25,40,-19,5,-6,24,-7,-1,17]),(4128,![4,-2,-2,-1,3,0,-1,0,1,-1,1,0,-4]),(317,![38,-16,-21,-11,28,1,-11,4,13,-10,9,1,-40]),(478,![5,13,16,-4,-4,15,-20,40,-15,-30,-2,-3,2]),(33116,![0,2,2,1,2,-3,2,-2,2,1,-2,1,-4]),(48174,![3,-1,-1,3,2,-4,-1,0,2,0,3,1,1]),(511,![8,-17,-10,8,0,7,6,-19,2,5,7,-40,-10])]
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
theorem conclusion : AffineWireTree.Solves t17699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17699

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17699 : AffineWireTree.Solves t17699 goal := N17699.conclusion
theorem solve17698 : AffineWireTree.Solves t17698 goal := N17698.conclusion
theorem solve17697 : AffineWireTree.Solves t17697 goal := N17697.conclusion
theorem solve17696 : AffineWireTree.Solves t17696 goal := AffineWireTree.combine t17696 l17696 goal solve17697 solve17698
theorem solve17695 : AffineWireTree.Solves t17695 goal := N17695.conclusion
theorem solve17694 : AffineWireTree.Solves t17694 goal := AffineWireTree.combine t17694 l17694 goal solve17695 solve17696
theorem solve17693 : AffineWireTree.Solves t17693 goal := N17693.conclusion
theorem solve17692 : AffineWireTree.Solves t17692 goal := N17692.conclusion
theorem solve17691 : AffineWireTree.Solves t17691 goal := N17691.conclusion
theorem solve17690 : AffineWireTree.Solves t17690 goal := N17690.conclusion
theorem solve17689 : AffineWireTree.Solves t17689 goal := AffineWireTree.combine t17689 l17689 goal solve17690 solve17691
theorem solve17688 : AffineWireTree.Solves t17688 goal := N17688.conclusion
theorem solve17687 : AffineWireTree.Solves t17687 goal := AffineWireTree.combine t17687 l17687 goal solve17688 solve17689
theorem solve17686 : AffineWireTree.Solves t17686 goal := AffineWireTree.combine t17686 l17686 goal solve17687 solve17692
theorem solve17685 : AffineWireTree.Solves t17685 goal := N17685.conclusion
theorem solve17684 : AffineWireTree.Solves t17684 goal := AffineWireTree.combine t17684 l17684 goal solve17685 solve17686
theorem solve17683 : AffineWireTree.Solves t17683 goal := AffineWireTree.combine t17683 l17683 goal solve17684 solve17693
theorem solve17682 : AffineWireTree.Solves t17682 goal := AffineWireTree.combine t17682 l17682 goal solve17683 solve17694
theorem solve17681 : AffineWireTree.Solves t17681 goal := AffineWireTree.combine t17681 l17681 goal solve17682 solve17699
theorem solve17680 : AffineWireTree.Solves t17680 goal := N17680.conclusion
theorem solve17679 : AffineWireTree.Solves t17679 goal := N17679.conclusion
theorem solve17678 : AffineWireTree.Solves t17678 goal := AffineWireTree.combine t17678 l17678 goal solve17679 solve17680
theorem solve17677 : AffineWireTree.Solves t17677 goal := N17677.conclusion
theorem solve17676 : AffineWireTree.Solves t17676 goal := AffineWireTree.combine t17676 l17676 goal solve17677 solve17678
theorem solve17675 : AffineWireTree.Solves t17675 goal := AffineWireTree.combine t17675 l17675 goal solve17676 solve17681
theorem solve17674 : AffineWireTree.Solves t17674 goal := N17674.conclusion
theorem solve17673 : AffineWireTree.Solves t17673 goal := N17673.conclusion
theorem solve17672 : AffineWireTree.Solves t17672 goal := AffineWireTree.combine t17672 l17672 goal solve17673 solve17674
theorem solve17671 : AffineWireTree.Solves t17671 goal := N17671.conclusion
theorem solve17670 : AffineWireTree.Solves t17670 goal := AffineWireTree.combine t17670 l17670 goal solve17671 solve17672
theorem solve17669 : AffineWireTree.Solves t17669 goal := N17669.conclusion
theorem solve17668 : AffineWireTree.Solves t17668 goal := N17668.conclusion
theorem solve17667 : AffineWireTree.Solves t17667 goal := AffineWireTree.combine t17667 l17667 goal solve17668 solve17669
theorem solve17666 : AffineWireTree.Solves t17666 goal := N17666.conclusion
theorem solve17665 : AffineWireTree.Solves t17665 goal := AffineWireTree.combine t17665 l17665 goal solve17666 solve17667
theorem solve17664 : AffineWireTree.Solves t17664 goal := N17664.conclusion
theorem solve17663 : AffineWireTree.Solves t17663 goal := N17663.conclusion
theorem solve17662 : AffineWireTree.Solves t17662 goal := N17662.conclusion
theorem solve17661 : AffineWireTree.Solves t17661 goal := AffineWireTree.combine t17661 l17661 goal solve17662 solve17663
theorem solve17660 : AffineWireTree.Solves t17660 goal := N17660.conclusion
theorem solve17659 : AffineWireTree.Solves t17659 goal := AffineWireTree.combine t17659 l17659 goal solve17660 solve17661
theorem solve17658 : AffineWireTree.Solves t17658 goal := AffineWireTree.combine t17658 l17658 goal solve17659 solve17664
theorem solve17657 : AffineWireTree.Solves t17657 goal := AffineWireTree.combine t17657 l17657 goal solve17658 solve17665
theorem solve17656 : AffineWireTree.Solves t17656 goal := AffineWireTree.combine t17656 l17656 goal solve17657 solve17670
theorem solve17655 : AffineWireTree.Solves t17655 goal := AffineWireTree.combine t17655 l17655 goal solve17656 solve17675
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17625 : Valid t17625 x := by
      refine push_valid 38 t17513 ⟨negLinear l17513, true⟩ x v17513 ?_
      change 0 < evalLinear (negLinear l17513) x
      rw [evalLinear_neg, e17513]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e17625 : evalLinear l17625 x = signedMass w 5767 := eval_mask w 5767 l17625 (by decide +kernel)
    have v17626 : Valid t17626 x := by
      refine push_valid 38 t17625 ⟨l17625, false⟩ x v17625 ?_
      change 0 ≤ evalLinear l17625 x
      rw [e17625]
      exact hpos 5767 (by decide)
    have e17626 : evalLinear l17626 x = signedMass w 1619 := eval_mask w 1619 l17626 (by decide +kernel)
    have v17627 : Valid t17627 x := by
      refine push_valid 38 t17626 ⟨l17626, false⟩ x v17626 ?_
      change 0 ≤ evalLinear l17626 x
      rw [e17626]
      exact hpos 1619 (by decide)
    have e17627 : evalLinear l17627 x = signedMass w 5255 := eval_mask w 5255 l17627 (by decide +kernel)
    have v17653 : Valid t17653 x := by
      refine push_valid 38 t17627 ⟨negLinear l17627, true⟩ x v17627 ?_
      change 0 < evalLinear (negLinear l17627) x
      rw [evalLinear_neg, e17627]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e17653 : evalLinear l17653 x = signedMass w 1671 := eval_mask w 1671 l17653 (by decide +kernel)
    have v17654 : Valid t17654 x := by
      refine push_valid 38 t17653 ⟨l17653, false⟩ x v17653 ?_
      change 0 ≤ evalLinear l17653 x
      rw [e17653]
      exact hpos 1671 (by decide)
    have e17654 : evalLinear l17654 x = signedMass w 5420 := eval_mask w 5420 l17654 (by decide +kernel)
    have v17655 : Valid t17655 x := by
      refine push_valid 38 t17654 ⟨l17654, false⟩ x v17654 ?_
      change 0 ≤ evalLinear l17654 x
      rw [e17654]
      exact hpos 5420 (by decide)
    exact solve17655 x (fun j => hw.nonneg _) (weights_mass w hw) v17655
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
