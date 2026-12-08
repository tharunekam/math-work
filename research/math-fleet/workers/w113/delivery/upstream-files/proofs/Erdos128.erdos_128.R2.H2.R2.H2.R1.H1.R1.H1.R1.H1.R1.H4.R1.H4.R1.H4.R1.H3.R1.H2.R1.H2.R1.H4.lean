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
def t17977 := AffineClosure.negative t17653 l17653
def l17977 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18131 := AffineClosure.negative t17977 l17977
def l18131 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18132 := AffineClosure.positive t18131 l18131
def l18132 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18133 := AffineClosure.positive t18132 l18132
def t18134 := AffineClosure.negative t18132 l18132
def l18134 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t18135 := AffineClosure.positive t18134 l18134
def l18135 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t18136 := AffineClosure.positive t18135 l18135
def t18137 := AffineClosure.negative t18135 l18135
def l18137 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18138 := AffineClosure.positive t18137 l18137
def l18138 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18139 := AffineClosure.positive t18138 l18138
def l18139 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18140 := AffineClosure.positive t18139 l18139
def t18141 := AffineClosure.negative t18139 l18139
def t18142 := AffineClosure.negative t18138 l18138
def l18142 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18143 := AffineClosure.positive t18142 l18142
def t18144 := AffineClosure.negative t18142 l18142
def l18144 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18145 := AffineClosure.positive t18144 l18144
def t18146 := AffineClosure.negative t18144 l18144
def t18147 := AffineClosure.negative t18137 l18137
def l18147 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t18148 := AffineClosure.positive t18147 l18147
def l18148 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18149 := AffineClosure.positive t18148 l18148
def t18150 := AffineClosure.negative t18148 l18148
def t18151 := AffineClosure.negative t18147 l18147
def t18152 := AffineClosure.negative t18134 l18134
def l18152 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t18153 := AffineClosure.positive t18152 l18152
def l18153 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t18154 := AffineClosure.positive t18153 l18153
def l18154 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t18155 := AffineClosure.positive t18154 l18154
def l18155 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18156 := AffineClosure.positive t18155 l18155
def t18157 := AffineClosure.negative t18155 l18155
def t18158 := AffineClosure.negative t18154 l18154
def t18159 := AffineClosure.negative t18153 l18153
def l18159 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18160 := AffineClosure.positive t18159 l18159
def t18161 := AffineClosure.negative t18159 l18159
def t18162 := AffineClosure.negative t18152 l18152
def l18162 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18163 := AffineClosure.positive t18162 l18162
def t18164 := AffineClosure.negative t18162 l18162
def l18164 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18165 := AffineClosure.positive t18164 l18164
def t18166 := AffineClosure.negative t18164 l18164
def t18167 := AffineClosure.negative t18131 l18131
def l18167 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t18168 := AffineClosure.positive t18167 l18167
def l18168 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18169 := AffineClosure.positive t18168 l18168
def t18170 := AffineClosure.negative t18168 l18168
def t18171 := AffineClosure.negative t18167 l18167
def l18171 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18172 := AffineClosure.positive t18171 l18171
def t18173 := AffineClosure.negative t18171 l18171
def l18173 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18174 := AffineClosure.positive t18173 l18173
def t18175 := AffineClosure.negative t18173 l18173
end W113Vega13.C00

namespace W113Vega13.C00.N18133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x36459a4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4ecdb61,0x1001010121000,[.raw 2 0x1f7777f 17 0x138021e3205301e2c01290a2416213c0d]⟩,⟨2,0xf3ef209,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xd2b2e98,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1043df8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x9dde933,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x4b579e3,0x1000110121100,[.raw 2 0x1fd775f 10 0x1380224020206013002]⟩,⟨2,0x8e5413,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x63c65f5,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x7d1944,0x1110101211000,[.raw 2 0x15ddd7f 8 0x135020a04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18133.length) := [(0x258a1,0,0),(0x4b221,0,1),(0x4add5,0,2),(0x4ad60,0,3),(0x4b1bf,0,4),(0x4b157,0,5),(0x4b10c,0,6),(0x4b1d5,0,7),(0x4b31c,0,8),(0x4b2e1,0,9),(0x4b065,0,10),(0x4b25e,0,11),(0x4b182,0,12),(0x6506f02a,0,36),(0x258cd,1,1),(0x4b162,1,2),(0x4b177,1,3),(0x4b13a,1,4),(0x4b16c,1,5),(0x4b0bb,1,6),(0x4b0dc,1,7),(0x4b19c,1,8),(0x4b19f,1,9),(0x4b05c,1,10),(0x4b1a5,1,11),(0x4b1ad,1,12),(0x1ac5a97c,1,50),(0x25933,2,2),(0x4b001,2,3),(0x4b1f4,2,4),(0x4b140,2,5),(0x4b150,2,6),(0x4b13c,2,7),(0x4b09d,2,8),(0x4b0db,2,9),(0x4b2e2,2,10),(0x4afdb,2,11),(0x4afff,2,12),(0x2cbce199,2,34),(0x25724,3,3),(0x4b14b,3,4),(0x4b0a8,3,5),(0x4b252,3,6),(0x4b2a7,3,7),(0x4b12c,3,8),(0x4b13e,3,9),(0x4b309,3,10),(0x4b0d4,3,11),(0x4b06c,3,12),(0x942aee4c,3,35),(0x2c9e0dfee,3,36),(0xe57a122,3,44),(0xfb78d7c,3,46),(0x1df885cd,3,50),(0xe0bbab94,3,53),(0xb1575ac2,3,56),(0x2591c,4,4),(0x4b0cc,4,5),(0x4b0e4,4,6),(0x4b016,4,7),(0x4b1aa,4,8),(0x4b162,4,9),(0x4b05e,4,10),(0x4b14d,4,11),(0x4b1f1,4,12),(0x25940,5,5),(0x4b074,5,6),(0x4b16d,5,7),(0x4b0d1,5,8),(0x4b0ef,5,9),(0x4b1ad,5,10),(0x4b084,5,11),(0x4aefd,5,12),(0x25920,6,6),(0x4b177,6,7),(0x4b0c8,6,8),(0x4b0df,6,9),(0x4b1a2,6,10),(0x4b16f,6,11),(0x4b24b,6,12),(0x258ed,7,7),(0x4b07b,7,8),(0x4b0c5,7,9),(0x4b1b0,7,10),(0x4b133,7,11),(0x4b11f,7,12),(0x258f4,8,8),(0x4b207,8,9),(0x4afab,8,10),(0x4b209,8,11),(0x4b24a,8,12),(0x2590b,9,9),(0x4af98,9,10),(0x4b22a,9,11),(0x4b266,9,12),(0x25999,10,10),(0x4afdb,10,11),(0x4afd1,10,12),(0x25945,11,11),(0x4b2f0,11,12),(0x6daf9e6,11,51),(0x25a22,12,12),(0x4ec7e43c,12,47),(0x177c9c0b,13,56),(0x5cf6ffe,14,29),(0xa4eecc7,16,50),(0xa7f269e,16,56),(0x5344d01,17,34),(0x4add226,17,36),(0x75c5bc2,17,56),(0x2d1b549c,18,35),(0x8540dce,18,44),(0x678b321,18,51),(0x113a55c2,18,53),(0x15041e33,18,56),(0x184fdeb3,20,36),(0x59474e0,20,46),(0x1027b1bc,20,56),(0x93f5262,21,36),(0x19ea35c3,22,34),(0x88db4e6,22,36),(0xec7b986,22,56),(0x1e02b6a,23,56),(0x58b1cac,24,34),(0x46b82399,24,35),(0x246a4eb6,24,36),(0x18a4073a,24,46),(0xce0be73,24,53),(0x1e375fe4,25,50),(0x1193f0f,25,56),(0xcd3c18b,26,36),(0x10051d8e,28,36),(0xcad5fbc,28,46),(0x1c44ea2,29,43),(0xc6e0897,29,44),(0x30b8c68,29,45),(0xd02edb4,29,51),(0x19791390,29,53),(0x27f3b78,29,55),(0x619ac80,31,50),(0x187e45c5,32,34),(0x13c2fc7,32,47),(0x11416dc8,33,34),(0x12f48f1c,33,36),(0xca838a0,34,49),(0x12cdce90,34,51),(0xb37d6f1,34,54),(0x5954eed4,35,47),(0x4615097,36,38),(0x8513eb8,36,50),(0x204c20f,39,46),(0x163f88e,40,56),(0x47c82,42,51),(0x28461656,43,44),(0x5b7e6645,43,50),(0x1a0dfdaf,43,56),(0x30403e14,45,50),(0x141bf669,46,49),(0x1d9afe68,47,53),(0x15b94e76,47,54),(0x20fd256f,49,53),(0x423573d5,50,53),(0x4f999226,50,54),(0x45ad2e1,50,55),(0xa533501,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc0bc3,![26,18,-28,-27,12,-9,-9,-9,29,29,-40,29,29]),(0x2dbc8e7,![1,0,-4,-2,-1,0,1,2,1,1,0,1,0]),(0x178869,![14,-3,-40,-20,-11,4,6,18,7,7,1,9,-3]),(0xcdc86,![8,-1,-1,-38,40,-6,-7,-24,13,13,-8,-15,2]),(0x1210d5,![19,-6,27,40,-6,2,-4,-10,-11,-11,-4,-3,3]),(0x17c33e4,![1,-1,-1,1,0,-3,0,4,0,0,-1,1,-3]),(0x57d46,![10,6,4,-10,-3,32,-27,-2,-1,-1,-1,-15,-40])]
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
theorem conclusion : AffineWireTree.Solves t18133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18133

namespace W113Vega13.C00.N18136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42273,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x23a5f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,39232,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,52674,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,78442,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,92506,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x205f4,0x101001010021,[.raw 2 0x377ddfd 23 0x13a0205330a2f052b1e240220021602140210020f1413]⟩,⟨2,0x2251a,0x101001020011,[.raw 2 0x377dff5 23 0x13a02053605330532052f052b142404200218040f0f13]⟩,⟨2,47000,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18136.length) := [(15029,0,0),(29857,0,1),(30261,0,2),(29983,0,3),(30078,0,4),(29919,0,5),(29849,0,6),(30151,0,7),(29915,0,8),(29847,0,9),(30215,0,10),(30274,0,11),(29698,0,12),(15445,1,1),(29538,1,2),(31352,1,3),(29612,1,4),(30197,1,5),(29880,1,6),(29860,1,7),(29866,1,8),(29767,1,9),(29642,1,10),(30225,1,11),(30254,1,12),(15332,2,2),(29450,2,3),(30635,2,4),(29851,2,5),(29390,2,6),(30022,2,7),(29719,2,8),(29724,2,9),(30324,2,10),(30437,2,11),(29809,2,12),(15949,3,3),(29547,3,4),(30114,3,5),(29898,3,6),(29776,3,7),(29682,3,8),(29688,3,9),(29792,3,10),(30251,3,11),(29693,3,12),(0x2cab8,3,15),(0x70f30,3,24),(0x51c94f,3,35),(0x85b79c,3,36),(0x3be52,3,53),(0x13dc9f,3,57),(15473,4,4),(29989,4,5),(29322,4,6),(29243,4,7),(29825,4,8),(29670,4,9),(30253,4,10),(29920,4,11),(30147,4,12),(15047,5,5),(30137,5,6),(29675,5,7),(30095,5,8),(30067,5,9),(29900,5,10),(29657,5,11),(30111,5,12),(15452,6,6),(30410,6,7),(30448,6,8),(30569,6,9),(29836,6,10),(29425,6,11),(29974,6,12),(15738,7,7),(30041,7,8),(30164,7,9),(30228,7,10),(30729,7,11),(29341,7,12),(34093,7,40),(0x98c03,7,56),(15144,8,8),(30334,8,9),(29864,8,10),(29547,8,11),(30196,8,12),(15195,9,9),(29918,9,10),(29621,9,11),(30111,9,12),(15211,10,10),(30195,10,11),(29419,10,12),(15560,11,11),(29708,11,12),(0xbd43b,11,43),(15664,12,12),(0xec679,12,58),(31439,15,31),(51262,15,46),(10023,16,31),(0x8a693,16,46),(0x37264,18,36),(0xa702a,18,47),(68687,18,57),(12965,19,58),(29040,22,58),(0x5fdab,23,58),(0x30b70,24,43),(0x5708c,24,46),(0x1e090,24,54),(0x5c6d5,24,56),(0x5d678,24,57),(32187,25,58),(0x398b5,29,35),(0x55bab,29,45),(34224,29,46),(0x1ba48,29,54),(0x4649d,31,34),(0x454e0,31,35),(0x2bd13,31,51),(0x269e6,31,58),(19420,32,32),(0x2edaf,33,58),(0x1306f1,34,44),(0x2caa6,34,45),(0xb3410,34,46),(0xfd876,34,53),(0x241d64,34,54),(0x1b144e,34,57),(80342,35,40),(0x5479e,35,50),(0x1adc4,35,56),(0x202f1,36,39),(0x5542a,36,40),(0x49fec1,36,50),(0x419aea,36,56),(90714,37,54),(16911,38,46),(42820,39,43),(68757,39,54),(2646,40,43),(51118,40,51),(84600,40,54),(88,40,55),(2629,40,58),(35862,41,58),(0xab6e1,43,47),(0x1de463,43,50),(0xce3f6,43,58),(0x81ab4,44,51),(51476,45,45),(0x16bdd9,45,50),(0x39c88,45,51),(0x365d1,46,50),(0xfff14,46,51),(0x650d1,47,50),(34338,47,57),(0x1848c5,50,54),(0x904f4,51,56),(0x4d75d,53,57),(0xf9fc3,54,57),(0x109759,56,58),(0x1135ce,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1413,![3,-10,-2,15,10,9,8,-17,1,1,18,-27,-40]),(94090,![1,-3,2,-4,2,-1,-1,0,0,0,1,0,0]),(7,![6,-30,23,-40,21,-6,-10,2,-1,-1,13,3,-4]),(767,![2,-10,-8,-11,-27,-5,25,40,9,14,5,4,-20]),(678,![12,11,17,25,2,-10,-25,20,-21,-21,15,40,-29]),(69212,![4,-3,-4,3,4,-3,-1,3,-1,1,1,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t18136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18136

namespace W113Vega13.C00.N18140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x307a01c1ed944bcf42351e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d64bff1fa51f99ebe0676,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02013402]⟩,⟨2,0x1b0d90c37ca2173e26f270,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013102]⟩,⟨2,0xfd720d273388e6ddda91e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x8fe0822f391b4a5cc33da,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x15166429f5cf9bd0b83042,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x110997fa7bf1cbb00e2b42,0x110101010021,[.raw 2 0x35dddfd 23 0x53d0a3c0a350f331e240a220220021f061d1e13012f02]⟩,⟨2,0xfb3ced4e94161dbd9efe4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x487ae8ac8c151f22dd03e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0xff8a9fddb54883258410e,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x1ba201ead80ba28a3efe32,0x2101001010011,[.raw 2 0x377ddf5 10 0x13c0139013406013a02]⟩,⟨2,0x580b232fb258a3f0845c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x17dbe76adb740145cf2a28,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013402]⟩,⟨2,0x1fecb7c9d3f163e7f4d1b6,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13902013c013a013406]⟩,⟨2,0x27ad53882f3b838f4c858,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13902013a0134012d06]⟩,⟨2,0xa15aa8af5bb09e5fd5824,0x1100110121100,[.raw 2 0x17d775f 23 0x53d0a3c0a35052c0a22021f0618020f0a031413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18140.length) := [(0x8b1cd51def9ed12fb30b0,14,24),(0x62805aa7e6b9bbb2964a8,14,36),(0xa4a06c0a895659a5b4b3fc,14,61),(0x4f414463c35ceb2c02c464,15,46),(0x2262bc3c209252f9ec398a,15,59),(0x7b0f0ec4448ef047d7298,16,31),(0x5b6c3ff0f72b0ff5670820,16,46),(0x4dd294d69034216a267c04,16,56),(0xa56f1f378b225e15125f48,16,59),(0x2dadf7a27a39a99984474,17,47),(0x2acdd1fe69a03d94936602,17,57),(0x587c93937777e2528f5ba4,18,34),(0x498e5f7119974d3a544a08,18,36),(0x8926bd5f895e72ace8d8c4,18,47),(0x3def044fb39620330f1810,18,53),(0x7d442cd2de109aa85440a,18,57),(0x53d225e48b11cb19bed776,18,61),(0x3134aa04bacc5132dc5090,20,46),(0x9411d5bfc7b0d3df79114,21,24),(0xd5ae181dc197bb0a1f2f6,23,47),(0x3fe19cedee3db3ff9d2d90,23,57),(0x31824a8774304b8098de24,23,59),(0xb3ce323917e1a960e060,24,35),(0x205063a05086e8af6dde,24,38),(0x28f2053af9457f00cd29fe,24,43),(0x373de57578cc24a32ebd82,24,44),(0x3eaf3e8e2771cc7cea005a,24,58),(0x5835438a0580b66a4bfc24,25,46),(0xe148ee74cc93febd456dc,25,57),(0x3b221a93cb36c8739d4bb4,25,59),(0x2294bd04aa25d92d54a39a,26,59),(0x2aece231f3187d6ca123c4,27,36),(0x711f25789283fbcc999f0,28,51),(0x32faf68944fd388f5d2336,28,61),(0xcb15aa6a17ecbc0efc744,29,29),(0x10cf01ff11eafe758f2700,29,31),(0x25a92f2dcbd40a05ff728,29,40),(0x8de195cff9af757bafbeb8,29,44),(0x288f56d76903ac6fee6f42,29,56),(0x156b3b590816f7b406ec50,31,34),(0xab2da185fe0e237cee7ed6,31,51),(0x3451b68be06636d3d4b142,31,59),(0x1e50a047b9ded5c7a94bb0,32,32),(0xfb85835062407e408c184,32,34),(0x63862ccc9b73bf9cff61a,32,46),(0x31e2fbf0963f3378aeb398,32,51),(0x5ef4941620f12a10b42f36,32,52),(0x3e62632c11de443cdcf906,32,61),(0x1e7c62c7c29d17ce56e55e,34,40),(0x9799d93cdcf4baa3c8242,36,39),(0x2c9dddcc7d17f19f08d65c,36,40),(0x7ca7e5954b9ed2a8b7d0e,36,42),(0x6bb8e1b8583a8879b1d,39,39),(0x41dea03cfc0f00c0bbbaa,39,43),(0xc0fa1c522087b45ebe1f9,39,46),(0x30c56a3f96bfd6137026e,39,47),(0x4ce1520b0b1ef2d77b271,39,53),(0x227b122f18c5b214a3fec,39,57),(0xa3a33ca0fb645cd2a536,39,61),(0x1de12d56182336e6628ca,40,43),(0x898e51d6041a6c877db7,40,46),(0x118775d48c8e4864ce3ace,40,51),(0xb584ec513e2f232e585b6,40,54),(0x767193455ba1a6a595204,40,59),(0x7127b86a8b008112a0800,40,61),(0x253f65eecc0650867de5f,41,46),(0x953be036321f32011c136,41,59),(0x31796aed815ca6b34816,42,47),(0x11bef0e57bb60062e7ea,42,59),(0x212b2c8bbda91ed49b81d,42,61),(0x79f591b0da17affcbfc601,43,43),(0x50b651cf88b417e2c48902,46,49),(0x1557a3eaff305b44c986896,46,51),(0x8cef633bea2a0c7caf335f,50,61),(0xf22600878204d82c433f24,57,57),(0xb2358b18ff859966bc43a8,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18140

namespace W113Vega13.C00.N18141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,15998,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x39eb6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x2a651,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13902013c013a013406]⟩,⟨2,33397,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13902013a0134012d06]⟩,⟨2,0x4a2b9,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,51091,0x1001100111200,[.raw 2 0x1f5f57f 21 0xf3d0a3c0a390f340530052e022108181411012d02]⟩,⟨2,64982,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1d425,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020f3d0a3c0a390f340530052e022108181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18141.length) := [(10590,0,0),(20452,0,1),(20281,0,2),(20540,0,3),(20812,0,4),(20447,0,5),(20477,0,6),(20845,0,7),(20403,0,8),(20973,0,9),(21083,0,10),(20760,0,11),(19801,0,12),(10365,1,1),(20245,1,2),(20698,1,3),(19974,1,4),(20973,1,5),(20805,1,6),(20949,1,7),(20601,1,8),(20427,1,9),(20253,1,10),(20496,1,11),(20891,1,12),(10909,2,2),(20621,2,3),(21739,2,4),(20047,2,5),(19773,2,6),(19616,2,7),(20602,2,8),(20630,2,9),(20754,2,10),(20469,2,11),(20766,2,12),(10155,3,3),(20723,3,4),(20313,3,5),(20871,3,6),(20268,3,7),(20653,3,8),(20509,3,9),(20563,3,10),(20648,3,11),(20593,3,12),(0xf3821,3,44),(11084,4,4),(19888,4,5),(19403,4,6),(19758,4,7),(20444,4,8),(21023,4,9),(21317,4,10),(20598,4,11),(20035,4,12),(0x208a9,4,14),(0x37f0d,4,52),(0x3bba0,4,59),(0x11d828,4,61),(10365,5,5),(21348,5,6),(20768,5,7),(20714,5,8),(20319,5,9),(20214,5,10),(20621,5,11),(20813,5,12),(10493,6,6),(21467,6,7),(20590,6,8),(20355,6,9),(20158,6,10),(20473,6,11),(20897,6,12),(10574,7,7),(20583,7,8),(20550,7,9),(20478,7,10),(20763,7,11),(20318,7,12),(0x175acf,7,14),(0x2d4c34,7,46),(0x1c6112,7,52),(0x2efb45,7,54),(0x290d26,7,59),(0x392e8a,7,61),(10320,8,8),(20470,8,9),(20426,8,10),(20521,8,11),(20788,8,12),(10447,9,9),(21000,9,10),(20719,9,11),(19982,9,12),(0x19142c,9,57),(10625,10,10),(20771,10,11),(19740,10,12),(10319,11,11),(20283,11,12),(0x50eb1,11,44),(10934,12,12),(0x7406f,13,52),(0x8f237,14,34),(0x24787,14,44),(0x4fbf5,14,51),(0x28e28,16,52),(0x56f00,18,60),(45474,24,24),(6826,24,29),(0xb9b35,24,34),(41038,24,44),(0x53f6f,24,46),(0x83a5f,24,48),(0xb1934,24,52),(0x3977e,24,57),(0x966c8,24,60),(0xb5758,24,61),(21857,26,60),(0x2ad0b,27,60),(0x2b29a,29,46),(0x44f94,29,52),(29075,30,47),(41071,31,47),(0x68ddf,31,51),(17598,31,60),(73926,32,57),(0x284426,34,52),(0x361589,34,61),(0x5e527,35,47),(0x58069,35,54),(0x19a7e,35,59),(0x31b96,36,46),(0x14d0b1,36,52),(0x1b8e0,36,54),(54775,36,59),(0x6cabd,36,60),(36326,38,57),(8605,40,44),(34651,40,47),(0x1c0365,44,52),(0x20933,44,54),(0xd8b64,44,61),(0x4f731,45,47),(0x7fa44,45,53),(0x68b10,45,54),(0x4f2bf,46,46),(25180,46,47),(0x16ab6f,46,55),(0x7b8f2,46,60),(0x10d178,47,47),(0x126c83,47,53),(0xc872a,47,54),(0x31d17,47,60),(0xb77cd,47,61),(0xa3814,50,60),(0x1da04d,51,54),(0x70ff8,51,59),(0x3b872,52,52),(0xd140c,52,55),(0x300098,53,54),(0x20b3d3,53,59),(0x53ea7,54,55),(0x117d27,55,61),(0x26a65,56,60),(0x4801d,57,60),(82944,59,59),(0xdf967,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(753,![8,-14,27,1,40,-19,-27,-20,-4,12,20,2,-17]),(4638,![0,2,0,-3,-1,1,-4,-1,3,3,-2,1,-1]),(363,![28,-1,-27,-4,-5,1,7,23,-7,16,20,11,-40]),(5316,![3,19,-4,-36,8,-30,40,-28,5,-4,-3,8,-6])]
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
theorem conclusion : AffineWireTree.Solves t18141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18141

namespace W113Vega13.C00.N18143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x207d54cef906371d200c1a4,0x2001001010011,[.raw 2 0x3f7ddf5 21 0x139020f3d0a3505340a22021f021e0410020f1411]⟩,⟨2,0x272cefbbe659c89b066c80,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020b04013a02]⟩,⟨2,0xfe2dbbe01f89201d0e6a7e,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13902013a0134012d06]⟩,⟨2,0xcb7ca8a367723555589e4c,0x1000210101110,[.raw 2 0x1ff7757 23 0x12f0224040f3d053605350a34052d0a240220081d1411]⟩,⟨2,0x1e6d979338184d72e69b566,0x1001001010012,[.raw 2 0x1f7ddf7 23 0x139020f3d053605350a34052d0a2428220220081f1413]⟩,⟨2,0x216a0a938e8926d54d5480,0x1101001010012,[.raw 2 0x177ddf7 27 0x139020b04143d143c053b0536052d1e240a2328220220081f1915]⟩,⟨2,0x397fe4f39520107caa5e28,0x1002110101100,[.raw 2 0x1fd775f 12 0x13d0134012f022408013002]⟩,⟨2,0x10bcb496f6b0ac61cd9db8e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x98d0a2d8775fc50b4369f8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0xce6724a5de1b50440ddf7a,0x1002010101110,[.raw 2 0x1ff7757 21 0x12f020f3d053605350a34052d0a240220081d1411]⟩,⟨2,0xbc411ab4108e4fcb5f7d1a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xa0968db79df8c97c6e74f0,0x1001010101210,[.raw 2 0x1f77777 23 0x12f020f3d05360535052d0a2c0a2404210220041d1413]⟩,⟨2,0x331963e67f65368d529466,0x11201010001,[.raw 2 0x3d7ddfd 27 0x193d143c053605350a33052d1e240220081d1e13012f0224020b06]⟩,⟨2,0x1117ab97bc629cd70388354,0x21001010011,[.raw 2 0x3f7ddf5 21 0x133020f3d0a3505340a22021f021e0410020f1411]⟩,⟨2,0x1beb82b5f46d2528476884,0x1110012000111,[.raw 2 0x15f7fd5 23 0x53d323b05391e35232d192c01290210140e5513013c02]⟩,⟨2,0x199ae4677843c2bc9e7376,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013402]⟩,⟨2,0x17904606ec7fd0700a8e912,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x95e424d8a53b6a35f922f0,0x1001100111002,[.raw 2 0x1f5f57f 16 0x13d013901340224022202030c012d02]⟩,⟨2,0x87fae85e83149552e11920,0x1101010101210,[.raw 2 0x1777777 29 0x12f020b041e3d0a3c053b053905361433142c322404210420021f2317]⟩,⟨2,0x9b2f47effc17b314587982,0x110011000112,[.raw 2 0x35f5fd7 16 0x12d02013d013901340224022202030c]⟩,⟨2,0x11b4db558346120eb9d6a2,0x110111001102,[.raw 2 0x35d5f5f 23 0xf3d053605350a34052d0a240220081f14110139022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18143.length) := [(0x38c8261ec68d27cf896614c,13,45),(0x10aec6e3905c3b5ed2e01ba,13,57),(0x144527dbc3ab7d38bbb42ac,14,48),(0x7a8ec5f78cc3288e844158,14,51),(0x1d468fd41dd58cba04e604,15,18),(0x9a7b6dc54be3b5e8e69be8,15,31),(0x4099f82f0f3186c2ed4fdc,15,32),(0x6b37b6bf4c67f93585c69fe,15,53),(0xa96e0d13827919623c0d7d2,15,61),(0x2e4b415bb416a2edd3fcff4,16,16),(0x150227315f397f9c443e6bc,16,18),(0x6b3592f6dac9707e154f254,16,61),(0x25726a29de3cdcb3b859580,21,46),(0xbf16bc14351cb7108500ec,21,59),(0x8ca56e94e22c880c4f425e,23,51),(0x175aab4b9aa187690753bfa,23,59),(0x2dce36a8b121b9b9fe7c57c,24,32),(0xf6bdab0002b2a0098d000,24,39),(0x5371e0ed8f76a0ea2dcdc6,25,46),(0xf8d5c59bb05a566f6300b4,25,60),(0x43f073b6dd61150cd1ec370,25,61),(0x1eb807f3deb429a7a7af464,26,45),(0x55d16a89d24da366162affc,26,46),(0x8c0e4ab94535a6b01133d52,26,53),(0x280b8a1582f2e3b80fa4274,26,54),(0x2c85c080c4763df9e392556,26,59),(0x62780ef530f9e6962436b96,26,61),(0xdca9b038ee8845c90b9370,27,29),(0x19d41eadaaabfb8b1bff1b0,28,44),(0x17e9c6485dec2be7896f8,29,31),(0x24d3962b711515a3c65f2e,29,39),(0x78a77f0ebe1ceafc48bc,29,42),(0x56f80addb6d115c722adade,29,44),(0x1ab2a5189b5a77223418224,29,56),(0x19d08abc43a33a8de022e00,29,57),(0xa4d40b929ca7eea84053e5c,29,61),(0x16d2fd549671eb13e6f3c7c,30,31),(0x8d28367758105de2e16278,30,61),(0x17a806942cde78531cdaaa0,31,32),(0xe0b3a5f797bd75deef3e1e,31,51),(0xba5a4fe1fe35a122cd687c,32,32),(0x2fa93873f3f551526d0ba2,32,44),(0x1e664f0bac9a114eed0023a,33,44),(0x6c0f107f953d7d7d25ca,33,45),(0x104479b8737b2d778339074,33,61),(0x6a038a01cd894719bc6816,34,40),(0x3a16f5241a5b3242ae831a,34,42),(0xcad01ba037a0784ecec502,35,38),(0x5d3ffd179bacfd2e7547ae,35,40),(0x1d81b4fc4dc497b0b77582,36,39),(0xf74f400bfc530759743446,36,42),(0x17ddd1827476aadd593be,38,45),(0x93469183ab090b60df48eb,38,46),(0x10e90d7cc4815fd27a244c,38,59),(0x205c24d31ccc961c96d948,38,60),(0x62b01d2a55d6388ef68ac7,39,46),(0x7b495c784ef2a1da6774e5,39,47),(0x9c1dc8255b367c27e97af0,39,57),(0x91deff3dd38c9cd394335f,40,48),(0x1d3f50c497f69039d587e7,40,51),(0x4047f17a17b36beab1d7c5,40,53),(0x5883cb53d17baa978165d4,40,54),(0x979da22c3e96101d1d4b0a,40,59),(0xf5cd7affc8b15044a899f7,40,60),(0xd3a40883d96c340a68c648,41,52),(0x3511fbf0f8ea62a299c7f5,41,60),(0x4bf1503018635c682d8748,41,61),(0xe39e268195feb6a9fdda8,42,46),(0x22edd19570918b887070b4,42,59),(0xbf8de7a3a9a81e883c9f2,51,61),(0x37ed0b766c5b23da4fcf920,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18143

namespace W113Vega13.C00.N18145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1a543f83db47d938e54bb1c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13e0201340132012d06]⟩,⟨2,0x121003dbca8346766ca7b66,0x1100100111200,[.raw 2 0x17df57f 12 0x13e020b04013c0132012d06]⟩,⟨2,0x125a94956fd34777d24f04a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13e020130020704]⟩,⟨2,0x7315c728580341f28a770a,0x1100100121100,[.raw 2 0x17df75f 10 0x13e020b040133020704]⟩,⟨2,0x92206ffb9013b8cd3eea0c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13e02012b020b04]⟩,⟨2,0x5fd3cb0648dfd185dce75c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2778ee14a7fa2d5fc8f484,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x45431a0e9e601bf2cc8f9a,0x111011020011,[.raw 2 0x3575ff5 8 0x130020704013e02]⟩,⟨2,0xdc14349f4ef6f206383756,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13902013a0134012d06]⟩,⟨2,0x1f79f072e6bc824b66eab22,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13902013a020b04]⟩,⟨2,0x3bec047cff2e0d34fb94a2,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020b04013a02]⟩,⟨2,0x102650439d34c0c119366dc,0x1110010002111,[.raw 2 0x15f7fd5 8 0x13b020b04013c02]⟩,⟨2,0x98852d369cf15d66c05570,0x1110010001211,[.raw 2 0x15f7f75 12 0x13b020b04013c0132012c06]⟩,⟨2,0x3c542f1c11c268d346bf5e,0x1102111000,[.raw 2 0x3f5f57f 21 0x13c02053b053905350a2d14240a23020f080e1911]⟩,⟨2,0x1a7b5f12a0b65a80ea9672,0x101102111000,[.raw 2 0x375f57f 10 0x13402013a0139012d06]⟩,⟨2,0x1c2e2c0181b6898b7d8c540,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x5b8fe0df28aaae7856eed8,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x13e02193d1930322e322d192b03280227322332220a1d6415]⟩,⟨2,0x1a389fa445fedfb77456590,0x1010010001211,[.raw 2 0x1df7f75 10 0x13b0201340132012c06]⟩,⟨2,0x1124e99c4fe0ce0154bbf84,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x140026e4412a4bff997804,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18145.length) := [(0x24186e7ca0f6b123154ea40,7,40),(0xa6ca33713f54349724a00c,13,14),(0x1bfe6d214f3f9b80a2ff604,13,18),(0x194bc54f38b9d8dc8e4094,14,39),(0x3173120a99ea8a85d1e1628,14,57),(0xb3eb3eb345c5bde5cf1634,15,16),(0x182c3c5f009656ed1a1612,15,40),(0x15995a1c6a9a139810b2896,15,62),(0xcddc6d0fdbc9ef5439a998,16,31),(0x12abd980aef4dc38618429c,16,59),(0x126bcb23e68925e9278d212,17,47),(0x2c8dd12d7da796a447af090,17,53),(0x858c58ce346d402bfccd80,18,25),(0x9fa6f15d4f4231250ad692,18,47),(0x13a56f51ad04c754b0946ae,18,54),(0x2378de25005963695c5ab0a,20,44),(0x776d033710c2f5c72c2bce2,20,46),(0x1702ffe87157e9139e13aa4,21,59),(0x44ed5bbfca6eb3c4b61350,22,31),(0xe711f18bbc864e6364ecfc,22,45),(0x485a5e83b07c4dd8ace2494,22,59),(0x224cbef60d59596ed8a1948,23,60),(0x55e01621f25f7b8ba90a94,24,32),(0x44388ebfbfe7cecc784eb2,24,53),(0x32bcc6691d19762bbddd54,24,62),(0x5e1c707d15b9d786c189434,25,57),(0x1086c77875ce052ba2f09b8,25,59),(0xbb6c3c3269019131326d6,25,62),(0x52eeb601c8fc88ce1a6164,26,35),(0x255c883b86f929c422e0936,26,53),(0x17b99b7e36458726b303288,26,59),(0x22f99c5da03e95beb8143a,26,62),(0x456e7dd2ced467e0e51b0a,28,46),(0xf31d9ef8c017a994300dc2,28,61),(0x1aedb24d8e3072c304510bc,29,29),(0x1b5e9e705052522347bc650,29,30),(0x4de77eff0f5c71a05ffa74,29,31),(0x420a4c30a1c17a63943b80,29,40),(0x8abbf0bd6015c21fdfa95c,30,31),(0x10c86461b494b228b3a19d4,30,58),(0x9acd71e1bcce2f505f1de4,31,31),(0xbc09c7fe66cc3cab17102,31,41),(0x3d1e5a01cabd7116b65b54,31,58),(0x7e6c775129fe4d68f81646,31,59),(0x1fafd6325f552e609bc17a,32,41),(0x3190526f68aced1baa0f45a,33,46),(0x975fcd877ab030f562870,34,38),(0x1091ab55e5d2bd8aba29064,34,40),(0x19fa127c2e67949299666e,35,38),(0x5903da544259f7ccb81a82,36,40),(0x3d4be992dbf529206ff43,38,46),(0xc218ba2913e01f6fd6911f,38,60),(0x2f0c2cb3c139973304635,39,39),(0x329ea0f7c2b895791c75cf,39,45),(0x7e796e71bd955a8b0209de,39,46),(0x58422069e4323286718fe7,39,51),(0x275b26a3c2090708b01d5b,39,57),(0x740c47ca753b077b5209de,39,60),(0x46a0199c721f874a211a1f,40,46),(0xe323d26f6f893c94a54386,40,51),(0x28a12cb251a87e0bcdf6b9,40,54),(0xba76d2901bd9507e424a9d,40,59),(0x694c6fd20faabcf3b30eef,40,61),(0xdd6d3a5a731247e117caee,41,46),(0x16a04d1e94e9a108f02d88,41,59),(0x333f7a96fb2d7d8055a799,42,45),(0x571c19b89ab7a16f44802e,42,46),(0x16fe0c50b66136f815fe1a,42,51),(0xa54f2534c618c699cf60b0,42,59),(0x17a2b96c271546535e807f,42,60),(0x54c8f4b0ffd2f3dd8ef26c,42,61),(0x225627e6543241ac025eae,60,60)]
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
theorem conclusion : AffineWireTree.Solves t18145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18145

namespace W113Vega13.C00.N18146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x393eb4372ce83b1ef63de,0x111012000011,[.raw 2 0x3577ff5 10 0x13e02013b0131012c06]⟩,⟨2,0xe3326a9ed034cafd0928,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0134012c06]⟩,⟨2,0x23bdad3d45247c797834a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x2e3bf92875c684346d620,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x2db1f2ecf40fe5a62e46a,0x1110010002111,[.raw 2 0x15f7fd5 8 0x13b020b04013c02]⟩,⟨2,0x667731b241625cad28e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013b0134012c06]⟩,⟨2,0x1a0721e020061634b692,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x24be51cfaed9890e417d4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,0x4a933aecec3a7dad0922a,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13902013a020b04]⟩,⟨2,0x6d9fdd70a061c5339898,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020b04013a02]⟩,⟨2,0x23371ab9e1b6c780ba77a,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13902013a0134012d06]⟩,⟨2,0x58a5b221e40ca9cd1de90,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x40d38d47a035cb19a0ab6,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13b0131012c06013e02]⟩,⟨2,0x5487366602c4e2c467e80,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x1fa0c743f0c8f5cd03a6e,0x1010010001211,[.raw 2 0x1df7f75 10 0x13b0201340132012c06]⟩,⟨2,0x574fb10417d2ef07f7de,0x100101111200,[.raw 2 0x37dd57f 10 0x13b0134012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18146.length) := [(0x182c34cf517f0d2af01a4,14,24),(0x4e377e857c3704092039c,14,36),(0x1b6b941cc69245d7f98aa,14,44),(0xa356698a9fbe35d3d285c,14,57),(0x33ff546229fa4a9277b06,14,61),(0x2afb977d940cd20b6bfa8,15,18),(0x5a92eabc57512f90e8ab0,15,32),(0x3236fc9cb7e77a6b4b2e4,15,56),(0x208936279efabedfaff48,15,59),(0x49718fe3953a04b25d624,16,18),(0xa1e4662b3be7ab391ee7c,16,34),(0x1d25de68b714adea2cc3e,16,44),(0x721a93e3321399598a4ee,16,56),(0x14237e055251389bcd00f0,16,59),(0x5ce34884f3c2f10353bc,17,24),(0x3774608e6f4897eaffb5c,17,44),(0x22c3f236483ce33ee858e,17,53),(0x160ffdc98bd7746083d090,17,57),(0x2cf579c49fa582bb0ecd4,18,24),(0x1a915d034cca1a6cdcb3e8,18,34),(0x3d87cbabcfe464ed2dc4c,18,53),(0x1479a12cc23686f3089fc0,18,57),(0xa28ec995c84dd3beee0a,18,59),(0xe9f2f19d366591ef5a6a2,18,61),(0x13b4fba39e75a9afbf4f8,20,46),(0x9613f445afd577bf23c58,21,59),(0x2105d5d3679d216b12b2c,22,24),(0xeaf974c664b92aced825c,22,44),(0x6063aa121e81ea5cfc37a,22,59),(0x374afefb1201e7a6d69ca,23,51),(0x12a528f7b6f396a3a4490,23,57),(0x293b121e9e21d281b4cf0,24,28),(0x13dbe6ea652def8f6c5a,24,39),(0x28ab2a0476355d810764,24,40),(0x180d6a839b60688ad10c,24,42),(0x15fa1fccaa850e37fb0ba,24,50),(0x8c04fe0f5b6e75dd4e4d8,26,46),(0x13f670fec0fb5bdbf8487e,26,59),(0x39e132dea84e960e1c008,27,29),(0x190ea62abaa2cc1d92e20,27,51),(0x3b7374157537f1edd7644,27,62),(0xd5cc49dca6a2880e884c0,28,36),(0x3ee444c86b2aa9a4359a,29,40),(0x5cfa6b47910a50c5a65c,29,44),(0x9edd244c5af1f47f84dac,29,45),(0x2d69e4dba9507109f8572,29,46),(0x477d2fe394c18342d1832,29,62),(0x3a50b73f9164720ab3274,31,51),(0x5fd2ee7384373f9943458,31,62),(0x2136aeff971047873cf6a,33,59),(0x1cbe3a194786351e3152,34,42),(0x1832e6d96d222f9fb883a,36,39),(0xc336a017c76c96a8c0a6,36,40),(0x1ec05422721649b537758,36,42),(0xc1c5bbaf6563cde2782f,38,44),(0x130eeb9432d042a739eed,38,46),(0x7db99c34c285a4317357,39,44),(0x152271e0f4a1355a87384,39,46),(0x162d336c2b10ec2add75e,39,47),(0xaa01fe27d589af866a1f,39,60),(0xacd05872910bb3e2a070,40,51),(0x233ac0cb10d6ee6193eab,40,54),(0x1efd6d434997d719d798,40,57),(0x178f44401016062b6b922,40,59),(0xfa67815045bfdfb1dca3,40,61),(0x1810667b45c10b7953d78,40,62),(0x235dbaa6b2edfaf7ec2c3,41,46),(0x1893f256e116749b46a21,42,59),(0x2bdf53613db6d6265c11,42,61),(0xab1e19c3530dce61a02a8,44,48),(0x9bceb04657c24f9c2eee8,50,55),(0xe227571924a4ae58ce14a,51,51),(0x42be67675897939d62674,51,55),(0x118a9d8fc7bb9539ef49a1,51,62),(0xfc14be7c0a578f3b27d53,60,60),(0x5269ceba8b93aa2cec4dd,62,62)]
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
theorem conclusion : AffineWireTree.Solves t18146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18146

namespace W113Vega13.C00.N18149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37d99,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1c46e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,56875,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,89691,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,73070,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,72575,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,2205,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,49414,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013a02]⟩,⟨2,0x278db,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020b04013a02]⟩,⟨2,91795,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13902013a020b04]⟩,⟨2,45638,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,12142,0x1012010001111,[.raw 2 0x1df7f55 8 0x132020304013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18149.length) := [(1016,0,0),(1822,0,1),(1484,0,2),(1922,0,3),(1733,0,4),(2071,0,5),(2146,0,6),(2345,0,7),(1970,0,8),(2156,0,9),(2083,0,10),(2134,0,11),(1779,0,12),(950,1,1),(2218,1,2),(2224,1,3),(2195,1,4),(1913,1,5),(1786,1,6),(1639,1,7),(2064,1,8),(1822,1,9),(1819,1,10),(1760,1,11),(2283,1,12),(734,2,2),(2206,2,3),(1483,2,4),(2251,2,5),(2137,2,6),(1907,2,7),(2431,2,8),(2244,2,9),(1677,2,10),(1632,2,11),(2185,2,12),(1607,3,3),(2343,3,4),(1388,3,5),(1600,3,6),(1401,3,7),(2060,3,8),(1613,3,9),(1925,3,10),(1128,3,11),(3065,3,12),(46994,3,34),(0x48e7e9,3,36),(0x1703b2,3,54),(795,4,4),(2019,4,5),(2113,4,6),(1992,4,7),(2222,4,8),(2111,4,9),(1904,4,10),(1663,4,11),(2228,4,12),(987,5,5),(1968,5,6),(1983,5,7),(1755,5,8),(1895,5,9),(2002,5,10),(2262,5,11),(1500,5,12),(979,6,6),(1981,6,7),(1770,6,8),(1905,6,9),(2031,6,10),(2243,6,11),(1682,6,12),(1257,7,7),(1556,7,8),(2051,7,9),(2188,7,10),(2509,7,11),(1292,7,12),(942,8,8),(1715,8,9),(1895,8,10),(1780,8,11),(2178,8,12),(940,9,9),(2059,9,10),(2218,9,11),(1621,9,12),(1023,10,10),(2097,10,11),(1854,10,12),(1297,11,11),(1121,11,12),(0x80556,11,43),(0x8094d,11,57),(1516,12,12),(17281,13,46),(0x23caf,14,34),(0x1e3fa,14,47),(0x1a83e,15,46),(0x881e1,16,46),(0x1a419,17,34),(0xe4db6,18,34),(0x31d8e,18,36),(0x41d54,18,47),(0x61cba,18,57),(0x4260a,18,60),(0x3c343,24,35),(1792,24,40),(35542,24,43),(0x5a0a7,24,46),(53842,24,56),(0x53df2,24,57),(0x40119,29,45),(0x1b240,29,46),(40955,31,51),(26318,32,34),(25538,34,40),(0x59c6a,34,45),(0x1a998a,34,54),(0x4a4c3a,34,58),(0x4f612,35,59),(0x23f1ef,35,61),(82192,36,39),(0x2a403,36,40),(0x2a7c5,36,43),(0x34ef10,36,50),(86858,36,52),(0x19cda9,36,56),(0x9d601,36,61),(11267,38,54),(2749,39,46),(37297,39,54),(12201,39,57),(32662,40,51),(25421,40,54),(91559,40,57),(12538,40,59),(63229,40,60),(0x187191,43,47),(0xd17f4,43,50),(0x43c41,44,51),(0x482ac,44,61),(0x14ef8f,45,50),(0x6efaf,45,51),(0x5ffb7,46,47),(0xa7813,46,51),(0xc0065,46,57),(0x5abf1,46,59),(0x3ca88,46,60),(0x32c49,46,61),(0x93451,47,61),(0xec898,50,54),(0xe1ccc,50,57),(0x10dbef,50,60),(0x48347,51,54),(0x9e8b3,51,56),(0xefc09,53,61),(42220,54,57),(0xb85a8,54,58),(0x142615,56,60),(0x5d3ae,57,57),(0x8d5df,57,59),(0x3baba,57,61),(0x59340,59,61),(0x3fdb4,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(718,![17,-13,40,-9,33,-14,-17,-12,-20,-18,4,9,-4]),(0x1b023,![0,2,0,-1,-1,-1,-2,1,0,0,-2,4,4]),(1268,![9,-12,-7,-40,-8,13,9,24,-10,10,6,30,-39]),(1155,![27,-17,-23,35,8,-17,-9,40,-18,5,21,2,6])]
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
theorem conclusion : AffineWireTree.Solves t18149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18149

namespace W113Vega13.C00.N18150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3df6b,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x28bb2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x23c3e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x1e21d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,1074,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,77743,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x23c78,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020b04013a02]⟩,⟨2,8158,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,75920,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13902013a020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18150.length) := [(3919,0,0),(7286,0,1),(8610,0,2),(7847,0,3),(7640,0,4),(7845,0,5),(7507,0,6),(8274,0,7),(8594,0,8),(6757,0,9),(8841,0,10),(8489,0,11),(6835,0,12),(3369,1,1),(6796,1,2),(8617,1,3),(7834,1,4),(9138,1,5),(6630,1,6),(8614,1,7),(8157,1,8),(8306,1,9),(7865,1,10),(7831,1,11),(9679,1,12),(3308,2,2),(8459,2,3),(9502,2,4),(8444,2,5),(7776,2,6),(7256,2,7),(6211,2,8),(9008,2,9),(7647,2,10),(6781,2,11),(9059,2,12),(2853,3,3),(7765,3,4),(7406,3,5),(7897,3,6),(7005,3,7),(8174,3,8),(7990,3,9),(7116,3,10),(7272,3,11),(9242,3,12),(98212,3,24),(0x2004bd,3,35),(0x545f10,3,36),(0x1d6aa7,3,47),(0x41cf0d,3,54),(0x633b5,3,60),(0x4838e8,3,61),(3784,4,4),(7470,4,5),(7684,4,6),(7488,4,7),(8962,4,8),(6231,4,9),(8603,4,10),(7489,4,11),(7219,4,12),(3535,5,5),(8603,5,6),(7354,5,7),(7928,5,8),(7940,5,9),(7331,5,10),(7424,5,11),(7774,5,12),(3505,6,6),(8526,6,7),(8622,6,8),(7576,6,9),(8685,6,10),(7102,6,11),(8394,6,12),(4259,7,7),(7439,7,8),(8658,7,9),(7663,7,10),(9207,7,11),(6835,7,12),(2990,8,8),(9795,8,9),(6806,8,10),(7285,8,11),(8547,8,12),(3267,9,9),(8293,9,10),(9154,9,11),(6784,9,12),(0x870c0,9,57),(4036,10,10),(8432,10,11),(6396,10,12),(3161,11,11),(10222,11,12),(0x1ebbab,11,57),(0x11a360,11,61),(3399,12,12),(2584,14,16),(0xa6bbb,14,34),(45666,14,47),(0x201dd,14,60),(0x4c38b,15,46),(7952,16,31),(39887,16,46),(65206,17,57),(28030,18,24),(0x7db61,18,34),(0x46a89,18,36),(0x32d3e,18,47),(0x45278,18,57),(0x92a6a,18,60),(0xa1690,24,34),(0x601f6,24,35),(61735,24,46),(94648,24,56),(0x881f1,24,57),(34566,27,57),(6793,28,54),(0x482e7,29,45),(8381,29,57),(0x4d412,29,61),(0x200d6,31,51),(0x1df5e,31,57),(41345,34,40),(0x62077,34,46),(0x1946b8,34,54),(0x70d3a,34,58),(0xa0223,34,61),(0x7c4d8,35,47),(0x1a828,35,54),(19022,36,39),(89266,36,40),(0x5333f1,36,50),(0x1715fa,36,52),(5991,39,47),(58695,39,54),(11474,39,57),(4098,39,60),(5073,40,47),(25088,40,54),(49529,40,57),(45377,40,60),(0x11ccf2,43,47),(0x6ccb9,43,60),(0x16a794,45,50),(0x3c2b8,45,51),(0xfba66,46,47),(0xca707,46,51),(0xa9e98,46,53),(0x627b7,46,59),(0x54103,46,61),(0xa2297,47,50),(0x881c6,50,54),(0x66c31,50,57),(0x19933b,50,60),(0x1ae4d3,50,61),(0x200ad,51,54),(0x923a4,54,58),(0xe5fbd,56,57),(0x9436c,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![4,5,0,-6,-15,-7,-14,11,-2,2,-6,32,40]),(675,![0,40,31,-32,-24,-31,19,-5,17,-16,-5,18,-29]),(465,![6,18,5,40,-9,-18,1,11,-10,-4,9,-9,2]),(6953,![1,-4,2,0,4,1,0,-3,-1,-2,2,-3,-2]),(721,![14,-40,18,-2,39,7,4,-30,-10,-21,22,-33,-25]),(649,![36,17,24,34,8,-40,-24,8,-34,-25,27,21,24]),(1230,![20,-6,-8,-33,-11,-17,9,33,-3,8,31,13,-40]),(1946,![1,12,-5,25,15,4,22,-19,-18,3,-22,40,-40]),(2848,![25,11,-27,-20,21,-14,16,-9,-40,39,-15,-23,21])]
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
theorem conclusion : AffineWireTree.Solves t18150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18150

namespace W113Vega13.C00.N18151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,62438,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x13902013a0134012d06]⟩,⟨2,0x36d10,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13902013a020b04]⟩,⟨2,3966,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020b04013a02]⟩,⟨2,0x284d6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013002]⟩,⟨2,43681,0x1120110101100,[.raw 2 0x17d775f 8 0x13a020b04013302]⟩,⟨2,0x278e4,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,17617,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c675,0x1001100111200,[.raw 2 0x1f5f57f 21 0xf3c0a3905340530052e02210818140b1411012d02]⟩,⟨2,9475,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,59572,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13602193c233b0f3914381433052f052e142d0a2c0a23061e0e103719]⟩,⟨2,9924,0x110101200110,[.raw 2 0x35ddfd7 29 0x193c233b0f3914381433052f052e142d0a2c0a23061e0e103719013602]⟩,⟨2,0x1e9af,0x110011000211,[.raw 2 0x35f5ff5 21 0x12d020f3c0a3905340530052e02210818140b1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18151.length) := [(2743,0,0),(5613,0,1),(6117,0,2),(5152,0,3),(5886,0,4),(5351,0,5),(5519,0,6),(5818,0,7),(5880,0,8),(6094,0,9),(6293,0,10),(5719,0,11),(6110,0,12),(2844,1,1),(5970,1,2),(5415,1,3),(5895,1,4),(5208,1,5),(5912,1,6),(6127,1,7),(5525,1,8),(6261,1,9),(6412,1,10),(5721,1,11),(5751,1,12),(2713,2,2),(6612,2,3),(5673,2,4),(5871,2,5),(6372,2,6),(6317,2,7),(5194,2,8),(5751,2,9),(5706,2,10),(5596,2,11),(5341,2,12),(2085,3,3),(5949,3,4),(5238,3,5),(4678,3,6),(5459,3,7),(6435,3,8),(6269,3,9),(6470,3,10),(5694,3,11),(6575,3,12),(0x149beb,3,15),(0x3f1b31,3,34),(0xc2aeb,3,36),(0x14223b,3,47),(0x37eec,3,53),(0x45c869,3,55),(0x4e5f6,3,57),(0x29d23,3,59),(2854,4,4),(6129,4,5),(5799,4,6),(5576,4,7),(5946,4,8),(5522,4,9),(5421,4,10),(5926,4,11),(5758,4,12),(0x9eaa0,4,14),(0x14fb45,4,52),(0x178de4,4,59),(0x40e746,4,60),(2659,5,5),(5520,5,6),(6258,5,7),(5810,5,8),(6641,5,9),(6602,5,10),(5948,5,11),(5685,5,12),(2641,6,6),(4947,6,7),(6419,6,8),(5601,6,9),(5788,6,10),(5978,6,11),(6471,6,12),(2367,7,7),(6525,7,8),(4876,7,9),(5001,7,10),(5465,7,11),(6720,7,12),(0x29f12f,7,46),(0x1fe86,7,52),(0x98679,7,54),(0x43ccb6,7,60),(2667,8,8),(6284,8,9),(6023,8,10),(6083,8,11),(5000,8,12),(2367,9,9),(4631,9,10),(5815,9,11),(6110,9,12),(2295,10,10),(5574,10,11),(6155,10,12),(0x1268a3,11,11),(5565,11,12),(0x230e9,11,15),(0x43139,11,16),(0x8d532,11,24),(12356,11,38),(0x11a9e2,11,45),(0x54e22,11,47),(2500,12,12),(0x183d8e,14,34),(11346,14,44),(0x4459a,14,45),(0x319c3,14,55),(0x41f95,14,57),(0x1cd1b,15,52),(0x6336a,15,54),(18637,15,60),(0x43720,16,46),(0xa4608,24,34),(0x392af,24,35),(0x355de,24,44),(68787,24,46),(0x5a137,24,48),(24024,24,57),(51360,24,59),(0x1b036,29,46),(62278,29,59),(0x2c30d,31,35),(0x74d5b,31,45),(0x87c9a,31,51),(73404,31,59),(19118,34,46),(0x81c2b,34,54),(0x223b54,34,60),(0x1b78c5,35,54),(0x52f41,36,46),(0x2402f,36,52),(0x6fb89,36,54),(53902,38,57),(10671,40,44),(11619,40,45),(14556,40,47),(0x2932c,43,45),(0x20a8e,44,60),(0xdc88a,45,57),(0x2d7b5,46,47),(0xecfd2,46,55),(0xc8215,46,59),(0x35169,47,47),(56047,47,54),(0x7034f,47,59),(0x17d072,47,60),(0x5ccbf,51,54),(0x49b14,51,57),(0x18922a,51,59),(0x1503dc,54,55),(0x9dc81,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37534,![1,-2,3,-1,4,-2,-3,-1,0,2,2,0,-1]),(18569,![0,0,4,-2,1,0,-1,-2,1,-3,-4,0,4]),(978,![9,29,18,-13,-13,-40,28,4,-29,-9,21,-21,9]),(1180,![18,12,-18,40,-7,22,19,1,-10,-20,-26,-1,-14]),(335,![0,12,15,-13,-7,18,-25,-40,28,-31,-30,-2,29]),(93003,![4,-2,-1,1,3,-2,-2,-2,2,-1,2,0,-2]),(95,![28,12,-1,-39,-22,21,-13,6,0,7,-3,-11,-40]),(1144,![8,-1,8,11,-7,2,-21,19,-14,-5,6,-40,18])]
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
theorem conclusion : AffineWireTree.Solves t18151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18151

namespace W113Vega13.C00.N18156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x975384e821a8f1370,0x11012000011,[.raw 2 0x3d77ff5 8 0x13a020135020204]⟩,⟨2,0x6fae12ab7a35f98bc,0x12011000011,[.raw 2 0x3df5ff5 12 0x13a02013d013b0139020308]⟩,⟨2,0x20412a0e9dc8b5650,0x1102100111100,[.raw 2 0x17df55f 12 0x13d013b0139020308013a02]⟩,⟨2,0x2d39f190db817efce,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x8d042707432e84654,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x46d08109759ae719a,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x403918f2eff7187fc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0xedb4cb0f87a1453c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x4d84e09db9971129e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b013a013506012d020304]⟩,⟨2,0x2d0f9c106bb66b6f0,0x1021010000111,[.raw 2 0x1f77fd5 10 0x1320201390135013306]⟩,⟨2,0x8a87f2c9e1c05f09a,0x1101001010021,[.raw 2 0x177ddfd 12 0x13d0201390133012f022408]⟩,⟨2,0x24eb31d8ed117f786,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2fb7c2161d14d2bce,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d02013b020304]⟩,⟨2,0x4f1b6eb06d26c4a56,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x17438ae9e24d0ba60,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x3bc56596e7e3a2c6,0x120101111000,[.raw 2 0x37dd57f 10 0x1390135013306013202]⟩,⟨2,0x1faf7ac0dd8d7650c,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x3308926af909a2e38,0x12110101100,[.raw 2 0x3dd775f 12 0x13b013a0139020308013d02]⟩,⟨2,0x55a3a4e83e74a0318,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13d02013902]⟩,⟨2,0xc402e4c782440308,0x210110101100,[.raw 2 0x3dd775f 6 0x13902013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18156.length) := [(0x4ad84936ccb20c39c,0,15),(0x13db7792e5bc0918fc,3,15),(0x1db3f6e4263683014,3,22),(0x14b2c5b69ba8610724,3,32),(0x1f30b1686f2cf604dc,3,35),(0xa3bfeb0fd95093fad4,3,53),(0xee96ca6e91681db06,13,54),(0x1b983b27a85ef803a0,14,34),(0xb9cd98a9b458be588,14,36),(0x16baaa730482ab589a,14,51),(0x60281d05618628db0,14,61),(0x8e31aab11c52b8bac,15,36),(0x13eed0bc5dc2870726,15,56),(0xd880d3156343cb438,16,36),(0xb5480f9f95adfc982,16,54),(0xcccbe8430dab1bf30,17,36),(0x1395b204d7261665e0,18,47),(0x9f5186fbe986c01be,18,51),(0x1679197b966f098a60,18,60),(0x1f2110bc0091706248,22,35),(0x1a725570a19c75a112,22,47),(0x42a30e63a87a0360e,22,54),(0x1df0310b2883cee758,23,34),(0x235334f4cf92e0a680,24,34),(0x89a0f9037bbed424a,24,58),(0x2fbeb99fd77c11e72,24,61),(0x31260f04f92394192,27,61),(0x605b50d982058b3234,28,36),(0xa1da1852224331f0,29,36),(0xb1a8c0f5c6b23f3e2,29,44),(0xd67bb9bdadeee4a32,29,45),(0x29e95e648dc9cd44c,29,46),(0x6050eb78e68092730,29,58),(0x68c5a14021cf05202,29,60),(0xa513c68fc9346cf36,29,61),(0xa20d23e15bfff113e,32,51),(0x48c3802040c49fd24,32,53),(0x198513582e6161c8dc,33,36),(0x137c1bea51398aab86,33,45),(0x249ec2c8f16ca28b6,34,40),(0xbaf60d78be0d74fc,34,42),(0x1e0e85bf424104e8f0,34,44),(0x2455f88b30bb40d3c,34,46),(0x320cdd096e960d974,36,39),(0xfe31aa785733ec2628,36,50),(0x10f667de7eb929b38e,36,56),(0x2a42bbd3cc52f6cb9,39,46),(0x3a98d44f1a34a687,39,58),(0xd6a4d1c9858f453e,40,51),(0x754830c5dc1667ce,40,54),(0x27d4aefe9f877787,40,58),(0xc1a1519d1b286bd4,41,58),(0x28d0739471672112a7,43,51),(0x22b206f3b1b558a8cd,45,57),(0x31ce8efcefd5485c,46,46),(0xf281c1772c1149d0a,46,59),(0xae7e265441b8a9177,47,47),(0x406e07e2d860677f51,48,54),(0xd898417154b38d5a,49,53),(0x39a12f54b901c0b197,50,50),(0xce50bdc84c0c6803f,50,54),(0x15533db852afd62e4a,50,60),(0x286274289136329288,51,59),(0x536a94c823e2e05be8,53,59),(0x36ed905472a8acc1e0,54,54),(0x3ffef0f5643c1e7ba,56,60),(0x213e05fa3e53c35dca,57,60),(0x370cb88f2ad632a339,58,58),(0x1bb71ae2852a545324,59,59),(0x28f9375e79d7cfa3d3,59,61),(0x1eea024a4158cea79,60,61),(0x3c146744ebc25ddb3a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t18156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18156

namespace W113Vega13.C00.N18157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,2962,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b020304013a020b04]⟩,⟨2,516,0x1102100111100,[.raw 2 0x17df55f 10 0x13b020b020306013a02]⟩,⟨2,0x240ce,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,63980,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,36282,0x1100102111100,[.raw 2 0x17df55f 8 0x135020204013a02]⟩,⟨2,55579,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x1b539,0x12011000011,[.raw 2 0x3df5ff5 10 0x13a02013b020b020306]⟩,⟨2,0x21c59,0x11012000011,[.raw 2 0x3d77ff5 8 0x13a020135020204]⟩,⟨2,5842,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1eb4b,0x20110101100,[.raw 2 0x3fd775f 8 0x13d020130020c04]⟩,⟨2,68636,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b013a013506012d020304]⟩,⟨2,71386,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,7510,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,3635,0x1101001210011,[.raw 2 0x177ddf5 12 0x1350130012e020c08013d02]⟩,⟨2,10748,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020c0401390135013306]⟩,⟨2,10738,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,53686,0x10120101100,[.raw 2 0x3ddf75f 8 0x13d020137020b04]⟩,⟨2,83826,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,983,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18157.length) := [(2086,0,0),(4704,0,1),(5107,0,2),(4678,0,3),(3752,0,4),(4440,0,5),(4319,0,6),(4380,0,7),(4531,0,8),(4000,0,9),(4222,0,10),(4256,0,11),(3916,0,12),(0x65072,0,53),(2083,1,1),(4123,1,2),(4826,1,3),(4676,1,4),(4343,1,5),(4273,1,6),(4394,1,7),(4016,1,8),(4668,1,9),(4192,1,10),(4518,1,11),(4662,1,12),(1900,2,2),(4681,2,3),(5001,2,4),(4200,2,5),(4242,2,6),(4211,2,7),(3917,2,8),(4975,2,9),(4037,2,10),(5079,2,11),(4939,2,12),(1262,3,3),(4766,3,4),(4065,3,5),(4195,3,6),(3472,3,7),(5073,3,8),(4829,3,9),(3760,3,10),(5646,3,11),(3608,3,12),(0x16950d,3,35),(0x4a3f25,3,36),(0x1d056e,3,44),(0x106400,3,45),(0x19a5bc,3,47),(0x494658,3,53),(1459,4,4),(4932,4,5),(4311,4,6),(4752,4,7),(4699,4,8),(3552,4,9),(4528,4,10),(3992,4,11),(3852,4,12),(1994,5,5),(4427,5,6),(4061,5,7),(4371,5,8),(4378,5,9),(4523,5,10),(4432,5,11),(4758,5,12),(2149,6,6),(4445,6,7),(4440,6,8),(4281,6,9),(4449,6,10),(4391,6,11),(4079,6,12),(2057,7,7),(4556,7,8),(4640,7,9),(4290,7,10),(4402,7,11),(4052,7,12),(1903,8,8),(4659,8,9),(4352,8,10),(4007,8,11),(4923,8,12),(1676,9,9),(4864,9,10),(4266,9,11),(4256,9,12),(2008,10,10),(4100,10,11),(4064,10,12),(1796,11,11),(4448,11,12),(0xa7608,11,45),(0x92c70,11,47),(0xf7ff0,11,60),(1965,12,12),(0x5e9e0,12,51),(0xaaa74,14,34),(66866,14,51),(0x20855,15,50),(0x3d219,15,56),(25668,16,54),(0x52843,18,35),(4108,18,44),(58450,18,47),(12780,18,53),(0xf9798,24,34),(0x6a018,24,35),(0x2225a,29,45),(99198,29,60),(0xdb2b2,32,36),(0x1e374,33,50),(0x45fd2,34,44),(52991,34,45),(0x2af21,34,46),(0x1aa9cc,34,53),(0x19fe86,34,54),(0xa7461,34,60),(0x14b64d,34,61),(0x1dd94c,35,47),(0x61058,35,53),(0x1ab19,35,54),(9677,36,40),(0x67960,36,48),(0x188d7b,36,50),(0xfba8d,36,51),(0x6d25c,36,56),(0x475d8,36,57),(9316,40,60),(0x337d4,44,56),(0x71e8c,45,48),(0x6168d,45,50),(383,46,53),(0x46eb9,46,59),(0x5dc0d,46,61),(6777,47,47),(0xb3061,47,50),(0x821d5,47,54),(75476,47,57),(66139,47,59),(0x3a3d6,48,60),(0x33453,50,51),(0x388f2,50,60),(0x4b4f9,51,54),(0x33430,51,59),(0x1dfff,53,56),(0x22dac9,53,59),(0x11f7e8,56,59),(22351,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(374,![5,12,40,21,39,-30,-3,-24,-6,-4,-4,3,15]),(383,![14,-8,-25,6,17,-20,3,17,-11,-19,40,-2,3]),(665,![17,-5,-18,-40,29,-8,-6,-13,6,22,-8,29,-10]),(720,![2,-23,-26,23,25,14,3,3,-31,40,-22,-32,20]),(222,![2,-3,-3,15,-2,15,-9,9,-11,-7,-5,40,23]),(660,![15,18,40,27,5,-9,-10,-19,-1,-2,-21,31,10]),(1270,![2,7,-8,-40,21,-15,17,-23,3,19,-14,12,11]),(919,![26,-16,-35,33,25,-18,7,9,-22,5,14,9,40]),(849,![25,6,-3,-3,4,-30,8,10,1,-10,16,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t18157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18157

namespace W113Vega13.C00.N18158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,48034,0x1102100111100,[.raw 2 0x17df55f 10 0x13b020b020306013a02]⟩,⟨2,75826,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b020304013a020b04]⟩,⟨2,0x1ad2c,0x1120100111100,[.raw 2 0x17df55f 21 0xf3c053b0535053305300221021a060f1911013a02]⟩,⟨2,5459,0x1001010211001,[.raw 2 0x1f77d7d 25 0x136020f3c143a0a380a350f330a2f052e192c021d08101e15]⟩,⟨2,0x1c82c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x22c31,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,69192,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,95505,0x21011000011,[.raw 2 0x3f75ff5 21 0x13a020f3c053b0535053305300221021a060f1911]⟩,⟨2,0x1b6c6,0x12011000011,[.raw 2 0x3df5ff5 10 0x13a02013b020b020306]⟩,⟨2,13765,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b013a013506012d020304]⟩,⟨2,0x22555,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,1210,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f02013c013a01360130012c02240c]⟩,⟨2,10778,0x110110201100,[.raw 2 0x35d7f5f 14 0x13902013c013701350133012e0a]⟩,⟨2,53734,0x120110101100,[.raw 2 0x37d775f 10 0x13902013c0137013306]⟩,⟨2,4510,0x1120110101100,[.raw 2 0x17d775f 25 0xa3c0f3905360535052b0a2402180210020f040e1e15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18158.length) := [(17342,0,0),(34688,0,1),(34669,0,2),(35046,0,3),(34596,0,4),(35844,0,5),(35578,0,6),(35361,0,7),(35546,0,8),(35840,0,9),(35486,0,10),(34725,0,11),(34874,0,12),(17300,1,1),(34486,1,2),(35163,1,3),(34561,1,4),(35883,1,5),(35484,1,6),(35504,1,7),(35517,1,8),(35862,1,9),(35597,1,10),(34656,1,11),(34749,1,12),(17190,2,2),(35373,2,3),(34464,2,4),(36118,2,5),(35587,2,6),(35478,2,7),(35439,2,8),(35738,2,9),(35731,2,10),(34393,2,11),(34752,2,12),(0x7181d,2,36),(0x1ecc9b,2,60),(17645,3,3),(34865,3,4),(35766,3,5),(35834,3,6),(34997,3,7),(35173,3,8),(35278,3,9),(35299,3,10),(34687,3,11),(35479,3,12),(45011,3,24),(0x17023b,3,35),(0x128f17,3,36),(0x1d1bbd,3,47),(48639,3,53),(0x164bb8,3,59),(17324,4,4),(35736,4,5),(35358,4,6),(35518,4,7),(35792,4,8),(36076,4,9),(35495,4,10),(34975,4,11),(34674,4,12),(17574,5,5),(35484,5,6),(34976,5,7),(34806,5,8),(34542,5,9),(35153,5,10),(35339,5,11),(35986,5,12),(17830,6,6),(35083,6,7),(34858,6,8),(34736,6,9),(35392,6,10),(34899,6,11),(35652,6,12),(17686,7,7),(35478,7,8),(35457,7,9),(35107,7,10),(35771,7,11),(35334,7,12),(17752,8,8),(35322,8,9),(35213,8,10),(36025,8,11),(35236,8,12),(17532,9,9),(35114,9,10),(36285,9,11),(35488,9,12),(17555,10,10),(35426,10,11),(35609,10,12),(17769,11,11),(34483,11,12),(17528,12,12),(0x25652,12,47),(0x3b767,12,51),(0x1d238,12,60),(0x38502,13,51),(56729,15,18),(38357,15,53),(0x1b04a,15,54),(0x2b61e,15,60),(3024,16,50),(46278,24,29),(0x8b0ce,24,34),(0xf72d0,24,36),(0x8c011,24,46),(0x6a486,24,47),(0x3dc44,24,51),(0xa7e5b,24,53),(0x489fa,24,60),(0x2515a,25,51),(0x5d20c,25,60),(0x3632c,26,36),(0x62693,26,53),(18264,26,60),(0x84587,29,44),(0x1dd7b,29,45),(0x18cff6,32,36),(10013,32,46),(75341,32,47),(0x1ad09,32,53),(0x538f7,32,60),(56884,33,36),(65464,33,53),(0x4fafc,34,45),(0x48ddd,34,50),(0xc72f6,34,55),(0xd5203,34,58),(0x2e59c3,35,47),(0x3829c,35,51),(0x220e9f,35,54),(0x98b78,35,60),(0xc0002,36,45),(0x4fdca,36,47),(0xa42d6,36,48),(0x1dd7b3,36,50),(0x15a3e5,36,60),(0x2a1e6,37,51),(0x200fc,43,47),(0x4532b,43,51),(0x8d6c2,44,46),(0x23a91,44,60),(0xeb7fa,45,47),(0xb6537,45,60),(0x2d6af,46,58),(0x5059e,47,54),(0x9bc55,47,60),(0x2bb97,50,58),(0x6de0f,51,53),(96248,51,54),(65747,51,59),(0xd40fc,53,53),(0x9ec29,53,54),(0x30355,54,54),(0x3acd0,54,58),(0x3ec3f,56,59),(0x52dc1,58,58),(38257,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(572,![3,2,12,24,-13,24,31,-19,-25,-25,5,-40,19]),(704,![32,36,40,10,36,-29,-9,-8,-14,-29,-13,30,27]),(1082,![19,-9,-27,40,15,0,-21,25,-14,-16,23,-2,-16])]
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
theorem conclusion : AffineWireTree.Solves t18158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18158

namespace W113Vega13.C00.N18160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x35ff0,0x11021000011,[.raw 2 0x3d7dff5 25 0x13a020a3c053b053705350a2c0a240a220818020f140b1915]⟩,⟨2,0x2389f,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02013c0131012c06]⟩,⟨2,3563,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,84374,0x1100120111100,[.raw 2 0x17df55f 25 0xa3c053b053705350a2c0a240a220818020f140b1915013a02]⟩,⟨2,0x1e1c9,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,95563,0x110101010021,[.raw 2 0x35dddfd 23 0xa3c053b05350f330a2c28240a22081d020d2313012f02]⟩,⟨2,72042,0x1100102111100,[.raw 2 0x17df55f 10 0x13c0131012c06013a02]⟩,⟨2,0x352a2,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f020a3c053b05350f330a2c28240a22081d020d2313]⟩,⟨2,6027,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,8645,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,21953,0x110110201100,[.raw 2 0x35d7f5f 12 0x1390201350133012e020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18160.length) := [(24241,0,0),(48392,0,1),(48310,0,2),(48255,0,3),(48580,0,4),(48077,0,5),(48160,0,6),(48628,0,7),(48586,0,8),(48573,0,9),(48129,0,10),(48692,0,11),(48247,0,12),(0x8d56e,0,36),(0x3bf79,0,47),(24190,1,1),(48346,1,2),(48365,1,3),(48400,1,4),(48347,1,5),(48372,1,6),(48408,1,7),(48410,1,8),(48401,1,9),(48381,1,10),(48422,1,11),(48367,1,12),(24232,2,2),(48537,2,3),(48226,2,4),(48673,2,5),(48554,2,6),(48194,2,7),(48259,2,8),(48218,2,9),(48559,2,10),(48184,2,11),(48502,2,12),(24292,3,3),(48171,3,4),(48802,3,5),(48655,3,6),(48085,3,7),(48184,3,8),(48127,3,9),(48696,3,10),(48029,3,11),(48569,3,12),(0x1ce1be,3,35),(0x100005,3,46),(0x4a7006,3,53),(0x2df21,3,59),(24414,4,4),(47791,4,5),(47870,4,6),(48902,4,7),(48836,4,8),(48797,4,9),(47787,4,10),(49056,4,11),(48130,4,12),(24682,5,5),(49129,5,6),(47599,5,7),(47800,5,8),(47761,5,9),(49282,5,10),(47409,5,11),(48833,5,12),(24507,6,6),(47748,6,7),(47863,6,8),(47886,6,9),(49141,6,10),(47600,6,11),(48733,6,12),(24527,7,7),(48940,7,8),(48919,7,9),(47605,7,10),(49196,7,11),(48020,7,12),(24401,8,8),(48803,8,9),(47762,8,10),(49024,8,11),(48094,8,12),(24404,9,9),(47787,9,10),(49021,9,11),(48097,9,12),(24622,10,10),(47439,10,11),(48826,10,12),(0x70fe1,10,36),(24687,11,11),(47939,11,12),(5030,11,29),(0x249d5a,11,34),(0x3be608,11,51),(0x1deace,11,56),(0x98352,11,60),(24292,12,12),(0x4b477,12,24),(0xb60cf,12,51),(0x20e66,14,34),(0x2a098,14,51),(0xfb599,15,36),(0x3f184,15,60),(79698,17,60),(53302,18,34),(0x2d4ce,18,35),(0x3e5f7,18,53),(45819,18,55),(40635,18,60),(0x47dd8,22,46),(42718,22,47),(0x1d6d6c,24,34),(99353,24,46),(0x74362,24,53),(0x70356,24,60),(52893,26,60),(0xc31eb,29,36),(0x3775b,29,44),(0x8ce2d,32,36),(95243,32,46),(30009,32,47),(0x6317d,32,60),(0x3b2e4,33,36),(7627,33,53),(0x1410d2,34,44),(0xa198d,34,50),(0x25912f,34,53),(0xff7da,34,54),(0x100d08,34,55),(0x16e863,34,60),(0x80c8f,35,47),(0x103717,35,50),(45271,36,40),(0xedf2c,36,45),(0x3221e5,36,50),(0x3f697f,36,51),(0x780aa,36,56),(0xc6919,36,57),(0x52ff2,43,46),(0x2a239,44,51),(0x39659,44,56),(0x4919e,44,60),(0x30574,46,47),(0x3995e,46,53),(0xe25f2,46,57),(24340,46,59),(0x39c8b,47,50),(0xd12c9,47,56),(0xd7c23,50,55),(0x16a36f,50,59),(62580,51,53),(0xc060d,51,54),(0xc94a3,51,55),(0x63bc8,53,60),(0xa50fc,54,58),(0x1b593,54,59),(0x2aedc,54,60),(0x31220,55,56),(0x5636a,57,60),(0x5a978,58,58),(0x629ba,58,59),(0x105281,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1123,![12,1,-9,-15,26,-39,-32,33,26,26,-38,40,-18]),(0x209c7,![1,1,1,0,0,0,1,-2,1,1,-3,1,4]),(88832,![1,-1,1,-3,2,-1,0,-4,0,0,3,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t18160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18160

namespace W113Vega13.C00.N18161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x623f8,0x11012000011,[.raw 2 0x3d77ff5 8 0x13a020135020204]⟩,⟨2,0x1f906,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,42437,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x1af8d,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,50452,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020304012d020c04]⟩,⟨2,6426,0x1110012001111,[.raw 2 0x15f7f55 10 0x13b020c020206013c02]⟩,⟨2,42119,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013c02]⟩,⟨2,11729,0x110012001111,[.raw 2 0x35f7f55 10 0x13b020204013c020c04]⟩,⟨2,14245,0x110101211000,[.raw 2 0x35ddd7f 12 0x1390135013306012e020c04]⟩,⟨2,84975,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,16331,0x110120101100,[.raw 2 0x35df75f 6 0x13902013702]⟩,⟨2,78771,0x110110201100,[.raw 2 0x35d7f5f 12 0x1390201350133012e020c08]⟩,⟨2,10327,0x120110101100,[.raw 2 0x37d775f 8 0x139020133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18161.length) := [(895,0,0),(896,0,1),(505,0,2),(1232,0,3),(1531,0,4),(938,0,5),(949,0,6),(981,0,7),(1317,0,8),(503,0,9),(1137,0,10),(761,0,11),(1764,0,12),(542,1,1),(1329,1,2),(1180,1,3),(731,1,4),(1548,1,5),(1113,1,6),(799,1,7),(746,1,8),(936,1,9),(1061,1,10),(1035,1,11),(1102,1,12),(431,2,2),(1103,2,3),(506,2,4),(1188,2,5),(1343,2,6),(1462,2,7),(855,2,8),(1473,2,9),(652,2,10),(736,2,11),(485,2,12),(492,3,3),(963,3,4),(1085,3,5),(980,3,6),(833,3,7),(1485,3,8),(597,3,9),(1087,3,10),(0x4873b,3,11),(1584,3,12),(0x235ef6,3,35),(0x2318dd,3,44),(0x327ed,3,47),(0x45a5a9,3,53),(523,4,4),(1734,4,5),(929,4,6),(1066,4,7),(986,4,8),(678,4,9),(934,4,10),(578,4,11),(1881,4,12),(74,5,5),(1342,5,6),(808,5,7),(924,5,8),(1998,5,9),(495,5,10),(1066,5,11),(533,5,12),(499,6,6),(767,6,7),(1112,6,8),(1008,6,9),(956,6,10),(1021,6,11),(1288,6,12),(499,7,7),(1536,7,8),(686,7,9),(1618,7,10),(1598,7,11),(1045,7,12),(0x17cc30,7,50),(189,8,8),(719,8,9),(1808,8,10),(1496,8,11),(325,8,12),(873,9,9),(520,9,10),(936,9,11),(1275,9,12),(679,10,10),(1004,10,11),(961,10,12),(454,11,11),(919,11,12),(0x472fb,11,34),(0x1a3cfe,11,51),(0x3b5025,11,56),(446,12,12),(0x173a50,12,36),(0xfcff1,12,46),(0x6235a,14,34),(54663,14,36),(79501,15,56),(0x4ab97,15,59),(0x38dcf,16,36),(0x4965b,16,50),(23751,18,44),(0x2266c,18,47),(0x34baf,18,55),(0x14305b,24,34),(0x61549,24,50),(0x1096b6,24,59),(0x399df,29,36),(0x5946c,29,44),(0x1db7b,29,45),(89892,29,59),(76279,30,50),(0x33e60,31,50),(0x1b8c69,32,36),(0x35448,33,50),(0x257be,34,44),(0x1520eb,34,45),(0x21f39,34,47),(0x11d5aa,34,53),(0x1ebd7e,34,54),(0x98e35,34,57),(0x1ef6d2,34,59),(31718,35,46),(0xc46b1,35,47),(4656,36,39),(0x5172d,36,48),(0x328912,36,50),(0x29c08d,36,51),(0x113997,36,56),(855,39,46),(0x28ec5,43,46),(0x237e5,44,51),(63825,44,56),(4037,44,60),(0x8bb9c,45,50),(0xeaad0,45,51),(0x2360a,45,58),(0x9e841,46,47),(0x38769,46,51),(0x3686b,47,56),(0x3ee7c,50,51),(0xb7f3b,50,55),(0x180fbe,50,59),(0xb89cc,51,54),(0x97ee5,51,55),(0xc6fbf,53,56),(0x2602b,54,59),(57818,55,56),(3363,57,59),(0xb8b3f,58,59),(0x1f5d0b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(174,![13,18,26,21,11,3,5,-40,-17,-13,-1,0,19]),(5953,![3,-1,-1,-3,4,-3,0,-1,2,-3,4,0,-2]),(96,![9,-1,-11,16,15,-7,11,6,-40,20,-1,3,-26]),(80627,![2,0,-4,-4,1,-1,-1,3,2,2,-2,1,-1]),(9976,![2,0,2,2,-2,4,1,-1,-3,-3,-1,-1,2]),(835,![13,1,13,12,14,-14,-13,-16,0,0,3,40,26]),(181,![35,-11,-40,4,32,-3,1,6,-11,5,-11,-20,19]),(648,![1,15,5,3,25,-40,3,-7,15,15,-8,5,-9]),(1185,![0,3,40,7,3,4,-5,-32,-10,-10,16,24,6]),(820,![15,-4,-8,5,-2,-17,-8,12,28,-40,26,5,9]),(0x36ee4,![0,0,1,-1,-1,0,-1,1,0,0,1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t18161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18161

namespace W113Vega13.C00.N18163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2675bbfad0897664,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13b020539053405330530052e052d021f0218060e1413]⟩,⟨2,0xac7455654a6ffdc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13b020130020704]⟩,⟨2,0x3398693240a14f40,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0xe86b7423830c21c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0xd7404d0a8aa43f4,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0xd3242eab7412350,0x111011020011,[.raw 2 0x3575ff5 8 0x130020704013b02]⟩,⟨2,0x524e7ab2bfc55f8,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013a0139013306]⟩,⟨2,0x2adb3eb7bf75e864,0x1020110101100,[.raw 2 0x1fd775f 10 0x13b0139012b06013002]⟩,⟨2,0x794136be19eb1d4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x4166b8fd39d2ddc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x3bfc42ec4d5bf38,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4f5b6654250d2cc,0x121001010011,[.raw 2 0x377ddf5 10 0x13002013b0139012b06]⟩,⟨2,0x3eff293e642edc,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x133020c04013902]⟩,⟨2,0xe804289341f1c24,0x110110201100,[.raw 2 0x35d7f5f 12 0x1390201350133012e020c08]⟩,⟨2,0xa5a621c92c8b7c4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x272d490785802ce0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xef2314a67be294c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x10818e190a04de40,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1350133012e020c08013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18163.length) := [(0x4e8ee48d18d80b00,3,15),(0xc0f1fa76fb425278,3,16),(0x964ebedce16df0a8,3,25),(0x4a04db971d253cb0,3,30),(0x32eff8d3bbf19780,3,31),(0x2df71b195a86ab38,3,53),(0x149381c55dfe43e54,3,54),(0x62b5f1e51dc51ba8,3,55),(0xd00caabf92e903c,13,54),(0x434b0978f53d1ac,14,47),(0x388821d38be529a0,16,54),(0xba6591f01cc8,16,59),(0x35e3a806b96d98,17,53),(0x7b7021778818df28,18,35),(0x1cf05e330502a5f0,18,47),(0x270dd49f5a542628,18,53),(0x1f002b85cb5ab518,22,47),(0x11cec19e29afec18,22,54),(0x745a743031c9f280,22,59),(0xfe1c2daf0198b18,23,51),(0xc3107a3982b1f0f8,24,34),(0xf52812390eb9b690,24,35),(0x640201fc22f8b9a8,24,36),(0xc01b0431647f4e8,24,51),(0x331bd93093dc687e,26,59),(0x51b4a5c660b4f1e0,27,36),(0x16e1268736f3966c,27,46),(0x693c32e27a1d2240,28,36),(0x1c52eb881658e640,29,46),(0x24aee7d74f159bb8,29,51),(0x2e1025ba32dcaf50,31,36),(0x14dc01688bb13ac4,31,51),(0x400232a9972480f0,31,59),(0xcf0faa3b77ae5b50,32,36),(0x3223bd145cb79340,34,57),(0xb4db4facc3137ec,35,39),(0x1358a31f7d574470,35,40),(0x2a58de00c89151db8,35,47),(0x28249095e8ce39330,35,50),(0x1c7e6b6d283910534,36,46),(0x1fb1cdbd00b8cb31c,36,51),(0x8f6d07195ae3c098,36,52),(0x3b6821219a0ebde,38,43),(0x367ef0a425704d0,39,46),(0x5b851ef88d8611a,39,57),(0xa390b1d3fdcfff6,39,59),(0x8f11cccb15bca90,40,51),(0x535391d93ce6ce2,40,57),(0x428b2df15bf9c79,40,59),(0x1437664043e637f7,43,43),(0x172942d25e9c2cbf0,43,47),(0xa6b0020b4497c248,43,54),(0x9a5f2c54c6298330,45,50),(0x7c36778b6edb6f72,46,46),(0xcb3486ccc3169858,46,49),(0x5ad0d0988feb1f1c,46,52),(0xfb83367bcc2729fc,47,53),(0x3b32541b8c1dcbf8,47,56),(0x32e94e62e300bdaf,49,49),(0x6989afac49e017d8,49,52),(0x905310557160c786,51,52),(0x452adc09eab87474,51,54),(0x6023743f445823cc,51,55),(0x29e42ceb78d1e3ab,52,52),(0x77aa1d59a81ca188,53,53),(0x141c4edb9d2748188,53,54),(0x1cd8de60be89ca7c,53,58),(0x118a5ba39eb13033c,53,59),(0xd5ad40106a4386e8,54,54),(0x7b0f90b7b853ceb1,54,59),(0x40906a321bd497ce,55,56),(0x852da47d2abda85e,57,57),(0x165e9cdeec2952b6,58,58),(0x1381a38a50211f8d1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18163

namespace W113Vega13.C00.N18165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1fdc3,0x211011000011,[.raw 2 0x3d75ff5 6 0x13b02013a02]⟩,⟨2,42677,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,88339,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,35421,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013a0139013306]⟩,⟨2,70169,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x3b281,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,68347,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,1441,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,76651,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013102]⟩,⟨2,0x255c6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02013402]⟩,⟨2,1972,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1350133012e020c08013902]⟩,⟨2,89150,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18165.length) := [(10694,0,0),(21873,0,1),(22230,0,2),(21780,0,3),(21448,0,4),(21834,0,5),(21879,0,6),(21218,0,7),(21414,0,8),(21481,0,9),(21883,0,10),(21768,0,11),(21200,0,12),(10767,1,1),(21353,1,2),(21553,1,3),(21835,1,4),(21437,1,5),(21538,1,6),(21909,1,7),(21843,1,8),(21860,1,9),(21496,1,10),(21707,1,11),(21771,1,12),(10332,2,2),(21479,2,3),(22078,2,4),(21521,2,5),(21410,2,6),(22336,2,7),(21878,2,8),(21839,2,9),(21323,2,10),(21236,2,11),(22666,2,12),(0xbdd1b,2,47),(10798,3,3),(21727,3,4),(21494,3,5),(21504,3,6),(21909,3,7),(21843,3,8),(21848,3,9),(21555,3,10),(21780,3,11),(21691,3,12),(0x286bf,3,24),(0x52d90a,3,35),(0x166900,3,43),(0x24c175,3,47),(0x210dc0,3,53),(0x1db33d,3,60),(10737,4,4),(21783,4,5),(21874,4,6),(21310,4,7),(21496,4,8),(21509,4,9),(21837,4,10),(21762,4,11),(21344,4,12),(10571,5,5),(21326,5,6),(22037,5,7),(22153,5,8),(22166,5,9),(21459,5,10),(22212,5,11),(21209,5,12),(10710,6,6),(22024,6,7),(21983,6,8),(21992,6,9),(21408,6,10),(21871,6,11),(21618,6,12),(0x8d49e,6,47),(10497,7,7),(21271,7,8),(21304,7,9),(22033,7,10),(21678,7,11),(21188,7,12),(10634,8,8),(21190,8,9),(21920,8,10),(21254,8,11),(22006,8,12),(10608,9,9),(21897,9,10),(21209,9,11),(21999,9,12),(10715,10,10),(21683,10,11),(21869,10,12),(10392,11,11),(22832,11,12),(9963,12,12),(61097,14,51),(0x4963d,15,36),(0x24bf6,15,60),(2083,16,46),(0x99b7d,17,36),(0x2c863,18,53),(1554,20,36),(0x484a2,23,36),(0x5bbc3,23,47),(0xa2717,24,34),(0x42400,24,36),(0x49f05,24,43),(92376,24,46),(0x223c8,24,47),(0x5220c,24,51),(0x9f547,24,60),(25428,27,36),(0x3abcd,27,51),(35975,29,44),(0x2a991,29,45),(91987,29,51),(0x3b506,29,59),(0x50c74,31,36),(2165,31,51),(0x4665a,31,59),(0x3f41e,32,47),(11878,32,60),(0xe7d6e,33,36),(0x992ef,34,44),(0xafbb6,34,45),(0x18136a,34,46),(0x359a3,34,54),(0x2d2db,34,55),(0x274d57,35,50),(56322,36,38),(12386,36,40),(0x62780b,36,50),(0x857a0,36,54),(0x100397,36,57),(9628,39,45),(46593,39,46),(16360,40,46),(52950,40,51),(0x8f6cb,43,44),(62024,43,45),(0x77f3b,43,54),(0x87c36,43,55),(0x4bc17,43,58),(0x6a3ac,44,51),(0x34ba6,45,47),(0x1553f3,46,53),(77686,46,59),(0x1bf09e,47,50),(0x30932,47,54),(0x25dac9,50,59),(0x180b72,51,55),(0x233f1,51,56),(0x11102f,51,60),(0xf673e,53,58),(0xc394c,53,60),(0x7275b,54,54),(0x49762,54,59),(31451,54,60),(0x2ef4c,55,56),(0x27fb9,57,59),(68294,58,60),(0x19f7af,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48299,![2,-2,-2,-1,1,-4,-3,3,4,4,-2,4,-3]),(54,![16,-16,-15,-15,13,-40,-26,31,37,37,-19,37,-28]),(0x1d3e2,![1,-2,-1,3,-1,1,-1,3,-1,-1,4,-1,-3]),(1460,![16,-7,-31,-4,12,3,-5,20,0,0,-10,-22,40])]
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
theorem conclusion : AffineWireTree.Solves t18165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18165

namespace W113Vega13.C00.N18166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24ea52c,0x1100100111200,[.raw 2 0x17df57f 10 0x13a02013c0132012d06]⟩,⟨2,0x658b40f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0x3b08077,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x11895db,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c013a013206013b02]⟩,⟨2,0xc2b2131,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x687b40,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x8d3de0d,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x5eeb43c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x42eaaae,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x506a50,0x100102111100,[.raw 2 0x37df55f 10 0x13c013a012d06012b02]⟩,⟨2,0x40dbef4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x335501d,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013c02]⟩,⟨2,0xb7df93,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13b013a013206013c02]⟩,⟨2,0x1b87162,0x110110201100,[.raw 2 0x35d7f5f 12 0x1390201350133012e020c08]⟩,⟨2,0xd4215f,0x2101111000,[.raw 2 0x3fdd57f 10 0x13c02013b013a013206]⟩,⟨2,0x2d86647,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1350133012e020c08013902]⟩,⟨2,0xf52f0f,0x110120101100,[.raw 2 0x35df75f 6 0x13902013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18166.length) := [(0x2ec7f,0,0),(0x5dfff,0,1),(0x5e320,0,2),(0x5e054,0,3),(0x5d8bd,0,4),(0x5e114,0,5),(0x5e437,0,6),(0x5dfd8,0,7),(0x5e07c,0,8),(0x5e098,0,9),(0x5df10,0,10),(0x5ddb3,0,11),(0x5dc71,0,12),(0x2ee69,1,1),(0x5dcbf,1,2),(0x5de5b,1,3),(0x5dff2,1,4),(0x5e008,1,5),(0x5e0ca,1,6),(0x5dfb5,1,7),(0x5e05e,1,8),(0x5e061,1,9),(0x5e147,1,10),(0x5ddda,1,11),(0x5dc54,1,12),(0x2ef5c,2,2),(0x5dd0b,2,3),(0x5e0c1,2,4),(0x5dfa2,2,5),(0x5db40,2,6),(0x5e1b0,2,7),(0x5df4b,2,8),(0x5df44,2,9),(0x5e19a,2,10),(0x5e04f,2,11),(0x5de63,2,12),(0x2efd3,3,3),(0x5e1de,3,4),(0x5e2ad,3,5),(0x5df93,3,6),(0x5dcd9,3,7),(0x5df67,3,8),(0x5df4b,3,9),(0x5df28,3,10),(0x5db63,3,11),(0x5e0ac,3,12),(0x1a93f62d,3,24),(0x246d6e05,3,34),(0xfcd0d820,3,35),(0xcf52df,3,36),(0x1113a7d6,3,43),(0x21c87366,3,46),(0x13f83a37,3,53),(0x2ec3a,4,4),(0x5ded6,4,5),(0x5e69f,4,6),(0x5e1d1,4,7),(0x5e0d1,4,8),(0x5e0f7,4,9),(0x5dfcb,4,10),(0x5de9c,4,11),(0x5dad0,4,12),(0x2f10b,5,5),(0x5dc44,5,6),(0x5e14c,5,7),(0x5dd3e,5,8),(0x5dd12,5,9),(0x5dfe5,5,10),(0x5dd79,5,11),(0x5e450,5,12),(0x2eef2,6,6),(0x5dd54,6,7),(0x5deb8,6,8),(0x5deec,6,9),(0x5de2b,6,10),(0x5e18c,6,11),(0x5e245,6,12),(0x2ed66,7,7),(0x5df6e,7,8),(0x5df73,7,9),(0x5ddec,7,10),(0x5debd,7,11),(0x5e10f,7,12),(0x2efa8,8,8),(0x5df5b,8,9),(0x5def5,8,10),(0x5e205,8,11),(0x5dfed,8,12),(0x2efb3,9,9),(0x5def0,9,10),(0x5e201,9,11),(0x5dfdb,9,12),(0x2eec4,10,10),(0x5df6f,10,11),(0x5e23d,10,12),(0x2f0c3,11,11),(0x5d980,11,12),(0x2ee58,12,12),(0x8a927f5,14,36),(0x1c2f47d,16,46),(0xee7ae1b,18,35),(0x2966cc2,18,47),(0x238aec8,18,51),(0x4e9fe55b,24,34),(0x21df7dc,24,35),(0x4149f1e8,24,36),(0x15e6603f,24,43),(0xaf89d72,24,51),(0x14d428f3,24,59),(0x160a2842,29,36),(0x33818d9,29,44),(0xbd0c59a,29,45),(0x10faa21,31,36),(0x4cb0f186,32,36),(0x1c0e54c,32,59),(0x33b4ba1f,33,36),(0x37cf8dc8,34,44),(0x6aa4a96,34,45),(0x184e5f56,34,54),(0xb0ce09f,34,57),(0x12804ad8,34,60),(0x1f3f3f9f,35,47),(0xe61763b5,35,50),(0x13cc34be,35,54),(0x27fe0ef1,35,60),(0x112d366,36,40),(0x9095e92b,36,50),(0x9e2a13b,36,51),(0x141597bf,36,54),(0x691c20ee,36,59),(0xd42e88,40,47),(0x866b00,40,51),(0x1c4b5a00,43,45),(0xb14bab8,43,46),(0x57ec505a,43,51),(0x3455789,43,54),(0x319c7ea,43,60),(0xcdda0a7,44,59),(0x229b4776,45,50),(0x1d0aef2,46,51),(0x175575ae,46,53),(0x94d13ac,47,50),(0x38c45bbd,47,54),(0x1872e58b,47,56),(0x7a45c22,47,57),(0x1a3ae6e6,47,58),(0x2351dd2,50,53),(0x340b4740,51,53),(0x159d7b13,51,54),(0x65ceced6,51,59),(0x515b1eee,53,54),(0x32eb5ad9,53,58),(0x1c0e886e,53,60),(0x93a6423,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9e4f8,![3,-5,-40,1,29,-5,30,-19,10,10,-7,-15,-14]),(0x63b69,![39,8,-10,-7,40,-23,-34,-2,-8,-8,-4,29,23]),(0x15961e2,![0,1,1,3,0,0,0,0,-1,-1,-1,-2,4]),(0x7c919,![5,-8,-10,-29,-2,-2,-2,3,11,11,12,23,-40]),(0x80b28,![0,14,3,-16,18,-40,0,-4,2,2,2,28,9]),(0xba026,![13,-27,-18,6,-13,-15,-2,37,0,0,40,19,-36]),(0xe5410,![17,-21,-32,-24,40,6,7,-31,12,12,1,-15,-22]),(0x161261,![25,-10,-18,15,21,-5,-23,22,-7,-7,1,-15,40]),(0x1d63e2,![14,-3,-2,-24,19,-33,-5,-3,10,10,-1,40,-26]),(0x2d65f0d,![1,1,-1,-4,3,1,1,-4,2,2,-4,-4,1]),(0x21008,![11,-14,-40,1,2,-1,14,29,7,7,6,-19,-19])]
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
theorem conclusion : AffineWireTree.Solves t18166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18166

namespace W113Vega13.C00.N18169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,19792,0x1001010121100,[.raw 2 0x1f7775f 12 0x13901380137060130022404]⟩,⟨2,0x2100e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,95665,0x1001010211001,[.raw 2 0x1f77d7d 12 0x136020137012c012b020108]⟩,⟨2,57637,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,63653,0x110101020011,[.raw 2 0x35ddff5 12 0x13002240401390138013706]⟩,⟨2,51262,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,99100,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,44490,0x100102111100,[.raw 2 0x37df55f 10 0x1380137012c06012b02]⟩,⟨2,0x2558d,0x1000110121100,[.raw 2 0x1fd775f 12 0x13901380137022408013002]⟩,⟨2,28130,0x1020110101100,[.raw 2 0x1fd775f 14 0x13901380237012b02240a013002]⟩,⟨2,0x1f7eb,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,27130,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,7323,0x110101200110,[.raw 2 0x35ddfd7 12 0x137012c012b020108013602]⟩,⟨2,43335,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,45325,0x110110201100,[.raw 2 0x35d7f5f 14 0x13702070401350133012e020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18169.length) := [(1197,0,0),(2215,0,1),(1567,0,2),(2541,0,3),(1763,0,4),(2489,0,5),(1343,0,6),(1796,0,7),(2215,0,8),(2211,0,9),(2569,0,10),(1316,0,11),(3064,0,12),(686,1,1),(2614,1,2),(1546,1,3),(3202,1,4),(2295,1,5),(2836,1,6),(2189,1,7),(1913,1,8),(1936,1,9),(1144,1,10),(3009,1,11),(859,1,12),(999,2,2),(988,2,3),(1592,2,4),(1820,2,5),(2710,2,6),(1897,2,7),(2672,2,8),(2656,2,9),(1806,2,10),(3255,2,11),(1593,2,12),(605,3,3),(2246,3,4),(3348,3,5),(1736,3,6),(1059,3,7),(2754,3,8),(2758,3,9),(1492,3,10),(2169,3,11),(2123,3,12),(0xe5057,3,35),(0x40b3a0,3,36),(0x15eb1e,3,46),(0x1ec75d,3,47),(0xed6a7,3,53),(0x118249,3,54),(42035,3,57),(370,4,4),(1759,4,5),(1520,4,6),(1945,4,7),(2542,4,8),(2509,4,9),(3046,4,10),(1747,4,11),(3315,4,12),(0x10ab27,4,55),(1123,5,5),(1092,5,6),(2137,5,7),(1818,5,8),(1845,5,9),(3023,5,10),(649,5,11),(3358,5,12),(1443,6,6),(2589,6,7),(2222,6,8),(2196,6,9),(2282,6,10),(2983,6,11),(1681,6,12),(0x99d75,6,46),(0x1711da,6,47),(923,7,7),(2628,7,8),(2620,7,9),(1641,7,10),(3024,7,11),(1562,7,12),(811,8,8),(1605,8,9),(2205,8,10),(1837,8,11),(1968,8,12),(816,9,9),(2180,9,10),(1807,9,11),(2003,9,12),(598,10,10),(2373,10,11),(1397,10,12),(1505,11,11),(1596,11,12),(0xb6372,11,44),(0x3874e,11,45),(923,12,12),(0x10a518,12,47),(0x1f74fc,12,54),(23929,17,57),(0x61ad9,18,35),(0x637e3,18,53),(0x2f6f6,18,57),(0xedbbb,24,35),(0xa0c3e,24,36),(0x741b6,24,46),(0x662ff,24,53),(51983,24,55),(29529,24,57),(0x27a7d,25,55),(0x6274c,26,36),(53404,26,55),(0x7d2b2,29,51),(0x1d873,29,53),(0x42b0d,30,55),(3753,31,36),(81207,31,46),(0x22d79,31,57),(0x165890,32,36),(0x8417c,32,55),(0x5042d,33,36),(0x44db7,33,53),(0x15a22b,35,47),(0x1aac3,35,49),(6472,36,38),(41566,36,45),(0xe8ab7,36,46),(0xf3df6,36,47),(33948,36,48),(0x87194,36,52),(46324,43,46),(0x3d2e4,43,47),(0x36237,43,51),(0x746eb,45,47),(0x49e1c,45,50),(0x4d08a,46,46),(0x119093,46,51),(0x1cc87,46,55),(0x7fd1b,46,57),(0x51871,47,47),(0x79f93,47,51),(0x161650,47,53),(0xc3b9f,47,55),(0xa25d3,47,57),(0x759a3,49,57),(0x3ecea,50,54),(0x6c4c4,51,51),(0x4be10,51,52),(0x24e114,51,53),(53097,51,55),(0x56233,52,55),(96395,53,53),(0x2ada4,53,56),(0x7e8fd,54,54),(0x63c2d,54,55),(0x3f0ee,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8040,![2,4,1,0,2,-1,-3,-2,-1,-1,-1,4,1]),(312,![21,35,8,5,23,-6,-34,-20,-11,-11,-8,40,13]),(660,![11,-21,36,40,38,-11,6,28,-34,-34,-1,-17,-16]),(147,![25,-18,-26,19,8,33,-33,-18,-1,-1,6,-40,28]),(249,![15,-38,-9,-30,38,33,12,-18,5,5,-40,20,-36])]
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
theorem conclusion : AffineWireTree.Solves t18169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18169

namespace W113Vega13.C00.N18170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19962,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x313fb,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,19939,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,43152,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1b364,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390132012c06013602]⟩,⟨2,0x28f76,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201390132012c06]⟩,⟨2,56369,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x23916,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,12288,0x1001010110102,[.raw 2 0x1f775df 10 0x1360132012c06013902]⟩,⟨2,53496,0x110110201100,[.raw 2 0x35d7f5f 14 0x13702070401350133012e020c08]⟩,⟨2,9208,0x110101200110,[.raw 2 0x35ddfd7 27 0x14391e371e330532142f052e462c282b021d021310103c17013602]⟩,⟨2,74078,0x1120110101100,[.raw 2 0x17d775f 25 0xf3705360535052b0a2402180210020f040e0a071415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18170.length) := [(1510,0,0),(2731,0,1),(3454,0,2),(3428,0,3),(3803,0,4),(3835,0,5),(4039,0,6),(2794,0,7),(5300,0,8),(2976,0,9),(4114,0,10),(3472,0,11),(2554,0,12),(2287,1,1),(4369,1,2),(4167,1,3),(2985,1,4),(4340,1,5),(4086,1,6),(3028,1,7),(3865,1,8),(2368,1,9),(3095,1,10),(3729,1,11),(3742,1,12),(2053,2,2),(3423,2,3),(3165,2,4),(3764,2,5),(3786,2,6),(3767,2,7),(2843,2,8),(3855,2,9),(3456,2,10),(3193,2,11),(3475,2,12),(0x1c072,2,36),(2094,3,3),(2753,3,4),(4385,3,5),(3364,3,6),(3811,3,7),(2654,3,8),(4405,3,9),(3134,3,10),(2923,3,11),(4293,3,12),(0xd505a,3,53),(0x12fd67,3,55),(2418,4,4),(2362,4,5),(4427,4,6),(3401,4,7),(4867,4,8),(3620,4,9),(3938,4,10),(3878,4,11),(2832,4,12),(91038,4,53),(2834,5,5),(2485,5,6),(4676,5,7),(775,5,8),(4788,5,9),(2303,5,10),(2602,5,11),(5270,5,12),(1979,6,6),(3626,6,7),(4055,6,8),(2709,6,9),(3445,6,10),(4617,6,11),(3982,6,12),(1537,7,7),(4188,7,8),(3470,7,9),(3489,7,10),(3263,7,11),(3059,7,12),(0x63f6d,7,54),(0x3eecbd,7,55),(2474,8,8),(2511,8,9),(4610,8,10),(4368,8,11),(3661,8,12),(2506,9,9),(3423,9,10),(4282,9,11),(3656,9,12),(2359,10,10),(4348,10,11),(3307,10,12),(1420,11,11),(2219,11,12),(0xd2ee9,11,50),(0x73c96,11,51),(0x89497,11,56),(1407,12,12),(0x20c35,12,46),(42215,13,18),(23164,13,50),(0x25548,13,54),(0x6e1b5,13,57),(0x3b3db,14,46),(0x1cf15,14,47),(0x24f63,15,57),(30704,16,24),(0x20af7,17,36),(0x4d666,24,25),(18801,24,29),(24485,24,30),(0x4a070,24,34),(0x7bdf4,24,35),(6746,24,44),(53121,24,45),(0x25243,24,46),(0x3041c,24,51),(0x401b8,24,55),(0x28adb,24,57),(0xa5699,29,44),(0x49c31,29,45),(0x1a32a,33,36),(0x29683,34,54),(0x84aa9,34,56),(0x30516,35,46),(0xf1910,36,44),(0xea55b,36,51),(0xa53ed,36,53),(0x2cd48,36,54),(0x44221f,36,55),(0x19ec6b,36,56),(10834,38,46),(9849,38,57),(0x6137d,43,46),(42929,44,46),(0x3bd57,44,53),(0x69a2c,44,54),(0x11c463,44,55),(0x3e3b8,44,57),(0xd965f,45,47),(0xc3e4d,46,51),(31313,46,53),(60198,47,47),(0x13a4c1,47,53),(0xffd03,47,54),(0xfe5cd,47,55),(0xa02ea,51,52),(0xc09b8,51,53),(0xe6527,51,57),(0x4ef52,52,53),(0x1c95cf,53,54),(0x60533,53,55),(0x6f4d5,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42379,![1,-3,-1,-1,4,-4,-1,0,3,0,3,1,-1]),(1980,![1,-2,-1,-2,3,3,1,-1,1,-4,-3,1,1]),(551,![9,-16,-20,32,3,29,-2,6,-18,-20,17,-20,-40]),(474,![24,-2,-19,-11,10,-40,6,1,39,-27,32,0,-13]),(1108,![39,26,-25,0,-13,-25,-11,32,-40,31,13,-26,18]),(1264,![16,-15,7,28,38,31,-32,-8,-20,-32,-1,7,-40]),(5306,![0,2,1,0,-1,2,0,1,0,-4,-2,0,3]),(250,![1,25,10,4,-10,17,3,6,1,-40,-24,-4,26]),(39736,![1,0,-4,4,-3,3,-2,2,-4,4,0,-4,2]),(480,![10,0,-36,38,-28,35,-23,18,-37,36,-4,-40,22]),(402,![12,-24,-11,-28,-31,-31,-22,17,22,33,40,6,25]),(7607,![2,1,1,0,1,-1,-2,2,-1,-2,-1,4,4]),(165,![19,5,13,2,10,-8,-18,16,-15,-24,-15,38,40]),(608,![2,18,15,10,-40,26,-23,9,-39,7,10,-18,3]),(224,![15,-40,-5,-9,19,29,-22,10,-5,-1,-5,-8,-10])]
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
theorem conclusion : AffineWireTree.Solves t18170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18170

namespace W113Vega13.C00.N18172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1f816ae2d494c099921e2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x2998d5af9490b5ab61dd6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x139020130020704]⟩,⟨2,0x1a4c6d02ab51f592946c6,0x1000100111200,[.raw 2 0x1fdf57f 25 0x1390205370536053405330530052f0f2d041b0218040e1915]⟩,⟨2,0x8122bc59c650304f0e7a,0x1000110121100,[.raw 2 0x1fd775f 8 0x139020704013002]⟩,⟨2,0xc1c466e986ff849ddbc4,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x1a6e44043bd5a37efd88a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x177dab4596f2ae5859b34,0x1001010201110,[.raw 2 0x1f77f57 33 0x12f0201913814360f3519330f2d052c05281e242e21021f021d3019021201961b]⟩,⟨2,0x330249f73ba98296f37ae,0x1001010211001,[.raw 2 0x1f77d7d 31 0x136020a3955380a351433052f0a2d052c03271621061f1a19021314015a1b]⟩,⟨2,0xc2580d6b82ee594712ae,0x120100110100,[.raw 2 0x37df5df 10 0x138020404012b020304]⟩,⟨2,0x2bf4403dc5f205e097bee,0x1020110101100,[.raw 2 0x1fd775f 12 0x1390137012b020708013002]⟩,⟨2,0xa659b3983d3e5047bfe2,0x110110201100,[.raw 2 0x35d7f5f 14 0x13702070401350133012e020c08]⟩,⟨2,0x65e55056b8cd6e648e7e,0x111011200011,[.raw 2 0x3575ff5 19 0xf370534052e052b021f0419040d0a0f013902]⟩,⟨2,0xac45a99da3a5ce9ca52a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x5656c4581264cb2668a8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6a54f77a13f1deea3934,0x101102111000,[.raw 2 0x375f57f 10 0x134020139012d012b06]⟩,⟨2,0x89f506bd44d3bd759458,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x10a2d3ad09e522978d35c,0x110101200110,[.raw 2 0x35ddfd7 31 0xa3955380a351433052f0a2d052c03271621061f1a19021314015a1b013602]⟩,⟨2,0x36f2908bdad305a14373c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x442c8f379eec7489b4f2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x100cc948cb792b6f5158,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013202]⟩,⟨2,0x78f2703cec4b5b5cadd6,0x1021011010011,[.raw 2 0x1f75df5 19 0x5330a2b022102190218020f020d0f0f013702]⟩,⟨2,0xacdfe942615c831df610,0x110101210001,[.raw 2 0x35dddfd 33 0x1913814360f3519330f2d052c05281e242e21021f021d3019021201961b012f02]⟩,⟨2,0x100d0a866e7b05ecceffe,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1350133012e020c080137020704]⟩,⟨2,0xff7cec96a81b9fd7cc3e,0x11001020011,[.raw 2 0x3d7dff5 10 0x133020139020b020706]⟩,⟨2,0x48fe4b6a6ca759933090,0x101001210011,[.raw 2 0x377ddf5 16 0x1350130012e0601390137012b020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18172.length) := [(0xfa0eca2d1245fd7fb5bc,3,41),(0x4659749ace750edae8240,13,14),(0x6d38d5219ce5f21d9904,13,18),(0x178aef17227c029d330ec,14,14),(0x6d2b3734078f74f13fc22,14,54),(0x2a38722742ff58b276b26,15,47),(0x2bb239ddb68fd2ebfca18,15,55),(0x1d126b41b9fd7f2fd9130,16,31),(0x41d9e92d4809bf1493222,16,45),(0x371a723e1290c5550543c,16,47),(0x8571d5b0559ec3623c9c8,16,57),(0xad43a3ab44179394476c6,17,53),(0x5a6e0c5148d51623d93a,17,56),(0xa64a34b5c4341b5bb1a8,18,25),(0x15c3aa0897814eb0aab7e,18,45),(0x1bf51ec88a1aec81820e,19,51),(0x11f6a2438e1303ebf7d22,19,57),(0x3337873866a23d10a324,20,25),(0x168cc22257be6a2efdb3e,20,45),(0x2f9ebdc6e9eb0c3473b0,20,53),(0x2321ab2a51595caf98ec4,21,36),(0xdd1abb268035b0cc4cb0,22,36),(0xc0a9b832f00c24f7cddc,22,45),(0x2791f8b9d51a8419a7190,22,53),(0x690c20873fe36ed2a38,23,25),(0x34ebf1e8e79e3550e08d8,23,46),(0x54b0ae26ee2d67b020b94,23,51),(0x33a9f7acba681063a3eb4,24,25),(0x6dae23a50c8b72ef5c9ca,24,46),(0x78ddc5bb6a4ed3bc99a0e,24,55),(0x13dd6faaec8613744e358,25,29),(0x2d3b669c4ada3854b028,25,43),(0x302974dbbb83c4b0c36c8,26,54),(0x801218b8f9630c4e540ea,26,57),(0xf40db3ac60c6a9385dc8,27,31),(0x756350f816785718a6f8e,27,56),(0x13fff55cd8381c274b0dac,28,36),(0x388b7849f3ae7b436ce94,29,29),(0x2ce101eb249a1c07659aa,29,44),(0x1e4e4a7b052e306307e88,29,51),(0x4aa81f376379d6af7a5ba,29,52),(0x3de803c75a193651abf8,30,31),(0x15defe9762bf3f8177e,30,39),(0x23ef8f453a0e4124e8f4,31,31),(0x5ef6f5e34ab2c970252b8,31,45),(0x2b258dadd5dc8698769fc,36,38),(0x9a1de10812bfc7337d30,38,43),(0x3fdd5ef94a97c5778907,38,53),(0x1836b21b1a57337167c93,38,55),(0x86cdb6e8c7238051bc78,38,56),(0x922c21945c6cb6ec4012,39,45),(0x160e9aaed5419abcacae8,39,47),(0x1d99a653aab3f40625388,39,51),(0x6405d54a7b0e258f789a,39,52),(0x52e2ae34e1c66f6e8ff6,39,53),(0x18ae6c2dd54ada93f9c,39,56),(0x223a8d5413bf584f016,40,46),(0x16af41d0ff7cb459581f,40,51),(0x1730768d7c849aded267e,40,54),(0x290b478ecd6801403dc2,41,46),(0x63b54ab00539c43228ad,41,51),(0x47b911cee2ac76dd4066,41,55),(0x60e4bb0aba5bc3e191b9,42,46),(0xf772022e095e5332286f,42,47),(0x4b4785617452d5f85a7d,42,56),(0x1c8901546de8871df5d48,44,55),(0x751c1907c4d2d148b5979,45,50)]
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
theorem conclusion : AffineWireTree.Solves t18172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18172

namespace W113Vega13.C00.N18174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3fdcd042442fbd64,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020130022404]⟩,⟨2,0xa8868fdf6bc0052,0x110101020011,[.raw 2 0x35ddff5 8 0x130022404013a02]⟩,⟨2,0x24f32d835ad86f5c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x26e244ba23162b70,0x1001010211001,[.raw 2 0x1f77d7d 29 0x1360255380a3514330f2f0a2d052c032714241a21021f1a1902135a19]⟩,⟨2,0x271d0882d5d6942c,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1dcf138a9f8649c6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x84dc848f00d571a,0x110121000011,[.raw 2 0x35ddff5 8 0x139022404013a02]⟩,⟨2,0x71d7bb12ea0157aa,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013902]⟩,⟨2,0xe64fa43d76ba12,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013002]⟩,⟨2,0x3726a6d97e8a79f4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x1a738f37e99c0440,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x23b4c32f35b7058e,0x110101200110,[.raw 2 0x35ddfd7 29 0x55380a3514330f2f0a2d052c032714241a21021f1a1902135a19013602]⟩,⟨2,0x3e3ea2508fa48db6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0x18cd897fc06a31c,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x181c6d39a5286938,0x110101210001,[.raw 2 0x35dddfd 33 0x1913814360f3519330f2d052c05281e242e21021f021d3019021201961b012f02]⟩,⟨2,0x12584628d926fc8c,0x110110201100,[.raw 2 0x35d7f5f 14 0x137020704023501330132012e08]⟩,⟨2,0x62cca200950be26,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18174.length) := [(0xd44276094e88eafc,3,15),(0x110cda7aa585fcb78,3,32),(0x2bcc1111be4204b8,11,14),(0x31eabcd1e14b0f10,13,18),(0xf52910ab2e1eff92,13,50),(0x62a6bea951d0e1a8,13,53),(0x4bee0b02e1601e6c,14,45),(0x8badd4892de35f98,14,47),(0xbb391711b4b5c18e,14,57),(0x468153ea1ec71388,15,36),(0x358ed7673d2f53a6,15,53),(0x5acf580fb7294502,15,55),(0x29063548bbd66498,16,33),(0x9333c9ec6484d3a2,17,53),(0x3a6765743034add6,18,56),(0x45bf6d79743f5f9c,19,51),(0x95bd723f0a50b626,19,53),(0xcd8fcc3b786a32f8,20,36),(0x7eee8c63921cfddc,20,53),(0x2b5d758f9d062982,21,47),(0x1a5e60e49baf4f70,22,54),(0x46eadf329b0e6580,23,51),(0xa16fe5e5885ba152,23,54),(0x13d9b6772df6bc84,24,24),(0x7f90a2891d8f4bc,24,25),(0x1feac767075d542fc,24,36),(0x5e9edaf34ec86c56,24,46),(0xdc1d758dfa4bb2a,25,49),(0x246ef78339fc1c9a,25,51),(0x906a60ab98dcbce4,25,55),(0x48796f9a52c26084,26,26),(0x36e1bdd42194210,26,33),(0xcf0852ab8cb74aa0,26,36),(0x226609b34f8cd716,26,53),(0x2ba00eba8118d222,26,55),(0xb97256b0e1d52108,26,56),(0x10939f1332909c0ae,27,56),(0x54d0bea6bd87b32c,28,36),(0x117d5af317220551c,29,36),(0x13f538edfe5afdfba,29,51),(0x9665192bc51b4f8a,29,53),(0x7e816913d23595fe,29,56),(0x7eee8c63921cfddc,30,47),(0x4115f7293d5d122c,30,51),(0x319b12ff80d4638,31,31),(0x5d33a26066de2a5c,31,45),(0x8cfbfb129f267588,31,57),(0x26054d5503e571c30,32,36),(0xba8e1e6eac8d0810,32,55),(0xdb1b6aaf6c435620,33,36),(0x22e672200322b16a,33,45),(0xc9f098e82bfc6c70,33,53),(0x12bef79bbbfd9c18,36,38),(0x4abfcaff9a37428,38,46),(0x604469bdba1aa9a,38,47),(0xdfe2518673def18,38,56),(0x11ef5d6c2b18ed2a,39,47),(0x13504c5254865b4f,39,51),(0xfc218eccbd7586e,39,56),(0x66c3f0e944d8777,40,43),(0x96ad726f4805451,40,56),(0x41adfd93df65a56,42,47),(0x3c8dcf5f8af1e761,43,43),(0x86287501239ea0f,43,57),(0x20da5c38f162064d,44,47),(0x8d635b8847c6225a,44,51),(0x12b846bf8cf5d3d8,44,52),(0x624eaa2120621613,44,57),(0x2a34137ac5e9c963,45,50),(0x13e848fdfe409a1dd,45,55),(0x5ea1fa8882026187,49,52),(0x4675078efa409d2b,49,53),(0x134f44fdd010ddbb4,49,57),(0xbc8ae05ad55087a7,51,53),(0x4076faee6ee15096,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18174

namespace W113Vega13.C00.N18175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x18243996cc453451e9e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xcd1282ee76017bd6c6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x92f0ca6d3dc301a4c0,0x1001210110100,[.raw 2 0x1f775df 23 0x53a05381e321e2c012902191c18020d4111013a020304]⟩,⟨2,0xf019c04e8a19dc78c,0x1001010111102,[.raw 2 0x1f7755f 8 0x136020204013a02]⟩,⟨2,0xf30e478c2b7271b24,0x1001010110102,[.raw 2 0x1f775df 12 0x1360132012c06013a020304]⟩,⟨2,0x967121d74b5fdf6974,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x11dc272969d527b320,0x1001010211001,[.raw 2 0x1f77d7d 27 0x136020f3a32380a330a2f0f2c0227122102201219021504104617]⟩,⟨2,0x129446dab2979d9fde4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x114bbd989c4e1a150d8,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a020204013602]⟩,⟨2,0x6b5d23042213ca667c,0x110101010021,[.raw 2 0x35dddfd 8 0x13a020404012f02]⟩,⟨2,0x7d93d0cdc250407dfc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x64741d7cb3fff819e0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102012d02]⟩,⟨2,0x2ce48592be2594230e,0x110101200110,[.raw 2 0x35ddfd7 27 0xf3a32380a330a2f0f2c0227122102201219021504104617013602]⟩,⟨2,0xfd888d0ad894ebbcb2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0xdb472cde90dd4e428c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013102]⟩,⟨2,0xb7a6621887a3e2c1e8,0x110101210001,[.raw 2 0x35dddfd 27 0x53a50380a3605350a33052d052c03280a241c211c195517012f02]⟩,⟨2,0x8266e3e2d6f4e693a,0x21011010011,[.raw 2 0x3f75df5 12 0x13302070401370135013206]⟩,⟨2,0x54d7cb0b23bbe1253a,0x1100110101120,[.raw 2 0x17d775f 10 0x12f0224020b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18175.length) := [(0x2a50b367d3216afc9dc,13,14),(0x16c1e6266abbfec904,13,17),(0x12b40d11e4b7bce0964,13,18),(0x322686931b04f4f24,13,33),(0x1a14e6d38160ce907e2,13,50),(0x1d0892a8e432f391814,14,24),(0x286622e5e376f38228c,14,47),(0xa9ca65d753b8afb6e,14,57),(0x18da431ee42e4b336a0,14,58),(0x2d6e294c515a8123be8,15,54),(0x496b127472588e140fc,15,55),(0xc73189e741c84754e,16,50),(0x175b521c08044d1a1a,16,54),(0x15f0ca50aa94eeb686,17,53),(0x5a45949588b06dfb70,18,25),(0x1160b95f042599a3e92,18,51),(0x1f1c699216a496518dc,19,53),(0x10d2cb70b3aeeaac49c,20,53),(0xc6486677d79c31c084,21,47),(0xee85e42c2afb4e3e72,21,56),(0x348233341d4e2cbd17c,21,58),(0x1e60b03e779c54b08ee,22,45),(0x25f5c67f88a8a97b2,22,54),(0x21de1c432ca7e33b7e2,23,57),(0x570657e2acd81cfa24,24,38),(0x1dc1f59fbe0bf16bd4,24,39),(0x2ccc0ad8932a5d1738,25,47),(0x23081c6aa2fb54bf24e,25,51),(0x11667dda950d7be324,25,54),(0xe502488eef5a44455e,25,55),(0x37a10102d148058d888,26,35),(0x1816e11f211241c9998,26,53),(0x45ed09a483c32ae734,26,54),(0xd8d5f87ca814ddc774,27,45),(0x325f28081a4338ee10e,27,56),(0x35e60f2358b94e42a0,27,58),(0x26ac068d88c567841ea,28,51),(0x32b0e7b3e056cde7c7e,28,53),(0x2af793af3ae9f2eff34,29,45),(0xbd9f41acfbbb8935fc,29,51),(0xa13b111f78b6a55f64,29,53),(0x1816ff529aa9a8cacfc,29,58),(0x3d6ac94ffea2d2b57e,30,51),(0x236047a783f7f70d1b6,31,45),(0x2865468f5f81fbf6c44,31,55),(0x4cf15cfe77afc39cc,32,32),(0x13e281e343fa635576a,32,53),(0x9ec3eeb36fa2ab8256,32,55),(0x2d750c8d91d58472d8,33,33),(0x38e5b33e0244427137a,33,45),(0x223a725d9e1f4cf8e40,33,48),(0x476b0d6e4f1943ca5e2,33,53),(0x18e7be075ef6f07a0ec,33,56),(0x3e984a7feb248b1cd54,33,58),(0x31938c6ee5eacb69d,38,53),(0x59099dbf8a625ca49d,38,56),(0x15e3c0693e15aa7082,38,57),(0x99bfa005713ec1ee5f,38,58),(0x2ed8f9013ab83a55b7,39,47),(0x2ba98e133d282053f1,39,51),(0x2326063744eb3d150b,40,51),(0x4271ae37ce4aa31481,40,54),(0x771d7e83eca0713e4,41,51),(0x14564fcb8db201fe292,44,52),(0x2d0828ab0a042b7bcef,44,55),(0x11421e1b829a8d98d82,44,56),(0x238e0dbf4bb14e530ec,45,46),(0x1262b0073bb8f02fa60,45,55),(0x1d8cae70f3f362ee2b,46,46),(0x132223216c601dfcedc,47,47),(0x8dcaff0db6a7115ed1,49,53),(0x1715f8e8ac09f7e081a,51,52),(0x70bcd9a96a88392706,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18175

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18175 : AffineWireTree.Solves t18175 goal := N18175.conclusion
theorem solve18174 : AffineWireTree.Solves t18174 goal := N18174.conclusion
theorem solve18173 : AffineWireTree.Solves t18173 goal := AffineWireTree.combine t18173 l18173 goal solve18174 solve18175
theorem solve18172 : AffineWireTree.Solves t18172 goal := N18172.conclusion
theorem solve18171 : AffineWireTree.Solves t18171 goal := AffineWireTree.combine t18171 l18171 goal solve18172 solve18173
theorem solve18170 : AffineWireTree.Solves t18170 goal := N18170.conclusion
theorem solve18169 : AffineWireTree.Solves t18169 goal := N18169.conclusion
theorem solve18168 : AffineWireTree.Solves t18168 goal := AffineWireTree.combine t18168 l18168 goal solve18169 solve18170
theorem solve18167 : AffineWireTree.Solves t18167 goal := AffineWireTree.combine t18167 l18167 goal solve18168 solve18171
theorem solve18166 : AffineWireTree.Solves t18166 goal := N18166.conclusion
theorem solve18165 : AffineWireTree.Solves t18165 goal := N18165.conclusion
theorem solve18164 : AffineWireTree.Solves t18164 goal := AffineWireTree.combine t18164 l18164 goal solve18165 solve18166
theorem solve18163 : AffineWireTree.Solves t18163 goal := N18163.conclusion
theorem solve18162 : AffineWireTree.Solves t18162 goal := AffineWireTree.combine t18162 l18162 goal solve18163 solve18164
theorem solve18161 : AffineWireTree.Solves t18161 goal := N18161.conclusion
theorem solve18160 : AffineWireTree.Solves t18160 goal := N18160.conclusion
theorem solve18159 : AffineWireTree.Solves t18159 goal := AffineWireTree.combine t18159 l18159 goal solve18160 solve18161
theorem solve18158 : AffineWireTree.Solves t18158 goal := N18158.conclusion
theorem solve18157 : AffineWireTree.Solves t18157 goal := N18157.conclusion
theorem solve18156 : AffineWireTree.Solves t18156 goal := N18156.conclusion
theorem solve18155 : AffineWireTree.Solves t18155 goal := AffineWireTree.combine t18155 l18155 goal solve18156 solve18157
theorem solve18154 : AffineWireTree.Solves t18154 goal := AffineWireTree.combine t18154 l18154 goal solve18155 solve18158
theorem solve18153 : AffineWireTree.Solves t18153 goal := AffineWireTree.combine t18153 l18153 goal solve18154 solve18159
theorem solve18152 : AffineWireTree.Solves t18152 goal := AffineWireTree.combine t18152 l18152 goal solve18153 solve18162
theorem solve18151 : AffineWireTree.Solves t18151 goal := N18151.conclusion
theorem solve18150 : AffineWireTree.Solves t18150 goal := N18150.conclusion
theorem solve18149 : AffineWireTree.Solves t18149 goal := N18149.conclusion
theorem solve18148 : AffineWireTree.Solves t18148 goal := AffineWireTree.combine t18148 l18148 goal solve18149 solve18150
theorem solve18147 : AffineWireTree.Solves t18147 goal := AffineWireTree.combine t18147 l18147 goal solve18148 solve18151
theorem solve18146 : AffineWireTree.Solves t18146 goal := N18146.conclusion
theorem solve18145 : AffineWireTree.Solves t18145 goal := N18145.conclusion
theorem solve18144 : AffineWireTree.Solves t18144 goal := AffineWireTree.combine t18144 l18144 goal solve18145 solve18146
theorem solve18143 : AffineWireTree.Solves t18143 goal := N18143.conclusion
theorem solve18142 : AffineWireTree.Solves t18142 goal := AffineWireTree.combine t18142 l18142 goal solve18143 solve18144
theorem solve18141 : AffineWireTree.Solves t18141 goal := N18141.conclusion
theorem solve18140 : AffineWireTree.Solves t18140 goal := N18140.conclusion
theorem solve18139 : AffineWireTree.Solves t18139 goal := AffineWireTree.combine t18139 l18139 goal solve18140 solve18141
theorem solve18138 : AffineWireTree.Solves t18138 goal := AffineWireTree.combine t18138 l18138 goal solve18139 solve18142
theorem solve18137 : AffineWireTree.Solves t18137 goal := AffineWireTree.combine t18137 l18137 goal solve18138 solve18147
theorem solve18136 : AffineWireTree.Solves t18136 goal := N18136.conclusion
theorem solve18135 : AffineWireTree.Solves t18135 goal := AffineWireTree.combine t18135 l18135 goal solve18136 solve18137
theorem solve18134 : AffineWireTree.Solves t18134 goal := AffineWireTree.combine t18134 l18134 goal solve18135 solve18152
theorem solve18133 : AffineWireTree.Solves t18133 goal := N18133.conclusion
theorem solve18132 : AffineWireTree.Solves t18132 goal := AffineWireTree.combine t18132 l18132 goal solve18133 solve18134
theorem solve18131 : AffineWireTree.Solves t18131 goal := AffineWireTree.combine t18131 l18131 goal solve18132 solve18167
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
    have v17977 : Valid t17977 x := by
      refine push_valid 38 t17653 ⟨negLinear l17653, true⟩ x v17653 ?_
      change 0 < evalLinear (negLinear l17653) x
      rw [evalLinear_neg, e17653]
      exact neg_pos.mpr (hneg 1671 (by decide))
    have e17977 : evalLinear l17977 x = signedMass w 3398 := eval_mask w 3398 l17977 (by decide +kernel)
    have v18131 : Valid t18131 x := by
      refine push_valid 38 t17977 ⟨negLinear l17977, true⟩ x v17977 ?_
      change 0 < evalLinear (negLinear l17977) x
      rw [evalLinear_neg, e17977]
      exact neg_pos.mpr (hneg 3398 (by decide))
    exact solve18131 x (fun j => hw.nonneg _) (weights_mass w hw) v18131
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := W113Vega13.PhysicalCase.solution
