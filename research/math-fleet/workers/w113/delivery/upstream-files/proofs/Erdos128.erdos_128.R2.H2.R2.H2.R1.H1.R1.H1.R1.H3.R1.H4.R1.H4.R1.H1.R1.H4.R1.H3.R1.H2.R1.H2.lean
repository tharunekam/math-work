import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t3356 := AffineClosure.positive t3355 l3355
def l3356 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3596 := AffineClosure.negative t3356 l3356
def l3596 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3706 := AffineClosure.negative t3596 l3596
def l3706 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3798 := AffineClosure.negative t3706 l3706
def l3798 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t4116 := AffineClosure.negative t3798 l3798
def l4116 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t4117 := AffineClosure.positive t4116 l4116
def l4117 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4263 := AffineClosure.negative t4117 l4117
def l4263 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,-1]
def t4387 := AffineClosure.negative t4263 l4263
def l4387 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,1,-1]
def t4388 := AffineClosure.positive t4387 l4387
def l4388 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4389 := AffineClosure.positive t4388 l4388
def l4389 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4390 := AffineClosure.positive t4389 l4389
def l4390 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t4391 := AffineClosure.positive t4390 l4390
def t4392 := AffineClosure.negative t4390 l4390
def t4393 := AffineClosure.negative t4389 l4389
def l4393 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4394 := AffineClosure.positive t4393 l4393
def t4395 := AffineClosure.negative t4393 l4393
def t4396 := AffineClosure.negative t4388 l4388
def l4396 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4397 := AffineClosure.positive t4396 l4396
def l4397 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t4398 := AffineClosure.positive t4397 l4397
def t4399 := AffineClosure.negative t4397 l4397
def l4399 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4400 := AffineClosure.positive t4399 l4399
def t4401 := AffineClosure.negative t4399 l4399
def l4401 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t4402 := AffineClosure.positive t4401 l4401
def t4403 := AffineClosure.negative t4401 l4401
def t4404 := AffineClosure.negative t4396 l4396
def l4404 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t4405 := AffineClosure.positive t4404 l4404
def t4406 := AffineClosure.negative t4404 l4404
def l4406 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t4407 := AffineClosure.positive t4406 l4406
def l4407 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t4408 := AffineClosure.positive t4407 l4407
def t4409 := AffineClosure.negative t4407 l4407
def l4409 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4410 := AffineClosure.positive t4409 l4409
def t4411 := AffineClosure.negative t4409 l4409
def l4411 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4412 := AffineClosure.positive t4411 l4411
def t4413 := AffineClosure.negative t4411 l4411
def t4414 := AffineClosure.negative t4406 l4406
def l4414 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4415 := AffineClosure.positive t4414 l4414
def l4415 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4416 := AffineClosure.positive t4415 l4415
def t4417 := AffineClosure.negative t4415 l4415
def l4417 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t4418 := AffineClosure.positive t4417 l4417
def t4419 := AffineClosure.negative t4417 l4417
def t4420 := AffineClosure.negative t4414 l4414
def l4420 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4421 := AffineClosure.positive t4420 l4420
def t4422 := AffineClosure.negative t4420 l4420
def l4422 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4423 := AffineClosure.positive t4422 l4422
def t4424 := AffineClosure.negative t4422 l4422
def t4425 := AffineClosure.negative t4387 l4387
def l4425 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4426 := AffineClosure.positive t4425 l4425
def t4427 := AffineClosure.negative t4425 l4425
def l4427 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4428 := AffineClosure.positive t4427 l4427
def t4429 := AffineClosure.negative t4427 l4427
end W113Vega13.C08

namespace W113Vega13.C08.N4391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,10405,0x200101111000,[.raw 2 0x3fdd57f 10 0x1380201330132013006]⟩,⟨2,0x50aaf,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133013206013002]⟩,⟨2,85300,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,43375,0x1101021010001,[.raw 2 0x177ddfd 23 0x5390538053605350a34053302190218060e0f13012702]⟩,⟨2,0x39be5,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,71523,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,88380,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩,⟨2,53150,0x100101211000,[.raw 2 0x37ddd7f 32 0x13802193a4b3764330b2b042a02291e1d1419781650151e144610280e04bf1b]⟩,⟨2,7401,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1330132013006013802]⟩,⟨2,73533,0x1011010200111,[.raw 2 0x1d77fd5 32 0x193a4b3764330b2b042a02291e1d1419781650151e144610280e04bf1b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4391.length) := [(1157,0,0),(2460,0,1),(3326,0,2),(2594,0,3),(2164,0,4),(2727,0,5),(2130,0,6),(1670,0,7),(3024,0,8),(1703,0,9),(2191,0,10),(2258,0,11),(2676,0,12),(990,1,1),(2460,1,2),(1466,1,3),(2806,1,4),(2173,1,5),(2384,1,6),(1682,1,7),(2439,1,8),(2736,1,9),(2708,1,10),(2214,1,11),(2160,1,12),(0x1825e9,1,20),(0x1d327,1,29),(0x140d6e,1,48),(0x3c8289,1,51),(0xe3d3f,1,52),(0xa5714,1,53),(0xb2e68,1,54),(51477,1,55),(2294,2,2),(2446,2,3),(1832,2,4),(2565,2,5),(2195,2,6),(870,2,7),(2694,2,8),(699,2,9),(2685,2,10),(2430,2,11),(3274,2,12),(0x110147,2,36),(2244,3,3),(2296,3,4),(3461,3,5),(1179,3,6),(3084,3,7),(2111,3,8),(1304,3,9),(1507,3,10),(1170,3,11),(2866,3,12),(0xd7ee6,3,36),(0x61fce,3,53),(0xf445a,3,56),(1121,4,4),(2029,4,5),(2624,4,6),(2658,4,7),(2283,4,8),(2844,4,9),(2513,4,10),(2490,4,11),(1894,4,12),(1443,5,5),(2103,5,6),(2747,5,7),(1686,5,8),(1610,5,9),(1608,5,10),(2317,5,11),(2990,5,12),(1290,6,6),(2142,6,7),(2205,6,8),(2721,6,9),(2597,6,10),(2874,6,11),(2040,6,12),(0x108373,6,29),(0x1b16f4,6,51),(0xc0a95,6,52),(0x277d66,6,54),(0x2cb9f3,6,57),(1904,7,7),(1969,7,8),(3027,7,9),(1331,7,10),(1906,7,11),(2216,7,12),(1187,8,8),(1876,8,9),(3362,8,10),(2361,8,11),(2628,8,12),(1713,9,9),(2847,9,10),(3162,9,11),(1361,9,12),(1650,10,10),(2337,10,11),(2193,10,12),(1150,11,11),(1802,11,12),(1067,12,12),(0x22f409,12,35),(0x477fa,12,43),(0x189a00,12,53),(0x202c93,12,56),(0x36c76,14,57),(15226,20,43),(30367,22,43),(74846,25,33),(95104,25,51),(0x47578,25,52),(0x19a51,25,58),(49377,29,43),(0xef64b,29,57),(0x31535,29,58),(0x570da,32,35),(0x5f3d5,32,36),(7164,32,57),(0x36733,33,34),(0x764a3,33,35),(0x61c73,33,48),(0xbc0cb,34,58),(0x6d47b3,35,36),(0x2fe9b3,35,51),(85968,35,52),(0x2c6ef7,35,53),(0x21b087,35,58),(0x28ea24,36,39),(0x3ef9b,36,50),(0x19841f,36,51),(0xe1c15,36,55),(0x4e8093,36,57),(0x23dbe,39,39),(17073,42,58),(2302,43,46),(36465,43,51),(68928,43,52),(63758,43,53),(0x191ce,43,54),(57194,43,55),(0xd5bf4,48,58),(0x74a77,49,56),(0x27c2d,50,53),(27734,50,56),(0x339d0,51,51),(0x147977,51,53),(0x15f7fc,51,57),(0x10eb5f,52,56),(0x5b588,52,57),(0x797e6,53,54),(0xae01c,53,58),(0x48d11,54,58),(0x123f13,56,57),(80281,57,57),(0x24aa48,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(537,![17,0,40,26,-9,27,-10,-26,-20,-38,-20,14,35]),(145,![3,4,-12,39,7,-12,-26,-16,13,2,40,-17,14]),(240,![16,-3,-4,5,-3,-16,26,-13,-10,40,-14,-9,35]),(83,![10,14,34,-38,-4,-19,14,-40,22,-3,30,8,-4]),(944,![29,26,-14,6,-19,-23,13,21,-40,-15,25,26,-5]),(0x360ad,![1,-1,3,3,-1,2,-2,0,2,-4,-1,-2,2]),(395,![13,-13,31,34,-10,15,-21,0,15,-40,-7,-22,24]),(196,![27,-40,-7,-20,23,3,-16,-4,-25,3,13,-23,-3]),(3010,![2,-2,2,22,5,6,-17,-3,-18,-22,-7,21,40]),(183,![2,8,17,37,3,2,-40,-17,36,-20,30,-30,-13])]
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
theorem conclusion : AffineWireTree.Solves t4391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4391

namespace W113Vega13.C08.N4392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9d213f6b7dbf60f6b6,0x1101021010001,[.raw 2 0x177ddfd 23 0x5390538053605350a34053302190218060e0f13012702]⟩,⟨2,0x3daadaa221d90b05c38,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x34cff03bef7f04f3a9a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133013206013002]⟩,⟨2,0x688c88692ae39087f20,0x110201010001,[.raw 2 0x35fddfd 33 0x283a0a3923340a33052d012b0f270a240a20101d02184606641901360133012706]⟩,⟨2,0x138de990e0316e5995c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1cfa539199e1970817e,0x200101111000,[.raw 2 0x3fdd57f 10 0x1380201330132013006]⟩,⟨2,0xab2ca6f817109871fc,0x110011021011,[.raw 2 0x35f5f75 12 0x13402060203020108013302]⟩,⟨2,0x294cf88eb23c6377c0,0x112011001011,[.raw 2 0x35f5f75 8 0x130020304013302]⟩,⟨2,0x207cd044f5a6b963148,0x110021010001,[.raw 2 0x35fddfd 12 0x13402060401360133012706]⟩,⟨2,0x92db7d2db5ebcad784,0x1101001210001,[.raw 2 0x177ddfd 29 0x143a0f370f360a33052f0a2e012b282306190213021208113219012702]⟩,⟨2,0x16399dbc11b79afd7c,0x10210101110,[.raw 2 0x3df7757 30 0x12702463a2d392d3641332d2d012b0a1d14180a130a110a0e120d01b919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4392.length) := [(0xf64854fcf49c7bbfa5c,1,17),(0x1c64bb62e879563f0,1,19),(0x2093e90456b77cb5e4c,1,29),(0x2035c0625f340b83920,1,30),(0xaa3c3afe561d0c8d0,1,43),(0x4a13d5024a0f02bc850,1,56),(0xc291fd99c8af002df14,6,14),(0x10179aee8283cd9c156,6,42),(0xf3d8c529905ba70eed0,12,26),(0x3aa5ac28d8ca134172e,12,50),(0x933072f3d6a11135f8,13,25),(0xd4bd30997604c238f4c,13,35),(0x1525b62e1affed3990,13,54),(0x3d4589ea28057e1c6e0,13,56),(0xd801fb13561e2476ff8,13,57),(0x10acdcdb0edba0969d8,14,14),(0x2c29222bde24bf3b2a8,14,58),(0xb5d5b26bc0d0cf89c0,16,32),(0x62594eb4ae3d88c6eac,16,35),(0x386390f26fad45ee9a4,16,56),(0x1e98ef67f133c9d1ee,19,43),(0xfeeb00e7d6b6b90388,21,58),(0x5ba09796796493386e4,22,32),(0x168fcc702040d174d0,22,43),(0xbae1a71a8566befee8,22,49),(0x35bab5be29c6f912360,22,53),(0x41577de49357b5e77a2,22,58),(0x37b560670c378b8ac4,24,24),(0xad9816e04a96a4585d0,24,56),(0xe2ea33683fe4b36f4,25,25),(0x68ac2d17d66a91a499e,25,46),(0x4f9faf27dfb1e8d0d96,25,52),(0x7fbedd00a3dd49270c4,25,56),(0x52d511dafca17a6210,26,43),(0x2bb2a1951e38c25f1bc,26,51),(0x77a49cddaf9b0ce8380,26,53),(0x2dc917a24f4c3d0718c,29,39),(0x56cf119ff14f9f6d9e,29,52),(0x78f748886a2c2b06894,29,57),(0x2abbe21e5d25c8d3c70,32,34),(0x1717cb9458934336d3c4,32,35),(0x71877196da885d0d4a,32,39),(0x700622e545a5054eee,32,42),(0x110bd5743e38310f414c,32,51),(0x629ebca7f8244d4306a,32,54),(0x21fe5c24a9419a94d48e,32,57),(0x9f94dca8116babd1114,32,58),(0x2cba1f5b4e30c38b904,33,35),(0xaa42a353e73fff7cd2,33,51),(0x139f8cd5f7a3aedce6a,33,55),(0x82cf43b8ce7b131afb2,33,56),(0x60d34d1d7751b41f10,33,57),(0x1a363e97bb35cafaa28,35,43),(0x8958bd0b5216bf67aac,35,47),(0xe6563bc91bc0dd5d772,35,49),(0x78b86978104cb01ad40,35,50),(0xa475e08d43758dce62,38,57),(0x12ee897ea5c1e0d8a3aa,39,39),(0x32f753b4b524ddfe08f,39,55),(0xabe3b40c36f7dc4c58,39,56),(0xc61324022ff5b73bbcd,39,57),(0x13478f23ed12dbedaa,42,43),(0x294efca6476c6f690d,42,53),(0x3cddb37c8914735c0,43,43),(0x7a906557b8b823a927,43,50),(0x47800f89157400c334,43,51),(0x9fe9638139c65aba31,43,54),(0x2374251abe2742223ea,43,57),(0x51dbfd9752dc212789,43,58),(0x1cbc09bf6cd0e3df08fa,46,48),(0x28ffdf19e3aa8b3afb7,46,58),(0x7232f89422ccd3d790c,47,47),(0xfa8a3de550c3ef78422,48,52),(0x12d5466c2c2afa47dfb0,50,50),(0x1888813fcd7633cc276,50,51),(0x6bcf68a05f0233d552e,50,53),(0x33a7ce4983e40aa308d,51,53),(0x4944d9972f0fdaf2f7c,51,54),(0x6259a3638d4e793868b,52,57),(0x350d7e6be2301dac9c,53,54),(0x28fa3037e8d86c99bed,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4392

namespace W113Vega13.C08.N4394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29ef8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133013206013002]⟩,⟨2,58565,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x4d58d,0x110201010001,[.raw 2 0x35fddfd 14 0x13a013501340601360133012706]⟩,⟨2,0x201b3,0x200101111000,[.raw 2 0x3fdd57f 37 0x13802643a0196390196370293367d3402ac3302de32062b012a461d0a1b32143c0e04f11b]⟩,⟨2,75284,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,439,0x120101010001,[.raw 2 0x37dddfd 12 0x13a01350134060139020304]⟩,⟨2,13699,0x100101211000,[.raw 2 0x37ddd7f 24 0x1380203c239122b172a052905263221321a01e616088111]⟩,⟨2,7155,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x1be4c,0x110210000111,[.raw 2 0x35f7fd5 14 0x13a01360134013301270a013502]⟩,⟨2,0x18c00,0x1001210111000,[.raw 2 0x1f7757f 14 0x13601350134013301270a013a02]⟩,⟨2,9143,0x1211010000111,[.raw 2 0x1d77fd5 37 0x643a0196390196370293367d3402ac3302de32062b012a461d0a1b32143c0e04f11b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4394.length) := [(20573,0,0),(39909,0,1),(38741,0,2),(40168,0,3),(40111,0,4),(39097,0,5),(39976,0,6),(39834,0,7),(38757,0,8),(39207,0,9),(39537,0,10),(39877,0,11),(39375,0,12),(20033,1,1),(39252,1,2),(40315,1,3),(39168,1,4),(39398,1,5),(40207,1,6),(40077,1,7),(39364,1,8),(39578,1,9),(39552,1,10),(40210,1,11),(39736,1,12),(0xd4208,1,34),(0x32a7af,1,39),(24564,1,45),(0x5030ec,1,51),(0x45161c,1,54),(0x9fc0d,1,55),(20179,2,2),(38915,2,3),(39858,2,4),(40142,2,5),(39189,2,6),(39313,2,7),(40386,2,8),(40048,2,9),(39896,2,10),(39112,2,11),(39660,2,12),(20296,3,3),(38877,3,4),(39389,3,5),(40418,3,6),(40098,3,7),(39121,3,8),(39527,3,9),(39835,3,10),(40365,3,11),(39621,3,12),(0x2b9482,3,36),(0x267c7,3,47),(0x6a7f5,3,49),(0xa67ac,3,50),(0x3523d5,3,51),(0x2ce32c,3,54),(0x15f28d,3,57),(20421,4,4),(39624,4,5),(39051,4,6),(39413,4,7),(39684,4,8),(39546,4,9),(39388,4,10),(39016,4,11),(39430,4,12),(20096,5,5),(39295,5,6),(39135,5,7),(40111,5,8),(39745,5,9),(40086,5,10),(39314,5,11),(39861,5,12),(20154,6,6),(40204,6,7),(39271,6,8),(39581,6,9),(39501,6,10),(40383,6,11),(39733,6,12),(0x28846,6,45),(59631,6,58),(20241,7,7),(39399,7,8),(39749,7,9),(39025,7,10),(40267,7,11),(39589,7,12),(20140,8,8),(39959,8,9),(39800,8,10),(39348,8,11),(39885,8,12),(19913,9,9),(39496,9,10),(39684,9,11),(39880,9,12),(20145,10,10),(39602,10,11),(40018,10,12),(20136,11,11),(39526,11,12),(19752,12,12),(0x1802df,12,35),(82211,12,43),(0x1afff,13,54),(50510,15,56),(0x29c38,17,56),(11722,18,43),(464,19,43),(66916,22,32),(23444,22,33),(10385,22,43),(0x446dc,22,52),(99677,23,56),(0x1c61c,24,51),(0x45790,24,53),(69138,24,54),(11542,24,56),(4302,25,43),(0x59dac,26,56),(44158,28,56),(13372,29,43),(0x582cf,29,56),(0x1172fe,32,34),(0xd7614,32,36),(0x23c54,32,58),(0x225fc,33,34),(0xa7f0d,33,54),(0x31b18,33,56),(0x455ef,33,58),(0xadfaf,34,52),(0x17c8db,35,36),(35620,35,43),(0x1e455,35,47),(0x115387,35,50),(0x2a7f3,35,52),(0x1f1aba,35,53),(13706,39,39),(0x7c0bb,39,50),(0xfb9ea,39,52),(35225,39,58),(344,41,43),(360,43,43),(18121,43,46),(8737,43,47),(65361,43,52),(33469,43,58),(0x805b7,45,52),(0x3502e,46,54),(0x632b1,46,58),(0x4beda,49,49),(0x1167db,50,53),(0xe6527,51,52),(0x1618e1,51,53),(0x1f72d,51,56),(0x158ac2,51,57),(0x2bfff4,52,54),(0x3ee73,52,58),(0x11974c,53,54),(0x1261de,53,56),(0x1e8bf6,54,57),(0x199ee,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(830,![15,0,-8,16,-12,17,-2,-34,-7,-14,40,-4,8]),(2516,![3,-7,21,10,1,-1,-11,-6,-7,-19,-21,18,40]),(12636,![1,-3,0,-2,-2,0,4,2,1,-3,0,-2,1]),(0x2263c,![0,2,0,0,0,2,-3,2,0,-4,0,-1,-1]),(31,![35,28,-38,40,-22,-25,34,29,-32,-10,-10,33,-5])]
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
theorem conclusion : AffineWireTree.Solves t4394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4394

namespace W113Vega13.C08.N4395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x196a1b4ea8905a9c4b6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x7913363fabf8fda4ab6,0x200101111000,[.raw 2 0x3fdd57f 10 0x1380201390132012d06]⟩,⟨2,0x40398c52e537c2172fe,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133013206013002]⟩,⟨2,0x241315a2a469999e0a2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x24248bfb2064987528c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1f7fdac684dc79e1576,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x4a858afd5d6e649092e,0x110101020011,[.raw 2 0x35ddff5 10 0x12e022404013a020204]⟩,⟨2,0x1e03893254bd9a2ce5a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020206013002]⟩,⟨2,0x74144b45a6fd8cce32a,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020139020304]⟩,⟨2,0x7bd6a8124ce4ac36e08,0x100101211000,[.raw 2 0x37ddd7f 24 0x1380203c239122b172a052905263221321a01e616088111]⟩,⟨2,0x22fe1018b89d712f7e0,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c239122b172a052905263221321a01e616088111013802]⟩,⟨2,0x4f782dfcf32cf4e504,0x1210010001111,[.raw 2 0x1df7f55 10 0x1320201390138012d06]⟩,⟨2,0xe7a47fa802e2c6c34a,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013902]⟩,⟨2,0x9971c65d7cdb544e42c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13a020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x5c5eb6deb73a978a7b2,0x1001010121000,[.raw 2 0x1f7777f 27 0x13a020f33012b142408210420061e061d021902100a0e0a012817]⟩,⟨2,0x22b82a3d71f8ac46498,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1390132012d06013802]⟩,⟨2,0x4e48e3ad517ae48c900,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x2231566bf20d63ec734,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x12f272bcc84485716a8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x4c398110b11f9dd59a,0x1012010100110,[.raw 2 0x1df77d7 8 0x13902012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4395.length) := [(0xe2c52a5a8eaa0b4940,1,21),(0x7db43614161febf4d4c,1,22),(0xb0f9178837bd2e0f9e8,3,16),(0x1379739fd50fb3407c,13,43),(0x2397511c0b260bb14d6,13,54),(0x7017227407c29345df0,14,14),(0x6a21414cb7098fd3cc,14,29),(0x15ede43079e1290d060,14,33),(0xf18047fa3b167af84c8,14,53),(0x90d46199465d42d7c6c,14,54),(0x1247d60067afecb84dc,16,22),(0x7d7a4ad4f5405e15828,16,33),(0x410428ea039ab6f6c78,16,39),(0x842890fdb5fb50a5ac,16,43),(0x129dc6739c0dc8d9088,16,49),(0x7f7ad0bfc896e563b12,16,50),(0x11dddfe249afe53a0896,16,53),(0xfbb2707eb475cb82ee0,16,56),(0x27f09bc431bb9d865f8,16,58),(0x8f49fc940f051466cc,17,43),(0x1d471d714c68105b8b84,17,47),(0x9e605e1f200542de880,17,51),(0xe7c8a2431647d9e6c8,17,53),(0x530e67bdb90de11cb2,18,43),(0x11abe57821864b309cb6,18,56),(0x374d51a99d37182fcd0,19,33),(0xc48a22cbc12a5538da,19,53),(0xc793f11de03b0ca11c,19,56),(0x35c1ce7c93c74d63f70,20,21),(0xacbaf95b52ad3ded220,20,57),(0x12bc6cbfe9b71d131c8,21,29),(0xa0fc3ac7a32947f416,21,51),(0xc8cde563c5b052f908,22,25),(0xda15d533181f77356a4,22,36),(0x2e0eee9b5fd9670f746,22,43),(0xe889d2069e39cb1be9c,22,57),(0x80a1f15ba5ebb89fd8,23,51),(0x29bc4be3b9d67e6364a,24,51),(0xe40a2f96253fb081be,25,51),(0x25e5d2c7817a0004140,25,58),(0x13c7b019511568e2415e,26,58),(0x169796ee0e6eb143d274,28,36),(0x1163b9be309dc2155a4,29,32),(0x24d2468c32b2e5ce56,29,43),(0x160de791d2f5c35a7246,29,46),(0x74945f2a85a99688678,30,56),(0x192e04e2b6efdd105c,31,42),(0x9806a883bffd5f70d40,31,52),(0x55ac9e90ac354c43594,31,55),(0xb9f8b7b41b1d30fec4,32,33),(0x4b2e18760ee1a0b840,33,33),(0xccd5725eaff22226,33,42),(0x2aee9af09505f2bdfd8,33,46),(0x42a31c2d1a4a45725a0,33,47),(0x7e9c902aaad0f1bb1c8,33,50),(0x3182183f022732ad50,36,42),(0xa9bcebc0a2c788569,38,43),(0x4b83f7a8cc5ea6422c5,39,39),(0x5d48d76caa6cb2dcba,40,56),(0x1cdd92206a5afa41629,40,58),(0x236a9d27b45a20e04d,41,54),(0x81afbdb2abe0b64373,41,58),(0x359e153bcab02c66c94,43,46),(0x3a5af20c650550f0def,43,47),(0x4c3b17e58674eaa3c4,43,50),(0x16c35bc37a7696a3072,43,53),(0x19ad27b74b23b5233ce,43,58),(0x294c1a019d964b2612f8,45,45),(0x1eaef5e5bfd78efe94cf,50,50),(0x5ef76cdfef765c51305,53,55)]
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
theorem conclusion : AffineWireTree.Solves t4395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4395

namespace W113Vega13.C08.N4398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x36e1be4fd6a141a7ff0,0x1001010121100,[.raw 2 0x1f7775f 12 0x13a0203020206012e022404]⟩,⟨2,0xf7d5be5db89b5e7c6e0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013102]⟩,⟨2,0x273421da0dab18a1496,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x4b693599efdc305fc96,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0xea7bab0f3808f0a1444,0x101201010001,[.raw 2 0x377ddfd 10 0x12d020138012f012706]⟩,⟨2,0x557f641651cc71db8d8,0x1101001210001,[.raw 2 0x177ddfd 12 0x138012f012d022308012702]⟩,⟨2,0xc90a46215804a4456e6,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,0x164e2a066317dd79cd8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x1651cd7f30af9d493e0a,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x192551d3febe8d2b4f4,0x110101020011,[.raw 2 0x35ddff5 12 0x12e022404013a0203020206]⟩,⟨2,0x179d10b609001599de2,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13802012f02]⟩,⟨2,0x570d9efd26337c9edc8,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013802]⟩,⟨2,0xa77369d6075de69d598,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x796802265496fda5c42,0x1001010120000,[.raw 2 0x1f777ff 29 0x13a021936032a04290128052602a8210a1e321a0a160a140a1204ce17]⟩,⟨2,0x7632622e8485c6cf06c,0x1001010121000,[.raw 2 0x1f7777f 29 0x13a0203040f33012b142408210420061e061d021902100a0e0a012817]⟩,⟨2,0x1a8dcd342efa84325788,0x1001020110000,[.raw 2 0x1f7f5ff 27 0x13a021936032a022902280326322101a01f0a1e281a0a1403a915]⟩,⟨2,0x8ff78d62b595b0d66be,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13a0203040b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x490a66cf1fbb28ac8,0x11210000111,[.raw 2 0x3d77fd5 10 0x138012d012706012f02]⟩,⟨2,0x5b85973aded18d58066,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x3de00d7dfa2b6e9aa46,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩,⟨2,0x13ac4079763bab18476,0x1010210101110,[.raw 2 0x1df7757 10 0x138012f012706012d02]⟩,⟨2,0xc930d760e5553e390c,0x1010010100112,[.raw 2 0x1df77d7 12 0x1380224022306012d020304]⟩,⟨2,0x32747e03a1c82360f08,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1380224022306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4398.length) := [(0x14dbdfbdb174122ecfa,3,40),(0x61d6b32f8acec345f49c,6,55),(0x2ff8f6686c313c059f54,13,35),(0xddd785b16e828cf4d48,14,32),(0xd77c6444aaa035e20c2,14,53),(0x2d76c3dedd40a51534c0,14,57),(0x59b75bad3e6d5df84a8,14,58),(0xf8fd8ff9f8157ff4d40,16,36),(0x2f9979cceb9144a25d02,16,39),(0x52910c59e98edf05b576,16,47),(0x6d80777fd073fc05ec6,17,53),(0x328215e11f1f11f4c658,17,57),(0xdaf0caab6d82a1e62a,18,43),(0x11cad37f8edd9fc6975c,18,54),(0x65bfae8ae97306622318,20,35),(0x55cd77f884e6bb2d4e6,21,46),(0x1391570982295a4130ec,21,57),(0x1e6aa296bca7e62b44ba,21,58),(0x13279cc884ef0be536a6,22,39),(0x7e035c943e9461fdb78,22,43),(0x1c28a8e25e20d33aadfa,22,53),(0x2ed18c380f632b2b492e,22,58),(0x34ff9445d962729c038,24,35),(0x44a10873e3bcac2ae988,24,53),(0x381185ed46c0f420db46,24,58),(0x238969fa11d886c0dff6,25,45),(0x24cd9a90fc185a87384,25,58),(0x1732f11e17c4c4b60ff4,26,35),(0x38dd513a9944fa71927c,27,35),(0x4b0a202c11dd2684b0,28,36),(0xa09ce70902d9f7faa08,29,29),(0x4fed789bfbabe8bce2c4,29,35),(0x215c36b005571655bce,29,43),(0x4bb13409030333c0832a,29,53),(0x4fa0dd85a323f8d34614,31,35),(0x34de4436020234b6c8,31,42),(0x631ed63fb29e992501fc,31,45),(0x3348b40f83b148a968e,31,55),(0x44348daf4673bbcf7d0,32,33),(0x37bc76a3fffe5d56aa44,32,51),(0x1c9863be9524b6ab512a,33,49),(0x84f461740cd03a03848,33,50),(0x24ed823df63df32e0870,36,44),(0x41ac703bbc2f310c632,38,58),(0x4ab02ecaca93860b80,40,45),(0xcf7bd5ea1151a0b6d,40,54),(0x562958f652f2b6b900b,42,53),(0x16cae81b7f237275bc1,42,54),(0x133bee1f8d432ff2d756,43,47),(0x12184c55a571dff443a,43,50),(0x57f3883524f97cf6808,43,51),(0x711ac82337db80341ce,43,52),(0xb85f6197d0356ba32da,43,53),(0x98fbee4cb0a5acaf267,43,55),(0xaec887ba887166d7fb8,43,57),(0xdd90120bed536f4550f6,44,47),(0x415c4e4c69e950f8f85,44,52),(0x41f235ba489a026d9378,45,45),(0x188f4572945349fc0a18,45,47),(0x49ae4cf7cf1a582d10a3,45,48),(0x139d908bfd0385d6781c,45,53),(0x601bd0b250a3fdc38b10,47,54),(0x11354b31770059be56fc,48,48),(0x30eb5997c56761a2fa4e,50,50),(0xdf47507aa6240d42765,51,53),(0xe5623656fe94bffd773,51,57),(0xb138e0062212aaa7e784,56,56),(0x1fe4ebf09868bac91ef8,57,57),(0xe68626e7368c85e1b22,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4398

namespace W113Vega13.C08.N4400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb8aa2c93fb60633f416,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0xbb6484a074736ea152c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x721a18c7e15096a55c0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x42437632c02396aef12,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013102]⟩,⟨2,0x2b37940593b005d1430,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x4e02f90031926d35cac,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x8ce6f7baf7992017b10,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x60e67fc42d6443bf3c8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x6982c794373bc9b7dc,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013802]⟩,⟨2,0x10fd93bf608434fef54,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013902]⟩,⟨2,0xda9f3401006c43f3854,0x1001010110002,[.raw 2 0x1f775ff 8 0x13b022204013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4400.length) := [(0x436d09a9e078bdb0c50,3,58),(0x9ba83d6069067cf0e60,6,46),(0x24cddf751c16ecabb290,13,35),(0x191491a592bbd0fdc40a,17,57),(0x216881528e696dfbe218,17,59),(0x1a41128476e1f429988,18,43),(0x25814c16da8924c60638,20,35),(0xc4687609b8209779668,20,36),(0x748f395ce687400fddc,20,47),(0x2d60506e0ccf7ef6fee0,20,53),(0x1051779631197e22f370,22,53),(0x201f8c7180d7c07f7d98,22,59),(0x2f54e149990953fa2f68,24,35),(0x2e149ac44067c4b48ee0,24,36),(0x19c3987da17c1c5e9fe8,24,53),(0x249d1a58c884d0cbd2c8,24,58),(0x15740424512c1174078,25,29),(0x2a780eb16f1aa4fbb630,25,35),(0xf8bc439bc57122fc588,25,45),(0xc96d4300d76f6f779d0,26,35),(0xd9ad265c5d27c63ce38,27,59),(0xa15ae2db4f1ec66536c,28,57),(0x26fb93a92c7887e7af0,29,29),(0x1270a04f15ecda3dabb8,29,35),(0x6cec3e42919dc1446c,29,43),(0x14d5afea174c7e294288,29,53),(0x105b8f7e9e2c9a14fcb0,30,35),(0x2f619586294fca834538,30,45),(0x5bb7d966997c4452c58,32,32),(0x5f706136be09f48fd94,32,51),(0x11b9b250be96cb5b90c,32,55),(0xecd1144bf25972e7b8,32,57),(0x15fd5a0542e098c06754,33,57),(0x1f9bdd476e28bceb5dec,33,58),(0x44d37b068d8845995a08,34,47),(0x1665cb8f08e4bedf8b8,35,41),(0x3ebd5479ce9c8ed471a0,35,52),(0x175b739e23c52a44dd50,35,55),(0x793437c6a382bd98fe60,36,52),(0xa9dad94e2a4088601e,39,42),(0x7f5ac68ccd82f608c,40,43),(0x45406004aa2fa44a02,40,53),(0x70a316d4eb8cfc8326,41,53),(0x19345306af2750c1fa7,42,57),(0x29cef44cae9f86c9eb0,43,45),(0x7777066d7848ac4683c,43,47),(0x3b736ff09e5646b3b74,43,50),(0x125e49851196af362e0,43,51),(0x2e452a14be3ad1a1834,43,52),(0x91a9da94a8359ff337c,43,53),(0x8271d1f0d9d1c9f916,43,54),(0x5a5d8da78473baf2c8e,43,55),(0x82760d09e1a80f51eac,43,56),(0x601bfe64ebb7bf44542,43,57),(0x5c93e73c42253cf00c,44,58),(0x8e413e281bd7d716dae,45,45),(0x26ab5d177dddd062a2ec,45,47),(0x13f9b69c95448608a2f8,45,48),(0x3272d7ef3fc83276cf4a,45,53),(0x6b68f4e57cadfb22270,45,54),(0x4a105163b21bafb2458a,45,59),(0x28358558aa4f7a5b527a,46,58),(0x5400c83c45c968ddf52e,46,59),(0x736a087a697d708267ae,47,54),(0xc2cdd28ee2e930cffb4,47,55),(0x288395b79b0ccf6a8df6,48,48),(0x2a91b118434d604495aa,49,51),(0x5347722764e80d0f814,51,51),(0x132a89a17ae7a0cfb988,51,53),(0x3512a3228223eff29e8,51,56),(0x29a574a8d9a2b338f899,51,57),(0x2ca516e5bf6700654894,52,58),(0xf6c574d06b2f0f3902a,53,54),(0xaa8127c0b926d4399ea,53,55),(0x26fb0dae77bac2280852,53,56),(0x23384c9d3e5dd8f9fb0,54,54),(0xc5ff4d24496c6b0aac,55,59),(0x7b971fc8a6d61ec0cb8c,56,56),(0x11e946ceed5f1675e284,56,59),(0x128bbaa32c114787dd7e,57,58),(0xb6e11c92fdbd9aea496,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4400

namespace W113Vega13.C08.N4402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3cf1d,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,26454,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1390201370224020306]⟩,⟨2,0x262da,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x33a1c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,348,0x1021011001011,[.raw 2 0x1f75f75 23 0x13c02193b053719341e3314240a20021d0419040e2d13]⟩,⟨2,0x26aed,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,8819,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x204b1,0x120101111000,[.raw 2 0x37dd57f 27 0x53c0a3b14350f340530052f0a240a230620021e021d1e17013802]⟩,⟨2,3034,0x120100110100,[.raw 2 0x37df5df 23 0x193b053719341e3314240a20021d0419040e2d13013c02]⟩,⟨2,53135,0x1021011010001,[.raw 2 0x1f75dfd 12 0x13c01340133020608013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4402.length) := [(3307,0,0),(6019,0,1),(5314,0,2),(5697,0,3),(6122,0,4),(5802,0,5),(5621,0,6),(5520,0,7),(5798,0,8),(5802,0,9),(5435,0,10),(5391,0,11),(5764,0,12),(2811,1,1),(5337,1,2),(5808,1,3),(6209,1,4),(6017,1,5),(5536,1,6),(5741,1,7),(6103,1,8),(6007,1,9),(5406,1,10),(5236,1,11),(6139,1,12),(3448,2,2),(6279,2,3),(6150,2,4),(6079,2,5),(6491,2,6),(5446,2,7),(5470,2,8),(5953,2,9),(5759,2,10),(5589,2,11),(6348,2,12),(3079,3,3),(5813,3,4),(5492,3,5),(5460,3,6),(5693,3,7),(5579,3,8),(5640,3,9),(6252,3,10),(6280,3,11),(6153,3,12),(0x6a3be,3,35),(0x53518e,3,36),(13516,3,43),(0x118c2b,3,47),(0xd3cb0,3,53),(2833,4,4),(5523,4,5),(5819,4,6),(5660,4,7),(5538,4,8),(5561,4,9),(5979,4,10),(6095,4,11),(5754,4,12),(2694,5,5),(5913,5,6),(6140,5,7),(5573,5,8),(5441,5,9),(6458,5,10),(6738,5,11),(5038,5,12),(3536,6,6),(6023,6,7),(5247,6,8),(5587,6,9),(6198,6,10),(6526,6,11),(4433,6,12),(70719,6,35),(0x42ede5,6,45),(0x2faec0,6,52),(0x29cf5,6,55),(0x3a2b04,6,57),(0x10b952,6,59),(3058,7,7),(6145,7,8),(6079,7,9),(5597,7,10),(5549,7,11),(5738,7,12),(3088,8,8),(5846,8,9),(5968,8,10),(5812,8,11),(6101,8,12),(2831,9,9),(6267,9,10),(6149,9,11),(5647,9,12),(2696,10,10),(5278,10,11),(6193,10,12),(2806,11,11),(5617,11,12),(3728,12,12),(0x1b921,12,43),(26300,13,43),(0x446df,14,39),(0x1cb75,14,57),(15125,16,43),(56978,18,43),(10806,20,43),(0x21ed0,20,60),(0x25271,24,36),(12433,24,43),(82784,24,47),(51954,25,35),(0x27711,25,45),(14188,25,56),(18342,25,58),(15468,29,43),(44289,30,52),(0x7e677,32,35),(28298,32,44),(0x97912,32,45),(5260,32,47),(0x1fb2a,32,52),(0x1fe4a,32,54),(0x191eb9,35,39),(0xde7f9,35,52),(0xc32c0,35,53),(0x21b631,35,57),(0x3a8ad,36,39),(0x533b1,36,44),(0xa9494,36,46),(35793,36,52),(0xcfbac,36,55),(1214,38,43),(0x293e7,39,49),(0xe33ea,39,58),(23235,43,52),(2342,43,53),(34824,43,54),(12782,43,57),(0xaec7f,45,57),(66018,46,47),(43442,47,55),(0xc63d2,47,59),(0x65d64,48,57),(0xe4ae4,51,53),(0x37fb3,52,52),(0x10ecac,52,57),(0x1d204,52,59),(0x25a54,52,60),(0xd1b07,53,53),(0xc31a7,53,54),(0x40a9c,53,59),(0x919dd,53,60),(0x61d5c,54,57),(0x3a3cf,54,60),(0x10f7d8,55,60),(0x82a46,56,60),(0x31e0e,57,57),(0x8b3a4,57,58),(0x6b964,57,60),(0x3e41e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2926,![0,1,0,2,0,-1,-4,-2,1,0,1,-1,4]),(771,![5,7,1,22,-1,-10,-37,-16,6,1,6,-5,40]),(867,![3,3,-40,-5,-11,15,4,7,9,6,-4,8,-31]),(100,![9,6,33,-26,-5,0,40,-7,-8,-7,16,3,-38]),(1159,![8,-3,-5,-5,-6,-7,11,12,1,30,8,-40,5]),(1223,![6,-2,40,17,3,-16,-11,-11,2,7,-13,-7,25]),(781,![6,22,-27,-22,-13,-13,-40,19,32,4,-6,-24,29]),(5071,![1,2,2,-2,-1,-4,-2,1,-1,-3,3,4,-1]),(757,![12,21,23,-19,-12,-40,-18,12,-11,-25,35,37,-15])]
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
theorem conclusion : AffineWireTree.Solves t4402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4402

namespace W113Vega13.C08.N4403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe9ab2f42a309d8f2558,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x223400c0ede66302db28,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x9721a1fb13ad2f305e8,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13502013c01380130020308]⟩,⟨2,0x22e8435d6280471c8d8,0x1001201111000,[.raw 2 0x1f7d57f 40 0x1350206873c7d3b05bc3803c23603c234192d082b0d2a01fa2705bc2402841f01821d78140ac61b]⟩,⟨2,0x12c9eb170463f101a8c8,0x200100111100,[.raw 2 0x3fdf55f 10 0x13c0203040130020c04]⟩,⟨2,0x45e89cb94536cd5ad70,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1e7e9f52554729421950,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xa40886777b3699e2a68,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xdba52a9537fdd152ba0,0x100100111200,[.raw 2 0x37df57f 10 0x13c0203040138020604]⟩,⟨2,0x40c09e22d504d66e1f0,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x9af3afbd2f969e68e10,0x112010000111,[.raw 2 0x35f7fd5 12 0x13c01380130020308013502]⟩,⟨2,0x512d51349121a7fc248,0x110210000111,[.raw 2 0x35f7fd5 40 0x6873c7d3b05bc3803c23603c234192d082b0d2a01fa2705bc2402841f01821d78140ac61b013502]⟩,⟨2,0x13c8fc8884f40434420,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013802]⟩,⟨2,0x510426216dd22bbf38,0x100101111200,[.raw 2 0x37dd57f 10 0x13c0206020306013802]⟩,⟨2,0x3334918a2d2041bed90,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x1f2ac90cbceea5263e8,0x1021011010001,[.raw 2 0x1f75dfd 12 0x13801350134020608013b02]⟩,⟨2,0x48c360fbb0c49394a40,0x1021010010001,[.raw 2 0x1f77dfd 12 0x1380135013406013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4403.length) := [(0x1d65040e5f94f77e0100,3,13),(0x4206bba58b8092477ff0,3,21),(0x199f355adfdfa131bf10,3,25),(0x12211d6cf71edf4a030,3,40),(0x1fea1a54ee5142c50b890,3,47),(0x56884a889ae76b5109b0,3,49),(0x91141f0ceea549fb07f8,6,44),(0x32f85539e314a701450b0,6,45),(0x1d5c9a2947bab6f6d2950,6,48),(0x1042e5cde44d44afea930,6,55),(0x70e9afae6927aa298d0,13,43),(0x996fa35d5346a8b57d8,13,52),(0x1910c9ae97130abf3f0,13,54),(0x13a54a621c2c0c39ea22,13,57),(0x1b127e70ba3e93960368,14,57),(0x74f73ee23bdc07cc68,15,43),(0xd5e5de5934661d8740,16,43),(0x1239bef76ac415ceace8,16,52),(0x49600ab401a4256ae90,17,43),(0x87a65f0e7d738eb4bc0,18,43),(0xd50b3f3844cc0c6bd3a,18,57),(0x14c0705de071407988,19,43),(0x15948636f0314a224e8,20,43),(0xa0babccf83cd1209010,20,52),(0x9de3a2e2b297dc1e40c8,20,53),(0x2fbdcd078bcb1fdb28,21,43),(0x30595419fc5971d7a8c0,22,56),(0x110d2a75cca452e7af0,23,43),(0x1a85b7c87c73d4240c40,24,35),(0x5077fa45bd14b320dc20,24,36),(0x27f9d802d78742bc52a8,24,53),(0x10fce61f6fb2ed26bdf8,24,58),(0x14d895b2aca7ee0735a0,25,39),(0x2f54ae7bcb0dc4d2b68,25,46),(0xdc9880c0eb1b7e9a538,25,48),(0x7cecdc25c0e49b4860,25,54),(0x373de12ee80342f4828,25,59),(0x11d81bab267d156e3d40,28,57),(0x4141c6342e42f65b6a0,29,46),(0x20dffc3b61a35758ad10,29,52),(0x2f7bfe70ffbf94602110,32,35),(0xbdbd353a9e929885c50,32,54),(0x2890e14d9a7247348460,32,58),(0xc661d47c51008cfbac0,32,60),(0x23da2f70c66a6311670,33,35),(0x723a039cc46a4b77a8,33,43),(0xcaab690887e64d11a00,33,48),(0x1a71cbf42216eec858c0,33,54),(0x23da2f70c66a6311670,33,58),(0xe5420ddd766148d4cc8,33,59),(0x512c8f3840a05b68c550,35,60),(0xf6b0325697a0b154c0d0,36,59),(0xd7cd90a7166236c9a90,36,60),(0x84c56d4bb029893d5c,39,42),(0x4a6cb7a4e7848a3b1e9c,39,48),(0x446481dd7c0f8c185e14,39,59),(0x18ee9ea845f91306bdf,40,57),(0x170c212acce24bb1f0,41,43),(0x2d8f61b0379aad870,42,43),(0x46c8f17118f4a30e114,43,53),(0xc8fd95bf83c024304b0,46,48),(0x4c3ff0d4a91cc2b55ac,47,52),(0x25da8e7ec00aaa0ac6ac,47,60),(0x4a3be5f19e242e9834e4,48,53),(0x4a696d7d000990689970,49,56),(0x1fdb9a1c9e9c57adaab8,50,50),(0x33a5f3829dcd0fb18ea0,52,52),(0x80b90ee63383f1832480,53,53),(0xf47f5afa0e7610726ec,53,54),(0x2a55e22b94e30d9f564c,53,56),(0xda102e3399b04c4c904,54,56),(0x6a0f214991fbbe9f1020,56,56),(0x3c5869bafa257fed451f,57,57),(0x1b8feee3480c7288ee44,58,60),(0x1fc40fa4900c4506aa8,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4403

namespace W113Vega13.C08.N4405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,97485,0x1101001210001,[.raw 2 0x177ddfd 12 0x138012f012d022308012702]⟩,⟨2,83714,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,49214,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,63883,0x1101001210011,[.raw 2 0x177ddf5 25 0x193619331e2f1e2e012b6e23021a18130c0e32017315013902]⟩,⟨2,14781,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x186f5,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,92477,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013802]⟩,⟨2,61512,0x1001010020011,[.raw 2 0x1f77ff5 26 0x13a020104012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,44681,0x1021010000111,[.raw 2 0x1f77fd5 10 0x138020139012f012e06]⟩,⟨2,0x25557,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,64009,0x1001210101100,[.raw 2 0x1f7775f 12 0x1390136013306012e022404]⟩,⟨2,44752,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩,⟨2,3580,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,0x1efbc,0x1001020010001,[.raw 2 0x1f7fdfd 29 0x13a021936032a0429012805263c2101f61e321a0a160a140a1204ce17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4405.length) := [(7150,0,0),(13836,0,1),(12326,0,2),(13696,0,3),(12558,0,4),(12064,0,5),(13978,0,6),(13661,0,7),(12119,0,8),(14144,0,9),(12200,0,10),(13551,0,11),(13873,0,12),(6848,1,1),(12714,1,2),(13192,1,3),(12838,1,4),(12787,1,5),(13576,1,6),(13078,1,7),(12707,1,8),(14015,1,9),(12796,1,10),(12675,1,11),(13372,1,12),(0x7514c,1,21),(0x355e2,1,22),(13225,1,33),(0x3ea372,1,36),(0x26172,1,49),(0x10f20e,1,50),(0x2c1584,1,51),(0x30c46f,1,53),(0x376855,1,54),(0xed657,1,56),(6417,2,2),(12590,2,3),(13238,2,4),(14421,2,5),(11868,2,6),(12401,2,7),(14346,2,8),(12546,2,9),(14166,2,10),(12303,2,11),(11923,2,12),(0x32ae27,2,58),(6952,3,3),(12778,3,4),(12196,3,5),(13590,3,6),(13861,3,7),(12190,3,8),(13415,3,9),(12206,3,10),(13977,3,11),(13875,3,12),(0x2d6c27,3,35),(0x5598f5,3,36),(0x1251f6,3,47),(0x2f5321,3,51),(6629,4,4),(13671,4,5),(12456,4,6),(12715,4,7),(13750,4,8),(12544,4,9),(13682,4,10),(12813,4,11),(12465,4,12),(7012,5,5),(12643,5,6),(12202,5,7),(13971,5,8),(12112,5,9),(13866,5,10),(12250,5,11),(12594,5,12),(6699,6,6),(13503,6,7),(12638,6,8),(14218,6,9),(12670,6,10),(13285,6,11),(13329,6,12),(0xd55c4,6,45),(6990,7,7),(12211,7,8),(13293,7,9),(12159,7,10),(14210,7,11),(13802,7,12),(6965,8,8),(12037,8,9),(13843,8,10),(12339,8,11),(12521,8,12),(7933,9,9),(12870,9,10),(11957,9,11),(13431,9,12),(7027,10,10),(11771,10,11),(12313,10,12),(7729,11,11),(13998,11,12),(68889,11,43),(6838,12,12),(20548,14,43),(8709,19,43),(0x42f95,21,58),(0x92261,22,35),(0x4951d,22,58),(93172,26,58),(0xb0ca5,29,35),(41366,29,43),(28739,29,45),(6603,32,43),(31055,32,54),(0x1b202,33,54),(0x73074,34,35),(27887,34,43),(0xd7225,34,53),(0x19f906,35,36),(40102,35,43),(44859,35,45),(0x143aba,35,51),(0x1f43a5,35,53),(0x1bd05e,35,54),(0x6fde4,35,58),(12944,36,43),(0x1c2c5a,36,44),(0x196474,36,45),(0xb3ead,36,51),(97263,36,53),(0x584c3,39,53),(86738,43,47),(14659,43,50),(20699,43,51),(71137,43,52),(0x2a3bb,45,46),(0x85453,45,47),(0x24a846,45,53),(0x157b8f,45,54),(30307,45,58),(0xe1a66,46,54),(62938,46,57),(0x191f77,47,51),(0x21c6ad,47,54),(0x1658e2,47,57),(0x6a297,51,54),(0xdeb0e,51,58),(0x5a64f,52,53),(0xe2565,52,54),(75880,53,55),(0x176df1,53,58),(0x8dfac,54,58),(51756,56,56),(0x17cf41,56,58),(0xeb6b9,57,58),(0x43118,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(290,![6,0,-40,10,-12,15,-23,3,14,6,8,1,-16]),(402,![14,28,4,-13,-6,11,13,-20,7,32,9,-40,0]),(0x2ac2b,![1,0,4,0,0,-1,1,-2,-1,0,1,-1,4]),(1209,![1,-2,-1,2,-1,7,-4,4,6,-40,-14,31,12]),(0x3cfe9,![0,0,0,4,0,1,-2,1,0,-1,0,-2,1]),(2568,![2,3,-1,40,2,6,-25,5,3,-6,0,-20,9]),(926,![40,18,-37,32,-23,-39,29,32,-39,37,-37,31,32])]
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
theorem conclusion : AffineWireTree.Solves t4405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4405

namespace W113Vega13.C08.N4408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1ae5e46a39b0e1210f87a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x209992f5cf1ea2481e102,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020204013002]⟩,⟨2,0x2525c668395cf173d5b0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0xf8953cce04b9c6a52d78,0x120101111000,[.raw 2 0x37dd57f 10 0x139012f012e06013802]⟩,⟨2,0x65db1cb0d75e1255ab08,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x12c138e75762a0aa0804,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x1600767c83f9ed0f4a6e,0x1001101211000,[.raw 2 0x1f5dd7f 19 0x13502193c19371932012b012a19273223320f]⟩,⟨2,0x48b114434f7a534dac06,0x102101110000,[.raw 2 0x37dd5ff 12 0x13c01370135060138020304]⟩,⟨2,0x92e8c5502b69a0abff2e,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13802012f02]⟩,⟨2,0x2b932c5fed1a5efc1e48,0x100101111002,[.raw 2 0x37dd57f 21 0x283c28391436012b28230820021e12124111013802]⟩,⟨2,0x241f8ab89c0ec42c56e6,0x1021010000111,[.raw 2 0x1f77fd5 10 0x138020139012f012e06]⟩,⟨2,0xd96f79addc1a2594af5c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x1ca3961eced9dfde95d86,0x110210000111,[.raw 2 0x35f7fd5 23 0x283c143b143928381437012b081f0a1b0a104113013502]⟩,⟨2,0x73943342add57354b5c2,0x112010000111,[.raw 2 0x35f7fd5 12 0x13c01380137020308013502]⟩,⟨2,0x3d5b5c9d9eb8e032c18c,0x110100210100,[.raw 2 0x35dfddf 20 0x13a0134013306013c013901380136013502230c]⟩,⟨2,0x7084f46c8b551ab69ad0,0x110101211000,[.raw 2 0x35ddd7f 20 0x139012f012e06013c013901380136013302230c]⟩,⟨2,0x89ee115eeae21660c770,0x1101201010001,[.raw 2 0x177ddfd 33 0x4b3c01a03b4b3801963505334b3101e62d032b0221021d0417600e02bb19012702]⟩,⟨2,0x1231e450d846b222248e4,0x1101001210001,[.raw 2 0x177ddfd 37 0x5a33b193705a3351933322f192e05a32d1d2b0e2a10b4230a191e1203ae0e0bc31b012702]⟩,⟨2,0x17a4549d8e79fbb9e4f0a,0x110201010011,[.raw 2 0x35fddf5 14 0x13c0131012e0601390136013306]⟩,⟨2,0x119656dd1c6f72ac62eea,0x1001010210001,[.raw 2 0x1f77dfd 31 0x1e3b233923380a3719360f3514341433142d012b1e2310190215411b013a02]⟩,⟨2,0x18ee8865854417a17202,0x1021010010001,[.raw 2 0x1f77dfd 10 0x1380135013406013a02]⟩,⟨2,0x1df457c9819407d61d2a,0x1210010001111,[.raw 2 0x1df7f55 10 0x13202013c0137013506]⟩,⟨2,0x500f4d7dfa1cca350c8,0x1012010001111,[.raw 2 0x1df7f55 12 0x138020304013c0137013506]⟩,⟨2,0xb7302df8b40a7aea13a6,0x1001011201011,[.raw 2 0x1f75f75 20 0x13c013901380136013502230c013a0134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4408.length) := [(0x13536b5fa1a4d9454efd40,1,22),(0xc8f09ff20518ec886ac0,1,28),(0x5aeac2ed4682705b31b2,1,42),(0x960b19327cafd0f53b30,3,33),(0x315b57721c012a7f21ee,3,40),(0x9113bf5035a10a9a6d62,3,41),(0x43badeedb810b633eb708,13,35),(0x245c44c69936371ef3380,13,54),(0x55f8c1806f6fbadc446e,13,60),(0x1a065fc53cda593b3f60,14,43),(0x24ee8627e9a766ad2b55a,16,59),(0x2df7d134c952b573d4ba0,20,35),(0x4ffabcc0f1dc90ca3122,21,43),(0x5d9bc8ae652196fbd816,21,56),(0x7e48238c25e65785e7f0e,22,52),(0x56a4a0bf11ab055c5066c,22,53),(0x218345aca46c1b6e6d048,22,56),(0x8afe2b124d933aa3f9b2,24,54),(0x49ce588d783f33b552a82,24,57),(0x2d79a7416f53faf92ade,24,59),(0x2440c39e93040604d5f4,25,43),(0xc2268ff93c97ee3cbf06,25,54),(0x1ac491867999708507bf2,25,57),(0x53a39e7792b373b7578e,25,59),(0xf45461f08f239ac23ab0,25,60),(0x6054448b99e44c3ae892,26,57),(0x51b75a1a4a35713469706,26,59),(0x6e556fb00c67e3f4604fc,26,60),(0x5da8a03432337a1d76d4,28,60),(0x18ea9c673b979ecbbc5a,29,43),(0x9813a8421e81c80e68a8,29,46),(0x1c0b67c9b5b82dc065978,29,52),(0x7d9ab5cf155a1da083fac,29,60),(0x90afe0cc18c01c4e99f26,30,60),(0xb2038795312a45abebb8,31,52),(0x99aa13f543d6c8a644f8,32,32),(0x1f5d075df9e29afbc6440,32,50),(0x73202bb37a996bc945108,32,59),(0x4630cec27681a3cededce,35,49),(0x13868ae55e9711b559adcd,39,57),(0x5b1408aafd991c02f18,40,43),(0x33cae8e16c431e833c9,42,52),(0x327a2a99985611766f3,43,43),(0x967ed5f68fb242d1e41,43,47),(0x35260a51f5bfa3a07764,43,52),(0x5ff57fa45a9be77c5f63,43,53),(0xa91afa2da553def926bc,43,54),(0x68e7ca7b32e7f6d11e9f,43,56),(0x17cc3ee6c6817fd73588d,43,59),(0x145de9832f0d8a45c680,43,60),(0xe1e8f196e5340bfad951c,44,53),(0x3b2215e9a72806e78766c,44,60),(0xb059cdd73f3de8a700624,45,52),(0x7bc952e4bea0868ed1ff6,45,53),(0x8d09b01b324e0a580d369,46,48),(0xb06485ab1841bcf575bf5,46,57),(0x431bcd7e82c6dc75f7639,46,60),(0x4f6ee668754271ba4f67d,47,51),(0xb2305f0a15a13ce4a35b,47,59),(0xbd384046d09eb7009f864,48,52),(0x30cc83f9ff1e105ebfc69,48,60),(0x1bca2d776563939545552,49,51),(0x87dd55465056390e91ca0,50,50),(0xc6d784f4c492b36e64834,52,57),(0x2241bb523e7ae64b2e3cc,52,58),(0xd3f4227dec1f4247e521a,52,60),(0x16ef3e048b90fefdc8076,53,55),(0x6a5852fff196f1cf964a1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4408

namespace W113Vega13.C08.N4410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1391267819d02c2e320f0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020204013002]⟩,⟨2,0x7122c8c4e9d110cea6c0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x15621412444724294940,0x1101001210001,[.raw 2 0x177ddfd 37 0x5a33b193705a3351933322f192e05a32d1d2b0e2a10b4230a191e1203ae0e0bc31b012702]⟩,⟨2,0x79822f07079891f67990,0x1101001210011,[.raw 2 0x177ddf5 29 0x193d193b19360532372e012b01a0230c192c130c11140e01be17013902]⟩,⟨2,0x512d44cce54bf6bf6f0,0x1101021010011,[.raw 2 0x177ddf5 14 0x13601340133020602010a013902]⟩,⟨2,0x798394109ff666287460,0x1121001010011,[.raw 2 0x177ddf5 10 0x138012f012e06013902]⟩,⟨2,0xab26d6b5590b4126fad0,0x120101111000,[.raw 2 0x37dd57f 10 0x139012f012e06013802]⟩,⟨2,0x6795c377e0629617a338,0x1001101121000,[.raw 2 0x1f5d77f 10 0x1350201340202020106]⟩,⟨2,0x3edc53be338f736aa118,0x1001210101100,[.raw 2 0x1f7775f 12 0x1390136013306012e022404]⟩,⟨2,0x9edb0b0ff1d220dd850,0x1021010000111,[.raw 2 0x1f77fd5 10 0x138020139012f012e06]⟩,⟨2,0x5c8ecf66d36afcf66038,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x402a6190d682a7d51a58,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x2ac8271b742f1b1dd708,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,0x9ecffd3d42770b1d5100,0x1001010210001,[.raw 2 0x1f77dfd 31 0x643c01963b643964383237323619341933642d062b012a5a19029319013a02]⟩,⟨2,0x54b80026397c70ddeab0,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1380224022306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4410.length) := [(0x14b6f5a1d43e461188cdf0,3,36),(0xf2ffd37f814ae19e720,3,42),(0xc1812d1e41d7c52bfd938,3,59),(0x28b032dff65caa818ff38,6,55),(0x1d006369fa9dd5dab350,13,43),(0x1d6d515ee1fc6f9f5c2ce,13,54),(0x15224a3354e63de8ea180,16,54),(0xa9a0f8a2ae1ad6db3320,18,61),(0xbf01efc486d8064b2c8,20,43),(0x594f0f1dd07dcdc8348,20,53),(0x9e70dc33cce0f96163ba,20,54),(0xdbba43e560d362234226,21,54),(0x695dfb9720f3806ee8ff0,21,61),(0x5d889531c8339e8a6b68,22,61),(0x1663544b9c2f004dd9d0,23,43),(0x8b03f37109dac995d70,24,35),(0x18150a03361ea5183dfd0,24,36),(0xe282daa21ac9b5f650,24,43),(0x945b73db0500d4c1d8d8,24,57),(0x2d2bebb1a4bc3db3b34c8,24,59),(0x1ec6a75c08f922517d10,25,29),(0xe5f36f32fb89006b4490,25,45),(0x55ee6007e5f1a9227158,25,53),(0x189e6745441f82be391b8,25,57),(0x459285f330fdfc394668,25,59),(0x1f7be4880972843cc7db4,26,54),(0xe51c5cbf052ed78773e0,29,39),(0xcf38a66d1a6bd5b5320,29,43),(0x1df1557f33b45b4ddb8c0,29,48),(0x43590e5d107c6a956f88,29,54),(0x13b5fae0feeae2a3cf688,29,61),(0x339a2546cb352e5160450,30,45),(0xaecdb93bc68c74b43f0,30,48),(0xee1e0956d6a8ab4b860,31,31),(0x2479b0394c8df4242d30,31,33),(0xb073ad89a8d91d63b758,32,54),(0x3ab163836d88deab87c0,35,38),(0x4499f8c0e899e0d66d20,35,40),(0x13dcb8dd7c00e2b977110,35,52),(0x3a30084029b3923422b40,35,55),(0x3354f702a88b68bffeff0,35,59),(0x93df85581ee6ff38a2b0,35,60),(0x28d05d7924bd44e54e4e0,36,46),(0x7f84b9adf732c51b5f908,36,55),(0x6c69d8ac2ca707550a5c4,39,57),(0x14e8400316399668774,40,43),(0x240fc16e666cdf26d50,41,43),(0x1380e7fb16befc99be4,41,54),(0x3cacabe43bfde506d68,41,57),(0x88e38961cd764a9fcb4,42,61),(0x3d12a03758cf9f6e3ac,43,43),(0x25749db518335e139278,43,53),(0x1a72e5d290758222c95a,43,54),(0x6cab766b143f2c923fc8,43,56),(0x892e8d300501f72eaa2c,43,59),(0xa8727ed073102040262c,44,48),(0x799056c43e2b328950128,44,53),(0x91f7c08f6c3c76d679ac,44,59),(0x18383a707a210851e0cdc,45,45),(0x389ea1366425867061d8,46,47),(0x6bbeb43347c7442f02a,46,54),(0x14efbb88b4683d7e4c268,46,58),(0x3ececa4e52b3a77853ed4,48,48),(0x95e2d5ec90c19c1d39c,49,61),(0x10b5ff71c31ab6b468030,51,53),(0x661cae38213346dcbd2,51,54),(0xbfae4491fefa508f15acc,52,58),(0x3e8452b062f69fe22a4bc,52,59),(0x2ae20e79b4e35361b0248,53,55),(0x1d884d9ef2b0a4420e30,53,59),(0xa77ceb8733d15b2bcdf,54,55),(0x3506313101d04a14e99d5,54,61),(0x9702d1b1195fc9662a6b4,56,60),(0x358d3d4484f5e3c61e294,57,57),(0xdec826058515aa7225014,58,61),(0x212284a9562f8c50ddcb0,59,60),(0xd9b1e07fe91a2c02c3b2c,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4410

namespace W113Vega13.C08.N4412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x7aaf7e0ede35dda5eb48578,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020204013002]⟩,⟨2,0x3d31967b092649db0948f0c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x770725b2f6017d92c34638,0x1001010121100,[.raw 2 0x1f7775f 10 0x13e020204012e022404]⟩,⟨2,0x1f18ccc02b501dc17a9443c0,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13e020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x40ac6c73451d5b996047bec,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0xc707b8e021e92c5039e166c,0x120101111000,[.raw 2 0x37dd57f 10 0x13a0135013406013802]⟩,⟨2,0x3088f52d4e8530c24a1b0ac,0x1001010121010,[.raw 2 0x1f77777 29 0x13e020104053d05390a3305310a2d012b1e2404210a20021d0c0e2817]⟩,⟨2,0x107385e97c71436c3ccc8e3c,0x120101010011,[.raw 2 0x37dddf5 8 0x12e022404013c02]⟩,⟨2,0x177cd260a149c8e17a97460,0x100101111002,[.raw 2 0x37dd57f 31 0x323b01af3a01af397d36642f01962d0b2b012a642314190a12029317013802]⟩,⟨2,0x2836cc6a9ec5444e6631dd8,0x1101021010011,[.raw 2 0x177ddf5 14 0x13601340133020602010a013902]⟩,⟨2,0x2f0443ff971d52a91934388,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e0224020206013002]⟩,⟨2,0x6c393a3140909820be48ae0,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13802013a0135013406]⟩,⟨2,0x31067f1b70132c424d59770,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0xec4d5c78897623d5f07870,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13802012f02]⟩,⟨2,0x6607faa74db666e54d00494,0x1101000210001,[.raw 2 0x177fdfd 14 0x13b0138012d0223080127020604]⟩,⟨2,0x204adeb85120cc58e20a872,0x1101001210011,[.raw 2 0x177ddf5 23 0x53b05360533052e1423022102190413020e1413013902]⟩,⟨2,0xf094edf2d546b0b72c160a,0x1101201010011,[.raw 2 0x177ddf5 21 0x53b0a360a330a240221041d0219020e0f11013902]⟩,⟨2,0x132b558c53b7aff812318f4,0x1100200111000,[.raw 2 0x17ff57f 12 0x13b020138012d0127020608]⟩,⟨2,0x2a8cc518fb33d1015ba2d2c,0x1021010010001,[.raw 2 0x1f77dfd 10 0x1380135013406013a02]⟩,⟨2,0x2ac7dc19306ff964be14f60,0x1001010210001,[.raw 2 0x1f77dfd 11 0x193e012b012a1907013a02]⟩,⟨2,0x3961b5ded9769127186d68c,0x11211000111,[.raw 2 0x3d75fd5 12 0x138012d0127020608013b02]⟩,⟨2,0x90784be9f66f4a1c876afa8,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x6ba8d56a8de9c84061cbddc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x54e98776778fe44db306d0,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4412.length) := [(0x26b7f6959cd54835603431d0,3,16),(0x6912d96dcdc66593b6ec728,3,25),(0x31bb98549ec5f260a479708,3,41),(0x17b96d086f3fdc336b65192,13,43),(0x8595e1ce36d1280fcbd23bc,13,54),(0x136eb0efe141a1f3e80aa14,13,58),(0x14a6423712458fcbce5a309c,14,54),(0x25070b424f069895d9ad8c08,14,56),(0x4fbfad0e6474ccd52ccea0,15,35),(0x593dd0fed49d7b7ee706be8,16,35),(0x11ea72bdf3c87357f5d42a98,16,54),(0x15dc46875aa73da66b98900c,17,47),(0x11df46237313a20cdc5796a,18,43),(0xbb7ffa80d965b8578316b50,20,35),(0xf72200203c3297cb7c60e68,21,56),(0x9f7c36ef6a58e6365050b28,22,25),(0x11f5659924acc9674ceefd0,22,43),(0xa07bc943fe9ae15558a1e8,22,52),(0xbf94208b78080f50e3c2a9c,24,53),(0x3643edeffa7f1d6d7379994,24,61),(0x2ed82c90709c924cbc800f40,25,44),(0x802ce921efe8a8a6a214ec4,25,45),(0x10dbe85ac3cd25bda568b41c,25,53),(0x7126c82f3d1875f2793ae0,25,57),(0x1edf952bcff736f21dabdd4,25,61),(0x27e99f7527324bf9c083c018,26,59),(0x2225be1b726a728827995924,27,61),(0xe94353d24b3185290015a08,28,36),(0x1c0a96e4da6507cc9a67160,29,29),(0x2c4d1182bc8090c0c21ee98,29,30),(0xa4830ab2436231c28fdff8,29,32),(0x18349998484aebe0adbcdf3c,29,45),(0x559e59d8b9a55496496976c,29,55),(0x6b6691656d1ad012ad133cc,29,61),(0xda60ff5e0fd05b36fae1748,30,58),(0x25309185a5863c9a50d8170,32,33),(0xfe99da300a9e7310949aec,32,43),(0x7bd5957dc812351da619e64,32,45),(0x26dff404ce0d799ffe4427ec,32,59),(0x372c6988374a68b87613fbc8,33,35),(0x3b172d76e713fb858fcd1c,33,43),(0x1c6ddf915759a5a4eb1370cc,33,47),(0x5b16a6f45b26e8419cf4380,33,58),(0xd4cdabba801c5e842be80a4,33,59),(0x4fa14de821f7253dc35c560,35,41),(0x2cfb34134717ee8714f14a2,38,53),(0x29e175ac70cf5433bd9f094,38,59),(0x2ce8177ba336dae588ad807,39,57),(0x1d72315925a0703eff05a5,40,43),(0x26efefa09864f5dbeeba9aa,40,59),(0x1c667bf3d02ec95ec878226,41,53),(0x1a8c8d44536c1eed56546f6,41,62),(0x1f2919ed8cf2f946024d88,42,53),(0xcffbf89f65e02691b1d138,42,62),(0x19edfbc846977393865b6a,43,43),(0x4d2d462efbcf7f500ef5760,43,46),(0x1c1ed22275fa89190917174,43,53),(0x3d957db3a96a579c15629a0,43,54),(0x3d786f4d21b4c9c70f7fba0,43,59),(0x1b91120551429928a1d0d30,43,60),(0x5b368102a94707e4f2daf54,43,62),(0x23c5bbab07c5a680231e2a0,44,52),(0x2592a1e81522b6b3d5f5bc84,45,45),(0x13747c9ffdc0e1ba51488cb2,50,50),(0x225d0a6b9cf1315f0c79a3ae,51,51),(0x298a7bead38fbb67b28c11aa,52,58),(0x54f7fa8a579185c0aa34305e,57,57),(0x121bfa4fcd74c04eb559ea42,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4412

namespace W113Vega13.C08.N4413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1a562d4b12c2ecfc115b0,0x1101021010011,[.raw 2 0x177ddf5 14 0x13601340133020602010a013902]⟩,⟨2,0x3c61ece95ce1a6996c4d0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x94c1730f9c4060e7959f4,0x110201010001,[.raw 2 0x35fddfd 14 0x13e013501340601360133012706]⟩,⟨2,0x266db1d4293685621872,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0x1a93f2bc4547198401c6,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,0x3ae4fdee353a62730672,0x112001010011,[.raw 2 0x35fddf5 10 0x12e0201390136013306]⟩,⟨2,0x32adcea58551640c10132,0x1001010110002,[.raw 2 0x1f775ff 39 0x3db3d04d83b01963901fa387d371936019633182b042a02a2190182185a1608b319013e020304]⟩,⟨2,0x1885c36c455dbecbf2074,0x1001010111002,[.raw 2 0x1f7757f 33 0x1e3d6e3c6e3b37390187361934502c0c2b022836192a1834160c1402f71b013e02]⟩,⟨2,0x16176c4d6b56168861e16,0x1001210111000,[.raw 2 0x1f7757f 23 0x53b0539053605350534021d0219041802140f13013e02]⟩,⟨2,0x42348d3a52e1845e63cfe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020204013002]⟩,⟨2,0x4e6eb96a41d816fb51558,0x1001010210001,[.raw 2 0x1f77dfd 37 0x3db3d04d83b01963901fa387d371936019633182b042a02a2190182185a1608b319013a02]⟩,⟨2,0x40021534e9aa38c9fd38,0x1200100111110,[.raw 2 0x1fdf557 10 0x13b0202020106013d02]⟩,⟨2,0x2693c67a355caa8c4eb8,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13802013a0135013406]⟩,⟨2,0xca098a18e7049dd5499a,0x110021010001,[.raw 2 0x35fddfd 12 0x13402060401360133012706]⟩,⟨2,0x2310cdd745bc3075a9120,0x110021010011,[.raw 2 0x35fddf5 14 0x134020602010601390136013306]⟩,⟨2,0xf09033d61226e4088376,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x191f45055109c3e2c8032,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,0x96b1312748dc8078160c,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13802012f02]⟩,⟨2,0x299be15eee7fab9cd43d8,0x110210000111,[.raw 2 0x35f7fd5 14 0x13e01360134013301270a013502]⟩,⟨2,0xc21832865965d186973c,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x74afd0215b357a848cce,0x120101111000,[.raw 2 0x37dd57f 10 0x13a0135013406013802]⟩,⟨2,0x495d9d72b4afa7c3d9fc,0x1101001210001,[.raw 2 0x177ddfd 34 0x193d01af3b01af351933192f01af2d082b032a04d8230a130a12780e03a919012702]⟩,⟨2,0xd7723bd59b5150f08a38,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xdb5ffd210a144766c36c,0x110101001112,[.raw 2 0x35ddf57 39 0x13e02030403db3d04d83b01963901fa387d371936019633182b042a02a2190182185a1608b319]⟩,⟨2,0x13716fa769df5c4981214,0x120101010001,[.raw 2 0x37dddfd 12 0x13e0135013406013c020104]⟩,⟨2,0xfb37ba8747a6a4768daa,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x122655533a67d72959c44,0x110010200111,[.raw 2 0x35f7fd5 16 0x13e013601340133012702230c013502]⟩,⟨2,0x14bae088096c64272d230,0x110201000111,[.raw 2 0x35fdfd5 23 0x13e02053b0539053605350534021d0219041802140f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4413.length) := [(0xd3063879a10a52789178,3,40),(0x57f7632140377acae8428,6,22),(0x22679d66460ad1eb01ae78,13,35),(0x1cf6f370d57a8ccdac3182,13,54),(0x1e25692de5a6cbe2f52c5a,13,62),(0x2e259339c8ee350b174f4,14,56),(0x1ba0c8530f57c164c4a338,15,35),(0xc5a3be82a96a076225b2,15,59),(0x1f3861f832578aa2a7994,17,33),(0x2ec12064598845b401f72,17,51),(0x43d0950df82da156524a,21,43),(0x44d07f12bd94c014debac,21,60),(0x3a3c4608a9f122b7bbd5c,22,47),(0x63abd2e0bdbff8057aaec,22,52),(0x876615f7df8223e561f6,22,60),(0x3bdca32185d22a962152,24,51),(0x5ec640d665e3c3173d76a,24,62),(0x126234b364884985de8844,25,35),(0x78f22d3a50f676ef60b8c,25,45),(0x296b1fbe0f98bb2cc61c2,25,55),(0xcaf4058146f3bc9d69ac0,26,59),(0x79f301a10bcde2fbd9fe0,29,52),(0x9b4e08b605c0854b4358c,32,51),(0x18b24108c0d7936e91b672,32,54),(0x8fafe410af2e8c60ca9f0,32,58),(0x74e00e03dd5f9dac5a710,32,59),(0x1454f45fae0e6f9723fc3c,32,62),(0xbc49877a218713cf68a4,33,35),(0x31e5539f262a9540415c0,33,51),(0x95c7d4346c98239b29e58,33,62),(0xad6c05232fdec098a700,35,38),(0x8f9b1dd34c2b4748c840,35,41),(0x19fbbb7db36f3d938f0f6,35,43),(0x281aea0d35e5f04e57170,38,53),(0x572c067bfa1e8a00c018,38,54),(0x216cca19f5cd8f33d39c2,38,59),(0x605803de52454e01773,40,54),(0x23294e601790b9131daf,43,43),(0xbd230b2708bb67017faa,43,46),(0x331d4e13652000843a88d,43,47),(0x19842d08b9cd3aa67f94c,43,50),(0x261fd24265e900afc4bc1,43,53),(0x532069b52bce4bba52e3,43,54),(0x11be4a3de71731cfff38b,43,56),(0x16c74569d6d5775af5a73,43,59),(0x3479251e0bdd0ffd5ce8b,43,61),(0x77479a0e644b8310dd9f,43,62),(0x23fc86b58ede4e0c4be794,45,46),(0x10c1fec5f6ddc93c4bd52c,45,52),(0x775fdcddb83302039e11,47,54),(0x87ff2d4382ed12ab6e453,47,59),(0x177160cf38a8ccde04f70,49,60),(0x12b8964271697444d7b77a,50,50),(0x3d6023a710a596a83f590,51,51),(0xe18aec265287f4f20a000,52,57),(0x6c5949ba55b48a9312501,52,61),(0x2019f7184df2709c895922,52,62),(0x3c16c36a31d4990cdde10,53,60),(0x3f77a37d93d907c268e0c,53,61),(0x18014ce161a7403712120a,56,60),(0xd096bcb2baa11d6160dc7,57,57),(0x1b27a8d2483929dcfacb76,57,61),(0x24a7bed9946c70149bad9,60,60),(0xc7f4bbdb01ffe1cd3a08e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4413

namespace W113Vega13.C08.N4416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb4b6d1abfa8501680,0x120101111000,[.raw 2 0x37dd57f 10 0x139012f012e06013802]⟩,⟨2,0x8a72016e29da0c740,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x8dc13d38e2d79d3f8,0x1101021010011,[.raw 2 0x177ddf5 16 0x13b013601340133012f02010c013902]⟩,⟨2,0xeb6a5728ca6862c10,0x1101201010011,[.raw 2 0x177ddf5 30 0x193d143c5a365533192f012b5a24261d02180a13140e080d01a019013902]⟩,⟨2,0x13859e5d7c49fec18,0x1121001010011,[.raw 2 0x177ddf5 10 0x138012f012e06013902]⟩,⟨2,0x9554e96a62543f120,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x571639800e74baf00,0x10110201100,[.raw 2 0x3dd7f5f 33 0x13902233d2d360a341433142f372e012b01be23041930130611120e020d01c81b]⟩,⟨2,0x1751ade0194924a0,0x1101201010001,[.raw 2 0x177ddfd 10 0x138012f012d06012702]⟩,⟨2,0xc657ef7ec70767ec0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x87dbb0d621b9a30f0,0x110210000111,[.raw 2 0x35f7fd5 12 0x13c01380137022408013502]⟩,⟨2,0x3becbe245efd4e770,0x112010000111,[.raw 2 0x35f7fd5 10 0x13c0138013706013502]⟩,⟨2,0xb648780eaa2b3d800,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x11741bd9e0c8dc95a0,0x1000120111100,[.raw 2 0x1fdf55f 18 0x13d013b0139013601340133012f0e013002]⟩,⟨2,0x29a538c260dd8cde0,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x20914b299a32fd960,0x1010010101112,[.raw 2 0x1df7757 12 0x13c01380131022308012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4416.length) := [(0x2587d71916a05ba5e,13,43),(0x15150aa4e4ef572350,13,54),(0xe98e31c58cdf9200,14,14),(0x98d694415fceee750,14,52),(0x38eb0ed5081f8972c0,14,59),(0x6e39c685b25b81fa,15,43),(0xd5fd4707699e61150,16,60),(0x21fe39273f9cd4a470,17,47),(0x255a1b79924ebd9080,17,61),(0xc0e040d87c54f38e,18,43),(0x459f8064797664a280,18,60),(0x1bae5a9a29e46afdc0,18,61),(0x3a471f9dce2965690,19,60),(0x40e28ecf429ceaa8c0,20,35),(0x1399d29a66bfde994,20,43),(0x12123b293dc29b13f0,20,53),(0x307d5cb5bfe707f0,21,52),(0xbb958a3f017f650c,22,43),(0x7ffe5d66b1676f3f0,22,53),(0xa26bc6f54705f20f0,22,54),(0xad5b179e7483b8,24,43),(0x330d750a3598364740,24,47),(0x3c200c240f11a31900,24,53),(0x114555139fad50a170,24,60),(0x8e09a742ba142a080,25,45),(0x6b525c4715e91c78,26,43),(0x1f8b9293cfdf84b40,29,29),(0x1e5f8a20a6c45b4260,29,53),(0x179950d22c3ecd0440,29,60),(0x27173a51b83ba4fed0,30,60),(0x2c306e22057ef92750,31,52),(0x32ec9c1d6e84586b20,31,61),(0x4bc14f28df76f0980,32,32),(0x52038eb6e80fc5200,32,45),(0x101769df453fa143d0,32,52),(0xad73ee745c590660,32,54),(0x1dbc024f32a11df70,33,47),(0x5b0ce17a2e930acdc,34,43),(0x69dc5ab757b59a00,35,40),(0x8cf51140e889f94c0,35,41),(0x2eff6da42ca448100,35,42),(0x1061ccf8ac3210e990,35,52),(0xaa1f821ffa4dd19d50,35,54),(0x33924dbc0e6e9e0f60,36,55),(0x3c9e6b5c7ad5a171e0,36,59),(0x1e711c1e98477ce1d4,39,57),(0x15f8fd50314e22e8,40,60),(0x416764dab784da510,42,60),(0x2bc8daa8d522fb0d0,42,61),(0x3b29a296534b49a89,43,44),(0x3564d49580ef6972,43,51),(0x7bca34d864388e707,43,52),(0x6f67afe4024f70276,43,53),(0x34a6f2bef1f56dfc8,43,61),(0x46e9b35c769ad9250,44,57),(0x171dad5c15565c7408,44,60),(0x135847cb08d1d70430,45,57),(0x2c66f4618b32f88990,45,59),(0x21a5c69c8f1fb5530,45,60),(0x1eab09ce9e5d53a578,46,47),(0x203f87c45a3bc30ac8,46,53),(0x283866599196e741c0,46,54),(0x708960160571bc0430,47,52),(0x65ef607f67caad220,47,54),(0xa6bbccf47947c4f38,47,55),(0x2406d4eab7cc1b6110,47,59),(0x352ffbb5ce7a606f30,49,61),(0x20bd9dd5c1f08b5480,50,50),(0xe8c901e6ea51b8c50,50,52),(0x10c7ca9da9a0476140,50,54),(0x520021329568a74a10,50,61),(0x19cb0d37c29ddcc3d0,51,59),(0x1c0d6dc426678e43e0,52,58),(0x1296f1e9b2021e9dd8,55,57),(0x4b0ce7e34030dd75a0,56,56),(0xa2365bacd076e08e18,57,57),(0x3140e92960859f70d0,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4416

namespace W113Vega13.C08.N4418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa2589258e493b53d03cf04,0x102100111100,[.raw 2 0x37df55f 12 0x13c01370133020308013e02]⟩,⟨2,0x13590bc537fd0117f619ce0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0xb10e3280c337399b3c7ae8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0xaef1b6def07e3761355ac8,0x1101021010011,[.raw 2 0x177ddf5 16 0x13b013601340133012f02010c013902]⟩,⟨2,0x74dd172f4f0873ed495880,0x110210000111,[.raw 2 0x35f7fd5 12 0x13c01380137022408013502]⟩,⟨2,0x10ea164d21eb87405b852f8,0x120100111100,[.raw 2 0x37df55f 12 0x13a01340133020308013e02]⟩,⟨2,0x68a6c477ef0a8f0fe88990,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6780e7fcde9f8882707fdc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x2986b69a921a83638a9c08,0x1110010001112,[.raw 2 0x15f7f57 16 0x13202013e013c01390133012d02230c]⟩,⟨2,0x3f2ef9a70b4fe4ebd1060c,0x120101111000,[.raw 2 0x37dd57f 10 0x13a0135013406013802]⟩,⟨2,0xe59ea2878e9c09ab54dd8,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013802]⟩,⟨2,0x2a64d312394e65db3a588,0x211010000111,[.raw 2 0x3d77fd5 10 0x13c0138013706012f02]⟩,⟨2,0x80b24877e6fcb4a259d728,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13802013a0135013406]⟩,⟨2,0x7dbb5c67144b07c6c5a86c,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,0x913c26dce20c1637cd89aa,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x860e8986e6018ea1ccef18,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0x2729cfe5a2411ae1bb7ac0,0x112011001011,[.raw 2 0x35f5f75 10 0x1390136012e06013302]⟩,⟨2,0x74804aa460545555e97bde,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1fc5ebe7ba0f3fbe59f030,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x63a7c820fb8c9e3b34e8b4,0x1001010210001,[.raw 2 0x1f77dfd 29 0xf3e053d19392336053519342d33052f012b14231e2208193719013a02]⟩,⟨2,0x4b4d2fbdc416ac708615f0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4418.length) := [(0x50dc446eb95e1382ec939c,1,42),(0x28ba833e86e6fd9065547a,13,43),(0x492b8e5d0477ac8e2b34c,13,54),(0x21fa218f1e1edd6a0a392a0,13,60),(0xeb515808efb666ef060500,14,14),(0xa1e91f8c69e84aceff9b30,14,33),(0x28978e118705f9609afb3e8,15,60),(0xa276e474133034966217d8,16,50),(0x54e713a11d9b917456ff54,17,47),(0xef88e1e148fe83d9ccc8fc,17,51),(0x7c81ff847b3dbf7b27d7bc,17,54),(0x3eaf205438624ebf872b18c,17,60),(0x27ea986ce97c53d47f20b0,18,43),(0x2798dae73527a215793a7a4,19,60),(0x902aae9c3eef6db81c094,20,43),(0x1c2ab58d68944044e68b898,21,51),(0x9010df7af46f6a148eccd0,22,25),(0xc65b57bc89dc4cadaddf8,22,43),(0xac870a3e674bccea2dc8a0,22,51),(0x2473079f1ba647e0b106020,22,62),(0x11a969cb49ea3ad58533d24,24,47),(0x107758429491a5778315bc4,24,51),(0x2ad1f83446adf10f5e24b90,24,54),(0xbbf073c9a2b9e10ede29d0,25,29),(0x22d62bfd9ffe5ad302bb080,25,34),(0x9149e3e7b42e7f64fb5924,25,55),(0x110830bc8e91e25dd2ced04,25,61),(0x3d13ee68a8068e32078ee,26,43),(0x29ef68ddd9e5a05fdf888c,26,60),(0xa7f2f344a68550c1c8d398,28,52),(0x21fc83c88a48a7052653f4c,28,60),(0x6e53cbe4219d4388ae55cc,29,59),(0x10e6c48a77631347dae3c00,29,62),(0x5c9258aef8064079ba935d0,30,35),(0x2b79616d4d814932c5b6e8,30,58),(0x4304ffbd74e04d9afce1f20,30,60),(0x3b0e8e93efb138ec2e35fc4,31,52),(0x2536608d423df8488e29f84,32,55),(0x35f56926b93d614ef934b88,32,60),(0x16785754d84c67fd9a36d8,33,50),(0x8ac7508f84b0e225e71840,33,60),(0xb4299d2db7ce3a8054292a,34,43),(0xa5b892cdd5cb5f82db40b0,35,38),(0x48bbf0917953b07981768,35,41),(0x7037d3e229443f78989292,38,51),(0x158dcf97351c88794a09707,39,39),(0x392457c4472c3181a713e42,39,57),(0x14eb496531956b32d1fdf4,41,60),(0x21b83585fda1bc9d12a15,43,43),(0x3fb3c2e3f2e38f0ba7f4a8,43,46),(0x9caa4ef9f32587f348f35e,43,47),(0x54a97ed2065915d23d3fce,43,51),(0x3400055c0ff584d407f4ec,43,52),(0x337bbc48e490f5d0b3338d,43,53),(0x5ddcba75bd44887fe41bc7,43,54),(0x1be22e5fb965858a2c122d2,45,53),(0x32453528754da0ee8ae39de,46,54),(0x425ac9cf0a2523451ffedac,46,61),(0x4d3d99502dc9601658b2d60,47,55),(0x20e07697f97a5fb810564d6,49,51),(0x4ce9fa0c7b4c9f96b66b49e,50,50),(0x36b54675b813f26d3574a,52,54),(0x31d164ffc81bd8f9bf03c22,52,55),(0x1b19c2f8c3d98f6eb25de10,52,61),(0x28f6823048509a3f40e6ad0,53,53),(0x6d0671efe5df2d1f3e8ba18,53,54),(0x2e6457b23ee9b3a22bc2aa6,53,61),(0x10a235e0882b6231ee5024a,54,54),(0x403da8de42bfe13cb4ddd7c,55,60),(0x84b54638a8ba7112962cc46,57,57),(0x667abf5971a502e1c8c3664,61,62)]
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
theorem conclusion : AffineWireTree.Solves t4418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4418

namespace W113Vega13.C08.N4419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x73a0d3a85595d563ee4ee,0x1101021010011,[.raw 2 0x177ddf5 16 0x13b013601340133012f02010c013902]⟩,⟨2,0x7601d507382ee6557a8ea,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0x1ff62b5829c0677fd9a0c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13e020130020c04]⟩,⟨2,0x71bddfa8286b0c3e9a458,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13e01330132012f0209013002]⟩,⟨2,0x1c9bc584770b2bac8300c,0x100100211100,[.raw 2 0x37dfd5f 14 0x13e02013801350130022402230a]⟩,⟨2,0xad9a0d037135fb2e5ce58,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x60768f07444eef84b376c,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13502013c0138013706]⟩,⟨2,0xe6dbefc4b6e3b2ad225e8,0x100100111200,[.raw 2 0x37df57f 8 0x13e02013b020c04]⟩,⟨2,0x37de85a4caee9c6ae0e38,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3d4b31bd0d7ae2a59d170,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x10e62452805f36d48d380,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x206c6c290fbe4cfc0d14,0x100101111200,[.raw 2 0x37dd57f 10 0x13e013b012f06013802]⟩,⟨2,0x11d0979dfeff45cd415b8,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x32d4cee967f4ab28814f8,0x1011011020011,[.raw 2 0x1d75ff5 14 0x13b01350134020c02010a013e02]⟩,⟨2,0x23865afb2542859f80778,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x47a800b3de7d2646715e0,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x626c6d410e416109e4980,0x1001101211000,[.raw 2 0x1f5dd7f 14 0x13502013c01380137022402230a]⟩,⟨2,0x114a5b71233009a7dd66a8,0x110210000111,[.raw 2 0x35f7fd5 12 0x13c01380137022408013502]⟩,⟨2,0x2f393663de011cc824704,0x112010000111,[.raw 2 0x35f7fd5 10 0x13c0138013706013502]⟩,⟨2,0x413ef48d40e4f756ae90,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13801350130022402230a013e02]⟩,⟨2,0x1f6769083c2fad058f78,0x1010210101100,[.raw 2 0x1df775f 10 0x13102013c0133013006]⟩,⟨2,0x1db2b02106d4a5c644258,0x10120101100,[.raw 2 0x3ddf75f 16 0x13902013b013601340133012f02010c]⟩,⟨2,0x7390094ca91ccff275ecc,0x1011010000112,[.raw 2 0x1d77fd7 38 0x1380201963e01963d04a63c03903901fa2f642d0b2b062a03f4230a200a193215781206b91b]⟩,⟨2,0x75a5d9d9e3716b18c7c84,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13802013e013b012f06]⟩,⟨2,0x13a823204d4dec27ecf7f4,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4419.length) := [(0x42608baf6c8f9c2cd85958,1,22),(0x103a8a6b93c21c8ce09978,1,42),(0x21aa015b0d1229ef80b0a0,3,25),(0xc5cd0290b97e200516048,13,52),(0x30f14aa82ab89df140fb3c,13,54),(0x366f6b65a6cf318e90539c,13,60),(0x54dd84f99584a184fd890,14,56),(0x37fa631f5aed1ae5ffb5c,16,39),(0x2da432cb139ed6077df5a,16,43),(0x26866ee3b140a7424cd364,16,50),(0x4b01c69fec75a2ab97aa,19,43),(0x577b67fa2f3b789cf436c,19,59),(0x29f5ef02d84418348d16a0,20,47),(0x128fae14a444e79bea9770,22,36),(0x999ab938c95e1c1cfd9e,22,43),(0xd3aff5a243c29e6c88040,22,56),(0xef059ecfd96becc03dcb0,22,60),(0xf58604d93bd75089615ac,23,52),(0x5eb145d6c7160b1bbc8b0,24,25),(0x1a938fd5c4dcbf0c3ebb80,24,35),(0x76ea487347fb7946357bc,24,53),(0x3c3f8ef0abe0a865c5248,24,54),(0x1570caad3e826bc2e0ad0c,24,61),(0xd1930ccc0c3cd7ee4e438,25,62),(0xbdd1011f85f55ce01690,26,35),(0x63022aa58fb1b0bc7524,28,43),(0x506b076e1e47674798b8,28,60),(0x176149903ebbb3a38aba8,29,52),(0xbadf72eb8c8a56fd279c,29,59),(0x1289a38624bfe9119ac3d4,31,52),(0x2121a096dc846655246828,32,34),(0xb25c845ef67e0fdbb110,32,42),(0xcd73699afaa0384882bfc,32,45),(0x387064874c0bb21a05a38,32,57),(0x1d6702abb149421049b9b4,32,60),(0x3608807a74e8fdbd97d748,33,35),(0xfa5fcf8fa9c74a6e2740,33,42),(0x128fabd899d97c42b1c800,33,54),(0x4d82e070a51c3afab0e920,33,60),(0x35e1bf2b60b3f29599cee4,33,61),(0xdc99e28c40107ff69f68a,34,43),(0x2583220bb023b9052a4aa,35,43),(0x17b2602f1572f3c7cc8c,38,52),(0x9736231fbefd3937908732,39,39),(0x8e2ea0b575d1748ca95d7,39,57),(0x2d5692563346d65054d1,40,43),(0x388d7483df25c7ba42ef6,40,53),(0x2488c15d8ccfcd634fb0,41,43),(0x30174787762f2ff9c753a,41,52),(0x26df405daa865d8b7509a,41,59),(0x396186999b044931f9b58,41,60),(0x13f85bdd17d29fb71f564,42,59),(0x14fdd9ebfcd8d9d62d7e,42,60),(0x2c4897c8b174c14ac3bc,43,43),(0xabd765ba4a7e49a2c3ca,43,44),(0x3145df41fc097900d83ad,43,46),(0x2dc3da9c29546d18603e0,43,47),(0x3d63a0b328ad1ab98b0a3,43,54),(0x285592e3b8e00b7fe54706,45,59),(0x2262b60853c64527283506,46,60),(0xfbff3da7b2fe395223ba7c,47,62),(0x1646545865eeaececd2118,50,50),(0x3561d1b58e1cbb25d6ec9c,50,56),(0x5bd82e496d72afdcbf2c38,53,53),(0x6f351ff7029955d2905fe,54,56),(0x3f2897261188ca085772d6,57,57),(0x4d29901896987061ada92e,59,61)]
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
theorem conclusion : AffineWireTree.Solves t4419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4419

namespace W113Vega13.C08.N4421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b0eb6a17df92dac,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x5c95dfa9d170c5a4,0x1002100111000,[.raw 2 0x1fdf57f 29 0x13d02233b23371436142e0a2d012b06210e1e0a1b061a0211140e7d19]⟩,⟨2,0x12971d1efea1749c0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13d020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x66c29077c0864e20,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,0x254067ece06cf760,0x1021010000111,[.raw 2 0x1f77fd5 10 0x138020139012f012e06]⟩,⟨2,0x48a50490c62cd028,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x370a618b12e7d37c,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013d02]⟩,⟨2,0x3003e04a74d24628,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013d02]⟩,⟨2,0x104a29918a5dd1540,0x1001010210001,[.raw 2 0x1f77dfd 40 0x4d83d03c23c01fa3902ac3704a6360293344b3301962f362b132a02a21950183c100bc31b013a02]⟩,⟨2,0x8e343ca5b20a80,0x1101001210001,[.raw 2 0x177ddfd 30 0x1af3d193c01c82f01c82d082b032a04d8230a130a12780e03a915012702]⟩,⟨2,0x7c489a6f78e197a8,0x120101111000,[.raw 2 0x37dd57f 10 0x139012f012e06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4421.length) := [(0x321e78bfd89fc8dd8,1,14),(0x4fb749968487a080,1,42),(0x5a0cab50510cc960c,1,45),(0xb6945ec1cbddf3e20,1,50),(0xb38caca6e3dd2724,1,51),(0x15eab073ed36fd26c0,1,58),(0xaa6a6eb87a1ee8c4,1,60),(0x6fc2cd67875c97518,3,50),(0x12a18501862bc5e90,13,35),(0x7681a7397b880dc,13,43),(0x34c794a9da07db08,14,46),(0x1a0815d1fa553b7b4,14,47),(0x9c5a82044bf8a318,15,61),(0x3ad24b59ad41f0a,16,43),(0x1389c34c249649270,16,61),(0x4ada07494c9aa30,18,61),(0x12c61c290244fd9e4,19,61),(0x26a748b8a067952,21,43),(0xd25cf82fbc966a54,21,54),(0x663d87290bc04b8,22,35),(0x14b194d260d3bf584,23,61),(0x3015dde2ea03c0a28,25,35),(0x3a74a7c3c26b58140,25,36),(0x5353da2578e4ccc,25,42),(0x2a5cdc4a6b24334e,25,43),(0x193d045112db96ee4,25,45),(0x1b780dc7ef8ef1158,25,54),(0x33a8220d00f512d08,25,58),(0x12421839233a78368,25,61),(0xf3065c5c3d83ef6,29,43),(0x4e27cd0b3d9997e8,29,54),(0x1c7ff5486948bee5c,29,59),(0x464c87deb559cb090,30,36),(0x2ee699cf2f2af7698,32,36),(0x40377d69a0512f8,32,42),(0x2343b2ddda77af48,32,45),(0x7f223e0c98b8df74,32,50),(0x17113af8c0a462fc8,32,51),(0x1d129115c53fbb398,32,58),(0x7257f1bc416cac64,32,61),(0x177da73885525bea4,33,47),(0x3a45e6040dbef894,33,51),(0x827eaf3528cc0e6c,35,38),(0x5589b832097b0820c,35,39),(0x430d4ae00343956d4,35,53),(0xe9f3aadad0a4935c,35,54),(0x614be50f064cfe594,35,59),(0x42ccc6eea7b0911a,36,43),(0x9732a08d04a08a4e8,36,54),(0xc8453fd85b36108d0,36,57),(0xe9109a7f4317d2294,36,59),(0x41a866a7e95fca,41,43),(0xdd30e7d852f6772,41,61),(0x4d69560ebaac3fac,42,52),(0x4052244a31483fa,42,54),(0xa7fb3d9ee18872,43,43),(0x3e650232059880f,43,47),(0x54db1c1574827b2c,43,50),(0x762b03d2916d606f,43,52),(0x264afa5e133d2dc2,43,56),(0x365e32ae37c1966e,43,61),(0x7f028f676ba19828,44,45),(0x2cd420b15e97d2046,45,47),(0x2762b44db852f862e,45,52),(0xce71c4c35c98cda6,46,47),(0x4d77a87712a5e73a,46,60),(0x55d03dd7ed29ca68c,47,50),(0x534931dc475bd6d42,47,61),(0x9433e39cad386c9c,50,50),(0x15237eae2a6aabae6,51,51),(0x52902f1cbdd40d636,52,54),(0x3db599ca2a5ccfe12,52,57),(0xa18c66850334db6e0,52,58),(0x9433e39cad386c9c,52,59),(0x7b14533c136f56da,53,56),(0x33f362199f2dbfbca,54,56),(0x397251a1b2218b070,54,60),(0x1427a593cc2a65b4c,56,59),(0x6f9437b16f0c2fdec,56,60),(0xef417f632846519a,60,60),(0x2ed403367643a29cc,61,61)]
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
theorem conclusion : AffineWireTree.Solves t4421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4421

namespace W113Vega13.C08.N4423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e2ae,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013d02]⟩,⟨2,42027,0x1101021010011,[.raw 2 0x177ddf5 37 0x2f23e03f93d02f73602ed337d2f01f52d052b01f024022108180613019a0d05f819013902]⟩,⟨2,72673,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0x1e45d,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,65960,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,44351,0x120101010011,[.raw 2 0x37dddf5 10 0x12e022404013c020304]⟩,⟨2,0x1881d,0x1001010121010,[.raw 2 0x1f77777 27 0x13e020a3c053305310f2d012b1e2404210a20021f021d0a0e2817]⟩,⟨2,0x1cc86,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,47923,0x110012000111,[.raw 2 0x35f7fd5 6 0x13d02013502]⟩,⟨2,7068,0x110010200111,[.raw 2 0x35f7fd5 8 0x13d022204013502]⟩,⟨2,7800,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,92357,0x10210101100,[.raw 2 0x3df775f 27 0x139023c363c33192f012b3c240221161d02130a0e020d32015a17]⟩,⟨2,68121,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,2786,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,10369,0x1012010101110,[.raw 2 0x1df7757 15 0x13e013c013a01380203020b012d02]⟩,⟨2,72729,0x1001010210001,[.raw 2 0x1f77dfd 27 0x143c0a3919360a350f340f33052d012b0a241e2208192d17013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4423.length) := [(2524,0,0),(3100,0,1),(3243,0,2),(4229,0,3),(4971,0,4),(3932,0,5),(3494,0,6),(3948,0,7),(3875,0,8),(3882,0,9),(4111,0,10),(4080,0,11),(4020,0,12),(1485,1,1),(5133,1,2),(4805,1,3),(3021,1,4),(4114,1,5),(2596,1,6),(4800,1,7),(4235,1,8),(2776,1,9),(4385,1,10),(5120,1,11),(4138,1,12),(1874,2,2),(3616,2,3),(3238,2,4),(4275,2,5),(5181,2,6),(3989,2,7),(4250,2,8),(4999,2,9),(3974,2,10),(3697,2,11),(3769,2,12),(2113,3,3),(4022,3,4),(3635,3,5),(3775,3,6),(2739,3,7),(3522,3,8),(5175,3,9),(5448,3,10),(3539,3,11),(4921,3,12),(0x36de50,3,36),(0x5c2111,3,47),(0xb34e9,3,60),(2451,4,4),(3927,4,5),(3677,4,6),(3935,4,7),(3918,4,8),(3943,4,9),(4198,4,10),(4045,4,11),(3985,4,12),(1954,5,5),(4370,5,6),(4124,5,7),(3928,5,8),(3933,5,9),(3945,5,10),(3686,5,11),(4076,5,12),(1927,6,6),(5968,6,7),(4537,6,8),(1922,6,9),(2285,6,10),(4372,6,11),(2902,6,12),(0x4f13e,6,45),(0x7a4dd,6,51),(2438,7,7),(4041,7,8),(4216,7,9),(2717,7,10),(2704,7,11),(3516,7,12),(1988,8,8),(3978,8,9),(3872,8,10),(3783,8,11),(3931,8,12),(1320,9,9),(4227,9,10),(4994,9,11),(4262,9,12),(2373,10,10),(4927,10,11),(4455,10,12),(2133,11,11),(4182,11,12),(2059,12,12),(51028,12,43),(40654,14,51),(7495,18,43),(0x1af83,18,62),(0x8433e,20,35),(17347,22,43),(72041,22,62),(13100,24,43),(9727,29,43),(24004,32,51),(82714,32,54),(34262,34,35),(0x125cb2,34,47),(0x197274,34,53),(0x18131b,35,36),(0x12b2b7,35,51),(0x189dd5,35,52),(0x30539,35,53),(0x16177d,35,54),(0xe9eb9,35,56),(0x9996a,35,62),(90462,36,47),(0x2447c,36,53),(0x10aca8,36,54),(0x40bfc,36,57),(0x15328d,36,62),(1773,40,43),(478,43,43),(34119,43,46),(8597,43,51),(5279,43,52),(4198,43,53),(5311,43,60),(3024,43,62),(0x2fb48,44,47),(0x65c52,45,46),(0x1c0738,45,47),(0x69f02,45,61),(23861,45,62),(0x83591,46,54),(0x46580,47,47),(0x73a1a,47,51),(0x240a7,47,53),(0x37cbc,47,57),(0x24130,51,51),(0x8295b,51,53),(0x3c3be,51,60),(0x61d8c,51,62),(0x5e934,52,54),(23750,52,57),(0x32e94,52,58),(0x3f6de,52,59),(2559,53,53),(0xbd4f5,53,54),(0x4d680,53,60),(0x89650,54,59),(0x70c1d,54,60),(0x188e2b,54,62),(0x43546,56,60),(0xe1632,57,57),(0x6a51c,58,62),(0x82237,59,60),(0x9ccf7,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(594,![9,-8,-40,1,-18,18,-12,3,15,9,4,-1,-21]),(4,![5,11,-6,26,5,-7,-33,-40,-8,18,36,18,22]),(895,![6,24,-16,-35,-1,-10,40,-15,-9,36,22,-24,5]),(617,![5,-14,4,16,-6,-2,-11,19,-9,9,8,-40,15]),(1470,![3,7,26,-1,7,-16,1,-20,-13,-6,15,5,40]),(980,![3,0,-10,40,2,10,-26,2,0,-4,-6,-12,16]),(445,![2,40,-20,6,8,5,17,-25,1,30,-9,-6,2])]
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
theorem conclusion : AffineWireTree.Solves t4423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4423

namespace W113Vega13.C08.N4424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2e8c6c66b5950455028,0x110201010001,[.raw 2 0x35fddfd 19 0x13e01350134012e0224020b01360133012706]⟩,⟨2,0x6cb13e1009d17ae390,0x110201010011,[.raw 2 0x35fddf5 12 0x12e02240401390136013306]⟩,⟨2,0x6d73a327717fcfd8e4,0x1101021010011,[.raw 2 0x177ddf5 16 0x13d013601350134013302010c013902]⟩,⟨2,0x764be4315394978d90,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013902]⟩,⟨2,0xc23c4728de28d1a0cc,0x1001010110002,[.raw 2 0x1f775ff 31 0x143c0a3919360a350f340f33052d012b0a241e2208192d17013e0203020106]⟩,⟨2,0x84e2968421c8d32a74,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x548aa2bb53ff0ae9c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013d02]⟩,⟨2,0x27f9ad8b8141503de14,0x1001010210001,[.raw 2 0x1f77dfd 27 0x143c0a3919360a350f340f33052d012b0a241e2208192d17013a02]⟩,⟨2,0x126e0a051a03a0cfc4,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x13502013d022204]⟩,⟨2,0xa8591224a266ccc778,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x10f1bae96c757e26f0,0x1001210111000,[.raw 2 0x1f7757f 16 0x13601350134013301270a013e020104]⟩,⟨2,0x1774082268ff0ed0c,0x1001210111010,[.raw 2 0x1f77577 16 0x136013501340133012702010c013e02]⟩,⟨2,0x727bdbe510833056fc,0x20110101100,[.raw 2 0x3fd775f 8 0x13902012e020c04]⟩,⟨2,0x115d07f01a00ee3f8e8,0x10120101100,[.raw 2 0x3ddf75f 16 0x13902013d013601350134013302010c]⟩,⟨2,0x47d2a6d38738494112,0x110210000111,[.raw 2 0x35f7fd5 16 0x13e013601340133012702010c013502]⟩,⟨2,0xb243ce2f2367553248,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x78b18397a58ac57606,0x110010200111,[.raw 2 0x35f7fd5 8 0x13d022204013502]⟩,⟨2,0xb254982ce42eadf634,0x120101010001,[.raw 2 0x37dddfd 19 0x13e01350134012e0224020b013c0203020106]⟩,⟨2,0x176f3030c9663501a0,0x1010210101100,[.raw 2 0x1df775f 8 0x13102012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4424.length) := [(0xa88f5ba57f6ee14a8e0,1,14),(0xd3f1e66e2f65bd22868,1,17),(0x55a573671045fec8c10,1,29),(0x5602a37f56dc4286c4,1,43),(0x13378e00b0a0ceba394,1,46),(0x3dc35ad2221b3f2ddc,1,52),(0x14ce3db2180a10040600,3,47),(0xa9f7c1f403e94dda290,13,35),(0x184663f07d7554ac770,13,51),(0x80d9931188c58a06e14,13,54),(0x3d5e36f206f12d520f0,13,62),(0x42287ee17b88661270c,14,51),(0x9a86ed94935fd0807c,14,54),(0x3c4ad7bc8447d526e78,17,51),(0xe31c3d3c9001c48dac,17,54),(0x2d723844f600a6bab08,20,53),(0x14d2231131fe94b6b40,22,47),(0x15ec80150d3832ffec4,22,52),(0x19c847c436ca1b46cd0,22,60),(0x302f8fe2aa52438abd0,24,35),(0x2c22dfd9b996aa34e0,25,29),(0x434667d928a3e963670,25,35),(0x2b434735ab51d011c,25,43),(0x146e04c44dc1595c9c8,25,45),(0x1bbbfd7843e18371d4,25,62),(0x26ca63fb6867703d050,26,35),(0x1e10dc9782c2b4dfec,26,47),(0xb5a551e1dacf537eb8,27,35),(0x28787f19879e3dea6c,29,43),(0xb829fb21c0465bfa1c,29,46),(0x5f65d3b2234f0a14b28,31,35),(0xa787932a7bd0da93724,32,51),(0x5d94a1b7b5b2aabd0c0,32,54),(0x1287819d953d940b908,32,58),(0x2c9bbc1be19d15784b8,32,62),(0x19dd41373bd41cd4a70,33,33),(0x1d1063499b75d3c3500,33,47),(0x13af1b5840a7cc4c91a0,34,52),(0x16b0ed071502db2aae0,34,53),(0x3afbadde0b2508bf6a8,35,54),(0xb64b21ba24ee09683a,38,54),(0x71efb57637b86a8f88,39,47),(0x26017e1b118f5b989a,40,54),(0xf940b94a3028872e2,43,43),(0x536448c82258c68e3a,43,46),(0xdd64367fa0cee2f3d0,43,47),(0xa656d2b0ddfad907d4,43,51),(0xa3fa0283de67c39230,43,52),(0x77c9c7adaa04829be5,43,53),(0x1ba9e5230fe81c42e8c,43,54),(0x3cb04393e5869b03d6,43,56),(0xf83e2df9e9ce188a82,43,60),(0x12f8807da3088db0d00,45,47),(0x6b01506892bdbb102bc,45,53),(0xf00ab241cb45a98030,46,51),(0x4e5ce962fce659b322a,46,54),(0xd625c6840f956a88954,47,51),(0x5993a6114f0fab96452,47,54),(0x40f1023779679e5b64a,47,58),(0x880cee67a5568bb00a,50,50),(0x2ff596540e4ea88e980,50,54),(0x78404ebe2b9faf6fadc,50,62),(0x2afde309d6ec516d4dc,51,61),(0x2df08c827f6b1da3b0d,52,53),(0xbcb3b31815d072754e2,52,58),(0x1dbc7a417533fe2314f4,52,62),(0x363f4b397be6b987d46,53,57),(0x8096c47aa3d6e70a31c,53,60),(0x11d41170fa25b0781a62,53,62),(0x1b9077d92197477b96,54,60),(0xd0b4fdad44348fa7cb8,56,56),(0xf15c9be11a436877330,59,62),(0x10d5fa96a6069da2aa0,61,62)]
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
theorem conclusion : AffineWireTree.Solves t4424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4424

namespace W113Vega13.C08.N4426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2302e,0x1101001210001,[.raw 2 0x177ddfd 35 0x2c5384b340196337d2f4b2d032b0c2a012904d8230a20141d1e190a1304a61b012702]⟩,⟨2,96782,0x1101001012001,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,88498,0x1101021010001,[.raw 2 0x177ddfd 12 0x13601340133020608012702]⟩,⟨2,92975,0x1102001011001,[.raw 2 0x17fdd7d 10 0x1380201330130012706]⟩,⟨2,0x25bba,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x548e8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380133012706013002]⟩,⟨2,77441,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4426.length) := [(1940,0,0),(4727,0,1),(5834,0,2),(4138,0,3),(3551,0,4),(4042,0,5),(4477,0,6),(4341,0,7),(4122,0,8),(4173,0,9),(4095,0,10),(4025,0,11),(4516,0,12),(2093,1,1),(3459,1,2),(4271,1,3),(4950,1,4),(4328,1,5),(4088,1,6),(4394,1,7),(4296,1,8),(4764,1,9),(4320,1,10),(3880,1,11),(4183,1,12),(0x13f829,1,45),(0x445ea,1,52),(2350,2,2),(3660,2,3),(4725,2,4),(3763,2,5),(4813,2,6),(4632,2,7),(3729,2,8),(3495,2,9),(4438,2,10),(4240,2,11),(4649,2,12),(0x3bb6c,2,36),(38593,2,42),(0x7e6b8,2,45),(0xdd22e,2,49),(2450,3,3),(5163,3,4),(4572,3,5),(4009,3,6),(3726,3,7),(4558,3,8),(4269,3,9),(4602,3,10),(4476,3,11),(3891,3,12),(0x7a0ab0,3,35),(0x5d71a3,3,51),(0x3eb5b2,3,55),(2225,4,4),(4186,4,5),(3620,4,6),(3976,4,7),(4278,4,8),(3874,4,9),(4234,4,10),(4296,4,11),(3793,4,12),(2211,5,5),(4400,5,6),(4606,5,7),(4399,5,8),(4513,5,9),(4748,5,10),(4375,5,11),(4394,5,12),(2185,6,6),(4896,6,7),(4380,6,8),(4398,6,9),(4050,6,10),(4466,6,11),(5209,6,12),(0x3970e,6,29),(0x80bea,6,56),(2067,7,7),(4557,7,8),(4818,7,9),(4207,7,10),(4473,7,11),(4483,7,12),(2203,8,8),(4487,8,9),(4733,8,10),(4352,8,11),(4357,8,12),(2286,9,9),(4306,9,10),(4852,9,11),(4191,9,12),(0x1ca6ba,9,55),(1975,10,10),(4882,10,11),(4448,10,12),(1828,11,11),(4824,11,12),(0x26a886,11,55),(2167,12,12),(0x320a5,12,43),(0x1f19c2,13,35),(26470,14,52),(57433,14,56),(48188,15,35),(6085,16,43),(0x18702,19,52),(11123,20,43),(0x1ae9e,20,55),(0x7dd77,21,35),(0x43eb7,22,51),(556,24,43),(0x3cd75,24,55),(56195,25,29),(0x56a27,25,35),(4697,25,43),(0x11a476,25,45),(9395,25,52),(0x38c4a,25,56),(45853,26,55),(0x80657,27,56),(0x213d2,29,55),(61699,30,35),(0x3e77d,30,52),(0x2b2b7,31,51),(63904,31,55),(0x60dc6,32,34),(0x104f65,32,45),(0x31137,32,51),(0x1ce30,32,53),(0x4785a,32,54),(0x76395,33,52),(0x298fb,33,55),(94408,33,56),(14928,34,51),(3310,35,40),(0x33693,35,46),(0x128b29,35,47),(0x150c61,35,50),(0x305f1,35,52),(1595,37,43),(0xb4f07,39,51),(0x6a9d7,39,55),(1636,40,43),(634,41,43),(433,42,43),(60997,43,51),(14702,43,52),(32659,43,54),(0xadc5d,45,46),(0x1030c9,45,51),(0x12bae7,45,52),(0x3e3c3,45,55),(0xfd7f0,45,56),(0x4c87d,46,52),(34312,46,56),(0x1280c9,48,52),(0x70075,49,51),(0x6c175,50,55),(0x38f61,52,54),(0x13b400,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(170,![6,7,12,3,-5,10,-15,-1,10,-23,-35,40,-4]),(332,![18,-10,40,6,-13,9,3,-16,9,-33,-22,33,-3]),(1172,![18,9,-3,-40,-18,6,27,4,6,23,-23,0,-10]),(49987,![1,3,-2,-4,0,-2,1,0,-2,4,3,-3,2]),(594,![20,29,6,-40,-16,-22,3,4,-22,-8,12,16,35]),(108,![2,14,-14,-12,-2,2,37,-13,2,-9,11,25,-40]),(1493,![2,-2,-37,30,-6,-16,-12,40,-16,-28,22,9,-4]),(4015,![7,23,-23,-37,-8,-11,6,17,-11,40,1,-22,12]),(50,![21,-12,40,-24,-17,-8,17,5,-8,-13,-7,4,22]),(0x20a11,![1,3,0,-1,-1,0,4,-2,0,0,1,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t4426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4426

namespace W113Vega13.C08.N4428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b936cd888226f0ad24d838,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1390133013206013002]⟩,⟨2,0x14f9aace49a3ddde4397d78,0x100101211000,[.raw 2 0x37ddd7f 30 0x13902323823345533322e022b062a141a5e1622150e10060f140d02f219]⟩,⟨2,0x567efba18a7be5a4e78b548,0x200101111000,[.raw 2 0x3fdd57f 10 0x1390201330132013006]⟩,⟨2,0x58d66ccea7bb157e3c09658,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5cca864f4af2664a0266520,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,0x44b307c627da90034775c90,0x1011010200111,[.raw 2 0x1d77fd5 30 0x323823345533322e022b062a141a5e1622150e10060f140d02f219013902]⟩,⟨2,0x4139cf620c92729d9c55f8,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1330132013006013902]⟩,⟨2,0x38361415b5d1f33ac2fe640,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x125481201f7d2318f7d69e8,0x1210010001111,[.raw 2 0x1df7f55 10 0x1320201390133013006]⟩,⟨2,0x533049b6eeb57288d9bc78,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,0xeb029c098854e452d1a158,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380132012d06013502]⟩,⟨2,0x401f72f04b0e6e91d40910,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053805370532053102200219041402101411]⟩,⟨2,0x34db091af5ae193f7cd9b0,0x110010020111,[.raw 2 0x35f7fd5 10 0x1340202020106013502]⟩,⟨2,0x7772b11fe490826f748160,0x101101010002,[.raw 2 0x375ddff 28 0x12d020f38283728322831022b6e23061f041e1a160a150a10019117]⟩,⟨2,0x208741c8d5feb1643d3cd50,0x110211000011,[.raw 2 0x35f5ff5 10 0x1300224040133020304]⟩,⟨2,0x15859d3632a4b25306afab8,0x110021010001,[.raw 2 0x35fddfd 12 0x13402060401360133012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4428.length) := [(0x12f3ab8cc91d9c4b483908,1,40),(0x1d6049717edb48597ada148,3,41),(0x94d9bae309bec71bf54404,13,43),(0x2bce7b36e816b9735c3c530,13,46),(0xe0755483a6d3c527ad29c0,13,48),(0x26b7f03b5a779f6e866efa8,13,54),(0x635c644c42f3e673d9de050,14,14),(0x184bb021e66cd139426a60,14,29),(0x1622108e68c847cbe9b5b8,14,46),(0x30ad22cd827e70497b88e10,14,55),(0x22f43785e0b05ae5afe326,15,55),(0xe18a13d0edb7ffc77df240,16,32),(0x7f2b7d1ff4ba8f3549eb730,16,35),(0x98adad71a437c963364cdc,16,43),(0x3ad93328ddd7b5cafaf7d28,16,50),(0x2151c3b35753a817493d7aa,16,55),(0x3cc61c861068628bdd6e70,16,57),(0x11cdf6703c174af652e9890,17,17),(0x21e3363ca3151c2155f52b8,17,51),(0x2fe566653eecd5bb8780e10,17,55),(0x14e74419f1b41ccbe04eab38,17,57),(0xaf692e72015e6263cddc08,18,43),(0x186f91e35922bc160a060e0,20,20),(0x56dea2dc9df883e7013a90,20,24),(0xea5e54fd6717b57774c4c0,20,26),(0x40b21f568d3e76aded4f6a,20,43),(0x55d8639026d6c7c12be9da8,21,51),(0x1dfc249cf1b897ad056f160,21,52),(0x19a4a45704be77ed8bf4ca0,22,25),(0xa6e07839409b9f9c711780,22,26),(0x68ae4782903ac75e5cef00,22,52),(0x2341bcf50230216c35374e0,23,51),(0x46e17eccd62127555302e0,24,29),(0x194de09356682bc6d5b638,24,53),(0x292affead2be546218caca8,24,55),(0x966afef270f21e6c3baa20,25,29),(0x3dae21f4457a10f909cdfa8,25,46),(0xe5feb8a44618adc33c787c8,25,48),(0x84455ec643e14b424aea3d0,25,52),(0x2859a2e73d9d2d641767a90,26,53),(0xdb6767797221a70789b12e8,26,55),(0x160a9ddda7e4f9819ea3c68,27,46),(0x47e9882e9f792206490f268,27,55),(0xae512ffb1dac94f35e9f2,29,43),(0xe5df0d3a886332170ef5a0,29,45),(0x12b90091a548b6d8f5d5b08,29,46),(0x13a244563f41a1d75fec51b8,29,48),(0xdce012e22a711b60886a7f0,30,52),(0x1707079875bb39956e3537d0,30,56),(0x893c5b752820cfd8805d900,30,57),(0x157c078d878eee74c5ebe50,31,32),(0x87ca489e68be39ffcd1b000,31,52),(0x2edc94c195e2bbdfcbdefa8,31,56),(0x1f03a20367b82535ba81540,32,33),(0x102bf9560f147390f5baf88,33,51),(0x67c5d0048540d2a13dde0c0,33,55),(0x832f685af37a8c9aab7bc8,35,40),(0x4233ed96684ff6ce292c10,35,41),(0x74e3504388c0da09572ce0,35,42),(0x23e127185015a85a1b1f64,38,45),(0x297b108d248da3bc80ee14,38,46),(0x6d099810b37b295ed97305,38,55),(0x81e323dcf1e0c2f748d15,40,43),(0x3315fc2c48ec6606b9c6bc,40,52),(0x447d6380179e2b73a8ab98,40,54),(0x870295e94103ada062f81,41,43),(0x560140adfd09e2cb141324,42,51),(0x17ca4cc9dc428e9dba9eb1c,42,55),(0x2e2ce788f131dcdf8273a0,42,57),(0x2a26d771055720c1728805,43,44),(0xcdf977b5f41d4c62da3daf,43,46),(0xbc98daf638b4041dd7ea76,43,51),(0xfff50d9c981dcc8eac7ae6,43,52),(0x3d4f839438bb09dab53e5d,43,53),(0x15b475a7f20d22348f008f1c,50,50),(0x14cb802761dd319af90625c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4428

namespace W113Vega13.C08.N4429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1dd97,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3c1d1,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,97784,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x3f242,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020304013002]⟩,⟨2,89978,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,11999,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020133020304]⟩,⟨2,61284,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380132012d06013502]⟩,⟨2,76224,0x1101021010001,[.raw 2 0x177ddfd 12 0x13601340133020608012702]⟩,⟨2,35615,0x110011021011,[.raw 2 0x35f5f75 12 0x13402060203020108013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4429.length) := [(19386,0,0),(38044,0,1),(38152,0,2),(38496,0,3),(38167,0,4),(37735,0,5),(38717,0,6),(38090,0,7),(37704,0,8),(38908,0,9),(37654,0,10),(38747,0,11),(39093,0,12),(0x27e3e,1,1),(38524,1,2),(37990,1,3),(38273,1,4),(38365,1,5),(38271,1,6),(38066,1,7),(38362,1,8),(38034,1,9),(38666,1,10),(38059,1,11),(38045,1,12),(0x196eb,1,46),(6848,1,50),(0xc7ef7,1,57),(19699,2,2),(37806,2,3),(38271,2,4),(38177,2,5),(38077,2,6),(37872,2,7),(38186,2,8),(37378,2,9),(39156,2,10),(37983,2,11),(38297,2,12),(0x57383,2,50),(47724,2,55),(19578,3,3),(38281,3,4),(38170,3,5),(37653,3,6),(39000,3,7),(38177,3,8),(38392,3,9),(37492,3,10),(38299,3,11),(38627,3,12),(0x152f08,3,51),(0x1a77cd,3,56),(19102,4,4),(38231,4,5),(38352,4,6),(38233,4,7),(38198,4,8),(38395,4,9),(38381,4,10),(38080,4,11),(38330,4,12),(19537,5,5),(37753,5,6),(38574,5,7),(39080,5,8),(37461,5,9),(38248,5,10),(38209,5,11),(37366,5,12),(19601,6,6),(37575,6,7),(37754,6,8),(39051,6,9),(38313,6,10),(38594,6,11),(38480,6,12),(0x1d9334,6,51),(19479,7,7),(38585,7,8),(38086,7,9),(37676,7,10),(38211,7,11),(38199,7,12),(0x3e114,7,35),(19541,8,8),(37476,8,9),(38265,8,10),(38230,8,11),(37369,8,12),(19899,9,9),(37830,9,10),(38449,9,11),(38865,9,12),(0x2b1d29,9,55),(20008,10,10),(37153,10,11),(37763,10,12),(19715,11,11),(38628,11,12),(0x39ae2a,11,35),(0x29681f,11,55),(19704,12,12),(0x57aae,12,43),(0xcf61b,12,54),(0x1078ed,13,35),(34281,14,14),(9004,14,46),(0x24aa7,14,54),(0x368e1,14,57),(55140,19,52),(0x3074c,20,56),(19953,22,55),(20074,24,34),(0x2c18c,24,51),(40492,25,29),(0x3810c,25,45),(0x591c9,25,48),(6688,25,57),(0x1d41d,26,35),(90291,26,52),(0x3f142,26,55),(0x198bb,27,35),(0x18883,27,52),(0x5a5e2,28,35),(84117,29,35),(4110,29,43),(84558,30,55),(1091,31,52),(0x6df0b,31,55),(0x27134,32,54),(0x93556,33,52),(71775,34,43),(2362,35,41),(25882,35,43),(0x208934,35,48),(0x56472,35,50),(0x720d6,35,54),(0x316ce,39,55),(16573,43,49),(27474,43,52),(0x1b033,43,53),(4966,43,57),(0x2ea60,44,45),(0x430d0,44,51),(0x75347,44,55),(0x8b095,45,45),(0x15f989,45,46),(0x801fd,45,52),(36955,45,53),(0xdf888,46,54),(0x7abdb,46,55),(0x986e3,46,56),(0x41bea,47,54),(0x6067f,48,48),(0x1a0cc8,48,52),(0x4904d,48,55),(53659,50,52),(0x1d117,50,55),(0x4df44,51,54),(0x70fd8,52,52),(0xdf9ef,52,54),(0x9020a,52,56),(0x170b69,53,54),(53956,53,56),(0x611c2,56,57),(0x9ea1e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70301,![1,0,3,-1,-1,0,0,-1,0,-3,-2,4,1]),(666,![12,2,34,-12,-9,3,2,-13,3,-35,-17,40,15]),(1051,![5,9,23,-29,5,-21,25,-31,-21,10,40,-15,7]),(648,![4,-3,32,38,-2,-22,-37,22,-22,-15,13,-27,40]),(1001,![30,-11,-21,11,2,-27,21,-3,-27,40,-32,23,33])]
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
theorem conclusion : AffineWireTree.Solves t4429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4429

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4429 : AffineWireTree.Solves t4429 goal := N4429.conclusion
theorem solve4428 : AffineWireTree.Solves t4428 goal := N4428.conclusion
theorem solve4427 : AffineWireTree.Solves t4427 goal := AffineWireTree.combine t4427 l4427 goal solve4428 solve4429
theorem solve4426 : AffineWireTree.Solves t4426 goal := N4426.conclusion
theorem solve4425 : AffineWireTree.Solves t4425 goal := AffineWireTree.combine t4425 l4425 goal solve4426 solve4427
theorem solve4424 : AffineWireTree.Solves t4424 goal := N4424.conclusion
theorem solve4423 : AffineWireTree.Solves t4423 goal := N4423.conclusion
theorem solve4422 : AffineWireTree.Solves t4422 goal := AffineWireTree.combine t4422 l4422 goal solve4423 solve4424
theorem solve4421 : AffineWireTree.Solves t4421 goal := N4421.conclusion
theorem solve4420 : AffineWireTree.Solves t4420 goal := AffineWireTree.combine t4420 l4420 goal solve4421 solve4422
theorem solve4419 : AffineWireTree.Solves t4419 goal := N4419.conclusion
theorem solve4418 : AffineWireTree.Solves t4418 goal := N4418.conclusion
theorem solve4417 : AffineWireTree.Solves t4417 goal := AffineWireTree.combine t4417 l4417 goal solve4418 solve4419
theorem solve4416 : AffineWireTree.Solves t4416 goal := N4416.conclusion
theorem solve4415 : AffineWireTree.Solves t4415 goal := AffineWireTree.combine t4415 l4415 goal solve4416 solve4417
theorem solve4414 : AffineWireTree.Solves t4414 goal := AffineWireTree.combine t4414 l4414 goal solve4415 solve4420
theorem solve4413 : AffineWireTree.Solves t4413 goal := N4413.conclusion
theorem solve4412 : AffineWireTree.Solves t4412 goal := N4412.conclusion
theorem solve4411 : AffineWireTree.Solves t4411 goal := AffineWireTree.combine t4411 l4411 goal solve4412 solve4413
theorem solve4410 : AffineWireTree.Solves t4410 goal := N4410.conclusion
theorem solve4409 : AffineWireTree.Solves t4409 goal := AffineWireTree.combine t4409 l4409 goal solve4410 solve4411
theorem solve4408 : AffineWireTree.Solves t4408 goal := N4408.conclusion
theorem solve4407 : AffineWireTree.Solves t4407 goal := AffineWireTree.combine t4407 l4407 goal solve4408 solve4409
theorem solve4406 : AffineWireTree.Solves t4406 goal := AffineWireTree.combine t4406 l4406 goal solve4407 solve4414
theorem solve4405 : AffineWireTree.Solves t4405 goal := N4405.conclusion
theorem solve4404 : AffineWireTree.Solves t4404 goal := AffineWireTree.combine t4404 l4404 goal solve4405 solve4406
theorem solve4403 : AffineWireTree.Solves t4403 goal := N4403.conclusion
theorem solve4402 : AffineWireTree.Solves t4402 goal := N4402.conclusion
theorem solve4401 : AffineWireTree.Solves t4401 goal := AffineWireTree.combine t4401 l4401 goal solve4402 solve4403
theorem solve4400 : AffineWireTree.Solves t4400 goal := N4400.conclusion
theorem solve4399 : AffineWireTree.Solves t4399 goal := AffineWireTree.combine t4399 l4399 goal solve4400 solve4401
theorem solve4398 : AffineWireTree.Solves t4398 goal := N4398.conclusion
theorem solve4397 : AffineWireTree.Solves t4397 goal := AffineWireTree.combine t4397 l4397 goal solve4398 solve4399
theorem solve4396 : AffineWireTree.Solves t4396 goal := AffineWireTree.combine t4396 l4396 goal solve4397 solve4404
theorem solve4395 : AffineWireTree.Solves t4395 goal := N4395.conclusion
theorem solve4394 : AffineWireTree.Solves t4394 goal := N4394.conclusion
theorem solve4393 : AffineWireTree.Solves t4393 goal := AffineWireTree.combine t4393 l4393 goal solve4394 solve4395
theorem solve4392 : AffineWireTree.Solves t4392 goal := N4392.conclusion
theorem solve4391 : AffineWireTree.Solves t4391 goal := N4391.conclusion
theorem solve4390 : AffineWireTree.Solves t4390 goal := AffineWireTree.combine t4390 l4390 goal solve4391 solve4392
theorem solve4389 : AffineWireTree.Solves t4389 goal := AffineWireTree.combine t4389 l4389 goal solve4390 solve4393
theorem solve4388 : AffineWireTree.Solves t4388 goal := AffineWireTree.combine t4388 l4388 goal solve4389 solve4396
theorem solve4387 : AffineWireTree.Solves t4387 goal := AffineWireTree.combine t4387 l4387 goal solve4388 solve4425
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v3356 : Valid t3356 x := by
      refine push_valid 38 t3355 ⟨l3355, false⟩ x v3355 ?_
      change 0 ≤ evalLinear l3355 x
      rw [e3355]
      exact hpos 6520 (by decide)
    have e3356 : evalLinear l3356 x = signedMass w 4412 := eval_mask w 4412 l3356 (by decide +kernel)
    have v3596 : Valid t3596 x := by
      refine push_valid 38 t3356 ⟨negLinear l3356, true⟩ x v3356 ?_
      change 0 < evalLinear (negLinear l3356) x
      rw [evalLinear_neg, e3356]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3596 : evalLinear l3596 x = signedMass w 2643 := eval_mask w 2643 l3596 (by decide +kernel)
    have v3706 : Valid t3706 x := by
      refine push_valid 38 t3596 ⟨negLinear l3596, true⟩ x v3596 ?_
      change 0 < evalLinear (negLinear l3596) x
      rw [evalLinear_neg, e3596]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e3706 : evalLinear l3706 x = signedMass w 880 := eval_mask w 880 l3706 (by decide +kernel)
    have v3798 : Valid t3798 x := by
      refine push_valid 38 t3706 ⟨negLinear l3706, true⟩ x v3706 ?_
      change 0 < evalLinear (negLinear l3706) x
      rw [evalLinear_neg, e3706]
      exact neg_pos.mpr (hneg 880 (by decide))
    have e3798 : evalLinear l3798 x = signedMass w 3275 := eval_mask w 3275 l3798 (by decide +kernel)
    have v4116 : Valid t4116 x := by
      refine push_valid 38 t3798 ⟨negLinear l3798, true⟩ x v3798 ?_
      change 0 < evalLinear (negLinear l3798) x
      rw [evalLinear_neg, e3798]
      exact neg_pos.mpr (hneg 3275 (by decide))
    have e4116 : evalLinear l4116 x = signedMass w 3217 := eval_mask w 3217 l4116 (by decide +kernel)
    have v4117 : Valid t4117 x := by
      refine push_valid 38 t4116 ⟨l4116, false⟩ x v4116 ?_
      change 0 ≤ evalLinear l4116 x
      rw [e4116]
      exact hpos 3217 (by decide)
    have e4117 : evalLinear l4117 x = signedMass w 3207 := eval_mask w 3207 l4117 (by decide +kernel)
    have v4263 : Valid t4263 x := by
      refine push_valid 38 t4117 ⟨negLinear l4117, true⟩ x v4117 ?_
      change 0 < evalLinear (negLinear l4117) x
      rw [evalLinear_neg, e4117]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e4263 : evalLinear l4263 x = signedMass w 1332 := eval_mask w 1332 l4263 (by decide +kernel)
    have v4387 : Valid t4387 x := by
      refine push_valid 38 t4263 ⟨negLinear l4263, true⟩ x v4263 ?_
      change 0 < evalLinear (negLinear l4263) x
      rw [evalLinear_neg, e4263]
      exact neg_pos.mpr (hneg 1332 (by decide))
    exact solve4387 x (fun j => hw.nonneg _) (weights_mass w hw) v4387
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
